#!/bin/sh
# Output that may have a reader waiting must not sit in a buffer: console
# output to a pipe and a port on a FIFO reach the reader while the program
# still runs, console output redirected to a regular file survives the
# process being killed, and a port on /dev/stdout stays in order with the
# console.
#
# usage: test_output_flushing.sh VESPER [ENGINE-OPTION]

vesper=$1
mode=$2
dir=$(mktemp -d "${TMPDIR:-/tmp}/vesper-flush.XXXXXX") || exit 1
trap 'rm -rf "$dir"' EXIT

fail() {
    echo "FAIL: $* (mode=$mode)"
    exit 1
}

# Each program waits, up to 20 seconds, for the test to create $dir/stop.
wait_for_stop="
(define (wait-for-stop)
  (let ((deadline (+ (current-second) 20)))
    (let loop ()
      (cond ((file-exists? \"$dir/stop\") 'stopped)
            ((< (current-second) deadline) (loop))
            (else 'timeout)))))"

# Console output to a pipe.
printf '%s\n' "$wait_for_stop" '(display "ready")' '(newline)' \
    '(display (wait-for-stop))' '(newline)' > "$dir/pipe.scm"
# The pipeline's exit status only covers the reader.
out=$({ "$vesper" $mode "$dir/pipe.scm" 2>/dev/null && touch "$dir/pipe.ok"; } | {
    while IFS= read -r line; do [ "$line" = ready ] && break; done
    touch "$dir/stop"
    cat
})
[ -f "$dir/pipe.ok" ] || fail "console writer exited unsuccessfully"
[ "$out" = stopped ] || fail "console output to a pipe was held back: $out"
rm -f "$dir/stop"

# An output port on a FIFO.
mkfifo "$dir/fifo" || fail "mkfifo"
printf '%s\n' "$wait_for_stop" "(define p (open-output-file \"$dir/fifo\"))" \
    '(write-string "ready" p)' '(newline p)' \
    '(display (wait-for-stop))' '(newline)' > "$dir/fifo.scm"
{ IFS= read -r line < "$dir/fifo"; [ "$line" = ready ] && touch "$dir/stop"; } &
reader=$!
"$vesper" $mode "$dir/fifo.scm" > "$dir/fifo.out" 2>/dev/null
status=$?
# A writer that failed before opening the FIFO leaves the reader blocked
# in open(). A successful exchange always creates stop before exiting.
if [ ! -f "$dir/stop" ]; then
    kill "$reader" 2>/dev/null
fi
wait "$reader" 2>/dev/null
[ "$status" -eq 0 ] || fail "FIFO writer exited with status $status"
out=$(grep -v '^; CPS interpreter mode' "$dir/fifo.out")
[ "$out" = stopped ] || fail "output to a FIFO port was held back: $out"
rm -f "$dir/stop"

# Console output to a regular file, then the process is killed.
printf '%s\n' "$wait_for_stop" '(display "progress")' '(newline)' \
    '(wait-for-stop)' > "$dir/kill.scm"
"$vesper" $mode "$dir/kill.scm" > "$dir/kill.out" 2>/dev/null &
pid=$!
i=0
while [ $i -lt 100 ] && ! grep -q '^progress$' "$dir/kill.out"; do
    sleep 0.1
    i=$((i + 1))
done
kill -TERM "$pid" 2>/dev/null || fail "writer exited before termination"
wait "$pid" 2>/dev/null
grep -q '^progress$' "$dir/kill.out" ||
    fail "a killed run lost console output written to a file"

# A port on /dev/stdout while standard output goes to a regular file.
printf '%s\n' '(define p (open-output-file "/dev/stdout"))' '(display "a")' \
    '(display "b" p)' '(display "c")' '(display "d" p)' '(newline)' \
    > "$dir/alias.scm"
"$vesper" $mode "$dir/alias.scm" > "$dir/alias.out" 2>&1 ||
    fail "stdout alias writer exited unsuccessfully"
out=$(grep -v '^; CPS interpreter mode' "$dir/alias.out")
[ "$out" = abcd ] || fail "a /dev/stdout port and the console out of order: $out"

exit 0
