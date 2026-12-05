#!/bin/bash
#
# run-examples.sh
#
# Runs DenseSubmodules on every file dim-* in EXAMPLES_DIR and checks the
# result with VerifyDense, or SpotCheckDense if the lattice is too large,
# reporting PASS/FAIL and timing per example, with a summary at the end.
#
# Usage (from the code directory): tests/run-examples.sh [examples_dir]
#        ALL=1 tests/run-examples.sh   also runs the slow examples listed in SKIP
#   defaults to ./examples if no argument given.

set -u

EXAMPLES_DIR="${1:-examples}"
LOGDIR="run_examples_logs"

# Slow examples (several minutes each), skipped by default; set ALL=1 to run them.
SKIP=(dim-24-field-16 dim-37-field-16 dim-56-field-3 dim-120-field-25)

if [ ! -d "$EXAMPLES_DIR" ]; then
  echo "Examples directory '$EXAMPLES_DIR' not found." >&2
  exit 1
fi

mkdir -p "$LOGDIR"

PASS=0
FAIL=0
FAILED_FILES=()

for example in "$EXAMPLES_DIR"/dim-*; do   # single modules only (see examples/README)
  [ -f "$example" ] || continue
  name=$(basename "$example")
  if [ "${ALL:-0}" != 1 ] && [[ " ${SKIP[*]} " == *" $name "* ]]; then continue; fi
  logfile="$LOGDIR/${name}.log"
  script="$LOGDIR/${name}.magma_in"

  {
    echo "AttachSpec (\"Dense.spec\");"
    echo "M := eval Read (\"$example\");"
    echo "time a, b, c := DenseSubmodules (M);"
    echo "try time ok := VerifyDense (M, a); catch e ok := SpotCheckDense (M, a); end try;"
    echo "assert ok;"
    echo "\"RESULT: PASS\";"
    echo "quit;"
  } > "$script"

  start=$(date +%s.%N)
  magma "$script" > "$logfile" 2>&1
  status=$?
  end=$(date +%s.%N)
  elapsed=$(echo "$end - $start" | bc)

  if [ $status -eq 0 ] && grep -q "RESULT: PASS" "$logfile"; then
    printf "PASS  %-40s  %6.2fs\n" "$name" "$elapsed"
    PASS=$((PASS + 1))
  else
    printf "FAIL  %-40s  %6.2fs   (see %s)\n" "$name" "$elapsed" "$logfile"
    FAIL=$((FAIL + 1))
    FAILED_FILES+=("$name")
  fi
done

echo ""
echo "========================================"
echo "Total: $((PASS + FAIL))   Pass: $PASS   Fail: $FAIL"
if [ $FAIL -gt 0 ]; then
  echo "Failed examples:"
  for f in "${FAILED_FILES[@]}"; do
    echo "  - $f"
  done
fi
echo "Logs in: $LOGDIR/"
