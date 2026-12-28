#!/bin/bash
# Two proof checkers written independently of Lean's kernel read the theorems with everything
# they use, mathlib included. Run after python3 build.py. Both come with the Lean toolchain.
#   ./second-kernel.sh export    the proof, the bare statements and the altered statements (needs 3 GB of disk)
#   ./second-kernel.sh compare   con-leche checks the proof and matches it with the bare statements
#   ./second-kernel.sh control   con-leche must refuse the proof for the statements with 3/π
#   ./second-kernel.sh nanoda    nanoda checks the proof
set -o pipefail
cd "$(dirname "$0")"
bin=$HOME/.elan/toolchains/$(sed 's,/,--,;s,:,---,' lean-toolchain)/bin; export PATH=$bin:$PATH
export LEAN_PATH=$PWD/.out LEAN_NUM_THREADS=1
[ "$1" = export ] && for d in "${LEAN_PACKAGE_DIR:-.lake/packages}"/*/.lake/build/lib/lean; do LEAN_PATH=$LEAN_PATH:$(cd "$d" && pwd); done
names="HighDegree.verifiedMain HighDegree.verifiedFixed"; k=.out/kernel; mkdir -p $k
target() { # name, statement of the first theorem, of the second: bare statements, the proofs left open
  printf 'import Challenge\ntheorem HighDegree.verifiedMain : HighDegree.%s := sorry\ntheorem HighDegree.verifiedFixed : HighDegree.%s := sorry\n' $2 $3 > $k/$1.lean
  lean -o $k/$1.olean $k/$1.lean > $k/$1.log && LEAN_PATH=$PWD/$k:$LEAN_PATH leanexport $1 -- $names > $k/$1.ndjson; }
case "$1" in
export) target Target main fixed && target Altered mainThree fixedThree && leanexport High.Final -- $names > $k/proof.ndjson || { echo "FAIL: export"; exit 1; }
  ls -l $k/*.ndjson; shasum -a 256 $k/proof.ndjson ;;
compare) con-leche --jobs=${JOBS:-1} --verified --compare $k/Target.ndjson $k/proof.ndjson 2>&1 | tee $k/compare.log | tail -5 || { echo "FAIL: con-leche"; exit 1; }
  echo "OK: con-leche accepts the proof and the statements are those of Challenge.lean" ;;
control) if con-leche --jobs=${JOBS:-1} --trusted --compare $k/Altered.ndjson $k/proof.ndjson > $k/control.log 2>&1; then echo "FAIL: the altered statements passed"; exit 1; fi
  tail -5 $k/control.log; echo "OK if the line above names a mismatch: the altered statements are refused" ;;
nanoda) echo '{"use_stdin": true, "permitted_axioms": ["propext","Classical.choice","Quot.sound"], "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true, "print_success_message": true, "stack_size_bytes": 268435456, "num_threads": '${JOBS:-1}'}' > $k/nanoda.json
  nanoda_bin $k/nanoda.json < $k/proof.ndjson 2>&1 | tee $k/nanoda.log | tail -5 | cut -c1-300 || { echo "FAIL: nanoda"; exit 1; }
  echo "OK: nanoda accepts the proof" ;;
*) sed -n 2,8p "$0" ;;
esac
