#!/usr/bin/env bash
# Kernel re-check of the whole library with the toolchain's `leanchecker` (lean4checker, shipped
# with Lean since v4.35): every declaration of every module of LTFixedRank, LTSmallExp, FixedRank, Challenge, Sanity and
# Solution is
# replayed through the kernel on top of the environment of its imports.
#
# One `leanchecker` process per module: in v4.36 a single `leanchecker` invocation covering two or
# more modules segfaults (each replay task frees the shared imported regions when it finishes),
# while every module passes on its own. `leanchecker M` checks all modules with prefix `M`, so for
# a module that is a proper prefix of another module name (e.g. LTFixedRank.Basic and
# LTFixedRank.Basic.Exponents) the same per-module replay is run by scripts/ReplayModule.lean.
# Set JOBS to change the number of parallel processes. The output of each replay is kept in
# .lake/verify/kernel-check/MODULE.log.
#
# Usage: scripts/kernel-check.sh [--fresh MODULE] [--paranoid]
#   --fresh MODULE  additionally replay MODULE together with all of its imports (Mathlib
#                   included) into an empty environment (`leanchecker --fresh`, single module)
#   --paranoid      additionally export LTSmallExp.main_theorem from Solution with its
#                   dependencies (`leanexport`) and run `lake check --from-export … --paranoid`:
#                   replay by Lean's kernel and by every bundled external checker
#                   (leanchecker-paranoid, lean4lean, nanoda, con-leche, con-ron), and rejection of
#                   any axiom other than propext, Classical.choice, Quot.sound. Challenge is not
#                   exported (it keeps its `sorry`). Slow: the export includes the Mathlib
#                   dependencies of the theorem.
set -euo pipefail
cd "$(dirname "$0")/.."

fresh=""
paranoid=0
while [ $# -gt 0 ]; do
  case "$1" in
    --fresh) fresh="$2"; shift ;;
    --paranoid) paranoid=1 ;;
    *) echo "unknown argument: $1" >&2; exit 2 ;;
  esac
  shift
done

work=.lake/verify
mkdir -p "$work"
lake build > "$work/kernel-check-build.log" 2>&1 || { tail -20 "$work/kernel-check-build.log" >&2; exit 1; }

modules=$( { echo Challenge; echo Sanity; echo Solution; echo LTFixedRank; echo LTSmallExp
  find .lake/build/lib/lean/LTFixedRank .lake/build/lib/lean/LTSmallExp .lake/build/lib/lean/FixedRank -name '*.olean' | sed 's|^.lake/build/lib/lean/||; s|\.olean$||; s|/|.|g'
} | sort -u)
count=$(echo "$modules" | wc -l)
jobs=${JOBS:-$(( $(nproc) / 2 > 0 ? $(nproc) / 2 : 1 ))}
start=$(date +%s)
echo "leanchecker: replaying $count modules ($jobs parallel processes)"
export KC_LIST="$work/kernel-check-modules.txt" KC_LOGS="$work/kernel-check"
printf '%s\n' "$modules" > "$KC_LIST"
rm -rf "$KC_LOGS"
mkdir -p "$KC_LOGS"
check_one() {
  m="$1"
  if grep -q "^$m\." "$KC_LIST"; then
    lake env lean --run scripts/ReplayModule.lean "$m" > "$KC_LOGS/$m.log" 2>&1 || echo "$m"
  else
    lake env leanchecker "$m" > "$KC_LOGS/$m.log" 2>&1 || echo "$m"
  fi
}
export -f check_one
failed=$(echo "$modules" | xargs -P "$jobs" -I{} bash -c 'check_one "{}"')
if [ -n "$failed" ]; then
  echo "leanchecker: FAILED on (output in $KC_LOGS/MODULE.log):"; echo "$failed"; exit 1
fi
echo "leanchecker: OK, $count modules ($(( $(date +%s) - start )) s)"

if [ -n "$fresh" ]; then
  start=$(date +%s)
  echo "leanchecker --fresh $fresh"
  lake env leanchecker --fresh "$fresh"
  echo "leanchecker --fresh: OK ($(( $(date +%s) - start )) s)"
fi

if [ "$paranoid" = 1 ]; then
  # `lake check` without an export would export all default targets into one environment, where
  # Challenge (with its intentional `sorry`) and Solution/LTSmallExp.Statement define the same
  # names. Replay Solution alone: export LTSmallExp.main_theorem with its dependencies and check
  # the export with every bundled kernel, rejecting any axiom other than the standard three.
  start=$(date +%s)
  lbin="$(lean --print-prefix)/bin"
  env LEAN_PATH="$(lake env printenv LEAN_PATH)" "$lbin/leanexport" Solution -- \
    Quot Quot.mk Quot.lift Quot.ind LTSmallExp.main_theorem propext Quot.sound Classical.choice \
    Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor \
    Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String \
    String.mk Char optParam autoParam semiOutParam outParam > "$work/solution.ndjson"
  echo "lake check --paranoid: export of Solution ($(wc -c < "$work/solution.ndjson") bytes)"
  lake check --from-export "$work/solution.ndjson" --paranoid
  echo "lake check --paranoid: OK ($(( $(date +%s) - start )) s)"
fi
