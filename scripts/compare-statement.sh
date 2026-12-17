#!/usr/bin/env bash
# Statement comparison against Challenge.lean.
#
# Usage: scripts/compare-statement.sh [interfaces|final] [--paranoid]
#
#   interfaces (default)  target LTSmallExp.main_theorem_of_interfaces in LTSmallExp.Final.Main.
#       1. Lean-level check: its type is the same expression as the type of
#          LTSmallExp.main_theorem in Solution.lean (whose definitions come from
#          LTSmallExp.Statement, the verbatim copy of Challenge.lean's definitions); axioms listed.
#       2. `lake comparator` (official, sandboxed): the challenge is Challenge.lean with the theorem
#          renamed to main_theorem_of_interfaces, compiled outside the project and passed with
#          --challenge-from-export; the solution module LTSmallExp.Final.Main is built and exported
#          in the sandbox. The comparator first compares the statements (and every definition they
#          use), then the axioms, then replays the solution through the kernel(s).
#   final  `lake comparator --config scripts/comparator.json`: theorem LTSmallExp.main_theorem of
#          the module `Solution` against Challenge.lean, permitted axioms propext, Quot.sound,
#          Classical.choice. `Solution` must not import Challenge (see README).
#   --paranoid  also run every external kernel bundled with Lean in the comparator.
#
# Exit status: 0 statement matches and axioms are clean (and the kernels accept);
#              3 statement matches but an axiom outside the permitted list (e.g. sorryAx) is used;
#              1 mismatch or any other failure.
set -uo pipefail
cd "$(dirname "$0")/.."

mode=interfaces
paranoid=()
for a in "$@"; do
  case "$a" in
    interfaces|final) mode="$a" ;;
    --paranoid) paranoid=(--paranoid) ;;
    *) echo "unknown argument: $a" >&2; exit 2 ;;
  esac
done

if ! command -v bwrap > /dev/null; then
  echo "lake comparator needs bubblewrap (bwrap) on PATH" >&2; exit 1
fi
if [ ! -d /run/user ]; then
  echo "the comparator sandbox mounts a tmpfs on /run/user, which must exist (sudo mkdir -p /run/user)" >&2
  exit 1
fi

work=.lake/verify
mkdir -p "$work"
lake build > "$work/build.log" 2>&1 || { tail -20 "$work/build.log" >&2; exit 1; }

# Rejections of `compareAt` (Lake/Check/Compare.lean): a theorem statement, or a constant used by
# it, differs between the challenge and the solution, or is missing from one of them.
mismatch="do not match|does not match|don't match|not found in"

interpret() {
  local log="$1"
  if grep -q "Your solution is okay!" "$log"; then
    echo "COMPARATOR: statement matches, axioms permitted, kernel(s) accept"; return 0
  elif grep -qE "$mismatch" "$log"; then
    echo "COMPARATOR: STATEMENT MISMATCH"; grep -E "$mismatch" "$log"; return 1
  elif grep -q "Illegal axiom detected" "$log"; then
    echo "COMPARATOR: statement matches; axioms not permitted:"; grep "Illegal axiom" "$log"
    return 3
  else
    echo "COMPARATOR: failed (full log in $log)"; grep -i "error" "$log" | tail -5; return 1
  fi
}

targets=(Quot Quot.mk Quot.lift Quot.ind)
extra=(propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod
  Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
  List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)

if [ "$mode" = interfaces ]; then
  { echo "import Solution"; cat scripts/compare-statement.lean.in
    echo "#eval CompareScript.run \`LTSmallExp.main_theorem_of_interfaces"; } > "$work/CompareMain.lean"
  echo "== Lean-level check"
  lake env lean "$work/CompareMain.lean" || exit 1

  echo "== lake comparator"
  sed 's/^theorem main_theorem /theorem main_theorem_of_interfaces /' Challenge.lean \
    > "$work/ChallengeInterfaces.lean"
  grep -q '^theorem main_theorem_of_interfaces ' "$work/ChallengeInterfaces.lean" \
    || { echo "could not rename main_theorem in the challenge copy" >&2; exit 1; }
  lake env lean -o "$work/ChallengeInterfaces.olean" "$work/ChallengeInterfaces.lean" \
    > "$work/challenge-interfaces.log" 2>&1 \
    || { cat "$work/challenge-interfaces.log" >&2; echo "could not compile the challenge copy" >&2; exit 1; }
  lbin="$(lean --print-prefix)/bin"
  env LEAN_PATH="$(lake env printenv LEAN_PATH):$PWD/$work" "$lbin/leanexport" ChallengeInterfaces \
    -- "${targets[@]}" LTSmallExp.main_theorem_of_interfaces "${extra[@]}" \
    > "$work/challenge-interfaces.ndjson" || { echo "could not export the challenge copy" >&2; exit 1; }
  lake comparator --config scripts/comparator-interfaces.json \
    --challenge-from-export "$work/challenge-interfaces.ndjson" "${paranoid[@]}" > "$work/comparator.log" 2>&1
  interpret "$work/comparator.log"
  exit $?
else
  echo "== lake comparator (Challenge vs Solution)"
  lake comparator --config scripts/comparator.json "${paranoid[@]}" > "$work/comparator.log" 2>&1
  interpret "$work/comparator.log"
  exit $?
fi
