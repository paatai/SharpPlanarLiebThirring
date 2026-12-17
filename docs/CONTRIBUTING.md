# Development guidelines

## Setup

```sh
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh
bash /tmp/elan-init.sh -y --default-toolchain none && source ~/.elan/env
lake exe cache get          # Mathlib oleans
lake build LTSmallExp.Statement LTSmallExp.Basic.Bridge   # or just the modules you import
```

The toolchain is pinned in `lean-toolchain` (Lean v4.36.0, Mathlib v4.36.0). A full `lake build`
of the earlier library `LTFixedRank` takes about 20 minutes on 8 cores; build only what you import.
Check a single file with `lake env lean path/to/File.lean`.

The paper source is kept on a separate reference branch (named in each assignment), which is
never merged into `main`; extract it with
`git show origin/<paper-branch>:paper/sharp_planar_LT_small_exponents.tex > /tmp/paper.tex`.

## Git

* Before the first commit in any clone:
  `git config user.name "Paata Ivanishvili"` and
  `git config user.email "ivanishvili.paata@gmail.com"`. Every commit (author and committer) must
  carry exactly this identity; no other e-mail address may appear anywhere (files, commit
  metadata, messages). No `Co-authored-by` or other trailers.
* Commit messages, Lean files, comments, docs and the README describe the mathematics only: no
  names of software assistants, tools or services that produced the code.
* Work on your own topic branch, in your own directory under `LTSmallExp/`.
  Merge `origin/main` into your branch regularly. Push compiling states only.
* Do not edit `Challenge.lean`, `LTSmallExp/Statement.lean` or anything under `LTFixedRank/`.
  Shared files (`LTSmallExp.lean`, `LTSmallExp/Basic/*`, interface files owned by another
  topic) are edited only by their owner; ask for additions.
* Add each new module to the root `LTSmallExp.lean` import list.

## Lean conventions

* Namespace `LTSmallExp`; `autoImplicit` is off; reuse `LTFixedRank` definitions (`kSq`,
  `momentum`, `L1`, `price`, `Exps.p/r/Q`, `freeKernel`, `besselK0`, `bsMul`, `negCount`, `eig`,
  `count`, `H1`, `𝔘`, `IsO1`, dilations) instead of redefining them.
* Asymptotic claims are stated along a sequence `γ_k → 0` with the ultrafilter `𝔘`
  (`∀ᶠ k in 𝔘, …`), or with explicit thresholds; absolute constants are explicit reals or
  existentially quantified before the sequence.
* An interface is a Lean statement with a `sorry` proof whose docstring cites the paper (label and
  line numbers). Replace interface proofs, never weaken interface statements without recording
  why in `docs/paper-gaps.md` and informing the owner of every user of the statement.
* No `axiom`, no `native_decide`, no `sorry` in finished milestones. Allowed axioms of the final
  theorem: `propext`, `Classical.choice`, `Quot.sound`.
* Comments state mathematics, constraints and paper references; no narration of the editing
  process.

## Paper issues

Every gap, false step or imprecision found in the paper goes to `docs/paper-gaps.md`
(append-only), with location, classification (genuine gap / false step / imprecision), the
repair, and the Lean location of the repair.
