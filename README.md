# The sharp Lieb–Thirring inequality in two dimensions at small exponents

A Lean 4 + Mathlib formalization of Theorem 1 of R. L. Frank and P. Ivanisvili,
*The sharp Lieb–Thirring inequality in two dimensions at small exponents*.

Formalization curated by Rupert L. Frank and Paata Ivanisvili. Paper by Rupert L. Frank and Paata Ivanisvili.

The repository also contains, unchanged, the library `LTFixedRank` of the earlier formalization of
Theorem 1.1 of *The sharp planar Lieb–Thirring inequality at fixed rank for small exponents*
(for each `N` there is `γ_N > 0` with `L_N = L_1`), whose variational eigenvalue definitions,
Birman–Schwinger and Bessel facts, form domains and matrix tools are reused here. Its top-level
statement and proof are kept in [`FixedRank/`](FixedRank).

## The statement

Fix $\gamma>0$ and put $p=1+\gamma$, $r=2\gamma$. For $0\ne V\ge 0$, $V\in L^p(\mathbb R^2)$, let
$-k_1^2\le -k_2^2\le\cdots$ be the negative eigenvalues of $-\Delta-V$ on $\mathbb R^2$, counted
with multiplicity and completed with zeros. For $1\le n\le\infty$ let

$$
M_n(V)=\sum_{j\le n}k_j(V)^{r},\qquad
L_n=L^{(n)}_{\gamma,2}=\sup_{0\ne V\ge 0,\ V\in L^p}\frac{M_n(V)}{\int_{\mathbb R^2}V^p},
$$

where for $n=\infty$ the sum runs over all negative eigenvalues.

**Theorem 1.** There is an absolute $\gamma_0>0$ such that $L_n=L_1$ for all $0<\gamma<\gamma_0$
and all $1\le n\le\infty$ (and these constants are finite).

The Lean statement is `LTSmallExp.main_theorem` in [`Challenge.lean`](Challenge.lean), which
imports Mathlib only:

```lean
theorem main_theorem :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ < γ₀ →
      L 1 γ ≠ ⊤ ∧ ∀ n : ℕ∞, 1 ≤ n → L n γ = L 1 γ
```

Here `n : ℕ∞ = ℕ ∪ {∞}`, so the single statement covers every finite rank `n ≥ 1` and `n = ⊤`,
the full sum over all negative eigenvalues. The threshold `γ₀` does not depend on `n`. The
constants are defined in `ℝ≥0∞`, so the conjunct `L 1 γ ≠ ⊤` is included: in the paper all $L_n$
are real numbers, and without it the equality would hold trivially if both sides were $\infty$.

The proof is the theorem `LTSmallExp.main_theorem` in `Solution.lean`. The library does
not import `Challenge.lean`: its definitions are a verbatim copy in
[`LTSmallExp/Statement.lean`](LTSmallExp/Statement.lean), and the Lake comparator checks that the
statement of `Solution`'s theorem and every definition it uses coincide with `Challenge.lean`.

## The definitions and why they match the paper

The definitions are those of the fixed-rank statement, with the moment extended to $n=\infty$.

* **Plane.** `Plane = EuclideanSpace ℝ (Fin 2)` with its Lebesgue measure `volume`. On a
  Euclidean space the operator norm of `fderiv ℝ f x` equals the Euclidean length of the gradient,
  so `‖fderiv ℝ f x‖ ^ 2 = |∇f(x)|²`.
* **Test functions.** `testFunctions` is the subspace of real-valued smooth compactly supported
  functions $C_c^\infty(\mathbb R^2;\mathbb R)$.
* **Quadratic form.** `energy V f` $=q_V(f)=\int|\nabla f|^2-\int V f^2$ and `massSq f`
  $=\|f\|_2^2$. For a test function and $V\in L^p\subset L^1_{\mathrm{loc}}$ both integrands are
  integrable and $\|f\|_2^2>0$ when $f\ne0$, so the Bochner integrals and the division are never
  the junk value $0$.
* **Eigenvalues by min–max.** For $j\ge1$,
  $$k_j^2=\sup_{\substack{F\subset C_c^\infty\\ \dim F=j}}\ \inf_{0\ne f\in F}
  \Big(-\frac{q_V(f)}{\|f\|_2^2}\Big)_+\in[0,\infty],$$
  valued in `ℝ≥0∞` (`kSq V j`). Since $(\cdot)_+$ is monotone and continuous,
  $\max(0,-\inf_F\sup_f R)=\sup_F\inf_f\max(0,-R)$, so this is $\max(0,-\lambda_j)$ with
  $\lambda_j=\inf_{\dim F=j}\sup_{0\ne f\in F}q_V(f)/\|f\|_2^2$ the $j$-th Courant–Fischer value.
  Working in `ℝ≥0∞` avoids `sInf`/`sSup` of unbounded or empty sets of reals.
* **Why min–max gives the paper's $k_j$.** For $V\in L^p(\mathbb R^2)$, $p>1$, the form
  $\int V f^2$ is infinitesimally form-bounded with respect to $\int|\nabla f|^2$ (Hölder and the
  Sobolev embedding $H^1(\mathbb R^2)\subset L^{2p'}$), so $-\Delta-V$ is defined as a form sum on
  $H^1(\mathbb R^2)$, and $V$ is relatively form-compact, so the essential spectrum is $[0,\infty)$.
  By the min–max principle the values $\lambda_j$ are the eigenvalues below $0$ in increasing
  order, repeated with multiplicity, and equal $\inf\sigma_{\mathrm{ess}}=0$ once the negative
  eigenvalues are exhausted. Hence $\max(0,-\lambda_j)=k_j^2$ with the paper's convention
  "counted with multiplicity and completed with zeros".
* **Form core.** $C_c^\infty(\mathbb R^2)$ is dense in $H^1(\mathbb R^2)$ and $q_V$ is continuous in
  the $H^1$ norm by the form bound, so it is a form core: the min–max values over
  $C_c^\infty$ coincide with those over $H^1$.
* **Real test functions.** The paper's operator acts on complex functions. For real $V$,
  $q_V(u+iv)=q_V(u)+q_V(v)$, the operator commutes with complex conjugation, and eigenspaces have
  real orthonormal bases (the paper itself uses real eigenfunctions), so real and complex
  min–max values coincide.
* **Potentials.** `Admissible γ V`: `V` measurable, `V ≥ 0`, `V ∈ Lᵖ` with `p = 1+γ`, and `V` not
  a.e. zero. All quantities depend only on the a.e. class of `V`, so this is the paper's class of
  `0 ≠ V ≥ 0`, `V ∈ Lᵖ`.
* **The moments, including $n=\infty$.** `momentSum n γ V`
  $=\sum_{1\le j\le n}(k_j^2)^\gamma=\sum_{j\le n}k_j^{2\gamma}$ for `n : ℕ∞`, written as the
  `ℝ≥0∞`-valued series `∑' j : ℕ, if 1 ≤ j ∧ (j : ℕ∞) ≤ n then kSq V j ^ γ else 0`. For finite `n`
  only the terms $j=1,\dots,n$ are nonzero, so this is the finite sum $M_n(V)$. For `n = ⊤` it is
  $\sum_{j\ge1}k_j^{2\gamma}$; the completing zeros contribute $0^\gamma=0$ (as $\gamma>0$), so it
  is exactly the sum over all negative eigenvalues counted with multiplicity, $M_\infty(V)$. A
  series of nonnegative terms in `ℝ≥0∞` is the supremum of its partial sums, so no convergence
  hypothesis is hidden; in particular $M_\infty=\sup_n M_n$, which is the paper's "monotone
  convergence".
* **The constant.** `potentialNorm γ V` $=\int V^{1+\gamma}$ (a lower Lebesgue integral, nonzero
  and finite for admissible $V$), and `L n γ` is the supremum of the quotient in `ℝ≥0∞`. The main
  theorem asserts `L 1 γ ≠ ⊤` together with the equalities, so it is equality of the paper's real
  constants $L_n=L_1$ for every $1\le n\le\infty$, with one threshold $\gamma_0$ for all $n$.

## Building and checking

### Building

Install [elan](https://github.com/leanprover/elan); it selects the toolchain pinned in
`lean-toolchain` (Lean v4.36.0, with Mathlib v4.36.0 pinned in `lakefile.toml`). Then, in the
repository root,

```sh
lake exe cache get   # compiled Mathlib
lake build           # all default targets
```

`lake build` builds the default targets `LTFixedRank`, `FixedRank`, `LTSmallExp`, `Challenge`,
`Sanity` and `Solution`. With Mathlib from the cache this takes about 35 minutes of wall time on
8 cores. `lake build LTSmallExp` builds one library together
with the modules it imports; once the imports of a file are built, the file alone is checked with
`lake env lean path/to/File.lean`.

The build warns about the two declarations using `sorry`: `main_theorem` in `Challenge.lean` and
in `FixedRank/Challenge.lean`, which are statements only; their proofs are in `Solution.lean` and
`FixedRank/Solution.lean`. The other warnings (deprecations, unused variables and other linter
messages, suggestions to use the module system) come mostly from the earlier library; none of them
concerns the soundness of the proof.

### Checking

Three scripts in [`scripts/`](scripts) check the result. Each first runs `lake build` and keeps
its logs and intermediate files in `.lake/verify/`.

**The sandbox.** `lake comparator` and `lake check` evaluate, build and export the project inside a
[bubblewrap](https://github.com/containers/bubblewrap) sandbox without network: `/` is bound
read-only, empty file systems are mounted on the home directories, `/tmp`, `/run`, `/run/user`
and `/var`, and the toolchain and the project are bound back in. This needs `bwrap` on the `PATH`,
unprivileged user namespaces (or `bwrap` installed setuid root), and an existing directory
`/run/user`, since a mount point cannot be created in the read-only root. On Debian or Ubuntu:

```sh
sudo apt-get install -y bubblewrap
sudo mkdir -p /run/user
bwrap --ro-bind / / --dev /dev --proc /proc --tmpfs /run/user --unshare-all true && echo sandbox OK
```

**The statement: `scripts/compare-statement.sh [interfaces|final] [--paranoid]`.**

* `final` runs `lake comparator --config scripts/comparator.json`. It checks that
  `LTSmallExp.main_theorem` in `Solution.lean` has the statement of `Challenge.lean`, comparing the
  two statements and, transitively, every constant they use (types and values); then that the
  proof uses no axiom besides `propext`, `Quot.sound` and `Classical.choice`; then it replays the
  proof through the kernel. This is the authoritative check of the final theorem.
* `interfaces` (the default) does the same for `LTSmallExp.main_theorem_of_interfaces` in
  `LTSmallExp/Final/Main.lean`, against a copy of `Challenge.lean` in which the theorem is renamed,
  after a quick check without sandbox that the two theorems have literally the same type.
* `--paranoid` also runs every external kernel bundled with Lean (`leanchecker-paranoid`,
  `lean4lean`, `nanoda`, `con-leche`, `con-ron`).

The exit status is 0 if the statement matches, the axioms are permitted and the kernels accept;
3 if the statement matches but an axiom outside the list, such as `sorryAx`, is used; and 1 for a
mismatch or any other failure. The comparator's output is in `.lake/verify/comparator.log`. At
present both modes end, after about ten minutes on a built project, with

```
COMPARATOR: statement matches, axioms permitted, kernel(s) accept
```

and exit status 0.

**The `sorry` dashboard: `scripts/report.sh [--clean-build] [-o FILE]`.** A Markdown report, on
standard output or in `FILE` and always in `.lake/verify/report.md`, listing

* every declaration of `LTFixedRank`, `LTSmallExp`, `Solution.lean` and `Sanity.lean` that uses
  `sorry` directly, with its file and line, marked when `LTSmallExp.main_theorem` depends on it
  (the challenge files are not imported);
* every `axiom` and `native_decide`, in the compiled environment and in the sources;
* the axioms of `LTSmallExp.main_theorem`.

`--clean-build` deletes the project's build outputs (not Mathlib's) and reports the time of the
rebuild. Without it the script takes about 40 seconds on a built project. At present no
declaration uses `sorry`, there is no `axiom` and no `native_decide`, and
`LTSmallExp.main_theorem` depends only on `propext`, `Classical.choice` and `Quot.sound`.

**The kernel replay: `scripts/kernel-check.sh [--fresh MODULE] [--paranoid]`.** Replays every
module of the default targets through the kernel with the toolchain's `leanchecker`: the
declarations of the module are added again, one by one, to the environment of its imports. There
is one process per module, `JOBS` of them in parallel (by default half the cores); a module whose
name is a prefix of another module's name goes through `scripts/ReplayModule.lean`, since
`leanchecker M` checks every module whose name starts with `M`. At present (1135 modules) the
replay takes about 17 minutes on 8 cores with `JOBS=6` (each process needs about 1 GB of memory).

* `--fresh MODULE` also replays `MODULE` together with all its imports, Mathlib included, into an
  empty environment. Every module of the project imports all of Mathlib, so this runs on one core
  for a long time: about 35 minutes, with 7.5 GB of memory, for `LTSmallExp.Basic.Bridge`.
* `--paranoid` also exports `LTSmallExp.main_theorem` with all its dependencies and checks the
  export in the sandbox with Lean's kernel and every bundled external checker
  (`lake check --from-export … --paranoid`), rejecting any axiom other than the three standard
  ones. At present every one of them accepts the export (about 96,000 declarations, 1.4 GB),
  which uses only `propext`, `Quot.sound` and `Classical.choice`. This part takes about
  33 minutes.

The exit status is 0 if every check succeeds and 1 otherwise; failing modules are listed, with
their output in `.lake/verify/kernel-check/`.

## Status

Complete. `LTSmallExp.main_theorem` in `Solution.lean` proves Theorem 1 with exactly the
statement of `Challenge.lean`. No declaration of the libraries, `Sanity.lean` or `Solution.lean`
uses `sorry`, and the proof depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`. Both modes of `scripts/compare-statement.sh` and `scripts/kernel-check.sh
--paranoid` succeed. The plan, milestones and the log of issues found in the paper are in
[`docs/`](docs).
