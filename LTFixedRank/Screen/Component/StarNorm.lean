import Mathlib

/-!
# The block algebra of one component, in abstract Hilbert-space form

Paper, Section 3.1. On a real inner product space `E` (later `L²(ℝ²)`) let `B = I - A_k` be a
symmetric operator with inverse `S = S_k`, and let `C` be the charge space (the span of the
normalized square roots of the primitive cells), `Cᗮ` the neutral space. We assume
`B ≥ δ > 0` on `Cᗮ` (neutral positivity, the paper's `D_k ≥ 1 - o(1)`).

Instead of the paper's explicit block objects `D_k, L_k, H_k` we work with

* the *neutral inverse* `X = Q₀ D_k⁻¹ Q₀`, characterized by `X f ∈ Cᗮ` and
  `⟪B (X f), w⟫ = ⟪f, w⟫` for `w ∈ Cᗮ` (`exists_neutralInv`, by Lax–Milgram on `Cᗮ`);
* the charge form `N(f)² = ⟪f, X f⟫ - ⟪f, S f⟫` (the paper's `‖H_k^{-1/2} L_k^* f‖²`, by the
  Schur formula `S_k = Q₀ D_k⁻¹ Q₀ - L_k H_k⁻¹ L_k^*`);
* the star norm `‖f‖_*² = 2 ⟪f, X f⟫ - ⟪f, S f⟫` (`starSq`).

The positivity `H_k > 0` of the paper becomes the *Schur hypothesis*
`∀ y, ∀ ε > 0, ∃ r ∈ Cᗮ, ⟪B (y + r), y + r⟫ ≤ ε`, which follows from an `h₀`-dimensional subspace
on which `B ≤ 0` (`schur_of_nonpos_subspace`), i.e. from the count of negative eigenvalues.

Main results:
* `inner_S_sq_le_starSq`: `⟪f, S g⟫² ≤ ‖f‖_*² ‖g‖_*²`;
* `neg_inner_S_le` (abstract `(capenergy)`): if `⟪f, y⟫² ≤ e ⟪(B_d - B_k) y, y⟫` for all `y`,
  `B_d - B_k ≥ 0` and `B_d` satisfies the Schur hypothesis, then `-⟪f, S_k f⟫ ≤ e`; equivalently
  `N(f)² ≤ e + ⟪f, X f⟫` (`chargeSq_le`), which is the paper's `(capenergy)`;
* `starSq_le_of_inner_S_ge` (exterior bound): `⟪f, S f⟫ ≥ (1 - η)‖f‖²` gives
  `‖f‖_*² ≤ (2/δ - 1 + η) ‖f‖²`;
* `neg_inner_S_le_of_split` (lower half of `(depth)`): for a charge `v` and `v = f + g`,
  `τ⁻¹ = -⟪v, S v⟫ ≤ (√(e + ⟪g, X g⟫) + ‖g‖_*)²` whenever `-⟪f, S f⟫ ≤ e`;
* `inner_sq_le_neg_inner_S_mul` (upper half of `(depth)`): for a charge `v` and any `w`,
  `⟪v, w⟫² ≤ (-⟪v, S v⟫) (⟪B w, X (B w)⟫ - ⟪B w, w⟫)`.
-/

open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank.StarNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cauchy–Schwarz for a symmetric positive semidefinite operator. -/
theorem inner_sq_le_of_psd (T : E →L[ℝ] E) (hsymm : ∀ x y, ⟪x, T y⟫_ℝ = ⟪y, T x⟫_ℝ)
    (hpos : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) (x y : E) :
    ⟪x, T y⟫_ℝ ^ 2 ≤ ⟪x, T x⟫_ℝ * ⟪y, T y⟫_ℝ := by
  have h : ∀ t : ℝ, 0 ≤ ⟪y, T y⟫_ℝ * (t * t) + (2 * ⟪x, T y⟫_ℝ) * t + ⟪x, T x⟫_ℝ := by
    intro t
    have := hpos (x + t • y)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real] at this
    rw [hsymm y x] at this
    nlinarith
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith

/-- `(a - b)² ≤ (p + p')(q + q')` from `a² ≤ pq`, `b² ≤ p'q'`. -/
theorem sub_sq_le_of_sq_le {a b p q p' q' : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hp' : 0 ≤ p')
    (hq' : 0 ≤ q') (ha : a ^ 2 ≤ p * q) (hb : b ^ 2 ≤ p' * q') :
    (a - b) ^ 2 ≤ (p + p') * (q + q') := by
  have h1 : |a| ≤ Real.sqrt p * Real.sqrt q := by
    rw [← Real.sqrt_mul hp, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt ha
  have h2 : |b| ≤ Real.sqrt p' * Real.sqrt q' := by
    rw [← Real.sqrt_mul hp', ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hb
  have e1 := Real.sq_sqrt hp
  have e2 := Real.sq_sqrt hq
  have e3 := Real.sq_sqrt hp'
  have e4 := Real.sq_sqrt hq'
  have hab : |a - b| ≤ Real.sqrt p * Real.sqrt q + Real.sqrt p' * Real.sqrt q' :=
    (abs_sub _ _).trans (add_le_add h1 h2)
  have hs : 0 ≤ Real.sqrt p * Real.sqrt q + Real.sqrt p' * Real.sqrt q' := by positivity
  calc (a - b) ^ 2 = |a - b| ^ 2 := (sq_abs _).symm
    _ ≤ (Real.sqrt p * Real.sqrt q + Real.sqrt p' * Real.sqrt q') ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hab 2
    _ ≤ (p + p') * (q + q') := by
        nlinarith [sq_nonneg (Real.sqrt p * Real.sqrt q' - Real.sqrt p' * Real.sqrt q)]

section Algebra

variable {B S X : E →L[ℝ] E} {C : Submodule ℝ E} {δ : ℝ}

/-- The hypotheses on `B = I - A_k`, its inverse `S`, the neutral space `Cᗮ` and the neutral
inverse `X`. -/
structure Setup (B S X : E →L[ℝ] E) (C : Submodule ℝ E) (δ : ℝ) : Prop where
  symm : ∀ x y, ⟪B x, y⟫_ℝ = ⟪x, B y⟫_ℝ
  right_inv : ∀ g, B (S g) = g
  X_mem : ∀ f, X f ∈ Cᗮ
  X_eq : ∀ f, ∀ w ∈ Cᗮ, ⟪B (X f), w⟫_ℝ = ⟪f, w⟫_ℝ
  δ_pos : 0 < δ
  coercive : ∀ q ∈ Cᗮ, δ * ‖q‖ ^ 2 ≤ ⟪B q, q⟫_ℝ

/-- The Schur hypothesis: the charge Schur complement of `B` is nonpositive. -/
def SchurNonpos (B : E →L[ℝ] E) (C : Submodule ℝ E) : Prop :=
  ∀ y : E, ∀ ε > 0, ∃ r ∈ Cᗮ, ⟪B (y + r), y + r⟫_ℝ ≤ ε

/-- The squared star norm `‖f‖_*² = 2 ⟪f, X f⟫ - ⟪f, S f⟫`. -/
def starSq (S X : E →L[ℝ] E) (f : E) : ℝ := 2 * ⟪f, X f⟫_ℝ - ⟪f, S f⟫_ℝ

/-- The squared charge norm `N(f)² = ⟪f, X f⟫ - ⟪f, S f⟫`. -/
def chargeSq (S X : E →L[ℝ] E) (f : E) : ℝ := ⟪f, X f⟫_ℝ - ⟪f, S f⟫_ℝ

namespace Setup

variable (H : Setup B S X C δ)
include H

theorem inner_X (f g : E) : ⟪f, X g⟫_ℝ = ⟪B (X f), X g⟫_ℝ :=
  (H.X_eq f (X g) (H.X_mem g)).symm

theorem X_symm (f g : E) : ⟪f, X g⟫_ℝ = ⟪g, X f⟫_ℝ := by
  rw [H.inner_X, H.symm, real_inner_comm, ← H.inner_X]

theorem X_nonneg (f : E) : 0 ≤ ⟪f, X f⟫_ℝ := by
  rw [H.inner_X]
  exact le_trans (mul_nonneg H.δ_pos.le (sq_nonneg _)) (H.coercive _ (H.X_mem f))

theorem norm_X_le (f : E) : ‖X f‖ ≤ ‖f‖ / δ := by
  have hc := H.coercive _ (H.X_mem f)
  rw [← H.inner_X, real_inner_comm] at hc
  have hcs := real_inner_le_norm (X f) f
  rw [le_div_iff₀ H.δ_pos]
  rcases eq_or_lt_of_le (norm_nonneg (X f)) with h | h
  · rw [← h]; simp
  · nlinarith

theorem X_le (f : E) : ⟪f, X f⟫_ℝ ≤ ‖f‖ ^ 2 / δ := by
  calc ⟪f, X f⟫_ℝ ≤ ‖f‖ * ‖X f‖ := real_inner_le_norm _ _
    _ ≤ ‖f‖ * (‖f‖ / δ) := mul_le_mul_of_nonneg_left (H.norm_X_le f) (norm_nonneg _)
    _ = ‖f‖ ^ 2 / δ := by ring

/-- Variational form of the neutral inverse. -/
theorem le_X {f q : E} (hq : q ∈ Cᗮ) : 2 * ⟪f, q⟫_ℝ - ⟪B q, q⟫_ℝ ≤ ⟪f, X f⟫_ℝ := by
  have hm : X f - q ∈ Cᗮ := Cᗮ.sub_mem (H.X_mem f) hq
  have h := H.coercive _ hm
  have h0 : 0 ≤ ⟪B (X f - q), X f - q⟫_ℝ := le_trans (by have := H.δ_pos; positivity) h
  have e1 := H.X_eq f q hq
  have e2 : ⟪B q, X f⟫_ℝ = ⟪f, q⟫_ℝ := by rw [H.symm, real_inner_comm, e1]
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, e1, e2, ← H.inner_X] at h0
  linarith

theorem X_eq_zero {v : E} (hv : ∀ w ∈ Cᗮ, ⟪v, w⟫_ℝ = 0) : X v = 0 := by
  have h := H.coercive _ (H.X_mem v)
  rw [← H.inner_X, hv _ (H.X_mem v)] at h
  have : ‖X v‖ ^ 2 ≤ 0 := by
    by_contra hc; push Not at hc; nlinarith [H.δ_pos]
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (X v)])

theorem inner_X_eq_zero {v : E} (hv : ∀ w ∈ Cᗮ, ⟪v, w⟫_ℝ = 0) (g : E) : ⟪v, X g⟫_ℝ = 0 :=
  hv _ (H.X_mem g)

theorem S_symm (f g : E) : ⟪f, S g⟫_ℝ = ⟪g, S f⟫_ℝ := by
  conv_lhs => rw [← H.right_inv f]
  rw [H.symm, H.right_inv, real_inner_comm]

theorem left_inv (x : E) : S (B x) = x := by
  refine ext_inner_left ℝ fun z => ?_
  rw [H.S_symm, H.symm, H.right_inv, real_inner_comm]

/-- `S ≤ X`: the Schur hypothesis gives `⟪f, S f⟫ ≤ ⟪f, X f⟫`. -/
theorem inner_S_le_X (hs : SchurNonpos B C) (f : E) : ⟪f, S f⟫_ℝ ≤ ⟪f, X f⟫_ℝ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨r, hr, hle⟩ := hs (S f) ε hε
  have hX := H.le_X (f := f) (Cᗮ.neg_mem hr)
  have e : ⟪B (S f + r), S f + r⟫_ℝ =
      ⟪f, S f⟫_ℝ + 2 * ⟪f, r⟫_ℝ + ⟪B r, r⟫_ℝ := by
    rw [map_add, H.right_inv, inner_add_left, inner_add_right, inner_add_right, H.symm r (S f),
      H.right_inv, real_inner_comm f r]
    ring
  simp only [map_neg, inner_neg_left, inner_neg_right, neg_neg] at hX
  linarith

theorem chargeSq_nonneg (hs : SchurNonpos B C) (f : E) : 0 ≤ chargeSq S X f := by
  unfold chargeSq; linarith [H.inner_S_le_X hs f]

theorem chargeSq_le_starSq (f : E) : chargeSq S X f ≤ starSq S X f := by
  unfold chargeSq starSq; linarith [H.X_nonneg f]

theorem starSq_nonneg (hs : SchurNonpos B C) (f : E) : 0 ≤ starSq S X f :=
  (H.chargeSq_nonneg hs f).trans (H.chargeSq_le_starSq f)

theorem sub_symm (f g : E) : ⟪f, (X - S) g⟫_ℝ = ⟪g, (X - S) f⟫_ℝ := by
  change ⟪f, X g - S g⟫_ℝ = ⟪g, X f - S f⟫_ℝ
  rw [inner_sub_right, inner_sub_right, H.X_symm f g, H.S_symm f g]

omit H in
theorem chargeSq_eq (f : E) : chargeSq S X f = ⟪f, (X - S) f⟫_ℝ := by
  simp [chargeSq, inner_sub_right]

/-- Cauchy–Schwarz for the charge form. -/
theorem charge_inner_sq_le (hs : SchurNonpos B C) (f g : E) :
    ⟪f, (X - S) g⟫_ℝ ^ 2 ≤ chargeSq S X f * chargeSq S X g := by
  have hp : ∀ x, 0 ≤ ⟪x, (X - S) x⟫_ℝ := fun x => by
    rw [← chargeSq_eq]; exact H.chargeSq_nonneg hs x
  rw [chargeSq_eq, chargeSq_eq]
  exact inner_sq_le_of_psd _ H.sub_symm hp f g

/-- `|⟪f, S_k g⟫| ≤ ‖f‖_* ‖g‖_*`. -/
theorem inner_S_sq_le_starSq (hs : SchurNonpos B C) (f g : E) :
    ⟪f, S g⟫_ℝ ^ 2 ≤ starSq S X f * starSq S X g := by
  have ha := inner_sq_le_of_psd X H.X_symm H.X_nonneg f g
  have hb := H.charge_inner_sq_le hs f g
  have e : ⟪f, S g⟫_ℝ = ⟪f, X g⟫_ℝ - ⟪f, (X - S) g⟫_ℝ := by
    simp [inner_sub_right]
  have h := sub_sq_le_of_sq_le (H.X_nonneg f) (H.X_nonneg g) (H.chargeSq_nonneg hs f)
    (H.chargeSq_nonneg hs g) ha hb
  rw [e]
  convert h using 2 <;> simp [starSq, chargeSq] <;> ring

/-- The exterior bound: `⟪f, S f⟫ ≥ (1 - η) ‖f‖²` gives `‖f‖_*² ≤ (2/δ - 1 + η) ‖f‖²`. -/
theorem starSq_le_of_inner_S_ge {f : E} {η : ℝ} (hf : (1 - η) * ‖f‖ ^ 2 ≤ ⟪f, S f⟫_ℝ) :
    starSq S X f ≤ (2 / δ - 1 + η) * ‖f‖ ^ 2 := by
  have := H.X_le f
  unfold starSq
  have e : (2 / δ - 1 + η) * ‖f‖ ^ 2 = 2 * (‖f‖ ^ 2 / δ) - (1 - η) * ‖f‖ ^ 2 := by ring
  rw [e]; linarith

/-- Triangle inequality for the charge seminorm. -/
theorem sqrt_chargeSq_add_le (hs : SchurNonpos B C) (f g : E) :
    Real.sqrt (chargeSq S X (f + g)) ≤
      Real.sqrt (chargeSq S X f) + Real.sqrt (chargeSq S X g) := by
  have hf := H.chargeSq_nonneg hs f
  have hg := H.chargeSq_nonneg hs g
  have hcs := H.charge_inner_sq_le hs f g
  have e : chargeSq S X (f + g) =
      chargeSq S X f + 2 * ⟪f, (X - S) g⟫_ℝ + chargeSq S X g := by
    rw [chargeSq_eq, chargeSq_eq, chargeSq_eq, map_add, inner_add_left, inner_add_right,
      inner_add_right, H.sub_symm g f]
    ring
  have hb : ⟪f, (X - S) g⟫_ℝ ≤ Real.sqrt (chargeSq S X f) * Real.sqrt (chargeSq S X g) := by
    rw [← Real.sqrt_mul hf]
    exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs)
  rw [Real.sqrt_le_left (by positivity), e]
  nlinarith [Real.sq_sqrt hf, Real.sq_sqrt hg]

/-- Lower half of `(depth)`, abstract form. For a charge `v` (orthogonal to `Cᗮ`) split as
`v = f + g` with `-⟪f, S f⟫ ≤ e` (from `(capenergy)`), the depth `τ = (-⟪v, S v⟫)⁻¹` satisfies
`τ⁻¹ ≤ (√(e + ⟪g, X g⟫) + ‖g‖_*)²`. -/
theorem neg_inner_S_le_of_split (hs : SchurNonpos B C) {v f g : E}
    (hv : ∀ w ∈ Cᗮ, ⟪v, w⟫_ℝ = 0) (hfg : v = f + g) {e : ℝ} (hf : -⟪f, S f⟫_ℝ ≤ e) :
    -⟪v, S v⟫_ℝ ≤ (Real.sqrt (e + ⟪g, X g⟫_ℝ) + Real.sqrt (starSq S X g)) ^ 2 := by
  have hXv := H.X_eq_zero hv
  have hv' : chargeSq S X v = -⟪v, S v⟫_ℝ := by simp [chargeSq, hXv]
  have hXf : ⟪f, X f⟫_ℝ = ⟪g, X g⟫_ℝ := by
    have hf' : f = v - g := by rw [hfg]; abel
    rw [hf', map_sub, hXv, zero_sub, inner_neg_right, inner_sub_left, H.inner_X_eq_zero hv g]
    ring
  have h1 : chargeSq S X f ≤ e + ⟪g, X g⟫_ℝ := by unfold chargeSq; linarith
  have h2 := H.chargeSq_le_starSq g
  have htri := H.sqrt_chargeSq_add_le hs f g
  rw [← hfg, hv'] at htri
  have hpos : 0 ≤ -⟪v, S v⟫_ℝ := by rw [← hv']; exact H.chargeSq_nonneg hs v
  calc -⟪v, S v⟫_ℝ = Real.sqrt (-⟪v, S v⟫_ℝ) ^ 2 := (Real.sq_sqrt hpos).symm
    _ ≤ (Real.sqrt (e + ⟪g, X g⟫_ℝ) + Real.sqrt (starSq S X g)) ^ 2 := by
        refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (htri.trans ?_) 2
        exact add_le_add (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2)

/-- Upper half of `(depth)`, abstract form: for a charge `v` and any `w`,
`⟪v, w⟫² ≤ (-⟪v, S v⟫) (⟪B w, X (B w)⟫ - ⟪B w, w⟫)`. The last factor is the paper's
`⟨w, H_k w⟩`: the diagonal term `⟨w, (A_k - I) w⟩` plus the neutral-completion correction
`⟨Q₀ A_k w, D_k⁻¹ Q₀ A_k w⟩`. -/
theorem inner_sq_le_neg_inner_S_mul (hs : SchurNonpos B C) {v : E}
    (hv : ∀ w ∈ Cᗮ, ⟪v, w⟫_ℝ = 0) (w : E) :
    ⟪v, w⟫_ℝ ^ 2 ≤ (-⟪v, S v⟫_ℝ) * (⟪B w, X (B w)⟫_ℝ - ⟪B w, w⟫_ℝ) := by
  set y := w - X (B w) with hy
  have hBy : ∀ q ∈ Cᗮ, ⟪B y, q⟫_ℝ = 0 := by
    intro q hq
    rw [hy, map_sub, inner_sub_left, H.X_eq _ q hq, sub_self]
  have hXh : X (B y) = 0 := H.X_eq_zero hBy
  have hSh : S (B y) = y := H.left_inv y
  have hcs := H.charge_inner_sq_le hs v (B y)
  have e1 : ⟪v, (X - S) (B y)⟫_ℝ = -⟪v, w⟫_ℝ := by
    have : (X - S) (B y) = X (B y) - S (B y) := rfl
    rw [this, hXh, hSh, zero_sub, inner_neg_right, hy, inner_sub_right, H.inner_X_eq_zero hv,
      sub_zero]
  have e2 : chargeSq S X v = -⟪v, S v⟫_ℝ := by simp [chargeSq, H.X_eq_zero hv]
  have e3 : chargeSq S X (B y) = ⟪B w, X (B w)⟫_ℝ - ⟪B w, w⟫_ℝ := by
    have hyy : ⟪B y, y⟫_ℝ = ⟪B y, w⟫_ℝ := by
      rw [hy, inner_sub_right, hBy _ (H.X_mem _), sub_zero]
    simp only [chargeSq, hXh, hSh, inner_zero_right, zero_sub]
    rw [hyy, hy, map_sub, inner_sub_left, H.symm (X (B w)) w, real_inner_comm (X (B w)) (B w)]
    ring
  rw [e1, e2, e3] at hcs
  simpa using hcs

/-- `⟪f, X f⟫` only sees the neutral part: adding a charge `c` does not change it. -/
theorem inner_X_add_charge {c : E} (hc : ∀ w ∈ Cᗮ, ⟪c, w⟫_ℝ = 0) (f : E) :
    ⟪f + c, X (f + c)⟫_ℝ = ⟪f, X f⟫_ℝ := by
  rw [map_add, H.X_eq_zero hc, add_zero, inner_add_left, hc _ (H.X_mem f), add_zero]

/-- Upper half of `(depth)` with the neutral completion bounded by the neutral part `e` of
`B w`: if `B w = c - e` with `c` a charge, then
`⟪v, w⟫² ≤ (-⟪v, S v⟫) (‖e‖²/δ - ⟪B w, w⟫)`. -/
theorem inner_sq_le_of_neutral_part (hs : SchurNonpos B C) {v : E}
    (hv : ∀ w ∈ Cᗮ, ⟪v, w⟫_ℝ = 0) {w c e : E} (hc : ∀ q ∈ Cᗮ, ⟪c, q⟫_ℝ = 0)
    (hw : B w = c - e) :
    ⟪v, w⟫_ℝ ^ 2 ≤ (-⟪v, S v⟫_ℝ) * (‖e‖ ^ 2 / δ - ⟪B w, w⟫_ℝ) := by
  have h := H.inner_sq_le_neg_inner_S_mul hs hv w
  have hX : ⟪B w, X (B w)⟫_ℝ ≤ ‖e‖ ^ 2 / δ := by
    have e1 : B w = -e + c := by rw [hw]; abel
    rw [e1, H.inner_X_add_charge hc]
    have := H.X_le (-e)
    rwa [norm_neg] at this
  have hpos : 0 ≤ -⟪v, S v⟫_ℝ := by
    have := H.chargeSq_nonneg hs v
    simpa [chargeSq, H.X_eq_zero hv] using this
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hpos)

end Setup

/-- Abstract `(capenergy)`. Let `B_k` be symmetric, nonnegative on `Cᗮ`, with `B_k x = f`; let
`B_d ≥ B_k` satisfy the Schur hypothesis, and suppose `⟪f, y⟫² ≤ e ⟪(B_d - B_k) y, y⟫` for all
`y` (Fourier Cauchy–Schwarz with `Θ = A_k - A_d`). Then `-⟪f, x⟫ ≤ e`, i.e.
`-⟪f, S_k f⟫ ≤ e`. -/
theorem neg_inner_le_of_schur {Bk Bd : E →L[ℝ] E} (hBk : ∀ x y, ⟪Bk x, y⟫_ℝ = ⟪x, Bk y⟫_ℝ)
    (hpos : ∀ r ∈ Cᗮ, 0 ≤ ⟪Bk r, r⟫_ℝ) (hs : SchurNonpos Bd C)
    (hΘ : ∀ y, ⟪Bk y, y⟫_ℝ ≤ ⟪Bd y, y⟫_ℝ) {f x : E} (hx : Bk x = f) {e : ℝ} (he : 0 ≤ e)
    (hf : ∀ y, ⟪f, y⟫_ℝ ^ 2 ≤ e * (⟪Bd y, y⟫_ℝ - ⟪Bk y, y⟫_ℝ)) : -⟪f, x⟫_ℝ ≤ e := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨r, hr, hle⟩ := hs x ε hε
  set z := x + r
  have e1 : ⟪Bk z, z⟫_ℝ - 2 * ⟪f, z⟫_ℝ = -⟪f, x⟫_ℝ + ⟪Bk r, r⟫_ℝ := by
    simp only [z, map_add, inner_add_left, inner_add_right, ← hx]
    rw [hBk r x, real_inner_comm (Bk x) r]
    ring
  have hθ := hΘ z
  have hfz := hf z
  have key : -2 * ⟪f, z⟫_ℝ - (⟪Bd z, z⟫_ℝ - ⟪Bk z, z⟫_ℝ) ≤ e := by
    nlinarith [sq_nonneg (⟪f, z⟫_ℝ + e), sq_nonneg (⟪Bd z, z⟫_ℝ - ⟪Bk z, z⟫_ℝ - e)]
  have := hpos r hr
  linarith

/-- `(capenergy)` in the paper's form `N(f)² ≤ e + ‖D_k^{-1/2} Q₀ f‖²`. -/
theorem chargeSq_le {S X : E →L[ℝ] E} {f : E} {e : ℝ} (h : -⟪f, S f⟫_ℝ ≤ e) :
    chargeSq S X f ≤ e + ⟪f, X f⟫_ℝ := by
  unfold chargeSq; linarith

/-- The Schur hypothesis from the count: if `B ≤ 0` on a subspace `N` with
`dim N ≥ dim C` and `B > 0` on `Cᗮ \ 0`, then the charge Schur complement is nonpositive. -/
theorem schur_of_nonpos_subspace [C.HasOrthogonalProjection] [FiniteDimensional ℝ C]
    (N : Submodule ℝ E) [FiniteDimensional ℝ N] (hdim : Module.finrank ℝ C ≤ Module.finrank ℝ N)
    (hN : ∀ n ∈ N, ⟪B n, n⟫_ℝ ≤ 0) (hpos : ∀ q ∈ Cᗮ, q ≠ 0 → 0 < ⟪B q, q⟫_ℝ) :
    SchurNonpos B C := by
  let π : N →ₗ[ℝ] C := C.orthogonalProjectionOnto.toLinearMap.comp N.subtype
  have hinj : Function.Injective π := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro n hn
    have h0 : C.orthogonalProjectionOnto (n : E) = 0 := hn
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff] at h0
    by_contra hne
    have hne' : (n : E) ≠ 0 := fun h => hne (Subtype.ext h)
    exact absurd (hN n n.2) (not_le.mpr (hpos _ h0 hne'))
  have hsurj : Function.Surjective π := by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm hle hdim)).mp
      hinj
  intro y ε hε
  obtain ⟨n, hn⟩ := hsurj (C.orthogonalProjectionOnto y)
  refine ⟨(n : E) - y, ?_, ?_⟩
  · rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff, map_sub]
    have : C.orthogonalProjectionOnto (n : E) = C.orthogonalProjectionOnto y := hn
    rw [this, sub_self]
  · rw [add_sub_cancel]
    exact (hN n n.2).trans hε.le

/-- The neutral inverse exists (Lax–Milgram on the neutral space). -/
theorem exists_neutralInv [CompleteSpace E] (B : E →L[ℝ] E) (C : Submodule ℝ E) {δ : ℝ}
    (hδ : 0 < δ) (hcoer : ∀ q ∈ Cᗮ, δ * ‖q‖ ^ 2 ≤ ⟪B q, q⟫_ℝ) :
    ∃ X : E →L[ℝ] E, (∀ f, X f ∈ Cᗮ) ∧ ∀ f, ∀ w ∈ Cᗮ, ⟪B (X f), w⟫_ℝ = ⟪f, w⟫_ℝ := by
  let b₀ : Cᗮ →ₗ[ℝ] Cᗮ →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun q q' : Cᗮ => ⟪B q, q'⟫_ℝ)
      (fun a a' c => by simp [inner_add_left])
      (fun t a c => by simp [inner_smul_left])
      (fun a c c' => by simp [inner_add_right])
      (fun t a c => by simp [inner_smul_right])
  let b : Cᗮ →L[ℝ] Cᗮ →L[ℝ] ℝ := b₀.mkContinuous₂ ‖B‖ fun q q' => by
    simp only [b₀, LinearMap.mk₂_apply, Real.norm_eq_abs]
    have h1 := abs_real_inner_le_norm (B q) (q' : E)
    have h2 := B.le_opNorm (q : E)
    have e1 : ‖(q : E)‖ = ‖q‖ := rfl
    have e2 : ‖(q' : E)‖ = ‖q'‖ := rfl
    rw [e1] at h2
    rw [e2] at h1
    nlinarith [norm_nonneg q', norm_nonneg (B q)]
  have hb : IsCoercive b := ⟨δ, hδ, fun q => by
    simp only [b, b₀, LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply]
    have := hcoer q q.2
    have e : ‖q‖ = ‖(q : E)‖ := rfl
    rw [e]; nlinarith⟩
  let L := hb.continuousLinearEquivOfBilin
  refine ⟨Cᗮ.subtypeL.comp ((L.symm : Cᗮ →L[ℝ] Cᗮ).comp Cᗮ.orthogonalProjectionOnto),
    fun f => (L.symm (Cᗮ.orthogonalProjectionOnto f)).2, fun f w hw => ?_⟩
  have h := hb.continuousLinearEquivOfBilin_apply (L.symm (Cᗮ.orthogonalProjectionOnto f)) ⟨w, hw⟩
  rw [show hb.continuousLinearEquivOfBilin (L.symm (Cᗮ.orthogonalProjectionOnto f)) =
    Cᗮ.orthogonalProjectionOnto f from L.apply_symm_apply _] at h
  simp only [b, b₀, LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply] at h
  change ⟪B (L.symm (Cᗮ.orthogonalProjectionOnto f) : E), w⟫_ℝ = ⟪f, w⟫_ℝ
  rw [← h, Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply]
  have := Cᗮ.starProjection_inner_eq_zero f w hw
  rw [inner_sub_left] at this
  linarith

end Algebra

end LTFixedRank.StarNorm
