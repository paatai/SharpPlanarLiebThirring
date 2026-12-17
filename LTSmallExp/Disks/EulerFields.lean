import LTSmallExp.Foundations.SrcPotCont
import LTSmallExp.Variation.LocalProblem
import LTFixedRank.Optimizer.FirstVariation
import LTFixedRank.Optimizer.Regularity.Decay

/-!
# The Euler fields and the two-sided bound (el) (paper, lines 291–307)

Let `Z` solve the local problem of rank `n` (`LocalProblem g n Cs lam ε Z`) with `0 < g ≤ 1` and
`ε < 1/2`; put `p = 1 + g` and `λ_± = λ ± ε`. Then `n ≥ 1`, the number `m` of indices `j ≤ n`
with `k_j(Z) > 0` is at least `1`, and for real `L²`-orthonormal eigenfunctions `u_1, …, u_m` of
`-Δ - Z` at the levels `-k_j²`, `0 < k_j ≤ k_1 = 1`, the fields

    f_j(y) = k_j^{g-1} ∫ G_{k_j}(y - z) Z(z) u_j(z) dz,

the continuous representatives of `k_j^{g-1} u_j`, are bounded, lie in `L²`, and satisfy
`∫ f_i f_j = k_i^{2(g-1)} δ_{ij}`, `f_j = G_{k_j}(Z f_j)` and

    p λ₋ L₁ Z^g ≤ g Σ_j f_j² ≤ p λ₊ L₁ Z^g  (a.e.)    (`el_fields`).

* `n ≥ 1`: for `n = 0` all moments vanish, and (vp), (lip) with `Y = 0` give
  `0 ≥ C_*(Z) - C_*(0) ≥ λ₋ 𝒫(Z) > 0` (`LocalProblem.one_le_rank`).
* Compression: for `W ∈ Lᵖ`, `M_n(Z + tW)` is at least the moment `ψ(t)` of the compression of
  `-Δ - (Z + tW)` to the span of the `u_j`, and `ψ(0) = M_n(Z)`, `ψ'(0) = ∫ W (g Σ_j f_j²)`
  (`moment_compression_le`, `FieldData.hasDerivAt`).
* Convexity of the price: `𝒫(Z + tW) - 𝒫(Z) ≤ t p L₁ ∫ W (Z + tW)^g` (`price_sub_le`).
* With (vp) and (lip), the variations `W = 1_S` with `t ↓ 0`, and with `t ↑ 0` where `Z ≥ δ` on
  `S`, give `g ∫_S Σ_j f_j² ≤ p λ₊ L₁ ∫_S Z^g` and `p λ₋ L₁ ∫_S Z^g ≤ g ∫_S Σ_j f_j²` for `S` of
  finite measure (`FieldData.setIntegral_upper`, `FieldData.setIntegral_lower`). Testing all
  such `S` inside the balls `B(0, R)`, resp. inside `B(0, R) ∩ {Z ≥ 1/(j+1)}`, gives the bounds
  a.e.; the lower bound is trivial where `Z = 0`.

Plan: `docs/blueprint/disks.md`, Sections 2.1–2.3.
-/

open MeasureTheory Metric Filter Set
open scoped Topology ENNReal InnerProductSpace

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (L1 freeKernel)

/-! ### Convexity of the price -/

/-- The tangent line inequality for `x ↦ x^{1+g}`: `b^{1+g} - a^{1+g} ≤ (1 + g) b^g (b - a)` for
`a, b ≥ 0`. -/
theorem rpow_one_add_sub_le {g a b : ℝ} (hg : 0 < g) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b ^ (1 + g) - a ^ (1 + g) ≤ (1 + g) * b ^ g * (b - a) := by
  rcases hb.eq_or_lt with rfl | hb'
  · rw [Real.zero_rpow (by linarith), Real.zero_rpow hg.ne']
    have := Real.rpow_nonneg ha (1 + g)
    linarith
  · have hs : -1 ≤ a / b - 1 := by
      have : 0 ≤ a / b := div_nonneg ha hb
      linarith
    have hB := one_add_mul_self_le_rpow_one_add hs (by linarith : (1 : ℝ) ≤ 1 + g)
    rw [show 1 + (a / b - 1) = a / b by ring, Real.div_rpow ha hb,
      le_div_iff₀ (Real.rpow_pos_of_pos hb' _)] at hB
    have e : b ^ (1 + g) = b * b ^ g := by rw [Real.rpow_add hb', Real.rpow_one]
    have e2 : (1 + (1 + g) * (a / b - 1)) * (b * b ^ g) =
        b * b ^ g + (1 + g) * b ^ g * (a - b) := by
      field_simp
    rw [e, e2] at hB
    rw [e]
    linarith

/-- **Convexity of the price**: for potentials `Z` and `Y = Z + t W`,
`𝒫(Y) - 𝒫(Z) ≤ t (1 + g) L₁ ∫ W Y^g`. -/
theorem price_sub_le {g : ℝ} (hg : 0 < g) {Z Y W : Plane → ℝ} {t : ℝ} (hZ : IsPot g Z)
    (hY : IsPot g Y) (hYZ : ∀ x, Y x = Z x + t * W x)
    (hWY : Integrable fun x => W x * Y x ^ g) :
    price g Y - price g Z ≤ t * ((1 + g) * L1 g * ∫ x, W x * Y x ^ g) := by
  have hYi := integrable_rpow_p hg hY.nonneg hY.memLp
  have hZi := integrable_rpow_p hg hZ.nonneg hZ.memLp
  rw [price_eq, price_eq, ← mul_sub, ← integral_sub hYi hZi]
  have h : ∫ x, (Y x ^ LTFixedRank.Exps.p g - Z x ^ LTFixedRank.Exps.p g) ≤
      ∫ x, t * (1 + g) * (W x * Y x ^ g) :=
    integral_mono (hYi.sub hZi) (hWY.const_mul _) fun x => by
      have h1 := rpow_one_add_sub_le hg (hZ.nonneg x) (hY.nonneg x)
      have h2 : Y x - Z x = t * W x := by rw [hYZ x]; ring
      rw [h2] at h1
      simp only [LTFixedRank.Exps.p]
      calc Y x ^ (1 + g) - Z x ^ (1 + g) ≤ (1 + g) * Y x ^ g * (t * W x) := h1
        _ = t * (1 + g) * (W x * Y x ^ g) := by ring
  calc L1 g * ∫ x, (Y x ^ LTFixedRank.Exps.p g - Z x ^ LTFixedRank.Exps.p g)
      ≤ L1 g * ∫ x, t * (1 + g) * (W x * Y x ^ g) := mul_le_mul_of_nonneg_left h (L1_nonneg g)
    _ = t * ((1 + g) * L1 g * ∫ x, W x * Y x ^ g) := by rw [integral_const_mul]; ring

/-! ### Local integrability -/

/-- `z^g ≤ z + 1` for `z ≥ 0` and `0 < g ≤ 1`. -/
theorem rpow_le_add_one {g z : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hz : 0 ≤ z) : z ^ g ≤ z + 1 := by
  rcases le_total z 1 with h | h
  · have := Real.rpow_le_one hz h hg.le
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h hg1
    rw [Real.rpow_one] at this
    linarith

theorem integrableOn_of_isPot {g : ℝ} (hg : 0 < g) {Z : Plane → ℝ} (hZ : IsPot g Z)
    {E : Set Plane} (hE : volume E ≠ ∞) : IntegrableOn Z E := by
  have : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.2 hE
  exact (hZ.memLp.restrict E).integrable (ENNReal.one_le_ofReal.2 (by linarith))

/-- `Z^g` is integrable on sets of finite measure. -/
theorem integrableOn_rpow_of_isPot {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) {Z : Plane → ℝ}
    (hZ : IsPot g Z) {E : Set Plane} (hE : volume E ≠ ∞) :
    IntegrableOn (fun x => Z x ^ g) E := by
  refine ((integrableOn_of_isPot hg hZ hE).add
    (integrableOn_const hE : IntegrableOn (fun _ => (1 : ℝ)) E)).mono'
    (hZ.measurable.pow_const g).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hZ.nonneg x) _)]
  exact rpow_le_add_one hg hg1 (hZ.nonneg x)

/-- `∫_S (Z + t)^g → ∫_S Z^g` as `t → 0`, for `S` of finite measure. -/
theorem tendsto_setIntegral_add_rpow {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) {Z : Plane → ℝ}
    (hZ : IsPot g Z) {S : Set Plane} (hS : volume S ≠ ∞) :
    Tendsto (fun t : ℝ => ∫ x in S, (Z x + t) ^ g) (𝓝 0) (𝓝 (∫ x in S, Z x ^ g)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => Z x + 1 + 1)
    (Eventually.of_forall fun t =>
      ((hZ.measurable.add_const t).pow_const g).aestronglyMeasurable) ?_
    (((integrableOn_of_isPot hg hZ hS).add
      (integrableOn_const hS : IntegrableOn (fun _ => (1 : ℝ)) S)).add
      (integrableOn_const hS : IntegrableOn (fun _ => (1 : ℝ)) S)) (ae_of_all _ fun x => ?_)
  · filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs]
    refine (Real.abs_rpow_le_abs_rpow _ _).trans ?_
    have h1 : |Z x + t| ≤ Z x + 1 := by
      rw [abs_le]
      constructor <;> linarith [hZ.nonneg x, ht.1, ht.2]
    have h2 := rpow_le_add_one hg hg1 (abs_nonneg (Z x + t))
    linarith
  · have h1 : Tendsto (fun t : ℝ => Z x + t) (𝓝 0) (𝓝 (Z x)) :=
      (continuous_const.add continuous_id).tendsto' 0 (Z x) (by simp)
    exact (Real.continuousAt_rpow_const (Z x) g (Or.inr hg.le)).tendsto.comp h1

/-! ### Almost everywhere bounds from set integrals -/

/-- If `∫_S A ≤ ∫_S B` for all measurable `S ⊆ E`, then `A ≤ B` a.e. on `E`. -/
theorem ae_le_of_setIntegral_le_on {A B : Plane → ℝ} {E : Set Plane} (hE : MeasurableSet E)
    (hA : IntegrableOn A E) (hB : IntegrableOn B E)
    (h : ∀ S, MeasurableSet S → S ⊆ E → ∫ x in S, A x ≤ ∫ x in S, B x) :
    ∀ᵐ x, x ∈ E → A x ≤ B x := by
  refine (ae_restrict_iff' hE).1 (ae_le_of_forall_setIntegral_le hA hB fun s hs _ => ?_)
  rw [Measure.restrict_restrict hs]
  exact h (s ∩ E) (hs.inter hE) inter_subset_right

/-! ### The rank is positive -/

theorem moment_zero (γ : ℝ) (X : Plane → ℝ) : moment ((0 : ℕ) : ℕ∞) γ X = 0 := by
  rw [moment, momentSum_coe_eq_sum, Finset.sum_range_zero, ENNReal.toReal_zero]

theorem price_zero {γ : ℝ} (hγ : 0 < γ) : price γ (0 : Plane → ℝ) = 0 := by
  rw [price_eq]
  simp [Real.zero_rpow (LTFixedRank.Exps.p_pos hγ).ne']

/-- **The rank of a local problem is positive** (for `ε < 1/2`): for `n = 0` all moments vanish,
and (vp), (lip) with `Y = 0` give `0 ≥ C_*(Z) - C_*(0) ≥ λ₋ 𝒫(Z) > 0`. -/
theorem LocalProblem.one_le_rank {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) {n : ℕ}
    {Cs : (Plane → ℝ) → ℝ} {lam ε : ℝ} {Z : Plane → ℝ} (hZ : LocalProblem g (n : ℕ∞) Cs lam ε Z)
    (hε : ε < 1 / 2) : 1 ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · exfalso
    have hZp := hZ.admissible.isPot
    have hvp := hZ.vp 0 isPot_zero
    rw [moment_zero, moment_zero, sub_self] at hvp
    have hlip := (abs_le.1 (hZ.lip Z 0 hZp isPot_zero)).1
    rw [priceDist_eq_sub_of_le (Y := 0) hg hZp.nonneg hZp.memLp (fun _ => le_rfl) MemLp.zero
      hZp.nonneg, price_zero hg] at hlip
    have hP := price_pos hg hg1 hZ.admissible
    have h1 := hZ.one_sub_le
    nlinarith [mul_nonneg (sub_nonneg.2 h1) hP.le, mul_pos (by linarith : (0 : ℝ) < 1 - 2 * ε) hP]
  · exact h

/-! ### Compression -/

/-- A potential `Y` with `c Z ≤ d Y`, `c > 0`, for an admissible `Z` is admissible. -/
theorem admissible_of_le {g : ℝ} {Z Y : Plane → ℝ} (hZ : Admissible g Z) (hY : IsPot g Y)
    {c d : ℝ} (hc : 0 < c) (hcY : ∀ x, c * Z x ≤ d * Y x) : Admissible g Y := by
  refine hY.admissible fun h0 => hZ.2.2.2 ?_
  filter_upwards [h0] with x hx
  have h1 := hcY x
  simp only [Pi.zero_apply] at hx ⊢
  rw [hx, mul_zero] at h1
  have h2 := hZ.2.1 x
  nlinarith

/-- **Compression** (Rayleigh–Ritz on the span of eigenfunctions): for `L²`-orthonormal
eigenfunctions `e_i`, `i < m ≤ n`, of `-Δ - Z` at levels `-κ_i²`, `κ_i > 0`, and `W ∈ L^p`, there
are `C, δ > 0` with `ψ(t) ≤ M_n(Z + tW)` whenever `|t| < δ` and `Z + tW` is admissible, where
`ψ = pertLower (κ²) (∫ W e_i e_j) C g` (`ψ(0) = Σ κ_i^{2g}`, `ψ'(0) = g Σ κ_i^{2g-2} ∫ W e_i²`). -/
theorem moment_compression_le {g : ℝ} (hg : 0 < g) {Z : Plane → ℝ} (hZ : Admissible g Z)
    {m n : ℕ} (hmn : m ≤ n) {e : Fin m → LTFixedRank.H1}
    (he : Orthonormal ℝ fun i => LTFixedRank.toL2 (e i)) {κ : Fin m → ℝ}
    (hκ : ∀ i, LTFixedRank.IsEigenfunction Z (κ i) (e i)) (hκpos : ∀ i, 0 < κ i)
    {W : Plane → ℝ} (hWm : Measurable W) (hWp : MemLp W (ENNReal.ofReal (1 + g))) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → Admissible g (Z + t • W) →
      LTFixedRank.pertLower (fun i => κ i ^ 2) (LTFixedRank.potMatrix W e) C g t ≤
        moment n g (Z + t • W) := by
  set d : Fin m → ℝ := fun i => κ i ^ 2
  have hd : ∀ i, 0 < d i := fun i => pow_pos (hκpos i) 2
  set c₀ : ℝ := 1 / (1 + ∑ i, 1 / d i)
  have hsum : 0 ≤ ∑ i, 1 / d i := Finset.sum_nonneg fun i _ => (one_div_pos.2 (hd i)).le
  have hc₀ : 0 < c₀ := by positivity
  have hc₀d : ∀ i, c₀ ≤ d i := fun i => by
    have h1 : 1 / d i ≤ ∑ j, 1 / d j :=
      Finset.single_le_sum (f := fun j => 1 / d j) (fun j _ => (one_div_pos.2 (hd j)).le)
        (Finset.mem_univ i)
    rw [div_le_iff₀ (by positivity)]
    have := hd i
    rw [div_le_iff₀ this] at h1
    nlinarith
  set S := LTFixedRank.absSum (LTFixedRank.potMatrix W e)
  have hS := LTFixedRank.absSum_nonneg (LTFixedRank.potMatrix W e)
  refine ⟨2 * S ^ 2 / c₀ ^ 3, c₀ / (2 * (S + 1)), by positivity, fun t ht hY => ?_⟩
  have htS : |t| * S ≤ c₀ / 2 := by
    have h1 : |t| * (S + 1) ≤ c₀ / 2 := by
      rw [lt_div_iff₀ (by positivity)] at ht; linarith
    nlinarith [abs_nonneg t]
  have hHerm := LTFixedRank.pertMatrix_isHermitian d (LTFixedRank.potMatrix_isHermitian W e) t
  obtain ⟨hμ, hlow⟩ := LTFixedRank.pertLower_le hc₀ hc₀d hg htS hHerm
  have hFV := LTFixedRank.formBounded_of_memLp hg hZ.1 hZ.2.2.1
  have hFh := LTFixedRank.formBounded_of_memLp hg hWm hWp
  have hFW := LTFixedRank.formBounded_of_memLp hg hY.1 hY.2.2.1
  have hRR := LTFixedRank.sum_ofReal_rpow_le_momentSum hg hY he
    (LTFixedRank.formMatrix_add_smul hFV hFh t hFW he hκ) hHerm
  have hμ0 : ∀ i, 0 ≤ hHerm.eigenvalues i := fun i => le_trans (by positivity) (hμ i)
  have e1 : ∑ i, ENNReal.ofReal (hHerm.eigenvalues i) ^ g =
      ENNReal.ofReal (∑ i, hHerm.eigenvalues i ^ g) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Real.rpow_nonneg (hμ0 i) _]
    exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_rpow_of_nonneg (hμ0 i) hg.le
  have h2 : LTFixedRank.momentSum m g (Z + t • W) ≤ momentSum (n : ℕ∞) g (Z + t • W) := by
    rw [← momentSum_natCast]
    exact momentSum_mono g _ (Nat.cast_le.2 hmn)
  rw [e1] at hRR
  exact hlow.trans ((ENNReal.ofReal_le_iff_le_toReal (momentSum_coe_ne_top hg hY n)).1
    (hRR.trans h2))

/-! ### The fields -/

/-- The data of the Euler fields of rank `n`: `L²`-orthonormal eigenfunctions `e_i ∈ H¹`, `i < m`,
`m ≤ n`, of `-Δ - Z` at the levels `-κ_i²`, `κ_i > 0`, carrying the moment
`M_n(Z) = Σ_i κ_i^{2g}`, and fields `f_i = κ_i^{g-1} e_i` a.e. -/
structure FieldData (g : ℝ) (n : ℕ) (Z : Plane → ℝ) {m : ℕ} (e : Fin m → LTFixedRank.H1)
    (κ : Fin m → ℝ) (f : Fin m → Plane → ℝ) : Prop where
  le_rank : m ≤ n
  orthonormal : Orthonormal ℝ fun i => LTFixedRank.toL2 (e i)
  eigen : ∀ i, LTFixedRank.IsEigenfunction Z (κ i) (e i)
  pos : ∀ i, 0 < κ i
  moment_eq : ∑ i, (κ i ^ 2) ^ g = moment (n : ℕ∞) g Z
  ae_eq : ∀ i, f i =ᵐ[volume] fun y => κ i ^ (g - 1) * LTFixedRank.toL2 (e i) y

namespace FieldData

variable {g : ℝ} {n : ℕ} {Z : Plane → ℝ} {m : ℕ} {e : Fin m → LTFixedRank.H1} {κ : Fin m → ℝ}
  {f : Fin m → Plane → ℝ}

theorem memLp_two (hD : FieldData g n Z e κ f) (i : Fin m) : MemLp (f i) 2 :=
  ((Lp.memLp (LTFixedRank.toL2 (e i))).const_mul (κ i ^ (g - 1))).ae_eq (hD.ae_eq i).symm

theorem integrable_sum_sq (hD : FieldData g n Z e κ f) :
    Integrable fun y => g * ∑ i, f i y ^ 2 :=
  (integrable_finsetSum _ fun i _ => (hD.memLp_two i).integrable_sq).const_mul g

/-- The compressed moment at `t = 0` is `M_n(Z)`. -/
theorem pertLower_zero (hD : FieldData g n Z e κ f) (H : Matrix (Fin m) (Fin m) ℝ) (C : ℝ) :
    LTFixedRank.pertLower (fun i => κ i ^ 2) H C g 0 = moment (n : ℕ∞) g Z := by
  rw [LTFixedRank.pertLower_zero (fun i => pow_pos (hD.pos i) 2), hD.moment_eq]

/-- **The derivative of the compressed moment**:
`ψ'(0) = g Σ_i κ_i^{2g-2} ∫ W e_i² = ∫ W (g Σ_i f_i²)`. -/
theorem hasDerivAt (hg : 0 < g) (hD : FieldData g n Z e κ f) {W : Plane → ℝ}
    (hWm : Measurable W) (hWp : MemLp W (ENNReal.ofReal (1 + g))) (C : ℝ) :
    HasDerivAt (LTFixedRank.pertLower (fun i => κ i ^ 2) (LTFixedRank.potMatrix W e) C g)
      (∫ x, W x * (g * ∑ i, f i x ^ 2)) 0 := by
  have hd : ∀ i, 0 < κ i ^ 2 := fun i => pow_pos (hD.pos i) 2
  have h := LTFixedRank.hasDerivAt_pertLower hd (LTFixedRank.potMatrix W e) C g
  convert h using 1
  have hWb := LTFixedRank.formBounded_of_memLp hg hWm hWp
  have hsq : ∀ i, (κ i ^ 2) ^ (g - 1) = (κ i ^ (g - 1)) ^ 2 := fun i => by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (hD.pos i).le,
      ← Real.rpow_mul (hD.pos i).le, mul_comm]
  have hterm : ∀ i, (κ i ^ 2) ^ (g - 1) * LTFixedRank.potMatrix W e i i =
      ∫ x, W x * f i x ^ 2 := fun i => by
    show (κ i ^ 2) ^ (g - 1) * LTFixedRank.formV W (e i) (e i) = _
    rw [LTFixedRank.formV_apply hWb, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hD.ae_eq i] with x hx
    rw [hx, hsq]
    ring
  have hint : ∀ i, Integrable fun x => W x * f i x ^ 2 := fun i => by
    refine ((hWb.1 (e i) (e i)).const_mul ((κ i ^ (g - 1)) ^ 2)).congr ?_
    filter_upwards [hD.ae_eq i] with x hx
    rw [hx]
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← integral_finsetSum _ fun i _ => hint i,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end FieldData

/-- `∫ 1_S F = ∫_S F`. -/
theorem integral_indicator_one_mul {S : Set Plane} (hS : MeasurableSet S) (F : Plane → ℝ) :
    ∫ x, S.indicator (fun _ => (1 : ℝ)) x * F x = ∫ x in S, F x := by
  rw [← integral_indicator hS]
  congr 1
  funext x
  by_cases hx : x ∈ S
  · simp [indicator_of_mem hx]
  · simp [indicator_of_notMem hx]

/-- For a potential `Y = Z + t 1_S`, `1_S Y^g` is integrable and `∫ 1_S Y^g = ∫_S (Z + t)^g`. -/
theorem integral_indicator_mul_rpow {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) {Z : Plane → ℝ}
    {S : Set Plane} (hS : MeasurableSet S) (hSv : volume S ≠ ∞) {t : ℝ}
    (hY : IsPot g (Z + t • S.indicator fun _ => (1 : ℝ))) :
    Integrable (fun x => S.indicator (fun _ => (1 : ℝ)) x *
        (Z + t • S.indicator fun _ => (1 : ℝ)) x ^ g) ∧
      ∫ x, S.indicator (fun _ => (1 : ℝ)) x * (Z + t • S.indicator fun _ => (1 : ℝ)) x ^ g =
        ∫ x in S, (Z x + t) ^ g := by
  have e : (fun x => S.indicator (fun _ => (1 : ℝ)) x *
      (Z + t • S.indicator fun _ => (1 : ℝ)) x ^ g) =
      S.indicator fun x => (Z + t • S.indicator fun _ => (1 : ℝ)) x ^ g := by
    funext x
    by_cases hx : x ∈ S
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  refine ⟨?_, ?_⟩
  · rw [e, integrable_indicator_iff hS]
    exact integrableOn_rpow_of_isPot hg hg1 hY hSv
  · rw [integral_indicator_one_mul hS]
    refine setIntegral_congr_fun hS fun x hx => ?_
    simp [indicator_of_mem hx]

section Bounds

variable {g : ℝ} {n : ℕ} {Cs : (Plane → ℝ) → ℝ} {lam ε : ℝ} {Z : Plane → ℝ} {m : ℕ}
  {e : Fin m → LTFixedRank.H1} {κ : Fin m → ℝ} {f : Fin m → Plane → ℝ}

/-- **The upper bound on sets** (positive variations `Z + t 1_S`, `t ↓ 0`):
`g ∫_S Σ_i f_i² ≤ p λ₊ L₁ ∫_S Z^g` for `S` of finite measure. -/
theorem FieldData.setIntegral_upper (hg : 0 < g) (hg1 : g ≤ 1)
    (hZ : LocalProblem g (n : ℕ∞) Cs lam ε Z) (hD : FieldData g n Z e κ f) {S : Set Plane}
    (hS : MeasurableSet S) (hSv : volume S ≠ ∞) :
    ∫ x in S, g * ∑ i, f i x ^ 2 ≤ ∫ x in S, (1 + g) * (lam + ε) * L1 g * Z x ^ g := by
  have hZa := hZ.admissible
  have hZp := hZa.isPot
  set W : Plane → ℝ := S.indicator fun _ => 1 with hW
  have hWm : Measurable W := measurable_const.indicator hS
  have hWp : MemLp W (ENNReal.ofReal (1 + g)) :=
    memLp_indicator_const _ hS.nullMeasurableSet 1 (Or.inr hSv)
  have hW0 : ∀ x, 0 ≤ W x := fun x => indicator_nonneg (fun _ _ => zero_le_one) x
  obtain ⟨C, δ, hδ, hcomp⟩ := moment_compression_le hg hZa hD.le_rank hD.orthonormal hD.eigen
    hD.pos hWm hWp
  set ψ := LTFixedRank.pertLower (fun i => κ i ^ 2) (LTFixedRank.potMatrix W e) C g with hψ
  have hψ0 : ψ 0 = moment (n : ℕ∞) g Z := hD.pertLower_zero _ _
  have hderiv := hD.hasDerivAt hg hWm hWp C
  rw [hW, integral_indicator_one_mul hS, ← hW] at hderiv
  have hlε : 0 ≤ lam + ε := by linarith [hZ.one_sub_le, hZ.eps_nonneg]
  have hbound : ∀ t ∈ Ioo (0 : ℝ) δ,
      t⁻¹ • (ψ (0 + t) - ψ 0) ≤ (lam + ε) * ((1 + g) * L1 g * ∫ x in S, (Z x + t) ^ g) := by
    intro t ht
    set Y := Z + t • W with hY
    have hYx : ∀ x, Y x = Z x + t * W x := fun x => rfl
    have hYpot : IsPot g Y :=
      ⟨hZp.measurable.add (hWm.const_smul t), fun x => by
        rw [hYx]; nlinarith [hZp.nonneg x, hW0 x, ht.1], hZp.memLp.add (hWp.const_smul t)⟩
    have hZY : ∀ x, Z x ≤ Y x := fun x => by rw [hYx]; nlinarith [hW0 x, ht.1]
    have hYa : Admissible g Y :=
      admissible_of_le hZa hYpot one_pos fun x => by rw [one_mul, one_mul]; exact hZY x
    have h1 := hcomp t (by rw [abs_of_pos ht.1]; exact ht.2) hYa
    have h2 := hZ.vp Y hYpot
    have h3 := (abs_le.1 (hZ.lip Y Z hYpot hZp)).2
    rw [priceDist_eq_sub_of_le hg hYpot.nonneg hYpot.memLp hZp.nonneg hZp.memLp hZY] at h3
    obtain ⟨hWYi, hWY⟩ := integral_indicator_mul_rpow hg hg1 hS hSv hYpot
    have h4 := price_sub_le hg hZp hYpot hYx hWYi
    rw [hWY] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 hlε
    rw [smul_eq_mul, zero_add, inv_mul_le_iff₀ ht.1]
    nlinarith
  have hlim := (((tendsto_setIntegral_add_rpow hg hg1 hZp hSv).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))).const_mul ((1 + g) * L1 g)).const_mul (lam + ε)
  have hle := le_of_tendsto_of_tendsto hderiv.tendsto_slope_zero_right hlim
    (eventually_of_mem (Ioo_mem_nhdsGT hδ) hbound)
  have e : ∫ x in S, (1 + g) * (lam + ε) * L1 g * Z x ^ g =
      (lam + ε) * ((1 + g) * L1 g * ∫ x in S, Z x ^ g) := by
    rw [integral_const_mul]; ring
  rw [e]
  exact hle

/-- **The lower bound on sets** (negative variations `Z - t 1_S`, `t ↓ 0`, where `Z ≥ δ` on
`S`): `p λ₋ L₁ ∫_S Z^g ≤ g ∫_S Σ_i f_i²` for `S` of finite measure. -/
theorem FieldData.setIntegral_lower (hg : 0 < g) (hg1 : g ≤ 1)
    (hZ : LocalProblem g (n : ℕ∞) Cs lam ε Z) (hε : ε < 1 / 2) (hD : FieldData g n Z e κ f)
    {S : Set Plane} (hS : MeasurableSet S) (hSv : volume S ≠ ∞) {δ : ℝ} (hδ : 0 < δ)
    (hSZ : ∀ x ∈ S, δ ≤ Z x) :
    ∫ x in S, (1 + g) * (lam - ε) * L1 g * Z x ^ g ≤ ∫ x in S, g * ∑ i, f i x ^ 2 := by
  have hZa := hZ.admissible
  have hZp := hZa.isPot
  set W : Plane → ℝ := S.indicator fun _ => 1 with hW
  have hWm : Measurable W := measurable_const.indicator hS
  have hWp : MemLp W (ENNReal.ofReal (1 + g)) :=
    memLp_indicator_const _ hS.nullMeasurableSet 1 (Or.inr hSv)
  have hW0 : ∀ x, 0 ≤ W x := fun x => indicator_nonneg (fun _ _ => zero_le_one) x
  have hWS : ∀ x ∈ S, W x = 1 := fun x hx => indicator_of_mem hx _
  have hWSc : ∀ x ∉ S, W x = 0 := fun x hx => indicator_of_notMem hx _
  obtain ⟨C, δ₀, hδ₀, hcomp⟩ := moment_compression_le hg hZa hD.le_rank hD.orthonormal hD.eigen
    hD.pos hWm hWp
  set ψ := LTFixedRank.pertLower (fun i => κ i ^ 2) (LTFixedRank.potMatrix W e) C g with hψ
  have hψ0 : ψ 0 = moment (n : ℕ∞) g Z := hD.pertLower_zero _ _
  have hderiv := hD.hasDerivAt hg hWm hWp C
  rw [hW, integral_indicator_one_mul hS, ← hW] at hderiv
  have hlε : 0 ≤ lam - ε := by linarith [hZ.one_sub_le]
  have hbound : ∀ t ∈ Ioo (-min δ₀ δ) 0,
      (lam - ε) * ((1 + g) * L1 g * ∫ x in S, (Z x + t) ^ g) ≤ t⁻¹ • (ψ (0 + t) - ψ 0) := by
    intro t ht
    have ht0 : t < 0 := ht.2
    have htδ₀ : -δ₀ < t := lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1
    have htδ : -δ < t := lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1
    set Y := Z + t • W with hY
    have hYx : ∀ x, Y x = Z x + t * W x := fun x => rfl
    have hY0 : ∀ x, 0 ≤ Y x := fun x => by
      rw [hYx]
      by_cases hx : x ∈ S
      · rw [hWS x hx]; linarith [hSZ x hx]
      · rw [hWSc x hx, mul_zero, add_zero]; exact hZp.nonneg x
    have hYpot : IsPot g Y :=
      ⟨hZp.measurable.add (hWm.const_smul t), hY0, hZp.memLp.add (hWp.const_smul t)⟩
    have hYZ : ∀ x, Y x ≤ Z x := fun x => by rw [hYx]; nlinarith [hW0 x]
    have hYa : Admissible g Y := by
      refine admissible_of_le hZa hYpot (c := δ + t) (d := δ) (by linarith) fun x => ?_
      rw [hYx]
      by_cases hx : x ∈ S
      · rw [hWS x hx]
        nlinarith [mul_nonpos_of_nonpos_of_nonneg ht0.le (sub_nonneg.2 (hSZ x hx))]
      · rw [hWSc x hx]
        nlinarith [hZp.nonneg x]
    have h1 := hcomp t (by rw [abs_of_neg ht0]; linarith) hYa
    have h2 := hZ.vp Y hYpot
    have h3 := (abs_le.1 (hZ.lip Z Y hZp hYpot)).1
    rw [priceDist_eq_sub_of_le hg hZp.nonneg hZp.memLp hYpot.nonneg hYpot.memLp hYZ] at h3
    obtain ⟨hWYi, hWY⟩ := integral_indicator_mul_rpow hg hg1 hS hSv hYpot
    have h4 := price_sub_le hg hZp hYpot hYx hWYi
    rw [hWY] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 hlε
    rw [smul_eq_mul, zero_add,
      show t⁻¹ * (ψ t - ψ 0) = (-t)⁻¹ * (ψ 0 - ψ t) by rw [inv_neg]; ring,
      le_inv_mul_iff₀ (by linarith)]
    nlinarith
  have hlim := (((tendsto_setIntegral_add_rpow hg hg1 hZp hSv).mono_left
    (nhdsWithin_le_nhds (s := Iio 0))).const_mul ((1 + g) * L1 g)).const_mul (lam - ε)
  have hle := le_of_tendsto_of_tendsto hlim hderiv.tendsto_slope_zero_left
    (eventually_of_mem (Ioo_mem_nhdsLT (show -min δ₀ δ < 0 by
      have := lt_min hδ₀ hδ; linarith)) hbound)
  have e : ∫ x in S, (1 + g) * (lam - ε) * L1 g * Z x ^ g =
      (lam - ε) * ((1 + g) * L1 g * ∫ x in S, Z x ^ g) := by
    rw [integral_const_mul]; ring
  rw [e]
  exact hle

/-- **The upper bound (el)**: `g Σ_i f_i² ≤ p λ₊ L₁ Z^g` a.e. -/
theorem FieldData.ae_upper (hg : 0 < g) (hg1 : g ≤ 1)
    (hZ : LocalProblem g (n : ℕ∞) Cs lam ε Z) (hD : FieldData g n Z e κ f) :
    ∀ᵐ y, g * ∑ i, f i y ^ 2 ≤ (1 + g) * (lam + ε) * L1 g * Z y ^ g := by
  have hZp := hZ.admissible.isPot
  have hR : ∀ R : ℕ, ∀ᵐ y, y ∈ ball (0 : Plane) R →
      g * ∑ i, f i y ^ 2 ≤ (1 + g) * (lam + ε) * L1 g * Z y ^ g := fun R => by
    have hv : volume (ball (0 : Plane) R) ≠ ∞ := measure_ball_lt_top.ne
    exact ae_le_of_setIntegral_le_on measurableSet_ball hD.integrable_sum_sq.integrableOn
      ((integrableOn_rpow_of_isPot hg hg1 hZp hv).const_mul _) fun S hS hSE =>
        hD.setIntegral_upper hg hg1 hZ hS (ne_top_of_le_ne_top hv (measure_mono hSE))
  filter_upwards [ae_all_iff.2 hR] with y hy
  obtain ⟨R, hR⟩ := exists_nat_gt ‖y‖
  exact hy R (mem_ball_zero_iff.2 hR)

/-- **The lower bound (el)**: `p λ₋ L₁ Z^g ≤ g Σ_i f_i²` a.e. -/
theorem FieldData.ae_lower (hg : 0 < g) (hg1 : g ≤ 1)
    (hZ : LocalProblem g (n : ℕ∞) Cs lam ε Z) (hε : ε < 1 / 2) (hD : FieldData g n Z e κ f) :
    ∀ᵐ y, (1 + g) * (lam - ε) * L1 g * Z y ^ g ≤ g * ∑ i, f i y ^ 2 := by
  have hZp := hZ.admissible.isPot
  have hR : ∀ q : ℕ × ℕ, ∀ᵐ y, y ∈ ball (0 : Plane) q.1 ∩ {x | 1 / ((q.2 : ℝ) + 1) ≤ Z x} →
      (1 + g) * (lam - ε) * L1 g * Z y ^ g ≤ g * ∑ i, f i y ^ 2 := fun q => by
    have hE : MeasurableSet (ball (0 : Plane) q.1 ∩ {x | 1 / ((q.2 : ℝ) + 1) ≤ Z x}) :=
      measurableSet_ball.inter (measurableSet_le measurable_const hZp.measurable)
    have hv : volume (ball (0 : Plane) q.1 ∩ {x | 1 / ((q.2 : ℝ) + 1) ≤ Z x}) ≠ ∞ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)
    exact ae_le_of_setIntegral_le_on hE
      ((integrableOn_rpow_of_isPot hg hg1 hZp hv).const_mul _) hD.integrable_sum_sq.integrableOn
      fun S hS hSE => hD.setIntegral_lower hg hg1 hZ hε hS
        (ne_top_of_le_ne_top hv (measure_mono hSE)) (by positivity) fun x hx => (hSE hx).2
  filter_upwards [ae_all_iff.2 hR] with y hy
  rcases (hZp.nonneg y).eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow hg.ne', mul_zero]
    exact mul_nonneg hg.le (Finset.sum_nonneg fun i _ => sq_nonneg _)
  · obtain ⟨R, hR⟩ := exists_nat_gt ‖y‖
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hpos
    exact hy (R, j) ⟨mem_ball_zero_iff.2 hR, hj.le⟩

end Bounds

/-! ### The Euler fields -/

/-- **The Euler fields** (paper, lines 291–307): a local problem of rank `n` with `0 < g ≤ 1`
and `ε < 1/2` has `m ≥ 1` bound states at the levels `-k_j²`, `0 < k_j ≤ 1`, whose fields
`f_j = k_j^{g-1} G_{k_j} * (Z u_j)` are continuous, bounded and in `L²`, with
`∫ f_i f_j = k_i^{2(g-1)} δ_{ij}`, `f_j = G_{k_j} * (Z f_j)` and
`p λ₋ L₁ Z^g ≤ g Σ_j f_j² ≤ p λ₊ L₁ Z^g` a.e. -/
theorem el_fields {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) {n : ℕ} {Cs : (Plane → ℝ) → ℝ} {lam ε : ℝ}
    {Z : Plane → ℝ} (hZ : LocalProblem g (n : ℕ∞) Cs lam ε Z) (hε : ε < 1 / 2) :
    ∃ (m : ℕ) (k : Fin m → ℝ) (f : Fin m → Plane → ℝ),
      0 < m ∧ (∀ j, 0 < k j ∧ k j ≤ 1) ∧ (∀ j, Continuous (f j)) ∧
      (∀ j, ∃ M, ∀ y, |f j y| ≤ M) ∧ (∀ j, MemLp (f j) 2) ∧
      (∀ i j, ∫ y, f i y * f j y = if i = j then k i ^ (2 * (g - 1)) else 0) ∧
      (∀ j y, f j y = ∫ z, freeKernel (k j) (y - z) * (Z z * f j z)) ∧
      (∀ᵐ y, (1 + g) * (lam - ε) * L1 g * Z y ^ g ≤ g * ∑ j, f j y ^ 2) ∧
      (∀ᵐ y, g * ∑ j, f j y ^ 2 ≤ (1 + g) * (lam + ε) * L1 g * Z y ^ g) := by
  classical
  have hZa := hZ.admissible
  have hn1 := LocalProblem.one_le_rank hg hg1 hZ hε
  have hk1 : 0 < LTFixedRank.kSq Z 1 := by
    rw [pos_iff_ne_zero]
    intro h0
    have h := hZ.pole_eq
    norm_num [pole, LTFixedRank.momentum, h0] at h
  -- the number `m` of bound states among the first `n`
  obtain ⟨m, hm1, hmn, hmpos, hzero⟩ : ∃ m, 1 ≤ m ∧ m ≤ n ∧ 0 < LTFixedRank.kSq Z m ∧
      ∀ j, m < j → j ≤ n → LTFixedRank.kSq Z j = 0 := by
    let P : ℕ → Prop := fun j => 0 < LTFixedRank.kSq Z j
    have hP1 : P 1 := hk1
    refine ⟨Nat.findGreatest P n, Nat.le_findGreatest (P := P) hn1 hP1, Nat.findGreatest_le n,
      Nat.findGreatest_spec (P := P) hn1 hP1, fun j h1 h2 => ?_⟩
    exact nonpos_iff_eq_zero.1 (not_lt.1 (Nat.findGreatest_is_greatest (P := P) h1 h2))
  obtain ⟨e, he, heig⟩ := LTFixedRank.minmax_attained hg hZa hmpos
  set κ : Fin m → ℝ := fun i => LTFixedRank.momentum Z ((i : ℕ) + 1) with hκ
  have heig' : ∀ i, LTFixedRank.IsEigenfunction Z (κ i) (e i) := heig
  have hκpos : ∀ i, 0 < κ i := fun i => by
    have h1 : (i : ℕ) + 1 ≤ m := by have := i.isLt; omega
    have hpos : 0 < LTFixedRank.kSq Z ((i : ℕ) + 1) :=
      lt_of_lt_of_le hmpos (LTFixedRank.kSq_antitone Z h1)
    have hne : LTFixedRank.kSq Z ((i : ℕ) + 1) ≠ ⊤ := kSq_ne_top' hg hZa (by omega)
    exact Real.sqrt_pos.2 (ENNReal.toReal_pos hpos.ne' hne)
  have hκle : ∀ i, κ i ≤ 1 := fun i => by
    have h := momentum_le_pole hg hZa (j := (i : ℕ) + 1) (by omega)
    rw [hZ.pole_eq] at h
    exact h
  have hmom : ∑ i, (κ i ^ 2) ^ g = moment (n : ℕ∞) g Z := by
    rw [moment_coe_eq_sum hg hZa n]
    have h1 : ∀ j ∈ Finset.range n, j ∉ Finset.range m →
        LTFixedRank.momentum Z (j + 1) ^ LTFixedRank.Exps.r g = 0 := fun j hj hjm => by
      simp only [Finset.mem_range] at hj hjm
      have h0 : LTFixedRank.kSq Z (j + 1) = 0 := hzero (j + 1) (by omega) (by omega)
      simp [LTFixedRank.momentum, h0, Real.zero_rpow (LTFixedRank.Exps.r_pos hg).ne']
    rw [← Finset.sum_subset (Finset.range_subset_range.2 hmn) h1, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (κ i ^ 2) ^ g = κ i ^ (2 * g)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hκpos i).le]
    norm_num
  -- the eigenfunctions are bounded and solve `u_i = G_{κ_i} * (Z u_i)`
  have hZb := LTFixedRank.formBounded_of_memLp hg hZa.1 hZa.2.2.1
  have hbd : ∀ i, ∃ B, 0 ≤ B ∧ ∀ᵐ x, |LTFixedRank.toL2 (e i) x| ≤ B := fun i =>
    LTFixedRank.eigen_bounded hg (LTFixedRank.Admissible.isPot hZa) hZb (hκpos i) (heig' i)
  have hint_eq : ∀ i, (LTFixedRank.toL2 (e i) : Plane → ℝ) =ᵐ[volume]
      LTFixedRank.convPot (κ i) Z (e i) := fun i =>
    LTFixedRank.eigen_integral_eq hZa.1 hZb (hκpos i) (e i) (heig' i)
  -- the sources `Z u_i` and the fields
  set s : Fin m → Plane → ℝ := fun i z => Z z * LTFixedRank.toL2 (e i) z with hs
  have hsL : ∀ i, MemLp (s i) (ENNReal.ofReal (1 + g)) := fun i => by
    obtain ⟨B, -, hB⟩ := hbd i
    refine (hZa.2.2.1.const_mul B).mono'
      (hZa.1.mul (Lp.stronglyMeasurable _).measurable).aestronglyMeasurable ?_
    filter_upwards [hB] with x hx
    show ‖Z x * LTFixedRank.toL2 (e i) x‖ ≤ B * Z x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hZa.2.1 x), mul_comm B]
    exact mul_le_mul_of_nonneg_left hx (hZa.2.1 x)
  set f : Fin m → Plane → ℝ := fun i y => κ i ^ (g - 1) * srcPot (κ i) (s i) y with hf
  have hfc : ∀ i, Continuous (f i) := fun i =>
    continuous_const.mul (continuous_srcPot (hκpos i) (by linarith) (hsL i))
  have hfb : ∀ i, ∃ M, ∀ y, |f i y| ≤ M := fun i => by
    obtain ⟨M, hM⟩ := srcPot_bounded (hκpos i) (by linarith : (1 : ℝ) < 1 + g) (hsL i)
    refine ⟨|κ i ^ (g - 1)| * M, fun y => ?_⟩
    show |κ i ^ (g - 1) * srcPot (κ i) (s i) y| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM y) (abs_nonneg _)
  have hfae : ∀ i, f i =ᵐ[volume] fun y => κ i ^ (g - 1) * LTFixedRank.toL2 (e i) y :=
    fun i => by
      filter_upwards [hint_eq i] with y hy
      show κ i ^ (g - 1) * srcPot (κ i) (s i) y = κ i ^ (g - 1) * LTFixedRank.toL2 (e i) y
      rw [hy]
      rfl
  have hD : FieldData g n Z e κ f := ⟨hmn, he, heig', hκpos, hmom, hfae⟩
  have hgram : ∀ i j, ∫ y, f i y * f j y = if i = j then κ i ^ (2 * (g - 1)) else 0 := by
    intro i j
    have h1 : ∫ y, f i y * f j y = κ i ^ (g - 1) * κ j ^ (g - 1) *
        ⟪LTFixedRank.toL2 (e i), LTFixedRank.toL2 (e j)⟫_ℝ := by
      rw [L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hfae i, hfae j] with y hi hj
      rw [hi, hj, Real.inner_apply]
      ring
    rw [h1, orthonormal_iff_ite.1 he i j]
    split_ifs with hij
    · subst hij
      rw [mul_one, ← Real.rpow_add (hκpos i), show g - 1 + (g - 1) = 2 * (g - 1) by ring]
    · rw [mul_zero]
  have hinteq : ∀ j y, f j y = ∫ z, freeKernel (κ j) (y - z) * (Z z * f j z) := by
    intro j y
    have h1 : (fun z => freeKernel (κ j) (y - z) * (Z z * f j z)) =ᵐ[volume]
        fun z => κ j ^ (g - 1) * (freeKernel (κ j) (y - z) * s j z) := by
      filter_upwards [hfae j] with z hz
      rw [hz]
      show _ = κ j ^ (g - 1) * (freeKernel (κ j) (y - z) * (Z z * LTFixedRank.toL2 (e j) z))
      ring
    rw [integral_congr_ae h1, integral_const_mul]
    rfl
  exact ⟨m, κ, f, by omega, fun j => ⟨hκpos j, hκle j⟩, hfc, hfb, hD.memLp_two, hgram, hinteq,
    hD.ae_lower hg hg1 hZ hε, hD.ae_upper hg hg1 hZ⟩

end LTSmallExp.Disks
