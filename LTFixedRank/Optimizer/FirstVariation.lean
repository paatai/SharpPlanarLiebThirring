import LTFixedRank.Optimizer.TracePower
import LTFixedRank.Optimizer.Defs
import LTFixedRank.Spectral.FormMinMax
import LTFixedRank.Optimizer.Existence.Basic

/-!
# First variation of `∑_{j ≤ N} k_j^{2γ}` on the span of `N` eigenfunctions

For `L²`-orthonormal `e₁, …, e_N ∈ H¹` and an admissible `W`, the matrix
`A_{ij} = ∫ W eᵢ eⱼ - ⟪∇eᵢ, ∇eⱼ⟫` (`formMatrix`) is the compression of `-q_W` to their span, and
Rayleigh–Ritz gives `∑ᵢ (μᵢ)₊^γ ≤ ∑_{m ≤ N} k_m(W)^{2γ}` for its eigenvalues `μᵢ`
(`sum_ofReal_rpow_le_momentSum`). If the `eᵢ` are eigenfunctions of `V` at levels `-κᵢ²` and
`W = V + εh`, then `A = diag κ² + εH` with `H_{ij} = ∫ h eᵢ eⱼ`, so `TracePower` gives a function
`ψ(ε) ≤ L_N ∫ W^p` with `ψ(0) = ∑ κᵢ^{2γ}` and `ψ'(0) = γ ∑ κᵢ^{2γ-2} Hᵢᵢ` (`firstVariation_le`).
Because the span has dimension exactly `N`, the sum of all `N` compressed eigenvalues enters and
no Ky Fan argument is needed, also when the `N`-th level is degenerate beyond `N`.
-/

open MeasureTheory Matrix Finset
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

variable {N : ℕ}

/-- `x ↦ ∑ xᵢ eᵢ`. -/
def spanCombo (e : Fin N → H1) : (Fin N → ℝ) →ₗ[ℝ] H1 where
  toFun x := ∑ i, x i • e i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]

theorem spanCombo_apply (e : Fin N → H1) (x : Fin N → ℝ) : spanCombo e x = ∑ i, x i • e i := rfl

/-- The compression of `-q_W` to the span of the `eᵢ`. -/
def formMatrix (W : Plane → ℝ) (e : Fin N → H1) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => formV W (e i) (e j) - ⟪grad (e i), grad (e j)⟫_ℝ

theorem inner_toL2_spanCombo {e : Fin N → H1} (he : Orthonormal ℝ fun i => toL2 (e i))
    (x y : Fin N → ℝ) : ⟪toL2 (spanCombo e x), toL2 (spanCombo e y)⟫_ℝ = x ⬝ᵥ y := by
  simp only [spanCombo_apply, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, orthonormal_iff_ite.1 he, RCLike.conj_to_real, mul_ite, mul_one, mul_zero,
    dotProduct]
  simp [Finset.sum_ite_eq', mul_comm]

theorem energyH1_spanCombo (W : Plane → ℝ) (e : Fin N → H1) (x : Fin N → ℝ) :
    energyH1 W (spanCombo e x) = -(x ⬝ᵥ formMatrix W e *ᵥ x) := by
  simp only [energyH1, spanCombo_apply, map_sum, map_smul, ← real_inner_self_eq_norm_sq, sum_inner,
    inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, dotProduct,
    mulVec, formMatrix, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm (grad (e j)), formV_comm W (e j)]
  ring

theorem spanCombo_injective {e : Fin N → H1} (he : Orthonormal ℝ fun i => toL2 (e i)) :
    Function.Injective (spanCombo e) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h := inner_toL2_spanCombo he x x
  rw [hx, map_zero, inner_zero_left] at h
  exact dotProduct_self_eq_zero.1 h.symm

variable {γ : ℝ} {W : Plane → ℝ}

/-- Rayleigh–Ritz: `m` eigenvalues `≥ c` of the compressed matrix give `k_m² ≥ c`. -/
theorem ofReal_le_kSq_of_finset (hγ : 0 < γ) (hW : Admissible γ W) {e : Fin N → H1}
    (he : Orthonormal ℝ fun i => toL2 (e i)) {A : Matrix (Fin N) (Fin N) ℝ}
    (hAdef : ∀ i j, A i j = formMatrix W e i j) (hA : A.IsHermitian) (s : Finset (Fin N))
    {c : ℝ} (hc : ∀ i ∈ s, c ≤ hA.eigenvalues i) : ENNReal.ofReal c ≤ kSq W s.card := by
  have hAe : A = formMatrix W e := Matrix.ext hAdef
  set b := eigBasis hA
  set E : Submodule ℝ (Fin N → ℝ) := Submodule.span ℝ (Set.range fun j : s => b j)
  have hli : LinearIndependent ℝ fun j : s => b j :=
    b.linearIndependent.comp _ Subtype.val_injective
  have hEr : Module.finrank ℝ E = s.card := by
    rw [finrank_span_eq_card hli, Fintype.card_coe]
  set F := E.map (spanCombo e)
  have hFr : Module.finrank ℝ F = s.card := by
    rw [← hEr]
    exact (Submodule.equivMapOfInjective _ (spanCombo_injective he) E).finrank_eq.symm
  have hzero : ∀ i ∉ s, ∀ x ∈ E, b i ⬝ᵥ x = 0 := by
    intro i hi x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      rw [show b i ⬝ᵥ b j = _ from eigBasis_dotProduct hA i j, ite_eq_right]
      rintro rfl; exact hi j.2
    | zero => simp
    | add y z _ _ hy hz => rw [dotProduct_add, hy, hz, add_zero]
    | smul a y _ hy => rw [dotProduct_smul, hy, smul_zero]
  rw [kSq_eq_H1 hγ hW]
  refine le_iSup_of_le F (le_iSup_of_le hFr ?_)
  refine le_iInf fun f => le_iInf fun hf => le_iInf fun hf0 => ?_
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hf
  have hx0 : x ≠ 0 := by rintro rfl; exact hf0 (map_zero _)
  have hxx : 0 < x ⬝ᵥ x := by
    rcases (show 0 ≤ x ⬝ᵥ x from Finset.sum_nonneg fun j _ => mul_self_nonneg _).lt_or_eq
      with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.1 h.symm) hx0
  have hnorm : ‖toL2 (spanCombo e x)‖ ^ 2 = x ⬝ᵥ x := by
    rw [← real_inner_self_eq_norm_sq, inner_toL2_spanCombo he]
  have hq : c * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x := by
    rw [dotProduct_mulVec_eq_sum hA, dotProduct_self_eq_sum hA, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ s
    · exact mul_le_mul_of_nonneg_right (hc i hi) (sq_nonneg _)
    · rw [hzero i hi x hx]; simp
  rw [energyH1_spanCombo, hnorm, ← hAe]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [neg_div, neg_neg, le_div_iff₀ hxx]
  exact hq

/-- Rayleigh–Ritz for the whole span: `∑ᵢ (μᵢ)₊^γ ≤ ∑_{m ≤ N} k_m^{2γ}`. -/
theorem sum_ofReal_rpow_le_momentSum (hγ : 0 < γ) (hW : Admissible γ W) {e : Fin N → H1}
    (he : Orthonormal ℝ fun i => toL2 (e i)) {A : Matrix (Fin N) (Fin N) ℝ}
    (hAdef : ∀ i j, A i j = formMatrix W e i j) (hA : A.IsHermitian) :
    ∑ i, ENNReal.ofReal (hA.eigenvalues i) ^ γ ≤ momentSum N γ W := by
  set n := Fintype.card (Fin N)
  have hn : n = N := Fintype.card_fin N
  set σ : Fin n ≃ Fin N := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hev : ∀ i, hA.eigenvalues i = hA.eigenvalues₀ (σ.symm i) := fun i => rfl
  have e1 : ∑ i, ENNReal.ofReal (hA.eigenvalues i) ^ γ =
      ∑ k : Fin n, ENNReal.ofReal (hA.eigenvalues₀ k) ^ γ := by
    rw [← σ.sum_comp]
    exact Finset.sum_congr rfl fun k _ => by rw [hev, Equiv.symm_apply_apply]
  set g : ℕ → ℝ≥0∞ := fun m =>
    if h : m < n then ENNReal.ofReal (hA.eigenvalues₀ ⟨m, h⟩) ^ γ else 0
  have e2 : ∑ k : Fin n, ENNReal.ofReal (hA.eigenvalues₀ k) ^ γ = ∑ m ∈ Finset.range n, g m := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => by simp [g, k.2]
  rw [e1, e2, momentSum, hn]
  refine Finset.sum_le_sum fun m hm => ?_
  have hmn : m < n := hn ▸ Finset.mem_range.1 hm
  simp only [g, dite_eq_left hmn]
  refine ENNReal.rpow_le_rpow ?_ hγ.le
  set s : Finset (Fin N) := (Finset.Iic (⟨m, hmn⟩ : Fin n)).map σ.toEmbedding
  have hs : s.card = m + 1 := by
    rw [Finset.card_map, Fin.card_Iic]
  rw [← hs]
  refine ofReal_le_kSq_of_finset hγ hW he hAdef hA s fun i hi => ?_
  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hi
  rw [hev, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
  exact hA.eigenvalues₀_antitone (Finset.mem_Iic.1 hk)

/-- `∫ (V + εh) f g = ∫ V f g + ε ∫ h f g`. -/
theorem formV_add_smul {V h : Plane → ℝ} (hV : FormBounded V) (hh : FormBounded h) (ε : ℝ)
    (hVh : FormBounded (V + ε • h)) (f g : H1) :
    formV (V + ε • h) f g = formV V f g + ε * formV h f g := by
  rw [formV_apply hVh, formV_apply hV, formV_apply hh, ← integral_const_mul,
    ← integral_add (hV.1 f g) ((hh.1 f g).const_mul ε)]
  congr 1; ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- The matrix `∫ h eᵢ eⱼ`. -/
def potMatrix (h : Plane → ℝ) (e : Fin N → H1) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => formV h (e i) (e j)

theorem potMatrix_isHermitian (h : Plane → ℝ) (e : Fin N → H1) : (potMatrix h e).IsHermitian := by
  ext i j; simp [potMatrix, formV_comm]

theorem formMatrix_add_smul {V h : Plane → ℝ} (hV : FormBounded V) (hh : FormBounded h) (ε : ℝ)
    (hVh : FormBounded (V + ε • h)) {e : Fin N → H1} (he : Orthonormal ℝ fun i => toL2 (e i))
    {κ : Fin N → ℝ} (hκ : ∀ i, IsEigenfunction V (κ i) (e i)) (i j : Fin N) :
    pertMatrix (fun i => κ i ^ 2) (potMatrix h e) ε i j = formMatrix (V + ε • h) e i j := by
  have h1 := hκ i (e j)
  rw [orthonormal_iff_ite.1 he] at h1
  unfold pertMatrix
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply]
  simp only [formMatrix, formV_add_smul hV hh ε hVh, smul_eq_mul, potMatrix]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl] at h1 ⊢; linarith
  · rw [ite_eq_right hij] at h1 ⊢; linarith

variable {V : Plane → ℝ}

/-- Finiteness bookkeeping: `∑ᵢ μᵢ^γ ≤ L_N ∫ W^p` for nonnegative `μᵢ` dominated by Rayleigh–Ritz. -/
theorem sum_rpow_le_L_mul (hγ : 0 < γ) (hW : Admissible γ W) {μ : Fin N → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (h : ∑ i, ENNReal.ofReal (μ i) ^ γ ≤ momentSum N γ W) :
    ∑ i, μ i ^ γ ≤ (L N γ).toReal * (potentialNorm γ W).toReal := by
  have hpot := potentialNorm_ne_top hγ hW
  have hpot0 := potentialNorm_ne_zero hW
  have hLt := L_ne_top hγ N
  have hratio : momentSum N γ W / potentialNorm γ W ≤ L N γ :=
    le_iSup_of_le W (le_iSup_of_le hW le_rfl)
  have hmom : momentSum N γ W ≤ L N γ * potentialNorm γ W := by
    rwa [ENNReal.div_le_iff hpot0 hpot] at hratio
  have e : ∑ i, ENNReal.ofReal (μ i) ^ γ = ENNReal.ofReal (∑ i, μ i ^ γ) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Real.rpow_nonneg (hμ i) _]
    exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_rpow_of_nonneg (hμ i) hγ.le
  rw [e] at h
  rw [← ENNReal.toReal_mul]
  exact (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top hLt hpot)).1 (h.trans hmom)

/-- **First variation inequality.** For eigenfunctions `eᵢ` of `V` at levels `-κᵢ²` (`κᵢ > 0`) and
`h ∈ Lᵖ`, there are `C, δ > 0` with `ψ(ε) ≤ L_N ∫ (V + εh)^p` whenever `|ε| < δ` and `V + εh` is
admissible, where `ψ = pertLower (κ²) H C γ` (`ψ(0) = ∑ κᵢ^{2γ}`, `ψ'(0) = γ ∑ κᵢ^{2γ-2} Hᵢᵢ`). -/
theorem firstVariation_le (hγ : 0 < γ) (hV : Admissible γ V) {e : Fin N → H1}
    (he : Orthonormal ℝ fun i => toL2 (e i)) {κ : Fin N → ℝ}
    (hκ : ∀ i, IsEigenfunction V (κ i) (e i)) (hκpos : ∀ i, 0 < κ i) {h : Plane → ℝ}
    (hhm : Measurable h) (hhp : MemLp h (ENNReal.ofReal (1 + γ))) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, |ε| < δ → Admissible γ (V + ε • h) →
      pertLower (fun i => κ i ^ 2) (potMatrix h e) C γ ε ≤
        (L N γ).toReal * (potentialNorm γ (V + ε • h)).toReal := by
  set d : Fin N → ℝ := fun i => κ i ^ 2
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
  set S := absSum (potMatrix h e)
  have hS := absSum_nonneg (potMatrix h e)
  refine ⟨2 * S ^ 2 / c₀ ^ 3, c₀ / (2 * (S + 1)), by positivity, fun ε hε hW => ?_⟩
  have hεS : |ε| * S ≤ c₀ / 2 := by
    have h1 : |ε| * (S + 1) ≤ c₀ / 2 := by
      rw [lt_div_iff₀ (by positivity)] at hε; linarith
    nlinarith [abs_nonneg ε]
  have hHerm := pertMatrix_isHermitian d (potMatrix_isHermitian h e) ε
  obtain ⟨hμ, hlow⟩ := pertLower_le hc₀ hc₀d hγ hεS hHerm
  have hFV := formBounded_of_memLp hγ hV.1 hV.2.2.1
  have hFh := formBounded_of_memLp hγ hhm hhp
  have hFW := formBounded_of_memLp hγ hW.1 hW.2.2.1
  have hRR := sum_ofReal_rpow_le_momentSum hγ hW he
    (formMatrix_add_smul hFV hFh ε hFW he hκ) hHerm
  exact hlow.trans (sum_rpow_le_L_mul hγ hW
    (fun i => le_trans (by positivity) (hμ i)) hRR)

end LTFixedRank
