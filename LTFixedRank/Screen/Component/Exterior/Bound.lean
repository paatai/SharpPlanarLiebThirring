import LTFixedRank.Screen.Component.Exterior.Cutoff
import LTFixedRank.Screen.Component.Setup
import LTFixedRank.Scalar.RankOne
import LTFixedRank.Optimizer.FirstVariation

/-!
# The exterior bound of a component

Paper, Section 3.1, "the other bound": for `f` supported beyond `S'/8`,
`⟨f, S_k f⟩ ≥ (1 - η) ‖f‖²` with `η → 0`, hence `‖f‖_*² ≤ (3 + η) ‖f‖²`.

* `formV_le_lpNorm`: `∫ Y g² ≤ ‖Y‖_p L₁^{1/p} ‖g‖²_{H¹}` (Hölder and `(scalar)` at momentum one);
* `eigen_tail`: an eigenfunction at a level `-b² ≤ -1/4` has `∫ W |χ u|² ≤ 8 ε K / R²` for the
  outer cutoff `χ` (`χ = 0` on `B(0,R)`, `|∇χ|² ≤ K/R²`) when the far part of `W` has relative
  form bound `ε ≤ 1/8` (testing the eigenvalue equation with `χ² u`);
* `inner_bsInv_eq`: `⟨f, S_k f⟩ = ‖f‖² + q_k(w, w)` with `w = R_k^W √W f` the weak solution of
  `q_k(w, ·) = ⟨f, √W ·⟩`;
* `qk_ge`: `q_k(w, w) ≥ -∑ⱼ q_k(w, uⱼ)² / (bⱼ² - k²)` from the `h₀` eigenfunctions and the
  positivity of `q_V` on their `L²`-orthogonal complement (`energy_nonneg_of_orth`, from
  `kSq W (h₀ + 1) = 0`).
-/

open MeasureTheory Filter Topology Matrix
open scoped ENNReal InnerProductSpace Gradient

noncomputable section

namespace LTFixedRank

namespace ExteriorBound

variable {γ : ℝ}

/-! ### The form bound of a potential in `Lᵖ` with constant `‖Y‖_p L₁^{1/p}` -/

lemma lpNorm_nonneg (γ : ℝ) (Y : Plane → ℝ) (hY0 : ∀ x, 0 ≤ Y x) : 0 ≤ lpNorm γ Y := by
  unfold lpNorm potInt
  exact Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hY0 x) _) _

lemma L1_nonneg (γ : ℝ) : 0 ≤ L1 γ := ENNReal.toReal_nonneg

theorem formV_le_lpNorm (hγ : 0 < γ) {Y : Plane → ℝ} (hYm : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) (g : H1) :
    formV Y g g ≤ lpNorm γ Y * L1 γ ^ (1 / Exps.p γ) * ‖g‖ ^ 2 := by
  set c := lpNorm γ Y * L1 γ ^ (1 / Exps.p γ) with hc_def
  have hc : 0 ≤ c := mul_nonneg (lpNorm_nonneg γ Y hY0) (Real.rpow_nonneg (L1_nonneg γ) _)
  have hp := Exps.holderConjugate hγ
  have htest : ∀ φ : testFunctions, ∫⁻ x, ENNReal.ofReal (Y x) *
      ENNReal.ofReal ((φ : Plane → ℝ) x ^ 2) ≤ ENNReal.ofReal (c * ‖ofTest φ‖ ^ 2) := by
    intro φ
    have hφ2c : Continuous fun x => (φ : Plane → ℝ) x ^ 2 := φ.2.1.continuous.pow 2
    have hφ2s : HasCompactSupport fun x => (φ : Plane → ℝ) x ^ 2 :=
      φ.2.2.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
    have hφQ : MemLp (fun x => (φ : Plane → ℝ) x ^ 2) (ENNReal.ofReal (Exps.Q γ)) volume :=
      hφ2c.memLp_of_hasCompactSupport hφ2s
    have hint : Integrable (fun x => Y x * (φ : Plane → ℝ) x ^ 2) := by
      have hloc := hYp.locallyIntegrable (by simp; linarith)
      simpa [smul_eq_mul] using hloc.integrable_smul_right_of_hasCompactSupport hφ2c hφ2s
    have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hp
      (Eventually.of_forall fun x => hY0 x) (Eventually.of_forall fun x => sq_nonneg _)
      (by simpa [Exps.p] using hYp) hφQ
    have e1 : (∫ x, Y x ^ Exps.p γ) ^ (1 / Exps.p γ) = lpNorm γ Y := by
      rw [lpNorm, potInt, setIntegral_univ]
    have e2 : ∫ x, ((φ : Plane → ℝ) x ^ 2) ^ Exps.Q γ = ∫ x, |(φ : Plane → ℝ) x| ^ (2 * Exps.Q γ) :=
      integral_congr_ae (Eventually.of_forall fun x => by
        simp only
        rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
        norm_num)
    have hgn := scalar_gn hγ one_pos φ.2
    simp only [Real.one_rpow, div_one, one_pow, one_mul] at hgn
    rw [e1, e2] at hH
    have hbound : ∫ x, Y x * (φ : Plane → ℝ) x ^ 2 ≤ c * ‖ofTest φ‖ ^ 2 := by
      refine hH.trans ?_
      rw [hc_def, norm_ofTest_sq, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (lpNorm_nonneg γ Y hY0)
      linarith
    have e3 := ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => mul_nonneg (hY0 x) (sq_nonneg _))
    calc ∫⁻ x, ENNReal.ofReal (Y x) * ENNReal.ofReal ((φ : Plane → ℝ) x ^ 2)
        = ∫⁻ x, ENNReal.ofReal (Y x * (φ : Plane → ℝ) x ^ 2) :=
          lintegral_congr fun x => (ENNReal.ofReal_mul (hY0 x)).symm
      _ = ENNReal.ofReal (∫ x, Y x * (φ : Plane → ℝ) x ^ 2) := e3.symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hbound
  have hl := lintegral_le_of_test hYm.ennreal_ofReal (fun _ => ENNReal.ofReal_ne_top) htest g
  have hFB := formBounded_of_memLp hγ hYm hYp
  rw [formV_apply hFB, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => by
      show 0 ≤ Y x * toL2 g x * toL2 g x
      rw [mul_assoc]; exact mul_nonneg (hY0 x) (mul_self_nonneg _))
    (hFB.1 g g).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (le_of_eq ?_) hl)
  refine lintegral_congr fun x => ?_
  rw [mul_assoc, ENNReal.ofReal_mul (hY0 x), sq]

/-! ### The outer cutoff -/

lemma abs_cutoffOut_le (R : ℝ) (x : Plane) : |cutoffOut R x| ≤ 1 := by
  simp only [cutoffOut, cutOut₁]; exact Real.abs_sin_le_one _

lemma cutoffOut_of_two_le {R : ℝ} (hR : 0 < R) {x : Plane} (hx : 2 * R ≤ ‖x‖) :
    cutoffOut R x = 1 := by
  refine cutOut₁_of_le_norm ?_
  rw [norm_inv_smul hR, le_div_iff₀ hR]
  linarith

/-- `cutoffOut R` is a cutoff with `|χ| ≤ 1` and `‖∇χ‖ ≤ √K₀ / R`. -/
theorem exists_cutoffOut : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ R : ℝ, 0 < R →
    Cutoff (cutoffOut R) 1 (Real.sqrt K₀ / R) := by
  obtain ⟨K₀, hK₀, hP⟩ := isPartition_cutoff
  refine ⟨K₀, hK₀, fun R hR => ⟨(hP R hR).smooth_out, abs_cutoffOut_le R, fun x => ?_⟩⟩
  have h := (hP R hR).grad_le x
  have h2 : ‖fderiv ℝ (cutoffOut R) x‖ ^ 2 ≤ (Real.sqrt K₀ / R) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hK₀]
    nlinarith [sq_nonneg ‖fderiv ℝ (cutoffIn R) x‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

/-! ### Tails of eigenfunctions -/

lemma norm_sq_L2_eq_integral (f : L2) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [RCLike.inner_apply, conj_trivial, sq]

lemma norm_sq_L2vec_eq_integral (f : Lp Plane 2 (volume : Measure Plane)) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x => real_inner_self_eq_norm_sq _)

lemma integrable_sq_L2 (f : L2) : Integrable fun x => f x ^ 2 :=
  (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)

lemma integrable_norm_sq_L2vec (f : Lp Plane 2 (volume : Measure Plane)) :
    Integrable fun x => ‖f x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f).norm).1 (Lp.memLp f).norm

variable {χ : Plane → ℝ} {B : ℝ}

/-- Testing the eigenvalue equation with `χ² u`: for an eigenfunction `u` (`‖u‖ = 1`) at a level
`-b² ≤ -1/4` and a potential whose part `Wf` on `{χ ≠ 0}` has relative form bound `ε ≤ 1/8`,
`‖χ u‖²_{H¹} ≤ 8 B²` and `∫ W |χ u|² ≤ 8 ε B²`. -/
theorem eigen_tail (hγ : 0 < γ) {W Wf : Plane → ℝ} (hW : Admissible γ W) (hχ : Cutoff χ 1 B)
    (hWf : FormBounded Wf) (hWfW : ∀ x, χ x ≠ 0 → Wf x = W x) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 8) (hform : ∀ g : H1, formV Wf g g ≤ ε * ‖g‖ ^ 2) {u : H1} {b : ℝ}
    (hu : IsEigenfunction W b u) (hnorm : ‖toL2 u‖ = 1) (hb : 1 / 4 ≤ b ^ 2) :
    ‖mulH1 hχ u‖ ^ 2 ≤ 8 * B ^ 2 ∧ formV W (mulH1 hχ u) (mulH1 hχ u) ≤ 8 * ε * B ^ 2 := by
  have hFB := formBounded_of_memLp hγ hW.1 hW.2.2.1
  set w := mulH1 hχ u
  set w2 := mulH1 hχ w
  have hw := coeFn_toL2_mulH1 hχ u
  have hw2 := coeFn_toL2_mulH1 hχ w
  have hgw := coeFn_grad_mulH1 hχ u
  have hgw2 := coeFn_grad_mulH1 hχ w
  have hgχ := hχ.norm_gradient_le
  -- the three terms of the eigenvalue equation tested with `w2 = χ² u`
  have hA : ⟪grad u, grad w2⟫_ℝ =
      ‖grad w‖ ^ 2 - ∫ x, toL2 u x ^ 2 * ‖gradient χ x‖ ^ 2 := by
    have hI2 : Integrable fun x => toL2 u x ^ 2 * ‖gradient χ x‖ ^ 2 := by
      refine ((integrable_sq_L2 (toL2 u)).mul_const (B ^ 2)).mono'
        ((Lp.aestronglyMeasurable _).pow 2 |>.mul
          (hχ.measurable_gradient.norm.pow_const 2).aestronglyMeasurable) ?_
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hgχ x) 2) (sq_nonneg _)
    rw [norm_sq_L2vec_eq_integral, ← integral_sub (integrable_norm_sq_L2vec _) hI2, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw, hgw, hgw2] with x h1 h2 h3
    rw [h3, h2, h1]
    simp only [inner_add_right, inner_smul_right, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    ring
  have hB : formV W u w2 = formV W w w := by
    rw [formV_apply hFB, formV_apply hFB]
    refine integral_congr_ae ?_
    filter_upwards [hw, hw2] with x h1 h2
    rw [h2, h1]; ring
  have hC : ⟪toL2 u, toL2 w2⟫_ℝ = ‖toL2 w‖ ^ 2 := by
    rw [norm_sq_L2_eq_integral, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw, hw2] with x h1 h2
    rw [h2, h1]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hD : formV W w w = formV Wf w w := by
    rw [formV_apply hFB, formV_apply hWf]
    refine integral_congr_ae ?_
    filter_upwards [hw] with x h1
    rw [h1]
    by_cases hx : χ x = 0
    · simp [hx]
    · rw [hWfW x hx]
  have hE : ∫ x, toL2 u x ^ 2 * ‖gradient χ x‖ ^ 2 ≤ B ^ 2 := by
    have : ∫ x, toL2 u x ^ 2 * ‖gradient χ x‖ ^ 2 ≤ ∫ x, toL2 u x ^ 2 * B ^ 2 := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
        ((integrable_sq_L2 (toL2 u)).mul_const _) (Eventually.of_forall fun x => ?_)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hgχ x) 2) (sq_nonneg _)
    rw [integral_mul_const, ← norm_sq_L2_eq_integral, hnorm, one_pow, one_mul] at this
    exact this
  have heq := hu w2
  rw [hA, hB, hC] at heq
  have hF := hform w
  rw [norm_sq_eq] at hF
  have hFnn : 0 ≤ formV W w w := formV_self_nonneg (hW.sqrtMulOK hγ) w
  rw [hD] at hFnn ⊢
  have ha := sq_nonneg ‖toL2 w‖
  have hg := sq_nonneg ‖grad w‖
  have hsum : ‖toL2 w‖ ^ 2 + ‖grad w‖ ^ 2 ≤ 8 * B ^ 2 := by nlinarith
  refine ⟨by rw [norm_sq_eq]; exact hsum, ?_⟩
  nlinarith

/-! ### `⟨f, S_k f⟩` through the weak solution of `q_k(w, ·) = ⟨f, √W ·⟩` -/

/-- The form `q_k(f, g) = ⟨∇f, ∇g⟩ + k² ⟨f, g⟩ - ∫ W f g` on `H¹`. -/
def qForm (W : Plane → ℝ) (k : ℝ) : H1 →L[ℝ] H1 →L[ℝ] ℝ := innerU k - formV W

lemma qForm_apply (W : Plane → ℝ) (k : ℝ) (f g : H1) :
    qForm W k f g = innerU k f g - formV W f g := rfl

lemma qForm_comm (W : Plane → ℝ) (k : ℝ) (f g : H1) : qForm W k f g = qForm W k g f := by
  rw [qForm_apply, qForm_apply, innerU_comm, formV_comm]

theorem inner_bsInv_eq (hγ : 0 < γ) {W : Plane → ℝ} (hW : BSData γ W) {k : ℝ} (hk : 0 < k)
    (hinv : ∀ g, (1 - bsMul W k) (bsInv W k g) = g) (f : L2) :
    ∃ w : H1, (∀ z : H1, qForm W k w z = ⟪f, sqrtMul W z⟫_ℝ) ∧
      ⟪f, bsInv W k f⟫_ℝ = ‖f‖ ^ 2 + qForm W k w w := by
  have hOK := hW.sqrtMulOK hγ
  set g := bsInv W k f
  set w : H1 := toH1 k (ContinuousLinearMap.adjoint (bsSqrt W k) g)
  have hsq : sqrtMul W w = bsMul W k g := by
    rw [bsMul_eq_comp_adjoint hγ hW hk]; rfl
  have hin : ∀ z : H1, innerU k w z = ⟪g, sqrtMul W z⟫_ℝ := fun z => by
    have h := inner_H1u hk.ne' (ContinuousLinearMap.adjoint (bsSqrt W k) g) ((toH1 k).symm z)
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.adjoint_inner_left] at h
    rw [← h]; rfl
  have hfg : g - bsMul W k g = f := by
    have := hinv f
    rwa [sub_apply, one_apply_eq_self] at this
  have hq : ∀ z : H1, qForm W k w z = ⟪f, sqrtMul W z⟫_ℝ := fun z => by
    rw [qForm_apply, hin, ← inner_sqrtMul hOK, hsq, ← inner_sub_left, hfg]
  refine ⟨w, hq, ?_⟩
  have hg : g = f + sqrtMul W w := by rw [hsq, ← hfg]; abel
  rw [hq, hg, inner_add_right, real_inner_self_eq_norm_sq]

/-! ### The spectral lower bound for `q_k` -/

theorem qForm_ge {W : Plane → ℝ} {m : ℕ} (e : Fin m → H1)
    (he : Orthonormal ℝ fun i => toL2 (e i)) (κ : Fin m → ℝ)
    (hκ : ∀ i, IsEigenfunction W (κ i) (e i)) {k : ℝ} (hgap : ∀ i, k ^ 2 < κ i ^ 2)
    (hpos : ∀ p : H1, (∀ i, ⟪toL2 p, toL2 (e i)⟫_ℝ = 0) → 0 ≤ energyH1 W p) (w : H1) :
    -(∑ i, qForm W k w (e i) ^ 2 / (κ i ^ 2 - k ^ 2)) ≤ qForm W k w w := by
  set Q := qForm W k
  have hQe : ∀ i z, Q (e i) z = (k ^ 2 - κ i ^ 2) * ⟪toL2 (e i), toL2 z⟫_ℝ := fun i z => by
    have := hκ i z
    rw [qForm_apply, innerU_apply]; linarith
  set c : Fin m → ℝ := fun i => ⟪toL2 w, toL2 (e i)⟫_ℝ
  set n : H1 := ∑ i, c i • e i
  set p : H1 := w - n
  have hon := orthonormal_iff_ite.1 he
  have hne : ∀ j, ⟪toL2 n, toL2 (e j)⟫_ℝ = c j := fun j => by
    simp only [n, map_sum, map_smul, sum_inner, inner_smul_left, RCLike.conj_to_real, hon,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hpe : ∀ j, ⟪toL2 p, toL2 (e j)⟫_ℝ = 0 := fun j => by
    simp only [p, map_sub, inner_sub_left, hne, c, sub_self]
  have hep : ∀ j, ⟪toL2 (e j), toL2 p⟫_ℝ = 0 := fun j => by rw [real_inner_comm]; exact hpe j
  have hQnp : Q n p = 0 := by
    simp only [n, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hQe, hep, mul_zero, Finset.sum_const_zero]
  have hQnn : Q n n = ∑ i, (k ^ 2 - κ i ^ 2) * c i ^ 2 := by
    have : ∀ i, Q (e i) n = (k ^ 2 - κ i ^ 2) * c i := fun i => by
      rw [hQe, real_inner_comm, hne]
    have hn_def : n = ∑ i, c i • e i := rfl
    nth_rewrite 1 [hn_def]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, this]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hQpp : 0 ≤ Q p p := by
    rw [qForm_apply, innerU_self]
    have := hpos p hpe
    unfold energyH1 at this
    nlinarith [sq_nonneg ‖toL2 p‖]
  have hw : w = n + p := by simp [p]
  have hQww : Q w w = Q n n + 2 * Q n p + Q p p := by
    rw [hw]
    simp only [map_add, add_apply]
    rw [qForm_comm W k p n]; ring
  have hQwe : ∀ i, Q w (e i) = (k ^ 2 - κ i ^ 2) * c i := fun i => by
    rw [qForm_comm, hQe, real_inner_comm]
  rw [hQww, hQnp, hQnn]
  simp only [hQwe]
  have : ∀ i, (k ^ 2 - κ i ^ 2) * c i ^ 2 = -(((k ^ 2 - κ i ^ 2) * c i) ^ 2 / (κ i ^ 2 - k ^ 2)) :=
    fun i => by
      have := hgap i
      field_simp
      ring
  simp only [this, Finset.sum_neg_distrib]
  linarith

/-! ### Positivity of `q_V` on the complement of the `m` eigenfunctions -/

theorem energy_nonneg_of_orth (hγ : 0 < γ) {W : Plane → ℝ} (hW : Admissible γ W) {m : ℕ}
    (hcount : kSq W (m + 1) = 0) (e : Fin m → H1) (he : Orthonormal ℝ fun i => toL2 (e i))
    (κ : Fin m → ℝ) (hκ : ∀ i, IsEigenfunction W (κ i) (e i)) (hκpos : ∀ i, 0 < κ i ^ 2)
    (p : H1) (hp : ∀ i, ⟪toL2 p, toL2 (e i)⟫_ℝ = 0) : 0 ≤ energyH1 W p := by
  by_contra hneg
  push Not at hneg
  have hp0 : p ≠ 0 := by
    rintro rfl; simp [energyH1] at hneg
  have hn : 0 < ‖toL2 p‖ := norm_pos_iff.2 (toL2_ne_zero hp0)
  set p' : H1 := ‖toL2 p‖⁻¹ • p
  have hp'n : ‖toL2 p'‖ = 1 := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn.ne']
  have hp'e : ∀ i, ⟪toL2 p', toL2 (e i)⟫_ℝ = 0 := fun i => by
    rw [map_smul, inner_smul_left, hp i, mul_zero]
  have hEp' : energyH1 W p' = ‖toL2 p‖⁻¹ ^ 2 * energyH1 W p := by
    simp only [energyH1, p', map_smul, norm_smul, smul_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_inv, abs_norm]
    ring
  have hd : 0 < -energyH1 W p' := by
    rw [hEp']; have : 0 < ‖toL2 p‖⁻¹ ^ 2 := by positivity
    nlinarith
  obtain ⟨e', he'L, he'C⟩ : ∃ e' : Fin (m + 1) → H1, e' (Fin.last m) = p' ∧
      ∀ i, e' i.castSucc = e i := ⟨Fin.lastCases p' e, by simp, by simp⟩
  obtain ⟨d, hdL, hdC⟩ : ∃ d : Fin (m + 1) → ℝ, d (Fin.last m) = -energyH1 W p' ∧
      ∀ i, d i.castSucc = κ i ^ 2 := ⟨Fin.lastCases (-energyH1 W p') fun i => κ i ^ 2, by simp,
        by simp⟩
  have hon := orthonormal_iff_ite.1 he
  have he' : Orthonormal ℝ fun i => toL2 (e' i) := by
    rw [orthonormal_iff_ite]
    intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rw [he'L, real_inner_self_eq_norm_sq, hp'n, ite_eq_left rfl]; norm_num
      | cast j => rw [he'L, he'C, hp'e, ite_eq_right (Fin.castSucc_lt_last j).ne']
    | cast i =>
      induction j using Fin.lastCases with
      | last => rw [he'L, he'C, real_inner_comm, hp'e, ite_eq_right (Fin.castSucc_lt_last i).ne]
      | cast j => rw [he'C, he'C, hon]; simp only [Fin.castSucc_inj]
  have hEig : ∀ i z, ⟪grad (e i), grad z⟫_ℝ - formV W (e i) z =
      -(κ i ^ 2) * ⟪toL2 (e i), toL2 z⟫_ℝ := fun i z => hκ i z
  have hA : ∀ i j, formMatrix W e' i j = if i = j then d i else 0 := by
    intro i j
    simp only [formMatrix]
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        rw [he'L, hdL, ite_eq_left rfl, energyH1, real_inner_self_eq_norm_sq]; ring
      | cast j =>
        have := hEig j p'
        rw [show ⟪toL2 (e j), toL2 p'⟫_ℝ = 0 by rw [real_inner_comm]; exact hp'e j] at this
        rw [he'L, he'C, ite_eq_right (Fin.castSucc_lt_last j).ne', formV_comm W p' (e j),
          real_inner_comm (grad (e j))]
        linarith
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        have := hEig i p'
        rw [show ⟪toL2 (e i), toL2 p'⟫_ℝ = 0 by rw [real_inner_comm]; exact hp'e i] at this
        rw [he'L, he'C, ite_eq_right (Fin.castSucc_lt_last i).ne]
        linarith
      | cast j =>
        have := hEig i (e j)
        rw [hon] at this
        rw [he'C, he'C]
        simp only [Fin.castSucc_inj]
        by_cases h : i = j
        · subst h; simp only [ite_true, mul_one, hdC] at this ⊢; linarith
        · simp only [h, ite_false, mul_zero] at this ⊢; linarith
  set c := min (-energyH1 W p') (Finset.univ.inf' ⟨0, Finset.mem_univ _⟩
    fun i : Fin (m + 1) => d i)
  have hdc : ∀ i, c ≤ d i := fun i => (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
  have hdpos : ∀ i, 0 < d i := by
    intro i
    induction i using Fin.lastCases with
    | last => rw [hdL]; exact hd
    | cast i => rw [hdC]; exact hκpos i
  have hc : 0 < c := by
    refine lt_min hd ?_
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' ⟨0, Finset.mem_univ _⟩ fun i : Fin (m + 1) => d i
    rw [hi]; exact hdpos i
  have hle : ENNReal.ofReal c ≤ kSq W (m + 1) := by
    rw [kSq_eq_H1 hγ hW]
    set F := (⊤ : Submodule ℝ (Fin (m + 1) → ℝ)).map (spanCombo e')
    have hFr : Module.finrank ℝ F = m + 1 := by
      rw [← (Submodule.equivMapOfInjective _ (spanCombo_injective he') ⊤).finrank_eq]
      simp
    refine le_iSup_of_le F (le_iSup_of_le hFr ?_)
    refine le_iInf fun f => le_iInf fun hf => le_iInf fun hf0 => ?_
    obtain ⟨x, -, rfl⟩ := Submodule.mem_map.1 hf
    have hx0 : x ≠ 0 := by rintro rfl; exact hf0 (map_zero _)
    have hxx : 0 < x ⬝ᵥ x := by
      rcases (show 0 ≤ x ⬝ᵥ x from Finset.sum_nonneg fun j _ => mul_self_nonneg _).lt_or_eq
        with h | h
      · exact h
      · exact absurd (dotProduct_self_eq_zero.1 h.symm) hx0
    have hnorm : ‖toL2 (spanCombo e' x)‖ ^ 2 = x ⬝ᵥ x := by
      rw [← real_inner_self_eq_norm_sq, inner_toL2_spanCombo he']
    have hq : x ⬝ᵥ formMatrix W e' *ᵥ x = ∑ i, d i * x i ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, hA, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hge : c * (x ⬝ᵥ x) ≤ x ⬝ᵥ formMatrix W e' *ᵥ x := by
      rw [hq, dotProduct, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [← sq]; exact mul_le_mul_of_nonneg_right (hdc i) (sq_nonneg _)
    rw [energyH1_spanCombo, hnorm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [neg_div, neg_neg, le_div_iff₀ hxx]
    exact hge
  rw [hcount, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
  linarith

/-! ### The exterior bound at a fixed index -/

lemma inner_sqrtMul_eq (hγ : 0 < γ) {W : Plane → ℝ} (hW : Admissible γ W) (g : L2) (z : H1) :
    ⟪g, sqrtMul W z⟫_ℝ = ∫ x, g x * (Real.sqrt (W x) * toL2 z x) := by
  have hOK := hW.sqrtMulOK hγ
  rw [sqrtMul_apply hOK, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_sqrtMul hOK z)] with x hx
  rw [hx]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem exterior_bound_aux (hγ : 0 < γ) {W : Plane → ℝ} (hW : Admissible γ W) {k R ε K₀ : ℝ}
    (hk : 0 < k) (hk2 : k ^ 2 ≤ 1 / 8) (hR : 0 < R) (hK₀ : 0 ≤ K₀)
    (hχ : Cutoff (cutoffOut R) 1 (Real.sqrt K₀ / R))
    (hinv : ∀ g, (1 - bsMul W k) (bsInv W k g) = g) {m : ℕ} (e : Fin m → H1)
    (he : Orthonormal ℝ fun i => toL2 (e i)) (κ : Fin m → ℝ)
    (hκ : ∀ i, IsEigenfunction W (κ i) (e i)) (hκ4 : ∀ i, 1 / 4 ≤ κ i ^ 2)
    (hpos : ∀ p : H1, (∀ i, ⟪toL2 p, toL2 (e i)⟫_ℝ = 0) → 0 ≤ energyH1 W p)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 8)
    (hform : ∀ g : H1, formV ({x | R ≤ ‖x‖}.indicator W) g g ≤ ε * ‖g‖ ^ 2)
    (g : L2) (hg : ∀ᵐ x ∂volume, ‖x‖ < 2 * R → g x = 0) :
    (1 - 64 * m * ε * K₀ / R ^ 2) * ‖g‖ ^ 2 ≤ ⟪g, bsInv W k g⟫_ℝ := by
  obtain ⟨w, hwq, hgS⟩ := inner_bsInv_eq hγ hW.bsData hk hinv g
  have hgap : ∀ i, k ^ 2 < κ i ^ 2 := fun i => by linarith [hκ4 i]
  have hQ := qForm_ge e he κ hκ hgap hpos w
  set Wf := {x | R ≤ ‖x‖}.indicator W
  have hS : MeasurableSet {x : Plane | R ≤ ‖x‖} := measurableSet_le measurable_const measurable_norm
  have hWfm : Measurable Wf := hW.1.indicator hS
  have hWf : FormBounded Wf := formBounded_of_memLp hγ hWfm (hW.2.2.1.indicator hS.nullMeasurableSet)
  have hWfW : ∀ x, cutoffOut R x ≠ 0 → Wf x = W x := fun x hx => by
    have : R ≤ ‖x‖ := by
      by_contra h; exact hx (cutoffOut_of_norm_le hR (not_le.1 h).le)
    simp [Wf, Set.indicator_of_mem (show x ∈ {x | R ≤ ‖x‖} from this)]
  have hB2 : (Real.sqrt K₀ / R) ^ 2 = K₀ / R ^ 2 := by rw [div_pow, Real.sq_sqrt hK₀]
  have hterm : ∀ i, qForm W k w (e i) ^ 2 / (κ i ^ 2 - k ^ 2) ≤
      8 * (‖g‖ ^ 2 * (8 * ε * (K₀ / R ^ 2))) := by
    intro i
    have htail := (eigen_tail hγ hW hχ hWf hWfW hε0 hε hform (hκ i) (he.1 i) (hκ4 i)).2
    rw [hB2] at htail
    have heq : qForm W k w (e i) = ⟪g, sqrtMul W (mulH1 hχ (e i))⟫_ℝ := by
      rw [hwq, inner_sqrtMul_eq hγ hW, inner_sqrtMul_eq hγ hW]
      refine integral_congr_ae ?_
      filter_upwards [hg, coeFn_toL2_mulH1 hχ (e i)] with x h1 h2
      rw [h2]
      by_cases hx : ‖x‖ < 2 * R
      · rw [h1 hx]; ring
      · rw [cutoffOut_of_two_le hR (not_lt.1 hx)]; ring
    have hcs : qForm W k w (e i) ^ 2 ≤ ‖g‖ ^ 2 * (8 * ε * (K₀ / R ^ 2)) := by
      rw [heq]
      have h1 := real_inner_mul_inner_self_le g (sqrtMul W (mulH1 hχ (e i)))
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
      have h2 : ‖sqrtMul W (mulH1 hχ (e i))‖ ^ 2 ≤ 8 * ε * (K₀ / R ^ 2) := by
        rw [← real_inner_self_eq_norm_sq, inner_sqrtMul (hW.sqrtMulOK hγ)]
        linarith
      calc ⟪g, sqrtMul W (mulH1 hχ (e i))⟫_ℝ ^ 2 ≤ ‖g‖ ^ 2 * ‖sqrtMul W (mulH1 hχ (e i))‖ ^ 2 := by
            rw [sq]; exact h1
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    have hκk : 1 / 8 ≤ κ i ^ 2 - k ^ 2 := by linarith [hκ4 i]
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg (qForm W k w (e i))]
  have hsum : ∑ i, qForm W k w (e i) ^ 2 / (κ i ^ 2 - k ^ 2) ≤
      m * (8 * (‖g‖ ^ 2 * (8 * ε * (K₀ / R ^ 2)))) := by
    calc ∑ i, qForm W k w (e i) ^ 2 / (κ i ^ 2 - k ^ 2) ≤ ∑ _i : Fin m,
          8 * (‖g‖ ^ 2 * (8 * ε * (K₀ / R ^ 2))) := Finset.sum_le_sum fun i _ => hterm i
      _ = _ := by simp
  rw [hgS]
  have : 64 * m * ε * K₀ / R ^ 2 * ‖g‖ ^ 2 = m * (8 * (‖g‖ ^ 2 * (8 * ε * (K₀ / R ^ 2)))) := by
    field_simp; ring
  nlinarith

end ExteriorBound

end LTFixedRank
