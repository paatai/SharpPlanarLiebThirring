import LTFixedRank.Screen.Repulsive
import LTFixedRank.Screen.Joining.Matrix

/-!
# The matrix comparison `Φ₊ = Φ - bᵀH⁻¹b + o(Σ)`

Paper, Section 3.2, "To compare with the matrix expression". With `w_i = ⨍_{B_i} Φ₊(z,y) dz` and
`Λ = diag λ_i`, `λ_i = (τ_i - B_i)⁻¹`, the disc-averaged resolvent identity reads
`(I + JΛ) w = b(y) + e'`; since `H Λ = I + JΛ` exactly (`H = Λ⁻¹ + J = Z + K`), this gives
`Λ w = H⁻¹ b(y) + H⁻¹ e'` with no Neumann inversion, and `abs_marginH_inv_mulVec_le` bounds
`H⁻¹ e'`. For exterior `x`, replacing `Φ(x,z)` by `b_i(x)` on disc `i` costs
`ε(1+ε) λ_i b_i(x) b_i(y)` by Cauchy–Schwarz in `L²(ν_i)` and `0 ≤ Φ₊ ≤ Φ`.

* `lam_w_approx`: the finite-dimensional step;
* `repulsive_matrix`: the comparison, deterministic with explicit `ε, η`.
-/

open MeasureTheory Filter Topology Metric Matrix
open scoped ENNReal

noncomputable section

namespace LTFixedRank

/-- The error constant of the matrix comparison. -/
def matrixErr (m : ℕ) (δ C₂ ε η : ℝ) : ℝ :=
  ε * (1 + ε) / δ + marginConst m δ C₂ * (ε + (1 + ε) / δ * (ε * (1 + C₂) + η))

namespace Repulsive

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The finite-dimensional step: from the averaged identity `a_j = w_j + Σ_i λ_i t_ji` with
`a ≈ β`, `0 ≤ w ≤ (1+ε) β`, `t_ji ≈ J_ji w_i`, conclude `λ_i w_i ≈ (H⁻¹ β)_i`. -/
theorem lam_w_approx {τ B : ι → ℝ} {K J₀ : Matrix ι ι ℝ} {δ ε₀ : ℝ}
    (hM : MarginHyp τ B K J₀ δ ε₀) {C₂ : ℝ} (hC₂ : 0 ≤ C₂) {β : ι → ℝ} (hβ0 : ∀ i, 0 ≤ β i)
    (hrow : ∀ i, ∑ j, K i j * β j / τ j ≤ C₂ * β i) {ε η Cown : ℝ} (hε : 0 ≤ ε)
    (hCown : 0 ≤ Cown) (hη : ∀ i, Cown / τ i ≤ η) {a w : ι → ℝ} {t : ι → ι → ℝ}
    (hid : ∀ j, a j = w j + ∑ i, (τ i - B i)⁻¹ * t j i)
    (ha : ∀ j, |a j - β j| ≤ ε * β j) (hw0 : ∀ i, 0 ≤ w i) (hw : ∀ i, w i ≤ (1 + ε) * β i)
    (hto : ∀ j, |t j j - B j * w j| ≤ Cown * w j)
    (htx : ∀ j i, j ≠ i → |t j i - K j i * w i| ≤ ε * K j i * w i) (i : ι) :
    |(τ i - B i)⁻¹ * w i - ((marginH τ K)⁻¹ *ᵥ β) i| ≤
      marginConst (Fintype.card ι) δ C₂ * (ε + (1 + ε) / δ * (ε * (1 + C₂) + η)) * β i / τ i := by
  set lam : ι → ℝ := fun i => (τ i - B i)⁻¹
  have hδ := hM.δ_pos
  have hgap : ∀ i, 0 < τ i - B i := fun i => by
    have := hM.margin₁ i; have := hM.τ_pos i; nlinarith
  have hlam0 : ∀ i, 0 ≤ lam i := fun i => (inv_pos.2 (hgap i)).le
  have hlam : ∀ i, lam i ≤ 1 / (δ * τ i) := fun i => by
    simp only [lam]
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (mul_pos hδ (hM.τ_pos i)) (hM.margin₁ i)
  set v : ι → ℝ := fun i => lam i * w i
  set H := marginH τ K
  set e : ι → ℝ := H *ᵥ v - β
  -- `(H v)_j = w_j + B_j λ_j w_j + Σ_i K_ji λ_i w_i`
  have hHv : ∀ j, (H *ᵥ v) j = w j + B j * lam j * w j + ∑ i, K j i * v i := by
    intro j
    simp only [H, mulVec, dotProduct, marginH_apply, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have : τ j * v j = w j + B j * lam j * w j := by
      simp only [v, lam]
      field_simp [(hgap j).ne']
      ring
    rw [this]
  -- the residual
  have he : ∀ j, |e j| ≤ (ε + (1 + ε) / δ * (ε * (1 + C₂) + η)) * β j := by
    intro j
    have hej : e j = (a j - β j) - ∑ i, lam i * (t j i -
        ((if i = j then B j else 0) + K j i) * w i) := by
      simp only [e, Pi.sub_apply, hHv, hid j, mul_sub, Finset.sum_sub_distrib, add_mul,
        mul_add, Finset.sum_add_distrib]
      have h1 : ∑ i, lam i * ((if i = j then B j else 0) * w i) = B j * lam j * w j := by
        simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]
        ring
      have h2 : ∑ i, lam i * (K j i * w i) = ∑ i, K j i * v i :=
        Finset.sum_congr rfl fun i _ => by simp only [v]; ring
      rw [h1, h2]
      ring
    have hterm : ∀ i, |lam i * (t j i - ((if i = j then B j else 0) + K j i) * w i)| ≤
        lam i * (((if i = j then Cown else 0) + ε * K j i) * w i) := by
      intro i
      rw [abs_mul, abs_of_nonneg (hlam0 i)]
      refine mul_le_mul_of_nonneg_left ?_ (hlam0 i)
      by_cases hij : i = j
      · subst hij
        simp only [ite_true, hM.K_diag, add_zero, mul_zero]
        exact hto i
      · simp only [hij, ite_false, zero_add]
        exact (htx j i (Ne.symm hij)).trans_eq (by ring)
    have hsum : ∑ i, lam i * (((if i = j then Cown else 0) + ε * K j i) * w i) ≤
        (1 + ε) / δ * (ε * C₂ + η) * β j := by
      have hs : ∑ i, lam i * (((if i = j then Cown else 0) + ε * K j i) * w i) =
          lam j * Cown * w j + ε * ∑ i, K j i * (lam i * w i) := by
        simp only [add_mul, mul_add, Finset.sum_add_distrib, ite_mul, zero_mul, mul_ite,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun i _ => by ring
      rw [hs]
      have hCw : lam j * Cown * w j ≤ (1 + ε) / δ * η * β j := by
        calc lam j * Cown * w j ≤ 1 / (δ * τ j) * Cown * ((1 + ε) * β j) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hlam j) hCown) (hw j) (hw0 j)
                (mul_nonneg (one_div_nonneg.2 (mul_pos hδ (hM.τ_pos j)).le) hCown)
          _ = (1 + ε) / δ * (Cown / τ j) * β j := by
              field_simp [(hM.τ_pos j).ne']
          _ ≤ (1 + ε) / δ * η * β j := by
              gcongr
              · have := hβ0 j; positivity
              · exact hη j
      have hKw : ∑ i, K j i * (lam i * w i) ≤ (1 + ε) / δ * (C₂ * β j) := by
        calc ∑ i, K j i * (lam i * w i) ≤ ∑ i, (1 + ε) / δ * (K j i * β i / τ i) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hK := hM.K_nonneg j i
              calc K j i * (lam i * w i) ≤ K j i * (1 / (δ * τ i) * ((1 + ε) * β i)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul (hlam i) (hw i) (hw0 i)
                      (one_div_nonneg.2 (mul_pos hδ (hM.τ_pos i)).le)) hK
                _ = (1 + ε) / δ * (K j i * β i / τ i) := by
                    field_simp [(hM.τ_pos i).ne']
          _ = (1 + ε) / δ * ∑ i, K j i * β i / τ i := by rw [Finset.mul_sum]
          _ ≤ (1 + ε) / δ * (C₂ * β j) := by
              gcongr
              exact hrow j
      have : ε * ∑ i, K j i * (lam i * w i) ≤ ε * ((1 + ε) / δ * (C₂ * β j)) :=
        mul_le_mul_of_nonneg_left hKw hε
      nlinarith
    rw [hej]
    calc |(a j - β j) - ∑ i, lam i * (t j i - ((if i = j then B j else 0) + K j i) * w i)|
        ≤ |a j - β j| + ∑ i, |lam i * (t j i - ((if i = j then B j else 0) + K j i) * w i)| :=
          (abs_sub _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ε * β j + (1 + ε) / δ * (ε * C₂ + η) * β j :=
          add_le_add (ha j) ((Finset.sum_le_sum fun i _ => hterm i).trans hsum)
      _ ≤ (ε + (1 + ε) / δ * (ε * (1 + C₂) + η)) * β j := by
          have := hβ0 j
          have : 0 ≤ (1 + ε) / δ * ε * β j := by positivity
          nlinarith
  -- invert `H`
  have hHu : IsUnit H.det := isUnit_iff_ne_zero.2 hM.marginH_det_ne_zero
  have hv : v = H⁻¹ *ᵥ β + H⁻¹ *ᵥ e := by
    rw [← mulVec_add]
    have : β + e = H *ᵥ v := by simp only [e]; abel
    rw [this, mulVec_mulVec, nonsing_inv_mul _ hHu, one_mulVec]
  have hη0 : 0 ≤ η := (div_nonneg hCown (hM.τ_pos i).le).trans (hη i)
  have hs : 0 ≤ ε + (1 + ε) / δ * (ε * (1 + C₂) + η) := by positivity
  have hvi : v i - (H⁻¹ *ᵥ β) i = (H⁻¹ *ᵥ e) i := by
    rw [hv, Pi.add_apply]; ring
  change |v i - (H⁻¹ *ᵥ β) i| ≤ _
  rw [hvi]
  exact hM.abs_marginH_inv_mulVec_le hC₂ hrow hs he i

/-! ### Lebesgue-integral estimates on a disc -/

theorem rpow_half_le_of_le {X c v : ℝ≥0∞} (h : X ≤ c ^ 2 * v) :
    X ^ (1 / 2 : ℝ) ≤ c * v ^ (1 / 2 : ℝ) := by
  calc X ^ (1 / 2 : ℝ) ≤ (c ^ 2 * v) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)
    _ = c * v ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul]
        norm_num

theorem rpow_half_mul_self (v : ℝ≥0∞) : v ^ (1 / 2 : ℝ) * v ^ (1 / 2 : ℝ) = v := by
  rw [← pow_two, sq_rpow_half]

variable {D : Set Plane}

/-- Cauchy–Schwarz for two functions close in `L²(D)` to constants. -/
theorem lintegral_abs_mul_abs_le {f₁ f₂ : Plane → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    {β₁ β₂ ε₁ ε₂ : ℝ} (hb₁ : 0 ≤ ε₁ * β₁) (hb₂ : 0 ≤ ε₂ * β₂)
    (h₁ : ∫⁻ z in D, ENNReal.ofReal ((f₁ z - β₁) ^ 2) ≤ ENNReal.ofReal ((ε₁ * β₁) ^ 2) * volume D)
    (h₂ : ∫⁻ z in D, ENNReal.ofReal ((f₂ z - β₂) ^ 2) ≤ ENNReal.ofReal ((ε₂ * β₂) ^ 2) * volume D) :
    ∫⁻ z in D, ENNReal.ofReal |f₁ z - β₁| * ENNReal.ofReal |f₂ z - β₂| ≤
      ENNReal.ofReal (ε₁ * β₁ * (ε₂ * β₂)) * volume D := by
  have hsq : ∀ (f : Plane → ℝ) (β : ℝ) (z : Plane),
      ENNReal.ofReal |f z - β| ^ 2 = ENNReal.ofReal ((f z - β) ^ 2) := fun f β z => by
    rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hm : ∀ {f : Plane → ℝ}, Measurable f → ∀ β : ℝ,
      AEMeasurable (fun z => ENNReal.ofReal |f z - β|) (volume.restrict D) := fun hf β =>
    (ENNReal.measurable_ofReal.comp (hf.sub_const β).abs).aemeasurable
  refine (lintegral_mul_le_two (hm hf₁ β₁) (hm hf₂ β₂)).trans ?_
  simp_rw [hsq]
  have e₁ := rpow_half_le_of_le (h₁.trans_eq (by rw [ENNReal.ofReal_pow hb₁]))
  have e₂ := rpow_half_le_of_le (h₂.trans_eq (by rw [ENNReal.ofReal_pow hb₂]))
  calc _ ≤ ENNReal.ofReal (ε₁ * β₁) * volume D ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (ε₂ * β₂) * volume D ^ (1 / 2 : ℝ)) := mul_le_mul' e₁ e₂
    _ = ENNReal.ofReal (ε₁ * β₁) * ENNReal.ofReal (ε₂ * β₂) *
        (volume D ^ (1 / 2 : ℝ) * volume D ^ (1 / 2 : ℝ)) := by ring
    _ = _ := by rw [rpow_half_mul_self, ← ENNReal.ofReal_mul hb₁]

/-- `L¹(D)` from `L²(D)`: `∫_D |f - β| ≤ ε β |D|`. -/
theorem lintegral_abs_le {f : Plane → ℝ} (hf : Measurable f) {β ε : ℝ} (hb : 0 ≤ ε * β)
    (h : ∫⁻ z in D, ENNReal.ofReal ((f z - β) ^ 2) ≤ ENNReal.ofReal ((ε * β) ^ 2) * volume D) :
    ∫⁻ z in D, ENNReal.ofReal |f z - β| ≤ ENNReal.ofReal (ε * β) * volume D := by
  have hm : AEMeasurable (fun z => ENNReal.ofReal |f z - β|) (volume.restrict D) :=
    (ENNReal.measurable_ofReal.comp (hf.sub_const β).abs).aemeasurable
  have hCS := lintegral_mul_le_two hm (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [mul_one, one_pow] at hCS
  have hsq : ∀ z, ENNReal.ofReal |f z - β| ^ 2 = ENNReal.ofReal ((f z - β) ^ 2) := fun z => by
    rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp_rw [hsq] at hCS
  have hone : ∫⁻ _z in D, (1 : ℝ≥0∞) = volume D := by
    rw [setLIntegral_const, one_mul]
  rw [hone] at hCS
  have e := rpow_half_le_of_le (h.trans_eq (by rw [ENNReal.ofReal_pow hb]))
  calc _ ≤ _ := hCS
    _ ≤ ENNReal.ofReal (ε * β) * volume D ^ (1 / 2 : ℝ) * volume D ^ (1 / 2 : ℝ) :=
        mul_le_mul' e le_rfl
    _ = _ := by rw [mul_assoc, rpow_half_mul_self]

/-- `∫_D f ≤ (1 + ε) β |D|`. -/
theorem lintegral_le_of_sq {f : Plane → ℝ} (hf : Measurable f) {β ε : ℝ} (hβ : 0 ≤ β)
    (hε : 0 ≤ ε)
    (h : ∫⁻ z in D, ENNReal.ofReal ((f z - β) ^ 2) ≤ ENNReal.ofReal ((ε * β) ^ 2) * volume D) :
    ∫⁻ z in D, ENNReal.ofReal (f z) ≤ ENNReal.ofReal ((1 + ε) * β) * volume D := by
  have h1 := lintegral_abs_le hf (mul_nonneg hε hβ) h
  calc ∫⁻ z in D, ENNReal.ofReal (f z) ≤ ∫⁻ z in D, (ENNReal.ofReal β + ENNReal.ofReal |f z - β|) :=
        lintegral_mono fun z => (ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (f z - β)])).trans
          (ENNReal.ofReal_add_le)
    _ = ENNReal.ofReal β * volume D + ∫⁻ z in D, ENNReal.ofReal |f z - β| := by
        rw [lintegral_add_left measurable_const, setLIntegral_const]
    _ ≤ ENNReal.ofReal β * volume D + ENNReal.ofReal (ε * β) * volume D := add_le_add le_rfl h1
    _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add hβ (mul_nonneg hε hβ)]
        congr 2; ring

omit [Fintype ι] [DecidableEq ι] in
theorem setLIntegral_close {f : Plane → ℝ} (hf : Measurable f) (β : ℝ) {g : Plane → ℝ≥0∞}
    (hg : Measurable g) :
    (∫⁻ z in D, ENNReal.ofReal (f z) * g z ≤
        ENNReal.ofReal β * (∫⁻ z in D, g z) + ∫⁻ z in D, ENNReal.ofReal |f z - β| * g z) ∧
      (ENNReal.ofReal β * (∫⁻ z in D, g z) ≤
        (∫⁻ z in D, ENNReal.ofReal (f z) * g z) + ∫⁻ z in D, ENNReal.ofReal |f z - β| * g z) := by
  have hm1 : Measurable fun z => ENNReal.ofReal (f z) * g z :=
    (ENNReal.measurable_ofReal.comp hf).mul hg
  have hm2 : Measurable fun z => ENNReal.ofReal |f z - β| * g z :=
    (ENNReal.measurable_ofReal.comp (hf.sub_const β).abs).mul hg
  constructor
  · calc ∫⁻ z in D, ENNReal.ofReal (f z) * g z
        ≤ ∫⁻ z in D, (ENNReal.ofReal β * g z + ENNReal.ofReal |f z - β| * g z) := by
          refine lintegral_mono fun z => ?_
          rw [← add_mul]
          refine mul_le_mul' ((ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le) le_rfl
          linarith [le_abs_self (f z - β)]
      _ = (∫⁻ z in D, ENNReal.ofReal β * g z) + ∫⁻ z in D, ENNReal.ofReal |f z - β| * g z :=
          lintegral_add_left (hg.const_mul _) _
      _ = _ := by rw [lintegral_const_mul _ hg]
  · calc ENNReal.ofReal β * (∫⁻ z in D, g z) = ∫⁻ z in D, ENNReal.ofReal β * g z :=
          (lintegral_const_mul _ hg).symm
      _ ≤ ∫⁻ z in D, (ENNReal.ofReal (f z) * g z + ENNReal.ofReal |f z - β| * g z) := by
          refine lintegral_mono fun z => ?_
          rw [← add_mul]
          refine mul_le_mul' ((ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le) le_rfl
          linarith [neg_abs_le (f z - β)]
      _ = _ := lintegral_add_left hm1 _

/-- Two finite `ℝ≥0∞` quantities within `E` of each other in both directions. -/
theorem abs_toReal_sub_le {X Y E : ℝ≥0∞} (hX : X ≠ ∞) (hY : Y ≠ ∞) (hE : E ≠ ∞)
    (h₁ : X ≤ Y + E) (h₂ : Y ≤ X + E) : |X.toReal - Y.toReal| ≤ E.toReal := by
  have a := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hY, hE⟩) h₁
  have b := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hX, hE⟩) h₂
  rw [ENNReal.toReal_add hY hE] at a
  rw [ENNReal.toReal_add hX hE] at b
  rw [abs_le]; constructor <;> linarith

/-! ### The disc-potential resolvent identity in `ℝ≥0∞` -/

theorem wE_discPotential_mul {m : ℕ} (x₀ : Fin m → Plane) (A lam : Fin m → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (g : Plane → ℝ≥0∞) (z : Plane) :
    wE (discPotential x₀ A lam) z * g z = ∑ i, ENNReal.ofReal (2 * Real.pi * lam i *
      (volume (closedBall (x₀ i) (A i))).toReal⁻¹) * (closedBall (x₀ i) (A i)).indicator g z := by
  have hc : ∀ i, 0 ≤ 2 * Real.pi * lam i * (volume (closedBall (x₀ i) (A i))).toReal⁻¹ :=
    fun i => mul_nonneg (mul_nonneg (by positivity) (hlam i)) (inv_nonneg.2 ENNReal.toReal_nonneg)
  have hreal : discPotential x₀ A lam z = ∑ i, 2 * Real.pi * lam i *
      (volume (closedBall (x₀ i) (A i))).toReal⁻¹ *
        (closedBall (x₀ i) (A i)).indicator (fun _ => (1 : ℝ)) z := by
    simp only [discPotential, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hz : z ∈ closedBall (x₀ i) (A i)
    · simp only [Set.indicator_of_mem hz]; ring
    · simp only [Set.indicator_of_notMem hz]; ring
  rw [wE, hreal, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hc i)
    (Set.indicator_nonneg (fun _ _ => zero_le_one) _), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hz : z ∈ closedBall (x₀ i) (A i)
  · simp only [Set.indicator_of_mem hz, mul_one]
  · simp only [Set.indicator_of_notMem hz, mul_zero, ENNReal.ofReal_zero, zero_mul]

theorem lintegral_wE_discPotential {m : ℕ} (x₀ : Fin m → Plane) (A lam : Fin m → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) {g : Plane → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, wE (discPotential x₀ A lam) z * g z = ∑ i, ENNReal.ofReal (2 * Real.pi * lam i *
      (volume (closedBall (x₀ i) (A i))).toReal⁻¹) * ∫⁻ z in closedBall (x₀ i) (A i), g z := by
  simp_rw [wE_discPotential_mul x₀ A lam hlam g]
  rw [lintegral_finsetSum _ fun i _ => (hg.indicator measurableSet_closedBall).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_const_mul _ (hg.indicator measurableSet_closedBall),
    lintegral_indicator measurableSet_closedBall]

/-- The free kernel `Φ(x,y) = K₀(|x - y|)` in `ℝ≥0∞`. -/
def freeE (x y : Plane) : ℝ≥0∞ := ENNReal.ofReal (besselK0 ‖x - y‖)

theorem measurable_freeE : Measurable (Function.uncurry freeE) :=
  ENNReal.measurable_ofReal.comp (measurable_besselK0.comp (measurable_fst.sub measurable_snd).norm)

theorem freeE_eq (x y : Plane) : freeE x y = ENNReal.ofReal (2 * Real.pi) * gK 1 x y := by
  rw [gK_one, ← ENNReal.ofReal_mul (by positivity), freeE]
  congr 1; field_simp

/-- The disc-potential resolvent identity in `ℝ≥0∞`, with a measurable version `S` of `Γ₊`:
`Φ = Φ₊ + Σ_i λ_i ⨍_{B_i} Φ(·,z) Φ₊(z,·)` a.e., `Φ₊ ≤ Φ` a.e., where `Φ₊ = 2π S`. -/
theorem disc_identity {m : ℕ} (x₀ : Fin m → Plane) (A lam : Fin m → ℝ) (hlam : ∀ i, 0 ≤ lam i) :
    ∃ S : Plane → Plane → ℝ≥0∞, Measurable (Function.uncurry S) ∧
      (∀ᵐ p ∂(volume.prod volume), freeE p.1 p.2 = ENNReal.ofReal (2 * Real.pi) * S p.1 p.2 +
        ∑ i, ENNReal.ofReal (lam i * (volume (closedBall (x₀ i) (A i))).toReal⁻¹) *
          ∫⁻ z in closedBall (x₀ i) (A i),
            freeE p.1 z * (ENNReal.ofReal (2 * Real.pi) * S z p.2)) ∧
      (∀ᵐ p ∂(volume.prod volume), ENNReal.ofReal (2 * Real.pi) * S p.1 p.2 ≤ freeE p.1 p.2) ∧
      (∀ᵐ p ∂(volume.prod volume), S p.1 p.2 < ∞ ∧
        resolventKernel (-discPotential x₀ A lam) 1 p.1 p.2 = (S p.1 p.2).toReal) := by
  obtain ⟨hUm, hU0, hUB, hUL⟩ := discPotential_facts x₀ A lam hlam
  set U := discPotential x₀ A lam
  have hFB : FormBounded (-U) := by
    refine formBounded_of_memLp one_pos hUm.neg ?_
    have : ENNReal.ofReal (1 + 1) = 2 := by norm_num
    rw [this]
    exact hUL.neg
  set M := max (2 * Real.pi * ∑ i, lam i * (volume (closedBall (x₀ i) (A i))).toReal⁻¹) 0 + 1
  have hUM : ∀ z, U z ≤ M := fun z => (hUB z).trans ((le_max_left _ _).trans (by linarith))
  obtain ⟨hM, ha, -, hMa, hv, hv0, hvM⟩ := shift_facts hUm hU0 hUM
  set a := Real.sqrt (1 + M)
  set SM := kerS a (fun _ => M)
  set S := kerS a (fun z => M - U z)
  have hSm : Measurable (Function.uncurry S) := measurable_kerS a hv
  have hid : ∀ x y, SM x y = S x y + comp volume SM (wE U) S x y := by
    intro x y
    refine series_resolvent_identity (measurable_gK a) (measurable_wE hv) (measurable_wE hUm)
      ?_ x y
    ext z
    simp only [wE, Pi.add_apply]
    rw [← ENNReal.ofReal_add (hv0 z) (hU0 z)]
    congr 1; ring
  have hfree := kerS_const_ae_eq (M := M) hM
  have hcomp := comp_ae_congr (w := wE U) (B := S) (B' := S) hfree (ae_of_all _ fun _ => rfl)
  refine ⟨S, hSm, ?_, ?_, ?_⟩
  · filter_upwards [hfree, hcomp] with p h1 h2
    have e := hid p.1 p.2
    rw [show SM p.1 p.2 = gK 1 p.1 p.2 from h1, h2] at e
    rw [freeE_eq, e, mul_add]
    congr 1
    rw [comp]
    have hpt : ∀ z, gK 1 p.1 z * wE U z * S z p.2 = wE U z * (gK 1 p.1 z * S z p.2) :=
      fun z => by ring
    simp_rw [hpt]
    have hgm : Measurable fun z => gK 1 p.1 z * S z p.2 :=
      (measurable_app_right (measurable_gK 1) p.1).mul (measurable_app_left hSm p.2)
    rw [lintegral_wE_discPotential x₀ A lam hlam hgm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hR : ∫⁻ z in closedBall (x₀ i) (A i), freeE p.1 z * (ENNReal.ofReal (2 * Real.pi) *
        S z p.2) = (ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (2 * Real.pi)) *
          ∫⁻ z in closedBall (x₀ i) (A i), gK 1 p.1 z * S z p.2 := by
      rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top)]
      refine lintegral_congr fun z => ?_
      rw [freeE_eq]; ring
    have e2 : ENNReal.ofReal (2 * Real.pi * lam i * (volume (closedBall (x₀ i) (A i))).toReal⁻¹) =
        ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (lam i *
          (volume (closedBall (x₀ i) (A i))).toReal⁻¹) := by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    rw [hR, e2]
    ring
  · filter_upwards [hfree] with p h1
    rw [freeE_eq]
    refine mul_le_mul' le_rfl ?_
    rw [← show SM p.1 p.2 = gK 1 p.1 p.2 from h1]
    exact series_mono (fun z => ENNReal.ofReal_le_ofReal (hvM z)) p.1 p.2
  · filter_upwards [resolventKernel_neg_ae_eq hUm hU0 hUM hFB,
      kerS_lt_top_ae_prod ha hM hMa hv hvM] with p h1 h2
    simp only [Function.uncurry] at h1
    exact ⟨h2, h1⟩

end Repulsive

open Repulsive in
/-- **Matrix comparison** `Φ₊ = Φ - b(x)ᵀH⁻¹b(y) + O(matrixErr) Σ` on the exterior, for the
repulsive potential `U₊ = 2π Σ_i λ_i 𝟙_{B_i}/|B_i|`, `λ_i = (τ_i - B_i)⁻¹`. Inputs: the margins
(`MarginHyp`), the row bound `(rowpath)`, `(diskavg)` in `L²(ν_i)` form (`hdisk`), and the
uniform disc averages of `Φ` on the own disc (`B_i ± Cown`, `hown`) and on the other discs
(`(1 ± ε) K_ji`, `hother`). -/
theorem repulsive_matrix {m : ℕ} (x₀ : Fin m → Plane) (A τ : Fin m → ℝ) (hA : ∀ i, 0 < A i)
    {J₀ : Matrix (Fin m) (Fin m) ℝ} {δ ε₀ : ℝ}
    (hM : MarginHyp τ (fun i => besselK0 (A i))
      (fun i j => if i = j then 0 else besselK0 ‖x₀ i - x₀ j‖) J₀ δ ε₀)
    {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hrow : ∀ y ∈ (⋃ i, closedBall (x₀ i) (A i))ᶜ, ∀ i,
      ∑ j, (if i = j then 0 else besselK0 ‖x₀ i - x₀ j‖) * besselK0 ‖y - x₀ j‖ / τ j ≤
        C₂ * besselK0 ‖y - x₀ i‖)
    {ε η Cown : ℝ} (hε : 0 ≤ ε) (hCown : 0 ≤ Cown) (hη : ∀ i, Cown / τ i ≤ η)
    (hdisk : ∀ i, ∀ y ∈ (⋃ i, closedBall (x₀ i) (A i))ᶜ,
      ∫⁻ z in closedBall (x₀ i) (A i),
          ENNReal.ofReal ((besselK0 ‖z - y‖ - besselK0 ‖y - x₀ i‖) ^ 2) ≤
        ENNReal.ofReal ((ε * besselK0 ‖y - x₀ i‖) ^ 2) * volume (closedBall (x₀ i) (A i)))
    (hown : ∀ i, ∀ w ∈ closedBall (x₀ i) (A i),
      ENNReal.ofReal (besselK0 (A i) - Cown) * volume (closedBall (x₀ i) (A i)) ≤
          ∫⁻ z in closedBall (x₀ i) (A i), ENNReal.ofReal (besselK0 ‖z - w‖) ∧
        ∫⁻ z in closedBall (x₀ i) (A i), ENNReal.ofReal (besselK0 ‖z - w‖) ≤
          ENNReal.ofReal (besselK0 (A i) + Cown) * volume (closedBall (x₀ i) (A i)))
    (hother : ∀ i j, i ≠ j → ∀ w ∈ closedBall (x₀ i) (A i),
      ENNReal.ofReal ((1 - ε) * besselK0 ‖x₀ j - x₀ i‖) * volume (closedBall (x₀ j) (A j)) ≤
          ∫⁻ z in closedBall (x₀ j) (A j), ENNReal.ofReal (besselK0 ‖z - w‖) ∧
        ∫⁻ z in closedBall (x₀ j) (A j), ENNReal.ofReal (besselK0 ‖z - w‖) ≤
          ENNReal.ofReal ((1 + ε) * besselK0 ‖x₀ j - x₀ i‖) * volume (closedBall (x₀ j) (A j))) :
    ∀ᵐ p ∂(volume.prod volume), p.1 ∈ (⋃ i, closedBall (x₀ i) (A i))ᶜ →
      p.2 ∈ (⋃ i, closedBall (x₀ i) (A i))ᶜ →
      |2 * Real.pi * resolventKernel (-discPotential x₀ A fun i => (τ i - besselK0 (A i))⁻¹) 1
            p.1 p.2 - besselK0 ‖p.1 - p.2‖ +
          ∑ j, besselK0 ‖p.1 - x₀ j‖ *
            ((marginH τ fun i j => if i = j then 0 else besselK0 ‖x₀ i - x₀ j‖)⁻¹ *ᵥ
              fun i => besselK0 ‖p.2 - x₀ i‖) j| ≤
        matrixErr m δ C₂ ε η * poleSum 1 x₀ τ p.1 p.2 := by
  set Ω := (⋃ i, closedBall (x₀ i) (A i))ᶜ
  set K : Matrix (Fin m) (Fin m) ℝ := fun i j => if i = j then 0 else besselK0 ‖x₀ i - x₀ j‖
  set lam : Fin m → ℝ := fun i => (τ i - besselK0 (A i))⁻¹
  set D : Fin m → Set Plane := fun i => closedBall (x₀ i) (A i)
  set vol : Fin m → ℝ := fun i => (volume (D i)).toReal
  have hδ := hM.δ_pos
  have hgap : ∀ i, 0 < τ i - besselK0 (A i) := fun i => by
    have := hM.margin₁ i; have := hM.τ_pos i; nlinarith
  have hlam0 : ∀ i, 0 ≤ lam i := fun i => (inv_pos.2 (hgap i)).le
  have hlamle : ∀ i, lam i ≤ 1 / (δ * τ i) := fun i => by
    simp only [lam]
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (mul_pos hδ (hM.τ_pos i)) (hM.margin₁ i)
  have hD0 : ∀ i, volume (D i) ≠ 0 := fun i => (measure_closedBall_pos _ _ (hA i)).ne'
  have hDt : ∀ i, volume (D i) ≠ ∞ := fun i => measure_closedBall_lt_top.ne
  have hv : ∀ i, 0 < vol i := fun i => ENNReal.toReal_pos (hD0 i) (hDt i)
  have hvE : ∀ i, ENNReal.ofReal (vol i) = volume (D i) := fun i => ENNReal.ofReal_toReal (hDt i)
  obtain ⟨S, hSm, hI, hPF, hΓ⟩ := disc_identity x₀ A lam hlam0
  set P : Plane → Plane → ℝ≥0∞ := fun x y => ENNReal.ofReal (2 * Real.pi) * S x y
  have hPm : Measurable (Function.uncurry P) := hSm.const_mul _
  have hy1 := ae_ae_swap_of_ae_prod hPF
  have hy2 := ae_ae_swap_of_ae_prod hI
  filter_upwards [hI, hΓ, Measure.quasiMeasurePreserving_snd.ae hy1,
    Measure.quasiMeasurePreserving_snd.ae hy2] with p hIp hΓp hy1p hy2p hx hy
  set x := p.1
  set y := p.2
  set b : Plane → Fin m → ℝ := fun z i => besselK0 ‖z - x₀ i‖
  have hb0 : ∀ z i, 0 ≤ b z i := fun z i => besselK0_nonneg _
  have hfm : ∀ w : Plane, Measurable fun z : Plane => besselK0 ‖z - w‖ := fun w =>
    measurable_besselK0.comp (measurable_id.sub measurable_const).norm
  have hfm' : ∀ w : Plane, Measurable fun z : Plane => besselK0 ‖w - z‖ := fun w =>
    measurable_besselK0.comp (measurable_const.sub measurable_id).norm
  -- disc quantities at `y`
  set W : Fin m → ℝ≥0∞ := fun i => ∫⁻ z in D i, P z y
  set FD : Fin m → ℝ≥0∞ := fun j => ∫⁻ z in D j, freeE z y
  have hFD : ∀ j, FD j ≤ ENNReal.ofReal ((1 + ε) * b y j) * volume (D j) := fun j =>
    lintegral_le_of_sq (hfm y) (hb0 y j) hε (hdisk j y hy)
  have hFDt : ∀ j, FD j ≠ ∞ := fun j =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hDt j)) (hFD j)
  have hWF : ∀ i, W i ≤ FD i := fun i => lintegral_mono_ae (ae_restrict_of_ae hy1p)
  have hWt : ∀ i, W i ≠ ∞ := fun i => ne_top_of_le_ne_top (hFDt i) (hWF i)
  set g : Fin m → Plane → ℝ≥0∞ := fun j z => ∫⁻ x' in D j, freeE x' z
  have hgm : ∀ j, Measurable (g j) := fun j =>
    (measurable_freeE.comp measurable_swap |>.comp measurable_swap).lintegral_prod_left'
  set T : Fin m → Fin m → ℝ≥0∞ := fun j i => ∫⁻ z in D i, g j z * P z y
  -- the averaged identity
  have hint : ∀ j, FD j = W j + ∑ i, ENNReal.ofReal (lam i * (vol i)⁻¹) * T j i := by
    intro j
    have hmi : ∀ i, Measurable fun x' => ∫⁻ z in D i, freeE x' z * P z y := fun i =>
      (measurable_freeE.mul ((measurable_app_left hPm y).comp measurable_snd)).lintegral_prod_right'
    calc FD j = ∫⁻ x' in D j, (P x' y + ∑ i, ENNReal.ofReal (lam i * (vol i)⁻¹) *
          ∫⁻ z in D i, freeE x' z * P z y) := lintegral_congr_ae (ae_restrict_of_ae hy2p)
      _ = W j + ∑ i, ENNReal.ofReal (lam i * (vol i)⁻¹) *
          ∫⁻ x' in D j, ∫⁻ z in D i, freeE x' z * P z y := by
        rw [lintegral_add_left (measurable_app_left hPm y),
          lintegral_finsetSum _ fun i _ => (hmi i).const_mul _]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        exact lintegral_const_mul _ (hmi i)
      _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        rw [lintegral_lintegral_swap ((measurable_freeE.mul
          ((measurable_app_left hPm y).comp measurable_snd)).aemeasurable)]
        refine lintegral_congr fun z => ?_
        exact lintegral_mul_const _ (measurable_app_left measurable_freeE z)
  -- bounds on `T`
  have hTb : ∀ j i (Lo Hi : ℝ), (∀ z ∈ D i, ENNReal.ofReal Lo * volume (D j) ≤ g j z ∧
      g j z ≤ ENNReal.ofReal Hi * volume (D j)) →
      ENNReal.ofReal Lo * volume (D j) * W i ≤ T j i ∧
        T j i ≤ ENNReal.ofReal Hi * volume (D j) * W i := by
    intro j i Lo Hi hLH
    constructor
    · calc ENNReal.ofReal Lo * volume (D j) * W i
          = ∫⁻ z in D i, ENNReal.ofReal Lo * volume (D j) * P z y :=
            (lintegral_const_mul _ (measurable_app_left hPm y)).symm
        _ ≤ T j i := setLIntegral_mono ((hgm j).mul (measurable_app_left hPm y))
            fun z hz => mul_le_mul' (hLH z hz).1 le_rfl
    · calc T j i ≤ ∫⁻ z in D i, ENNReal.ofReal Hi * volume (D j) * P z y :=
            setLIntegral_mono ((measurable_app_left hPm y).const_mul _)
              fun z hz => mul_le_mul' (hLH z hz).2 le_rfl
        _ = _ := lintegral_const_mul _ (measurable_app_left hPm y)
  -- real quantities
  set aR : Fin m → ℝ := fun j => (FD j).toReal / vol j
  set wR : Fin m → ℝ := fun i => (W i).toReal / vol i
  set tR : Fin m → Fin m → ℝ := fun j i => (T j i).toReal / (vol i * vol j)
  have hTt : ∀ j i, T j i ≠ ∞ := by
    intro j i
    by_cases hij : i = j
    · subst hij
      refine ne_top_of_le_ne_top ?_ (hTb i i _ _ (fun z hz => hown i z hz)).2
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hDt i)) (hWt i)
    · refine ne_top_of_le_ne_top ?_ (hTb j i _ _ (fun z hz => hother i j hij z hz)).2
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hDt j)) (hWt i)
  have hTreal : ∀ j i (Lo Hi : ℝ), (∀ z ∈ D i, ENNReal.ofReal Lo * volume (D j) ≤ g j z ∧
      g j z ≤ ENNReal.ofReal Hi * volume (D j)) → 0 ≤ Hi →
      Lo * wR i ≤ tR j i ∧ tR j i ≤ Hi * wR i := by
    intro j i Lo Hi hLH hHi
    obtain ⟨h1, h2⟩ := hTb j i Lo Hi hLH
    have hW0 : 0 ≤ (W i).toReal := ENNReal.toReal_nonneg
    have e1 := ENNReal.toReal_mono (hTt j i) h1
    have e2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (hDt j)) (hWt i)) h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal'] at e1
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hHi] at e2
    have hvij : 0 < vol i * vol j := mul_pos (hv i) (hv j)
    simp only [tR, wR]
    constructor
    · rw [le_div_iff₀ hvij]
      have : Lo * (W i).toReal * vol j ≤ max Lo 0 * vol j * (W i).toReal := by
        have := mul_nonneg (sub_nonneg.2 (le_max_left Lo 0)) (mul_nonneg (hv j).le hW0)
        nlinarith
      calc Lo * ((W i).toReal / vol i) * (vol i * vol j) = Lo * (W i).toReal * vol j := by
            field_simp [(hv i).ne']
        _ ≤ _ := this.trans e1
    · rw [div_le_iff₀ hvij]
      calc (T j i).toReal ≤ Hi * vol j * (W i).toReal := e2
        _ = Hi * ((W i).toReal / vol i) * (vol i * vol j) := by field_simp [(hv i).ne']
  have hid : ∀ j, aR j = wR j + ∑ i, (τ i - besselK0 (A i))⁻¹ * tR j i := by
    intro j
    have e := congrArg ENNReal.toReal (hint j)
    rw [ENNReal.toReal_add (hWt j) (ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top (hTt j i)), ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top
        ENNReal.ofReal_ne_top (hTt j i)] at e
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (hlam0 _)
      (inv_nonneg.2 (hv _).le))] at e
    simp only [aR, wR, tR, e, add_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [lam]
    field_simp [(hv i).ne', (hv j).ne']
  have ha : ∀ j, |aR j - b y j| ≤ ε * b y j := by
    intro j
    have hc := setLIntegral_close (D := D j) (hfm y) (b y j) (g := fun _ => 1) measurable_const
    simp only [mul_one, setLIntegral_const, one_mul] at hc
    have hE := lintegral_abs_le (D := D j) (hfm y) (mul_nonneg hε (hb0 y j)) (hdisk j y hy)
    have hEt : (∫⁻ z in D j, ENNReal.ofReal |besselK0 ‖z - y‖ - b y j|) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hDt j)) hE
    have h := abs_toReal_sub_le (hFDt j) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hDt j))
      hEt hc.1 hc.2
    have hE' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hDt j)) hE
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hb0 y j)] at h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hε (hb0 y j))] at hE'
    have : |(FD j).toReal - b y j * vol j| ≤ ε * b y j * vol j := h.trans hE'
    simp only [aR]
    rw [show (FD j).toReal / vol j - b y j = ((FD j).toReal - b y j * vol j) / vol j by
      field_simp [(hv j).ne'], abs_div, abs_of_pos (hv j), div_le_iff₀ (hv j)]
    exact this
  have hw0 : ∀ i, 0 ≤ wR i := fun i => div_nonneg ENNReal.toReal_nonneg (hv i).le
  have hw : ∀ i, wR i ≤ (1 + ε) * b y i := by
    intro i
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hDt i))
      ((hWF i).trans (hFD i))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by have := hb0 y i; positivity)] at this
    simp only [wR]
    rw [div_le_iff₀ (hv i)]
    exact this
  have hto : ∀ j, |tR j j - besselK0 (A j) * wR j| ≤ Cown * wR j := by
    intro j
    have hB0 : 0 ≤ besselK0 (A j) := besselK0_nonneg _
    obtain ⟨h1, h2⟩ := hTreal j j _ _ (fun z hz => hown j z hz) (by linarith)
    rw [abs_le]; constructor <;> nlinarith [hw0 j]
  have htx : ∀ j i, j ≠ i → |tR j i - K j i * wR i| ≤ ε * K j i * wR i := by
    intro j i hji
    have hK : K j i = besselK0 ‖x₀ j - x₀ i‖ := by simp [K, hji]
    have hK0 : 0 ≤ besselK0 ‖x₀ j - x₀ i‖ := besselK0_nonneg _
    obtain ⟨h1, h2⟩ := hTreal j i _ _ (fun z hz => hother i j (Ne.symm hji) z hz)
      (by nlinarith)
    rw [hK, abs_le]; constructor <;> nlinarith [hw0 i]
  have hlw := lam_w_approx hM hC₂ (β := b y) (hb0 y) (hrow y hy) hε hCown hη hid ha hw0 hw
    hto htx
  -- the point identity at `(x, y)` and the replacement `Φ(x,z) ↦ b_i(x)`
  set Q : Fin m → ℝ≥0∞ := fun i => ∫⁻ z in D i, freeE x z * P z y
  have hQ : ∀ i, |(Q i).toReal / vol i - b x i * wR i| ≤ ε * (1 + ε) * b x i * b y i := by
    intro i
    have hc := setLIntegral_close (D := D i) (hfm' x) (b x i) (measurable_app_left hPm y)
    set E := ∫⁻ z in D i, ENNReal.ofReal |besselK0 ‖x - z‖ - b x i| * P z y
    have hdx : ∫⁻ z in D i, ENNReal.ofReal ((besselK0 ‖x - z‖ - b x i) ^ 2) ≤
        ENNReal.ofReal ((ε * b x i) ^ 2) * volume (D i) := by
      simp_rw [norm_sub_rev x]; exact hdisk i x hx
    have hnn : 0 ≤ ε * (1 + ε) * b x i * b y i :=
      mul_nonneg (mul_nonneg (mul_nonneg hε (by linarith)) (hb0 x i)) (hb0 y i)
    have hmabs : Measurable fun z => ENNReal.ofReal |besselK0 ‖x - z‖ - b x i| :=
      ENNReal.measurable_ofReal.comp ((hfm' x).sub_const _).abs
    have hE : E ≤ ENNReal.ofReal (ε * (1 + ε) * b x i * b y i) * volume (D i) := by
      have hpt : ∀ᵐ z ∂(volume.restrict (D i)), ENNReal.ofReal |besselK0 ‖x - z‖ - b x i| * P z y ≤
          ENNReal.ofReal |besselK0 ‖x - z‖ - b x i| * ENNReal.ofReal |besselK0 ‖z - y‖ - b y i| +
            ENNReal.ofReal (b y i) * ENNReal.ofReal |besselK0 ‖x - z‖ - b x i| := by
        filter_upwards [ae_restrict_of_ae hy1p] with z hz
        calc ENNReal.ofReal |besselK0 ‖x - z‖ - b x i| * P z y
            ≤ ENNReal.ofReal |besselK0 ‖x - z‖ - b x i| *
                (ENNReal.ofReal |besselK0 ‖z - y‖ - b y i| + ENNReal.ofReal (b y i)) := by
              refine mul_le_mul' le_rfl (hz.trans ?_)
              refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
              linarith [le_abs_self (besselK0 ‖z - y‖ - b y i)]
          _ = _ := by ring
      have hm1 : Measurable fun z => ENNReal.ofReal |besselK0 ‖x - z‖ - b x i| *
          ENNReal.ofReal |besselK0 ‖z - y‖ - b y i| :=
        (ENNReal.measurable_ofReal.comp ((hfm' x).sub_const _).abs).mul
          (ENNReal.measurable_ofReal.comp ((hfm y).sub_const _).abs)
      calc E ≤ ∫⁻ z in D i, (ENNReal.ofReal |besselK0 ‖x - z‖ - b x i| *
            ENNReal.ofReal |besselK0 ‖z - y‖ - b y i| +
            ENNReal.ofReal (b y i) * ENNReal.ofReal |besselK0 ‖x - z‖ - b x i|) :=
            lintegral_mono_ae hpt
        _ = (∫⁻ z in D i, ENNReal.ofReal |besselK0 ‖x - z‖ - b x i| *
              ENNReal.ofReal |besselK0 ‖z - y‖ - b y i|) +
            ENNReal.ofReal (b y i) * ∫⁻ z in D i, ENNReal.ofReal |besselK0 ‖x - z‖ - b x i| := by
            rw [lintegral_add_left hm1, lintegral_const_mul _ hmabs]
        _ ≤ ENNReal.ofReal (ε * b x i * (ε * b y i)) * volume (D i) +
            ENNReal.ofReal (b y i) * (ENNReal.ofReal (ε * b x i) * volume (D i)) :=
            add_le_add (lintegral_abs_mul_abs_le (hfm' x) (hfm y) (mul_nonneg hε (hb0 x i))
              (mul_nonneg hε (hb0 y i)) hdx (hdisk i y hy))
              (mul_le_mul' le_rfl (lintegral_abs_le (hfm' x) (mul_nonneg hε (hb0 x i)) hdx))
        _ = (ENNReal.ofReal (ε * b x i * (ε * b y i)) +
              ENNReal.ofReal (b y i) * ENNReal.ofReal (ε * b x i)) * volume (D i) := by ring
        _ = ENNReal.ofReal (ε * b x i * (ε * b y i) + b y i * (ε * b x i)) * volume (D i) := by
            rw [← ENNReal.ofReal_mul (hb0 y i), ← ENNReal.ofReal_add
              (mul_nonneg (mul_nonneg hε (hb0 x i)) (mul_nonneg hε (hb0 y i)))
              (mul_nonneg (hb0 y i) (mul_nonneg hε (hb0 x i)))]
        _ = _ := by congr 2; ring
    have hEt : E ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hDt i)) hE
    have hQt : Q i ≠ ∞ := by
      refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (hWt i), hEt⟩) hc.1
    have h := abs_toReal_sub_le hQt (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hWt i)) hEt
      hc.1 hc.2
    have hE' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hDt i)) hE
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hb0 x i)] at h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn] at hE'
    show |(Q i).toReal / vol i - b x i * ((W i).toReal / vol i)| ≤ _
    rw [show (Q i).toReal / vol i - b x i * ((W i).toReal / vol i) =
        ((Q i).toReal - b x i * (W i).toReal) / vol i by field_simp [(hv i).ne'], abs_div,
      abs_of_pos (hv i), div_le_iff₀ (hv i)]
    exact h.trans hE'
  -- the point identity in real form
  have hFxy : freeE x y ≠ ∞ := ENNReal.ofReal_ne_top
  have hQt : ∀ i, ENNReal.ofReal (lam i * (vol i)⁻¹) * Q i ≠ ∞ := by
    intro i
    have : ENNReal.ofReal (lam i * (vol i)⁻¹) * Q i ≤ freeE x y := by
      rw [hIp]
      exact le_add_left (Finset.single_le_sum (f := fun i => ENNReal.ofReal (lam i * (vol i)⁻¹) *
        Q i) (fun _ _ => bot_le) (Finset.mem_univ i))
    exact ne_top_of_le_ne_top hFxy this
  have hPt : P x y ≠ ∞ := ne_top_of_le_ne_top hFxy (hIp ▸ le_self_add)
  have hpoint : besselK0 ‖x - y‖ = (P x y).toReal + ∑ i, lam i * ((Q i).toReal / vol i) := by
    have e := congrArg ENNReal.toReal hIp
    rw [ENNReal.toReal_add hPt (ENNReal.sum_ne_top.2 fun i _ => hQt i),
      ENNReal.toReal_sum fun i _ => hQt i] at e
    simp only [freeE, ENNReal.toReal_ofReal (besselK0_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg (hlam0 _) (inv_nonneg.2 (hv _).le))] at e
    rw [e]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hPΓ : (P x y).toReal = 2 * Real.pi * resolventKernel (-discPotential x₀ A lam) 1 x y := by
    rw [hΓp.2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  -- conclusion
  set Hb : Fin m → ℝ := (marginH τ K)⁻¹ *ᵥ b y
  have hgoal : 2 * Real.pi * resolventKernel (-discPotential x₀ A lam) 1 x y -
      besselK0 ‖x - y‖ + ∑ j, b x j * Hb j =
      -(∑ i, lam i * ((Q i).toReal / vol i - b x i * wR i)) -
        ∑ i, b x i * (lam i * wR i - Hb i) := by
    rw [hpoint, ← hPΓ]
    simp only [mul_sub, Finset.sum_sub_distrib]
    have : ∑ i, lam i * (b x i * wR i) = ∑ i, b x i * (lam i * wR i) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    ring
  change |2 * Real.pi * resolventKernel (-discPotential x₀ A lam) 1 x y - besselK0 ‖x - y‖ +
    ∑ j, b x j * Hb j| ≤ _
  rw [hgoal]
  have hs := fun i => hlw i
  calc |-(∑ i, lam i * ((Q i).toReal / vol i - b x i * wR i)) -
        ∑ i, b x i * (lam i * wR i - Hb i)|
      ≤ ∑ i, lam i * (ε * (1 + ε) * b x i * b y i) +
          ∑ i, b x i * (marginConst m δ C₂ * (ε + (1 + ε) / δ * (ε * (1 + C₂) + η)) *
            b y i / τ i) := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_neg]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul, abs_of_nonneg (hlam0 i)]
          exact mul_le_mul_of_nonneg_left (hQ i) (hlam0 i)
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul, abs_of_nonneg (hb0 x i)]
          have := hlw i
          simp only [Fintype.card_fin] at this
          exact mul_le_mul_of_nonneg_left this (hb0 x i)
    _ ≤ ∑ i, ε * (1 + ε) / δ * (b x i * b y i / τ i) +
          ∑ i, marginConst m δ C₂ * (ε + (1 + ε) / δ * (ε * (1 + C₂) + η)) *
            (b x i * b y i / τ i) := by
        refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (le_of_eq (Finset.sum_congr rfl
          fun i _ => by ring))
        have hxy : 0 ≤ ε * (1 + ε) * b x i * b y i := by
          have := hb0 x i; have := hb0 y i; positivity
        calc lam i * (ε * (1 + ε) * b x i * b y i)
            ≤ 1 / (δ * τ i) * (ε * (1 + ε) * b x i * b y i) :=
              mul_le_mul_of_nonneg_right (hlamle i) hxy
          _ = _ := by field_simp [(hM.τ_pos i).ne']
    _ = matrixErr m δ C₂ ε η * poleSum 1 x₀ τ x y := by
        simp only [matrixErr, poleSum, one_mul, ← Finset.sum_add_distrib, Finset.mul_sum, b]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

end LTFixedRank
