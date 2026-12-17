import LTFixedRank.Tree.Decay
import LTFixedRank.Tree.Decay.CellDecay
import LTFixedRank.Bessel.Bounds

/-!
# Decay of the actual shallow fields (interface)

Paper, Section 6.6. The shallow fields `φ` (fields of index `≥ m`) satisfy `ψ = A(a_φ) ψ` for
`ψ_i = √Y_i φ` (`Shallow/FieldRep.lean`). The tree core (`TreeCore`, Section 6.5) gives the
matching `π`, the speeds `v` constant on terminal groups and comparable with their momenta, the
diverging speed ratios of distinct groups, and the separation `X ≥ c/γ` (`TreeCore.sep`).
`shallow_field_decay` bounds the shallow density away from the cores; it enters `(fieldtail)`
through `fieldtail_of_decay`.
-/

open MeasureTheory Filter Topology Metric Real
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

/-- On a core `closedBall x_l (2s)`, seen from a point at distance `> 4s` from its centre,
`G_a(x - z) ≤ (2π)⁻¹ K₀(a |x - x_l| / 2)`. -/
lemma freeKernel_le_core {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) {x c z : Plane}
    (hx : 4 * s < ‖x - c‖) (hz : z ∈ closedBall c (2 * s)) :
    freeKernel a (x - z) ≤ (2 * Real.pi)⁻¹ * besselK0 (a * ‖x - c‖ / 2) := by
  unfold freeKernel
  rw [mem_closedBall, dist_eq_norm] at hz
  have h1 : ‖x - c‖ ≤ ‖x - z‖ + ‖z - c‖ := by
    have := norm_add_le (x - z) (z - c)
    rwa [sub_add_sub_cancel] at this
  have h2 : ‖x - c‖ / 2 ≤ ‖x - z‖ := by linarith
  have hpos : 0 < a * ‖x - c‖ / 2 := by
    have : 0 < ‖x - c‖ := lt_of_le_of_lt (by positivity) hx
    positivity
  have h3 : a * ‖x - c‖ / 2 ≤ a * ‖x - z‖ := by
    have := mul_le_mul_of_nonneg_left h2 ha.le
    linarith
  exact mul_le_mul_of_nonneg_left (besselK0_antitoneOn hpos (lt_of_lt_of_le hpos h3) h3)
    (by positivity)

/-- Cauchy–Schwarz for a cell: `∫ √Y |ψ| ≤ (∫ Y)^{1/2} (∫ Y φ²)^{1/2}` when `ψ = √Y φ`. -/
lemma cell_lintegral_sqrt_mul_le {Y f : Plane → ℝ} {ψ : Plane → ℝ} (hYm : Measurable Y)
    (hY0 : ∀ z, 0 ≤ Y z) (hψm : AEStronglyMeasurable ψ)
    (hψ : ψ =ᵐ[volume] fun z => Real.sqrt (Y z) * f z) {Mm B : ℝ} (hMm0 : 0 ≤ Mm) (hB0 : 0 ≤ B)
    (hMm : ∫⁻ z, ENNReal.ofReal (Y z) ≤ ENNReal.ofReal Mm)
    (hB : ∫⁻ z, ENNReal.ofReal (Y z * f z ^ 2) ≤ ENNReal.ofReal B) :
    ∫⁻ z, ENNReal.ofReal (Real.sqrt (Y z) * |ψ z|) ≤
      ENNReal.ofReal (Real.sqrt Mm * Real.sqrt B) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have e0 : ∀ z, ENNReal.ofReal (Real.sqrt (Y z) * |ψ z|) =
      (fun z => ENNReal.ofReal (Real.sqrt (Y z))) z * (fun z => ENNReal.ofReal |ψ z|) z :=
    fun z => ENNReal.ofReal_mul (Real.sqrt_nonneg _)
  simp_rw [e0]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
    (hYm.sqrt.ennreal_ofReal.aemeasurable)
    (hψm.aemeasurable.abs.ennreal_ofReal)).trans ?_
  have e1 : ∀ z, ENNReal.ofReal (Real.sqrt (Y z)) ^ (2 : ℝ) = ENNReal.ofReal (Y z) := fun z => by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
      Real.sq_sqrt (hY0 z)]
  have e2 : ∫⁻ z, ENNReal.ofReal |ψ z| ^ (2 : ℝ) = ∫⁻ z, ENNReal.ofReal (Y z * f z ^ 2) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hψ] with z hz
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs, hz,
      mul_pow, Real.sq_sqrt (hY0 z)]
  simp_rw [e1]
  rw [e2, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg hMm0 (by norm_num),
    ← ENNReal.ofReal_rpow_of_nonneg hB0 (by norm_num)]
  exact mul_le_mul' (ENNReal.rpow_le_rpow hMm (by norm_num))
    (ENNReal.rpow_le_rpow hB (by norm_num))

/-- The pointwise field bound from the representation: at distance `> 4s` from all cores,
`|φ(x)| ≤ 2 Σ_l (2π)⁻¹ K₀(a |x - x_l| / 2) (∫ Y_l)^{1/2} (∫ Y_l φ²)^{1/2}`. -/
lemma abs_field_le_of_rep (C : ShallowCells F) {n : ℕ} {φ : Fin (T.el n).M}
    {ψ : SiteSpace F.q}
    (hψ : ∀ i, (ψ i : Plane → ℝ) =ᵐ[volume] fun x => Real.sqrt (C.Y n i x) * F.field n φ x)
    {Mm : ℝ} (hMm0 : 0 ≤ Mm) (hMm : ∀ i, ∫⁻ x, ENNReal.ofReal (C.Y n i x) ≤ ENNReal.ofReal Mm)
    {B : Fin F.q → ℝ} (hB0 : ∀ i, 0 ≤ B i)
    (hB : ∀ i, ∫⁻ x, ENNReal.ofReal (C.Y n i x * F.field n φ x ^ 2) ≤ ENNReal.ofReal (B i))
    {x : Plane} (hx : ∀ i, 4 * C.rad n < ‖x - C.x n i‖)
    (hrep : ENNReal.ofReal |F.field n φ x| ≤ 2 * ∑ i, ∫⁻ z, ENNReal.ofReal
      (freeKernel (F.fieldMom n φ) (x - z) * Real.sqrt (C.Y n i z) * |(ψ i : Plane → ℝ) z|)) :
    |F.field n φ x| ≤ 2 * ∑ i, (2 * Real.pi)⁻¹ * besselK0 (F.fieldMom n φ * ‖x - C.x n i‖ / 2) *
      (Real.sqrt Mm * Real.sqrt (B i)) := by
  have ha := F.fieldMom_pos n φ
  have hrad : 0 ≤ C.rad n := by obtain ⟨ε, -, h⟩ := C.rad_eq; rw [h n]; positivity
  have hY0 : ∀ i z, 0 ≤ C.Y n i z := fun i z => by
    rw [C.Y_eq]; exact Set.indicator_nonneg (fun w _ => F.U_nonneg n w) z
  set g : Fin F.q → ℝ := fun i =>
    (2 * Real.pi)⁻¹ * besselK0 (F.fieldMom n φ * ‖x - C.x n i‖ / 2) with hg
  have hg0 : ∀ i, 0 ≤ g i := fun i => mul_nonneg (by positivity) (besselK0_nonneg _)
  have hterm : ∀ i, ∫⁻ z, ENNReal.ofReal
      (freeKernel (F.fieldMom n φ) (x - z) * Real.sqrt (C.Y n i z) * |(ψ i : Plane → ℝ) z|) ≤
      ENNReal.ofReal (g i * (Real.sqrt Mm * Real.sqrt (B i))) := by
    intro i
    calc ∫⁻ z, ENNReal.ofReal
          (freeKernel (F.fieldMom n φ) (x - z) * Real.sqrt (C.Y n i z) * |(ψ i : Plane → ℝ) z|)
        ≤ ∫⁻ z, ENNReal.ofReal (g i) *
            ENNReal.ofReal (Real.sqrt (C.Y n i z) * |(ψ i : Plane → ℝ) z|) := by
          refine lintegral_mono fun z => ?_
          rw [← ENNReal.ofReal_mul (hg0 i)]
          refine ENNReal.ofReal_le_ofReal ?_
          by_cases hYz : C.Y n i z = 0
          · rw [hYz, Real.sqrt_zero]; simp
          · have hz : z ∈ closedBall (C.x n i) (2 * C.rad n) := by
              have := hYz
              rw [C.Y_eq] at this
              exact (Set.mem_of_indicator_ne_zero this).1
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right (freeKernel_le_core ha hrad (hx i) hz)
              (by positivity)
      _ = ENNReal.ofReal (g i) *
            ∫⁻ z, ENNReal.ofReal (Real.sqrt (C.Y n i z) * |(ψ i : Plane → ℝ) z|) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (g i) * ENNReal.ofReal (Real.sqrt Mm * Real.sqrt (B i)) :=
          mul_le_mul' le_rfl (cell_lintegral_sqrt_mul_le (C.Y_meas n i) (hY0 i)
            (Lp.aestronglyMeasurable _) (hψ i) hMm0 (hB0 i) (hMm i) (hB i))
      _ = _ := (ENNReal.ofReal_mul (hg0 i)).symm
  have hsum : ENNReal.ofReal |F.field n φ x| ≤
      ENNReal.ofReal (2 * ∑ i, g i * (Real.sqrt Mm * Real.sqrt (B i))) := by
    refine hrep.trans ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg (fun i _ => by
      have := hg0 i; positivity), ENNReal.ofReal_ofNat]
    exact mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => hterm i)
  have hR : 0 ≤ 2 * ∑ i, g i * (Real.sqrt Mm * Real.sqrt (B i)) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hg0 i) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  exact (ENNReal.ofReal_le_ofReal_iff hR).1 hsum

lemma lintegral_sq_L2 (ψ : L2) :
    ∫⁻ x, ENNReal.ofReal ((ψ : Plane → ℝ) x ^ 2) = ENNReal.ofReal (‖ψ‖ ^ 2) := by
  have hint := L2.integrable_inner (𝕜 := ℝ) ψ ψ
  have e : ∀ x, ⟪(ψ : Plane → ℝ) x, (ψ : Plane → ℝ) x⟫_ℝ = (ψ : Plane → ℝ) x ^ 2 := fun x => by
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  simp_rw [e] at hint
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [e]
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => sq_nonneg _)]

/-- `γ ℓ(t) ≤ 2 + ε` for `t ≥ 2 h e^{-ε/γ}` once `γ ≤ 1` and `γ log(1/h) ≤ 1`. -/
lemma gamma_mul_ell_le {γ h ε t : ℝ} (hγ : 0 < γ) (hh : 0 < h) (hh1 : h ≤ 1) (hε : 0 ≤ ε)
    (hγ1 : γ ≤ 1) (hlog : γ * Real.log (1 / h) ≤ 1)
    (ht : 2 * h * Real.exp (-(ε / γ)) ≤ t) : γ * ell t ≤ 2 + ε := by
  have hr := Real.exp_pos (-(ε / γ))
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hlh : 0 ≤ Real.log (1 / h) := Real.log_nonneg (by rw [le_div_iff₀ hh]; linarith)
  have h1 : Real.log (1 / t) ≤ Real.log (1 / h) + ε / γ := by
    have h3 : Real.log (1 / t) ≤ Real.log (1 / (2 * h * Real.exp (-(ε / γ)))) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le (by positivity) ht)
    have h4 : Real.log (1 / (2 * h * Real.exp (-(ε / γ)))) =
        Real.log (1 / h) + ε / γ - Real.log 2 := by
      rw [one_div, Real.log_inv, Real.log_mul (by positivity) hr.ne', Real.log_mul (by norm_num)
        hh.ne', Real.log_exp, one_div, Real.log_inv]
      ring
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    linarith
  have h2 : max 0 (Real.log (1 / t)) ≤ Real.log (1 / h) + ε / γ :=
    max_le (by positivity) h1
  unfold ell
  have h5 : γ * (ε / γ) = ε := by field_simp
  nlinarith

/-- One term of the field bound: Bessel tail, cell mass and amplitude. -/
lemma term_le {a r ρ h γ ε Cm E w : ℝ} (ha : 0 < a) (hh : 0 < h) (hh1 : h ≤ 1) (hah : h ≤ a)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hlog : γ * Real.log (1 / h) ≤ 1) (hε : 0 ≤ ε)
    (hρ : ρ = Real.exp (-(ε / γ))) (hr : 4 * ρ < r) (hCm : 0 ≤ Cm) (hE : 0 ≤ E)
    (hw : Real.exp (-(a * r / 2)) * Real.sqrt E ≤ w) :
    (2 * Real.pi)⁻¹ * besselK0 (a * r / 2) *
        (Real.sqrt (8 * Real.pi * γ) * Real.sqrt (Cm ^ 2 * γ * E)) ≤
      (2 * Real.pi)⁻¹ * 12 * Real.sqrt (8 * Real.pi) * Cm * (2 + ε) * w := by
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  set t := a * r / 2 with ht
  have hr0 : 0 < r := by linarith
  have ht0 : 0 < t := by positivity
  have hell0 : 0 ≤ ell t := by unfold ell; positivity
  have hK : besselK0 t ≤ 12 * (Real.exp (-t) * ell t) := by
    refine (besselK0_le_exp_ell ht0).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hsq : 1 ≤ Real.sqrt (1 + t) := by rw [Real.one_le_sqrt]; linarith
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ Real.exp (-t) * ell t := mul_nonneg (Real.exp_pos _).le hell0
    nlinarith
  have hell : γ * ell t ≤ 2 + ε := by
    refine gamma_mul_ell_le hγ hh hh1 hε hγ1 hlog ?_
    rw [← hρ]
    have h1 : 2 * h * ρ ≤ 2 * a * ρ := by nlinarith
    have h2 : 2 * a * ρ ≤ t := by rw [ht]; nlinarith
    linarith
  have hsqrt : Real.sqrt (8 * Real.pi * γ) * Real.sqrt (Cm ^ 2 * γ * E) =
      Real.sqrt (8 * Real.pi) * Cm * γ * Real.sqrt E := by
    rw [← Real.sqrt_mul (by positivity)]
    have e : 8 * Real.pi * γ * (Cm ^ 2 * γ * E) = (Real.sqrt (8 * Real.pi) * Cm * γ) ^ 2 * E := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  have hw0 : 0 ≤ Real.exp (-t) * Real.sqrt E := by positivity
  calc (2 * Real.pi)⁻¹ * besselK0 t * (Real.sqrt (8 * Real.pi) * Cm * γ * Real.sqrt E)
      ≤ (2 * Real.pi)⁻¹ * (12 * (Real.exp (-t) * ell t)) *
          (Real.sqrt (8 * Real.pi) * Cm * γ * Real.sqrt E) := by gcongr
    _ = (2 * Real.pi)⁻¹ * 12 * Real.sqrt (8 * Real.pi) * Cm * (γ * ell t) *
          (Real.exp (-t) * Real.sqrt E) := by ring
    _ ≤ (2 * Real.pi)⁻¹ * 12 * Real.sqrt (8 * Real.pi) * Cm * (2 + ε) *
          (Real.exp (-t) * Real.sqrt E) := by gcongr
    _ ≤ _ := by gcongr

/-- Exponent at a site of the field's own group. -/
lemma exp_le_of_group {a r v z η' : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hv : v ≤ a)
    (hz : z ≤ v * r) (hη' : 0 < η') (hη'2 : η' ≤ 1 / 2) :
    Real.exp (-(a * r / 2)) * Real.sqrt 1 ≤ Real.exp (-(η' * z)) := by
  rw [Real.sqrt_one, mul_one]
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  have h2 : v * r ≤ a * r := mul_le_mul_of_nonneg_right hv hr
  have h3 : η' * (a * r) ≤ a * r / 2 := by nlinarith [mul_nonneg ha.le hr]
  rcases le_total 0 z with hz0 | hz0
  · have := mul_le_mul_of_nonneg_left (hz.trans h2) hη'.le
    linarith
  · have : η' * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hη'.le hz0
    nlinarith [mul_nonneg ha.le hr]

/-- Exponent at a site outside the group, through a site `g` of the group. -/
lemma exp_le_of_out {a r d R v z η η' : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hR : R ≤ r + d) (hv : v ≤ a) (hR0 : 0 ≤ R) (hz : z ≤ v * R) (hη' : 0 < η')
    (hη'2 : η' ≤ 1 / 2) (hη'η : η' ≤ η) :
    Real.exp (-(a * r / 2)) * Real.sqrt (Real.exp (-(2 * η * a * d))) ≤
      Real.exp (-(η' * z)) := by
  rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 : v * R ≤ a * R := mul_le_mul_of_nonneg_right hv hR0
  have h5 : a * R ≤ a * (r + d) := mul_le_mul_of_nonneg_left hR ha.le
  have h7 : η' * (a * r) ≤ a * r / 2 := by nlinarith [mul_nonneg ha.le hr]
  have h8 : η' * (a * d) ≤ η * a * d := by nlinarith [mul_nonneg ha.le hd]
  rcases le_total 0 z with hz0 | hz0
  · have h6 := mul_le_mul_of_nonneg_left ((hz.trans h2).trans h5) hη'.le
    nlinarith
  · have : η' * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hη'.le hz0
    have h9 : 0 ≤ η * a * d := by nlinarith [mul_nonneg ha.le hd]
    nlinarith [mul_nonneg ha.le hr]


/-- The bound for one shallow field at one exterior point, from the representation and the
cell amplitude bounds `∫ Y_l φ² ≤ Cm² γ E_l`. -/
lemma field_sq_le (C : ShallowCells F) {n : ℕ} {φ : Fin (T.el n).M} (v : Fin F.q → ℝ)
    (G : Finset (Fin F.q)) (gsel : Fin F.q → Fin F.q)
    (hvG : ∀ g ∈ G, v g ≤ F.fieldMom n φ) (hgsel : ∀ l ∉ G, gsel l ∈ G)
    {ψ : SiteSpace F.q}
    (hψeq : ∀ i, (ψ i : Plane → ℝ) =ᵐ[volume] fun x => Real.sqrt (C.Y n i x) * F.field n φ x)
    {Cm η ε : ℝ} (hCm0 : 0 ≤ Cm) (hη : 0 < η) (hε : 0 ≤ ε)
    (hrad : C.rad n = Real.exp (-(ε / T.γ n))) (hγ1 : T.γ n ≤ 1)
    (hlog : T.γ n * Real.log (1 / F.h n) ≤ 1)
    (hmass : ∀ i, ∫⁻ x, ENNReal.ofReal (C.Y n i x) ≤ ENNReal.ofReal (8 * Real.pi * T.γ n))
    (hB : ∀ l, ∫⁻ x, ENNReal.ofReal (C.Y n l x * F.field n φ x ^ 2) ≤ ENNReal.ofReal
      (Cm ^ 2 * T.γ n * (if l ∈ G then 1 else
        Real.exp (-(2 * η * F.fieldMom n φ * ‖C.x n l - C.x n (gsel l)‖)))))
    {x : Plane} (hfar : ∀ i, 4 * C.rad n < ‖x - C.x n i‖)
    (hrep : ENNReal.ofReal |F.field n φ x| ≤ 2 * ∑ i, ∫⁻ z, ENNReal.ofReal
      (freeKernel (F.fieldMom n φ) (x - z) * Real.sqrt (C.Y n i z) * |(ψ i : Plane → ℝ) z|)) :
    F.field n φ x ^ 2 ≤ (2 * F.q * ((2 * Real.pi)⁻¹ * 12 * Real.sqrt (8 * Real.pi) * Cm *
      (2 + ε))) ^ 2 * Real.exp (-(2 * min η (1 / 2) * ⨅ i, v i * ‖x - C.x n i‖)) := by
  set a := F.fieldMom n φ with ha
  have ha0 : 0 < a := F.fieldMom_pos n φ
  have hah : F.h n ≤ a := F.h_le_fieldMom n φ
  have hγ := T.γ_pos n
  have hh := F.h_pos n
  have hh1 := F.h_le_one n
  set η' := min η (1 / 2) with hη'
  have hη'0 : 0 < η' := lt_min hη (by norm_num)
  set z := ⨅ i, v i * ‖x - C.x n i‖ with hz
  have hzle : ∀ i, z ≤ v i * ‖x - C.x n i‖ := fun i =>
    ciInf_le (Finite.bddBelow_range fun i => v i * ‖x - C.x n i‖) i
  set c₀ := (2 * Real.pi)⁻¹ * 12 * Real.sqrt (8 * Real.pi) * Cm * (2 + ε) with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  set E : Fin F.q → ℝ := fun l => if l ∈ G then 1 else
    Real.exp (-(2 * η * a * ‖C.x n l - C.x n (gsel l)‖)) with hE
  have hE0 : ∀ l, 0 ≤ E l := fun l => by
    simp only [hE]; split_ifs <;> positivity
  have hbd := abs_field_le_of_rep C hψeq (by positivity) hmass
    (fun l => by have := hE0 l; positivity) hB hfar hrep
  have hterm : ∀ l, (2 * Real.pi)⁻¹ * besselK0 (a * ‖x - C.x n l‖ / 2) *
      (Real.sqrt (8 * Real.pi * T.γ n) * Real.sqrt (Cm ^ 2 * T.γ n * E l)) ≤
      c₀ * Real.exp (-(η' * z)) := by
    intro l
    refine term_le ha0 hh hh1 hah hγ hγ1 hlog hε hrad (hfar l) hCm0 (hE0 l) ?_
    by_cases hl : l ∈ G
    · have : E l = 1 := by simp only [hE, hl, ↓reduceIte]
      rw [this]
      exact exp_le_of_group ha0 (norm_nonneg _) (hvG l hl) (hzle l) hη'0 (min_le_right _ _)
    · have : E l = Real.exp (-(2 * η * a * ‖C.x n l - C.x n (gsel l)‖)) := by
        simp only [hE, hl, ↓reduceIte]
      rw [this]
      have htri : ‖x - C.x n (gsel l)‖ ≤ ‖x - C.x n l‖ + ‖C.x n l - C.x n (gsel l)‖ := by
        have := norm_add_le (x - C.x n l) (C.x n l - C.x n (gsel l))
        rwa [sub_add_sub_cancel] at this
      exact exp_le_of_out ha0 (norm_nonneg _) (norm_nonneg _) htri (hvG _ (hgsel l hl))
        (norm_nonneg _) (hzle _) hη'0 (min_le_right _ _) (min_le_left _ _)
  have hfx : |F.field n φ x| ≤ 2 * F.q * c₀ * Real.exp (-(η' * z)) := by
    refine hbd.trans ?_
    calc 2 * ∑ l, (2 * Real.pi)⁻¹ * besselK0 (a * ‖x - C.x n l‖ / 2) *
          (Real.sqrt (8 * Real.pi * T.γ n) * Real.sqrt (Cm ^ 2 * T.γ n * E l))
        ≤ 2 * ∑ _l : Fin F.q, c₀ * Real.exp (-(η' * z)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hterm l) (by norm_num)
      _ = 2 * F.q * c₀ * Real.exp (-(η' * z)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h2 : Real.exp (-(2 * η' * z)) = Real.exp (-(η' * z)) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [h2, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hfx 2

/-- `∫ Y_l φ² ≤ (c √γ e^{-t})²` from the norm bound `‖ψ_l‖ ≤ c √γ e^{-t}` on `ψ_l = √Y_l φ`. -/
lemma lintegral_cell_le (C : ShallowCells F) {n : ℕ} {φ : Fin (T.el n).M} {ψ : L2} {l : Fin F.q}
    (hψ : (ψ : Plane → ℝ) =ᵐ[volume] fun x => Real.sqrt (C.Y n l x) * F.field n φ x)
    {c Cm t : ℝ} (hc : |c| ≤ Cm) (hle : ‖ψ‖ ≤ c * Real.sqrt (T.γ n) * Real.exp (-t)) :
    ∫⁻ x, ENNReal.ofReal (C.Y n l x * F.field n φ x ^ 2) ≤
      ENNReal.ofReal (Cm ^ 2 * T.γ n * Real.exp (-(2 * t))) := by
  have hγ := T.γ_pos n
  have e : ∫⁻ x, ENNReal.ofReal (C.Y n l x * F.field n φ x ^ 2) =
      ∫⁻ x, ENNReal.ofReal ((ψ : Plane → ℝ) x ^ 2) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hψ] with x hx
    have hYx : 0 ≤ C.Y n l x := by
      rw [C.Y_eq]
      exact Set.indicator_nonneg (fun w _ => F.U_nonneg n w) x
    rw [hx, mul_pow, Real.sq_sqrt hYx]
  rw [e, lintegral_sq_L2]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : ‖ψ‖ ^ 2 ≤ (c * Real.sqrt (T.γ n) * Real.exp (-t)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  have h3 : (c * Real.sqrt (T.γ n) * Real.exp (-t)) ^ 2 = c ^ 2 * T.γ n * Real.exp (-(2 * t)) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hγ.le, ← Real.exp_nat_mul]; ring_nf
  have h4 : c ^ 2 ≤ Cm ^ 2 := by
    rw [← sq_abs c]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
  have h5 : 0 ≤ T.γ n * Real.exp (-(2 * t)) := by positivity
  nlinarith

/-- Section 6.6, with the number of fields bounded by `N₀`: from the representation
`field_rep`, the cell decay `cell_decay` and the Bessel tail on each core. -/
theorem shallow_field_decay_of_count (hj : 2 ≤ j) (C : ShallowCells F) (hq : 2 ≤ F.q)
    (M : TreeCore C) (hN : ∃ N₀ : ℕ, ∀ᶠ n in (𝔘 : Filter ℕ), (T.el n).M ≤ N₀) :
    ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∀ᵐ x ∂volume, x ∈ F.Ω n →
      (∀ i, 4 * C.rad n < ‖x - C.x n i‖) →
        F.shallowDensity n x ≤ K * exp (-(η * ⨅ i, M.v n i * ‖x - C.x n i‖)) := by
  obtain ⟨Kr, hrep⟩ := field_rep C
  obtain ⟨Cd, η, hη, hcell⟩ := cell_decay hj C hq M Kr
  obtain ⟨N₀, hN₀⟩ := hN
  obtain ⟨ε, hε, hrad⟩ := C.rad_eq
  set Cm := max |Cd| |Kr| with hCm
  have hCm0 : 0 ≤ Cm := le_max_of_le_left (abs_nonneg _)
  set B₁ := 2 * (F.q : ℝ) * ((2 * Real.pi)⁻¹ * 12 * Real.sqrt (8 * Real.pi) * Cm * (2 + ε))
    with hB₁
  have hη'0 : 0 < min η (1 / 2) := lt_min hη (by norm_num)
  refine ⟨N₀ * B₁ ^ 2 + 1, 2 * min η (1 / 2), by positivity, by positivity, ?_⟩
  have hmass : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
      ∫⁻ x, ENNReal.ofReal (C.Y n i x) ≤ ENNReal.ofReal (8 * Real.pi * T.γ n) := by
    rw [Filter.eventually_all]
    intro i
    filter_upwards [(isO1_iff.1 (C.mass i)) 1 one_pos] with n hn
    have hγ := T.γ_pos n
    have hY0 : 0 ≤ᵐ[volume] C.Y n i := Eventually.of_forall fun z => by
      rw [C.Y_eq]; exact Set.indicator_nonneg (fun w _ => F.U_nonneg n w) z
    rw [← ofReal_integral_eq_lintegral_ofReal (C.Y_int n i) hY0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := (abs_lt.1 hn).2
    simp only [mass, Measure.restrict_univ] at h1
    have hpos : 0 < 4 * Real.pi * T.γ n := by positivity
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos] at h1
    linarith
  have hγ1 : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ 1 := T.γ_lim (Iic_mem_nhds one_pos)
  have hlog : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n * Real.log (1 / F.h n) ≤ 1 :=
    ((isO1_iff.1 F.gamma_log_inv_h) 1 one_pos).mono fun n hn => (le_abs_self _).trans hn.le
  filter_upwards [hrep, hcell, hN₀, hmass, hγ1, hlog] with n hrep hcell hN₀ hmass hγ1 hlog
  set z : Plane → ℝ := fun x => ⨅ i, M.v n i * ‖x - C.x n i‖ with hz
  have key : ∀ φ : Fin (T.el n).M, F.m ≤ (φ : ℕ) → ∀ᵐ x ∂volume, x ∈ F.Ω n →
      (∀ i, 4 * C.rad n < ‖x - C.x n i‖) →
        F.field n φ x ^ 2 ≤ B₁ ^ 2 * exp (-(2 * min η (1 / 2) * z x)) := by
    intro φ hφ
    obtain ⟨ψ, hψeq, hfix, hnorm, hpt⟩ := hrep φ hφ
    obtain ⟨g₀, hg₀v, hdec⟩ := hcell φ hφ
    have hdec' := hdec ψ hfix hnorm
    set G := Finset.univ.filter fun g => M.group g = M.group g₀ with hG
    have hvG : ∀ g ∈ G, M.v n g ≤ F.fieldMom n φ := fun g hg => by
      rw [M.group_v n g g₀ (Finset.mem_filter.1 hg).2]; exact hg₀v
    have hsel : ∀ l, ∃ g, M.group g = M.group g₀ ∧ ‖C.x n l - C.x n g‖ =
        ⨅ g' : {g : Fin F.q // M.group g = M.group g₀}, ‖C.x n l - C.x n g'.1‖ := by
      intro l
      have : Nonempty {g : Fin F.q // M.group g = M.group g₀} := ⟨⟨g₀, rfl⟩⟩
      obtain ⟨g', hg'⟩ := exists_eq_ciInf_of_finite
        (f := fun g' : {g : Fin F.q // M.group g = M.group g₀} => ‖C.x n l - C.x n g'.1‖)
      exact ⟨g'.1, g'.2, hg'⟩
    choose gsel hgselG hgselI using hsel
    have hgsel : ∀ l ∉ G, gsel l ∈ G := fun l _ =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hgselG l⟩
    have hB : ∀ l, ∫⁻ x, ENNReal.ofReal (C.Y n l x * F.field n φ x ^ 2) ≤ ENNReal.ofReal
        (Cm ^ 2 * T.γ n * (if l ∈ G then 1 else
          Real.exp (-(2 * η * F.fieldMom n φ * ‖C.x n l - C.x n (gsel l)‖)))) := by
      intro l
      by_cases hl : l ∈ G
      · simp only [hl, ↓reduceIte]
        have h := lintegral_cell_le C (hψeq l) (c := Kr) (Cm := Cm) (t := 0) (le_max_right _ _)
          (by rw [neg_zero, Real.exp_zero, mul_one]; exact hnorm l)
        rwa [mul_zero, neg_zero, Real.exp_zero] at h
      · simp only [hl, ↓reduceIte]
        have hgl : M.group l ≠ M.group g₀ := fun h => hl (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        have h1 := hdec' l hgl
        rw [← hgselI l] at h1
        have h := lintegral_cell_le C (hψeq l) (c := Cd)
          (Cm := Cm) (t := η * F.fieldMom n φ * ‖C.x n l - C.x n (gsel l)‖) (le_max_left _ _) h1
        convert h using 4
        ring
    filter_upwards [hpt] with x hx hΩ hfar
    exact field_sq_le C (M.v n) G gsel hvG hgsel hψeq hCm0 hη hε.le (hrad n) hγ1 hlog hmass hB
      hfar (hx hΩ)
  have hall := (ae_all_iff (ι := Fin (T.el n).M)).2 fun φ =>
    (show ∀ᵐ x ∂volume, F.m ≤ (φ : ℕ) → x ∈ F.Ω n → (∀ i, 4 * C.rad n < ‖x - C.x n i‖) →
      F.field n φ x ^ 2 ≤ B₁ ^ 2 * exp (-(2 * min η (1 / 2) * z x)) by
        by_cases hφ : F.m ≤ (φ : ℕ)
        · filter_upwards [key φ hφ] with x hx _ using hx
        · exact Eventually.of_forall fun x h => absurd h hφ)
  filter_upwards [hall] with x hx hΩ hfar
  unfold FinalStage.shallowDensity
  have he := Real.exp_pos (-(2 * min η (1 / 2) * z x))
  calc ∑ i : Fin (T.el n).M, (if F.m ≤ (i : ℕ) then F.field n i x ^ 2 else 0)
      ≤ ∑ _i : Fin (T.el n).M, B₁ ^ 2 * exp (-(2 * min η (1 / 2) * z x)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs with hi
        · exact hx i hi hΩ hfar
        · positivity
    _ = (T.el n).M * (B₁ ^ 2 * exp (-(2 * min η (1 / 2) * z x))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (N₀ * B₁ ^ 2 + 1) * exp (-(2 * min η (1 / 2) * z x)) := by
        have hN : ((T.el n).M : ℝ) ≤ N₀ := by exact_mod_cast hN₀
        have h1 : ((T.el n).M : ℝ) * (B₁ ^ 2 * exp (-(2 * min η (1 / 2) * z x))) ≤
            N₀ * (B₁ ^ 2 * exp (-(2 * min η (1 / 2) * z x))) :=
          mul_le_mul_of_nonneg_right hN (by positivity)
        nlinarith
    _ = _ := by rw [hz]

/-- Section 6.6: decay of the shallow fields away from the cores, in `Ω`. With the
supercritical trial subspaces of the faster groups, the complementary inverse
`‖(1 - A(a_j))⁻¹‖ ≤ C/γ` off the group `G` of `a_j` (`cell_decay`), the representation
`field_rep` and the free kernel bound on each tiny core, every field with index `≥ m` satisfies
`|φ(x)| ≤ C' e^{-η' a_j dist(x, G)}` at distance `≥ 4s` from all cores; since `v_g ≤ a_j` for
`g ∈ G`, this bounds the shallow density. -/
theorem shallow_field_decay (hj : 2 ≤ j) (C : ShallowCells F) (hq : 2 ≤ F.q)
    (M : TreeCore C) : ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∀ᵐ x ∂volume,
      x ∈ F.Ω n → (∀ i, 4 * C.rad n < ‖x - C.x n i‖) →
        F.shallowDensity n x ≤ K * exp (-(η * ⨅ i, M.v n i * ‖x - C.x n i‖)) :=
  shallow_field_decay_of_count hj C hq M ⟨j, Eventually.of_forall fun n => (T.el_M n).le⟩

end LTFixedRank
