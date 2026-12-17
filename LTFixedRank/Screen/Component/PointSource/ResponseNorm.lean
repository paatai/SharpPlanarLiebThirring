import LTFixedRank.Screen.Component.PointSource.Outer
import LTFixedRank.Screen.Component.Exterior

/-!
# `(response_norm)`

Paper, Section 3.1: `‖√W (Φ_x/b(x) - 1)‖_*² = o(1/T)` uniformly in `|x| > S`.
Split `√W d_x = √W χ d_x + √W (1 - χ) d_x` with `χ = cutoffIn (S/8)`:

* the inner part is `√W φ` for the test function `φ = χ d_x`, so `‖·‖_*² ≤ 4‖√W φ‖² + 2π 𝓔(φ)`
  by `capenergy`, with `|φ| ≤ K/ℓ` and `𝓔(φ) ≤ K/ℓ²` (`Interior.lean`);
* the outer part vanishes on `B(0, S/8) ⊇ B(0, S'/8)`, so `‖·‖_*² ≤ 4‖·‖²` by `exterior_bound`, and
  `‖·‖² ≤ (C/ℓ)² ∫ W_f (1 + log₊(2S/|·-x|))² ≤ (C/ℓ)² C' ‖W_f‖_p S^{2/Q}(1 + Q²)` (`Outer.lean`);
* `ℓ = log(1/(kS)) ≥ cT`, `T ≥ c/γ` and `(farinputs)` make both `o(1/T)`.

`response_norm_proof` has exactly the statement of `response_norm` in `PointSource.lean`.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

namespace PointSource

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma psd_add_le (T : E →L[ℝ] E) (hsymm : ∀ x y, ⟪x, T y⟫_ℝ = ⟪y, T x⟫_ℝ)
    (hpos : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) (f g : E) :
    ⟪f + g, T (f + g)⟫_ℝ ≤ 2 * ⟪f, T f⟫_ℝ + 2 * ⟪g, T g⟫_ℝ := by
  have h := hpos (f - g)
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right] at h ⊢
  rw [hsymm g f] at h ⊢
  linarith

lemma starSq_add_le {B S X : E →L[ℝ] E} {C : Submodule ℝ E} {δ : ℝ}
    (H : StarNorm.Setup B S X C δ) (hs : StarNorm.SchurNonpos B C) (f g : E) :
    StarNorm.starSq S X (f + g) ≤ 2 * StarNorm.starSq S X f + 2 * StarNorm.starSq S X g := by
  have hX := psd_add_le X H.X_symm H.X_nonneg f g
  have hXS := psd_add_le (X - S) H.sub_symm (fun x => by
    rw [← StarNorm.Setup.chargeSq_eq]; exact H.chargeSq_nonneg hs x) f g
  have e : ∀ q, StarNorm.starSq S X q = ⟪q, X q⟫_ℝ + ⟪q, (X - S) q⟫_ℝ := fun q => by
    simp only [StarNorm.starSq, ContinuousLinearMap.coe_sub', Pi.sub_apply, inner_sub_right]; ring
  rw [e, e, e]
  linarith

end Abstract

lemma toL2Fun_add {f g : Plane → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    toL2Fun (fun z => f z + g z) = toL2Fun f + toL2Fun g := by
  have hfg : MemLp (fun z => f z + g z) 2 volume := hf.add hg
  simp only [toL2Fun, hf, hg, hfg, dite_true]
  exact MemLp.toLp_add hf hg

lemma norm_toL2Fun_sq {f : Plane → ℝ} (hf : MemLp f 2 volume) :
    ‖toL2Fun f‖ ^ 2 = ∫ z, f z ^ 2 := by
  simp only [toL2Fun, hf, dite_true]
  rw [ExteriorBound.norm_sq_L2_eq_integral]
  exact integral_congr_ae ((MemLp.coeFn_toLp hf).mono fun z hz => by
    show (MemLp.toLp f hf : Plane → ℝ) z ^ 2 = f z ^ 2
    rw [hz])

lemma coeFn_toL2Fun {f : Plane → ℝ} (hf : MemLp f 2 volume) :
    (toL2Fun f : Plane → ℝ) =ᵐ[volume] f := by
  simp only [toL2Fun, hf, dite_true]; exact MemLp.coeFn_toLp hf

lemma memLp_sqrt_mul_of_sq_le {W h b : Plane → ℝ} (hWm : Measurable W) (hW0 : ∀ z, 0 ≤ W z)
    (hh : Measurable h) (hb : Integrable b) (hle : ∀ z, W z * h z ^ 2 ≤ b z) :
    MemLp (fun z => Real.sqrt (W z) * h z) 2 volume := by
  refine (memLp_two_iff_integrable_sq ((hWm.sqrt.mul hh).aestronglyMeasurable)).2 ?_
  refine hb.mono' ((hWm.sqrt.mul hh).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  show ‖(Real.sqrt (W z) * h z) ^ 2‖ ≤ b z
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, Real.sq_sqrt (hW0 z)]
  exact hle z

lemma freeKernel_ratio {k : ℝ} (x z : Plane) :
    freeKernel k (x - z) / freeKernel k x - 1 = dx k x z := by
  rw [dx_eq, freeKernel, freeKernel, norm_sub_rev]
  have h2π : (2 * π)⁻¹ ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ h2π]

/-- `(response_norm)` at a fixed index, from the three scalar estimates. -/
theorem response_norm_aux {K Lint C₀ L₁ Co : ℝ}
    (hint : ∀ {k S : ℝ} {x : Plane}, 0 < k → 1 ≤ S → S < ‖x‖ → k ^ 2 ≤ 1 / 8 →
      Lint ≤ log (1 / (k * S)) →
      (∀ z, |interiorFn k S x z| ≤ K / log (1 / (k * S))) ∧
      capEnergy k (1 / 2) (interiorFn k S x) ≤ K / log (1 / (k * S)) ^ 2)
    (hratio : ∀ {k S : ℝ} {x z : Plane}, 0 < k → 0 < S → S < ‖x‖ → ‖z‖ ≤ S →
      L₁ ≤ log (1 / (k * S)) →
      |besselK0 (k * ‖z - x‖) / besselK0 (k * ‖x‖) - 1| ≤
        C₀ / log (1 / (k * S)) * (1 + max 0 (log (2 * S / ‖z - x‖))))
    (hout : ∀ {γ S : ℝ} {Y : Plane → ℝ} {x : Plane}, 0 < γ → γ ≤ 1 → 0 < S → Measurable Y →
      (∀ z, 0 ≤ Y z) → MemLp Y (ENNReal.ofReal (1 + γ)) → (∀ z, Y z ≠ 0 → ‖z‖ ≤ S) →
      Integrable (fun z => Y z * (1 + logPlusAt S x z) ^ 2) ∧
      ∫ z, Y z * (1 + logPlusAt S x z) ^ 2 ≤
        Co * lpNorm γ Y * S ^ (2 / Exps.Q γ) * (1 + Exps.Q γ ^ 2))
    {γ k S S' η : ℝ} {W : Plane → ℝ} {h₀ : ℕ} {cell : Fin h₀ → Plane → ℝ} {X : L2 →L[ℝ] L2}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hW : Admissible γ W) (hWint : Integrable W)
    (hsupp : ∀ z, W z ≠ 0 → ‖z‖ ≤ S) (hk : 0 < k) (hk2 : k ^ 2 ≤ 1 / 8) (hS'1 : 1 ≤ S')
    (hS'S : S' < S)
    (hX : StarNorm.Setup (1 - bsMul W k) (bsInv W k) X (chargeSpace cell) (1 / 2))
    (hschur : StarNorm.SchurNonpos (1 - bsMul W k) (chargeSpace cell))
    (hcap : ∀ φ ∈ testFunctions, -⟪toL2Fun (fun z => Real.sqrt (W z) * φ z),
        bsInv W k (toL2Fun fun z => Real.sqrt (W z) * φ z)⟫_ℝ ≤ 2 * π * capEnergy k (1 / 2) φ)
    (hext : ∀ g : L2, (∀ᵐ z ∂volume, ‖z‖ < S' / 8 → g z = 0) →
      (1 - η) * ‖g‖ ^ 2 ≤ ⟪g, bsInv W k g⟫_ℝ)
    (hη : η ≤ 1) (hℓ : max Lint L₁ ≤ log (1 / (k * S))) {x : Plane} (hx : S < ‖x‖) :
    StarNorm.starSq (bsInv W k) X
        (toL2Fun fun z => Real.sqrt (W z) * (freeKernel k (x - z) / freeKernel k x - 1)) ≤
      2 * (4 * ((K / log (1 / (k * S))) ^ 2 * ∫ z, W z) +
          2 * π * (K / log (1 / (k * S)) ^ 2)) +
        8 * ((C₀ / log (1 / (k * S))) ^ 2 *
          (Co * lpNorm γ ({z | S' / 16 ≤ ‖z‖}.indicator W) * S ^ (2 / Exps.Q γ) *
            (1 + Exps.Q γ ^ 2))) := by
  set ℓ := log (1 / (k * S)) with hℓdef
  have hS1 : 1 ≤ S := le_trans hS'1 hS'S.le
  have hS0 : 0 < S := by linarith
  obtain ⟨hφb, hφcap⟩ := hint hk hS1 hx hk2 (le_trans (le_max_left _ _) hℓ)
  set φ := interiorFn k S x
  have hφmem : φ ∈ testFunctions := interiorFn_mem hk hS0 hx
  set d := dx k x
  have hWm := hW.1
  have hW0 := hW.2.1
  -- the inner piece
  have hφm : Measurable φ := hφmem.1.continuous.measurable
  have hin_pt : ∀ z, W z * φ z ^ 2 ≤ (K / ℓ) ^ 2 * W z := fun z => by
    have h := hφb z
    have : φ z ^ 2 ≤ (K / ℓ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    nlinarith [hW0 z]
  have hin : MemLp (fun z => Real.sqrt (W z) * φ z) 2 volume :=
    memLp_sqrt_mul_of_sq_le hWm hW0 hφm (hWint.const_mul _) hin_pt
  -- the outer piece
  set Wf := {z : Plane | S' / 16 ≤ ‖z‖}.indicator W
  have hSet : MeasurableSet {z : Plane | S' / 16 ≤ ‖z‖} :=
    measurableSet_le measurable_const measurable_norm
  have hWfm : Measurable Wf := hWm.indicator hSet
  have hWf0 : ∀ z, 0 ≤ Wf z := fun z => Set.indicator_nonneg (fun z _ => hW0 z) z
  have hWfp : MemLp Wf (ENNReal.ofReal (1 + γ)) := hW.2.2.1.indicator hSet.nullMeasurableSet
  have hWfs : ∀ z, Wf z ≠ 0 → ‖z‖ ≤ S := fun z hz => by
    refine hsupp z fun h => hz ?_
    simp [Wf, Set.indicator_apply, h]
  obtain ⟨hYint, hYbd⟩ := hout (x := x) hγ hγ1 hS0 hWfm hWf0 hWfp hWfs
  have hdφ : ∀ z, d z - φ z = (1 - cutoffIn (S / 8) z) * d z := fun z => by
    simp only [φ, interiorFn, d]; ring
  have hout_pt : ∀ z, W z * (d z - φ z) ^ 2 ≤
      (C₀ / ℓ) ^ 2 * (Wf z * (1 + logPlusAt S x z) ^ 2) := fun z => by
    by_cases hWz : W z = 0
    · rw [hWz, zero_mul]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (hWf0 z) (sq_nonneg _))
    have hzS := hsupp z hWz
    rcases le_or_gt ‖z‖ (S / 8) with h8 | h8
    · rw [hdφ, cutoffIn_of_norm_le (by positivity) h8, sub_self, zero_mul]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (hWf0 z) (sq_nonneg _))
    · have hWfz : Wf z = W z := by
        simp only [Wf]
        rw [Set.indicator_of_mem (show z ∈ {z : Plane | S' / 16 ≤ ‖z‖} by
          simp only [Set.mem_ofPred_eq]; linarith)]
      have hd := hratio hk hS0 hx hzS (le_trans (le_max_right _ _) hℓ)
      rw [← dx_eq] at hd
      have hc0 := cutoffIn_nonneg (S / 8) z
      have hc1 := cutoffIn_le_one (S / 8) z
      have h1 : (1 - cutoffIn (S / 8) z) ^ 2 ≤ 1 := by nlinarith
      have hL := logPlusAt_nonneg S x z
      have h2 : d z ^ 2 ≤ (C₀ / ℓ) ^ 2 * (1 + logPlusAt S x z) ^ 2 := by
        rw [← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hd 2
      rw [hdφ, hWfz, mul_pow]
      calc W z * ((1 - cutoffIn (S / 8) z) ^ 2 * d z ^ 2) ≤ W z * (1 * d z ^ 2) := by
            gcongr
            exact hW0 z
        _ ≤ W z * ((C₀ / ℓ) ^ 2 * (1 + logPlusAt S x z) ^ 2) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left h2 (hW0 z)
        _ = _ := by ring
  have hdm : Measurable d := by
    simp only [d, dx, kerG]
    exact (measurable_const.mul (measurable_besselK0.comp
      (measurable_const.mul (measurable_norm.comp (measurable_id.sub_const x))))).sub_const 1
  have hout' : MemLp (fun z => Real.sqrt (W z) * (d z - φ z)) 2 volume :=
    memLp_sqrt_mul_of_sq_le hWm hW0 (hdm.sub hφm) (hYint.const_mul _) hout_pt
  -- splitting
  have hfun : (fun z => Real.sqrt (W z) * (freeKernel k (x - z) / freeKernel k x - 1)) =
      fun z => Real.sqrt (W z) * φ z + Real.sqrt (W z) * (d z - φ z) := by
    funext z; rw [freeKernel_ratio]; ring
  rw [hfun, toL2Fun_add hin hout']
  set fin := toL2Fun fun z => Real.sqrt (W z) * φ z
  set fout := toL2Fun fun z => Real.sqrt (W z) * (d z - φ z)
  have hsplit := starSq_add_le hX hschur fin fout
  -- the inner star norm
  have hfin_norm : ‖fin‖ ^ 2 ≤ (K / ℓ) ^ 2 * ∫ z, W z := by
    rw [norm_toL2Fun_sq hin, ← integral_const_mul]
    refine integral_mono ((memLp_two_iff_integrable_sq hin.aestronglyMeasurable).1 hin)
      (hWint.const_mul _) fun z => ?_
    show (Real.sqrt (W z) * φ z) ^ 2 ≤ (K / ℓ) ^ 2 * W z
    rw [mul_pow, Real.sq_sqrt (hW0 z)]; exact hin_pt z
  have hstar_in : StarNorm.starSq (bsInv W k) X fin ≤ 4 * ‖fin‖ ^ 2 + 2 * π * (K / ℓ ^ 2) := by
    have h1 := hX.X_le fin
    have h2 := hcap φ hφmem
    unfold StarNorm.starSq
    have h3 : 2 * π * capEnergy k (1 / 2) φ ≤ 2 * π * (K / ℓ ^ 2) :=
      mul_le_mul_of_nonneg_left hφcap (by positivity)
    have h4 : ‖fin‖ ^ 2 / (1 / 2) = 2 * ‖fin‖ ^ 2 := by ring
    rw [h4] at h1
    linarith
  -- the outer star norm
  have hfout_supp : ∀ᵐ z ∂volume, ‖z‖ < S' / 8 → fout z = 0 := by
    filter_upwards [coeFn_toL2Fun hout'] with z hz hz8
    rw [hz]
    have : ‖z‖ ≤ S / 8 := by linarith
    simp only [φ]
    rw [interiorFn_eq_dx hS0 this, sub_self, mul_zero]
  have hstar_out : StarNorm.starSq (bsInv W k) X fout ≤ 4 * ‖fout‖ ^ 2 := by
    have h := hX.starSq_le_of_inner_S_ge (hext fout hfout_supp)
    have : 2 / (1 / 2 : ℝ) - 1 + η ≤ 4 := by linarith
    exact h.trans (mul_le_mul_of_nonneg_right this (sq_nonneg _))
  have hfout_norm : ‖fout‖ ^ 2 ≤ (C₀ / ℓ) ^ 2 *
      (Co * lpNorm γ Wf * S ^ (2 / Exps.Q γ) * (1 + Exps.Q γ ^ 2)) := by
    rw [norm_toL2Fun_sq hout']
    calc ∫ z, (Real.sqrt (W z) * (d z - φ z)) ^ 2 ≤
          ∫ z, (C₀ / ℓ) ^ 2 * (Wf z * (1 + logPlusAt S x z) ^ 2) := by
          refine integral_mono ((memLp_two_iff_integrable_sq hout'.aestronglyMeasurable).1 hout')
            (hYint.const_mul _) fun z => ?_
          show (Real.sqrt (W z) * (d z - φ z)) ^ 2 ≤ _
          rw [mul_pow, Real.sq_sqrt (hW0 z)]; exact hout_pt z
      _ = (C₀ / ℓ) ^ 2 * ∫ z, Wf z * (1 + logPlusAt S x z) ^ 2 := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hYbd (sq_nonneg _)
  calc StarNorm.starSq (bsInv W k) X (fin + fout) ≤
        2 * StarNorm.starSq (bsInv W k) X fin + 2 * StarNorm.starSq (bsInv W k) X fout := hsplit
    _ ≤ 2 * (4 * ((K / ℓ) ^ 2 * ∫ z, W z) + 2 * π * (K / ℓ ^ 2)) +
        2 * (4 * ((C₀ / ℓ) ^ 2 *
          (Co * lpNorm γ Wf * S ^ (2 / Exps.Q γ) * (1 + Exps.Q γ ^ 2)))) := by
        gcongr
        · exact hstar_in.trans (by linarith)
        · exact hstar_out.trans (by linarith)
    _ = _ := by ring

lemma small_mul_le {t A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) (ht : t ≤ ε / (2 * A + 1)) :
    t * A ≤ ε / 2 := by
  calc t * A ≤ ε / (2 * A + 1) * A := mul_le_mul_of_nonneg_right ht hA
    _ ≤ ε / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith

lemma scalar_Qℓ {Q γ ℓ cl c : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hQ0 : 0 < Q) (hQ : Q * γ ≤ 2)
    (hℓ : 0 < ℓ) (h2 : cl * c ≤ ℓ * γ) (hcl : 0 < cl * c) :
    (1 + Q ^ 2) / ℓ ^ 2 ≤ 5 / (cl * c) ^ 2 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : (cl * c) ^ 2 ≤ (ℓ * γ) ^ 2 := pow_le_pow_left₀ hcl.le h2 2
  have h4 : (Q * γ) ^ 2 ≤ 4 := by
    have := pow_le_pow_left₀ (by positivity) hQ 2; linarith
  have h5 : γ ^ 2 ≤ 1 := pow_le_one₀ hγ0.le hγ1
  calc (1 + Q ^ 2) * (cl * c) ^ 2 ≤ (1 + Q ^ 2) * (ℓ * γ) ^ 2 :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = ℓ ^ 2 * (γ ^ 2 + (Q * γ) ^ 2) := by ring
    _ ≤ ℓ ^ 2 * 5 := by gcongr; linarith
    _ = 5 * ℓ ^ 2 := by ring

variable {γ : ℕ → ℝ} {W : ℕ → Plane → ℝ} {k S S' : ℕ → ℝ} {h₀ : ℕ}

/-- `(response_norm)`, with exactly the statement of `response_norm` in `PointSource.lean`. -/
theorem response_norm_proof (H : ComponentHyp γ W k S S' h₀) (hh : 1 ≤ h₀) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ X : L2 →L[ℝ] L2,
      StarNorm.Setup (1 - bsMul (W n) (k n)) (bsInv (W n) (k n)) X (chargeSpace (H.cell n))
        (1 / 2) →
      ∀ x : Plane, S n < ‖x‖ →
        StarNorm.starSq (bsInv (W n) (k n)) X
            (toL2Fun fun z => Real.sqrt (W n z) *
              (freeKernel (k n) (x - z) / freeKernel (k n) x - 1)) ≤
          ε / Real.log (1 / k n) := by
  obtain ⟨K, Lint, hK0, hint⟩ := exists_capEnergy_interior_le
  obtain ⟨C₀, L₁, hC₀, hratio⟩ := exists_ratio_bound
  obtain ⟨Co, hCo, hout⟩ := exists_outer_bound
  obtain ⟨Ce, hCe⟩ := exterior_bound H hh
  obtain ⟨c, hc, hdepth⟩ := H.depth_large
  obtain ⟨cl, hcl, hell⟩ := H.ell0
  obtain ⟨Cm, hCm⟩ := H.mass_le
  intro ε hε
  set A := 2 * (4 * K ^ 2 * (|Cm| * h₀) + 2 * π * K) / (cl ^ 2 * c)
  set B := 40 * C₀ ^ 2 * Co / (cl * c) ^ 2
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  set Lm := |max Lint L₁| + 1
  have hLm : 0 < Lm := by positivity
  set δγ := min (min 1 (c / 2)) (min (ε / (2 * A + 1)) (cl * c / Lm))
  have hδγ : 0 < δγ := by
    refine lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by positivity))
  have hγev : ∀ᶠ n in (𝔘 : Filter ℕ), γ n < δγ := H.γ_lim.eventually (gt_mem_nhds hδγ)
  have hfar := H.far.eventually (gt_mem_nhds (show 0 < ε / (2 * B + 1) by positivity))
  have hS'ev : ∀ᶠ n in (𝔘 : Filter ℕ), |Ce| + 1 ≤ S' n :=
    H.S'_lim.eventually (eventually_ge_atTop _)
  filter_upwards [component_setup H hh, capenergy H hh, hCe, hγev, hfar, hS'ev] with
    n hset hcap hext hγn han hS'n
  intro X hX x hx
  obtain ⟨X₀, -, hschur⟩ := hset
  have hγ0 := H.γ_pos n
  have hk := H.k_pos n
  have hδ1 : δγ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδc : δγ ≤ c / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδε : δγ ≤ ε / (2 * A + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hδl : δγ ≤ cl * c / Lm := (min_le_right _ _).trans (min_le_right _ _)
  have hγ1 : γ n ≤ 1 := (lt_of_lt_of_le hγn hδ1).le
  set T := Real.log (1 / k n) with hT_def
  have hTc : c / γ n ≤ T := by rw [div_le_iff₀ hγ0]; linarith [hdepth n]
  have hT2 : 2 < T := by
    have : 2 < c / γ n := by rw [lt_div_iff₀ hγ0]; linarith [lt_of_lt_of_le hγn hδc]
    linarith
  have hT0 : 0 < T := by linarith
  have hk2 : k n ^ 2 ≤ 1 / 8 := by
    have h1 : Real.exp 2 < 1 / k n := by
      rw [← Real.exp_log (one_div_pos.2 hk)]; exact Real.exp_lt_exp.2 hT2
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h4 : k n < 1 / 3 := by
      rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 3)]
      have := lt_of_le_of_lt h3 h1
      rw [lt_div_iff₀ hk] at this; linarith
    nlinarith
  have hS'1 := (H.radii n).1
  have hS'S := (H.radii n).2
  have hS1 : 1 ≤ S n := le_trans hS'1 hS'S.le
  have hS0 : 0 < S n := by linarith
  set ℓ := Real.log (1 / (k n * S n)) with hℓ_def
  have hℓT : ℓ = T - Real.log (S n) := by
    rw [hℓ_def, hT_def, one_div, one_div, Real.log_inv, Real.log_inv, Real.log_mul hk.ne' hS0.ne']
    ring
  have hℓcl : cl * T ≤ ℓ := by rw [hℓT]; exact hell n
  have hℓγ : cl * c / γ n ≤ ℓ := by
    calc cl * c / γ n = cl * (c / γ n) := by ring
      _ ≤ cl * T := mul_le_mul_of_nonneg_left hTc hcl.le
      _ ≤ ℓ := hℓcl
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓγ
  have hℓL : max Lint L₁ ≤ ℓ := by
    have h1 : Lm ≤ cl * c / γ n := by
      rw [le_div_iff₀ hγ0]
      have := lt_of_lt_of_le hγn hδl
      rw [lt_div_iff₀ hLm] at this
      linarith
    have h2 : max Lint L₁ ≤ Lm := by simp only [Lm]; linarith [le_abs_self (max Lint L₁)]
    linarith
  have hη : Ce / S' n ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : S' n ≤ S' n ^ 2 := by nlinarith
    linarith [le_abs_self Ce]
  have key := response_norm_aux hint hratio hout hγ0 hγ1 (H.admissible n) (H.integrable n)
    (H.support n) hk hk2 hS'1 hS'S hX hschur (fun φ hφ => hcap φ hφ) (hext) hη hℓL hx
  rw [le_div_iff₀ hT0]
  refine (mul_le_mul_of_nonneg_right key hT0.le).trans ?_
  -- the scalar estimate
  have hmass : ∫ z, W n z ≤ |Cm| * h₀ := by
    have h := hCm n
    simp only [mass, Measure.restrict_univ] at h
    calc ∫ z, W n z ≤ Cm * h₀ * γ n := h
      _ ≤ |Cm| * h₀ * 1 := by
          have : 0 ≤ (h₀ : ℝ) := by positivity
          have h1 : Cm * h₀ ≤ |Cm| * h₀ := mul_le_mul_of_nonneg_right (le_abs_self Cm) this
          have h2 : 0 ≤ |Cm| * h₀ := by positivity
          calc Cm * h₀ * γ n ≤ |Cm| * h₀ * γ n := mul_le_mul_of_nonneg_right h1 hγ0.le
            _ ≤ |Cm| * h₀ * 1 := mul_le_mul_of_nonneg_left hγ1 h2
      _ = |Cm| * h₀ := mul_one _
  have hTℓ : T / ℓ ^ 2 ≤ γ n / (cl ^ 2 * c) := by
    have h1 : cl ^ 2 * T ^ 2 ≤ ℓ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hℓcl 2
      rwa [mul_pow] at this
    have h2 : c ≤ γ n * T := by have := hdepth n; linarith
    calc T / ℓ ^ 2 ≤ T / (cl ^ 2 * T ^ 2) :=
          div_le_div_of_nonneg_left hT0.le (by positivity) h1
      _ = 1 / (cl ^ 2 * T) := by field_simp
      _ ≤ γ n / (cl ^ 2 * c) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ cl ^ 2 by positivity)
          linarith
  set Q := Exps.Q (γ n)
  have hQ : Q ≤ 2 / γ n := by
    simp only [Q, Exps.Q]; rw [div_le_div_iff_of_pos_right hγ0]; linarith
  have hQℓ : (1 + Q ^ 2) / ℓ ^ 2 ≤ 5 / (cl * c) ^ 2 := by
    have h1 : Q * γ n ≤ 2 := by rw [le_div_iff₀ hγ0] at hQ; linarith
    have h2 : cl * c ≤ ℓ * γ n := by rw [div_le_iff₀ hγ0] at hℓγ; linarith
    exact scalar_Qℓ hγ0 hγ1 (Exps.Q_pos hγ0) h1 hℓ0 h2 (by positivity)
  set a := T * S n ^ (2 / Q) * lpNorm (γ n) ({z | S' n / 16 ≤ ‖z‖}.indicator (W n))
  have ha : a < ε / (2 * B + 1) := han
  have ha0 : 0 ≤ a := by
    have := ExteriorBound.lpNorm_nonneg (γ n) ({z | S' n / 16 ≤ ‖z‖}.indicator (W n))
      (fun z => Set.indicator_nonneg (fun z _ => (H.admissible n).2.1 z) z)
    positivity
  have hterm1 : (2 * (4 * ((K / ℓ) ^ 2 * ∫ z, W n z) + 2 * π * (K / ℓ ^ 2))) * T ≤ γ n * A := by
    have e : (2 * (4 * ((K / ℓ) ^ 2 * ∫ z, W n z) + 2 * π * (K / ℓ ^ 2))) * T =
        2 * (4 * K ^ 2 * (∫ z, W n z) + 2 * π * K) * (T / ℓ ^ 2) := by
      field_simp
    rw [e]
    have hW0 : 0 ≤ ∫ z, W n z := integral_nonneg fun z => (H.admissible n).2.1 z
    calc 2 * (4 * K ^ 2 * (∫ z, W n z) + 2 * π * K) * (T / ℓ ^ 2) ≤
        2 * (4 * K ^ 2 * (|Cm| * h₀) + 2 * π * K) * (γ n / (cl ^ 2 * c)) := by
          gcongr
      _ = γ n * A := by simp only [A]; field_simp
  have hterm2 : 8 * ((C₀ / ℓ) ^ 2 * (Co * lpNorm (γ n) ({z | S' n / 16 ≤ ‖z‖}.indicator (W n)) *
      S n ^ (2 / Q) * (1 + Q ^ 2))) * T ≤ a * B := by
    have e : 8 * ((C₀ / ℓ) ^ 2 * (Co * lpNorm (γ n) ({z | S' n / 16 ≤ ‖z‖}.indicator (W n)) *
        S n ^ (2 / Q) * (1 + Q ^ 2))) * T = 8 * C₀ ^ 2 * Co * a * ((1 + Q ^ 2) / ℓ ^ 2) := by
      simp only [a]; field_simp
    rw [e]
    calc 8 * C₀ ^ 2 * Co * a * ((1 + Q ^ 2) / ℓ ^ 2) ≤ 8 * C₀ ^ 2 * Co * a * (5 / (cl * c) ^ 2) := by
          gcongr
      _ = a * B := by simp only [B]; field_simp; ring
  have hγA : γ n * A ≤ ε / 2 :=
    small_mul_le hA hε (lt_of_lt_of_le hγn hδε).le
  have haB : a * B ≤ ε / 2 := small_mul_le hB hε ha.le
  calc _ = (2 * (4 * ((K / ℓ) ^ 2 * ∫ z, W n z) + 2 * π * (K / ℓ ^ 2))) * T +
        8 * ((C₀ / ℓ) ^ 2 * (Co * lpNorm (γ n) ({z | S' n / 16 ≤ ‖z‖}.indicator (W n)) *
          S n ^ (2 / Q) * (1 + Q ^ 2))) * T := by ring
    _ ≤ γ n * A + a * B := add_le_add hterm1 hterm2
    _ ≤ ε := by linarith

end PointSource

end LTFixedRank
