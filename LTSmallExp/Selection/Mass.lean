import LTSmallExp.Selection.Structure
import LTSmallExp.Selection.Asymp

/-!
# Termination: the residual loses mass (paper, lines 2041–2044)

Every generation removes at least `2πg` of mass from the residual, so a good state with `n`
generations has `∫ R ≤ ∫ V - 2πg n`.

## Proof (blueprint, §9)
A selected piece has `∫ E_i ≥ 2πg`: the template has mass `≥ 4πg(1 - ν) ≥ 3πg`, and the defect
`D = F_i - E_i ≥ 0`, which lives on `S = B̄(c_i, e^{-b/g}/t_i)`, satisfies
`L₁ ∫ D^p ≤ 𝒟(F_i, E_i) ≤ ε_J t_i^r` (superadditivity of `z^p`). With `λ = g t_i²/8` and the
pointwise bound `z ≤ λ + λ^{1-p} z^p`,
`∫ D ≤ λ |S| + λ^{1-p} ∫ D^p ≤ g/2 + (8/g)^g ε_J g/c ≤ g` (`L₁ ≥ c/g`). The new residual
vanishes on the new marked disks, which contain the selected pieces, and is at most the old one
elsewhere, so `R_new + ∑_{Sel} E_i ≤ R` (`Good.resid_succ_le`).
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Selection

open LTFixedRank.Exps (p r)

private theorem le_add_rpow {z lam q : ℝ} (hz : 0 ≤ z) (hl : 0 < lam) (hq : 1 ≤ q) :
    z ≤ lam + lam ^ (1 - q) * z ^ q := by
  rcases le_or_gt z lam with h | h
  · have : 0 ≤ lam ^ (1 - q) * z ^ q := by positivity
    linarith
  · have hz0 : 0 < z := hl.trans h
    have h1 : lam ^ (q - 1) ≤ z ^ (q - 1) := Real.rpow_le_rpow hl.le h.le (by linarith)
    have h2 : z ^ q = z * z ^ (q - 1) := by
      have := Real.rpow_add hz0 1 (q - 1)
      rw [Real.rpow_one, add_sub_cancel] at this
      exact this
    have h3 : lam ^ (1 - q) * lam ^ (q - 1) = 1 := by
      rw [← Real.rpow_add hl]; simp
    have h4 : 0 ≤ lam ^ (1 - q) := by positivity
    calc z = z * (lam ^ (1 - q) * lam ^ (q - 1)) := by rw [h3, mul_one]
      _ ≤ z * (lam ^ (1 - q) * z ^ (q - 1)) := by gcongr
      _ = lam ^ (1 - q) * z ^ q := by rw [h2]; ring
      _ ≤ lam + lam ^ (1 - q) * z ^ q := by linarith

private theorem volume_closedBall_le' (a : Plane) {R : ℝ} (hR : 0 ≤ R) :
    volume (closedBall a R) ≤ ENNReal.ofReal (4 * R ^ 2) := by
  rw [EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin]
  rw [show ((2 : ℕ) : ℝ) / 2 + 1 = 2 by norm_num, Real.Gamma_two, div_one,
    Real.sq_sqrt Real.pi_pos.le, ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [Real.pi_le_four, sq_nonneg R]

/-- A template at pole `t` and centre `c` is admissible. -/
theorem admissible_of_isTemplateAt {γ ν b P₀ t : ℝ} (hγ : 0 < γ) {c : Plane} {F : Plane → ℝ}
    (ht : 0 < t) (hF : IsTemplateAt γ ν b P₀ t c F) : Admissible γ F := by
  have h := admissible_rescale hγ (inv_pos.2 ht) (-(t • c)) hF.admissible
  convert h using 1
  funext y
  simp only [LTFixedRank.rescale]
  rw [inv_inv, smul_add, smul_neg, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, smul_smul,
    inv_mul_cancel₀ ht.ne', one_smul, add_neg_cancel_left]
  field_simp

/-- A bounded compactly supported measurable function `≥ 0` is integrable. -/
theorem integrable_of_bdd {V : Plane → ℝ} (hVm : Measurable V) (hV0 : ∀ y, 0 ≤ V y)
    (hVb : BddAbove (Set.range V)) (hVc : HasCompactSupport V) : Integrable V := by
  obtain ⟨B, hB⟩ := hVb
  have hdom : Integrable ((tsupport V).indicator fun _ => B) :=
    (integrable_indicator_iff (isClosed_tsupport V).measurableSet).2
      (integrableOn_const hVc.isCompact.measure_lt_top.ne)
  refine hdom.mono' hVm.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (hV0 y)]
  by_cases hy : y ∈ tsupport V
  · rw [Set.indicator_of_mem hy]; exact hB ⟨y, rfl⟩
  · rw [Set.indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy]

/-- With no generation the residual is the potential. -/
theorem resid_nil {g : ℝ} {V : Plane → ℝ} (hV : ∀ y, 0 ≤ V y) : resid g V [] = V := by
  have : IsEmpty (Site []) := ⟨fun i => i.1.elim0⟩
  funext y
  simp [resid, trimmed, max_eq_left (hV y)]

/-- **A piece carries mass at least `2πg`.** -/
theorem mass_E_ge : ∀ᶠ g in 𝓝[>] 0, ∀ (ν b c₀ C M : ℝ) (R : Plane → ℝ) (G : Gen),
    ν ≤ 1 / 4 → 0 ≤ b → IsPot g R → GenOK g ν b c₀ C M R G → ∀ j,
      Integrable (G.E j) ∧ 2 * Real.pi * g ≤ mass (G.E j) := by
  obtain ⟨cL, CL, hcL, -, hL⟩ := LTFixedRank.L1_bounds
  filter_upwards [eventually_exp_neg_le (a := 1 / 20) (c := 1 / 10) (C := cL / 16) (N := 1)
      (by norm_num) (by norm_num) (by positivity),
    self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
    with g hexp (hg : 0 < g) hg1 ν b c₀ C M R G hν hb hR hG j
  have hg1' : g < 1 := hg1.2
  have ht : 0 < G.t j := hG.t_pos j
  have hFa : Admissible g (G.F j) := admissible_of_isTemplateAt hg ht (hG.template j)
  have hF0 : ∀ y, 0 ≤ G.F j y := hFa.2.1
  have hR0 : ∀ y, 0 ≤ R y := hR.nonneg
  have hE0 : ∀ y, 0 ≤ G.E j y := hG.E_nonneg hR0 j
  have hEF : ∀ y, G.E j y ≤ G.F j y := hG.E_le_F j
  have hmF : (1 - ν) * (4 * Real.pi * g) ≤ mass (G.F j) := by
    have h := (hG.template j).abs_mass_sub_le
    rw [mass_rescale ht (G.c j) (G.F j)] at h
    linarith [(abs_le.1 h).1]
  have hFi : Integrable (G.F j) := by
    by_contra hni
    have h0 : mass (G.F j) = 0 := integral_undef hni
    rw [h0] at hmF
    have : 0 < (1 - ν) * (4 * Real.pi * g) := mul_pos (by linarith) (by positivity)
    linarith
  have hEm : Measurable (G.E j) := by
    have : G.E j = fun y => min (G.F j y) (R y) := funext (hG.E_eq j)
    rw [this]
    exact hFa.1.min hR.measurable
  have hEi : Integrable (G.E j) :=
    hFi.mono' hEm.aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (hE0 y)]; exact hEF y)
  refine ⟨hEi, ?_⟩
  set D : Plane → ℝ := fun y => G.F j y - G.E j y with hD
  have hD0 : ∀ y, 0 ≤ D y := fun y => sub_nonneg.2 (hEF y)
  have hDi : Integrable D := hFi.sub hEi
  have hmass : mass (G.E j) = mass (G.F j) - ∫ y, D y := by
    simp only [mass, hD]; rw [integral_sub hFi hEi]; ring
  have hpg : p g = 1 + g := rfl
  have hp1 : (1 : ℝ) ≤ p g := by rw [hpg]; linarith
  have hFp : Integrable fun y => G.F j y ^ p g := integrable_rpow_p hg hF0 hFa.2.2.1
  have hDp : ∀ y, D y ^ p g ≤ G.F j y ^ p g - G.E j y ^ p g := by
    intro y
    have := Real.add_rpow_le_rpow_add (hD0 y) (hE0 y) hp1
    simp only [hD, sub_add_cancel] at this
    linarith
  have hEpF : ∀ y, G.E j y ^ p g ≤ G.F j y ^ p g :=
    fun y => Real.rpow_le_rpow (hE0 y) (hEF y) (by linarith)
  have hAi : Integrable fun y => |G.F j y ^ p g - G.E j y ^ p g| := by
    refine hFp.mono' ((hFa.1.pow_const _).sub (hEm.pow_const _)).abs.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _), abs_of_nonneg (sub_nonneg.2 (hEpF y))]
    linarith [Real.rpow_nonneg (hE0 y) (p g)]
  have hDpi : Integrable fun y => D y ^ p g := by
    refine hFp.mono' ((hFa.1.sub hEm).pow_const _).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hD0 y) _)]
    linarith [hDp y, Real.rpow_nonneg (hE0 y) (p g)]
  have hint : ∫ y, D y ^ p g ≤ ∫ y, |G.F j y ^ p g - G.E j y ^ p g| :=
    integral_mono hDpi hAi fun y =>
      (hDp y).trans (le_of_eq (abs_of_nonneg (sub_nonneg.2 (hEpF y))).symm)
  have hdist : LTFixedRank.L1 g * ∫ y, |G.F j y ^ p g - G.E j y ^ p g| ≤ εJ g * G.t j ^ r g :=
    hG.dist_F j
  have hL1 : cL / g ≤ LTFixedRank.L1 g := (hL g hg hg1'.le).1
  have hDp_le : ∫ y, D y ^ p g ≤ εJ g * G.t j ^ r g * g / cL := by
    have hI0 : 0 ≤ ∫ y, |G.F j y ^ p g - G.E j y ^ p g| := integral_nonneg fun _ => abs_nonneg _
    have h1 : cL / g * ∫ y, |G.F j y ^ p g - G.E j y ^ p g| ≤ εJ g * G.t j ^ r g :=
      (mul_le_mul_of_nonneg_right hL1 hI0).trans hdist
    calc ∫ y, D y ^ p g ≤ ∫ y, |G.F j y ^ p g - G.E j y ^ p g| := hint
      _ = (cL / g * ∫ y, |G.F j y ^ p g - G.E j y ^ p g|) * (g / cL) := by
          field_simp
      _ ≤ (εJ g * G.t j ^ r g) * (g / cL) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = εJ g * G.t j ^ r g * g / cL := by ring
  -- the pointwise bound
  set ρ := Real.exp (-b / g) / G.t j with hρ
  set S := closedBall (G.c j) ρ with hS
  set lam := g * G.t j ^ 2 / 8 with hlam
  have hlam0 : 0 < lam := by positivity
  have hpt : ∀ y, D y ≤ S.indicator (fun _ => lam) y + lam ^ (1 - p g) * D y ^ p g := by
    intro y
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]; exact le_add_rpow (hD0 y) hlam0 hp1
    · rw [Set.indicator_of_notMem hy, zero_add]
      have hFy : G.F j y = 0 := by
        by_contra hne
        exact hy (mem_closedBall.2 (hG.dist_c_le j hne))
      have hEy : G.E j y = 0 := le_antisymm (hFy ▸ hEF y) (hE0 y)
      have hDy : D y = 0 := by simp only [hD, hFy, hEy, sub_zero]
      rw [hDy]
      positivity
  have hSi : Integrable (S.indicator fun _ => lam) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hintD : ∫ y, D y ≤ (volume.real S) * lam + lam ^ (1 - p g) * ∫ y, D y ^ p g := by
    have := integral_mono hDi (hSi.add (hDpi.const_mul _)) hpt
    simp only [Pi.add_apply] at this
    rw [integral_add hSi (hDpi.const_mul _), integral_indicator_const _ measurableSet_closedBall,
      integral_const_mul, smul_eq_mul] at this
    exact this
  -- the two terms
  have hρ0 : 0 ≤ ρ := by positivity
  have hvol : volume.real S ≤ 4 * ρ ^ 2 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      (volume_closedBall_le' (G.c j) hρ0)
  have hexpb : Real.exp (-b / g) ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.2 hb) hg.le)
  have hterm1 : volume.real S * lam ≤ g / 2 := by
    have h1 : volume.real S * lam ≤ 4 * ρ ^ 2 * lam := mul_le_mul_of_nonneg_right hvol hlam0.le
    have h2 : 4 * ρ ^ 2 * lam = g / 2 * Real.exp (-b / g) ^ 2 := by
      rw [hρ, hlam]; field_simp; ring
    have h3 : Real.exp (-b / g) ^ 2 ≤ 1 := by
      exact pow_le_one₀ (Real.exp_pos _).le hexpb
    nlinarith
  have hterm2 : lam ^ (1 - p g) * ∫ y, D y ^ p g ≤ g / 2 := by
    have e1 : 1 - p g = -g := by rw [hpg]; ring
    have e2 : lam ^ (1 - p g) * G.t j ^ r g = (g / 8) ^ (-g) := by
      have hr : r g = 2 * g := rfl
      rw [e1, hr, show lam = (g / 8) * G.t j ^ 2 by rw [hlam]; ring,
        Real.mul_rpow (by positivity) (by positivity), mul_assoc]
      have : (G.t j ^ 2) ^ (-g) * G.t j ^ (2 * g) = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
        simp
      rw [this, mul_one]
    have e3 : (g / 8) ^ (-g) ≤ 8 / g := by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
      have h8 : 1 ≤ 8 / g := by rw [le_div_iff₀ hg]; linarith
      calc (8 / g) ^ g ≤ (8 / g) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h8 hg1'.le
        _ = 8 / g := Real.rpow_one _
    have hεJ : εJ g ≤ cL / 16 * g := by
      have : εJ g = Real.exp (-(1 / 10 * g ^ (-(1 / 20 : ℝ)))) := by
        simp only [εJ, Scales.J]; congr 1; norm_num; ring
      rw [this]
      simpa using hexp
    have hlp : 0 ≤ lam ^ (1 - p g) := by positivity
    calc lam ^ (1 - p g) * ∫ y, D y ^ p g
        ≤ lam ^ (1 - p g) * (εJ g * G.t j ^ r g * g / cL) :=
          mul_le_mul_of_nonneg_left hDp_le hlp
      _ = (lam ^ (1 - p g) * G.t j ^ r g) * (εJ g * g / cL) := by ring
      _ = (g / 8) ^ (-g) * (εJ g * g / cL) := by rw [e2]
      _ ≤ 8 / g * (cL / 16 * g * g / cL) := by
          have hεJ0 : 0 ≤ εJ g := (Real.exp_pos _).le
          apply mul_le_mul e3 _ (by positivity) (by positivity)
          apply div_le_div_of_nonneg_right _ hcL.le
          exact mul_le_mul_of_nonneg_right hεJ hg.le
      _ = g / 2 := by field_simp; ring
  have hDle : ∫ y, D y ≤ g := by linarith
  have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have h3 : 3 * Real.pi * g ≤ (1 - ν) * (4 * Real.pi * g) := by
    nlinarith [mul_nonneg (mul_pos Real.pi_pos hg).le (show (0 : ℝ) ≤ 1 - 4 * ν by linarith)]
  have h4 : g ≤ Real.pi * g := by nlinarith
  rw [hmass]
  linarith

/-- **Mass decrease** (paper, lines 2041–2044): uniformly in the state, `∫ R ≤ ∫ V - 2πg n` for
a good state with `n` generations. -/
theorem mass_resid : ∀ᶠ g in 𝓝[>] 0, ∀ (ν b c₀ C M : ℝ) (V : Plane → ℝ) (s : List Gen),
    0 < ν → ν ≤ 1 / 4 → 0 ≤ b → IsPot g V → BddAbove (Set.range V) → HasCompactSupport V →
    Good g ν b c₀ C M V s → mass (resid g V s) + 2 * Real.pi * g * s.length ≤ mass V := by
  filter_upwards [mass_E_ge, self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
    with g hE (hg : 0 < g) hg1 ν b c₀ C M V s _ hν4 hb hV hVb hVc hs
  have hV0 : ∀ y, 0 ≤ V y := hV.nonneg
  have hVi : Integrable V := integrable_of_bdd hV.measurable hV0 hVb hVc
  have hRi : ∀ s' : List Gen, Integrable (resid g V s') := fun s' =>
    hVi.mono' (measurable_resid hV.measurable s').aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (resid_nonneg _ _)]; exact resid_le hV0 _ y)
  have hKb : Real.exp (-b / g) < Scales.K g :=
    (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hb) hg.le)).trans_lt
      (Scales.one_lt_K hg hg1.2)
  have key : ∀ k, k ≤ s.length →
      mass (resid g V (s.take k)) + 2 * Real.pi * g * k ≤ mass V := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.take_zero, Nat.cast_zero, mul_zero, add_zero]
      rw [resid_nil hV0]
    | succ k ih =>
      intro hk
      have hk' : k < s.length := hk
      have ih' := ih hk'.le
      have hok := hs.genOK ⟨k, hk'⟩
      have hEk := hE ν b c₀ C M _ _ hν4 hb (resid_isPot hV _) hok
      have hpt : ∀ y, resid g V (s.take (k + 1)) y +
          ∑ j ∈ (s.get ⟨k, hk'⟩).sel, (s.get ⟨k, hk'⟩).E j y ≤ resid g V (s.take k) y :=
        hs.resid_succ_le hKb ⟨k, hk'⟩
      have hsumi : Integrable fun y => ∑ j ∈ (s.get ⟨k, hk'⟩).sel, (s.get ⟨k, hk'⟩).E j y :=
        integrable_finsetSum _ fun j _ => (hEk j).1
      have hint := integral_mono ((hRi _).add hsumi) (hRi _) hpt
      simp only [Pi.add_apply] at hint
      rw [integral_add (hRi _) hsumi, integral_finsetSum _ fun j _ => (hEk j).1] at hint
      obtain ⟨j₀, hj₀⟩ := hok.sel_nonempty
      have hsum : 2 * Real.pi * g ≤ ∑ j ∈ (s.get ⟨k, hk'⟩).sel, mass ((s.get ⟨k, hk'⟩).E j) :=
        (hEk j₀).2.trans (Finset.single_le_sum
          (fun j _ => mass_nonneg (hok.E_nonneg (fun y => resid_nonneg _ y) j)) hj₀)
      have hm : mass (resid g V (s.take (k + 1))) +
          ∑ j ∈ (s.get ⟨k, hk'⟩).sel, mass ((s.get ⟨k, hk'⟩).E j) ≤
            mass (resid g V (s.take k)) := hint
      push_cast
      linarith
  have := key s.length le_rfl
  rwa [List.take_length] at this

end LTSmallExp.Selection
