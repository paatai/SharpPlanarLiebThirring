import LTSmallExp.Comparison.Reduction.BandFormsDefs
import LTSmallExp.Comparison.Reduction.CompactCoupling

/-!
# Section 9: the geometry of the bands of a compact configuration

(paper, lines 1144–1149, 1203–1207, 1438–1443, 1712.) The facts about the band `n` of a compact
configuration, in band units, used to complete the squares and in the gaps. A compact
configuration has no tails, inner pieces or residual, and its nominal momenta are the poles, so
everything comes from the template bounds, the boundedness of `V` and the packing of the supports.

* The pieces: the well pieces are the cores in band units; the tails, the very fast inner pieces,
  `D_m` and the residual vanish (`bandSites_wellPiece`, …, `bandSites_resPiece`).
* The classes: every site is active, fast or slow, and the classes are disjoint
  (`mem_active_union_slow`, `bandSites_disj`); nonfast sites have `a_i ≤ e^{2d}` and fast sites
  `a_j > e^{2d}`.
* The packing between a support and a center: `A/2 ≤ max(t_i, t_j)|y − x_j|` for `y ∈ supp C_i`
  (`pack_center`), since the centers lie in the supports.
* The cores of the nonfast sites vanish on the fast unit disks `⋃_{fast} B(x_j, 1/a_j)` once
  `A > 2` (`bs_C_eq_zero_of_mem_disks`), and the cores of two nonfast sites are at distance at
  least `A/4` once `e^{2d} ≤ 2` (`le_dist_of_bs_C_ne_zero`).
* The band-unit cores are measurable, nonnegative, bounded and integrable, with mass
  `4πg(1 ± ν)` (`integrable_of_mass_ne_zero`: a function with nonzero integral is integrable).
-/

open MeasureTheory Set Metric Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2)

theorem integrable_of_mass_ne_zero {X : Plane → ℝ} (h : mass X ≠ 0) : Integrable X := by
  by_contra hi
  exact h (integral_undef hi)

namespace BandSites

variable {ι : Type*} (S : BandSites ι)

theorem bs_apply (W : Plane → ℝ) (y : Plane) : S.bs W y = (S.κ ^ 2)⁻¹ * W (S.κ⁻¹ • y) := rfl

/-- Band scaling preserves the mass. -/
theorem mass_bs (hκ : 0 < S.κ) (W : Plane → ℝ) : mass (S.bs W) = mass W := by
  simp only [mass, bs_apply]
  rw [integral_const_mul, LTFixedRank.integral_smul_comp_eq (inv_pos.2 hκ) W, inv_pow,
    inv_inv, inv_mul_cancel_left₀ (pow_pos hκ 2).ne']

end BandSites

namespace CompactConfig

variable {ι : Type*} [Fintype ι] (cc : CompactConfig ι) {g β ν : ℝ}

/-! ### The pieces -/

theorem bandSites_wellPiece (n : ℤ) (i : ι) :
    (cc.bandSites g n).wellPiece i = (cc.bandSites g n).bs ((cc.bandSites g n).C i) := by
  simp only [BandSites.wellPiece, cc.bandSites_Y]
  split_ifs <;> rfl

theorem bandSites_tailPiece (n : ℤ) (i : ι) : (cc.bandSites g n).tailPiece i = 0 := by
  funext y
  simp only [BandSites.tailPiece]
  split_ifs
  · show ((cc.bandSites g n).κ ^ 2)⁻¹ * 0 = 0
    exact mul_zero _
  · rfl

theorem bandSites_vfPiece (n : ℤ) (j : ι) : (cc.bandSites g n).vfPiece j = 0 := by
  funext y
  simp only [BandSites.vfPiece]
  split_ifs
  · show ((cc.bandSites g n).κ ^ 2)⁻¹ * 0 = 0
    exact mul_zero _
  · rfl

theorem bandSites_midPiece (n : ℤ) : (cc.bandSites g n).midPiece = 0 := by
  have hD : ∀ j, (cc.bandSites g n).Din j = 0 := fun _ => rfl
  funext y
  simp only [BandSites.midPiece, BandSites.bs_apply, hD, Pi.zero_apply, Finset.sum_const_zero,
    mul_zero]

theorem bandSites_resPiece (n : ℤ) : (cc.bandSites g n).resPiece = 0 := by
  funext y
  show ((cc.bandSites g n).κ ^ 2)⁻¹ * 0 = 0
  exact mul_zero _

theorem bandSites_σ (n : ℤ) (i : ι) : (cc.bandSites g n).σ i = 0 := rfl

theorem bandSites_innerW (n : ℤ) (i : ι) : (cc.bandSites g n).innerW i = 0 := rfl

/-! ### The classes -/

theorem mem_bandSites_active {n : ℤ} {i : ι} :
    i ∈ (cc.bandSites g n).active ↔ |Real.log (cc.t i / bandMom g n)| ≤ 2 * Scales.d₀' g := by
  classical
  change i ∈ cc.active g (bandMom g n) ↔ _
  rw [CompactConfig.active, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

theorem mem_bandSites_fast {n : ℤ} {i : ι} :
    i ∈ (cc.bandSites g n).fast ↔ 2 * Scales.d₀' g < Real.log (cc.t i / bandMom g n) := by
  classical
  change i ∈ cc.fast g (bandMom g n) ↔ _
  rw [CompactConfig.fast, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

theorem mem_bandSites_slow {n : ℤ} {i : ι} :
    i ∈ (cc.bandSites g n).slow ↔ Real.log (cc.t i / bandMom g n) < -(2 * Scales.d₀' g) := by
  classical
  change i ∈ cc.slow g (bandMom g n) ↔ _
  rw [CompactConfig.slow, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

open Classical in
/-- Every site is active, fast or slow, and the nonfast sites are the active and the slow ones. -/
theorem mem_active_union_slow (hd : 0 ≤ Scales.d₀' g) (n : ℤ) (i : ι) :
    i ∈ (cc.bandSites g n).active ∪ (cc.bandSites g n).slow ↔ i ∉ (cc.bandSites g n).fast := by
  rw [Finset.mem_union, mem_bandSites_active, mem_bandSites_slow, mem_bandSites_fast, not_lt]
  constructor
  · rintro (h | h)
    · exact (abs_le.1 h).2
    · linarith
  · intro h
    by_cases h' : Real.log (cc.t i / bandMom g n) < -(2 * Scales.d₀' g)
    · exact Or.inr h'
    · exact Or.inl (abs_le.2 ⟨by linarith, h⟩)

theorem bandSites_disj (n : ℤ) :
    Disjoint (cc.bandSites g n).active (cc.bandSites g n).slow := by
  rw [Finset.disjoint_left]
  intro i ha hs
  rw [mem_bandSites_active] at ha
  rw [mem_bandSites_slow] at hs
  linarith [(abs_le.1 ha).1]

theorem t_div_le_of_not_fast (hh : cc.Hyp g β ν) {n : ℤ} {i : ι}
    (hi : i ∉ (cc.bandSites g n).fast) : cc.t i / bandMom g n ≤ Real.exp (2 * Scales.d₀' g) := by
  rw [mem_bandSites_fast, not_lt] at hi
  have hpos : 0 < cc.t i / bandMom g n := div_pos (hh.t_pos i) (Real.exp_pos _)
  calc cc.t i / bandMom g n = Real.exp (Real.log (cc.t i / bandMom g n)) :=
        (Real.exp_log hpos).symm
    _ ≤ Real.exp (2 * Scales.d₀' g) := Real.exp_le_exp.2 hi

theorem lt_t_div_of_fast (hh : cc.Hyp g β ν) {n : ℤ} {j : ι}
    (hj : j ∈ (cc.bandSites g n).fast) : Real.exp (2 * Scales.d₀' g) < cc.t j / bandMom g n := by
  rw [mem_bandSites_fast] at hj
  have hpos : 0 < cc.t j / bandMom g n := div_pos (hh.t_pos j) (Real.exp_pos _)
  calc Real.exp (2 * Scales.d₀' g) < Real.exp (Real.log (cc.t j / bandMom g n)) :=
        Real.exp_lt_exp.2 hj
    _ = cc.t j / bandMom g n := Real.exp_log hpos

/-- A nonfast site has a smaller pole than a fast site. -/
theorem t_lt_of_not_fast_of_fast (hh : cc.Hyp g β ν) {n : ℤ} {i j : ι}
    (hi : i ∉ (cc.bandSites g n).fast) (hj : j ∈ (cc.bandSites g n).fast) : cc.t i < cc.t j := by
  have h := (cc.t_div_le_of_not_fast hh hi).trans_lt (cc.lt_t_div_of_fast hh hj)
  exact (div_lt_div_iff_of_pos_right (Real.exp_pos _)).1 h

/-! ### The packing -/

/-- The packing between a support and a center (line 1015): `A/2 ≤ max(t_i, t_j)|y − x_j|` for
`y ∈ supp C_i`, `i ≠ j`, since `x_j` lies in the closed support of `C_j`. -/
theorem pack_center (hh : cc.Hyp g β ν) {i j : ι} (hij : i ≠ j) {y : Plane}
    (hy : cc.C i y ≠ 0) : Scales.A g / 2 ≤ max (cc.t i) (cc.t j) * dist y (cc.x j) := by
  have hclosed : IsClosed {y' : Plane | Scales.A g / 2 ≤ max (cc.t i) (cc.t j) * dist y y'} :=
    isClosed_le continuous_const (continuous_const.mul (continuous_const.dist continuous_id))
  have hsub : Function.support (cc.C j) ⊆
      {y' : Plane | Scales.A g / 2 ≤ max (cc.t i) (cc.t j) * dist y y'} :=
    fun y' hy' => (hh.pack i j hij y y' hy hy').1
  exact hclosed.closure_subset_iff.2 hsub (hh.center_mem j)

theorem dist_inv_smul_band (n : ℤ) (y z : Plane) :
    dist ((cc.bandSites g n).κ⁻¹ • y) z =
      (cc.bandSites g n).κ⁻¹ * dist y ((cc.bandSites g n).κ • z) := by
  have hκ : 0 < (cc.bandSites g n).κ := Real.exp_pos _
  conv_lhs => rw [show z = (cc.bandSites g n).κ⁻¹ • ((cc.bandSites g n).κ • z) by
    rw [smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]]
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hκ)]

/-- **The nonfast cores vanish on the fast unit disks** (band units, lines 1144–1149, 1531): a
point of the support of a nonfast `C_i` is at distance at least `A/(2t_j) > 1/t_j` from the
center of a fast site `j`. -/
theorem bs_C_eq_zero_of_mem_disks (hh : cc.Hyp g β ν) (hA : 2 < Scales.A g) {n : ℤ} {i : ι}
    (hi : i ∉ (cc.bandSites g n).fast) {y : Plane}
    (hy : y ∈ siteDisks (cc.bandSites g n).fast (cc.bandSites g n).xb (cc.bandSites g n).a 1) :
    (cc.bandSites g n).bs ((cc.bandSites g n).C i) y = 0 := by
  have hκ : 0 < (cc.bandSites g n).κ := Real.exp_pos _
  simp only [siteDisks, Set.mem_iUnion, Metric.mem_ball, exists_prop] at hy
  obtain ⟨j, hj, hyj⟩ := hy
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  rw [BandSites.bs_apply]
  by_contra hne
  have hC : cc.C i ((cc.bandSites g n).κ⁻¹ • y) ≠ 0 := fun h0 => hne (by
    show ((cc.bandSites g n).κ ^ 2)⁻¹ * cc.C i ((cc.bandSites g n).κ⁻¹ • y) = 0
    rw [h0, mul_zero])
  have hp := cc.pack_center hh hij hC
  rw [max_eq_right (cc.t_lt_of_not_fast_of_fast hh hi hj).le, cc.dist_inv_smul_band] at hp
  have htj := hh.t_pos j
  have hyj' : dist y ((cc.bandSites g n).κ • cc.x j) < (cc.bandSites g n).κ / cc.t j := by
    have e : (1 : ℝ) / (cc.bandSites g n).a j = (cc.bandSites g n).κ / cc.t j := by
      show 1 / (cc.t j / (cc.bandSites g n).κ) = _
      rw [one_div_div]
    rw [← e]
    exact hyj
  have h1 : cc.t j * ((cc.bandSites g n).κ⁻¹ * dist y ((cc.bandSites g n).κ • cc.x j)) < 1 := by
    have h2 : (cc.bandSites g n).κ⁻¹ * dist y ((cc.bandSites g n).κ • cc.x j) <
        (cc.bandSites g n).κ⁻¹ * ((cc.bandSites g n).κ / cc.t j) :=
      mul_lt_mul_of_pos_left hyj' (inv_pos.2 hκ)
    have e : (cc.bandSites g n).κ⁻¹ * ((cc.bandSites g n).κ / cc.t j) = (cc.t j)⁻¹ := by
      field_simp
    rw [e] at h2
    calc cc.t j * ((cc.bandSites g n).κ⁻¹ * dist y ((cc.bandSites g n).κ • cc.x j))
        < cc.t j * (cc.t j)⁻¹ := mul_lt_mul_of_pos_left h2 htj
      _ = 1 := mul_inv_cancel₀ htj.ne'
  linarith

/-- **Separation of the nonfast cores** (band units, line 1438): the supports of the cores of
two nonfast sites are at distance at least `A/4` once `e^{2d} ≤ 2`. -/
theorem le_dist_of_bs_C_ne_zero (hh : cc.Hyp g β ν) (hd : Real.exp (2 * Scales.d₀' g) ≤ 2)
    {n : ℤ} {a b : ι} (ha : a ∉ (cc.bandSites g n).fast) (hb : b ∉ (cc.bandSites g n).fast)
    (hab : a ≠ b) {y y' : Plane}
    (hy : (cc.bandSites g n).bs ((cc.bandSites g n).C a) y ≠ 0)
    (hy' : (cc.bandSites g n).bs ((cc.bandSites g n).C b) y' ≠ 0) :
    Scales.A g / 4 ≤ dist y y' := by
  have hκ : 0 < (cc.bandSites g n).κ := Real.exp_pos _
  rw [BandSites.bs_apply] at hy hy'
  have hCa : cc.C a ((cc.bandSites g n).κ⁻¹ • y) ≠ 0 := fun h0 => hy (by
    show ((cc.bandSites g n).κ ^ 2)⁻¹ * cc.C a ((cc.bandSites g n).κ⁻¹ • y) = 0
    rw [h0, mul_zero])
  have hCb : cc.C b ((cc.bandSites g n).κ⁻¹ • y') ≠ 0 := fun h0 => hy' (by
    show ((cc.bandSites g n).κ ^ 2)⁻¹ * cc.C b ((cc.bandSites g n).κ⁻¹ • y') = 0
    rw [h0, mul_zero])
  have hp := (hh.pack a b hab _ _ hCa hCb).1
  have hdist : dist ((cc.bandSites g n).κ⁻¹ • y) ((cc.bandSites g n).κ⁻¹ • y') =
      (cc.bandSites g n).κ⁻¹ * dist y y' := by
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hκ)]
  rw [hdist] at hp
  have hmax : max (cc.t a) (cc.t b) * (cc.bandSites g n).κ⁻¹ ≤ 2 := by
    have h1 := cc.t_div_le_of_not_fast hh ha
    have h2 := cc.t_div_le_of_not_fast hh hb
    rw [max_mul_of_nonneg _ _ (inv_pos.2 hκ).le]
    exact max_le (by rw [← div_eq_mul_inv]; exact h1.trans hd)
      (by rw [← div_eq_mul_inv]; exact h2.trans hd)
  have hd0 : 0 ≤ dist y y' := dist_nonneg
  nlinarith

/-! ### The cores in band units -/

theorem C_le_V (hh : cc.Hyp g β ν) (a : ι) (y : Plane) : cc.C a y ≤ cc.V y := by
  have hC0 : ∀ i y, 0 ≤ cc.C i y := fun i => (cc.siteHyp hh i).core_nonneg
  exact Finset.single_le_sum (f := fun i => cc.C i y) (fun i _ => hC0 i y) (Finset.mem_univ a)

theorem measurable_bs_C (hh : cc.Hyp g β ν) (n : ℤ) (a : ι) :
    Measurable ((cc.bandSites g n).bs ((cc.bandSites g n).C a)) :=
  measurable_const.mul ((cc.siteHyp hh a).core_meas.comp (measurable_const_smul _))

theorem bs_C_nonneg (hh : cc.Hyp g β ν) (n : ℤ) (a : ι) (y : Plane) :
    0 ≤ (cc.bandSites g n).bs ((cc.bandSites g n).C a) y :=
  mul_nonneg (inv_nonneg.2 (sq_nonneg _)) ((cc.siteHyp hh a).core_nonneg _)

theorem bs_C_bdd (hh : cc.Hyp g β ν) (n : ℤ) (a : ι) :
    ∃ B, ∀ y, (cc.bandSites g n).bs ((cc.bandSites g n).C a) y ≤ B := by
  obtain ⟨B, hB⟩ := hh.V_bdd
  refine ⟨((cc.bandSites g n).κ ^ 2)⁻¹ * B, fun y => ?_⟩
  rw [BandSites.bs_apply]
  exact mul_le_mul_of_nonneg_left ((cc.C_le_V hh a _).trans (hB ⟨_, rfl⟩))
    (inv_nonneg.2 (sq_nonneg _))

/-- The template mass bound: `|∫C_a − 4πg| ≤ 4πgν`. -/
theorem abs_mass_C_sub_le (hh : cc.Hyp g β ν) (a : ι) :
    |mass (cc.C a) - 4 * Real.pi * g| ≤ ν * (4 * Real.pi * g) := by
  have ht := (hh.template a).abs_mass_sub_le
  rwa [mass_rescale (hh.t_pos a)] at ht

theorem mass_bs_C (n : ℤ) (a : ι) :
    mass ((cc.bandSites g n).bs ((cc.bandSites g n).C a)) = mass (cc.C a) :=
  (cc.bandSites g n).mass_bs (Real.exp_pos _) _

theorem mass_bs_C_le (hh : cc.Hyp g β ν) (hg : 0 < g) (hν : ν ≤ 1 / 2) (n : ℤ) (a : ι) :
    mass ((cc.bandSites g n).bs ((cc.bandSites g n).C a)) ≤ 6 * Real.pi * g := by
  rw [mass_bs_C]
  have h := (abs_le.1 (cc.abs_mass_C_sub_le hh a)).2
  have hpg : 0 < Real.pi * g := mul_pos Real.pi_pos hg
  nlinarith

theorem le_mass_bs_C (hh : cc.Hyp g β ν) (hg : 0 < g) (hν : ν ≤ 1 / 2) (n : ℤ) (a : ι) :
    2 * Real.pi * g ≤ mass ((cc.bandSites g n).bs ((cc.bandSites g n).C a)) := by
  rw [mass_bs_C]
  have h := (abs_le.1 (cc.abs_mass_C_sub_le hh a)).1
  have hpg : 0 < Real.pi * g := mul_pos Real.pi_pos hg
  nlinarith

theorem integrable_bs_C (hh : cc.Hyp g β ν) (hg : 0 < g) (hν : ν ≤ 1 / 2) (n : ℤ) (a : ι) :
    Integrable ((cc.bandSites g n).bs ((cc.bandSites g n).C a)) :=
  integrable_of_mass_ne_zero
    (lt_of_lt_of_le (by positivity) (cc.le_mass_bs_C hh hg hν n a)).ne'

end CompactConfig

end LTSmallExp.Comparison
