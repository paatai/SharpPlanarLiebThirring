import LTSmallExp.Variation.LocalProblem
import LTSmallExp.Variation.BSOperator
import LTSmallExp.Variation.MomentPrice
import LTSmallExp.Foundations.Ekeland
import LTSmallExp.Comparison.Fields.OneSiteGaps
import LTFixedRank.Selection.Cells.ShellRemoval

/-!
# The variational reduction (paper, lines 989–1003)

Let `ℬ_L` (`L : Λ`, an auxiliary list) be functionals on potentials with `ℬ_L(0) = 0`, `ℬ_L - 𝒫`
`β`-Lipschitz in `𝒟` with `β < 1`, and `ℬ_{dil_k L}(Z_k) = k^{-r} ℬ_L(Z)` for the dilation
`Z_k = rescale k 0 Z` (joint dilation with the list). If `λ = sup M_n/ℬ_L` over lists and
potentials, then for every `ζ > 0` there are a list `L` and an admissible `Z` such that
`C_*(Y) = λℬ_L(Y) + ζ𝒟(Y, Z)` satisfies (vp) with tolerance `max(λβ + ζ, 1 - λ)`
(`reduction`; `reduction_of_lt` takes `λ` as the supremum).

* `PotSpace g`: the potentials with the distance `𝒟`, a complete pseudometric space. `𝒟` is the
  `L¹` distance of the price densities `L₁ Y^p`, and `Y ↦ L₁ Y^p` maps onto the closed cone of
  nonnegative elements of `L¹` (paper, line 995: "the complete metric `𝒟`").
* `moment_usc`: `M_n` is upper semicontinuous in `𝒟` for finite `n` (paper, line 996:
  "Continuity follows from (BS) in the linear representation"): by the Birman–Schwinger
  principle, monotonicity and Weyl's inequality for the eigenvalues of `B_Y(k)`, and
  `‖B_D(k)‖ ≤ (𝒫(D)/k^r)^{1/p}` for `D = (Y - X)_+`, with `𝒫(D) ≤ 𝒟(Y, X)`.
* `pole_pos`: an admissible potential binds, `k₁(Z) > 0`.
* `momentSum_top_le_of_moment_le`: the passage from `M_n` to `M_∞` (paper, line 987).

Comparison with the paper. The paper normalizes a maximizing sequence to `k₁ = 1`, so that its
price is `O(n)` and `I = λℬ - M_n → 0`, and keeps `1/2 ≤ k₁(Z) ≤ 2` by a chord bound
(lines 993–1003). Neither is needed: Ekeland's principle is applied to `I` on `PotSpace g` at a
potential `V` with `I(V) ≤ (ζ/4) ℬ_L(V)`, so that `𝒟(Z, V) ≤ ℬ_L(V)/4 < 𝒫(V)/2` and `Z` is
admissible; every term of `I(Z) ≤ I(Y) + ζ𝒟(Y, Z)` scales by `k^{-r}` under the dilation by
`k = k₁(Z) > 0`, which gives (vp) for the dilated potential and list.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L1 rescale bsMul momentum eig)
open LTFixedRank.Exps (p r p_pos r_pos one_lt_p)

variable {g : ℝ}

/-! ### Dilations and potentials -/

theorem rescale_rescale_inv {k : ℝ} (hk : 0 < k) (W : Plane → ℝ) :
    rescale k 0 (rescale k⁻¹ 0 W) = W := by
  ext x
  simp only [rescale, zero_add, inv_inv, smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hk.ne', one_pow, one_mul]

theorem isPot_rescale (hg : 0 < g) {X : Plane → ℝ} (hX : IsPot g X) {t : ℝ} (ht : 0 < t)
    (x : Plane) : IsPot g (rescale t x X) := by
  by_cases h0 : X =ᵐ[volume] 0
  · have hm : Measurable (rescale t x X) := measurable_const.mul
      (hX.measurable.comp ((measurable_const_add x).comp (measurable_const_smul t⁻¹)))
    exact ⟨hm, fun y => mul_nonneg (by positivity) (hX.nonneg _),
      MemLp.zero.ae_eq (LTFixedRank.Cells.rescale_ae_zero ht x hX.measurable hX.nonneg h0).symm⟩
  · exact (admissible_rescale hg ht x (hX.admissible h0)).isPot

/-- In units of momentum `t` the distance `𝒟` is multiplied by `t^{-r}`. -/
theorem priceDist_rescale {t : ℝ} (ht : 0 < t) (x : Plane) {X Y : Plane → ℝ}
    (hX0 : ∀ y, 0 ≤ X y) (hY0 : ∀ y, 0 ≤ Y y) :
    priceDist g (rescale t x X) (rescale t x Y) = t ^ (-r g) * priceDist g X Y := by
  unfold priceDist
  have e : ∀ y, |rescale t x X y ^ p g - rescale t x Y y ^ p g| =
      (t⁻¹ ^ 2) ^ p g * (fun z => |X z ^ p g - Y z ^ p g|) (x + t⁻¹ • y) := fun y => by
    simp only [rescale]
    rw [Real.mul_rpow (by positivity) (hX0 _), Real.mul_rpow (by positivity) (hY0 _), ← mul_sub,
      abs_mul, abs_of_nonneg (by positivity)]
  simp only [e]
  rw [integral_const_mul,
    LTFixedRank.Cells.integral_comp_affine ht x (fun z => |X z ^ p g - Y z ^ p g|)]
  have h1 : (t⁻¹ ^ 2) ^ p g * t ^ 2 = t ^ (-r g) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.inv_rpow ht.le,
      ← Real.rpow_neg ht.le, ← Real.rpow_natCast t 2, ← Real.rpow_add ht]
    congr 1
    simp only [LTFixedRank.Exps.p, LTFixedRank.Exps.r]; push_cast; ring
  rw [← h1]; ring

/-- In units of momentum `t` the finite moments are multiplied by `t^{-r}`. -/
theorem moment_rescale (hg : 0 < g) {t : ℝ} (ht : 0 < t) (x : Plane) (n : ℕ∞)
    (X : Plane → ℝ) : moment n g (rescale t x X) = t ^ (-r g) * moment n g X := by
  rw [moment, momentSum_rescale hg ht x, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    moment]

theorem price_eq_zero_of_ae (hg : 0 < g) {X : Plane → ℝ} (h0 : X =ᵐ[volume] 0) :
    price g X = 0 := by
  rw [price_eq]
  have : ∫ x, X x ^ p g = 0 := by
    rw [integral_congr_ae (h0.mono fun x hx => by
      simp only [hx, Pi.zero_apply, Real.zero_rpow (p_pos hg).ne'] : _ =ᵐ[volume] fun _ => (0 : ℝ))]
    exact integral_zero _ _
  rw [this, mul_zero]

theorem priceDist_eq_price_of_ae (hg : 0 < g) {X Y : Plane → ℝ} (hY0 : ∀ y, 0 ≤ Y y)
    (h0 : X =ᵐ[volume] 0) : priceDist g Y X = price g Y := by
  rw [priceDist, price_eq]
  congr 1
  refine integral_congr_ae (h0.mono fun x hx => ?_)
  simp only [hx, Pi.zero_apply, Real.zero_rpow (p_pos hg).ne', sub_zero]
  exact abs_of_nonneg (Real.rpow_nonneg (hY0 x) _)

theorem priceDist_zero_right (hg : 0 < g) {Y : Plane → ℝ} (hY0 : ∀ y, 0 ≤ Y y) :
    priceDist g Y 0 = price g Y :=
  priceDist_eq_price_of_ae hg hY0 (ae_eq_refl _)

/-! ### The complete pseudometric space of potentials -/

/-- The potentials with the distance `𝒟`. -/
def PotSpace (g : ℝ) : Type := {X : Plane → ℝ // IsPot g X}

namespace PotSpace

/-- A potential as a point of `PotSpace g`. -/
def mk {X : Plane → ℝ} (hX : IsPot g X) : PotSpace g := ⟨X, hX⟩

instance : Nonempty (PotSpace g) := ⟨mk isPot_zero⟩

variable [Fact (0 < g)]

theorem integrable_density (X : PotSpace g) : Integrable fun x => L1 g * X.1 x ^ p g :=
  (integrable_rpow_p Fact.out X.2.nonneg X.2.memLp).const_mul _

/-- The price density `L₁ X^p` as an element of `L¹`. -/
def toL1 (X : PotSpace g) : Lp ℝ 1 (volume : Measure Plane) :=
  (integrable_density X).toL1 _

instance : PseudoMetricSpace (PotSpace g) := PseudoMetricSpace.induced toL1 inferInstance

theorem dist_eq (X Y : PotSpace g) : dist X Y = priceDist g X.1 Y.1 := by
  change dist (toL1 X) (toL1 Y) = _
  rw [dist_eq_norm, toL1, toL1, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm, priceDist,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (L1_nonneg g)]

variable [Fact (g ≤ 1)]

theorem range_toL1 : Set.range (toL1 : PotSpace g → Lp ℝ 1 (volume : Measure Plane)) =
    {u | 0 ≤ u} := by
  have hg : 0 < g := Fact.out
  have hL : 0 < L1 g := L1_pos hg Fact.out
  ext u
  constructor
  · rintro ⟨X, rfl⟩
    show 0 ≤ toL1 X
    rw [← Lp.coeFn_nonneg]
    filter_upwards [Integrable.coeFn_toL1 (integrable_density X)] with x hx
    simp only [toL1, hx, Pi.zero_apply]
    exact mul_nonneg hL.le (Real.rpow_nonneg (X.2.nonneg x) _)
  · intro hu
    set f : Plane → ℝ := fun x => (max (u x) 0 / L1 g) ^ (1 / p g) with hf
    have hfm : Measurable f :=
      (((Lp.stronglyMeasurable u).measurable.max measurable_const).div_const _).pow_const _
    have hq0 : ∀ x, 0 ≤ max (u x) 0 / L1 g := fun x => div_nonneg (le_max_right _ _) hL.le
    have hf0 : ∀ x, 0 ≤ f x := fun x => Real.rpow_nonneg (hq0 x) _
    have hfp : ∀ x, f x ^ p g = max (u x) 0 / L1 g := fun x => by
      rw [hf, ← Real.rpow_mul (hq0 x), one_div_mul_cancel (p_pos hg).ne', Real.rpow_one]
    have hui : Integrable fun x => max (u x) 0 / L1 g :=
      (L1.integrable_coeFn u).pos_part.div_const _
    have hfL : MemLp f (ENNReal.ofReal (1 + g)) := by
      rw [← integrable_norm_rpow_iff hfm.aestronglyMeasurable (by simp; linarith)
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith)]
      refine hui.congr (Eventually.of_forall fun x => ?_)
      simp only [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
      exact (hfp x).symm
    refine ⟨⟨f, hfm, hf0, hfL⟩, Lp.ext ?_⟩
    filter_upwards [Integrable.coeFn_toL1
      (integrable_density (Subtype.mk f ⟨hfm, hf0, hfL⟩ : PotSpace g)),
      (Lp.coeFn_nonneg u).2 hu] with x hx hx0
    refine hx.trans ?_
    rw [Pi.zero_apply] at hx0
    rw [hfp, max_eq_left hx0, mul_div_cancel₀ _ hL.ne']

instance : CompleteSpace (PotSpace g) := by
  have hiso : Isometry (toL1 : PotSpace g → Lp ℝ 1 (volume : Measure Plane)) :=
    Isometry.of_dist_eq fun _ _ => rfl
  rw [completeSpace_iff_isComplete_range hiso.isUniformInducing, range_toL1]
  exact (isClosed_Ici (a := (0 : Lp ℝ 1 (volume : Measure Plane)))).isComplete

end PotSpace

/-! ### Upper semicontinuity of the finite moments -/

theorem momentum_eq_zero_of_ae {X : Plane → ℝ} (h0 : X =ᵐ[volume] 0) {j : ℕ} (hj : 1 ≤ j) :
    momentum X j = 0 := by
  have h := momentum_sq X j
  have hk : kSq X j = 0 := LTFixedRank.kSq_eq_zero_of_ae_zero h0 hj
  rw [hk, ENNReal.toReal_zero] at h
  exact (pow_eq_zero_iff two_ne_zero).1 h

/-- `M_N(X) = Σ_{j ≤ N} k_j(X)^r` for every potential. -/
theorem moment_coe_eq_sum' (hg : 0 < g) {X : Plane → ℝ} (hX : IsPot g X) (N : ℕ) :
    moment N g X = ∑ j ∈ Finset.range N, momentum X (j + 1) ^ r g := by
  by_cases h0 : X =ᵐ[volume] 0
  · rw [moment, momentSum_eq_zero_of_ae hg h0, ENNReal.toReal_zero]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    rw [momentum_eq_zero_of_ae h0 (by omega), Real.zero_rpow (r_pos hg).ne']
  · exact moment_coe_eq_sum hg (hX.admissible h0) N

/-- `𝒫((Y - X)_+) ≤ 𝒟(Y, X)`, by `a^p + b^p ≤ (a + b)^p`. -/
theorem price_posPart_le (hg : 0 < g) {X Y : Plane → ℝ} (hX : IsPot g X) (hY : IsPot g Y) :
    price g (fun x => max (Y x - X x) 0) ≤ priceDist g Y X := by
  have hDm : Measurable fun x => max (Y x - X x) 0 :=
    (hY.measurable.sub hX.measurable).max measurable_const
  have hD : IsPot g fun x => max (Y x - X x) 0 :=
    hY.of_le hDm (fun x => le_max_right _ _)
      (fun x => max_le (by linarith [hX.nonneg x]) (hY.nonneg x))
  have hXi := integrable_rpow_p hg hX.nonneg hX.memLp
  have hYi := integrable_rpow_p hg hY.nonneg hY.memLp
  rw [price_eq, priceDist]
  refine mul_le_mul_of_nonneg_left (integral_mono (integrable_rpow_p hg hD.nonneg hD.memLp)
    (hYi.sub hXi).abs fun x => ?_) (L1_nonneg g)
  have hX0 := hX.nonneg x
  have hXp := Real.rpow_nonneg hX0 (p g)
  by_cases h : Y x ≤ X x
  · simp only [max_eq_right (sub_nonpos.2 h), Real.zero_rpow (p_pos hg).ne']
    exact abs_nonneg _
  · push Not at h
    simp only [max_eq_left (sub_nonneg.2 h.le)]
    have h1 := Real.add_rpow_le_rpow_add (sub_nonneg.2 h.le) hX0 (one_lt_p hg).le
    have h2 := Real.rpow_nonneg (sub_nonneg.2 h.le) (p g)
    rw [sub_add_cancel] at h1
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- Upper semicontinuity of one momentum in `𝒟`: `k_j(Y)^r < k_j(X)^r + η` for `Y` close to `X`. -/
theorem momentum_rpow_usc (hg : 0 < g) {X : Plane → ℝ} (hX : IsPot g X) {j : ℕ} (hj : 1 ≤ j)
    {η : ℝ} (hη : 0 < η) : ∃ δ > 0, ∀ Y : Plane → ℝ, IsPot g Y → priceDist g Y X < δ →
      momentum Y j ^ r g < momentum X j ^ r g + η := by
  have hr := r_pos hg
  have hp := p_pos hg
  have hXr : 0 ≤ momentum X j ^ r g := Real.rpow_nonneg (momentum_nonneg _ _) _
  by_cases hX0 : X =ᵐ[volume] 0
  · refine ⟨η, hη, fun Y hY hYX => ?_⟩
    rw [priceDist_eq_price_of_ae hg hY.nonneg hX0] at hYX
    by_cases hY0 : Y =ᵐ[volume] 0
    · rw [momentum_eq_zero_of_ae hY0 hj, Real.zero_rpow hr.ne']
      linarith
    · have hYa := hY.admissible hY0
      have h1 := Real.rpow_le_rpow (momentum_nonneg _ _) (momentum_le_pole hg hYa hj) hr.le
      linarith [pole_rpow_le_price hg hYa]
  have hXa := hX.admissible hX0
  -- the momentum `k > k_j(X)` with `k^r = k_j(X)^r + η`
  set k := (momentum X j ^ r g + η) ^ (1 / r g) with hk
  have hk0 : 0 < k := Real.rpow_pos_of_pos (by positivity) _
  have hkr : k ^ r g = momentum X j ^ r g + η := by
    rw [hk, ← Real.rpow_mul (by positivity), one_div_mul_cancel hr.ne', Real.rpow_one]
  have hmk : momentum X j < k := by
    have : momentum X j ^ r g < k ^ r g := by rw [hkr]; linarith
    exact (Real.rpow_lt_rpow_iff (momentum_nonneg _ _) hk0.le hr).1 this
  have he : eig (bsMul X k) j < 1 := by
    by_contra h
    push Not at h
    exact absurd ((le_momentum_iff hg hXa hk0 hj).2 h) (not_le.2 hmk)
  set gap := 1 - eig (bsMul X k) j
  have hgap : 0 < gap := sub_pos.2 he
  refine ⟨gap ^ p g * k ^ r g, by positivity, fun Y hY hYX => ?_⟩
  by_cases hY0 : Y =ᵐ[volume] 0
  · rw [momentum_eq_zero_of_ae hY0 hj, Real.zero_rpow hr.ne']
    linarith
  have hYa := hY.admissible hY0
  set D : Plane → ℝ := fun x => max (Y x - X x) 0 with hDdef
  have hDm : Measurable D := (hY.measurable.sub hX.measurable).max measurable_const
  have hD : IsPot g D := hY.of_le hDm (fun x => le_max_right _ _)
    (fun x => max_le (by linarith [hX.nonneg x]) (hY.nonneg x))
  have hXD : Admissible g (fun x => X x + D x) := by
    refine ⟨hX.measurable.add hDm, fun x => add_nonneg (hX.nonneg x) (hD.nonneg x),
      hX.memLp.add hD.memLp, fun h => hX0 ?_⟩
    filter_upwards [h] with x hx
    have h1 := hX.nonneg x
    have h2 := hD.nonneg x
    simp only [Pi.zero_apply] at hx ⊢
    linarith
  have h1 : eig (bsMul Y k) j ≤ eig (bsMul (fun x => X x + D x) k) j :=
    LTFixedRank.eig_bsMul_mono hg hXD hY.memLp hY.nonneg
      (fun x => sub_le_iff_le_add'.1 (le_max_left (Y x - X x) 0)) hk0 j
  have h2 := LTFixedRank.Cells.eig_bsMul_add_le hg hX.measurable hX.nonneg hX.memLp hDm hD.nonneg
    hD.memLp hk0 hj
  have h3 := norm_bsMul_le_price hg hDm hD.nonneg hD.memLp hk0
  have h4 : price g D ≤ priceDist g Y X := price_posPart_le hg hX hY
  have h5 : (price g D / k ^ r g) ^ (1 / p g) < gap := by
    have hlt : price g D / k ^ r g < gap ^ p g := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    calc (price g D / k ^ r g) ^ (1 / p g) < (gap ^ p g) ^ (1 / p g) :=
          Real.rpow_lt_rpow (div_nonneg (price_nonneg hD.nonneg) (by positivity)) hlt
            (by positivity)
      _ = gap := by rw [← Real.rpow_mul hgap.le, mul_one_div_cancel hp.ne', Real.rpow_one]
  have h6 : eig (bsMul Y k) j < 1 := by linarith
  have h7 : momentum Y j < k := by
    by_contra h
    push Not at h
    exact absurd ((le_momentum_iff hg hYa hk0 hj).1 h) (not_le.2 h6)
  rw [← hkr]
  exact Real.rpow_lt_rpow (momentum_nonneg _ _) h7 hr

/-- **Upper semicontinuity of `M_n` in `𝒟`** (`n` finite; paper, line 996). -/
theorem moment_usc (hg : 0 < g) (n : ℕ) {X : Plane → ℝ} (hX : IsPot g X) {η : ℝ}
    (hη : 0 < η) : ∃ δ > 0, ∀ Y : Plane → ℝ, IsPot g Y → priceDist g Y X < δ →
      moment n g Y < moment n g X + η := by
  set η' := η / (n + 1) with hη'def
  have hη' : 0 < η' := by positivity
  choose δ hδ hδY using fun j : ℕ => momentum_rpow_usc hg hX (Nat.le_add_left 1 j) hη'
  set S : Finset ℝ := insert 1 ((Finset.range n).image δ)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hS, ?_, fun Y hY hYX => ?_⟩
  · obtain h | h := Finset.mem_insert.1 (Finset.min'_mem S hS)
    · rw [h]; exact one_pos
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
      rw [← hj]; exact hδ j
  have hle : ∀ j ∈ Finset.range n, S.min' hS ≤ δ j := fun j hj =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj))
  have hsum : moment n g Y ≤ ∑ j ∈ Finset.range n, (momentum X (j + 1) ^ r g + η') := by
    rw [moment_coe_eq_sum' hg hY]
    exact Finset.sum_le_sum fun j hj => (hδY j Y hY (hYX.trans_le (hle j hj))).le
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← moment_coe_eq_sum' hg hX] at hsum
  have : (n : ℝ) * η' < η := by
    rw [hη'def, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-! ### Binding -/

/-- An admissible potential binds: `k₁(Z) > 0`. A bounded compactly supported piece `W ≤ Z` of
positive mass has `‖B_W(κ)‖ > 1` for small `κ` (the logarithmic divergence of `K₀`). -/
theorem pole_pos (hg : 0 < g) {Z : Plane → ℝ} (hZ : Admissible g Z) : 0 < pole Z := by
  have hZp := hZ.isPot
  obtain ⟨R, hR⟩ : ∃ R : ℕ, 0 < volume (Function.support Z ∩ closedBall (0 : Plane) R) := by
    by_contra h
    push Not at h
    refine hZ.2.2.2 ?_
    have hU : Function.support Z ⊆ ⋃ R : ℕ, Function.support Z ∩ closedBall (0 : Plane) R := by
      intro y hy
      obtain ⟨R, hR⟩ := exists_nat_ge ‖y‖
      exact Set.mem_iUnion.2 ⟨R, hy, mem_closedBall_zero_iff.2 hR⟩
    have h0 : volume (Function.support Z) = 0 :=
      measure_mono_null hU (measure_iUnion_null fun R => nonpos_iff_eq_zero.1 (h R))
    exact ae_iff.2 (by simpa [Function.support] using h0)
  set ρ : ℝ := R + 1 with hρdef
  have hρ : 0 < ρ := by positivity
  set W : Plane → ℝ := (closedBall (0 : Plane) ρ).indicator fun y => min (Z y) 1 with hWdef
  have hmin0 : ∀ y, 0 ≤ min (Z y) 1 := fun y => le_min (hZp.nonneg y) zero_le_one
  have hWm : Measurable W :=
    (hZp.measurable.min measurable_const).indicator measurableSet_closedBall
  have hW0 : ∀ y, 0 ≤ W y := fun y => Set.indicator_nonneg (fun y _ => hmin0 y) y
  have hWZ : ∀ y, W y ≤ Z y := fun y => by
    by_cases hy : y ∈ closedBall (0 : Plane) ρ
    · rw [hWdef, Set.indicator_of_mem hy]; exact min_le_left _ _
    · rw [hWdef, Set.indicator_of_notMem hy]; exact hZp.nonneg y
  have hW : IsPot g W := hZp.of_le hWm hW0 hWZ
  have hWi : Integrable W := by
    refine (Measure.integrableOn_of_bounded (M := 1) measure_closedBall_lt_top.ne
      (hZp.measurable.min measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)).integrable_indicator measurableSet_closedBall
    rw [Real.norm_of_nonneg (hmin0 y)]
    exact min_le_right _ _
  have hsupp : Function.support W ⊆ closedBall 0 ρ := Set.support_indicator_subset
  have hm : 0 < mass W := by
    rw [mass, integral_pos_iff_support_of_nonneg (fun y => hW0 y) hWi]
    refine hR.trans_le (measure_mono fun y hy => ?_)
    obtain ⟨hy1, hy2⟩ := hy
    have hyρ : y ∈ closedBall (0 : Plane) ρ :=
      closedBall_subset_closedBall (by rw [hρdef]; linarith) hy2
    rw [Function.mem_support] at hy1 ⊢
    rw [hWdef, Set.indicator_of_mem hyρ]
    exact (lt_min (lt_of_le_of_ne (hZp.nonneg y) (Ne.symm hy1)) one_pos).ne'
  obtain ⟨κ, hκ, h1⟩ := Comparison.OneSiteGaps.exists_one_lt_norm_bsMul hg hW hWi hρ hsupp hm
  have h2 := norm_bsMul_mono hg hW hZp hWZ hκ
  exact hκ.trans ((lt_pole_iff hg hZ hκ).2 (h1.trans_le h2))

/-! ### The reduction -/

/-- `|ℬ(X) - 𝒫(X)| ≤ β𝒫(X)` for a functional with `ℬ(0) = 0` and `ℬ - 𝒫` `β`-Lipschitz. -/
theorem abs_sub_price_le (hg : 0 < g) {ℬ : (Plane → ℝ) → ℝ} {β : ℝ}
    (hlip : ∀ Y₁ Y₂ : Plane → ℝ, IsPot g Y₁ → IsPot g Y₂ →
      |(ℬ Y₁ - price g Y₁) - (ℬ Y₂ - price g Y₂)| ≤ β * priceDist g Y₁ Y₂)
    (h0 : ℬ 0 = 0) {X : Plane → ℝ} (hX : IsPot g X) : |ℬ X - price g X| ≤ β * price g X := by
  have h := hlip X 0 hX isPot_zero
  rwa [h0, price_eq_zero_of_ae hg (ae_eq_refl _), priceDist_zero_right hg hX.nonneg, sub_zero,
    sub_zero] at h

/-- `ℬ` is `(1 + β)`-Lipschitz in `𝒟`. -/
theorem abs_sub_le_of_lip (hg : 0 < g) {ℬ : (Plane → ℝ) → ℝ} {β : ℝ}
    (hlip : ∀ Y₁ Y₂ : Plane → ℝ, IsPot g Y₁ → IsPot g Y₂ →
      |(ℬ Y₁ - price g Y₁) - (ℬ Y₂ - price g Y₂)| ≤ β * priceDist g Y₁ Y₂)
    {Y₁ Y₂ : Plane → ℝ} (h1 : IsPot g Y₁) (h2 : IsPot g Y₂) :
    |ℬ Y₁ - ℬ Y₂| ≤ (1 + β) * priceDist g Y₁ Y₂ := by
  have e1 := hlip Y₁ Y₂ h1 h2
  have e2 := abs_price_sub_le_priceDist hg h1.nonneg h1.memLp h2.nonneg h2.memLp
  calc |ℬ Y₁ - ℬ Y₂|
      = |((ℬ Y₁ - price g Y₁) - (ℬ Y₂ - price g Y₂)) + (price g Y₁ - price g Y₂)| := by
        ring_nf
    _ ≤ |(ℬ Y₁ - price g Y₁) - (ℬ Y₂ - price g Y₂)| + |price g Y₁ - price g Y₂| := abs_add_le _ _
    _ ≤ β * priceDist g Y₁ Y₂ + priceDist g Y₁ Y₂ := add_le_add e1 e2
    _ = (1 + β) * priceDist g Y₁ Y₂ := by ring

/-- **The variational reduction** (paper, lines 989–1003), with `λ` given by its two defining
properties: `M_n ≤ λℬ_L` for all lists and potentials, and `(λ - δ)ℬ_L(X) ≤ M_n(X)` for some
list and admissible `X`, for every `δ > 0`. -/
theorem reduction (hg : 0 < g) (hg1 : g ≤ 1) (n : ℕ) {Λ : Type*} (dil : ℝ → Λ → Λ)
    (ℬ : Λ → (Plane → ℝ) → ℝ) {β lam ζ : ℝ} (hζ : 0 < ζ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hcov : ∀ k : ℝ, 0 < k → ∀ (L : Λ) (X : Plane → ℝ), IsPot g X →
      ℬ (dil k L) (rescale k 0 X) = k ^ (-r g) * ℬ L X)
    (hlip : ∀ (L : Λ) (Y₁ Y₂ : Plane → ℝ), IsPot g Y₁ → IsPot g Y₂ →
      |(ℬ L Y₁ - price g Y₁) - (ℬ L Y₂ - price g Y₂)| ≤ β * priceDist g Y₁ Y₂)
    (h0 : ∀ L, ℬ L 0 = 0)
    (hup : ∀ (L : Λ) (X : Plane → ℝ), IsPot g X → moment n g X ≤ lam * ℬ L X)
    (hsup : ∀ δ > 0, ∃ (L : Λ) (X : Plane → ℝ), Admissible g X ∧
      (lam - δ) * ℬ L X ≤ moment n g X) :
    ∃ (L : Λ) (Z : Plane → ℝ), LocalProblem g n
      (fun Y => lam * ℬ L Y + ζ * priceDist g Y Z) lam (max (lam * β + ζ) (1 - lam)) Z := by
  have : Fact (0 < g) := ⟨hg⟩
  have : Fact (g ≤ 1) := ⟨hg1⟩
  have hB : ∀ L X, IsPot g X → |ℬ L X - price g X| ≤ β * price g X := fun L X hX =>
    abs_sub_price_le hg (hlip L) (h0 L) hX
  have hBlip : ∀ L Y₁ Y₂, IsPot g Y₁ → IsPot g Y₂ →
      |ℬ L Y₁ - ℬ L Y₂| ≤ (1 + β) * priceDist g Y₁ Y₂ := fun L Y₁ Y₂ h1 h2 =>
    abs_sub_le_of_lip hg (hlip L) h1 h2
  have hBpos : ∀ L X, Admissible g X → 0 < ℬ L X := fun L X hX => by
    have h1 := (abs_le.1 (hB L X hX.isPot)).1
    have h2 := price_pos hg hg1 hX
    nlinarith
  -- `λ ≥ 0`
  have hlam : 0 ≤ lam := by
    obtain ⟨L, X, hX, -⟩ := hsup 1 one_pos
    have h1 := hup L X hX.isPot
    have h2 := hBpos L X hX
    by_contra hneg
    push Not at hneg
    linarith [mul_neg_of_neg_of_pos hneg h2, moment_nonneg (n : ℕ∞) g X]
  -- a near-maximizer `V`
  obtain ⟨L, V, hV, hVsup⟩ := hsup (ζ / 4) (by positivity)
  have hPV := price_pos hg hg1 hV
  have hBV := abs_le.1 (hB L V hV.isPot)
  have hBV0 := hBpos L V hV
  -- Ekeland's principle for `I = λℬ_L - M_n` on the potentials
  set f : PotSpace g → ℝ := fun X => lam * ℬ L X.1 - moment n g X.1 with hfdef
  have hf0 : ∀ X, 0 ≤ f X := fun X => sub_nonneg.2 (hup L X.1 X.2)
  have hlsc : LowerSemicontinuous f := by
    intro X y hy
    have hfX : f X = lam * ℬ L X.1 - moment n g X.1 := rfl
    obtain ⟨δ₁, hδ₁, hM⟩ := moment_usc hg n X.2 (η := (f X - y) / 2) (by linarith)
    set c := (f X - y) / (4 * (lam + 1) * (1 + β)) with hcdef
    have hc : 0 < c := div_pos (by linarith) (by positivity)
    filter_upwards [Metric.ball_mem_nhds X (lt_min hδ₁ hc)] with X' hX'
    rw [Metric.mem_ball, PotSpace.dist_eq] at hX'
    have hD0 := priceDist_nonneg g X'.1 X.1
    have h1 := hM X'.1 X'.2 (hX'.trans_le (min_le_left _ _))
    have h2 := (abs_le.1 (hBlip L X'.1 X.1 X'.2 X.2)).1
    have h3 : priceDist g X'.1 X.1 ≤ c := hX'.le.trans (min_le_right _ _)
    have h4 : lam * ((1 + β) * priceDist g X'.1 X.1) ≤ (f X - y) / 4 := by
      calc lam * ((1 + β) * priceDist g X'.1 X.1)
          ≤ (lam + 1) * ((1 + β) * c) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left h3 (by linarith))
              (mul_nonneg (by linarith) hD0) (by linarith)
        _ = (f X - y) / 4 := by
            rw [hcdef]
            field_simp
    have h5 : lam * (ℬ L X.1 - ℬ L X'.1) ≤ lam * ((1 + β) * priceDist g X'.1 X.1) :=
      mul_le_mul_of_nonneg_left (by linarith) hlam
    show y < lam * ℬ L X'.1 - moment n g X'.1
    linarith
  have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨X, rfl⟩; exact hf0 X⟩
  have hε₀ : 0 < ζ / 4 * ℬ L V := by positivity
  have hx₀ : f (PotSpace.mk hV.isPot) ≤ (⨅ X, f X) + ζ / 4 * ℬ L V := by
    have : 0 ≤ ⨅ X, f X := le_ciInf hf0
    show lam * ℬ L V - moment n g V ≤ _
    nlinarith
  obtain ⟨z, -, hzd, hzmin⟩ := ekeland hlsc hbdd hε₀ hζ hx₀
  rw [PotSpace.dist_eq] at hzd
  have hZ : IsPot g z.1 := z.2
  set Z := z.1 with hZdef
  change priceDist g Z V ≤ ζ / 4 * ℬ L V / ζ at hzd
  -- `Z` is admissible: `𝒟(Z, V) ≤ ℬ_L(V)/4 < 𝒫(V)/2`
  have hZa : Admissible g Z := by
    refine hZ.admissible fun hZ0 => ?_
    have h1 := abs_price_sub_le_priceDist hg hZ.nonneg hZ.memLp hV.isPot.nonneg hV.isPot.memLp
    rw [price_eq_zero_of_ae hg hZ0, zero_sub, abs_neg, abs_of_pos hPV] at h1
    have h2 : ζ / 4 * ℬ L V / ζ = ℬ L V / 4 := by field_simp
    rw [h2] at hzd
    nlinarith
  -- dilation by the pole
  set k := pole Z with hkdef
  have hk : 0 < k := pole_pos hg hZa
  have hkr : 0 < k ^ (-r g) := Real.rpow_pos_of_pos hk _
  refine ⟨dil k L, rescale k 0 Z, ?_⟩
  set Z' := rescale k 0 Z with hZ'def
  have hZ'p : IsPot g Z' := isPot_rescale hg hZ hk 0
  refine ⟨admissible_rescale hg hk 0 hZa, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hZ'def, pole_rescale hk, ← hkdef, inv_mul_cancel₀ hk.ne']
  · intro Y hY
    set Y₀ := rescale k⁻¹ 0 Y with hY₀def
    have hY₀ : IsPot g Y₀ := isPot_rescale hg hY (inv_pos.2 hk) 0
    have hYeq : rescale k 0 Y₀ = Y := rescale_rescale_inv hk Y
    have hmin := hzmin (PotSpace.mk hY₀)
    rw [PotSpace.dist_eq] at hmin
    change lam * ℬ L Z - moment n g Z ≤ lam * ℬ L Y₀ - moment n g Y₀ + ζ * priceDist g Y₀ Z
      at hmin
    have e1 : ℬ (dil k L) Y = k ^ (-r g) * ℬ L Y₀ := by rw [← hcov k hk L Y₀ hY₀, hYeq]
    have e2 : ℬ (dil k L) Z' = k ^ (-r g) * ℬ L Z := hcov k hk L Z hZ
    have e3 : priceDist g Y Z' = k ^ (-r g) * priceDist g Y₀ Z := by
      rw [← hYeq, hZ'def, priceDist_rescale hk 0 hY₀.nonneg hZ.nonneg]
    have e4 : moment n g Y = k ^ (-r g) * moment n g Y₀ := by
      rw [← hYeq, moment_rescale hg hk]
    have e5 : moment n g Z' = k ^ (-r g) * moment n g Z := moment_rescale hg hk 0 n Z
    simp only [priceDist_self, mul_zero, add_zero]
    rw [e1, e2, e3, e4, e5]
    have := mul_le_mul_of_nonneg_left hmin hkr.le
    nlinarith
  · intro Y₁ Y₂ h1 h2
    have e1 := hlip (dil k L) Y₁ Y₂ h1 h2
    have e2 : |priceDist g Y₁ Z' - priceDist g Y₂ Z'| ≤ priceDist g Y₁ Y₂ := by
      rw [abs_le]
      have t1 := priceDist_triangle hg h1.nonneg h1.memLp h2.nonneg h2.memLp hZ'p.nonneg
        hZ'p.memLp
      have t2 := priceDist_triangle hg h2.nonneg h2.memLp h1.nonneg h1.memLp hZ'p.nonneg
        hZ'p.memLp
      rw [priceDist_comm g Y₂ Y₁] at t2
      constructor <;> linarith
    have hD0 := priceDist_nonneg g Y₁ Y₂
    calc |(lam * ℬ (dil k L) Y₁ + ζ * priceDist g Y₁ Z' - lam * price g Y₁) -
          (lam * ℬ (dil k L) Y₂ + ζ * priceDist g Y₂ Z' - lam * price g Y₂)|
        = |lam * ((ℬ (dil k L) Y₁ - price g Y₁) - (ℬ (dil k L) Y₂ - price g Y₂)) +
            ζ * (priceDist g Y₁ Z' - priceDist g Y₂ Z')| := by ring_nf
      _ ≤ |lam * ((ℬ (dil k L) Y₁ - price g Y₁) - (ℬ (dil k L) Y₂ - price g Y₂))| +
            |ζ * (priceDist g Y₁ Z' - priceDist g Y₂ Z')| := abs_add_le _ _
      _ = lam * |(ℬ (dil k L) Y₁ - price g Y₁) - (ℬ (dil k L) Y₂ - price g Y₂)| +
            ζ * |priceDist g Y₁ Z' - priceDist g Y₂ Z'| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hlam, abs_of_pos hζ]
      _ ≤ lam * (β * priceDist g Y₁ Y₂) + ζ * priceDist g Y₁ Y₂ := by gcongr
      _ = (lam * β + ζ) * priceDist g Y₁ Y₂ := by ring
      _ ≤ max (lam * β + ζ) (1 - lam) * priceDist g Y₁ Y₂ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hD0
  · exact le_max_of_le_left (by positivity)
  · linarith [le_max_right (lam * β + ζ) (1 - lam)]

/-- **The variational reduction** with `λ = sup M_n/ℬ_L`: if `M_n ≤ Cℬ_L` but not
`M_n ≤ λ₀ℬ_L`, the supremum `λ ∈ (λ₀, C]` and a local problem as in `reduction` exist. -/
theorem reduction_of_lt (hg : 0 < g) (hg1 : g ≤ 1) (n : ℕ) {Λ : Type*} (dil : ℝ → Λ → Λ)
    (ℬ : Λ → (Plane → ℝ) → ℝ) {β ζ lam₀ C : ℝ} (hζ : 0 < ζ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hcov : ∀ k : ℝ, 0 < k → ∀ (L : Λ) (X : Plane → ℝ), IsPot g X →
      ℬ (dil k L) (rescale k 0 X) = k ^ (-r g) * ℬ L X)
    (hlip : ∀ (L : Λ) (Y₁ Y₂ : Plane → ℝ), IsPot g Y₁ → IsPot g Y₂ →
      |(ℬ L Y₁ - price g Y₁) - (ℬ L Y₂ - price g Y₂)| ≤ β * priceDist g Y₁ Y₂)
    (h0 : ∀ L, ℬ L 0 = 0)
    (hC : ∀ (L : Λ) (X : Plane → ℝ), IsPot g X → moment n g X ≤ C * ℬ L X)
    (hfail : ∃ (L : Λ) (X : Plane → ℝ), IsPot g X ∧ lam₀ * ℬ L X < moment n g X) :
    ∃ lam : ℝ, lam₀ < lam ∧ lam ≤ C ∧ ∃ (L : Λ) (Z : Plane → ℝ), LocalProblem g n
      (fun Y => lam * ℬ L Y + ζ * priceDist g Y Z) lam (max (lam * β + ζ) (1 - lam)) Z := by
  have hB : ∀ L X, IsPot g X → |ℬ L X - price g X| ≤ β * price g X := fun L X hX =>
    abs_sub_price_le hg (hlip L) (h0 L) hX
  have hBpos : ∀ L X, Admissible g X → 0 < ℬ L X := fun L X hX => by
    have h1 := (abs_le.1 (hB L X hX.isPot)).1
    have h2 := price_pos hg hg1 hX
    nlinarith
  -- on potentials vanishing a.e. both sides vanish
  have hnull : ∀ L X, IsPot g X → X =ᵐ[volume] 0 → ℬ L X = 0 ∧ moment n g X = 0 := by
    intro L X hX hX0
    have h1 := hB L X hX
    rw [price_eq_zero_of_ae hg hX0, mul_zero, sub_zero, abs_nonpos_iff] at h1
    exact ⟨h1, by rw [moment, momentSum_eq_zero_of_ae hg hX0, ENNReal.toReal_zero]⟩
  set S : Set ℝ := {q | ∃ (L : Λ) (X : Plane → ℝ), Admissible g X ∧ q = moment n g X / ℬ L X}
  obtain ⟨L₀, X₀, hX₀, hfail⟩ := hfail
  have hX₀a : Admissible g X₀ := hX₀.admissible fun h => by
    obtain ⟨e1, e2⟩ := hnull L₀ X₀ hX₀ h
    rw [e1, e2, mul_zero] at hfail
    exact lt_irrefl _ hfail
  have hmem : moment n g X₀ / ℬ L₀ X₀ ∈ S := ⟨L₀, X₀, hX₀a, rfl⟩
  have hbdd : BddAbove S := ⟨C, by
    rintro _ ⟨L, X, hX, rfl⟩
    exact (div_le_iff₀ (hBpos L X hX)).2 (hC L X hX.isPot)⟩
  refine ⟨sSup S, ?_, csSup_le ⟨_, hmem⟩ ?_, reduction hg hg1 n dil ℬ hζ hβ0 hβ1 hcov hlip h0
    ?_ ?_⟩
  · exact ((lt_div_iff₀ (hBpos L₀ X₀ hX₀a)).2 hfail).trans_le (le_csSup hbdd hmem)
  · rintro _ ⟨L, X, hX, rfl⟩
    exact (div_le_iff₀ (hBpos L X hX)).2 (hC L X hX.isPot)
  · intro L X hX
    by_cases hX0 : X =ᵐ[volume] 0
    · obtain ⟨e1, e2⟩ := hnull L X hX hX0
      rw [e1, e2, mul_zero]
    · have hXa := hX.admissible hX0
      exact (div_le_iff₀ (hBpos L X hXa)).1 (le_csSup hbdd ⟨L, X, hXa, rfl⟩)
  · intro δ hδ
    obtain ⟨_, ⟨L, X, hX, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup ⟨_, hmem⟩
      (sub_lt_self (sSup S) hδ)
    exact ⟨L, X, hX, ((lt_div_iff₀ (hBpos L X hX)).1 hlt).le⟩

/-! ### Passage to `M_∞` and the bound `M_n ≤ C𝒫` -/

/-- Monotone passage from the finite moments to `M_∞` (paper, line 987). -/
theorem momentSum_top_le_of_moment_le (hg : 0 < g) {X : Plane → ℝ} (hX : IsPot g X) {c : ℝ}
    (h : ∀ n : ℕ, moment n g X ≤ c) : momentSum ⊤ g X ≤ ENNReal.ofReal c := by
  rw [momentSum_top]
  refine iSup_le fun n => ?_
  rw [← ofReal_moment (momentSum_coe_ne_top_of_isPot hg hX n)]
  exact ENNReal.ofReal_le_ofReal (h n)

/-- `M_n ≤ C𝒫` for every potential, with an absolute constant (paper, line 193). -/
theorem moment_le_price : ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ, 0 < g → g ≤ 1 → ∀ (n : ℕ∞)
    (X : Plane → ℝ), IsPot g X → moment n g X ≤ C * price g X := by
  obtain ⟨C, hC, h⟩ := momentSum_top_le_price
  refine ⟨C, hC, fun g hg hg1 n X hX => ?_⟩
  by_cases hX0 : X =ᵐ[volume] 0
  · rw [moment, momentSum_eq_zero_of_ae hg hX0, ENNReal.toReal_zero]
    exact mul_nonneg hC.le (price_nonneg hX.nonneg)
  · have h1 := (momentSum_mono g X (le_top (a := n))).trans (h g hg hg1 X (hX.admissible hX0))
    exact (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC.le (price_nonneg hX.nonneg)) h1)

end LTSmallExp.Local
