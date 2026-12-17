import LTSmallExp.Selection.Hyp.Siblings.Outer

/-!
# The siblings of a site

The siblings of a site `i` of generation `k` are the unselected candidates `j` of generation `k`
whose piece `E_j` meets `B(x_i, 2T/t_i)`, recorded as the pairs `(x_j, t_j)`. Their momenta
satisfy `J t_i/(10⁵ T) ≤ t_j ≤ e^{1/(5T)} t_i`, their centres are `J/(10⁵ t_i)`-separated and
at distance at least `min(L_i + 10, T)/t_i` from `x_i`, and on `B(x_i, 2T/t_i)` off the disks
`B(x_j, e^{-4β/γ}/t_j)` the residual is at most `R^{(k)}_out`. On the aperture disk
`V_i⁺ = B(x_i, (L_i + 1)/t_i)` no unselected piece is present, so `R ≤ R^{(k)}_out` there, and
the price of `R` on `V_i⁺` is at most `δ t_i^r/4` by the outer price bound of generation `k`.
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace LTSmallExp.Selection.HypEst

open LTFixedRank.Exps (p r)

variable {g ν b c₀ C M β : ℝ} {V : Plane → ℝ} {s : List Gen}

open Classical in
/-- The siblings of `i`: the unselected candidates of its generation whose piece meets
`B(x_i, 2T/t_i)`. -/
def sibIdx (g : ℝ) (s : List Gen) (i : Site s) : Finset (Fin (s.get i.1).m) :=
  Finset.univ.filter fun j => j ∉ (s.get i.1).sel ∧
    ∃ y, (s.get i.1).E j y ≠ 0 ∧ dist y i.x < 2 * Scales.T₀ g / i.t

open Classical in
/-- The centres and momenta of the siblings of `i`. -/
def sibSet (g : ℝ) (s : List Gen) (i : Site s) : Finset (Plane × ℝ) :=
  (sibIdx g s i).image fun j => ((s.get i.1).x j, (s.get i.1).t j)

open Classical in
theorem mem_sibIdx {i : Site s} {j : Fin (s.get i.1).m} :
    j ∈ sibIdx g s i ↔ j ∉ (s.get i.1).sel ∧
      ∃ y, (s.get i.1).E j y ≠ 0 ∧ dist y i.x < 2 * Scales.T₀ g / i.t := by
  unfold sibIdx
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem mem_sibSet {i : Site s} {z : Plane × ℝ} :
    z ∈ sibSet g s i ↔ ∃ j ∈ sibIdx g s i, ((s.get i.1).x j, (s.get i.1).t j) = z := by
  unfold sibSet
  exact Finset.mem_image

namespace Good

variable (hs : Good g ν b c₀ C M V s)
include hs

theorem price_indicator_outerResid_le (hg : 0 < g) (hV : IsPot g V) (i : Site s) {ρ : ℝ}
    (hρ : ρ ≤ 5 * Scales.T₀ g / i.t) :
    price g ((ball i.x ρ).indicator (outerResid g V s i)) ≤ Scales.δ c₀ g * i.t ^ r g / 4 := by
  have hR := isPot_outerResid hs hg hV i
  have hR0 := outerResid_nonneg hs i
  calc price g ((ball i.x ρ).indicator (outerResid g V s i))
      ≤ price g ((ball i.x (5 * Scales.T₀ g / i.t)).indicator (outerResid g V s i)) :=
        price_mono hg (fun y => Set.indicator_nonneg (fun y _ => hR0 y) y)
          (hR.indicator measurableSet_ball).memLp
          (fun y => Set.indicator_nonneg (fun y _ => hR0 y) y)
          (fun y => Set.indicator_le_indicator_of_subset (ball_subset_ball hρ) hR0 y)
          (hR.measurable.indicator measurableSet_ball).aestronglyMeasurable
    _ = priceOn g (outerResid g V s i) (ball i.x (5 * Scales.T₀ g / i.t)) :=
        (priceOn_eq_price_indicator hg measurableSet_ball).symm
    _ ≤ Scales.δ c₀ g * i.t ^ r g / 4 := priceOn_outerResid_le hs i

theorem sib_aper (i : Site s) {z : Plane × ℝ} (hz : z ∈ sibSet g s i) :
    (if aperture g s i < Scales.T₀ g then aperture g s i + 10 else Scales.T₀ g) / i.t ≤
      dist z.1 i.x := by
  obtain ⟨j, hj, rfl⟩ := mem_sibSet.1 hz
  have hap := aperture_add_ten_le (g := g) i (mem_sibIdx.1 hj).1
  show _ ≤ dist ((s.get i.1).x j) i.x
  rw [div_le_iff₀ (t_pos hs i), dist_comm]
  split_ifs with h
  · linarith
  · push Not at h; linarith

variable (hsc : ScaleOK g β b)
include hsc

/-- On `B(x_i, 2T/t_i)` off the sibling disks, `R ≤ R^{(k)}_out`. -/
theorem resid_le_outerResid_sib (i : Site s) {y : Plane}
    (hy : dist y i.x < 2 * Scales.T₀ g / i.t)
    (hfar : ∀ z ∈ sibSet g s i, Real.exp (-(4 * β) / g) / z.2 ≤ dist y z.1) :
    resid g V s y ≤ outerResid g V s i y := by
  have h := resid_le_outer_add hs hsc.exp_lt_K i y
  have hzero : ∑ j ∈ Finset.univ \ (s.get i.1).sel, (s.get i.1).E j y = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : j ∉ (s.get i.1).sel := (Finset.mem_sdiff.1 hj).2
    by_contra hE
    have hjS : j ∈ sibIdx g s i := mem_sibIdx.2 ⟨hj', y, hE, hy⟩
    have hfar' : Real.exp (-(4 * β) / g) / (s.get i.1).t j ≤ dist y ((s.get i.1).x j) :=
      hfar ((s.get i.1).x j, (s.get i.1).t j) (mem_sibSet.2 ⟨j, hjS, rfl⟩)
    have hsupp := (ok hs i).E_support (fun _ => resid_nonneg _ _) j hE
    have : 2 * Real.exp (-b / g) / (s.get i.1).t j <
        Real.exp (-(4 * β) / g) / (s.get i.1).t j :=
      div_lt_div_of_pos_right hsc.bβ ((ok hs i).t_pos j)
    linarith
  linarith

variable (hsib : SibScale g b)
include hsib

/-- No unselected piece of the generation of `i` is present on `V_i⁺ = B(x_i, (L_i + 1)/t_i)`. -/
theorem E_unsel_eq_zero_aperture (i : Site s) {j : Fin (s.get i.1).m}
    (hj : j ∉ (s.get i.1).sel) {y : Plane} (hy : dist y i.x < (aperture g s i + 1) / i.t) :
    (s.get i.1).E j y = 0 := by
  have hti := t_pos hs i
  have hT := hsib.T_ge
  have hL := aperture_le_T₀ g s i
  by_contra hE
  have hy2 : dist y i.x < 2 * Scales.T₀ g / i.t :=
    hy.trans_le (div_le_div_of_nonneg_right (by linarith) hti.le)
  have hrad := radius_unsel_le hs hsc hsib i hj hE hy2
  have hsupp := (ok hs i).E_support (fun _ => resid_nonneg _ _) j hE
  have hap := aperture_add_ten_le (g := g) i hj
  have hd : dist i.x ((s.get i.1).x j) ≤ dist y i.x + dist y ((s.get i.1).x j) :=
    dist_triangle_left _ _ _
  have h1 : dist i.x ((s.get i.1).x j) < (aperture g s i + 5) / i.t := by
    rw [show (aperture g s i + 5) / i.t = (aperture g s i + 1) / i.t + 4 / i.t by ring]
    linarith
  rw [lt_div_iff₀ hti] at h1
  linarith

/-- On `V_i⁺`, `R ≤ R^{(k)}_out`. -/
theorem resid_le_outerResid_aperture (i : Site s) {y : Plane}
    (hy : dist y i.x < (aperture g s i + 1) / i.t) :
    resid g V s y ≤ outerResid g V s i y := by
  have h := resid_le_outer_add hs hsc.exp_lt_K i y
  rw [Finset.sum_eq_zero fun j hj =>
    E_unsel_eq_zero_aperture hs hsc hsib i (Finset.mem_sdiff.1 hj).2 hy, add_zero] at h
  exact h

theorem priceOn_aperture_le (hV : IsPot g V) (i : Site s) :
    priceOn g (resid g V s) (ball i.x ((aperture g s i + 1) / i.t)) ≤
      Scales.δ c₀ g * i.t ^ r g := by
  have hg := hsc.g_pos
  have hti := t_pos hs i
  have hT := hsib.T_ge
  have hL := aperture_le_T₀ g s i
  have hR := isPot_outerResid hs hg hV i
  have hR0 := outerResid_nonneg hs i
  have hpt : ∀ y, (ball i.x ((aperture g s i + 1) / i.t)).indicator (resid g V s) y ≤
      (ball i.x ((aperture g s i + 1) / i.t)).indicator (outerResid g V s i) y := by
    intro y
    by_cases hy : y ∈ ball i.x ((aperture g s i + 1) / i.t)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      exact resid_le_outerResid_aperture hs hsc hsib i (mem_ball.1 hy)
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
  rw [priceOn_eq_price_indicator hg measurableSet_ball]
  have h0 : 0 ≤ Scales.δ c₀ g * i.t ^ r g :=
    mul_nonneg (by unfold Scales.δ; positivity) (Real.rpow_nonneg hti.le _)
  calc price g ((ball i.x ((aperture g s i + 1) / i.t)).indicator (resid g V s))
      ≤ price g ((ball i.x ((aperture g s i + 1) / i.t)).indicator (outerResid g V s i)) :=
        price_mono hg (fun y => Set.indicator_nonneg (fun y _ => resid_nonneg s y) y)
          (hR.indicator measurableSet_ball).memLp
          (fun y => Set.indicator_nonneg (fun y _ => hR0 y) y) hpt
          ((resid_isPot hV s).measurable.indicator measurableSet_ball).aestronglyMeasurable
    _ ≤ Scales.δ c₀ g * i.t ^ r g / 4 :=
        price_indicator_outerResid_le hs hg hV i
          (div_le_div_of_nonneg_right (by linarith) hti.le)
    _ ≤ Scales.δ c₀ g * i.t ^ r g := by linarith

theorem sib_t_ge (i : Site s) {z : Plane × ℝ} (hz : z ∈ sibSet g s i) :
    1 / 100000 * Scales.J g * i.t / Scales.T₀ g ≤ z.2 := by
  obtain ⟨j, hj, rfl⟩ := mem_sibSet.1 hz
  obtain ⟨hj', y, hE, hy⟩ := mem_sibIdx.1 hj
  have hti := t_pos hs i
  have hT := hsib.T_ge
  have hJ := hsc.J_pos
  have ha₀ : a₀ = 1 / 5000 := rfl
  refine le_trans ?_ (t_unsel_ge hs hsc hsib i hj' hE hy)
  rw [div_le_div_iff₀ (by linarith) (by linarith), ha₀]
  nlinarith [mul_pos (mul_pos hJ hti) (show 0 < Scales.T₀ g by linarith)]

theorem sib_t_le (i : Site s) {z : Plane × ℝ} (hz : z ∈ sibSet g s i) :
    z.2 ≤ Real.exp (1 / (5 * Scales.T₀ g)) * i.t := by
  obtain ⟨j, hj, rfl⟩ := mem_sibSet.1 hz
  obtain ⟨hj', y, hE, hy⟩ := mem_sibIdx.1 hj
  exact t_unsel_le hs hsc hsib i hj' hE hy

theorem sib_sep (i : Site s) {z z' : Plane × ℝ} (hz : z ∈ sibSet g s i)
    (hz' : z' ∈ sibSet g s i) (hne : z ≠ z') :
    1 / 100000 * Scales.J g / i.t ≤ dist z.1 z'.1 := by
  have hti := t_pos hs i
  have hT := hsib.T_ge
  have hJ := hsc.J_pos
  have ha₀ : a₀ = 1 / 5000 := rfl
  have hup := sib_t_le hs hsc hsib i hz
  obtain ⟨j, hj, rfl⟩ := mem_sibSet.1 hz
  obtain ⟨j', hj', rfl⟩ := mem_sibSet.1 hz'
  have hjj : j ≠ j' := fun h => hne (by rw [h])
  have hsep : a₀ * Scales.J g ≤ min ((s.get i.1).t j) ((s.get i.1).t j') *
      dist ((s.get i.1).x j) ((s.get i.1).x j') := (ok hs i).sep j j' hjj
  have he3 : Real.exp (1 / (5 * Scales.T₀ g)) ≤ 3 := by
    have h1 : 1 / (5 * Scales.T₀ g) ≤ 1 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    calc Real.exp (1 / (5 * Scales.T₀ g)) ≤ Real.exp 1 := Real.exp_le_exp.2 h1
      _ ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
  have hmin : min ((s.get i.1).t j) ((s.get i.1).t j') ≤ 3 * i.t :=
    calc min ((s.get i.1).t j) ((s.get i.1).t j') ≤ (s.get i.1).t j := min_le_left _ _
      _ ≤ Real.exp (1 / (5 * Scales.T₀ g)) * i.t := hup
      _ ≤ 3 * i.t := mul_le_mul_of_nonneg_right he3 hti.le
  show 1 / 100000 * Scales.J g / i.t ≤ dist ((s.get i.1).x j) ((s.get i.1).x j')
  rw [div_le_iff₀ hti]
  have hd := dist_nonneg (x := (s.get i.1).x j) (y := (s.get i.1).x j')
  rw [ha₀] at hsep
  nlinarith [mul_le_mul_of_nonneg_right hmin hd]

end Good

end LTSmallExp.Selection.HypEst
