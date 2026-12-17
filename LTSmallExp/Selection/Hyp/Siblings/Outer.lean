import LTSmallExp.Selection.Hyp.Price.Core

/-!
# The outer residual of the generation of a site

Let `i` be a site of generation `k` of a good state, `R^{(k)}` the residual at the creation of
generation `k`, and `R^{(k)}_out = R^{(k)} - Σ_j E_j`, the sum running over all candidates `j` of
generation `k`. Since at most one piece is nonzero at each point, `0 ≤ R^{(k)}_out ≤ R^{(k)}`, and
`R ≤ R^{(k)}_out + Σ_{j ∉ Sel_k} E_j` by `Good.resid_add_sum_le`.

An unselected candidate `j` whose piece meets `B(x_i, 2T/t_i)` satisfies
`a₀ J t_i / t_j ≤ t_i |x_i - x_j| ≤ 2T + 2 e^{-b/γ} t_i / t_j`, hence `a₀ J t_i / (4T) ≤ t_j`
(paper, lines 2009–2011). Its piece therefore lives within `4/t_i` of `x_j`, its centre is in arrow
range of `x_i`, and the closure of the cut gives `t_j ≤ e^{1/(5T)} t_i`. The aperture satisfies
`L_i ≤ T` and `L_i + 10 ≤ t_i |x_i - x_j|` for every unselected candidate `j`.
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace LTSmallExp.Selection.HypEst

open LTFixedRank.Exps (p r)

variable {g ν b c₀ C M β : ℝ} {V : Plane → ℝ} {s : List Gen}

/-- The scale facts used for the siblings. -/
structure SibScale (g b : ℝ) : Prop where
  T_ge : 2 ≤ Scales.T₀ g
  bT : Real.exp (-b / g) * (Scales.T₀ g + 3) ≤ 1
  JT : Scales.J g ≤ Scales.T₀ g

theorem eventually_sibScale (hb : 0 < b) : ∀ᶠ g in 𝓝[>] 0, SibScale g b := by
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos,
    Scales.tendsto_T₀.eventually_ge_atTop 2,
    eventually_exp_neg_le (a := 1) (c := b) (C := 1 / 4) (N := 58 / 1000) one_pos hb
      (by norm_num)]
    with g (hg : 0 < g) hg1 hT hexp
  refine ⟨hT, ?_, ?_⟩
  · rw [Real.rpow_neg_one, ← div_eq_mul_inv, ← neg_div] at hexp
    have hTg : Scales.T₀ g * g ^ (58 / 1000 : ℝ) = 1 := by
      show g ^ (-(58 / 1000 : ℝ)) * g ^ (58 / 1000 : ℝ) = 1
      rw [← Real.rpow_add hg]; norm_num
    have hg58 : g ^ (58 / 1000 : ℝ) ≤ 1 := Real.rpow_le_one hg.le hg1.2.le (by norm_num)
    calc Real.exp (-b / g) * (Scales.T₀ g + 3)
        ≤ 1 / 4 * g ^ (58 / 1000 : ℝ) * (Scales.T₀ g + 3) :=
          mul_le_mul_of_nonneg_right hexp (by linarith)
      _ = 1 / 4 * (Scales.T₀ g * g ^ (58 / 1000 : ℝ)) + 3 / 4 * g ^ (58 / 1000 : ℝ) := by ring
      _ ≤ 1 := by rw [hTg]; linarith
  · show g ^ (-(50 / 1000 : ℝ)) ≤ g ^ (-(58 / 1000 : ℝ))
    exact Real.rpow_le_rpow_of_exponent_ge hg hg1.2.le (by norm_num)

theorem scaleT'_eq (g : ℝ) : scaleT' g = 5 * Scales.T₀ g := by
  unfold scaleT' scaleT Scales.T₀; norm_num

theorem aperture_le_T₀ (g : ℝ) (s : List Gen) (i : Site s) : aperture g s i ≤ Scales.T₀ g := by
  unfold aperture
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

theorem aperture_add_ten_le (i : Site s) {j : Fin (s.get i.1).m} (hj : j ∉ (s.get i.1).sel) :
    aperture g s i + 10 ≤ i.t * dist i.x ((s.get i.1).x j) := by
  have hjm : j ∈ Finset.univ \ (s.get i.1).sel := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hj⟩
  have hne : (Finset.univ \ (s.get i.1).sel).Nonempty := ⟨j, hjm⟩
  have h1 : (Finset.univ \ (s.get i.1).sel).inf' hne
      (fun j => i.t * dist i.x ((s.get i.1).x j) - 10) ≤ i.t * dist i.x ((s.get i.1).x j) - 10 :=
    Finset.inf'_le _ hjm
  have h2 : aperture g s i = min (Scales.T₀ g) ((Finset.univ \ (s.get i.1).sel).inf' hne
      (fun j => i.t * dist i.x ((s.get i.1).x j) - 10)) := by
    unfold aperture; rw [dite_eq_left hne]
  rw [h2]
  linarith [min_le_right (Scales.T₀ g) ((Finset.univ \ (s.get i.1).sel).inf' hne
    (fun j => i.t * dist i.x ((s.get i.1).x j) - 10))]

/-- The outer residual `R^{(k)}_out = R^{(k)} - Σ_j E_j` of the generation `k` of a site. -/
def outerResid (g : ℝ) (V : Plane → ℝ) (s : List Gen) (i : Site s) (y : Plane) : ℝ :=
  resid g V (s.take i.gen) y - ∑ j, (s.get i.1).E j y

theorem measurable_E_of_genOK {R : Plane → ℝ} {G : Gen} (hok : GenOK g ν b c₀ C M R G)
    (hg : 0 < g) (hR : Measurable R) (j : Fin G.m) : Measurable (G.E j) := by
  have e : G.E j = fun y => min (G.F j y) (R y) := funext (hok.E_eq j)
  rw [e]
  exact (admissible_of_isTemplateAt hg (hok.t_pos j) (hok.template j)).isPot.measurable.min hR

namespace Good

variable (hs : Good g ν b c₀ C M V s)
include hs

theorem outerResid_nonneg (i : Site s) (y : Plane) : 0 ≤ outerResid g V s i y := by
  unfold outerResid
  have := (ok hs i).sum_E_le (fun _ => resid_nonneg _ _) Finset.univ y
  linarith

theorem outerResid_le (i : Site s) (y : Plane) :
    outerResid g V s i y ≤ resid g V (s.take i.gen) y := by
  unfold outerResid
  have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
    (ok hs i).E_nonneg (fun _ => resid_nonneg _ _) j y
  linarith

theorem isPot_outerResid (hg : 0 < g) (hV : IsPot g V) (i : Site s) :
    IsPot g (outerResid g V s i) := by
  have hR := resid_isPot hV (s.take i.gen)
  refine hR.of_le ?_ (outerResid_nonneg hs i) (outerResid_le hs i)
  unfold outerResid
  exact hR.measurable.sub (Finset.measurable_sum _ fun j _ =>
    measurable_E_of_genOK (ok hs i) hg hR.measurable j)

/-- `R ≤ R^{(k)}_out + Σ_{j ∉ Sel_k} E_j` for the generation `k` of `i`. -/
theorem resid_le_outer_add (hbK : Real.exp (-b / g) < Scales.K g) (i : Site s) (y : Plane) :
    resid g V s y ≤
      outerResid g V s i y + ∑ j ∈ Finset.univ \ (s.get i.1).sel, (s.get i.1).E j y := by
  have h : resid g V s y + ∑ j ∈ (s.get i.1).sel, (s.get i.1).E j y ≤
      resid g V (s.take i.gen) y := hs.resid_add_sum_le hbK i.1 y
  have hsplit := Finset.sum_sdiff (Finset.subset_univ (s.get i.1).sel)
    (f := fun j => (s.get i.1).E j y)
  unfold outerResid
  linarith

/-- The outer price bound of the generation of `i`, on the disk `B(x_i, 5T/t_i)`. -/
theorem priceOn_outerResid_le (i : Site s) :
    priceOn g (outerResid g V s i) (ball i.x (5 * Scales.T₀ g / i.t)) ≤
      Scales.δ c₀ g * i.t ^ r g / 4 :=
  (ok hs i).outer i.2.1 i.2.2

variable (hsc : ScaleOK g β b) (hsib : SibScale g b)
include hsc hsib

/-- Unselected candidates whose piece meets `B(x_i, 2T/t_i)` are not much slower than `i`. -/
theorem t_unsel_ge (i : Site s) {j : Fin (s.get i.1).m} (hj : j ∉ (s.get i.1).sel) {y : Plane}
    (hE : (s.get i.1).E j y ≠ 0) (hy : dist y i.x < 2 * Scales.T₀ g / i.t) :
    a₀ * Scales.J g * i.t / (4 * Scales.T₀ g) ≤ (s.get i.1).t j := by
  have hti := t_pos hs i
  have htj := (ok hs i).t_pos j
  have hT := hsib.T_ge
  have hJ := hsc.two_le_J
  have hJT := hsib.JT
  have ha₀ : a₀ = 1 / 5000 := rfl
  rw [div_le_iff₀ (by positivity)]
  rcases le_or_gt i.t ((s.get i.1).t j) with hle | hlt
  · have h1 : a₀ * Scales.J g ≤ 4 * Scales.T₀ g := by rw [ha₀]; linarith
    calc a₀ * Scales.J g * i.t ≤ 4 * Scales.T₀ g * i.t := by gcongr
      _ ≤ (s.get i.1).t j * (4 * Scales.T₀ g) := by nlinarith
  · have hne : i.2.1 ≠ j := fun h => hj (h ▸ i.2.2)
    have hsep : a₀ * Scales.J g ≤ min i.t ((s.get i.1).t j) * dist i.x ((s.get i.1).x j) :=
      (ok hs i).sep i.2.1 j hne
    rw [min_eq_right hlt.le] at hsep
    have hsupp := (ok hs i).E_support (fun _ => resid_nonneg _ _) j hE
    have hd : dist i.x ((s.get i.1).x j) ≤ dist y i.x + dist y ((s.get i.1).x j) :=
      dist_triangle_left _ _ _
    have hb := hsc.exp_b_le
    have h1 : (s.get i.1).t j * dist y i.x ≤ (s.get i.1).t j * (2 * Scales.T₀ g / i.t) :=
      mul_le_mul_of_nonneg_left hy.le htj.le
    have h2 : (s.get i.1).t j * dist y ((s.get i.1).x j) ≤ 2 * Real.exp (-b / g) := by
      rw [le_div_iff₀ htj] at hsupp; linarith
    have h3 : (s.get i.1).t j * (2 * Scales.T₀ g / i.t) * i.t =
        2 * Scales.T₀ g * (s.get i.1).t j := by field_simp
    have h4 : a₀ * Scales.J g ≤
        (s.get i.1).t j * (2 * Scales.T₀ g / i.t) + 2 * Real.exp (-b / g) := by
      nlinarith [mul_le_mul_of_nonneg_left hd htj.le]
    have h5 : a₀ * Scales.J g / 2 ≤ (s.get i.1).t j * (2 * Scales.T₀ g / i.t) := by
      linarith
    have h6 := mul_le_mul_of_nonneg_right h5 hti.le
    rw [h3] at h6
    nlinarith

/-- The piece of an unselected candidate meeting `B(x_i, 2T/t_i)` lives within `4/t_i` of its
centre. -/
theorem radius_unsel_le (i : Site s) {j : Fin (s.get i.1).m} (hj : j ∉ (s.get i.1).sel)
    {y : Plane} (hE : (s.get i.1).E j y ≠ 0) (hy : dist y i.x < 2 * Scales.T₀ g / i.t) :
    2 * Real.exp (-b / g) / (s.get i.1).t j ≤ 4 / i.t := by
  have hti := t_pos hs i
  have htj := (ok hs i).t_pos j
  have hT := hsib.T_ge
  have hJ := hsc.two_le_J
  have hge := t_unsel_ge hs hsc hsib i hj hE hy
  have ha₀ : a₀ = 1 / 5000 := rfl
  have hbT : Real.exp (-b / g) * Scales.T₀ g ≤ 1 := by
    have := hsib.bT; nlinarith [Real.exp_pos (-b / g)]
  rw [div_le_div_iff₀ htj hti]
  rw [div_le_iff₀ (by positivity)] at hge
  nlinarith [Real.exp_pos (-b / g)]

/-- Unselected candidates meeting `B(x_i, 2T/t_i)` are in arrow range of `i`. -/
theorem arrow_unsel (i : Site s) {j : Fin (s.get i.1).m} (hj : j ∉ (s.get i.1).sel)
    {y : Plane} (hE : (s.get i.1).E j y ≠ 0) (hy : dist y i.x < 2 * Scales.T₀ g / i.t) :
    Arrow g (s.get i.1).x (s.get i.1).t i.2.1 j := by
  have hti := t_pos hs i
  have hT := hsib.T_ge
  have hrad := radius_unsel_le hs hsc hsib i hj hE hy
  have hsupp := (ok hs i).E_support (fun _ => resid_nonneg _ _) j hE
  refine ⟨fun h => hj (h ▸ i.2.2), ?_⟩
  show i.t * dist i.x ((s.get i.1).x j) ≤ scaleT' g
  rw [scaleT'_eq]
  have hd : dist i.x ((s.get i.1).x j) ≤ dist y i.x + dist y ((s.get i.1).x j) :=
    dist_triangle_left _ _ _
  have h1 : dist i.x ((s.get i.1).x j) ≤ (2 * Scales.T₀ g + 4) / i.t := by
    rw [add_div]; linarith
  rw [le_div_iff₀ hti] at h1
  linarith

/-- Unselected candidates meeting `B(x_i, 2T/t_i)` satisfy `t_j ≤ e^{1/(5T)} t_i`. -/
theorem t_unsel_le (i : Site s) {j : Fin (s.get i.1).m} (hj : j ∉ (s.get i.1).sel)
    {y : Plane} (hE : (s.get i.1).E j y ≠ 0) (hy : dist y i.x < 2 * Scales.T₀ g / i.t) :
    (s.get i.1).t j ≤ Real.exp (1 / (5 * Scales.T₀ g)) * i.t := by
  by_contra hlt
  push Not at hlt
  rw [← scaleT'_eq] at hlt
  exact hj ((ok hs i).closed i.2.1 i.2.2 j (arrow_unsel hs hsc hsib i hj hE hy) hlt)

end Good

end LTSmallExp.Selection.HypEst
