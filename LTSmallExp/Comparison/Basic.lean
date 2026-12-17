import LTSmallExp.Comparison.Setup
import LTSmallExp.Comparison.ExtPacking

/-!
# The spectral comparison: elementary facts about a configuration (paper, Section 7)

Facts about the objects of `LTSmallExp/Comparison/Setup.lean` used by the selection argument
(Section 11) and by the proofs of Sections 7–10.

* `Config.decomp`: `V = Σ Y_i + Σ D_i + R` pointwise (lines 1116–1118);
* `Config.price_V_eq`: `𝒫(V) = Σ p_i^r + D_* + 𝒫(R)` (lines 1119–1121);
* nonnegativity: `dfc_nonneg` (`d_i ≥ 0`, the rank-one inequality), `surplus_nonneg`
  (`S ≥ 0`, line 1122), `Pin_nonneg`, `Dstar_nonneg`, `Pin_le_Dstar`, `surplus_le_Dstar`,
  `HH_nonneg`, `Gs_nonneg`;
* `Config.eventually_X`: for small `γ`, `θ ≤ 1/2`, `R ≤ X`, and `X` is a bounded compactly
  supported potential (line 1065 and lines 1151–1158).
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L1)
open LTFixedRank.Exps (p r)

theorem Lfun_nonneg (v : ℝ) : 0 ≤ Lfun v := div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

theorem minInv_nonneg {v s : ℝ} (hv : 0 ≤ v) (hs : 0 ≤ s) : 0 ≤ minInv v s := by
  unfold minInv
  split_ifs
  · exact hv
  · exact le_min hv (by positivity)

theorem Gstar_nonneg {ι : Type*} [Fintype ι] {g d lam : ℝ} {pl : ι → ℝ} (x : ι → Plane)
    (hg : 0 ≤ g) (hlam : 0 ≤ lam) (hpl : ∀ i, 0 ≤ pl i) : 0 ≤ Gstar g d lam pl x := by
  unfold Gstar
  refine add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => ?_)) (mul_nonneg (mul_nonneg hg hlam)
      (Finset.sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (hpl i) _)
        (Real.iSup_nonneg fun j => div_nonneg (sq_nonneg _) (by unfold sgap; positivity))))
  split_ifs
  · have hm : 0 ≤ min (pl i) (pl j) := le_min (hpl i) (hpl j)
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hm _) (sq_nonneg _))
      (minInv_nonneg (mul_nonneg hm dist_nonneg) (abs_nonneg _))
  · exact le_rfl

namespace Config

variable {ι : Type*} (cfg : Config ι) (g : ℝ)

theorem profile_nonneg (t : ℝ) (x y : Plane) : 0 ≤ profile g t x y := by
  unfold profile; positivity

theorem Hmax_nonneg (y : Plane) : 0 ≤ cfg.Hmax g y :=
  Real.iSup_nonneg fun _ => profile_nonneg g _ _ _

theorem W_nonneg (y : Plane) : 0 ≤ cfg.W g y := le_max_right _ _

theorem W_le_V (hV : ∀ y, 0 ≤ cfg.V y) (y : Plane) : cfg.W g y ≤ cfg.V y :=
  max_le (by linarith [cfg.Hmax_nonneg g y]) (hV y)

theorem C_nonneg (i : ι) (y : Plane) : 0 ≤ cfg.C g i y :=
  Set.indicator_nonneg (fun y _ => cfg.W_nonneg g y) y

theorem D_nonneg (i : ι) (y : Plane) : 0 ≤ cfg.D g i y :=
  Set.indicator_nonneg (fun y _ => cfg.W_nonneg g y) y

theorem R_nonneg (y : Plane) : 0 ≤ cfg.R g y :=
  Set.indicator_nonneg (fun y _ => cfg.W_nonneg g y) y

theorem tail_nonneg (hV : ∀ y, 0 ≤ cfg.V y) (i : ι) (y : Plane) : 0 ≤ cfg.tail g i y :=
  Set.indicator_nonneg (fun y _ => sub_nonneg.2 (cfg.W_le_V g hV y)) y

theorem Y_nonneg (hV : ∀ y, 0 ≤ cfg.V y) (i : ι) (y : Plane) : 0 ≤ cfg.Y g i y :=
  add_nonneg (cfg.C_nonneg g i y) (cfg.tail_nonneg g hV i y)

theorem pl_nonneg (i : ι) : 0 ≤ cfg.pl g i := pole_nonneg _

theorem C_of_mem {i : ι} {y : Plane} (h : y ∈ cfg.core i) : cfg.C g i y = cfg.W g y :=
  Set.indicator_of_mem h _

theorem C_of_notMem {i : ι} {y : Plane} (h : y ∉ cfg.core i) : cfg.C g i y = 0 :=
  Set.indicator_of_notMem h _

theorem D_of_mem {i : ι} {y : Plane} (h : y ∈ cfg.inner i) : cfg.D g i y = cfg.W g y :=
  Set.indicator_of_mem h _

theorem D_of_notMem {i : ι} {y : Plane} (h : y ∉ cfg.inner i) : cfg.D g i y = 0 :=
  Set.indicator_of_notMem h _

theorem R_of_mem {y : Plane} (h : y ∈ ⋃ i, cfg.core i ∪ cfg.inner i) : cfg.R g y = 0 :=
  Set.indicator_of_notMem (fun h' => (Set.mem_compl_iff _ _).1 h' h) _

theorem R_of_notMem {y : Plane} (h : y ∉ ⋃ i, cfg.core i ∪ cfg.inner i) :
    cfg.R g y = cfg.W g y :=
  Set.indicator_of_mem ((Set.mem_compl_iff _ _).2 h) _

theorem tail_of_mem {i : ι} {y : Plane} (h : y ∈ cfg.assign i) :
    cfg.tail g i y = cfg.V y - cfg.W g y :=
  Set.indicator_of_mem h _

theorem tail_of_notMem {i : ι} {y : Plane} (h : y ∉ cfg.assign i) : cfg.tail g i y = 0 :=
  Set.indicator_of_notMem h _

variable [Fintype ι]

theorem WR_nonneg (y : Plane) : 0 ≤ cfg.WR g y := by
  refine Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun y _ => ?_) y
  unfold wgt
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- `W = Σ C_i + Σ D_i + R`: cores, inner pieces and residual partition `W` (line 1117). -/
theorem W_eq_sum (hb : cfg.Basic g) (y : Plane) :
    cfg.W g y = ∑ i, cfg.C g i y + ∑ i, cfg.D g i y + cfg.R g y := by
  by_cases hc : ∃ i, y ∈ cfg.core i
  · obtain ⟨i, hi⟩ := hc
    have hC : ∑ j, cfg.C g j y = cfg.W g y := by
      rw [Finset.sum_eq_single i]
      · exact cfg.C_of_mem g hi
      · exact fun j _ hji => cfg.C_of_notMem g
          fun hy => Set.disjoint_left.1 (hb.core_disj hji) hy hi
      · simp
    have hD : ∑ j, cfg.D g j y = 0 := Finset.sum_eq_zero fun j _ =>
      cfg.D_of_notMem g (Set.disjoint_left.1 (hb.core_inner_disj i j) hi)
    rw [hC, hD, cfg.R_of_mem g (Set.mem_iUnion.2 ⟨i, Or.inl hi⟩)]; ring
  · simp only [not_exists] at hc
    by_cases hd : ∃ i, y ∈ cfg.inner i
    · obtain ⟨i, hi⟩ := hd
      have hC : ∑ j, cfg.C g j y = 0 :=
        Finset.sum_eq_zero fun j _ => cfg.C_of_notMem g (hc j)
      have hD : ∑ j, cfg.D g j y = cfg.W g y := by
        rw [Finset.sum_eq_single i]
        · exact cfg.D_of_mem g hi
        · exact fun j _ hji => cfg.D_of_notMem g
            fun hy => Set.disjoint_left.1 (hb.inner_disj hji) hy hi
        · simp
      rw [hC, hD, cfg.R_of_mem g (Set.mem_iUnion.2 ⟨i, Or.inr hi⟩)]; ring
    · simp only [not_exists] at hd
      have hC : ∑ j, cfg.C g j y = 0 :=
        Finset.sum_eq_zero fun j _ => cfg.C_of_notMem g (hc j)
      have hD : ∑ j, cfg.D g j y = 0 :=
        Finset.sum_eq_zero fun j _ => cfg.D_of_notMem g (hd j)
      have hR : cfg.R g y = cfg.W g y := cfg.R_of_notMem g fun h => by
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h
        exact hj.elim (hc j) (hd j)
      rw [hC, hD, hR]; ring

/-- `V - W = Σ σ_i`: the assigned tails exhaust `V - W` (line 1116). -/
theorem V_sub_W_eq_sum (hb : cfg.Basic g) (y : Plane) :
    cfg.V y - cfg.W g y = ∑ i, cfg.tail g i y := by
  by_cases ha : ∃ i, y ∈ cfg.assign i
  · obtain ⟨i, hi⟩ := ha
    rw [Finset.sum_eq_single i]
    · exact (cfg.tail_of_mem g hi).symm
    · exact fun j _ hji => cfg.tail_of_notMem g
        fun hy => Set.disjoint_left.1 (hb.assign_disj hji) hy hi
    · simp
  · simp only [not_exists] at ha
    rw [Finset.sum_eq_zero fun j _ => cfg.tail_of_notMem g (ha j), sub_eq_zero]
    by_contra hne
    obtain ⟨i, hi⟩ := hb.assign_cover y
      (lt_of_le_of_ne (cfg.W_le_V g hb.V_nonneg y) (Ne.symm hne))
    exact ha i hi

/-- **Decomposition** `V = Σ Y_i + Σ D_i + R` pointwise (lines 1116–1118). -/
theorem decomp (hb : cfg.Basic g) (y : Plane) :
    cfg.V y = ∑ i, cfg.Y g i y + ∑ i, cfg.D g i y + cfg.R g y := by
  have hY : ∑ i, cfg.Y g i y = ∑ i, cfg.C g i y + ∑ i, cfg.tail g i y :=
    Finset.sum_add_distrib
  have h1 := cfg.W_eq_sum g hb y
  have h2 := cfg.V_sub_W_eq_sum g hb y
  rw [hY]; linarith

/-- `𝒫(V) = Σ p_i^r + D_* + 𝒫(R)` (lines 1119–1121). -/
theorem price_V_eq :
    price g cfg.V = ∑ i, cfg.pl g i ^ r g + cfg.Dstar g + price g (cfg.R g) := by
  simp only [Dstar, dfc, surplus, Finset.sum_sub_distrib]
  ring

theorem Pin_nonneg : 0 ≤ cfg.Pin g :=
  Finset.sum_nonneg fun i _ => price_nonneg (cfg.D_nonneg g i)

theorem HH_nonneg : 0 ≤ cfg.HH g :=
  mul_nonneg (LTSmallExp.L1_nonneg g) (integral_nonneg fun y =>
    mul_nonneg (cfg.WR_nonneg g y) (Real.rpow_nonneg (cfg.R_nonneg g y) _))

theorem Gs_nonneg (hg : 0 ≤ g) (M : ℝ) : 0 ≤ cfg.Gs g M :=
  Gstar_nonneg _ hg (Real.rpow_nonneg hg _) (cfg.pl_nonneg g)

/-- `d_i ≥ 0`: the rank-one inequality `k₁(Y_i)^r ≤ 𝒫(Y_i)` (line 1119). -/
theorem dfc_nonneg (hg : 0 < g) (hb : cfg.Basic g) (i : ι) : 0 ≤ cfg.dfc g i := by
  have hY := cfg.isPot_Y g hb i
  unfold dfc pl
  by_cases h0 : cfg.Y g i =ᵐ[volume] 0
  · have hp : pole (cfg.Y g i) = 0 := by
      simp [pole, LTFixedRank.momentum, LTFixedRank.kSq_eq_zero_of_ae h0 le_rfl]
    rw [hp, Real.zero_rpow (LTFixedRank.Exps.r_pos hg).ne', sub_zero]
    exact price_nonneg hY.nonneg
  · exact sub_nonneg.2 (pole_rpow_le_price hg (hY.admissible h0))

/-- **Surplus** `S ≥ 0` (line 1122): `S = L₁ Σ_B ∫ B (V^γ - B^γ)` over the pieces
`B ∈ {Y_i} ∪ {D_i} ∪ {R}` of the decomposition. -/
theorem surplus_nonneg (hg : 0 < g) (hb : cfg.Basic g) : 0 ≤ cfg.surplus g := by
  have h := integral_le_surplus_aux hg (cfg.isPot_V g hb) (cfg.measurable_Y g hb)
    (cfg.Y_nonneg g hb.V_nonneg) (cfg.measurable_D g hb) (cfg.D_nonneg g) (cfg.measurable_R g hb)
    (cfg.R_nonneg g) (cfg.decomp g hb) (f := 0) (fun _ => le_rfl) fun y =>
      mul_nonneg (cfg.R_nonneg g y) (sub_nonneg.2 (Real.rpow_le_rpow (cfg.R_nonneg g y)
        (cfg.R_le_V g hb.V_nonneg y) hg.le))
  simpa [surplus, Pin] using h

theorem Dstar_nonneg (hg : 0 < g) (hb : cfg.Basic g) : 0 ≤ cfg.Dstar g :=
  add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ => cfg.dfc_nonneg g hg hb i)
    (cfg.Pin_nonneg g)) (cfg.surplus_nonneg g hg hb)

theorem Pin_le_Dstar (hg : 0 < g) (hb : cfg.Basic g) : cfg.Pin g ≤ cfg.Dstar g := by
  have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => cfg.dfc_nonneg g hg hb i
  have h2 := cfg.surplus_nonneg g hg hb
  unfold Dstar; linarith

theorem surplus_le_Dstar (hg : 0 < g) (hb : cfg.Basic g) : cfg.surplus g ≤ cfg.Dstar g := by
  have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => cfg.dfc_nonneg g hg hb i
  have h2 := cfg.Pin_nonneg g
  unfold Dstar; linarith

end Config

/-- For small `γ`, uniformly in the configuration: `θ ≤ 1/2` (from `W_R ≤ (1+4T/K)²(3+3/γ)`,
line 1065), hence `R ≤ X` and `X = α²R/(1-θ) + 4Z` is a bounded compactly supported potential
(lines 1151–1158). The threshold depends only on `c₀`. -/
theorem Config.eventually_X (c₀ CZ : ℝ) (hc₀ : 0 < c₀) (hCZ : 0 ≤ CZ) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι) (c β ν : ℝ),
      cfg.Basic g → cfg.Hyp g c β ν c₀ →
      (∀ y, cfg.θ g c₀ y ≤ 1 / 2) ∧ (∀ y, cfg.R g y ≤ cfg.X g c₀ CZ y) ∧
        IsPot g (cfg.X g c₀ CZ) ∧ BddAbove (Set.range (cfg.X g c₀ CZ)) ∧
        HasCompactSupport (cfg.X g c₀ CZ) :=
  Config.eventually_X_aux c₀ CZ hc₀ hCZ

end LTSmallExp.Comparison
