import LTSmallExp.Comparison.TraceExp.ElimOnesideIntR

/-!
# Section 10, (oneside): assembly

Paper, lines 1677–1706. For one band and one active site, with `λ a_i ≤ ρ(z)` on the
rectangle, the bad-square sum `b_i` and the column bound are dominated by `2 S₁ + S₂`, where `S₁`
sums `L(λ a_i D_{iQ})²` over the bad squares at distance `≥ K/16` and `S₂` is the exterior
integral at momentum `λ a_i` (`summand_le`). The bad squares split into residual squares near the
site (`near_total_le`), far residual squares and squares bad for `Z_κ` (`far_total_le`); the
exterior integral splits into its `Z` part (`Zint_sum_le` and (smear)) and its residual part
(`res_total_le`). With `λ = e^{-2/T}√(1 - d²)` on the half rectangle and `λ = e^{-27d/10}√(1 - d²)`
on the whole rectangle this gives (oneside) and its full version.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L1)
open LTFixedRank.Exps (p r)

namespace Oneside

section Summand

variable {ι : Type*} [Fintype ι] (cfg : Config ι) {g c₀ CZ : ℝ}

theorem bandExt_K (n : ℤ) : (cfg.bandExt g c₀ CZ n).K = Scales.K g := rfl

theorem bandExt_x (n : ℤ) (i : ↥(cfg.active g (bandMom g n))) :
    (cfg.bandExt g c₀ CZ n).x i = bandMom g n • cfg.x i.1 := rfl

theorem Y₀_nonneg (hCZ : 0 ≤ CZ) (hθ : ∀ y, cfg.θ g c₀ y ≤ 1 / 2) (n : ℤ) (y : Plane) :
    0 ≤ (cfg.bandExt g c₀ CZ n).Y₀ y := by
  refine Set.indicator_nonneg (fun y _ => ?_) y
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have h1 : 0 ≤ (cfg.bandExt g c₀ CZ n).R y :=
    mul_nonneg (by positivity) (cfg.R_nonneg g _)
  have h2 : 0 ≤ (cfg.bandExt g c₀ CZ n).Z y :=
    mul_nonneg (by positivity) (Zk_nonneg cfg g hCZ n _)
  have h3 : (cfg.bandExt g c₀ CZ n).θ y ≤ 1 / 2 := hθ _
  have h4 : 0 < 1 - (cfg.bandExt g c₀ CZ n).θ y := by linarith
  show 0 ≤ (cfg.bandExt g c₀ CZ n).α ^ 2 * (cfg.bandExt g c₀ CZ n).R y /
    (1 - (cfg.bandExt g c₀ CZ n).θ y) + 4 * (cfg.bandExt g c₀ CZ n).Z y
  positivity

open Classical in
/-- One band, one active site: `b_i + sup_S colBound_i ≤ 2 S₁ + S₂` when `λ a_i ≤ ρ` on `S`. -/
theorem summand_le (hCZ : 0 ≤ CZ) (hθ : ∀ y, cfg.θ g c₀ y ≤ 1 / 2) (hp : ∀ i, 0 < cfg.pl g i)
    (n : ℤ) (i : ↥(cfg.active g (bandMom g n))) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (S : Set ℂ) (hS : ∀ z ∈ S, lam * (cfg.pl g i.1 / bandMom g n) ≤ bandRho z) :
    ENNReal.ofReal ((cfg.bandExt g c₀ CZ n).bSum (fun j => cfg.pl g j.1 / bandMom g n) i) +
      ⨆ z ∈ S, ENNReal.ofReal ((cfg.bandExt g c₀ CZ n).colBound i z) ≤
    2 * ∑' Q : Fin 2 → ℤ, (if Q ∈ (cfg.bandExt g c₀ CZ n).bad ∧
        Scales.K g / 16 ≤ infDist (bandMom g n • cfg.x i.1) (unitSquare Q) then
      ENNReal.ofReal (Lfun (lam * (cfg.pl g i.1 / bandMom g n) *
        infDist (bandMom g n • cfg.x i.1) (unitSquare Q)) ^ 2) else 0) +
    ∫⁻ y, (if Scales.K g / 8 ≤ dist y (bandMom g n • cfg.x i.1) then
      ENNReal.ofReal ((cfg.bandExt g c₀ CZ n).Y₀ y *
        Lfun (lam * (cfg.pl g i.1 / bandMom g n) * dist y (bandMom g n • cfg.x i.1)) ^ 2)
      else 0) := by
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have ha : 0 < cfg.pl g i.1 / bandMom g n := div_pos (hp _) hκ
  set S1 := ∑' Q : Fin 2 → ℤ, (if Q ∈ (cfg.bandExt g c₀ CZ n).bad ∧
      Scales.K g / 16 ≤ infDist (bandMom g n • cfg.x i.1) (unitSquare Q) then
    ENNReal.ofReal (Lfun (lam * (cfg.pl g i.1 / bandMom g n) *
      infDist (bandMom g n • cfg.x i.1) (unitSquare Q)) ^ 2) else 0) with hS1
  set S2 := ∫⁻ y, (if Scales.K g / 8 ≤ dist y (bandMom g n • cfg.x i.1) then
    ENNReal.ofReal ((cfg.bandExt g c₀ CZ n).Y₀ y *
      Lfun (lam * (cfg.pl g i.1 / bandMom g n) * dist y (bandMom g n • cfg.x i.1)) ^ 2)
    else 0) with hS2
  have hb : ENNReal.ofReal ((cfg.bandExt g c₀ CZ n).bSum
      (fun j => cfg.pl g j.1 / bandMom g n) i) ≤ S1 := by
    unfold ExtData.bSum
    refine (ofReal_tsum_le fun _ => sq_nonneg _).trans ?_
    rw [tsum_subtype (cfg.bandExt g c₀ CZ n).farBad (fun Q => ENNReal.ofReal
      (Lfun (cfg.pl g i.1 / bandMom g n *
        infDist ((cfg.bandExt g c₀ CZ n).x i) (unitSquare Q)) ^ 2))]
    refine tsum_le_tsum fun Q => ?_
    rw [bandExt_x]
    by_cases hQ : Q ∈ (cfg.bandExt g c₀ CZ n).farBad
    · rw [Set.indicator_of_mem hQ]
      have hQ' : Q ∈ (cfg.bandExt g c₀ CZ n).bad ∧
          Scales.K g / 16 ≤ infDist (bandMom g n • cfg.x i.1) (unitSquare Q) :=
        And.intro hQ.1 (hQ.2 i)
      rw [ite_eq_left hQ']
      refine ENNReal.ofReal_le_ofReal (Lfun_sq_anti
        (mul_nonneg (mul_nonneg hlam0 ha.le) infDist_nonneg) ?_)
      have hD := infDist_nonneg (x := bandMom g n • cfg.x i.1) (s := unitSquare Q)
      nlinarith [mul_nonneg ha.le hD]
    · rw [Set.indicator_of_notMem hQ]
      exact zero_le
  have hc : ∀ z ∈ S, ENNReal.ofReal ((cfg.bandExt g c₀ CZ n).colBound i z) ≤ S1 + S2 := by
    intro z hz
    have hρ := hS z hz
    unfold ExtData.colBound
    refine ENNReal.ofReal_add_le.trans ?_
    rw [add_comm S1 S2]
    simp only [bandExt_K, bandExt_x]
    refine add_le_add ?_ ?_
    · refine (ofReal_integral_le fun y => mul_nonneg (Y₀_nonneg cfg hCZ hθ n y)
        (sq_nonneg _)).trans ?_
      have hmeas : MeasurableSet {y : Plane | Scales.K g / 8 ≤ dist y (bandMom g n • cfg.x i.1)} :=
        measurableSet_le measurable_const (continuous_id.dist continuous_const).measurable
      rw [← lintegral_indicator hmeas]
      refine lintegral_mono fun y => ?_
      by_cases hy : Scales.K g / 8 ≤ dist y (bandMom g n • cfg.x i.1)
      · rw [Set.indicator_of_mem (show y ∈ {y : Plane | Scales.K g / 8 ≤
          dist y (bandMom g n • cfg.x i.1)} from hy), ite_eq_left hy]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Lfun_sq_anti (mul_nonneg (mul_nonneg hlam0 ha.le) dist_nonneg) ?_) (Y₀_nonneg cfg hCZ hθ n y))
        exact mul_le_mul_of_nonneg_right hρ dist_nonneg
      · rw [Set.indicator_of_notMem (show y ∉ {y : Plane | Scales.K g / 8 ≤
          dist y (bandMom g n • cfg.x i.1)} from hy), ite_eq_right hy]
    · refine (ofReal_tsum_le fun _ => sq_nonneg _).trans ?_
      refine le_trans (le_of_eq (tsum_subtype {Q : Fin 2 → ℤ | Q ∈ (cfg.bandExt g c₀ CZ n).bad ∧
          Scales.K g / 16 ≤ infDist (bandMom g n • cfg.x i.1) (unitSquare Q)}
        (fun Q => ENNReal.ofReal (Lfun (bandRho z *
          infDist (bandMom g n • cfg.x i.1) (unitSquare Q)) ^ 2)))) ?_
      refine tsum_le_tsum fun Q => ?_
      by_cases hQ : Q ∈ (cfg.bandExt g c₀ CZ n).bad ∧
          Scales.K g / 16 ≤ infDist (bandMom g n • cfg.x i.1) (unitSquare Q)
      · rw [Set.indicator_of_mem (show Q ∈ {Q : Fin 2 → ℤ | Q ∈ (cfg.bandExt g c₀ CZ n).bad ∧
          Scales.K g / 16 ≤ infDist (bandMom g n • cfg.x i.1) (unitSquare Q)} from hQ),
          ite_eq_left hQ]
        refine ENNReal.ofReal_le_ofReal (Lfun_sq_anti
          (mul_nonneg (mul_nonneg hlam0 ha.le) infDist_nonneg) ?_)
        exact mul_le_mul_of_nonneg_right hρ infDist_nonneg
      · rw [Set.indicator_of_notMem (show Q ∉ {Q : Fin 2 → ℤ | Q ∈ (cfg.bandExt g c₀ CZ n).bad ∧
          Scales.K g / 16 ≤ infDist (bandMom g n • cfg.x i.1) (unitSquare Q)} from hQ),
          ite_eq_right hQ]
  calc _ ≤ S1 + (S1 + S2) := add_le_add hb (iSup₂_le hc)
    _ = 2 * S1 + S2 := by rw [two_mul, add_assoc]

end Summand

section Band

variable {ι : Type*} [Fintype ι] (cfg : Config ι)

open Classical in
/-- The residual-bad squares within `T/3` of the site. -/
def S1n (g lam : ℝ) (n : ℤ) (i : ι) : ℝ≥0∞ :=
  ∑' Q : Fin 2 → ℤ, (if g ^ 20 < sqLpNorm (1 + g / 2)
      (Config.bandScale (bandMom g n) (cfg.R g)) Q ∧
      infDist (bandMom g n • cfg.x i) (unitSquare Q) < Scales.T₀ g / 3 then
    ENNReal.ofReal (Lfun (lam * (cfg.pl g i / bandMom g n) *
      infDist (bandMom g n • cfg.x i) (unitSquare Q)) ^ 2) else 0)

open Classical in
/-- The residual-bad squares beyond `T/3`. -/
def S1f (g lam : ℝ) (n : ℤ) (i : ι) : ℝ≥0∞ :=
  ∑' Q : Fin 2 → ℤ, (if g ^ 20 < sqLpNorm (1 + g / 2)
      (Config.bandScale (bandMom g n) (cfg.R g)) Q ∧
      Scales.T₀ g / 3 ≤ infDist (bandMom g n • cfg.x i) (unitSquare Q) then
    ENNReal.ofReal (Lfun (lam * (cfg.pl g i / bandMom g n) *
      infDist (bandMom g n • cfg.x i) (unitSquare Q)) ^ 2) else 0)

open Classical in
/-- The squares bad for `Z_κ` beyond `K/16`. -/
def S1z (g c₀ CZ lam : ℝ) (n : ℤ) (i : ι) : ℝ≥0∞ :=
  ∑' Q : Fin 2 → ℤ, (if g ^ 20 < sqLpNorm (1 + g / 2) (cfg.bandExt g c₀ CZ n).Z Q ∧
      Scales.K g / 16 ≤ infDist (bandMom g n • cfg.x i) (unitSquare Q) then
    ENNReal.ofReal (Lfun (lam * (cfg.pl g i / bandMom g n) *
      infDist (bandMom g n • cfg.x i) (unitSquare Q)) ^ 2) else 0)

open Classical in
/-- The `Z` part of the exterior integral, in physical variables. -/
def IZ (g CZ lam : ℝ) (n : ℤ) (i : ι) : ℝ≥0∞ :=
  ∫⁻ x, (if Scales.K g / 8 ≤ bandMom g n * dist x (cfg.x i) then
    ENNReal.ofReal (Zk cfg g CZ n x * Lfun (lam * (cfg.pl g i / bandMom g n) *
      (bandMom g n * dist x (cfg.x i))) ^ 2) else 0)

open Classical in
/-- The residual part of the exterior integral, in physical variables. -/
def IR (g c₀ CZ lam : ℝ) (n : ℤ) (i : ι) : ℝ≥0∞ :=
  ∫⁻ x, (if Scales.K g / 8 ≤ bandMom g n * dist x (cfg.x i) ∧
      bandMom g n • x ∉ (cfg.bandExt g c₀ CZ n).badSet then
    ENNReal.ofReal (cfg.R g x * Lfun (lam * (cfg.pl g i / bandMom g n) *
      (bandMom g n * dist x (cfg.x i))) ^ 2) else 0)

open Classical in
theorem S1_le {g c₀ CZ : ℝ} (n : ℤ) (i : ↥(cfg.active g (bandMom g n))) (lam : ℝ) :
    ∑' Q : Fin 2 → ℤ, (if Q ∈ (cfg.bandExt g c₀ CZ n).bad ∧
        Scales.K g / 16 ≤ infDist (bandMom g n • cfg.x i.1) (unitSquare Q) then
      ENNReal.ofReal (Lfun (lam * (cfg.pl g i.1 / bandMom g n) *
        infDist (bandMom g n • cfg.x i.1) (unitSquare Q)) ^ 2) else 0) ≤
    S1n cfg g lam n i.1 + S1f cfg g lam n i.1 + S1z cfg g c₀ CZ lam n i.1 := by
  unfold S1n S1f S1z
  rw [← tsum_add, ← tsum_add]
  refine tsum_le_tsum fun Q => ?_
  by_cases h1 : Q ∈ (cfg.bandExt g c₀ CZ n).bad ∧
      Scales.K g / 16 ≤ infDist (bandMom g n • cfg.x i.1) (unitSquare Q)
  · rw [ite_eq_left h1]
    rcases h1.1 with hR | hZ
    · have hR' : g ^ 20 < sqLpNorm (1 + g / 2)
          (Config.bandScale (bandMom g n) (cfg.R g)) Q := hR
      by_cases hT : infDist (bandMom g n • cfg.x i.1) (unitSquare Q) < Scales.T₀ g / 3
      · rw [ite_eq_left (And.intro hR' hT)]
        exact le_add_right (le_add_right le_rfl)
      · rw [ite_eq_left (And.intro hR' (not_lt.1 hT))]
        exact le_add_right (le_add_left le_rfl)
    · have hZ' : g ^ 20 < sqLpNorm (1 + g / 2) (cfg.bandExt g c₀ CZ n).Z Q := hZ
      rw [ite_eq_left (And.intro hZ' h1.2)]
      exact le_add_left le_rfl
  · rw [ite_eq_right h1]
    exact zero_le

open Classical in
/-- One band: the summands are dominated by the five pieces. -/
theorem band_le {g c₀ CZ : ℝ} (hCZ : 0 ≤ CZ) (hθ : ∀ y, cfg.θ g c₀ y ≤ 1 / 2)
    (hτ : Scales.τ g ≤ 1) (hp : ∀ i, 0 < cfg.pl g i) (n : ℤ) {lam : ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (S : ↥(cfg.active g (bandMom g n)) → Set ℂ)
    (hS : ∀ i, ∀ z ∈ S i, lam * (cfg.pl g i.1 / bandMom g n) ≤ bandRho z) :
    ENNReal.ofReal (Real.exp (r g * (Scales.d₀' g * n))) *
        ∑ i : ↥(cfg.active g (bandMom g n)),
          (ENNReal.ofReal ((cfg.bandExt g c₀ CZ n).bSum
              (fun j => cfg.pl g j.1 / bandMom g n) i) +
            ⨆ z ∈ S i, ENNReal.ofReal ((cfg.bandExt g c₀ CZ n).colBound i z)) ≤
      2 * (ENNReal.ofReal (bandMom g n ^ r g) *
          ∑ i : ↥(cfg.active g (bandMom g n)), S1n cfg g lam n i.1) +
        2 * (ENNReal.ofReal (bandMom g n ^ r g) *
          ∑ i : ↥(cfg.active g (bandMom g n)), S1f cfg g lam n i.1) +
        2 * (ENNReal.ofReal (bandMom g n ^ r g) *
          ∑ i : ↥(cfg.active g (bandMom g n)), S1z cfg g c₀ CZ lam n i.1) +
        4 * (ENNReal.ofReal (bandMom g n ^ r g) *
          ∑ i : ↥(cfg.active g (bandMom g n)), IZ cfg g CZ lam n i.1) +
        4 * (ENNReal.ofReal (bandMom g n ^ r g) *
          ∑ i : ↥(cfg.active g (bandMom g n)), IR cfg g c₀ CZ lam n i.1) := by
  rw [exp_r_eq]
  have hi : ∀ i : ↥(cfg.active g (bandMom g n)),
      ENNReal.ofReal ((cfg.bandExt g c₀ CZ n).bSum (fun j => cfg.pl g j.1 / bandMom g n) i) +
        ⨆ z ∈ S i, ENNReal.ofReal ((cfg.bandExt g c₀ CZ n).colBound i z) ≤
      2 * S1n cfg g lam n i.1 + 2 * S1f cfg g lam n i.1 + 2 * S1z cfg g c₀ CZ lam n i.1 +
        4 * IZ cfg g CZ lam n i.1 + 4 * IR cfg g c₀ CZ lam n i.1 := by
    intro i
    refine (summand_le cfg hCZ hθ hp n i hl0 hl1 (S i) (hS i)).trans ?_
    have h1 := S1_le cfg (c₀ := c₀) (CZ := CZ) n i lam
    have h2 : _ ≤ 4 * IZ cfg g CZ lam n i.1 + 4 * IR cfg g c₀ CZ lam n i.1 :=
      ext_le cfg hCZ hθ hτ n (cfg.x i.1) (lam * (cfg.pl g i.1 / bandMom g n))
    calc _ ≤ 2 * (S1n cfg g lam n i.1 + S1f cfg g lam n i.1 + S1z cfg g c₀ CZ lam n i.1) +
          (4 * IZ cfg g CZ lam n i.1 + 4 * IR cfg g c₀ CZ lam n i.1) :=
        add_le_add (mul_le_mul_right h1 2) h2
      _ = _ := by ring
  calc _ ≤ ENNReal.ofReal (bandMom g n ^ r g) * ∑ i : ↥(cfg.active g (bandMom g n)),
        (2 * S1n cfg g lam n i.1 + 2 * S1f cfg g lam n i.1 + 2 * S1z cfg g c₀ CZ lam n i.1 +
          4 * IZ cfg g CZ lam n i.1 + 4 * IR cfg g c₀ CZ lam n i.1) :=
        mul_le_mul_right (Finset.sum_le_sum fun i _ => hi i) _
    _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        ring

theorem integrable_Zk (g CZ : ℝ) (n : ℤ) : Integrable (Zk cfg g CZ n) := by
  unfold Zk
  refine integrable_finsetSum _ fun j _ => ?_
  unfold Config.Zj
  exact (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball

/-- The `Z` integrals over the bands, from (smear). -/
theorem Zk_tsum_le {g CZ M : ℝ} (hg : 0 < g) (hCZ : 0 ≤ CZ)
    (hsm : ∑' n : ℤ, ENNReal.ofReal (r g * Real.exp (r g * (Scales.d₀' g * n))) *
      ENNReal.ofReal (∫ y, ∑ j ∈ Finset.univ.filter
        (fun j => g ^ 3 ≤ cfg.pl g j / bandMom g n), cfg.Zj g CZ j y) ≤ ENNReal.ofReal M) :
    ∑' n : ℤ, ENNReal.ofReal (bandMom g n ^ r g) * ∫⁻ x, ENNReal.ofReal (Zk cfg g CZ n x) ≤
      ENNReal.ofReal ((2 * g)⁻¹ * M) := by
  have hi : (0 : ℝ) ≤ (2 * g)⁻¹ := by positivity
  have e : ∀ n : ℤ, ENNReal.ofReal (bandMom g n ^ r g) * ∫⁻ x, ENNReal.ofReal (Zk cfg g CZ n x) =
      ENNReal.ofReal (2 * g)⁻¹ * (ENNReal.ofReal (r g * Real.exp (r g * (Scales.d₀' g * n))) *
        ENNReal.ofReal (∫ y, ∑ j ∈ Finset.univ.filter
          (fun j => g ^ 3 ≤ cfg.pl g j / bandMom g n), cfg.Zj g CZ j y)) := by
    intro n
    have h1 : bandMom g n ^ r g =
        (2 * g)⁻¹ * (r g * Real.exp (r g * (Scales.d₀' g * n))) := by
      rw [exp_r_eq, ← mul_assoc, show r g = 2 * g from rfl,
        inv_mul_cancel₀ (show (2 : ℝ) * g ≠ 0 by positivity), one_mul]
    rw [h1, ENNReal.ofReal_mul hi, mul_assoc,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_Zk cfg g CZ n)
        (Eventually.of_forall (Zk_nonneg cfg g hCZ n))]
    rfl
  simp_rw [e]
  rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul hi]
  exact mul_le_mul_right hsm _

theorem Ccnt_nonneg {g : ℝ} (hg : 0 < g) : 0 ≤ Ccnt g := by
  have hd := Scales.d₀'_pos hg
  have h1 : Real.exp (-(g * Scales.d₀' g)) < 1 :=
    Real.exp_lt_one_iff.2 (by nlinarith [mul_pos hg hd])
  unfold Ccnt
  exact div_nonneg (by positivity) (by linarith)

/-- The constant of the boundary term. -/
def Cb (c : ℝ) : ℝ := 20 * Csib c * Real.exp 20 + 3

/-- The smallness of the coefficients needed in the assembly. -/
structure Num (c cL Cz Cs g : ℝ) : Prop where
  zP : 2 * (Real.exp (1 / 2) * Real.exp (-(3 / 4 * (Scales.K g / 16))) * packE) * Ccnt g *
      (g / cL) * Cz * (Scales.K g / Scales.J g) ^ (2 * p g) ≤
    1 / 8 * Real.exp (-(1 / 32 * Scales.K g))
  zB : 2 * (Real.exp (1 / 2) * Real.exp (-(3 / 4 * (Scales.K g / 16))) * packE) * Ccnt g *
      (g / cL) ≤ 1 / Scales.J g
  rF : 2 * (Real.exp (1 / 2) * Real.exp (-(3 / 4 * (Scales.T₀ g / 3))) * packE) * Ccnt g *
      (g / cL) ≤ 1 / 4 * Real.exp (-(1 / 32 * Scales.T₀ g))
  sP : 4 * (Real.exp (-(3 * Scales.K g / 32)) * packE) * (2 * g)⁻¹ *
      (Cs / Scales.d₀' g * g * (Scales.K g / Scales.J g) ^ 2) ≤
    1 / 8 * Real.exp (-(1 / 32 * Scales.K g))
  sB : 4 * (Real.exp (-(3 * Scales.K g / 32)) * packE) * (2 * g)⁻¹ ≤ 1 / Scales.J g
  rS : 20 * (4 * profC (19 / 10) / cL * Real.exp (-(19 / 360 * Scales.K g))) ≤
    1 / 8 * Real.exp (-(1 / 32 * Scales.K g))
  rR : 20 * (4 * profC (19 / 10) / cL * Real.exp (-(19 / 160 * Scales.T₀ g))) ≤
    1 / 4 * Real.exp (-(1 / 32 * Scales.T₀ g))
  rH : 20 * (2 * (2 * Real.exp 1) ^ (3 / 2 : ℝ) * (g / cL) * Real.exp (-(Scales.K g / 9))) ≤
    1 / 8 * Real.exp (-(1 / 32 * Scales.K g))
  rB : 20 * (2 * Real.exp 2 * gmass g * Real.exp 20) ≤ 1 / Scales.J g

open Classical in
/-- **The assembly** at a fixed small `g`, for `19/20 ≤ λ ≤ 1` and rectangles on which
`ρ ≥ λ a_i`. -/
theorem core {g c β ν c₀ cL CZ B Cz Cs : ℝ}
    (hb : cfg.Basic g) (h : cfg.Hyp g c β ν c₀) (hc : 0 < c) (hcL : 0 < cL)
    (hL1 : cL / g ≤ L1 g) (hs : Small c β c₀ cL g) (hB : cfg.BoundaryBound g B)
    (hCZ : 0 ≤ CZ) (hθ : ∀ y, cfg.θ g c₀ y ≤ 1 / 2) (hτ : Scales.τ g ≤ 1)
    (hprof : ∀ y, 0 < cfg.W g y → ∀ B' : ℝ,
      ∑ i ∈ Finset.univ.filter (fun i => B' ≤ cfg.pl g i * dist y (cfg.x i)),
        cfg.pl g i ^ r g * Real.exp (-(19 / 10 * (cfg.pl g i * dist y (cfg.x i)))) ≤
      profC (19 / 10) * g⁻¹ * Real.exp (-(19 / 10 * B' / 4)) * cfg.V y ^ g)
    (hzc : price g (fun y => 4 * cfg.Z g CZ y) ≤
      Cz * (Scales.K g / Scales.J g) ^ (2 * p g) * cfg.Pin g + 1 * g ^ 0 * B)
    (hsm : ∑' n : ℤ, ENNReal.ofReal (r g * Real.exp (r g * (Scales.d₀' g * n))) *
        ENNReal.ofReal (∫ y, ∑ j ∈ Finset.univ.filter
          (fun j => g ^ 3 ≤ cfg.pl g j / bandMom g n), cfg.Zj g CZ j y) ≤
      ENNReal.ofReal (Cs / Scales.d₀' g * g * (Scales.K g / Scales.J g) ^ 2 *
        (cfg.Pin g + cfg.surplus g) + 1 * g ^ 0 * B))
    (hN : Num c cL Cz Cs g) {lam : ℝ} (hl0 : 19 / 20 ≤ lam) (hl1 : lam ≤ 1)
    (S : ∀ n : ℤ, ↥(cfg.active g (bandMom g n)) → Set ℂ)
    (hS : ∀ n i, ∀ z ∈ S n i, lam * (cfg.pl g i.1 / bandMom g n) ≤ bandRho z) :
    ∑' n : ℤ, ENNReal.ofReal (Real.exp (r g * (Scales.d₀' g * n))) *
        ∑ i : ↥(cfg.active g (bandMom g n)),
          (ENNReal.ofReal ((cfg.bandExt g c₀ CZ n).bSum
              (fun j => cfg.pl g j.1 / bandMom g n) i) +
            ⨆ z ∈ S n i, ENNReal.ofReal ((cfg.bandExt g c₀ CZ n).colBound i z)) ≤
      ENNReal.ofReal (Cb c * Real.exp (2 * ((1 - lam) * Scales.T₀ g)) *
          (1 + Scales.T₀ g / Scales.J g) * B / Scales.J g +
        Real.exp (-(1 / 32 * Scales.K g)) * (cfg.HH g + cfg.surplus g + cfg.Pin g) +
        Real.exp (-(1 / 32 * Scales.T₀ g)) * price g (cfg.R g)) := by
  have hg := hs.g_pos
  have hp : ∀ i, 0 < cfg.pl g i := fun i => cfg.pl_pos hg hb h i
  have hJ := Scales.J_pos hg
  have hK := Scales.K_pos hg
  have hT := hs.T_ge
  have hB0 := BoundaryBound.nonneg hb hB
  have hPin := cfg.Pin_nonneg g
  have hSur := cfg.surplus_nonneg g hg hb
  have hHH := cfg.HH_nonneg g
  have hPR : 0 ≤ price g (cfg.R g) := price_nonneg (cfg.R_nonneg g)
  have hpk := packE_pos
  have hcs := Csib_pos hc
  have hCc := Ccnt_nonneg hg
  have hgc : 0 ≤ g / cL := by positivity
  have hpg : (0 : ℝ) ≤ p g := by show (0 : ℝ) ≤ 1 + g; linarith
  refine (tsum_le_tsum fun n => band_le cfg hCZ hθ hτ hp n (by linarith) hl1 (S n)
    (hS n)).trans ?_
  simp only [tsum_add, ENNReal.tsum_mul_left]
  have T1 : ∑' n : ℤ, ENNReal.ofReal (bandMom g n ^ r g) *
      ∑ i : ↥(cfg.active g (bandMom g n)), S1n cfg g lam n i.1 ≤
      ENNReal.ofReal (10 * Csib c * Real.exp ((1 - lam) * Scales.T₀ g) *
        (Scales.T₀ g / Scales.J g ^ 2) * (Real.exp 20 * B)) :=
    near_total_le cfg hb h hc hcL hL1 hs hB hl0 hl1
  have T2 : ∑' n : ℤ, ENNReal.ofReal (bandMom g n ^ r g) *
      ∑ i : ↥(cfg.active g (bandMom g n)), S1f cfg g lam n i.1 ≤
      ENNReal.ofReal (Real.exp (1 / 2) * Real.exp (-(3 / 4 * (Scales.T₀ g / 3))) * packE) *
        (ENNReal.ofReal (Ccnt g) * ∫⁻ y, ENNReal.ofReal (cfg.R g y ^ p g)) :=
    far_total_le cfg hb h hc hs (cfg.measurable_R g hb) (cfg.R_nonneg g)
      (fun n => Config.bandScale (bandMom g n) (cfg.R g))
      (fun n y => mul_nonneg (by positivity) (cfg.R_nonneg g _)) (fun n y => le_rfl) hl0
  have T3 : ∑' n : ℤ, ENNReal.ofReal (bandMom g n ^ r g) *
      ∑ i : ↥(cfg.active g (bandMom g n)), S1z cfg g c₀ CZ lam n i.1 ≤
      ENNReal.ofReal (Real.exp (1 / 2) * Real.exp (-(3 / 4 * (Scales.K g / 16))) * packE) *
        (ENNReal.ofReal (Ccnt g) * ∫⁻ y, ENNReal.ofReal (cfg.Z g CZ y ^ p g)) :=
    far_total_le cfg hb h hc hs (cfg.measurable_Z (g := g) CZ)
      (fun y => cfg.Z_nonneg (g := g) hCZ y) (fun n => (cfg.bandExt g c₀ CZ n).Z)
      (fun n y => mul_nonneg (by positivity) (Zk_nonneg cfg g hCZ n _))
      (fun n y => mul_le_mul_of_nonneg_left (Zk_le_Z cfg hCZ n _) (by positivity)) hl0
  have T4 : ∑' n : ℤ, ENNReal.ofReal (bandMom g n ^ r g) *
      ∑ i : ↥(cfg.active g (bandMom g n)), IZ cfg g CZ lam n i.1 ≤
      ENNReal.ofReal (Real.exp (-(3 * Scales.K g / 32)) * packE) *
        ENNReal.ofReal ((2 * g)⁻¹ * (Cs / Scales.d₀' g * g * (Scales.K g / Scales.J g) ^ 2 *
          (cfg.Pin g + cfg.surplus g) + 1 * g ^ 0 * B)) := by
    calc _ ≤ ∑' n : ℤ, ENNReal.ofReal (bandMom g n ^ r g) *
          (ENNReal.ofReal (Real.exp (-(3 * Scales.K g / 32)) * packE) *
            ∫⁻ x, ENNReal.ofReal (Zk cfg g CZ n x)) :=
          tsum_le_tsum fun n => mul_le_mul_right (Zint_sum_le cfg hb h hc hs hCZ n hl0) _
      _ = ENNReal.ofReal (Real.exp (-(3 * Scales.K g / 32)) * packE) *
          ∑' n : ℤ, ENNReal.ofReal (bandMom g n ^ r g) *
            ∫⁻ x, ENNReal.ofReal (Zk cfg g CZ n x) := by
          rw [← ENNReal.tsum_mul_left]
          congr 1
          funext n
          ring
      _ ≤ _ := mul_le_mul_right (Zk_tsum_le cfg hg hCZ hsm) _
  have T5 : ∑' n : ℤ, ENNReal.ofReal (bandMom g n ^ r g) *
      ∑ i : ↥(cfg.active g (bandMom g n)), IR cfg g c₀ CZ lam n i.1 ≤
      5 * ENNReal.ofReal (4 * profC (19 / 10) / cL * Real.exp (-(19 / 360 * Scales.K g)) *
          cfg.surplus g +
        4 * profC (19 / 10) / cL * Real.exp (-(19 / 160 * Scales.T₀ g)) * price g (cfg.R g) +
        2 * (2 * Real.exp 1) ^ (3 / 2 : ℝ) * (g / cL) * Real.exp (-(Scales.K g / 9)) *
          cfg.HH g +
        2 * Real.exp 2 * Real.exp (2 * ((1 - lam) * Scales.T₀ g)) * gmass g *
          (Real.exp 20 * B)) :=
    res_total_le cfg hb h hcL hL1 hs hB hprof hl0 hl1
  have hRint : ∫⁻ y, ENNReal.ofReal (cfg.R g y ^ p g) ≤
      ENNReal.ofReal (price g (cfg.R g) * (g / cL)) := by
    have hR := cfg.isPot_R g hb
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_rpow_p hg hR.nonneg hR.memLp)
      (Eventually.of_forall fun y => Real.rpow_nonneg (cfg.R_nonneg g y) _)]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_L1 hg hcL hL1 (price_eq g (cfg.R g)).ge hPR)
  have hZint : ∫⁻ y, ENNReal.ofReal (cfg.Z g CZ y ^ p g) ≤
      ENNReal.ofReal ((Cz * (Scales.K g / Scales.J g) ^ (2 * p g) * cfg.Pin g + 1 * g ^ 0 * B) *
        (g / cL)) := by
    have hZ := cfg.isPot_four_Z (g := g) hCZ
    have hP4 : 0 ≤ price g (fun y => 4 * cfg.Z g CZ y) := price_nonneg hZ.nonneg
    calc ∫⁻ y, ENNReal.ofReal (cfg.Z g CZ y ^ p g) ≤
          ∫⁻ y, ENNReal.ofReal ((4 * cfg.Z g CZ y) ^ p g) :=
          lintegral_mono fun y => ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
            (cfg.Z_nonneg hCZ y) (by linarith [cfg.Z_nonneg (g := g) hCZ y]) hpg)
      _ = ENNReal.ofReal (∫ y, (4 * cfg.Z g CZ y) ^ p g) :=
          (ofReal_integral_eq_lintegral_ofReal (integrable_rpow_p hg hZ.nonneg hZ.memLp)
            (Eventually.of_forall fun y => Real.rpow_nonneg (hZ.nonneg y) _)).symm
      _ ≤ ENNReal.ofReal (price g (fun y => 4 * cfg.Z g CZ y) * (g / cL)) :=
          ENNReal.ofReal_le_ofReal (le_mul_of_L1 hg hcL hL1 (price_eq g _).ge hP4)
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hzc hgc)
  have hE1 : Real.exp ((1 - lam) * Scales.T₀ g) ≤ Real.exp (2 * ((1 - lam) * Scales.T₀ g)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hE2 : 1 ≤ Real.exp (2 * ((1 - lam) * Scales.T₀ g)) := Real.one_le_exp (by nlinarith)
  set E2 := Real.exp (2 * ((1 - lam) * Scales.T₀ g)) with hE2def
  set eK := Real.exp (-(1 / 32 * Scales.K g)) with heK
  set eT := Real.exp (-(1 / 32 * Scales.T₀ g)) with heT
  set BJ := B / Scales.J g with hBJ
  set TJ := Scales.T₀ g / Scales.J g with hTJ
  have hBJ0 : 0 ≤ BJ := div_nonneg hB0 hJ.le
  have hTJ0 : 0 ≤ TJ := div_nonneg (by linarith) hJ.le
  have heK0 : 0 ≤ eK := (Real.exp_pos _).le
  have heT0 : 0 ≤ eT := (Real.exp_pos _).le
  have h2 : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have h4 : ENNReal.ofReal 4 = 4 := ENNReal.ofReal_ofNat 4
  have h20 : ENNReal.ofReal 20 = 20 := ENNReal.ofReal_ofNat 20
  have B1 : 2 * (∑' n : ℤ, ENNReal.ofReal (bandMom g n ^ r g) *
      ∑ i : ↥(cfg.active g (bandMom g n)), S1n cfg g lam n i.1) ≤
      ENNReal.ofReal (20 * Csib c * Real.exp 20 * E2 * (TJ * BJ)) := by
    refine (mul_le_mul_right T1 _).trans ?_
    rw [← h2, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc 2 * (10 * Csib c * Real.exp ((1 - lam) * Scales.T₀ g) *
          (Scales.T₀ g / Scales.J g ^ 2) * (Real.exp 20 * B)) =
          20 * Csib c * Real.exp 20 * Real.exp ((1 - lam) * Scales.T₀ g) * (TJ * BJ) := by
          rw [hTJ, hBJ]; ring
      _ ≤ _ := by gcongr
  have B2 : 2 * (∑' n : ℤ, ENNReal.ofReal (bandMom g n ^ r g) *
      ∑ i : ↥(cfg.active g (bandMom g n)), S1f cfg g lam n i.1) ≤
      ENNReal.ofReal (1 / 4 * eT * price g (cfg.R g)) := by
    have hf : 0 ≤ Real.exp (1 / 2) * Real.exp (-(3 / 4 * (Scales.T₀ g / 3))) * packE :=
      mul_nonneg (by positivity) hpk.le
    refine (mul_le_mul_right (T2.trans (mul_le_mul_right (mul_le_mul_right hRint _) _)) _).trans ?_
    rw [← ENNReal.ofReal_mul hCc, ← ENNReal.ofReal_mul hf, ← h2, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = (2 * (Real.exp (1 / 2) * Real.exp (-(3 / 4 * (Scales.T₀ g / 3))) * packE) *
          Ccnt g * (g / cL)) * price g (cfg.R g) := by ring
      _ ≤ (1 / 4 * eT) * price g (cfg.R g) := mul_le_mul_of_nonneg_right hN.rF hPR
  have B3 : 2 * (∑' n : ℤ, ENNReal.ofReal (bandMom g n ^ r g) *
      ∑ i : ↥(cfg.active g (bandMom g n)), S1z cfg g c₀ CZ lam n i.1) ≤
      ENNReal.ofReal (1 / 8 * eK * cfg.Pin g + BJ) := by
    have hf : 0 ≤ Real.exp (1 / 2) * Real.exp (-(3 / 4 * (Scales.K g / 16))) * packE :=
      mul_nonneg (by positivity) hpk.le
    refine (mul_le_mul_right (T3.trans (mul_le_mul_right (mul_le_mul_right hZint _) _)) _).trans ?_
    rw [← ENNReal.ofReal_mul hCc, ← ENNReal.ofReal_mul hf, ← h2, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = (2 * (Real.exp (1 / 2) * Real.exp (-(3 / 4 * (Scales.K g / 16))) * packE) *
          Ccnt g * (g / cL) * Cz * (Scales.K g / Scales.J g) ^ (2 * p g)) * cfg.Pin g +
          (2 * (Real.exp (1 / 2) * Real.exp (-(3 / 4 * (Scales.K g / 16))) * packE) *
          Ccnt g * (g / cL)) * B := by ring
      _ ≤ (1 / 8 * eK) * cfg.Pin g + (1 / Scales.J g) * B :=
          add_le_add (mul_le_mul_of_nonneg_right hN.zP hPin) (mul_le_mul_of_nonneg_right hN.zB hB0)
      _ = _ := by rw [hBJ]; ring
  have B4 : 4 * (∑' n : ℤ, ENNReal.ofReal (bandMom g n ^ r g) *
      ∑ i : ↥(cfg.active g (bandMom g n)), IZ cfg g CZ lam n i.1) ≤
      ENNReal.ofReal (1 / 8 * eK * (cfg.Pin g + cfg.surplus g) + BJ) := by
    have hf : 0 ≤ Real.exp (-(3 * Scales.K g / 32)) * packE := mul_nonneg (by positivity) hpk.le
    refine (mul_le_mul_right T4 _).trans ?_
    rw [← ENNReal.ofReal_mul hf, ← h4, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = (4 * (Real.exp (-(3 * Scales.K g / 32)) * packE) * (2 * g)⁻¹ *
          (Cs / Scales.d₀' g * g * (Scales.K g / Scales.J g) ^ 2)) *
          (cfg.Pin g + cfg.surplus g) +
          (4 * (Real.exp (-(3 * Scales.K g / 32)) * packE) * (2 * g)⁻¹) * B := by ring
      _ ≤ (1 / 8 * eK) * (cfg.Pin g + cfg.surplus g) + (1 / Scales.J g) * B :=
          add_le_add (mul_le_mul_of_nonneg_right hN.sP (by linarith))
            (mul_le_mul_of_nonneg_right hN.sB hB0)
      _ = _ := by rw [hBJ]; ring
  have B5 : 4 * (∑' n : ℤ, ENNReal.ofReal (bandMom g n ^ r g) *
      ∑ i : ↥(cfg.active g (bandMom g n)), IR cfg g c₀ CZ lam n i.1) ≤
      ENNReal.ofReal (1 / 8 * eK * cfg.surplus g + 1 / 4 * eT * price g (cfg.R g) +
        1 / 8 * eK * cfg.HH g + E2 * BJ) := by
    refine (mul_le_mul_right T5 _).trans ?_
    rw [← mul_assoc, show (4 : ℝ≥0∞) * 5 = 20 by norm_num, ← h20,
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hgm : 0 ≤ gmass g := by unfold gmass; positivity
    calc _ = (20 * (4 * profC (19 / 10) / cL * Real.exp (-(19 / 360 * Scales.K g)))) *
            cfg.surplus g +
          (20 * (4 * profC (19 / 10) / cL * Real.exp (-(19 / 160 * Scales.T₀ g)))) *
            price g (cfg.R g) +
          (20 * (2 * (2 * Real.exp 1) ^ (3 / 2 : ℝ) * (g / cL) *
            Real.exp (-(Scales.K g / 9)))) * cfg.HH g +
          E2 * ((20 * (2 * Real.exp 2 * gmass g * Real.exp 20)) * B) := by ring
      _ ≤ (1 / 8 * eK) * cfg.surplus g + (1 / 4 * eT) * price g (cfg.R g) +
          (1 / 8 * eK) * cfg.HH g + E2 * ((1 / Scales.J g) * B) :=
          add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hN.rS hSur)
            (mul_le_mul_of_nonneg_right hN.rR hPR)) (mul_le_mul_of_nonneg_right hN.rH hHH))
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN.rB hB0)
              (le_trans zero_le_one hE2))
      _ = _ := by rw [hBJ]; ring
  have hb1 : 0 ≤ 20 * Csib c * Real.exp 20 * E2 * (TJ * BJ) := by positivity
  have hb2 : 0 ≤ 1 / 4 * eT * price g (cfg.R g) := by positivity
  have hb3 : 0 ≤ 1 / 8 * eK * cfg.Pin g + BJ := by positivity
  have hb4 : 0 ≤ 1 / 8 * eK * (cfg.Pin g + cfg.surplus g) + BJ := by positivity
  have hb5 : 0 ≤ 1 / 8 * eK * cfg.surplus g + 1 / 4 * eT * price g (cfg.R g) +
      1 / 8 * eK * cfg.HH g + E2 * BJ := by positivity
  refine (add_le_add (add_le_add (add_le_add (add_le_add B1 B2) B3) B4) B5).trans ?_
  rw [← ENNReal.ofReal_add hb1 hb2, ← ENNReal.ofReal_add (add_nonneg hb1 hb2) hb3,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg hb1 hb2) hb3) hb4,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg hb1 hb2) hb3) hb4) hb5]
  refine ENNReal.ofReal_le_ofReal ?_
  have htarget : Cb c * E2 * (1 + Scales.T₀ g / Scales.J g) * B / Scales.J g =
      20 * Csib c * Real.exp 20 * E2 * BJ + 20 * Csib c * Real.exp 20 * E2 * (TJ * BJ) +
        3 * E2 * BJ + 3 * E2 * (TJ * BJ) := by
    rw [hBJ, hTJ, Cb]; ring
  have hEB : BJ ≤ E2 * BJ := by nlinarith
  have hx1 : 0 ≤ Csib c * Real.exp 20 * E2 * BJ := by positivity
  have hx2 : 0 ≤ E2 * (TJ * BJ) := by positivity
  rw [htarget]
  nlinarith [mul_nonneg heK0 hPin, mul_nonneg heK0 hSur, mul_nonneg heK0 hHH,
    mul_nonneg heT0 hPR]

end Band

/-! ### Small couplings -/

section Asymptotics

theorem ev_exp_K {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ g in 𝓝[>] 0, Real.exp (-(b * Scales.K g)) ≤ ε * g ^ 25 := by
  filter_upwards [eventually_le_of_tendsto (tendsto_rpow_mul_exp_neg_rpow (-25)
    (a := 39 / 1000) (b := b) (by norm_num) hb) hε, self_mem_nhdsWithin]
    with g hg (hg0 : 0 < g)
  have h' : g ^ (-25 : ℝ) * Real.exp (-(b * Scales.K g)) ≤ ε := hg
  have h25 : g ^ (-25 : ℝ) = (g ^ 25)⁻¹ := by
    rw [Real.rpow_neg hg0.le]; norm_cast
  rw [h25] at h'
  have hp : 0 < g ^ 25 := pow_pos hg0 25
  calc Real.exp (-(b * Scales.K g)) =
        g ^ 25 * ((g ^ 25)⁻¹ * Real.exp (-(b * Scales.K g))) := by
        rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
    _ ≤ g ^ 25 * ε := mul_le_mul_of_nonneg_left h' hp.le
    _ = ε * g ^ 25 := mul_comm _ _

theorem ev_exp_T {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ g in 𝓝[>] 0, Real.exp (-(b * Scales.T₀ g)) ≤ ε * g ^ 25 := by
  filter_upwards [eventually_le_of_tendsto (tendsto_rpow_mul_exp_neg_rpow (-25)
    (a := 58 / 1000) (b := b) (by norm_num) hb) hε, self_mem_nhdsWithin]
    with g hg (hg0 : 0 < g)
  have h' : g ^ (-25 : ℝ) * Real.exp (-(b * Scales.T₀ g)) ≤ ε := hg
  have h25 : g ^ (-25 : ℝ) = (g ^ 25)⁻¹ := by
    rw [Real.rpow_neg hg0.le]; norm_cast
  rw [h25] at h'
  have hp : 0 < g ^ 25 := pow_pos hg0 25
  calc Real.exp (-(b * Scales.T₀ g)) =
        g ^ 25 * ((g ^ 25)⁻¹ * Real.exp (-(b * Scales.T₀ g))) := by
        rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
    _ ≤ g ^ 25 * ε := mul_le_mul_of_nonneg_left h' hp.le
    _ = ε * g ^ 25 := mul_comm _ _

theorem mul_inv_pow_le {A ε g : ℝ} (hg : 0 < g) (h : A ≤ ε * g ^ 25) :
    A * (g ^ 24)⁻¹ ≤ ε * g := by
  have hp : 0 < g ^ 24 := pow_pos hg 24
  rw [← div_eq_mul_inv, div_le_iff₀ hp]
  calc A ≤ ε * g ^ 25 := h
    _ = ε * g * g ^ 24 := by ring

theorem final_scalar {M θ g : ℝ} (hM : 0 ≤ M) (hθ : 0 ≤ θ) (hg : 0 ≤ g) :
    M * (θ / (M + 1) * g) ≤ θ * g := by
  have h1 : M * (θ / (M + 1)) ≤ θ := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  calc M * (θ / (M + 1) * g) = M * (θ / (M + 1)) * g := by ring
    _ ≤ θ * g := mul_le_mul_of_nonneg_right h1 hg

theorem one_le_J {g : ℝ} (hg : 0 < g) (hg1 : g < 1) : 1 ≤ Scales.J g :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1.le (by norm_num)

theorem g_mul_J_le {g : ℝ} (hg : 0 < g) (hg1 : g < 1) : g * Scales.J g ≤ 1 := by
  have h : Scales.J g ≤ g⁻¹ := by
    have := Real.rpow_le_rpow_of_exponent_ge hg hg1.le
      (show (-1 : ℝ) ≤ -(50 / 1000) by norm_num)
    rwa [Real.rpow_neg_one] at this
  calc g * Scales.J g ≤ g * g⁻¹ := mul_le_mul_of_nonneg_left h hg.le
    _ = 1 := mul_inv_cancel₀ hg.ne'

theorem g_mul_T_le {g : ℝ} (hg : 0 < g) (hg1 : g < 1) : g * Scales.T₀ g ≤ 1 := by
  have h : Scales.T₀ g ≤ g⁻¹ := by
    have := Real.rpow_le_rpow_of_exponent_ge hg hg1.le
      (show (-1 : ℝ) ≤ -(58 / 1000) by norm_num)
    rwa [Real.rpow_neg_one] at this
  calc g * Scales.T₀ g ≤ g * g⁻¹ := mul_le_mul_of_nonneg_left h hg.le
    _ = 1 := mul_inv_cancel₀ hg.ne'

theorem g_le_d {g : ℝ} (hg : 0 < g) (hg1 : g < 1) : g ≤ Scales.d₀' g := by
  have := Real.rpow_le_rpow_of_exponent_ge hg hg1.le (show (30 / 1000 : ℝ) ≤ 1 by norm_num)
  rwa [Real.rpow_one] at this

theorem inv_le_inv_pow {g : ℝ} (hg : 0 < g) (hg1 : g < 1) : g⁻¹ ≤ (g ^ 24)⁻¹ :=
  inv_anti₀ (pow_pos hg 24) (pow_le_of_le_one hg.le hg1.le (by norm_num))

theorem one_le_inv_pow {g : ℝ} (hg : 0 < g) (hg1 : g < 1) : 1 ≤ (g ^ 24)⁻¹ :=
  (one_le_inv₀ (pow_pos hg 24)).2 (pow_le_one₀ hg.le hg1.le)

/-- `Ccnt γ · γ ≤ 8 γ^{-24}` for small `γ`. -/
theorem Ccnt_mul_le {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1 / 20) : Ccnt g * g ≤ 8 * (g ^ 24)⁻¹ := by
  have hg1' : g < 1 := by linarith
  have hd0 := Scales.d₀'_pos hg
  have hdg := g_le_d hg hg1'
  have hd1 : Scales.d₀' g ≤ 1 := Real.rpow_le_one hg.le hg1'.le (by norm_num)
  set x := g * Scales.d₀' g with hx
  have hx0 : 0 < x := mul_pos hg hd0
  have hx1 : x ≤ 1 := by
    calc x = g * Scales.d₀' g := rfl
      _ ≤ 1 * 1 := mul_le_mul hg1'.le hd1 hd0.le zero_le_one
      _ = 1 := one_mul 1
  have hxg : g ^ 2 ≤ x := by
    calc g ^ 2 = g * g := sq g
      _ ≤ g * Scales.d₀' g := mul_le_mul_of_nonneg_left hdg hg.le
  have hD : x / 2 ≤ 1 - Real.exp (-x) := by
    have h1 := Real.add_one_le_exp x
    have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos (-x)
    have h4 : Real.exp (-x) * (x + 1) ≤ 1 := by
      calc _ ≤ Real.exp (-x) * Real.exp x := mul_le_mul_of_nonneg_left h1 h3.le
        _ = 1 := h2
    nlinarith [mul_nonneg hx0.le (sub_nonneg.2 hx1)]
  have hD0 : 0 < 1 - Real.exp (-x) := by linarith
  have hA : (2 : ℝ) ^ (1 + g / 2) ≤ 4 := by
    have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
      (show 1 + g / 2 ≤ 2 by linarith)
    have e : (2 : ℝ) ^ (2 : ℝ) = 4 := by rw [Real.rpow_two]; norm_num
    rwa [e] at h
  have hP : ((g ^ 20) ^ (1 + g))⁻¹ * g ^ 21 ≤ 1 := by
    have e : (g ^ 20) ^ (1 + g) = g ^ (20 * (1 + g)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]; norm_num
    have h21 : g ^ (21 : ℝ) ≤ g ^ (20 * (1 + g)) :=
      Real.rpow_le_rpow_of_exponent_ge hg hg1'.le (by linarith)
    have e21 : g ^ (21 : ℝ) = g ^ 21 := by norm_cast
    rw [e21] at h21
    rw [e, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hg _), mul_one]
    exact h21
  have hAP : (2 : ℝ) ^ (1 + g / 2) * ((g ^ 20) ^ (1 + g))⁻¹ * g ^ 25 ≤ 4 * g ^ 2 := by
    have hP0 : 0 ≤ ((g ^ 20) ^ (1 + g))⁻¹ * g ^ 21 := by positivity
    have hg4 : g ^ 4 ≤ g ^ 2 := pow_le_pow_of_le_one hg.le hg1'.le (by norm_num)
    calc _ = (2 : ℝ) ^ (1 + g / 2) * (((g ^ 20) ^ (1 + g))⁻¹ * g ^ 21) * g ^ 4 := by ring
      _ ≤ 4 * 1 * g ^ 2 :=
          mul_le_mul (mul_le_mul hA hP hP0 (by norm_num)) hg4 (by positivity) (by norm_num)
      _ = 4 * g ^ 2 := by ring
  have hkey : (2 : ℝ) ^ (1 + g / 2) * ((g ^ 20) ^ (1 + g))⁻¹ * g * g ^ 24 ≤
      8 * (1 - Real.exp (-x)) := by
    calc _ = (2 : ℝ) ^ (1 + g / 2) * ((g ^ 20) ^ (1 + g))⁻¹ * g ^ 25 := by ring
      _ ≤ 4 * g ^ 2 := hAP
      _ ≤ 8 * (1 - Real.exp (-x)) := by linarith
  have hp24 : 0 < g ^ 24 := pow_pos hg 24
  unfold Ccnt
  rw [← hx, div_mul_eq_mul_div, div_le_iff₀ hD0]
  calc (2 : ℝ) ^ (1 + g / 2) * ((g ^ 20) ^ (1 + g))⁻¹ * g =
        ((2 : ℝ) ^ (1 + g / 2) * ((g ^ 20) ^ (1 + g))⁻¹ * g * g ^ 24) * (g ^ 24)⁻¹ := by
        rw [mul_assoc _ (g ^ 24), mul_inv_cancel₀ hp24.ne', mul_one]
    _ ≤ (8 * (1 - Real.exp (-x))) * (g ^ 24)⁻¹ :=
        mul_le_mul_of_nonneg_right hkey (inv_nonneg.2 hp24.le)
    _ = 8 * (g ^ 24)⁻¹ * (1 - Real.exp (-x)) := by ring

theorem gmass_J_le {g : ℝ} (hg : 0 < g) (hg1 : g < 1) : gmass g * Scales.J g ≤ 18 * Real.pi * g := by
  have hT := g_mul_T_le hg hg1
  have hJg := g_mul_J_le hg hg1
  have hT0 := Scales.T₀_pos hg
  have hJ := Scales.J_pos hg
  have hu : 0 ≤ (Scales.T₀ g / 3 + 2) * g := by positivity
  have hu3 : (Scales.T₀ g / 3 + 2) * g ≤ 3 := by nlinarith
  have hg17 : g ^ 17 ≤ g := pow_le_of_le_one hg.le hg1.le (by norm_num)
  unfold gmass
  calc (Scales.T₀ g / 3 + 2) ^ 2 * Real.pi * (2 * g ^ 20) * Scales.J g =
        ((Scales.T₀ g / 3 + 2) * g) ^ 2 * (g * Scales.J g) * (2 * Real.pi * g ^ 17) := by ring
    _ ≤ 3 ^ 2 * 1 * (2 * Real.pi * g ^ 17) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hu hu3 2) hJg
          (by positivity) (by norm_num)) (by positivity)
    _ = 18 * Real.pi * g ^ 17 := by ring
    _ ≤ 18 * Real.pi * g := mul_le_mul_of_nonneg_left hg17 (by positivity)

theorem ev_zP {cL Cz : ℝ} (hcL : 0 < cL) (hCz : 0 ≤ Cz) : ∀ᶠ g in 𝓝[>] 0,
    2 * (Real.exp (1 / 2) * Real.exp (-(3 / 4 * (Scales.K g / 16))) * packE) * Ccnt g *
      (g / cL) * Cz * (Scales.K g / Scales.J g) ^ (2 * p g) ≤
    1 / 8 * Real.exp (-(1 / 32 * Scales.K g)) := by
  have hpk := packE_pos
  set M := 16 * Real.exp (1 / 2) * packE * Cz / cL with hM
  have hM0 : 0 ≤ M := by positivity
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 20 by norm_num),
    ev_exp_K (b := 1 / 64) (ε := 1 / 8 / (M + 1)) (by norm_num) (by positivity)]
    with g (hg : 0 < g) hg1 hA
  obtain ⟨-, hg1⟩ := hg1
  have hg1' : g < 1 := by linarith
  have hK := Scales.K_pos hg
  have hJ := Scales.J_pos hg
  have hCc := Ccnt_nonneg hg
  have hCcg := Ccnt_mul_le hg hg1.le
  have hKJ1 : (Scales.K g / Scales.J g) ^ (2 * p g) ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one hJ).2 (Scales.K_lt_J hg hg1').le)
      (by show (0 : ℝ) ≤ 2 * (1 + g); linarith)
  have hAu := mul_inv_pow_le hg hA
  have e1 : Real.exp (-(3 / 4 * (Scales.K g / 16))) =
      Real.exp (-(1 / 64 * Scales.K g)) * Real.exp (-(1 / 32 * Scales.K g)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hY := Real.exp_pos (-(1 / 32 * Scales.K g))
  calc _ = (2 * Real.exp (1 / 2) * packE * Cz / cL * Real.exp (-(1 / 32 * Scales.K g))) *
        ((Scales.K g / Scales.J g) ^ (2 * p g) *
          ((Ccnt g * g) * Real.exp (-(1 / 64 * Scales.K g)))) := by rw [e1]; ring
    _ ≤ (2 * Real.exp (1 / 2) * packE * Cz / cL * Real.exp (-(1 / 32 * Scales.K g))) *
        (1 * ((8 * (g ^ 24)⁻¹) * Real.exp (-(1 / 64 * Scales.K g)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hKJ1
          (mul_le_mul_of_nonneg_right hCcg (Real.exp_pos _).le) (by positivity) zero_le_one)
          (by positivity)
    _ = M * (Real.exp (-(1 / 64 * Scales.K g)) * (g ^ 24)⁻¹) *
        Real.exp (-(1 / 32 * Scales.K g)) := by rw [hM]; ring
    _ ≤ M * (1 / 8 / (M + 1) * g) * Real.exp (-(1 / 32 * Scales.K g)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAu hM0) hY.le
    _ ≤ 1 / 8 * g * Real.exp (-(1 / 32 * Scales.K g)) :=
        mul_le_mul_of_nonneg_right (final_scalar hM0 (by norm_num) hg.le) hY.le
    _ ≤ 1 / 8 * Real.exp (-(1 / 32 * Scales.K g)) :=
        mul_le_mul_of_nonneg_right (by linarith) hY.le

theorem ev_zB {cL : ℝ} (hcL : 0 < cL) : ∀ᶠ g in 𝓝[>] 0,
    2 * (Real.exp (1 / 2) * Real.exp (-(3 / 4 * (Scales.K g / 16))) * packE) * Ccnt g *
      (g / cL) ≤ 1 / Scales.J g := by
  have hpk := packE_pos
  set M := 16 * Real.exp (1 / 2) * packE / cL with hM
  have hM0 : 0 ≤ M := by positivity
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 20 by norm_num),
    ev_exp_K (b := 1 / 64) (ε := 1 / (M + 1)) (by norm_num) (by positivity)]
    with g (hg : 0 < g) hg1 hA
  obtain ⟨-, hg1⟩ := hg1
  have hg1' : g < 1 := by linarith
  have hK := Scales.K_pos hg
  have hJ := Scales.J_pos hg
  have hCc := Ccnt_nonneg hg
  have hCcg := Ccnt_mul_le hg hg1.le
  have hAu := mul_inv_pow_le hg hA
  have hex : Real.exp (-(3 / 4 * (Scales.K g / 16))) ≤ Real.exp (-(1 / 64 * Scales.K g)) :=
    Real.exp_le_exp.2 (by nlinarith)
  calc _ = (2 * Real.exp (1 / 2) * packE / cL) *
        ((Ccnt g * g) * Real.exp (-(3 / 4 * (Scales.K g / 16)))) := by ring
    _ ≤ (2 * Real.exp (1 / 2) * packE / cL) *
        ((8 * (g ^ 24)⁻¹) * Real.exp (-(1 / 64 * Scales.K g))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hCcg hex (Real.exp_pos _).le (by positivity))
          (by positivity)
    _ = M * (Real.exp (-(1 / 64 * Scales.K g)) * (g ^ 24)⁻¹) := by rw [hM]; ring
    _ ≤ M * (1 / (M + 1) * g) := mul_le_mul_of_nonneg_left hAu hM0
    _ ≤ 1 * g := final_scalar hM0 zero_le_one hg.le
    _ ≤ 1 / Scales.J g := by
        rw [one_mul, le_div_iff₀ hJ]; exact g_mul_J_le hg hg1'

theorem ev_rF {cL : ℝ} (hcL : 0 < cL) : ∀ᶠ g in 𝓝[>] 0,
    2 * (Real.exp (1 / 2) * Real.exp (-(3 / 4 * (Scales.T₀ g / 3))) * packE) * Ccnt g *
      (g / cL) ≤ 1 / 4 * Real.exp (-(1 / 32 * Scales.T₀ g)) := by
  have hpk := packE_pos
  set M := 16 * Real.exp (1 / 2) * packE / cL with hM
  have hM0 : 0 ≤ M := by positivity
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 20 by norm_num),
    ev_exp_T (b := 7 / 80) (ε := 1 / 4 / (M + 1)) (by norm_num) (by positivity)]
    with g (hg : 0 < g) hg1 hA
  obtain ⟨-, hg1⟩ := hg1
  have hT := Scales.T₀_pos hg
  have hCc := Ccnt_nonneg hg
  have hCcg := Ccnt_mul_le hg hg1.le
  have hAu := mul_inv_pow_le hg hA
  have e1 : Real.exp (-(3 / 4 * (Scales.T₀ g / 3))) =
      Real.exp (-(7 / 32 * Scales.T₀ g)) * Real.exp (-(1 / 32 * Scales.T₀ g)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hex : Real.exp (-(7 / 32 * Scales.T₀ g)) ≤ Real.exp (-(7 / 80 * Scales.T₀ g)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hY := Real.exp_pos (-(1 / 32 * Scales.T₀ g))
  calc _ = (2 * Real.exp (1 / 2) * packE / cL * Real.exp (-(1 / 32 * Scales.T₀ g))) *
        ((Ccnt g * g) * Real.exp (-(7 / 32 * Scales.T₀ g))) := by rw [e1]; ring
    _ ≤ (2 * Real.exp (1 / 2) * packE / cL * Real.exp (-(1 / 32 * Scales.T₀ g))) *
        ((8 * (g ^ 24)⁻¹) * Real.exp (-(7 / 80 * Scales.T₀ g))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hCcg hex (Real.exp_pos _).le (by positivity))
          (by positivity)
    _ = M * (Real.exp (-(7 / 80 * Scales.T₀ g)) * (g ^ 24)⁻¹) *
        Real.exp (-(1 / 32 * Scales.T₀ g)) := by rw [hM]; ring
    _ ≤ M * (1 / 4 / (M + 1) * g) * Real.exp (-(1 / 32 * Scales.T₀ g)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAu hM0) hY.le
    _ ≤ 1 / 4 * g * Real.exp (-(1 / 32 * Scales.T₀ g)) :=
        mul_le_mul_of_nonneg_right (final_scalar hM0 (by norm_num) hg.le) hY.le
    _ ≤ 1 / 4 * Real.exp (-(1 / 32 * Scales.T₀ g)) :=
        mul_le_mul_of_nonneg_right (by linarith) hY.le

theorem ev_sP {Cs : ℝ} (hCs : 0 ≤ Cs) : ∀ᶠ g in 𝓝[>] 0,
    4 * (Real.exp (-(3 * Scales.K g / 32)) * packE) * (2 * g)⁻¹ *
      (Cs / Scales.d₀' g * g * (Scales.K g / Scales.J g) ^ 2) ≤
    1 / 8 * Real.exp (-(1 / 32 * Scales.K g)) := by
  have hpk := packE_pos
  set M := 2 * packE * Cs with hM
  have hM0 : 0 ≤ M := by positivity
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 20 by norm_num),
    ev_exp_K (b := 1 / 64) (ε := 1 / 8 / (M + 1)) (by norm_num) (by positivity)]
    with g (hg : 0 < g) hg1 hA
  obtain ⟨-, hg1⟩ := hg1
  have hg1' : g < 1 := by linarith
  have hK := Scales.K_pos hg
  have hJ := Scales.J_pos hg
  have hd := Scales.d₀'_pos hg
  have hAu := mul_inv_pow_le hg hA
  have hKJ0 : 0 ≤ Scales.K g / Scales.J g := by positivity
  have hKJ1 : (Scales.K g / Scales.J g) ^ 2 ≤ 1 :=
    pow_le_one₀ hKJ0 ((div_le_one hJ).2 (Scales.K_lt_J hg hg1').le)
  have hdinv : (Scales.d₀' g)⁻¹ ≤ (g ^ 24)⁻¹ :=
    (inv_anti₀ hg (g_le_d hg hg1')).trans (inv_le_inv_pow hg hg1')
  have e1 : Real.exp (-(3 * Scales.K g / 32)) =
      Real.exp (-(1 / 16 * Scales.K g)) * Real.exp (-(1 / 32 * Scales.K g)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hex : Real.exp (-(1 / 16 * Scales.K g)) ≤ Real.exp (-(1 / 64 * Scales.K g)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hY := Real.exp_pos (-(1 / 32 * Scales.K g))
  have e0 : 4 * (Real.exp (-(3 * Scales.K g / 32)) * packE) * (2 * g)⁻¹ *
      (Cs / Scales.d₀' g * g * (Scales.K g / Scales.J g) ^ 2) =
      (2 * packE * Cs * Real.exp (-(1 / 32 * Scales.K g))) *
        ((Scales.K g / Scales.J g) ^ 2 *
          ((Scales.d₀' g)⁻¹ * Real.exp (-(1 / 16 * Scales.K g)))) := by
    rw [e1]; field_simp; ring
  rw [e0]
  calc _ ≤ (2 * packE * Cs * Real.exp (-(1 / 32 * Scales.K g))) *
        (1 * ((g ^ 24)⁻¹ * Real.exp (-(1 / 64 * Scales.K g)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hKJ1 (mul_le_mul hdinv hex (Real.exp_pos _).le
          (by positivity)) (by positivity) zero_le_one) (by positivity)
    _ = M * (Real.exp (-(1 / 64 * Scales.K g)) * (g ^ 24)⁻¹) *
        Real.exp (-(1 / 32 * Scales.K g)) := by rw [hM]; ring
    _ ≤ M * (1 / 8 / (M + 1) * g) * Real.exp (-(1 / 32 * Scales.K g)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAu hM0) hY.le
    _ ≤ 1 / 8 * g * Real.exp (-(1 / 32 * Scales.K g)) :=
        mul_le_mul_of_nonneg_right (final_scalar hM0 (by norm_num) hg.le) hY.le
    _ ≤ 1 / 8 * Real.exp (-(1 / 32 * Scales.K g)) :=
        mul_le_mul_of_nonneg_right (by linarith) hY.le

theorem ev_sB : ∀ᶠ g in 𝓝[>] 0,
    4 * (Real.exp (-(3 * Scales.K g / 32)) * packE) * (2 * g)⁻¹ ≤ 1 / Scales.J g := by
  have hpk := packE_pos
  set M := 2 * packE with hM
  have hM0 : 0 ≤ M := by positivity
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 20 by norm_num),
    ev_exp_K (b := 1 / 64) (ε := 1 / (M + 1)) (by norm_num) (by positivity)]
    with g (hg : 0 < g) hg1 hA
  obtain ⟨-, hg1⟩ := hg1
  have hg1' : g < 1 := by linarith
  have hK := Scales.K_pos hg
  have hJ := Scales.J_pos hg
  have hAu := mul_inv_pow_le hg hA
  have hex : Real.exp (-(3 * Scales.K g / 32)) ≤ Real.exp (-(1 / 64 * Scales.K g)) :=
    Real.exp_le_exp.2 (by nlinarith)
  calc _ = 2 * packE * (g⁻¹ * Real.exp (-(3 * Scales.K g / 32))) := by ring
    _ ≤ 2 * packE * ((g ^ 24)⁻¹ * Real.exp (-(1 / 64 * Scales.K g))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (inv_le_inv_pow hg hg1') hex (Real.exp_pos _).le
          (by positivity)) (by positivity)
    _ = M * (Real.exp (-(1 / 64 * Scales.K g)) * (g ^ 24)⁻¹) := by rw [hM]; ring
    _ ≤ M * (1 / (M + 1) * g) := mul_le_mul_of_nonneg_left hAu hM0
    _ ≤ 1 * g := final_scalar hM0 zero_le_one hg.le
    _ ≤ 1 / Scales.J g := by
        rw [one_mul, le_div_iff₀ hJ]; exact g_mul_J_le hg hg1'

theorem ev_rS {cL : ℝ} (hcL : 0 < cL) : ∀ᶠ g in 𝓝[>] 0,
    20 * (4 * profC (19 / 10) / cL * Real.exp (-(19 / 360 * Scales.K g))) ≤
      1 / 8 * Real.exp (-(1 / 32 * Scales.K g)) := by
  have hpc := profC_pos (show (0 : ℝ) < 19 / 10 by norm_num)
  set M := 80 * profC (19 / 10) / cL with hM
  have hM0 : 0 ≤ M := by positivity
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 20 by norm_num),
    ev_exp_K (b := 1 / 64) (ε := 1 / 8 / (M + 1)) (by norm_num) (by positivity)]
    with g (hg : 0 < g) hg1 hA
  obtain ⟨-, hg1⟩ := hg1
  have hg1' : g < 1 := by linarith
  have hK := Scales.K_pos hg
  have hAu := mul_inv_pow_le hg hA
  have hu := one_le_inv_pow hg hg1'
  have e1 : Real.exp (-(19 / 360 * Scales.K g)) =
      Real.exp (-(31 / 1440 * Scales.K g)) * Real.exp (-(1 / 32 * Scales.K g)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hex : Real.exp (-(31 / 1440 * Scales.K g)) ≤
      Real.exp (-(1 / 64 * Scales.K g)) * (g ^ 24)⁻¹ := by
    calc _ ≤ Real.exp (-(1 / 64 * Scales.K g)) * 1 := by
          rw [mul_one]; exact Real.exp_le_exp.2 (by nlinarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
  have hY := Real.exp_pos (-(1 / 32 * Scales.K g))
  calc _ = M * Real.exp (-(31 / 1440 * Scales.K g)) * Real.exp (-(1 / 32 * Scales.K g)) := by
        rw [e1, hM]; ring
    _ ≤ M * (1 / 8 / (M + 1) * g) * Real.exp (-(1 / 32 * Scales.K g)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hex.trans hAu) hM0) hY.le
    _ ≤ 1 / 8 * g * Real.exp (-(1 / 32 * Scales.K g)) :=
        mul_le_mul_of_nonneg_right (final_scalar hM0 (by norm_num) hg.le) hY.le
    _ ≤ 1 / 8 * Real.exp (-(1 / 32 * Scales.K g)) :=
        mul_le_mul_of_nonneg_right (by linarith) hY.le

theorem ev_rR {cL : ℝ} (hcL : 0 < cL) : ∀ᶠ g in 𝓝[>] 0,
    20 * (4 * profC (19 / 10) / cL * Real.exp (-(19 / 160 * Scales.T₀ g))) ≤
      1 / 4 * Real.exp (-(1 / 32 * Scales.T₀ g)) := by
  have hpc := profC_pos (show (0 : ℝ) < 19 / 10 by norm_num)
  set M := 80 * profC (19 / 10) / cL with hM
  have hM0 : 0 ≤ M := by positivity
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 20 by norm_num),
    ev_exp_T (b := 7 / 80) (ε := 1 / 4 / (M + 1)) (by norm_num) (by positivity)]
    with g (hg : 0 < g) hg1 hA
  obtain ⟨-, hg1⟩ := hg1
  have hg1' : g < 1 := by linarith
  have hAu := mul_inv_pow_le hg hA
  have hu := one_le_inv_pow hg hg1'
  have e1 : Real.exp (-(19 / 160 * Scales.T₀ g)) =
      Real.exp (-(7 / 80 * Scales.T₀ g)) * Real.exp (-(1 / 32 * Scales.T₀ g)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hex : Real.exp (-(7 / 80 * Scales.T₀ g)) ≤
      Real.exp (-(7 / 80 * Scales.T₀ g)) * (g ^ 24)⁻¹ := by
    calc _ = Real.exp (-(7 / 80 * Scales.T₀ g)) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
  have hY := Real.exp_pos (-(1 / 32 * Scales.T₀ g))
  calc _ = M * Real.exp (-(7 / 80 * Scales.T₀ g)) * Real.exp (-(1 / 32 * Scales.T₀ g)) := by
        rw [e1, hM]; ring
    _ ≤ M * (1 / 4 / (M + 1) * g) * Real.exp (-(1 / 32 * Scales.T₀ g)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hex.trans hAu) hM0) hY.le
    _ ≤ 1 / 4 * g * Real.exp (-(1 / 32 * Scales.T₀ g)) :=
        mul_le_mul_of_nonneg_right (final_scalar hM0 (by norm_num) hg.le) hY.le
    _ ≤ 1 / 4 * Real.exp (-(1 / 32 * Scales.T₀ g)) :=
        mul_le_mul_of_nonneg_right (by linarith) hY.le

theorem ev_rH {cL : ℝ} (hcL : 0 < cL) : ∀ᶠ g in 𝓝[>] 0,
    20 * (2 * (2 * Real.exp 1) ^ (3 / 2 : ℝ) * (g / cL) * Real.exp (-(Scales.K g / 9))) ≤
      1 / 8 * Real.exp (-(1 / 32 * Scales.K g)) := by
  set M := 40 * (2 * Real.exp 1) ^ (3 / 2 : ℝ) / cL with hM
  have hM0 : 0 ≤ M := by positivity
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 20 by norm_num),
    ev_exp_K (b := 1 / 64) (ε := 1 / 8 / (M + 1)) (by norm_num) (by positivity)]
    with g (hg : 0 < g) hg1 hA
  obtain ⟨-, hg1⟩ := hg1
  have hg1' : g < 1 := by linarith
  have hK := Scales.K_pos hg
  have hAu := mul_inv_pow_le hg hA
  have hu := one_le_inv_pow hg hg1'
  have e1 : Real.exp (-(Scales.K g / 9)) =
      Real.exp (-(23 / 288 * Scales.K g)) * Real.exp (-(1 / 32 * Scales.K g)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hex : g * Real.exp (-(23 / 288 * Scales.K g)) ≤
      Real.exp (-(1 / 64 * Scales.K g)) * (g ^ 24)⁻¹ := by
    calc _ ≤ 1 * Real.exp (-(1 / 64 * Scales.K g)) :=
          mul_le_mul hg1'.le (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le zero_le_one
      _ = Real.exp (-(1 / 64 * Scales.K g)) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
  have hY := Real.exp_pos (-(1 / 32 * Scales.K g))
  calc _ = M * (g * Real.exp (-(23 / 288 * Scales.K g))) *
        Real.exp (-(1 / 32 * Scales.K g)) := by rw [e1, hM]; ring
    _ ≤ M * (1 / 8 / (M + 1) * g) * Real.exp (-(1 / 32 * Scales.K g)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hex.trans hAu) hM0) hY.le
    _ ≤ 1 / 8 * g * Real.exp (-(1 / 32 * Scales.K g)) :=
        mul_le_mul_of_nonneg_right (final_scalar hM0 (by norm_num) hg.le) hY.le
    _ ≤ 1 / 8 * Real.exp (-(1 / 32 * Scales.K g)) :=
        mul_le_mul_of_nonneg_right (by linarith) hY.le

theorem ev_rB : ∀ᶠ g in 𝓝[>] 0,
    20 * (2 * Real.exp 2 * gmass g * Real.exp 20) ≤ 1 / Scales.J g := by
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (720 * Real.pi * Real.exp 22) by positivity)]
    with g (hg : 0 < g) hg1 hg2
  obtain ⟨-, hg1⟩ := hg1
  obtain ⟨-, hg2⟩ := hg2
  have hJ := Scales.J_pos hg
  have hgm := gmass_J_le hg hg1
  have h22 : Real.exp 2 * Real.exp 20 = Real.exp 22 := by rw [← Real.exp_add]; norm_num
  have hc : 720 * Real.pi * Real.exp 22 * g ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hg2; linarith
  rw [le_div_iff₀ hJ]
  calc 20 * (2 * Real.exp 2 * gmass g * Real.exp 20) * Scales.J g =
        40 * (Real.exp 2 * Real.exp 20) * (gmass g * Scales.J g) := by ring
    _ ≤ 40 * (Real.exp 2 * Real.exp 20) * (18 * Real.pi * g) :=
        mul_le_mul_of_nonneg_left hgm (by positivity)
    _ = 720 * Real.pi * Real.exp 22 * g := by rw [h22]; ring
    _ ≤ 1 := hc

theorem eventually_num (c : ℝ) {cL Cz Cs : ℝ} (hcL : 0 < cL) (hCz : 0 ≤ Cz) (hCs : 0 ≤ Cs) :
    ∀ᶠ g in 𝓝[>] 0, Num c cL Cz Cs g := by
  filter_upwards [ev_zP hcL hCz, ev_zB hcL, ev_rF hcL, ev_sP hCs, ev_sB, ev_rS hcL, ev_rR hcL,
    ev_rH hcL, ev_rB] with g h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem eventually_small {c β c₀ cL : ℝ} (hc : 0 < c) (hβ : 0 < β) (hc₀ : 0 < c₀)
    (hcL : 0 < cL) : ∀ᶠ g in 𝓝[>] 0, Small c β c₀ cL g := by
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 3000000 by norm_num),
    eventually_le_of_tendsto (tendsto_rpow_nhdsGT_zero (a := 30 / 1000) (by norm_num))
      (show (0 : ℝ) < 1 / 40 by norm_num),
    Scales.tendsto_T₀.eventually_ge_atTop 100,
    Scales.tendsto_J.eventually_ge_atTop (2 / c),
    Scales.tendsto_J.eventually_ge_atTop 1,
    eventually_le_of_tendsto (tendsto_rpow_mul_exp_neg_rpow (-(58 / 1000)) (a := 50 / 1000)
      (b := c) (by norm_num) hc) (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_le_of_tendsto (tendsto_rpow_mul_exp_neg_rpow 0 (a := 50 / 1000)
      (b := c) (by norm_num) hc) (show (0 : ℝ) < 1 / 20 by norm_num),
    eventually_le_of_tendsto (tendsto_rpow_mul_exp_neg_rpow (-(58 / 1000)) (a := 1)
      (b := 4 * β) (by norm_num) (by positivity)) (show (0 : ℝ) < c / 2 by positivity),
    eventually_le_of_tendsto (tendsto_rpow_mul_exp_neg_rpow (-39) (a := 39 / 1000)
      (b := c₀) (by norm_num) hc₀) (show (0 : ℝ) < cL / 16 by positivity)]
    with g (hg : 0 < g) hg1 hd hT hJc hJ1 he1 he2 he3 he4
  obtain ⟨-, hg1⟩ := hg1
  have he1' : Scales.T₀ g * Real.exp (-(c * Scales.J g)) ≤ 1 / 2 := he1
  have he2' : g ^ (0 : ℝ) * Real.exp (-(c * Scales.J g)) ≤ 1 / 20 := he2
  rw [Real.rpow_zero, one_mul] at he2'
  have he3' : Scales.T₀ g * Real.exp (-(4 * β * g ^ (-1 : ℝ))) ≤ c / 2 := he3
  rw [Real.rpow_neg_one] at he3'
  have e3 : Real.exp (-(4 * β) / g) = Real.exp (-(4 * β * g⁻¹)) := by
    congr 1; ring
  have he4' : g ^ (-39 : ℝ) * Scales.δ c₀ g ≤ cL / 16 := he4
  have h39 : g ^ (-39 : ℝ) = (g ^ 39)⁻¹ := by
    rw [Real.rpow_neg hg.le]; norm_cast
  rw [h39] at he4'
  have hp39 : 0 < g ^ 39 := pow_pos hg 39
  have hδ : Scales.δ c₀ g ≤ cL / 16 * g ^ 39 := by
    calc Scales.δ c₀ g = g ^ 39 * ((g ^ 39)⁻¹ * Scales.δ c₀ g) := by
          rw [← mul_assoc, mul_inv_cancel₀ hp39.ne', one_mul]
      _ ≤ g ^ 39 * (cL / 16) := mul_le_mul_of_nonneg_left he4' hp39.le
      _ = cL / 16 * g ^ 39 := mul_comm _ _
  have hgc : 0 ≤ g / cL := div_nonneg hg.le hcL.le
  refine ⟨hg, by linarith, hd, hT, ?_, ?_, ?_, ?_, by linarith⟩
  · have := Real.exp_pos (-(c * Scales.J g))
    nlinarith
  · have := (div_le_iff₀' hc).1 hJc
    linarith
  · rw [e3]
    have := Real.exp_pos (-(4 * β * g⁻¹))
    nlinarith
  · calc 8 * Scales.δ c₀ g * (g / cL) ≤ 8 * (cL / 16 * g ^ 39) * (g / cL) :=
          mul_le_mul_of_nonneg_right (by linarith) hgc
      _ = g ^ 40 / 2 * (cL / cL) := by ring
      _ = g ^ 40 / 2 := by rw [div_self hcL.ne', mul_one]
      _ < g ^ 40 := by linarith [pow_pos hg 40]

theorem d_sq_T_le {g : ℝ} (hg : 0 < g) (hg1 : g < 1) : Scales.d₀' g ^ 2 * Scales.T₀ g ≤ 1 := by
  have e : Scales.d₀' g ^ 2 * Scales.T₀ g = g ^ (2 / 1000 : ℝ) := by
    rw [Scales.d₀', Scales.T₀, ← Real.rpow_natCast, ← Real.rpow_mul hg.le, ← Real.rpow_add hg]
    norm_num
  rw [e]
  exact Real.rpow_le_one hg.le hg1.le (by norm_num)

end Asymptotics

/-! ### The one-sided bound -/

section Final

theorem halfRect_hS {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ}
    (hp : ∀ i, 0 < cfg.pl g i) (n : ℤ) (i : ↥(cfg.active g (bandMom g n))) {z : ℂ}
    (hz : z ∈ halfRect (Scales.d₀' g) (Scales.T₀ g) (cfg.mark g (bandMom g n) i.1)) :
    lamHalf (Scales.d₀' g) (Scales.T₀ g) * (cfg.pl g i.1 / bandMom g n) ≤ bandRho z := by
  have h1 := bandRho_ge_half hz
  rw [Config.mark, Real.exp_log (div_pos (hp i.1) (show 0 < bandMom g n from Real.exp_pos _))]
    at h1
  exact (mul_comm _ _).trans_le h1

theorem bandRect_hS {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ}
    (hp : ∀ i, 0 < cfg.pl g i) (n : ℤ) (i : ↥(cfg.active g (bandMom g n))) {z : ℂ}
    (hz : z ∈ bandRect (Scales.d₀' g)) :
    lamFull (Scales.d₀' g) * (cfg.pl g i.1 / bandMom g n) ≤ bandRho z := by
  have h1 := bandRho_ge_full hz ((cfg.mem_active).1 i.2)
  rw [Config.mark, Real.exp_log (div_pos (hp i.1) (show 0 < bandMom g n from Real.exp_pos _))]
    at h1
  exact (mul_comm _ _).trans_le h1

theorem Cb_pos {c : ℝ} (hc : 0 < c) : 0 < Cb c := by
  unfold Cb
  linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 20) (Csib_pos hc)) (Real.exp_pos 20)]

/-- **(oneside)** (paper, lines 1677–1706), on the half rectangles `ℛ_i`. -/
theorem oneside_proof : ∀ c : ℝ, 0 < c → ∀ CZ : ℝ, 0 ≤ CZ → ∃ c' C : ℝ, 0 < c' ∧ 0 < C ∧
    ∀ β ν c₀ : ℝ, 0 < β → 0 < c₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι) (B : ℝ), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        cfg.BoundaryBound g B →
        ∑' n : ℤ, ENNReal.ofReal (Real.exp (r g * (Scales.d₀' g * n))) *
            ∑ i : ↥(cfg.active g (bandMom g n)),
              (ENNReal.ofReal ((cfg.bandExt g c₀ CZ n).bSum
                  (fun j => cfg.pl g j.1 / bandMom g n) i) +
                ⨆ z ∈ halfRect (Scales.d₀' g) (Scales.T₀ g) (cfg.mark g (bandMom g n) i.1),
                  ENNReal.ofReal ((cfg.bandExt g c₀ CZ n).colBound i z)) ≤
          ENNReal.ofReal (C * (1 + Scales.T₀ g / Scales.J g) * B / Scales.J g +
            Real.exp (-(c' * Scales.K g)) * (cfg.HH g + cfg.surplus g + cfg.Pin g) +
            Real.exp (-(c' * Scales.T₀ g)) * price g (cfg.R g)) := by
  intro c hc CZ hCZ
  obtain ⟨cL, hcL, hL1⟩ := LTFixedRank.L1_lower
  obtain ⟨Cz, hCz, hzc⟩ := zcost_explicit c hc CZ hCZ
  obtain ⟨Cs, hCs, hsm⟩ := smear c hc CZ hCZ
  have hCb := Cb_pos hc
  refine ⟨1 / 32, Cb c * Real.exp 6, by norm_num, mul_pos hCb (Real.exp_pos 6), ?_⟩
  intro β ν c₀ hβ hc₀
  filter_upwards [eventually_small hc hβ hc₀ hcL, hzc β ν c₀ hc₀ 0 1 one_pos,
    hsm β ν c₀ 0 1 one_pos, prof_explicit (a := 19 / 10) (by norm_num) c β ν c₀ hc,
    Config.eventually_X_aux c₀ CZ hc₀ hCZ, eventually_tau_le one_pos,
    eventually_num c hcL hCz.le hCs.le] with g hs hZ hSm hP hX hτ hN
  intro ι _ cfg B hb h hB
  have hg := hs.g_pos
  have hg1 : g < 1 := by linarith [hs.g_le]
  have hp : ∀ i, 0 < cfg.pl g i := fun i => cfg.pl_pos hg hb h i
  have hd := Scales.d₀'_pos hg
  have hT := Scales.T₀_pos hg
  have hT100 := hs.T_ge
  have hd40 := hs.d_le
  have hJ := Scales.J_pos hg
  have hB0 := BoundaryBound.nonneg hb hB
  have hlam1 : lamHalf (Scales.d₀' g) (Scales.T₀ g) ≤ 1 := lamHalf_le_one _ _ hT
  have hlam2 := one_sub_lamHalf_le hd.le (by linarith) hT
  have h2T : 2 / Scales.T₀ g ≤ 1 / 50 := by
    rw [div_le_div_iff₀ hT (by norm_num)]; linarith
  have hd2 : Scales.d₀' g ^ 2 ≤ 1 / 1600 := by nlinarith
  have hlam0 : 19 / 20 ≤ lamHalf (Scales.d₀' g) (Scales.T₀ g) := by linarith
  have hL1g : cL / g ≤ L1 g := hL1 g hg hg1.le
  obtain ⟨hθ, -⟩ := hX ι cfg c β ν hb h
  refine (core cfg hb h hc hcL hL1g hs hB hCZ hθ hτ (hP ι cfg hb h) (hZ ι cfg B hb h hB)
    (hSm ι cfg B hb h hB) hN hlam0 hlam1
    (fun n i => halfRect (Scales.d₀' g) (Scales.T₀ g) (cfg.mark g (bandMom g n) i.1))
    (fun n i z hz => halfRect_hS cfg hp n i hz)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hE : Real.exp (2 * ((1 - lamHalf (Scales.d₀' g) (Scales.T₀ g)) * Scales.T₀ g)) ≤
      Real.exp 6 := by
    refine Real.exp_le_exp.2 ?_
    have h1 : (1 - lamHalf (Scales.d₀' g) (Scales.T₀ g)) * Scales.T₀ g ≤
        (2 / Scales.T₀ g + Scales.d₀' g ^ 2) * Scales.T₀ g :=
      mul_le_mul_of_nonneg_right hlam2 hT.le
    have h2 : (2 / Scales.T₀ g + Scales.d₀' g ^ 2) * Scales.T₀ g =
        2 + Scales.d₀' g ^ 2 * Scales.T₀ g := by
      field_simp
    have h3 := d_sq_T_le hg hg1
    linarith
  have hX0 : 0 ≤ (1 + Scales.T₀ g / Scales.J g) * B / Scales.J g := by positivity
  have key : Cb c * Real.exp (2 * ((1 - lamHalf (Scales.d₀' g) (Scales.T₀ g)) * Scales.T₀ g)) *
      (1 + Scales.T₀ g / Scales.J g) * B / Scales.J g ≤
      Cb c * Real.exp 6 * (1 + Scales.T₀ g / Scales.J g) * B / Scales.J g := by
    have e1 : ∀ E : ℝ, Cb c * E * (1 + Scales.T₀ g / Scales.J g) * B / Scales.J g =
        Cb c * E * ((1 + Scales.T₀ g / Scales.J g) * B / Scales.J g) := fun E => by ring
    rw [e1, e1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hCb.le) hX0
  linarith

/-- The full version of (oneside) (paper, lines 1685, 1695), on the band rectangle. -/
theorem oneside_full_proof : ∀ c : ℝ, 0 < c → ∀ CZ : ℝ, 0 ≤ CZ →
    ∃ c' C : ℝ, 0 < c' ∧ 0 < C ∧
    ∀ β ν c₀ : ℝ, 0 < β → 0 < c₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι) (B : ℝ), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        cfg.BoundaryBound g B →
        ∑' n : ℤ, ENNReal.ofReal (Real.exp (r g * (Scales.d₀' g * n))) *
            ∑ i : ↥(cfg.active g (bandMom g n)),
              (ENNReal.ofReal ((cfg.bandExt g c₀ CZ n).bSum
                  (fun j => cfg.pl g j.1 / bandMom g n) i) +
                ⨆ z ∈ bandRect (Scales.d₀' g),
                  ENNReal.ofReal ((cfg.bandExt g c₀ CZ n).colBound i z)) ≤
          ENNReal.ofReal (C * Real.exp (C * Scales.d₀' g * Scales.T₀ g) *
              (1 + Scales.T₀ g / Scales.J g) * B / Scales.J g +
            Real.exp (-(c' * Scales.K g)) * (cfg.HH g + cfg.surplus g + cfg.Pin g) +
            Real.exp (-(c' * Scales.T₀ g)) * price g (cfg.R g)) := by
  intro c hc CZ hCZ
  obtain ⟨cL, hcL, hL1⟩ := LTFixedRank.L1_lower
  obtain ⟨Cz, hCz, hzc⟩ := zcost_explicit c hc CZ hCZ
  obtain ⟨Cs, hCs, hsm⟩ := smear c hc CZ hCZ
  have hCb := Cb_pos hc
  refine ⟨1 / 32, Cb c + 6, by norm_num, by linarith, ?_⟩
  intro β ν c₀ hβ hc₀
  filter_upwards [eventually_small hc hβ hc₀ hcL, hzc β ν c₀ hc₀ 0 1 one_pos,
    hsm β ν c₀ 0 1 one_pos, prof_explicit (a := 19 / 10) (by norm_num) c β ν c₀ hc,
    Config.eventually_X_aux c₀ CZ hc₀ hCZ, eventually_tau_le one_pos,
    eventually_num c hcL hCz.le hCs.le,
    eventually_le_of_tendsto (tendsto_rpow_nhdsGT_zero (a := 30 / 1000) (by norm_num))
      (show (0 : ℝ) < 1 / 60 by norm_num)] with g hs hZ hSm hP hX hτ hN hd60
  intro ι _ cfg B hb h hB
  have hg := hs.g_pos
  have hg1 : g < 1 := by linarith [hs.g_le]
  have hp : ∀ i, 0 < cfg.pl g i := fun i => cfg.pl_pos hg hb h i
  have hd := Scales.d₀'_pos hg
  have hT := Scales.T₀_pos hg
  have hJ := Scales.J_pos hg
  have hB0 := BoundaryBound.nonneg hb hB
  have hd60' : Scales.d₀' g ≤ 1 / 60 := hd60
  have hlam1 : lamFull (Scales.d₀' g) ≤ 1 := lamFull_le_one hd.le
  have hlam2 := one_sub_lamFull_le hd.le (by linarith)
  have hlam0 : 19 / 20 ≤ lamFull (Scales.d₀' g) := by linarith
  have hL1g : cL / g ≤ L1 g := hL1 g hg hg1.le
  obtain ⟨hθ, -⟩ := hX ι cfg c β ν hb h
  refine (core cfg hb h hc hcL hL1g hs hB hCZ hθ hτ (hP ι cfg hb h) (hZ ι cfg B hb h hB)
    (hSm ι cfg B hb h hB) hN hlam0 hlam1 (fun _ _ => bandRect (Scales.d₀' g))
    (fun n i z hz => bandRect_hS cfg hp n i hz)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hE : Real.exp (2 * ((1 - lamFull (Scales.d₀' g)) * Scales.T₀ g)) ≤
      Real.exp ((Cb c + 6) * Scales.d₀' g * Scales.T₀ g) := by
    refine Real.exp_le_exp.2 ?_
    have h1 : (1 - lamFull (Scales.d₀' g)) * Scales.T₀ g ≤ 3 * Scales.d₀' g * Scales.T₀ g :=
      mul_le_mul_of_nonneg_right hlam2 hT.le
    have h2 : 0 ≤ Cb c * Scales.d₀' g * Scales.T₀ g := by positivity
    nlinarith
  have hX0 : 0 ≤ (1 + Scales.T₀ g / Scales.J g) * B / Scales.J g := by positivity
  have key : Cb c * Real.exp (2 * ((1 - lamFull (Scales.d₀' g)) * Scales.T₀ g)) *
      (1 + Scales.T₀ g / Scales.J g) * B / Scales.J g ≤
      (Cb c + 6) * Real.exp ((Cb c + 6) * Scales.d₀' g * Scales.T₀ g) *
        (1 + Scales.T₀ g / Scales.J g) * B / Scales.J g := by
    have e1 : ∀ A E : ℝ, A * E * (1 + Scales.T₀ g / Scales.J g) * B / Scales.J g =
        A * E * ((1 + Scales.T₀ g / Scales.J g) * B / Scales.J g) := fun A E => by ring
    rw [e1, e1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hE (Real.exp_pos _).le
      (by linarith)) hX0
  linarith

end Final

end Oneside

end LTSmallExp.Comparison
