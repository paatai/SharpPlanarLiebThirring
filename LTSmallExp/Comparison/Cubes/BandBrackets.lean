import LTSmallExp.Comparison.Cubes.SquareSums
import LTSmallExp.Comparison.Cubes.SquareProfile

/-!
# Section 9: the brackets of the local estimate in a band

For an active site `i` of a band with `a_i ≤ 2`, `local_estimate` with `c₁ = C_f⁻¹` (the lower
bound of the band-unit pole field, `SiteFieldBounds.poleField_ge`) gives the brackets of the
two families of the band weight:
* `Ω_l` (`bandBl`): the fast sites, `Λ = R₀ = 10(l + 2)`;
* `Ω_*` (`bandBs`): the very fast sites `a_j > 100K`, `Λ = 30K`, `R₀ = 1` (so the constant stays
  `g^{−O(1)}`).

With the competitor `v` of the energy step (`CubesHyp.exists_tsum_localBracket_le`), the
layered sum of the brackets is at most `K_tot (e_i + δ)` (`CubesHyp.layerBracketSum_band_le`),
since `e^{−9000l} K_l N_l ≤ Q e^{−l}`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

namespace Cubes

open LTFixedRank (H1)

/-- The constant `A` of `local_estimate`. -/
def locA : ℝ := Classical.choose local_estimate.{0}

theorem locA_pos : 0 < locA := (Classical.choose_spec local_estimate.{0}).1

theorem local_estimate_locA {ι : Type} (g : ℝ) (hg : 0 < g) (hg1 : g ≤ 1) (F' : Finset ι)
    (X : ι → Plane) (a : ι → ℝ) (μ : ι → Plane → ℝ) (M Λ R₀ : ℝ) (hM : 0 < M) (hΛ : 0 ≤ Λ)
    (hR₀ : 0 ≤ R₀) (ha1 : ∀ j ∈ F', 1 ≤ a j) (haR : ∀ j ∈ F', Λ / a j ≤ R₀)
    (hμm : ∀ j ∈ F', Measurable (μ j)) (hμ0 : ∀ j ∈ F', ∀ y, 0 ≤ μ j y)
    (hμ1 : ∀ j ∈ F', ∫⁻ y, ENNReal.ofReal (μ j y) = 1)
    (hμs : ∀ j ∈ F', ∀ y, μ j y ≠ 0 → dist y (X j) < 1 / a j)
    (hμp : ∀ j ∈ F', eLpNorm (μ j) (ENNReal.ofReal (1 + g)) volume ≤
      ENNReal.ofReal (M * a j ^ (2 * g / (1 + g))))
    (Xi : Plane) (ai c₁ : ℝ) (hai : 0 < ai) (hc₁ : 0 < c₁) (u : Plane → ℝ) (hu : AEMeasurable u)
    (hlow : ∀ y, c₁ * Lfun (ai * dist y Xi) ≤ u y) (v : H1) (n : Fin 2 → ℤ) :
    volume (unitSquare n ∩ ⋃ j ∈ F', ball (X j) (Λ / a j)) ^ (g / (4 * (1 + g))) *
        ENNReal.ofReal (Lfun (ai * infDist Xi (unitSquare n)) ^ 2) ≤
      ENNReal.ofReal (locA * (c₁⁻¹ ^ 2 * Real.exp (2 * (ai * (R₀ + 3))) * (1 + ai * (R₀ + 3))) *
          (1 + (Λ + 1) ^ 2 * M ^ 2) / g) * localBracket g F' X a μ Λ R₀ u v n :=
  (Classical.choose_spec local_estimate.{0}).2 g hg hg1 F' X a μ M Λ R₀ hM hΛ hR₀ ha1 haR hμm
    hμ0 hμ1 hμs hμp Xi ai c₁ hai hc₁ u hu hlow v n

/-- The constant of the local estimate in a band (`a_i ≤ 2`, `c₁ = C_f⁻¹`). -/
def bandK (Cf M g Λ R₀ : ℝ) : ℝ :=
  locA * (Cf ^ 2 * Real.exp (2 * (2 * (R₀ + 3))) * (1 + 2 * (R₀ + 3))) *
    (1 + (Λ + 1) ^ 2 * M ^ 2) / g

theorem bandK_nonneg {Cf M g Λ R₀ : ℝ} (hg : 0 < g) (hR₀ : 0 ≤ R₀) : 0 ≤ bandK Cf M g Λ R₀ := by
  have hA := locA_pos
  unfold bandK
  positivity

/-- The constant of the layered sum of the brackets of a band. -/
def bandKtot (Cf M g : ℝ) : ℝ :=
  bandK Cf M g (30 * Scales.K g) 1 * bracketConst 1 +
    2 * (160 * locA * Cf ^ 2 * (1 + M ^ 2) / g * Real.exp 224)

theorem bracketConst_nonneg (R₀ : ℝ) : 0 ≤ bracketConst R₀ := by
  unfold bracketConst
  positivity

theorem bandKtot_nonneg {Cf M g : ℝ} (hg : 0 < g) : 0 ≤ bandKtot Cf M g := by
  have hA := locA_pos
  have := bandK_nonneg (Cf := Cf) (M := M) (Λ := 30 * Scales.K g) hg zero_le_one
  have := bracketConst_nonneg 1
  unfold bandKtot
  positivity

theorem layerCoef_mul_bandK_le {Cf M g : ℝ} (hg : 0 < g) (l : ℕ) :
    layerCoef l * bandK Cf M g (10 * (l + 2)) (10 * (l + 2)) * bracketConst (10 * (l + 2)) ≤
      160 * locA * Cf ^ 2 * (1 + M ^ 2) / g * Real.exp 224 * Real.exp (-(l : ℝ)) := by
  have hA := locA_pos
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  set R : ℝ := 10 * ((l : ℝ) + 2) with hR
  have hR0 : 0 ≤ R := by positivity
  have h1 : 1 + 2 * (R + 3) ≤ Real.exp (2 * (R + 3)) := by
    linarith [Real.add_one_le_exp (2 * (R + 3))]
  have hsq : ∀ x : ℝ, 0 ≤ x → (1 + x) ^ 2 ≤ Real.exp (2 * x) := by
    intro x hx
    rw [show 2 * x = x + x by ring, Real.exp_add, sq]
    have := Real.add_one_le_exp x
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (Real.exp_pos _).le
  have h2 : 1 + (R + 1) ^ 2 * M ^ 2 ≤ (1 + M ^ 2) * Real.exp (2 * (R + 1)) := by
    have h2a : (1 + M ^ 2) * (1 + (R + 1)) ^ 2 ≤ (1 + M ^ 2) * Real.exp (2 * (R + 1)) :=
      mul_le_mul_of_nonneg_left (hsq (R + 1) (by positivity)) (by positivity)
    nlinarith [mul_nonneg (sq_nonneg M) hR0, sq_nonneg M, sq_nonneg (R + 1)]
  have h3 : bracketConst R ≤ 160 * Real.exp (2 * (R + 2)) := by
    refine (bracketConst_le hR0).trans ?_
    have h3a := hsq (R + 2) (by positivity)
    nlinarith
  have key : Real.exp (-(9000 * (l : ℝ))) * Real.exp (2 * (2 * (R + 3))) *
      Real.exp (2 * (R + 3)) * Real.exp (2 * (R + 1)) * Real.exp (2 * (R + 2)) ≤
        Real.exp 224 * Real.exp (-(l : ℝ)) := by
    simp only [← Real.exp_add]
    exact Real.exp_le_exp.2 (by rw [hR]; linarith)
  have hN0 := bracketConst_nonneg R
  unfold bandK layerCoef
  calc Real.exp (-(9000 * (l : ℝ))) * (locA * (Cf ^ 2 * Real.exp (2 * (2 * (R + 3))) *
        (1 + 2 * (R + 3))) * (1 + (R + 1) ^ 2 * M ^ 2) / g) * bracketConst R
      = locA * Cf ^ 2 / g * Real.exp (-(9000 * (l : ℝ))) * Real.exp (2 * (2 * (R + 3))) *
          (1 + 2 * (R + 3)) * (1 + (R + 1) ^ 2 * M ^ 2) * bracketConst R := by ring
    _ ≤ locA * Cf ^ 2 / g * Real.exp (-(9000 * (l : ℝ))) * Real.exp (2 * (2 * (R + 3))) *
          Real.exp (2 * (R + 3)) * ((1 + M ^ 2) * Real.exp (2 * (R + 1))) *
          (160 * Real.exp (2 * (R + 2))) := by gcongr
    _ = 160 * locA * Cf ^ 2 * (1 + M ^ 2) / g * (Real.exp (-(9000 * (l : ℝ))) *
          Real.exp (2 * (2 * (R + 3))) * Real.exp (2 * (R + 3)) * Real.exp (2 * (R + 1)) *
          Real.exp (2 * (R + 2))) := by ring
    _ ≤ 160 * locA * Cf ^ 2 * (1 + M ^ 2) / g * (Real.exp 224 * Real.exp (-(l : ℝ))) := by
        gcongr
    _ = _ := by ring

theorem one_le_K {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : 1 ≤ Scales.K g :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by norm_num)

theorem d₀'_le_one {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : Scales.d₀' g ≤ 1 :=
  Real.rpow_le_one hg.le hg1 (by norm_num)

theorem d₀'_nonneg {g : ℝ} (hg : 0 ≤ g) : 0 ≤ Scales.d₀' g :=
  Real.rpow_nonneg hg _

variable {ι : Type*} [Fintype ι]

/-- The brackets of `Ω_*`: the very fast sites, `Λ = 30K`, `R₀ = 1`. -/
def bandBs (S : BandSites ι) (κc : BandConsts) (Cf M : ℝ) (i : ι) (v : H1) (n : Fin 2 → ℤ) :
    ℝ≥0∞ :=
  ENNReal.ofReal (bandK Cf M S.g (30 * Scales.K S.g) 1) *
    localBracket S.g S.veryFast S.xb S.a (fun j => dens (S.bs (S.C j))) (30 * Scales.K S.g) 1
      (fun y => S.poleField κc i (S.κ⁻¹ • y)) v n

/-- The brackets of `Ω_l`: the fast sites, `Λ = R₀ = 10(l + 2)`. -/
def bandBl (S : BandSites ι) (κc : BandConsts) (Cf M : ℝ) (i : ι) (v : H1) (l : ℕ)
    (n : Fin 2 → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (bandK Cf M S.g (10 * (l + 2)) (10 * (l + 2))) *
    localBracket S.g S.fast S.xb S.a (fun j => dens (S.bs (S.C j))) (10 * (l + 2))
      (10 * (l + 2)) (fun y => S.poleField κc i (S.κ⁻¹ • y)) v n

end Cubes

open Cubes
open LTFixedRank (H1)

namespace BandSites.CubesHyp

section

variable {ι : Type*} [Fintype ι] {S : BandSites ι} {κc : BandConsts} {ν β M : ℝ}

omit [Fintype ι] in
theorem pole_bs_Y (hC : S.CubesHyp κc ν β M) (i : ι) : pole (S.bs (S.Y i)) = S.a i := by
  rw [S.pole_bs hC.vec.κ_pos, ← hC.pl_eq i, BandSites.a, inv_mul_eq_div]

omit [Fintype ι] in
theorem a_pos (hC : S.CubesHyp κc ν β M) (hν : ν ≤ 1 / 2) (hg : 0 < S.g) (i : ι) :
    0 < S.a i := by
  rw [BandSites.a, hC.pl_eq i]
  exact div_pos (OneSiteGaps.pole_pos (hC.site i) hν hg) hC.vec.κ_pos

omit [Fintype ι] in
theorem one_le_a (hC : S.CubesHyp κc ν β M) (hν : ν ≤ 1 / 2) (hg : 0 < S.g) {j : ι}
    (hj : j ∈ S.fast) : 1 ≤ S.a j := by
  have h := (hC.mem_fast j).1 hj
  have hd := d₀'_nonneg hg.le
  by_contra hlt
  have := Real.log_nonpos (hC.a_pos hν hg j).le (not_le.1 hlt).le
  linarith

theorem veryFast_subset (hC : S.CubesHyp κc ν β M) (hg : 0 < S.g) (hg1 : S.g ≤ 1) :
    S.veryFast ⊆ S.fast := by
  intro j hj
  simp only [BandSites.veryFast, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  rw [hC.mem_fast]
  have hK := one_le_K hg hg1
  have hd := d₀'_le_one hg hg1
  have ha : 100 < S.a j := by linarith
  have h2 : 2 < Real.log (S.a j) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9
    calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      _ < 3 * 3 := by nlinarith [Real.exp_pos 1]
      _ < S.a j := by linarith
  linarith

omit [Fintype ι] in
theorem eBand_nonneg (hC : S.CubesHyp κc ν β M) (hg : 0 ≤ S.g) (i : ι) :
    0 ≤ S.eBand κc i :=
  respEnergy_nonneg (fun y => mul_nonneg hg (Finset.sum_nonneg fun j _ =>
    div_nonneg ((hC.site j).core_nonneg y) (mass_nonneg (hC.site j).core_nonneg))) _

end

variable {ι : Type} [Fintype ι] {S : BandSites ι} {κc : BandConsts} {ν β M : ℝ}

omit [Fintype ι] in
/-- **The local estimate in a band**, for an active site with `a_i ≤ 2` and a family of fast
sites. -/
theorem vol_mul_Lfun_le (hC : S.CubesHyp κc ν β M) (hν : ν ≤ 1 / 2) (hg : 0 < S.g)
    (hg1 : S.g ≤ 1) (hM : 0 < M) {i : ι} {Cf : ℝ} (hF : S.SiteFieldBounds κc hC.vec i Cf)
    (hai : S.a i ≤ 2) {F' : Finset ι} (hF' : F' ⊆ S.fast) {Λ R₀ : ℝ} (hΛ : 0 ≤ Λ)
    (hR₀ : 0 ≤ R₀) (hΛR : ∀ j ∈ F', Λ / S.a j ≤ R₀) (v : H1) (n : Fin 2 → ℤ) :
    volume (unitSquare n ∩ siteDisks F' S.xb S.a Λ) ^ (S.g / (4 * (1 + S.g))) *
        ENNReal.ofReal (Lfun (S.a i * infDist (S.xb i) (unitSquare n)) ^ 2) ≤
      ENNReal.ofReal (bandK Cf M S.g Λ R₀) *
        localBracket S.g F' S.xb S.a (fun j => dens (S.bs (S.C j))) Λ R₀
          (fun y => S.poleField κc i (S.κ⁻¹ • y)) v n := by
  have hai0 := hC.a_pos hν hg i
  have hCf : 1 ≤ Cf := hF.one_le
  have hlow : ∀ y, Cf⁻¹ * Lfun (S.a i * dist y (S.xb i)) ≤ S.poleField κc i (S.κ⁻¹ • y) := by
    intro y
    have := hF.poleField_ge y
    rwa [hC.pole_bs_Y i] at this
  refine (local_estimate_locA S.g hg hg1 F' S.xb S.a _ M Λ R₀ hM hΛ hR₀
    (fun j hj => hC.one_le_a hν hg (hF' hj)) hΛR (fun j hj => hC.dens_meas j (hF' hj))
    (fun j hj => hC.dens_nonneg j (hF' hj)) (fun j hj => hC.lintegral_dens j (hF' hj))
    (fun j hj => hC.dens_supp j (hF' hj)) (fun j hj => hC.eLpNorm_dens_le j (hF' hj))
    (S.xb i) (S.a i) Cf⁻¹ hai0 (inv_pos.2 (by linarith)) _
    hF.poleFieldBounds.aestronglyMeasurable.aemeasurable hlow v n).trans ?_
  gcongr ?_ * _
  refine ENNReal.ofReal_le_ofReal ?_
  have hA := locA_pos
  unfold bandK
  rw [inv_inv]
  gcongr

omit [Fintype ι] in
/-- The local estimate for `Ω_l`. -/
theorem vol_Ωl_mul_Lfun_le (hC : S.CubesHyp κc ν β M) (hν : ν ≤ 1 / 2) (hg : 0 < S.g)
    (hg1 : S.g ≤ 1) (hM : 0 < M) {i : ι} {Cf : ℝ} (hF : S.SiteFieldBounds κc hC.vec i Cf)
    (hai : S.a i ≤ 2) (v : H1) (l : ℕ) (n : Fin 2 → ℤ) :
    volume (unitSquare n ∩ S.Ωl l) ^ (S.g / (4 * (1 + S.g))) *
        ENNReal.ofReal (Lfun (S.a i * infDist (S.xb i) (unitSquare n)) ^ 2) ≤
      bandBl S κc Cf M i v l n :=
  hC.vol_mul_Lfun_le hν hg hg1 hM hF hai subset_rfl (by positivity) (by positivity)
    (fun j hj => div_le_self (by positivity) (hC.one_le_a hν hg hj)) v n

/-- The local estimate for `Ω_*`. -/
theorem vol_Ωs_mul_Lfun_le (hC : S.CubesHyp κc ν β M) (hν : ν ≤ 1 / 2) (hg : 0 < S.g)
    (hg1 : S.g ≤ 1) (hM : 0 < M) {i : ι} {Cf : ℝ} (hF : S.SiteFieldBounds κc hC.vec i Cf)
    (hai : S.a i ≤ 2) (v : H1) (n : Fin 2 → ℤ) :
    volume (unitSquare n ∩ S.Ωs) ^ (S.g / (4 * (1 + S.g))) *
        ENNReal.ofReal (Lfun (S.a i * infDist (S.xb i) (unitSquare n)) ^ 2) ≤
      bandBs S κc Cf M i v n := by
  have hK := one_le_K hg hg1
  refine hC.vol_mul_Lfun_le hν hg hg1 hM hF hai (hC.veryFast_subset hg hg1) (by positivity)
    zero_le_one (fun j hj => ?_) v n
  simp only [BandSites.veryFast, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  rw [div_le_one (by linarith)]
  linarith

/-- **The layered sum of the brackets of a band** is at most `K_tot (e_i + δ)` for the
competitor `v` of the energy step. -/
theorem layerBracketSum_band_le (hC : S.CubesHyp κc ν β M) (hν : ν ≤ 1 / 2) (hg : 0 < S.g)
    (hg1 : S.g ≤ 1) {i : ι} (Cf : ℝ) {δ : ℝ} (hδ : 0 < δ) {v : H1}
    (hv : ∀ F' : Finset ι, F' ⊆ S.fast → ∀ Λ R₀ : ℝ, 0 ≤ R₀ → (∀ j ∈ F', Λ / S.a j ≤ R₀) →
      ∑' n, localBracket S.g F' S.xb S.a (fun j => dens (S.bs (S.C j))) Λ R₀
          (fun y => S.poleField κc i (S.κ⁻¹ • y)) v n ≤
        ENNReal.ofReal (bracketConst R₀ * (S.eBand κc i + δ))) :
    layerBracketSum (bandBs S κc Cf M i v) (bandBl S κc Cf M i v) ≤
      ENNReal.ofReal (bandKtot Cf M S.g * (S.eBand κc i + δ)) := by
  have he : 0 ≤ S.eBand κc i + δ := add_nonneg (hC.eBand_nonneg hg.le i) hδ.le
  have hA := locA_pos
  have hK := one_le_K hg hg1
  set Q : ℝ := 160 * locA * Cf ^ 2 * (1 + M ^ 2) / S.g * Real.exp 224 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hKs := bandK_nonneg (Cf := Cf) (M := M) (Λ := 30 * Scales.K S.g) hg zero_le_one
  have hs : ∑' n, bandBs S κc Cf M i v n ≤ ENNReal.ofReal
      (bandK Cf M S.g (30 * Scales.K S.g) 1 * bracketConst 1 * (S.eBand κc i + δ)) := by
    simp only [bandBs]
    rw [ENNReal.tsum_mul_left, mul_assoc, ENNReal.ofReal_mul hKs]
    gcongr
    refine hv _ (hC.veryFast_subset hg hg1) _ _ zero_le_one fun j hj => ?_
    simp only [BandSites.veryFast, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [div_le_one (by linarith)]
    linarith
  have hl : ∀ l : ℕ, ENNReal.ofReal (layerCoef l) * ∑' n, bandBl S κc Cf M i v l n ≤
      ENNReal.ofReal (Q * (S.eBand κc i + δ)) * ENNReal.ofReal (Real.exp (-(l : ℝ))) := by
    intro l
    have hKl := bandK_nonneg (Cf := Cf) (M := M) (Λ := 10 * ((l : ℝ) + 2))
      (R₀ := 10 * ((l : ℝ) + 2)) hg (by positivity)
    simp only [bandBl]
    rw [ENNReal.tsum_mul_left]
    calc ENNReal.ofReal (layerCoef l) *
          (ENNReal.ofReal (bandK Cf M S.g (10 * (l + 2)) (10 * (l + 2))) *
            ∑' n, localBracket S.g S.fast S.xb S.a (fun j => dens (S.bs (S.C j)))
              (10 * (l + 2)) (10 * (l + 2)) (fun y => S.poleField κc i (S.κ⁻¹ • y)) v n)
        ≤ ENNReal.ofReal (layerCoef l) *
          (ENNReal.ofReal (bandK Cf M S.g (10 * (l + 2)) (10 * (l + 2))) *
            ENNReal.ofReal (bracketConst (10 * (l + 2)) * (S.eBand κc i + δ))) := by
          gcongr
          exact hv _ subset_rfl _ _ (by positivity)
            fun j hj => div_le_self (by positivity) (hC.one_le_a hν hg hj)
      _ = ENNReal.ofReal (layerCoef l * bandK Cf M S.g (10 * (l + 2)) (10 * (l + 2)) *
            bracketConst (10 * (l + 2)) * (S.eBand κc i + δ)) := by
          rw [← ENNReal.ofReal_mul hKl, ← ENNReal.ofReal_mul (layerCoef_nonneg l)]
          ring_nf
      _ ≤ ENNReal.ofReal (Q * Real.exp (-(l : ℝ)) * (S.eBand κc i + δ)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (layerCoef_mul_bandK_le hg l) he)
      _ = ENNReal.ofReal (Q * (S.eBand κc i + δ)) * ENNReal.ofReal (Real.exp (-(l : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          ring_nf
  calc layerBracketSum (bandBs S κc Cf M i v) (bandBl S κc Cf M i v)
      ≤ ENNReal.ofReal (bandK Cf M S.g (30 * Scales.K S.g) 1 * bracketConst 1 *
            (S.eBand κc i + δ)) +
          ∑' l : ℕ, ENNReal.ofReal (Q * (S.eBand κc i + δ)) *
            ENNReal.ofReal (Real.exp (-(l : ℝ))) :=
        add_le_add hs (tsum_le_tsum hl)
    _ = ENNReal.ofReal (bandK Cf M S.g (30 * Scales.K S.g) 1 * bracketConst 1 *
            (S.eBand κc i + δ)) +
          ENNReal.ofReal (Q * (S.eBand κc i + δ)) *
            ENNReal.ofReal (∑' l : ℕ, Real.exp (-(l : ℝ))) := by
        rw [ENNReal.tsum_mul_left,
          ENNReal.ofReal_tsum_of_nonneg (fun l => (Real.exp_pos _).le) summable_exp_neg_nat]
    _ ≤ ENNReal.ofReal (bandK Cf M S.g (30 * Scales.K S.g) 1 * bracketConst 1 *
            (S.eBand κc i + δ)) +
          ENNReal.ofReal (Q * (S.eBand κc i + δ)) * ENNReal.ofReal 2 := by
        gcongr
        exact tsum_exp_neg_nat_le
    _ = ENNReal.ofReal (bandKtot Cf M S.g * (S.eBand κc i + δ)) := by
        have h1 := bracketConst_nonneg 1
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 1
        rw [bandKtot, ← hQ]
        ring

end BandSites.CubesHyp

end LTSmallExp.Comparison
