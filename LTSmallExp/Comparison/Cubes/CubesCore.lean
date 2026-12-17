import LTSmallExp.Comparison.Cubes.SiteBounds
import LTSmallExp.Comparison.Cubes.PerSquare

/-!
# Section 9: (cubes) for `𝒰`

`cubes_core`: under `CubesHyp` with `M = M₀ g^{−M₀}` and the field bounds of the active sites
with a fixed constant `C_f`, the per-site bounds (`CubesHyp.site_bounds`, with `H = C' g^{−C'}`
from `lintegral_gradCol_le`) and the matrix bounds (`cubes_of_expGradInt_le`,
`norm_UtU_diag_le`) give (cubes) for `𝒰` with a constant `C g^{−C}` (the `PolyBound` calculus).

`cubes_main` and `compact_cubes_main` are `CubesStatement` and `CompactCubesStatement`, from
`cubes_core` and the instances `Config.eventually_bandSites_cubesHyp`,
`CompactConfig.eventually_bandSites_cubesHyp`, `Config.bandSites_siteFieldBounds`,
`CompactConfig.bandSites_siteFieldBounds`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

namespace Cubes

theorem sum_site_eq {ι : Type*} [Fintype ι] (S : BandSites ι) (f : ι → ℝ) :
    ∑ k, f (S.site k) = ∑ i ∈ S.active, f i := by
  rw [← Finset.sum_coe_sort S.active]
  exact Equiv.sum_comp S.enum (fun x => f x.1)

theorem polyBound_bandKtot (Cf M₀ : ℝ) (hM₀ : 0 < M₀) :
    PolyBound fun g => bandKtot Cf (M₀ * g ^ (-M₀)) g := by
  have hA := locA_pos
  have hN := bracketConst_nonneg 1
  have hK : PolyBound fun g => Scales.K g := PolyBound.rpow_neg (e := 39 / 1000) (by norm_num)
  have hM : PolyBound fun g => M₀ * g ^ (-M₀) := (PolyBound.rpow_neg hM₀.le).const_mul hM₀.le
  have h1 : PolyBound fun g => (locA * (Cf ^ 2 * Real.exp (2 * (2 * (1 + 3))) *
      (1 + 2 * (1 + 3))) * bracketConst 1) *
        ((1 + (30 * Scales.K g + 1) ^ 2 * (M₀ * g ^ (-M₀)) ^ 2) * g⁻¹) :=
    ((((PolyBound.const zero_le_one).add ((((hK.const_mul (by norm_num : (0 : ℝ) ≤ 30)).add
      (PolyBound.const zero_le_one)).pow 2).mul (hM.pow 2))).mul PolyBound.inv)).const_mul
      (by positivity)
  have h2 : PolyBound fun g => (2 * (160 * locA * Cf ^ 2 * Real.exp 224)) *
      ((1 + (M₀ * g ^ (-M₀)) ^ 2) * g⁻¹) :=
    (((PolyBound.const zero_le_one).add (hM.pow 2)).mul PolyBound.inv).const_mul (by positivity)
  refine PolyBound.of_le (h1.add h2) fun g hg _ => ⟨bandKtot_nonneg hg, le_of_eq ?_⟩
  unfold bandKtot bandK
  field_simp

end Cubes

open Cubes

/-- **(cubes) for `𝒰` from the band hypotheses.** -/
theorem cubes_core (κc : BandConsts) (hρ : 0 < κc.ρ) (hρ1 : κc.ρ ≤ 1) (hCξ : 0 < κc.Cξ)
    (β : ℝ) (hβ : 0 < β) (M₀ Cf : ℝ) (hM₀ : 0 < M₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 → ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι]
      (S : BandSites ι), S.g = g → ∀ hC : S.CubesHyp κc ν β (M₀ * g ^ (-M₀)),
      (∀ i ∈ S.active, S.SiteFieldBounds κc hC.vec i Cf) →
      (∀ z ∈ bandRect (Scales.d₀' g), specNorm (S.UtU κc z) ≤ C * g ^ (-C) ∧
        schattenPow (3 / 2) (S.UtU κc z) ≤ C * g ^ (-C) * S.eSum κc) ∧
      ∀ k, ‖S.UtU κc (S.zmk k) k k‖ ≤ C * g ^ (-C) * S.eBand κc (S.site k) := by
  obtain ⟨C', hC', hG⟩ := Cubes.BandSites.lintegral_gradCol_le κc hρ hρ1 β hβ hCξ
  set P : ℝ := cubesPackConst with hP
  have hP0 : 0 ≤ P := by
    rw [hP, cubesPackConst]
    have := Real.pi_pos
    positivity
  have hH : PolyBound fun g => C' * g ^ (-C') := (PolyBound.rpow_neg hC'.le).const_mul hC'.le
  have hKt := polyBound_bandKtot Cf M₀ hM₀
  have hf₁ : PolyBound fun g => P * (10 ^ 4 * (C' * g ^ (-C')) ^ 2) + 1 :=
    (((hH.pow 2).const_mul (by norm_num)).const_mul hP0).add (PolyBound.const zero_le_one)
  have hf₂ : PolyBound fun g => 2 ^ (3 / 2 : ℝ) * (2 * P ^ (3 / 2 : ℝ) *
      Real.sqrt (8 * (10 ^ 4 * (C' * g ^ (-C')) ^ 2) *
        (10 ^ 4 * (C' * g ^ (-C')) ^ 2 * bandKtot Cf (M₀ * g ^ (-M₀)) g) ^ 2) +
      bandKtot Cf (M₀ * g ^ (-M₀)) g) :=
    (((((((hH.pow 2).const_mul (by norm_num)).const_mul (by norm_num)).mul
      ((((hH.pow 2).const_mul (by norm_num)).mul hKt).pow 2)).sqrt.const_mul
        (by positivity)).add hKt).const_mul (by positivity))
  have hf₃ : PolyBound fun g => 2 * (C' * g ^ (-C')) ^ 2 * bandKtot Cf (M₀ * g ^ (-M₀)) g +
      bandKtot Cf (M₀ * g ^ (-M₀)) g :=
    (((hH.pow 2).const_mul (by norm_num)).mul hKt).add hKt
  obtain ⟨C, hC0, hCb⟩ := ((hf₁.add hf₂).add hf₃).exists_le
  obtain ⟨_, _, _, _, hb₁⟩ := hf₁
  obtain ⟨_, _, _, _, hb₂⟩ := hf₂
  obtain ⟨_, _, _, _, hb₃⟩ := hf₃
  refine ⟨C, hC0, fun ν hν hν2 => ?_⟩
  filter_upwards [hG ν hν hν2, Ioo_mem_nhdsGT one_pos,
    BandSiteFacts.eventually_d₀'_le (by norm_num : (0 : ℝ) < 1 / 50)]
    with g hGg hg01 hd ι _ S hSg hC hF
  obtain ⟨hg, hg1⟩ := hg01
  subst hSg
  have hM : 0 < M₀ * S.g ^ (-M₀) := by positivity
  have hHp : 0 < C' * S.g ^ (-C') := by positivity
  have hCbg := hCb S.g hg hg1.le
  have h₁ := (hb₁ S.g hg hg1.le).1
  have h₂ := (hb₂ S.g hg hg1.le).1
  have h₃ := (hb₃ S.g hg hg1.le).1
  have hsb : ∀ k : Fin S.nAct, _ := fun k =>
    hC.site_bounds hν2 hg hg1.le hM hd (hF (S.site k) (S.enum k).2) hHp
      fun w hw m n => hGg ι S hC.vec (S.site k) (hC.site _)
        (hC.abs_log_t_le hν2 hg hd (S.enum k).2) w hw m n
  have he : ∀ k : Fin S.nAct, 0 ≤ S.eBand κc (S.site k) := fun k => hC.eBand_nonneg hg.le _
  have hsum : ∑ k, S.eBand κc (S.site k) = S.eSum κc := sum_site_eq S (S.eBand κc)
  have hS0 : 0 ≤ S.eSum κc := by
    rw [← hsum]
    exact Finset.sum_nonneg fun k _ => he k
  refine ⟨fun z hz => ?_, fun k => ?_⟩
  · have hwR : ∀ w ∈ ({z, conj z} : Set ℂ), w ∈ bandRect (Scales.d₀' S.g) := by
      intro w hw
      rcases hw with rfl | hw
      · exact hz
      · rw [Set.mem_singleton_iff] at hw
        rw [hw]
        exact mem_bandRect_conj hz
    have hKt0 := bandKtot_nonneg (Cf := Cf) (M := M₀ * S.g ^ (-M₀)) hg
    obtain ⟨hn, hs⟩ := cubes_of_expGradInt_le S κc hC.sep z (by positivity) (by positivity)
      hKt0 he (fun w hw k => (hsb k).1 w (hwR w hw)) (fun w hw k => (hsb k).2.1 w (hwR w hw))
      (fun k => (hsb k).2.2.1)
    refine ⟨hn.trans (by linarith), hs.trans ?_⟩
    rw [hsum, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hS0
  · obtain ⟨-, -, hT, hdiag⟩ := hsb k
    refine (norm_UtU_diag_le S κc (S.zmk k) k).trans ?_
    calc _ ≤ 2 * (C' * S.g ^ (-C')) ^ 2 * bandKtot Cf (M₀ * S.g ^ (-M₀)) S.g *
          S.eBand κc (S.site k) + bandKtot Cf (M₀ * S.g ^ (-M₀)) S.g * S.eBand κc (S.site k) :=
          add_le_add hdiag hT
      _ = (2 * (C' * S.g ^ (-C')) ^ 2 * bandKtot Cf (M₀ * S.g ^ (-M₀)) S.g +
          bandKtot Cf (M₀ * S.g ^ (-M₀)) S.g) * S.eBand κc (S.site k) := by ring
      _ ≤ C * S.g ^ (-C) * S.eBand κc (S.site k) :=
          mul_le_mul_of_nonneg_right (by linarith) (he k)

/-- **(cubes) for `𝒰`** (lines 1255–1272, 1543–1546). -/
theorem cubes_main : CubesStatement := by
  intro c β hc hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨M₀, hM₀, hCH⟩ := Config.eventually_bandSites_cubesHyp c β hc hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨Cf, -, hSF⟩ := Config.bandSites_siteFieldBounds c β hc hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨C, hC0, hcore⟩ := cubes_core κc hρ hρ1 hCξ β hβ M₀ Cf hM₀
  refine ⟨C, hC0, fun ν c₀ CZ hν hν2 hc₀ hCZ => ?_⟩
  filter_upwards [hCH ν c₀ CZ hν hν2 hc₀ hCZ, hSF ν c₀ CZ hν hν2, hcore ν hν hν2]
    with g hg1 hg2 hg3 ι _ cfg hb hh hsv n
  have hC := hg1 ι cfg hb hh hsv n
  exact hg3 ι (cfg.bandSites g c₀ CZ β n) rfl hC fun i hi => hg2 ι cfg hb hh n hC.vec i hi

/-- **(cubes) for `𝒰`, compact case** (lines 1255–1272, 1543–1546, 1712). -/
theorem compact_cubes_main : CompactCubesStatement := by
  intro β hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨M₀, hM₀, hCH⟩ := CompactConfig.eventually_bandSites_cubesHyp β hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨Cf, -, hSF⟩ := CompactConfig.bandSites_siteFieldBounds β hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨C, hC0, hcore⟩ := cubes_core κc hρ hρ1 hCξ β hβ M₀ Cf hM₀
  refine ⟨C, hC0, fun ν hν hν2 => ?_⟩
  filter_upwards [hCH ν hν hν2, hSF ν hν hν2, hcore ν hν hν2]
    with g hg1 hg2 hg3 ι _ cc hh hsv n
  have hC := hg1 ι cc hh hsv n
  exact hg3 ι (cc.bandSites g n) rfl hC fun i hi => hg2 ι cc hh n hC.vec i hi

end LTSmallExp.Comparison
