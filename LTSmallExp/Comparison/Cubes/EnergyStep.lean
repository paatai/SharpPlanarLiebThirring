import LTSmallExp.Comparison.Cubes.CubesHyp
import LTSmallExp.Comparison.Cubes.BqFields
import LTSmallExp.Comparison.Cubes.LocalEst
import LTSmallExp.Comparison.Cubes.RespDilate

/-!
# Section 9: the energy step of (cubes) for `𝒰`

The bracket of `Cubes.local_estimate` on a unit square `Q_n` (`Cubes.localBracket`): the `H¹`
energy of `v` on the enlarged squares near `Q_n`, and the response energies `g ∫ μ_j (u − v)²` of
the sites `j ∈ F'` whose disks `B(X_j, Λ/a_j)` meet `Q_n`.

`BandSites.CubesHyp.exists_tsum_localBracket_le`: for an active site `i` of a band and `δ > 0`
there is one `v ∈ H¹` such that, for every family `F'` of fast sites with `Λ/a_j ≤ R₀`, the
brackets of the band-unit pole field `û_i^*(y) = u_i^*(y/κ)` against the band-unit densities
`μ_j = dens Ĉ_j`, summed over all unit squares, are at most `N(R₀)(e_i + δ)`, with
`N(R₀) = 9(2(⌈2R₀⌉ + 2) + 1)² + (2⌈R₀⌉ + 3)²` (`Cubes.bracketConst`).

## Proof sketch
Every point lies in `(2R + 1)²` enlarged squares `Q_n^{(R)}` (`card_boxOffsets`) and
`Σ_n ∫_{Q_n^*} = 9 ∫` (`tsum_ofReal_bigSquare`), so the `H¹` parts sum to at most
`9(2(⌈2R₀⌉ + 2) + 1)² ‖v‖²_{H¹}` (`Cubes.tsum_sum_boxOffsets_bigSquare`), and
`‖v‖²_{H¹} = ⟨v, v⟩_1`. A disk of radius at most `R₀` meets at most `(2⌈R₀⌉ + 3)²` unit squares
(`Cubes.tsum_ite_unitSquare_ball_le`), so the second parts sum to at most
`(2⌈R₀⌉ + 3)² ∫ q̂ (û − v)²` with `q̂ = g Σ_{j fast} μ_j = κ⁻² W(·/κ)`, `W = fastWeight g C fast`
(`μ_j ≥ 0`, `F' ⊆ fast`, `Cubes.dens_bandScale_apply`); both bounds together are
`Cubes.tsum_localBracket_le`. `q̂ (û − v)²` is integrable since `q̂` is bounded and
integrable, `û` is bounded and `v ∈ L²`. Choose `v` with
`⟨v, v⟩_1 + ∫ q̂ (û − v)² ≤ E_1(û; q̂) + δ` (the infimum defining `respEnergy`, bounded below by
`0`), and `E_1(û; q̂) ≤ E_κ(u; W) = e_i` by the dilation (`FastF.respEnergy_dilate_le`), whose
hypotheses hold: `W` is measurable, nonnegative, bounded and integrable (`dens_*` fields of
`CubesHyp` in band units), and `u_i^*` is measurable (the band-unit field is Lipschitz,
`SiteFieldBounds.lipschitz`) and bounded (`SiteFieldBounds.poleFieldBounds`).
-/

open MeasureTheory Set Metric
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

namespace Cubes

open LTFixedRank (H1 toL2 grad)

open Classical in
/-- The bracket of `local_estimate` on the unit square `Q_n`. -/
def localBracket {ι : Type*} (g : ℝ) (F' : Finset ι) (X : ι → Plane) (a : ι → ℝ)
    (μ : ι → Plane → ℝ) (Λ R₀ : ℝ) (u : Plane → ℝ) (v : H1) (n : Fin 2 → ℤ) : ℝ≥0∞ :=
  ∑ e ∈ boxOffsets (⌈2 * R₀⌉₊ + 2), ENNReal.ofReal ((∫ y in bigSquare (n + e), toL2 v y ^ 2) +
      ∫ y in bigSquare (n + e), ‖grad v y‖ ^ 2) +
    ∑ j ∈ F', if (unitSquare n ∩ ball (X j) (Λ / a j)).Nonempty then
      ENNReal.ofReal g * ∫⁻ y, ENNReal.ofReal (μ j y) * ‖u y - toL2 v y‖ₑ ^ 2 else 0

/-- The constant `N(R₀) = 9(2(⌈2R₀⌉ + 2) + 1)² + (2⌈R₀⌉ + 3)²` of the summed brackets. -/
def bracketConst (R₀ : ℝ) : ℝ :=
  9 * (2 * ((⌈2 * R₀⌉₊ : ℝ) + 2) + 1) ^ 2 + (2 * (⌈R₀⌉₊ : ℝ) + 3) ^ 2

/-- The density of a well in band units: `μ_{Ŷ}(y) = κ⁻² μ_Y(y/κ)`. -/
theorem dens_bandScale_apply {κ : ℝ} (hκ : 0 < κ) (Y : Plane → ℝ) (y : Plane) :
    dens (Config.bandScale κ Y) y = (κ ^ 2)⁻¹ * dens Y (κ⁻¹ • y) := by
  have hm : mass (Config.bandScale κ Y) = mass Y := by
    simp only [mass, Config.bandScale]
    rw [integral_const_mul, LTFixedRank.integral_smul_comp_eq (inv_pos.2 hκ) Y, inv_pow, inv_inv,
      inv_mul_cancel_left₀ (pow_pos hκ 2).ne']
  rw [dens, dens, hm, Config.bandScale, mul_div_assoc]

/-- The `H¹` parts: every enlarged square is counted `(2R + 1)²` times, and
`Σ_n ∫_{Q_n^*} = 9 ∫`. -/
theorem tsum_sum_boxOffsets_bigSquare (R : ℕ) (v : H1) :
    ∑' n : Fin 2 → ℤ, ∑ e ∈ boxOffsets R, ENNReal.ofReal ((∫ y in bigSquare (n + e), toL2 v y ^ 2) +
        ∫ y in bigSquare (n + e), ‖grad v y‖ ^ 2) =
      (((2 * R + 1) ^ 2 : ℕ) : ℝ≥0∞) * (9 * ENNReal.ofReal (‖v‖ ^ 2)) := by
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  have h : ∀ e : Fin 2 → ℤ, ∑' n : Fin 2 → ℤ, ENNReal.ofReal
      ((∫ y in bigSquare (n + e), toL2 v y ^ 2) + ∫ y in bigSquare (n + e), ‖grad v y‖ ^ 2) =
      9 * ENNReal.ofReal (‖v‖ ^ 2) := fun e => by
    rw [← tsum_ofReal_bigSquare v]
    exact (Equiv.addRight e).tsum_eq fun m => ENNReal.ofReal
      ((∫ y in bigSquare m, toL2 v y ^ 2) + ∫ y in bigSquare m, ‖grad v y‖ ^ 2)
  rw [Finset.sum_congr rfl fun e _ => h e, Finset.sum_const, card_boxOffsets, nsmul_eq_mul]

open Classical in
/-- A disk of radius at most `R₀` meets at most `(2⌈R₀⌉ + 3)²` unit squares. -/
theorem tsum_ite_unitSquare_ball_le {X : Plane} {r R₀ : ℝ} (hr : r ≤ R₀) (c : ℝ≥0∞) :
    ∑' n : Fin 2 → ℤ, (if (unitSquare n ∩ ball X r).Nonempty then c else 0) ≤
      (((2 * ⌈R₀⌉₊ + 3) ^ 2 : ℕ) : ℝ≥0∞) * c := by
  set T : Finset (Fin 2 → ℤ) := (boxOffsets (⌈R₀⌉₊ + 1)).image fun e => (fun a => ⌊X a⌋) - e
  have hT : ∀ n : Fin 2 → ℤ, (unitSquare n ∩ ball X r).Nonempty → n ∈ T := by
    rintro n ⟨y, hy, hyX⟩
    have hd : dist y X + 1 ≤ ((⌈R₀⌉₊ + 1 : ℕ) : ℝ) := by
      rw [mem_ball] at hyX
      push_cast
      linarith [Nat.le_ceil R₀]
    have hX := mem_squareNbhd_of_dist hy hd
    simp only [squareNbhd, mem_iUnion] at hX
    obtain ⟨e, he, hXe⟩ := hX
    rw [mem_unitSquare_iff] at hXe
    refine Finset.mem_image.2 ⟨e, he, ?_⟩
    simp only [← hXe, add_sub_cancel_right]
  have hzero : ∀ n ∉ T, (if (unitSquare n ∩ ball X r).Nonempty then c else 0) = 0 :=
    fun n hn => ite_eq_right fun h => hn (hT n h)
  rw [tsum_eq_sum hzero]
  calc ∑ n ∈ T, (if (unitSquare n ∩ ball X r).Nonempty then c else 0) ≤ ∑ _n ∈ T, c :=
        Finset.sum_le_sum fun n _ => by split_ifs <;> simp
    _ = T.card * c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((2 * ⌈R₀⌉₊ + 3) ^ 2 : ℕ) : ℝ≥0∞) * c := by
        refine mul_le_mul_left (Nat.cast_le.2 (Finset.card_image_le.trans (le_of_eq ?_))) c
        rw [card_boxOffsets]
        ring

/-- The response parts of the sites `j ∈ F' ⊆ F` are at most the response energy against
`g Σ_{j ∈ F} μ_j`. -/
theorem sum_ofReal_mul_lintegral_le {ι : Type*} {F' F : Finset ι} (hF' : F' ⊆ F) {g : ℝ}
    (hg : 0 ≤ g) {μ : ι → Plane → ℝ} (hμ : ∀ j ∈ F, ∀ y, 0 ≤ μ j y) (w : Plane → ℝ≥0∞) :
    ∑ j ∈ F', ENNReal.ofReal g * ∫⁻ y, ENNReal.ofReal (μ j y) * w y ≤
      ∫⁻ y, ENNReal.ofReal (g * ∑ j ∈ F, μ j y) * w y := by
  calc ∑ j ∈ F', ENNReal.ofReal g * ∫⁻ y, ENNReal.ofReal (μ j y) * w y
      = ∑ j ∈ F', ∫⁻ y, ENNReal.ofReal g * (ENNReal.ofReal (μ j y) * w y) :=
        Finset.sum_congr rfl fun j _ => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ y, ∑ j ∈ F', ENNReal.ofReal g * (ENNReal.ofReal (μ j y) * w y) :=
        sum_lintegral_le_lintegral_sum _ _
    _ ≤ ∫⁻ y, ENNReal.ofReal (g * ∑ j ∈ F, μ j y) * w y := by
        refine lintegral_mono fun y => ?_
        rw [← Finset.mul_sum, ← Finset.sum_mul, ENNReal.ofReal_mul hg,
          ENNReal.ofReal_sum_of_nonneg fun j hj => hμ j hj y, mul_assoc]
        exact mul_le_mul_right (mul_le_mul_left (Finset.sum_le_sum_of_subset hF') _) _

/-- The summed brackets as one real number: `N₁ · 9E + N₂ I = ofReal (9 N₁ E + N₂ I)`. -/
theorem ofReal_bracket_eq (N₁ N₂ : ℕ) {E I : ℝ} (hE : 0 ≤ E) (hI : 0 ≤ I) :
    (N₁ : ℝ≥0∞) * (9 * ENNReal.ofReal E) + (N₂ : ℝ≥0∞) * ENNReal.ofReal I =
      ENNReal.ofReal (9 * (N₁ : ℝ) * E + (N₂ : ℝ) * I) := by
  have h9 : (0 : ℝ) ≤ 9 := by norm_num
  have hN₁ : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
  have hN₂ : (0 : ℝ) ≤ N₂ := Nat.cast_nonneg _
  rw [ENNReal.ofReal_add (mul_nonneg (mul_nonneg h9 hN₁) hE) (mul_nonneg hN₂ hI),
    ENNReal.ofReal_mul (mul_nonneg h9 hN₁), ENNReal.ofReal_mul h9, ENNReal.ofReal_mul hN₂,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  ring

/-- `c₁ E + c₂ I ≤ (c₁ + c₂)(E + I) ≤ (c₁ + c₂) e` for nonnegative `c₁, c₂, E, I`. -/
theorem bracket_combine {c₁ c₂ E I e : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hE : 0 ≤ E)
    (hI : 0 ≤ I) (h : E + I ≤ e) : c₁ * E + c₂ * I ≤ (c₁ + c₂) * e := by
  nlinarith [mul_le_mul_of_nonneg_left h (add_nonneg hc₁ hc₂), mul_nonneg hc₁ hI, mul_nonneg hc₂ hE]

/-- `q (u − v)²` is integrable for a bounded integrable weight `q ≥ 0`, a bounded field `u` and
`v ∈ L²`. -/
theorem integrable_mul_sub_sq {q u : Plane → ℝ} (hqm : Measurable q) (hq0 : ∀ y, 0 ≤ q y)
    {Q : ℝ} (hqQ : ∀ y, q y ≤ Q) (hqi : Integrable q) (hu : Measurable u) {B : ℝ}
    (huB : ∀ y, |u y| ≤ B) (v : H1) : Integrable fun y => q y * (u y - toL2 v y) ^ 2 := by
  refine Integrable.mono' ((hqi.mul_const (2 * B ^ 2)).add
    ((Lp.memLp (toL2 v)).integrable_sq.const_mul (2 * Q))) ?_ (ae_of_all _ fun y => ?_)
  · exact hqm.aestronglyMeasurable.mul
      ((hu.aestronglyMeasurable.sub (Lp.aestronglyMeasurable _)).pow 2)
  · have h1 : u y ^ 2 ≤ B ^ 2 := sq_le_sq' (abs_le.1 (huB y)).1 (abs_le.1 (huB y)).2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hq0 y) (sq_nonneg _))]
    show _ ≤ q y * (2 * B ^ 2) + 2 * Q * toL2 v y ^ 2
    nlinarith [mul_nonneg (hq0 y) (sq_nonneg (u y + toL2 v y)),
      mul_nonneg (sub_nonneg.2 (hqQ y)) (sq_nonneg (toL2 v y)),
      mul_nonneg (hq0 y) (sub_nonneg.2 h1)]

theorem lintegral_ofReal_mul_enorm_sq {q u : Plane → ℝ} (hq0 : ∀ y, 0 ≤ q y) (v : H1)
    (hint : Integrable fun y => q y * (u y - toL2 v y) ^ 2) :
    ∫⁻ y, ENNReal.ofReal (q y) * ‖u y - toL2 v y‖ₑ ^ 2 =
      ENNReal.ofReal (∫ y, q y * (u y - toL2 v y) ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun y => mul_nonneg (hq0 y) (sq_nonneg _))]
  refine lintegral_congr fun y => ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
    ← ENNReal.ofReal_mul (hq0 y)]

/-- **The summed brackets** of a family `F' ⊆ F` with `Λ/a_j ≤ R₀`, for `q = g Σ_{j ∈ F} μ_j`:
`Σ_n bracket(n) ≤ 9(2(⌈2R₀⌉ + 2) + 1)² ‖v‖²_{H¹} + (2⌈R₀⌉ + 3)² ∫ q (u − v)²`. -/
theorem tsum_localBracket_le {ι : Type*} {g : ℝ} (hg : 0 ≤ g) {F' F : Finset ι} (hF' : F' ⊆ F)
    (X : ι → Plane) (a : ι → ℝ) {μ : ι → Plane → ℝ} (hμ : ∀ j ∈ F, ∀ y, 0 ≤ μ j y)
    {q : Plane → ℝ} (hq : ∀ y, q y = g * ∑ j ∈ F, μ j y) {Λ R₀ : ℝ}
    (hΛ : ∀ j ∈ F', Λ / a j ≤ R₀) (u : Plane → ℝ) (v : H1)
    (hint : Integrable fun y => q y * (u y - toL2 v y) ^ 2) :
    ∑' n, localBracket g F' X a μ Λ R₀ u v n ≤
      ENNReal.ofReal (9 * (2 * ((⌈2 * R₀⌉₊ : ℝ) + 2) + 1) ^ 2 * ‖v‖ ^ 2 +
        (2 * (⌈R₀⌉₊ : ℝ) + 3) ^ 2 * ∫ y, q y * (u y - toL2 v y) ^ 2) := by
  classical
  have hq0 : ∀ y, 0 ≤ q y := fun y => by
    rw [hq]
    exact mul_nonneg hg (Finset.sum_nonneg fun j hj => hμ j hj y)
  have h2 : ∑' n : Fin 2 → ℤ, ∑ j ∈ F', (if (unitSquare n ∩ ball (X j) (Λ / a j)).Nonempty then
        ENNReal.ofReal g * ∫⁻ y, ENNReal.ofReal (μ j y) * ‖u y - toL2 v y‖ₑ ^ 2 else 0) ≤
      (((2 * ⌈R₀⌉₊ + 3) ^ 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (∫ y, q y * (u y - toL2 v y) ^ 2) := by
    rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    calc ∑ j ∈ F', ∑' n : Fin 2 → ℤ, (if (unitSquare n ∩ ball (X j) (Λ / a j)).Nonempty then
          ENNReal.ofReal g * ∫⁻ y, ENNReal.ofReal (μ j y) * ‖u y - toL2 v y‖ₑ ^ 2 else 0)
        ≤ ∑ j ∈ F', (((2 * ⌈R₀⌉₊ + 3) ^ 2 : ℕ) : ℝ≥0∞) *
            (ENNReal.ofReal g * ∫⁻ y, ENNReal.ofReal (μ j y) * ‖u y - toL2 v y‖ₑ ^ 2) :=
          Finset.sum_le_sum fun j hj => tsum_ite_unitSquare_ball_le (X := X j) (hΛ j hj)
            (ENNReal.ofReal g * ∫⁻ y, ENNReal.ofReal (μ j y) * ‖u y - toL2 v y‖ₑ ^ 2)
      _ = (((2 * ⌈R₀⌉₊ + 3) ^ 2 : ℕ) : ℝ≥0∞) *
            ∑ j ∈ F', ENNReal.ofReal g * ∫⁻ y, ENNReal.ofReal (μ j y) * ‖u y - toL2 v y‖ₑ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (((2 * ⌈R₀⌉₊ + 3) ^ 2 : ℕ) : ℝ≥0∞) *
            ∫⁻ y, ENNReal.ofReal (g * ∑ j ∈ F, μ j y) * ‖u y - toL2 v y‖ₑ ^ 2 :=
          mul_le_mul_right (sum_ofReal_mul_lintegral_le hF' hg hμ _) _
      _ = _ := by
          rw [← lintegral_ofReal_mul_enorm_sq hq0 v hint]
          simp_rw [hq]
  have hI0 : 0 ≤ ∫ y, q y * (u y - toL2 v y) ^ 2 :=
    integral_nonneg fun y => mul_nonneg (hq0 y) (sq_nonneg _)
  have e₁ : ((((2 * (⌈2 * R₀⌉₊ + 2) + 1) ^ 2 : ℕ)) : ℝ) = (2 * ((⌈2 * R₀⌉₊ : ℝ) + 2) + 1) ^ 2 := by
    norm_cast
  have e₂ : ((((2 * ⌈R₀⌉₊ + 3) ^ 2 : ℕ)) : ℝ) = (2 * (⌈R₀⌉₊ : ℝ) + 3) ^ 2 := by
    norm_cast
  simp only [localBracket]
  rw [tsum_add, ← e₁, ← e₂, ← ofReal_bracket_eq _ _ (sq_nonneg _) hI0]
  exact add_le_add (tsum_sum_boxOffsets_bigSquare _ v).le h2

end Cubes

open Cubes
open LTFixedRank (H1)

namespace BandSites

/-- The fast weight in band units: `κ⁻² W(y/κ) = g Σ_{j fast} μ_{Ĉ_j}(y)`. -/
theorem bandScale_fastWeight_eq {ι : Type*} [Fintype ι] {S : BandSites ι} (hκ : 0 < S.κ)
    (y : Plane) :
    (S.κ ^ 2)⁻¹ * fastWeight S.g S.C S.fast (S.κ⁻¹ • y) =
      S.g * ∑ j ∈ S.fast, dens (S.bs (S.C j)) y := by
  simp only [fastWeight, BandSites.bs, dens_bandScale_apply hκ, ← Finset.mul_sum]
  ring

/-- The fast weight in band units is measurable, nonnegative, bounded and integrable. -/
theorem CubesHyp.bandFastWeight_props {ι : Type*} [Fintype ι] {S : BandSites ι}
    {κc : BandConsts} {ν β M : ℝ} (hC : S.CubesHyp κc ν β M) (hg : 0 < S.g) :
    Measurable (fun y => S.g * ∑ j ∈ S.fast, dens (S.bs (S.C j)) y) ∧
      (∀ y, 0 ≤ S.g * ∑ j ∈ S.fast, dens (S.bs (S.C j)) y) ∧
      (∃ Q, ∀ y, S.g * ∑ j ∈ S.fast, dens (S.bs (S.C j)) y ≤ Q) ∧
      Integrable (fun y => S.g * ∑ j ∈ S.fast, dens (S.bs (S.C j)) y) := by
  choose! b hb using hC.dens_bdd
  have h1 : Measurable (fun y => S.g * ∑ j ∈ S.fast, dens (S.bs (S.C j)) y) :=
    (Finset.measurable_sum _ fun j hj => hC.dens_meas j hj).const_mul _
  have h2 : ∀ y, 0 ≤ S.g * ∑ j ∈ S.fast, dens (S.bs (S.C j)) y :=
    fun y => mul_nonneg hg.le (Finset.sum_nonneg fun j hj => hC.dens_nonneg j hj y)
  have h3 : ∃ Q, ∀ y, S.g * ∑ j ∈ S.fast, dens (S.bs (S.C j)) y ≤ Q :=
    ⟨S.g * ∑ j ∈ S.fast, b j, fun y =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => hb j hj y) hg.le⟩
  have h4 : ∀ j ∈ S.fast, Integrable (dens (S.bs (S.C j))) := fun j hj => by
    refine ⟨(hC.dens_meas j hj).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (hC.dens_nonneg j hj)),
      hC.lintegral_dens j hj]
    exact ENNReal.one_lt_top
  exact ⟨h1, h2, h3, (integrable_finsetSum _ h4).const_mul _⟩

/-- The physical fast weight `W = g Σ_{j fast} μ_{C_j}` is measurable, nonnegative, bounded and
integrable. -/
theorem CubesHyp.fastWeight_props {ι : Type*} [Fintype ι] {S : BandSites ι} {κc : BandConsts}
    {ν β M : ℝ} (hC : S.CubesHyp κc ν β M) (hg : 0 < S.g) :
    Measurable (fastWeight S.g S.C S.fast) ∧ (∀ y, 0 ≤ fastWeight S.g S.C S.fast y) ∧
      BddAbove (Set.range (fastWeight S.g S.C S.fast)) ∧
      Integrable (fastWeight S.g S.C S.fast) := by
  have hκ : 0 < S.κ := hC.vec.κ_pos
  obtain ⟨hqm, hq0, ⟨Q, hQ⟩, hqi⟩ := hC.bandFastWeight_props hg
  have e : fastWeight S.g S.C S.fast =
      fun x => S.κ ^ 2 * (S.g * ∑ j ∈ S.fast, dens (S.bs (S.C j)) (S.κ • x)) := by
    funext x
    rw [← bandScale_fastWeight_eq hκ, inv_smul_smul₀ hκ.ne',
      mul_inv_cancel_left₀ (pow_pos hκ 2).ne']
  rw [e]
  refine ⟨(hqm.comp (measurable_const_smul S.κ)).const_mul _,
    fun x => mul_nonneg (by positivity) (hq0 _), ⟨S.κ ^ 2 * Q, ?_⟩,
    (hqi.comp_smul hκ.ne').const_mul _⟩
  rintro _ ⟨x, rfl⟩
  exact mul_le_mul_of_nonneg_left (hQ _) (by positivity)

/-- The band-unit pole field `û_i^*(y) = u_i^*(y/κ)` is continuous: it is the real part of the
band-unit field at the pole, which is Lipschitz. -/
theorem SiteFieldBounds.continuous_bandPoleField {ι : Type*} [Fintype ι] {S : BandSites ι}
    {κc : BandConsts} {h : S.VecHyp κc} {i : ι} {C : ℝ} (hB : S.SiteFieldBounds κc h i C) :
    Continuous fun y => S.poleField κc i (S.κ⁻¹ • y) := by
  obtain ⟨K, hK⟩ := hB.lipschitz (mem_ball_self (half_pos hB.rho_pos))
  have e : (fun y => S.poleField κc i (S.κ⁻¹ • y)) = (S.bandVec h i).poleField :=
    funext fun y => (S.bandVec_poleField h i y).symm
  rw [e]
  exact Complex.continuous_re.comp hK.continuous

theorem SiteFieldBounds.measurable_poleField {ι : Type*} [Fintype ι] {S : BandSites ι}
    {κc : BandConsts} {h : S.VecHyp κc} {i : ι} {C : ℝ} (hB : S.SiteFieldBounds κc h i C) :
    Measurable (S.poleField κc i) := by
  have e : S.poleField κc i = fun x => S.poleField κc i (S.κ⁻¹ • (S.κ • x)) :=
    funext fun x => by rw [inv_smul_smul₀ h.κ_pos.ne']
  rw [e]
  exact (hB.continuous_bandPoleField.comp (continuous_const_smul S.κ)).measurable

theorem SiteFieldBounds.bdd_poleField {ι : Type*} [Fintype ι] {S : BandSites ι}
    {κc : BandConsts} {h : S.VecHyp κc} {i : ι} {C : ℝ} (hB : S.SiteFieldBounds κc h i C) :
    ∃ B, ∀ x, |S.poleField κc i x| ≤ B := by
  obtain ⟨B, hB'⟩ := hB.poleFieldBounds.bdd
  exact ⟨B, fun x => by simpa only [inv_smul_smul₀ h.κ_pos.ne'] using hB' (S.κ • x)⟩

end BandSites

/-- **The energy step**: for an active site `i` and `δ > 0`, one `v ∈ H¹` bounds the summed
brackets of every family of fast sites by `N(R₀)(e_i + δ)`. -/
theorem BandSites.CubesHyp.exists_tsum_localBracket_le {ι : Type*} [Fintype ι]
    {S : BandSites ι} {κc : BandConsts} {ν β M Cf : ℝ} (hC : S.CubesHyp κc ν β M)
    (hg : 0 < S.g) {i : ι} (hi : i ∈ S.active) (hF : S.SiteFieldBounds κc hC.vec i Cf) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ v : H1, ∀ F' : Finset ι, F' ⊆ S.fast → ∀ Λ R₀ : ℝ, 0 ≤ R₀ → (∀ j ∈ F', Λ / S.a j ≤ R₀) →
      ∑' n, localBracket S.g F' S.xb S.a (fun j => dens (S.bs (S.C j))) Λ R₀
          (fun y => S.poleField κc i (S.κ⁻¹ • y)) v n ≤
        ENNReal.ofReal (bracketConst R₀ * (S.eBand κc i + δ)) := by
  have hκ : 0 < S.κ := hC.vec.κ_pos
  obtain ⟨hWm, hW0, hWb, hWi⟩ := hC.fastWeight_props hg
  obtain ⟨hqm, hq0, ⟨Q, hQ⟩, hqi⟩ := hC.bandFastWeight_props hg
  have hdil : respEnergy 1 (fun y => S.g * ∑ j ∈ S.fast, dens (S.bs (S.C j)) y)
      (fun y => S.poleField κc i (S.κ⁻¹ • y)) ≤ S.eBand κc i := by
    rw [← funext (BandSites.bandScale_fastWeight_eq hκ)]
    exact FastF.respEnergy_dilate_le hκ hWm hW0 hWb hWi hF.measurable_poleField
      hF.bdd_poleField
  obtain ⟨Bu, hBu⟩ := hF.poleFieldBounds.bdd
  obtain ⟨v, hv⟩ : ∃ v : H1, LTFixedRank.innerU 1 v v +
      ∫ y, (S.g * ∑ j ∈ S.fast, dens (S.bs (S.C j)) y) *
        (S.poleField κc i (S.κ⁻¹ • y) - LTFixedRank.toL2 v y) ^ 2 <
      respEnergy 1 (fun y => S.g * ∑ j ∈ S.fast, dens (S.bs (S.C j)) y)
        (fun y => S.poleField κc i (S.κ⁻¹ • y)) + δ :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ hδ)
  have hint := integrable_mul_sub_sq hqm hq0 hQ hqi hF.continuous_bandPoleField.measurable hBu v
  refine ⟨v, fun F' hF' Λ R₀ _ hΛ => (tsum_localBracket_le hg.le hF' S.xb S.a hC.dens_nonneg
    (q := fun y => S.g * ∑ j ∈ S.fast, dens (S.bs (S.C j)) y) (fun _ => rfl) hΛ _ v hint).trans
    (ENNReal.ofReal_le_ofReal ?_)⟩
  have hE : LTFixedRank.innerU 1 v v = ‖v‖ ^ 2 := by
    rw [LTFixedRank.innerU_self, LTFixedRank.norm_sq_eq]
    ring
  have hI0 : 0 ≤ ∫ y, (S.g * ∑ j ∈ S.fast, dens (S.bs (S.C j)) y) *
      (S.poleField κc i (S.κ⁻¹ • y) - LTFixedRank.toL2 v y) ^ 2 :=
    integral_nonneg fun y => mul_nonneg (hq0 y) (sq_nonneg _)
  beta_reduce
  rw [bracketConst]
  exact bracket_combine (by positivity) (by positivity) (sq_nonneg _) hI0 (by linarith)

end LTSmallExp.Comparison
