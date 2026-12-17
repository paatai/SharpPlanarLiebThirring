import LTSmallExp.Comparison.Basic
import LTSmallExp.Comparison.Fields.Band
import LTSmallExp.Comparison.TraceExp.SummationBump
import LTSmallExp.Comparison.TraceExp.SummationLayer
import LTSmallExp.Comparison.TraceExp.SummationPole
import LTSmallExp.Variation.LocalProblem

/-!
# Section 10: summation over bands (Lemma `spectral`)

(paper, lines 1201, 1777–1779, 1847–1885.) Layer cake over logarithmic bands of width
`d = d₀'`. Let `χ₀ ≥ 0` be smooth, supported in `(−11/20, 11/20)`, with `Σ_{n∈ℤ} χ₀(· − n) = 1`
(`bandBump`), and `w(x) = e^{rx} χ₀(x/d)` (`bandWeight`). Substituting `k = κe^x`, `κ = e^{dn}`,
in `M_∞(X) = ∫₀^∞ N_X(k) d(k^r)`:
`M_∞(X) = Σ_n r κ^r ∫ w(x) N_X(κe^x) dx` (`momentSum_eq_tsum_band`).
In the band `κ` a site is counted (`bandCount`) if it is fast, or active with `x ≤ z_i`; this is
`#fast + n_+(D(x))` with `D(x) = diag(z_i − x)` over the active sites. Since `|x| ≤ 11d/20 < 2d`
on the support of `w`, a site is counted iff `x ≤ z_i = log(p_i/κ)`, and
`Σ_n rκ^r ∫ w(x) 1_{x ≤ log p − dn} dx = r ∫_{−∞}^{log p} e^{ry} dy = p^r`
(`tsum_band_bandCount`). Hence Lemma `spectral` follows from its band form
`BandSumStatement`: `Σ_n rκ^r ∫ w N_V + c′rG_* ≤ Σ_n rκ^r ∫ w (bandCount + N_X) + D_*/4 + …`,
which is what the band analysis of Sections 8–10 proves (`spectral_of_bandSum`); likewise in the
compact case (`spectralCompact_of_bandSum`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank.Exps (p r)

/-- The bump of the band partition of unity: smooth, `= 1` on `[−1/2, 1/2]` and supported in
`(−11/20, 11/20)`. -/
def bandBump₀ : ℝ → ℝ :=
  ⇑({ rIn := 1 / 2, rOut := 11 / 20, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num } :
    ContDiffBump (0 : ℝ))

/-- The partition of unity `χ₀ = φ / Σ_n φ(· − n)` of the bands (paper, line 1201). -/
def bandBump (x : ℝ) : ℝ := bandBump₀ x / ∑' n : ℤ, bandBump₀ (x - n)

/-- The band weight `w(x) = e^{rx} χ₀(x/d)` (paper, line 1779). -/
def bandWeight (r d x : ℝ) : ℝ := Real.exp (r * x) * bandBump (x / d)

/-- The momentum `κ = e^{dn}` of the band `n`, `d = d₀'`. -/
def bandMom (g : ℝ) (n : ℤ) : ℝ := Real.exp (Scales.d₀' g * n)

/-- The number of sites counted in the band `n` at `x` (paper, lines 1849–1852): the fast sites
(`z_i > 2d`) and the active sites (`|z_i| ≤ 2d`) with `x ≤ z_i`, where `z_i = log(p_i/κ)`. For a
configuration this is `#fast + n_+(D(x))`. -/
def bandCount {ι : Type*} [Fintype ι] (pl : ι → ℝ) (g : ℝ) (n : ℤ) (x : ℝ) : ℕ :=
  (Finset.univ.filter fun i =>
    2 * Scales.d₀' g < Real.log (pl i / bandMom g n) ∨
      (|Real.log (pl i / bandMom g n)| ≤ 2 * Scales.d₀' g ∧
        x ≤ Real.log (pl i / bandMom g n))).card

theorem bandBump_nonneg (x : ℝ) : 0 ≤ bandBump x := by
  unfold bandBump bandBump₀
  exact div_nonneg (ContDiffBump.nonneg _) (BandBump.tsum_nonneg' _ x)

theorem contDiff_bandBump (m : ℕ) : ContDiff ℝ m bandBump := by
  unfold bandBump bandBump₀
  exact ContDiff.div (ContDiffBump.contDiff _) (BandBump.contDiff_tsum _ (by norm_num) m)
    fun x => (lt_of_lt_of_le one_pos (BandBump.one_le_tsum _ (by norm_num) (by norm_num) x)).ne'

theorem support_bandBump : Function.support bandBump ⊆ Ioo (-(11 / 20)) (11 / 20) := by
  intro x hx
  have h : bandBump₀ x ≠ 0 := fun h => hx (by simp only [bandBump, h, zero_div])
  have h' := BandBump.abs_lt_of_ne_zero _ h
  exact abs_lt.1 (by simpa using h')

/-- `Σ_{n ∈ ℤ} χ₀(x − n) = 1`. -/
theorem hasSum_bandBump (x : ℝ) : HasSum (fun n : ℤ => bandBump (x - n)) 1 := by
  unfold bandBump bandBump₀
  exact BandBump.hasSum_div _ (by norm_num) (by norm_num) x

theorem bandWeight_nonneg (r d x : ℝ) : 0 ≤ bandWeight r d x :=
  mul_nonneg (Real.exp_pos _).le (bandBump_nonneg _)

theorem contDiff_bandWeight (r d : ℝ) (m : ℕ) : ContDiff ℝ m (bandWeight r d) :=
  (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul
    ((contDiff_bandBump m).comp (contDiff_id.div_const d))

theorem support_bandWeight (r : ℝ) {d : ℝ} (hd : 0 < d) :
    Function.support (bandWeight r d) ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d) := by
  intro x hx
  have h : bandBump (x / d) ≠ 0 := fun h => hx (by simp only [bandWeight, h, mul_zero])
  have hm := support_bandBump h
  rw [mem_Ioo, lt_div_iff₀ hd, div_lt_iff₀ hd] at hm
  constructor <;> linarith [hm.1, hm.2]

/-- The scale invariant derivative bounds `d^k |w^{(k)}| ≤ W₀`, `k ≤ 7`, for `0 ≤ rd ≤ 1`, as
required by the trace expansion (`trace_final`). -/
theorem bandWeight_iteratedDeriv_le : ∃ W₀ : ℝ, 0 < W₀ ∧ ∀ r d : ℝ, 0 ≤ r → 0 < d → r * d ≤ 1 →
    ∀ k ≤ 7, ∀ x, d ^ k * |iteratedDeriv k (bandWeight r d) x| ≤ W₀ :=
  BandBump.iteratedDeriv_le contDiff_bandBump support_bandBump

/-- Layer cake over the bands (paper, lines 1201 and 1779):
`M_∞(X) = Σ_n r κ^r ∫ w(x) N_X(κe^x) dx`, `κ = e^{dn}`. -/
theorem momentSum_eq_tsum_band {γ : ℝ} (hγ : 0 < γ) {X : Plane → ℝ} (hX : IsPot γ X) {d : ℝ}
    (hd : 0 < d) :
    momentSum ⊤ γ X = ∑' n : ℤ, ENNReal.ofReal (r γ * Real.exp (r γ * (d * n))) *
      ∫⁻ x, ENNReal.ofReal (bandWeight (r γ) d x) *
        capCount ⊤ X (Real.exp (d * n) * Real.exp x) := by
  have hanti : Antitone fun y : ℝ => (capCount ⊤ X (Real.exp y) : ℝ≥0∞) := fun a b hab =>
    ENat.toENNReal_le.2 (min_le_min_left _
      (negCount_anti X (Real.exp_pos a).le (Real.exp_le_exp.2 hab)))
  rw [momentSum_eq_lintegral_capCount' hγ hX ⊤, BandLayer.lintegral_Ioi_eq_lintegral_exp,
    BandLayer.lintegral_band (contDiff_bandBump 0).continuous.measurable bandBump_nonneg
      hasSum_bandBump (LTFixedRank.Exps.r_pos hγ).le hd hanti.measurable.aemeasurable]
  refine tsum_congr fun n => ?_
  congr 1
  refine lintegral_congr fun x => ?_
  rw [Real.exp_add]
  rfl

/-- The bookkeeping identity (paper, lines 1849–1852): fast sites and active sites below their
mark, summed over the bands, give `Σ_i p_i^r`. -/
theorem tsum_band_bandCount {ι : Type*} [Fintype ι] {g : ℝ} (hg : 0 < g) (pl : ι → ℝ)
    (hpl : ∀ i, 0 < pl i) :
    ∑' n : ℤ, ENNReal.ofReal (r g * Real.exp (r g * (Scales.d₀' g * n))) *
      ∫⁻ x, ENNReal.ofReal (bandWeight (r g) (Scales.d₀' g) x) * (bandCount pl g n x : ℝ≥0∞) =
    ENNReal.ofReal (∑ i, pl i ^ r g) := by
  classical
  have hd : 0 < Scales.d₀' g := Scales.d₀'_pos hg
  have hr : 0 < r g := LTFixedRank.Exps.r_pos hg
  have hpt : ∀ (n : ℤ) (x : ℝ),
      ENNReal.ofReal (bandWeight (r g) (Scales.d₀' g) x) * (bandCount pl g n x : ℝ≥0∞) =
        ∑ i, ENNReal.ofReal (bandWeight (r g) (Scales.d₀' g) x) *
          (Iic (Real.log (pl i))).indicator (fun _ => (1 : ℝ≥0∞)) (Scales.d₀' g * n + x) := by
    intro n x
    rw [← Finset.mul_sum]
    by_cases hw : bandWeight (r g) (Scales.d₀' g) x = 0
    · rw [hw, ENNReal.ofReal_zero, zero_mul, zero_mul]
    congr 1
    have hx := support_bandWeight (r g) hd hw
    unfold bandCount
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlog : Real.log (pl i / bandMom g n) = Real.log (pl i) - Scales.d₀' g * n := by
      rw [bandMom, Real.log_div (hpl i).ne' (Real.exp_pos _).ne', Real.log_exp]
    have hiff : (2 * Scales.d₀' g < Real.log (pl i / bandMom g n) ∨
        (|Real.log (pl i / bandMom g n)| ≤ 2 * Scales.d₀' g ∧
          x ≤ Real.log (pl i / bandMom g n))) ↔
        Scales.d₀' g * n + x ∈ Iic (Real.log (pl i)) := by
      rw [hlog, mem_Iic]
      constructor
      · rintro (h | ⟨_, h⟩)
        · linarith [hx.2]
        · linarith
      · intro h
        by_cases h2 : 2 * Scales.d₀' g < Real.log (pl i) - Scales.d₀' g * n
        · exact Or.inl h2
        · refine Or.inr ⟨abs_le.2 ⟨by linarith [hx.1], by linarith⟩, by linarith⟩
    by_cases hc : Scales.d₀' g * n + x ∈ Iic (Real.log (pl i))
    · rw [ite_eq_left (hiff.2 hc), Set.indicator_of_mem hc]
    · rw [ite_eq_right (fun h => hc (hiff.1 h)), Set.indicator_of_notMem hc]
  have hmeas : ∀ (n : ℤ) (i : ι), Measurable fun x =>
      ENNReal.ofReal (bandWeight (r g) (Scales.d₀' g) x) *
        (Iic (Real.log (pl i))).indicator (fun _ => (1 : ℝ≥0∞)) (Scales.d₀' g * n + x) :=
    fun n i => (ENNReal.measurable_ofReal.comp
      (contDiff_bandWeight (r g) (Scales.d₀' g) 0).continuous.measurable).mul
      ((measurable_const.indicator measurableSet_Iic).comp (measurable_const_add _))
  calc ∑' n : ℤ, ENNReal.ofReal (r g * Real.exp (r g * (Scales.d₀' g * n))) *
        ∫⁻ x, ENNReal.ofReal (bandWeight (r g) (Scales.d₀' g) x) * (bandCount pl g n x : ℝ≥0∞)
      = ∑' n : ℤ, ∑ i, ENNReal.ofReal (r g * Real.exp (r g * (Scales.d₀' g * n))) *
          ∫⁻ x, ENNReal.ofReal (bandWeight (r g) (Scales.d₀' g) x) *
            (Iic (Real.log (pl i))).indicator (fun _ => (1 : ℝ≥0∞)) (Scales.d₀' g * n + x) := by
        refine tsum_congr fun n => ?_
        rw [← Finset.mul_sum, ← lintegral_finsetSum _ fun i _ => hmeas n i]
        congr 1
        exact lintegral_congr fun x => hpt n x
    _ = ∑ i, ∑' n : ℤ, ENNReal.ofReal (r g * Real.exp (r g * (Scales.d₀' g * n))) *
          ∫⁻ x, ENNReal.ofReal (bandWeight (r g) (Scales.d₀' g) x) *
            (Iic (Real.log (pl i))).indicator (fun _ => (1 : ℝ≥0∞)) (Scales.d₀' g * n + x) :=
        Summable.tsum_finsetSum fun i _ => CompleteLattice.summable
    _ = ∑ i, ENNReal.ofReal (pl i ^ r g) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold bandWeight
        rw [← BandLayer.lintegral_band (contDiff_bandBump 0).continuous.measurable bandBump_nonneg
          hasSum_bandBump hr.le hd (measurable_const.indicator measurableSet_Iic).aemeasurable,
          BandLayer.lintegral_exp_mul_indicator hr, Real.rpow_def_of_pos (hpl i),
          mul_comm (Real.log (pl i))]
    _ = ENNReal.ofReal (∑ i, pl i ^ r g) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ => (Real.rpow_pos_of_pos (hpl i) _).le).symm

/-- **Lemma `spectral` in band form** (paper, lines 1777–1885): the same quantifiers and
constants as `SpectralStatement`, with `M_∞(V)`, `Σ p_i^r` and `M_∞(X)` replaced by their band
decompositions (`momentSum_eq_tsum_band`, `tsum_band_bandCount`):
`Σ_n rκ^r ∫ w N_V(κe^x) + c′rG_* ≤ Σ_n rκ^r ∫ w (bandCount + N_X(κe^x)) + D_*/4 + εηℋ +
ετ𝒫(R) + C r (T/J)² 𝔅`. -/
def BandSumStatement : Prop := ∀ c : ℝ, 0 < c → ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, 0 < β → β ≤ β₀ →
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∃ CZ₀ : ℝ, ∀ CZ : ℝ, CZ₀ ≤ CZ →
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∃ c₀s : ℝ, 0 < c₀s ∧ ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ c₀s →
    ∃ c' C : ℝ, 0 < c' ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι) (B : ℝ), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        cfg.BoundaryBound g B →
        (∑' n : ℤ, ENNReal.ofReal (r g * Real.exp (r g * (Scales.d₀' g * n))) *
            ∫⁻ x, ENNReal.ofReal (bandWeight (r g) (Scales.d₀' g) x) *
              capCount ⊤ cfg.V (bandMom g n * Real.exp x)) +
          ENNReal.ofReal (c' * r g * cfg.Gs g M) ≤
        (∑' n : ℤ, ENNReal.ofReal (r g * Real.exp (r g * (Scales.d₀' g * n))) *
            ∫⁻ x, ENNReal.ofReal (bandWeight (r g) (Scales.d₀' g) x) *
              ((bandCount (cfg.pl g) g n x : ℝ≥0∞) +
                capCount ⊤ (cfg.X g c₀ CZ) (bandMom g n * Real.exp x))) +
          ENNReal.ofReal (cfg.Dstar g / 4 + ε * Scales.η c₀ g * cfg.HH g +
            ε * Scales.τ g * price g (cfg.R g) +
            C * r g * (Scales.T₀ g / Scales.J g) ^ 2 * B)

/-- **Lemma `spectral`, compact case, in band form** (paper, line 1193 and lines 1777–1885). -/
def BandSumCompactStatement : Prop := ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, 0 < β → β ≤ β₀ →
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν →
        (∑' n : ℤ, ENNReal.ofReal (r g * Real.exp (r g * (Scales.d₀' g * n))) *
            ∫⁻ x, ENNReal.ofReal (bandWeight (r g) (Scales.d₀' g) x) *
              capCount ⊤ cc.V (bandMom g n * Real.exp x)) +
          ENNReal.ofReal (c' * r g * Gstar g (Scales.d₀' g) (g ^ M) cc.t cc.x) ≤
        ∑' n : ℤ, ENNReal.ofReal (r g * Real.exp (r g * (Scales.d₀' g * n))) *
          ∫⁻ x, ENNReal.ofReal (bandWeight (r g) (Scales.d₀' g) x) *
            (bandCount cc.t g n x : ℝ≥0∞)

/-- Lemma `spectral` from its band form: `momentSum_eq_tsum_band` for `V` and for `X`
(`Config.eventually_X`), `tsum_band_bandCount` with `p_i > 0`, additivity of the lower integral
(`x ↦ N_X(κe^x)` is antitone, hence measurable) and of the sum over bands. -/
theorem spectral_of_bandSum (h : BandSumStatement) : SpectralStatement := by
  intro c hc
  obtain ⟨β₀, hβ₀, h1⟩ := h c hc
  refine ⟨β₀, hβ₀, fun β hβ hββ => ?_⟩
  obtain ⟨ν₀, hν₀, h2⟩ := h1 β hβ hββ
  refine ⟨ν₀, hν₀, fun ν hν hνν => ?_⟩
  obtain ⟨CZ₀, h3⟩ := h2 ν hν hνν
  refine ⟨max CZ₀ 0, fun CZ hCZ => ?_⟩
  obtain ⟨M₀, h4⟩ := h3 CZ (le_of_max_le_left hCZ)
  refine ⟨M₀, fun M hM => ?_⟩
  obtain ⟨c₀s, hc₀s, h5⟩ := h4 M hM
  refine ⟨c₀s, hc₀s, fun c₀ hc₀ hc₀c => ?_⟩
  obtain ⟨c', C, hc', hC, h6⟩ := h5 c₀ hc₀ hc₀c
  refine ⟨c', C, hc', hC, fun ε hε => ?_⟩
  filter_upwards [h6 ε hε, Config.eventually_X c₀ CZ hc₀ (le_of_max_le_right hCZ),
    self_mem_nhdsWithin] with g hband hXg hg
  intro ι _ cfg B hb hh hB
  have hg : 0 < g := hg
  have hd := Scales.d₀'_pos hg
  have hX := (hXg ι cfg c β ν hb hh).2.2.1
  have hband := hband ι cfg B hb hh hB
  simp only [bandMom] at hband
  have hmeas : ∀ n : ℤ, Measurable fun x => ENNReal.ofReal (bandWeight (r g) (Scales.d₀' g) x) *
      (capCount ⊤ (cfg.X g c₀ CZ) (Real.exp (Scales.d₀' g * n) * Real.exp x) : ℝ≥0∞) := by
    intro n
    have hanti : Antitone fun x : ℝ =>
        (capCount ⊤ (cfg.X g c₀ CZ) (Real.exp (Scales.d₀' g * n) * Real.exp x) : ℝ≥0∞) :=
      fun a b hab => ENat.toENNReal_le.2 (min_le_min_left _ (negCount_anti _
        (mul_pos (Real.exp_pos _) (Real.exp_pos a)).le
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hab) (Real.exp_pos _).le)))
    exact (ENNReal.measurable_ofReal.comp
      (contDiff_bandWeight (r g) (Scales.d₀' g) 0).continuous.measurable).mul hanti.measurable
  have hsplit : ∀ n : ℤ, ENNReal.ofReal (r g * Real.exp (r g * (Scales.d₀' g * n))) *
      ∫⁻ x, ENNReal.ofReal (bandWeight (r g) (Scales.d₀' g) x) *
        ((bandCount (cfg.pl g) g n x : ℝ≥0∞) +
          capCount ⊤ (cfg.X g c₀ CZ) (Real.exp (Scales.d₀' g * n) * Real.exp x)) =
      (ENNReal.ofReal (r g * Real.exp (r g * (Scales.d₀' g * n))) *
          ∫⁻ x, ENNReal.ofReal (bandWeight (r g) (Scales.d₀' g) x) *
            (bandCount (cfg.pl g) g n x : ℝ≥0∞)) +
        ENNReal.ofReal (r g * Real.exp (r g * (Scales.d₀' g * n))) *
          ∫⁻ x, ENNReal.ofReal (bandWeight (r g) (Scales.d₀' g) x) *
            capCount ⊤ (cfg.X g c₀ CZ) (Real.exp (Scales.d₀' g * n) * Real.exp x) := by
    intro n
    rw [← mul_add, ← lintegral_add_right _ (hmeas n)]
    congr 1
    exact lintegral_congr fun x => mul_add _ _ _
  simp only [hsplit] at hband
  rw [tsum_add, tsum_band_bandCount hg (cfg.pl g) (Config.pl_pos hg hb hh)] at hband
  rw [momentSum_eq_tsum_band hg (cfg.isPot_V g hb) hd, momentSum_eq_tsum_band hg hX hd]
  have hR0 : ∀ y, 0 ≤ cfg.R g y := cfg.R_nonneg g
  have hB0 : 0 ≤ B := by
    refine le_trans ?_ hB
    refine mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ => ?_)
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg (hb.t_pos i).le _) (Real.exp_pos _).le
    · exact le_rfl
  have hrest : 0 ≤ cfg.Dstar g / 4 + ε * Scales.η c₀ g * cfg.HH g +
      ε * Scales.τ g * price g (cfg.R g) + C * r g * (Scales.T₀ g / Scales.J g) ^ 2 * B := by
    have h1 := cfg.Dstar_nonneg g hg hb
    have h2 : 0 ≤ ε * Scales.η c₀ g * cfg.HH g :=
      mul_nonneg (mul_nonneg hε.le (Scales.η_pos c₀ g).le) (cfg.HH_nonneg g)
    have h3 : 0 ≤ ε * Scales.τ g * price g (cfg.R g) :=
      mul_nonneg (mul_nonneg hε.le (Scales.τ_pos g).le) (price_nonneg hR0)
    have h4 : 0 ≤ C * r g * (Scales.T₀ g / Scales.J g) ^ 2 * B :=
      mul_nonneg (mul_nonneg (mul_nonneg hC.le (LTFixedRank.Exps.r_pos hg).le) (sq_nonneg _)) hB0
    linarith
  have hsum : 0 ≤ ∑ i, cfg.pl g i ^ r g :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (cfg.pl_nonneg g i) _
  have e : ∑ i, cfg.pl g i ^ r g + cfg.Dstar g / 4 + ε * Scales.η c₀ g * cfg.HH g +
      ε * Scales.τ g * price g (cfg.R g) + C * r g * (Scales.T₀ g / Scales.J g) ^ 2 * B =
      ∑ i, cfg.pl g i ^ r g + (cfg.Dstar g / 4 + ε * Scales.η c₀ g * cfg.HH g +
        ε * Scales.τ g * price g (cfg.R g) + C * r g * (Scales.T₀ g / Scales.J g) ^ 2 * B) := by
    ring
  rw [e, ENNReal.ofReal_add hsum hrest]
  refine hband.trans (le_of_eq ?_)
  ring

/-- The compact case of Lemma `spectral` from its band form. -/
theorem spectralCompact_of_bandSum (h : BandSumCompactStatement) :
    SpectralCompactStatement := by
  obtain ⟨β₀, hβ₀, h1⟩ := h
  refine ⟨β₀, hβ₀, fun β hβ hββ => ?_⟩
  obtain ⟨ν₀, hν₀, h2⟩ := h1 β hβ hββ
  refine ⟨ν₀, hν₀, fun ν hν hνν => ?_⟩
  obtain ⟨M₀, h3⟩ := h2 ν hν hνν
  refine ⟨M₀, fun M hM => ?_⟩
  obtain ⟨c', hc', h4⟩ := h3 M hM
  refine ⟨c', hc', ?_⟩
  filter_upwards [h4, self_mem_nhdsWithin] with g hband hg
  intro ι _ cc hh
  have hg : 0 < g := hg
  have hband := hband ι cc hh
  simp only [bandMom] at hband
  rw [tsum_band_bandCount hg cc.t hh.t_pos] at hband
  rw [momentSum_eq_tsum_band hg (CompactConfig.isPot_V hg hh) (Scales.d₀'_pos hg)]
  exact hband

end LTSmallExp.Comparison
