import LTFixedRank.Asymp.Diagonal
import LTFixedRank.Statement

/-!
# Concentration functions along `𝔘` (Lions' alternative without vanishing)

For a sequence of probability densities `g n` on the plane which do not vanish (a fixed ball
carries mass `≥ c > 0` along `𝔘`), either the sequence is tight along `𝔘`, or it splits:
there are radii `R n → ∞` with the mass of `B(0, R n)` and of `B(0, 2 R n)` both tending to the
same `α ∈ (0, 1)`. Pure measure theory; no spectral input.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

/-- Mass of the centred ball of radius `R`. -/
def ballMass (g : Plane → ℝ≥0∞) (R : ℝ) : ℝ≥0∞ := ∫⁻ x in ball (0 : Plane) R, g x

lemma ballMass_mono (g : Plane → ℝ≥0∞) {R R' : ℝ} (h : R ≤ R') : ballMass g R ≤ ballMass g R' :=
  lintegral_mono_set (ball_subset_ball h)

lemma ballMass_le (g : Plane → ℝ≥0∞) (R : ℝ) : ballMass g R ≤ ∫⁻ x, g x :=
  setLIntegral_le_lintegral _ _

lemma lintegral_compl_ball {g : Plane → ℝ≥0∞} (h1 : ∫⁻ x, g x = 1) (R : ℝ) :
    ∫⁻ x in (ball (0 : Plane) R)ᶜ, g x = 1 - ballMass g R := by
  have h := lintegral_add_compl (μ := volume) g (s := ball (0 : Plane) R) measurableSet_ball
  rw [h1] at h
  unfold ballMass
  have hfin : ∫⁻ x in ball (0 : Plane) R, g x ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [h1]; exact ENNReal.one_ne_top) (setLIntegral_le_lintegral _ _)
  rw [← h, ENNReal.add_sub_cancel_left hfin]

/-- Lions' alternative along `𝔘`, in the absence of vanishing. -/
theorem tight_or_split {g : ℕ → Plane → ℝ≥0∞}
    (h1 : ∀ n, ∫⁻ x, g n x = 1) {R₀ c : ℝ} (hc : 0 < c)
    (hR₀ : ∀ᶠ n in (𝔘 : Filter ℕ), ENNReal.ofReal c ≤ ballMass (g n) R₀) :
    (∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ),
        ∫⁻ x in (ball (0 : Plane) R)ᶜ, g n x ≤ ENNReal.ofReal ε) ∨
      ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ R : ℕ → ℝ, Tendsto R (𝔘 : Filter ℕ) atTop ∧
        Tendsto (fun n => (ballMass (g n) (R n)).toReal) (𝔘 : Filter ℕ) (𝓝 α) ∧
        Tendsto (fun n => (ballMass (g n) (2 * R n)).toReal) (𝔘 : Filter ℕ) (𝓝 α) := by
  set q : ℕ → ℝ → ℝ := fun n R => (ballMass (g n) R).toReal with hq
  have hfin : ∀ n R, ballMass (g n) R ≠ ⊤ := fun n R =>
    ne_top_of_le_ne_top (by rw [h1 n]; exact ENNReal.one_ne_top) (ballMass_le _ _)
  have hq0 : ∀ n R, 0 ≤ q n R := fun n R => ENNReal.toReal_nonneg
  have hq1 : ∀ n R, q n R ≤ 1 := fun n R => by
    have := ballMass_le (g n) R
    rw [h1 n] at this
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top this
  have hqmono : ∀ n {R R'}, R ≤ R' → q n R ≤ q n R' := fun n R R' h =>
    ENNReal.toReal_mono (hfin n R') (ballMass_mono _ h)
  have hbdd : ∀ R, IsBdd fun n => q n R := fun R =>
    ⟨1, Eventually.of_forall fun n => by rw [abs_of_nonneg (hq0 n R)]; exact hq1 n R⟩
  set a : ℝ → ℝ := fun R => ulim fun n => q n R with ha
  have hta : ∀ R, Tendsto (fun n => q n R) (𝔘 : Filter ℕ) (𝓝 (a R)) := fun R =>
    (hbdd R).tendsto_ulim
  have ha1 : ∀ R, a R ≤ 1 := fun R =>
    le_of_tendsto (hta R) (Eventually.of_forall fun n => hq1 n R)
  have hamono : ∀ {R R'}, R ≤ R' → a R ≤ a R' := fun h =>
    le_of_tendsto_of_tendsto (hta _) (hta _) (Eventually.of_forall fun n => hqmono n h)
  have haR₀ : c ≤ a R₀ := by
    refine ge_of_tendsto (hta R₀) ?_
    filter_upwards [hR₀] with n hn
    have := ENNReal.toReal_mono (hfin n R₀) hn
    rwa [ENNReal.toReal_ofReal hc.le] at this
  set α : ℝ := ⨆ k : ℕ, a k with hα
  have hαbdd : BddAbove (Set.range fun k : ℕ => a k) := ⟨1, by rintro _ ⟨k, rfl⟩; exact ha1 k⟩
  have hle_α : ∀ R, a R ≤ α := fun R => by
    obtain ⟨k, hk⟩ := exists_nat_ge R
    exact (hamono hk).trans (le_ciSup hαbdd k)
  have hα1 : α ≤ 1 := ciSup_le fun k => ha1 k
  have hαpos : 0 < α := lt_of_lt_of_le hc (haR₀.trans (hle_α R₀))
  rcases eq_or_lt_of_le hα1 with hαeq | hαlt
  · left
    intro ε hε
    obtain ⟨k, hk⟩ : ∃ k : ℕ, 1 - ε < a k := by
      have : 1 - ε < α := by linarith
      exact exists_lt_of_lt_ciSup this
    refine ⟨k, ?_⟩
    filter_upwards [(hta k).eventually (lt_mem_nhds hk)] with n hn
    rw [lintegral_compl_ball (h1 n)]
    have hb : ballMass (g n) k = ENNReal.ofReal (q n k) := (ENNReal.ofReal_toReal (hfin n k)).symm
    rw [hb, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (hq0 n k)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · right
    refine ⟨α, hαpos, hαlt, ?_⟩
    have hchoose : ∀ k : ℕ, ∃ Rk : ℕ, k ≤ Rk ∧ α - 1 / (k + 1 : ℝ) < a Rk := by
      intro k
      have : α - 1 / (k + 1 : ℝ) < α := by
        have : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
        linarith
      obtain ⟨j, hj⟩ := exists_lt_of_lt_ciSup this
      exact ⟨max j k, le_max_right _ _, lt_of_lt_of_le hj (hamono (by exact_mod_cast le_max_left _ _))⟩
    choose Rk hRk_ge hRk_a using hchoose
    set P : ℕ → ℕ → Prop := fun k n =>
      α - 1 / (k + 1 : ℝ) < q n (Rk k) ∧ q n (2 * Rk k) < α + 1 / (k + 1 : ℝ) with hP
    have hPev : ∀ k, ∀ᶠ n in (𝔘 : Filter ℕ), P k n := by
      intro k
      have hpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      have h2 : a (2 * Rk k) < α + 1 / (k + 1 : ℝ) := by
        have := hle_α (2 * Rk k); linarith
      filter_upwards [(hta (Rk k)).eventually (lt_mem_nhds (hRk_a k)),
        (hta (2 * Rk k)).eventually (gt_mem_nhds h2)] with n hn1 hn2
      exact ⟨hn1, hn2⟩
    obtain ⟨κ, hκ, hκP⟩ := exists_diagonal hPev
    refine ⟨fun n => (Rk (κ n) : ℝ), ?_, ?_, ?_⟩
    · rw [Filter.tendsto_atTop]
      intro b
      obtain ⟨K, hK⟩ := exists_nat_ge b
      filter_upwards [hκ K] with n hn
      exact hK.trans (by exact_mod_cast hn.trans (hRk_ge (κ n)))
    · rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
      filter_upwards [hκ K, hκP] with n hn hPn
      have hle : 1 / ((κ n : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
      have h12 := hqmono n (show (Rk (κ n) : ℝ) ≤ 2 * Rk (κ n) by
        have : (0 : ℝ) ≤ Rk (κ n) := Nat.cast_nonneg _
        linarith)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hPn.1, hPn.2]
    · rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
      filter_upwards [hκ K, hκP] with n hn hPn
      have hle : 1 / ((κ n : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
      have h12 := hqmono n (show (Rk (κ n) : ℝ) ≤ 2 * Rk (κ n) by
        have : (0 : ℝ) ≤ Rk (κ n) := Nat.cast_nonneg _
        linarith)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hPn.1, hPn.2]

end LTFixedRank
