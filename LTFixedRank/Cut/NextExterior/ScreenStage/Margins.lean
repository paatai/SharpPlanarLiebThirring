import LTFixedRank.Bessel.Bounds
import LTFixedRank.Screen.Joining

/-!
# The margins of a stage from the depths (interface)

Paper, Section 4.3, last paragraph: "the depths give the margins `(margins)`". Used by
`screen_of_stage_seq` (`Cut/NextExterior/ScreenStage.lean`) to feed `screenout_ev`. The response
depths `τ` enter only through the bounds of `depth_bounds` (`Screen/Component/Depth.lean`) in the
native units of each component (testing momentum `u/sC`, inner radius `S' = sC A'`).

Route (`T_i = log(sC_i/k)`, `log(sC_i/u) = (1 + o(1)) T_i` by `huw`, `K₀(t) = log(1/t) + O(1)` for
`t ≤ 1` and `K₀` decreasing, `Bessel/Bounds.lean`; `sC A' ≥ 1` eventually, so
`log(1/(uA)) ≤ log(1/(uA')) ≤ log(sC/u)`):
* `τ ≤ C T` (upper depth);
* `(margin₀)`: `K₀(uA) ≥ log(1/(uA)) - C ≥ (κ - o(1)) T` by `hsmall`;
* `(margin₁)`: `τ - K₀(uA) ≥ (1 - ε) log(1/(uA')) - log(1/(uA)) - C ≥ log(A/A') - ε (1 + o(1)) T - C
  ≥ (c₀/2) T` by `hgap'`;
* `(margin₂)`: with `D = |x_i - x_{i'}| ≥ e^{κ T_i} A_i` (`hsep`): `K₀(uA_i) - K₀(uD) ≥ log(D/A_i) - C`
  if `uD ≤ 1`, and `≥ K₀(uA_i) - K₀(1)` otherwise;
* `τ → ∞`: `τ ≥ (1/2) log(A/A') ≥ (c₀/2) T ≥ c₀ c/(2γ)` (`hdeep`, `γ → 0`).
-/

open MeasureTheory Filter Topology Metric

noncomputable section

namespace LTFixedRank

namespace ScreenStage

theorem besselK0_le_log_three_add {z : ℝ} (hz : 0 < z) (h1 : z ≤ 1) :
    besselK0 z ≤ Real.log 3 + Real.log z⁻¹ := by
  refine (besselK0_le_log hz).trans ?_
  rw [← Real.log_mul (by norm_num) (inv_pos.2 hz).ne']
  refine Real.log_le_log (by positivity) ?_
  have : 1 ≤ z⁻¹ := one_le_inv_iff₀.2 ⟨hz, h1⟩
  rw [div_eq_mul_inv]; linarith

theorem log_three_le_two : Real.log 3 ≤ 2 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith

theorem tendsto_div_gamma {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (hγ0 : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0))
    {c : ℝ} (hc : 0 < c) : Tendsto (fun n => c / γ n) (𝔘 : Filter ℕ) atTop := by
  have h : Tendsto γ (𝔘 : Filter ℕ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hγ0, Eventually.of_forall hγ⟩
  simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.comp h).const_mul_atTop hc

/-- The logarithmic identities of the route. -/
theorem log_ids {u k s A A' : ℝ} (hu : 0 < u) (hk : 0 < k) (hs : 0 < s) (hA : 0 < A)
    (hA' : 0 < A') :
    Real.log (1 / (u / s)) = Real.log (s / k) - Real.log (u / k) ∧
    Real.log (u * A)⁻¹ = -Real.log (u / k) - Real.log (k * A) ∧
    Real.log (1 / (u / s)) - Real.log (s * A') = Real.log (u * A)⁻¹ + Real.log (A / A') := by
  rw [one_div, Real.log_inv, Real.log_inv, Real.log_div hu.ne' hs.ne', Real.log_div hs.ne' hk.ne',
    Real.log_div hu.ne' hk.ne', Real.log_mul hu.ne' hA.ne', Real.log_mul hk.ne' hA.ne',
    Real.log_mul hs.ne' hA'.ne', Real.log_div hA.ne' hA'.ne']
  refine ⟨by ring, by ring, by ring⟩

/-! ### The inequalities at one index (`T = log(sC/k)`, `a = log(u/k)`, `p = log(kA)`) -/

theorem lA_ge {T a p ε κ κm : ℝ} (hT0 : 0 ≤ T) (hw : |a| ≤ ε * T) (hp : p ≤ -(κ * T))
    (hεκ : ε ≤ κm / 4) (hκκ : κm ≤ κ) : 3 / 4 * κm * T ≤ -a - p := by
  have h1 := (abs_le.1 hw).2
  have : ε * T ≤ κm / 4 * T := mul_le_mul_of_nonneg_right hεκ hT0
  have : κm * T ≤ κ * T := mul_le_mul_of_nonneg_right hκκ hT0
  linarith

theorem tau_le {T a τ C Cs ε : ℝ} (hT0 : 0 ≤ T) (hw : |a| ≤ ε * T) (hε1 : ε ≤ 1 / 2)
    (hCi : max C 1 ≤ Cs) (hup : τ ≤ C * (T - a)) : τ ≤ 2 * Cs * T := by
  obtain ⟨h1, h2⟩ := abs_le.1 hw
  have hεT : ε * T ≤ 1 / 2 * T := mul_le_mul_of_nonneg_right hε1 hT0
  have hTa : 0 ≤ T - a := by linarith
  have e1 : C * (T - a) ≤ max C 1 * (T - a) := mul_le_mul_of_nonneg_right (le_max_left _ _) hTa
  have e2 : max C 1 * (T - a) ≤ Cs * (2 * T) :=
    mul_le_mul hCi (by linarith) hTa ((zero_le_one.trans (le_max_right _ _)).trans hCi)
  linarith

theorem delta_tau_le {δ τ Cs κm T : ℝ} (hδ0 : 0 < δ) (hτ : τ ≤ 2 * Cs * T)
    (hδκ : δ * (2 * Cs) ≤ κm / 2) (hT0 : 0 ≤ T) : δ * τ ≤ κm / 2 * T := by
  have h1 := mul_le_mul_of_nonneg_left hτ hδ0.le
  have h2 := mul_le_mul_of_nonneg_right hδκ hT0
  have : δ * (2 * Cs * T) = δ * (2 * Cs) * T := by ring
  linarith

theorem big_of_le {κm T M : ℝ} (hκm0 : 0 < κm) (hTM : M ≤ T) (hM : 12 ≤ κm * M) :
    12 ≤ κm * T := hM.trans (mul_le_mul_of_nonneg_left hTM hκm0.le)

theorem margin1_real {δ ε c₀ T lA g τ x0 : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hε0 : 0 < ε)
    (hδε : δ + ε ≤ c₀ / 4) (hlow : (1 - ε) * (lA + g) ≤ τ) (hg0 : 0 ≤ lA + g)
    (hsum : lA + g ≤ 2 * T) (hg : c₀ * T ≤ g) (hc4 : 4 ≤ c₀ * T) (hx0 : x0 ≤ Real.log 3 + lA)
    (hl3 : Real.log 3 ≤ 2) (hc₀ : 0 < c₀) : δ * τ ≤ τ - x0 := by
  have h1 : (1 - δ) * ((1 - ε) * (lA + g)) ≤ (1 - δ) * τ :=
    mul_le_mul_of_nonneg_left hlow (by linarith)
  have h2 : (1 - δ - ε) * (lA + g) ≤ (1 - δ) * ((1 - ε) * (lA + g)) := by
    have : 0 ≤ δ * ε * (lA + g) := mul_nonneg (mul_nonneg hδ0.le hε0.le) hg0
    nlinarith
  have h3 : (δ + ε) * (lA + g) ≤ c₀ / 4 * (2 * T) :=
    mul_le_mul hδε hsum hg0 (by positivity)
  nlinarith

theorem stage_margins {nc : ℕ} (γ : ℕ → ℝ) (hγ : ∀ n, 0 < γ n)
    (hγ0 : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0)) (k u : ℕ → ℝ) (hk : ∀ n, 0 < k n)
    (hu : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < u n)
    (centre : ℕ → Fin nc → Plane) (sC A A' τ : ℕ → Fin nc → ℝ) (hsC : ∀ n i, 0 < sC n i)
    (hA' : ∀ n i, 0 < A' n i ∧ A' n i < A n i)
    (hsA' : ∀ i, Tendsto (fun n => sC n i * A' n i) (𝔘 : Filter ℕ) atTop)
    (hdeep : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, c / γ n ≤ Real.log (sC n i / k n))
    (hsmall : ∃ κ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
      k n * A n i ≤ Real.exp (-(κ * Real.log (sC n i / k n))))
    (hsep : ∃ κ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i i', i ≠ i' →
      Real.exp (κ * Real.log (sC n i / k n)) * A n i ≤ ‖centre n i - centre n i'‖)
    (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hgap' : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
      c₀ * Real.log (sC n i / k n) ≤ Real.log (A n i / A' n i))
    (huw : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
      |Real.log (u n / k n)| ≤ ε * Real.log (sC n i / k n))
    (hτlow : ∀ i, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      (1 - ε) * (Real.log (1 / (u n / sC n i)) - Real.log (sC n i * A' n i)) ≤ τ n i)
    (hτup : ∀ i, ∃ C, ∀ᶠ n in (𝔘 : Filter ℕ),
      τ n i ≤ C * Real.log (1 / (u n / sC n i))) :
    ∃ δ > 0, (∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, δ * τ n i ≤ besselK0 (u n * A n i)) ∧
      (∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, δ * τ n i ≤ τ n i - besselK0 (u n * A n i)) ∧
      (∀ᶠ n in (𝔘 : Filter ℕ), ∀ i i', i ≠ i' →
        δ * τ n i ≤ besselK0 (u n * A n i) - besselK0 (u n * ‖centre n i - centre n i'‖)) ∧
      ∀ i, Tendsto (fun n => τ n i) (𝔘 : Filter ℕ) atTop := by
  obtain ⟨c, hc, hdeep⟩ := hdeep
  obtain ⟨κ, hκ, hsmall⟩ := hsmall
  obtain ⟨κ', hκ', hsep⟩ := hsep
  choose C hC using hτup
  obtain ⟨Cs, hCi, hCs1⟩ : ∃ Cs : ℝ, (∀ i, max (C i) 1 ≤ Cs) ∧ 1 ≤ Cs := by
    refine ⟨1 + ∑ i, max (C i) 1, fun i => ?_, ?_⟩
    · have := Finset.single_le_sum (f := fun i => max (C i) 1)
        (fun i _ => (zero_le_one.trans (le_max_right _ _))) (Finset.mem_univ i)
      linarith
    · have : 0 ≤ ∑ i, max (C i) 1 :=
        Finset.sum_nonneg fun i _ => zero_le_one.trans (le_max_right _ _)
      linarith
  obtain ⟨κm, hκm0, hκκ, hκκ'⟩ : ∃ κm : ℝ, 0 < κm ∧ κm ≤ κ ∧ κm ≤ κ' :=
    ⟨min κ κ', lt_min hκ hκ', min_le_left _ _, min_le_right _ _⟩
  obtain ⟨ε, hε0, hε1, hεκ, hεc⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ε ≤ κm / 4 ∧ ε ≤ c₀ / 8 :=
    ⟨min (1 / 2) (min (κm / 4) (c₀ / 8)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨δ, hδ0, hδ1, hδc, hδκ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ δ ≤ c₀ / 8 ∧
      δ * (2 * Cs) ≤ κm / 2 := by
    refine ⟨min (1 / 2) (min (c₀ / 8) (κm / (4 * Cs))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    have h : min (1 / 2) (min (c₀ / 8) (κm / (4 * Cs))) ≤ κm / (4 * Cs) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hCs0 : Cs ≠ 0 := by linarith
    have e : κm / (4 * Cs) * (2 * Cs) = κm / 2 := by field_simp; ring
    have := mul_le_mul_of_nonneg_right h (by linarith : (0 : ℝ) ≤ 2 * Cs)
    linarith
  obtain ⟨M, hM0, hM12, hM4⟩ : ∃ M : ℝ, 0 < M ∧ 12 ≤ κm * M ∧ 4 ≤ c₀ * M := by
    refine ⟨12 / κm + 4 / c₀, by positivity, ?_, ?_⟩
    · have : κm * (12 / κm) = 12 := by field_simp
      have : 0 ≤ κm * (4 / c₀) := by positivity
      nlinarith
    · have : c₀ * (4 / c₀) = 4 := by field_simp
      have : 0 ≤ c₀ * (12 / κm) := by positivity
      nlinarith
  have hl3 := log_three_le_two
  -- the facts at one index
  have key : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < u n ∧ ∀ i, M ≤ Real.log (sC n i / k n) ∧
      c / γ n ≤ Real.log (sC n i / k n) ∧
      |Real.log (u n / k n)| ≤ ε * Real.log (sC n i / k n) ∧
      Real.log (k n * A n i) ≤ -(κ * Real.log (sC n i / k n)) ∧
      c₀ * Real.log (sC n i / k n) ≤ Real.log (A n i / A' n i) ∧
      0 ≤ Real.log (sC n i * A' n i) ∧
      (1 - ε) * (Real.log (u n * A n i)⁻¹ + Real.log (A n i / A' n i)) ≤ τ n i ∧
      τ n i ≤ C i * (Real.log (sC n i / k n) - Real.log (u n / k n)) := by
    have hM' : ∀ᶠ n in (𝔘 : Filter ℕ), M ≤ c / γ n :=
      (tendsto_div_gamma hγ hγ0 hc).eventually_ge_atTop M
    have hs1 : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, 1 ≤ sC n i * A' n i :=
      Filter.eventually_all.2 fun i => (hsA' i).eventually_ge_atTop 1
    have hlow : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, (1 - ε) * (Real.log (1 / (u n / sC n i)) -
        Real.log (sC n i * A' n i)) ≤ τ n i := Filter.eventually_all.2 fun i => hτlow i ε hε0
    have hup : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, τ n i ≤ C i * Real.log (1 / (u n / sC n i)) :=
      Filter.eventually_all.2 hC
    filter_upwards [hu, hM', hdeep, huw ε hε0, hsmall, hgap', hs1, hlow, hup] with n hun hMn hdn
      hwn hsn hgn hs1n hlown hupn
    refine ⟨hun, fun i => ?_⟩
    have hA0 : 0 < A n i := (hA' n i).1.trans (hA' n i).2
    obtain ⟨e1, -, e3⟩ := log_ids hun (hk n) (hsC n i) hA0 (hA' n i).1
    have hkA : 0 < k n * A n i := mul_pos (hk n) hA0
    refine ⟨hMn.trans (hdn i), hdn i, hwn i, ?_, hgn i, Real.log_nonneg (hs1n i), ?_, ?_⟩
    · exact (Real.log_le_log hkA (hsn i)).trans_eq (Real.log_exp _)
    · rw [← e3]; exact hlown i
    · rw [← e1]; exact hupn i
  refine ⟨δ, hδ0, ?_, ?_, ?_, fun i => ?_⟩
  · filter_upwards [key] with n ⟨hun, hn⟩ i
    obtain ⟨hTM, -, hw, hsm, -, -, -, hup⟩ := hn i
    have hA0 : 0 < A n i := (hA' n i).1.trans (hA' n i).2
    obtain ⟨-, e2, -⟩ := log_ids hun (hk n) (hsC n i) hA0 (hA' n i).1
    have hT0 := hM0.le.trans hTM
    have hlA := lA_ge hT0 hw hsm hεκ hκκ
    have hdt := delta_tau_le hδ0 (tau_le hT0 hw hε1 (hCi i) hup) hδκ hT0
    have hbig := big_of_le hκm0 hTM hM12
    have hK := log_inv_sub_one_le_besselK0 (mul_pos hun hA0)
    linarith
  · filter_upwards [key] with n ⟨hun, hn⟩ i
    obtain ⟨hTM, -, hw, hsm, hg, hs', hlow, -⟩ := hn i
    have hA0 : 0 < A n i := (hA' n i).1.trans (hA' n i).2
    obtain ⟨e1, e2, e3⟩ := log_ids hun (hk n) (hsC n i) hA0 (hA' n i).1
    have hT0 := hM0.le.trans hTM
    have hlA := lA_ge hT0 hw hsm hεκ hκκ
    have hlA0 : 0 ≤ Real.log (u n * A n i)⁻¹ := by
      rw [e2]; exact le_trans (by positivity) hlA
    have hz : 0 < u n * A n i := mul_pos hun hA0
    have hz1 : u n * A n i ≤ 1 := by
      rw [Real.log_inv] at hlA0
      calc u n * A n i = Real.exp (Real.log (u n * A n i)) := (Real.exp_log hz).symm
        _ ≤ Real.exp 0 := Real.exp_le_exp.2 (by linarith)
        _ = 1 := Real.exp_zero
    have hK := besselK0_le_log_three_add hz hz1
    have hεT : ε * Real.log (sC n i / k n) ≤ 1 / 2 * Real.log (sC n i / k n) :=
      mul_le_mul_of_nonneg_right hε1 hT0
    have hw1 := (abs_le.1 hw).1
    have hsum : Real.log (u n * A n i)⁻¹ + Real.log (A n i / A' n i) ≤
        2 * Real.log (sC n i / k n) := by linarith
    have hg0 : 0 ≤ Real.log (u n * A n i)⁻¹ + Real.log (A n i / A' n i) := by
      have : 0 ≤ c₀ * Real.log (sC n i / k n) := mul_nonneg hc₀.le hT0
      linarith
    exact margin1_real hδ0 hδ1 hε0 (by linarith) hlow hg0 hsum hg
      (hM4.trans (mul_le_mul_of_nonneg_left hTM hc₀.le)) hK hl3 hc₀
  · filter_upwards [key, hsep] with n ⟨hun, hn⟩ hsepn i i' hii'
    obtain ⟨hTM, -, hw, hsm, -, -, -, hup⟩ := hn i
    have hA0 : 0 < A n i := (hA' n i).1.trans (hA' n i).2
    obtain ⟨-, e2, -⟩ := log_ids hun (hk n) (hsC n i) hA0 (hA' n i).1
    have hT0 := hM0.le.trans hTM
    have hlA := lA_ge hT0 hw hsm hεκ hκκ
    have hdt := delta_tau_le hδ0 (tau_le hT0 hw hε1 (hCi i) hup) hδκ hT0
    have hbig := big_of_le hκm0 hTM hM12
    have hκT' : κm * Real.log (sC n i / k n) ≤ κ' * Real.log (sC n i / k n) :=
      mul_le_mul_of_nonneg_right hκκ' hT0
    have hz : 0 < u n * A n i := mul_pos hun hA0
    have hK := log_inv_sub_one_le_besselK0 hz
    have hD := hsepn i i' hii'
    have hD0 : 0 < ‖centre n i - centre n i'‖ :=
      lt_of_lt_of_le (mul_pos (Real.exp_pos _) hA0) hD
    have hzD : 0 < u n * ‖centre n i - centre n i'‖ := mul_pos hun hD0
    have hlD : κ' * Real.log (sC n i / k n) + Real.log (A n i) ≤
        Real.log ‖centre n i - centre n i'‖ := by
      have := Real.log_le_log (mul_pos (Real.exp_pos _) hA0) hD
      rwa [Real.log_mul (Real.exp_pos _).ne' hA0.ne', Real.log_exp] at this
    have hdiff : 3 / 4 * κm * Real.log (sC n i / k n) - 3 ≤
        besselK0 (u n * A n i) - besselK0 (u n * ‖centre n i - centre n i'‖) := by
      rcases le_or_gt (u n * ‖centre n i - centre n i'‖) 1 with h1 | h1
      · have hKD := besselK0_le_log_three_add hzD h1
        rw [Real.log_inv, Real.log_mul hun.ne' hD0.ne'] at hKD
        rw [Real.log_inv, Real.log_mul hun.ne' hA0.ne'] at hK
        linarith
      · have hKD : besselK0 (u n * ‖centre n i - centre n i'‖) ≤ besselK0 1 :=
          besselK0_antitoneOn (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 hzD) h1.le
        have h3 := besselK0_le_log (one_pos : (0 : ℝ) < 1)
        norm_num at h3
        linarith
    linarith
  · have hlim : Tendsto (fun n => c₀ / 2 * (c / γ n)) (𝔘 : Filter ℕ) atTop :=
      (tendsto_div_gamma hγ hγ0 hc).const_mul_atTop (by positivity)
    refine tendsto_atTop_mono' _ ?_ hlim
    filter_upwards [key] with n ⟨hun, hn⟩
    obtain ⟨hTM, hdn, hw, hsm, hg, -, hlow, -⟩ := hn i
    have hA0 : 0 < A n i := (hA' n i).1.trans (hA' n i).2
    obtain ⟨-, e2, -⟩ := log_ids hun (hk n) (hsC n i) hA0 (hA' n i).1
    have hT0 := hM0.le.trans hTM
    have hlA := lA_ge hT0 hw hsm hεκ hκκ
    have hlA0 : 0 ≤ Real.log (u n * A n i)⁻¹ := by
      rw [e2]; exact le_trans (by positivity) hlA
    have hg0 : 0 ≤ Real.log (u n * A n i)⁻¹ + Real.log (A n i / A' n i) := by
      have : 0 ≤ c₀ * Real.log (sC n i / k n) := mul_nonneg hc₀.le hT0
      linarith
    have h1 : 1 / 2 * (Real.log (u n * A n i)⁻¹ + Real.log (A n i / A' n i)) ≤ τ n i :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) hg0) hlow
    have : c₀ / 2 * (c / γ n) ≤ c₀ / 2 * Real.log (sC n i / k n) :=
      mul_le_mul_of_nonneg_left hdn (by positivity)
    linarith

end ScreenStage

end LTFixedRank
