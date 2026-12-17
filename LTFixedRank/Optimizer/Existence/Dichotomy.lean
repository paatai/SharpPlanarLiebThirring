import LTFixedRank.Optimizer.Existence.Dichotomy.Counting
import LTFixedRank.Optimizer.Existence.Dichotomy.Merge
import LTFixedRank.Optimizer.Existence.Concentration

/-!
# No dichotomy at a strict increase (binding)

FGL Lemma 17 (upper half) and the binding inequality, at the level of test functions.

* `momentSum_le_split`: for `R > 0` and a potential `V`, with `V_in = V 1_{|x| < 2R}`,
  `V_out = V 1_{|x| > R}` and `s = (K₀/R²)^{1/2}`, there is `M ≤ N` with
  `Σ_{j ≤ N} k_j(V)^{2γ} ≤ (1+s)^γ (L_M ∫V_in^p + L_{N-M} ∫V_out^p) + N (s² + s)^γ`.
  (IMS localization `energy_ge_ims`, counting `exists_count_of_lt_kSq`, merging
  `sum_rpow_le_merge`.)
* `no_dichotomy`, `no_split`: a normalized maximizing sequence for `L_N` with `L_{N-1} < L_N`
  cannot split its `L^p` mass into `α ∈ (0,1)` inside `B(0, R_n)` and `1 - α` outside
  `B(0, 2R_n)`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

lemma isPot_indicator {γ : ℝ} {V : Plane → ℝ} (hV : IsPot γ V) {s : Set Plane}
    (hs : MeasurableSet s) : IsPot γ (s.indicator V) :=
  ⟨hV.1.indicator hs, Set.indicator_nonneg fun x _ => hV.2.1 x, hV.2.2.indicator hs.nullMeasurableSet⟩

lemma IsPot.locallyIntegrable {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : IsPot γ V) :
    LocallyIntegrable V :=
  hV.2.2.locallyIntegrable (ENNReal.one_le_ofReal.2 (by linarith))

lemma potentialNorm_indicator {γ : ℝ} (hγ : 0 < γ) (V : Plane → ℝ) {s : Set Plane}
    (hs : MeasurableSet s) :
    potentialNorm γ (s.indicator V) = (∫⁻ x in s, ENNReal.ofReal (V x ^ (1 + γ))) := by
  rw [potentialNorm, ← lintegral_indicator hs]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ s
  · simp [hx]
  · simp [hx, Real.zero_rpow (by linarith : (1 + γ) ≠ 0)]

lemma L_zero (γ : ℝ) : L 0 γ = 0 := by
  simp [L, momentSum]

lemma L_mono_index (γ : ℝ) : Monotone fun j => L j γ :=
  monotone_nat_of_le_succ fun j => by simpa using L_pred_le (j + 1) γ

/-- The split identity `V = V_in χ_R² + V_out ζ_R²`. -/
lemma split_cutoff {R : ℝ} (hR : 0 < R) (V : Plane → ℝ) (x : Plane) :
    V x = (ball (0 : Plane) (2 * R)).indicator V x * cutoffIn R x ^ 2 +
      (closedBall (0 : Plane) R)ᶜ.indicator V x * cutoffOut R x ^ 2 := by
  have hsum : cutoffIn R x ^ 2 + cutoffOut R x ^ 2 = 1 := by
    simp only [cutoffIn, cutoffOut, cutIn₁, cutOut₁]
    rw [add_comm]
    exact Real.sin_sq_add_cos_sq _
  by_cases h1 : ‖x‖ ≤ R
  · have h2 : x ∈ ball (0 : Plane) (2 * R) := by
      rw [mem_ball, dist_zero_right]; linarith
    have h3 : x ∉ (closedBall (0 : Plane) R)ᶜ := by
      simp [mem_closedBall, dist_zero_right, h1]
    have hc : cutoffIn R x ^ 2 = 1 := by
      rw [cutoffOut_of_norm_le hR h1] at hsum; linarith
    rw [Set.indicator_of_mem h2, Set.indicator_of_notMem h3, hc]
    ring
  · push Not at h1
    have h3 : x ∈ (closedBall (0 : Plane) R)ᶜ := by
      simp [mem_closedBall, dist_zero_right, h1]
    rw [Set.indicator_of_mem h3]
    by_cases h4 : ‖x‖ < 2 * R
    · have h2 : x ∈ ball (0 : Plane) (2 * R) := by rw [mem_ball, dist_zero_right]; exact h4
      rw [Set.indicator_of_mem h2]
      linear_combination (-(V x)) * hsum
    · push Not at h4
      have h2 : x ∉ ball (0 : Plane) (2 * R) := by
        rw [mem_ball, dist_zero_right]; exact not_lt.2 h4
      have hc : cutoffOut R x ^ 2 = 1 := by
        rw [cutoffIn_of_le_norm hR h4] at hsum; linarith
      rw [Set.indicator_of_notMem h2, hc]
      ring

lemma sum_shift_le (B : ℕ → ℝ≥0∞) (M : ℕ) (s : ℝ≥0∞) (hs : s ≠ ⊤) {γ : ℝ} (hγ : 0 < γ) :
    ∑ i ∈ Finset.range M, (B (i + 1) + s ^ 2) ^ γ ≤
      (1 + s) ^ γ * ∑ i ∈ Finset.range M, B (i + 1) ^ γ + M * (s ^ 2 + s) ^ γ := by
  calc ∑ i ∈ Finset.range M, (B (i + 1) + s ^ 2) ^ γ
      ≤ ∑ i ∈ Finset.range M, ((1 + s) ^ γ * B (i + 1) ^ γ + (s ^ 2 + s) ^ γ) :=
        Finset.sum_le_sum fun i _ => add_sq_rpow_le _ s hs hγ
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]

/-- **Localized upper bound** for `momentSum` (FGL Lemma 17, upper half). -/
theorem momentSum_le_split {γ : ℝ} (hγ : 0 < γ) : ∃ K₀ : ℝ, 0 ≤ K₀ ∧
    ∀ (N : ℕ) (R : ℝ), 0 < R → ∀ V : Plane → ℝ, IsPot γ V → ∃ M ≤ N,
      momentSum N γ V ≤
        (1 + ENNReal.ofReal (Real.sqrt (K₀ / R ^ 2))) ^ γ *
          (L M γ * (∫⁻ x in ball (0 : Plane) (2 * R), ENNReal.ofReal (V x ^ (1 + γ))) +
            L (N - M) γ * (∫⁻ x in (closedBall (0 : Plane) R)ᶜ, ENNReal.ofReal (V x ^ (1 + γ)))) +
        N * (ENNReal.ofReal (Real.sqrt (K₀ / R ^ 2)) ^ 2 +
          ENNReal.ofReal (Real.sqrt (K₀ / R ^ 2))) ^ γ := by
  obtain ⟨K₀, hK₀, hP⟩ := isPartition_cutoff
  refine ⟨K₀, hK₀, fun N R hR V hV => ?_⟩
  set K := K₀ / R ^ 2
  have hK : 0 ≤ K := by positivity
  set s := ENNReal.ofReal (Real.sqrt K)
  have hs2 : s ^ 2 = ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hK]
  set W₁ := (ball (0 : Plane) (2 * R)).indicator V
  set W₂ := (closedBall (0 : Plane) R)ᶜ.indicator V
  have hW₁ : IsPot γ W₁ := isPot_indicator hV measurableSet_ball
  have hW₂ : IsPot γ W₂ := isPot_indicator hV measurableSet_closedBall.compl
  have hcount : ∀ E : ℝ, 0 ≤ E → ∀ k : ℕ, ENNReal.ofReal (E + K) < kSq V k →
      ∃ a b : ℕ, k ≤ a + b ∧ ENNReal.ofReal E ≤ kSq W₁ a ∧ ENNReal.ofReal E ≤ kSq W₂ b :=
    fun E hE k hk => exists_count_of_lt_kSq (hP R hR) (hW₁.locallyIntegrable hγ)
      (hW₂.locallyIntegrable hγ) (split_cutoff hR V) hE hk
  obtain ⟨M, hM, hmerge⟩ := sum_rpow_le_merge (kSq_antitone W₁) (kSq_antitone W₂) hK hcount
    hγ.le N
  refine ⟨M, hM, ?_⟩
  rw [← hs2] at hmerge
  have hst : s ≠ ⊤ := ENNReal.ofReal_ne_top
  have e1 := sum_shift_le (kSq W₁) M s hst hγ
  have e2 := sum_shift_le (kSq W₂) (N - M) s hst hγ
  have m1 := momentSum_le hγ hW₁ M
  have m2 := momentSum_le hγ hW₂ (N - M)
  rw [potentialNorm_indicator hγ V measurableSet_ball] at m1
  rw [potentialNorm_indicator hγ V measurableSet_closedBall.compl] at m2
  have hN : (M : ℝ≥0∞) + ((N - M : ℕ) : ℝ≥0∞) = N := by
    rw [← Nat.cast_add, Nat.add_sub_cancel' hM]
  calc momentSum N γ V
      ≤ _ := hmerge
    _ ≤ ((1 + s) ^ γ * momentSum M γ W₁ + M * (s ^ 2 + s) ^ γ) +
        ((1 + s) ^ γ * momentSum (N - M) γ W₂ + ((N - M : ℕ) : ℝ≥0∞) * (s ^ 2 + s) ^ γ) :=
          add_le_add e1 e2
    _ ≤ ((1 + s) ^ γ * (L M γ * (∫⁻ x in ball (0 : Plane) (2 * R),
            ENNReal.ofReal (V x ^ (1 + γ)))) + M * (s ^ 2 + s) ^ γ) +
        ((1 + s) ^ γ * (L (N - M) γ * (∫⁻ x in (closedBall (0 : Plane) R)ᶜ,
            ENNReal.ofReal (V x ^ (1 + γ)))) + ((N - M : ℕ) : ℝ≥0∞) * (s ^ 2 + s) ^ γ) := by
          gcongr
    _ = _ := by
          rw [← hN]
          ring

lemma setLIntegral_compl_closedBall_le {γ : ℝ} (V : Plane → ℝ) (hnorm : potentialNorm γ V = 1)
    (R : ℝ) :
    (∫⁻ x in (closedBall (0 : Plane) R)ᶜ, ENNReal.ofReal (V x ^ (1 + γ))) ≤
      1 - (∫⁻ x in ball (0 : Plane) R, ENNReal.ofReal (V x ^ (1 + γ))) := by
  have h := lintegral_add_compl (μ := volume) (fun x => ENNReal.ofReal (V x ^ (1 + γ)))
    (measurableSet_ball (x := (0 : Plane)) (ε := R))
  rw [← potentialNorm, hnorm] at h
  have hfin : (∫⁻ x in ball (0 : Plane) R, ENNReal.ofReal (V x ^ (1 + γ))) ≠ ⊤ := by
    intro h'
    rw [h', top_add] at h
    exact ENNReal.top_ne_one h
  calc (∫⁻ x in (closedBall (0 : Plane) R)ᶜ, ENNReal.ofReal (V x ^ (1 + γ)))
      ≤ (∫⁻ x in (ball (0 : Plane) R)ᶜ, ENNReal.ofReal (V x ^ (1 + γ))) :=
        lintegral_mono_set (Set.compl_subset_compl.2 ball_subset_closedBall)
    _ = _ := ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top (by rw [add_comm]; exact h)

/-- The binding inequality fails: `L_N ≤ L_M α + L_{N-M} (1 - α)` is impossible for
`α ∈ (0,1)` and `L_{N-1} < L_N`. -/
lemma binding_contra {N M : ℕ} (hM : M ≤ N) {γ : ℝ} (hγ : 0 < γ) (hL : L (N - 1) γ < L N γ)
    {α : ℝ≥0∞} (hα0 : 0 < α) (hα1 : α < 1)
    (h : L N γ ≤ L M γ * α + L (N - M) γ * (1 - α)) : False := by
  have hLN : L N γ ≠ ⊤ := L_ne_top hγ N
  have hLN0 : L N γ ≠ 0 := (lt_of_le_of_lt bot_le hL).ne'
  have hαt : α ≠ ⊤ := ne_top_of_lt hα1
  rcases Nat.eq_zero_or_pos M with rfl | hM0
  · rw [L_zero, zero_mul, zero_add, Nat.sub_zero] at h
    have : L N γ * (1 - α) < L N γ * 1 :=
      (ENNReal.mul_lt_mul_iff_right hLN0 hLN).2 (ENNReal.sub_lt_self ENNReal.one_ne_top
        one_ne_zero hα0.ne')
    rw [mul_one] at this
    exact absurd h (not_le.2 this)
  rcases eq_or_lt_of_le hM with rfl | hMN
  · rw [Nat.sub_self, L_zero, zero_mul, add_zero] at h
    have : L M γ * α < L M γ * 1 := (ENNReal.mul_lt_mul_iff_right hLN0 hLN).2 hα1
    rw [mul_one] at this
    exact absurd h (not_le.2 this)
  · have h1 : L M γ ≤ L (N - 1) γ := L_mono_index γ (by omega)
    have h2 : L (N - M) γ ≤ L (N - 1) γ := L_mono_index γ (by omega)
    have : L M γ * α + L (N - M) γ * (1 - α) ≤ L (N - 1) γ := by
      calc L M γ * α + L (N - M) γ * (1 - α) ≤ L (N - 1) γ * α + L (N - 1) γ * (1 - α) := by
            gcongr
        _ = L (N - 1) γ := by
            rw [← mul_add, add_tsub_cancel_of_le hα1.le, mul_one]
    exact absurd (h.trans this) (not_le.2 hL)

lemma tendsto_shift {R : ℕ → ℝ} {l : Filter ℕ} (hR : Tendsto R l atTop) (K₀ : ℝ) :
    Tendsto (fun n => ENNReal.ofReal (Real.sqrt (K₀ / R n ^ 2))) l (𝓝 0) := by
  have h1 : Tendsto (fun n => K₀ / R n ^ 2) l (𝓝 0) :=
    (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hR))
  have h2 := (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).tendsto 0 |>.comp h1
  simpa [Function.comp_def] using h2

/-- **No dichotomy** (E3). Let `V n` be potentials with `∫ V_n^p = 1` and
`momentSum N γ (V n) → L N γ` along `𝔘`, and let `R n → ∞` along `𝔘`. If the masses of
`V_n^p` on `B(0, R_n)` and on `B(0, 2R_n)` both tend to `α`, then `α ∉ (0,1)` when
`L_{N-1} < L_N`. -/
theorem no_dichotomy {N : ℕ} {γ : ℝ} (hγ : 0 < γ) (hL : L (N - 1) γ < L N γ)
    (𝔘 : Ultrafilter ℕ) {V : ℕ → Plane → ℝ} (hV : ∀ n, IsPot γ (V n))
    (hnorm : ∀ n, potentialNorm γ (V n) = 1)
    (hmax : Tendsto (fun n => momentSum N γ (V n)) 𝔘 (𝓝 (L N γ)))
    {R : ℕ → ℝ} (hR : Tendsto R 𝔘 atTop) {α : ℝ≥0∞} (hα0 : 0 < α) (hα1 : α < 1)
    (h1 : Tendsto (fun n => (∫⁻ x in ball (0 : Plane) (R n), ENNReal.ofReal (V n x ^ (1 + γ))))
      𝔘 (𝓝 α))
    (h2 : Tendsto (fun n => (∫⁻ x in ball (0 : Plane) (2 * R n),
      ENNReal.ofReal (V n x ^ (1 + γ)))) 𝔘 (𝓝 α)) : False := by
  obtain ⟨K₀, hK₀, hsplit⟩ := momentSum_le_split hγ
  set s : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (Real.sqrt (K₀ / R n ^ 2))
  set bound : ℕ → ℕ → ℝ≥0∞ := fun M n =>
    (1 + s n) ^ γ * (L M γ * (∫⁻ x in ball (0 : Plane) (2 * R n),
      ENNReal.ofReal (V n x ^ (1 + γ))) + L (N - M) γ *
        (1 - (∫⁻ x in ball (0 : Plane) (R n), ENNReal.ofReal (V n x ^ (1 + γ))))) +
      N * (s n ^ 2 + s n) ^ γ
  have hev : ∀ᶠ n in (𝔘 : Filter ℕ), ∃ M ∈ Set.Iic N, momentSum N γ (V n) ≤ bound M n := by
    filter_upwards [hR.eventually_gt_atTop 0] with n hRn
    obtain ⟨M, hM, hle⟩ := hsplit N (R n) hRn (V n) (hV n)
    refine ⟨M, hM, hle.trans ?_⟩
    simp only [bound, s]
    gcongr
    exact setLIntegral_compl_closedBall_le (V n) (hnorm n) (R n)
  have hev' : (⋃ M ∈ Set.Iic N, {n | momentSum N γ (V n) ≤ bound M n}) ∈ 𝔘 := by
    refine Filter.mem_of_superset hev fun n hn => ?_
    obtain ⟨M, hM, h⟩ := hn
    exact Set.mem_biUnion hM h
  obtain ⟨M, hM, hMev⟩ := (Ultrafilter.finite_biUnion_mem_iff (Set.finite_Iic N)).1 hev'
  have hM' : M ≤ N := hM
  have hs := tendsto_shift hR K₀
  have hLM : L M γ ≠ ⊤ := L_ne_top hγ M
  have hLNM : L (N - M) γ ≠ ⊤ := L_ne_top hγ (N - M)
  have hX : Tendsto (fun n => L M γ * (∫⁻ x in ball (0 : Plane) (2 * R n),
      ENNReal.ofReal (V n x ^ (1 + γ))) + L (N - M) γ *
        (1 - (∫⁻ x in ball (0 : Plane) (R n), ENNReal.ofReal (V n x ^ (1 + γ))))) 𝔘
      (𝓝 (L M γ * α + L (N - M) γ * (1 - α))) :=
    (ENNReal.Tendsto.const_mul h2 (Or.inr hLM)).add
      (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.sub tendsto_const_nhds h1
        (Or.inl ENNReal.one_ne_top)) (Or.inr hLNM))
  have hc1 : Tendsto (fun n => (1 + s n) ^ γ) 𝔘 (𝓝 1) := by
    have := ((ENNReal.continuous_rpow_const (y := γ)).tendsto (1 + 0)).comp
      (tendsto_const_nhds.add hs)
    simpa [Function.comp_def, s] using this
  have hc2 : Tendsto (fun n => (N : ℝ≥0∞) * (s n ^ 2 + s n) ^ γ) 𝔘 (𝓝 0) := by
    have h0 : Tendsto (fun n => s n ^ 2 + s n) 𝔘 (𝓝 0) := by
      simpa [Function.comp_def] using (((ENNReal.continuous_pow 2).tendsto 0).comp hs).add hs
    have := ((ENNReal.continuous_rpow_const (y := γ)).tendsto 0).comp h0
    rw [ENNReal.zero_rpow_of_pos hγ] at this
    simpa using ENNReal.Tendsto.const_mul this (Or.inr (ENNReal.natCast_ne_top N))
  have hbound : Tendsto (bound M) 𝔘 (𝓝 (L M γ * α + L (N - M) γ * (1 - α))) := by
    have := (ENNReal.Tendsto.mul hc1 (Or.inl one_ne_zero) hX (Or.inr ENNReal.one_ne_top)).add hc2
    simpa using this
  exact binding_contra hM' hγ hL hα0 hα1 (le_of_tendsto_of_tendsto hmax hbound hMev)

/-- **No dichotomy**, in the form used by the assembly: masses as in `tight_or_split`. -/
theorem no_split {N : ℕ} (_hN : 1 ≤ N) {γ : ℝ} (hγ : 0 < γ) (h : L (N - 1) γ < L N γ)
    {V : ℕ → Plane → ℝ} (hV : ∀ n, IsPot γ (V n)) (hpn : ∀ n, potentialNorm γ (V n) = 1)
    (hmax : Tendsto (fun n => momentSum N γ (V n)) (𝔘 : Filter ℕ) (𝓝 (L N γ)))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {R : ℕ → ℝ} (hR : Tendsto R (𝔘 : Filter ℕ) atTop)
    (h1 : Tendsto (fun n => (ballMass (fun x => ENNReal.ofReal (V n x ^ (1 + γ))) (R n)).toReal)
      (𝔘 : Filter ℕ) (𝓝 α))
    (h2 : Tendsto (fun n =>
      (ballMass (fun x => ENNReal.ofReal (V n x ^ (1 + γ))) (2 * R n)).toReal)
      (𝔘 : Filter ℕ) (𝓝 α)) :
    False := by
  have hfin : ∀ n r, ballMass (fun x => ENNReal.ofReal (V n x ^ (1 + γ))) r ≠ ⊤ := fun n r =>
    ne_top_of_le_ne_top (by rw [← potentialNorm, hpn n]; exact ENNReal.one_ne_top)
      (ballMass_le _ _)
  have conv : ∀ r : ℕ → ℝ, Tendsto (fun n =>
      (ballMass (fun x => ENNReal.ofReal (V n x ^ (1 + γ))) (r n)).toReal) (𝔘 : Filter ℕ)
      (𝓝 α) → Tendsto (fun n => ∫⁻ x in ball (0 : Plane) (r n),
        ENNReal.ofReal (V n x ^ (1 + γ))) (𝔘 : Filter ℕ) (𝓝 (ENNReal.ofReal α)) := by
    intro r hr
    have := ENNReal.tendsto_ofReal hr
    refine this.congr fun n => ?_
    exact ENNReal.ofReal_toReal (hfin n (r n))
  exact no_dichotomy hγ h 𝔘 hV hpn hmax hR (ENNReal.ofReal_pos.2 hα0)
    (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hα1)
    (conv R h1) (conv (fun n => 2 * R n) h2)

end LTFixedRank
