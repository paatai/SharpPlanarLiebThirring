import LTFixedRank.Optimizer.Existence.Basic
import LTFixedRank.Optimizer.Existence.Perturb
import LTFixedRank.Optimizer.Existence.Concentration
import LTFixedRank.Optimizer.Existence.WeakLimit
import LTFixedRank.Optimizer.Existence.LocalCompact
import LTFixedRank.Analysis.Dilation
import LTFixedRank.Optimizer.Existence.Vanishing
import LTFixedRank.Optimizer.Existence.Dichotomy

/-!
# Existence of an optimizer at a strict increase (Prop. `opt`, existence part)

If `L (N-1) γ < L N γ`, the supremum defining `L N γ` is attained by an admissible potential
`V` with `k_N > 0`. This reproves, in dimension two and by concentration–compactness, the case of
Frank–Gontier–Lewin's existence theorem used by the paper: vanishing is excluded by the rank-one
bound, dichotomy by the strict increase (binding), and in the tight case the weak limit is an
optimizer because the variational eigenvalues are upper semicontinuous along tight weakly
convergent sequences.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace LTFixedRank

/-- A maximizing sequence for `L N γ`, normalized by `∫ V^p = 1`. -/
theorem exists_normalized_maxSeq {N : ℕ} {γ : ℝ} (hγ : 0 < γ) (hLpos : 0 < L N γ)
    (hLfin : L N γ ≠ ⊤) :
    ∃ V : ℕ → Plane → ℝ, (∀ n, Admissible γ (V n)) ∧ (∀ n, potentialNorm γ (V n) = 1) ∧
      Tendsto (fun n => momentSum N γ (V n)) atTop (𝓝 (L N γ)) := by
  set b : ℕ → ℝ≥0∞ := fun n => L N γ * ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2)) with hb
  have hblt : ∀ n, b n < L N γ := fun n => by
    have h1 : ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2)) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith)
    calc b n < L N γ * 1 := ENNReal.mul_lt_mul_right hLpos.ne' hLfin h1
      _ = L N γ := mul_one _
  have hex : ∀ n, ∃ V, Admissible γ V ∧ potentialNorm γ V = 1 ∧ b n < momentSum N γ V := by
    intro n
    obtain ⟨V, hV⟩ := lt_iSup_iff.1 (hblt n)
    obtain ⟨hadm, hV⟩ := lt_iSup_iff.1 hV
    have hP0 := potentialNorm_ne_zero hadm
    have hPt := potentialNorm_ne_top_of_isPot hγ hadm.isPot
    set t := (potentialNorm γ V).toReal with ht
    have htpos : 0 < t := ENNReal.toReal_pos hP0 hPt
    set s := t ^ (-(1 / (2 * γ))) with hs
    have hspos : 0 < s := Real.rpow_pos_of_pos htpos _
    refine ⟨dilate s V, admissible_dilate hspos hγ hadm, ?_, ?_⟩
    · rw [potentialNorm_dilate hspos hadm.1 hadm.2.1, ← ENNReal.ofReal_toReal hPt, ← ht,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hspos.le _), hs, ← Real.rpow_mul htpos.le]
      have : -(1 / (2 * γ)) * (2 * γ) = -1 := by field_simp
      rw [this, Real.rpow_neg_one, inv_mul_cancel₀ htpos.ne', ENNReal.ofReal_one]
    · have hq := quotient_dilate hspos N hγ.le hadm.1 hadm.2.1
      have hP1 : potentialNorm γ (dilate s V) = 1 := by
        rw [potentialNorm_dilate hspos hadm.1 hadm.2.1, ← ENNReal.ofReal_toReal hPt, ← ht,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hspos.le _), hs, ← Real.rpow_mul htpos.le]
        have : -(1 / (2 * γ)) * (2 * γ) = -1 := by field_simp
        rw [this, Real.rpow_neg_one, inv_mul_cancel₀ htpos.ne', ENNReal.ofReal_one]
      rw [hP1, div_one] at hq
      rw [hq]
      exact hV
  choose V hVadm hVP hVb using hex
  refine ⟨V, hVadm, hVP, ?_⟩
  have hup : ∀ n, momentSum N γ (V n) ≤ L N γ := fun n => by
    have := momentSum_le hγ (hVadm n).isPot N
    rwa [hVP n, mul_one] at this
  have hlow : Tendsto b atTop (𝓝 (L N γ)) := by
    have h1 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1) |>.congr
          (fun n => by simp; ring_nf)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
    have h2 := ENNReal.Tendsto.const_mul (a := L N γ) (ENNReal.tendsto_ofReal h1) (Or.inr hLfin)
    simpa [hb] using h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun n => (hVb n).le) hup

lemma momentSum_le_mul_kSq_one (N : ℕ) {γ : ℝ} (hγ : 0 < γ) (V : Plane → ℝ) :
    momentSum N γ V ≤ N * kSq V 1 ^ γ := by
  unfold momentSum
  calc ∑ j ∈ Finset.range N, kSq V (j + 1) ^ γ ≤ ∑ _j ∈ Finset.range N, kSq V 1 ^ γ :=
        Finset.sum_le_sum fun j _ => ENNReal.rpow_le_rpow (kSq_le_kSq_one V j) hγ.le
    _ = N * kSq V 1 ^ γ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma setLIntegral_ball_comp_add (f : Plane → ℝ≥0∞) (y : Plane) (R : ℝ) :
    ∫⁻ x in Metric.ball (0 : Plane) R, f (x + y) = ∫⁻ x in Metric.ball y R, f x := by
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
  rw [← lintegral_add_right_eq_self (μ := volume) ((Metric.ball y R).indicator f) y]
  congr 1
  funext x
  by_cases hx : x ∈ Metric.ball (0 : Plane) R
  · have hx' : x + y ∈ Metric.ball y R := by
      rw [Metric.mem_ball] at hx ⊢; simpa [dist_eq_norm] using hx
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
  · have hx' : x + y ∉ Metric.ball y R := by
      rw [Metric.mem_ball] at hx ⊢; simpa [dist_eq_norm] using hx
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']

lemma integrable_mul_sq_of_isPot {γ : ℝ} (hγ : 0 < γ) {V f : Plane → ℝ} (hV : IsPot γ V)
    (hf : f ∈ testFunctions) : Integrable fun x => V x * f x ^ 2 := by
  have hpq : (1 + γ).HolderConjugate ((1 + γ) / γ) := Exps.holderConjugate hγ
  have : ENNReal.HolderTriple (ENNReal.ofReal (1 + γ)) (ENNReal.ofReal ((1 + γ) / γ)) 1 :=
    hpq.ennrealOfReal
  have hc : HasCompactSupport (fun x => f x ^ 2) :=
    hf.2.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have hcont : Continuous (fun x => f x ^ 2) := hf.1.continuous.pow 2
  have hf2 : MemLp (fun x => f x ^ 2) (ENNReal.ofReal ((1 + γ) / γ)) :=
    hcont.memLp_of_hasCompactSupport hc
  exact hV.2.2.integrable_mul hf2

/-- The existence proof, given the exclusion of vanishing (a lower bound on `kSq V 1` forces
mass in some ball of fixed radius) and of dichotomy (binding at a strict increase). -/
theorem exists_maximizer_of {N : ℕ} (hN : 2 ≤ N) {γ : ℝ} (hγ : 0 < γ)
    (h : L (N - 1) γ < L N γ)
    (hvan : ∀ κ : ℝ, 0 < κ → ∃ R c : ℝ, 0 < c ∧ ∀ V : Plane → ℝ, IsPot γ V →
      potentialNorm γ V ≤ 1 → ENNReal.ofReal κ ≤ kSq V 1 →
        ∃ y : Plane, ENNReal.ofReal c ≤ ∫⁻ x in Metric.ball y R, ENNReal.ofReal (V x ^ (1 + γ)))
    (hsplit : ∀ V : ℕ → Plane → ℝ, (∀ n, IsPot γ (V n)) → (∀ n, potentialNorm γ (V n) = 1) →
      Tendsto (fun n => momentSum N γ (V n)) (𝔘 : Filter ℕ) (𝓝 (L N γ)) → ∀ α : ℝ, 0 < α →
      α < 1 → ∀ R : ℕ → ℝ, Tendsto R (𝔘 : Filter ℕ) atTop →
      Tendsto (fun n => (ballMass (fun x => ENNReal.ofReal (V n x ^ (1 + γ))) (R n)).toReal)
        (𝔘 : Filter ℕ) (𝓝 α) →
      Tendsto (fun n => (ballMass (fun x => ENNReal.ofReal (V n x ^ (1 + γ))) (2 * R n)).toReal)
        (𝔘 : Filter ℕ) (𝓝 α) → False) :
    ∃ V, Admissible γ V ∧ momentSum N γ V = L N γ * potentialNorm γ V ∧ 0 < kSq V N := by
  have hLfin : L N γ ≠ ⊤ := L_ne_top hγ N
  have hLpos : 0 < L N γ := lt_of_le_of_lt bot_le h
  obtain ⟨V1, hV1adm, hV1P, hV1lim⟩ := exists_normalized_maxSeq hγ hLpos hLfin
  have hV1U : Tendsto (fun n => momentSum N γ (V1 n)) (𝔘 : Filter ℕ) (𝓝 (L N γ)) :=
    hV1lim.mono_left le_atTop
  -- a uniform lower bound for the ground state
  set ℓ := (L N γ).toReal with hℓ
  have hℓpos : 0 < ℓ := ENNReal.toReal_pos hLpos.ne' hLfin
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set κ := (ℓ / (2 * N)) ^ (1 / γ) with hκ
  have hκpos : 0 < κ := Real.rpow_pos_of_pos (by positivity) _
  have hkev : ∀ᶠ n in (𝔘 : Filter ℕ), ENNReal.ofReal κ ≤ kSq (V1 n) 1 := by
    have hhalf : ENNReal.ofReal (ℓ / 2) < L N γ := by
      rw [← ENNReal.ofReal_toReal hLfin, ← hℓ]
      exact (ENNReal.ofReal_lt_ofReal_iff hℓpos).2 (by linarith)
    filter_upwards [hV1U.eventually (lt_mem_nhds hhalf)] with n hn
    by_contra hlt
    rw [not_le] at hlt
    have h1 : kSq (V1 n) 1 ^ γ < ENNReal.ofReal κ ^ γ := ENNReal.rpow_lt_rpow hlt hγ
    have h2 : ENNReal.ofReal κ ^ γ = ENNReal.ofReal (ℓ / (2 * N)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg hκpos.le hγ.le, hκ, ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hγ.ne', Real.rpow_one]
    have h3 : (N : ℝ≥0∞) * ENNReal.ofReal (ℓ / (2 * N)) = ENNReal.ofReal (ℓ / 2) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hNpos.le]
      congr 1
      field_simp
    have h4 : (N : ℝ≥0∞) * kSq (V1 n) 1 ^ γ ≤ (N : ℝ≥0∞) * ENNReal.ofReal (ℓ / (2 * N)) := by
      gcongr; exact (h1.trans_eq h2).le
    have := (momentSum_le_mul_kSq_one N hγ (V1 n)).trans h4
    rw [h3] at this
    exact absurd (hn.trans_le this) (lt_irrefl _)
  -- no vanishing: translate mass into a fixed ball
  obtain ⟨R₀, c, hc, hRc⟩ := hvan κ hκpos
  have hy : ∀ n, ∃ y : Plane, ENNReal.ofReal κ ≤ kSq (V1 n) 1 →
      ENNReal.ofReal c ≤ ∫⁻ x in Metric.ball y R₀, ENNReal.ofReal (V1 n x ^ (1 + γ)) := by
    intro n
    by_cases hk : ENNReal.ofReal κ ≤ kSq (V1 n) 1
    · obtain ⟨y, hy⟩ := hRc (V1 n) (hV1adm n).isPot (hV1P n).le hk
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose y hy using hy
  set V2 : ℕ → Plane → ℝ := fun n x => V1 n (x + y n) with hV2
  have hV2pot : ∀ n, IsPot γ (V2 n) := fun n => isPot_comp_add (hV1adm n).isPot (y n)
  have hV2P : ∀ n, potentialNorm γ (V2 n) = 1 := fun n => by
    rw [hV2, potentialNorm_comp_add, hV1P n]
  have hV2M : ∀ n, momentSum N γ (V2 n) = momentSum N γ (V1 n) := fun n => by
    rw [hV2, momentSum_comp_add]
  have hV2U : Tendsto (fun n => momentSum N γ (V2 n)) (𝔘 : Filter ℕ) (𝓝 (L N γ)) := by
    simpa only [hV2M] using hV1U
  set g : ℕ → Plane → ℝ≥0∞ := fun n x => ENNReal.ofReal (V2 n x ^ (1 + γ)) with hg
  have hg1 : ∀ n, ∫⁻ x, g n x = 1 := fun n => hV2P n
  have hgR : ∀ᶠ n in (𝔘 : Filter ℕ), ENNReal.ofReal c ≤ ballMass (g n) R₀ := by
    filter_upwards [hkev] with n hn
    have := hy n hn
    unfold ballMass
    rw [hg]
    simp only [hV2]
    rwa [setLIntegral_ball_comp_add (fun x => ENNReal.ofReal (V1 n x ^ (1 + γ))) (y n) R₀]
  -- tightness
  have htight : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ),
      ∫⁻ x in (Metric.ball (0 : Plane) R)ᶜ, ENNReal.ofReal (V2 n x ^ (1 + γ)) ≤
        ENNReal.ofReal ε := by
    rcases tight_or_split hg1 hc hgR with ht | ⟨α, hα0, hα1, R, hR, h1, h2⟩
    · exact ht
    · exact (hsplit V2 hV2pot hV2P hV2U α hα0 hα1 R hR h1 h2).elim
  -- weak limit
  obtain ⟨W, hW, hWP, hweak⟩ := exists_weakLimit hγ hV2pot (c := 1)
    (fun n => by rw [hV2P n, ENNReal.ofReal_one])
  rw [ENNReal.ofReal_one] at hWP
  -- uniform relative form bound `1/2`
  set K : ℝ≥0∞ := (L 1 γ * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-(1 + γ))) * 1) ^ (1 / γ) with hK
  set A : ℝ := 1 / 2 * K.toReal with hA
  have hA0 : 0 ≤ A := by positivity
  have hVA : ∀ n, ∀ f ∈ testFunctions, ∫ x, V2 n x * f x ^ 2 ≤ kin f / 2 + A * massSq f := by
    intro n f hf
    have := integral_mul_sq_le_eps hγ (L_one_ne_top hγ) (hV2pot n) hf (ε := 1 / 2) (by norm_num)
    rw [hV2P n] at this
    rw [hA]
    linarith
  -- upper semicontinuity of the min–max values
  have husc : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in (𝔘 : Filter ℕ), ∀ j,
      kSq (V2 n) j ≤ kSq W j + ENNReal.ofReal (δ * (2 * A + 1)) := by
    intro δ hδ
    filter_upwards [tendsto_form_sub hγ (l := (𝔘 : Filter ℕ)) hV2pot hW
      (fun n => (hV2P n).le) hweak htight hδ] with n hn j
    refine kSq_le_kSq_add hδ.le (fun f hf => ?_) (hVA n) j
    have h1 := hn f hf
    have h2 : ∫ x, (V2 n x - W x) * f x ^ 2 = (∫ x, V2 n x * f x ^ 2) - ∫ x, W x * f x ^ 2 := by
      rw [← integral_sub (integrable_mul_sq_of_isPot hγ (hV2pot n) hf) (integrable_mul_sq_of_isPot hγ hW hf)]
      congr 1; funext x; ring
    rw [h2] at h1
    linarith [le_abs_self ((∫ x, V2 n x * f x ^ 2) - ∫ x, W x * f x ^ 2)]
  -- the limit carries the full moment
  have hkWfin : ∀ j, kSq W (j + 1) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top (kSq_one_ne_top hγ (L_one_ne_top hγ) hW) (kSq_le_kSq_one W j)
  have hMW : L N γ ≤ momentSum N γ W := by
    by_contra hlt
    rw [not_le] at hlt
    set F : ℝ → ℝ≥0∞ := fun δ =>
      ∑ j ∈ Finset.range N, (kSq W (j + 1) + ENNReal.ofReal δ) ^ γ with hF
    have hFt : Tendsto F (𝓝 0) (𝓝 (momentSum N γ W)) := by
      unfold momentSum
      refine tendsto_finsetSum _ fun j _ => ?_
      have h1 : Tendsto (fun δ : ℝ => kSq W (j + 1) + ENNReal.ofReal δ) (𝓝 0)
          (𝓝 (kSq W (j + 1))) := by
        have := tendsto_const_nhds (x := kSq W (j + 1)) |>.add
          (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0 : ℝ))))
        simpa using this
      exact (ENNReal.continuous_rpow_const.tendsto _).comp h1
    obtain ⟨r, hr, hFr⟩ := Metric.eventually_nhds_iff.1 (hFt.eventually (gt_mem_nhds hlt))
    have hδ0 : F (r / 2) < L N γ := hFr (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
    set δ := r / 2 / (2 * A + 1) with hδ
    have hδpos : 0 < δ := by positivity
    have hδA : δ * (2 * A + 1) = r / 2 := by rw [hδ]; field_simp
    have hev := husc δ hδpos
    rw [hδA] at hev
    have hev2 := hV2U.eventually (lt_mem_nhds hδ0)
    obtain ⟨n, hn1, hn2⟩ := (hev.and hev2).exists
    have : momentSum N γ (V2 n) ≤ F (r / 2) :=
      Finset.sum_le_sum fun j _ => ENNReal.rpow_le_rpow (hn1 (j + 1)) hγ.le
    exact absurd (hn2.trans_le this) (lt_irrefl _)
  -- conclusion
  have hWne : ¬ W =ᵐ[volume] 0 := by
    intro h0
    have : momentSum N γ W = 0 := by
      unfold momentSum
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [kSq_eq_zero_of_ae_zero h0 (by omega), ENNReal.zero_rpow_of_pos hγ]
    rw [this] at hMW
    exact absurd (hLpos.trans_le hMW) (lt_irrefl _)
  have hWadm : Admissible γ W := ⟨hW.1, hW.2.1, hW.2.2, hWne⟩
  have hup := momentSum_le hγ hW N
  have hLP : L N γ * potentialNorm γ W ≤ L N γ := by
    calc L N γ * potentialNorm γ W ≤ L N γ * 1 := by gcongr
      _ = L N γ := mul_one _
  refine ⟨W, hWadm, le_antisymm hup (hLP.trans hMW), ?_⟩
  -- `k_N > 0` by the strict increase
  rw [pos_iff_ne_zero]
  intro hk0
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hsplitM : momentSum (M + 1) γ W = momentSum M γ W := by
    unfold momentSum
    rw [Finset.sum_range_succ, hk0, ENNReal.zero_rpow_of_pos hγ, add_zero]
  have h1 := momentSum_le hγ hW M
  have h2 : L M γ * potentialNorm γ W ≤ L M γ := by
    calc L M γ * potentialNorm γ W ≤ L M γ * 1 := by gcongr
      _ = L M γ := mul_one _
  simp only [Nat.add_sub_cancel] at h
  have := hMW.trans (hsplitM ▸ le_rfl) |>.trans (h1.trans h2)
  exact absurd (h.trans_le this) (lt_irrefl _)

theorem exists_maximizer {N : ℕ} (hN : 2 ≤ N) {γ : ℝ} (hγ : 0 < γ)
    (h : L (N - 1) γ < L N γ) :
    ∃ V, Admissible γ V ∧ momentSum N γ V = L N γ * potentialNorm γ V ∧ 0 < kSq V N :=
  exists_maximizer_of hN hγ h (fun _ hκ => exists_ball_of_kSq_one_ge hγ hκ)
    (fun _ hV hpn hmax _ hα0 hα1 _ hR h1 h2 =>
      no_split (by omega) hγ h hV hpn hmax hα0 hα1 hR h1 h2)

end LTFixedRank
