import LTFixedRank.Shallow.TinyCores
import LTFixedRank.Shallow.AbsorbedScreen
import LTFixedRank.Spectral.Resolvent.Gap
import LTFixedRank.Tree.Completions.MinMax

/-!
# The background gap persists under tiny nonnegative additions

`FinalStage.background_gap_add`: for `b > 0` and nonnegative `T_n ∈ Lᵖ` with
`T_n ≤ e^{-b/γ}` a.e., eventually and uniformly on the shallow window,
`-u²` is not an eigenvalue of `-Δ - (W + T_n)` and `u² ‖R_u^{W + T_n}‖ ≤ 2`.

Route: `F.background` (`k_{m+1}(W₀)² = 0`, `k_m(W₀)² ≥ 4u²`), `absorbed_Z_small`
(`Z ≤ M` a.e. with `M/u²` tiny) and `e^{-b/γ}/u² → 0` on the window; min–max under the
bounded addition `Z + T_n` (`kSq_add_bdd_le`, `kSq_le_kSq_add_bdd`, a.e. via `kSq_congr_ae`)
puts every `k_j²` of `W + T_n` either below `u²/2` or above `4u²`, and the gap data of
`ResolventGap` with `c ≤ u²/2` give the resolvent bound (`norm_resolvent_le_two_of_gap_half`).
The module `Tree.Completions.MinMax` is a leaf (no Tree dependencies).
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace LTFixedRank

namespace BackgroundGap

open ResolventGap

variable {γ : ℝ} {W : Plane → ℝ} {u : ℝ}

/-- Gap data when every `k_j²` is either `≤ u²/2` or `≥ 4u²`: then `c ≤ u²/2` and `κ i ≥ 4u²`. -/
theorem exists_gapData_half (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) (hgap : NoEigenAt W u) :
    ∃ D : GapData W u,
      (∀ j, 1 ≤ j → kSq W j ≤ ENNReal.ofReal (u ^ 2 / 2) ∨ ENNReal.ofReal (4 * u ^ 2) ≤ kSq W j) →
      D.c ≤ u ^ 2 / 2 ∧ ∀ i, 4 * u ^ 2 ≤ D.κ i := by
  obtain ⟨Cf, hCf⟩ := ResolventGap.exists_formV_le hγ hWm hW0 hW
  have hgard : ∀ w : H1, 1 / 2 * ‖grad w‖ ^ 2 - max Cf 0 * ‖toL2 w‖ ^ 2 ≤ resForm W u w w := by
    intro w
    rw [resForm_apply, innerU_self]
    have := hCf w
    have h1 : Cf * ‖toL2 w‖ ^ 2 ≤ max Cf 0 * ‖toL2 w‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    nlinarith [sq_nonneg ‖grad w‖, sq_nonneg u, sq_nonneg ‖toL2 w‖, mul_nonneg (sq_nonneg u) (sq_nonneg ‖toL2 w‖)]
  by_cases h0 : W =ᵐ[volume] 0
  · refine ⟨GapData.mk 0 Fin.elim0 Fin.elim0 ⟨fun i => i.elim0, fun i => i.elim0⟩
      (fun i => i.elim0) (fun i => i.elim0) 0 (by positivity) (fun w _ => by
        rw [resForm_apply, innerU_self, ResolventGap.formV_eq_zero_of_ae hγ hWm hW h0]
        nlinarith [sq_nonneg ‖grad w‖]) (1 / 2) (by norm_num) (max Cf 0) hgard,
      fun _ => ⟨by positivity, fun i => i.elim0⟩⟩
  have hA : Admissible γ W := ⟨hWm, hW0, hW, h0⟩
  have hfin : ∀ j, 1 ≤ j → kSq W j ≠ ⊤ := fun j hj => kSq_ne_top hγ hA hj
  have hex : ∃ j, kSq W (j + 1) < ENNReal.ofReal (u ^ 2) := by
    have ht := tendsto_eig (bsMul_isPositive hγ hA hu) (bsMul_isCompact hγ hA hu)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds one_pos))
    refine ⟨N, ?_⟩
    have := hN (N + 1) (by omega)
    by_contra hle
    push Not at hle
    exact absurd ((bs_count hγ hA hu (by omega)).1 hle) (not_le.2 this)
  classical
  obtain ⟨n, hn1, hbelow⟩ : ∃ n, kSq W (n + 1) < ENNReal.ofReal (u ^ 2) ∧
      ∀ j < n, ENNReal.ofReal (u ^ 2) < kSq W (j + 1) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj =>
      lt_of_le_of_ne (not_lt.1 (Nat.find_min hex hj)) (hgap (j + 1) (by omega)).symm⟩
  obtain ⟨e, he, heig⟩ : ∃ e : Fin n → H1, Orthonormal ℝ (fun i => toL2 (e i)) ∧
      ∀ i : Fin n, IsEigenfunction W (kSq W ((i : ℕ) + 1)).toReal.sqrt (e i) := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exact ⟨fun i => absurd i.2 (by omega), ⟨fun i => absurd i.2 (by omega),
        fun i => absurd i.2 (by omega)⟩, fun i => absurd i.2 (by omega)⟩
    · have hpos : 0 < kSq W n := by
        have := hbelow (n - 1) (by omega)
        rw [show n - 1 + 1 = n by omega] at this
        exact lt_of_le_of_lt (by simp) this
      exact minmax_attained hγ hA hpos
  obtain ⟨κ, hκdef⟩ : ∃ κ : Fin n → ℝ, κ = fun i : Fin n => (kSq W ((i : ℕ) + 1)).toReal :=
    ⟨_, rfl⟩
  have hκu : ∀ i, u ^ 2 < κ i := fun i => by
    rw [hκdef]
    exact (ENNReal.ofReal_lt_iff_lt_toReal (sq_nonneg u) (hfin _ (by omega))).1 (hbelow i i.2)
  have heig' : ∀ i v, resForm W u (e i) v = (u ^ 2 - κ i) * ⟪toL2 (e i), toL2 v⟫ := by
    intro i v
    have h := heig i v
    rw [Real.sq_sqrt ENNReal.toReal_nonneg] at h
    rw [resForm_apply, innerU_apply, hκdef]
    linarith
  obtain ⟨c, hcdef⟩ : ∃ c, c = (kSq W (n + 1)).toReal := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hcdef ▸ ENNReal.toReal_nonneg
  have hcu : c < u ^ 2 := hcdef ▸ ENNReal.toReal_lt_of_lt_ofReal hn1
  have hck : kSq W (n + 1) = ENNReal.ofReal c := by
    rw [hcdef]; exact (ENNReal.ofReal_toReal (hfin _ (by omega))).symm
  refine ⟨GapData.mk n e κ he heig' hκu c hcu (fun w hw => by
        have := ResolventGap.energy_ge_on_perp hγ hA hu he heig' hκu hc0 hcu hck hw
        rw [resForm_self]; nlinarith) (1 / 2) (by norm_num) (max Cf 0) hgard,
      fun hg => ⟨?_, ?_⟩⟩
  · show c ≤ u ^ 2 / 2
    rcases hg (n + 1) (by omega) with h | h
    · rw [hcdef]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
    · exfalso
      have : ENNReal.ofReal (u ^ 2) ≤ ENNReal.ofReal (4 * u ^ 2) :=
        ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg u])
      exact absurd (lt_of_lt_of_le hn1 (this.trans h)) (lt_irrefl _)
  · show ∀ i, 4 * u ^ 2 ≤ κ i
    intro i
    rcases hg ((i : ℕ) + 1) (by omega) with h | h
    · exfalso
      have := (hbelow i i.2).trans_le h
      rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)] at this
      nlinarith [pow_pos hu 2]
    · rw [hκdef]; exact (ENNReal.ofReal_le_iff_le_toReal (hfin _ (by omega))).1 h


/-- `u² ‖R_u^W‖ ≤ 2` when every `k_j²` is either `≤ u²/2` or `≥ 4u²`. -/
theorem norm_resolvent_le_two_of_gap_half (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u)
    (hg : ∀ j, 1 ≤ j → kSq W j ≤ ENNReal.ofReal (u ^ 2 / 2) ∨ ENNReal.ofReal (4 * u ^ 2) ≤ kSq W j) :
    NoEigenAt W u ∧ u ^ 2 * ‖resolvent W u‖ ≤ 2 := by
  have hu2 : 0 < u ^ 2 := by positivity
  have hgap : NoEigenAt W u := by
    intro j hj heq
    rcases hg j hj with h | h
    · rw [heq, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h; linarith
    · rw [heq, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h; linarith
  refine ⟨hgap, ?_⟩
  obtain ⟨D, hD⟩ := exists_gapData_half hγ hW hWm hW0 hu hgap
  obtain ⟨hc0, hκ4⟩ := hD hg
  have hc : 1 / (u ^ 2 - D.c) ≤ 2 / u ^ 2 := by
    rw [div_le_div_iff₀ (by linarith) hu2]; linarith
  have hκ : ∀ i, 1 / (D.κ i - u ^ 2) ≤ 2 / u ^ 2 := fun i => by
    have := hκ4 i
    rw [div_le_div_iff₀ (by linarith) hu2]; linarith
  have heq : resolvent W u = D.resOp hc hκ := by
    ext1 g
    rw [ResolventGap.resolvent_apply_eq_solve hγ hW hWm hW0 hu hgap D g, GapData.resOp_apply]
  rw [heq]
  calc u ^ 2 * ‖D.resOp hc hκ‖ ≤ u ^ 2 * (2 / u ^ 2) :=
        mul_le_mul_of_nonneg_left (D.norm_resOp_le hc hκ) hu2.le
    _ = 2 := by field_simp

end BackgroundGap

variable {j : ℕ} {T : OptSeq j}

private theorem kSq_one_ne_top_bga (n : ℕ) : kSq (T.V n) 1 ≠ ⊤ := by
  intro h
  have := T.normalized n
  simp [OptSeq.V] at h
  simp [momentum, h] at this

private theorem k_anti_bga (n : ℕ) {i i' : ℕ} (hi : 1 ≤ i) (hii' : i ≤ i') :
    T.k n i' ≤ T.k n i := by
  have h1 := kSq_one_ne_top_bga (T := T) n
  have hi_top : kSq (T.V n) i ≠ ⊤ := ne_top_of_le_ne_top h1 (kSq_antitone _ hi)
  exact Real.sqrt_le_sqrt (ENNReal.toReal_mono hi_top (kSq_antitone _ hii'))

private theorem k_top_pos_bga (n : ℕ) (hj : 1 ≤ j) : 0 < T.k n j := by
  have hfin : kSq (T.V n) j ≠ ⊤ := ne_top_of_le_ne_top (kSq_one_ne_top_bga n) (kSq_antitone _ hj)
  exact Real.sqrt_pos.2 (ENNReal.toReal_pos (T.opt n).top_pos.ne' hfin)

theorem eventually_gamma_le_bga (T : OptSeq j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ ε :=
  T.γ_lim (Iic_mem_nhds hε)

namespace FinalStage

variable (F : FinalStage T)

private theorem one_le_j_bga (F : FinalStage T) : 1 ≤ j := by
  have := F.m_add_q; have := F.one_le_q; omega

variable (F : FinalStage T)

private theorem unit_pos_bga (n : ℕ) : 0 < T.k n (F.m + 1) :=
  (k_top_pos_bga n F.one_le_j_bga).trans_le
    (k_anti_bga n (by omega) (by have := F.m_add_q; have := F.one_le_q; omega))

theorem h_pos_bga (n : ℕ) : 0 < F.h n :=
  div_pos (k_top_pos_bga n F.one_le_j_bga) (F.unit_pos_bga n)

private theorem gamma_log_inv_h_bga : IsO1 fun n => T.γ n * Real.log (1 / F.h n) := by
  have hlog : Tendsto (fun n => Real.log (F.h n ^ Exps.r (T.γ n))) (𝔘 : Filter ℕ) (𝓝 0) := by
    have := ((Real.continuousAt_log one_ne_zero).tendsto).comp F.shallow_flat
    simpa [Function.comp_def, h] using this
  have e : ∀ n, T.γ n * Real.log (1 / F.h n) =
      -(1 / 2) * Real.log (F.h n ^ Exps.r (T.γ n)) := fun n => by
    rw [Real.log_rpow (F.h_pos_bga n), one_div, Real.log_inv, Exps.r]; ring
  unfold IsO1
  simp_rw [e]
  have := hlog.const_mul (-(1 / 2 : ℝ))
  rwa [mul_zero] at this

theorem exp_neg_le_of_gamma_bga {b γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (h : γ ≤ ε * b) : Real.exp (-(b / γ)) ≤ ε := by
  have h1 : b / γ < Real.exp (b / γ) := by linarith [Real.add_one_le_exp (b / γ)]
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hε]
  refine le_trans ?_ h1.le
  rw [le_div_iff₀ hγ, inv_mul_eq_div, div_le_iff₀ hε]; linarith

/-- `e^{-b/γ} / u² → 0` uniformly on the window. -/

theorem eventually_exp_div_sq_le_bga {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n),
      Real.exp (-(b / T.γ n)) / u ^ 2 ≤ ε := by
  have hlog := (isO1_iff.1 F.gamma_log_inv_h_bga) (b / 16) (by positivity)
  filter_upwards [hlog, eventually_gamma_le_bga T (show 0 < (b / 8) ^ 2 by positivity),
    eventually_gamma_le_bga T (show 0 < ε / 4 * (b / 2) by positivity)] with n hl hg1 hg2 u hu
  set γ := T.γ n
  have hγ : 0 < γ := T.γ_pos n
  set h := F.h n
  have hh : 0 < h := F.h_pos_bga n
  have hl' : Real.log (1 / h) ≤ b / (16 * γ) := by
    have := (abs_lt.1 hl).2
    rw [le_div_iff₀ (by positivity)]; linarith
  set t := γ ^ (-(1 / 2 : ℝ))
  have ht : t = (Real.sqrt γ)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hγ.le]
  have hsq : Real.sqrt γ ≤ b / 8 := by
    rw [Real.sqrt_le_left (by positivity)]; exact hg1
  have hsγ : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have ht2 : 2 * t ≤ b / (4 * γ) := by
    rw [ht, le_div_iff₀ (by positivity)]
    have : (Real.sqrt γ)⁻¹ * γ = Real.sqrt γ := by
      field_simp; rw [Real.sq_sqrt hγ.le]
    nlinarith
  have hu0 : h ^ 2 * Real.exp (-t) / 2 ≤ u := hu.1
  have hpos : 0 < h ^ 2 * Real.exp (-t) / 2 := by positivity
  have hu2 : (h ^ 2 * Real.exp (-t) / 2) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hpos.le hu0 2
  have hh4 : (h ^ 4)⁻¹ ≤ Real.exp (b / (4 * γ)) := by
    have : (h ^ 4)⁻¹ = Real.exp (((4 : ℕ) : ℝ) * Real.log (1 / h)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]; field_simp
    rw [this, Real.exp_le_exp]
    have : b / (4 * γ) = 4 * (b / (16 * γ)) := by field_simp; ring
    rw [this]; push_cast; linarith
  have hfin := exp_neg_le_of_gamma_bga (b := b / 2) hγ (by positivity : 0 < ε / 4) hg2
  calc Real.exp (-(b / γ)) / u ^ 2 ≤ Real.exp (-(b / γ)) / (h ^ 2 * Real.exp (-t) / 2) ^ 2 :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hu2
    _ = 4 * (Real.exp (-(b / γ)) * Real.exp (2 * t) * (h ^ 4)⁻¹) := by
        rw [show Real.exp (2 * t) = (Real.exp (-t) ^ 2)⁻¹ by
          rw [← Real.exp_nat_mul, ← Real.exp_neg]; push_cast; ring_nf]
        field_simp; norm_num
    _ ≤ 4 * (Real.exp (-(b / γ)) * Real.exp (b / (4 * γ)) * Real.exp (b / (4 * γ))) := by
        gcongr
    _ = 4 * Real.exp (-(b / 2 / γ)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; field_simp; ring
    _ ≤ 4 * (ε / 4) := by gcongr
    _ = ε := by ring


/-- **The background gap under tiny additions**: for `b > 0` and measurable `0 ≤ T_n ∈ Lᵖ` with
`T_n ≤ e^{-b/γ}` a.e., eventually on the shallow window `-u²` is not an eigenvalue of
`-Δ - (W + T_n)` and `u² ‖R_u^{W + T_n}‖ ≤ 2`. -/
theorem background_gap_add {b : ℝ} (hb : 0 < b) (Tadd : ℕ → Plane → ℝ)
    (hTm : ∀ n, Measurable (Tadd n)) (hT0 : ∀ n x, 0 ≤ Tadd n x)
    (hTp : ∀ n, MemLp (Tadd n) (ENNReal.ofReal (1 + T.γ n)))
    (hTle : ∀ n, ∀ᵐ x ∂volume, Tadd n x ≤ Real.exp (-(b / T.γ n))) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n),
      NoEigenAt (F.W n + Tadd n) u ∧ u ^ 2 * ‖resolvent (F.W n + Tadd n) u‖ ≤ 2 := by
  obtain ⟨c, hc, hZ⟩ := absorbed_Z_small F
  filter_upwards [F.background, hZ, F.eventually_exp_div_sq_le_bga hb (by norm_num : (0 : ℝ) < 1 / 4),
    eventually_gamma_le_bga T (show 0 < c / 4 by positivity)] with n hbg hZn hexp hγc u hu
  have hγ := T.γ_pos n
  have hu0 : 0 < u := lt_of_lt_of_le (by have := F.h_pos_bga n; positivity) hu.1
  have hu2 : 0 < u ^ 2 := by positivity
  obtain ⟨M₀, hM₀, hsm⟩ := hZn u hu
  set e := Real.exp (-(b / T.γ n)) with he
  set M := max M₀ 0 with hM
  set K := M + e with hK
  -- the sizes
  have hMle : M ≤ u ^ 2 / 4 := by
    have h1 : ENNReal.ofReal ((u ^ 2)⁻¹ * M₀) ≤ ENNReal.ofReal (Real.exp (-Real.exp (c / T.γ n))) :=
      le_trans le_add_self hsm
    have h2 := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 h1
    have h3 : Real.exp (-Real.exp (c / T.γ n)) ≤ 1 / 4 := by
      have hx : c / T.γ n ≤ Real.exp (c / T.γ n) := by
        linarith [Real.add_one_le_exp (c / T.γ n)]
      have h4 : Real.exp (-Real.exp (c / T.γ n)) ≤ Real.exp (-(c / T.γ n)) :=
        Real.exp_le_exp.2 (by linarith)
      refine h4.trans (exp_neg_le_of_gamma_bga hγ (by norm_num) ?_)
      linarith
    have h5 : (u ^ 2)⁻¹ * M₀ ≤ 1 / 4 := h2.trans h3
    rw [inv_mul_le_iff₀ hu2] at h5
    exact max_le (by linarith) (by positivity)
  have hele : e ≤ u ^ 2 / 4 := by
    have := hexp u hu
    rw [div_le_iff₀ hu2] at this; linarith
  have hKle : K ≤ u ^ 2 / 2 := by linarith
  -- truncation of `Z + T`
  set Zt : Plane → ℝ := fun x => min (F.Z n x + Tadd n x) K with hZt
  have hZtm : Measurable Zt := ((F.measurable_Z n).add (hTm n)).min measurable_const
  have hZt0 : ∀ x, 0 ≤ Zt x := fun x =>
    le_min (add_nonneg (F.Z_nonneg n x) (hT0 n x)) (add_nonneg (le_max_right _ _) (Real.exp_pos _).le)
  have hZtK : ∀ x, Zt x ≤ K := fun x => min_le_right _ _
  have hae : F.W n + Tadd n =ᵐ[volume] F.W₀ n + Zt := by
    filter_upwards [hM₀, hTle n] with x hx1 hx2
    show F.W₀ n x + F.Z n x + Tadd n x = F.W₀ n x + min (F.Z n x + Tadd n x) K
    rw [min_eq_left (by rw [hK]; linarith [le_max_left M₀ 0])]; ring
  have hkW : ∀ i, kSq (F.W n + Tadd n) i = kSq (F.W₀ n + Zt) i := fun i => kSq_congr_ae hae i
  -- regularity of `W + T`
  have hV'm := F.measurable_V' n
  have hW₀m : Measurable (F.W₀ n) := hV'm.indicator (F.Ω_meas n).compl
  have hW₀0 : ∀ x, 0 ≤ F.W₀ n x := fun x => Set.indicator_nonneg (fun y _ => F.V'_nonneg n y) x
  have hW₀p : MemLp (F.W₀ n) (ENNReal.ofReal (1 + T.γ n)) :=
    (F.memLp_V' n).indicator (F.Ω_meas n).compl.nullMeasurableSet
  have hZV : ∀ x, F.Z n x ≤ F.V' n x := fun x => by
    refine (F.Z_le n x).trans ?_
    unfold U₀
    by_cases hx : x ∈ F.Ω n
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]; exact F.V'_nonneg n x
  have hZp : MemLp (F.Z n) (ENNReal.ofReal (1 + T.γ n)) :=
    (F.memLp_V' n).mono (F.measurable_Z n).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (F.Z_nonneg n x), Real.norm_of_nonneg (F.V'_nonneg n x)]
        exact hZV x)
  have hWTp : MemLp (F.W n + Tadd n) (ENNReal.ofReal (1 + T.γ n)) := (hW₀p.add hZp).add (hTp n)
  have hWTm : Measurable (F.W n + Tadd n) := (hW₀m.add (F.measurable_Z n)).add (hTm n)
  have hWT0 : ∀ x, 0 ≤ (F.W n + Tadd n) x := fun x =>
    add_nonneg (add_nonneg (hW₀0 x) (F.Z_nonneg n x)) (hT0 n x)
  -- the levels
  refine BackgroundGap.norm_resolvent_le_two_of_gap_half hγ hWTp hWTm hWT0 hu0 fun i hi => ?_
  by_cases hmi : F.m + 1 ≤ i
  · left
    calc kSq (F.W n + Tadd n) i = kSq (F.W₀ n + Zt) i := hkW i
      _ ≤ kSq (F.W₀ n + Zt) (F.m + 1) := kSq_antitone _ hmi
      _ ≤ kSq (F.W₀ n) (F.m + 1) + ENNReal.ofReal K := kSq_add_bdd_le hZtm hZt0 hZtK _
      _ = ENNReal.ofReal K := by rw [show kSq (F.W₀ n) (F.m + 1) = 0 from hbg.1, zero_add]
      _ ≤ ENNReal.ofReal (u ^ 2 / 2) := ENNReal.ofReal_le_ofReal hKle
  · right
    have him : i ≤ F.m := by omega
    calc ENNReal.ofReal (4 * u ^ 2) ≤ kSq (F.W₀ n) F.m := hbg.2 u hu (hi.trans him)
      _ ≤ kSq (F.W₀ n) i := kSq_antitone _ him
      _ ≤ kSq (F.W₀ n + Zt) i := kSq_le_kSq_add_bdd hZtm hZt0 hZtK _
      _ = kSq (F.W n + Tadd n) i := (hkW i).symm

end FinalStage

end LTFixedRank
