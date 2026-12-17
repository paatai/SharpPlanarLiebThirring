import LTFixedRank.Shallow.Setup
import LTFixedRank.Bessel.FreeKernel.ExpWeightConv
import LTFixedRank.Spectral.Resolvent.AEInvariance

/-!
# Absorption of the retained fields: smallness of `Z` and `(screenout)` for `W` (interface)

Paper, Section 5.2 ("Absorbing the portions of the retained eigenfunctions on the exterior").
With `Z = 𝟙_Ω min(V', (2 D_f)^{1/γ})` and `W = W₀ + Z`:

* `d_Z = ‖Z‖₁ + u^{-2} ‖Z‖_∞ ≤ e^{-e^{c/γ}}` uniformly on the window, from `(retainF)`
  (`Z_l ≤ s_l² e^{-s_l |x - X_l| / (4γ)}` on `Ω`) and the clearance `d_l ≥ e^{θ T_l(1)}`;
* `(screenout)` persists from `W₀` to `W`: `c G ≤ Γ^W ≤ G`, `c' Σ ≤ G - Γ^W ≤ C Σ` on `Ω²`, by the
  weighted pole bound and the Neumann step for small positive additions (`absorbed_screenOut`,
  interface).

`absorbed_Z_small` proves the first bound: on `Ω`, each retained field is at most
`K₁ e^{-A/16} Σ_l e^{-|x - X_l|/16}` with `A = (u e^{c/γ})^θ` (`field_decay_as`, from `(retainF)`,
the clearance and the depths), so `Z ≤ (2 D_f)^{1/γ}` is super-exponentially small in sup and in
`L¹`.
-/

open MeasureTheory Filter Topology Metric

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j}

private theorem kSq_one_ne_top_as (n : ℕ) : kSq (T.V n) 1 ≠ ⊤ := by
  intro h
  have := T.normalized n
  simp [OptSeq.V] at h
  simp [momentum, h] at this

private theorem k_anti_as (n : ℕ) {i i' : ℕ} (hi : 1 ≤ i) (hii' : i ≤ i') :
    T.k n i' ≤ T.k n i := by
  have h1 := kSq_one_ne_top_as (T := T) n
  have hi_top : kSq (T.V n) i ≠ ⊤ := ne_top_of_le_ne_top h1 (kSq_antitone _ hi)
  exact Real.sqrt_le_sqrt (ENNReal.toReal_mono hi_top (kSq_antitone _ hii'))

private theorem k_top_pos_as (n : ℕ) (hj : 1 ≤ j) : 0 < T.k n j := by
  have hfin : kSq (T.V n) j ≠ ⊤ := ne_top_of_le_ne_top (kSq_one_ne_top_as n) (kSq_antitone _ hj)
  exact Real.sqrt_pos.2 (ENNReal.toReal_pos (T.opt n).top_pos.ne' hfin)

private theorem eventually_gamma_le_as (T : OptSeq j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ ε :=
  T.γ_lim (Iic_mem_nhds hε)

namespace FinalStage

variable (F : FinalStage T)

private theorem one_le_j_as (F : FinalStage T) : 1 ≤ j := by
  have := F.m_add_q; have := F.one_le_q; omega

variable (F : FinalStage T)

private theorem unit_pos_as (n : ℕ) : 0 < T.k n (F.m + 1) :=
  (k_top_pos_as n F.one_le_j_as).trans_le
    (k_anti_as n (by omega) (by have := F.m_add_q; have := F.one_le_q; omega))

private theorem h_pos_as (n : ℕ) : 0 < F.h n :=
  div_pos (k_top_pos_as n F.one_le_j_as) (F.unit_pos_as n)

private theorem gamma_log_inv_h_as : IsO1 fun n => T.γ n * Real.log (1 / F.h n) := by
  have hlog : Tendsto (fun n => Real.log (F.h n ^ Exps.r (T.γ n))) (𝔘 : Filter ℕ) (𝓝 0) := by
    have := ((Real.continuousAt_log one_ne_zero).tendsto).comp F.shallow_flat
    simpa [Function.comp_def, h] using this
  have e : ∀ n, T.γ n * Real.log (1 / F.h n) =
      -(1 / 2) * Real.log (F.h n ^ Exps.r (T.γ n)) := fun n => by
    rw [Real.log_rpow (F.h_pos_as n), one_div, Real.log_inv, Exps.r]; ring
  unfold IsO1
  simp_rw [e]
  have := hlog.const_mul (-(1 / 2 : ℝ))
  rwa [mul_zero] at this

private theorem exp_neg_le_of_gamma_as {b γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (h : γ ≤ ε * b) : Real.exp (-(b / γ)) ≤ ε := by
  have h1 : b / γ < Real.exp (b / γ) := by linarith [Real.add_one_le_exp (b / γ)]
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hε]
  refine le_trans ?_ h1.le
  rw [le_div_iff₀ hγ, inv_mul_eq_div, div_le_iff₀ hε]; linarith

/-- `e^{-b/γ} / u² → 0` uniformly on the window. -/

private theorem eventually_exp_div_sq_le_as {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n),
      Real.exp (-(b / T.γ n)) / u ^ 2 ≤ ε := by
  have hlog := (isO1_iff.1 F.gamma_log_inv_h_as) (b / 16) (by positivity)
  filter_upwards [hlog, eventually_gamma_le_as T (show 0 < (b / 8) ^ 2 by positivity),
    eventually_gamma_le_as T (show 0 < ε / 4 * (b / 2) by positivity)] with n hl hg1 hg2 u hu
  set γ := T.γ n
  have hγ : 0 < γ := T.γ_pos n
  set h := F.h n
  have hh : 0 < h := F.h_pos_as n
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
  have hfin := exp_neg_le_of_gamma_as (b := b / 2) hγ (by positivity : 0 < ε / 4) hg2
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

private theorem window_pos_as {γ h u : ℝ} (hh : 0 < h) (hu : u ∈ shallowWindow γ h) : 0 < u :=
  lt_of_lt_of_le (by positivity) hu.1

end FinalStage

/-! ### Smallness of the absorbed part `Z` -/

private theorem le_eight_mul_exp_as {y : ℝ} : y ≤ 8 * Real.exp (y / 8) := by
  have := Real.add_one_le_exp (y / 8); linarith

/-- The decay of one retained field on the exterior, from `(retainF)` and the clearance:
`C κ^γ Σ_{l ∈ S} e^{-κ d_l / 4} ≤ K₁ e^{-A/16} Σ_l e^{-e_l/16}` for any `e_l ≤ s_l d_l`. -/
private theorem field_decay_as {npole : ℕ} {C κ γ θ A : ℝ} {s d e : Fin npole → ℝ}
    (S : Finset (Fin npole)) (_hγ : 0 < γ) (hγθ : γ ≤ θ)
    (hS : ∀ l ∈ S, s l ≤ κ ∧ κ ^ (2 * γ) ≤ C * s l ^ (2 * γ)) (hs1 : ∀ l, 1 ≤ s l)
    (hA : ∀ l, A ≤ s l ^ θ) (hd : ∀ l, s l ^ θ ≤ s l * d l) (hd0 : ∀ l, 0 ≤ d l)
    (he : ∀ l, e l ≤ s l * d l) :
    C * κ ^ γ * ∑ l ∈ S, Real.exp (-κ * d l / 4) ≤
      8 * max C 0 * Real.sqrt (max C 0) * Real.exp (-(A / 16)) *
        ∑ l, Real.exp (-(e l / 16)) := by
  have hRHS : 0 ≤ 8 * max C 0 * Real.sqrt (max C 0) * Real.exp (-(A / 16)) *
      ∑ l, Real.exp (-(e l / 16)) := by positivity
  rcases S.eq_empty_or_nonempty with hSe | ⟨l₀, hl₀⟩
  · simp [hSe, hRHS]
  have hκ1 : 1 ≤ κ := (hs1 l₀).trans (hS l₀ hl₀).1
  have hκ0 : 0 < κ := by linarith
  have hC0 : 0 ≤ C := by
    have h1 := (hS l₀ hl₀).2
    have h2 : 0 < s l₀ ^ (2 * γ) := Real.rpow_pos_of_pos (by linarith [hs1 l₀]) _
    have h3 : 0 ≤ κ ^ (2 * γ) := Real.rpow_nonneg hκ0.le _
    by_contra h
    push Not at h
    nlinarith
  rw [max_eq_left hC0, Finset.mul_sum]
  calc ∑ l ∈ S, C * κ ^ γ * Real.exp (-κ * d l / 4)
      ≤ ∑ l ∈ S, 8 * C * Real.sqrt C * Real.exp (-(A / 16)) * Real.exp (-(e l / 16)) := by
        refine Finset.sum_le_sum fun l hl => ?_
        obtain ⟨hsκ, hpow⟩ := hS l hl
        have hs0 : 0 < s l := by linarith [hs1 l]
        -- `κ^γ ≤ √C s^γ`
        have hκγ : κ ^ γ ≤ Real.sqrt C * s l ^ γ := by
          have e1 : κ ^ (2 * γ) = (κ ^ γ) ^ 2 := by
            rw [mul_comm, Real.rpow_mul hκ0.le]; norm_num
          have e2 : s l ^ (2 * γ) = (s l ^ γ) ^ 2 := by
            rw [mul_comm, Real.rpow_mul hs0.le]; norm_num
          rw [e1, e2] at hpow
          have := Real.sqrt_le_sqrt hpow
          rwa [Real.sqrt_sq (Real.rpow_nonneg hκ0.le _), Real.sqrt_mul hC0,
            Real.sqrt_sq (Real.rpow_nonneg hs0.le _)] at this
        have hsγ : s l ^ γ ≤ 8 * Real.exp (s l ^ θ / 8) :=
          (Real.rpow_le_rpow_of_exponent_le (hs1 l) hγθ).trans le_eight_mul_exp_as
        have hκd : s l ^ θ ≤ κ * d l := (hd l).trans (mul_le_mul_of_nonneg_right hsκ (hd0 l))
        have hκd' : e l ≤ κ * d l := (he l).trans (mul_le_mul_of_nonneg_right hsκ (hd0 l))
        have hexp : Real.exp (-κ * d l / 4) ≤ Real.exp (-(s l ^ θ / 8)) *
            (Real.exp (-(A / 16)) * Real.exp (-(e l / 16))) := by
          rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          linarith [hA l]
        calc C * κ ^ γ * Real.exp (-κ * d l / 4)
            ≤ C * (Real.sqrt C * (8 * Real.exp (s l ^ θ / 8))) *
                (Real.exp (-(s l ^ θ / 8)) * (Real.exp (-(A / 16)) * Real.exp (-(e l / 16)))) := by
              gcongr
              exact hκγ.trans (mul_le_mul_of_nonneg_left hsγ (Real.sqrt_nonneg _))
          _ = 8 * C * Real.sqrt C * Real.exp (-(A / 16)) * Real.exp (-(e l / 16)) *
                (Real.exp (s l ^ θ / 8) * Real.exp (-(s l ^ θ / 8))) := by ring
          _ = 8 * C * Real.sqrt C * Real.exp (-(A / 16)) * Real.exp (-(e l / 16)) := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ ∑ l, 8 * C * Real.sqrt C * Real.exp (-(A / 16)) * Real.exp (-(e l / 16)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun l _ _ => by positivity)
    _ = 8 * C * Real.sqrt C * Real.exp (-(A / 16)) * ∑ l, Real.exp (-(e l / 16)) := by
        rw [Finset.mul_sum]

private theorem integrable_exp_neg_norm_as {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : Plane => Real.exp (-(c * ‖x‖))) volume := by
  have := (integrable_fun_norm_addHaar (volume : Measure Plane)
    (f := fun y : ℝ => Real.exp (-(c * y)))).2
  apply this
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := c) (by norm_num)
    one_pos hc
  refine h.congr_fun (fun y hy => ?_) measurableSet_Ioi
  simp [Real.rpow_one, smul_eq_mul, neg_mul]

private theorem card_filter_lt_le_as (N m : ℕ) :
    ((Finset.univ : Finset (Fin N)).filter fun i : Fin N => (i : ℕ) < m).card ≤ m := by
  calc ((Finset.univ : Finset (Fin N)).filter fun i : Fin N => (i : ℕ) < m).card
      ≤ (Finset.range m).card := by
        refine Finset.card_le_card_of_injOn (fun i => (i : ℕ)) (fun i hi => ?_)
          (fun i _ k _ h => Fin.ext h)
        simpa using hi
    _ = m := Finset.card_range m

set_option maxHeartbeats 2000000 in
/-- **Smallness of `Z`**: `‖Z‖₁ + u^{-2} ‖Z‖_∞ ≤ e^{-e^{c/γ}}` uniformly on the window. -/
theorem absorbed_Z_small (F : FinalStage T) :
    ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n),
      ∃ M : ℝ, (∀ᵐ x ∂volume, F.Z n x ≤ M) ∧
        (∫⁻ x, ENNReal.ofReal (F.Z n x)) + ENNReal.ofReal ((u ^ 2)⁻¹ * M) ≤
          ENNReal.ofReal (Real.exp (-Real.exp (c / T.γ n))) := by
  obtain ⟨Cr, hCr⟩ := F.retainF
  obtain ⟨θ, hθ, hcl⟩ := F.clearance
  obtain ⟨cd, hcd, hdeep⟩ := F.deep
  set N := F.npole
  set K₁ := 8 * max Cr 0 * Real.sqrt (max Cr 0) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set L : ℝ := 2 * F.m * K₁ ^ 2 + N + 1 with hL
  have hL1 : 1 ≤ L := by
    rw [hL]; have : (0 : ℝ) ≤ 2 * F.m * K₁ ^ 2 := by positivity
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  set J := ∫⁻ x : Plane, ENNReal.ofReal (Real.exp (-((1 / 16) * ‖x‖))) with hJ
  have hJfin : J ≠ ⊤ := by
    have h := (integrable_exp_neg_norm_as (by norm_num : (0 : ℝ) < 1 / 16)).2
    refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) h)
    exact lintegral_congr fun x => (Real.eNorm_eq_ofReal (Real.exp_pos _).le).symm
  set I := J.toReal with hI
  have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
  set K' := Real.log (I + 1) + 4 * Real.log L + 1 with hK'
  have hK'0 : 0 ≤ K' := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ I + 1)
    rw [hK']; nlinarith
  set c := θ * cd / 4 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c, hc0, ?_⟩
  filter_upwards [hCr, hcl, hdeep, eventually_gamma_le_as T (lt_min hθ one_pos),
    F.eventually_exp_div_sq_le_as hcd one_pos, F.eventually_exp_div_sq_le_as one_pos one_pos,
    eventually_gamma_le_as T (show 0 < c / (8 * (K' + 1)) by positivity)]
    with n hr hcln hdn hγθ h5 h6 h7 u hu
  have hγ : 0 < T.γ n := T.γ_pos n
  set γ := T.γ n with hγdef
  have hγ1 : γ ≤ 1 := hγθ.trans (min_le_right _ _)
  have hγθ' : γ ≤ θ := hγθ.trans (min_le_left _ _)
  have hu0 : 0 < u := FinalStage.window_pos_as (F.h_pos_as n) hu
  -- `u ≥ e^{-cd/(2γ)}` and `u^{-2} ≤ e^{1/γ}`
  have hu2 : Real.exp (-(cd / γ)) ≤ u ^ 2 := by
    have := h5 u hu; rwa [div_le_one (by positivity)] at this
  have hui : (u ^ 2)⁻¹ ≤ Real.exp (1 / γ) := by
    have h := h6 u hu
    rw [div_le_one (by positivity)] at h
    calc (u ^ 2)⁻¹ ≤ (Real.exp (-(1 / γ)))⁻¹ := inv_anti₀ (Real.exp_pos _) h
      _ = Real.exp (1 / γ) := by rw [← Real.exp_neg, neg_neg]
  have hu' : Real.exp (-(cd / (2 * γ))) ≤ u := by
    have h1 : Real.exp (-(cd / (2 * γ))) ^ 2 = Real.exp (-(cd / γ)) := by
      rw [← Real.exp_nat_mul]; congr 1; field_simp; ring
    exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le hu0.le two_ne_zero).1 (h1 ▸ hu2)
  set A := (u * Real.exp (cd / γ)) ^ θ with hA
  have hbase : Real.exp (cd / (2 * γ)) ≤ u * Real.exp (cd / γ) := by
    have : Real.exp (cd / γ) = Real.exp (cd / (2 * γ)) * Real.exp (cd / (2 * γ)) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    rw [this, ← mul_assoc]
    have h1 : 1 ≤ u * Real.exp (cd / (2 * γ)) := by
      have := mul_le_mul_of_nonneg_right hu' (Real.exp_pos (cd / (2 * γ))).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    nlinarith [Real.exp_pos (cd / (2 * γ))]
  have hbase1 : 1 ≤ u * Real.exp (cd / γ) :=
    (Real.one_le_exp (by positivity)).trans hbase
  set X := Real.exp (c / γ) with hX
  have hAX : X ^ 2 ≤ A := by
    have : X ^ 2 = Real.exp (cd / (2 * γ)) ^ θ := by
      rw [hX, ← Real.exp_nat_mul, ← Real.exp_mul]; congr 1; rw [hc]; field_simp; ring
    rw [this]
    exact Real.rpow_le_rpow (Real.exp_pos _).le hbase hθ.le
  have hX8 : 8 * (K' + 1) ≤ X := by
    have h1 : c / γ ≤ X := by linarith [Real.add_one_le_exp (c / γ)]
    have h2 : 8 * (K' + 1) ≤ c / γ := by
      rw [le_div_iff₀ hγ]
      have := h7
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    linarith
  -- poles: `s_l ≥ u e^{cd/γ} ≥ 1`
  have hs : ∀ l, u * Real.exp (cd / γ) ≤ F.s n l := fun l => by
    have h := hdn l u hu
    have h' := Real.exp_le_exp.2 h
    rw [Real.exp_log (div_pos (F.s_pos n l) hu0)] at h'
    rw [le_div_iff₀ hu0] at h'
    linarith
  have hs1 : ∀ l, 1 ≤ F.s n l := fun l => hbase1.trans (hs l)
  have hsA : ∀ l, A ≤ F.s n l ^ θ := fun l =>
    Real.rpow_le_rpow (by positivity) (hs l) hθ.le
  -- the pointwise bound
  set E := Real.exp (-(A / (8 * γ))) with hE
  set P := (2 * F.m * K₁ ^ 2) ^ (1 / γ) * (N : ℝ) ^ (2 / γ - 1) with hP
  have hP0 : 0 ≤ P := by positivity
  set b : Fin N → Plane → ℝ := fun l x => Real.exp (-(‖x - F.X n l‖ / 16)) with hb
  have hb0 : ∀ l x, 0 ≤ b l x := fun l x => (Real.exp_pos _).le
  have hb1 : ∀ l x, b l x ≤ 1 := fun l x => Real.exp_le_one_iff.2 (by
    have := norm_nonneg (x - F.X n l); linarith)
  have hq1 : 1 ≤ 2 / γ := by rw [le_div_iff₀ hγ]; linarith
  have hpt : ∀ᵐ x ∂volume, F.Z n x ≤ P * E * ∑ l, b l x := by
    have hr' : ∀ i : Fin (T.el n).M, ∀ᵐ x ∂volume, (i : ℕ) < F.m → x ∈ F.Ω n →
        |F.field n i x| ≤ Cr * ((T.el n).κ i / T.k n (F.m + 1)) ^ γ *
          ∑ l ∈ Finset.univ.filter (fun l => F.s n l ≤ (T.el n).κ i / T.k n (F.m + 1) ∧
              ((T.el n).κ i / T.k n (F.m + 1)) ^ Exps.r γ ≤ Cr * F.s n l ^ Exps.r γ),
            Real.exp (-((T.el n).κ i / T.k n (F.m + 1)) * ‖x - F.X n l‖ / 4) := fun i => by
      by_cases hi : (i : ℕ) < F.m
      · filter_upwards [hr i hi] with x hx _ using hx
      · exact ae_of_all _ fun x h => absurd h hi
    have hall := ae_all_iff.2 hr'
    filter_upwards [hall] with x hx
    have hRHS : 0 ≤ P * E * ∑ l, b l x :=
      mul_nonneg (mul_nonneg hP0 (Real.exp_pos _).le) (Finset.sum_nonneg fun l _ => hb0 l x)
    by_cases hxΩ : x ∈ F.Ω n
    swap
    · simp only [FinalStage.Z, Set.indicator_of_notMem hxΩ]; exact hRHS
    -- each retained field
    have hfield : ∀ i : Fin (T.el n).M, (i : ℕ) < F.m →
        |F.field n i x| ≤ K₁ * Real.exp (-(A / 16)) * ∑ l, b l x := by
      intro i hi
      refine (hx i hi hxΩ).trans ?_
      exact field_decay_as _ hγ hγθ' (fun l hl => by
          have := (Finset.mem_filter.1 hl).2; simpa [Exps.r] using this) hs1 hsA
        (fun l => by
          have := hcln l x hxΩ
          rwa [Real.rpow_def_of_pos (F.s_pos n l), mul_comm]) (fun l => norm_nonneg _)
        (fun l => le_mul_of_one_le_left (norm_nonneg _) (hs1 l))
    set Bx := K₁ * Real.exp (-(A / 16)) * ∑ l, b l x with hBx
    have hBx0 : 0 ≤ Bx := by positivity
    have hDf0 : 0 ≤ F.Df n x := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
    have hDf : F.Df n x ≤ F.m * Bx ^ 2 := by
      calc F.Df n x ≤ ∑ i : Fin (T.el n).M, if (i : ℕ) < F.m then Bx ^ 2 else 0 := by
            refine Finset.sum_le_sum fun i _ => ?_
            split_ifs with hi
            · have := hfield i hi
              calc F.field n i x ^ 2 = |F.field n i x| ^ 2 := (sq_abs _).symm
                _ ≤ Bx ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
            · exact le_rfl
        _ = ((Finset.univ : Finset (Fin (T.el n).M)).filter
              fun i : Fin (T.el n).M => (i : ℕ) < F.m).card *
              Bx ^ 2 := by rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
                Finset.sum_const, nsmul_eq_mul]
        _ ≤ F.m * Bx ^ 2 := by
            gcongr; exact_mod_cast card_filter_lt_le_as _ _
    have hZx : F.Z n x ≤ (2 * F.Df n x) ^ (1 / γ) := by
      simp only [FinalStage.Z, Set.indicator_of_mem hxΩ]; exact min_le_right _ _
    refine hZx.trans ?_
    have hsumb : (∑ l, b l x) ^ (2 / γ) ≤ (N : ℝ) ^ (2 / γ - 1) * ∑ l, b l x := by
      have h := Real.rpow_sum_le_const_mul_sum_rpow (s := Finset.univ) (f := fun l => b l x) hq1
      simp only [abs_of_nonneg (hb0 _ x), Finset.card_univ, Fintype.card_fin] at h
      refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_)
        (by positivity))
      calc b l x ^ (2 / γ) ≤ b l x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (Real.exp_pos _) (hb1 l x) hq1
        _ = b l x := Real.rpow_one _
    calc (2 * F.Df n x) ^ (1 / γ)
        ≤ (2 * F.m * K₁ ^ 2 * Real.exp (-(A / 8)) * (∑ l, b l x) ^ 2) ^ (1 / γ) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
          have : 2 * (F.m * Bx ^ 2) = 2 * F.m * K₁ ^ 2 * Real.exp (-(A / 8)) *
              (∑ l, b l x) ^ 2 := by
            rw [hBx, mul_pow, mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
          linarith
      _ = (2 * F.m * K₁ ^ 2) ^ (1 / γ) * E * (∑ l, b l x) ^ (2 / γ) := by
          have hpow : ((∑ l, b l x) ^ 2) ^ (1 / γ) = (∑ l, b l x) ^ (2 / γ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun l _ => hb0 l x)]
            congr 1; push_cast; ring
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul, hpow, hE]
          congr 3; field_simp
      _ ≤ (2 * F.m * K₁ ^ 2) ^ (1 / γ) * E * ((N : ℝ) ^ (2 / γ - 1) * ∑ l, b l x) := by
          gcongr
      _ = P * E * ∑ l, b l x := by rw [hP]; ring
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  refine ⟨P * E * N, ?_, ?_⟩
  · filter_upwards [hpt] with x hx
    refine hx.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc ∑ l, b l x ≤ ∑ _l : Fin N, (1 : ℝ) := Finset.sum_le_sum fun l _ => hb1 l x
      _ = N := by simp
  -- the integral
  have hbm : ∀ l, Measurable fun x => ENNReal.ofReal (b l x) := fun l =>
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp
      (((continuous_id.sub continuous_const).norm).div_const _).neg).measurable
  have hbJ : ∀ l, ∫⁻ x, ENNReal.ofReal (b l x) = J := fun l => by
    have h := lintegral_sub_right_eq_self (μ := (volume : Measure Plane))
      (fun x : Plane => ENNReal.ofReal (Real.exp (-((1 / 16) * ‖x‖)))) (F.X n l)
    rw [hJ, ← h]
    refine lintegral_congr fun x => ?_
    simp only [hb]; congr 2; ring
  have hint : ∫⁻ x, ENNReal.ofReal (F.Z n x) ≤ ENNReal.ofReal (P * E * (N * I)) := by
    calc ∫⁻ x, ENNReal.ofReal (F.Z n x) ≤ ∫⁻ x, ENNReal.ofReal (P * E * ∑ l, b l x) :=
          lintegral_mono_ae (hpt.mono fun x hx => ENNReal.ofReal_le_ofReal hx)
      _ = ∫⁻ x, ENNReal.ofReal (P * E) * ∑ l, ENNReal.ofReal (b l x) :=
          lintegral_congr fun x => by
            rw [ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_sum_of_nonneg (fun l _ => hb0 l x)]
      _ = ENNReal.ofReal (P * E) * ∑ l, ∫⁻ x, ENNReal.ofReal (b l x) := by
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun l _ => hbm l),
            lintegral_finsetSum _ fun l _ => hbm l]
      _ = ENNReal.ofReal (P * E) * (ENNReal.ofReal N * ENNReal.ofReal I) := by
          simp only [hbJ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [ENNReal.ofReal_natCast, hI, ENNReal.ofReal_toReal hJfin]
      _ = ENNReal.ofReal (P * E * (N * I)) := by
          rw [← ENNReal.ofReal_mul hN0, ← ENNReal.ofReal_mul (by positivity)]
  -- the final real inequality
  have hlogI : 0 ≤ Real.log (I + 1) := Real.log_nonneg (by linarith)
  have hL0 : 0 < L := by linarith
  have hγinv : 1 ≤ 1 / γ := by rw [le_div_iff₀ hγ]; linarith
  have hPN : P * N * (I + Real.exp (1 / γ)) ≤ Real.exp (K' / γ) := by
    have h1 : (2 * F.m * K₁ ^ 2) ^ (1 / γ) ≤ Real.exp (Real.log L / γ) := by
      rw [show Real.log L / γ = Real.log L * (1 / γ) by ring, ← Real.rpow_def_of_pos hL0]
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      rw [hL]; linarith [hN0]
    have h2 : (N : ℝ) ^ (2 / γ - 1) ≤ Real.exp (2 * Real.log L / γ) := by
      have hq : 0 ≤ 2 / γ - 1 := by linarith
      calc (N : ℝ) ^ (2 / γ - 1) ≤ L ^ (2 / γ - 1) :=
            Real.rpow_le_rpow hN0 (by rw [hL]; nlinarith [sq_nonneg K₁]) hq
        _ = Real.exp (Real.log L * (2 / γ - 1)) := Real.rpow_def_of_pos hL0 _
        _ ≤ Real.exp (2 * Real.log L / γ) := by
            rw [Real.exp_le_exp, mul_sub, mul_one]
            have : Real.log L * (2 / γ) = 2 * Real.log L / γ := by ring
            linarith
    have h3 : (N : ℝ) ≤ Real.exp (Real.log L / γ) := by
      calc (N : ℝ) ≤ L := by rw [hL]; nlinarith [sq_nonneg K₁]
        _ = Real.exp (Real.log L) := (Real.exp_log hL0).symm
        _ ≤ Real.exp (Real.log L / γ) := by
            rw [Real.exp_le_exp, le_div_iff₀ hγ]; nlinarith
    have h4 : I + Real.exp (1 / γ) ≤ Real.exp ((Real.log (I + 1) + 1) / γ) := by
      have : I + Real.exp (1 / γ) ≤ Real.exp (Real.log (I + 1)) * Real.exp (1 / γ) := by
        rw [Real.exp_log (by linarith)]
        nlinarith [Real.one_le_exp (show 0 ≤ 1 / γ by positivity)]
      refine this.trans ?_
      rw [← Real.exp_add, Real.exp_le_exp, add_div]
      have : Real.log (I + 1) ≤ Real.log (I + 1) / γ := by
        rw [le_div_iff₀ hγ]; nlinarith
      linarith
    calc P * N * (I + Real.exp (1 / γ))
        ≤ (Real.exp (Real.log L / γ) * Real.exp (2 * Real.log L / γ)) *
            Real.exp (Real.log L / γ) * Real.exp ((Real.log (I + 1) + 1) / γ) := by
          rw [hP]; gcongr
      _ = Real.exp (K' / γ) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hK']; congr 1; field_simp; ring
  have hfin : P * E * N * (I + Real.exp (1 / γ)) ≤ Real.exp (-X) := by
    have hexp : K' / γ - A / (8 * γ) ≤ -X := by
      have hX1 : 1 ≤ X := by linarith
      have key : K' + γ * X ≤ A / 8 := by
        have : X * (K' + 1) ≤ X ^ 2 / 8 := by nlinarith
        nlinarith
      rw [div_sub_div _ _ hγ.ne' (by positivity), div_le_iff₀ (by positivity)]
      nlinarith
    calc P * E * N * (I + Real.exp (1 / γ)) = (P * N * (I + Real.exp (1 / γ))) * E := by ring
      _ ≤ Real.exp (K' / γ) * E := mul_le_mul_of_nonneg_right hPN hE0
      _ = Real.exp (K' / γ - A / (8 * γ)) := by
          rw [hE, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-X) := Real.exp_le_exp.2 hexp
  calc (∫⁻ x, ENNReal.ofReal (F.Z n x)) + ENNReal.ofReal ((u ^ 2)⁻¹ * (P * E * N))
      ≤ ENNReal.ofReal (P * E * (N * I)) + ENNReal.ofReal (Real.exp (1 / γ) * (P * E * N)) :=
        add_le_add hint (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hui (by positivity)))
    _ = ENNReal.ofReal (P * E * N * (I + Real.exp (1 / γ))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    _ ≤ ENNReal.ofReal (Real.exp (-Real.exp (c / γ))) := ENNReal.ofReal_le_ofReal hfin


namespace FinalStage

variable (F : FinalStage T)

private theorem V_measurable_as (n : ℕ) : Measurable (F.V' n) := by
  have hV := (T.opt n).admissible.1
  rw [F.V'_eq n]
  unfold rescale
  exact measurable_const.mul (hV.comp (measurable_const_add 0 |>.comp (measurable_const_smul _)))

private theorem V_nonneg_as (n : ℕ) (x : Plane) : 0 ≤ F.V' n x := by
  rw [F.V'_eq n]
  exact mul_nonneg (sq_nonneg _) ((T.opt n).admissible.2.1 _)

private theorem V_memLp_as (n : ℕ) : MemLp (F.V' n) (ENNReal.ofReal (1 + T.γ n)) := by
  have hV := (T.opt n).admissible
  have hs : 0 ≤ T.k n (F.m + 1) := Real.sqrt_nonneg _
  rcases hs.lt_or_eq with hs | hs
  · have e : F.V' n = dilate (T.k n (F.m + 1))⁻¹ (T.V n) := by
      rw [F.V'_eq n]; funext x; simp [rescale, dilate]
    rw [e]
    exact (admissible_dilate (inv_pos.2 hs) (T.γ_pos n) hV).2.2.1
  · have e : F.V' n = 0 := by
      rw [F.V'_eq n]; funext x; simp [rescale, ← hs]
    rw [e]; exact MemLp.zero

private theorem field_measurable_as (n : ℕ) (i : Fin (T.el n).M) : Measurable (F.field n i) := by
  unfold field elField
  have h := (Lp.stronglyMeasurable (toL2 ((T.el n).e i))).measurable
  exact measurable_const.mul (measurable_const.mul (h.comp (measurable_const_smul _)))

private theorem Df_measurable_as (n : ℕ) : Measurable (F.Df n) := by
  unfold Df
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs
  · exact (F.field_measurable_as n i).pow_const 2
  · exact measurable_const

private theorem Df_nonneg_as (n : ℕ) (x : Plane) : 0 ≤ F.Df n x :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> positivity

private theorem Z_measurable_as (n : ℕ) : Measurable (F.Z n) := by
  unfold Z
  refine Measurable.indicator ?_ (F.Ω_meas n)
  exact (F.V_measurable_as n).min ((measurable_const.mul (F.Df_measurable_as n)).pow_const _)

private theorem Z_nonneg_as (n : ℕ) (x : Plane) : 0 ≤ F.Z n x := by
  unfold Z
  refine Set.indicator_nonneg (fun y _ => le_min (F.V_nonneg_as n y) ?_) x
  exact Real.rpow_nonneg (mul_nonneg zero_le_two (F.Df_nonneg_as n y)) _

private theorem Z_le_V_as (n : ℕ) (x : Plane) : F.Z n x ≤ F.V' n x := by
  unfold Z
  by_cases hx : x ∈ F.Ω n
  · simp only [Set.indicator_of_mem hx]; exact min_le_left _ _
  · simp only [Set.indicator_of_notMem hx]; exact F.V_nonneg_as n x

private theorem W₀_measurable_as (n : ℕ) : Measurable (F.W₀ n) :=
  (F.V_measurable_as n).indicator (F.Ω_meas n).compl

private theorem W₀_nonneg_as (n : ℕ) (x : Plane) : 0 ≤ F.W₀ n x :=
  Set.indicator_nonneg (fun y _ => F.V_nonneg_as n y) x

private theorem ae_comp_smul_as {c : ℝ} (hc : c ≠ 0) {P : Plane → Prop}
    (h : ∀ᵐ x ∂volume, P x) : ∀ᵐ x ∂volume, P (c • x) :=
  QuasiMeasurePreserving.ae ⟨(measurable_const_smul c).aemeasurable, by
    rw [Measure.map_addHaar_smul volume hc]; exact Measure.smul_absolutelyContinuous⟩ h

private theorem V'_integrable_bdd_as (n : ℕ) :
    Integrable (F.V' n) ∧ ∃ M : ℝ, ∀ᵐ x ∂volume, F.V' n x ≤ M := by
  obtain ⟨c, K, hc, hdec⟩ := optimizer_bounded_decay (T.γ_pos n) F.one_le_j_as (T.opt n)
  have hs := inv_ne_zero (F.unit_pos_as n).ne'
  have hint : Integrable (T.V n) := by
    refine Integrable.mono' ((integrable_exp_neg_norm_as hc).const_mul K)
      (T.opt n).admissible.1.aestronglyMeasurable ?_
    filter_upwards [hdec] with x hx
    show ‖(T.opt n).V x‖ ≤ _
    rw [Real.norm_of_nonneg ((T.opt n).admissible.2.1 x)]
    exact hx
  have : F.V' n = fun x => (T.k n (F.m + 1))⁻¹ ^ 2 * T.V n ((T.k n (F.m + 1))⁻¹ • x) := by
    funext x; rw [F.V'_eq n, rescale, zero_add]
  refine ⟨?_, (T.k n (F.m + 1))⁻¹ ^ 2 * max K 0, ?_⟩
  · rw [this]; exact (hint.comp_smul hs).const_mul _
  · filter_upwards [ae_comp_smul_as hs hdec] with x hx
    rw [this]
    refine mul_le_mul_of_nonneg_left (hx.trans ?_) (by positivity)
    calc K * Real.exp (-(c * ‖_‖)) ≤ max K 0 * Real.exp (-(c * ‖((T.k n (F.m + 1))⁻¹ • x)‖)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ max K 0 * 1 := mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.2 (by have := norm_nonneg ((T.k n (F.m + 1))⁻¹ • x); nlinarith))
          (le_max_right _ _)
      _ = max K 0 := mul_one _

/-- Measurable functions between `0` and `V'` are integrable and in `L²`. -/
private theorem dominated_as {f : Plane → ℝ} (n : ℕ) (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (hle : ∀ x, f x ≤ F.V' n x) : Integrable f ∧ MemLp f 2 := by
  obtain ⟨hVi, M, hM⟩ := F.V'_integrable_bdd_as n
  have hfi : Integrable f := hVi.mono' hf.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (h0 x)]; exact hle x)
  have hbd : ∀ᵐ x ∂volume, f x ≤ max M 0 := by
    filter_upwards [hM] with x hx using (hle x).trans (hx.trans (le_max_left _ _))
  refine ⟨hfi, ?_⟩
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
  refine (hfi.const_mul (max M 0)).mono' (hf.norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hbd] with x hx
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (h0 x)]
  nlinarith [h0 x]

end FinalStage

private theorem noEigenAt_of_gap_as {W : Plane → ℝ} {u : ℝ} (hu : 0 < u)
    (h : ∀ i, 1 ≤ i → kSq W i = 0 ∨ ENNReal.ofReal (4 * u ^ 2) ≤ kSq W i) : NoEigenAt W u := by
  intro i hi heq
  rcases h i hi with h0 | h4
  · rw [h0] at heq
    have := (ENNReal.ofReal_eq_zero.1 heq.symm)
    nlinarith
  · rw [heq, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
    nlinarith

/-! ### `(screenout)` for `W` -/

private theorem poleSum_nonneg_as {m : ℕ} {u : ℝ} {x₀ : Fin m → Plane} {τ : Fin m → ℝ}
    (hτ : ∀ l, 0 ≤ τ l) (x y : Plane) : 0 ≤ poleSum u x₀ τ x y :=
  Finset.sum_nonneg fun l _ =>
    div_nonneg (mul_nonneg (besselK0_nonneg _) (besselK0_nonneg _)) (hτ l)

/-- `(screenout)` survives a nonnegative kernel increase below half the pole term. -/
private theorem screenOut_of_add_as {Γ₀ Γ : Plane → Plane → ℝ} {u c₀ C₀ : ℝ} {Ω : Set Plane}
    {m : ℕ} {x₀ : Fin m → Plane} {τ : Fin m → ℝ} (hτ : ∀ l, 0 ≤ τ l) (hc₀ : 0 < c₀)
    (h0 : ScreenOut Γ₀ u Ω x₀ τ c₀ C₀)
    (hmono : ∀ᵐ p ∂(volume.prod volume), p.1 ∈ Ω → p.2 ∈ Ω → Γ₀ p.1 p.2 ≤ Γ p.1 p.2)
    (hD : ∀ᵐ p ∂(volume.prod volume), p.1 ∈ Ω → p.2 ∈ Ω →
      2 * Real.pi * (Γ p.1 p.2 - Γ₀ p.1 p.2) ≤ c₀ / 2 * poleSum u x₀ τ p.1 p.2) :
    ScreenOut Γ u Ω x₀ τ (c₀ / 2) C₀ := by
  filter_upwards [h0, hmono, hD] with p h0 hm hd hx hy
  obtain ⟨a1, a2, a3, a4⟩ := h0 hx hy
  have hm := mul_le_mul_of_nonneg_left (hm hx hy) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  have hd := hd hx hy
  have hK := besselK0_nonneg (u * ‖p.1 - p.2‖)
  have hS : 0 ≤ poleSum u x₀ τ p.1 p.2 := poleSum_nonneg_as hτ p.1 p.2
  have e1 : 0 ≤ c₀ * besselK0 (u * ‖p.1 - p.2‖) := mul_nonneg hc₀.le hK
  have e2 : 0 ≤ c₀ * poleSum u x₀ τ p.1 p.2 := mul_nonneg hc₀.le hS
  have e3 : c₀ / 2 * besselK0 (u * ‖p.1 - p.2‖) = c₀ * besselK0 (u * ‖p.1 - p.2‖) / 2 := by ring
  have e4 : c₀ / 2 * poleSum u x₀ τ p.1 p.2 = c₀ * poleSum u x₀ τ p.1 p.2 / 2 := by ring
  have e5 : 2 * Real.pi * (Γ p.1 p.2 - Γ₀ p.1 p.2) =
    2 * Real.pi * Γ p.1 p.2 - 2 * Real.pi * Γ₀ p.1 p.2 := by ring
  rw [e3, e4]
  rw [e4, e5] at hd
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem measurable_freeKernel_left_as (u : ℝ) (x : Plane) :
    Measurable fun z : Plane => freeKernel u (x - z) :=
  measurable_const.mul (measurable_besselK0.comp
    (measurable_const.mul (measurable_const.sub measurable_id).norm))

private theorem measurable_freeKernel_right_as (u : ℝ) (y : Plane) :
    Measurable fun z : Plane => freeKernel u (z - y) :=
  measurable_const.mul (measurable_besselK0.comp
    (measurable_const.mul (measurable_id.sub measurable_const).norm))

/-- The second resolvent identity bounds the kernel increase by the free kernels around `Z`. -/
private theorem diff_le_lintegral_as {Γ₀ Γ : Plane → Plane → ℝ} {Zt g : Plane → ℝ}
    {Ω : Set Plane} {u : ℝ}
    (hZ0 : ∀ z, 0 ≤ Zt z) (hZΩ : ∀ z, z ∉ Ω → Zt z = 0) (hZg : ∀ᵐ z ∂volume, Zt z ≤ g z)
    (hadd : ∀ᵐ p : Plane × Plane ∂(volume.prod volume),
      Γ p.1 p.2 = Γ₀ p.1 p.2 + ∫ z, Γ₀ p.1 z * Zt z * Γ z p.2)
    (h₀ : ∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ∈ Ω → p.2 ∈ Ω →
      0 ≤ Γ₀ p.1 p.2 ∧ Γ₀ p.1 p.2 ≤ freeKernel u (p.1 - p.2))
    (h₁ : ∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ∈ Ω → p.2 ∈ Ω →
      |Γ p.1 p.2| ≤ 2 * freeKernel u (p.1 - p.2)) :
    ∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ∈ Ω → p.2 ∈ Ω →
      ENNReal.ofReal (Γ p.1 p.2 - Γ₀ p.1 p.2) ≤
        2 * ∫⁻ z, ENNReal.ofReal (freeKernel u (p.1 - z) * g z * freeKernel u (z - p.2)) := by
  have hA := Measure.ae_ae_of_ae_prod h₀
  have h₁s : ∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.2 ∈ Ω → p.1 ∈ Ω →
      |Γ p.2 p.1| ≤ 2 * freeKernel u (p.2 - p.1) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae h₁
  have hB := Measure.ae_ae_of_ae_prod h₁s
  have hA' := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Plane))
    (ν := (volume : Measure Plane))).ae hA
  have hB' := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Plane))
    (ν := (volume : Measure Plane))).ae hB
  filter_upwards [hadd, hA', hB'] with p hp ha hb hx hy
  rw [hp, add_sub_cancel_left]
  have hpt : ∀ᵐ z ∂volume, ‖Γ₀ p.1 z * Zt z * Γ z p.2‖ₑ ≤
      2 * ENNReal.ofReal (freeKernel u (p.1 - z) * g z * freeKernel u (z - p.2)) := by
    filter_upwards [ha, hb, hZg] with z hz1 hz2 hz3
    have hG1 := freeKernel_nonneg u (p.1 - z)
    have hG2 := freeKernel_nonneg u (z - p.2)
    suffices hreal : ‖Γ₀ p.1 z * Zt z * Γ z p.2‖ ≤
        2 * (freeKernel u (p.1 - z) * g z * freeKernel u (z - p.2)) by
      calc ‖Γ₀ p.1 z * Zt z * Γ z p.2‖ₑ = ENNReal.ofReal ‖Γ₀ p.1 z * Zt z * Γ z p.2‖ :=
            (ofReal_norm _).symm
        _ ≤ ENNReal.ofReal (2 * (freeKernel u (p.1 - z) * g z * freeKernel u (z - p.2))) :=
            ENNReal.ofReal_le_ofReal hreal
        _ = _ := by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hZ0 z)]
    by_cases hz : z ∈ Ω
    · obtain ⟨a0, a1⟩ := hz1 hx hz
      have b := hz2 hz hy
      rw [abs_of_nonneg a0]
      calc Γ₀ p.1 z * Zt z * |Γ z p.2| ≤ freeKernel u (p.1 - z) * Zt z * (2 * freeKernel u (z - p.2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right a1 (hZ0 z)) b (abs_nonneg _)
              (mul_nonneg hG1 (hZ0 z))
        _ ≤ freeKernel u (p.1 - z) * g z * (2 * freeKernel u (z - p.2)) := by
            gcongr
        _ = 2 * (freeKernel u (p.1 - z) * g z * freeKernel u (z - p.2)) := by ring
    · rw [hZΩ z hz, mul_zero, zero_mul]
      have : 0 ≤ g z := (hZ0 z).trans hz3
      positivity
  calc ENNReal.ofReal (∫ z, Γ₀ p.1 z * Zt z * Γ z p.2)
      ≤ ‖∫ z, Γ₀ p.1 z * Zt z * Γ z p.2‖ₑ := by
        rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ ∫⁻ z, ‖Γ₀ p.1 z * Zt z * Γ z p.2‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ z, 2 * ENNReal.ofReal (freeKernel u (p.1 - z) * g z * freeKernel u (z - p.2)) :=
        lintegral_mono_ae hpt
    _ = 2 * ∫⁻ z, ENNReal.ofReal (freeKernel u (p.1 - z) * g z * freeKernel u (z - p.2)) :=
        lintegral_const_mul' _ _ ENNReal.ofNat_ne_top

/-- Summing `(PB)` over the poles. -/
private theorem lintegral_poles_le_as {N : ℕ} {CP u κ : ℝ} {s : Fin N → ℝ} {X : Fin N → Plane}
    {x y : Plane} (hκ : 0 ≤ κ)
    (hPB : ∀ l, ∫⁻ z, ENNReal.ofReal (freeKernel u (x - z) * Real.exp (-(s l * ‖z - X l‖) / 4) *
        freeKernel u (z - y)) ≤
      ENNReal.ofReal (CP / s l ^ 2 * freeKernel u (x - X l) * freeKernel u (y - X l))) :
    ∫⁻ z, ENNReal.ofReal (freeKernel u (x - z) *
        (κ * ∑ l, Real.exp (-(s l * ‖z - X l‖) / 4)) * freeKernel u (z - y)) ≤
      ENNReal.ofReal κ * ∑ l, ENNReal.ofReal
        (CP / s l ^ 2 * freeKernel u (x - X l) * freeKernel u (y - X l)) := by
  have hm : ∀ l, Measurable fun z => ENNReal.ofReal (freeKernel u (x - z) *
      Real.exp (-(s l * ‖z - X l‖) / 4) * freeKernel u (z - y)) := fun l =>
    ENNReal.measurable_ofReal.comp (((measurable_freeKernel_left_as u x).mul
      (Real.measurable_exp.comp ((measurable_const.mul
        (measurable_id.sub measurable_const).norm).neg.div_const _))).mul
      (measurable_freeKernel_right_as u y))
  calc ∫⁻ z, ENNReal.ofReal (freeKernel u (x - z) *
        (κ * ∑ l, Real.exp (-(s l * ‖z - X l‖) / 4)) * freeKernel u (z - y))
      = ∫⁻ z, ENNReal.ofReal κ * ∑ l, ENNReal.ofReal (freeKernel u (x - z) *
          Real.exp (-(s l * ‖z - X l‖) / 4) * freeKernel u (z - y)) := by
        refine lintegral_congr fun z => ?_
        have hG1 := freeKernel_nonneg u (x - z)
        have hG2 := freeKernel_nonneg u (z - y)
        rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ => by positivity),
          ← ENNReal.ofReal_mul hκ]
        congr 1
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
    _ = ENNReal.ofReal κ * ∑ l, ∫⁻ z, ENNReal.ofReal (freeKernel u (x - z) *
          Real.exp (-(s l * ‖z - X l‖) / 4) * freeKernel u (z - y)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun l _ => hm l]
    _ ≤ _ := by gcongr with l; exact hPB l

/-- The summed `(PB)` bound is below half the pole term once the prefactor is `≤ c₀ π u² / (2 C)`. -/
private theorem two_pi_diff_le_as {N : ℕ} {CP u c₀ D : ℝ} {s : Fin N → ℝ} {X : Fin N → Plane}
    {x y : Plane} (hCP : 0 < CP) (hc₀ : 0 < c₀) (hu : 0 < u) (hs : ∀ l, 2 * u ≤ s l)
    (hD : ENNReal.ofReal D ≤ 2 * (ENNReal.ofReal (c₀ * Real.pi / (2 * CP) * u ^ 2) *
      ∑ l, ENNReal.ofReal (CP / s l ^ 2 * freeKernel u (x - X l) * freeKernel u (y - X l)))) :
    2 * Real.pi * D ≤ c₀ / 2 * poleSum u X (fun l => Real.log (s l / u)) x y := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = c₀ * Real.pi / (2 * CP) * u ^ 2 := ⟨_, rfl⟩
  rw [← hκ] at hD
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have ht : ∀ l, 0 ≤ CP / s l ^ 2 * freeKernel u (x - X l) * freeKernel u (y - X l) := fun l => by
    have := freeKernel_nonneg u (x - X l); have := freeKernel_nonneg u (y - X l); positivity
  obtain ⟨R, hR⟩ : ∃ R, R = 2 * (κ * ∑ l, CP / s l ^ 2 * freeKernel u (x - X l) *
      freeKernel u (y - X l)) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by
    have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => ht l; rw [hR]; positivity
  have hDR : D ≤ R := by
    rw [← ENNReal.ofReal_le_ofReal_iff hR0]
    refine hD.trans (le_of_eq ?_)
    rw [hR, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul hκ0,
      ENNReal.ofReal_sum_of_nonneg fun l _ => ht l]
    norm_num
  have hπ := Real.pi_pos
  calc 2 * Real.pi * D ≤ 2 * Real.pi * R := by gcongr
    _ = ∑ l, c₀ / 2 * (u ^ 2 / s l ^ 2) *
          (besselK0 (u * ‖x - X l‖) * besselK0 (u * ‖y - X l‖)) := by
        rw [hR, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hs0 : 0 < s l := by linarith [hs l]
        simp only [hκ, freeKernel]
        field_simp
    _ ≤ ∑ l, c₀ / 2 * (besselK0 (u * ‖x - X l‖) * besselK0 (u * ‖y - X l‖) /
          Real.log (s l / u)) := by
        refine Finset.sum_le_sum fun l _ => ?_
        have hs0 : 0 < s l := by linarith [hs l]
        have hsu : 1 < s l / u := by rw [one_lt_div hu]; linarith [hs l]
        have hτ : 0 < Real.log (s l / u) := Real.log_pos hsu
        have hτle : Real.log (s l / u) ≤ s l / u := by
          have := Real.log_le_sub_one_of_pos (by positivity : 0 < s l / u)
          linarith
        have hKK := mul_nonneg (besselK0_nonneg (u * ‖x - X l‖)) (besselK0_nonneg (u * ‖y - X l‖))
        have hq : u ^ 2 / s l ^ 2 ≤ 1 / Real.log (s l / u) := by
          rw [div_le_div_iff₀ (by positivity) hτ, one_mul]
          have h1 : u ^ 2 * Real.log (s l / u) ≤ u ^ 2 * (s l / u) :=
            mul_le_mul_of_nonneg_left hτle (by positivity)
          have h2 : u ^ 2 * (s l / u) = u * s l := by field_simp
          have h3 : u * s l ≤ s l ^ 2 := by nlinarith [hs l]
          linarith
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0:ℝ) ≤ c₀ / 2)
        calc u ^ 2 / s l ^ 2 * (besselK0 (u * ‖x - X l‖) * besselK0 (u * ‖y - X l‖))
            ≤ 1 / Real.log (s l / u) *
                (besselK0 (u * ‖x - X l‖) * besselK0 (u * ‖y - X l‖)) :=
              mul_le_mul_of_nonneg_right hq hKK
          _ = _ := by ring
    _ = c₀ / 2 * poleSum u X (fun l => Real.log (s l / u)) x y := by
        rw [poleSum, Finset.mul_sum]


/-- On the window the poles are far above `u` and `Ω` is far from each pole in units of `s_l`:
the side conditions of `lintegral_freeKernel_mul_expWeight_le`. -/
private theorem pole_geometry_as (F : FinalStage T) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ l,
      256 * u ≤ F.s n l ∧ ∀ x ∈ F.Ω n,
        256 * Real.log (F.s n l / u) + 1024 ≤ F.s n l * ‖x - F.X n l‖ := by
  obtain ⟨θ, hθ, hcl⟩ := F.clearance
  obtain ⟨cd, hcd, hdeep⟩ := F.deep
  set a₀ := 1024 / θ + 64 with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  filter_upwards [hcl, hdeep, F.eventually_exp_div_sq_le_as hcd one_pos,
    eventually_gamma_le_as T (show 0 < cd / 255 by positivity),
    eventually_gamma_le_as T (show 0 < θ * cd / (2 * a₀) by positivity)]
    with n hcln hdn h5 hg1 hg2 u hu l
  have hγ : 0 < T.γ n := T.γ_pos n
  set γ := T.γ n with hγdef
  have hu0 : 0 < u := FinalStage.window_pos_as (F.h_pos_as n) hu
  have hs0 := F.s_pos n l
  have hτ : cd / γ ≤ Real.log (F.s n l / u) := hdn l u hu
  have hlogsu : Real.log (F.s n l / u) = Real.log (F.s n l) - Real.log u :=
    Real.log_div hs0.ne' hu0.ne'
  -- `log u ≥ -cd/(2γ)`
  have hlogu : -(cd / (2 * γ)) ≤ Real.log u := by
    have h := h5 u hu
    rw [div_le_one (by positivity)] at h
    have h' := Real.log_le_log (Real.exp_pos _) h
    rw [Real.log_exp, Real.log_pow] at h'
    have : -(cd / γ) = 2 * -(cd / (2 * γ)) := by field_simp
    push_cast at h'
    linarith
  have hcdγ : 255 ≤ cd / γ := by rw [le_div_iff₀ hγ]; rw [le_div_iff₀ (by norm_num)] at hg1; linarith
  refine ⟨?_, fun x hx => ?_⟩
  · have h1 : Real.log 256 ≤ Real.log (F.s n l / u) := by
      have : Real.log 256 ≤ 255 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 256); linarith
      linarith
    have h2 := (Real.log_le_log_iff (by norm_num) (by positivity)).1 h1
    rw [le_div_iff₀ hu0] at h2; linarith
  · have hc := hcln l x hx
    set Ls := Real.log (F.s n l) with hLs
    have hLs0 : cd / (2 * γ) ≤ Ls := by
      have : cd / γ = 2 * (cd / (2 * γ)) := by field_simp
      linarith
    set a := θ * Ls with ha
    have hya : θ * cd / (2 * γ) ≤ a := by
      rw [ha, show θ * cd / (2 * γ) = θ * (cd / (2 * γ)) by ring]
      exact mul_le_mul_of_nonneg_left hLs0 hθ.le
    have ha₀a : a₀ ≤ a := by
      refine le_trans ?_ hya
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ (by positivity)] at hg2; linarith
    have hquad := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ a)
    -- `256 log(s/u) + 1024 ≤ 512 a / θ + 1024 ≤ a² / 2 ≤ e^a`
    have hLa : Ls = a / θ := by rw [ha]; field_simp
    have hcd2 : cd / (2 * γ) ≤ a / θ := hLa ▸ hLs0
    have hlhs : 256 * Real.log (F.s n l / u) + 1024 ≤ 512 * (a / θ) + 1024 := by
      rw [hlogsu]; linarith
    have hθa : 1024 / θ ≤ a - 64 := by linarith
    have hkey : 512 * (a / θ) + 1024 ≤ a ^ 2 / 2 := by
      have e1 : 512 * (a / θ) = a * (512 / θ) := by ring
      have h512 : 512 / θ ≤ (a - 64) / 2 := by
        have : 512 / θ = (1024 / θ) / 2 := by ring
        linarith
      have ha64 : 64 ≤ a := by linarith [div_pos (by norm_num : (0 : ℝ) < 1024) hθ]
      rw [e1]
      nlinarith
    have hexp : Real.exp a ≤ F.s n l * ‖x - F.X n l‖ := by
      rw [ha]; exact hc
    linarith

set_option maxHeartbeats 2000000 in
/-- The absorbed part decays at each pole's own scale with an arbitrarily small multiple of
`u²` in front: `Z ≤ κ u² Σ_l e^{-s_l |x - X_l| / 4}` (from `(retainF)`, as in
`absorbed_Z_small`). -/
private theorem Z_decay_as (F : FinalStage T) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ᵐ x ∂volume,
      F.Z n x ≤ κ * u ^ 2 * ∑ l, Real.exp (-(F.s n l * ‖x - F.X n l‖) / 4) := by
  obtain ⟨Cr, hCr⟩ := F.retainF
  obtain ⟨θ, hθ, hcl⟩ := F.clearance
  obtain ⟨cd, hcd, hdeep⟩ := F.deep
  set N := F.npole
  set K₁ := 8 * max Cr 0 * Real.sqrt (max Cr 0) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set L : ℝ := 2 * F.m * K₁ ^ 2 + N + 1 with hL
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hL1 : 1 ≤ L := by
    rw [hL]; have : (0 : ℝ) ≤ 2 * F.m * K₁ ^ 2 := by positivity
    linarith
  have hL0 : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  set R := 8 * (3 * Real.log L + cd + |Real.log κ|) + 1 with hR
  have hR0 : 0 < R := by have := abs_nonneg (Real.log κ); positivity
  filter_upwards [hCr, hcl, hdeep, eventually_gamma_le_as T (lt_min hθ (by norm_num : (0 : ℝ) < 1 / 2)),
    F.eventually_exp_div_sq_le_as hcd one_pos,
    eventually_gamma_le_as T (show 0 < θ * cd / (2 * R) by positivity)]
    with n hr hcln hdn hγθ h5 h7 u hu
  have hγ : 0 < T.γ n := T.γ_pos n
  set γ := T.γ n with hγdef
  have hγ2 : γ ≤ 1 / 2 := hγθ.trans (min_le_right _ _)
  have hγθ' : γ ≤ θ := hγθ.trans (min_le_left _ _)
  have hu0 : 0 < u := FinalStage.window_pos_as (F.h_pos_as n) hu
  have hu2 : Real.exp (-(cd / γ)) ≤ u ^ 2 := by
    have := h5 u hu; rwa [div_le_one (by positivity)] at this
  have hu' : Real.exp (-(cd / (2 * γ))) ≤ u := by
    have h1 : Real.exp (-(cd / (2 * γ))) ^ 2 = Real.exp (-(cd / γ)) := by
      rw [← Real.exp_nat_mul]; congr 1; field_simp; ring
    exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le hu0.le two_ne_zero).1 (h1 ▸ hu2)
  set A := (u * Real.exp (cd / γ)) ^ θ with hA
  have hbase : Real.exp (cd / (2 * γ)) ≤ u * Real.exp (cd / γ) := by
    have : Real.exp (cd / γ) = Real.exp (cd / (2 * γ)) * Real.exp (cd / (2 * γ)) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    rw [this, ← mul_assoc]
    have h1 : 1 ≤ u * Real.exp (cd / (2 * γ)) := by
      have := mul_le_mul_of_nonneg_right hu' (Real.exp_pos (cd / (2 * γ))).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    nlinarith [Real.exp_pos (cd / (2 * γ))]
  have hbase1 : 1 ≤ u * Real.exp (cd / γ) :=
    (Real.one_le_exp (by positivity)).trans hbase
  have hRA : R ≤ A := by
    have h1 : Real.exp (cd / (2 * γ)) ^ θ = Real.exp (θ * cd / (2 * γ)) := by
      rw [← Real.exp_mul]; congr 1; ring
    have h2 : θ * cd / (2 * γ) ≤ Real.exp (θ * cd / (2 * γ)) := by
      linarith [Real.add_one_le_exp (θ * cd / (2 * γ))]
    have h3 : R ≤ θ * cd / (2 * γ) := by
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ (by positivity)] at h7; linarith
    have h4 : Real.exp (cd / (2 * γ)) ^ θ ≤ A :=
      Real.rpow_le_rpow (Real.exp_pos _).le hbase hθ.le
    linarith
  have hs : ∀ l, u * Real.exp (cd / γ) ≤ F.s n l := fun l => by
    have h := hdn l u hu
    have h' := Real.exp_le_exp.2 h
    rw [Real.exp_log (div_pos (F.s_pos n l) hu0)] at h'
    rw [le_div_iff₀ hu0] at h'
    linarith
  have hs1 : ∀ l, 1 ≤ F.s n l := fun l => hbase1.trans (hs l)
  have hsA : ∀ l, A ≤ F.s n l ^ θ := fun l =>
    Real.rpow_le_rpow (by positivity) (hs l) hθ.le
  set E := Real.exp (-(A / (8 * γ))) with hE
  set P := (2 * F.m * K₁ ^ 2) ^ (1 / γ) * (N : ℝ) ^ (2 / γ - 1) with hP
  have hP0 : 0 ≤ P := by positivity
  set b : Fin N → Plane → ℝ := fun l x => Real.exp (-(F.s n l * ‖x - F.X n l‖ / 16)) with hb
  have hb0 : ∀ l x, 0 ≤ b l x := fun l x => (Real.exp_pos _).le
  have hb1 : ∀ l x, b l x ≤ 1 := fun l x => Real.exp_le_one_iff.2 (by
    have := mul_nonneg (F.s_pos n l).le (norm_nonneg (x - F.X n l)); linarith)
  have hq1 : 1 ≤ 2 / γ := by rw [le_div_iff₀ hγ]; linarith
  -- `P E ≤ κ u²`
  have hPE : P * E ≤ κ * u ^ 2 := by
    have h1 : (2 * F.m * K₁ ^ 2) ^ (1 / γ) ≤ Real.exp (Real.log L / γ) := by
      rw [show Real.log L / γ = Real.log L * (1 / γ) by ring, ← Real.rpow_def_of_pos hL0]
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      rw [hL]; linarith [hN0]
    have h2 : (N : ℝ) ^ (2 / γ - 1) ≤ Real.exp (2 * Real.log L / γ) := by
      have hq : 0 ≤ 2 / γ - 1 := by linarith
      calc (N : ℝ) ^ (2 / γ - 1) ≤ L ^ (2 / γ - 1) :=
            Real.rpow_le_rpow hN0 (by rw [hL]; nlinarith [sq_nonneg K₁]) hq
        _ = Real.exp (Real.log L * (2 / γ - 1)) := Real.rpow_def_of_pos hL0 _
        _ ≤ Real.exp (2 * Real.log L / γ) := by
            rw [Real.exp_le_exp, mul_sub, mul_one]
            have : Real.log L * (2 / γ) = 2 * Real.log L / γ := by ring
            linarith
    have hexp : 3 * Real.log L / γ - A / (8 * γ) ≤ Real.log κ - cd / γ := by
      rw [show 3 * Real.log L / γ - A / (8 * γ) = (3 * Real.log L - A / 8) / γ by
          field_simp,
        show Real.log κ - cd / γ = (γ * Real.log κ - cd) / γ by field_simp]
      refine div_le_div_of_nonneg_right ?_ hγ.le
      have hab := neg_abs_le (Real.log κ)
      have hab0 := abs_nonneg (Real.log κ)
      have : -|Real.log κ| ≤ γ * Real.log κ := by
        rcases le_or_gt 0 (Real.log κ) with h | h
        · nlinarith
        · rw [abs_of_neg h]; nlinarith
      rw [hR] at hRA; linarith
    calc P * E ≤ Real.exp (Real.log L / γ) * Real.exp (2 * Real.log L / γ) * E := by
          rw [hP]; gcongr
      _ = Real.exp (3 * Real.log L / γ - A / (8 * γ)) := by
          rw [hE, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (Real.log κ - cd / γ) := Real.exp_le_exp.2 hexp
      _ = κ * Real.exp (-(cd / γ)) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hκ]
      _ ≤ κ * u ^ 2 := by gcongr
  have hr' : ∀ i : Fin (T.el n).M, ∀ᵐ x ∂volume, (i : ℕ) < F.m → x ∈ F.Ω n →
      |F.field n i x| ≤ Cr * ((T.el n).κ i / T.k n (F.m + 1)) ^ γ *
        ∑ l ∈ Finset.univ.filter (fun l => F.s n l ≤ (T.el n).κ i / T.k n (F.m + 1) ∧
            ((T.el n).κ i / T.k n (F.m + 1)) ^ Exps.r γ ≤ Cr * F.s n l ^ Exps.r γ),
          Real.exp (-((T.el n).κ i / T.k n (F.m + 1)) * ‖x - F.X n l‖ / 4) := fun i => by
    by_cases hi : (i : ℕ) < F.m
    · filter_upwards [hr i hi] with x hx _ using hx
    · exact ae_of_all _ fun x h => absurd h hi
  have hall := ae_all_iff.2 hr'
  filter_upwards [hall] with x hx
  have hsum0 : 0 ≤ ∑ l, Real.exp (-(F.s n l * ‖x - F.X n l‖) / 4) :=
    Finset.sum_nonneg fun l _ => (Real.exp_pos _).le
  have hRHS : 0 ≤ κ * u ^ 2 * ∑ l, Real.exp (-(F.s n l * ‖x - F.X n l‖) / 4) := by positivity
  by_cases hxΩ : x ∈ F.Ω n
  swap
  · simp only [FinalStage.Z, Set.indicator_of_notMem hxΩ]; exact hRHS
  have hfield : ∀ i : Fin (T.el n).M, (i : ℕ) < F.m →
      |F.field n i x| ≤ K₁ * Real.exp (-(A / 16)) * ∑ l, b l x := by
    intro i hi
    refine (hx i hi hxΩ).trans ?_
    exact field_decay_as _ hγ hγθ' (fun l hl => by
        have := (Finset.mem_filter.1 hl).2; simpa [Exps.r] using this) hs1 hsA
      (fun l => by
        have := hcln l x hxΩ
        rwa [Real.rpow_def_of_pos (F.s_pos n l), mul_comm]) (fun l => norm_nonneg _)
      (fun l => le_rfl)
  set Bx := K₁ * Real.exp (-(A / 16)) * ∑ l, b l x with hBx
  have hBx0 : 0 ≤ Bx := by positivity
  have hDf : F.Df n x ≤ F.m * Bx ^ 2 := by
    calc F.Df n x ≤ ∑ i : Fin (T.el n).M, if (i : ℕ) < F.m then Bx ^ 2 else 0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs with hi
          · have := hfield i hi
            calc F.field n i x ^ 2 = |F.field n i x| ^ 2 := (sq_abs _).symm
              _ ≤ Bx ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
          · exact le_rfl
      _ = ((Finset.univ : Finset (Fin (T.el n).M)).filter
            fun i : Fin (T.el n).M => (i : ℕ) < F.m).card *
            Bx ^ 2 := by rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.sum_const, nsmul_eq_mul]
      _ ≤ F.m * Bx ^ 2 := by
          gcongr; exact_mod_cast card_filter_lt_le_as _ _
  have hZx : F.Z n x ≤ (2 * F.Df n x) ^ (1 / γ) := by
    simp only [FinalStage.Z, Set.indicator_of_mem hxΩ]; exact min_le_right _ _
  refine hZx.trans ?_
  have hpowb : ∀ l, b l x ^ (2 / γ) ≤ Real.exp (-(F.s n l * ‖x - F.X n l‖) / 4) := fun l => by
    rw [hb, ← Real.exp_mul, Real.exp_le_exp]
    have hsd := mul_nonneg (F.s_pos n l).le (norm_nonneg (x - F.X n l))
    have : F.s n l * ‖x - F.X n l‖ / 16 * (2 / γ) =
        F.s n l * ‖x - F.X n l‖ / 4 * (1 / (2 * γ)) := by field_simp; ring
    have h2 : 1 ≤ 1 / (2 * γ) := by rw [le_div_iff₀ (by positivity)]; linarith
    rw [neg_mul, this]
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ F.s n l * ‖x - F.X n l‖ / 4)
    linarith
  have hsumb : (∑ l, b l x) ^ (2 / γ) ≤
      (N : ℝ) ^ (2 / γ - 1) * ∑ l, Real.exp (-(F.s n l * ‖x - F.X n l‖) / 4) := by
    have h := Real.rpow_sum_le_const_mul_sum_rpow (s := Finset.univ) (f := fun l => b l x) hq1
    simp only [abs_of_nonneg (hb0 _ x), Finset.card_univ, Fintype.card_fin] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hpowb l)
      (by positivity))
  have hDf0 : 0 ≤ F.Df n x := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  calc (2 * F.Df n x) ^ (1 / γ)
      ≤ (2 * F.m * K₁ ^ 2 * Real.exp (-(A / 8)) * (∑ l, b l x) ^ 2) ^ (1 / γ) := by
        refine Real.rpow_le_rpow (mul_nonneg zero_le_two hDf0) ?_ (by positivity)
        have : 2 * (F.m * Bx ^ 2) = 2 * F.m * K₁ ^ 2 * Real.exp (-(A / 8)) *
            (∑ l, b l x) ^ 2 := by
          rw [hBx, mul_pow, mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
        linarith
    _ = (2 * F.m * K₁ ^ 2) ^ (1 / γ) * E * (∑ l, b l x) ^ (2 / γ) := by
        have hpow : ((∑ l, b l x) ^ 2) ^ (1 / γ) = (∑ l, b l x) ^ (2 / γ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun l _ => hb0 l x)]
          congr 1; push_cast; ring
        have hsb0 : 0 ≤ ∑ l, b l x := Finset.sum_nonneg fun l _ => hb0 l x
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul, hpow, hE]
        congr 3; field_simp
    _ ≤ (2 * F.m * K₁ ^ 2) ^ (1 / γ) * E *
          ((N : ℝ) ^ (2 / γ - 1) * ∑ l, Real.exp (-(F.s n l * ‖x - F.X n l‖) / 4)) := by
        gcongr
    _ = P * E * ∑ l, Real.exp (-(F.s n l * ‖x - F.X n l‖) / 4) := by rw [hP]; ring
    _ ≤ κ * u ^ 2 * ∑ l, Real.exp (-(F.s n l * ‖x - F.X n l‖) / 4) :=
        mul_le_mul_of_nonneg_right hPE hsum0

set_option maxHeartbeats 1000000 in
/-- `(screenout)` persists from the compact background `W₀` to `W = W₀ + Z`: by the second
resolvent identity `0 ≤ Γ^W - Γ^{W₀} ≤ 2 ∫ G_u(x - z) Z(z) G_u(z - y) dz` on `Ω²`, and with
`Z ≤ κ u² Σ_l e^{-s_l |z - X_l| / 4}` the estimate `lintegral_freeKernel_mul_expWeight_le` bounds
this by half the pole term. -/
theorem absorbed_screenOut (F : FinalStage T) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n),
      ScreenOut (resolventKernel (F.W n) u) u (F.Ω n) (F.X n) (fun l => Real.log (F.s n l / u)) c C := by
  obtain ⟨δ, hδ, C', hC', hadd⟩ := resolventKernel_add_le (γ := 1) one_pos (C := 2) two_pos
  obtain ⟨cs, Cs, hcs, hscr⟩ := F.screen
  obtain ⟨cz, hcz, hZ⟩ := absorbed_Z_small F
  obtain ⟨CP, hCP, hPB⟩ := lintegral_freeKernel_mul_expWeight_le
  set η := min δ (1 / C') with hηdef
  have hη : 0 < η := lt_min hδ (by positivity)
  refine ⟨cs / 2, Cs, half_pos hcs, ?_⟩
  filter_upwards [F.W₀_gap, hscr, hZ, pole_geometry_as F,
    Z_decay_as F (κ := cs * Real.pi / (2 * CP)) (by positivity),
    eventually_gamma_le_as T (show 0 < η * cz by positivity)]
    with n hgapn hsc hZn hgeo hdec hγη u hu
  have hγ : 0 < T.γ n := T.γ_pos n
  have hu0 : 0 < u := FinalStage.window_pos_as (F.h_pos_as n) hu
  have hgap := hgapn u hu
  have hW₀ := F.dominated_as n (F.W₀_measurable_as n) (F.W₀_nonneg_as n)
    (fun x => Set.indicator_le_self' (fun x _ => F.V_nonneg_as n x) x)
  have hWm : MemLp (F.W₀ n) (ENNReal.ofReal (1 + 1)) := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num, ENNReal.ofReal_ofNat]; exact hW₀.2
  have hnorm := norm_resolvent_le_of_gap one_pos hWm (F.W₀_measurable_as n) (F.W₀_nonneg_as n)
    hu0 hgap
  have hne := noEigenAt_of_gap_as hu0 hgap
  have hscW : ∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ∈ F.Ω n → p.2 ∈ F.Ω n →
      0 ≤ resolventKernel (F.W₀ n) u p.1 p.2 ∧
        resolventKernel (F.W₀ n) u p.1 p.2 ≤ freeKernel u (p.1 - p.2) := by
    filter_upwards [show ScreenOut _ _ _ _ _ _ _ from hsc u hu] with p hp hp1 hp2
    obtain ⟨k1, k2, -, -⟩ := hp hp1 hp2
    have hK := besselK0_nonneg (u * ‖p.1 - p.2‖)
    have hπ := Real.pi_pos
    refine ⟨?_, ?_⟩
    · have : 0 ≤ 2 * Real.pi * resolventKernel (F.W₀ n) u p.1 p.2 :=
        (by positivity : 0 ≤ cs * _).trans k1
      exact (mul_nonneg_iff_of_pos_left (by positivity)).1 this
    · unfold freeKernel
      rw [le_inv_mul_iff₀ (by positivity)]; exact k2
  have hkb : ∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ∈ F.Ω n → p.2 ∈ F.Ω n →
      |resolventKernel (F.W₀ n) u p.1 p.2| ≤ 2 * freeKernel u (p.1 - p.2) := by
    filter_upwards [hscW] with p hp hp1 hp2
    obtain ⟨k1, k2⟩ := hp hp1 hp2
    rw [abs_of_nonneg k1]; linarith [freeKernel_nonneg u (p.1 - p.2)]
  obtain ⟨MZ, hMZ, hZint⟩ := hZn u hu
  have hMZ0 : 0 ≤ MZ := by
    obtain ⟨x, hx⟩ := hMZ.exists
    exact (F.Z_nonneg_as n x).trans hx
  -- `Z` modified on a null set: `Z_t = min(Z, M_Z)`
  obtain ⟨Zt, hZtdef⟩ : ∃ Zt : Plane → ℝ, Zt = fun x => min (F.Z n x) MZ := ⟨_, rfl⟩
  have hZtm : Measurable Zt := hZtdef ▸ (F.Z_measurable_as n).min measurable_const
  have hZt0 : ∀ x, 0 ≤ Zt x := fun x => hZtdef ▸ le_min (F.Z_nonneg_as n x) hMZ0
  have hZtle : ∀ x, Zt x ≤ F.Z n x := fun x => hZtdef ▸ min_le_left _ _
  have hZtM : ∀ x, Zt x ≤ MZ := fun x => hZtdef ▸ min_le_right _ _
  have hZtΩ : ∀ x, x ∉ F.Ω n → Zt x = 0 := fun x hx => by
    simp only [hZtdef, FinalStage.Z, Set.indicator_of_notMem hx, min_eq_left hMZ0]
  have hZtae : Zt =ᵐ[volume] F.Z n := by
    filter_upwards [hMZ] with x hx
    rw [hZtdef]; exact min_eq_left hx
  have hZd := F.dominated_as n hZtm hZt0 fun x => (hZtle x).trans (F.Z_le_V_as n x)
  have hZint' : (∫ x, Zt x) + MZ / u ^ 2 ≤ Real.exp (-Real.exp (cz / T.γ n)) := by
    have hfin : ∫⁻ x, ENNReal.ofReal (F.Z n x) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add hZint)
    have h1 : ∫ x, Zt x ≤ (∫⁻ x, ENNReal.ofReal (F.Z n x)).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hZt0) hZtm.aestronglyMeasurable]
      exact ENNReal.toReal_mono hfin (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hZtle x))
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hZint
    rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (Real.exp_pos _).le] at h2
    rw [div_eq_inv_mul]; linarith
  have hdη : (∫ x, Zt x) + MZ / u ^ 2 ≤ η := by
    have h1 : Real.exp (-Real.exp (cz / T.γ n)) ≤ Real.exp (-(cz / T.γ n)) :=
      Real.exp_le_exp.2 (neg_le_neg (by linarith [Real.add_one_le_exp (cz / T.γ n)]))
    have h2 := FinalStage.exp_neg_le_of_gamma_as hγ hη hγη
    linarith
  have hd0 : 0 ≤ (∫ x, Zt x) + MZ / u ^ 2 :=
    add_nonneg (integral_nonneg hZt0) (by positivity)
  obtain ⟨hneT, hdiff, hmono⟩ := hadd (F.W₀ n) Zt (F.Ω n) u MZ hWm hW₀.1
    (F.W₀_measurable_as n) (F.W₀_nonneg_as n) (F.Ω_meas n) hZtm hZt0 hZtΩ hZtM hZd.1 hu0 hne
    hnorm hkb (hdη.trans (min_le_left _ _))
  have hC'd : C' * ((∫ x, Zt x) + MZ / u ^ 2) ≤ 1 := by
    have := hdη.trans (min_le_right _ _)
    rw [le_div_iff₀ hC'] at this; linarith
  have hk1 : resolventKernel (F.W₀ n + Zt) u = resolventKernel (F.W n) u := by
    refine resolventKernel_congr_ae ?_ u
    filter_upwards [hZtae] with x hx
    simp only [FinalStage.W, Pi.add_apply, hx]
  have hres := resolventKernel_add (γ := 1) one_pos hWm hW₀.1 (F.W₀_measurable_as n)
    (F.W₀_nonneg_as n) hZtm hZt0 hZd.1 hZtM hu0 hne hneT
  have h₁ : ∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ∈ F.Ω n → p.2 ∈ F.Ω n →
      |resolventKernel (F.W₀ n + Zt) u p.1 p.2| ≤ 2 * freeKernel u (p.1 - p.2) := by
    filter_upwards [hdiff, hscW] with p hp hp' hx hy
    have a := hp hx hy
    obtain ⟨b0, b1⟩ := hp' hx hy
    have hG := freeKernel_nonneg u (p.1 - p.2)
    have : C' * ((∫ x, Zt x) + MZ / u ^ 2) * freeKernel u (p.1 - p.2) ≤
        freeKernel u (p.1 - p.2) := by nlinarith
    have := abs_sub_abs_le_abs_sub (resolventKernel (F.W₀ n + Zt) u p.1 p.2)
      (resolventKernel (F.W₀ n) u p.1 p.2)
    rw [abs_of_nonneg b0] at this
    linarith
  have hZg : ∀ᵐ z ∂volume, Zt z ≤ cs * Real.pi / (2 * CP) * u ^ 2 *
      ∑ l, Real.exp (-(F.s n l * ‖z - F.X n l‖) / 4) := by
    filter_upwards [hdec u hu] with z hz using (hZtle z).trans hz
  have hD := diff_le_lintegral_as hZt0 hZtΩ hZg (hres.mono fun p hp => hp.2) hscW h₁
  rw [← hk1]
  refine screenOut_of_add_as (fun l => Real.log_nonneg ?_) hcs (hsc u hu)
    (hmono (hscW.mono fun p hp hx hy => (hp hx hy).1)) ?_
  · rw [le_div_iff₀ hu0, one_mul]; linarith [(hgeo u hu l).1]
  filter_upwards [hD] with p hp hx hy
  refine two_pi_diff_le_as hCP hcs hu0 (fun l => by linarith [(hgeo u hu l).1]) ((hp hx hy).trans ?_)
  gcongr
  exact lintegral_poles_le_as (by positivity) fun l =>
    hPB u (F.s n l) (F.X n l) p.1 p.2 hu0 (hgeo u hu l).1 ((hgeo u hu l).2 _ hx)
      ((hgeo u hu l).2 _ hy)

/-- Smallness of `Z` (as an essential sup and a lower Lebesgue integral) and `(screenout)` for `W`. -/
theorem ShallowCells.absorbed_screen_ae (F : FinalStage T) :
    (∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n),
      ∃ M : ℝ, (∀ᵐ x ∂volume, F.Z n x ≤ M) ∧
        (∫⁻ x, ENNReal.ofReal (F.Z n x)) + ENNReal.ofReal ((u ^ 2)⁻¹ * M) ≤
          ENNReal.ofReal (Real.exp (-Real.exp (c / T.γ n)))) ∧
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n),
      ScreenOut (resolventKernel (F.W n) u) u (F.Ω n) (F.X n) (fun l => Real.log (F.s n l / u)) c C :=
  ⟨absorbed_Z_small F, absorbed_screenOut F⟩

end LTFixedRank
