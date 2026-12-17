import LTFixedRank.Shallow.Budget.Weighted
import LTFixedRank.Shallow.Budget.Stage
import LTFixedRank.Shallow.Budget.Core
import LTFixedRank.Scalar.RankOne

/-!
# Retained fields on the exterior: the mass bound and the loss `𝓛_i = o(1) S_i` (Section 5.3)

In final units, `(retainF)` bounds each retained field on `Ω` by its own sites `l`
(`s_l ≤ κ'_i`, `κ'^r_i ≤ C s_l^r`), and the clearance gives `κ'_i |x - X_l| ≥ d_l ≥ s_l^θ` there.

* `retained_mass`: `∫_Ω V' F'_i² ≤ γ κ'^{2γ}_i / (2 m p L_j)` eventually (Hölder with the bounded
  exterior price and the doubly exponential clearance factor). In original units this is the mass
  matrix bound `M ≤ D/2` of the retained-space compression.
* `retained_loss`: for every source `f ≥ 0` at a window momentum `P`, with `ψ = G_P * f`,
  `∫_Ω V'^{1-γ} D_f ψ² ≤ ε_n Σ_l ψ(X_l)² / T_l(P)` with `ε_n → 0` uniformly
  (reserve `e^{-d_l/4}` from the squared field, Hölder with exponents `p/(1-γ)`, `p/(2γ)`, and
  `(weighted)`; the relative loss is `C max_l T_l(P) e^{-d_l/4} = o(1)`).
-/

open MeasureTheory Filter Topology Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j}

namespace Budget

theorem exp_neg_half_le {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-(t / 2)) ≤ 48 * Real.exp (1 / 2) * (1 + t) ^ (-(3 : ℝ)) := by
  have h1 := Real.pow_div_factorial_le_exp (x := (1 + t) / 2) (by positivity) 3
  have hf : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hf] at h1
  have h2 : Real.exp (-(t / 2)) = Real.exp (1 / 2) / Real.exp ((1 + t) / 2) := by
    rw [← Real.exp_sub]; ring_nf
  have h4 : (1 + t) ^ (-(3 : ℝ)) = ((1 + t) ^ 3)⁻¹ := by
    rw [rpow_neg (by positivity)]; norm_cast
  rw [h2, h4]
  have hpos : 0 < (1 + t) ^ 3 := by positivity
  rw [div_le_iff₀ (Real.exp_pos _)]
  have : 48 * Real.exp (1 / 2) * ((1 + t) ^ 3)⁻¹ * Real.exp ((1 + t) / 2) ≥
      48 * Real.exp (1 / 2) * ((1 + t) ^ 3)⁻¹ * (((1 + t) / 2) ^ 3 / 6) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : 48 * Real.exp (1 / 2) * ((1 + t) ^ 3)⁻¹ * (((1 + t) / 2) ^ 3 / 6) =
      Real.exp (1 / 2) := by field_simp; ring
  linarith

theorem exp_neg_exp_le {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) :
    Real.exp (-(Real.exp (a / γ) / 4)) ≤ 24 * γ ^ 3 / a ^ 3 := by
  set Y := Real.exp (a / γ) / 4 with hY
  have hY0 : 0 < Y := by positivity
  have h1 : Real.exp (-Y) ≤ 1 / Y := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le hY0 (by linarith [Real.add_one_le_exp Y])
  have h2 := Real.pow_div_factorial_le_exp (x := a / γ) (by positivity) 3
  have hf : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hf] at h2
  have h3 : a ^ 3 / (24 * γ ^ 3) ≤ Y := by
    rw [hY]; rw [div_pow] at h2
    have : a ^ 3 / (24 * γ ^ 3) = a ^ 3 / γ ^ 3 / 6 / 4 := by field_simp; ring
    rw [this]; linarith
  refine h1.trans ((one_div_le_one_div_of_le (by positivity) h3).trans (le_of_eq ?_))
  field_simp

theorem mass_arith {K η γ a m j CU Lr p κ2 : ℝ} (hK0 : 0 ≤ K) (hη0 : 0 ≤ η) (hγ : 0 < γ)
    (ha : 0 < a) (hm : 0 < m) (hj : 0 < j) (hCU : 0 < CU) (hLr : 0 < Lr) (hp : 0 < p)
    (hκ2 : 0 < κ2) (hηle : η ≤ 24 * γ ^ 3 / a ^ 3)
    (hγδ : γ ≤ a ^ 3 / (96 * (K + 1) * m * j * CU)) (hp2 : p ≤ 2) (hLrup : Lr ≤ j * (CU / γ)) :
    K * η * κ2 ≤ γ * κ2 / (2 * m * p * Lr) := by
  have hKη : K * η ≤ γ ^ 2 / (4 * m * j * CU) := by
    have h1 : K * η ≤ (K + 1) * (24 * γ ^ 3 / a ^ 3) :=
      mul_le_mul (by linarith) hηle hη0 (by positivity)
    refine h1.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have h3 : γ * (96 * (K + 1) * m * j * CU) ≤ a ^ 3 := by
      rwa [le_div_iff₀ (by positivity)] at hγδ
    have e : (K + 1) * (24 * γ ^ 3 / a ^ 3) * (4 * m * j * CU) =
        γ ^ 2 * (γ * (96 * (K + 1) * m * j * CU)) / a ^ 3 := by field_simp; ring
    rw [e, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have h1 : 2 * m * p * Lr ≤ 4 * m * j * (CU / γ) := by
    have h := mul_le_mul hp2 hLrup hLr.le (by norm_num)
    have : 2 * m * (p * Lr) ≤ 2 * m * (2 * (j * (CU / γ))) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    linarith
  have h2 : γ * (2 * m * p * Lr) ≤ 4 * m * j * CU := by
    have := mul_le_mul_of_nonneg_left h1 hγ.le
    rwa [show γ * (4 * m * j * (CU / γ)) = 4 * m * j * CU by field_simp] at this
  have hRHS : γ ^ 2 / (4 * m * j * CU) * κ2 ≤ γ * κ2 / (2 * m * p * Lr) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have e : γ ^ 2 * κ2 * (2 * m * p * Lr) = γ * κ2 * (γ * (2 * m * p * Lr)) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  exact (mul_le_mul_of_nonneg_right hKη hκ2.le).trans hRHS

end Budget

theorem retained_mass (F : FinalStage T) : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin (T.el n).M,
    (i : ℕ) < F.m →
      ∫⁻ x in F.Ω n, ENNReal.ofReal (F.V' n x * F.field n i x ^ 2) ≤
        ENNReal.ofReal (T.γ n * ((T.el n).κ i / T.k n (F.m + 1)) ^ (2 * T.γ n) /
          (2 * F.m * Exps.p (T.γ n) * (L j (T.γ n)).toReal)) := by
  rcases Nat.eq_zero_or_pos F.m with hm0 | hmpos
  · exact Eventually.of_forall fun n i hi => absurd hi (by omega)
  obtain ⟨CR, hR⟩ := F.retainF
  obtain ⟨θ, hθ, hclear⟩ := F.clearance
  obtain ⟨cd, hcd, hdeep⟩ := F.deep
  obtain ⟨CU, hCU, hL1up⟩ := L1_upper
  obtain ⟨cL, hcL, hL1low⟩ := L1_lower
  have hprice := F.exterior_price 1 one_pos
  have hj1 : 1 ≤ j := by have := F.m_add_q; have := F.one_le_q; omega
  set N : ℝ := (F.npole : ℝ) with hN
  set I0 : ℝ := ∫ x : Plane, (1 + ‖x‖) ^ (-(3 : ℝ)) with hI0
  have hI0int : Integrable fun x : Plane => (1 + ‖x‖) ^ (-(3 : ℝ)) :=
    integrable_one_add_norm (by rw [Budget.finrank_plane']; norm_num)
  have hI00 : 0 ≤ I0 := integral_nonneg fun x => rpow_nonneg (by positivity) _
  set c48 : ℝ := 48 * Real.exp (1 / 2) with hc48
  set K : ℝ := CR ^ 2 * N ^ 2 * ((j + 1) / cL + c48 * I0) with hK
  have hK0 : 0 ≤ K := by positivity
  set a : ℝ := θ * cd with ha
  have ha0 : 0 < a := mul_pos hθ hcd
  set δ0 : ℝ := min (1 / 2) (a ^ 3 / (96 * (K + 1) * F.m * j * CU)) with hδ0
  have hδ0pos : 0 < δ0 := lt_min (by norm_num) (by
    have : (0 : ℝ) < F.m := by exact_mod_cast hmpos
    have : (0 : ℝ) < j := by exact_mod_cast hj1
    positivity)
  have hsmall : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ δ0 :=
    T.γ_lim.eventually (ge_mem_nhds hδ0pos)
  filter_upwards [hR, hclear, hdeep, hprice, hsmall] with n hRn hcln hdeepn hpricen hγn
  intro i hi
  have hmq := F.m_add_q
  have hq1 := F.one_le_q
  set γ := T.γ n with hγdef
  have hγ := T.γ_pos n
  have hγ1 : γ ≤ 1 / 2 := hγn.trans (min_le_left _ _)
  set s := T.k n (F.m + 1) with hsdef
  have hs : 0 < s := Budget.k_pos F n
  set κ := (T.el n).κ i / s with hκdef
  have hVadm := (T.opt n).admissible
  have hκ1 : 1 ≤ κ := by
    rw [hκdef, le_div_iff₀ hs, one_mul, (T.el n).κ_eq i (by omega)]
    exact Budget.momentum_anti hγ hVadm (by omega) (by omega)
  set V' := F.V' n with hV'def
  have hV'0 : ∀ x, 0 ≤ V' x := Budget.V'_nonneg F n
  have hV'm : Measurable V' := by
    rw [hV'def, F.V'_eq n]; exact Budget.measurable_rescale' hVadm.1 s
  have hV'p : MemLp V' (ENNReal.ofReal (1 + γ)) := by
    rw [hV'def, F.V'_eq n]; exact Budget.memLp_rescale hVadm.2.2.1 hVadm.1 hs
  have hV'int : Integrable fun x => V' x ^ Exps.p γ := by
    have h := hV'p.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (hV'0 x),
      ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ 1 + γ)]
    rfl
  -- bounds on `L_j` and the exterior price
  have hLt : L j γ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top j) (L_one_ne_top hγ))
      (L_le_mul j hγ)
  set Lr := (L j γ).toReal with hLr
  have hL1lo : cL / γ ≤ L1 γ := hL1low γ hγ (by linarith)
  have hL1hi : L1 γ ≤ CU / γ := hL1up γ hγ (by linarith)
  have hL1le : L1 γ ≤ Lr := ENNReal.toReal_mono hLt (iSup₂_mono fun _ _ =>
    ENNReal.div_le_div_right (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hj1)) _)
  have hLrpos : 0 < Lr := lt_of_lt_of_le (lt_of_lt_of_le (div_pos hcL hγ) hL1lo) hL1le
  have hLrup : Lr ≤ j * (CU / γ) := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top j)
      (L_one_ne_top hγ)) (L_le_mul j hγ)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
    exact h.trans (mul_le_mul_of_nonneg_left hL1hi (by positivity))
  have hpot : potInt γ V' (F.Ω n) ≤ (j + 1) / cL := by
    have hsum : ∑ i ∈ Finset.Ioc F.m j, (T.k n i / T.k n (F.m + 1)) ^ Exps.r γ ≤ j := by
      calc _ ≤ ∑ i ∈ Finset.Ioc F.m j, (1 : ℝ) := Finset.sum_le_sum fun i hi => by
            simp only [Finset.mem_Ioc] at hi
            refine rpow_le_one (div_nonneg (Budget.momentum_nonneg _ _) hs.le) ?_ (Exps.r_pos hγ).le
            rw [div_le_one hs]
            exact Budget.momentum_anti hγ hVadm (by omega) (by omega)
        _ ≤ j := by simp
    have h1 : Lr * potInt γ V' (F.Ω n) ≤ j + 1 := by
      have := hpricen; linarith
    have h2 : 0 ≤ potInt γ V' (F.Ω n) :=
      setIntegral_nonneg (F.Ω_meas n) fun x _ => rpow_nonneg (hV'0 x) _
    have h3 : cL / γ * potInt γ V' (F.Ω n) ≤ j + 1 :=
      le_trans (mul_le_mul_of_nonneg_right (hL1lo.trans hL1le) h2) h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hγ] at h3
    rw [le_div_iff₀ hcL]
    nlinarith
  -- every pole is far: `s_l^θ ≥ e^{a/γ}`
  have hwin : ∀ l, a / γ ≤ θ * Real.log (F.s n l) := by
    intro l
    have hh : 0 < F.h n := div_pos (Budget.momentum_pos hγ (T.opt n) hj1 le_rfl) hs
    have hh1 : F.h n ≤ 1 := by
      unfold FinalStage.h; rw [div_le_one hs]
      exact Budget.momentum_anti hγ hVadm (by omega) (by have := F.m_add_q; have := F.one_le_q; omega)
    set hi := 2 * (F.h n)⁻¹ * Real.exp (γ ^ (-(1 / 2 : ℝ))) with hhi
    have hhi1 : 1 ≤ hi := by
      have : 1 ≤ (F.h n)⁻¹ := one_le_inv_iff₀.2 ⟨hh, hh1⟩
      have : 1 ≤ Real.exp (γ ^ (-(1 / 2 : ℝ))) := Real.one_le_exp (rpow_nonneg hγ.le _)
      nlinarith
    have hmem : hi ∈ shallowWindow γ (F.h n) := by
      refine ⟨?_, le_rfl⟩
      have : F.h n ^ 2 * Real.exp (-(γ ^ (-(1 / 2 : ℝ)))) / 2 ≤ 1 / 2 := by
        have h1 : F.h n ^ 2 ≤ 1 := by nlinarith
        have h2 : Real.exp (-(γ ^ (-(1 / 2 : ℝ)))) ≤ 1 :=
          Real.exp_le_one_iff.2 (neg_nonpos.2 (rpow_nonneg hγ.le _))
        have h3 : F.h n ^ 2 * Real.exp (-(γ ^ (-(1 / 2 : ℝ)))) ≤ 1 := by
          calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
            _ = 1 := one_mul 1
        linarith
      linarith
    have h1 := hdeepn l hi hmem
    rw [Real.log_div (F.s_pos n l).ne' (by linarith)] at h1
    have : 0 ≤ Real.log hi := Real.log_nonneg hhi1
    have h2 : cd / γ ≤ Real.log (F.s n l) := by linarith
    rw [ha, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h2 hθ.le
  set η := Real.exp (-(Real.exp (a / γ) / 4)) with hη
  have hη0 : 0 ≤ η := (Real.exp_pos _).le
  -- the pointwise bound on `Ω`
  set Sset := Finset.univ.filter (fun l => F.s n l ≤ κ ∧
    κ ^ Exps.r γ ≤ CR * F.s n l ^ Exps.r γ) with hSset
  have hQ2 : 2 ≤ Exps.Q γ := by
    have := Exps.Q_sub_one hγ
    have : 2 ≤ 1 / γ := by rw [le_div_iff₀ hγ]; linarith
    linarith
  have hpt : ∀ᵐ x ∂(volume.restrict (F.Ω n)), V' x * F.field n i x ^ 2 ≤
      CR ^ 2 * κ ^ (2 * γ) * N * η *
        ∑ l, (V' x ^ Exps.p γ + c48 * (1 + ‖x - F.X n l‖) ^ (-(3 : ℝ))) := by
    have hRi := hRn i hi
    rw [ae_restrict_iff' (F.Ω_meas n)]
    filter_upwards [hRi] with x hx hxΩ
    have hb := hx hxΩ
    have hrhs0 : 0 ≤ CR * κ ^ T.γ n * ∑ l ∈ Sset, Real.exp (-κ * ‖x - F.X n l‖ / 4) :=
      (abs_nonneg _).trans hb
    have hsq : F.field n i x ^ 2 ≤
        (CR * κ ^ γ * ∑ l ∈ Sset, Real.exp (-κ * ‖x - F.X n l‖ / 4)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have hcs := sq_sum_le_card_mul_sum_sq (s := Sset)
      (f := fun l => Real.exp (-κ * ‖x - F.X n l‖ / 4))
    have hcard : (Sset.card : ℝ) ≤ N := by
      rw [hN]; exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    -- each term
    have hterm : ∀ l ∈ Sset, V' x * Real.exp (-κ * ‖x - F.X n l‖ / 4) ^ 2 ≤
        η * (V' x ^ Exps.p γ + c48 * (1 + ‖x - F.X n l‖) ^ (-(3 : ℝ))) := by
      intro l hl
      simp only [hSset, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      set d := ‖x - F.X n l‖
      have hd0 : 0 ≤ d := norm_nonneg _
      have hcl := hcln l x hxΩ
      have hfar : Real.exp (a / γ) ≤ κ * d := by
        calc Real.exp (a / γ) ≤ Real.exp (θ * Real.log (F.s n l)) := Real.exp_le_exp.2 (hwin l)
          _ ≤ F.s n l * d := hcl
          _ ≤ κ * d := mul_le_mul_of_nonneg_right hl.1 hd0
      have he2 : Real.exp (-κ * d / 4) ^ 2 ≤ η * Real.exp (-κ * d / 4) := by
        rw [sq, ← Real.exp_add, hη, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      have hy := Real.young_inequality_of_nonneg (hV'0 x) (Real.exp_pos (-κ * d / 4)).le
        (Exps.holderConjugate hγ)
      have hp1 := Exps.one_lt_p hγ
      have hQ1 := Exps.one_lt_Q hγ
      have hy' : V' x * Real.exp (-κ * d / 4) ≤
          V' x ^ Exps.p γ + Real.exp (-κ * d / 4) ^ Exps.Q γ := by
        have h1 : V' x ^ Exps.p γ / Exps.p γ ≤ V' x ^ Exps.p γ :=
          div_le_self (rpow_nonneg (hV'0 x) _) hp1.le
        have h2 : Real.exp (-κ * d / 4) ^ Exps.Q γ / Exps.Q γ ≤
            Real.exp (-κ * d / 4) ^ Exps.Q γ :=
          div_le_self (rpow_nonneg (Real.exp_pos _).le _) hQ1.le
        linarith
      have hexpQ : Real.exp (-κ * d / 4) ^ Exps.Q γ ≤ c48 * (1 + d) ^ (-(3 : ℝ)) := by
        rw [← Real.exp_mul]
        refine le_trans (Real.exp_le_exp.2 ?_) (Budget.exp_neg_half_le hd0)
        have h1 : 1 * 2 ≤ κ * Exps.Q γ := mul_le_mul hκ1 hQ2 (by norm_num) (by linarith)
        have h2 : (1 * 2) * d ≤ (κ * Exps.Q γ) * d := mul_le_mul_of_nonneg_right h1 hd0
        linarith
      calc V' x * Real.exp (-κ * d / 4) ^ 2 ≤ V' x * (η * Real.exp (-κ * d / 4)) :=
            mul_le_mul_of_nonneg_left he2 (hV'0 x)
        _ = η * (V' x * Real.exp (-κ * d / 4)) := by ring
        _ ≤ η * (V' x ^ Exps.p γ + c48 * (1 + d) ^ (-(3 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hy'.trans (by linarith)) hη0
    have hκγ : (κ ^ γ) ^ 2 = κ ^ (2 * γ) := by
      rw [← rpow_natCast, ← rpow_mul (by linarith)]; ring_nf
    have hnn : ∀ l, 0 ≤ V' x ^ Exps.p γ + c48 * (1 + ‖x - F.X n l‖) ^ (-(3 : ℝ)) := fun l =>
      add_nonneg (rpow_nonneg (hV'0 x) _) (mul_nonneg (by positivity) (rpow_nonneg (by positivity) _))
    calc V' x * F.field n i x ^ 2
        ≤ V' x * (CR * κ ^ γ * ∑ l ∈ Sset, Real.exp (-κ * ‖x - F.X n l‖ / 4)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (hV'0 x)
      _ = CR ^ 2 * κ ^ (2 * γ) * (V' x * (∑ l ∈ Sset, Real.exp (-κ * ‖x - F.X n l‖ / 4)) ^ 2) := by
          rw [mul_pow, mul_pow, hκγ]; ring
      _ ≤ CR ^ 2 * κ ^ (2 * γ) * (V' x * (N * ∑ l ∈ Sset,
            Real.exp (-κ * ‖x - F.X n l‖ / 4) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcs.trans ?_) (hV'0 x))
            (by positivity)
          exact mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = CR ^ 2 * κ ^ (2 * γ) * N * ∑ l ∈ Sset,
            V' x * Real.exp (-κ * ‖x - F.X n l‖ / 4) ^ 2 := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ ≤ CR ^ 2 * κ ^ (2 * γ) * N * ∑ l ∈ Sset,
            η * (V' x ^ Exps.p γ + c48 * (1 + ‖x - F.X n l‖) ^ (-(3 : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ ≤ CR ^ 2 * κ ^ (2 * γ) * N * ∑ l,
            η * (V' x ^ Exps.p γ + c48 * (1 + ‖x - F.X n l‖) ^ (-(3 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun l _ _ => mul_nonneg hη0 (hnn l)) (by positivity)
      _ = _ := by rw [← Finset.mul_sum]; ring
  -- integrate
  have hgint : Integrable (fun x => CR ^ 2 * κ ^ (2 * γ) * N * η *
      ∑ l, (V' x ^ Exps.p γ + c48 * (1 + ‖x - F.X n l‖) ^ (-(3 : ℝ))))
      (volume.restrict (F.Ω n)) := by
    refine (Integrable.const_mul ?_ _).integrableOn
    refine integrable_finsetSum _ fun l _ => hV'int.add (Integrable.const_mul ?_ _)
    exact hI0int.comp_sub_right (F.X n l)
  have hlint := lintegral_mono_ae (hpt.mono fun x hx => ENNReal.ofReal_le_ofReal hx)
  rw [← ofReal_integral_eq_lintegral_ofReal hgint (Eventually.of_forall fun x => by
    have := fun l => add_nonneg (rpow_nonneg (hV'0 x) (Exps.p γ))
      (mul_nonneg (by positivity : (0:ℝ) ≤ c48) (rpow_nonneg (by positivity :
        (0:ℝ) ≤ 1 + ‖x - F.X n l‖) (-(3 : ℝ))))
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => this l))] at hlint
  refine hlint.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [integral_const_mul, integral_finsetSum (μ := volume.restrict (F.Ω n)) Finset.univ
    (f := fun l x => V' x ^ Exps.p γ + c48 * (1 + ‖x - F.X n l‖) ^ (-(3 : ℝ))) fun l _ =>
      (hV'int.add ((hI0int.comp_sub_right (F.X n l)).const_mul _)).integrableOn]
  have hl : ∀ l, ∫ x in F.Ω n, (V' x ^ Exps.p γ + c48 * (1 + ‖x - F.X n l‖) ^ (-(3 : ℝ))) ≤
      (j + 1) / cL + c48 * I0 := by
    intro l
    rw [integral_add hV'int.integrableOn ((hI0int.comp_sub_right (F.X n l)).const_mul _).integrableOn,
      integral_const_mul]
    refine add_le_add hpot (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (setIntegral_le_integral (hI0int.comp_sub_right (F.X n l))
      (Eventually.of_forall fun x => rpow_nonneg (by positivity) _)).trans (le_of_eq ?_)
    exact integral_sub_right_eq_self (fun x => (1 + ‖x‖) ^ (-(3 : ℝ))) (F.X n l)
  have hsum : ∑ l, ∫ x in F.Ω n, (V' x ^ Exps.p γ + c48 * (1 + ‖x - F.X n l‖) ^ (-(3 : ℝ))) ≤
      N * ((j + 1) / cL + c48 * I0) := by
    refine (Finset.sum_le_sum fun l _ => hl l).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm : (0 : ℝ) < F.m := by exact_mod_cast hmpos
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj1
  have hp2 : Exps.p γ ≤ 2 := by simp only [Exps.p]; linarith
  have hκ2 : 0 < κ ^ (2 * γ) := rpow_pos_of_pos (by linarith) _
  have hfinal := Budget.mass_arith hK0 hη0 hγ ha0 hm hjr hCU hLrpos (Exps.p_pos hγ) hκ2
    (Budget.exp_neg_exp_le ha0 hγ) (hγn.trans (min_le_right _ _)) hp2 hLrup
  calc CR ^ 2 * κ ^ (2 * γ) * N * η *
        ∑ l, ∫ x in F.Ω n, (V' x ^ Exps.p γ + c48 * (1 + ‖x - F.X n l‖) ^ (-(3 : ℝ)))
      ≤ CR ^ 2 * κ ^ (2 * γ) * N * η * (N * ((j + 1) / cL + c48 * I0)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = K * η * κ ^ (2 * γ) := by rw [hK]; ring
    _ ≤ _ := hfinal

namespace Budget

/-- `γ log(1/h) → 0`, in the form `log(1/h) ≤ 1/γ` eventually. -/
theorem eventually_log_inv_h_le (F : FinalStage T) :
    ∀ᶠ n in (𝔘 : Filter ℕ), Real.log (1 / F.h n) ≤ 1 / T.γ n := by
  have hlt : Real.exp (-2) < 1 :=
    (Real.exp_lt_exp.2 (by norm_num : (-2 : ℝ) < 0)).trans_eq Real.exp_zero
  filter_upwards [(tendsto_order.1 F.shallow_flat).1 _ hlt] with n hn
  have hγ := T.γ_pos n
  have hj1 : 1 ≤ j := by have := F.m_add_q; have := F.one_le_q; omega
  have hh : 0 < F.h n := div_pos (momentum_pos hγ (T.opt n) hj1 le_rfl) (k_pos F n)
  have hn' : Real.exp (-2) < F.h n ^ Exps.r (T.γ n) := hn
  rw [rpow_def_of_pos hh, Real.exp_lt_exp] at hn'
  rw [one_div, Real.log_inv, le_div_iff₀ hγ]
  simp only [Exps.r] at hn'
  nlinarith

/-- `(y + 4/γ) e^{-e^{θ y}/4} ≤ K γ²` for `y ≥ c/γ`. -/
theorem loss_decay {θ c γ y : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hγ : 0 < γ) (hy : c / γ ≤ y) :
    (y + 4 / γ) * Real.exp (-(Real.exp (θ * y) / 4)) ≤
      24 / θ ^ 3 * (1 / c ^ 2 + 4 / c ^ 3) * γ ^ 2 := by
  have hy0 : 0 < y := lt_of_lt_of_le (div_pos hc hγ) hy
  have h1 := exp_neg_exp_le (a := θ * y) (γ := 1) (by positivity) one_pos
  rw [div_one, one_pow, mul_one] at h1
  have h2 : 1 / y ≤ γ / c := by
    rw [div_le_div_iff₀ hy0 hc]; rw [div_le_iff₀ hγ] at hy; linarith
  have h3 : (y + 4 / γ) * (24 / (θ * y) ^ 3) =
      24 / θ ^ 3 * ((1 / y) ^ 2 + 4 * (1 / γ) * (1 / y) ^ 3) := by
    field_simp
  have h4 : 1 / y * γ ≤ γ / c * γ := mul_le_mul_of_nonneg_right h2 hγ.le
  have hgc : (1 / y) ^ 2 ≤ (γ / c) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have hgc3 : (1 / y) ^ 3 ≤ (γ / c) ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
  calc (y + 4 / γ) * Real.exp (-(Real.exp (θ * y) / 4))
      ≤ (y + 4 / γ) * (24 / (θ * y) ^ 3) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 24 / θ ^ 3 * ((1 / y) ^ 2 + 4 * (1 / γ) * (1 / y) ^ 3) := h3
    _ ≤ 24 / θ ^ 3 * ((γ / c) ^ 2 + 4 * (1 / γ) * (γ / c) ^ 3) := by
        gcongr
    _ = 24 / θ ^ 3 * (1 / c ^ 2 + 4 / c ^ 3) * γ ^ 2 := by field_simp

/-- Hölder with exponents `p/(1-γ)`, `p/(2γ)` and `(weighted)` for one pole. -/
theorem pole_term_le {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) {V : Plane → ℝ} (hVm : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) {Ω : Set Plane} (_hΩ : MeasurableSet Ω) {A : ℝ}
    (hA : ∫⁻ x in Ω, ENNReal.ofReal (V x ^ Exps.p γ) ≤ ENNReal.ofReal A)
    {s u Cw : ℝ} (hs : 1 ≤ s) {X : Plane} {f : Plane → ℝ} (hfm : Measurable f)
    (hw : (∫⁻ x, (ENNReal.ofReal (Real.exp (-(s * ‖x - X‖) / 8)) * freePot u f x) ^ Exps.Q γ) ^
          (1 / Exps.Q γ) ≤ ENNReal.ofReal (Cw * s ^ (-(2 / Exps.Q γ))) * freePot u f X) :
    ∫⁻ x in Ω, ENNReal.ofReal (V x ^ (1 - γ)) *
        (ENNReal.ofReal (Real.exp (-(s * ‖x - X‖) / 8)) * freePot u f x) ^ 2 ≤
      ENNReal.ofReal (max 1 A) * ENNReal.ofReal (Cw * s ^ (-(2 / Exps.Q γ))) ^ 2 *
        freePot u f X ^ 2 := by
  have hp := Exps.p_pos hγ
  have hQ := Exps.Q_pos hγ
  set P := Exps.p γ / (1 - γ) with hPdef
  set P' := Exps.p γ / (2 * γ) with hP'def
  have h1γ : 0 < 1 - γ := by linarith
  have hPP : P.HolderConjugate P' := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [hPdef, lt_div_iff₀ h1γ]; simp only [Exps.p]; linarith
    · rw [hPdef, hP'def, inv_div, inv_div, div_add_div _ _ hp.ne' hp.ne', div_eq_one_iff_eq
        (by positivity)]
      simp only [Exps.p]; ring
  have hPpos : 0 < P := by positivity
  have hP'pos : 0 < P' := by positivity
  set w : Plane → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (Real.exp (-(s * ‖x - X‖) / 8)) * freePot u f x with hwdef
  have hwm : Measurable w := (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (((measurable_const.mul (measurable_id.sub measurable_const).norm).neg).div_const _))).mul
    (measurable_freePot u hfm)
  have hHold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Ω) hPP
    (f := fun x => ENNReal.ofReal (V x ^ (1 - γ))) (g := fun x => w x ^ 2)
    (ENNReal.measurable_ofReal.comp (hVm.pow_const _)).aemeasurable
    (hwm.pow_const 2).aemeasurable
  refine hHold.trans ?_
  -- the potential factor
  have hf1 : (∫⁻ x in Ω, ENNReal.ofReal (V x ^ (1 - γ)) ^ P) ^ (1 / P) ≤ ENNReal.ofReal (max 1 A) := by
    have heq : ∀ x, ENNReal.ofReal (V x ^ (1 - γ)) ^ P = ENNReal.ofReal (V x ^ Exps.p γ) := fun x => by
      rw [ENNReal.ofReal_rpow_of_nonneg (rpow_nonneg (hV0 x) _) hPpos.le, ← rpow_mul (hV0 x),
        hPdef, mul_div_cancel₀ _ h1γ.ne']
    simp_rw [heq]
    have hle : ∫⁻ x in Ω, ENNReal.ofReal (V x ^ Exps.p γ) ≤ ENNReal.ofReal (max 1 A) :=
      hA.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    have h1P : 1 / P ≤ 1 := by
      rw [div_le_one hPpos, hPdef, le_div_iff₀ h1γ]; simp only [Exps.p]; linarith
    calc (∫⁻ x in Ω, ENNReal.ofReal (V x ^ Exps.p γ)) ^ (1 / P)
        ≤ ENNReal.ofReal (max 1 A) ^ (1 / P) := ENNReal.rpow_le_rpow hle (by positivity)
      _ ≤ ENNReal.ofReal (max 1 A) ^ (1 : ℝ) := by
          refine ENNReal.rpow_le_rpow_of_exponent_le ?_ h1P
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
      _ = _ := ENNReal.rpow_one _
  -- the field factor
  have hf2 : (∫⁻ x in Ω, (w x ^ 2) ^ P') ^ (1 / P') ≤
      (ENNReal.ofReal (Cw * s ^ (-(2 / Exps.Q γ))) * freePot u f X) ^ 2 := by
    have h2P : 2 * P' = Exps.Q γ := by
      rw [hP'def]; simp only [Exps.p, Exps.Q]; field_simp
    have heq : ∀ x, (w x ^ 2) ^ P' = w x ^ Exps.Q γ := fun x => by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; push_cast; rw [h2P]
    simp_rw [heq]
    have hrestr : ∫⁻ x in Ω, w x ^ Exps.Q γ ≤ ∫⁻ x, w x ^ Exps.Q γ := setLIntegral_le_lintegral _ _
    have h1P' : 1 / P' = 2 * (1 / Exps.Q γ) := by
      rw [← h2P]; field_simp
    calc (∫⁻ x in Ω, w x ^ Exps.Q γ) ^ (1 / P')
        ≤ (∫⁻ x, w x ^ Exps.Q γ) ^ (1 / P') := ENNReal.rpow_le_rpow hrestr (by positivity)
      _ = ((∫⁻ x, w x ^ Exps.Q γ) ^ (1 / Exps.Q γ)) ^ 2 := by
          rw [h1P', mul_comm, ENNReal.rpow_mul]; norm_cast
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hw 2
  calc (∫⁻ x in Ω, ENNReal.ofReal (V x ^ (1 - γ)) ^ P) ^ (1 / P) *
        (∫⁻ x in Ω, (w x ^ 2) ^ P') ^ (1 / P')
      ≤ ENNReal.ofReal (max 1 A) *
          (ENNReal.ofReal (Cw * s ^ (-(2 / Exps.Q γ))) * freePot u f X) ^ 2 :=
        mul_le_mul' hf1 hf2
    _ = _ := by rw [mul_pow, mul_assoc]

end Budget

set_option maxHeartbeats 1000000 in
theorem retained_loss (F : FinalStage T) : ∃ ε : ℕ → ℝ, IsO1 ε ∧ (∀ n, 0 ≤ ε n) ∧
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ P ∈ shallowWindow (T.γ n) (F.h n), ∀ f : Plane → ℝ,
      Measurable f → (∀ x, 0 ≤ f x) → (∀ l, freePot P f (F.X n l) ≠ ⊤) →
      ∫⁻ x in F.Ω n, ENNReal.ofReal (F.V' n x ^ (1 - T.γ n) * F.Df n x) * freePot P f x ^ 2 ≤
        ENNReal.ofReal (ε n * ∑ l, (freePot P f (F.X n l)).toReal ^ 2 /
          Real.log (F.s n l / P)) := by
  obtain ⟨CR, hR⟩ := F.retainF
  obtain ⟨θ, hθ, hclear⟩ := F.clearance
  obtain ⟨cd, hcd, hdeep⟩ := F.deep
  obtain ⟨Cw, γw, hCw, hγw, hweight⟩ := weighted_pole_bound (cd / 2) (by positivity)
  obtain ⟨cL, hcL, hL1low⟩ := L1_lower
  have hprice := F.exterior_price 1 one_pos
  have hj1 : 1 ≤ j := by have := F.m_add_q; have := F.one_le_q; omega
  set N : ℝ := (F.npole : ℝ) with hN
  set A : ℝ := (j + 1) / cL with hA
  set Kc0 : ℝ := F.m * CR ^ 2 * N * |CR| with hKc0
  set Kc : ℝ := Kc0 * max 1 A * Cw ^ 2 with hKc
  have hKc0nn : 0 ≤ Kc0 := by positivity
  have hKcnn : 0 ≤ Kc := by positivity
  set K2 : ℝ := Kc * (24 / θ ^ 3 * (1 / cd ^ 2 + 4 / cd ^ 3)) with hK2
  have hK2nn : 0 ≤ K2 := by positivity
  refine ⟨fun n => K2 * T.γ n ^ 2, ?_, fun n => by positivity, ?_⟩
  · have := (tendsto_const_nhds (x := K2)).mul (T.γ_lim.pow 2)
    simpa [IsO1] using this
  have hsmall : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ min (1 / 2) γw :=
    T.γ_lim.eventually (ge_mem_nhds (lt_min (by norm_num) hγw))
  filter_upwards [hR, hclear, hdeep, hprice, hsmall, Budget.eventually_log_inv_h_le F] with
    n hRn hcln hdeepn hpricen hγn hlogh
  intro P hP f hfm hf0 hfX
  have hmq := F.m_add_q
  have hq1 := F.one_le_q
  set γ := T.γ n with hγdef
  have hγ := T.γ_pos n
  have hγ1 : γ ≤ 1 / 2 := hγn.trans (min_le_left _ _)
  have hγw' : γ ≤ γw := hγn.trans (min_le_right _ _)
  set s0 := T.k n (F.m + 1) with hs0def
  have hs0 : 0 < s0 := Budget.k_pos F n
  have hVadm := (T.opt n).admissible
  set V' := F.V' n with hV'def
  have hV'0 : ∀ x, 0 ≤ V' x := Budget.V'_nonneg F n
  have hV'm : Measurable V' := by
    rw [hV'def, F.V'_eq n]; exact Budget.measurable_rescale' hVadm.1 s0
  have hV'p : MemLp V' (ENNReal.ofReal (1 + γ)) := by
    rw [hV'def, F.V'_eq n]; exact Budget.memLp_rescale hVadm.2.2.1 hVadm.1 hs0
  have hV'int : Integrable fun x => V' x ^ Exps.p γ := by
    have h := hV'p.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (hV'0 x),
      ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ 1 + γ)]
    rfl
  -- the exterior price
  have hLt : L j γ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top j) (L_one_ne_top hγ))
      (L_le_mul j hγ)
  set Lr := (L j γ).toReal with hLr
  have hL1lo : cL / γ ≤ L1 γ := hL1low γ hγ (by linarith)
  have hL1le : L1 γ ≤ Lr := ENNReal.toReal_mono hLt (Budget.L_one_le hj1)
  have hpot : potInt γ V' (F.Ω n) ≤ A := by
    have hsum : ∑ i ∈ Finset.Ioc F.m j, (T.k n i / T.k n (F.m + 1)) ^ Exps.r γ ≤ j := by
      calc _ ≤ ∑ i ∈ Finset.Ioc F.m j, (1 : ℝ) := Finset.sum_le_sum fun i hi => by
            simp only [Finset.mem_Ioc] at hi
            refine rpow_le_one (div_nonneg (Budget.momentum_nonneg _ _) hs0.le) ?_
              (Exps.r_pos hγ).le
            rw [div_le_one hs0]
            exact Budget.momentum_anti hγ hVadm (by omega) (by omega)
        _ ≤ j := by simp
    have h1 : Lr * potInt γ V' (F.Ω n) ≤ j + 1 := by have := hpricen; linarith
    have h2 : 0 ≤ potInt γ V' (F.Ω n) :=
      setIntegral_nonneg (F.Ω_meas n) fun x _ => rpow_nonneg (hV'0 x) _
    have h3 : cL / γ * potInt γ V' (F.Ω n) ≤ j + 1 :=
      le_trans (mul_le_mul_of_nonneg_right (hL1lo.trans hL1le) h2) h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hγ] at h3
    rw [hA, le_div_iff₀ hcL]
    nlinarith
  have hAlint : ∫⁻ x in F.Ω n, ENNReal.ofReal (V' x ^ Exps.p γ) ≤ ENNReal.ofReal A := by
    rw [← ofReal_integral_eq_lintegral_ofReal hV'int.integrableOn
      (Eventually.of_forall fun x => rpow_nonneg (hV'0 x) _)]
    exact ENNReal.ofReal_le_ofReal hpot
  -- the window and the depths
  have hh : 0 < F.h n := div_pos (Budget.momentum_pos hγ (T.opt n) hj1 le_rfl) hs0
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP.1
  have hlogP : -Real.log P ≤ 4 / γ := by
    have hlo : 0 < F.h n ^ 2 * Real.exp (-(γ ^ (-(1 / 2 : ℝ)))) / 2 := by positivity
    have h1 := Real.log_le_log hlo hP.1
    rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp] at h1
    have h2 : -Real.log (F.h n) ≤ 1 / γ := by
      have := hlogh; rw [one_div (F.h n), Real.log_inv] at this; exact this
    have h3 : γ ^ (-(1 / 2 : ℝ)) ≤ 1 / γ := by
      rw [rpow_neg hγ.le, ← one_div]
      refine one_div_le_one_div_of_le hγ ?_
      calc γ = γ ^ (1 : ℝ) := (rpow_one γ).symm
        _ ≤ γ ^ (1 / 2 : ℝ) := rpow_le_rpow_of_exponent_ge hγ (by linarith) (by norm_num)
    have h4 : Real.log 2 ≤ 1 / γ := by
      have : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9; linarith
      have : 1 ≤ 1 / γ := by rw [le_div_iff₀ hγ]; linarith
      linarith
    have h5 : (2 : ℝ) * (1 / γ) + 1 / γ + 1 / γ = 4 / γ := by ring
    push_cast at h1
    linarith
  have hwin : ∀ l, cd / γ ≤ Real.log (F.s n l) := by
    intro l
    have h1 := hdeepn l P hP
    rw [Real.log_div (F.s_pos n l).ne' hP0.ne'] at h1
    -- `log P` may be positive; use the upper end of the window instead
    have hhi := hdeepn l (2 * (F.h n)⁻¹ * Real.exp (γ ^ (-(1 / 2 : ℝ)))) ⟨hP.1.trans hP.2, le_rfl⟩
    have hh1 : F.h n ≤ 1 := by
      unfold FinalStage.h; rw [div_le_one hs0]
      exact Budget.momentum_anti hγ hVadm (by omega) (by omega)
    have hhi1 : 1 ≤ 2 * (F.h n)⁻¹ * Real.exp (γ ^ (-(1 / 2 : ℝ))) := by
      have : 1 ≤ (F.h n)⁻¹ := one_le_inv_iff₀.2 ⟨hh, hh1⟩
      have : 1 ≤ Real.exp (γ ^ (-(1 / 2 : ℝ))) := Real.one_le_exp (rpow_nonneg hγ.le _)
      nlinarith
    rw [Real.log_div (F.s_pos n l).ne' (by linarith)] at hhi
    have : 0 ≤ Real.log (2 * (F.h n)⁻¹ * Real.exp (γ ^ (-(1 / 2 : ℝ)))) := Real.log_nonneg hhi1
    linarith
  have hs1 : ∀ l, 1 ≤ F.s n l := fun l => by
    by_contra hlt
    push Not at hlt
    have h1 := Real.log_nonpos (F.s_pos n l).le hlt.le
    have h2 := hwin l
    have h3 : 0 < cd / γ := div_pos hcd hγ
    linarith
  have hTpos : ∀ l, 0 < Real.log (F.s n l / P) := fun l =>
    lt_of_lt_of_le (div_pos hcd hγ) (hdeepn l P hP)
  have hTle : ∀ l, Real.log (F.s n l / P) ≤ Real.log (F.s n l) + 4 / γ := fun l => by
    rw [Real.log_div (F.s_pos n l).ne' hP0.ne']; linarith
  set η : Fin F.npole → ℝ := fun l => Real.exp (-(Real.exp (θ * Real.log (F.s n l)) / 4)) with hη
  have hη0 : ∀ l, 0 ≤ η l := fun l => (Real.exp_pos _).le
  have hQle : cd / 2 * Exps.Q γ ≤ cd / γ := by
    have : Exps.Q γ ≤ 2 / γ := by
      simp only [Exps.Q]; rw [div_le_div_iff_of_pos_right hγ]; linarith
    calc cd / 2 * Exps.Q γ ≤ cd / 2 * (2 / γ) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = cd / γ := by field_simp
  have hwl := fun l => hweight γ hγ hγw' (F.s n l) P (F.s_pos n l) hP0
    (hQle.trans (hdeepn l P hP)) (F.X n l) f hfm hf0
  set w : Fin F.npole → Plane → ℝ := fun l x => Real.exp (-(F.s n l * ‖x - F.X n l‖) / 8) with hw
  -- the retained density near the poles
  have hDf : ∀ᵐ x ∂(volume.restrict (F.Ω n)), F.Df n x ≤
      Kc0 * ∑ l, F.s n l ^ (2 * γ) * η l * w l x ^ 2 := by
    rw [ae_restrict_iff' (F.Ω_meas n)]
    have hall : ∀ᵐ x ∂volume, ∀ i : Fin (T.el n).M, (i : ℕ) < F.m → x ∈ F.Ω n →
        |T.k n (F.m + 1) ^ (-T.γ n) * elField (T.el n) i ((T.k n (F.m + 1))⁻¹ • x)| ≤
          CR * ((T.el n).κ i / T.k n (F.m + 1)) ^ T.γ n *
            ∑ l ∈ Finset.univ.filter (fun l => F.s n l ≤ (T.el n).κ i / T.k n (F.m + 1) ∧
              ((T.el n).κ i / T.k n (F.m + 1)) ^ Exps.r (T.γ n) ≤ CR * F.s n l ^ Exps.r (T.γ n)),
              Real.exp (-((T.el n).κ i / T.k n (F.m + 1)) * ‖x - F.X n l‖ / 4) := by
      rw [ae_all_iff]; intro i
      by_cases hi : (i : ℕ) < F.m
      · filter_upwards [hRn i hi] with x hx _ hxΩ
        exact hx hxΩ
      · exact Eventually.of_forall fun x h => absurd h hi
    filter_upwards [hall] with x hx hxΩ
    set G := CR ^ 2 * N * |CR| * ∑ l, F.s n l ^ (2 * γ) * η l * w l x ^ 2 with hG
    have hGi : ∀ i : Fin (T.el n).M, (i : ℕ) < F.m → F.field n i x ^ 2 ≤ G := by
      intro i hi
      set κ := (T.el n).κ i / s0 with hκdef
      have hκ1 : 1 ≤ κ := by
        rw [hκdef, le_div_iff₀ hs0, one_mul, (T.el n).κ_eq i (by omega)]
        exact Budget.momentum_anti hγ hVadm (by omega) (by omega)
      set Sset := Finset.univ.filter (fun l => F.s n l ≤ κ ∧
        κ ^ Exps.r γ ≤ CR * F.s n l ^ Exps.r γ) with hSset
      have hb := hx i hi hxΩ
      have hsq : F.field n i x ^ 2 ≤
          (CR * κ ^ γ * ∑ l ∈ Sset, Real.exp (-κ * ‖x - F.X n l‖ / 4)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      have hcs := sq_sum_le_card_mul_sum_sq (s := Sset)
        (f := fun l => Real.exp (-κ * ‖x - F.X n l‖ / 4))
      have hcard : (Sset.card : ℝ) ≤ N := by
        rw [hN]; exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      have hκγ : (κ ^ γ) ^ 2 = κ ^ (2 * γ) := by
        rw [← rpow_natCast, ← rpow_mul (by linarith)]; ring_nf
      have hterm : ∀ l ∈ Sset, κ ^ (2 * γ) * Real.exp (-κ * ‖x - F.X n l‖ / 4) ^ 2 ≤
          |CR| * (F.s n l ^ (2 * γ) * η l * w l x ^ 2) := by
        intro l hl
        simp only [hSset, Finset.mem_filter, Finset.mem_univ, true_and] at hl
        set d := ‖x - F.X n l‖
        have hd0 : 0 ≤ d := norm_nonneg _
        have hcl := hcln l x hxΩ
        have hfar : Real.exp (θ * Real.log (F.s n l)) ≤ κ * d :=
          hcl.trans (mul_le_mul_of_nonneg_right hl.1 hd0)
        have hsd : F.s n l * d ≤ κ * d := mul_le_mul_of_nonneg_right hl.1 hd0
        have hk : κ ^ (2 * γ) ≤ |CR| * F.s n l ^ (2 * γ) := by
          have := hl.2; simp only [Exps.r] at this
          exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
            (rpow_nonneg (F.s_pos n l).le _))
        have he : Real.exp (-κ * d / 4) ^ 2 ≤ η l * w l x ^ 2 := by
          simp only [hη, hw]
          rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)
        calc κ ^ (2 * γ) * Real.exp (-κ * d / 4) ^ 2
            ≤ (|CR| * F.s n l ^ (2 * γ)) * (η l * w l x ^ 2) :=
              mul_le_mul hk he (sq_nonneg _)
                (mul_nonneg (abs_nonneg _) (rpow_nonneg (F.s_pos n l).le _))
          _ = _ := by ring
      calc F.field n i x ^ 2
          ≤ (CR * κ ^ γ * ∑ l ∈ Sset, Real.exp (-κ * ‖x - F.X n l‖ / 4)) ^ 2 := hsq
        _ = CR ^ 2 * (κ ^ (2 * γ) * (∑ l ∈ Sset, Real.exp (-κ * ‖x - F.X n l‖ / 4)) ^ 2) := by
            rw [mul_pow, mul_pow, hκγ]; ring
        _ ≤ CR ^ 2 * (κ ^ (2 * γ) * (N * ∑ l ∈ Sset,
              Real.exp (-κ * ‖x - F.X n l‖ / 4) ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcs.trans ?_)
              (rpow_nonneg (by linarith) _)) (sq_nonneg _)
            exact mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = CR ^ 2 * N * ∑ l ∈ Sset, κ ^ (2 * γ) * Real.exp (-κ * ‖x - F.X n l‖ / 4) ^ 2 := by
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ => by ring
        _ ≤ CR ^ 2 * N * ∑ l ∈ Sset, |CR| * (F.s n l ^ (2 * γ) * η l * w l x ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
        _ ≤ CR ^ 2 * N * ∑ l, |CR| * (F.s n l ^ (2 * γ) * η l * w l x ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun l _ _ => ?_) (by positivity)
            have := rpow_nonneg (F.s_pos n l).le (2 * γ)
            have := hη0 l
            positivity
        _ = G := by rw [hG, ← Finset.mul_sum]; ring
    have hmM : F.m ≤ (T.el n).M := by have := (T.el n).j_le_M; omega
    unfold FinalStage.Df
    calc ∑ i : Fin (T.el n).M, (if (i : ℕ) < F.m then F.field n i x ^ 2 else 0)
        ≤ ∑ i : Fin (T.el n).M, (if (i : ℕ) < F.m then G else 0) := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs with hi
          · exact hGi i hi
          · exact le_rfl
      _ = F.m * G := by
          rw [← Budget.sum_castLE hmM (fun _ => G)]
          simp
      _ = Kc0 * ∑ l, F.s n l ^ (2 * γ) * η l * w l x ^ 2 := by rw [hG, hKc0]; ring
  -- integrate pole by pole
  set Ψ := freePot P f with hΨ
  have hwm : ∀ l, Measurable (w l) := fun l => Real.measurable_exp.comp
    (((measurable_const.mul (measurable_id.sub measurable_const).norm).neg).div_const _)
  have hc : ∀ l, 0 ≤ Kc0 * (F.s n l ^ (2 * γ) * η l) := fun l =>
    mul_nonneg hKc0nn (mul_nonneg (rpow_nonneg (F.s_pos n l).le _) (hη0 l))
  have hpt : ∀ᵐ x ∂(volume.restrict (F.Ω n)),
      ENNReal.ofReal (V' x ^ (1 - γ) * F.Df n x) * Ψ x ^ 2 ≤
        ∑ l, ENNReal.ofReal (Kc0 * (F.s n l ^ (2 * γ) * η l)) *
          (ENNReal.ofReal (V' x ^ (1 - γ)) * (ENNReal.ofReal (w l x) * Ψ x) ^ 2) := by
    filter_upwards [hDf] with x hx
    have hV1 : 0 ≤ V' x ^ (1 - γ) := rpow_nonneg (hV'0 x) _
    calc ENNReal.ofReal (V' x ^ (1 - γ) * F.Df n x) * Ψ x ^ 2
        ≤ ENNReal.ofReal (V' x ^ (1 - γ) * (Kc0 * ∑ l, F.s n l ^ (2 * γ) * η l * w l x ^ 2)) *
            Ψ x ^ 2 := by
          gcongr
      _ = _ := by
          rw [Finset.mul_sum, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun l _ => mul_nonneg hV1
            (by rw [show Kc0 * (F.s n l ^ (2 * γ) * η l * w l x ^ 2) =
              (Kc0 * (F.s n l ^ (2 * γ) * η l)) * w l x ^ 2 by ring]
                exact mul_nonneg (hc l) (sq_nonneg _)), Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [show V' x ^ (1 - γ) * (Kc0 * (F.s n l ^ (2 * γ) * η l * w l x ^ 2)) =
              (Kc0 * (F.s n l ^ (2 * γ) * η l)) * (V' x ^ (1 - γ) * w l x ^ 2) by ring,
            ENNReal.ofReal_mul (hc l), ENNReal.ofReal_mul hV1,
            ENNReal.ofReal_pow (Real.exp_pos _).le]
          ring
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_finsetSum (μ := volume.restrict (F.Ω n)) Finset.univ
    (f := fun l x => ENNReal.ofReal (Kc0 * (F.s n l ^ (2 * γ) *
    η l)) * (ENNReal.ofReal (V' x ^ (1 - γ)) * (ENNReal.ofReal (w l x) * Ψ x) ^ 2)) fun l _ =>
    measurable_const.mul ((ENNReal.measurable_ofReal.comp (hV'm.pow_const _)).mul
      (((ENNReal.measurable_ofReal.comp (hwm l)).mul (measurable_freePot P hfm)).pow_const 2))]
  have hterm : ∀ l, ∫⁻ x in F.Ω n, ENNReal.ofReal (Kc0 * (F.s n l ^ (2 * γ) * η l)) *
      (ENNReal.ofReal (V' x ^ (1 - γ)) * (ENNReal.ofReal (w l x) * Ψ x) ^ 2) ≤
      ENNReal.ofReal (K2 * γ ^ 2 * ((Ψ (F.X n l)).toReal ^ 2 / Real.log (F.s n l / P))) := by
    intro l
    rw [lintegral_const_mul (μ := volume.restrict (F.Ω n)) (f := fun x =>
      ENNReal.ofReal (V' x ^ (1 - γ)) * (ENNReal.ofReal (w l x) * Ψ x) ^ 2) _
      ((ENNReal.measurable_ofReal.comp (hV'm.pow_const _)).mul
      (((ENNReal.measurable_ofReal.comp (hwm l)).mul (measurable_freePot P hfm)).pow_const 2))]
    have hpole := Budget.pole_term_le hγ (by linarith) hV'm hV'0 (F.Ω_meas n) hAlint (hs1 l) hfm
      (hwl l)
    refine (mul_le_mul_of_nonneg_left hpole (by positivity)).trans ?_
    set ψl := (Ψ (F.X n l)).toReal with hψl
    have hψeq : freePot P f (F.X n l) = ENNReal.ofReal ψl := (ENNReal.ofReal_toReal (hfX l)).symm
    have hCs : 0 ≤ Cw * F.s n l ^ (-(2 / Exps.Q γ)) :=
      mul_nonneg hCw.le (rpow_nonneg (F.s_pos n l).le _)
    have hmax0 : (0 : ℝ) ≤ max 1 A := le_max_of_le_left zero_le_one
    rw [hψeq, ← ENNReal.ofReal_pow hCs, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul hmax0, ← ENNReal.ofReal_mul (mul_nonneg hmax0 (sq_nonneg _)),
      ← ENNReal.ofReal_mul (hc l)]
    refine ENNReal.ofReal_le_ofReal ?_
    -- the real inequality
    have hsl := hs1 l
    have hexp : F.s n l ^ (2 * γ) * (F.s n l ^ (-(2 / Exps.Q γ))) ^ 2 ≤ 1 := by
      rw [← rpow_natCast, ← rpow_mul (F.s_pos n l).le, ← rpow_add (F.s_pos n l)]
      refine rpow_le_one_of_one_le_of_nonpos hsl ?_
      have : 2 / Exps.Q γ = 2 * γ / (1 + γ) := by simp only [Exps.Q]; field_simp
      rw [this]
      have : 2 * γ ≤ 2 * γ / (1 + γ) * 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; nlinarith
      push_cast; linarith
    have hT := hTpos l
    have hdec := Budget.loss_decay hθ hcd hγ (hwin l)
    have hηT : η l * Real.log (F.s n l / P) ≤ 24 / θ ^ 3 * (1 / cd ^ 2 + 4 / cd ^ 3) * γ ^ 2 :=
      (mul_le_mul_of_nonneg_left (hTle l) (hη0 l)).trans (by rw [mul_comm]; exact hdec)
    have hmax : 0 ≤ max 1 A := le_max_of_le_left zero_le_one
    calc Kc0 * (F.s n l ^ (2 * γ) * η l) * (max 1 A * (Cw * F.s n l ^ (-(2 / Exps.Q γ))) ^ 2 *
          ψl ^ 2)
        = Kc0 * max 1 A * Cw ^ 2 * η l * ψl ^ 2 *
            (F.s n l ^ (2 * γ) * (F.s n l ^ (-(2 / Exps.Q γ))) ^ 2) := by ring
      _ ≤ Kc0 * max 1 A * Cw ^ 2 * η l * ψl ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hexp (by have := hη0 l; positivity)
      _ = Kc * (η l * Real.log (F.s n l / P)) * (ψl ^ 2 / Real.log (F.s n l / P)) := by
          rw [hKc]; field_simp
      _ ≤ Kc * (24 / θ ^ 3 * (1 / cd ^ 2 + 4 / cd ^ 3) * γ ^ 2) *
            (ψl ^ 2 / Real.log (F.s n l / P)) := by
          gcongr
      _ = K2 * γ ^ 2 * (ψl ^ 2 / Real.log (F.s n l / P)) := by rw [hK2]; ring
  refine (Finset.sum_le_sum fun l _ => hterm l).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg fun l _ => by
    have := hTpos l; positivity, Finset.mul_sum]

end LTFixedRank
