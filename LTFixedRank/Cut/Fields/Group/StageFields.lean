import LTFixedRank.Cut.Fields.Group.FieldSup
import LTFixedRank.Cut.NextExterior.Window
import LTFixedRank.Spectral.BSKernel

/-!
# The fields of a group on the exterior of the stage

For the levels `a ≤ i + 1 ≤ b` of a group without zero gap, eventually along `𝔘`: the momenta
lie in one window `k_a e^{-C_w/γ} ≤ κ_i ≤ k_a`, the fields satisfy the screened inequality on `Ω`,
and `|F_i| ≤ C κ_i^γ` on `Ω`.
-/

open MeasureTheory Filter Topology Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j}

theorem noEigenAt_of_background {W : Plane → ℝ} {a : ℕ} (ha : 1 ≤ a) {u : ℝ} (hu : 0 < u)
    (h0 : kSq W a = 0) (h1 : 2 ≤ a → ENNReal.ofReal (4 * u ^ 2) ≤ kSq W (a - 1)) :
    NoEigenAt W u := by
  intro m hm heq
  have hu2 : 0 < u ^ 2 := by positivity
  rcases le_or_gt a m with ham | ham
  · have : kSq W m = 0 := le_antisymm (h0 ▸ kSq_antitone W ham) bot_le
    rw [this] at heq
    exact (ENNReal.ofReal_pos.2 hu2).ne' heq.symm
  · have h2 : 2 ≤ a := by omega
    have h3 : kSq W (a - 1) ≤ kSq W m := kSq_antitone W (by omega)
    have h4 := ((h1 h2).trans h3).trans_eq heq
    rw [ENNReal.ofReal_le_ofReal_iff hu2.le] at h4
    linarith

theorem stage_fields (hj : 2 ≤ j) (S : GroupStage T) {b : ℕ} (hbj : b ≤ j)
    (hmin : ∀ b', S.a ≤ b' → b' < b → ¬ T.ZeroGap b') :
    ∃ Cw : ℝ, 0 ≤ Cw ∧ ∃ Cs : ℝ, 0 < Cs ∧ ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ 1 ∧
      ∀ i : Fin (T.el n).M, S.a ≤ (i : ℕ) + 1 → (i : ℕ) + 1 ≤ b →
        (T.el n).κ i = T.k n ((i : ℕ) + 1) ∧
        T.k n S.a * exp (-(Cw / T.γ n)) ≤ (T.el n).κ i ∧ (T.el n).κ i ≤ T.k n S.a ∧
        (∀ᵐ x ∂volume, x ∈ S.Ω n → ENNReal.ofReal |elField (T.el n) i x| ≤
          ∫⁻ y in S.Ω n, ENNReal.ofReal (freeKernel ((T.el n).κ i) (x - y) * T.V n y *
            |elField (T.el n) i y|)) ∧
        ∀ᵐ x ∂volume, x ∈ S.Ω n → |elField (T.el n) i x| ≤ Cs * (T.el n).κ i ^ T.γ n := by
  obtain ⟨Cw0, hwin⟩ := window_of_no_zeroGap hj S.one_le_a hbj hmin
  set Cw := max Cw0 0
  obtain ⟨c, Cscr, hc, hscreen⟩ := S.screen
  obtain ⟨cL, hcL, hL⟩ := L1_lower
  obtain ⟨C₁, hC₁, hsup⟩ := elField_sq_le_of_screened
  set K := max 1 (((j : ℝ) + 1) / cL)
  obtain ⟨Cs, hCs, harith⟩ := sup_arith hC₁ (le_max_left 1 (((j : ℝ) + 1) / cL))
    (le_max_right Cw0 0)
  refine ⟨Cw, le_max_right _ _, Cs, hCs, ?_⟩
  filter_upwards [hwin, hscreen Cw0, S.background Cw0, S.exterior_price 1 one_pos,
    eventually_γ_le_one T] with n hwn hsn hbn hpn hγ1
  refine ⟨hγ1, fun i hai hib => ?_⟩
  have hγ := T.γ_pos n
  have hj1 : 1 ≤ j := by omega
  have hκeq : (T.el n).κ i = T.k n ((i : ℕ) + 1) := (T.el n).κ_eq i (by omega)
  have hκ : 0 < (T.el n).κ i := (T.el n).κ_pos i
  have hmem := hwn ((i : ℕ) + 1) (Finset.mem_Icc.2 ⟨hai, hib⟩)
  rw [← hκeq] at hmem
  have hka : 0 < T.k n S.a := stepK_pos T hj1 n S.one_le_a S.a_le_j
  have hlow : T.k n S.a * exp (-(Cw / T.γ n)) ≤ (T.el n).κ i := by
    refine le_trans ?_ hmem.1
    gcongr
    exact le_max_left _ _
  have hup : (T.el n).κ i ≤ T.k n S.a := by
    rw [hκeq]; exact stepK_antitone T n S.one_le_a hai
  have hgap : NoEigenAt ((S.Ω n)ᶜ.indicator (T.opt n).V) ((T.el n).κ i) :=
    noEigenAt_of_background S.one_le_a hκ hbn.1 (fun h2 => hbn.2 _ hmem h2)
  have hscr : ∀ᵐ p ∂(volume.prod volume), p.1 ∈ S.Ω n → p.2 ∈ S.Ω n →
      0 ≤ resolventKernel ((S.Ω n)ᶜ.indicator (T.opt n).V) ((T.el n).κ i) p.1 p.2 ∧
      2 * π * resolventKernel ((S.Ω n)ᶜ.indicator (T.opt n).V) ((T.el n).κ i) p.1 p.2 ≤
        besselK0 ((T.el n).κ i * ‖p.1 - p.2‖) := by
    filter_upwards [hsn _ hmem] with p hp h1 h2
    obtain ⟨hlo, hhi, -, -⟩ := hp h1 h2
    refine ⟨?_, hhi⟩
    have : 0 ≤ c * besselK0 ((T.el n).κ i * ‖p.1 - p.2‖) :=
      mul_nonneg hc.le (besselK0_nonneg _)
    have h2π : 0 < 2 * π := by positivity
    exact (mul_nonneg_iff_of_pos_left h2π).1 (this.trans hlo)
  have hscreened := elField_screened hγ hj1 (T.opt n) (T.el n) i (S.Ω_meas n) hgap hscr
  refine ⟨hκeq, hlow, hup, hscreened, ?_⟩
  -- the price of the exterior
  set P := K * T.γ n * T.k n S.a ^ (2 * T.γ n)
  have hLj : cL / T.γ n ≤ (L j (T.γ n)).toReal := (hL _ hγ hγ1).trans (L1_le_L hγ hj1)
  have hint := (integrable_rpow_p_of_memLp hγ (T.opt n).admissible.2.1
    (T.opt n).admissible.2.2.1).integrableOn
    (s := S.Ω n)
  have hpot0 : 0 ≤ potInt (T.γ n) (T.V n) (S.Ω n) :=
    setIntegral_nonneg (S.Ω_meas n) fun y _ => Real.rpow_nonneg ((T.opt n).admissible.2.1 y) _
  have hsum : ∑ i ∈ Finset.Icc S.a j, T.k n i ^ Exps.r (T.γ n) + 1 * T.k n S.a ^ Exps.r (T.γ n) ≤
      ((j : ℝ) + 1) * T.k n S.a ^ (2 * T.γ n) := by
    have h1 : ∑ i ∈ Finset.Icc S.a j, T.k n i ^ Exps.r (T.γ n) ≤
        ∑ _i ∈ Finset.Icc S.a j, T.k n S.a ^ (2 * T.γ n) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm' := Finset.mem_Icc.1 hm
      exact Real.rpow_le_rpow (stepK_pos T hj1 n (by have := S.one_le_a; omega) hm'.2).le
        (stepK_antitone T n S.one_le_a hm'.1) (by simp [Exps.r]; linarith)
    have h2 : (Finset.Icc S.a j).card ≤ j := by
      rw [Nat.card_Icc]; have := S.one_le_a; omega
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h3 : ((Finset.Icc S.a j).card : ℝ) ≤ j := by exact_mod_cast h2
    have h4 : 0 ≤ T.k n S.a ^ (2 * T.γ n) := Real.rpow_nonneg hka.le _
    simp only [Exps.r] at h1 ⊢
    nlinarith
  have hpot : potInt (T.γ n) (T.V n) (S.Ω n) ≤ P := by
    have h1 : cL / T.γ n * potInt (T.γ n) (T.V n) (S.Ω n) ≤
        ((j : ℝ) + 1) * T.k n S.a ^ (2 * T.γ n) :=
      (mul_le_mul_of_nonneg_right hLj hpot0).trans (hpn.trans hsum)
    have h2 : potInt (T.γ n) (T.V n) (S.Ω n) ≤ ((j : ℝ) + 1) / cL * T.γ n *
        T.k n S.a ^ (2 * T.γ n) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hγ] at h1
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hcL]
      nlinarith
    refine h2.trans ?_
    simp only [P, K]
    gcongr
    exact le_max_right _ _
  have hP0 : 0 ≤ P := hpot0.trans hpot
  have hPl : ∫⁻ y in S.Ω n, ENNReal.ofReal ((T.opt n).V y) ^ (1 + T.γ n) ≤ ENNReal.ofReal P := by
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hpot)
    rw [potInt, OptSeq.V, ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun y => Real.rpow_nonneg ((T.opt n).admissible.2.1 y) _)]
    refine lintegral_congr fun y => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg ((T.opt n).admissible.2.1 y) (by linarith)]
    rfl
  filter_upwards [hsup hγ (T.opt n) (T.el n) i (S.Ω_meas n) hP0 hPl hscreened] with x hx hxΩ
  have h1 := (hx hxΩ).trans (harith (T.γ n) ((T.el n).κ i) (T.k n S.a) P hγ hγ1 hκ hka
    (by
      have := mul_le_mul_of_nonneg_right hlow (exp_pos (Cw / T.γ n)).le
      rwa [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at this)
    hP0 le_rfl)
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).1 h1

end LTFixedRank
