import LTFixedRank.Tree.Completions.MinMax
import LTFixedRank.Cut.NextExterior
import LTFixedRank.Spectral.BSBackground

/-!
# Removing the residual from a one-cell operator

Paper, Section 6.1, the paragraph before `(tinybudget)`. A separate root `b` of one cell `Y`
against the full background `W + Z₀` is compared with the root `p` of the same cell against `W`
alone, where `0 ≤ Z₀ ≤ δ`:

* `p ≤ b` and `b² ≤ p² + δ` (min–max, `kSq_le_kSq_add_bdd` and `kSq_add_bdd_le`);
* `p` lies in the shallow window once `h ≤ b ≤ 1` and `2δ ≤ h²`;
* the background inertia identity turns the crossing at index `m + 1` into the top eigenvalue
  condition `1 ≤ eig (√Y R_p^W √Y) 1`, because `W = W₀ + Z` has exactly `m` levels strictly
  above `p²` (`W₀` has `m` levels `≥ 4p²` and none beyond, `Z` is tiny);
* `b^{2γ} ≤ p^{2γ} + 2γδ/h²` (concavity of `x ↦ x^γ`).
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace LTFixedRank

/-- Tangent-line bound for `x ↦ x^γ`, `0 ≤ γ ≤ 1`. -/
theorem rpow_sub_rpow_le {a b γ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    b ^ γ - a ^ γ ≤ γ * a ^ (γ - 1) * (b - a) := by
  set s := (b - a) / a
  have hs : -1 ≤ s := by
    have : 0 ≤ s := div_nonneg (by linarith) ha.le
    linarith
  have hb : b = a * (1 + s) := by
    simp only [s]; field_simp; ring
  have h1 := rpow_one_add_le_one_add_mul_self hs hγ0 hγ1
  have hpos : 0 ≤ 1 + s := by linarith
  rw [hb, Real.mul_rpow ha.le hpos]
  have ha' : a ^ (γ - 1) = a ^ γ / a := by rw [Real.rpow_sub_one ha.ne']
  rw [ha']
  have hag : 0 ≤ a ^ γ := Real.rpow_nonneg ha.le γ
  have e : γ * (a ^ γ / a) * (a * (1 + s) - a) = a ^ γ * (γ * s) := by
    field_simp; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h1 hag]

theorem momentum_sq {V : Plane → ℝ} {i : ℕ} : momentum V i ^ 2 = (kSq V i).toReal := by
  rw [momentum, Real.sq_sqrt ENNReal.toReal_nonneg]

theorem momentum_rpow_two_mul {V : Plane → ℝ} {i : ℕ} (γ : ℝ) :
    momentum V i ^ (2 * γ) = (kSq V i).toReal ^ γ := by
  unfold momentum
  rw [Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt ENNReal.toReal_nonneg]

theorem admissible_add_of_admissible {γ : ℝ} {W Y : Plane → ℝ} (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hWp : MemLp W (ENNReal.ofReal (1 + γ))) (hY : Admissible γ Y) :
    Admissible γ (W + Y) := by
  obtain ⟨hYm, hY0, hYp, hYne⟩ := hY
  refine ⟨hWm.add hYm, fun x => add_nonneg (hW0 x) (hY0 x), hWp.add hYp, fun h => hYne ?_⟩
  filter_upwards [h] with x hx
  have := hW0 x; have := hY0 x
  simp only [Pi.add_apply, Pi.zero_apply] at hx ⊢
  linarith

/-- One cell against the background with and without the residual `Z₀`. -/
theorem oneCell_root {γ h δ c : ℝ} {m : ℕ} {W₀ Zb Y Z₀ : Plane → ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hW₀m : Measurable W₀) (hW₀0 : ∀ x, 0 ≤ W₀ x)
    (hZbm : Measurable Zb) (hZb0 : ∀ x, 0 ≤ Zb x)
    (hWp : MemLp (W₀ + Zb) (ENNReal.ofReal (1 + γ))) (hWi : Integrable (W₀ + Zb))
    (hY : Admissible γ Y)
    (hZ₀m : Measurable Z₀) (hZ₀0 : ∀ x, 0 ≤ Z₀ x) (hZ₀δ : ∀ x, Z₀ x ≤ δ)
    (hh0 : 0 < h) (hh1 : h ≤ 1) (hδh : 2 * δ ≤ h ^ 2)
    (hroot : h ≤ momentum (W₀ + Zb + Z₀ + Y) (m + 1) ∧ momentum (W₀ + Zb + Z₀ + Y) (m + 1) ≤ 1)
    (hbg0 : kSq W₀ (m + 1) = 0)
    (hbgm : ∀ u ∈ shallowWindow γ h, 1 ≤ m → ENNReal.ofReal (4 * u ^ 2) ≤ kSq W₀ m)
    (hsmall : ∀ u ∈ shallowWindow γ h, ∃ M : ℝ, (∀ᵐ x ∂volume, Zb x ≤ M) ∧
      (∫⁻ x, ENNReal.ofReal (Zb x)) + ENNReal.ofReal ((u ^ 2)⁻¹ * M) ≤
        ENNReal.ofReal (Real.exp (-Real.exp (c / γ)))) :
    momentum (W₀ + Zb + Y) (m + 1) ∈ shallowWindow γ h ∧
      1 ≤ eig (bsBg (W₀ + Zb) Y (momentum (W₀ + Zb + Y) (m + 1))) 1 ∧
      momentum (W₀ + Zb + Z₀ + Y) (m + 1) ^ Exps.r γ ≤
        momentum (W₀ + Zb + Y) (m + 1) ^ Exps.r γ + Exps.r γ * δ / h ^ 2 := by
  set W := W₀ + Zb with hWdef
  set p := momentum (W + Y) (m + 1) with hpdef
  set b := momentum (W + Z₀ + Y) (m + 1) with hbdef
  have hWm : Measurable W := hW₀m.add hZbm
  have hW0 : ∀ x, 0 ≤ W x := fun x => add_nonneg (hW₀0 x) (hZb0 x)
  have hWY := admissible_add_of_admissible hWm hW0 hWp hY
  have hδ0 : 0 ≤ δ := (hZ₀0 0).trans (hZ₀δ 0)
  have kfin : kSq (W + Y) (m + 1) ≠ ⊤ := kSq_ne_top hγ hWY (by omega)
  have hcomm : W + Z₀ + Y = (W + Y) + Z₀ := add_right_comm _ _ _
  have hup : kSq (W + Z₀ + Y) (m + 1) ≤ kSq (W + Y) (m + 1) + ENNReal.ofReal δ := by
    rw [hcomm]; exact kSq_add_bdd_le hZ₀m hZ₀0 hZ₀δ _
  have hlow : kSq (W + Y) (m + 1) ≤ kSq (W + Z₀ + Y) (m + 1) := by
    rw [hcomm]; exact kSq_le_kSq_add_bdd hZ₀m hZ₀0 hZ₀δ _
  have kfin' : kSq (W + Z₀ + Y) (m + 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨kfin, ENNReal.ofReal_ne_top⟩) hup
  set k := (kSq (W + Y) (m + 1)).toReal with hk
  set k' := (kSq (W + Z₀ + Y) (m + 1)).toReal with hk'
  have hkk' : k ≤ k' := ENNReal.toReal_mono kfin' hlow
  have hk'k : k' ≤ k + δ := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨kfin, ENNReal.ofReal_ne_top⟩) hup
    rwa [ENNReal.toReal_add kfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ0] at this
  have hp2 : p ^ 2 = k := momentum_sq
  have hb2 : b ^ 2 = k' := momentum_sq
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hk'h : h ^ 2 ≤ k' := by
    rw [← hb2]; exact pow_le_pow_left₀ hh0.le hroot.1 2
  have hkh : h ^ 2 / 2 ≤ k := by linarith
  have hkpos : 0 < k := lt_of_lt_of_le (by positivity) hkh
  have hppos : 0 < p := by
    rcases hp0.lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at hp2; simp at hp2; linarith
  have hpb : p ≤ b := Real.sqrt_le_sqrt hkk'
  -- the window
  have hexp1 : Real.exp (-(γ ^ (-(1 / 2 : ℝ)))) ≤ 1 := Real.exp_le_one_iff.2
    (neg_nonpos.2 (Real.rpow_nonneg hγ.le _))
  have hexp2 : 1 ≤ Real.exp (γ ^ (-(1 / 2 : ℝ))) := Real.one_le_exp (Real.rpow_nonneg hγ.le _)
  have hwin : p ∈ shallowWindow γ h := by
    refine ⟨?_, ?_⟩
    · have hl0 : 0 ≤ h ^ 2 * Real.exp (-(γ ^ (-(1 / 2 : ℝ)))) / 2 := by positivity
      rw [hpdef, momentum, Real.le_sqrt hl0]
      have h4 : (h ^ 2 * Real.exp (-(γ ^ (-(1 / 2 : ℝ)))) / 2) ^ 2 ≤ h ^ 2 / 2 := by
        have hx : h ^ 2 * Real.exp (-(γ ^ (-(1 / 2 : ℝ)))) / 2 ≤ h ^ 2 / 2 := by
          have := mul_le_mul_of_nonneg_left hexp1 (sq_nonneg h); linarith
        have hx' : h ^ 2 / 2 ≤ 1 := by nlinarith
        calc _ ≤ (h ^ 2 / 2) ^ 2 := pow_le_pow_left₀ hl0 hx 2
          _ ≤ h ^ 2 / 2 := by nlinarith
      exact h4.trans hkh
      exact ENNReal.toReal_nonneg
    · have : 1 ≤ h⁻¹ := one_le_inv_iff₀.2 ⟨hh0, hh1⟩
      have : 1 ≤ h⁻¹ * Real.exp (γ ^ (-(1 / 2 : ℝ))) := by nlinarith
      linarith [hpb, hroot.2]
  -- the levels of the background
  obtain ⟨M₀, hZbM₀, hMsmall⟩ := hsmall p hwin
  set M := max M₀ 0
  set Zc : Plane → ℝ := fun x => min (Zb x) M
  have hZcm : Measurable Zc := hZbm.min measurable_const
  have hZc0 : ∀ x, 0 ≤ Zc x := fun x => le_min (hZb0 x) (le_max_right _ _)
  have hZcM : ∀ x, Zc x ≤ M := fun x => min_le_right _ _
  have hZc : W₀ + Zb =ᵐ[volume] W₀ + Zc := by
    filter_upwards [hZbM₀] with x hx
    show W₀ x + Zb x = W₀ x + min (Zb x) M
    rw [min_eq_left (hx.trans (le_max_left M₀ 0))]
  have hkW : ∀ j, kSq W j = kSq (W₀ + Zc) j := fun j => kSq_congr_ae hZc j
  have hMp : M < p ^ 2 := by
    have he : Real.exp (-Real.exp (c / γ)) < 1 :=
      by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (neg_neg_of_pos (Real.exp_pos _))
    have h1 : ENNReal.ofReal ((p ^ 2)⁻¹ * M₀) ≤ ENNReal.ofReal (Real.exp (-Real.exp (c / γ))) :=
      le_trans le_add_self hMsmall
    have h2 := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 h1
    have hp2pos : 0 < p ^ 2 := by positivity
    have : (p ^ 2)⁻¹ * M₀ < 1 := by linarith
    rw [inv_mul_lt_iff₀ hp2pos, mul_one] at this
    exact max_lt this hp2pos
  have hhigh : ∀ j, m + 1 ≤ j → kSq W j < ENNReal.ofReal (p ^ 2) := by
    intro j hj
    calc kSq W j ≤ kSq W (m + 1) := kSq_antitone W hj
      _ = kSq (W₀ + Zc) (m + 1) := hkW _
      _ ≤ kSq W₀ (m + 1) + ENNReal.ofReal M := kSq_add_bdd_le hZcm hZc0 hZcM _
      _ = ENNReal.ofReal M := by rw [hbg0, zero_add]
      _ < ENNReal.ofReal (p ^ 2) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hMp
  have hlowlev : ∀ j, 1 ≤ j → j ≤ m → ENNReal.ofReal (p ^ 2) < kSq W j := by
    intro j hj hjm
    calc ENNReal.ofReal (p ^ 2) < ENNReal.ofReal (4 * p ^ 2) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith)
      _ ≤ kSq W₀ m := hbgm p hwin (hj.trans hjm)
      _ ≤ kSq (W₀ + Zc) m := kSq_le_kSq_add_bdd hZcm hZc0 hZcM _
      _ = kSq W m := (hkW _).symm
      _ ≤ kSq W j := kSq_antitone W hjm
  have hgap : NoEigenAt W p := by
    intro j hj
    rcases le_or_gt j m with hjm | hjm
    · exact (hlowlev j hj hjm).ne'
    · exact (hhigh j hjm).ne
  have hin := bs_inertia_of_integrable hγ hWp hWi hWm hW0 hY hppos hgap
  have hS1 : ((m + 1 : ℕ) : ℕ∞) ≤
      {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (p ^ 2) ≤ kSq (W + Y) j}.encard := by
    have hsub : ((Finset.Icc 1 (m + 1) : Finset ℕ) : Set ℕ) ⊆
        {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (p ^ 2) ≤ kSq (W + Y) j} := by
      intro j hj
      simp only [Finset.coe_Icc, Set.mem_Icc] at hj
      refine ⟨hj.1, ?_⟩
      rw [hp2, hk, ENNReal.ofReal_toReal kfin]
      exact kSq_antitone _ hj.2
    have := Set.encard_le_encard hsub
    rwa [Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc, Nat.add_sub_cancel] at this
  have hS2 : {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (p ^ 2) < kSq W j}.encard ≤ (m : ℕ∞) := by
    have hsub : {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (p ^ 2) < kSq W j} ⊆
        ((Finset.Icc 1 m : Finset ℕ) : Set ℕ) := by
      rintro j ⟨hj1, hj⟩
      simp only [Finset.coe_Icc, Set.mem_Icc]
      refine ⟨hj1, ?_⟩
      by_contra hjm
      exact absurd hj (not_lt.2 (hhigh j (by omega)).le)
    have := Set.encard_le_encard hsub
    rwa [Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc, Nat.add_sub_cancel] at this
  have hcount : count (bsBg W Y p) 1 ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hin
    have := hS1.trans (hin.le.trans hS2)
    norm_cast at this
    omega
  have heig : 1 ≤ eig (bsBg W Y p) 1 := by
    obtain ⟨j, hj1, hj⟩ := Set.nonempty_of_encard_ne_zero hcount
    have := eig_le_max_eig_one (bsBg W Y p) hj1
    rcases le_total (eig (bsBg W Y p) 1) 0 with h' | h'
    · rw [max_eq_right h'] at this; linarith
    · rw [max_eq_left h'] at this; linarith
  -- the power bound
  refine ⟨hwin, heig, ?_⟩
  rw [Exps.r, momentum_rpow_two_mul, momentum_rpow_two_mul, ← hk, ← hk']
  have hconc := rpow_sub_rpow_le hkpos hkk' hγ.le hγ1
  have hh2 : 0 < h ^ 2 / 2 := by positivity
  have hpow : k ^ (γ - 1) ≤ 2 / h ^ 2 := by
    calc k ^ (γ - 1) ≤ (h ^ 2 / 2) ^ (γ - 1) :=
          Real.rpow_le_rpow_of_nonpos hh2 hkh (by linarith)
      _ = (h ^ 2 / 2) ^ γ / (h ^ 2 / 2) := Real.rpow_sub_one hh2.ne' _
      _ ≤ 1 / (h ^ 2 / 2) := by
          gcongr
          exact Real.rpow_le_one hh2.le (by nlinarith) hγ.le
      _ = 2 / h ^ 2 := by field_simp
  have hdk : k' - k ≤ δ := by linarith
  have hkg : 0 ≤ k ^ (γ - 1) := Real.rpow_nonneg hkpos.le _
  have : γ * k ^ (γ - 1) * (k' - k) ≤ γ * (2 / h ^ 2) * δ := by
    have h1 : k ^ (γ - 1) * (k' - k) ≤ (2 / h ^ 2) * δ :=
      mul_le_mul hpow hdk (by linarith) (by positivity)
    nlinarith
  have e : γ * (2 / h ^ 2) * δ = 2 * γ * δ / h ^ 2 := by field_simp
  linarith

end LTFixedRank
