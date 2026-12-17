import LTSmallExp.Comparison.Cubes.BqColumn
import LTSmallExp.Comparison.Cubes.BqLocal
import LTSmallExp.Comparison.Cubes.BqCompetitor
import LTSmallExp.Comparison.Cubes.BqSum

/-!
# (cubes) for `c ↦ B_q U` from the band data

(paper, lines 1376–1416.) For band data `BandSites.BqData κc C` and `z` in the band rectangle,
the columns `B_q u_k(z)` satisfy `‖ℒ‖ ≤ Kg^{−K}` and `‖ℒ‖³_{𝔖₃} ≤ Kg^{−K} Σ e_{iℓ}`, with `K`
depending only on `C`.

With the column bounds `ColBounds g a a'_k B x̂_k U_k P_k` of the active sites
(`BandSites.BqData.colBounds`, `B = 3000 C g^{−C}`), split each column into its pieces
`χ_m U_k` on the annuli `m − 1/2 ≤ |y − x̂_k| ≤ m + 1`. The piece itself and the second
competitor bound `E_{1,q}(χ_m U_k)` by
`130 (2m + 5)² B² e^{−2a(m − 5/2)} ≤ e^{11/2} 130 (2m + 5)² B² e^{−9m/5}` and by
`K₀ B⁸ g^{−2} (m + 1)⁶ e^{2m/5} (e_k + ε)`; the overlap of the annuli costs `(4m + 5)²`
(`CubesBq.bqVec_pieces`), and the sum over `m` (`CubesBq.dominated_of_annuli`, `α = 9/5`,
`β = 2/5`, `j = 8`) gives `ℒ*ℒ ≤ diag(d_k)` with `d_k ≤ K' B⁸ g^{−2} min(1, e_k)^{2/3}` after
`ε → 0` (`CubesBq.dominated_columns`). Then `‖ℒ‖² ≤ max d_k` and
`‖ℒ‖³_{𝔖₃} ≤ Σ d_k^{3/2} ≤ (K' B⁸ g^{−2})^{3/2} Σ e_k`.
-/

open MeasureTheory Set Filter Topology Metric Matrix
open scoped ENNReal NNReal

noncomputable section

namespace LTSmallExp.Comparison

namespace CubesBq

open LTSmallExp.Comparison.Cubes
open LTFixedRank (L2C)

theorem exp_piece_le {a : ℝ} (ha : 9 / 10 ≤ a) (ha1 : a ≤ 11 / 10) (m : ℕ) :
    Real.exp (-(a * ((m : ℝ) - 1 / 2 - 2))) ^ 2 ≤
      Real.exp (11 / 2) * Real.exp (-(9 / 5 * m)) := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  push_cast
  nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * a - 9 / 5) hm]

/-- **The columns are dominated** (lines 1386–1416): for columns with the column bounds and the
hypotheses of the second competitor, `‖Σ c_k B_q U_k‖² ≤ Σ |c_k|² d_k` with
`d_k = K B⁸ g^{−2} min(1, E_κ(u_k))^{2/3}`. -/
theorem dominated_columns : ∃ K : ℝ, 0 < K ∧
    ∀ {N : ℕ} {g a B κ : ℝ} {q qF : Plane → ℝ} (x : Fin N → Plane) (U : Fin N → Plane → ℂ)
      (P : Fin N → Plane → ℝ) (a' : Fin N → ℝ) (u : Fin N → Plane → ℝ),
      (∀ k, ColBounds g a (a' k) B (x k) (U k) (P k)) → 0 < g → g ≤ 1 → 1 ≤ B →
      9 / 10 ≤ a → a ≤ 11 / 10 → (∀ k, a' k ≤ 11 / 10) →
      (∀ k l, k ≠ l → 1 / 2 ≤ dist (x k) (x l)) → (∀ k, MemLp (U k) 2) → 0 < κ →
      Measurable qF → (∀ y, 0 ≤ qF y) → BddAbove (range qF) → Integrable qF →
      (∀ k, Measurable (u k)) → (∀ k, ∃ b, ∀ y, |u k y| ≤ b) →
      (∀ k y, P k y = u k (κ⁻¹ • y)) → Measurable q → (∀ y, 0 ≤ q y) →
      BddAbove (range q) → (∀ y, q y ≤ Config.bandScale κ qF y) →
      Dominated (fun k => FastF.bqVec q (toL2CFun (U k)))
        (fun k => K * B ^ 8 * g ^ (-2 : ℝ) * min 1 (respEnergy κ qF (u k)) ^ (2 / 3 : ℝ)) := by
  obtain ⟨Kd, hKd, hdom⟩ := dominated_of_annuli (E := PiLp 2 (fun _ : Fin 4 => L2C))
    (α := 9 / 5) (β := 2 / 5) (by norm_num) (by norm_num) 8
  obtain ⟨K₀, hK₀, hcomp⟩ := exists_competitor₂
  refine ⟨Kd * (81250 * Real.exp (11 / 2) + 25 * K₀), by positivity, ?_⟩
  intro N g a B κ q qF x U P a' u hcol hg hg1 hB ha ha1 ha' hsep hU hκ hqFm hqF0 hqFb hqFi hum
    hub hPu hqm hq0 hqb hqle
  set e : Fin N → ℝ := fun k => respEnergy κ qF (u k) with he_def
  have he0 : ∀ k, 0 ≤ e k := fun k => respEnergy_nonneg hqF0 _
  have hB0 : 0 ≤ B := by linarith
  have hg2 : 1 ≤ g ^ (-2 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by norm_num)
  set K₁ : ℝ := 81250 * Real.exp (11 / 2) * B ^ 8 with hK₁
  set K₂ : ℝ := 25 * K₀ * B ^ 8 * g ^ (-2 : ℝ) with hK₂
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  have h45 : ∀ m : ℕ, (4 * (m : ℝ) + 5) ^ 2 ≤ 25 * ((m : ℝ) + 1) ^ 2 := fun m => by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hdε : ∀ ε : ℝ, 0 < ε → Dominated (fun k => FastF.bqVec q (toL2CFun (U k)))
      (fun k => Kd * (K₁ + K₂) * min 1 (e k + ε) ^ (2 / 3 : ℝ)) := by
    intro ε hε
    set b₁ : ℕ → ℝ := fun m =>
      130 * ((2 * (m + 2) + 1) ^ 2 : ℕ) * (B * Real.exp (-(a * ((m : ℝ) - 1 / 2 - 2)))) ^ 2
      with hb₁
    set b₂ : Fin N → ℕ → ℝ := fun k m =>
      K₀ * B ^ 8 * g ^ (-2 : ℝ) * ((m : ℝ) + 1) ^ 6 * Real.exp (2 / 5 * m) * (e k + ε)
      with hb₂
    have hw : ∀ k m, ∃ w : Plane → ℂ, (∃ K, LipschitzWith K w) ∧ HasCompactSupport w ∧
        (∀ y, y ∉ ann (x k) m → w y = 0) ∧
        (∫ y, ‖w y‖ ^ 2) + (∑ j : Fin 2, ∫ y, ‖pd w j y‖ ^ 2) +
          ∫ y, q y * ‖pieceFn (x k) (U k) m y - w y‖ ^ 2 ≤ min (b₁ m) (b₂ k m) := by
      intro k m
      rcases le_total (b₁ m) (b₂ k m) with h | h
      · obtain ⟨KU, hKU⟩ := (hcol k).lip_U
        refine ⟨pieceFn (x k) (U k) m, lipschitz_pieceFn hKU (hcol k).norm_U_le m,
          hasCompactSupport_pieceFn _ _ _, fun y hy => pieceFn_eq_zero hy, ?_⟩
        rw [min_eq_left h]
        simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero, integral_zero, add_zero]
        exact cost₁_le (hcol k) hg m
      · obtain ⟨w, hw1, hw2, hw3, hw4⟩ := hcomp (hcol k) hg hg1 hB ha ha1 (ha' k) hκ hqFm hqF0
          hqFb hqFi (hum k) (hub k) (hPu k) hq0 hqle m hε
        exact ⟨w, hw1, hw2, hw3, by rw [min_eq_right h]; exact hw4⟩
    obtain ⟨hlim, hm⟩ := bqVec_pieces hqm hq0 hqb x hsep U hU (fun k m => min (b₁ m) (b₂ k m)) hw
    have h1 : ∀ m : ℕ, (4 * (m : ℝ) + 5) ^ 2 * b₁ m ≤
        K₁ * ((m : ℝ) + 1) ^ 8 * Real.exp (-(9 / 5 * m)) := by
      intro m
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hE := exp_piece_le ha ha1 m
      have hB2 : B ^ 2 ≤ B ^ 8 := pow_le_pow_right₀ hB (by norm_num)
      have hm4 : ((m : ℝ) + 1) ^ 4 ≤ ((m : ℝ) + 1) ^ 8 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      have h25 : (2 * ((m : ℝ) + 2) + 1) ^ 2 ≤ 25 * ((m : ℝ) + 1) ^ 2 := by nlinarith
      simp only [hb₁, hK₁]
      push_cast
      rw [mul_pow]
      calc (4 * (m : ℝ) + 5) ^ 2 * (130 * (2 * ((m : ℝ) + 2) + 1) ^ 2 *
              (B ^ 2 * Real.exp (-(a * ((m : ℝ) - 1 / 2 - 2))) ^ 2))
          ≤ (25 * ((m : ℝ) + 1) ^ 2) * (130 * (25 * ((m : ℝ) + 1) ^ 2) *
              (B ^ 8 * (Real.exp (11 / 2) * Real.exp (-(9 / 5 * m))))) := by
            gcongr
            exact h45 m
        _ = 81250 * Real.exp (11 / 2) * B ^ 8 * ((m : ℝ) + 1) ^ 4 *
              Real.exp (-(9 / 5 * m)) := by ring
        _ ≤ 81250 * Real.exp (11 / 2) * B ^ 8 * ((m : ℝ) + 1) ^ 8 *
              Real.exp (-(9 / 5 * m)) := by gcongr
    have h2 : ∀ k (m : ℕ), (4 * (m : ℝ) + 5) ^ 2 * b₂ k m ≤
        K₂ * ((m : ℝ) + 1) ^ 8 * Real.exp (2 / 5 * m) * (e k + ε) := by
      intro k m
      have hek : 0 ≤ e k + ε := by linarith [he0 k]
      simp only [hb₂, hK₂]
      calc (4 * (m : ℝ) + 5) ^ 2 * (K₀ * B ^ 8 * g ^ (-2 : ℝ) * ((m : ℝ) + 1) ^ 6 *
              Real.exp (2 / 5 * m) * (e k + ε))
          ≤ 25 * ((m : ℝ) + 1) ^ 2 * (K₀ * B ^ 8 * g ^ (-2 : ℝ) * ((m : ℝ) + 1) ^ 6 *
              Real.exp (2 / 5 * m) * (e k + ε)) := by
            gcongr
            exact h45 m
        _ = _ := by ring
    refine hdom _ _ hlim (fun k => e k + ε) (fun k => by linarith [he0 k]) K₁ K₂ hK₁0 hK₂0
      fun m c => (hm m c).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_min_of_nonneg _ _ (by positivity)]
    exact min_le_min (h1 m) (h2 k m)
  intro c
  have hcont : Continuous fun ε : ℝ =>
      ∑ k, ‖c k‖ ^ 2 * (Kd * (K₁ + K₂) * min 1 (e k + ε) ^ (2 / 3 : ℝ)) := by
    refine continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_const.mul ?_)
    exact (continuous_const.min (continuous_const.add continuous_id)).rpow_const
      fun _ => Or.inr (by norm_num)
  have hlim : Tendsto (fun ε : ℝ =>
      ∑ k, ‖c k‖ ^ 2 * (Kd * (K₁ + K₂) * min 1 (e k + ε) ^ (2 / 3 : ℝ))) (𝓝[>] 0)
      (𝓝 (∑ k, ‖c k‖ ^ 2 * (Kd * (K₁ + K₂) * min 1 (e k) ^ (2 / 3 : ℝ)))) := by
    have h := hcont.tendsto 0
    simp only [add_zero] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  have h0 := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => hdε ε hε c)
  refine h0.trans (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_min zero_le_one (he0 k)) _)
  have hB8 : 0 ≤ B ^ 8 := by positivity
  calc Kd * (K₁ + K₂) ≤ Kd * (81250 * Real.exp (11 / 2) * B ^ 8 * g ^ (-2 : ℝ) + K₂) := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) hg2
    _ = Kd * (81250 * Real.exp (11 / 2) + 25 * K₀) * B ^ 8 * g ^ (-2 : ℝ) := by
        rw [hK₂]; ring

end CubesBq

namespace BandSites.BqData

open CubesBq Cubes

variable {ι : Type*} {S : BandSites ι} {κc : BandConsts} {C : ℝ}

theorem abs_poleField_le (hD : S.BqData κc C) {i : ι} (hi : i ∈ S.active) (y : Plane) :
    |S.poleField κc i y| ≤ C * S.g ^ (-C) := by
  have hB := hD.fields i hi
  have hz₀ : ((Real.log (pole (S.bs (S.Y i))) : ℝ) : ℂ) ∈ siteDisk (S.bs (S.Y i)) (κc.ρ / 2) :=
    mem_ball_self (half_pos hB.rho_pos)
  have e : S.poleField κc i y =
      ((S.bandVec hD.vec i).field ((Real.log (pole (S.bs (S.Y i))) : ℝ) : ℂ) (S.κ • y)).re := by
    conv_lhs => rw [← inv_smul_smul₀ hD.vec.κ_pos.ne' y]
    rw [← S.bandVec_poleField hD.vec i]
    rfl
  rw [e]
  exact (Complex.abs_re_le_norm _).trans (hB.sup _ hz₀ _)

theorem sum_eBand_site [Fintype ι] (κc : BandConsts) :
    ∑ k, S.eBand κc (S.site k) = S.eSum κc := by
  rw [BandSites.eSum, ← Finset.sum_coe_sort S.active]
  exact Equiv.sum_comp S.enum (fun i => S.eBand κc i.1)

/-- **(cubes) for `c ↦ B_q U` from the band data** (lines 1376–1416). -/
theorem bqCol_bounds {C : ℝ} (hC : 1 ≤ C) : ∃ K : ℝ, 0 < K ∧
    ∀ {ι : Type} [Fintype ι] {S : BandSites ι} {κc : BandConsts}, S.BqData κc C →
      ∀ z ∈ bandRect (Scales.d₀' S.g),
        famSingularValue ℂ (fun k => S.bqCol κc k z) 0 ≤ K * S.g ^ (-K) ∧
        famSchattenPow ℂ 3 (fun k => S.bqCol κc k z) ≤ K * S.g ^ (-K) * S.eSum κc := by
  obtain ⟨K₃, hK₃, hcore⟩ := dominated_columns
  set M₀ : ℝ := K₃ * (3000 * C) ^ 8 with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  refine ⟨(1 + M₀) ^ 2 + 16 * C + 4, by positivity, ?_⟩
  intro ι _ S κc hD z hz
  have hg := hD.g_pos
  have hg1 : S.g ≤ 1 := by linarith [hD.g_le]
  obtain ⟨hlo, hhi⟩ := re_exp_bounds hD.d_le hz
  have hgC : 1 ≤ S.g ^ (-C) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by linarith)
  have hB1 : 1 ≤ colB S.g C := by unfold colB; nlinarith
  have hi : ∀ k, S.site k ∈ S.active := fun k => (S.enum k).2
  have hcol := fun k => hD.colBounds hC (hi k) hz
  have hum : ∀ k, Measurable (S.poleField κc (S.site k)) := by
    intro k
    obtain ⟨K, hK⟩ := (hcol k).lip_P
    have e : S.poleField κc (S.site k) =
        fun y => S.poleField κc (S.site k) (S.κ⁻¹ • (S.κ • y)) := by
      funext y
      rw [inv_smul_smul₀ hD.vec.κ_pos.ne']
    rw [e]
    exact (hK.continuous.comp (continuous_const_smul S.κ)).measurable
  have hsep : ∀ k l, k ≠ l → 1 / 2 ≤ dist (S.xb (S.site k)) (S.xb (S.site l)) :=
    fun k l hkl => hD.sep _ (hi k) _ (hi l) fun h => hkl (S.enum.injective (Subtype.ext h))
  have hdom := hcore (fun k => S.xb (S.site k)) (fun k => (S.bandVec hD.vec (S.site k)).field z)
    (fun k y => S.poleField κc (S.site k) (S.κ⁻¹ • y)) (fun k => pole (S.bs (S.Y (S.site k))))
    (fun k => S.poleField κc (S.site k)) hcol hg hg1 hB1 hlo hhi
    (fun k => hD.pole_le (hi k)) hsep
    (fun k => (hD.fields _ (hi k)).memLp_field ((hD.fields _ (hi k)).disk hz))
    hD.vec.κ_pos hD.qF_meas hD.qF_nonneg hD.qF_bdd hD.qF_int hum
    (fun k => ⟨_, hD.abs_poleField_le (hi k)⟩) (fun k y => rfl) hD.qb_meas hD.qb_nonneg
    hD.qb_bdd hD.qb_le
  have hV : (fun k => S.bqCol κc k z) =
      fun k => FastF.bqVec S.qb (toL2CFun ((S.bandVec hD.vec (S.site k)).field z)) :=
    funext fun k => hD.bqCol_eq k hz
  rw [hV]
  set A : ℝ := K₃ * colB S.g C ^ 8 * S.g ^ (-2 : ℝ) with hA_def
  set Λ : ℝ := S.g ^ (-(8 * C + 2)) with hΛ
  have hΛ1 : 1 ≤ Λ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by linarith)
  have hA : A = M₀ * Λ := by
    rw [hA_def, hM₀, hΛ, colB, mul_pow, ← Real.rpow_natCast (S.g ^ (-C)) 8,
      ← Real.rpow_mul hg.le]
    have e : -(8 * C + 2) = -C * ((8 : ℕ) : ℝ) + -2 := by push_cast; ring
    rw [e, Real.rpow_add hg]
    ring
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  set t : Fin S.nAct → ℝ := fun k => min 1 (S.eBand κc (S.site k)) with ht
  have he0 : ∀ k, 0 ≤ S.eBand κc (S.site k) := fun k => respEnergy_nonneg hD.qF_nonneg _
  have ht0 : ∀ k, 0 ≤ t k := fun k => le_min zero_le_one (he0 k)
  have ht1 : ∀ k, t k ≤ 1 := fun k => min_le_left _ _
  have hd0 : ∀ k, 0 ≤ A * t k ^ (2 / 3 : ℝ) := fun k =>
    mul_nonneg hA0 (Real.rpow_nonneg (ht0 k) _)
  have hdle : ∀ k, A * t k ^ (2 / 3 : ℝ) ≤ M₀ * Λ := fun k => by
    rw [← hA]
    exact mul_le_of_le_one_right hA0 (Real.rpow_le_one (ht0 k) (ht1 k) (by norm_num))
  have hdom' : Dominated (fun k => FastF.bqVec S.qb
      (toL2CFun ((S.bandVec hD.vec (S.site k)).field z))) fun k => A * t k ^ (2 / 3 : ℝ) := hdom
  have hfin : (1 + M₀) ^ 2 * Λ ^ 2 ≤ ((1 + M₀) ^ 2 + 16 * C + 4) *
      S.g ^ (-((1 + M₀) ^ 2 + 16 * C + 4)) := by
    have e : Λ ^ 2 = S.g ^ (-(16 * C + 4)) := by
      rw [hΛ, ← Real.rpow_natCast, ← Real.rpow_mul hg.le]
      congr 1
      push_cast
      ring
    rw [e]
    have h2 := sq_nonneg (1 + M₀)
    refine mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith))
      (by positivity) (by positivity)
  have hX1 : 1 ≤ (1 + M₀) * Λ := one_le_mul_of_one_le_of_one_le (by linarith) hΛ1
  have hsq : Real.sqrt (M₀ * Λ) ≤ (1 + M₀) ^ 2 * Λ ^ 2 := by
    have h2 : (1 + M₀) * Λ ≤ ((1 + M₀) * Λ) ^ 2 := by nlinarith
    have h3 : M₀ * Λ ≤ (1 + M₀) * Λ := by nlinarith
    calc Real.sqrt (M₀ * Λ) ≤ (1 + M₀) * Λ := by
          rw [Real.sqrt_le_left (by linarith)]
          linarith
      _ ≤ ((1 + M₀) * Λ) ^ 2 := h2
      _ = (1 + M₀) ^ 2 * Λ ^ 2 := by ring
  constructor
  · refine (famSingularValue_le_of_dominated hd0 hdom' 0).trans
      ((singularValue_le_specNorm _ 0).trans ((specNorm_diagonal_le (Real.sqrt_nonneg (M₀ * Λ))
        fun k => ?_).trans (hsq.trans hfin)))
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hdle k)
  · refine (famSchattenPow_three_le_of_dominated hd0 hdom').trans ?_
    have e : ∀ k, (A * t k ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = A ^ (3 / 2 : ℝ) * t k := fun k => by
      rw [Real.mul_rpow hA0 (Real.rpow_nonneg (ht0 k) _), ← Real.rpow_mul (ht0 k)]
      norm_num
    simp only [e]
    rw [← Finset.mul_sum]
    have hsum : ∑ k, t k ≤ S.eSum κc := by
      rw [← sum_eBand_site κc]
      exact Finset.sum_le_sum fun k _ => min_le_right _ _
    have hA32 : A ^ (3 / 2 : ℝ) ≤ (1 + M₀) ^ 2 * Λ ^ 2 := by
      calc A ^ (3 / 2 : ℝ) ≤ (1 + A) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow hA0 (by linarith) (by norm_num)
        _ ≤ (1 + A) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = (1 + A) ^ 2 := Real.rpow_two _
        _ ≤ ((1 + M₀) * Λ) ^ 2 := by
            gcongr
            rw [hA]
            nlinarith
        _ = (1 + M₀) ^ 2 * Λ ^ 2 := by ring
    have hes : 0 ≤ S.eSum κc := by
      rw [← sum_eBand_site κc]
      exact Finset.sum_nonneg fun k _ => he0 k
    calc A ^ (3 / 2 : ℝ) * ∑ k, t k ≤ ((1 + M₀) ^ 2 * Λ ^ 2) * S.eSum κc :=
          mul_le_mul hA32 hsum (Finset.sum_nonneg fun k _ => ht0 k) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hfin hes

end BandSites.BqData

end LTSmallExp.Comparison
