import LTSmallExp.Local.Matrix.Iteration.Bad
import LTSmallExp.Local.Matrix.Iteration.Interfaces
import LTSmallExp.Local.Matrix.Iteration.MatrixBound
import LTSmallExp.Local.Matrix.Iteration.Penalty
import LTSmallExp.Local.Matrix.Compare

/-!
# (iteration) (paper, lines 743–790)

Plan: `docs/blueprint/local-iteration.md` §5. Let `R ≤ e^T`, `R' ≥ 1`, `d' = log(R/R') ≥ 40` and
`u = 4R'`; let `B ≥ 0` be a form on the scalar coordinates of `J(u)`, with capped cost
`Π = penCost g n b Z x B k₀` below `k₀ = e^{-25T}`. If `A - B` has Rayleigh quotient `≤ -e^{-6T}`
on a `q`-dimensional space of zero sums supported in `J(u)`, then

`q + (cg/T) P(4R') ≤ (1 + η) Π + C (T/d') 1_{q>0} + (Cν + η)(1 + Q_R)`  (`iteration`);

the error `Cν` comes from the raised marks of the interior sites (paper gap, lines 792–795).
Stronger form (`iteration_strong`): if `e^{.90T} ≤ R ≤ e^T`, `u ≤ e^{T/1000}` and the quotient is
`≤ -e^{-T/50}`, the angular term is absent and `P(4R')` may be replaced by `P(4R'')` for any
`4R'' ≤ R/2`.

Proof: delete `J = J(tR)` for a suitable `t ∈ [1, 2]`. `deletion_lowFreq` bounds
`Σ_J p_i^r + E_J` by `(|J| - q + C (T/d') 1_{q>0}) k₀^r + Π + ∫_{(k₀,1]} ξ_J d(k^r)`; (compare) at
`P = 0` (`compare_main`) replaces `ξ_J` by `n₊M - n₊M_{Jᶜ}`. The rows of the strip between
`(t - η')R` and `tR` (`η' = T^{-7}`) are removed one at a time: by (strip) (`strip_main`), or at
cost one for marks `< -20T` and for `D_i > R`; the error of (strip) is controlled by (pairs)
(`pairs_main`) for a `t` chosen among `⌊1/η'⌋` disjoint strips. The interior
`I = J((t - η')R)` splits off by (ring) (`ring_main`), and Lemma `trace` for `I` with the raised
marks at `log k₀`, keeping the damping term, gives the term `(cg/T) P(I) ≥ (cg/T) P(4R')`;
`tr M̄_I(k₀)₋` is bounded by `negTrace_raised_le`, the raised marks by `card_lowMarks_le`, and
`-E_J` by `neg_extraErr_le`. The terms `|J| k₀^r` cancel and `k₀^r = 1 - o(1)`
(`step_combine`).

The strips, the ring and the interior together are `matrix_bound` (`Iteration/MatrixBound.lean`),
with the rows in `Iteration/Strips.lean`, the nearest neighbours in `Iteration/Near.lean`, the
interior in `Iteration/Interior.lean` and the telescoping in `Iteration/Counts.lean`.
-/

open Filter Topology Matrix

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank.Exps (r)

/-- `k₀^r (1 + δ) ≥ 1` once `50 g T ≤ log(1 + δ)`. -/
theorem one_le_k0_rpow_mul {g T δ : ℝ} (hδ : 0 < δ) (h : 50 * (g * T) ≤ Real.log (1 + δ)) :
    1 ≤ Real.exp (-(25 * T)) ^ r g * (1 + δ) := by
  have h1 : Real.exp (-(25 * T)) ^ r g = Real.exp (-(50 * (g * T))) := by
    rw [← Real.exp_mul]
    congr 1
    rw [show r g = 2 * g from rfl]
    ring
  have h2 : Real.exp (50 * (g * T)) ≤ 1 + δ :=
    (Real.exp_le_exp.2 h).trans_eq (Real.exp_log (by linarith))
  have h3 : Real.exp (-(50 * (g * T))) * Real.exp (50 * (g * T)) = 1 := by
    rw [← Real.exp_add]
    simp
  have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(50 * (g * T)))).le
  rw [h1]
  linarith

/-- Dividing by `k₀^r`: from `q k₀^r + L ≤ A + Π + S` and `k₀^r (1 + δ) ≥ 1`,
`q + L ≤ (1 + η) Π + 2A + 2S` for `δ ≤ min(1, η)`. -/
theorem step_combine {q κ δ η L Pi A S : ℝ} (hq : 0 ≤ q) (hL : 0 ≤ L) (hPi : 0 ≤ Pi)
    (hA : 0 ≤ A) (hS : 0 ≤ S) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδη : δ ≤ η)
    (hκ : 1 ≤ κ * (1 + δ)) (h : q * κ + L ≤ A + Pi + S) :
    q + L ≤ (1 + η) * Pi + 2 * A + 2 * S := by
  have h1 : q * 1 ≤ q * (κ * (1 + δ)) := mul_le_mul_of_nonneg_left hκ hq
  have h2 : L ≤ (1 + δ) * L := le_mul_of_one_le_left hL (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 1 + δ by linarith)
  have h4 : (1 + δ) * A ≤ 2 * A := mul_le_mul_of_nonneg_right (by linarith) hA
  have h5 : (1 + δ) * Pi ≤ (1 + η) * Pi := mul_le_mul_of_nonneg_right (by linarith) hPi
  have h6 : (1 + δ) * S ≤ 2 * S := mul_le_mul_of_nonneg_right (by linarith) hS
  linarith

/-- **(iteration)** (lines 743–790). -/
theorem iteration : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ ν₀ C c : ℝ, 0 < ν₀ ∧ 0 < C ∧ 0 < c ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ η : ℝ, 0 < η → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x →
        ∀ (c₀ : Plane) (R R' : ℝ) (B : Matrix (Fin m) (Fin m) ℝ) (W : Submodule ℝ (Fin m → ℝ)),
          0 < R → R ≤ Real.exp (Scales.T g) → 1 ≤ R' → 40 ≤ Real.log (R / R') → B.PosSemidef →
          (∀ i j, B i j ≠ 0 → dist (x i) c₀ ≤ 4 * R' ∧ dist (x j) c₀ ≤ 4 * R') →
          W ≤ zeroSumOn (sitesNear x c₀ (4 * R')) →
          (∀ v ∈ W, v ⬝ᵥ ((staticMat (markAt g b Z x) x - B) *ᵥ v) ≤
            -(Real.exp (-(6 * Scales.T g)) * (v ⬝ᵥ v))) →
          (Module.finrank ℝ W : ℝ) +
              c * g / Scales.T g * excessInt g b Z x (sitesNear x c₀ (4 * R')) ≤
            (1 + η) * penCost g n b Z x B (Real.exp (-(25 * Scales.T g))) +
              C * (Scales.T g / Real.log (R / R')) * (if Module.finrank ℝ W = 0 then 0 else 1) +
              (C * ν + η) * (1 + iterQ g b Z x c₀ R) := by
  intro b csep hb hcsep
  obtain ⟨ν₁, C_d, hν₁, hC_d, hdel⟩ := deletion_lowFreq b csep hb hcsep
  obtain ⟨ν₂, c_c, hν₂, hc_c, hcomp⟩ := compare_main b csep hb hcsep
  obtain ⟨C_m, c_m, hC_m, hc_m, hmb⟩ := matrix_bound b csep hb hcsep
  refine ⟨min ν₁ ν₂, max (2 * C_d) (2 * C_m), c_m, lt_min hν₁ hν₂, by positivity, hc_m,
    fun ν hν hνle η hη => ?_⟩
  set δ := min 1 η with hδ
  have hδpos : 0 < δ := lt_min one_pos hη
  have hlog : 0 < Real.log (1 + δ) / 50 := div_pos (Real.log_pos (by linarith)) (by norm_num)
  filter_upwards [hdel ν hν (hνle.trans (min_le_left _ _)) (η / 8) (by positivity),
    hcomp ν hν (hνle.trans (min_le_right _ _)), hmb ν (η / 8) hν (by positivity),
    neg_extraErr_le b csep hb hcsep ν (η / 8) (by positivity),
    eventually_exp_neg_const_div_le hc_c (show (0 : ℝ) < η / 8 by positivity),
    eventually_g_mul_T_pow_le (k := 1) (by norm_num) hlog,
    Scales.tendsto_T.eventually_ge_atTop (max 0 (Real.log ((8 / csep + 1) ^ 2))),
    self_mem_nhdsWithin]
    with g hdelg hcompg hmbg hnegg hexpg hgTg hTg (hg : 0 < g) n Cs lam ε Z m x H c₀ R R' B W
      hR0 hR hR' hd' hB hBsupp hW hWq
  set T := Scales.T g with hT
  set k₀ := Real.exp (-(25 * T)) with hk₀
  set Q := iterQ g b Z x c₀ R with hQ
  set q : ℝ := (Module.finrank ℝ W : ℝ) with hq
  set ang : ℝ := if Module.finrank ℝ W = 0 then 0 else 1 with hang
  have hT0 : 0 ≤ T := (le_max_left _ _).trans hTg
  have hQ0 : 0 ≤ Q := iterQ_nonneg hg b Z x c₀ R
  have hk₀1 : k₀ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  -- the radii
  have he40 : (4 : ℝ) ≤ Real.exp 40 := by linarith [Real.add_one_le_exp 40]
  have hRR' : Real.exp 40 * R' ≤ R := by
    have hpos : 0 < R / R' := div_pos hR0 (by linarith)
    have h1 : Real.exp 40 ≤ R / R' :=
      (Real.exp_le_exp.2 hd').trans_eq (Real.exp_log hpos)
    rwa [le_div_iff₀ (by linarith)] at h1
  have h4R' : 4 * R' ≤ R := by
    have := mul_le_mul_of_nonneg_right he40 (show (0 : ℝ) ≤ R' by linarith)
    linarith
  have hR1 : 1 ≤ R := by linarith
  -- deleting the disk
  obtain ⟨J, hJ1, hJ2, hMB⟩ := hmbg n Cs lam ε Z m x H c₀ R (4 * R') hR1 hR h4R'
  have hDL := hdelg n Cs lam ε Z m x H c₀ R R' B W J hR0 hR hR' hd' hB hBsupp hW hWq hJ1 hJ2
  have hE : -extraErr g b Z x J ≤ η / 8 * (1 + Q) := hnegg n Cs lam ε Z m x H c₀ R J hR1 hR hJ2
  have hJcard : (J.card : ℝ) ≤ Real.exp (5 * T) := by
    have h1 : (J.card : ℝ) ≤ (sitesNear x c₀ (4 * R)).card := by
      exact_mod_cast Finset.card_le_card (hJ2.trans (sitesNear_mono x c₀ (by linarith)))
    have h2 : ((sitesNear x c₀ (4 * R)).card : ℝ) ≤ (8 / csep + 1) ^ 2 * Real.exp (2 * T) :=
      H.card_sitesNear_le_exp hcsep hg c₀ hR
    have h3 : (8 / csep + 1) ^ 2 ≤ Real.exp (3 * T) := by
      have hK : 0 < (8 / csep + 1) ^ 2 := by positivity
      have h5 : Real.log ((8 / csep + 1) ^ 2) ≤ 3 * T := by
        linarith [(le_max_right _ _).trans hTg]
      exact (Real.exp_log hK).symm.trans_le (Real.exp_le_exp.2 h5)
    have h4 : (8 / csep + 1) ^ 2 * Real.exp (2 * T) ≤ Real.exp (3 * T) * Real.exp (2 * T) :=
      mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    rw [← Real.exp_add, show 3 * T + 2 * T = 5 * T by ring] at h4
    linarith
  have hCM := hcompg n Cs lam ε Z m x H.local_problem H.eps_le H.cores J 0 k₀ 1 hJcard
    Matrix.isSymm_zero (fun i j h => (h rfl).elim)
    (by rw [show ∑ i, ∑ j, (0 : Matrix (Fin m) (Fin m) ℝ) i j ^ 2 = 0 by simp]; positivity)
    le_rfl hk₀1 le_rfl
  have hX : dkr (r g) (fun k => posIdx (markMat (markAt g b Z x) x k - 0) -
      subIdx (markMat (markAt g b Z x) x k) Jᶜ) k₀ 1 =
      dkr (r g) (fun k => subIdx (markMat (markAt g b Z x) x k) Finset.univ -
        subIdx (markMat (markAt g b Z x) x k) Jᶜ) k₀ 1 :=
    dkr_congr fun k _ => by rw [sub_zero, posIdx_eq_subIdx_univ (markMat_isHermitian _ _ _)]
  rw [hX] at hCM
  have hCM' := (le_abs_self _).trans hCM
  -- dividing by `k₀^r`
  have hκ : 1 ≤ k₀ ^ r g * (1 + δ) := by
    refine one_le_k0_rpow_mul hδpos ?_
    rw [pow_one] at hgTg
    have := mul_le_mul_of_nonneg_left hgTg (show (0 : ℝ) ≤ 50 by norm_num)
    linarith [show 50 * (Real.log (1 + δ) / 50) = Real.log (1 + δ) by ring]
  have hang0 : 0 ≤ ang := by rw [hang]; split_ifs <;> norm_num
  have hd'0 : 0 < Real.log (R / R') := by linarith
  have hA : 0 ≤ C_d * (T / Real.log (R / R')) * ang := by positivity
  have hS : 0 ≤ η / 8 + η / 8 + η / 8 * (1 + Q) + (C_m * ν + η / 8) * (1 + Q) := by positivity
  have hPi := penCost_nonneg hg H hB (Real.exp (-(25 * T)))
  have hP0 : 0 ≤ c_m * g / T * excessInt g b Z x (sitesNear x c₀ (4 * R')) := by
    have := excessInt_nonneg g b Z x (sitesNear x c₀ (4 * R'))
    positivity
  have hmain := step_combine (q := q) (Nat.cast_nonneg _) hP0 hPi hA hS hδpos.le
    (min_le_left _ _) (min_le_right _ _) hκ (by linarith)
  have h1 : 2 * (C_d * (T / Real.log (R / R')) * ang) ≤
      max (2 * C_d) (2 * C_m) * (T / Real.log (R / R')) * ang := by
    have := mul_le_mul_of_nonneg_right (le_max_left (2 * C_d) (2 * C_m))
      (show (0 : ℝ) ≤ T / Real.log (R / R') * ang by positivity)
    linarith
  have h2 : 2 * C_m * ν * (1 + Q) ≤ max (2 * C_d) (2 * C_m) * ν * (1 + Q) := by
    have := mul_le_mul_of_nonneg_right (le_max_right (2 * C_d) (2 * C_m))
      (show (0 : ℝ) ≤ ν * (1 + Q) by positivity)
    linarith
  have h3 : 0 ≤ η * Q := mul_nonneg hη.le hQ0
  linarith

/-- **(iteration), stronger form** (lines 789–790). -/
theorem iteration_strong : ∀ b csep : ℝ, 0 < b → 0 < csep →
    ∃ ν₀ C c : ℝ, 0 < ν₀ ∧ 0 < C ∧ 0 < c ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ η : ℝ, 0 < η → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x →
        ∀ (c₀ : Plane) (R u R'' : ℝ) (B : Matrix (Fin m) (Fin m) ℝ)
          (W : Submodule ℝ (Fin m → ℝ)),
          Real.exp (90 / 100 * Scales.T g) ≤ R → R ≤ Real.exp (Scales.T g) →
          u ≤ Real.exp (Scales.T g / 1000) → 4 * R'' ≤ R / 2 → B.PosSemidef →
          (∀ i j, B i j ≠ 0 → dist (x i) c₀ ≤ u ∧ dist (x j) c₀ ≤ u) →
          W ≤ zeroSumOn (sitesNear x c₀ u) →
          (∀ v ∈ W, v ⬝ᵥ ((staticMat (markAt g b Z x) x - B) *ᵥ v) ≤
            -(Real.exp (-(Scales.T g / 50)) * (v ⬝ᵥ v))) →
          (Module.finrank ℝ W : ℝ) +
              c * g / Scales.T g * excessInt g b Z x (sitesNear x c₀ (4 * R'')) ≤
            (1 + η) * penCost g n b Z x B (Real.exp (-(25 * Scales.T g))) +
              (C * ν + η) * (1 + iterQ g b Z x c₀ R) := by
  intro b csep hb hcsep
  obtain ⟨ν₁, hν₁, hdel⟩ := deletion_lowFreq_strong b csep hb hcsep
  obtain ⟨ν₂, c_c, hν₂, hc_c, hcomp⟩ := compare_main b csep hb hcsep
  obtain ⟨C_m, c_m, hC_m, hc_m, hmb⟩ := matrix_bound b csep hb hcsep
  refine ⟨min ν₁ ν₂, 2 * C_m, c_m, lt_min hν₁ hν₂, by positivity, hc_m,
    fun ν hν hνle η hη => ?_⟩
  set δ := min 1 η with hδ
  have hδpos : 0 < δ := lt_min one_pos hη
  have hlog : 0 < Real.log (1 + δ) / 50 := div_pos (Real.log_pos (by linarith)) (by norm_num)
  filter_upwards [hdel ν hν (hνle.trans (min_le_left _ _)) (η / 8) (by positivity),
    hcomp ν hν (hνle.trans (min_le_right _ _)), hmb ν (η / 8) hν (by positivity),
    neg_extraErr_le b csep hb hcsep ν (η / 8) (by positivity),
    eventually_exp_neg_const_div_le hc_c (show (0 : ℝ) < η / 8 by positivity),
    eventually_g_mul_T_pow_le (k := 1) (by norm_num) hlog,
    Scales.tendsto_T.eventually_ge_atTop (max 0 (Real.log ((8 / csep + 1) ^ 2))),
    self_mem_nhdsWithin]
    with g hdelg hcompg hmbg hnegg hexpg hgTg hTg (hg : 0 < g) n Cs lam ε Z m x H c₀ R u R'' B
      W hR9 hR hu hR'' hB hBsupp hW hWq
  set T := Scales.T g with hT
  set k₀ := Real.exp (-(25 * T)) with hk₀
  set Q := iterQ g b Z x c₀ R with hQ
  set q : ℝ := (Module.finrank ℝ W : ℝ) with hq
  have hT0 : 0 ≤ T := (le_max_left _ _).trans hTg
  have hQ0 : 0 ≤ Q := iterQ_nonneg hg b Z x c₀ R
  have hk₀1 : k₀ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hR1 : 1 ≤ R := (Real.one_le_exp (by positivity)).trans hR9
  have h4R'' : 4 * R'' ≤ R := by linarith
  -- deleting the disk
  obtain ⟨J, hJ1, hJ2, hMB⟩ := hmbg n Cs lam ε Z m x H c₀ R (4 * R'') hR1 hR h4R''
  have hDL := hdelg n Cs lam ε Z m x H c₀ R u B W J hR9 hR hu hB hBsupp hW hWq hJ1 hJ2
  have hE : -extraErr g b Z x J ≤ η / 8 * (1 + Q) := hnegg n Cs lam ε Z m x H c₀ R J hR1 hR hJ2
  have hJcard : (J.card : ℝ) ≤ Real.exp (5 * T) := by
    have h1 : (J.card : ℝ) ≤ (sitesNear x c₀ (4 * R)).card := by
      exact_mod_cast Finset.card_le_card (hJ2.trans (sitesNear_mono x c₀ (by linarith)))
    have h2 : ((sitesNear x c₀ (4 * R)).card : ℝ) ≤ (8 / csep + 1) ^ 2 * Real.exp (2 * T) :=
      H.card_sitesNear_le_exp hcsep hg c₀ hR
    have h3 : (8 / csep + 1) ^ 2 ≤ Real.exp (3 * T) := by
      have hK : 0 < (8 / csep + 1) ^ 2 := by positivity
      have h5 : Real.log ((8 / csep + 1) ^ 2) ≤ 3 * T := by
        linarith [(le_max_right _ _).trans hTg]
      exact (Real.exp_log hK).symm.trans_le (Real.exp_le_exp.2 h5)
    have h4 : (8 / csep + 1) ^ 2 * Real.exp (2 * T) ≤ Real.exp (3 * T) * Real.exp (2 * T) :=
      mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    rw [← Real.exp_add, show 3 * T + 2 * T = 5 * T by ring] at h4
    linarith
  have hCM := hcompg n Cs lam ε Z m x H.local_problem H.eps_le H.cores J 0 k₀ 1 hJcard
    Matrix.isSymm_zero (fun i j h => (h rfl).elim)
    (by rw [show ∑ i, ∑ j, (0 : Matrix (Fin m) (Fin m) ℝ) i j ^ 2 = 0 by simp]; positivity)
    le_rfl hk₀1 le_rfl
  have hX : dkr (r g) (fun k => posIdx (markMat (markAt g b Z x) x k - 0) -
      subIdx (markMat (markAt g b Z x) x k) Jᶜ) k₀ 1 =
      dkr (r g) (fun k => subIdx (markMat (markAt g b Z x) x k) Finset.univ -
        subIdx (markMat (markAt g b Z x) x k) Jᶜ) k₀ 1 :=
    dkr_congr fun k _ => by rw [sub_zero, posIdx_eq_subIdx_univ (markMat_isHermitian _ _ _)]
  rw [hX] at hCM
  have hCM' := (le_abs_self _).trans hCM
  -- dividing by `k₀^r`
  have hκ : 1 ≤ k₀ ^ r g * (1 + δ) := by
    refine one_le_k0_rpow_mul hδpos ?_
    rw [pow_one] at hgTg
    have := mul_le_mul_of_nonneg_left hgTg (show (0 : ℝ) ≤ 50 by norm_num)
    linarith [show 50 * (Real.log (1 + δ) / 50) = Real.log (1 + δ) by ring]
  have hS : 0 ≤ η / 8 + η / 8 + η / 8 * (1 + Q) + (C_m * ν + η / 8) * (1 + Q) := by positivity
  have hPi := penCost_nonneg hg H hB (Real.exp (-(25 * T)))
  have hP0 : 0 ≤ c_m * g / T * excessInt g b Z x (sitesNear x c₀ (4 * R'')) := by
    have := excessInt_nonneg g b Z x (sitesNear x c₀ (4 * R''))
    positivity
  have hmain := step_combine (q := q) (A := 0) (Nat.cast_nonneg _) hP0 hPi le_rfl hS hδpos.le
    (min_le_left _ _) (min_le_right _ _) hκ (by linarith)
  have h3 : 0 ≤ η * Q := mul_nonneg hη.le hQ0
  linarith

end LTSmallExp.Local
