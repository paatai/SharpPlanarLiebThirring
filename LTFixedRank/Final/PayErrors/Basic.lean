import LTFixedRank.Tree.Export
import LTFixedRank.Analysis.FormDomain

/-!
# Elementary facts on the final units

Positivity of the momenta along an `OptSeq` (`k_pos_of_mem`, `k_le_of_le`), `0 < a_i`, `B = log(1/h) ≥ 0`, `h⁻² = e^{2B}`, and `γ B → 0` (`gamma_mul_B`, from `shallow_flat`).
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

theorem OptSeq.k_pos_of_mem (T : OptSeq j) (n : ℕ) {i : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) :
    0 < T.k n i := by
  have hadm := (T.opt n).admissible
  have hγ := T.γ_pos n
  have hanti : Antitone fun l => kSq (T.V n) l :=
    antitone_nat_of_succ_le fun l => kSq_succ_le _ l
  have hle : kSq (T.V n) j ≤ kSq (T.V n) i := hanti hij
  have htop : kSq (T.V n) i ≠ ⊤ := kSq_ne_top hγ hadm hi1
  have hpos : 0 < kSq (T.V n) i := lt_of_lt_of_le (T.opt n).top_pos hle
  unfold OptSeq.k momentum
  exact Real.sqrt_pos.2 (ENNReal.toReal_pos hpos.ne' htop)

theorem OptSeq.k_le_of_le (T : OptSeq j) (n : ℕ) {i l : ℕ} (hi1 : 1 ≤ i) (hil : i ≤ l) :
    T.k n l ≤ T.k n i := by
  have hadm := (T.opt n).admissible
  have hanti : Antitone fun l => kSq (T.V n) l :=
    antitone_nat_of_succ_le fun l => kSq_succ_le _ l
  have htop : kSq (T.V n) i ≠ ⊤ := kSq_ne_top (T.γ_pos n) hadm hi1
  unfold OptSeq.k momentum
  exact Real.sqrt_le_sqrt (ENNReal.toReal_mono htop (hanti hil))

theorem FinalStage.a_pos (n : ℕ) (i : Fin F.q) : 0 < F.a n i := by
  have := F.m_add_q
  have := i.isLt
  exact div_pos (T.k_pos_of_mem n (by omega) (by omega)) (T.k_pos_of_mem n (by omega) (by omega))

theorem FinalStage.B_nonneg (n : ℕ) : 0 ≤ F.B n := by
  unfold FinalStage.B
  exact Real.log_nonneg (by rw [le_div_iff₀ (F.h_pos n)]; simpa using F.h_le_one n)

theorem FinalStage.inv_h_sq (n : ℕ) : 1 / F.h n ^ 2 = Real.exp (2 * F.B n) := by
  unfold FinalStage.B
  have hh := F.h_pos n
  rw [mul_comm, Real.exp_mul, Real.exp_log (by positivity)]
  rw [Real.rpow_two]; field_simp

theorem OptSeq.eventually_mul_γ_lt (T : OptSeq j) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (𝔘 : Filter ℕ), K * T.γ n < ε := by
  have := T.γ_lim.const_mul K
  rw [mul_zero] at this
  exact this.eventually (Iio_mem_nhds hε)

theorem gamma_mul_B (F : FinalStage T) : IsO1 fun n => T.γ n * F.B n := by
  have h1 : Tendsto (fun n => F.h n ^ Exps.r (T.γ n)) (𝔘 : Filter ℕ) (𝓝 1) := F.shallow_flat
  have h2 : Tendsto (fun n => Real.log (F.h n ^ Exps.r (T.γ n))) (𝔘 : Filter ℕ) (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rwa [Real.log_one] at this
  have h3 := h2.const_mul (-(1 / 2))
  rw [mul_zero] at h3
  refine h3.congr fun n => ?_
  simp only [FinalStage.B, one_div, Real.log_inv]
  rw [Real.log_rpow (F.h_pos n), Exps.r]; ring

end LTFixedRank
