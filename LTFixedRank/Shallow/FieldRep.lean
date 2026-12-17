import LTFixedRank.Tree.Split.Node
import LTFixedRank.Shallow.BgFacts
import LTFixedRank.Spectral.Resolvent.AEInvariance

/-!
# The shallow fields through the top blocks

Paper, Section 6.6, first display: for the very same matrix, `ψ = (√Y)^* φ = A(a_φ) ψ` with
`‖ψ_i‖ ≤ C √γ`, and the field is recovered from its cell vectors through the background kernel.

* `ShallowCells.topBlock`: the top blocks `A_{ik}(t) = √Y_i R^𝒲_{e^t} √Y_k`, `t = log u`, against
  the full background `𝒲 = W + Z₀` (`ShallowCells.bg`). The top node of the tree carries these
  blocks.
* `FinalStage.fieldMom`: the momentum `a_φ = κ_φ / k_{m+1}` of a field in final units; for
  every shallow field `h ≤ a_φ ≤ 1`.
* `bg_kernel_bounds`: on the window, `-u²` is not an eigenvalue of `-Δ - 𝒲` and
  `0 ≤ Γ_u^𝒲 ≤ 2 G_u` on `Ω²` (small positive addition of `Z + Z₀` to the compact background
  `W₀`, `resolventKernel_add_le`).
* `field_rep`: every shallow field `φ` (index `≥ m`, counted from `0`) has cell vectors
  `ψ_i = √Y_i φ ∈ L²` with `ψ = [A_{ik}(log a_φ)] ψ`, `‖ψ_i‖ ≤ K √γ`, and
  `|φ(x)| ≤ 2 Σ_i ∫ G_{a_φ}(x - z) √Y_i(z) |ψ_i(z)| dz` for a.e. `x ∈ Ω`.

Route: the integral equation of the eigenfunction, rescaled, gives `φ = G_a * (V' φ)`; the free
resolvent lifts it to a weak `H¹` solution, and weak uniqueness for `-Δ - 𝒲 + a²` with
`V' = 𝒲 + Σ_i Y_i` gives `φ = Γ_a^𝒲 (Σ_i Y_i φ)` (`field_eq_bg`). The norm bound uses
`φ² ≤ V'^γ` (`sq_field_le`), so `∫ Y_i φ² ≤ ∫_Ω V'^p`, and the exterior price with `L_j ≥ c/γ`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j}

/-- The top blocks `A_{ik}(t) = √Y_i R^𝒲_{e^t} √Y_k` against the background `𝒲`. -/
def ShallowCells.topBlock {F : FinalStage T} (C : ShallowCells F) (n : ℕ) (i k : Fin F.q)
    (t : ℝ) : L2 →L[ℝ] L2 :=
  kernelOp volume fun x y =>
    Real.sqrt (C.Y n i x) * resolventKernel (C.bg n) (Real.exp t) x y * Real.sqrt (C.Y n k y)

/-- The momentum `a_φ = κ_φ / k_{m+1}` of the field `φ` in final units. -/
def FinalStage.fieldMom (F : FinalStage T) (n : ℕ) (φ : Fin (T.el n).M) : ℝ :=
  (T.el n).κ φ / T.k n (F.m + 1)

private theorem memLp_comp_smul_fr {c : ℝ} (hc : c ≠ 0) {f : Plane → ℝ} {p : ℝ≥0∞}
    (hf : MemLp f p volume) : MemLp (fun x => f (c • x)) p volume := by
  have : MemLp f p (Measure.map (fun x : Plane => c • x) volume) := by
    rw [Measure.map_addHaar_smul volume hc]
    exact hf.smul_measure (by simp)
  exact this.comp_of_map (measurable_const_smul c).aemeasurable

private theorem qmp_smul_fr {c : ℝ} (hc : c ≠ 0) :
    QuasiMeasurePreserving (fun x : Plane => c • x) volume volume :=
  ⟨(measurable_const_smul c).aemeasurable, by
    rw [Measure.map_addHaar_smul volume hc]; exact Measure.smul_absolutelyContinuous⟩

private theorem ae_comp_smul_fr {c : ℝ} (hc : c ≠ 0) {P : Plane → Prop} (h : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ x ∂volume, P (c • x) :=
  QuasiMeasurePreserving.ae (qmp_smul_fr hc) h

private theorem ofReal_one_add_one_fr : ENNReal.ofReal (1 + 1) = 2 := by
  rw [show (1 : ℝ) + 1 = 2 by norm_num, ENNReal.ofReal_ofNat]

private theorem kSq_one_ne_top_fr (n : ℕ) : kSq (T.V n) 1 ≠ ⊤ := by
  intro h
  have := T.normalized n
  simp [OptSeq.V] at h
  simp [momentum, h] at this

private theorem k_anti_fr (n : ℕ) {i i' : ℕ} (hi : 1 ≤ i) (hii' : i ≤ i') :
    T.k n i' ≤ T.k n i := by
  have h1 := kSq_one_ne_top_fr (T := T) n
  have hi_top : kSq (T.V n) i ≠ ⊤ := ne_top_of_le_ne_top h1 (kSq_antitone _ hi)
  exact Real.sqrt_le_sqrt (ENNReal.toReal_mono hi_top (kSq_antitone _ hii'))

private theorem k_top_pos_fr (n : ℕ) (hj : 1 ≤ j) : 0 < T.k n j := by
  have hfin : kSq (T.V n) j ≠ ⊤ := ne_top_of_le_ne_top (kSq_one_ne_top_fr n) (kSq_antitone _ hj)
  exact Real.sqrt_pos.2 (ENNReal.toReal_pos (T.opt n).top_pos.ne' hfin)

private theorem eventually_gamma_le_fr (T : OptSeq j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ ε :=
  T.γ_lim (Iic_mem_nhds hε)

namespace FinalStage

private theorem one_le_j_fr (F : FinalStage T) : 1 ≤ j := by
  have := F.m_add_q; have := F.one_le_q; omega

variable (F : FinalStage T)

private theorem unit_pos_fr (n : ℕ) : 0 < T.k n (F.m + 1) :=
  (k_top_pos_fr n F.one_le_j_fr).trans_le
    (k_anti_fr n (by omega) (by have := F.m_add_q; have := F.one_le_q; omega))

private theorem h_pos_fr (n : ℕ) : 0 < F.h n :=
  div_pos (k_top_pos_fr n F.one_le_j_fr) (F.unit_pos_fr n)

private theorem dominated_fr {f : Plane → ℝ} (n : ℕ) (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (hle : ∀ x, f x ≤ F.V' n x) :
    Integrable f ∧ (∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂volume, f x ≤ M) ∧ MemLp f 2 ∧
      MemLp f (ENNReal.ofReal (1 + T.γ n)) :=
  F.dominated_V' n hf h0 hle

private theorem W₀_add_U₀_fr (n : ℕ) : F.W₀ n + F.U₀ n = F.V' n :=
  Set.indicator_compl_add_self _ _

private theorem V'_apply_fr (n : ℕ) (x : Plane) :
    F.V' n x = (T.k n (F.m + 1))⁻¹ ^ 2 * T.V n ((T.k n (F.m + 1))⁻¹ • x) := by
  rw [F.V'_eq n, rescale, zero_add]

private theorem noEigenAt_of_gap_fr {W : Plane → ℝ} {u : ℝ} (hu : 0 < u)
    (h : ∀ i, 1 ≤ i → kSq W i = 0 ∨ ENNReal.ofReal (4 * u ^ 2) ≤ kSq W i) : NoEigenAt W u := by
  intro i hi heq
  rcases h i hi with h0 | h4
  · rw [h0] at heq
    have := (ENNReal.ofReal_eq_zero.1 heq.symm)
    nlinarith
  · rw [heq, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
    nlinarith

end FinalStage

namespace ShallowCells

variable {F : FinalStage T} (C : ShallowCells F)

private theorem Y_le_fr (n : ℕ) (i : Fin F.q) (x : Plane) : C.Y n i x ≤ F.U n x := by
  rw [C.Y_eq]; exact Set.indicator_le_self' (fun x _ => (F.U_nonneg' n x)) x

private theorem Y_eq_zero_of_notMem_fr (n : ℕ) (i : Fin F.q) {x : Plane} (hx : x ∉ F.Ω n) :
    C.Y n i x = 0 := by
  rw [C.Y_eq]
  exact Set.indicator_of_notMem (s := closedBall (C.x n i) (2 * C.rad n) ∩ F.Ω n)
    (fun h => hx h.2) _

private theorem sum_Y_le_fr (n : ℕ) (x : Plane) : ∑ i, C.Y n i x ≤ F.U n x := by
  by_cases h : ∃ i, x ∈ closedBall (C.x n i) (2 * C.rad n)
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)]
    · exact C.Y_le_fr n i x
    · rw [C.Y_eq]
      exact Set.indicator_of_notMem (s := closedBall (C.x n k) (2 * C.rad n) ∩ F.Ω n)
        (fun hm => Set.disjoint_left.1 (C.disjoint n hk) hm.1 hi) _
  · push Not at h
    rw [Finset.sum_eq_zero fun i _ => by
      rw [C.Y_eq]
      exact Set.indicator_of_notMem (s := closedBall (C.x n i) (2 * C.rad n) ∩ F.Ω n)
        (fun hm => h i hm.1) _]
    exact F.U_nonneg' n x

private theorem bg_add_sum_Y_fr (n : ℕ) : C.bg n + ∑ i, C.Y n i = F.V' n := by
  rw [← F.W₀_add_U₀_fr n]
  simp only [bg, FinalStage.W, FinalStage.U]; abel

private theorem bg_measurable_fr (n : ℕ) : Measurable (C.bg n) := C.bg_measurable n

private theorem bg_nonneg_fr (n : ℕ) (x : Plane) : 0 ≤ C.bg n x := C.bg_nonneg n x

private theorem bg_le_fr (n : ℕ) (x : Plane) : C.bg n x ≤ F.V' n x := C.bg_le_V' n x

end ShallowCells

namespace FinalStage

variable (F : FinalStage T)

/-- The constant of the field: `F'_i(x) = c_i e_i(s₀⁻¹ x)`. -/
private def fieldConst_fr (n : ℕ) (i : Fin (T.el n).M) : ℝ :=
  T.k n (F.m + 1) ^ (-T.γ n) * (Real.sqrt ((T.el n).w i * T.γ n /
    (Exps.p (T.γ n) * (L j (T.γ n)).toReal)) * (T.el n).κ i ^ (T.γ n - 1))

private theorem field_apply_fr (n : ℕ) (i : Fin (T.el n).M) (x : Plane) :
    F.field n i x = F.fieldConst_fr n i * toL2 ((T.el n).e i) ((T.k n (F.m + 1))⁻¹ • x) := by
  simp only [field, elField, fieldConst_fr]; ring

theorem field_memLp (n : ℕ) (i : Fin (T.el n).M) : MemLp (F.field n i) 2 := by
  have : F.field n i =
      fun x => F.fieldConst_fr n i * toL2 ((T.el n).e i) ((T.k n (F.m + 1))⁻¹ • x) :=
    funext (F.field_apply_fr n i)
  rw [this]
  exact (memLp_comp_smul_fr (inv_ne_zero (F.unit_pos_fr n).ne') (Lp.memLp _)).const_mul _

private theorem freeKernel_smul_sub_fr {s κ : ℝ} (hs : 0 < s) (x z : Plane) :
    freeKernel (κ / s) (x - s • z) = freeKernel κ (s⁻¹ • x - z) := by
  unfold freeKernel
  have : x - s • z = s • (s⁻¹ • x - z) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  rw [this, norm_smul, Real.norm_of_nonneg hs.le]
  congr 2; field_simp

/-- The field equation in final units: `φ = G_{a_φ} * (V' φ)`. -/
theorem field_integral_eq (n : ℕ) (i : Fin (T.el n).M) :
    F.field n i =ᵐ[volume] fun x =>
      ∫ z, freeKernel (F.fieldMom n i) (x - z) * (F.V' n z * F.field n i z) := by
  have hs := F.unit_pos_fr n
  set s := T.k n (F.m + 1)
  have hE := elData_integral_eq (T.γ_pos n) (T.el n) i
  filter_upwards [ae_comp_smul_fr (inv_ne_zero hs.ne') hE] with x hx
  set e : Plane → ℝ := (toL2 ((T.el n).e i) : Plane → ℝ)
  set c := F.fieldConst_fr n i
  set κ := (T.el n).κ i
  have key : ∀ z, freeKernel (F.fieldMom n i) (x - s • z) * (F.V' n (s • z) * F.field n i (s • z)) =
      (s ^ 2)⁻¹ * c * (freeKernel κ (s⁻¹ • x - z) * ((T.opt n).V z * e z)) := fun z => by
    rw [F.field_apply_fr, F.V'_apply_fr, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    unfold fieldMom
    rw [freeKernel_smul_sub_fr hs]
    simp only [OptSeq.V, inv_pow]; ring
  have hint := integral_smul_comp_eq hs
    (fun z => freeKernel (F.fieldMom n i) (x - z) * (F.V' n z * F.field n i z))
  simp only [key] at hint
  rw [integral_const_mul] at hint
  rw [F.field_apply_fr]
  change c * e (s⁻¹ • x) = _
  rw [hx]
  have hs2 : (s ^ 2) ≠ 0 := by positivity
  rw [mul_assoc] at hint
  exact mul_left_cancel₀ (inv_ne_zero hs2) hint

/-- `φ² ≤ V'^γ`: each field is dominated by the potential through `(EL)`. -/
theorem sq_field_le (n : ℕ) (i : Fin (T.el n).M) :
    ∀ᵐ x ∂volume, F.field n i x ^ 2 ≤ F.V' n x ^ T.γ n := by
  have hs := F.unit_pos_fr n
  set s := T.k n (F.m + 1)
  have hγ := T.γ_pos n
  filter_upwards [ae_comp_smul_fr (inv_ne_zero hs.ne') (sum_sq_elField hγ (T.el n))] with x hx
  have hfi : ∀ k, F.field n k x = s ^ (-T.γ n) * elField (T.el n) k (s⁻¹ • x) := fun k => rfl
  have hV0 := (T.opt n).admissible.2.1 (s⁻¹ • x)
  calc F.field n i x ^ 2 ≤ ∑ k, F.field n k x ^ 2 :=
        Finset.single_le_sum (f := fun k => F.field n k x ^ 2) (fun k _ => sq_nonneg _)
          (Finset.mem_univ i)
    _ = (s ^ (-T.γ n)) ^ 2 * ∑ k, elField (T.el n) k (s⁻¹ • x) ^ 2 := by
        rw [Finset.mul_sum]; simp only [hfi, mul_pow]
    _ = (s ^ (-T.γ n)) ^ 2 * (T.opt n).V (s⁻¹ • x) ^ T.γ n := by rw [← hx]
    _ = F.V' n x ^ T.γ n := by
        rw [F.V'_apply_fr]
        show _ = ((s)⁻¹ ^ 2 * (T.opt n).V (s⁻¹ • x)) ^ T.γ n
        rw [Real.mul_rpow (by positivity) hV0]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hs.le,
          ← Real.rpow_mul (by positivity), Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]
        congr 1; push_cast; ring

end FinalStage

private theorem enorm_sq_rpow_half_fr (a : ℝ≥0∞) : (a ^ 2) ^ (1 / 2 : ℝ) = a := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- Multiplying a bounded kernel by a.e. bounded functions of each variable keeps it bounded. -/
theorem IsBoundedKernel.mul_mul {k : Plane → Plane → ℝ} (hk : IsBoundedKernel volume k)
    {a b : Plane → ℝ} (ha : Measurable a) (hb : Measurable b) {Ma Mb : ℝ}
    (hMa : ∀ᵐ x ∂volume, |a x| ≤ Ma) (hMb : ∀ᵐ x ∂volume, |b x| ≤ Mb) :
    IsBoundedKernel volume (fun x y => a x * k x y * b y) := by
  obtain ⟨Ck, hCk⟩ := hk.exists_bound
  refine ⟨((ha.comp measurable_fst).aestronglyMeasurable.mul hk.aestronglyMeasurable).mul
    (hb.comp measurable_snd).aestronglyMeasurable, Ck * Ma.toNNReal * Mb.toNNReal, ?_⟩
  intro f g hf hg
  have hga : AEMeasurable (fun x => g x * ‖a x‖ₑ) volume := hg.mul ha.eNorm.aemeasurable
  have hbf : AEMeasurable (fun y => ‖b y‖ₑ * f y) volume := hb.eNorm.aemeasurable.mul hf
  have h1 := hCk (fun y => ‖b y‖ₑ * f y) (fun x => g x * ‖a x‖ₑ) hbf hga
  have e1 : ∀ x y, g x * ‖a x * k x y * b y‖ₑ * f y =
      g x * ‖a x‖ₑ * ‖k x y‖ₑ * (‖b y‖ₑ * f y) := fun x y => by
    rw [eNorm_mul, eNorm_mul]; ring
  simp only [e1]
  refine h1.trans ?_
  have hA : ∫⁻ x, (g x * ‖a x‖ₑ) ^ 2 ≤ ENNReal.ofReal Ma ^ 2 * ∫⁻ x, g x ^ 2 := by
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono_ae ?_
    filter_upwards [hMa] with x hx
    rw [mul_pow, mul_comm]
    gcongr
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hx
  have hB : ∫⁻ y, (‖b y‖ₑ * f y) ^ 2 ≤ ENNReal.ofReal Mb ^ 2 * ∫⁻ y, f y ^ 2 := by
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono_ae ?_
    filter_upwards [hMb] with x hx
    rw [mul_pow]
    gcongr
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hx
  calc (Ck : ℝ≥0∞) * (∫⁻ x, (g x * ‖a x‖ₑ) ^ 2) ^ (1 / 2 : ℝ) *
        (∫⁻ y, (‖b y‖ₑ * f y) ^ 2) ^ (1 / 2 : ℝ)
      ≤ Ck * (ENNReal.ofReal Ma ^ 2 * ∫⁻ x, g x ^ 2) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal Mb ^ 2 * ∫⁻ y, f y ^ 2) ^ (1 / 2 : ℝ) := by
        gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          enorm_sq_rpow_half_fr, enorm_sq_rpow_half_fr]
        simp only [ENNReal.coe_mul, ENNReal.ofReal]
        ring

theorem blockOp_univ_apply {q : ℕ} (A : Fin q → Fin q → L2 →L[ℝ] L2) (ψ : SiteSpace q)
    (i : Fin q) : blockOp A Finset.univ ψ i = ∑ k, A i k (ψ k) := by
  simp [blockOp, Pi.single_apply]

private theorem Lp_coeFn_sum_fr {ι : Type*} (s : Finset ι) (f : ι → L2) :
    ((∑ i ∈ s, f i : L2) : Plane → ℝ) =ᵐ[volume] fun x => ∑ i ∈ s, (f i : Plane → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure Plane)] with x hx
    rw [Finset.sum_empty, Finset.sum_empty, hx]; rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

private theorem memLp_mul_of_ae_bdd_fr {f b : Plane → ℝ} (hf : MemLp f 2) (hb : Measurable b)
    {M : ℝ}
    (hbM : ∀ᵐ x ∂volume, |b x| ≤ M) : MemLp (fun x => b x * f x) 2 := by
  refine (hf.const_mul M).of_le (hb.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [hbM] with x hx
  rw [norm_mul, norm_mul, Real.norm_eq_abs]
  have hM : 0 ≤ M := (abs_nonneg _).trans hx
  rw [Real.norm_of_nonneg hM]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private theorem L_one_le_fr {γ : ℝ} : ∀ i : ℕ, 1 ≤ i → L 1 γ ≤ L i γ := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (by simpa using L_pred_le (k + 1) γ)

namespace FinalStage

variable (F : FinalStage T)

theorem fieldMom_pos (n : ℕ) (φ : Fin (T.el n).M) : 0 < F.fieldMom n φ :=
  div_pos ((T.el n).κ_pos φ) (F.unit_pos_fr n)

omit F in
private theorem top_le_kappa_fr (n : ℕ) (φ : Fin (T.el n).M) : T.k n j ≤ (T.el n).κ φ := by
  rcases lt_or_ge (φ : ℕ) j with h | h
  · rw [(T.el n).κ_eq φ h]; exact k_anti_fr n (by omega) (by omega)
  · rw [(T.el n).κ_top φ h]; rfl

private theorem kappa_le_unit_fr (n : ℕ) (φ : Fin (T.el n).M) (hφ : F.m ≤ (φ : ℕ)) :
    (T.el n).κ φ ≤ T.k n (F.m + 1) := by
  rcases lt_or_ge (φ : ℕ) j with h | h
  · rw [(T.el n).κ_eq φ h]; exact k_anti_fr n (by omega) (by omega)
  · rw [(T.el n).κ_top φ h]
    exact k_anti_fr n (by omega) (by have := F.m_add_q; have := F.one_le_q; omega)

theorem h_le_fieldMom (n : ℕ) (φ : Fin (T.el n).M) : F.h n ≤ F.fieldMom n φ :=
  div_le_div_of_nonneg_right (top_le_kappa_fr n φ) (F.unit_pos_fr n).le

theorem fieldMom_le_one (n : ℕ) (φ : Fin (T.el n).M) (hφ : F.m ≤ (φ : ℕ)) :
    F.fieldMom n φ ≤ 1 :=
  div_le_one_of_le₀ (F.kappa_le_unit_fr n φ hφ) (F.unit_pos_fr n).le

theorem fieldMom_mem_window (n : ℕ) (φ : Fin (T.el n).M) (hφ : F.m ≤ (φ : ℕ)) :
    F.fieldMom n φ ∈ shallowWindow (T.γ n) (F.h n) := by
  have hh := F.h_pos_fr n
  have hγ := T.γ_pos n
  have hh1 : F.h n ≤ 1 := (F.h_le_fieldMom n φ).trans (F.fieldMom_le_one n φ hφ)
  have e1 : Real.exp (-(T.γ n ^ (-(1 / 2 : ℝ)))) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have e2 : 1 ≤ Real.exp (T.γ n ^ (-(1 / 2 : ℝ))) := Real.one_le_exp (by positivity)
  constructor
  · refine le_trans ?_ (F.h_le_fieldMom n φ)
    have : F.h n ^ 2 ≤ F.h n := by nlinarith
    nlinarith [Real.exp_pos (-(T.γ n ^ (-(1 / 2 : ℝ))))]
  · refine (F.fieldMom_le_one n φ hφ).trans ?_
    have : 1 ≤ (F.h n)⁻¹ := one_le_inv₀ hh |>.2 hh1
    nlinarith

end FinalStage

private theorem inner_L2_eq_fr (g v : L2) : ⟪g, v⟫_ℝ = ∫ x, g x * v x := by
  rw [MeasureTheory.L2.inner_def]
  congr 1; ext x
  rw [real_inner_eq_re_inner, RCLike.inner_apply]; simp [mul_comm]

/-- The representation `φ = Γ^𝒲 (Σ_i Y_i φ)` of a shallow field. -/
theorem field_eq_bg {F : FinalStage T} (C : ShallowCells F) (n : ℕ) (φ : Fin (T.el n).M)
    (hne : NoEigenAt (C.bg n) (F.fieldMom n φ)) :
    IsBoundedKernel volume (resolventKernel (C.bg n) (F.fieldMom n φ)) ∧
    ∀ᵐ x ∂volume, F.field n φ x =
      ∫ z, resolventKernel (C.bg n) (F.fieldMom n φ) x z * ((∑ i, C.Y n i z) * F.field n φ z) := by
  set a := F.fieldMom n φ
  have ha : 0 < a := F.fieldMom_pos n φ
  set f := F.field n φ
  have hf2 : MemLp f 2 := F.field_memLp n φ
  obtain ⟨hVi, ⟨M, hM0, hM⟩, -, -⟩ := F.dominated_fr n (F.V'_measurable n) (F.V'_nonneg n)
    (fun _ => le_rfl)
  have hgm : MemLp (fun x => F.V' n x * f x) 2 := memLp_mul_of_ae_bdd_fr hf2 (F.V'_measurable n)
    (by filter_upwards [hM] with x hx; rwa [abs_of_nonneg (F.V'_nonneg n x)])
  have hYm : Measurable fun z => ∑ i, C.Y n i z :=
    Finset.measurable_sum _ fun i _ => C.Y_measurable n i
  have hYle : ∀ z, ∑ i, C.Y n i z ≤ F.V' n z := fun z =>
    (C.sum_Y_le_fr n z).trans (F.U_le_V' n z)
  have hY0 : ∀ z, 0 ≤ ∑ i, C.Y n i z := fun z =>
    Finset.sum_nonneg fun i _ => C.Y_nonneg n i z
  have hhm : MemLp (fun x => (∑ i, C.Y n i x) * f x) 2 := memLp_mul_of_ae_bdd_fr hf2 hYm
    (by filter_upwards [hM] with x hx; rw [abs_of_nonneg (hY0 x)]; exact (hYle x).trans hx)
  have hNo0 : NoEigenAt 0 a := FinalStage.noEigenAt_of_gap_fr ha fun i hi =>
    Or.inl (le_antisymm (kSq_zero_one ▸ kSq_antitone 0 hi) bot_le)
  have h0m : MemLp (0 : Plane → ℝ) (ENNReal.ofReal (1 + 1)) := MemLp.zero
  obtain ⟨w, hw1, hw2⟩ := resolvent_spec one_pos h0m measurable_const (fun _ => le_rfl) ha hNo0
    (hgm.toLp _)
  obtain ⟨hk0, hk0op⟩ := kernelOp_resolventKernel one_pos h0m (integrable_zero _ _ _)
    measurable_const (fun _ => le_rfl) ha hNo0
  have hwf : (toL2 w : Plane → ℝ) =ᵐ[volume] f := by
    rw [hw1, ← hk0op]
    filter_upwards [kernelOp_ae_eq hk0 (hgm.toLp _), Measure.ae_ae_of_ae_prod
      (resolventKernel_zero ha), F.field_integral_eq n φ] with x hx hx0 hfx
    rw [hx, kernelApply, show f x = _ from hfx]
    refine integral_congr_ae ?_
    filter_upwards [hx0, hgm.coeFn_toLp] with y hy hgy
    rw [hy, hgy]
  obtain ⟨hbgi, ⟨Mb, -, hMb⟩, -, -⟩ := F.dominated_fr n (C.bg_measurable_fr n) (C.bg_nonneg_fr n)
    (C.bg_le_fr n)
  have hbgm : MemLp (C.bg n) (ENNReal.ofReal (1 + 1)) := by
    rw [ofReal_one_add_one_fr]
    exact (F.dominated_fr n (C.bg_measurable_fr n) (C.bg_nonneg_fr n) (C.bg_le_fr n)).2.2.1
  have hweak : ∀ v : H1, innerU a w v - formV (C.bg n) w v = ⟪hhm.toLp _, toL2 v⟫_ℝ := by
    intro v
    have h1 := hw2 v
    have hf0 : formV 0 w v = 0 := by
      rw [formV_apply (formBounded_of_memLp (V := (0 : Plane → ℝ)) one_pos measurable_zero h0m)]
      simp
    rw [hf0, sub_zero] at h1
    rw [h1, formV_apply (formBounded_of_memLp one_pos (C.bg_measurable_fr n) hbgm), inner_L2_eq_fr,
      inner_L2_eq_fr]
    have hv2 : MemLp (toL2 v : Plane → ℝ) 2 := Lp.memLp _
    have hfv : Integrable (fun x => f x * toL2 v x) := hf2.integrable_mul hv2
    have i1 : Integrable fun x => F.V' n x * (f x * toL2 v x) :=
      hfv.bdd_mul (F.V'_measurable n).aestronglyMeasurable
        (by filter_upwards [hM] with x hx; rwa [Real.norm_of_nonneg (F.V'_nonneg n x)])
    have i2 : Integrable fun x => C.bg n x * (f x * toL2 v x) :=
      hfv.bdd_mul (C.bg_measurable_fr n).aestronglyMeasurable
        (by filter_upwards [hMb] with x hx; rwa [Real.norm_of_nonneg (C.bg_nonneg_fr n x)])
    have e1 : (fun x => (hgm.toLp _ : Plane → ℝ) x * toL2 v x) =ᵐ[volume]
        fun x => F.V' n x * (f x * toL2 v x) := by
      filter_upwards [hgm.coeFn_toLp] with x hx; rw [hx]; ring
    have e2 : (fun x => C.bg n x * toL2 w x * toL2 v x) =ᵐ[volume]
        fun x => C.bg n x * (f x * toL2 v x) := by
      filter_upwards [hwf] with x hx; rw [hx]; ring
    have e3 : (fun x => (hhm.toLp _ : Plane → ℝ) x * toL2 v x) =ᵐ[volume]
        fun x => (∑ i, C.Y n i x) * (f x * toL2 v x) := by
      filter_upwards [hhm.coeFn_toLp] with x hx; rw [hx]; ring
    rw [integral_congr_ae e1, integral_congr_ae e2, integral_congr_ae e3, ← integral_sub i1 i2]
    congr 1; ext x
    have := congrFun (C.bg_add_sum_Y_fr n) x
    simp only [Pi.add_apply, Finset.sum_apply] at this
    rw [← this]; ring
  have hres :=
    resolvent_eq_of_weak one_pos hbgm (C.bg_measurable_fr n) (C.bg_nonneg_fr n) ha hne hweak
  obtain ⟨hkb, hkbop⟩ := kernelOp_resolventKernel one_pos hbgm hbgi (C.bg_measurable_fr n)
    (C.bg_nonneg_fr n) ha hne
  refine ⟨hkb, ?_⟩
  filter_upwards [hwf, kernelOp_ae_eq hkb (hhm.toLp _)] with x h1 h2
  rw [← h1, hres, ← hkbop, h2, kernelApply]
  refine integral_congr_ae ?_
  filter_upwards [hhm.coeFn_toLp] with y hy
  rw [hy]

theorem field_rep {F : FinalStage T} (C : ShallowCells F) : ∃ K : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ φ : Fin (T.el n).M, F.m ≤ (φ : ℕ) → ∃ ψ : SiteSpace F.q,
      (∀ i, (ψ i : Plane → ℝ) =ᵐ[volume] fun x => Real.sqrt (C.Y n i x) * F.field n φ x) ∧
      blockOp (fun i k => C.topBlock n i k (Real.log (F.fieldMom n φ))) Finset.univ ψ = ψ ∧
      (∀ i, ‖ψ i‖ ≤ K * Real.sqrt (T.γ n)) ∧
      ∀ᵐ x ∂volume, x ∈ F.Ω n →
        ENNReal.ofReal |F.field n φ x| ≤ 2 * ∑ i, ∫⁻ z, ENNReal.ofReal
          (freeKernel (F.fieldMom n φ) (x - z) * Real.sqrt (C.Y n i z) *
            |(ψ i : Plane → ℝ) z|) := by
  obtain ⟨cL, hcL, hL1⟩ := L1_lower
  refine ⟨Real.sqrt ((F.q + 1) / cL), ?_⟩
  filter_upwards [bg_kernel_bounds C, F.exterior_price 1 one_pos, eventually_gamma_le_fr T one_pos]
    with n hbk hprice hγ1 φ hφ
  have hγ := T.γ_pos n
  set a := F.fieldMom n φ with ha_def
  have ha : 0 < a := F.fieldMom_pos n φ
  obtain ⟨hne, hker⟩ := hbk a (F.fieldMom_mem_window n φ hφ)
  obtain ⟨hkb, hstar⟩ := field_eq_bg C n φ hne
  set f := F.field n φ
  have hf2 : MemLp f 2 := F.field_memLp n φ
  obtain ⟨-, ⟨M, hM0, hM⟩, -, hVp⟩ := F.dominated_fr n (F.V'_measurable n) (F.V'_nonneg n)
    (fun _ => le_rfl)
  have hYle : ∀ i z, C.Y n i z ≤ F.V' n z := fun i z => (C.Y_le_U n i z).trans (F.U_le_V' n z)
  have hsqY : ∀ i, ∀ᵐ z ∂volume, |Real.sqrt (C.Y n i z)| ≤ Real.sqrt M := fun i => by
    filter_upwards [hM] with z hz
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt ((hYle i z).trans hz)
  have hsqm : ∀ i, Measurable fun z => Real.sqrt (C.Y n i z) := fun i => (C.Y_measurable n i).sqrt
  have hψm : ∀ i, MemLp (fun x => Real.sqrt (C.Y n i x) * f x) 2 := fun i =>
    memLp_mul_of_ae_bdd_fr hf2 (hsqm i) (hsqY i)
  have hYf : ∀ i, MemLp (fun x => C.Y n i x * f x) 2 := fun i =>
    memLp_mul_of_ae_bdd_fr hf2 (C.Y_measurable n i) (by
      filter_upwards [hM] with z hz
      rw [abs_of_nonneg (C.Y_nonneg n i z)]; exact (hYle i z).trans hz)
  let ψ : SiteSpace F.q := WithLp.toLp 2 fun i => (hψm i).toLp _
  have hψ : ∀ i, (ψ i : Plane → ℝ) =ᵐ[volume] fun x => Real.sqrt (C.Y n i x) * f x :=
    fun i => (hψm i).coeFn_toLp
  refine ⟨ψ, hψ, ?_, ?_, ?_⟩
  · have hk : ∀ i k, IsBoundedKernel volume fun x y =>
        Real.sqrt (C.Y n i x) * resolventKernel (C.bg n) a x y * Real.sqrt (C.Y n k y) :=
      fun i k => hkb.mul_mul (hsqm i) (hsqm k) (hsqY i) (hsqY k)
    have hint : ∀ᵐ x ∂volume, ∀ k,
        Integrable fun z => resolventKernel (C.bg n) a x z * (C.Y n k z * f z) := by
      rw [ae_all_iff]; intro k
      obtain ⟨Cb, hCb⟩ := hkb.exists_bound
      exact ae_integrable_kernel hkb.aestronglyMeasurable hCb (hYf k)
    ext i : 1
    rw [blockOp_univ_apply]
    refine Lp.ext ?_
    have hA : ∀ k, (C.topBlock n i k (Real.log a) (ψ k) : Plane → ℝ) =ᵐ[volume] fun x =>
        Real.sqrt (C.Y n i x) * ∫ z, resolventKernel (C.bg n) a x z * (C.Y n k z * f z) := by
      intro k
      simp only [ShallowCells.topBlock, Real.exp_log ha]
      filter_upwards [kernelOp_ae_eq (hk i k) (ψ k)] with x hx
      rw [hx, kernelApply, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hψ k] with z hz
      rw [hz]
      linear_combination (Real.sqrt (C.Y n i x) * resolventKernel (C.bg n) a x z * f z) *
        Real.mul_self_sqrt (C.Y_nonneg n k z)
    filter_upwards [Lp_coeFn_sum_fr _ _, ae_all_iff.2 hA, hint, hstar, hψ i] with x h1 h2 h3 h4 h5
    rw [h1, h5]
    simp only [h2]
    rw [← Finset.mul_sum, ← integral_finsetSum _ (fun k _ => h3 k), show f x = _ from h4]
    congr 2; ext z
    rw [Finset.sum_mul, Finset.mul_sum]
  · intro i
    have hnorm : ‖ψ i‖ ^ 2 = ∫ x, C.Y n i x * f x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_L2_eq_fr]
      refine integral_congr_ae ?_
      filter_upwards [hψ i] with x hx
      rw [hx]
      linear_combination (f x ^ 2) * Real.mul_self_sqrt (C.Y_nonneg n i x)
    have hp : Exps.p (T.γ n) = 1 + T.γ n := rfl
    have hVpi : Integrable fun x => (F.Ω n).indicator (fun x => F.V' n x ^ Exps.p (T.γ n)) x := by
      have h := hVp.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal (by linarith)] at h
      refine (h.congr (Eventually.of_forall fun x => ?_)).indicator (F.Ω_meas n)
      simp only [Real.norm_of_nonneg (F.V'_nonneg n x), hp]
    have hYi : Integrable fun x => C.Y n i x * f x ^ 2 :=
      hf2.integrable_sq.bdd_mul (C.Y_measurable n i).aestronglyMeasurable (by
        filter_upwards [hM] with z hz
        rw [Real.norm_of_nonneg (C.Y_nonneg n i z)]; exact (hYle i z).trans hz)
    have hle : ∫ x, C.Y n i x * f x ^ 2 ≤ potInt (T.γ n) (F.V' n) (F.Ω n) := by
      rw [potInt, ← integral_indicator (F.Ω_meas n)]
      refine integral_mono_ae hYi hVpi ?_
      filter_upwards [F.sq_field_le n φ] with x hx
      by_cases hxΩ : x ∈ F.Ω n
      · rw [Set.indicator_of_mem hxΩ, hp, Real.rpow_add' (F.V'_nonneg n x) (by linarith),
          Real.rpow_one]
        exact mul_le_mul (hYle i x) hx (sq_nonneg _) (F.V'_nonneg n x)
      · rw [Set.indicator_of_notMem hxΩ, C.Y_eq_zero_of_notMem_fr n i hxΩ, zero_mul]
    have hsum : ∑ i ∈ Finset.Ioc F.m j, (T.k n i / T.k n (F.m + 1)) ^ Exps.r (T.γ n) ≤ F.q := by
      calc _ ≤ ∑ i ∈ Finset.Ioc F.m j, (1 : ℝ) := Finset.sum_le_sum fun i hi => by
            rw [Finset.mem_Ioc] at hi
            refine Real.rpow_le_one (div_nonneg (Real.sqrt_nonneg _) (F.unit_pos_fr n).le)
              (div_le_one_of_le₀ (k_anti_fr n (by omega) (by omega)) (F.unit_pos_fr n).le)
              (by unfold Exps.r; positivity)
        _ = F.q := by
            rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
            have := F.m_add_q
            norm_cast; omega
    have hLj : cL / T.γ n ≤ (L j (T.γ n)).toReal :=
      (hL1 _ hγ hγ1).trans (ENNReal.toReal_mono (L_ne_top hγ j) (L_one_le_fr j F.one_le_j_fr))
    have hP0 : 0 ≤ ‖ψ i‖ ^ 2 := sq_nonneg _
    have hPb : ‖ψ i‖ ^ 2 ≤ (F.q + 1) / cL * T.γ n := by
      have h1 : cL / T.γ n * potInt (T.γ n) (F.V' n) (F.Ω n) ≤ F.q + 1 := by
        refine le_trans (mul_le_mul_of_nonneg_right hLj ?_) (hprice.trans (by linarith))
        linarith [hnorm ▸ hP0, hle]
      have h2 : potInt (T.γ n) (F.V' n) (F.Ω n) ≤ (F.q + 1) / cL * T.γ n := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hcL]
        rw [div_mul_eq_mul_div, div_le_iff₀ hγ] at h1
        linarith
      linarith [hnorm ▸ hle]
    rw [← Real.sqrt_mul (by positivity)]
    calc ‖ψ i‖ = |‖ψ i‖| := (abs_of_nonneg (norm_nonneg _)).symm
      _ ≤ _ := Real.abs_le_sqrt hPb
  · have hk2 := Measure.ae_ae_of_ae_prod hker
    filter_upwards [hstar, hk2] with x hx hxz hxΩ
    have hmeas : ∀ i, AEMeasurable (fun z => ENNReal.ofReal (freeKernel a (x - z) *
        Real.sqrt (C.Y n i z) * |(ψ i : Plane → ℝ) z|)) volume := fun i =>
      ((((measurable_freeKernel a).comp (measurable_const.sub measurable_id)).mul (hsqm i)).mul
        (Lp.stronglyMeasurable (ψ i)).measurable.abs).ennreal_ofReal.aemeasurable
    have hsum : ∀ᵐ z ∂volume, ∑ i, ENNReal.ofReal (freeKernel a (x - z) *
        Real.sqrt (C.Y n i z) * |(ψ i : Plane → ℝ) z|) =
        ENNReal.ofReal (freeKernel a (x - z) * ((∑ i, C.Y n i z) * |f z|)) := by
      filter_upwards [ae_all_iff.2 hψ] with z hz
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by
        have := freeKernel_nonneg a (x - z); positivity)]
      congr 1
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hz i, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      linear_combination (freeKernel a (x - z) * |f z|) * Real.mul_self_sqrt (C.Y_nonneg n i z)
    rw [show f x = _ from hx, ← Real.eNorm_eq_ofReal_abs]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← lintegral_finsetSum' _ (fun i _ => hmeas i), ← lintegral_const_mul' 2 _ (by simp)]
    refine lintegral_mono_ae ?_
    filter_upwards [hxz, hsum] with z hz hs
    have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (freeKernel a (x - z) * ((∑ i, C.Y n i z) * |f z|)) =
        ENNReal.ofReal (2 * (freeKernel a (x - z) * ((∑ i, C.Y n i z) * |f z|))) := by
      rw [ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_ofNat]
    rw [hs, h2, Real.eNorm_eq_ofReal_abs]
    apply ENNReal.ofReal_le_ofReal
    have hY0 : 0 ≤ ∑ i, C.Y n i z := Finset.sum_nonneg fun i _ => C.Y_nonneg n i z
    by_cases hzΩ : z ∈ F.Ω n
    · obtain ⟨h0, h2⟩ := hz hxΩ hzΩ
      rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg hY0]
      have := mul_nonneg hY0 (abs_nonneg (f z))
      nlinarith
    · have : ∑ i, C.Y n i z = 0 :=
        Finset.sum_eq_zero fun i _ => C.Y_eq_zero_of_notMem_fr n i hzΩ
      simp [this]

end LTFixedRank
