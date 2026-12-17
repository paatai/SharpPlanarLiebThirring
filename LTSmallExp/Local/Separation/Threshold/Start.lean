import LTSmallExp.Local.Separation.Threshold.Tail
import LTSmallExp.Local.Separation.Threshold.StartClip
import LTSmallExp.Local.Separation.Threshold.StartScale
import LTSmallExp.Local.Separation.Rough
import LTSmallExp.Local.Separation.Static

/-!
# The start of the threshold argument (paper, lines 968–971)

Plan: `docs/blueprint/local-separation.md` §2, step 3. For a collection `I ⊆ J(2R)` around a
site, with `R = e^{.6T'}` and the clipping level `U = C_U (log T')²`,
`G(-.30T') = ∫_{-.30T'}^∞ e^{rz} H_I(z) dz ≤ 2T'^{20}`.

For `|I| ≤ 1` the excess vanishes. For `|I| ≥ 2` every site of `I` has another site of `I` within
`4R ≤ e^{.8T'}/4`, so (static) on pairs gives `σ_i ≥ -2T'` (the marks of `I` agree with the
marks `max(σ_i, -20T)` of `excess`) and (rough) gives `p_i |x_i - x_j| ≥ e^{-C₀ (log T')²}` for
`j ≠ i`. Changing the clipping level from `U` to `30T` changes `tr(M^c(z))₊` only through the rows
with `σ_i - z < -2U`; with `J` the positive spectral projection of `M^c_U(z)`, the diagonal
entry of such a row satisfies `2U J_ii ≤ Σ_{j ≠ i} |M_ij| √J_ii`, and `e^z |x_i - x_j| ≥ e^U` on
it, so the change costs `O(T U⁻² Σ_{j ≠ i} K₀(e^z |x_i - x_j|)²)`, which integrates to `o(1)`.
Restriction monotonicity (`Trace.traceGap_comp_le`) and (hlocal) then give
`G(-.30T') ≤ C T/g + o(1) ≤ 2T'^{20}`.

* `TailStart.besselK0_sq_le_of_clipped`: on a clipped row, `K₀(e^z |x_i - x_k|)² ≤ e^{-e^U} e^{-z}/c`;
* `TailStart.sepGap_le_excess_add`: `H_I(z) ≤ H_K(z) + E e^{-z}` for `I ⊆ K`, with `H_K` the excess
  of (hlocal) and `E = (30T/(2U²)) |I|² e^{-e^U}/c`;
* `TailStart.sepTail_le_excessInt_add`: the integrated form `G(a) ≤ P(K) + E e^{(r-1)a}/(1-r)`;
* `TailStart.sepTail_start_le`: the bound for fixed small `g`.
-/

open MeasureTheory Filter Topology Set

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank.Exps (r)
open LTFixedRank (besselK0)

namespace TailStart

variable {m : ℕ}

theorem cB_pos : 0 < cB := by
  unfold cB
  positivity

/-- On a row clipped at level `U` (`σ - z < -2U`, `σ = log p`) whose distances `d ≥ c` to the
other sites satisfy `p d ≥ e^{-κ}` with `κ ≤ U`, the momentum `w = e^z d` is at least `e^U ≥ 2`,
so `K₀(w)² ≤ e^{-2w} ≤ e^{-e^U}/w ≤ e^{-e^U} e^{-z}/c`. -/
theorem besselK0_sq_le_of_clipped {p d z U κ c : ℝ} (hp : 0 < p) (hc : 0 < c) (hcd : c ≤ d)
    (hz : Real.log p - z < -(2 * U)) (hκ : Real.exp (-κ) ≤ p * d) (hκU : κ ≤ U)
    (h2 : 2 ≤ Real.exp U) :
    besselK0 (Real.exp z * d) ^ 2 ≤ Real.exp (-Real.exp U) * (Real.exp (-z) / c) := by
  have hd : 0 < d := hc.trans_le hcd
  have hez : p * Real.exp (2 * U) ≤ Real.exp z := by
    rw [← Real.exp_log hp, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hwU : Real.exp U ≤ Real.exp z * d := by
    calc Real.exp U ≤ Real.exp (2 * U) * Real.exp (-κ) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)
      _ ≤ Real.exp (2 * U) * (p * d) := mul_le_mul_of_nonneg_left hκ (Real.exp_pos _).le
      _ = p * Real.exp (2 * U) * d := by ring
      _ ≤ Real.exp z * d := mul_le_mul_of_nonneg_right hez hd.le
  set w := Real.exp z * d with hw
  have hw2 : 2 ≤ w := h2.trans hwU
  have hw0 : 0 < w := by linarith
  have e1 : Real.exp (-(2 * w)) = Real.exp (-w) * Real.exp (-w) := by
    rw [← Real.exp_add]
    ring_nf
  have e2 : Real.exp (-w) ≤ Real.exp (-Real.exp U) := Real.exp_le_exp.2 (by linarith)
  have e3 : Real.exp (-w) ≤ Real.exp (-z) / c := by
    have h1 : Real.exp (-w) ≤ 1 / w := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le hw0 (le_exp_self w)
    have h3 : 1 / w ≤ Real.exp (-z) / c := by
      have hzc : 0 < Real.exp z * c := by positivity
      have e : Real.exp (-z) / c = 1 / (Real.exp z * c) := by
        rw [Real.exp_neg]
        field_simp
      rw [e]
      exact one_div_le_one_div_of_le hzc (mul_le_mul_of_nonneg_left hcd (Real.exp_pos z).le)
    exact h1.trans h3
  calc besselK0 w ^ 2 ≤ Real.exp (-(2 * w)) := besselK0_sq_le_exp hw2
    _ = Real.exp (-w) * Real.exp (-w) := e1
    _ ≤ Real.exp (-Real.exp U) * (Real.exp (-z) / c) :=
        mul_le_mul e2 e3 (Real.exp_pos _).le (Real.exp_pos _).le

/-- **The change of clipping level, pointwise**: for `I ⊆ K`, if the marks of `I` are at least
`-20T` and (rough) holds on `I` with exponent `κ ≤ U`, then
`H_I(z) ≤ H_K(z) + (30T/(2U²)) |I|² (e^{-e^U}/c) e^{-z}`, where `H_I` has clipping level `U` and
the original marks, and `H_K = excess` has clipping level `30T`. -/
theorem sepGap_le_excess_add {g b csep U κ : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane}
    {I K : Finset (Fin m)} (hIK : I ⊆ K) (hcsep : 0 < csep)
    (hsep : ∀ i j, i ≠ j → csep ≤ dist (x i) (x j))
    (hU : 0 < U) (hUV : U ≤ 30 * Scales.T g) (hκU : κ ≤ U) (h2 : 2 ≤ Real.exp U)
    (hpole : ∀ i, 0 < poleAt g b Z x i)
    (hmarks : ∀ i ∈ I, -(20 * Scales.T g) ≤ markAt g b Z x i)
    (hrough : ∀ i ∈ I, ∀ l, l ≠ i → Real.exp (-κ) ≤ poleAt g b Z x i * dist (x i) (x l))
    (z : ℝ) :
    sepGap U g b Z x I z ≤ excess g b Z x K z +
      30 * Scales.T g / (2 * U ^ 2) * ((I.card : ℝ) ^ 2 * (Real.exp (-Real.exp U) / csep)) *
        Real.exp (-z) := by
  have hV : 0 < 30 * Scales.T g := hU.trans_le hUV
  have h1 := traceGap_le_add_of_clip_le hU hUV (fun i : I => markAt g b Z x i)
    (fun i : I => x i) z
  have h2' : Trace.traceGap (30 * Scales.T g) (fun i : I => markAt g b Z x i)
      (fun i : I => x i) z = excess g b Z x I z := by
    unfold excess
    congr 1
    funext i
    exact (max_eq_left (hmarks i i.2)).symm
  have h3 : excess g b Z x I z ≤ excess g b Z x K z := by
    have hf : Function.Injective (fun i : I => (⟨i.1, hIK i.2⟩ : K)) := by
      intro a a' h
      have h' := congrArg Subtype.val h
      exact Subtype.ext h'
    exact Trace.traceGap_comp_le hf (30 * Scales.T g)
      (fun i : K => max (markAt g b Z x i) (-(20 * Scales.T g))) (fun i : K => x i) z
  set c₁ := Real.exp (-Real.exp U) * (Real.exp (-z) / csep) with hc₁
  have hc₀ : 0 ≤ c₁ := mul_nonneg (Real.exp_pos _).le (div_nonneg (Real.exp_pos _).le hcsep.le)
  have hcardU : ((Finset.univ : Finset I).card : ℝ) = I.card := by
    rw [Finset.card_univ, Fintype.card_coe]
  have hterm : ∀ i ∈ Finset.univ.filter (fun i : I => markAt g b Z x i - z < -(2 * U)),
      ∀ k ∈ Finset.univ.erase i, besselK0 (Real.exp z * ‖x i - x k‖) ^ 2 ≤ c₁ := by
    intro i hi k hk
    have hiz := (Finset.mem_filter.1 hi).2
    have hki : (k : Fin m) ≠ i := fun h => Finset.ne_of_mem_erase hk (Subtype.ext h)
    have hd : csep ≤ ‖x i - x k‖ := by
      rw [← dist_eq_norm]
      exact hsep i k (Ne.symm hki)
    refine besselK0_sq_le_of_clipped (hpole i) hcsep hd hiz ?_ hκU h2
    rw [← dist_eq_norm]
    exact hrough i i.2 k hki
  have hinner : ∀ i ∈ Finset.univ.filter (fun i : I => markAt g b Z x i - z < -(2 * U)),
      ∑ k ∈ Finset.univ.erase i, besselK0 (Real.exp z * ‖x i - x k‖) ^ 2 ≤
        (I.card : ℝ) * c₁ := by
    intro i hi
    calc ∑ k ∈ Finset.univ.erase i, besselK0 (Real.exp z * ‖x i - x k‖) ^ 2
        ≤ ∑ k ∈ Finset.univ.erase i, c₁ := Finset.sum_le_sum fun k hk => hterm i hi k hk
      _ = ((Finset.univ.erase i).card : ℝ) * c₁ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (I.card : ℝ) * c₁ := by
          refine mul_le_mul_of_nonneg_right ?_ hc₀
          rw [← hcardU]
          exact_mod_cast Finset.card_erase_le
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : I => markAt g b Z x i - z < -(2 * U)),
      ∑ k ∈ Finset.univ.erase i, besselK0 (Real.exp z * ‖x i - x k‖) ^ 2 ≤
        (I.card : ℝ) ^ 2 * (Real.exp (-Real.exp U) / csep) * Real.exp (-z) := by
    calc ∑ i ∈ Finset.univ.filter (fun i : I => markAt g b Z x i - z < -(2 * U)),
          ∑ k ∈ Finset.univ.erase i, besselK0 (Real.exp z * ‖x i - x k‖) ^ 2
        ≤ ((Finset.univ.filter (fun i : I => markAt g b Z x i - z < -(2 * U))).card : ℝ) *
            ((I.card : ℝ) * c₁) := by
          rw [← nsmul_eq_mul]
          exact Finset.sum_le_card_nsmul _ _ _ hinner
      _ ≤ (I.card : ℝ) * ((I.card : ℝ) * c₁) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _) hc₀)
          rw [← hcardU]
          exact_mod_cast Finset.card_filter_le _ _
      _ = (I.card : ℝ) ^ 2 * (Real.exp (-Real.exp U) / csep) * Real.exp (-z) := by
          rw [hc₁]
          ring
  have hfac : 0 ≤ 30 * Scales.T g / (2 * U ^ 2) := div_nonneg hV.le (by positivity)
  refine h1.trans ?_
  rw [h2', mul_assoc (30 * Scales.T g / (2 * U ^ 2))]
  refine add_le_add h3 (mul_le_mul_of_nonneg_left ?_ hfac)
  calc _ ≤ (I.card : ℝ) ^ 2 * (Real.exp (-Real.exp U) / csep) * Real.exp (-z) := hsum
    _ = _ := by ring

/-- **The change of clipping level, integrated**: `G(a) ≤ P(K) + E e^{(r-1)a}/(1-r)` for
`a ≥ -25T` and `r < 1`, if `H_I(z) ≤ H_K(z) + E e^{-z}` for all `z`. -/
theorem sepTail_le_excessInt_add {U g b E a : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane}
    {I K : Finset (Fin m)} (hU : 0 < U) (hx : Function.Injective x) (hT : 0 < Scales.T g)
    (ha : -(25 * Scales.T g) ≤ a) (hr : r g < 1)
    (h : ∀ z, sepGap U g b Z x I z ≤ excess g b Z x K z + E * Real.exp (-z)) :
    sepTail U g b Z x I a ≤ excessInt g b Z x K + E * (Real.exp ((r g - 1) * a) / (1 - r g)) := by
  have hV : 0 < 30 * Scales.T g := by positivity
  have hint1 : IntegrableOn (fun z => Real.exp (r g * z) * sepGap U g b Z x I z) (Ioi a) :=
    integrableOn_sepGap hU g b Z hx I a
  have hintK : ∀ a', IntegrableOn (fun z => Real.exp (r g * z) * excess g b Z x K z) (Ioi a') :=
    fun a' => integrableOn_exp_mul_traceGap (hx.comp Subtype.val_injective) _ hV _ a'
  have hint3 : IntegrableOn (fun z => E * Real.exp ((r g - 1) * z)) (Ioi a) :=
    Integrable.const_mul (integrableOn_exp_mul_Ioi (by linarith) a) E
  have hpt : ∀ z, Real.exp (r g * z) * sepGap U g b Z x I z ≤
      Real.exp (r g * z) * excess g b Z x K z + E * Real.exp ((r g - 1) * z) := fun z => by
    have e : Real.exp (r g * z) * Real.exp (-z) = Real.exp ((r g - 1) * z) := by
      rw [← Real.exp_add]
      ring_nf
    calc Real.exp (r g * z) * sepGap U g b Z x I z
        ≤ Real.exp (r g * z) * (excess g b Z x K z + E * Real.exp (-z)) :=
          mul_le_mul_of_nonneg_left (h z) (Real.exp_pos _).le
      _ = Real.exp (r g * z) * excess g b Z x K z + E * Real.exp ((r g - 1) * z) := by
          rw [← e]
          ring
  have hK : ∫ z in Ioi a, Real.exp (r g * z) * excess g b Z x K z ≤ excessInt g b Z x K :=
    setIntegral_mono_set (hintK _)
      (Eventually.of_forall fun z =>
        mul_nonneg (Real.exp_pos _).le (Trace.traceGap_nonneg _ _ _ _))
      (Eventually.of_forall (Ioi_subset_Ioi ha))
  have hE : ∫ z in Ioi a, Real.exp ((r g - 1) * z) = Real.exp ((r g - 1) * a) / (1 - r g) := by
    rw [integral_exp_mul_Ioi (by linarith) a, neg_div, ← div_neg, neg_sub]
  calc sepTail U g b Z x I a = ∫ z in Ioi a, Real.exp (r g * z) * sepGap U g b Z x I z := rfl
    _ ≤ ∫ z in Ioi a, (Real.exp (r g * z) * excess g b Z x K z + E * Real.exp ((r g - 1) * z)) :=
        setIntegral_mono_on hint1 ((hintK a).add hint3) measurableSet_Ioi fun z _ => hpt z
    _ = (∫ z in Ioi a, Real.exp (r g * z) * excess g b Z x K z) +
          E * ∫ z in Ioi a, Real.exp ((r g - 1) * z) := by
        rw [integral_add (hintK a) hint3, integral_const_mul]
    _ ≤ excessInt g b Z x K + E * (Real.exp ((r g - 1) * a) / (1 - r g)) := by
        rw [hE]
        linarith

/-- (static) on a pair `i, j` with `|x_i - x_j| ≤ 4R`, together with `σ_j ≤ 0`, gives
`σ_i ≥ 2 log(c_B/(4R)) - 2e^{-20T'} ≥ -20T`. -/
theorem neg_le_markAt {g b CU Ch csep : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane} {i j : Fin m}
    (hS : StartScale csep CU Ch g) (hd0 : 0 < dist (x i) (x j))
    (hd : dist (x i) (x j) ≤ 4 * thrR g) (hpj : 0 < poleAt g b Z x j)
    (hpj1 : poleAt g b Z x j ≤ 1)
    (hstat : 2 * Real.log (cB / dist (x i) (x j)) - 2 * Real.exp (-(20 * sepT g)) ≤
      markAt g b Z x i + markAt g b Z x j) :
    -(20 * Scales.T g) ≤ markAt g b Z x i := by
  have hσj : markAt g b Z x j ≤ 0 := Real.log_nonpos hpj.le hpj1
  have hR : 0 < 4 * thrR g := by
    unfold thrR
    positivity
  have hlog : Real.log (cB / (4 * thrR g)) ≤ Real.log (cB / dist (x i) (x j)) :=
    Real.log_le_log (div_pos cB_pos hR) (div_le_div_of_nonneg_left cB_pos.le hd0 hd)
  have hexp : Real.exp (-(20 * sepT g)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith [hS.sepT_pos])
  linarith [hS.mark]

/-- The error of the change of clipping level is at most one. -/
theorem err_le_one {g CU Ch csep : ℝ} {I : Finset (Fin m)} (hS : StartScale csep CU Ch g)
    (hcsep : 0 < csep) (hCU : 1 ≤ CU)
    (hcard : (I.card : ℝ) ≤ (2 * (2 * thrR g) / csep + 1) ^ 2) :
    30 * Scales.T g / (2 * thrClip CU g ^ 2) *
        ((I.card : ℝ) ^ 2 * (Real.exp (-Real.exp (thrClip CU g)) / csep)) *
      (Real.exp ((r g - 1) * -(3 * sepT g / 10)) / (1 - r g)) ≤ 1 := by
  have hT' := hS.sepT_pos
  have hT : 0 < Scales.T g := by
    rw [T_eq_sepT]
    positivity
  have hUL : Real.log (sepT g) ^ 2 ≤ thrClip CU g := le_mul_of_one_le_left (sq_nonneg _) hCU
  have hU1 : 1 ≤ thrClip CU g := hS.log_sq.trans hUL
  have hr0 : 0 ≤ r g := by
    show (0 : ℝ) ≤ 2 * g
    linarith [hS.pos]
  have hr1 : r g ≤ 1 / 2 := by
    show 2 * g ≤ 1 / 2
    linarith [hS.le_quarter]
  have hD0 : ∀ y : ℝ, 0 ≤ Real.exp y / csep := fun y => div_nonneg (Real.exp_pos _).le hcsep.le
  have f1 : 30 * Scales.T g / (2 * thrClip CU g ^ 2) ≤ 15 * Scales.T g := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ thrClip CU g ^ 2 := one_le_pow₀ hU1
    nlinarith
  have f2 : (I.card : ℝ) ^ 2 ≤ ((2 * (2 * thrR g) / csep + 1) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
  have f3 : Real.exp (-Real.exp (thrClip CU g)) / csep ≤
      Real.exp (-Real.exp (Real.log (sepT g) ^ 2)) / csep :=
    div_le_div_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg (Real.exp_le_exp.2 hUL)))
      hcsep.le
  have f4 : Real.exp ((r g - 1) * -(3 * sepT g / 10)) / (1 - r g) ≤
      2 * Real.exp (3 * sepT g / 10) := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : Real.exp ((r g - 1) * -(3 * sepT g / 10)) ≤ Real.exp (3 * sepT g / 10) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h2 := Real.exp_pos (3 * sepT g / 10)
    nlinarith [mul_le_mul_of_nonneg_left hr1 h2.le]
  calc 30 * Scales.T g / (2 * thrClip CU g ^ 2) *
        ((I.card : ℝ) ^ 2 * (Real.exp (-Real.exp (thrClip CU g)) / csep)) *
      (Real.exp ((r g - 1) * -(3 * sepT g / 10)) / (1 - r g))
      ≤ 15 * Scales.T g * (((2 * (2 * thrR g) / csep + 1) ^ 2) ^ 2 *
          (Real.exp (-Real.exp (Real.log (sepT g) ^ 2)) / csep)) *
        (2 * Real.exp (3 * sepT g / 10)) :=
        mul_le_mul (mul_le_mul f1 (mul_le_mul f2 f3 (hD0 _) (by positivity))
          (mul_nonneg (sq_nonneg _) (hD0 _)) (by positivity)) f4
          (div_nonneg (Real.exp_pos _).le (by linarith))
          (mul_nonneg (by positivity) (mul_nonneg (by positivity) (hD0 _)))
    _ ≤ 1 := hS.err

/-- **The start for fixed `g`**: under the conditions `StartScale` on `g`, (rough), (static) on
pairs and (hlocal) around `x_{i₀}`, `G(-.30T') ≤ 2T'^{20}` for every `I ⊆ J(2R)`. -/
theorem sepTail_start_le {g b csep CU C₀ Ch : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane}
    {i₀ : Fin m} {I : Finset (Fin m)} (hS : StartScale csep CU Ch g)
    (hcsep : 0 < csep) (hC₀ : C₀ ≤ CU) (hCU : 1 ≤ CU)
    (hsep : ∀ i j, i ≠ j → csep ≤ dist (x i) (x j))
    (hpole_pos : ∀ i, 0 < poleAt g b Z x i) (hpole_le : ∀ i, poleAt g b Z x i ≤ 1)
    (hrough : ∀ i j : Fin m, j ≠ i → dist (x i) (x j) ≤ Real.exp (8 * sepT g / 10) / 4 →
      ∀ l : Fin m, l ≠ i →
        Real.exp (-(C₀ * Real.log (sepT g) ^ 2)) ≤ poleAt g b Z x i * dist (x i) (x l))
    (hstat : ∀ i j : Fin m, i ≠ j → dist (x i) (x j) ≤ Real.exp (sepT g) →
      2 * Real.log (cB / dist (x i) (x j)) - 2 * Real.exp (-(20 * sepT g)) ≤
        markAt g b Z x i + markAt g b Z x j)
    (hloc : excessInt g b Z x (sitesNear x (x i₀) (Real.exp (8 * Scales.T g / 10000))) ≤
      Ch * Scales.T g / g)
    (hI : I ⊆ sitesNear x (x i₀) (2 * thrR g)) :
    sepTail (thrClip CU g) g b Z x I (-(3 * sepT g / 10)) ≤ 2 * sepT g ^ 20 := by
  have hT' : 0 < sepT g := hS.sepT_pos
  have hT : Scales.T g = 1000 * sepT g := T_eq_sepT g
  have hTpos : 0 < Scales.T g := by rw [hT]; positivity
  have hL : 1 ≤ Real.log (sepT g) ^ 2 := hS.log_sq
  have hUL : Real.log (sepT g) ^ 2 ≤ thrClip CU g :=
    le_mul_of_one_le_left (sq_nonneg _) hCU
  have hU : 0 < thrClip CU g := by linarith
  have hκU : C₀ * Real.log (sepT g) ^ 2 ≤ thrClip CU g :=
    mul_le_mul_of_nonneg_right hC₀ (sq_nonneg _)
  have h2 : 2 ≤ Real.exp (thrClip CU g) := by
    have := Real.add_one_le_exp (thrClip CU g)
    linarith
  have hx : Function.Injective x := fun i j hij => by
    by_contra hne
    have := hsep i j hne
    rw [hij, dist_self] at this
    linarith
  have hdistI : ∀ i ∈ I, dist (x i) (x i₀) ≤ 2 * thrR g := fun i hi =>
    (Finset.mem_filter.1 (hI hi)).2
  have hIK : I ⊆ sitesNear x (x i₀) (Real.exp (8 * Scales.T g / 10000)) := fun i hi =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (hdistI i hi).trans hS.near⟩
  by_cases hcard : I.card ≤ 1
  · have hsub : Subsingleton I := Finset.card_le_one_iff_subsingleton_coe.1 hcard
    have h0 : ∀ z, sepGap (thrClip CU g) g b Z x I z = 0 := fun z =>
      traceGap_eq_zero_of_subsingleton _ _ _ z
    have : sepTail (thrClip CU g) g b Z x I (-(3 * sepT g / 10)) = 0 := by
      simp [sepTail, h0]
    rw [this]
    positivity
  push Not at hcard
  have hnear : ∀ i ∈ I, ∃ j ∈ I, j ≠ i := fun i _ => Finset.exists_mem_ne hcard i
  have hpair : ∀ i ∈ I, ∀ j ∈ I, dist (x i) (x j) ≤ 4 * thrR g := fun i hi j hj => by
    have := dist_triangle_right (x i) (x j) (x i₀)
    linarith [hdistI i hi, hdistI j hj]
  have hmarks : ∀ i ∈ I, -(20 * Scales.T g) ≤ markAt g b Z x i := fun i hi => by
    obtain ⟨j, hj, hji⟩ := hnear i hi
    have hd0 : 0 < dist (x i) (x j) := hcsep.trans_le (hsep i j (Ne.symm hji))
    exact neg_le_markAt hS hd0 (hpair i hi j hj) (hpole_pos j) (hpole_le j)
      (hstat i j (Ne.symm hji) (((hpair i hi j hj).trans hS.pair).trans hS.pair_le))
  have hrough' : ∀ i ∈ I, ∀ l, l ≠ i →
      Real.exp (-(C₀ * Real.log (sepT g) ^ 2)) ≤ poleAt g b Z x i * dist (x i) (x l) :=
    fun i hi => by
      obtain ⟨j, hj, hji⟩ := hnear i hi
      exact hrough i j hji ((hpair i hi j hj).trans hS.pair)
  have hpt := sepGap_le_excess_add hIK hcsep hsep hU hS.clip_le hκU h2 hpole_pos hmarks hrough'
  have hr : r g < 1 := by
    have : r g = 2 * g := rfl
    linarith [hS.le_quarter]
  have hint := sepTail_le_excessInt_add (a := -(3 * sepT g / 10)) hU hx hTpos
    (by rw [hT]; linarith) hr hpt
  have hcardI : (I.card : ℝ) ≤ (2 * (2 * thrR g) / csep + 1) ^ 2 :=
    Selection.card_le_of_separated I x (x i₀) hcsep hdistI fun i _ j _ hij => hsep i j hij
  calc sepTail (thrClip CU g) g b Z x I (-(3 * sepT g / 10))
      ≤ excessInt g b Z x (sitesNear x (x i₀) (Real.exp (8 * Scales.T g / 10000))) +
          30 * Scales.T g / (2 * thrClip CU g ^ 2) *
              ((I.card : ℝ) ^ 2 * (Real.exp (-Real.exp (thrClip CU g)) / csep)) *
            (Real.exp ((r g - 1) * -(3 * sepT g / 10)) / (1 - r g)) := hint
    _ ≤ Ch * Scales.T g / g + 1 := add_le_add hloc (err_le_one hS hcsep hCU hcardI)
    _ ≤ 2 * sepT g ^ 20 := hS.final

end TailStart

/-- **The start of the threshold argument** (lines 968–971): `G(-.30T') ≤ 2T'^{20}` for every
collection `I ⊆ J(2R)` around a site, for every clipping constant `C_U ≥ C₁`. -/
theorem tail_start : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ CU : ℝ, C₁ ≤ CU →
    ∃ ν₀ > 0, ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x → ∀ (i₀ : Fin m) (I : Finset (Fin m)),
          I ⊆ sitesNear x (x i₀) (2 * thrR g) →
            sepTail (thrClip CU g) g b Z x I (-(3 * sepT g / 10)) ≤ 2 * sepT g ^ 20 := by
  intro b csep hb hcsep
  obtain ⟨ν₁, C₀, hν₁, -, hrough⟩ := rough b csep hb hcsep
  obtain ⟨ν₂, hν₂, hstat⟩ := pair_static b csep hb hcsep
  obtain ⟨ν₃, Ch, hν₃, -, hloc⟩ := hlocal b csep hb hcsep
  refine ⟨max C₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun CU hCU => ?_⟩
  refine ⟨min ν₁ (min ν₂ ν₃), lt_min hν₁ (lt_min hν₂ hν₃), fun ν hν hνle => ?_⟩
  filter_upwards [hrough ν hν (hνle.trans (min_le_left _ _)),
    hstat ν hν (hνle.trans ((min_le_right _ _).trans (min_le_left _ _))),
    hloc ν hν (hνle.trans ((min_le_right _ _).trans (min_le_right _ _))),
    TailStart.eventually_startScale hcsep CU Ch] with g hgr hgs hgl hS
  intro n Cs lam ε Z m x hH i₀ I hI
  exact TailStart.sepTail_start_le hS hcsep ((le_max_left _ _).trans hCU)
    ((le_max_right _ _).trans hCU) hH.cores.sep hH.cores.pole_pos hH.cores.pole_le_one
    (hgr n Cs lam ε Z m x hH) (hgs n Cs lam ε Z m x hH) (hgl n Cs lam ε Z m x hH i₀).1 hI

end LTSmallExp.Local
