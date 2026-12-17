import LTFixedRank.Final.PayErrors.Moment

/-!
# The far kernel bound (step 5 of `convert_far`)

Paper, Section 7, before `(convert)`. For `x` in the tiny core of `i` and `z ∈ E_k`, `k ≠ i`,
`|x - z| ≥ D_{ik} - |z - x_k| - 2s` and `|z - x_k| ≤ D_{ik}/8`. With `K(t - d) ≤ C e^d K(t)`:

* if `2 p ≤ a v_k/(2γ)`: `G_u(x - z)² ≤ C J(p D_{ik}) e^{2p|z - x_k|}`, paid by `discard_moment`
  with `β = 2p`;
* otherwise: `G_u(x - z)² ≤ C J(7 p D_{ik}/8)`, paid by `discard_moment` with `β = 0`.

Hence `∫∫ Y_i(x) T'(z) G_u(x - z)² ≤ (∫ Y_i) C e^{-a/(2γ)} Σ_{k ≠ i} J(c_{ik} p D_{ik})` for every
`u ≥ p_i` (`far_kernel_bound`).
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

namespace TreeAccount

variable (A : TreeAccount C)

theorem Tk_nonneg (n : ℕ) (k : Fin F.q) (z : Plane) : 0 ≤ A.Tk n k z :=
  Set.indicator_nonneg (fun z _ => sub_nonneg.2 (C.Y_le_U n k z)) z

theorem Tk_measurable (n : ℕ) (k : Fin F.q) : Measurable (A.Tk n k) :=
  ((F.U_measurable n).sub (C.Y_measurable n k)).indicator (A.cell_meas n k)

theorem farT_le_Tk (n : ℕ) (i k : Fin F.q) (hik : k ≠ i)
    (hsub : ∀ l, closedBall (C.x n l) (2 * C.rad n) ∩ F.Ω n ⊆ A.cell n l) {z : Plane}
    (hz : z ∈ A.cell n k) : A.farT n i z ≤ A.Tk n k z := by
  have hzf : z ∈ A.farSet n i :=
    Set.mem_biUnion (Finset.mem_erase.2 ⟨hik, Finset.mem_univ k⟩) hz
  have hYl : ∀ l, l ≠ k → C.Y n l z = 0 := fun l hl =>
    A.Y_eq_zero_of_notMem n l (hsub l) (Set.disjoint_left.1 (A.cell_disjoint n hl.symm) hz)
  have hsum : ∑ l, C.Y n l z = C.Y n k z := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    rw [Finset.sum_eq_zero fun l hl => hYl l (Finset.ne_of_mem_erase hl), zero_add]
  have hzi : z ∉ A.cell n i := Set.disjoint_left.1 (A.cell_disjoint n hik) hz
  have hY : A.hatY n i z = 0 := by unfold hatY; rw [Set.indicator_of_notMem hzi]
  unfold farT Tk
  rw [Set.indicator_of_mem hzf, Set.indicator_of_mem hz]
  refine (min_le_left _ _).trans (le_of_eq ?_)
  rw [A.restRaw_apply, hsum, hY, hYl i hik.symm]
  ring

theorem farT_eq_zero (n : ℕ) (i : Fin F.q) {z : Plane} (hz : z ∉ A.farSet n i) :
    A.farT n i z = 0 := by
  unfold farT; rw [Set.indicator_of_notMem hz]

/-- The moment weight `β_k = 2p` if `2p ≤ a v_k/(2γ)`, else `0`. -/
def βk (n : ℕ) (p : ℝ) (k : Fin F.q) : ℝ :=
  if 2 * p ≤ A.a * A.v n k / (2 * T.γ n) then 2 * p else 0

theorem βk_nonneg (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (k : Fin F.q) : 0 ≤ A.βk n p k := by
  unfold βk; split_ifs <;> linarith

theorem βk_le (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (k : Fin F.q) :
    A.βk n p k ≤ A.a * A.v n k / (2 * T.γ n) := by
  unfold βk
  split_ifs with h
  · exact h
  · have := A.v_pos n k; have := A.a_pos; have := T.γ_pos n; positivity

/-- The pointwise kernel bound for one far cell. -/
theorem kernel_sq_le {Kb : ℝ} (hKb : 0 < Kb)
    (hsub : ∀ t d : ℝ, 0 < t → 0 ≤ d → d ≤ t / 2 → besselK0 (t - d) ≤ Kb * Real.exp d * besselK0 t)
    (n : ℕ) (i k : Fin F.q) (hik : k ≠ i) {p u r : ℝ} (hp : 0 < p) (hpu : p ≤ u)
    (hr0 : 0 ≤ r) (hpr : p * r ≤ 1 / 2) (hrD : r ≤ C.D n i k / 16)
    {x z : Plane} (hx : ‖x - C.x n i‖ ≤ r) (hz : z ∈ A.cell n k) :
    freeKernel u (x - z) ^ 2 ≤ (2 * Real.pi)⁻¹ ^ 2 * Kb ^ 2 * Real.exp 1 *
      besselJ (A.cfac n p k * p * C.D n i k) * Real.exp (A.βk n p k * ‖z - C.x n k‖) := by
  set D := C.D n i k
  have hDsymm : C.D n k i = D := by
    show ‖C.x n k - C.x n i‖ = ‖C.x n i - C.x n k‖; rw [norm_sub_rev]
  have hvk := A.v_pos n k
  have hXv : A.X n ≤ A.v n k * D := by
    have hXle := A.X_le n hik
    rw [hDsymm] at hXle
    exact hXle.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
  have hzk : ‖z - C.x n k‖ ≤ D / 8 := by
    have h1 := hz.2
    rw [mem_ball, dist_eq_norm] at h1
    have : A.X n / (8 * A.v n k) ≤ D / 8 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have htri : D ≤ ‖x - C.x n i‖ + ‖x - z‖ + ‖z - C.x n k‖ := by
    show ‖C.x n i - C.x n k‖ ≤ _
    calc ‖C.x n i - C.x n k‖ = ‖(C.x n i - x) + (x - z) + (z - C.x n k)‖ := by congr 1; abel
      _ ≤ ‖C.x n i - x‖ + ‖x - z‖ + ‖z - C.x n k‖ := norm_add₃_le
      _ = _ := by rw [norm_sub_rev (C.x n i) x]
  have hD0 : 0 ≤ D := norm_nonneg _
  have hD : 0 < D := by
    by_contra h
    have hD' : D = 0 := le_antisymm (not_lt.1 h) hD0
    have h1 := hz.2
    rw [mem_ball] at h1
    have hX0 : A.X n ≤ 0 := by rw [hD', mul_zero] at hXv; exact hXv
    have : A.X n / (8 * A.v n k) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hX0 (by positivity)
    linarith [dist_nonneg (x := z) (y := C.x n k)]
  have hfree : ∀ w : ℝ, freeKernel u (x - z) ^ 2 = (2 * Real.pi)⁻¹ ^ 2 * besselK0 (u * ‖x - z‖) ^ 2 :=
    fun _ => by rw [freeKernel, mul_pow]
  rw [hfree 0]
  have hpi : 0 ≤ (2 * Real.pi)⁻¹ ^ 2 := by positivity
  have he1 : Real.exp (2 * (p * r)) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
  -- the main estimate `K(u|x - z|) ≤ Kb e^{dd} K(t)` with the case-dependent `t, dd`
  unfold βk TreeAccount.cfac
  split_ifs with hc
  · -- `t = pD`, `dd = p(|z - x_k| + r)`
    set dd := p * (‖z - C.x n k‖ + r)
    have hdd0 : 0 ≤ dd := by positivity
    have hdd : dd ≤ p * D / 2 := by
      have : ‖z - C.x n k‖ + r ≤ D / 2 := by linarith
      calc dd ≤ p * (D / 2) := mul_le_mul_of_nonneg_left this hp.le
        _ = p * D / 2 := by ring
    have hpos : 0 < p * D - dd := by nlinarith
    have hmono : p * D - dd ≤ u * ‖x - z‖ := by
      have h1 : D - (‖z - C.x n k‖ + r) ≤ ‖x - z‖ := by linarith
      calc p * D - dd = p * (D - (‖z - C.x n k‖ + r)) := by ring
        _ ≤ p * ‖x - z‖ := mul_le_mul_of_nonneg_left h1 hp.le
        _ ≤ u * ‖x - z‖ := mul_le_mul_of_nonneg_right hpu (norm_nonneg _)
    have hK1 : besselK0 (u * ‖x - z‖) ≤ besselK0 (p * D - dd) :=
      besselK0_antitoneOn hpos (lt_of_lt_of_le hpos hmono) hmono
    have hK2 := hsub (p * D) dd (by positivity) hdd0 hdd
    have hKn : 0 ≤ besselK0 (u * ‖x - z‖) := besselK0_nonneg _
    have hKsq : besselK0 (u * ‖x - z‖) ^ 2 ≤ Kb ^ 2 * Real.exp (2 * dd) * besselK0 (p * D) ^ 2 := by
      have := pow_le_pow_left₀ hKn (hK1.trans hK2) 2
      calc _ ≤ (Kb * Real.exp dd * besselK0 (p * D)) ^ 2 := this
        _ = _ := by rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
    have hexp : Real.exp (2 * dd) = Real.exp (2 * (p * r)) * Real.exp (2 * p * ‖z - C.x n k‖) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [one_mul, besselJ]
    calc (2 * Real.pi)⁻¹ ^ 2 * besselK0 (u * ‖x - z‖) ^ 2 ≤
        (2 * Real.pi)⁻¹ ^ 2 * (Kb ^ 2 * Real.exp (2 * dd) * besselK0 (p * D) ^ 2) :=
          mul_le_mul_of_nonneg_left hKsq hpi
      _ = (2 * Real.pi)⁻¹ ^ 2 * Kb ^ 2 * Real.exp (2 * (p * r)) * besselK0 (p * D) ^ 2 *
          Real.exp (2 * p * ‖z - C.x n k‖) := by rw [hexp]; ring
      _ ≤ (2 * Real.pi)⁻¹ ^ 2 * Kb ^ 2 * Real.exp 1 * besselK0 (p * D) ^ 2 *
          Real.exp (2 * p * ‖z - C.x n k‖) := by
          gcongr
  · -- `t = 7pD/8`, `dd = p r`
    set t := 7 / 8 * p * D
    have ht : 0 < t := by positivity
    have hdd : p * r ≤ t / 2 := by
      have : r ≤ 7 / 16 * D := by linarith
      have := mul_le_mul_of_nonneg_left this hp.le
      calc p * r ≤ p * (7 / 16 * D) := this
        _ = t / 2 := by ring
    have hpos : 0 < t - p * r := by linarith
    have hmono : t - p * r ≤ u * ‖x - z‖ := by
      have h1 : 7 / 8 * D - r ≤ ‖x - z‖ := by linarith
      calc t - p * r = p * (7 / 8 * D - r) := by ring
        _ ≤ p * ‖x - z‖ := mul_le_mul_of_nonneg_left h1 hp.le
        _ ≤ u * ‖x - z‖ := mul_le_mul_of_nonneg_right hpu (norm_nonneg _)
    have hK1 : besselK0 (u * ‖x - z‖) ≤ besselK0 (t - p * r) :=
      besselK0_antitoneOn hpos (lt_of_lt_of_le hpos hmono) hmono
    have hK2 := hsub t (p * r) ht (by positivity) hdd
    have hKn : 0 ≤ besselK0 (u * ‖x - z‖) := besselK0_nonneg _
    have hKsq : besselK0 (u * ‖x - z‖) ^ 2 ≤ Kb ^ 2 * Real.exp (2 * (p * r)) * besselK0 t ^ 2 := by
      have := pow_le_pow_left₀ hKn (hK1.trans hK2) 2
      calc _ ≤ (Kb * Real.exp (p * r) * besselK0 t) ^ 2 := this
        _ = _ := by rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
    have ht' : 7 / 8 * p * D = t := rfl
    rw [zero_mul, Real.exp_zero, mul_one, besselJ]
    calc (2 * Real.pi)⁻¹ ^ 2 * besselK0 (u * ‖x - z‖) ^ 2 ≤
        (2 * Real.pi)⁻¹ ^ 2 * (Kb ^ 2 * Real.exp (2 * (p * r)) * besselK0 t ^ 2) :=
          mul_le_mul_of_nonneg_left hKsq hpi
      _ = (2 * Real.pi)⁻¹ ^ 2 * Kb ^ 2 * Real.exp (2 * (p * r)) * besselK0 t ^ 2 := by ring
      _ ≤ (2 * Real.pi)⁻¹ ^ 2 * Kb ^ 2 * Real.exp 1 * besselK0 t ^ 2 := by gcongr

/-- Step 5 of `convert_far`: the far kernel integral against the tiny core. -/
theorem far_kernel_bound (hq : 2 ≤ F.q) : ∃ K > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i (u : ℝ),
    A.root n i ≤ u →
    ∫⁻ x, ∫⁻ z, ENNReal.ofReal (C.Y n i x * A.farT n i z * freeKernel u (x - z) ^ 2) ≤
      (∫⁻ x, ENNReal.ofReal (C.Y n i x)) * ENNReal.ofReal (K * Real.exp (-(A.a / (2 * T.γ n))) *
        ∑ k ∈ Finset.univ.erase i, besselJ (A.cfac n (A.root n i) k * A.root n i * C.D n i k)) := by
  obtain ⟨Kb, hKb, hsub⟩ := besselK0_sub_le
  set c0 := (2 * Real.pi)⁻¹ ^ 2 * Kb ^ 2 * Real.exp 1 with hc0
  have hc0p : 0 < c0 := by positivity
  refine ⟨c0, hc0p, ?_⟩
  obtain ⟨b, hb, hprops⟩ := A.root_props hq
  obtain ⟨cX, hcX, hX⟩ := A.X_lower
  obtain ⟨ε, hε, hrad⟩ := C.rad_eq
  have hγs : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n < cX / 64 :=
    T.γ_lim.eventually (Iio_mem_nhds (by positivity))
  have hradε : ∀ᶠ n in (𝔘 : Filter ℕ), Real.exp (-(ε / T.γ n)) ≤ 1 / 4 := by
    filter_upwards [T.γ_lim.eventually (Iio_mem_nhds (half_pos hε))] with n hn
    have hγ := T.γ_pos n
    have h2 : 2 ≤ ε / T.γ n := by rw [le_div_iff₀ hγ]; linarith
    have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    calc Real.exp (-(ε / T.γ n)) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
      _ = (Real.exp 2)⁻¹ := Real.exp_neg 2
      _ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) he2
  filter_upwards [hprops, A.discard_moment hq, A.core_subset hq, sepRoot_mem C, hX, hγs, hradε]
    with n hprops hmom hsubc hmem hXn hγn hradn i u hpu
  obtain ⟨-, -, hp0, hle, -, -, -⟩ := hprops i
  have hγ := T.γ_pos n
  set p := A.root n i
  have hp1 : p ≤ 1 := hle.trans (hmem i).2
  set r := 2 * C.rad n
  have hr0 : 0 ≤ r := by simp only [r]; rw [hrad n]; positivity
  have hr2 : r ≤ 1 / 2 := by simp only [r]; rw [hrad n]; linarith
  have hpr : p * r ≤ 1 / 2 := by nlinarith
  have hXn := hXn hq
  have hrD : ∀ k, k ≠ i → r ≤ C.D n i k / 16 := by
    intro k hk
    have hXle := A.X_le n hk.symm
    have hmin : min (A.v n i) (A.v n k) ≤ 1 := (min_le_left _ _).trans (A.v_le_one n i)
    have hD : A.X n ≤ C.D n i k := hXle.trans (by
      have := norm_nonneg (C.x n i - C.x n k)
      calc min (A.v n i) (A.v n k) * C.D n i k ≤ 1 * C.D n i k :=
            mul_le_mul_of_nonneg_right hmin this
        _ = C.D n i k := one_mul _)
    have h64 : 64 < cX / T.γ n := by rw [lt_div_iff₀ hγ]; linarith
    linarith
  -- pointwise domination
  set E := Real.exp (-(A.a / (2 * T.γ n)))
  set Jk := fun k => besselJ (A.cfac n p k * p * C.D n i k)
  set g := fun (k : Fin F.q) (z : Plane) =>
    ENNReal.ofReal (A.Tk n k z * Real.exp (A.βk n p k * ‖z - C.x n k‖))
  have hpt : ∀ x z, ENNReal.ofReal (C.Y n i x * A.farT n i z * freeKernel u (x - z) ^ 2) ≤
      ∑ k ∈ Finset.univ.erase i, ENNReal.ofReal (C.Y n i x) * (ENNReal.ofReal (c0 * Jk k) * g k z) := by
    intro x z
    by_cases hYx : C.Y n i x = 0
    · simp [hYx]
    by_cases hzf : z ∈ A.farSet n i
    · obtain ⟨k, hk, hzk⟩ := Set.mem_iUnion₂.1 hzf
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      have hxc : ‖x - C.x n i‖ ≤ r := by
        have : x ∈ closedBall (C.x n i) (2 * C.rad n) ∩ F.Ω n := by
          by_contra hx
          exact hYx (by rw [C.Y_eq]; exact Set.indicator_of_notMem hx _)
        have := this.1; rwa [mem_closedBall, dist_eq_norm] at this
      have hkern := A.kernel_sq_le hKb hsub n i k hki hp0 hpu hr0 hpr (hrD k hki) hxc hzk
      refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (A.farT_le_Tk n i k hki hsubc hzk) (C.Y_nonneg n i x))
        (sq_nonneg _))) ?_
      refine le_trans ?_ (Finset.single_le_sum (f := fun k => ENNReal.ofReal (C.Y n i x) *
        (ENNReal.ofReal (c0 * Jk k) * g k z)) (fun _ _ => bot_le) hk)
      have hY0 := C.Y_nonneg n i x
      have hT0 := A.Tk_nonneg n k z
      have hJ0 : 0 ≤ Jk k := sq_nonneg _
      simp only [g]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hY0]
      refine ENNReal.ofReal_le_ofReal ?_
      have := mul_le_mul_of_nonneg_left hkern (mul_nonneg hY0 hT0)
      calc C.Y n i x * A.Tk n k z * freeKernel u (x - z) ^ 2 ≤
          C.Y n i x * A.Tk n k z * (c0 * Jk k * Real.exp (A.βk n p k * ‖z - C.x n k‖)) := this
        _ = _ := by ring
    · simp [A.farT_eq_zero n i hzf]
  -- integrate
  have hgm : ∀ k, Measurable (g k) := fun k =>
    ((A.Tk_measurable n k).mul ((continuous_const.mul
      (continuous_norm.comp (continuous_id.sub continuous_const))).rexp.measurable)).ennreal_ofReal
  have hgint : ∀ k ∈ Finset.univ.erase i, ∫⁻ z, g k z ≤ ENNReal.ofReal E := fun k _ =>
    hmom k (A.βk n p k) (A.βk_nonneg n hp0.le k) (A.βk_le n hp0.le k)
  have hinner : ∀ x, ∫⁻ z, ENNReal.ofReal (C.Y n i x * A.farT n i z * freeKernel u (x - z) ^ 2) ≤
      ENNReal.ofReal (C.Y n i x) * ∑ k ∈ Finset.univ.erase i, ENNReal.ofReal (c0 * Jk k) *
        ENNReal.ofReal E := by
    intro x
    refine (lintegral_mono (hpt x)).trans ?_
    rw [lintegral_finsetSum _ (fun k _ => ((hgm k).const_mul _).const_mul _), Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [lintegral_const_mul _ ((hgm k).const_mul _), lintegral_const_mul _ (hgm k)]
    gcongr
    exact hgint k hk
  refine (lintegral_mono hinner).trans ?_
  rw [lintegral_mul_const' _ _ (by
    exact ENNReal.sum_ne_top.2 fun k _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top)]
  gcongr
  refine le_of_eq ?_
  have hJ0 : ∀ k, 0 ≤ Jk k := fun k => sq_nonneg _
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg hc0p.le (hJ0 k)),
    ← ENNReal.ofReal_mul (Finset.sum_nonneg fun k _ => mul_nonneg hc0p.le (hJ0 k)),
    ← Finset.mul_sum]
  congr 1
  ring

end TreeAccount

end LTFixedRank
