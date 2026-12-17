import LTFixedRank.Cut.NextExterior

/-!
# The shallow problem: absorbed background and tiny cores (definitions and interfaces)

Paper, Section 5 up to Section 5.2, in the final units of a `FinalStage`.

* `W₀ = V' 𝟙_{Ωᶜ}`, `U₀ = V' 𝟙_Ω`; the retained density `D_f = Σ_{i<m} F_i²` (fields in final
  units), `Z = 𝟙_Ω min(V', (2D_f)^{1/γ})`, `U = U₀ - Z`, `W = W₀ + Z`.
* `U^γ ≤ 2 Σ_{i ≥ m} F_i²` on `{U > 0}` (`absorbed_density`); the smallness of `Z` and
  `(screenout)` for `W` are in `Shallow/AbsorbedScreen.lean` (`ShallowCells.absorbed_screen_ae`).
* `ShallowCells`: for `q ≥ 2`, the tiny cores `Y_i = U 𝟙_{B(x_i, 2s) ∩ Ω}`, `s = e^{-ε/γ}`, with
  masses `(4π + o(1))γ`, the residual `Z₀ = U - Σ Y_i` with `‖Z₀‖_∞ ≤ e^{-b/γ}`,
  `‖Z₀‖₁ ≤ e^{-b'/γ}`, and the separation `h D_{ii'} ≥ e^{-ε/γ}`; the bound
  `‖Y_i‖_p ≤ Cγ`, the free diagonal estimate, and the kernel and `(bathgram)` changes from `W`
  to `𝒲 = W + Z₀` (small positive additions).
* Proved here: `absorbed_density`, and on the window `u > 0`, the background gap and
  `u² ‖R_u^{W₀}‖ ≤ 2` (`FinalStage.norm_resolvent_W₀_le`).

Proofs owned by milestone P14.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j}

namespace FinalStage

variable (F : FinalStage T)

/-- The smallest shallow momentum `h = a_q` in final units. -/
def h (n : ℕ) : ℝ := T.k n j / T.k n (F.m + 1)

/-- The shallow momenta `a_i = k_{m+i}` in final units, `i = 1, …, q`. -/
def a (n : ℕ) (i : Fin F.q) : ℝ := T.k n (F.m + 1 + i) / T.k n (F.m + 1)

/-- The compact background `W₀ = V' 𝟙_{Ωᶜ}`. -/
def W₀ (n : ℕ) : Plane → ℝ := (F.Ω n)ᶜ.indicator (F.V' n)

/-- The exterior potential `U₀ = V' 𝟙_Ω`. -/
def U₀ (n : ℕ) : Plane → ℝ := (F.Ω n).indicator (F.V' n)

/-- The fields in final units, `F'_i(x) = s₀^{-γ} F_i(x / s₀)`, `s₀ = k_{m+1}`. -/
def field (n : ℕ) (i : Fin (T.el n).M) : Plane → ℝ :=
  fun x => T.k n (F.m + 1) ^ (-T.γ n) * elField (T.el n) i ((T.k n (F.m + 1))⁻¹ • x)

/-- The retained density `D_f = Σ_{i < m} F'_i²`. -/
def Df (n : ℕ) : Plane → ℝ :=
  fun x => ∑ i : Fin (T.el n).M, if (i : ℕ) < F.m then F.field n i x ^ 2 else 0

/-- The absorbed part `Z = 𝟙_Ω min(V', (2 D_f)^{1/γ})`. -/
def Z (n : ℕ) : Plane → ℝ :=
  (F.Ω n).indicator fun x => min (F.V' n x) ((2 * F.Df n x) ^ (1 / T.γ n))

/-- The residual exterior potential `U = U₀ - Z`. -/
def U (n : ℕ) : Plane → ℝ := F.U₀ n - F.Z n

/-- The absorbed background `W = W₀ + Z`. -/
def W (n : ℕ) : Plane → ℝ := F.W₀ n + F.Z n

end FinalStage

namespace FinalStage

variable (F : FinalStage T)

private theorem V'_nonneg (n : ℕ) (x : Plane) : 0 ≤ F.V' n x := by
  rw [F.V'_eq]
  exact mul_nonneg (sq_nonneg _) ((T.opt n).admissible.2.1 _)

private theorem Df_nonneg (n : ℕ) (x : Plane) : 0 ≤ F.Df n x :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> positivity

end FinalStage

private theorem OptSeq.k_nonneg (T : OptSeq j) (n i : ℕ) : 0 ≤ T.k n i := Real.sqrt_nonneg _

/-- On `{U > 0}` the residual exterior potential is controlled by the shallow fields:
`U^γ ≤ V'^γ = D_f + Σ_{i ≥ m} F'_i²` and `V'^γ > 2 D_f` there. -/
theorem absorbed_density (F : FinalStage T) : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ᵐ x ∂volume,
    0 < F.U n x → F.U n x ^ T.γ n ≤ 2 * ∑ i : Fin (T.el n).M,
      if F.m ≤ (i : ℕ) then F.field n i x ^ 2 else 0 := by
  refine Eventually.of_forall fun n => ?_
  have hγ : 0 < T.γ n := T.γ_pos n
  set γ := T.γ n with hγdef
  set k := T.k n (F.m + 1) with hkdef
  have hk0 : 0 ≤ k := T.k_nonneg n _
  rcases hk0.eq_or_lt with hk | hk
  · refine Eventually.of_forall fun x hx => ?_
    have hV : F.V' n x = 0 := by rw [F.V'_eq, rescale, ← hkdef, ← hk]; simp
    have hU : F.U n x = 0 := by
      simp only [FinalStage.U, FinalStage.U₀, FinalStage.Z, Pi.sub_apply]
      by_cases hxΩ : x ∈ F.Ω n
      · rw [Set.indicator_of_mem hxΩ, Set.indicator_of_mem hxΩ, hV,
          min_eq_left (Real.rpow_nonneg (mul_nonneg zero_le_two (F.Df_nonneg n x)) _), sub_self]
      · rw [Set.indicator_of_notMem hxΩ, Set.indicator_of_notMem hxΩ, sub_self]
    exact absurd hx (by rw [hU]; exact lt_irrefl 0)
  have hsum := sum_sq_elField hγ (T.el n)
  have hpull := (Measure.quasiMeasurePreserving_smul (volume : Measure Plane)
    (inv_ne_zero hk.ne')).ae_eq_comp hsum
  filter_upwards [hpull] with x hx hUx
  simp only [Function.comp_apply] at hx
  set v := (T.opt n).V (k⁻¹ • x) with hv
  have hv0 : 0 ≤ v := (T.opt n).admissible.2.1 _
  have hV'x : F.V' n x = k⁻¹ ^ 2 * v := by rw [F.V'_eq]; simp [rescale, OptSeq.V, hv, hkdef]
  -- `V'^γ = Σ_i F'_i²`
  have hscale : (k⁻¹ ^ 2) ^ γ = (k ^ (-γ)) ^ 2 := by
    rw [Real.rpow_neg hk0, inv_pow, inv_pow, Real.inv_rpow (by positivity),
      Real.rpow_pow_comm hk0]
  have hfield : ∀ i, F.field n i x ^ 2 = (k ^ (-γ)) ^ 2 * elField (T.el n) i (k⁻¹ • x) ^ 2 := by
    intro i; simp only [FinalStage.field, ← hkdef, ← hγdef]; ring
  have htot : F.V' n x ^ γ = ∑ i, F.field n i x ^ 2 := by
    rw [hV'x, Real.mul_rpow (by positivity) hv0, hscale, hx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (hfield i).symm
  set Ds := ∑ i : Fin (T.el n).M, if F.m ≤ (i : ℕ) then F.field n i x ^ 2 else 0
  have hsplit : ∑ i, F.field n i x ^ 2 = F.Df n x + Ds := by
    simp only [FinalStage.Df, Ds, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : (i : ℕ) < F.m
    · simp [hi, not_le.mpr hi]
    · simp [hi, not_lt.mp hi]
  have hDf0 : 0 ≤ F.Df n x := F.Df_nonneg n x
  -- on `{U > 0}`: `x ∈ Ω` and `(2 D_f)^{1/γ} < V'`
  have hxΩ : x ∈ F.Ω n := by
    by_contra hxΩ
    simp [FinalStage.U, FinalStage.U₀, FinalStage.Z, hxΩ] at hUx
  set a := F.V' n x
  set b := (2 * F.Df n x) ^ (1 / γ)
  have ha0 : 0 ≤ a := F.V'_nonneg n x
  have hb0 : 0 ≤ b := Real.rpow_nonneg (by positivity) _
  have hUeq : F.U n x = a - min a b := by
    simp only [FinalStage.U, FinalStage.U₀, FinalStage.Z, Pi.sub_apply, Set.indicator_of_mem hxΩ]
    rfl
  have hba : b < a := by
    by_contra hab
    rw [hUeq, min_eq_left (not_lt.mp hab), sub_self] at hUx
    exact lt_irrefl 0 hUx
  have hUa : F.U n x ≤ a := by rw [hUeq]; linarith [le_min ha0 hb0]
  have hUγ : F.U n x ^ γ ≤ a ^ γ := Real.rpow_le_rpow hUx.le hUa hγ.le
  have hbγ : b ^ γ = 2 * F.Df n x := by
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one]
  have hlt : 2 * F.Df n x < a ^ γ := hbγ ▸ Real.rpow_lt_rpow hb0 hba hγ
  have haγ : a ^ γ = F.Df n x + Ds := by rw [htot, hsplit]
  linarith

namespace FinalStage

variable (F : FinalStage T)

private theorem m_succ_le (F : FinalStage T) : F.m + 1 ≤ j := by
  have := F.m_add_q; have := F.one_le_q; omega

private theorem h_pos_aux (n : ℕ) : 0 < F.h n :=
  div_pos (T.k_pos n (by have := F.m_succ_le; omega) le_rfl) (T.k_pos n (by omega) F.m_succ_le)

private theorem pos_of_mem_window {n : ℕ} {u : ℝ} (hu : u ∈ shallowWindow (T.γ n) (F.h n)) : 0 < u :=
  lt_of_lt_of_le (by have := F.h_pos_aux n; positivity) hu.1

private theorem V'_measurable (n : ℕ) : Measurable (F.V' n) := by
  rw [F.V'_eq]
  have hV := (T.opt n).admissible.1
  unfold rescale
  exact measurable_const.mul (hV.comp ((measurable_const_smul _).const_add _))

private theorem V'_memLp (n : ℕ) : MemLp (F.V' n) (ENNReal.ofReal (1 + T.γ n)) := by
  have hk := T.k_pos n (by omega) F.m_succ_le
  have hV := (T.opt n).admissible
  have h1 : MemLp (T.opt n).V (ENNReal.ofReal (1 + T.γ n))
      (Measure.map ((T.k n (F.m + 1))⁻¹ • ·) volume) := by
    rw [Measure.map_addHaar_smul (volume : Measure Plane) (inv_ne_zero hk.ne')]
    exact hV.2.2.1.smul_measure ENNReal.ofReal_ne_top
  have h2 := (memLp_map_measure_iff hV.1.aestronglyMeasurable
    (measurable_const_smul _).aemeasurable).mp h1
  rw [F.V'_eq]
  convert h2.const_mul ((T.k n (F.m + 1))⁻¹ ^ 2) using 1
  ext x
  simp [rescale, OptSeq.V]

private theorem W₀_measurable (n : ℕ) : Measurable (F.W₀ n) :=
  (F.V'_measurable n).indicator (F.Ω_meas n).compl

private theorem W₀_memLp (n : ℕ) : MemLp (F.W₀ n) (ENNReal.ofReal (1 + T.γ n)) :=
  (F.V'_memLp n).indicator (F.Ω_meas n).compl.nullMeasurableSet

private theorem W₀_nonneg (n : ℕ) (x : Plane) : 0 ≤ F.W₀ n x :=
  Set.indicator_nonneg (fun x _ => F.V'_nonneg n x) x

/-- On the window, every min–max value of the compact background is `0` or at least `4u²`. -/
theorem W₀_gap : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n),
    ∀ i, 1 ≤ i → kSq (F.W₀ n) i = 0 ∨ ENNReal.ofReal (4 * u ^ 2) ≤ kSq (F.W₀ n) i := by
  filter_upwards [F.background] with n hn u hu i hi
  by_cases hmi : F.m + 1 ≤ i
  · left
    exact le_antisymm (hn.1 ▸ kSq_antitone _ hmi) bot_le
  · right
    exact (hn.2 u hu (by omega)).trans (kSq_antitone _ (by omega))

/-- `u² ‖R_u^{W₀}‖ ≤ 2` throughout the window. -/
theorem norm_resolvent_W₀_le : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n),
    u ^ 2 * ‖resolvent (F.W₀ n) u‖ ≤ 2 := by
  filter_upwards [F.W₀_gap] with n hn u hu
  exact norm_resolvent_le_of_gap (T.γ_pos n) (F.W₀_memLp n) (F.W₀_measurable n)
    (F.W₀_nonneg n) (F.pos_of_mem_window hu) (hn u hu)

end FinalStage

/-- The tiny cores of the shallow problem (`q ≥ 2`). -/
structure ShallowCells (F : FinalStage T) where
  x : ℕ → Fin F.q → Plane
  rad : ℕ → ℝ
  rad_eq : ∃ ε > 0, ∀ n, rad n = Real.exp (-(ε / T.γ n))
  Y : ℕ → Fin F.q → Plane → ℝ
  Y_eq : ∀ n i, Y n i = (closedBall (x n i) (2 * rad n) ∩ F.Ω n).indicator (F.U n)
  disjoint : ∀ n, Pairwise fun i i' => Disjoint (closedBall (x n i) (2 * rad n))
    (closedBall (x n i') (2 * rad n))
  mass : ∀ i, IsO1 fun n => mass (Y n i) Set.univ / (4 * Real.pi * T.γ n) - 1
  residual : ∃ b b' : ℝ, 0 < b ∧ 0 < b' ∧ ∀ᶠ n in (𝔘 : Filter ℕ),
    (∀ᵐ x ∂volume, F.U n x - ∑ i, Y n i x ≤ Real.exp (-(b / T.γ n))) ∧
      ∫⁻ x, ENNReal.ofReal (F.U n x - ∑ i, Y n i x) ≤ ENNReal.ofReal (Real.exp (-(b' / T.γ n)))
  /-- `γ log₊(1/(h D_{ii'})) → 0`, written as `h D_{ii'} ≥ e^{-ε/γ}` eventually -/
  sep : ∀ i i', i ≠ i' → ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
    Real.exp (-(ε / T.γ n)) ≤ F.h n * ‖x n i - x n i'‖
  /-- each pole is either infinitely deep or separated from the cells:
  `|x_i - X_l| ≥ e^{-c/γ}` eventually, for every `c > 0` -/
  pole_alt : ∀ l, (Tendsto (fun n => T.γ n * Real.log (F.s n l)) (𝔘 : Filter ℕ) atTop) ∨
    ∀ i, ∀ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), Real.exp (-(c / T.γ n)) ≤ ‖x n i - F.X n l‖
  Y_meas : ∀ n i, Measurable (Y n i)
  Y_int : ∀ n i, Integrable (Y n i)
  /-- `‖Y_i‖_p ≤ C γ` -/
  Y_lp : ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
    eLpNorm (Y n i) (ENNReal.ofReal (Exps.p (T.γ n))) volume ≤ ENNReal.ofReal (C * T.γ n)
  /-- the free diagonal block is `o(1)`-close (Hilbert–Schmidt) to a constant on `Y_i ⊗ Y_i` -/
  free_diag : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i,
    ∃ c : ℝ, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Y n i x * Y n i y * (freeKernel u (x - y) - c) ^ 2) ≤
      ENNReal.ofReal ε
  /-- small positive addition `Z₀ = U - Σ Y_i`: the kernel of `𝒲 = W + Z₀` differs from that of
  `W` by at most `εγ G_u` on `Ω × Ω` -/
  bg_kernel : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n),
    ∀ᵐ p ∂(volume.prod volume), p.1 ∈ F.Ω n → p.2 ∈ F.Ω n →
      |resolventKernel (F.W n + (F.U n - ∑ i, Y n i)) u p.1 p.2 -
          resolventKernel (F.W n) u p.1 p.2| ≤ ε * T.γ n * freeKernel u (p.1 - p.2)
  /-- the same kernel change in Hilbert–Schmidt form on `Y_i ⊗ Y_i` -/
  bg_kernel_hs : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i,
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Y n i x * Y n i y *
      (resolventKernel (F.W n + (F.U n - ∑ i, Y n i)) u x y - resolventKernel (F.W n) u x y) ^ 2) ≤
      ENNReal.ofReal ε
  /-- `(bathgram)` in vector form: `‖(R_u^𝒲 - R_u^W) g‖ ≤ εγ ‖R_u^W g‖` for every `g ∈ L²`
  (from `R^𝒲 - R^W = R^𝒲 Z₀ R^W` and `u^{-2} ‖Z₀‖_∞ = o(γ)`); with `g = √Y f` it gives the
  operator bound `‖u (R^𝒲 - R^W) √Y‖ ≤ εγ ‖u R^W √Y‖` -/
  bathgram : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ g : L2,
    ‖(resolvent (F.W n + (F.U n - ∑ i, Y n i)) u - resolvent (F.W n) u) g‖ ≤
      ε * T.γ n * ‖resolvent (F.W n) u g‖

/-- Distinct cells have distinct centres (at every index, from disjointness and `rad > 0`). -/
theorem ShallowCells.x_ne {F : FinalStage T} (C : ShallowCells F) (n : ℕ) {i k : Fin F.q}
    (hik : i ≠ k) : C.x n i ≠ C.x n k := by
  intro h
  obtain ⟨ε, -, hrad⟩ := C.rad_eq
  have hr : 0 ≤ 2 * C.rad n := by rw [hrad n]; positivity
  exact Set.disjoint_left.1 (C.disjoint n hik) (mem_closedBall_self hr)
    (h ▸ mem_closedBall_self hr)

/-- The residual bounds as an essential sup and a lower Lebesgue integral. -/
theorem ShallowCells.residual_ae {F : FinalStage T} (C : ShallowCells F) :
    ∃ b b' : ℝ, 0 < b ∧ 0 < b' ∧ ∀ᶠ n in (𝔘 : Filter ℕ),
      (∀ᵐ x ∂volume, F.U n x - ∑ i, C.Y n i x ≤ Real.exp (-(b / T.γ n))) ∧
        ∫⁻ x, ENNReal.ofReal (F.U n x - ∑ i, C.Y n i x) ≤
          ENNReal.ofReal (Real.exp (-(b' / T.γ n))) :=
  C.residual

/-- Separation of the cells, `h D_{ii'} ≥ e^{-ε/γ}` eventually. -/
theorem ShallowCells.sep_exp {F : FinalStage T} (C : ShallowCells F) :
    ∀ i i', i ≠ i' → ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      Real.exp (-(ε / T.γ n)) ≤ F.h n * ‖C.x n i - C.x n i'‖ :=
  C.sep

/-- The separation in its logarithmic form, `γ log₊(1/(h D_{ii'})) → 0`. -/
theorem ShallowCells.sep_isO1 {F : FinalStage T} (C : ShallowCells F) :
    ∀ i i', i ≠ i' →
      IsO1 fun n => T.γ n * max 0 (Real.log (1 / (F.h n * ‖C.x n i - C.x n i'‖))) := by
  intro i i' hii
  rw [isO1_iff]
  intro ε hε
  filter_upwards [C.sep i i' hii (ε / 2) (by positivity)] with n hn
  have hγ := T.γ_pos n
  have hD : 0 < F.h n * ‖C.x n i - C.x n i'‖ := lt_of_lt_of_le (Real.exp_pos _) hn
  have hlog := (Real.le_log_iff_exp_le hD).2 hn
  have h1 : Real.log (1 / (F.h n * ‖C.x n i - C.x n i'‖)) ≤ ε / 2 / T.γ n := by
    rw [one_div, Real.log_inv]; linarith
  have h2 : max 0 (Real.log (1 / (F.h n * ‖C.x n i - C.x n i'‖))) ≤ ε / 2 / T.γ n :=
    max_le (by positivity) h1
  rw [abs_of_nonneg (mul_nonneg hγ.le (le_max_left _ _))]
  calc T.γ n * max 0 (Real.log (1 / (F.h n * ‖C.x n i - C.x n i'‖)))
      ≤ T.γ n * (ε / 2 / T.γ n) := mul_le_mul_of_nonneg_left h2 hγ.le
    _ = ε / 2 := by field_simp
    _ < ε := by linarith


end LTFixedRank
