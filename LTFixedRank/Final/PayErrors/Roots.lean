import LTFixedRank.Final.PayErrors.Cells
import LTFixedRank.Tree.Completions
import LTFixedRank.Optimizer.Existence.Basic

/-!
# The physical roots of the enlarged cells

Paper, Section 7. For the enlarged cell `Ŷ_i = U 𝟙_{E_i}` let `p_i` be the `(m+1)`-st momentum of
`W + Ŷ_i` and `δ_i = log(b_i/p_i)` with the separate root `b_i` of `𝒲 + Y_i`, `𝒲 = W + Z₀`.
Eventually the tiny core of `i` lies in `E_i` (`core_subset`), so
`𝒲 + Y_i = W + Ŷ_i + R_i` with `0 ≤ R_i ≤ e^{-b/γ}` (`rest_bounds`: `R_i` vanishes on `E_i` and
equals `Z₀` off `E_i`). Min–max and `oneCell_root` give `p_i` in the window, the
Birman–Schwinger test `eig ≥ 1`, `0 ≤ δ_i ≤ e^{-b/γ}/h² → 0`, and with the matching
`b_i = e^{o(1)} a_{π i}` also `p_i = e^{o(1)} a_{π i}`.

`convert_bound` is the one-cell comparison `(convert)` given `FarBound`. The residual
`U 𝟙_{Ω \ ⋃ E_k} ≤ ξ` costs `ξ/h²` by min–max (`kSq_add_bdd_le`, a.e. version via
`kSq_congr_ae`); the far additions `T_k`, `k ≠ i`, cost `FarBound`, proved as `convert_far` in
`Final/PayErrors/Convert.lean`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

namespace TreeAccount

variable (A : TreeAccount C)

/-- The enlarged cell potential `Ŷ_i = U 𝟙_{E_i}`. -/
def hatY (n : ℕ) (i : Fin F.q) : Plane → ℝ := (A.cell n i).indicator (F.U n)

/-- The physical root `p_i` of `W + Ŷ_i` at the index `m + 1`. -/
def root (n : ℕ) (i : Fin F.q) : ℝ := momentum (F.W n + A.hatY n i) (F.m + 1)

/-- `δ_i = log(b_i/p_i)`. -/
def delta (n : ℕ) (i : Fin F.q) : ℝ := Real.log (C.sepRoot n i / A.root n i)

/-- The remainder `𝒲 + Y_i - (W + Ŷ_i)` before truncation. -/
def restRaw (n : ℕ) (i : Fin F.q) : Plane → ℝ := C.bg n + C.Y n i - (F.W n + A.hatY n i)

/-- The remainder `R_i`, truncated at the residual bound `e^{-b/γ}` (`b` from
`ShallowCells.residual_ae`); it equals `restRaw` almost everywhere (`bg_add_Y_ae`). -/
def rest (n : ℕ) (i : Fin F.q) : Plane → ℝ :=
  fun x => min (A.restRaw n i x) (Real.exp (-(C.residual_ae.choose / T.γ n)))

theorem hatY_measurable (n : ℕ) (i : Fin F.q) : Measurable (A.hatY n i) :=
  (F.U_measurable n).indicator (A.cell_meas n i)

theorem hatY_nonneg (n : ℕ) (i : Fin F.q) (x : Plane) : 0 ≤ A.hatY n i x :=
  Set.indicator_nonneg (fun x _ => F.U_nonneg n x) x

theorem hatY_le_U (n : ℕ) (i : Fin F.q) (x : Plane) : A.hatY n i x ≤ F.U n x := by
  unfold hatY
  by_cases hx : x ∈ A.cell n i
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]; exact F.U_nonneg n x

theorem core_subset (hq : 2 ≤ F.q) : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
    closedBall (C.x n i) (2 * C.rad n) ∩ F.Ω n ⊆ A.cell n i := by
  obtain ⟨c, hc, hX⟩ := A.X_lower
  obtain ⟨ε, hε, hrad⟩ := C.rad_eq
  have hγ : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n < c / 16 :=
    T.γ_lim.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hX, hγ] with n hXn hγn i
  have hXn := hXn hq
  have hγ0 := T.γ_pos n
  have hv := A.v_pos n i
  have hv1 := A.v_le_one n i
  have hr : C.rad n ≤ 1 := by
    rw [hrad n]; exact Real.exp_le_one_iff.2 (by have := div_pos hε hγ0; linarith)
  have h16 : 16 < c / T.γ n := by rw [lt_div_iff₀ hγ0]; linarith
  have hR : 2 * C.rad n < A.X n / (8 * A.v n i) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith
  rintro x ⟨hx1, hx2⟩
  exact ⟨hx2, closedBall_subset_ball hR hx1⟩

theorem Y_eq_zero_of_notMem (n : ℕ) (i : Fin F.q)
    (hsub : closedBall (C.x n i) (2 * C.rad n) ∩ F.Ω n ⊆ A.cell n i) {x : Plane}
    (hx : x ∉ A.cell n i) : C.Y n i x = 0 := by
  rw [C.Y_eq]
  exact Set.indicator_of_notMem (fun h => hx (hsub h)) _

theorem Y_le_hatY (n : ℕ) (i : Fin F.q)
    (hsub : closedBall (C.x n i) (2 * C.rad n) ∩ F.Ω n ⊆ A.cell n i) (x : Plane) :
    C.Y n i x ≤ A.hatY n i x := by
  by_cases hx : x ∈ A.cell n i
  · unfold hatY; rw [Set.indicator_of_mem hx]; exact C.Y_le_U n i x
  · rw [A.Y_eq_zero_of_notMem n i hsub hx]; exact A.hatY_nonneg n i x

theorem rest_measurable (n : ℕ) (i : Fin F.q) : Measurable (A.rest n i) := by
  have : Measurable (A.restRaw n i) := by
    unfold restRaw ShallowCells.bg FinalStage.W
    exact (((F.W₀_measurable n).add (F.Z_measurable n)).add (C.residual_measurable n)).add
      (C.Y_measurable n i) |>.sub (((F.W₀_measurable n).add (F.Z_measurable n)).add
        (A.hatY_measurable n i))
  exact this.min measurable_const

theorem restRaw_apply (n : ℕ) (i : Fin F.q) (x : Plane) :
    A.restRaw n i x = (F.U n x - ∑ k, C.Y n k x) + C.Y n i x - A.hatY n i x := by
  simp only [restRaw, ShallowCells.bg, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
  ring

theorem restRaw_eq_zero_of_mem (n : ℕ) (i : Fin F.q)
    (hsub : ∀ k, closedBall (C.x n k) (2 * C.rad n) ∩ F.Ω n ⊆ A.cell n k) {x : Plane}
    (hx : x ∈ A.cell n i) : A.restRaw n i x = 0 := by
  have hcellY : ∀ k, k ≠ i → C.Y n k x = 0 := fun k hk =>
    A.Y_eq_zero_of_notMem n k (hsub k) (Set.disjoint_left.1 (A.cell_disjoint n hk.symm) hx)
  have hsum : ∑ k, C.Y n k x = C.Y n i x := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    rw [Finset.sum_eq_zero fun k hk => hcellY k (Finset.ne_of_mem_erase hk), zero_add]
  have hY : A.hatY n i x = F.U n x := by unfold hatY; rw [Set.indicator_of_mem hx]
  rw [A.restRaw_apply, hsum, hY]; ring

theorem restRaw_eq_of_notMem (n : ℕ) (i : Fin F.q)
    (hsub : ∀ k, closedBall (C.x n k) (2 * C.rad n) ∩ F.Ω n ⊆ A.cell n k) {x : Plane}
    (hx : x ∉ A.cell n i) : A.restRaw n i x = F.U n x - ∑ k, C.Y n k x := by
  have hY : A.hatY n i x = 0 := by unfold hatY; rw [Set.indicator_of_notMem hx]
  rw [A.restRaw_apply, hY, A.Y_eq_zero_of_notMem n i (hsub i) hx]; ring

theorem rest_eq_zero_of_mem (n : ℕ) (i : Fin F.q)
    (hsub : ∀ k, closedBall (C.x n k) (2 * C.rad n) ∩ F.Ω n ⊆ A.cell n k) {x : Plane}
    (hx : x ∈ A.cell n i) : A.rest n i x = 0 := by
  simp only [rest, A.restRaw_eq_zero_of_mem n i hsub hx]
  exact min_eq_left (Real.exp_pos _).le

theorem rest_le_U_of_notMem (n : ℕ) (i : Fin F.q)
    (hsub : ∀ k, closedBall (C.x n k) (2 * C.rad n) ∩ F.Ω n ⊆ A.cell n k) {x : Plane}
    (hx : ∀ k, x ∉ A.cell n k) : A.rest n i x ≤ F.U n x := by
  have hsum : ∑ k, C.Y n k x = 0 :=
    Finset.sum_eq_zero fun k _ => A.Y_eq_zero_of_notMem n k (hsub k) (hx k)
  refine (min_le_left _ _).trans ?_
  rw [A.restRaw_eq_of_notMem n i hsub (hx i), hsum, sub_zero]

/-- `𝒲 + Y_i = W + R_i + Ŷ_i` almost everywhere (the truncation is inactive a.e.). -/
theorem bg_add_Y_ae (hq : 2 ≤ F.q) : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
    C.bg n + C.Y n i =ᵐ[volume] F.W₀ n + F.Z n + A.rest n i + A.hatY n i := by
  obtain ⟨b', -, -, hres⟩ := C.residual_ae.choose_spec
  filter_upwards [hres, A.core_subset hq] with n hres hsub i
  filter_upwards [hres.1] with x hx
  have hcap : A.restRaw n i x ≤ Real.exp (-(C.residual_ae.choose / T.γ n)) := by
    by_cases hxi : x ∈ A.cell n i
    · rw [A.restRaw_eq_zero_of_mem n i hsub hxi]; exact (Real.exp_pos _).le
    · rw [A.restRaw_eq_of_notMem n i hsub hxi]; exact hx
  have hr : A.rest n i x = A.restRaw n i x := min_eq_left hcap
  simp only [Pi.add_apply, hr, restRaw, FinalStage.W, Pi.sub_apply]
  ring

theorem rest_bounds (hq : 2 ≤ F.q) : ∃ b > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i x,
    0 ≤ A.rest n i x ∧ A.rest n i x ≤ Real.exp (-(b / T.γ n)) := by
  obtain ⟨b', hb, -, -⟩ := C.residual_ae.choose_spec
  refine ⟨C.residual_ae.choose, hb, ?_⟩
  filter_upwards [A.core_subset hq] with n hsub i x
  refine ⟨le_min ?_ (Real.exp_pos _).le, min_le_right _ _⟩
  by_cases hx : x ∈ A.cell n i
  · rw [A.restRaw_eq_zero_of_mem n i hsub hx]
  · rw [A.restRaw_eq_of_notMem n i hsub hx]
    have h0 := C.residual_nonneg n x
    simpa using h0

theorem hatY_admissible (hq : 2 ≤ F.q) : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
    Admissible (T.γ n) (A.hatY n i) := by
  filter_upwards [C.eventually_Y_admissible, A.core_subset hq] with n hY hsub i
  refine ⟨A.hatY_measurable n i, A.hatY_nonneg n i,
    F.memLp_of_le_V' n (A.hatY_measurable n i) (A.hatY_nonneg n i)
      (fun x => (A.hatY_le_U n i x).trans (F.U_le_V' n x)), fun h0 => (hY i).2.2.2 ?_⟩
  filter_upwards [h0] with x hx
  have := A.Y_le_hatY n i (hsub i) x
  have := C.Y_nonneg n i x
  simp only [Pi.zero_apply] at hx ⊢
  linarith

/-- The properties of the physical roots obtained by min–max. -/
theorem root_props (hq : 2 ≤ F.q) : ∃ b > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
    A.root n i ∈ shallowWindow (T.γ n) (F.h n) ∧
      1 ≤ eig (bsBg (F.W n) (A.hatY n i) (A.root n i)) 1 ∧
      0 < A.root n i ∧ A.root n i ≤ C.sepRoot n i ∧
      C.sepRoot n i ^ 2 ≤ A.root n i ^ 2 + Real.exp (-(b / T.γ n)) ∧
      2 * Real.exp (-(b / T.γ n)) ≤ F.h n ^ 2 ∧ F.h n ≤ C.sepRoot n i := by
  obtain ⟨b, hb, hrest⟩ := A.rest_bounds hq
  obtain ⟨c, hc, hsmall⟩ := absorbed_Z_small F
  refine ⟨b, hb, ?_⟩
  have hγ1 : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n < 1 := T.γ_lim.eventually (Iio_mem_nhds one_pos)
  filter_upwards [hrest, hsmall, hγ1, A.hatY_admissible hq, sepRoot_mem C, F.background,
    F.eventually_two_exp_le_h_sq hb, A.bg_add_Y_ae hq] with n hrest hsmall hγ1 hadm hmem hbg
    ⟨hh0, hδh⟩ hbgY i
  have hγ := T.γ_pos n
  have hWp : MemLp (F.W₀ n + F.Z n) (ENNReal.ofReal (1 + T.γ n)) :=
    F.memLp_of_le_V' n ((F.W₀_measurable n).add (F.Z_measurable n))
      (fun x => add_nonneg (F.W₀_nonneg n x) (F.Z_nonneg n x)) (fun x => F.W_le_V' n x)
  have hsep : C.sepRoot n i = momentum (F.W₀ n + F.Z n + A.rest n i + A.hatY n i) (F.m + 1) := by
    rw [ShallowCells.sepRoot, momentum, momentum, kSq_congr_ae (hbgY i)]
  have hroot := hmem i
  have hhs := (hmem i).1
  rw [hsep] at hroot
  obtain ⟨hwin, heig, -⟩ := oneCell_root (Y := A.hatY n i) (Z₀ := A.rest n i) (c := c)
    hγ hγ1.le (F.W₀_measurable n) (F.W₀_nonneg n) (F.Z_measurable n) (F.Z_nonneg n) hWp
    ((F.W₀_integrable n).add (F.Z_integrable n hγ1.le)) (hadm i) (A.rest_measurable n i) (fun x => (hrest i x).1) (fun x => (hrest i x).2) hh0
    (F.h_le_one n) (by linarith) hroot hbg.1 hbg.2 hsmall
  have hW : F.W n = F.W₀ n + F.Z n := rfl
  have hwin' : A.root n i ∈ shallowWindow (T.γ n) (F.h n) := by
    simpa [root, hW] using hwin
  have hp0 : 0 < A.root n i := by
    have := hwin'.1
    have : 0 < F.h n ^ 2 * Real.exp (-(T.γ n ^ (-(1 / 2 : ℝ)))) / 2 := by positivity
    linarith
  -- min–max for the bounded remainder
  have hWY : Admissible (T.γ n) (F.W n + A.hatY n i) :=
    admissible_add_of_admissible ((F.W₀_measurable n).add (F.Z_measurable n))
      (fun x => add_nonneg (F.W₀_nonneg n x) (F.Z_nonneg n x)) hWp (hadm i)
  have hfin : kSq (F.W n + A.hatY n i) (F.m + 1) ≠ ⊤ := kSq_ne_top hγ hWY (by omega)
  have hcomm : F.W₀ n + F.Z n + A.rest n i + A.hatY n i = (F.W n + A.hatY n i) + A.rest n i := by
    rw [hW]; abel
  have hup := kSq_add_bdd_le (V := F.W n + A.hatY n i) (A.rest_measurable n i)
    (fun x => (hrest i x).1) (fun x => (hrest i x).2) (F.m + 1)
  have hlow := kSq_le_kSq_add_bdd (V := F.W n + A.hatY n i) (A.rest_measurable n i)
    (fun x => (hrest i x).1) (fun x => (hrest i x).2) (F.m + 1)
  have hfin' : kSq (F.W n + A.hatY n i + A.rest n i) (F.m + 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩) hup
  have hb2 : C.sepRoot n i ^ 2 = (kSq (F.W n + A.hatY n i + A.rest n i) (F.m + 1)).toReal := by
    rw [hsep, hcomm]; exact momentum_sq
  have hp2 : A.root n i ^ 2 = (kSq (F.W n + A.hatY n i) (F.m + 1)).toReal := momentum_sq
  have hle : A.root n i ≤ C.sepRoot n i := by
    rw [root, hsep, hcomm, momentum, momentum]
    exact Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin' hlow)
  have hsq : C.sepRoot n i ^ 2 ≤ A.root n i ^ 2 + Real.exp (-(b / T.γ n)) := by
    rw [hb2, hp2]
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩) hup
    rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  exact ⟨hwin', by simpa [root, hW] using heig, hp0, hle, hsq, hδh, hhs⟩

/-- The far cells `⋃_{k ≠ i} E_k`. -/
def farSet (n : ℕ) (i : Fin F.q) : Set Plane := ⋃ k ∈ Finset.univ.erase i, A.cell n k

/-- The far additions `Σ_{k ≠ i} T_k = R_i 𝟙_{⋃_{k ≠ i} E_k}`. -/
def farT (n : ℕ) (i : Fin F.q) : Plane → ℝ := (A.farSet n i).indicator (A.rest n i)

/-- The intermediate root of `W + Ŷ_i + Σ_{k ≠ i} T_k` (all cells, no residual). -/
def midRoot (n : ℕ) (i : Fin F.q) : ℝ :=
  momentum (F.W n + A.hatY n i + A.farT n i) (F.m + 1)

theorem farSet_meas (n : ℕ) (i : Fin F.q) : MeasurableSet (A.farSet n i) :=
  Finset.measurableSet_biUnion _ fun k _ => A.cell_meas n k

theorem U_eq_zero_of_notMem (n : ℕ) {x : Plane} (hx : x ∉ F.Ω n) : F.U n x = 0 := by
  simp [FinalStage.U, FinalStage.U₀, FinalStage.Z, Set.indicator_of_notMem hx]

/-- The analytic core of `(convert)`: adding the far additions `T_k`, `k ≠ i`, to the one-cell
operator `W + Ŷ_i` moves its root by at most `ε Σ_{k ≠ i} J(c_{ik} p_i D_{ik})`. Proved as
`TreeAccount.convert_far` (`Final/PayErrors/Convert.lean`). -/
def FarBound : Prop := ∃ K > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
    Real.log (A.midRoot n i / A.root n i) ≤ K * Real.exp (-(A.a / (2 * T.γ n))) *
      ∑ k ∈ Finset.univ.erase i, besselJ (A.cfac n (A.root n i) k * A.root n i * C.D n i k)

/-- `(convert)` for the physical roots: the residual outside the cells costs `ξ/h²` by min–max,
the far cells cost `FarBound`. -/
theorem convert_bound (hj : 2 ≤ j) (hq : 2 ≤ F.q) (hfar0 : A.FarBound) :
    ∃ K > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ ξ : ℝ,
    0 ≤ ξ → (∀ᵐ x ∂volume, x ∈ F.Ω n → (∀ i, x ∉ A.cell n i) → F.U n x ≤ ξ) → ∀ i,
      A.delta n i ≤ K * ξ / F.h n ^ 2 + K * Real.exp (-(A.a / (2 * T.γ n))) *
        ∑ k ∈ Finset.univ.erase i, besselJ (A.cfac n (A.root n i) k * A.root n i * C.D n i k) := by
  obtain ⟨K, hK, hfar⟩ := hfar0
  obtain ⟨b, hb, hprops⟩ := A.root_props hq
  obtain ⟨b', hb', hrest⟩ := A.rest_bounds hq
  refine ⟨max K 1, by positivity, ?_⟩
  filter_upwards [hfar, hprops, hrest, A.core_subset hq, A.hatY_admissible hq,
    A.bg_add_Y_ae hq] with n hfar hprops hrest hsub hadm hbgY ξ hξ hdis i
  obtain ⟨-, -, hp0, hle, hsq, hEh, hhs⟩ := hprops i
  have hγ := T.γ_pos n
  set E := Real.exp (-(b' / T.γ n))
  set near := (A.farSet n i)ᶜ.indicator (A.rest n i) with hnear
  have hsplit : A.rest n i = A.farT n i + near := by
    rw [farT, hnear, Set.indicator_self_add_compl]
  have hrest0 : ∀ x, 0 ≤ A.rest n i x := fun x => (hrest i x).1
  have hrestE : ∀ x, A.rest n i x ≤ E := fun x => (hrest i x).2
  have hfm : Measurable (A.farT n i) := (A.rest_measurable n i).indicator (A.farSet_meas n i)
  have hf0 : ∀ x, 0 ≤ A.farT n i x := fun x => Set.indicator_nonneg (fun x _ => hrest0 x) x
  have hfE : ∀ x, A.farT n i x ≤ E := fun x => by
    unfold farT
    by_cases hx : x ∈ A.farSet n i
    · rw [Set.indicator_of_mem hx]; exact hrestE x
    · rw [Set.indicator_of_notMem hx]; exact (Real.exp_pos _).le
  have hnm : Measurable near := (A.rest_measurable n i).indicator (A.farSet_meas n i).compl
  have hn0 : ∀ x, 0 ≤ near x := fun x => Set.indicator_nonneg (fun x _ => hrest0 x) x
  -- the residual is at most `ξ` a.e.
  have hnξ : ∀ᵐ x ∂volume, near x ≤ ξ := by
    filter_upwards [hdis] with x hx
    rw [hnear]
    by_cases hxf : x ∈ A.farSet n i
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hxf)]; exact hξ
    · rw [Set.indicator_of_mem hxf]
      by_cases hxi : x ∈ A.cell n i
      · rw [A.rest_eq_zero_of_mem n i hsub hxi]; exact hξ
      · have hall : ∀ k, x ∉ A.cell n k := by
          intro k hk
          by_cases hki : k = i
          · exact hxi (hki ▸ hk)
          · exact hxf (Set.mem_biUnion (Finset.mem_erase.2 ⟨hki, Finset.mem_univ k⟩) hk)
        refine (A.rest_le_U_of_notMem n i hsub hall).trans ?_
        by_cases hxΩ : x ∈ F.Ω n
        · exact hx hxΩ hall
        · rw [U_eq_zero_of_notMem n hxΩ]; exact hξ
  set near' := fun x => min (near x) ξ
  have hae : near =ᵐ[volume] near' := by
    filter_upwards [hnξ] with x hx
    exact (min_eq_left hx).symm
  have hn'm : Measurable near' := hnm.min measurable_const
  have hn'0 : ∀ x, 0 ≤ near' x := fun x => le_min (hn0 x) hξ
  have hn'ξ : ∀ x, near' x ≤ ξ := fun x => min_le_right _ _
  -- min–max along `W + Ŷ_i ≤ W + Ŷ_i + Σ T_k ≤ 𝒲 + Y_i`
  set V1 := F.W n + A.hatY n i
  set V2 := V1 + A.farT n i
  have hW : F.W n = F.W₀ n + F.Z n := rfl
  have hWp : MemLp (F.W₀ n + F.Z n) (ENNReal.ofReal (1 + T.γ n)) :=
    F.memLp_of_le_V' n ((F.W₀_measurable n).add (F.Z_measurable n))
      (fun x => add_nonneg (F.W₀_nonneg n x) (F.Z_nonneg n x)) (fun x => F.W_le_V' n x)
  have hV1 : Admissible (T.γ n) V1 :=
    admissible_add_of_admissible ((F.W₀_measurable n).add (F.Z_measurable n))
      (fun x => add_nonneg (F.W₀_nonneg n x) (F.Z_nonneg n x)) hWp (hadm i)
  have hfin1 : kSq V1 (F.m + 1) ≠ ⊤ := kSq_ne_top hγ hV1 (by omega)
  have h12 := kSq_le_kSq_add_bdd (V := V1) hfm hf0 hfE (F.m + 1)
  have h12' := kSq_add_bdd_le (V := V1) hfm hf0 hfE (F.m + 1)
  have hfin2 : kSq V2 (F.m + 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin1, ENNReal.ofReal_ne_top⟩) h12'
  have hV3 : C.bg n + C.Y n i =ᵐ[volume] V2 + near' := by
    have heq : F.W₀ n + F.Z n + A.rest n i + A.hatY n i = V2 + near := by
      rw [hsplit]; funext x; simp only [V2, V1, hW, Pi.add_apply]; ring
    filter_upwards [hbgY i, hae] with x hx hx'
    rw [hx, heq]
    simp only [Pi.add_apply, hx']
  have hk3 : kSq (C.bg n + C.Y n i) (F.m + 1) = kSq (V2 + near') (F.m + 1) := kSq_congr_ae hV3 _
  have h23 := kSq_le_kSq_add_bdd (V := V2) hn'm hn'0 hn'ξ (F.m + 1)
  have h23' := kSq_add_bdd_le (V := V2) hn'm hn'0 hn'ξ (F.m + 1)
  have hfin3 : kSq (V2 + near') (F.m + 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin2, ENNReal.ofReal_ne_top⟩) h23'
  set s := C.sepRoot n i
  set p := A.root n i
  set q' := A.midRoot n i
  have hs2 : s ^ 2 = (kSq (V2 + near') (F.m + 1)).toReal := by
    rw [← hk3]; exact momentum_sq
  have hq2 : q' ^ 2 = (kSq V2 (F.m + 1)).toReal := momentum_sq
  have hpq : p ≤ q' := Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin2 h12)
  have hqs : q' ≤ s := by
    have : s = momentum (V2 + near') (F.m + 1) := by
      show momentum (C.bg n + C.Y n i) (F.m + 1) = _
      rw [momentum, momentum, kSq_congr_ae hV3]
    rw [this]; exact Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin3 h23)
  have hsq' : s ^ 2 ≤ q' ^ 2 + ξ := by
    rw [hs2, hq2]
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin2, ENNReal.ofReal_ne_top⟩) h23'
    rwa [ENNReal.toReal_add hfin2 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hξ] at this
  have hq0 : 0 < q' := lt_of_lt_of_le hp0 hpq
  have hs0 : 0 < s := lt_of_lt_of_le hq0 hqs
  -- `log(s/q') ≤ ξ/(2q'²) ≤ ξ/h²`
  have hh2 : F.h n ^ 2 ≤ 2 * p ^ 2 := by
    have := pow_le_pow_left₀ (F.h_pos n).le hhs 2
    linarith
  have hh0 : 0 < F.h n ^ 2 := by
    have := F.h_pos n; positivity
  have hlog1 : Real.log (s / q') ≤ ξ / F.h n ^ 2 := by
    have h1 : Real.log (s / q') ≤ s / q' - 1 := Real.log_le_sub_one_of_pos (div_pos hs0 hq0)
    have h2 : (s - q') * (2 * q') ≤ ξ := by nlinarith
    have h3 : (s / q' - 1) * (2 * q' ^ 2) = (s - q') * (2 * q') := by field_simp
    have h4 : (s / q' - 1) * F.h n ^ 2 ≤ ξ := by
      have h0 : 0 ≤ s / q' - 1 := by rw [sub_nonneg, one_le_div hq0]; exact hqs
      have hpq2 : p ^ 2 ≤ q' ^ 2 := pow_le_pow_left₀ hp0.le hpq 2
      have hq2' : F.h n ^ 2 ≤ 2 * q' ^ 2 := by linarith
      have := mul_le_mul_of_nonneg_left hq2' h0
      linarith
    rw [le_div_iff₀ hh0]
    nlinarith
  have hsplitlog : A.delta n i = Real.log (s / q') + Real.log (q' / p) := by
    rw [delta, ← Real.log_mul (div_pos hs0 hq0).ne' (div_pos hq0 hp0).ne']
    congr 1
    show s / p = s / q' * (q' / p)
    field_simp
  have hfar' := hfar i
  have hJ0 : 0 ≤ Real.exp (-(A.a / (2 * T.γ n))) *
      ∑ k ∈ Finset.univ.erase i, besselJ (A.cfac n p k * p * C.D n i k) :=
    mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun k _ => sq_nonneg _)
  have hK1 : K ≤ max K 1 := le_max_left _ _
  have hK2 : (1 : ℝ) ≤ max K 1 := le_max_right _ _
  have hξh : ξ / F.h n ^ 2 ≤ max K 1 * ξ / F.h n ^ 2 := by
    rw [mul_div_assoc]
    exact le_mul_of_one_le_left (div_nonneg hξ hh0.le) hK2
  have hfar2 : K * Real.exp (-(A.a / (2 * T.γ n))) *
      ∑ k ∈ Finset.univ.erase i, besselJ (A.cfac n p k * p * C.D n i k) ≤
      max K 1 * Real.exp (-(A.a / (2 * T.γ n))) *
      ∑ k ∈ Finset.univ.erase i, besselJ (A.cfac n p k * p * C.D n i k) := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hK1 hJ0
  rw [hsplitlog]
  linarith

end TreeAccount

theorem exists_payCells_of_far (hj : 2 ≤ j) (hq : 2 ≤ F.q) (A : TreeAccount C)
    (hfar : A.FarBound) : Nonempty (PayCells A) := by
  obtain ⟨b, hb, hprops⟩ := A.root_props hq
  have hδ : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, 0 ≤ A.delta n i ∧ A.delta n i ≤ T.γ n / b ∧
      C.sepRoot n i = A.root n i * Real.exp (A.delta n i) := by
    filter_upwards [hprops, F.eventually_two_exp_le_h_sq (half_pos hb)] with n hn hhb i
    obtain ⟨hh0, hh2⟩ := hhb
    obtain ⟨-, -, hp0, hle, hsq, hEh, hhs⟩ := hn i
    have hγ := T.γ_pos n
    set p := A.root n i
    set s := C.sepRoot n i
    have hs0 : 0 < s := lt_of_lt_of_le hp0 hle
    have hratio : 1 ≤ s / p := (one_le_div hp0).2 hle
    have hexp : Real.exp (A.delta n i) = s / p := Real.exp_log (div_pos hs0 hp0)
    refine ⟨Real.log_nonneg hratio, ?_, ?_⟩
    · set E := Real.exp (-(b / T.γ n)) with hE
      set e := Real.exp (-(b / 2 / T.γ n)) with he
      have he0 : 0 < e := Real.exp_pos _
      have hEe : E = e * e := by rw [hE, he, ← Real.exp_add]; congr 1; ring
      have hd1 : A.delta n i ≤ s / p - 1 := Real.log_le_sub_one_of_pos (div_pos hs0 hp0)
      have hsp : (s - p) * (2 * p) ≤ E := by nlinarith
      have hp2 : F.h n ^ 2 ≤ 2 * p ^ 2 := by nlinarith
      have hd2 : A.delta n i * F.h n ^ 2 ≤ E := by
        have h3 : (s / p - 1) * (2 * p ^ 2) = (s - p) * (2 * p) := by field_simp
        have hδ0 : 0 ≤ A.delta n i := Real.log_nonneg hratio
        have h4 : A.delta n i * (2 * p ^ 2) ≤ E := by nlinarith
        nlinarith
      have hel : e ≤ 2 * T.γ n / b := by
        have hx : 0 < b / 2 / T.γ n := by positivity
        have := Real.add_one_le_exp (b / 2 / T.γ n)
        rw [he, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
        rw [show (2 * T.γ n / b)⁻¹ = b / 2 / T.γ n by field_simp]
        linarith
      have hE2 : E ≤ F.h n ^ 2 * (T.γ n / b) := by
        rw [hEe]
        have : e * e ≤ e * (2 * T.γ n / b) := mul_le_mul_of_nonneg_left hel he0.le
        have h5 : e * (2 * T.γ n / b) = 2 * e * (T.γ n / b) := by ring
        have h6 : 2 * e * (T.γ n / b) ≤ F.h n ^ 2 * (T.γ n / b) :=
          mul_le_mul_of_nonneg_right hh2 (by positivity)
        linarith
      have hh2' : 0 < F.h n ^ 2 := by positivity
      by_contra hcon
      have hcon := not_le.1 hcon
      have := mul_lt_mul_of_pos_right hcon hh2'
      linarith
    · rw [hexp]; field_simp
  have hδlim : ∀ i, IsO1 fun n => A.delta n i := by
    intro i
    have hg : Tendsto (fun n => T.γ n / b) (𝔘 : Filter ℕ) (𝓝 0) := by
      simpa using T.γ_lim.div_const b
    exact squeeze_zero' (hδ.mono fun n hn => (hn i).1) (hδ.mono fun n hn => (hn i).2.1) hg
  refine ⟨{
    p := A.root
    δ := A.delta
    p_pos := hprops.mono fun n hn i => (hn i).2.2.1
    root := hδ.mono fun n hn i => (hn i).2.2
    δ_nonneg := hδ.mono fun n hn i => (hn i).1
    δ_lim := hδlim
    p_ratio := fun i => ?_
    U_meas := F.U_measurable
    test := hprops.mono fun n hn i => ⟨(hn i).1, (hn i).2.1⟩
    convert := A.convert_bound hj hq hfar }⟩
  have hexp : Tendsto (fun n => Real.exp (A.delta n i)) (𝔘 : Filter ℕ) (𝓝 1) := by
    have := (Real.continuous_exp.tendsto 0).comp (hδlim i)
    rw [Real.exp_zero] at this
    exact this
  have h := (A.root_match i).div hexp one_ne_zero
  rw [div_one] at h
  refine h.congr' (hδ.mono fun n hn => ?_)
  have ha := F.a_pos n (A.π i)
  have he := Real.exp_pos (A.delta n i)
  show C.sepRoot n i / F.a n (A.π i) / Real.exp (A.delta n i) = _
  rw [(hn i).2.2]
  field_simp

end LTFixedRank
