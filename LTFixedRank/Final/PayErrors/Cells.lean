import LTFixedRank.Final.PayErrors.Basic
import LTFixedRank.Shallow.Budget

/-!
# The enlarged cells, `(discard)` and `(convert)`

Paper, Section 7. With the separation `X = min_{i ≠ k} min(v_i, v_k) D_{ik}` of a `TreeAccount`,
the enlarged cells `E_i = Ω ∩ B(x_i, X/(8 v_i))` are disjoint (`payCell_disjoint`) and contain the
tiny cores eventually. `discard_sup` is the sup part of `(discard)`:
`U ≤ ξ = e^{-a(1 + X/8)/γ}` a.e. on `Ω \ ⋃ E_i`.

`PayCells` records the physical roots `p_i` of `W + U 𝟙_{E_i}` at the index `m + 1`, which satisfy
the hypotheses of `(physicalbudget)` with `Ŷ_i = U 𝟙_{E_i}`, the logs `δ_i = log(b_i/p_i) ≥ 0`
with `b_i` the separate roots, `p_i = e^{o(1)} a_{π i}`, and the one-cell comparison `(convert)`:
`δ_i ≤ C ξ/h² + ε Σ_{k ≠ i} J(c_{ik} p_i D_{ik})`, `ε = C e^{-a/(2γ)}`,
`c_{ik} = 1` if `2 p_i ≤ a v_k/(2γ)` and `7/8` otherwise, for every a.e. bound `ξ` of `U` on
`Ω \ ⋃ E_i` (the moment part of `(discard)` is used only inside `(convert)`).
`exists_payCells` (`Final/PayErrors/Roots.lean`) constructs it.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

namespace TreeAccount

variable (A : TreeAccount C)

/-- The separation `X = min_{i ≠ k} min(v_i, v_k) D_{ik}`. -/
def X (n : ℕ) : ℝ := ⨅ ik : {ik : Fin F.q × Fin F.q // ik.1 ≠ ik.2},
  min (A.v n ik.1.1) (A.v n ik.1.2) * C.D n ik.1.1 ik.1.2

/-- The enlarged cell `E_i = Ω ∩ B(x_i, X/(8 v_i))`. -/
def cell (n : ℕ) (i : Fin F.q) : Set Plane := F.Ω n ∩ ball (C.x n i) (A.X n / (8 * A.v n i))

/-- The decay bound `ξ = e^{-a(1 + X/8)/γ}` on the complement of the cells. -/
def ξ (n : ℕ) : ℝ := Real.exp (-(A.a * (1 + A.X n / 8) / T.γ n))

/-- The factor `c_{ik}` of `(convert)`. -/
def cfac (n : ℕ) (p : ℝ) (k : Fin F.q) : ℝ :=
  if 2 * p ≤ A.a * A.v n k / (2 * T.γ n) then 1 else 7 / 8

theorem v_pos (n : ℕ) (i : Fin F.q) : 0 < A.v n i := lt_of_lt_of_le (F.h_pos n) (A.v_le n i).1

theorem v_le_one (n : ℕ) (i : Fin F.q) : A.v n i ≤ 1 := (A.v_le n i).2.trans (F.a_le_one n (A.π i))

theorem X_nonneg (n : ℕ) : 0 ≤ A.X n := by
  unfold X
  rcases isEmpty_or_nonempty {ik : Fin F.q × Fin F.q // ik.1 ≠ ik.2} with h | h
  · simp [iInf_of_isEmpty]
  · exact le_ciInf fun ik => mul_nonneg (le_min (A.v_pos n _).le (A.v_pos n _).le) (norm_nonneg _)

theorem X_le (n : ℕ) {i k : Fin F.q} (hik : i ≠ k) :
    A.X n ≤ min (A.v n i) (A.v n k) * C.D n i k :=
  ciInf_le (Set.finite_range _).bddBelow (⟨(i, k), hik⟩ : {ik : Fin F.q × Fin F.q // ik.1 ≠ ik.2})

theorem exists_X_eq (hq : 2 ≤ F.q) (n : ℕ) : ∃ i k : Fin F.q, i ≠ k ∧
    A.X n = min (A.v n i) (A.v n k) * C.D n i k := by
  have : Nonempty {ik : Fin F.q × Fin F.q // ik.1 ≠ ik.2} :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩⟩
  obtain ⟨ik, hik⟩ := exists_eq_ciInf_of_finite (f := fun ik : {ik : Fin F.q × Fin F.q // ik.1 ≠ ik.2} =>
    min (A.v n ik.1.1) (A.v n ik.1.2) * C.D n ik.1.1 ik.1.2)
  exact ⟨ik.1.1, ik.1.2, ik.2, hik.symm⟩

theorem X_lower : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), (2 ≤ F.q) → c / T.γ n ≤ A.X n := by
  obtain ⟨c, hc, hsep⟩ := A.sep
  refine ⟨c, hc, hsep.mono fun n hn hq => ?_⟩
  obtain ⟨i, k, hik, hX⟩ := A.exists_X_eq hq n
  rw [hX]; exact hn i k hik

theorem cell_meas (n : ℕ) (i : Fin F.q) : MeasurableSet (A.cell n i) :=
  (F.Ω_meas n).inter measurableSet_ball

theorem cell_subset (n : ℕ) (i : Fin F.q) : A.cell n i ⊆ F.Ω n := Set.inter_subset_left

theorem cell_disjoint (n : ℕ) : Pairwise fun i k => Disjoint (A.cell n i) (A.cell n k) := by
  intro i k hik
  rw [Set.disjoint_left]
  rintro y ⟨-, hyi⟩ ⟨-, hyk⟩
  rw [mem_ball, dist_eq_norm] at hyi hyk
  have hvi := A.v_pos n i
  have hvk := A.v_pos n k
  have hX0 := A.X_nonneg n
  have hXle := A.X_le n hik
  set m := min (A.v n i) (A.v n k)
  have hm : 0 < m := lt_min hvi hvk
  have h1 : A.X n / (8 * A.v n i) ≤ A.X n / (8 * m) :=
    div_le_div_of_nonneg_left hX0 (by positivity) (by nlinarith [min_le_left (A.v n i) (A.v n k)])
  have h2 : A.X n / (8 * A.v n k) ≤ A.X n / (8 * m) :=
    div_le_div_of_nonneg_left hX0 (by positivity) (by nlinarith [min_le_right (A.v n i) (A.v n k)])
  have htri : C.D n i k ≤ ‖y - C.x n i‖ + ‖y - C.x n k‖ := by
    unfold ShallowCells.D
    calc ‖C.x n i - C.x n k‖ = ‖(y - C.x n k) - (y - C.x n i)‖ := by congr 1; abel
      _ ≤ ‖y - C.x n k‖ + ‖y - C.x n i‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  have h3 : A.X n / (8 * m) ≤ C.D n i k / 8 := by
    rw [div_le_iff₀ (by positivity)]
    have : A.X n ≤ m * C.D n i k := hXle
    nlinarith
  have hD : 0 ≤ C.D n i k := norm_nonneg _
  linarith

/-- The sup part of `(discard)`. -/
theorem discard_sup (hq : 2 ≤ F.q) : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ᵐ x ∂volume,
    x ∈ F.Ω n → (∀ i, x ∉ A.cell n i) → F.U n x ≤ A.ξ n := by
  obtain ⟨c, hc, hX⟩ := A.X_lower
  obtain ⟨ε, hε, hrad⟩ := C.rad_eq
  have hγ : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n < c / 16 :=
    T.γ_lim.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hX, hγ, A.tail] with n hXn hγn htail
  have hXn := hXn hq
  have hγ0 := T.γ_pos n
  filter_upwards [htail] with x hx hxΩ hxE
  have hfar : ∀ i, A.X n / 8 ≤ A.v n i * ‖x - C.x n i‖ := by
    intro i
    have hnot : x ∉ ball (C.x n i) (A.X n / (8 * A.v n i)) := fun h => hxE i ⟨hxΩ, h⟩
    rw [mem_ball, dist_eq_norm, not_lt] at hnot
    have hv := A.v_pos n i
    rw [div_le_iff₀ (by positivity)] at hnot
    nlinarith
  have hcore : ∀ i, 2 * C.rad n < ‖x - C.x n i‖ := by
    intro i
    have hv := A.v_pos n i
    have hv1 := A.v_le_one n i
    have hr : C.rad n ≤ 1 := by
      rw [hrad n]; exact Real.exp_le_one_iff.2 (by have := div_pos hε hγ0; linarith)
    have h16 : 16 < c / T.γ n := by rw [lt_div_iff₀ hγ0]; linarith
    have := hfar i
    nlinarith [norm_nonneg (x - C.x n i)]
  refine (hx hcore).trans (Real.exp_le_exp.2 ?_)
  have hinf : A.X n / 8 ≤ ⨅ i, A.v n i * ‖x - C.x n i‖ := by
    have : Nonempty (Fin F.q) := ⟨⟨0, by omega⟩⟩
    exact le_ciInf hfar
  rw [neg_le_neg_iff]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) A.a_pos.le) hγ0.le

end TreeAccount

/-- The physical roots of the enlarged cells and the one-cell comparison `(convert)`. -/
structure PayCells (A : TreeAccount C) where
  p : ℕ → Fin F.q → ℝ
  δ : ℕ → Fin F.q → ℝ
  p_pos : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, 0 < p n i
  root : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, C.sepRoot n i = p n i * Real.exp (δ n i)
  δ_nonneg : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, 0 ≤ δ n i
  δ_lim : ∀ i, IsO1 fun n => δ n i
  p_ratio : ∀ i, Tendsto (fun n => p n i / F.a n (A.π i)) (𝔘 : Filter ℕ) (𝓝 1)
  U_meas : ∀ n, Measurable (F.U n)
  test : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, p n i ∈ shallowWindow (T.γ n) (F.h n) ∧
    1 ≤ eig (bsBg (F.W n) ((A.cell n i).indicator (F.U n)) (p n i)) 1
  convert : ∃ K > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ ξ : ℝ, 0 ≤ ξ →
    (∀ᵐ x ∂volume, x ∈ F.Ω n → (∀ i, x ∉ A.cell n i) → F.U n x ≤ ξ) → ∀ i,
      δ n i ≤ K * ξ / F.h n ^ 2 + K * Real.exp (-(A.a / (2 * T.γ n))) *
        ∑ k ∈ Finset.univ.erase i, besselJ (A.cfac n (p n i) k * p n i * C.D n i k)

end LTFixedRank
