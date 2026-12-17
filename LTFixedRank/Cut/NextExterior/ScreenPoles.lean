import LTFixedRank.Screen.Joining
import LTFixedRank.Bessel.Bounds

/-!
# (screenout) from components to primitive poles (interface)

Paper, end of Section 4.3: "On the exterior of a component its primitive-centre pole factors are
uniformly comparable to that of its slowest centre, since displacement is `o(A_C)` and
`uA_C = o(1)`. The inverse depths of its members sum to a quantity comparable to the slowest
inverse depth. Thus (screenout) holds with the sum over primitive poles and their own depths."

At one index: from `(screenout)` with component centres `x₀ c` and response depths `τ c`, to
`(screenout)` with the primitive poles `X l` (in component `comp l`) and their own depths `T l`.
The new constants depend only on the old ones, the comparability constant `κ` and the numbers of
components and poles.
-/

open MeasureTheory Metric

noncomputable section

namespace LTFixedRank

/-- `K₀` is comparable under a displacement of at most half the distance and at most `1/u`. -/
theorem besselK0_comparable : ∃ K : ℝ, 1 ≤ K ∧ ∀ u r d r' : ℝ, 0 < u → 0 < r → 0 ≤ d →
    2 * d ≤ r → u * d ≤ 1 → |r' - r| ≤ d →
      besselK0 (u * r') ≤ K * besselK0 (u * r) ∧ besselK0 (u * r) ≤ K * besselK0 (u * r') := by
  obtain ⟨C₁, hC₁, h1⟩ := besselK0_sub_le
  obtain ⟨c₂, hc₂, h2⟩ := besselK0_add_ge
  refine ⟨max (max (C₁ * Real.exp 1) (1 / c₂)) 1, le_max_right _ _,
    fun u r d r' hu hr hd h2d hud hr' => ?_⟩
  set K := max (max (C₁ * Real.exp 1) (1 / c₂)) 1
  have hK1 : C₁ * Real.exp 1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK2 : 1 / c₂ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  set t := u * r
  set δ := u * d
  have ht : 0 < t := mul_pos hu hr
  have hδ0 : 0 ≤ δ := mul_nonneg hu.le hd
  have hδt : δ ≤ t / 2 := by
    have : 2 * δ ≤ t := by simp only [δ, t]; nlinarith
    linarith
  have hlo : t - δ ≤ u * r' := by
    have := (abs_le.1 hr').1
    simp only [δ, t]; nlinarith
  have hhi : u * r' ≤ t + δ := by
    have := (abs_le.1 hr').2
    simp only [δ, t]; nlinarith
  have htd : 0 < t - δ := by linarith
  have hK0 : 0 ≤ besselK0 t := besselK0_nonneg _
  constructor
  · calc besselK0 (u * r') ≤ besselK0 (t - δ) :=
          besselK0_antitoneOn (Set.mem_Ioi.2 htd) (Set.mem_Ioi.2 (htd.trans_le hlo)) hlo
      _ ≤ C₁ * Real.exp δ * besselK0 t := h1 t δ ht hδ0 hδt
      _ ≤ C₁ * Real.exp 1 * besselK0 t := by
          gcongr
      _ ≤ K * besselK0 t := by gcongr
  · have h3 : c₂ * besselK0 t ≤ besselK0 (t + δ) := h2 t δ ht hδ0 (by linarith) hud
    have h4 : besselK0 (t + δ) ≤ besselK0 (u * r') :=
      besselK0_antitoneOn (Set.mem_Ioi.2 (htd.trans_le hlo)) (Set.mem_Ioi.2 (by linarith)) hhi
    have h5 : besselK0 t ≤ 1 / c₂ * besselK0 (u * r') := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc₂]; linarith
    calc besselK0 t ≤ 1 / c₂ * besselK0 (u * r') := h5
      _ ≤ K * besselK0 (u * r') := by gcongr; exact besselK0_nonneg _

theorem screenOut_of_components {nc npole : ℕ} {c C κ : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hκ : 1 ≤ κ) :
    ∃ c' C' : ℝ, 0 < c' ∧ ∀ (Γ : Plane → Plane → ℝ) (u : ℝ) (Ω : Set Plane)
      (x₀ : Fin nc → Plane) (A τ : Fin nc → ℝ) (X : Fin npole → Plane)
      (comp : Fin npole → Fin nc) (Tl : Fin npole → ℝ),
      0 < u → (∀ i, 0 < A i) → (∀ i, 0 < τ i) → (∀ l, 0 < Tl l) →
      (∀ i, ∃ l, comp l = i) →
      (∀ x ∈ Ω, ∀ i, A i < ‖x - x₀ i‖) →
      (∀ l, ‖X l - x₀ (comp l)‖ ≤ A (comp l) / 2 ∧ u * ‖X l - x₀ (comp l)‖ ≤ 1) →
      ((∀ l, τ (comp l) ≤ κ * Tl l) ∧ (∀ i, ∃ l, comp l = i ∧ Tl l ≤ κ * τ i)) →
      ScreenOut Γ u Ω x₀ τ c C → ScreenOut Γ u Ω X Tl c' C' := by
  obtain ⟨K, hK1, hK⟩ := besselK0_comparable
  set M : ℝ := κ * K ^ 2 with hM
  have hM1 : 1 ≤ M := by
    have : 1 ≤ K ^ 2 := one_le_pow₀ hK1
    nlinarith
  set N : ℝ := max (npole : ℝ) 1
  have hN1 : 1 ≤ N := le_max_right _ _
  refine ⟨c / (M * N), C * M * nc, by positivity, fun Γ u Ω x₀ A τ X comp Tl hu hA hτ hT _hsurj
    hΩ hX hdep hS => ?_⟩
  choose lof hlof hlofT using hdep.2
  -- comparability of the pole factors on `Ω`
  have hcmp : ∀ x ∈ Ω, ∀ l, besselK0 (u * ‖x - X l‖) ≤ K * besselK0 (u * ‖x - x₀ (comp l)‖) ∧
      besselK0 (u * ‖x - x₀ (comp l)‖) ≤ K * besselK0 (u * ‖x - X l‖) := by
    intro x hx l
    have hr := hΩ x hx (comp l)
    obtain ⟨hd1, hd2⟩ := hX l
    refine hK u _ _ _ hu ((hA _).trans hr) (norm_nonneg _) (by linarith) hd2 ?_
    have := abs_norm_sub_norm_le (x - X l) (x - x₀ (comp l))
    rwa [show x - X l - (x - x₀ (comp l)) = -(X l - x₀ (comp l)) by abel, norm_neg] at this
  have hb0 : ∀ z : ℝ, 0 ≤ besselK0 z := besselK0_nonneg
  -- the pole sums are comparable
  have hnew : ∀ x ∈ Ω, ∀ y ∈ Ω, poleSum u X Tl x y ≤ M * N * poleSum u x₀ τ x y := by
    intro x hx y hy
    have hterm : ∀ l, besselK0 (u * ‖x - X l‖) * besselK0 (u * ‖y - X l‖) / Tl l ≤
        M * poleSum u x₀ τ x y := by
      intro l
      obtain ⟨hx1, -⟩ := hcmp x hx l
      obtain ⟨hy1, -⟩ := hcmp y hy l
      have hTl : 1 / Tl l ≤ κ / τ (comp l) := by
        rw [div_le_div_iff₀ (hT l) (hτ _)]; linarith [hdep.1 l]
      have hsingle : besselK0 (u * ‖x - x₀ (comp l)‖) * besselK0 (u * ‖y - x₀ (comp l)‖) /
          τ (comp l) ≤ poleSum u x₀ τ x y := by
        unfold poleSum
        exact Finset.single_le_sum (f := fun i => besselK0 (u * ‖x - x₀ i‖) *
          besselK0 (u * ‖y - x₀ i‖) / τ i) (fun i _ => div_nonneg (mul_nonneg (hb0 _) (hb0 _)) (hτ i).le)
          (Finset.mem_univ (comp l))
      calc besselK0 (u * ‖x - X l‖) * besselK0 (u * ‖y - X l‖) / Tl l
          = besselK0 (u * ‖x - X l‖) * besselK0 (u * ‖y - X l‖) * (1 / Tl l) := by ring
        _ ≤ (K * besselK0 (u * ‖x - x₀ (comp l)‖)) * (K * besselK0 (u * ‖y - x₀ (comp l)‖)) *
              (κ / τ (comp l)) :=
            mul_le_mul (mul_le_mul hx1 hy1 (hb0 _) ((hb0 _).trans hx1)) hTl
              (div_nonneg zero_le_one (hT l).le)
              (mul_nonneg ((hb0 _).trans hx1) ((hb0 _).trans hy1))
        _ = M * (besselK0 (u * ‖x - x₀ (comp l)‖) * besselK0 (u * ‖y - x₀ (comp l)‖) /
              τ (comp l)) := by rw [hM]; ring
        _ ≤ M * poleSum u x₀ τ x y := by gcongr
    calc poleSum u X Tl x y ≤ ∑ _l : Fin npole, M * poleSum u x₀ τ x y :=
          Finset.sum_le_sum fun l _ => hterm l
      _ = npole * (M * poleSum u x₀ τ x y) := by simp
      _ ≤ N * (M * poleSum u x₀ τ x y) := by
          gcongr
          · have : 0 ≤ poleSum u x₀ τ x y := Finset.sum_nonneg fun i _ => by
              have := hτ i; have := hb0 (u * ‖x - x₀ i‖); have := hb0 (u * ‖y - x₀ i‖); positivity
            positivity
          · exact le_max_left _ _
      _ = M * N * poleSum u x₀ τ x y := by ring
  have hold : ∀ x ∈ Ω, ∀ y ∈ Ω, poleSum u x₀ τ x y ≤ M * nc * poleSum u X Tl x y := by
    intro x hx y hy
    have hterm : ∀ i, besselK0 (u * ‖x - x₀ i‖) * besselK0 (u * ‖y - x₀ i‖) / τ i ≤
        M * poleSum u X Tl x y := by
      intro i
      set l := lof i
      have hli : comp l = i := hlof i
      have hTl : Tl l ≤ κ * τ i := hlofT i
      obtain ⟨-, hx2⟩ := hcmp x hx l
      obtain ⟨-, hy2⟩ := hcmp y hy l
      rw [hli] at hx2 hy2
      have hτl : 1 / τ i ≤ κ / Tl l := by
        rw [div_le_div_iff₀ (hτ i) (hT l)]; linarith
      have hsingle : besselK0 (u * ‖x - X l‖) * besselK0 (u * ‖y - X l‖) / Tl l ≤
          poleSum u X Tl x y := by
        unfold poleSum
        exact Finset.single_le_sum (f := fun l => besselK0 (u * ‖x - X l‖) *
          besselK0 (u * ‖y - X l‖) / Tl l) (fun l _ => div_nonneg (mul_nonneg (hb0 _) (hb0 _)) (hT l).le)
          (Finset.mem_univ l)
      calc besselK0 (u * ‖x - x₀ i‖) * besselK0 (u * ‖y - x₀ i‖) / τ i
          = besselK0 (u * ‖x - x₀ i‖) * besselK0 (u * ‖y - x₀ i‖) * (1 / τ i) := by ring
        _ ≤ (K * besselK0 (u * ‖x - X l‖)) * (K * besselK0 (u * ‖y - X l‖)) * (κ / Tl l) :=
            mul_le_mul (mul_le_mul hx2 hy2 (hb0 _) ((hb0 _).trans hx2)) hτl
              (div_nonneg zero_le_one (hτ i).le)
              (mul_nonneg ((hb0 _).trans hx2) ((hb0 _).trans hy2))
        _ = M * (besselK0 (u * ‖x - X l‖) * besselK0 (u * ‖y - X l‖) / Tl l) := by
            rw [hM]; ring
        _ ≤ M * poleSum u X Tl x y := by gcongr
    calc poleSum u x₀ τ x y ≤ ∑ _i : Fin nc, M * poleSum u X Tl x y :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = M * nc * poleSum u X Tl x y := by simp; ring
  -- transfer
  unfold ScreenOut at hS ⊢
  filter_upwards [hS] with p hp hp1 hp2
  obtain ⟨h1, h2, h3, h4⟩ := hp hp1 hp2
  have hMN : 0 < M * N := by positivity
  have hc' : c / (M * N) ≤ c := div_le_self hc.le (by nlinarith)
  refine ⟨le_trans (by gcongr; exact hb0 _) h1, h2, ?_, ?_⟩
  · calc c / (M * N) * poleSum u X Tl p.1 p.2 ≤ c / (M * N) * (M * N * poleSum u x₀ τ p.1 p.2) := by
          gcongr; exact hnew _ hp1 _ hp2
      _ = c * poleSum u x₀ τ p.1 p.2 := by field_simp
      _ ≤ _ := h3
  · calc _ ≤ C * poleSum u x₀ τ p.1 p.2 := h4
      _ ≤ C * (M * nc * poleSum u X Tl p.1 p.2) := by gcongr; exact hold _ hp1 _ hp2
      _ = C * M * nc * poleSum u X Tl p.1 p.2 := by ring

end LTFixedRank
