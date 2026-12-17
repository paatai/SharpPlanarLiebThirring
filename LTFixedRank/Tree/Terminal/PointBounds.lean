import LTFixedRank.Tree.Terminal.Entries
import LTFixedRank.Tree.Terminal.Legs
import LTFixedRank.Tree.Terminal.Sites

/-!
# Entries of `X_f` at a point near the real axis (paper §6.4)

From `TerminalHyp`, at a point `z` near the real axis and at distance `≥ δ'` from all separate
roots: every entry of `X_f = diag(f)⁻¹ N` is at most `(4/δ') (C₇ + C n²) · 12 e^{-d/4}`, entries
in a row or column of an incident site are at most `(4/δ') (C₇ + C n²) C_i √S`, and the mixed
numerators at incident pairs are at most `K γ (C_i √S)² · 12 e^{-d/4}` (`point_bounds`).
-/

open Complex Set

noncomputable section

namespace LTFixedRank

variable {n : ℕ}

/-- The separate scalars satisfy `SiteHyp`. -/
lemma TerminalHyp.site {B β C ε γ : ℝ} {ℓ : Fin n → ℝ} {D : Fin n → Fin n → ℝ}
    {f : Fin n → ℂ → ℂ} {c E : Fin n → Fin n → ℂ → ℂ} {Z : Finset ℝ}
    (H : TerminalHyp B β C ε γ ℓ D f c E Z) (i : Fin n) : SiteHyp B β C ε (f i) (ℓ i) :=
  ⟨H.ell_mem i, H.f_an i, H.f_real i, H.f_zero i, H.f_slope i, H.f_curv i⟩

/-- The sum `S = Σ_i Σ_{j ≠ i} K(e^{ℓ_i} D_ij)²` of the margin. -/
def marginSum (ℓ : Fin n → ℝ) (D : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, besselK0 (Real.exp (ℓ i) * D i j) ^ 2

lemma marginSum_nonneg (ℓ : Fin n → ℝ) (D : Fin n → Fin n → ℝ) : 0 ≤ marginSum ℓ D :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma besselK0_le_sqrt_marginSum {ℓ : Fin n → ℝ} {D : Fin n → Fin n → ℝ} {i j : Fin n}
    (hij : i ≠ j) : besselK0 (Real.exp (ℓ i) * D i j) ≤ √(marginSum ℓ D) := by
  apply Real.le_sqrt_of_sq_le
  calc besselK0 (Real.exp (ℓ i) * D i j) ^ 2 ≤ ∑ k ∈ Finset.univ.erase i,
        besselK0 (Real.exp (ℓ i) * D i k) ^ 2 :=
        Finset.single_le_sum (f := fun k => besselK0 (Real.exp (ℓ i) * D i k) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ _⟩)
    _ ≤ marginSum ℓ D :=
        Finset.single_le_sum (f := fun i => ∑ k ∈ Finset.univ.erase i,
          besselK0 (Real.exp (ℓ i) * D i k) ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ =>
            sq_nonneg _) (Finset.mem_univ i)

lemma legW_mono {K₁ K₂ D : ℝ} (hK : K₁ ≤ K₂) (hD : 0 ≤ D) (z : ℂ) :
    legW K₁ D z ≤ legW K₂ D z := by
  unfold legW
  gcongr
  exact besselK0_nonneg _

/-- **Entries at a point.** -/
theorem point_bounds {B β C ε γ : ℝ} {ℓ : Fin n → ℝ} {D : Fin n → Fin n → ℝ}
    {f : Fin n → ℂ → ℂ} {c E : Fin n → Fin n → ℂ → ℂ} {Z : Finset ℝ}
    (H : TerminalHyp B β C ε γ ℓ D f c E Z) (hβ : 0 < β) (hC : 1 ≤ C)
    {C₇ C₄ C_A K₀ P d δ' ρ : ℝ}
    (hC₇ : 0 < C₇) (hC₄ : 0 < C₄) (hCA : 0 < C_A) (hK₀ : K₀ = max C C₄)
    (hmixed : ∀ (D : ℝ) (c : ℂ → ℂ), 6 ≤ D →
      DifferentiableOn ℂ c (termStrip B β) → (∀ z ∈ termStrip B β, ‖c z‖ ≤ C) →
      (∀ t : ℝ, (t : ℂ) ∈ termStrip B β →
        ‖c t - besselK0 (Real.exp t * D)‖ ≤ besselK0 (Real.exp t * D)) →
      ∀ t₀ y : ℝ, -(β / 2) ≤ t₀ → t₀ ≤ B + β / 2 → |y| ≤ β / 8 →
        ‖c (t₀ + y * I)‖ ≤ C₇ * besselK0 (Real.exp t₀ * D) * Real.exp (C₄ * D * |y|))
    (hsite : ∀ (d D ℓ ρ : ℝ) (z : ℂ), 0 ≤ ℓ → ℓ ≤ B → 2 ≤ d → d ≤ D →
      ρ ≤ 1 / 2 → K₀ * ρ ≤ 1 / 8 → d * ρ ≤ P → |z.re - ℓ| ≤ ρ → |z.im| ≤ ρ →
      legW K₀ D z ≤ C_A * besselK0 (Real.exp ℓ * D) + 12 * Real.exp (-((8 * Real.exp B + 1) * d / 4)))
    (hε1 : ε ≤ 1 / 4) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hd6 : 6 ≤ d) (hdD : ∀ i j, i ≠ j → d ≤ D i j) (hdmin : ∃ i j, i ≠ j ∧ D i j = d)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2) (hρβ : ρ ≤ β / 16) (hρy : ρ ≤ min (β / 4) (1 / (8 * C)))
    (hKρ : K₀ * ρ ≤ 1 / 8) (hdρ : d * ρ ≤ P)
    (hLi : (C_A + 36 * Real.exp 2) * √(marginSum ℓ D) ≤ 12 * Real.exp (-(d / 4)))
    (hLg : 12 * Real.exp (-(d / 4)) ≤ 1)
    {z : ℂ} (hre0 : -ρ ≤ z.re) (hre1 : z.re ≤ B + ρ) (him : |z.im| ≤ ρ)
    (hδ' : 0 < δ') :
    (∀ i, δ' ≤ ‖z - ℓ i‖ → δ' / 4 ≤ ‖f i z‖) ∧
    (∀ i j, δ' ≤ ‖z - ℓ i‖ →
      ‖chargeX f c E z i j‖ ≤ 4 / δ' * ((C₇ + C * n ^ 2) * (12 * Real.exp (-(d / 4))))) ∧
    (∀ i j, δ' ≤ ‖z - ℓ i‖ → ((|z.re - ℓ i| ≤ ρ) ∨ (|z.re - ℓ j| ≤ ρ)) →
      ‖chargeX f c E z i j‖ ≤ 4 / δ' * ((C₇ + C * n ^ 2) *
        ((C_A + 36 * Real.exp 2) * √(marginSum ℓ D)))) ∧
    (∀ i j, ((|z.re - ℓ i| ≤ ρ) ∨ (|z.re - ℓ j| ≤ ρ)) →
      ‖mixQ c E i j z‖ ≤ (2 * C₇ * C * n ^ 2 + C ^ 2 * n ^ 4) * γ *
        ((C_A + 36 * Real.exp 2) * √(marginSum ℓ D)) ^ 2 * (12 * Real.exp (-(d / 4)))) := by
  have hC0 : 0 ≤ C := by linarith
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀]; exact le_max_of_le_left hC0
  set S := marginSum ℓ D
  set Lg := 12 * Real.exp (-(d / 4))
  set Li := (C_A + 36 * Real.exp 2) * √S
  set inc : Fin n → Prop := fun i => |z.re - ℓ i| ≤ ρ
  set w : Fin n → Fin n → ℝ := fun i k => if k = i then 0 else legW K₀ (D i k) z
  have hzs : z ∈ termStrip B β := ⟨by linarith, by linarith, by linarith⟩
  have hthin : z ∈ thinStrip B β (min (β / 4) (1 / (8 * C))) :=
    ⟨by linarith, by linarith, him.trans hρy⟩
  have hz : z = (z.re : ℂ) + z.im * I := (Complex.re_add_im z).symm
  have hDpos : ∀ i k, i ≠ k → 6 ≤ D i k := fun i k h => hd6.trans (hdD i k h)
  -- legs
  have hw0 : ∀ i k, 0 ≤ w i k := by
    intro i k; simp only [w]; split_ifs
    · exact le_rfl
    · exact legW_nonneg _ _ _
  have hwLg : ∀ i k, w i k ≤ Lg := by
    intro i k; simp only [w]; split_ifs with h
    · positivity
    · refine (legW_le hK₀0 hρ1 hKρ (by linarith [hDpos i k (Ne.symm h)]) hre0 him).trans ?_
      show 12 * Real.exp (-(D i k / 4)) ≤ 12 * Real.exp (-(d / 4))
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hdD i k (Ne.symm h)]))
        (by norm_num)
  have hKmin : besselK0 (Real.exp B * d) ≤ √S := by
    obtain ⟨p, q, hpq, hpqd⟩ := hdmin
    refine le_trans ?_ (besselK0_le_sqrt_marginSum (ℓ := ℓ) hpq)
    rw [hpqd]
    have hpB := (H.ell_mem p).2
    exact besselK0_antitoneOn (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity))
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hpB) (by linarith))
  have hwLi : ∀ i k, inc i → w i k ≤ Li := by
    intro i k hi; simp only [w]; split_ifs with h
    · positivity
    · have hik : i ≠ k := Ne.symm h
      have h1 := hsite d (D i k) (ℓ i) ρ z (H.ell_mem i).1 (H.ell_mem i).2 (by linarith)
        (hdD i k hik) hρ1 hKρ hdρ hi him
      have h2 := exp_long_le (B := B) (d := d) (by linarith)
      have h3 := besselK0_le_sqrt_marginSum (ℓ := ℓ) (D := D) hik
      have he : Real.exp (-(d / 4)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have hS0 : 0 ≤ √S := Real.sqrt_nonneg _
      calc legW K₀ (D i k) z ≤ C_A * besselK0 (Real.exp (ℓ i) * D i k) +
            12 * Real.exp (-((8 * Real.exp B + 1) * d / 4)) := h1
        _ ≤ C_A * √S + 12 * (3 * Real.exp 2 * besselK0 (Real.exp B * d) *
            Real.exp (-(d / 4))) :=
          add_le_add (mul_le_mul_of_nonneg_left h3 hCA.le) (mul_le_mul_of_nonneg_left h2
            (by norm_num))
        _ ≤ C_A * √S + 12 * (3 * Real.exp 2 * √S * 1) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 12))
          exact mul_le_mul (mul_le_mul_of_nonneg_left hKmin (by positivity)) he
            (Real.exp_pos _).le (mul_nonneg (by positivity) hS0)
        _ = Li := by simp only [Li]; ring
  have hLiLg : Li ≤ Lg := hLi
  -- mixed entries and the column bound through the legs
  have hcw : ∀ i k, i ≠ k → ‖c i k z‖ ≤ C₇ * w i k := by
    intro i k hik
    have hck := hmixed (D i k) (c i k) (hDpos i k hik) (H.c_an i k) (H.c_bdd i k hik)
      (fun t ht => (H.c_close i k hik t ht).trans
        (mul_le_of_le_one_left (besselK0_nonneg _) (by linarith)))
      z.re z.im (by linarith) (by linarith) (by linarith)
    rw [← hz] at hck
    simp only [w, if_neg (Ne.symm hik)]
    refine hck.trans ?_
    rw [mul_assoc]
    gcongr
    refine le_trans ?_ (legW_mono (le_max_right C C₄ |>.trans_eq hK₀.symm) (by linarith [hDpos i k hik]) z)
    unfold legW
    gcongr
    · exact besselK0_nonneg _
    · nlinarith [abs_nonneg z.im]
  have hcolW : ∀ i, colW D C i z ≤ ∑ k ∈ Finset.univ.erase i, w i k := by
    intro i
    rw [colW_eq]
    refine Finset.sum_le_sum fun k hk => ?_
    have hik : k ≠ i := (Finset.mem_erase.1 hk).1
    simp only [w, if_neg hik]
    exact legW_mono (le_max_left C C₄ |>.trans_eq hK₀.symm) (by linarith [hDpos i k (Ne.symm hik)]) z
  have hEw : ∀ i j, ‖E i j z‖ ≤ C * γ * (∑ k ∈ Finset.univ.erase i, w i k) *
      (∑ k ∈ Finset.univ.erase j, w j k) := by
    intro i j
    refine (H.E_col i j z hzs).trans ?_
    have h2 : 0 ≤ colW D C j z := Finset.sum_nonneg fun k _ => legW_nonneg _ _ _
    have hs : 0 ≤ ∑ k ∈ Finset.univ.erase i, w i k := Finset.sum_nonneg fun k _ => hw0 i k
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hcolW i) (by positivity)) (hcolW j) h2
      (by positivity)
  have hcs : ∀ i k, c i k z = c k i z := fun i k => by rw [H.c_symm]
  -- the separate scalars
  have hf : ∀ i, δ' ≤ ‖z - ℓ i‖ → δ' / 4 ≤ ‖f i z‖ := fun i hi =>
    le_trans (by linarith) ((H.site i).norm_ge hβ (by linarith) hε1 hthin)
  have hX : ∀ i j (L : ℝ), δ' ≤ ‖z - ℓ i‖ → ‖(if i = j then 0 else c i j z) + E i j z‖ ≤ L →
      ‖chargeX f c E z i j‖ ≤ 4 / δ' * L := by
    intro i j L hi hL
    have hfi := hf i hi
    have hfpos : 0 < ‖f i z‖ := lt_of_lt_of_le (by positivity) hfi
    simp only [chargeX, chargeN, Matrix.of_apply, norm_div]
    have hL0 : 0 ≤ L := (norm_nonneg _).trans hL
    rw [div_le_iff₀ hfpos]
    calc ‖(if i = j then 0 else c i j z) + E i j z‖ ≤ L := hL
      _ = 4 / δ' * L * (δ' / 4) := by field_simp
      _ ≤ 4 / δ' * L * ‖f i z‖ := by gcongr
  refine ⟨hf, fun i j hi => hX i j _ hi (norm_N_le hC₇.le hC0 hγ0 hγ1 hw0 hwLg hwLi hLiLg hLg
    hcw hcs hEw i j), fun i j hi hij => hX i j _ hi (norm_N_le_inc hC₇.le hC0 hγ0 hγ1 hw0 hwLg
    hwLi hLiLg hLg hcw hcs hEw i j hij), fun i j hij => ?_⟩
  have := norm_mix_le_inc hC₇.le hC0 hγ0 hγ1 hw0 hwLg hwLi hLiLg hLg hcw hcs hEw i j hij
  simpa [mixQ] using this

end LTFixedRank
