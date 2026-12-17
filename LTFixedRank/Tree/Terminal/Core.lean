import LTFixedRank.Tree.Terminal.Main

/-!
# The core estimate of the bounded terminal margin (paper §6.4)

`bounded_margin_core`: given the constants of the auxiliary estimates and a scaled separation `d`
satisfying finitely many explicit largeness conditions, the margin inequality holds.
-/

open Complex Set Metric Matrix
open scoped Topology

noncomputable section

namespace LTFixedRank

variable {n : ℕ}

/-- The algebra of the remainder bound with `δ = 1/d`. -/
lemma rem_algebra {R R₀ δ d eB Km Kn Ci S η γ N : ℝ} (hR : 0 ≤ R) (hRδ : R ≤ R₀ * δ)
    (hδ : δ = 1 / d) (hd : 1 ≤ d) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (heB : 0 ≤ eB) (hKm : 0 ≤ Km)
    (hKn : 0 ≤ Kn) (hCi : 0 ≤ Ci) (hS : 0 ≤ S) (hη : 0 ≤ η) (hN : 0 ≤ N) (hR₀ : 0 ≤ R₀) :
    R * (eB * (N ^ 2 * (Km * γ * (Ci * √S) ^ 2 * (12 * η) * (16 / δ ^ 2)) / 2 +
      2 * N ^ 3 * (4 / δ * (Kn * (Ci * √S))) ^ 2 * (4 / δ * (Kn * (12 * η))))) ≤
    R₀ * eB * (N ^ 2 * Km * Ci ^ 2 * 96 + 2 * N ^ 3 * 16 * Kn ^ 2 * Ci ^ 2 * (48 * Kn)) *
      (d ^ 2 * η) * S := by
  have hd0 : 0 < d := by linarith
  have hsqS : √S ^ 2 = S := Real.sq_sqrt hS
  subst hδ
  have e : eB * (N ^ 2 * (Km * γ * (Ci * √S) ^ 2 * (12 * η) * (16 / (1 / d) ^ 2)) / 2 +
      2 * N ^ 3 * (4 / (1 / d) * (Kn * (Ci * √S))) ^ 2 * (4 / (1 / d) * (Kn * (12 * η)))) =
      eB * S * η * (N ^ 2 * Km * Ci ^ 2 * 96 * γ * d ^ 2 +
        2 * N ^ 3 * 16 * Kn ^ 2 * Ci ^ 2 * (48 * Kn) * d ^ 3) := by
    simp only [mul_pow, hsqS]
    field_simp
    ring
  rw [e]
  have hX0 : 0 ≤ eB * S * η * (N ^ 2 * Km * Ci ^ 2 * 96 * γ * d ^ 2 +
      2 * N ^ 3 * 16 * Kn ^ 2 * Ci ^ 2 * (48 * Kn) * d ^ 3) := by positivity
  calc R * (eB * S * η * (N ^ 2 * Km * Ci ^ 2 * 96 * γ * d ^ 2 +
        2 * N ^ 3 * 16 * Kn ^ 2 * Ci ^ 2 * (48 * Kn) * d ^ 3))
      ≤ R₀ * (1 / d) * (eB * S * η * (N ^ 2 * Km * Ci ^ 2 * 96 * γ * d ^ 2 +
        2 * N ^ 3 * 16 * Kn ^ 2 * Ci ^ 2 * (48 * Kn) * d ^ 3)) := mul_le_mul_of_nonneg_right hRδ hX0
    _ = R₀ * eB * S * η * (N ^ 2 * Km * Ci ^ 2 * 96 * (γ * d) +
        2 * N ^ 3 * 16 * Kn ^ 2 * Ci ^ 2 * (48 * Kn) * d ^ 2) := by field_simp
    _ ≤ R₀ * eB * S * η * (N ^ 2 * Km * Ci ^ 2 * 96 * d ^ 2 +
        2 * N ^ 3 * 16 * Kn ^ 2 * Ci ^ 2 * (48 * Kn) * d ^ 2) := by
        have hγd : γ * d ≤ d ^ 2 := by
          calc γ * d ≤ 1 * d := mul_le_mul_of_nonneg_right hγ1 hd0.le
            _ ≤ d * d := mul_le_mul_of_nonneg_right hd hd0.le
            _ = d ^ 2 := by ring
        gcongr
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
theorem bounded_margin_core {B β C : ℝ} (hB : 0 < B) (hβ : 0 < β) (hβ1 : β ≤ 1) (hC : 1 ≤ C)
    {C₇ C₄ C_A ε₁ d₁ : ℝ} (hC₇ : 0 < C₇) (hC₄ : 0 < C₄) (hCA : 0 < C_A)
    (hmixed : ∀ (D : ℝ) (c : ℂ → ℂ), 6 ≤ D →
      DifferentiableOn ℂ c (termStrip B β) → (∀ z ∈ termStrip B β, ‖c z‖ ≤ C) →
      (∀ t : ℝ, (t : ℂ) ∈ termStrip B β →
        ‖c t - besselK0 (Real.exp t * D)‖ ≤ besselK0 (Real.exp t * D)) →
      ∀ t₀ y : ℝ, -(β / 2) ≤ t₀ → t₀ ≤ B + β / 2 → |y| ≤ β / 8 →
        ‖c (t₀ + y * I)‖ ≤ C₇ * besselK0 (Real.exp t₀ * D) * Real.exp (C₄ * D * |y|))
    (hpure : ∀ (ε r D : ℝ) (fi fj c : ℂ → ℂ) (ℓi ℓj : ℝ)
      (hsi : SiteHyp B β C ε fi ℓi) (hsj : SiteHyp B β C ε fj ℓj),
      0 < ε → ε ≤ ε₁ → 0 < r → r ≤ 1 → d₁ ≤ D →
      DifferentiableOn ℂ c (termStrip B β) → (∀ z ∈ termStrip B β, ‖c z‖ ≤ C) →
      (∀ t : ℝ, (t : ℂ) ∈ termStrip B β → (c t).im = 0) →
      (∀ t : ℝ, (t : ℂ) ∈ termStrip B β →
        ‖c t - besselK0 (Real.exp t * D)‖ ≤ ε * besselK0 (Real.exp t * D)) →
      (dslope (fun z => Complex.exp (r * z) * c z ^ 2 / (hsi.alpha z * hsj.alpha z)) ℓi ℓj).re ≤
        -(ddConst B / 2 * besselK0 (Real.exp ℓi * D) ^ 2))
    (hsite : ∀ (d D ℓ ρ : ℝ) (z : ℂ), 0 ≤ ℓ → ℓ ≤ B → 2 ≤ d → d ≤ D →
      ρ ≤ 1 / 2 → max C C₄ * ρ ≤ 1 / 8 → d * ρ ≤ 2 * (2 * 8 ^ (n ^ 2)) + 2 →
      |z.re - ℓ| ≤ ρ → |z.im| ≤ ρ →
      legW (max C C₄) D z ≤ C_A * besselK0 (Real.exp ℓ * D) +
        12 * Real.exp (-((8 * Real.exp B + 1) * d / 4)))
    {r γ ε d : ℝ} {ℓ : Fin n → ℝ} {D : Fin n → Fin n → ℝ} {f : Fin n → ℂ → ℂ}
    {c E : Fin n → Fin n → ℂ → ℂ} {Z : Finset ℝ}
    (H : TerminalHyp B β C ε γ ℓ D f c E Z)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hγlin : 4 / 3 * Real.exp B * C * n * γ ≤ ddConst B / 16)
    (hε0 : 0 < ε) (hεε : ε ≤ ε₁) (hε8 : ε ≤ 1 / 8)
    (hdD : ∀ i j, i ≠ j → d ≤ D i j) (hdmin : ∃ i j, i ≠ j ∧ D i j = d)
    (hd6 : 6 ≤ d) (hd1 : d₁ ≤ d)
    (hgeo1 : (2 * (2 * 8 ^ (n ^ 2)) + 2) / d ≤ 1 / 2)
    (hgeo2 : (2 * (2 * 8 ^ (n ^ 2)) + 2) / d ≤ β / 16)
    (hgeo3 : (2 * (2 * 8 ^ (n ^ 2)) + 2) / d ≤ min (β / 4) (1 / (8 * C)) / 2)
    (hgeo4 : max C C₄ * ((2 * (2 * 8 ^ (n ^ 2)) + 2) / d) ≤ 1 / 8)
    (hLi : (C_A + 36 * Real.exp 2) * √(marginSum ℓ D) ≤ 12 * Real.exp (-(d / 4)))
    (hLg : 12 * Real.exp (-(d / 4)) ≤ 1)
    (hμ : (n : ℝ) ^ 2 * (8 * d * ((C₇ + C * n ^ 2) * (12 * Real.exp (-(d / 4))))) ≤ 1 / 2)
    (hrem : (n : ℝ) * (2 * 8 ^ (n ^ 2)) * Real.exp (B + 1) *
        ((n : ℝ) ^ 2 * (2 * C₇ * C * n ^ 2 + C ^ 2 * n ^ 4) * (C_A + 36 * Real.exp 2) ^ 2 * 96 +
          2 * (n : ℝ) ^ 3 * 16 * (C₇ + C * n ^ 2) ^ 2 * (C_A + 36 * Real.exp 2) ^ 2 *
            (48 * (C₇ + C * n ^ 2))) * (d ^ 2 * Real.exp (-(d / 4))) ≤ ddConst B / 16) :
    ddConst B / 8 * r * marginSum ℓ D ≤
      ∑ i, Real.exp (r * ℓ i) - ∑ t ∈ Z, (chargeNullity f c E t : ℝ) * Real.exp (r * t) := by
  classical
  -- notation
  set K₀ := max C C₄ with hK₀
  set R₀ : ℝ := 2 * 8 ^ (n ^ 2) with hR₀
  set P : ℝ := 2 * R₀ + 2 with hP
  set y₁ := min (β / 4) (1 / (8 * C)) with hy₁
  set Ci := C_A + 36 * Real.exp 2 with hCi
  set Kn := C₇ + C * n ^ 2 with hKn
  set Km := 2 * C₇ * C * n ^ 2 + C ^ 2 * n ^ 4 with hKm
  set cB := ddConst B with hcB
  set S := marginSum ℓ D with hS
  set η := Real.exp (-(d / 4)) with hη
  set δ := 1 / d with hδ
  set ρ := P / d with hρ
  have hd0 : 0 < d := by linarith
  have hδ0 : 0 < δ := by positivity
  have hR₀1 : 1 ≤ R₀ := by
    have : (1 : ℝ) ≤ 8 ^ (n ^ 2) := one_le_pow₀ (by norm_num)
    linarith
  have hρ0 : 0 ≤ ρ := by positivity
  have hy₁0 : 0 < y₁ := lt_min (by positivity) (by positivity)
  have hy₁β : y₁ ≤ β := (min_le_left _ _).trans (by linarith)
  have hK₀C : C ≤ K₀ := le_max_left _ _
  have hK₀0 : 0 < K₀ := lt_of_lt_of_le (by linarith) hK₀C
  have hS0 : 0 ≤ S := marginSum_nonneg ℓ D
  have hη0 : 0 < η := Real.exp_pos _
  have hcB : 0 < cB := ddConst_pos hB
  have hρ1 : ρ ≤ 1 / 2 := hgeo1
  have hρβ : ρ ≤ β / 16 := hgeo2
  have hρy : ρ ≤ y₁ / 2 := hgeo3
  have hKρ : K₀ * ρ ≤ 1 / 8 := hgeo4
  have hdρ : d * ρ ≤ P := by rw [hρ, mul_div_cancel₀ _ hd0.ne']
  -- clusters at the scale `δ = 1/d`
  obtain ⟨R, rep, hδR, hRle, hrep, hin, hout⟩ := exists_clusters (fun i => (ℓ i : ℂ)) hδ0
  have hR0 : 0 < R := lt_of_lt_of_le hδ0 hδR
  have hRρ : 2 * R + δ ≤ ρ := by
    have h1 : R ≤ R₀ * δ := hRle
    have h2 : 2 * R + δ ≤ (2 * R₀ + 1) * δ := by nlinarith
    calc 2 * R + δ ≤ (2 * R₀ + 1) * δ := h2
      _ ≤ P * δ := by gcongr; linarith
      _ = ρ := by rw [hρ, hδ]; ring
  set reps := Finset.univ.image rep with hreps
  set cl : Fin n → Finset (Fin n) := fun a => Finset.univ.filter (fun i => rep i = a) with hcl
  have hrepmem : ∀ i, rep i ∈ reps := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hrepa : ∀ a ∈ reps, rep a = a := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact hrep i
  have hball : ∀ a ∈ reps, ∀ i, (ℓ i : ℂ) ∈ ball (ℓ a : ℂ) R ↔ rep i = a := fun a ha i =>
    cluster_ball hδ0 hδR hrep hin hout (hrepa a ha) i
  have hinA : ∀ a ∈ reps, ∀ i, rep i = a → ‖(ℓ i : ℂ) - ℓ a‖ ≤ R - δ := by
    intro a ha i hi; have := hin i; rwa [hi] at this
  have houtA : ∀ a ∈ reps, ∀ i, rep i ≠ a → 4 * R ≤ ‖(ℓ i : ℂ) - ℓ a‖ := by
    intro a ha i hi; have := hout a i (by rw [hrepa a ha]; exact hi); rwa [hrepa a ha] at this
  -- pointwise bounds near the real axis
  have PB := fun (z : ℂ) (hre0 : -ρ ≤ z.re) (hre1 : z.re ≤ B + ρ) (him : |z.im| ≤ ρ) (δ' : ℝ)
      (hδ' : 0 < δ') =>
    point_bounds H hβ hC hC₇ hC₄ hCA hK₀ hmixed hsite (by linarith) hγ0 hγ1 hd6 hdD hdmin hρ0 hρ1
      hρβ (hρy.trans (by linarith)) hKρ hdρ hLi hLg hre0 hre1 him hδ'
  -- geometry near a disc
  have geo : ∀ a ∈ reps, ∀ z : ℂ, ‖z - ℓ a‖ ≤ R + δ →
      -ρ ≤ z.re ∧ z.re ≤ B + ρ ∧ |z.im| ≤ ρ := by
    intro a _ z hz
    have h1 := (abs_re_le_norm (z - ℓ a)).trans hz
    have h2 := (abs_im_le_norm (z - ℓ a)).trans hz
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero] at h1 h2
    rw [abs_le] at h1
    have := H.ell_mem a
    refine ⟨by linarith, by linarith, by linarith⟩
  have incid : ∀ a ∈ reps, ∀ z : ℂ, ‖z - ℓ a‖ ≤ R + δ → ∀ i, rep i = a → |z.re - ℓ i| ≤ ρ := by
    intro a ha z hz i hi
    have h1 : ‖z - ℓ i‖ ≤ ‖z - ℓ a‖ + ‖(ℓ a : ℂ) - ℓ i‖ := by
      have := norm_add_le (z - ℓ a) ((ℓ a : ℂ) - ℓ i); simpa using this
    have h2 : ‖(ℓ a : ℂ) - ℓ i‖ ≤ R - δ := by rw [norm_sub_rev]; exact hinA a ha i hi
    have := (abs_re_le_norm (z - ℓ i)).trans h1
    simp only [sub_re, ofReal_re] at this
    linarith
  set Ω₀ := openThin B β y₁ with hΩ₀
  have hΩ₀S : Ω₀ ⊆ termStrip B β := openThin_subset_strip hy₁β
  have hballΩ : ∀ a ∈ reps, closedBall (ℓ a : ℂ) (R + δ / 2) ⊆ Ω₀ := by
    intro a ha z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    obtain ⟨h1, h2, h3⟩ := geo a ha z (by linarith)
    refine ⟨by linarith, by linarith, by linarith⟩
  set α : Fin n → ℂ → ℂ := fun i => (H.site i).alpha with hα
  have hα0 : ∀ i, ∀ z ∈ Ω₀, α i z ≠ 0 := by
    intro i z hz h0
    have := (H.site i).norm_alpha_ge hβ (by linarith) (by linarith) (openThin_subset_thin _ _ _ hz)
    simp only [α] at h0
    rw [h0] at this; simp at this; linarith
  set μ := 4 / (δ / 2) * (Kn * (12 * η)) with hμdef
  have hμ0 : 0 ≤ μ := by
    have : 0 ≤ Kn := by positivity
    positivity
  have hn2μ : (n : ℝ) ^ 2 * μ ≤ 1 / 2 := by
    have : μ = 8 * d * (Kn * (12 * η)) := by rw [hμdef, hδ]; field_simp; ring
    rw [this]; exact hμ
  have hannulus_dist : ∀ a ∈ reps, ∀ z ∈ annulus (ℓ a : ℂ) R δ, ∀ i, δ / 2 ≤ ‖z - ℓ i‖ := by
    intro a ha z hz i
    obtain ⟨hz1, hz2⟩ := hz
    have htri := norm_sub_norm_le (z - ℓ a) ((ℓ i : ℂ) - ℓ a)
    have htri2 := norm_sub_norm_le ((ℓ i : ℂ) - ℓ a) (z - ℓ a)
    have e1 : z - ℓ a - ((ℓ i : ℂ) - ℓ a) = z - ℓ i := by ring
    have e2 : (ℓ i : ℂ) - ℓ a - (z - ℓ a) = -(z - ℓ i) := by ring
    rw [e1] at htri; rw [e2, norm_neg] at htri2
    by_cases hi : rep i = a
    · have := hinA a ha i hi; linarith
    · have := houtA a ha i hi; linarith
  have CH : ∀ a ∈ reps, CircleHyp f α c E ℓ (ℓ a) R δ μ Ω₀ (cl a) := by
    intro a ha
    refine ⟨hδ0, hδR, isOpen_openThin B β y₁, hballΩ a ha, fun i z => (H.site i).eq_mul_alpha z,
      fun i => ((H.site i).alpha_an hβ).mono hΩ₀S, fun i j => (H.c_an i j).mono hΩ₀S,
      fun i j => (H.E_an i j).mono hΩ₀S, hα0, ?_, ?_, hμ0, hn2μ, ?_⟩
    · intro i hi
      exact hinA a ha i (Finset.mem_filter.1 hi).2
    · intro i hi
      exact houtA a ha i fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    · intro z hz i j
      have hzn : ‖z - ℓ a‖ ≤ R + δ := by linarith [hz.2]
      obtain ⟨g1, g2, g3⟩ := geo a ha z hzn
      exact (PB z g1 g2 g3 (δ / 2) (by positivity)).2.1 i j (hannulus_dist a ha z hz i)
  -- zero sets in the discs
  set g : ℂ → ℂ := fun z => (-chargeMatrix f c E z).det with hg
  set h : ℂ → ℂ := fun z => ∏ i, f i z with hh
  have hSex : ∀ a ∈ reps, ∃ S' : Finset ℂ,
      (∀ z ∈ closedBall (ℓ a : ℂ) R, g z = 0 → z ∈ S') ∧ (∀ z ∈ S', z ∈ ball (ℓ a : ℂ) R) :=
    fun a ha => (CH a ha).circle_zeros_exist
  choose! Sz hSz hSzb using hSex
  -- the real crossings
  have hZstrip : ∀ t ∈ Z, ((t : ℝ) : ℂ) ∈ Ω₀ := by
    intro t ht
    obtain ⟨h0, h1⟩ := H.Z_mem t ht
    exact ⟨by simp; linarith, by simp; linarith, by simpa using hy₁0⟩
  have hZdisc : ∀ t ∈ Z, ∃ a ∈ reps, ((t : ℝ) : ℂ) ∈ ball (ℓ a : ℂ) R := by
    intro t ht
    by_contra hno
    push Not at hno
    have hdist : ∀ i, δ ≤ ‖(t : ℂ) - ℓ i‖ := by
      intro i
      have h1 := hno (rep i) (hrepmem i)
      rw [mem_ball, dist_eq_norm, not_lt] at h1
      have h2 := hinA (rep i) (hrepmem i) i rfl
      have htri := norm_sub_norm_le ((t : ℂ) - ℓ (rep i)) ((ℓ i : ℂ) - ℓ (rep i))
      rw [show (t : ℂ) - ℓ (rep i) - ((ℓ i : ℂ) - ℓ (rep i)) = (t : ℂ) - ℓ i by ring] at htri
      linarith
    obtain ⟨h0, h1⟩ := H.Z_mem t ht
    have hpb := PB (t : ℂ) (by simp; linarith) (by simp; linarith) (by simpa using hρ0) δ hδ0
    have hf0 : ∀ i, f i t ≠ 0 := fun i h0' => by
      have := hpb.1 i (hdist i); rw [h0'] at this; simp at this; linarith
    have hX : ∀ i j, ‖chargeX f c E t i j‖ ≤ μ := by
      intro i j
      refine (hpb.2.1 i j (hdist i)).trans ?_
      rw [hμdef]
      have hK : 0 ≤ Kn * (12 * η) := by
        have : 0 ≤ Kn := by positivity
        positivity
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)) hK
    exact det_neg_ne_zero_of_small hf0 hμ0 hn2μ hX
      (det_neg_eq_zero_of_nullity_pos (H.Z_null t ht))
  have hZuniq : ∀ t ∈ Z, ∀ a ∈ reps, ∀ b ∈ reps, ((t : ℝ) : ℂ) ∈ ball (ℓ a : ℂ) R →
      ((t : ℝ) : ℂ) ∈ ball (ℓ b : ℂ) R → a = b := by
    intro t _ a ha b hb hta htb
    by_contra hab
    have h4 := houtA a ha b (by rw [hrepa b hb]; exact Ne.symm hab)
    rw [mem_ball, dist_eq_norm] at hta htb
    have htri := norm_add_le ((ℓ b : ℂ) - t) ((t : ℂ) - ℓ a)
    rw [show (ℓ b : ℂ) - t + ((t : ℂ) - ℓ a) = (ℓ b : ℂ) - ℓ a by ring] at htri
    have htb' : ‖(ℓ b : ℂ) - t‖ < R := by rw [norm_sub_rev]; exact htb
    linarith
  -- orders of `det(-M)` at the crossings
  have hMd : ∀ i j, DifferentiableOn ℂ (fun z => chargeMatrix f c E z i j) Ω₀ := by
    intro i j
    have e : (fun z => chargeMatrix f c E z i j) =
        fun z => (if i = j then -f i z else c i j z) + E i j z := by
      funext z; simp [chargeMatrix]
    rw [e]
    by_cases hij : i = j
    · subst hij; simp only [if_true]
      exact (((H.f_an i).mono hΩ₀S).neg).add ((H.E_an i i).mono hΩ₀S)
    · simp only [hij, if_false]
      exact ((H.c_an i j).mono hΩ₀S).add ((H.E_an i j).mono hΩ₀S)
  have hord : ∀ t ∈ Z, analyticOrderNatAt g t = chargeNullity f c E t := by
    intro t ht
    have htS : ((t : ℝ) : ℂ) ∈ termStrip B β := hΩ₀S (hZstrip t ht)
    exact analyticOrderNatAt_det_neg_eq_nullity (isOpen_openThin B β y₁) (hZstrip t ht) hMd
      (chargeMatrix_conjTranspose (fun i => H.f_real i t htS) (fun i j => H.c_real i j t htS)
        (fun i j => H.E_real i j t htS) H.c_symm H.E_symm) (H.Z_cross t ht)
  -- the contour formula on each circle
  set Za : Fin n → Finset ℂ := fun a =>
    (Z.filter (fun t => ((t : ℝ) : ℂ) ∈ ball (ℓ a : ℂ) R)).image (fun t : ℝ => (t : ℂ)) with hZa
  set S' : Fin n → Finset ℂ := fun a => Sz a ∪ Za a with hS'def
  set T : Fin n → Finset ℂ := fun a => (cl a).image (fun i => (ℓ i : ℂ)) with hT
  set I : Fin n → ℂ → ℂ := fun a r' => (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    ∮ z in C((ℓ a : ℂ), R), Complex.exp (r' * z) * LogDet.logDetSeries (chargeX f c E z) with hI
  have hS' : ∀ a ∈ reps, ∀ z ∈ closedBall (ℓ a : ℂ) R, g z = 0 → z ∈ S' a :=
    fun a ha z hz h0 => Finset.mem_union_left _ (hSz a ha z hz h0)
  have hS'b : ∀ a ∈ reps, ∀ z ∈ S' a, z ∈ ball (ℓ a : ℂ) R := by
    intro a ha z hz
    rcases Finset.mem_union.1 hz with h1 | h1
    · exact hSzb a ha z h1
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h1
      exact (Finset.mem_filter.1 ht).2
  have hform : ∀ a ∈ reps, ∀ r' : ℂ,
      ∑ s ∈ S' a, (analyticOrderNatAt g s : ℂ) * Complex.exp (r' * s) -
        ∑ s ∈ T a, (analyticOrderNatAt h s : ℂ) * Complex.exp (r' * s) = r' * I a r' :=
    fun a ha r' => (CH a ha).circle_formula r' (S' a) (hS' a ha) (hS'b a ha)
  have hmemThin : ∀ i, (ℓ i : ℂ) ∈ openThin B β y₁ := fun i =>
    ⟨by simp; linarith [(H.ell_mem i).1], by simp; linarith [(H.ell_mem i).2],
      by simpa using hy₁0⟩
  have hclosed : ∀ a ∈ reps, ∀ i j, (ℓ i : ℂ) = ℓ j → j ∈ cl a → i ∈ cl a := by
    intro a ha i j hij hj
    have hj' : rep j = a := (Finset.mem_filter.1 hj).2
    have : (ℓ j : ℂ) ∈ ball (ℓ a : ℂ) R := (hball a ha j).2 hj'
    rw [← hij] at this
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hball a ha i).1 this⟩
  have hTsum : ∀ a ∈ reps, ∀ φ : ℂ → ℂ,
      ∑ s ∈ T a, (analyticOrderNatAt h s : ℂ) * φ s = ∑ i ∈ cl a, φ (ℓ i) := fun a ha φ =>
    sum_order_prod_sites (fun i => H.site i) hβ (by linarith) (by linarith) (cl a)
      (hclosed a ha) hmemThin φ
  have hcount : ∀ a ∈ reps, ∑ s ∈ S' a, analyticOrderNatAt g s = (cl a).card := by
    intro a ha
    have h0 := hform a ha 0
    simp only [zero_mul, Complex.exp_zero, mul_one] at h0
    rw [sub_eq_zero] at h0
    have h1 := hTsum a ha (fun _ => 1)
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h1
    rw [h1] at h0
    exact_mod_cast h0
  have hZaSum : ∀ a, ∀ F : ℂ → ℂ, ∑ s ∈ Za a, F s =
      ∑ t ∈ Z.filter (fun t => ((t : ℝ) : ℂ) ∈ ball (ℓ a : ℂ) R), F t := by
    intro a F
    exact Finset.sum_image fun x _ y _ hxy => Complex.ofReal_injective hxy
  have hpart : ∀ {M : Type} [AddCommMonoid M] (F : ℝ → M), ∑ a ∈ reps,
      ∑ t ∈ Z.filter (fun t => ((t : ℝ) : ℂ) ∈ ball (ℓ a : ℂ) R), F t = ∑ t ∈ Z, F t := by
    intro M _ F
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨a₀, ha₀, hta₀⟩ := hZdisc t ht
    rw [Finset.sum_eq_single a₀]
    · rw [if_pos hta₀]
    · intro b hb hba
      rw [if_neg]
      intro htb
      exact hba (hZuniq t ht b hb a₀ ha₀ htb hta₀)
    · intro h; exact absurd ha₀ h
  have htot : ∑ a ∈ reps, ∑ s ∈ S' a, analyticOrderNatAt g s ≤
      ∑ a ∈ reps, ∑ s ∈ Za a, analyticOrderNatAt g s := by
    have hL : ∑ a ∈ reps, ∑ s ∈ S' a, analyticOrderNatAt g s = n := by
      rw [Finset.sum_congr rfl hcount]
      have := sum_clusters (M := ℕ) rep (fun _ => 1)
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at this
      exact this
    have hR' : ∑ a ∈ reps, ∑ s ∈ Za a, analyticOrderNatAt g s = n := by
      have e : ∀ a, ∑ s ∈ Za a, analyticOrderNatAt g s =
          ∑ t ∈ Z.filter (fun t => ((t : ℝ) : ℂ) ∈ ball (ℓ a : ℂ) R), chargeNullity f c E t := by
        intro a
        rw [Finset.sum_image fun x _ y _ hxy => Complex.ofReal_injective hxy]
        refine Finset.sum_congr rfl fun t ht => hord t (Finset.mem_filter.1 ht).1
      rw [Finset.sum_congr rfl fun a _ => e a, hpart, H.Z_sum]
    rw [hL, hR']
  have hW := weighted_sum_eq_of_count_le reps S' Za (fun s => analyticOrderNatAt g s)
    (fun s => Complex.exp (r * s)) (fun a _ => Finset.subset_union_right) htot
  have hident : ∑ t ∈ Z, (chargeNullity f c E t : ℂ) * Complex.exp (r * t) -
      ∑ i, Complex.exp (r * ℓ i) = r * ∑ a ∈ reps, I a r := by
    have h1 : ∑ a ∈ reps, ∑ s ∈ S' a, (analyticOrderNatAt g s : ℂ) * Complex.exp (r * s) =
        ∑ t ∈ Z, (chargeNullity f c E t : ℂ) * Complex.exp (r * t) := by
      rw [Finset.sum_congr rfl hW]
      simp only [hZaSum]
      rw [← hpart]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t ht => ?_
      rw [hord t (Finset.mem_filter.1 ht).1]
    have h2 : ∑ a ∈ reps, ∑ s ∈ T a, (analyticOrderNatAt h s : ℂ) * Complex.exp (r * s) =
        ∑ i, Complex.exp (r * ℓ i) := by
      rw [Finset.sum_congr rfl fun a ha => hTsum a ha (fun s => Complex.exp (r * s))]
      exact sum_clusters rep (fun i => Complex.exp (r * ℓ i))
    rw [← h1, ← h2, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a ha => hform a ha r
  -- the decomposition on each circle
  set G : Fin n → Fin n → ℂ → ℂ := fun i j z =>
    Complex.exp (r * z) * c i j z ^ 2 / (α i z * α j z) with hGdef
  set Lv : Fin n → ℂ := fun i => Complex.exp (r * ℓ i) * E i i (ℓ i) / α i (ℓ i) with hLv
  set pair : Fin n → Fin n → Fin n → ℂ := fun a i j => (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    ∮ z in C((ℓ a : ℂ), R), G i j z / ((z - ℓ i) * (z - ℓ j)) with hpair
  set Rem : Fin n → ℂ := fun a => (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    ∮ z in C((ℓ a : ℂ), R), circleRem f c E (cl a) r z with hRem
  have hdec : ∀ a ∈ reps, I a r = ∑ i, (if (ℓ i : ℂ) ∈ ball (ℓ a : ℂ) R then Lv i else 0) +
      (1 / 2 : ℂ) * ∑ i, ∑ j, (if i = j then 0 else pair a i j) + Rem a := by
    intro a ha
    have hRR' : R < R + δ / 2 := by linarith
    have hXa : ∀ z ∈ ball (ℓ a : ℂ) (R + δ / 2), ∀ i j, i ∉ cl a → j ∉ cl a →
        ‖chargeX f c E z i j‖ ≤ μ := by
      intro z hz i j hi _
      rw [mem_ball, dist_eq_norm] at hz
      obtain ⟨g1, g2, g3⟩ := geo a ha z (by linarith)
      have hrep_i : rep i ≠ a := fun h' => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
      have hdi : δ / 2 ≤ ‖z - ℓ i‖ := by
        have h4 := houtA a ha i hrep_i
        have htri := norm_sub_norm_le ((ℓ i : ℂ) - ℓ a) (z - ℓ a)
        rw [show (ℓ i : ℂ) - ℓ a - (z - ℓ a) = -(z - ℓ i) by ring, norm_neg] at htri
        linarith
      exact (PB z g1 g2 g3 (δ / 2) (by positivity)).2.1 i j hdi
    have hout' : ∀ i ∉ cl a, (ℓ i : ℂ) ∉ closedBall (ℓ a : ℂ) (R + δ / 2) := by
      intro i hi hmem
      have hrep_i : rep i ≠ a := fun h' => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
      have := houtA a ha i hrep_i
      rw [mem_closedBall, dist_eq_norm] at hmem
      linarith
    exact circle_decomp (Ω₀ := Ω₀) hR0 hRR' (hballΩ a ha) (isOpen_annulus _ R δ)
      (sphere_subset_annulus hδ0) (CH a ha).annulus_sub (fun i z => (H.site i).eq_mul_alpha z)
      (fun i => ((H.site i).alpha_an hβ).mono hΩ₀S) (fun i j => (H.c_an i j).mono hΩ₀S)
      (fun i j => (H.E_an i j).mono hΩ₀S) hα0 hout' (CH a ha).annulus_ne H.c_symm H.E_symm
      hμ0 (CH a ha).hnμ (CH a ha).hXU hXa
  -- sums over the circles
  have hLinSum : ∑ a ∈ reps, ∑ i, (if (ℓ i : ℂ) ∈ ball (ℓ a : ℂ) R then Lv i else 0) =
      ∑ i, Lv i := sum_circles_lin Lv hball hrepmem
  have hsph : ∀ a ∈ reps, ∀ k, (ℓ k : ℂ) ∉ sphere (ℓ a : ℂ) R := by
    intro a ha k hk
    rw [mem_sphere, dist_eq_norm] at hk
    by_cases hka : rep k = a
    · have := hinA a ha k hka; linarith
    · have := houtA a ha k hka; linarith
  have hPairSum : ∀ i j, ∑ a ∈ reps, pair a i j = dslope (G i j) (ℓ i) (ℓ j) := by
    intro i j
    have hRR' : R < R + δ / 2 := by linarith
    refine sum_circles_pair hR0 hRR' (fun a ha => ?_) hball hsph hrepmem ?_
    · have hsub : ball (ℓ a : ℂ) (R + δ / 2) ⊆ Ω₀ := ball_subset_closedBall.trans (hballΩ a ha)
      have hexp : DifferentiableOn ℂ (fun z : ℂ => Complex.exp (r * z)) (ball (ℓ a : ℂ) (R + δ / 2)) := by
        fun_prop
      exact (hexp.mul (((H.c_an i j).mono (hsub.trans hΩ₀S)).pow 2)).div
        ((((H.site i).alpha_an hβ).mono (hsub.trans hΩ₀S)).mul
          (((H.site j).alpha_an hβ).mono (hsub.trans hΩ₀S)))
        fun z hz => mul_ne_zero (hα0 i z (hsub hz)) (hα0 j z (hsub hz))
    · intro hij heq
      apply hij
      have : (ℓ j : ℂ) ∈ ball (ℓ (rep j) : ℂ) R := (hball _ (hrepmem j) j).2 rfl
      rw [← heq] at this
      exact (hball _ (hrepmem j) i).1 this
  have hPureSum : ∑ a ∈ reps, (1 / 2 : ℂ) * ∑ i, ∑ j, (if i = j then 0 else pair a i j) =
      (1 / 2 : ℂ) * ∑ i, ∑ j, (if i = j then 0 else dslope (G i j) (ℓ i) (ℓ j)) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, if_false]; exact hPairSum i j
  -- the linear residues
  have hLin : ‖∑ i, Lv i‖ ≤ cB / 16 * S := by
    have := lin_bound H hβ hC (by linarith) hγ0 hr0 hr1
    refine this.trans ?_
    have := mul_le_mul_of_nonneg_right hγlin hS0
    calc 4 / 3 * Real.exp B * C * n * γ * marginSum ℓ D
        = (4 / 3 * Real.exp B * C * n * γ) * S := rfl
      _ ≤ cB / 16 * S := this
  -- the pure quadratic residues
  have hpair_re : ∀ i j, i ≠ j → (dslope (G i j) (ℓ i) (ℓ j)).re ≤
      -(cB / 2 * besselK0 (Real.exp (ℓ i) * D i j) ^ 2) := fun i j hij =>
    hpure ε r (D i j) (f i) (f j) (c i j) (ℓ i) (ℓ j) (H.site i) (H.site j) hε0 hεε hr0 hr1
      (hd1.trans (hdD i j hij)) (H.c_an i j) (H.c_bdd i j hij) (H.c_real i j) (H.c_close i j hij)
  have hsum_erase : ∀ (x : Fin n → Fin n → ℝ) (i : Fin n),
      ∑ j, (if i = j then 0 else x i j) = ∑ j ∈ Finset.univ.erase i, x i j := by
    intro x i
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), if_pos rfl, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_neg (Finset.mem_erase.1 hj).1.symm]
  have hPure : ((1 / 2 : ℂ) * ∑ i, ∑ j, (if i = j then 0 else dslope (G i j) (ℓ i) (ℓ j))).re ≤
      -(cB / 4 * S) := by
    have e : ((1 / 2 : ℂ) * ∑ i, ∑ j, (if i = j then 0 else dslope (G i j) (ℓ i) (ℓ j))).re =
        1 / 2 * ∑ i, ∑ j, (if i = j then 0 else (dslope (G i j) (ℓ i) (ℓ j)).re) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul,
        Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [e]
    have hle : ∑ i, ∑ j, (if i = j then 0 else (dslope (G i j) (ℓ i) (ℓ j)).re) ≤
        ∑ i, ∑ j, (if i = j then (0 : ℝ) else -(cB / 2 * besselK0 (Real.exp (ℓ i) * D i j) ^ 2)) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs with hij
      · exact le_rfl
      · exact hpair_re i j hij
    have hval : ∑ i, ∑ j, (if i = j then (0 : ℝ) else
        -(cB / 2 * besselK0 (Real.exp (ℓ i) * D i j) ^ 2)) = -(cB / 2) * S := by
      simp only [hsum_erase (fun i j => -(cB / 2 * besselK0 (Real.exp (ℓ i) * D i j) ^ 2))]
      rw [hS, marginSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hval] at hle
    linarith
  -- the remainders
  set Q : ℝ := R₀ * Real.exp (B + 1) *
    ((n : ℝ) ^ 2 * Km * Ci ^ 2 * 96 + 2 * (n : ℝ) ^ 3 * 16 * Kn ^ 2 * Ci ^ 2 * (48 * Kn)) *
      (d ^ 2 * η) with hQ
  have hKn0 : 0 ≤ Kn := by positivity
  have hKm0 : 0 ≤ Km := by positivity
  have hCi0 : 0 ≤ Ci := by positivity
  have hsqS : √S ^ 2 = S := Real.sq_sqrt hS0
  have hRem_le : ∀ a ∈ reps, ‖Rem a‖ ≤ Q * S := by
    intro a ha
    set M := Km * γ * (Ci * √S) ^ 2 * (12 * η)
    set α' := 4 / δ * (Kn * (Ci * √S))
    set μ' := 4 / δ * (Kn * (12 * η))
    set Rb := Real.exp (B + 1) * ((n : ℝ) ^ 2 * (M * (16 / δ ^ 2)) / 2 + 2 * n ^ 3 * α' ^ 2 * μ')
    have hpt : ∀ z ∈ sphere (ℓ a : ℂ) R, ‖circleRem f c E (cl a) r z‖ ≤ Rb := by
      intro z hz
      rw [mem_sphere, dist_eq_norm] at hz
      obtain ⟨g1, g2, g3⟩ := geo a ha z (by linarith)
      have hdist : ∀ i, δ ≤ ‖z - ℓ i‖ := by
        intro i
        have htri := norm_sub_norm_le (z - ℓ a) ((ℓ i : ℂ) - ℓ a)
        have htri2 := norm_sub_norm_le ((ℓ i : ℂ) - ℓ a) (z - ℓ a)
        rw [show z - ℓ a - ((ℓ i : ℂ) - ℓ a) = z - ℓ i by ring] at htri
        rw [show (ℓ i : ℂ) - ℓ a - (z - ℓ a) = -(z - ℓ i) by ring, norm_neg] at htri2
        by_cases hi : rep i = a
        · have := hinA a ha i hi; linarith
        · have := houtA a ha i hi; linarith
      have pb := PB z g1 g2 g3 δ hδ0
      have hinc : ∀ i, i ∈ cl a → |z.re - ℓ i| ≤ ρ := fun i hi =>
        incid a ha z (by linarith) i (Finset.mem_filter.1 hi).2
      have hαμ' : α' ≤ μ' := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hLi hKn0) (by positivity)
      have hμ'μ : μ' ≤ μ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)) (by positivity)
      have heB : ‖Complex.exp (r * z)‖ ≤ Real.exp (B + 1) := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.2
        have hre : (↑r * z).re = r * z.re := by simp
        rw [hre]
        have h1 : r * z.re ≤ r * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) hr0.le
        have h2 : r * (B + 1) ≤ B + 1 := by nlinarith
        linarith
      refine norm_circleRem_le hδ0 (by positivity) (by positivity) hαμ'
        ((mul_le_mul_of_nonneg_left hμ'μ (by positivity)).trans (CH a ha).hnμ) heB
        (fun i => pb.1 i (hdist i)) ?_ (fun i j => pb.2.1 i j (hdist i)) ?_
      · intro i j hij
        exact pb.2.2.2 i j (hij.imp (hinc i) (hinc j))
      · intro i j hij
        exact pb.2.2.1 i j (hdist i) (hij.imp (hinc i) (hinc j))
    have hint : ‖Rem a‖ ≤ R * Rb := by
      have := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR0.le hpt
      simpa [Rem, smul_eq_mul] using this
    refine hint.trans ?_
    exact rem_algebra hR0.le hRle hδ (by linarith) hγ0 hγ1 (Real.exp_pos _).le hKm0 hKn0 hCi0
      hS0 hη0.le (by positivity) (by positivity)
  have hRemSum : ‖∑ a ∈ reps, Rem a‖ ≤ cB / 16 * S := by
    have hcard : (reps.card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_image_le).trans (by simp)
    have hQ0 : 0 ≤ Q := by positivity
    calc ‖∑ a ∈ reps, Rem a‖ ≤ ∑ a ∈ reps, ‖Rem a‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ reps, Q * S := Finset.sum_le_sum hRem_le
      _ = reps.card * (Q * S) := by simp
      _ ≤ n * (Q * S) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (n * Q) * S := by ring
      _ ≤ cB / 16 * S := by
          apply mul_le_mul_of_nonneg_right _ hS0
          calc (n : ℝ) * Q = (n : ℝ) * R₀ * Real.exp (B + 1) *
              ((n : ℝ) ^ 2 * Km * Ci ^ 2 * 96 + 2 * (n : ℝ) ^ 3 * 16 * Kn ^ 2 * Ci ^ 2 * (48 * Kn)) *
                (d ^ 2 * η) := by rw [hQ]; ring
            _ ≤ cB / 16 := by convert hrem using 2
  -- the final inequality
  have hsumI : ∑ a ∈ reps, I a r = ∑ i, Lv i +
      (1 / 2 : ℂ) * ∑ i, ∑ j, (if i = j then 0 else dslope (G i j) (ℓ i) (ℓ j)) +
        ∑ a ∈ reps, Rem a := by
    rw [Finset.sum_congr rfl hdec, Finset.sum_add_distrib, Finset.sum_add_distrib, hLinSum,
      hPureSum]
  rw [hsumI] at hident
  have hreal : ((∑ i, Real.exp (r * ℓ i) - ∑ t ∈ Z, (chargeNullity f c E t : ℝ) *
      Real.exp (r * t) : ℝ) : ℂ) = -(∑ t ∈ Z, (chargeNullity f c E t : ℂ) *
        Complex.exp (r * t) - ∑ i, Complex.exp (r * ℓ i)) := by
    push_cast; ring
  have hre := congrArg Complex.re hreal
  rw [Complex.ofReal_re, hident] at hre
  have hre2 : (-(↑r * (∑ i, Lv i + (1 / 2 : ℂ) * ∑ i, ∑ j,
      (if i = j then 0 else dslope (G i j) (ℓ i) (ℓ j)) + ∑ a ∈ reps, Rem a))).re =
      -(r * ((∑ i, Lv i).re + ((1 / 2 : ℂ) * ∑ i, ∑ j,
        (if i = j then 0 else dslope (G i j) (ℓ i) (ℓ j))).re + (∑ a ∈ reps, Rem a).re)) := by
    simp [Complex.add_re]
  rw [hre2] at hre
  rw [hre]
  have h1 := (Complex.re_le_norm (∑ i, Lv i)).trans hLin
  have h3 := (Complex.re_le_norm (∑ a ∈ reps, Rem a)).trans hRemSum
  have hsum : (∑ i, Lv i).re + ((1 / 2 : ℂ) * ∑ i, ∑ j,
      (if i = j then 0 else dslope (G i j) (ℓ i) (ℓ j))).re + (∑ a ∈ reps, Rem a).re ≤
      -(cB / 8 * S) := by linarith
  have := mul_le_mul_of_nonneg_left hsum hr0.le
  linarith

end LTFixedRank
