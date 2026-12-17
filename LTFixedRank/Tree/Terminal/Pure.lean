import LTFixedRank.Tree.Terminal.Sites
import LTFixedRank.Tree.Terminal.DividedDiff

/-!
# The pure quadratic term (paper §6.4)

For a pair `i ≠ j`, the pure quadratic residue is `r` times the divided difference at `ℓ_i, ℓ_j`
of `G = e^{rz} c_ij² / (α_i α_j)`. On the real interval between the two logs `G > 0` and
`(log G)' = r + 2 c'/c - α_i'/α_i - α_j'/α_j ≤ -1`, because `-c'/c ≥ (3/4) P/((9/8) K) ≥ (2/3) d̂`;
hence the divided difference is at most `-c_B G(min) ≤ -(c_B/2) K(e^{ℓ_i} D_ij)²`
(`pure_pair_le`).
-/

open Complex Set Metric Filter
open scoped Topology

noncomputable section

namespace LTFixedRank

private lemma real_of_im_eq_zero {w : ℂ} (h : w.im = 0) : w = (w.re : ℂ) := by
  apply Complex.ext <;> simp [h]

/-- The real arithmetic of `(log G)' ≤ -1`. -/
private lemma log_deriv_le_neg_one {r ε a a' k p x D ai aj ai' aj' y₁ : ℝ} (hy₁ : 0 < y₁)
    (hr : r ≤ 1) (hε : ε ≤ 1 / 8) (hk : 0 < k) (ha : a ≤ (1 + ε) * k) (ha0 : 0 < a)
    (ha' : a' ≤ -(3 / 4) * p) (hp : x * k ≤ p) (hx : D ≤ x) (hD : (3 / 4) * (2 + 6 / y₁) ≤ D)
    (hai : 7 / 8 ≤ ai) (haj : 7 / 8 ≤ aj) (hai' : -(2 / y₁) ≤ ai') (haj' : -(2 / y₁) ≤ aj') :
    r + 2 * (a' / a) - ai' / ai - aj' / aj ≤ -1 := by
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have h1 : 2 * (a' / a) ≤ -(4 / 3) * D := by
    rw [mul_div_assoc', div_le_iff₀ ha0]
    have hxk : D * k ≤ x * k := mul_le_mul_of_nonneg_right hx hk.le
    have hak : a ≤ 9 / 8 * k := by nlinarith
    have hDa : D * a ≤ D * (9 / 8 * k) := mul_le_mul_of_nonneg_left hak hD0.le
    nlinarith
  have h2 : -(ai' / ai) ≤ 3 / y₁ := by
    rw [neg_div', div_le_div_iff₀ (by linarith) hy₁]
    have : -ai' ≤ 2 / y₁ := by linarith
    have h3 : (2 / y₁) * y₁ = 2 := by field_simp
    nlinarith
  have h3 : -(aj' / aj) ≤ 3 / y₁ := by
    rw [neg_div', div_le_div_iff₀ (by linarith) hy₁]
    have : -aj' ≤ 2 / y₁ := by linarith
    have h3 : (2 / y₁) * y₁ = 2 := by field_simp
    nlinarith
  have h6 : 6 / y₁ = 2 * (3 / y₁) := by ring
  have h4 : (4 / 3) * D ≥ 2 + 2 * (3 / y₁) := by rw [← h6]; linarith
  linarith

/-- The logarithmic derivative of `G = e^{rz} c² / (a b)`. -/
private lemma hasDerivAt_G {r : ℝ} {c a b : ℂ → ℂ} {z c' a' b' : ℂ} (hc : HasDerivAt c c' z)
    (ha : HasDerivAt a a' z) (hb : HasDerivAt b b' z) (hc0 : c z ≠ 0) (ha0 : a z ≠ 0)
    (hb0 : b z ≠ 0) :
    HasDerivAt (fun w => Complex.exp (r * w) * c w ^ 2 / (a w * b w))
      (Complex.exp (r * z) * c z ^ 2 / (a z * b z) *
        (r + 2 * (c' / c z) - a' / a z - b' / b z)) z := by
  have he : HasDerivAt (fun w : ℂ => Complex.exp (r * w)) (Complex.exp (r * z) * r) z := by
    simpa using ((hasDerivAt_id z).const_mul (r : ℂ)).cexp
  have h := (he.mul (hc.pow 2)).div (ha.mul hb) (mul_ne_zero ha0 hb0)
  convert h using 1
  norm_num
  field_simp
  ring

/-- **The pure quadratic term of one pair.** -/
theorem pure_pair_le {B β C : ℝ} (hB : 0 < B) (hβ : 0 < β) (hβ1 : β ≤ 1) (hC : 1 ≤ C) :
    ∃ ε₁ > 0, ∃ d₁ : ℝ, ∀ (ε r D : ℝ) (fi fj c : ℂ → ℂ) (ℓi ℓj : ℝ)
      (hsi : SiteHyp B β C ε fi ℓi) (hsj : SiteHyp B β C ε fj ℓj),
      0 < ε → ε ≤ ε₁ → 0 < r → r ≤ 1 → d₁ ≤ D →
      DifferentiableOn ℂ c (termStrip B β) → (∀ z ∈ termStrip B β, ‖c z‖ ≤ C) →
      (∀ t : ℝ, (t : ℂ) ∈ termStrip B β → (c t).im = 0) →
      (∀ t : ℝ, (t : ℂ) ∈ termStrip B β →
        ‖c t - besselK0 (Real.exp t * D)‖ ≤ ε * besselK0 (Real.exp t * D)) →
      (dslope (fun z => Complex.exp (r * z) * c z ^ 2 / (hsi.alpha z * hsj.alpha z)) ℓi ℓj).re ≤
        -(ddConst B / 2 * besselK0 (Real.exp ℓi * D) ^ 2) := by
  obtain ⟨C₆, hC₆, hder⟩ := norm_deriv_mixed_add_le hB.le hβ hβ1 (by linarith : (0 : ℝ) ≤ C)
  set y₁ := min (β / 4) (1 / (8 * C))
  have hy₁ : 0 < y₁ := lt_min (by positivity) (by positivity)
  set ε₁ := min (1 / 8) ((1 / (4 * C₆)) ^ 2)
  have hε₁ : 0 < ε₁ := lt_min (by norm_num) (by positivity)
  refine ⟨ε₁, hε₁, max 6 ((3 / 4) * (2 + 6 / y₁)), ?_⟩
  intro ε r D fi fj c ℓi ℓj hsi hsj hε hεε r0 r1 hD hc hcC hcr hcK
  have hε8 : ε ≤ 1 / 8 := hεε.trans (min_le_left _ _)
  have hε4 : ε ≤ 1 / 4 := by linarith
  have hD6 : 6 ≤ D := (le_max_left _ _).trans hD
  have hDd : (3 / 4) * (2 + 6 / y₁) ≤ D := (le_max_right _ _).trans hD
  have hD0 : 0 < D := by linarith
  have hCε : C₆ * ε ^ (1 / 2 : ℝ) ≤ 1 / 4 := by
    have h1 : ε ≤ (1 / (4 * C₆)) ^ 2 := hεε.trans (min_le_right _ _)
    have h2 : ε ^ (1 / 2 : ℝ) ≤ 1 / (4 * C₆) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity)]; exact h1
    calc C₆ * ε ^ (1 / 2 : ℝ) ≤ C₆ * (1 / (4 * C₆)) := by gcongr
      _ = 1 / 4 := by field_simp
  set G : ℂ → ℂ := fun z => Complex.exp (r * z) * c z ^ 2 / (hsi.alpha z * hsj.alpha z)
  have hstrip : ∀ t : ℝ, 0 ≤ t → t ≤ B → (t : ℂ) ∈ termStrip B β := fun t h0 h1 =>
    ⟨by simp; linarith, by simp; linarith, by simpa using hβ⟩
  have hthin : ∀ t : ℝ, 0 ≤ t → t ≤ B → (t : ℂ) ∈ thinStrip B β y₁ := fun t h0 h1 =>
    ⟨by simp; linarith, by simp; linarith, by simp; exact hy₁.le⟩
  -- facts about `α` on the real axis
  have hα : ∀ {f : ℂ → ℂ} {ℓ : ℝ} (s : SiteHyp B β C ε f ℓ) (t : ℝ), 0 ≤ t → t ≤ B →
      s.alpha t = ((s.alpha t).re : ℂ) ∧ 7 / 8 ≤ (s.alpha t).re ∧ (s.alpha t).re ≤ 9 / 8 ∧
      s.alpha t ≠ 0 ∧ -(2 / y₁) ≤ (deriv s.alpha t).re := by
    intro f ℓ s t h0 h1
    have h := s.norm_alpha_sub_one_real hβ (hstrip t h0 h1)
    have hre := (abs_re_le_norm (s.alpha t - 1)).trans h
    simp only [sub_re, one_re] at hre
    rw [abs_le] at hre
    have hne : s.alpha t ≠ 0 := by
      intro h0'; have := s.norm_alpha_ge hβ (by linarith) hε4 (hthin t h0 h1)
      rw [h0'] at this; simp at this; linarith
    have hd : ‖deriv s.alpha t‖ ≤ 2 / y₁ :=
      s.norm_deriv_alpha_le hβ (by linarith) hε4 (by linarith) (by linarith) (t := t)
    have hd' : -‖deriv s.alpha t‖ ≤ (deriv s.alpha t).re := by
      have := abs_re_le_norm (deriv s.alpha t)
      have := neg_abs_le (deriv s.alpha t).re
      linarith
    exact ⟨real_of_im_eq_zero (s.alpha_real hβ (hstrip t h0 h1)), by linarith, by linarith, hne,
      by linarith⟩
  -- facts about `c` on the real axis
  have hcr' : ∀ t : ℝ, 0 ≤ t → t ≤ B → c t = ((c t).re : ℂ) ∧
      (1 - ε) * besselK0 (Real.exp t * D) ≤ (c t).re ∧
      (c t).re ≤ (1 + ε) * besselK0 (Real.exp t * D) ∧ 0 < (c t).re := by
    intro t h0 h1
    have hre := real_of_im_eq_zero (hcr t (hstrip t h0 h1))
    have h := hcK t (hstrip t h0 h1)
    rw [hre, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le] at h
    have hK : 0 < besselK0 (Real.exp t * D) := besselK0_pos (by positivity)
    have hεK : ε * besselK0 (Real.exp t * D) ≤ 1 / 8 * besselK0 (Real.exp t * D) :=
      mul_le_mul_of_nonneg_right hε8 hK.le
    exact ⟨hre, by linarith [h.1], by linarith [h.2], by linarith [h.1]⟩
  have hGd : ∀ t : ℝ, 0 ≤ t → t ≤ B → HasDerivAt G (G t * (r + 2 * (deriv c t / c t) -
      deriv hsi.alpha t / hsi.alpha t - deriv hsj.alpha t / hsj.alpha t)) (t : ℂ) := by
    intro t h0 h1
    have hmem := (isOpen_termStrip B β).mem_nhds (hstrip t h0 h1)
    obtain ⟨-, -, -, hi0, -⟩ := hα hsi t h0 h1
    obtain ⟨-, -, -, hj0, -⟩ := hα hsj t h0 h1
    obtain ⟨hcre, -, -, hcpos⟩ := hcr' t h0 h1
    have hc0 : c t ≠ 0 := by
      rw [hcre]; exact_mod_cast hcpos.ne'
    exact hasDerivAt_G (hc.differentiableAt hmem).hasDerivAt
      ((hsi.alpha_an hβ).differentiableAt hmem).hasDerivAt
      ((hsj.alpha_an hβ).differentiableAt hmem).hasDerivAt hc0 hi0 hj0
  set F : ℝ → ℝ := fun t => (G t).re
  set F' : ℝ → ℝ := fun t => (deriv G t).re
  have hFd : ∀ t ∈ Icc (0 : ℝ) B, HasDerivAt F (F' t) t := fun t ht =>
    ((hGd t ht.1 ht.2).differentiableAt.hasDerivAt).real_of_complex
  have hGreal : ∀ t : ℝ, 0 ≤ t → t ≤ B → G t = (F t : ℂ) ∧
      F t = Real.exp (r * t) * (c t).re ^ 2 / ((hsi.alpha t).re * (hsj.alpha t).re) := by
    intro t h0 h1
    obtain ⟨hci, -, -, -⟩ := hcr' t h0 h1
    obtain ⟨hai, -, -, -, -⟩ := hα hsi t h0 h1
    obtain ⟨haj, -, -, -, -⟩ := hα hsj t h0 h1
    have e : G t = ((Real.exp (r * t) * (c t).re ^ 2 / ((hsi.alpha t).re * (hsj.alpha t).re) :
        ℝ) : ℂ) := by
      simp only [G]
      rw [hci, hai, haj]
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp,
        Complex.ofReal_re]
    refine ⟨?_, ?_⟩
    · show G t = ((G t).re : ℂ)
      rw [e, ofReal_re]
    · show (G t).re = _
      rw [e, ofReal_re]
  have hFpos : ∀ t ∈ Icc (0 : ℝ) B, 0 < F t := by
    intro t ht
    obtain ⟨-, hF⟩ := hGreal t ht.1 ht.2
    obtain ⟨-, -, -, hcpos⟩ := hcr' t ht.1 ht.2
    obtain ⟨-, hai, -, -, -⟩ := hα hsi t ht.1 ht.2
    obtain ⟨-, haj, -, -, -⟩ := hα hsj t ht.1 ht.2
    rw [hF]
    have : 0 < (hsi.alpha t).re := by linarith
    have : 0 < (hsj.alpha t).re := by linarith
    positivity
  have hFdec : ∀ t ∈ Icc (0 : ℝ) B, F' t ≤ -1 * F t := by
    intro t ht
    obtain ⟨h0, h1⟩ := ht
    obtain ⟨hGr, -⟩ := hGreal t h0 h1
    obtain ⟨hci, hlo, hhi, hcpos⟩ := hcr' t h0 h1
    obtain ⟨hai, hai78, -, -, hai'⟩ := hα hsi t h0 h1
    obtain ⟨haj, haj78, -, -, haj'⟩ := hα hsj t h0 h1
    set x := Real.exp t * D
    have hx : D ≤ x := le_mul_of_one_le_left hD0.le (Real.one_le_exp h0)
    have hK : 0 < besselK0 x := besselK0_pos (by positivity)
    have hP := mul_besselK0_le_besselP (by positivity : 0 < x)
    have hPpos : 0 < besselP x := besselP_pos (by positivity)
    have hc'P := hder D ε c hD6 hε (by linarith) hc hcC hcK t (by linarith) (by linarith)
    have hrec : (deriv c t).re ≤ -(3 / 4) * besselP x := by
      have h1 := re_le_norm (deriv c t + besselP x)
      simp only [add_re, ofReal_re] at h1
      have h2 : C₆ * ε ^ (1 / 2 : ℝ) * besselP x ≤ 1 / 4 * besselP x :=
        mul_le_mul_of_nonneg_right hCε hPpos.le
      linarith
    have hstep := log_deriv_le_neg_one hy₁ r1 hε8 hK hhi hcpos hrec hP hx hDd hai78 haj78
      hai' haj'
    have hF't : F' t = F t * (r + 2 * ((deriv c t).re / (c t).re) -
        (deriv hsi.alpha t).re / (hsi.alpha t).re - (deriv hsj.alpha t).re / (hsj.alpha t).re) := by
      simp only [F']
      rw [(hGd t h0 h1).deriv, hGr]
      rw [hci, hai, haj]
      simp only [ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero, sub_re, add_re,
        div_ofReal_re]
      simp
    rw [hF't]
    have hFt := hFpos t ⟨h0, h1⟩
    nlinarith
  have hmin : ∀ m : ℝ, 0 ≤ m → m ≤ B → m ≤ ℓi →
      besselK0 (Real.exp ℓi * D) ^ 2 / 2 ≤ F m := by
    intro m h0 h1 hm
    obtain ⟨-, hF⟩ := hGreal m h0 h1
    obtain ⟨-, hlo, -, -⟩ := hcr' m h0 h1
    obtain ⟨-, hai, hai9, -, -⟩ := hα hsi m h0 h1
    obtain ⟨-, haj, haj9, -, -⟩ := hα hsj m h0 h1
    have hKm : besselK0 (Real.exp ℓi * D) ≤ besselK0 (Real.exp m * D) :=
      besselK0_antitoneOn (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity))
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hm) hD0.le)
    have hK0 := besselK0_nonneg (Real.exp ℓi * D)
    rw [hF]
    have hexp : 1 ≤ Real.exp (r * m) := Real.one_le_exp (by positivity)
    have hc7 : (7 / 8) * besselK0 (Real.exp m * D) ≤ (c m).re :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) (besselK0_nonneg _)) hlo
    have hpos : 0 < (hsi.alpha m).re * (hsj.alpha m).re := by
      have : 0 < (hsi.alpha m).re := by linarith
      have : 0 < (hsj.alpha m).re := by linarith
      positivity
    rw [le_div_iff₀ hpos]
    have hden : (hsi.alpha m).re * (hsj.alpha m).re ≤ 81 / 64 := by nlinarith
    have hc7' : ((7 / 8) * besselK0 (Real.exp m * D)) ^ 2 ≤ (c m).re ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by norm_num) (besselK0_nonneg _)) hc7 2
    have hKK : besselK0 (Real.exp ℓi * D) ^ 2 ≤ besselK0 (Real.exp m * D) ^ 2 :=
      pow_le_pow_left₀ hK0 hKm 2
    calc besselK0 (Real.exp ℓi * D) ^ 2 / 2 * ((hsi.alpha m).re * (hsj.alpha m).re)
        ≤ besselK0 (Real.exp ℓi * D) ^ 2 / 2 * (81 / 64) := by gcongr
      _ ≤ ((7 / 8) * besselK0 (Real.exp m * D)) ^ 2 := by nlinarith
      _ ≤ (c m).re ^ 2 := hc7'
      _ ≤ Real.exp (r * m) * (c m).re ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hexp
  have hℓi := hsi.ell_mem
  have hℓj := hsj.ell_mem
  have hcB := ddConst_pos hB
  have hcB1 := ddConst_le_one hB
  rcases lt_trichotomy ℓi ℓj with hlt | heq | hgt
  · rw [dslope_of_ne _ (by exact_mod_cast (ne_of_gt hlt) : (ℓj : ℂ) ≠ ℓi), slope_def_field]
    have hsub : ∀ t ∈ Icc ℓi ℓj, t ∈ Icc (0 : ℝ) B := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hdd := divided_diff_le (B := B) (κ := 1) hlt (by linarith) le_rfl
      (fun t ht => hFd t (hsub t ht)) (fun t ht => hFpos t (hsub t ht))
      (fun t ht => hFdec t (hsub t ht))
    obtain ⟨hGi, -⟩ := hGreal ℓi hℓi.1 hℓi.2
    obtain ⟨hGj, -⟩ := hGreal ℓj hℓj.1 hℓj.2
    have e : (G ℓj - G ℓi) / ((ℓj : ℂ) - ℓi) = (((F ℓj - F ℓi) / (ℓj - ℓi) : ℝ) : ℂ) := by
      rw [hGi, hGj]; push_cast; rfl
    rw [e, ofReal_re]
    have := hmin ℓi hℓi.1 hℓi.2 le_rfl
    have hF0 := hFpos ℓi ⟨hℓi.1, hℓi.2⟩
    nlinarith
  · subst heq
    rw [dslope_same]
    have h := hFdec ℓi ⟨hℓi.1, hℓi.2⟩
    have := hmin ℓi hℓi.1 hℓi.2 le_rfl
    have hF0 := hFpos ℓi ⟨hℓi.1, hℓi.2⟩
    show F' ℓi ≤ _
    nlinarith
  · rw [dslope_of_ne _ (by exact_mod_cast (ne_of_lt hgt) : (ℓj : ℂ) ≠ ℓi), slope_def_field]
    have hsub : ∀ t ∈ Icc ℓj ℓi, t ∈ Icc (0 : ℝ) B := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hdd := divided_diff_le (B := B) (κ := 1) hgt (by linarith) le_rfl
      (fun t ht => hFd t (hsub t ht)) (fun t ht => hFpos t (hsub t ht))
      (fun t ht => hFdec t (hsub t ht))
    obtain ⟨hGi, -⟩ := hGreal ℓi hℓi.1 hℓi.2
    obtain ⟨hGj, -⟩ := hGreal ℓj hℓj.1 hℓj.2
    have e : (G ℓj - G ℓi) / ((ℓj : ℂ) - ℓi) = (((F ℓi - F ℓj) / (ℓi - ℓj) : ℝ) : ℂ) := by
      rw [hGi, hGj]; push_cast
      rw [← neg_sub (F ℓi : ℂ), ← neg_sub (ℓi : ℂ), neg_div_neg_eq]
    rw [e, ofReal_re]
    have := hmin ℓj hℓj.1 hℓj.2 hgt.le
    have hF0 := hFpos ℓj ⟨hℓj.1, hℓj.2⟩
    nlinarith

end LTFixedRank
