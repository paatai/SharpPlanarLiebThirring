import LTSmallExp.Trace.Gaussian
import LTFixedRank.Bessel.FreeKernel.TranslatesPosDef

/-!
# Isolation of separated points

Blueprint `docs/blueprint/trace.md`, §4.3–4.4; this replaces the Fourier isolation of the paper
(lines 503–508: "the latter multiplier isolates rows of separation `≥ 1/u`").

* `besselPInt_isolation`: `Σ v_i v_j besselP(|y_i - y_j|) ≥ c₀ Σ_{i ∈ S} v_i²` for the set `S` of
  points at distance `≥ 1` from all others (`besselP` is the Gram kernel of free-kernel translates;
  local recovery with test functions);
* `stieltjesKernel_isolation`: `Σ v_i v_j s/(s + |y_i - y_j|) ≥ c₂ Σ_{i : δ_i ≥ s} v_i²`.

Proof of the first bound: with `G = G_1` the free kernel and `F = Σ_a v_a G(· - y_a)`,
`‖F‖² = Σ v_a v_b besselP(|y_a - y_b|)/(4π)`. For a bump `φ` with `φ(0) = 1` vanishing off
`B(0, 1/3)` put `ψ = (-Δ + 1)φ` and `Ψ = Σ_{i ∈ S} v_i ψ(· - y_i)`. Since `G * (-Δ + 1)φ = φ`,
`⟨F, ψ(· - y_i)⟩ = Σ_a v_a φ(y_a - y_i) = v_i` for `i ∈ S`, so `⟨F, Ψ⟩ = Σ_S v_i²`; the
translates `ψ(· - y_i)`, `i ∈ S`, have disjoint supports, so `‖Ψ‖² = ‖ψ‖² Σ_S v_i²`, and
Cauchy–Schwarz gives `Σ_S v_i² ≤ ‖ψ‖² ‖F‖²`. The second bound follows from the first and
`besselPInt_quadForm_le` by scaling with `1/s`.
-/

open MeasureTheory Set
open scoped Laplacian

noncomputable section

namespace LTSmallExp.Trace

open LTFixedRank (besselPInt freeKernel)

namespace Isolation

/-- `Δ (f(· - a)) = (Δ f)(· - a)`. -/
lemma laplacian_comp_sub (f : Plane → ℝ) (a x : Plane) :
    Δ (fun z => f (z - a)) x = Δ f (x - a) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_comp_sub]

/-- The Laplacian vanishes where the function vanishes near the point. -/
lemma laplacian_eq_zero_of_eventuallyEq {f : Plane → ℝ} {x : Plane}
    (h : f =ᶠ[nhds x] fun _ => 0) : Δ f x = 0 := by
  have := (InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds
  rw [this, InnerProductSpace.laplacian_const]
  rfl

/-- `∫ (Σ c_a G(· - y_a))² = Σ c_a c_b P(u|y_a - y_b|) / (4π u²)` for any finite index type. -/
lemma integral_sum_sq {ι : Type*} [Fintype ι] (y : ι → Plane) {u : ℝ} (hu : 0 < u)
    (c : ι → ℝ) :
    Integrable (fun x => (∑ a, c a * freeKernel u (x - y a)) ^ 2) ∧
      ∫ x, (∑ a, c a * freeKernel u (x - y a)) ^ 2 =
        (∑ a, ∑ b, c a * c b * besselPInt (u * ‖y a - y b‖)) / (4 * Real.pi * u ^ 2) := by
  have hL := fun a => LTFixedRank.memLp_freeKernel_shift hu (y a)
  have hint : ∀ a b, Integrable fun x =>
      c a * c b * (freeKernel u (x - y a) * freeKernel u (x - y b)) :=
    fun a b => ((hL a).integrable_mul (hL b)).const_mul _
  have e : (fun x => (∑ a, c a * freeKernel u (x - y a)) ^ 2) =
      fun x => ∑ a, ∑ b, c a * c b * (freeKernel u (x - y a) * freeKernel u (x - y b)) := by
    funext x
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [e]
  refine ⟨integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b, ?_⟩
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hint a b, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, LTFixedRank.integral_freeKernel_mul_freeKernel hu]
  ring

lemma two_mul_le_add_div {t : ℝ} (ht : 0 < t) (a b : ℝ) : 2 * (a * b) ≤ t * a ^ 2 + b ^ 2 / t := by
  rw [← sub_nonneg]
  have e : t * a ^ 2 + b ^ 2 / t - 2 * (a * b) = (t * a - b) ^ 2 / t := by
    field_simp; ring
  rw [e]; positivity

end Isolation

open Isolation in
/-- Blueprint 4.3. -/
theorem besselPInt_isolation : ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → Plane) (v : ι → ℝ),
      c₀ * ∑ i ∈ Finset.univ.filter (fun i => ∀ j, j ≠ i → 1 ≤ ‖y i - y j‖), v i ^ 2 ≤
        ∑ i, ∑ j, v i * v j * besselPInt ‖y i - y j‖ := by
  obtain ⟨φ₀, hφ₀, hφ₀0, hφ₀supp⟩ :=
    LTFixedRank.exists_test_bump (0 : Plane) (r := 1 / 3) (by norm_num)
  set ψ₀ : Plane → ℝ := fun z => -(Δ φ₀ z) + 1 ^ 2 * φ₀ z with hψ₀def
  -- `ψ₀ = (-Δ + 1) φ₀` is the real part of a Schwartz function
  set Sψ := -Δ (LTFixedRank.FreeKernel.testSchwartz hφ₀) +
    (((1 : ℝ) ^ 2 : ℝ) : ℂ) • LTFixedRank.FreeKernel.testSchwartz hφ₀
  have hψS : ∀ z, ψ₀ z = (Sψ z).re := fun z => by
    simp only [Sψ, LTFixedRank.FreeKernel.resolvent_testSchwartz, Complex.ofReal_re, ψ₀]
  have hψ₀L2 : Integrable (fun z => ψ₀ z ^ 2) := by
    have h := ((Sψ.memLp 2 volume).re).integrable_sq
    refine h.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [hψS]
    rfl
  have hψ₀supp : ∀ z : Plane, 1 / 3 < ‖z‖ → ψ₀ z = 0 := by
    intro z hz
    have hev : φ₀ =ᶠ[nhds z] fun _ => 0 := by
      have hopen : IsOpen {x : Plane | 1 / 3 < ‖x‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hz] with x hx
      exact hφ₀supp x (by rw [dist_zero_right]; exact le_of_lt hx)
    simp only [ψ₀, laplacian_eq_zero_of_eventuallyEq hev, hev.eq_of_nhds]
    simp
  set K := ∫ z, ψ₀ z ^ 2 with hKdef
  have hK : 0 ≤ K := integral_nonneg fun z => sq_nonneg _
  refine ⟨4 * Real.pi / (K + 1), by positivity, ?_⟩
  intro ι _ _ y v
  set S := Finset.univ.filter (fun i => ∀ j, j ≠ i → 1 ≤ ‖y i - y j‖) with hSdef
  set A := ∑ i ∈ S, v i ^ 2 with hAdef
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg _
  set F : Plane → ℝ := fun x => ∑ a, v a * freeKernel 1 (x - y a) with hFdef
  set Ψ : Plane → ℝ := fun x => ∑ i ∈ S, v i * ψ₀ (x - y i) with hΨdef
  obtain ⟨hFint, hFval⟩ := integral_sum_sq y one_pos v
  -- translated bumps
  have hφ : ∀ i, (fun x => φ₀ (x - y i)) ∈ LTFixedRank.testFunctions := by
    intro i
    refine ⟨hφ₀.1.comp (contDiff_id.sub contDiff_const), ?_⟩
    refine HasCompactSupport.intro (isCompact_closedBall (y i) (1 / 3)) fun x hx => ?_
    refine hφ₀supp _ ?_
    rw [Metric.mem_closedBall, not_le] at hx
    rw [dist_zero_right, ← dist_eq_norm]
    exact hx.le
  have hpair : ∀ i a, Integrable (fun x => freeKernel 1 (x - y a) * ψ₀ (x - y i)) ∧
      ∫ x, freeKernel 1 (x - y a) * ψ₀ (x - y i) = φ₀ (y a - y i) := by
    intro i a
    have h := LTFixedRank.freeKernel_resolvent_pair one_pos (hφ i) (y a)
    simp only [laplacian_comp_sub] at h
    exact h
  have hδ : ∀ i ∈ S, ∀ a, φ₀ (y a - y i) = if a = i then 1 else 0 := by
    intro i hi a
    split_ifs with h
    · rw [h, sub_self, hφ₀0]
    · refine hφ₀supp _ ?_
      have hi' := (Finset.mem_filter.1 hi).2 a h
      rw [dist_zero_right, norm_sub_rev]
      linarith
  -- `⟨F, Ψ⟩ = A`
  have hFΨe : ∀ x, F x * Ψ x =
      ∑ a, ∑ i ∈ S, v a * v i * (freeKernel 1 (x - y a) * ψ₀ (x - y i)) := by
    intro x
    simp only [F, Ψ, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
  have hFΨint : Integrable (fun x => F x * Ψ x) := by
    simp_rw [hFΨe]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ =>
      (hpair i a).1.const_mul _
  have hFΨ : ∫ x, F x * Ψ x = A := by
    simp_rw [hFΨe]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ =>
      (hpair i a).1.const_mul _]
    simp_rw [fun a => integral_finsetSum S fun i _ => (hpair i a).1.const_mul (v a * v i),
      integral_const_mul, fun a i => (hpair i a).2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp_rw [hδ i hi]
    simp [sq]
  -- `‖Ψ‖² = K A`
  have hdisj : ∀ x, ∀ i ∈ S, ∀ j ∈ S, j ≠ i → ψ₀ (x - y i) * ψ₀ (x - y j) = 0 := by
    intro x i hi j hj hji
    by_contra hne
    have h1 : ‖x - y i‖ ≤ 1 / 3 := by
      by_contra h; exact hne (by rw [hψ₀supp _ (not_le.1 h), zero_mul])
    have h2 : ‖x - y j‖ ≤ 1 / 3 := by
      by_contra h; exact hne (by rw [hψ₀supp _ (not_le.1 h), mul_zero])
    have h3 := (Finset.mem_filter.1 hi).2 j hji
    have h4 : ‖y i - y j‖ ≤ ‖x - y i‖ + ‖x - y j‖ := by
      calc ‖y i - y j‖ = ‖(x - y j) - (x - y i)‖ := by congr 1; abel
        _ ≤ ‖x - y j‖ + ‖x - y i‖ := norm_sub_le _ _
        _ = ‖x - y i‖ + ‖x - y j‖ := add_comm _ _
    linarith
  have hΨsq : ∀ x, Ψ x ^ 2 = ∑ i ∈ S, v i ^ 2 * ψ₀ (x - y i) ^ 2 := by
    intro x
    simp only [Ψ, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single i]
    · ring
    · intro j hj hji
      have := hdisj x i hi j hj hji
      calc v i * ψ₀ (x - y i) * (v j * ψ₀ (x - y j))
          = v i * v j * (ψ₀ (x - y i) * ψ₀ (x - y j)) := by ring
        _ = 0 := by rw [this, mul_zero]
    · intro h; exact absurd hi h
  have hψi : ∀ i, Integrable (fun x => v i ^ 2 * ψ₀ (x - y i) ^ 2) := fun i =>
    (hψ₀L2.comp_sub_right (y i)).const_mul _
  have hΨint : Integrable (fun x => Ψ x ^ 2) := by
    simp_rw [hΨsq]
    exact integrable_finsetSum _ fun i _ => hψi i
  have hΨval : ∫ x, Ψ x ^ 2 = K * A := by
    simp_rw [hΨsq]
    rw [integral_finsetSum _ fun i _ => hψi i, hAdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_sub_right_eq_self (fun x => ψ₀ x ^ 2) (y i)]
    ring
  -- Cauchy–Schwarz in the form `2⟨F, Ψ⟩ ≤ t‖F‖² + ‖Ψ‖²/t`, `t = K + 1`
  have hK1 : 0 < K + 1 := by linarith
  have hFint' : Integrable (fun x => F x ^ 2) := hFint
  have hCS : 2 * A ≤ (K + 1) * (∫ x, F x ^ 2) + K * A / (K + 1) := by
    have h1 : Integrable (fun x => (K + 1) * F x ^ 2) := hFint'.const_mul (K + 1)
    have h2 : Integrable (fun x => Ψ x ^ 2 / (K + 1)) := hΨint.div_const (K + 1)
    have h12 : Integrable (fun x => (K + 1) * F x ^ 2 + Ψ x ^ 2 / (K + 1)) := h1.add h2
    have hmono := integral_mono (hFΨint.const_mul 2) h12
      (fun x => two_mul_le_add_div hK1 (F x) (Ψ x))
    rw [integral_const_mul, hFΨ, integral_add h1 h2, integral_const_mul, integral_div,
      hΨval] at hmono
    exact hmono
  have hKA : K * A / (K + 1) ≤ A := by
    rw [div_le_iff₀ hK1]; nlinarith
  have hAF : A ≤ (K + 1) * ∫ x, F x ^ 2 := by linarith
  have hF2 : ∫ x, F x ^ 2 =
      (∑ i, ∑ j, v i * v j * besselPInt ‖y i - y j‖) / (4 * Real.pi) := by
    rw [hFval]
    simp only [one_mul, one_pow, mul_one]
  rw [hF2] at hAF
  have hπ : 0 < 4 * Real.pi := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hK1]
  calc 4 * Real.pi * A ≤ 4 * Real.pi * ((K + 1) *
        ((∑ i, ∑ j, v i * v j * besselPInt ‖y i - y j‖) / (4 * Real.pi))) :=
        mul_le_mul_of_nonneg_left hAF hπ.le
    _ = (∑ i, ∑ j, v i * v j * besselPInt ‖y i - y j‖) * (K + 1) := by
        field_simp

/-- Blueprint 4.4: `(s/(s + |y_i - y_j|))_{ij} ⪰ c₂ diag(1_{δ_i ≥ s})`. -/
theorem stieltjesKernel_isolation : ∃ c₂ : ℝ, 0 < c₂ ∧
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → Plane) (s : ℝ), 0 < s → ∀ v : ι → ℝ,
      c₂ * ∑ i ∈ Finset.univ.filter (fun i => ∀ j, j ≠ i → s ≤ ‖y i - y j‖), v i ^ 2 ≤
        ∑ i, ∑ j, v i * v j * (s / (s + ‖y i - y j‖)) := by
  obtain ⟨c₁, hc₁, h₁⟩ := besselPInt_quadForm_le
  obtain ⟨c₀, hc₀, h₀⟩ := besselPInt_isolation
  refine ⟨c₁ * c₀, mul_pos hc₁ hc₀, ?_⟩
  intro ι _ _ y s hs v
  set p : ι → Plane := fun i => s⁻¹ • y i with hpdef
  have hp : ∀ i j, ‖p i - p j‖ = s⁻¹ * ‖y i - y j‖ := by
    intro i j
    simp only [p, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)]
  have hfilter : Finset.univ.filter (fun i => ∀ j, j ≠ i → s ≤ ‖y i - y j‖) =
      Finset.univ.filter (fun i => ∀ j, j ≠ i → 1 ≤ ‖p i - p j‖) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp, le_inv_mul_iff₀ hs, mul_one]
  have hkernel : ∀ i j, v i * v j * (s / (s + ‖y i - y j‖)) = v i * v j / (1 + ‖p i - p j‖) := by
    intro i j
    have hd := norm_nonneg (y i - y j)
    rw [hp]
    field_simp
  rw [hfilter, mul_assoc]
  simp_rw [hkernel]
  calc c₁ * (c₀ * ∑ i ∈ Finset.univ.filter (fun i => ∀ j, j ≠ i → 1 ≤ ‖p i - p j‖), v i ^ 2)
      ≤ c₁ * ∑ i, ∑ j, v i * v j * besselPInt ‖p i - p j‖ :=
        mul_le_mul_of_nonneg_left (h₀ p v) hc₁.le
    _ ≤ ∑ i, ∑ j, v i * v j / (1 + ‖p i - p j‖) := h₁ p v

end LTSmallExp.Trace
