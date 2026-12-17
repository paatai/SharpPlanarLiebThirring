import LTSmallExp.Local.Matrix.Deletion.Disk
import LTSmallExp.Local.Matrix.Deletion.Scales
import LTSmallExp.Local.Matrix.Iteration.Defs
import LTSmallExp.Selection.Packing

/-!
# Deletion with a low frequency subspace, stronger form (paper, lines 789–790)

`deletion_lowFreq_strong_main` proves `Iteration.deletion_lowFreq_strong`: if
`e^{.90T} ≤ R ≤ e^T`, `u ≤ e^{T/1000}`, `B ≥ 0` is supported on `J(u)` and `A - B ≤ -e^{-T/50}` on
a space `W` of zero sums supported on `J(u)`, then for `J(R) ⊆ J ⊆ J(2R)`
`Σ_J p_i^r + E_J ≤ (|J| - dim W) k₀^r + Π + ∫_{k₀}^1 ξ_J d(k^r) + η`.

Proof. If `W = 0` this is (extra), (drop) and `Π ≥ 0` (`extra_le_of_drop`). Otherwise some site
lies within `u` of `c`, so the exterior potential is `≤ e^{-2/g}` on `D = B(c, R/4)`
(`indicator_compl_le_ball`), and the charges of `W` live on sites within `u ≤ R/32` of `c`. By
`abs_field_sub_le` the exterior field oscillates on these sites by at most
`e^{-1/g}(√K ρ + C u) ‖w‖_D + C u ρ^{-2} ‖ψ‖_D`; no angular condition is needed since
`u ρ^{-2} ≤ e^{-1.79 T}` is small against `λ = e^{-T/50}` (`lowFreq_of_disk`). The deletion at a
fixed coupling (`extra_le_of_lowFreq`) applies with `V = W`, (point)(iii) in the deterministic form
`Point.form_le_static_of` (error `256 g d (1 + |J|/c_sep)`), and its price
`O(g^{-1} e^{3T} e^{-2 min(1,b)/g} + g^{-1} e^{-T})` is `≤ η` for small `g`.
-/

open MeasureTheory Metric Filter Topology Set
open scoped RealInnerProductSpace ENNReal Real

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L1 L2 bsMul negCount)
open LTFixedRank.Exps (r)

namespace Deletion

open Point Matrix

variable {m : ℕ} {g ν b csep : ℝ} {n : ℕ} {Cs : (Plane → ℝ) → ℝ} {lam ε : ℝ} {Z : Plane → ℝ}
  {x : Fin m → Plane}

/-- **No low frequency space**: (extra), (drop) and the split of `∫_0^1 ξ_J d(k^r)` at `k₀`. -/
theorem extra_le_of_drop (hg : 0 < g) (H : Hyp g ν b csep n Cs lam ε Z m x) (J : Finset (Fin m))
    {c : Plane} (hJy : ∀ i ∈ J, dist (x i) c ≤ Real.exp (2 * Scales.T g)) {e : ℝ}
    (hdrop : Cs Z - Cs (Z - ∑ i ∈ J, coreAt g b Z x i) ≤ dkr (r g) (dropPen g b Z x J 0) 0 1 + e)
    {k₀ : ℝ} (hk₀ : 0 < k₀) (hk₀1 : k₀ ≤ 1) :
    ∑ i ∈ J, poleAt g b Z x i ^ r g + extraErr g b Z x J ≤
      (J.card : ℝ) * k₀ ^ r g + dkr (r g) (dropPen g b Z x J 0) k₀ 1 + e := by
  have hext : Extra g b Cs Z x J := H.extra J c hJy
  have h := dkr_dropPen_zero_le (b := b) (x := x) (J := J) hg H.local_problem.admissible hk₀ hk₀1
  unfold Extra at hext
  linarith

/-- Packing: sites within `ρ` of `c` number at most `(2ρ/c_sep + 1)²`. -/
theorem card_le_of_dist_le (H : Disks.LocalCores g ν b csep Z m x) (hcsep : 0 < csep)
    {J : Finset (Fin m)} {c : Plane} {ρ : ℝ} (hJ : ∀ i ∈ J, dist (x i) c ≤ ρ) :
    (J.card : ℝ) ≤ (2 * ρ / csep + 1) ^ 2 :=
  Selection.card_le_of_separated J x c hcsep hJ fun i _ j _ hij => H.sep i j hij

theorem exp_mul_exp_le {a b c : ℝ} (h : a + b ≤ c) : Real.exp a * Real.exp b ≤ Real.exp c := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 h

theorem exp_sq (t : ℝ) : Real.exp t ^ 2 = Real.exp (2 * t) := by
  rw [sq, ← Real.exp_add]
  ring_nf

/-- Packing at a scale `ρ ≤ a e^S`: at most `(2a/c_sep + 1)² e^{2S}` sites within `ρ` of `c`. -/
theorem card_le_exp (H : Disks.LocalCores g ν b csep Z m x) (hcsep : 0 < csep)
    {J : Finset (Fin m)} {c : Plane} {ρ a S : ℝ} (hS : 0 ≤ S) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ a * Real.exp S) (hJ : ∀ i ∈ J, dist (x i) c ≤ ρ) :
    (J.card : ℝ) ≤ (2 * a / csep + 1) ^ 2 * Real.exp (2 * S) := by
  have h := card_le_of_dist_le H hcsep hJ
  have h1 : 2 * ρ / csep + 1 ≤ (2 * a / csep + 1) * Real.exp S := by
    have e : 2 * ρ / csep = 2 / csep * ρ := by ring
    have e' : (2 * a / csep + 1) * Real.exp S = 2 / csep * (a * Real.exp S) + Real.exp S := by
      ring
    have h2 : 1 ≤ Real.exp S := Real.one_le_exp hS
    have h3 := mul_le_mul_of_nonneg_left hρ (by positivity : (0 : ℝ) ≤ 2 / csep)
    rw [e, e']
    linarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, exp_sq] at h2
  linarith

section Scalars

theorem alphaC_sq_le {K Cf g b csep : ℝ} (hCf0 : 0 ≤ Cf) (hcsep : 0 ≤ csep)
    (hd1 : Disks.coreRad b g ≤ 1) :
    Drop.alphaC K Cf g b csep ^ 2 ≤
      (√K * (csep / 4) + Cf * √Drop.unitArea) ^ 2 * Real.exp (-(2 / g)) := by
  have hα0 : 0 ≤ Drop.alphaC K Cf g b csep := Drop.alphaC_nonneg hCf0 hcsep
  have h1 : Drop.alphaC K Cf g b csep ≤
      Real.exp (-1 / g) * (√K * (csep / 4) + Cf * √Drop.unitArea) := by
    unfold Drop.alphaC
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have := mul_le_mul_of_nonneg_left hd1 (mul_nonneg hCf0 (Real.sqrt_nonneg Drop.unitArea))
    linarith
  have h2 := pow_le_pow_left₀ hα0 h1 2
  have e : (Real.exp (-1 / g) * (√K * (csep / 4) + Cf * √Drop.unitArea)) ^ 2 =
      (√K * (csep / 4) + Cf * √Drop.unitArea) ^ 2 * Real.exp (-(2 / g)) := by
    rw [mul_pow, exp_sq]
    ring_nf
  linarith

theorem betaC_sq_le {Cf g b csep m₀ : ℝ} (hg : 0 < g) (hm₀b : m₀ ≤ b) :
    Drop.betaC Cf g b csep ^ 2 ≤ (Cf / (csep / 4) ^ 2) ^ 2 * Real.exp (-(2 * m₀ / g)) := by
  have e : Drop.betaC Cf g b csep ^ 2 = (Cf / (csep / 4) ^ 2) ^ 2 * Disks.coreRad b g ^ 2 := by
    unfold Drop.betaC
    ring
  rw [e, Disks.coreRad, exp_sq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
  have h : m₀ / g ≤ b / g := div_le_div_of_nonneg_right hm₀b hg.le
  have e1 : 2 * (-b / g) = -(2 * (b / g)) := by ring
  have e2 : -(2 * m₀ / g) = -(2 * (m₀ / g)) := by ring
  rw [e1, e2]
  linarith

/-- The multipliers of the rule on `S ∪ D` sum to at most `1/2`. -/
theorem theta_le {K Cf g b csep T lam' ρ u N Qα Cθ : ℝ} (hg1 : g ≤ 1) (hCf0 : 0 < Cf)
    (hcsep : 0 < csep) (hd1 : Disks.coreRad b g ≤ 1) (hT0 : 0 ≤ T)
    (hinv : 1 / lam' = Real.exp (1 / 50 * T)) (hρ0 : 0 ≤ ρ) (hρE : ρ ≤ Real.exp T)
    (hu0 : 0 ≤ u) (huE : u ≤ Real.exp T)
    (hN : N ≤ (2 / csep + 1) ^ 2 * Real.exp (2 * (T / 1000)))
    (hQα : Qα = (√K * (csep / 4) + Cf * √Drop.unitArea) ^ 2)
    (hCθ : Cθ = 32 * π * (2 / csep + 1) ^ 2 * (√K + Cf * √Drop.unitArea) ^ 2)
    (hE10 : (64 * π * Qα + 1024 * π * Qα + Cθ) * Real.exp (4 * T) * Real.exp (-(2 / g)) ≤
      1 / 2) :
    Drop.thetaC K Cf g b csep + 1024 * π * Drop.alphaC K Cf g b csep ^ 2 / lam' +
      32 * π * N * (Real.exp (-1 / g) * (√K * ρ + Cf * √Drop.unitArea * u)) ^ 2 / lam' ≤
        1 / 2 := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = Real.exp (4 * T) * Real.exp (-(2 / g)) := ⟨_, rfl⟩
  have hF1 : Real.exp (-(2 / g)) ≤ F := by
    rw [hF]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp (by linarith))
  have hQα0 : 0 ≤ Qα := by rw [hQα]; positivity
  have hα := alphaC_sq_le (K := K) (b := b) hCf0.le hcsep.le hd1
  rw [← hQα] at hα
  have hα0 : 0 ≤ Drop.alphaC K Cf g b csep ^ 2 := sq_nonneg _
  have h1 : Drop.thetaC K Cf g b csep ≤ 64 * π * Qα * F := by
    have e : Drop.thetaC K Cf g b csep = 64 * π * (g * Drop.alphaC K Cf g b csep ^ 2) := by
      unfold Drop.thetaC
      ring
    have h : g * Drop.alphaC K Cf g b csep ^ 2 ≤ 1 * (Qα * Real.exp (-(2 / g))) :=
      mul_le_mul hg1 hα hα0 zero_le_one
    have h' : Qα * Real.exp (-(2 / g)) ≤ Qα * F := mul_le_mul_of_nonneg_left hF1 hQα0
    have hπ : (0 : ℝ) ≤ 64 * π := by positivity
    calc Drop.thetaC K Cf g b csep = 64 * π * (g * Drop.alphaC K Cf g b csep ^ 2) := e
      _ ≤ 64 * π * (Qα * F) := mul_le_mul_of_nonneg_left (by linarith) hπ
      _ = 64 * π * Qα * F := by ring
  have h2 : 1024 * π * Drop.alphaC K Cf g b csep ^ 2 / lam' ≤ 1024 * π * Qα * F := by
    rw [div_eq_mul_one_div, hinv]
    have h3 : Real.exp (-(2 / g)) * Real.exp (1 / 50 * T) ≤ F := by
      rw [hF, mul_comm (Real.exp (4 * T))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
    have h4 : Drop.alphaC K Cf g b csep ^ 2 * Real.exp (1 / 50 * T) ≤
        Qα * Real.exp (-(2 / g)) * Real.exp (1 / 50 * T) :=
      mul_le_mul_of_nonneg_right hα (Real.exp_pos _).le
    have h5 : Qα * Real.exp (-(2 / g)) * Real.exp (1 / 50 * T) ≤ Qα * F := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h3 hQα0
    have hπ : (0 : ℝ) ≤ 1024 * π := by positivity
    calc 1024 * π * Drop.alphaC K Cf g b csep ^ 2 * Real.exp (1 / 50 * T)
        = 1024 * π * (Drop.alphaC K Cf g b csep ^ 2 * Real.exp (1 / 50 * T)) := by ring
      _ ≤ 1024 * π * (Qα * F) := mul_le_mul_of_nonneg_left (h4.trans h5) hπ
      _ = 1024 * π * Qα * F := by ring
  have h3 : 32 * π * N * (Real.exp (-1 / g) * (√K * ρ + Cf * √Drop.unitArea * u)) ^ 2 / lam' ≤
      Cθ * F := by
    have h6 : √K * ρ + Cf * √Drop.unitArea * u ≤ (√K + Cf * √Drop.unitArea) * Real.exp T := by
      have h7 := mul_le_mul_of_nonneg_left hρE (Real.sqrt_nonneg K)
      have h8 := mul_le_mul_of_nonneg_left huE
        (mul_nonneg hCf0.le (Real.sqrt_nonneg Drop.unitArea))
      have e : (√K + Cf * √Drop.unitArea) * Real.exp T =
          √K * Real.exp T + Cf * √Drop.unitArea * Real.exp T := by ring
      linarith
    have h60 : 0 ≤ √K * ρ + Cf * √Drop.unitArea * u := by positivity
    have h7 : (Real.exp (-1 / g) * (√K * ρ + Cf * √Drop.unitArea * u)) ^ 2 ≤
        Real.exp (-(2 / g)) * ((√K + Cf * √Drop.unitArea) ^ 2 * Real.exp (2 * T)) := by
      have e1 : (Real.exp (-1 / g) * (√K * ρ + Cf * √Drop.unitArea * u)) ^ 2 =
          Real.exp (-(2 / g)) * (√K * ρ + Cf * √Drop.unitArea * u) ^ 2 := by
        rw [mul_pow, exp_sq]
        ring_nf
      rw [e1]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have h8 := pow_le_pow_left₀ h60 h6 2
      rwa [mul_pow, exp_sq] at h8
    have h8 : Real.exp (2 * (T / 1000)) * Real.exp (2 * T) * Real.exp (1 / 50 * T) ≤
        Real.exp (4 * T) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have hA : 0 ≤ (Real.exp (-1 / g) * (√K * ρ + Cf * √Drop.unitArea * u)) ^ 2 := sq_nonneg _
    have h9 : N * (Real.exp (-1 / g) * (√K * ρ + Cf * √Drop.unitArea * u)) ^ 2 ≤
        ((2 / csep + 1) ^ 2 * Real.exp (2 * (T / 1000))) *
          (Real.exp (-(2 / g)) * ((√K + Cf * √Drop.unitArea) ^ 2 * Real.exp (2 * T))) :=
      mul_le_mul hN h7 hA (by positivity)
    have hπ : (0 : ℝ) ≤ 32 * π := by positivity
    rw [div_eq_mul_one_div, hinv]
    calc 32 * π * N * (Real.exp (-1 / g) * (√K * ρ + Cf * √Drop.unitArea * u)) ^ 2 *
          Real.exp (1 / 50 * T)
        = 32 * π * (N * (Real.exp (-1 / g) * (√K * ρ + Cf * √Drop.unitArea * u)) ^ 2) *
          Real.exp (1 / 50 * T) := by ring
      _ ≤ 32 * π * (((2 / csep + 1) ^ 2 * Real.exp (2 * (T / 1000))) *
            (Real.exp (-(2 / g)) * ((√K + Cf * √Drop.unitArea) ^ 2 * Real.exp (2 * T)))) *
          Real.exp (1 / 50 * T) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h9 hπ) (Real.exp_pos _).le
      _ = 32 * π * (2 / csep + 1) ^ 2 * (√K + Cf * √Drop.unitArea) ^ 2 * Real.exp (-(2 / g)) *
            (Real.exp (2 * (T / 1000)) * Real.exp (2 * T) * Real.exp (1 / 50 * T)) := by ring
      _ ≤ 32 * π * (2 / csep + 1) ^ 2 * (√K + Cf * √Drop.unitArea) ^ 2 * Real.exp (-(2 / g)) *
            Real.exp (4 * T) := mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = Cθ * F := by rw [hCθ, hF]; ring
  have hE10' : (64 * π * Qα + 1024 * π * Qα + Cθ) * F ≤ 1 / 2 := by
    rw [hF, ← mul_assoc]
    exact hE10
  have e : (64 * π * Qα + 1024 * π * Qα + Cθ) * F =
      64 * π * Qα * F + 1024 * π * Qα * F + Cθ * F := by ring
  linarith

/-- The added potentials of the rule on `S`, with the price weight `2 e^{-2/g}`. -/
theorem uS_le {Cf g b csep T lam' m₀ Qβ : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hT0 : 0 ≤ T)
    (hm₀1 : m₀ ≤ 1) (hm₀b : m₀ ≤ b) (hinv : 1 / lam' = Real.exp (1 / 50 * T))
    (hQβ : Qβ = (Cf / (csep / 4) ^ 2) ^ 2) :
    2 * Real.exp (-2 / g) + (Drop.uC Cf g b csep + 1024 * π * Drop.betaC Cf g b csep ^ 2 / lam') ≤
      (2 + 64 * π * Qβ + 1024 * π * Qβ) * (Real.exp T * Real.exp (-(2 * m₀ / g))) := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = Real.exp T * Real.exp (-(2 * m₀ / g)) := ⟨_, rfl⟩
  have hF1 : Real.exp (-(2 * m₀ / g)) ≤ F := by
    rw [hF]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp hT0)
  have hQβ0 : 0 ≤ Qβ := by rw [hQβ]; positivity
  have hβ := betaC_sq_le (Cf := Cf) (csep := csep) hg hm₀b
  rw [← hQβ] at hβ
  have hβ0 : 0 ≤ Drop.betaC Cf g b csep ^ 2 := sq_nonneg _
  have h1 : Real.exp (-2 / g) ≤ F := by
    refine le_trans (Real.exp_le_exp.2 ?_) hF1
    have h : m₀ / g ≤ 1 / g := div_le_div_of_nonneg_right hm₀1 hg.le
    have e1 : -2 / g = -(2 * (1 / g)) := by ring
    have e2 : -(2 * m₀ / g) = -(2 * (m₀ / g)) := by ring
    rw [e1, e2]
    linarith
  have h2 : Drop.uC Cf g b csep ≤ 64 * π * Qβ * F := by
    have e : Drop.uC Cf g b csep = 64 * π * (g * Drop.betaC Cf g b csep ^ 2) := by
      unfold Drop.uC
      ring
    have h : g * Drop.betaC Cf g b csep ^ 2 ≤ 1 * (Qβ * Real.exp (-(2 * m₀ / g))) :=
      mul_le_mul hg1 hβ hβ0 zero_le_one
    have h' : Qβ * Real.exp (-(2 * m₀ / g)) ≤ Qβ * F := mul_le_mul_of_nonneg_left hF1 hQβ0
    have hπ : (0 : ℝ) ≤ 64 * π := by positivity
    calc Drop.uC Cf g b csep = 64 * π * (g * Drop.betaC Cf g b csep ^ 2) := e
      _ ≤ 64 * π * (Qβ * F) := mul_le_mul_of_nonneg_left (by linarith) hπ
      _ = 64 * π * Qβ * F := by ring
  have h3 : 1024 * π * Drop.betaC Cf g b csep ^ 2 / lam' ≤ 1024 * π * Qβ * F := by
    rw [div_eq_mul_one_div, hinv]
    have h4 : Real.exp (-(2 * m₀ / g)) * Real.exp (1 / 50 * T) ≤ F := by
      rw [hF, mul_comm (Real.exp T)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
    have h5 : Drop.betaC Cf g b csep ^ 2 * Real.exp (1 / 50 * T) ≤
        Qβ * Real.exp (-(2 * m₀ / g)) * Real.exp (1 / 50 * T) :=
      mul_le_mul_of_nonneg_right hβ (Real.exp_pos _).le
    have h6 : Qβ * Real.exp (-(2 * m₀ / g)) * Real.exp (1 / 50 * T) ≤ Qβ * F := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h4 hQβ0
    have hπ : (0 : ℝ) ≤ 1024 * π := by positivity
    calc 1024 * π * Drop.betaC Cf g b csep ^ 2 * Real.exp (1 / 50 * T)
        = 1024 * π * (Drop.betaC Cf g b csep ^ 2 * Real.exp (1 / 50 * T)) := by ring
      _ ≤ 1024 * π * (Qβ * F) := mul_le_mul_of_nonneg_left (h5.trans h6) hπ
      _ = 1024 * π * Qβ * F := by ring
  have e : (2 + 64 * π * Qβ + 1024 * π * Qβ) * F = 2 * F + 64 * π * Qβ * F + 1024 * π * Qβ * F := by
    ring
  rw [← hF]
  linarith

/-- The added potential of the rule on `D`. -/
theorem uD_le {Cf csep T lam' ρ u N Cu : ℝ} (hcsep : 0 < csep) (hT0 : 0 ≤ T)
    (hinv : 1 / lam' = Real.exp (1 / 50 * T)) (hu0 : 0 ≤ u) (hu : u ≤ Real.exp (T / 1000))
    (hρ : Real.exp (90 / 100 * T) / 4 ≤ ρ)
    (hN : N ≤ (2 / csep + 1) ^ 2 * Real.exp (2 * (T / 1000)))
    (hCu : Cu = 8192 * π * (2 / csep + 1) ^ 2 * Cf ^ 2) :
    32 * π * N * (Cf * u / ρ ^ 2) ^ 2 / lam' ≤ Cu * Real.exp (-(3 * T)) := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have hu2 : u ^ 2 ≤ Real.exp (2 * (T / 1000)) := by
    rw [← exp_sq]
    exact pow_le_pow_left₀ hu0 hu 2
  have hρ4' : 0 < Real.exp (4 * (90 / 100 * T)) / 256 := by positivity
  have hρ4 : Real.exp (4 * (90 / 100 * T)) / 256 ≤ ρ ^ 4 := by
    have h2 := pow_le_pow_left₀ (by positivity) hρ 4
    have e : (Real.exp (90 / 100 * T) / 4) ^ 4 = Real.exp (4 * (90 / 100 * T)) / 256 := by
      rw [div_pow, ← Real.exp_nat_mul]
      norm_num
    linarith
  have hβD : (Cf * u / ρ ^ 2) ^ 2 ≤ 256 * Cf ^ 2 * Real.exp (2 * (T / 1000)) *
      Real.exp (-(4 * (90 / 100 * T))) := by
    have e1 : (Cf * u / ρ ^ 2) ^ 2 = Cf ^ 2 * u ^ 2 / ρ ^ 4 := by ring
    have e2 : Real.exp (-(4 * (90 / 100 * T))) = 1 / Real.exp (4 * (90 / 100 * T)) := by
      rw [Real.exp_neg, one_div]
    rw [e1, e2, div_le_iff₀ (pow_pos hρ0 4)]
    have h3 : Cf ^ 2 * u ^ 2 ≤ Cf ^ 2 * Real.exp (2 * (T / 1000)) :=
      mul_le_mul_of_nonneg_left hu2 (sq_nonneg _)
    have h4 : 256 * Cf ^ 2 * Real.exp (2 * (T / 1000)) *
        (1 / Real.exp (4 * (90 / 100 * T))) * (Real.exp (4 * (90 / 100 * T)) / 256) ≤
        256 * Cf ^ 2 * Real.exp (2 * (T / 1000)) *
        (1 / Real.exp (4 * (90 / 100 * T))) * ρ ^ 4 :=
      mul_le_mul_of_nonneg_left hρ4 (by positivity)
    have e3 : 256 * Cf ^ 2 * Real.exp (2 * (T / 1000)) *
        (1 / Real.exp (4 * (90 / 100 * T))) * (Real.exp (4 * (90 / 100 * T)) / 256) =
        Cf ^ 2 * Real.exp (2 * (T / 1000)) := by
      field_simp
    linarith
  have h5 : Real.exp (2 * (T / 1000)) * Real.exp (2 * (T / 1000)) *
      Real.exp (-(4 * (90 / 100 * T))) * Real.exp (1 / 50 * T) ≤ Real.exp (-(3 * T)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hB0 : 0 ≤ (Cf * u / ρ ^ 2) ^ 2 := sq_nonneg _
  have h6 : N * (Cf * u / ρ ^ 2) ^ 2 ≤ ((2 / csep + 1) ^ 2 * Real.exp (2 * (T / 1000))) *
      (256 * Cf ^ 2 * Real.exp (2 * (T / 1000)) * Real.exp (-(4 * (90 / 100 * T)))) :=
    mul_le_mul hN hβD hB0 (by positivity)
  have hπ : (0 : ℝ) ≤ 32 * π := by positivity
  have hCu0 : 0 ≤ Cu := by rw [hCu]; positivity
  rw [div_eq_mul_one_div, hinv]
  calc 32 * π * N * (Cf * u / ρ ^ 2) ^ 2 * Real.exp (1 / 50 * T)
      = 32 * π * (N * (Cf * u / ρ ^ 2) ^ 2) * Real.exp (1 / 50 * T) := by ring
    _ ≤ 32 * π * (((2 / csep + 1) ^ 2 * Real.exp (2 * (T / 1000))) *
          (256 * Cf ^ 2 * Real.exp (2 * (T / 1000)) * Real.exp (-(4 * (90 / 100 * T))))) *
          Real.exp (1 / 50 * T) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 hπ) (Real.exp_pos _).le
    _ = Cu * (Real.exp (2 * (T / 1000)) * Real.exp (2 * (T / 1000)) *
          Real.exp (-(4 * (90 / 100 * T))) * Real.exp (1 / 50 * T)) := by rw [hCu]; ring
    _ ≤ Cu * Real.exp (-(3 * T)) := mul_le_mul_of_nonneg_left h5 hCu0

/-- The price of the enlargement. -/
theorem price_le {Λ L q v CL g P F Cu T V₀ η : ℝ} (hΛ : 0 ≤ Λ) (hL0 : 0 ≤ L) (hL : L ≤ CL / g)
    (hq0 : 0 ≤ q) (hq : q ≤ P * F + Cu * Real.exp (-(3 * T))) (hv0 : 0 ≤ v)
    (hv : v ≤ V₀ * Real.exp (2 * T)) (hP : 0 ≤ P) (hF : 0 ≤ F) (hCu : 0 ≤ Cu)
    (hE13 : Λ * CL * V₀ * P * g⁻¹ * Real.exp (2 * T) * F ≤ η / 2)
    (hE14 : Λ * CL * V₀ * Cu * g⁻¹ * Real.exp (-T) ≤ η / 2) :
    Λ * (L * (q * v)) ≤ η := by
  have hCL : 0 ≤ CL / g := hL0.trans hL
  have h1 : q * v ≤ (P * F + Cu * Real.exp (-(3 * T))) * (V₀ * Real.exp (2 * T)) :=
    mul_le_mul hq hv hv0 (by positivity)
  have h2 : L * (q * v) ≤
      CL / g * ((P * F + Cu * Real.exp (-(3 * T))) * (V₀ * Real.exp (2 * T))) :=
    mul_le_mul hL h1 (mul_nonneg hq0 hv0) hCL
  have h3 := mul_le_mul_of_nonneg_left h2 hΛ
  have e4 : Real.exp (-(3 * T)) * Real.exp (2 * T) = Real.exp (-T) := by
    rw [← Real.exp_add]
    ring_nf
  have e : Λ * (CL / g * ((P * F + Cu * Real.exp (-(3 * T))) * (V₀ * Real.exp (2 * T)))) =
      Λ * CL * V₀ * P * g⁻¹ * Real.exp (2 * T) * F +
        Λ * CL * V₀ * Cu * g⁻¹ * (Real.exp (-(3 * T)) * Real.exp (2 * T)) := by
    rw [div_eq_mul_inv]
    ring
  rw [e, e4] at h3
  linarith

/-- The error of (point)(iii) is below `g λ / 4`. -/
theorem e₀_le {g csep d T lam' N : ℝ} (hg : 0 < g) (hcsep : 0 < csep) (hd0 : 0 ≤ d)
    (hT0 : 0 ≤ T) (hlam' : 0 < lam') (hinv : 1 / lam' = Real.exp (1 / 50 * T))
    (hN : N ≤ Real.exp (5 * T)) (hE9 : 1024 * (1 + 1 / csep) * Real.exp (6 * T) * d ≤ 1) :
    256 * g * d * (1 + N / csep) ≤ g * lam' / 4 := by
  obtain ⟨A, hA_def⟩ : ∃ A : ℝ, A = (1 + 1 / csep) * Real.exp (5 * T) := ⟨_, rfl⟩
  have hA : 1 + N / csep ≤ A := by
    have h1 : 1 ≤ Real.exp (5 * T) := Real.one_le_exp (by linarith)
    have h2 : N / csep ≤ Real.exp (5 * T) / csep := div_le_div_of_nonneg_right hN hcsep.le
    have e : A = Real.exp (5 * T) + Real.exp (5 * T) / csep := by rw [hA_def]; ring
    linarith
  have hkey : 1024 * d * A * Real.exp (1 / 50 * T) ≤ 1 := by
    have h1 : Real.exp (5 * T) * Real.exp (1 / 50 * T) ≤ Real.exp (6 * T) :=
      exp_mul_exp_le (by linarith)
    have h3 : 0 ≤ 1024 * (1 + 1 / csep) * d := by positivity
    have h4 := mul_le_mul_of_nonneg_left h1 h3
    have e : 1024 * d * A * Real.exp (1 / 50 * T) =
        1024 * (1 + 1 / csep) * d * (Real.exp (5 * T) * Real.exp (1 / 50 * T)) := by
      rw [hA_def]
      ring
    have e' : 1024 * (1 + 1 / csep) * d * Real.exp (6 * T) =
        1024 * (1 + 1 / csep) * Real.exp (6 * T) * d := by ring
    linarith
  have e1 : lam' * Real.exp (1 / 50 * T) = 1 := by
    rw [← hinv]
    field_simp
  have h5 : 1024 * d * A ≤ lam' := by
    have h6 := mul_le_mul_of_nonneg_left hkey hlam'.le
    have e2 : lam' * (1024 * d * A * Real.exp (1 / 50 * T)) =
        1024 * d * A * (lam' * Real.exp (1 / 50 * T)) := by ring
    rw [e2, e1] at h6
    linarith
  have h7 : 256 * g * d * (1 + N / csep) ≤ 256 * g * d * A :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have h8 := mul_le_mul_of_nonneg_left h5 hg.le
  have e3 : 256 * g * d * A = g * (1024 * d * A) / 4 := by ring
  linarith

end Scalars

set_option maxHeartbeats 800000 in
/-- **The stronger form at a fixed coupling**, when some site lies within `u` of `c`. -/
theorem strong_fixed {K Cf : ℝ} (hK0 : 0 < K) (hK : NearBound K) (hCf0 : 0 < Cf)
    (hCf : FarBound Cf) {CL Clam η : ℝ} (hClam0 : 0 < Clam)
    (hg : 0 < g) (hg4 : g < 1 / 4) (hb : 0 < b) (hcsep : 0 < csep)
    (H : Hyp g ν b csep n Cs lam ε Z m x) (hν0 : 0 ≤ ν) (hν : ν ≤ 1 / 8)
    (hlam : lam + ε ≤ 1 + Clam * g * Real.log (1 / g)) (hL : L1 g ≤ CL / g)
    {Qα Qβ Cθ Cu V₀ Pβ : ℝ}
    (hQα : Qα = (√K * (csep / 4) + Cf * √Drop.unitArea) ^ 2)
    (hQβ : Qβ = (Cf / (csep / 4) ^ 2) ^ 2)
    (hCθ : Cθ = 32 * π * (2 / csep + 1) ^ 2 * (√K + Cf * √Drop.unitArea) ^ 2)
    (hCu : Cu = 8192 * π * (2 / csep + 1) ^ 2 * Cf ^ 2)
    (hV₀ : V₀ = ((4 / csep + 1) ^ 2 * (csep / 4) ^ 2 + 1) * Drop.unitArea)
    (hPβ : Pβ = 2 + 64 * π * Qβ + 1024 * π * Qβ)
    (hE1 : (4 / csep + 1) ^ 2 * Real.exp (2 * Scales.T g) ≤ Real.exp (5 * Scales.T g))
    (hE2 : 2 * Real.exp (Scales.T g) ≤ Real.exp (2 * Scales.T g))
    (hE3 : 2 * Real.exp (Scales.T g) ≤ Real.exp (100 * Scales.T g))
    (hE4 : csep / 2 ≤ Real.exp (100 * Scales.T g))
    (hE5 : 32 * Real.exp (1 / 1000 * Scales.T g) ≤ Real.exp (90 / 100 * Scales.T g))
    (hE6 : 2 ≤ Real.exp (90 / 100 * Scales.T g))
    (hE7 : 16 / csep * Real.exp (-(b / g)) ≤ 1)
    (hE8 : 64 / csep * g * Real.exp (5 * Scales.T g) * Real.exp (-(b / g)) ≤ 1)
    (hE9 : 1024 * (1 + 1 / csep) * Real.exp (6 * Scales.T g) * Real.exp (-(b / g)) ≤ 1)
    (hE10 : (64 * π * Qα + 1024 * π * Qα + Cθ) * Real.exp (4 * Scales.T g) *
      Real.exp (-(2 / g)) ≤ 1 / 2)
    (hE11 : Pβ * Real.exp (Scales.T g) * Real.exp (-(2 * min 1 b / g)) ≤ 1 / 2)
    (hE12 : Cu * Real.exp (-(3 * Scales.T g)) ≤ 1 / 2)
    (hE13 : (1 + Clam) * CL * V₀ * Pβ * g⁻¹ * Real.exp (3 * Scales.T g) *
      Real.exp (-(2 * min 1 b / g)) ≤ η / 2)
    (hE14 : (1 + Clam) * CL * V₀ * Cu * g⁻¹ * Real.exp (-Scales.T g) ≤ η / 2)
    {c : Plane} {R u : ℝ} {B : Matrix (Fin m) (Fin m) ℝ} {W : Submodule ℝ (Fin m → ℝ)}
    {J : Finset (Fin m)}
    (hR1 : Real.exp (90 / 100 * Scales.T g) ≤ R) (hR2 : R ≤ Real.exp (Scales.T g))
    (hu : u ≤ Real.exp (Scales.T g / 1000)) (hB : B.PosSemidef)
    (hBsupp : ∀ i j, B i j ≠ 0 → dist (x i) c ≤ u ∧ dist (x j) c ≤ u)
    (hW : W ≤ zeroSumOn (sitesNear x c u))
    (hquot : ∀ v ∈ W, v ⬝ᵥ ((staticMat (markAt g b Z x) x - B) *ᵥ v) ≤
      -(Real.exp (-(Scales.T g / 50)) * (v ⬝ᵥ v)))
    (hJ1 : sitesNear x c R ⊆ J) (hJ2 : J ⊆ sitesNear x c (2 * R)) {i₀ : Fin m}
    (hi₀ : dist (x i₀) c ≤ u) :
    ∑ i ∈ J, poleAt g b Z x i ^ r g + extraErr g b Z x J ≤
      ((J.card : ℝ) - Module.finrank ℝ W) * Real.exp (-(25 * Scales.T g)) ^ r g +
        penCost g n b Z x B (Real.exp (-(25 * Scales.T g))) +
        dkr (r g) (dropPen g b Z x J 0) (Real.exp (-(25 * Scales.T g))) 1 + η := by
  set T := Scales.T g with hT_def
  have hT0 : 0 < T := Scales.T_pos hg
  have hg1 : g ≤ 1 := by linarith
  have hZ : IsPot g Z := H.local_problem.admissible.isPot
  have huA : 0 ≤ Drop.unitArea := Drop.unitArea_nonneg
  have hexpT : 0 < Real.exp T := Real.exp_pos T
  -- the core radius
  have hd0 : 0 < Disks.coreRad b g := Disks.coreRad_pos b g
  have hdexp : Disks.coreRad b g = Real.exp (-(b / g)) := by rw [Disks.coreRad, neg_div]
  have hd1 : Disks.coreRad b g ≤ 1 := by
    rw [hdexp]
    exact Real.exp_le_one_iff.2 (by have := div_pos hb hg; linarith)
  have hd16 : 16 * Disks.coreRad b g ≤ csep := by
    have h := mul_le_mul_of_nonneg_left hE7 hcsep.le
    rw [← hdexp] at h
    have e : csep * (16 / csep * Disks.coreRad b g) = 16 * Disks.coreRad b g := by field_simp
    linarith
  have hd4 : 4 * Disks.coreRad b g ≤ csep := by linarith
  have hρT : csep / 4 < Real.exp (100 * T) := by linarith
  -- packing
  have hR0 : 0 < R := (Real.exp_pos _).trans_le hR1
  have hcardJ : (J.card : ℝ) ≤ (4 / csep + 1) ^ 2 * Real.exp (2 * T) := by
    have h := card_le_exp H.cores hcsep (J := J) (c := c) (ρ := 2 * R) (a := 2) (S := T) hT0.le
      (by linarith) (by linarith) fun i hi => (Finset.mem_filter.1 (hJ2 hi)).2
    have e : 2 * 2 / csep + 1 = 4 / csep + 1 := by ring
    rwa [e] at h
  have hJ5 : (J.card : ℝ) ≤ Real.exp (5 * T) := hcardJ.trans hE1
  have hJc : 16 * g * Disks.coreRad b g * J.card / csep ≤ 1 / 4 := by
    have h1 : 16 * g * Disks.coreRad b g * J.card ≤
        16 * g * Disks.coreRad b g * Real.exp (5 * T) :=
      mul_le_mul_of_nonneg_left hJ5 (by positivity)
    rw [div_le_iff₀ hcsep]
    have h2 := mul_le_mul_of_nonneg_left hE8 hcsep.le
    rw [← hdexp] at h2
    have e : csep * (64 / csep * g * Real.exp (5 * T) * Disks.coreRad b g) =
        64 * g * Disks.coreRad b g * Real.exp (5 * T) := by field_simp
    linarith
  -- the site near the centre
  have hu0 : 0 ≤ u := dist_nonneg.trans hi₀
  have hu1000 : Real.exp (T / 1000) = Real.exp (1 / 1000 * T) := by ring_nf
  have huR : 32 * u ≤ R := by
    have h := mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 32)
    rw [hu1000] at h
    linarith
  have huE : u ≤ Real.exp T := hu.trans (Real.exp_le_exp.2 (by linarith))
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ : ℝ, ρ = R / 4 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ_def]; positivity
  have huρ : u < ρ / 4 := by rw [hρ_def]; linarith
  have hρE : ρ ≤ Real.exp T := by rw [hρ_def]; linarith
  have hρd : ρ + Disks.coreRad b g ≤ R := by rw [hρ_def]; linarith
  have hρ9 : Real.exp (90 / 100 * T) / 4 ≤ ρ := by rw [hρ_def]; linarith
  have hi₀T : dist (x i₀) c + ρ ≤ Real.exp (100 * T) := by linarith
  have hYD := indicator_compl_le_ball H.cores hJ1 hρd i₀ hi₀T
  -- the sites near the centre
  obtain ⟨I, hI_def⟩ : ∃ I : Finset (Fin m), I = sitesNear x c u := ⟨_, rfl⟩
  rw [← hI_def] at hW
  have hmemI : ∀ i, i ∈ I ↔ dist (x i) c ≤ u := fun i => by simp [hI_def, sitesNear]
  have hIJ : I ⊆ J := fun i hi => hJ1 (by
    simp only [sitesNear, Finset.mem_filter, Finset.mem_univ, true_and]
    linarith [(hmemI i).1 hi])
  have hcardI : (I.card : ℝ) ≤ (2 / csep + 1) ^ 2 * Real.exp (2 * (T / 1000)) := by
    have h := card_le_exp H.cores hcsep (J := I) (c := c) (ρ := u) (a := 1) (S := T / 1000)
      (by linarith) hu0 (by rw [one_mul]; exact hu) fun i hi => (hmemI i).1 hi
    rwa [mul_one] at h
  have hBJ : ∀ i j, B i j ≠ 0 → i ∈ J ∧ j ∈ J := fun i j hij =>
    ⟨hIJ ((hmemI i).2 (hBsupp i j hij).1), hIJ ((hmemI j).2 (hBsupp i j hij).2)⟩
  have hVI : ∀ v ∈ W, (∀ i, i ∉ I → v i = 0) ∧ ∑ i, v i = 0 := fun v hv => hW hv
  have hVJ : W ≤ supportedOn J := fun v hv =>
    mem_supportedOn.2 fun i hi => (hVI v hv).1 i fun hiI => hi (hIJ hiI)
  have hVsum : ∀ v ∈ W, ∑ i, v i = 0 := fun v hv => (hVI v hv).2
  -- the parameters of the low frequency count
  obtain ⟨lam', hlam'_def⟩ : ∃ l : ℝ, l = Real.exp (-(T / 50)) := ⟨_, rfl⟩
  rw [← hlam'_def] at hquot
  have hlam' : 0 < lam' := by rw [hlam'_def]; exact Real.exp_pos _
  have hlam'1 : lam' ≤ 1 := by rw [hlam'_def]; exact Real.exp_le_one_iff.2 (by linarith)
  have hinv : 1 / lam' = Real.exp (1 / 50 * T) := by
    rw [hlam'_def, one_div, ← Real.exp_neg]
    ring_nf
  have hgl : g * lam' ≤ 1 / 4 := by
    calc g * lam' ≤ 1 / 4 * 1 := mul_le_mul hg4.le hlam'1 hlam'.le (by norm_num)
      _ = 1 / 4 := by norm_num
  have he₀ : 256 * g * Disks.coreRad b g * (1 + (J.card : ℝ) / csep) ≤ g * lam' / 4 :=
    e₀_le hg hcsep hd0.le hT0.le hlam' hinv hJ5 (by rw [hdexp]; exact hE9)
  have he₀' : 256 * g * Disks.coreRad b g * (1 + (J.card : ℝ) / csep) ≤ 1 / 8 := by linarith
  obtain ⟨k₀, hk₀_def⟩ : ∃ k : ℝ, k = Real.exp (-(25 * T)) := ⟨_, rfl⟩
  rw [← hk₀_def]
  have hk₀ : 0 < k₀ := by rw [hk₀_def]; exact Real.exp_pos _
  have hk₀1 : k₀ < 1 := by rw [hk₀_def]; exact Real.exp_lt_one_iff.2 (by linarith)
  -- the rule data
  have hYD' : ∀ᵐ y, y ∈ ball c ρ → (coreSet g b x J)ᶜ.indicator Z y ≤ Real.exp (-1 / g) ^ 2 := by
    have e : Real.exp (-1 / g) ^ 2 = Real.exp (-2 / g) := by
      rw [exp_sq]
      ring_nf
    rw [e]
    exact hYD
  obtain ⟨θS, hθS_def⟩ : ∃ t : ℝ, t = Drop.thetaC K Cf g b csep +
      1024 * π * Drop.alphaC K Cf g b csep ^ 2 / lam' := ⟨_, rfl⟩
  obtain ⟨uS, huS_def⟩ : ∃ t : ℝ, t = Drop.uC Cf g b csep +
      1024 * π * Drop.betaC Cf g b csep ^ 2 / lam' := ⟨_, rfl⟩
  obtain ⟨θD, hθD_def⟩ : ∃ t : ℝ, t = 32 * π * I.card *
      (Real.exp (-1 / g) * (√K * ρ + Cf * √Drop.unitArea * u)) ^ 2 / lam' := ⟨_, rfl⟩
  obtain ⟨uD, huD_def⟩ : ∃ t : ℝ, t = 32 * π * I.card * (Cf * u / ρ ^ 2) ^ 2 / lam' :=
    ⟨_, rfl⟩
  have hθS₂ : 1024 * π * Drop.alphaC K Cf g b csep ^ 2 / lam' ≤ θS := by
    rw [hθS_def]
    exact le_add_of_nonneg_left (by unfold Drop.thetaC; positivity)
  have hθS₁ : Drop.thetaC K Cf g b csep ≤ θS := by
    rw [hθS_def]
    exact le_add_of_nonneg_right (by positivity)
  have huS₂ : 1024 * π * Drop.betaC Cf g b csep ^ 2 / lam' ≤ uS := by
    rw [huS_def]
    exact le_add_of_nonneg_left (by unfold Drop.uC; positivity)
  have huS₁ : Drop.uC Cf g b csep ≤ uS := by
    rw [huS_def]
    exact le_add_of_nonneg_right (by positivity)
  have hθD0 : 0 ≤ θD := by rw [hθD_def]; positivity
  have huD0 : 0 ≤ uD := by rw [huD_def]; positivity
  have hθ : θS + θD ≤ 1 / 2 := by
    rw [hθS_def, hθD_def]
    exact theta_le hg1 hCf0 hcsep hd1 hT0.le hinv hρ0.le hρE hu0 huE hcardI hQα hCθ hE10
  have hq : 2 * Real.exp (-2 / g) + uS + uD ≤
      Pβ * (Real.exp T * Real.exp (-(2 * min 1 b / g))) + Cu * Real.exp (-(3 * T)) := by
    have h1 := uS_le (Cf := Cf) (b := b) (csep := csep) (lam' := lam') hg hg1 hT0.le
      (min_le_left 1 b) (min_le_right 1 b) hinv hQβ
    have h2 := uD_le (Cf := Cf) (ρ := ρ) (N := (I.card : ℝ)) hcsep hT0.le hinv hu0 hu hρ9 hcardI
      hCu
    rw [← huS_def, ← hPβ] at h1
    rw [← huD_def] at h2
    linarith
  have he₁ : 2 * Real.exp (-2 / g) + uS + uD ≤ 1 := by
    have h3 : Pβ * (Real.exp T * Real.exp (-(2 * min 1 b / g))) ≤ 1 / 2 := by
      rw [← mul_assoc]
      exact hE11
    linarith
  -- the low frequency bound
  have hLF : ∀ k, 0 < k → k ≤ k₀ → ∀ f : L2, chargeOn g b Z x J f ∈ W →
      2 * √(4 * π * g) * (∑ i ∈ J, srcPot k (fun z => √((coreSet g b x J)ᶜ.indicator Z z) *
          restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f z) (x i) *
          chargeOn g b Z x J f i) ≤
        g * lam' / 4 * (chargeOn g b Z x J f ⬝ᵥ chargeOn g b Z x J f) +
          (θD * (∫ y in ball c ρ,
              restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f y ^ 2) +
            uD * ∫ y in ball c ρ, srcPot k (fun z => √((coreSet g b x J)ᶜ.indicator Z z) *
              restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f z) y ^ 2) :=
    fun k hk _ f hf =>
      lowFreq_of_disk hK0 hK hCf0 hCf hg hZ J I hIJ hVI hρ0 huρ (Real.exp_pos (-1 / g)).le
        (fun i hi => (hmemI i).1 hi) hYD' hlam' hθD_def.symm.le huD_def.symm.le hk f hf
  have hiii : ∀ k, 0 < k → k ≤ k₀ →
      ∀ v : L2, restr (coreSet g b x J) (measurableSet_coreSet g b x J) v = v →
      ∑ i, chargeCoord g b Z x v i = 0 →
      ⟪bsMul Z k v, v⟫ - ‖v‖ ^ 2 ≤
        2 * g * (chargeCoord g b Z x v ⬝ᵥ
            (staticMat (markAt g b Z x) x *ᵥ chargeCoord g b Z x v)) -
          neutralGap g b Z x J v +
          256 * g * Disks.coreRad b g * (1 + (J.card : ℝ) / csep) *
            (chargeCoord g b Z x v ⬝ᵥ chargeCoord g b Z x v + neutralSq g b Z x J v) :=
    fun k hk hkk₀ v hv hsum =>
      form_le_static_of hg hZ H.cores hν0 (by linarith) hcsep hd4 J hk (by linarith) hv hsum
  have hJy : ∀ i ∈ J, dist (x i) c ≤ Real.exp (2 * T) := fun i hi => by
    have := (Finset.mem_filter.1 (hJ2 hi)).2
    linarith
  -- the price
  have hlamΛ : lam + ε ≤ 1 + Clam := by
    have hlog : g * Real.log (1 / g) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (one_div_pos.2 hg)) hg.le
      rw [mul_sub, mul_one_div_cancel hg.ne', mul_one] at h
      linarith
    have h2 := mul_le_mul_of_nonneg_left hlog hClam0.le
    have e : Clam * g * Real.log (1 / g) = Clam * (g * Real.log (1 / g)) := by ring
    linarith
  have hΛ : (0 : ℝ) ≤ 1 + Clam := by linarith
  have hmain := extra_le_of_lowFreq hK0 hK hCf0 hCf hg hg1 H hν hcsep hd16 hρT J hJc hJy hB hBJ
    hVJ hVsum hlam' hquot he₀ he₀' hgl hk₀ hk₀1 hiii
    (fun v => neutralGap_ge_of hg hZ H.cores (by linarith) J v)
    (fun v hv => norm_sq_le_coords_of hg hZ H.cores hν0 (by linarith) hd4 J hv)
    hθS₁ hθS₂ huS₁ huS₂ hθD0 huD0 hθ he₁ hYD hLF hΛ hlamΛ
  have hvol : volume.real (Drop.bigSet x J (csep / 4) ∪ ball c ρ) ≤ V₀ * Real.exp (2 * T) := by
    have h1 := measureReal_union_le (μ := volume) (Drop.bigSet x J (csep / 4)) (ball c ρ)
    have h2 := Drop.volume_real_bigSet_le x J (by positivity : (0 : ℝ) ≤ csep / 4)
    rw [Drop.volume_real_ball c hρ0.le] at h1
    have h3 : (J.card : ℝ) * ((csep / 4) ^ 2 * Drop.unitArea) ≤
        (4 / csep + 1) ^ 2 * Real.exp (2 * T) * ((csep / 4) ^ 2 * Drop.unitArea) :=
      mul_le_mul_of_nonneg_right hcardJ (by positivity)
    have h4 : ρ ^ 2 * Drop.unitArea ≤ Real.exp (2 * T) * Drop.unitArea := by
      refine mul_le_mul_of_nonneg_right ?_ huA
      rw [← exp_sq]
      exact pow_le_pow_left₀ hρ0.le hρE 2
    have e : V₀ * Real.exp (2 * T) = (4 / csep + 1) ^ 2 * Real.exp (2 * T) *
        ((csep / 4) ^ 2 * Drop.unitArea) + Real.exp (2 * T) * Drop.unitArea := by
      rw [hV₀]
      ring
    linarith
  have hprice : (1 + Clam) * (L1 g * ((2 * Real.exp (-2 / g) + uS + uD) *
      volume.real (Drop.bigSet x J (csep / 4) ∪ ball c ρ))) ≤ η := by
    have hq0 : 0 ≤ 2 * Real.exp (-2 / g) + uS + uD := by
      have h1 : 0 ≤ uS := le_trans (by unfold Drop.uC; positivity) huS₁
      have h2 := Real.exp_pos (-2 / g)
      linarith
    have hPβ0 : 0 ≤ Pβ := by rw [hPβ, hQβ]; positivity
    have hCu0 : 0 ≤ Cu := by rw [hCu]; positivity
    have e3 : Real.exp (2 * T) * Real.exp T = Real.exp (3 * T) := by
      rw [← Real.exp_add]
      ring_nf
    have hE13' : (1 + Clam) * CL * V₀ * Pβ * g⁻¹ * Real.exp (2 * T) *
        (Real.exp T * Real.exp (-(2 * min 1 b / g))) ≤ η / 2 := by
      have e : (1 + Clam) * CL * V₀ * Pβ * g⁻¹ * Real.exp (2 * T) *
          (Real.exp T * Real.exp (-(2 * min 1 b / g))) =
          (1 + Clam) * CL * V₀ * Pβ * g⁻¹ * (Real.exp (2 * T) * Real.exp T) *
            Real.exp (-(2 * min 1 b / g)) := by ring
      rw [e, e3]
      exact hE13
    exact price_le hΛ (L1_nonneg g) hL hq0 hq measureReal_nonneg hvol hPβ0 (by positivity) hCu0
      hE13' hE14
  have hWJ : Module.finrank ℝ W ≤ J.card :=
    (Submodule.finrank_mono hVJ).trans (finrank_supportedOn_le J)
  rw [Nat.cast_sub hWJ] at hmain
  linarith

/-- **Deletion with a low-frequency subspace, stronger form** (paper, lines 789–790). -/
theorem deletion_lowFreq_strong_main : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ ν₀ : ℝ, 0 < ν₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ η : ℝ, 0 < η → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x →
        ∀ (c : Plane) (R u : ℝ) (B : Matrix (Fin m) (Fin m) ℝ) (W : Submodule ℝ (Fin m → ℝ))
          (J : Finset (Fin m)),
          Real.exp (90 / 100 * Scales.T g) ≤ R → R ≤ Real.exp (Scales.T g) →
          u ≤ Real.exp (Scales.T g / 1000) → B.PosSemidef →
          (∀ i j, B i j ≠ 0 → dist (x i) c ≤ u ∧ dist (x j) c ≤ u) →
          W ≤ zeroSumOn (sitesNear x c u) →
          (∀ v ∈ W, v ⬝ᵥ ((staticMat (markAt g b Z x) x - B) *ᵥ v) ≤
            -(Real.exp (-(Scales.T g / 50)) * (v ⬝ᵥ v))) →
          sitesNear x c R ⊆ J → J ⊆ sitesNear x c (2 * R) →
          ∑ i ∈ J, poleAt g b Z x i ^ r g + extraErr g b Z x J ≤
            ((J.card : ℝ) - Module.finrank ℝ W) * Real.exp (-(25 * Scales.T g)) ^ r g +
              penCost g n b Z x B (Real.exp (-(25 * Scales.T g))) +
              dkr (r g) (dropPen g b Z x J 0) (Real.exp (-(25 * Scales.T g))) 1 + η := by
  intro b csep hb hcsep
  obtain ⟨ν₄, c₄, hν₄, hc₄, hdrop⟩ := Drop.drop_main b csep hb hcsep
  obtain ⟨K, hK0, hK⟩ := lintegral_freeKernel_sub_sq_le
  obtain ⟨Cf, hCf0, hCf⟩ := far_lipschitz
  obtain ⟨Clam, hClam0, hlamC⟩ := Disks.lam_add_eps_le
  obtain ⟨CL, hCL0, hL⟩ := LTFixedRank.L1_upper
  refine ⟨min ν₄ (1 / 8), lt_min hν₄ (by norm_num), fun ν hν hνν₀ η hη => ?_⟩
  have hν4 : ν ≤ ν₄ := hνν₀.trans (min_le_left _ _)
  have hν8 : ν ≤ 1 / 8 := hνν₀.trans (min_le_right _ _)
  obtain ⟨Qα, hQα⟩ : ∃ Q : ℝ, Q = (√K * (csep / 4) + Cf * √Drop.unitArea) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Qβ, hQβ⟩ : ∃ Q : ℝ, Q = (Cf / (csep / 4) ^ 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Cθ, hCθ⟩ : ∃ C : ℝ, C = 32 * π * (2 / csep + 1) ^ 2 * (√K + Cf * √Drop.unitArea) ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨Cu, hCu⟩ : ∃ C : ℝ, C = 8192 * π * (2 / csep + 1) ^ 2 * Cf ^ 2 := ⟨_, rfl⟩
  obtain ⟨V₀, hV₀⟩ : ∃ V : ℝ, V = ((4 / csep + 1) ^ 2 * (csep / 4) ^ 2 + 1) * Drop.unitArea :=
    ⟨_, rfl⟩
  obtain ⟨Pβ, hPβ⟩ : ∃ P : ℝ, P = 2 + 64 * π * Qβ + 1024 * π * Qβ := ⟨_, rfl⟩
  have hm₀ : 0 < 2 * min 1 b := mul_pos two_pos (lt_min one_pos hb)
  filter_upwards [hdrop ν hν hν4, hlamC, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num),
    eventually_mul_exp_T_le ((4 / csep + 1) ^ 2) (show (2 : ℝ) < 5 by norm_num),
    eventually_mul_exp_T_le 2 (show (1 : ℝ) < 2 by norm_num),
    eventually_mul_exp_T_le 2 (show (1 : ℝ) < 100 by norm_num),
    eventually_mul_exp_T_le (csep / 2) (show (0 : ℝ) < 100 by norm_num),
    eventually_mul_exp_T_le 32 (show (1 / 1000 : ℝ) < 90 / 100 by norm_num),
    eventually_mul_exp_T_le 2 (show (0 : ℝ) < 90 / 100 by norm_num),
    eventually_mul_exp_T_mul_exp_neg_le (16 / csep) 0 0 hb one_pos,
    eventually_mul_exp_T_mul_exp_neg_le (64 / csep) (-1) 5 hb one_pos,
    eventually_mul_exp_T_mul_exp_neg_le (1024 * (1 + 1 / csep)) 0 6 hb one_pos,
    eventually_mul_exp_T_mul_exp_neg_le (64 * π * Qα + 1024 * π * Qα + Cθ) 0 4 two_pos
      (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_mul_exp_T_mul_exp_neg_le Pβ 0 1 hm₀ (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_mul_exp_neg_T_le Cu 0 (show (0 : ℝ) < 3 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_mul_exp_T_mul_exp_neg_le ((1 + Clam) * CL * V₀ * Pβ) 1 3 hm₀ (half_pos hη),
    eventually_mul_exp_neg_T_le ((1 + Clam) * CL * V₀ * Cu) 1 one_pos (half_pos hη),
    eventually_mul_exp_T_mul_exp_neg_le 1 0 0 hc₄ hη]
    with g hdropg hlamg hg01 hE1 hE2 hE3 hE4 hE5 hE6 hE7 hE8 hE9 hE10 hE11 hE12 hE13 hE14 hE15
  intro n Cs lam ε Z m x H c R u B W J hR1 hR2 hu hB hBsupp hW hquot hJ1 hJ2
  obtain ⟨hg, hg4⟩ := hg01
  simp only [neg_zero, Real.rpow_zero, mul_one, zero_mul, Real.exp_zero, one_mul, neg_neg,
    Real.rpow_one, Real.rpow_neg_one] at hE2 hE3 hE4 hE6 hE7 hE8 hE9 hE10 hE11 hE12 hE13 hE14 hE15
  have hT0 := Scales.T_pos hg
  by_cases hW0 : Module.finrank ℝ W = 0
  · have hR0 : 0 ≤ R := ((Real.exp_pos _).trans_le hR1).le
    have hcardJ := card_le_exp H.cores hcsep (J := J) (c := c) (ρ := 2 * R) (a := 2)
      (S := Scales.T g) hT0.le (by linarith) (by linarith) fun i hi =>
        (Finset.mem_filter.1 (hJ2 hi)).2
    have e : 2 * 2 / csep + 1 = 4 / csep + 1 := by ring
    rw [e] at hcardJ
    have hJy : ∀ i ∈ J, dist (x i) c ≤ Real.exp (2 * Scales.T g) := fun i hi => by
      have := (Finset.mem_filter.1 (hJ2 hi)).2
      linarith
    have hd := hdropg n Cs lam ε Z m x H.local_problem H.eps_le H.cores J (hcardJ.trans hE1)
    have hk₀1 : Real.exp (-(25 * Scales.T g)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h := extra_le_of_drop hg H J hJy hd (Real.exp_pos _) hk₀1
    have hpen := penCost_nonneg hg H hB (Real.exp (-(25 * Scales.T g)))
    rw [hW0, Nat.cast_zero, sub_zero]
    linarith
  · obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun h => hW0 (Submodule.finrank_eq_zero.2 h))
    have hvI : (∀ i, i ∉ sitesNear x c u → v i = 0) ∧ ∑ i, v i = 0 := hW hvW
    obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by
      by_contra h
      exact hv0 (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
    have hi₀u : dist (x i₀) c ≤ u := by
      by_contra h
      exact hi₀ (hvI.1 i₀ (by simp [sitesNear, h]))
    have hL' : L1 g ≤ CL / g := hL g hg (by linarith)
    have hlam := hlamg n Cs lam ε Z H.local_problem H.eps_le
    exact strong_fixed hK0 hK hCf0 hCf hClam0 hg hg4 hb hcsep H hν.le hν8 hlam hL' hQα hQβ hCθ
      hCu hV₀ hPβ hE1 hE2 hE3 hE4 hE5 hE6 hE7 hE8 hE9 hE10 hE11 hE12 hE13 hE14 hR1 hR2 hu hB
      hBsupp hW hquot hJ1 hJ2 hi₀u

end Deletion

end LTSmallExp.Local
