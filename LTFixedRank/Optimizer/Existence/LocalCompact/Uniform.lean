import Mathlib

/-!
# Equi-Lipschitz pointwise convergence is uniform on compact sets

`eventually_forall_abs_le_of_lipschitz`: if `h n` are `L`-Lipschitz for a common `L` and
`h n x → 0` along a filter for every `x` in a compact set `K`, then `sup_K |h n| → 0`.
-/

open Filter Topology

namespace LTFixedRank

theorem eventually_forall_abs_le_of_lipschitz {ι X : Type*} [PseudoMetricSpace X]
    {l : Filter ι} {h : ι → X → ℝ} {K : Set X} (hK : IsCompact K) {L : ℝ}
    (hlip : ∀ n x y, |h n x - h n y| ≤ L * dist x y)
    (hlim : ∀ x ∈ K, Tendsto (fun n => h n x) l (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in l, ∀ x ∈ K, |h n x| ≤ η := by
  set L' := max L 0 + 1 with hL'
  have hL'0 : 0 < L' := by positivity
  have he : 0 < η / (2 * L') := by positivity
  obtain ⟨t, htK, htf, hcover⟩ := hK.finite_cover_balls he
  have hev : ∀ᶠ n in l, ∀ c ∈ t, |h n c| < η / 2 :=
    htf.eventually_all.2 fun c hc => by
      have := (hlim c (htK hc)).eventually (Metric.ball_mem_nhds 0 (half_pos hη))
      simpa [Real.dist_eq] using this
  filter_upwards [hev] with n hn x hx
  obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 (hcover hx)
  have hd : dist x c < η / (2 * L') := hxc
  have h1 := hlip n x c
  have h2 : L * dist x c ≤ L' * dist x c :=
    mul_le_mul_of_nonneg_right (by rw [hL']; linarith [le_max_left L 0]) dist_nonneg
  have h3 : L' * dist x c ≤ η / 2 := by
    have := mul_lt_mul_of_pos_left hd hL'0
    rw [mul_div_assoc', mul_comm 2 L', ← div_div, mul_div_cancel_left₀ _ hL'0.ne'] at this
    linarith
  have h4 := hn c hc
  calc |h n x| ≤ |h n x - h n c| + |h n c| := by
        have := abs_sub_abs_le_abs_sub (h n x) (h n c); linarith
    _ ≤ η := by linarith

end LTFixedRank
