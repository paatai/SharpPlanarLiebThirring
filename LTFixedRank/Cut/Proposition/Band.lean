import Mathlib

/-!
# Band choice for the simultaneous cut

The paragraph after Proposition `cut` (paper §4) chooses, at stage `j ≤ N - 1`, a height `θ`
in the interval `[1/8 + (2j-1)/(16N), 1/8 + 2j/(16N)]` that stays at distance more than
`σ = 1/(32N³)` from every pair height `T_l⁻¹ log(s_l D_il)`, eventually along the sequence.

The paper passes to limits of the pair heights in the extended real line and keeps a positive
clearance. Along an ultrafilter no limits are needed: among `P + 1` equally spaced candidates
with spacing larger than `2σ`, each of the `P` heights blocks at most one candidate, so for every
index some candidate is free, and an ultrafilter selects one candidate that is free eventually.

We also record the elementary facts on the radii used with the band choice: the interval lies in
`(1/8, 1/4)`, the deleted length is below the interval length, old supports fit in the new
protected discs, and `log (S_C / S'_C) ≥ (σ/2) T_C` for large depth.
-/

open Filter Topology

namespace LTFixedRank.Cut

/-- Among `P + 1` points with mutual distances `≥ δ > 2σ`, `P` points `h k` cannot block all of
them at distance `≤ σ`. -/
lemma exists_free_candidate {P : ℕ} (h : Fin P → ℝ) (c : Fin (P + 1) → ℝ) {σ : ℝ}
    (hc : ∀ i j, i ≠ j → 2 * σ < |c i - c j|) :
    ∃ i, ∀ k, σ < |c i - h k| := by
  by_contra hne
  push Not at hne
  choose f hf using hne
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have h1 := hf i
    have h2 := hf j
    rw [hij] at h1
    have := hc i j hne
    have : |c i - c j| ≤ |c i - h (f j)| + |c j - h (f j)| := by
      calc |c i - c j| = |(c i - h (f j)) - (c j - h (f j))| := by ring_nf
        _ ≤ _ := abs_sub _ _
    linarith
  have := Fintype.card_le_of_injective f hinj
  simp at this

/-- **Band choice along an ultrafilter.** If `2σP < len`, there is `θ ∈ [a, a + len]` with
`σ < |θ - h k n|` for all `k`, `𝔘`-eventually. -/
theorem exists_band {ι : Type*} (𝔘 : Ultrafilter ι) {P : ℕ} (h : Fin P → ι → ℝ)
    {a len σ : ℝ} (hσ : 0 ≤ σ) (hlen : 2 * σ * P < len) :
    ∃ θ ∈ Set.Icc a (a + len), ∀ᶠ n in (𝔘 : Filter ι), ∀ k, σ < |θ - h k n| := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · refine ⟨a, ⟨le_rfl, ?_⟩, Eventually.of_forall fun n k => k.elim0⟩
    simp at hlen; linarith
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP
  set δ := len / P with hδ
  have hδσ : 2 * σ < δ := by
    rw [hδ, lt_div_iff₀ hPpos]; linarith
  have hδ0 : 0 < δ := by linarith
  let c : Fin (P + 1) → ℝ := fun i => a + (i : ℕ) * δ
  have hc : ∀ i j, i ≠ j → 2 * σ < |c i - c j| := by
    intro i j hij
    have hij' : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
    have : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by
      rcases lt_or_gt_of_ne hij' with h1 | h1
      · have : ((i : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast h1
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · have : ((j : ℕ) : ℝ) + 1 ≤ i := by exact_mod_cast h1
        rw [abs_of_nonneg (by linarith)]
        linarith
    have e : c i - c j = (((i : ℕ) : ℝ) - (j : ℕ)) * δ := by simp only [c]; ring
    rw [e, abs_mul, abs_of_pos hδ0]
    nlinarith
  have hall : ∀ᶠ n in (𝔘 : Filter ι), ∃ i, ∀ k, σ < |c i - h k n| :=
    Eventually.of_forall fun n => exists_free_candidate (fun k => h k n) c hc
  obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.1 hall
  refine ⟨c i, ⟨?_, ?_⟩, hi⟩
  · have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (i : ℕ)) hδ0.le
    simp only [c]; linarith
  · simp only [c]
    have hiP : ((i : ℕ) : ℝ) ≤ P := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    have : ((i : ℕ) : ℝ) * δ ≤ P * δ := mul_le_mul_of_nonneg_right hiP hδ0.le
    have e : (P : ℝ) * δ = len := by rw [hδ]; field_simp
    linarith

/-- The band dichotomy: `σ < |θ - h|` says the pair height `h` is either `≤ θ - σ` (an edge)
or `≥ θ + σ` (a nonedge). -/
lemma band_dichotomy {θ σ h : ℝ} (hh : σ < |θ - h|) : h < θ - σ ∨ θ + σ < h := by
  rcases le_or_gt 0 (θ - h) with h0 | h0
  · rw [abs_of_nonneg h0] at hh; left; linarith
  · rw [abs_of_neg h0] at hh; right; linarith

/-- The stage intervals `[1/8 + (2j-1)/(16N), 1/8 + 2j/(16N)]`, `1 ≤ j ≤ N - 1`, lie in
`(1/8, 1/4)`. -/
lemma stage_interval_subset {N j : ℕ} (hj : 1 ≤ j) (hjN : j + 1 ≤ N) :
    Set.Icc (1 / 8 + (2 * j - 1) / (16 * N) : ℝ) (1 / 8 + 2 * j / (16 * N)) ⊆
      Set.Ioo (1 / 8) (1 / 4) := by
  intro θ ⟨h1, h2⟩
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjN' : (j : ℝ) + 1 ≤ N := by exact_mod_cast hjN
  constructor
  · have : 0 < (2 * j - 1 : ℝ) / (16 * N) := by apply div_pos <;> linarith
    linarith
  · have : 2 * j / (16 * N) < (1 / 8 : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    linarith

/-- With `σ = 1/(32N³)` and at most `N²/2` pairs, the deleted length `2σP` is below the stage
interval length `1/(16N)`. -/
lemma deleted_length_lt {N P : ℕ} (hN : 1 ≤ N) (hP : 2 * P ≤ N ^ 2) :
    2 * (1 / (32 * (N : ℝ) ^ 3)) * P < 1 / (16 * N) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hP' : (2 * P : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hP
  have hpos : (0 : ℝ) < N := by linarith
  rw [show 2 * (1 / (32 * (N : ℝ) ^ 3)) * P = (2 * P) / (32 * N ^ 3) by ring,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos hpos 3, pow_pos hpos 2]

/-- Successive stage heights differ by at least `1/(16N)`: the next interval starts
`1/(16N)` after the previous one ends. -/
lemma stage_gap {N j : ℕ} {θ θ' : ℝ} (hθ : θ ≤ 1 / 8 + 2 * j / (16 * N))
    (hθ' : 1 / 8 + (2 * (j + 1) - 1) / (16 * N) ≤ θ') : θ + 1 / (16 * N) ≤ θ' := by
  have : (1 / 8 : ℝ) + (2 * (j + 1) - 1) / (16 * N) = 1 / 8 + 2 * j / (16 * N) + 1 / (16 * N) := by
    ring
  linarith

/-- An old support of native radius `2 e^{θ_old T_old}` fits in the new protected disc of native
radius `e^{(θ_new - ν) T_new}` once `log 2 ≤ (θ_new - ν - θ_old) T_old`, `T_old ≤ T_new` and
`θ_new ≥ ν`. -/
lemma old_support_fits {θo θn ν To Tn : ℝ} (hν : ν ≤ θn) (hT : To ≤ Tn)
    (hlog : Real.log 2 ≤ (θn - ν - θo) * To) :
    2 * Real.exp (θo * To) ≤ Real.exp ((θn - ν) * Tn) := by
  have h2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
  rw [h2, ← Real.exp_add, Real.exp_le_exp]
  have : (θn - ν) * To ≤ (θn - ν) * Tn := mul_le_mul_of_nonneg_left hT (by linarith)
  nlinarith

/-- Eventual version: if `θ_new - ν - θ_old > 0` is fixed, `T_old → ∞` and `T_old ≤ T_new`,
the old support fits eventually. -/
lemma eventually_old_support_fits {ι : Type*} {l : Filter ι} {θo θn ν : ℝ} {To Tn : ι → ℝ}
    (hν : ν ≤ θn) (hgap : 0 < θn - ν - θo) (hTo : Tendsto To l atTop)
    (hT : ∀ᶠ n in l, To n ≤ Tn n) :
    ∀ᶠ n in l, 2 * Real.exp (θo * To n) ≤ Real.exp ((θn - ν) * Tn n) := by
  have : ∀ᶠ n in l, Real.log 2 / (θn - ν - θo) ≤ To n := hTo.eventually_ge_atTop _
  filter_upwards [this, hT] with n h1 h2
  refine old_support_fits hν h2 ?_
  rw [div_le_iff₀ hgap] at h1
  linarith

/-- The shell radii: `log (S_C / S'_C) ≥ (σ/2) T_C` with `S_C = 2e^{θT_C}` and
`S'_C = 80(m+1)e^{(θ-σ)T_C}`, once `log (40(m+1)) ≤ (σ/2) T_C`. -/
lemma log_shell_ratio {m : ℕ} {θ σ T : ℝ} (hT : Real.log (40 * (m + 1)) ≤ σ / 2 * T) :
    σ / 2 * T ≤ Real.log (2 * Real.exp (θ * T) / (80 * (m + 1) * Real.exp ((θ - σ) * T))) := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  have e : 2 * Real.exp (θ * T) / (80 * (m + 1) * Real.exp ((θ - σ) * T)) =
      Real.exp (σ * T) / (40 * (m + 1)) := by
    have : Real.exp (θ * T) = Real.exp (σ * T) * Real.exp ((θ - σ) * T) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]; field_simp; ring
  rw [e, Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  linarith

end LTFixedRank.Cut
