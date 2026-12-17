import LTSmallExp.Comparison.Cubes.EnergyStep

/-!
# Section 9: elementary bounds for the cubes

* `cube_le_of_forall`: if `d ≤ α/λ² + βλ` for every `λ > 0`, then `d³ ≤ 8αβ²`.
* `PolyBound f`: `0 ≤ f(g) ≤ c g^{−e}` on `(0, 1]`, with its closure properties, and
  `PolyBound.exists_le`: such an `f` is at most `C g^{−C}` for one `C > 0`.
* `bracketConst_le`: `bracketConst R₀ ≤ 160 (R₀ + 2)²`.
* `tsum_exp_neg_nat_le`: `Σ_l e^{−l} ≤ 2`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace LTSmallExp.Comparison.Cubes

/-- If `d ≤ α/λ² + βλ` for every `λ > 0`, then `d³ ≤ 8αβ²`. -/
theorem cube_le_of_forall {d α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (h : ∀ lam : ℝ, 0 < lam → d ≤ α / lam ^ 2 + β * lam) : d ^ 3 ≤ 8 * α * β ^ 2 := by
  rcases le_or_gt d 0 with hd | hd
  · have : d ^ 3 ≤ 0 := by
      have e : d ^ 3 = d * d ^ 2 := by ring
      rw [e]
      exact mul_nonpos_of_nonpos_of_nonneg hd (sq_nonneg d)
    exact this.trans (by positivity)
  · have h1 := h (d / (2 * β)) (by positivity)
    have e : α / (d / (2 * β)) ^ 2 + β * (d / (2 * β)) = 4 * α * β ^ 2 / d ^ 2 + d / 2 := by
      field_simp
      ring
    rw [e] at h1
    have h2 : d / 2 ≤ 4 * α * β ^ 2 / d ^ 2 := by linarith
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith

/-! ### Bounds `c g^{−e}` -/

/-- `0 ≤ f(g) ≤ c g^{−e}` for `0 < g ≤ 1`. -/
def PolyBound (f : ℝ → ℝ) : Prop :=
  ∃ c e : ℝ, 0 ≤ c ∧ 0 ≤ e ∧ ∀ g, 0 < g → g ≤ 1 → 0 ≤ f g ∧ f g ≤ c * g ^ (-e)

namespace PolyBound

theorem rpow_neg_le_rpow_neg {g e e' : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (he : e ≤ e') :
    g ^ (-e) ≤ g ^ (-e') :=
  Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith)

theorem const {c : ℝ} (hc : 0 ≤ c) : PolyBound fun _ => c :=
  ⟨c, 0, hc, le_rfl, fun g hg _ => ⟨hc, by rw [neg_zero, Real.rpow_zero, mul_one]⟩⟩

theorem rpow_neg {e : ℝ} (he : 0 ≤ e) : PolyBound fun g => g ^ (-e) :=
  ⟨1, e, zero_le_one, he, fun g hg _ => ⟨(Real.rpow_pos_of_pos hg _).le, by rw [one_mul]⟩⟩

theorem inv : PolyBound fun g => g⁻¹ := by
  refine ⟨1, 1, zero_le_one, zero_le_one, fun g hg _ => ⟨inv_nonneg.2 hg.le, ?_⟩⟩
  rw [one_mul, Real.rpow_neg_one]

theorem of_le {f h : ℝ → ℝ} (hh : PolyBound h)
    (hf : ∀ g, 0 < g → g ≤ 1 → 0 ≤ f g ∧ f g ≤ h g) : PolyBound f := by
  obtain ⟨c, e, hc, he, hb⟩ := hh
  exact ⟨c, e, hc, he, fun g hg hg1 => ⟨(hf g hg hg1).1, (hf g hg hg1).2.trans (hb g hg hg1).2⟩⟩

theorem add {f h : ℝ → ℝ} (hf : PolyBound f) (hh : PolyBound h) :
    PolyBound fun g => f g + h g := by
  obtain ⟨c, e, hc, he, hb⟩ := hf
  obtain ⟨c', e', hc', he', hb'⟩ := hh
  refine ⟨c + c', max e e', by positivity, le_max_of_le_left he, fun g hg hg1 => ?_⟩
  obtain ⟨h0, h1⟩ := hb g hg hg1
  obtain ⟨h0', h1'⟩ := hb' g hg hg1
  refine ⟨add_nonneg h0 h0', ?_⟩
  have e1 := rpow_neg_le_rpow_neg hg hg1 (le_max_left e e')
  have e2 := rpow_neg_le_rpow_neg hg hg1 (le_max_right e e')
  calc f g + h g ≤ c * g ^ (-e) + c' * g ^ (-e') := add_le_add h1 h1'
    _ ≤ c * g ^ (-max e e') + c' * g ^ (-max e e') :=
        add_le_add (mul_le_mul_of_nonneg_left e1 hc) (mul_le_mul_of_nonneg_left e2 hc')
    _ = (c + c') * g ^ (-max e e') := by ring

theorem mul {f h : ℝ → ℝ} (hf : PolyBound f) (hh : PolyBound h) :
    PolyBound fun g => f g * h g := by
  obtain ⟨c, e, hc, he, hb⟩ := hf
  obtain ⟨c', e', hc', he', hb'⟩ := hh
  refine ⟨c * c', e + e', by positivity, by positivity, fun g hg hg1 => ?_⟩
  obtain ⟨h0, h1⟩ := hb g hg hg1
  obtain ⟨h0', h1'⟩ := hb' g hg hg1
  refine ⟨mul_nonneg h0 h0', ?_⟩
  calc f g * h g ≤ (c * g ^ (-e)) * (c' * g ^ (-e')) :=
        mul_le_mul h1 h1' h0' (h0.trans h1)
    _ = c * c' * g ^ (-(e + e')) := by
        rw [neg_add, Real.rpow_add hg]
        ring

theorem const_mul {f : ℝ → ℝ} (hf : PolyBound f) {c : ℝ} (hc : 0 ≤ c) :
    PolyBound fun g => c * f g :=
  (const hc).mul hf

theorem pow {f : ℝ → ℝ} (hf : PolyBound f) (n : ℕ) : PolyBound fun g => f g ^ n := by
  induction n with
  | zero => simpa using const zero_le_one
  | succ n ih => simpa [pow_succ] using ih.mul hf

theorem sqrt {f : ℝ → ℝ} (hf : PolyBound f) : PolyBound fun g => Real.sqrt (f g) := by
  obtain ⟨c, e, hc, he, hb⟩ := hf
  refine ⟨Real.sqrt c, e / 2, Real.sqrt_nonneg _, by positivity, fun g hg hg1 => ?_⟩
  refine ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt (hb g hg hg1).2).trans (le_of_eq ?_)⟩
  rw [Real.sqrt_mul hc, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hg.le]
  congr 2
  ring

/-- A function bounded by `c g^{−e}` is at most `C g^{−C}` for one `C > 0`. -/
theorem exists_le {f : ℝ → ℝ} (hf : PolyBound f) :
    ∃ C : ℝ, 0 < C ∧ ∀ g, 0 < g → g ≤ 1 → f g ≤ C * g ^ (-C) := by
  obtain ⟨c, e, hc, he, hb⟩ := hf
  refine ⟨max 1 (max c e), lt_max_of_lt_left one_pos, fun g hg hg1 => ?_⟩
  have h1 : c ≤ max 1 (max c e) := le_max_of_le_right (le_max_left _ _)
  have h2 : e ≤ max 1 (max c e) := le_max_of_le_right (le_max_right _ _)
  calc f g ≤ c * g ^ (-e) := (hb g hg hg1).2
    _ ≤ max 1 (max c e) * g ^ (-max 1 (max c e)) :=
        mul_le_mul h1 (rpow_neg_le_rpow_neg hg hg1 h2) (Real.rpow_pos_of_pos hg _).le
          (le_max_of_le_left zero_le_one)

end PolyBound

/-! ### Constants of the brackets -/

theorem bracketConst_le {R₀ : ℝ} (hR₀ : 0 ≤ R₀) : bracketConst R₀ ≤ 160 * (R₀ + 2) ^ 2 := by
  have h1 : (⌈2 * R₀⌉₊ : ℝ) ≤ 2 * R₀ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h2 : (⌈R₀⌉₊ : ℝ) ≤ R₀ + 1 := (Nat.ceil_lt_add_one hR₀).le
  have h1' : (0 : ℝ) ≤ ⌈2 * R₀⌉₊ := Nat.cast_nonneg _
  have h2' : (0 : ℝ) ≤ ⌈R₀⌉₊ := Nat.cast_nonneg _
  have h3 : (2 * ((⌈2 * R₀⌉₊ : ℝ) + 2) + 1) ^ 2 ≤ (4 * R₀ + 7) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h4 : (2 * (⌈R₀⌉₊ : ℝ) + 3) ^ 2 ≤ (4 * R₀ + 7) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [bracketConst]
  nlinarith

theorem summable_exp_neg_nat : Summable fun l : ℕ => Real.exp (-(l : ℝ)) := by
  have e : (fun l : ℕ => Real.exp (-(l : ℝ))) = fun l => Real.exp (-1) ^ l := by
    funext l
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [e]
  exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by norm_num))

theorem tsum_exp_neg_nat_le : ∑' l : ℕ, Real.exp (-(l : ℝ)) ≤ 2 := by
  have e : (fun l : ℕ => Real.exp (-(l : ℝ))) = fun l => Real.exp (-1) ^ l := by
    funext l
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [e, tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by norm_num))]
  have h1 : Real.exp (-1) ≤ 1 / 2 := by
    have := Real.add_one_le_exp (1 : ℝ)
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  rw [inv_le_comm₀ (by linarith [Real.exp_pos (-1 : ℝ)]) (by norm_num)]
  linarith

end LTSmallExp.Comparison.Cubes
