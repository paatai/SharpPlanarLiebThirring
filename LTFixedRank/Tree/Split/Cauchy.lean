import Mathlib

/-!
# Cauchy bounds for products and inverses of operator-valued functions

For `f g B : ℝ → (H →L[ℝ] H)` on a real Hilbert space and `s = [a, b]`:

* `cauchy_comp`: Cauchy bounds `‖f⁽ᵐ⁾‖ ≤ K₁ m! ρ⁻ᵐ`, `‖g⁽ᵐ⁾‖ ≤ K₂ m! ρ⁻ᵐ` on `s` give
  `‖(f ∘ g)⁽ᵐ⁾‖ ≤ K₁ K₂ m! (ρ/2)⁻ᵐ` on `s`;
* `cauchy_inverse`: if `1 - B t` is invertible with `‖(1 - B t)⁻¹‖ ≤ M` on `s` and
  `‖B⁽ᵐ⁾‖ ≤ K m! ρ⁻ᵐ` (`m ≥ 1`) on `s`, then `R t = (1 - B t)⁻¹` is smooth on an open
  neighbourhood of `s`, `R' = R B' R` there (`hasDerivAt_inverse_one_sub`), and
  `‖R⁽ᵐ⁾‖ ≤ M m! (ρ / (2 + 4 K M))⁻ᵐ` on `s`;
* `cauchy_comp_eps`, `cauchy_inverse_eps`: the same with `ε`-scaled bounds from order one on
  (`‖f‖ ≤ K₁`, `‖f⁽ᵐ⁾‖ ≤ K₁ ε m! ρ⁻ᵐ` for `m ≥ 1`, `0 ≤ ε ≤ 1`), preserved by the operations;
* `norm_deriv_inverse_le`: `‖R'‖ + ‖R''‖ ≤ 2 M² (‖B'‖ + ‖B''‖) + 2 M³ ‖B'‖²` on `s`.
-/

open Set Filter Topology Finset
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

section Leibniz

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]

/-- Leibniz bound for a product on an open set. -/
theorem norm_iteratedDeriv_mul_le {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → E}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) {t : ℝ} (ht : t ∈ U)
    (m : ℕ) :
    ‖iteratedDeriv m (fun t => f t * g t) t‖ ≤
      ∑ i ∈ range (m + 1), (m.choose i : ℝ) * ‖iteratedDeriv i f t‖ *
        ‖iteratedDeriv (m - i) g t‖ := by
  have h := ContinuousLinearMap.norm_iteratedFDerivWithin_le_of_bilinear
    (ContinuousLinearMap.mul ℝ E) hf hg hU.uniqueDiffOn ht (n := m) (by exact_mod_cast le_top)
  simp only [ContinuousLinearMap.mul_apply'] at h
  rw [iteratedFDerivWithin_of_isOpen m hU ht, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  have hsum : ∀ i ∈ range (m + 1), (m.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f U t‖ *
      ‖iteratedFDerivWithin ℝ (m - i) g U t‖ =
      (m.choose i : ℝ) * ‖iteratedDeriv i f t‖ * ‖iteratedDeriv (m - i) g t‖ := fun i _ => by
    rw [iteratedFDerivWithin_of_isOpen i hU ht, iteratedFDerivWithin_of_isOpen (m - i) hU ht,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  rw [Finset.sum_congr rfl hsum] at h
  refine h.trans ?_
  have hnn : 0 ≤ ∑ i ∈ range (m + 1), (m.choose i : ℝ) * ‖iteratedDeriv i f t‖ *
      ‖iteratedDeriv (m - i) g t‖ := Finset.sum_nonneg fun i _ => by positivity
  calc ‖ContinuousLinearMap.mul ℝ E‖ * _ ≤ 1 * _ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_mul_le ℝ E) hnn
    _ = _ := one_mul _

/-- `C(m, i) i! (m-i)! = m!` as reals. -/
theorem choose_mul_factorial_real {m i : ℕ} (h : i ≤ m) :
    (m.choose i : ℝ) * i.factorial * (m - i).factorial = m.factorial := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

theorem pow_mul_pow_sub {x : ℝ} {m i : ℕ} (h : i ≤ m) : x ^ i * x ^ (m - i) = x ^ m := by
  rw [← pow_add, Nat.add_sub_cancel' h]

end Leibniz

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Cauchy bounds for a composition.** -/
theorem cauchy_comp {f g : ℝ → (H →L[ℝ] H)} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) {s : Set ℝ} {K₁ K₂ ρ : ℝ} (hρ : 0 < ρ)
    (hfK : ∀ t ∈ s, ∀ m : ℕ, ‖iteratedDeriv m f t‖ ≤ K₁ * m.factorial * ρ⁻¹ ^ m)
    (hgK : ∀ t ∈ s, ∀ m : ℕ, ‖iteratedDeriv m g t‖ ≤ K₂ * m.factorial * ρ⁻¹ ^ m) :
    ∀ t ∈ s, ∀ m : ℕ, ‖iteratedDeriv m (fun t => f t ∘L g t) t‖ ≤
      K₁ * K₂ * m.factorial * (ρ / 2)⁻¹ ^ m := by
  intro t ht m
  have hK₁ : 0 ≤ K₁ := by simpa using (norm_nonneg _).trans (hfK t ht 0)
  have hK₂ : 0 ≤ K₂ := by simpa using (norm_nonneg _).trans (hgK t ht 0)
  have h := norm_iteratedDeriv_mul_le isOpen_univ (hf.contDiffOn) (hg.contDiffOn) (mem_univ t) m
  have heq : (fun t => f t ∘L g t) = fun t => f t * g t := rfl
  rw [heq]
  refine h.trans ?_
  have hterm : ∀ i ∈ range (m + 1), (m.choose i : ℝ) * ‖iteratedDeriv i f t‖ *
      ‖iteratedDeriv (m - i) g t‖ ≤ K₁ * K₂ * m.factorial * ρ⁻¹ ^ m := by
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 := hfK t ht i
    have h2 := hgK t ht (m - i)
    have hc : (0 : ℝ) ≤ m.choose i := by positivity
    calc (m.choose i : ℝ) * ‖iteratedDeriv i f t‖ * ‖iteratedDeriv (m - i) g t‖
        ≤ (m.choose i : ℝ) * (K₁ * i.factorial * ρ⁻¹ ^ i) *
            (K₂ * (m - i).factorial * ρ⁻¹ ^ (m - i)) := by gcongr
      _ = K₁ * K₂ * ((m.choose i : ℝ) * i.factorial * (m - i).factorial) *
            (ρ⁻¹ ^ i * ρ⁻¹ ^ (m - i)) := by ring
      _ = K₁ * K₂ * m.factorial * ρ⁻¹ ^ m := by
        rw [choose_mul_factorial_real him, pow_mul_pow_sub him]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hm : ((m + 1 : ℕ) : ℝ) ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : (ρ / 2)⁻¹ ^ m = 2 ^ m * ρ⁻¹ ^ m := by
    rw [inv_div, div_eq_mul_inv, mul_pow]
  rw [h2]
  have : 0 ≤ K₁ * K₂ * m.factorial * ρ⁻¹ ^ m := by positivity
  calc ((m + 1 : ℕ) : ℝ) * (K₁ * K₂ * m.factorial * ρ⁻¹ ^ m)
      ≤ 2 ^ m * (K₁ * K₂ * m.factorial * ρ⁻¹ ^ m) := by gcongr
    _ = K₁ * K₂ * m.factorial * (2 ^ m * ρ⁻¹ ^ m) := by ring

variable [CompleteSpace H]

/-- The set where `1 - B t` is invertible is open. -/
theorem isOpen_isUnit_one_sub {B : ℝ → (H →L[ℝ] H)} (hB : Continuous B) :
    IsOpen {t : ℝ | IsUnit (1 - B t)} :=
  Units.isOpen.preimage (continuous_const.sub hB)

/-- The derivative of `t ↦ (1 - B t)⁻¹` is `R B' R`. -/
theorem hasDerivAt_inverse_one_sub {B : ℝ → (H →L[ℝ] H)} {t : ℝ} (hBt : DifferentiableAt ℝ B t)
    (hu : IsUnit (1 - B t)) :
    HasDerivAt (fun t => Ring.inverse (1 - B t))
      (Ring.inverse (1 - B t) * deriv B t * Ring.inverse (1 - B t)) t := by
  have h1 : HasDerivAt (fun t => 1 - B t) (-deriv B t) t := by
    convert (hasDerivAt_const t (1 : H →L[ℝ] H)).sub hBt.hasDerivAt using 1
    simp
  have h2 := (hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit)
  rw [hu.unit_spec] at h2
  have h3 := h2.comp_hasDerivAt t h1
  have hinv : ((hu.unit⁻¹ : (H →L[ℝ] H)ˣ) : H →L[ℝ] H) = Ring.inverse (1 - B t) := by
    rw [← Ring.inverse_unit, hu.unit_spec]
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.mulLeftRight_apply, hinv,
    mul_neg, neg_mul, neg_neg] at h3
  exact h3

theorem contDiffAt_inverse_one_sub {B : ℝ → (H →L[ℝ] H)} {t : ℝ}
    (hB : ContDiffAt ℝ (⊤ : ℕ∞) B t) (hu : IsUnit (1 - B t)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun t => Ring.inverse (1 - B t)) t := by
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => 1 - B t) t := contDiffAt_const.sub hB
  have h2 := contDiffAt_ringInverse (𝕜 := ℝ) (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) hu.unit
  rw [hu.unit_spec] at h2
  exact h2.comp t h1

/-- `∑_{j ≤ n} (j + 1) x^{j+1} ≤ x / (1 - x)²` for `0 ≤ x < 1`. -/
theorem sum_succ_mul_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    ∑ j ∈ range (n + 1), ((j : ℝ) + 1) * x ^ (j + 1) ≤ x / (1 - x) ^ 2 := by
  have hnorm : ‖x‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hx0]
  have hsum : Summable fun k : ℕ => (k : ℝ) * x ^ k := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hshift : ∑ j ∈ range (n + 1), ((j : ℝ) + 1) * x ^ (j + 1) =
      ∑ k ∈ range (n + 2), (k : ℝ) * x ^ k := by
    rw [Finset.sum_range_succ' (fun k => (k : ℝ) * x ^ k)]
    simp
  rw [hshift, ← tsum_coe_mul_geometric_of_norm_lt_one hnorm]
  exact hsum.sum_le_tsum _ fun k _ => by positivity

/-- **Cauchy bounds for an inverse, `ε`-scaled.** For `R t = (1 - B t)⁻¹`: if
`‖(1 - B t)⁻¹‖ ≤ M` and `‖B⁽ᵐ⁾‖ ≤ K ε m! ρ⁻ᵐ` (`m ≥ 1`) on `s`, with `0 ≤ ε ≤ 1`, then `R` is
smooth on an open neighbourhood of `s` and `‖R⁽ᵐ⁾‖ ≤ M ε m! (ρ / (2 + 4 K M))⁻ᵐ` (`m ≥ 1`) on
`s`. -/
theorem cauchy_inverse_eps_on {B : ℝ → (H →L[ℝ] H)} {U₀ s : Set ℝ} (hU₀ : IsOpen U₀)
    (hsU₀ : s ⊆ U₀) (hB : ContDiffOn ℝ (⊤ : ℕ∞) B U₀) {K M ε ρ : ℝ} (hρ : 0 < ρ) (hK : 0 ≤ K) (hM0 : 0 ≤ M) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hunit : ∀ t ∈ s, IsUnit (1 - B t)) (hM : ∀ t ∈ s, ‖Ring.inverse (1 - B t)‖ ≤ M)
    (hBK : ∀ t ∈ s, ∀ m : ℕ, 1 ≤ m → ‖iteratedDeriv m B t‖ ≤ K * ε * m.factorial * ρ⁻¹ ^ m) :
    (∃ U : Set ℝ, IsOpen U ∧ s ⊆ U ∧ U ⊆ U₀ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun t => Ring.inverse (1 - B t)) U) ∧
    ∀ t ∈ s, ∀ m : ℕ, 1 ≤ m → ‖iteratedDeriv m (fun t => Ring.inverse (1 - B t)) t‖ ≤
      M * ε * m.factorial * (ρ / (2 + 4 * K * M))⁻¹ ^ m := by
  set R : ℝ → (H →L[ℝ] H) := fun t => Ring.inverse (1 - B t) with hRdef
  set U := U₀ ∩ (fun t => 1 - B t) ⁻¹' {x : H →L[ℝ] H | IsUnit x}
  have hUo : IsOpen U :=
    (continuousOn_const.sub hB.continuousOn).isOpen_inter_preimage hU₀ Units.isOpen
  have hsU : s ⊆ U := fun t ht => ⟨hsU₀ ht, hunit t ht⟩
  have hBat : ∀ t ∈ U, ContDiffAt ℝ (⊤ : ℕ∞) B t := fun t ht => hB.contDiffAt (hU₀.mem_nhds ht.1)
  have hRU : ContDiffOn ℝ (⊤ : ℕ∞) R U := fun t ht =>
    (contDiffAt_inverse_one_sub (hBat t ht) ht.2).contDiffWithinAt
  refine ⟨⟨U, hUo, hsU, Set.inter_subset_left, hRU⟩, ?_⟩
  -- the derivative formula near `s`
  have hB' : ContDiffOn ℝ (⊤ : ℕ∞) (deriv B) U :=
    (hB.deriv_of_isOpen hU₀ (by simp)).mono Set.inter_subset_left
  have hderiv : ∀ t ∈ U, deriv R =ᶠ[𝓝 t] fun t => R t * (deriv B t * R t) := by
    intro t ht
    filter_upwards [hUo.mem_nhds ht] with y hy
    rw [(hasDerivAt_inverse_one_sub ((hBat y hy).differentiableAt (by simp)) hy.2).deriv,
      mul_assoc]
  have hBR : ContDiffOn ℝ (⊤ : ℕ∞) (fun t => deriv B t * R t) U :=
    hB'.mul hRU
  -- constants
  set c := 2 + 4 * K * M with hc
  have hc2 : 2 ≤ c := by nlinarith [mul_nonneg hK hM0]
  set σ := ρ / c with hσ
  set x := 1 / c with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by rw [hx, div_lt_one (by linarith)]; linarith
  have hθ : K * M * (x / (1 - x) ^ 2) ≤ 1 := by
    have hcpos : 0 < c := by linarith
    have hc1 : 0 < c - 1 := by linarith
    have hxe : x / (1 - x) ^ 2 = c / (c - 1) ^ 2 := by
      rw [hx]; field_simp
    rw [hxe, mul_div_assoc', div_le_one (by positivity)]
    rw [hc]
    nlinarith [mul_nonneg hK hM0, sq_nonneg (K * M)]
  have hρσ : ρ⁻¹ = x * σ⁻¹ := by
    rw [hσ, hx, inv_div]; field_simp
  -- the bound at every order, with the factor `ε` from order one on
  suffices hall : ∀ m : ℕ, ∀ t ∈ s,
      ‖iteratedDeriv m R t‖ ≤ M * (if m = 0 then 1 else ε) * m.factorial * σ⁻¹ ^ m by
    intro t ht m hm
    have := hall m t ht
    rwa [if_neg (by omega)] at this
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro t ht
  rcases m with _ | m
  · simpa using hM t ht
  have ih' : ∀ i < m + 1, ∀ t ∈ s, ‖iteratedDeriv i R t‖ ≤ M * i.factorial * σ⁻¹ ^ i := by
    intro i hi t ht
    refine (ih i hi t ht).trans ?_
    have he : (if i = 0 then 1 else ε) ≤ 1 := by split_ifs <;> linarith
    have : 0 ≤ M * i.factorial * σ⁻¹ ^ i := by positivity
    calc M * (if i = 0 then 1 else ε) * i.factorial * σ⁻¹ ^ i
        = (if i = 0 then 1 else ε) * (M * i.factorial * σ⁻¹ ^ i) := by ring
      _ ≤ 1 * (M * i.factorial * σ⁻¹ ^ i) := by gcongr
      _ = _ := one_mul _
  have htU := hsU ht
  rw [iteratedDeriv_succ', (hderiv t htU).iteratedDeriv_eq m]
  refine (norm_iteratedDeriv_mul_le hUo hRU hBR htU m).trans ?_
  set θ := K * M * (x / (1 - x) ^ 2)
  have hθ0 : 0 ≤ θ := by
    have : 0 ≤ 1 - x := by linarith
    positivity
  -- inner Leibniz bound for `B' R`
  have hinner : ∀ n ≤ m, ‖iteratedDeriv n (fun t => deriv B t * R t) t‖ ≤
      n.factorial * θ * ε * σ⁻¹ ^ (n + 1) := by
    intro n hn
    refine (norm_iteratedDeriv_mul_le hUo hB' hRU htU n).trans ?_
    have hterm : ∀ j ∈ range (n + 1), (n.choose j : ℝ) * ‖iteratedDeriv j (deriv B) t‖ *
        ‖iteratedDeriv (n - j) R t‖ ≤
        n.factorial * (K * M) * ε * σ⁻¹ ^ (n + 1) * (((j : ℝ) + 1) * x ^ (j + 1)) := by
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have h1 : ‖iteratedDeriv j (deriv B) t‖ ≤
          K * ε * (j + 1).factorial * ρ⁻¹ ^ (j + 1) := by
        rw [← iteratedDeriv_succ']; exact hBK t ht (j + 1) (by omega)
      have h2 := ih' (n - j) (by omega) t ht
      have hcj : (0 : ℝ) ≤ n.choose j := by positivity
      calc (n.choose j : ℝ) * ‖iteratedDeriv j (deriv B) t‖ * ‖iteratedDeriv (n - j) R t‖
          ≤ (n.choose j : ℝ) * (K * ε * (j + 1).factorial * ρ⁻¹ ^ (j + 1)) *
              (M * (n - j).factorial * σ⁻¹ ^ (n - j)) := by gcongr
        _ = K * M * ε * ((n.choose j : ℝ) * j.factorial * (n - j).factorial) *
              ((j : ℝ) + 1) * (x ^ (j + 1) * (σ⁻¹ ^ (j + 1) * σ⁻¹ ^ (n - j))) := by
            rw [hρσ, mul_pow, Nat.factorial_succ]; push_cast; ring
        _ = n.factorial * (K * M) * ε * σ⁻¹ ^ (n + 1) * (((j : ℝ) + 1) * x ^ (j + 1)) := by
            rw [choose_mul_factorial_real hjn, ← pow_add,
              show j + 1 + (n - j) = n + 1 by omega]
            ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hS := sum_succ_mul_pow_le hx0 hx1 n
    have : 0 ≤ (n.factorial : ℝ) * (K * M) * ε * σ⁻¹ ^ (n + 1) := by positivity
    calc (n.factorial : ℝ) * (K * M) * ε * σ⁻¹ ^ (n + 1) *
          ∑ j ∈ range (n + 1), ((j : ℝ) + 1) * x ^ (j + 1)
        ≤ (n.factorial : ℝ) * (K * M) * ε * σ⁻¹ ^ (n + 1) * (x / (1 - x) ^ 2) := by gcongr
      _ = n.factorial * θ * ε * σ⁻¹ ^ (n + 1) := by ring
  -- outer Leibniz bound
  have hterm : ∀ i ∈ range (m + 1), (m.choose i : ℝ) * ‖iteratedDeriv i R t‖ *
      ‖iteratedDeriv (m - i) (fun t => deriv B t * R t) t‖ ≤
      M * m.factorial * θ * ε * σ⁻¹ ^ (m + 1) := by
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 := ih' i (by omega) t ht
    have h2 := hinner (m - i) (by omega)
    have hci : (0 : ℝ) ≤ m.choose i := by positivity
    calc (m.choose i : ℝ) * ‖iteratedDeriv i R t‖ *
          ‖iteratedDeriv (m - i) (fun t => deriv B t * R t) t‖
        ≤ (m.choose i : ℝ) * (M * i.factorial * σ⁻¹ ^ i) *
            ((m - i).factorial * θ * ε * σ⁻¹ ^ (m - i + 1)) := by gcongr
      _ = M * ((m.choose i : ℝ) * i.factorial * (m - i).factorial) * θ * ε *
            (σ⁻¹ ^ i * σ⁻¹ ^ (m - i + 1)) := by ring
      _ = M * m.factorial * θ * ε * σ⁻¹ ^ (m + 1) := by
        rw [choose_mul_factorial_real him, ← pow_add, show i + (m - i + 1) = m + 1 by omega]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.factorial_succ,
    if_neg (Nat.succ_ne_zero m)]
  have : 0 ≤ M * ε * m.factorial * σ⁻¹ ^ (m + 1) := by positivity
  push_cast
  calc ((m : ℝ) + 1) * (M * m.factorial * θ * ε * σ⁻¹ ^ (m + 1))
      = θ * (((m : ℝ) + 1) * (M * ε * m.factorial * σ⁻¹ ^ (m + 1))) := by ring
    _ ≤ 1 * (((m : ℝ) + 1) * (M * ε * m.factorial * σ⁻¹ ^ (m + 1))) := by gcongr
    _ = M * ε * (((m : ℝ) + 1) * m.factorial) * σ⁻¹ ^ (m + 1) := by ring

/-- **Cauchy bounds for an inverse, `ε`-scaled**, for globally smooth `B`. -/
theorem cauchy_inverse_eps {B : ℝ → (H →L[ℝ] H)} (hB : ContDiff ℝ (⊤ : ℕ∞) B) {s : Set ℝ}
    {K M ε ρ : ℝ} (hρ : 0 < ρ) (hK : 0 ≤ K) (hM0 : 0 ≤ M) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hunit : ∀ t ∈ s, IsUnit (1 - B t)) (hM : ∀ t ∈ s, ‖Ring.inverse (1 - B t)‖ ≤ M)
    (hBK : ∀ t ∈ s, ∀ m : ℕ, 1 ≤ m → ‖iteratedDeriv m B t‖ ≤ K * ε * m.factorial * ρ⁻¹ ^ m) :
    (∃ U : Set ℝ, IsOpen U ∧ s ⊆ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun t => Ring.inverse (1 - B t)) U) ∧
    ∀ t ∈ s, ∀ m : ℕ, 1 ≤ m → ‖iteratedDeriv m (fun t => Ring.inverse (1 - B t)) t‖ ≤
      M * ε * m.factorial * (ρ / (2 + 4 * K * M))⁻¹ ^ m := by
  obtain ⟨⟨U, hU, hsU, -, hR⟩, h⟩ := cauchy_inverse_eps_on isOpen_univ (Set.subset_univ s)
    hB.contDiffOn hρ hK hM0 hε0 hε1 hunit hM hBK
  exact ⟨⟨U, hU, hsU, hR⟩, h⟩

/-- **Cauchy bounds for an inverse.** For `R t = (1 - B t)⁻¹`: `R` is smooth on an open
neighbourhood of `s` where `1 - B` stays invertible, and `‖R⁽ᵐ⁾‖ ≤ M m! (ρ / (2 + 4 K M))⁻ᵐ`
on `s`. -/
theorem cauchy_inverse {B : ℝ → (H →L[ℝ] H)} (hB : ContDiff ℝ (⊤ : ℕ∞) B) {s : Set ℝ}
    {K M ρ : ℝ} (hρ : 0 < ρ) (hK : 0 ≤ K) (hM0 : 0 ≤ M)
    (hunit : ∀ t ∈ s, IsUnit (1 - B t)) (hM : ∀ t ∈ s, ‖Ring.inverse (1 - B t)‖ ≤ M)
    (hBK : ∀ t ∈ s, ∀ m : ℕ, 1 ≤ m → ‖iteratedDeriv m B t‖ ≤ K * m.factorial * ρ⁻¹ ^ m) :
    (∃ U : Set ℝ, IsOpen U ∧ s ⊆ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun t => Ring.inverse (1 - B t)) U) ∧
    ∀ t ∈ s, ∀ m : ℕ, ‖iteratedDeriv m (fun t => Ring.inverse (1 - B t)) t‖ ≤
      M * m.factorial * (ρ / (2 + 4 * K * M))⁻¹ ^ m := by
  obtain ⟨hU, h⟩ := cauchy_inverse_eps hB hρ hK hM0 zero_le_one le_rfl hunit hM
    (fun t ht m hm => by simpa using hBK t ht m hm)
  refine ⟨hU, fun t ht m => ?_⟩
  rcases m with _ | m
  · simpa using hM t ht
  · simpa using h t ht (m + 1) (by omega)

/-- **Cauchy bounds for a composition, `ε`-scaled.** If `‖f‖ ≤ K₁`, `‖f⁽ᵐ⁾‖ ≤ K₁ ε m! ρ⁻ᵐ`
(`m ≥ 1`), and the same for `g` with `K₂`, on `s`, with `0 ≤ ε ≤ 1`, then `‖f ∘ g‖ ≤ K₁ K₂` and
`‖(f ∘ g)⁽ᵐ⁾‖ ≤ K₁ K₂ ε m! (ρ/2)⁻ᵐ` (`m ≥ 1`) on `s`. -/
theorem cauchy_comp_eps_on {f g : ℝ → (H →L[ℝ] H)} {U s : Set ℝ} (hU : IsOpen U)
    (hsU : s ⊆ U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    {K₁ K₂ ε ρ : ℝ} (hρ : 0 < ρ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hf0 : ∀ t ∈ s, ‖f t‖ ≤ K₁)
    (hfK : ∀ t ∈ s, ∀ m : ℕ, 1 ≤ m → ‖iteratedDeriv m f t‖ ≤ K₁ * ε * m.factorial * ρ⁻¹ ^ m)
    (hg0 : ∀ t ∈ s, ‖g t‖ ≤ K₂)
    (hgK : ∀ t ∈ s, ∀ m : ℕ, 1 ≤ m → ‖iteratedDeriv m g t‖ ≤ K₂ * ε * m.factorial * ρ⁻¹ ^ m) :
    (∀ t ∈ s, ‖f t ∘L g t‖ ≤ K₁ * K₂) ∧
    ∀ t ∈ s, ∀ m : ℕ, 1 ≤ m → ‖iteratedDeriv m (fun t => f t ∘L g t) t‖ ≤
      K₁ * K₂ * ε * m.factorial * (ρ / 2)⁻¹ ^ m := by
  refine ⟨fun t ht => (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hf0 t ht) (hg0 t ht) (norm_nonneg _) ((norm_nonneg _).trans (hf0 t ht))), ?_⟩
  intro t ht m hm
  have hK₁ : 0 ≤ K₁ := (norm_nonneg _).trans (hf0 t ht)
  have hK₂ : 0 ≤ K₂ := (norm_nonneg _).trans (hg0 t ht)
  set e : ℕ → ℝ := fun i => if i = 0 then 1 else ε
  have he1 : ∀ i, e i ≤ 1 := fun i => by simp only [e]; split_ifs <;> linarith
  have he0 : ∀ i, 0 ≤ e i := fun i => by simp only [e]; split_ifs <;> linarith
  have hf' : ∀ i, ‖iteratedDeriv i f t‖ ≤ K₁ * e i * i.factorial * ρ⁻¹ ^ i := fun i => by
    rcases i with _ | i
    · simpa [e] using hf0 t ht
    · simpa [e] using hfK t ht (i + 1) (by omega)
  have hg' : ∀ i, ‖iteratedDeriv i g t‖ ≤ K₂ * e i * i.factorial * ρ⁻¹ ^ i := fun i => by
    rcases i with _ | i
    · simpa [e] using hg0 t ht
    · simpa [e] using hgK t ht (i + 1) (by omega)
  have h := norm_iteratedDeriv_mul_le hU hf hg (hsU ht) m
  have heq : (fun t => f t ∘L g t) = fun t => f t * g t := rfl
  rw [heq]
  refine h.trans ?_
  have hterm : ∀ i ∈ range (m + 1), (m.choose i : ℝ) * ‖iteratedDeriv i f t‖ *
      ‖iteratedDeriv (m - i) g t‖ ≤ K₁ * K₂ * ε * m.factorial * ρ⁻¹ ^ m := by
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hee : e i * e (m - i) ≤ ε := by
      by_cases hi0 : i = 0
      · simp only [e, hi0, if_true, Nat.sub_zero, if_neg (show m ≠ 0 by omega), one_mul,
          le_refl]
      · have : e i = ε := by simp only [e, hi0, if_false]
        rw [this]
        calc ε * e (m - i) ≤ ε * 1 := by gcongr; exact he1 _
          _ = ε := mul_one ε
    have hc : (0 : ℝ) ≤ m.choose i := by positivity
    have hpos : 0 ≤ K₁ * K₂ * m.factorial * ρ⁻¹ ^ m := by positivity
    calc (m.choose i : ℝ) * ‖iteratedDeriv i f t‖ * ‖iteratedDeriv (m - i) g t‖
        ≤ (m.choose i : ℝ) * (K₁ * e i * i.factorial * ρ⁻¹ ^ i) *
            (K₂ * e (m - i) * (m - i).factorial * ρ⁻¹ ^ (m - i)) := by
          gcongr
          · exact hf' i
          · exact hg' (m - i)
      _ = (e i * e (m - i)) * (K₁ * K₂ * ((m.choose i : ℝ) * i.factorial * (m - i).factorial) *
            (ρ⁻¹ ^ i * ρ⁻¹ ^ (m - i))) := by ring
      _ = (e i * e (m - i)) * (K₁ * K₂ * m.factorial * ρ⁻¹ ^ m) := by
        rw [choose_mul_factorial_real him, pow_mul_pow_sub him]
      _ ≤ ε * (K₁ * K₂ * m.factorial * ρ⁻¹ ^ m) := by gcongr
      _ = K₁ * K₂ * ε * m.factorial * ρ⁻¹ ^ m := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hm2 : ((m + 1 : ℕ) : ℝ) ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : (ρ / 2)⁻¹ ^ m = 2 ^ m * ρ⁻¹ ^ m := by
    rw [inv_div, div_eq_mul_inv, mul_pow]
  rw [h2]
  have : 0 ≤ K₁ * K₂ * ε * m.factorial * ρ⁻¹ ^ m := by positivity
  calc ((m + 1 : ℕ) : ℝ) * (K₁ * K₂ * ε * m.factorial * ρ⁻¹ ^ m)
      ≤ 2 ^ m * (K₁ * K₂ * ε * m.factorial * ρ⁻¹ ^ m) := by gcongr
    _ = K₁ * K₂ * ε * m.factorial * (2 ^ m * ρ⁻¹ ^ m) := by ring

/-- First and second derivatives of `R t = (1 - B t)⁻¹`:
`‖R'‖ + ‖R''‖ ≤ 2 M² (‖B'‖ + ‖B''‖) + 2 M³ ‖B'‖²` on `s`. -/
theorem norm_deriv_inverse_le_on {B : ℝ → (H →L[ℝ] H)} {U₀ s : Set ℝ} (hU₀ : IsOpen U₀)
    (hsU₀ : s ⊆ U₀) (hB : ContDiffOn ℝ (⊤ : ℕ∞) B U₀) {M : ℝ} (hM0 : 0 ≤ M) (hunit : ∀ t ∈ s, IsUnit (1 - B t))
    (hM : ∀ t ∈ s, ‖Ring.inverse (1 - B t)‖ ≤ M) :
    ∀ t ∈ s, ‖iteratedDeriv 1 (fun t => Ring.inverse (1 - B t)) t‖ +
        ‖iteratedDeriv 2 (fun t => Ring.inverse (1 - B t)) t‖ ≤
      2 * M ^ 2 * (‖iteratedDeriv 1 B t‖ + ‖iteratedDeriv 2 B t‖) +
        2 * M ^ 3 * ‖iteratedDeriv 1 B t‖ ^ 2 := by
  intro t ht
  set R : ℝ → (H →L[ℝ] H) := fun t => Ring.inverse (1 - B t) with hRdef
  set U := U₀ ∩ (fun t => 1 - B t) ⁻¹' {x : H →L[ℝ] H | IsUnit x}
  have hUo : IsOpen U :=
    (continuousOn_const.sub hB.continuousOn).isOpen_inter_preimage hU₀ Units.isOpen
  have htU : t ∈ U := ⟨hsU₀ ht, hunit t ht⟩
  have hBat : ∀ t ∈ U, ContDiffAt ℝ (⊤ : ℕ∞) B t := fun t ht => hB.contDiffAt (hU₀.mem_nhds ht.1)
  have hRU : ContDiffOn ℝ (⊤ : ℕ∞) R U := fun t ht =>
    (contDiffAt_inverse_one_sub (hBat t ht) ht.2).contDiffWithinAt
  have hB'U : ContDiffOn ℝ (⊤ : ℕ∞) (deriv B) U :=
    (hB.deriv_of_isOpen hU₀ (by simp)).mono Set.inter_subset_left
  have hderiv : deriv R =ᶠ[𝓝 t] fun t => R t * (deriv B t * R t) := by
    filter_upwards [hUo.mem_nhds htU] with y hy
    rw [(hasDerivAt_inverse_one_sub ((hBat y hy).differentiableAt (by simp)) hy.2).deriv,
      mul_assoc]
  have hBR : ContDiffOn ℝ (⊤ : ℕ∞) (fun t => deriv B t * R t) U := hB'U.mul hRU
  have hR0 : ‖R t‖ ≤ M := hM t ht
  have hd1 : ‖iteratedDeriv 1 R t‖ ≤ M ^ 2 * ‖iteratedDeriv 1 B t‖ := by
    rw [iteratedDeriv_one, hderiv.eq_of_nhds, iteratedDeriv_one]
    calc ‖R t * (deriv B t * R t)‖ ≤ ‖R t‖ * (‖deriv B t‖ * ‖R t‖) :=
          (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ M * (‖deriv B t‖ * M) := by gcongr
      _ = M ^ 2 * ‖deriv B t‖ := by ring
  have hBR1 : ‖iteratedDeriv 1 (fun t => deriv B t * R t) t‖ ≤
      M * ‖iteratedDeriv 2 B t‖ + M ^ 2 * ‖iteratedDeriv 1 B t‖ ^ 2 := by
    refine (norm_iteratedDeriv_mul_le hUo hB'U hRU htU 1).trans ?_
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero,
      Nat.sub_self]
    have e2 : iteratedDeriv 1 (deriv B) t = iteratedDeriv 2 B t := by
      rw [← iteratedDeriv_succ']
    have e1 : deriv B t = iteratedDeriv 1 B t := by rw [iteratedDeriv_one]
    rw [e2, ← e1]
    have hd1' : ‖iteratedDeriv 1 R t‖ ≤ M ^ 2 * ‖deriv B t‖ := by rw [e1]; exact hd1
    have h1 := mul_le_mul_of_nonneg_left hd1' (norm_nonneg (deriv B t))
    have h2 := mul_le_mul_of_nonneg_left hR0 (norm_nonneg (iteratedDeriv 2 B t))
    nlinarith
  have hd2 : ‖iteratedDeriv 2 R t‖ ≤ M ^ 2 * ‖iteratedDeriv 2 B t‖ +
      2 * M ^ 3 * ‖iteratedDeriv 1 B t‖ ^ 2 := by
    rw [iteratedDeriv_succ', hderiv.iteratedDeriv_eq 1]
    refine (norm_iteratedDeriv_mul_le hUo hRU hBR htU 1).trans ?_
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero,
      Nat.sub_self]
    have hBR0 : ‖deriv B t * R t‖ ≤ ‖iteratedDeriv 1 B t‖ * M := by
      rw [iteratedDeriv_one]
      exact (norm_mul_le _ _).trans (by gcongr)
    nlinarith [norm_nonneg (iteratedDeriv 2 B t), norm_nonneg (iteratedDeriv 1 B t),
      norm_nonneg (R t), norm_nonneg (iteratedDeriv 1 R t),
      norm_nonneg (iteratedDeriv 1 (fun t => deriv B t * R t) t), norm_nonneg (deriv B t * R t)]
  nlinarith [norm_nonneg (iteratedDeriv 2 B t), norm_nonneg (iteratedDeriv 1 B t),
    sq_nonneg M, mul_nonneg hM0 (sq_nonneg M)]

/-- First and second derivatives of `R t = (1 - B t)⁻¹`, for globally smooth `B`. -/
theorem norm_deriv_inverse_le {B : ℝ → (H →L[ℝ] H)} (hB : ContDiff ℝ (⊤ : ℕ∞) B) {s : Set ℝ}
    {M : ℝ} (hM0 : 0 ≤ M) (hunit : ∀ t ∈ s, IsUnit (1 - B t))
    (hM : ∀ t ∈ s, ‖Ring.inverse (1 - B t)‖ ≤ M) :
    ∀ t ∈ s, ‖iteratedDeriv 1 (fun t => Ring.inverse (1 - B t)) t‖ +
        ‖iteratedDeriv 2 (fun t => Ring.inverse (1 - B t)) t‖ ≤
      2 * M ^ 2 * (‖iteratedDeriv 1 B t‖ + ‖iteratedDeriv 2 B t‖) +
        2 * M ^ 3 * ‖iteratedDeriv 1 B t‖ ^ 2 :=
  norm_deriv_inverse_le_on isOpen_univ (Set.subset_univ s) hB.contDiffOn hM0 hunit hM

/-- **Cauchy bounds for a composition, `ε`-scaled**, for globally smooth `f`, `g`. -/
theorem cauchy_comp_eps {f g : ℝ → (H →L[ℝ] H)} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) {s : Set ℝ} {K₁ K₂ ε ρ : ℝ} (hρ : 0 < ρ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hf0 : ∀ t ∈ s, ‖f t‖ ≤ K₁)
    (hfK : ∀ t ∈ s, ∀ m : ℕ, 1 ≤ m → ‖iteratedDeriv m f t‖ ≤ K₁ * ε * m.factorial * ρ⁻¹ ^ m)
    (hg0 : ∀ t ∈ s, ‖g t‖ ≤ K₂)
    (hgK : ∀ t ∈ s, ∀ m : ℕ, 1 ≤ m → ‖iteratedDeriv m g t‖ ≤ K₂ * ε * m.factorial * ρ⁻¹ ^ m) :
    (∀ t ∈ s, ‖f t ∘L g t‖ ≤ K₁ * K₂) ∧
    ∀ t ∈ s, ∀ m : ℕ, 1 ≤ m → ‖iteratedDeriv m (fun t => f t ∘L g t) t‖ ≤
      K₁ * K₂ * ε * m.factorial * (ρ / 2)⁻¹ ^ m :=
  cauchy_comp_eps_on isOpen_univ (Set.subset_univ s) hf.contDiffOn hg.contDiffOn hρ hε0 hε1
    hf0 hfK hg0 hgK

/-- Derivatives of a matrix element `t ↦ ⟪v, X t w⟫` are bounded by those of `X`. -/
theorem norm_iteratedDeriv_inner_le {X : ℝ → (H →L[ℝ] H)} {U : Set ℝ} (hU : IsOpen U)
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U) {t : ℝ} (ht : t ∈ U) (v w : H) (m : ℕ) :
    ‖iteratedDeriv m (fun t => ⟪v, X t w⟫_ℝ) t‖ ≤ ‖v‖ * ‖w‖ * ‖iteratedDeriv m X t‖ := by
  let L : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ H w)
  have hL : ‖L‖ ≤ ‖v‖ * ‖w‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T => ?_
    calc ‖L T‖ = |⟪v, T w⟫_ℝ| := Real.norm_eq_abs _
      _ ≤ ‖v‖ * ‖T w‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖T‖ * ‖w‖) := by gcongr; exact T.le_opNorm w
      _ = ‖v‖ * ‖w‖ * ‖T‖ := by ring
  have h := ContinuousLinearMap.norm_iteratedFDeriv_comp_left L (hX.contDiffAt (hU.mem_nhds ht))
    (n := m) (by exact_mod_cast le_top)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  have heq : (L ∘ X) = fun t => ⟪v, X t w⟫_ℝ := rfl
  rw [heq] at h
  exact h.trans (by gcongr)

end Operators

/-! ### A calculus of Cauchy bounds

`CauchyBound f U s A ε ρ`: `f` is smooth on `U` and `‖f⁽ᵐ⁾(t)‖ ≤ A(t) w_m m! ρ⁻ᵐ` on `s`, with the
weight `w_0 = 1`, `w_m = ε` for `m ≥ 1` (so `ε = 1` gives all-order Cauchy bounds). The amplitude
`A` may depend on `t`. The bounds are preserved by continuous bilinear maps of norm `≤ 1`
(products, application, inner products), continuous linear maps, sums, constants and inverses. -/

/-- The weight `w_0 = 1`, `w_m = ε` (`m ≥ 1`). -/
def cauchyWt (ε : ℝ) (m : ℕ) : ℝ := if m = 0 then 1 else ε

theorem cauchyWt_zero (ε : ℝ) : cauchyWt ε 0 = 1 := rfl

theorem cauchyWt_of_pos (ε : ℝ) {m : ℕ} (hm : 1 ≤ m) : cauchyWt ε m = ε := by
  simp [cauchyWt, show m ≠ 0 by omega]

theorem cauchyWt_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (m : ℕ) : 0 ≤ cauchyWt ε m := by
  unfold cauchyWt; split_ifs <;> linarith

theorem cauchyWt_le_one {ε : ℝ} (hε1 : ε ≤ 1) (m : ℕ) : cauchyWt ε m ≤ 1 := by
  unfold cauchyWt; split_ifs <;> linarith

theorem cauchyWt_mono {ε ε' : ℝ} (h : ε ≤ ε') (m : ℕ) : cauchyWt ε m ≤ cauchyWt ε' m := by
  unfold cauchyWt; split_ifs <;> linarith

theorem cauchyWt_mul_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {m i : ℕ} (hi : i ≤ m) :
    cauchyWt ε i * cauchyWt ε (m - i) ≤ cauchyWt ε m := by
  by_cases hm : m = 0
  · subst hm; obtain rfl : i = 0 := by omega
    simp [cauchyWt]
  rw [cauchyWt_of_pos ε (by omega : 1 ≤ m)]
  by_cases hi0 : i = 0
  · subst hi0; simp [cauchyWt, hm]
  · rw [cauchyWt_of_pos ε (by omega : 1 ≤ i)]
    calc ε * cauchyWt ε (m - i) ≤ ε * 1 := by gcongr; exact cauchyWt_le_one hε1 _
      _ = ε := mul_one ε

/-- The Leibniz sum of two Cauchy-shaped sequences. -/
theorem leibniz_shape {a b : ℕ → ℝ} {A B ε ρ : ℝ} (hρ : 0 < ρ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ i, a i ≤ A * cauchyWt ε i * i.factorial * ρ⁻¹ ^ i)
    (hb : ∀ i, b i ≤ B * cauchyWt ε i * i.factorial * ρ⁻¹ ^ i)
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i) (m : ℕ) :
    ∑ i ∈ range (m + 1), (m.choose i : ℝ) * a i * b (m - i) ≤
      A * B * cauchyWt ε m * m.factorial * (ρ / 2)⁻¹ ^ m := by
  have hterm : ∀ i ∈ range (m + 1), (m.choose i : ℝ) * a i * b (m - i) ≤
      A * B * cauchyWt ε m * m.factorial * ρ⁻¹ ^ m := by
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hc : (0 : ℝ) ≤ m.choose i := by positivity
    have hw := cauchyWt_mul_le hε0 hε1 him
    have hpos : 0 ≤ A * B * m.factorial * ρ⁻¹ ^ m := by positivity
    calc (m.choose i : ℝ) * a i * b (m - i)
        ≤ (m.choose i : ℝ) * (A * cauchyWt ε i * i.factorial * ρ⁻¹ ^ i) *
            (B * cauchyWt ε (m - i) * (m - i).factorial * ρ⁻¹ ^ (m - i)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (ha i) hc) (hb (m - i)) (hb0 _)
            (mul_nonneg hc ((ha0 i).trans (ha i)))
      _ = (cauchyWt ε i * cauchyWt ε (m - i)) *
            (A * B * ((m.choose i : ℝ) * i.factorial * (m - i).factorial) *
              (ρ⁻¹ ^ i * ρ⁻¹ ^ (m - i))) := by ring
      _ = (cauchyWt ε i * cauchyWt ε (m - i)) * (A * B * m.factorial * ρ⁻¹ ^ m) := by
        rw [choose_mul_factorial_real him, pow_mul_pow_sub him]
      _ ≤ cauchyWt ε m * (A * B * m.factorial * ρ⁻¹ ^ m) := by gcongr
      _ = A * B * cauchyWt ε m * m.factorial * ρ⁻¹ ^ m := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hm2 : ((m + 1 : ℕ) : ℝ) ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : (ρ / 2)⁻¹ ^ m = 2 ^ m * ρ⁻¹ ^ m := by rw [inv_div, div_eq_mul_inv, mul_pow]
  rw [h2]
  have : 0 ≤ A * B * cauchyWt ε m * m.factorial * ρ⁻¹ ^ m := by
    have := cauchyWt_nonneg hε0 m
    positivity
  calc ((m + 1 : ℕ) : ℝ) * (A * B * cauchyWt ε m * m.factorial * ρ⁻¹ ^ m)
      ≤ 2 ^ m * (A * B * cauchyWt ε m * m.factorial * ρ⁻¹ ^ m) := by gcongr
    _ = A * B * cauchyWt ε m * m.factorial * (2 ^ m * ρ⁻¹ ^ m) := by ring

section CauchyBound

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `f` is smooth on `U`, with `‖f⁽ᵐ⁾(t)‖ ≤ A(t) w_m m! ρ⁻ᵐ` for `t ∈ s`. -/
structure CauchyBound (f : ℝ → E) (U s : Set ℝ) (A : ℝ → ℝ) (ε ρ : ℝ) : Prop where
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) f U
  bound : ∀ t ∈ s, ∀ m : ℕ, ‖iteratedDeriv m f t‖ ≤ A t * cauchyWt ε m * m.factorial * ρ⁻¹ ^ m

namespace CauchyBound

variable {f g : ℝ → E} {U s : Set ℝ} {A B : ℝ → ℝ} {ε ρ : ℝ}

theorem amp_nonneg (h : CauchyBound f U s A ε ρ) {t : ℝ} (ht : t ∈ s) : 0 ≤ A t := by
  have := h.bound t ht 0
  simp [cauchyWt] at this
  exact (norm_nonneg _).trans this

theorem norm_le (h : CauchyBound f U s A ε ρ) {t : ℝ} (ht : t ∈ s) : ‖f t‖ ≤ A t := by
  simpa [cauchyWt] using h.bound t ht 0

theorem deriv_le (h : CauchyBound f U s A ε ρ) {t : ℝ} (ht : t ∈ s) {m : ℕ} (hm : 1 ≤ m) :
    ‖iteratedDeriv m f t‖ ≤ A t * ε * m.factorial * ρ⁻¹ ^ m := by
  simpa [cauchyWt_of_pos ε hm] using h.bound t ht m

/-- Weakening. -/
theorem mono (h : CauchyBound f U s A ε ρ) {A' : ℝ → ℝ} {ε' ρ' : ℝ} (hε0 : 0 ≤ ε)
    (hA : ∀ t ∈ s, A t ≤ A' t) (hεε : ε ≤ ε') (hρ' : 0 < ρ') (hρρ : ρ' ≤ ρ) :
    CauchyBound f U s A' ε' ρ' := by
  refine ⟨h.smooth, fun t ht m => (h.bound t ht m).trans ?_⟩
  have hA0 := h.amp_nonneg ht
  have hw := cauchyWt_nonneg hε0 m
  have hinv : ρ⁻¹ ^ m ≤ ρ'⁻¹ ^ m :=
    pow_le_pow_left₀ (inv_nonneg.2 (hρ'.le.trans hρρ)) (inv_anti₀ hρ' hρρ) m
  have hw' := cauchyWt_nonneg (hε0.trans hεε) m
  have h1 : A t * cauchyWt ε m ≤ A' t * cauchyWt ε' m :=
    mul_le_mul (hA t ht) (cauchyWt_mono hεε m) hw (hA0.trans (hA t ht))
  have hf : (0 : ℝ) ≤ m.factorial := by positivity
  have hA'0 : 0 ≤ A' t * cauchyWt ε' m * m.factorial :=
    mul_nonneg (mul_nonneg (hA0.trans (hA t ht)) hw') hf
  exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hf) hinv
    (pow_nonneg (inv_nonneg.2 (hρ'.le.trans hρρ)) m) hA'0

theorem subset (h : CauchyBound f U s A ε ρ) {U' s' : Set ℝ} (hU : U' ⊆ U) (hs : s' ⊆ s) :
    CauchyBound f U' s' A ε ρ :=
  ⟨h.smooth.mono hU, fun t ht m => h.bound t (hs ht) m⟩

/-- Functions that agree on the open set `U` have the same bounds. -/
theorem congr (h : CauchyBound f U s A ε ρ) (hU : IsOpen U) (hsU : s ⊆ U)
    (hfg : ∀ t ∈ U, f t = g t) : CauchyBound g U s A ε ρ := by
  refine ⟨h.smooth.congr fun t ht => (hfg t ht).symm, fun t ht m => ?_⟩
  have heq : f =ᶠ[𝓝 t] g := Filter.eventually_of_mem (hU.mem_nhds (hsU ht)) hfg
  rw [← heq.iteratedDeriv_eq m]
  exact h.bound t ht m

theorem const (v : E) (U s : Set ℝ) {ε ρ : ℝ} (hε0 : 0 ≤ ε) (hρ : 0 < ρ) :
    CauchyBound (fun _ => v) U s (fun _ => ‖v‖) ε ρ := by
  refine ⟨contDiffOn_const, fun t _ m => ?_⟩
  rw [iteratedDeriv_const]
  have := cauchyWt_nonneg hε0 m
  split_ifs with hm
  · subst hm; simp [cauchyWt]
  · simp only [norm_zero]; positivity

theorem add (hf : CauchyBound f U s A ε ρ) (hg : CauchyBound g U s B ε ρ) (hU : IsOpen U)
    (hsU : s ⊆ U) : CauchyBound (fun t => f t + g t) U s (fun t => A t + B t) ε ρ := by
  refine ⟨hf.smooth.add hg.smooth, fun t ht m => ?_⟩
  have hUt : U ∈ 𝓝 t := hU.mem_nhds (hsU ht)
  have e : iteratedDeriv m (fun t => f t + g t) t = iteratedDeriv m f t + iteratedDeriv m g t :=
    iteratedDeriv_add ((hf.smooth.contDiffAt hUt).of_le (by exact_mod_cast le_top))
      ((hg.smooth.contDiffAt hUt).of_le (by exact_mod_cast le_top))
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 := hf.bound t ht m
  have h2 := hg.bound t ht m
  linarith

/-- Continuous linear maps. -/
theorem clm (hf : CauchyBound f U s A ε ρ) (hU : IsOpen U) (hsU : s ⊆ U) (L : E →L[ℝ] F)
    {c : ℝ} (hc : 0 ≤ c) (hL : ‖L‖ ≤ c) :
    CauchyBound (fun t => L (f t)) U s (fun t => c * A t) ε ρ := by
  refine ⟨L.contDiff.comp_contDiffOn hf.smooth, fun t ht m => ?_⟩
  have h := ContinuousLinearMap.norm_iteratedFDeriv_comp_left L
    (hf.smooth.contDiffAt (hU.mem_nhds (hsU ht))) (n := m) (by exact_mod_cast le_top)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  have e : (⇑L ∘ f) = fun t => L (f t) := rfl
  rw [e] at h
  refine h.trans ?_
  calc ‖L‖ * ‖iteratedDeriv m f t‖ ≤ c * (A t * cauchyWt ε m * m.factorial * ρ⁻¹ ^ m) :=
        mul_le_mul hL (hf.bound t ht m) (norm_nonneg _) hc
    _ = c * A t * cauchyWt ε m * m.factorial * ρ⁻¹ ^ m := by ring

/-- Continuous bilinear maps of norm at most one. -/
theorem bilinear (hf : CauchyBound f U s A ε ρ) {g : ℝ → F} (hg : CauchyBound g U s B ε ρ)
    (hU : IsOpen U) (hsU : s ⊆ U) (hρ : 0 < ρ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (Bm : E →L[ℝ] F →L[ℝ] G) (hBm : ‖Bm‖ ≤ 1) :
    CauchyBound (fun t => Bm (f t) (g t)) U s (fun t => A t * B t) ε (ρ / 2) := by
  refine ⟨Bm.isBoundedBilinearMap.contDiff.comp_contDiffOn (hf.smooth.prodMk hg.smooth),
    fun t ht m => ?_⟩
  have htU := hsU ht
  have h := ContinuousLinearMap.norm_iteratedFDerivWithin_le_of_bilinear Bm hf.smooth hg.smooth
    hU.uniqueDiffOn htU (n := m) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen m hU htU, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  have hsum : ∀ i ∈ range (m + 1), (m.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f U t‖ *
      ‖iteratedFDerivWithin ℝ (m - i) g U t‖ =
      (m.choose i : ℝ) * ‖iteratedDeriv i f t‖ * ‖iteratedDeriv (m - i) g t‖ := fun i _ => by
    rw [iteratedFDerivWithin_of_isOpen i hU htU, iteratedFDerivWithin_of_isOpen (m - i) hU htU,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  rw [Finset.sum_congr rfl hsum] at h
  have hL := leibniz_shape (a := fun i => ‖iteratedDeriv i f t‖)
    (b := fun i => ‖iteratedDeriv i g t‖) hρ hε0 hε1 (hf.amp_nonneg ht) (hg.amp_nonneg ht)
    (fun i => hf.bound t ht i) (fun i => hg.bound t ht i) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) m
  have hnn : 0 ≤ ∑ i ∈ range (m + 1), (m.choose i : ℝ) * ‖iteratedDeriv i f t‖ *
      ‖iteratedDeriv (m - i) g t‖ := Finset.sum_nonneg fun i _ => by positivity
  calc _ ≤ ‖Bm‖ * _ := h
    _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hBm hnn
    _ ≤ A t * B t * cauchyWt ε m * m.factorial * (ρ / 2)⁻¹ ^ m := by rw [one_mul]; exact hL

/-- Negation. -/
theorem neg (hf : CauchyBound f U s A ε ρ) (hU : IsOpen U) (hsU : s ⊆ U) :
    CauchyBound (fun t => -f t) U s A ε ρ := by
  have h := hf.clm hU hsU (-ContinuousLinearMap.id ℝ E) zero_le_one
    (by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le)
  exact ⟨h.smooth, fun t ht m => by simpa using h.bound t ht m⟩

theorem sub (hf : CauchyBound f U s A ε ρ) (hg : CauchyBound g U s B ε ρ) (hU : IsOpen U)
    (hsU : s ⊆ U) : CauchyBound (fun t => f t - g t) U s (fun t => A t + B t) ε ρ := by
  have h := hf.add (hg.neg hU hsU) hU hsU
  exact ⟨by simpa [sub_eq_add_neg] using h.smooth,
    fun t ht m => by simpa [sub_eq_add_neg] using h.bound t ht m⟩

/-- Finite sums. -/
theorem sum {ι : Type*} (I : Finset ι) {f : ι → ℝ → E} {A : ι → ℝ → ℝ}
    (hf : ∀ i ∈ I, CauchyBound (f i) U s (A i) ε ρ) (hU : IsOpen U) (hsU : s ⊆ U)
    (hε0 : 0 ≤ ε) (hρ : 0 < ρ) :
    CauchyBound (fun t => ∑ i ∈ I, f i t) U s (fun t => ∑ i ∈ I, A i t) ε ρ := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using CauchyBound.const (0 : E) U s hε0 hρ
  | insert a I ha ih =>
    have h1 := hf a (Finset.mem_insert_self a I)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h := h1.add h2 hU hsU
    exact ⟨by simpa [Finset.sum_insert ha] using h.smooth,
      fun t ht m => by simpa [Finset.sum_insert ha] using h.bound t ht m⟩

end CauchyBound

end CauchyBound

/-- Inverses: from order-`m ≥ 1` bounds `K ε m! ρ⁻ᵐ` for `B` and `‖(1 - B)⁻¹‖ ≤ M` on `s`, a
Cauchy bound with amplitude `M` and radius `ρ / (2 + 4 K M)` on an open neighbourhood of `s`. -/
theorem CauchyBound.inverse {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {B : ℝ → (H →L[ℝ] H)} {U s : Set ℝ} {A : ℝ → ℝ} {K M ε ρ : ℝ}
    (hB : CauchyBound B U s A ε ρ) (hU : IsOpen U) (hsU : s ⊆ U) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hM0 : 0 ≤ M) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hAK : ∀ t ∈ s, A t ≤ K)
    (hunit : ∀ t ∈ s, IsUnit (1 - B t)) (hM : ∀ t ∈ s, ‖Ring.inverse (1 - B t)‖ ≤ M) :
    ∃ U' : Set ℝ, IsOpen U' ∧ s ⊆ U' ∧ U' ⊆ U ∧
      CauchyBound (fun t => Ring.inverse (1 - B t)) U' s (fun _ => M) ε
        (ρ / (2 + 4 * K * M)) := by
  have hBK : ∀ t ∈ s, ∀ m : ℕ, 1 ≤ m → ‖iteratedDeriv m B t‖ ≤ K * ε * m.factorial * ρ⁻¹ ^ m :=
    fun t ht m hm => (hB.deriv_le ht hm).trans (by
      have := hB.amp_nonneg ht
      gcongr
      exact hAK t ht)
  obtain ⟨⟨U', hU', hsU', hU'U, hR⟩, hbd⟩ :=
    cauchy_inverse_eps_on hU hsU hB.smooth hρ hK hM0 hε0 hε1 hunit hM hBK
  refine ⟨U', hU', hsU', hU'U, hR, fun t ht m => ?_⟩
  rcases m with _ | m
  · simpa [cauchyWt] using hM t ht
  · rw [cauchyWt_of_pos ε (by omega)]
    exact hbd t ht (m + 1) (by omega)

end LTFixedRank
