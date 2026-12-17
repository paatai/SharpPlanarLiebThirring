import LTFixedRank.Screen.Joining.Matrix

/-!
# The scattering system for the incident fields (paper, Section 3.2)

Abstract form of the paper's argument from the scattering series to `(rep1)`. Index set `ι` (the
discs) and a point set `X`. Fix the exterior point `y` and write `β_j = b_j(y)`. On a ball `U_i`
around the centre `x_i` of disc `i`, the incident field `h_i` (the field scattered by the other
discs) satisfies, whenever `|h_j| ≤ λ β_j` on every `U_j`, the approximate scattering relation

`|h_i(x) + ∑_{j ≠ i} b_j(x) (β_j + h_j(x_j)) / τ_j| ≤ ∑_{j ≠ i} b_j(x) (ε + η λ) β_j / τ_j`

(the single-component point-source formula gives the `ε` part and the incident-field formula
the `η λ` part, `η ~ √τ A / r`). With the row bounds `b_j ≤ C₁ K_ij` on `U_i` and
`∑_j K_ij β_j / τ_j ≤ C₂ β_i`, and the weighted inverse bound `C₃` for `H = diag τ + K`:

* `scattering_sup_le`: if `C₁ C₂ (C₃ C₂ + 1) η ≤ 1/2`, then `|h_i| ≤ Λ β_i` on `U_i`, with
  `Λ = 2 C₁ C₂ (C₃ + (C₃ C₂ + 1) ε)` (given only that some finite bound exists a priori);
* `scattering_centres`: `d_i = β_i + h_i(x_i)` satisfies
  `|d_i / τ_i - (H⁻¹ β)_i| ≤ C₃ C₂ (ε + η Λ) β_i / τ_i`;
* `rep1_of_scattering`: an outgoing representation at an exterior `x` gives `(rep1)`,
  `|F - Φ + ∑_j b_j(x) (H⁻¹ β)_j| ≤ (C₃ C₂ + 1)(ε + η Λ) ∑_j b_j(x) β_j / τ_j`.

This replaces the paper's Neumann inversion of `I + L Z⁻¹ E` by a direct bootstrap on the
smallest admissible `λ`; no Banach space of homogeneous functions is needed.
-/

open Matrix Finset

noncomputable section

namespace LTFixedRank

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*}

/-- The hypotheses of the scattering system. -/
structure ScatterHyp (τ β : ι → ℝ) (K : Matrix ι ι ℝ) (U : ι → Set X) (ctr : ι → X)
    (b h : ι → X → ℝ) (C₁ C₂ C₃ ε η : ℝ) : Prop where
  τ_pos : ∀ i, 0 < τ i
  β_nonneg : ∀ i, 0 ≤ β i
  K_nonneg : ∀ i j, 0 ≤ K i j
  K_diag : ∀ i, K i i = 0
  C₁_nonneg : 0 ≤ C₁
  C₂_nonneg : 0 ≤ C₂
  C₃_nonneg : 0 ≤ C₃
  ε_nonneg : 0 ≤ ε
  η_nonneg : 0 ≤ η
  ctr_mem : ∀ i, ctr i ∈ U i
  b_ctr : ∀ i j, i ≠ j → b j (ctr i) = K i j
  b_near : ∀ i j, i ≠ j → ∀ x ∈ U i, 0 ≤ b j x ∧ b j x ≤ C₁ * K i j
  row : ∀ i, ∑ j, K i j * β j / τ j ≤ C₂ * β i
  H_unit : IsUnit (marginH τ K).det
  inv : ∀ (e : ι → ℝ) (s : ℝ), 0 ≤ s → (∀ i, |e i| ≤ s * β i) →
    ∀ i, |((marginH τ K)⁻¹ *ᵥ e) i| ≤ C₃ * s * β i / τ i
  bdd : ∃ lam₀, ∀ i, ∀ x ∈ U i, |h i x| ≤ lam₀ * β i
  rep : ∀ lam : ℝ, 0 ≤ lam → (∀ j, ∀ x ∈ U j, |h j x| ≤ lam * β j) → ∀ i, ∀ x ∈ U i,
    |h i x + ∑ j ∈ univ.erase i, b j x * (β j + h j (ctr j)) / τ j| ≤
      ∑ j ∈ univ.erase i, b j x * ((ε + η * lam) * β j) / τ j

namespace ScatterHyp

variable {τ β : ι → ℝ} {K : Matrix ι ι ℝ} {U : ι → Set X} {ctr : ι → X} {b h : ι → X → ℝ}
  {C₁ C₂ C₃ ε η : ℝ} (H : ScatterHyp τ β K U ctr b h C₁ C₂ C₃ ε η)
include H

/-- `d_j = β_j + h_j(x_j)`. -/
def amp (_H : ScatterHyp τ β K U ctr b h C₁ C₂ C₃ ε η) (j : ι) : ℝ := β j + h j (ctr j)

/-- `Σ_{j≠i} K_ij β_j / τ_j ≤ C₂ β_i`. -/
lemma row_erase_le (i : ι) : ∑ j ∈ univ.erase i, K i j * β j / τ j ≤ C₂ * β i :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ => by
    have := H.K_nonneg i j; have := H.β_nonneg j; have := H.τ_pos j; positivity).trans (H.row i)

/-- The centre equations: `H Z⁻¹ d = β + e` with `|e| ≤ C₂ (ε + η λ) β`, hence the amplitudes. -/
lemma centres_of_valid {lam : ℝ} (hlam : 0 ≤ lam) (hv : ∀ j, ∀ x ∈ U j, |h j x| ≤ lam * β j)
    (i : ι) :
    |H.amp i / τ i - ((marginH τ K)⁻¹ *ᵥ β) i| ≤ C₃ * (C₂ * (ε + η * lam)) * β i / τ i := by
  set w : ι → ℝ := fun j => H.amp j / τ j
  set e : ι → ℝ := fun i => H.amp i + ∑ j ∈ univ.erase i, K i j * H.amp j / τ j - β i
  have hs : 0 ≤ C₂ * (ε + η * lam) :=
    mul_nonneg H.C₂_nonneg (add_nonneg H.ε_nonneg (mul_nonneg H.η_nonneg hlam))
  have he : ∀ i, |e i| ≤ C₂ * (ε + η * lam) * β i := by
    intro i
    have hr := H.rep lam hlam hv i (ctr i) (H.ctr_mem i)
    have hei : e i = h i (ctr i) + ∑ j ∈ univ.erase i, b j (ctr i) * (β j + h j (ctr j)) / τ j := by
      simp only [e, amp]
      have hs : ∑ j ∈ univ.erase i, b j (ctr i) * (β j + h j (ctr j)) / τ j =
          ∑ j ∈ univ.erase i, K i j * (β j + h j (ctr j)) / τ j :=
        Finset.sum_congr rfl fun j hj => by rw [H.b_ctr i j (Finset.ne_of_mem_erase hj).symm]
      rw [hs]; ring
    rw [hei]
    refine hr.trans ?_
    calc ∑ j ∈ univ.erase i, b j (ctr i) * ((ε + η * lam) * β j) / τ j
        = (ε + η * lam) * ∑ j ∈ univ.erase i, K i j * β j / τ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [H.b_ctr i j (Finset.ne_of_mem_erase hj).symm]; ring
      _ ≤ (ε + η * lam) * (C₂ * β i) :=
          mul_le_mul_of_nonneg_left (H.row_erase_le i)
            (add_nonneg H.ε_nonneg (mul_nonneg H.η_nonneg hlam))
      _ = _ := by ring
  have hHw : marginH τ K *ᵥ w = β + e := by
    ext i
    simp only [mulVec, dotProduct, marginH_apply, add_mul, ite_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.add_apply, e, w]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), H.K_diag, zero_mul, zero_add]
    have := H.τ_pos i
    field_simp
    ring_nf
  have hw : w = (marginH τ K)⁻¹ *ᵥ β + (marginH τ K)⁻¹ *ᵥ e := by
    rw [← mulVec_add, ← hHw, mulVec_mulVec, nonsing_inv_mul _ H.H_unit, one_mulVec]
  have := congrFun hw i
  simp only [Pi.add_apply, w] at this
  rw [this, add_sub_cancel_left]
  exact H.inv e _ hs he i

/-- `|(H⁻¹ β)_j| ≤ C₃ β_j / τ_j`. -/
lemma abs_inv_beta_le (j : ι) : |((marginH τ K)⁻¹ *ᵥ β) j| ≤ C₃ * β j / τ j := by
  have := H.inv β 1 zero_le_one (fun i => by rw [one_mul, abs_of_nonneg (H.β_nonneg i)]) j
  simpa using this

lemma abs_amp_div_le {lam : ℝ} (hlam : 0 ≤ lam) (hv : ∀ j, ∀ x ∈ U j, |h j x| ≤ lam * β j)
    (j : ι) : |H.amp j / τ j| ≤ C₃ * (1 + C₂ * (ε + η * lam)) * β j / τ j := by
  have h1 := H.centres_of_valid hlam hv j
  have h2 := H.abs_inv_beta_le j
  have h3 := abs_sub_abs_le_abs_sub (H.amp j / τ j) (((marginH τ K)⁻¹ *ᵥ β) j)
  have : C₃ * (1 + C₂ * (ε + η * lam)) * β j / τ j =
      C₃ * β j / τ j + C₃ * (C₂ * (ε + η * lam)) * β j / τ j := by ring
  rw [this]; linarith

/-- **One bootstrap step**: a valid `λ` yields the valid bound
`C₁ C₂ (C₃ + (C₃ C₂ + 1)(ε + η λ))`. -/
lemma sup_step {lam : ℝ} (hlam : 0 ≤ lam) (hv : ∀ j, ∀ x ∈ U j, |h j x| ≤ lam * β j) :
    ∀ i, ∀ x ∈ U i, |h i x| ≤ C₁ * C₂ * (C₃ + (C₃ * C₂ + 1) * (ε + η * lam)) * β i := by
  intro i x hx
  set s := ε + η * lam with hs_def
  have hs : 0 ≤ s := add_nonneg H.ε_nonneg (mul_nonneg H.η_nonneg hlam)
  have hr := H.rep lam hlam hv i x hx
  have hterm : ∀ j ∈ univ.erase i, |b j x * (β j + h j (ctr j)) / τ j| +
      b j x * (s * β j) / τ j ≤ C₁ * (C₃ + (C₃ * C₂ + 1) * s) * (K i j * β j / τ j) := by
    intro j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    obtain ⟨hb0, hb1⟩ := H.b_near i j hij x hx
    have ha := H.abs_amp_div_le hlam hv j
    have hτ := H.τ_pos j
    have hβ := H.β_nonneg j
    have e1 : |b j x * (β j + h j (ctr j)) / τ j| = b j x * |H.amp j / τ j| := by
      rw [mul_div_assoc, abs_mul, abs_of_nonneg hb0]; rfl
    rw [e1]
    have hβτ : 0 ≤ β j / τ j := div_nonneg hβ hτ.le
    calc b j x * |H.amp j / τ j| + b j x * (s * β j) / τ j
        ≤ b j x * (C₃ * (1 + C₂ * s) * β j / τ j) + b j x * (s * β j) / τ j := by gcongr
      _ = b j x * ((C₃ + (C₃ * C₂ + 1) * s) * (β j / τ j)) := by ring
      _ ≤ (C₁ * K i j) * ((C₃ + (C₃ * C₂ + 1) * s) * (β j / τ j)) := by
          gcongr
          have := H.C₃_nonneg; have := H.C₂_nonneg; positivity
      _ = _ := by ring
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have habs := Finset.abs_sum_le_sum_abs (fun j => b j x * (β j + h j (ctr j)) / τ j) (univ.erase i)
  have hrow := H.row_erase_le i
  have hc : 0 ≤ C₁ * (C₃ + (C₃ * C₂ + 1) * s) := by
    have := H.C₁_nonneg; have := H.C₃_nonneg; have := H.C₂_nonneg; positivity
  have h4 := abs_sub_abs_le_abs_sub (h i x + ∑ j ∈ univ.erase i, b j x * (β j + h j (ctr j)) / τ j)
    (∑ j ∈ univ.erase i, b j x * (β j + h j (ctr j)) / τ j)
  rw [add_sub_cancel_right] at h4
  have h5 : |h i x| ≤ |h i x + ∑ j ∈ univ.erase i, b j x * (β j + h j (ctr j)) / τ j| +
      |∑ j ∈ univ.erase i, b j x * (β j + h j (ctr j)) / τ j| := by
    have := abs_sub (h i x + ∑ j ∈ univ.erase i, b j x * (β j + h j (ctr j)) / τ j)
      (∑ j ∈ univ.erase i, b j x * (β j + h j (ctr j)) / τ j)
    rw [add_sub_cancel_right] at this; exact this
  calc |h i x| ≤ _ := h5
    _ ≤ C₁ * (C₃ + (C₃ * C₂ + 1) * s) * ∑ j ∈ univ.erase i, K i j * β j / τ j := by linarith
    _ ≤ C₁ * (C₃ + (C₃ * C₂ + 1) * s) * (C₂ * β i) := mul_le_mul_of_nonneg_left hrow hc
    _ = _ := by ring

end ScatterHyp

/-- The a priori constant `Λ = 2 C₁ C₂ (C₃ + (C₃ C₂ + 1) ε)`. -/
def scatterConst (C₁ C₂ C₃ ε : ℝ) : ℝ := 2 * (C₁ * C₂ * (C₃ + (C₃ * C₂ + 1) * ε))

namespace ScatterHyp

variable {τ β : ι → ℝ} {K : Matrix ι ι ℝ} {U : ι → Set X} {ctr : ι → X} {b h : ι → X → ℝ}
  {C₁ C₂ C₃ ε η : ℝ} (H : ScatterHyp τ β K U ctr b h C₁ C₂ C₃ ε η)
include H

lemma scatterConst_nonneg : 0 ≤ scatterConst C₁ C₂ C₃ ε := by
  have := H.C₁_nonneg; have := H.C₂_nonneg; have := H.C₃_nonneg; have := H.ε_nonneg
  unfold scatterConst; positivity

/-- **Sup bound for the incident fields.** -/
theorem scattering_sup_le (hq : C₁ * C₂ * (C₃ * C₂ + 1) * η ≤ 1 / 2) :
    ∀ i, ∀ x ∈ U i, |h i x| ≤ scatterConst C₁ C₂ C₃ ε * β i := by
  set S : Set ℝ := {lam | 0 ≤ lam ∧ ∀ j, ∀ x ∈ U j, |h j x| ≤ lam * β j}
  obtain ⟨lam₀, hlam₀⟩ := H.bdd
  have hne : S.Nonempty := ⟨max lam₀ 0, le_max_right _ _, fun j x hx =>
    (hlam₀ j x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (H.β_nonneg j))⟩
  have hbdd : BddBelow S := ⟨0, fun _ hl => hl.1⟩
  set ls := sInf S
  have hls0 : 0 ≤ ls := le_csInf hne fun _ hl => hl.1
  have hvalid : ∀ j, ∀ x ∈ U j, |h j x| ≤ ls * β j := by
    intro j x hx
    rcases (H.β_nonneg j).eq_or_lt with hβ | hβ
    · obtain ⟨l, hl⟩ := hne
      have := hl.2 j x hx
      rw [← hβ, mul_zero] at this ⊢; exact this
    · rw [← div_le_iff₀ hβ]
      exact le_csInf hne fun l hl => (div_le_iff₀ hβ).2 (hl.2 j x hx)
  have hstep := H.sup_step hls0 hvalid
  set A := C₁ * C₂ * (C₃ + (C₃ * C₂ + 1) * ε)
  set q := C₁ * C₂ * (C₃ * C₂ + 1) * η
  have hA : 0 ≤ A := by
    have := H.C₁_nonneg; have := H.C₂_nonneg; have := H.C₃_nonneg; have := H.ε_nonneg
    positivity
  have hq0 : 0 ≤ q := by
    have := H.C₁_nonneg; have := H.C₂_nonneg; have := H.C₃_nonneg; have := H.η_nonneg
    positivity
  have hmem : A + q * ls ∈ S := by
    refine ⟨by positivity, fun j x hx => ?_⟩
    have := hstep j x hx
    have e : C₁ * C₂ * (C₃ + (C₃ * C₂ + 1) * (ε + η * ls)) = A + q * ls := by ring
    rwa [e] at this
  have hle : ls ≤ A + q * ls := csInf_le hbdd hmem
  have hls : ls ≤ scatterConst C₁ C₂ C₃ ε := by
    unfold scatterConst; nlinarith
  intro i x hx
  exact (hvalid i x hx).trans (mul_le_mul_of_nonneg_right hls (H.β_nonneg i))

/-- **Amplitudes at the centres**: `|d_i/τ_i - (H⁻¹ b(y))_i| ≤ C₃ C₂ (ε + η Λ) b_i(y)/τ_i`. -/
theorem scattering_centres (hq : C₁ * C₂ * (C₃ * C₂ + 1) * η ≤ 1 / 2) (i : ι) :
    |H.amp i / τ i - ((marginH τ K)⁻¹ *ᵥ β) i| ≤
      C₃ * (C₂ * (ε + η * scatterConst C₁ C₂ C₃ ε)) * β i / τ i :=
  H.centres_of_valid H.scatterConst_nonneg (H.scattering_sup_le hq) i

/-- **`(rep1)` from the scattering system**: if at an exterior point the kernel value `F`
(`= 2πΓ(x,y)`) is the free value `Φ` plus the outgoing fields,
`|F - Φ + ∑_j b_j(x) d_j / τ_j| ≤ ∑_j b_j(x) (ε + η Λ) β_j / τ_j`, then
`|F - Φ + ∑_j b_j(x) (H⁻¹ β)_j| ≤ (C₃ C₂ + 1)(ε + η Λ) ∑_j b_j(x) β_j / τ_j`. -/
theorem rep1_of_scattering (hq : C₁ * C₂ * (C₃ * C₂ + 1) * η ≤ 1 / 2) {F Φ : ℝ}
    {bx : ι → ℝ} (hbx : ∀ j, 0 ≤ bx j)
    (hout : |F - Φ + ∑ j, bx j * H.amp j / τ j| ≤
      ∑ j, bx j * ((ε + η * scatterConst C₁ C₂ C₃ ε) * β j) / τ j) :
    |F - Φ + ∑ j, bx j * ((marginH τ K)⁻¹ *ᵥ β) j| ≤
      (C₃ * C₂ + 1) * (ε + η * scatterConst C₁ C₂ C₃ ε) * ∑ j, bx j * β j / τ j := by
  set t := ε + η * scatterConst C₁ C₂ C₃ ε
  have hdiff : |∑ j, bx j * H.amp j / τ j - ∑ j, bx j * ((marginH τ K)⁻¹ *ᵥ β) j| ≤
      C₃ * C₂ * t * ∑ j, bx j * β j / τ j := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hc := H.scattering_centres hq j
    have e : bx j * H.amp j / τ j - bx j * ((marginH τ K)⁻¹ *ᵥ β) j =
        bx j * (H.amp j / τ j - ((marginH τ K)⁻¹ *ᵥ β) j) := by ring
    rw [e, abs_mul, abs_of_nonneg (hbx j)]
    calc bx j * |H.amp j / τ j - ((marginH τ K)⁻¹ *ᵥ β) j|
        ≤ bx j * (C₃ * (C₂ * t) * β j / τ j) := mul_le_mul_of_nonneg_left hc (hbx j)
      _ = _ := by ring
  have hsum : ∑ j, bx j * (t * β j) / τ j = t * ∑ j, bx j * β j / τ j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have htri := abs_add_le (F - Φ + ∑ j, bx j * H.amp j / τ j)
    (-(∑ j, bx j * H.amp j / τ j - ∑ j, bx j * ((marginH τ K)⁻¹ *ᵥ β) j))
  rw [abs_neg] at htri
  have e : F - Φ + ∑ j, bx j * H.amp j / τ j +
      -(∑ j, bx j * H.amp j / τ j - ∑ j, bx j * ((marginH τ K)⁻¹ *ᵥ β) j) =
      F - Φ + ∑ j, bx j * ((marginH τ K)⁻¹ *ᵥ β) j := by ring
  rw [e] at htri
  rw [hsum] at hout
  calc _ ≤ _ := htri
    _ ≤ t * ∑ j, bx j * β j / τ j + C₃ * C₂ * t * ∑ j, bx j * β j / τ j := add_le_add hout hdiff
    _ = _ := by ring

end ScatterHyp

/-- **From `(rep1)` and the comparison kernel to `(screenout)`** (pointwise). If the true value
`F = 2πΓ(x,y)` and the comparison value `Φ₊` share the expansion `Φ - Q + O(θ Σ)`
(`Q = b(x)ᵀH⁻¹b(y)`), with `e^{-C} Φ ≤ Φ₊`, `c₀ Σ ≤ Φ - Φ₊ ≤ C₀ Σ`, `Σ ≤ C_r Φ`, and `θ` small,
then `(e^{-C}/2) Φ ≤ F ≤ Φ` and `(c₀/2) Σ ≤ Φ - F ≤ (C₀ + c₀) Σ`. -/
theorem screenout_of_rep1 {F Φ Φp S Q θ C c₀ C₀ Cr : ℝ} (hΦ : 0 ≤ Φ) (hS : 0 ≤ S) (hθ : 0 ≤ θ)
    (hF : |F - Φ + Q| ≤ θ * S) (hp : |Φp - Φ + Q| ≤ θ * S)
    (hlow : Real.exp (-C) * Φ ≤ Φp) (hc₀ : c₀ * S ≤ Φ - Φp) (hC₀ : Φ - Φp ≤ C₀ * S)
    (hr : S ≤ Cr * Φ) (hθc : 4 * θ ≤ c₀) (hθr : 4 * θ * Cr ≤ Real.exp (-C)) :
    Real.exp (-C) / 2 * Φ ≤ F ∧ F ≤ Φ ∧ c₀ / 2 * S ≤ Φ - F ∧ Φ - F ≤ (C₀ + c₀) * S := by
  have h1 := abs_le.1 hF
  have h2 := abs_le.1 hp
  have hθS : 0 ≤ θ * S := mul_nonneg hθ hS
  have hd : |F - Φp| ≤ 2 * θ * S := by
    rw [abs_le]; constructor <;> linarith
  have hd' := abs_le.1 hd
  have hθΦ : 2 * θ * S ≤ Real.exp (-C) / 2 * Φ := by
    have : 2 * θ * S ≤ 2 * θ * (Cr * Φ) := mul_le_mul_of_nonneg_left hr (by linarith)
    nlinarith
  refine ⟨by linarith, ?_, by nlinarith, by nlinarith⟩
  nlinarith

end LTFixedRank
