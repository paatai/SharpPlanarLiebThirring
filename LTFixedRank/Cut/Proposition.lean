import LTFixedRank.Cut.Proposition.Bounds
import LTFixedRank.Cut.Proposition.RealBounds
import LTFixedRank.Cut.Proposition.Band

/-!
# Proposition `cut` (paper §4)

Along a filter `l` (in the application the hyperfilter `𝔘`), a sequence `D n : CutData m` in
units of the next momentum, with fixed `θ, σ, ν`:

* `0 < σ < θ`, `θ + σ ≤ 1`, `σ ≤ ν` (the paper: `1/8 < θ < 1/4`, `0 < σ < θ`, `ν > σ`);
* `γ → 0⁺`, `γ T ≥ c > 0` with `T ≤ T_i`, `L₁ ≥ c₁/γ`;
* eventually the per-index hypotheses `CutData.Hyp` (pair dichotomy, protected sets in
  `B(x_i, A_i e^{-νT_i})`, (farprice) with fixed `C₁, C₂`);
* (smalladd): `e^{-rT} 𝒫(D \ K) ≤ ε → 0`.

Conclusions (Proposition `cut`):

* `cut_discs_disjoint`, `cut_separation`: component discs are disjoint and their separations
  divided by the larger radius tend to infinity; `cut_primitive_subset`: `D_C` contains the
  primitive balls of its component;
* `cut_assignment`: `Z = Σ Z_i` disjointly, `supp Z_i ⊆ B̄(x_i, 2A_i)`, and the cap;
* `cut_zadd_norm`, `cut_zadd_moment`: (zadd), `‖Z̄_i‖_p = o(γ)` and
  `∫ Z̄_i [1 + γ log(2+|X|)]² = o(γ)`;
* `cut_protected`: protected parts lie inside `S'_C/16` in slowest native units;
* `cut_wf`: (wf), `T_C S_C^{2/Q} ‖W_f‖_p = o(1)`.

The paper's case split "`γT_i` bounded / `γT_i → ∞`" is replaced by `tendsto_zero_of_le_min`.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTFixedRank.Cut

variable {ι : Type*} {m : ℕ}

/-- Sequence hypotheses of Proposition `cut`. -/
structure CutSeqHyp (l : Filter ι) (D : ι → CutData m) (θ σ ν c c₁ C₁ C₂ : ℝ) (ε : ι → ℝ) :
    Prop where
  σ_pos : 0 < σ
  σ_lt_θ : σ < θ
  θσ_le : θ + σ ≤ 1
  σ_le_ν : σ ≤ ν
  c_pos : 0 < c
  c₁_pos : 0 < c₁
  C₁_nonneg : 0 ≤ C₁
  C₂_nonneg : 0 ≤ C₂
  γ_pos : ∀ᶠ n in l, 0 < (D n).γ
  γ_tendsto : Tendsto (fun n => (D n).γ) l (𝓝 0)
  γT : ∀ᶠ n in l, c ≤ (D n).γ * (D n).Tm
  L_ge : ∀ᶠ n in l, c₁ / (D n).γ ≤ (D n).L₁
  hyp : ∀ᶠ n in l, (D n).Hyp θ σ ν C₁ C₂
  ε_nonneg : ∀ n, 0 ≤ ε n
  ε_tendsto : Tendsto ε l (𝓝 0)
  smalladd : ∀ᶠ n in l, (D n).price ((D n).dom θ σ \ (D n).Kall) ≤
    ENNReal.ofReal (Real.exp (2 * (D n).γ * (D n).Tm) * ε n)

variable {l : Filter ι} {D : ι → CutData m} {θ σ ν c c₁ C₁ C₂ : ℝ} {ε : ι → ℝ}

open CutData

namespace CutSeqHyp

variable (h : CutSeqHyp l D θ σ ν c c₁ C₁ C₂ ε)
include h

lemma tendsto_inv_γ : Tendsto (fun n => (D n).γ⁻¹) l atTop :=
  tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨h.γ_tendsto, h.γ_pos⟩)

lemma Tm_ge : ∀ᶠ n in l, c * (D n).γ⁻¹ ≤ (D n).Tm := by
  filter_upwards [h.γT, h.γ_pos] with n h1 h2
  rw [← div_eq_mul_inv, div_le_iff₀ h2]; linarith

lemma tendsto_Tm : Tendsto (fun n => (D n).Tm) l atTop :=
  tendsto_atTop_mono' l h.Tm_ge (h.tendsto_inv_γ.const_mul_atTop h.c_pos)

lemma tendsto_exp_mul_Tm {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => Real.exp (a * (D n).Tm)) l atTop :=
  Real.tendsto_exp_atTop.comp (h.tendsto_Tm.const_mul_atTop ha)

/-- The eventual size conditions. -/
theorem eventually_regime : ∀ᶠ n in l, (D n).Regime θ σ c₁ := by
  have hθσ : 0 < θ - σ := by linarith [h.σ_lt_θ]
  have hinv := h.tendsto_inv_γ
  have e1 : ∀ᶠ n in l, (D n).γ ≤ 1 := h.γ_tendsto.eventually (ge_mem_nhds (by norm_num))
  have e2 := h.tendsto_Tm.eventually_ge_atTop 0
  have e3 := (h.tendsto_exp_mul_Tm h.σ_pos).eventually_gt_atTop ((m : ℝ) - 1)
  have e4 := (h.tendsto_exp_mul_Tm h.σ_pos).eventually_ge_atTop 4
  have e5 : ∀ᶠ n in l, 96 ≤ Real.exp (1 / (D n).γ) := by
    have := (Real.tendsto_exp_atTop.comp hinv).eventually_ge_atTop 96
    filter_upwards [this] with n hn; simpa [one_div] using hn
  have e6 : ∀ᶠ n in l, (D n).γ⁻¹ ^ 2 ≤ Real.exp (1 / (D n).γ) := by
    filter_upwards [eventually_pow_le_exp hinv 2 one_pos one_pos] with n hn
    simpa [one_div] using hn
  have e7 : ∀ᶠ n in l, (D n).γ⁻¹ ^ 2 ≤ Real.exp ((θ - σ) * (D n).Tm) / 2 := by
    filter_upwards [eventually_pow_le_exp hinv 2 (mul_pos hθσ h.c_pos) (by norm_num : (0 : ℝ) < 1 / 2),
      h.Tm_ge] with n hn hT
    have h' : (θ - σ) * c * (D n).γ⁻¹ ≤ (θ - σ) * (D n).Tm := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hT hθσ.le
    have := Real.exp_le_exp.2 h'
    linarith
  have e8 : ∀ᶠ n in l, 2 * (D n).γ * (D n).Tm ≤ Real.exp ((θ - σ) * (D n).Tm) / 16 := by
    filter_upwards [eventually_pow_le_exp h.tendsto_Tm 1 hθσ (by norm_num : (0 : ℝ) < 1 / 32),
      e1, e2, h.γ_pos] with n hn h1 h2 h3
    rw [pow_one] at hn
    have : (D n).γ * (D n).Tm ≤ (D n).Tm := by nlinarith
    linarith
  filter_upwards [h.γ_pos, e1, e2, e3, e4, e5, e6, e7, e8, h.L_ge] with n h0 h1 h2 h3 h4 h5 h6 h7
    h8 h9
  exact ⟨h0, h1, h2, h3, h4, by linarith, h6, h7, h8, h9⟩

/-! ### Geometry of the component discs -/

lemma exp_min_ge {n : ι} (H : (D n).Hyp θ σ ν C₁ C₂) (i j : Fin m) :
    Real.exp (σ * (D n).Tm) ≤ Real.exp (σ * min ((D n).T i) ((D n).T j)) :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_min (H.Tm_le i) (H.Tm_le j)) h.σ_pos.le)

/-- The component discs are disjoint. -/
theorem cut_discs_disjoint : ∀ᶠ n in l, ∀ i j : Fin m, (D n).c θ σ i ≠ (D n).c θ σ j →
    Disjoint (compDisc (D n).x (D n).T θ σ i) (compDisc (D n).x (D n).T θ σ j) := by
  filter_upwards [h.eventually_regime, h.hyp] with n R H i j hij
  exact disc_disjoint H.dich h.θσ_le (by linarith [h.θσ_le, h.σ_pos]) hij
    (R.four_le.trans (h.exp_min_ge H _ _))

/-- **Separation.** For every `M`, eventually the distance between two component discs is at
least `M` times the larger diameter. -/
theorem cut_separation (M : ℝ) : ∀ᶠ n in l, ∀ i j : Fin m, (D n).c θ σ i ≠ (D n).c θ σ j →
    M * (2 * max (physA (D n).T θ ((D n).c θ σ i)) (physA (D n).T θ ((D n).c θ σ j))) +
        2 * physA (D n).T θ ((D n).c θ σ i) + 2 * physA (D n).T θ ((D n).c θ σ j) ≤
      dist ((D n).x ((D n).c θ σ i)) ((D n).x ((D n).c θ σ j)) := by
  filter_upwards [h.hyp, (h.tendsto_exp_mul_Tm h.σ_pos).eventually_ge_atTop (2 * |M| + 4)]
    with n H hM i j hij
  have hs := cen_sep H.dich h.θσ_le (by linarith [h.θσ_le, h.σ_pos]) hij
  set a := physA (D n).T θ ((D n).c θ σ i)
  set b := physA (D n).T θ ((D n).c θ σ j)
  have ha : 0 < a := physA_pos _
  have hb : 0 < b := physA_pos _
  have hmax : 0 < max a b := lt_max_of_lt_left ha
  have hE := hM.trans (h.exp_min_ge H ((D n).c θ σ i) ((D n).c θ σ j))
  have h1 : (2 * |M| + 4) * max a b ≤ dist ((D n).x ((D n).c θ σ i)) ((D n).x ((D n).c θ σ j)) :=
    (mul_le_mul_of_nonneg_right hE hmax.le).trans hs
  have h2 : 2 * a + 2 * b ≤ 4 * max a b := by
    have := le_max_left a b; have := le_max_right a b; linarith
  have h3 : M * (2 * max a b) ≤ 2 * |M| * max a b := by
    have := le_abs_self M; nlinarith
  linarith

/-- The component disc contains the primitive balls of its component. -/
theorem cut_primitive_subset : ∀ᶠ n in l, ∀ i : Fin m,
    closedBall ((D n).x i) (physA (D n).T θ i) ⊆ compDisc (D n).x (D n).T θ σ i := by
  filter_upwards [h.eventually_regime, h.hyp] with n R H i
  exact closedBall_subset_disc (by linarith [h.σ_pos, h.σ_lt_θ, h.θσ_le])
    (by linarith [h.θσ_le, h.σ_pos]) i
    (hsmall_all H R h.c₁_pos h.σ_pos h.σ_lt_θ h.θσ_le i)

/-- **The assignment**: disjoint pieces covering `D \ K`, supported in `B̄(x_i, 2A_i)`, with the
cap `min_j r_j ≥ min(r_i, H_min)`, `H_min = e^{θT}`. -/
theorem cut_assignment : ∀ᶠ n in l,
    Pairwise (fun i j => Disjoint (assignSet (D n).x (D n).T θ σ (D n).K i)
      (assignSet (D n).x (D n).T θ σ (D n).K j)) ∧
    ⋃ i, assignSet (D n).x (D n).T θ σ (D n).K i = (D n).dom θ σ \ (D n).Kall ∧
    (∀ i, assignSet (D n).x (D n).T θ σ (D n).K i ⊆ closedBall ((D n).x i) (2 * physA (D n).T θ i)) ∧
    (∀ i, ∀ y ∈ assignSet (D n).x (D n).T θ σ (D n).K i, ∀ j,
      min (natDist (D n).x (D n).T i y) (Real.exp (θ * (D n).Tm)) ≤ natDist (D n).x (D n).T j y) := by
  filter_upwards [h.eventually_regime, h.hyp] with n R H
  have hθ1 : θ ≤ 1 := by linarith [h.θσ_le, h.σ_pos]
  refine ⟨assignSet_pairwise_disjoint H.dich h.θσ_le hθ1
      (fun i j => R.four_le.trans (h.exp_min_ge H i j)),
    iUnion_assignSet (by linarith [h.σ_pos, h.σ_lt_θ, h.θσ_le]) hθ1
      (hsmall_all H R h.c₁_pos h.σ_pos h.σ_lt_θ h.θσ_le),
    fun i => assignSet_subset i, fun i y hy j => cap (fun j => ?_) hy j⟩
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (H.Tm_le j) (by linarith [h.σ_pos, h.σ_lt_θ]))

/-- Protected parts lie inside `S'_C/16 = 5(m+1) e^{(θ-σ)T_C}` in slowest native units. -/
theorem cut_protected : ∀ᶠ n in l, ∀ i : Fin m, ∀ y ∈ (D n).K i,
    nat_s (D n).T ((D n).c θ σ i) * dist y ((D n).x ((D n).c θ σ i)) ≤
      5 * (m + 1) * Real.exp ((θ - σ) * (D n).T ((D n).c θ σ i)) := by
  filter_upwards [h.eventually_regime, h.hyp] with n R H i y hy
  exact protected_native (by linarith [h.σ_pos, h.σ_lt_θ, h.θσ_le]) h.σ_le_ν i
    (R.Tm_nonneg.trans (H.Tm_le _)) (mem_ball.1 (H.K_sub i hy))

/-! ### (zadd) and (wf) -/

lemma tendsto_eps_root :
    Tendsto (fun n => (ε n / c₁) ^ (1 / (1 + (D n).γ))) l (𝓝 0) := by
  refine tendsto_rpow_inv_zero (by simpa using h.ε_tendsto.div_const c₁)
    (Eventually.of_forall fun n => div_nonneg (h.ε_nonneg n) h.c₁_pos.le) ?_ ?_
  · filter_upwards [h.γ_pos] with n hn; linarith
  · filter_upwards [h.γ_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    linarith

/-- (zadd), first part: `‖Z̄_i‖_p ≤ b = o(γ)`. -/
theorem cut_zadd_norm (i : Fin m) : ∃ b : ι → ℝ, Tendsto (fun n => b n / (D n).γ) l (𝓝 0) ∧
    ∀ᶠ n in l, eLpNorm ((D n).Zbar θ σ i) (ENNReal.ofReal (1 + (D n).γ)) volume ≤
      ENNReal.ofReal (b n) := by
  refine ⟨fun n => (ε n * (D n).γ / c₁) ^ (1 / (1 + (D n).γ)), ?_, ?_⟩
  · have hup : Tendsto (fun n => Real.exp 1 * (ε n / c₁) ^ (1 / (1 + (D n).γ))) l (𝓝 0) := by
      simpa using h.tendsto_eps_root.const_mul (Real.exp 1)
    refine squeeze_zero' ?_ ?_ hup
    · filter_upwards [h.γ_pos] with n hn
      exact div_nonneg (Real.rpow_nonneg (by have := h.ε_nonneg n; have := h.c₁_pos; positivity) _)
        hn.le
    · filter_upwards [h.eventually_regime] with n R
      rw [div_le_iff₀ R.γ_pos, show ε n * (D n).γ / c₁ = ε n / c₁ * (D n).γ by ring]
      have := rpow_inv_mul_le R.γ_pos R.γ_le (div_nonneg (h.ε_nonneg n) h.c₁_pos.le)
      linarith
  · filter_upwards [h.eventually_regime, h.hyp, h.smalladd] with n R H hsm
    exact eLpNorm_le_of_lintegral (measurable_Zbar H i) (Zbar_nonneg H i) (by linarith [R.γ_pos])
      (by have := h.ε_nonneg n; have := h.c₁_pos; have := R.γ_pos; positivity)
      (lintegral_Zbar_le H R h.c₁_pos h.σ_pos h.σ_lt_θ h.θσ_le (h.ε_nonneg n) hsm i)

lemma tendsto_exp_neg_exp_inv :
    Tendsto (fun n => Real.exp (-(Real.exp (1 / (D n).γ) / 16))) l (𝓝 0) := by
  have h1 : Tendsto (fun n => Real.exp (1 / (D n).γ)) l atTop :=
    (Real.tendsto_exp_atTop.comp h.tendsto_inv_γ).congr fun n => by
      simp only [Function.comp, one_div]
  exact Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (h1.atTop_div_const (by norm_num)))

omit h in
lemma ofReal_le_min_mul {I : ℝ≥0∞} {γ a b : ℝ} (hγ : 0 ≤ γ) (ha : I ≤ ENNReal.ofReal (γ * a))
    (hb : I ≤ ENNReal.ofReal (γ * b)) : I ≤ ENNReal.ofReal (γ * min a b) := by
  rw [mul_min_of_nonneg _ _ hγ, ENNReal.ofReal_min]
  exact le_min ha hb

/-- (zadd), second part: `∫ Z̄_i(X) [1 + γ log(2+|X|)]² dX ≤ b = o(γ)`. -/
theorem cut_zadd_moment (i : Fin m) : ∃ b : ι → ℝ, Tendsto (fun n => b n / (D n).γ) l (𝓝 0) ∧
    ∀ᶠ n in l, ∫⁻ X, ENNReal.ofReal ((D n).Zbar θ σ i X * zaddWeight (D n).γ X) ≤
      ENNReal.ofReal (b n) := by
  have hθ0 : 0 ≤ θ := by linarith [h.σ_pos, h.σ_lt_θ]
  have hθ1 : θ < 1 := by linarith [h.σ_pos, h.θσ_le]
  set K₁ := max 1 ((C₁ + C₂) / c₁)
  set K₂ := max 1 (C₂ / c₁)
  have hK₁ : 0 ≤ K₁ := le_trans zero_le_one (le_max_left _ _)
  have hK₂ : 0 ≤ K₂ := le_trans zero_le_one (le_max_left _ _)
  set x : ι → ℝ := fun n => (D n).γ * (D n).T i
  set ε₁ : ι → ℝ := fun n => 16 * Real.exp 1 * (ε n / c₁) ^ (1 / (1 + (D n).γ))
  set ε₂ : ι → ℝ := fun n => 64 * Real.exp 3 * (ε n / c₁) ^ (1 / (1 + (D n).γ)) +
    200 * Real.exp 7 * K₂ * Real.exp (-(Real.exp (1 / (D n).γ) / 16))
  set φ : ℝ → ℝ := fun x => (3 + x) ^ 2 * Real.exp (2 * x)
  set ψ : ℝ → ℝ := fun x => 4 * Real.exp 5 * K₁ * ((5 + x) ^ 3 * Real.exp (-((1 - θ) * x)))
  set F : ι → ℝ := fun n => min (ε₁ n * φ (x n)) (ε₂ n + ψ (x n))
  have hx0 : ∀ᶠ n in l, 0 ≤ x n := by
    filter_upwards [h.eventually_regime, h.hyp] with n R H
    exact mul_nonneg R.γ_pos.le (R.Tm_nonneg.trans (H.Tm_le i))
  have hroot0 : ∀ n, 0 ≤ (ε n / c₁) ^ (1 / (1 + (D n).γ)) := fun n =>
    Real.rpow_nonneg (div_nonneg (h.ε_nonneg n) h.c₁_pos.le) _
  refine ⟨fun n => (D n).γ * F n, ?_, ?_⟩
  · have hF : Tendsto F l (𝓝 0) := by
      refine tendsto_zero_of_le_min (ε := ε₁) (ε' := ε₂) (x := x) (φ := φ) (ψ := ψ) ?_
        (Eventually.of_forall fun n => by have := hroot0 n; positivity) ?_ ?_ ?_ ?_ hx0
        (Eventually.of_forall fun n => min_le_left _ _)
        (Eventually.of_forall fun n => min_le_right _ _)
      · filter_upwards [hx0] with n hn
        have := hroot0 n
        exact le_min (by positivity) (by positivity)
      · have := h.tendsto_eps_root.const_mul (16 * Real.exp 1)
        rw [mul_zero] at this; exact this
      · have := (h.tendsto_eps_root.const_mul (64 * Real.exp 3)).add
          (h.tendsto_exp_neg_exp_inv.const_mul (200 * Real.exp 7 * K₂))
        rw [mul_zero, mul_zero, add_zero] at this; exact this
      · intro a b ha hab
        simp only [φ]
        have : (3 + a) ^ 2 ≤ (3 + b) ^ 2 := by nlinarith
        exact mul_le_mul this (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by positivity)
      · simpa [ψ] using (tendsto_poly_mul_exp_neg 3 (by linarith : (0 : ℝ) < 1 - θ) 5).const_mul
          (4 * Real.exp 5 * K₁)
    refine hF.congr' ?_
    filter_upwards [h.γ_pos] with n hn
    field_simp
  · filter_upwards [h.eventually_regime, h.hyp, h.smalladd] with n R H hsm
    have hγ := R.γ_pos
    have hT := R.Tm_nonneg.trans (H.Tm_le i)
    have hδ := lintegral_Zbar_le H R h.c₁_pos h.σ_pos h.σ_lt_θ h.θσ_le (h.ε_nonneg n) hsm i
    have hρ1 : 1 ≤ 2 * nat_H (D n).T θ i := by
      have := Real.one_le_exp (mul_nonneg hθ0 hT); unfold nat_H; linarith
    have hδ0 : 0 ≤ ε n * (D n).γ / c₁ := by
      have := h.ε_nonneg n; have := h.c₁_pos; positivity
    have hsupp : ∀ X : Plane, 2 * nat_H (D n).T θ i < ‖X‖ → (D n).Zbar θ σ i X = 0 :=
      fun X hX => Zbar_eq_zero i hX
    have hcr := weighted_mass_le_crude (measurable_Zbar H i) (Zbar_nonneg H i) hγ
      (by linarith) hsupp hδ0 hδ
    have hsh := weighted_mass_le_shells (measurable_Zbar H i) (Zbar_nonneg H i) hγ R.γ_le hρ1
      hsupp hδ0 (by have := h.C₁_nonneg; have := h.C₂_nonneg; have := h.c₁_pos; positivity)
      (by have := h.C₂_nonneg; have := h.c₁_pos; positivity) R.six_le hδ
      (fun k hk => lintegral_Zbar_tail_le H R h.c₁_pos h.σ_pos h.σ_lt_θ h.θσ_le h.C₁_nonneg
        h.C₂_nonneg i k hk)
    simp only [nat_H] at hcr hsh
    refine ofReal_le_min_mul hγ.le (hcr.trans (ENNReal.ofReal_le_ofReal ?_))
      (hsh.trans (ENNReal.ofReal_le_ofReal ?_))
    · exact zadd_crude_real hγ R.γ_le hθ0 hθ1.le hT (h.ε_nonneg n) h.c₁_pos
    · exact zadd_shell_real hγ R.γ_le hθ0 hθ1 hT (h.ε_nonneg n) h.c₁_pos h.C₁_nonneg h.C₂_nonneg

/-- (wf): `T_C S_C^{2/Q} ‖W_f‖_p ≤ b = o(1)`, with `S_C = 2e^{θT_C}` and `2/Q = 2γ/p`. -/
theorem cut_wf (i : Fin m) : ∃ b : ι → ℝ, Tendsto b l (𝓝 0) ∧ ∀ᶠ n in l,
    ENNReal.ofReal ((D n).T ((D n).c θ σ i)) *
        ENNReal.ofReal ((2 * Real.exp (θ * (D n).T ((D n).c θ σ i))) ^
          (2 * (D n).γ / (1 + (D n).γ))) *
        eLpNorm ((D n).Wf θ σ i) (ENNReal.ofReal (1 + (D n).γ)) volume ≤
      ENNReal.ofReal (b n) := by
  have hθ1 : θ < 1 := by linarith [h.σ_pos, h.θσ_le]
  set K₁ := max 1 ((C₁ + C₂) / c₁)
  have hK₁ : 0 ≤ K₁ := le_trans zero_le_one (le_max_left _ _)
  set x : ι → ℝ := fun n => (D n).γ * (D n).T ((D n).c θ σ i)
  set ε₃ : ι → ℝ := fun n => 4 * Real.exp 1 * (ε n / c₁) ^ (1 / (1 + (D n).γ))
  set φ : ℝ → ℝ := fun x => x * Real.exp (2 * x)
  set ψ : ℝ → ℝ := fun x => 4 * Real.exp 1 * K₁ * (x * Real.exp (-((1 - θ) * x)))
  have hx0 : ∀ᶠ n in l, 0 ≤ x n := by
    filter_upwards [h.eventually_regime, h.hyp] with n R H
    exact mul_nonneg R.γ_pos.le (R.Tm_nonneg.trans (H.Tm_le _))
  have hroot0 : ∀ n, 0 ≤ (ε n / c₁) ^ (1 / (1 + (D n).γ)) := fun n =>
    Real.rpow_nonneg (div_nonneg (h.ε_nonneg n) h.c₁_pos.le) _
  refine ⟨fun n => min (ε₃ n * φ (x n)) (0 + ψ (x n)), ?_, ?_⟩
  · refine tendsto_zero_of_le_min (ε := ε₃) (ε' := fun _ => 0) (x := x) (φ := φ) (ψ := ψ) ?_
      (Eventually.of_forall fun n => by have := hroot0 n; positivity) ?_ tendsto_const_nhds ?_ ?_
      hx0 (Eventually.of_forall fun n => min_le_left _ _)
      (Eventually.of_forall fun n => min_le_right _ _)
    · filter_upwards [hx0] with n hn
      have := hroot0 n
      exact le_min (by positivity) (by positivity)
    · have := h.tendsto_eps_root.const_mul (4 * Real.exp 1)
      rw [mul_zero] at this; exact this
    · intro a b ha hab
      exact mul_le_mul hab (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by linarith)
    · simpa [ψ] using (tendsto_poly_mul_exp_neg 1 (by linarith : (0 : ℝ) < 1 - θ) 0).const_mul
        (4 * Real.exp 1 * K₁)
  · filter_upwards [h.eventually_regime, h.hyp, h.smalladd] with n R H hsm
    have hγ := R.γ_pos
    set Tc := (D n).T ((D n).c θ σ i)
    have hT : 0 ≤ Tc := R.Tm_nonneg.trans (H.Tm_le _)
    have hp : 0 < 1 + (D n).γ := by linarith
    have hS : 0 ≤ (2 * Real.exp (θ * Tc)) ^ (2 * (D n).γ / (1 + (D n).γ)) := by positivity
    have key : ∀ a : ℝ, 0 ≤ a →
        ∫⁻ X, ENNReal.ofReal ((D n).Wf θ σ i X) ^ (1 + (D n).γ) ≤ ENNReal.ofReal a →
        ENNReal.ofReal Tc * ENNReal.ofReal ((2 * Real.exp (θ * Tc)) ^
          (2 * (D n).γ / (1 + (D n).γ))) *
          eLpNorm ((D n).Wf θ σ i) (ENNReal.ofReal (1 + (D n).γ)) volume ≤
        ENNReal.ofReal (Tc * (2 * Real.exp (θ * Tc)) ^ (2 * (D n).γ / (1 + (D n).γ)) *
          a ^ (1 / (1 + (D n).γ))) := by
      intro a ha hI
      have hN := eLpNorm_le_of_lintegral (measurable_Wf H i) (Wf_nonneg H i) hp ha hI
      rw [ENNReal.ofReal_mul (mul_nonneg hT hS), ENNReal.ofReal_mul hT]
      gcongr
    have h1 := key _ (by have := h.ε_nonneg n; have := h.c₁_pos; positivity)
      (lintegral_Wf_le_small H R h.c₁_pos h.σ_pos h.σ_lt_θ h.θσ_le (h.ε_nonneg n) hsm i)
    have h2 := key _ (by have := h.C₁_nonneg; have := h.C₂_nonneg; have := h.c₁_pos; positivity)
      (lintegral_Wf_le_far H R h.c₁_pos h.σ_pos h.σ_lt_θ h.θσ_le h.C₁_nonneg h.C₂_nonneg i)
    rw [ENNReal.ofReal_min]
    refine le_min (h1.trans (ENNReal.ofReal_le_ofReal ?_)) (h2.trans (ENNReal.ofReal_le_ofReal ?_))
    · exact wf_small_real hγ R.γ_le hθ1.le hT (h.ε_nonneg n) h.c₁_pos
    · rw [zero_add]
      exact wf_far_real hγ R.γ_le hθ1 hT h.c₁_pos h.C₁_nonneg h.C₂_nonneg

end CutSeqHyp

/-! ### Bridges: band heights and the shared price -/

/-- The pair height `T_l⁻¹ log(s_l |x_i - x_l|)` of the band choice. -/
def pairHeight (x : Fin m → Plane) (T : Fin m → ℝ) (i l : Fin m) : ℝ :=
  Real.log (Real.exp (T l) * dist (x i) (x l)) / T l

/-- A band height `θ` at distance more than `σ` from every pair height (taken at the slower
endpoint) gives the pair dichotomy. -/
theorem pairDichotomy_of_band {x : Fin m → Plane} {T : Fin m → ℝ} {θ σ : ℝ} (hT : ∀ i, 0 < T i)
    (hband : ∀ i l, i ≠ l → T l ≤ T i → σ < |θ - pairHeight x T i l|) :
    PairDichotomy x T θ σ := by
  intro i l hil hTl
  have hTl0 := hT l
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist (x i) (x l)) with h0 | hpos
  · left; rw [← h0]; exact (Real.exp_pos _).le
  have hprod : 0 < Real.exp (T l) * dist (x i) (x l) := mul_pos (Real.exp_pos _) hpos
  have key : ∀ a : ℝ, (Real.log (Real.exp (T l) * dist (x i) (x l)) / T l ≤ a ↔
      dist (x i) (x l) ≤ Real.exp ((a - 1) * T l)) := by
    intro a
    rw [div_le_iff₀ hTl0, ← Real.exp_le_exp, Real.exp_log hprod,
      show (a - 1) * T l = a * T l - T l by ring, Real.exp_sub,
      le_div_iff₀ (Real.exp_pos _), mul_comm]
  rcases band_dichotomy (hband i l hil hTl) with h | h
  · left
    have := (key (θ - σ)).1 h.le
    rwa [show θ - σ - 1 = (θ - σ) - 1 by ring]
  · right
    by_contra hlt
    push Not at hlt
    have := (key (θ + σ)).2 hlt.le
    unfold pairHeight at h
    linarith

/-- For an integrable `V^p` on `E`, the extended price with `L₁ = L1 γ` is the shared real
`price`. -/
theorem ePrice_L1_eq_price {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} {E : Set Plane}
    (hV : ∀ y, 0 ≤ V y)
    (hint : IntegrableOn (fun y => V y ^ Exps.p γ) E) :
    ePrice (L1 γ) γ V E = ENNReal.ofReal (price γ V E) := by
  have hL : 0 ≤ L1 γ := ENNReal.toReal_nonneg
  have hpow : ∀ y, ENNReal.ofReal (V y) ^ (1 + γ) = ENNReal.ofReal (V y ^ Exps.p γ) := by
    intro y
    exact ENNReal.ofReal_rpow_of_nonneg (hV y) (by linarith)
  unfold ePrice price potInt
  simp_rw [hpow]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun y => Real.rpow_nonneg (hV y) _), ← ENNReal.ofReal_mul hL]

end LTFixedRank.Cut

end
