import LTSmallExp.Local.Separation.Basic
import LTSmallExp.Variation.PosSpace
import LTFixedRank.Screen.Component.CapEnergyH1

/-!
# The drop `ξ_J(k)` (paper, line 584)

For `k > 0` the operator `B_Z(k)` is positive and compact, so its positive spaces have bounded
dimension. A penalty with nonnegative form only shrinks them, and the form of `B_Z(k)` decreases
in `k` (`LTFixedRank.inner_bsMul_anti`). Imposing neutrality on the `|J|` cores of `J` cuts the
dimension of a positive space by at most `|J|`. Hence

* `dropPen_nonneg`, `dropPen_le_card`: `0 ≤ ξ_J(k) ≤ |J|` for `k > 0`;
* `aemeasurable_dropPen`: both counts are antitone in `k > 0`, so `ξ_J` is measurable on `(0, ∞)`;
* `integrableOn_dkr_dropPen`: `ξ_J` is integrable against `d(k^r)` on every `(a, a']`, `a ≥ 0`;
* `dkr_split`: `∫_a^c = ∫_a^b + ∫_b^c` against `d(k^ρ)` for integrable integrands;
* `dkr_dropPen_le`: `∫_0^1 ξ_J d(k^r) ≤ |J| κ^r + ∫_κ^1 ξ_J d(k^r)` for `0 < κ ≤ 1`.

The penalties are those with nonnegative form, `c ⬝ P c ≥ 0` (`P = 0` and `P = bbᵗ`).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped RealInnerProductSpace

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 bsMul eig)
open LTFixedRank.Exps (r)

/-! ### Integrals against `d(k^ρ)` -/

theorem integrableOn_dkr_of_bound {ρ a b M : ℝ} {f : ℝ → ℝ} (hρ : 0 < ρ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioc a b))) (hM : ∀ k ∈ Ioc a b, |f k| ≤ M) :
    IntegrableOn (fun k => f k * (ρ * k ^ (ρ - 1))) (Ioc a b) := by
  have hw : IntegrableOn (fun k : ℝ => ρ * k ^ (ρ - 1)) (Ioc a b) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := a) (b := b) (by linarith : -1 < ρ - 1)).const_mul ρ).1
  exact hw.bdd_mul hf (ae_restrict_of_forall_mem measurableSet_Ioc fun k hk => by
    rw [Real.norm_eq_abs]; exact hM k hk)

theorem dkr_split {ρ a b c : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : IntegrableOn (fun k => f k * (ρ * k ^ (ρ - 1))) (Ioc a b))
    (h₂ : IntegrableOn (fun k => f k * (ρ * k ^ (ρ - 1))) (Ioc b c)) :
    dkr ρ f a c = dkr ρ f a b + dkr ρ f b c := by
  unfold dkr
  rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hbc,
    ← intervalIntegral.integral_of_le (hab.trans hbc)]
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 h₁)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hbc).2 h₂)).symm

/-- `∫_a^b c d(k^ρ) = c (b^ρ - a^ρ)`. -/
theorem dkr_const {ρ a b : ℝ} (hρ : 0 < ρ) (hab : a ≤ b) (c : ℝ) :
    dkr ρ (fun _ => c) a b = c * (b ^ ρ - a ^ ρ) := by
  show ∫ k in Ioc a b, c * (ρ * k ^ (ρ - 1)) = _
  rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)), sub_add_cancel]
  field_simp

theorem dkr_mono {ρ a b : ℝ} {f h : ℝ → ℝ} (hρ : 0 < ρ) (ha : 0 ≤ a)
    (hf : IntegrableOn (fun k => f k * (ρ * k ^ (ρ - 1))) (Ioc a b))
    (hh : IntegrableOn (fun k => h k * (ρ * k ^ (ρ - 1))) (Ioc a b))
    (hfh : ∀ k ∈ Ioc a b, f k ≤ h k) : dkr ρ f a b ≤ dkr ρ h a b :=
  setIntegral_mono_on hf hh measurableSet_Ioc fun k hk =>
    mul_le_mul_of_nonneg_right (hfh k hk)
      (mul_nonneg hρ.le (Real.rpow_nonneg (ha.trans hk.1.le) _))

/-! ### Positive dimensions -/

section PosDim

variable {T T' : L2 →L[ℝ] L2}

theorem le_posDim {W E : Submodule ℝ L2} (hEW : E ≤ W) (hE : IsPosSpace T E) :
    (Module.finrank ℝ E : ℕ∞) ≤ posDim T W := by
  unfold posDim
  exact le_iSup_of_le E (le_iSup_of_le hEW (le_iSup_of_le hE le_rfl))

theorem posDim_le {W : Submodule ℝ L2} {N : ℕ∞}
    (h : ∀ E : Submodule ℝ L2, E ≤ W → IsPosSpace T E → (Module.finrank ℝ E : ℕ∞) ≤ N) :
    posDim T W ≤ N := by
  unfold posDim
  exact iSup_le fun E => iSup_le fun hEW => iSup_le fun hE => h E hEW hE

theorem posDim_mono_right {W W' : Submodule ℝ L2} (h : W ≤ W') : posDim T W ≤ posDim T W' :=
  posDim_le fun _ hE hpos => le_posDim (hE.trans h) hpos

theorem posDim_anti_left (h : ∀ u, ⟪T' u, u⟫ ≤ ⟪T u, u⟫) (W : Submodule ℝ L2) :
    posDim T' W ≤ posDim T W :=
  posDim_le fun _ hE hpos => le_posDim hE fun u hu h0 => (hpos u hu h0).trans_le (h u)

/-- Imposing `|J|` linear constraints lowers the positive dimension by at most `|J|`. -/
theorem posDim_top_le_add_card {m : ℕ} (v : Fin m → L2) (J : Finset (Fin m)) :
    posDim T ⊤ ≤ posDim T (⨅ i ∈ J, (ℝ ∙ v i)ᗮ) + J.card := by
  refine posDim_le fun E _ hE => ?_
  by_cases hfin : FiniteDimensional ℝ E
  swap
  · rw [Module.finrank_of_not_finite hfin]; simp
  let φ : E →ₗ[ℝ] (J → ℝ) := LinearMap.pi fun i : J => (innerₛₗ ℝ (v i)).comp E.subtype
  have hFW : (LinearMap.ker φ).map E.subtype ≤ ⨅ i ∈ J, (ℝ ∙ v i)ᗮ := by
    rintro _ ⟨u, hu, rfl⟩
    simp only [Submodule.mem_iInf]
    intro i hi
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simpa [φ] using congrFun (LinearMap.mem_ker.1 hu) ⟨i, hi⟩
  have hFE : (LinearMap.ker φ).map E.subtype ≤ E := by
    rintro _ ⟨u, -, rfl⟩; exact u.2
  have hrank : Module.finrank ℝ E ≤
      Module.finrank ℝ ((LinearMap.ker φ).map E.subtype) + J.card := by
    rw [Submodule.finrank_map_subtype_eq, ← LinearMap.finrank_range_add_finrank_ker φ]
    have : Module.finrank ℝ (LinearMap.range φ) ≤ J.card :=
      (Submodule.finrank_le _).trans
        (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe])
    omega
  calc (Module.finrank ℝ E : ℕ∞)
      ≤ (Module.finrank ℝ ((LinearMap.ker φ).map E.subtype) : ℕ∞) + J.card := by
        exact_mod_cast hrank
    _ ≤ posDim T (⨅ i ∈ J, (ℝ ∙ v i)ᗮ) + J.card :=
        add_le_add (le_posDim hFW (hE.mono hFE)) le_rfl

/-- A positive compact operator has positive spaces of bounded dimension. -/
theorem posDim_lt_top (hT : T.IsPositive) (hc : IsCompactOperator T) (W : Submodule ℝ L2) :
    posDim T W < ⊤ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_order.1 (LTFixedRank.tendsto_eig hT hc)).2 1 one_pos)
  refine lt_of_le_of_lt (posDim_le (N := N) fun E _ hE => ?_) (ENat.natCast_lt_top N)
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with h0 | hpos
  · simp [h0]
  · have h1 : 1 < eig T (Module.finrank ℝ E) := (one_lt_eig_iff T (by omega)).2 ⟨E, rfl, hE⟩
    have : Module.finrank ℝ E < N := by
      by_contra hcon
      exact absurd (hN _ (not_lt.1 hcon)) (not_lt.2 h1.le)
    exact_mod_cast this.le

end PosDim

/-! ### Penalties -/

theorem inner_penalty_apply {ι : Type*} [Fintype ι] (g : ℝ) (P : Matrix ι ι ℝ) (w : ι → L2)
    (u : L2) : ⟪penalty g P w u, u⟫ = 2 * g * ∑ i, ∑ j, P i j * ⟪w j, u⟫ * ⟪w i, u⟫ := by
  simp only [penalty, _root_.smul_apply, _root_.sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_left, sum_inner,
    mul_assoc]

theorem inner_penalty_nonneg {ι : Type*} [Fintype ι] {g : ℝ} (hg : 0 ≤ g) {P : Matrix ι ι ℝ}
    (hP : ∀ c : ι → ℝ, 0 ≤ c ⬝ᵥ (P *ᵥ c)) (w : ι → L2) (u : L2) :
    0 ≤ ⟪penalty g P w u, u⟫ := by
  rw [inner_penalty_apply]
  have h := hP fun i => ⟪w i, u⟫
  have he : (fun i => ⟪w i, u⟫) ⬝ᵥ (P *ᵥ fun i => ⟪w i, u⟫) =
      ∑ i, ∑ j, P i j * ⟪w j, u⟫ * ⟪w i, u⟫ := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [he] at h
  exact mul_nonneg (mul_nonneg zero_le_two hg) h

theorem vecMulVec_self_form_nonneg {ι : Type*} [Fintype ι] (v c : ι → ℝ) :
    0 ≤ c ⬝ᵥ (vecMulVec v v *ᵥ c) := by
  have he : c ⬝ᵥ (vecMulVec v v *ᵥ c) = (v ⬝ᵥ c) * (v ⬝ᵥ c) := by
    simp only [dotProduct, Matrix.mulVec, vecMulVec_apply]
    rw [Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [he]
  exact mul_self_nonneg _

/-! ### The Birman–Schwinger operator minus a penalty -/

section BS

variable {γ : ℝ} {Z : Plane → ℝ} {Q : L2 →L[ℝ] L2}

theorem posDim_bsMul_sub_lt_top (hγ : 0 < γ) (hZ : Admissible γ Z) {k : ℝ} (hk : 0 < k)
    (hQ : ∀ u, 0 ≤ ⟪Q u, u⟫) (W : Submodule ℝ L2) : posDim (bsMul Z k - Q) W < ⊤ := by
  refine lt_of_le_of_lt (posDim_anti_left (T := bsMul Z k) (fun u => ?_) W)
    (posDim_lt_top (LTFixedRank.bsMul_isPositive hγ hZ hk)
      (LTFixedRank.bsMul_isCompact hγ hZ hk) W)
  rw [_root_.sub_apply, inner_sub_left]
  linarith [hQ u]

theorem posDim_bsMul_sub_anti (hγ : 0 < γ) (hZ : Admissible γ Z) (Q : L2 →L[ℝ] L2) {k k' : ℝ}
    (hk : 0 < k) (hkk' : k ≤ k') (W : Submodule ℝ L2) :
    posDim (bsMul Z k' - Q) W ≤ posDim (bsMul Z k - Q) W := by
  refine posDim_anti_left (fun u => ?_) W
  rw [_root_.sub_apply, _root_.sub_apply, inner_sub_left,
    inner_sub_left]
  linarith [LTFixedRank.inner_bsMul_anti hγ (LTFixedRank.Admissible.bsData hZ) hk hkk' u]

end BS

/-! ### The drop -/

section Drop

variable {m : ℕ} {g b : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane} {J : Finset (Fin m)}
  {P : Matrix (Fin m) (Fin m) ℝ}

private theorem posDim_drop_ne_top (hg : 0 < g) (hZ : Admissible g Z)
    (hP : ∀ c, 0 ≤ c ⬝ᵥ (P *ᵥ c)) {k : ℝ} (hk : 0 < k) (W : Submodule ℝ L2) :
    posDim (bsMul Z k - penalty g P (chargeVec g b Z x)) W ≠ ⊤ :=
  (posDim_bsMul_sub_lt_top hg hZ hk (inner_penalty_nonneg hg.le hP _) W).ne

theorem dropPen_nonneg (hg : 0 < g) (hZ : Admissible g Z) (hP : ∀ c, 0 ≤ c ⬝ᵥ (P *ᵥ c))
    {k : ℝ} (hk : 0 < k) : 0 ≤ dropPen g b Z x J P k := by
  unfold dropPen
  rw [sub_nonneg, Nat.cast_le]
  exact ENat.toNat_le_toNat (posDim_mono_right le_top) (posDim_drop_ne_top hg hZ hP hk ⊤)

theorem dropPen_le_card (hg : 0 < g) (hZ : Admissible g Z) (hP : ∀ c, 0 ≤ c ⬝ᵥ (P *ᵥ c))
    {k : ℝ} (hk : 0 < k) : dropPen g b Z x J P k ≤ J.card := by
  unfold dropPen
  have h := posDim_top_le_add_card (T := bsMul Z k - penalty g P (chargeVec g b Z x))
    (fun i => sqrtL2 (coreAt g b Z x i)) J
  change _ ≤ posDim _ (neutralOn g b Z x J) + _ at h
  obtain ⟨A, hA⟩ := ENat.ne_top_iff_exists.1 (posDim_drop_ne_top hg hZ hP hk ⊤)
  obtain ⟨B, hB⟩ := ENat.ne_top_iff_exists.1
    (posDim_drop_ne_top hg hZ hP hk (neutralOn g b Z x J))
  rw [← hA, ← hB] at h ⊢
  simp only [ENat.toNat_natCast]
  have hAB : A ≤ B + J.card := by exact_mod_cast h
  rw [sub_le_iff_le_add]
  exact_mod_cast (by omega : A ≤ J.card + B)

theorem aemeasurable_dropPen (hg : 0 < g) (hZ : Admissible g Z) (hP : ∀ c, 0 ≤ c ⬝ᵥ (P *ᵥ c)) :
    AEMeasurable (dropPen g b Z x J P) (volume.restrict (Ioi 0)) := by
  have hanti : ∀ W : Submodule ℝ L2, AntitoneOn
      (fun k => ((posDim (bsMul Z k - penalty g P (chargeVec g b Z x)) W).toNat : ℝ))
      (Ioi 0) := fun W k hk k' _ hkk' =>
    Nat.cast_le.2 (ENat.toNat_le_toNat (posDim_bsMul_sub_anti hg hZ _ hk hkk' W)
      (posDim_drop_ne_top hg hZ hP hk W))
  exact (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi (hanti ⊤)).sub
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi (hanti _))

theorem integrableOn_dkr_dropPen (hg : 0 < g) (hZ : Admissible g Z)
    (hP : ∀ c, 0 ≤ c ⬝ᵥ (P *ᵥ c)) {a a' : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun k => dropPen g b Z x J P k * (r g * k ^ (r g - 1))) (Ioc a a') := by
  have hsub : Ioc a a' ⊆ Ioi 0 := fun k hk => ha.trans_lt hk.1
  refine integrableOn_dkr_of_bound (M := J.card) (show 0 < 2 * g by linarith)
    ((aemeasurable_dropPen hg hZ hP).mono_set hsub).aestronglyMeasurable fun k hk => ?_
  have hk0 : 0 < k := hsub hk
  rw [abs_le]
  exact ⟨by linarith [dropPen_nonneg (b := b) (x := x) (J := J) hg hZ hP hk0,
    (Nat.cast_nonneg J.card : (0 : ℝ) ≤ J.card)], dropPen_le_card hg hZ hP hk0⟩

/-- `∫_0^1 ξ_J d(k^r) ≤ |J| κ^r + ∫_κ^1 ξ_J d(k^r)` for `0 < κ ≤ 1`. -/
theorem dkr_dropPen_le (hg : 0 < g) (hZ : Admissible g Z) (hP : ∀ c, 0 ≤ c ⬝ᵥ (P *ᵥ c))
    {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    dkr (r g) (dropPen g b Z x J P) 0 1 ≤
      (J.card : ℝ) * κ ^ r g + dkr (r g) (dropPen g b Z x J P) κ 1 := by
  have hr : 0 < r g := show 0 < 2 * g by linarith
  rw [dkr_split hκ.le hκ1 (integrableOn_dkr_dropPen hg hZ hP le_rfl)
    (integrableOn_dkr_dropPen hg hZ hP hκ.le)]
  refine add_le_add ?_ le_rfl
  calc dkr (r g) (dropPen g b Z x J P) 0 κ ≤ dkr (r g) (fun _ => (J.card : ℝ)) 0 κ :=
        dkr_mono hr le_rfl (integrableOn_dkr_dropPen hg hZ hP le_rfl)
          (integrableOn_dkr_of_bound (M := J.card) hr aestronglyMeasurable_const fun _ _ =>
            (abs_of_nonneg (Nat.cast_nonneg _)).le)
          fun k hk => dropPen_le_card hg hZ hP hk.1
    _ = (J.card : ℝ) * κ ^ r g := by
        rw [dkr_const hr hκ.le, Real.zero_rpow hr.ne', sub_zero]

/-! #### No penalty -/

theorem form_zero_nonneg (c : Fin m → ℝ) : 0 ≤ c ⬝ᵥ ((0 : Matrix (Fin m) (Fin m) ℝ) *ᵥ c) := by
  simp

theorem dropPen_zero_nonneg (hg : 0 < g) (hZ : Admissible g Z) {k : ℝ} (hk : 0 < k) :
    0 ≤ dropPen g b Z x J 0 k :=
  dropPen_nonneg hg hZ form_zero_nonneg hk

theorem dropPen_zero_le_card (hg : 0 < g) (hZ : Admissible g Z) {k : ℝ} (hk : 0 < k) :
    dropPen g b Z x J 0 k ≤ J.card :=
  dropPen_le_card hg hZ form_zero_nonneg hk

theorem aemeasurable_dropPen_zero (hg : 0 < g) (hZ : Admissible g Z) :
    AEMeasurable (dropPen g b Z x J 0) (volume.restrict (Ioi 0)) :=
  aemeasurable_dropPen hg hZ form_zero_nonneg

theorem integrableOn_dkr_dropPen_zero (hg : 0 < g) (hZ : Admissible g Z) {a a' : ℝ}
    (ha : 0 ≤ a) :
    IntegrableOn (fun k => dropPen g b Z x J 0 k * (r g * k ^ (r g - 1))) (Ioc a a') :=
  integrableOn_dkr_dropPen hg hZ form_zero_nonneg ha

theorem dkr_dropPen_zero_le (hg : 0 < g) (hZ : Admissible g Z) {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) :
    dkr (r g) (dropPen g b Z x J 0) 0 1 ≤
      (J.card : ℝ) * κ ^ r g + dkr (r g) (dropPen g b Z x J 0) κ 1 :=
  dkr_dropPen_le hg hZ form_zero_nonneg hκ hκ1

end Drop

end LTSmallExp.Local
