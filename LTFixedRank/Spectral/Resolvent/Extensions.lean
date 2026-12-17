import LTFixedRank.Spectral.Resolvent.Extensions.Neumann
import LTFixedRank.Spectral.FormMinMax
import LTFixedRank.Optimizer.Existence.Basic

/-!
# Resolvents: uniqueness, bounded additions and the strip continuation

Proofs of interfaces stated in `Spectral/Resolvent.lean` (suffix `_proof`), with the sibling
interfaces they depend on (existence `resolvent_spec`) taken as hypotheses.

* `SolvesWeak V u S`: `S` solves the weak resolvent problem for every datum.
  `SolvesWeak.unique`, `resolvent_eq_of_solvesWeak`: such an `S` is unique and equals
  `resolvent V u` (existence plus symmetry of the forms gives uniqueness, no gap needed);
  `resolvent_eq_of_weak_proof`.
* `noEigenAt_of_solvesWeak`: a weak resolvent excludes the eigenvalue `-u²` (from
  `minmax_attained`).
* `resolvent_add_eq`: `R_u^{W+T} = R_u^W (1 - T R_u^W)⁻¹` when `‖T R_u^W‖ < 1`.
* Strip continuation: `stripEntry_differentiableOn_proof`, `norm_stripEntry_le_proof`,
  `stripEntry_resolvent_proof`.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

/-! ### Uniqueness of the weak resolvent -/

/-- `S` solves the weak resolvent problem for `V` at momentum `u`, for every datum. -/
def SolvesWeak (V : Plane → ℝ) (u : ℝ) (S : L2 →L[ℝ] L2) : Prop :=
  ∀ g : L2, ∃ w : H1, toL2 w = S g ∧ ∀ v : H1, innerU u w v - formV V w v = ⟪g, toL2 v⟫_ℝ

/-- A weak solution of the homogeneous problem vanishes once the problem is solvable for every
datum. -/
theorem SolvesWeak.toL2_eq_zero {V : Plane → ℝ} {u : ℝ} {S : L2 →L[ℝ] L2}
    (hS : SolvesWeak V u S) {d : H1} (hd : ∀ v : H1, innerU u d v - formV V d v = 0) :
    toL2 d = 0 := by
  have h0 : ∀ h : L2, ⟪h, toL2 d⟫_ℝ = 0 := by
    intro h
    obtain ⟨z, -, hz⟩ := hS h
    rw [← hz d, innerU_comm, formV_comm]
    exact hd z
  exact inner_self_eq_zero.1 (h0 (toL2 d))

theorem SolvesWeak.toL2_eq {V : Plane → ℝ} {u : ℝ} {S : L2 →L[ℝ] L2}
    (hS : SolvesWeak V u S) {g : L2} {w : H1}
    (hw : ∀ v : H1, innerU u w v - formV V w v = ⟪g, toL2 v⟫_ℝ) : toL2 w = S g := by
  obtain ⟨w', hw', hwv'⟩ := hS g
  have hd : ∀ v : H1, innerU u (w - w') v - formV V (w - w') v = 0 := fun v => by
    have e1 : innerU u (w - w') v = innerU u w v - innerU u w' v := by
      rw [map_sub]; rfl
    have e2 : formV V (w - w') v = formV V w v - formV V w' v := by
      rw [map_sub]; rfl
    rw [e1, e2]
    linarith [hw v, hwv' v]
  have := hS.toL2_eq_zero hd
  rw [map_sub, sub_eq_zero] at this
  rw [this, hw']

theorem SolvesWeak.unique {V : Plane → ℝ} {u : ℝ} {S S' : L2 →L[ℝ] L2} (hS : SolvesWeak V u S)
    (hS' : SolvesWeak V u S') : S = S' := by
  ext1 g
  obtain ⟨w', hw', hwv'⟩ := hS' g
  rw [← hS.toL2_eq hwv', hw']

theorem solvesWeak_resolvent {V : Plane → ℝ} {u : ℝ} {S : L2 →L[ℝ] L2}
    (hS : SolvesWeak V u S) : SolvesWeak V u (resolvent V u) := by
  have h : ∃ T : L2 →L[ℝ] L2, ∀ g : L2, ∃ w : H1, toL2 w = T g ∧
      ∀ v : H1, innerU u w v - formV V w v = ⟪g, toL2 v⟫_ℝ := ⟨S, hS⟩
  unfold resolvent
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

/-- An operator solving the weak problem for every datum is the resolvent. -/
theorem resolvent_eq_of_solvesWeak {V : Plane → ℝ} {u : ℝ} {S : L2 →L[ℝ] L2}
    (hS : SolvesWeak V u S) : resolvent V u = S :=
  (solvesWeak_resolvent hS).unique hS

/-- Proof of `resolvent_eq_of_weak`, from existence (`resolvent_spec`). -/
theorem resolvent_eq_of_weak_proof {W : Plane → ℝ} {u : ℝ}
    (hspec : ∀ g : L2, ∃ w : H1, toL2 w = resolvent W u g ∧
      ∀ v : H1, innerU u w v - formV W w v = ⟪g, toL2 v⟫_ℝ) {g : L2} {w : H1}
    (hw : ∀ v : H1, innerU u w v - formV W w v = ⟪g, toL2 v⟫_ℝ) :
    toL2 w = resolvent W u g :=
  SolvesWeak.toL2_eq hspec hw

/-- A weak resolvent at momentum `u > 0` excludes the eigenvalue `-u²`. -/
theorem noEigenAt_of_solvesWeak {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hVm : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) (hV : MemLp V (ENNReal.ofReal (1 + γ))) {u : ℝ} (hu : 0 < u)
    {S : L2 →L[ℝ] L2} (hS : SolvesWeak V u S) : NoEigenAt V u := by
  intro j hj hk
  have hpos : 0 < kSq V j := by rw [hk]; exact ENNReal.ofReal_pos.2 (by positivity)
  by_cases h0 : V =ᵐ[volume] 0
  · rw [kSq_eq_zero_of_ae_zero h0 hj] at hpos
    exact lt_irrefl _ hpos
  have hadm : Admissible γ V := ⟨hVm, hV0, hV, h0⟩
  obtain ⟨e, he, heig⟩ := minmax_attained hγ hadm hpos
  set i : Fin j := ⟨j - 1, by omega⟩
  have hκ : (kSq V ((i : ℕ) + 1)).toReal.sqrt = u := by
    have : (i : ℕ) + 1 = j := by simp [i]; omega
    rw [this, hk, ENNReal.toReal_ofReal (by positivity), Real.sqrt_sq hu.le]
  have hei := heig i
  rw [hκ] at hei
  have hd : ∀ v : H1, innerU u (e i) v - formV V (e i) v = 0 := fun v => by
    have := hei v
    rw [innerU_apply]
    linarith
  have h1 : ‖toL2 (e i)‖ = 1 := he.1 i
  rw [hS.toL2_eq_zero hd, norm_zero] at h1
  exact zero_ne_one h1

variable {T : Plane → ℝ} {b : ℝ}

/-! ### Adding a bounded potential -/

theorem formV_add {γ : ℝ} (hγ : 0 < γ) {W : Plane → ℝ} (hWm : Measurable W)
    (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hTm : Measurable T)
    (hT : MemLp T (ENNReal.ofReal (1 + γ))) (hTb : ∀ x, |T x| ≤ b) (f g : H1) :
    formV (W + T) f g = formV W f g + ⟪mulL2 T hTm hTb (toL2 f), toL2 g⟫_ℝ := by
  have hW' := formBounded_of_memLp hγ hWm hW
  have hT' := formBounded_of_memLp hγ hTm hT
  have hWT := formBounded_of_memLp hγ (hWm.add hTm) (hW.add hT)
  rw [formV_apply hWT, formV_apply hW', inner_mulL2, ← integral_add (hW'.1 f g) (hT'.1 f g)]
  congr 1
  funext x
  simp only [Pi.add_apply]
  ring

/-- **Neumann series for a bounded addition.** If `|T| ≤ b` (measurable, in `Lᵖ`) and
`‖T R_u^W‖ < 1`, then `R_u^{W+T} = R_u^W (1 - T R_u^W)⁻¹`. -/
theorem resolvent_add_eq {γ : ℝ} (hγ : 0 < γ) {W : Plane → ℝ}
    (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hWm : Measurable W) {u : ℝ}
    (hspec : SolvesWeak W u (resolvent W u)) (hTm : Measurable T)
    (hT : MemLp T (ENNReal.ofReal (1 + γ))) (hTb : ∀ x, |T x| ≤ b)
    (hsmall : ‖mulL2 T hTm hTb ∘L resolvent W u‖ < 1) :
    SolvesWeak (W + T) u
      (resolvent W u ∘L Ring.inverse (1 - mulL2 T hTm hTb ∘L resolvent W u)) ∧
    resolvent (W + T) u =
      resolvent W u ∘L Ring.inverse (1 - mulL2 T hTm hTb ∘L resolvent W u) := by
  set R := resolvent W u
  set M := mulL2 T hTm hTb
  set X := Units.oneSub (M ∘L R) hsmall
  have hX : Ring.inverse (1 - M ∘L R) = ↑X⁻¹ := by
    rw [← Ring.inverse_unit X]; rfl
  have hS : SolvesWeak (W + T) u (R ∘L Ring.inverse (1 - M ∘L R)) := by
    rw [hX]
    intro g
    set h := (↑X⁻¹ : L2 →L[ℝ] L2) g
    have hh : h - M (R h) = g := by
      have e : ((1 - M ∘L R) * ↑X⁻¹ : L2 →L[ℝ] L2) = 1 := X.mul_inv
      have := congrArg (fun F : L2 →L[ℝ] L2 => F g) e
      simpa [h] using this
    obtain ⟨w, hw, hwv⟩ := hspec h
    refine ⟨w, hw, fun v => ?_⟩
    rw [formV_add hγ hWm hW hTm hT hTb, hw, ← hh, inner_sub_left]
    have := hwv v
    linarith
  exact ⟨hS, resolvent_eq_of_solvesWeak hS⟩

/-! ### The strip continuation -/

lemma norm_pow_apply_le (R : L2 →L[ℝ] L2) (n : ℕ) (v : L2) : ‖(R ^ n) v‖ ≤ ‖R‖ ^ n * ‖v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc ‖(R ^ (n + 1)) v‖ = ‖R ((R ^ n) v)‖ := by rw [pow_succ']; rfl
      _ ≤ ‖R‖ * (‖R‖ ^ n * ‖v‖) := (R.le_opNorm _).trans (by gcongr)
      _ = ‖R‖ ^ (n + 1) * ‖v‖ := by ring

lemma abs_inner_comp_le (R L Rr : L2 →L[ℝ] L2) (f g : L2) (n : ℕ) :
    |⟪f, (L ∘L (R ^ n) ∘L Rr) g⟫_ℝ| ≤ ‖f‖ * ‖L‖ * ‖Rr‖ * ‖g‖ * ‖R‖ ^ n := by
  calc |⟪f, (L ∘L (R ^ n) ∘L Rr) g⟫_ℝ| ≤ ‖f‖ * ‖(L ∘L (R ^ n) ∘L Rr) g‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖f‖ * (‖L‖ * (‖R‖ ^ n * (‖Rr‖ * ‖g‖))) := by
        gcongr
        refine (L.le_opNorm _).trans ?_
        gcongr
        refine (norm_pow_apply_le R n _).trans ?_
        gcongr
        exact Rr.le_opNorm g
    _ = _ := by ring

lemma norm_stripTerm_le (R L Rr : L2 →L[ℝ] L2) (s₀ : ℝ) (f g : L2) (s : ℂ) (n : ℕ) :
    ‖(-(s - s₀)) ^ n * ((⟪f, (L ∘L (R ^ n) ∘L Rr) g⟫_ℝ : ℝ) : ℂ)‖ ≤
      ‖f‖ * ‖L‖ * ‖Rr‖ * ‖g‖ * (‖R‖ * ‖s - s₀‖) ^ n := by
  rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  have := abs_inner_comp_le R L Rr f g n
  calc ‖s - ↑s₀‖ ^ n * |⟪f, (L ∘L (R ^ n) ∘L Rr) g⟫_ℝ|
      ≤ ‖s - ↑s₀‖ ^ n * (‖f‖ * ‖L‖ * ‖Rr‖ * ‖g‖ * ‖R‖ ^ n) := by gcongr
    _ = _ := by ring

/-- Proof of `norm_stripEntry_le`. -/
theorem norm_stripEntry_le_proof (R L Rr : L2 →L[ℝ] L2) (s₀ : ℝ) (f g : L2) {s : ℂ}
    (hs : ‖R‖ * ‖s - s₀‖ < 1) :
    ‖stripEntry R L Rr s₀ f g s‖ ≤ ‖f‖ * ‖L‖ * ‖Rr‖ * ‖g‖ / (1 - ‖R‖ * ‖s - s₀‖) := by
  have h0 : 0 ≤ ‖R‖ * ‖s - s₀‖ := by positivity
  have hg := (hasSum_geometric_of_lt_one h0 hs).mul_left (‖f‖ * ‖L‖ * ‖Rr‖ * ‖g‖)
  refine (tsum_of_norm_bounded hg (norm_stripTerm_le R L Rr s₀ f g s)).trans_eq ?_
  rw [div_eq_mul_inv]

/-- Proof of `stripEntry_differentiableOn`. -/
theorem stripEntry_differentiableOn_proof (R L Rr : L2 →L[ℝ] L2) (s₀ : ℝ) (f g : L2) {r : ℝ}
    (hr : ‖R‖ * r < 1) :
    DifferentiableOn ℂ (stripEntry R L Rr s₀ f g) (Metric.ball (s₀ : ℂ) r) := by
  rcases le_or_gt r 0 with hr0 | hr0
  · rw [Metric.ball_eq_empty.2 hr0]; exact differentiableOn_empty
  have h0 : 0 ≤ ‖R‖ * r := by positivity
  have hsum := (summable_geometric_of_lt_one h0 hr).mul_left (‖f‖ * ‖L‖ * ‖Rr‖ * ‖g‖)
  refine Complex.differentiableOn_tsum_of_summable_norm hsum (fun n => ?_) Metric.isOpen_ball
    (fun n w hw => ?_)
  · exact ((differentiable_id.sub_const _).neg.pow n).mul_const _ |>.differentiableOn
  · refine (norm_stripTerm_le R L Rr s₀ f g w n).trans ?_
    rw [Metric.mem_ball, dist_eq_norm] at hw
    gcongr

/-- The resolvent identity in the spectral parameter: for `‖(v² - u²) R_u‖ < 1`,
`R_v = R_u (1 + (v² - u²) R_u)⁻¹`, as the geometric series in `t = -(v² - u²) R_u`. -/
theorem solvesWeak_shift {W : Plane → ℝ} {u v : ℝ} (hspec : SolvesWeak W u (resolvent W u)) :
    let t := (-(v ^ 2 - u ^ 2)) • resolvent W u
    ∀ ht : ‖t‖ < 1, SolvesWeak W v (resolvent W u ∘L ↑(Units.oneSub t ht)⁻¹) := by
  intro t ht g
  set R := resolvent W u
  set X := Units.oneSub t ht
  set h := (↑X⁻¹ : L2 →L[ℝ] L2) g
  have hh : h + (v ^ 2 - u ^ 2) • R h = g := by
    have e : ((1 - t) * ↑X⁻¹ : L2 →L[ℝ] L2) = 1 := X.mul_inv
    have := congrArg (fun F : L2 →L[ℝ] L2 => F g) e
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply] at this
    rw [← this]
    change _ = (↑X⁻¹ : L2 →L[ℝ] L2) g - (-(v ^ 2 - u ^ 2)) • R ((↑X⁻¹ : L2 →L[ℝ] L2) g)
    rw [neg_smul, sub_neg_eq_add]
  obtain ⟨w, hw, hwv⟩ := hspec h
  refine ⟨w, hw, fun ν => ?_⟩
  have e1 : innerU v w ν = innerU u w ν + (v ^ 2 - u ^ 2) * ⟪toL2 w, toL2 ν⟫_ℝ := by
    rw [innerU_apply, innerU_apply]; ring
  rw [e1, ← hh, inner_add_left, real_inner_smul_left, hw]
  linarith [hwv ν]

lemma norm_shift_lt {R : L2 →L[ℝ] L2} {c : ℝ} (h : ‖R‖ * |c| < 1) : ‖(-c) • R‖ < 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_neg, mul_comm]; exact h

/-- Proof of `stripEntry_resolvent`, from existence at `u` (`resolvent_spec`). -/
theorem stripEntry_resolvent_proof {γ : ℝ} (hγ : 0 < γ) {W : Plane → ℝ}
    (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) {u : ℝ}
    (hspec : SolvesWeak W u (resolvent W u)) {v : ℝ} (hv : 0 < v)
    (huv : ‖resolvent W u‖ * |v ^ 2 - u ^ 2| < 1) (L Rr : L2 →L[ℝ] L2) (f g : L2) :
    NoEigenAt W v ∧
      stripEntry (resolvent W u) L (resolvent W u ∘L Rr) (u ^ 2) f g ((v ^ 2 : ℝ) : ℂ) =
        ((⟪f, (L ∘L resolvent W v ∘L Rr) g⟫_ℝ : ℝ) : ℂ) := by
  set R := resolvent W u
  set c := v ^ 2 - u ^ 2
  set t := (-c) • R
  have ht : ‖t‖ < 1 := norm_shift_lt huv
  set X := Units.oneSub t ht
  have hS := solvesWeak_shift hspec ht
  have hRv : resolvent W v = R ∘L ↑X⁻¹ := resolvent_eq_of_solvesWeak hS
  refine ⟨noEigenAt_of_solvesWeak hγ hWm hW0 hW hv hS, ?_⟩
  have hcomm : Commute R (↑X⁻¹ : L2 →L[ℝ] L2) := by
    refine Commute.units_inv_right ?_
    change Commute R (1 - t)
    refine (Commute.one_right R).sub_right ?_
    ext1 z
    change R ((-c) • R z) = (-c) • R (R z)
    rw [map_smul]
  set y := (R ∘L Rr) g
  set Φ : (L2 →L[ℝ] L2) →L[ℝ] ℝ :=
    ((innerSL ℝ f).comp L).comp (ContinuousLinearMap.apply ℝ L2 y)
  have hΦ : ∀ X' : L2 →L[ℝ] L2, Φ X' = ⟪f, L (X' y)⟫_ℝ := fun X' => rfl
  have hsum : HasSum (fun n => t ^ n) (↑X⁻¹ : L2 →L[ℝ] L2) :=
    (summable_geometric_of_norm_lt_one ht).hasSum
  have htn : ∀ (n : ℕ) (z : L2), (t ^ n) z = (-c) ^ n • (R ^ n) z := by
    intro n z
    induction n with
    | zero => simp
    | succ n ih =>
      have e1 : (t ^ (n + 1)) z = t ((t ^ n) z) := by rw [pow_succ']; rfl
      have e2 : (R ^ (n + 1)) z = R ((R ^ n) z) := by rw [pow_succ']; rfl
      rw [e1, e2, ih]
      change (-c) • R ((-c) ^ n • (R ^ n) z) = _
      rw [map_smul, smul_smul, pow_succ']
  have hsumC := (Complex.ofRealCLM.hasSum (Φ.hasSum hsum))
  have hterm : ∀ n : ℕ, (-(((v ^ 2 : ℝ) : ℂ) - ((u ^ 2 : ℝ) : ℂ))) ^ n *
      ((⟪f, (L ∘L (R ^ n) ∘L (R ∘L Rr)) g⟫_ℝ : ℝ) : ℂ) = Complex.ofRealCLM (Φ (t ^ n)) := by
    intro n
    rw [Complex.ofRealCLM_apply, hΦ, htn, map_smul, inner_smul_right]
    simp only [c, y]
    push_cast
    rfl
  unfold stripEntry
  simp_rw [hterm]
  rw [hsumC.tsum_eq, Complex.ofRealCLM_apply, hΦ, hRv]
  congr 2
  change L ((↑X⁻¹ : L2 →L[ℝ] L2) (R (Rr g))) = L (R ((↑X⁻¹ : L2 →L[ℝ] L2) (Rr g)))
  congr 1
  exact (congrArg (fun F : L2 →L[ℝ] L2 => F (Rr g)) hcomm.eq).symm

/-! ### The second resolvent identity at kernel level -/

lemma memLp_of_integrable_of_le {γ : ℝ} (hγ : 0 < γ) (hTm : Measurable T) (hT0 : ∀ x, 0 ≤ T x)
    (hT1 : Integrable T) {M : ℝ} (hTM : ∀ x, T x ≤ M) : MemLp T (ENNReal.ofReal (1 + γ)) := by
  have hp0 : ENNReal.ofReal (1 + γ) ≠ 0 := by simp; linarith
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by linarith)]
  have hM : 0 ≤ M := (hT0 0).trans (hTM 0)
  calc ∫⁻ x, ‖T x‖ₑ ^ (1 + γ) ≤ ∫⁻ x, ENNReal.ofReal (M ^ γ) * ‖T x‖ₑ := by
        refine lintegral_mono fun x => ?_
        rw [Real.enorm_eq_ofReal (hT0 x), ENNReal.ofReal_rpow_of_nonneg (hT0 x) (by linarith),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.rpow_add' (hT0 x) (by linarith), Real.rpow_one]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hT0 x) (hTM x) hγ.le) (hT0 x)
    _ = ENNReal.ofReal (M ^ γ) * ∫⁻ x, ‖T x‖ₑ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hT1.2
  exact hTm.aestronglyMeasurable

/-- The second resolvent identity `R^{W+T} = R^W + R^W T R^{W+T}` for a bounded addition. -/
theorem resolvent_add_identity {γ : ℝ} (hγ : 0 < γ) {W : Plane → ℝ}
    (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hWm : Measurable W) {u : ℝ}
    (hspec : SolvesWeak W u (resolvent W u)) (hspecT : SolvesWeak (W + T) u (resolvent (W + T) u))
    (hTm : Measurable T) (hT : MemLp T (ENNReal.ofReal (1 + γ))) (hTb : ∀ x, |T x| ≤ b) :
    resolvent (W + T) u =
      resolvent W u + resolvent W u ∘L mulL2 T hTm hTb ∘L resolvent (W + T) u := by
  ext1 g
  obtain ⟨w, hw, hwv⟩ := hspecT g
  have h : ∀ v : H1, innerU u w v - formV W w v =
      ⟪g + mulL2 T hTm hTb (resolvent (W + T) u g), toL2 v⟫_ℝ := fun v => by
    have := hwv v
    rw [formV_add hγ hWm hW hTm hT hTb, hw] at this
    rw [inner_add_left]
    linarith
  rw [← hw, hspec.toL2_eq h, map_add]
  rfl

/-- Proof of `resolventKernel_add`, from existence (`resolvent_spec`) and kernel existence
(`kernelOp_resolventKernel`) for `W` and `W + T`. -/
theorem resolventKernel_add_proof {γ : ℝ} (hγ : 0 < γ) {W : Plane → ℝ}
    (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hWm : Measurable W) {u : ℝ}
    (hTm : Measurable T) (hT0 : ∀ x, 0 ≤ T x) (hT1 : Integrable T) {M : ℝ} (hTM : ∀ x, T x ≤ M)
    (hspec : SolvesWeak W u (resolvent W u)) (hspecT : SolvesWeak (W + T) u (resolvent (W + T) u))
    (hk : IsBoundedKernel volume (resolventKernel W u) ∧
      kernelOp volume (resolventKernel W u) = resolvent W u)
    (hkT : IsBoundedKernel volume (resolventKernel (W + T) u) ∧
      kernelOp volume (resolventKernel (W + T) u) = resolvent (W + T) u) :
    ∀ᵐ p : Plane × Plane ∂(volume.prod volume),
      Integrable (fun z => resolventKernel W u p.1 z * T z * resolventKernel (W + T) u z p.2) ∧
      resolventKernel (W + T) u p.1 p.2 = resolventKernel W u p.1 p.2 +
        ∫ z, resolventKernel W u p.1 z * T z * resolventKernel (W + T) u z p.2 := by
  have hTb : ∀ x, |T x| ≤ M := fun x => by rw [abs_of_nonneg (hT0 x)]; exact hTM x
  have hT := memLp_of_integrable_of_le hγ hTm hT0 hT1 hTM
  set Γ := resolventKernel W u
  set Γ' := resolventKernel (W + T) u
  have hcomp := hk.1.comp hkT.1 hTm hTb
  have hsum : IsBoundedKernel volume (Γ + compKernel Γ T Γ') := hk.1.add hcomp
  have hop : kernelOp volume Γ' = kernelOp volume (Γ + compKernel Γ T Γ') := by
    rw [kernelOp_add hk.1 hcomp, kernelOp_compKernel hk.1 hkT.1 hTm hTb, hk.2, hkT.2]
    exact resolvent_add_identity hγ hW hWm hspec hspecT hTm hT hTb
  filter_upwards [ae_eq_of_kernelOp_eq hkT.1 hsum hop, ae_integrable_compKernel hk.1 hkT.1 hTm hTb]
    with p hp hpi
  exact ⟨hpi, hp⟩

/-! ### Small positive additions -/

/-- Proof of `resolventKernel_add_le`, from existence (`resolvent_spec`) and kernel existence
(`kernelOp_resolventKernel`), passed as hypotheses for all backgrounds. -/
theorem resolventKernel_add_le_proof {γ : ℝ} (hγ : 0 < γ) {C : ℝ} (hC : 0 < C)
    (hspecF : ∀ (V : Plane → ℝ) (u : ℝ), MemLp V (ENNReal.ofReal (1 + γ)) → Measurable V →
      (∀ x, 0 ≤ V x) → 0 < u → NoEigenAt V u → SolvesWeak V u (resolvent V u))
    (hkerF : ∀ (V : Plane → ℝ) (u : ℝ), MemLp V (ENNReal.ofReal (1 + γ)) → Integrable V →
      Measurable V → (∀ x, 0 ≤ V x) → 0 < u → NoEigenAt V u →
      IsBoundedKernel volume (resolventKernel V u) ∧
        kernelOp volume (resolventKernel V u) = resolvent V u) :
    ∃ δ > 0, ∃ C' > 0, ∀ (W T : Plane → ℝ) (Ω : Set Plane) (u M : ℝ),
      MemLp W (ENNReal.ofReal (1 + γ)) → Integrable W → Measurable W → (∀ x, 0 ≤ W x) →
      MeasurableSet Ω → Measurable T → (∀ x, 0 ≤ T x) → (∀ x, x ∉ Ω → T x = 0) →
      (∀ x, T x ≤ M) → Integrable T → 0 < u → NoEigenAt W u →
      u ^ 2 * ‖resolvent W u‖ ≤ C →
      (∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ∈ Ω → p.2 ∈ Ω →
        |resolventKernel W u p.1 p.2| ≤ C * freeKernel u (p.1 - p.2)) →
      (∫ x, T x) + M / u ^ 2 ≤ δ →
      NoEigenAt (W + T) u ∧
      (∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ∈ Ω → p.2 ∈ Ω →
        |resolventKernel (W + T) u p.1 p.2 - resolventKernel W u p.1 p.2| ≤
          C' * ((∫ x, T x) + M / u ^ 2) * freeKernel u (p.1 - p.2)) ∧
      ((∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ∈ Ω → p.2 ∈ Ω →
          0 ≤ resolventKernel W u p.1 p.2) →
        ∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ∈ Ω → p.2 ∈ Ω →
          resolventKernel W u p.1 p.2 ≤ resolventKernel (W + T) u p.1 p.2) := by
  obtain ⟨C₃, hC₃, h3⟩ := exists_lintegral_three_point_le
  refine ⟨1 / (2 * C * (C₃ + 1)), by positivity, 2 * C ^ 2 * C₃, by positivity,
    fun W T Ω u M hW hW1 hWm hW0 hΩ hTm hT0 hTΩ hTM hT1 hu hgap hRC hdom hδ => ?_⟩
  set d := (∫ x, T x) + M / u ^ 2
  have hM : 0 ≤ M := (hT0 0).trans (hTM 0)
  have hTb : ∀ x, |T x| ≤ M := fun x => by rw [abs_of_nonneg (hT0 x)]; exact hTM x
  have hT := memLp_of_integrable_of_le hγ hTm hT0 hT1 hTM
  have hd : 0 ≤ d := add_nonneg (integral_nonneg hT0) (by positivity)
  have hMd : M / u ^ 2 ≤ d := le_add_of_nonneg_left (integral_nonneg hT0)
  have hR : ‖resolvent W u‖ ≤ C / u ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hkey : C * (C₃ + 1) * d ≤ 1 / 2 := by
    calc C * (C₃ + 1) * d ≤ C * (C₃ + 1) * (1 / (2 * C * (C₃ + 1))) := by gcongr
      _ = 1 / 2 := by field_simp
  have hCd : 0 ≤ C * d := mul_nonneg hC.le hd
  have hexp : C * (C₃ + 1) * d = C * (C₃ * d) + C * d := by ring
  have hq : C * (C₃ * d) ≤ 1 / 2 := by
    have : 0 ≤ C * (C₃ * d) := by positivity
    linarith
  have hsmall : C / u ^ 2 * M ≤ 1 / 2 := by
    have e : C / u ^ 2 * M = C * (M / u ^ 2) := by ring
    have h1 : C * (M / u ^ 2) ≤ C * d := mul_le_mul_of_nonneg_left hMd hC.le
    have : 0 ≤ C * (C₃ * d) := by positivity
    rw [e]; linarith
  have hop : ‖mulL2 T hTm hTb ∘L resolvent W u‖ < 1 := by
    calc ‖mulL2 T hTm hTb ∘L resolvent W u‖ ≤ ‖mulL2 T hTm hTb‖ * ‖resolvent W u‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M * (C / u ^ 2) := by gcongr; exact norm_mulL2_le hTm hTb hM
      _ ≤ 1 / 2 := by linarith
      _ < 1 := by norm_num
  have hspec := hspecF W u hW hWm hW0 hu hgap
  obtain ⟨hSWT, -⟩ := resolvent_add_eq hγ hW hWm hspec hTm hT hTb hop
  have hWT0 : ∀ x, 0 ≤ (W + T) x := fun x => add_nonneg (hW0 x) (hT0 x)
  have hgapT : NoEigenAt (W + T) u :=
    noEigenAt_of_solvesWeak hγ (hWm.add hTm) hWT0 (hW.add hT) hu hSWT
  have hspecT := solvesWeak_resolvent hSWT
  have hk := hkerF W u hW hW1 hWm hW0 hu hgap
  have hkT := hkerF (W + T) u (hW.add hT) (hW1.add hT1) (hWm.add hTm) hWT0 hu hgapT
  have hid := resolventKernel_add_proof hγ hW hWm hTm hT0 hT1 hTM hspec hspecT hk hkT
  have hRk : ‖kernelOp volume (resolventKernel W u)‖ ≤ C / u ^ 2 := by rw [hk.2]; exact hR
  obtain ⟨h1, h2⟩ := neumann_restrict hC hC₃.le hu hΩ hTm hT0 hTΩ hTM
    (h3 u hu T hTm hT0 hT1 M hTM) hk.1 hkT.1 hdom hRk
    (by filter_upwards [hid] with p hp; exact hp.2) hq hsmall
  exact ⟨hgapT, h1, h2⟩

end LTFixedRank
