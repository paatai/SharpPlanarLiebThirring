import LTSmallExp.Local.Separation.Static
import LTSmallExp.Local.Separation.Cluster.Quadratic
import LTSmallExp.Selection.Packing

/-!
# The geometry of a configuration and the lower bound for `A₀` (paper, lines 830–853)

For a configuration (`Config`) with `d' = |x_i - x_j|` and `J = J(r₀)` about `x_c`:

* `geom_of_config`: `σ_i = -𝔡 - log d'`, `r₋ ≤ r₀ ≤ d'/8`, `|x_i - x_c| ∈ [d'/2, 3d'/2]`, the sites
  of `J` lie within `3d'` of `x_i`, `i ∉ J` and `|x_i - x_c|/r₀ ≥ 𝔑/2` (`Geom`);
* `quad_static_lower`, `Geom.static_lower`: (static) on `v - q e_i` gives
  `A₀[v] ≥ q² (𝔡/2 - C_A) - 2q E(v) - δ (|v|² + q²)`, where `E(v) = Σ v_l (log|y_l - P| - log|P|)`
  is the logarithmic moment of `v` at the rescaled position `P` of `x_i` (`logMoment`);
* `Geom.diag_ge`: the pair form of (static) on `l, i` gives `σ_l + log r₀ ≥ 𝔡/2 - C₁` on `J`;
* `card_sitesNear_le`: `|J(R)| ≤ (2/c_sep + 1)² e^{2T'}` for `R ≤ e^{T'}`;
* `negTrace_eps_le`: `tr(B_ε)₋ ≤ θ tr(B₁)₋ + δ |J|` from the lower bound for `A₀` and the bounds of
  the heat-form integrals.
-/

open MeasureTheory Metric Filter Topology Matrix

noncomputable section

namespace LTSmallExp.Local.Cluster

/-- The constant `C_A = 2 log(3/2) - 2 log c_B` of the lower bound for `A₀`. -/
def staticConst : ℝ := 2 * Real.log (3 / 2) - 2 * Real.log cB

/-- The constant `C₁ = 2 log 3 - 2 log c_B + 2` of the singleton tests. -/
def diagConst : ℝ := 2 * Real.log 3 - 2 * Real.log cB + 2

/-- `E(v) = Σ v_l (log |y_l - P| - log |P|)`. -/
def logMoment {κ : Type*} [Fintype κ] (y : κ → Plane) (v : κ → ℝ) (P : Plane) : ℝ :=
  ∑ l, v l * (Real.log ‖y l - P‖ - Real.log ‖P‖)

section Geometry

variable {m : ℕ} {g b C₀ : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane} {i j c : Fin m} {r₀ : ℝ}

/-- The geometry of a configuration (lines 830–831). -/
structure Geom (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (i j c : Fin m) (r₀ : ℝ) : Prop where
  dist_pos : 0 < dist (x i) (x j)
  mark_eq : markAt g b Z x i = -deficit g b Z x i j - Real.log (dist (x i) (x j))
  r₀_pos : 0 < r₀
  eight_mul_le : 8 * r₀ ≤ dist (x i) (x j)
  log_le : Real.log (dist (x i) (x j)) - deficit g b Z x i j / 2 ≤ Real.log r₀
  half_le : dist (x i) (x j) / 2 ≤ dist (x i) (x c)
  le_three_halves : dist (x i) (x c) ≤ 3 * dist (x i) (x j) / 2
  near : ∀ l ∈ sitesNear x (x c) r₀, dist (x l) (x i) ≤ 3 * dist (x i) (x j)
  not_mem : i ∉ sitesNear x (x c) r₀
  ratio : annRatio g / 2 ≤ dist (x i) (x c) / r₀

theorem geom_of_config (h : Config g b C₀ Z x i j c r₀) (hd : 0 < dist (x i) (x j))
    (hp : 0 < poleAt g b Z x i) (h𝔑 : 8 ≤ annRatio g) (h𝔡 : 0 ≤ deficit g b Z x i j) :
    Geom g b Z x i j c r₀ := by
  have hplus : rPlus g b Z x i j ≤ dist (x i) (x j) := by
    unfold rPlus
    exact mul_le_of_le_one_right hd.le (Real.exp_le_one_iff.2 (by linarith))
  have hminus : 0 < rMinus g b Z x i j := by unfold rMinus; positivity
  have hr₀ : 0 < r₀ := hminus.trans_le h.r₀_ge
  have hr : annRatio g * r₀ ≤ rPlus g b Z x i j := h.r₀_le
  have h8 : 8 * r₀ ≤ dist (x i) (x j) := by nlinarith
  have hcj : dist (x c) (x j) ≤ dist (x i) (x j) / 2 := by have := h.centre; linarith
  have hic1 : dist (x i) (x j) ≤ dist (x i) (x c) + dist (x c) (x j) := dist_triangle _ _ _
  have hic2 : dist (x i) (x c) ≤ dist (x i) (x j) + dist (x c) (x j) := by
    have := dist_triangle (x i) (x j) (x c)
    rw [dist_comm (x j) (x c)] at this
    exact this
  refine ⟨hd, ?_, hr₀, h8, ?_, by linarith, by linarith, ?_, ?_, ?_⟩
  · simp only [deficit, markAt, Real.log_mul hp.ne' hd.ne']
    ring
  · have := Real.log_le_log hminus h.r₀_ge
    rwa [rMinus, Real.log_mul hd.ne' (Real.exp_pos _).ne', Real.log_exp, ← sub_eq_add_neg] at this
  · intro l hl
    have hl' : dist (x l) (x c) ≤ r₀ := (Finset.mem_filter.1 hl).2
    have := dist_triangle (x l) (x c) (x i)
    rw [dist_comm (x c) (x i)] at this
    linarith
  · intro hi
    have hi' : dist (x i) (x c) ≤ r₀ := (Finset.mem_filter.1 hi).2
    linarith
  · rw [le_div_iff₀ hr₀]
    linarith

end Geometry

section Static

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `(A (v, 0))_i = q log(c_B/|x_i - c|) - E(v)` for a site `i` outside `J`. -/
theorem staticMat_mulVec_extend (σ : ι → ℝ) {p : ι → Plane} (hp : Function.Injective p)
    (J : Finset ι) {i : ι} (hi : i ∉ J) (c : Plane) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hD : 0 < ‖p i - c‖) (v : J → ℝ) :
    (staticMat σ p *ᵥ extend J v) i = (∑ l, v l) * Real.log (cB / ‖p i - c‖) -
      logMoment (rescale (p ∘ Subtype.val) c r₀) v (r₀⁻¹ • (p i - c)) := by
  rw [mulVec_extend_apply, logMoment, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hil : i ≠ l.1 := fun h => hi (h ▸ l.2)
  have hpl : 0 < ‖p i - p l‖ := norm_pos_iff.2 (sub_ne_zero.2 (hp.ne hil))
  have e1 : rescale (p ∘ Subtype.val) c r₀ l - r₀⁻¹ • (p i - c) = r₀⁻¹ • (p l - p i) := by
    rw [rescale, ← smul_sub, Function.comp_apply, sub_sub_sub_cancel_right]
  have e2 : ‖rescale (p ∘ Subtype.val) c r₀ l - r₀⁻¹ • (p i - c)‖ = r₀⁻¹ * ‖p i - p l‖ := by
    rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr₀), norm_sub_rev]
  have e3 : ‖r₀⁻¹ • (p i - c)‖ = r₀⁻¹ * ‖p i - c‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr₀)]
  simp only [staticMat, Matrix.of_apply, hil, ↓reduceIte, e2, e3]
  rw [Real.log_div cB_pos.ne' hpl.ne', Real.log_div cB_pos.ne' hD.ne',
    Real.log_mul (inv_pos.2 hr₀).ne' hpl.ne', Real.log_mul (inv_pos.2 hr₀).ne' hD.ne']
  ring

omit [Fintype ι] in
theorem staticMat_symm (σ : ι → ℝ) (p : ι → Plane) (l k : ι) :
    staticMat σ p l k = staticMat σ p k l := by
  by_cases h : l = k
  · subst h; rfl
  · simp only [staticMat, Matrix.of_apply, h, Ne.symm h, ↓reduceIte, norm_sub_rev]

/-- (static) on `v - q e_i`, `q = Σ v_l`, for a site `i` outside `J`. -/
theorem quad_static_lower (σ : ι → ℝ) {p : ι → Plane} (hp : Function.Injective p)
    (J : Finset ι) {i : ι} (hi : i ∉ J) (c : Plane) {r₀ δ : ℝ} (hr₀ : 0 < r₀)
    (hD : 0 < ‖p i - c‖)
    (hst : ∀ w : ι → ℝ, ∑ l, w l = 0 → (∀ l, w l ≠ 0 → l ∈ J ∨ l = i) →
      -(δ * (w ⬝ᵥ w)) ≤ w ⬝ᵥ (staticMat σ p *ᵥ w)) (v : J → ℝ) :
    2 * (∑ l, v l) ^ 2 * Real.log (cB / ‖p i - c‖) - (∑ l, v l) ^ 2 * σ i -
        2 * (∑ l, v l) * logMoment (rescale (p ∘ Subtype.val) c r₀) v (r₀⁻¹ • (p i - c)) -
        δ * (v ⬝ᵥ v + (∑ l, v l) ^ 2) ≤
      v ⬝ᵥ staticMat (σ ∘ Subtype.val) (p ∘ Subtype.val) *ᵥ v := by
  set q := ∑ l, v l with hq
  set w := extend J v - q • Pi.single i 1 with hw
  have hVi : extend J v i = 0 := by simp [extend, hi]
  have hsum : ∑ l, w l = 0 := by
    simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, sum_extend,
      ← Finset.mul_sum, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte, mul_one, hq, sub_self]
  have hsupp : ∀ l, w l ≠ 0 → l ∈ J ∨ l = i := by
    intro l hl
    by_contra h
    push Not at h
    apply hl
    simp [hw, extend, h.1, h.2]
  have h1 := hst w hsum hsupp
  have hww : w ⬝ᵥ w = v ⬝ᵥ v + q ^ 2 := by
    have h1' := quad_sub_single (1 : Matrix ι ι ℝ) (fun l k => by simp [Matrix.one_apply, eq_comm])
      (extend J v) i q
    simp only [Matrix.one_mulVec, Matrix.one_apply_eq, mul_one, hVi, mul_zero, sub_zero] at h1'
    rw [h1', extend_dotProduct]
  rw [quad_sub_single _ (staticMat_symm σ p), quad_extend,
    submatrix_staticMat Subtype.val_injective, staticMat_mulVec_extend σ hp J hi c hr₀ hD v,
    hww] at h1
  have hSii : staticMat σ p i i = σ i := by simp [staticMat]
  rw [hSii] at h1
  nlinarith

end Static

section Bounds

variable {m : ℕ} {g b C₀ : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane} {i j c : Fin m} {r₀ : ℝ}

/-- (static) on `v - q e_i` (lines 846–853):
`A₀[v] = A_J[v] + q² log r₀ ≥ q² (𝔡/2 - C_A) - 2q E(v) - δ (|v|² + q²)`. -/
theorem Geom.static_lower (hG : Geom g b Z x i j c r₀) (hx : Function.Injective x) {δ : ℝ}
    (hfar : 3 * dist (x i) (x j) ≤ Real.exp (sepT g))
    (hst : ∀ v : Fin m → ℝ, ∑ l, v l = 0 →
      (∀ l, v l ≠ 0 → dist (x l) (x i) ≤ Real.exp (sepT g)) →
      -(δ * (v ⬝ᵥ v)) ≤ v ⬝ᵥ (staticMat (markAt g b Z x) x *ᵥ v))
    (v : sitesNear x (x c) r₀ → ℝ) :
    (∑ l, v l) ^ 2 * (deficit g b Z x i j / 2 - staticConst) -
        2 * (∑ l, v l) * logMoment (rescale (x ∘ Subtype.val) (x c) r₀) v
          (r₀⁻¹ • (x i - x c)) - δ * (v ⬝ᵥ v + (∑ l, v l) ^ 2) ≤
      v ⬝ᵥ staticMat (markAt g b Z x ∘ Subtype.val) (x ∘ Subtype.val) *ᵥ v +
        (∑ l, v l) ^ 2 * Real.log r₀ := by
  have hd := hG.dist_pos
  have hD : 0 < ‖x i - x c‖ := by
    rw [← dist_eq_norm]; linarith [hG.half_le]
  have hst' : ∀ w : Fin m → ℝ, ∑ l, w l = 0 →
      (∀ l, w l ≠ 0 → l ∈ sitesNear x (x c) r₀ ∨ l = i) →
      -(δ * (w ⬝ᵥ w)) ≤ w ⬝ᵥ (staticMat (markAt g b Z x) x *ᵥ w) := by
    refine fun w hw hsupp => hst w hw fun l hl => ?_
    rcases hsupp l hl with h | h
    · exact (hG.near l h).trans hfar
    · rw [h, dist_self]; exact (Real.exp_pos _).le
  have h1 := quad_static_lower (markAt g b Z x) hx _ hG.not_mem (x c) hG.r₀_pos hD hst' v
  have hlogD : Real.log ‖x i - x c‖ ≤ Real.log (3 / 2) + Real.log (dist (x i) (x j)) := by
    rw [← Real.log_mul (by norm_num) hd.ne', ← dist_eq_norm]
    exact Real.log_le_log (by linarith [hG.half_le]) (by linarith [hG.le_three_halves])
  have hcoef : deficit g b Z x i j / 2 - staticConst ≤
      2 * Real.log (cB / ‖x i - x c‖) - markAt g b Z x i + Real.log r₀ := by
    rw [Real.log_div cB_pos.ne' hD.ne', hG.mark_eq, staticConst]
    linarith [hG.log_le]
  have hq := sq_nonneg (∑ l, v l)
  have h2 := mul_le_mul_of_nonneg_left hcoef hq
  nlinarith

/-- The pair form of (static) on `l, i` (line 857): `σ_l + log r₀ ≥ 𝔡/2 - C₁` on `J`. -/
theorem Geom.diag_ge (hG : Geom g b Z x i j c r₀) (hx : Function.Injective x)
    (hT : 0 ≤ sepT g) (hfar : 3 * dist (x i) (x j) ≤ Real.exp (sepT g))
    (hpair : ∀ l k : Fin m, l ≠ k → dist (x l) (x k) ≤ Real.exp (sepT g) →
      2 * Real.log (cB / dist (x l) (x k)) - 2 * Real.exp (-(20 * sepT g)) ≤
        markAt g b Z x l + markAt g b Z x k)
    {l : Fin m} (hl : l ∈ sitesNear x (x c) r₀) :
    deficit g b Z x i j / 2 - diagConst ≤ markAt g b Z x l + Real.log r₀ := by
  have hli : l ≠ i := fun h => hG.not_mem (h ▸ hl)
  have hd := hG.dist_pos
  have hli' : 0 < dist (x l) (x i) := _root_.dist_pos.2 (hx.ne hli)
  have h1 := hpair l i hli ((hG.near l hl).trans hfar)
  have hexp : Real.exp (-(20 * sepT g)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hlog : Real.log (dist (x l) (x i)) ≤ Real.log 3 + Real.log (dist (x i) (x j)) := by
    rw [← Real.log_mul (by norm_num) hd.ne']
    exact Real.log_le_log hli' (hG.near l hl)
  rw [Real.log_div cB_pos.ne' hli'.ne', hG.mark_eq] at h1
  rw [diagConst]
  linarith [hG.log_le]

end Bounds

/-- `|J(R)| ≤ (2/c_sep + 1)² e^{2T'}` for `0 ≤ R ≤ e^{T'}` (paper, line 845). -/
theorem card_sitesNear_le {m : ℕ} {x : Fin m → Plane} {csep : ℝ} (hcsep : 0 < csep)
    (hsep : ∀ l k, l ≠ k → csep ≤ dist (x l) (x k)) (c : Plane) {R T : ℝ} (hR : 0 ≤ R)
    (hRT : R ≤ Real.exp T) (hT : 0 ≤ T) :
    ((sitesNear x c R).card : ℝ) ≤ (2 / csep + 1) ^ 2 * Real.exp (2 * T) := by
  have h := Selection.card_le_of_separated (sitesNear x c R) x c hcsep
    (fun l hl => (Finset.mem_filter.1 hl).2) fun l _ k _ hlk => hsep l k hlk
  have h1 : 1 ≤ Real.exp T := Real.one_le_exp hT
  have h2 : 2 * R / csep + 1 ≤ (2 / csep + 1) * Real.exp T := by
    have : 2 * R / csep ≤ 2 / csep * Real.exp T := by
      have e : 2 * R / csep = 2 / csep * R := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hRT (by positivity)
    nlinarith
  have h3 : (2 * R / csep + 1) ^ 2 ≤ ((2 / csep + 1) * Real.exp T) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  have h4 : ((2 / csep + 1) * Real.exp T) ^ 2 = (2 / csep + 1) ^ 2 * Real.exp (2 * T) := by
    rw [mul_pow, ← Real.exp_nat_mul]; norm_num
  linarith

section Main

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `B_ε ⪰ θ B₁ - δ` (lines 866–872), hence `tr(B_ε)₋ ≤ θ tr(B₁)₋ + δ |J|`: from the lower bound
for `A₀`, the bounds `F₁ ≥ N/2 - C q²`, `|F_ε| ≤ C ε² log(1/ε) N` of the heat-form integrals and
`E(v)² ≤ C |P|⁻² N`. -/
theorem negTrace_eps_le (σ : ι → ℝ) {p : ι → Plane} (hp : Function.Injective p) (c P : Plane)
    {r₀ KH KL 𝔡 CA θ ε δ : ℝ} (hr₀ : 0 < r₀)
    (hheat : ∀ v : ι → ℝ, HeatData (heatForm (rescale p c r₀) v) ((∑ l, v l) ^ 2)
      (besselForm (rescale p c r₀) v) KH ((∑ l, |v l|) ^ 2))
    (hlog : ∀ v : ι → ℝ, logMoment (rescale p c r₀) v P ^ 2 ≤
      KL * ‖P‖⁻¹ ^ 2 * besselForm (rescale p c r₀) v)
    (hA : ∀ v : ι → ℝ, (∑ l, v l) ^ 2 * (𝔡 / 2 - CA) -
        2 * (∑ l, v l) * logMoment (rescale p c r₀) v P - δ * (v ⬝ᵥ v + (∑ l, v l) ^ 2) ≤
      v ⬝ᵥ staticMat σ p *ᵥ v + (∑ l, v l) ^ 2 * Real.log r₀)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h𝔡 : 0 ≤ 𝔡)
    (hc1 : |CA| + 3 + (max 1 (4 * KH) + 1) / 2 ≤ Real.log ε⁻¹)
    (hc2 : KL * ‖P‖⁻¹ ^ 2 ≤
      θ / 4 - ε ^ 2 * Real.exp 1 / 2 - KH * ε ^ 2 * (Real.log (ε ^ 2)⁻¹ + 1) / 2) :
    Trace.negTrace (Trace.markMatrix σ p (Real.log (ε / r₀))) ≤
      θ * Trace.negTrace (Trace.markMatrix σ p (Real.log (1 / r₀))) + δ * Fintype.card ι := by
  refine Trace.negTrace_le_of_quadForm (Trace.markMatrix_isHermitian _ _ _)
    (Trace.markMatrix_isHermitian _ _ _) hθ.le hδ fun v => ?_
  rw [quadForm_markMatrix σ hp c hr₀ one_pos v, quadForm_markMatrix σ hp c hr₀ hε v, Real.log_one]
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun l _ => mul_self_nonneg (v l)
  have h := quad_lower (U := max 1 (4 * KH)) hθ hθ1 hε hε1 hδ hδ1 h𝔡
    (by have := le_max_left 1 (4 * KH); linarith) (hheat v).N_nonneg hvv (hA v) (hlog v)
    (hheat v).heatInt_one_ge ((hheat v).abs_heatInt_le hε hε1) hc1 hc2
  linarith

end Main

end LTSmallExp.Local.Cluster
