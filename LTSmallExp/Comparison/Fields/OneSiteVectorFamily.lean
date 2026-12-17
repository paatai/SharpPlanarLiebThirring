import LTSmallExp.Comparison.Fields.OneSiteVectorAbs

/-!
# One site: the analytic family `u(z)`, `s(z)` (paper, (O3)–(O4), lines 1226–1233)

Let `T(z)` be a holomorphic family of operators on a Hilbert space near a real point `l`, with
`1 − T(l)` coercive with constant `1/8` on `e^⊥`, `T(z) = T(l) − a(z − l)Π + D(z)` with
`‖D(z)‖ ≤ ε|z − l|`, and `T(l)ζ = ζ`, `⟨e, ζ⟩ = 1`. Then on the disk the vectors `u(z)` and the
Schur complements `s(z)` are holomorphic, `u(l) = ζ`, `s(l) = 0`, `‖u − ζ‖ ≤ 16ε|z − l|‖ζ‖`,
`s(z) = −a(z − l)τ(z)` with `|τ − 1| ≤ δ`, and `R = τ^{−1/2}` is holomorphic with
`|R − 1| ≤ 3δ/2`. An antiunitary symmetry `J` intertwining `T(z)` and `T(z̄)` passes to
`u`, `s`, `τ`, `R`.
-/

open Filter Topology Set Metric
open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.OneSiteVector

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- `‖u(T)‖ ≤ 1 + K‖T‖` when `‖N⁻¹‖ ≤ K`. -/
lemma norm_schurU_le {e : H} (he : ‖e‖ = 1) {T : H →L[ℂ] H} {K : ℝ}
    (hinv : ‖Ring.inverse (schurN e T)‖ ≤ K) : ‖schurU e T‖ ≤ 1 + K * ‖T‖ := by
  rw [schurU]
  refine (norm_add_le _ _).trans ?_
  rw [he]
  gcongr
  calc ‖Ring.inverse (schurN e T) ((1 - projE e) (T e))‖
      ≤ ‖Ring.inverse (schurN e T)‖ * ‖(1 - projE e) (T e)‖ :=
        (Ring.inverse (schurN e T)).le_opNorm _
    _ ≤ K * ‖T‖ := by
        refine mul_le_mul hinv ?_ (norm_nonneg _) ((norm_nonneg _).trans hinv)
        refine (norm_compl_le he _).trans ?_
        simpa [he] using T.le_opNorm e

/-- Cauchy estimate on the half disk. -/
lemma norm_deriv_le_of_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {f : ℂ → F} {c z : ℂ} {r B : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball c r)) (hz : z ∈ ball c (r / 2)) (f₀ : F)
    (hB : ∀ w ∈ ball c r, ‖f w - f₀‖ ≤ B) : ‖deriv f z‖ ≤ B / (r / 2) := by
  rw [← deriv_sub_const f₀]
  have hsub : closedBall z (r / 2) ⊆ ball c r := by
    intro w hw
    rw [mem_closedBall] at hw
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle w z c]
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
    ((hf.sub_const f₀).diffContOnCl_ball hsub) fun w hw => hB w ?_
  exact hsub (sphere_subset_closedBall hw)

/-- Hypotheses on an operator family near a real point `l`. -/
structure FamHyp (e : H) (T : ℂ → H →L[ℂ] H) (l r a ε M : ℝ) (ζ : H) : Prop where
  he : ‖e‖ = 1
  hr : 0 < r
  ha : 0 < a
  hε : 0 ≤ ε
  diff : DifferentiableOn ℂ T (ball (l : ℂ) r)
  norm_le : ∀ z ∈ ball (l : ℂ) r, ‖T z‖ ≤ M
  coer : ∀ f, ⟪e, f⟫_ℂ = 0 → 1 / 8 * ‖f‖ ^ 2 ≤ RCLike.re ⟪f, (1 - T l) f⟫_ℂ
  defect : ∀ z ∈ ball (l : ℂ) r, ‖T z - T l + ((a : ℂ) * (z - l)) • projE e‖ ≤ ε * ‖z - l‖
  small : ε * r ≤ 1 / 16
  eig : T l ζ = ζ
  mean : ⟪e, ζ⟫_ℂ = 1

/-- `τ(z) = −(s(z) − s(l))/(a(z − l))`. -/
def tauF (e : H) (T : ℂ → H →L[ℂ] H) (l a : ℝ) (z : ℂ) : ℂ :=
  -(dslope (fun w => schurS e (T w)) (l : ℂ) z) / a

/-- `R(z) = τ(z)^{−1/2}`. -/
def normF (e : H) (T : ℂ → H →L[ℂ] H) (l a : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-Complex.log (tauF e T l a z) / 2)

namespace FamHyp

variable {e : H} {T : ℂ → H →L[ℂ] H} {l r a ε M : ℝ} {ζ : H}

lemma norm_sub_lt {z : ℂ} (hz : z ∈ ball (l : ℂ) r) : ‖z - l‖ < r := by
  rwa [mem_ball, dist_eq_norm] at hz

omit [CompleteSpace H] in
lemma M_nonneg (F : FamHyp e T l r a ε M ζ) : 0 ≤ M :=
  (norm_nonneg _).trans (F.norm_le l (mem_ball_self F.hr))

lemma conj_mem {z : ℂ} (hz : z ∈ ball (l : ℂ) r) : conj z ∈ ball (l : ℂ) r := by
  rw [mem_ball, dist_eq_norm] at hz ⊢
  rwa [← Complex.conj_ofReal, ← map_sub, Complex.norm_conj]

omit [CompleteSpace H] in
/-- Coercivity at `z`: constant `1/16` on `e^⊥`. -/
lemma coer_z (F : FamHyp e T l r a ε M ζ) {z : ℂ} (hz : z ∈ ball (l : ℂ) r) (f : H)
    (hf : ⟪e, f⟫_ℂ = 0) : 1 / 16 * ‖f‖ ^ 2 ≤ RCLike.re ⟪f, (1 - T z) f⟫_ℂ := by
  set D := T z - T l + ((a : ℂ) * (z - l)) • projE e with hD
  have hDf : (1 - T z) f = (1 - T l) f - D f := by
    simp only [hD, sub_apply, add_apply, smul_apply, projE_apply, hf, zero_smul, smul_zero,
      add_zero, one_apply_eq_self]
    abel
  have hDn : ‖D‖ ≤ 1 / 16 := by
    have h1 := F.defect z hz
    have h2 := mul_le_mul_of_nonneg_left (norm_sub_lt hz).le F.hε
    linarith [F.small]
  have h3 : RCLike.re ⟪f, D f⟫_ℂ ≤ 1 / 16 * ‖f‖ ^ 2 := by
    calc RCLike.re ⟪f, D f⟫_ℂ ≤ ‖⟪f, D f⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖f‖ * ‖D f‖ := norm_inner_le_norm _ _
      _ ≤ ‖f‖ * (‖D‖ * ‖f‖) := by gcongr; exact D.le_opNorm f
      _ ≤ 1 / 16 * ‖f‖ ^ 2 := by nlinarith [norm_nonneg f, norm_nonneg D]
  rw [hDf, inner_sub_right, map_sub]
  have := F.coer f hf
  linarith

lemma unit (F : FamHyp e T l r a ε M ζ) {z : ℂ} (hz : z ∈ ball (l : ℂ) r) :
    IsUnit (schurN e (T z)) ∧ ‖Ring.inverse (schurN e (T z))‖ ≤ 16 := by
  obtain ⟨h1, h2⟩ := schurN_isUnit F.he (c := 1 / 16) (by norm_num) (by norm_num) (F.coer_z hz)
  exact ⟨h1, by simpa using h2⟩

lemma schurU_l (F : FamHyp e T l r a ε M ζ) : schurU e (T l) = ζ := by
  refine (eq_schurU F.he (F.unit (mem_ball_self F.hr)).1 F.mean (c := 0) ?_).symm
  simp only [sub_apply, one_apply_eq_self, F.eig, sub_self, zero_smul]

lemma schurS_l (F : FamHyp e T l r a ε M ζ) : schurS e (T l) = 0 := by
  rw [schurS, F.schurU_l]
  simp only [sub_apply, one_apply_eq_self, F.eig, sub_self, inner_zero_right]

lemma norm_ζ_le (F : FamHyp e T l r a ε M ζ) : ‖ζ‖ ≤ 1 + 16 * M := by
  rw [← F.schurU_l]
  refine (norm_schurU_le F.he (F.unit (mem_ball_self F.hr)).2).trans ?_
  have := F.norm_le l (mem_ball_self F.hr)
  linarith

lemma norm_u_sub_le (F : FamHyp e T l r a ε M ζ) {z : ℂ} (hz : z ∈ ball (l : ℂ) r) :
    ‖schurU e (T z) - ζ‖ ≤ 16 * ε * ‖z - l‖ * ‖ζ‖ := by
  have h := norm_schurU_sub_le F.he (F.unit hz).1 (c := 1 / 16)
    (by simpa using (F.unit hz).2) F.mean F.eig ((a : ℂ) * (z - l))
  have h2 := F.defect z hz
  calc ‖schurU e (T z) - ζ‖ ≤ (1 / 16)⁻¹ * ‖T z - T l + ((a : ℂ) * (z - l)) • projE e‖ * ‖ζ‖ :=
        h
    _ ≤ (1 / 16)⁻¹ * (ε * ‖z - l‖) * ‖ζ‖ := by gcongr
    _ = 16 * ε * ‖z - l‖ * ‖ζ‖ := by ring

lemma norm_u_le (F : FamHyp e T l r a ε M ζ) {z : ℂ} (hz : z ∈ ball (l : ℂ) r) :
    ‖schurU e (T z)‖ ≤ 2 * (1 + 16 * M) := by
  have h1 := F.norm_u_sub_le hz
  have h2 := mul_le_mul_of_nonneg_left (norm_sub_lt hz).le F.hε
  have h3 := F.norm_ζ_le
  have h4 : 16 * ε * ‖z - l‖ ≤ 1 := by linarith [F.small]
  have h5 : ‖schurU e (T z)‖ ≤ ‖ζ‖ + ‖schurU e (T z) - ζ‖ := norm_le_insert' _ _
  nlinarith [norm_nonneg ζ, norm_nonneg (z - l), F.hε]

/-- The constant of the Schur complement: `|s(z) + a(z − l)| ≤ Ks |z − l|`. -/
def Ks (ε M : ℝ) : ℝ := ε * (1 + 16 * M) * (16 * M + 18)

lemma norm_s_add_le (F : FamHyp e T l r a ε M ζ) {z : ℂ} (hz : z ∈ ball (l : ℂ) r) :
    ‖schurS e (T z) + (a : ℂ) * (z - l)‖ ≤ Ks ε M * ‖z - l‖ := by
  have h := norm_schurS_add_le F.he (F.unit hz).1 F.eig ((a : ℂ) * (z - l))
  have h1 := F.norm_u_sub_le hz
  have h2 := F.defect z hz
  have h3 := F.norm_u_le hz
  have h4 := F.norm_ζ_le
  have hM := F.M_nonneg
  have hT1 : ‖T l - 1‖ ≤ M + 1 := by
    refine (norm_sub_le _ _).trans ?_
    have := F.norm_le l (mem_ball_self F.hr)
    have h1' : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith
  have hd := norm_nonneg (z - l)
  have hε := F.hε
  calc ‖schurS e (T z) + (a : ℂ) * (z - l)‖
      ≤ ‖T l - 1‖ * ‖schurU e (T z) - ζ‖ +
        ‖T z - T l + ((a : ℂ) * (z - l)) • projE e‖ * ‖schurU e (T z)‖ := h
    _ ≤ (M + 1) * (16 * ε * ‖z - l‖ * (1 + 16 * M)) +
        (ε * ‖z - l‖) * (2 * (1 + 16 * M)) := by
        gcongr
        · exact h1.trans (by gcongr)
    _ = Ks ε M * ‖z - l‖ := by rw [Ks]; ring

lemma differentiableOn_schurS (F : FamHyp e T l r a ε M ζ) :
    DifferentiableOn ℂ (fun w => schurS e (T w)) (ball (l : ℂ) r) := fun _ hz =>
  (differentiableAt_schur (F.diff.differentiableAt (isOpen_ball.mem_nhds hz))
    (F.unit hz).1).2.differentiableWithinAt

lemma differentiableOn_schurU (F : FamHyp e T l r a ε M ζ) :
    DifferentiableOn ℂ (fun w => schurU e (T w)) (ball (l : ℂ) r) := fun _ hz =>
  (differentiableAt_schur (F.diff.differentiableAt (isOpen_ball.mem_nhds hz))
    (F.unit hz).1).1.differentiableWithinAt

lemma differentiableOn_tau (F : FamHyp e T l r a ε M ζ) :
    DifferentiableOn ℂ (tauF e T l a) (ball (l : ℂ) r) := by
  have h := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self F.hr))).2
    F.differentiableOn_schurS
  exact (h.neg).div_const _

lemma tau_sub_one (F : FamHyp e T l r a ε M ζ) {z : ℂ} (hz : z ≠ l) :
    tauF e T l a z - 1 = -(schurS e (T z) + (a : ℂ) * (z - l)) / ((a : ℂ) * (z - l)) := by
  have hzl : z - l ≠ 0 := sub_ne_zero.2 hz
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast F.ha.ne'
  rw [tauF, dslope_of_ne _ hz, slope_def_field, F.schurS_l, sub_zero]
  field_simp
  ring

lemma norm_tau_sub_le (F : FamHyp e T l r a ε M ζ) {z : ℂ} (hz : z ∈ ball (l : ℂ) r) :
    ‖tauF e T l a z - 1‖ ≤ Ks ε M / a := by
  have hbound : ∀ w ∈ ball (l : ℂ) r, w ≠ l → ‖tauF e T l a w - 1‖ ≤ Ks ε M / a := by
    intro w hw hwl
    have hzl : 0 < ‖w - l‖ := norm_pos_iff.2 (sub_ne_zero.2 hwl)
    rw [F.tau_sub_one hwl, norm_div, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg F.ha.le, div_le_div_iff₀ (mul_pos F.ha hzl) F.ha]
    have := F.norm_s_add_le hw
    nlinarith [F.ha]
  by_cases hzl : z = l
  · subst hzl
    have hc : ContinuousAt (fun w => ‖tauF e T l a w - 1‖) l :=
      ((F.differentiableOn_tau.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt.sub
        continuousAt_const).norm
    have ht : Tendsto (fun w => ‖tauF e T l a w - 1‖) (𝓝[≠] (l : ℂ))
        (𝓝 ‖tauF e T l a l - 1‖) := hc.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz)]
      with w hw1 hw2
    exact hbound w hw2 hw1
  · exact hbound z hz hzl

variable (hδ : Ks ε M / a ≤ 1 / 2)
include hδ

lemma tau_re_pos (F : FamHyp e T l r a ε M ζ) {z : ℂ} (hz : z ∈ ball (l : ℂ) r) :
    1 / 2 ≤ (tauF e T l a z).re := by
  have h := F.norm_tau_sub_le hz
  have h2 := Complex.abs_re_le_norm (tauF e T l a z - 1)
  rw [Complex.sub_re, Complex.one_re] at h2
  linarith [(abs_le.1 (h2.trans (h.trans hδ))).1]

lemma tau_ne_zero (F : FamHyp e T l r a ε M ζ) {z : ℂ} (hz : z ∈ ball (l : ℂ) r) :
    tauF e T l a z ≠ 0 := fun h => by
  have := F.tau_re_pos hδ hz
  rw [h, Complex.zero_re] at this; linarith

lemma normF_sq_mul (F : FamHyp e T l r a ε M ζ) {z : ℂ} (hz : z ∈ ball (l : ℂ) r) :
    normF e T l a z ^ 2 * tauF e T l a z = 1 := by
  rw [normF, sq, ← Complex.exp_add, show -Complex.log (tauF e T l a z) / 2 +
    -Complex.log (tauF e T l a z) / 2 = -Complex.log (tauF e T l a z) by ring,
    Complex.exp_neg, Complex.exp_log (F.tau_ne_zero hδ hz), inv_mul_cancel₀ (F.tau_ne_zero hδ hz)]

lemma norm_normF_sub_le (F : FamHyp e T l r a ε M ζ) {z : ℂ} (hz : z ∈ ball (l : ℂ) r) :
    ‖normF e T l a z - 1‖ ≤ 3 / 2 * (Ks ε M / a) := by
  have h := F.norm_tau_sub_le hz
  have hlog : ‖Complex.log (tauF e T l a z)‖ ≤ 3 / 2 * (Ks ε M / a) := by
    have := Complex.norm_log_one_add_half_le_self (h.trans hδ)
    rw [add_sub_cancel] at this
    exact this.trans (by gcongr)
  have hw : ‖-Complex.log (tauF e T l a z) / 2‖ ≤ 3 / 4 * (Ks ε M / a) := by
    rw [norm_div, norm_neg, Complex.norm_two]; linarith
  have hw1 : ‖-Complex.log (tauF e T l a z) / 2‖ ≤ 1 := by linarith
  calc ‖normF e T l a z - 1‖ ≤ 2 * ‖-Complex.log (tauF e T l a z) / 2‖ :=
        Complex.norm_exp_sub_one_le hw1
    _ ≤ 3 / 2 * (Ks ε M / a) := by linarith

lemma differentiableOn_normF (F : FamHyp e T l r a ε M ζ) :
    DifferentiableOn ℂ (normF e T l a) (ball (l : ℂ) r) := by
  intro z hz
  have hτ := F.differentiableOn_tau.differentiableAt (isOpen_ball.mem_nhds hz)
  have hslit : tauF e T l a z ∈ Complex.slitPlane :=
    Or.inl (lt_of_lt_of_le (by norm_num) (F.tau_re_pos hδ hz))
  exact (((hτ.clog hslit).neg.div_const 2).cexp).differentiableWithinAt

omit hδ in
/-- Differentiating `(T(z) − 1)u(z) = s(z)e`. -/
lemma deriv_spec (F : FamHyp e T l r a ε M ζ) {z : ℂ} (hz : z ∈ ball (l : ℂ) r)
    {T' : H →L[ℂ] H} (hT : HasDerivAt T T' z) :
    T' (schurU e (T z)) + (T z - 1) (deriv (fun w => schurU e (T w)) z) =
      deriv (fun w => schurS e (T w)) z • e := by
  have hU := (F.differentiableOn_schurU.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hS := (F.differentiableOn_schurS.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have h1 := (hT.sub_const 1).clm_apply hU
  have h2 := hS.smul_const e
  have heq : (fun w => schurS e (T w) • e) =ᶠ[𝓝 z] fun w => (T w - 1) (schurU e (T w)) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (schurU_spec F.he (F.unit hw).1).symm
  exact h1.unique (h2.congr_of_eventuallyEq heq.symm)

/-- The symmetry `J` passes to `u`, `s`, `τ` and `R`. -/
lemma conj_family (F : FamHyp e T l r a ε M ζ) (J : H → H)
    (hJadd : ∀ x y, J (x + y) = J x + J y) (hJsmul : ∀ (c : ℂ) x, J (c • x) = conj c • J x)
    (hJinner : ∀ x y, ⟪J x, J y⟫_ℂ = conj ⟪x, y⟫_ℂ) (hJe : J e = e)
    (hJT : ∀ z ∈ ball (l : ℂ) r, ∀ x, J (T z x) = T (conj z) (J x)) {z : ℂ}
    (hz : z ∈ ball (l : ℂ) r) :
    schurU e (T (conj z)) = J (schurU e (T z)) ∧
      schurS e (T (conj z)) = conj (schurS e (T z)) ∧
      tauF e T l a (conj z) = conj (tauF e T l a z) ∧
      normF e T l a (conj z) = conj (normF e T l a z) := by
  have hsym : ∀ w ∈ ball (l : ℂ) r, schurU e (T (conj w)) = J (schurU e (T w)) ∧
      schurS e (T (conj w)) = conj (schurS e (T w)) := fun w hw =>
    schurU_conj F.he J hJadd hJsmul hJinner hJe (hJT w hw) (F.unit hw).1
      (F.unit (conj_mem hw)).1
  obtain ⟨h1, h2⟩ := hsym z hz
  have hdsl : dslope (fun w => schurS e (T w)) (l : ℂ) (conj z) =
      conj (dslope (fun w => schurS e (T w)) (l : ℂ) z) := by
    by_cases hzl : z = l
    · subst hzl
      rw [Complex.conj_ofReal, dslope_same]
      set s := fun w => schurS e (T w)
      have hs := (F.differentiableOn_schurS.differentiableAt
        (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hc := hs.conj_conj
      rw [Complex.conj_ofReal] at hc
      have heq : (conj ∘ s ∘ conj) =ᶠ[𝓝 (l : ℂ)] s := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        simp only [Function.comp, s, (hsym w hw).2, Complex.conj_conj]
      exact (hs.unique (hc.congr_of_eventuallyEq heq.symm))
    · have hzl' : conj z ≠ (l : ℂ) := by
        intro h; apply hzl
        rw [← Complex.conj_conj z, h, Complex.conj_ofReal]
      rw [dslope_of_ne _ hzl', dslope_of_ne _ hzl, slope_def_field, slope_def_field, h2,
        F.schurS_l, map_div₀, map_sub, map_sub, Complex.conj_ofReal, map_zero]
  have htau : tauF e T l a (conj z) = conj (tauF e T l a z) := by
    rw [tauF, tauF, hdsl, map_div₀, map_neg, Complex.conj_ofReal]
  refine ⟨h1, h2, htau, ?_⟩
  have harg : (tauF e T l a z).arg ≠ Real.pi := by
    rw [Ne, Complex.arg_eq_pi_iff]
    intro h; linarith [F.tau_re_pos hδ hz, h.1]
  rw [normF, normF, htau, Complex.log_conj _ harg, ← Complex.exp_conj, map_div₀, map_neg,
    show conj (2 : ℂ) = 2 from Complex.conj_ofNat 2]

end FamHyp

end LTSmallExp.Comparison.OneSiteVector
