import LTFixedRank.Tree.Split.ChildFields.Geometry
import LTFixedRank.Tree.Split.FastResolvent

/-!
# The inputs of the boosted fast resolvent

Paper, Section 6.3. `FastInputs` collects the hypotheses of `fastRes_structured` (completed charge
vectors `ζ_f`, neutral coercivity, charge gap `κ`, off-diagonal sizes `η`, `θ`), and
`FastInputs.fastRes` is its conclusion. `fast_inputs`: at a wide node, for `b₀ ≥ 768 q + 10`, the
fast blocks `A_{ff'}(t)` with the boosts `b₀ L m_ff` satisfy them, eventually, with

* `ζ_f = ζ_f(t)` the completion, `‖ζ_f - w_f‖ ≤ δ₀`,
* `κ = γ b₀ L / 2`: `m_ff f_f(t) ≤ 5 m_ff L` from the slope `f_f' = 1 + o(1)`, `f_f(log p_f) = 0`
  and `log p_f ≥ log H_1 - (3/2) L` (`l_f ≤ 1`),
* `η = 12 γ L`, `θ = 48 γ L`: `(mixed)` and `K(e^t D_{ff'}) ≤ 3L` (`d_{ff'} ≥ 0`),

at every `t` of the parent window with `log H_{|G|} - 1 ≤ t ≤ log H_1 + 2L` (which contains the
child window). `fast_unit`: `1 - boostOp` is invertible there, with `‖(1 - boostOp)⁻¹‖ ≤ M`,
`M = (42 |F| + 1) / κ`.
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

section Inputs

variable {q : ℕ}

/-- The hypotheses of `fastRes_structured`. -/
structure FastInputs (a : Fin q → Fin q → L2 →L[ℝ] L2) (w : Fin q → L2) (β : Fin q → ℝ)
    (Fs : Finset (Fin q)) (ζ : Fin q → L2) (κ θ η δ₀ : ℝ) : Prop where
  symm : ∀ f g (x y : L2), ⟪a f g x, y⟫_ℝ = ⟪x, a g f y⟫_ℝ
  norm_w : ∀ f ∈ Fs, ‖w f‖ = 1
  coer : ∀ f ∈ Fs, ∀ x : L2, ⟪w f, x⟫_ℝ = 0 → (1 / 2) * ‖x‖ ^ 2 ≤ ⟪x - a f f x, x⟫_ℝ
  zeta : ∀ f ∈ Fs, neutralProj (w f) (ζ f) = ζ f - w f ∧
    neutralProj (w f) (ζ f - a f f (ζ f)) = 0
  charge : ∀ f ∈ Fs, ⟪ζ f, ζ f - a f f (ζ f)⟫_ℝ - β f ≤ -κ
  zeta_close : ∀ f ∈ Fs, ‖ζ f - w f‖ ≤ δ₀
  off : ∀ f ∈ Fs, ∀ g ∈ Fs, f ≠ g → ‖a f g‖ ≤ η
  cc : ∀ f ∈ Fs, ∀ g ∈ Fs, f ≠ g → |⟪ζ f, a f g (ζ g)⟫_ℝ| ≤ θ
  κ_pos : 0 < κ
  κ_le : κ ≤ 1
  δ₀_le : δ₀ ≤ 1
  θ_nonneg : 0 ≤ θ
  η_nonneg : 0 ≤ η
  θ_le : 8 * Fs.card * θ ≤ κ
  η_le : 8 * Fs.card * η ≤ 1
  η_sq_le : 16 * Fs.card ^ 2 * η ^ 2 ≤ κ

namespace FastInputs

variable {a : Fin q → Fin q → L2 →L[ℝ] L2} {w : Fin q → L2} {β : Fin q → ℝ}
  {Fs : Finset (Fin q)} {ζ : Fin q → L2} {κ θ η δ₀ : ℝ}

/-- `fastRes_structured` under `FastInputs`. -/
theorem fastRes (h : FastInputs a w β Fs ζ κ θ η δ₀) :
    IsUnit (fastX a w β Fs) ∧ ‖Ring.inverse (fastX a w β Fs)‖ ≤ (42 * Fs.card + 1) / κ ∧
    ∀ u v : SiteSpace q, (∀ i ∉ Fs, u i = 0) → (∀ i ∉ Fs, v i = 0) →
      |⟪u, Ring.inverse (fastX a w β Fs) v⟫_ℝ| ≤
        (5 * Fs.card / κ) * (chargeNorm w Fs u + (δ₀ + 6 * Fs.card * η) * neutralNorm w Fs u) *
          (chargeNorm w Fs v + (δ₀ + 6 * Fs.card * η) * neutralNorm w Fs v) +
        3 * Fs.card * neutralNorm w Fs u * neutralNorm w Fs v :=
  fastRes_structured h.symm h.norm_w h.coer ζ h.zeta h.charge h.zeta_close h.off h.cc h.κ_pos
    h.κ_le h.δ₀_le h.θ_nonneg h.η_nonneg h.θ_le h.η_le h.η_sq_le

end FastInputs

theorem one_sub_boostOp_eq (A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)) (w : Fin q → L2)
    (β : Fin q → ℝ) (Fs : Finset (Fin q)) (t : ℝ) :
    1 - boostOp A w β Fs t = fastX (fun i k => A i k t) w β Fs := rfl

end Inputs

namespace FastInputsAux

/-- Neutral coercivity from `‖Q A‖ ≤ 1/2`. -/
theorem coer_of_neutral {w : L2} {A : L2 →L[ℝ] L2} (h : ‖neutralProj w ∘L A‖ ≤ 1 / 2) (x : L2)
    (hx : ⟪w, x⟫_ℝ = 0) : (1 / 2) * ‖x‖ ^ 2 ≤ ⟪x - A x, x⟫_ℝ := by
  have e : ⟪A x, x⟫_ℝ = ⟪(neutralProj w ∘L A) x, x⟫_ℝ := by
    rw [ContinuousLinearMap.comp_apply, CompFAux.neutralProj_apply', inner_sub_left,
      real_inner_smul_left, hx, mul_zero, sub_zero]
  have h1 : ⟪(neutralProj w ∘L A) x, x⟫_ℝ ≤ ‖neutralProj w ∘L A‖ * ‖x‖ ^ 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    have := (neutralProj w ∘L A).le_opNorm x
    nlinarith [norm_nonneg x]
  have h2 : ‖neutralProj w ∘L A‖ * ‖x‖ ^ 2 ≤ 1 / 2 * ‖x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right h (sq_nonneg _)
  rw [inner_sub_left, real_inner_self_eq_norm_sq, e]
  linarith

/-- A function with slope in `[3/4, 5/4]` on `[a, b]` vanishing at `s` is at most
`(5/4) (t - s)₊` there. -/
theorem le_of_deriv_near_one {g : ℝ → ℝ} {a b s t : ℝ} (hs : s ∈ Set.Icc a b)
    (ht : t ∈ Set.Icc a b) (hd : ∀ u ∈ Set.Icc a b, |deriv g u - 1| ≤ 1 / 4) (hg : g s = 0) :
    g t ≤ 5 / 4 * max 0 (t - s) := by
  have hdiff : ∀ u ∈ Set.Icc a b, DifferentiableAt ℝ g u := fun u hu => by
    by_contra h
    have := hd u hu
    rw [deriv_zero_of_not_differentiableAt h] at this
    norm_num at this
  have hder : ∀ c : ℝ, ∀ u ∈ Set.Icc a b,
      HasDerivAt (fun v => g v - c * v) (deriv g u - c * 1) u := fun c u hu =>
    (hdiff u hu).hasDerivAt.sub ((hasDerivAt_id u).const_mul c)
  rcases le_total s t with hst | hts
  · have hsub : Set.Icc s t ⊆ Set.Icc a b := Set.Icc_subset_Icc hs.1 ht.2
    have hanti : AntitoneOn (fun v => g v - 5 / 4 * v) (Set.Icc s t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc s t)
      · exact fun u hu => (hder _ u (hsub hu)).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        exact (hder _ u (hsub (Set.Ioo_subset_Icc_self hu))).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu' := hsub (Set.Ioo_subset_Icc_self hu)
        rw [(hder _ u hu').deriv]
        have := hd u hu'
        rw [abs_le] at this
        linarith
    have := hanti ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
    simp only [hg] at this
    rw [max_eq_right (by linarith)]
    linarith
  · have hsub : Set.Icc t s ⊆ Set.Icc a b := Set.Icc_subset_Icc ht.1 hs.2
    have hmono : MonotoneOn (fun v => g v - 3 / 4 * v) (Set.Icc t s) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc t s)
      · exact fun u hu => (hder _ u (hsub hu)).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        exact (hder _ u (hsub (Set.Ioo_subset_Icc_self hu))).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu' := hsub (Set.Ioo_subset_Icc_self hu)
        rw [(hder _ u hu').deriv]
        have := hd u hu'
        rw [abs_le] at this
        linarith
    have := hmono ⟨le_rfl, hts⟩ ⟨hts, le_rfl⟩ hts
    simp only [hg] at this
    have : 0 ≤ 5 / 4 * max 0 (t - s) := by positivity
    linarith

theorem norm_rankOneOp_le (v u : L2) : ‖rankOneOp v u‖ ≤ ‖u‖ * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  change ‖⟪u, x⟫_ℝ • v‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  have := abs_real_inner_le_norm u x
  nlinarith [norm_nonneg v, norm_nonneg x]

end FastInputsAux

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

namespace WideEq

variable {P : TreeNode C} (E : WideEq P)

/-- The normalized ranks lie in `[0, 1]`. -/
theorem x_mem (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop) (a : Fin P.sites.card) :
    0 ≤ E.x a ∧ E.x a ≤ 1 := by
  have hne := P.hyp.nonempty
  have hN : 0 < P.sites.card := Finset.card_pos.2 hne
  set a0 : Fin P.sites.card := ⟨0, hN⟩
  set a1 : Fin P.sites.card := ⟨P.sites.card - 1, by omega⟩
  have hpos : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < P.width n := hL.eventually_gt_atTop 0
  have hx0 : E.x a0 = 0 := by
    refine tendsto_nhds_unique (E.tendsto_x a0) (tendsto_const_nhds.congr' ?_)
    filter_upwards with n
    simp [TreeNode.nx, a0]
  have hx1 : E.x a1 = 1 := by
    refine tendsto_nhds_unique (E.tendsto_x a1) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hpos] with n hn
    have : (a1 : ℕ) + 1 = P.sites.card := by simp [a1]; omega
    simp only [TreeNode.nx, this]
    exact (div_self hn.ne').symm
  constructor
  · rw [← hx0]; exact E.mono (Fin.mk_le_of_le_val (Nat.zero_le _))
  · rw [← hx1]
    exact E.mono (Fin.le_iff_val_le_val.2 (by simp only [a1]; have := a.isLt; omega))

/-- The normalized separate roots lie in `[0, 1]`. -/
theorem l_mem (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop) (a : Fin P.sites.card) :
    0 ≤ E.l a ∧ E.l a ≤ 1 := by
  obtain ⟨σ, hσ⟩ := E.perm
  have := hσ (σ.symm a)
  rw [Equiv.apply_symm_apply] at this
  rw [this]
  exact E.x_mem hL _

theorem d_nonneg (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop) (a b : Fin P.sites.card) :
    0 ≤ E.d a b := by
  by_cases hab : a = b
  · subst hab
    have : E.d a a = 0 :=
      tendsto_nhds_unique (E.tendsto_d a a) (tendsto_const_nhds.congr fun n => by
        simp [TreeNode.nd])
    rw [this]
  · exact (E.l_mem hL a).1.trans ((le_max_left _ _).trans (E.d_ge a b hab))

end WideEq

namespace ChildData

open TreeNode FastInputsAux

variable (P : TreeNode C) (E : WideEq P) (y : ℝ)

theorem sitesWhere_subset (p : Fin P.sites.card → Prop) [DecidablePred p] :
    P.sitesWhere p ⊆ P.sites := by
  intro i hi
  simp only [TreeNode.sitesWhere, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and] at hi
  obtain ⟨a, -, rfl⟩ := hi
  exact Finset.orderEmbOfFin_mem _ rfl a

theorem exists_site_of_mem_sitesWhere {p : Fin P.sites.card → Prop} [DecidablePred p]
    {f : Fin F.q} (hf : f ∈ P.sitesWhere p) : ∃ a, P.site a = f := by
  simp only [TreeNode.sitesWhere, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and] at hf
  obtain ⟨a, -, rfl⟩ := hf
  exact ⟨a, rfl⟩

variable {P}

set_option maxHeartbeats 1000000 in
/-- **The fast inputs.** For `b₀ ≥ 768 q + 10` and `0 < δ₀ ≤ 1`, eventually, at every `t` of the
parent window with `log H_{|G|} - 1 ≤ t ≤ log H_1 + 2L`, the fast blocks with the boosts
`b₀ L m_ff` satisfy the hypotheses of `fastRes_structured` with the completions `ζ_f(t)`,
`κ = γ b₀ L / 2`, `θ = 48 γ L`, `η = 12 γ L`. -/
theorem fast_inputs (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop) {b₀ δ₀ : ℝ}
    (hb₀ : 768 * (F.q : ℝ) + 10 ≤ b₀) (hδ₀ : 0 < δ₀) (hδ₁ : δ₀ ≤ 1) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n),
      Real.log (P.root n P.sites.card) - 1 ≤ t → t ≤ Real.log (P.root n 1) + 2 * P.width n →
      FastInputs (fun f g => P.hyp.A n f g t) (P.hyp.w n) (boost P b₀ n) (fastSites P E y)
        (fun f => P.zeta n f t) (T.γ n * b₀ * P.width n / 2) (48 * (T.γ n * P.width n))
        (12 * (T.γ n * P.width n)) δ₀ := by
  set Fs := fastSites P E y with hFsdef
  have hFs : Fs ⊆ P.sites := sitesWhere_subset P _
  have hcard : 1 ≤ P.sites.card := Finset.card_pos.2 P.hyp.nonempty
  have hq0 : (0 : ℝ) ≤ F.q := Nat.cast_nonneg _
  have hNq : (Fs.card : ℝ) ≤ F.q := by
    have := Finset.card_le_univ Fs
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hN0 : (0 : ℝ) ≤ Fs.card := Nat.cast_nonneg _
  have hb0 : 0 < b₀ := by linarith
  -- the eventual facts
  set c₀ : ℝ := min (min (1 / (96 * F.q + 1)) (b₀ / (4608 * F.q ^ 2 + 1))) (2 / b₀) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  have hmass : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ f ∈ P.sites,
      2 * Real.pi * T.γ n ≤ P.hyp.μ n f ∧ P.hyp.μ n f ≤ 6 * Real.pi * T.γ n := by
    rw [Filter.eventually_all_finset]
    intro f hf
    filter_upwards [isO1_iff.1 (P.hyp.mass f hf) (1 / 2) (by norm_num)] with n hn
    have hg : 0 < 4 * Real.pi * T.γ n := by have := T.γ_pos n; positivity
    rw [abs_lt] at hn
    have h1 : 1 / 2 < P.hyp.μ n f / (4 * Real.pi * T.γ n) := by linarith
    have h2 : P.hyp.μ n f / (4 * Real.pi * T.γ n) < 3 / 2 := by linarith
    rw [lt_div_iff₀ hg] at h1
    rw [div_lt_iff₀ hg] at h2
    constructor <;> linarith
  have hnl : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ a, P.nl n a < 3 / 2 := by
    rw [Filter.eventually_all]
    intro a
    exact (E.tendsto_l a).eventually (gt_mem_nhds (by linarith [(E.l_mem hL a).2]))
  have hnd : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ a b, -1 / 4 < P.nd n a b := by
    rw [Filter.eventually_all]
    intro a
    rw [Filter.eventually_all]
    intro b
    exact (E.tendsto_d a b).eventually (lt_mem_nhds (by linarith [E.d_nonneg hL a b]))
  obtain ⟨K, hK⟩ := P.compF_deriv P.sites subset_rfl
  filter_upwards [hmass, hnl, hnd, hK (1 / 4) (by norm_num), P.compF_sep, P.hyp.sep_window,
    P.hyp.sep_pos, P.hyp.root_pos, P.hyp.neutral (min (δ₀ / 2) (1 / 4)) (by positivity),
    P.hyp.mixed 1 one_pos, (isO1_iff.1 (ChildGeom.isO1_gamma_width hL) c₀ hc₀0), hL.eventually_gt_atTop 2]
    with n hmass hnl hnd hK hsep hsepw hsepp hpos hneu hmix hΓ hW
    t ht ht1 ht2
  have hγ := T.γ_pos n
  set L := P.width n with hLdef
  set Γ := T.γ n * L with hΓdef
  have hL0 : 0 < L := by linarith
  have hΓ0 : 0 < Γ := mul_pos hγ hL0
  replace hΓ : Γ ≤ c₀ := (le_abs_self _).trans hΓ.le
  have hc1 : Γ ≤ 1 / (96 * F.q + 1) := hΓ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hc2 : Γ ≤ b₀ / (4608 * F.q ^ 2 + 1) :=
    hΓ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc3 : Γ ≤ 2 / b₀ := hΓ.trans (min_le_right _ _)
  have h1 := hpos 1 le_rfl hcard
  have hc' := hpos P.sites.card hcard le_rfl
  have hWe : L = Real.log (P.root n 1) - Real.log (P.root n P.sites.card) :=
    Real.log_div h1.ne' hc'.ne'
  -- one-site facts
  have hQA : ∀ f ∈ Fs, ‖neutralProj (P.hyp.w n f) ∘L P.hyp.A n f f t‖ ≤ min (δ₀ / 2) (1 / 4) :=
    fun f hf => hneu t ht f (hFs hf)
  have hQA4 : ∀ f ∈ Fs, ‖neutralProj (P.hyp.w n f) ∘L P.hyp.A n f f t‖ ≤ 1 / 4 :=
    fun f hf => (hQA f hf).trans (min_le_right _ _)
  have hX : ∀ f ∈ Fs, ‖neutralProj (P.hyp.w n f) ∘L P.hyp.A n f f t ∘L
      neutralProj (P.hyp.w n f)‖ ≤ 1 / 2 := fun f hf => by
    rw [← ContinuousLinearMap.comp_assoc]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have := CompFAux.norm_neutralProj_le' (P.hyp.norm_w n f)
    nlinarith [norm_nonneg (neutralProj (P.hyp.w n f) ∘L P.hyp.A n f f t), hQA4 f hf]
  have hunit : ∀ f ∈ Fs, IsUnit (neutralOp (P.hyp.w n f) (P.hyp.A n f f t)) := fun f hf => by
    rw [CompFAux.neutralOp_eq' (P.hyp.norm_w n f)]
    exact (Units.oneSub _ (by linarith [hX f hf])).isUnit
  have hζn : ∀ f ∈ Fs, ‖P.zeta n f t‖ ≤ 2 := fun f hf => by
    have := norm_zeta_le (P := P) (n := n) (i := f) (t := t) (hX f hf)
    linarith [hQA4 f hf]
  -- the off-diagonal blocks
  have hoff : ∀ f ∈ Fs, ∀ g ∈ Fs, f ≠ g → ‖P.hyp.A n f g t‖ ≤ 12 * Γ := by
    intro f hf g hg hfg
    obtain ⟨a, rfl⟩ := exists_site_of_mem_sitesWhere P hf
    obtain ⟨b, rfl⟩ := exists_site_of_mem_sitesWhere P hg
    have hab : a ≠ b := fun h => hfg (by rw [h])
    set D := ‖C.x n (P.site a) - C.x n (P.site b)‖ with hD
    have hD0 : 0 < D := norm_pos_iff.2 (sub_ne_zero.2
      (P.hyp.pos_ne n _ (hFs hf) _ (hFs hg) hfg))
    have hlogD : -L / 4 < Real.log (P.root n 1) + Real.log D := by
      have h := hnd a b
      simp only [TreeNode.nd, if_neg hab] at h
      have h' : -1 / 4 < Real.log (P.root n 1 * P.dist n a b) / L :=
        lt_of_lt_of_le h (min_le_left _ _)
      rw [show P.dist n a b = D from rfl, lt_div_iff₀ hL0, Real.log_mul h1.ne' hD0.ne'] at h'
      linarith
    set z := Real.exp t * D with hz
    have hz0 : 0 < z := by positivity
    have hlogz : Real.log (1 / z) ≤ 5 / 4 * L + 1 := by
      rw [one_div, Real.log_inv, hz, Real.log_mul (Real.exp_pos t).ne' hD0.ne', Real.log_exp]
      linarith
    have hKz : besselK0 z ≤ 3 * L := by
      have hk := ShallowCells.besselK0_le_log_three hz0
      have h3 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
      have : max 0 (Real.log (1 / z)) ≤ 5 / 4 * L + 1 := max_le (by positivity) hlogz
      linarith
    have hK0 := besselK0_nonneg z
    have hmf := hmass _ (hFs hf)
    have hmg := hmass _ (hFs hg)
    have hcw : chargeWeight (P.hyp.μ n) (P.site a) (P.site b) ≤ 3 * T.γ n := by
      unfold chargeWeight
      rw [div_le_iff₀ (by positivity)]
      have hμμ : P.hyp.μ n (P.site a) * P.hyp.μ n (P.site b) ≤ (6 * Real.pi * T.γ n) ^ 2 := by
        rw [sq]
        exact mul_le_mul hmf.2 hmg.2 (by nlinarith [Real.pi_pos]) (by positivity)
      calc Real.sqrt (P.hyp.μ n (P.site a) * P.hyp.μ n (P.site b))
          ≤ Real.sqrt ((6 * Real.pi * T.γ n) ^ 2) := Real.sqrt_le_sqrt hμμ
        _ = 6 * Real.pi * T.γ n := Real.sqrt_sq (by positivity)
        _ = 3 * T.γ n * (2 * Real.pi) := by ring
    have hcw0 : 0 ≤ chargeWeight (P.hyp.μ n) (P.site a) (P.site b) := by
      unfold chargeWeight; positivity
    have hm := hmix t ht _ (hFs hf) _ (hFs hg) hfg
    set R := rankOneOp (P.hyp.w n (P.site a)) (P.hyp.w n (P.site b))
    have hR : ‖R‖ ≤ 1 := by
      have := norm_rankOneOp_le (P.hyp.w n (P.site a)) (P.hyp.w n (P.site b))
      rwa [P.hyp.norm_w, P.hyp.norm_w, one_mul] at this
    set c := chargeWeight (P.hyp.μ n) (P.site a) (P.site b) * besselK0 z
    have hc : ‖c • R‖ ≤ 3 * T.γ n * besselK0 z := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcw0 hK0)]
      calc c * ‖R‖ ≤ c * 1 := mul_le_mul_of_nonneg_left hR (mul_nonneg hcw0 hK0)
        _ ≤ 3 * T.γ n * besselK0 z := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hcw hK0
    calc ‖P.hyp.A n (P.site a) (P.site b) t‖
        = ‖(P.hyp.A n (P.site a) (P.site b) t - c • R) + c • R‖ := by rw [sub_add_cancel]
      _ ≤ ‖P.hyp.A n (P.site a) (P.site b) t - c • R‖ + ‖c • R‖ := norm_add_le _ _
      _ ≤ 1 * T.γ n * besselK0 z + 3 * T.γ n * besselK0 z := add_le_add hm hc
      _ = 4 * T.γ n * besselK0 z := by ring
      _ ≤ 4 * T.γ n * (3 * L) := mul_le_mul_of_nonneg_left hKz (by positivity)
      _ = 12 * Γ := by rw [hΓdef]; ring
  refine
    { symm := fun f g x z => P.hyp.symm n f g t x z
      norm_w := fun f _ => P.hyp.norm_w n f
      coer := fun f hf x hx => coer_of_neutral ((hQA4 f hf).trans (by norm_num)) x hx
      zeta := fun f hf => ⟨neutralProj_compVec (P.hyp.norm_w n f) (hunit f hf),
        neutralProj_one_sub_compVec (P.hyp.norm_w n f) (hunit f hf)⟩
      charge := ?_
      zeta_close := ?_
      off := hoff
      cc := ?_
      κ_pos := by positivity
      κ_le := ?_
      δ₀_le := hδ₁
      θ_nonneg := by positivity
      η_nonneg := by positivity
      θ_le := ?_
      η_le := ?_
      η_sq_le := ?_ }
  · intro f hf
    have hf' := hFs hf
    have hμ : 0 < P.hyp.μ n f := by nlinarith [(hmass f hf').1, Real.pi_pos]
    set m := chargeWeight (P.hyp.μ n) f f with hmdef
    have hm : m = P.hyp.μ n f / (2 * Real.pi) := chargeWeight_self hμ
    have hmγ : T.γ n ≤ m := by
      rw [hm, le_div_iff₀ (by positivity)]; linarith [(hmass f hf').1]
    have hm0 : 0 < m := lt_of_lt_of_le hγ hmγ
    set s := Real.log (P.sep n f)
    have hs : s ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n) := hsepw f hf'
    have hf_le : P.compF n f t ≤ 5 / 4 * max 0 (t - s) :=
      le_of_deriv_near_one hs ht (fun u hu => (hK u hu f hf').1) (hsep f hf')
    have hts : t - s ≤ 7 / 2 * L := by
      obtain ⟨a, ha⟩ := exists_site_of_mem_sitesWhere P hf
      have h := hnl a
      simp only [TreeNode.nl, ha] at h
      rw [div_lt_iff₀ hL0, Real.log_div h1.ne' (hsepp f hf').ne'] at h
      linarith
    have hcf : P.compF n f t ≤ 5 * L := by
      have : max 0 (t - s) ≤ 7 / 2 * L := max_le (by positivity) hts
      linarith
    have hinner : ⟪P.zeta n f t, P.zeta n f t - P.hyp.A n f f t (P.zeta n f t)⟫_ℝ =
        m * P.compF n f t := by
      show _ = m * (m⁻¹ * _)
      rw [← mul_assoc, mul_inv_cancel₀ hm0.ne', one_mul]
    show ⟪P.zeta n f t, P.zeta n f t - P.hyp.A n f f t (P.zeta n f t)⟫_ℝ - b₀ * L * m ≤
      -(T.γ n * b₀ * L / 2)
    rw [hinner]
    have h5 : m * P.compF n f t ≤ m * (5 * L) := mul_le_mul_of_nonneg_left hcf hm0.le
    have h6 : 0 ≤ (m - T.γ n) * L * (b₀ - 5) := by
      have : 0 ≤ m - T.γ n := by linarith
      exact mul_nonneg (mul_nonneg this hL0.le) (by linarith)
    nlinarith
  · intro f hf
    have hw := P.hyp.norm_w n f
    have e : P.zeta n f t - P.hyp.w n f = Ring.inverse (neutralOp (P.hyp.w n f)
        (P.hyp.A n f f t)) (neutralProj (P.hyp.w n f) (P.hyp.A n f f t (P.hyp.w n f))) := by
      simp only [zeta, compVec, add_sub_cancel_left]
    rw [e]
    refine (CompFAux.norm_inverse_apply_le (CompFAux.neutralOp_eq' hw _) (hX f hf) _).trans ?_
    have := (neutralProj (P.hyp.w n f) ∘L P.hyp.A n f f t).le_opNorm (P.hyp.w n f)
    rw [hw, mul_one] at this
    have h2 := (hQA f hf).trans (min_le_left _ _)
    change ‖(neutralProj (P.hyp.w n f) ∘L P.hyp.A n f f t) (P.hyp.w n f)‖ ≤ _ at this
    change 2 * ‖(neutralProj (P.hyp.w n f) ∘L P.hyp.A n f f t) (P.hyp.w n f)‖ ≤ δ₀
    linarith
  · intro f hf g hg hfg
    show |⟪P.zeta n f t, P.hyp.A n f g t (P.zeta n g t)⟫_ℝ| ≤ 48 * Γ
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hA := (P.hyp.A n f g t).le_opNorm (P.zeta n g t)
    have h1 := hζn f hf
    have h2 := hζn g hg
    have h3 := hoff f hf g hg hfg
    calc ‖P.zeta n f t‖ * ‖P.hyp.A n f g t (P.zeta n g t)‖
        ≤ 2 * (12 * Γ * 2) := by
          apply mul_le_mul h1 (hA.trans (mul_le_mul h3 h2 (norm_nonneg _) (by positivity)))
            (norm_nonneg _) (by norm_num)
      _ = 48 * Γ := by ring
  · show T.γ n * b₀ * L / 2 ≤ 1
    have : Γ * b₀ ≤ 2 := by rwa [le_div_iff₀ hb0] at hc3
    have e : T.γ n * b₀ * L / 2 = Γ * b₀ / 2 := by rw [hΓdef]; ring
    rw [e]; linarith
  · show 8 * (Fs.card : ℝ) * (48 * Γ) ≤ T.γ n * b₀ * L / 2
    have e : T.γ n * b₀ * L / 2 = Γ * b₀ / 2 := by rw [hΓdef]; ring
    rw [e]
    have : 768 * (Fs.card : ℝ) ≤ b₀ := by linarith
    nlinarith
  · show 8 * (Fs.card : ℝ) * (12 * Γ) ≤ 1
    rw [le_div_iff₀ (by positivity)] at hc1
    nlinarith
  · show 16 * (Fs.card : ℝ) ^ 2 * (12 * Γ) ^ 2 ≤ T.γ n * b₀ * L / 2
    have e : T.γ n * b₀ * L / 2 = Γ * b₀ / 2 := by rw [hΓdef]; ring
    rw [e]
    rw [le_div_iff₀ (by positivity)] at hc2
    have hN2 : (Fs.card : ℝ) ^ 2 ≤ (F.q : ℝ) ^ 2 := pow_le_pow_left₀ hN0 hNq 2
    have h4 : 4608 * (Fs.card : ℝ) ^ 2 * Γ ≤ b₀ := by nlinarith
    nlinarith

/-- **Invertibility of the boosted fast block** at the same points, with
`‖(1 - boostOp)⁻¹‖ ≤ (42 |F| + 1) / κ`, `κ = γ b₀ L / 2`. -/
theorem fast_unit (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop) {b₀ : ℝ}
    (hb₀ : 768 * (F.q : ℝ) + 10 ≤ b₀) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n),
      Real.log (P.root n P.sites.card) - 1 ≤ t → t ≤ Real.log (P.root n 1) + 2 * P.width n →
      IsUnit (1 - boostOp (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) (fastSites P E y) t) ∧
        ‖Ring.inverse (1 - boostOp (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) (fastSites P E y) t)‖ ≤
          (42 * (fastSites P E y).card + 1) / (T.γ n * b₀ * P.width n / 2) := by
  filter_upwards [fast_inputs E y hL hb₀ one_pos le_rfl] with n h t ht ht1 ht2
  have r := (h t ht ht1 ht2).fastRes
  rw [one_sub_boostOp_eq]
  exact ⟨r.1, r.2.1⟩

/-- The child window lies in the parent window and in `[log H_{|G|} - 1, log H_1 + 2L]`. -/
theorem child_window_fast_range (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop)
    (hy : y ∈ Finset.univ.image E.l) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (lo P E y n) (hi P E y n),
      t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n) ∧ Real.log (P.root n P.sites.card) - 1 ≤ t ∧
        t ≤ Real.log (P.root n 1) + 2 * P.width n := by
  have hlt := ChildGeom.off_lt_card_le E y hy
  have hN := ChildGeom.card_le_le_card E y
  filter_upwards [ChildGeom.child_window_subset E y hL hy, P.hyp.root_pos, P.hyp.root_anti,
    ChildGeom.eventually_buffer_le E hL one_pos, hL.eventually_gt_atTop 0]
    with n hsub hpos hanti hbuf hW t ht
  set N₂ := (Finset.univ.filter (E.l · ≤ y)).card
  have hcard : 1 ≤ P.sites.card := by omega
  refine ⟨hsub ht, ?_, ?_⟩
  · have hle : P.root n P.sites.card ≤ P.root n N₂ :=
      ChildGeom.root_le_of_le P hanti (by omega) hN le_rfl
    have := Real.log_le_log (hpos _ hcard le_rfl) hle
    have h := ht.1
    simp only [lo, wLow] at h
    linarith
  · have hle : P.root n (off P E y + 1) ≤ P.root n 1 :=
      ChildGeom.root_le_of_le P hanti le_rfl (by omega) (by omega)
    have := Real.log_le_log (hpos _ (by omega) (by omega)) hle
    have h := ht.2
    simp only [hi, wHigh] at h
    linarith

/-- `fast_inputs` on the child window. -/
theorem fast_inputs_child (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop)
    (hy : y ∈ Finset.univ.image E.l) {b₀ δ₀ : ℝ} (hb₀ : 768 * (F.q : ℝ) + 10 ≤ b₀)
    (hδ₀ : 0 < δ₀) (hδ₁ : δ₀ ≤ 1) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (lo P E y n) (hi P E y n),
      FastInputs (fun f g => P.hyp.A n f g t) (P.hyp.w n) (boost P b₀ n) (fastSites P E y)
        (fun f => P.zeta n f t) (T.γ n * b₀ * P.width n / 2) (48 * (T.γ n * P.width n))
        (12 * (T.γ n * P.width n)) δ₀ := by
  filter_upwards [fast_inputs E y hL hb₀ hδ₀ hδ₁, child_window_fast_range E y hL hy]
    with n h hr t ht
  obtain ⟨h1, h2, h3⟩ := hr t ht
  exact h t h1 h2 h3

/-- `fast_unit` on the child window. -/
theorem fast_unit_child (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop)
    (hy : y ∈ Finset.univ.image E.l) {b₀ : ℝ} (hb₀ : 768 * (F.q : ℝ) + 10 ≤ b₀) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (lo P E y n) (hi P E y n),
      IsUnit (1 - boostOp (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) (fastSites P E y) t) ∧
        ‖Ring.inverse (1 - boostOp (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) (fastSites P E y) t)‖ ≤
          (42 * (fastSites P E y).card + 1) / (T.γ n * b₀ * P.width n / 2) := by
  filter_upwards [fast_unit E y hL hb₀, child_window_fast_range E y hL hy] with n h hr t ht
  obtain ⟨h1, h2, h3⟩ := hr t ht
  exact h t h1 h2 h3

/-- The fast inputs in the form used by `child_estimates`: neutral coercivity `1/2`, the
completions, `‖ζ - w‖ ≤ 1` and the boosted gap `≤ -c b₀ γ L` with `c = 1/2`. -/
theorem fast_inputs_estimates (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop)
    (hy : y ∈ Finset.univ.image E.l) :
    ∃ c > (0 : ℝ), ∃ B : ℝ, ∀ b₀ ≥ B, ∀ᶠ n in (𝔘 : Filter ℕ),
      ∀ t ∈ Set.Icc (lo P E y n) (hi P E y n),
        (∀ f ∈ fastSites P E y, ∀ x : L2, ⟪P.hyp.w n f, x⟫_ℝ = 0 →
          (1 / 2) * ‖x‖ ^ 2 ≤ ⟪x - P.hyp.A n f f t x, x⟫_ℝ) ∧
        ∃ ζ : Fin F.q → L2, ∀ f ∈ fastSites P E y,
          neutralProj (P.hyp.w n f) (ζ f) = ζ f - P.hyp.w n f ∧
          neutralProj (P.hyp.w n f) (ζ f - P.hyp.A n f f t (ζ f)) = 0 ∧
          ‖ζ f - P.hyp.w n f‖ ≤ 1 ∧
          ⟪ζ f, ζ f - P.hyp.A n f f t (ζ f)⟫_ℝ - boost P b₀ n f ≤
            -(1 / 2 * b₀ * T.γ n * P.width n) := by
  refine ⟨1 / 2, by norm_num, 768 * F.q + 10, fun b₀ hb₀ => ?_⟩
  filter_upwards [fast_inputs_child E y hL hy hb₀ one_pos le_rfl] with n h t ht
  have h := h t ht
  exact ⟨fun f hf x hx => h.coer f hf x hx, fun f => P.zeta n f t, fun f hf =>
    ⟨(h.zeta f hf).1, (h.zeta f hf).2, h.zeta_close f hf,
      (h.charge f hf).trans (le_of_eq (by ring))⟩⟩

end ChildData

end LTFixedRank
