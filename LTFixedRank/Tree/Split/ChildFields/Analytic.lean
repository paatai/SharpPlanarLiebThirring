import LTFixedRank.Tree.Split.ChildFields.Defs
import LTFixedRank.Tree.Split.ChildFields.FastInputs

/-!
# The child construction: `child_analytic`

Paper, Section 6.3. See `Tree/Split/ChildFields/Defs.lean` for `ChildAnalytic` and `EvLarge`.

The child blocks are `(1 - δ)⁻¹ (A + A_{·F} (1 - A_F - boost)⁻¹ A_{F·})` with `δ = C_δ γ d⁰`.

* Smoothness (of every order, `ContDiffOn ℝ ⊤`): the boosted fast block `1 - boostOp` is a unit on
  the child window (`fast_unit_child`), hence on an open neighbourhood `U` of it inside the
  parent's smoothness domain, and `Ring.inverse` is smooth at units (`contDiffAt_ringInverse`).
* Cauchy bounds: `fastElim_strip` with `a = 12 γ L` (`(mixed)`, `K(e^t D) ≤ 3L`), `b = K γ`
  (`P.hyp.strip`) and `M = (42 |F| + 1) / κ`, `κ = γ b₀ L / 2`; then `a² M = O(γ L)`,
  `a b M, a² b M², b² M = O(γ)`. The factor `(1 - δ)⁻¹ ∈ [1, 2]` (`γ d⁰ → 0`).
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

namespace ChildAnalyticAux

variable {q : ℕ} {n' : WithTop ℕ∞} {t : ℝ}

theorem contDiffAt_blockOp {G : Finset (Fin q)} {B : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)}
    (h : ∀ i ∈ G, ∀ k ∈ G, ContDiffAt ℝ n' (B i k) t) :
    ContDiffAt ℝ n' (fun s => blockOp (fun i k => B i k s) G) t := by
  unfold blockOp
  refine ContDiffAt.sum fun i hi => ContDiffAt.sum fun k hk => ?_
  exact contDiffAt_const.clm_comp (contDiffAt_const.clm_comp ((h i hi k hk).clm_comp
    contDiffAt_const))

variable {A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)} {w : Fin q → L2} {β : Fin q → ℝ}
  {Fs : Finset (Fin q)}

theorem contDiffAt_boostOp (h : ∀ i ∈ Fs, ∀ k ∈ Fs, ContDiffAt ℝ n' (A i k) t) :
    ContDiffAt ℝ n' (boostOp A w β Fs) t :=
  contDiffAt_blockOp (B := fun i k s => A i k s + if i = k then β i • rankOneOp (w i) (w i) else 0)
    fun i hi k hk => (h i hi k hk).add contDiffAt_const

theorem contDiffAt_rowOp {i : Fin q} (h : ∀ f ∈ Fs, ContDiffAt ℝ n' (A i f) t) :
    ContDiffAt ℝ n' (rowOp A i Fs) t := by
  unfold rowOp
  exact ContDiffAt.sum fun f hf => (h f hf).clm_comp contDiffAt_const

theorem contDiffAt_colOp {k : Fin q} (h : ∀ f ∈ Fs, ContDiffAt ℝ n' (A f k) t) :
    ContDiffAt ℝ n' (colOp A Fs k) t := by
  unfold colOp
  exact ContDiffAt.sum fun f hf => contDiffAt_const.clm_comp (contDiffAt_const.clm_comp (h f hf))

theorem contDiffAt_fastElim {G : Finset (Fin q)}
    (hA : ∀ x ∈ Fs ∪ G, ∀ y ∈ Fs ∪ G, ContDiffAt ℝ n' (A x y) t)
    (hu : IsUnit (1 - boostOp A w β Fs t)) {i k : Fin q} (hi : i ∈ G) (hk : k ∈ G) :
    ContDiffAt ℝ n' (fastElim A w β Fs i k) t := by
  have hF : ∀ f ∈ Fs, f ∈ Fs ∪ G := fun f hf => Finset.mem_union_left G hf
  have hG : ∀ i ∈ G, i ∈ Fs ∪ G := fun i hi => Finset.mem_union_right Fs hi
  have hB := contDiffAt_boostOp (w := w) (β := β) fun a ha b hb => hA a (hF a ha) b (hF b hb)
  have hinv : ContDiffAt ℝ n' (fun s => Ring.inverse (1 - boostOp A w β Fs s)) t := by
    have h2 := contDiffAt_ringInverse (𝕜 := ℝ) (n := n') hu.unit
    rw [hu.unit_spec] at h2
    exact h2.comp t (contDiffAt_const.sub hB)
  exact (hA i (hG i hi) k (hG k hk)).add ((contDiffAt_rowOp fun f hf =>
    hA i (hG i hi) f (hF f hf)).clm_comp (hinv.clm_comp (contDiffAt_colOp fun f hf =>
      hA f (hF f hf) k (hG k hk))))

end ChildAnalyticAux

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

open ChildData ChildAnalyticAux FastInputsAux

namespace ChildData

variable {P : TreeNode C} (E : WideEq P) (y : ℝ)

theorem ne_of_mem_child_fast {i f : Fin F.q} (hi : i ∈ childSites P E y)
    (hf : f ∈ fastSites P E y) : i ≠ f := by
  simp only [childSites, fastSites, TreeNode.sitesWhere, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and] at hi hf
  obtain ⟨a, ha, rfl⟩ := hi
  obtain ⟨b, hb, rfl⟩ := hf
  intro h
  rw [P.siteEmb.injective h] at ha
  linarith

include E in
/-- `(mixed)` with `K(e^t D_{ab}) ≤ 3L` (`d_{ab} ≥ 0`): `‖A_{ab}‖ ≤ 12 γ L` off the diagonal. -/
theorem norm_A_offdiag_le (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n),
      Real.log (P.root n P.sites.card) - 1 ≤ t → ∀ f ∈ P.sites, ∀ g ∈ P.sites, f ≠ g →
        ‖P.hyp.A n f g t‖ ≤ 12 * (T.γ n * P.width n) := by
  have hcard : 1 ≤ P.sites.card := Finset.card_pos.2 P.hyp.nonempty
  have hmass : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ f ∈ P.sites, P.hyp.μ n f ≤ 6 * Real.pi * T.γ n := by
    rw [Filter.eventually_all_finset]
    intro f hf
    filter_upwards [isO1_iff.1 (P.hyp.mass f hf) (1 / 2) (by norm_num)] with n hn
    have hg : 0 < 4 * Real.pi * T.γ n := by have := T.γ_pos n; positivity
    rw [abs_lt] at hn
    have h2 : P.hyp.μ n f / (4 * Real.pi * T.γ n) < 3 / 2 := by linarith
    rw [div_lt_iff₀ hg] at h2
    linarith
  have hmass0 : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ f ∈ P.sites, 0 < P.hyp.μ n f := by
    rw [Filter.eventually_all_finset]
    intro f hf
    filter_upwards [isO1_iff.1 (P.hyp.mass f hf) (1 / 2) (by norm_num)] with n hn
    have hg : 0 < 4 * Real.pi * T.γ n := by have := T.γ_pos n; positivity
    rw [abs_lt] at hn
    have h1 : 1 / 2 < P.hyp.μ n f / (4 * Real.pi * T.γ n) := by linarith
    rw [lt_div_iff₀ hg] at h1
    linarith
  have hnd : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ a b, -1 / 4 < P.nd n a b := by
    rw [Filter.eventually_all]
    intro a
    rw [Filter.eventually_all]
    intro b
    exact (E.tendsto_d a b).eventually (lt_mem_nhds (by linarith [E.d_nonneg hL a b]))
  filter_upwards [hmass, hmass0, hnd, P.hyp.root_pos, P.hyp.mixed 1 one_pos,
    hL.eventually_gt_atTop 2] with n hmass hmass0 hnd hpos hmix hW t ht ht1 f hf g hg hfg
  have hγ := T.γ_pos n
  set L := P.width n
  have hL0 : 0 < L := by linarith
  have h1 := hpos 1 le_rfl hcard
  have hc' := hpos P.sites.card hcard le_rfl
  have hWe : L = Real.log (P.root n 1) - Real.log (P.root n P.sites.card) :=
    Real.log_div h1.ne' hc'.ne'
  obtain ⟨a, rfl⟩ : ∃ a, P.site a = f := by
    obtain ⟨a, ha⟩ := (Finset.mem_coe.2 hf : f ∈ (P.sites : Set (Fin F.q)))
      |> fun h => (Finset.range_orderEmbOfFin P.sites rfl ▸ h : f ∈ Set.range _)
    exact ⟨a, ha⟩
  obtain ⟨b, rfl⟩ : ∃ b, P.site b = g := by
    obtain ⟨b, hb⟩ := (Finset.mem_coe.2 hg : g ∈ (P.sites : Set (Fin F.q)))
      |> fun h => (Finset.range_orderEmbOfFin P.sites rfl ▸ h : g ∈ Set.range _)
    exact ⟨b, hb⟩
  have hab : a ≠ b := fun h => hfg (by rw [h])
  set D := ‖C.x n (P.site a) - C.x n (P.site b)‖ with hD
  have hD0 : 0 < D := norm_pos_iff.2 (sub_ne_zero.2 (P.hyp.pos_ne n _ hf _ hg hfg))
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
  have hmf := hmass _ hf
  have hmg := hmass _ hg
  have hcw : chargeWeight (P.hyp.μ n) (P.site a) (P.site b) ≤ 3 * T.γ n := by
    unfold chargeWeight
    rw [div_le_iff₀ (by positivity)]
    have hμμ : P.hyp.μ n (P.site a) * P.hyp.μ n (P.site b) ≤ (6 * Real.pi * T.γ n) ^ 2 := by
      rw [sq]
      exact mul_le_mul hmf hmg (hmass0 _ hg).le (by positivity)
    calc Real.sqrt (P.hyp.μ n (P.site a) * P.hyp.μ n (P.site b))
        ≤ Real.sqrt ((6 * Real.pi * T.γ n) ^ 2) := Real.sqrt_le_sqrt hμμ
      _ = 6 * Real.pi * T.γ n := Real.sqrt_sq (by positivity)
      _ = 3 * T.γ n * (2 * Real.pi) := by ring
  have hcw0 : 0 ≤ chargeWeight (P.hyp.μ n) (P.site a) (P.site b) := by
    unfold chargeWeight; positivity
  have hm := hmix t ht _ hf _ hg hfg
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
    _ = 12 * (T.γ n * L) := by ring

end ChildData

variable {P : TreeNode C} {E : WideEq P} {y : ℝ}
variable (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop) (hy : y ∈ Finset.univ.image E.l)
include hL hy

set_option maxHeartbeats 2000000 in
/-- The child blocks are smooth on an open neighbourhood of the child window, with `‖A‖ ≤ K` and
Cauchy bounds `‖∂_t^m A‖ ≤ K γ m! ρ^{-m}` there. -/
theorem child_analytic_core {b₀ Cδ : ℝ} (hb₀ : 768 * (F.q : ℝ) + 10 ≤ b₀) (hCδ : 0 ≤ Cδ) :
    ∃ K ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∃ U : Set ℝ, IsOpen U ∧
      Set.Icc (lo P E y n) (hi P E y n) ⊆ U ∧
      (∀ i ∈ childSites P E y, ∀ k ∈ childSites P E y,
        ContDiffOn ℝ ⊤ (block P E y b₀ Cδ n i k) U) ∧
      ∀ t ∈ Set.Icc (lo P E y n) (hi P E y n), ∀ i ∈ childSites P E y,
        ∀ k ∈ childSites P E y, ‖block P E y b₀ Cδ n i k t‖ ≤ K ∧
          ∀ m : ℕ, 1 ≤ m →
            ‖iteratedDeriv m (block P E y b₀ Cδ n i k) t‖ ≤ K * T.γ n * m.factorial * ρ⁻¹ ^ m := by
  obtain ⟨Ks₀, ρ, hρ, hstrip⟩ := P.hyp.strip
  set Ks := max Ks₀ 0 with hKsdef
  have hKs0 : 0 ≤ Ks := le_max_right _ _
  set Fs := fastSites P E y with hFsdef
  set G := childSites P E y with hGdef
  set N : ℝ := (Fs.card : ℝ) with hNdef
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hb0 : 0 < b₀ := by have : (0 : ℝ) ≤ F.q := Nat.cast_nonneg _; linarith
  set cM : ℝ := 2 * (42 * N + 1) / b₀ with hcMdef
  have hcM0 : 0 ≤ cM := by positivity
  set K₁ : ℝ := 4 * N ^ 4 * (12 * Ks * cM + 144 * Ks * cM ^ 2 + Ks ^ 2 * cM) with hK₁def
  have hK₁0 : 0 ≤ K₁ := by positivity
  set ρ' : ℝ := ρ / 24 with hρ'def
  have hρ' : 0 < ρ' := by positivity
  refine ⟨max (2 * (Ks + 1)) (2 * (K₁ + Ks)), ρ', hρ', ?_⟩
  have hFs : Fs ⊆ P.sites := sitesWhere_subset P _
  have hG : G ⊆ P.sites := sitesWhere_subset P _
  have hFG : Fs ∪ G ⊆ P.sites := Finset.union_subset hFs hG
  have hΓc : (0 : ℝ) < 1 / (144 * N ^ 2 * cM + 1) := by positivity
  have hdc : (0 : ℝ) < 1 / (2 * Cδ + 1) := by positivity
  filter_upwards [hstrip, P.hyp.smooth, fast_unit_child E y hL hy hb₀,
    child_window_fast_range E y hL hy, norm_A_offdiag_le E hL,
    isO1_iff.1 (ChildGeom.isO1_gamma_width hL) _ hΓc,
    isO1_iff.1 (ChildGeom.isO1_gamma_d0 E y hL hy) _ hdc,
    hL.eventually_ge_atTop (N ^ 2 * Ks * cM + 1)]
    with n hstrip hsm hunit hrange hoff hΓ hd0 hLbig
  obtain ⟨UP, hUPo, hWUP, hsmA⟩ := hsm
  set s := Set.Icc (lo P E y n) (hi P E y n) with hsdef
  have hγ := T.γ_pos n
  set L := P.width n with hLdef
  have hL1 : 1 ≤ L := by nlinarith [mul_nonneg (mul_nonneg (sq_nonneg N) hKs0) hcM0]
  have hL0 : 0 < L := by linarith
  set Γ := T.γ n * L with hΓdef
  have hΓ0 : 0 < Γ := mul_pos hγ hL0
  replace hΓ : Γ ≤ 1 / (144 * N ^ 2 * cM + 1) := (le_abs_self _).trans hΓ.le
  have hsP : ∀ t ∈ s, t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n) := fun t ht => (hrange t ht).1
  -- the factor `c = (1 - δ)⁻¹ ∈ [1, 2]`
  have hd00 : 0 ≤ d0 P E y n := by
    unfold d0
    exact mul_nonneg (inv_nonneg.2 hL0.le) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)
  set δ := Cδ * T.γ n * d0 P E y n with hδdef
  have hγd : T.γ n * d0 P E y n ≤ 1 / (2 * Cδ + 1) := by
    have := (le_abs_self _).trans hd0.le; simpa using this
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by
    have : δ = Cδ * (T.γ n * d0 P E y n) := by rw [hδdef]; ring
    rw [this]
    calc Cδ * (T.γ n * d0 P E y n) ≤ Cδ * (1 / (2 * Cδ + 1)) :=
          mul_le_mul_of_nonneg_left hγd hCδ
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  set c := (1 - δ)⁻¹ with hcdef
  have hc0 : 0 < c := inv_pos.2 (by linarith)
  have hc2 : c ≤ 2 := by
    rw [hcdef, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  -- the boosted fast block is a unit on an open neighbourhood of the child window
  have hAω : ∀ x ∈ Fs ∪ G, ∀ z ∈ Fs ∪ G, ∀ t ∈ UP, ContDiffAt ℝ ⊤ (P.hyp.A n x z) t :=
    fun x hx z hz t ht => (hsmA x (hFG hx) z (hFG hz)).contDiffAt (hUPo.mem_nhds ht)
  have hBc : ContinuousOn (fun t => 1 - boostOp (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) Fs t) UP :=
    fun t ht => (continuousAt_const.sub (contDiffAt_boostOp (n' := ⊤) fun a ha b hb =>
      hAω a (Finset.mem_union_left G ha) b (Finset.mem_union_left G hb) t ht).continuousAt)
        |>.continuousWithinAt
  set U := UP ∩ (fun t => 1 - boostOp (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) Fs t) ⁻¹'
    {x | IsUnit x} with hUdef
  have hUo : IsOpen U := hBc.isOpen_inter_preimage hUPo Units.isOpen
  have hsU : s ⊆ U := fun t ht => ⟨hWUP (hsP t ht), (hunit t ht).1⟩
  have hblk_eq : ∀ i k, block P E y b₀ Cδ n i k =
      fun t => c • fastElim (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) Fs i k t := fun i k => rfl
  have hsmE : ∀ i ∈ G, ∀ k ∈ G,
      ContDiffOn ℝ ⊤ (fastElim (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) Fs i k) U :=
    fun i hi k hk t ht => (contDiffAt_fastElim (fun x hx z hz => hAω x hx z hz t ht.1) ht.2
      hi hk).contDiffWithinAt
  refine ⟨U, hUo, hsU, fun i hi k hk => ?_, ?_⟩
  · rw [hblk_eq]
    exact (hsmE i hi k hk).const_smul c
  -- Cauchy bounds from `fastElim_strip`
  set a : ℝ := 12 * Γ with hadef
  set b : ℝ := Ks * T.γ n with hbdef
  set M : ℝ := (42 * N + 1) / (T.γ n * b₀ * L / 2) with hMdef
  have hMΓ : M * Γ = cM := by
    rw [hMdef, hΓdef, hcMdef, div_mul_eq_mul_div, div_eq_div_iff (by positivity) hb0.ne']
    ring
  have hM0 : 0 ≤ M := by positivity
  have hγM : T.γ n * M ≤ cM := by
    have : T.γ n * M * L = cM := by rw [← hMΓ, hΓdef]; ring
    nlinarith [mul_nonneg hγ.le hM0]
  have hAinf : ∀ x ∈ Fs ∪ G, ∀ z ∈ Fs ∪ G, ContDiffOn ℝ (⊤ : ℕ∞) (P.hyp.A n x z) U :=
    fun x hx z hz => ((hsmA x (hFG hx) z (hFG hz)).of_le le_top).mono Set.inter_subset_left
  have hrow : ∀ t ∈ s, ∀ i ∈ G, ∀ f ∈ Fs, ‖P.hyp.A n i f t‖ ≤ a := fun t ht i hi f hf =>
    hoff t (hsP t ht) (hrange t ht).2.1 i (hG hi) f (hFs hf) (ne_of_mem_child_fast E y hi hf)
  have hcol : ∀ t ∈ s, ∀ f ∈ Fs, ∀ k ∈ G, ‖P.hyp.A n f k t‖ ≤ a := fun t ht f hf k hk =>
    hoff t (hsP t ht) (hrange t ht).2.1 f (hFs hf) k (hG hk) (ne_of_mem_child_fast E y hk hf).symm
  have hder : ∀ t ∈ s, ∀ x ∈ Fs ∪ G, ∀ z ∈ Fs ∪ G, ∀ m : ℕ, 1 ≤ m →
      ‖iteratedDeriv m (P.hyp.A n x z) t‖ ≤ b * m.factorial * ρ⁻¹ ^ m :=
    fun t ht x hx z hz m hm => ((hstrip t (hsP t ht) x (hFG hx) z (hFG hz)).2 m hm).trans
      (by rw [hbdef]; gcongr; exact le_max_left _ _)
  have hsmall : N ^ 2 * b * M ≤ 1 := by
    have e : N ^ 2 * b * M = N ^ 2 * Ks * (T.γ n * M) := by rw [hbdef]; ring
    rw [e]
    calc N ^ 2 * Ks * (T.γ n * M) ≤ N ^ 2 * Ks * (cM / L) := by
          gcongr
          rw [le_div_iff₀ hL0]
          have : T.γ n * M * L = cM := by rw [← hMΓ, hΓdef]; ring
          linarith
      _ ≤ 1 := by
          rw [← mul_div_assoc, div_le_one hL0]; linarith
  obtain ⟨U', hU'o, hsU', hU'U, -, hnorm, hderE⟩ := fastElim_strip (G := G) hUo hsU hρ
    (by positivity) (by positivity) hM0 hAinf hrow hcol hder (fun t ht => (hunit t ht).1)
    (fun t ht => (hunit t ht).2) hsmall
  have hcorr_n : N ^ 2 * a ^ 2 * M ≤ 1 := by
    have e : N ^ 2 * a ^ 2 * M = 144 * N ^ 2 * cM * Γ := by rw [hadef, ← hMΓ]; ring
    rw [e]
    rw [le_div_iff₀ (by positivity)] at hΓ
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg N) hcM0) hΓ0.le]
  have hcorr_d : 4 * N ^ 4 * (a * b * M + a ^ 2 * b * M ^ 2 + b ^ 2 * M) ≤ K₁ * T.γ n := by
    have e1 : a * b * M = 12 * Ks * cM * T.γ n := by rw [hadef, hbdef, ← hMΓ]; ring
    have e2 : a ^ 2 * b * M ^ 2 = 144 * Ks * cM ^ 2 * T.γ n := by
      rw [hadef, hbdef, ← hMΓ]; ring
    have e3 : b ^ 2 * M = Ks ^ 2 * T.γ n * (T.γ n * M) := by rw [hbdef]; ring
    have h3 : b ^ 2 * M ≤ Ks ^ 2 * cM * T.γ n := by
      rw [e3]
      have := mul_le_mul_of_nonneg_left hγM (by positivity : 0 ≤ Ks ^ 2 * T.γ n)
      linarith
    rw [e1, e2, hK₁def]
    have hN4 : 0 ≤ 4 * N ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 hN4]
  intro t ht i hi k hk
  have hi' : i ∈ Fs ∪ G := Finset.mem_union_right Fs hi
  have hk' : k ∈ Fs ∪ G := Finset.mem_union_right Fs hk
  -- norm
  have hAn : ‖P.hyp.A n i k t‖ ≤ Ks :=
    ((hstrip t (hsP t ht) i (hG hi) k (hG hk)).1).trans (le_max_left _ _)
  have hEn : ‖fastElim (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) Fs i k t‖ ≤ Ks + 1 := by
    have h := hnorm t ht i hi k hk
    calc ‖fastElim (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) Fs i k t‖
        = ‖(fastElim (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) Fs i k t - P.hyp.A n i k t) +
            P.hyp.A n i k t‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ 1 + Ks := add_le_add (h.trans hcorr_n) hAn
      _ = Ks + 1 := by ring
  constructor
  · rw [hblk_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hc0]
    calc c * ‖fastElim (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) Fs i k t‖ ≤ 2 * (Ks + 1) :=
          mul_le_mul hc2 hEn (norm_nonneg _) (by norm_num)
      _ ≤ _ := le_max_left _ _
  -- derivatives, through `DBound`
  have hDB : DBound (fun t => fastElim (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) Fs i k t -
      P.hyp.A n i k t) U' s fun m => K₁ * T.γ n * m.factorial * ρ'⁻¹ ^ m := by
    refine ⟨(((hsmE i hi k hk).of_le le_top).mono hU'U).sub ((hAinf i hi' k hk').mono hU'U),
      fun t ht m hm => (hderE t ht i hi k hk m hm).trans ?_⟩
    have hP : 0 ≤ (m.factorial : ℝ) * (ρ / 24)⁻¹ ^ m := by positivity
    calc 4 * N ^ 4 * (a * b * M + a ^ 2 * b * M ^ 2 + b ^ 2 * M) * m.factorial * (ρ / 24)⁻¹ ^ m
        = 4 * N ^ 4 * (a * b * M + a ^ 2 * b * M ^ 2 + b ^ 2 * M) *
            (m.factorial * (ρ / 24)⁻¹ ^ m) := by ring
      _ ≤ K₁ * T.γ n * (m.factorial * (ρ / 24)⁻¹ ^ m) := mul_le_mul_of_nonneg_right hcorr_d hP
      _ = _ := by rw [hρ'def]; ring
  have hAB : DBound (P.hyp.A n i k) U' s fun m => Ks * T.γ n * m.factorial * ρ'⁻¹ ^ m := by
    refine ⟨(hAinf i hi' k hk').mono hU'U, fun t ht m hm => (hder t ht i hi' k hk' m hm).trans ?_⟩
    rw [hbdef]
    have := inv_pow_le_div hρ (by norm_num : (1 : ℝ) ≤ 24) m
    have : 0 ≤ Ks * T.γ n * m.factorial := by positivity
    rw [hρ'def]
    nlinarith
  have hsum := hDB.add hAB hU'o hsU'
  have hcn : ‖c • ContinuousLinearMap.id ℝ (L2 →L[ℝ] L2)‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun X => ?_
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc0]
    exact mul_le_mul_of_nonneg_right hc2 (norm_nonneg _)
  have hblk := hsum.clm hU'o hsU' (c • ContinuousLinearMap.id ℝ (L2 →L[ℝ] L2)) (by norm_num) hcn
  have e : block P E y b₀ Cδ n i k = fun t => (c • ContinuousLinearMap.id ℝ (L2 →L[ℝ] L2))
      ((fastElim (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) Fs i k t - P.hyp.A n i k t) +
        P.hyp.A n i k t) := by
    rw [hblk_eq]
    funext t
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, sub_add_cancel]
  intro m hm
  rw [e]
  have hb := hblk.bound t ht m hm
  have hX : 0 ≤ T.γ n * m.factorial * ρ'⁻¹ ^ m := by positivity
  have h := mul_le_mul_of_nonneg_right (le_max_right (2 * (Ks + 1)) (2 * (K₁ + Ks))) hX
  calc _ ≤ _ := hb
    _ = 2 * (K₁ + Ks) * (T.γ n * m.factorial * ρ'⁻¹ ^ m) := by ring
    _ ≤ max (2 * (Ks + 1)) (2 * (K₁ + Ks)) * (T.γ n * m.factorial * ρ'⁻¹ ^ m) := h
    _ = _ := by ring

/-- Fast elimination plus the factor `(1 - δ)⁻¹`: smoothness on an open neighbourhood of the child
window and Cauchy bounds, for `b₀ ≥ 768 q + 10` and `C_δ ≥ 0`. -/
theorem child_analytic : EvLarge fun b₀ Cδ C' => ChildAnalytic P E y b₀ Cδ := by
  refine ⟨768 * F.q + 10, fun b₀ hb₀ => ⟨0, fun Cδ hCδ => ⟨0, fun C' _ => ?_⟩⟩⟩
  obtain ⟨K, ρ, hρ, h⟩ := child_analytic_core hL hy hb₀ hCδ
  have hK : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (lo P E y n) (hi P E y n),
      ∀ i ∈ childSites P E y, ∀ k ∈ childSites P E y, ‖block P E y b₀ Cδ n i k t‖ ≤ K ∧
        ∀ m : ℕ, 1 ≤ m →
          ‖iteratedDeriv m (block P E y b₀ Cδ n i k) t‖ ≤ K * T.γ n * m.factorial * ρ⁻¹ ^ m :=
    h.mono fun n ⟨_, _, _, _, hb⟩ => hb
  refine ⟨h.mono fun n ⟨U, hUo, hsU, hsm, _⟩ => ⟨U, hUo, hsU, hsm⟩, ?_, ⟨K, ρ, hρ, hK⟩⟩
  refine ⟨max K (K * (ρ⁻¹ + 2 * ρ⁻¹ ^ 2)), hK.mono fun n hn t ht i hi k hk => ?_⟩
  obtain ⟨h0, hm⟩ := hn t ht i hi k hk
  refine ⟨h0.trans (le_max_left _ _), ?_⟩
  have h1 := hm 1 le_rfl
  have h2 := hm 2 (by norm_num)
  simp only [Nat.factorial_one, Nat.cast_one, mul_one, pow_one, Nat.factorial_two,
    Nat.cast_ofNat] at h1 h2
  have hγ := T.γ_pos n
  have hm' : K * (ρ⁻¹ + 2 * ρ⁻¹ ^ 2) ≤ max K (K * (ρ⁻¹ + 2 * ρ⁻¹ ^ 2)) := le_max_right _ _
  have := mul_le_mul_of_nonneg_right hm' hγ.le
  nlinarith

end LTFixedRank
