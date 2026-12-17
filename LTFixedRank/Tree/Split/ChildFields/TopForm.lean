import LTFixedRank.Tree.Split.ChildFields.Analytic
import LTFixedRank.Tree.Split.ChildFields.D0

/-!
# The child block operator on the top third of the child window

Paper, Section 6.3 (top-third negativity). On `[log w⁺ + M_L/3, hi]` the child block operator
`B = (1 - δ)⁻¹ [A_GG + A_GF (1 - A_F - boost)⁻¹ A_FG]` satisfies `⟪B x, x⟫ ≤ θ ‖x‖²` with `θ < 1`,
hence `eig B 1 < 1`. Per site, `x_i = α_i ζ_i + ψ_i` with `α_i = ⟪w_i, x_i⟫`, `⟪w_i, ψ_i⟫ = 0`;
stationarity `Q(1 - A_ii) ζ_i = 0` kills the cross terms, so
`⟪(1 - A_ii) x_i, x_i⟫ = α_i² m_ii f_i + ⟪(1 - A_ii) ψ_i, ψ_i⟫ ≥ α_i² γ M_L/5 + ‖ψ_i‖²/2`
(`child_compF_top_ge`, parent `neutral`), which is `≥ (γ M_L/40) ‖x_i‖²`. The couplings `A_ab`
with an endpoint in `G` have `e^t D_ab ≥ 1` (`top_dist_window_ge`), so `‖A_ab‖ ≤ 48 γ`; the fast
correction is `≤ |F|² (48γ)² M` with `γ M = O(1/L)`; and `δ = C_δ γ d⁰ = o(γ)`. All of these are
`o(γ M_L)` since `M_L ≥ √L → ∞`.
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

namespace TopFormAux

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `eig T 1 ≤ c` from `⟪T x, x⟫ ≤ c ‖x‖²`. -/
theorem eig_one_le_of_inner_le' {T : H →L[ℝ] H} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : H, ⟪T x, x⟫_ℝ ≤ c * ‖x‖ ^ 2) : eig T 1 ≤ c := by
  refine eig_le_of_forall hc fun V hV => ?_
  obtain ⟨x, hx, h0⟩ := exists_ne_zero_of_finrank hV le_rfl
  exact (minRayleigh_le hx h0).trans (rayleigh_le_of_inner_le h0 (h x))

/-- The charge/neutral split of the one-site form: `x = α ζ + ψ`, `α = ⟪w, x⟫`. -/
theorem one_sub_form_split {w : L2} (hw : ‖w‖ = 1) {A : L2 →L[ℝ] L2}
    (hsymm : ∀ x y : L2, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (hD : IsUnit (neutralOp w A)) (x : L2) :
    ⟪x - A x, x⟫_ℝ = ⟪w, x⟫_ℝ ^ 2 * ⟪compVec w A - A (compVec w A), compVec w A⟫_ℝ +
      ⟪(x - ⟪w, x⟫_ℝ • compVec w A) - A (x - ⟪w, x⟫_ℝ • compVec w A),
        x - ⟪w, x⟫_ℝ • compVec w A⟫_ℝ ∧
    ⟪w, x - ⟪w, x⟫_ℝ • compVec w A⟫_ℝ = 0 := by
  set ζ := compVec w A
  set α := ⟪w, x⟫_ℝ
  set ψ := x - α • ζ with hψ
  have hwζ : ⟪w, ζ⟫_ℝ = 1 := inner_w_compVec hw hD
  have hwψ : ⟪w, ψ⟫_ℝ = 0 := by
    rw [hψ, inner_sub_right, real_inner_smul_right, hwζ, mul_one, sub_self]
  have hst := neutralProj_one_sub_compVec hw hD (B := A)
  have hu : ζ - A ζ = ⟪w, ζ - A ζ⟫_ℝ • w := by
    rw [CompFAux.neutralProj_apply', sub_eq_zero] at hst
    exact hst
  have h1 : ⟪ζ - A ζ, ψ⟫_ℝ = 0 := by
    rw [hu, real_inner_smul_left, hwψ, mul_zero]
  have h2 : ⟪ψ - A ψ, ζ⟫_ℝ = 0 := by
    rw [inner_sub_left, hsymm, ← inner_sub_right, real_inner_comm, h1]
  have hx : x = α • ζ + ψ := by rw [hψ]; abel
  refine ⟨?_, hwψ⟩
  have e : x - A x = α • (ζ - A ζ) + (ψ - A ψ) := by
    conv_lhs => rw [hx]
    rw [map_add, map_smul, smul_sub]; abel
  rw [e]
  conv_lhs => rw [hx]
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, h1, h2]
  ring

theorem norm_proj_le {q : ℕ} (f : Fin q) :
    ‖(PiLp.proj 2 (fun _ : Fin q => L2) f : SiteSpace q →L[ℝ] L2)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact PiLp.norm_apply_le x f

theorem norm_sing_le' {q : ℕ} (f : Fin q) :
    ‖(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q => L2)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.single ℝ (fun _ : Fin q => L2) f‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    have : ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q => L2)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.single ℝ (fun _ : Fin q => L2) f) x = PiLp.single 2 f x := rfl
    rw [this, PiLp.norm_single]

theorem norm_rowOp_le {q : ℕ} {A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)} {i : Fin q}
    {Fs : Finset (Fin q)} {t a : ℝ} (h : ∀ f ∈ Fs, ‖A i f t‖ ≤ a) :
    ‖rowOp A i Fs t‖ ≤ Fs.card * a := by
  unfold rowOp
  refine (norm_sum_le _ _).trans ?_
  calc ∑ f ∈ Fs, ‖A i f t ∘L PiLp.proj 2 (fun _ : Fin q => L2) f‖ ≤ ∑ _f ∈ Fs, a :=
        Finset.sum_le_sum fun f hf => (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (by nlinarith [norm_proj_le (q := q) f, h f hf, norm_nonneg (A i f t)])
    _ = Fs.card * a := by rw [Finset.sum_const, nsmul_eq_mul]

theorem norm_colOp_le {q : ℕ} {A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)} {k : Fin q}
    {Fs : Finset (Fin q)} {t a : ℝ} (h : ∀ f ∈ Fs, ‖A f k t‖ ≤ a) :
    ‖colOp A Fs k t‖ ≤ Fs.card * a := by
  unfold colOp
  refine (norm_sum_le _ _).trans ?_
  calc ∑ f ∈ Fs, ‖(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q => L2)).symm.toContinuousLinearMap
        ∘L ContinuousLinearMap.single ℝ (fun _ : Fin q => L2) f ∘L A f k t‖ ≤ ∑ _f ∈ Fs, a :=
        Finset.sum_le_sum fun f hf => by
          rw [← ContinuousLinearMap.comp_assoc]
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          nlinarith [norm_sing_le' (q := q) f, h f hf, norm_nonneg (A f k t),
            norm_nonneg ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q => L2)).symm.toContinuousLinearMap
              ∘L ContinuousLinearMap.single ℝ (fun _ : Fin q => L2) f)]
    _ = Fs.card * a := by rw [Finset.sum_const, nsmul_eq_mul]

end TopFormAux

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

open ChildData ChildGeom TopFormAux FastInputsAux TreeNode

variable {P : TreeNode C} {E : WideEq P} {y : ℝ}
variable (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop) (hy : y ∈ Finset.univ.image E.l)
include hL hy

namespace ChildTop

omit hL hy in
/-- `M_L ≥ √L`. -/
theorem sqrt_width_le_buffer {n : ℕ} (hn : 0 < P.width n) :
    Real.sqrt (P.width n) ≤ buffer P E n := by
  unfold buffer
  have he := ChildGeom.errN_nonneg P E n
  calc Real.sqrt (P.width n) = P.width n * Real.sqrt (P.width n)⁻¹ := by
        rw [Real.sqrt_inv, ← div_eq_mul_inv, Real.div_sqrt]
    _ ≤ P.width n * Real.sqrt (errN P E n + (P.width n)⁻¹) := by
        gcongr; linarith

omit hy in
theorem eventually_buffer_ge (X : ℝ) : ∀ᶠ n in (𝔘 : Filter ℕ), X ≤ buffer P E n := by
  filter_upwards [hL.eventually_ge_atTop (X ^ 2), hL.eventually_gt_atTop 0] with n hn hpos
  refine le_trans ?_ (sqrt_width_le_buffer (E := E) hpos)
  calc X ≤ |X| := le_abs_self X
    _ = Real.sqrt (X ^ 2) := (Real.sqrt_sq_eq_abs X).symm
    _ ≤ Real.sqrt (P.width n) := Real.sqrt_le_sqrt hn

/-- Couplings with an endpoint in `G` on the top third: `‖A_ab‖ ≤ 48 γ`. -/
theorem norm_A_top_le : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t,
    Real.log (wHigh P E y n) + buffer P E n / 3 ≤ t → t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n) →
      ∀ i ∈ childSites P E y, ∀ b ∈ fastSites P E y ∪ childSites P E y, i ≠ b →
        ‖P.hyp.A n i b t‖ ≤ 48 * T.γ n ∧ ‖P.hyp.A n b i t‖ ≤ 48 * T.γ n := by
  have hmass : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ f ∈ P.sites, 0 < P.hyp.μ n f ∧
      P.hyp.μ n f ≤ 6 * Real.pi * T.γ n := by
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
  filter_upwards [top_dist_window_ge E y hL hy, hmass, P.hyp.mixed 1 one_pos,
    eventually_buffer_ge hL 0] with n hdist hmass hmix hbuf t ht htP i hi b hb hib
  have hγ := T.γ_pos n
  obtain ⟨a, ha, rfl⟩ := (mem_childSites E y).1 hi
  obtain ⟨b', hb', rfl⟩ : ∃ b', E.l b' ≤ y ∧ P.site b' = b := by
    rcases Finset.mem_union.1 hb with hb | hb
    · obtain ⟨b', h, e⟩ := (mem_fastSites E y).1 hb; exact ⟨b', h.le, e⟩
    · obtain ⟨b', h, e⟩ := (mem_childSites E y).1 hb; exact ⟨b', h.le, e⟩
  have hab : a ≠ b' := fun h => hib (by rw [h])
  have hz := hdist t ht a b' hab ha hb'
  have hz1 : 1 ≤ Real.exp t * P.dist n a b' := le_trans (Real.one_le_exp (by linarith)) hz
  have hK : besselK0 (Real.exp t * P.dist n a b') ≤ 12 := by
    have hk := ShallowCells.besselK0_le_log_three (lt_of_lt_of_le one_pos hz1)
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    have h0 : Real.log (1 / (Real.exp t * P.dist n a b')) ≤ 0 :=
      Real.log_nonpos (by positivity) (by rw [div_le_one (by linarith)]; exact hz1)
    rw [max_eq_left h0] at hk
    linarith
  have hK0 := besselK0_nonneg (Real.exp t * P.dist n a b')
  have hbound : ∀ u v : Fin F.q, u ∈ P.sites → v ∈ P.sites → u ≠ v →
      besselK0 (Real.exp t * ‖C.x n u - C.x n v‖) ≤ 12 → ‖P.hyp.A n u v t‖ ≤ 48 * T.γ n := by
    intro u v hu hv huv hKuv
    have hK0' := besselK0_nonneg (Real.exp t * ‖C.x n u - C.x n v‖)
    have hcw : chargeWeight (P.hyp.μ n) u v ≤ 3 * T.γ n := by
      unfold chargeWeight
      rw [div_le_iff₀ (by positivity)]
      have hμμ : P.hyp.μ n u * P.hyp.μ n v ≤ (6 * Real.pi * T.γ n) ^ 2 := by
        rw [sq]
        exact mul_le_mul (hmass u hu).2 (hmass v hv).2 (hmass v hv).1.le (by positivity)
      calc Real.sqrt (P.hyp.μ n u * P.hyp.μ n v) ≤ Real.sqrt ((6 * Real.pi * T.γ n) ^ 2) :=
            Real.sqrt_le_sqrt hμμ
        _ = 6 * Real.pi * T.γ n := Real.sqrt_sq (by positivity)
        _ = 3 * T.γ n * (2 * Real.pi) := by ring
    have hcw0 : 0 ≤ chargeWeight (P.hyp.μ n) u v := by unfold chargeWeight; positivity
    set z := Real.exp t * ‖C.x n u - C.x n v‖
    set R := rankOneOp (P.hyp.w n u) (P.hyp.w n v)
    have hR : ‖R‖ ≤ 1 := by
      have := norm_rankOneOp_le (P.hyp.w n u) (P.hyp.w n v)
      rwa [P.hyp.norm_w, P.hyp.norm_w, one_mul] at this
    set c := chargeWeight (P.hyp.μ n) u v * besselK0 z
    have hc : ‖c • R‖ ≤ 3 * T.γ n * besselK0 z := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcw0 hK0')]
      calc c * ‖R‖ ≤ c * 1 := mul_le_mul_of_nonneg_left hR (mul_nonneg hcw0 hK0')
        _ ≤ 3 * T.γ n * besselK0 z := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hcw hK0'
    have hm := hmix t htP u hu v hv huv
    calc ‖P.hyp.A n u v t‖ = ‖(P.hyp.A n u v t - c • R) + c • R‖ := by rw [sub_add_cancel]
      _ ≤ ‖P.hyp.A n u v t - c • R‖ + ‖c • R‖ := norm_add_le _ _
      _ ≤ 1 * T.γ n * besselK0 z + 3 * T.γ n * besselK0 z := add_le_add hm hc
      _ = 4 * T.γ n * besselK0 z := by ring
      _ ≤ 4 * T.γ n * 12 := mul_le_mul_of_nonneg_left hKuv (by positivity)
      _ = 48 * T.γ n := by ring
  have hne : P.site a ≠ P.site b' := hib
  refine ⟨hbound _ _ (site_mem a) (site_mem b') hne hK, hbound _ _ (site_mem b') (site_mem a)
    hne.symm ?_⟩
  rw [norm_sub_rev]; exact hK

set_option maxHeartbeats 4000000 in
/-- **Top-third form bound**: on `[log w⁺ + M_L/3, hi]`, `⟪B x, x⟫ ≤ θ ‖x‖²` with `θ < 1`. -/
theorem child_top_form {b₀ Cδ : ℝ} (hb₀ : 768 * (F.q : ℝ) + 10 ≤ b₀) (hCδ : 0 ≤ Cδ) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (Real.log (wHigh P E y n) + buffer P E n / 3)
      (hi P E y n), ∃ θ < 1, ∀ x : SiteSpace F.q,
        ⟪blockOp (fun i k => block P E y b₀ Cδ n i k t) (childSites P E y) x, x⟫_ℝ ≤
          θ * ‖x‖ ^ 2 := by
  set Fs := fastSites P E y with hFsdef
  set G := childSites P E y with hGdef
  have hFs : Fs ⊆ P.sites := sitesWhere_subset P _
  have hG : G ⊆ P.sites := sitesWhere_subset P _
  have hq0 : (0 : ℝ) ≤ F.q := Nat.cast_nonneg _
  have hb0 : 0 < b₀ := by linarith
  have hNq : (Fs.card : ℝ) ≤ F.q := by
    have := Finset.card_le_univ Fs; rw [Fintype.card_fin] at this; exact_mod_cast this
  have hGq : (G.card : ℝ) ≤ F.q := by
    have := Finset.card_le_univ G; rw [Fintype.card_fin] at this; exact_mod_cast this
  have hN0 : (0 : ℝ) ≤ Fs.card := Nat.cast_nonneg _
  set Kf' : ℝ := (F.q : ℝ) ^ 2 * 48 ^ 2 * (2 * (42 * F.q + 1) / b₀) with hKf'def
  have hKf'0 : 0 ≤ Kf' := by positivity
  set Kf : ℝ := (F.q : ℝ) * Kf' with hKfdef
  have hKf0 : 0 ≤ Kf := by positivity
  set X₀ : ℝ := 120 * (48 * F.q + Kf + 1) with hX₀def
  have hd0 := ChildD0.d0_tendsto P E y hL
  have hwin_le : ∀ᶠ n in (𝔘 : Filter ℕ), lo P E y n ≤ Real.log (wHigh P E y n) := by
    have hlt := off_lt_card_le E y hy
    have hN := card_le_le_card E y
    filter_upwards [P.hyp.root_pos, P.hyp.root_anti] with n hpos hanti
    have hle : wLow P E y n ≤ wHigh P E y n :=
      root_le_of_le P hanti (by omega) (by omega) hN
    have := Real.log_le_log (hpos _ (by omega) hN) hle
    change Real.log (wLow P E y n) ≤ _ at this
    show Real.log (wLow P E y n) - 1 ≤ Real.log (wHigh P E y n)
    linarith
  filter_upwards [hwin_le, child_window_fast_range E y hL hy, fast_unit_child E y hL hy hb₀,
    norm_A_top_le hL hy, child_compF_top_ge E y hL hy,
    P.hyp.neutral (1 / 4) (by norm_num),
    eventually_buffer_ge hL X₀, eventually_buffer_le E hL one_pos,
    (isO1_iff.1 (isO1_gamma_width hL) (1 : ℝ) one_pos),
    (tendsto_order.1 hd0).2 (1 / (Cδ + 1)) (by positivity),
    hL.eventually_ge_atTop 1,
    (Filter.eventually_all_finset G).2 fun f hf =>
      isO1_iff.1 (P.hyp.mass f (hG hf)) (1 / 2) (by norm_num)]
    with n hwl hrange hunit hAtop hftop hneu hbufX hbufL hΓ hd0n hL1 hmass t ht
  have hγ := T.γ_pos n
  set L := P.width n
  set ML := buffer P E n with hMLdef
  have hL0 : 0 < L := by linarith
  have hX0 : 0 ≤ X₀ := by positivity
  have hML : X₀ ≤ ML := hbufX
  have hML0 : 0 < ML := by
    have : (0 : ℝ) < X₀ := by positivity
    linarith
  have htc : t ∈ Set.Icc (lo P E y n) (hi P E y n) := ⟨by linarith [ht.1, hwl], ht.2⟩
  obtain ⟨htP, -, -⟩ := hrange t htc
  obtain ⟨-, hRn⟩ := hunit t htc
  set M := (42 * (Fs.card : ℝ) + 1) / (T.γ n * b₀ * L / 2) with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hγM : T.γ n * M ≤ 2 * (42 * F.q + 1) / b₀ := by
    have e : T.γ n * M = 2 * (42 * (Fs.card : ℝ) + 1) / b₀ / L := by
      rw [hMdef]; field_simp
    rw [e, div_le_iff₀ hL0]
    have : 2 * (42 * (Fs.card : ℝ) + 1) / b₀ ≤ 2 * (42 * F.q + 1) / b₀ := by gcongr
    have : 0 ≤ 2 * (42 * F.q + 1) / b₀ := by positivity
    nlinarith
  have hγML : T.γ n * ML ≤ 1 := by
    have h1 : T.γ n * ML ≤ T.γ n * L := mul_le_mul_of_nonneg_left (by linarith) hγ.le
    have h2 := (le_abs_self _).trans hΓ.le
    linarith
  -- the factor
  have hd0nn : 0 ≤ d0 P E y n := by
    unfold d0
    exact mul_nonneg (inv_nonneg.2 hL0.le) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)
  set δ := Cδ * T.γ n * d0 P E y n with hδdef
  have hδ0 : 0 ≤ δ := by positivity
  have hδ : δ ≤ T.γ n * ML / 120 := by
    have h1 : Cδ * d0 P E y n ≤ 1 := by
      have : d0 P E y n * (Cδ + 1) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hd0n
      nlinarith
    have h2 : 1 ≤ ML / 120 := by rw [le_div_iff₀ (by norm_num)]; nlinarith
    calc δ = T.γ n * (Cδ * d0 P E y n) := by rw [hδdef]; ring
      _ ≤ T.γ n * (ML / 120) := mul_le_mul_of_nonneg_left (h1.trans h2) hγ.le
      _ = T.γ n * ML / 120 := by ring
  have hδ1 : δ < 1 := by nlinarith
  set c := (1 - δ)⁻¹ with hcdef
  have hc0 : 0 < c := inv_pos.2 (by linarith)
  -- the margin and the errors
  set μ := T.γ n * ML / 40 with hμdef
  set er := 48 * T.γ n * F.q + Kf * T.γ n / L with herdef
  have her : er ≤ T.γ n * ML / 120 := by
    have h1 : Kf * T.γ n / L ≤ Kf * T.γ n := by
      rw [div_le_iff₀ hL0]; nlinarith [mul_nonneg hKf0 hγ.le]
    have h2 : (48 * F.q + Kf) * T.γ n ≤ T.γ n * ML / 120 := by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left hML hγ.le]
    rw [herdef]; nlinarith
  refine ⟨c * (1 - μ + er), ?_, fun x => ?_⟩
  · rw [hcdef, inv_mul_lt_iff₀ (by linarith), mul_one]
    nlinarith
  -- per-site data
  have hsite : ∀ i ∈ G, ⟪P.hyp.A n i i t (x i), x i⟫_ℝ ≤ (1 - μ) * ‖x i‖ ^ 2 := by
    intro i hi
    have hi' := hG hi
    have hw := P.hyp.norm_w n i
    set A := P.hyp.A n i i t
    have hQA : ‖neutralProj (P.hyp.w n i) ∘L A‖ ≤ 1 / 4 := hneu t htP i hi'
    have hX : ‖neutralProj (P.hyp.w n i) ∘L A ∘L neutralProj (P.hyp.w n i)‖ ≤ 1 / 2 := by
      rw [← ContinuousLinearMap.comp_assoc]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have := CompFAux.norm_neutralProj_le' hw
      nlinarith [norm_nonneg (neutralProj (P.hyp.w n i) ∘L A)]
    have hD : IsUnit (neutralOp (P.hyp.w n i) A) := by
      rw [CompFAux.neutralOp_eq' hw]
      exact (Units.oneSub _ (by linarith)).isUnit
    obtain ⟨hsplit, hwψ⟩ := one_sub_form_split hw (fun u v => P.hyp.symm n i i t u v) hD (x i)
    set ζ := compVec (P.hyp.w n i) A
    set α := ⟪P.hyp.w n i, x i⟫_ℝ
    set ψ := x i - α • ζ with hψ
    have hζ : ‖ζ‖ ≤ 2 := by
      have := norm_zeta_le (P := P) (n := n) (i := i) (t := t) hX
      change ‖ζ‖ ≤ _ at this
      linarith
    have hcoer : (1 / 2) * ‖ψ‖ ^ 2 ≤ ⟪ψ - A ψ, ψ⟫_ℝ :=
      coer_of_neutral (hQA.trans (by norm_num)) ψ hwψ
    have hμi : 0 < P.hyp.μ n i := by
      have h := hmass i hi
      have hg : 0 < 4 * Real.pi * T.γ n := by positivity
      rw [abs_lt] at h
      have h1 : 1 / 2 < P.hyp.μ n i / (4 * Real.pi * T.γ n) := by linarith
      rw [lt_div_iff₀ hg] at h1; linarith
    have hm : chargeWeight (P.hyp.μ n) i i = P.hyp.μ n i / (2 * Real.pi) := chargeWeight_self hμi
    have hmγ : T.γ n ≤ chargeWeight (P.hyp.μ n) i i := by
      have h := hmass i hi
      have hg : 0 < 4 * Real.pi * T.γ n := by positivity
      rw [abs_lt] at h
      have h1 : 1 / 2 < P.hyp.μ n i / (4 * Real.pi * T.γ n) := by linarith
      rw [lt_div_iff₀ hg] at h1
      rw [hm, le_div_iff₀ (by positivity)]; linarith
    have hm0 : 0 < chargeWeight (P.hyp.μ n) i i := lt_of_lt_of_le hγ hmγ
    have hf := hftop t ht i hi
    have hcharge : T.γ n * (ML / 5) ≤ ⟪ζ - A ζ, ζ⟫_ℝ := by
      have e : ⟪ζ - A ζ, ζ⟫_ℝ = chargeWeight (P.hyp.μ n) i i * P.compF n i t := by
        rw [real_inner_comm]
        show _ = chargeWeight (P.hyp.μ n) i i * ((chargeWeight (P.hyp.μ n) i i)⁻¹ * _)
        rw [← mul_assoc, mul_inv_cancel₀ hm0.ne', one_mul]
        rfl
      rw [e]
      exact mul_le_mul hmγ hf (by positivity) hm0.le
    have hxn : ‖x i‖ ^ 2 ≤ 8 * α ^ 2 + 2 * ‖ψ‖ ^ 2 := by
      have hx : x i = α • ζ + ψ := by rw [hψ]; abel
      have h1 : ‖x i‖ ≤ 2 * |α| + ‖ψ‖ := by
        rw [hx]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
        nlinarith [abs_nonneg α]
      have h2 : 0 ≤ ‖x i‖ := norm_nonneg _
      have h3 : (2 * |α| + ‖ψ‖) ^ 2 ≤ 8 * α ^ 2 + 2 * ‖ψ‖ ^ 2 := by
        nlinarith [sq_abs α, sq_nonneg (2 * |α| - ‖ψ‖)]
      nlinarith
    have e2 : ⟪A (x i), x i⟫_ℝ = ‖x i‖ ^ 2 - ⟪x i - A (x i), x i⟫_ℝ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
    rw [e2, hsplit]
    have hα2 : 0 ≤ α ^ 2 := sq_nonneg α
    have hmarg : μ * ‖x i‖ ^ 2 ≤ α ^ 2 * (T.γ n * (ML / 5)) + 1 / 2 * ‖ψ‖ ^ 2 := by
      have hμ8 : μ * 8 ≤ T.γ n * (ML / 5) := by rw [hμdef]; nlinarith
      have hμ2 : μ * 2 ≤ 1 / 2 := by rw [hμdef]; nlinarith
      have hμ0 : 0 ≤ μ := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hxn hμ0, mul_le_mul_of_nonneg_left hμ8 hα2,
        mul_le_mul_of_nonneg_right hμ2 (sq_nonneg ‖ψ‖)]
    nlinarith [mul_le_mul_of_nonneg_left hcharge hα2]
  -- off-diagonal and fast couplings
  set e1 := 48 * T.γ n + Kf' * T.γ n / L with he1def
  have her1 : er = F.q * e1 := by rw [herdef, he1def, hKfdef]; ring
  have he10 : 0 ≤ e1 := by positivity
  have hcoup : ∀ i ∈ G, ∀ k ∈ G,
      |⟪(if i = k then 0 else P.hyp.A n i k t) (x k), x i⟫_ℝ +
        ⟪(rowOp (P.hyp.A n) i Fs t ∘L Ring.inverse (1 - boostOp (P.hyp.A n) (P.hyp.w n)
          (boost P b₀ n) Fs t) ∘L colOp (P.hyp.A n) Fs k t) (x k), x i⟫_ℝ| ≤
        e1 * (‖x k‖ * ‖x i‖) := by
    intro i hi k hk
    have hxx : 0 ≤ ‖x k‖ * ‖x i‖ := by positivity
    have h1 : ‖(if i = k then 0 else P.hyp.A n i k t)‖ ≤ 48 * T.γ n := by
      split_ifs with hik
      · rw [norm_zero]; positivity
      · exact (hAtop t ht.1 htP i hi k (Finset.mem_union_right _ hk) hik).1
    have hrow : ‖rowOp (P.hyp.A n) i Fs t‖ ≤ Fs.card * (48 * T.γ n) :=
      norm_rowOp_le fun f hf => (hAtop t ht.1 htP i hi f (Finset.mem_union_left _ hf)
        (ne_of_mem_child_fast E y hi hf)).1
    have hcol : ‖colOp (P.hyp.A n) Fs k t‖ ≤ Fs.card * (48 * T.γ n) :=
      norm_colOp_le fun f hf => (hAtop t ht.1 htP k hk f (Finset.mem_union_left _ hf)
        (ne_of_mem_child_fast E y hk hf)).2
    have hR := hRn
    have h2 : ‖rowOp (P.hyp.A n) i Fs t ∘L Ring.inverse (1 - boostOp (P.hyp.A n) (P.hyp.w n)
        (boost P b₀ n) Fs t) ∘L colOp (P.hyp.A n) Fs k t‖ ≤ Kf' * T.γ n / L := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
        (norm_nonneg _)).trans ?_
      have hrc : ‖rowOp (P.hyp.A n) i Fs t‖ * (‖Ring.inverse (1 - boostOp (P.hyp.A n) (P.hyp.w n)
          (boost P b₀ n) Fs t)‖ * ‖colOp (P.hyp.A n) Fs k t‖) ≤
          (Fs.card * (48 * T.γ n)) * (M * (Fs.card * (48 * T.γ n))) := by
        gcongr
      refine hrc.trans ?_
      have e : (Fs.card * (48 * T.γ n)) * (M * (Fs.card * (48 * T.γ n))) =
          (Fs.card : ℝ) ^ 2 * 48 ^ 2 * T.γ n * (T.γ n * M) := by ring
      rw [e]
      have hγM' : T.γ n * M ≤ 2 * (42 * F.q + 1) / b₀ / L := by
        have e' : T.γ n * M = 2 * (42 * (Fs.card : ℝ) + 1) / b₀ / L := by
          rw [hMdef]; field_simp
        rw [e']; gcongr
      have hN2 : (Fs.card : ℝ) ^ 2 ≤ (F.q : ℝ) ^ 2 := pow_le_pow_left₀ hN0 hNq 2
      calc (Fs.card : ℝ) ^ 2 * 48 ^ 2 * T.γ n * (T.γ n * M)
          ≤ (F.q : ℝ) ^ 2 * 48 ^ 2 * T.γ n * (2 * (42 * F.q + 1) / b₀ / L) := by gcongr
        _ = Kf' * T.γ n / L := by rw [hKf'def]; ring
    refine (abs_add_le _ _).trans ?_
    have a1 := abs_real_inner_le_norm ((if i = k then 0 else P.hyp.A n i k t) (x k)) (x i)
    have a2 := abs_real_inner_le_norm ((rowOp (P.hyp.A n) i Fs t ∘L Ring.inverse
      (1 - boostOp (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) Fs t) ∘L colOp (P.hyp.A n) Fs k t)
        (x k)) (x i)
    have b1 := ContinuousLinearMap.le_opNorm (if i = k then 0 else P.hyp.A n i k t) (x k)
    have b2 := ContinuousLinearMap.le_opNorm (rowOp (P.hyp.A n) i Fs t ∘L Ring.inverse
      (1 - boostOp (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) Fs t) ∘L colOp (P.hyp.A n) Fs k t) (x k)
    have c1 : ‖(if i = k then 0 else P.hyp.A n i k t) (x k)‖ * ‖x i‖ ≤
        48 * T.γ n * (‖x k‖ * ‖x i‖) := by
      have := mul_le_mul_of_nonneg_right (b1.trans (mul_le_mul_of_nonneg_right h1
        (norm_nonneg _))) (norm_nonneg (x i))
      linarith
    have c2 : ‖(rowOp (P.hyp.A n) i Fs t ∘L Ring.inverse (1 - boostOp (P.hyp.A n) (P.hyp.w n)
        (boost P b₀ n) Fs t) ∘L colOp (P.hyp.A n) Fs k t) (x k)‖ * ‖x i‖ ≤
        Kf' * T.γ n / L * (‖x k‖ * ‖x i‖) := by
      have := mul_le_mul_of_nonneg_right (b2.trans (mul_le_mul_of_nonneg_right h2
        (norm_nonneg _))) (norm_nonneg (x i))
      linarith
    rw [he1def]
    linarith
  -- assembly
  have hterm : ∀ i ∈ G, ∀ k ∈ G, ⟪block P E y b₀ Cδ n i k t (x k), x i⟫_ℝ =
      c * ((if i = k then ⟪P.hyp.A n i i t (x i), x i⟫_ℝ else 0) +
        (⟪(if i = k then 0 else P.hyp.A n i k t) (x k), x i⟫_ℝ +
        ⟪(rowOp (P.hyp.A n) i Fs t ∘L Ring.inverse (1 - boostOp (P.hyp.A n) (P.hyp.w n)
          (boost P b₀ n) Fs t) ∘L colOp (P.hyp.A n) Fs k t) (x k), x i⟫_ℝ)) := by
    intro i _ k _
    show ⟪(c • fastElim (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) Fs i k t) (x k), x i⟫_ℝ = _
    rw [ContinuousLinearMap.smul_apply, real_inner_smul_left]
    congr 1
    unfold fastElim
    rw [ContinuousLinearMap.add_apply, inner_add_left]
    split_ifs with hik
    · subst hik; simp
    · simp
  set S := ∑ i ∈ G, ‖x i‖ ^ 2 with hSdef
  have hS : S ≤ ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G) fun _ _ _ => sq_nonneg _
  have hsumx : (∑ i ∈ G, ‖x i‖) ^ 2 ≤ F.q * S := by
    have := sq_sum_le_card_mul_sum_sq (s := G) (f := fun i => ‖x i‖)
    calc (∑ i ∈ G, ‖x i‖) ^ 2 ≤ G.card * S := by exact_mod_cast this
      _ ≤ F.q * S := mul_le_mul_of_nonneg_right hGq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [inner_blockOp]
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => hterm i hi k hk]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq]
  set Tsum := ∑ i ∈ G, ∑ k ∈ G, (⟪(if i = k then 0 else P.hyp.A n i k t) (x k), x i⟫_ℝ +
        ⟪(rowOp (P.hyp.A n) i Fs t ∘L Ring.inverse (1 - boostOp (P.hyp.A n) (P.hyp.w n)
          (boost P b₀ n) Fs t) ∘L colOp (P.hyp.A n) Fs k t) (x k), x i⟫_ℝ) with hTdef
  have hT : Tsum ≤ er * S := by
    calc Tsum ≤ ∑ i ∈ G, ∑ k ∈ G, e1 * (‖x k‖ * ‖x i‖) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk =>
            (le_abs_self _).trans (hcoup i hi k hk)
      _ = e1 * (∑ i ∈ G, ‖x i‖) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
      _ ≤ e1 * (F.q * S) := mul_le_mul_of_nonneg_left hsumx he10
      _ = er * S := by rw [her1]; ring
  have hD : ∑ i ∈ G, (if i ∈ G then ⟪P.hyp.A n i i t (x i), x i⟫_ℝ else 0) ≤ (1 - μ) * S := by
    rw [hSdef, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => by rw [if_pos hi]; exact hsite i hi
  have hθ0 : 0 ≤ c * (1 - μ + er) := by
    have : μ ≤ 1 := by rw [hμdef]; nlinarith
    have : 0 ≤ er := by positivity
    exact mul_nonneg hc0.le (by linarith)
  have hsplit : Tsum = ∑ i ∈ G, ∑ k ∈ G, ⟪(if i = k then 0 else P.hyp.A n i k t) (x k), x i⟫_ℝ +
      ∑ i ∈ G, ∑ k ∈ G, ⟪(rowOp (P.hyp.A n) i Fs t ∘L Ring.inverse (1 - boostOp (P.hyp.A n)
        (P.hyp.w n) (boost P b₀ n) Fs t) ∘L colOp (P.hyp.A n) Fs k t) (x k), x i⟫_ℝ := by
    rw [hTdef]; simp only [Finset.sum_add_distrib]
  calc _ ≤ c * ((1 - μ) * S + er * S) := by
        rw [← hsplit]; exact mul_le_mul_of_nonneg_left (add_le_add hD hT) hc0.le
    _ = c * (1 - μ + er) * S := by ring
    _ ≤ c * (1 - μ + er) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hS hθ0

end ChildTop

end LTFixedRank
