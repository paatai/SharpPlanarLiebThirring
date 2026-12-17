import LTFixedRank.Tree.Split.ChildFields.Defs
import LTFixedRank.Tree.Split.ChildFields.FastInputs
import LTFixedRank.Tree.Split.FastResolvent

/-!
# The child construction: `child_estimates`

Paper, Section 6.3. See `Tree/Split/ChildFields/Defs.lean` for `ChildEstimates` and `EvLarge`.

`child_estimates_of` derives the four fields from the geometric bookkeeping on the child window
(`g1`–`g4`: window inside the parent window, fast–child logs `≤ l = o(L)`, fast–fast logs `O(L)`,
the chain sums `Σ_{g ≠ f} K_fg K_gk ≤ C L K_fk` and `Σ_f K_if K_fk ≤ C l K_ik`, `γ L → 0`,
`γ d⁰ → 0`) and the fast inputs (coercivity on `w_f^⊥` and completed charge vectors with boosted
gaps `≤ -c b₀ γ L`):
* `sep_far`: `lo_G ≥ lo_P` and `K` decreasing;
* `neutral`: the parent's, plus `‖fastElim - A‖ ≤ N² a² M = O(γ l · l/L)` (`fastElim_strip`);
* `diag_deriv`: the parent's, plus the `m = 1` Cauchy bound of `fastElim - A`, which is `γ o(1)`;
* `mixed`: the parent's, plus the weighted bound `norm_fastElim_sub_le` (weights `ω_f = K_fk`),
  `O(γ (l/(b₀ L) + γ l)) K_ik`;
* the factor `(1 - C_δ γ d⁰)⁻¹ = 1 + o(1)` changes everything by `o(γ)`.
The fixed-`n` part is `ChildEst.fast_package`.
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

open ChildData

namespace ChildEst

theorem mem_sitesWhere {P : TreeNode C} {p : Fin P.sites.card → Prop} [DecidablePred p]
    {x : Fin F.q} : x ∈ P.sitesWhere p ↔ ∃ a, p a ∧ P.site a = x := by
  simp [TreeNode.sitesWhere, TreeNode.siteEmb]; rfl

theorem sitesWhere_subset (P : TreeNode C) (p : Fin P.sites.card → Prop) [DecidablePred p] :
    P.sitesWhere p ⊆ P.sites := fun x hx => by
  obtain ⟨a, -, rfl⟩ := mem_sitesWhere.1 hx
  exact Finset.orderEmbOfFin_mem _ _ a

variable {P : TreeNode C} {E : WideEq P} {y : ℝ}

theorem fast_ne_child {f i : Fin F.q} (hf : f ∈ fastSites P E y) (hi : i ∈ childSites P E y) :
    f ≠ i := by
  rintro rfl
  obtain ⟨a, ha, rfl⟩ := mem_sitesWhere.1 hf
  obtain ⟨b, hb, hab⟩ := mem_sitesWhere.1 hi
  have : b = a := (P.siteEmb).injective hab
  subst this
  exact absurd (ha.trans_eq hb.symm) (lt_irrefl _)

theorem norm_rankOne_le (v w : L2) : ‖rankOneOp v w‖ ≤ ‖v‖ * ‖w‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => by
    have : rankOneOp v w x = ⟪w, x⟫_ℝ • v := rfl
    rw [this, norm_smul, Real.norm_eq_abs]
    calc |⟪w, x⟫_ℝ| * ‖v‖ ≤ ‖w‖ * ‖x‖ * ‖v‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ = ‖v‖ * ‖w‖ * ‖x‖ := by ring

theorem norm_neutralProj_le' {w : L2} (hw : ‖w‖ = 1) : ‖neutralProj w‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact norm_neutralProjE_apply_le hw x

theorem inv_one_sub_bounds {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |(1 - x)⁻¹| ≤ 2 ∧ |(1 - x)⁻¹ - 1| ≤ 2 * |x| := by
  have h1 : 1 / 2 ≤ 1 - x := by have := le_abs_self x; linarith
  have hpos : 0 < 1 - x := by linarith
  have hinv : (1 - x)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hpos (by norm_num)]; linarith
  refine ⟨by rw [abs_of_pos (inv_pos.2 hpos)]; exact hinv, ?_⟩
  have : (1 - x)⁻¹ - 1 = x * (1 - x)⁻¹ := by field_simp; ring
  rw [this, abs_mul, abs_of_pos (inv_pos.2 hpos), mul_comm 2]
  exact mul_le_mul_of_nonneg_left hinv (abs_nonneg x)


/-- `K(e^t D_{ab})`. -/
abbrev KK (C : ShallowCells F) (n : ℕ) (t : ℝ) (a b : Fin F.q) : ℝ :=
  besselK0 (Real.exp t * ‖C.x n a - C.x n b‖)

theorem KK_comm (n : ℕ) (t : ℝ) (a b : Fin F.q) : KK C n t a b = KK C n t b a := by
  simp only [KK, norm_sub_rev]

theorem KK_pos (P : TreeNode C) {n : ℕ} (t : ℝ) {a b : Fin F.q} (ha : a ∈ P.sites)
    (hb : b ∈ P.sites) (hab : a ≠ b) : 0 < KK C n t a b :=
  besselK0_pos (mul_pos (Real.exp_pos t)
    (norm_pos_iff.2 (sub_ne_zero.2 (P.hyp.pos_ne n a ha b hb hab))))

theorem eventually_mass (P : TreeNode C) : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ a ∈ P.sites,
    3 * Real.pi * T.γ n ≤ P.hyp.μ n a ∧ P.hyp.μ n a ≤ 5 * Real.pi * T.γ n := by
  refine (Filter.eventually_all_finset _).2 fun a ha => ?_
  filter_upwards [(tendsto_order.1 (P.hyp.mass a ha)).1 (-1 / 4) (by norm_num),
    (tendsto_order.1 (P.hyp.mass a ha)).2 (1 / 4) (by norm_num)] with n h1 h2
  have hγ := T.γ_pos n
  have hd : 0 < 4 * Real.pi * T.γ n := by positivity
  have e : P.hyp.μ n a = 4 * Real.pi * T.γ n * (P.hyp.μ n a / (4 * Real.pi * T.γ n)) := by
    field_simp
  have hπ := Real.pi_pos
  constructor <;> rw [e] <;> nlinarith [mul_pos hπ hγ]

theorem chargeWeight_bounds {μ : Fin F.q → ℝ} {γ : ℝ} (hγ : 0 < γ) {a b : Fin F.q}
    (ha : 3 * Real.pi * γ ≤ μ a ∧ μ a ≤ 5 * Real.pi * γ)
    (hb : 3 * Real.pi * γ ≤ μ b ∧ μ b ≤ 5 * Real.pi * γ) :
    0 ≤ chargeWeight μ a b ∧ chargeWeight μ a b ≤ 3 * γ := by
  have hπ := Real.pi_pos
  refine ⟨div_nonneg (Real.sqrt_nonneg _) (by positivity), ?_⟩
  have h0 : 0 ≤ μ a := le_trans (by positivity) ha.1
  have h0' : 0 ≤ μ b := le_trans (by positivity) hb.1
  have hs : Real.sqrt (μ a * μ b) ≤ 5 * Real.pi * γ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := mul_le_mul ha.2 hb.2 h0' (by positivity : (0 : ℝ) ≤ 5 * Real.pi * γ)
    nlinarith
  unfold chargeWeight
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem norm_chargeTerm_le (P : TreeNode C) {n : ℕ} {a b : Fin F.q} {κ : ℝ} (hκ : 0 ≤ κ)
    (ha : 3 * Real.pi * T.γ n ≤ P.hyp.μ n a ∧ P.hyp.μ n a ≤ 5 * Real.pi * T.γ n)
    (hb : 3 * Real.pi * T.γ n ≤ P.hyp.μ n b ∧ P.hyp.μ n b ≤ 5 * Real.pi * T.γ n) :
    ‖(chargeWeight (P.hyp.μ n) a b * κ) • rankOneOp (P.hyp.w n a) (P.hyp.w n b)‖ ≤
      3 * T.γ n * κ := by
  obtain ⟨hm0, hm⟩ := chargeWeight_bounds (T.γ_pos n) ha hb
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hm0 hκ)]
  have hr : ‖rankOneOp (P.hyp.w n a) (P.hyp.w n b)‖ ≤ 1 := by
    have := norm_rankOne_le (P.hyp.w n a) (P.hyp.w n b)
    rwa [P.hyp.norm_w, P.hyp.norm_w, one_mul] at this
  calc chargeWeight (P.hyp.μ n) a b * κ * ‖rankOneOp (P.hyp.w n a) (P.hyp.w n b)‖
      ≤ chargeWeight (P.hyp.μ n) a b * κ * 1 := mul_le_mul_of_nonneg_left hr (mul_nonneg hm0 hκ)
    _ ≤ 3 * T.γ n * κ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hm hκ

/-- Off the diagonal, `‖A_{ab}‖ ≤ 4γ K_{ab}` on the parent window. -/
theorem eventually_offdiag (P : TreeNode C) : ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n), ∀ a ∈ P.sites, ∀ b ∈ P.sites, a ≠ b →
      ‖P.hyp.A n a b t‖ ≤ 4 * T.γ n * KK C n t a b := by
  filter_upwards [P.hyp.mixed 1 one_pos, eventually_mass P] with n hmix hmass t ht a ha b hb hab
  have hγ := T.γ_pos n
  have hK := (KK_pos P t ha hb hab (n := n)).le
  obtain ⟨hm0, hm⟩ := chargeWeight_bounds hγ (hmass a ha) (hmass b hb)
  have h1 := hmix t ht a ha b hb hab
  have h2 : ‖(chargeWeight (P.hyp.μ n) a b * KK C n t a b) •
      rankOneOp (P.hyp.w n a) (P.hyp.w n b)‖ ≤ 3 * T.γ n * KK C n t a b := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hm0 hK)]
    have hr : ‖rankOneOp (P.hyp.w n a) (P.hyp.w n b)‖ ≤ 1 := by
      have := norm_rankOne_le (P.hyp.w n a) (P.hyp.w n b)
      rwa [P.hyp.norm_w, P.hyp.norm_w, one_mul] at this
    calc chargeWeight (P.hyp.μ n) a b * KK C n t a b * ‖rankOneOp (P.hyp.w n a) (P.hyp.w n b)‖
        ≤ chargeWeight (P.hyp.μ n) a b * KK C n t a b * 1 :=
          mul_le_mul_of_nonneg_left hr (mul_nonneg hm0 hK)
      _ ≤ 3 * T.γ n * KK C n t a b := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hm hK
  calc ‖P.hyp.A n a b t‖ ≤ ‖P.hyp.A n a b t - (chargeWeight (P.hyp.μ n) a b * KK C n t a b) •
        rankOneOp (P.hyp.w n a) (P.hyp.w n b)‖ + ‖(chargeWeight (P.hyp.μ n) a b * KK C n t a b) •
        rankOneOp (P.hyp.w n a) (P.hyp.w n b)‖ := norm_le_norm_sub_add _ _
    _ ≤ 1 * T.γ n * KK C n t a b + 3 * T.γ n * KK C n t a b := add_le_add h1 h2
    _ = 4 * T.γ n * KK C n t a b := by ring

section Package

variable {q : ℕ} {A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)} {w : Fin q → L2} {β : Fin q → ℝ}
  {Fs G : Finset (Fin q)} {K : ℝ → Fin q → Fin q → ℝ} {U s : Set ℝ}
  {γ L c b₀ la Cg Ks ρ : ℝ}

set_option maxHeartbeats 2000000 in
/-- The fast elimination at a fixed `n`, from the fast inputs, the kernel bookkeeping and the
smallness conditions. -/
theorem fast_package (hU : IsOpen U) (hsU : s ⊆ U) (hρ : 0 < ρ)
    (hγ : 0 < γ) (hL : 0 < L) (hc : 0 < c) (hb₀ : 0 < b₀) (hla : 0 ≤ la) (hCg : 0 ≤ Cg)
    (hKs : 0 ≤ Ks)
    (hA : ∀ x ∈ Fs ∪ G, ∀ y ∈ Fs ∪ G, ContDiffOn ℝ (⊤ : ℕ∞) (A x y) U)
    (hsymm : ∀ t f g (x y : L2), ⟪A f g t x, y⟫_ℝ = ⟪x, A g f t y⟫_ℝ)
    (hw : ∀ f ∈ Fs, ‖w f‖ = 1)
    (hKpos : ∀ t ∈ s, ∀ f ∈ Fs, ∀ k ∈ G, 0 < K t f k)
    (hoffFF : ∀ t ∈ s, ∀ f ∈ Fs, ∀ g ∈ Fs, f ≠ g → ‖A f g t‖ ≤ 4 * γ * K t f g)
    (hrowA : ∀ t ∈ s, ∀ i ∈ G, ∀ f ∈ Fs, ‖A i f t‖ ≤ 4 * γ * K t i f)
    (hcolA : ∀ t ∈ s, ∀ f ∈ Fs, ∀ k ∈ G, ‖A f k t‖ ≤ 4 * γ * K t f k)
    (hKl : ∀ t ∈ s, ∀ i ∈ G, ∀ f ∈ Fs, K t i f ≤ la ∧ K t f i ≤ la)
    (hKff : ∀ t ∈ s, ∀ f ∈ Fs, ∀ g ∈ Fs, f ≠ g → K t f g ≤ Cg * L)
    (hchain : ∀ t ∈ s, ∀ f ∈ Fs, ∀ k ∈ G,
      ∑ g ∈ Fs.erase f, K t f g * K t g k ≤ Cg * L * K t f k)
    (hthree : ∀ t ∈ s, ∀ i ∈ G, ∀ k ∈ G, i ≠ k →
      ∑ f ∈ Fs, K t i f * K t f k ≤ Cg * la * K t i k)
    (hder : ∀ t ∈ s, ∀ x ∈ Fs ∪ G, ∀ y ∈ Fs ∪ G, ∀ m : ℕ, 1 ≤ m →
      ‖iteratedDeriv m (A x y) t‖ ≤ Ks * γ * m.factorial * ρ⁻¹ ^ m)
    (hfast : ∀ t ∈ s,
      (∀ f ∈ Fs, ∀ x : L2, ⟪w f, x⟫_ℝ = 0 → (1 / 2) * ‖x‖ ^ 2 ≤ ⟪x - A f f t x, x⟫_ℝ) ∧
      ∃ ζ : Fin q → L2, ∀ f ∈ Fs,
        neutralProj (w f) (ζ f) = ζ f - w f ∧ neutralProj (w f) (ζ f - A f f t (ζ f)) = 0 ∧
        ‖ζ f - w f‖ ≤ 1 ∧ ⟪ζ f, ζ f - A f f t (ζ f)⟫_ℝ - β f ≤ -(c * b₀ * γ * L))
    (hs1 : c * b₀ * γ * L ≤ 1) (hs2 : 128 * (Fs.card + 1) * Cg ≤ c * b₀)
    (hs3 : 32 * (Fs.card + 1) * Cg * (γ * L) ≤ 1)
    (hs4 : 256 * (Fs.card + 1) ^ 2 * Cg ^ 2 * (γ * L) ≤ c * b₀)
    (hs5 : (Fs.card : ℝ) ^ 2 * Ks * (42 * Fs.card + 1) ≤ c * b₀ * L) :
    ∃ U' : Set ℝ, IsOpen U' ∧ s ⊆ U' ∧ U' ⊆ U ∧
      (∀ i ∈ G, ∀ k ∈ G, ContDiffOn ℝ (⊤ : ℕ∞) (fastElim A w β Fs i k) U') ∧
      (∀ t ∈ s, ∀ i ∈ G, ∀ k ∈ G, ‖fastElim A w β Fs i k t - A i k t‖ ≤
        (Fs.card : ℝ) ^ 2 * (4 * γ * la) ^ 2 * ((42 * Fs.card + 1) / (c * b₀ * γ * L))) ∧
      (∀ t ∈ s, ∀ i ∈ G, ∀ k ∈ G,
        ‖iteratedDeriv 1 (fun t => fastElim A w β Fs i k t - A i k t) t‖ ≤
          4 * (Fs.card : ℝ) ^ 4 * ((4 * γ * la) * (Ks * γ) * ((42 * Fs.card + 1) / (c * b₀ * γ * L)) +
            (4 * γ * la) ^ 2 * (Ks * γ) * ((42 * Fs.card + 1) / (c * b₀ * γ * L)) ^ 2 +
            (Ks * γ) ^ 2 * ((42 * Fs.card + 1) / (c * b₀ * γ * L))) * (24 / ρ)) ∧
      (∀ t ∈ s, ∀ i ∈ G, ∀ k ∈ G, i ≠ k → ‖fastElim A w β Fs i k t - A i k t‖ ≤
        (156 / (c * b₀ * L) + 12 * γ) * (4 * γ * (Cg * la * K t i k))) := by
  set N : ℝ := (Fs.card : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set κ := c * b₀ * γ * L with hκdef
  have hγL : 0 < γ * L := mul_pos hγ hL
  have hκ : 0 < κ := by rw [hκdef]; positivity
  set θ := 16 * γ * Cg * L with hθdef
  set η := 4 * γ * Cg * L with hηdef
  have hθ0 : 0 ≤ θ := by positivity
  have hη0 : 0 ≤ η := by positivity
  have hκe : κ = c * b₀ * (γ * L) := by rw [hκdef]; ring
  -- the smallness conditions in the form of `fastRes_structured` / `fastRes_weighted`
  have hθN : 8 * (N + 1) * θ ≤ κ := by
    rw [hκe, hθdef]
    have := mul_le_mul_of_nonneg_right hs2 hγL.le
    nlinarith
  have hηN : 8 * (N + 1) * η ≤ 1 := by rw [hηdef]; nlinarith
  have hη2N : 16 * (N + 1) ^ 2 * η ^ 2 ≤ κ := by
    rw [hκe, hηdef]
    have := mul_le_mul_of_nonneg_right hs4 hγL.le
    nlinarith
  have hθ1 : 8 * N * θ ≤ κ := by nlinarith
  have hη1 : 8 * N * η ≤ 1 := by nlinarith
  have hη21 : 16 * N ^ 2 * η ^ 2 ≤ κ := by nlinarith [sq_nonneg η]
  have hθw : 8 * θ ≤ κ := by nlinarith
  have hηw : 8 * η ≤ 1 := by nlinarith
  have hη2w : 16 * η ^ 2 ≤ κ := by nlinarith [sq_nonneg η, sq_nonneg (N + 1)]
  -- the inverse at each time
  have hζn : ∀ {ζ : Fin q → L2} {f}, f ∈ Fs → ‖ζ f - w f‖ ≤ 1 → ‖ζ f‖ ≤ 2 := fun {ζ f} hf h => by
    calc ‖ζ f‖ = ‖w f + (ζ f - w f)‖ := by rw [add_sub_cancel]
      _ ≤ ‖w f‖ + ‖ζ f - w f‖ := norm_add_le _ _
      _ ≤ 2 := by rw [hw f hf]; linarith
  have hcc0 : ∀ t ∈ s, ∀ {ζ : Fin q → L2}, (∀ f ∈ Fs, ‖ζ f - w f‖ ≤ 1) →
      ∀ f ∈ Fs, ∀ g ∈ Fs, f ≠ g → |⟪ζ f, A f g t (ζ g)⟫_ℝ| ≤ 16 * γ * K t f g := by
    intro t ht ζ hζ1 f hf g hg hfg
    calc |⟪ζ f, A f g t (ζ g)⟫_ℝ| ≤ ‖ζ f‖ * ‖A f g t (ζ g)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖ζ f‖ * (‖A f g t‖ * ‖ζ g‖) :=
          mul_le_mul_of_nonneg_left ((A f g t).le_opNorm _) (norm_nonneg _)
      _ ≤ 2 * (4 * γ * K t f g * 2) := by
          have h2 := hoffFF t ht f hf g hg hfg
          have h4 : 0 ≤ 4 * γ * K t f g := (norm_nonneg _).trans h2
          exact mul_le_mul (hζn hf (hζ1 f hf)) (mul_le_mul h2 (hζn hg (hζ1 g hg)) (norm_nonneg _)
            h4) (by positivity) zero_le_two
      _ = 16 * γ * K t f g := by ring
  have hinv : ∀ t ∈ s, IsUnit (1 - boostOp A w β Fs t) ∧
      ‖Ring.inverse (1 - boostOp A w β Fs t)‖ ≤ (42 * N + 1) / κ := by
    intro t ht
    obtain ⟨hcoer, ζ, hζ⟩ := hfast t ht
    have h := fastRes_structured (a := fun f g => A f g t) (w := w) (β := β) (Fs := Fs)
      (κ := κ) (θ := θ) (η := η) (δ₀ := 1) (hsymm t) hw hcoer ζ
      (fun f hf => ⟨(hζ f hf).1, (hζ f hf).2.1⟩) (fun f hf => (hζ f hf).2.2.2)
      (fun f hf => (hζ f hf).2.2.1)
      (fun f hf g hg hfg => (hoffFF t ht f hf g hg hfg).trans (by
        rw [hηdef]; have := hKff t ht f hf g hg hfg
        calc 4 * γ * K t f g ≤ 4 * γ * (Cg * L) := by gcongr
          _ = _ := by ring))
      (fun f hf g hg hfg => (hcc0 t ht (fun f hf => (hζ f hf).2.2.1) f hf g hg hfg).trans (by
        rw [hθdef]; have := hKff t ht f hf g hg hfg
        calc 16 * γ * K t f g ≤ 16 * γ * (Cg * L) := by gcongr
          _ = _ := by ring))
      hκ hs1 le_rfl hθ0 hη0 hθ1 hη1 hη21
    exact ⟨h.1, h.2.1⟩
  -- the strip bounds
  have hrow : ∀ t ∈ s, ∀ i ∈ G, ∀ f ∈ Fs, ‖A i f t‖ ≤ 4 * γ * la := fun t ht i hi f hf =>
    (hrowA t ht i hi f hf).trans (by have := (hKl t ht i hi f hf).1; gcongr)
  have hcol : ∀ t ∈ s, ∀ f ∈ Fs, ∀ k ∈ G, ‖A f k t‖ ≤ 4 * γ * la := fun t ht f hf k hk =>
    (hcolA t ht f hf k hk).trans (by have := (hKl t ht k hk f hf).2; gcongr)
  have hsmall : N ^ 2 * (Ks * γ) * ((42 * N + 1) / κ) ≤ 1 := by
    rw [hκdef, mul_div_assoc', div_le_one (by positivity)]
    have := mul_le_mul_of_nonneg_right hs5 hγ.le
    nlinarith
  obtain ⟨U', hU'o, hsU', hU'U, hsm, hnorm, hd⟩ := fastElim_strip (A := A) (w := w) (β := β)
    (Fs := Fs) (G := G) hU hsU hρ (by positivity : 0 ≤ 4 * γ * la) (by positivity : 0 ≤ Ks * γ)
    (by positivity : 0 ≤ (42 * N + 1) / κ) hA hrow hcol
    (fun t ht x hx y hy m hm => (hder t ht x hx y hy m hm).trans_eq (by ring))
    (fun t ht => (hinv t ht).1) (fun t ht => (hinv t ht).2) hsmall
  refine ⟨U', hU'o, hsU', hU'U, hsm, hnorm, fun t ht i hi k hk => ?_, ?_⟩
  · have := hd t ht i hi k hk 1 le_rfl
    simpa using this
  -- the weighted bound for the mixed blocks
  intro t ht i hi k hk hik
  obtain ⟨hcoer, ζ, hζ⟩ := hfast t ht
  have hW := norm_fastElim_sub_le (A := A) (w := w) (β := β) (Fs := Fs) (i := i) (k := k)
    (t := t) (κ := κ) (θ := θ) (η := η) (δ₀ := 1) (α := 4 * γ) (β' := 4 * γ)
    (θ' := fun f g => 16 * γ * K t f g) (η' := fun f g => 4 * γ * K t f g)
    (ω := fun f => K t f k) (hsymm t) hw hcoer ζ
    (fun f hf => ⟨(hζ f hf).1, (hζ f hf).2.1⟩) (fun f hf => (hζ f hf).2.2.2)
    (fun f hf => (hζ f hf).2.2.1) (fun f hf => hKpos t ht f hf k hk)
    (fun f hf g hg hfg => hoffFF t ht f hf g hg hfg)
    (fun f hf g hg hfg => hcc0 t ht (fun f hf => (hζ f hf).2.2.1) f hf g hg hfg)
    (fun f hf => by
      rw [← Finset.sum_congr rfl fun g _ => (mul_assoc (16 * γ) (K t f g) (K t g k)).symm,
        ← Finset.mul_sum]
      calc 16 * γ * ∑ g ∈ Fs.erase f, K t f g * K t g k ≤ 16 * γ * (Cg * L * K t f k) :=
            mul_le_mul_of_nonneg_left (hchain t ht f hf k hk) (by positivity)
        _ = θ * K t f k := by rw [hθdef]; ring)
    (fun f hf => by
      rw [← Finset.sum_congr rfl fun g _ => (mul_assoc (4 * γ) (K t f g) (K t g k)).symm,
        ← Finset.mul_sum]
      calc 4 * γ * ∑ g ∈ Fs.erase f, K t f g * K t g k ≤ 4 * γ * (Cg * L * K t f k) :=
            mul_le_mul_of_nonneg_left (hchain t ht f hf k hk) (by positivity)
        _ = η * K t f k := by rw [hηdef]; ring)
    hκ zero_le_one le_rfl hη0 hθw hηw hη2w (hinv t ht).1 (by positivity) (by positivity)
    (fun f hf => hcolA t ht f hf k hk)
    (fun f hf => (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      have h1 : ‖neutralProj (w f)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        fun x => by rw [one_mul]; exact norm_neutralProjE_apply_le (hw f hf) x
      calc ‖neutralProj (w f)‖ * ‖A f k t‖ ≤ 1 * (4 * γ * K t f k) :=
            mul_le_mul h1 (hcolA t ht f hf k hk) (norm_nonneg _) zero_le_one
        _ = 4 * γ * K t f k := one_mul _))
  have hS : ∑ f ∈ Fs, ‖A i f t‖ * K t f k ≤ 4 * γ * (Cg * la * K t i k) := by
    calc ∑ f ∈ Fs, ‖A i f t‖ * K t f k ≤ ∑ f ∈ Fs, 4 * γ * (K t i f * K t f k) :=
          Finset.sum_le_sum fun f hf => by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hrowA t ht i hi f hf) (hKpos t ht f hf k hk).le
      _ = 4 * γ * ∑ f ∈ Fs, K t i f * K t f k := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * γ * (Cg * la * K t i k) :=
          mul_le_mul_of_nonneg_left (hthree t ht i hi k hk hik) (by positivity)
  have hcoef : 13 / κ * (4 * γ + (1 + 6 * η) * (4 * γ)) + 3 * (4 * γ) ≤
      156 / (c * b₀ * L) + 12 * γ := by
    have h6 : 4 * γ + (1 + 6 * η) * (4 * γ) ≤ 12 * γ := by nlinarith
    have he : 13 / κ * (12 * γ) = 156 / (c * b₀ * L) := by
      rw [hκdef]; field_simp; ring
    have := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 13 / κ)
    linarith
  have hS0 : 0 ≤ ∑ f ∈ Fs, ‖A i f t‖ * K t f k :=
    Finset.sum_nonneg fun f hf => mul_nonneg (norm_nonneg _) (hKpos t ht f hf k hk).le
  calc ‖fastElim A w β Fs i k t - A i k t‖
      ≤ (13 / κ * (4 * γ + (1 + 6 * η) * (4 * γ)) + 3 * (4 * γ)) *
          ∑ f ∈ Fs, ‖A i f t‖ * K t f k := hW
    _ ≤ (156 / (c * b₀ * L) + 12 * γ) * (4 * γ * (Cg * la * K t i k)) :=
        mul_le_mul hcoef hS hS0 (by positivity)

end Package

end ChildEst


open ChildEst

variable {P : TreeNode C} {E : WideEq P} {y : ℝ}

section Assembly

variable (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop)
include hL

set_option maxHeartbeats 4000000 in
/-- `child_estimates` from the geometric bookkeeping `g1`–`g4` and the fast inputs `fi` on the
child window. -/
theorem child_estimates_of
    (g1 : ∀ᶠ n in (𝔘 : Filter ℕ), P.hyp.lo n ≤ lo P E y n ∧ hi P E y n ≤ P.hyp.hi n)
    (g2 : ∃ l : ℕ → ℝ, IsO1 (fun n => l n / P.width n) ∧ ∃ Cg : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ),
      ∀ t ∈ Set.Icc (lo P E y n) (hi P E y n),
      (∀ i ∈ childSites P E y, ∀ f ∈ fastSites P E y, KK C n t i f ≤ l n) ∧
      (∀ f ∈ fastSites P E y, ∀ g ∈ fastSites P E y, f ≠ g → KK C n t f g ≤ Cg * P.width n) ∧
      (∀ f ∈ fastSites P E y, ∀ k ∈ childSites P E y,
        ∑ g ∈ (fastSites P E y).erase f, KK C n t f g * KK C n t g k ≤
          Cg * P.width n * KK C n t f k) ∧
      (∀ i ∈ childSites P E y, ∀ k ∈ childSites P E y, i ≠ k →
        ∑ f ∈ fastSites P E y, KK C n t i f * KK C n t f k ≤ Cg * l n * KK C n t i k))
    (g3 : IsO1 fun n => T.γ n * P.width n)
    (g4 : IsO1 fun n => T.γ n * d0 P E y n)
    (fi : ∃ c > 0, ∃ B : ℝ, ∀ b₀ ≥ B, ∀ᶠ n in (𝔘 : Filter ℕ),
      ∀ t ∈ Set.Icc (lo P E y n) (hi P E y n),
      (∀ f ∈ fastSites P E y, ∀ x : L2, ⟪P.hyp.w n f, x⟫_ℝ = 0 →
        (1 / 2) * ‖x‖ ^ 2 ≤ ⟪x - P.hyp.A n f f t x, x⟫_ℝ) ∧
      ∃ ζ : Fin F.q → L2, ∀ f ∈ fastSites P E y,
        neutralProj (P.hyp.w n f) (ζ f) = ζ f - P.hyp.w n f ∧
        neutralProj (P.hyp.w n f) (ζ f - P.hyp.A n f f t (ζ f)) = 0 ∧
        ‖ζ f - P.hyp.w n f‖ ≤ 1 ∧
        ⟪ζ f, ζ f - P.hyp.A n f f t (ζ f)⟫_ℝ - boost P b₀ n f ≤
          -(c * b₀ * T.γ n * P.width n)) :
    EvLarge fun b₀ Cδ _ => ChildEstimates P E y b₀ Cδ := by
  obtain ⟨l, hl, Cg, hgeo⟩ := g2
  obtain ⟨c, hc, B₀, hfi⟩ := fi
  obtain ⟨Ks0, ρ, hρ, hstrip⟩ := P.hyp.strip
  set Fs := fastSites P E y with hFs
  set G := childSites P E y with hG
  set N : ℝ := (Fs.card : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set Ks := max Ks0 0 with hKs
  have hKs0 : 0 ≤ Ks := le_max_right _ _
  set Cg' := |Cg| with hCg'
  have hCg0 : 0 ≤ Cg' := abs_nonneg _
  have hFsub : Fs ⊆ P.sites := ChildEst.sitesWhere_subset P _
  have hGsub : G ⊆ P.sites := ChildEst.sitesWhere_subset P _
  refine ⟨max (max B₀ 1) (128 * (N + 1) * Cg' / c), fun b₀ hb₀ =>
    ⟨0, fun Cδ _ => ⟨0, fun _ _ => ?_⟩⟩⟩
  have hb₀B : B₀ ≤ b₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hb₀
  have hb₀1 : 1 ≤ b₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb₀
  have hb₀0 : 0 < b₀ := by linarith
  have hcb : 0 < c * b₀ := mul_pos hc hb₀0
  have hs2 : 128 * (N + 1) * Cg' ≤ c * b₀ := by
    have := le_trans (le_max_right _ _) hb₀
    rw [div_le_iff₀ hc] at this; linarith
  -- the small quantities
  have hu : Tendsto (fun n => |l n| / P.width n) (𝔘 : Filter ℕ) (𝓝 0) := by
    have h := hl.abs
    rw [abs_zero] at h
    refine h.congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    rw [abs_div, abs_of_pos hn]
  have hv : Tendsto (fun n => (P.width n)⁻¹) (𝔘 : Filter ℕ) (𝓝 0) := hL.inv_tendsto_atTop
  have hx : Tendsto (fun n => Cδ * T.γ n * d0 P E y n) (𝔘 : Filter ℕ) (𝓝 0) := by
    have := g4.const_mul Cδ
    rw [mul_zero] at this
    exact this.congr fun n => by ring
  have hxa : Tendsto (fun n => |Cδ * T.γ n * d0 P E y n|) (𝔘 : Filter ℕ) (𝓝 0) := by
    have := hx.abs; rwa [abs_zero] at this
  -- the package, eventually
  have hpack : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < P.width n ∧
      (P.hyp.lo n ≤ lo P E y n ∧ hi P E y n ≤ P.hyp.hi n) ∧
      ∃ U₀ : Set ℝ, IsOpen U₀ ∧
      (∀ i ∈ P.sites, ∀ k ∈ P.sites, ContDiffOn ℝ ⊤ (P.hyp.A n i k) U₀) ∧
      ∃ U' : Set ℝ, IsOpen U' ∧ Set.Icc (lo P E y n) (hi P E y n) ⊆ U' ∧ U' ⊆ U₀ ∧
      (∀ i ∈ G, ∀ k ∈ G, ContDiffOn ℝ (⊤ : ℕ∞)
        (fastElim (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) Fs i k) U') ∧
      (∀ t ∈ Set.Icc (lo P E y n) (hi P E y n), ∀ i ∈ G, ∀ k ∈ G,
        ‖fastElim (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) Fs i k t - P.hyp.A n i k t‖ ≤
        N ^ 2 * (4 * T.γ n * |l n|) ^ 2 *
          ((42 * N + 1) / (c * b₀ * T.γ n * P.width n))) ∧
      (∀ t ∈ Set.Icc (lo P E y n) (hi P E y n), ∀ i ∈ G, ∀ k ∈ G,
        ‖iteratedDeriv 1 (fun t => fastElim (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) Fs i k t -
          P.hyp.A n i k t) t‖ ≤
          4 * N ^ 4 * ((4 * T.γ n * |l n|) * (Ks * T.γ n) *
              ((42 * N + 1) / (c * b₀ * T.γ n * P.width n)) +
            (4 * T.γ n * |l n|) ^ 2 * (Ks * T.γ n) *
              ((42 * N + 1) / (c * b₀ * T.γ n * P.width n)) ^ 2 +
            (Ks * T.γ n) ^ 2 * ((42 * N + 1) / (c * b₀ * T.γ n * P.width n))) * (24 / ρ)) ∧
      (∀ t ∈ Set.Icc (lo P E y n) (hi P E y n), ∀ i ∈ G, ∀ k ∈ G, i ≠ k →
        ‖fastElim (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) Fs i k t - P.hyp.A n i k t‖ ≤
        (156 / (c * b₀ * P.width n) + 12 * T.γ n) *
          (4 * T.γ n * (Cg' * |l n| * KK C n t i k))) := by
    have hγL0 := (tendsto_order.1 g3).2
    filter_upwards [hL.eventually_gt_atTop 0, g1, hgeo, hfi b₀ hb₀B, eventually_offdiag P,
      P.hyp.smooth, hstrip,
      hγL0 (1 / (c * b₀)) (by positivity),
      hγL0 (1 / (32 * (N + 1) * Cg' + 1)) (by positivity),
      hγL0 (c * b₀ / (256 * (N + 1) ^ 2 * Cg' ^ 2 + 1)) (by positivity),
      hL.eventually_ge_atTop (N ^ 2 * Ks * (42 * N + 1) / (c * b₀))]
      with n hLn hwin hgeo hfi hoff hsm hstr h1 h3 h4 h5
    have hγ := T.γ_pos n
    have hγL : 0 < T.γ n * P.width n := mul_pos hγ hLn
    have hsub : Set.Icc (lo P E y n) (hi P E y n) ⊆ Set.Icc (P.hyp.lo n) (P.hyp.hi n) :=
      Set.Icc_subset_Icc hwin.1 hwin.2
    obtain ⟨U₀, hU₀o, hU₀s, hsm⟩ := hsm
    have hsU : Set.Icc (lo P E y n) (hi P E y n) ⊆ U₀ := fun t ht => hU₀s (hsub ht)
    have hFG : ∀ x ∈ Fs ∪ G, x ∈ P.sites := fun x hx => by
      rcases Finset.mem_union.1 hx with h | h
      exacts [hFsub h, hGsub h]
    refine ⟨hLn, hwin, U₀, hU₀o, hsm, ?_⟩
    refine fast_package (A := P.hyp.A n) (w := P.hyp.w n) (β := boost P b₀ n) (Fs := Fs) (G := G)
      (K := fun t a b => KK C n t a b) hU₀o hsU hρ hγ hLn hc hb₀0 (abs_nonneg _) hCg0 hKs0
      (fun x hx y hy => (hsm x (hFG x hx) y (hFG y hy)).of_le le_top)
      (fun t f g x z => P.hyp.symm n f g t x z) (fun f _ => P.hyp.norm_w n f)
      (fun t _ f hf k hk => KK_pos P t (hFsub hf) (hGsub hk) (fast_ne_child hf hk))
      (fun t ht f hf g hg hfg => hoff t (hsub ht) f (hFsub hf) g (hFsub hg) hfg)
      (fun t ht i hi f hf => hoff t (hsub ht) i (hGsub hi) f (hFsub hf)
        (fast_ne_child hf hi).symm)
      (fun t ht f hf k hk => hoff t (hsub ht) f (hFsub hf) k (hGsub hk) (fast_ne_child hf hk))
      (fun t ht i hi f hf => ⟨((hgeo t ht).1 i hi f hf).trans (le_abs_self _),
        (KK_comm n t f i).trans_le (((hgeo t ht).1 i hi f hf).trans (le_abs_self _))⟩)
      (fun t ht f hf g hg hfg => ((hgeo t ht).2.1 f hf g hg hfg).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) hLn.le))
      (fun t ht f hf k hk => ((hgeo t ht).2.2.1 f hf k hk).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hLn.le)
          (KK_pos P t (hFsub hf) (hGsub hk) (fast_ne_child hf hk)).le))
      (fun t ht i hi k hk hik => ((hgeo t ht).2.2.2 i hi k hk hik).trans
        (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (abs_mul Cg (l n)).le)
          (KK_pos P t (hGsub hi) (hGsub hk) hik).le))
      (fun t ht x hx z hz m hm => ((hstr t (hsub ht) x (hFG x hx) z (hFG z hz)).2 m hm).trans
        (by gcongr; exact le_max_left _ _))
      hfi ?_ hs2 ?_ ?_ ?_
    · have := mul_lt_mul_of_pos_left h1 hcb
      rw [mul_one_div_cancel hcb.ne'] at this
      nlinarith
    · have hd : 0 < 32 * (N + 1) * Cg' + 1 := by positivity
      have := mul_lt_mul_of_pos_left h3 hd
      rw [mul_one_div_cancel hd.ne'] at this
      nlinarith
    · have hd : 0 < 256 * (N + 1) ^ 2 * Cg' ^ 2 + 1 := by positivity
      have := mul_lt_mul_of_pos_left h4 hd
      rw [mul_div_cancel₀ _ hd.ne'] at this
      nlinarith
    · rw [div_le_iff₀ hcb] at h5; linarith

  have hσ : ∀ᶠ n in (𝔘 : Filter ℕ), |Cδ * T.γ n * d0 P E y n| ≤ 1 / 2 :=
    ((tendsto_order.1 hxa).2 (1 / 2) (by norm_num)).mono fun n h => h.le
  have hblock : ∀ n i k, block P E y b₀ Cδ n i k = fun t => (1 - Cδ * T.γ n * d0 P E y n)⁻¹ •
      fastElim (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) Fs i k t := fun _ _ _ => rfl
  have hR1 : ∀ n a b, ‖rankOneOp (P.hyp.w n a) (P.hyp.w n b)‖ ≤ 1 := fun n a b => by
    have := norm_rankOne_le (P.hyp.w n a) (P.hyp.w n b)
    rwa [P.hyp.norm_w, P.hyp.norm_w, one_mul] at this
  -- the error functions
  have hΦn : Tendsto (fun n => 16 * N ^ 2 * (42 * N + 1) / (c * b₀) * (T.γ n * P.width n) *
      (|l n| / P.width n) ^ 2) (𝔘 : Filter ℕ) (𝓝 0) := by
    have h := (g3.mul (hu.pow 2)).const_mul (16 * N ^ 2 * (42 * N + 1) / (c * b₀))
    rw [show 16 * N ^ 2 * (42 * N + 1) / (c * b₀) * (0 * 0 ^ 2) = (0 : ℝ) by ring] at h
    exact h.congr fun n => by ring
  set Φd : ℕ → ℝ := fun n => 4 * N ^ 4 * (24 / ρ) * (4 * Ks * (42 * N + 1) / (c * b₀) *
      (|l n| / P.width n) + 16 * Ks * (42 * N + 1) ^ 2 / (c * b₀) ^ 2 * (|l n| / P.width n) ^ 2 +
      Ks ^ 2 * (42 * N + 1) / (c * b₀) * (P.width n)⁻¹) with hΦd
  have hΦd0 : Tendsto (fun n => 2 * Φd n + 5 * |Cδ * T.γ n * d0 P E y n|)
      (𝔘 : Filter ℕ) (𝓝 0) := by
    have h := (((((hu.const_mul (4 * Ks * (42 * N + 1) / (c * b₀))).add
      ((hu.pow 2).const_mul (16 * Ks * (42 * N + 1) ^ 2 / (c * b₀) ^ 2))).add
      (hv.const_mul (Ks ^ 2 * (42 * N + 1) / (c * b₀)))).const_mul
      (4 * N ^ 4 * (24 / ρ))).const_mul 2).add (hxa.const_mul 5)
    simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at h
    exact h
  set Φm : ℕ → ℝ := fun n => 4 * Cg' * (156 / (c * b₀) * (|l n| / P.width n) +
      12 * (T.γ n * P.width n) * (|l n| / P.width n)) with hΦm
  have hΦm0 : Tendsto (fun n => 2 * Φm n + 6 * |Cδ * T.γ n * d0 P E y n|)
      (𝔘 : Filter ℕ) (𝓝 0) := by
    have h := (((((hu.const_mul (156 / (c * b₀))).add ((g3.mul hu).const_mul 12)).const_mul
      (4 * Cg')).const_mul 2).add (hxa.const_mul 6))
    simp only [mul_zero, add_zero] at h
    refine h.congr fun n => ?_
    simp only [hΦm]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- sep_far
    intro ε hε
    filter_upwards [P.hyp.sep_far ε hε, g1] with n h hw i hi k hk hik
    refine le_trans ?_ (h i (hGsub hi) k (hGsub hk) hik)
    have hD : 0 < ‖C.x n i - C.x n k‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 (P.hyp.pos_ne n i (hGsub hi) k (hGsub hk) hik))
    exact mul_le_mul_of_nonneg_left (besselK0_antitoneOn (Set.mem_Ioi.2 (by positivity))
      (Set.mem_Ioi.2 (by positivity)) (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hw.1)
        hD.le)) (T.γ_pos n).le
  · -- neutral
    intro ε hε
    filter_upwards [hpack, hσ, P.hyp.neutral (ε / 4) (by positivity),
      (tendsto_order.1 hΦn).2 (ε / 4) (by positivity)] with n hp hx hneu hΦ t ht i hi
    obtain ⟨hLn, hwin, U₀, -, -, U', -, -, -, -, hnorm, -, -⟩ := hp
    have hγ := T.γ_pos n
    obtain ⟨hσ2, -⟩ := inv_one_sub_bounds hx
    have hsub : t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n) := ⟨hwin.1.trans ht.1, ht.2.trans hwin.2⟩
    set El := fastElim (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) Fs i i t
    set Q := neutralProj (P.hyp.w n i)
    show ‖Q ∘L ((1 - Cδ * T.γ n * d0 P E y n)⁻¹ • El)‖ ≤ ε
    have hQ : ‖Q‖ ≤ 1 := norm_neutralProj_le' (P.hyp.norm_w n i)
    have he : Q ∘L El = Q ∘L P.hyp.A n i i t + Q ∘L (El - P.hyp.A n i i t) := by
      rw [← ContinuousLinearMap.comp_add, add_sub_cancel]
    have hEA := hnorm t ht i hi i hi
    have hid : N ^ 2 * (4 * T.γ n * |l n|) ^ 2 * ((42 * N + 1) / (c * b₀ * T.γ n * P.width n)) =
        16 * N ^ 2 * (42 * N + 1) / (c * b₀) * (T.γ n * P.width n) *
          (|l n| / P.width n) ^ 2 := by
      field_simp; ring
    have h1 : ‖Q ∘L El‖ ≤ ε / 4 + ε / 4 := by
      rw [he]
      refine (norm_add_le _ _).trans (add_le_add (hneu t hsub i (hGsub hi)) ?_)
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      calc ‖Q‖ * ‖El - P.hyp.A n i i t‖ ≤ 1 * ‖El - P.hyp.A n i i t‖ :=
            mul_le_mul_of_nonneg_right hQ (norm_nonneg _)
        _ ≤ ε / 4 := by rw [one_mul]; exact hEA.trans (hid ▸ hΦ.le)
    rw [ContinuousLinearMap.comp_smul, norm_smul, Real.norm_eq_abs]
    calc |(1 - Cδ * T.γ n * d0 P E y n)⁻¹| * ‖Q ∘L El‖ ≤ 2 * (ε / 4 + ε / 4) :=
          mul_le_mul hσ2 h1 (norm_nonneg _) zero_le_two
      _ = ε := by ring
  · -- mixed
    intro ε hε
    filter_upwards [hpack, hσ, P.hyp.mixed (ε / 4) (by positivity), eventually_mass P,
      (tendsto_order.1 hΦm0).2 (ε / 2) (by positivity)] with n hp hx hmix hmass hΦ t ht i hi k hk hik
    obtain ⟨hLn, hwin, U₀, -, -, U', -, -, -, -, -, -, hw⟩ := hp
    have hγ := T.γ_pos n
    obtain ⟨hσ2, hσ1⟩ := inv_one_sub_bounds hx
    have hsub : t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n) := ⟨hwin.1.trans ht.1, ht.2.trans hwin.2⟩
    have hK := (KK_pos P t (hGsub hi) (hGsub hk) hik (n := n))
    set Kik := KK C n t i k with hKik
    set El := fastElim (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) Fs i k t
    set X := (chargeWeight (P.hyp.μ n) i k * besselK0 (Real.exp t * ‖C.x n i - C.x n k‖)) •
      rankOneOp (P.hyp.w n i) (P.hyp.w n k) with hX
    set σ := (1 - Cδ * T.γ n * d0 P E y n)⁻¹
    show ‖σ • El - X‖ ≤ ε * T.γ n * Kik
    have hdec : σ • El - X = σ • (P.hyp.A n i k t - X) + σ • (El - P.hyp.A n i k t) +
        (σ - 1) • X := by
      module
    have hXn : ‖X‖ ≤ 3 * T.γ n * Kik :=
      norm_chargeTerm_le P hK.le (hmass i (hGsub hi)) (hmass k (hGsub hk))
    have hm := hmix t hsub i (hGsub hi) k (hGsub hk) hik
    have hext : ‖El - P.hyp.A n i k t‖ ≤ T.γ n * Kik * Φm n := by
      refine (hw t ht i hi k hk hik).trans_eq ?_
      rw [hΦm]; field_simp; ring
    rw [hdec]
    calc ‖σ • (P.hyp.A n i k t - X) + σ • (El - P.hyp.A n i k t) + (σ - 1) • X‖
        ≤ ‖σ • (P.hyp.A n i k t - X)‖ + ‖σ • (El - P.hyp.A n i k t)‖ + ‖(σ - 1) • X‖ :=
          norm_add₃_le
      _ = |σ| * ‖P.hyp.A n i k t - X‖ + |σ| * ‖El - P.hyp.A n i k t‖ + |σ - 1| * ‖X‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ 2 * (ε / 4 * T.γ n * Kik) + 2 * (T.γ n * Kik * Φm n) +
            2 * |Cδ * T.γ n * d0 P E y n| * (3 * T.γ n * Kik) := by
          exact add_le_add (add_le_add (mul_le_mul hσ2 hm (norm_nonneg _) zero_le_two)
            (mul_le_mul hσ2 hext (norm_nonneg _) zero_le_two))
            (mul_le_mul hσ1 hXn (norm_nonneg _) (by positivity))
      _ = T.γ n * Kik * (ε / 2 + (2 * Φm n + 6 * |Cδ * T.γ n * d0 P E y n|)) := by ring
      _ ≤ T.γ n * Kik * (ε / 2 + ε / 2) := by gcongr
      _ = ε * T.γ n * Kik := by ring
  · -- diag_deriv
    intro ε hε
    filter_upwards [hpack, hσ, P.hyp.diag_deriv (ε / 4) (by positivity), eventually_mass P,
      (tendsto_order.1 hΦd0).2 (ε / 2) (by positivity)]
      with n hp hx hdd hmass hΦ t ht i hi
    obtain ⟨hLn, hwin, U₀, hU₀o, hsm, U', hU'o, hsU', hU'U, hsmE, -, hder, -⟩ := hp
    have hγ := T.γ_pos n
    obtain ⟨hσ2, hσ1⟩ := inv_one_sub_bounds hx
    have hsub : t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n) := ⟨hwin.1.trans ht.1, ht.2.trans hwin.2⟩
    set σ := (1 - Cδ * T.γ n * d0 P E y n)⁻¹
    set El := fastElim (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) Fs i i
    have hE : DifferentiableAt ℝ El t :=
      ((hsmE i hi i hi).differentiableOn (by simp)).differentiableAt (hU'o.mem_nhds (hsU' ht))
    have hA : DifferentiableAt ℝ (P.hyp.A n i i) t :=
      ((hsm i (hGsub hi) i (hGsub hi)).differentiableOn (by simp)).differentiableAt
        (hU₀o.mem_nhds (hU'U (hsU' ht)))
    have hd : deriv (block P E y b₀ Cδ n i i) t =
        σ • (deriv (P.hyp.A n i i) t + iteratedDeriv 1 (fun t => El t - P.hyp.A n i i t) t) := by
      rw [hblock, show (fun t => σ • El t) = σ • El from rfl, deriv_const_smul _ hE, iteratedDeriv_one,
        show (fun t => El t - P.hyp.A n i i t) = El - P.hyp.A n i i from rfl, deriv_sub hE hA,
        add_sub_cancel]
    set Y := (P.hyp.μ n i / (2 * Real.pi)) • rankOneOp (P.hyp.w n i) (P.hyp.w n i)
    set D1 := iteratedDeriv 1 (fun t => El t - P.hyp.A n i i t) t
    rw [hd]
    have hdec : σ • (deriv (P.hyp.A n i i) t + D1) + Y =
        σ • (deriv (P.hyp.A n i i) t + Y) + σ • D1 + (1 - σ) • Y := by
      module
    have hπ := Real.pi_pos
    have hY : ‖Y‖ ≤ 5 / 2 * T.γ n := by
      have hμ := hmass i (hGsub hi)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (le_trans (by positivity) hμ.1)
        (by positivity))]
      calc P.hyp.μ n i / (2 * Real.pi) * ‖rankOneOp (P.hyp.w n i) (P.hyp.w n i)‖
          ≤ P.hyp.μ n i / (2 * Real.pi) * 1 := mul_le_mul_of_nonneg_left (hR1 n i i)
            (div_nonneg (le_trans (by positivity) hμ.1) (by positivity))
        _ ≤ 5 / 2 * T.γ n := by
            rw [mul_one, div_le_iff₀ (by positivity)]; nlinarith
    have hD1 : ‖D1‖ ≤ T.γ n * Φd n := by
      refine (hder t ht i hi i hi).trans_eq ?_
      rw [hΦd]; field_simp; ring
    rw [hdec]
    calc ‖σ • (deriv (P.hyp.A n i i) t + Y) + σ • D1 + (1 - σ) • Y‖
        ≤ ‖σ • (deriv (P.hyp.A n i i) t + Y)‖ + ‖σ • D1‖ + ‖(1 - σ) • Y‖ := norm_add₃_le
      _ = |σ| * ‖deriv (P.hyp.A n i i) t + Y‖ + |σ| * ‖D1‖ + |σ - 1| * ‖Y‖ := by
          simp only [norm_smul, Real.norm_eq_abs, abs_sub_comm 1 σ]
      _ ≤ 2 * (ε / 4 * T.γ n) + 2 * (T.γ n * Φd n) +
            2 * |Cδ * T.γ n * d0 P E y n| * (5 / 2 * T.γ n) := by
          exact add_le_add (add_le_add
            (mul_le_mul hσ2 (hdd t hsub i (hGsub hi)) (norm_nonneg _) zero_le_two)
            (mul_le_mul hσ2 hD1 (norm_nonneg _) zero_le_two))
            (mul_le_mul hσ1 hY (norm_nonneg _) (by positivity))
      _ = T.γ n * (ε / 2 + (2 * Φd n + 5 * |Cδ * T.γ n * d0 P E y n|)) := by ring
      _ ≤ T.γ n * (ε / 2 + ε / 2) := by gcongr
      _ = ε * T.γ n := by ring

section Final

variable (hy : y ∈ Finset.univ.image E.l)
include hy

/-- `child_estimates`, from `child_estimates_of` with the geometry of `ChildFields/Geometry.lean`
and the fast inputs of `ChildFields/FastInputs.lean`. -/
theorem child_estimates : EvLarge fun b₀ Cδ C' => ChildEstimates P E y b₀ Cδ := by
  obtain ⟨-, -, B, hfi⟩ := fast_inputs_estimates (P := P) (E := E) (y := y) hL hy
  exact child_estimates_of hL (ChildGeom.child_window_le E y hL hy)
    (ChildGeom.child_bessel_bounds E y hL hy) (ChildGeom.isO1_gamma_width hL)
    (ChildGeom.isO1_gamma_d0 E y hL hy) ⟨1 / 2, by norm_num, B, hfi⟩

end Final

end Assembly

end LTFixedRank
