import LTFixedRank.Tree.Split.ChildStrip
import LTFixedRank.Tree.Split.CompletedInverse

/-!
# The boosted fast resolvent with the charge/neutral split

At a fixed time, for blocks `a_fg`, unit charge vectors `w_f`, boosts `β_f` and a set `Fs` of fast
sites, `X = 1 - [a_fg + δ_fg β_f |w_f⟩⟨w_f|]_{Fs}` (`fastX`, the identity off `Fs`).

`fastRes_structured`: if the neutral parts are coercive (`⟪x - a_ff x, x⟫ ≥ ‖x‖²/2` on `w_f^⊥`),
the completed charge vectors `ζ_f` have boosted charge gaps `s_f♯ = ⟪ζ_f, (1 - a_ff) ζ_f⟫ - β_f ≤ -κ`,
`‖ζ_f - w_f‖ ≤ δ₀`, and the couplings are small (`|⟪ζ_f, a_fg ζ_g⟫| ≤ θ`, `‖a_fg‖ ≤ η`), then `X`
is invertible with `‖X⁻¹‖ ≤ (42 N + 1)/κ` (`N = |Fs|`) and the charge/neutral bilinear bound
`|⟪u, X⁻¹ v⟫| ≤ (5N/κ) (χ(u) + ε ν(u)) (χ(v) + ε ν(v)) + 3N ν(u) ν(v)`, `ε = δ₀ + 6Nη`, with the
charge and neutral norms `χ`, `ν`.

Proof: in the completed coordinates `x_f = c_f ζ_f + ψ_f` (`c_f = ⟪w_f, x_f⟫`, `ψ_f ⊥ w_f`), the
charge equation `⟪ζ_f, (X x)_f⟫ = s_f♯ c_f + couplings` and the neutral equation
`⟪ψ_f, (X x)_f⟫ ≥ ‖ψ_f‖²/2 + couplings` give the a priori bounds of the coordinates by `X x`
(an explicit Schur complement onto the charges); invertibility follows from symmetry and
the lower bound.
-/

open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

variable {q : ℕ}

private theorem np_apply (w x : L2) : neutralProj w x = x - ⟪w, x⟫_ℝ • w := rfl

private theorem ro_apply (v w x : L2) : rankOneOp v w x = ⟪w, x⟫_ℝ • v := rfl

private theorem np_norm_le {w : L2} (hw : ‖w‖ = 1) (x : L2) : ‖neutralProj w x‖ ≤ ‖x‖ :=
  norm_neutralProjE_apply_le hw x

private theorem bo_apply (A : Fin q → Fin q → L2 →L[ℝ] L2) (G : Finset (Fin q))
    (x : SiteSpace q) (i : Fin q) :
    blockOp A G x i = if i ∈ G then ∑ k ∈ G, A i k (x k) else 0 := by
  simp only [blockOp, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply]
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  calc _ = ∑ a ∈ G, ∑ c ∈ G, Pi.single (M := fun _ : Fin q => L2) a (A a c (x c)) i :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => rfl
    _ = _ := by
      simp only [Pi.single_apply]
      split_ifs with hi
      · rw [Finset.sum_eq_single_of_mem i hi]
        · simp
        · intro a _ ha
          exact Finset.sum_eq_zero fun c _ => by simp [Ne.symm ha]
      · exact Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun c _ => by
          have : i ≠ a := fun h => hi (h ▸ ha)
          simp [this]

/-- The charge norm `(Σ_{f ∈ Fs} ⟪w_f, u_f⟫²)^{1/2}`. -/
def chargeNorm (w : Fin q → L2) (Fs : Finset (Fin q)) (u : SiteSpace q) : ℝ :=
  Real.sqrt (∑ f ∈ Fs, ⟪w f, u f⟫_ℝ ^ 2)

/-- The neutral norm `(Σ_{f ∈ Fs} ‖Q_f u_f‖²)^{1/2}`. -/
def neutralNorm (w : Fin q → L2) (Fs : Finset (Fin q)) (u : SiteSpace q) : ℝ :=
  Real.sqrt (∑ f ∈ Fs, ‖neutralProj (w f) (u f)‖ ^ 2)

/-- The boosted fast block `X = 1 - [a_fg + δ_fg β_f |w_f⟩⟨w_f|]_{Fs}`. -/
def fastX (a : Fin q → Fin q → L2 →L[ℝ] L2) (w : Fin q → L2) (β : Fin q → ℝ)
    (Fs : Finset (Fin q)) : SiteSpace q →L[ℝ] SiteSpace q :=
  1 - blockOp (fun i k => a i k + if i = k then β i • rankOneOp (w i) (w i) else 0) Fs

/-- The boosted site operator `X_f = 1 - a_ff - β_f |w_f⟩⟨w_f|`. -/
def siteX (A : L2 →L[ℝ] L2) (w : L2) (β : ℝ) : L2 →L[ℝ] L2 := 1 - A - β • rankOneOp w w

theorem chargeNorm_nonneg (w : Fin q → L2) (Fs : Finset (Fin q)) (u : SiteSpace q) :
    0 ≤ chargeNorm w Fs u := Real.sqrt_nonneg _

theorem neutralNorm_nonneg (w : Fin q → L2) (Fs : Finset (Fin q)) (u : SiteSpace q) :
    0 ≤ neutralNorm w Fs u := Real.sqrt_nonneg _

theorem abs_inner_le_chargeNorm (w : Fin q → L2) {Fs : Finset (Fin q)} (u : SiteSpace q)
    {f : Fin q} (hf : f ∈ Fs) : |⟪w f, u f⟫_ℝ| ≤ chargeNorm w Fs u := by
  rw [chargeNorm, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun f => ⟪w f, u f⟫_ℝ ^ 2)
    (fun _ _ => sq_nonneg _) hf)

theorem norm_neutralProj_le_neutralNorm (w : Fin q → L2) {Fs : Finset (Fin q)} (u : SiteSpace q)
    {f : Fin q} (hf : f ∈ Fs) : ‖neutralProj (w f) (u f)‖ ≤ neutralNorm w Fs u := by
  rw [neutralNorm, ← Real.sqrt_sq (norm_nonneg (neutralProj (w f) (u f)))]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun f => ‖neutralProj (w f) (u f)‖ ^ 2)
    (fun _ _ => sq_nonneg _) hf)

theorem chargeNorm_le_norm (w : Fin q → L2) (Fs : Finset (Fin q)) (hw : ∀ f ∈ Fs, ‖w f‖ = 1)
    (u : SiteSpace q) : chargeNorm w Fs u ≤ ‖u‖ := by
  rw [chargeNorm, PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun f hf => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Fs) fun _ _ _ => sq_nonneg _))
  have := abs_real_inner_le_norm (w f) (u f)
  rw [hw f hf, one_mul] at this
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) this 2

theorem neutralNorm_le_norm (w : Fin q → L2) (Fs : Finset (Fin q)) (hw : ∀ f ∈ Fs, ‖w f‖ = 1)
    (u : SiteSpace q) : neutralNorm w Fs u ≤ ‖u‖ := by
  rw [neutralNorm, PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun f hf => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Fs) fun _ _ _ => sq_nonneg _))
  exact pow_le_pow_left₀ (norm_nonneg _) (np_norm_le (hw f hf) _) 2

/-! ### The components of `X` -/

variable (a : Fin q → Fin q → L2 →L[ℝ] L2) (w : Fin q → L2) (β : Fin q → ℝ)
  (Fs : Finset (Fin q))

theorem fastX_apply_of_mem (x : SiteSpace q) {f : Fin q} (hf : f ∈ Fs) :
    fastX a w β Fs x f = siteX (a f f) (w f) (β f) (x f) - ∑ g ∈ Fs.erase f, a f g (x g) := by
  rw [fastX, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, PiLp.sub_apply,
    bo_apply, if_pos hf, ← Finset.add_sum_erase _ _ hf]
  have e : ∑ k ∈ Fs.erase f, (a f k + if f = k then β f • rankOneOp (w f) (w f) else 0) (x k) =
      ∑ k ∈ Fs.erase f, a f k (x k) :=
    Finset.sum_congr rfl fun k hk => by
      rw [if_neg (Finset.ne_of_mem_erase hk).symm, add_zero]
  rw [e, if_pos rfl]
  simp only [siteX, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply]
  abel

theorem fastX_apply_of_not_mem (x : SiteSpace q) {i : Fin q} (hi : i ∉ Fs) :
    fastX a w β Fs x i = x i := by
  rw [fastX, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, PiLp.sub_apply,
    bo_apply, if_neg hi, sub_zero]

theorem fastX_symm (hsymm : ∀ f g (x y : L2), ⟪a f g x, y⟫_ℝ = ⟪x, a g f y⟫_ℝ)
    (x y : SiteSpace q) : ⟪fastX a w β Fs x, y⟫_ℝ = ⟪x, fastX a w β Fs y⟫_ℝ := by
  set a' : Fin q → Fin q → L2 →L[ℝ] L2 :=
    fun i k => a i k + if i = k then β i • rankOneOp (w i) (w i) else 0 with ha'
  have hs' : ∀ i k (x y : L2), ⟪a' i k x, y⟫_ℝ = ⟪x, a' k i y⟫_ℝ := by
    intro i k x y
    simp only [ha', ContinuousLinearMap.add_apply, inner_add_left, inner_add_right, hsymm]
    by_cases h : i = k
    · subst h
      simp only [ite_true, ContinuousLinearMap.smul_apply, ro_apply, real_inner_smul_left,
        real_inner_smul_right, real_inner_comm (w i) x, real_inner_comm (w i) y]
      ring
    · rw [if_neg h, if_neg (Ne.symm h)]; simp
  have hB : ∀ x y : SiteSpace q, ⟪blockOp a' Fs x, y⟫_ℝ =
      ∑ i ∈ Fs, ∑ k ∈ Fs, ⟪a' i k (x k), y i⟫_ℝ := by
    intro x y
    rw [PiLp.inner_apply]
    simp_rw [bo_apply, apply_ite (fun v => ⟪v, y _⟫_ℝ), inner_zero_left, sum_inner]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hB' : ∀ x y : SiteSpace q, ⟪x, blockOp a' Fs y⟫_ℝ =
      ∑ i ∈ Fs, ∑ k ∈ Fs, ⟪x i, a' i k (y k)⟫_ℝ := by
    intro x y
    rw [PiLp.inner_apply]
    simp_rw [bo_apply, apply_ite (fun v => ⟪x _, v⟫_ℝ), inner_zero_right, inner_sum]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  show ⟪(1 - blockOp a' Fs) x, y⟫_ℝ = ⟪x, (1 - blockOp a' Fs) y⟫_ℝ
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.one_apply, inner_sub_left, inner_sub_right, hB, hB']
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => hs' _ _ _ _

/-! ### One site -/

section Site

variable {A : L2 →L[ℝ] L2} {v : L2} {b : ℝ} {ζ : L2}

theorem inner_w_zeta (hv : ‖v‖ = 1) (hζ : neutralProj v ζ = ζ - v) : ⟪v, ζ⟫_ℝ = 1 := by
  rw [np_apply] at hζ
  have h : ⟪v, ζ⟫_ℝ • v = v := by
    have := congrArg (fun z => ζ - z) hζ
    simpa using this
  have := congrArg (fun z => ⟪v, z⟫_ℝ) h
  simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, hv] at this
  linarith

theorem siteX_apply (y : L2) : siteX A v b y = (y - A y) - (b * ⟪v, y⟫_ℝ) • v := by
  simp only [siteX, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply, ro_apply, smul_smul]

theorem siteX_symm (hA : ∀ x y : L2, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (y z : L2) :
    ⟪siteX A v b y, z⟫_ℝ = ⟪y, siteX A v b z⟫_ℝ := by
  rw [siteX_apply, siteX_apply, inner_sub_left, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hA, real_inner_comm v y]
  ring

/-- `⟪ζ, X_f y⟫ = s ⟪w, y⟫`, with `s = ⟪ζ, (1 - A) ζ⟫ - β`. -/
theorem siteX_charge (hv : ‖v‖ = 1) (hA : ∀ x y : L2, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (hζ1 : neutralProj v ζ = ζ - v) (hζ2 : neutralProj v (ζ - A ζ) = 0) (y : L2) :
    ⟪ζ, siteX A v b y⟫_ℝ = (⟪ζ, ζ - A ζ⟫_ℝ - b) * ⟪v, y⟫_ℝ := by
  have h1 := inner_w_zeta hv hζ1
  have h1' : ⟪ζ, v⟫_ℝ = 1 := by rw [real_inner_comm]; exact h1
  have h2 : ζ - A ζ = ⟪v, ζ - A ζ⟫_ℝ • v := by
    rw [np_apply, sub_eq_zero] at hζ2; exact hζ2
  have h3 : ⟪ζ, ζ - A ζ⟫_ℝ = ⟪v, ζ - A ζ⟫_ℝ := by
    conv_lhs => rw [h2]
    rw [real_inner_smul_right, h1', mul_one]
  have h4 : ⟪ζ, y - A y⟫_ℝ = ⟪v, ζ - A ζ⟫_ℝ * ⟪v, y⟫_ℝ := by
    rw [inner_sub_right, ← hA, ← inner_sub_left]
    conv_lhs => rw [h2]
    rw [real_inner_smul_left]
  rw [siteX_apply, inner_sub_right, real_inner_smul_right, h4, h1', h3]
  ring

theorem siteX_neutral (hv : ‖v‖ = 1) (hA : ∀ x y : L2, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (hcoer : ∀ x : L2, ⟪v, x⟫_ℝ = 0 → (1 / 2) * ‖x‖ ^ 2 ≤ ⟪x - A x, x⟫_ℝ)
    (hζ1 : neutralProj v ζ = ζ - v) (hζ2 : neutralProj v (ζ - A ζ) = 0) {ψ : L2}
    (hψ : ⟪v, ψ⟫_ℝ = 0) (c : ℝ) :
    (1 / 2) * ‖ψ‖ ^ 2 ≤ ⟪ψ, siteX A v b (c • ζ + ψ)⟫_ℝ := by
  have hch : ⟪ψ, siteX A v b ζ⟫_ℝ = 0 := by
    rw [← siteX_symm hA, real_inner_comm, siteX_charge hv hA hζ1 hζ2, hψ, mul_zero]
  have hn : ⟪ψ, siteX A v b ψ⟫_ℝ = ⟪ψ - A ψ, ψ⟫_ℝ := by
    rw [siteX_apply, inner_sub_right, real_inner_smul_right, hψ, mul_zero, zero_mul, sub_zero,
      real_inner_comm]
  rw [map_add, map_smul, inner_add_right, real_inner_smul_right, hch, mul_zero, zero_add, hn]
  exact hcoer ψ hψ

theorem abs_inner_zeta_le (hv : ‖v‖ = 1) (hζ1 : neutralProj v ζ = ζ - v) {δ₀ : ℝ}
    (hδ : ‖ζ - v‖ ≤ δ₀) (y : L2) :
    |⟪ζ, y⟫_ℝ| ≤ |⟪v, y⟫_ℝ| + δ₀ * ‖neutralProj v y‖ := by
  have h1 := inner_w_zeta hv hζ1
  have hd : ⟪v, ζ - v⟫_ℝ = 0 := by
    rw [inner_sub_right, h1, real_inner_self_eq_norm_sq, hv]; norm_num
  have hd' : ⟪ζ - v, v⟫_ℝ = 0 := by rw [real_inner_comm]; exact hd
  have e : ⟪ζ, y⟫_ℝ = ⟪v, y⟫_ℝ + ⟪ζ - v, neutralProj v y⟫_ℝ := by
    rw [np_apply, inner_sub_right, real_inner_smul_right, hd', mul_zero, sub_zero,
      inner_sub_left]
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact mul_le_mul_of_nonneg_right hδ (norm_nonneg _)

theorem inner_neutral_le (hv : ‖v‖ = 1) {ψ : L2} (hψ : ⟪v, ψ⟫_ℝ = 0) (y : L2) :
    |⟪ψ, y⟫_ℝ| ≤ ‖ψ‖ * ‖neutralProj v y‖ := by
  have hψ' : ⟪ψ, v⟫_ℝ = 0 := by rw [real_inner_comm]; exact hψ
  have e : ⟪ψ, y⟫_ℝ = ⟪ψ, neutralProj v y⟫_ℝ := by
    rw [np_apply, inner_sub_right, real_inner_smul_right, hψ', mul_zero, sub_zero]
  rw [e]; exact abs_real_inner_le_norm _ _

end Site
/-! ### The a priori estimate -/

/-- `Σ_{f ∈ Fs} |⟪w_f, x_f⟫|`. -/
def chargeSum (w : Fin q → L2) (Fs : Finset (Fin q)) (x : SiteSpace q) : ℝ :=
  ∑ f ∈ Fs, |⟪w f, x f⟫_ℝ|

/-- `Σ_{f ∈ Fs} ‖x_f - ⟪w_f, x_f⟫ ζ_f‖`. -/
def neutralSum (w ζ : Fin q → L2) (Fs : Finset (Fin q)) (x : SiteSpace q) : ℝ :=
  ∑ f ∈ Fs, ‖x f - ⟪w f, x f⟫_ℝ • ζ f‖

theorem sum_sum_erase_le (Fs : Finset (Fin q)) {h : Fin q → ℝ} (hh : ∀ g, 0 ≤ h g) :
    ∑ f ∈ Fs, ∑ g ∈ Fs.erase f, h g ≤ Fs.card * ∑ g ∈ Fs, h g := by
  calc ∑ f ∈ Fs, ∑ g ∈ Fs.erase f, h g ≤ ∑ _f ∈ Fs, ∑ g ∈ Fs, h g :=
        Finset.sum_le_sum fun f _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset f Fs) fun g _ _ => hh g
    _ = Fs.card * ∑ g ∈ Fs, h g := by rw [Finset.sum_const, nsmul_eq_mul]

variable {a w β Fs}

/-- **A priori bounds** for the completed coordinates of `x` by `X x`. -/
theorem fastX_apriori {κ θ η δ₀ : ℝ}
    (hsymm : ∀ f g (x y : L2), ⟪a f g x, y⟫_ℝ = ⟪x, a g f y⟫_ℝ)
    (hw : ∀ f ∈ Fs, ‖w f‖ = 1)
    (hcoer : ∀ f ∈ Fs, ∀ x : L2, ⟪w f, x⟫_ℝ = 0 → (1 / 2) * ‖x‖ ^ 2 ≤ ⟪x - a f f x, x⟫_ℝ)
    (ζ : Fin q → L2)
    (hζ : ∀ f ∈ Fs, neutralProj (w f) (ζ f) = ζ f - w f ∧
      neutralProj (w f) (ζ f - a f f (ζ f)) = 0)
    (hcharge : ∀ f ∈ Fs, ⟪ζ f, ζ f - a f f (ζ f)⟫_ℝ - β f ≤ -κ)
    (hδ : ∀ f ∈ Fs, ‖ζ f - w f‖ ≤ δ₀)
    (hoff : ∀ f ∈ Fs, ∀ g ∈ Fs, f ≠ g → ‖a f g‖ ≤ η)
    (hcc : ∀ f ∈ Fs, ∀ g ∈ Fs, f ≠ g → |⟪ζ f, a f g (ζ g)⟫_ℝ| ≤ θ)
    (hκ : 0 < κ) (hδ1 : δ₀ ≤ 1) (hθ0 : 0 ≤ θ) (hη0 : 0 ≤ η)
    (hθ : 8 * Fs.card * θ ≤ κ) (hη : 8 * Fs.card * η ≤ 1)
    (hη2 : 16 * Fs.card ^ 2 * η ^ 2 ≤ κ) (x : SiteSpace q) :
    5 / 24 * κ * chargeSum w Fs x ≤ Fs.card * (chargeNorm w Fs (fastX a w β Fs x) +
        (δ₀ + 6 * Fs.card * η) * neutralNorm w Fs (fastX a w β Fs x)) ∧
      3 / 8 * neutralSum w ζ Fs x ≤
        Fs.card * neutralNorm w Fs (fastX a w β Fs x) + 2 * Fs.card * η * chargeSum w Fs x := by
  set v := fastX a w β Fs x with hv
  set N : ℝ := (Fs.card : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set ch := chargeNorm w Fs v with hch
  set nv := neutralNorm w Fs v with hnv
  have hch0 : 0 ≤ ch := chargeNorm_nonneg _ _ _
  have hnv0 : 0 ≤ nv := neutralNorm_nonneg _ _ _
  set c : Fin q → ℝ := fun f => ⟪w f, x f⟫_ℝ with hc
  set ψ : Fin q → L2 := fun f => x f - c f • ζ f with hψ
  have hδ0 : ∀ f ∈ Fs, 0 ≤ δ₀ := fun f hf => (norm_nonneg _).trans (hδ f hf)
  have hψw : ∀ f ∈ Fs, ⟪w f, ψ f⟫_ℝ = 0 := fun f hf => by
    simp only [hψ, inner_sub_right, real_inner_smul_right, inner_w_zeta (hw f hf) (hζ f hf).1,
      mul_one, hc, sub_self]
  have hxdec : ∀ f, x f = c f • ζ f + ψ f := fun f => by simp [hψ]
  have hζn : ∀ f ∈ Fs, ‖ζ f‖ ≤ 2 := fun f hf => by
    calc ‖ζ f‖ = ‖w f + (ζ f - w f)‖ := by rw [add_sub_cancel]
      _ ≤ ‖w f‖ + ‖ζ f - w f‖ := norm_add_le _ _
      _ ≤ 2 := by rw [hw f hf]; linarith [hδ f hf]
  have hxn : ∀ g ∈ Fs, ‖x g‖ ≤ 2 * |c g| + ‖ψ g‖ := fun g hg => by
    rw [hxdec g]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [hζn g hg, abs_nonneg (c g)]
  -- couplings
  have hcoupC : ∀ f ∈ Fs, ∀ g ∈ Fs.erase f,
      |⟪ζ f, a f g (x g)⟫_ℝ| ≤ θ * |c g| + 2 * η * ‖ψ g‖ := by
    intro f hf g hg
    have hfg : f ≠ g := (Finset.ne_of_mem_erase hg).symm
    have hg' := Finset.mem_of_mem_erase hg
    rw [hxdec g, map_add, map_smul, inner_add_right, real_inner_smul_right]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hcc f hf g hg' hfg) (abs_nonneg _)
    · calc |⟪ζ f, a f g (ψ g)⟫_ℝ| ≤ ‖ζ f‖ * ‖a f g (ψ g)‖ := abs_real_inner_le_norm _ _
        _ ≤ 2 * (η * ‖ψ g‖) := by
            gcongr
            · exact hζn f hf
            · exact ((a f g).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right (hoff f hf g hg' hfg) (norm_nonneg _))
        _ = 2 * η * ‖ψ g‖ := by ring
  have hcoupN : ∀ f ∈ Fs, ∀ g ∈ Fs.erase f,
      |⟪ψ f, a f g (x g)⟫_ℝ| ≤ ‖ψ f‖ * (η * (2 * |c g| + ‖ψ g‖)) := by
    intro f hf g hg
    have hfg : f ≠ g := (Finset.ne_of_mem_erase hg).symm
    have hg' := Finset.mem_of_mem_erase hg
    refine (abs_real_inner_le_norm _ _).trans ?_
    gcongr
    exact ((a f g).le_opNorm _).trans
      (mul_le_mul (hoff f hf g hg' hfg) (hxn g hg') (norm_nonneg _) hη0)
  -- the charge inequality at each site
  have hC : ∀ f ∈ Fs, κ * |c f| ≤ ch + δ₀ * nv +
      ∑ g ∈ Fs.erase f, (θ * |c g| + 2 * η * ‖ψ g‖) := by
    intro f hf
    set s := ⟪ζ f, ζ f - a f f (ζ f)⟫_ℝ - β f
    have hvf := fastX_apply_of_mem a w β Fs x hf
    have he : s * c f = ⟪ζ f, v f⟫_ℝ + ∑ g ∈ Fs.erase f, ⟪ζ f, a f g (x g)⟫_ℝ := by
      rw [hv, hvf, inner_sub_right, inner_sum,
        siteX_charge (hw f hf) (fun x y => hsymm f f x y) (hζ f hf).1 (hζ f hf).2]
      ring
    have hs : κ ≤ |s| := by rw [abs_of_neg (by linarith [hcharge f hf])]; linarith [hcharge f hf]
    have h1 : |⟪ζ f, v f⟫_ℝ| ≤ ch + δ₀ * nv :=
      (abs_inner_zeta_le (hw f hf) (hζ f hf).1 (hδ f hf) _).trans
        (add_le_add (abs_inner_le_chargeNorm w v hf)
          (mul_le_mul_of_nonneg_left (norm_neutralProj_le_neutralNorm w v hf) (hδ0 f hf)))
    calc κ * |c f| ≤ |s| * |c f| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      _ = |s * c f| := (abs_mul _ _).symm
      _ ≤ |⟪ζ f, v f⟫_ℝ| + ∑ g ∈ Fs.erase f, |⟪ζ f, a f g (x g)⟫_ℝ| := by
          rw [he]; exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ _ := add_le_add h1 (Finset.sum_le_sum fun g hg => hcoupC f hf g hg)
  -- the neutral inequality at each site
  have hQ : ∀ f ∈ Fs, 1 / 2 * ‖ψ f‖ ≤ nv + η * ∑ g ∈ Fs.erase f, (2 * |c g| + ‖ψ g‖) := by
    intro f hf
    have hvf := fastX_apply_of_mem a w β Fs x hf
    have h1 := siteX_neutral (b := β f) (hw f hf) (fun x y => hsymm f f x y) (hcoer f hf)
      (hζ f hf).1 (hζ f hf).2 (hψw f hf) (c f)
    rw [← hxdec f] at h1
    have he : ⟪ψ f, siteX (a f f) (w f) (β f) (x f)⟫_ℝ =
        ⟪ψ f, v f⟫_ℝ + ∑ g ∈ Fs.erase f, ⟪ψ f, a f g (x g)⟫_ℝ := by
      rw [hv, hvf, inner_sub_right, inner_sum]; ring
    have h2 : |⟪ψ f, v f⟫_ℝ| ≤ ‖ψ f‖ * nv :=
      (inner_neutral_le (hw f hf) (hψw f hf) _).trans
        (mul_le_mul_of_nonneg_left (norm_neutralProj_le_neutralNorm w v hf) (norm_nonneg _))
    have h3 : 1 / 2 * ‖ψ f‖ ^ 2 ≤ ‖ψ f‖ * (nv + η * ∑ g ∈ Fs.erase f, (2 * |c g| + ‖ψ g‖)) := by
      calc 1 / 2 * ‖ψ f‖ ^ 2 ≤ ⟪ψ f, v f⟫_ℝ + ∑ g ∈ Fs.erase f, ⟪ψ f, a f g (x g)⟫_ℝ := by
            rw [← he]; exact h1
        _ ≤ ‖ψ f‖ * nv + ∑ g ∈ Fs.erase f, ‖ψ f‖ * (η * (2 * |c g| + ‖ψ g‖)) :=
            add_le_add ((le_abs_self _).trans h2) (Finset.sum_le_sum fun g hg =>
              (le_abs_self _).trans (hcoupN f hf g hg))
        _ = ‖ψ f‖ * (nv + η * ∑ g ∈ Fs.erase f, (2 * |c g| + ‖ψ g‖)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
    rcases (norm_nonneg (ψ f)).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      have : 0 ≤ ∑ g ∈ Fs.erase f, (2 * |c g| + ‖ψ g‖) :=
        Finset.sum_nonneg fun g _ => by positivity
      positivity
    · have := (mul_le_mul_iff_right₀ h0).1 (by nlinarith : ‖ψ f‖ * (1 / 2 * ‖ψ f‖) ≤
        ‖ψ f‖ * (nv + η * ∑ g ∈ Fs.erase f, (2 * |c g| + ‖ψ g‖)))
      exact this
  -- sum over the sites
  set Sc := chargeSum w Fs x with hSc
  set Sψ := neutralSum w ζ Fs x with hSψ
  have hSc' : Sc = ∑ f ∈ Fs, |c f| := rfl
  have hSψ' : Sψ = ∑ f ∈ Fs, ‖ψ f‖ := rfl
  have hSc0 : 0 ≤ Sc := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hSψ0 : 0 ≤ Sψ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hC' : κ * Sc ≤ N * (ch + δ₀ * nv) + N * θ * Sc + 2 * N * η * Sψ := by
    have h1 := Finset.sum_le_sum hC
    have h2 := sum_sum_erase_le Fs (h := fun g => θ * |c g| + 2 * η * ‖ψ g‖)
      (fun g => by positivity)
    rw [← Finset.mul_sum, ← hSc', Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hSc', ← hSψ'] at h2
    rw [← hN] at h1 h2
    nlinarith
  have hQ' : 1 / 2 * Sψ ≤ N * nv + N * η * (2 * Sc + Sψ) := by
    have h1 := Finset.sum_le_sum hQ
    have h2 := sum_sum_erase_le Fs (h := fun g => 2 * |c g| + ‖ψ g‖) (fun g => by positivity)
    rw [← Finset.mul_sum, ← hSψ', Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum] at h1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hSc', ← hSψ'] at h2
    rw [← hN] at h1 h2
    nlinarith
  have hNη : N * η ≤ 1 / 8 := by linarith
  have hNη0 : 0 ≤ N * η := mul_nonneg hN0 hη0
  have hNθ : N * θ ≤ κ / 8 := by linarith
  have hNη2 : (N * η) ^ 2 ≤ κ / 16 := by
    have e : (N * η) ^ 2 = N ^ 2 * η ^ 2 := by ring
    rw [e]; linarith
  have hψb : 3 / 8 * Sψ ≤ N * nv + 2 * N * η * Sc := by
    have : N * η * Sψ ≤ 1 / 8 * Sψ := mul_le_mul_of_nonneg_right hNη hSψ0
    have e : N * η * (2 * Sc + Sψ) = 2 * N * η * Sc + N * η * Sψ := by ring
    linarith
  refine ⟨?_, hψb⟩
  have h1 : 7 / 8 * κ * Sc ≤ N * (ch + δ₀ * nv) + 2 * N * η * Sψ := by
    have : N * θ * Sc ≤ κ / 8 * Sc := mul_le_mul_of_nonneg_right hNθ hSc0
    linarith
  have h2 : 2 * N * η * Sψ ≤ 2 * N * η * (8 / 3 * (N * nv + 2 * N * η * Sc)) := by
    have : Sψ ≤ 8 / 3 * (N * nv + 2 * N * η * Sc) := by linarith
    exact mul_le_mul_of_nonneg_left this (mul_nonneg (mul_nonneg (by norm_num) hN0) hη0)
  have h3 : 2 * N * η * (8 / 3 * (N * nv + 2 * N * η * Sc)) =
      16 / 3 * (N * η) * (N * nv) + 32 / 3 * (N * η) ^ 2 * Sc := by ring
  have h4 : 32 / 3 * (N * η) ^ 2 * Sc ≤ 2 / 3 * κ * Sc := by
    calc 32 / 3 * (N * η) ^ 2 * Sc ≤ 32 / 3 * (κ / 16) * Sc := by gcongr
      _ = 2 / 3 * κ * Sc := by ring
  have h5 : 16 / 3 * (N * η) * (N * nv) ≤ N * (6 * N * η * nv) := by
    have h6 : 0 ≤ N * η * (N * nv) := mul_nonneg hNη0 (mul_nonneg hN0 hnv0)
    have e : N * (6 * N * η * nv) = 6 * (N * η * (N * nv)) := by ring
    rw [e]; linarith
  have e : N * (ch + (δ₀ + 6 * N * η) * nv) = N * (ch + δ₀ * nv) + N * (6 * N * η * nv) := by ring
  rw [e]
  linarith

theorem norm_le_sum_fast (x : SiteSpace q) :
    ‖x‖ ≤ ∑ f ∈ Fs, ‖x f‖ + ‖fastX a w β Fs x‖ := by
  have hS0 : 0 ≤ ∑ f ∈ Fs, ‖x f‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsq : ‖x‖ ^ 2 ≤ (∑ f ∈ Fs, ‖x f‖) ^ 2 + ‖fastX a w β Fs x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2 _ (fastX a w β Fs x),
      ← Finset.sum_add_sum_compl Fs]
    refine add_le_add (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _) ?_
    calc ∑ i ∈ Fsᶜ, ‖x i‖ ^ 2 = ∑ i ∈ Fsᶜ, ‖fastX a w β Fs x i‖ ^ 2 :=
          Finset.sum_congr rfl fun i hi => by
            rw [fastX_apply_of_not_mem a w β Fs x (Finset.mem_compl.1 hi)]
      _ ≤ ∑ i, ‖fastX a w β Fs x i‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have h2 : (∑ f ∈ Fs, ‖x f‖) ^ 2 + ‖fastX a w β Fs x‖ ^ 2 ≤
      (∑ f ∈ Fs, ‖x f‖ + ‖fastX a w β Fs x‖) ^ 2 := by
    nlinarith [norm_nonneg (fastX a w β Fs x)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (hsq.trans h2)

set_option maxHeartbeats 1000000 in
/-- **The boosted fast resolvent with the charge/neutral split.** -/
theorem fastRes_structured {κ θ η δ₀ : ℝ}
    (hsymm : ∀ f g (x y : L2), ⟪a f g x, y⟫_ℝ = ⟪x, a g f y⟫_ℝ)
    (hw : ∀ f ∈ Fs, ‖w f‖ = 1)
    (hcoer : ∀ f ∈ Fs, ∀ x : L2, ⟪w f, x⟫_ℝ = 0 → (1 / 2) * ‖x‖ ^ 2 ≤ ⟪x - a f f x, x⟫_ℝ)
    (ζ : Fin q → L2)
    (hζ : ∀ f ∈ Fs, neutralProj (w f) (ζ f) = ζ f - w f ∧
      neutralProj (w f) (ζ f - a f f (ζ f)) = 0)
    (hcharge : ∀ f ∈ Fs, ⟪ζ f, ζ f - a f f (ζ f)⟫_ℝ - β f ≤ -κ)
    (hδ : ∀ f ∈ Fs, ‖ζ f - w f‖ ≤ δ₀)
    (hoff : ∀ f ∈ Fs, ∀ g ∈ Fs, f ≠ g → ‖a f g‖ ≤ η)
    (hcc : ∀ f ∈ Fs, ∀ g ∈ Fs, f ≠ g → |⟪ζ f, a f g (ζ g)⟫_ℝ| ≤ θ)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hδ1 : δ₀ ≤ 1) (hθ0 : 0 ≤ θ) (hη0 : 0 ≤ η)
    (hθ : 8 * Fs.card * θ ≤ κ) (hη : 8 * Fs.card * η ≤ 1)
    (hη2 : 16 * Fs.card ^ 2 * η ^ 2 ≤ κ) :
    IsUnit (fastX a w β Fs) ∧ ‖Ring.inverse (fastX a w β Fs)‖ ≤ (42 * Fs.card + 1) / κ ∧
    ∀ u v : SiteSpace q, (∀ i ∉ Fs, u i = 0) → (∀ i ∉ Fs, v i = 0) →
      |⟪u, Ring.inverse (fastX a w β Fs) v⟫_ℝ| ≤
        (5 * Fs.card / κ) * (chargeNorm w Fs u + (δ₀ + 6 * Fs.card * η) * neutralNorm w Fs u) *
          (chargeNorm w Fs v + (δ₀ + 6 * Fs.card * η) * neutralNorm w Fs v) +
        3 * Fs.card * neutralNorm w Fs u * neutralNorm w Fs v := by
  set X := fastX a w β Fs with hXdef
  set N : ℝ := (Fs.card : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set ε := δ₀ + 6 * N * η with hε
  have hδ0 : 0 ≤ δ₀ ∨ Fs = ∅ := by
    rcases Fs.eq_empty_or_nonempty with h | ⟨f, hf⟩
    · exact Or.inr h
    · exact Or.inl ((norm_nonneg _).trans (hδ f hf))
  have hap := fastX_apriori (a := a) (w := w) (β := β) (Fs := Fs) hsymm hw hcoer ζ hζ hcharge hδ
    hoff hcc hκ hδ1 hθ0 hη0 hθ hη hη2
  have hζn : ∀ f ∈ Fs, ‖ζ f‖ ≤ 2 := fun f hf => by
    calc ‖ζ f‖ = ‖w f + (ζ f - w f)‖ := by rw [add_sub_cancel]
      _ ≤ ‖w f‖ + ‖ζ f - w f‖ := norm_add_le _ _
      _ ≤ 2 := by rw [hw f hf]; linarith [hδ f hf]
  have hNη : N * η ≤ 1 / 8 := by linarith
  have hNη0 : 0 ≤ N * η := mul_nonneg hN0 hη0
  -- bounds on the coordinates
  have hcoord : ∀ x : SiteSpace q,
      chargeSum w Fs x ≤ 24 * N / (5 * κ) *
          (chargeNorm w Fs (X x) + ε * neutralNorm w Fs (X x)) ∧
        neutralSum w ζ Fs x ≤ 8 / 3 * (N * neutralNorm w Fs (X x) + 2 * N * η * chargeSum w Fs x) := by
    intro x
    obtain ⟨h1, h2⟩ := hap x
    constructor
    · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    · linarith
  have hsumx : ∀ x : SiteSpace q, ∑ f ∈ Fs, ‖x f‖ ≤ 2 * chargeSum w Fs x + neutralSum w ζ Fs x := by
    intro x
    rw [chargeSum, neutralSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun f hf => ?_
    have e : x f = ⟪w f, x f⟫_ℝ • ζ f + (x f - ⟪w f, x f⟫_ℝ • ζ f) := by abel
    calc ‖x f‖ = ‖⟪w f, x f⟫_ℝ • ζ f + (x f - ⟪w f, x f⟫_ℝ • ζ f)‖ := by rw [← e]
      _ ≤ ‖⟪w f, x f⟫_ℝ • ζ f‖ + ‖x f - ⟪w f, x f⟫_ℝ • ζ f‖ := norm_add_le _ _
      _ ≤ 2 * |⟪w f, x f⟫_ℝ| + ‖x f - ⟪w f, x f⟫_ℝ • ζ f‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          nlinarith [hζn f hf, abs_nonneg ⟪w f, x f⟫_ℝ]
  -- `‖x‖ ≤ M ‖X x‖`
  set M : ℝ := (42 * N + 1) / κ with hM
  have hbelow : ∀ x : SiteSpace q, ‖x‖ ≤ M * ‖X x‖ := by
    intro x
    obtain ⟨h1, h2⟩ := hcoord x
    have hch := chargeNorm_le_norm w Fs hw (X x)
    have hnv := neutralNorm_le_norm w Fs hw (X x)
    have hch0 := chargeNorm_nonneg w Fs (X x)
    have hnv0 := neutralNorm_nonneg w Fs (X x)
    have hXn := norm_nonneg (X x)
    have hε2 : ε ≤ 2 := by
      rcases hδ0 with h | h
      · linarith
      · have : N = 0 := by rw [hN, h]; simp
        rw [hε, this]; linarith
    have hε0 : 0 ≤ ε ∨ N = 0 := by
      rcases hδ0 with h | h
      · exact Or.inl (by positivity)
      · exact Or.inr (by rw [hN, h]; simp)
    have hScl : chargeSum w Fs x ≤ 72 * N / (5 * κ) * ‖X x‖ := by
      refine h1.trans ?_
      rcases hε0 with h0 | h0
      · calc 24 * N / (5 * κ) * (chargeNorm w Fs (X x) + ε * neutralNorm w Fs (X x))
            ≤ 24 * N / (5 * κ) * (‖X x‖ + 2 * ‖X x‖) := by
              gcongr
          _ = 72 * N / (5 * κ) * ‖X x‖ := by ring
      · rw [h0]; simp
    have hSc0 : 0 ≤ chargeSum w Fs x := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hSψl : neutralSum w ζ Fs x ≤ 8 / 3 * N * ‖X x‖ + 2 / 3 * chargeSum w Fs x := by
      have : 2 * N * η * chargeSum w Fs x ≤ 1 / 4 * chargeSum w Fs x := by
        have := mul_le_mul_of_nonneg_right hNη hSc0; linarith
      have := mul_le_mul_of_nonneg_left hnv hN0
      linarith
    have hsplit := norm_le_sum_fast (a := a) (w := w) (β := β) (Fs := Fs) x
    have hNκ : N ≤ N / κ := by rw [le_div_iff₀ hκ]; nlinarith
    have h1κ : 1 ≤ 1 / κ := by rw [le_div_iff₀ hκ]; linarith
    calc ‖x‖ ≤ ∑ f ∈ Fs, ‖x f‖ + ‖X x‖ := hsplit
      _ ≤ 2 * chargeSum w Fs x + neutralSum w ζ Fs x + ‖X x‖ := by linarith [hsumx x]
      _ ≤ 8 / 3 * chargeSum w Fs x + 8 / 3 * N * ‖X x‖ + ‖X x‖ := by linarith
      _ ≤ 8 / 3 * (72 * N / (5 * κ) * ‖X x‖) + 8 / 3 * (N / κ) * ‖X x‖ + 1 / κ * ‖X x‖ := by
          have := mul_le_mul_of_nonneg_right hNκ hXn
          have := mul_le_mul_of_nonneg_right h1κ hXn
          nlinarith
      _ ≤ M * ‖X x‖ := by
          rw [hM]
          have e : 8 / 3 * (72 * N / (5 * κ) * ‖X x‖) + 8 / 3 * (N / κ) * ‖X x‖ + 1 / κ * ‖X x‖ =
              ((192 / 5 + 8 / 3) * N + 1) / κ * ‖X x‖ := by field_simp; ring
          rw [e]
          gcongr
          nlinarith
  -- invertibility
  have hMpos : 0 < M := by positivity
  have hinj : Function.Injective X := by
    intro x y hxy
    have := hbelow (x - y)
    rw [map_sub, hxy, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hsym : ∀ x y : SiteSpace q, ⟪X x, y⟫_ℝ = ⟪x, X y⟫_ℝ := fastX_symm a w β Fs hsymm
  have hanti : AntilipschitzWith ⟨M, hMpos.le⟩ X :=
    ContinuousLinearMap.antilipschitz_of_bound X fun x => hbelow x
  have hclosed : IsClosed (LinearMap.range (X : SiteSpace q →ₗ[ℝ] SiteSpace q) : Set (SiteSpace q)) :=
    hanti.isClosed_range X.uniformContinuous
  have hsurj : LinearMap.range (X : SiteSpace q →ₗ[ℝ] SiteSpace q) = ⊤ := by
    have := hclosed.completeSpace_coe
    rw [← Submodule.orthogonal_orthogonal (LinearMap.range (X : SiteSpace q →ₗ[ℝ] SiteSpace q)),
      Submodule.eq_top_iff']
    intro v z hz
    have hXz : X z = 0 := by
      have h := (Submodule.mem_orthogonal _ _).1 hz (X (X z)) (LinearMap.mem_range.2 ⟨X z, rfl⟩)
      rw [hsym] at h
      exact inner_self_eq_zero.1 h
    have : z = 0 := hinj (by rw [hXz, map_zero])
    rw [this, inner_zero_left]
  set e := ContinuousLinearEquiv.ofBijective X (LinearMap.ker_eq_bot.2 hinj) hsurj with he
  have hXe : ∀ y, X (e.symm y) = y := fun y => e.apply_symm_apply y
  have hXe' : ∀ y, e.symm (X y) = y := fun y => e.symm_apply_apply y
  let U : (SiteSpace q →L[ℝ] SiteSpace q)ˣ :=
    ⟨X, (e.symm : SiteSpace q →L[ℝ] SiteSpace q), ContinuousLinearMap.ext fun y => hXe y,
      ContinuousLinearMap.ext fun y => hXe' y⟩
  have hU : (U : SiteSpace q →L[ℝ] SiteSpace q) = X := rfl
  have hinv : Ring.inverse X = (e.symm : SiteSpace q →L[ℝ] SiteSpace q) := by
    rw [← hU, Ring.inverse_unit]; rfl
  have hXinv : ∀ v, X (Ring.inverse X v) = v := fun v => by rw [hinv]; exact hXe v
  refine ⟨⟨U, hU⟩, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ hMpos.le fun v => ?_
    have := hbelow (Ring.inverse X v)
    rwa [hXinv] at this
  · intro u v hu _hv
    set x := Ring.inverse X v with hx
    have hXx : X x = v := hXinv v
    obtain ⟨h1, h2⟩ := hcoord x
    rw [hXx] at h1 h2
    set Sc := chargeSum w Fs x
    set Sψ := neutralSum w ζ Fs x
    set chu := chargeNorm w Fs u
    set nu := neutralNorm w Fs u
    set chv := chargeNorm w Fs v
    set nvv := neutralNorm w Fs v
    have hchu := chargeNorm_nonneg w Fs u
    have hnu := neutralNorm_nonneg w Fs u
    have hnvv := neutralNorm_nonneg w Fs v
    have hSc0 : 0 ≤ Sc := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hSψ0 : 0 ≤ Sψ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hinner : |⟪u, x⟫_ℝ| ≤ (chu + δ₀ * nu) * Sc + nu * Sψ := by
      have hsum : ⟪u, x⟫_ℝ = ∑ f ∈ Fs, ⟪u f, x f⟫_ℝ := by
        rw [PiLp.inner_apply]
        exact (Finset.sum_subset (Finset.subset_univ Fs) fun i _ hi => by
          rw [hu i hi, inner_zero_left]).symm
      rw [hsum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [show (chu + δ₀ * nu) * Sc + nu * Sψ = ∑ f ∈ Fs, ((chu + δ₀ * nu) * |⟪w f, x f⟫_ℝ| +
          nu * ‖x f - ⟪w f, x f⟫_ℝ • ζ f‖) by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl]
      refine Finset.sum_le_sum fun f hf => ?_
      have hψw : ⟪w f, x f - ⟪w f, x f⟫_ℝ • ζ f⟫_ℝ = 0 := by
        rw [inner_sub_right, real_inner_smul_right, inner_w_zeta (hw f hf) (hζ f hf).1, mul_one,
          sub_self]
      have e : ⟪u f, x f⟫_ℝ = ⟪w f, x f⟫_ℝ * ⟪ζ f, u f⟫_ℝ +
          ⟪x f - ⟪w f, x f⟫_ℝ • ζ f, u f⟫_ℝ := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_comm (x f)]; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, mul_comm]
        gcongr
        have hδf : 0 ≤ δ₀ := (norm_nonneg _).trans (hδ f hf)
        exact (abs_inner_zeta_le (hw f hf) (hζ f hf).1 (hδ f hf) _).trans
          (add_le_add (abs_inner_le_chargeNorm w u hf)
            (mul_le_mul_of_nonneg_left (norm_neutralProj_le_neutralNorm w u hf) hδf))
      · rw [mul_comm]
        exact (inner_neutral_le (hw f hf) hψw _).trans
          (mul_le_mul_of_nonneg_left (norm_neutralProj_le_neutralNorm w u hf) (norm_nonneg _))
    have hε' : δ₀ * nu + 16 / 3 * (N * η) * nu ≤ ε * nu := by
      rw [hε]
      have : 16 / 3 * (N * η) * nu ≤ 6 * N * η * nu := by nlinarith
      nlinarith
    have hfac0 : 0 ≤ chv + ε * nvv := by
      rcases Fs.eq_empty_or_nonempty with h | ⟨f, hf⟩
      · have : nvv = 0 := by simp [nvv, neutralNorm, h]
        rw [this, mul_zero, add_zero]; exact chargeNorm_nonneg _ _ _
      · have : 0 ≤ δ₀ := (norm_nonneg _).trans (hδ f hf)
        have : 0 ≤ ε := by rw [hε]; positivity
        have := chargeNorm_nonneg w Fs v
        positivity
    have hfacu : 0 ≤ chu + ε * nu := by
      rcases Fs.eq_empty_or_nonempty with h | ⟨f, hf⟩
      · have : nu = 0 := by simp [nu, neutralNorm, h]
        rw [this, mul_zero, add_zero]; exact hchu
      · have : 0 ≤ δ₀ := (norm_nonneg _).trans (hδ f hf)
        have : 0 ≤ ε := by rw [hε]; positivity
        positivity
    calc |⟪u, x⟫_ℝ| ≤ (chu + δ₀ * nu) * Sc + nu * Sψ := hinner
      _ ≤ (chu + δ₀ * nu) * Sc + nu * (8 / 3 * (N * nvv + 2 * N * η * Sc)) := by gcongr
      _ = (chu + δ₀ * nu + 16 / 3 * (N * η) * nu) * Sc + 8 / 3 * N * nu * nvv := by ring
      _ ≤ (chu + ε * nu) * Sc + 8 / 3 * N * nu * nvv :=
          add_le_add_left (mul_le_mul_of_nonneg_right (by linarith) hSc0) _
      _ ≤ (chu + ε * nu) * (24 * N / (5 * κ) * (chv + ε * nvv)) + 3 * N * nu * nvv := by
          gcongr
          · nlinarith [mul_nonneg hnu hnvv]
      _ ≤ 5 * N / κ * (chu + ε * nu) * (chv + ε * nvv) + 3 * N * nu * nvv := by
          have h24 : 24 * N / (5 * κ) ≤ 5 * N / κ := by
            rw [div_le_div_iff₀ (by positivity) hκ]; nlinarith
          have := mul_le_mul_of_nonneg_right h24 (mul_nonneg hfacu hfac0)
          nlinarith

/-! ### The weighted a priori estimate -/

set_option maxHeartbeats 1000000 in
/-- **Weighted a priori bound** (paper l.729–742 with the charge/neutral split): if the fast
couplings have weighted row sums `Σ_{g ≠ f} θ'_fg ω_g ≤ θ ω_f`, `Σ_{g ≠ f} η'_fg ω_g ≤ η ω_f` and
`X x` has charges `≤ α ω_f` and neutral parts `≤ β' ω_f`, then
`‖x_f‖ ≤ ((13/κ) (α + (δ₀ + 6η) β') + 3 β') ω_f` on every fast site. -/
theorem fastX_weighted {κ θ η δ₀ α β' : ℝ} {θ' η' : Fin q → Fin q → ℝ} {ω : Fin q → ℝ}
    (hsymm : ∀ f g (x y : L2), ⟪a f g x, y⟫_ℝ = ⟪x, a g f y⟫_ℝ)
    (hw : ∀ f ∈ Fs, ‖w f‖ = 1)
    (hcoer : ∀ f ∈ Fs, ∀ x : L2, ⟪w f, x⟫_ℝ = 0 → (1 / 2) * ‖x‖ ^ 2 ≤ ⟪x - a f f x, x⟫_ℝ)
    (ζ : Fin q → L2)
    (hζ : ∀ f ∈ Fs, neutralProj (w f) (ζ f) = ζ f - w f ∧
      neutralProj (w f) (ζ f - a f f (ζ f)) = 0)
    (hcharge : ∀ f ∈ Fs, ⟪ζ f, ζ f - a f f (ζ f)⟫_ℝ - β f ≤ -κ)
    (hδ : ∀ f ∈ Fs, ‖ζ f - w f‖ ≤ δ₀)
    (hω : ∀ f ∈ Fs, 0 < ω f)
    (hoff : ∀ f ∈ Fs, ∀ g ∈ Fs, f ≠ g → ‖a f g‖ ≤ η' f g)
    (hcc : ∀ f ∈ Fs, ∀ g ∈ Fs, f ≠ g → |⟪ζ f, a f g (ζ g)⟫_ℝ| ≤ θ' f g)
    (hθw : ∀ f ∈ Fs, ∑ g ∈ Fs.erase f, θ' f g * ω g ≤ θ * ω f)
    (hηw : ∀ f ∈ Fs, ∑ g ∈ Fs.erase f, η' f g * ω g ≤ η * ω f)
    (hκ : 0 < κ) (hδ1 : δ₀ ≤ 1) (hη0 : 0 ≤ η)
    (hθ : 8 * θ ≤ κ) (hη : 8 * η ≤ 1) (hη2 : 16 * η ^ 2 ≤ κ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β') (x : SiteSpace q)
    (hv : ∀ f ∈ Fs, |⟪w f, fastX a w β Fs x f⟫_ℝ| ≤ α * ω f ∧
      ‖neutralProj (w f) (fastX a w β Fs x f)‖ ≤ β' * ω f) :
    ∀ f ∈ Fs, ‖x f‖ ≤ (13 / κ * (α + (δ₀ + 6 * η) * β') + 3 * β') * ω f := by
  set v := fastX a w β Fs x with hvdef
  set c : Fin q → ℝ := fun f => ⟪w f, x f⟫_ℝ with hc
  set ψ : Fin q → L2 := fun f => x f - c f • ζ f with hψ
  have hψw : ∀ f ∈ Fs, ⟪w f, ψ f⟫_ℝ = 0 := fun f hf => by
    simp only [hψ, inner_sub_right, real_inner_smul_right, inner_w_zeta (hw f hf) (hζ f hf).1,
      mul_one, hc, sub_self]
  have hxdec : ∀ f, x f = c f • ζ f + ψ f := fun f => by simp [hψ]
  have hζn : ∀ f ∈ Fs, ‖ζ f‖ ≤ 2 := fun f hf => by
    calc ‖ζ f‖ = ‖w f + (ζ f - w f)‖ := by rw [add_sub_cancel]
      _ ≤ ‖w f‖ + ‖ζ f - w f‖ := norm_add_le _ _
      _ ≤ 2 := by rw [hw f hf]; linarith [hδ f hf]
  have hxn : ∀ g ∈ Fs, ‖x g‖ ≤ 2 * |c g| + ‖ψ g‖ := fun g hg => by
    rw [hxdec g]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [hζn g hg, abs_nonneg (c g)]
  rcases Fs.eq_empty_or_nonempty with hFs | hne
  · intro f hf; simp [hFs] at hf
  -- the weighted maxima
  set Mc := Fs.sup' hne fun f => |c f| / ω f with hMc
  set Mψ := Fs.sup' hne fun f => ‖ψ f‖ / ω f with hMψ
  have hcM : ∀ g ∈ Fs, |c g| ≤ Mc * ω g := fun g hg => by
    have := Finset.le_sup' (fun f => |c f| / ω f) hg
    rw [div_le_iff₀ (hω g hg)] at this; exact this
  have hψM : ∀ g ∈ Fs, ‖ψ g‖ ≤ Mψ * ω g := fun g hg => by
    have := Finset.le_sup' (fun f => ‖ψ f‖ / ω f) hg
    rw [div_le_iff₀ (hω g hg)] at this; exact this
  obtain ⟨f₀, hf₀, hMc₀⟩ := Finset.exists_mem_eq_sup' hne fun f => |c f| / ω f
  obtain ⟨f₁, hf₁, hMψ₁⟩ := Finset.exists_mem_eq_sup' hne fun f => ‖ψ f‖ / ω f
  have hMc0 : 0 ≤ Mc := by rw [hMc, hMc₀]; exact div_nonneg (abs_nonneg _) (hω f₀ hf₀).le
  have hMψ0 : 0 ≤ Mψ := by rw [hMψ, hMψ₁]; exact div_nonneg (norm_nonneg _) (hω f₁ hf₁).le
  have hδ0 : 0 ≤ δ₀ := (norm_nonneg _).trans (hδ f₀ hf₀)
  have hθ'0 : ∀ f ∈ Fs, ∀ g ∈ Fs.erase f, 0 ≤ θ' f g := fun f hf g hg =>
    (abs_nonneg _).trans (hcc f hf g (Finset.mem_of_mem_erase hg) (Finset.ne_of_mem_erase hg).symm)
  have hη'0 : ∀ f ∈ Fs, ∀ g ∈ Fs.erase f, 0 ≤ η' f g := fun f hf g hg =>
    (norm_nonneg _).trans (hoff f hf g (Finset.mem_of_mem_erase hg) (Finset.ne_of_mem_erase hg).symm)
  -- the charge inequality at each site
  have hC : ∀ f ∈ Fs, κ * |c f| ≤ (α + δ₀ * β' + θ * Mc + 2 * η * Mψ) * ω f := by
    intro f hf
    set s := ⟪ζ f, ζ f - a f f (ζ f)⟫_ℝ - β f
    have hvf := fastX_apply_of_mem a w β Fs x hf
    have he : s * c f = ⟪ζ f, v f⟫_ℝ + ∑ g ∈ Fs.erase f, ⟪ζ f, a f g (x g)⟫_ℝ := by
      rw [hvdef, hvf, inner_sub_right, inner_sum,
        siteX_charge (hw f hf) (fun x y => hsymm f f x y) (hζ f hf).1 (hζ f hf).2]
      ring
    have hs : κ ≤ |s| := by rw [abs_of_neg (by linarith [hcharge f hf])]; linarith [hcharge f hf]
    have h1 : |⟪ζ f, v f⟫_ℝ| ≤ (α + δ₀ * β') * ω f := by
      refine (abs_inner_zeta_le (hw f hf) (hζ f hf).1 (hδ f hf) _).trans ?_
      have := hv f hf
      nlinarith [this.1, this.2]
    have h2 : ∀ g ∈ Fs.erase f, |⟪ζ f, a f g (x g)⟫_ℝ| ≤ θ' f g * |c g| + 2 * η' f g * ‖ψ g‖ := by
      intro g hg
      have hfg : f ≠ g := (Finset.ne_of_mem_erase hg).symm
      have hg' := Finset.mem_of_mem_erase hg
      rw [hxdec g, map_add, map_smul, inner_add_right, real_inner_smul_right]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hcc f hf g hg' hfg) (abs_nonneg _)
      · calc |⟪ζ f, a f g (ψ g)⟫_ℝ| ≤ ‖ζ f‖ * ‖a f g (ψ g)‖ := abs_real_inner_le_norm _ _
          _ ≤ 2 * (η' f g * ‖ψ g‖) := by
              gcongr
              · exact hζn f hf
              · exact ((a f g).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_right (hoff f hf g hg' hfg) (norm_nonneg _))
          _ = 2 * η' f g * ‖ψ g‖ := by ring
    have h3 : ∑ g ∈ Fs.erase f, (θ' f g * |c g| + 2 * η' f g * ‖ψ g‖) ≤
        (θ * Mc + 2 * η * Mψ) * ω f := by
      calc ∑ g ∈ Fs.erase f, (θ' f g * |c g| + 2 * η' f g * ‖ψ g‖)
          ≤ ∑ g ∈ Fs.erase f, (Mc * (θ' f g * ω g) + 2 * Mψ * (η' f g * ω g)) :=
            Finset.sum_le_sum fun g hg => by
              have hg' := Finset.mem_of_mem_erase hg
              have := mul_le_mul_of_nonneg_left (hcM g hg') (hθ'0 f hf g hg)
              have := mul_le_mul_of_nonneg_left (hψM g hg') (hη'0 f hf g hg)
              nlinarith
        _ = Mc * ∑ g ∈ Fs.erase f, θ' f g * ω g + 2 * Mψ * ∑ g ∈ Fs.erase f, η' f g * ω g := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ Mc * (θ * ω f) + 2 * Mψ * (η * ω f) := by
            gcongr
            · exact hθw f hf
            · exact hηw f hf
        _ = (θ * Mc + 2 * η * Mψ) * ω f := by ring
    calc κ * |c f| ≤ |s| * |c f| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      _ = |s * c f| := (abs_mul _ _).symm
      _ ≤ |⟪ζ f, v f⟫_ℝ| + ∑ g ∈ Fs.erase f, |⟪ζ f, a f g (x g)⟫_ℝ| := by
          rw [he]; exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ (α + δ₀ * β') * ω f + (θ * Mc + 2 * η * Mψ) * ω f :=
          add_le_add h1 ((Finset.sum_le_sum h2).trans h3)
      _ = _ := by ring
  -- the neutral inequality at each site
  have hQ : ∀ f ∈ Fs, 1 / 2 * ‖ψ f‖ ≤ (β' + η * (2 * Mc + Mψ)) * ω f := by
    intro f hf
    have hvf := fastX_apply_of_mem a w β Fs x hf
    have h1 := siteX_neutral (b := β f) (hw f hf) (fun x y => hsymm f f x y) (hcoer f hf)
      (hζ f hf).1 (hζ f hf).2 (hψw f hf) (c f)
    rw [← hxdec f] at h1
    have he : ⟪ψ f, siteX (a f f) (w f) (β f) (x f)⟫_ℝ =
        ⟪ψ f, v f⟫_ℝ + ∑ g ∈ Fs.erase f, ⟪ψ f, a f g (x g)⟫_ℝ := by
      rw [hvdef, hvf, inner_sub_right, inner_sum]; ring
    have h2 : |⟪ψ f, v f⟫_ℝ| ≤ ‖ψ f‖ * (β' * ω f) :=
      (inner_neutral_le (hw f hf) (hψw f hf) _).trans
        (mul_le_mul_of_nonneg_left (hv f hf).2 (norm_nonneg _))
    have h3 : ∑ g ∈ Fs.erase f, |⟪ψ f, a f g (x g)⟫_ℝ| ≤ ‖ψ f‖ * (η * (2 * Mc + Mψ) * ω f) := by
      calc ∑ g ∈ Fs.erase f, |⟪ψ f, a f g (x g)⟫_ℝ|
          ≤ ∑ g ∈ Fs.erase f, ‖ψ f‖ * (η' f g * ((2 * Mc + Mψ) * ω g)) :=
            Finset.sum_le_sum fun g hg => by
              have hfg : f ≠ g := (Finset.ne_of_mem_erase hg).symm
              have hg' := Finset.mem_of_mem_erase hg
              refine (abs_real_inner_le_norm _ _).trans ?_
              gcongr
              refine ((a f g).le_opNorm _).trans (mul_le_mul (hoff f hf g hg' hfg) ?_
                (norm_nonneg _) (hη'0 f hf g hg))
              have := hxn g hg'
              have := hcM g hg'
              have := hψM g hg'
              nlinarith
        _ = ‖ψ f‖ * ((2 * Mc + Mψ) * ∑ g ∈ Fs.erase f, η' f g * ω g) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ => by ring
        _ ≤ ‖ψ f‖ * ((2 * Mc + Mψ) * (η * ω f)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hηw f hf) (by positivity))
              (norm_nonneg _)
        _ = ‖ψ f‖ * (η * (2 * Mc + Mψ) * ω f) := by ring
    have h4 : 1 / 2 * ‖ψ f‖ ^ 2 ≤ ‖ψ f‖ * ((β' + η * (2 * Mc + Mψ)) * ω f) := by
      calc 1 / 2 * ‖ψ f‖ ^ 2 ≤ ⟪ψ f, v f⟫_ℝ + ∑ g ∈ Fs.erase f, ⟪ψ f, a f g (x g)⟫_ℝ := by
            rw [← he]; exact h1
        _ ≤ |⟪ψ f, v f⟫_ℝ| + ∑ g ∈ Fs.erase f, |⟪ψ f, a f g (x g)⟫_ℝ| :=
            add_le_add (le_abs_self _) (Finset.sum_le_sum fun g _ => le_abs_self _)
        _ ≤ ‖ψ f‖ * (β' * ω f) + ‖ψ f‖ * (η * (2 * Mc + Mψ) * ω f) := add_le_add h2 h3
        _ = ‖ψ f‖ * ((β' + η * (2 * Mc + Mψ)) * ω f) := by ring
    rcases (norm_nonneg (ψ f)).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      have := hω f hf
      positivity
    · exact (mul_le_mul_iff_right₀ h0).1 (by nlinarith)
  -- at the maximizers
  have hCm : κ * Mc ≤ α + δ₀ * β' + θ * Mc + 2 * η * Mψ := by
    have h := hC f₀ hf₀
    have hω0 := hω f₀ hf₀
    have e : Mc * ω f₀ = |c f₀| := by rw [hMc, hMc₀]; field_simp
    rw [← e] at h
    exact le_of_mul_le_mul_right (by linarith) hω0
  have hQm : 1 / 2 * Mψ ≤ β' + η * (2 * Mc + Mψ) := by
    have h := hQ f₁ hf₁
    have hω1 := hω f₁ hf₁
    have e : Mψ * ω f₁ = ‖ψ f₁‖ := by rw [hMψ, hMψ₁]; field_simp
    rw [← e] at h
    exact le_of_mul_le_mul_right (by linarith) hω1
  have hψb : 3 / 8 * Mψ ≤ β' + 2 * η * Mc := by
    have : η * Mψ ≤ 1 / 8 * Mψ := mul_le_mul_of_nonneg_right (by linarith) hMψ0
    nlinarith
  have hcb : 5 / 24 * κ * Mc ≤ α + (δ₀ + 6 * η) * β' := by
    have h1 : 7 / 8 * κ * Mc ≤ α + δ₀ * β' + 2 * η * Mψ := by
      have : θ * Mc ≤ κ / 8 * Mc := mul_le_mul_of_nonneg_right (by linarith) hMc0
      linarith
    have h2 : 2 * η * Mψ ≤ 2 * η * (8 / 3 * (β' + 2 * η * Mc)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : 32 / 3 * η ^ 2 * Mc ≤ 2 / 3 * κ * Mc := by
      calc 32 / 3 * η ^ 2 * Mc ≤ 32 / 3 * (κ / 16) * Mc := by gcongr; linarith
        _ = 2 / 3 * κ * Mc := by ring
    have h5 : 16 / 3 * η * β' ≤ 6 * η * β' := by nlinarith [mul_nonneg hη0 hβ]
    nlinarith
  -- conclusion
  intro f hf
  have hω0 := hω f hf
  have hMcb : Mc ≤ 24 / (5 * κ) * (α + (δ₀ + 6 * η) * β') := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have hMψb : Mψ ≤ 8 / 3 * β' + 2 / 3 * Mc := by
    have : 2 * η * Mc ≤ 1 / 4 * Mc := mul_le_mul_of_nonneg_right (by linarith) hMc0
    linarith
  have hfac : 0 ≤ α + (δ₀ + 6 * η) * β' := by positivity
  calc ‖x f‖ ≤ 2 * |c f| + ‖ψ f‖ := hxn f hf
    _ ≤ 2 * (Mc * ω f) + Mψ * ω f := add_le_add (by linarith [hcM f hf]) (hψM f hf)
    _ = (2 * Mc + Mψ) * ω f := by ring
    _ ≤ (13 / κ * (α + (δ₀ + 6 * η) * β') + 3 * β') * ω f := by
        refine mul_le_mul_of_nonneg_right ?_ hω0.le
        have h13 : 8 / 3 * (24 / (5 * κ)) ≤ 13 / κ := by
          rw [show 8 / 3 * (24 / (5 * κ)) = 64 / 5 / κ by field_simp; ring]
          exact div_le_div_of_nonneg_right (by norm_num) hκ.le
        have h1 := mul_le_mul_of_nonneg_right h13 hfac
        have h2 := mul_le_mul_of_nonneg_left hMcb (by norm_num : (0 : ℝ) ≤ 8 / 3)
        have e : 8 / 3 * (24 / (5 * κ) * (α + (δ₀ + 6 * η) * β')) =
            8 / 3 * (24 / (5 * κ)) * (α + (δ₀ + 6 * η) * β') := by ring
        linarith

/-- **Weighted fast resolvent bound**: `fastX_weighted` applied to `x = X⁻¹ v`. -/
theorem fastRes_weighted {κ θ η δ₀ α β' : ℝ} {θ' η' : Fin q → Fin q → ℝ} {ω : Fin q → ℝ}
    (hsymm : ∀ f g (x y : L2), ⟪a f g x, y⟫_ℝ = ⟪x, a g f y⟫_ℝ)
    (hw : ∀ f ∈ Fs, ‖w f‖ = 1)
    (hcoer : ∀ f ∈ Fs, ∀ x : L2, ⟪w f, x⟫_ℝ = 0 → (1 / 2) * ‖x‖ ^ 2 ≤ ⟪x - a f f x, x⟫_ℝ)
    (ζ : Fin q → L2)
    (hζ : ∀ f ∈ Fs, neutralProj (w f) (ζ f) = ζ f - w f ∧
      neutralProj (w f) (ζ f - a f f (ζ f)) = 0)
    (hcharge : ∀ f ∈ Fs, ⟪ζ f, ζ f - a f f (ζ f)⟫_ℝ - β f ≤ -κ)
    (hδ : ∀ f ∈ Fs, ‖ζ f - w f‖ ≤ δ₀)
    (hω : ∀ f ∈ Fs, 0 < ω f)
    (hoff : ∀ f ∈ Fs, ∀ g ∈ Fs, f ≠ g → ‖a f g‖ ≤ η' f g)
    (hcc : ∀ f ∈ Fs, ∀ g ∈ Fs, f ≠ g → |⟪ζ f, a f g (ζ g)⟫_ℝ| ≤ θ' f g)
    (hθw : ∀ f ∈ Fs, ∑ g ∈ Fs.erase f, θ' f g * ω g ≤ θ * ω f)
    (hηw : ∀ f ∈ Fs, ∑ g ∈ Fs.erase f, η' f g * ω g ≤ η * ω f)
    (hκ : 0 < κ) (hδ1 : δ₀ ≤ 1) (hη0 : 0 ≤ η)
    (hθ : 8 * θ ≤ κ) (hη : 8 * η ≤ 1) (hη2 : 16 * η ^ 2 ≤ κ)
    (hunit : IsUnit (fastX a w β Fs)) (hα : 0 ≤ α) (hβ : 0 ≤ β') (v : SiteSpace q)
    (hv : ∀ f ∈ Fs, |⟪w f, v f⟫_ℝ| ≤ α * ω f ∧ ‖neutralProj (w f) (v f)‖ ≤ β' * ω f) :
    ∀ f ∈ Fs, ‖Ring.inverse (fastX a w β Fs) v f‖ ≤
      (13 / κ * (α + (δ₀ + 6 * η) * β') + 3 * β') * ω f := by
  have hXR : fastX a w β Fs (Ring.inverse (fastX a w β Fs) v) = v :=
    congrArg (fun T : SiteSpace q →L[ℝ] SiteSpace q => T v) (Ring.mul_inverse_cancel _ hunit)
  refine fastX_weighted hsymm hw hcoer ζ hζ hcharge hδ hω hoff hcc hθw hηw hκ hδ1 hη0 hθ hη hη2
    hα hβ _ ?_
  rw [hXR]; exact hv

/-! ### The fast elimination at a fixed time

`fastElim - A = A_{iF} X⁻¹ A_{Fk}` with `X = 1 - boostOp = fastX`; with the weighted bound of
`fastRes_weighted` on the column `v = A_{Fk} z` this gives
`‖fastElim - A‖ ≤ c Σ_f ‖A_{if}‖ ω_f` (`norm_fastElim_sub_le`). -/

section Elim

variable {A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)} {w : Fin q → L2} {β : Fin q → ℝ}
  {Fs : Finset (Fin q)}

theorem one_sub_boostOp (t : ℝ) :
    1 - boostOp A w β Fs t = fastX (fun f g => A f g t) w β Fs := rfl

theorem colOp_apply (k : Fin q) (t : ℝ) (z : L2) (f : Fin q) :
    colOp A Fs k t z f = if f ∈ Fs then A f k t z else 0 := by
  simp [colOp]

theorem rowOp_apply (i : Fin q) (t : ℝ) (x : SiteSpace q) :
    rowOp A i Fs t x = ∑ f ∈ Fs, A i f t (x f) := by
  simp [rowOp]

theorem fastElim_sub_apply (i k : Fin q) (t : ℝ) (z : L2) :
    (fastElim A w β Fs i k t - A i k t) z =
      ∑ f ∈ Fs, A i f t (Ring.inverse (1 - boostOp A w β Fs t) (colOp A Fs k t z) f) := by
  simp only [fastElim, add_sub_cancel_left, ContinuousLinearMap.comp_apply, rowOp_apply]

theorem norm_fastElim_sub_le {κ θ η δ₀ α β' : ℝ} {θ' η' : Fin q → Fin q → ℝ} {ω : Fin q → ℝ}
    {i k : Fin q} {t : ℝ}
    (hsymm : ∀ f g (x y : L2), ⟪A f g t x, y⟫_ℝ = ⟪x, A g f t y⟫_ℝ)
    (hw : ∀ f ∈ Fs, ‖w f‖ = 1)
    (hcoer : ∀ f ∈ Fs, ∀ x : L2, ⟪w f, x⟫_ℝ = 0 → (1 / 2) * ‖x‖ ^ 2 ≤ ⟪x - A f f t x, x⟫_ℝ)
    (ζ : Fin q → L2)
    (hζ : ∀ f ∈ Fs, neutralProj (w f) (ζ f) = ζ f - w f ∧
      neutralProj (w f) (ζ f - A f f t (ζ f)) = 0)
    (hcharge : ∀ f ∈ Fs, ⟪ζ f, ζ f - A f f t (ζ f)⟫_ℝ - β f ≤ -κ)
    (hδ : ∀ f ∈ Fs, ‖ζ f - w f‖ ≤ δ₀)
    (hω : ∀ f ∈ Fs, 0 < ω f)
    (hoff : ∀ f ∈ Fs, ∀ g ∈ Fs, f ≠ g → ‖A f g t‖ ≤ η' f g)
    (hcc : ∀ f ∈ Fs, ∀ g ∈ Fs, f ≠ g → |⟪ζ f, A f g t (ζ g)⟫_ℝ| ≤ θ' f g)
    (hθw : ∀ f ∈ Fs, ∑ g ∈ Fs.erase f, θ' f g * ω g ≤ θ * ω f)
    (hηw : ∀ f ∈ Fs, ∑ g ∈ Fs.erase f, η' f g * ω g ≤ η * ω f)
    (hκ : 0 < κ) (hδ0 : 0 ≤ δ₀) (hδ1 : δ₀ ≤ 1) (hη0 : 0 ≤ η)
    (hθ : 8 * θ ≤ κ) (hη : 8 * η ≤ 1) (hη2 : 16 * η ^ 2 ≤ κ)
    (hunit : IsUnit (1 - boostOp A w β Fs t)) (hα : 0 ≤ α) (hβ : 0 ≤ β')
    (hcol : ∀ f ∈ Fs, ‖A f k t‖ ≤ α * ω f)
    (hneu : ∀ f ∈ Fs, ‖neutralProj (w f) ∘L A f k t‖ ≤ β' * ω f) :
    ‖fastElim A w β Fs i k t - A i k t‖ ≤
      (13 / κ * (α + (δ₀ + 6 * η) * β') + 3 * β') * ∑ f ∈ Fs, ‖A i f t‖ * ω f := by
  set c := 13 / κ * (α + (δ₀ + 6 * η) * β') + 3 * β' with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hS0 : 0 ≤ ∑ f ∈ Fs, ‖A i f t‖ * ω f :=
    Finset.sum_nonneg fun f hf => mul_nonneg (norm_nonneg _) (hω f hf).le
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc0 hS0) fun z => ?_
  have hz := norm_nonneg z
  have hR := fastRes_weighted (a := fun f g => A f g t) (w := w) (β := β) (Fs := Fs)
    (α := α * ‖z‖) (β' := β' * ‖z‖) hsymm hw hcoer ζ hζ hcharge hδ hω hoff hcc hθw hηw hκ hδ1
    hη0 hθ hη hη2 hunit (mul_nonneg hα hz) (mul_nonneg hβ hz) (colOp A Fs k t z) (fun f hf => by
      simp only [colOp_apply, hf, ↓reduceIte]
      constructor
      · calc |⟪w f, A f k t z⟫_ℝ| ≤ ‖w f‖ * ‖A f k t z‖ := abs_real_inner_le_norm _ _
          _ = ‖A f k t z‖ := by rw [hw f hf, one_mul]
          _ ≤ ‖A f k t‖ * ‖z‖ := (A f k t).le_opNorm z
          _ ≤ α * ω f * ‖z‖ := mul_le_mul_of_nonneg_right (hcol f hf) hz
          _ = α * ‖z‖ * ω f := by ring
      · calc ‖neutralProj (w f) (A f k t z)‖ = ‖(neutralProj (w f) ∘L A f k t) z‖ := rfl
          _ ≤ ‖neutralProj (w f) ∘L A f k t‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ z
          _ ≤ β' * ω f * ‖z‖ := mul_le_mul_of_nonneg_right (hneu f hf) hz
          _ = β' * ‖z‖ * ω f := by ring)
  rw [fastElim_sub_apply]
  calc ‖∑ f ∈ Fs, A i f t (Ring.inverse (1 - boostOp A w β Fs t) (colOp A Fs k t z) f)‖
      ≤ ∑ f ∈ Fs, ‖A i f t (Ring.inverse (1 - boostOp A w β Fs t) (colOp A Fs k t z) f)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ f ∈ Fs, ‖A i f t‖ * (c * ‖z‖ * ω f) := Finset.sum_le_sum fun f hf =>
        ((A i f t).le_opNorm _).trans (mul_le_mul_of_nonneg_left
          ((hR f hf).trans_eq (by rw [hc]; ring)) (norm_nonneg _))
    _ = c * (∑ f ∈ Fs, ‖A i f t‖ * ω f) * ‖z‖ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun f _ => by ring
end Elim

end LTFixedRank