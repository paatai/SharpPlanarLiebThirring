import LTFixedRank.Tree.Completions.Columns
import LTFixedRank.Spectral.AbstractInertia
import LTFixedRank.Tree.Split.Cauchy

/-!
# All-order real Cauchy bounds for the completions (interface)

Input of `exists_strip_of_cauchy` (`Tree/Completions/Strip.lean`): the real completions
`f = compF`, `c = compC`, `E = compE` of a node are smooth on an open neighbourhood of the window,
with Cauchy bounds from order one on (`K m! ρ^{-m}` for `f` and `c`,
`K γ m! ρ^{-m} (1 + W_i)(1 + W_k)` for `E`, `W` the column weights of `compE_col`), and
`c`, `E` are symmetric.

Route (paper §6.1): `neutralOp w B = 1 - QBQ`, so `ζ = (1 + R Q A) w` with `R = (1 - QAQ)⁻¹`;
by the symmetry of the blocks, `f = m⁻¹ ⟪w, (1 + A Q R)(1 - A)(1 + R Q A) w⟫`, `c` likewise with
`A_ik`, and `E = d_i d_k ⟪column_i, N⁻¹ column_k⟫` with `N = 1 - Π A_S Π`, all matrix elements of
products of block families and inverses (`Tree/Split/Cauchy.lean`).

The hypothesis `hstrip` is the `γ`-scaled form of `NodeHyp.strip` (agreed change, pending in
`Tree/Split/Node.lean`).
-/

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

/-! ### Generic Cauchy bounds for one site -/

section Generic

theorem norm_inverse_one_sub_le_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {B : E →L[ℝ] E} (hB : ‖B‖ ≤ 1 / 2) : ‖Ring.inverse (1 - B)‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y => ?_
  have h := norm_inverse_one_sub_apply_le (hB.trans_lt (by norm_num)) y
  have := norm_nonneg (Ring.inverse (1 - B) y)
  nlinarith

/-- Composition `compL` as a bilinear map of norm at most one. -/
abbrev compBL : (L2 →L[ℝ] L2) →L[ℝ] (L2 →L[ℝ] L2) →L[ℝ] (L2 →L[ℝ] L2) :=
  ContinuousLinearMap.compL ℝ L2 L2 L2

/-- Application `T, v ↦ T v` as a bilinear map of norm at most one. -/
abbrev applyBL : (L2 →L[ℝ] L2) →L[ℝ] L2 →L[ℝ] L2 := ContinuousLinearMap.id ℝ (L2 →L[ℝ] L2)

set_option maxHeartbeats 1000000 in
/-- Cauchy bounds for `ζ = compVec w A` from those of `A`, when `‖Q A‖ ≤ 1/2` on `s`. -/
theorem cauchyBound_compVec {A : ℝ → (L2 →L[ℝ] L2)} {w : L2} (hw : ‖w‖ = 1) {U₀ s : Set ℝ}
    (hU₀ : IsOpen U₀) (hsU₀ : s ⊆ U₀)
    {KA γ ρ : ℝ} (hρ : 0 < ρ) (hKA : 0 ≤ KA) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hA : CauchyBound A U₀ s (fun _ => KA) γ ρ)
    (hQA : ∀ t ∈ s, ‖neutralProj w ∘L A t‖ ≤ 1 / 2) :
    ∃ U : Set ℝ, IsOpen U ∧ s ⊆ U ∧
      CauchyBound (fun t => compVec w (A t)) U s (fun _ => 1 + 2 * KA) γ
        (ρ / 4 / (2 + 4 * KA * 2) / 4) := by
  set Q := neutralProj w
  have hQ : ‖Q‖ ≤ 1 := norm_neutralProj_le hw
  have hsu : s ⊆ U₀ := hsU₀
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  have hQc := CauchyBound.const Q U₀ s hγ0 hρ
  have hQc2 := CauchyBound.const Q U₀ s hγ0 hρ2
  -- `A Q` and `Q A Q`
  have hAQ := hA.bilinear hQc hU₀ hsu hρ hγ0 hγ1 compBL (ContinuousLinearMap.norm_compL_le ℝ L2 L2 L2)
  have hB := hQc2.bilinear hAQ hU₀ hsu hρ2 hγ0 hγ1 compBL (ContinuousLinearMap.norm_compL_le ℝ L2 L2 L2)
  have hBe : ∀ t, compBL Q (compBL (A t) Q) = Q ∘L A t ∘L Q := fun t => rfl
  have hBn : ∀ t ∈ s, ‖compBL Q (compBL (A t) Q)‖ ≤ 1 / 2 := fun t ht => by
    rw [hBe]; exact (norm_QBQ_le hw (A t)).trans (hQA t ht)
  have hBK : ∀ t ∈ s, ‖Q‖ * (KA * ‖Q‖) ≤ KA := fun t _ => by
    calc ‖Q‖ * (KA * ‖Q‖) ≤ 1 * (KA * 1) := by gcongr
      _ = KA := by ring
  obtain ⟨U, hU, hsU, hUU₀, hR⟩ := hB.inverse hU₀ hsu (by positivity) hKA
    (by norm_num : (0 : ℝ) ≤ 2) hγ0 hγ1 hBK
    (fun t ht => isUnit_one_sub ((hBn t ht).trans_lt (by norm_num)))
    (fun t ht => norm_inverse_one_sub_le_two (hBn t ht))
  set ρ₁ := ρ / 2 / 2 / (2 + 4 * KA * 2)
  have hρ₁ : 0 < ρ₁ := by positivity
  have hρ₁le : ρ₁ ≤ ρ / 2 :=
    (div_le_self (by positivity : (0 : ℝ) ≤ ρ / 2 / 2) (by nlinarith : (1 : ℝ) ≤ 2 + 4 * KA * 2)).trans
      (by linarith)
  -- `Q A`
  have hQA' := ((hQc.bilinear hA hU₀ hsu hρ hγ0 hγ1 compBL (ContinuousLinearMap.norm_compL_le ℝ L2 L2 L2)).subset
    hUU₀ le_rfl).mono hγ0 (fun t _ => (by
      calc ‖Q‖ * KA ≤ 1 * KA := by gcongr
        _ = KA := one_mul KA : ‖Q‖ * KA ≤ KA)) le_rfl hρ₁ hρ₁le
  have hRQA := hR.bilinear hQA' hU hsU hρ₁ hγ0 hγ1 compBL (ContinuousLinearMap.norm_compL_le ℝ L2 L2 L2)
  have h1 := CauchyBound.const (1 : L2 →L[ℝ] L2) U s hγ0 (half_pos hρ₁)
  have hZ := h1.add hRQA hU hsU
  have hwc := CauchyBound.const w U s hγ0 (half_pos hρ₁)
  have hζ := hZ.bilinear hwc hU hsU (half_pos hρ₁) hγ0 hγ1 applyBL ContinuousLinearMap.norm_id_le
  refine ⟨U, hU, hsU, ?_⟩
  have hρ₂ : ρ₁ / 2 / 2 = ρ / 4 / (2 + 4 * KA * 2) / 4 := by ring
  rw [← hρ₂]
  refine (hζ.congr hU hsU fun t _ => ?_).mono hγ0 (fun t _ => ?_) le_rfl (by positivity) le_rfl
  · have e1 : compBL Q (A t) = Q ∘L A t := rfl
    have e2 : ∀ X Y : L2 →L[ℝ] L2, compBL X Y = X ∘L Y := fun X Y => rfl
    have e3 : compVec w (A t) = w + Ring.inverse (1 - Q ∘L A t ∘L Q) (Q (A t w)) := by
      rw [compVec, neutralOp_eq hw]
    refine Eq.trans ?_ e3.symm
    show (1 + compBL (Ring.inverse (1 - compBL Q (compBL (A t) Q))) (compBL Q (A t))) w = _
    rfl
  · have h1n : ‖(1 : L2 →L[ℝ] L2)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    simp only [hw, mul_one]
    linarith

/-- Inner products of two vector families. -/
theorem CauchyBound.inner {u v : ℝ → L2} {U s : Set ℝ} {Au Av : ℝ → ℝ} {ε ρ : ℝ}
    (hu : CauchyBound u U s Au ε ρ) (hv : CauchyBound v U s Av ε ρ) (hU : IsOpen U)
    (hsU : s ⊆ U) (hρ : 0 < ρ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    CauchyBound (fun t => ⟪u t, v t⟫_ℝ) U s (fun t => Au t * Av t) ε (ρ / 2) :=
  hu.bilinear hv hU hsU hρ hε0 hε1 (innerSL ℝ) (norm_innerSL_le ℝ)

/-- Application of an operator family to a vector family. -/
theorem CauchyBound.apply {T : ℝ → (L2 →L[ℝ] L2)} {v : ℝ → L2} {U s : Set ℝ} {AT Av : ℝ → ℝ}
    {ε ρ : ℝ} (hT : CauchyBound T U s AT ε ρ) (hv : CauchyBound v U s Av ε ρ) (hU : IsOpen U)
    (hsU : s ⊆ U) (hρ : 0 < ρ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    CauchyBound (fun t => T t (v t)) U s (fun t => AT t * Av t) ε (ρ / 2) :=
  hT.bilinear hv hU hsU hρ hε0 hε1 applyBL ContinuousLinearMap.norm_id_le

/-- Multiplication of a scalar family by a constant. -/
theorem CauchyBound.const_mul {g : ℝ → ℝ} {U s : Set ℝ} {A : ℝ → ℝ} {ε ρ : ℝ}
    (hg : CauchyBound g U s A ε ρ) (hU : IsOpen U) (hsU : s ⊆ U) (c : ℝ) :
    CauchyBound (fun t => c * g t) U s (fun t => |c| * A t) ε ρ := by
  have h := hg.clm hU hsU (c • ContinuousLinearMap.id ℝ ℝ) (abs_nonneg c) (by
    refine (norm_smul_le c (ContinuousLinearMap.id ℝ ℝ)).trans ?_
    calc ‖c‖ * ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ ‖c‖ * 1 := by
          gcongr; exact ContinuousLinearMap.norm_id_le
      _ = |c| := by rw [mul_one, Real.norm_eq_abs])
  exact ⟨by simpa using h.smooth, fun t ht m => by simpa using h.bound t ht m⟩

/-- The slot embedding `L² → ⊕ L²`. -/
def embL (q : ℕ) (i : Fin q) : L2 →L[ℝ] SiteSpace q :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q => L2)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℝ (fun _ : Fin q => L2) i

/-- The slot projection `⊕ L² → L²`. -/
def projL (q : ℕ) (k : Fin q) : SiteSpace q →L[ℝ] L2 := PiLp.proj 2 (fun _ : Fin q => L2) k

theorem embL_apply (q : ℕ) (i : Fin q) (v : L2) (j : Fin q) :
    embL q i v j = if j = i then v else 0 := by
  show (Pi.single i v : Fin q → L2) j = _
  rw [Pi.single_apply]

theorem norm_embL_le (q : ℕ) (i : Fin q) : ‖embL q i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  have : embL q i v = PiLp.single 2 i v := rfl
  rw [this, PiLp.norm_single, one_mul]

theorem norm_projL_le (q : ℕ) (k : Fin q) : ‖projL q k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact PiLp.norm_apply_le x k

end Generic

namespace TreeNode

variable (P : TreeNode C)

set_option maxHeartbeats 4000000 in
/-- The `E` part of `strip_cauchy_bounds`. -/
theorem strip_cauchy_E (S : Finset (Fin F.q)) (hS : S ⊆ P.sites) (K₀ ρ₀ : ℝ) (hρ₀ : 0 < ρ₀)
    (hs : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n),
      ∀ i ∈ P.sites, ∀ k ∈ P.sites, ∀ m : ℕ, 1 ≤ m →
        ‖iteratedDeriv m (P.hyp.A n i k) t‖ ≤ K₀ * T.γ n * m.factorial * ρ₀⁻¹ ^ m) :
    ∃ K ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∃ U : Set ℝ, IsOpen U ∧
      Set.Icc (P.hyp.lo n) (P.hyp.hi n) ⊆ U ∧
      (∀ i ∈ S, ∀ k ∈ S, ContDiffOn ℝ (⊤ : ℕ∞) (P.compE n S i k) U) ∧
      (∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n), ∀ i ∈ S, ∀ k ∈ S, ∀ m : ℕ, 1 ≤ m →
        ‖iteratedDeriv m (P.compE n S i k) t‖ ≤
          K * T.γ n * m.factorial * ρ⁻¹ ^ m *
            ((1 + C.colWeight n S i t) * (1 + C.colWeight n S k t))) := by
  obtain ⟨Kb, hb⟩ := P.hyp.bounds
  set KA := max (max K₀ Kb) 0 with hKAdef
  have hKA : 0 ≤ KA := le_max_right _ _
  have hK₀ : K₀ ≤ KA := (le_max_left _ _).trans (le_max_left _ _)
  have hKb : Kb ≤ KA := (le_max_right _ _).trans (le_max_left _ _)
  set cζ := 1 + 2 * KA with hcζ
  have hcζ0 : 0 ≤ cζ := by positivity
  set ρζ := ρ₀ / 4 / (2 + 4 * KA * 2) / 4 with hρζ
  have hρζ0 : 0 < ρζ := by positivity
  have hρζle : ρζ ≤ ρ₀ / 2 := by
    rw [hρζ]
    have : (1 : ℝ) ≤ 2 + 4 * KA * 2 := by nlinarith
    calc ρ₀ / 4 / (2 + 4 * KA * 2) / 4 ≤ ρ₀ / 4 / 1 / 4 := by gcongr
      _ ≤ ρ₀ / 2 := by linarith
  set KN := (F.q : ℝ) * ((S.card : ℝ) ^ 2 * KA) * F.q with hKN
  have hKN0 : 0 ≤ KN := by positivity
  set ρB := ρ₀ / 2 / 2 / 2 / 2
  set ρN := ρB / (2 + 4 * KN * 2)
  have hρN : 0 < ρN := by positivity
  set ρ1 := min (ρζ / 2) ρN
  have hρ1 : 0 < ρ1 := lt_min (half_pos hρζ0) hρN
  set KE := 2 * cζ ^ 2 * ((S.card : ℝ) * KA + 1) ^ 2
  refine ⟨KE, ρ1 / 2 / 2, by positivity, ?_⟩
  filter_upwards [hs, hb, P.hyp.neutral (1 / 2) (by norm_num), P.hyp.mixed 1 one_pos, P.mass_ge,
    T.γ_lim.eventually (ge_mem_nhds one_pos), P.hyp.smooth, P.norm_jointB_le_half S hS] with
    n hsn hbn hNn hMn hμn hγ1 hsmo hJn
  set s := Set.Icc (P.hyp.lo n) (P.hyp.hi n)
  have hγ0 : 0 < T.γ n := T.γ_pos n
  obtain ⟨U₀, hU₀o, hsu, hsmo⟩ := hsmo
  -- the blocks
  have hA : ∀ i ∈ P.sites, ∀ k ∈ P.sites,
      CauchyBound (P.hyp.A n i k) U₀ s (fun _ => KA) (T.γ n) ρ₀ := by
    intro i hi k hk
    refine ⟨(hsmo i hi k hk).of_le le_top, fun t ht m => ?_⟩
    rcases m with _ | m
    · simp only [cauchyWt_zero, iteratedDeriv_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
        pow_zero]
      exact ((hbn t ht i hi k hk).1).trans hKb
    · rw [cauchyWt_of_pos _ (by omega)]
      refine (hsn t ht i hi k hk (m + 1) (by omega)).trans ?_
      gcongr
  -- the completed charge vectors (all-order bounds)
  have hsite : ∀ i ∈ S, ∃ U : Set ℝ, IsOpen U ∧ s ⊆ U ∧
      CauchyBound (P.zeta n i) U s (fun _ => cζ) (T.γ n) ρζ := fun i hi =>
    cauchyBound_compVec (P.hyp.norm_w n i) hU₀o hsu hρ₀ hKA hγ0.le hγ1 (hA i (hS hi) i (hS hi))
      (fun t ht => hNn t ht i (hS hi))
  choose! Uf hUfo hsUf hζ using hsite
  -- the joint neutral block
  have hPi : ‖P.siteNeutral n S‖ ≤ F.q := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    refine (norm_le_sum_norm _).trans ?_
    calc ∑ i, ‖P.siteNeutral n S x i‖ ≤ ∑ _i : Fin F.q, ‖x‖ := Finset.sum_le_sum fun i _ => by
          rw [P.siteNeutral_apply]
          split_ifs
          · exact (norm_neutralProj_apply_le (P.hyp.norm_w n i) _).trans (PiLp.norm_apply_le x i)
          · simp
      _ = F.q * ‖x‖ := by simp
  have hblk : ∀ i ∈ S, ∀ k ∈ S, CauchyBound (fun t => embL F.q i ∘L P.hyp.A n i k t ∘L projL F.q k)
      U₀ s (fun _ => KA) (T.γ n) (ρ₀ / 2 / 2) := by
    intro i hi k hk
    have h1 := (hA i (hS hi) k (hS hk)).bilinear (CauchyBound.const (projL F.q k) U₀ s hγ0.le
      hρ₀) hU₀o hsu hρ₀ hγ0.le hγ1 (ContinuousLinearMap.compL ℝ (SiteSpace F.q) L2 L2)
      (ContinuousLinearMap.norm_compL_le ℝ _ _ _)
    have h2 := (CauchyBound.const (embL F.q i) U₀ s hγ0.le (half_pos hρ₀)).bilinear h1
      hU₀o hsu (half_pos hρ₀) hγ0.le hγ1
      (ContinuousLinearMap.compL ℝ (SiteSpace F.q) L2 (SiteSpace F.q))
      (ContinuousLinearMap.norm_compL_le ℝ _ _ _)
    refine h2.mono hγ0.le (fun t _ => ?_) le_rfl (by positivity) le_rfl
    have := norm_embL_le F.q i
    have := norm_projL_le F.q k
    calc ‖embL F.q i‖ * (KA * ‖projL F.q k‖) ≤ 1 * (KA * 1) := by gcongr
      _ = KA := by ring
  have hbo := CauchyBound.sum (S ×ˢ S) (f := fun p t => embL F.q p.1 ∘L P.hyp.A n p.1 p.2 t ∘L
    projL F.q p.2) (A := fun _ _ => KA) (fun p hp => hblk p.1 (Finset.mem_product.1 hp).1 p.2
      (Finset.mem_product.1 hp).2) hU₀o hsu hγ0.le (by positivity)
  have hboe : ∀ t, ∑ p ∈ S ×ˢ S, embL F.q p.1 ∘L P.hyp.A n p.1 p.2 t ∘L projL F.q p.2 =
      blockOp (fun i k => P.hyp.A n i k t) S := fun t => by
    rw [blockOp, Finset.sum_product]; rfl
  have hJ1 := (CauchyBound.const (P.siteNeutral n S) U₀ s hγ0.le (by positivity)).bilinear
    ((hbo.congr hU₀o hsu fun t _ => hboe t).bilinear
      (CauchyBound.const (P.siteNeutral n S) U₀ s hγ0.le (by positivity)) hU₀o hsu
      (by positivity) hγ0.le hγ1 (ContinuousLinearMap.compL ℝ (SiteSpace F.q) (SiteSpace F.q)
        (SiteSpace F.q)) (ContinuousLinearMap.norm_compL_le ℝ _ _ _))
    hU₀o hsu (by positivity) hγ0.le hγ1
    (ContinuousLinearMap.compL ℝ (SiteSpace F.q) (SiteSpace F.q) (SiteSpace F.q))
    (ContinuousLinearMap.norm_compL_le ℝ _ _ _)
  have hJ : CauchyBound (P.jointB n S) U₀ s (fun _ => KN) 1 ρB := by
    refine (hJ1.congr hU₀o hsu fun t _ => rfl).mono hγ0.le (fun t _ => ?_) hγ1
      (by positivity) le_rfl
    simp only [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
    have hn := norm_nonneg (P.siteNeutral n S)
    calc ‖P.siteNeutral n S‖ * (((S.card : ℝ) * S.card) * KA * ‖P.siteNeutral n S‖) ≤
          F.q * (((S.card : ℝ) * S.card) * KA * F.q) := by gcongr
      _ = KN := by rw [hKN]; ring
  obtain ⟨UN, hUNo, hsUN, -, hNinv⟩ := hJ.inverse hU₀o hsu (by positivity) hKN0
    (by norm_num : (0 : ℝ) ≤ 2) zero_le_one le_rfl (fun t _ => le_rfl)
    (fun t ht => isUnit_one_sub ((hJn t ht).trans_lt (by norm_num)))
    (fun t ht => norm_inverse_one_sub_le_two (hJn t ht))
  -- the common open set
  set U := (⋂ i ∈ S, Uf i) ∩ UN ∩ U₀
  have hUo : IsOpen U :=
    ((isOpen_biInter_finset fun i hi => hUfo i hi).inter hUNo).inter hU₀o
  have hsU : s ⊆ U :=
    Set.subset_inter (Set.subset_inter (Set.subset_iInter₂ fun i hi => hsUf i hi) hsUN) hsu
  have hUUf : ∀ i ∈ S, U ⊆ Uf i := fun i hi =>
    Set.inter_subset_left.trans (Set.inter_subset_left.trans (Set.biInter_subset_of_mem hi))
  -- the neutral parts `Q_k A_{ki}` of the mixed blocks
  set K0 : Fin F.q → Fin F.q → ℝ → ℝ := fun k i t => besselK0 (Real.exp t * ‖C.x n k - C.x n i‖)
  have hK0 : ∀ k i t, 0 ≤ K0 k i t := fun k i t => besselK0_nonneg _
  have hQA : ∀ i ∈ S, ∀ k ∈ S, k ≠ i → CauchyBound (fun t => neutralProj (P.hyp.w n k) ∘L
      P.hyp.A n k i t) U s (fun t => T.γ n * (KA + K0 k i t)) 1 ρζ := by
    intro i hi k hk hki
    have hQ := norm_neutralProj_le (P.hyp.norm_w n k)
    have h := ((CauchyBound.const (neutralProj (P.hyp.w n k)) U₀ s hγ0.le hρ₀).bilinear
      (hA k (hS hk) i (hS hi)) hU₀o hsu hρ₀ hγ0.le hγ1
      (ContinuousLinearMap.compL ℝ L2 L2 L2) (ContinuousLinearMap.norm_compL_le ℝ _ _ _)).subset
        (Set.inter_subset_right : U ⊆ U₀) le_rfl
    refine ⟨h.smooth, fun t ht m => ?_⟩
    have hf : (0 : ℝ) ≤ m.factorial := by positivity
    have hρm : (2 / ρ₀) ^ m ≤ ρζ⁻¹ ^ m := pow_le_pow_left₀ (by positivity)
      (by rw [← inv_div]; exact inv_anti₀ hρζ0 hρζle) m
    rcases m with _ | m
    · simp only [cauchyWt_zero, iteratedDeriv_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
        pow_zero]
      set R := P.hyp.A n k i t - (chargeWeight (P.hyp.μ n) k i * K0 k i t) •
        rankOneOp (P.hyp.w n k) (P.hyp.w n i)
      have hR : ‖R‖ ≤ 1 * T.γ n * K0 k i t := hMn t ht k (hS hk) i (hS hi) hki
      have e : neutralProj (P.hyp.w n k) ∘L P.hyp.A n k i t = neutralProj (P.hyp.w n k) ∘L R := by
        refine ContinuousLinearMap.ext fun x => ?_
        simp only [R, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.smul_apply, map_sub, map_smul,
          neutralProj_rankOneOp (P.hyp.norm_w n k), smul_zero, sub_zero]
      rw [e]
      calc ‖neutralProj (P.hyp.w n k) ∘L R‖ ≤ ‖neutralProj (P.hyp.w n k)‖ * ‖R‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (1 * T.γ n * K0 k i t) := by gcongr
        _ ≤ T.γ n * (KA + K0 k i t) := by nlinarith [hK0 k i t]
    · have hb := h.deriv_le ht (m := m + 1) (by omega)
      rw [cauchyWt_of_pos _ (by omega), mul_one]
      refine hb.trans ?_
      have e : (ρ₀ / 2)⁻¹ = 2 / ρ₀ := by rw [inv_div]
      rw [e]
      have hK0' := hK0 k i t
      calc ‖neutralProj (P.hyp.w n k)‖ * KA * T.γ n * (m + 1).factorial * (2 / ρ₀) ^ (m + 1)
          ≤ 1 * KA * T.γ n * (m + 1).factorial * ρζ⁻¹ ^ (m + 1) := by gcongr
        _ ≤ T.γ n * (KA + K0 k i t) * (m + 1).factorial * ρζ⁻¹ ^ (m + 1) := by
          have : 0 ≤ T.γ n * (m + 1).factorial * ρζ⁻¹ ^ (m + 1) := by positivity
          nlinarith
  -- the columns
  have hX : ∀ i ∈ S, CauchyBound (P.column n S i) U s
      (fun t => ∑ k ∈ S.erase i, T.γ n * (KA + K0 k i t) * cζ) 1 (ρζ / 2) := by
    intro i hi
    have hζ1 := ((hζ i hi).subset (hUUf i hi) le_rfl).mono hγ0.le (fun _ _ => le_rfl) hγ1
      hρζ0 le_rfl
    have hg : ∀ k ∈ S.erase i, CauchyBound (fun t => embL F.q k (neutralProj (P.hyp.w n k)
        (P.hyp.A n k i t (P.zeta n i t)))) U s (fun t => T.γ n * (KA + K0 k i t) * cζ) 1
        (ρζ / 2) := by
      intro k hk
      obtain ⟨hki, hkS⟩ := Finset.mem_erase.1 hk
      have h := ((hQA i hi k hkS hki).apply hζ1 hUo hsU hρζ0 zero_le_one le_rfl).clm hUo hsU
        (embL F.q k) zero_le_one (norm_embL_le F.q k)
      exact ⟨h.smooth, fun t ht m => by simpa using h.bound t ht m⟩
    have hsum := CauchyBound.sum (S.erase i) hg hUo hsU zero_le_one (half_pos hρζ0)
    refine hsum.congr hUo hsU fun t _ => ?_
    refine PiLp.ext fun j => ?_
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    have hcol : P.column n S i t j = if j ∈ S ∧ j ≠ i then
        neutralProj (P.hyp.w n j) (P.hyp.A n j i t (P.zeta n i t)) else 0 := rfl
    rw [hcol]
    simp_rw [embL_apply]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_erase, and_comm]
  -- `N⁻¹` as a family
  have hN : CauchyBound (fun t => Ring.inverse (P.jointNeutral n S t)) U s (fun _ => 2) 1 ρN :=
    (hNinv.subset (Set.inter_subset_left.trans Set.inter_subset_right) le_rfl).congr hUo hsU
      fun t _ => by
      rw [P.jointNeutral_eq]
  have hm : ∀ i ∈ S, ∀ k ∈ S, T.γ n ≤ chargeWeight (P.hyp.μ n) i k := fun i hi k hk =>
    chargeWeight_ge hγ0 (hμn i (hS hi)) (hμn k (hS hk))
  refine ⟨U, hUo, hsU, ?_⟩
  have hE : ∀ i ∈ S, ∀ k ∈ S, CauchyBound (P.compE n S i k) U s
      (fun t => |(Real.sqrt (chargeWeight (P.hyp.μ n) i i))⁻¹ *
        (Real.sqrt (chargeWeight (P.hyp.μ n) k k))⁻¹| *
        ((∑ l ∈ S.erase i, T.γ n * (KA + K0 l i t) * cζ) *
          (2 * ∑ l ∈ S.erase k, T.γ n * (KA + K0 l k t) * cζ))) 1 (ρ1 / 2 / 2) := by
    intro i hi k hk
    have hXk := (hX k hk).mono zero_le_one (fun _ _ => le_rfl) le_rfl hρ1 (min_le_left _ _)
    have hXi := (hX i hi).mono zero_le_one (fun _ _ => le_rfl) le_rfl (half_pos hρ1)
      ((half_le_self hρ1.le).trans (min_le_left _ _))
    have hN1 := hN.mono zero_le_one (fun _ _ => le_rfl) le_rfl hρ1 (min_le_right _ _)
    have hY := hN1.bilinear hXk hUo hsU hρ1 zero_le_one le_rfl
      (ContinuousLinearMap.id ℝ (SiteSpace F.q →L[ℝ] SiteSpace F.q)) ContinuousLinearMap.norm_id_le
    have hin := hXi.bilinear hY hUo hsU (half_pos hρ1) zero_le_one le_rfl (innerSL ℝ)
      (norm_innerSL_le ℝ)
    exact hin.const_mul hUo hsU _
  refine ⟨fun i hi k hk => (hE i hi k hk).smooth, fun t ht i hi k hk m hm1 => ?_⟩
  refine ((hE i hi k hk).deriv_le ht hm1).trans ?_
  -- the amplitude
  have hai : ∀ l ∈ S, (Real.sqrt (chargeWeight (P.hyp.μ n) l l))⁻¹ ≤ (Real.sqrt (T.γ n))⁻¹ :=
    fun l hl => inv_anti₀ (Real.sqrt_pos.2 hγ0) (Real.sqrt_le_sqrt (hm l hl l hl))
  have hprod : |(Real.sqrt (chargeWeight (P.hyp.μ n) i i))⁻¹ *
      (Real.sqrt (chargeWeight (P.hyp.μ n) k k))⁻¹| ≤ (T.γ n)⁻¹ := by
    rw [abs_of_nonneg (by positivity)]
    calc _ ≤ (Real.sqrt (T.γ n))⁻¹ * (Real.sqrt (T.γ n))⁻¹ :=
          mul_le_mul (hai i hi) (hai k hk) (by positivity) (by positivity)
      _ = (T.γ n)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hγ0.le]
  have hcol : ∀ l ∈ S, ∑ l' ∈ S.erase l, T.γ n * (KA + K0 l' l t) * cζ ≤
      T.γ n * cζ * ((S.card : ℝ) * KA + 1) * (1 + C.colWeight n S l t) := by
    intro l hl
    have hW : C.colWeight n S l t = ∑ l' ∈ S.erase l, K0 l' l t := by
      unfold ShallowCells.colWeight
      refine Finset.sum_congr rfl fun l' _ => ?_
      simp only [K0, ShallowCells.dist, norm_sub_rev]
    have hW0 : 0 ≤ C.colWeight n S l t := Finset.sum_nonneg fun _ _ => besselK0_nonneg _
    have e : ∑ l' ∈ S.erase l, T.γ n * (KA + K0 l' l t) * cζ =
        T.γ n * cζ * (((S.erase l).card : ℝ) * KA + C.colWeight n S l t) := by
      have e1 : ∑ l' ∈ S.erase l, T.γ n * (KA + K0 l' l t) * cζ =
          ∑ l' ∈ S.erase l, (T.γ n * cζ * KA + T.γ n * cζ * K0 l' l t) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [e1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hW]
      ring
    rw [e]
    have hcard : ((S.erase l).card : ℝ) ≤ S.card := by
      exact_mod_cast Finset.card_erase_le
    have h1 : ((S.erase l).card : ℝ) * KA + C.colWeight n S l t ≤
        ((S.card : ℝ) * KA + 1) * (1 + C.colWeight n S l t) := by
      have : 0 ≤ (S.card : ℝ) * KA := by positivity
      nlinarith
    have : 0 ≤ T.γ n * cζ := by positivity
    calc T.γ n * cζ * (((S.erase l).card : ℝ) * KA + C.colWeight n S l t)
        ≤ T.γ n * cζ * (((S.card : ℝ) * KA + 1) * (1 + C.colWeight n S l t)) := by gcongr
      _ = _ := by ring
  have hci := hcol i hi
  have hck := hcol k hk
  have hsi : 0 ≤ ∑ l ∈ S.erase i, T.γ n * (KA + K0 l i t) * cζ :=
    Finset.sum_nonneg fun l _ => by have := hK0 l i t; positivity
  have hsk : 0 ≤ ∑ l ∈ S.erase k, T.γ n * (KA + K0 l k t) * cζ :=
    Finset.sum_nonneg fun l _ => by have := hK0 l k t; positivity
  have hWi : 0 ≤ 1 + C.colWeight n S i t := by
    have : 0 ≤ C.colWeight n S i t := Finset.sum_nonneg fun _ _ => besselK0_nonneg _
    linarith
  have hWk : 0 ≤ 1 + C.colWeight n S k t := by
    have : 0 ≤ C.colWeight n S k t := Finset.sum_nonneg fun _ _ => besselK0_nonneg _
    linarith
  have hf : (0 : ℝ) ≤ m.factorial := by positivity
  set a := |(Real.sqrt (chargeWeight (P.hyp.μ n) i i))⁻¹ *
      (Real.sqrt (chargeWeight (P.hyp.μ n) k k))⁻¹|
  have ha0 : 0 ≤ a := abs_nonneg _
  set Xi := ∑ l ∈ S.erase i, T.γ n * (KA + K0 l i t) * cζ
  set Xk := ∑ l ∈ S.erase k, T.γ n * (KA + K0 l k t) * cζ
  set Bi := T.γ n * cζ * ((S.card : ℝ) * KA + 1) * (1 + C.colWeight n S i t)
  set Bk := T.γ n * cζ * ((S.card : ℝ) * KA + 1) * (1 + C.colWeight n S k t)
  have hamp : a * (Xi * (2 * Xk)) ≤ KE * T.γ n * ((1 + C.colWeight n S i t) *
      (1 + C.colWeight n S k t)) := by
    calc a * (Xi * (2 * Xk)) ≤ (T.γ n)⁻¹ * (Bi * (2 * Bk)) := by gcongr
      _ = KE * T.γ n * ((1 + C.colWeight n S i t) * (1 + C.colWeight n S k t)) := by
        simp only [Bi, Bk, KE]
        field_simp
  have hpos : 0 ≤ m.factorial * (ρ1 / 2 / 2)⁻¹ ^ m := by positivity
  calc a * (Xi * (2 * Xk)) * 1 * m.factorial * (ρ1 / 2 / 2)⁻¹ ^ m
      = (a * (Xi * (2 * Xk))) * (m.factorial * (ρ1 / 2 / 2)⁻¹ ^ m) := by ring
    _ ≤ (KE * T.γ n * ((1 + C.colWeight n S i t) * (1 + C.colWeight n S k t))) *
        (m.factorial * (ρ1 / 2 / 2)⁻¹ ^ m) := by gcongr
    _ = _ := by ring

/-- **All-order Cauchy bounds for the completions** (interface; owner: the `Cauchy.lean` author). -/
theorem strip_cauchy_bounds (S : Finset (Fin F.q)) (hS : S ⊆ P.sites)
    (hstrip : ∃ K ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n),
      ∀ i ∈ P.sites, ∀ k ∈ P.sites, ∀ m : ℕ, 1 ≤ m →
        ‖iteratedDeriv m (P.hyp.A n i k) t‖ ≤ K * T.γ n * m.factorial * ρ⁻¹ ^ m) :
    ∃ K ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∃ U : Set ℝ, IsOpen U ∧
      Set.Icc (P.hyp.lo n) (P.hyp.hi n) ⊆ U ∧
      (∀ i ∈ S, ContDiffOn ℝ (⊤ : ℕ∞) (P.compF n i) U) ∧
      (∀ i ∈ S, ∀ k ∈ S, ContDiffOn ℝ (⊤ : ℕ∞) (P.compC n i k) U) ∧
      (∀ i ∈ S, ∀ k ∈ S, ContDiffOn ℝ (⊤ : ℕ∞) (P.compE n S i k) U) ∧
      (∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n), ∀ i ∈ S, ∀ m : ℕ, 1 ≤ m →
        |iteratedDeriv m (P.compF n i) t| ≤ K * m.factorial * ρ⁻¹ ^ m) ∧
      (∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n), ∀ i ∈ S, ∀ k ∈ S, ∀ m : ℕ, 1 ≤ m →
        |iteratedDeriv m (P.compC n i k) t| ≤ K * m.factorial * ρ⁻¹ ^ m) ∧
      (∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n), ∀ i ∈ S, ∀ k ∈ S, ∀ m : ℕ, 1 ≤ m →
        |iteratedDeriv m (P.compE n S i k) t| ≤
          K * T.γ n * m.factorial * ρ⁻¹ ^ m *
            ((1 + C.colWeight n S i t) * (1 + C.colWeight n S k t))) := by
  obtain ⟨K₀, ρ₀, hρ₀, hs⟩ := hstrip
  obtain ⟨Kb, hb⟩ := P.hyp.bounds
  set KA := max (max K₀ Kb) 0 with hKAdef
  have hKA : 0 ≤ KA := le_max_right _ _
  have hK₀ : K₀ ≤ KA := (le_max_left _ _).trans (le_max_left _ _)
  have hKb : Kb ≤ KA := (le_max_right _ _).trans (le_max_left _ _)
  set cζ := 1 + 2 * KA with hcζ
  have hcζ0 : 0 ≤ cζ := by positivity
  set ρζ := ρ₀ / 4 / (2 + 4 * KA * 2) / 4 with hρζ
  have hρζ0 : 0 < ρζ := by positivity
  set cF := cζ * (cζ + KA * cζ)
  set cC := cζ * (KA * cζ)
  set ρF := ρζ / 2 / 2
  have hρF : 0 < ρF := by positivity
  obtain ⟨KE, ρE, hρE, hEv⟩ := P.strip_cauchy_E S hS K₀ ρ₀ hρ₀ hs
  refine ⟨max (max cF cC) KE, min ρF ρE, lt_min hρF hρE, ?_⟩
  filter_upwards [hs, hb, P.hyp.neutral (1 / 2) (by norm_num), P.mass_ge,
    T.γ_lim.eventually (ge_mem_nhds one_pos), P.hyp.smooth, hEv] with n hsn hbn hNn hμn hγ1 hsmo hEn
  set s := Set.Icc (P.hyp.lo n) (P.hyp.hi n)
  have hγ0 : 0 < T.γ n := T.γ_pos n
  obtain ⟨U₀, hU₀o, hsu, hsmo⟩ := hsmo
  -- the blocks
  have hA : ∀ i ∈ P.sites, ∀ k ∈ P.sites,
      CauchyBound (P.hyp.A n i k) U₀ s (fun _ => KA) (T.γ n) ρ₀ := by
    intro i hi k hk
    refine ⟨(hsmo i hi k hk).of_le le_top, fun t ht m => ?_⟩
    rcases m with _ | m
    · simp only [cauchyWt_zero, iteratedDeriv_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
        pow_zero]
      exact ((hbn t ht i hi k hk).1).trans hKb
    · rw [cauchyWt_of_pos _ (by omega)]
      refine (hsn t ht i hi k hk (m + 1) (by omega)).trans ?_
      gcongr
  -- the completed charge vectors
  have hsite : ∀ i ∈ S, ∃ U : Set ℝ, IsOpen U ∧ s ⊆ U ∧
      CauchyBound (P.zeta n i) U s (fun _ => cζ) (T.γ n) ρζ := fun i hi =>
    cauchyBound_compVec (P.hyp.norm_w n i) hU₀o hsu hρ₀ hKA hγ0.le hγ1 (hA i (hS hi) i (hS hi))
      (fun t ht => hNn t ht i (hS hi))
  choose! Uf hUfo hsUf hζ using hsite
  obtain ⟨UE, hUEo, hsUE, hEsm, hEbd⟩ := hEn
  set U := (⋂ i ∈ S, Uf i) ∩ UE ∩ U₀
  have hUo : IsOpen U :=
    ((isOpen_biInter_finset fun i hi => hUfo i hi).inter hUEo).inter hU₀o
  have hsU : s ⊆ U :=
    Set.subset_inter (Set.subset_inter (Set.subset_iInter₂ fun i hi => hsUf i hi) hsUE) hsu
  have hUUf : ∀ i ∈ S, U ⊆ Uf i := fun i hi =>
    Set.inter_subset_left.trans (Set.inter_subset_left.trans (Set.biInter_subset_of_mem hi))
  have hζU : ∀ i ∈ S, CauchyBound (P.zeta n i) U s (fun _ => cζ) (T.γ n) ρζ := fun i hi =>
    (hζ i hi).subset (hUUf i hi) le_rfl
  have hAU : ∀ i ∈ S, ∀ k ∈ S,
      CauchyBound (P.hyp.A n i k) U s (fun _ => KA) (T.γ n) ρζ := fun i hi k hk =>
    ((hA i (hS hi) k (hS hk)).subset Set.inter_subset_right le_rfl).mono hγ0.le (fun _ _ => le_rfl)
      le_rfl hρζ0 (by
        rw [hρζ]
        have : (1 : ℝ) ≤ 2 + 4 * KA * 2 := by nlinarith
        calc ρ₀ / 4 / (2 + 4 * KA * 2) / 4 ≤ ρ₀ / 4 / 1 / 4 := by gcongr
          _ ≤ ρ₀ := by linarith)
  have hm : ∀ i ∈ S, ∀ k ∈ S, T.γ n ≤ chargeWeight (P.hyp.μ n) i k := fun i hi k hk =>
    chargeWeight_ge hγ0 (hμn i (hS hi)) (hμn k (hS hk))
  -- `f`
  have hF : ∀ i ∈ S, CauchyBound (P.compF n i) U s
      (fun _ => |(chargeWeight (P.hyp.μ n) i i)⁻¹| * cF) (T.γ n) ρF := by
    intro i hi
    have hg := (hAU i hi i hi).apply (hζU i hi) hUo hsU hρζ0 hγ0.le hγ1
    have hζ2 := (hζU i hi).mono hγ0.le (fun _ _ => le_rfl) le_rfl (half_pos hρζ0)
      (half_le_self hρζ0.le)
    have hv := hζ2.sub hg hUo hsU
    have hin := hζ2.inner hv hUo hsU (half_pos hρζ0) hγ0.le hγ1
    exact hin.const_mul hUo hsU _
  -- `c`
  have hC : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → CauchyBound (P.compC n i k) U s
      (fun _ => |(chargeWeight (P.hyp.μ n) i k)⁻¹| * cC) (T.γ n) ρF := by
    intro i hi k hk hik
    have hg := (hAU i hi k hk).apply (hζU k hk) hUo hsU hρζ0 hγ0.le hγ1
    have hζ2 := (hζU i hi).mono hγ0.le (fun _ _ => le_rfl) le_rfl (half_pos hρζ0)
      (half_le_self hρζ0.le)
    have hin := hζ2.inner hg hUo hsU (half_pos hρζ0) hγ0.le hγ1
    have h := hin.const_mul hUo hsU (chargeWeight (P.hyp.μ n) i k)⁻¹
    have e : P.compC n i k = fun t => (chargeWeight (P.hyp.μ n) i k)⁻¹ *
        ⟪P.zeta n i t, P.hyp.A n i k t (P.zeta n k t)⟫_ℝ := by
      funext t; simp [compC, hik]
    rw [e]
    exact h
  have hC0 : ∀ i, P.compC n i i = fun _ => 0 := fun i => by funext t; simp [compC]
  -- the scalar bound `|m⁻¹| c γ m! ρ'⁻ᵐ ≤ K m! ρ⁻ᵐ`
  have hscal : ∀ i ∈ S, ∀ k ∈ S, ∀ (c : ℝ), 0 ≤ c → c ≤ max (max cF cC) KE → ∀ m : ℕ,
      |(chargeWeight (P.hyp.μ n) i k)⁻¹| * c * T.γ n * m.factorial * ρF⁻¹ ^ m ≤
        max (max cF cC) KE * m.factorial * (min ρF ρE)⁻¹ ^ m := by
    intro i hi k hk c hc0 hcK m
    have hmk := hm i hi k hk
    have hmpos : 0 < chargeWeight (P.hyp.μ n) i k := hγ0.trans_le hmk
    have h1 : |(chargeWeight (P.hyp.μ n) i k)⁻¹| * T.γ n ≤ 1 := by
      rw [abs_of_pos (inv_pos.2 hmpos), inv_mul_le_iff₀ hmpos, mul_one]; exact hmk
    have h2 : ρF⁻¹ ^ m ≤ (min ρF ρE)⁻¹ ^ m :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (lt_min hρF hρE) (min_le_left _ _)) m
    have hf : (0 : ℝ) ≤ m.factorial := by positivity
    calc |(chargeWeight (P.hyp.μ n) i k)⁻¹| * c * T.γ n * m.factorial * ρF⁻¹ ^ m
        = (|(chargeWeight (P.hyp.μ n) i k)⁻¹| * T.γ n) * c * m.factorial * ρF⁻¹ ^ m := by ring
      _ ≤ 1 * max (max cF cC) KE * m.factorial * (min ρF ρE)⁻¹ ^ m := by
        gcongr
      _ = _ := by ring
  have hcF : 0 ≤ cF := by positivity
  have hcC : 0 ≤ cC := by positivity
  refine ⟨U, hUo, hsU, fun i hi => (hF i hi).smooth, fun i hi k hk => ?_,
    fun i hi k hk => hEsm i hi k hk |>.mono (Set.inter_subset_left.trans Set.inter_subset_right),
    ?_, ?_, ?_⟩
  · by_cases hik : i = k
    · subst hik; rw [hC0]; exact contDiffOn_const
    · exact (hC i hi k hk hik).smooth
  · intro t ht i hi m hm1
    rw [← Real.norm_eq_abs]
    refine ((hF i hi).deriv_le ht hm1).trans ?_
    have := hscal i hi i hi cF hcF ((le_max_left _ _).trans (le_max_left _ _)) m
    linarith [show |(chargeWeight (P.hyp.μ n) i i)⁻¹| * cF * T.γ n * m.factorial * ρF⁻¹ ^ m =
      |(chargeWeight (P.hyp.μ n) i i)⁻¹| * cF * T.γ n * m.factorial * ρF⁻¹ ^ m from rfl]
  · intro t ht i hi k hk m hm1
    rw [← Real.norm_eq_abs]
    by_cases hik : i = k
    · subst hik
      rw [hC0, iteratedDeriv_const, if_neg (by omega), norm_zero]
      positivity
    refine ((hC i hi k hk hik).deriv_le ht hm1).trans ?_
    exact hscal i hi k hk cC hcC ((le_max_right _ _).trans (le_max_left _ _)) m
  · intro t ht i hi k hk m hm1
    refine (hEbd t ht i hi k hk m hm1).trans ?_
    have hW : 0 ≤ (1 + C.colWeight n S i t) * (1 + C.colWeight n S k t) := by
      have h1 : 0 ≤ C.colWeight n S i t := Finset.sum_nonneg fun _ _ => besselK0_nonneg _
      have h2 : 0 ≤ C.colWeight n S k t := Finset.sum_nonneg fun _ _ => besselK0_nonneg _
      positivity
    have h2 : ρE⁻¹ ^ m ≤ (min ρF ρE)⁻¹ ^ m :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (lt_min hρF hρE) (min_le_right _ _)) m
    have hKE : KE ≤ max (max cF cC) KE := le_max_right _ _
    have hK0 : 0 ≤ max (max cF cC) KE := (le_max_left _ _).trans' ((le_max_left _ _).trans' hcF)
    calc KE * T.γ n * m.factorial * ρE⁻¹ ^ m * ((1 + C.colWeight n S i t) *
          (1 + C.colWeight n S k t))
        ≤ max (max cF cC) KE * T.γ n * m.factorial * ρE⁻¹ ^ m * ((1 + C.colWeight n S i t) *
          (1 + C.colWeight n S k t)) := by gcongr
      _ ≤ _ := by gcongr



theorem neutralProj_symm' (w x y : L2) :
    ⟪neutralProj w x, y⟫_ℝ = ⟪x, neutralProj w y⟫_ℝ := by
  simp only [neutralProj_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm w x]; ring

theorem jointB_symm (n : ℕ) (S : Finset (Fin F.q)) (t : ℝ) (x y : SiteSpace F.q) :
    ⟪P.jointB n S t x, y⟫_ℝ = ⟪x, P.jointB n S t y⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp_rw [P.jointB_apply]
  have hL : ∀ i, ⟪(if i ∈ S then ∑ k ∈ S, (neutralProj (P.hyp.w n i) ∘L P.hyp.A n i k t ∘L
      neutralProj (P.hyp.w n k)) (x k) else 0), y i⟫_ℝ =
      if i ∈ S then ∑ k ∈ S, ⟪x k, neutralProj (P.hyp.w n k) (P.hyp.A n k i t
        (neutralProj (P.hyp.w n i) (y i)))⟫_ℝ else 0 := fun i => by
    split_ifs
    · rw [sum_inner]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [ContinuousLinearMap.comp_apply]
      rw [neutralProj_symm', P.hyp.symm, neutralProj_symm']
    · simp
  have hR : ∀ k, ⟪x k, (if k ∈ S then ∑ i ∈ S, (neutralProj (P.hyp.w n k) ∘L P.hyp.A n k i t ∘L
      neutralProj (P.hyp.w n i)) (y i) else 0)⟫_ℝ =
      if k ∈ S then ∑ i ∈ S, ⟪x k, neutralProj (P.hyp.w n k) (P.hyp.A n k i t
        (neutralProj (P.hyp.w n i) (y i)))⟫_ℝ else 0 := fun k => by
    split_ifs
    · rw [inner_sum]; rfl
    · simp
  simp_rw [hL, hR, Finset.sum_ite_mem, Finset.univ_inter]
  exact Finset.sum_comm

theorem jointNeutral_symm (n : ℕ) (S : Finset (Fin F.q)) (t : ℝ) (x y : SiteSpace F.q) :
    ⟪P.jointNeutral n S t x, y⟫_ℝ = ⟪x, P.jointNeutral n S t y⟫_ℝ := by
  rw [P.jointNeutral_eq, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply,
    inner_sub_left, inner_sub_right, P.jointB_symm]
  rfl

/-- `c` is symmetric (from `NodeHyp.symm` and the symmetry of the charge weights). -/
theorem compC_symm (n : ℕ) (i k : Fin F.q) : P.compC n i k = P.compC n k i := by
  funext t
  unfold compC
  by_cases h : i = k
  · subst h; rfl
  rw [if_neg h, if_neg (Ne.symm h)]
  have hw : chargeWeight (P.hyp.μ n) i k = chargeWeight (P.hyp.μ n) k i := by
    unfold chargeWeight; rw [mul_comm]
  rw [hw, real_inner_comm, P.hyp.symm]

/-- `E` is symmetric (the joint neutral block and its `Ring.inverse` are symmetric). -/
theorem compE_symm (n : ℕ) (S : Finset (Fin F.q)) (i k : Fin F.q) :
    P.compE n S i k = P.compE n S k i := by
  funext t
  have hN := P.jointNeutral_symm n S t
  have hinv : ∀ x y : SiteSpace F.q, ⟪Ring.inverse (P.jointNeutral n S t) x, y⟫_ℝ =
      ⟪x, Ring.inverse (P.jointNeutral n S t) y⟫_ℝ := by
    by_cases hu : IsUnit (P.jointNeutral n S t)
    · intro x y
      have h := isSymmetric_inverse (fun x y => by simpa using hN x y) hu x y
      simpa using h
    · intro x y
      simp [Ring.inverse_non_unit _ hu]
  unfold compE
  rw [mul_comm (Real.sqrt (chargeWeight (P.hyp.μ n) i i))⁻¹, real_inner_comm, hinv]

end TreeNode

end LTFixedRank
