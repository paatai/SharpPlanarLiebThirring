import LTSmallExp.Local.Matrix.Deletion.Basic

/-!
# The low frequency count of a deletion (paper, lines 754–777)

Below `k₀` the inputs are not made neutral on the deleted cores. Instead the charges
`â(f) = (⟪w_i, f⟫)_{i ∈ J}` are confined to a space `V` of zero sums on which the static form
minus the penalty is negative, `âᵀ (A - B) â ≤ -λ |â|²`. On such inputs (point)(iii), the neutral
gap and the norm equivalence turn the positivity of `B_Z(k) - penalty` into the hypothesis of the
source rule for `w = f 1_{Aᶜ}` (`core_ineq`), provided the field `ψ = G_k(√Y w)` of the exterior
is small at the sites against the charges (the low frequency hypothesis `hLF`). The codimension
of the confined inputs is at most `|J| - dim V`, whence
`n₊(B_Z(k) - penalty) ≤ N_{Y'}(k) + |J| - dim V` (`posDim_sub_penalty_le_negCount`).

The low frequency hypothesis is the content of (far) (`deletion_lowFreq_strong`) and of the field
mode estimate (`deletion_lowFreq`).
-/

open MeasureTheory Metric Filter Topology Set
open scoped RealInnerProductSpace ENNReal Real

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L1 L2 bsMul freeKernel besselK0 negCount)
open LTFixedRank.Exps (r)

namespace Deletion

open Point Matrix

/-! ### Linear algebra -/

section Linear

variable {m : ℕ}

/-- The vectors supported on `J`. -/
def supportedOn (J : Finset (Fin m)) : Submodule ℝ (Fin m → ℝ) where
  carrier := {v | ∀ i ∉ J, v i = 0}
  add_mem' {u v} hu hv i hi := by simp [hu i hi, hv i hi]
  zero_mem' _ _ := rfl
  smul_mem' c v hv i hi := by simp [hv i hi]

theorem mem_supportedOn {J : Finset (Fin m)} {v : Fin m → ℝ} :
    v ∈ supportedOn J ↔ ∀ i ∉ J, v i = 0 := Iff.rfl

theorem finrank_supportedOn_le (J : Finset (Fin m)) :
    Module.finrank ℝ (supportedOn J) ≤ J.card := by
  let L : supportedOn J →ₗ[ℝ] (J → ℝ) :=
    { toFun := fun v j => (v : Fin m → ℝ) j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Injective L := by
    intro u v huv
    ext i
    by_cases hi : i ∈ J
    · exact congr_fun huv ⟨i, hi⟩
    · rw [u.2 i hi, v.2 i hi]
  have h := LinearMap.finrank_le_finrank_of_injective hL
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h

/-- `dim E + dim V ≤ dim (E ∩ φ⁻¹ V) + dim P` if `φ` takes values in `P ⊇ V`. -/
theorem finrank_add_le_finrank_inf_comap {E : Submodule ℝ L2} [FiniteDimensional ℝ E]
    (φ : L2 →ₗ[ℝ] (Fin m → ℝ)) {P V : Submodule ℝ (Fin m → ℝ)} (hφ : ∀ f, φ f ∈ P)
    (hV : V ≤ P) :
    Module.finrank ℝ E + Module.finrank ℝ V ≤
      Module.finrank ℝ (E ⊓ V.comap φ : Submodule ℝ L2) + Module.finrank ℝ P := by
  set ψ : E →ₗ[ℝ] (Fin m → ℝ) ⧸ V := V.mkQ ∘ₗ (φ ∘ₗ E.subtype)
  have h1 := LinearMap.finrank_range_add_finrank_ker ψ
  have h2 : LinearMap.range ψ ≤ P.map V.mkQ := by
    rintro _ ⟨e, rfl⟩
    exact ⟨φ e, hφ e, rfl⟩
  have h3 : Module.finrank ℝ (P.map V.mkQ) + Module.finrank ℝ V = Module.finrank ℝ P := by
    have h4 := LinearMap.finrank_range_add_finrank_ker (V.mkQ.domRestrict P)
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
      (Submodule.comapSubtypeEquivOfLe hV).finrank_eq] at h4
    exact h4
  have h5 : Module.finrank ℝ (LinearMap.ker ψ) =
      Module.finrank ℝ (E ⊓ V.comap φ : Submodule ℝ L2) := by
    have e : LinearMap.ker ψ = (E ⊓ V.comap φ).comap E.subtype := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.comap_comp, Submodule.comap_inf,
        Submodule.comap_subtype_self, top_inf_eq]
    rw [e]
    exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq
  have h6 := Submodule.finrank_mono h2
  omega

/-- `dim W ≤ dim (W ∩ ker Φ) + N` for `Φ : ℝ^m → ℝ^N`. -/
theorem finrank_le_finrank_inf_ker_add {W : Submodule ℝ (Fin m → ℝ)} {N : ℕ}
    (Φ : (Fin m → ℝ) →ₗ[ℝ] (Fin N → ℝ)) :
    Module.finrank ℝ W ≤
      Module.finrank ℝ (W ⊓ LinearMap.ker Φ : Submodule ℝ (Fin m → ℝ)) + N := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Φ.domRestrict W)
  have h2 : Module.finrank ℝ (LinearMap.range (Φ.domRestrict W)) ≤ N := by
    refine (Submodule.finrank_le _).trans ?_
    rw [Module.finrank_fin_fun]
  have h3 : Module.finrank ℝ (LinearMap.ker (Φ.domRestrict W)) =
      Module.finrank ℝ (W ⊓ LinearMap.ker Φ : Submodule ℝ (Fin m → ℝ)) := by
    have e : LinearMap.ker (Φ.domRestrict W) = (W ⊓ LinearMap.ker Φ).comap W.subtype := by
      rw [LinearMap.ker_domRestrict, Submodule.comap_inf, Submodule.comap_subtype_self,
        top_inf_eq]
    rw [e]
    exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq
  omega

end Linear

/-! ### Charges on the deleted cores -/

section Charges

variable {m : ℕ} {g ν b csep : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane}

/-- The charges on `J`: `â(f)_i = ⟪w_i, f⟫` for `i ∈ J` and `0` otherwise. -/
def chargeOn (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (J : Finset (Fin m)) :
    L2 →ₗ[ℝ] (Fin m → ℝ) where
  toFun f i := if i ∈ J then ⟪chargeVec g b Z x i, f⟫ else 0
  map_add' f f' := by
    funext i
    by_cases hi : i ∈ J <;> simp [hi, inner_add_right]
  map_smul' c f := by
    funext i
    by_cases hi : i ∈ J <;> simp [hi, real_inner_smul_right]

theorem chargeOn_apply (J : Finset (Fin m)) (f : L2) (i : Fin m) :
    chargeOn g b Z x J f i = if i ∈ J then ⟪chargeVec g b Z x i, f⟫ else 0 := rfl

theorem chargeOn_mem_supportedOn (J : Finset (Fin m)) (f : L2) :
    chargeOn g b Z x J f ∈ supportedOn J := fun i hi => by
  simp [chargeOn_apply, hi]

theorem restr_restr {A : Set Plane} (hA : MeasurableSet A) (f : L2) :
    restr A hA (restr A hA f) = restr A hA f := by
  refine Lp.ext_iff.2 ?_
  filter_upwards [coeFn_restr hA (restr A hA f), coeFn_restr hA f] with y h1 h2
  rw [h1]
  by_cases hy : y ∈ A
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy, h2, indicator_of_notMem hy]

/-- The charges of the part of `f` on the deleted cores are the charges of `f` on `J`. -/
theorem chargeCoord_restr_coreSet (hg : 0 < g) (hZ : IsPot g Z)
    (H : Disks.LocalCores g ν b csep Z m x) (hd : 4 * Disks.coreRad b g ≤ csep)
    (J : Finset (Fin m)) (f : L2) :
    chargeCoord g b Z x (restr (coreSet g b x J) (measurableSet_coreSet g b x J) f) =
      chargeOn g b Z x J f := by
  funext i
  have hC := isPot_coreAt (b := b) (x := x) hZ i
  have hq := sqrtL2_ae_eq hC.measurable.aestronglyMeasurable hC.nonneg (integrable_coreAt hg hZ i)
  rw [chargeOn_apply, chargeCoord, inner_chargeVec, real_inner_comm, inner_restr]
  split_ifs with hi
  · rw [inner_chargeVec, Sources.inner_eq_integral_mul,
      ← integral_indicator (measurableSet_coreSet g b x J)]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hq] with y hy
    by_cases hyA : y ∈ coreSet g b x J
    · rw [indicator_of_mem hyA, mul_comm]
    · rw [indicator_of_notMem hyA, hy]
      have hyi : y ∉ ball (x i) (Disks.coreRad b g) := fun h => hyA (mem_iUnion₂.2 ⟨i, hi, h⟩)
      rw [coreAt_of_notMem hyi, Real.sqrt_zero, zero_mul]
  · rw [integral_eq_zero_of_ae, mul_zero]
    filter_upwards [ae_restrict_mem (measurableSet_coreSet g b x J), ae_restrict_of_ae hq]
      with y hyA hy
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hyA
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    have hyi : y ∉ ball (x i) (Disks.coreRad b g) := fun h =>
      Set.disjoint_left.1 (disjoint_ball_core H hd hij) h hyj
    rw [hy, coreAt_of_notMem hyi, Real.sqrt_zero, mul_zero]
    rfl

/-- The penalty only sees the charges on `J` if it is supported on `J`. -/
theorem penalty_form_eq_chargeOn {J : Finset (Fin m)} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : ∀ i j, B i j ≠ 0 → i ∈ J ∧ j ∈ J) (f : L2) :
    ⟪penalty g B (chargeVec g b Z x) f, f⟫ =
      2 * g * (chargeOn g b Z x J f ⬝ᵥ (B *ᵥ chargeOn g b Z x J f)) := by
  rw [penalty_form_eq]
  congr 1
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : B i j = 0
  · simp [hij]
  · obtain ⟨hi, hj⟩ := hB i j hij
    simp [chargeOn_apply, hi, hj]

end Charges

/-! ### The cross term with charges -/

section Cross

variable {m : ℕ} {g ν b csep : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane}

/-- `2c ≤ 2p + δ X² + (64πg/δ)(α² a² + β² b²)` if `|c - p| ≤ 2(α a + β b) q X`, `q² = 8πg`. -/
theorem two_mul_le_of_abs_sub_le {c p α β a bb q X δ : ℝ}
    (hc : |c - p| ≤ 2 * (α * a + β * bb) * q * X) (hq : q ^ 2 = 8 * π * g) (hg : 0 ≤ g)
    (hδ : 0 < δ) :
    2 * c ≤ 2 * p + (δ * X ^ 2 + 64 * π * g / δ * (α ^ 2 * a ^ 2 + β ^ 2 * bb ^ 2)) := by
  set P := (α * a + β * bb) * q with hP
  have hc' : |c - p| ≤ 2 * P * X := by
    calc |c - p| ≤ 2 * (α * a + β * bb) * q * X := hc
      _ = 2 * P * X := by rw [hP]; ring
  have hP2 : P ^ 2 ≤ 16 * π * g * (α ^ 2 * a ^ 2 + β ^ 2 * bb ^ 2) := by
    have h1 : (α * a + β * bb) ^ 2 ≤ 2 * (α ^ 2 * a ^ 2 + β ^ 2 * bb ^ 2) := by
      nlinarith [sq_nonneg (α * a - β * bb)]
    have h2 : 0 ≤ 8 * π * g := by positivity
    calc P ^ 2 = (α * a + β * bb) ^ 2 * q ^ 2 := by rw [hP]; ring
      _ ≤ 2 * (α ^ 2 * a ^ 2 + β ^ 2 * bb ^ 2) * (8 * π * g) := by
          rw [hq]; exact mul_le_mul_of_nonneg_right h1 h2
      _ = 16 * π * g * (α ^ 2 * a ^ 2 + β ^ 2 * bb ^ 2) := by ring
  have hamgm : 4 * P * X ≤ δ * X ^ 2 + 4 * P ^ 2 / δ := by
    have e : δ * X ^ 2 + 4 * P ^ 2 / δ - 4 * P * X = (δ * X - 2 * P) ^ 2 / δ := by
      field_simp
      ring
    have : 0 ≤ (δ * X - 2 * P) ^ 2 / δ := div_nonneg (sq_nonneg _) hδ.le
    linarith
  have h3 : 4 * P ^ 2 / δ ≤ 64 * π * g / δ * (α ^ 2 * a ^ 2 + β ^ 2 * bb ^ 2) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) hδ.le
  have h4 : c ≤ p + |c - p| := by linarith [le_abs_self (c - p)]
  linarith

/-- **The coupling of charged cores with the exterior**, summed over `J`:
`2⟪B_Z w, v⟫ ≤ 2√(4πg) Σ_J ψ(x_i) â_i + δ ‖v‖² + (64πg/δ)(α² ∫_S w² + β² ∫_S ψ²)`. -/
theorem two_inner_cross_le_charge {K Cf : ℝ} (hK0 : 0 < K) (hK : NearBound K) (hCf0 : 0 < Cf)
    (hCf : FarBound Cf) (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hν : ν ≤ 1) (hcsep : 0 < csep) (hd : 16 * Disks.coreRad b g ≤ csep)
    (hρT : csep / 4 < Real.exp (100 * Scales.T g)) (J : Finset (Fin m)) {k : ℝ} (hk : 0 < k)
    (f : L2) {δ : ℝ} (hδ : 0 < δ) :
    2 * ⟪bsMul Z k (restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f),
        restr (coreSet g b x J) (measurableSet_coreSet g b x J) f⟫ ≤
      2 * √(4 * π * g) * (∑ i ∈ J, srcPot k (fun z => √((coreSet g b x J)ᶜ.indicator Z z) *
          restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f z) (x i) *
          chargeOn g b Z x J f i) +
        (δ * ‖restr (coreSet g b x J) (measurableSet_coreSet g b x J) f‖ ^ 2 +
          64 * π * g / δ * (Drop.alphaC K Cf g b csep ^ 2 *
              (∫ y in Drop.bigSet x J (csep / 4),
                restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f y ^ 2) +
            Drop.betaC Cf g b csep ^ 2 *
              ∫ y in Drop.bigSet x J (csep / 4),
                srcPot k (fun z => √((coreSet g b x J)ᶜ.indicator Z z) *
                  restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f z) y ^ 2)) := by
  set d := Disks.coreRad b g with hd_def
  set ρ := csep / 4 with hρ_def
  have hd4 : 4 * d ≤ csep := by linarith [Disks.coreRad_pos b g]
  have h2ρ : 2 * ρ ≤ csep := by rw [hρ_def]; linarith
  set A := coreSet g b x J
  have hA : MeasurableSet A := measurableSet_coreSet g b x J
  set Y := Aᶜ.indicator Z
  have hY : IsPot g Y := hZ.indicator hA.compl
  set v := restr A hA f
  set w := restr Aᶜ hA.compl f
  set Ψ := srcPot k fun z => √(Y z) * w z
  set vi : Fin m → L2 := fun i => restr (ball (x i) d) measurableSet_ball f
  set a : Fin m → ℝ := fun i => √(∫ y in ball (x i) ρ, w y ^ 2)
  set bb : Fin m → ℝ := fun i => √(∫ y in ball (x i) ρ, Ψ y ^ 2)
  set α := Drop.alphaC K Cf g b csep
  set β := Drop.betaC Cf g b csep
  set â := chargeOn g b Z x J f
  have hdisjD : (J : Set (Fin m)).PairwiseDisjoint fun i => ball (x i) d :=
    fun i _ j _ hij => disjoint_ball_core H hd4 hij
  have hv : v = ∑ i ∈ J, vi i := restr_biUnion J (fun i => measurableSet_ball) hdisjD f
  have hnormv : ‖v‖ ^ 2 = ∑ i ∈ J, ‖vi i‖ ^ 2 := Drop.norm_sq_restr_coreSet H hd4 J f
  have hq : √(8 * π * g) ^ 2 = 8 * π * g := Real.sq_sqrt (mul_nonneg (by positivity) hg.le)
  have hterm : ∀ i ∈ J, 2 * ⟪bsMul Z k w, vi i⟫ ≤
      2 * (Ψ (x i) * (√(4 * π * g) * â i)) +
        (δ * ‖vi i‖ ^ 2 + 64 * π * g / δ * (α ^ 2 * a i ^ 2 + β ^ 2 * bb i ^ 2)) := by
    intro i hi
    have h := abs_inner_bsMul_compl_sub_le hK0 hK hCf0 hCf hg hZ H hν hcsep hd hρT hi hk f
    have hci : â i = ⟪chargeVec g b Z x i, f⟫ := by
      simp [â, chargeOn_apply, hi]
    rw [hci]
    exact two_mul_le_of_abs_sub_le h hq hg.le hδ
  have h6 : 2 * ⟪bsMul Z k w, v⟫ ≤ ∑ i ∈ J, (2 * (Ψ (x i) * (√(4 * π * g) * â i)) +
      (δ * ‖vi i‖ ^ 2 + 64 * π * g / δ * (α ^ 2 * a i ^ 2 + β ^ 2 * bb i ^ 2))) := by
    rw [hv, inner_sum, Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hs : MemLp (fun z => √(Y z) * w z) (ENNReal.ofReal (2 * (1 + g) / (2 + g))) :=
    Drop.memLp_sqrt_mul hg hY w
  have hsa : ∑ i ∈ J, a i ^ 2 = ∫ y in Drop.bigSet x J ρ, w y ^ 2 := by
    rw [Drop.bigSet, integral_biUnion_finset J (fun _ _ => measurableSet_ball)
      (Drop.pairwise_disjoint_ball H h2ρ J)
      (fun i _ => (Lp.memLp w).integrable_sq.integrableOn)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Real.sq_sqrt (setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _)
  have hsb : ∑ i ∈ J, bb i ^ 2 = ∫ y in Drop.bigSet x J ρ, Ψ y ^ 2 := by
    rw [Drop.bigSet, integral_biUnion_finset J (fun _ _ => measurableSet_ball)
      (Drop.pairwise_disjoint_ball H h2ρ J)
      (fun i _ => integrableOn_srcPot_sq hk (Drop.one_lt_exponent hg) hs (x i) ρ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Real.sq_sqrt (setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _)
  have e1 : ∑ i ∈ J, (2 * (Ψ (x i) * (√(4 * π * g) * â i)) +
      (δ * ‖vi i‖ ^ 2 + 64 * π * g / δ * (α ^ 2 * a i ^ 2 + β ^ 2 * bb i ^ 2))) =
      2 * √(4 * π * g) * (∑ i ∈ J, Ψ (x i) * â i) +
        (δ * (∑ i ∈ J, ‖vi i‖ ^ 2) + 64 * π * g / δ * (α ^ 2 * (∑ i ∈ J, a i ^ 2) +
          β ^ 2 * ∑ i ∈ J, bb i ^ 2)) := by
    rw [eq_comm]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [e1, ← hnormv, hsa, hsb] at h6
  exact h6

end Cross

/-! ### The core inequality -/

section Core

variable {m : ℕ} {g ν b csep : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane}

theorem dotProduct_self_nonneg' (v : Fin m → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- **The core inequality** (lines 754–777): if `f` lies in a positive space of
`B_Z(k) - penalty`, its charges on `J` satisfy `âᵀ(A - B)â ≤ -λ|â|²`, and (point)(iii), the neutral
gap, the norm equivalence and the low frequency bound hold for `f`, then `w = f 1_{Aᶜ}` satisfies
the hypothesis of the source rule with `θ = θ_S 1_S + θ_D 1_D` and `U = u_S 1_S + u_D 1_D`. -/
theorem core_ineq {K Cf : ℝ} (hK0 : 0 < K) (hK : NearBound K) (hCf0 : 0 < Cf) (hCf : FarBound Cf)
    (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x) (hν : ν ≤ 1 / 8)
    (hcsep : 0 < csep) (hd : 16 * Disks.coreRad b g ≤ csep)
    (hρT : csep / 4 < Real.exp (100 * Scales.T g)) (J : Finset (Fin m))
    {B Ast : Matrix (Fin m) (Fin m) ℝ} (hB : ∀ i j, B i j ≠ 0 → i ∈ J ∧ j ∈ J)
    {lam' e₀ : ℝ} (hlam' : 0 < lam') (he₀ : e₀ ≤ g * lam' / 4) (he₀' : e₀ ≤ 1 / 8)
    (hgl : g * lam' ≤ 1 / 4) {c : Plane} {ρ θS θD uS uD : ℝ}
    (hθS : 1024 * π * Drop.alphaC K Cf g b csep ^ 2 / lam' ≤ θS)
    (huS : 1024 * π * Drop.betaC Cf g b csep ^ 2 / lam' ≤ uS) {k : ℝ} (hk : 0 < k) (f : L2)
    (hpos : ‖f‖ ^ 2 < ⟪(bsMul Z k - penalty g B (chargeVec g b Z x)) f, f⟫)
    (hiii : ⟪bsMul Z k (restr (coreSet g b x J) (measurableSet_coreSet g b x J) f),
          restr (coreSet g b x J) (measurableSet_coreSet g b x J) f⟫ -
        ‖restr (coreSet g b x J) (measurableSet_coreSet g b x J) f‖ ^ 2 ≤
      2 * g * (chargeOn g b Z x J f ⬝ᵥ (Ast *ᵥ chargeOn g b Z x J f)) -
        neutralGap g b Z x J (restr (coreSet g b x J) (measurableSet_coreSet g b x J) f) +
        e₀ * (chargeOn g b Z x J f ⬝ᵥ chargeOn g b Z x J f +
          neutralSq g b Z x J (restr (coreSet g b x J) (measurableSet_coreSet g b x J) f)))
    (hP1 : (1 - ν) *
        neutralSq g b Z x J (restr (coreSet g b x J) (measurableSet_coreSet g b x J) f) ≤
      neutralGap g b Z x J (restr (coreSet g b x J) (measurableSet_coreSet g b x J) f))
    (hP2 : ‖restr (coreSet g b x J) (measurableSet_coreSet g b x J) f‖ ^ 2 ≤
      8 * (chargeOn g b Z x J f ⬝ᵥ chargeOn g b Z x J f +
        neutralSq g b Z x J (restr (coreSet g b x J) (measurableSet_coreSet g b x J) f)))
    (hquot : chargeOn g b Z x J f ⬝ᵥ ((Ast - B) *ᵥ chargeOn g b Z x J f) ≤
      -(lam' * (chargeOn g b Z x J f ⬝ᵥ chargeOn g b Z x J f)))
    (hLF : 2 * √(4 * π * g) * (∑ i ∈ J, srcPot k (fun z => √((coreSet g b x J)ᶜ.indicator Z z) *
          restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f z) (x i) *
          chargeOn g b Z x J f i) ≤
      g * lam' / 4 * (chargeOn g b Z x J f ⬝ᵥ chargeOn g b Z x J f) +
        (θD * (∫ y in ball c ρ,
            restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f y ^ 2) +
          uD * ∫ y in ball c ρ, srcPot k (fun z => √((coreSet g b x J)ᶜ.indicator Z z) *
            restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f z) y ^ 2)) :
    ‖restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f‖ ^ 2 <
      ⟪bsMul ((coreSet g b x J)ᶜ.indicator Z) k
          (restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f),
        restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f⟫ +
      (∫ y, twoStep (Drop.bigSet x J (csep / 4)) (ball c ρ) θS θD y *
          restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f y ^ 2) +
      ∫ y, twoStep (Drop.bigSet x J (csep / 4)) (ball c ρ) uS uD y *
          srcPot k (fun z => √((coreSet g b x J)ᶜ.indicator Z z) *
            restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f z) y ^ 2 := by
  set A := coreSet g b x J
  have hA : MeasurableSet A := measurableSet_coreSet g b x J
  set Y := Aᶜ.indicator Z
  have hY : IsPot g Y := hZ.indicator hA.compl
  set v := restr A hA f
  set w := restr Aᶜ hA.compl f
  set ψ := srcPot k fun z => √(Y z) * w z
  set â := chargeOn g b Z x J f
  set N := neutralSq g b Z x J v
  set G := neutralGap g b Z x J v
  set S := Drop.bigSet x J (csep / 4)
  set α := Drop.alphaC K Cf g b csep
  set β := Drop.betaC Cf g b csep
  have hS : MeasurableSet S := Drop.measurableSet_bigSet x J _
  have hBpos := LTFixedRank.Cells.bsMul_isPositive' hg hZ.measurable hZ.nonneg hZ.memLp hk
  have h2 : ‖f‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := norm_sq_eq_restr_add hA f
  have h3 : ⟪bsMul Z k f, f⟫ =
      ⟪bsMul Z k v, v⟫ + 2 * ⟪bsMul Z k w, v⟫ + ⟪bsMul Z k w, w⟫ := by
    have hsym : ⟪bsMul Z k v, w⟫ = ⟪bsMul Z k w, v⟫ := by
      rw [hBpos.inner_left_eq_inner_right, real_inner_comm]
    conv_lhs => rw [← restr_add_restr_compl hA f]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsym]
    ring
  have hsrc : (fun y => √(Z y) * w y) =ᵐ[volume] fun y => √(Y y) * w y := by
    filter_upwards [coeFn_restr hA.compl f] with z hz
    rw [hz]
    by_cases hzA : z ∈ A
    · have hzA' : z ∉ Aᶜ := fun h => h hzA
      rw [indicator_of_notMem hzA', mul_zero, mul_zero]
    · have hzA' : z ∈ Aᶜ := hzA
      rw [indicator_of_mem hzA']
      show √(Z z) * f z = √(Aᶜ.indicator Z z) * f z
      rw [indicator_of_mem hzA']
  have h5 : ⟪bsMul Z k w, w⟫ = ⟪bsMul Y k w, w⟫ := inner_bsMul_congr hg hZ hY hk hsrc hsrc
  have hpen : ⟪penalty g B (chargeVec g b Z x) f, f⟫ = 2 * g * (â ⬝ᵥ (B *ᵥ â)) :=
    penalty_form_eq_chargeOn hB f
  have hpos' : ‖f‖ ^ 2 < ⟪bsMul Z k f, f⟫ - 2 * g * (â ⬝ᵥ (B *ᵥ â)) := by
    rw [← hpen, ← inner_sub_left]
    exact hpos
  have hq' : â ⬝ᵥ (Ast *ᵥ â) - â ⬝ᵥ (B *ᵥ â) ≤ -(lam' * (â ⬝ᵥ â)) := by
    rw [← dotProduct_sub, ← Matrix.sub_mulVec]
    exact hquot
  have hδ : 0 < g * lam' / 16 := by positivity
  have hcross := two_inner_cross_le_charge hK0 hK hCf0 hCf hg hZ H (by linarith) hcsep hd hρT J
    hk f hδ
  have hs : MemLp (fun z => √(Y z) * w z) (ENNReal.ofReal (2 * (1 + g) / (2 + g))) :=
    Drop.memLp_sqrt_mul hg hY w
  have hr := Drop.one_lt_exponent hg
  have hθint : ∫ y, twoStep S (ball c ρ) θS θD y * w y ^ 2 =
      θS * (∫ y in S, w y ^ 2) + θD * ∫ y in ball c ρ, w y ^ 2 :=
    integral_twoStep_mul hS measurableSet_ball (Lp.memLp w).integrable_sq.integrableOn
      (Lp.memLp w).integrable_sq.integrableOn
  have hUint : ∫ y, twoStep S (ball c ρ) uS uD y * ψ y ^ 2 =
      uS * (∫ y in S, ψ y ^ 2) + uD * ∫ y in ball c ρ, ψ y ^ 2 :=
    integral_twoStep_mul hS measurableSet_ball
      (integrableOn_bigSet x J _ fun i _ => integrableOn_srcPot_sq hk hr hs (x i) _)
      (integrableOn_srcPot_sq hk hr hs c ρ)
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => sq_nonneg _
  have haa : 0 ≤ â ⬝ᵥ â := dotProduct_self_nonneg' â
  have hSw : 0 ≤ ∫ y in S, w y ^ 2 := setIntegral_nonneg hS fun _ _ => sq_nonneg _
  have hSψ : 0 ≤ ∫ y in S, ψ y ^ 2 := setIntegral_nonneg hS fun _ _ => sq_nonneg _
  have hcoef : 64 * π * g / (g * lam' / 16) * (α ^ 2 * (∫ y in S, w y ^ 2) +
      β ^ 2 * ∫ y in S, ψ y ^ 2) ≤ θS * (∫ y in S, w y ^ 2) + uS * ∫ y in S, ψ y ^ 2 := by
    have e : 64 * π * g / (g * lam' / 16) * (α ^ 2 * (∫ y in S, w y ^ 2) +
        β ^ 2 * ∫ y in S, ψ y ^ 2) = 1024 * π * α ^ 2 / lam' * (∫ y in S, w y ^ 2) +
          1024 * π * β ^ 2 / lam' * ∫ y in S, ψ y ^ 2 := by
      field_simp
      ring
    rw [e]
    exact add_le_add (mul_le_mul_of_nonneg_right hθS hSw) (mul_le_mul_of_nonneg_right huS hSψ)
  have hP2' : g * lam' / 16 * ‖v‖ ^ 2 ≤ g * lam' / 16 * (8 * (â ⬝ᵥ â + N)) :=
    mul_le_mul_of_nonneg_left hP2 hδ.le
  have hq2 : 2 * g * (â ⬝ᵥ (Ast *ᵥ â) - â ⬝ᵥ (B *ᵥ â)) ≤ 2 * g * -(lam' * (â ⬝ᵥ â)) :=
    mul_le_mul_of_nonneg_left hq' (by positivity)
  have he1 : e₀ * (â ⬝ᵥ â) ≤ g * lam' / 4 * (â ⬝ᵥ â) := mul_le_mul_of_nonneg_right he₀ haa
  have he2 : e₀ * N ≤ 1 / 8 * N := mul_le_mul_of_nonneg_right he₀' hN0
  have hν2 : ν * N ≤ 1 / 8 * N := mul_le_mul_of_nonneg_right hν hN0
  have hgl2 : g * lam' * N ≤ 1 / 4 * N := mul_le_mul_of_nonneg_right hgl hN0
  have hgla : 0 ≤ g * lam' * (â ⬝ᵥ â) := mul_nonneg (mul_nonneg hg.le hlam'.le) haa
  rw [hθint, hUint]
  linarith

end Core

/-! ### The low frequency count -/

section LowCount

variable {m : ℕ} {g ν b csep : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane}

theorem srcPot_sqrt_mul_zero (k : ℝ) (Y : Plane → ℝ) (y : Plane) :
    srcPot k (fun z => √(Y z) * (0 : L2) z) y = 0 := by
  rw [srcPot_congr_ae (s' := fun _ => (0 : ℝ)) ?_ y]
  · simp [srcPot]
  · filter_upwards [Lp.coeFn_zero ℝ 2 volume] with z hz
    rw [hz]
    simp

/-- **The low frequency count** (lines 754–777): if the charges of the inputs can be confined to
a space `V ⊆ ℝ^J` of zero sums on which `A - B ≤ -λ`, (point)(iii), the neutral gap and the norm
equivalence hold on the deleted cores, and the field of the exterior satisfies the low frequency
bound against confined charges, then `n₊(B_Z(k) - penalty) ≤ N_{Y'}(k) + |J| - dim V`. -/
theorem posDim_sub_penalty_le_negCount {K Cf : ℝ} (hK0 : 0 < K) (hK : NearBound K)
    (hCf0 : 0 < Cf) (hCf : FarBound Cf) (hg : 0 < g) (hZ : IsPot g Z)
    (H : Disks.LocalCores g ν b csep Z m x) (hν : ν ≤ 1 / 8) (hcsep : 0 < csep)
    (hd : 16 * Disks.coreRad b g ≤ csep) (hρT : csep / 4 < Real.exp (100 * Scales.T g))
    (J : Finset (Fin m)) {B Ast : Matrix (Fin m) (Fin m) ℝ}
    (hB : ∀ i j, B i j ≠ 0 → i ∈ J ∧ j ∈ J) {V : Submodule ℝ (Fin m → ℝ)}
    (hVJ : V ≤ supportedOn J) (hVsum : ∀ v ∈ V, ∑ i, v i = 0) {lam' e₀ : ℝ} (hlam' : 0 < lam')
    (hquot : ∀ v ∈ V, v ⬝ᵥ ((Ast - B) *ᵥ v) ≤ -(lam' * (v ⬝ᵥ v)))
    (he₀ : e₀ ≤ g * lam' / 4) (he₀' : e₀ ≤ 1 / 8) (hgl : g * lam' ≤ 1 / 4) {k : ℝ} (hk : 0 < k)
    (hiii : ∀ u : L2, restr (coreSet g b x J) (measurableSet_coreSet g b x J) u = u →
      ∑ i, chargeCoord g b Z x u i = 0 →
      ⟪bsMul Z k u, u⟫ - ‖u‖ ^ 2 ≤
        2 * g * (chargeCoord g b Z x u ⬝ᵥ (Ast *ᵥ chargeCoord g b Z x u)) -
          neutralGap g b Z x J u +
          e₀ * (chargeCoord g b Z x u ⬝ᵥ chargeCoord g b Z x u + neutralSq g b Z x J u))
    (hP1 : ∀ u : L2, (1 - ν) * neutralSq g b Z x J u ≤ neutralGap g b Z x J u)
    (hP2 : ∀ u : L2, restr (coreSet g b x J) (measurableSet_coreSet g b x J) u = u →
      ‖u‖ ^ 2 ≤ 8 * (chargeCoord g b Z x u ⬝ᵥ chargeCoord g b Z x u + neutralSq g b Z x J u))
    {c : Plane} {ρ θS θD uS uD : ℝ}
    (hθS : 1024 * π * Drop.alphaC K Cf g b csep ^ 2 / lam' ≤ θS)
    (huS : 1024 * π * Drop.betaC Cf g b csep ^ 2 / lam' ≤ uS) (hθD : 0 ≤ θD) (huD : 0 ≤ uD)
    (hθ : θS + θD ≤ 1 / 2)
    (hLF : ∀ f : L2, chargeOn g b Z x J f ∈ V →
      2 * √(4 * π * g) * (∑ i ∈ J, srcPot k (fun z => √((coreSet g b x J)ᶜ.indicator Z z) *
          restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f z) (x i) *
          chargeOn g b Z x J f i) ≤
        g * lam' / 4 * (chargeOn g b Z x J f ⬝ᵥ chargeOn g b Z x J f) +
          (θD * (∫ y in ball c ρ,
              restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f y ^ 2) +
            uD * ∫ y in ball c ρ, srcPot k (fun z => √((coreSet g b x J)ᶜ.indicator Z z) *
              restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f z) y ^ 2)) :
    posDim (bsMul Z k - penalty g B (chargeVec g b Z x)) ⊤ ≤
      negCount (rulePot ((coreSet g b x J)ᶜ.indicator Z)
          (twoStep (Drop.bigSet x J (csep / 4)) (ball c ρ) uS uD)
          (twoStep (Drop.bigSet x J (csep / 4)) (ball c ρ) θS θD)) k +
        ((J.card - Module.finrank ℝ V : ℕ) : ℕ∞) := by
  have hd4 : 4 * Disks.coreRad b g ≤ csep := by linarith [Disks.coreRad_pos b g]
  set A := coreSet g b x J
  have hA : MeasurableSet A := measurableSet_coreSet g b x J
  set Y := Aᶜ.indicator Z
  have hY : IsPot g Y := hZ.indicator hA.compl
  set S := Drop.bigSet x J (csep / 4)
  have hS : MeasurableSet S := Drop.measurableSet_bigSet x J (csep / 4)
  have hπ0 : 0 ≤ 1024 * π * Drop.alphaC K Cf g b csep ^ 2 / lam' := by positivity
  have hπ0' : 0 ≤ 1024 * π * Drop.betaC Cf g b csep ^ 2 / lam' := by positivity
  have hθS0 : 0 ≤ θS := hπ0.trans hθS
  have huS0 : 0 ≤ uS := hπ0'.trans huS
  set U := twoStep S (ball c ρ) uS uD
  set θ := twoStep S (ball c ρ) θS θD
  have hU : IsPot g U := isPot_twoStep hS measurableSet_ball
    (Drop.volume_bigSet_ne_top x J _) measure_ball_lt_top.ne huS0 huD
  have hθm : Measurable θ := measurable_twoStep hS measurableSet_ball
  have hθ0 : ∀ y, 0 ≤ θ y := twoStep_nonneg hθS0 hθD
  have hθ1 : ∀ y, θ y ≤ 1 / 2 := fun y => (twoStep_le hθS0 hθD y).trans hθ
  set R := restr Aᶜ hA.compl
  have hcore : ∀ f : L2, chargeOn g b Z x J f ∈ V →
      ‖f‖ ^ 2 < ⟪(bsMul Z k - penalty g B (chargeVec g b Z x)) f, f⟫ →
      ‖R f‖ ^ 2 < ⟪bsMul Y k (R f), R f⟫ + (∫ y, θ y * R f y ^ 2) +
        ∫ y, U y * srcPot k (fun z => √(Y z) * R f z) y ^ 2 := by
    intro f hfV hfpos
    have hch := chargeCoord_restr_coreSet hg hZ H hd4 J f
    have hvv := restr_restr hA f
    have hsum : ∑ i, chargeCoord g b Z x (restr A hA f) i = 0 := by
      rw [hch]
      exact hVsum _ hfV
    have h1 := hiii _ hvv hsum
    have h3 := hP2 _ hvv
    rw [hch] at h1 h3
    exact core_ineq hK0 hK hCf0 hCf hg hZ H hν hcsep hd hρT J hB hlam' he₀ he₀' hgl hθS huS hk
      f hfpos h1 (hP1 _) h3 (hquot _ hfV) (hLF f hfV)
  refine iSup_le fun E => iSup_le fun _ => iSup_le fun hE => ?_
  by_cases hfin : FiniteDimensional ℝ E
  · set E' := E ⊓ V.comap (chargeOn g b Z x J)
    have hcod : Module.finrank ℝ E + Module.finrank ℝ V ≤
        Module.finrank ℝ E' + Module.finrank ℝ (supportedOn J) :=
      finrank_add_le_finrank_inf_comap (E := E) (chargeOn g b Z x J)
        (chargeOn_mem_supportedOn J) hVJ
    have hPJ := finrank_supportedOn_le J
    have hinj : Function.Injective ((R : L2 →ₗ[ℝ] L2).domRestrict E') := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨f, hf⟩ hRf
      have hRf' : R f = 0 := hRf
      by_contra hne
      have hf0 : f ≠ 0 := fun h => hne (Subtype.ext h)
      have h := hcore f hf.2 (hE f hf.1 hf0)
      rw [hRf'] at h
      have hz1 : ∫ y, θ y * (0 : L2) y ^ 2 = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 volume] with y hy
        rw [hy]
        simp
      have hz2 : ∫ y, U y * srcPot k (fun z => √(Y z) * (0 : L2) z) y ^ 2 = 0 := by
        simp only [srcPot_sqrt_mul_zero]
        simp
      rw [hz1, hz2] at h
      simp at h
    set F := LinearMap.range ((R : L2 →ₗ[ℝ] L2).domRestrict E')
    have hF : ∀ w ∈ F, w ≠ 0 → ‖w‖ ^ 2 < ⟪bsMul Y k w, w⟫ + (∫ y, θ y * w y ^ 2) +
        ∫ y, U y * srcPot k (fun z => √(Y z) * w z) y ^ 2 := by
      rintro w ⟨⟨f, hf⟩, rfl⟩ hw0
      have hf0 : f ≠ 0 := by
        rintro rfl
        exact hw0 (by simp)
      exact hcore f hf.2 (hE f hf.1 hf0)
    have h := LTSmallExp.rule hg hY hU hθm hθ0 (θ₀ := 1 / 2) (by norm_num) hθ1 hk F hF
    rw [LinearMap.finrank_range_of_inj hinj] at h
    have hle : Module.finrank ℝ E ≤ Module.finrank ℝ E' + (J.card - Module.finrank ℝ V) := by
      omega
    calc (Module.finrank ℝ E : ℕ∞)
        ≤ ((Module.finrank ℝ E' + (J.card - Module.finrank ℝ V) : ℕ) : ℕ∞) := by
          exact_mod_cast hle
      _ = (Module.finrank ℝ E' : ℕ∞) + ((J.card - Module.finrank ℝ V : ℕ) : ℕ∞) := by
          rw [Nat.cast_add]
      _ ≤ _ := add_le_add_left h _
  · rw [Module.finrank_of_infinite_dimensional hfin, Nat.cast_zero]
    exact zero_le

end LowCount

/-! ### Bookkeeping of the two counts -/

section Assembly

variable {m : ℕ} {g ν b csep : ℝ} {n : ℕ} {Cs : (Plane → ℝ) → ℝ} {lam ε : ℝ} {Z : Plane → ℝ}
  {x : Fin m → Plane}

theorem dkr_congr {ρ a b : ℝ} {f h : ℝ → ℝ} (hfh : ∀ k ∈ Ioc a b, f k = h k) :
    dkr ρ f a b = dkr ρ h a b :=
  setIntegral_congr_fun measurableSet_Ioc fun k hk => by rw [hfh k hk]

theorem dkr_add {ρ a b : ℝ} {f h : ℝ → ℝ}
    (hf : IntegrableOn (fun k => f k * (ρ * k ^ (ρ - 1))) (Ioc a b))
    (hh : IntegrableOn (fun k => h k * (ρ * k ^ (ρ - 1))) (Ioc a b)) :
    dkr ρ (fun k => f k + h k) a b = dkr ρ f a b + dkr ρ h a b := by
  unfold dkr
  rw [← integral_add hf hh]
  refine setIntegral_congr_fun measurableSet_Ioc fun k _ => ?_
  ring

/-- `k ↦ min(n, n₊(B_Z(k) - Q))` is antitone. -/
theorem antitoneOn_min_posDim (hg : 0 < g) (hZ : Admissible g Z) (Q : L2 →L[ℝ] L2) (n : ℕ) :
    AntitoneOn (fun k => ((min (n : ℕ∞) (posDim (bsMul Z k - Q) ⊤)).toNat : ℝ)) (Ioi 0) := by
  intro k hk k' _ hkk'
  have hfin : min (n : ℕ∞) (posDim (bsMul Z k - Q) ⊤) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top n) (min_le_left _ _)
  exact Nat.cast_le.2 (ENat.toNat_le_toNat
    (min_le_min_left _ (posDim_bsMul_sub_anti hg hZ Q hk hkk' ⊤)) hfin)

/-- **Deletion from two counts** (lines 743–788): if `Y = Z 1_{Aᶜ} ≤ Y'`, the neutral count
`N_Z^J(k) ≤ N_{Y'}(k)` holds for all `k > 0` and the low frequency count
`n₊(B_Z(k) - penalty) ≤ N_{Y'}(k) + D` for `0 < k ≤ k₀`, then
`Σ_J p_i^r + E_J ≤ D k₀^r + Π + ∫_{k₀}^1 ξ_J d(k^r) + (λ + ε) 𝒟(Y', Y)`. -/
theorem extra_le_of_counts (hg : 0 < g) (hg1 : g ≤ 1) (H : Hyp g ν b csep n Cs lam ε Z m x)
    (hd : 4 * Disks.coreRad b g ≤ csep) (J : Finset (Fin m)) {y : Plane}
    (hJy : ∀ i ∈ J, dist (x i) y ≤ Real.exp (2 * Scales.T g)) {Y' : Plane → ℝ}
    (hY' : IsPot g Y') (hYY' : ∀ z, (coreSet g b x J)ᶜ.indicator Z z ≤ Y' z)
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.PosSemidef) {k₀ : ℝ} (hk₀ : 0 < k₀) (hk₀1 : k₀ < 1)
    {D : ℕ} (hhigh : ∀ k, 0 < k → posDim (bsMul Z k) (neutralOn g b Z x J) ≤ negCount Y' k)
    (hlow : ∀ k, 0 < k → k ≤ k₀ →
      posDim (bsMul Z k - penalty g B (chargeVec g b Z x)) ⊤ ≤ negCount Y' k + D) :
    ∑ i ∈ J, poleAt g b Z x i ^ r g + extraErr g b Z x J ≤
      (D : ℝ) * k₀ ^ r g + penCost g n b Z x B k₀ + dkr (r g) (dropPen g b Z x J 0) k₀ 1 +
        (lam + ε) * priceDist g Y' ((coreSet g b x J)ᶜ.indicator Z) := by
  have hZa : Admissible g Z := H.local_problem.admissible
  have hr : 0 < r g := show 0 < 2 * g by linarith
  set pen := penalty g B (chargeVec g b Z x)
  have hpen : ∀ u, 0 ≤ ⟪pen u, u⟫ := fun u => penalty_form_nonneg hg.le hB _ u
  set loss : ℝ → ℝ := fun k => ((capCount (n : ℕ∞) Z k).toNat : ℝ) -
    ((min (n : ℕ∞) (posDim (bsMul Z k - pen) ⊤)).toNat : ℝ)
  have hcap : ∀ k, 0 < k → capCount (n : ℕ∞) Z k = min (n : ℕ∞) (posDim (bsMul Z k - 0) ⊤) :=
    fun k hk => by rw [sub_zero, posDim_top_eq_negCount hg hZa hk, capCount]
  have hle : ∀ k, 0 < k → min (n : ℕ∞) (posDim (bsMul Z k - pen) ⊤) ≤ capCount (n : ℕ∞) Z k :=
    fun k hk => by
      rw [capCount, ← posDim_top_eq_negCount hg hZa hk]
      exact min_le_min_left _ (posDim_sub_penalty_le hg.le hB _ _)
  have hfin : ∀ k, capCount (n : ℕ∞) Z k ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top (ENat.natCast_ne_top n) (min_le_left _ _)
  have hloss0 : ∀ k, 0 < k → 0 ≤ loss k := fun k hk => by
    simp only [loss]
    rw [sub_nonneg]
    exact_mod_cast ENat.toNat_le_toNat (hle k hk) (hfin k)
  have hlossn : ∀ k, loss k ≤ n := fun k => by
    simp only [loss]
    have h1 : ((capCount (n : ℕ∞) Z k).toNat : ℝ) ≤ n := by
      exact_mod_cast ENat.toNat_le_of_le_natCast (min_le_left _ _)
    have h2 : (0 : ℝ) ≤ ((min (n : ℕ∞) (posDim (bsMul Z k - pen) ⊤)).toNat : ℝ) :=
      Nat.cast_nonneg _
    linarith
  have hlossm : AEStronglyMeasurable loss (volume.restrict (Ioi 0)) := by
    have h1 : AEMeasurable (fun k => ((capCount (n : ℕ∞) Z k).toNat : ℝ))
        (volume.restrict (Ioi 0)) := by
      have e : EqOn (fun k => ((capCount (n : ℕ∞) Z k).toNat : ℝ))
          (fun k => ((min (n : ℕ∞) (posDim (bsMul Z k - 0) ⊤)).toNat : ℝ)) (Ioi 0) :=
        fun k hk => by
          show ((capCount (n : ℕ∞) Z k).toNat : ℝ) = _
          rw [hcap k hk]
      refine (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi
        (antitoneOn_min_posDim hg hZa 0 n)).congr ?_
      exact ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun k hk => (e hk).symm))
    exact (h1.sub (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi
      (antitoneOn_min_posDim hg hZa pen n))).aestronglyMeasurable
  set ξJ := dropPen g b Z x J 0
  set ξ : ℝ → ℝ := fun k => (Iic k₀).indicator (fun k => loss k + D) k + (Ioi k₀).indicator ξJ k
  have hξlow : ∀ k ∈ Ioc 0 k₀, ξ k = loss k + D := fun k hk => by
    simp only [ξ]
    rw [indicator_of_mem (show k ∈ Iic k₀ from hk.2),
      indicator_of_notMem (show k ∉ Ioi k₀ from fun h => absurd hk.2 (not_le.2 h)), add_zero]
  have hξhigh : ∀ k ∈ Ioi k₀, ξ k = ξJ k := fun k hk => by
    simp only [ξ]
    rw [indicator_of_notMem (show k ∉ Iic k₀ from fun h => (not_le.2 hk) (mem_Iic.1 h)),
      indicator_of_mem hk, zero_add]
  have hξJm : AEStronglyMeasurable ξJ (volume.restrict (Ioi 0)) :=
    (aemeasurable_dropPen_zero hg hZa).aestronglyMeasurable
  have hξm : AEStronglyMeasurable ξ (volume.restrict (Ioi 0)) :=
    ((hlossm.add aestronglyMeasurable_const).indicator measurableSet_Iic).add
      (hξJm.indicator measurableSet_Ioi)
  have hsub : ∀ {a a' : ℝ}, 0 ≤ a → Ioc a a' ⊆ Ioi 0 := fun ha k hk => ha.trans_lt hk.1
  have hξ0 : ∀ k, 0 < k → 0 ≤ ξ k := fun k hk => by
    rcases le_or_gt k k₀ with h | h
    · rw [hξlow k ⟨hk, h⟩]
      have := hloss0 k hk
      positivity
    · rw [hξhigh k h]
      exact dropPen_zero_nonneg hg hZa hk
  have hξB : ∀ k, 0 < k → ξ k ≤ n + D + J.card := fun k hk => by
    rcases le_or_gt k k₀ with h | h
    · rw [hξlow k ⟨hk, h⟩]
      have := hlossn k
      have : (0 : ℝ) ≤ J.card := Nat.cast_nonneg _
      linarith
    · rw [hξhigh k h]
      have := dropPen_zero_le_card (b := b) (x := x) (J := J) hg hZa hk
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ D := Nat.cast_nonneg _
      linarith
  have hint : ∀ {a a' : ℝ}, 0 ≤ a →
      IntegrableOn (fun k => ξ k * (r g * k ^ (r g - 1))) (Ioc a a') := fun ha =>
    integrableOn_dkr_of_bound (M := n + D + J.card) hr ((hξm.mono_set (hsub ha))) fun k hk => by
      have hk0 : 0 < k := hsub ha hk
      rw [abs_le]
      exact ⟨by linarith [hξ0 k hk0], hξB k hk0⟩
  have hcount : ∀ k : ℝ, 0 < k → k < 1 →
      (capCount (n : ℕ∞) Z k : ℝ≥0∞) ≤ capCount (n : ℕ∞) Y' k + ENNReal.ofReal (ξ k) := by
    intro k hk hk1
    rcases le_or_gt k k₀ with h | h
    · rw [hξlow k ⟨hk, h⟩]
      have hpa : min (n : ℕ∞) (posDim (bsMul Z k - pen) ⊤) ≤ capCount (n : ℕ∞) Z k := hle k hk
      have hqle : capCount (n : ℕ∞) Y' k ≤ n := min_le_left _ _
      have hpq : min (n : ℕ∞) (posDim (bsMul Z k - pen) ⊤) ≤ capCount (n : ℕ∞) Y' k + D := by
        calc _ ≤ min (n : ℕ∞) (negCount Y' k + D) := min_le_min_left _ (hlow k hk h)
          _ ≤ min (n : ℕ∞) (negCount Y' k) + D := by
              rcases le_total (n : ℕ∞) (negCount Y' k) with h' | h'
              · rw [min_eq_left h', min_eq_left (h'.trans le_self_add)]
                exact le_self_add
              · rw [min_eq_right h']
                exact min_le_right _ _
          _ = capCount (n : ℕ∞) Y' k + D := rfl
      obtain ⟨a', ha'⟩ := ENat.ne_top_iff_exists.1 (hfin k)
      obtain ⟨p', hp'⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (hfin k) hpa)
      obtain ⟨q', hq'⟩ := ENat.ne_top_iff_exists.1
        (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hqle)
      rw [← ha', ← hp'] at hpa
      rw [← hp', ← hq'] at hpq
      have hpa' : p' ≤ a' := by exact_mod_cast hpa
      have hpq' : p' ≤ q' + D := by exact_mod_cast hpq
      have hloss : loss k = (a' : ℝ) - p' := by
        simp only [loss]
        rw [← ha', ← hp', ENat.toNat_natCast, ENat.toNat_natCast]
      rw [hloss, ← ha', ← hq']
      have e : ENNReal.ofReal ((a' : ℝ) - p' + D) = ((a' - p' + D : ℕ) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_natCast]
        congr 1
        push_cast [Nat.cast_sub hpa']
        ring
      rw [e]
      have : a' ≤ q' + (a' - p' + D) := by omega
      exact_mod_cast this
    · rw [hξhigh k h]
      exact Drop.capCount_le_add_dropPen hg hg1 hZa x J (n : ℕ∞) hk (hhigh k hk)
  have hmain := extra_le_dkr_add_price hg H hd J hJy hY' hYY'
    (hξm.mono_set (hsub le_rfl)) (fun k hk => hξ0 k hk.1) (fun k hk => hξB k hk.1) hcount
  have hsplit : dkr (r g) ξ 0 1 = dkr (r g) ξ 0 k₀ + dkr (r g) ξ k₀ 1 :=
    dkr_split hk₀.le hk₀1.le (hint le_rfl) (hint hk₀.le)
  have hlowpart : dkr (r g) ξ 0 k₀ = penCost g n b Z x B k₀ + (D : ℝ) * k₀ ^ r g := by
    rw [dkr_congr hξlow]
    have hint1 : IntegrableOn (fun k => loss k * (r g * k ^ (r g - 1))) (Ioc 0 k₀) :=
      integrableOn_dkr_of_bound (M := n) hr (hlossm.mono_set (hsub le_rfl)) fun k hk => by
        rw [abs_le]
        exact ⟨by linarith [hloss0 k hk.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)], hlossn k⟩
    have hint2 : IntegrableOn (fun k => (D : ℝ) * (r g * k ^ (r g - 1))) (Ioc 0 k₀) :=
      integrableOn_dkr_of_bound (M := D) hr aestronglyMeasurable_const fun k _ =>
        (abs_of_nonneg (Nat.cast_nonneg _)).le
    rw [dkr_add hint1 hint2, dkr_const hr hk₀.le, Real.zero_rpow hr.ne', sub_zero]
    rfl
  have hhighpart : dkr (r g) ξ k₀ 1 = dkr (r g) ξJ k₀ 1 :=
    dkr_congr fun k hk => hξhigh k hk.1
  rw [hsplit, hlowpart, hhighpart] at hmain
  linarith

end Assembly

end Deletion

end LTSmallExp.Local
