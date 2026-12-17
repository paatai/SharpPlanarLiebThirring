import LTSmallExp.Comparison.Reduction.Squares.Assembly

/-!
# Completing the squares: the band estimate

Under `SquaresData`, the reduced form of the fast block at a real `x` is bounded by the screened
functional (lines 1536–1559). The field of the main source splits as `U + u + V_off + V_on + V_M`
(active part, residual, complementary wells off and on the fast unit disks, `D_m`). With `w` from
the reduction of the fast block and `v = V − w`, (variance) is applied to `U + u + V_off` against
`v − (V_on + V_M)`, (tails) to `w`, (very) to `w − u`, and `v − (V_off + V_on + V_M)` is the
competitor in the response energy of `U + u`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 H1 toL2 toL2Fun innerU grad testFunctions ofTest)
open AffineApprox Squares Classical

namespace BandSites

variable {ι : Type*} [Fintype ι] {S : BandSites ι} {κc : BandConsts} {x ε a b Bc Bt Bm : ℝ}

namespace SquaresData

/-- The band estimate: `fastRedForm ≤ screenForm` at a real `x`, given the constants of
(variance), (tails), (very) and of the form bounds of the complementary wells. -/
theorem fastRedForm_le (hD : S.SquaresData κc x ε a b Bc Bt Bm) (f : BandSrc ι)
    {lam Cs cs : ℝ}
    (hg1 : S.g ≤ 1) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 400) (ha0 : 0 ≤ a) (ha : 100 * a ≤ S.g)
    (hb0 : 0 ≤ b) (hb : 100 * b ≤ S.g) (hl0 : 0 ≤ lam) (hl : lam ≤ 1 / 6)
    (hBc : 0 ≤ Bc) (hBt : 0 ≤ Bt) (hBm : 0 ≤ Bm)
    (hcN : (108 * a + 8 * b) * Bc + (76 * ε + 32 * a + 16 * b) * (Bt + Bm) ≤
      Cs * Real.exp (-(cs * Scales.K S.g)))
    (hcU : 40 * a + 2 * b + 19 * a * S.srcFactor κc ^ 2 ≤ Cs * Real.exp (-(cs * Scales.K S.g)))
    (hcR : 108 * a ≤ Real.exp (-(cs / S.g)))
    (hlN : (4 + 4 * a) * Bc + (8 + 4 * ε) * (Bt + Bm) ≤ Cs * S.g ^ (-Cs))
    (hlU : 2 * a + a * S.srcFactor κc ^ 2 ≤ Real.exp (-(cs / S.g))) :
    S.fastRedForm x f f ≤ S.screenForm lam κc Cs cs x f := by
  have hk : 0 < Real.exp x := Real.exp_pos x
  have hg := hD.g_pos
  obtain ⟨U, hU, hUv⟩ := exists_field hk (S.srcAct κc x f)
  obtain ⟨u, hu, huv⟩ := exists_field hk (mulSqrt S.resPiece (BandSrc.pR f))
  obtain ⟨Vc, -, hVcv⟩ := exists_field hk (S.srcOff κc x f)
  obtain ⟨Vt, -, hVtv⟩ := exists_field hk (S.srcOn κc x f)
  obtain ⟨Vm, -, hVmv⟩ := exists_field hk (mulSqrt S.midPiece (BandSrc.pM f))
  have hsplit := S.mainSrc_split κc x f hD.pieces (fun i hi => hD.notMem_fast hi)
    (fun i hi => hD.mulSqrt_actIn' i hi)
  obtain ⟨V, hVdef⟩ : ∃ V : H1, V = U + u + Vc + Vt + Vm := ⟨_, rfl⟩
  have hVv : ∀ φ : H1, innerU (Real.exp x) V φ = ⟪S.mainSrc f, toL2 φ⟫_ℝ := by
    intro φ
    rw [hVdef, hsplit]
    simp only [map_add, add_apply, inner_add_left, hUv, huv, hVcv, hVtv, hVmv]
  have hV : toL2 V = resolventL x (S.mainSrc f) := toL2_eq_of_innerU hk hVv
  obtain ⟨w, hw⟩ := S.fastRedForm_le_of_field hD.pieces hg hD.part hD.core_int x f hV hVv
  have hres : S.resU x f = toL2 u := hu.symm
  -- (variance) for `U + u + V_off` against `v − (V_on + V_M)`
  have hhom : ∀ φ : LTFixedRank.testFunctions, tsupport (φ : Plane → ℝ) ⊆ S.Ub →
      innerU (Real.exp x) (U + u + Vc) (ofTest φ) =
        ∫ y, S.homSrc κc x f y * (φ : Plane → ℝ) y := by
    intro φ hφ
    rw [← hD.inner_hom_test f φ hφ]
    simp only [map_add, add_apply, inner_add_left, hUv, huv, hVcv]
  have hvar := hD.variance (S.homSrc κc x f) (fun i => S.srcFactor κc * S.actCoef κc x i f)
    (hD.homSrc_meas f) (hD.homSrc_bound f) (U + u + Vc) (V - w - (Vt + Vm)) hhom
  have hUw : U + u + Vc - (V - w - (Vt + Vm)) = w := by rw [hVdef]; abel
  rw [hUw] at hvar
  have hκ : (∑ i ∈ S.active, (S.srcFactor κc * S.actCoef κc x i f) ^ 2 * S.srcErr i) =
      S.srcFactor κc ^ 2 * ∑ i ∈ S.active, S.actCoef κc x i f ^ 2 * S.srcErr i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hGV : S.g * ∑ j ∈ S.fast, coreVar (dens (S.bs (S.C j))) (toL2 w) ≤
      ε * ‖grad (V - w - (Vt + Vm))‖ ^ 2 +
        a * ((∫ y in S.Ωl 0, ‖(grad (U + u + Vc) : Plane → Plane) y‖ ^ 2) +
          ∑ j ∈ S.fast, coreMean (dens (S.bs (S.C j))) w ^ 2 +
          S.srcFactor κc ^ 2 * ∑ i ∈ S.active, S.actCoef κc x i f ^ 2 * S.srcErr i) := by
    rw [← hκ]
    exact hvar
  have hGc : ‖grad (V - w - (Vt + Vm))‖ ^ 2 ≤ 2 * innerU (Real.exp x) (V - w) (V - w) +
      4 * innerU (Real.exp x) Vt Vt + 4 * innerU (Real.exp x) Vm Vm := by
    have h1 := norm_grad_sq_le_innerU (Real.exp x) (V - w - (Vt + Vm))
    have h2 := innerU_sub_self_le (Real.exp x) (V - w) (Vt + Vm)
    have h3 := innerU_add_self_le (Real.exp x) Vt Vm
    linarith
  have hDu : (∫ y in S.Ωl 0, ‖(grad (U + u + Vc) : Plane → Plane) y‖ ^ 2) ≤
      2 * (∫ y in S.Ωl 0, ‖(grad U : Plane → Plane) y‖ ^ 2) + 4 * innerU (Real.exp x) u u +
        4 * innerU (Real.exp x) Vc Vc := by
    have h1 := setIntegral_grad_add_le (S.Ωl 0) U (u + Vc)
    have h2 := setIntegral_norm_grad_sq_le_innerU (S.Ωl 0) (Real.exp x) (u + Vc)
    have h3 := innerU_add_self_le (Real.exp x) u Vc
    rw [add_assoc U u Vc]
    linarith
  -- (tails) for `w`
  have hTl := hD.tails w
  have hTG : (∑' l : ℕ, Real.exp (-(9000 * l)) *
        ∫ y in S.Ωl l, ‖(grad w : Plane → Plane) y‖ ^ 2) ≤
      2 * (∑' l : ℕ, Real.exp (-(9000 * l)) * ∫ y in S.Ωl l, ‖(grad U : Plane → Plane) y‖ ^ 2) +
        32 * (innerU (Real.exp x) u u + innerU (Real.exp x) Vc Vc + innerU (Real.exp x) Vt Vt +
          innerU (Real.exp x) Vm Vm) + 8 * innerU (Real.exp x) (V - w) (V - w) := by
    have h1 := tsum_exp_grad_add_le S.Ωl (Real.exp x) U (w - U)
    have e1 : U + (w - U) = w := by abel
    have e2 : w - U = u + Vc + (Vt + Vm) - (V - w) := by rw [hVdef]; abel
    rw [e1, e2] at h1
    have h2 := innerU_sub_self_le (Real.exp x) (u + Vc + (Vt + Vm)) (V - w)
    have h3 := innerU_add_self_le (Real.exp x) (u + Vc) (Vt + Vm)
    have h4 := innerU_add_self_le (Real.exp x) u Vc
    have h5 := innerU_add_self_le (Real.exp x) Vt Vm
    linarith
  -- (very) for `w − u`
  have hae : (fun y => toL2 (w - u) y + S.resU x f y) =ᵐ[volume] fun y => toL2 w y := by
    rw [hres, map_sub]
    filter_upwards [Lp.coeFn_sub (toL2 w) (toL2 u)] with y hy
    rw [hy, Pi.sub_apply]
    ring
  have hVfeq : (∑ j ∈ S.veryFast, ∫ y, S.bs (S.Din j) y * (toL2 (w - u) y + S.resU x f y) ^ 2) =
      ∑ j ∈ S.veryFast, ∫ y, S.bs (S.Din j) y * toL2 w y ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => integral_congr_ae ?_
    filter_upwards [hae] with y hy
    rw [hy]
  have hAmeq : (∑ j ∈ S.fast,
        (∫ y, (toL2 (w - u) y + S.resU x f y) * dens (S.bs (S.C j)) y) ^ 2) =
      ∑ j ∈ S.fast, coreMean (dens (S.bs (S.C j))) w ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coreMean]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hae] with y hy
    rw [hy]
  have hVf : (∑ j ∈ S.veryFast, ∫ y, S.bs (S.Din j) y * toL2 w y ^ 2) ≤
      b * ((∫ y in S.Ωs, ‖(grad (w - u) : Plane → Plane) y‖ ^ 2) +
        ∑ j ∈ S.fast, coreMean (dens (S.bs (S.C j))) w ^ 2) +
        S.g * (∫ y, S.ext.θ y * (BandSrc.pR f : Plane → ℝ) y ^ 2) +
        (∫ y, S.ext.Z y * (S.resU x f : Plane → ℝ) y ^ 2) / 4 := by
    have h := hD.very f (w - u)
    rw [hVfeq, hAmeq] at h
    linarith
  have hDs : (∫ y in S.Ωs, ‖(grad (w - u) : Plane → Plane) y‖ ^ 2) ≤
      2 * (∫ y in S.Ωs, ‖(grad U : Plane → Plane) y‖ ^ 2) + 8 * innerU (Real.exp x) Vc Vc +
        16 * innerU (Real.exp x) Vt Vt + 16 * innerU (Real.exp x) Vm Vm +
        4 * innerU (Real.exp x) (V - w) (V - w) := by
    have hwu : w - u = U + (Vc + (Vt + Vm) - (V - w)) := by rw [hVdef]; abel
    rw [hwu]
    have h1 := setIntegral_grad_add_le S.Ωs U (Vc + (Vt + Vm) - (V - w))
    have h2 := setIntegral_norm_grad_sq_le_innerU S.Ωs (Real.exp x) (Vc + (Vt + Vm) - (V - w))
    have h3 := innerU_sub_self_le (Real.exp x) (Vc + (Vt + Vm)) (V - w)
    have h4 := innerU_add_self_le (Real.exp x) Vc (Vt + Vm)
    have h5 := innerU_add_self_le (Real.exp x) Vt Vm
    linarith
  -- the gradient Gram form of `U`
  have hUG := hD.ugram f U (S.toL2_eq_actU κc x f hU)
  have hUG0l := setIntegral_le_tsum_exp_grad S.Ωl U
  -- the fields of the complementary wells and of `D_m`
  have hsum := S.sum_compIn_add κc x f hD.disj
  have hpM := sq_nonneg ‖BandSrc.pM f‖
  have hcomp0 : 0 ≤ ∑ i ∈ S.active ∪ S.slow, ‖S.compIn κc x f i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hF1 : innerU (Real.exp x) Vc Vc ≤ Bc * S.compNorm κc x f :=
    (innerU_field_le (S.active ∪ S.slow) S.offPiece (S.compIn κc x f)
      (fun i _ => hD.offPiece_meas i) (fun i _ => hD.offPiece_nonneg i)
      (fun i _ => hD.offPiece_bdd i) hBc hD.form_off hVcv).trans
      (mul_le_mul_of_nonneg_left (by linarith) hBc)
  have hF2 : innerU (Real.exp x) Vt Vt ≤ Bt * S.compNorm κc x f :=
    (innerU_field_le (S.active ∪ S.slow) S.onPiece (S.compIn κc x f)
      (fun i _ => hD.onPiece_meas i) (fun i _ => hD.onPiece_nonneg i)
      (fun i _ => hD.onPiece_bdd i) hBt hD.form_on hVtv).trans
      (mul_le_mul_of_nonneg_left (by linarith) hBt)
  have hF3 : innerU (Real.exp x) Vm Vm ≤ Bm * S.compNorm κc x f :=
    (innerU_field_le_one (BandSrc.pM f) hD.pieces.meas_mid hD.pieces.nonneg_mid
      hD.pieces.bdd_mid hBm hD.form_mid hVmv).trans
      (mul_le_mul_of_nonneg_left (by linarith) hBm)
  -- the response energy, with competitor `v − (V_off + V_on + V_M)`
  have hAU : (S.actU κc x f + S.resU x f : L2) = toL2 (U + u) := by
    rw [map_add, S.toL2_eq_actU κc x f hU, hres]
  have hae2 : (fun y => (S.actU κc x f + S.resU x f : L2) y -
      toL2 (V - w - (Vc + (Vt + Vm))) y) =ᵐ[volume] fun y => toL2 w y := by
    have e : U + u - (V - w - (Vc + (Vt + Vm))) = w := by rw [hVdef]; abel
    rw [hAU]
    filter_upwards [Lp.coeFn_sub (toL2 (U + u)) (toL2 (V - w - (Vc + (Vt + Vm))))] with y hy
    simp only [Pi.sub_apply] at hy
    rw [← hy, ← map_sub, e]
  have hE : respEnergy (Real.exp x) S.qb (S.actU κc x f + S.resU x f : L2) ≤
      innerU (Real.exp x) (V - w - (Vc + (Vt + Vm))) (V - w - (Vc + (Vt + Vm))) +
        ∫ y, S.qb y * toL2 w y ^ 2 := by
    refine (respEnergy_le hD.qb_nonneg _ (V - w - (Vc + (Vt + Vm)))).trans_eq ?_
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hae2] with y hy
    rw [hy]
  have hIp : innerU (Real.exp x) (V - w - (Vc + (Vt + Vm))) (V - w - (Vc + (Vt + Vm))) ≤
      2 * innerU (Real.exp x) (V - w) (V - w) + 4 * innerU (Real.exp x) Vc Vc +
        8 * innerU (Real.exp x) Vt Vt + 8 * innerU (Real.exp x) Vm Vm := by
    have h1 := innerU_sub_self_le (Real.exp x) (V - w) (Vc + (Vt + Vm))
    have h2 := innerU_add_self_le (Real.exp x) Vc (Vt + Vm)
    have h3 := innerU_add_self_le (Real.exp x) Vt Vm
    linarith
  have hIq := hD.integral_qb_le w
  have hVar := hD.var_cost_le w
  -- signs
  have hκ2 : 0 ≤ S.srcFactor κc ^ 2 := sq_nonneg _
  have hNv := innerU_self_nonneg (Real.exp x) (V - w)
  have hAm : 0 ≤ ∑ j ∈ S.fast, coreMean (dens (S.bs (S.C j))) w ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hRN := innerU_self_nonneg (Real.exp x) u
  have hUG0 := setIntegral_norm_grad_sq_nonneg (S.Ωl 0) U
  have hUGs := setIntegral_norm_grad_sq_nonneg S.Ωs U
  have hSG : 0 ≤ ∑ i ∈ S.active, S.actCoef κc x i f ^ 2 * S.srcErr i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _)
      (integral_nonneg fun y => (Real.exp_pos _).le)
  have hNC : 0 ≤ S.compNorm κc x f := by linarith
  have key := squares_arith hg1 hε0 hε ha0 ha hb0 hb hl0 hl hκ2 hNv hAm hRN hUG0 hUGs hSG hNC
    hVar hGV hGc hDu hTl hTG hVf hDs hUG hUG0l hF1 hF2 hF3 hE hIp hIq hcN hcU hcR hlN hlU
  -- the reduced form of the fast block
  have hAmA : (∑ j : S.fast, ⟪S.coreDens j.1, toL2 w⟫_ℝ ^ 2) =
      ∑ j ∈ S.fast, coreMean (dens (S.bs (S.C j))) w ^ 2 := by
    rw [Finset.sum_coe_sort S.fast (fun j => ⟪S.coreDens j, toL2 w⟫_ℝ ^ 2)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [S.inner_coreDens j (hD.C_meas hj) (hD.C_nonneg hj) (hD.C_bdd hj) (hD.core_int j hj)]
  rw [hAmA] at hw
  have hRNeq : S.resNormSq x f = innerU (Real.exp x) u u := by
    rw [resNormSq, hres]
    exact (huv u).symm
  rw [screenForm, hRNeq]
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have := mul_le_mul_of_nonneg_left key hpi
  linarith

end SquaresData

end BandSites

end LTSmallExp.Comparison
