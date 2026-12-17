import LTFixedRank.Spectral.BSBackground
import LTFixedRank.Spectral.EigSlope
import LTFixedRank.Spectral.Resolvent.Extensions.Strip
import LTFixedRank.Optimizer.Defs
import LTFixedRank.Optimizer.Existence.Basic

/-!
# The top background Birman–Schwinger value at a root

At the `(m+1)`-st root `p` of `W + Y`, with `kSq W (m+1) < p²` and the first `m` levels of `W` at
least `4p²`, the top value of `bsBg W Y p` is at most one (`eig_bsBg_le_one_of_root`).

If it exceeded one, a vector `ψ` with `√Y ψ ∈ L²` (a truncation) would have Rayleigh quotient
above one. Its quadratic form is the resolvent entry `⟪R_u g, g⟫`, `g = √Y ψ`
(`inner_bsBg_eq_resolvent`), which is continuous in `u` (`continuousAt_resolventEntry`, from the
analytic continuation in `log u`). So the top value stays above one at some `u ∈ (p, 2p)`, and
`bs_inertia_of_integrable` at `u` gives `m + 1` levels of `W + Y` at or above `u² > p²`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

namespace RootCrossing

variable {γ : ℝ} {W Y : Plane → ℝ} {u : ℝ}

open BSBackgroundEq in
/-- For `√Y ψ ∈ L²`, the quadratic form of `√Y R_u^W √Y` at `ψ` is `⟪R_u g, g⟫`, `g = √Y ψ`. -/
theorem inner_bsBg_eq_resolvent (hγ : 0 < γ) (hW : BSData γ W) (hW1 : Integrable W)
    (hY : BSData γ Y) (hu : 0 < u) (hgap : NoEigenAt W u) (ψ : L2)
    (hψ : MemLp (fun x => Real.sqrt (Y x) * ψ x) 2) :
    ⟪bsBg W Y u ψ, ψ⟫_ℝ = ⟪resolvent W u (hψ.toLp _), hψ.toLp _⟫_ℝ := by
  have hYok : SqrtMulOK Y := hY.sqrtMulOK hγ
  set A := 1 - bsAdd W u
  set S := bsSqrt Y u
  set w := Ring.inverse A (ContinuousLinearMap.adjoint S ψ)
  set g : L2 := hψ.toLp _
  have hres : toL2 (toH1 u w) = resolvent W u g := by
    have h := resSqrtOp_eq_of_memLp hγ hW hY hu hgap ψ hψ
    have e : resSqrtOp W Y u ψ = u • toL2 (toH1 u w) := rfl
    rw [e] at h
    exact smul_right_injective L2 hu.ne' h
  have hB : bsBg W Y u ψ = sqrtMul Y (toH1 u w) := by
    rw [bsBg_eq_bsSqrt_comp hγ hW hW1 hY hu hgap]; rfl
  rw [hB, ← hres, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_sqrtMul hYok (toH1 u w), MemLp.coeFn_toLp hψ] with x h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Continuity of `t ↦ ⟪g, R_{p e^t} g⟫` at `t = 0`. -/
theorem continuousAt_resolventEntry (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) {p : ℝ} (hp : 0 < p) (hgap : NoEigenAt W p)
    (g : L2) :
    ContinuousAt (fun t : ℝ => ⟪g, resolvent W (p * Real.exp t) g⟫_ℝ) 0 := by
  have hspec : SolvesWeak W p (resolvent W p) := resolvent_spec hγ hW hWm hW0 hp hgap
  set C₀ := p ^ 2 * ‖resolvent W p‖ + 1
  have hC₀ : 0 < C₀ := by positivity
  have hR : p ^ 2 * ‖resolvent W p‖ ≤ C₀ := by simp [C₀]
  set ρ := stripRadius C₀
  have hρ : 0 < ρ := stripRadius_pos hC₀
  set F := logEntry (resolvent W p) (ContinuousLinearMap.id ℝ L2) (ContinuousLinearMap.id ℝ L2)
    p g g
  have hF : ContinuousAt F 0 :=
    ((logEntry_differentiableOn hp hC₀ hR g g).continuousOn).continuousAt
      (Metric.ball_mem_nhds 0 hρ)
  have hF' : ContinuousAt F ((0 : ℝ) : ℂ) := by simpa using hF
  have hFr : ContinuousAt (fun t : ℝ => (F (t : ℂ)).re) 0 :=
    Complex.continuous_re.continuousAt.comp (hF'.comp Complex.continuous_ofReal.continuousAt)
  refine hFr.congr ?_
  have hnhds : {t : ℝ | |t| < ρ} ∈ 𝓝 (0 : ℝ) := by
    have : Metric.ball (0 : ℝ) ρ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hρ
    simpa [Metric.ball, Real.dist_eq] using this
  filter_upwards [hnhds] with t ht
  have := logEntry_ofReal hγ hW hWm hW0 hspec hp hC₀ hR (ContinuousLinearMap.id ℝ L2)
    (ContinuousLinearMap.id ℝ L2) g g ht
  simp only [F] at this ⊢
  rw [this]
  simp

end RootCrossing

open RootCrossing BSBackgroundEq in
/-- At the `(m+1)`-st root `p` of `W + Y`, if `W` has at most `m` levels above `p²` (strictly
below, `kSq W (m+1) < p²`) and its first `m` levels are above `4p²`, then the top
Birman–Schwinger value of `Y` against `W` at `p` is at most one. If it exceeded one, continuity in
`u` and `bs_inertia` at some `u > p` close to `p` would give `m + 1` levels of `W + Y` at or above
`u² > p²`. -/
theorem eig_bsBg_le_one_of_root {γ : ℝ} (hγ : 0 < γ) {W Y : Plane → ℝ} {m : ℕ} {p : ℝ}
    (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hW1 : Integrable W) (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hY : Admissible γ Y) (hp : 0 < p)
    (hroot : momentum (W + Y) (m + 1) = p)
    (hhigh : kSq W (m + 1) < ENNReal.ofReal (p ^ 2))
    (hlow : ∀ j, 1 ≤ j → j ≤ m → ENNReal.ofReal (4 * p ^ 2) ≤ kSq W j) :
    eig (bsBg W Y p) 1 ≤ 1 := by
  by_contra hcon
  push Not at hcon
  have hBS : BSData γ W := ⟨hWm, hW0, hW⟩
  have hYd : BSData γ Y := hY.bsData
  have hWY : Admissible γ (W + Y) := Admissible.add_left hBS hY
  have hgapu : ∀ v, p ≤ v → v < 2 * p → NoEigenAt W v := by
    intro v hv1 hv2 j hj
    rcases le_or_gt j m with hjm | hjm
    · have h1 : ENNReal.ofReal (v ^ 2) < ENNReal.ofReal (4 * p ^ 2) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith)
      exact (lt_of_lt_of_le h1 (hlow j hj hjm)).ne'
    · have h1 : ENNReal.ofReal (p ^ 2) ≤ ENNReal.ofReal (v ^ 2) :=
        ENNReal.ofReal_le_ofReal (by nlinarith)
      exact (lt_of_le_of_lt (kSq_antitone W (by omega : m + 1 ≤ j)) (hhigh.trans_le h1)).ne
  have hgp := hgapu p le_rfl (by linarith)
  set T := bsBg W Y p
  have hnt : Nontrivial L2 := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    have hE : IsEmpty {V : Submodule ℝ L2 // Module.finrank ℝ V = 1} := ⟨fun V => by
      have : Subsingleton V.1 := inferInstance
      have := V.2
      rw [Module.finrank_zero_of_subsingleton] at this
      exact zero_ne_one this⟩
    have : eig T 1 = 0 := by unfold eig; exact Real.iSup_of_isEmpty _
    linarith
  -- a truncated vector with Rayleigh quotient above one
  obtain ⟨x, hx0, hx⟩ := exists_lt_rayleigh T (ε := eig T 1 - 1) (by linarith)
  have hx1 : 1 < rayleigh T x := by linarith
  have hxn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx0)
  have hcont : ContinuousAt (rayleigh T) x := by
    unfold rayleigh
    exact ((T.continuous.inner continuous_id).continuousAt).div
      (continuous_norm.pow 2).continuousAt hxn
  obtain ⟨n, hn⟩ := ((hcont.tendsto.comp (tendsto_trunc hYd.1 x)).eventually
    (lt_mem_nhds hx1)).exists
  set ψ := trunc hYd.1 x n
  have hψ := memLp_sqrt_mul_trunc hYd x n
  set g : L2 := hψ.toLp _
  have hn' : 1 < rayleigh T ψ := hn
  have hψ0 : ψ ≠ 0 := by
    intro h; rw [h] at hn'; simp [rayleigh] at hn'; linarith
  have hnorm : 0 < ‖ψ‖ ^ 2 := by have := norm_pos_iff.2 hψ0; positivity
  have hq : ‖ψ‖ ^ 2 < ⟪T ψ, ψ⟫_ℝ := by
    unfold rayleigh at hn'; rwa [lt_div_iff₀ hnorm, one_mul] at hn'
  rw [inner_bsBg_eq_resolvent hγ hBS hW1 hYd hp hgp ψ hψ, real_inner_comm] at hq
  -- continuity of the resolvent entry
  have hc := continuousAt_resolventEntry hγ hW hWm hW0 hp hgp g
  have hq0 : ‖ψ‖ ^ 2 < ⟪g, resolvent W (p * Real.exp 0) g⟫_ℝ := by simpa using hq
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (lt_mem_nhds hq0))
  set t := min (δ / 2) (Real.log 2 / 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht0 : 0 < t := lt_min (by linarith) (by linarith)
  have htδ : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htl : t < Real.log 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  set v := p * Real.exp t
  have hpv : p < v := by
    have := Real.one_lt_exp_iff.2 ht0
    simp only [v]; nlinarith
  have hv2 : v < 2 * p := by
    have : Real.exp t < 2 := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]; exact Real.exp_lt_exp.2 htl
    simp only [v]; nlinarith
  have hv0 : 0 < v := by linarith
  have hgv := hgapu v hpv.le hv2
  have hqv : ‖ψ‖ ^ 2 < ⟪bsBg W Y v ψ, ψ⟫_ℝ := by
    rw [inner_bsBg_eq_resolvent hγ hBS hW1 hYd hv0 hgv ψ hψ, real_inner_comm]
    exact hδP htδ
  have heig : 1 < eig (bsBg W Y v) 1 := by
    have hr : 1 < rayleigh (bsBg W Y v) ψ := by
      unfold rayleigh; rw [lt_div_iff₀ hnorm, one_mul]; exact hqv
    exact lt_of_lt_of_le hr (rayleigh_le_eig_one_of_ne _ hψ0)
  have hcount : 1 ≤ count (bsBg W Y v) 1 :=
    Set.one_le_encard_iff_nonempty.2 ⟨1, le_rfl, heig.le⟩
  have hin := bs_inertia_of_integrable hγ hW hW1 hWm hW0 hY hv0 hgv
  have hS2 : (m : ℕ∞) ≤ {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (v ^ 2) < kSq W j}.encard := by
    have hsub : ((Finset.Icc 1 m : Finset ℕ) : Set ℕ) ⊆
        {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (v ^ 2) < kSq W j} := by
      intro j hj
      simp only [Finset.coe_Icc, Set.mem_Icc] at hj
      refine ⟨hj.1, lt_of_lt_of_le ?_ (hlow j hj.1 hj.2)⟩
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith)
    have := Set.encard_le_encard hsub
    rwa [Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc, Nat.add_sub_cancel] at this
  have hS1 : ((m + 1 : ℕ) : ℕ∞) ≤
      {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (v ^ 2) ≤ kSq (W + Y) j}.encard := by
    rw [hin]; push_cast; exact add_le_add hS2 hcount
  have hkey : ENNReal.ofReal (v ^ 2) ≤ kSq (W + Y) (m + 1) := by
    by_contra hlt
    push Not at hlt
    have hsub : {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (v ^ 2) ≤ kSq (W + Y) j} ⊆
        ((Finset.Icc 1 m : Finset ℕ) : Set ℕ) := by
      rintro j ⟨hj1, hj⟩
      simp only [Finset.coe_Icc, Set.mem_Icc]
      refine ⟨hj1, ?_⟩
      by_contra hjm
      push Not at hjm
      exact absurd (hj.trans (kSq_antitone _ (by omega : m + 1 ≤ j))) (not_le.2 hlt)
    have := hS1.trans (Set.encard_le_encard hsub)
    rw [Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc, Nat.add_sub_cancel] at this
    norm_cast at this
    omega
  have kfin := kSq_ne_top hγ hWY (by omega : 1 ≤ m + 1)
  have hp2 : p ^ 2 = (kSq (W + Y) (m + 1)).toReal := by
    rw [← hroot, momentum, Real.sq_sqrt ENNReal.toReal_nonneg]
  have := ENNReal.toReal_mono kfin hkey
  rw [ENNReal.toReal_ofReal (by positivity), ← hp2] at this
  nlinarith

end LTFixedRank
