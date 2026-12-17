import LTFixedRank.Cut.NextExterior.Seeds
import LTFixedRank.Cut.NextExterior.Window
import LTFixedRank.Cut.Proposition
import LTFixedRank.Scalar.RankOne
import LTFixedRank.Cut.Fields.Group
import LTFixedRank.Spectral.BSKernel

/-!
# The transition of the cut construction (paper §4.3)

Across a zero gap, the selection of Section 2, Prop. `cut`, the fields of Section 4.2 and the
component response of Section 3 produce the next `GroupStage` (`stage_step`): `(smalladd)` and
`(farprice)`, spectral counts via compression, neutral norms and IMS, margins from depths and
`(screenout)` on the new exterior.

Prop. `cut` is stated in units of the next momentum `k₊`. A stage lives in normalized units
`k_1 = 1`. This file converts between them:

* `unitsData`: the `CutData` with centres `k₊ X_l`, depths `T_l = log(s_l / k₊)`, potential
  `rescale k₊ 0 V` and protected sets `k₊ K_l`;
* `natDist_units`: native distances `s_l |x - X_l|` are unit-free;
* `ePrice_units`: prices scale by `k₊^{-2γ}`;
* `farprice_of_deep`: (farprice) for the new cut from a far-price bound of (deepfar) type on the
  old exterior, `L_j ∫_E V^p ≤ A + C s_*^{2γ} e^{-y/8}` whenever all `s_l |x - X_l| ≥ y ≥ γ⁻²` on
  `E ⊆ Ω` (paper: "Equation (deepfar) supplies (farprice) because `Σ_{j>m} t_j / k₊^r ≤ N`").
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal Pointwise

noncomputable section

namespace LTFixedRank.Cut

variable {m : ℕ}

/-- The cut data at one index in units of the next momentum `k₊`. -/
def unitsData (k : ℝ) (X : Fin m → Plane) (s : Fin m → ℝ) (Tm : ℝ) (V : Plane → ℝ)
    (K : Fin m → Set Plane) (γ L₁ : ℝ) : CutData m where
  x := fun l => k • X l
  T := fun l => Real.log (s l / k)
  Tm := Tm
  V := rescale k 0 V
  K := fun l => k • K l
  γ := γ
  L₁ := L₁

lemma natDist_units {k : ℝ} (hk : 0 < k) {X : Fin m → Plane} {s : Fin m → ℝ} (hs : ∀ l, 0 < s l)
    (l : Fin m) (y : Plane) :
    natDist (fun l => k • X l) (fun l => Real.log (s l / k)) l (k • y) = s l * dist y (X l) := by
  unfold natDist nat_s
  rw [Real.exp_log (div_pos (hs l) hk), dist_smul₀, Real.norm_eq_abs, abs_of_pos hk]
  field_simp

lemma units_factor {k γ : ℝ} (hk : 0 < k) :
    k ^ 2 * (k⁻¹ ^ 2) ^ (1 + γ) = k ^ (-(2 * γ)) := by
  have h := native_factor_exp (Real.log k) γ
  rw [Real.exp_log hk] at h
  rw [h, Real.rpow_def_of_pos hk]
  ring_nf

/-- Prices in units of `k`: `𝒫(rescale k 0 V; kE) = k^{-2γ} 𝒫(V; E)`. -/
lemma ePrice_units {k : ℝ} (hk : 0 < k) {γ : ℝ} (hγ : 0 < γ) (L₁ : ℝ) (V : Plane → ℝ)
    (E : Set Plane) (hE : MeasurableSet E) :
    ePrice L₁ γ (rescale k 0 V) (k • E) =
      ENNReal.ofReal (k ^ (-(2 * γ))) * ePrice L₁ γ V E := by
  unfold ePrice
  have hS : MeasurableSet (k • E) := hE.const_smul₀ k
  have h := CutData.lintegral_rescale_indicator (V := V) hk 0 (show 0 < 1 + γ by linarith) Set.univ
    (k • E) E MeasurableSet.univ hS hE (fun X => by
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hk.ne', zero_add])
  have hl : ∫⁻ x in k • E, ENNReal.ofReal (rescale k 0 V x) ^ (1 + γ) =
      ∫⁻ X in k • E, ENNReal.ofReal (rescale k 0 (Set.univ.indicator V) X) ^ (1 + γ) := by
    simp [Set.indicator_univ]
  rw [hl, h, Set.univ_inter, units_factor hk]
  ring

/-- **(farprice) from a (deepfar)-type bound.** Suppose that on the old exterior `Ω` every
measurable `E ⊆ Ω` on which all native distances `s_l |x - X_l|` are at least `y ≥ γ⁻²` satisfies
`L_j ∫_E V^p ≤ A + C s_*^{2γ} e^{-y/8}`, that `L₁ ≤ L_j`, and that the protected sets cover the old
cut, `Ωᶜ ⊆ ⋃ K_l`. Then in units of `k₊` the cut data satisfy (farprice) with
`C₁ = A k₊^{-2γ}`, `C₂ = C`, and `T = log(s_* / k₊)`. -/
theorem farprice_of_deep {k : ℝ} (hk : 0 < k) {X : Fin m → Plane} {s : Fin m → ℝ}
    (hs : ∀ l, 0 < s l) {V : Plane → ℝ} {K : Fin m → Set Plane} {Ω : Set Plane}
    (hK : Ωᶜ ⊆ ⋃ l, K l) {γ L₁ Lj A C sStar : ℝ} (hγ : 0 < γ)
    (hL : L₁ ≤ Lj) (hsStar : 0 < sStar)
    (hdeep : ∀ E : Set Plane, MeasurableSet E → E ⊆ Ω → ∀ y, γ⁻¹ ^ 2 ≤ y →
      (∀ x ∈ E, ∀ l, y ≤ s l * dist x (X l)) →
      ENNReal.ofReal Lj * ∫⁻ x in E, ENNReal.ofReal (V x) ^ (1 + γ) ≤
        ENNReal.ofReal (A + C * sStar ^ (2 * γ) * Real.exp (-(y / 8)))) :
    ∀ E, MeasurableSet E → Disjoint E (unitsData k X s (Real.log (sStar / k)) V K γ L₁).Kall →
      ∀ y₀, γ⁻¹ ^ 2 ≤ y₀ →
      (∀ y ∈ E, ∀ j, y₀ ≤ natDist (fun l => k • X l) (fun l => Real.log (s l / k)) j y) →
      (unitsData k X s (Real.log (sStar / k)) V K γ L₁).price E ≤
        ENNReal.ofReal (A * k ^ (-(2 * γ)) +
          C * Real.exp (2 * γ * Real.log (sStar / k) - y₀ / 8)) := by
  intro E hE hEK y₀ hy₀ hnat
  set E₀ := k⁻¹ • E with hE₀
  have hkE : k • E₀ = E := by rw [hE₀, smul_inv_smul₀ hk.ne']
  have hE₀m : MeasurableSet E₀ := hE.const_smul₀ _
  have hE₀Ω : E₀ ⊆ Ω := by
    intro x hx
    by_contra hxΩ
    obtain ⟨l, hl⟩ := Set.mem_iUnion.1 (hK hxΩ)
    have hkx : k • x ∈ E := by
      rw [← hkE]; exact Set.smul_mem_smul_set hx
    have : k • x ∈ (unitsData k X s (Real.log (sStar / k)) V K γ L₁).Kall :=
      Set.mem_iUnion.2 ⟨l, Set.smul_mem_smul_set hl⟩
    exact Set.disjoint_left.1 hEK hkx this
  have hnat₀ : ∀ x ∈ E₀, ∀ l, y₀ ≤ s l * dist x (X l) := by
    intro x hx l
    have hkx : k • x ∈ E := by rw [← hkE]; exact Set.smul_mem_smul_set hx
    have := hnat (k • x) hkx l
    rwa [natDist_units hk hs] at this
  have hd := hdeep E₀ hE₀m hE₀Ω y₀ hy₀ hnat₀
  change ePrice L₁ γ (rescale k 0 V) E ≤ _
  rw [← hkE, ePrice_units hk hγ L₁ V E₀ hE₀m]
  have hmono : ePrice L₁ γ V E₀ ≤ ENNReal.ofReal Lj * ∫⁻ x in E₀, ENNReal.ofReal (V x) ^ (1 + γ) :=
    mul_le_mul' (ENNReal.ofReal_le_ofReal hL) le_rfl
  refine (mul_le_mul' le_rfl (hmono.trans hd)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have e : Real.exp (2 * γ * Real.log (sStar / k) - y₀ / 8) =
      k ^ (-(2 * γ)) * (sStar ^ (2 * γ) * Real.exp (-(y₀ / 8))) := by
    rw [Real.exp_sub, mul_comm (2 * γ), Real.exp_mul, Real.exp_log (div_pos hsStar hk),
      Real.div_rpow hsStar.le hk.le, Real.rpow_neg hk.le, Real.exp_neg]
    ring
  rw [e]
  ring_nf
  exact le_rfl

end LTFixedRank.Cut

namespace LTFixedRank

variable {j : ℕ}

/-! ### Depth of the poles of the next stage -/

/-- Across a zero gap at `b` the new poles (native momentum `k_b`) are infinitely deep at
`k_{b+1}`. -/
theorem deep_new {T : OptSeq j} {b : ℕ} (hb1 : 1 ≤ b) (hbj : b < j) (hz : T.ZeroGap b) :
    Tendsto (fun n => T.γ n * Real.log (T.k n b / T.k n (b + 1))) (𝔘 : Filter ℕ) atTop := by
  have hpos : ∀ n, 0 < T.ratio n b := fun n => by
    unfold OptSeq.ratio
    exact Real.rpow_pos_of_pos (div_pos (stepK_pos T (by omega) n (by omega) (by omega))
      (stepK_pos T (by omega) n hb1 (by omega))) _
  have hlog : Tendsto (fun n => Real.log (T.ratio n b)) (𝔘 : Filter ℕ) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨hz, Eventually.of_forall hpos⟩)
  have h2 : Tendsto (fun n => -(Real.log (T.ratio n b)) / 2) (𝔘 : Filter ℕ) atTop :=
    (tendsto_neg_atBot_atTop.comp hlog).atTop_div_const (by norm_num)
  refine h2.congr fun n => ?_
  have hb := stepK_pos T (by omega) n hb1 (by omega)
  have hb' := stepK_pos T (by omega) n (show 1 ≤ b + 1 by omega) (by omega)
  simp only [OptSeq.ratio, Exps.r]
  rw [Real.log_rpow (div_pos hb' hb), Real.log_div hb'.ne' hb.ne', Real.log_div hb.ne' hb'.ne']
  ring

/-- The old poles stay infinitely deep at `k_{b+1} ≤ k_a`. -/
theorem deep_old {T : OptSeq j} (S : GroupStage T) {b : ℕ} (hab : S.a ≤ b) (hbj : b < j)
    (l : Fin S.npole) :
    Tendsto (fun n => T.γ n * Real.log (S.s n l / T.k n (b + 1))) (𝔘 : Filter ℕ) atTop := by
  refine tendsto_atTop_mono (fun n => ?_) (S.deep l)
  have ha := stepK_pos T (by omega) n S.one_le_a (by omega)
  have hb' := stepK_pos T (by omega) n (show 1 ≤ b + 1 by omega) (by omega)
  have hle : T.k n (b + 1) ≤ T.k n S.a := stepK_antitone T n S.one_le_a (by omega)
  refine mul_le_mul_of_nonneg_left ?_ (T.γ_pos n).le
  exact Real.log_le_log (div_pos (S.s_pos n l) ha)
    (div_le_div_of_nonneg_left (S.s_pos n l).le hb' hle)

/-! ### Band choice for a site list -/

/-- Band choice for all pairs of a list of `m` sites: some `θ ∈ [a₀, a₀ + len]` gives the pair
dichotomy `𝔘`-eventually, if `2σm² < len`. -/
theorem exists_band_dichotomy {m : ℕ} (x : ℕ → Fin m → Plane) (T' : ℕ → Fin m → ℝ)
    (hT : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, 0 < T' n i) {a₀ len σ : ℝ} (hσ : 0 ≤ σ)
    (hlen : 2 * σ * (m * m : ℕ) < len) :
    ∃ θ ∈ Set.Icc a₀ (a₀ + len), ∀ᶠ n in (𝔘 : Filter ℕ),
      Cut.PairDichotomy (x n) (T' n) θ σ := by
  set h : Fin (m * m) → ℕ → ℝ := fun k n =>
    Cut.pairHeight (x n) (T' n) (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  obtain ⟨θ, hθ, hev⟩ := Cut.exists_band 𝔘 h hσ hlen
  refine ⟨θ, hθ, ?_⟩
  filter_upwards [hev, hT] with n hn hTn
  refine Cut.pairDichotomy_of_band hTn fun i l _ _ => ?_
  have := hn (finProdFinEquiv (i, l))
  simp only [h, Equiv.symm_apply_apply] at this
  exact this

/-! ### Sites and protected sets of the next cut -/

section Sites

variable {T : OptSeq j} {S : GroupStage T} {b : ℕ}

/-- Physical centre `k_a⁻¹ x_l` of a new site. -/
def seedX (Sel : GroupSeeds T S b) (n : ℕ) (l : Fin (b + 1 - S.a)) : Plane :=
  (T.k n S.a)⁻¹ • Sel.sel.x n l

/-- Physical outer one-scale radius `ρ e^{v_l/γ} / (P_l k_a)` of a new site. -/
def seedR (Sel : GroupSeeds T S b) (n : ℕ) (l : Fin (b + 1 - S.a)) : ℝ :=
  refRadius (T.γ n) * Real.exp (Sel.sel.v n l / T.γ n) / (Sel.sel.P n l * T.k n S.a)

/-- Retained sites of the next cut: old poles, then the new sites. -/
def stepX (Sel : GroupSeeds T S b) (n : ℕ) : Fin (S.npole + (b + 1 - S.a)) → Plane :=
  Fin.append (S.X n) (seedX Sel n)

/-- Native momenta of the retained sites: old `s_l`, new `k_b`. -/
def stepS (_Sel : GroupSeeds T S b) (n : ℕ) : Fin (S.npole + (b + 1 - S.a)) → ℝ :=
  Fin.append (S.s n) (fun _ => T.k n b)

/-- The band height of the transition that made the stage. -/
def stageθ (S : GroupStage T) : ℝ := Classical.choose S.extent

lemma stageθ_spec (S : GroupStage T) :
    0 < stageθ S ∧ stageθ S ≤ 1 / 8 + 2 * ((S.a : ℝ) - 1) / (16 * j) ∧
      (∀ᶠ n in (𝔘 : Filter ℕ), (S.Ω n)ᶜ ⊆ ⋃ l, closedBall (S.X n l)
        (2 * Real.exp (stageθ S * Real.log (S.s n l / T.k n S.a)) / S.s n l)) ∧
      ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l x, S.cells.seed n l x + S.cells.add n l x ≠ 0 →
        x ∈ closedBall (S.X n l)
          (2 * Real.exp (stageθ S * Real.log (S.s n l / T.k n S.a)) / S.s n l) :=
  Classical.choose_spec S.extent

/-- Protected part of an old pole: the old cut near it. -/
def oldProt (S : GroupStage T) (n : ℕ) (l : Fin S.npole) : Set Plane :=
  (S.Ω n)ᶜ ∩ closedBall (S.X n l)
    (2 * Real.exp (stageθ S * Real.log (S.s n l / T.k n S.a)) / S.s n l)

/-- Protected part of a new site: its selected cell within the outer one-scale radius. -/
def newProt (Sel : GroupSeeds T S b) (n : ℕ) (l : Fin (b + 1 - S.a)) : Set Plane :=
  {x | T.k n S.a • x ∈ Sel.sel.E n l ∧ ‖x - seedX Sel n l‖ ≤ seedR Sel n l}

/-- Protected sets of the next cut. -/
def stepK (Sel : GroupSeeds T S b) (n : ℕ) : Fin (S.npole + (b + 1 - S.a)) → Set Plane :=
  Fin.append (oldProt S n) (newProt Sel n)

/-- The protected sets cover the old cut. -/
theorem compl_subset_stepK (Sel : GroupSeeds T S b) :
    ∀ᶠ n in (𝔘 : Filter ℕ), (S.Ω n)ᶜ ⊆ ⋃ l, stepK Sel n l := by
  filter_upwards [(stageθ_spec S).2.2.1] with n hn x hx
  obtain ⟨l, hl⟩ := Set.mem_iUnion.1 (hn hx)
  refine Set.mem_iUnion.2 ⟨Fin.castAdd _ l, ?_⟩
  simp only [stepK, Fin.append_left]
  exact ⟨hx, hl⟩

lemma measurableSet_oldProt (S : GroupStage T) (n : ℕ) (l : Fin S.npole) :
    MeasurableSet (oldProt S n l) :=
  (S.Ω_meas n).compl.inter measurableSet_closedBall

lemma measurableSet_newProt (Sel : GroupSeeds T S b) (n : ℕ) (l : Fin (b + 1 - S.a)) :
    MeasurableSet (newProt Sel n l) := by
  have e : newProt Sel n l = (fun x => T.k n S.a • x) ⁻¹' Sel.sel.E n l ∩
      {x | ‖x - seedX Sel n l‖ ≤ seedR Sel n l} := rfl
  rw [e]
  refine ((Sel.sel.measurable n l).preimage (measurable_const_smul (T.k n S.a))).inter ?_
  exact measurableSet_le (measurable_id.sub measurable_const).norm measurable_const

lemma measurableSet_stepK (Sel : GroupSeeds T S b) (n : ℕ) (l : Fin (S.npole + (b + 1 - S.a))) :
    MeasurableSet (stepK Sel n l) := by
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · simp only [stepK, Fin.append_left]; exact measurableSet_oldProt S n l
  · simp only [stepK, Fin.append_right]; exact measurableSet_newProt Sel n l

end Sites

/-! ### Protected sets lie in the protected discs of the next cut -/

/-- An old support of physical radius `2e^{θ_S T_old}/s` fits in the protected disc of the next
cut, `k₊ · B̄(X, 2e^{θ_S T_old}/s) ⊆ B(k₊X, e^{(θ-1-ν)T})`, `T = log(s/k₊) ≥ T_old ≥ 0`, once
`θ - ν - θ_S ≥ δ₀ > 0` and `3 ≤ e^{δ₀ T_old}`. -/
theorem smul_closedBall_old_sub {k s θ θS ν δ₀ To : ℝ} (hk : 0 < k) (hs : 0 < s) (X : Plane)
    (hgap : θS + δ₀ ≤ θ - ν) (hTo : 0 ≤ To) (hToT : To ≤ Real.log (s / k))
    (h3 : 3 ≤ Real.exp (δ₀ * To)) (hθS : 0 ≤ θS) :
    k • closedBall X (2 * Real.exp (θS * To) / s) ⊆
      ball (k • X) (Real.exp ((θ - 1) * Real.log (s / k)) * Real.exp (-ν * Real.log (s / k))) := by
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_ball, dist_smul₀, Real.norm_eq_abs, abs_of_pos hk]
  rw [mem_closedBall] at hy
  set T := Real.log (s / k)
  have hT0 : 0 ≤ T := hTo.trans hToT
  have hks : k / s = Real.exp (-T) := by
    rw [Real.exp_neg, Real.exp_log (div_pos hs hk), inv_div]
  have hδ₀ : 0 < δ₀ := by
    by_contra h; push Not at h
    have : Real.exp (δ₀ * To) ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg h hTo)
    linarith
  calc k * dist y X ≤ k * (2 * Real.exp (θS * To) / s) := mul_le_mul_of_nonneg_left hy hk.le
    _ = 2 * Real.exp (θS * To) * Real.exp (-T) := by rw [← hks]; ring
    _ < 3 * Real.exp (θS * To) * Real.exp (-T) := by
        have := Real.exp_pos (θS * To); have := Real.exp_pos (-T); nlinarith
    _ ≤ Real.exp (δ₀ * To) * Real.exp (θS * To) * Real.exp (-T) := by gcongr
    _ ≤ Real.exp ((θ - ν) * T) * Real.exp (-T) := by
        rw [← Real.exp_add]
        gcongr
        nlinarith
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- A new site's protected set fits in its protected disc once `k₊ R < e^{(θ-1-ν)T}`. -/
theorem smul_closedBall_new_sub {k R θ ν T : ℝ} (hk : 0 < k) (X : Plane)
    (hR : k * R < Real.exp ((θ - 1) * T) * Real.exp (-ν * T)) :
    k • closedBall X R ⊆ ball (k • X) (Real.exp ((θ - 1) * T) * Real.exp (-ν * T)) := by
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_ball, dist_smul₀, Real.norm_eq_abs, abs_of_pos hk]
  rw [mem_closedBall] at hy
  exact (mul_le_mul_of_nonneg_left hy hk.le).trans_lt hR

/-- The selected momenta match the group momenta on the `γ`-log scale:
`γ log(P_l / a_l) → 0`. -/
theorem tendsto_gamma_log_P_div {T : OptSeq j} {S : GroupStage T} {b : ℕ}
    (Sel : GroupSeeds T S b) (hbj : b ≤ j)
    (hwin : ∃ Cw, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a b,
      T.k n i ∈ groupWindow (T.γ n) (T.k n S.a) Cw) (l : Fin (b + 1 - S.a)) :
    Tendsto (fun n => T.γ n * Real.log (Sel.sel.P n l / groupUnits T S.a n l))
      (𝔘 : Filter ℕ) (𝓝 0) := by
  obtain ⟨Cw, hCw⟩ := hwin
  have hl0 : (l : ℕ) + S.a < b + 1 := Nat.add_lt_of_lt_sub l.2
  have hl : S.a + (l : ℕ) ≤ b := by omega
  have ha1 := S.one_le_a
  have ha_pos : ∀ n, 0 < groupUnits T S.a n l := fun n =>
    div_pos (stepK_pos T (by omega) n (by have := S.one_le_a; omega) (by omega))
      (stepK_pos T (by omega) n S.one_le_a (by omega))
  -- `a_l^r ≥ e^{-2 C_w}`
  have hlow : ∀ᶠ n in (𝔘 : Filter ℕ), Real.exp (-(2 * |Cw|)) ≤
      groupUnits T S.a n l ^ Exps.r (T.γ n) := by
    filter_upwards [hCw] with n hn
    have hmem := (hn (S.a + l) (Finset.mem_Icc.2 ⟨by omega, hl⟩)).1
    have hka := stepK_pos T (by omega) n S.one_le_a (by omega)
    have hγ := T.γ_pos n
    have h1 : Real.exp (-(Cw / T.γ n)) ≤ groupUnits T S.a n l := by
      unfold groupUnits; rw [le_div_iff₀ hka, mul_comm]; exact hmem
    have h2 : Real.exp (-(Cw / T.γ n)) ^ Exps.r (T.γ n) ≤ groupUnits T S.a n l ^ Exps.r (T.γ n) :=
      Real.rpow_le_rpow (Real.exp_pos _).le h1 (by unfold Exps.r; positivity)
    refine le_trans ?_ h2
    rw [← Real.exp_mul, Exps.r]
    apply Real.exp_le_exp.2
    have : -(Cw / T.γ n) * (2 * T.γ n) = -(2 * Cw) := by field_simp
    rw [this]
    have := le_abs_self Cw
    linarith
  -- `P^r / a^r → 1`
  have hdiff := Sel.sel.momentum l
  have hquot : Tendsto (fun n => Sel.sel.P n l ^ Exps.r (T.γ n) /
      groupUnits T S.a n l ^ Exps.r (T.γ n)) (𝔘 : Filter ℕ) (𝓝 1) := by
    have hq : Tendsto (fun n => (Sel.sel.P n l ^ Exps.r (T.γ n) -
        groupUnits T S.a n l ^ Exps.r (T.γ n)) / groupUnits T S.a n l ^ Exps.r (T.γ n))
        (𝔘 : Filter ℕ) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hc := Real.exp_pos (-(2 * |Cw|))
      have := (Metric.tendsto_nhds.1 hdiff) (ε * Real.exp (-(2 * |Cw|))) (by positivity)
      filter_upwards [this, hlow] with n hn hlo
      rw [Real.dist_eq, sub_zero] at hn ⊢
      have hapos : 0 < groupUnits T S.a n l ^ Exps.r (T.γ n) := hc.trans_le hlo
      rw [abs_div, abs_of_pos hapos, div_lt_iff₀ hapos]
      calc _ < ε * Real.exp (-(2 * |Cw|)) := hn
        _ ≤ ε * groupUnits T S.a n l ^ Exps.r (T.γ n) := by gcongr
    have := hq.const_add 1
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [hlow] with n hlo
    have hapos : 0 < groupUnits T S.a n l ^ Exps.r (T.γ n) :=
      (Real.exp_pos _).trans_le hlo
    field_simp
    ring
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hquot
  rw [Real.log_one] at hlog
  have h2 := hlog.div_const 2
  rw [zero_div] at h2
  refine h2.congr fun n => ?_
  have hP := Sel.sel.P_pos n l
  have ha := ha_pos n
  simp only [Function.comp]
  rw [← Real.div_rpow hP.le ha.le, Real.log_rpow (div_pos hP ha), Exps.r]
  ring

/-- The protected set of a new site fits eventually: `k₊ R_l < e^{(θ-1-ν) log(k_b/k₊)}` for
`ν ≤ θ` (native seed radius `e^{-(1/2 - o(1))/γ}`). -/
theorem eventually_seed_fits {T : OptSeq j} {S : GroupStage T} {b : ℕ}
    (Sel : GroupSeeds T S b) (hbj : b < j)
    (hwin : ∃ Cw, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a b,
      T.k n i ∈ groupWindow (T.γ n) (T.k n S.a) Cw) {θ ν : ℝ} (hθν : ν ≤ θ)
    (l : Fin (b + 1 - S.a)) :
    ∀ᶠ n in (𝔘 : Filter ℕ), T.k n (b + 1) * seedR Sel n l <
      Real.exp ((θ - 1) * Real.log (T.k n b / T.k n (b + 1))) *
        Real.exp (-ν * Real.log (T.k n b / T.k n (b + 1))) := by
  have hl0 : (l : ℕ) + S.a < b + 1 := Nat.add_lt_of_lt_sub l.2
  have ha1 := S.one_le_a
  have hP := tendsto_gamma_log_P_div Sel hbj.le hwin l
  have hv := (Sel.sel.one_scale l).v_lim
  have hsum : Tendsto (fun n => -(T.γ n * Real.log (Sel.sel.P n l / groupUnits T S.a n l)) +
      Sel.sel.v n l) (𝔘 : Filter ℕ) (𝓝 0) := by
    have := hP.neg.add hv
    rw [neg_zero, zero_add] at this
    exact this
  filter_upwards [hsum.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
  have hγ := T.γ_pos n
  have hka := stepK_pos T (by omega) n ha1 (by omega)
  have hkl := stepK_pos T (by omega) n (show 1 ≤ S.a + l by omega) (show S.a + l ≤ j by omega)
  have hkb := stepK_pos T (by omega) n (show 1 ≤ b by omega) hbj.le
  have hkp := stepK_pos T (by omega) n (show 1 ≤ b + 1 by omega) hbj
  have hPp := Sel.sel.P_pos n l
  have hbl : T.k n b ≤ T.k n (S.a + l) := stepK_antitone T n (by omega) (by omega)
  have hbp : T.k n (b + 1) ≤ T.k n b := stepK_antitone T n (by omega) (by omega)
  set A := Real.log (T.k n S.a)
  set B := Real.log (T.k n (S.a + l))
  set Cb := Real.log (T.k n b)
  set D := Real.log (T.k n (b + 1))
  set Pl := Real.log (Sel.sel.P n l)
  have hBC : Cb ≤ B := Real.log_le_log hkb hbl
  have hCD : D ≤ Cb := Real.log_le_log hkp hbp
  have hn' : -(T.γ n * (Pl - (B - A))) + Sel.sel.v n l < 1 / 2 := by
    have e : Real.log (Sel.sel.P n l / groupUnits T S.a n l) = Pl - (B - A) := by
      unfold groupUnits
      rw [Real.log_div hPp.ne' (div_pos hkl hka).ne', Real.log_div hkl.ne' hka.ne']
    rw [e] at hn; exact hn
  have hlhs : T.k n (b + 1) * seedR Sel n l =
      Real.exp (D - 1 / (2 * T.γ n) + Sel.sel.v n l / T.γ n - Pl - A) := by
    have e : Real.exp (D - 1 / (2 * T.γ n) + Sel.sel.v n l / T.γ n - Pl - A) =
        T.k n (b + 1) * Real.exp (-(1 / (2 * T.γ n))) * Real.exp (Sel.sel.v n l / T.γ n) /
          Sel.sel.P n l / T.k n S.a := by
      rw [show D - 1 / (2 * T.γ n) + Sel.sel.v n l / T.γ n - Pl - A =
          D + -(1 / (2 * T.γ n)) + Sel.sel.v n l / T.γ n - Pl - A by ring,
        Real.exp_sub, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hkp,
        Real.exp_log hPp, Real.exp_log hka]
    rw [e]
    unfold seedR refRadius
    field_simp
  have hrhs : Real.exp ((θ - 1) * Real.log (T.k n b / T.k n (b + 1))) *
      Real.exp (-ν * Real.log (T.k n b / T.k n (b + 1))) =
      Real.exp ((θ - 1 - ν) * (Cb - D)) := by
    rw [← Real.exp_add, Real.log_div hkb.ne' hkp.ne']
    congr 1; ring
  rw [hlhs, hrhs, Real.exp_lt_exp]
  have hkey : (1 / 2 - Sel.sel.v n l + T.γ n * (Pl - (B - A))) / T.γ n > 0 :=
    div_pos (by linarith) hγ
  have hexp : (1 / 2 - Sel.sel.v n l + T.γ n * (Pl - (B - A))) / T.γ n =
      1 / (2 * T.γ n) - Sel.sel.v n l / T.γ n + (Pl - (B - A)) := by
    field_simp
  rw [hexp] at hkey
  have : 0 ≤ (θ - ν) * (Cb - D) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-! ### Prices across units -/

section Prices

lemma integrable_rescale_pow {γ : ℝ} {V : Plane → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    (hint : Integrable fun x => V x ^ Exps.p γ) {k : ℝ} (hk : k ≠ 0) (a : Plane) :
    Integrable fun x => rescale k a V x ^ Exps.p γ := by
  have h1 : Integrable fun x => V (a + k⁻¹ • x) ^ Exps.p γ :=
    (hint.comp_add_left a).comp_smul (inv_ne_zero hk)
  refine (h1.const_mul ((k⁻¹ ^ 2) ^ Exps.p γ)).congr (Eventually.of_forall fun x => ?_)
  simp only [rescale]
  rw [Real.mul_rpow (by positivity) (hV0 _)]

lemma rescale_nonneg' {V : Plane → ℝ} (hV0 : ∀ x, 0 ≤ V x) (k : ℝ) (a x : Plane) :
    0 ≤ rescale k a V x := mul_nonneg (by positivity) (hV0 _)

/-- The shared real price equals the extended price for integrable `V^p`. -/
lemma ePrice_eq_price {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    (hint : Integrable fun x => V x ^ Exps.p γ) (E : Set Plane) :
    Cut.ePrice (L1 γ) γ V E = ENNReal.ofReal (price γ V E) :=
  Cut.ePrice_L1_eq_price hγ hV0 hint.integrableOn

lemma integrable_pow_of_admissible {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : Admissible γ V) :
    Integrable fun x => V x ^ Exps.p γ :=
  integrable_rpow_p_of_memLp hγ hV.2.1 hV.2.2.1

/-- Prices of a rescaled potential: `𝒫(rescale k a V; S) = k^{-2γ} 𝒫(V; S')` when native
`X ∈ S` corresponds to physical `a + X/k ∈ S'`. -/
lemma ePrice_rescale {γ : ℝ} (hγ : 0 < γ) (L₁ : ℝ) (V : Plane → ℝ) {k : ℝ} (hk : 0 < k)
    (a : Plane) (S S' : Set Plane) (hS : MeasurableSet S) (hS' : MeasurableSet S')
    (hSS : ∀ X, X ∈ S ↔ a + k⁻¹ • X ∈ S') :
    Cut.ePrice L₁ γ (rescale k a V) S = ENNReal.ofReal (k ^ (-(2 * γ))) * Cut.ePrice L₁ γ V S' := by
  unfold Cut.ePrice
  have h := Cut.CutData.lintegral_rescale_indicator (V := V) hk a (show 0 < 1 + γ by linarith)
    Set.univ S S' MeasurableSet.univ hS hS' hSS
  have hl : ∫⁻ x in S, ENNReal.ofReal (rescale k a V x) ^ (1 + γ) =
      ∫⁻ X in S, ENNReal.ofReal (rescale k a (Set.univ.indicator V) X) ^ (1 + γ) := by
    simp [Set.indicator_univ]
  rw [hl, h, Set.univ_inter, Cut.units_factor hk]
  ring

lemma ePrice_mono_set {L₁ γ : ℝ} {V : Plane → ℝ} {E F : Set Plane} (h : E ⊆ F) :
    Cut.ePrice L₁ γ V E ≤ Cut.ePrice L₁ γ V F :=
  mul_le_mul' le_rfl (lintegral_mono_set h)

lemma ePrice_union_le {L₁ γ : ℝ} {V : Plane → ℝ} (E F : Set Plane) :
    Cut.ePrice L₁ γ V (E ∪ F) ≤ Cut.ePrice L₁ γ V E + Cut.ePrice L₁ γ V F := by
  unfold Cut.ePrice
  rw [← mul_add]
  exact mul_le_mul' le_rfl (lintegral_union_le _ _ _)

lemma ePrice_iUnion_le {L₁ γ : ℝ} {V : Plane → ℝ} {ι : Type*} [Fintype ι] (E : ι → Set Plane) :
    Cut.ePrice L₁ γ V (⋃ i, E i) ≤ ∑ i, Cut.ePrice L₁ γ V (E i) := by
  unfold Cut.ePrice
  rw [← Finset.mul_sum]
  refine mul_le_mul' le_rfl ?_
  calc ∫⁻ x in ⋃ i, E i, ENNReal.ofReal (V x) ^ (1 + γ)
      ≤ ∑' i, ∫⁻ x in E i, ENNReal.ofReal (V x) ^ (1 + γ) := lintegral_iUnion_le _ _
    _ = ∑ i, ∫⁻ x in E i, ENNReal.ofReal (V x) ^ (1 + γ) := tsum_fintype _

/-- Prices agree for potentials that agree on the set. -/
lemma ePrice_congr {L₁ γ : ℝ} {V W : Plane → ℝ} {E : Set Plane} (hE : MeasurableSet E)
    (h : ∀ x ∈ E, V x = W x) : Cut.ePrice L₁ γ V E = Cut.ePrice L₁ γ W E := by
  unfold Cut.ePrice
  congr 1
  exact setLIntegral_congr_fun hE fun x hx => by rw [h x hx]

end Prices

/-! ### The unselected price of the stage exterior -/

section Unselected

variable {T : OptSeq j} {S : GroupStage T} {b : ℕ}

lemma V_admissible (T : OptSeq j) (n : ℕ) : Admissible (T.γ n) (T.V n) := (T.opt n).admissible

lemma indicator_pow_integrable (T : OptSeq j) (n : ℕ) (Ω : Set Plane) (hΩ : MeasurableSet Ω) :
    Integrable fun x => Ω.indicator (T.V n) x ^ Exps.p (T.γ n) := by
  have h := (integrable_pow_of_admissible (T.γ_pos n) (V_admissible T n)).indicator hΩ
  refine h.congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Ω
  · simp [Set.indicator_of_mem hx]
  · simp only [Set.indicator_of_notMem hx]
    rw [Real.zero_rpow (by unfold Exps.p; linarith [T.γ_pos n])]

lemma indicator_nonneg' (T : OptSeq j) (n : ℕ) (Ω : Set Plane) (x : Plane) :
    0 ≤ Ω.indicator (T.V n) x := by
  unfold Set.indicator; split_ifs
  · exact (V_admissible T n).2.1 x
  · exact le_rfl

/-- The exterior points not protected as new seeds are unselected or outside the one-scale
radius of their cell. -/
lemma diff_newProt_subset (Sel : GroupSeeds T S b) (n : ℕ) :
    S.Ω n \ ⋃ l, newProt Sel n l ⊆
      (S.Ω n ∩ {x | T.k n S.a • x ∈ (⋃ l, Sel.sel.E n l)ᶜ}) ∪
        ⋃ l, (S.Ω n ∩ {x | T.k n S.a • x ∈ Sel.sel.E n l ∧ seedR Sel n l < ‖x - seedX Sel n l‖}) := by
  rintro x ⟨hxΩ, hx⟩
  by_cases hE : T.k n S.a • x ∈ ⋃ l, Sel.sel.E n l
  · obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hE
    right
    refine Set.mem_iUnion.2 ⟨l, hxΩ, hl, ?_⟩
    by_contra hR
    push Not at hR
    exact hx (Set.mem_iUnion.2 ⟨l, hl, hR⟩)
  · left; exact ⟨hxΩ, hE⟩

lemma ofReal_rpow_mul_rpow_neg {k t : ℝ} (hk : 0 < k) :
    ENNReal.ofReal (k ^ t) * ENNReal.ofReal (k ^ (-t)) = 1 := by
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hk, add_neg_cancel, Real.rpow_zero,
    ENNReal.ofReal_one]

/-- Physical price of a part of the exterior in terms of the exterior potential in units `k`. -/
lemma ePrice_le_units {γ : ℝ} (hγ : 0 < γ) (L₁ : ℝ) {V : Plane → ℝ} {Ω S : Set Plane}
    (hΩ : MeasurableSet Ω) (hS : MeasurableSet S) {k : ℝ} (hk : 0 < k) :
    Cut.ePrice L₁ γ V (Ω ∩ {x | k • x ∈ S}) ≤
      ENNReal.ofReal (k ^ (2 * γ)) * Cut.ePrice L₁ γ (rescale k 0 (Ω.indicator V)) S := by
  have hS' : MeasurableSet {x : Plane | k • x ∈ S} := hS.preimage (measurable_const_smul k)
  rw [ePrice_rescale hγ L₁ _ hk 0 S {x | k • x ∈ S} hS hS' (fun X => by
    simp only [Set.mem_ofPred_eq, zero_add, smul_inv_smul₀ hk.ne']), ← mul_assoc,
    ofReal_rpow_mul_rpow_neg hk, one_mul]
  rw [ePrice_congr (hΩ.inter hS') (W := Ω.indicator V) (fun x hx => by
    rw [Set.indicator_of_mem hx.1])]
  exact ePrice_mono_set Set.inter_subset_right

/-- The part of a selected cell beyond native radius `R₀` costs at most `P^{2γ}` times the price
of its rescaled cell outside the native ball of radius `R₀`. -/
lemma ePrice_cell_out_le {γ : ℝ} (hγ : 0 < γ) (L₁ : ℝ) {Y : Plane → ℝ} {E : Set Plane}
    (hE : MeasurableSet E) {P R₀ : ℝ} (hP : 0 < P) (x₀ : Plane) :
    Cut.ePrice L₁ γ Y (E ∩ {y | R₀ < P * ‖y - x₀‖}) ≤
      ENNReal.ofReal (P ^ (2 * γ)) *
        Cut.ePrice L₁ γ (rescale P x₀ (E.indicator Y)) {X | R₀ < ‖X‖} := by
  have hS : MeasurableSet {X : Plane | R₀ < ‖X‖} := measurableSet_lt measurable_const measurable_norm
  have hS' : MeasurableSet {y : Plane | R₀ < P * ‖y - x₀‖} :=
    measurableSet_lt measurable_const ((measurable_id.sub measurable_const).norm.const_mul _)
  rw [ePrice_rescale hγ L₁ _ hP x₀ _ {y | R₀ < P * ‖y - x₀‖} hS hS' (fun X => by
    simp only [Set.mem_ofPred_eq]
    rw [← dist_eq_norm, ← Cut.norm_native hP]), ← mul_assoc,
    ofReal_rpow_mul_rpow_neg hP, one_mul]
  rw [ePrice_congr (hE.inter hS') (W := E.indicator Y) (fun x hx => by
    rw [Set.indicator_of_mem hx.1])]
  exact ePrice_mono_set Set.inter_subset_right

lemma integrable_indicator_pow {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ}
    (hint : Integrable fun x => V x ^ Exps.p γ) {E : Set Plane} (hE : MeasurableSet E) :
    Integrable fun x => E.indicator V x ^ Exps.p γ := by
  refine (hint.indicator hE).congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ E
  · simp [Set.indicator_of_mem hx]
  · simp only [Set.indicator_of_notMem hx]
    rw [Real.zero_rpow (by unfold Exps.p; linarith)]

lemma indicator_nonneg'' {V : Plane → ℝ} (hV0 : ∀ x, 0 ≤ V x) (E : Set Plane) (x : Plane) :
    0 ≤ E.indicator V x := by
  unfold Set.indicator; split_ifs
  · exact hV0 x
  · exact le_rfl

/-- The outer part of a selected cell, in physical and in `k_a` coordinates. -/
lemma cell_out_set_eq (Sel : GroupSeeds T S b) (n : ℕ) (l : Fin (b + 1 - S.a))
    (hka : 0 < T.k n S.a) :
    S.Ω n ∩ {x | T.k n S.a • x ∈ Sel.sel.E n l ∧ seedR Sel n l < ‖x - seedX Sel n l‖} =
      S.Ω n ∩ {x | T.k n S.a • x ∈ Sel.sel.E n l ∩
        {y | refRadius (T.γ n) * Real.exp (Sel.sel.v n l / T.γ n) <
          Sel.sel.P n l * ‖y - Sel.sel.x n l‖}} := by
  have hP := Sel.sel.P_pos n l
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  have e : ‖T.k n S.a • x - Sel.sel.x n l‖ = T.k n S.a * ‖x - seedX Sel n l‖ := by
    unfold seedX
    rw [← norm_smul_of_nonneg hka.le, smul_sub, smul_inv_smul₀ hka.ne']
  rw [e]
  have key : seedR Sel n l < ‖x - seedX Sel n l‖ ↔
      refRadius (T.γ n) * Real.exp (Sel.sel.v n l / T.γ n) <
        Sel.sel.P n l * (T.k n S.a * ‖x - seedX Sel n l‖) := by
    unfold seedR
    rw [div_lt_iff₀ (mul_pos hP hka), mul_comm (Sel.sel.P n l) (T.k n S.a * _)]
    constructor <;> intro h <;> linarith [mul_comm (‖x - seedX Sel n l‖) (Sel.sel.P n l * T.k n S.a)]
  rw [key]

/-- **The unselected price of the stage exterior**, bounded by the unused price of the selection
and the prices of the selected cells outside their annuli, all in units of `k_a`. -/
theorem ePrice_unselected_le (Sel : GroupSeeds T S b) (n : ℕ) :
    Cut.ePrice (L1 (T.γ n)) (T.γ n) (T.V n) (S.Ω n \ ⋃ l, newProt Sel n l) ≤
      ENNReal.ofReal (T.k n S.a ^ (2 * T.γ n)) *
        (ENNReal.ofReal (price (T.γ n) (stageExterior T S n) (⋃ l, Sel.sel.E n l)ᶜ) +
          ∑ l, ENNReal.ofReal (Sel.sel.P n l ^ (2 * T.γ n)) *
            ENNReal.ofReal (price (T.γ n) (rescale (Sel.sel.P n l) (Sel.sel.x n l)
              ((Sel.sel.E n l).indicator (stageExterior T S n)))
              (cellAnnulus (T.γ n) (Sel.sel.v n l) 0)ᶜ)) := by
  have hγ := T.γ_pos n
  have hj1 : 1 ≤ j := le_trans S.one_le_a S.a_le_j
  have hka := stepK_pos T hj1 n S.one_le_a S.a_le_j
  have hΩ := S.Ω_meas n
  have hY0 : ∀ x, 0 ≤ stageExterior T S n x := rescale_nonneg' (indicator_nonneg' T n _) _ _
  have hYint : Integrable fun x => stageExterior T S n x ^ Exps.p (T.γ n) :=
    integrable_rescale_pow (indicator_nonneg' T n _) (indicator_pow_integrable T n _ hΩ)
      hka.ne' 0
  have hEm : ∀ l, MeasurableSet (Sel.sel.E n l) := Sel.sel.measurable n
  have hU : MeasurableSet (⋃ l, Sel.sel.E n l)ᶜ := (MeasurableSet.iUnion hEm).compl
  have h1 : Cut.ePrice (L1 (T.γ n)) (T.γ n) (T.V n)
      (S.Ω n ∩ {x | T.k n S.a • x ∈ (⋃ l, Sel.sel.E n l)ᶜ}) ≤
      ENNReal.ofReal (T.k n S.a ^ (2 * T.γ n)) *
        ENNReal.ofReal (price (T.γ n) (stageExterior T S n) (⋃ l, Sel.sel.E n l)ᶜ) := by
    have h := ePrice_le_units hγ (L1 (T.γ n)) hΩ hU hka (V := T.V n)
    rw [show rescale (T.k n S.a) 0 ((S.Ω n).indicator (T.V n)) = stageExterior T S n from rfl,
      ePrice_eq_price hγ hY0 hYint] at h
    exact h
  have h2 : ∀ l, Cut.ePrice (L1 (T.γ n)) (T.γ n) (T.V n)
      (S.Ω n ∩ {x | T.k n S.a • x ∈ Sel.sel.E n l ∧ seedR Sel n l < ‖x - seedX Sel n l‖}) ≤
      ENNReal.ofReal (T.k n S.a ^ (2 * T.γ n)) *
        (ENNReal.ofReal (Sel.sel.P n l ^ (2 * T.γ n)) *
          ENNReal.ofReal (price (T.γ n) (rescale (Sel.sel.P n l) (Sel.sel.x n l)
            ((Sel.sel.E n l).indicator (stageExterior T S n)))
            (cellAnnulus (T.γ n) (Sel.sel.v n l) 0)ᶜ)) := by
    intro l
    have hP := Sel.sel.P_pos n l
    have hS₁ : MeasurableSet (Sel.sel.E n l ∩
        {y | refRadius (T.γ n) * Real.exp (Sel.sel.v n l / T.γ n) <
          Sel.sel.P n l * ‖y - Sel.sel.x n l‖}) := (hEm l).inter
      (measurableSet_lt measurable_const ((measurable_id.sub measurable_const).norm.const_mul _))
    rw [cell_out_set_eq Sel n l hka]
    have hA := ePrice_le_units hγ (L1 (T.γ n)) hΩ hS₁ hka (V := T.V n)
    rw [show rescale (T.k n S.a) 0 ((S.Ω n).indicator (T.V n)) = stageExterior T S n from rfl] at hA
    refine hA.trans (mul_le_mul' le_rfl ?_)
    refine (ePrice_cell_out_le hγ _ (hEm l) hP (Sel.sel.x n l)).trans (mul_le_mul' le_rfl ?_)
    have hsub : {X : Plane | refRadius (T.γ n) * Real.exp (Sel.sel.v n l / T.γ n) < ‖X‖} ⊆
        (cellAnnulus (T.γ n) (Sel.sel.v n l) 0)ᶜ := by
      intro X hX hAn
      have := hAn.2
      simp only [sub_zero] at this
      exact absurd hX (not_lt.2 this)
    refine (ePrice_mono_set hsub).trans_eq ?_
    have hc0 : ∀ x, 0 ≤ rescale (Sel.sel.P n l) (Sel.sel.x n l)
        ((Sel.sel.E n l).indicator (stageExterior T S n)) x :=
      rescale_nonneg' (indicator_nonneg'' hY0 _) _ _
    exact ePrice_eq_price hγ hc0 (integrable_rescale_pow (indicator_nonneg'' hY0 _)
      (integrable_indicator_pow hγ hYint (hEm l)) hP.ne' _) _
  have hA := ePrice_mono_set (L₁ := L1 (T.γ n)) (γ := T.γ n) (V := T.V n)
    (diff_newProt_subset Sel n)
  have hB := ePrice_union_le (L₁ := L1 (T.γ n)) (γ := T.γ n) (V := T.V n)
    (S.Ω n ∩ {x | T.k n S.a • x ∈ (⋃ l, Sel.sel.E n l)ᶜ})
    (⋃ l, (S.Ω n ∩ {x | T.k n S.a • x ∈ Sel.sel.E n l ∧ seedR Sel n l < ‖x - seedX Sel n l‖}))
  have hC := ePrice_iUnion_le (L₁ := L1 (T.γ n)) (γ := T.γ n) (V := T.V n)
    (fun l => S.Ω n ∩ {x | T.k n S.a • x ∈ Sel.sel.E n l ∧ seedR Sel n l < ‖x - seedX Sel n l‖})
  refine hA.trans (hB.trans ?_)
  rw [mul_add, Finset.mul_sum]
  exact add_le_add h1 (hC.trans (Finset.sum_le_sum fun l _ => h2 l))
lemma price_nonneg' (γ : ℝ) {V : Plane → ℝ} (hV0 : ∀ x, 0 ≤ V x) (E : Set Plane) :
    0 ≤ price γ V E := by
  unfold price potInt
  exact mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hV0 x) _)

/-- The small-addition sequence of the transition: `(k_a/k_b)^{2γ}` times the unused price and
the cell prices outside the annuli, in units of `k_a`. -/
def smallEps (Sel : GroupSeeds T S b) (n : ℕ) : ℝ :=
  (T.k n S.a / T.k n b) ^ (2 * T.γ n) *
    (price (T.γ n) (stageExterior T S n) (⋃ l, Sel.sel.E n l)ᶜ +
      ∑ l, Sel.sel.P n l ^ (2 * T.γ n) *
        price (T.γ n) (rescale (Sel.sel.P n l) (Sel.sel.x n l)
          ((Sel.sel.E n l).indicator (stageExterior T S n))) (cellAnnulus (T.γ n) (Sel.sel.v n l) 0)ᶜ)

lemma stageExterior_nonneg (n : ℕ) (x : Plane) : 0 ≤ stageExterior T S n x :=
  rescale_nonneg' (indicator_nonneg' T n _) _ _ x

lemma smallEps_nonneg (Sel : GroupSeeds T S b) (n : ℕ) : 0 ≤ smallEps Sel n := by
  unfold smallEps
  refine mul_nonneg (Real.rpow_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) _)
    (add_nonneg (price_nonneg' _ (stageExterior_nonneg n) _) (Finset.sum_nonneg fun l _ =>
      mul_nonneg (Real.rpow_nonneg (Sel.sel.P_pos n l).le _)
        (price_nonneg' _ (rescale_nonneg' (indicator_nonneg'' (stageExterior_nonneg n) _) _ _) _)))

/-- **(smalladd) for the next cut**: the price of the unprotected exterior in units of `k₊` is at
most `e^{2γ log(k_b/k₊)} ε_n`. -/
theorem ePrice_unprotected_units (Sel : GroupSeeds T S b) (hbj : b < j) (hab : S.a ≤ b)
    (n : ℕ) :
    Cut.ePrice (L1 (T.γ n)) (T.γ n) (rescale (T.k n (b + 1)) 0 (T.V n))
        (T.k n (b + 1) • (S.Ω n \ ⋃ l, newProt Sel n l)) ≤
      ENNReal.ofReal (Real.exp (2 * T.γ n * Real.log (T.k n b / T.k n (b + 1))) *
        smallEps Sel n) := by
  have hγ := T.γ_pos n
  have hj1 : 1 ≤ j := by omega
  have ha1 := S.one_le_a
  have hka := stepK_pos T hj1 n ha1 S.a_le_j
  have hkb := stepK_pos T hj1 n (show 1 ≤ b by omega) hbj.le
  have hkp := stepK_pos T hj1 n (show 1 ≤ b + 1 by omega) hbj
  have hmeas : MeasurableSet (S.Ω n \ ⋃ l, newProt Sel n l) :=
    (S.Ω_meas n).diff (MeasurableSet.iUnion fun l => measurableSet_newProt Sel n l)
  rw [Cut.ePrice_units hkp hγ _ _ _ hmeas]
  refine (mul_le_mul' le_rfl (ePrice_unselected_le Sel n)).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hsum : ENNReal.ofReal (price (T.γ n) (stageExterior T S n) (⋃ l, Sel.sel.E n l)ᶜ) +
      ∑ l, ENNReal.ofReal (Sel.sel.P n l ^ (2 * T.γ n)) *
        ENNReal.ofReal (price (T.γ n) (rescale (Sel.sel.P n l) (Sel.sel.x n l)
          ((Sel.sel.E n l).indicator (stageExterior T S n))) (cellAnnulus (T.γ n) (Sel.sel.v n l) 0)ᶜ) =
      ENNReal.ofReal (price (T.γ n) (stageExterior T S n) (⋃ l, Sel.sel.E n l)ᶜ +
        ∑ l, Sel.sel.P n l ^ (2 * T.γ n) *
          price (T.γ n) (rescale (Sel.sel.P n l) (Sel.sel.x n l)
            ((Sel.sel.E n l).indicator (stageExterior T S n))) (cellAnnulus (T.γ n) (Sel.sel.v n l) 0)ᶜ) := by
    rw [ENNReal.ofReal_add (price_nonneg' _ (stageExterior_nonneg n) _) (Finset.sum_nonneg fun l _ =>
      mul_nonneg (Real.rpow_nonneg (Sel.sel.P_pos n l).le _)
        (price_nonneg' _ (rescale_nonneg' (indicator_nonneg'' (stageExterior_nonneg n) _) _ _) _)),
      ENNReal.ofReal_sum_of_nonneg (fun l _ => mul_nonneg (Real.rpow_nonneg (Sel.sel.P_pos n l).le _)
        (price_nonneg' _ (rescale_nonneg' (indicator_nonneg'' (stageExterior_nonneg n) _) _ _) _))]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (Sel.sel.P_pos n l).le _)]
  rw [hsum, ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  unfold smallEps
  have e1 : Real.exp (2 * T.γ n * Real.log (T.k n b / T.k n (b + 1))) =
      (T.k n b / T.k n (b + 1)) ^ (2 * T.γ n) := by
    rw [Real.rpow_def_of_pos (div_pos hkb hkp)]; ring_nf
  rw [e1, Real.div_rpow hka.le hkb.le, Real.div_rpow hkb.le hkp.le, Real.rpow_neg hkp.le]
  have : (T.k n b) ^ (2 * T.γ n) ≠ 0 := (Real.rpow_pos_of_pos hkb _).ne'
  field_simp

/-- The small-addition sequence tends to zero. -/
theorem tendsto_smallEps (Sel : GroupSeeds T S b) (hbj : b < j) (hab : S.a ≤ b)
    (hwin : ∃ Cw, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a b,
      T.k n i ∈ groupWindow (T.γ n) (T.k n S.a) Cw) :
    Tendsto (smallEps Sel) (𝔘 : Filter ℕ) (𝓝 0) := by
  obtain ⟨Cw, hCw⟩ := hwin
  have hj1 : 1 ≤ j := by omega
  have ha1 := S.one_le_a
  set pu := fun n => price (T.γ n) (stageExterior T S n) (⋃ l, Sel.sel.E n l)ᶜ
  set po := fun n (l : Fin (b + 1 - S.a)) => price (T.γ n) (rescale (Sel.sel.P n l) (Sel.sel.x n l)
    ((Sel.sel.E n l).indicator (stageExterior T S n))) (cellAnnulus (T.γ n) (Sel.sel.v n l) 0)ᶜ
  have hpu : Tendsto pu (𝔘 : Filter ℕ) (𝓝 0) := Sel.sel.price_unused
  have hpo : ∀ l, Tendsto (fun n => po n l) (𝔘 : Filter ℕ) (𝓝 0) := fun l =>
    (Sel.sel.one_scale l).price_out
  -- bound on `P^{2γ}`
  have hP2 : ∀ l, ∀ᶠ n in (𝔘 : Filter ℕ), Sel.sel.P n l ^ (2 * T.γ n) ≤ 2 := by
    intro l
    have hl0 : (l : ℕ) + S.a < b + 1 := Nat.add_lt_of_lt_sub l.2
    filter_upwards [(Sel.sel.momentum l).eventually (gt_mem_nhds one_pos)] with n hn
    have ha : groupUnits T S.a n l ^ Exps.r (T.γ n) ≤ 1 := by
      apply Real.rpow_le_one (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      · exact (div_le_one (stepK_pos T hj1 n ha1 S.a_le_j)).2 (stepK_antitone T n ha1 (by omega))
      · unfold Exps.r; linarith [T.γ_pos n]
    have : Sel.sel.P n l ^ Exps.r (T.γ n) < 1 + 1 := by linarith
    unfold Exps.r at this; linarith
  -- bound on `(k_a/k_b)^{2γ}`
  have hK : ∀ᶠ n in (𝔘 : Filter ℕ), (T.k n S.a / T.k n b) ^ (2 * T.γ n) ≤ Real.exp (2 * |Cw|) := by
    filter_upwards [hCw] with n hn
    have hγ := T.γ_pos n
    have hka := stepK_pos T hj1 n ha1 S.a_le_j
    have hkb := stepK_pos T hj1 n (show 1 ≤ b by omega) hbj.le
    have hmem := (hn b (Finset.mem_Icc.2 ⟨hab, le_rfl⟩)).1
    have h1 : T.k n S.a / T.k n b ≤ Real.exp (Cw / T.γ n) := by
      rw [div_le_iff₀ hkb]
      have := mul_le_mul_of_nonneg_left hmem (Real.exp_pos (Cw / T.γ n)).le
      rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, mul_one] at this
      linarith
    calc (T.k n S.a / T.k n b) ^ (2 * T.γ n) ≤ Real.exp (Cw / T.γ n) ^ (2 * T.γ n) :=
          Real.rpow_le_rpow (div_nonneg hka.le hkb.le) h1 (by positivity)
      _ = Real.exp (2 * Cw) := by rw [← Real.exp_mul]; congr 1; field_simp
      _ ≤ Real.exp (2 * |Cw|) := Real.exp_le_exp.2 (by linarith [le_abs_self Cw])
  -- squeeze
  have hbound : Tendsto (fun n => Real.exp (2 * |Cw|) * (|pu n| + ∑ l, 2 * |po n l|))
      (𝔘 : Filter ℕ) (𝓝 0) := by
    have h1 : Tendsto (fun n => |pu n| + ∑ l, 2 * |po n l|) (𝔘 : Filter ℕ) (𝓝 0) := by
      have := hpu.abs.add (tendsto_finsetSum Finset.univ fun l _ => (hpo l).abs.const_mul 2)
      simpa using this
    simpa using h1.const_mul (Real.exp (2 * |Cw|))
  refine squeeze_zero' (Eventually.of_forall fun n => smallEps_nonneg Sel n) ?_ hbound
  filter_upwards [hK, Filter.eventually_all.2 hP2] with n hKn hPn
  unfold smallEps
  have hpu0 : 0 ≤ pu n := price_nonneg' _ (stageExterior_nonneg n) _
  have hpo0 : ∀ l, 0 ≤ po n l := fun l =>
    price_nonneg' _ (rescale_nonneg' (indicator_nonneg'' (stageExterior_nonneg n) _) _ _) _
  have hin : pu n + ∑ l, Sel.sel.P n l ^ (2 * T.γ n) * po n l ≤ |pu n| + ∑ l, 2 * |po n l| := by
    rw [abs_of_nonneg hpu0]
    refine add_le_add le_rfl (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_of_nonneg (hpo0 l)]
    exact mul_le_mul_of_nonneg_right (hPn l) (hpo0 l)
  have hnn : 0 ≤ pu n + ∑ l, Sel.sel.P n l ^ (2 * T.γ n) * po n l :=
    add_nonneg hpu0 (Finset.sum_nonneg fun l _ =>
      mul_nonneg (Real.rpow_nonneg (Sel.sel.P_pos n l).le _) (hpo0 l))
  exact mul_le_mul hKn hin hnn (Real.exp_pos _).le

end Unselected

/-! ### (farprice) for the next cut from (deepfar) -/

section Farprice

variable {T : OptSeq j} {S : GroupStage T} {b : ℕ}

/-- The cut data of the transition at index `n`, in units of `k_{b+1}`. -/
def transData (Sel : GroupSeeds T S b) (n : ℕ) : Cut.CutData (S.npole + (b + 1 - S.a)) :=
  Cut.unitsData (T.k n (b + 1)) (stepX Sel n) (stepS Sel n) (Real.log (T.k n b / T.k n (b + 1)))
    (T.V n) (stepK Sel n) (T.γ n) (L1 (T.γ n))

lemma stepS_pos (Sel : GroupSeeds T S b) (hbj : b < j) (hab : S.a ≤ b) (n : ℕ)
    (l : Fin (S.npole + (b + 1 - S.a))) : 0 < stepS Sel n l := by
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · simp only [stepS, Fin.append_left]; exact S.s_pos n l
  · simp only [stepS, Fin.append_right]
    exact stepK_pos T (by have := S.one_le_a; omega) n (by have := S.one_le_a; omega) hbj.le

/-- The tail of the moment sum is at most `j` times `k₊^{2γ}`. -/
lemma tail_moment_le (T : OptSeq j) {b : ℕ} (hbj : b < j) (n : ℕ) :
    (∑ i ∈ Finset.Icc (b + 1) j, T.k n i ^ Exps.r (T.γ n)) * T.k n (b + 1) ^ (-(2 * T.γ n)) ≤ j := by
  have hkp := stepK_pos T (by omega) n (show 1 ≤ b + 1 by omega) hbj
  have hγ := T.γ_pos n
  have hle : ∀ i ∈ Finset.Icc (b + 1) j, T.k n i ^ Exps.r (T.γ n) ≤ T.k n (b + 1) ^ (2 * T.γ n) := by
    intro i hi
    have hi' := Finset.mem_Icc.1 hi
    exact Real.rpow_le_rpow (Real.sqrt_nonneg _) (stepK_antitone T n (by omega) hi'.1)
      (by unfold Exps.r; positivity)
  have hsum := Finset.sum_le_card_nsmul _ _ _ hle
  rw [Nat.card_Icc, nsmul_eq_mul] at hsum
  have hcard : ((j + 1 - (b + 1) : ℕ) : ℝ) ≤ j := by exact_mod_cast (by omega : j + 1 - (b + 1) ≤ j)
  have hpos : 0 < T.k n (b + 1) ^ (-(2 * T.γ n)) := Real.rpow_pos_of_pos hkp _
  calc (∑ i ∈ Finset.Icc (b + 1) j, T.k n i ^ Exps.r (T.γ n)) * T.k n (b + 1) ^ (-(2 * T.γ n))
      ≤ (((j + 1 - (b + 1) : ℕ) : ℝ) * T.k n (b + 1) ^ (2 * T.γ n)) *
          T.k n (b + 1) ^ (-(2 * T.γ n)) := mul_le_mul_of_nonneg_right hsum hpos.le
    _ = ((j + 1 - (b + 1) : ℕ) : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hkp, add_neg_cancel, Real.rpow_zero, mul_one]
    _ ≤ j := hcard

/-- **(farprice) for the transition data**, with `C₁ = j` and `C₂` from (deepfar). -/
theorem farprice_transition (Sel : GroupSeeds T S b) (hbj : b < j) (hab : S.a ≤ b)
    (F : GroupFields S b Sel) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ᶠ n in (𝔘 : Filter ℕ),
      ∀ E, MeasurableSet E → Disjoint E (transData Sel n).Kall → ∀ y₀, (T.γ n)⁻¹ ^ 2 ≤ y₀ →
        (∀ y ∈ E, ∀ i, y₀ ≤ Cut.natDist (transData Sel n).x (transData Sel n).T i y) →
        (transData Sel n).price E ≤ ENNReal.ofReal ((j : ℝ) + C₂ *
          Real.exp (2 * (transData Sel n).γ * (transData Sel n).Tm - y₀ / 8)) := by
  obtain ⟨C, hC⟩ := F.deepfar hbj
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [hC, compl_subset_stepK Sel] with n hn hcov
  intro E hE hEK y₀ hy₀ hnat
  have hγ := T.γ_pos n
  have hj1 : 1 ≤ j := by omega
  have hkp := stepK_pos T hj1 n (show 1 ≤ b + 1 by omega) hbj
  have hkb := stepK_pos T hj1 n (show 1 ≤ b by have := S.one_le_a; omega) hbj.le
  have hL : L1 (T.γ n) ≤ (L j (T.γ n)).toReal := L1_le_L hγ hj1
  have hdeep : ∀ E : Set Plane, MeasurableSet E → E ⊆ S.Ω n → ∀ y, (T.γ n)⁻¹ ^ 2 ≤ y →
      (∀ x ∈ E, ∀ l, y ≤ stepS Sel n l * dist x (stepX Sel n l)) →
      ENNReal.ofReal (L j (T.γ n)).toReal * ∫⁻ x in E, ENNReal.ofReal (T.V n x) ^ (1 + T.γ n) ≤
        ENNReal.ofReal ((∑ i ∈ Finset.Icc (b + 1) j, T.k n i ^ Exps.r (T.γ n)) +
          max C 0 * T.k n b ^ (2 * T.γ n) * Real.exp (-(y / 8))) := by
    intro E' hE' hE'Ω y hy hall
    have hsub : E' ⊆ deepSet S b Sel n y := by
      intro x hx
      refine ⟨hE'Ω hx, fun l => ?_, fun l => ?_⟩
      · have := hall x hx (Fin.castAdd _ l)
        simpa [stepS, stepX, dist_eq_norm] using this
      · have := hall x hx (Fin.natAdd _ l)
        simpa [stepS, stepX, dist_eq_norm, seedX, GroupSeeds.X] using this
    refine (hn y hy E' hE' hsub).trans (ENNReal.ofReal_le_ofReal ?_)
    have : C * T.k n b ^ Exps.r (T.γ n) * Real.exp (-(y / 8)) ≤
        max C 0 * T.k n b ^ (2 * T.γ n) * Real.exp (-(y / 8)) := by
      unfold Exps.r
      have := le_max_left C 0
      have h2 : 0 ≤ T.k n b ^ (2 * T.γ n) * Real.exp (-(y / 8)) := by positivity
      nlinarith
    linarith
  have h := Cut.farprice_of_deep hkp (stepS_pos Sel hbj hab n) hcov hγ hL hkb hdeep E hE hEK y₀
    hy₀ hnat
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have := tail_moment_le T hbj n
  simp only [transData, Cut.unitsData]
  exact add_le_add_left this _

end Farprice

/-! ### The hypotheses of Prop. `cut` for the transition -/

section TransHyp

variable {T : OptSeq j} {S : GroupStage T} {b : ℕ}

/-- Old poles: eventually `log(s_l/k_a) ≥ 0` and `e^{δ₀ log(s_l/k_a)} ≥ 3`. -/
lemma eventually_old_log (S : GroupStage T) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (l : Fin S.npole) :
    ∀ᶠ n in (𝔘 : Filter ℕ), 0 ≤ Real.log (S.s n l / T.k n S.a) ∧
      3 ≤ Real.exp (δ₀ * Real.log (S.s n l / T.k n S.a)) := by
  have hM : 0 ≤ Real.log 3 / δ₀ := div_nonneg (Real.log_nonneg (by norm_num)) hδ₀.le
  filter_upwards [(S.deep l).eventually_ge_atTop (Real.log 3 / δ₀), eventually_γ_le_one T]
    with n hn hγ1
  have hγ := T.γ_pos n
  set L := Real.log (S.s n l / T.k n S.a)
  have hL0 : 0 ≤ L := by
    by_contra h; push Not at h
    have : T.γ n * L < 0 := mul_neg_of_pos_of_neg hγ h
    linarith
  refine ⟨hL0, ?_⟩
  have hL : Real.log 3 / δ₀ ≤ L := hn.trans (by nlinarith)
  rw [div_le_iff₀ hδ₀] at hL
  calc (3 : ℝ) = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
    _ ≤ Real.exp (δ₀ * L) := Real.exp_le_exp.2 (by linarith)

/-- Points outside the protected sets lie in the unprotected exterior (once the protected sets
cover the old cut). -/
lemma notMem_Kall_subset (Sel : GroupSeeds T S b) (n : ℕ) (hk : 0 < T.k n (b + 1))
    (hcov : (S.Ω n)ᶜ ⊆ ⋃ l, stepK Sel n l) :
    ((transData Sel n).Kall)ᶜ ⊆ T.k n (b + 1) • (S.Ω n \ ⋃ l, newProt Sel n l) := by
  intro y hy
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hk.ne']
  set x := (T.k n (b + 1))⁻¹ • y
  have hyx : y = T.k n (b + 1) • x := by simp [x, smul_inv_smul₀ hk.ne']
  have hK : ∀ i, x ∉ stepK Sel n i := by
    intro i hi
    apply hy
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    rw [hyx]
    exact Set.smul_mem_smul_set hi
  refine ⟨?_, ?_⟩
  · by_contra hxΩ
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hxΩ)
    exact hK i hi
  · intro hx
    obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hx
    apply hK (Fin.natAdd _ l)
    simp only [stepK, Fin.append_right]
    exact hl

lemma oldProt_subset (S : GroupStage T) (n : ℕ) (l : Fin S.npole) :
    oldProt S n l ⊆ closedBall (S.X n l)
      (2 * Real.exp (stageθ S * Real.log (S.s n l / T.k n S.a)) / S.s n l) :=
  Set.inter_subset_right

lemma newProt_subset (Sel : GroupSeeds T S b) (n : ℕ) (l : Fin (b + 1 - S.a)) :
    newProt Sel n l ⊆ closedBall (seedX Sel n l) (seedR Sel n l) := fun x hx =>
  mem_closedBall.2 (by rw [dist_eq_norm]; exact hx.2)

/-- **The hypotheses of Prop. `cut` for the transition** at group start `a = S.a` and next
momentum `k_{b+1}`, with the band interval of index `a`, `σ = 1/(64 j (m+1)²)` and
`ν = 1/(32 j)`, given the group seeds, (deepfar), no inner zero gap, and a depth `γ log(k_b/k_{b+1}) ≥ c`. -/
theorem transition_cutSeqHyp (hj : 2 ≤ j) {T : OptSeq j} (S : GroupStage T) {b : ℕ}
    (hab : S.a ≤ b) (hbj : b < j) (Sel : GroupSeeds T S b) (F : GroupFields S b Sel)
    (hwin : ∃ Cw, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a b,
      T.k n i ∈ groupWindow (T.γ n) (T.k n S.a) Cw)
    (hgap : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), c ≤ T.γ n * Real.log (T.k n b / T.k n (b + 1))) :
    ∃ θ, 1 / 8 + (2 * (S.a : ℝ) - 1) / (16 * j) ≤ θ ∧ θ ≤ 1 / 8 + 2 * (S.a : ℝ) / (16 * j) ∧
      ∃ c c₁ C₂ : ℝ, Cut.CutSeqHyp (𝔘 : Filter ℕ) (transData Sel) θ
        (1 / (64 * j * ((S.npole + (b + 1 - S.a) : ℕ) + 1 : ℝ) ^ 2)) (1 / (32 * j)) c c₁ j C₂
        (smallEps Sel) := by
  set m' := S.npole + (b + 1 - S.a)
  set σ₀ : ℝ := 1 / (64 * j * ((m' : ℝ) + 1) ^ 2)
  set ν₀ : ℝ := 1 / (32 * j)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have ha1 := S.one_le_a
  have haj : (S.a : ℝ) + 1 ≤ j := by exact_mod_cast (by omega : S.a + 1 ≤ j)
  have ha1' : (1 : ℝ) ≤ S.a := by exact_mod_cast ha1
  have hm1 : (1 : ℝ) ≤ (m' : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m']
  have hσ₀ : 0 < σ₀ := by positivity
  have hσ₀le : σ₀ ≤ 1 / (64 * j) := by
    apply one_div_le_one_div_of_le (by positivity)
    calc 64 * (j : ℝ) = 64 * j * 1 := by ring
      _ ≤ 64 * j * ((m' : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ hm1) (by positivity)
  obtain ⟨c, hc, hcev⟩ := hgap
  obtain ⟨c₁, _C₁, hc₁, _hC₁, hL1⟩ := L1_bounds
  obtain ⟨C₂, hC₂, hfar⟩ := farprice_transition Sel hbj hab F
  have hj1 : 1 ≤ j := by omega
  -- positivity of the depths
  have hold : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l : Fin S.npole,
      0 ≤ Real.log (S.s n l / T.k n S.a) ∧
        3 ≤ Real.exp (1 / (32 * j) * Real.log (S.s n l / T.k n S.a)) :=
    Filter.eventually_all.2 fun l => eventually_old_log S (by positivity) l
  have hTpos : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, 0 < (transData Sel n).T i := by
    filter_upwards [hold, hcev] with n hn hcn
    have hγ := T.γ_pos n
    have hka := stepK_pos T hj1 n ha1 S.a_le_j
    have hkb := stepK_pos T hj1 n (show 1 ≤ b by omega) hbj.le
    have hkp := stepK_pos T hj1 n (show 1 ≤ b + 1 by omega) hbj
    have hlb : 0 < Real.log (T.k n b / T.k n (b + 1)) := by
      by_contra h; push Not at h; nlinarith
    have hab' : T.k n b ≤ T.k n S.a := stepK_antitone T n ha1 hab
    intro i
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · simp only [transData, Cut.unitsData, stepS, Fin.append_left]
      have h0 := (hn l).1
      have hs := S.s_pos n l
      rw [Real.log_div hs.ne' hkp.ne']
      rw [Real.log_div hs.ne' hka.ne'] at h0
      rw [Real.log_div hkb.ne' hkp.ne'] at hlb
      have := Real.log_le_log hkb hab'
      linarith
    · simp only [transData, Cut.unitsData, stepS, Fin.append_right]
      exact hlb
  -- band choice
  obtain ⟨θ, ⟨hθ1, hθ2⟩, hdich⟩ := exists_band_dichotomy (fun n => (transData Sel n).x)
    (fun n => (transData Sel n).T) hTpos (a₀ := 1 / 8 + (2 * (S.a : ℝ) - 1) / (16 * j))
    (len := 1 / (16 * j)) hσ₀.le (by
      have hm : ((m' * m' : ℕ) : ℝ) ≤ ((m' : ℝ) + 1) ^ 2 := by push_cast; nlinarith
      calc 2 * σ₀ * ((m' * m' : ℕ) : ℝ) ≤ 2 * σ₀ * ((m' : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left hm (by positivity)
        _ = 1 / (32 * j) := by simp only [σ₀]; field_simp; ring
        _ < 1 / (16 * j) := by
            apply one_div_lt_one_div_of_lt (by positivity); linarith)
  have hθlo : 1 / 8 + (2 * (S.a : ℝ) - 1) / (16 * j) ≤ θ := hθ1
  have hθhi : θ ≤ 1 / 8 + 2 * (S.a : ℝ) / (16 * j) := by
    have : 1 / 8 + (2 * (S.a : ℝ) - 1) / (16 * j) + 1 / (16 * j) = 1 / 8 + 2 * (S.a : ℝ) / (16 * j) := by
      field_simp; ring
    linarith
  have hθ8 : 1 / 8 ≤ θ := by
    have : 0 ≤ (2 * (S.a : ℝ) - 1) / (16 * j) := div_nonneg (by linarith) (by positivity)
    linarith
  have hθ4 : θ ≤ 1 / 4 := by
    have : 2 * (S.a : ℝ) / (16 * j) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hνθ : ν₀ ≤ θ := by
    have : ν₀ ≤ 1 / 32 := by simp only [ν₀]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hσν : σ₀ ≤ ν₀ := hσ₀le.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  -- old supports fit: `θ_S + 1/(32j) ≤ θ - ν`
  obtain ⟨hθS0, hθS, -⟩ := stageθ_spec S
  have hgapθ : stageθ S + 1 / (32 * j) ≤ θ - ν₀ := by
    have e : 1 / 8 + (2 * (S.a : ℝ) - 1) / (16 * j) - (1 / 8 + 2 * ((S.a : ℝ) - 1) / (16 * j)) =
        1 / (32 * j) + 1 / (32 * j) := by field_simp; ring
    simp only [ν₀]; linarith
  -- seeds fit
  have hfit := Filter.eventually_all.2 fun l => eventually_seed_fits Sel hbj hwin hνθ l
  refine ⟨θ, hθlo, hθhi, c, c₁, C₂, ?_⟩
  refine
    { σ_pos := hσ₀
      σ_lt_θ := by linarith
      θσ_le := by linarith
      σ_le_ν := hσν
      c_pos := hc
      c₁_pos := hc₁
      C₁_nonneg := by positivity
      C₂_nonneg := hC₂
      γ_pos := Eventually.of_forall fun n => T.γ_pos n
      γ_tendsto := T.γ_lim
      γT := hcev
      L_ge := (eventually_γ_le_one T).mono fun n hn => (hL1 (T.γ n) (T.γ_pos n) hn).1
      hyp := ?_
      ε_nonneg := smallEps_nonneg Sel
      ε_tendsto := tendsto_smallEps Sel hbj hab hwin
      smalladd := ?_ }
  · filter_upwards [hdich, hfar, hold, hfit, hcev] with n hdn hfn hon hfitn hcn
    have hγ := T.γ_pos n
    have hka := stepK_pos T hj1 n ha1 S.a_le_j
    have hkb := stepK_pos T hj1 n (show 1 ≤ b by omega) hbj.le
    have hkp := stepK_pos T hj1 n (show 1 ≤ b + 1 by omega) hbj
    have hab' : T.k n b ≤ T.k n S.a := stepK_antitone T n ha1 hab
    have hpa : T.k n (b + 1) ≤ T.k n S.a := stepK_antitone T n ha1 (by omega)
    refine
      { Tm_le := fun i => ?_
        V_meas := Cut.CutData.measurable_rescale (V_admissible T n).1 _ _
        V_nonneg := fun y => rescale_nonneg' (V_admissible T n).2.1 _ _ y
        K_meas := fun i => (measurableSet_stepK Sel n i).const_smul₀ _
        K_sub := fun i => ?_
        dich := hdn
        farprice := hfn }
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · simp only [transData, Cut.unitsData, stepS, Fin.append_left]
        have hs := S.s_pos n l
        have h0 := (hon l).1
        rw [Real.log_div hs.ne' hka.ne', sub_nonneg] at h0
        have hsa : T.k n S.a ≤ S.s n l := by
          have := Real.exp_le_exp.2 h0
          rwa [Real.exp_log hka, Real.exp_log hs] at this
        exact Real.log_le_log (div_pos hkb hkp)
          (div_le_div_of_nonneg_right (hab'.trans hsa) hkp.le)
      · simp only [transData, Cut.unitsData, stepS, Fin.append_right, le_refl]
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · simp only [transData, Cut.unitsData, stepK, stepX, stepS, Fin.append_left, Cut.physA]
        refine (Set.smul_set_mono (oldProt_subset S n l)).trans ?_
        have hs := S.s_pos n l
        refine smul_closedBall_old_sub hkp hs (S.X n l) hgapθ (hon l).1 ?_ (hon l).2 hθS0.le
        exact Real.log_le_log (div_pos hs hka) (div_le_div_of_nonneg_left hs.le hkp hpa)
      · simp only [transData, Cut.unitsData, stepK, stepX, stepS, Fin.append_right, Cut.physA]
        exact (Set.smul_set_mono (newProt_subset Sel n l)).trans
          (smul_closedBall_new_sub hkp _ (hfitn l))
  · filter_upwards [compl_subset_stepK Sel] with n hcov
    have hj1 : 1 ≤ j := by omega
    have hkp := stepK_pos T hj1 n (show 1 ≤ b + 1 by omega) hbj
    have hsub : (transData Sel n).dom θ σ₀ \ (transData Sel n).Kall ⊆
        T.k n (b + 1) • (S.Ω n \ ⋃ l, newProt Sel n l) := fun y hy =>
      notMem_Kall_subset Sel n hkp hcov hy.2
    refine (ePrice_mono_set hsub).trans ?_
    exact ePrice_unprotected_units Sel hbj hab n

end TransHyp

/-! ### The next exterior -/

section NextExterior

variable {T : OptSeq j} {S : GroupStage T} {b : ℕ}

/-- The closed cut domain of the transition (closed component discs), in units of `k₊`. -/
def cutClosed (Sel : GroupSeeds T S b) (θ σ : ℝ) (n : ℕ) : Set Plane :=
  ⋃ i, closedBall ((transData Sel n).x
      (Cut.cen (Cut.edgeGraph (transData Sel n).x (transData Sel n).T θ σ) (transData Sel n).T i))
    (2 * Cut.physA (transData Sel n).T θ
      (Cut.cen (Cut.edgeGraph (transData Sel n).x (transData Sel n).T θ σ) (transData Sel n).T i))

lemma dom_subset_cutClosed (Sel : GroupSeeds T S b) (θ σ : ℝ) (n : ℕ) :
    (transData Sel n).dom θ σ ⊆ cutClosed Sel θ σ n :=
  Set.iUnion_mono fun _ => ball_subset_closedBall

/-- The next exterior, in normalized units: the complement of the closed cut domain. -/
def nextΩ (Sel : GroupSeeds T S b) (θ σ : ℝ) (n : ℕ) : Set Plane :=
  {x | T.k n (b + 1) • x ∉ cutClosed Sel θ σ n}

lemma isClosed_cutClosed (Sel : GroupSeeds T S b) (θ σ : ℝ) (n : ℕ) :
    IsClosed (cutClosed Sel θ σ n) :=
  isClosed_iUnion_of_finite fun _ => isClosed_closedBall

lemma measurableSet_nextΩ (Sel : GroupSeeds T S b) (θ σ : ℝ) (n : ℕ) :
    MeasurableSet (nextΩ Sel θ σ n) :=
  ((isClosed_cutClosed Sel θ σ n).measurableSet.compl).preimage (measurable_const_smul _)

lemma nextΩ_compl_bdd (Sel : GroupSeeds T S b) (θ σ : ℝ) (n : ℕ) (hk : 0 < T.k n (b + 1)) :
    Bornology.IsBounded (nextΩ Sel θ σ n)ᶜ := by
  have hdom : Bornology.IsBounded (cutClosed Sel θ σ n) :=
    Bornology.isBounded_iUnion.2 fun _ => isBounded_closedBall
  have : (nextΩ Sel θ σ n)ᶜ = (T.k n (b + 1))⁻¹ • (cutClosed Sel θ σ n) := by
    ext x
    simp only [nextΩ, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not,
      Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hk.ne'), inv_inv]
  rw [this]
  exact hdom.smul₀ _

/-- A point of the next exterior lies outside every primitive ball:
`s_i |x - X_i| > e^{θ log(s_i/k₊)}`. -/
lemma clearance_of_nextΩ (Sel : GroupSeeds T S b) {θ σ : ℝ} (n : ℕ) (hk : 0 < T.k n (b + 1))
    (hs : ∀ i, 0 < stepS Sel n i)
    (hprim : ∀ i, closedBall ((transData Sel n).x i) (Cut.physA (transData Sel n).T θ i) ⊆
      Cut.compDisc (transData Sel n).x (transData Sel n).T θ σ i)
    {x : Plane} (hx : x ∈ nextΩ Sel θ σ n) (i : Fin (S.npole + (b + 1 - S.a))) :
    Real.exp (θ * Real.log (stepS Sel n i / T.k n (b + 1))) <
      stepS Sel n i * ‖x - stepX Sel n i‖ := by
  have hnot : T.k n (b + 1) • x ∉ closedBall ((transData Sel n).x i)
      (Cut.physA (transData Sel n).T θ i) := fun h =>
    hx (Set.mem_iUnion.2 ⟨i, ball_subset_closedBall (hprim i h)⟩)
  rw [mem_closedBall, not_le] at hnot
  have hnat := Cut.natDist_units hk hs i x (X := stepX Sel n)
  have hH : Real.exp (θ * Real.log (stepS Sel n i / T.k n (b + 1))) =
      Cut.nat_s (transData Sel n).T i * Cut.physA (transData Sel n).T θ i := by
    simp only [Cut.nat_s, Cut.physA, transData, Cut.unitsData]
    rw [← Real.exp_add]; congr 1; ring
  rw [hH, ← dist_eq_norm, ← hnat]
  unfold Cut.natDist
  exact mul_lt_mul_of_pos_left hnot (Cut.nat_s_pos _)

/-- The extent of the next cut: its complement lies in the component discs, of physical radius
`2 e^{θ log(s_c/k₊)} / s_c` about the slowest centres. -/
lemma extent_of_nextΩ (Sel : GroupSeeds T S b) {θ σ : ℝ} (n : ℕ) (hk : 0 < T.k n (b + 1))
    (hs : ∀ i, 0 < stepS Sel n i) :
    (nextΩ Sel θ σ n)ᶜ ⊆ ⋃ i, closedBall (stepX Sel n i)
      (2 * Real.exp (θ * Real.log (stepS Sel n i / T.k n (b + 1))) / stepS Sel n i) := by
  intro x hx
  simp only [nextΩ, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
  set c := Cut.cen (Cut.edgeGraph (transData Sel n).x (transData Sel n).T θ σ) (transData Sel n).T i
  refine Set.mem_iUnion.2 ⟨c, ?_⟩
  rw [mem_closedBall] at hi
  rw [mem_closedBall]
  have hxc : (transData Sel n).x c = T.k n (b + 1) • stepX Sel n c := rfl
  rw [hxc, dist_smul₀, Real.norm_eq_abs, abs_of_pos hk] at hi
  have hA : Cut.physA (transData Sel n).T θ c * T.k n (b + 1) / T.k n (b + 1) =
      Cut.physA (transData Sel n).T θ c := by field_simp
  have hH : 2 * Real.exp (θ * Real.log (stepS Sel n c / T.k n (b + 1))) / stepS Sel n c =
      2 * Cut.physA (transData Sel n).T θ c / T.k n (b + 1) := by
    have hsc := hs c
    have e : Real.exp (θ * Real.log (stepS Sel n c / T.k n (b + 1))) =
        Real.exp ((θ - 1) * Real.log (stepS Sel n c / T.k n (b + 1))) *
          (stepS Sel n c / T.k n (b + 1)) := by
      rw [← Real.exp_log (div_pos hsc hk), ← Real.exp_add, Real.log_exp]; congr 1; ring
    simp only [Cut.physA, transData, Cut.unitsData]
    rw [e]
    field_simp
  rw [hH, dist_eq_norm, le_div_iff₀ hk, ← dist_eq_norm, mul_comm]
  exact hi

/-- The next exterior lies in the old one, once the protected sets cover the old cut and lie in
the component discs. -/
lemma nextΩ_subset (Sel : GroupSeeds T S b) {θ σ ν C₁ C₂ : ℝ} (n : ℕ)
    (H : (transData Sel n).Hyp θ σ ν C₁ C₂) (hν : 0 ≤ ν) (hT : ∀ i, 0 ≤ (transData Sel n).T i)
    (hprim : ∀ i, closedBall ((transData Sel n).x i) (Cut.physA (transData Sel n).T θ i) ⊆
      Cut.compDisc (transData Sel n).x (transData Sel n).T θ σ i)
    (hcov : (S.Ω n)ᶜ ⊆ ⋃ l, stepK Sel n l) :
    nextΩ Sel θ σ n ⊆ S.Ω n := by
  intro x hx
  by_contra hxΩ
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hxΩ)
  have hK : T.k n (b + 1) • x ∈ (transData Sel n).K i := Set.smul_mem_smul_set hi
  have hball := H.K_sub i hK
  have hle : Cut.physA (transData Sel n).T θ i * Real.exp (-ν * (transData Sel n).T i) ≤
      Cut.physA (transData Sel n).T θ i := by
    have : Real.exp (-ν * (transData Sel n).T i) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [hT i])
    exact mul_le_of_le_one_right (Cut.physA_pos _).le this
  have hcb : T.k n (b + 1) • x ∈ closedBall ((transData Sel n).x i)
      (Cut.physA (transData Sel n).T θ i) :=
    mem_closedBall.2 ((mem_ball.1 hball).le.trans hle)
  exact hx (Set.mem_iUnion.2 ⟨i, ball_subset_closedBall (hprim i hcb)⟩)

lemma tendsto_exp_div_sub {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun x => Real.exp (θ * x) / 8 - 2 * x) atTop atTop := by
  have hq : Tendsto (fun x : ℝ => x * (θ ^ 2 / 16 * x - 2)) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀
      (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (by positivity)))
  refine tendsto_atTop_mono' _ ?_ hq
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ θ * x by positivity)
  nlinarith [sq_nonneg (θ * x)]

/-- **The price of the next exterior** (`exterior_price` at `a' = b + 1`), from (deepfar) at
the native distance `y = e^{θ log(k_b/k₊)}` of the next exterior from every retained site. -/
theorem exterior_price_next (hj : 2 ≤ j) (S : GroupStage T) (hab : S.a ≤ b) (hbj : b < j)
    (Sel : GroupSeeds T S b) (F : GroupFields S b Sel) {θ σ : ℝ} (hθ : 0 < θ)
    (hgap : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), c ≤ T.γ n * Real.log (T.k n b / T.k n (b + 1)))
    (hgeo : ∀ᶠ n in (𝔘 : Filter ℕ), nextΩ Sel θ σ n ⊆ S.Ω n ∧
      (∀ x ∈ nextΩ Sel θ σ n, ∀ i, Real.exp (θ * Real.log (stepS Sel n i / T.k n (b + 1))) <
        stepS Sel n i * ‖x - stepX Sel n i‖) ∧ ∀ i, T.k n b ≤ stepS Sel n i) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      (L j (T.γ n)).toReal * potInt (T.γ n) (T.V n) (nextΩ Sel θ σ n) ≤
        ∑ i ∈ Finset.Icc (b + 1) j, T.k n i ^ Exps.r (T.γ n) + ε * T.k n (b + 1) ^ Exps.r (T.γ n) := by
  intro ε hε
  obtain ⟨c, hc, hcev⟩ := hgap
  obtain ⟨C, hC⟩ := F.deepfar hbj
  have hj1 : 1 ≤ j := by omega
  have ha1 := S.one_le_a
  -- `Tm = log(k_b/k₊) → ∞`
  have hTm : Tendsto (fun n => Real.log (T.k n b / T.k n (b + 1))) (𝔘 : Filter ℕ) atTop := by
    have hinv : Tendsto (fun n => c * (T.γ n)⁻¹) (𝔘 : Filter ℕ) atTop :=
      (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
        ⟨T.γ_lim, Eventually.of_forall T.γ_pos⟩)).const_mul_atTop hc
    refine tendsto_atTop_mono' _ ?_ hinv
    filter_upwards [hcev] with n hn
    rw [← div_eq_mul_inv, div_le_iff₀ (T.γ_pos n)]; linarith
  have hexp := (tendsto_exp_div_sub hθ).comp hTm
  have hK : ∀ᶠ n in (𝔘 : Filter ℕ), Real.log (max C 0 / ε + 1) ≤
      Real.exp (θ * Real.log (T.k n b / T.k n (b + 1))) / 8 -
        2 * Real.log (T.k n b / T.k n (b + 1)) := hexp.eventually_ge_atTop _
  have hy : ∀ᶠ n in (𝔘 : Filter ℕ), (T.γ n)⁻¹ ^ 2 ≤ Real.exp (θ * Real.log (T.k n b / T.k n (b + 1))) := by
    have hinv : Tendsto (fun n => (T.γ n)⁻¹) (𝔘 : Filter ℕ) atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
        ⟨T.γ_lim, Eventually.of_forall T.γ_pos⟩)
    filter_upwards [Cut.eventually_pow_le_exp hinv 2 (mul_pos hθ hc) one_pos, hcev] with n hn hcn
    refine hn.trans ?_
    rw [one_mul]
    apply Real.exp_le_exp.2
    have hγ := T.γ_pos n
    have : c * (T.γ n)⁻¹ ≤ Real.log (T.k n b / T.k n (b + 1)) := by
      rw [← div_eq_mul_inv, div_le_iff₀ hγ]; linarith
    nlinarith
  filter_upwards [hC, hgeo, hK, hy, hcev, eventually_γ_le_one T] with n hn hgn hKn hyn hcn hγ1
  obtain ⟨hsubΩ, hclear, hsb⟩ := hgn
  have hγ := T.γ_pos n
  have hkb := stepK_pos T hj1 n (show 1 ≤ b by omega) hbj.le
  have hkp := stepK_pos T hj1 n (show 1 ≤ b + 1 by omega) hbj
  set Tm := Real.log (T.k n b / T.k n (b + 1))
  set y := Real.exp (θ * Tm)
  have hTm0 : 0 ≤ Tm := by
    by_contra h; push Not at h; nlinarith
  -- the next exterior is deep
  have hdeepset : nextΩ Sel θ σ n ⊆ deepSet S b Sel n y := by
    intro x hx
    have hmono : ∀ i, y ≤ Real.exp (θ * Real.log (stepS Sel n i / T.k n (b + 1))) := by
      intro i
      apply Real.exp_le_exp.2
      apply mul_le_mul_of_nonneg_left _ hθ.le
      exact Real.log_le_log (div_pos hkb hkp) (div_le_div_of_nonneg_right (hsb i) hkp.le)
    refine ⟨hsubΩ hx, fun l => ?_, fun l => ?_⟩
    · have := (hmono (Fin.castAdd _ l)).trans (hclear x hx (Fin.castAdd _ l)).le
      simpa [stepS, stepX] using this
    · have := (hmono (Fin.natAdd _ l)).trans (hclear x hx (Fin.natAdd _ l)).le
      simpa [stepS, stepX, seedX, GroupSeeds.X] using this
  have hbound := hn y hyn _ (measurableSet_nextΩ Sel θ σ n) hdeepset
  -- the deep error is at most `ε k₊^r`
  have hsmall : C * T.k n b ^ Exps.r (T.γ n) * Real.exp (-(y / 8)) ≤
      ε * T.k n (b + 1) ^ Exps.r (T.γ n) := by
    have hkr : T.k n b ^ Exps.r (T.γ n) = T.k n (b + 1) ^ Exps.r (T.γ n) * Real.exp (2 * T.γ n * Tm) := by
      unfold Exps.r
      rw [show 2 * T.γ n * Tm = Tm * (2 * T.γ n) by ring, Real.exp_mul,
        Real.exp_log (div_pos hkb hkp), Real.div_rpow hkb.le hkp.le]
      field_simp
    rw [hkr]
    have hp : 0 < T.k n (b + 1) ^ Exps.r (T.γ n) := Real.rpow_pos_of_pos hkp _
    have hd : 0 < max C 0 / ε + 1 := by positivity
    have h2 : Real.exp (2 * T.γ n * Tm) * Real.exp (-(y / 8)) ≤ (max C 0 / ε + 1)⁻¹ := by
      rw [← Real.exp_add]
      have hlog : 2 * T.γ n * Tm - y / 8 ≤ -Real.log (max C 0 / ε + 1) := by nlinarith
      calc Real.exp (2 * T.γ n * Tm + -(y / 8)) ≤ Real.exp (-Real.log (max C 0 / ε + 1)) :=
            Real.exp_le_exp.2 (by linarith)
        _ = (max C 0 / ε + 1)⁻¹ := by rw [Real.exp_neg, Real.exp_log hd]
    have h3 : max C 0 * (max C 0 / ε + 1)⁻¹ ≤ ε := by
      rw [← div_eq_mul_inv, div_le_iff₀ hd, mul_add, mul_div_cancel₀ _ hε.ne', mul_one]
      linarith
    calc C * (T.k n (b + 1) ^ Exps.r (T.γ n) * Real.exp (2 * T.γ n * Tm)) * Real.exp (-(y / 8))
        ≤ max C 0 * (T.k n (b + 1) ^ Exps.r (T.γ n) * (Real.exp (2 * T.γ n * Tm) *
            Real.exp (-(y / 8)))) := by
          have := le_max_left C 0
          have : 0 ≤ T.k n (b + 1) ^ Exps.r (T.γ n) * (Real.exp (2 * T.γ n * Tm) *
              Real.exp (-(y / 8))) := by positivity
          nlinarith
      _ ≤ max C 0 * (T.k n (b + 1) ^ Exps.r (T.γ n) * (max C 0 / ε + 1)⁻¹) := by
          gcongr
      _ = T.k n (b + 1) ^ Exps.r (T.γ n) * (max C 0 * (max C 0 / ε + 1)⁻¹) := by ring
      _ ≤ T.k n (b + 1) ^ Exps.r (T.γ n) * ε := mul_le_mul_of_nonneg_left h3 hp.le
      _ = ε * T.k n (b + 1) ^ Exps.r (T.γ n) := by ring
  -- convert to the Bochner form
  have hint : Integrable (fun x => T.V n x ^ Exps.p (T.γ n)) :=
    integrable_pow_of_admissible hγ (V_admissible T n)
  have hpot : ∫⁻ x in nextΩ Sel θ σ n, ENNReal.ofReal (T.V n x) ^ (1 + T.γ n) =
      ENNReal.ofReal (potInt (T.γ n) (T.V n) (nextΩ Sel θ σ n)) := by
    unfold potInt
    rw [ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (Eventually.of_forall fun x => Real.rpow_nonneg ((V_admissible T n).2.1 x) _)]
    exact setLIntegral_congr_fun (measurableSet_nextΩ Sel θ σ n) fun x _ =>
      ENNReal.ofReal_rpow_of_nonneg ((V_admissible T n).2.1 x) (by linarith)
  rw [hpot, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hbound
  have hR : 0 ≤ ∑ i ∈ Finset.Icc (b + 1) j, T.k n i ^ Exps.r (T.γ n) +
      C * T.k n b ^ Exps.r (T.γ n) * Real.exp (-(y / 8)) ∨ True := Or.inr trivial
  clear hR
  have hfin := (ENNReal.ofReal_le_ofReal_iff' ).1 hbound
  rcases hfin with h | h
  · linarith
  · have hsum0 : 0 ≤ ∑ i ∈ Finset.Icc (b + 1) j, T.k n i ^ Exps.r (T.γ n) :=
      Finset.sum_nonneg fun i _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _
    have hpot0 : 0 ≤ (L j (T.γ n)).toReal * potInt (T.γ n) (T.V n) (nextΩ Sel θ σ n) :=
      mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun x =>
        Real.rpow_nonneg ((V_admissible T n).2.1 x) _)
    have : 0 ≤ ε * T.k n (b + 1) ^ Exps.r (T.γ n) := by positivity
    linarith

lemma sum_le_of_embedding {α β : Type*} (e : α ↪ β) (s : Finset α) (t : Finset β) (g : β → ℝ)
    (hg : ∀ x, 0 ≤ g x) (h : ∀ a ∈ s, e a ∈ t) : ∑ a ∈ s, g (e a) ≤ ∑ x ∈ t, g x := by
  rw [← Finset.sum_map s e g]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hg _
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
  exact h a ha

/-- **`(retainF)` for the next stage**: old fields by restriction from the old exterior, new
fields from the group fields; both summed over the retained sites of the next stage. -/
theorem retainF_next (hj : 2 ≤ j) (S : GroupStage T) (hab : S.a ≤ b) (hbj : b < j)
    (Sel : GroupSeeds T S b) (F : GroupFields S b Sel) {Ω' : ℕ → Set Plane}
    (hwin : ∃ Cw, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a b,
      T.k n i ∈ groupWindow (T.γ n) (T.k n S.a) Cw)
    (hsub : ∀ᶠ n in (𝔘 : Filter ℕ), Ω' n ⊆ S.Ω n) :
    ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin (T.el n).M, (i : ℕ) + 1 < b + 1 →
      ∀ᵐ x ∂volume, x ∈ Ω' n →
        |elField (T.el n) i x| ≤ C * (T.el n).κ i ^ T.γ n *
          ∑ l ∈ Finset.univ.filter (fun l => stepS Sel n l ≤ (T.el n).κ i ∧
              (T.el n).κ i ^ Exps.r (T.γ n) ≤ C * stepS Sel n l ^ Exps.r (T.γ n)),
            Real.exp (-((T.el n).κ i * ‖x - stepX Sel n l‖ / 4)) := by
  obtain ⟨C₀, hC₀⟩ := S.retainF
  obtain ⟨C₁, hC₁⟩ := F.retainF
  obtain ⟨Cw, hCwev⟩ := hwin
  have hj1 : 1 ≤ j := by omega
  have ha1 := S.one_le_a
  set C := max (max C₀ C₁) (max (Real.exp (2 * |Cw|)) 0)
  have hC₀C : C₀ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC₁C : C₁ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCwC : Real.exp (2 * |Cw|) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC0 : 0 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, ?_⟩
  filter_upwards [hC₀, hC₁, hCwev, hsub] with n h0 h1 hwn hsn i hi
  have hκi : (T.el n).κ i = T.k n ((i : ℕ) + 1) := (T.el n).κ_eq i (by omega)
  have hκpos : 0 < (T.el n).κ i := (T.el n).κ_pos i
  have hγ := T.γ_pos n
  have hr0 : 0 ≤ Exps.r (T.γ n) := by unfold Exps.r; positivity
  by_cases hia : (i : ℕ) + 1 < S.a
  · filter_upwards [h0 i hia] with x hx hxΩ
    have hb := hx (hsn hxΩ)
    have hsum : ∑ l ∈ Finset.univ.filter (fun l => S.s n l ≤ (T.el n).κ i ∧
          (T.el n).κ i ^ Exps.r (T.γ n) ≤ C₀ * S.s n l ^ Exps.r (T.γ n)),
          Real.exp (-((T.el n).κ i * ‖x - S.X n l‖ / 4)) ≤
        ∑ l ∈ Finset.univ.filter (fun l => stepS Sel n l ≤ (T.el n).κ i ∧
          (T.el n).κ i ^ Exps.r (T.γ n) ≤ C * stepS Sel n l ^ Exps.r (T.γ n)),
          Real.exp (-((T.el n).κ i * ‖x - stepX Sel n l‖ / 4)) := by
      refine (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)).trans
        (sum_le_of_embedding (⟨Fin.castAdd _, Fin.castAdd_injective _ _⟩ :
          Fin S.npole ↪ Fin (S.npole + (b + 1 - S.a)))
          (Finset.univ.filter (fun l => S.s n l ≤ (T.el n).κ i ∧
            (T.el n).κ i ^ Exps.r (T.γ n) ≤ C₀ * S.s n l ^ Exps.r (T.γ n))) _
          (fun l => Real.exp (-((T.el n).κ i * ‖x - stepX Sel n l‖ / 4)))
          (fun _ => (Real.exp_pos _).le) (fun l hl => ?_))
      · simp [stepX]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        simp only [Function.Embedding.coeFn_mk, stepS, Fin.append_left]
        refine ⟨hl.1, hl.2.trans ?_⟩
        exact mul_le_mul_of_nonneg_right hC₀C (Real.rpow_nonneg (S.s_pos n l).le _)
    have hS0 : 0 ≤ ∑ l ∈ Finset.univ.filter (fun l => S.s n l ≤ (T.el n).κ i ∧
          (T.el n).κ i ^ Exps.r (T.γ n) ≤ C₀ * S.s n l ^ Exps.r (T.γ n)),
          Real.exp (-((T.el n).κ i * ‖x - S.X n l‖ / 4)) :=
      Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    have hκγ : 0 ≤ (T.el n).κ i ^ T.γ n := Real.rpow_nonneg hκpos.le _
    calc |elField (T.el n) i x| ≤ C₀ * (T.el n).κ i ^ T.γ n * _ := hb
      _ ≤ C * (T.el n).κ i ^ T.γ n * _ := by gcongr
      _ ≤ _ := by gcongr
  · have hai : S.a ≤ (i : ℕ) + 1 := by omega
    filter_upwards [h1 i hai (by omega)] with x hx hxΩ
    have hb := hx (hsn hxΩ)
    have hkb := stepK_pos T hj1 n (show 1 ≤ b by omega) hbj.le
    have hka := stepK_pos T hj1 n ha1 S.a_le_j
    have hin : ∀ l : Fin (b + 1 - S.a), stepS Sel n (Fin.natAdd _ l) ≤ (T.el n).κ i ∧
        (T.el n).κ i ^ Exps.r (T.γ n) ≤ C * stepS Sel n (Fin.natAdd _ l) ^ Exps.r (T.γ n) := by
      intro l
      simp only [stepS, Fin.append_right]
      rw [hκi]
      refine ⟨stepK_antitone T n (by omega) (by omega), ?_⟩
      have hmem := (hwn b (Finset.mem_Icc.2 ⟨hab, le_rfl⟩)).1
      have hle : T.k n ((i : ℕ) + 1) ≤ T.k n b * Real.exp (Cw / T.γ n) := by
        have h1' : T.k n ((i : ℕ) + 1) ≤ T.k n S.a := stepK_antitone T n ha1 hai
        have h2' : T.k n S.a ≤ T.k n b * Real.exp (Cw / T.γ n) := by
          have := mul_le_mul_of_nonneg_right hmem (Real.exp_pos (Cw / T.γ n)).le
          rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
        exact h1'.trans h2'
      have hpow := Real.rpow_le_rpow (Real.sqrt_nonneg _) hle hr0
      rw [Real.mul_rpow hkb.le (Real.exp_pos _).le, ← Real.exp_mul] at hpow
      refine hpow.trans ?_
      rw [mul_comm (T.k n b ^ _)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hkb.le _)
      refine (Real.exp_le_exp.2 ?_).trans hCwC
      unfold Exps.r
      have : Cw / T.γ n * (2 * T.γ n) = 2 * Cw := by field_simp
      rw [this]
      linarith [le_abs_self Cw]
    have hsum : ∑ l, Real.exp (-((T.el n).κ i * ‖x - Sel.X n l‖ / 4)) ≤
        ∑ l ∈ Finset.univ.filter (fun l => stepS Sel n l ≤ (T.el n).κ i ∧
          (T.el n).κ i ^ Exps.r (T.γ n) ≤ C * stepS Sel n l ^ Exps.r (T.γ n)),
          Real.exp (-((T.el n).κ i * ‖x - stepX Sel n l‖ / 4)) := by
      refine (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)).trans
        (sum_le_of_embedding (⟨Fin.natAdd _, Fin.natAdd_injective _ _⟩ :
          Fin (b + 1 - S.a) ↪ Fin (S.npole + (b + 1 - S.a))) Finset.univ _
          (fun l => Real.exp (-((T.el n).κ i * ‖x - stepX Sel n l‖ / 4)))
          (fun _ => (Real.exp_pos _).le) (fun l _ => ?_))
      · simp [stepX, seedX, GroupSeeds.X]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
        exact hin l
    have hκγ : 0 ≤ (T.el n).κ i ^ T.γ n := Real.rpow_nonneg hκpos.le _
    calc |elField (T.el n) i x| ≤ C₁ * (T.el n).κ i ^ T.γ n * _ := hb
      _ ≤ C * (T.el n).κ i ^ T.γ n * _ := by gcongr
      _ ≤ _ := by gcongr

/-- `disc_sub`: each closed component disc lies in the next cut. -/
lemma closedBall_subset_nextΩ_compl (Sel : GroupSeeds T S b) (θ σ : ℝ) (n : ℕ)
    (hk : 0 < T.k n (b + 1)) (i : Fin (S.npole + (b + 1 - S.a))) :
    closedBall (stepX Sel n
        (Cut.cen (Cut.edgeGraph (transData Sel n).x (transData Sel n).T θ σ) (transData Sel n).T i))
      (2 * Cut.physA (transData Sel n).T θ
        (Cut.cen (Cut.edgeGraph (transData Sel n).x (transData Sel n).T θ σ) (transData Sel n).T i) /
          T.k n (b + 1)) ⊆ (nextΩ Sel θ σ n)ᶜ := by
  intro y hy hyΩ
  apply hyΩ
  refine Set.mem_iUnion.2 ⟨i, ?_⟩
  rw [mem_closedBall] at hy ⊢
  have hxc : ∀ l, (transData Sel n).x l = T.k n (b + 1) • stepX Sel n l := fun l => rfl
  rw [hxc, dist_smul₀, Real.norm_eq_abs, abs_of_pos hk]
  rw [le_div_iff₀ hk] at hy
  linarith

end NextExterior

/-! ### The additions of the next cut, in physical units -/

section Additions

variable {T : OptSeq j} {S : GroupStage T} {b : ℕ}

/-- The piece of the next cut assigned to site `i`, in normalized units. -/
def addPhys (Sel : GroupSeeds T S b) (θ σ : ℝ) (n : ℕ) (i : Fin (S.npole + (b + 1 - S.a))) :
    Plane → ℝ :=
  {x | T.k n (b + 1) • x ∈ Cut.assignSet (transData Sel n).x (transData Sel n).T θ σ
    (transData Sel n).K i}.indicator (T.V n)

lemma rescale_addPhys (Sel : GroupSeeds T S b) (θ σ : ℝ) (n : ℕ) (hk : 0 < T.k n (b + 1))
    (i : Fin (S.npole + (b + 1 - S.a))) (hs : 0 < stepS Sel n i) :
    rescale (stepS Sel n i) (stepX Sel n i) (addPhys Sel θ σ n i) =
      (transData Sel n).Zbar θ σ i := by
  ext z
  simp only [Cut.CutData.Zbar, Cut.CutData.Z, rescale, addPhys, transData, Cut.unitsData,
    Cut.nat_s]
  rw [Real.exp_log (div_pos hs hk)]
  have hp : T.k n (b + 1) • (stepX Sel n i + (stepS Sel n i)⁻¹ • z) =
      T.k n (b + 1) • stepX Sel n i + (stepS Sel n i / T.k n (b + 1))⁻¹ • z := by
    rw [smul_add, smul_smul, inv_div]
    congr 2
  have harg : (0 : Plane) + (T.k n (b + 1))⁻¹ • (T.k n (b + 1) • stepX Sel n i +
      (stepS Sel n i / T.k n (b + 1))⁻¹ • z) = stepX Sel n i + (stepS Sel n i)⁻¹ • z := by
    rw [zero_add, ← hp, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
  classical
  unfold Set.indicator
  simp only [Set.mem_ofPred_eq, hp]
  split_ifs
  · simp only [rescale]
    rw [harg]
    field_simp
  · simp
lemma addPhys_nonneg (Sel : GroupSeeds T S b) (θ σ : ℝ) (n : ℕ) (i) (x : Plane) :
    0 ≤ addPhys Sel θ σ n i x := indicator_nonneg'' (V_admissible T n).2.1 _ x

lemma measurableSet_addPhys_set (Sel : GroupSeeds T S b) (θ σ : ℝ) (n : ℕ)
    (i : Fin (S.npole + (b + 1 - S.a))) :
    MeasurableSet {x | T.k n (b + 1) • x ∈ Cut.assignSet (transData Sel n).x (transData Sel n).T
      θ σ (transData Sel n).K i} :=
  (Cut.measurableSet_assignSet (fun l => (measurableSet_stepK Sel n l).const_smul₀ _) i).preimage
    (measurable_const_smul _)

lemma integrable_addPhys_pow (Sel : GroupSeeds T S b) (θ σ : ℝ) (n : ℕ)
    (i : Fin (S.npole + (b + 1 - S.a))) {s : ℝ} (hs : s ≠ 0) (X : Plane) :
    Integrable fun x => rescale s X (addPhys Sel θ σ n i) x ^ Exps.p (T.γ n) :=
  integrable_rescale_pow (addPhys_nonneg Sel θ σ n i)
    (integrable_indicator_pow (T.γ_pos n) (integrable_pow_of_admissible (T.γ_pos n)
      (V_admissible T n)) (measurableSet_addPhys_set Sel θ σ n i)) hs X

/-- `lpNorm` from an `eLpNorm` bound, for a nonnegative function with integrable `p`-th power. -/
lemma lpNorm_le_of_eLpNorm {γ : ℝ} (hγ : 0 < γ) {f : Plane → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hint : Integrable fun x => f x ^ Exps.p γ) {B : ℝ}
    (h : eLpNorm f (ENNReal.ofReal (1 + γ)) volume ≤ ENNReal.ofReal B) :
    lpNorm γ f ≤ max B 0 := by
  have hp : 0 < 1 + γ := by linarith
  have e : ENNReal.ofReal (lpNorm γ f) = eLpNorm f (ENNReal.ofReal (1 + γ)) volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hp]) ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
    unfold lpNorm potInt Exps.p
    unfold Exps.p at hint
    rw [Measure.restrict_univ, ← ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun x => Real.rpow_nonneg (hf0 x) _) (div_nonneg zero_le_one hp.le),
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x =>
        Real.rpow_nonneg (hf0 x) _)]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf0 x),
      ENNReal.ofReal_rpow_of_nonneg (hf0 x) hp.le]
  rw [← e] at h
  rcases (ENNReal.ofReal_le_ofReal_iff').1 h with h1 | h1
  · exact h1.trans (le_max_left _ _)
  · exact h1.trans (le_max_right _ _)

/-- Change of variables for the weighted moment of (zadd). -/
lemma lintegral_rescale_weight {s : ℝ} (hs : 0 < s) (X : Plane) (f : Plane → ℝ) (γ : ℝ) :
    ∫⁻ Y, ENNReal.ofReal (rescale s X f Y * Cut.zaddWeight γ Y) =
      ∫⁻ x, ENNReal.ofReal (f x * (1 + γ * Real.log (2 + s * ‖x - X‖)) ^ 2) := by
  have hpt : ∀ Y, ENNReal.ofReal (rescale s X f Y * Cut.zaddWeight γ Y) =
      (fun x => ENNReal.ofReal ((s⁻¹ ^ 2) * (f x * (1 + γ * Real.log (2 + s * ‖x - X‖)) ^ 2)))
        (X + s⁻¹ • Y) := by
    intro Y
    simp only [rescale, Cut.zaddWeight]
    rw [Cut.norm_native hs X Y, dist_eq_norm]
    ring_nf
  rw [lintegral_congr hpt, Cut.lintegral_native_comp
    (fun x => ENNReal.ofReal ((s⁻¹ ^ 2) * (f x * (1 + γ * Real.log (2 + s * ‖x - X‖)) ^ 2))) hs X]
  have h2 : ∀ x, ENNReal.ofReal ((s⁻¹ ^ 2) * (f x * (1 + γ * Real.log (2 + s * ‖x - X‖)) ^ 2)) =
      ENNReal.ofReal (s⁻¹ ^ 2) * ENNReal.ofReal (f x * (1 + γ * Real.log (2 + s * ‖x - X‖)) ^ 2) :=
    fun x => ENNReal.ofReal_mul (by positivity)
  simp_rw [h2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_inv_cancel₀ hs.ne', one_pow,
    ENNReal.ofReal_one, one_mul]

/-- **(zadd) for the assigned pieces of the next cut**, in the native coordinates of each site. -/
theorem addPhys_zadd (Sel : GroupSeeds T S b) {θ σ ν c c₁ C₁ C₂ : ℝ} {ε : ℕ → ℝ}
    (h : Cut.CutSeqHyp (𝔘 : Filter ℕ) (transData Sel) θ σ ν c c₁ C₁ C₂ ε)
    (hk : ∀ n, 0 < T.k n (b + 1)) (hpos : ∀ n i, 0 < stepS Sel n i) :
    (∀ e > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
      lpNorm (T.γ n) (rescale (stepS Sel n i) (stepX Sel n i) (addPhys Sel θ σ n i)) ≤
        e * T.γ n) ∧
    (∀ e > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, ∫⁻ x, ENNReal.ofReal (addPhys Sel θ σ n i x *
      (1 + T.γ n * Real.log (2 + stepS Sel n i * ‖x - stepX Sel n i‖)) ^ 2) ≤
        ENNReal.ofReal (e * T.γ n)) := by
  constructor
  · intro e he
    refine Filter.eventually_all.2 fun i => ?_
    obtain ⟨B, hBt, hBev⟩ := h.cut_zadd_norm i
    have hsmall : ∀ᶠ n in (𝔘 : Filter ℕ), B n / T.γ n < e := hBt.eventually (gt_mem_nhds he)
    filter_upwards [hBev, hsmall] with n hn hsn
    have hγ := T.γ_pos n
    have hmeas : Measurable (rescale (stepS Sel n i) (stepX Sel n i) (addPhys Sel θ σ n i)) :=
      Cut.CutData.measurable_rescale ((V_admissible T n).1.indicator
        (measurableSet_addPhys_set Sel θ σ n i)) _ _
    have hle := lpNorm_le_of_eLpNorm hγ hmeas
      (rescale_nonneg' (addPhys_nonneg Sel θ σ n i) _ _)
      (integrable_addPhys_pow Sel θ σ n i (hpos n i).ne' _)
      (B := B n) (by rw [rescale_addPhys Sel θ σ n (hk n) i (hpos n i)]; exact hn)
    refine hle.trans (max_le ?_ (by positivity))
    rw [div_lt_iff₀ hγ] at hsn
    linarith
  · intro e he
    refine Filter.eventually_all.2 fun i => ?_
    obtain ⟨B, hBt, hBev⟩ := h.cut_zadd_moment i
    have hsmall : ∀ᶠ n in (𝔘 : Filter ℕ), B n / T.γ n < e := hBt.eventually (gt_mem_nhds he)
    filter_upwards [hBev, hsmall] with n hn hsn
    have hγ := T.γ_pos n
    rw [← lintegral_rescale_weight (hpos n i), rescale_addPhys Sel θ σ n (hk n) i (hpos n i)]
    refine hn.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_lt_iff₀ hγ] at hsn
    linarith

end Additions

/-! ### The patched next exterior -/

section Patched

variable {T : OptSeq j} {S : GroupStage T} {b : ℕ}

open Classical in
/-- The next exterior, patched on a `𝔘`-null set of indices: `nextΩ` where `P n` holds (the
indices on which the cut construction is valid), the whole plane elsewhere. Fields of the stage
records required for every index hold trivially at the patched indices. -/
def stepΩ (Sel : GroupSeeds T S b) (θ σ : ℝ) (P : ℕ → Prop) (n : ℕ) : Set Plane :=
  if P n then nextΩ Sel θ σ n else Set.univ

lemma stepΩ_of_good (Sel : GroupSeeds T S b) (θ σ : ℝ) {P : ℕ → Prop} {n : ℕ} (hn : P n) :
    stepΩ Sel θ σ P n = nextΩ Sel θ σ n := by
  classical
  simp [stepΩ, hn]

lemma stepΩ_of_bad (Sel : GroupSeeds T S b) (θ σ : ℝ) {P : ℕ → Prop} {n : ℕ} (hn : ¬ P n) :
    stepΩ Sel θ σ P n = Set.univ := by
  classical
  simp [stepΩ, hn]

lemma measurableSet_stepΩ (Sel : GroupSeeds T S b) (θ σ : ℝ) (P : ℕ → Prop) (n : ℕ) :
    MeasurableSet (stepΩ Sel θ σ P n) := by
  by_cases hn : P n
  · rw [stepΩ_of_good Sel θ σ hn]; exact measurableSet_nextΩ Sel θ σ n
  · rw [stepΩ_of_bad Sel θ σ hn]; exact MeasurableSet.univ

/-- The indices on which the cut construction of the transition is valid: the hypotheses of
Prop. `cut` hold, the protected sets cover the old cut, the edge graph is the fixed graph `G`,
primitive balls lie in their component discs, component discs are well separated
(`e^{σ min T} ≥ 4`), all depths are nonnegative and `γ ≤ 1`. -/
def TransGood (Sel : GroupSeeds T S b) (θ σ ν C₁ C₂ : ℝ)
    (G : SimpleGraph (Fin (S.npole + (b + 1 - S.a)))) (n : ℕ) : Prop :=
  (transData Sel n).Hyp θ σ ν C₁ C₂ ∧ (S.Ω n)ᶜ ⊆ ⋃ l, stepK Sel n l ∧
    Cut.edgeGraph (transData Sel n).x (transData Sel n).T θ σ = G ∧
    (∀ i, closedBall ((transData Sel n).x i) (Cut.physA (transData Sel n).T θ i) ⊆
      Cut.compDisc (transData Sel n).x (transData Sel n).T θ σ i) ∧
    (∀ i i', 4 ≤ Real.exp (σ * min ((transData Sel n).T i) ((transData Sel n).T i'))) ∧
    (∀ i, 0 ≤ (transData Sel n).T i) ∧ T.γ n ≤ 1

/-- **The valid indices of the transition**: some edge graph `G` is the edge graph of the
transition `𝔘`-eventually, and then all the facts of `TransGood` hold `𝔘`-eventually. -/
theorem exists_transGood (Sel : GroupSeeds T S b) {θ σ ν c c₁ C₁ C₂ : ℝ} {ε : ℕ → ℝ}
    (h : Cut.CutSeqHyp (𝔘 : Filter ℕ) (transData Sel) θ σ ν c c₁ C₁ C₂ ε) :
    ∃ G : SimpleGraph (Fin (S.npole + (b + 1 - S.a))),
      ∀ᶠ n in (𝔘 : Filter ℕ), TransGood Sel θ σ ν C₁ C₂ G n := by
  obtain ⟨G, hG⟩ := Ultrafilter.eventually_exists_iff.1
    (Eventually.of_forall fun n => ⟨Cut.edgeGraph (transData Sel n).x (transData Sel n).T θ σ, rfl⟩ :
      ∀ᶠ n in (𝔘 : Filter ℕ), ∃ G : SimpleGraph (Fin (S.npole + (b + 1 - S.a))),
        Cut.edgeGraph (transData Sel n).x (transData Sel n).T θ σ = G)
  refine ⟨G, ?_⟩
  filter_upwards [h.hyp, compl_subset_stepK Sel, hG, h.cut_primitive_subset, h.eventually_regime]
    with n hH hcov hGn hprim hR
  refine ⟨hH, hcov, hGn, hprim, fun i i' => hR.four_le.trans (h.exp_min_ge hH i i'),
    fun i => hR.Tm_nonneg.trans (hH.Tm_le i), hR.γ_le⟩

end Patched

end LTFixedRank

end
