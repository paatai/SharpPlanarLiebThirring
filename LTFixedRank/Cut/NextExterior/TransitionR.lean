import LTFixedRank.Cut.NextExterior.Transition
import LTFixedRank.Cut.NextExterior.FinalAux
import LTFixedRank.Selection.PriceSmallBall

/-!
# The transition with a retained end (paper §4.3)

The transition of `Cut/NextExterior/Transition.lean` for the selection list `a, …, b`
(`Sel : GroupSeeds T S b`) with retained prefix `a, …, m` (`m ≤ b`): the next momentum is
`k_{m+1}`, the retained new sites are `Sel.ret hm l` with native momentum `k_m`, and the shallow
selected sites `m + 1 - a, …, b - a` stay in the exterior. The case `m = b` is definitionally the
transition of `Transition.lean`; the case `b = j`, `m < j` is the cut at the last strict gap
(`positive_gap_step`). `(smalladd)` is a hypothesis here: at `m = b` it is
`ePrice_unprotected_units`, at a positive gap `smalladd_positive`.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal Pointwise

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {S : GroupStage T} {b : ℕ}

/-- Points of the exterior at native distance `≥ y` from every retained site: the old poles and the
retained new sites `a, …, m` (native momentum `k_m`). -/
def retDeepSet (S : GroupStage T) (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (n : ℕ)
    (y : ℝ) : Set Plane :=
  {x | x ∈ S.Ω n ∧ (∀ l, y ≤ S.s n l * ‖x - S.X n l‖) ∧
    ∀ l : Fin (m + 1 - S.a), y ≤ T.k n m * ‖x - Sel.X n (Sel.ret hm l)‖}

/-- `(deepfar)` with the retained end `m`. -/
def RetDeepFar (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ y : ℝ, (T.γ n)⁻¹ ^ 2 ≤ y →
    ∀ E : Set Plane, MeasurableSet E → E ⊆ retDeepSet S Sel hm n y →
      ENNReal.ofReal (L j (T.γ n)).toReal * ∫⁻ x in E, ENNReal.ofReal (T.V n x) ^ (1 + T.γ n) ≤
        ENNReal.ofReal (∑ i ∈ Finset.Icc (m + 1) j, T.k n i ^ Exps.r (T.γ n) +
          C * T.k n m ^ Exps.r (T.γ n) * Real.exp (-(y / 8)))

/-- `(retainF)` for the retained new fields `a ≤ i + 1 ≤ m`, summed over the retained new sites. -/
def RetRetainF (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin (T.el n).M, S.a ≤ (i : ℕ) + 1 →
    (i : ℕ) + 1 ≤ m → ∀ᵐ x ∂volume, x ∈ S.Ω n →
      |elField (T.el n) i x| ≤ C * (T.el n).κ i ^ T.γ n *
        ∑ l : Fin (m + 1 - S.a), Real.exp (-((T.el n).κ i * ‖x - Sel.X n (Sel.ret hm l)‖ / 4))

lemma retDeepFar_of_fieldsR {Sel : GroupSeeds T S b} {m : ℕ} {hm : m ≤ b}
    (F : GroupFieldsR S b m hm Sel) (hmj : m < j) : RetDeepFar Sel hm :=
  F.deepfar hmj

lemma retRetainF_of_fieldsR {Sel : GroupSeeds T S b} {m : ℕ} {hm : m ≤ b}
    (F : GroupFieldsR S b m hm Sel) : RetRetainF Sel hm :=
  F.retainF

/-- Retained sites of the next cut: old poles, then the new sites. -/
def stepXR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (n : ℕ) :
    Fin (S.npole + (m + 1 - S.a)) → Plane :=
  Fin.append (S.X n) (fun l => seedX Sel n (Sel.ret hm l))

/-- Native momenta of the retained sites: old `s_l`, new `k_b`. -/
def stepSR (_Sel : GroupSeeds T S b) {m : ℕ} (_hm : m ≤ b) (n : ℕ) :
    Fin (S.npole + (m + 1 - S.a)) → ℝ :=
  Fin.append (S.s n) (fun _ => T.k n m)

/-- Protected sets of the next cut. -/
def stepKR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (n : ℕ) :
    Fin (S.npole + (m + 1 - S.a)) → Set Plane :=
  Fin.append (oldProt S n) (fun l => newProt Sel n (Sel.ret hm l))

/-- The protected sets cover the old cut. -/
theorem compl_subset_stepKR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) :
    ∀ᶠ n in (𝔘 : Filter ℕ), (S.Ω n)ᶜ ⊆ ⋃ l, stepKR Sel hm n l := by
  filter_upwards [(stageθ_spec S).2.2.1] with n hn x hx
  obtain ⟨l, hl⟩ := Set.mem_iUnion.1 (hn hx)
  refine Set.mem_iUnion.2 ⟨Fin.castAdd _ l, ?_⟩
  simp only [stepKR, Fin.append_left]
  exact ⟨hx, hl⟩

lemma measurableSet_stepKR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (n : ℕ) (l : Fin (S.npole + (m + 1 - S.a))) :
    MeasurableSet (stepKR Sel hm n l) := by
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · simp only [stepKR, Fin.append_left]; exact measurableSet_oldProt S n l
  · simp only [stepKR, Fin.append_right]; exact measurableSet_newProt Sel n (Sel.ret hm l)

/-- A retained new site's protected set fits eventually: `k₊ R_l < e^{(θ-1-ν) log(k_m/k₊)}` for
`ν ≤ θ`, `k₊ = k_{m+1}`. -/
theorem eventually_seed_fitsR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (ham : S.a ≤ m)
    (hmj : m < j) (hbj : b ≤ j)
    (hwin : ∃ Cw, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a b,
      T.k n i ∈ groupWindow (T.γ n) (T.k n S.a) Cw) {θ ν : ℝ} (hθν : ν ≤ θ)
    (l : Fin (m + 1 - S.a)) :
    ∀ᶠ n in (𝔘 : Filter ℕ), T.k n (m + 1) * seedR Sel n (Sel.ret hm l) <
      Real.exp ((θ - 1) * Real.log (T.k n m / T.k n (m + 1))) *
        Real.exp (-ν * Real.log (T.k n m / T.k n (m + 1))) := by
  have hl0 : (l : ℕ) + S.a < m + 1 := Nat.add_lt_of_lt_sub l.2
  have ha1 := S.one_le_a
  have hP := tendsto_gamma_log_P_div Sel hbj hwin (Sel.ret hm l)
  have hv := (Sel.sel.one_scale (Sel.ret hm l)).v_lim
  have hsum : Tendsto (fun n => -(T.γ n * Real.log (Sel.sel.P n (Sel.ret hm l) /
      groupUnits T S.a n (Sel.ret hm l))) + Sel.sel.v n (Sel.ret hm l)) (𝔘 : Filter ℕ) (𝓝 0) := by
    have := hP.neg.add hv
    rw [neg_zero, zero_add] at this
    exact this
  filter_upwards [hsum.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
  have hγ := T.γ_pos n
  have hka := stepK_pos T (by omega) n ha1 (by omega)
  have hkl := stepK_pos T (by omega) n (show 1 ≤ S.a + l by omega) (show S.a + l ≤ j by omega)
  have hkb := stepK_pos T (by omega) n (show 1 ≤ m by omega) hmj.le
  have hkp := stepK_pos T (by omega) n (show 1 ≤ m + 1 by omega) hmj
  have hPp := Sel.sel.P_pos n (Sel.ret hm l)
  have hbl : T.k n m ≤ T.k n (S.a + l) := stepK_antitone T n (by omega) (by omega)
  have hbp : T.k n (m + 1) ≤ T.k n m := stepK_antitone T n (by omega) (by omega)
  set A := Real.log (T.k n S.a)
  set B := Real.log (T.k n (S.a + l))
  set Cb := Real.log (T.k n m)
  set D := Real.log (T.k n (m + 1))
  set Pl := Real.log (Sel.sel.P n (Sel.ret hm l))
  have hBC : Cb ≤ B := Real.log_le_log hkb hbl
  have hCD : D ≤ Cb := Real.log_le_log hkp hbp
  have hn' : -(T.γ n * (Pl - (B - A))) + Sel.sel.v n (Sel.ret hm l) < 1 / 2 := by
    have e : Real.log (Sel.sel.P n (Sel.ret hm l) / groupUnits T S.a n (Sel.ret hm l)) =
        Pl - (B - A) := by
      unfold groupUnits
      rw [GroupSeeds.ret_val, Real.log_div hPp.ne' (div_pos hkl hka).ne',
        Real.log_div hkl.ne' hka.ne']
    rw [e] at hn; exact hn
  have hlhs : T.k n (m + 1) * seedR Sel n (Sel.ret hm l) =
      Real.exp (D - 1 / (2 * T.γ n) + Sel.sel.v n (Sel.ret hm l) / T.γ n - Pl - A) := by
    have e : Real.exp (D - 1 / (2 * T.γ n) + Sel.sel.v n (Sel.ret hm l) / T.γ n - Pl - A) =
        T.k n (m + 1) * Real.exp (-(1 / (2 * T.γ n))) *
          Real.exp (Sel.sel.v n (Sel.ret hm l) / T.γ n) / Sel.sel.P n (Sel.ret hm l) / T.k n S.a := by
      rw [show D - 1 / (2 * T.γ n) + Sel.sel.v n (Sel.ret hm l) / T.γ n - Pl - A =
          D + -(1 / (2 * T.γ n)) + Sel.sel.v n (Sel.ret hm l) / T.γ n - Pl - A by ring,
        Real.exp_sub, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hkp,
        Real.exp_log hPp, Real.exp_log hka]
    rw [e]
    unfold seedR refRadius
    field_simp
  have hrhs : Real.exp ((θ - 1) * Real.log (T.k n m / T.k n (m + 1))) *
      Real.exp (-ν * Real.log (T.k n m / T.k n (m + 1))) =
      Real.exp ((θ - 1 - ν) * (Cb - D)) := by
    rw [← Real.exp_add, Real.log_div hkb.ne' hkp.ne']
    congr 1; ring
  rw [hlhs, hrhs, Real.exp_lt_exp]
  have hkey : (1 / 2 - Sel.sel.v n (Sel.ret hm l) + T.γ n * (Pl - (B - A))) / T.γ n > 0 :=
    div_pos (by linarith) hγ
  have hexp : (1 / 2 - Sel.sel.v n (Sel.ret hm l) + T.γ n * (Pl - (B - A))) / T.γ n =
      1 / (2 * T.γ n) - Sel.sel.v n (Sel.ret hm l) / T.γ n + (Pl - (B - A)) := by
    field_simp
  rw [hexp] at hkey
  have : 0 ≤ (θ - ν) * (Cb - D) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- The cut data of the transition at index `n`, in units of `k_{b+1}`. -/
def transDataR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (n : ℕ) : Cut.CutData (S.npole + (m + 1 - S.a)) :=
  Cut.unitsData (T.k n (m + 1)) (stepXR Sel hm n) (stepSR Sel hm n) (Real.log (T.k n m / T.k n (m + 1)))
    (T.V n) (stepKR Sel hm n) (T.γ n) (L1 (T.γ n))

lemma stepS_posR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (hmj : m < j) (ham : S.a ≤ m) (n : ℕ)
    (l : Fin (S.npole + (m + 1 - S.a))) : 0 < stepSR Sel hm n l := by
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · simp only [stepSR, Fin.append_left]; exact S.s_pos n l
  · simp only [stepSR, Fin.append_right]
    exact stepK_pos T (by have := S.one_le_a; omega) n (by have := S.one_le_a; omega) hmj.le

/-- **(farprice) for the transition data**, with `C₁ = j` and `C₂` from (deepfar). -/
theorem farprice_transitionR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (hmj : m < j) (ham : S.a ≤ m)
    (hF : RetDeepFar Sel hm) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ᶠ n in (𝔘 : Filter ℕ),
      ∀ E, MeasurableSet E → Disjoint E (transDataR Sel hm n).Kall → ∀ y₀, (T.γ n)⁻¹ ^ 2 ≤ y₀ →
        (∀ y ∈ E, ∀ i, y₀ ≤ Cut.natDist (transDataR Sel hm n).x (transDataR Sel hm n).T i y) →
        (transDataR Sel hm n).price E ≤ ENNReal.ofReal ((j : ℝ) + C₂ *
          Real.exp (2 * (transDataR Sel hm n).γ * (transDataR Sel hm n).Tm - y₀ / 8)) := by
  obtain ⟨C, hC⟩ := hF
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [hC, compl_subset_stepKR Sel hm] with n hn hcov
  intro E hE hEK y₀ hy₀ hnat
  have hγ := T.γ_pos n
  have hj1 : 1 ≤ j := by omega
  have hkp := stepK_pos T hj1 n (show 1 ≤ m + 1 by omega) hmj
  have hkb := stepK_pos T hj1 n (show 1 ≤ m by have := S.one_le_a; omega) hmj.le
  have hL : L1 (T.γ n) ≤ (L j (T.γ n)).toReal := L1_le_L hγ hj1
  have hdeep : ∀ E : Set Plane, MeasurableSet E → E ⊆ S.Ω n → ∀ y, (T.γ n)⁻¹ ^ 2 ≤ y →
      (∀ x ∈ E, ∀ l, y ≤ stepSR Sel hm n l * dist x (stepXR Sel hm n l)) →
      ENNReal.ofReal (L j (T.γ n)).toReal * ∫⁻ x in E, ENNReal.ofReal (T.V n x) ^ (1 + T.γ n) ≤
        ENNReal.ofReal ((∑ i ∈ Finset.Icc (m + 1) j, T.k n i ^ Exps.r (T.γ n)) +
          max C 0 * T.k n m ^ (2 * T.γ n) * Real.exp (-(y / 8))) := by
    intro E' hE' hE'Ω y hy hall
    have hsub : E' ⊆ retDeepSet S Sel hm n y := by
      intro x hx
      refine ⟨hE'Ω hx, fun l => ?_, fun l => ?_⟩
      · have := hall x hx (Fin.castAdd _ l)
        simpa [stepSR, stepXR, dist_eq_norm] using this
      · have := hall x hx (Fin.natAdd _ l)
        simpa [stepSR, stepXR, dist_eq_norm, seedX, GroupSeeds.X] using this
    refine (hn y hy E' hE' hsub).trans (ENNReal.ofReal_le_ofReal ?_)
    have : C * T.k n m ^ Exps.r (T.γ n) * Real.exp (-(y / 8)) ≤
        max C 0 * T.k n m ^ (2 * T.γ n) * Real.exp (-(y / 8)) := by
      unfold Exps.r
      have := le_max_left C 0
      have h2 : 0 ≤ T.k n m ^ (2 * T.γ n) * Real.exp (-(y / 8)) := by positivity
      nlinarith
    linarith
  have h := Cut.farprice_of_deep hkp (stepS_posR Sel hm hmj ham n) hcov hγ hL hkb hdeep E hE hEK y₀
    hy₀ hnat
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have := tail_moment_le T hmj n
  simp only [transDataR, Cut.unitsData]
  exact add_le_add_left this _

/-- Points outside the protected sets lie in the unprotected exterior (once the protected sets
cover the old cut). -/
lemma notMem_Kall_subsetR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (n : ℕ) (hk : 0 < T.k n (m + 1))
    (hcov : (S.Ω n)ᶜ ⊆ ⋃ l, stepKR Sel hm n l) :
    ((transDataR Sel hm n).Kall)ᶜ ⊆
      T.k n (m + 1) • (S.Ω n \ ⋃ l : Fin (m + 1 - S.a), newProt Sel n (Sel.ret hm l)) := by
  intro y hy
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hk.ne']
  set x := (T.k n (m + 1))⁻¹ • y
  have hyx : y = T.k n (m + 1) • x := by simp [x, smul_inv_smul₀ hk.ne']
  have hK : ∀ i, x ∉ stepKR Sel hm n i := by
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
    simp only [stepKR, Fin.append_right]
    exact hl

/-- **The hypotheses of Prop. `cut` for the transition** at group start `a = S.a` and next
momentum `k_{b+1}`, with the band interval of index `a`, `σ = 1/(64 j (m+1)²)` and
`ν = 1/(32 j)`, given the group seeds, (deepfar), no inner zero gap, and a depth `γ log(k_b/k_{b+1}) ≥ c`. -/
theorem transition_cutSeqHypR (hj : 2 ≤ j) {T : OptSeq j} (S : GroupStage T) {b : ℕ}
    (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (ham : S.a ≤ m) (hmj : m < j) (hbj : b ≤ j)
    (hF : RetDeepFar Sel hm)
    (hwin : ∃ Cw, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a b,
      T.k n i ∈ groupWindow (T.γ n) (T.k n S.a) Cw)
    (hgap : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), c ≤ T.γ n * Real.log (T.k n m / T.k n (m + 1)))
    (hadd : ∀ θ, 1 / 8 + (2 * (S.a : ℝ) - 1) / (16 * j) ≤ θ → θ ≤ 1 / 8 + 2 * (S.a : ℝ) / (16 * j) →
      ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε (𝔘 : Filter ℕ) (𝓝 0) ∧
      ∀ᶠ n in (𝔘 : Filter ℕ), (transDataR Sel hm n).price ((transDataR Sel hm n).dom θ
          (1 / (64 * j * ((S.npole + (m + 1 - S.a) : ℕ) + 1 : ℝ) ^ 2)) \ (transDataR Sel hm n).Kall) ≤
        ENNReal.ofReal (Real.exp (2 * (transDataR Sel hm n).γ * (transDataR Sel hm n).Tm) * ε n)) :
    ∃ θ, 1 / 8 + (2 * (S.a : ℝ) - 1) / (16 * j) ≤ θ ∧ θ ≤ 1 / 8 + 2 * (S.a : ℝ) / (16 * j) ∧
      ∃ (c c₁ C₂ : ℝ) (ε : ℕ → ℝ), Cut.CutSeqHyp (𝔘 : Filter ℕ) (transDataR Sel hm) θ
        (1 / (64 * j * ((S.npole + (m + 1 - S.a) : ℕ) + 1 : ℝ) ^ 2)) (1 / (32 * j)) c c₁ j C₂
        ε := by
  set m' := S.npole + (m + 1 - S.a)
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
  obtain ⟨C₂, hC₂, hfar⟩ := farprice_transitionR Sel hm hmj ham hF
  have hj1 : 1 ≤ j := by omega
  -- positivity of the depths
  have hold : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l : Fin S.npole,
      0 ≤ Real.log (S.s n l / T.k n S.a) ∧
        3 ≤ Real.exp (1 / (32 * j) * Real.log (S.s n l / T.k n S.a)) :=
    Filter.eventually_all.2 fun l => eventually_old_log S (by positivity) l
  have hTpos : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, 0 < (transDataR Sel hm n).T i := by
    filter_upwards [hold, hcev] with n hn hcn
    have hγ := T.γ_pos n
    have hka := stepK_pos T hj1 n ha1 S.a_le_j
    have hkb := stepK_pos T hj1 n (show 1 ≤ m by omega) hmj.le
    have hkp := stepK_pos T hj1 n (show 1 ≤ m + 1 by omega) hmj
    have hlb : 0 < Real.log (T.k n m / T.k n (m + 1)) := by
      by_contra h; push Not at h; nlinarith
    have ham' : T.k n m ≤ T.k n S.a := stepK_antitone T n ha1 ham
    intro i
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · simp only [transDataR, Cut.unitsData, stepSR, Fin.append_left]
      have h0 := (hn l).1
      have hs := S.s_pos n l
      rw [Real.log_div hs.ne' hkp.ne']
      rw [Real.log_div hs.ne' hka.ne'] at h0
      rw [Real.log_div hkb.ne' hkp.ne'] at hlb
      have := Real.log_le_log hkb ham'
      linarith
    · simp only [transDataR, Cut.unitsData, stepSR, Fin.append_right]
      exact hlb
  -- band choice
  obtain ⟨θ, ⟨hθ1, hθ2⟩, hdich⟩ := exists_band_dichotomy (fun n => (transDataR Sel hm n).x)
    (fun n => (transDataR Sel hm n).T) hTpos (a₀ := 1 / 8 + (2 * (S.a : ℝ) - 1) / (16 * j))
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
  have hfit := Filter.eventually_all.2 fun l => eventually_seed_fitsR Sel hm ham hmj hbj hwin hνθ l
  obtain ⟨ε, hε0, hεlim, hεadd⟩ := hadd θ hθlo hθhi
  refine ⟨θ, hθlo, hθhi, c, c₁, C₂, ε, ?_⟩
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
      ε_nonneg := hε0
      ε_tendsto := hεlim
      smalladd := ?_ }
  · filter_upwards [hdich, hfar, hold, hfit, hcev] with n hdn hfn hon hfitn hcn
    have hγ := T.γ_pos n
    have hka := stepK_pos T hj1 n ha1 S.a_le_j
    have hkb := stepK_pos T hj1 n (show 1 ≤ m by omega) hmj.le
    have hkp := stepK_pos T hj1 n (show 1 ≤ m + 1 by omega) hmj
    have ham' : T.k n m ≤ T.k n S.a := stepK_antitone T n ha1 ham
    have hpa : T.k n (m + 1) ≤ T.k n S.a := stepK_antitone T n ha1 (by omega)
    refine
      { Tm_le := fun i => ?_
        V_meas := Cut.CutData.measurable_rescale (V_admissible T n).1 _ _
        V_nonneg := fun y => rescale_nonneg' (V_admissible T n).2.1 _ _ y
        K_meas := fun i => (measurableSet_stepKR Sel hm n i).const_smul₀ _
        K_sub := fun i => ?_
        dich := hdn
        farprice := hfn }
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · simp only [transDataR, Cut.unitsData, stepSR, Fin.append_left]
        have hs := S.s_pos n l
        have h0 := (hon l).1
        rw [Real.log_div hs.ne' hka.ne', sub_nonneg] at h0
        have hsa : T.k n S.a ≤ S.s n l := by
          have := Real.exp_le_exp.2 h0
          rwa [Real.exp_log hka, Real.exp_log hs] at this
        exact Real.log_le_log (div_pos hkb hkp)
          (div_le_div_of_nonneg_right (ham'.trans hsa) hkp.le)
      · simp only [transDataR, Cut.unitsData, stepSR, Fin.append_right, le_refl]
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · simp only [transDataR, Cut.unitsData, stepKR, stepXR, stepSR, Fin.append_left, Cut.physA]
        refine (Set.smul_set_mono (oldProt_subset S n l)).trans ?_
        have hs := S.s_pos n l
        refine smul_closedBall_old_sub hkp hs (S.X n l) hgapθ (hon l).1 ?_ (hon l).2 hθS0.le
        exact Real.log_le_log (div_pos hs hka) (div_le_div_of_nonneg_left hs.le hkp hpa)
      · simp only [transDataR, Cut.unitsData, stepKR, stepXR, stepSR, Fin.append_right, Cut.physA]
        exact (Set.smul_set_mono (newProt_subset Sel n (Sel.ret hm l))).trans
          (smul_closedBall_new_sub hkp _ (hfitn l))
  · exact hεadd

/-- The closed cut domain of the transition (closed component discs), in units of `k₊`. -/
def cutClosedR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (θ σ : ℝ) (n : ℕ) : Set Plane :=
  ⋃ i, closedBall ((transDataR Sel hm n).x
      (Cut.cen (Cut.edgeGraph (transDataR Sel hm n).x (transDataR Sel hm n).T θ σ) (transDataR Sel hm n).T i))
    (2 * Cut.physA (transDataR Sel hm n).T θ
      (Cut.cen (Cut.edgeGraph (transDataR Sel hm n).x (transDataR Sel hm n).T θ σ) (transDataR Sel hm n).T i))

lemma dom_subset_cutClosedR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (θ σ : ℝ) (n : ℕ) :
    (transDataR Sel hm n).dom θ σ ⊆ cutClosedR Sel hm θ σ n :=
  Set.iUnion_mono fun _ => ball_subset_closedBall

/-- The next exterior, in normalized units: the complement of the closed cut domain. -/
def nextΩR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (θ σ : ℝ) (n : ℕ) : Set Plane :=
  {x | T.k n (m + 1) • x ∉ cutClosedR Sel hm θ σ n}

lemma isClosed_cutClosedR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (θ σ : ℝ) (n : ℕ) :
    IsClosed (cutClosedR Sel hm θ σ n) :=
  isClosed_iUnion_of_finite fun _ => isClosed_closedBall

lemma measurableSet_nextΩR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (θ σ : ℝ) (n : ℕ) :
    MeasurableSet (nextΩR Sel hm θ σ n) :=
  ((isClosed_cutClosedR Sel hm θ σ n).measurableSet.compl).preimage (measurable_const_smul _)

lemma nextΩ_compl_bddR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (θ σ : ℝ) (n : ℕ) (hk : 0 < T.k n (m + 1)) :
    Bornology.IsBounded (nextΩR Sel hm θ σ n)ᶜ := by
  have hdom : Bornology.IsBounded (cutClosedR Sel hm θ σ n) :=
    Bornology.isBounded_iUnion.2 fun _ => isBounded_closedBall
  have : (nextΩR Sel hm θ σ n)ᶜ = (T.k n (m + 1))⁻¹ • (cutClosedR Sel hm θ σ n) := by
    ext x
    simp only [nextΩR, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not,
      Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hk.ne'), inv_inv]
  rw [this]
  exact hdom.smul₀ _

/-- A point of the next exterior lies outside every primitive ball:
`s_i |x - X_i| > e^{θ log(s_i/k₊)}`. -/
lemma clearance_of_nextΩR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) {θ σ : ℝ} (n : ℕ) (hk : 0 < T.k n (m + 1))
    (hs : ∀ i, 0 < stepSR Sel hm n i)
    (hprim : ∀ i, closedBall ((transDataR Sel hm n).x i) (Cut.physA (transDataR Sel hm n).T θ i) ⊆
      Cut.compDisc (transDataR Sel hm n).x (transDataR Sel hm n).T θ σ i)
    {x : Plane} (hx : x ∈ nextΩR Sel hm θ σ n) (i : Fin (S.npole + (m + 1 - S.a))) :
    Real.exp (θ * Real.log (stepSR Sel hm n i / T.k n (m + 1))) <
      stepSR Sel hm n i * ‖x - stepXR Sel hm n i‖ := by
  have hnot : T.k n (m + 1) • x ∉ closedBall ((transDataR Sel hm n).x i)
      (Cut.physA (transDataR Sel hm n).T θ i) := fun h =>
    hx (Set.mem_iUnion.2 ⟨i, ball_subset_closedBall (hprim i h)⟩)
  rw [mem_closedBall, not_le] at hnot
  have hnat := Cut.natDist_units hk hs i x (X := stepXR Sel hm n)
  have hH : Real.exp (θ * Real.log (stepSR Sel hm n i / T.k n (m + 1))) =
      Cut.nat_s (transDataR Sel hm n).T i * Cut.physA (transDataR Sel hm n).T θ i := by
    simp only [Cut.nat_s, Cut.physA, transDataR, Cut.unitsData]
    rw [← Real.exp_add]; congr 1; ring
  rw [hH, ← dist_eq_norm, ← hnat]
  unfold Cut.natDist
  exact mul_lt_mul_of_pos_left hnot (Cut.nat_s_pos _)

/-- The extent of the next cut: its complement lies in the component discs, of physical radius
`2 e^{θ log(s_c/k₊)} / s_c` about the slowest centres. -/
lemma extent_of_nextΩR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) {θ σ : ℝ} (n : ℕ) (hk : 0 < T.k n (m + 1))
    (hs : ∀ i, 0 < stepSR Sel hm n i) :
    (nextΩR Sel hm θ σ n)ᶜ ⊆ ⋃ i, closedBall (stepXR Sel hm n i)
      (2 * Real.exp (θ * Real.log (stepSR Sel hm n i / T.k n (m + 1))) / stepSR Sel hm n i) := by
  intro x hx
  simp only [nextΩR, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
  set c := Cut.cen (Cut.edgeGraph (transDataR Sel hm n).x (transDataR Sel hm n).T θ σ) (transDataR Sel hm n).T i
  refine Set.mem_iUnion.2 ⟨c, ?_⟩
  rw [mem_closedBall] at hi
  rw [mem_closedBall]
  have hxc : (transDataR Sel hm n).x c = T.k n (m + 1) • stepXR Sel hm n c := rfl
  rw [hxc, dist_smul₀, Real.norm_eq_abs, abs_of_pos hk] at hi
  have hA : Cut.physA (transDataR Sel hm n).T θ c * T.k n (m + 1) / T.k n (m + 1) =
      Cut.physA (transDataR Sel hm n).T θ c := by field_simp
  have hH : 2 * Real.exp (θ * Real.log (stepSR Sel hm n c / T.k n (m + 1))) / stepSR Sel hm n c =
      2 * Cut.physA (transDataR Sel hm n).T θ c / T.k n (m + 1) := by
    have hsc := hs c
    have e : Real.exp (θ * Real.log (stepSR Sel hm n c / T.k n (m + 1))) =
        Real.exp ((θ - 1) * Real.log (stepSR Sel hm n c / T.k n (m + 1))) *
          (stepSR Sel hm n c / T.k n (m + 1)) := by
      rw [← Real.exp_log (div_pos hsc hk), ← Real.exp_add, Real.log_exp]; congr 1; ring
    simp only [Cut.physA, transDataR, Cut.unitsData]
    rw [e]
    field_simp
  rw [hH, dist_eq_norm, le_div_iff₀ hk, ← dist_eq_norm, mul_comm]
  exact hi

/-- The next exterior lies in the old one, once the protected sets cover the old cut and lie in
the component discs. -/
lemma nextΩ_subsetR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) {θ σ ν C₁ C₂ : ℝ} (n : ℕ)
    (H : (transDataR Sel hm n).Hyp θ σ ν C₁ C₂) (hν : 0 ≤ ν) (hT : ∀ i, 0 ≤ (transDataR Sel hm n).T i)
    (hprim : ∀ i, closedBall ((transDataR Sel hm n).x i) (Cut.physA (transDataR Sel hm n).T θ i) ⊆
      Cut.compDisc (transDataR Sel hm n).x (transDataR Sel hm n).T θ σ i)
    (hcov : (S.Ω n)ᶜ ⊆ ⋃ l, stepKR Sel hm n l) :
    nextΩR Sel hm θ σ n ⊆ S.Ω n := by
  intro x hx
  by_contra hxΩ
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hxΩ)
  have hK : T.k n (m + 1) • x ∈ (transDataR Sel hm n).K i := Set.smul_mem_smul_set hi
  have hball := H.K_sub i hK
  have hle : Cut.physA (transDataR Sel hm n).T θ i * Real.exp (-ν * (transDataR Sel hm n).T i) ≤
      Cut.physA (transDataR Sel hm n).T θ i := by
    have : Real.exp (-ν * (transDataR Sel hm n).T i) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [hT i])
    exact mul_le_of_le_one_right (Cut.physA_pos _).le this
  have hcb : T.k n (m + 1) • x ∈ closedBall ((transDataR Sel hm n).x i)
      (Cut.physA (transDataR Sel hm n).T θ i) :=
    mem_closedBall.2 ((mem_ball.1 hball).le.trans hle)
  exact hx (Set.mem_iUnion.2 ⟨i, ball_subset_closedBall (hprim i hcb)⟩)

/-- **The price of the next exterior** (`exterior_price` at `a' = m + 1`), from (deepfar) at
the native distance `y = e^{θ log(k_b/k₊)}` of the next exterior from every retained site. -/
theorem exterior_price_nextR (hj : 2 ≤ j) (S : GroupStage T) (Sel : GroupSeeds T S b) {m : ℕ}
    (hm : m ≤ b) (ham : S.a ≤ m) (hmj : m < j) (hF : RetDeepFar Sel hm) {θ σ : ℝ} (hθ : 0 < θ)
    (hgap : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), c ≤ T.γ n * Real.log (T.k n m / T.k n (m + 1)))
    (hgeo : ∀ᶠ n in (𝔘 : Filter ℕ), nextΩR Sel hm θ σ n ⊆ S.Ω n ∧
      (∀ x ∈ nextΩR Sel hm θ σ n, ∀ i, Real.exp (θ * Real.log (stepSR Sel hm n i / T.k n (m + 1))) <
        stepSR Sel hm n i * ‖x - stepXR Sel hm n i‖) ∧ ∀ i, T.k n m ≤ stepSR Sel hm n i) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      (L j (T.γ n)).toReal * potInt (T.γ n) (T.V n) (nextΩR Sel hm θ σ n) ≤
        ∑ i ∈ Finset.Icc (m + 1) j, T.k n i ^ Exps.r (T.γ n) + ε * T.k n (m + 1) ^ Exps.r (T.γ n) := by
  intro ε hε
  obtain ⟨c, hc, hcev⟩ := hgap
  obtain ⟨C, hC⟩ := hF
  have hj1 : 1 ≤ j := by omega
  have ha1 := S.one_le_a
  -- `Tm = log(k_b/k₊) → ∞`
  have hTm : Tendsto (fun n => Real.log (T.k n m / T.k n (m + 1))) (𝔘 : Filter ℕ) atTop := by
    have hinv : Tendsto (fun n => c * (T.γ n)⁻¹) (𝔘 : Filter ℕ) atTop :=
      (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
        ⟨T.γ_lim, Eventually.of_forall T.γ_pos⟩)).const_mul_atTop hc
    refine tendsto_atTop_mono' _ ?_ hinv
    filter_upwards [hcev] with n hn
    rw [← div_eq_mul_inv, div_le_iff₀ (T.γ_pos n)]; linarith
  have hexp := (tendsto_exp_div_sub hθ).comp hTm
  have hK : ∀ᶠ n in (𝔘 : Filter ℕ), Real.log (max C 0 / ε + 1) ≤
      Real.exp (θ * Real.log (T.k n m / T.k n (m + 1))) / 8 -
        2 * Real.log (T.k n m / T.k n (m + 1)) := hexp.eventually_ge_atTop _
  have hy : ∀ᶠ n in (𝔘 : Filter ℕ), (T.γ n)⁻¹ ^ 2 ≤ Real.exp (θ * Real.log (T.k n m / T.k n (m + 1))) := by
    have hinv : Tendsto (fun n => (T.γ n)⁻¹) (𝔘 : Filter ℕ) atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
        ⟨T.γ_lim, Eventually.of_forall T.γ_pos⟩)
    filter_upwards [Cut.eventually_pow_le_exp hinv 2 (mul_pos hθ hc) one_pos, hcev] with n hn hcn
    refine hn.trans ?_
    rw [one_mul]
    apply Real.exp_le_exp.2
    have hγ := T.γ_pos n
    have : c * (T.γ n)⁻¹ ≤ Real.log (T.k n m / T.k n (m + 1)) := by
      rw [← div_eq_mul_inv, div_le_iff₀ hγ]; linarith
    nlinarith
  filter_upwards [hC, hgeo, hK, hy, hcev, eventually_γ_le_one T] with n hn hgn hKn hyn hcn hγ1
  obtain ⟨hsubΩ, hclear, hsb⟩ := hgn
  have hγ := T.γ_pos n
  have hkb := stepK_pos T hj1 n (show 1 ≤ m by omega) hmj.le
  have hkp := stepK_pos T hj1 n (show 1 ≤ m + 1 by omega) hmj
  set Tm := Real.log (T.k n m / T.k n (m + 1))
  set y := Real.exp (θ * Tm)
  have hTm0 : 0 ≤ Tm := by
    by_contra h; push Not at h; nlinarith
  -- the next exterior is deep
  have hdeepset : nextΩR Sel hm θ σ n ⊆ retDeepSet S Sel hm n y := by
    intro x hx
    have hmono : ∀ i, y ≤ Real.exp (θ * Real.log (stepSR Sel hm n i / T.k n (m + 1))) := by
      intro i
      apply Real.exp_le_exp.2
      apply mul_le_mul_of_nonneg_left _ hθ.le
      exact Real.log_le_log (div_pos hkb hkp) (div_le_div_of_nonneg_right (hsb i) hkp.le)
    refine ⟨hsubΩ hx, fun l => ?_, fun l => ?_⟩
    · have := (hmono (Fin.castAdd _ l)).trans (hclear x hx (Fin.castAdd _ l)).le
      simpa [stepSR, stepXR] using this
    · have := (hmono (Fin.natAdd _ l)).trans (hclear x hx (Fin.natAdd _ l)).le
      simpa [stepSR, stepXR, seedX, GroupSeeds.X] using this
  have hbound := hn y hyn _ (measurableSet_nextΩR Sel hm θ σ n) hdeepset
  -- the deep error is at most `ε k₊^r`
  have hsmall : C * T.k n m ^ Exps.r (T.γ n) * Real.exp (-(y / 8)) ≤
      ε * T.k n (m + 1) ^ Exps.r (T.γ n) := by
    have hkr : T.k n m ^ Exps.r (T.γ n) = T.k n (m + 1) ^ Exps.r (T.γ n) * Real.exp (2 * T.γ n * Tm) := by
      unfold Exps.r
      rw [show 2 * T.γ n * Tm = Tm * (2 * T.γ n) by ring, Real.exp_mul,
        Real.exp_log (div_pos hkb hkp), Real.div_rpow hkb.le hkp.le]
      field_simp
    rw [hkr]
    have hp : 0 < T.k n (m + 1) ^ Exps.r (T.γ n) := Real.rpow_pos_of_pos hkp _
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
    calc C * (T.k n (m + 1) ^ Exps.r (T.γ n) * Real.exp (2 * T.γ n * Tm)) * Real.exp (-(y / 8))
        ≤ max C 0 * (T.k n (m + 1) ^ Exps.r (T.γ n) * (Real.exp (2 * T.γ n * Tm) *
            Real.exp (-(y / 8)))) := by
          have := le_max_left C 0
          have : 0 ≤ T.k n (m + 1) ^ Exps.r (T.γ n) * (Real.exp (2 * T.γ n * Tm) *
              Real.exp (-(y / 8))) := by positivity
          nlinarith
      _ ≤ max C 0 * (T.k n (m + 1) ^ Exps.r (T.γ n) * (max C 0 / ε + 1)⁻¹) := by
          gcongr
      _ = T.k n (m + 1) ^ Exps.r (T.γ n) * (max C 0 * (max C 0 / ε + 1)⁻¹) := by ring
      _ ≤ T.k n (m + 1) ^ Exps.r (T.γ n) * ε := mul_le_mul_of_nonneg_left h3 hp.le
      _ = ε * T.k n (m + 1) ^ Exps.r (T.γ n) := by ring
  -- convert to the Bochner form
  have hint : Integrable (fun x => T.V n x ^ Exps.p (T.γ n)) :=
    integrable_pow_of_admissible hγ (V_admissible T n)
  have hpot : ∫⁻ x in nextΩR Sel hm θ σ n, ENNReal.ofReal (T.V n x) ^ (1 + T.γ n) =
      ENNReal.ofReal (potInt (T.γ n) (T.V n) (nextΩR Sel hm θ σ n)) := by
    unfold potInt
    rw [ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (Eventually.of_forall fun x => Real.rpow_nonneg ((V_admissible T n).2.1 x) _)]
    exact setLIntegral_congr_fun (measurableSet_nextΩR Sel hm θ σ n) fun x _ =>
      ENNReal.ofReal_rpow_of_nonneg ((V_admissible T n).2.1 x) (by linarith)
  rw [hpot, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hbound
  have hR : 0 ≤ ∑ i ∈ Finset.Icc (m + 1) j, T.k n i ^ Exps.r (T.γ n) +
      C * T.k n m ^ Exps.r (T.γ n) * Real.exp (-(y / 8)) ∨ True := Or.inr trivial
  clear hR
  have hfin := (ENNReal.ofReal_le_ofReal_iff' ).1 hbound
  rcases hfin with h | h
  · linarith
  · have hsum0 : 0 ≤ ∑ i ∈ Finset.Icc (m + 1) j, T.k n i ^ Exps.r (T.γ n) :=
      Finset.sum_nonneg fun i _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _
    have hpot0 : 0 ≤ (L j (T.γ n)).toReal * potInt (T.γ n) (T.V n) (nextΩR Sel hm θ σ n) :=
      mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun x =>
        Real.rpow_nonneg ((V_admissible T n).2.1 x) _)
    have : 0 ≤ ε * T.k n (m + 1) ^ Exps.r (T.γ n) := by positivity
    linarith

/-- **`(retainF)` for the next stage**: old fields by restriction from the old exterior, new
fields from the group fields; both summed over the retained sites of the next stage. -/
theorem retainF_nextR (hj : 2 ≤ j) (S : GroupStage T) (Sel : GroupSeeds T S b) {m : ℕ}
    (hm : m ≤ b) (ham : S.a ≤ m) (hmj : m < j) (hR : RetRetainF Sel hm) {Ω' : ℕ → Set Plane}
    (hwin : ∃ Cw, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a b,
      T.k n i ∈ groupWindow (T.γ n) (T.k n S.a) Cw)
    (hsub : ∀ᶠ n in (𝔘 : Filter ℕ), Ω' n ⊆ S.Ω n) :
    ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin (T.el n).M, (i : ℕ) + 1 < m + 1 →
      ∀ᵐ x ∂volume, x ∈ Ω' n →
        |elField (T.el n) i x| ≤ C * (T.el n).κ i ^ T.γ n *
          ∑ l ∈ Finset.univ.filter (fun l => stepSR Sel hm n l ≤ (T.el n).κ i ∧
              (T.el n).κ i ^ Exps.r (T.γ n) ≤ C * stepSR Sel hm n l ^ Exps.r (T.γ n)),
            Real.exp (-((T.el n).κ i * ‖x - stepXR Sel hm n l‖ / 4)) := by
  obtain ⟨C₀, hC₀⟩ := S.retainF
  obtain ⟨C₁, hC₁⟩ := hR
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
        ∑ l ∈ Finset.univ.filter (fun l => stepSR Sel hm n l ≤ (T.el n).κ i ∧
          (T.el n).κ i ^ Exps.r (T.γ n) ≤ C * stepSR Sel hm n l ^ Exps.r (T.γ n)),
          Real.exp (-((T.el n).κ i * ‖x - stepXR Sel hm n l‖ / 4)) := by
      refine (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)).trans
        (sum_le_of_embedding (⟨Fin.castAdd _, Fin.castAdd_injective _ _⟩ :
          Fin S.npole ↪ Fin (S.npole + (m + 1 - S.a)))
          (Finset.univ.filter (fun l => S.s n l ≤ (T.el n).κ i ∧
            (T.el n).κ i ^ Exps.r (T.γ n) ≤ C₀ * S.s n l ^ Exps.r (T.γ n))) _
          (fun l => Real.exp (-((T.el n).κ i * ‖x - stepXR Sel hm n l‖ / 4)))
          (fun _ => (Real.exp_pos _).le) (fun l hl => ?_))
      · simp [stepXR]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        simp only [Function.Embedding.coeFn_mk, stepSR, Fin.append_left]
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
    have hkb := stepK_pos T hj1 n (show 1 ≤ m by omega) hmj.le
    have hka := stepK_pos T hj1 n ha1 S.a_le_j
    have hin : ∀ l : Fin (m + 1 - S.a), stepSR Sel hm n (Fin.natAdd _ l) ≤ (T.el n).κ i ∧
        (T.el n).κ i ^ Exps.r (T.γ n) ≤ C * stepSR Sel hm n (Fin.natAdd _ l) ^ Exps.r (T.γ n) := by
      intro l
      simp only [stepSR, Fin.append_right]
      rw [hκi]
      refine ⟨stepK_antitone T n (by omega) (by omega), ?_⟩
      have hmem := (hwn m (Finset.mem_Icc.2 ⟨ham, hm⟩)).1
      have hle : T.k n ((i : ℕ) + 1) ≤ T.k n m * Real.exp (Cw / T.γ n) := by
        have h1' : T.k n ((i : ℕ) + 1) ≤ T.k n S.a := stepK_antitone T n ha1 hai
        have h2' : T.k n S.a ≤ T.k n m * Real.exp (Cw / T.γ n) := by
          have := mul_le_mul_of_nonneg_right hmem (Real.exp_pos (Cw / T.γ n)).le
          rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
        exact h1'.trans h2'
      have hpow := Real.rpow_le_rpow (Real.sqrt_nonneg _) hle hr0
      rw [Real.mul_rpow hkb.le (Real.exp_pos _).le, ← Real.exp_mul] at hpow
      refine hpow.trans ?_
      rw [mul_comm (T.k n m ^ _)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hkb.le _)
      refine (Real.exp_le_exp.2 ?_).trans hCwC
      unfold Exps.r
      have : Cw / T.γ n * (2 * T.γ n) = 2 * Cw := by field_simp
      rw [this]
      linarith [le_abs_self Cw]
    have hsum : ∑ l : Fin (m + 1 - S.a),
        Real.exp (-((T.el n).κ i * ‖x - Sel.X n (Sel.ret hm l)‖ / 4)) ≤
        ∑ l ∈ Finset.univ.filter (fun l => stepSR Sel hm n l ≤ (T.el n).κ i ∧
          (T.el n).κ i ^ Exps.r (T.γ n) ≤ C * stepSR Sel hm n l ^ Exps.r (T.γ n)),
          Real.exp (-((T.el n).κ i * ‖x - stepXR Sel hm n l‖ / 4)) := by
      refine (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)).trans
        (sum_le_of_embedding (⟨Fin.natAdd _, Fin.natAdd_injective _ _⟩ :
          Fin (m + 1 - S.a) ↪ Fin (S.npole + (m + 1 - S.a))) Finset.univ _
          (fun l => Real.exp (-((T.el n).κ i * ‖x - stepXR Sel hm n l‖ / 4)))
          (fun _ => (Real.exp_pos _).le) (fun l _ => ?_))
      · simp [stepXR, seedX, GroupSeeds.X]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
        exact hin l
    have hκγ : 0 ≤ (T.el n).κ i ^ T.γ n := Real.rpow_nonneg hκpos.le _
    calc |elField (T.el n) i x| ≤ C₁ * (T.el n).κ i ^ T.γ n * _ := hb
      _ ≤ C * (T.el n).κ i ^ T.γ n * _ := by gcongr
      _ ≤ _ := by gcongr

/-- `disc_sub`: each closed component disc lies in the next cut. -/
lemma closedBall_subset_nextΩ_complR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (θ σ : ℝ) (n : ℕ)
    (hk : 0 < T.k n (m + 1)) (i : Fin (S.npole + (m + 1 - S.a))) :
    closedBall (stepXR Sel hm n
        (Cut.cen (Cut.edgeGraph (transDataR Sel hm n).x (transDataR Sel hm n).T θ σ) (transDataR Sel hm n).T i))
      (2 * Cut.physA (transDataR Sel hm n).T θ
        (Cut.cen (Cut.edgeGraph (transDataR Sel hm n).x (transDataR Sel hm n).T θ σ) (transDataR Sel hm n).T i) /
          T.k n (m + 1)) ⊆ (nextΩR Sel hm θ σ n)ᶜ := by
  intro y hy hyΩ
  apply hyΩ
  refine Set.mem_iUnion.2 ⟨i, ?_⟩
  rw [mem_closedBall] at hy ⊢
  have hxc : ∀ l, (transDataR Sel hm n).x l = T.k n (m + 1) • stepXR Sel hm n l := fun l => rfl
  rw [hxc, dist_smul₀, Real.norm_eq_abs, abs_of_pos hk]
  rw [le_div_iff₀ hk] at hy
  linarith

/-- The piece of the next cut assigned to site `i`, in normalized units. -/
def addPhysR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (θ σ : ℝ) (n : ℕ) (i : Fin (S.npole + (m + 1 - S.a))) :
    Plane → ℝ :=
  {x | T.k n (m + 1) • x ∈ Cut.assignSet (transDataR Sel hm n).x (transDataR Sel hm n).T θ σ
    (transDataR Sel hm n).K i}.indicator (T.V n)

lemma rescale_addPhysR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (θ σ : ℝ) (n : ℕ) (hk : 0 < T.k n (m + 1))
    (i : Fin (S.npole + (m + 1 - S.a))) (hs : 0 < stepSR Sel hm n i) :
    rescale (stepSR Sel hm n i) (stepXR Sel hm n i) (addPhysR Sel hm θ σ n i) =
      (transDataR Sel hm n).Zbar θ σ i := by
  ext z
  simp only [Cut.CutData.Zbar, Cut.CutData.Z, rescale, addPhysR, transDataR, Cut.unitsData,
    Cut.nat_s]
  rw [Real.exp_log (div_pos hs hk)]
  have hp : T.k n (m + 1) • (stepXR Sel hm n i + (stepSR Sel hm n i)⁻¹ • z) =
      T.k n (m + 1) • stepXR Sel hm n i + (stepSR Sel hm n i / T.k n (m + 1))⁻¹ • z := by
    rw [smul_add, smul_smul, inv_div]
    congr 2
  have harg : (0 : Plane) + (T.k n (m + 1))⁻¹ • (T.k n (m + 1) • stepXR Sel hm n i +
      (stepSR Sel hm n i / T.k n (m + 1))⁻¹ • z) = stepXR Sel hm n i + (stepSR Sel hm n i)⁻¹ • z := by
    rw [zero_add, ← hp, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
  classical
  unfold Set.indicator
  simp only [Set.mem_ofPred_eq, hp]
  split_ifs
  · simp only [rescale]
    rw [harg]
    field_simp
  · simp
lemma addPhys_nonnegR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (θ σ : ℝ) (n : ℕ) (i) (x : Plane) :
    0 ≤ addPhysR Sel hm θ σ n i x := indicator_nonneg'' (V_admissible T n).2.1 _ x

lemma measurableSet_addPhys_setR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (θ σ : ℝ) (n : ℕ)
    (i : Fin (S.npole + (m + 1 - S.a))) :
    MeasurableSet {x | T.k n (m + 1) • x ∈ Cut.assignSet (transDataR Sel hm n).x (transDataR Sel hm n).T
      θ σ (transDataR Sel hm n).K i} :=
  (Cut.measurableSet_assignSet (fun l => (measurableSet_stepKR Sel hm n l).const_smul₀ _) i).preimage
    (measurable_const_smul _)

lemma integrable_addPhys_powR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (θ σ : ℝ) (n : ℕ)
    (i : Fin (S.npole + (m + 1 - S.a))) {s : ℝ} (hs : s ≠ 0) (X : Plane) :
    Integrable fun x => rescale s X (addPhysR Sel hm θ σ n i) x ^ Exps.p (T.γ n) :=
  integrable_rescale_pow (addPhys_nonnegR Sel hm θ σ n i)
    (integrable_indicator_pow (T.γ_pos n) (integrable_pow_of_admissible (T.γ_pos n)
      (V_admissible T n)) (measurableSet_addPhys_setR Sel hm θ σ n i)) hs X

/-- **(zadd) for the assigned pieces of the next cut**, in the native coordinates of each site. -/
theorem addPhys_zaddR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) {θ σ ν c c₁ C₁ C₂ : ℝ} {ε : ℕ → ℝ}
    (h : Cut.CutSeqHyp (𝔘 : Filter ℕ) (transDataR Sel hm) θ σ ν c c₁ C₁ C₂ ε)
    (hk : ∀ n, 0 < T.k n (m + 1)) (hpos : ∀ n i, 0 < stepSR Sel hm n i) :
    (∀ e > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
      lpNorm (T.γ n) (rescale (stepSR Sel hm n i) (stepXR Sel hm n i) (addPhysR Sel hm θ σ n i)) ≤
        e * T.γ n) ∧
    (∀ e > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, ∫⁻ x, ENNReal.ofReal (addPhysR Sel hm θ σ n i x *
      (1 + T.γ n * Real.log (2 + stepSR Sel hm n i * ‖x - stepXR Sel hm n i‖)) ^ 2) ≤
        ENNReal.ofReal (e * T.γ n)) := by
  constructor
  · intro e he
    refine Filter.eventually_all.2 fun i => ?_
    obtain ⟨B, hBt, hBev⟩ := h.cut_zadd_norm i
    have hsmall : ∀ᶠ n in (𝔘 : Filter ℕ), B n / T.γ n < e := hBt.eventually (gt_mem_nhds he)
    filter_upwards [hBev, hsmall] with n hn hsn
    have hγ := T.γ_pos n
    have hmeas : Measurable (rescale (stepSR Sel hm n i) (stepXR Sel hm n i) (addPhysR Sel hm θ σ n i)) :=
      Cut.CutData.measurable_rescale ((V_admissible T n).1.indicator
        (measurableSet_addPhys_setR Sel hm θ σ n i)) _ _
    have hle := lpNorm_le_of_eLpNorm hγ hmeas
      (rescale_nonneg' (addPhys_nonnegR Sel hm θ σ n i) _ _)
      (integrable_addPhys_powR Sel hm θ σ n i (hpos n i).ne' _)
      (B := B n) (by rw [rescale_addPhysR Sel hm θ σ n (hk n) i (hpos n i)]; exact hn)
    refine hle.trans (max_le ?_ (by positivity))
    rw [div_lt_iff₀ hγ] at hsn
    linarith
  · intro e he
    refine Filter.eventually_all.2 fun i => ?_
    obtain ⟨B, hBt, hBev⟩ := h.cut_zadd_moment i
    have hsmall : ∀ᶠ n in (𝔘 : Filter ℕ), B n / T.γ n < e := hBt.eventually (gt_mem_nhds he)
    filter_upwards [hBev, hsmall] with n hn hsn
    have hγ := T.γ_pos n
    rw [← lintegral_rescale_weight (hpos n i), rescale_addPhysR Sel hm θ σ n (hk n) i (hpos n i)]
    refine hn.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_lt_iff₀ hγ] at hsn
    linarith

open Classical in
/-- The next exterior, patched on a `𝔘`-null set of indices: `nextΩR` where `P n` holds (the
indices on which the cut construction is valid), the whole plane elsewhere. -/
def stepΩR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (θ σ : ℝ) (P : ℕ → Prop) (n : ℕ) :
    Set Plane :=
  if P n then nextΩR Sel hm θ σ n else Set.univ

lemma stepΩ_of_goodR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (θ σ : ℝ) {P : ℕ → Prop} {n : ℕ} (hn : P n) :
    stepΩR Sel hm θ σ P n = nextΩR Sel hm θ σ n := by
  classical
  simp [stepΩR, hn]

lemma stepΩ_of_badR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (θ σ : ℝ) {P : ℕ → Prop} {n : ℕ} (hn : ¬ P n) :
    stepΩR Sel hm θ σ P n = Set.univ := by
  classical
  simp [stepΩR, hn]

lemma measurableSet_stepΩR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (θ σ : ℝ) (P : ℕ → Prop) (n : ℕ) :
    MeasurableSet (stepΩR Sel hm θ σ P n) := by
  by_cases hn : P n
  · rw [stepΩ_of_goodR Sel hm θ σ hn]; exact measurableSet_nextΩR Sel hm θ σ n
  · rw [stepΩ_of_badR Sel hm θ σ hn]; exact MeasurableSet.univ

/-- The indices on which the cut construction of the transition is valid: the hypotheses of
Prop. `cut` hold, the protected sets cover the old cut, the edge graph is the fixed graph `G`,
primitive balls lie in their component discs, component discs are well separated
(`e^{σ min T} ≥ 4`), all depths are nonnegative and `γ ≤ 1`. -/
def TransGoodR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (θ σ ν C₁ C₂ : ℝ)
    (G : SimpleGraph (Fin (S.npole + (m + 1 - S.a)))) (n : ℕ) : Prop :=
  (transDataR Sel hm n).Hyp θ σ ν C₁ C₂ ∧ (S.Ω n)ᶜ ⊆ ⋃ l, stepKR Sel hm n l ∧
    Cut.edgeGraph (transDataR Sel hm n).x (transDataR Sel hm n).T θ σ = G ∧
    (∀ i, closedBall ((transDataR Sel hm n).x i) (Cut.physA (transDataR Sel hm n).T θ i) ⊆
      Cut.compDisc (transDataR Sel hm n).x (transDataR Sel hm n).T θ σ i) ∧
    (∀ i i', 4 ≤ Real.exp (σ * min ((transDataR Sel hm n).T i) ((transDataR Sel hm n).T i'))) ∧
    (∀ i, 0 ≤ (transDataR Sel hm n).T i) ∧ T.γ n ≤ 1

/-- **The valid indices of the transition**: some edge graph `G` is the edge graph of the
transition `𝔘`-eventually, and then all the facts of `TransGoodR` hold `𝔘`-eventually. -/
theorem exists_transGoodR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) {θ σ ν c c₁ C₁ C₂ : ℝ} {ε : ℕ → ℝ}
    (h : Cut.CutSeqHyp (𝔘 : Filter ℕ) (transDataR Sel hm) θ σ ν c c₁ C₁ C₂ ε) :
    ∃ G : SimpleGraph (Fin (S.npole + (m + 1 - S.a))),
      ∀ᶠ n in (𝔘 : Filter ℕ), TransGoodR Sel hm θ σ ν C₁ C₂ G n := by
  obtain ⟨G, hG⟩ := Ultrafilter.eventually_exists_iff.1
    (Eventually.of_forall fun n => ⟨Cut.edgeGraph (transDataR Sel hm n).x (transDataR Sel hm n).T θ σ, rfl⟩ :
      ∀ᶠ n in (𝔘 : Filter ℕ), ∃ G : SimpleGraph (Fin (S.npole + (m + 1 - S.a))),
        Cut.edgeGraph (transDataR Sel hm n).x (transDataR Sel hm n).T θ σ = G)
  refine ⟨G, ?_⟩
  filter_upwards [h.hyp, compl_subset_stepKR Sel hm, hG, h.cut_primitive_subset, h.eventually_regime]
    with n hH hcov hGn hprim hR
  refine ⟨hH, hcov, hGn, hprim, fun i i' => hR.four_le.trans (h.exp_min_ge hH i i'),
    fun i => hR.Tm_nonneg.trans (hH.Tm_le i), hR.γ_le⟩

/-- The small-addition sequence tends to zero (also for the last group, `b = j`). -/
theorem tendsto_smallEps_le (Sel : GroupSeeds T S b) (hbj : b ≤ j) (hab : S.a ≤ b)
    (hwin : ∃ Cw, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a b,
      T.k n i ∈ groupWindow (T.γ n) (T.k n S.a) Cw) :
    Tendsto (smallEps Sel) (𝔘 : Filter ℕ) (𝓝 0) := by
  obtain ⟨Cw, hCw⟩ := hwin
  have ha1 := S.one_le_a
  have hj1 : 1 ≤ j := by omega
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
    have hkb := stepK_pos T hj1 n (show 1 ≤ b by omega) hbj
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

/-- A seed radius in units of a slower momentum: `k_j R_l ≤ e^{(v_l - γ log(P_l/a_l) - 1/2)/γ}`
when `k_j ≤ k_{a+l}`. -/
lemma k_mul_seedR_le (Sel : GroupSeeds T S b) (hbj : b ≤ j) (n : ℕ) (l : Fin (b + 1 - S.a))
    (hk : T.k n j ≤ T.k n (S.a + l)) :
    T.k n j * seedR Sel n l ≤ Real.exp ((-(1 / 2) + Sel.sel.v n l -
      T.γ n * Real.log (Sel.sel.P n l / groupUnits T S.a n l)) / T.γ n) := by
  have hγ := T.γ_pos n
  have ha1 := S.one_le_a
  have hl := l.2
  have hka := stepK_pos T (by omega) n ha1 S.a_le_j
  have hkl := stepK_pos T (by omega) n (show 1 ≤ S.a + l by omega) (show S.a + (l : ℕ) ≤ j by omega)
  have hP := Sel.sel.P_pos n l
  have hu : 0 < groupUnits T S.a n l := div_pos hkl hka
  have e : Real.exp ((-(1 / 2) + Sel.sel.v n l -
      T.γ n * Real.log (Sel.sel.P n l / groupUnits T S.a n l)) / T.γ n) =
      refRadius (T.γ n) * Real.exp (Sel.sel.v n l / T.γ n) *
        (groupUnits T S.a n l / Sel.sel.P n l) := by
    rw [show (-(1 / 2) + Sel.sel.v n l - T.γ n * Real.log (Sel.sel.P n l / groupUnits T S.a n l)) /
        T.γ n = -(1 / (2 * T.γ n)) + Sel.sel.v n l / T.γ n +
          -Real.log (Sel.sel.P n l / groupUnits T S.a n l) by field_simp; ring,
      Real.exp_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (div_pos hP hu), inv_div]
    unfold refRadius; ring
  rw [e]
  unfold seedR
  have h1 : T.k n j / (Sel.sel.P n l * T.k n S.a) ≤ groupUnits T S.a n l / Sel.sel.P n l := by
    unfold groupUnits
    rw [div_div, mul_comm (T.k n S.a)]
    exact div_le_div_of_nonneg_right hk (by positivity)
  have h0 : 0 ≤ refRadius (T.γ n) * Real.exp (Sel.sel.v n l / T.γ n) := by
    unfold refRadius; positivity
  calc T.k n j * (refRadius (T.γ n) * Real.exp (Sel.sel.v n l / T.γ n) /
        (Sel.sel.P n l * T.k n S.a))
      = refRadius (T.γ n) * Real.exp (Sel.sel.v n l / T.γ n) *
          (T.k n j / (Sel.sel.P n l * T.k n S.a)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 h0

/-- Flatness after the last strict gap: `γ log(k_{m+1}/k_j) → 0`. -/
lemma tendsto_gamma_log_flat_tail (T : OptSeq j) {m : ℕ} (hmj : m < j)
    (hnostrict : ∀ m', m < m' → m' < j → ¬ T.StrictGap m') :
    Tendsto (fun n => T.γ n * Real.log (T.k n (m + 1) / T.k n j)) (𝔘 : Filter ℕ) (𝓝 0) := by
  have hj1 : 1 ≤ j := by omega
  have h := FinalAux.pow_div_tendsto T (show 1 ≤ m + 1 by omega)
    (fun b hb hbj => hnostrict b (by omega) hbj) (j - (m + 1)) (by omega)
  rw [show m + 1 + (j - (m + 1)) = j by omega] at h
  have h2 := h.log one_ne_zero
  rw [Real.log_one] at h2
  have h3 := (h2.div_const 2).neg
  simp only [zero_div, neg_zero] at h3
  refine h3.congr fun n => ?_
  have hkj := stepK_pos T hj1 n hj1 le_rfl
  have hkp := stepK_pos T hj1 n (show 1 ≤ m + 1 by omega) hmj
  rw [Real.log_rpow (div_pos hkj hkp), Exps.r, Real.log_div hkj.ne' hkp.ne',
    Real.log_div hkp.ne' hkj.ne']
  ring

/-- **(S1): the disc of a retained new site misses every shallow cell.** At the last positive gap
(`b = j`, strict gap at `m`, no strict gap in `(m, j)`), eventually the closed disc
`B̄(x_c, 2A_c)` (units of `k₊ = k_{m+1}`) of any retained new site `c` is disjoint from the
protected set `k₊ • newProt l` of every shallow selected site `l` (`m < a + l`). Paper l.461:
"Finite-depth discs have a retained finite centre, so the separation just proved makes them
disjoint from shallow seeds" (`GroupFieldsR.separation`, `γ log(k_{a+l}/k_j) → 0`). Discs of old
poles (infinite depth) may meet shallow cells; their price there is `Selection.price_small_ball`. -/
theorem shallow_disjoint_newDisc (hj : 2 ≤ j) (S : GroupStage T) (Sel : GroupSeeds T S j) {m : ℕ}
    (hm : m ≤ j) (ham : S.a ≤ m) (hmj : m < j) (F : GroupFieldsR S j m hm Sel)
    (hwin : ∃ Cw, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a j,
      T.k n i ∈ groupWindow (T.γ n) (T.k n S.a) Cw)
    (hgap : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), c ≤ T.γ n * Real.log (T.k n m / T.k n (m + 1)))
    (hnostrict : ∀ m', m < m' → m' < j → ¬ T.StrictGap m') {θ : ℝ} (hθ : θ < 1) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ (c : Fin (m + 1 - S.a)) (l : Fin (j + 1 - S.a)), m < S.a + l →
      Disjoint (closedBall ((transDataR Sel hm n).x (Fin.natAdd S.npole c))
          (2 * Cut.physA (transDataR Sel hm n).T θ (Fin.natAdd S.npole c)))
        (T.k n (m + 1) • newProt Sel n l) := by
  have ha1 := S.one_le_a
  have hj1 : 1 ≤ j := by omega
  obtain ⟨c₀, hc₀, hcev⟩ := hgap
  obtain ⟨Cw, hCw⟩ := hwin
  set δ : ℝ := min ((1 - θ) * c₀) (1 / 4) with hδdef
  have hδ0 : 0 < δ := lt_min (mul_pos (by linarith) hc₀) (by norm_num)
  have hδ1 : δ ≤ (1 - θ) * c₀ := min_le_left _ _
  have hδ2 : δ ≤ 1 / 4 := min_le_right _ _
  -- the separation of retained new sites from shallow sites
  have hsep : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ (c : Fin (m + 1 - S.a)) (l : Fin (j + 1 - S.a)),
      Sel.ret hm c ≠ l →
      2 * T.γ n * Real.log (1 / (T.k n j * (‖Sel.X n (Sel.ret hm c) - Sel.X n l‖ +
          Sel.R n (Sel.ret hm c) + Sel.R n l))) ≤
        Real.sqrt (Exps.r (T.γ n) * Real.log (T.k n (S.a + (Sel.ret hm c : ℕ)) / T.k n j) *
          (Exps.r (T.γ n) * Real.log (T.k n (S.a + l) / T.k n j))) + δ / 4 := by
    refine Filter.eventually_all.2 fun c => Filter.eventually_all.2 fun l => ?_
    by_cases h : Sel.ret hm c = l
    · exact Eventually.of_forall fun n h' => absurd h h'
    · exact (F.separation _ l h (δ / 4) (by positivity)).mono fun n hn _ => hn
  -- seed radii are `≤ e^{-1/(4γ)}` in units of `k_j`
  have hvP : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l : Fin (j + 1 - S.a),
      Sel.sel.v n l - T.γ n * Real.log (Sel.sel.P n l / groupUnits T S.a n l) < 1 / 4 := by
    refine Filter.eventually_all.2 fun l => ?_
    have := ((Sel.sel.one_scale l).v_lim.sub (tendsto_gamma_log_P_div Sel le_rfl ⟨Cw, hCw⟩ l))
    rw [sub_zero] at this
    exact this.eventually (gt_mem_nhds (by norm_num))
  have hfl := tendsto_gamma_log_flat_tail T hmj hnostrict
  have hfl' : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n * Real.log (T.k n (m + 1) / T.k n j) <
      δ ^ 2 / (64 * (|Cw| + 1)) := hfl.eventually (gt_mem_nhds (by positivity))
  have hγs : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n * Real.log 5 < δ / 4 :=
    (T.γ_lim.mul_const (Real.log 5)).eventually (gt_mem_nhds (by rw [zero_mul]; positivity))
  filter_upwards [hsep, hvP, hfl', hγs, hcev, hCw] with n hsn hvn hfn hγn hcn hwn c l hl
  have hγ := T.γ_pos n
  have hcl : (c : ℕ) + S.a < m + 1 := Nat.add_lt_of_lt_sub c.2
  have hll := l.2
  have hka := stepK_pos T hj1 n ha1 S.a_le_j
  have hkj := stepK_pos T hj1 n hj1 le_rfl
  have hkm := stepK_pos T hj1 n (show 1 ≤ m by omega) hmj.le
  have hkp := stepK_pos T hj1 n (show 1 ≤ m + 1 by omega) hmj
  have hjp : T.k n j ≤ T.k n (m + 1) := stepK_antitone T n (by omega) (by omega)
  have hkc : T.k n j ≤ T.k n (S.a + (Sel.ret hm c : ℕ)) :=
    stepK_antitone T n (by omega) (by simp; omega)
  have hkl : T.k n j ≤ T.k n (S.a + l) := stepK_antitone T n (by omega) (by omega)
  have hkl' : T.k n (S.a + l) ≤ T.k n (m + 1) := stepK_antitone T n (by omega) (by omega)
  set E := Real.exp (-(δ / T.γ n)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  -- the seed radii
  have hRl : T.k n j * seedR Sel n l ≤ E := by
    refine (k_mul_seedR_le Sel le_rfl n l hkl).trans (Real.exp_le_exp.2 ?_)
    rw [div_le_iff₀ hγ]
    have : -(δ / T.γ n) * T.γ n = -δ := by field_simp
    linarith [hvn l]
  have hRc : T.k n j * seedR Sel n (Sel.ret hm c) ≤ E := by
    refine (k_mul_seedR_le Sel le_rfl n _ hkc).trans (Real.exp_le_exp.2 ?_)
    rw [div_le_iff₀ hγ]
    have : -(δ / T.γ n) * T.γ n = -δ := by field_simp
    linarith [hvn (Sel.ret hm c)]
  have hRl0 : 0 < seedR Sel n l := by
    unfold seedR refRadius; have := Sel.sel.P_pos n l; positivity
  have hRc0 : 0 < seedR Sel n (Sel.ret hm c) := by
    unfold seedR refRadius; have := Sel.sel.P_pos n (Sel.ret hm c); positivity
  -- the disc radius
  set Tm := Real.log (T.k n m / T.k n (m + 1)) with hTm
  have hdisc : T.k n j * (2 * Real.exp ((θ - 1) * Tm) / T.k n (m + 1)) ≤ 2 * E := by
    have h1 : T.k n j * (2 * Real.exp ((θ - 1) * Tm) / T.k n (m + 1)) ≤
        2 * Real.exp ((θ - 1) * Tm) := by
      rw [mul_div_assoc', div_le_iff₀ hkp]
      have := Real.exp_pos ((θ - 1) * Tm)
      nlinarith
    refine h1.trans (by
      have : (θ - 1) * Tm ≤ -(δ / T.γ n) := by
        have hT : c₀ / T.γ n ≤ Tm := by rw [div_le_iff₀ hγ]; linarith
        have : δ / T.γ n ≤ (1 - θ) * (c₀ / T.γ n) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hδ1 hγ.le
        nlinarith
      have := Real.exp_le_exp.2 this
      linarith)
  rw [Set.disjoint_left]
  intro y hy1 hy2
  obtain ⟨x', hx', rfl⟩ := hy2
  have hx'R : ‖x' - seedX Sel n l‖ ≤ seedR Sel n l := hx'.2
  have hy : T.k n (m + 1) * ‖x' - seedX Sel n (Sel.ret hm c)‖ ≤ 2 * Real.exp ((θ - 1) * Tm) := by
    have := mem_closedBall.1 hy1
    simp only [transDataR, Cut.unitsData, stepXR, stepSR, Cut.physA, Fin.append_right] at this
    rwa [dist_smul₀, Real.norm_eq_abs, abs_of_pos hkp, dist_eq_norm] at this
  have hy' : ‖x' - seedX Sel n (Sel.ret hm c)‖ ≤ 2 * Real.exp ((θ - 1) * Tm) / T.k n (m + 1) := by
    rw [le_div_iff₀ hkp, mul_comm]; exact hy
  set D := ‖Sel.X n (Sel.ret hm c) - Sel.X n l‖ + Sel.R n (Sel.ret hm c) + Sel.R n l with hD
  have hDX : ‖Sel.X n (Sel.ret hm c) - Sel.X n l‖ ≤
      2 * Real.exp ((θ - 1) * Tm) / T.k n (m + 1) + seedR Sel n l := by
    have : Sel.X n (Sel.ret hm c) - Sel.X n l =
        (x' - seedX Sel n l) - (x' - seedX Sel n (Sel.ret hm c)) := by
      simp only [GroupSeeds.X, seedX]; abel
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hD0 : 0 < D := by
    have h1 : Sel.R n (Sel.ret hm c) = seedR Sel n (Sel.ret hm c) := rfl
    have h2 : Sel.R n l = seedR Sel n l := rfl
    rw [hD, h1, h2]
    linarith [norm_nonneg (Sel.X n (Sel.ret hm c) - Sel.X n l)]
  have hkD : T.k n j * D ≤ 5 * E := by
    have hRc' : Sel.R n (Sel.ret hm c) = seedR Sel n (Sel.ret hm c) := rfl
    have hRl' : Sel.R n l = seedR Sel n l := rfl
    rw [hD, hRc', hRl']
    have := mul_le_mul_of_nonneg_left hDX hkj.le
    nlinarith
  -- lower bound of the separation term
  have hlow : 2 * δ - 2 * (T.γ n * Real.log 5) ≤
      2 * T.γ n * Real.log (1 / (T.k n j * D)) := by
    have hpos : 0 < T.k n j * D := mul_pos hkj hD0
    have h1 : Real.log (5 * E) ≤ Real.log 5 - δ / T.γ n := by
      rw [Real.log_mul (by norm_num) hE0.ne', hE, Real.log_exp]; ring_nf; rfl
    have h2 : Real.log (T.k n j * D) ≤ Real.log (5 * E) := Real.log_le_log hpos hkD
    rw [one_div, Real.log_inv]
    have : T.γ n * (δ / T.γ n) = δ := by field_simp
    nlinarith
  -- upper bound of the separation term
  have hA0 : 0 ≤ Exps.r (T.γ n) * Real.log (T.k n (S.a + (Sel.ret hm c : ℕ)) / T.k n j) :=
    mul_nonneg (by unfold Exps.r; positivity)
      (Real.log_nonneg ((one_le_div hkj).2 hkc))
  have hA1 : Exps.r (T.γ n) * Real.log (T.k n (S.a + (Sel.ret hm c : ℕ)) / T.k n j) ≤
      2 * (|Cw| + 1) := by
    have hw := (hwn j (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)).1
    have hkac : T.k n (S.a + (Sel.ret hm c : ℕ)) ≤ T.k n S.a := stepK_antitone T n ha1 (by omega)
    have h1 : Real.log (T.k n (S.a + (Sel.ret hm c : ℕ)) / T.k n j) ≤ Cw / T.γ n := by
      rw [Real.log_le_iff_le_exp (div_pos (stepK_pos T hj1 n (by omega) (by simp; omega)) hkj),
        div_le_iff₀ hkj]
      have := mul_le_mul_of_nonneg_left hw (Real.exp_pos (Cw / T.γ n)).le
      rw [← mul_assoc, mul_comm (Real.exp _) (T.k n S.a), mul_assoc, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, mul_one] at this
      linarith
    unfold Exps.r
    have h2 : T.γ n * (Cw / T.γ n) = Cw := by field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 hγ.le
    have := le_abs_self Cw
    linarith
  have hB0 : 0 ≤ Exps.r (T.γ n) * Real.log (T.k n (S.a + l) / T.k n j) :=
    mul_nonneg (by unfold Exps.r; positivity) (Real.log_nonneg ((one_le_div hkj).2 hkl))
  have hB1 : Exps.r (T.γ n) * Real.log (T.k n (S.a + l) / T.k n j) ≤
      2 * (δ ^ 2 / (64 * (|Cw| + 1))) := by
    have : Real.log (T.k n (S.a + l) / T.k n j) ≤ Real.log (T.k n (m + 1) / T.k n j) :=
      Real.log_le_log (div_pos (hkj.trans_le hkl) hkj) (div_le_div_of_nonneg_right hkl' hkj.le)
    unfold Exps.r
    have h2 := mul_le_mul_of_nonneg_left this hγ.le
    linarith
  have hsq : Real.sqrt (Exps.r (T.γ n) * Real.log (T.k n (S.a + (Sel.ret hm c : ℕ)) / T.k n j) *
      (Exps.r (T.γ n) * Real.log (T.k n (S.a + l) / T.k n j))) ≤ δ / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    have hC : 0 < |Cw| + 1 := by positivity
    calc _ ≤ 2 * (|Cw| + 1) * (2 * (δ ^ 2 / (64 * (|Cw| + 1)))) :=
          mul_le_mul hA1 hB1 hB0 (by positivity)
      _ = (δ / 4) ^ 2 := by field_simp; ring
  have hne : Sel.ret hm c ≠ l := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have := hsn c l hne
  linarith

/-- **(S2) geometry: the cut meets a shallow cell only in small native balls about old poles.**
At the last positive gap, with the hypotheses of `shallow_disjoint_newDisc`, there are depths
`t → ∞` such that eventually every point of a shallow protected set `newProt l` (`m < a + l`)
outside the next exterior lies, in the native coordinates `X = P_l (k_a x - x_l)` of the cell `l`,
in the ball of radius `ρ e^{-t/γ}` (`ρ = refRadius γ`) about the native image of some old pole `i`.
Paper l.461: "an old-only disc with `γ T_C → ∞` removes negligible mass and price even if it meets
a shallow seed". The discs of retained new sites miss the shallow cells (`shallow_disjoint_newDisc`);
an old-pole disc has physical radius `2 e^{-(1-θ) T_i}/k₊` with `γ T_i → ∞` (`GroupStage.deep`). The
mass and price of these balls are `OneScale.small_disc` and `Selection.price_small_ball`. -/
theorem shallow_cut_small_balls (hj : 2 ≤ j) (S : GroupStage T) (Sel : GroupSeeds T S j) {m : ℕ}
    (hm : m ≤ j) (ham : S.a ≤ m) (hmj : m < j) (F : GroupFieldsR S j m hm Sel)
    (hwin : ∃ Cw, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a j,
      T.k n i ∈ groupWindow (T.γ n) (T.k n S.a) Cw)
    (hgap : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), c ≤ T.γ n * Real.log (T.k n m / T.k n (m + 1)))
    (hnostrict : ∀ m', m < m' → m' < j → ¬ T.StrictGap m') {θ σ : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1)
    (P : ℕ → Prop) :
    ∃ t : ℕ → Fin (j + 1 - S.a) → Fin S.npole → ℝ,
      (∀ l i, Tendsto (fun n => t n l i) (𝔘 : Filter ℕ) atTop) ∧
      ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l : Fin (j + 1 - S.a), m < S.a + l →
        ∀ x ∈ newProt Sel n l, x ∉ stepΩR Sel hm θ σ P n → ∃ i : Fin S.npole,
          Sel.sel.P n l • (T.k n S.a • x - Sel.sel.x n l) ∈
            ball (Sel.sel.P n l • (T.k n S.a • S.X n i - Sel.sel.x n l))
              (refRadius (T.γ n) * Real.exp (-(t n l i / T.γ n))) := by
  have ha1 := S.one_le_a
  have hj1 : 1 ≤ j := by omega
  have hS1 := shallow_disjoint_newDisc hj S Sel hm ham hmj F hwin hgap hnostrict hθ
  obtain ⟨Cw, hCw⟩ := hwin
  set t : ℕ → Fin (j + 1 - S.a) → Fin S.npole → ℝ := fun n l i =>
    (1 - θ) * (T.γ n * Real.log (S.s n i / T.k n (m + 1))) - 1 / 2 -
      T.γ n * Real.log (4 * (Sel.sel.P n l * T.k n S.a / T.k n (m + 1))) with ht
  refine ⟨t, fun l i => ?_, ?_⟩
  · -- `t ≥ (1-θ) γ log(s_i/k_a) - O(1)`
    have hP := tendsto_gamma_log_P_div Sel le_rfl ⟨Cw, hCw⟩ l
    have h4 : Tendsto (fun n => T.γ n * Real.log 4) (𝔘 : Filter ℕ) (𝓝 0) := by
      simpa using T.γ_lim.mul_const (Real.log 4)
    have hev : ∀ᶠ n in (𝔘 : Filter ℕ), (1 - θ) * (T.γ n * Real.log (S.s n i / T.k n S.a)) -
        (3 + Cw) ≤ t n l i := by
      filter_upwards [hCw, hP.eventually (gt_mem_nhds one_pos), h4.eventually (gt_mem_nhds one_pos)]
        with n hwn hPn h4n
      have hγ := T.γ_pos n
      have hl := l.2
      have hka := stepK_pos T hj1 n ha1 S.a_le_j
      have hkp := stepK_pos T hj1 n (show 1 ≤ m + 1 by omega) hmj
      have hkj := stepK_pos T hj1 n hj1 le_rfl
      have hkl := stepK_pos T hj1 n (show 1 ≤ S.a + l by omega) (show S.a + (l : ℕ) ≤ j by omega)
      have hs := S.s_pos n i
      have hPl := Sel.sel.P_pos n l
      have hu : 0 < groupUnits T S.a n l := div_pos hkl hka
      have hpa : T.k n (m + 1) ≤ T.k n S.a := stepK_antitone T n ha1 (by omega)
      have hjp : T.k n j ≤ T.k n (m + 1) := stepK_antitone T n (by omega) (by omega)
      have hla : T.k n (S.a + l) ≤ T.k n S.a := stepK_antitone T n ha1 (by omega)
      -- `γ log(s/k₊) ≥ γ log(s/k_a)`
      have h1 : Real.log (S.s n i / T.k n S.a) ≤ Real.log (S.s n i / T.k n (m + 1)) :=
        Real.log_le_log (div_pos hs hka) (div_le_div_of_nonneg_left hs.le hkp hpa)
      -- `γ log(k_{a+l}/k₊) ≤ C_w`
      have hw := (hwn j (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)).1
      have h2 : Real.log (T.k n (S.a + l) / T.k n (m + 1)) ≤ Cw / T.γ n := by
        rw [Real.log_le_iff_le_exp (div_pos hkl hkp), div_le_iff₀ hkp]
        have := mul_le_mul_of_nonneg_left hw (Real.exp_pos (Cw / T.γ n)).le
        rw [← mul_assoc, mul_comm (Real.exp _) (T.k n S.a), mul_assoc, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, mul_one] at this
        nlinarith [Real.exp_pos (Cw / T.γ n)]
      have e : Real.log (4 * (Sel.sel.P n l * T.k n S.a / T.k n (m + 1))) = Real.log 4 +
          Real.log (Sel.sel.P n l / groupUnits T S.a n l) +
            Real.log (T.k n (S.a + l) / T.k n (m + 1)) := by
        rw [← Real.log_mul (by norm_num) (div_pos hPl hu).ne',
          ← Real.log_mul (by positivity) (div_pos hkl hkp).ne']
        congr 1
        unfold groupUnits
        field_simp
      simp only [ht]
      rw [e]
      have h3 := mul_le_mul_of_nonneg_left h2 hγ.le
      have h5 : T.γ n * (Cw / T.γ n) = Cw := by field_simp
      have h6 := mul_le_mul_of_nonneg_left h1 hγ.le
      have h7 : 0 ≤ 1 - θ := by linarith
      have h8 := mul_le_mul_of_nonneg_left h6 h7
      nlinarith
    refine tendsto_atTop_mono' _ hev ?_
    exact tendsto_atTop_add_const_right _ _ ((S.deep i).const_mul_atTop (by linarith))
  · filter_upwards [hS1] with n hn l hl x hx hxΩ
    by_cases hPn : P n
    swap
    · exact absurd (by rw [stepΩ_of_badR Sel hm θ σ hPn]; exact Set.mem_univ x) hxΩ
    rw [stepΩ_of_goodR Sel hm θ σ hPn] at hxΩ
    have hcut : T.k n (m + 1) • x ∈ cutClosedR Sel hm θ σ n := by
      simpa [nextΩR] using hxΩ
    obtain ⟨q₀, hq₀⟩ := Set.mem_iUnion.1 hcut
    generalize Cut.cen (Cut.edgeGraph (transDataR Sel hm n).x (transDataR Sel hm n).T θ σ)
      (transDataR Sel hm n).T q₀ = q at hq₀
    have hγ := T.γ_pos n
    have hka := stepK_pos T hj1 n ha1 S.a_le_j
    have hkp := stepK_pos T hj1 n (show 1 ≤ m + 1 by omega) hmj
    have hPl := Sel.sel.P_pos n l
    have key : (∃ i, q = Fin.castAdd (m + 1 - S.a) i) ∨ ∃ c, q = Fin.natAdd S.npole c :=
      Fin.addCases (motive := fun q => (∃ i, q = Fin.castAdd (m + 1 - S.a) i) ∨
        ∃ c, q = Fin.natAdd S.npole c) (fun i => Or.inl ⟨i, rfl⟩) (fun c => Or.inr ⟨c, rfl⟩) q
    rcases key with ⟨i, rfl⟩ | ⟨c, rfl⟩
    · refine ⟨i, ?_⟩
      have hs := S.s_pos n i
      have hd : dist (T.k n (m + 1) • x) (T.k n (m + 1) • S.X n i) ≤
          2 * Real.exp ((θ - 1) * Real.log (S.s n i / T.k n (m + 1))) := by
        have := mem_closedBall.1 hq₀
        simpa [transDataR, Cut.unitsData, stepXR, stepSR, Cut.physA, Fin.append_left] using this
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hkp, dist_eq_norm] at hd
      rw [mem_ball, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, ← smul_sub, norm_smul,
        norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hPl, abs_of_pos hka]
      have hE : refRadius (T.γ n) * Real.exp (-(t n l i / T.γ n)) =
          4 * (Sel.sel.P n l * T.k n S.a / T.k n (m + 1)) *
            Real.exp ((θ - 1) * Real.log (S.s n i / T.k n (m + 1))) := by
        have hpos : 0 < 4 * (Sel.sel.P n l * T.k n S.a / T.k n (m + 1)) := by positivity
        simp only [ht]
        unfold refRadius
        rw [← Real.exp_add, show -(1 / (2 * T.γ n)) + -(((1 - θ) *
            (T.γ n * Real.log (S.s n i / T.k n (m + 1))) - 1 / 2 -
            T.γ n * Real.log (4 * (Sel.sel.P n l * T.k n S.a / T.k n (m + 1)))) / T.γ n) =
            Real.log (4 * (Sel.sel.P n l * T.k n S.a / T.k n (m + 1))) +
              (θ - 1) * Real.log (S.s n i / T.k n (m + 1)) by field_simp; ring,
          Real.exp_add, Real.exp_log hpos]
      rw [hE]
      have hX : ‖x - S.X n i‖ ≤ 2 * Real.exp ((θ - 1) * Real.log (S.s n i / T.k n (m + 1))) /
          T.k n (m + 1) := by rw [le_div_iff₀ hkp, mul_comm]; exact hd
      have hex := Real.exp_pos ((θ - 1) * Real.log (S.s n i / T.k n (m + 1)))
      calc Sel.sel.P n l * (T.k n S.a * ‖x - S.X n i‖)
          ≤ Sel.sel.P n l * (T.k n S.a * (2 * Real.exp ((θ - 1) *
              Real.log (S.s n i / T.k n (m + 1))) / T.k n (m + 1))) := by gcongr
        _ < _ := by
          set e := Real.exp ((θ - 1) * Real.log (S.s n i / T.k n (m + 1)))
          have hQ : 0 < Sel.sel.P n l * T.k n S.a * (T.k n (m + 1))⁻¹ * e := by positivity
          have h1 : Sel.sel.P n l * (T.k n S.a * (2 * e / T.k n (m + 1))) =
              2 * (Sel.sel.P n l * T.k n S.a * (T.k n (m + 1))⁻¹ * e) := by ring
          have h2 : 4 * (Sel.sel.P n l * T.k n S.a / T.k n (m + 1)) * e =
              4 * (Sel.sel.P n l * T.k n S.a * (T.k n (m + 1))⁻¹ * e) := by ring
          rw [h1, h2]
          linarith
    · exact absurd (Set.smul_mem_smul_set hx) (Set.disjoint_left.1 (hn c l hl) hq₀)

/-- The part of a selected cell whose native image lies in `A` costs at most `P^{2γ}` times the
price of its rescaled cell on `A`. -/
lemma ePrice_cell_set_le {γ : ℝ} (hγ : 0 < γ) (L₁ : ℝ) {Y : Plane → ℝ} {E : Set Plane}
    (hE : MeasurableSet E) {P : ℝ} (hP : 0 < P) (x₀ : Plane) {A : Set Plane}
    (hA : MeasurableSet A) :
    Cut.ePrice L₁ γ Y (E ∩ {y | P • (y - x₀) ∈ A}) ≤
      ENNReal.ofReal (P ^ (2 * γ)) * Cut.ePrice L₁ γ (rescale P x₀ (E.indicator Y)) A := by
  have hS' : MeasurableSet {y : Plane | P • (y - x₀) ∈ A} :=
    hA.preimage ((measurable_id.sub measurable_const).const_smul P)
  rw [ePrice_rescale hγ L₁ _ hP x₀ A {y | P • (y - x₀) ∈ A} hA hS' (fun X => by
    simp only [Set.mem_setOf_eq, add_sub_cancel_left, smul_inv_smul₀ hP.ne']), ← mul_assoc,
    ofReal_rpow_mul_rpow_neg hP, one_mul]
  rw [ePrice_congr (hE.inter hS') (W := E.indicator Y) (fun x hx => by
    rw [Set.indicator_of_mem hx.1])]
  exact ePrice_mono_set Set.inter_subset_right

/-- **`(smalladd)` at the last positive gap.** The price of the cut discs outside the protected
sets is `o(1)` in units of `k₊ = k_{m+1}`: the unselected part by `tendsto_smallEps_le`; a shallow
cell meets the cut only in small native balls about old poles (`shallow_cut_small_balls`), whose
price tends to zero (`Selection.price_small_ball`). Paper l.461. -/
theorem smalladd_positive (hj : 2 ≤ j) (S : GroupStage T) (Sel : GroupSeeds T S j) {m : ℕ}
    (hm : m ≤ j) (ham : S.a ≤ m) (hmj : m < j) (F : GroupFieldsR S j m hm Sel)
    (hwin : ∃ Cw, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a j,
      T.k n i ∈ groupWindow (T.γ n) (T.k n S.a) Cw)
    (hgap : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), c ≤ T.γ n * Real.log (T.k n m / T.k n (m + 1)))
    (hnostrict : ∀ m', m < m' → m' < j → ¬ T.StrictGap m')
    (hY : ∀ᶠ n in (𝔘 : Filter ℕ), Admissible (T.γ n) (stageExterior T S n))
    {θ σ : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε (𝔘 : Filter ℕ) (𝓝 0) ∧
      ∀ᶠ n in (𝔘 : Filter ℕ), (transDataR Sel hm n).price
          ((transDataR Sel hm n).dom θ σ \ (transDataR Sel hm n).Kall) ≤
        ENNReal.ofReal (Real.exp (2 * (transDataR Sel hm n).γ * (transDataR Sel hm n).Tm) * ε n) := by
  have ha1 := S.one_le_a
  have hj1 : 1 ≤ j := by omega
  obtain ⟨t, htl, hball⟩ := shallow_cut_small_balls hj S Sel hm ham hmj F hwin hgap hnostrict
    (σ := σ) hθ0 hθ (fun _ => True)
  have hsmall := tendsto_smallEps_le Sel le_rfl (ham.trans hm) hwin
  obtain ⟨Cw, hCw⟩ := hwin
  set z : ℕ → Fin (j + 1 - S.a) → Fin S.npole → Plane := fun n l i =>
    Sel.sel.P n l • (T.k n S.a • S.X n i - Sel.sel.x n l) with hz
  set q : ℕ → Fin (j + 1 - S.a) → Fin S.npole → ℝ := fun n l i =>
    price (T.γ n) (rescale (Sel.sel.P n l) (Sel.sel.x n l)
      ((Sel.sel.E n l).indicator (stageExterior T S n)))
      (ball (z n l i) (refRadius (T.γ n) * Real.exp (-(t n l i / T.γ n)))) with hq
  set M : ℝ := 2 * Real.exp (2 * |Cw|) with hM
  have hq0 : ∀ n l i, 0 ≤ q n l i := fun n l i =>
    price_nonneg' _ (rescale_nonneg' (indicator_nonneg'' (stageExterior_nonneg n) _) _ _) _
  -- the units of the shallow cells are bounded below
  have ha : ∀ l : Fin (j + 1 - S.a), ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      c ≤ groupUnits T S.a n l ^ Exps.r (T.γ n) := by
    intro l
    refine ⟨Real.exp (-(2 * Cw)), Real.exp_pos _, ?_⟩
    filter_upwards [hCw] with n hn
    have hγn := T.γ_pos n
    have hl := l.2
    have hka := stepK_pos T hj1 n ha1 S.a_le_j
    have hlo := (hn (S.a + l) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).1
    have h1 : Real.exp (-(Cw / T.γ n)) ≤ groupUnits T S.a n l := by
      unfold groupUnits
      rw [le_div_iff₀ hka]; linarith
    calc Real.exp (-(2 * Cw)) = Real.exp (-(Cw / T.γ n)) ^ Exps.r (T.γ n) := by
          rw [← Real.exp_mul, Exps.r]; congr 1; field_simp
      _ ≤ groupUnits T S.a n l ^ Exps.r (T.γ n) :=
          Real.rpow_le_rpow (Real.exp_pos _).le h1 (Exps.r_pos hγn).le
  refine ⟨fun n => smallEps Sel n + ∑ l, ∑ i, M * q n l i, fun n => ?_, ?_, ?_⟩
  · exact add_nonneg (smallEps_nonneg Sel n) (Finset.sum_nonneg fun l _ =>
      Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hq0 n l i))
  · have h2 : Tendsto (fun n => ∑ l, ∑ i, M * q n l i) (𝔘 : Filter ℕ) (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin (j + 1 - S.a))) fun l _ =>
        tendsto_finsetSum (Finset.univ : Finset (Fin S.npole)) fun i _ =>
          (Sel.sel.price_small_ball T.γ_pos T.γ_lim hY l (ha l) (fun n => z n l i)
            (fun n => t n l i) (htl l i)).const_mul M
      simpa using this
    simpa using hsmall.add h2
  -- eventual bounds on the conversion factors
  have hK : ∀ᶠ n in (𝔘 : Filter ℕ), (T.k n S.a / T.k n j) ^ (2 * T.γ n) ≤ Real.exp (2 * |Cw|) := by
    filter_upwards [hCw] with n hn
    have hγ := T.γ_pos n
    have hka := stepK_pos T hj1 n ha1 S.a_le_j
    have hkj := stepK_pos T hj1 n hj1 le_rfl
    have hmem := (hn j (Finset.mem_Icc.2 ⟨S.a_le_j, le_rfl⟩)).1
    have h1 : T.k n S.a / T.k n j ≤ Real.exp (Cw / T.γ n) := by
      rw [div_le_iff₀ hkj]
      have := mul_le_mul_of_nonneg_left hmem (Real.exp_pos (Cw / T.γ n)).le
      rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, mul_one] at this
      linarith
    calc (T.k n S.a / T.k n j) ^ (2 * T.γ n) ≤ Real.exp (Cw / T.γ n) ^ (2 * T.γ n) :=
          Real.rpow_le_rpow (div_nonneg hka.le hkj.le) h1 (by positivity)
      _ = Real.exp (2 * Cw) := by rw [← Real.exp_mul]; congr 1; field_simp
      _ ≤ Real.exp (2 * |Cw|) := Real.exp_le_exp.2 (by linarith [le_abs_self Cw])
  have hP2 : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l : Fin (j + 1 - S.a), Sel.sel.P n l ^ (2 * T.γ n) ≤ 2 := by
    refine Filter.eventually_all.2 fun l => ?_
    have hl0 : (l : ℕ) + S.a < j + 1 := Nat.add_lt_of_lt_sub l.2
    filter_upwards [(Sel.sel.momentum l).eventually (gt_mem_nhds one_pos)] with n hn
    have hu : groupUnits T S.a n l ^ Exps.r (T.γ n) ≤ 1 := by
      apply Real.rpow_le_one (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      · exact (div_le_one (stepK_pos T hj1 n ha1 S.a_le_j)).2 (stepK_antitone T n ha1 (by omega))
      · unfold Exps.r; linarith [T.γ_pos n]
    have : Sel.sel.P n l ^ Exps.r (T.γ n) < 1 + 1 := by linarith
    unfold Exps.r at this; linarith
  filter_upwards [hball, compl_subset_stepKR Sel hm, hK, hP2] with n hbn hcov hKn hPn
  have hγ := T.γ_pos n
  have hka := stepK_pos T hj1 n ha1 S.a_le_j
  have hkp := stepK_pos T hj1 n (show 1 ≤ m + 1 by omega) hmj
  have hkj := stepK_pos T hj1 n hj1 le_rfl
  have hkm := stepK_pos T hj1 n (show 1 ≤ m by omega) hmj.le
  have hjp : T.k n j ≤ T.k n (m + 1) := stepK_antitone T n (by omega) (by omega)
  have hpm : T.k n (m + 1) ≤ T.k n m := stepK_antitone T n (by omega) (by omega)
  have hΩ := S.Ω_meas n
  set ρt : Fin (j + 1 - S.a) → Fin S.npole → ℝ := fun l i =>
    refRadius (T.γ n) * Real.exp (-(t n l i / T.γ n)) with hρt
  set Sc : Fin (j + 1 - S.a) → Fin S.npole → Set Plane := fun l i =>
    Sel.sel.E n l ∩ {y | Sel.sel.P n l • (y - Sel.sel.x n l) ∈ ball (z n l i) (ρt l i)} with hSc
  have hScm : ∀ l i, MeasurableSet (Sc l i) := fun l i =>
    (Sel.sel.measurable n l).inter (measurableSet_ball.preimage
      (by fun_prop : Measurable fun y : Plane => Sel.sel.P n l • (y - Sel.sel.x n l)))
  set U1 := S.Ω n \ ⋃ l, newProt Sel n l with hU1
  set B : Fin (j + 1 - S.a) → Fin S.npole → Set Plane := fun l i =>
    S.Ω n ∩ {x | T.k n S.a • x ∈ Sc l i} with hB
  have hU1m : MeasurableSet U1 := hΩ.diff (MeasurableSet.iUnion fun l => measurableSet_newProt Sel n l)
  have hBm : ∀ l i, MeasurableSet (B l i) := fun l i =>
    hΩ.inter ((hScm l i).preimage (measurable_const_smul _))
  have hUm : MeasurableSet (U1 ∪ ⋃ l, ⋃ i, B l i) :=
    hU1m.union (MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun i => hBm l i)
  -- the cut outside the protected sets
  have hU : (transDataR Sel hm n).dom θ σ \ (transDataR Sel hm n).Kall ⊆
      T.k n (m + 1) • (U1 ∪ ⋃ l, ⋃ i, B l i) := by
    intro y hy
    obtain ⟨x, ⟨hxΩ, hxret⟩, rfl⟩ := notMem_Kall_subsetR Sel hm n hkp hcov hy.2
    refine Set.smul_mem_smul_set ?_
    by_cases hx : x ∈ ⋃ l, newProt Sel n l
    · obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hx
      have hlm : m < S.a + l := by
        by_contra h
        push Not at h
        apply hxret
        refine Set.mem_iUnion.2 ⟨⟨l, by omega⟩, ?_⟩
        have : Sel.ret hm ⟨l, by omega⟩ = l := Fin.ext rfl
        rw [this]; exact hl
      have hxn : x ∉ stepΩR Sel hm θ σ (fun _ => True) n := by
        rw [stepΩ_of_goodR Sel hm θ σ trivial]
        intro hxn
        exact hxn (dom_subset_cutClosedR Sel hm θ σ n hy.1)
      obtain ⟨i, hi⟩ := hbn l hlm x hl hxn
      exact Or.inr (Set.mem_iUnion₂.2 ⟨l, i, hxΩ, hl.1, hi⟩)
    · exact Or.inl ⟨hxΩ, hx⟩
  -- prices
  have hY0 : ∀ x, 0 ≤ stageExterior T S n x := stageExterior_nonneg n
  have hYint : Integrable fun x => stageExterior T S n x ^ Exps.p (T.γ n) :=
    integrable_rescale_pow (indicator_nonneg' T n _) (indicator_pow_integrable T n _ hΩ)
      hka.ne' 0
  set X := price (T.γ n) (stageExterior T S n) (⋃ l, Sel.sel.E n l)ᶜ +
      ∑ l, Sel.sel.P n l ^ (2 * T.γ n) *
        price (T.γ n) (rescale (Sel.sel.P n l) (Sel.sel.x n l)
          ((Sel.sel.E n l).indicator (stageExterior T S n))) (cellAnnulus (T.γ n) (Sel.sel.v n l) 0)ᶜ
    with hX
  have hX0 : 0 ≤ X := add_nonneg (price_nonneg' _ hY0 _) (Finset.sum_nonneg fun l _ =>
    mul_nonneg (Real.rpow_nonneg (Sel.sel.P_pos n l).le _)
      (price_nonneg' _ (rescale_nonneg' (indicator_nonneg'' hY0 _) _ _) _))
  have hA : Cut.ePrice (L1 (T.γ n)) (T.γ n) (T.V n) U1 ≤
      ENNReal.ofReal (T.k n S.a ^ (2 * T.γ n) * X) := by
    refine (ePrice_unselected_le Sel n).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), hX,
      ENNReal.ofReal_add (price_nonneg' _ hY0 _) (Finset.sum_nonneg fun l _ =>
        mul_nonneg (Real.rpow_nonneg (Sel.sel.P_pos n l).le _)
          (price_nonneg' _ (rescale_nonneg' (indicator_nonneg'' hY0 _) _ _) _)),
      ENNReal.ofReal_sum_of_nonneg (fun l _ => mul_nonneg (Real.rpow_nonneg (Sel.sel.P_pos n l).le _)
        (price_nonneg' _ (rescale_nonneg' (indicator_nonneg'' hY0 _) _ _) _))]
    congr 2
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (Sel.sel.P_pos n l).le _)]
  have hBp : ∀ l i, Cut.ePrice (L1 (T.γ n)) (T.γ n) (T.V n) (B l i) ≤
      ENNReal.ofReal (T.k n S.a ^ (2 * T.γ n) * (Sel.sel.P n l ^ (2 * T.γ n) * q n l i)) := by
    intro l i
    have hP := Sel.sel.P_pos n l
    have h1 := ePrice_le_units hγ (L1 (T.γ n)) hΩ (hScm l i) hka (V := T.V n)
    rw [show rescale (T.k n S.a) 0 ((S.Ω n).indicator (T.V n)) = stageExterior T S n from rfl] at h1
    refine h1.trans ?_
    have h2 := ePrice_cell_set_le hγ (L1 (T.γ n)) (Y := stageExterior T S n)
      (Sel.sel.measurable n l) hP (Sel.sel.x n l) (measurableSet_ball (x := z n l i) (ε := ρt l i))
    have hc0 : ∀ x, 0 ≤ rescale (Sel.sel.P n l) (Sel.sel.x n l)
        ((Sel.sel.E n l).indicator (stageExterior T S n)) x :=
      rescale_nonneg' (indicator_nonneg'' hY0 _) _ _
    rw [ePrice_eq_price hγ hc0 (integrable_rescale_pow (indicator_nonneg'' hY0 _)
      (integrable_indicator_pow hγ hYint (Sel.sel.measurable n l)) hP.ne' _) _] at h2
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Real.rpow_nonneg hP.le _)]
    exact mul_le_mul' le_rfl h2
  -- the real inequality
  have hR : T.k n (m + 1) ^ (-(2 * T.γ n)) * T.k n S.a ^ (2 * T.γ n) ≤ Real.exp (2 * |Cw|) := by
    rw [Real.rpow_neg hkp.le, ← div_eq_inv_mul, ← Real.div_rpow hka.le hkp.le]
    refine le_trans (Real.rpow_le_rpow (div_nonneg hka.le hkp.le)
      (div_le_div_of_nonneg_left hka.le hkj hjp) (by positivity)) hKn
  have hR' : T.k n (m + 1) ^ (-(2 * T.γ n)) * T.k n S.a ^ (2 * T.γ n) ≤
      (T.k n S.a / T.k n j) ^ (2 * T.γ n) := by
    rw [Real.rpow_neg hkp.le, ← div_eq_inv_mul, ← Real.div_rpow hka.le hkp.le]
    exact Real.rpow_le_rpow (div_nonneg hka.le hkp.le)
      (div_le_div_of_nonneg_left hka.le hkj hjp) (by positivity)
  have hR0 : 0 ≤ T.k n (m + 1) ^ (-(2 * T.γ n)) * T.k n S.a ^ (2 * T.γ n) := by positivity
  have hεn : 0 ≤ smallEps Sel n + ∑ l, ∑ i, M * q n l i :=
    add_nonneg (smallEps_nonneg Sel n) (Finset.sum_nonneg fun l _ =>
      Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hq0 n l i))
  have hexp : 1 ≤ Real.exp (2 * (transDataR Sel hm n).γ * (transDataR Sel hm n).Tm) := by
    apply Real.one_le_exp
    simp only [transDataR, Cut.unitsData]
    exact mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hkp).2 hpm))
  have hreal : T.k n (m + 1) ^ (-(2 * T.γ n)) * (T.k n S.a ^ (2 * T.γ n) * X +
      ∑ l, ∑ i, T.k n S.a ^ (2 * T.γ n) * (Sel.sel.P n l ^ (2 * T.γ n) * q n l i)) ≤
      Real.exp (2 * (transDataR Sel hm n).γ * (transDataR Sel hm n).Tm) *
        (smallEps Sel n + ∑ l, ∑ i, M * q n l i) := by
    refine le_trans ?_ (le_mul_of_one_le_left hεn hexp)
    rw [mul_add, Finset.mul_sum]
    refine add_le_add ?_ (Finset.sum_le_sum fun l _ => ?_)
    · unfold smallEps
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hR' hX0
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hPl := hPn l
      have hp0 := Real.rpow_nonneg (Sel.sel.P_pos n l).le (2 * T.γ n)
      calc T.k n (m + 1) ^ (-(2 * T.γ n)) * (T.k n S.a ^ (2 * T.γ n) *
            (Sel.sel.P n l ^ (2 * T.γ n) * q n l i))
          = (T.k n (m + 1) ^ (-(2 * T.γ n)) * T.k n S.a ^ (2 * T.γ n)) *
              (Sel.sel.P n l ^ (2 * T.γ n) * q n l i) := by ring
        _ ≤ Real.exp (2 * |Cw|) * (2 * q n l i) :=
            mul_le_mul hR (mul_le_mul_of_nonneg_right hPl (hq0 n l i))
              (mul_nonneg hp0 (hq0 n l i)) (Real.exp_pos _).le
        _ = M * q n l i := by rw [hM]; ring
  -- the chain
  have hprice : (transDataR Sel hm n).price (T.k n (m + 1) • (U1 ∪ ⋃ l, ⋃ i, B l i)) =
      ENNReal.ofReal (T.k n (m + 1) ^ (-(2 * T.γ n))) *
        Cut.ePrice (L1 (T.γ n)) (T.γ n) (T.V n) (U1 ∪ ⋃ l, ⋃ i, B l i) :=
    Cut.ePrice_units hkp hγ _ _ _ hUm
  refine (ePrice_mono_set hU).trans ?_
  rw [show Cut.ePrice (transDataR Sel hm n).L₁ (transDataR Sel hm n).γ (transDataR Sel hm n).V
      (T.k n (m + 1) • (U1 ∪ ⋃ l, ⋃ i, B l i)) =
      (transDataR Sel hm n).price (T.k n (m + 1) • (U1 ∪ ⋃ l, ⋃ i, B l i)) from rfl, hprice]
  refine le_trans (mul_le_mul' le_rfl ((ePrice_union_le _ _).trans (add_le_add hA
    ((ePrice_iUnion_le _).trans (Finset.sum_le_sum fun l _ =>
      (ePrice_iUnion_le _).trans (Finset.sum_le_sum fun i _ => hBp l i)))))) ?_
  have hf0 : ∀ l i, 0 ≤ T.k n S.a ^ (2 * T.γ n) * (Sel.sel.P n l ^ (2 * T.γ n) * q n l i) :=
    fun l i => mul_nonneg (by positivity)
      (mul_nonneg (Real.rpow_nonneg (Sel.sel.P_pos n l).le _) (hq0 n l i))
  have hs : (∑ l, ∑ i, ENNReal.ofReal (T.k n S.a ^ (2 * T.γ n) *
      (Sel.sel.P n l ^ (2 * T.γ n) * q n l i))) = ENNReal.ofReal (∑ l, ∑ i,
        T.k n S.a ^ (2 * T.γ n) * (Sel.sel.P n l ^ (2 * T.γ n) * q n l i)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun l _ => Finset.sum_nonneg fun i _ => hf0 l i)]
    exact Finset.sum_congr rfl fun l _ => (ENNReal.ofReal_sum_of_nonneg fun i _ => hf0 l i).symm
  rw [hs, ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun l _ =>
      Finset.sum_nonneg fun i _ => hf0 l i), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- `smalladd_positive` in the form of the `hadd` input of `transition_cutSeqHypR`. -/
theorem smalladd_positive_band (hj : 2 ≤ j) (S : GroupStage T) (Sel : GroupSeeds T S j) {m : ℕ}
    (hm : m ≤ j) (ham : S.a ≤ m) (hmj : m < j) (F : GroupFieldsR S j m hm Sel)
    (hwin : ∃ Cw, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a j,
      T.k n i ∈ groupWindow (T.γ n) (T.k n S.a) Cw)
    (hgap : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), c ≤ T.γ n * Real.log (T.k n m / T.k n (m + 1)))
    (hnostrict : ∀ m', m < m' → m' < j → ¬ T.StrictGap m')
    (hY : ∀ᶠ n in (𝔘 : Filter ℕ), Admissible (T.γ n) (stageExterior T S n)) :
    ∀ θ, 1 / 8 + (2 * (S.a : ℝ) - 1) / (16 * j) ≤ θ → θ ≤ 1 / 8 + 2 * (S.a : ℝ) / (16 * j) →
      ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε (𝔘 : Filter ℕ) (𝓝 0) ∧
      ∀ᶠ n in (𝔘 : Filter ℕ), (transDataR Sel hm n).price ((transDataR Sel hm n).dom θ
          (1 / (64 * j * ((S.npole + (m + 1 - S.a) : ℕ) + 1 : ℝ) ^ 2)) \ (transDataR Sel hm n).Kall) ≤
        ENNReal.ofReal (Real.exp (2 * (transDataR Sel hm n).γ * (transDataR Sel hm n).Tm) * ε n) := by
  intro θ hlo hhi
  have ha1 : (1 : ℝ) ≤ S.a := by exact_mod_cast S.one_le_a
  have haj : (S.a : ℝ) ≤ j := by exact_mod_cast S.a_le_j
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hθ0 : 0 < θ := by
    have : 0 ≤ (2 * (S.a : ℝ) - 1) / (16 * j) := div_nonneg (by linarith) (by positivity)
    linarith
  have hθ1 : θ < 1 := by
    have : 2 * (S.a : ℝ) / (16 * j) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  exact smalladd_positive hj S Sel hm ham hmj F hwin hgap hnostrict hY hθ0 hθ1

end LTFixedRank

end
