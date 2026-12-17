import LTFixedRank.Cut.NextExterior.StepCells.Sets
import LTFixedRank.Cut.NextExterior.Cells

/-!
# `(zadd)` for the additions of the next stage

At a valid index the addition of site `i` is `addPhys i + V 𝟙_{circle i} (+ seedInner)`; the
circle part vanishes a.e., so `(zadd)` follows from `addPhys_zadd` and `seed_cells` by Minkowski
and additivity.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal Pointwise

noncomputable section

namespace LTFixedRank

namespace StepCells

variable {j : ℕ} {T : OptSeq j} {S : GroupStage T} {b : ℕ} {Sel : GroupSeeds T S b} {m : ℕ} {hm : m ≤ b} {θ σ : ℝ}

theorem lpNorm_of_ae_zero {γ : ℝ} (hγ : 0 < γ) {f : Plane → ℝ} (hf : f =ᵐ[volume] 0) :
    lpNorm γ f = 0 := by
  have h0 : potInt γ f Set.univ = 0 := by
    unfold potInt
    rw [Measure.restrict_univ]
    refine (integral_congr_ae (hf.mono fun x hx => ?_)).trans (integral_zero _ _)
    simp only [hx, Pi.zero_apply]
    exact Real.zero_rpow (Exps.p_pos hγ).ne'
  unfold lpNorm
  rw [h0]
  exact Real.zero_rpow (by have := Exps.p_pos hγ; positivity)

theorem Zind_eq {ν C₁ C₂ : ℝ} {G : SimpleGraph (Fin (S.npole + (m + 1 - S.a)))} {n : ℕ}
    (hg : TransGoodR Sel hm θ σ ν C₁ C₂ G n) (i : Fin (S.npole + (m + 1 - S.a))) :
    (Zset Sel hm θ σ n i).indicator (T.V n) = addPhysR Sel hm θ σ n i +
      (circle Sel hm θ σ n i).indicator (T.V n) +
      Fin.append (fun _ => (0 : Plane → ℝ)) (fun l => seedInner Sel n (Sel.ret hm l)) i := by
  have hd1 : Disjoint (assigned Sel hm θ σ n i) (circle Sel hm θ σ n i) :=
    Set.disjoint_left.2 fun x hx hx' => hx'.2.2.1 (assigned_mem_dom hg hx)
  have hd2 : Disjoint (assigned Sel hm θ σ n i ∪ circle Sel hm θ σ n i)
      (Fin.append (fun _ => (∅ : Set Plane)) (rInner Sel hm n) i) := by
    rw [Set.disjoint_left]
    rintro x (hx | hx) hx'
    · obtain ⟨l, -, hl⟩ := append_inner_sub Sel hm n i hx'; exact hx.1 (innerSet_mem_K hl)
    · obtain ⟨l, -, hl⟩ := append_inner_sub Sel hm n i hx'; exact hx.2.1 (innerSet_mem_K hl)
  have happ : (Fin.append (fun _ => (∅ : Set Plane)) (rInner Sel hm n) i).indicator (T.V n) =
      Fin.append (fun _ => (0 : Plane → ℝ)) (fun l => seedInner Sel n (Sel.ret hm l)) i := by
    induction i using Fin.addCases with
    | left l => rw [Fin.append_left, Fin.append_left, Set.indicator_empty]; rfl
    | right l => rw [Fin.append_right, Fin.append_right, seedInner_eq_indicator]
  unfold Zset
  rw [Set.indicator_union_of_disjoint hd2, Set.indicator_union_of_disjoint hd1, happ,
    addPhys_eq_indicator]
  rfl

theorem measurable_append_inner (n : ℕ) (i : Fin (S.npole + (m + 1 - S.a))) :
    Measurable (Fin.append (fun _ => (0 : Plane → ℝ)) (fun l => seedInner Sel n (Sel.ret hm l)) i) := by
  induction i using Fin.addCases with
  | left l => rw [Fin.append_left]; exact measurable_const
  | right l =>
    rw [Fin.append_right, seedInner_eq_indicator]
    exact (V_admissible T n).1.indicator (measurableSet_innerSet Sel n _)

theorem append_inner_nonneg (n : ℕ) (i : Fin (S.npole + (m + 1 - S.a))) (x : Plane) :
    0 ≤ Fin.append (fun _ => (0 : Plane → ℝ)) (fun l => seedInner Sel n (Sel.ret hm l)) i x := by
  induction i using Fin.addCases with
  | left l => rw [Fin.append_left]; exact le_rfl
  | right l =>
    rw [Fin.append_right, seedInner_eq_indicator]
    exact Set.indicator_nonneg (fun x _ => (V_admissible T n).2.1 x) x

theorem circleInd_ae_zero {n : ℕ} (hk : 0 < T.k n (m + 1)) (i : Fin (S.npole + (m + 1 - S.a)))
    {s : ℝ} (hs : 0 < s) (X : Plane) :
    rescale s X ((circle Sel hm θ σ n i).indicator (T.V n)) =ᵐ[volume] 0 :=
  rescale_ae_zero hk hs X fun x hx => circle_sub_sphere (by
    by_contra h; exact hx (Set.indicator_of_notMem h _))

/-- `(zadd)`, norm part, for the additions of the next stage. -/
theorem Z_lp {ν c c₁ C₁ C₂ : ℝ} {ε : ℕ → ℝ} {G : SimpleGraph (Fin (S.npole + (m + 1 - S.a)))}
    (h : Cut.CutSeqHyp (𝔘 : Filter ℕ) (transDataR Sel hm) θ σ ν c c₁ C₁ C₂ ε)
    (hk : ∀ n, 0 < T.k n (m + 1)) (hpos : ∀ n i, 0 < stepSR Sel hm n i)
    (hP : ∀ᶠ n in (𝔘 : Filter ℕ), TransGoodR Sel hm θ σ ν C₁ C₂ G n)
    (hI : ∀ e > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l,
      lpNorm (T.γ n) (rescale (T.k n m) (Sel.X n (Sel.ret hm l)) (seedInner Sel n (Sel.ret hm l))) ≤
        e * T.γ n) :
    ∀ e > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, lpNorm (T.γ n)
      (rescale (stepSR Sel hm n i) (stepXR Sel hm n i) ((Zset Sel hm θ σ n i).indicator (T.V n))) ≤
        e * T.γ n := by
  intro e he
  filter_upwards [(addPhys_zaddR Sel hm h hk hpos).1 (e / 2) (by positivity), hI (e / 2) (by positivity),
    hP] with n hA hIn hg i
  have hγ := T.γ_pos n
  have hVm := (V_admissible T n).1
  have hV0 := (V_admissible T n).2.1
  rw [Zind_eq hg, PoleCellsExt.rescale_add, PoleCellsExt.rescale_add]
  have hmA : Measurable (rescale (stepSR Sel hm n i) (stepXR Sel hm n i) (addPhysR Sel hm θ σ n i)) :=
    PoleCellsExt.measurable_rescale (hVm.indicator (measurableSet_addPhys_setR Sel hm θ σ n i)) _ _
  have hmC : Measurable (rescale (stepSR Sel hm n i) (stepXR Sel hm n i)
      ((circle Sel hm θ σ n i).indicator (T.V n))) :=
    PoleCellsExt.measurable_rescale (hVm.indicator (measurableSet_circle Sel hm θ σ n i)) _ _
  have hmI : Measurable (rescale (stepSR Sel hm n i) (stepXR Sel hm n i)
      (Fin.append (fun _ => (0 : Plane → ℝ)) (fun l => seedInner Sel n (Sel.ret hm l)) i)) :=
    PoleCellsExt.measurable_rescale (measurable_append_inner n i) _ _
  have h0A := PoleCellsExt.rescale_nonneg (addPhys_nonnegR Sel hm θ σ n i) (stepSR Sel hm n i)
    (stepXR Sel hm n i)
  have h0C := PoleCellsExt.rescale_nonneg
    (fun x => Set.indicator_nonneg (fun x _ => hV0 x) x : ∀ x,
      0 ≤ (circle Sel hm θ σ n i).indicator (T.V n) x) (stepSR Sel hm n i) (stepXR Sel hm n i)
  have h0I := PoleCellsExt.rescale_nonneg (append_inner_nonneg (Sel := Sel) (hm := hm) n i) (stepSR Sel hm n i)
    (stepXR Sel hm n i)
  have hmin := (PoleCellsExt.lpNorm_add_le hγ (hmA.add hmC) hmI
    (fun x => add_nonneg (h0A x) (h0C x)) h0I).trans
    (add_le_add (PoleCellsExt.lpNorm_add_le hγ hmA hmC h0A h0C) le_rfl)
  rw [lpNorm_of_ae_zero hγ (circleInd_ae_zero (hk n) i (hpos n i) _), add_zero] at hmin
  refine hmin.trans ?_
  have hIi : lpNorm (T.γ n) (rescale (stepSR Sel hm n i) (stepXR Sel hm n i)
      (Fin.append (fun _ => (0 : Plane → ℝ)) (fun l => seedInner Sel n (Sel.ret hm l)) i)) ≤ e / 2 * T.γ n := by
    induction i using Fin.addCases with
    | left l =>
      rw [Fin.append_left]
      have : rescale (stepSR Sel hm n (Fin.castAdd (m + 1 - S.a) l))
          (stepXR Sel hm n (Fin.castAdd (m + 1 - S.a) l)) (0 : Plane → ℝ) = 0 := by
        funext x; simp [rescale]
      rw [this, lpNorm_of_ae_zero hγ (Filter.EventuallyEq.refl _ _)]
      positivity
    | right l =>
      rw [Fin.append_right]
      have hs : stepSR Sel hm n (Fin.natAdd S.npole l) = T.k n m := by
        simp only [stepSR, Fin.append_right]
      have hx : stepXR Sel hm n (Fin.natAdd S.npole l) = Sel.X n (Sel.ret hm l) := by
        simp only [stepXR, Fin.append_right]; rfl
      rw [hs, hx]
      exact hIn l
  linarith [hA i]

/-- `(zadd)`, logarithmic moment part, for the additions of the next stage. -/
theorem Z_log {ν c c₁ C₁ C₂ : ℝ} {ε : ℕ → ℝ} {G : SimpleGraph (Fin (S.npole + (m + 1 - S.a)))}
    (h : Cut.CutSeqHyp (𝔘 : Filter ℕ) (transDataR Sel hm) θ σ ν c c₁ C₁ C₂ ε)
    (hk : ∀ n, 0 < T.k n (m + 1)) (hpos : ∀ n i, 0 < stepSR Sel hm n i)
    (hP : ∀ᶠ n in (𝔘 : Filter ℕ), TransGoodR Sel hm θ σ ν C₁ C₂ G n)
    (hI : ∀ e > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l : Fin (m + 1 - S.a), ∫⁻ x,
      ENNReal.ofReal (seedInner Sel n (Sel.ret hm l) x *
      (1 + T.γ n * Real.log (2 + T.k n m * ‖x - Sel.X n (Sel.ret hm l)‖)) ^ 2) ≤
        ENNReal.ofReal (e * T.γ n)) :
    ∀ e > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, ∫⁻ x, ENNReal.ofReal
      ((Zset Sel hm θ σ n i).indicator (T.V n) x *
        (1 + T.γ n * Real.log (2 + stepSR Sel hm n i * ‖x - stepXR Sel hm n i‖)) ^ 2) ≤
        ENNReal.ofReal (e * T.γ n) := by
  intro e he
  filter_upwards [(addPhys_zaddR Sel hm h hk hpos).2 (e / 2) (by positivity), hI (e / 2) (by positivity),
    hP] with n hA hIn hg i
  have hγ := T.γ_pos n
  have hVm := (V_admissible T n).1
  have hV0 := (V_admissible T n).2.1
  set w : Plane → ℝ := fun x => (1 + T.γ n * Real.log (2 + stepSR Sel hm n i * ‖x - stepXR Sel hm n i‖)) ^ 2
    with hw
  have hwm : Measurable w := by
    simp only [hw]
    exact ((measurable_const.add (measurable_const.mul (Real.measurable_log.comp
      (measurable_const.add (measurable_const.mul (measurable_id.sub measurable_const).norm))))).pow_const 2)
  have hw0 : ∀ x, 0 ≤ w x := fun x => sq_nonneg _
  have hC0 : ∀ x, 0 ≤ (circle Sel hm θ σ n i).indicator (T.V n) x :=
    fun x => Set.indicator_nonneg (fun x _ => hV0 x) x
  have hCae : (fun x => ENNReal.ofReal ((circle Sel hm θ σ n i).indicator (T.V n) x * w x)) =ᵐ[volume]
      0 := by
    refine ae_iff.2 (measure_mono_null (fun x hx => ?_) (circle_null Sel hm θ σ (hk n) i))
    by_contra hxc
    apply hx
    simp [Set.indicator_of_notMem hxc]
  have hpt : ∀ x, ENNReal.ofReal ((Zset Sel hm θ σ n i).indicator (T.V n) x * w x) =
      ENNReal.ofReal (addPhysR Sel hm θ σ n i x * w x) +
        ENNReal.ofReal ((circle Sel hm θ σ n i).indicator (T.V n) x * w x) +
        ENNReal.ofReal (Fin.append (fun _ => (0 : Plane → ℝ)) (fun l => seedInner Sel n (Sel.ret hm l)) i x * w x) := by
    intro x
    rw [Zind_eq hg, Pi.add_apply, Pi.add_apply, add_mul, add_mul, ENNReal.ofReal_add (by
        exact add_nonneg (mul_nonneg (addPhys_nonnegR Sel hm θ σ n i x) (hw0 x))
          (mul_nonneg (hC0 x) (hw0 x)))
        (mul_nonneg (append_inner_nonneg n i x) (hw0 x)),
      ENNReal.ofReal_add (mul_nonneg (addPhys_nonnegR Sel hm θ σ n i x) (hw0 x))
        (mul_nonneg (hC0 x) (hw0 x))]
  refine le_trans (le_of_eq (lintegral_congr hpt)) ?_
  have hmA : Measurable fun x => ENNReal.ofReal (addPhysR Sel hm θ σ n i x * w x) :=
    ENNReal.measurable_ofReal.comp ((hVm.indicator (measurableSet_addPhys_setR Sel hm θ σ n i)).mul hwm)
  have hmC : Measurable fun x => ENNReal.ofReal ((circle Sel hm θ σ n i).indicator (T.V n) x * w x) :=
    ENNReal.measurable_ofReal.comp ((hVm.indicator (measurableSet_circle Sel hm θ σ n i)).mul hwm)
  have hmI : Measurable fun x => ENNReal.ofReal
      (Fin.append (fun _ => (0 : Plane → ℝ)) (fun l => seedInner Sel n (Sel.ret hm l)) i x * w x) :=
    ENNReal.measurable_ofReal.comp ((measurable_append_inner n i).mul hwm)
  rw [lintegral_add_right _ hmI, lintegral_add_left hmA,
    lintegral_congr_ae hCae]
  simp only [Pi.zero_apply, lintegral_zero, add_zero]
  have hIi : ∫⁻ x, ENNReal.ofReal (Fin.append (fun _ => (0 : Plane → ℝ)) (fun l => seedInner Sel n (Sel.ret hm l)) i x *
      w x) ≤ ENNReal.ofReal (e / 2 * T.γ n) := by
    induction i using Fin.addCases with
    | left l => simp
    | right l =>
      have hs : stepSR Sel hm n (Fin.natAdd S.npole l) = T.k n m := by
        simp only [stepSR, Fin.append_right]
      have hx : stepXR Sel hm n (Fin.natAdd S.npole l) = Sel.X n (Sel.ret hm l) := by
        simp only [stepXR, Fin.append_right]; rfl
      simp only [hw, hs, hx, Fin.append_right]
      exact hIn l
  calc _ ≤ ENNReal.ofReal (e / 2 * T.γ n) + ENNReal.ofReal (e / 2 * T.γ n) :=
        add_le_add (hA i) hIi
    _ = ENNReal.ofReal (e * T.γ n) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

theorem Zset_finite (n : ℕ) (hk : 0 < T.k n (m + 1)) (i : Fin (S.npole + (m + 1 - S.a))) :
    volume (Zset Sel hm θ σ n i) < ⊤ := by
  have hsub : Zset Sel hm θ σ n i ⊆ closedBall ((T.k n (m + 1))⁻¹ • (transDataR Sel hm n).x i)
      ((T.k n (m + 1))⁻¹ * (2 * pA Sel hm θ n i)) ∪ ⋃ l, closedBall (Sel.X n l) (Sel.R n l) := by
    have hball : ∀ x, T.k n (m + 1) • x ∈ closedBall ((transDataR Sel hm n).x i) (2 * pA Sel hm θ n i) →
        x ∈ closedBall ((T.k n (m + 1))⁻¹ • (transDataR Sel hm n).x i)
          ((T.k n (m + 1))⁻¹ * (2 * pA Sel hm θ n i)) := by
      intro x hx
      rw [mem_closedBall, dist_smul_eq hk] at hx
      rw [mem_closedBall, le_inv_mul_iff₀ hk]
      exact hx
    rintro x ((hx | hx) | hx)
    · exact Or.inl (hball x (Cut.assignSet_subset i hx))
    · exact Or.inl (hball x hx.2.2.2.2.1)
    · obtain ⟨l, -, hl⟩ := append_inner_sub Sel hm n i hx
      exact Or.inr (Set.mem_iUnion.2 ⟨_, mem_closedBall.2 (by rw [dist_eq_norm]; exact hl.2.2.2)⟩)
  refine lt_of_le_of_lt (measure_mono hsub) (lt_of_le_of_lt (measure_union_le _ _) ?_)
  refine ENNReal.add_lt_top.2 ⟨measure_closedBall_lt_top, ?_⟩
  exact lt_of_le_of_lt (measure_iUnion_fintype_le _ _)
    (ENNReal.sum_lt_top.2 fun _ _ => measure_closedBall_lt_top)

theorem Zset_integrable (n : ℕ) (hk : 0 < T.k n (m + 1)) (i : Fin (S.npole + (m + 1 - S.a))) :
    Integrable ((Zset Sel hm θ σ n i).indicator (T.V n)) := by
  have hfin := Zset_finite (Sel := Sel) (hm := hm) (θ := θ) (σ := σ) n hk i
  haveI : IsFiniteMeasure (volume.restrict (Zset Sel hm θ σ n i)) :=
    isFiniteMeasure_restrict.2 hfin.ne
  have hγ := T.γ_pos n
  have h : IntegrableOn (T.V n) (Zset Sel hm θ σ n i) :=
    ((V_admissible T n).2.2.1.restrict _).integrable (by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
  exact IntegrableOn.integrable_indicator h (measurableSet_Zset Sel hm θ σ n i)

theorem Zset_mem_ball {ν C₁ C₂ : ℝ} {G : SimpleGraph (Fin (S.npole + (m + 1 - S.a)))} {n : ℕ}
    (hg : TransGoodR Sel hm θ σ ν C₁ C₂ G n) (hν : 0 ≤ ν) {i : Fin (S.npole + (m + 1 - S.a))}
    {x : Plane} (hx : x ∈ Zset Sel hm θ σ n i) :
    T.k n (m + 1) • x ∈ closedBall ((transDataR Sel hm n).x i) (2 * pA Sel hm θ n i) := by
  rcases hx with (hx | hx) | hx
  · exact Cut.assignSet_subset i hx
  · exact hx.2.2.2.2.1
  · obtain ⟨l, rfl, hl⟩ := append_inner_sub Sel hm n i hx
    have h1 := K_sub_closedBall hg hν _ (mem_K_of_newProt (innerSet_sub_newProt _ hl))
    exact closedBall_subset_closedBall (by linarith [(Cut.physA_pos (T := (transDataR Sel hm n).T)
      (θ := θ) (Fin.natAdd S.npole l)).le]) h1

/-- Each addition set lies in the closed component disc of its site. -/
theorem Zset_mem_cenBall {ν C₁ C₂ : ℝ} {G : SimpleGraph (Fin (S.npole + (m + 1 - S.a)))} {n : ℕ}
    (hg : TransGoodR Sel hm θ σ ν C₁ C₂ G n) (hν : 0 ≤ ν) {i : Fin (S.npole + (m + 1 - S.a))}
    {x : Plane} (hx : x ∈ Zset Sel hm θ σ n i) :
    T.k n (m + 1) • x ∈ closedBall ((transDataR Sel hm n).x (cn Sel hm θ σ n i))
      (2 * pA Sel hm θ n (cn Sel hm θ σ n i)) := by
  rcases hx with (hx | hx) | hx
  · exact ball_subset_closedBall (assignSet_sub_compDisc hg i hx)
  · rw [hx.2.2.2.1]; exact hx.2.2.2.2.1
  · obtain ⟨l, rfl, hl⟩ := append_inner_sub Sel hm n i hx
    exact ball_subset_closedBall
      (K_sub_compDisc hg hν _ (mem_K_of_newProt (innerSet_sub_newProt _ hl)))

/-- From the primitive disc of the transition to the field form of the extent. -/
theorem mem_closedBall_of_smul {k s θ : ℝ} (hk : 0 < k) (hs : 0 < s) {x X : Plane}
    (h : k • x ∈ closedBall (k • X) (2 * Real.exp ((θ - 1) * Real.log (s / k)))) :
    x ∈ closedBall X (2 * Real.exp (θ * Real.log (s / k)) / s) := by
  rw [mem_closedBall, dist_smul₀, Real.norm_eq_abs, abs_of_pos hk] at h
  rw [mem_closedBall, le_div_iff₀ hs]
  have e : Real.exp ((θ - 1) * Real.log (s / k)) = Real.exp (θ * Real.log (s / k)) * (k / s) := by
    rw [sub_mul, one_mul, Real.exp_sub, Real.exp_log (div_pos hs hk)]; field_simp
  rw [e] at h
  have : k * dist x X * s ≤ 2 * (Real.exp (θ * Real.log (s / k)) * (k / s)) * s :=
    mul_le_mul_of_nonneg_right h hs.le
  have e2 : 2 * (Real.exp (θ * Real.log (s / k)) * (k / s)) * s =
      k * (2 * Real.exp (θ * Real.log (s / k))) := by field_simp
  rw [e2] at this
  nlinarith

end StepCells

end LTFixedRank
