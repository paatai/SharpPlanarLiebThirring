import LTFixedRank.Optimizer.Existence.Basic
import LTFixedRank.Asymp.Ultra
import LTFixedRank.Basic.Exponents

/-!
# Weak limits of bounded sequences of potentials along `𝔘`

Mathlib has no `Lᵖ`–`L^q` duality, so weak sequential compactness of bounded sets of `Lᵖ` is
proved here directly for nonnegative potentials: the truncations `min(V n, k) 1_{B(0,k)}` are
bounded in `L²`, have weak `L²` limits `W k` along `𝔘` (Riesz representation in the Hilbert space
`L²`), the `W k` increase with `k`, and their supremum `W` is the weak limit, with
`∫ W^p ≤ sup_n ∫ (V n)^p`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

/-! ### Weak limits in a Hilbert space -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A bounded sequence in a real Hilbert space has a weak limit along `𝔘`. -/
theorem exists_weakLimit_hilbert {u : ℕ → H} {M : ℝ} (hu : ∀ n, ‖u n‖ ≤ M) :
    ∃ w : H, ∀ v : H, Tendsto (fun n => ⟪u n, v⟫_ℝ) (𝔘 : Filter ℕ) (𝓝 ⟪w, v⟫_ℝ) := by
  have hbdd : ∀ v : H, IsBdd fun n => ⟪u n, v⟫_ℝ := fun v =>
    ⟨M * ‖v‖, Eventually.of_forall fun n =>
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hu n) (norm_nonneg v))⟩
  have ht : ∀ v : H, Tendsto (fun n => ⟪u n, v⟫_ℝ) (𝔘 : Filter ℕ) (𝓝 (ulim fun n => ⟪u n, v⟫_ℝ)) :=
    fun v => (hbdd v).tendsto_ulim
  let φ : H →ₗ[ℝ] ℝ :=
    { toFun := fun v => ulim fun n => ⟪u n, v⟫_ℝ
      map_add' := fun v v' => by
        refine tendsto_nhds_unique (ht (v + v')) ?_
        simp_rw [inner_add_right]
        exact (ht v).add (ht v')
      map_smul' := fun c v => by
        refine tendsto_nhds_unique (ht (c • v)) ?_
        simp_rw [inner_smul_right]
        exact (ht v).const_mul c }
  have hM : 0 ≤ M := (norm_nonneg _).trans (hu 0)
  let ψ : StrongDual ℝ H := φ.mkContinuous M fun v => by
    have : |φ v| ≤ M * ‖v‖ := by
      have h := ht v
      refine le_of_tendsto (h.abs) (Eventually.of_forall fun n => ?_)
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hu n) (norm_nonneg v))
    simpa [Real.norm_eq_abs] using this
  refine ⟨(InnerProductSpace.toDual ℝ H).symm ψ, fun v => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact ht v

end Hilbert

/-- A bounded sequence of `L²` functions on the plane has a weak `L²` limit along `𝔘`. -/
theorem exists_weakLimit_L2 {u : ℕ → Plane → ℝ} (hu : ∀ n, MemLp (u n) 2) {M : ℝ≥0∞}
    (hM : M ≠ ⊤) (huM : ∀ n, eLpNorm (u n) 2 ≤ M) :
    ∃ w : Plane → ℝ, MemLp w 2 ∧ ∀ g : Plane → ℝ, MemLp g 2 →
      Tendsto (fun n => ∫ x, u n x * g x) (𝔘 : Filter ℕ) (𝓝 (∫ x, w x * g x)) := by
  obtain ⟨w, hw⟩ := exists_weakLimit_hilbert (u := fun n => (hu n).toLp) (M := M.toReal)
    (fun n => by
      rw [Lp.norm_toLp]
      exact ENNReal.toReal_mono hM (huM n))
  refine ⟨w, Lp.memLp w, fun g hg => ?_⟩
  have h1 := hw hg.toLp
  have h2 : ⟪w, hg.toLp⟫_ℝ = ∫ x, w x * g x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
    simp [mul_comm]
  rw [h2] at h1
  refine h1.congr fun n => ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(hu n).coeFn_toLp, hg.coeFn_toLp] with x hx1 hx2
  rw [hx1, hx2]
  simp [mul_comm]

/-! ### Comparison of weak limits -/

lemma integrableOn_of_memLp_two {f : Plane → ℝ} (hf : MemLp f 2) {s : Set Plane}
    (hs : volume s < ⊤) : IntegrableOn f s := by
  have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hs⟩
  exact (hf.restrict s).integrable (by norm_num)

lemma memLp_two_indicator_one {s : Set Plane} (hs : MeasurableSet s) (hs' : volume s < ⊤) :
    MemLp (s.indicator (1 : Plane → ℝ)) 2 :=
  memLp_indicator_const 2 hs.nullMeasurableSet 1 (Or.inr hs'.ne)

lemma integral_mul_indicator_one (f : Plane → ℝ) {s : Set Plane} (hs : MeasurableSet s) :
    ∫ x, f x * s.indicator (1 : Plane → ℝ) x = ∫ x in s, f x := by
  rw [← integral_indicator hs]
  congr 1
  funext x
  by_cases hx : x ∈ s <;> simp [hx]

/-- If `u n ≤ v n` pointwise and both converge weakly on finite-measure sets, the limits are
ordered almost everywhere. -/
lemma ae_le_of_tendsto_setIntegral {u v : ℕ → Plane → ℝ} {A B : Plane → ℝ}
    (huv : ∀ n x, u n x ≤ v n x)
    (hu : ∀ n s, MeasurableSet s → volume s < ⊤ → IntegrableOn (u n) s)
    (hv : ∀ n s, MeasurableSet s → volume s < ⊤ → IntegrableOn (v n) s)
    (hA : ∀ s, MeasurableSet s → volume s < ⊤ → IntegrableOn A s)
    (hB : ∀ s, MeasurableSet s → volume s < ⊤ → IntegrableOn B s)
    (htA : ∀ s, MeasurableSet s → volume s < ⊤ →
      Tendsto (fun n => ∫ x in s, u n x) (𝔘 : Filter ℕ) (𝓝 (∫ x in s, A x)))
    (htB : ∀ s, MeasurableSet s → volume s < ⊤ →
      Tendsto (fun n => ∫ x in s, v n x) (𝔘 : Filter ℕ) (𝓝 (∫ x in s, B x))) :
    A ≤ᵐ[volume] B := by
  have h := ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite (μ := volume) (f := B - A)
    (fun s hs hs' => (hB s hs hs').sub (hA s hs hs')) (fun s hs hs' => by
      rw [Pi.sub_def, integral_sub (hB s hs hs') (hA s hs hs'), sub_nonneg]
      exact le_of_tendsto_of_tendsto (htA s hs hs') (htB s hs hs')
        (Eventually.of_forall fun n => setIntegral_mono_on (hu n s hs hs') (hv n s hs hs') hs
          fun x _ => huv n x))
  filter_upwards [h] with x hx
  simpa [sub_nonneg] using hx

/-! ### Truncations -/

/-- The truncation `min(f, k+1) 1_{B(0,k+1)}`. -/
def trunc (k : ℕ) (f : Plane → ℝ) : Plane → ℝ :=
  (Metric.ball (0 : Plane) (k + 1)).indicator fun x => min (f x) (k + 1)

/-- The cap `(k+1) 1_{B(0,k+1)}` dominating `trunc k f`. -/
def cap (k : ℕ) : Plane → ℝ := (Metric.ball (0 : Plane) (k + 1)).indicator fun _ => (k + 1 : ℝ)

section Trunc

variable {f : Plane → ℝ} (hf : ∀ x, 0 ≤ f x) (k : ℕ)
include hf

lemma trunc_nonneg (x : Plane) : 0 ≤ trunc k f x :=
  Set.indicator_nonneg (fun y _ => le_min (hf y) (by positivity)) x

omit hf in
lemma trunc_le_cap (x : Plane) : trunc k f x ≤ cap k x := by
  unfold trunc cap
  by_cases hx : x ∈ Metric.ball (0 : Plane) (k + 1) <;> simp [hx]

lemma trunc_le_self (x : Plane) : trunc k f x ≤ f x := by
  unfold trunc
  by_cases hx : x ∈ Metric.ball (0 : Plane) (k + 1) <;> simp [hx, hf x]

lemma trunc_le_trunc_succ (x : Plane) : trunc k f x ≤ trunc (k + 1) f x := by
  unfold trunc
  have hsub : Metric.ball (0 : Plane) (k + 1) ⊆ Metric.ball (0 : Plane) ((k + 1 : ℕ) + 1) :=
    Metric.ball_subset_ball (by push_cast; linarith)
  by_cases hx : x ∈ Metric.ball (0 : Plane) (k + 1)
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hsub hx)]
    exact min_le_min le_rfl (by push_cast; linarith)
  · rw [Set.indicator_of_notMem hx]
    exact Set.indicator_nonneg (fun y _ => le_min (hf y) (by positivity)) x

omit hf in
lemma measurable_trunc (hm : Measurable f) : Measurable (trunc k f) :=
  (hm.min measurable_const).indicator measurableSet_ball

end Trunc

lemma measurable_cap (k : ℕ) : Measurable (cap k) :=
  measurable_const.indicator measurableSet_ball

lemma cap_nonneg (k : ℕ) (x : Plane) : 0 ≤ cap k x :=
  Set.indicator_nonneg (fun _ _ => by positivity) x

lemma memLp_cap (k : ℕ) (p : ℝ≥0∞) : MemLp (cap k) p :=
  memLp_indicator_const p measurableSet_ball.nullMeasurableSet _
    (Or.inr measure_ball_lt_top.ne)

lemma integrableOn_cap (k : ℕ) (s : Set Plane) : IntegrableOn (cap k) s :=
  (memLp_one_iff_integrable.1 (memLp_cap k 1)).integrableOn

lemma memLp_of_le_cap {g : Plane → ℝ} (hg : Measurable g) (k : ℕ) (h0 : ∀ x, 0 ≤ g x)
    (h : ∀ x, g x ≤ cap k x) (p : ℝ≥0∞) : MemLp g p :=
  (memLp_cap k p).of_le hg.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (h0 x), Real.norm_of_nonneg (cap_nonneg k x)]
    exact h x)

lemma eLpNorm_le_of_le_cap {g : Plane → ℝ} (hg : Measurable g) (k : ℕ) (h0 : ∀ x, 0 ≤ g x)
    (h : ∀ x, g x ≤ cap k x) (p : ℝ≥0∞) : eLpNorm g p ≤ eLpNorm (cap k) p :=
  eLpNorm_mono hg.aestronglyMeasurable fun x => by
    rw [Real.norm_of_nonneg (h0 x), Real.norm_of_nonneg (cap_nonneg k x)]
    exact h x

/-- Pointwise tail bound: `f - min(f, K) ≤ f^{1+γ} / K^γ`. -/
lemma sub_min_le_rpow {γ : ℝ} (hγ : 0 < γ) {a K : ℝ} (ha : 0 ≤ a) (hK : 0 < K) :
    a - min a K ≤ a ^ (1 + γ) / K ^ γ := by
  rcases le_or_gt a K with h | h
  · rw [min_eq_left h, sub_self]
    positivity
  · rw [min_eq_right h.le]
    have ha' : 0 < a := hK.trans h
    have h1 : K ^ γ ≤ a ^ γ := Real.rpow_le_rpow hK.le h.le hγ.le
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hK γ), Real.rpow_add ha', Real.rpow_one]
    nlinarith [Real.rpow_pos_of_pos hK γ]

/-- A measurable function bounded by `M` and vanishing off `B(0,R)` is in every `L^p`. -/
lemma memLp_of_bdd_ball {g : Plane → ℝ} (hg : AEStronglyMeasurable g) {M R : ℝ}
    (hM : ∀ x, |g x| ≤ M) (hR : ∀ x, x ∉ Metric.ball (0 : Plane) R → g x = 0) (p : ℝ≥0∞) :
    MemLp g p := by
  have hc : MemLp ((Metric.ball (0 : Plane) R).indicator fun _ => M) p :=
    memLp_indicator_const p measurableSet_ball.nullMeasurableSet _ (Or.inr measure_ball_lt_top.ne)
  refine hc.of_le hg (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Metric.ball (0 : Plane) R
  · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (hM x).trans (le_abs_self M)
  · rw [hR x hx, Set.indicator_of_notMem hx]

/-- Weak limits of the truncations: nonnegative, below the cap, increasing in `k`. -/
lemma exists_weakLimit_trunc {γ : ℝ} {V : ℕ → Plane → ℝ} (hV : ∀ n, IsPot γ (V n)) :
    ∃ w : ℕ → Plane → ℝ, (∀ k, Measurable (w k)) ∧ (∀ k x, 0 ≤ w k x) ∧
      (∀ k x, w k x ≤ cap k x) ∧ (∀ k, w k ≤ᵐ[volume] w (k + 1)) ∧
      ∀ k g, MemLp g 2 →
        Tendsto (fun n => ∫ x, trunc k (V n) x * g x) (𝔘 : Filter ℕ) (𝓝 (∫ x, w k x * g x)) := by
  have hTmeas : ∀ k n, Measurable (trunc k (V n)) := fun k n => measurable_trunc k (hV n).1
  have hT0 : ∀ k n x, 0 ≤ trunc k (V n) x := fun k n => trunc_nonneg (hV n).2.1 k
  have hTcap : ∀ k n x, trunc k (V n) x ≤ cap k x := fun k n => trunc_le_cap k
  have hTL2 : ∀ k n, MemLp (trunc k (V n)) 2 := fun k n =>
    memLp_of_le_cap (hTmeas k n) k (hT0 k n) (hTcap k n) 2
  have hW : ∀ k, ∃ w : Plane → ℝ, MemLp w 2 ∧ ∀ g : Plane → ℝ, MemLp g 2 →
      Tendsto (fun n => ∫ x, trunc k (V n) x * g x) (𝔘 : Filter ℕ) (𝓝 (∫ x, w x * g x)) :=
    fun k => exists_weakLimit_L2 (hTL2 k) (memLp_cap k 2).eLpNorm_ne_top
      (fun n => eLpNorm_le_of_le_cap (hTmeas k n) k (hT0 k n) (hTcap k n) 2)
  choose w hwL2 hwlim using hW
  have hset : ∀ k s, MeasurableSet s → volume s < ⊤ →
      Tendsto (fun n => ∫ x in s, trunc k (V n) x) (𝔘 : Filter ℕ) (𝓝 (∫ x in s, w k x)) := by
    intro k s hs hs'
    have := hwlim k _ (memLp_two_indicator_one hs hs')
    simpa only [integral_mul_indicator_one _ hs] using this
  have hTon : ∀ k n s, MeasurableSet s → volume s < ⊤ → IntegrableOn (trunc k (V n)) s :=
    fun k n s _ hs' => integrableOn_of_memLp_two (hTL2 k n) hs'
  have hwon : ∀ k s, MeasurableSet s → volume s < ⊤ → IntegrableOn (w k) s :=
    fun k s _ hs' => integrableOn_of_memLp_two (hwL2 k) hs'
  have hw0 : ∀ k, (0 : Plane → ℝ) ≤ᵐ[volume] w k := fun k =>
    ae_le_of_tendsto_setIntegral (u := fun _ => 0) (v := fun n => trunc k (V n))
      (fun n x => hT0 k n x) (fun _ _ _ _ => integrableOn_zero) (hTon k)
      (fun _ _ _ => integrableOn_zero) (hwon k)
      (fun s _ _ => by simp) (hset k)
  have hwcap : ∀ k, w k ≤ᵐ[volume] cap k := fun k =>
    ae_le_of_tendsto_setIntegral (u := fun n => trunc k (V n)) (v := fun _ => cap k)
      (fun n x => hTcap k n x) (hTon k) (fun _ s _ _ => integrableOn_cap k s) (hwon k)
      (fun s _ _ => integrableOn_cap k s) (hset k) (fun s _ _ => tendsto_const_nhds)
  have hwmono : ∀ k, w k ≤ᵐ[volume] w (k + 1) := fun k =>
    ae_le_of_tendsto_setIntegral (u := fun n => trunc k (V n)) (v := fun n => trunc (k + 1) (V n))
      (fun n x => trunc_le_trunc_succ (hV n).2.1 k x) (hTon k) (hTon (k + 1)) (hwon k)
      (hwon (k + 1)) (hset k) (hset (k + 1))
  -- measurable, clamped representatives
  let wm : ℕ → Plane → ℝ := fun k => (hwL2 k).aestronglyMeasurable.mk (w k)
  have hwm : ∀ k, wm k =ᵐ[volume] w k := fun k => ((hwL2 k).aestronglyMeasurable.ae_eq_mk).symm
  let w' : ℕ → Plane → ℝ := fun k x => max 0 (min (wm k x) (cap k x))
  have hw' : ∀ k, w' k =ᵐ[volume] w k := by
    intro k
    filter_upwards [hwm k, hw0 k, hwcap k] with x h1 h2 h3
    simp only [w', h1]
    rw [min_eq_left h3, max_eq_right (by simpa using h2)]
  refine ⟨w', fun k => ?_, fun k x => le_max_left _ _, fun k x => ?_, fun k => ?_, fun k g hg => ?_⟩
  · exact measurable_const.max
      (((hwL2 k).aestronglyMeasurable.stronglyMeasurable_mk.measurable).min (measurable_cap k))
  · exact max_le (cap_nonneg k x) (min_le_right _ _)
  · filter_upwards [hw' k, hw' (k + 1), hwmono k] with x h1 h2 h3
    rw [h1, h2]
    exact h3
  · have : ∫ x, w' k x * g x = ∫ x, w k x * g x :=
      integral_congr_ae (by filter_upwards [hw' k] with x hx; rw [hx])
    rw [this]
    exact hwlim k g hg

lemma integral_rpow_le_of_potentialNorm_le {γ : ℝ} {f : Plane → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) {c : ℝ} (hc : potentialNorm γ f ≤ ENNReal.ofReal c) (hc0 : 0 ≤ c) :
    ∫ x, f x ^ (1 + γ) ≤ c := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => Real.rpow_nonneg (hf0 x) _)
    (hf.pow_const _).aestronglyMeasurable]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hc
  rwa [ENNReal.toReal_ofReal hc0] at this

lemma potentialNorm_mono {γ : ℝ} (hγ : 0 < γ) {f g : Plane → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hfg : ∀ x, f x ≤ g x) : potentialNorm γ f ≤ potentialNorm γ g :=
  lintegral_mono fun x => ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (hf0 x) (hfg x) (by linarith))

/-- The weak limit of truncations inherits the `L^p` bound. -/
lemma integral_rpow_le_of_tendsto {γ : ℝ} (hγ : 0 < γ) {V : ℕ → Plane → ℝ}
    (hV : ∀ n, IsPot γ (V n)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ n, potentialNorm γ (V n) ≤ ENNReal.ofReal c) {k : ℕ} {a : Plane → ℝ}
    (ha : Measurable a) (ha0 : ∀ x, 0 ≤ a x) (hacap : ∀ x, a x ≤ cap k x)
    (hlim : ∀ g, MemLp g 2 →
      Tendsto (fun n => ∫ x, trunc k (V n) x * g x) (𝔘 : Filter ℕ) (𝓝 (∫ x, a x * g x))) :
    ∫ x, a x ^ (1 + γ) ≤ c := by
  have hpq := Exps.holderConjugate hγ
  have hcapb : ∀ x, cap k x ≤ k + 1 := fun x => by
    unfold cap
    by_cases hx : x ∈ Metric.ball (0 : Plane) (k + 1) <;> simp [hx]; positivity
  have hcap0 : ∀ x, x ∉ Metric.ball (0 : Plane) (k + 1) → cap k x = 0 := fun x hx => by
    simp [cap, hx]
  have ha0' : ∀ x, x ∉ Metric.ball (0 : Plane) (k + 1) → a x = 0 := fun x hx =>
    le_antisymm ((hacap x).trans (hcap0 x hx).le) (ha0 x)
  set h : Plane → ℝ := fun x => a x ^ γ with hh
  have hhm : Measurable h := ha.pow_const γ
  have hh0 : ∀ x, 0 ≤ h x := fun x => Real.rpow_nonneg (ha0 x) γ
  have hhb : ∀ x, |h x| ≤ ((k : ℝ) + 1) ^ γ := fun x => by
    rw [abs_of_nonneg (hh0 x)]
    exact Real.rpow_le_rpow (ha0 x) ((hacap x).trans (hcapb x)) hγ.le
  have hhz : ∀ x, x ∉ Metric.ball (0 : Plane) (k + 1) → h x = 0 := fun x hx => by
    simp [hh, ha0' x hx, Real.zero_rpow hγ.ne']
  have hhLp : ∀ p, MemLp h p := memLp_of_bdd_ball hhm.aestronglyMeasurable hhb hhz
  have hah : ∀ x, a x * h x = a x ^ (1 + γ) := fun x => by
    rcases (ha0 x).eq_or_lt with h0 | hpos
    · rw [← h0]; simp [hh, Real.zero_rpow (by linarith : (1 + γ) ≠ 0)]
    · rw [hh, Real.rpow_add hpos, Real.rpow_one]
  have hhq : ∀ x, h x ^ Exps.Q γ = a x ^ (1 + γ) := fun x => by
    rw [hh, ← Real.rpow_mul (ha0 x), Exps.gamma_mul_Q hγ]; rfl
  set X := ∫ x, a x ^ (1 + γ) with hX
  have hX0 : 0 ≤ X := integral_nonneg fun x => Real.rpow_nonneg (ha0 x) _
  -- Hölder for each `n`
  have hbound : ∀ n, ∫ x, trunc k (V n) x * h x ≤ c ^ (1 / Exps.p γ) * X ^ (1 / Exps.Q γ) := by
    intro n
    have hT0 := trunc_nonneg (hV n).2.1 k
    have hTm := measurable_trunc k (hV n).1
    have hTb : ∀ x, |trunc k (V n) x| ≤ k + 1 := fun x => by
      rw [abs_of_nonneg (hT0 x)]; exact (trunc_le_cap k x).trans (hcapb x)
    have hTz : ∀ x, x ∉ Metric.ball (0 : Plane) (k + 1) → trunc k (V n) x = 0 := fun x hx => by
      simp [trunc, hx]
    have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (Eventually.of_forall hT0)
      (Eventually.of_forall hh0) (memLp_of_bdd_ball hTm.aestronglyMeasurable hTb hTz _) (hhLp _)
    refine hH.trans (mul_le_mul ?_ (le_of_eq ?_) (Real.rpow_nonneg (integral_nonneg fun x =>
      Real.rpow_nonneg (hh0 x) _) _) (Real.rpow_nonneg hc0 _))
    · refine Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (hT0 x) _) ?_
        (by have := (Exps.p_pos hγ); positivity)
      refine integral_rpow_le_of_potentialNorm_le hTm hT0 ?_ hc0
      exact (potentialNorm_mono hγ hT0 (trunc_le_self (hV n).2.1 k)).trans (hc n)
    · simp_rw [hhq]
      rfl
  have hXle : X ≤ c ^ (1 / Exps.p γ) * X ^ (1 / Exps.Q γ) := by
    have hlimit := hlim h (hhLp 2)
    have : ∫ x, a x * h x = X := by simp_rw [hah]; rfl
    rw [this] at hlimit
    exact le_of_tendsto hlimit (Eventually.of_forall hbound)
  rcases hX0.eq_or_lt with h0 | hXpos
  · rw [← h0]; exact hc0
  · have hsplit : X = X ^ (1 / Exps.p γ) * X ^ (1 / Exps.Q γ) := by
      rw [← Real.rpow_add hXpos, Exps.inv_p_add_inv_Q hγ, Real.rpow_one]
    have hQpos : 0 < X ^ (1 / Exps.Q γ) := Real.rpow_pos_of_pos hXpos _
    have h1 : X ^ (1 / Exps.p γ) ≤ c ^ (1 / Exps.p γ) := by
      have := hXle
      rw [hsplit] at this
      nth_rewrite 2 [← hsplit] at this
      have h2 : X ^ (1 / Exps.p γ) * X ^ (1 / Exps.Q γ) ≤
          c ^ (1 / Exps.p γ) * X ^ (1 / Exps.Q γ) := by
        calc _ = X := hsplit.symm
          _ ≤ _ := hXle
      exact le_of_mul_le_mul_right h2 hQpos
    have hp' : 0 < 1 / Exps.p γ := by have := Exps.p_pos hγ; positivity
    exact (Real.rpow_le_rpow_iff hX0 hc0 hp').1 h1

lemma abs_sub_le_three' (a b c d : ℝ) : |a - d| ≤ |a - b| + |b - c| + |c - d| :=
  (abs_sub_le a c d).trans (by linarith [abs_sub_le a b c])

/-- Weak sequential compactness of bounded sets of nonnegative potentials in `L^{1+γ}`, along
`𝔘`, tested against `L^q` with `q = (1+γ)/γ`. -/
theorem exists_weakLimit {γ : ℝ} (hγ : 0 < γ) {V : ℕ → Plane → ℝ} (hV : ∀ n, IsPot γ (V n))
    {c : ℝ} (hc : ∀ n, potentialNorm γ (V n) ≤ ENNReal.ofReal c) :
    ∃ W : Plane → ℝ, IsPot γ W ∧ potentialNorm γ W ≤ ENNReal.ofReal c ∧
      ∀ g : Plane → ℝ, MemLp g (ENNReal.ofReal ((1 + γ) / γ)) →
        Tendsto (fun n => ∫ x, V n x * g x) (𝔘 : Filter ℕ) (𝓝 (∫ x, W x * g x)) := by
  have hp : 0 < 1 + γ := by linarith
  have hpq : (1 + γ).HolderConjugate ((1 + γ) / γ) := Exps.holderConjugate hγ
  have : ENNReal.HolderTriple (ENNReal.ofReal (1 + γ)) (ENNReal.ofReal ((1 + γ) / γ)) 1 :=
    hpq.ennrealOfReal
  set c' := max c 0 with hc'def
  have hc0 : 0 ≤ c' := le_max_right _ _
  have hcc : ENNReal.ofReal c' = ENNReal.ofReal c := by
    rcases le_total c 0 with h | h
    · rw [hc'def, max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
    · rw [hc'def, max_eq_left h]
  have hc' : ∀ n, potentialNorm γ (V n) ≤ ENNReal.ofReal c' := fun n => hcc ▸ hc n
  obtain ⟨w, hwm, hw0, hwcap, hwmono, hwlim⟩ := exists_weakLimit_trunc hV
  have hwp : ∀ k, ∫ x, w k x ^ (1 + γ) ≤ c' := fun k =>
    integral_rpow_le_of_tendsto hγ hV hc0 hc' (hwm k) (hw0 k) (hwcap k) (hwlim k)
  have hmono_ae : ∀ᵐ x ∂volume, Monotone fun k => w k x := by
    filter_upwards [ae_all_iff.2 hwmono] with x hx
    exact monotone_nat_of_le_succ hx
  set S : Plane → ℝ≥0∞ := fun x => ⨆ k, ENNReal.ofReal (w k x) with hSdef
  have hSm : Measurable S := Measurable.iSup fun k => ENNReal.measurable_ofReal.comp (hwm k)
  set W : Plane → ℝ := fun x => (S x).toReal with hWdef
  have hWm : Measurable W := hSm.ennreal_toReal
  have hW0 : ∀ x, 0 ≤ W x := fun x => ENNReal.toReal_nonneg
  have hcapb : ∀ k x, cap k x ≤ k + 1 := fun k x => by
    unfold cap
    by_cases hx : x ∈ Metric.ball (0 : Plane) (k + 1) <;> simp [hx]; positivity
  have hFk : ∀ k, ∫⁻ x, ENNReal.ofReal (w k x ^ (1 + γ)) ≤ ENNReal.ofReal c' := by
    intro k
    have hint : Integrable fun x => w k x ^ (1 + γ) := by
      refine memLp_one_iff_integrable.1 (memLp_of_bdd_ball ((hwm k).pow_const _).aestronglyMeasurable
        (M := ((k : ℝ) + 1) ^ (1 + γ)) (R := k + 1) (fun x => ?_) (fun x hx => ?_) 1)
      · rw [abs_of_nonneg (Real.rpow_nonneg (hw0 k x) _)]
        exact Real.rpow_le_rpow (hw0 k x) ((hwcap k x).trans (hcapb k x)) hp.le
      · have : w k x = 0 := le_antisymm ((hwcap k x).trans (by simp [cap, hx])) (hw0 k x)
        rw [this, Real.zero_rpow hp.ne']
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => Real.rpow_nonneg (hw0 k x) _)]
    exact ENNReal.ofReal_le_ofReal (hwp k)
  have hSp : ∫⁻ x, S x ^ (1 + γ) ≤ ENNReal.ofReal c' := by
    have hS : ∀ x, S x ^ (1 + γ) = ⨆ k, ENNReal.ofReal (w k x ^ (1 + γ)) := fun x => by
      rw [hSdef, ENNReal.iSup_rpow_of_pos hp]
      congr 1
      funext k
      rw [ENNReal.ofReal_rpow_of_nonneg (hw0 k x) hp.le]
    simp_rw [hS]
    rw [lintegral_iSup' (f := fun k x => ENNReal.ofReal (w k x ^ (1 + γ)))
      (fun k => (ENNReal.measurable_ofReal.comp
      ((hwm k).pow_const _)).aemeasurable)]
    · exact iSup_le hFk
    · filter_upwards [hmono_ae] with x hx
      intro i j hij
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hw0 i x) (hx hij) hp.le)
  have hSfin : ∀ᵐ x ∂volume, S x < ⊤ := by
    have h1 : ∀ᵐ x ∂volume, S x ^ (1 + γ) < ⊤ :=
      ae_lt_top (hSm.pow_const _) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSp)
    filter_upwards [h1] with x hx
    exact (ENNReal.rpow_lt_top_iff_of_pos hp).1 hx
  have hpot : potentialNorm γ W ≤ ENNReal.ofReal c' := by
    refine le_trans (lintegral_mono fun x => ?_) hSp
    rw [← ENNReal.ofReal_rpow_of_nonneg (hW0 x) hp.le]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp.le
  have hWLp : MemLp W (ENNReal.ofReal (1 + γ)) := by
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simp; linarith)
      ENNReal.ofReal_ne_top hWm.aestronglyMeasurable]
    have : ∀ x, ‖W x‖ₑ ^ (ENNReal.ofReal (1 + γ)).toReal = ENNReal.ofReal (W x ^ (1 + γ)) := by
      intro x
      rw [ENNReal.toReal_ofReal hp.le, Real.eNorm_eq_ofReal (hW0 x),
        ENNReal.ofReal_rpow_of_nonneg (hW0 x) hp.le]
    simp_rw [this]
    exact lt_of_le_of_lt hpot ENNReal.ofReal_lt_top
  have hWpot : IsPot γ W := ⟨hWm, hW0, hWLp⟩
  refine ⟨W, hWpot, hcc ▸ hpot, ?_⟩
  -- the truncation limits increase to `W`
  have hwW : ∀ᵐ x ∂volume, Tendsto (fun k => w k x) atTop (𝓝 (W x)) ∧ ∀ k, w k x ≤ W x := by
    filter_upwards [hmono_ae, hSfin] with x hx hfin
    have hS : Tendsto (fun k => ENNReal.ofReal (w k x)) atTop (𝓝 (S x)) :=
      tendsto_atTop_iSup fun i j hij => ENNReal.ofReal_le_ofReal (hx hij)
    refine ⟨?_, fun k => ?_⟩
    · have := (ENNReal.tendsto_toReal hfin.ne).comp hS
      simpa [Function.comp_def, ENNReal.toReal_ofReal (hw0 _ x)] using this
    · have := ENNReal.toReal_mono hfin.ne (le_iSup (fun k => ENNReal.ofReal (w k x)) k)
      rwa [ENNReal.toReal_ofReal (hw0 k x)] at this
  have hVint : ∀ n, ∫ x, V n x ^ (1 + γ) ≤ c' := fun n =>
    integral_rpow_le_of_potentialNorm_le (hV n).1 (hV n).2.1 (hc' n) hc0
  have hWint : ∫ x, W x ^ (1 + γ) ≤ c' :=
    integral_rpow_le_of_potentialNorm_le hWm hW0 hpot hc0
  -- convergence for bounded test functions with bounded support
  have hnice : ∀ g : Plane → ℝ, AEStronglyMeasurable g → ∀ M ρ : ℝ, (∀ x, |g x| ≤ M) →
      (∀ x, x ∉ Metric.ball (0 : Plane) ρ → g x = 0) →
      Tendsto (fun n => ∫ x, V n x * g x) (𝔘 : Filter ℕ) (𝓝 (∫ x, W x * g x)) := by
    intro g hgm M ρ hgM hgρ
    have hgLp : ∀ p, MemLp g p := memLp_of_bdd_ball hgm hgM hgρ
    have hM : 0 ≤ M := (abs_nonneg _).trans (hgM 0)
    have h3 : Tendsto (fun k => ∫ x, w k x * g x) atTop (𝓝 (∫ x, W x * g x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖W x * g x‖)
        (fun k => ((hwm k).aestronglyMeasurable.mul hgm)) (hWLp.integrable_mul (hgLp (ENNReal.ofReal ((1 + γ) / γ)))).norm
        (fun k => ?_) ?_
      · filter_upwards [hwW] with x hx
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (hw0 k x), Real.norm_of_nonneg (hW0 x)]
        exact mul_le_mul_of_nonneg_right (hx.2 k) (norm_nonneg _)
      · filter_upwards [hwW] with x hx
        exact hx.1.mul tendsto_const_nhds
    have h1 : ∀ k : ℕ, ρ ≤ k + 1 → ∀ n,
        |(∫ x, V n x * g x) - ∫ x, trunc k (V n) x * g x| ≤ M * c' / ((k : ℝ) + 1) ^ γ := by
      intro k hk n
      have hKpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hKγ : 0 < ((k : ℝ) + 1) ^ γ := Real.rpow_pos_of_pos hKpos γ
      have hVg : Integrable fun x => V n x * g x :=
        (hV n).2.2.integrable_mul (hgLp (ENNReal.ofReal ((1 + γ) / γ)))
      have hTg : Integrable fun x => trunc k (V n) x * g x :=
        (memLp_of_le_cap (measurable_trunc k (hV n).1) k (trunc_nonneg (hV n).2.1 k)
          (trunc_le_cap k) ⊤).integrable_mul (hgLp 1)
      have hVp : Integrable fun x => V n x ^ (1 + γ) := by
        have := (hV n).2.2.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
        refine this.congr (Eventually.of_forall fun x => ?_)
        simp only
        rw [Real.norm_of_nonneg ((hV n).2.1 x), ENNReal.toReal_ofReal hp.le]
      rw [← integral_sub hVg hTg]
      have hb : ∀ x, ‖V n x * g x - trunc k (V n) x * g x‖ ≤
          M / ((k : ℝ) + 1) ^ γ * V n x ^ (1 + γ) := by
        intro x
        by_cases hx : x ∈ Metric.ball (0 : Plane) ρ
        · have hx' : x ∈ Metric.ball (0 : Plane) (k + 1) := Metric.ball_subset_ball hk hx
          have htr : trunc k (V n) x = min (V n x) (k + 1) := by simp [trunc, hx']
          rw [← sub_mul, norm_mul, htr, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.2 (min_le_left _ _))]
          have h1 := sub_min_le_rpow hγ ((hV n).2.1 x) hKpos
          calc (V n x - min (V n x) (k + 1)) * |g x| ≤ V n x ^ (1 + γ) / ((k : ℝ) + 1) ^ γ * M :=
                mul_le_mul h1 (hgM x) (abs_nonneg _)
                  (div_nonneg (Real.rpow_nonneg ((hV n).2.1 x) _) hKγ.le)
            _ = M / ((k : ℝ) + 1) ^ γ * V n x ^ (1 + γ) := by ring
        · rw [hgρ x hx]
          simp only [mul_zero, sub_zero, norm_zero]
          exact mul_nonneg (div_nonneg hM hKγ.le) (Real.rpow_nonneg ((hV n).2.1 x) _)
      refine (norm_integral_le_of_norm_le (hVp.const_mul _) (Eventually.of_forall hb)).trans ?_
      rw [integral_const_mul, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left (hVint n) (div_nonneg hM hKγ.le)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hev1 : ∀ᶠ k : ℕ in atTop, ρ ≤ k + 1 := by
      obtain ⟨K, hK⟩ := exists_nat_ge ρ
      filter_upwards [eventually_ge_atTop K] with k hk
      have : (K : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hev2 : ∀ᶠ k : ℕ in atTop, M * c' / ((k : ℝ) + 1) ^ γ < ε / 3 := by
      have ht : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ γ) atTop atTop :=
        (tendsto_rpow_atTop hγ).comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      have := (ht.const_div_atTop (M * c'))
      exact this.eventually (gt_mem_nhds (by positivity))
    have hev3 : ∀ᶠ k : ℕ in atTop, dist (∫ x, w k x * g x) (∫ x, W x * g x) < ε / 3 :=
      (Metric.tendsto_nhds.1 h3) (ε / 3) (by positivity)
    obtain ⟨k, hk1, hk2, hk3⟩ := (hev1.and (hev2.and hev3)).exists
    have h2 := (Metric.tendsto_nhds.1 (hwlim k g (hgLp 2))) (ε / 3) (by positivity)
    filter_upwards [h2] with n hn
    have e1 := h1 k hk1 n
    rw [Real.dist_eq] at hn hk3 ⊢
    calc |(∫ x, V n x * g x) - ∫ x, W x * g x|
        ≤ |(∫ x, V n x * g x) - ∫ x, trunc k (V n) x * g x| +
          |(∫ x, trunc k (V n) x * g x) - ∫ x, w k x * g x| +
          |(∫ x, w k x * g x) - ∫ x, W x * g x| := abs_sub_le_three' _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  -- general `L^q` test functions by approximation
  intro g hg
  have hq : 0 < (1 + γ) / γ := div_pos hp hγ
  set gm : ℕ → Plane → ℝ := fun m =>
    (Metric.ball (0 : Plane) m).indicator fun x => max (min (g x) m) (-m) with hgm
  have hgmm : ∀ m, AEStronglyMeasurable (gm m) := fun m =>
    ((hg.aestronglyMeasurable.aemeasurable.min aemeasurable_const).max aemeasurable_const).aestronglyMeasurable.indicator
      measurableSet_ball
  have hgmb : ∀ (m : ℕ) x, |gm m x| ≤ m := fun m x => by
    simp only [hgm]
    by_cases hx : x ∈ Metric.ball (0 : Plane) m
    · rw [Set.indicator_of_mem hx, abs_le]
      exact ⟨le_max_right _ _, max_le (min_le_right _ _)
        (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)⟩
    · rw [Set.indicator_of_notMem hx, abs_zero]; exact Nat.cast_nonneg m
  have hgmz : ∀ (m : ℕ) x, x ∉ Metric.ball (0 : Plane) m → gm m x = 0 := fun m x hx => by
    simp [hgm, hx]
  have hgm_nice : ∀ m, Tendsto (fun n => ∫ x, V n x * gm m x) (𝔘 : Filter ℕ)
      (𝓝 (∫ x, W x * gm m x)) := fun m =>
    hnice (gm m) (hgmm m) (m : ℝ) (m : ℝ) (hgmb m) (hgmz m)
  have hdiff : ∀ m x, |g x - gm m x| ≤ |g x| := fun m x => by
    simp only [hgm]
    by_cases hx : x ∈ Metric.ball (0 : Plane) m
    · rw [Set.indicator_of_mem hx]
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      rcases le_total (g x) m with h1 | h1 <;> rcases le_total (-(m : ℝ)) (g x) with h2 | h2
      · rw [min_eq_left h1, max_eq_left h2, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left h1, max_eq_right h2, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right h1, max_eq_left (by linarith), abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · have h3 : g x = 0 := by linarith
        have h4 : (m : ℝ) = 0 := by linarith
        rw [h3, h4]; simp
    · rw [Set.indicator_of_notMem hx, sub_zero]
  have hgq : Integrable fun x => |g x| ^ ((1 + γ) / γ) := by
    have := hg.integrable_norm_rpow (by simp; positivity) ENNReal.ofReal_ne_top
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq.le]
  have hdq : Tendsto (fun m : ℕ => ∫ x, |g x - gm m x| ^ ((1 + γ) / γ)) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun x => |g x| ^ ((1 + γ) / γ))
      (F := fun m x => |g x - gm m x| ^ ((1 + γ) / γ)) (f := fun _ => 0)
      (fun m => ((hg.aestronglyMeasurable.sub (hgmm m)).norm.aemeasurable.pow_const _).aestronglyMeasurable) hgq
      (fun m => Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hdiff m x) hq.le)
      (Eventually.of_forall fun x => by
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨m₀, hm₀⟩ := exists_nat_gt (max ‖x‖ |g x|)
        filter_upwards [eventually_ge_atTop m₀] with m hm
        have hm' : max ‖x‖ |g x| < m := lt_of_lt_of_le hm₀ (by exact_mod_cast hm)
        have hx : x ∈ Metric.ball (0 : Plane) m := by
          rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt (le_max_left _ _) hm'
        have hg1 : g x ≤ m := (le_abs_self _).trans ((le_max_right _ _).trans hm'.le)
        have hg2 : -(m : ℝ) ≤ g x := by
          have := (neg_abs_le (g x)); have := (le_max_right ‖x‖ |g x|).trans hm'.le; linarith
        simp only [hgm, Set.indicator_of_mem hx, min_eq_left hg1, max_eq_left hg2, sub_self,
          abs_zero, Real.zero_rpow hq.ne'])
    simpa using this
  have hHold : ∀ (f : Plane → ℝ), IsPot γ f → ∫ x, f x ^ (1 + γ) ≤ c' → ∀ m,
      |(∫ x, f x * g x) - ∫ x, f x * gm m x| ≤
        c' ^ (1 / (1 + γ)) * (∫ x, |g x - gm m x| ^ ((1 + γ) / γ)) ^ (1 / ((1 + γ) / γ)) := by
    intro f hf hfc m
    have hgmLp : MemLp (gm m) (ENNReal.ofReal ((1 + γ) / γ)) :=
      memLp_of_bdd_ball (hgmm m) (hgmb m) (hgmz m) _
    have hd : MemLp (fun x => g x - gm m x) (ENNReal.ofReal ((1 + γ) / γ)) := hg.sub hgmLp
    rw [← integral_sub (f := fun x => f x * g x) (g := fun x => f x * gm m x)
      (hf.2.2.integrable_mul hg) (hf.2.2.integrable_mul hgmLp)]
    have h1 : |∫ x, (f x * g x - f x * gm m x)| ≤ ∫ x, f x * |g x - gm m x| := by
      refine (abs_integral_le_integral_abs).trans (le_of_eq (integral_congr_ae
        (Eventually.of_forall fun x => ?_)))
      simp only
      rw [← mul_sub, abs_mul, abs_of_nonneg (hf.2.1 x)]
    refine h1.trans ((integral_mul_le_Lp_mul_Lq_of_nonneg hpq (Eventually.of_forall hf.2.1)
      (Eventually.of_forall fun x => abs_nonneg _) hf.2.2 hd.abs).trans ?_)
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
      (integral_nonneg fun x => Real.rpow_nonneg (hf.2.1 x) _) hfc (by positivity))
      (Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _) _)
  have hsmall : Tendsto (fun m : ℕ => c' ^ (1 / (1 + γ)) *
      (∫ x, |g x - gm m x| ^ ((1 + γ) / γ)) ^ (1 / ((1 + γ) / γ))) atTop (𝓝 0) := by
    have hc := ((Real.continuousAt_rpow_const 0 (1 / ((1 + γ) / γ))
      (Or.inr (by positivity))).tendsto.comp hdq)
    rw [Real.zero_rpow (by positivity)] at hc
    simpa using hc.const_mul (c' ^ (1 / (1 + γ)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := ((Metric.tendsto_nhds.1 hsmall) (ε / 3) (by positivity)).exists
  rw [Real.dist_eq, sub_zero] at hm
  have hm' := (le_abs_self _).trans_lt hm
  filter_upwards [(Metric.tendsto_nhds.1 (hgm_nice m)) (ε / 3) (by positivity)] with n hn
  rw [Real.dist_eq] at hn ⊢
  have e1 := hHold (V n) (hV n) (hVint n) m
  have e3 := hHold W hWpot hWint m
  calc |(∫ x, V n x * g x) - ∫ x, W x * g x|
      ≤ |(∫ x, V n x * g x) - ∫ x, V n x * gm m x| +
        |(∫ x, V n x * gm m x) - ∫ x, W x * gm m x| +
        |(∫ x, W x * gm m x) - ∫ x, W x * g x| := abs_sub_le_three' _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [abs_sub_comm (∫ x, W x * gm m x)]
        linarith
    _ = ε := by ring

end LTFixedRank
