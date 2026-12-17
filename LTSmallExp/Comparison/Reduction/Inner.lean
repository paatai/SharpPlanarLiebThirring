import LTSmallExp.Comparison.Reduction.Profile
import LTSmallExp.Comparison.Fields.Band
import LTSmallExp.Comparison.Reduction.InnerBand

/-!
# Reduction to the active sites: the band sum of the inner weights (paper, Section 9, lines 1418 and 1455–1470)

(Blueprint: `docs/blueprint/comparison.md`, §5.) In the band `n` (momentum `κ_n = e^{dn}`,
`bandMom`) write `D_m = Σ_{a_j ≤ 100K} D_j` with `a_j = p_j/κ_n` (line 1418). The squared scalar
coupling of `D_m` to the active sites is bounded by `C diag(I_i)` with the weights
`I_i = ∫D_m (log²(1/γ) e^{-t/4} + (1 + β/γ)² 1_{t ≤ γ^{10}})`, `t = p_i|y - x_i|` (line 1458).

## Statements
* `InnerSumStatement`, the band sum in (inner) (lines 1459–1460):
  `r Σ_n κ_n^r Σ_{i active} I_i ≤ C (γ log²(1/γ) + β²)(P_in + S)`.
* `InnerPointStatement`, the pointwise bound `I_i ≤ e^{−c′J}` for active `i` (line 1469; proved
  in `Reduction/InnerPoint.lean`).

## Formal readings
* Units. The paper states `I_i` in physical units; `∫D_m` and `t = p_i|y - x_i|` are invariant
  under the band rescaling, so the band index enters only through `a_j ≤ 100K` and the active
  set (`Config.active`, `|log(p_i/κ_n)| ≤ 2d`).
* The band sum is written in `[0, ∞]` as in (smear) (`Reduction/Profile.lean`). The constant may
  depend on `c` of (ii) (the paper's is absolute); the smallness of `γ` may depend on all
  parameters.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank.Exps (r)

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) (g : ℝ)

open Classical in
/-- `D_m = Σ_{a_j ≤ 100K} D_j` in the band `n`, `a_j = p_j/κ_n` (line 1418). -/
def innerMid (n : ℤ) (y : Plane) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => cfg.pl g j / bandMom g n ≤ 100 * Scales.K g), cfg.D g j y

/-- The weight `I_i = ∫D_m (log²(1/γ) e^{-t/4} + (1 + β/γ)² 1_{t ≤ γ^{10}})`, `t = p_i|y - x_i|`,
of the band `n` (line 1458). -/
def innerWeight (β : ℝ) (n : ℤ) (i : ι) : ℝ :=
  ∫ y, cfg.innerMid g n y *
    (Real.log (1 / g) ^ 2 * Real.exp (-(cfg.pl g i * dist y (cfg.x i) / 4)) +
      (1 + β / g) ^ 2 *
        Set.indicator {y | cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10} (fun _ => (1 : ℝ)) y)

end Config

/-- **(inner)**, band sum (paper, lines 1459–1460): `r Σ_n κ_n^r Σ_{i active} I_i ≤
C (γ log²(1/γ) + β²)(P_in + S)`, in `[0, ∞]`. -/
def InnerSumStatement : Prop := ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧ ∀ β ν c₀ : ℝ, 0 ≤ β →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ →
      ∑' n : ℤ, ENNReal.ofReal (r g * Real.exp (r g * (Scales.d₀' g * n))) *
          ENNReal.ofReal (∑ i ∈ cfg.active g (bandMom g n), cfg.innerWeight g β n i) ≤
        ENNReal.ofReal (C * (g * Real.log (1 / g) ^ 2 + β ^ 2) * (cfg.Pin g + cfg.surplus g))

/-- **(inner)**, the pointwise bound (paper, line 1469): `I_i ≤ e^{−c′J}` for the active sites of
every band. Proved in `Reduction/InnerPoint.lean`. -/
def InnerPointStatement : Prop := ∀ c : ℝ, 0 < c → ∃ c' : ℝ, 0 < c' ∧ ∀ β ν c₀ : ℝ, 0 ≤ β →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → ∀ (n : ℤ), ∀ i ∈ cfg.active g (bandMom g n),
        cfg.innerWeight g β n i ≤ Real.exp (-(c' * Scales.J g))

/-- **(inner)**, band sum (paper, lines 1459–1460). -/
theorem inner_sum : InnerSumStatement := by
  classical
  intro c hc
  obtain ⟨cL, hcL, hL1⟩ := LTFixedRank.L1_lower
  have hC1 := profC_pos (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨10 * Real.exp 1 * (profC (1 / 4) + 2 * Real.exp 4) / cL, by positivity,
    fun β ν c₀ hβ => ?_⟩
  filter_upwards [prof_explicit (by norm_num : (0 : ℝ) < 1 / 4) c β ν c₀ hc,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 100)] with g hprof hg
  obtain ⟨hg0, hg1⟩ := hg
  intro ι _ cfg hb h
  have hg1' : g < 1 := hg1.trans (by norm_num)
  have hd0 := Scales.d₀'_pos hg0
  have hd1 : Scales.d₀' g ≤ 1 := Real.rpow_le_one hg0.le hg1'.le (by norm_num)
  have hK := Scales.K_pos hg0
  have hr0 : 0 < r g := LTFixedRank.Exps.r_pos hg0
  have hpos : ∀ i, 0 < cfg.pl g i := cfg.pl_pos hg0 hb h
  -- the smallness of `γ` used below
  have he : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
  have he3 : Real.exp 3 ≤ 27 := by
    have e : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [e]
    have := Real.exp_pos 1
    nlinarith
  have hg1le := hg1.le
  have hgs1 : 10 ^ 5 * Real.exp 1 * g ^ 10 ≤ 1 :=
    calc 10 ^ 5 * Real.exp 1 * g ^ 10 ≤ 10 ^ 5 * 3 * (1 / 100) ^ 10 := by gcongr
      _ ≤ 1 := by norm_num
  have hgs2 : 200 * Real.exp 3 * g ^ 10 < 1 :=
    calc 200 * Real.exp 3 * g ^ 10 ≤ 200 * 27 * (1 / 100) ^ 10 := by gcongr
      _ < 1 := by norm_num
  have hlog1 : 1 ≤ Real.log (1 / g) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hg0]
    nlinarith [mul_le_mul he hg1.le hg0.le (by norm_num : (0 : ℝ) ≤ 3)]
  have hlog : g ≤ Real.log (1 / g) ^ 2 := by nlinarith
  -- the weights `w_i = log²(1/γ) e^{-t/4} + (1 + β/γ)² 1_{t ≤ γ^{10}}`
  set Λ := 100 * Scales.K g * Real.exp (2 * Scales.d₀' g) with hΛ
  set w : ι → Plane → ℝ := fun i y =>
    Real.log (1 / g) ^ 2 * Real.exp (-(cfg.pl g i * dist y (cfg.x i) / 4)) +
      (1 + β / g) ^ 2 *
        Set.indicator {y | cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10} (fun _ => (1 : ℝ)) y with hw
  have hind0 : ∀ i y, 0 ≤ Set.indicator {y | cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10}
      (fun _ => (1 : ℝ)) y := fun i y => Set.indicator_nonneg (fun _ _ => zero_le_one) y
  have hind1 : ∀ i y, Set.indicator {y | cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10}
      (fun _ => (1 : ℝ)) y ≤ 1 := fun i y => by
    by_cases hy : y ∈ {y | cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10}
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]; norm_num
  have hw0 : ∀ i y, 0 ≤ w i y := fun i y =>
    add_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (mul_nonneg (sq_nonneg _) (hind0 i y))
  have hwb : ∀ i y, ‖w i y‖ ≤ Real.log (1 / g) ^ 2 + (1 + β / g) ^ 2 := fun i y => by
    rw [Real.norm_of_nonneg (hw0 i y)]
    have h1 : Real.exp (-(cfg.pl g i * dist y (cfg.x i) / 4)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := mul_nonneg (hpos i).le (dist_nonneg (x := y) (y := cfg.x i)); linarith)
    exact add_le_add (mul_le_of_le_one_right (sq_nonneg _) h1)
      (mul_le_of_le_one_right (sq_nonneg _) (hind1 i y))
  have hwm : ∀ i, Measurable (w i) := fun i =>
    ((by fun_prop : Continuous fun y : Plane =>
      Real.exp (-(cfg.pl g i * dist y (cfg.x i) / 4))).measurable.const_mul _).add
      ((measurable_const.indicator (measurableSet_le
        (by fun_prop : Continuous fun y : Plane => cfg.pl g i * dist y (cfg.x i)).measurable
        measurable_const)).const_mul _)
  have hDi := cfg.integrable_D_of_basic hb
  have iDV := cfg.integrable_D_mul_rpow hg0 hb
  have hDm : ∀ n : ℤ, Integrable (cfg.innerMid g n) := fun n =>
    integrable_finsetSum _ fun j _ => hDi j
  have hIi : ∀ (n : ℤ) (i : ι), Integrable fun y => cfg.innerMid g n y * w i y := fun n i =>
    (hDm n).mul_bdd (hwm i).aestronglyMeasurable (Eventually.of_forall (hwb i))
  -- only finitely many bands contain active sites
  set N : Finset ℤ := Finset.univ.biUnion fun i =>
    Finset.Icc ⌈Real.log (cfg.pl g i) / Scales.d₀' g - 2⌉
      ⌊Real.log (cfg.pl g i) / Scales.d₀' g + 2⌋ with hN
  have hNa : ∀ n ∉ N, cfg.active g (bandMom g n) = ∅ := fun n hn =>
    Finset.eq_empty_of_forall_notMem fun i hi => hn (Finset.mem_biUnion.2
      ⟨i, Finset.mem_univ _, mem_Icc_of_active hd0 (hpos i) ((cfg.mem_active).1 hi)⟩)
  have hnn : ∀ n : ℤ, 0 ≤ ∑ i ∈ cfg.active g (bandMom g n), cfg.innerWeight g β n i := fun n =>
    Finset.sum_nonneg fun i _ => integral_nonneg fun y =>
      mul_nonneg (Finset.sum_nonneg fun j _ => cfg.D_nonneg g j y) (hw0 i y)
  have hsum_eq : ∑ n ∈ N, ENNReal.ofReal (r g * Real.exp (r g * (Scales.d₀' g * n))) *
      ENNReal.ofReal (∑ i ∈ cfg.active g (bandMom g n), cfg.innerWeight g β n i) =
      ENNReal.ofReal (∑ n ∈ N, r g * Real.exp (r g * (Scales.d₀' g * n)) *
        ∑ i ∈ cfg.active g (bandMom g n), cfg.innerWeight g β n i) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun n _ =>
      mul_nonneg (mul_nonneg hr0.le (Real.exp_pos _).le) (hnn n)]
    exact Finset.sum_congr rfl fun n _ =>
      (ENNReal.ofReal_mul (mul_nonneg hr0.le (Real.exp_pos _).le)).symm
  rw [tsum_eq_sum (s := N) fun n hn => by
    rw [hNa n hn, Finset.sum_empty, ENNReal.ofReal_zero, mul_zero], hsum_eq]
  apply ENNReal.ofReal_le_ofReal
  -- the band sum as one integral
  have hint : ∑ n ∈ N, r g * Real.exp (r g * (Scales.d₀' g * n)) *
      ∑ i ∈ cfg.active g (bandMom g n), cfg.innerWeight g β n i =
      ∫ y, ∑ n ∈ N, r g * Real.exp (r g * (Scales.d₀' g * n)) *
        ∑ i ∈ cfg.active g (bandMom g n), cfg.innerMid g n y * w i y := by
    rw [integral_finsetSum _ fun n _ => (integrable_finsetSum _ fun i _ => hIi n i).const_mul _]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hIi n i]
    rfl
  -- the pointwise bound
  set M := 5 * r g * Real.exp (2 * r g * Scales.d₀' g) *
    (Real.log (1 / g) ^ 2 * (profC (1 / 4) * g⁻¹) + (1 + β / g) ^ 2 * Real.exp 4) with hM
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hpt : ∀ y, ∑ n ∈ N, r g * Real.exp (r g * (Scales.d₀' g * n)) *
      ∑ i ∈ cfg.active g (bandMom g n), cfg.innerMid g n y * w i y ≤
      M * ∑ j, cfg.D g j y * cfg.V y ^ g := by
    intro y
    have hV0 := hb.V_nonneg y
    by_cases hD : ∀ j, cfg.D g j y = 0
    · have h0 : ∀ n : ℤ, cfg.innerMid g n y = 0 := fun n => Finset.sum_eq_zero fun j _ => hD j
      simp only [h0, zero_mul, Finset.sum_const_zero, mul_zero]
      exact mul_nonneg hM0 (Finset.sum_nonneg fun j _ =>
        mul_nonneg (cfg.D_nonneg g j y) (Real.rpow_nonneg hV0 _))
    obtain ⟨j₀, hj₀⟩ := not_forall.1 hD
    have hj₀pos : 0 < cfg.D g j₀ y := lt_of_le_of_ne (cfg.D_nonneg g j₀ y) (Ne.symm hj₀)
    have hW := cfg.W_pos_of_D_pos hj₀pos
    have hy₀ : y ∈ cfg.inner j₀ := by
      by_contra hy
      exact hj₀ (Set.indicator_of_notMem hy _)
    have hDj : ∀ j, j ≠ j₀ → cfg.D g j y = 0 := fun j hj =>
      Set.indicator_of_notMem (fun hy => Set.disjoint_left.1 (hb.inner_disj hj) hy hy₀) _
    have hDsum : ∑ j, cfg.D g j y * cfg.V y ^ g = cfg.D g j₀ y * cfg.V y ^ g :=
      Finset.sum_eq_single j₀ (fun j _ hj => by rw [hDj j hj, zero_mul])
        (fun h' => absurd (Finset.mem_univ j₀) h')
    have hmid0 : ∀ n : ℤ, 0 ≤ cfg.innerMid g n y := fun n =>
      Finset.sum_nonneg fun j _ => cfg.D_nonneg g j y
    have hmid_le : ∀ n : ℤ, cfg.innerMid g n y ≤ cfg.D g j₀ y := fun n =>
      calc cfg.innerMid g n y ≤ ∑ j, cfg.D g j y :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun j _ _ => cfg.D_nonneg g j y
        _ = cfg.D g j₀ y := Finset.sum_eq_single j₀ (fun j _ hj => hDj j hj)
              (fun h' => absurd (Finset.mem_univ j₀) h')
    have hmid_pos : ∀ n : ℤ, 0 < cfg.innerMid g n y →
        cfg.pl g j₀ / bandMom g n ≤ 100 * Scales.K g := fun n hn => by
      by_contra hcon
      have : cfg.innerMid g n y = 0 := Finset.sum_eq_zero fun j hj =>
        hDj j fun e => hcon (e ▸ (Finset.mem_filter.1 hj).2)
      linarith
    -- the indicator term only sees the central site of the momentum window
    have hsecond : ∀ n : ℤ, ∀ i ∈ cfg.active g (bandMom g n),
        cfg.innerMid g n y *
          Set.indicator {y | cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10} (fun _ => (1 : ℝ)) y ≤
        cfg.D g j₀ y * (if cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10 ∧
          cfg.pl g j₀ ≤ Λ * cfg.pl g i then 1 else 0) := by
      intro n i hi
      have hite : 0 ≤ (if cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10 ∧
          cfg.pl g j₀ ≤ Λ * cfg.pl g i then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      by_cases hs : cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10
      · rw [Set.indicator_of_mem (show y ∈ {y | cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10} from hs),
          mul_one]
        rcases (hmid0 n).eq_or_lt with h0 | hlt
        · rw [← h0]
          exact mul_nonneg (cfg.D_nonneg g j₀ y) hite
        · have hκ : 0 < bandMom g n := Real.exp_pos _
          have hw' := hmid_pos n hlt
          rw [div_le_iff₀ hκ] at hw'
          have hκle := cfg.le_of_active hκ (hpos i) ((cfg.mem_active).1 hi)
          have hPi : cfg.pl g j₀ ≤ Λ * cfg.pl g i :=
            calc cfg.pl g j₀ ≤ 100 * Scales.K g * bandMom g n := hw'
              _ ≤ 100 * Scales.K g * (Real.exp (2 * Scales.d₀' g) * cfg.pl g i) :=
                  mul_le_mul_of_nonneg_left hκle (by positivity)
              _ = Λ * cfg.pl g i := by rw [hΛ]; ring
          rw [ite_eq_left ⟨hs, hPi⟩, mul_one]
          exact hmid_le n
      · rw [Set.indicator_of_notMem
          (show y ∉ {y | cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10} from hs), mul_zero]
        exact mul_nonneg (cfg.D_nonneg g j₀ y) hite
    set h' : ι → ℝ := fun i => cfg.D g j₀ y *
      (Real.log (1 / g) ^ 2 * Real.exp (-(cfg.pl g i * dist y (cfg.x i) / 4)) +
        (1 + β / g) ^ 2 * (if cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10 ∧
          cfg.pl g j₀ ≤ Λ * cfg.pl g i then 1 else 0)) with hh'
    have hh'0 : ∀ i, 0 ≤ h' i := fun i => mul_nonneg (cfg.D_nonneg g j₀ y)
      (add_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        (mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num)))
    have hterm : ∀ n : ℤ, ∀ i ∈ cfg.active g (bandMom g n),
        cfg.innerMid g n y * w i y ≤ h' i := fun n i hi => by
      have hL0 : 0 ≤ Real.log (1 / g) ^ 2 * Real.exp (-(cfg.pl g i * dist y (cfg.x i) / 4)) :=
        mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      calc cfg.innerMid g n y * w i y
          = Real.log (1 / g) ^ 2 * Real.exp (-(cfg.pl g i * dist y (cfg.x i) / 4)) *
              cfg.innerMid g n y + (1 + β / g) ^ 2 * (cfg.innerMid g n y *
              Set.indicator {y | cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10}
                (fun _ => (1 : ℝ)) y) := by
            simp only [hw]; ring
        _ ≤ Real.log (1 / g) ^ 2 * Real.exp (-(cfg.pl g i * dist y (cfg.x i) / 4)) *
              cfg.D g j₀ y + (1 + β / g) ^ 2 * (cfg.D g j₀ y *
              (if cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10 ∧
                cfg.pl g j₀ ≤ Λ * cfg.pl g i then 1 else 0)) :=
            add_le_add (mul_le_mul_of_nonneg_left (hmid_le n) hL0)
              (mul_le_mul_of_nonneg_left (hsecond n i hi) (sq_nonneg _))
        _ = h' i := by simp only [hh']; ring
    -- (prof) with `a = 1/4` for the first term
    have hP1 : ∑ i, cfg.pl g i ^ r g * Real.exp (-(cfg.pl g i * dist y (cfg.x i) / 4)) ≤
        profC (1 / 4) * g⁻¹ * cfg.V y ^ g := by
      have h1 := hprof ι cfg hb h y hW 0
      have hf : Finset.univ.filter (fun i => (0 : ℝ) ≤ cfg.pl g i * dist y (cfg.x i)) =
          Finset.univ := Finset.filter_true_of_mem fun i _ => mul_nonneg (hpos i).le dist_nonneg
      rw [hf] at h1
      have e : ∀ i, Real.exp (-(cfg.pl g i * dist y (cfg.x i) / 4)) =
          Real.exp (-(1 / 4 * (cfg.pl g i * dist y (cfg.x i)))) := fun i => by congr 1; ring
      simp only [e]
      simpa using h1
    -- the uniqueness of the central site for the second term
    have hP2 : ∑ i, cfg.pl g i ^ r g * (if cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10 ∧
        cfg.pl g j₀ ≤ Λ * cfg.pl g i then 1 else 0) ≤ Real.exp 4 * cfg.V y ^ g := by
      simp only [mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      have hcard : (Finset.univ.filter fun i => cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10 ∧
          cfg.pl g j₀ ≤ Λ * cfg.pl g i).card ≤ 1 :=
        Finset.card_le_one.2 fun a ha b hb' => cfg.central_unique hg0 hg1' hgs2 hc hb h hj₀
          (Finset.mem_filter.1 ha).2.1 (Finset.mem_filter.1 hb').2.1
          (Finset.mem_filter.1 ha).2.2 (Finset.mem_filter.1 hb').2.2
      calc ∑ i ∈ Finset.univ.filter (fun i => cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10 ∧
            cfg.pl g j₀ ≤ Λ * cfg.pl g i), cfg.pl g i ^ r g
          ≤ ∑ i ∈ Finset.univ.filter (fun i => cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10 ∧
            cfg.pl g j₀ ≤ Λ * cfg.pl g i), Real.exp 4 * cfg.V y ^ g :=
            Finset.sum_le_sum fun i hi => cfg.pl_rpow_le_of_central hg0 hg1'.le hgs1 hc hb h hW
              (Finset.mem_filter.1 hi).2.1
        _ = (Finset.univ.filter (fun i => cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10 ∧
            cfg.pl g j₀ ≤ Λ * cfg.pl g i)).card * (Real.exp 4 * cfg.V y ^ g) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * (Real.exp 4 * cfg.V y ^ g) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
              (mul_nonneg (Real.exp_pos 4).le (Real.rpow_nonneg hV0 _))
        _ = Real.exp 4 * cfg.V y ^ g := one_mul _
    have hsplit : ∑ i, cfg.pl g i ^ r g * h' i = cfg.D g j₀ y *
        (Real.log (1 / g) ^ 2 *
          ∑ i, cfg.pl g i ^ r g * Real.exp (-(cfg.pl g i * dist y (cfg.x i) / 4)) +
        (1 + β / g) ^ 2 * ∑ i, cfg.pl g i ^ r g *
          (if cfg.pl g i * dist y (cfg.x i) ≤ g ^ 10 ∧
            cfg.pl g j₀ ≤ Λ * cfg.pl g i then 1 else 0)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [hh']; ring
    calc ∑ n ∈ N, r g * Real.exp (r g * (Scales.d₀' g * n)) *
          ∑ i ∈ cfg.active g (bandMom g n), cfg.innerMid g n y * w i y
        ≤ ∑ n ∈ N, r g * Real.exp (r g * (Scales.d₀' g * n)) *
            ∑ i ∈ cfg.active g (bandMom g n), h' i :=
          Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i hi => hterm n i hi) (by positivity)
      _ = r g * ∑ n ∈ N, Real.exp (r g * (Scales.d₀' g * n)) *
            ∑ i ∈ cfg.active g (bandMom g n), h' i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ => by ring
      _ ≤ r g * (5 * Real.exp (2 * r g * Scales.d₀' g) * ∑ i, cfg.pl g i ^ r g * h' i) :=
          mul_le_mul_of_nonneg_left (cfg.sum_bands_active_le hg0 hb h N h' hh'0) hr0.le
      _ ≤ r g * (5 * Real.exp (2 * r g * Scales.d₀' g) * (cfg.D g j₀ y *
            (Real.log (1 / g) ^ 2 * (profC (1 / 4) * g⁻¹ * cfg.V y ^ g) +
              (1 + β / g) ^ 2 * (Real.exp 4 * cfg.V y ^ g)))) := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_left hP1 (sq_nonneg _))
              (mul_le_mul_of_nonneg_left hP2 (sq_nonneg _))) hj₀pos.le) (by positivity)) hr0.le
      _ = M * (cfg.D g j₀ y * cfg.V y ^ g) := by rw [hM]; ring
      _ = M * ∑ j, cfg.D g j y * cfg.V y ^ g := by rw [hDsum]
  -- integration and the constants
  have hX := cfg.sum_integral_D_mul_rpow_le hcL hL1 hg0 hg1'.le hb
  have hPS : 0 ≤ cfg.Pin g + cfg.surplus g :=
    add_nonneg (cfg.Pin_nonneg g) (cfg.surplus_nonneg g hg0 hb)
  have hE2 : Real.exp (2 * r g * Scales.d₀' g) ≤ Real.exp 1 := Real.exp_le_exp.2 (by
    show 2 * (2 * g) * Scales.d₀' g ≤ 1
    nlinarith [mul_le_mul hg1.le hd1 hd0.le (by norm_num : (0 : ℝ) ≤ 1 / 100)])
  have hgb : (g + β) ^ 2 ≤ 2 * (g * Real.log (1 / g) ^ 2 + β ^ 2) := by
    nlinarith [sq_nonneg (g - β), mul_le_mul_of_nonneg_left hlog hg0.le]
  have hxx : g * Real.log (1 / g) ^ 2 ≤ g * Real.log (1 / g) ^ 2 + β ^ 2 :=
    le_add_of_nonneg_right (sq_nonneg β)
  have hgne : g ≠ 0 := hg0.ne'
  have hcLne : cL ≠ 0 := hcL.ne'
  have hMg : M * (g / cL) = 10 * Real.exp (2 * r g * Scales.d₀' g) *
      (profC (1 / 4) * (g * Real.log (1 / g) ^ 2) + Real.exp 4 * (g + β) ^ 2) / cL := by
    rw [hM, show r g = 2 * g from rfl]
    field_simp
    ring
  have hfinal : M * (g / cL) ≤ 10 * Real.exp 1 * (profC (1 / 4) + 2 * Real.exp 4) / cL *
      (g * Real.log (1 / g) ^ 2 + β ^ 2) := by
    rw [hMg, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hcL]
    calc 10 * Real.exp (2 * r g * Scales.d₀' g) *
          (profC (1 / 4) * (g * Real.log (1 / g) ^ 2) + Real.exp 4 * (g + β) ^ 2)
        ≤ 10 * Real.exp 1 * (profC (1 / 4) * (g * Real.log (1 / g) ^ 2 + β ^ 2) +
            Real.exp 4 * (2 * (g * Real.log (1 / g) ^ 2 + β ^ 2))) := by gcongr
      _ = 10 * Real.exp 1 * (profC (1 / 4) + 2 * Real.exp 4) *
            (g * Real.log (1 / g) ^ 2 + β ^ 2) := by ring
  rw [hint]
  calc ∫ y, ∑ n ∈ N, r g * Real.exp (r g * (Scales.d₀' g * n)) *
        ∑ i ∈ cfg.active g (bandMom g n), cfg.innerMid g n y * w i y
      ≤ ∫ y, M * ∑ j, cfg.D g j y * cfg.V y ^ g :=
        integral_mono (integrable_finsetSum _ fun n _ =>
          (integrable_finsetSum _ fun i _ => hIi n i).const_mul _)
          ((integrable_finsetSum _ fun j _ => iDV j).const_mul _) hpt
    _ = M * ∑ j, ∫ y, cfg.D g j y * cfg.V y ^ g := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ => iDV j]
    _ ≤ M * (g / cL * (cfg.Pin g + cfg.surplus g)) := mul_le_mul_of_nonneg_left hX hM0
    _ = M * (g / cL) * (cfg.Pin g + cfg.surplus g) := by ring
    _ ≤ 10 * Real.exp 1 * (profC (1 / 4) + 2 * Real.exp 4) / cL *
          (g * Real.log (1 / g) ^ 2 + β ^ 2) * (cfg.Pin g + cfg.surplus g) :=
        mul_le_mul_of_nonneg_right hfinal hPS

end LTSmallExp.Comparison
