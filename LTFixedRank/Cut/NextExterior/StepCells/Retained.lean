import LTFixedRank.Cut.NextExterior.TransitionR
import LTFixedRank.Cut.NextExterior.SeedCells
import LTFixedRank.Selection.Cells.Rescale

/-!
# The seeds of the retained new sites in the units `k_m`

The facts of `seed_cells` are stated in the units `k_b` of the group. A retained new site
`a ≤ a + l ≤ m` is a site of the next stage with native momentum `k_m ≥ k_b`; in the group window
`γ log(k_m/k_b)` is bounded, prices and `L^p` norms decrease when the momentum grows, and the
reference radius becomes `ρ_l k_m/k_b` (`seedRhoR`), so the facts persist.
-/

open MeasureTheory Filter Topology Metric

noncomputable section

namespace LTFixedRank

namespace StepCells

variable {j : ℕ} {T : OptSeq j} {S : GroupStage T} {b : ℕ}

/-- The reference radius of a retained new site in units of `k_m`. -/
def seedRhoR (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (n : ℕ) (l : Fin (m + 1 - S.a)) : ℝ :=
  seedRho Sel n (Sel.ret hm l) * (T.k n m / T.k n b)

theorem ratio_bound (hab : S.a ≤ b) (hbj : b ≤ j) {m : ℕ} (ham : S.a ≤ m) (hm : m ≤ b)
    (hwin : ∃ Cw, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a b,
      T.k n i ∈ groupWindow (T.γ n) (T.k n S.a) Cw) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in (𝔘 : Filter ℕ),
      T.k n b ≤ T.k n m ∧ T.γ n * Real.log (T.k n m / T.k n b) ≤ C := by
  obtain ⟨Cw, hw⟩ := hwin
  have ha1 := S.one_le_a
  refine ⟨2 * max Cw 0, by positivity, ?_⟩
  filter_upwards [hw] with n hn
  have hγ := T.γ_pos n
  have hkb := SeedCells.k_pos' T n (by omega) hbj
  have hka := SeedCells.k_pos' T n ha1 S.a_le_j
  have hbm : T.k n b ≤ T.k n m := SeedCells.k_anti' T n (by omega) hm
  refine ⟨hbm, ?_⟩
  have h1 := (hn m (Finset.mem_Icc.2 ⟨ham, hm⟩)).2
  have h2 := (hn b (Finset.mem_Icc.2 ⟨hab, le_rfl⟩)).1
  have hle : T.k n m / T.k n b ≤ Real.exp (2 * Cw / T.γ n) := by
    rw [div_le_iff₀ hkb]
    calc T.k n m ≤ T.k n S.a * Real.exp (Cw / T.γ n) := h1
      _ = Real.exp (2 * Cw / T.γ n) * (T.k n S.a * Real.exp (-(Cw / T.γ n))) := by
          rw [show 2 * Cw / T.γ n = Cw / T.γ n + Cw / T.γ n by ring, Real.exp_add]
          have := Real.exp_add (Cw / T.γ n) (-(Cw / T.γ n))
          rw [add_neg_cancel, Real.exp_zero] at this
          nlinarith [Real.exp_pos (Cw / T.γ n), Real.exp_pos (-(Cw / T.γ n))]
      _ ≤ Real.exp (2 * Cw / T.γ n) * T.k n b :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  have hlog := Real.log_le_log (div_pos (lt_of_lt_of_le hkb hbm) hkb) hle
  rw [Real.log_exp] at hlog
  have : T.γ n * Real.log (T.k n m / T.k n b) ≤ 2 * Cw := by
    have := mul_le_mul_of_nonneg_left hlog hγ.le
    rwa [mul_div_cancel₀ _ hγ.ne'] at this
  have : Cw ≤ max Cw 0 := le_max_left _ _
  linarith

theorem potInt_rescale_anti {γ s s' : ℝ} (hs : 0 < s) (hss : s ≤ s') (X : Plane) {V : Plane → ℝ}
    (hV0 : ∀ x, 0 ≤ V x) (hγ : 0 < γ) :
    potInt γ (rescale s' X V) Set.univ ≤ potInt γ (rescale s X V) Set.univ := by
  rw [Cells.potInt_rescale hs X hV0, Cells.potInt_rescale (hs.trans_le hss) X hV0]
  refine mul_le_mul_of_nonneg_right ?_ (OneScaleAux.potInt_nonneg hV0 _)
  exact Real.rpow_le_rpow_of_nonpos hs hss (by linarith [Exps.r_pos hγ])

theorem lpNorm_rescale_anti {γ s s' : ℝ} (hs : 0 < s) (hss : s ≤ s') (X : Plane) {V : Plane → ℝ}
    (hV0 : ∀ x, 0 ≤ V x) (hγ : 0 < γ) :
    lpNorm γ (rescale s' X V) ≤ lpNorm γ (rescale s X V) := by
  unfold lpNorm
  refine Real.rpow_le_rpow (OneScaleAux.potInt_nonneg (rescale_nonneg' hV0 _ _) _)
    (potInt_rescale_anti hs hss X hV0 hγ) ?_
  have := Exps.p_pos hγ; positivity

theorem price_rescale_anti {γ s s' : ℝ} (hs : 0 < s) (hss : s ≤ s') (X : Plane) {V : Plane → ℝ}
    (hV0 : ∀ x, 0 ≤ V x) (hγ : 0 < γ) :
    price γ (rescale s' X V) Set.univ ≤ price γ (rescale s X V) Set.univ := by
  unfold price
  exact mul_le_mul_of_nonneg_left (potInt_rescale_anti hs hss X hV0 hγ) ENNReal.toReal_nonneg

theorem log_two_add_le {r k t : ℝ} (hr : 1 ≤ r) (hk : 0 ≤ k) (ht : 0 ≤ t) :
    Real.log (2 + r * k * t) ≤ Real.log r + Real.log (2 + k * t) := by
  rw [← Real.log_mul (by linarith) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  nlinarith [mul_nonneg hk ht]

/-- The facts of the seeds of the retained new sites in the units `k_m`. -/
theorem retained_seeds (hj : 2 ≤ j) (hab : S.a ≤ b) (hbj : b ≤ j) (Sel : GroupSeeds T S b)
    {m : ℕ} (ham : S.a ≤ m) (hm : m ≤ b)
    (hwin : ∃ Cw, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a b,
      T.k n i ∈ groupWindow (T.γ n) (T.k n S.a) Cw) :
    (∀ n l, 0 < seedRhoR Sel hm n l) ∧
    (∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l : Fin (m + 1 - S.a),
      price (T.γ n) (rescale (T.k n m) (Sel.X n (Sel.ret hm l)) (seedCell Sel n (Sel.ret hm l)))
        Set.univ ≤ C) ∧
    (∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ (l : Fin (m + 1 - S.a)) x,
      seedCell Sel n (Sel.ret hm l) x ≠ 0 →
      T.γ n * Real.log (2 + T.k n m * ‖x - Sel.X n (Sel.ret hm l)‖) ≤ C) ∧
    (∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l : Fin (m + 1 - S.a), ∫⁻ x, ∫⁻ y,
      ENNReal.ofReal (seedCell Sel n (Sel.ret hm l) x * seedCell Sel n (Sel.ret hm l) y *
        Real.log (T.k n m * ‖x - y‖ / seedRhoR Sel hm n l) ^ 2) ≤ ENNReal.ofReal ε) ∧
    (∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, T.γ n * |Real.log (seedRhoR Sel hm n l)| ≤ C) ∧
    (∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l : Fin (m + 1 - S.a), lpNorm (T.γ n)
      (rescale (T.k n m) (Sel.X n (Sel.ret hm l)) (seedInner Sel n (Sel.ret hm l))) ≤ ε * T.γ n) ∧
    (∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l : Fin (m + 1 - S.a), ∫⁻ x,
      ENNReal.ofReal (seedInner Sel n (Sel.ret hm l) x *
        (1 + T.γ n * Real.log (2 + T.k n m * ‖x - Sel.X n (Sel.ret hm l)‖)) ^ 2) ≤
        ENNReal.ofReal (ε * T.γ n)) := by
  obtain ⟨hSC, hSI, -, ⟨Cp, hprice⟩, ⟨Cs, hsupp⟩, hpair, ⟨Cr, hrho⟩, hIlp, hIlog⟩ :=
    seed_cells hj S hab hbj Sel hwin
  obtain ⟨C, hC0, hrat⟩ := ratio_bound hab hbj ham hm hwin
  have ha1 := S.one_le_a
  have hkb : ∀ n, 0 < T.k n b := fun n => SeedCells.k_pos' T n (by omega) hbj
  have hkm : ∀ n, 0 < T.k n m := fun n => SeedCells.k_pos' T n (by omega) (by omega)
  have hrho0 : ∀ n (l : Fin (b + 1 - S.a)), 0 < seedRho Sel n l := fun n l => by
    unfold seedRho
    have : 0 < refRadius (T.γ n) := Real.exp_pos _
    have := hkb n; have := Sel.sel.P_pos n l; have := SeedCells.ka_pos (S := S) n
    positivity
  have hr1 : ∀ n, T.k n b ≤ T.k n m → 1 ≤ T.k n m / T.k n b := fun n h =>
    (one_le_div (hkb n)).2 h
  refine ⟨fun n l => mul_pos (hrho0 n _) (div_pos (hkm n) (hkb n)), ⟨Cp, ?_⟩, ⟨C + Cs, ?_⟩, ?_,
    ⟨Cr + C, ?_⟩, ?_, ?_⟩
  · filter_upwards [hprice, hrat] with n hn hr l
    exact (price_rescale_anti (hkb n) hr.1 _ (hSC n _).2.1 (T.γ_pos n)).trans (hn _)
  · filter_upwards [hsupp, hrat] with n hn hr l x hx
    have hγ := T.γ_pos n
    have h := log_two_add_le (hr1 n hr.1) (hkb n).le (norm_nonneg (x - Sel.X n (Sel.ret hm l)))
    rw [div_mul_cancel₀ _ (hkb n).ne'] at h
    have := mul_le_mul_of_nonneg_left h hγ.le
    rw [mul_add] at this
    linarith [hn _ x hx, hr.2]
  · intro ε hε
    filter_upwards [hpair ε hε] with n hn l
    have e : ∀ t : ℝ, T.k n m * t / seedRhoR Sel hm n l =
        T.k n b * t / seedRho Sel n (Sel.ret hm l) := fun t => by
      unfold seedRhoR
      have := hkm n; have := hkb n; have := hrho0 n (Sel.ret hm l)
      field_simp
    simp only [e]
    exact hn _
  · filter_upwards [hrho, hrat] with n hn hr l
    have hγ := T.γ_pos n
    have h1 := hr1 n hr.1
    unfold seedRhoR
    rw [Real.log_mul (hrho0 n _).ne' (by positivity)]
    have hl0 : 0 ≤ Real.log (T.k n m / T.k n b) := Real.log_nonneg h1
    have := abs_add_le (Real.log (seedRho Sel n (Sel.ret hm l))) (Real.log (T.k n m / T.k n b))
    rw [abs_of_nonneg hl0] at this
    have := mul_le_mul_of_nonneg_left this hγ.le
    rw [mul_add] at this
    linarith [hn (Sel.ret hm l), hr.2]
  · intro ε hε
    filter_upwards [hIlp ε hε, hrat] with n hn hr l
    exact (lpNorm_rescale_anti (hkb n) hr.1 _ (hSI n _).2.1 (T.γ_pos n)).trans (hn _)
  · intro ε hε
    have hc : 0 < (1 + C) ^ 2 := by positivity
    filter_upwards [hIlog (ε / (1 + C) ^ 2) (by positivity), hrat] with n hn hr l
    have hγ := T.γ_pos n
    have hpt : ∀ x, ENNReal.ofReal (seedInner Sel n (Sel.ret hm l) x *
        (1 + T.γ n * Real.log (2 + T.k n m * ‖x - Sel.X n (Sel.ret hm l)‖)) ^ 2) ≤
        ENNReal.ofReal ((1 + C) ^ 2) * ENNReal.ofReal (seedInner Sel n (Sel.ret hm l) x *
        (1 + T.γ n * Real.log (2 + T.k n b * ‖x - Sel.X n (Sel.ret hm l)‖)) ^ 2) := by
      intro x
      rw [← ENNReal.ofReal_mul hc.le]
      refine ENNReal.ofReal_le_ofReal ?_
      set t := ‖x - Sel.X n (Sel.ret hm l)‖
      have ht : 0 ≤ t := norm_nonneg _
      have h := log_two_add_le (hr1 n hr.1) (hkb n).le ht
      rw [div_mul_cancel₀ _ (hkb n).ne'] at h
      have hL : 0 ≤ T.γ n * Real.log (2 + T.k n b * t) :=
        mul_nonneg hγ.le (Real.log_nonneg (by nlinarith [mul_nonneg (hkb n).le ht]))
      have hM : 0 ≤ T.γ n * Real.log (2 + T.k n m * t) :=
        mul_nonneg hγ.le (Real.log_nonneg (by nlinarith [mul_nonneg (hkm n).le ht]))
      have hup : T.γ n * Real.log (2 + T.k n m * t) ≤ C + T.γ n * Real.log (2 + T.k n b * t) := by
        have := mul_le_mul_of_nonneg_left h hγ.le
        rw [mul_add] at this
        linarith [hr.2]
      have hsq : (1 + T.γ n * Real.log (2 + T.k n m * t)) ^ 2 ≤
          (1 + C) ^ 2 * (1 + T.γ n * Real.log (2 + T.k n b * t)) ^ 2 := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by linarith) ?_ 2
        nlinarith [mul_nonneg hC0 hL]
      have hI0 := (hSI n (Sel.ret hm l)).2.1 x
      nlinarith [mul_le_mul_of_nonneg_left hsq hI0]
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (hn (Sel.ret hm l)) _).trans ?_
    rw [← ENNReal.ofReal_mul hc.le]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp

end StepCells

end LTFixedRank
