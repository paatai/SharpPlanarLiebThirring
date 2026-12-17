import LTFixedRank.Cut.Proposition.Native

/-!
# Exponential shells: the weighted mass bound behind (zadd)

Let `p = 1 + γ`, `0 < γ ≤ 1`, `w(X) = (1 + γ log(2 + |X|))²`, and `g ≥ 0` vanish outside
`B̄(0, ρ)`, `ρ ≥ 1`. Two bounds on `∫ g w`:

* `weighted_mass_le_crude`: `∫ g w ≤ (1 + γ log(2+ρ))² δ^{1/p} (4ρ²)^{γ/p}` if `∫ g^p ≤ δ`
  (used when `γ T_i` stays bounded);
* `weighted_mass_le_shells`: if moreover `∫_{|X| > e^{n/γ}} g^p ≤ α + β e^{-e^{n/γ}/8}` for
  `n ≥ 1`, then with `N = γ log ρ` and `e^{1/γ}/16 ≥ 6`,
  `∫ g w ≤ 64e² δ^{1/p} + (N+1)(N+4)² 4e^{2(N+1)/p} α^{1/p} + 200e⁶ β^{1/p} e^{-e^{1/γ}/16}`.

The second is the paper's decomposition into `|X| ≤ e^{1/γ}` and the shells
`e^{n/γ} < |X| ≤ e^{(n+1)/γ}`, with Hölder on each shell.
-/

open MeasureTheory Metric Filter
open scoped ENNReal

noncomputable section

namespace LTFixedRank.Cut

/-- The weight `(1 + γ log(2 + |X|))²` of (zadd). -/
def zaddWeight (γ : ℝ) (X : Plane) : ℝ := (1 + γ * Real.log (2 + ‖X‖)) ^ 2

/-- The shells: `n = 0` is `|X| ≤ e^{1/γ}`, `n ≥ 1` is `e^{n/γ} < |X| ≤ e^{(n+1)/γ}`. -/
def shell (γ : ℝ) (n : ℕ) : Set Plane :=
  {X | ‖X‖ ≤ Real.exp ((n + 1) / γ) ∧ (n = 0 ∨ Real.exp (n / γ) < ‖X‖)}

lemma measurableSet_shell (γ : ℝ) (n : ℕ) : MeasurableSet (shell γ n) := by
  have hn : Measurable fun X : Plane => ‖X‖ := measurable_norm
  have e : shell γ n = {X : Plane | ‖X‖ ≤ Real.exp ((n + 1) / γ)} ∩
      ({_X : Plane | n = 0} ∪ {X | Real.exp (n / γ) < ‖X‖}) := by
    ext X; simp [shell]
  rw [e]
  refine (measurableSet_le hn measurable_const).inter ?_
  exact (MeasurableSet.const (n = 0)).union (measurableSet_lt measurable_const hn)

lemma shell_disjoint {γ : ℝ} (hγ : 0 < γ) : Pairwise fun i j => Disjoint (shell γ i) (shell γ j) := by
  have key : ∀ i j : ℕ, i < j → Disjoint (shell γ i) (shell γ j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro X ⟨hi, -⟩ ⟨-, hj | hj⟩
    · omega
    · have : Real.exp ((i + 1) / γ) ≤ Real.exp (j / γ) := by
        gcongr
        exact_mod_cast hij
      linarith
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

lemma iUnion_shell {γ : ℝ} (hγ : 0 < γ) : ⋃ n, shell γ n = Set.univ := by
  ext X
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases h : ‖X‖ ≤ Real.exp (1 / γ)
  · exact ⟨0, by simpa using h, Or.inl rfl⟩
  · push Not at h
    have hX : 0 < ‖X‖ := lt_trans (Real.exp_pos _) h
    set t := γ * Real.log ‖X‖
    have ht : 1 < t := by
      have := Real.log_lt_log (Real.exp_pos _) h
      rw [Real.log_exp] at this
      rw [div_lt_iff₀ hγ] at this
      simp only [t]; linarith
    set n := ⌈t⌉₊ - 1
    have hceil : t ≤ ⌈t⌉₊ := Nat.le_ceil t
    have hceil' : (⌈t⌉₊ : ℝ) < t + 1 := Nat.ceil_lt_add_one (by linarith)
    have h2 : 2 ≤ ⌈t⌉₊ := by
      have : (1 : ℝ) < ⌈t⌉₊ := lt_of_lt_of_le ht hceil
      exact_mod_cast this
    have hn : (n : ℝ) + 1 = ⌈t⌉₊ := by
      simp only [n]; rw [Nat.cast_sub (by omega)]; simp
    have hlogX : Real.log ‖X‖ = t / γ := by simp only [t]; field_simp
    refine ⟨n, ?_, Or.inr ?_⟩
    · rw [hn, ← Real.exp_log hX, hlogX]
      gcongr
    · rw [← Real.exp_log hX, hlogX]
      gcongr
      linarith

lemma zaddWeight_le_shell {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) {n : ℕ} {X : Plane}
    (hX : ‖X‖ ≤ Real.exp ((n + 1) / γ)) : zaddWeight γ X ≤ (n + 4) ^ 2 := by
  unfold zaddWeight
  have h0 : 0 ≤ Real.log (2 + ‖X‖) := Real.log_nonneg (by linarith [norm_nonneg X])
  have h3 : 2 + ‖X‖ ≤ 3 * Real.exp ((n + 1) / γ) := by
    have := Real.one_le_exp (show 0 ≤ ((n : ℝ) + 1) / γ by positivity)
    linarith
  have hlog : Real.log (2 + ‖X‖) ≤ Real.log 3 + (n + 1) / γ := by
    calc Real.log (2 + ‖X‖) ≤ Real.log (3 * Real.exp ((n + 1) / γ)) :=
          Real.log_le_log (by linarith [norm_nonneg X]) h3
      _ = _ := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hl3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have : γ * Real.log (2 + ‖X‖) ≤ n + 3 := by
    calc γ * Real.log (2 + ‖X‖) ≤ γ * (Real.log 3 + (n + 1) / γ) :=
          mul_le_mul_of_nonneg_left hlog hγ.le
      _ = γ * Real.log 3 + (n + 1) := by field_simp
      _ ≤ n + 3 := by nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)]
  have : 0 ≤ 1 + γ * Real.log (2 + ‖X‖) := by positivity
  nlinarith

lemma zaddWeight_le_ball {γ : ℝ} (hγ : 0 < γ) {ρ : ℝ} {X : Plane} (hX : ‖X‖ ≤ ρ) :
    zaddWeight γ X ≤ (1 + γ * Real.log (2 + ρ)) ^ 2 := by
  unfold zaddWeight
  have h0 : 0 ≤ Real.log (2 + ‖X‖) := Real.log_nonneg (by linarith [norm_nonneg X])
  have hl : Real.log (2 + ‖X‖) ≤ Real.log (2 + ρ) :=
    Real.log_le_log (by linarith [norm_nonneg X]) (by linarith)
  have h1 : 0 ≤ 1 + γ * Real.log (2 + ‖X‖) := by positivity
  have h2 : 1 + γ * Real.log (2 + ‖X‖) ≤ 1 + γ * Real.log (2 + ρ) := by
    have := mul_le_mul_of_nonneg_left hl hγ.le; linarith
  nlinarith

/-- `(4R²)^{γ/p} ≤ 4 R^{2γ/p}`, with `R = e^{k/γ}` giving `4 e^{2k/p}`. -/
lemma ball_factor_exp {γ : ℝ} (hγ : 0 < γ) (k : ℝ) :
    (4 * Real.exp (k / γ) ^ 2) ^ (γ / (1 + γ)) ≤ 4 * Real.exp (2 * k / (1 + γ)) := by
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.exp_nat_mul, ← Real.exp_mul]
  have h1 : (4 : ℝ) ^ (γ / (1 + γ)) ≤ 4 := by
    apply Real.rpow_le_self_of_one_le (by norm_num)
    rw [div_le_one (by linarith)]; linarith
  have h2 : ((2 : ℕ) : ℝ) * (k / γ) * (γ / (1 + γ)) = 2 * k / (1 + γ) := by
    push_cast; field_simp
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- The set integral of `g^p` over `E` is bounded by the full integral. -/
lemma setLIntegral_le_lintegral' (f : Plane → ℝ≥0∞) (E : Set Plane) :
    ∫⁻ X in E, f X ≤ ∫⁻ X, f X := setLIntegral_le_lintegral E f

variable {g : Plane → ℝ} {γ ρ δ α β : ℝ}

/-- Hölder on a region `E ⊆ B̄(0,R)` with weight bound `w ≤ W` on `E`. -/
lemma weighted_region_le (hg : Measurable g) (hγ : 0 < γ) (E : Set Plane)
    {R W a : ℝ} (hR : 0 ≤ R) (hW : 0 ≤ W) (ha : 0 ≤ a) (hE : E ⊆ closedBall 0 R)
    (hw : ∀ X ∈ E, zaddWeight γ X ≤ W)
    (hI : ∫⁻ X in E, ENNReal.ofReal (g X) ^ (1 + γ) ≤ ENNReal.ofReal a) (hg0 : ∀ X, 0 ≤ g X) :
    ∫⁻ X in E, ENNReal.ofReal (g X * zaddWeight γ X) ≤
      ENNReal.ofReal (W * (a ^ (1 / (1 + γ)) * (4 * R ^ 2) ^ (γ / (1 + γ)))) := by
  calc ∫⁻ X in E, ENNReal.ofReal (g X * zaddWeight γ X)
      ≤ ∫⁻ X in E, ENNReal.ofReal W * ENNReal.ofReal (g X) := by
        refine setLIntegral_mono (by fun_prop) fun X hX => ?_
        rw [← ENNReal.ofReal_mul hW]
        apply ENNReal.ofReal_le_ofReal
        rw [mul_comm W]
        exact mul_le_mul_of_nonneg_left (hw X hX) (hg0 X)
    _ = ENNReal.ofReal W * ∫⁻ X in E, ENNReal.ofReal (g X) :=
        lintegral_const_mul _ hg.ennreal_ofReal
    _ ≤ ENNReal.ofReal W * ((ENNReal.ofReal a) ^ (1 / (1 + γ)) *
          ENNReal.ofReal ((4 * R ^ 2) ^ (γ / (1 + γ)))) := by
        gcongr
        refine (lintegral_le_holder_ball g hg hγ E 0 hR hE).trans ?_
        gcongr
    _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg ha (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hW]

/-- **Crude bound** (bounded `γ T_i`). -/
theorem weighted_mass_le_crude (hg : Measurable g) (hg0 : ∀ X, 0 ≤ g X) (hγ : 0 < γ)
    (hρ : 0 ≤ ρ) (hsupp : ∀ X, ρ < ‖X‖ → g X = 0) (hδ0 : 0 ≤ δ)
    (hδ : ∫⁻ X, ENNReal.ofReal (g X) ^ (1 + γ) ≤ ENNReal.ofReal δ) :
    ∫⁻ X, ENNReal.ofReal (g X * zaddWeight γ X) ≤
      ENNReal.ofReal ((1 + γ * Real.log (2 + ρ)) ^ 2 *
        (δ ^ (1 / (1 + γ)) * (4 * ρ ^ 2) ^ (γ / (1 + γ)))) := by
  have hB := measurableSet_closedBall (x := (0 : Plane)) (ε := ρ)
  have hzero : ∫⁻ X, ENNReal.ofReal (g X * zaddWeight γ X) =
      ∫⁻ X in closedBall 0 ρ, ENNReal.ofReal (g X * zaddWeight γ X) := by
    rw [← lintegral_indicator hB]
    congr 1; ext X
    by_cases h : X ∈ closedBall (0 : Plane) ρ
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, hsupp X (by simpa using h)]; simp
  rw [hzero]
  exact weighted_region_le hg hγ _ hρ (sq_nonneg _) hδ0 le_rfl
    (fun X hX => zaddWeight_le_ball hγ (by simpa using hX))
    ((setLIntegral_le_lintegral _ _).trans hδ) hg0

/-- Terms of the far tail: `(n+4)² 4e^{2(n+1)/p} e^{-e^{n/γ}/(8p)} ≤ 100 e⁶ e^{-M} e^{-2n}`
with `M = e^{1/γ}/16 ≥ 6`. -/
lemma far_term_le (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hM : 6 ≤ Real.exp (1 / γ) / 16) {n : ℕ}
    (hn : 1 ≤ n) :
    ((n : ℝ) + 4) ^ 2 * (4 * Real.exp (2 * (n + 1) / (1 + γ))) *
        Real.exp (-(Real.exp (n / γ) / 8) / (1 + γ)) ≤
      100 * Real.exp 6 * Real.exp (-(Real.exp (1 / γ) / 16)) * Real.exp (-2) ^ n := by
  set M := Real.exp (1 / γ) / 16
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : 1 ≤ 1 + γ := by linarith
  have h1 : ((n : ℝ) + 4) ^ 2 ≤ 25 * Real.exp (2 * n - 2) := by
    have := Real.add_one_le_exp ((n : ℝ) - 1)
    have h5 : (n : ℝ) + 4 ≤ 5 * Real.exp (n - 1) := by linarith
    have : Real.exp (2 * n - 2) = Real.exp (n - 1) ^ 2 := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [this]; nlinarith
  have h2 : Real.exp (2 * (n + 1) / (1 + γ)) ≤ Real.exp (2 * (n + 1)) := by
    gcongr
    exact div_le_self (by positivity) hp1
  have h3 : M * n * 2 ≤ Real.exp (n / γ) / 8 := by
    have hsplit : Real.exp (n / γ) = Real.exp (1 / γ) * Real.exp ((n - 1) / γ) := by
      rw [← Real.exp_add]; ring_nf
    have : (n : ℝ) ≤ Real.exp ((n - 1) / γ) := by
      have := Real.add_one_le_exp (((n : ℝ) - 1) / γ)
      have : (n : ℝ) - 1 ≤ ((n : ℝ) - 1) / γ := le_div_self (by linarith) hγ hγ1
      linarith
    rw [hsplit]
    have := Real.exp_pos (1 / γ)
    simp only [M]; nlinarith
  have h4 : Real.exp (-(Real.exp (n / γ) / 8) / (1 + γ)) ≤ Real.exp (-(M * n)) := by
    gcongr
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by linarith)]
    have : 0 ≤ M * n := by positivity
    nlinarith
  have h5 : Real.exp (-2) ^ n = Real.exp (-2 * n) := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [h5]
  calc ((n : ℝ) + 4) ^ 2 * (4 * Real.exp (2 * (n + 1) / (1 + γ))) *
        Real.exp (-(Real.exp (n / γ) / 8) / (1 + γ))
      ≤ (25 * Real.exp (2 * n - 2)) * (4 * Real.exp (2 * (n + 1))) * Real.exp (-(M * n)) := by
        gcongr
    _ = 100 * Real.exp (4 * n - M * n) := by
        have : Real.exp (2 * n - 2) * Real.exp (2 * (n + 1)) * Real.exp (-(M * n)) =
            Real.exp (4 * n - M * n) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [← this]; ring
    _ ≤ 100 * Real.exp (6 - M - 2 * n) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ n - 1 by linarith) (show (0 : ℝ) ≤ M - 6 by linarith)]
    _ = 100 * Real.exp 6 * Real.exp (-M) * Real.exp (-2 * n) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf

/-- **Shell bound** (unbounded `γ T_i`). -/
theorem weighted_mass_le_shells (hg : Measurable g) (hg0 : ∀ X, 0 ≤ g X) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hρ : 1 ≤ ρ) (hsupp : ∀ X, ρ < ‖X‖ → g X = 0) (hδ0 : 0 ≤ δ) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hM : 6 ≤ Real.exp (1 / γ) / 16)
    (hδ : ∫⁻ X, ENNReal.ofReal (g X) ^ (1 + γ) ≤ ENNReal.ofReal δ)
    (htail : ∀ n : ℕ, 1 ≤ n → ∫⁻ X in {X : Plane | Real.exp (n / γ) < ‖X‖},
      ENNReal.ofReal (g X) ^ (1 + γ) ≤
        ENNReal.ofReal (α + β * Real.exp (-(Real.exp (n / γ) / 8)))) :
    ∫⁻ X, ENNReal.ofReal (g X * zaddWeight γ X) ≤
      ENNReal.ofReal (64 * Real.exp 2 * δ ^ (1 / (1 + γ)) +
        (γ * Real.log ρ + 1) * (γ * Real.log ρ + 4) ^ 2 *
          (4 * Real.exp (2 * (γ * Real.log ρ + 1) / (1 + γ))) * α ^ (1 / (1 + γ)) +
        200 * Real.exp 6 * β ^ (1 / (1 + γ)) * Real.exp (-(Real.exp (1 / γ) / 16))) := by
  set p := 1 + γ with hp
  set F : Plane → ℝ≥0∞ := fun X => ENNReal.ofReal (g X * zaddWeight γ X)
  set N := γ * Real.log ρ
  have hN : 0 ≤ N := mul_nonneg hγ.le (Real.log_nonneg hρ)
  have hp1 : 1 ≤ p := by linarith
  have hip : 0 ≤ 1 / p := by positivity
  -- per-shell coefficient
  set c : ℕ → ℝ := fun n => ((n : ℝ) + 4) ^ 2 * (4 * Real.exp (2 * (n + 1) / p))
  have hc0 : ∀ n, 0 ≤ c n := fun n => by positivity
  have hshell : ∀ n a, 0 ≤ a →
      ∫⁻ X in shell γ n, ENNReal.ofReal (g X) ^ p ≤ ENNReal.ofReal a →
      ∫⁻ X in shell γ n, F X ≤ ENNReal.ofReal (c n * a ^ (1 / p)) := by
    intro n a ha hI
    refine (weighted_region_le hg hγ (shell γ n) (Real.exp_pos _).le
      (by positivity) ha (fun X hX => by simpa using hX.1)
      (fun X hX => zaddWeight_le_shell hγ hγ1 hX.1) hI hg0).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have := ball_factor_exp hγ ((n : ℝ) + 1)
    have hapos : 0 ≤ a ^ (1 / p) := by positivity
    simp only [c]
    calc ((n : ℝ) + 4) ^ 2 * (a ^ (1 / p) * (4 * Real.exp ((n + 1) / γ) ^ 2) ^ (γ / p))
        ≤ ((n : ℝ) + 4) ^ 2 * (a ^ (1 / p) * (4 * Real.exp (2 * (n + 1) / p))) := by
          gcongr
      _ = _ := by ring
  -- the bound for each shell
  set d : ℕ → ℝ≥0∞ := fun n =>
    if n = 0 then ENNReal.ofReal (64 * Real.exp 2 * δ ^ (1 / p)) else
      (if Real.exp (n / γ) < ρ then ENNReal.ofReal (c n * α ^ (1 / p)) else 0) +
      ENNReal.ofReal (100 * Real.exp 6 * Real.exp (-(Real.exp (1 / γ) / 16)) *
        β ^ (1 / p) * Real.exp (-2) ^ n)
  have hterm : ∀ n, ∫⁻ X in shell γ n, F X ≤ d n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [d, ite_eq_left rfl]
      refine (hshell 0 δ hδ0 ((setLIntegral_le_lintegral _ _).trans hδ)).trans ?_
      apply ENNReal.ofReal_le_ofReal
      simp only [c, Nat.cast_zero]
      have : Real.exp (2 * (0 + 1) / p) ≤ Real.exp 2 := by
        gcongr; rw [zero_add, mul_one]; exact div_le_self (by norm_num) hp1
      have := Real.rpow_nonneg hδ0 (1 / p)
      nlinarith
    · simp only [d, ite_eq_right hn.ne']
      have hn1 : 1 ≤ n := hn
      have hsub : shell γ n ⊆ {X : Plane | Real.exp (n / γ) < ‖X‖} := fun X hX =>
        hX.2.resolve_left hn.ne'
      have hI := (lintegral_mono_set (μ := volume) (f := fun X => ENNReal.ofReal (g X) ^ p)
        hsub).trans (htail n hn1)
      have hab : 0 ≤ α + β * Real.exp (-(Real.exp (n / γ) / 8)) := by positivity
      have hS := hshell n _ hab hI
      have hsplit : (α + β * Real.exp (-(Real.exp (n / γ) / 8))) ^ (1 / p) ≤
          α ^ (1 / p) + β ^ (1 / p) * Real.exp (-(Real.exp (n / γ) / 8) / p) := by
        refine (Real.rpow_add_le_add_rpow hα (by positivity) hip
          (by rw [div_le_one (by linarith)]; exact hp1)).trans ?_
        rw [Real.mul_rpow hβ (Real.exp_pos _).le, ← Real.exp_mul]
        rw [mul_one_div]
      have hfar := far_term_le hγ hγ1 hM hn1
      have hβp : 0 ≤ β ^ (1 / p) := by positivity
      by_cases hρn : Real.exp (n / γ) < ρ
      · rw [ite_eq_left hρn, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine hS.trans (ENNReal.ofReal_le_ofReal ?_)
        calc c n * (α + β * Real.exp (-(Real.exp (n / γ) / 8))) ^ (1 / p)
            ≤ c n * (α ^ (1 / p) + β ^ (1 / p) * Real.exp (-(Real.exp (n / γ) / 8) / p)) :=
              mul_le_mul_of_nonneg_left hsplit (hc0 n)
          _ = c n * α ^ (1 / p) + β ^ (1 / p) *
                (c n * Real.exp (-(Real.exp (n / γ) / 8) / p)) := by ring
          _ ≤ _ := by
              have := mul_le_mul_of_nonneg_left hfar hβp
              simp only [c] at this ⊢
              nlinarith
      · rw [ite_eq_right hρn, zero_add]
        have hz : ∫⁻ X in shell γ n, F X = 0 := by
          rw [setLIntegral_congr_fun (measurableSet_shell γ n) (g := fun _ => 0) ?_,
            lintegral_zero]
          intro X hX
          have : ρ < ‖X‖ := lt_of_le_of_lt (not_lt.1 hρn) (hX.2.resolve_left hn.ne')
          simp [F, hsupp X this]
        rw [hz]; exact zero_le
  -- summation
  have hsum : ∫⁻ X, F X = ∑' n, ∫⁻ X in shell γ n, F X := by
    rw [← lintegral_iUnion (measurableSet_shell γ) (shell_disjoint hγ), iUnion_shell hγ,
      Measure.restrict_univ]
  rw [hsum]
  refine (tsum_le_tsum hterm).trans ?_
  -- split the bound
  set A0 := ENNReal.ofReal (64 * Real.exp 2 * δ ^ (1 / p))
  set a1 : ℕ → ℝ≥0∞ := fun n =>
    if n ≠ 0 ∧ Real.exp (n / γ) < ρ then ENNReal.ofReal (c n * α ^ (1 / p)) else 0
  set B := 100 * Real.exp 6 * Real.exp (-(Real.exp (1 / γ) / 16)) * β ^ (1 / p)
  have hdle : ∀ n, d n ≤ (if n = 0 then A0 else 0) + a1 n +
      ENNReal.ofReal B * ENNReal.ofReal (Real.exp (-2)) ^ n := by
    intro n
    have hB0 : 0 ≤ B := by positivity
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul hB0]
    by_cases hn : n = 0
    · subst hn
      have h1 : d 0 = A0 := by simp only [d, ite_eq_left rfl]; rfl
      rw [h1, ite_eq_left rfl]
      exact le_add_right (le_add_right le_rfl)
    · have h1 : d n = a1 n + ENNReal.ofReal (B * Real.exp (-2) ^ n) := by
        simp only [d, a1, ite_eq_right hn, ne_eq, hn, not_false_eq_true, true_and]; rfl
      rw [h1, ite_eq_right hn, zero_add]
  refine (tsum_le_tsum hdle).trans ?_
  rw [tsum_add, tsum_add, tsum_ite_eq, ENNReal.tsum_mul_left,
    ENNReal.tsum_geometric]
  -- finite part
  have hfin : ∑' n, a1 n ≤ ENNReal.ofReal ((N + 1) * (N + 4) ^ 2 *
      (4 * Real.exp (2 * (N + 1) / p)) * α ^ (1 / p)) := by
    have hzero : ∀ n ∉ Finset.range (⌊N⌋₊ + 1), a1 n = 0 := by
      intro n hn
      simp only [Finset.mem_range, not_lt] at hn
      simp only [a1]
      rw [ite_eq_right]
      rintro ⟨-, h⟩
      have hNn : N < n := by
        have := Nat.lt_floor_add_one N
        have : (⌊N⌋₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
        linarith
      have : Real.log ρ < n / γ := by
        rw [lt_div_iff₀ hγ]; simp only [N] at hNn; linarith
      have := Real.exp_lt_exp.2 this
      rw [Real.exp_log (by linarith)] at this
      linarith
    rw [tsum_eq_sum hzero]
    have hbound : ∀ n ∈ Finset.range (⌊N⌋₊ + 1), a1 n ≤
        ENNReal.ofReal ((N + 4) ^ 2 * (4 * Real.exp (2 * (N + 1) / p)) * α ^ (1 / p)) := by
      intro n hn
      simp only [a1]
      split_ifs with h
      · apply ENNReal.ofReal_le_ofReal
        have hnN : (n : ℝ) ≤ N := by
          have h2 := h.2
          have : (n : ℝ) / γ < Real.log ρ := by
            have := Real.log_lt_log (Real.exp_pos _) h2
            rwa [Real.log_exp] at this
          rw [div_lt_iff₀ hγ] at this
          simp only [N]; linarith
        simp only [c]
        have : Real.exp (2 * (n + 1) / p) ≤ Real.exp (2 * (N + 1) / p) := by
          gcongr
        have hαp : 0 ≤ α ^ (1 / p) := by positivity
        have : ((n : ℝ) + 4) ^ 2 ≤ (N + 4) ^ 2 := by
          have : (0 : ℝ) ≤ n + 4 := by positivity
          nlinarith
        gcongr
      · exact zero_le
    refine (Finset.sum_le_card_nsmul _ _ _ hbound).trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
    have hcard : ((⌊N⌋₊ + 1 : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (N + 1) := by
      rw [← ENNReal.ofReal_natCast]
      apply ENNReal.ofReal_le_ofReal
      push_cast
      linarith [Nat.floor_le hN]
    calc ((⌊N⌋₊ + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((N + 4) ^ 2 *
          (4 * Real.exp (2 * (N + 1) / p)) * α ^ (1 / p))
        ≤ ENNReal.ofReal (N + 1) * ENNReal.ofReal ((N + 4) ^ 2 *
          (4 * Real.exp (2 * (N + 1) / p)) * α ^ (1 / p)) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul (by linarith)]; ring_nf
  -- geometric part
  have hgeo : (1 - ENNReal.ofReal (Real.exp (-2)))⁻¹ ≤ 2 := by
    have he : Real.exp (-2) ≤ 1 / 2 := by
      have := Real.add_one_le_exp 2
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have : ENNReal.ofReal (Real.exp (-2)) ≤ 1 / 2 := by
      rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
      exact ENNReal.ofReal_le_ofReal he
    have h12 : (1 : ℝ≥0∞) / 2 ≤ 1 - ENNReal.ofReal (Real.exp (-2)) := by
      rw [ENNReal.le_sub_iff_add_le_left (by simp) (le_trans this (by norm_num))]
      calc ENNReal.ofReal (Real.exp (-2)) + 1 / 2 ≤ 1 / 2 + 1 / 2 := by gcongr
        _ = 1 := ENNReal.add_halves 1
    calc (1 - ENNReal.ofReal (Real.exp (-2)))⁻¹ ≤ (1 / 2)⁻¹ := ENNReal.inv_le_inv.2 h12
      _ = 2 := by simp
  have hB0 : 0 ≤ B := by positivity
  calc A0 + ∑' n, a1 n + ENNReal.ofReal B * (1 - ENNReal.ofReal (Real.exp (-2)))⁻¹
      ≤ A0 + ENNReal.ofReal ((N + 1) * (N + 4) ^ 2 *
          (4 * Real.exp (2 * (N + 1) / p)) * α ^ (1 / p)) + ENNReal.ofReal B * 2 := by
        gcongr
    _ = _ := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul hB0,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        simp only [B, N]
        ring

end LTFixedRank.Cut

end
