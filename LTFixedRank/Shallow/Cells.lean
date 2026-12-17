import LTFixedRank.Shallow.Setup
import LTFixedRank.Shallow.TinyCores
import LTFixedRank.Shallow.TinyCores.Mass
import LTFixedRank.Shallow.TinyCores.Residual
import LTFixedRank.Shallow.BgKernel
import LTFixedRank.Shallow.Blocks.BaseHyp

/-!
# Assembly of the shallow cells

Paper, Sections 5.1–5.2. `exists_shallowCells` builds a `ShallowCells` record from the tiny
cores of `Shallow/TinyCores*.lean` (cells `Y_i = U 𝟙_{B(x_i, 2s) ∩ Ω}` at the final seeds,
`s = e^{-ε/γ}`: their mass, residual, `Lᵖ` bound and free diagonal estimate) and the kernel change
from `W` to `𝒲 = W + Z₀` (`bg_kernel_of`). On the `𝔘`-null set of indices where the seed balls
overlap, the centres are replaced by spread-out points `5 s i e₁` (`FinalStage.cellCentre`), so
that the balls are disjoint at every index.

Proofs owned by milestone P14.
-/

open MeasureTheory Filter Topology Metric

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j}

namespace FinalStage

variable (F : FinalStage T)

/-- The seed balls `B(x_i, 2s)` are pairwise disjoint at index `n`. -/
def SeedsApart (ε : ℝ) (n : ℕ) : Prop :=
  Pairwise fun i i' : Fin F.q => Disjoint (closedBall (F.seed n i) (2 * tinyRad (T := T) ε n))
    (closedBall (F.seed n i') (2 * tinyRad (T := T) ε n))

/-- Spread-out centres `5 s i e₁`. -/
def spreadCentre (ε : ℝ) (n : ℕ) (i : Fin F.q) : Plane :=
  (5 * tinyRad (T := T) ε n * (i : ℕ)) • EuclideanSpace.single 0 1

open Classical in
/-- The cell centres: the seeds when their balls are disjoint, spread-out points otherwise. -/
def cellCentre (ε : ℝ) (n : ℕ) (i : Fin F.q) : Plane :=
  if F.SeedsApart ε n then F.seed n i else F.spreadCentre ε n i

theorem cellCentre_disjoint (ε : ℝ) (n : ℕ) :
    Pairwise fun i i' : Fin F.q =>
      Disjoint (closedBall (F.cellCentre ε n i) (2 * tinyRad (T := T) ε n))
        (closedBall (F.cellCentre ε n i') (2 * tinyRad (T := T) ε n)) := by
  by_cases h : F.SeedsApart ε n
  · intro i i' hii
    simp only [cellCentre, if_pos h]
    exact h hii
  · intro i i' hii
    simp only [cellCentre, if_neg h, spreadCentre]
    apply closedBall_disjoint_closedBall
    have hs : 0 < tinyRad (T := T) ε n := Real.exp_pos _
    have hne : (i : ℕ) ≠ (i' : ℕ) := Fin.val_ne_of_ne hii
    have h1 : 1 ≤ |((i : ℕ) : ℝ) - ((i' : ℕ) : ℝ)| := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : ((i : ℕ) : ℝ) + 1 ≤ (i' : ℕ) := by exact_mod_cast hlt
        rw [abs_sub_comm]; exact le_abs.2 (Or.inl (by linarith))
      · have : ((i' : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hlt
        exact le_abs.2 (Or.inl (by linarith))
    rw [dist_eq_norm, ← sub_smul, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_eq_abs, show 5 * tinyRad (T := T) ε n * ((i : ℕ) : ℝ) -
        5 * tinyRad (T := T) ε n * ((i' : ℕ) : ℝ) =
        5 * tinyRad (T := T) ε n * (((i : ℕ) : ℝ) - ((i' : ℕ) : ℝ)) by ring,
      abs_mul, abs_of_pos (by positivity)]
    nlinarith

theorem cellCentre_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (𝔘 : Filter ℕ), F.cellCentre ε n = F.seed n := by
  filter_upwards [F.Ycore_disjoint hε] with n h
  funext i
  have h' : F.SeedsApart ε n := h
  simp only [cellCentre, ite_eq_left_iff]; exact fun h'' => absurd h' h''

/-- Cells with pairwise disjoint balls add up to at most `U`. -/
theorem sum_cell_le_U {c : Fin F.q → Plane} {r : ℝ}
    (hd : Pairwise fun i i' => Disjoint (closedBall (c i) r) (closedBall (c i') r))
    (n : ℕ) (x : Plane) : ∑ i, F.cell (c i) r n x ≤ F.U n x := by
  by_cases hx : ∃ i, x ∈ closedBall (c i) r
  · obtain ⟨i, hi⟩ := hx
    rw [Finset.sum_eq_single i]
    · exact F.cell_le_U _ _ n x
    · intro k _ hk
      unfold cell
      exact Set.indicator_of_notMem
        (fun h : x ∈ closedBall (c k) r ∩ F.Ω n => Set.disjoint_left.1 (hd hk) h.1 hi) _
    · intro h; exact absurd (Finset.mem_univ i) h
  · push_neg at hx
    rw [Finset.sum_eq_zero fun k _ => by
      unfold cell
      exact Set.indicator_of_notMem (fun h : x ∈ closedBall (c k) r ∩ F.Ω n => hx k h.1) _]
    exact F.U_nonneg n x

/-- `γ log(1/h) → 0`, from `(k_j/k_{m+1})^r → 1`. -/
private theorem gamma_log_inv_h_cells : Tendsto (fun n => T.γ n * Real.log (1 / F.h n))
    (𝔘 : Filter ℕ) (𝓝 0) := by
  have h1 : Tendsto (fun n => Real.log ((T.k n j / T.k n (F.m + 1)) ^ Exps.r (T.γ n)))
      (𝔘 : Filter ℕ) (𝓝 0) := by
    have h0 := (Real.continuousAt_log one_ne_zero).tendsto.comp F.shallow_flat
    rw [Real.log_one] at h0
    exact h0
  have h2 := h1.const_mul (-(1 / 2))
  rw [mul_zero] at h2
  refine h2.congr' (Eventually.of_forall fun n => ?_)
  have hj : 1 ≤ j := by have := F.m_add_q; have := F.one_le_q; omega
  have hmj : F.m + 1 ≤ j := by have := F.m_add_q; have := F.one_le_q; omega
  have hh : 0 < T.k n j / T.k n (F.m + 1) :=
    div_pos (T.k_pos n hj le_rfl) (T.k_pos n (by omega) hmj)
  show -(1 / 2) * Real.log ((T.k n j / T.k n (F.m + 1)) ^ Exps.r (T.γ n)) =
    T.γ n * Real.log (1 / (T.k n j / T.k n (F.m + 1)))
  rw [Real.log_rpow hh, show (1 : ℝ) / (T.k n j / T.k n (F.m + 1)) =
    (T.k n j / T.k n (F.m + 1))⁻¹ from one_div _, Real.log_inv, Exps.r]
  ring

/-- On the window, `6 e^{-b/γ} / u² ≤ ε γ` eventually. -/
private theorem exp_div_sq_le_cells {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n),
      6 * Real.exp (-(b / T.γ n)) / u ^ 2 ≤ ε * T.γ n := by
  have hlog := (isO1_iff.1 (F.gamma_log_inv_h_cells)) (b / 16) (by positivity)
  have h24 : 0 < Real.log 24 := Real.log_pos (by norm_num)
  have hg0 : 0 < min (min ((b / 8) ^ 2) (b / (4 * Real.log 24))) (ε * b ^ 2 / 32) :=
    lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  filter_upwards [hlog, T.γ_lim.eventually (gt_mem_nhds hg0)] with n hl hγn u hu
  have hγ := T.γ_pos n
  have hj : 1 ≤ j := by have := F.m_add_q; have := F.one_le_q; omega
  have hmj : F.m + 1 ≤ j := by have := F.m_add_q; have := F.one_le_q; omega
  have hh : 0 < F.h n := div_pos (T.k_pos n hj le_rfl) (T.k_pos n (by omega) hmj)
  set γ := T.γ n with hγdef
  set A := Real.log (1 / F.h n) with hAdef
  set s := γ ^ (-(1 / 2 : ℝ)) with hsdef
  have hγ1 : γ < (b / 8) ^ 2 := (lt_min_iff.1 (lt_min_iff.1 hγn).1).1
  have hγ2 : γ < b / (4 * Real.log 24) := (lt_min_iff.1 (lt_min_iff.1 hγn).1).2
  have hγ3 : γ < ε * b ^ 2 / 32 := (lt_min_iff.1 hγn).2
  have hl' : γ * A < b / 16 := (abs_lt.1 hl).2
  have hs0 : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have hsq : s = (Real.sqrt γ)⁻¹ := by rw [hsdef, Real.sqrt_eq_rpow, Real.rpow_neg hγ.le]
  have hsb : Real.sqrt γ < b / 8 := by
    rw [Real.sqrt_lt' (by positivity)]; exact hγ1
  have hA : 4 * A ≤ b / (4 * γ) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hS : 2 * s ≤ b / (4 * γ) := by
    rw [hsq, le_div_iff₀ (by positivity)]
    rw [show 2 * (Real.sqrt γ)⁻¹ * (4 * γ) = 8 * (γ / Real.sqrt γ) by ring, Real.div_sqrt]
    linarith
  have hL24 : Real.log 24 ≤ b / (4 * γ) := by
    rw [le_div_iff₀ (by positivity)]
    have := hγ2; rw [lt_div_iff₀ (by positivity)] at this; linarith
  have hexp1 : Real.exp (-(b / (4 * γ))) ≤ ε * γ := by
    set x := b / (4 * γ) with hx
    have hx0 : 0 ≤ x := by positivity
    have hq := Real.quadratic_le_exp_of_nonneg hx0
    have hx2 : ε * γ * (x ^ 2 / 2) = ε * b ^ 2 / (32 * γ) := by
      rw [hx]; field_simp; ring
    have h1 : 1 ≤ ε * γ * (x ^ 2 / 2) := by
      rw [hx2, le_div_iff₀ (by positivity)]; linarith
    have h2 : 1 ≤ ε * γ * Real.exp x :=
      h1.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    calc Real.exp (-x) = Real.exp (-x) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-x) * (ε * γ * Real.exp x) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = ε * γ * (Real.exp (-x) * Real.exp x) := by ring
      _ = ε * γ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have key : 24 * Real.exp (-(b / γ)) * Real.exp (2 * s) * Real.exp (4 * A) ≤ ε * γ := by
    calc 24 * Real.exp (-(b / γ)) * Real.exp (2 * s) * Real.exp (4 * A)
        = Real.exp (Real.log 24 + -(b / γ) + 2 * s + 4 * A) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ Real.exp (-(b / (4 * γ))) := Real.exp_le_exp.2 (by
          have : b / γ = 4 * (b / (4 * γ)) := by field_simp
          linarith)
      _ ≤ ε * γ := hexp1
  set L := F.h n ^ 2 * Real.exp (-s) / 2 with hLdef
  have hL : 0 < L := by positivity
  have hu0 : L ≤ u := hu.1
  have hupos : 0 < u := lt_of_lt_of_le hL hu0
  have e1 : Real.exp (4 * A) = (F.h n)⁻¹ ^ 4 := by
    rw [show 4 * A = Real.log ((F.h n)⁻¹ ^ 4) by rw [Real.log_pow, hAdef, one_div]; push_cast; ring]
    exact Real.exp_log (by positivity)
  have e2 : Real.exp (2 * s) * Real.exp (-s) ^ 2 = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, show 2 * s + (-s + -s) = 0 by ring, Real.exp_zero]
  have hid : Real.exp (2 * s) * Real.exp (4 * A) * L ^ 2 = 1 / 4 := by
    rw [hLdef, e1]
    calc Real.exp (2 * s) * (F.h n)⁻¹ ^ 4 * (F.h n ^ 2 * Real.exp (-s) / 2) ^ 2
        = (Real.exp (2 * s) * Real.exp (-s) ^ 2) * ((F.h n)⁻¹ ^ 4 * F.h n ^ 4) / 4 := by ring
      _ = 1 / 4 := by rw [e2, ← mul_pow, inv_mul_cancel₀ hh.ne', one_pow]; ring
  rw [div_le_iff₀ (by positivity)]
  have hLu : L ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hL.le hu0 2
  calc 6 * Real.exp (-(b / γ))
      = 24 * Real.exp (-(b / γ)) * Real.exp (2 * s) * Real.exp (4 * A) * L ^ 2 := by
        rw [show 24 * Real.exp (-(b / γ)) * Real.exp (2 * s) * Real.exp (4 * A) * L ^ 2 =
          24 * Real.exp (-(b / γ)) * (Real.exp (2 * s) * Real.exp (4 * A) * L ^ 2) by ring, hid]
        ring
    _ ≤ ε * γ * L ^ 2 := mul_le_mul_of_nonneg_right key (by positivity)
    _ ≤ ε * γ * u ^ 2 := mul_le_mul_of_nonneg_left hLu (by positivity)

/-- `W = W₀ + Z ≤ V'`. -/
private theorem W_le_V'_cells (n : ℕ) (x : Plane) : F.W n x ≤ F.V' n x := by
  have hZ := F.Z_le n x
  simp only [FinalStage.W, FinalStage.W₀, FinalStage.U₀, Pi.add_apply] at hZ ⊢
  by_cases hx : x ∈ F.Ω n
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx), zero_add]
    rwa [Set.indicator_of_mem hx] at hZ
  · rw [Set.indicator_of_mem (Set.mem_compl hx)]
    rw [Set.indicator_of_notMem hx] at hZ
    linarith

end FinalStage

theorem exists_shallowCells (F : FinalStage T) (hq : 2 ≤ F.q) : Nonempty (ShallowCells F) := by
  obtain ⟨ε₀, hε₀, hresε⟩ := tinyCore_residual F
  set ε := min ε₀ (1 / 2) / 2 with hεdef
  have hm : 0 < min ε₀ (1 / 2) := lt_min hε₀ (by norm_num)
  have hε : 0 < ε := by positivity
  have hεε₀ : ε < ε₀ := by
    have := min_le_left ε₀ (1 / 2); rw [hεdef]; linarith
  have hε2 : ε < 1 / 2 := by
    have := min_le_right ε₀ (1 / 2); rw [hεdef]; linarith
  obtain ⟨b, b', hb, hb', hres⟩ := hresε ε hε hεε₀
  set x := F.cellCentre ε with hxdef
  set rad := FinalStage.tinyRad (T := T) ε with hraddef
  set Y : ℕ → Fin F.q → Plane → ℝ := fun n i => F.cell (x n i) (2 * rad n) n with hYdef
  have hYev : ∀ᶠ n in (𝔘 : Filter ℕ), Y n = F.Ycore ε n := by
    filter_upwards [F.cellCentre_eventually hε] with n h
    funext i
    simp only [hYdef, hxdef, h]
    rfl
  have hxev := F.cellCentre_eventually hε
  have hYm : ∀ n i, Measurable (Y n i) := fun n i => F.cell_measurable _ _ n
  have hY0 : ∀ n i x, 0 ≤ Y n i x := fun n i x => F.cell_nonneg _ _ n x
  have hYU : ∀ n x, ∑ i, Y n i x ≤ F.U n x := fun n x =>
    F.sum_cell_le_U (F.cellCentre_disjoint ε n) n x
  have hresY : ∃ b b' : ℝ, 0 < b ∧ 0 < b' ∧ ∀ᶠ n in (𝔘 : Filter ℕ),
      (∀ᵐ x ∂volume, F.U n x - ∑ i, Y n i x ≤ Real.exp (-(b / T.γ n))) ∧
        ∫⁻ x, ENNReal.ofReal (F.U n x - ∑ i, Y n i x) ≤
          ENNReal.ofReal (Real.exp (-(b' / T.γ n))) := by
    refine ⟨b, b', hb, hb', ?_⟩
    filter_upwards [hres, hYev] with n h hY
    rw [hY]; exact h
  obtain ⟨CY, -, hYlp⟩ := F.Y_lp
  have hlp : ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
      eLpNorm (Y n i) (ENNReal.ofReal (Exps.p (T.γ n))) volume ≤
        ENNReal.ofReal (C * T.γ n) :=
    ⟨CY, hYlp.mono fun n h i => h _ _⟩
  obtain ⟨hbg, hbghs⟩ := bg_kernel_of F Y hYm hY0 hYU hresY hlp
  exact ⟨{
    x := x
    rad := rad
    rad_eq := ⟨ε, hε, fun n => rfl⟩
    Y := Y
    Y_eq := fun n i => rfl
    disjoint := fun n => F.cellCentre_disjoint ε n
    mass := fun i => by
      show IsO1 _
      refine Filter.Tendsto.congr' ?_ (F.Ycore_mass hε hε2 i)
      filter_upwards [hYev] with n h
      rw [h]
    residual := hresY
    sep := fun i i' hii ε' hε' => by
      filter_upwards [F.seed_sep i i' hii ε' hε', hxev] with n h hx
      rw [show x n = F.seed n from hx]; exact h
    pole_alt := fun l => by
      rcases F.pole_alt l with h | h
      · exact Or.inl h
      · refine Or.inr fun i ε' hε' => ?_
        filter_upwards [h i ε' hε', hxev] with n h hx
        rw [show x n = F.seed n from hx]; exact h
    Y_meas := hYm
    Y_int := fun n i => F.cell_integrable _ _ n
    Y_lp := hlp
    free_diag := fun δ hδ => by
      filter_upwards [F.free_diag hε hε2 δ hδ, hYev] with n h hY u hu i
      rw [hY]; exact h u hu i
    bg_kernel := hbg
    bg_kernel_hs := hbghs
    bathgram := fun ε hε => by
      obtain ⟨b, b', hb, -, hres⟩ := hresY
      have hε1 : 0 < min ε 1 := lt_min hε one_pos
      filter_upwards [hres, F.eventually_norm_resolvent_W_le, F.exp_div_sq_le_cells hb hε1,
        T.γ_lim.eventually (gt_mem_nhds one_pos)] with n hr hWb hexp hγ1 u hu g
      obtain ⟨hne, hnorm⟩ := hWb u hu
      have hγ := T.γ_pos n
      have hj : 1 ≤ j := by have := F.m_add_q; have := F.one_le_q; omega
      have hmj : F.m + 1 ≤ j := by have := F.m_add_q; have := F.one_le_q; omega
      have hh : 0 < F.h n := div_pos (T.k_pos n hj le_rfl) (T.k_pos n (by omega) hmj)
      have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu.1
      set M := Real.exp (-(b / T.γ n)) with hMdef
      have hM0 : 0 ≤ M := (Real.exp_pos _).le
      set Z₀ : Plane → ℝ := F.U n - ∑ i, Y n i with hZ₀def
      have hZ₀x : ∀ x, Z₀ x = F.U n x - ∑ i, Y n i x := fun x => by
        simp [hZ₀def, Finset.sum_apply]
      have hZ0 : ∀ x, 0 ≤ Z₀ x := fun x => by rw [hZ₀x]; exact sub_nonneg.2 (hYU n x)
      set Z₀' : Plane → ℝ := fun x => min (Z₀ x) M with hZ₀'def
      have hae : F.W n + Z₀ =ᵐ[volume] F.W n + Z₀' := by
        filter_upwards [hr.1] with x hx
        simp only [Pi.add_apply, hZ₀'def]
        rw [min_eq_left (by rw [hZ₀x]; exact hx)]
      have hWm : Measurable (F.W n) :=
        ((F.measurable_V' n).indicator (F.Ω_meas n).compl).add (F.measurable_Z n)
      have hW0 : ∀ x, 0 ≤ F.W n x := fun x =>
        add_nonneg (Set.indicator_nonneg (fun x _ => F.V'_nonneg n x) x) (F.Z_nonneg n x)
      have hWp : MemLp (F.W n) (ENNReal.ofReal (1 + T.γ n)) :=
        (F.memLp_V' n).of_le hWm.aestronglyMeasurable (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (hW0 x), Real.norm_of_nonneg (F.V'_nonneg n x)]
          exact F.W_le_V'_cells n x)
      have hZ₀m : Measurable Z₀ := (F.measurable_U n).sub (by
        convert Finset.measurable_sum Finset.univ fun i _ => hYm n i using 1
        ext a; simp [Finset.sum_apply])
      have hZ₀'m : Measurable Z₀' := hZ₀m.min measurable_const
      have hZ₀'0 : ∀ x, 0 ≤ Z₀' x := fun x => le_min (hZ0 x) hM0
      have hZ₀'V : ∀ x, Z₀' x ≤ F.V' n x := fun x =>
        (min_le_left _ _).trans (by
          rw [hZ₀x]
          have h1 := hYU n x
          have h2 : 0 ≤ ∑ i, Y n i x := Finset.sum_nonneg fun i _ => hY0 n i x
          have h3 := F.U_le n x
          have h4 : (F.Ω n).indicator (F.V' n) x ≤ F.V' n x := by
            by_cases hx : x ∈ F.Ω n
            · rw [Set.indicator_of_mem hx]
            · rw [Set.indicator_of_notMem hx]; exact F.V'_nonneg n x
          linarith)
      have hZ₀'p : MemLp Z₀' (ENNReal.ofReal (1 + T.γ n)) :=
        (F.memLp_V' n).of_le hZ₀'m.aestronglyMeasurable (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (hZ₀'0 x), Real.norm_of_nonneg (F.V'_nonneg n x)]
          exact hZ₀'V x)
      have hZ₀'b : ∀ x, |Z₀' x| ≤ M := fun x => by
        rw [abs_of_nonneg (hZ₀'0 x)]; exact min_le_right _ _
      have hRn : ‖resolvent (F.W n) u‖ ≤ 3 / u ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hex := hexp u hu
      have hRM : ‖resolvent (F.W n) u‖ * M ≤ 3 * M / u ^ 2 := by
        calc ‖resolvent (F.W n) u‖ * M ≤ 3 / u ^ 2 * M := mul_le_mul_of_nonneg_right hRn hM0
          _ = 3 * M / u ^ 2 := by ring
      have hsmall : ‖resolvent (F.W n) u‖ * M ≤ 1 / 2 := by
        have : min ε 1 * T.γ n ≤ 1 := by
          calc min ε 1 * T.γ n ≤ 1 * 1 :=
                mul_le_mul (min_le_right _ _) hγ1.le hγ.le zero_le_one
            _ = 1 := one_mul 1
        have : 6 * M / u ^ 2 = 2 * (3 * M / u ^ 2) := by ring
        linarith
      obtain ⟨-, hdiff⟩ := resolvent_add_bounds hγ hWp hWm
        (fun g => resolvent_spec hγ hWp hWm hW0 hu0 hne g) hZ₀'m hZ₀'p hM0 hZ₀'b hsmall
      rw [show F.W n + (F.U n - ∑ i, Y n i) = F.W n + Z₀ from rfl, resolvent_congr_ae hae u]
      calc ‖(resolvent (F.W n + Z₀') u - resolvent (F.W n) u) g‖
          ≤ 2 * ‖resolvent (F.W n) u‖ * M * ‖resolvent (F.W n) u g‖ := hdiff g
        _ ≤ 6 * M / u ^ 2 * ‖resolvent (F.W n) u g‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have : 2 * ‖resolvent (F.W n) u‖ * M = 2 * (‖resolvent (F.W n) u‖ * M) := by ring
            rw [this]
            have : 6 * M / u ^ 2 = 2 * (3 * M / u ^ 2) := by ring
            rw [this]; linarith
        _ ≤ min ε 1 * T.γ n * ‖resolvent (F.W n) u g‖ :=
            mul_le_mul_of_nonneg_right hex (norm_nonneg _)
        _ ≤ ε * T.γ n * ‖resolvent (F.W n) u g‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (min_le_left _ _) hγ.le) (norm_nonneg _) }⟩

end LTFixedRank
