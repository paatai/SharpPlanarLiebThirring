import LTSmallExp.Local.Matrix.Outputs
import LTSmallExp.Local.Separation.Basic
import LTSmallExp.Local.Separation.Drop
import LTSmallExp.Local.Separation.Static
import LTSmallExp.Selection.Asymp
import LTFixedRank.Bessel.FreeKernel.TranslatesPosDef

/-!
# (realref), (lost) and `M_J(κ/2) ≥ 0` (paper, lines 882–900)

For a configuration (`Config`) let `J` be the sites of the closed disk of radius `r₀` about `c`
and `κ = ε/r₀`, `ε = T'^{-40}`.

* `realref` (line 888): for `b` supported on `J` with `‖b‖² ≤ e^{4T'}` and
  `κ/8 ≤ a ≤ a' ≤ 1`, the drop `ξ_b` with the penalty `bbᵗ` agrees with `n₊(M_J - bbᵗ)` up to
  `e^{-T'²}` in `d(k^r)`-measure on `(a, a']`. By (compare) it suffices to compare
  `n₊(M - bbᵗ) - n₊(M_{Jᶜ})` with `n₊(M_J - bbᵗ)`, which is (decouple): the empty annulus puts
  the other sites at distance `≥ (𝔑 - 1) r₀` from `J`, so the cross block at momentum `a/2` is
  `≤ e^{-T'^{40}/64}`.
* `lost` (line 896): `m κ^r - ∫_0^κ ξ_0 d(k^r) ≤ r κ^r tr(M_J(κ))₋ + 2e^{-F₀/3}`, from (drop),
  (extra), `realref` with `b = 0` on `(κ, 1]`, (endpoint) at `κ` and (hlocal).
* `kappa_psd` (line 899): `M_J(κ/2) ≥ 0`, since a negative direction would cost `≳ g` on
  `[κ/2, κ]` by `realref`.
-/

open MeasureTheory Metric Filter Topology Matrix Set

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (besselK0)
open LTFixedRank.Exps (r)

section ConfigFacts

variable {g b C₀ : ℝ} {Z : Plane → ℝ} {m : ℕ} {x : Fin m → Plane} {i j c : Fin m} {r₀ : ℝ}

theorem Config.r₀_pos (h : Config g b C₀ Z x i j c r₀) (hd : 0 < dist (x i) (x j)) : 0 < r₀ :=
  lt_of_lt_of_le (mul_pos hd (Real.exp_pos _)) h.r₀_ge

theorem Config.deficit_nonneg (h : Config g b C₀ Z x i j c r₀) (hC₀ : 0 ≤ C₀) :
    0 ≤ deficit g b Z x i j :=
  le_trans (mul_nonneg hC₀ (sq_nonneg _)) h.deficit_gt.le

theorem Config.r₀_le_dist (h : Config g b C₀ Z x i j c r₀) (hC₀ : 0 ≤ C₀) (hN : 1 ≤ annRatio g)
    (hr₀ : 0 < r₀) : r₀ ≤ dist (x i) (x j) := by
  have h1 : r₀ ≤ annRatio g * r₀ := le_mul_of_one_le_left hr₀.le hN
  have h2 : rPlus g b Z x i j ≤ dist (x i) (x j) := by
    unfold rPlus
    exact mul_le_of_le_one_right dist_nonneg
      (Real.exp_le_one_iff.2 (by linarith [h.deficit_nonneg hC₀]))
  linarith [h.r₀_le]

set_option maxRecDepth 4000 in
theorem Config.dist_compl (h : Config g b C₀ Z x i j c r₀) {i' j' : Fin m}
    (hi' : i' ∈ sitesNear x (x c) r₀) (hj' : j' ∉ sitesNear x (x c) r₀) :
    (annRatio g - 1) * r₀ ≤ dist (x i') (x j') := by
  simp only [sitesNear, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi' hj'
  have h1 : annRatio g * r₀ ≤ dist (x j') (x c) := by
    by_contra hlt
    exact h.annulus j' ⟨hj', lt_of_not_ge hlt⟩
  have h2 := dist_triangle (x j') (x i') (x c)
  rw [dist_comm (x j') (x i')] at h2
  linarith

end ConfigFacts

/-! ### Numerical facts -/

/-- `Λ = (𝔑 - 1) ε / 8 = (T'^{80} - 1)/(8 T'^{40})`, a lower bound for `a (𝔑 - 1) r₀` when
`a ≥ κ/8`. -/
def realrefLam (t : ℝ) : ℝ := (t ^ 80 - 1) / (8 * t ^ 40)

theorem realrefLam_bounds {t : ℝ} (ht : 2 ≤ t) :
    t ^ 40 / 16 ≤ realrefLam t ∧ realrefLam t ≤ t ^ 40 / 8 := by
  have h40 : 0 < t ^ 40 := by positivity
  have h80 : t ^ 80 = (t ^ 40) ^ 2 := by ring
  have hbig : 2 ≤ t ^ 40 := le_trans ht (le_self_pow₀ (by linarith) (by norm_num))
  unfold realrefLam
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

set_option maxRecDepth 4000 in
theorem realref_eventually_atTop (csep Cd : ℝ) (hcsep : 0 < csep) (hCd : 0 < Cd) :
    ∀ᶠ t in atTop, 2 ≤ t ∧
      (Real.exp (8 * t / 10) / (2 * csep) + 1) ^ 2 ≤ Real.exp (5000 * t) ∧
      2 * t ^ 40 * Real.exp (8 * t / 10) ≤ Real.exp (42 * t) ∧
      Real.exp (5000 * t) * (200 * (2 * Real.exp (42 * t) / csep + 1) ^ 2) *
          Real.exp (-(realrefLam t / 2)) ≤ Real.exp (-(realrefLam t / 4)) ∧
      4 ≤ realrefLam t ∧ Real.exp (-(realrefLam t / 8)) ≤ 1 / 2 ∧
      Cd * Real.exp (5000 * t) * Real.exp (-(realrefLam t / 8)) *
          (1 + realrefLam t / 8 + 42 * t) * Real.exp (84 * t) ≤ Real.exp (-(t ^ 2)) / 2 := by
  have hK₁ : 0 < 200 * (2 / csep + 1) ^ 2 := by positivity
  filter_upwards [eventually_ge_atTop (128 : ℝ),
    eventually_const_le_exp ((1 / (2 * csep) + 1) ^ 2),
    eventually_mul_exp_le_exp_pow (200 * (2 / csep + 1) ^ 2) 5084 64 hK₁ (by norm_num),
    eventually_mul_exp_le_exp_pow (88 * Cd) 5124 128 (by positivity) (by norm_num)]
    with t ht hK hE1 hE2
  have ht2 : 2 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  obtain ⟨hL1, hL2⟩ := realrefLam_bounds ht2
  have hpow : t ^ 40 ≤ Real.exp (40 * t) := by
    have := pow_le_exp_mul ht0.le 40
    norm_num at this
    exact this
  have h2e : (2 : ℝ) ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have h128 : (128 : ℝ) ≤ t ^ 40 := le_trans ht (le_self_pow₀ (by linarith) (by norm_num))
  have hexp_mul : ∀ u v : ℝ, Real.exp u * Real.exp v = Real.exp (u + v) := fun u v =>
    (Real.exp_add u v).symm
  refine ⟨ht2, ?_, ?_, ?_, by linarith, ?_, ?_⟩
  · have h1 : Real.exp (8 * t / 10) / (2 * csep) + 1 ≤
        (1 / (2 * csep) + 1) * Real.exp (8 * t / 10) := by
      have : 1 ≤ Real.exp (8 * t / 10) := Real.one_le_exp (by linarith)
      have e : Real.exp (8 * t / 10) / (2 * csep) = 1 / (2 * csep) * Real.exp (8 * t / 10) := by
        ring
      rw [e, add_mul, one_mul]
      linarith
    calc (Real.exp (8 * t / 10) / (2 * csep) + 1) ^ 2
        ≤ ((1 / (2 * csep) + 1) * Real.exp (8 * t / 10)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = (1 / (2 * csep) + 1) ^ 2 * (Real.exp (8 * t / 10) * Real.exp (8 * t / 10)) := by ring
      _ ≤ Real.exp t * (Real.exp (8 * t / 10) * Real.exp (8 * t / 10)) := by gcongr
      _ = Real.exp (t + (8 * t / 10 + 8 * t / 10)) := by rw [hexp_mul, hexp_mul]
      _ ≤ Real.exp (5000 * t) := Real.exp_le_exp.2 (by linarith)
  · calc 2 * t ^ 40 * Real.exp (8 * t / 10)
        ≤ Real.exp t * Real.exp (40 * t) * Real.exp (8 * t / 10) := by gcongr
      _ = Real.exp (t + 40 * t + 8 * t / 10) := by rw [hexp_mul, hexp_mul]
      _ ≤ Real.exp (42 * t) := Real.exp_le_exp.2 (by linarith)
  · have h1 : 2 * Real.exp (42 * t) / csep + 1 ≤ (2 / csep + 1) * Real.exp (42 * t) := by
      have : 1 ≤ Real.exp (42 * t) := Real.one_le_exp (by linarith)
      have e : 2 * Real.exp (42 * t) / csep = 2 / csep * Real.exp (42 * t) := by ring
      rw [e, add_mul, one_mul]
      linarith
    have h2 : Real.exp (5000 * t) * (200 * (2 * Real.exp (42 * t) / csep + 1) ^ 2) ≤
        200 * (2 / csep + 1) ^ 2 * Real.exp (5084 * t + t ^ 2) := by
      calc Real.exp (5000 * t) * (200 * (2 * Real.exp (42 * t) / csep + 1) ^ 2)
          ≤ Real.exp (5000 * t) * (200 * ((2 / csep + 1) * Real.exp (42 * t)) ^ 2) := by
            gcongr
        _ = 200 * (2 / csep + 1) ^ 2 *
              (Real.exp (5000 * t) * Real.exp (42 * t) * Real.exp (42 * t)) := by ring
        _ = 200 * (2 / csep + 1) ^ 2 * Real.exp (5000 * t + 42 * t + 42 * t) := by
            rw [hexp_mul, hexp_mul]
        _ ≤ 200 * (2 / csep + 1) ^ 2 * Real.exp (5084 * t + t ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity)
    have h3 : Real.exp (t ^ 40 / 64) ≤ Real.exp (realrefLam t / 4) :=
      Real.exp_le_exp.2 (by linarith)
    calc Real.exp (5000 * t) * (200 * (2 * Real.exp (42 * t) / csep + 1) ^ 2) *
          Real.exp (-(realrefLam t / 2))
        ≤ Real.exp (realrefLam t / 4) * Real.exp (-(realrefLam t / 2)) := by
          gcongr
          exact h2.trans (hE1.trans h3)
      _ = Real.exp (-(realrefLam t / 4)) := by rw [hexp_mul]; congr 1; ring
  · have h1 : Real.exp (-(realrefLam t / 8)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      have := Real.add_one_le_exp (1 : ℝ)
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    linarith
  · have h1 : 1 + realrefLam t / 8 + 42 * t ≤ 44 * Real.exp (40 * t) := by
      have : t ≤ t ^ 40 := le_self_pow₀ (by linarith) (by norm_num)
      have : (1 : ℝ) ≤ t ^ 40 := by linarith
      nlinarith
    have h2 : Real.exp (-(realrefLam t / 8)) ≤ Real.exp (-(t ^ 40 / 128)) :=
      Real.exp_le_exp.2 (by linarith)
    have h0 : 0 ≤ 1 + realrefLam t / 8 + 42 * t := by linarith
    calc Cd * Real.exp (5000 * t) * Real.exp (-(realrefLam t / 8)) *
          (1 + realrefLam t / 8 + 42 * t) * Real.exp (84 * t)
        ≤ Cd * Real.exp (5000 * t) * Real.exp (-(t ^ 40 / 128)) * (44 * Real.exp (40 * t)) *
            Real.exp (84 * t) := by gcongr
      _ = 44 * Cd * (Real.exp (5000 * t) * Real.exp (40 * t) * Real.exp (84 * t)) *
            Real.exp (-(t ^ 40 / 128)) := by ring
      _ = 44 * Cd * Real.exp (5124 * t) * Real.exp (-(t ^ 40 / 128)) := by
          rw [hexp_mul, hexp_mul]; congr 3; ring
      _ ≤ Real.exp (-(t ^ 2)) / 2 := by
          have h3 : 88 * Cd * (Real.exp (5124 * t) * Real.exp (t ^ 2)) *
              Real.exp (-(t ^ 40 / 128)) ≤ 1 := by
            rw [hexp_mul]
            calc 88 * Cd * Real.exp (5124 * t + t ^ 2) * Real.exp (-(t ^ 40 / 128))
                ≤ Real.exp (t ^ 40 / 128) * Real.exp (-(t ^ 40 / 128)) := by gcongr
              _ = 1 := by rw [hexp_mul]; simp
          have hFG : Real.exp (-(t ^ 2)) * Real.exp (t ^ 2) = 1 := by rw [hexp_mul]; simp
          calc 44 * Cd * Real.exp (5124 * t) * Real.exp (-(t ^ 40 / 128))
              = 44 * Cd * Real.exp (5124 * t) * Real.exp (-(t ^ 40 / 128)) *
                  (Real.exp (-(t ^ 2)) * Real.exp (t ^ 2)) := by rw [hFG, mul_one]
            _ = 88 * Cd * (Real.exp (5124 * t) * Real.exp (t ^ 2)) *
                  Real.exp (-(t ^ 40 / 128)) * Real.exp (-(t ^ 2)) / 2 := by ring
            _ ≤ 1 * Real.exp (-(t ^ 2)) / 2 := by gcongr
            _ = Real.exp (-(t ^ 2)) / 2 := by ring

theorem exp_neg_one_le_half : Real.exp (-1) ≤ 1 / 2 := by
  have := Real.add_one_le_exp (1 : ℝ)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-- `e^{-c/g} ≤ e^{-T'²}/2` for small `g`. -/
theorem eventually_exp_neg_div_le (c : ℝ) (hc : 0 < c) :
    ∀ᶠ g in 𝓝[>] 0, Real.exp (-(c / g)) ≤ Real.exp (-(sepT g ^ 2)) / 2 := by
  filter_upwards [Selection.eventually_mul_rpow_neg_le (a := 160 / 1000) (a' := 1) (C := 2 / c)
      (by norm_num), eventually_le_sepT 1, self_mem_nhdsWithin] with g h1 ht (hg : 0 < g)
  have hsq : sepT g ^ 2 ≤ g ^ (-(160 / 1000 : ℝ)) := by
    have e2 : (g ^ (-(80 / 1000 : ℝ))) ^ 2 = g ^ (-(160 / 1000 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]; norm_num
    have e : sepT g ^ 2 = g ^ (-(160 / 1000 : ℝ)) / 10 ^ 6 := by
      rw [← e2]; unfold sepT Scales.T; ring
    have h0 : 0 ≤ g ^ (-(160 / 1000 : ℝ)) := Real.rpow_nonneg hg.le _
    rw [e]; linarith
  have hg1 : g ^ (-(1 : ℝ)) = 1 / g := by rw [Real.rpow_neg_one, one_div]
  rw [hg1] at h1
  have hc' := hc.ne'
  have h2 : 2 * sepT g ^ 2 ≤ c / g := by
    have h3 : c * (2 / c * g ^ (-(160 / 1000 : ℝ))) = 2 * g ^ (-(160 / 1000 : ℝ)) := by
      field_simp
    calc 2 * sepT g ^ 2 ≤ 2 * g ^ (-(160 / 1000 : ℝ)) := by linarith
      _ = c * (2 / c * g ^ (-(160 / 1000 : ℝ))) := h3.symm
      _ ≤ c * (1 / g) := mul_le_mul_of_nonneg_left h1 hc.le
      _ = c / g := by ring
  have h3 : Real.exp (-(sepT g ^ 2)) ≤ 1 / 2 :=
    le_trans (Real.exp_le_exp.2 (by nlinarith)) exp_neg_one_le_half
  calc Real.exp (-(c / g)) ≤ Real.exp (-(sepT g ^ 2) + -(sepT g ^ 2)) :=
        Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (-(sepT g ^ 2)) * Real.exp (-(sepT g ^ 2)) := Real.exp_add _ _
    _ ≤ Real.exp (-(sepT g ^ 2)) * (1 / 2) := by gcongr
    _ = Real.exp (-(sepT g ^ 2)) / 2 := by ring

/-! ### (realref) -/

theorem abs_sub_sub_le (u v w : ℝ) : |u - (v - w)| ≤ |u - v| + |w| := by
  rw [show u - (v - w) = (u - v) + w by ring]
  exact abs_add_le _ _

theorem abs_sub_le_two_mul {A B M : ℝ} (hA : 0 ≤ A) (hA' : A ≤ M) (hB : 0 ≤ B) (hB' : B ≤ M) :
    |A - B| ≤ 2 * M := by
  rw [abs_le]; constructor <;> linarith

theorem abs_sub_sub_le_three_mul {A B C M : ℝ} (hA : 0 ≤ A) (hA' : A ≤ M) (hB : 0 ≤ B)
    (hB' : B ≤ M) (hC : 0 ≤ C) (hC' : C ≤ M) : |A - B - C| ≤ 3 * M := by
  rw [abs_le]; constructor <;> linarith

set_option maxRecDepth 4000 in
/-- **(realref)** (line 888). -/
theorem realref : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ ν₀ > 0, ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
    ∀ C₀ : ℝ, 0 ≤ C₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x → ∀ (i j c : Fin m) (r₀ : ℝ),
          Config g b C₀ Z x i j c r₀ → ∀ bv : Fin m → ℝ,
            (∀ l, bv l ≠ 0 → l ∈ sitesNear x (x c) r₀) → ∑ l, bv l ^ 2 ≤ Real.exp (4 * sepT g) →
            ∀ a a' : ℝ, clusterEps g / r₀ / 8 ≤ a → a ≤ a' → a' ≤ 1 →
              |dkr (r g) (dropPen g b Z x (sitesNear x (x c) r₀) (vecMulVec bv bv)) a a' -
                  dkr (r g) (fun k => subIdx (markMat (markAt g b Z x) x k - vecMulVec bv bv)
                    (sitesNear x (x c) r₀)) a a'| ≤
                Real.exp (-(sepT g ^ 2)) := by
  intro b csep hb hcsep
  obtain ⟨ν₁, c₁, hν₁, hc₁, hcomp⟩ := compare b csep hb hcsep
  obtain ⟨Cd, hCd, hdec⟩ := decouple csep hcsep
  refine ⟨ν₁, hν₁, fun ν hν hνle C₀ hC₀ => ?_⟩
  filter_upwards [hcomp ν hν hνle,
    tendsto_sepT.eventually (realref_eventually_atTop csep Cd hcsep hCd),
    eventually_exp_neg_div_le c₁ hc₁, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
    with g hcg hTg hcg' hg
  obtain ⟨hg0, hg1⟩ := hg
  obtain ⟨ht2, hpack, hL42, hcross, hΛ4, hε'half, hdecerr⟩ := hTg
  intro n Cs lam ε Z m x hH i j c r₀ hcfg bv hbv hb2 a a' ha haa' ha'
  set J := sitesNear x (x c) r₀ with hJ
  set P : Matrix (Fin m) (Fin m) ℝ := vecMulVec bv bv with hP
  have ht0 : 0 < sepT g := by linarith
  have hsep := hH.cores.sep
  -- the geometry of the configuration
  have hd : 0 < dist (x i) (x j) := lt_of_lt_of_le hcsep (hsep i j (Ne.symm hcfg.ne))
  have hr₀ : 0 < r₀ := hcfg.r₀_pos hd
  have hN : 1 ≤ annRatio g := by
    show (1 : ℝ) ≤ sepT g ^ 80
    exact one_le_pow₀ (by linarith)
  have hr₀e : r₀ ≤ Real.exp (8 * sepT g / 10) / 4 :=
    (hcfg.r₀_le_dist hC₀ hN hr₀).trans hcfg.close
  have hJcard' : (J.card : ℝ) ≤ Real.exp (5000 * sepT g) := by
    have h := Selection.card_le_of_separated J x (x c) hcsep
      (fun l hl => (Finset.mem_filter.1 hl).2) (fun l _ l' _ hll' => hsep l l' hll')
    have h2 : 2 * r₀ / csep ≤ Real.exp (8 * sepT g / 10) / (2 * csep) := by
      rw [div_le_div_iff₀ hcsep (by positivity)]
      calc 2 * r₀ * (2 * csep) = (4 * r₀) * csep := by ring
        _ ≤ Real.exp (8 * sepT g / 10) * csep := mul_le_mul_of_nonneg_right (by linarith) hcsep.le
    have h0 : 0 ≤ 2 * r₀ / csep := by positivity
    calc (J.card : ℝ) ≤ (2 * r₀ / csep + 1) ^ 2 := h
      _ ≤ (Real.exp (8 * sepT g / 10) / (2 * csep) + 1) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
      _ ≤ Real.exp (5000 * sepT g) := hpack
  have hJcard : (J.card : ℝ) ≤ Real.exp (5 * Scales.T g) := by
    rw [T_eq_sepT]
    refine hJcard'.trans (le_of_eq ?_)
    congr 1; ring
  -- the momentum `a`
  have hκ42 : Real.exp (-(42 * sepT g)) ≤ clusterEps g / r₀ / 8 := by
    have e1 : clusterEps g / r₀ / 8 = 1 / (8 * r₀ * sepT g ^ 40) := by
      unfold clusterEps
      field_simp
    rw [e1, Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc 8 * r₀ * sepT g ^ 40 ≤ 2 * Real.exp (8 * sepT g / 10) * sepT g ^ 40 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 2 * sepT g ^ 40 * Real.exp (8 * sepT g / 10) := by ring
      _ ≤ Real.exp (42 * sepT g) := hL42
  have ha42 : Real.exp (-(42 * sepT g)) ≤ a := hκ42.trans ha
  have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos _) ha42
  have hk0 : Real.exp (-(25 * Scales.T g)) ≤ a := by
    refine le_trans (Real.exp_le_exp.2 ?_) ha42
    rw [T_eq_sepT]
    linarith
  have hκD : clusterEps g / r₀ / 8 * ((annRatio g - 1) * r₀) = realrefLam (sepT g) := by
    have : sepT g ≠ 0 := ht0.ne'
    have : r₀ ≠ 0 := hr₀.ne'
    unfold clusterEps annRatio realrefLam
    field_simp
  -- the penalty
  have hPsymm : P.IsSymm := Matrix.IsSymm.ext fun i' j' => by
    simp [hP, vecMulVec_apply, mul_comm]
  have hPsupp : ∀ i' j', P i' j' ≠ 0 → i' ∈ J ∧ j' ∈ J := by
    intro i' j' h
    rw [hP, vecMulVec_apply] at h
    exact ⟨hbv i' (left_ne_zero_of_mul h), hbv j' (right_ne_zero_of_mul h)⟩
  have hPsq : ∑ i', ∑ j', P i' j' ^ 2 ≤ Real.exp (10 * Scales.T g) := by
    have e : ∑ i', ∑ j', P i' j' ^ 2 = (∑ l, bv l ^ 2) * (∑ l, bv l ^ 2) := by
      rw [Finset.sum_mul_sum]
      simp [hP, vecMulVec_apply, mul_pow]
    rw [e, T_eq_sepT]
    have h0 : 0 ≤ ∑ l, bv l ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
    calc (∑ l, bv l ^ 2) * (∑ l, bv l ^ 2) ≤ Real.exp (4 * sepT g) * Real.exp (4 * sepT g) :=
          mul_le_mul hb2 hb2 h0 (Real.exp_pos _).le
      _ = Real.exp (8 * sepT g) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (10 * (1000 * sepT g)) := Real.exp_le_exp.2 (by linarith)
  -- (compare)
  have h1 := hcg n Cs lam ε Z m x hH.local_problem hH.eps_le hH.cores J P a a' hJcard hPsymm
    hPsupp hPsq hk0 haa' ha'
  -- the cross block, and (decouple)
  have hcrossJ : ∑ i' ∈ J, ∑ j' ∈ Jᶜ, besselK0 (a / 2 * dist (x i') (x j')) ^ 2 ≤
      Real.exp (-(realrefLam (sepT g) / 8)) ^ 2 := by
    have hD : ∀ i' ∈ J, ∀ j' ∉ J, (annRatio g - 1) * r₀ ≤ dist (x i') (x j') :=
      fun i' hi' j' hj' => hcfg.dist_compl hi' hj'
    have hD0 : 0 ≤ (annRatio g - 1) * r₀ := mul_nonneg (by linarith) hr₀.le
    have haD : realrefLam (sepT g) ≤ a * ((annRatio g - 1) * r₀) := by
      rw [← hκD]; exact mul_le_mul_of_nonneg_right ha hD0
    have h := cross_sum_le x hcsep hsep J ha0 hD (by linarith)
    refine h.trans ?_
    have hinv : 2 / (a * csep) ≤ 2 * Real.exp (42 * sepT g) / csep := by
      rw [div_le_div_iff₀ (mul_pos ha0 hcsep) hcsep]
      have h1 : 1 ≤ Real.exp (42 * sepT g) * a := by
        have := mul_le_mul_of_nonneg_left ha42 (Real.exp_pos (42 * sepT g)).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      calc 2 * csep = 2 * 1 * csep := by ring
        _ ≤ 2 * (Real.exp (42 * sepT g) * a) * csep := by gcongr
        _ = 2 * Real.exp (42 * sepT g) * (a * csep) := by ring
    have hB : 200 * (2 / (a * csep) + 1) ^ 2 ≤
        200 * (2 * Real.exp (42 * sepT g) / csep + 1) ^ 2 := by
      have h0 : 0 ≤ 2 / (a * csep) := by positivity
      have := pow_le_pow_left₀ (by linarith : 0 ≤ 2 / (a * csep) + 1)
        (by linarith : 2 / (a * csep) + 1 ≤ 2 * Real.exp (42 * sepT g) / csep + 1) 2
      linarith
    have hexpD : Real.exp (-(a * ((annRatio g - 1) * r₀) / 2)) ≤
        Real.exp (-(realrefLam (sepT g) / 2)) := Real.exp_le_exp.2 (by linarith)
    calc (J.card : ℝ) * (200 * (2 / (a * csep) + 1) ^ 2 *
          Real.exp (-(a * ((annRatio g - 1) * r₀) / 2)))
        ≤ Real.exp (5000 * sepT g) * (200 * (2 * Real.exp (42 * sepT g) / csep + 1) ^ 2 *
            Real.exp (-(realrefLam (sepT g) / 2))) := by
          refine mul_le_mul hJcard' ?_ (by positivity) (by positivity)
          exact mul_le_mul hB hexpD (by positivity) (by positivity)
      _ = Real.exp (5000 * sepT g) * (200 * (2 * Real.exp (42 * sepT g) / csep + 1) ^ 2) *
            Real.exp (-(realrefLam (sepT g) / 2)) := by ring
      _ ≤ Real.exp (-(realrefLam (sepT g) / 4)) := hcross
      _ = Real.exp (-(realrefLam (sepT g) / 8)) ^ 2 := by
          rw [sq, ← Real.exp_add]; congr 1; ring
  have hr0 : 0 < r g := by show 0 < 2 * g; linarith
  have hr1 : r g ≤ 1 := by show 2 * g ≤ 1; linarith
  have h2 := hdec (markAt g b Z x) x hsep J P (r g) a a' (Real.exp (-(realrefLam (sepT g) / 8)))
    J.card hPsymm hPsupp hr0 hr1 ha0 haa' ha' (Real.exp_pos _) hε'half (min_le_left _ _) hcrossJ
  have h2' : |dkr (r g) (fun k => posIdx (markMat (markAt g b Z x) x k - P) -
      subIdx (markMat (markAt g b Z x) x k - P) J -
        subIdx (markMat (markAt g b Z x) x k - P) Jᶜ) a a'| ≤ Real.exp (-(sepT g ^ 2)) / 2 := by
    refine h2.trans ?_
    have hlogε : |Real.log (Real.exp (-(realrefLam (sepT g) / 8)))| = realrefLam (sepT g) / 8 := by
      rw [Real.log_exp, abs_neg, abs_of_nonneg (by linarith)]
    have hloga : |Real.log a| ≤ 42 * sepT g := by
      have h1 : Real.log a ≤ 0 := Real.log_nonpos ha0.le (haa'.trans ha')
      have h2 : -(42 * sepT g) ≤ Real.log a := by
        have := Real.log_le_log (Real.exp_pos _) ha42
        rwa [Real.log_exp] at this
      rw [abs_of_nonpos h1]; linarith
    have hinva : 1 / a ^ 2 ≤ Real.exp (84 * sepT g) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : Real.exp (-(42 * sepT g)) ^ 2 ≤ a ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le ha42 2
      have e : Real.exp (84 * sepT g) * Real.exp (-(42 * sepT g)) ^ 2 = 1 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add,
          show 84 * sepT g + (-(42 * sepT g) + -(42 * sepT g)) = 0 by ring, Real.exp_zero]
      calc (1 : ℝ) = Real.exp (84 * sepT g) * Real.exp (-(42 * sepT g)) ^ 2 := e.symm
        _ ≤ Real.exp (84 * sepT g) * a ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    rw [hlogε]
    have hq0 : (0 : ℝ) ≤ J.card := Nat.cast_nonneg _
    have hε0 : 0 < Real.exp (-(realrefLam (sepT g) / 8)) := Real.exp_pos _
    have hΛ0 : 0 ≤ 1 + realrefLam (sepT g) / 8 + |Real.log a| := by
      have := abs_nonneg (Real.log a); linarith
    calc Cd * r g * (J.card : ℝ) * Real.exp (-(realrefLam (sepT g) / 8)) *
          (1 + realrefLam (sepT g) / 8 + |Real.log a|) / a ^ 2
        = Cd * r g * (J.card : ℝ) * Real.exp (-(realrefLam (sepT g) / 8)) *
            (1 + realrefLam (sepT g) / 8 + |Real.log a|) * (1 / a ^ 2) := by ring
      _ ≤ Cd * 1 * Real.exp (5000 * sepT g) * Real.exp (-(realrefLam (sepT g) / 8)) *
            (1 + realrefLam (sepT g) / 8 + 42 * sepT g) * Real.exp (84 * sepT g) := by
          gcongr
      _ = Cd * Real.exp (5000 * sepT g) * Real.exp (-(realrefLam (sepT g) / 8)) *
            (1 + realrefLam (sepT g) / 8 + 42 * sepT g) * Real.exp (84 * sepT g) := by ring
      _ ≤ Real.exp (-(sepT g ^ 2)) / 2 := hdecerr
  -- the two diagonal blocks
  have hHerm : ∀ k, (markMat (markAt g b Z x) x k - P).IsHermitian := fun k =>
    (markMat_isHermitian _ x k).sub (isHermitian_iff_isSymm.2 hPsymm)
  have hcardJ : (J.card : ℝ) ≤ m := by
    have := Finset.card_le_univ J
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hcardJc : (Jᶜ.card : ℝ) ≤ m := by
    have := Finset.card_le_univ Jᶜ
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hmeasJc : Measurable fun k => subIdx (markMat (markAt g b Z x) x k) Jᶜ := by
    simpa using measurable_subIdx_markMat (markAt g b Z x) x (Matrix.isSymm_zero) Jᶜ
  have hint1 : IntegrableOn (fun k => (posIdx (markMat (markAt g b Z x) x k - P) -
      subIdx (markMat (markAt g b Z x) x k) Jᶜ) * (r g * k ^ (r g - 1))) (Ioc a a') := by
    refine integrableOn_dkr (M := 2 * m) ha0
      ((measurable_posIdx_markMat _ x hPsymm).sub hmeasJc) fun k => ?_
    have h1 := posIdx_le_card (hHerm k)
    rw [Fintype.card_fin] at h1
    exact abs_sub_le_two_mul (posIdx_nonneg _) h1 (subIdx_nonneg _ _)
      ((subIdx_le_card (markMat_isHermitian (markAt g b Z x) x k) Jᶜ).trans hcardJc)
  have hint3 : IntegrableOn (fun k => (posIdx (markMat (markAt g b Z x) x k - P) -
      subIdx (markMat (markAt g b Z x) x k - P) J -
        subIdx (markMat (markAt g b Z x) x k - P) Jᶜ) * (r g * k ^ (r g - 1))) (Ioc a a') := by
    refine integrableOn_dkr (M := 3 * m) ha0
      (((measurable_posIdx_markMat _ x hPsymm).sub (measurable_subIdx_markMat _ x hPsymm J)).sub
        (measurable_subIdx_markMat _ x hPsymm Jᶜ)) fun k => ?_
    have h1 := posIdx_le_card (hHerm k)
    rw [Fintype.card_fin] at h1
    exact abs_sub_sub_le_three_mul (posIdx_nonneg _) h1 (subIdx_nonneg _ _)
      ((subIdx_le_card (hHerm k) J).trans hcardJ) (subIdx_nonneg _ _)
      ((subIdx_le_card (hHerm k) Jᶜ).trans hcardJc)
  have hcongr : dkr (r g) (fun k => subIdx (markMat (markAt g b Z x) x k - P) J) a a' =
      dkr (r g) (fun k => (posIdx (markMat (markAt g b Z x) x k - P) -
        subIdx (markMat (markAt g b Z x) x k) Jᶜ) -
        (posIdx (markMat (markAt g b Z x) x k - P) -
          subIdx (markMat (markAt g b Z x) x k - P) J -
            subIdx (markMat (markAt g b Z x) x k - P) Jᶜ)) a a' :=
    dkr_congr fun k _ => by
      rw [subIdx_sub_compl_eq hPsupp]
      generalize posIdx (markMat (markAt g b Z x) x k - P) = A
      generalize subIdx (markMat (markAt g b Z x) x k) Jᶜ = B
      generalize subIdx (markMat (markAt g b Z x) x k - P) J = C
      ring
  rw [hcongr, dkr_sub hint1 hint3]
  refine (abs_sub_sub_le _ _ _).trans ?_
  calc _ ≤ Real.exp (-(c₁ / g)) + Real.exp (-(sepT g ^ 2)) / 2 := add_le_add h1 h2'
    _ ≤ Real.exp (-(sepT g ^ 2)) / 2 + Real.exp (-(sepT g ^ 2)) / 2 := add_le_add hcg' le_rfl
    _ = Real.exp (-(sepT g ^ 2)) := by ring

/-! ### (lost) -/

theorem markMat_comp_val {m : ℕ} (s : Fin m → ℝ) (x : Fin m → Plane) (J : Finset (Fin m))
    (k : ℝ) :
    markMat (fun l : J => s l) (fun l : J => x l) k =
      (markMat s x k).submatrix Subtype.val Subtype.val := by
  ext l l'
  simp only [markMat, Trace.markMatrix, Trace.yukawaMatrix, Matrix.submatrix_apply,
    Matrix.of_apply]
  by_cases h : l = l'
  · subst h; simp
  · have h' : (l : Fin m) ≠ l' := fun e => h (Subtype.ext e)
    simp [h, h']

/-- `2 e^{-T'²} ≤ e^{-F₀/3}` for small `g`. -/
theorem eventually_two_mul_exp_neg_sq_le :
    ∀ᶠ g in 𝓝[>] 0, 2 * Real.exp (-(sepT g ^ 2)) ≤ Real.exp (-(Scales.F₀ g / 3)) := by
  filter_upwards [Selection.eventually_mul_rpow_neg_le (a := 53 / 1000) (a' := 160 / 1000)
      (C := 10 ^ 6) (by norm_num), eventually_le_sepT 2, self_mem_nhdsWithin]
    with g h1 ht (hg : 0 < g)
  have hsq : sepT g ^ 2 = g ^ (-(160 / 1000 : ℝ)) / 10 ^ 6 := by
    have e2 : (g ^ (-(80 / 1000 : ℝ))) ^ 2 = g ^ (-(160 / 1000 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]; norm_num
    rw [← e2]; unfold sepT Scales.T; ring
  have hF : Scales.F₀ g ≤ sepT g ^ 2 := by
    rw [hsq, le_div_iff₀ (by norm_num)]
    unfold Scales.F₀
    linarith
  have h4 : 4 ≤ sepT g ^ 2 := by nlinarith
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc 2 * Real.exp (-(sepT g ^ 2)) ≤ Real.exp 1 * Real.exp (-(sepT g ^ 2)) := by gcongr
    _ = Real.exp (1 + -(sepT g ^ 2)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(Scales.F₀ g / 3)) := Real.exp_le_exp.2 (by linarith)

/-- `K g + 82 g T' ≤ δ` for small `g`. -/
theorem eventually_mul_add_mul_sepT_le (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ g in 𝓝[>] 0, K * g + 82 * (g * sepT g) ≤ δ := by
  have hc : ContinuousAt (fun g : ℝ => K * g + 82 * (g ^ (92 / 100 : ℝ) / 1000)) 0 :=
    (continuousAt_const.mul continuousAt_id).add (continuousAt_const.mul
      ((Real.continuousAt_rpow_const 0 _ (Or.inr (by norm_num))).div_const _))
  have hT : Tendsto (fun g : ℝ => K * g + 82 * (g ^ (92 / 100 : ℝ) / 1000)) (𝓝 0) (𝓝 0) := by
    have h : Tendsto (fun g : ℝ => K * g + 82 * (g ^ (92 / 100 : ℝ) / 1000)) (𝓝 0)
        (𝓝 (K * 0 + 82 * ((0 : ℝ) ^ (92 / 100 : ℝ) / 1000))) := hc.tendsto
    rwa [mul_zero, Real.zero_rpow (by norm_num), zero_div, mul_zero, add_zero] at h
  filter_upwards [(hT.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hδ),
    self_mem_nhdsWithin] with g hg (hg0 : 0 < g)
  have e : g * sepT g = g ^ (92 / 100 : ℝ) / 1000 := by
    have : g ^ (92 / 100 : ℝ) = g * g ^ (-(80 / 1000 : ℝ)) := by
      rw [show (92 / 100 : ℝ) = 1 + -(80 / 1000) by norm_num, Real.rpow_add hg0, Real.rpow_one]
    rw [this]; unfold sepT Scales.T; ring
  rw [e]; exact hg.le

/-- `κ = ε/r₀ ∈ (0, 1]` and `|log κ| ≤ 41 T' + L`: (static) for the pair `i, j` gives
`σ_i ≥ 2 log(c_B/d') - 2`, hence `r₀ ≥ r₋ ≥ c_B √csep / e`. -/
theorem kappa_bounds : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ ν₀ > 0, ∃ L : ℝ, 0 ≤ L ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ C₀ : ℝ, 0 ≤ C₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x → ∀ (i j c : Fin m) (r₀ : ℝ),
          Config g b C₀ Z x i j c r₀ →
            0 < clusterEps g / r₀ ∧ clusterEps g / r₀ ≤ 1 ∧
              |Real.log (clusterEps g / r₀)| ≤ 41 * sepT g + L := by
  intro b csep hb hcsep
  obtain ⟨νp, hνp, hpair⟩ := pair_static b csep hb hcsep
  set L₀ : ℝ := Real.log csep / 2 + Real.log cB - 1 with hL₀
  refine ⟨νp, hνp, |L₀|, abs_nonneg _, fun ν hν hνle C₀ hC₀ => ?_⟩
  filter_upwards [hpair ν hν hνle, eventually_le_sepT 2, eventually_le_sepT (Real.exp |L₀|)]
    with g hpg ht2 hTL
  intro n Cs lam ε Z m x hH i j c r₀ hcfg
  set κ := clusterEps g / r₀ with hκ
  have ht0 : 0 < sepT g := by linarith
  have hsep := hH.cores.sep
  have hd : csep ≤ dist (x i) (x j) := hsep i j (Ne.symm hcfg.ne)
  have hd0 : 0 < dist (x i) (x j) := lt_of_lt_of_le hcsep hd
  have hr₀ : 0 < r₀ := hcfg.r₀_pos hd0
  have hN : 1 ≤ annRatio g := by
    show (1 : ℝ) ≤ sepT g ^ 80
    exact one_le_pow₀ (by linarith)
  have hr₀e : r₀ ≤ Real.exp (8 * sepT g / 10) / 4 :=
    (hcfg.r₀_le_dist hC₀ hN hr₀).trans hcfg.close
  have hpole : ∀ l, 0 < poleAt g b Z x l := fun l => hH.cores.pole_pos l
  have hσj : markAt g b Z x j ≤ 0 := Real.log_nonpos (hpole j).le (hH.cores.pole_le_one j)
  have hcB : 0 < cB := by unfold cB; positivity
  have hclose : dist (x i) (x j) ≤ Real.exp (sepT g) := by
    have h1 := hcfg.close
    have h2 : Real.exp (8 * sepT g / 10) ≤ Real.exp (sepT g) := Real.exp_le_exp.2 (by linarith)
    linarith [Real.exp_pos (8 * sepT g / 10)]
  have hpij := hpg n Cs lam ε Z m x hH i j (Ne.symm hcfg.ne) hclose
  have hσi : 2 * Real.log cB - 2 * Real.log (dist (x i) (x j)) - 2 ≤ markAt g b Z x i := by
    rw [Real.log_div hcB.ne' hd0.ne'] at hpij
    have : Real.exp (-(20 * sepT g)) ≤ 1 := by
      calc Real.exp (-(20 * sepT g)) ≤ Real.exp 0 := Real.exp_le_exp.2 (by linarith)
        _ = 1 := Real.exp_zero
    linarith
  have hlogr₀ : L₀ ≤ Real.log r₀ := by
    have h1 : Real.log (rMinus g b Z x i j) = Real.log (dist (x i) (x j)) +
        (markAt g b Z x i + Real.log (dist (x i) (x j))) / 2 := by
      unfold rMinus deficit
      rw [Real.log_mul hd0.ne' (Real.exp_pos _).ne', Real.log_exp,
        Real.log_mul (hpole i).ne' hd0.ne']
      unfold markAt; ring
    have h2 : Real.log (rMinus g b Z x i j) ≤ Real.log r₀ :=
      Real.log_le_log (mul_pos hd0 (Real.exp_pos _)) hcfg.r₀_ge
    have h3 : Real.log csep ≤ Real.log (dist (x i) (x j)) := Real.log_le_log hcsep hd
    rw [hL₀]; linarith
  -- the momentum `κ`
  have hεpos : 0 < clusterEps g := by unfold clusterEps; positivity
  have hκ0 : 0 < κ := div_pos hεpos hr₀
  have hρ₀ : Real.exp L₀ ≤ r₀ := by
    calc Real.exp L₀ ≤ Real.exp (Real.log r₀) := Real.exp_le_exp.2 hlogr₀
      _ = r₀ := Real.exp_log hr₀
  have hκ1 : κ ≤ 1 := by
    rw [hκ, div_le_one hr₀]
    have h3 : sepT g ≤ sepT g ^ 40 := le_self_pow₀ (by linarith) (by norm_num)
    have h2 : Real.exp (-L₀) ≤ Real.exp |L₀| := Real.exp_le_exp.2 (neg_le_abs L₀)
    have h4 : (sepT g ^ 40)⁻¹ ≤ Real.exp L₀ := by
      rw [inv_le_comm₀ (by positivity) (Real.exp_pos _), ← Real.exp_neg]
      linarith
    exact h4.trans hρ₀
  have hlogκ : |Real.log κ| ≤ 41 * sepT g + |L₀| := by
    have hlogε : Real.log (clusterEps g) = -(40 * Real.log (sepT g)) := by
      unfold clusterEps; rw [Real.log_inv, Real.log_pow]; push_cast; ring
    have hlogk : Real.log κ = Real.log (clusterEps g) - Real.log r₀ :=
      Real.log_div hεpos.ne' hr₀.ne'
    have hlt0 : 0 ≤ Real.log (sepT g) := Real.log_nonneg (by linarith)
    have hlt : Real.log (sepT g) ≤ sepT g :=
      (Real.log_le_sub_one_of_pos ht0).trans (by linarith)
    have hlr : Real.log r₀ ≤ 8 * sepT g / 10 := by
      have h1 : r₀ ≤ Real.exp (8 * sepT g / 10) :=
        hr₀e.trans (by linarith [Real.exp_pos (8 * sepT g / 10)])
      calc Real.log r₀ ≤ Real.log (Real.exp (8 * sepT g / 10)) := Real.log_le_log hr₀ h1
        _ = 8 * sepT g / 10 := Real.log_exp _
    rw [hlogk, hlogε, abs_le]
    constructor
    · linarith [abs_nonneg L₀]
    · linarith [neg_le_abs L₀]
  exact ⟨hκ0, hκ1, hlogκ⟩

/-- **(lost)** (line 896). -/
theorem lost : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ ν₀ > 0, ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
    ∀ C₀ : ℝ, 0 ≤ C₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x → ∀ (i j c : Fin m) (r₀ : ℝ),
          Config g b C₀ Z x i j c r₀ →
            ((sitesNear x (x c) r₀).card : ℝ) * (clusterEps g / r₀) ^ r g -
                dkr (r g) (dropPen g b Z x (sitesNear x (x c) r₀) 0) 0 (clusterEps g / r₀) ≤
              r g * (clusterEps g / r₀) ^ r g *
                  Trace.negTrace
                    (clusterMat g b Z x (sitesNear x (x c) r₀) r₀ (clusterEps g)) +
                2 * Real.exp (-(Scales.F₀ g / 3)) := by
  intro b csep hb hcsep
  obtain ⟨νd, cd, hνd, hcd, hdrop⟩ := drop b csep hb hcsep
  obtain ⟨νr, hνr, hreal⟩ := realref b csep hb hcsep
  obtain ⟨νl, Cl, hνl, -, hloc⟩ := hlocal b csep hb hcsep
  obtain ⟨νk, hνk, Lk, -, hkap⟩ := kappa_bounds b csep hb hcsep
  obtain ⟨Ce, ε₁, hCe, hε₁, hend⟩ := endpoint csep hcsep
  refine ⟨min (min νd νr) (min (min νl νk) (ε₁ / 4)), by positivity,
    fun ν hν hνle C₀ hC₀ => ?_⟩
  have hνd' : ν ≤ νd := hνle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hνr' : ν ≤ νr := hνle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hνl' : ν ≤ νl :=
    hνle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hνk' : ν ≤ νk :=
    hνle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hνε : ν ≤ ε₁ / 4 := hνle.trans ((min_le_right _ _).trans (min_le_right _ _))
  filter_upwards [hdrop ν hν hνd', hreal ν hν hνr' C₀ hC₀, hloc ν hν hνl', hkap ν hν hνk' C₀ hC₀,
    tendsto_sepT.eventually (realref_eventually_atTop csep 1 hcsep one_pos),
    eventually_exp_neg_div_le cd hcd, eventually_two_mul_exp_neg_sq_le,
    eventually_mul_add_mul_sepT_le (2 * (Ce + Lk)) (half_pos hε₁),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
    with g hdg hrg hlg hkg hTg hcg hFg hsmall hg
  obtain ⟨hg0, -⟩ := hg
  obtain ⟨ht2, hpack, -, -, -, -, -⟩ := hTg
  intro n Cs lam ε Z m x hH i j c r₀ hcfg
  set J := sitesNear x (x c) r₀ with hJ
  set κ := clusterEps g / r₀ with hκ
  have ht0 : 0 < sepT g := by linarith
  have hsep := hH.cores.sep
  have hZ : Admissible g Z := hH.local_problem.admissible
  -- the geometry of the configuration
  have hd : csep ≤ dist (x i) (x j) := hsep i j (Ne.symm hcfg.ne)
  have hd0 : 0 < dist (x i) (x j) := lt_of_lt_of_le hcsep hd
  have hr₀ : 0 < r₀ := hcfg.r₀_pos hd0
  have hN : 1 ≤ annRatio g := by
    show (1 : ℝ) ≤ sepT g ^ 80
    exact one_le_pow₀ (by linarith)
  have hr₀e : r₀ ≤ Real.exp (8 * sepT g / 10) / 4 :=
    (hcfg.r₀_le_dist hC₀ hN hr₀).trans hcfg.close
  have hJc : ∀ l ∈ J, dist (x l) (x c) ≤ r₀ := fun l hl => (Finset.mem_filter.1 hl).2
  have hJcard' : (J.card : ℝ) ≤ Real.exp (5000 * sepT g) := by
    have h := Selection.card_le_of_separated J x (x c) hcsep hJc
      (fun l _ l' _ hll' => hsep l l' hll')
    have h2 : 2 * r₀ / csep ≤ Real.exp (8 * sepT g / 10) / (2 * csep) := by
      rw [div_le_div_iff₀ hcsep (by positivity)]
      calc 2 * r₀ * (2 * csep) = (4 * r₀) * csep := by ring
        _ ≤ Real.exp (8 * sepT g / 10) * csep :=
          mul_le_mul_of_nonneg_right (by linarith) hcsep.le
    have h0 : 0 ≤ 2 * r₀ / csep := by positivity
    calc (J.card : ℝ) ≤ (2 * r₀ / csep + 1) ^ 2 := h
      _ ≤ (Real.exp (8 * sepT g / 10) / (2 * csep) + 1) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
      _ ≤ Real.exp (5000 * sepT g) := hpack
  have hJcard : (J.card : ℝ) ≤ Real.exp (5 * Scales.T g) := by
    rw [T_eq_sepT]
    refine hJcard'.trans (le_of_eq ?_)
    congr 1; ring
  obtain ⟨hκ0, hκ1, hlogκ⟩ : 0 < κ ∧ κ ≤ 1 ∧ |Real.log κ| ≤ 41 * sepT g + Lk :=
    hkg n Cs lam ε Z m x hH i j c r₀ hcfg
  have hpole : ∀ l, 0 < poleAt g b Z x l := fun l => hH.cores.pole_pos l
  -- (drop), split at `κ`
  have hD := hdg n Cs lam ε Z m x hH.local_problem hH.eps_le hH.cores J hJcard
  rw [dkr_split hκ0.le hκ1
    (integrableOn_dkr_dropPen_zero (b := b) (x := x) (J := J) hg0 hZ le_rfl)
    (integrableOn_dkr_dropPen_zero (b := b) (x := x) (J := J) hg0 hZ hκ0.le)] at hD
  -- (extra)
  have hJnear2 : ∀ l ∈ J, dist (x l) (x c) ≤ Real.exp (2 * Scales.T g) := by
    intro l hl
    refine (hJc l hl).trans (hr₀e.trans ?_)
    rw [T_eq_sepT]
    have h1 : Real.exp (8 * sepT g / 10) ≤ Real.exp (2 * (1000 * sepT g)) :=
      Real.exp_le_exp.2 (by linarith)
    linarith [Real.exp_pos (8 * sepT g / 10)]
  have hE : ∑ l ∈ J, poleAt g b Z x l ^ r g + extraErr g b Z x J ≤
      Cs Z - Cs (Z - ∑ l ∈ J, coreAt g b Z x l) := hH.extra J (x c) hJnear2
  -- (hlocal)
  have hJsub : J ⊆ sitesNear x (x c) (Real.exp (8 * Scales.T g / 10000)) := by
    intro l hl
    simp only [sitesNear, Finset.mem_filter, Finset.mem_univ, true_and]
    refine (hJc l hl).trans (hr₀e.trans ?_)
    rw [T_eq_sepT, show 8 * (1000 * sepT g) / 10000 = 8 * sepT g / 10 by ring]
    linarith [Real.exp_pos (8 * sepT g / 10)]
  have hEJ := (hlg n Cs lam ε Z m x hH c).2 J hJsub
  -- `realref` with `b = 0` on `(κ, 1]`
  have hR := hrg n Cs lam ε Z m x hH i j c r₀ hcfg 0 (fun l hl => (hl rfl).elim)
    (by rw [Finset.sum_eq_zero (fun l _ => by simp)]; positivity) κ 1
    (div_le_self hκ0.le (by norm_num)) hκ1 le_rfl
  have hvv : vecMulVec (0 : Fin m → ℝ) (0 : Fin m → ℝ) = 0 := by
    ext l l'; simp [vecMulVec_apply]
  rw [hvv] at hR
  simp only [sub_zero] at hR
  have hR' : dkr (r g) (dropPen g b Z x J 0) κ 1 -
      dkr (r g) (fun k => subIdx (markMat (markAt g b Z x) x k) J) κ 1 ≤
        Real.exp (-(sepT g ^ 2)) := (abs_le.1 hR).2
  -- (endpoint) at `κ` for the sites of `J`
  have hS : ∀ l : J, |markAt g b Z x l| ≤ ν / g := fun l => by
    rw [le_div_iff₀ hg0, mul_comm]
    exact hH.cores.log_pole l
  have hcond : r g * (Ce + ν / g + |Real.log κ|) ≤ ε₁ := by
    have e : r g * (Ce + ν / g + |Real.log κ|) =
        2 * Ce * g + 2 * ν + 2 * g * |Real.log κ| := by
      show 2 * g * (Ce + ν / g + |Real.log κ|) = _
      field_simp
    rw [e]
    have h1 : 2 * g * |Real.log κ| ≤ 2 * g * (41 * sepT g + Lk) :=
      mul_le_mul_of_nonneg_left hlogκ (by linarith)
    have h2 : 2 * (Ce + Lk) * g + 82 * (g * sepT g) ≤ ε₁ / 2 := hsmall
    have e2 : 2 * g * (41 * sepT g + Lk) = 82 * (g * sepT g) + 2 * Lk * g := by ring
    linarith
  have hEnd := hend (fun l : J => markAt g b Z x l) (fun l : J => x l) (ν / g) κ (r g)
    (fun l l' hll' => hsep l l' (fun h => hll' (Subtype.ext h))) hS hκ0 hκ1
    (by show (0 : ℝ) < 2 * g; linarith) hcond
  have hsum : ∑ l : J, Real.exp (r g * markAt g b Z x l) = ∑ l ∈ J, poleAt g b Z x l ^ r g := by
    rw [Finset.sum_coe_sort J (fun l => Real.exp (r g * markAt g b Z x l))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Real.rpow_def_of_pos (hpole l), mul_comm]
    rfl
  rw [Fintype.card_coe, hsum] at hEnd
  simp only [markMat_comp_val] at hEnd
  have hEnd' : (J.card : ℝ) * κ ^ r g +
      dkr (r g) (fun k => subIdx (markMat (markAt g b Z x) x k) J) κ 1 ≤
      ∑ l ∈ J, poleAt g b Z x l ^ r g +
        r g * κ ^ r g * Trace.negTrace (clusterMat g b Z x J r₀ (clusterEps g)) := hEnd
  -- the bookkeeping
  have hFg' : Real.exp (-(cd / g)) + Real.exp (-(sepT g ^ 2)) ≤
      Real.exp (-(Scales.F₀ g / 3)) := by
    have := Real.exp_pos (-(sepT g ^ 2))
    linarith
  clear_value J κ
  generalize dkr (r g) (dropPen g b Z x J 0) 0 κ = D1 at hD ⊢
  generalize dkr (r g) (dropPen g b Z x J 0) κ 1 = D2 at hD hR'
  generalize dkr (r g) (fun k => subIdx (markMat (markAt g b Z x) x k) J) κ 1 = S2 at hR' hEnd'
  generalize Cs Z - Cs (Z - ∑ l ∈ J, coreAt g b Z x l) = X at hE hD
  generalize ∑ l ∈ J, poleAt g b Z x l ^ r g = Sp at hE hEnd'
  generalize extraErr g b Z x J = E at hE hEJ
  generalize r g * κ ^ r g * Trace.negTrace (clusterMat g b Z x J r₀ (clusterEps g)) = W
    at hEnd' ⊢
  generalize (J.card : ℝ) * κ ^ r g = A at hEnd' ⊢
  generalize Real.exp (-(Scales.F₀ g / 3)) = eF at hFg' hEJ ⊢
  linarith

/-! ### `M_J(κ/2) ≥ 0` -/

/-- `k ↦ vᵀ M(k) v` is antitone: `-d/dθ M(e^θ)` is the Gram matrix `[P(e^θ |x_a - x_b|)]` of
translates (`besselPInt_posDef`). -/
theorem quad_markMat_anti {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) {x : ι → Plane}
    (hx : Function.Injective x) (v : ι → ℝ) {k k' : ℝ} (hk : 0 < k) (hkk : k ≤ k') :
    v ⬝ᵥ (markMat s x k' *ᵥ v) ≤ v ⬝ᵥ (markMat s x k *ᵥ v) := by
  have hquad : ∀ A : Matrix ι ι ℝ, v ⬝ᵥ (A *ᵥ v) = ∑ a, ∑ b, v a * A a b * v b := fun A => by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hG : ∀ θ : ℝ, 0 ≤ v ⬝ᵥ ((Matrix.of fun a b =>
      LTFixedRank.besselPInt (Real.exp θ * ‖x a - x b‖)) *ᵥ v) := by
    intro θ
    set e := (Fintype.equivFin ι).symm
    have hy : Function.Injective fun i => x (e i) := hx.comp e.injective
    have h1 := (LTFixedRank.besselPInt_posDef hy (Real.exp_pos θ)).posSemidef.submatrix e.symm
    have h2 : (Matrix.of fun i j => LTFixedRank.besselPInt
        (Real.exp θ * ‖x (e i) - x (e j)‖)).submatrix e.symm e.symm =
        Matrix.of fun a b => LTFixedRank.besselPInt (Real.exp θ * ‖x a - x b‖) := by
      ext a b; simp
    rw [h2] at h1
    have h3 := h1.dotProduct_mulVec_nonneg v
    rwa [star_trivial] at h3
  have hentry : ∀ a b θ, HasDerivAt (fun θ => Trace.markMatrix s x θ a b)
      (-LTFixedRank.besselPInt (Real.exp θ * ‖x a - x b‖)) θ := by
    intro a b θ
    by_cases hab : a = b
    · subst hab
      have e : (fun θ => Trace.markMatrix s x θ a a) = fun θ => s a - θ := by
        funext θ; simp [Trace.markMatrix, Trace.yukawaMatrix]
      rw [e, sub_self, norm_zero, mul_zero, LTFixedRank.besselPInt_zero]
      simpa using (hasDerivAt_id θ).const_sub (s a)
    · have e : (fun θ => Trace.markMatrix s x θ a b) =
          fun θ => besselK0 (Real.exp θ * ‖x a - x b‖) := by
        funext θ; simp [Trace.markMatrix, Trace.yukawaMatrix, hab]
      rw [e]
      have hD : 0 < ‖x a - x b‖ := norm_pos_iff.2 (sub_ne_zero.2 (hx.ne hab))
      have hz : 0 < Real.exp θ * ‖x a - x b‖ := mul_pos (Real.exp_pos θ) hD
      have h1 : HasDerivAt (fun θ => Real.exp θ * ‖x a - x b‖) (Real.exp θ * ‖x a - x b‖) θ :=
        (Real.hasDerivAt_exp θ).mul_const _
      have h2 := (LTFixedRank.hasDerivAt_besselK0_P hz).comp θ h1
      rw [← LTFixedRank.besselP_eq_integral hz]
      exact h2.congr_deriv (by field_simp)
  set φ : ℝ → ℝ := fun θ => ∑ a, ∑ b, v a * Trace.markMatrix s x θ a b * v b with hφ
  have hφd : ∀ θ, HasDerivAt φ (-(v ⬝ᵥ ((Matrix.of fun a b =>
      LTFixedRank.besselPInt (Real.exp θ * ‖x a - x b‖)) *ᵥ v))) θ := fun θ => by
    have := HasDerivAt.fun_sum (u := Finset.univ) fun a _ => HasDerivAt.fun_sum
      (u := Finset.univ) fun b _ => ((hentry a b θ).const_mul (v a)).mul_const (v b)
    convert this using 1
    rw [hquad]
    simp only [Matrix.of_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hanti : Antitone φ := antitone_of_deriv_nonpos (fun θ => (hφd θ).differentiableAt)
    fun θ => by rw [(hφd θ).deriv]; linarith [hG θ]
  have h := hanti (Real.log_le_log hk hkk)
  show v ⬝ᵥ (Trace.markMatrix s x (Real.log k') *ᵥ v) ≤
    v ⬝ᵥ (Trace.markMatrix s x (Real.log k) *ᵥ v)
  rw [hquad, hquad]
  exact h

/-- A negative direction leaves at most `card - 1` positive eigenvalues. -/
theorem posIdx_le_card_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℝ}
    (hX : X.IsHermitian) {v : ι → ℝ} (hv : v ⬝ᵥ (X *ᵥ v) < 0) :
    posIdx X ≤ (Fintype.card ι : ℝ) - 1 := by
  unfold posIdx
  rw [Trace.posIndex_eq_card hX, ENat.toNat_natCast]
  obtain ⟨i, hi⟩ : ∃ i, ¬ 0 < hX.eigenvalues i := by
    by_contra h
    push Not at h
    have hpsd : X.PosSemidef := hX.posSemidef_iff_eigenvalues_nonneg.2 fun i => (h i).le
    have h1 := hpsd.dotProduct_mulVec_nonneg v
    rw [star_trivial] at h1
    linarith
  have hlt : (Finset.univ.filter fun i => 0 < hX.eigenvalues i).card < Fintype.card ι := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, Finset.mem_univ _, hi⟩)
  have h2 : ((Finset.univ.filter fun i => 0 < hX.eigenvalues i).card : ℝ) + 1 ≤
      Fintype.card ι := by exact_mod_cast hlt
  linarith

/-- `10 e^{-F₀/3} < g` for small `g`. -/
theorem eventually_ten_mul_exp_neg_F₀_lt :
    ∀ᶠ g in 𝓝[>] 0, 10 * Real.exp (-(Scales.F₀ g / 3)) < g := by
  filter_upwards [Selection.eventually_exp_neg_le (a := 53 / 1000) (c := 1 / 3) (C := 1 / 20)
      (N := 2) (by norm_num) (by norm_num) (by norm_num),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with g h hg
  obtain ⟨hg0, hg1⟩ := hg
  have e : -(Scales.F₀ g / 3) = -(1 / 3 * g ^ (-(53 / 1000 : ℝ))) := by unfold Scales.F₀; ring
  rw [e]
  rw [Real.rpow_two] at h
  nlinarith [mul_lt_mul_of_pos_left hg1 hg0]

/-- `B = M_J(κ/2) ≥ 0` (line 899): a negative direction would cost `≳ g` in (lost). -/
theorem kappa_psd : ∀ b csep : ℝ, 0 < b → 0 < csep → ∀ C : ℝ, ∃ ν₀ > 0,
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ C₀ : ℝ, 0 ≤ C₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x → ∀ (i j c : Fin m) (r₀ : ℝ),
          Config g b C₀ Z x i j c r₀ → ClusterBounds g b C Z x i j c r₀ →
            (clusterMat g b Z x (sitesNear x (x c) r₀) r₀ (clusterEps g / 2)).PosSemidef := by
  intro b csep hb hcsep C
  obtain ⟨νL, hνL, hlost⟩ := lost b csep hb hcsep
  obtain ⟨νr, hνr, hreal⟩ := realref b csep hb hcsep
  obtain ⟨νk, hνk, Lk, -, hkap⟩ := kappa_bounds b csep hb hcsep
  refine ⟨min (min νL νr) νk, by positivity, fun ν hν hνle C₀ hC₀ => ?_⟩
  have hνL' : ν ≤ νL := hνle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hνr' : ν ≤ νr := hνle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hνk' : ν ≤ νk := hνle.trans (min_le_right _ _)
  filter_upwards [hlost ν hν hνL' C₀ hC₀, hreal ν hν hνr' C₀ hC₀, hkap ν hν hνk' C₀ hC₀,
    eventually_two_mul_exp_neg_sq_le, eventually_ten_mul_exp_neg_F₀_lt,
    eventually_mul_add_mul_sepT_le (2 * Lk) (Real.log_pos one_lt_two),
    eventually_le_sepT (24 * |C| + 1), eventually_le_sepT 1,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
    with g hlg hrg hkg hFg hF10 hsm hTC hT1 hg
  obtain ⟨hg0, hg1⟩ := hg
  intro n Cs lam ε Z m x hH i j c r₀ hcfg hCB
  set J := sitesNear x (x c) r₀ with hJ
  set κ := clusterEps g / r₀ with hκ
  obtain ⟨hκ0, hκ1, hlogκ⟩ : 0 < κ ∧ κ ≤ 1 ∧ |Real.log κ| ≤ 41 * sepT g + Lk :=
    hkg n Cs lam ε Z m x hH i j c r₀ hcfg
  have hsep := hH.cores.sep
  have hZ : Admissible g Z := hH.local_problem.admissible
  have hr : 0 < r g := show (0 : ℝ) < 2 * g by linarith
  have hr1 : r g ≤ 1 := show 2 * g ≤ 1 by linarith
  have hκ2 : 0 < κ / 2 := by positivity
  have hεpos : 0 < clusterEps g := by unfold clusterEps; positivity
  -- a negative direction of `B`
  by_contra hB
  have hBh : (clusterMat g b Z x J r₀ (clusterEps g / 2)).IsHermitian :=
    (markMat_isHermitian _ _ _).submatrix _
  obtain ⟨v, hv⟩ : ∃ v : J → ℝ, v ⬝ᵥ (clusterMat g b Z x J r₀ (clusterEps g / 2) *ᵥ v) < 0 := by
    by_contra h
    push Not at h
    exact hB (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hBh fun w => by
      rw [star_trivial]; exact h w)
  have hxJ : Function.Injective fun l : J => x l := fun l l' h => by
    by_contra hne
    have h1 := hsep l l' (fun e => hne (Subtype.ext e))
    have h' : x l = x l' := h
    rw [h', dist_self] at h1
    linarith
  have hBeq : clusterMat g b Z x J r₀ (clusterEps g / 2) =
      markMat (fun l : J => markAt g b Z x l) (fun l : J => x l) (κ / 2) := by
    have e : clusterEps g / 2 / r₀ = κ / 2 := by rw [hκ]; ring
    rw [markMat_comp_val (markAt g b Z x) x J]
    unfold clusterMat
    rw [e]
  rw [hBeq] at hv
  -- so `n₊(M_J(k)) ≤ |J| - 1` on `[κ/2, κ]`
  have hneg : ∀ k ∈ Ioc (κ / 2) κ,
      subIdx (markMat (markAt g b Z x) x k) J ≤ (fun _ => (J.card : ℝ) - 1) k := by
    intro k hk
    have hq := lt_of_le_of_lt (quad_markMat_anti _ hxJ v hκ2 hk.1.le) hv
    have h1 := posIdx_le_card_sub_one (markMat_isHermitian _ _ _) hq
    rw [markMat_comp_val (markAt g b Z x) x J, Fintype.card_coe] at h1
    exact h1
  -- the integrals
  have hconst : ∀ c' a a' : ℝ,
      IntegrableOn (fun k => (fun _ : ℝ => c') k * (r g * k ^ (r g - 1))) (Ioc a a') :=
    fun c' a a' => integrableOn_dkr_of_bound (M := |c'|) hr aestronglyMeasurable_const
      (fun _ _ => le_rfl)
  have hL : (J.card : ℝ) * κ ^ r g - dkr (r g) (dropPen g b Z x J 0) 0 κ ≤
      r g * κ ^ r g * Trace.negTrace (clusterMat g b Z x J r₀ (clusterEps g)) +
        2 * Real.exp (-(Scales.F₀ g / 3)) := hlg n Cs lam ε Z m x hH i j c r₀ hcfg
  rw [dkr_split hκ2.le (by linarith : κ / 2 ≤ κ)
    (integrableOn_dkr_dropPen_zero (b := b) (x := x) (J := J) hg0 hZ le_rfl)
    (integrableOn_dkr_dropPen_zero (b := b) (x := x) (J := J) hg0 hZ hκ2.le)] at hL
  have hD1 : dkr (r g) (dropPen g b Z x J 0) 0 (κ / 2) ≤ (J.card : ℝ) * (κ / 2) ^ r g := by
    have h := dkr_mono hr le_rfl
      (integrableOn_dkr_dropPen_zero (b := b) (x := x) (J := J) hg0 hZ le_rfl)
      (hconst (J.card : ℝ) 0 (κ / 2)) (fun k hk => dropPen_zero_le_card hg0 hZ hk.1)
    rwa [dkr_const hr hκ2.le (J.card : ℝ), Real.zero_rpow hr.ne', sub_zero] at h
  have hSmeas : Measurable fun k => subIdx (markMat (markAt g b Z x) x k) J := by
    have h := measurable_subIdx_markMat (markAt g b Z x) x Matrix.isSymm_zero J
    simpa only [sub_zero] using h
  have hSint : IntegrableOn (fun k => subIdx (markMat (markAt g b Z x) x k) J *
      (r g * k ^ (r g - 1))) (Ioc (κ / 2) κ) :=
    integrableOn_dkr (M := J.card) hκ2 hSmeas fun k => by
      rw [abs_of_nonneg (subIdx_nonneg _ _)]
      exact subIdx_le_card (markMat_isHermitian _ _ _) J
  have hS : dkr (r g) (fun k => subIdx (markMat (markAt g b Z x) x k) J) (κ / 2) κ ≤
      ((J.card : ℝ) - 1) * (κ ^ r g - (κ / 2) ^ r g) := by
    have h := dkr_mono hr hκ2.le hSint (hconst ((J.card : ℝ) - 1) (κ / 2) κ) hneg
    rwa [dkr_const hr (show κ / 2 ≤ κ by linarith) ((J.card : ℝ) - 1)] at h
  -- `realref` with `b = 0` on `(κ/2, κ]`
  have hR := hrg n Cs lam ε Z m x hH i j c r₀ hcfg 0 (fun l hl => (hl rfl).elim)
    (by rw [Finset.sum_eq_zero (fun l _ => by simp)]; positivity) (κ / 2) κ
    (by show κ / 8 ≤ κ / 2; linarith) (by linarith) hκ1
  have hvv : vecMulVec (0 : Fin m → ℝ) (0 : Fin m → ℝ) = 0 := by
    ext l l'; simp [vecMulVec_apply]
  rw [hvv] at hR
  simp only [sub_zero] at hR
  have hR' : dkr (r g) (dropPen g b Z x J 0) (κ / 2) κ ≤
      dkr (r g) (fun k => subIdx (markMat (markAt g b Z x) x k) J) (κ / 2) κ +
        Real.exp (-(sepT g ^ 2)) := by
    have h : dkr (r g) (dropPen g b Z x J 0) (κ / 2) κ -
        dkr (r g) (fun k => subIdx (markMat (markAt g b Z x) x k) J) (κ / 2) κ ≤
          Real.exp (-(sepT g ^ 2)) := (abs_le.1 hR).2
    linarith
  -- `κ^r ∈ [1/2, 1]`, `1 - 2^{-r} ≥ r log 2 / 2`, and `tr(B_ε)₋ ≤ C ε`
  have hκr1 : κ ^ r g ≤ 1 := Real.rpow_le_one hκ0.le hκ1 hr.le
  have hκr : 1 / 2 ≤ κ ^ r g := by
    rw [Real.rpow_def_of_pos hκ0]
    have h1 : -(41 * sepT g + Lk) ≤ Real.log κ := by
      have := neg_abs_le (Real.log κ); linarith
    have h2 : -(41 * sepT g + Lk) * r g ≤ Real.log κ * r g := mul_le_mul_of_nonneg_right h1 hr.le
    have h3 : -(Real.log 2) ≤ Real.log κ * r g := by
      have e : -(41 * sepT g + Lk) * r g = -(2 * Lk * g + 82 * (g * sepT g)) := by
        show -(41 * sepT g + Lk) * (2 * g) = _; ring
      linarith
    calc (1 : ℝ) / 2 = Real.exp (-(Real.log 2)) := by
          rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
      _ ≤ Real.exp (Real.log κ * r g) := Real.exp_le_exp.2 h3
  have hq1 : 1 + r g * Real.log 2 ≤ (2 : ℝ) ^ r g := by
    rw [Real.rpow_def_of_pos two_pos]
    linarith [Real.add_one_le_exp (Real.log 2 * r g)]
  have hq2 : (2 : ℝ) ^ r g ≤ 2 := by
    calc (2 : ℝ) ^ r g ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hr1
      _ = 2 := Real.rpow_one 2
  have hLHS : κ ^ r g * (r g * Real.log 2) / 2 ≤ κ ^ r g - (κ / 2) ^ r g := by
    rw [Real.div_rpow hκ0.le (by norm_num : (0 : ℝ) ≤ 2)]
    have hK0 : 0 ≤ κ ^ r g := Real.rpow_nonneg hκ0.le _
    have hq0 : 0 < (2 : ℝ) ^ r g := Real.rpow_pos_of_pos two_pos _
    generalize κ ^ r g = K at hK0 ⊢
    generalize (2 : ℝ) ^ r g = q at hq0 hq1 hq2 ⊢
    have e : K * (q - 1) / q = K - K / q := by
      rw [mul_sub, mul_one, sub_div, mul_div_assoc, div_self hq0.ne', mul_one]
    rw [← e]
    calc K * (r g * Real.log 2) / 2 ≤ K * (q - 1) / 2 := by
          gcongr; linarith
      _ ≤ K * (q - 1) / q :=
          div_le_div_of_nonneg_left (mul_nonneg hK0 (by
            linarith [mul_nonneg hr.le (Real.log_nonneg one_le_two)])) hq0 hq2
  have hA : g * Real.log 2 / 2 ≤ κ ^ r g * (r g * Real.log 2) / 2 := by
    have h0 : 0 ≤ g * Real.log 2 := mul_nonneg hg0.le (Real.log_nonneg one_le_two)
    have h1 := mul_le_mul_of_nonneg_right hκr h0
    show g * Real.log 2 / 2 ≤ κ ^ r g * (2 * g * Real.log 2) / 2
    linarith
  have hNT : Trace.negTrace (clusterMat g b Z x J r₀ (clusterEps g)) ≤ C * clusterEps g :=
    hCB.negTrace_le
  have hCε : |C| * clusterEps g ≤ 1 / 24 := by
    have h1 : sepT g ≤ sepT g ^ 40 := le_self_pow₀ hT1 (by norm_num)
    have h2 : 0 < sepT g ^ 40 := by positivity
    unfold clusterEps
    rw [← div_eq_mul_inv, div_le_iff₀ h2]
    linarith [abs_nonneg C]
  have hB : r g * κ ^ r g * Trace.negTrace (clusterMat g b Z x J r₀ (clusterEps g)) ≤
      g / 12 := by
    have hr0 : 0 ≤ r g * κ ^ r g := mul_nonneg hr.le (Real.rpow_nonneg hκ0.le _)
    calc r g * κ ^ r g * Trace.negTrace (clusterMat g b Z x J r₀ (clusterEps g))
        ≤ r g * κ ^ r g * (|C| * clusterEps g) := mul_le_mul_of_nonneg_left
          (hNT.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hεpos.le)) hr0
      _ ≤ r g * 1 * (1 / 24) := mul_le_mul (mul_le_mul_of_nonneg_left hκr1 hr.le) hCε
          (mul_nonneg (abs_nonneg C) hεpos.le) (by linarith)
      _ = g / 12 := by show 2 * g * 1 * (1 / 24) = g / 12; ring
  have hlog2 : (2 : ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  -- the bookkeeping
  have hmain : κ ^ r g - (κ / 2) ^ r g ≤
      r g * κ ^ r g * Trace.negTrace (clusterMat g b Z x J r₀ (clusterEps g)) +
        2 * Real.exp (-(Scales.F₀ g / 3)) + Real.exp (-(sepT g ^ 2)) := by
    have e : (J.card : ℝ) * κ ^ r g - ((J.card : ℝ) * (κ / 2) ^ r g +
        ((J.card : ℝ) - 1) * (κ ^ r g - (κ / 2) ^ r g)) = κ ^ r g - (κ / 2) ^ r g := by ring
    clear_value J κ
    generalize dkr (r g) (dropPen g b Z x J 0) 0 (κ / 2) = D1 at hL hD1
    generalize dkr (r g) (dropPen g b Z x J 0) (κ / 2) κ = D2 at hL hR'
    generalize dkr (r g) (fun k => subIdx (markMat (markAt g b Z x) x k) J) (κ / 2) κ = S
      at hR' hS
    generalize r g * κ ^ r g * Trace.negTrace (clusterMat g b Z x J r₀ (clusterEps g)) = W
      at hL ⊢
    linarith
  clear_value J κ
  generalize r g * κ ^ r g * Trace.negTrace (clusterMat g b Z x J r₀ (clusterEps g)) = W
    at hmain hB
  generalize Real.exp (-(Scales.F₀ g / 3)) = eF at hmain hFg hF10
  generalize Real.exp (-(sepT g ^ 2)) = et at hmain hFg
  linarith [mul_lt_mul_of_pos_left hlog2 hg0]

end LTSmallExp.Local
