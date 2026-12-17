import LTSmallExp.Comparison.Reduction.BandOffsumPCompact
import LTSmallExp.Comparison.Reduction.BandOffsumPCompactSumTools
import LTSmallExp.Comparison.TraceExp.ElimOnesideFar

/-!
# Section 10: (offsum), the slow receivers of a compact configuration: the sum over the bands

(Paper, lines 1737–1775, 1712.) The band term of `PᵀP` of the band `n` is at most
`3 Σ_{i active} Σ_{j slow} 4π² C'² ∫ μ_j L(e^{−d}κ|y − x_i|)²`. A site is active in at most five
bands, there `κ^r ≤ 2t_i^r`, and for `j` slow `e^{−d}κ ≥ q_ij = max(e^{−3d}t_i, e^d t_j)`; so the
sum over the bands is at most `30 · 4π² C'² Σ_j ∫ μ_j Γ_j`, `Γ_j = OffsumP.recvWeight`. The pair
claim bounds `Γ_j` by `e^{−dA/16}` times the share of `G` of the receiver `j`, and the shares sum
to at most `G` (an ordered pair `t_j < t_i` is counted once in the half of the symmetric sum).
Finally `30 · 4π² C'² e^{−dA/16} ≤ e^{−dK/32}` for small `g`, since `dA = g^{−0.021}` and `K ≤ A`
(`OffsumP.CompactSmall`).
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank.Exps (r)

/-- A momentum is active in at most five bands. -/
theorem card_bands_le_of_pos {g : ℝ} (hd : 0 < Scales.d₀' g) {t : ℝ} (ht : 0 < t) :
    ∑' n : ℤ, (if |Real.log (t / bandMom g n)| ≤ 2 * Scales.d₀' g then (1 : ℝ≥0∞) else 0) ≤
      5 := by
  classical
  set x := Real.log t / Scales.d₀' g with hx
  set S : Finset ℤ := Finset.Icc (⌈x⌉ - 2) (⌈x⌉ + 2) with hS
  have hsupp : ∀ n ∉ S,
      (if |Real.log (t / bandMom g n)| ≤ 2 * Scales.d₀' g then (1 : ℝ≥0∞) else 0) = 0 := by
    intro n hn
    by_contra hne
    have hact : |Real.log (t / bandMom g n)| ≤ 2 * Scales.d₀' g := by
      by_contra h'
      simp only [h', ite_false, not_true_eq_false] at hne
    apply hn
    have h1 : |Real.log (t / Real.exp (Scales.d₀' g * n))| ≤ 2 * Scales.d₀' g := hact
    rw [Real.log_div ht.ne' (Real.exp_pos _).ne', Real.log_exp, abs_le] at h1
    have h2 : x ≤ n + 2 := by
      rw [hx, div_le_iff₀ hd]
      linear_combination h1.2
    have h3 : (n : ℝ) - 2 ≤ x := by
      rw [hx, le_div_iff₀ hd]
      linear_combination h1.1
    rw [hS, Finset.mem_Icc]
    constructor
    · have : ⌈x⌉ ≤ n + 2 := Int.ceil_le.2 (by push_cast; linarith)
      omega
    · have h4 : ((n - 2 : ℤ) : ℝ) ≤ ⌈x⌉ := by push_cast; linarith [Int.le_ceil x]
      have : n - 2 ≤ ⌈x⌉ := by exact_mod_cast h4
      omega
  rw [tsum_eq_sum hsupp]
  calc ∑ n ∈ S, (if |Real.log (t / bandMom g n)| ≤ 2 * Scales.d₀' g then (1 : ℝ≥0∞) else 0)
      ≤ ∑ _n ∈ S, (1 : ℝ≥0∞) := Finset.sum_le_sum fun n _ => by split_ifs <;> simp
    _ = S.card := by simp
    _ = 5 := by
        rw [hS, Int.card_Icc]
        have : ⌈x⌉ + 2 + 1 - (⌈x⌉ - 2) = 5 := by ring
        rw [this]
        rfl

theorem Lfun_le_one' {v : ℝ} (hv : 0 ≤ v) : Lfun v ≤ 1 :=
  div_le_one_of_le₀ ((Real.exp_le_one_iff.2 (by linarith)).trans
    (Real.one_le_sqrt.2 (by linarith))) (Real.sqrt_nonneg _)

namespace CompactConfig

variable {ι : Type*} [Fintype ι] (cc : CompactConfig ι) {g β ν : ℝ}

/-- **Band multiplicity, compact case.** If `f_{n,i} ≤ F_i` whenever `i` is active in the band
`n`, then `Σ_n Σ_{i active in n} f_{n,i} ≤ 5 Σ_i F_i`. -/
theorem tsum_active_le' (hh : cc.Hyp g β ν) (hd : 0 < Scales.d₀' g) (f : ℤ → ι → ℝ≥0∞)
    (F : ι → ℝ≥0∞) (hf : ∀ n i, i ∈ (cc.bandSites g n).active → f n i ≤ F i) :
    ∑' n : ℤ, ∑ i ∈ (cc.bandSites g n).active, f n i ≤ 5 * ∑ i, F i := by
  classical
  have e : ∀ n : ℤ, ∑ i ∈ (cc.bandSites g n).active, f n i =
      ∑ i, (if |Real.log (cc.t i / bandMom g n)| ≤ 2 * Scales.d₀' g then f n i else 0) :=
    fun n => by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp [cc.mem_bandSites_active]
  simp_rw [e]
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc ∑' n : ℤ, (if |Real.log (cc.t i / bandMom g n)| ≤ 2 * Scales.d₀' g then f n i else 0)
      ≤ ∑' n : ℤ, (if |Real.log (cc.t i / bandMom g n)| ≤ 2 * Scales.d₀' g then (1 : ℝ≥0∞)
          else 0) * F i :=
        tsum_le_tsum fun n => by
          split_ifs with h
          · rw [one_mul]; exact hf n i (cc.mem_bandSites_active.2 h)
          · exact zero_le
    _ = (∑' n : ℤ, (if |Real.log (cc.t i / bandMom g n)| ≤ 2 * Scales.d₀' g then (1 : ℝ≥0∞)
          else 0)) * F i := ENNReal.tsum_mul_right
    _ ≤ 5 * F i := by gcongr; exact card_bands_le_of_pos hd (hh.t_pos i)

/-- The envelope of the band `n` as a sum over its active sites. -/
theorem envH_slowEnv_eq (C' d : ℝ) (n : ℤ) :
    (cc.bandSites g n).envH ((cc.bandSites g n).slowEnv C' d) =
      ∑ i ∈ (cc.bandSites g n).active, ∑ j ∈ (cc.bandSites g n).slow,
        (2 * Real.pi) ^ 2 * ∫ y, dens (cc.C j) y *
          (C' * Lfun (Real.exp (-d) * (bandMom g n * dist y (cc.x i)))) ^ 2 := by
  unfold BandSites.envH
  rw [← (cc.bandSites g n).sum_site (fun i => ∑ j ∈ (cc.bandSites g n).slow,
    (2 * Real.pi) ^ 2 * ∫ y, dens (cc.C j) y *
      (C' * Lfun (Real.exp (-d) * (bandMom g n * dist y (cc.x i)))) ^ 2)]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [cc.bandSites_Y]
  rfl

omit [Fintype ι] in
theorem integrable_dens_mul_Lfun_sq {M : ℝ} {j : ι}
    (hcore : CoreBounds g M (cc.t j) (cc.x j) (cc.C j)) (f : Plane → ℝ) (hf : Measurable f)
    (hf0 : ∀ y, 0 ≤ f y) : Integrable fun y => dens (cc.C j) y * Lfun (f y) ^ 2 := by
  refine hcore.integrable_dens.mul_bdd (c := 1) ((by unfold Lfun; fun_prop : Measurable fun y =>
    Lfun (f y) ^ 2)).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (Lfun_nonneg _) (Lfun_le_one' (hf0 y))

/-- **The sum over the bands, compact case** (lines 1737–1775, 1712). If the band term of `PᵀP`
of every band `n` is at most `3H_n`, `H_n` the envelope sum of the band with
`ℓ_i = C' L(e^{−d}κ_n|y − x_i|)`, and the receiving weights obey the pair claim at the points of
the cores, then `Σ_n κ_n^r (band term) ≤ 30 · 4π² C'² e^{−dA/16} G`: a site is active in at most
five bands, there `κ_n^r ≤ 2t_i^r` and `e^{−d}κ_n ≥ q_ij` for the slow `j`, so that the sum is at
most `30 · 4π² C'² Σ_j ∫ μ_j Γ_j`; and `Σ_j (share of j) ≤ G`. -/
theorem bandSum_le {κc : BandConsts} (hh : cc.Hyp g β ν) (hg : 0 < g) {M : ℝ}
    (hcore : ∀ j, CoreBounds g M (cc.t j) (cc.x j) (cc.C j)) {cw C' : ℝ}
    (hP : OffsumP.PairHyp g cw cc.t cc.x cc.C (cc.eSelf g κc))
    (hrecv : ∀ j y, cc.C j y ≠ 0 →
      OffsumP.recvWeight g (Scales.d₀' g) cc.t cc.x j y ≤
        Real.exp (-(Scales.d₀' g * Scales.A g / 16)) *
          OffsumP.recvShare g (Scales.d₀' g) cc.t cc.x (cc.eSelf g κc) j)
    (hd : 0 < Scales.d₀' g) (hr : Real.exp (2 * Scales.d₀' g * r g) ≤ 2) (P : ℤ → ℝ≥0∞)
    (hPn : ∀ n, P n ≤ ENNReal.ofReal
      (3 * (cc.bandSites g n).envH ((cc.bandSites g n).slowEnv C' (Scales.d₀' g)))) :
    ∑' n : ℤ, ENNReal.ofReal (Real.exp (r g * (Scales.d₀' g * n))) * P n ≤
      ENNReal.ofReal (30 * (2 * Real.pi) ^ 2 * C' ^ 2 *
        Real.exp (-(Scales.d₀' g * Scales.A g / 16)) * cc.offG g κc) := by
  have hR : 0 ≤ r g := by show (0 : ℝ) ≤ 2 * g; linarith
  have ht := hP.t_pos
  have hq0 : ∀ i j, 0 ≤ max (Real.exp (-(3 * Scales.d₀' g)) * cc.t i)
      (Real.exp (Scales.d₀' g) * cc.t j) :=
    fun i j => le_max_of_le_left (mul_pos (Real.exp_pos _) (ht i)).le
  have hbint : ∀ i j, Integrable fun y => dens (cc.C j) y *
      Lfun (max (Real.exp (-(3 * Scales.d₀' g)) * cc.t i) (Real.exp (Scales.d₀' g) * cc.t j) *
        dist y (cc.x i)) ^ 2 :=
    fun i j => cc.integrable_dens_mul_Lfun_sq (hcore j) _
      (continuous_const.mul (continuous_id.dist continuous_const)).measurable
      (fun y => mul_nonneg (hq0 i j) dist_nonneg)
  obtain ⟨B, hB⟩ : ∃ B : ι → ι → ℝ, ∀ i j, B i j = ∫ y, dens (cc.C j) y *
      Lfun (max (Real.exp (-(3 * Scales.d₀' g)) * cc.t i) (Real.exp (Scales.d₀' g) * cc.t j) *
        dist y (cc.x i)) ^ 2 := ⟨_, fun _ _ => rfl⟩
  have hB0 : ∀ i j, 0 ≤ B i j := fun i j => by
    rw [hB]; exact integral_nonneg fun y => mul_nonneg ((hcore j).dens_nonneg y) (sq_nonneg _)
  obtain ⟨f, hf⟩ : ∃ f : ℤ → ι → ℝ, ∀ n i, f n i = Real.exp (r g * (Scales.d₀' g * n)) *
      (3 * ∑ j ∈ (cc.bandSites g n).slow, (2 * Real.pi) ^ 2 * ∫ y, dens (cc.C j) y *
        (C' * Lfun (Real.exp (-Scales.d₀' g) * (bandMom g n * dist y (cc.x i)))) ^ 2) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ι → ℝ, ∀ i, F i = 2 * cc.t i ^ r g *
      (3 * ∑ j ∈ Finset.univ.filter (fun j => cc.t j < cc.t i),
        (2 * Real.pi) ^ 2 * (C' ^ 2 * B i j)) := ⟨_, fun _ => rfl⟩
  have hf0 : ∀ n i, 0 ≤ f n i := fun n i => by
    rw [hf]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (by positivity) (integral_nonneg fun y =>
        mul_nonneg ((hcore j).dens_nonneg y) (sq_nonneg _))))
  have hF0 : ∀ i, 0 ≤ F i := fun i => by
    rw [hF]
    exact mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (ht i).le _))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ =>
        mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hB0 i j))))
  -- for `i` active and `j` slow, `e^{−d}κ_n ≥ q_ij`
  have hab : ∀ n i j, i ∈ (cc.bandSites g n).active → j ∈ (cc.bandSites g n).slow →
      ∫ y, dens (cc.C j) y *
        (C' * Lfun (Real.exp (-Scales.d₀' g) * (bandMom g n * dist y (cc.x i)))) ^ 2 ≤
        C' ^ 2 * B i j := by
    intro n i j hi hj
    have hq := cc.max_rate_le_of_active_slow hh hi hj
    rw [hB, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun y =>
      mul_nonneg ((hcore j).dens_nonneg y) (sq_nonneg _)) ((hbint i j).const_mul _)
      (Eventually.of_forall fun y => ?_)
    have hL : Lfun (Real.exp (-Scales.d₀' g) * (bandMom g n * dist y (cc.x i))) ≤
        Lfun (max (Real.exp (-(3 * Scales.d₀' g)) * cc.t i) (Real.exp (Scales.d₀' g) * cc.t j) *
          dist y (cc.x i)) :=
      Lfun_le_of_le (mul_nonneg (hq0 i j) dist_nonneg)
        ((mul_le_mul_of_nonneg_right hq dist_nonneg).trans_eq (mul_assoc _ _ _))
    have hL2 := pow_le_pow_left₀ (Lfun_nonneg _) hL 2
    have hμ := (hcore j).dens_nonneg y
    calc dens (cc.C j) y *
          (C' * Lfun (Real.exp (-Scales.d₀' g) * (bandMom g n * dist y (cc.x i)))) ^ 2
        = C' ^ 2 * (dens (cc.C j) y *
          Lfun (Real.exp (-Scales.d₀' g) * (bandMom g n * dist y (cc.x i))) ^ 2) := by ring
      _ ≤ C' ^ 2 * (dens (cc.C j) y * Lfun (max (Real.exp (-(3 * Scales.d₀' g)) * cc.t i)
          (Real.exp (Scales.d₀' g) * cc.t j) * dist y (cc.x i)) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL2 hμ) (sq_nonneg _)
  -- the band term of a site active in the band `n` is at most `F i`
  have hfF : ∀ n i, i ∈ (cc.bandSites g n).active → f n i ≤ F i := by
    intro n i hi
    rw [hf, hF]
    have hE : Real.exp (r g * (Scales.d₀' g * n)) ≤ 2 * cc.t i ^ r g :=
      OffsumP.exp_mul_le_two_rpow hR hr (ht i) (cc.mem_bandSites_active.1 hi)
    have hsum : ∑ j ∈ (cc.bandSites g n).slow, (2 * Real.pi) ^ 2 * ∫ y, dens (cc.C j) y *
          (C' * Lfun (Real.exp (-Scales.d₀' g) * (bandMom g n * dist y (cc.x i)))) ^ 2 ≤
        ∑ j ∈ Finset.univ.filter (fun j => cc.t j < cc.t i),
          (2 * Real.pi) ^ 2 * (C' ^ 2 * B i j) :=
      (Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (hab n i j hi hj) (by positivity)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, cc.t_slow_lt_t_active hh hj hi⟩)
          fun j _ _ => mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hB0 i j)))
    have hs0 : 0 ≤ ∑ j ∈ (cc.bandSites g n).slow, (2 * Real.pi) ^ 2 * ∫ y, dens (cc.C j) y *
          (C' * Lfun (Real.exp (-Scales.d₀' g) * (bandMom g n * dist y (cc.x i)))) ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by positivity)
        (integral_nonneg fun y => mul_nonneg ((hcore j).dens_nonneg y) (sq_nonneg _))
    calc _ ≤ 2 * cc.t i ^ r g * (3 * ∑ j ∈ (cc.bandSites g n).slow, (2 * Real.pi) ^ 2 *
          ∫ y, dens (cc.C j) y *
            (C' * Lfun (Real.exp (-Scales.d₀' g) * (bandMom g n * dist y (cc.x i)))) ^ 2) :=
          mul_le_mul_of_nonneg_right hE (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg zero_le_two (Real.rpow_nonneg (ht i).le _))
  -- exchange of the sums: `Σ_i Σ_{t_j < t_i} t_i^r ∫ μ_j L(q_ij|y − x_i|)² = Σ_j ∫ μ_j Γ_j`
  have hexch : ∀ j, ∫ y, dens (cc.C j) y * OffsumP.recvWeight g (Scales.d₀' g) cc.t cc.x j y =
      ∑ i ∈ Finset.univ.filter (fun i => cc.t j < cc.t i), cc.t i ^ r g * B i j := by
    intro j
    simp only [OffsumP.recvWeight, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => ((hbint i j).const_mul (cc.t i ^ r g)).congr
      (Eventually.of_forall fun y => mul_left_comm _ _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hB, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => mul_left_comm _ _ _)
  -- the pair claim at the points of the cores
  have hΓ : ∀ j, ∫ y, dens (cc.C j) y * OffsumP.recvWeight g (Scales.d₀' g) cc.t cc.x j y ≤
      Real.exp (-(Scales.d₀' g * Scales.A g / 16)) *
        OffsumP.recvShare g (Scales.d₀' g) cc.t cc.x (cc.eSelf g κc) j :=
    fun j => OffsumP.integral_dens_mul_le_of_core (hcore j) (OffsumP.recvWeight_nonneg ht cc.x j)
      (hrecv j)
  have hfinal : 5 * ∑ i, F i ≤ 30 * (2 * Real.pi) ^ 2 * C' ^ 2 *
      Real.exp (-(Scales.d₀' g * Scales.A g / 16)) * cc.offG g κc := by
    have h1 : 5 * ∑ i, F i = 30 * (2 * Real.pi) ^ 2 * C' ^ 2 *
        ∑ j, ∫ y, dens (cc.C j) y * OffsumP.recvWeight g (Scales.d₀' g) cc.t cc.x j y := by
      simp only [hexch, hF, Finset.sum_filter, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have h2 : ∑ j, ∫ y, dens (cc.C j) y * OffsumP.recvWeight g (Scales.d₀' g) cc.t cc.x j y ≤
        Real.exp (-(Scales.d₀' g * Scales.A g / 16)) * cc.offG g κc :=
      calc _ ≤ ∑ j, Real.exp (-(Scales.d₀' g * Scales.A g / 16)) *
            OffsumP.recvShare g (Scales.d₀' g) cc.t cc.x (cc.eSelf g κc) j :=
          Finset.sum_le_sum fun j _ => hΓ j
        _ = Real.exp (-(Scales.d₀' g * Scales.A g / 16)) *
            ∑ j, OffsumP.recvShare g (Scales.d₀' g) cc.t cc.x (cc.eSelf g κc) j :=
          (Finset.mul_sum _ _ _).symm
        _ ≤ Real.exp (-(Scales.d₀' g * Scales.A g / 16)) * cc.offG g κc :=
          mul_le_mul_of_nonneg_left (cc.sum_recvShare_le ht κc) (Real.exp_pos _).le
    rw [h1, mul_assoc (30 * (2 * Real.pi) ^ 2 * C' ^ 2)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  calc ∑' n : ℤ, ENNReal.ofReal (Real.exp (r g * (Scales.d₀' g * n))) * P n
      ≤ ∑' n : ℤ, ENNReal.ofReal (Real.exp (r g * (Scales.d₀' g * n))) * ENNReal.ofReal
          (3 * (cc.bandSites g n).envH ((cc.bandSites g n).slowEnv C' (Scales.d₀' g))) :=
        tsum_le_tsum fun n => mul_le_mul_right (hPn n) _
    _ = ∑' n : ℤ, ∑ i ∈ (cc.bandSites g n).active, ENNReal.ofReal (f n i) := by
        refine tsum_congr fun n => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_sum_of_nonneg fun i _ => hf0 n i, cc.envH_slowEnv_eq,
          Finset.mul_sum, Finset.mul_sum]
        simp only [hf]
    _ ≤ 5 * ∑ i, ENNReal.ofReal (F i) :=
        cc.tsum_active_le' hh hd _ _ fun n i hi => ENNReal.ofReal_le_ofReal (hfF n i hi)
    _ = ENNReal.ofReal (5 * ∑ i, F i) := by
        rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 5 by norm_num),
          ENNReal.ofReal_sum_of_nonneg fun i _ => hF0 i, ENNReal.ofReal_ofNat]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hfinal

end CompactConfig

namespace OffsumP

/-- The numerical conditions on the scales in the compact case of the slow receivers: `d` small
against `1/4` and `ρ`, `A ≥ 20`, the product `4π² E₁E₂ ≤ 1` of the two envelope sums, `e^{2dr} ≤ 2`,
and the absorption of the constants `30 · 4π² C'² e^{−dA/16} ≤ e^{−dK/32}`. -/
structure CompactSmall (g ρ C' : ℝ) : Prop where
  d_pos : 0 < Scales.d₀' g
  d_le : Scales.d₀' g ≤ 1 / 4
  d_lt : 7 * Scales.d₀' g < ρ / 2
  A_ge : 20 ≤ Scales.A g
  E_le : (2 * Real.pi) ^ 2 * (C' * Real.exp (-(Scales.A g / 16)) * packP₀ *
    (2 * C' * Real.exp (-(Scales.A g / 16)) * packP₀)) ≤ 1
  r_le : Real.exp (2 * Scales.d₀' g * r g) ≤ 2
  absorb : 30 * (2 * Real.pi) ^ 2 * C' ^ 2 * Real.exp (-(Scales.d₀' g * Scales.A g / 16)) ≤
    Real.exp (-(1 / 32 * Scales.d₀' g * Scales.K g))

/-- The numerical conditions hold for small `g`: `d = g^{0.03} → 0`, `A = g^{−0.051} → ∞`,
`r = 2g`, and `dA/16 − dK/32 ≥ dA/32 = g^{−0.021}/32 → ∞`. -/
theorem eventually_compactSmall {ρ : ℝ} (hρ : 0 < ρ) (C' : ℝ) :
    ∀ᶠ g in 𝓝[>] 0, CompactSmall g ρ C' := by
  set B : ℝ := 30 * (2 * Real.pi) ^ 2 * C' ^ 2 with hBdef
  have hB : 0 ≤ B := by positivity
  have hE : Tendsto (fun g => (2 * Real.pi) ^ 2 * (C' * Real.exp (-(Scales.A g / 16)) * packP₀ *
      (2 * C' * Real.exp (-(Scales.A g / 16)) * packP₀))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun g => Real.exp (-(Scales.A g / 16))) (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Scales.tendsto_A.atTop_div_const (by norm_num : (0 : ℝ) < 16))
    have h2 := (((h1.const_mul C').mul_const packP₀).mul
      ((h1.const_mul (2 * C')).mul_const packP₀)).const_mul ((2 * Real.pi) ^ 2)
    rw [show ((2 * Real.pi) ^ 2 * (C' * 0 * packP₀ * (2 * C' * 0 * packP₀)) : ℝ) = 0 by ring] at h2
    exact h2
  have hdA : Tendsto (fun g => Scales.d₀' g * Scales.A g) (𝓝[>] 0) atTop := by
    refine (Scales.tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 21 / 1000)).congr'
      (eventually_mem_nhdsWithin.mono fun g (hg : 0 < g) => ?_)
    show g ^ (-(21 / 1000 : ℝ)) = Scales.d₀' g * Scales.A g
    rw [Scales.d₀', Scales.A, ← Real.rpow_add hg]
    norm_num
  filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
    FastF.eventually_d₀'_le (by norm_num : (0 : ℝ) < 1 / 4),
    FastF.eventually_d₀'_le (show 0 < ρ / 28 by positivity),
    Scales.tendsto_A.eventually_ge_atTop 20, hE.eventually (ge_mem_nhds one_pos),
    hdA.eventually_ge_atTop (32 * Real.log (B + 1))] with g hg hg2 hd4 hdρ hA hEg hdAg
  have hg : 0 < g := hg
  have hg2 : g ≤ 1 / 2 := hg2.2
  have hd0 := Scales.d₀'_pos hg
  have hKA : Scales.K g ≤ Scales.A g := by
    unfold Scales.K Scales.A
    exact Real.rpow_le_rpow_of_exponent_ge hg (by linarith) (by norm_num)
  refine
    { d_pos := hd0
      d_le := hd4
      d_lt := by linarith
      A_ge := hA
      E_le := hEg
      r_le := ?_
      absorb := ?_ }
  · have hx : 2 * Scales.d₀' g * r g ≤ Real.log 2 := by
      have hr : r g = 2 * g := rfl
      rw [hr]
      have h1 := Real.log_two_gt_d9
      have h2 : Scales.d₀' g * g ≤ 1 / 4 * (1 / 2) :=
        mul_le_mul hd4 hg2 hg.le (by norm_num)
      nlinarith
    calc Real.exp (2 * Scales.d₀' g * r g) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 hx
      _ = 2 := Real.exp_log (by norm_num)
  · have hdKA : Scales.d₀' g * Scales.K g ≤ Scales.d₀' g * Scales.A g :=
      mul_le_mul_of_nonneg_left hKA hd0.le
    calc B * Real.exp (-(Scales.d₀' g * Scales.A g / 16))
        ≤ (B + 1) * Real.exp (-(Scales.d₀' g * Scales.A g / 16)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = Real.exp (Real.log (B + 1) - Scales.d₀' g * Scales.A g / 16) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by linarith)]
      _ ≤ Real.exp (-(1 / 32 * Scales.d₀' g * Scales.K g)) := Real.exp_le_exp.2 (by linarith)

end OffsumP

end LTSmallExp.Comparison
