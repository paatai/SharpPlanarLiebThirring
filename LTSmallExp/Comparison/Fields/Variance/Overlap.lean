import LTSmallExp.Comparison.Fields.Affine.Gradient

/-!
# The overlap weight of disks at the scale of the distance to the boundary

For the homogeneous part of the field in (variance) (paper, lines 1343–1352; see the entry for
these lines in `docs/paper-gaps.md`), the interior estimate at the site `x_j` is applied at the
scale `r_j = r(x_j)`, where `r` is the distance to the complement of the union of the fast unit
disks, and costs the weight `(R_j/r_j)⁴` on the disk `B(x_j, r_j/2)`. Here `R_j = e^{-(m_j+1)h}`
is the radius of the group `m_j` of the affine approximation, the disks `B(x_j, R_j)` of one group
are disjoint, and `R_j ≤ r_j`. The weights overlap boundedly:

* `sum_groupRad_sq_le`: `Σ_{m ∈ S} R_m² ≤ (4/3) A²` for distinct groups with `R_m < A`, `h ≥ log 2`;
* `sum_overlap_weight_le`: `Σ_j (R_j/r_j)⁴ 1_{B(x_j, r_j/2)} ≤ 243` for every 1-Lipschitz `r`.

At a point `y` of `B(x_j, r_j/2)` one has `2r(y)/3 < r_j < 2r(y)` and `B(x_j, R_j) ⊆ B(y, 3r(y))`,
so a group `m` contributes at most `9(r(y)/R_m)²` sites, each with weight at most
`(3R_m/(2r(y)))⁴`, and only groups with `R_m < 2r(y)` contribute.
-/

open MeasureTheory Metric Set Function
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open AffineApprox

theorem groupRad_eq_mul_exp (h : ℝ) (m m₀ : ℤ) :
    groupRad h m = groupRad h m₀ * Real.exp (-((m - m₀ : ℤ) * h)) := by
  simp only [groupRad, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- Groups with radii below `A` have `Σ_m R_m² ≤ (4/3) A²` when `h ≥ log 2`. -/
theorem sum_groupRad_sq_le {h : ℝ} (hh : Real.log 2 ≤ h) (S : Finset ℤ) {A : ℝ}
    (hS : ∀ m ∈ S, groupRad h m < A) : ∑ m ∈ S, groupRad h m ^ 2 ≤ 4 / 3 * A ^ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.sum_empty]; positivity
  set m₀ := S.min' hne with hm₀
  have hm₀S : m₀ ∈ S := S.min'_mem hne
  have hle : ∀ m ∈ S, m₀ ≤ m := fun m hm => S.min'_le m hm
  set q : ℝ := Real.exp (-(2 * h)) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq4 : q ≤ 1 / 4 := by
    have h1 : Real.exp (2 * Real.log 2) = 4 := by
      rw [show 2 * Real.log 2 = Real.log 2 + Real.log 2 by ring, Real.exp_add, Real.exp_log two_pos]
      norm_num
    have h2 : Real.exp (-(2 * h)) ≤ Real.exp (-(2 * Real.log 2)) :=
      Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by rw [Real.exp_neg, h1]; norm_num
    rw [h3] at h2
    simpa [hq] using h2
  have hq1 : q < 1 := by linarith
  have hterm : ∀ m ∈ S, groupRad h m ^ 2 = groupRad h m₀ ^ 2 * q ^ (m - m₀).toNat := by
    intro m hm
    have hnn : (0 : ℤ) ≤ m - m₀ := sub_nonneg.2 (hle m hm)
    rw [groupRad_eq_mul_exp h m m₀, mul_pow, hq, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 2
    have : ((m - m₀).toNat : ℝ) = ((m - m₀ : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    rw [this]
    ring
  have hinj : Set.InjOn (fun m : ℤ => (m - m₀).toNat) S := by
    intro m hm m' hm' he
    have h1 := Int.toNat_of_nonneg (sub_nonneg.2 (hle m hm))
    have h2 := Int.toNat_of_nonneg (sub_nonneg.2 (hle m' hm'))
    have he' : (m - m₀).toNat = (m' - m₀).toNat := he
    omega
  have hgeom : ∑ m ∈ S, q ^ (m - m₀).toNat ≤ 4 / 3 := by
    rw [← Finset.sum_image (f := fun n : ℕ => q ^ n) hinj]
    calc ∑ n ∈ S.image (fun m : ℤ => (m - m₀).toNat), q ^ n ≤ ∑' n : ℕ, q ^ n :=
          (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ fun n _ => pow_nonneg hq0 n
      _ = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq0 hq1
      _ ≤ 4 / 3 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]
          linarith
  have hR0 : 0 ≤ groupRad h m₀ := (groupRad_pos h m₀).le
  have hRA : groupRad h m₀ ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hR0 (hS m₀ hm₀S).le 2
  calc ∑ m ∈ S, groupRad h m ^ 2 = groupRad h m₀ ^ 2 * ∑ m ∈ S, q ^ (m - m₀).toNat := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl hterm
    _ ≤ A ^ 2 * (4 / 3) :=
        mul_le_mul hRA hgeom (Finset.sum_nonneg fun n _ => pow_nonneg hq0 _) (sq_nonneg A)
    _ = 4 / 3 * A ^ 2 := by ring

/-- Disjoint disks of radius `R` inside `B(y, ρ)`: their number is at most `(ρ/R)²`. -/
theorem card_mul_sq_le_of_disjoint_balls {ι : Type*} (J : Finset ι) (x : ι → Plane) {R ρ : ℝ}
    (hR : 0 < R) (y : Plane)
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (ball (x i) R) (ball (x j) R))
    (hsub : ∀ j ∈ J, ball (x j) R ⊆ ball y ρ) :
    (J.card : ℝ) * R ^ 2 ≤ ρ ^ 2 := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero, zero_mul]; positivity
  have hρ : 0 ≤ ρ := by
    have h1 := hsub j₀ hj₀ (mem_ball_self hR)
    rw [mem_ball] at h1
    linarith [dist_nonneg (x := x j₀) (y := y)]
  have hpd : (J : Set ι).PairwiseDisjoint fun j => ball (x j) R :=
    fun i hi j hj hij => hdisj i hi j hj hij
  have hU := measure_biUnion_finset (μ := (volume : Measure Plane)) hpd
    (fun j _ => measurableSet_ball)
  have hmono : volume (⋃ j ∈ J, ball (x j) R) ≤ volume (ball y ρ) :=
    measure_mono (iUnion₂_subset fun j hj => hsub j hj)
  rw [hU] at hmono
  have hfin : volume (ball y ρ) ≠ ⊤ := measure_ball_lt_top.ne
  have hreal := ENNReal.toReal_mono hfin hmono
  rw [ENNReal.toReal_sum fun j _ => measure_ball_lt_top.ne] at hreal
  simp only [volume_ball_toReal _ hR.le, volume_ball_toReal _ hρ, Finset.sum_const,
    nsmul_eq_mul] at hreal
  have hπ := Real.pi_pos
  nlinarith

/-- **The overlap weight.** For sites with disks `B(x_j, R_j)` disjoint within groups
(`R_j = e^{-(m_j+1)h}`, `h ≥ log 2`) and a 1-Lipschitz function `r` with `R_j ≤ r(x_j)`,
`Σ_j (R_j/r(x_j))⁴ 1_{B(x_j, r(x_j)/2)} ≤ 243` everywhere. -/
theorem sum_overlap_weight_le {ι : Type*} (s : Finset ι) {h : ℝ} (hh : Real.log 2 ≤ h)
    (x : ι → Plane) (m : ι → ℤ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → m i = m j →
      Disjoint (ball (x i) (groupRad h (m i))) (ball (x j) (groupRad h (m j))))
    {r : Plane → ℝ} (hr : LipschitzWith 1 r) (hR : ∀ j ∈ s, groupRad h (m j) ≤ r (x j))
    (y : Plane) :
    ∑ j ∈ s, (ball (x j) (r (x j) / 2)).indicator
      (fun _ => (groupRad h (m j) / r (x j)) ^ 4) y ≤ 243 := by
  classical
  set J := s.filter fun j => y ∈ ball (x j) (r (x j) / 2) with hJ
  have hsumJ : ∑ j ∈ s, (ball (x j) (r (x j) / 2)).indicator
      (fun _ => (groupRad h (m j) / r (x j)) ^ 4) y =
      ∑ j ∈ J, (groupRad h (m j) / r (x j)) ^ 4 := by
    rw [hJ, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by simp only [Set.indicator_apply]
  rw [hsumJ]
  rcases J.eq_empty_or_nonempty with hJe | ⟨j₀, hj₀⟩
  · rw [hJe, Finset.sum_empty]; norm_num
  -- the bounds at a site of `J`
  have hmemJ : ∀ j ∈ J, j ∈ s ∧ dist y (x j) < r (x j) / 2 := fun j hj => by
    rw [hJ, Finset.mem_filter, mem_ball] at hj
    exact hj
  have hlip : ∀ j ∈ J, |r y - r (x j)| ≤ dist y (x j) := fun j _ => by
    have := hr.dist_le_mul y (x j)
    rwa [NNReal.coe_one, one_mul, Real.dist_eq] at this
  have hRpos : ∀ j, 0 < groupRad h (m j) := fun j => groupRad_pos h (m j)
  have hrj_pos : ∀ j ∈ J, 0 < r (x j) := fun j hj =>
    (hRpos j).trans_le (hR j (hmemJ j hj).1)
  have hlow : ∀ j ∈ J, 2 * r y < 3 * r (x j) := fun j hj => by
    have h1 := hlip j hj
    have h2 := (hmemJ j hj).2
    have h3 := le_abs_self (r y - r (x j))
    linarith
  have hup : ∀ j ∈ J, r (x j) < 2 * r y := fun j hj => by
    have h1 := hlip j hj
    have h2 := (hmemJ j hj).2
    have h3 := neg_abs_le (r y - r (x j))
    linarith
  set t := r y with ht
  have ht0 : 0 < t := by
    have := hup j₀ hj₀
    have := hrj_pos j₀ hj₀
    linarith
  -- the contribution of one group
  have hgroup : ∀ n ∈ J.image m,
      ∑ j ∈ J.filter (fun j => m j = n), (groupRad h (m j) / r (x j)) ^ 4 ≤
        729 / 16 * (groupRad h n ^ 2 / t ^ 2) := by
    intro n _
    set Jn := J.filter fun j => m j = n with hJn
    set R := groupRad h n with hRdef
    have hR0 : 0 < R := groupRad_pos h n
    have hmemJn : ∀ j ∈ Jn, j ∈ J ∧ m j = n := fun j hj => by
      rw [hJn, Finset.mem_filter] at hj; exact hj
    have hcard : (Jn.card : ℝ) * R ^ 2 ≤ (3 * t) ^ 2 := by
      refine card_mul_sq_le_of_disjoint_balls Jn x hR0 y ?_ ?_
      · intro i hi j hj hij
        have hi' := hmemJn i hi
        have hj' := hmemJn j hj
        have := hsep i (hmemJ i hi'.1).1 j (hmemJ j hj'.1).1 hij (hi'.2.trans hj'.2.symm)
        rwa [hi'.2, hj'.2] at this
      · intro j hj z hz
        have hj' := hmemJn j hj
        rw [mem_ball] at hz ⊢
        have h1 := (hmemJ j hj'.1).2
        have h2 : R ≤ r (x j) := by rw [hRdef, ← hj'.2]; exact hR j (hmemJ j hj'.1).1
        have h3 := hup j hj'.1
        calc dist z y ≤ dist z (x j) + dist (x j) y := dist_triangle _ _ _
          _ < R + r (x j) / 2 := by rw [dist_comm (x j) y]; linarith
          _ ≤ 3 * t := by linarith
    have hterm : ∀ j ∈ Jn, (groupRad h (m j) / r (x j)) ^ 4 ≤ (3 * R / (2 * t)) ^ 4 := by
      intro j hj
      have hj' := hmemJn j hj
      rw [hj'.2]
      have h1 := hlow j hj'.1
      have h2 := hrj_pos j hj'.1
      have h3 : groupRad h n / r (x j) ≤ 3 * R / (2 * t) := by
        rw [div_le_div_iff₀ h2 (by positivity)]
        nlinarith
      exact pow_le_pow_left₀ (div_nonneg (groupRad_pos h n).le h2.le) h3 4
    calc ∑ j ∈ Jn, (groupRad h (m j) / r (x j)) ^ 4 ≤ ∑ _j ∈ Jn, (3 * R / (2 * t)) ^ 4 :=
          Finset.sum_le_sum hterm
      _ = (Jn.card : ℝ) * R ^ 2 * (81 / 16 * R ^ 2 / t ^ 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          field_simp
          ring
      _ ≤ (3 * t) ^ 2 * (81 / 16 * R ^ 2 / t ^ 4) := by gcongr
      _ = 729 / 16 * (R ^ 2 / t ^ 2) := by
          field_simp
          ring
  have hsmall : ∀ n ∈ J.image m, groupRad h n < 2 * t := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hn
    exact (hR j (hmemJ j hj).1).trans_lt (hup j hj)
  have hgeom := sum_groupRad_sq_le hh (J.image m) hsmall
  calc ∑ j ∈ J, (groupRad h (m j) / r (x j)) ^ 4
      = ∑ n ∈ J.image m, ∑ j ∈ J.filter (fun j => m j = n),
          (groupRad h (m j) / r (x j)) ^ 4 :=
        (Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem m hj) _).symm
    _ ≤ ∑ n ∈ J.image m, 729 / 16 * (groupRad h n ^ 2 / t ^ 2) := Finset.sum_le_sum hgroup
    _ = 729 / 16 / t ^ 2 * ∑ n ∈ J.image m, groupRad h n ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
    _ ≤ 729 / 16 / t ^ 2 * (4 / 3 * (2 * t) ^ 2) := by gcongr
    _ = 243 := by
        field_simp
        ring

end LTSmallExp.Comparison
