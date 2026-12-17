import LTSmallExp.Selection.Asymp
import LTSmallExp.Selection.Invariant.Compare
import LTSmallExp.Selection.Structure

/-!
# Summing the nominal gains over the generations (paper, lines 2038–2041)

The nominal gain of each generation is bounded by the terms of `G_*` (computed with the actual
poles `p_i` of the configuration) that belong to sites of this generation: a nominal near pair
(`s ≤ d/2`) is charged to its actual near term; the nominal far term of a site `i` with
maximizer `j` is charged to the actual far term of `i` if `s'_{ij} > d`, and otherwise to the
actual near term of `(i, j)`. An actual near term of an ordered pair receives at most one of
the two charges, since `s_{ij} ≤ d/2` and `t_j > e^{d/2} t_i` exclude each other. Different
generations have different sites, so `∑_k G_nom(Sel_k) ≤ 8 G_*`.
-/

open Finset Real

noncomputable section

namespace LTSmallExp.Selection.Inv

open LTFixedRank.Exps (r)
open Comparison (Lfun minInv vdist sgap Gstar)

variable {s : List Gen}

/-- The actual near term of an ordered pair of sites (the summand of the first sum of `G_*`). -/
def nearA (g d : ℝ) (P : Site s → ℝ) (a b : Site s) : ℝ :=
  if a ≠ b ∧ sgap P a b ≤ d then
    min (P a) (P b) ^ r g * Lfun (vdist P Site.x a b) ^ 2 *
      minInv (vdist P Site.x a b) (sgap P a b)
  else 0

/-- The actual far term of a site (without the factor `g λ p_a^r`). -/
def farA (d : ℝ) (P : Site s → ℝ) (a : Site s) : ℝ :=
  ⨆ b : {b : Site s // Real.exp d * P a < P b},
    Lfun (vdist P Site.x a b) ^ 2 / (1 + sgap P a b)

theorem Gstar_eq (g d lam : ℝ) (P : Site s → ℝ) :
    Gstar g d lam P Site.x =
      (1 / 2) * ∑ a, ∑ b, nearA g d P a b + g * lam * ∑ a, P a ^ r g * farA d P a := by
  unfold Gstar nearA farA
  congr 3
  funext a
  congr 1
  funext b
  congr 1

theorem nearA_nonneg (g d : ℝ) {P : Site s → ℝ} (hP : ∀ a, 0 < P a) (a b : Site s) :
    0 ≤ nearA g d P a b := by
  unfold nearA
  split_ifs
  · have hm : 0 ≤ min (P a) (P b) := le_min (hP a).le (hP b).le
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hm _) (sq_nonneg _))
      (Comparison.minInv_nonneg (mul_nonneg hm dist_nonneg) (abs_nonneg _))
  · exact le_rfl

theorem farA_nonneg (d : ℝ) (P : Site s → ℝ) (a : Site s) : 0 ≤ farA d P a :=
  Real.iSup_nonneg fun b => div_nonneg (sq_nonneg _) (by unfold sgap; positivity)


theorem Gnom_eq {ι : Type*} [DecidableEq ι] (g M : ℝ) (x : ι → Plane) (t : ι → ℝ)
    (F : Finset ι) :
    Gnom g M x t F = (1 / 2) * ∑ i ∈ F, ∑ j ∈ F.erase i, nearTerm g x t i j +
      g * g ^ M * ∑ i ∈ F, t i ^ (2 * g) * farMax g x t F i := by
  unfold Gnom
  congr!

theorem nI_add_fI_le {t₁ t₂ d : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    ((if |log (t₁ / t₂)| ≤ d / 2 then 1 else 0) +
      (if exp (d / 2) * t₁ < t₂ then 1 else 0) : ℝ) ≤ 1 := by
  split_ifs with h1 h2
  · exfalso
    have h3 : d / 2 < log (t₂ / t₁) := by
      rw [lt_log_iff_exp_lt (div_pos ht₂ ht₁), lt_div_iff₀ ht₁]; exact h2
    have h4 : log (t₂ / t₁) ≤ |log (t₁ / t₂)| := by
      rw [← abs_neg, ← log_inv, inv_div]; exact le_abs_self _
    linarith
  all_goals norm_num

/-- **The nominal gain of one generation** is bounded by the terms of `G_*` of its sites. -/
theorem gen_bound {g M ε : ℝ} (k : Fin s.length) {P : Site s → ℝ}
    (hP : ∀ a, 0 < P a) (hclose : ∀ a : Site s, |Real.log (P a / a.t)| ≤ ε)
    (ht : ∀ j, 0 < (s.get k).t j)
    (hsep : ∀ j j', j ≠ j' → 2 ≤ slowDist (s.get k).x (s.get k).t j j')
    (hg : 0 ≤ g) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 10) (hεT : ε * scaleT' g ≤ 1 / 10)
    (hεd : 4 * ε ≤ Scales.d₀' g) (hd1 : Scales.d₀' g ≤ 1) (hgε : 2 * g * ε ≤ 1 / 2)
    (hlam0 : 0 ≤ g * g ^ M) (hlam1 : g * g ^ M ≤ 1 / 2) :
    Gnom g M (s.get k).x (s.get k).t (s.get k).sel ≤
      4 * ∑ i : (s.get k).sel, ∑ j : (s.get k).sel, nearA g (Scales.d₀' g) P ⟨k, i⟩ ⟨k, j⟩ +
        8 * (g * g ^ M) * ∑ i : (s.get k).sel, P ⟨k, i⟩ ^ r g * farA (Scales.d₀' g) P ⟨k, i⟩ := by
  classical
  have hdD : scaleD g = Scales.d₀' g := by rw [scaleD_eq]
  set d := Scales.d₀' g with hd
  set F := (s.get k).sel with hF
  set x := (s.get k).x with hx
  set t := (s.get k).t with htt
  set A : Fin (s.get k).m → Fin (s.get k).m → ℝ := fun i j =>
    if h : i ∈ F ∧ j ∈ F then nearA g d P ⟨k, ⟨i, h.1⟩⟩ ⟨k, ⟨j, h.2⟩⟩ else 0 with hAdef
  set Fa : Fin (s.get k).m → ℝ := fun i =>
    if h : i ∈ F then P ⟨k, ⟨i, h⟩⟩ ^ r g * farA d P ⟨k, ⟨i, h⟩⟩ else 0 with hFadef
  set nI : Fin (s.get k).m → Fin (s.get k).m → ℝ := fun i j =>
    if |log (t i / t j)| ≤ d / 2 then 1 else 0 with hnI
  set fI : Fin (s.get k).m → Fin (s.get k).m → ℝ := fun i j =>
    if exp (d / 2) * t i < t j then 1 else 0 with hfI
  have hA0 : ∀ i j, 0 ≤ A i j := fun i j => by
    simp only [hAdef]; split_ifs
    · exact nearA_nonneg g d hP _ _
    · exact le_rfl
  have hFa0 : ∀ i, 0 ≤ Fa i := fun i => by
    simp only [hFadef]; split_ifs
    · exact mul_nonneg (Real.rpow_nonneg (hP _).le _) (farA_nonneg d P _)
    · exact le_rfl
  have hnI0 : ∀ i j, 0 ≤ nI i j := fun i j => by simp only [hnI]; split_ifs <;> norm_num
  have hfI0 : ∀ i j, 0 ≤ fI i j := fun i j => by simp only [hfI]; split_ifs <;> norm_num
  have hnf : ∀ i j, nI i j + fI i j ≤ 1 := fun i j => nI_add_fI_le (ht i) (ht j)
  have hsite_ne : ∀ (i j : Fin (s.get k).m) (hi : i ∈ F) (hj : j ∈ F), i ≠ j →
      (⟨k, ⟨i, hi⟩⟩ : Site s) ≠ ⟨k, ⟨j, hj⟩⟩ := by
    intro i j hi hj hij h
    apply hij
    have := (Sigma.mk.inj_iff.1 h).2
    exact congrArg Subtype.val (eq_of_heq this)
  -- near pairs
  have hnear : ∀ i ∈ F, ∀ j ∈ F.erase i, nearTerm g x t i j ≤ 8 * (A i j * nI i j) := by
    intro i hi j hj
    obtain ⟨hji, hjF⟩ := mem_erase.1 hj
    unfold nearTerm
    split_ifs with hc
    · rw [hdD] at hc
      have hnI1 : nI i j = 1 := by simp only [hnI, gap] at hc ⊢; rw [ite_eq_left hc.1]
      have key := near_le (ht i) (ht j) (hP ⟨k, ⟨i, hi⟩⟩) (hP ⟨k, ⟨j, hjF⟩⟩)
        (hclose ⟨k, ⟨i, hi⟩⟩) (hclose ⟨k, ⟨j, hjF⟩⟩) dist_nonneg hε hε1 hεT hεd hg hgε hc.1 hc.2
      have hAij : A i j = nearA g d P ⟨k, ⟨i, hi⟩⟩ ⟨k, ⟨j, hjF⟩⟩ := by
        simp only [hAdef]; rw [dite_eq_left ⟨hi, hjF⟩]
      rw [hnI1, mul_one, hAij]
      unfold nearA
      rw [ite_eq_left ⟨hsite_ne i j hi hjF (Ne.symm hji), key.1⟩]
      exact key.2
    · exact mul_nonneg (by norm_num) (mul_nonneg (hA0 i j) (hnI0 i j))
  -- far terms
  have hfar : ∀ i ∈ F, g * g ^ M * (t i ^ (2 * g) * farMax g x t F i) ≤
      8 * (g * g ^ M) * Fa i + 4 * ∑ j ∈ F.erase i, A i j * fI i j := by
    intro i hi
    have hR0 : 0 ≤ 4 * ∑ j ∈ F.erase i, A i j * fI i j :=
      mul_nonneg (by norm_num) (sum_nonneg fun j _ => mul_nonneg (hA0 i j) (hfI0 i j))
    have hFai : Fa i = P ⟨k, ⟨i, hi⟩⟩ ^ r g * farA d P ⟨k, ⟨i, hi⟩⟩ := by
      simp only [hFadef]; rw [dite_eq_left hi]
    have hFa0' := hFa0 i
    unfold farMax
    rcases (F.filter fun j => exp (scaleD g / 2) * t i < t j ∧
        slowDist x t i j ≤ scaleT' g).eq_empty_or_nonempty with hSe | hSne
    · rw [hSe, Finset.sup_empty]
      simp only [bot_eq_zero', NNReal.coe_zero, mul_zero]
      exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlam0) hFa0') hR0
    obtain ⟨j, hjS, hjmax⟩ := Finset.exists_mem_eq_sup _ hSne
      fun j => (Lsq (slowDist x t i j) / (1 + gap t i j)).toNNReal
    rw [hjmax]
    obtain ⟨hjF, hjc⟩ := mem_filter.1 hjS
    rw [hdD] at hjc
    have hji : j ≠ i := by
      rintro rfl
      have h1 : t j ≤ exp (d / 2) * t j :=
        le_mul_of_one_le_left (ht j).le (one_le_exp (by linarith))
      linarith [hjc.1]
    have hLs : 0 ≤ Lsq (slowDist x t i j) / (1 + gap t i j) :=
      div_nonneg (Lsq_nonneg (mul_nonneg (le_min (ht i).le (ht j).le) dist_nonneg))
        (by unfold gap; positivity)
    rw [Real.coe_toNNReal _ hLs]
    by_cases hs' : sgap P ⟨k, ⟨i, hi⟩⟩ ⟨k, ⟨j, hjF⟩⟩ ≤ d
    · have key := far_le_near (ht i) (ht j) (hP ⟨k, ⟨i, hi⟩⟩) (hP ⟨k, ⟨j, hjF⟩⟩)
        (hclose ⟨k, ⟨i, hi⟩⟩) (hclose ⟨k, ⟨j, hjF⟩⟩) dist_nonneg hε hε1 hεT hεd hd1 hg hgε
        hlam1 hjc.1 hjc.2 (hsep i j (Ne.symm hji)) hs'
      have hAij : A i j = nearA g d P ⟨k, ⟨i, hi⟩⟩ ⟨k, ⟨j, hjF⟩⟩ := by
        simp only [hAdef]; rw [dite_eq_left ⟨hi, hjF⟩]
      have hfI1 : fI i j = 1 := by simp only [hfI]; rw [ite_eq_left hjc.1]
      have hnA : nearA g d P ⟨k, ⟨i, hi⟩⟩ ⟨k, ⟨j, hjF⟩⟩ =
          min (P ⟨k, ⟨i, hi⟩⟩) (P ⟨k, ⟨j, hjF⟩⟩) ^ r g *
            Lfun (vdist P Site.x ⟨k, ⟨i, hi⟩⟩ ⟨k, ⟨j, hjF⟩⟩) ^ 2 *
            minInv (vdist P Site.x ⟨k, ⟨i, hi⟩⟩ ⟨k, ⟨j, hjF⟩⟩)
              (sgap P ⟨k, ⟨i, hi⟩⟩ ⟨k, ⟨j, hjF⟩⟩) := by
        unfold nearA
        rw [ite_eq_left ⟨hsite_ne i j hi hjF (Ne.symm hji), hs'⟩]
      have hsingle : A i j * fI i j ≤ ∑ j ∈ F.erase i, A i j * fI i j :=
        single_le_sum (f := fun j => A i j * fI i j)
          (fun j _ => mul_nonneg (hA0 i j) (hfI0 i j)) (mem_erase.2 ⟨hji, hjF⟩)
      calc g * g ^ M * (t i ^ (2 * g) * (Lsq (slowDist x t i j) / (1 + gap t i j)))
          ≤ 4 * nearA g d P ⟨k, ⟨i, hi⟩⟩ ⟨k, ⟨j, hjF⟩⟩ := by rw [hnA]; exact key
        _ = 4 * (A i j * fI i j) := by rw [hAij, hfI1, mul_one]
        _ ≤ 4 * ∑ j ∈ F.erase i, A i j * fI i j := by linarith
        _ ≤ _ := by nlinarith
    · push Not at hs'
      have key := far_le_far (ht i) (ht j) (hP ⟨k, ⟨i, hi⟩⟩) (hP ⟨k, ⟨j, hjF⟩⟩)
        (hclose ⟨k, ⟨i, hi⟩⟩) (hclose ⟨k, ⟨j, hjF⟩⟩) dist_nonneg hε hε1 hεT hεd hg hgε
        hjc.1 hjc.2 hs'
      have hsup : Lfun (vdist P Site.x ⟨k, ⟨i, hi⟩⟩ ⟨k, ⟨j, hjF⟩⟩) ^ 2 /
            (1 + sgap P ⟨k, ⟨i, hi⟩⟩ ⟨k, ⟨j, hjF⟩⟩) ≤ farA d P ⟨k, ⟨i, hi⟩⟩ := by
        unfold farA
        exact le_ciSup (f := fun b : {b : Site s // exp d * P ⟨k, ⟨i, hi⟩⟩ < P b} =>
          Lfun (vdist P Site.x ⟨k, ⟨i, hi⟩⟩ b) ^ 2 / (1 + sgap P ⟨k, ⟨i, hi⟩⟩ b))
          (Set.finite_range _).bddAbove ⟨⟨k, ⟨j, hjF⟩⟩, key.1⟩
      have hPr : 0 ≤ P ⟨k, ⟨i, hi⟩⟩ ^ (2 * g) := Real.rpow_nonneg (hP _).le _
      calc g * g ^ M * (t i ^ (2 * g) * (Lsq (slowDist x t i j) / (1 + gap t i j)))
          ≤ g * g ^ M * (8 * (P ⟨k, ⟨i, hi⟩⟩ ^ (2 * g) *
              (Lfun (vdist P Site.x ⟨k, ⟨i, hi⟩⟩ ⟨k, ⟨j, hjF⟩⟩) ^ 2 /
                (1 + sgap P ⟨k, ⟨i, hi⟩⟩ ⟨k, ⟨j, hjF⟩⟩)))) :=
            mul_le_mul_of_nonneg_left key.2 hlam0
        _ ≤ g * g ^ M * (8 * (P ⟨k, ⟨i, hi⟩⟩ ^ (2 * g) * farA d P ⟨k, ⟨i, hi⟩⟩)) := by
            gcongr
        _ = 8 * (g * g ^ M) * Fa i := by rw [hFai, show r g = 2 * g from rfl]; ring
        _ ≤ _ := by linarith
  have hG : Gnom g M x t F ≤ ∑ i ∈ F, (4 * ∑ j ∈ F, A i j + 8 * (g * g ^ M) * Fa i) := by
    rw [Gnom_eq]
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have h1 : (1 / 2) * ∑ j ∈ F.erase i, nearTerm g x t i j ≤
        (1 / 2) * ∑ j ∈ F.erase i, 8 * (A i j * nI i j) := by
      gcongr with j hj
      exact hnear i hi j hj
    have h2 := hfar i hi
    have h3 : ∑ j ∈ F.erase i, (A i j * nI i j + A i j * fI i j) ≤ ∑ j ∈ F.erase i, A i j := by
      apply sum_le_sum
      intro j _
      have := hnf i j
      have := hA0 i j
      nlinarith
    have h4 : ∑ j ∈ F.erase i, A i j ≤ ∑ j ∈ F, A i j :=
      sum_le_sum_of_subset_of_nonneg (erase_subset i F) (fun j _ _ => hA0 i j)
    rw [sum_add_distrib] at h3
    rw [← mul_sum] at h1
    calc 1 / 2 * ∑ j ∈ F.erase i, nearTerm g x t i j +
          g * g ^ M * (t i ^ (2 * g) * farMax g x t F i)
        ≤ 1 / 2 * (8 * ∑ j ∈ F.erase i, A i j * nI i j) +
          (8 * (g * g ^ M) * Fa i + 4 * ∑ j ∈ F.erase i, A i j * fI i j) := add_le_add h1 h2
      _ = 4 * (∑ j ∈ F.erase i, A i j * nI i j + ∑ j ∈ F.erase i, A i j * fI i j) +
          8 * (g * g ^ M) * Fa i := by ring
      _ ≤ 4 * ∑ j ∈ F, A i j + 8 * (g * g ^ M) * Fa i := by
          gcongr
          exact h3.trans h4
  calc Gnom g M x t F ≤ ∑ i ∈ F, (4 * ∑ j ∈ F, A i j + 8 * (g * g ^ M) * Fa i) := hG
    _ = 4 * ∑ i ∈ F, ∑ j ∈ F, A i j + 8 * (g * g ^ M) * ∑ i ∈ F, Fa i := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ = _ := by
        congr 2
        · rw [← sum_coe_sort F]
          apply sum_congr rfl
          intro i _
          rw [← sum_coe_sort F]
          apply sum_congr rfl
          intro j _
          simp only [hAdef]
          rw [dite_eq_left ⟨i.2, j.2⟩]
        · rw [← sum_coe_sort F]
          apply sum_congr rfl
          intro i _
          simp only [hFadef]
          rw [dite_eq_left i.2]

theorem sum_sites (f : Site s → ℝ) : ∑ a, f a = ∑ k, ∑ i : (s.get k).sel, f ⟨k, i⟩ :=
  Fintype.sum_sigma f

/-- **Summing over the generations**: `∑_k G_nom(Sel_k) ≤ 8 G_*`. -/
theorem sum_Gnom_le {g M ε : ℝ} {P : Site s → ℝ}
    (hP : ∀ a, 0 < P a) (hclose : ∀ a : Site s, |Real.log (P a / a.t)| ≤ ε)
    (ht : ∀ k j, 0 < (s.get k).t j)
    (hsep : ∀ k j j', j ≠ j' → 2 ≤ slowDist (s.get k).x (s.get k).t j j')
    (hg : 0 ≤ g) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 10) (hεT : ε * scaleT' g ≤ 1 / 10)
    (hεd : 4 * ε ≤ Scales.d₀' g) (hd1 : Scales.d₀' g ≤ 1) (hgε : 2 * g * ε ≤ 1 / 2)
    (hlam0 : 0 ≤ g * g ^ M) (hlam1 : g * g ^ M ≤ 1 / 2) :
    ∑ k : Fin s.length, Gnom g M (s.get k).x (s.get k).t (s.get k).sel ≤
      8 * Gstar g (Scales.d₀' g) (g ^ M) P Site.x := by
  rw [Gstar_eq]
  set d := Scales.d₀' g
  have hA0 := nearA_nonneg g d hP
  calc ∑ k : Fin s.length, Gnom g M (s.get k).x (s.get k).t (s.get k).sel
      ≤ ∑ k : Fin s.length, (4 * ∑ i : (s.get k).sel, ∑ j : (s.get k).sel,
          nearA g d P ⟨k, i⟩ ⟨k, j⟩ +
          8 * (g * g ^ M) * ∑ i : (s.get k).sel, P ⟨k, i⟩ ^ r g * farA d P ⟨k, i⟩) :=
        sum_le_sum fun k _ => gen_bound k hP hclose (ht k) (hsep k) hg hε hε1 hεT hεd hd1 hgε
          hlam0 hlam1
    _ = 4 * ∑ k : Fin s.length, ∑ i : (s.get k).sel, ∑ j : (s.get k).sel,
          nearA g d P ⟨k, i⟩ ⟨k, j⟩ +
        8 * (g * g ^ M) * ∑ k : Fin s.length, ∑ i : (s.get k).sel,
          P ⟨k, i⟩ ^ r g * farA d P ⟨k, i⟩ := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 4 * ∑ a, ∑ b, nearA g d P a b + 8 * (g * g ^ M) * ∑ a, P a ^ r g * farA d P a := by
        rw [sum_sites (fun a => ∑ b, nearA g d P a b),
          sum_sites (fun a => P a ^ r g * farA d P a)]
        gcongr with k _ i _
        rw [sum_sites]
        exact single_le_sum (f := fun k' => ∑ j : (s.get k').sel, nearA g d P ⟨k, i⟩ ⟨k', j⟩)
          (fun k' _ => sum_nonneg fun j _ => hA0 _ _) (mem_univ k)
    _ = 8 * ((1 / 2) * ∑ a, ∑ b, nearA g d P a b +
          g * g ^ M * ∑ a, P a ^ r g * farA d P a) := by ring

open Filter Topology in
/-- The numerical conditions used in the summation hold for all small `g`. -/
theorem eventually_small {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M) :
    ∀ᶠ g in 𝓝[>] 0, 0 < g ∧ 0 ≤ g * g ^ M ∧ g * g ^ M ≤ 1 / 2 ∧
      2 * g * Real.exp (-(c * Scales.J g)) ≤ 1 / 2 ∧
      Real.exp (-(c * Scales.J g)) ≤ 1 / 10 ∧
      Real.exp (-(c * Scales.J g)) * scaleT' g ≤ 1 / 10 ∧
      4 * Real.exp (-(c * Scales.J g)) ≤ Scales.d₀' g ∧ Scales.d₀' g ≤ 1 ∧
      2 ≤ a₀ * Scales.J g := by
  have h1 := eventually_exp_neg_le (a := 50 / 1000) (c := c) (C := 1 / 10) (N := 0)
    (by norm_num) hc (by norm_num)
  have h2 := eventually_exp_neg_le (a := 50 / 1000) (c := c) (C := 1 / 50) (N := 29 / 500)
    (by norm_num) hc (by norm_num)
  have h3 := eventually_exp_neg_le (a := 50 / 1000) (c := c) (C := 1 / 4) (N := 30 / 1000)
    (by norm_num) hc (by norm_num)
  have h4 := Scales.tendsto_J.eventually_ge_atTop 10000
  filter_upwards [h1, h2, h3, h4, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)]
    with g h1 h2 h3 h4 hg
  obtain ⟨hg0, hg4⟩ := hg
  have hJ : Scales.J g = g ^ (-(50 / 1000 : ℝ)) := rfl
  rw [← hJ, Real.rpow_zero, mul_one] at h1
  rw [← hJ] at h2 h3
  have hgM : g ^ M ≤ 1 := Real.rpow_le_one hg0.le (by linarith) hM
  have hgM0 : 0 ≤ g ^ M := Real.rpow_nonneg hg0.le M
  have hε0 := Real.exp_pos (-(c * Scales.J g))
  refine ⟨hg0, mul_nonneg hg0.le hgM0, ?_, ?_, h1, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have hT : scaleT' g = 5 * g ^ (-(29 / 500 : ℝ)) := rfl
    have hgg : g ^ (29 / 500 : ℝ) * g ^ (-(29 / 500 : ℝ)) = 1 := by
      rw [← Real.rpow_add hg0, add_neg_cancel, Real.rpow_zero]
    have hpos : 0 ≤ g ^ (-(29 / 500 : ℝ)) := Real.rpow_nonneg hg0.le _
    rw [hT]
    calc Real.exp (-(c * Scales.J g)) * (5 * g ^ (-(29 / 500 : ℝ)))
        ≤ 1 / 50 * g ^ (29 / 500 : ℝ) * (5 * g ^ (-(29 / 500 : ℝ))) := by gcongr
      _ = 1 / 10 := by linear_combination (1 / 10 : ℝ) * hgg
  · show 4 * Real.exp (-(c * Scales.J g)) ≤ g ^ (30 / 1000 : ℝ)
    linarith
  · exact Real.rpow_le_one hg0.le (by linarith) (by norm_num)
  · unfold a₀; linarith

end LTSmallExp.Selection.Inv
