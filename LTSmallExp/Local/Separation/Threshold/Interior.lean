import LTSmallExp.Local.Separation.Threshold.Index
import LTSmallExp.Local.Separation.Drop

/-!
# The interior of the threshold argument (paper, lines 952–962)

For the point matrix `M(k)` of marks `s` at separated points, `F_K(k) = n₊(M(k)_K)`:
* `interior_le`: deleting `A ⊆ I ⊆ K` costs one per deletion up to `κ`, and above `κ` at most the
  drop of deleting all of `I`:
  `∫_{k₀}^1 (F_K - F_{K∖A}) d(k^ρ) ≤ |A| (κ^ρ - k₀^ρ) + ∫_κ^1 (F_K - F_{K∖I}) d(k^ρ)`;
* `decouple_sub`: if `I ⊆ K` is at distance `≥ D` from `K ∖ I` with `κD ≥ 4`, then (decoupling)
  on the subcollection `K` gives `∫_κ^1 (F_K - F_{K∖I}) d(k^ρ) ≤ ∫_κ^1 F_I d(k^ρ) + error`;
* `trace_sub`: Lemma `trace` for the subcollection `I` with the original marks, in the variable `k`:
  `∫_{e^a}^1 F_I d(k^ρ) ≤ Σ_{s_i ≥ a} (e^{ρ s_i} - e^{ρa}) + ρ e^{ρa} H_I(a) - ρ (c/U) G(a)`.
-/

open MeasureTheory Set

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (besselK0)

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem integrableOn_dkr_subIdx (s : ι → ℝ) (x : ι → Plane) (J : Finset ι) {ρ a b : ℝ}
    (ha : 0 < a) :
    IntegrableOn (fun k => subIdx (markMat s x k) J * (ρ * k ^ (ρ - 1))) (Ioc a b) :=
  integrableOn_dkr ha (by simpa using measurable_subIdx_markMat s x Matrix.isSymm_zero J)
    fun k => by
      rw [abs_of_nonneg (subIdx_nonneg _ _)]
      exact subIdx_le_card (markMat_isHermitian s x k) J

theorem integrableOn_dkr_sub {ρ a b : ℝ} {f h : ℝ → ℝ}
    (hf : IntegrableOn (fun k => f k * (ρ * k ^ (ρ - 1))) (Ioc a b))
    (hh : IntegrableOn (fun k => h k * (ρ * k ^ (ρ - 1))) (Ioc a b)) :
    IntegrableOn (fun k => (f k - h k) * (ρ * k ^ (ρ - 1))) (Ioc a b) :=
  (hf.sub hh).congr_fun (fun k _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioc

/-- The cross block between `J` and the rest at momentum `a/2`, for separated points indexed by
any finite type. -/
theorem cross_sum_le_of_sep (x : ι → Plane) {csep : ℝ} (hcsep : 0 < csep)
    (hsep : ∀ i j, i ≠ j → csep ≤ dist (x i) (x j)) (J : Finset ι) {D a : ℝ}
    (ha : 0 < a) (hD : ∀ i ∈ J, ∀ j ∉ J, D ≤ dist (x i) (x j)) (haD : 4 ≤ a * D) :
    ∑ i ∈ J, ∑ j ∈ Jᶜ, besselK0 (a / 2 * dist (x i) (x j)) ^ 2 ≤
      J.card * (200 * (2 / (a * csep) + 1) ^ 2 * Real.exp (-(a * D / 2))) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => ?_
  have hterm : ∀ j ∈ Jᶜ, besselK0 (a / 2 * dist (x i) (x j)) ^ 2 ≤
      Real.exp (-(a * D / 2)) * Real.exp (-(a / 2 * dist (x j) (x i))) := by
    intro j hj
    have hd := hD i hi j (Finset.mem_compl.1 hj)
    have h2 : 2 ≤ a / 2 * dist (x i) (x j) := by nlinarith
    refine (besselK0_sq_le_exp h2).trans ?_
    rw [← Real.exp_add, dist_comm (x j) (x i)]
    exact Real.exp_le_exp.2 (by nlinarith)
  calc ∑ j ∈ Jᶜ, besselK0 (a / 2 * dist (x i) (x j)) ^ 2
      ≤ ∑ j ∈ Jᶜ, Real.exp (-(a * D / 2)) * Real.exp (-(a / 2 * dist (x j) (x i))) :=
        Finset.sum_le_sum hterm
    _ = Real.exp (-(a * D / 2)) * ∑ j ∈ Jᶜ, Real.exp (-(a / 2 * dist (x j) (x i))) := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (-(a * D / 2)) * (200 * (1 / (a / 2 * csep) + 1) ^ 2) := by
        gcongr
        exact sum_exp_neg_dist_le _ x (x i) hcsep (by positivity)
          fun j _ k _ hjk => hsep j k hjk
    _ = 200 * (2 / (a * csep) + 1) ^ 2 * Real.exp (-(a * D / 2)) := by
        rw [show 1 / (a / 2 * csep) = 2 / (a * csep) by field_simp]
        ring

end General

variable {m : ℕ}

theorem subIdx_markMat (s : Fin m → ℝ) (x : Fin m → Plane) (I : Finset (Fin m)) (k : ℝ) :
    subIdx (markMat s x k) I = posIdx (markMat (fun i : I => s i) (fun i : I => x i) k) := by
  rw [subIdx, markMat_comp s x Subtype.val_injective]

/-- One per deletion up to `κ`, then the drop of deleting all of `I` (lines 953–954). -/
theorem interior_le {ρ k₀ κ : ℝ} (s : Fin m → ℝ) (x : Fin m → Plane) {K I A : Finset (Fin m)}
    (hAI : A ⊆ I) (hIK : I ⊆ K) (hρ : 0 < ρ) (hk₀ : 0 < k₀) (hk₀κ : k₀ ≤ κ) (hκ1 : κ ≤ 1) :
    dkr ρ (fun k => subIdx (markMat s x k) K - subIdx (markMat s x k) (K \ A)) k₀ 1 ≤
      A.card * (κ ^ ρ - k₀ ^ ρ) +
        dkr ρ (fun k => subIdx (markMat s x k) K - subIdx (markMat s x k) (K \ I)) κ 1 := by
  have hκ : 0 < κ := hk₀.trans_le hk₀κ
  have hint : ∀ J J' : Finset (Fin m), ∀ a b : ℝ, 0 < a → IntegrableOn
      (fun k => (subIdx (markMat s x k) J - subIdx (markMat s x k) J') * (ρ * k ^ (ρ - 1)))
      (Ioc a b) := fun J J' a b ha =>
    integrableOn_dkr_sub (integrableOn_dkr_subIdx s x J ha) (integrableOn_dkr_subIdx s x J' ha)
  rw [dkr_split hk₀κ hκ1 (hint _ _ _ _ hk₀) (hint _ _ _ _ hκ)]
  have hAK : A ⊆ K := hAI.trans hIK
  have hlow : dkr ρ (fun k => subIdx (markMat s x k) K - subIdx (markMat s x k) (K \ A)) k₀ κ ≤
      A.card * (κ ^ ρ - k₀ ^ ρ) := by
    rw [← dkr_const hρ hk₀κ]
    refine dkr_mono hρ hk₀.le (hint _ _ _ _ hk₀)
      (integrableOn_dkr_of_bound (M := A.card) hρ aestronglyMeasurable_const fun _ _ =>
        (abs_of_nonneg (Nat.cast_nonneg _)).le) fun k _ => ?_
    have h := subIdx_le_add_card (markMat_isHermitian s x k) (Finset.sdiff_subset (s := K) (t := A))
    rw [Finset.sdiff_sdiff_eq_self hAK] at h
    linarith
  have hhigh : dkr ρ (fun k => subIdx (markMat s x k) K - subIdx (markMat s x k) (K \ A)) κ 1 ≤
      dkr ρ (fun k => subIdx (markMat s x k) K - subIdx (markMat s x k) (K \ I)) κ 1 :=
    dkr_mono hρ hκ.le (hint _ _ _ _ hκ) (hint _ _ _ _ hκ) fun k _ => by
      have h := subIdx_mono (markMat_isHermitian s x k) (Finset.sdiff_subset_sdiff
        (le_refl K) hAI)
      linarith
  linarith

/-- (decoupling) on the subcollection `K`, with no penalty, for the block `I ⊆ K` at distance `≥ D`
from `K ∖ I` (lines 954–955). -/
theorem decouple_sub : ∀ csep : ℝ, 0 < csep → ∃ C : ℝ, 0 < C ∧
    ∀ {m : ℕ} (s : Fin m → ℝ) (x : Fin m → Plane), (∀ i j, i ≠ j → csep ≤ dist (x i) (x j)) →
      ∀ (K I : Finset (Fin m)) (ρ κ D ε' : ℝ), I ⊆ K →
        (∀ i ∈ I, ∀ j ∈ K, j ∉ I → D ≤ dist (x i) (x j)) →
        0 < ρ → ρ ≤ 1 → 0 < κ → κ ≤ 1 → 4 ≤ κ * D → 0 < ε' → ε' ≤ 1 / 2 →
        I.card * (200 * (2 / (κ * csep) + 1) ^ 2 * Real.exp (-(κ * D / 2))) ≤ ε' ^ 2 →
        dkr ρ (fun k => subIdx (markMat s x k) K - subIdx (markMat s x k) (K \ I)) κ 1 ≤
          dkr ρ (fun k => subIdx (markMat s x k) I) κ 1 +
            C * ρ * I.card * ε' * (1 + |Real.log ε'| + |Real.log κ|) / κ ^ 2 := by
  intro csep hcsep
  obtain ⟨C, hC, hdec⟩ := decouple csep hcsep
  refine ⟨C, hC, ?_⟩
  intro m s x hsep K I ρ κ D ε' hIK hD hρ hρ1 hκ hκ1 hκD hε' hε'2 hcross
  have hsep' : ∀ a b : K, a ≠ b → csep ≤ dist ((fun a : K => x a) a) ((fun a : K => x a) b) :=
    fun a b hab => hsep a b fun h => hab (Subtype.ext h)
  have hcardI' : (I.subtype (· ∈ K)).card = I.card := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem hIK]
  have hD' : ∀ a ∈ I.subtype (· ∈ K), ∀ b ∉ I.subtype (· ∈ K),
      D ≤ dist ((fun a : K => x a) a) ((fun a : K => x a) b) := by
    intro a ha b hb
    rw [Finset.mem_subtype] at ha hb
    exact hD a ha b b.2 hb
  have hcross' := cross_sum_le_of_sep (fun a : K => x a) hcsep hsep' _ hκ hD' hκD
  rw [hcardI'] at hcross'
  have h := hdec (fun a : K => s a) (fun a : K => x a) hsep' (I.subtype (· ∈ K)) 0 ρ κ 1 ε'
    I.card Matrix.isSymm_zero (fun i j h => absurd rfl h) hρ hρ1 hκ hκ1 le_rfl hε' hε'2
    (by rw [hcardI']; exact min_le_left _ _) (hcross'.trans hcross)
  have hF : ∀ k, posIdx (markMat (fun a : K => s a) (fun a : K => x a) k - 0) -
      subIdx (markMat (fun a : K => s a) (fun a : K => x a) k - 0) (I.subtype (· ∈ K)) -
      subIdx (markMat (fun a : K => s a) (fun a : K => x a) k - 0) (I.subtype (· ∈ K))ᶜ =
      subIdx (markMat s x k) K - subIdx (markMat s x k) I - subIdx (markMat s x k) (K \ I) := by
    intro k
    have hmemI : ∀ i, i ∈ I ↔ ∃ h : i ∈ K, (⟨i, h⟩ : K) ∈ I.subtype (· ∈ K) := fun i => by
      simp only [Finset.mem_subtype]
      exact ⟨fun hi => ⟨hIK hi, hi⟩, fun ⟨_, hi⟩ => hi⟩
    have hmemC : ∀ i, i ∈ K \ I ↔ ∃ h : i ∈ K, (⟨i, h⟩ : K) ∈ (I.subtype (· ∈ K))ᶜ :=
      fun i => by
        simp only [Finset.mem_compl, Finset.mem_subtype, Finset.mem_sdiff]
        exact ⟨fun ⟨hiK, hi⟩ => ⟨hiK, hi⟩, fun ⟨hiK, hi⟩ => ⟨hiK, hi⟩⟩
    rw [sub_zero, markMat_comp s x Subtype.val_injective k,
      subIdx_submatrix_val (markMat_isHermitian s x k) K _ I hmemI,
      subIdx_submatrix_val (markMat_isHermitian s x k) K _ (K \ I) hmemC]
    rfl
  rw [dkr_congr (fun k _ => hF k)] at h
  have hI := integrableOn_dkr_subIdx s x I (ρ := ρ) (b := 1) hκ
  have hKI := integrableOn_dkr_sub (integrableOn_dkr_subIdx s x K (ρ := ρ) (b := 1) hκ)
    (integrableOn_dkr_subIdx s x (K \ I) hκ)
  have hlin : dkr ρ (fun k => subIdx (markMat s x k) K - subIdx (markMat s x k) I -
      subIdx (markMat s x k) (K \ I)) κ 1 =
      dkr ρ (fun k => subIdx (markMat s x k) K - subIdx (markMat s x k) (K \ I)) κ 1 -
        dkr ρ (fun k => subIdx (markMat s x k) I) κ 1 := by
    rw [← dkr_sub hKI hI]
    exact dkr_congr fun k _ => by ring
  rw [hlin] at h
  linarith [le_abs_self (dkr ρ (fun k => subIdx (markMat s x k) K -
    subIdx (markMat s x k) (K \ I)) κ 1 - dkr ρ (fun k => subIdx (markMat s x k) I) κ 1)]

/-- Lemma `trace` for the subcollection `I` with the original marks, in the variable `k = e^z`
(lines 956–960). -/
theorem trace_sub : ∃ U₀ c ε₀ : ℝ, 0 < U₀ ∧ 0 < c ∧ 0 < ε₀ ∧
    ∀ {m : ℕ} (s : Fin m → ℝ) (x : Fin m → Plane), Function.Injective x →
      ∀ (I : Finset (Fin m)) (U ρ a : ℝ), U₀ ≤ U →
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → U₀ + Real.log (Real.exp (-s i) / ‖x i - x j‖) ≤ U) →
        0 < ρ → ρ * U ≤ ε₀ → a ≤ 0 →
        dkr ρ (fun k => subIdx (markMat s x k) I) (Real.exp a) 1 ≤
          ∑ i ∈ I.filter (fun i => a ≤ s i), (Real.exp (ρ * s i) - Real.exp (ρ * a)) +
            ρ * Real.exp (ρ * a) * Trace.traceGap U (fun i : I => s i) (fun i : I => x i) a -
            ρ * (c / U * ∫ z in Ioi a, Real.exp (ρ * z) *
              Trace.traceGap U (fun i : I => s i) (fun i : I => x i) z) := by
  obtain ⟨U₀, c, ε₀, hU₀, hc, hε₀, H⟩ := Trace.lemma_trace.{0}
  refine ⟨U₀, c, ε₀, hU₀, hc, hε₀, ?_⟩
  intro m s x hx I U ρ a hU hsep hρ hρU ha
  have hx' : Function.Injective (fun i : I => x i) := hx.comp Subtype.val_injective
  obtain ⟨-, -, hint⟩ := H (fun i : I => x i) hx' (fun i : I => s i) U ρ hU
    (fun i j hij => hsep i i.2 j j.2 fun h => hij (Subtype.ext h)) hρU
  obtain ⟨-, hIN, hdamp⟩ := hint a
  have hIM := integrableOn_exp_mul_markCount ρ a (fun i : I => s i)
  have hIP : IntegrableOn (fun z => Real.exp (ρ * z) *
      ((Trace.posIndex (Trace.markMatrix (fun i : I => s i) (fun i : I => x i) z)).toNat : ℝ))
      (Ioi a) := by
    refine (hIN.add hIM).congr_fun (fun z _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply]
    ring
  have hsplit : ∫ z in Ioi a, Real.exp (ρ * z) *
        (((Trace.posIndex (Trace.markMatrix (fun i : I => s i) (fun i : I => x i) z)).toNat : ℝ) -
          Trace.markCount (fun i : I => s i) z) =
      (∫ z in Ioi a, Real.exp (ρ * z) *
        ((Trace.posIndex (Trace.markMatrix (fun i : I => s i) (fun i : I => x i) z)).toNat : ℝ)) -
        ∫ z in Ioi a, Real.exp (ρ * z) * (Trace.markCount (fun i : I => s i) z : ℝ) := by
    simp_rw [mul_sub]
    exact integral_sub hIP hIM
  have hdkr : dkr ρ (fun k => subIdx (markMat s x k) I) (Real.exp a) 1 =
      ∫ z in a..0, ρ * Real.exp (ρ * z) *
        ((Trace.posIndex (Trace.markMatrix (fun i : I => s i) (fun i : I => x i) z)).toNat : ℝ) := by
    rw [dkr_eq_integral ρ _ (Real.exp_pos a) (Real.exp_le_one_iff.2 ha), Real.log_exp]
    refine intervalIntegral.integral_congr fun z _ => ?_
    simp only [subIdx_markMat]
    simp only [posIdx, markMat, Real.log_exp]
  have hlow : ∫ z in a..0, ρ * Real.exp (ρ * z) *
        ((Trace.posIndex (Trace.markMatrix (fun i : I => s i) (fun i : I => x i) z)).toNat : ℝ) ≤
      ρ * ∫ z in Ioi a, Real.exp (ρ * z) *
        ((Trace.posIndex (Trace.markMatrix (fun i : I => s i) (fun i : I => x i) z)).toNat : ℝ) := by
    rw [intervalIntegral.integral_of_le ha, ← integral_const_mul]
    simp_rw [mul_assoc]
    exact setIntegral_mono_set (hIP.const_mul ρ)
      (ae_of_all _ fun z => mul_nonneg hρ.le (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)))
      Ioc_subset_Ioi_self.eventuallySubset
  have hcount := mul_integral_exp_mul_markCount hρ a (fun i : I => s i)
  have hsum : ∑ i : I, (Real.exp (ρ * max a (s i)) - Real.exp (ρ * a)) =
      ∑ i ∈ I.filter (fun i => a ≤ s i), (Real.exp (ρ * s i) - Real.exp (ρ * a)) := by
    rw [Finset.sum_coe_sort I (fun i => Real.exp (ρ * max a (s i)) - Real.exp (ρ * a)),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [max_eq_right h]
    · rw [max_eq_left (le_of_lt (not_le.1 h)), sub_self]
  rw [hsplit] at hdamp
  rw [hdkr]
  have h1 := mul_le_mul_of_nonneg_left hdamp hρ.le
  rw [hsum] at hcount
  linarith

end LTSmallExp.Local
