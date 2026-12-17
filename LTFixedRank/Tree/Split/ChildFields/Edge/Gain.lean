import LTFixedRank.Tree.Split.ChildFields.Edge.Schur
import LTFixedRank.Tree.Split.ChildFields.Edge.GainAlgebra
import LTFixedRank.Tree.Split.ChildFields.Geometry
import LTFixedRank.Tree.Split.ChildFields.FastInputs

/-!
# The signed gain of the fast elimination

Paper, Section 6.3: `f_i^{F,0} - f_i ≥ c L⁻¹ Σ_{f ∈ F} K(u D_fi)²` on the child window, for every
child site `i`, with `c = (64 (q + 1) b₀)⁻¹` (`markScalar_gain`).

`compScalar_fastElim_ge` on the fresh restriction `F ∪ {i}` with the test charges of
`edge_gain_algebra`. Its inputs on the child window (which lies in the parent's):
`|M_fg| ≤ (C_f + 2 C_b + 2) L` on `F` (`fast_compF_le`, `child_bessel_bounds`, `compC_close`,
`compE_col` with `γ L → 0`), `M_fi ≥ K_fi/2 - δ σ` with `δ = O(γ L)`, and `E_ii ≤ C γ σ²`,
`σ = Σ_f K_fi`.
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

/-- Entrywise `|M_kl| ≤ Λ₀` with `#ι Λ₀ ≤ κ/2` gives `M + κ ≥ 0`. -/
theorem form_add_nonneg_of_entry {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) {Λ₀ κ : ℝ}
    (hM : ∀ k l, |M k l| ≤ Λ₀) (hΛ : (Fintype.card ι : ℝ) * Λ₀ ≤ κ / 2) (hκ : 0 ≤ κ)
    (d : ι → ℝ) : 0 ≤ ∑ k, ∑ l, d k * M k l * d l + κ * ∑ k, d k ^ 2 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨k₀⟩⟩
  · simp
  have hΛ0 : 0 ≤ Λ₀ := (abs_nonneg _).trans (hM k₀ k₀)
  have h1 : -(Λ₀ * (∑ k, |d k|) ^ 2) ≤ ∑ k, ∑ l, d k * M k l * d l := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    have : |d k * M k l * d l| ≤ Λ₀ * (|d k| * |d l|) := by
      rw [abs_mul, abs_mul]
      nlinarith [hM k l, abs_nonneg (d k), abs_nonneg (d l), mul_nonneg (abs_nonneg (d k))
        (abs_nonneg (d l))]
    linarith [neg_abs_le (d k * M k l * d l)]
  have h2 : (∑ k, |d k|) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ k, d k ^ 2 := by
    have h : (∑ k, |d k|) ^ 2 ≤ ((Finset.univ : Finset ι).card : ℝ) * ∑ k, |d k| ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    simpa only [sq_abs, Finset.card_univ] using h
  have h3 : 0 ≤ ∑ k, d k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  nlinarith

namespace ChildData

open TreeNode ChildGeom EdgeSchur

variable {P : TreeNode C} {E : WideEq P} {y : ℝ}

/-- `chargeMat` of a restriction as a function on all sites (zero off `S`). -/
def matFull (P : TreeNode C) (n : ℕ) (S : Finset (Fin F.q)) (t : ℝ) (k l : Fin F.q) : ℝ :=
  if h : k ∈ S ∧ l ∈ S then P.chargeMat n S t ⟨k, h.1⟩ ⟨l, h.2⟩ else 0

theorem sum_chargeMat_eq (P : TreeNode C) (n : ℕ) (S : Finset (Fin F.q)) (t : ℝ)
    (c : Fin F.q → ℝ) :
    ∑ k : S, ∑ l : S, c k * P.chargeMat n S t k l * c l =
      ∑ k ∈ S, ∑ l ∈ S, c k * matFull P n S t k l * c l := by
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [matFull, dif_pos ⟨k.2, l.2⟩]

theorem fast_disjoint {i : Fin F.q} (hi : i ∈ childSites P E y) : i ∉ fastSites P E y := by
  intro hf
  obtain ⟨a, ha, rfl⟩ := (mem_childSites E y).1 hi
  obtain ⟨b, hb, hab⟩ := (mem_fastSites E y).1 hf
  have : b = a := P.siteEmb.injective hab
  subst this
  linarith

theorem edge_fastSites_subset : fastSites P E y ⊆ P.sites := sitesWhere_subset P _

theorem edge_childSites_subset : childSites P E y ⊆ P.sites := sitesWhere_subset P _

theorem chargeMat_apply' (P : TreeNode C) (n : ℕ) (S : Finset (Fin F.q)) (t : ℝ) {k l : Fin F.q}
    (hk : k ∈ S) (hl : l ∈ S) :
    P.chargeMat n S t ⟨k, hk⟩ ⟨l, hl⟩ =
      (if k = l then -P.compF n k t else P.compC n k l t) + P.compE n S k l t := by
  simp [chargeMat]

theorem colWeight_le_of_subset (n : ℕ) {S S' : Finset (Fin F.q)} (h : S ⊆ S') (k : Fin F.q)
    (t : ℝ) : C.colWeight n S k t ≤ C.colWeight n S' k t :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase k h)
    fun _ _ _ => besselK0_nonneg _

theorem colWeight_nonneg' (n : ℕ) (S : Finset (Fin F.q)) (k : Fin F.q) (t : ℝ) :
    0 ≤ C.colWeight n S k t := Finset.sum_nonneg fun _ _ => besselK0_nonneg _

variable (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop) (hy : y ∈ Finset.univ.image E.l)
include hL hy

set_option maxHeartbeats 1600000 in
/-- **The signed gain**: `f_i^{F,0} ≥ f_i + c L⁻¹ Σ_f K(e^t D_if)²` on the child window, wherever
the neutral block of the elimination is invertible. -/
theorem markScalar_gain : ∃ B : ℝ, ∀ b₀ ≥ B, ∀ i ∈ childSites P E y, ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ t ∈ Set.Icc (lo P E y n) (hi P E y n),
      IsUnit (neutralOp (P.hyp.w n i) (elimBlock P E y b₀ n i i t)) →
      P.compF n i t + (64 * ((F.q : ℝ) + 1) * b₀)⁻¹ / P.width n *
          ∑ f ∈ fastSites P E y, besselK0 (Real.exp t * ‖C.x n i - C.x n f‖) ^ 2 ≤
        markScalar P E y b₀ n i t := by
  obtain ⟨l, hl, Cb, hCb⟩ := child_bessel_bounds E y hL hy
  obtain ⟨Cf, hCf⟩ := fast_compF_le E y hL hy
  set Λc : ℝ := |Cf| + 2 * |Cb| + 2
  refine ⟨max (768 * (F.q : ℝ) + 10) (2 * F.q * Λc + 1), fun b₀ hb₀ i hi => ?_⟩
  have hb₁ : 768 * (F.q : ℝ) + 10 ≤ b₀ := le_of_max_le_left hb₀
  have hb₂ : 2 * F.q * Λc + 1 ≤ b₀ := le_of_max_le_right hb₀
  have hb0 : 0 < b₀ := by linarith [show (0 : ℝ) ≤ F.q from Nat.cast_nonneg _]
  have hiF := fast_disjoint hi
  set Fs := fastSites P E y
  set S := insert i Fs
  have hSsub : S ⊆ P.sites := Finset.insert_subset (edge_childSites_subset hi) edge_fastSites_subset
  obtain ⟨KS, hKS⟩ := P.compE_col S hSsub
  obtain ⟨KF, hKF⟩ := P.compE_col Fs edge_fastSites_subset
  set Kc := |KS| + |KF| + 1
  have hγL := isO1_gamma_width hL
  have hlL := hl
  filter_upwards [hCb, hCf, child_window_subset E y hL hy, P.eventually_good S hSsub,
    P.eventually_good Fs edge_fastSites_subset, fast_unit_child E y hL hy hb₁, hKS, hKF,
    P.compC_close (1 / 2) (by norm_num), eventually_width_pos hL,
    hγL.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (64 * (F.q + 1) * b₀ * Kc *
      (F.q * |Cb| + 1) ^ 2) by positivity)),
    hlL.eventually (gt_mem_nhds one_pos)]
    with n hCbn hCfn hsub hGS hGF hYn hKSn hKFn hcc hL0 hγn hln t ht hD
  have htP := hsub ht
  have hG := hGS t htP
  have hGFt := hGF t htP
  have hYt := (hYn t ht).1
  obtain ⟨hCi, hCff, -, -⟩ := hCbn t ht
  set L := P.width n with hLdef
  set γ := T.γ n
  have hγ0 : 0 < γ := T.γ_pos n
  set q : ℝ := (F.q : ℝ)
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  set N : ℝ := (Fs.card : ℝ)
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hNq : N ≤ q := by
    have := Finset.card_le_univ Fs; simp only [Fintype.card_fin] at this
    simp only [N, q]; exact_mod_cast this
  set κ := b₀ * L
  have hκ : 0 < κ := mul_pos hb0 hL0
  set Q := q * |Cb| + 1
  have hQ1 : 1 ≤ Q := by have := mul_nonneg hq0 (abs_nonneg Cb); linarith
  have hKc1 : 1 ≤ Kc := by have := abs_nonneg KS; have := abs_nonneg KF; linarith
  have hlL1 : l n ≤ L := by
    have := hln; rw [div_lt_one hL0] at this; exact this.le
  -- smallness of `γ L`
  have hg : 64 * (q + 1) * b₀ * Kc * Q ^ 2 * (γ * L) < 1 := by
    have := hγn
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have hgL0 : 0 ≤ γ * L := by positivity
  have hbig : 1 ≤ 64 * (q + 1) * b₀ := by nlinarith
  have hga : Kc * Q ^ 2 * (γ * L) ≤ 1 := by
    have h0 : 0 ≤ Kc * Q ^ 2 * (γ * L) := by positivity
    nlinarith
  have hgb : N * (Kc * γ * (Q * L)) ≤ 1 / 4 := by
    have h0 : 0 ≤ Kc * Q ^ 2 * (γ * L) := by positivity
    have h1 : N * (Kc * γ * (Q * L)) ≤ q * (Kc * Q ^ 2 * (γ * L)) := by
      have : Kc * γ * (Q * L) ≤ Kc * Q ^ 2 * (γ * L) := by
        have : Kc * γ * (Q * L) = Q * (Kc * (γ * L)) := by ring
        rw [this]
        have : Kc * Q ^ 2 * (γ * L) = Q ^ 2 * (Kc * (γ * L)) := by ring
        rw [this]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
      exact mul_le_mul hNq this (by positivity) hq0
    have h2 : 4 * q ≤ 64 * (q + 1) * b₀ := by nlinarith
    nlinarith
  have hgc : |KS| * γ * (64 * (N + 1) * b₀ * L) ≤ 1 := by
    have h0 : 0 ≤ Kc * Q ^ 2 * (γ * L) := by positivity
    have h1 : |KS| ≤ Kc := by have := abs_nonneg KF; linarith
    have h2 : |KS| * γ * (64 * (N + 1) * b₀ * L) ≤ 64 * (q + 1) * b₀ * Kc * Q ^ 2 * (γ * L) := by
      have e : |KS| * γ * (64 * (N + 1) * b₀ * L) = (64 * (N + 1) * b₀) * |KS| * 1 * (γ * L) := by
        ring
      rw [e]
      have : (64 * (N + 1) * b₀) * |KS| * 1 ≤ 64 * (q + 1) * b₀ * Kc * Q ^ 2 := by
        have hQ2 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ1
        have : (64 * (N + 1) * b₀) ≤ 64 * (q + 1) * b₀ := by nlinarith
        calc (64 * (N + 1) * b₀) * |KS| * 1 ≤ (64 * (q + 1) * b₀) * Kc * 1 := by
              gcongr
          _ ≤ 64 * (q + 1) * b₀ * Kc * Q ^ 2 := by
              rw [mul_one]; exact le_mul_of_one_le_right (by positivity) hQ2
      exact mul_le_mul_of_nonneg_right this hgL0
    linarith
  -- Bessel values
  set K : Fin F.q → ℝ := fun f => besselK0 (Real.exp t * ‖C.x n i - C.x n f‖)
  have hK0 : ∀ f, 0 ≤ K f := fun f => besselK0_nonneg _
  set σ := ∑ f ∈ Fs, K f
  have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun f _ => hK0 f
  have hWi : C.colWeight n S i t = σ := by
    unfold ShallowCells.colWeight ShallowCells.dist
    rw [Finset.erase_insert hiF]
  set Wb := Q * L
  have hWf : ∀ f ∈ Fs, C.colWeight n S f t ≤ Wb := by
    intro f hf
    have hfi : f ≠ i := fun h => hiF (h ▸ hf)
    unfold ShallowCells.colWeight ShallowCells.dist
    rw [show S.erase f = insert i (Fs.erase f) from Finset.erase_insert_of_ne (Ne.symm hfi),
      Finset.sum_insert (fun h => hiF (Finset.mem_of_mem_erase h))]
    have h1 : besselK0 (Real.exp t * ‖C.x n f - C.x n i‖) ≤ L := by
      rw [norm_sub_rev]; exact (hCi i hi f hf).trans hlL1
    have h2 : ∑ g ∈ Fs.erase f, besselK0 (Real.exp t * ‖C.x n f - C.x n g‖) ≤ q * |Cb| * L := by
      calc _ ≤ ∑ g ∈ Fs.erase f, |Cb| * L := Finset.sum_le_sum fun g hg =>
            (hCff f hf g (Finset.mem_of_mem_erase hg) (Finset.ne_of_mem_erase hg).symm).trans
              (by gcongr; exact le_abs_self _)
        _ = ((Fs.erase f).card : ℝ) * (|Cb| * L) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ q * (|Cb| * L) := by
            gcongr
            exact (Nat.cast_le.2 (Finset.card_erase_le)).trans hNq
        _ = _ := by ring
    have : Wb = q * |Cb| * L + L := by simp only [Wb, Q]; ring
    linarith
  have hWfF : ∀ f ∈ Fs, C.colWeight n Fs f t ≤ Wb := fun f hf =>
    (colWeight_le_of_subset n (Finset.subset_insert i Fs) f t).trans (hWf f hf)
  -- the fast entries
  have hEb : ∀ (S' : Finset (Fin F.q)) (Kx : ℝ), |Kx| ≤ Kc → ∀ k ∈ Fs, ∀ l ∈ Fs,
      C.colWeight n S' k t ≤ Wb → C.colWeight n S' l t ≤ Wb →
      |P.compE n S' k l t| ≤ Kx * γ * C.colWeight n S' k t * C.colWeight n S' l t →
      |P.compE n S' k l t| ≤ L := by
    intro S' Kx hKx k _ l _ hk hl h
    have hk0 := colWeight_nonneg' (C := C) n S' k t
    have hl0 := colWeight_nonneg' (C := C) n S' l t
    calc |P.compE n S' k l t| ≤ Kx * γ * C.colWeight n S' k t * C.colWeight n S' l t := h
      _ ≤ Kc * γ * Wb * Wb := by
          have : Kx * γ * C.colWeight n S' k t * C.colWeight n S' l t ≤
              |Kx| * γ * C.colWeight n S' k t * C.colWeight n S' l t := by
            gcongr; exact le_abs_self _
          refine this.trans ?_
          gcongr
      _ = Kc * Q ^ 2 * (γ * L) * L := by simp only [Wb]; ring
      _ ≤ 1 * L := by gcongr
      _ = L := one_mul L
  have hentry : ∀ (S' : Finset (Fin F.q)) (hS' : S' ⊆ P.sites) (Kx : ℝ), |Kx| ≤ Kc →
      (∀ k ∈ Fs, C.colWeight n S' k t ≤ Wb) →
      (∀ k ∈ S', ∀ l ∈ S', |P.compE n S' k l t| ≤
        Kx * γ * C.colWeight n S' k t * C.colWeight n S' l t) →
      ∀ k ∈ Fs, ∀ l ∈ Fs, ∀ (hk : k ∈ S') (hl : l ∈ S'),
        |P.chargeMat n S' t ⟨k, hk⟩ ⟨l, hl⟩| ≤ Λc * L := by
    intro S' hS' Kx hKx hW hE k hkF l hlF hk hl
    rw [chargeMat_apply']
    have hE' := hEb S' Kx hKx k hkF l hlF (hW k hkF) (hW l hlF) (hE k hk l hl)
    have hcf := hCfn t ht k hkF
    split_ifs with hkl
    · calc |-P.compF n k t + P.compE n S' k l t| ≤ |P.compF n k t| + |P.compE n S' k l t| := by
            rw [← abs_neg (P.compF n k t)]; exact abs_add_le _ _
        _ ≤ |Cf| * L + L := by gcongr; exact hcf.trans (by gcongr; exact le_abs_self _)
        _ ≤ Λc * L := by simp only [Λc]; nlinarith [abs_nonneg Cb]
    · have hc := hcc t htP k (edge_fastSites_subset hkF) l (edge_fastSites_subset hlF) hkl
      have hKkl := hCff k hkF l hlF hkl
      have hKn := besselK0_nonneg (Real.exp t * C.dist n k l)
      have h1 : |P.compC n k l t| ≤ 2 * (|Cb| * L) := by
        have : besselK0 (Real.exp t * C.dist n k l) ≤ |Cb| * L :=
          hKkl.trans (by gcongr; exact le_abs_self _)
        rw [abs_le] at hc ⊢
        constructor <;> nlinarith
      calc |P.compC n k l t + P.compE n S' k l t| ≤ |P.compC n k l t| + |P.compE n S' k l t| :=
            abs_add_le _ _
        _ ≤ 2 * (|Cb| * L) + L := by gcongr
        _ ≤ Λc * L := by simp only [Λc]; nlinarith [abs_nonneg Cf, abs_nonneg Cb]
  have hKSc : |KS| ≤ Kc := by have := abs_nonneg KF; simp only [Kc]; linarith
  have hKFc : |KF| ≤ Kc := by have := abs_nonneg KS; simp only [Kc]; linarith
  -- `M_F + κ ≥ 0`
  have hpsd : ∀ d : Fs → ℝ, 0 ≤ ∑ k : Fs, ∑ l : Fs, d k * P.chargeMat n Fs t k l * d l +
      κ * ∑ k : Fs, d k ^ 2 := by
    intro d
    refine form_add_nonneg_of_entry _ (Λ₀ := Λc * L) (fun k l => ?_) ?_ hκ.le d
    · exact hentry Fs edge_fastSites_subset KF hKFc hWfF (fun k hk l hl => hKFn t htP k hk l hl)
        k k.2 l l.2 k.2 l.2
    · rw [Fintype.card_coe]
      have : N * (Λc * L) ≤ q * (Λc * L) := by
        apply mul_le_mul_of_nonneg_right hNq; simp only [Λc]; positivity
      have : q * (Λc * L) ≤ κ / 2 := by
        simp only [κ]; nlinarith [mul_nonneg (mul_nonneg hq0 (show 0 ≤ Λc by simp only [Λc]; positivity)) hL0.le]
      linarith
  have hβ : ∀ f ∈ Fs, boost P b₀ n f = κ * chargeWeight (P.hyp.μ n) f f := fun f _ => by
    simp only [boost, κ, L]
  -- the Schur bound with the edge test charges
  have hsw : 0 < P.sw n i := hG.sw_pos (Finset.mem_insert_self i Fs)
  set M := matFull P n S t
  have hMsym : ∀ k l, M k l = M l k := by
    intro k l
    simp only [M, matFull]
    by_cases h : k ∈ S ∧ l ∈ S
    · rw [dif_pos h, dif_pos ⟨h.2, h.1⟩]
      have := hG.isHermitian
      have h2 := congrFun (congrFun this ⟨l, h.2⟩) ⟨k, h.1⟩
      simp only [Matrix.conjTranspose_apply, star_trivial] at h2
      exact h2
    · rw [dif_neg h, dif_neg (fun h' => h ⟨h'.2, h'.1⟩)]
  set δ := Kc * γ * Wb
  have hm : ∀ f ∈ Fs, K f / 2 - δ * σ ≤ M f i := by
    intro f hf
    have hfi : f ≠ i := fun h => hiF (h ▸ hf)
    have hfS : f ∈ S := Finset.mem_insert_of_mem hf
    have hiS : i ∈ S := Finset.mem_insert_self i Fs
    simp only [M, matFull, dif_pos (And.intro hfS hiS)]
    rw [chargeMat_apply', if_neg hfi]
    have hc := hcc t htP f (edge_fastSites_subset hf) i (edge_childSites_subset hi) hfi
    have hKfi : besselK0 (Real.exp t * C.dist n f i) = K f := by
      simp only [K, ShallowCells.dist, norm_sub_rev]
    rw [hKfi] at hc
    have hE := hKSn t htP f hfS i hiS
    rw [hWi] at hE
    have hE' : |P.compE n S f i t| ≤ δ * σ := by
      refine hE.trans ?_
      have hW := hWf f hf
      have hW0 := colWeight_nonneg' (C := C) n S f t
      calc KS * γ * C.colWeight n S f t * σ ≤ |KS| * γ * C.colWeight n S f t * σ := by
            gcongr; exact le_abs_self _
        _ ≤ Kc * γ * Wb * σ := by gcongr
    rw [abs_le] at hc hE'
    linarith [hK0 f]
  have hFF : ∀ f ∈ Fs, ∀ g ∈ Fs, |M f g| ≤ Λc * L := by
    intro f hf g hg
    rw [show M f g = _ from dif_pos (And.intro (Finset.mem_insert_of_mem hf)
      (Finset.mem_insert_of_mem hg))]
    exact hentry S hSsub KS hKSc hWf (fun k hk l hl => hKSn t htP k hk l hl) f hf g hg _ _
  have hΛ : N * (Λc * L) ≤ κ / 2 := by
    have h1 : N * (Λc * L) ≤ q * (Λc * L) := by
      apply mul_le_mul_of_nonneg_right hNq; simp only [Λc]; positivity
    have : q * (Λc * L) ≤ κ / 2 := by
      simp only [κ]; nlinarith [mul_nonneg (mul_nonneg hq0 (show 0 ≤ Λc by simp only [Λc]; positivity)) hL0.le]
    linarith
  have halg := edge_gain_algebra Fs hiF M hMsym K (fun f _ => hK0 f) hsw hκ hFF hΛ hm hgb
  set c := edgeCharges i M (P.sw n i) κ
  have hc : c i = P.sw n i := by simp [c, edgeCharges]
  have hschur := compScalar_fastElim_ge hGFt hG hiF hYt hβ hpsd hD c hc
  rw [sum_chargeMat_eq, show (chargeWeight (P.hyp.μ n) i i)⁻¹ = (P.sw n i ^ 2)⁻¹ by
    rw [EdgeSchur.sw_sq]] at hschur
  -- the diagonal
  have hii : M i i = -P.compF n i t + P.compE n S i i t := by
    rw [show M i i = _ from dif_pos (And.intro (Finset.mem_insert_self i Fs)
      (Finset.mem_insert_self i Fs)), chargeMat_apply', if_pos rfl]
  have hEii : P.compE n S i i t ≤ |KS| * γ * σ ^ 2 := by
    have h := hKSn t htP i (Finset.mem_insert_self i Fs) i (Finset.mem_insert_self i Fs)
    rw [hWi] at h
    have := (le_abs_self _).trans h
    calc _ ≤ KS * γ * σ * σ := this
      _ ≤ |KS| * γ * σ * σ := by gcongr; exact le_abs_self _
      _ = _ := by ring
  have hσK : ∑ f ∈ Fs, K f ^ 2 ≤ σ ^ 2 := by
    simp only [σ]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun f _ => hK0 f
  have hmark : markScalar P E y b₀ n i t = compScalar (chargeWeight (P.hyp.μ n) i i)
      (P.hyp.w n i) (fastElim (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) Fs i i t) := rfl
  rw [hmark]
  refine le_trans ?_ (halg.trans hschur)
  rw [hii]
  -- `σ²/(32(N+1)κ) - E_ii ≥ ΣK²/(64(q+1)b₀L)`
  have hE2 : |KS| * γ * σ ^ 2 ≤ σ ^ 2 / (64 * (N + 1) * b₀ * L) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hgc (sq_nonneg σ)
    nlinarith
  have h1 : (64 * ((F.q : ℝ) + 1) * b₀)⁻¹ / L * ∑ f ∈ Fs, K f ^ 2 ≤
      σ ^ 2 / (64 * (N + 1) * b₀ * L) := by
    calc (64 * (q + 1) * b₀)⁻¹ / L * ∑ f ∈ Fs, K f ^ 2
        ≤ (64 * (N + 1) * b₀ * L)⁻¹ * σ ^ 2 := by
          rw [div_eq_mul_inv, mul_comm ((64 * (q + 1) * b₀)⁻¹) L⁻¹, ← mul_inv]
          apply mul_le_mul _ hσK (Finset.sum_nonneg fun f _ => sq_nonneg _) (by positivity)
          apply inv_anti₀ (by positivity)
          rw [mul_comm L]
          gcongr
      _ = _ := by rw [div_eq_inv_mul]
  have h2 : σ ^ 2 / (64 * (N + 1) * b₀ * L) * 2 = σ ^ 2 / (32 * (N + 1) * κ) := by
    simp only [κ]; field_simp; ring
  simp only [K] at h1 hE2
  linarith

end ChildData

end LTFixedRank
