import LTFixedRank.Tree.Terminal.Support
import LTFixedRank.Tree.Terminal.MatrixBounds
import LTFixedRank.Tree.Terminal.Residue
import LTFixedRank.Tree.Terminal.Circle

/-!
# The contour formula on one circle (paper §6.4)

For the circle of radius `R` about a cluster centre `x₀`, with the annulus
`U = {R - δ/2 < |z - x₀| < R + δ/2}` free of separate roots and `X_f` small on `U`:
* `det(-M)` has finitely many zeros in the closed disc, all inside (`circle_zeros_exist`);
* for any finite set of points containing those zeros,
  `Σ ord det(-M) · e^{rs} - Σ_{T} ord (Π f_i) · e^{rs} = r (2πi)⁻¹ ∮ e^{rz} Σ_ν tr X_f^ν / ν`
  (`circle_formula`), where `T` is the set of separate roots of the cluster;
* `Σ_{s ∈ T} ord (Π f_i) · φ s = Σ_{i ∈ cluster} φ(ℓ_i)` (`sum_order_prod_sites`).
-/

open Complex Set Metric Matrix

noncomputable section

namespace LTFixedRank

attribute [local instance] Matrix.instL2OpNormedAddCommGroup Matrix.instL2OpNormedSpace
  Matrix.instL2OpNormedRing Matrix.instL2OpNormedAlgebra

variable {n : ℕ}

/-- The open annulus about the circle. -/
def annulus (x₀ : ℂ) (R δ : ℝ) : Set ℂ := {z | R - δ / 2 < ‖z - x₀‖ ∧ ‖z - x₀‖ < R + δ / 2}

lemma isOpen_annulus (x₀ : ℂ) (R δ : ℝ) : IsOpen (annulus x₀ R δ) := by
  have hc : Continuous fun z : ℂ => ‖z - x₀‖ := continuous_norm.comp (continuous_id.sub continuous_const)
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

lemma sphere_subset_annulus {x₀ : ℂ} {R δ : ℝ} (hδ : 0 < δ) : sphere x₀ R ⊆ annulus x₀ R δ :=
  fun z hz => by
    rw [mem_sphere, dist_eq_norm] at hz
    exact ⟨by linarith, by linarith⟩

lemma annulus_subset_ball {x₀ : ℂ} {R δ : ℝ} : annulus x₀ R δ ⊆ ball x₀ (R + δ / 2) :=
  fun z hz => by rw [mem_ball, dist_eq_norm]; exact hz.2

lemma differentiableOn_det_neg_chargeMatrix {f : Fin n → ℂ → ℂ} {c E : Fin n → Fin n → ℂ → ℂ}
    {V : Set ℂ} (hf : ∀ i, DifferentiableOn ℂ (f i) V) (hc : ∀ i j, DifferentiableOn ℂ (c i j) V)
    (hE : ∀ i j, DifferentiableOn ℂ (E i j) V) :
    DifferentiableOn ℂ (fun z => (-chargeMatrix f c E z).det) V := by
  apply differentiableOn_det
  intro i j
  have e : (fun z => (-chargeMatrix f c E z) i j) =
      fun z => -((if i = j then -f i z else c i j z) + E i j z) := by
    funext z; simp [chargeMatrix]
  rw [e]
  by_cases h : i = j
  · subst h; simp only [if_true]; exact (((hf i).neg).add (hE i i)).neg
  · simp only [h, if_false]; exact ((hc i j).add (hE i j)).neg

/-- `det(-M) ≠ 0` where all `f_i ≠ 0` and `X_f` is small. -/
lemma det_neg_ne_zero_of_small {f : Fin n → ℂ → ℂ} {c E : Fin n → Fin n → ℂ → ℂ} {z : ℂ} {μ : ℝ}
    (hf : ∀ i, f i z ≠ 0) (hμ : 0 ≤ μ) (hn2μ : (n : ℝ) ^ 2 * μ ≤ 1 / 2)
    (hX : ∀ i j, ‖chargeX f c E z i j‖ ≤ μ) : (-chargeMatrix f c E z).det ≠ 0 := by
  rw [det_neg_chargeMatrix f c E hf]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => hf i) ?_
  have hX' : ‖chargeX f c E z‖ ≤ 1 / 2 := by
    refine (l2_opNorm_le_of_entries _ hμ hX).trans ?_
    simpa using hn2μ
  rw [LogDet.det_one_sub_eq_exp (hX'.trans_lt (by norm_num))]
  exact Complex.exp_ne_zero _

/-- Hypotheses of one circle. -/
structure CircleHyp (f α : Fin n → ℂ → ℂ) (c E : Fin n → Fin n → ℂ → ℂ) (ℓ : Fin n → ℝ)
    (x₀ : ℂ) (R δ μ : ℝ) (Ω₀ : Set ℂ) (cl : Finset (Fin n)) : Prop where
  hδ : 0 < δ
  hRδ : δ ≤ R
  hΩ : IsOpen Ω₀
  hball : closedBall x₀ (R + δ / 2) ⊆ Ω₀
  hfα : ∀ i z, f i z = (z - ℓ i) * α i z
  hα_an : ∀ i, DifferentiableOn ℂ (α i) Ω₀
  hc_an : ∀ i j, DifferentiableOn ℂ (c i j) Ω₀
  hE_an : ∀ i j, DifferentiableOn ℂ (E i j) Ω₀
  hα0 : ∀ i, ∀ z ∈ Ω₀, α i z ≠ 0
  hin : ∀ i ∈ cl, ‖(ℓ i : ℂ) - x₀‖ ≤ R - δ
  hout : ∀ i ∉ cl, 4 * R ≤ ‖(ℓ i : ℂ) - x₀‖
  hμ : 0 ≤ μ
  hn2μ : (n : ℝ) ^ 2 * μ ≤ 1 / 2
  hXU : ∀ z ∈ annulus x₀ R δ, ∀ i j, ‖chargeX f c E z i j‖ ≤ μ

namespace CircleHyp

variable {f α : Fin n → ℂ → ℂ} {c E : Fin n → Fin n → ℂ → ℂ} {ℓ : Fin n → ℝ} {x₀ : ℂ}
  {R δ μ : ℝ} {Ω₀ : Set ℂ} {cl : Finset (Fin n)} (h : CircleHyp f α c E ℓ x₀ R δ μ Ω₀ cl)
include h

lemma hR : 0 < R := lt_of_lt_of_le h.hδ h.hRδ

lemma f_an : ∀ i, DifferentiableOn ℂ (f i) Ω₀ := fun i => by
  have : f i = fun z => (z - ℓ i) * α i z := funext (h.hfα i)
  rw [this]; exact (differentiableOn_id.sub_const _).mul (h.hα_an i)

lemma annulus_ne : ∀ i, ∀ z ∈ annulus x₀ R δ, z ≠ ℓ i := by
  intro i z hz hzi
  subst hzi
  obtain ⟨h1, h2⟩ := hz
  have := h.hδ
  have := h.hRδ
  by_cases hi : i ∈ cl
  · have := h.hin i hi; linarith
  · have := h.hout i hi; linarith

lemma annulus_sub : annulus x₀ R δ ⊆ Ω₀ :=
  annulus_subset_ball.trans (ball_subset_closedBall.trans h.hball)

lemma f_ne_annulus : ∀ i, ∀ z ∈ annulus x₀ R δ, f i z ≠ 0 := fun i z hz => by
  rw [h.hfα]
  exact mul_ne_zero (sub_ne_zero.2 (h.annulus_ne i z hz)) (h.hα0 i z (h.annulus_sub hz))

lemma hnμ : (n : ℝ) * μ ≤ 1 / 2 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · have : (n : ℝ) * μ ≤ (n : ℝ) ^ 2 * μ := by
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h2 : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) * μ :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) h.hμ
      nlinarith
    linarith [h.hn2μ]

lemma g_eq (z : ℂ) (hz : z ∈ annulus x₀ R δ) :
    (-chargeMatrix f c E z).det = (∏ i, f i z) * (1 - chargeX f c E z).det :=
  det_neg_chargeMatrix f c E fun i => h.f_ne_annulus i z hz

lemma X_norm_le (z : ℂ) (hz : z ∈ annulus x₀ R δ) : ‖chargeX f c E z‖ ≤ 1 / 2 := by
  refine (l2_opNorm_le_of_entries _ h.hμ (h.hXU z hz)).trans ?_
  simpa using h.hn2μ

lemma g_ne_sphere : ∀ z ∈ sphere x₀ R, (-chargeMatrix f c E z).det ≠ 0 := by
  intro z hz
  have hzU := sphere_subset_annulus h.hδ hz
  rw [h.g_eq z hzU]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => h.f_ne_annulus i z hzU) ?_
  rw [LogDet.det_one_sub_eq_exp ((h.X_norm_le z hzU).trans_lt (by norm_num))]
  exact Complex.exp_ne_zero _

/-- **Finitely many zeros in the disc.** -/
theorem circle_zeros_exist : ∃ S : Finset ℂ,
    (∀ z ∈ closedBall x₀ R, (-chargeMatrix f c E z).det = 0 → z ∈ S) ∧
    (∀ z ∈ S, z ∈ ball x₀ R) := by
  have hRR' : R < R + δ / 2 := by linarith [h.hδ]
  have hg := differentiableOn_det_neg_chargeMatrix (V := ball x₀ (R + δ / 2))
    (fun i => (h.f_an i).mono (ball_subset_closedBall.trans h.hball))
    (fun i j => (h.hc_an i j).mono (ball_subset_closedBall.trans h.hball))
    (fun i j => (h.hE_an i j).mono (ball_subset_closedBall.trans h.hball))
  exact exists_finset_zeros hRR' hg h.g_ne_sphere
    ⟨x₀ + R, by simp [abs_of_pos h.hR]⟩

/-- **The contour formula on one circle.** -/
theorem circle_formula (r : ℂ) (S : Finset ℂ)
    (hS : ∀ z ∈ closedBall x₀ R, (-chargeMatrix f c E z).det = 0 → z ∈ S)
    (hSb : ∀ z ∈ S, z ∈ ball x₀ R) :
    ∑ s ∈ S, (analyticOrderNatAt (fun z => (-chargeMatrix f c E z).det) s : ℂ) * exp (r * s) -
        ∑ s ∈ cl.image (fun i => (ℓ i : ℂ)),
          (analyticOrderNatAt (fun z => ∏ i, f i z) s : ℂ) * exp (r * s) =
      r * ((2 * Real.pi * I : ℂ)⁻¹ *
        ∮ z in C(x₀, R), exp (r * z) * LogDet.logDetSeries (chargeX f c E z)) := by
  have hRR' : R < R + δ / 2 := by linarith [h.hδ]
  have hsubΩ : ball x₀ (R + δ / 2) ⊆ Ω₀ := ball_subset_closedBall.trans h.hball
  have hg := differentiableOn_det_neg_chargeMatrix (V := ball x₀ (R + δ / 2))
    (fun i => (h.f_an i).mono hsubΩ) (fun i j => (h.hc_an i j).mono hsubΩ)
    (fun i j => (h.hE_an i j).mono hsubΩ)
  have hh : DifferentiableOn ℂ (fun z => ∏ i, f i z) (ball x₀ (R + δ / 2)) := by
    refine (DifferentiableOn.finsetProd (u := Finset.univ)
      fun i _ => (h.f_an i).mono hsubΩ).congr fun z _ => ?_
    simp [Finset.prod_apply]
  have hXd : ∀ i j, DifferentiableOn ℂ (fun z => chargeX f c E z i j) (annulus x₀ R δ) := by
    intro i j
    have e : (fun z => chargeX f c E z i j) = fun z =>
        ((if i = j then 0 else c i j z) + E i j z) / f i z := by
      funext z; simp [chargeX, chargeN]
    rw [e]
    refine DifferentiableOn.div ?_ ((h.f_an i).mono h.annulus_sub) (h.f_ne_annulus i)
    split_ifs
    · exact ((differentiableOn_const 0).add (h.hE_an i j)).mono h.annulus_sub
    · exact ((h.hc_an i j).add (h.hE_an i j)).mono h.annulus_sub
  have hT : ∀ z ∈ closedBall x₀ R, (∏ i, f i z) = 0 → z ∈ cl.image (fun i => (ℓ i : ℂ)) := by
    intro z hz h0
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h0
    have hzΩ : z ∈ Ω₀ := h.hball (closedBall_subset_closedBall (by linarith [h.hδ]) hz)
    rw [h.hfα] at hi
    have hzl : z = ℓ i := by
      rcases mul_eq_zero.1 hi with h1 | h1
      · exact sub_eq_zero.1 h1
      · exact absurd h1 (h.hα0 i z hzΩ)
    subst hzl
    by_cases hcl : i ∈ cl
    · exact Finset.mem_image_of_mem _ hcl
    · exfalso
      have := h.hout i hcl
      rw [mem_closedBall, dist_eq_norm] at hz
      linarith [h.hR]
  have hTb : ∀ z ∈ cl.image (fun i => (ℓ i : ℂ)), z ∈ ball x₀ R := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
    rw [mem_ball, dist_eq_norm]
    have := h.hin i hi
    linarith [h.hδ]
  exact LogDet.sum_exp_zeros_sub_sum_exp_zeros_logDet (θ := 1 / 2) r h.hR hRR' hg hh
    (isOpen_annulus x₀ R δ) (sphere_subset_annulus h.hδ) annulus_subset_ball
    (differentiableOn_matrix_of_entries hXd) (by norm_num) h.X_norm_le h.g_eq S _ hS hSb hT hTb

end CircleHyp

/-- **Orders of the product of separate scalars.** -/
theorem sum_order_prod_sites {B β C ε : ℝ} {f : Fin n → ℂ → ℂ} {ℓ : Fin n → ℝ}
    (hs : ∀ i, SiteHyp B β C ε (f i) (ℓ i)) (hβ : 0 < β) (hC : 0 < C) (hε : ε ≤ 1 / 4)
    (cl : Finset (Fin n)) (hcl : ∀ i j, (ℓ i : ℂ) = ℓ j → j ∈ cl → i ∈ cl)
    (hmem : ∀ i, (ℓ i : ℂ) ∈ openThin B β (min (β / 4) (1 / (8 * C)))) (φ : ℂ → ℂ) :
    ∑ s ∈ cl.image (fun i => (ℓ i : ℂ)),
        (analyticOrderNatAt (fun z => ∏ i, f i z) s : ℂ) * φ s = ∑ i ∈ cl, φ (ℓ i) := by
  classical
  have hord : ∀ s ∈ cl.image (fun i => (ℓ i : ℂ)),
      analyticOrderNatAt (fun z => ∏ i, f i z) s = ∑ i, if s = ℓ i then 1 else 0 := by
    intro s hs'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hs'
    have hy : min (β / 4) (1 / (8 * C)) ≤ β := (min_le_left _ _).trans (by linarith)
    have han : ∀ i ∈ Finset.univ, AnalyticAt ℂ (f i) (ℓ j) := fun i _ =>
      (hs i).an.analyticOnNhd (isOpen_termStrip B β) _ (openThin_subset_strip hy (hmem j))
    have hfin : ∀ i ∈ Finset.univ, analyticOrderAt (f i) (ℓ j) ≠ ⊤ := by
      intro i _
      rw [analyticOrderAt_site (hs i) hβ hC hε (hmem j)]
      split_ifs
      · exact ENat.one_ne_top
      · exact ENat.zero_ne_top
    rw [analyticOrderNatAt_prod Finset.univ han hfin]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact analyticOrderNatAt_site (hs i) hβ hC hε (hmem j)
  rw [Finset.sum_congr rfl fun s hs' => by rw [hord s hs']]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_mul, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq']
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hmem'
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hmem'
    exact hcl i j hji.symm hj
  · intro hi
    exact Finset.mem_image_of_mem _ hi

end LTFixedRank
