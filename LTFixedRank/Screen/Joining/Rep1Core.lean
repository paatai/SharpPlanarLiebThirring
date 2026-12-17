import LTFixedRank.Screen.Joining.WellFields
import LTFixedRank.Screen.Joining.Scattering
import LTFixedRank.Screen.Joining.RowPath

/-!
# `(rep1)` at a fixed configuration

The deterministic core of `rep1`: wells `W_i` in discs `D_i = closedBall (x₀ i) (A i)`, balls
`U_i = ball (x₀ i) (r i)` with `16 A_i ≤ r_i ≤ 1`, `4 r_i ≤ |x_i - x_j|`,
`2 r_i + A_j ≤ |x_i - x_j|`, the margin hypotheses `MarginHyp`, the single-well point formula with
error `ε` and the incident-field formula with error `η` at radius `r_i`. For a fixed exterior
`y`, the incident fields `h_i = G * (T_i ψ_y)` satisfy the scattering system (`scatterHyp_at`),
and `(rep1)` follows from `rep1_of_scattering`.
-/

open MeasureTheory Set Filter Real Metric Matrix
open scoped ENNReal Topology

noncomputable section

namespace LTFixedRank

/-- The near-centre constant `b_j ≤ C₁ K_ij` on `U_i`. -/
def nearC : ℝ := CsubK * Real.exp 1

/-- The row constant of `(rowpath)`. -/
def rowC (m : ℕ) : ℝ := 6 * C3g * m

/-- The weighted inverse constant. -/
def invC (m : ℕ) (δ : ℝ) : ℝ := marginConst m δ (rowC m)

lemma nearC_nonneg : 0 ≤ nearC := by unfold nearC; have := CsubK_pos; positivity
lemma rowC_nonneg (m : ℕ) : 0 ≤ rowC m := by unfold rowC; have := C3g_pos; positivity

variable {m : ℕ}

/-- The interaction matrix `K_ij = K(|x_i - x_j|)` (`i ≠ j`), `K_ii = 0`. -/
def kMat (x₀ : Fin m → Plane) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => if i = j then 0 else besselK0 ‖x₀ i - x₀ j‖

/-- Geometry of the discs and the balls at a fixed configuration. -/
structure DiscGeom (x₀ : Fin m → Plane) (A r : Fin m → ℝ) : Prop where
  A_pos : ∀ i, 0 < A i
  r0 : ∀ i, 16 * A i ≤ r i
  r1 : ∀ i, r i ≤ 1
  rsep : ∀ i j, i ≠ j → 4 * r i ≤ ‖x₀ i - x₀ j‖
  Dsep : ∀ i j, i ≠ j → 2 * r i + A j ≤ ‖x₀ i - x₀ j‖

namespace DiscGeom

variable {x₀ : Fin m → Plane} {A r : Fin m → ℝ} (G : DiscGeom x₀ A r)
include G

lemma r_pos (i : Fin m) : 0 < r i := by linarith [G.A_pos i, G.r0 i]

/-- Points of a disc `D_l` are at distance `≥ 2 r_i` from `x_i`. -/
lemma disc_far {i l : Fin m} (hil : i ≠ l) {w : Plane} (hw : ‖w - x₀ l‖ ≤ A l) :
    2 * r i ≤ ‖w - x₀ i‖ := by
  have h := G.Dsep i l hil
  have : ‖x₀ i - x₀ l‖ ≤ ‖w - x₀ i‖ + ‖w - x₀ l‖ := by
    calc ‖x₀ i - x₀ l‖ = ‖(w - x₀ l) - (w - x₀ i)‖ := by congr 1; abel
      _ ≤ ‖w - x₀ l‖ + ‖w - x₀ i‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  linarith

/-- Points of `U_i` are at distance `≥ r_i` from the disc `D_l`, `l ≠ i`. -/
lemma ball_far {i l : Fin m} (hil : i ≠ l) {x w : Plane} (hx : x ∈ ball (x₀ i) (r i))
    (hw : ‖w - x₀ l‖ ≤ A l) : r i ≤ ‖x - w‖ := by
  have h := G.disc_far hil hw
  rw [mem_ball, dist_eq_norm] at hx
  have : ‖w - x₀ i‖ ≤ ‖x - w‖ + ‖x - x₀ i‖ := by
    calc ‖w - x₀ i‖ = ‖(x - x₀ i) - (x - w)‖ := by congr 1; abel
      _ ≤ ‖x - x₀ i‖ + ‖x - w‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  linarith

/-- Points of `U_i` lie outside every other disc, at distance `> A_j` from its centre. -/
lemma ball_out {i j : Fin m} (hij : i ≠ j) {x : Plane} (hx : x ∈ ball (x₀ i) (r i)) :
    A j < ‖x - x₀ j‖ := by
  have h := G.Dsep i j hij
  rw [mem_ball, dist_eq_norm] at hx
  have : ‖x₀ i - x₀ j‖ ≤ ‖x - x₀ j‖ + ‖x - x₀ i‖ := by
    calc ‖x₀ i - x₀ j‖ = ‖(x - x₀ j) - (x - x₀ i)‖ := by congr 1; abel
      _ ≤ ‖x - x₀ j‖ + ‖x - x₀ i‖ := norm_sub_le _ _
  linarith [G.r_pos i]

/-- Separation of distinct discs. -/
lemma disc_gap {j l : Fin m} (hjl : j ≠ l) {z w : Plane} (hz : ‖z - x₀ j‖ ≤ A j)
    (hw : ‖w - x₀ l‖ ≤ A l) : r j ≤ ‖z - w‖ := by
  have h := G.disc_far hjl hw
  have : ‖w - x₀ j‖ ≤ ‖z - w‖ + ‖z - x₀ j‖ := by
    calc ‖w - x₀ j‖ = ‖(z - x₀ j) - (z - w)‖ := by congr 1; abel
      _ ≤ ‖z - x₀ j‖ + ‖z - w‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  linarith [G.r0 j, G.A_pos j]

lemma A_le_dist {i j : Fin m} (hij : i ≠ j) : A j ≤ ‖x₀ i - x₀ j‖ := by
  linarith [G.Dsep i j hij, G.r_pos i]

end DiscGeom

/-- Sources of `srcPart W s y` lie in the discs of `s`. -/
lemma srcPart_ne_zero {W : Fin m → Plane → ℝ} {s : Finset (Fin m)} {y z : Plane}
    (hz : srcPart W s y z ≠ 0) : ∃ l ∈ s, W l z ≠ 0 := by
  simp only [srcPart] at hz
  have hT : (∑ l ∈ s, W l) z ≠ 0 := fun h => hz (by rw [h, zero_mul])
  rw [Finset.sum_apply] at hT
  exact Finset.exists_ne_zero_of_sum_ne_zero hT

lemma continuousOn_besselK0_dist {U : Set Plane} {c : Plane} (hU : ∀ x ∈ U, 0 < ‖x - c‖) :
    ContinuousOn (fun x => besselK0 ‖x - c‖) U := fun x hx =>
  (ContinuousAt.comp (g := besselK0) (f := fun x : Plane => ‖x - c‖)
    (continuousAt_besselK0 (hU x hx))
    ((continuous_id.sub continuous_const).norm.continuousAt)).continuousWithinAt

section AtY

variable {γ : ℝ} {W : Fin m → Plane → ℝ} {x₀ : Fin m → Plane} {A τ r : Fin m → ℝ}
  {J₀ : Matrix (Fin m) (Fin m) ℝ} {δ ε₀ ε η : ℝ}

/-- **The scattering system at a fixed exterior point `y`.** -/
theorem scatterHyp_at (H : WellHyp γ W x₀ A) (G : DiscGeom x₀ A r)
    (hM : MarginHyp τ (fun i => besselK0 (A i)) (kMat x₀) J₀ δ ε₀) (hτ1 : ∀ i, 1 ≤ τ i)
    (hε : 0 ≤ ε) (hη : 0 ≤ η) {y : Plane} (hy : ∀ j, A j < ‖y - x₀ j‖)
    (hyint : Integrable (fun z => (∑ i, W i) z * resolventKernel (∑ i, W i) 1 z y))
    (hyfield : ∀ j, ∀ᵐ x,
        Integrable (fun z => freeKernel 1 (x - z) * (∑ i, W i) z *
          resolventKernel (∑ i, W i) 1 z y) ∧
        psiField W y x = besselK0 ‖x - y‖ + ∑ l, fieldOf (srcPart W {l} y) x ∧
        fieldOf (srcPart W {j} y) x = 2 * π * resolventKernel (W j) 1 x y - besselK0 ‖x - y‖ +
          scattered (W j) 1 (fieldOf (srcPart W (Finset.univ.erase j) y)) x)
    (hypoint : ∀ j, ∀ᵐ x, A j ≤ ‖x - x₀ j‖ →
      |2 * π * resolventKernel (W j) 1 x y - besselK0 ‖x - y‖ +
          besselK0 ‖x - x₀ j‖ * besselK0 ‖y - x₀ j‖ / τ j| ≤
        ε * besselK0 ‖x - x₀ j‖ * besselK0 ‖y - x₀ j‖ / τ j)
    (hscatter : ∀ i, ∀ f : Plane → ℝ, Integrable f → HasCompactSupport f →
      (∀ z, f z ≠ 0 → r i ≤ ‖z - x₀ i‖) → ∀ M : ℝ,
      (∀ x, ‖x - x₀ i‖ < r i → |∫ z, freeKernel 1 (x - z) * f z| ≤ M) →
      ∀ᵐ x ∂volume, A i ≤ ‖x - x₀ i‖ →
        |scattered (W i) 1 (fun y => ∫ z, freeKernel 1 (y - z) * f z) x +
            besselK0 ‖x - x₀ i‖ * (∫ z, freeKernel 1 (x₀ i - z) * f z) / τ i| ≤
          η * besselK0 ‖x - x₀ i‖ * M / τ i) :
    ScatterHyp τ (fun j => besselK0 ‖y - x₀ j‖) (kMat x₀) (fun i => ball (x₀ i) (r i)) x₀
      (fun j x => besselK0 ‖x - x₀ j‖) (fun i => fieldOf (srcPart W (Finset.univ.erase i) y))
      nearC (rowC m) (invC m δ) ε η := by
  have hβpos : ∀ j, 0 < besselK0 ‖y - x₀ j‖ := fun j => besselK0_pos (lt_trans (G.A_pos j) (hy j))
  have hrow : ∀ i, ∑ j, kMat x₀ i j * besselK0 ‖y - x₀ j‖ / τ j ≤ rowC m * besselK0 ‖y - x₀ i‖ := by
    intro i
    have := rowpath_sum_ite_le G.A_pos (fun i j hij => G.A_le_dist hij)
      hτ1 (fun j => hM.B_le j) (fun j => (hy j).le) i
    simpa [kMat, rowC, Fintype.card_fin] using this
  -- the sources of `h_i` and their properties
  have hsrc_int : ∀ s, Integrable (srcPart W s y) := fun s => H.src_integrable_of hyint s
  have hsrc_far : ∀ i, ∀ x ∈ ball (x₀ i) (r i), ∀ z,
      srcPart W (Finset.univ.erase i) y z ≠ 0 → r i ≤ ‖x - z‖ := by
    intro i x hx z hz
    obtain ⟨l, hl, hl0⟩ := srcPart_ne_zero hz
    exact G.ball_far (Finset.ne_of_mem_erase hl).symm hx (H.supp l z hl0)
  have hsrc_out : ∀ i z, srcPart W (Finset.univ.erase i) y z ≠ 0 → r i ≤ ‖z - x₀ i‖ := by
    intro i z hz
    obtain ⟨l, hl, hl0⟩ := srcPart_ne_zero hz
    have := G.disc_far (Finset.ne_of_mem_erase hl).symm (H.supp l z hl0)
    linarith [G.r_pos i]
  have hsrc_cpt : ∀ s, HasCompactSupport (srcPart W s y) := by
    intro s
    refine HasCompactSupport.intro (K := ⋃ l, closedBall (x₀ l) (A l))
      (isCompact_iUnion fun l => isCompact_closedBall _ _) fun z hz => ?_
    by_contra h
    obtain ⟨l, -, hl0⟩ := srcPart_ne_zero h
    exact hz (mem_iUnion.2 ⟨l, by rw [mem_closedBall, dist_eq_norm]; exact H.supp l z hl0⟩)
  refine
    { τ_pos := fun i => lt_of_lt_of_le one_pos (hτ1 i)
      β_nonneg := fun j => (hβpos j).le
      K_nonneg := fun i j => by unfold kMat; split_ifs; exacts [le_rfl, besselK0_nonneg _]
      K_diag := fun i => by simp [kMat]
      C₁_nonneg := nearC_nonneg
      C₂_nonneg := rowC_nonneg m
      C₃_nonneg := by
        unfold invC marginConst
        exact mul_nonneg (chConst_nonneg _ (by linarith [hM.δ_pos]) _)
          (Finset.sum_nonneg fun k _ => pow_nonneg (by linarith [rowC_nonneg m]) _)
      ε_nonneg := hε
      η_nonneg := hη
      ctr_mem := fun i => mem_ball_self (G.r_pos i)
      b_ctr := fun i j hij => by simp [kMat, hij]
      b_near := fun i j hij x hx => ⟨besselK0_nonneg _, by
        have hx' : ‖x - x₀ i‖ ≤ r i := by rw [mem_ball, dist_eq_norm] at hx; exact hx.le
        have hne : x₀ i ≠ x₀ j := fun h => by
          have h4 := G.rsep i j hij
          rw [h, sub_self, norm_zero] at h4
          linarith [G.r_pos i]
        have := besselK0_near_le (G.r_pos i).le (G.r1 i) (G.rsep i j hij) hne hx'
        simpa [kMat, hij, nearC] using this⟩
      row := hrow
      H_unit := isUnit_iff_ne_zero.2 hM.marginH_det_ne_zero
      inv := fun e s hs he i => by
        have := hM.abs_marginH_inv_mulVec_le (rowC_nonneg m) hrow hs he i
        simpa [invC, Fintype.card_fin] using this
      bdd := ?_
      rep := ?_ }
  · -- a priori bound
    refine ⟨∑ i, (2 * π)⁻¹ * besselK0 (r i) * (∫ z, |srcPart W (Finset.univ.erase i) y z|) /
      besselK0 ‖y - x₀ i‖, fun i x hx => ?_⟩
    have hb := abs_conv_le_of_sep (hsrc_int _) (G.r_pos i) (hsrc_far i x hx)
    have hnn : ∀ k, 0 ≤ (2 * π)⁻¹ * besselK0 (r k) *
        (∫ z, |srcPart W (Finset.univ.erase k) y z|) / besselK0 ‖y - x₀ k‖ := fun k => by
      have := besselK0_pos (G.r_pos k); have := hβpos k
      have : 0 ≤ ∫ z, |srcPart W (Finset.univ.erase k) y z| :=
        integral_nonneg fun z => abs_nonneg _
      positivity
    calc |fieldOf (srcPart W (Finset.univ.erase i) y) x|
        ≤ (2 * π)⁻¹ * besselK0 (r i) * ∫ z, |srcPart W (Finset.univ.erase i) y z| := hb
      _ = (2 * π)⁻¹ * besselK0 (r i) * (∫ z, |srcPart W (Finset.univ.erase i) y z|) /
            besselK0 ‖y - x₀ i‖ * besselK0 ‖y - x₀ i‖ := by
          field_simp [(hβpos i).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ i)) (hβpos i).le
  · intro lam hlam hv i
    set β : Fin m → ℝ := fun j => besselK0 ‖y - x₀ j‖
    set hh : Fin m → Plane → ℝ := fun i => fieldOf (srcPart W (Finset.univ.erase i) y)
    have hbpos : ∀ j ∈ Finset.univ.erase i, ∀ x ∈ ball (x₀ i) (r i), 0 < ‖x - x₀ j‖ :=
      fun j hj x hx => lt_trans (G.A_pos j) (G.ball_out (Finset.ne_of_mem_erase hj).symm hx)
    have hLc : ContinuousOn (fun x => |hh i x + ∑ j ∈ Finset.univ.erase i,
        besselK0 ‖x - x₀ j‖ * (β j + hh j (x₀ j)) / τ j|) (ball (x₀ i) (r i)) := by
      refine ContinuousOn.abs (ContinuousOn.add ?_ ?_)
      · exact continuousOn_conv_of_sep (hsrc_int _) (G.r_pos i) (hsrc_far i)
      · exact continuousOn_finsetSum _ fun j hj =>
          ((continuousOn_besselK0_dist (hbpos j hj)).mul continuousOn_const).div_const _
    have hRc : ContinuousOn (fun x => ∑ j ∈ Finset.univ.erase i,
        besselK0 ‖x - x₀ j‖ * ((ε + η * lam) * β j) / τ j) (ball (x₀ i) (r i)) :=
      continuousOn_finsetSum _ fun j hj =>
        ((continuousOn_besselK0_dist (hbpos j hj)).mul continuousOn_const).div_const _
    have hsc : ∀ j, ∀ᵐ x, A j ≤ ‖x - x₀ j‖ →
        |scattered (W j) 1 (hh j) x + besselK0 ‖x - x₀ j‖ * hh j (x₀ j) / τ j| ≤
          η * besselK0 ‖x - x₀ j‖ * (lam * β j) / τ j := fun j =>
      hscatter j (srcPart W (Finset.univ.erase j) y) (hsrc_int _) (hsrc_cpt _) (hsrc_out j)
        (lam * β j) (fun x hx => hv j x (by rw [mem_ball, dist_eq_norm]; exact hx))
    have hae : ∀ᵐ x, x ∈ ball (x₀ i) (r i) →
        |hh i x + ∑ j ∈ Finset.univ.erase i, besselK0 ‖x - x₀ j‖ * (β j + hh j (x₀ j)) / τ j| ≤
          ∑ j ∈ Finset.univ.erase i, besselK0 ‖x - x₀ j‖ * ((ε + η * lam) * β j) / τ j := by
      filter_upwards [ae_all_iff.2 hyfield, ae_all_iff.2 hypoint, ae_all_iff.2 hsc]
        with x hxf hxp hxs hxU
      have hsplit := H.fieldOf_srcPart_eq_sum (hxf i).1 (Finset.univ.erase i)
      have hcomb : hh i x + ∑ j ∈ Finset.univ.erase i,
          besselK0 ‖x - x₀ j‖ * (β j + hh j (x₀ j)) / τ j =
          ∑ j ∈ Finset.univ.erase i,
            ((2 * π * resolventKernel (W j) 1 x y - besselK0 ‖x - y‖ +
                besselK0 ‖x - x₀ j‖ * β j / τ j) +
              (scattered (W j) 1 (hh j) x + besselK0 ‖x - x₀ j‖ * hh j (x₀ j) / τ j)) := by
        simp only [hh]
        rw [hsplit, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [(hxf j).2.2]; ring
      rw [hcomb]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hout := (G.ball_out (Finset.ne_of_mem_erase hj).symm hxU).le
      have h1 := hxp j hout
      have h2 := hxs j hout
      calc _ ≤ |2 * π * resolventKernel (W j) 1 x y - besselK0 ‖x - y‖ +
                besselK0 ‖x - x₀ j‖ * β j / τ j| +
              |scattered (W j) 1 (hh j) x + besselK0 ‖x - x₀ j‖ * hh j (x₀ j) / τ j| :=
            abs_add_le _ _
        _ ≤ ε * besselK0 ‖x - x₀ j‖ * β j / τ j + η * besselK0 ‖x - x₀ j‖ * (lam * β j) / τ j :=
            add_le_add h1 h2
        _ = _ := by ring
    exact le_on_open_of_ae isOpen_ball hLc hRc hae

/-- **`(rep1)` at a fixed exterior `y`**: for a.e. exterior `x`,
`|ψ_y(x) - K(|x-y|) + Σ_j b_j(x) (H⁻¹ b(y))_j| ≤ (C₃C₂ + 1)(ε + ηΛ) Σ(x,y)`. -/
theorem rep1_at (H : WellHyp γ W x₀ A) (G : DiscGeom x₀ A r)
    (hM : MarginHyp τ (fun i => besselK0 (A i)) (kMat x₀) J₀ δ ε₀) (hτ1 : ∀ i, 1 ≤ τ i)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hq : nearC * rowC m * (invC m δ * rowC m + 1) * η ≤ 1 / 2)
    {y : Plane} (hy : ∀ j, A j < ‖y - x₀ j‖)
    (hyint : Integrable (fun z => (∑ i, W i) z * resolventKernel (∑ i, W i) 1 z y))
    (hypsi : ∀ᵐ x, psiField W y x = besselK0 ‖x - y‖ + ∑ l, fieldOf (srcPart W {l} y) x)
    (hyfield : ∀ j, ∀ᵐ x,
        Integrable (fun z => freeKernel 1 (x - z) * (∑ i, W i) z *
          resolventKernel (∑ i, W i) 1 z y) ∧
        psiField W y x = besselK0 ‖x - y‖ + ∑ l, fieldOf (srcPart W {l} y) x ∧
        fieldOf (srcPart W {j} y) x = 2 * π * resolventKernel (W j) 1 x y - besselK0 ‖x - y‖ +
          scattered (W j) 1 (fieldOf (srcPart W (Finset.univ.erase j) y)) x)
    (hypoint : ∀ j, ∀ᵐ x, A j ≤ ‖x - x₀ j‖ →
      |2 * π * resolventKernel (W j) 1 x y - besselK0 ‖x - y‖ +
          besselK0 ‖x - x₀ j‖ * besselK0 ‖y - x₀ j‖ / τ j| ≤
        ε * besselK0 ‖x - x₀ j‖ * besselK0 ‖y - x₀ j‖ / τ j)
    (hscatter : ∀ i, ∀ f : Plane → ℝ, Integrable f → HasCompactSupport f →
      (∀ z, f z ≠ 0 → r i ≤ ‖z - x₀ i‖) → ∀ M : ℝ,
      (∀ x, ‖x - x₀ i‖ < r i → |∫ z, freeKernel 1 (x - z) * f z| ≤ M) →
      ∀ᵐ x ∂volume, A i ≤ ‖x - x₀ i‖ →
        |scattered (W i) 1 (fun y => ∫ z, freeKernel 1 (y - z) * f z) x +
            besselK0 ‖x - x₀ i‖ * (∫ z, freeKernel 1 (x₀ i - z) * f z) / τ i| ≤
          η * besselK0 ‖x - x₀ i‖ * M / τ i) :
    ∀ᵐ x, (∀ j, A j < ‖x - x₀ j‖) →
      |psiField W y x - besselK0 ‖x - y‖ +
          ∑ j, besselK0 ‖x - x₀ j‖ *
            ((marginH τ (kMat x₀))⁻¹ *ᵥ fun l => besselK0 ‖y - x₀ l‖) j| ≤
        (invC m δ * rowC m + 1) * (ε + η * scatterConst nearC (rowC m) (invC m δ) ε) *
          ∑ j, besselK0 ‖x - x₀ j‖ * besselK0 ‖y - x₀ j‖ / τ j := by
  have SH := scatterHyp_at H G hM hτ1 hε hη hy hyint hyfield hypoint hscatter
  set Λ := scatterConst nearC (rowC m) (invC m δ) ε
  set β : Fin m → ℝ := fun j => besselK0 ‖y - x₀ j‖
  set hh : Fin m → Plane → ℝ := fun i => fieldOf (srcPart W (Finset.univ.erase i) y)
  have hΛ := SH.scattering_sup_le hq
  have hsc : ∀ j, ∀ᵐ x, A j ≤ ‖x - x₀ j‖ →
      |scattered (W j) 1 (hh j) x + besselK0 ‖x - x₀ j‖ * hh j (x₀ j) / τ j| ≤
        η * besselK0 ‖x - x₀ j‖ * (Λ * β j) / τ j := fun j =>
    hscatter j (srcPart W (Finset.univ.erase j) y) (H.src_integrable_of hyint _)
      (by
        refine HasCompactSupport.intro (K := ⋃ l, closedBall (x₀ l) (A l))
          (isCompact_iUnion fun l => isCompact_closedBall _ _) fun z hz => ?_
        by_contra h
        obtain ⟨l, -, hl0⟩ := srcPart_ne_zero h
        exact hz (mem_iUnion.2 ⟨l, by rw [mem_closedBall, dist_eq_norm]; exact H.supp l z hl0⟩))
      (fun z hz => by
        obtain ⟨l, hl, hl0⟩ := srcPart_ne_zero hz
        have := G.disc_far (Finset.ne_of_mem_erase hl).symm (H.supp l z hl0)
        linarith [G.r_pos j])
      (Λ * β j) (fun x hx => hΛ j x (by rw [mem_ball, dist_eq_norm]; exact hx))
  filter_upwards [hypsi, ae_all_iff.2 hyfield, ae_all_iff.2 hypoint, ae_all_iff.2 hsc]
    with x hxψ hxf hxp hxs hxout
  refine SH.rep1_of_scattering hq (bx := fun j => besselK0 ‖x - x₀ j‖)
    (fun j => besselK0_nonneg _) ?_
  have hcomb : psiField W y x - besselK0 ‖x - y‖ +
      ∑ j, besselK0 ‖x - x₀ j‖ * SH.amp j / τ j =
      ∑ j, ((2 * π * resolventKernel (W j) 1 x y - besselK0 ‖x - y‖ +
            besselK0 ‖x - x₀ j‖ * β j / τ j) +
          (scattered (W j) 1 (hh j) x + besselK0 ‖x - x₀ j‖ * hh j (x₀ j) / τ j)) := by
    rw [hxψ, add_sub_cancel_left, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hxf j).2.2]
    simp only [ScatterHyp.amp, hh, β]
    ring
  rw [hcomb]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h1 := hxp j (hxout j).le
  have h2 := hxs j (hxout j).le
  calc _ ≤ |2 * π * resolventKernel (W j) 1 x y - besselK0 ‖x - y‖ +
            besselK0 ‖x - x₀ j‖ * β j / τ j| +
          |scattered (W j) 1 (hh j) x + besselK0 ‖x - x₀ j‖ * hh j (x₀ j) / τ j| := abs_add_le _ _
    _ ≤ ε * besselK0 ‖x - x₀ j‖ * β j / τ j + η * besselK0 ‖x - x₀ j‖ * (Λ * β j) / τ j :=
        add_le_add h1 h2
    _ = _ := by ring

end AtY

/-- From "for a.e. `y`, for a.e. `x`" to a.e. on the product, through a measurable kernel. -/
theorem ae_prod_of_iter_kernel {Γ k : Plane → Plane → ℝ} (hk : Measurable (Function.uncurry k))
    (hΓk : (fun p : Plane × Plane => Γ p.1 p.2) =ᵐ[volume.prod volume] fun p => k p.1 p.2)
    {S : Set Plane} (hS : MeasurableSet S) {L R : Plane × Plane → ℝ} (hL : Measurable L)
    (hR : Measurable R)
    (h : ∀ᵐ y, ∀ᵐ x, x ∈ S → y ∈ S → |2 * π * Γ x y - L (x, y)| ≤ R (x, y)) :
    ∀ᵐ p ∂(volume.prod volume), p.1 ∈ S → p.2 ∈ S → |2 * π * Γ p.1 p.2 - L p| ≤ R p := by
  set E : Set (Plane × Plane) :=
    {p | p.1 ∈ S}ᶜ ∪ ({p | p.2 ∈ S}ᶜ ∪ {p | |2 * π * k p.1 p.2 - L p| ≤ R p}) with hE
  have hEm : MeasurableSet E := by
    refine ((measurable_fst hS).compl).union (((measurable_snd hS).compl).union ?_)
    exact measurableSet_le (((measurable_const.mul hk).sub hL).abs) hR
  have hmem : ∀ p, p ∈ E ↔ (p.1 ∈ S → p.2 ∈ S → |2 * π * k p.1 p.2 - L p| ≤ R p) := by
    intro p; simp only [hE, mem_union, mem_compl_iff, mem_setOf_eq, imp_iff_not_or]
  -- the iterated statement for `k`
  have hk2 : ∀ᵐ y, ∀ᵐ x, Γ x y = k x y := ae_ae_swap_prod hΓk
  have hiter : ∀ᵐ y, ∀ᵐ x, (x, y) ∈ E := by
    filter_upwards [h, hk2] with y hy hky
    filter_upwards [hy, hky] with x hx hkx
    rw [hmem]; intro h1 h2; rw [← hkx]; exact hx h1 h2
  -- swap to the product
  set E' : Set (Plane × Plane) := Prod.swap ⁻¹' E
  have hE'm : MeasurableSet E' := measurable_swap hEm
  have h' : ∀ᵐ q ∂(volume.prod volume), q ∈ E' :=
    (Measure.ae_prod_iff_ae_ae hE'm).2 (hiter.mono fun y hy => hy.mono fun x hx => hx)
  have hE : ∀ᵐ p ∂(volume.prod volume), p ∈ E := by
    have := (Measure.measurePreserving_swap (μ := (volume : Measure Plane))
      (ν := (volume : Measure Plane))).quasiMeasurePreserving.ae h'
    simpa [E'] using this
  filter_upwards [hE, hΓk] with p hp hpk
  intro h1 h2
  have := (hmem p).1 hp h1 h2
  rw [hpk]; exact this

attribute [local fun_prop] measurable_besselK0

lemma mem_exterior_iff {x₀ : Fin m → Plane} {A : Fin m → ℝ} {x : Plane} :
    x ∈ (⋃ i, closedBall (x₀ i) (A i))ᶜ ↔ ∀ i, A i < ‖x - x₀ i‖ := by
  simp only [mem_compl_iff, mem_iUnion, not_exists, mem_closedBall, dist_eq_norm, not_le]

lemma measurableSet_exterior (x₀ : Fin m → Plane) (A : Fin m → ℝ) :
    MeasurableSet (⋃ i, closedBall (x₀ i) (A i))ᶜ :=
  (MeasurableSet.iUnion fun i => measurableSet_closedBall).compl

section Core

variable {γ : ℝ} {W : Fin m → Plane → ℝ} {x₀ : Fin m → Plane} {A τ r : Fin m → ℝ}
  {J₀ : Matrix (Fin m) (Fin m) ℝ} {δ ε₀ ε η : ℝ}

/-- **`(rep1)` at a fixed configuration**, a.e. on pairs of exterior points. -/
theorem rep1_core (H : WellHyp γ W x₀ A) (G : DiscGeom x₀ A r)
    (hM : MarginHyp τ (fun i => besselK0 (A i)) (kMat x₀) J₀ δ ε₀) (hτ1 : ∀ i, 1 ≤ τ i)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hq : nearC * rowC m * (invC m δ * rowC m + 1) * η ≤ 1 / 2)
    (hpoint : ∀ j, ∀ᵐ p ∂(volume.prod volume), A j ≤ ‖p.1 - x₀ j‖ → A j ≤ ‖p.2 - x₀ j‖ →
      |2 * π * resolventKernel (W j) 1 p.1 p.2 - besselK0 ‖p.1 - p.2‖ +
          besselK0 ‖p.1 - x₀ j‖ * besselK0 ‖p.2 - x₀ j‖ / τ j| ≤
        ε * besselK0 ‖p.1 - x₀ j‖ * besselK0 ‖p.2 - x₀ j‖ / τ j)
    (hscatter : ∀ i, ∀ f : Plane → ℝ, Integrable f → HasCompactSupport f →
      (∀ z, f z ≠ 0 → r i ≤ ‖z - x₀ i‖) → ∀ M : ℝ,
      (∀ x, ‖x - x₀ i‖ < r i → |∫ z, freeKernel 1 (x - z) * f z| ≤ M) →
      ∀ᵐ x ∂volume, A i ≤ ‖x - x₀ i‖ →
        |scattered (W i) 1 (fun y => ∫ z, freeKernel 1 (y - z) * f z) x +
            besselK0 ‖x - x₀ i‖ * (∫ z, freeKernel 1 (x₀ i - z) * f z) / τ i| ≤
          η * besselK0 ‖x - x₀ i‖ * M / τ i) :
    ∀ᵐ p ∂(volume.prod volume), p.1 ∈ (⋃ i, closedBall (x₀ i) (A i))ᶜ →
      p.2 ∈ (⋃ i, closedBall (x₀ i) (A i))ᶜ →
      |2 * π * resolventKernel (∑ i, W i) 1 p.1 p.2 - besselK0 ‖p.1 - p.2‖ +
          ∑ j, besselK0 ‖p.1 - x₀ j‖ *
            ((marginH τ (kMat x₀))⁻¹ *ᵥ fun l => besselK0 ‖p.2 - x₀ l‖) j| ≤
        (invC m δ * rowC m + 1) * (ε + η * scatterConst nearC (rowC m) (invC m δ) ε) *
          ∑ j, besselK0 ‖p.1 - x₀ j‖ * besselK0 ‖p.2 - x₀ j‖ / τ j := by
  set Ω := (⋃ i, closedBall (x₀ i) (A i))ᶜ
  set c := (invC m δ * rowC m + 1) * (ε + η * scatterConst nearC (rowC m) (invC m δ) ε)
  set Hi := (marginH τ (kMat x₀))⁻¹
  set L : Plane × Plane → ℝ := fun p => besselK0 ‖p.1 - p.2‖ -
    ∑ j, besselK0 ‖p.1 - x₀ j‖ * (Hi *ᵥ fun l => besselK0 ‖p.2 - x₀ l‖) j
  set R : Plane × Plane → ℝ := fun p =>
    c * ∑ j, besselK0 ‖p.1 - x₀ j‖ * besselK0 ‖p.2 - x₀ j‖ / τ j
  have hL : Measurable L := by
    simp only [L, Matrix.mulVec, dotProduct]
    fun_prop
  have hR : Measurable R := by
    simp only [R]
    fun_prop
  obtain ⟨k, hk, hΓk, -⟩ := exists_measurable_resolventKernel (γ := γ) (u := 1) H.γ_pos
    (H.sum_memLp Finset.univ) (H.sum_integrable Finset.univ) (H.sum_meas Finset.univ)
    (H.sum_nonneg Finset.univ) one_pos H.gap
  have hiter : ∀ᵐ y, ∀ᵐ x, x ∈ Ω → y ∈ Ω →
      |2 * π * resolventKernel (∑ i, W i) 1 x y - L (x, y)| ≤ R (x, y) := by
    have hfr := H.ae_field_relation (g := r) G.r_pos
      (fun j l hjl z w hz hw => G.disc_gap hjl (H.supp j z hz) (H.supp l w hw))
    have hpts : ∀ j, ∀ᵐ y, ∀ᵐ x, A j ≤ ‖x - x₀ j‖ → A j ≤ ‖y - x₀ j‖ →
        |2 * π * resolventKernel (W j) 1 x y - besselK0 ‖x - y‖ +
            besselK0 ‖x - x₀ j‖ * besselK0 ‖y - x₀ j‖ / τ j| ≤
          ε * besselK0 ‖x - x₀ j‖ * besselK0 ‖y - x₀ j‖ / τ j := by
      intro j
      filter_upwards [ae_ae_swap_prod' (hpoint j)] with y hy
      filter_upwards [hy] with x hx
      exact hx
    filter_upwards [hfr, H.ae_psi_identity, ae_all_iff.2 hpts] with y hy1 hy2 hy3
    by_cases hyΩ : y ∈ Ω
    · have hy' : ∀ j, A j < ‖y - x₀ j‖ := mem_exterior_iff.1 hyΩ
      have hat := rep1_at H G hM hτ1 hε hη hq hy' hy1.1 hy2 hy1.2
        (fun j => (hy3 j).mono fun x hx hxA => hx hxA (hy' j).le) hscatter
      filter_upwards [hat] with x hx hxΩ _
      have := hx (mem_exterior_iff.1 hxΩ)
      simp only [psiField] at this
      simp only [L, R, Hi]
      have e : 2 * π * resolventKernel (∑ i, W i) 1 x y -
          (besselK0 ‖x - y‖ - ∑ j, besselK0 ‖x - x₀ j‖ *
            ((marginH τ (kMat x₀))⁻¹ *ᵥ fun l => besselK0 ‖y - x₀ l‖) j) =
          2 * π * resolventKernel (∑ i, W i) 1 x y - besselK0 ‖x - y‖ +
            ∑ j, besselK0 ‖x - x₀ j‖ *
              ((marginH τ (kMat x₀))⁻¹ *ᵥ fun l => besselK0 ‖y - x₀ l‖) j := by ring
      rw [e]; exact this
    · exact Eventually.of_forall fun x _ h => absurd h hyΩ
  have := ae_prod_of_iter_kernel hk hΓk (measurableSet_exterior x₀ A) hL hR hiter
  filter_upwards [this] with p hp h1 h2
  have := hp h1 h2
  simp only [L, R, Hi] at this
  have e : 2 * π * resolventKernel (∑ i, W i) 1 p.1 p.2 -
      (besselK0 ‖p.1 - p.2‖ - ∑ j, besselK0 ‖p.1 - x₀ j‖ *
        ((marginH τ (kMat x₀))⁻¹ *ᵥ fun l => besselK0 ‖p.2 - x₀ l‖) j) =
      2 * π * resolventKernel (∑ i, W i) 1 p.1 p.2 - besselK0 ‖p.1 - p.2‖ +
        ∑ j, besselK0 ‖p.1 - x₀ j‖ *
          ((marginH τ (kMat x₀))⁻¹ *ᵥ fun l => besselK0 ‖p.2 - x₀ l‖) j := by ring
  rw [e] at this; exact this

end Core

end LTFixedRank
