import LTFixedRank.Analysis.Dirichlet
import LTFixedRank.Cut.NextExterior.Counts

/-!
# The local Dirichlet gap of a compact component (paper, Section 5.4)

* `dirichlet_gap_of_eig_le`: if the `(N+1)`-st Birman–Schwinger eigenvalue of `W` is at most
  `1/4` at every momentum, then every `(N+1)`-dimensional subspace of `H¹₀(B(x₀, R))` contains
  `f ≠ 0` with `‖∇f‖² - ∫ W f² ≥ ‖f‖² / (16 R²)` (Poincaré on the disc and the Birman–Schwinger
  max–min at `v² = 1/(8R²)`).
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

namespace DirichletGap

variable {γ : ℝ} {W : Plane → ℝ}

/-- **The Dirichlet gap from the neutral bound.** -/
theorem dirichlet_gap_of_eig_le (hγ : 0 < γ) (hW : Admissible γ W) {N : ℕ} {x₀ : Plane} {R : ℝ}
    (hR : 0 < R) (heig : ∀ v > 0, eig (bsMul W v) (N + 1) ≤ 1 / 4)
    (F : Submodule ℝ H1) (hF : F ≤ H10 x₀ R) (hdim : Module.finrank ℝ F = N + 1) :
    ∃ f ∈ F, f ≠ 0 ∧ 1 / (16 * R ^ 2) * ‖toL2 f‖ ^ 2 ≤ ‖grad f‖ ^ 2 - formV W f f := by
  set v := Real.sqrt (1 / (8 * R ^ 2))
  have hv2 : v ^ 2 = 1 / (8 * R ^ 2) := Real.sq_sqrt (by positivity)
  have hv : 0 < v := Real.sqrt_pos.2 (by positivity)
  have hfe := heig v hv
  rw [eig_bsMul_eq_eig_bsAdd hγ hW.bsData hv] at hfe
  set F' : Submodule ℝ (H1u v) := F.map ((toH1 v).symm : H1 →ₗ[ℝ] H1u v)
  have hdim' : Module.finrank ℝ F' = N + 1 := by
    rw [← hdim]; exact LinearEquiv.finrank_map_eq (toH1 v).symm.toLinearEquiv F
  have hmin := (minRayleigh_le_eig (bsAdd W v) hdim').trans hfe
  obtain ⟨x0, hx0F, hx00⟩ := exists_ne_zero_of_finrank hdim' (by omega)
  have hne : Nonempty {x : H1u v // x ∈ F' ∧ x ≠ 0} := ⟨⟨x0, hx0F, hx00⟩⟩
  obtain ⟨⟨x, hxF, hx0⟩, hx⟩ := exists_lt_of_ciInf_lt (lt_of_le_of_lt hmin
    (by norm_num : (1 / 4 : ℝ) < 1 / 2))
  set f := toH1 v x
  have hfF : f ∈ F := by
    obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.1 hxF
    simpa [f] using hg
  have hf0 : f ≠ 0 := fun h => hx0 ((toH1 v).map_eq_zero_iff.1 h)
  have hf : formV W f f / innerU v f f < 1 / 2 := by
    have : rayleigh (bsAdd W v) x = formV W f f / innerU v f f := by
      rw [rayleigh, bsAdd_spec, norm_sq_H1u hv.ne']
    rw [← this]; exact hx
  refine ⟨f, hfF, hf0, ?_⟩
  have hpos : 0 < innerU v f f := by
    have := innerU_self_ge v f
    have h1 : 0 < ‖f‖ := norm_pos_iff.2 hf0
    have h2 : 0 < min 1 (v ^ 2) := lt_min one_pos (by positivity)
    nlinarith [mul_pos h2 (pow_pos h1 2)]
  rw [div_lt_iff₀ hpos, innerU_self] at hf
  have hP := poincare_H10 (hF hfF)
  rw [hv2] at hf
  have hG : 1 / (4 * R ^ 2) * ‖toL2 f‖ ^ 2 ≤ ‖grad f‖ ^ 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith
  have e : 1 / (16 * R ^ 2) * ‖toL2 f‖ ^ 2 =
      1 / 2 * (1 / (4 * R ^ 2) * ‖toL2 f‖ ^ 2) - 1 / 2 * (1 / (8 * R ^ 2) * ‖toL2 f‖ ^ 2) := by
    field_simp; ring
  rw [e]
  nlinarith

end DirichletGap

namespace FinalComponents

variable {j : ℕ} {T : OptSeq j} {m : ℕ} {V' : ℕ → Plane → ℝ} {Ω : ℕ → Set Plane} {npole : ℕ}
  {X : ℕ → Fin npole → Plane} {s : ℕ → Fin npole → ℝ}
  (Cm : FinalComponents T m V' Ω npole X s)

/-- The potential of component `c`: `W₀` restricted to its disc. -/
def compPot (n : ℕ) (c : Fin Cm.nc) : Plane → ℝ :=
  (closedBall (Cm.centre n c) (Cm.A n c)).indicator ((Ω n)ᶜ.indicator (V' n))

/-- The number of poles of component `c`. -/
def npc (c : Fin Cm.nc) : ℕ := (Finset.univ.filter fun l => Cm.comp l = c).card

/-- Eventually the component discs are pairwise disjoint. -/
theorem eventually_disjoint : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c c', c ≠ c' →
    Disjoint (closedBall (Cm.centre n c) (Cm.A n c)) (closedBall (Cm.centre n c') (Cm.A n c')) := by
  have h : ∀ c c' : Fin Cm.nc, ∀ᶠ n in (𝔘 : Filter ℕ), c ≠ c' →
      Disjoint (closedBall (Cm.centre n c) (Cm.A n c))
        (closedBall (Cm.centre n c') (Cm.A n c')) := by
    intro c c'
    by_cases hcc : c = c'
    · exact Eventually.of_forall fun _ h => absurd hcc h
    filter_upwards [(Cm.sep c c' hcc).eventually_gt_atTop 2] with n hn _
    have hA := Cm.A_pos n c
    have hA' := Cm.A_pos n c'
    have hmax : 0 < max (Cm.A n c) (Cm.A n c') := lt_max_of_lt_left hA
    rw [lt_div_iff₀ hmax] at hn
    refine closedBall_disjoint_closedBall ?_
    rw [dist_eq_norm]
    nlinarith [le_max_left (Cm.A n c) (Cm.A n c'), le_max_right (Cm.A n c) (Cm.A n c')]
  filter_upwards [Filter.eventually_all.2 fun c => Filter.eventually_all.2 fun c' => h c c']
    with n hn c c' hcc
  exact hn c c' hcc

theorem compPot_eq_sum {n : ℕ} (hdisj : ∀ c c', c ≠ c' →
    Disjoint (closedBall (Cm.centre n c) (Cm.A n c)) (closedBall (Cm.centre n c') (Cm.A n c')))
    (c : Fin Cm.nc) :
    Cm.compPot n c = ∑ l : {l : Fin npole // Cm.comp l = c}, Cm.cell n l := by
  funext x
  simp only [compPot]
  rw [Cm.cells_sum n, Finset.sum_apply]
  by_cases hx : x ∈ closedBall (Cm.centre n c) (Cm.A n c)
  · rw [Set.indicator_of_mem hx, Finset.sum_apply]
    rw [← Finset.sum_subtype (Finset.univ.filter fun l => Cm.comp l = c) (fun l => by simp)
      (fun l => Cm.cell n l x)]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl => ?_).symm
    by_contra h0
    have hin := Cm.cell_in n l x h0
    have hcl : Cm.comp l ≠ c := by simpa using hl
    exact Set.disjoint_left.1 (hdisj _ _ hcl) (mem_closedBall_iff_norm.2 hin) hx
  · rw [Set.indicator_of_notMem hx]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    by_contra h0
    have hin := Cm.cell_in n l.1 x h0
    rw [l.2] at hin
    exact hx (mem_closedBall_iff_norm.2 hin)

theorem eventually_cell_admissible :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, Admissible (T.γ n) (Cm.cell n l) := by
  obtain ⟨c, C, hc, hmass⟩ := Cm.poles.seed_mass
  filter_upwards [hmass] with n hmn l
  refine ⟨Cm.cell_measurable n l, Cm.cell_nonneg n l, Cm.cell_memLp n l, fun h0 => ?_⟩
  have hpos : (0 : ℝ≥0∞) < ∫⁻ x, ENNReal.ofReal (Cm.poles.seed n l x) :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.2 (mul_pos hc (T.γ_pos n))) (hmn l).1
  have hle : ∀ x, ENNReal.ofReal (Cm.poles.seed n l x) ≤ ENNReal.ofReal (Cm.cell n l x) := by
    intro x
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Cm.cell_eq n l, Pi.add_apply]
    linarith [Cm.poles.add_nonneg n l x]
  have h0' : ∫⁻ x, ENNReal.ofReal (Cm.cell n l x) = 0 := by
    have : (fun x => ENNReal.ofReal (Cm.cell n l x)) =ᵐ[volume] fun _ => 0 :=
      h0.mono fun x hx => by
        show ENNReal.ofReal (Cm.cell n l x) = 0
        rw [hx]; simp
    rw [lintegral_congr_ae this, lintegral_zero]
  exact absurd (h0' ▸ lintegral_mono hle) (not_le.2 hpos)

/-- **The uniform neutral bound**: eventually, at every momentum, the `(N_c + 1)`-st
Birman–Schwinger eigenvalue of component `c` is at most `1/4`. -/
theorem eig_compPot_le (c : Fin Cm.nc) : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ v > 0,
    eig (bsMul (Cm.compPot n c) v) (Cm.npc c + 1) ≤ 1 / 4 := by
  set ι := {l : Fin npole // Cm.comp l = c}
  set N := Fintype.card ι
  have hN : N = Cm.npc c := by
    simp only [N, ι, npc, Fintype.card_subtype]
  set δ : ℝ := 1 / (4 * ((N : ℝ) ^ 2 + 1))
  have hδ : 0 < δ := by positivity
  have hrank : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, ∀ u > 0,
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Cm.cell n l x * Cm.cell n l y *
        (freeKernel u (x - y) - freeKernelAt u (Cm.ρ n l)) ^ 2) ≤ ENNReal.ofReal (δ ^ 2) :=
    Filter.eventually_all.2 fun l => Cm.rank_one l (δ ^ 2) (by positivity)
  filter_upwards [Cm.eventually_disjoint, hrank, Cm.eventually_cell_admissible] with n hdisj hr hadm' v hv
  rw [Cm.compPot_eq_sum hdisj c, ← hN]
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h0 : (∑ l : ι, Cm.cell n l.1) = 0 := by simp
    rw [h0]
    have hz : bsMul (0 : Plane → ℝ) v = 0 := by
      refine kernelOp_eq_of_ae_eq 0 fun f => Eventually.of_forall fun x => ?_
      simp [kernelApply, bsKernel]
    rw [hz]
    exact (eig_le_norm _ _).trans (by simp)
  · have hadm : ∀ l : ι, Admissible (T.γ n) (Cm.cell n l.1) := fun l => hadm' l.1
    have hdisjc : Pairwise fun l l' : ι =>
        Disjoint (Function.support (Cm.cell n l.1)) (Function.support (Cm.cell n l'.1)) :=
      fun l l' hll' => Cm.cells_disjoint n (fun h => hll' (Subtype.ext h))
    have hsum : Admissible (T.γ n) (∑ l : ι, Cm.cell n l.1) := by
      obtain ⟨l₀⟩ := hι
      refine ⟨by
          have := Finset.measurable_sum (f := fun l : ι => Cm.cell n l.1) Finset.univ
            fun l _ => (hadm l).1
          convert this using 1; ext x; simp,
        fun x => by rw [Finset.sum_apply]; exact Finset.sum_nonneg fun l _ => (hadm l).2.1 x,
        memLp_finsetSum' _ fun l _ => (hadm l).2.2.1, fun h0 => (hadm l₀).2.2.2 ?_⟩
      filter_upwards [h0] with x hx
      have hle : Cm.cell n l₀.1 x ≤ (∑ l : ι, Cm.cell n l.1) x := by
        rw [Finset.sum_apply]
        exact Finset.single_le_sum (f := fun l : ι => Cm.cell n l.1 x)
          (fun l _ => (hadm l).2.1 x) (Finset.mem_univ l₀)
      exact le_antisymm (hle.trans_eq hx) ((hadm l₀).2.1 x)
    have h := Counts.eig_union_le (T.γ_pos n) hv hδ.le (fun l : ι => Cm.cell n l.1) hadm hdisjc
      hsum Finset.univ (fun l => Cm.ρ n l.1) (fun l => Cm.ρ_pos n l.1)
      (fun l _ => hr l.1 v hv) (fun l hl => absurd (Finset.mem_univ l) hl)
    rw [Finset.card_univ] at h
    refine h.trans ?_
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    rw [show (N : ℝ) * (N * δ) = N ^ 2 / (4 * (N ^ 2 + 1)) by simp only [δ]; ring,
      div_le_iff₀ (by positivity)]
    nlinarith

end FinalComponents

end LTFixedRank
