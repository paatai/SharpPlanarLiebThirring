import LTSmallExp.Comparison.TraceExp.ElimCountBasic
import LTSmallExp.Comparison.TraceExp.IndexBand
import LTSmallExp.Comparison.TraceExp.ElimTraceBand

/-!
# Section 10, the proof of (sch)

(paper, lines 1610–1660.) For almost every `x ∈ [−11d/20, 11d/20]`,
    `n_-(V; e^x) ≤ n_fast + |exc| + n_-(X_κ; e^x) + n_+(D(x) + Q(x) + J'(x) + S'(x))`:
(realform), the excess columns (one per column), the embedding (realform) ≤ (emb) and the
Haynsworth identity for (emb) give the bound with `n_≥(D(x) + H(x))` in place of `n_+`, where
`H = Q + J' + S'`. Off the finitely many poles `P_l` of `S'` on the real line the matrix `H(x)` is
real symmetric (`Q_symm`, `Q_conj` and the symmetries of `J'`, `S'` once `1 − K_{X_κ}(e^{2x})` is
invertible), and its real zeros of `det(D + H)` off `P_l` are countable: `det(D + H)` is
holomorphic off the poles and does not vanish in the upper half, where `Im(D + H) ≤ −y/2`. So
`n_≥ = n_+` almost everywhere.

The statements `elim_embedding`, `elim_haynsworth`, `elim_symm` and `elim_col` of `Elimination`
are passed as hypotheses of the types below. The poles `P_l`, the invertibility of
`1 − K_{X_κ}(e^{2z})` off them, the holomorphy of `H` and `Im(D + tH) ≤ −y/2` on the region of
the index identity come from `elim_band_analytic`, under the column bound of (col). The thresholds
`g₀, Kc, Cs` depend on `Cu, Cψ` only. `schUniform_of` gives `elim_sch_uniform`, and
`sch_of_uniform` the frozen `elim_sch`.
-/

open MeasureTheory Matrix Set Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (negCount formIndex)

namespace ElimSch

variable {N : ℕ}

/-- The real zeros of `det(D + H)` off the poles are countable, assuming only that `H` is
holomorphic off the poles and `Im(D + tH) ≤ −y/2` on the region of the index identity. -/
theorem countable_det_eq_zero_of {d : ℝ} {zm : Fin N → ℝ} {H : ℂ → Matrix (Fin N) (Fin N) ℂ}
    {P : Finset ℝ} (hd : 0 < d)
    (hdiff : DifferentiableOn ℂ H (bandRect d \ ((fun x : ℝ => (x : ℂ)) '' (P : Set ℝ))))
    (him : ∀ z ∈ upperRect d, |z.re| ≤ 13 / 20 * d → z.im ≤ 3 / 5 * d →
      ∀ t ∈ Icc (0 : ℝ) 1, ImLe (z.im / 2) (markDiag zm z + (t : ℂ) • H z)) :
    {x : ℝ | |x| < 13 / 20 * d ∧ x ∉ P ∧ (markDiag zm x + H x).det = 0}.Countable := by
  set Z := {x : ℝ | |x| < 13 / 20 * d ∧ x ∉ P ∧ (markDiag zm x + H x).det = 0}
  set F : ℂ → ℂ := fun z => (markDiag zm z + H z).det
  have hdet : DifferentiableOn ℂ F (bandRect d \ ((fun x : ℝ => (x : ℂ)) '' (P : Set ℝ))) :=
    differentiableOn_det_of_apply fun i j =>
      (differentiable_markDiag_apply zm i j).differentiableOn.add
        (differentiableOn_pi.1 (differentiableOn_pi.1 hdiff i) j)
  have hne1 : ∀ z ∈ idxRegion d, F z ≠ 0 := by
    intro z hz
    have h : ImLe (z.im / 2) (markDiag zm z + H z) := by
      simpa using him z (idxRegion_subset_upperRect hd hz) hz.1 hz.2.2 1 ⟨zero_le_one, le_rfl⟩
    exact h.det_ne_zero (half_pos hz.2.1)
  refine (HereditarilyLindelofSpace.isLindelof Z).countable_of_isDiscrete ?_
  rw [isDiscrete_iff_nhdsNE]
  intro x hx
  have hxU := ofReal_mem_dom hd (by linarith [hx.1] : |x| < 7 / 10 * d) hx.2.1
  have hFa : AnalyticAt ℂ F x := hdet.analyticAt ((isOpen_dom d P).mem_nhds hxU)
  have hne : ∀ᶠ z in 𝓝[≠] (x : ℂ), F z ≠ 0 := by
    rcases hFa.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have hγ : Tendsto (fun ε : ℝ => (x : ℂ) + ε * Complex.I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
        have hc : Continuous (fun ε : ℝ => (x : ℂ) + ε * Complex.I) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have h1 := hγ.eventually h
      have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, F ((x : ℂ) + ε * Complex.I) ≠ 0 := by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 3 / 5 * d by positivity)] with ε hε
        exact hne1 _ ⟨by simpa using hx.1.le, by simpa using hε.1, by simpa using hε.2.le⟩
      obtain ⟨ε, hε1, hε2⟩ := (h1.and h2).exists
      exact hε2 hε1
    · exact h
  have hmap : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(Complex.continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact fun h => hy (Complex.ofReal_injective h)
  rw [Filter.inf_principal_eq_bot]
  filter_upwards [hmap.eventually hne] with y hy hyZ
  exact hy hyZ.2.2

/-- A Hermitian complex matrix that is also symmetric has real entries. -/
theorem im_eq_zero_of_isHermitian {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hT : Aᵀ = A) (i j : Fin N) : (A i j).im = 0 := by
  have h1 : star (A j i) = A i j := hA.apply i j
  have h2 : A j i = A i j := by simpa using congrFun (congrFun hT i) j
  rw [h2] at h1
  exact Complex.conj_eq_iff_im.1 h1

/-- (sch) for one choice `P` and one family `D`, from the consumed statements at `(D, P)`. -/
theorem ae_sch_of {D : RealFormData N} {P : ElimChoice} {Cu : ℝ} (hD : D.Hyp Cu)
    (hemb : ∀ x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d),
      formIndex (Ici 0) (D.realForm (Finset.univ \ D.exc P) x) ≤
        formIndex (Ici 0) (D.embForm P x))
    (hhay : ∀ᵐ x : ℝ, x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d) →
      formIndex (Ici 0) (D.embForm P x) =
        negCount D.Xκ (Real.exp x) +
          formIndex (Ici 0) (Matrix.toBilin'
            ((markDiag D.zm x + (D.Q x + D.Jp P x + D.extS P x)).map Complex.re)))
    (hsymm : ∀ z ∈ bandRect D.d,
      (D.Jp P z)ᵀ = D.Jp P z ∧ D.Jp P (starRingEnd ℂ z) = (D.Jp P z)ᴴ ∧
      (IsUnit (1 - bsOpC D.Xκ (Complex.exp (2 * z))) →
        (D.extS P z)ᵀ = D.extS P z ∧ D.extS P (starRingEnd ℂ z) = (D.extS P z)ᴴ))
    {Pl : Finset ℝ}
    (hunit : ∀ z ∈ bandRect D.d \ ((fun x : ℝ => (x : ℂ)) '' (Pl : Set ℝ)),
      IsUnit (1 - bsOpC D.Xκ (Complex.exp (2 * z))))
    (hdiff : DifferentiableOn ℂ (fun z => D.Q z + D.Jp P z + D.extS P z)
      (bandRect D.d \ ((fun x : ℝ => (x : ℂ)) '' (Pl : Set ℝ))))
    (him : ∀ z ∈ upperRect D.d, |z.re| ≤ 13 / 20 * D.d → z.im ≤ 3 / 5 * D.d →
      ∀ t ∈ Icc (0 : ℝ) 1,
        ImLe (z.im / 2) (markDiag D.zm z + (t : ℂ) • (D.Q z + D.Jp P z + D.extS P z))) :
    ∀ᵐ x : ℝ, x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d) →
      negCount D.V (Real.exp x) ≤
        D.nFast + (D.exc P).card + negCount D.Xκ (Real.exp x) +
          posIdx (markDiag D.zm x + (D.Q x + D.Jp P x + D.extS P x)) := by
  have hd := hD.d_pos
  have hZ := countable_det_eq_zero_of hd hdiff him
  filter_upwards [hD.realform, hhay, hZ.ae_notMem volume,
    Pl.countable_toSet.ae_notMem volume] with x hrf hhx hxZ hxP hx
  have hxa : |x| ≤ 11 / 20 * D.d := abs_le.2 hx
  have hx7 : |x| < 7 / 10 * D.d := by linarith
  have hxb : (x : ℂ) ∈ bandRect D.d := ⟨by simpa using hx7, by simp; positivity⟩
  obtain ⟨hJT, hJc, hS⟩ := hsymm x hxb
  obtain ⟨hST, hSc⟩ := hS (hunit x (ofReal_mem_dom hd hx7 hxP))
  have hQc := hD.Q_conj x hxb
  rw [Complex.conj_ofReal] at hQc hJc hSc
  set A := markDiag D.zm x + (D.Q x + D.Jp P x + D.extS P x) with hAdef
  have hAH : A.IsHermitian := by
    refine (isHermitian_markDiag_ofReal D.zm x).add ?_
    show (D.Q x + D.Jp P x + D.extS P x)ᴴ = D.Q x + D.Jp P x + D.extS P x
    rw [conjTranspose_add, conjTranspose_add, ← hQc, ← hJc, ← hSc]
  have hAT : Aᵀ = A := by
    rw [hAdef, transpose_add, transpose_add, transpose_add, hD.Q_symm x hxb, hJT, hST, markDiag,
      diagonal_transpose]
  have hdet : A.det ≠ 0 := fun h0 => hxZ ⟨by linarith, hxP, h0⟩
  have hpos := formIndex_Ici_toBilin'_re_eq_posIdx hAH (im_eq_zero_of_isHermitian hAH hAT) hdet
  calc negCount D.V (Real.exp x)
      ≤ D.nFast + formIndex (Ici 0) (D.realForm Finset.univ x) := hrf hx
    _ ≤ D.nFast + ((D.exc P).card +
          formIndex (Ici 0) (D.realForm (Finset.univ \ D.exc P) x)) := by
        gcongr
        exact elim_excess_aux D P x
    _ ≤ D.nFast + ((D.exc P).card + formIndex (Ici 0) (D.embForm P x)) := by
        gcongr
        exact hemb x hx
    _ = D.nFast + (D.exc P).card + negCount D.Xκ (Real.exp x) + posIdx A := by
        rw [hhx hx, hpos]
        ring

/-- The type of `elim_embedding`. -/
def EmbeddingStatement : Prop :=
  ∀ Cu Cψ : ℝ, ∃ C₁' c₁' K₀ : ℝ, 0 < C₁' ∧ 0 < c₁' ∧
    ∀ (N : ℕ) (D : RealFormData N) (P : ElimChoice), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ →
      C₁' ≤ P.C₁ → 0 < P.c₁ → P.c₁ ≤ c₁' → K₀ ≤ D.K →
      ∀ x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d),
        formIndex (Ici 0) (D.realForm (Finset.univ \ D.exc P) x) ≤
          formIndex (Ici 0) (D.embForm P x)

/-- The type of `elim_haynsworth`, with all arguments explicit. -/
def HaynsworthStatement : Prop :=
  ∀ (N : ℕ) (D : RealFormData N) (P : ElimChoice) (Cu Cψ : ℝ), D.Hyp Cu →
    D.Cutoffs Cψ P.ψ P.χ →
    ∀ᵐ x : ℝ, x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d) →
      formIndex (Ici 0) (D.embForm P x) =
        negCount D.Xκ (Real.exp x) +
          formIndex (Ici 0) (Matrix.toBilin'
            ((markDiag D.zm x + (D.Q x + D.Jp P x + D.extS P x)).map Complex.re))

/-- The type of `elim_symm`. -/
def SymmStatement : Prop :=
  ∀ Cu Cψ : ℝ, ∃ g₀ : ℝ, 0 < g₀ ∧
    ∀ (N : ℕ) (D : RealFormData N) (P : ElimChoice), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ →
      D.g ≤ g₀ → ∀ z ∈ bandRect D.d,
        (D.Jp P z)ᵀ = D.Jp P z ∧ D.Jp P (starRingEnd ℂ z) = (D.Jp P z)ᴴ ∧
        (IsUnit (1 - bsOpC D.Xκ (Complex.exp (2 * z))) →
          (D.extS P z)ᵀ = D.extS P z ∧ D.extS P (starRingEnd ℂ z) = (D.extS P z)ᴴ)

/-- The type of `elim_col`. -/
def ColStatement : Prop :=
  ∀ Cu Cψ : ℝ, ∃ C c' g₀ K₀ : ℝ, 0 < C ∧ 0 < c' ∧ 0 < g₀ ∧
    ∀ (N : ℕ) (D : RealFormData N) (P : ElimChoice), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ →
      D.g ≤ g₀ → K₀ ≤ D.K → ∀ z ∈ bandRect D.d,
        (∀ i, ‖D.W₀ P i z‖ ^ 2 + ‖D.Bcol P i z‖ ^ 2 ≤ C * D.colBound i z) ∧
        ∀ c : Fin N → ℂ, ‖∑ i, c i • D.W₀ P i z‖ ^ 2 + ‖∑ i, c i • D.Bcol P i z‖ ^ 2 ≤
          C * Real.exp (-(c' * D.K)) * ∑ i, ‖c i‖ ^ 2

/-- The type of `elim_sch_uniform`. -/
def SchUniformStatement : Prop :=
  ∀ Cu Cψ : ℝ, ∃ C₁' c₁' : ℝ, 0 < C₁' ∧ 0 < c₁' ∧
    ∀ C₁ c₁ ε' : ℝ, C₁' ≤ C₁ → 0 < c₁ → c₁ ≤ c₁' → 0 < ε' → 2 * ε' < c₁ →
    ∃ g₀ Kc Cs : ℝ, 0 < g₀ ∧ 0 < Cs ∧
    ∀ P : ElimChoice, P.C₁ = C₁ → P.c₁ = c₁ → P.ε' = ε' →
    ∀ (N : ℕ) (D : RealFormData N), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ → D.Small g₀ Kc Cs →
      ∀ᵐ x : ℝ, x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d) →
        negCount D.V (Real.exp x) ≤
          D.nFast + (D.exc P).card + negCount D.Xκ (Real.exp x) +
            posIdx (markDiag D.zm x + (D.Q x + D.Jp P x + D.extS P x))

/-- The type of the frozen `elim_sch`. -/
def SchStatement : Prop :=
  ∀ Cu Cψ : ℝ, ∃ C₁' c₁' : ℝ, 0 < C₁' ∧ 0 < c₁' ∧
    ∀ P : ElimChoice, C₁' ≤ P.C₁ → 0 < P.c₁ → P.c₁ ≤ c₁' → 0 < P.ε' → 2 * P.ε' < P.c₁ →
    ∃ g₀ Kc Cs : ℝ, 0 < g₀ ∧ 0 < Cs ∧
    ∀ (N : ℕ) (D : RealFormData N), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ → D.Small g₀ Kc Cs →
      ∀ᵐ x : ℝ, x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d) →
        negCount D.V (Real.exp x) ≤
          D.nFast + (D.exc P).card + negCount D.Xκ (Real.exp x) +
            posIdx (markDiag D.zm x + (D.Q x + D.Jp P x + D.extS P x))

/-- (sch) with thresholds `g₀, Kc, Cs` depending on `Cu, Cψ` only. -/
theorem schUniform_of (hE : EmbeddingStatement) (hH : HaynsworthStatement)
    (hS : SymmStatement) (hC : ColStatement) : SchUniformStatement := by
  intro Cu Cψ
  obtain ⟨C₁e, c₁e, K₀e, hC₁e, hc₁e, hemb⟩ := hE Cu Cψ
  obtain ⟨g₀s, hg₀s, hsym⟩ := hS Cu Cψ
  obtain ⟨C, c', g₀c, K₀c, -, hc', hg₀c, hcol⟩ := hC Cu Cψ
  obtain ⟨g₀b, Kcb, Csb, hg₀b, hCsb, hband⟩ := elim_band_analytic Cu Cψ C c' hc'
  refine ⟨C₁e, c₁e, hC₁e, hc₁e, fun C₁ c₁ ε' hC₁ hc₁ hc₁' _ _ => ?_⟩
  refine ⟨min g₀b (min g₀s g₀c), max Kcb (max K₀e (max K₀c 0)), Csb,
    lt_min hg₀b (lt_min hg₀s hg₀c), hCsb, ?_⟩
  intro P hPC hPc _ N D hD hP hSm
  have hlog : 0 ≤ Real.log (1 / D.d) :=
    Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hD.d_pos).2 hD.d_le)
  have hKc : max Kcb (max K₀e (max K₀c 0)) ≤ D.K := by
    have h0 : 0 ≤ max Kcb (max K₀e (max K₀c 0)) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    nlinarith [hSm.K_ge]
  have hK₀e : K₀e ≤ D.K := (le_max_left _ _).trans ((le_max_right _ _).trans hKc)
  have hK₀c : K₀c ≤ D.K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hKc))
  have hg := hSm.g_le
  have hSm' : D.Small g₀b Kcb Csb :=
    ⟨hg.trans (min_le_left _ _),
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hSm.K_ge,
      hSm.Q_le, hSm.J₀_le⟩
  obtain ⟨Pl, hunit, hdiff, him⟩ := hband P N D hD hP hSm' fun z hz =>
    (hcol N D P hD hP (hg.trans ((min_le_right _ _).trans (min_le_right _ _))) hK₀c z hz).2
  exact ae_sch_of hD (hemb N D P hD hP (hPC ▸ hC₁) (hPc ▸ hc₁) (hPc ▸ hc₁') hK₀e)
    (hH N D P Cu Cψ hD hP)
    (hsym N D P hD hP (hg.trans ((min_le_right _ _).trans (min_le_left _ _)))) hunit hdiff him

/-- The frozen (sch) from the uniform one. -/
theorem sch_of_uniform (h : SchUniformStatement) : SchStatement := by
  intro Cu Cψ
  obtain ⟨C₁', c₁', hC₁', hc₁', h'⟩ := h Cu Cψ
  refine ⟨C₁', c₁', hC₁', hc₁', fun P hC hc hc' hε hεc => ?_⟩
  obtain ⟨g₀, Kc, Cs, hg₀, hCs, h''⟩ := h' P.C₁ P.c₁ P.ε' hC hc hc' hε hεc
  exact ⟨g₀, Kc, Cs, hg₀, hCs, fun N D hD hP hSm => h'' P rfl rfl rfl N D hD hP hSm⟩

end ElimSch

end LTSmallExp.Comparison
