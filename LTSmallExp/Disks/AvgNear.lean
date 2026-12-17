import LTSmallExp.Disks.AvgField
import LTSmallExp.Disks.AvgOuter
import LTSmallExp.Disks.GroundState
import LTSmallExp.Disks.AvgMean

/-!
# Small averages near the wells (paper, lines 371–380)

Let `F = (Σ_j f_j²)^{1/2} ≤ M` for fields `f_j = G_{k_j}(Z f_j)`, `0 < k_j ≤ 1`. For `y ∈ K` let
`X = Z 1_{B(y,g⁴)}` and `μ = ‖B_X(1)‖ ∈ [1 - α, 1]`.

* `exists_groundState_of_norm`: `μ H = G₁(X H)` for some measurable `H > 0`;
* `abs_le_of_pairing`: pairing `φ = G₁(Z φ) + ψ` with `X H` bounds `|ψ(y)|` by
  `α M + sup_{X ≠ 0} |G₁((Z - X) φ)| + sup_{X ≠ 0} |ψ - ψ(y)|`;
* `sqrt_sum_sq_le_of_pairing`: `F(z) ≤ M G₁Z(z) + M (α + B + 45 g⁴) + 45 M |z - y|`, where
  `G₁(Z - X) ≤ B` on `B(y, g⁴)`;
* `setAverage_le_of_le_srcPot`: averaging `G₁Z` over `B(x, r)` costs `C M' (1 + log(1/r))` when
  unit disks carry mass `≤ M'`;
* `near_avg`: if `d(x, K) ≤ 2g`, then `A_{2g²}F(x) ≤ C α M`.
-/

open MeasureTheory Metric Set Real Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (freeKernel bsMul)

/-- A positive ground state at the norm: if `μ = ‖B_X(1)‖ > 0`, then `μ H = G₁(X H)` for some
measurable `H > 0` with `X H ∈ L^q`, `q > 1`. -/
theorem exists_groundState_of_norm {γ : ℝ} (hγ : 0 < γ) {X : Plane → ℝ} (hX : IsPot γ X)
    (hμ0 : 0 < ‖bsMul X 1‖) :
    ∃ H : Plane → ℝ, Measurable H ∧ (∀ x, 0 < H x) ∧
      (∃ q : ℝ, 1 < q ∧ MemLp (fun z => X z * H z) (ENNReal.ofReal q)) ∧
      ∀ x, ‖bsMul X 1‖ * H x = ∫ z, freeKernel 1 (x - z) * (X z * H z) := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = ‖bsMul X 1‖ := ⟨_, rfl⟩
  rw [← hμ] at hμ0 ⊢
  have hX' : IsPot γ (μ⁻¹ • X) := hX.const_mul (inv_nonneg.2 hμ0.le)
  have hn : ‖bsMul (μ⁻¹ • X) 1‖ = 1 := by
    rw [norm_bsMul_smul hγ hX (inv_nonneg.2 hμ0.le) one_pos, ← hμ, inv_mul_cancel₀ hμ0.ne']
  have hne : ¬ (μ⁻¹ • X) =ᵐ[volume] 0 := fun h => by
    have := LTFixedRank.Cells.bsMul_eq_zero_of_ae h 1
    rw [this, norm_zero] at hn
    exact zero_ne_one hn
  have hadm := hX'.admissible hne
  have hpole : pole (μ⁻¹ • X) = 1 := by
    apply le_antisymm
    · by_contra h
      have := (lt_pole_iff hγ hadm one_pos).1 (lt_of_not_ge h)
      rw [hn] at this
      exact lt_irrefl _ this
    · exact (le_pole_iff hγ hadm one_pos).2 hn.ge
  obtain ⟨H, hHm, hH0, -, ⟨q, hq, hHq⟩, hH⟩ := exists_groundState hγ hadm hpole
  refine ⟨H, hHm, hH0, ⟨q, hq, ?_⟩, fun x => ?_⟩
  · have e : (fun z => μ * ((μ⁻¹ • X) z * H z)) = fun z => X z * H z := by
      funext z
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    have := hHq.const_mul μ
    rwa [e] at this
  · rw [hH x, ← integral_const_mul]
    congr 1
    funext z
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp

/-- `∫ X H > 0` when `μ H = G₁(X H)` with `μ ≠ 0`, `H > 0`, `X ≥ 0` and `X H ∈ L¹`. -/
theorem integral_mul_pos_of_eq {X H : Plane → ℝ} {μ : ℝ} (hμ : μ ≠ 0) (hX0 : ∀ z, 0 ≤ X z)
    (hH0 : ∀ z, 0 < H z) (hν : Integrable fun z => X z * H z)
    (hH : ∀ x, μ * H x = ∫ z, freeKernel 1 (x - z) * (X z * H z)) :
    0 < ∫ z, X z * H z := by
  have hν0 : 0 ≤ fun z => X z * H z := fun z => mul_nonneg (hX0 z) (hH0 z).le
  refine lt_of_le_of_ne (integral_nonneg hν0) fun h => ?_
  have hae := (integral_eq_zero_iff_of_nonneg hν0 hν).1 h.symm
  have h0 : ∫ z, freeKernel 1 ((0 : Plane) - z) * (X z * H z) = 0 := by
    rw [← integral_zero Plane ℝ]
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    simp only [Pi.zero_apply] at hz
    rw [hz, mul_zero]
  rw [← hH 0] at h0
  exact (mul_ne_zero hμ (hH0 0).ne') h0

/-- **The correction at a well** (paper, lines 375–378). Let `μ H = G₁(X H)` with `H ≥ 0`,
`0 ≤ X ≤ Z`, `X, Z ∈ L^q`, `q > 1`, `m₀ = ∫ X H > 0`, and let `φ = G₁(Z φ) + ψ` with `|φ| ≤ M`.
If `|1 - μ| ≤ α`, `|G₁((Z - X) φ)| ≤ B` and `|ψ - ψ(y)| ≤ δ` on `{X ≠ 0}`, then
`|ψ(y)| ≤ α M + B + δ`. -/
theorem abs_le_of_pairing {X H Z φ ψ : Plane → ℝ} {μ α q M B δ : ℝ} (y : Plane) (hq : 1 < q)
    (hXm : Measurable X) (hX0 : ∀ z, 0 ≤ X z) (hXq : MemLp X (ENNReal.ofReal q))
    (hHm : Measurable H) (hH0 : ∀ z, 0 ≤ H z) (hν : Integrable fun z => X z * H z)
    (hm₀ : 0 < ∫ z, X z * H z) (hH : ∀ x, μ * H x = ∫ z, freeKernel 1 (x - z) * (X z * H z))
    (hZm : Measurable Z) (hZq : MemLp Z (ENNReal.ofReal q)) (hXZ : ∀ z, X z ≤ Z z)
    (hφm : Measurable φ) (hφ : ∀ z, |φ z| ≤ M)
    (hφψ : ∀ w, φ w = (∫ u, freeKernel 1 (w - u) * (Z u * φ u)) + ψ w) (hμ : |1 - μ| ≤ α)
    (hB : ∀ w, X w ≠ 0 → |∫ u, freeKernel 1 (w - u) * ((Z u - X u) * φ u)| ≤ B)
    (hδ : ∀ w, X w ≠ 0 → |ψ w - ψ y| ≤ δ) :
    |ψ y| ≤ α * M + B + δ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hφ 0)
  have hZ0 : ∀ z, 0 ≤ Z z := fun z => (hX0 z).trans (hXZ z)
  have hZMq : MemLp (fun u => M * Z u) (ENNReal.ofReal q) := hZq.const_mul M
  have hdZ : ∀ u, |Z u * φ u| ≤ |M * Z u| := fun u => by
    rw [abs_mul, abs_of_nonneg (hZ0 u), abs_of_nonneg (mul_nonneg hM0 (hZ0 u)), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hφ u) (hZ0 u)
  have hdX : ∀ u, |X u * φ u| ≤ |M * Z u| := fun u => by
    rw [abs_mul, abs_of_nonneg (hX0 u), abs_of_nonneg (mul_nonneg hM0 (hZ0 u)), mul_comm M]
    exact mul_le_mul (hXZ u) (hφ u) (abs_nonneg _) (hZ0 u)
  have hdR : ∀ u, |(Z u - X u) * φ u| ≤ |M * Z u| := fun u => by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hXZ u)), abs_of_nonneg (mul_nonneg hM0 (hZ0 u)),
      mul_comm M]
    exact mul_le_mul (by linarith [hX0 u]) (hφ u) (abs_nonneg _) (hZ0 u)
  obtain ⟨P, hP⟩ : ∃ P : Plane → ℝ,
      P = fun w => ∫ u, freeKernel 1 (w - u) * (Z u * φ u) := ⟨_, rfl⟩
  obtain ⟨Px, hPx⟩ : ∃ P : Plane → ℝ,
      P = fun w => ∫ u, freeKernel 1 (w - u) * (X u * φ u) := ⟨_, rfl⟩
  obtain ⟨Pr, hPr⟩ : ∃ P : Plane → ℝ,
      P = fun w => ∫ u, freeKernel 1 (w - u) * ((Z u - X u) * φ u) := ⟨_, rfl⟩
  obtain ⟨cP, hcP⟩ : ∃ c, ∀ w, |P w| ≤ c :=
    ⟨_, fun w => by rw [hP]; exact abs_srcPot_le one_pos hq hZMq hdZ w⟩
  obtain ⟨cPx, hcPx⟩ : ∃ c, ∀ w, |Px w| ≤ c :=
    ⟨_, fun w => by rw [hPx]; exact abs_srcPot_le one_pos hq hZMq hdX w⟩
  obtain ⟨cPr, hcPr⟩ : ∃ c, ∀ w, |Pr w| ≤ c :=
    ⟨_, fun w => by rw [hPr]; exact abs_srcPot_le one_pos hq hZMq hdR w⟩
  have hPm : AEStronglyMeasurable P volume := by
    rw [hP]; exact aestronglyMeasurable_srcPot 1 (hZm.mul hφm).aestronglyMeasurable
  have hPxm : AEStronglyMeasurable Px volume := by
    rw [hPx]; exact aestronglyMeasurable_srcPot 1 (hXm.mul hφm).aestronglyMeasurable
  have hPrm : AEStronglyMeasurable Pr volume := by
    rw [hPr]
    exact aestronglyMeasurable_srcPot 1 ((hZm.sub hXm).mul hφm).aestronglyMeasurable
  have hsplit : ∀ w, P w = Px w + Pr w := fun w => by
    rw [hP, hPx, hPr]
    simp only
    rw [← integral_add (integrable_freeKernel_mul_of_abs_le one_pos hq hZMq
      (t := fun u => X u * φ u) (hXm.mul hφm).aestronglyMeasurable hdX w)
      (integrable_freeKernel_mul_of_abs_le one_pos hq hZMq (t := fun u => (Z u - X u) * φ u)
        ((hZm.sub hXm).mul hφm).aestronglyMeasurable hdR w)]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only
    ring
  have hψeq : ∀ w, ψ w = φ w - P w := fun w => by rw [hφψ w, hP]; ring
  have hψm : AEStronglyMeasurable ψ volume :=
    (hφm.aestronglyMeasurable.sub hPm).congr (Eventually.of_forall fun w => (hψeq w).symm)
  have hcψ : ∀ w, |ψ w| ≤ M + cP := fun w => by
    rw [hψeq w]
    exact (abs_sub _ _).trans (add_le_add (hφ w) (hcP w))
  have bdd : ∀ {t : Plane → ℝ}, AEStronglyMeasurable t volume → ∀ c, (∀ w, |t w| ≤ c) →
      Integrable fun w => X w * H w * t w := fun ht c htc =>
    hν.mul_bdd ht (c := c) (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact htc w)
  have iφ := bdd hφm.aestronglyMeasurable M hφ
  have iP := bdd hPm cP hcP
  have iPx := bdd hPxm cPx hcPx
  have iPr := bdd hPrm cPr hcPr
  have iψ := bdd hψm (M + cP) hcψ
  -- the pairing identity
  have hpair : ∫ w, X w * H w * Px w = μ * ∫ u, X u * H u * φ u := by
    rw [hPx]
    exact integral_mul_srcPot_eq hq hXm hX0 hXq hHm hH0 hν hH hφm hφ
  have hνψ : ∫ w, X w * H w * ψ w =
      (1 - μ) * (∫ w, X w * H w * φ w) - ∫ w, X w * H w * Pr w := by
    have e1 : ∫ w, X w * H w * ψ w = (∫ w, X w * H w * φ w) - ∫ w, X w * H w * P w := by
      rw [← integral_sub iφ iP]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only [hψeq w]
      ring
    have e2 : ∫ w, X w * H w * P w = (∫ w, X w * H w * Px w) + ∫ w, X w * H w * Pr w := by
      rw [← integral_add iPx iPr]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only [hsplit w]
      ring
    rw [e1, e2, hpair]
    ring
  -- the three bounds
  have hbound : ∀ {t : Plane → ℝ} {c : ℝ}, Integrable (fun w => X w * H w * t w) →
      (∀ w, X w ≠ 0 → |t w| ≤ c) → |∫ w, X w * H w * t w| ≤ c * ∫ w, X w * H w := by
    intro t c hti htc
    rw [← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono hti.abs (hν.const_mul c)
      fun w => ?_)
    simp only
    by_cases hw : X w = 0
    · rw [hw]; simp
    · rw [abs_mul, abs_of_nonneg (mul_nonneg (hX0 w) (hH0 w)), mul_comm c]
      exact mul_le_mul_of_nonneg_left (htc w hw) (mul_nonneg (hX0 w) (hH0 w))
  have b1 := hbound iφ fun w _ => hφ w
  have b2 := hbound iPr fun w hw => by rw [hPr]; exact hB w hw
  have iψy : Integrable fun w => X w * H w * (ψ w - ψ y) := by
    have := iψ.sub (hν.mul_const (ψ y))
    refine this.congr (Eventually.of_forall fun w => ?_)
    simp only [Pi.sub_apply]
    ring
  have b3 := hbound iψy hδ
  have hy : ψ y * ∫ w, X w * H w =
      (∫ w, X w * H w * ψ w) - ∫ w, X w * H w * (ψ w - ψ y) := by
    rw [← integral_sub iψ iψy, mul_comm, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    ring
  obtain ⟨m₀, hm⟩ : ∃ m₀, m₀ = ∫ w, X w * H w := ⟨_, rfl⟩
  rw [← hm] at hm₀ hy b1 b2 b3
  rw [hνψ] at hy
  have key : |ψ y| * m₀ ≤ (α * M + B + δ) * m₀ := by
    rw [← abs_of_pos hm₀, ← abs_mul, hy, abs_of_pos hm₀]
    have h1 : |(1 - μ) * ∫ w, X w * H w * φ w| ≤ α * M * m₀ := by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul hμ b1 (abs_nonneg _) ((abs_nonneg _).trans hμ)
    calc |(1 - μ) * (∫ w, X w * H w * φ w) - (∫ w, X w * H w * Pr w) -
          ∫ w, X w * H w * (ψ w - ψ y)|
        ≤ |(1 - μ) * ∫ w, X w * H w * φ w| + |∫ w, X w * H w * Pr w| +
            |∫ w, X w * H w * (ψ w - ψ y)| := by
          refine (abs_sub _ _).trans ?_
          gcongr
          exact abs_sub _ _
      _ ≤ α * M * m₀ + B * m₀ + δ * m₀ := by linarith
      _ = (α * M + B + δ) * m₀ := by ring
  exact le_of_mul_le_mul_right key hm₀

/-- `|G₁(S φ)(w)| ≤ M G₁S(w)` for `0 ≤ S ≤ Z ∈ L^q`, `q > 1`, and `|φ| ≤ M`. -/
theorem abs_integral_freeKernel_mul_le {S Z φ : Plane → ℝ} {q M : ℝ} (hq : 1 < q)
    (hZq : MemLp Z (ENNReal.ofReal q)) (hSm : Measurable S) (hS0 : ∀ u, 0 ≤ S u)
    (hSZ : ∀ u, S u ≤ Z u) (hφ : ∀ u, |φ u| ≤ M) (w : Plane) :
    |∫ u, freeKernel 1 (w - u) * (S u * φ u)| ≤ M * ∫ u, freeKernel 1 (w - u) * S u := by
  have hi := integrable_freeKernel_mul_of_abs_le one_pos hq hZq hSm.aestronglyMeasurable
    (fun u => by rw [abs_of_nonneg (hS0 u), abs_of_nonneg ((hS0 u).trans (hSZ u))]; exact hSZ u) w
  rw [← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun u => abs_nonneg _) (hi.const_mul M)
    (Eventually.of_forall fun u => ?_))
  simp only
  rw [abs_mul, abs_mul, abs_of_nonneg (LTFixedRank.freeKernel_nonneg 1 _), abs_of_nonneg (hS0 u)]
  have := mul_nonneg (LTFixedRank.freeKernel_nonneg 1 (w - u)) (hS0 u)
  calc freeKernel 1 (w - u) * (S u * |φ u|) = freeKernel 1 (w - u) * S u * |φ u| := by ring
    _ ≤ freeKernel 1 (w - u) * S u * M := mul_le_mul_of_nonneg_left (hφ u) this
    _ = M * (freeKernel 1 (w - u) * S u) := by ring

/-- **The field near a well** (paper, lines 375–378). Let `f_j = G_{k_j}(Z f_j)` with
`0 < k_j ≤ 1` and `(Σ_j f_j²)^{1/2} ≤ M`, let `X = Z 1_{B(y,ρ)}` and `μ H = G₁(X H)` with
`∫ X H > 0` and `|1 - μ| ≤ α`, and let `G₁(Z - X) ≤ B` on `B(y, ρ)`. Then
`(Σ_j f_j(z)²)^{1/2} ≤ M G₁Z(z) + M (α + B + 45 ρ) + 45 M |z - y|`. -/
theorem sqrt_sum_sq_le_of_pairing {m : ℕ} {k : Fin m → ℝ} {Z X H : Plane → ℝ}
    {f : Fin m → Plane → ℝ} {q μ α M B ρ : ℝ} {y : Plane} (hk : ∀ j, 0 < k j)
    (hk1 : ∀ j, k j ≤ 1) (hq : 1 < q) (hZm : Measurable Z) (hZ0 : ∀ z, 0 ≤ Z z)
    (hZq : MemLp Z (ENNReal.ofReal q)) (hfc : ∀ j, Continuous (f j))
    (hM : ∀ z, √(∑ j, f j z ^ 2) ≤ M)
    (hf : ∀ j z, f j z = ∫ u, freeKernel (k j) (z - u) * (Z u * f j u)) (hX : X = core Z y ρ)
    (hHm : Measurable H) (hH0 : ∀ z, 0 ≤ H z) (hν : Integrable fun z => X z * H z)
    (hm₀ : 0 < ∫ z, X z * H z) (hH : ∀ x, μ * H x = ∫ z, freeKernel 1 (x - z) * (X z * H z))
    (hμ : |1 - μ| ≤ α) (hB : ∀ w ∈ ball y ρ, ∫ u, freeKernel 1 (w - u) * (Z u - X u) ≤ B)
    (z : Plane) :
    √(∑ j, f j z ^ 2) ≤
      M * (∫ u, freeKernel 1 (z - u) * Z u) + M * (α + B + 45 * ρ) + 45 * M * dist z y := by
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans (hM 0)
  have hfm : ∀ j, Measurable (f j) := fun j => (hfc j).measurable
  have hfM : ∀ j u, |f j u| ≤ M := fun j u => by
    refine le_trans ?_ (hM u)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => f i u ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j))
  have hXm : Measurable X := hX ▸ hZm.indicator measurableSet_ball
  have hX0 : ∀ u, 0 ≤ X u := fun u => hX ▸ core_nonneg hZ0 y ρ u
  have hXZ : ∀ u, X u ≤ Z u := fun u => hX ▸ core_le hZ0 y ρ u
  have hXq : MemLp X (ENNReal.ofReal q) := by
    rw [hX]; exact hZq.indicator measurableSet_ball.nullMeasurableSet
  have hXball : ∀ w, X w ≠ 0 → w ∈ ball y ρ := fun w hw => by
    by_contra h
    exact hw (by rw [hX, core, Set.indicator_of_notMem h])
  -- a point of the support of `X`
  obtain ⟨w₀, hw₀⟩ : ∃ w, X w ≠ 0 := by
    by_contra h
    push Not at h
    have : ∫ z, X z * H z = 0 := by simp [h]
    linarith
  have hw₀b := hXball w₀ hw₀
  have hB0 : 0 ≤ B := by
    refine le_trans ?_ (hB w₀ hw₀b)
    exact integral_nonneg fun u => mul_nonneg (LTFixedRank.freeKernel_nonneg 1 _)
      (sub_nonneg.2 (hXZ u))
  have hρ0 : 0 ≤ ρ := (dist_nonneg (x := w₀) (y := y)).trans (mem_ball.1 hw₀b).le
  have hα0 : 0 ≤ α := (abs_nonneg _).trans hμ
  have hG0 : 0 ≤ ∫ u, freeKernel 1 (z - u) * Z u :=
    integral_nonneg fun u => mul_nonneg (LTFixedRank.freeKernel_nonneg 1 _) (hZ0 u)
  obtain ⟨F, hF⟩ : ∃ F, F = √(∑ j, f j z ^ 2) := ⟨_, rfl⟩
  rw [← hF]
  rcases (Real.sqrt_nonneg _ : 0 ≤ √(∑ j, f j z ^ 2)).eq_or_lt with hF0 | hF0
  · rw [hF, ← hF0]
    have := dist_nonneg (x := z) (y := y)
    positivity
  rw [← hF] at hF0
  -- the unit vector `e = f(z)/F(z)`
  obtain ⟨e, he⟩ : ∃ e : Fin m → ℝ, e = fun j => f j z / F := ⟨_, rfl⟩
  have hF2 : F ^ 2 = ∑ j, f j z ^ 2 := by
    rw [hF, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
  have he1 : ∑ j, e j ^ 2 = 1 := by
    simp only [he, div_pow]
    rw [← Finset.sum_div, ← hF2, div_self (by positivity)]
  have hφz : ∑ j, e j * f j z = F := by
    simp only [he]
    have : ∑ j, f j z / F * f j z = (∑ j, f j z ^ 2) / F := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [this, ← hF2, sq, mul_div_assoc, div_self hF0.ne', mul_one]
  -- the identity `φ = G₁(Z φ) + ψ`
  have hid := sum_mul_eq_add hk hk1 hq hZm hZ0 hZq hfm hfM hf e
  obtain ⟨φ, hφ⟩ : ∃ φ : Plane → ℝ, φ = fun w => ∑ j, e j * f j w := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Plane → ℝ, h = fun u => ∑ j, e j * ((1 - k j ^ 2) * f j u) :=
    ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Plane → ℝ, ψ = fun w => ∫ u, freeKernel 1 (w - u) * h u := ⟨_, rfl⟩
  have hφψ : ∀ w, φ w = (∫ u, freeKernel 1 (w - u) * (Z u * φ u)) + ψ w := fun w => by
    rw [hφ, hψ, hh]
    exact hid w
  have hφm : Measurable φ := by
    rw [hφ]
    exact Finset.measurable_sum _ fun j _ => (hfm j).const_mul _
  have hφM : ∀ u, |φ u| ≤ M := fun u => by
    rw [hφ]
    have := abs_sum_mul_mul_le he1 (c := fun _ => 1) (fun _ => by simp) (fun j => f j u)
    simp only [one_mul] at this
    exact this.trans (hM u)
  have hhm : Measurable h := by
    rw [hh]
    exact Finset.measurable_sum _ fun j _ => ((hfm j).const_mul _).const_mul _
  have hhM : ∀ u, |h u| ≤ M := fun u => by
    rw [hh]
    refine (abs_sum_mul_mul_le he1 (c := fun j => 1 - k j ^ 2) (fun j => ?_)
      (fun j => f j u)).trans (hM u)
    have h1 := hk j
    have h2 := hk1 j
    rw [abs_le]
    constructor <;> nlinarith
  have hmod : ∀ w, |ψ w - ψ y| ≤ 45 * M * ‖w - y‖ := fun w => by
    rw [hψ]
    exact abs_srcPot_one_sub_le hhm.aestronglyMeasurable hhM w y
  -- the correction at `y`
  have hψy : |ψ y| ≤ α * M + M * B + 45 * M * ρ := by
    refine abs_le_of_pairing y hq hXm hX0 hXq hHm hH0 hν hm₀ hH hZm hZq hXZ hφm hφM hφψ hμ
      (fun w hw => ?_) (fun w hw => ?_)
    · refine (abs_integral_freeKernel_mul_le (S := fun u => Z u - X u) hq hZq (hZm.sub hXm)
        (fun u => sub_nonneg.2 (hXZ u)) (fun u => by linarith [hX0 u]) hφM w).trans ?_
      exact mul_le_mul_of_nonneg_left (hB w (hXball w hw)) hM0
    · refine (hmod w).trans ?_
      have := mem_ball.1 (hXball w hw)
      rw [dist_eq_norm] at this
      exact mul_le_mul_of_nonneg_left this.le (by positivity)
  have hGz := abs_integral_freeKernel_mul_le hq hZq hZm hZ0 (fun u => le_rfl) hφM z
  have hz := hφψ z
  rw [show φ z = F by simp only [hφ]; exact hφz] at hz
  have hmz := hmod z
  rw [← dist_eq_norm] at hmz
  have h1 : F ≤ |∫ u, freeKernel 1 (z - u) * (Z u * φ u)| + |ψ y| + |ψ z - ψ y| := by
    rw [hz]
    have := abs_add_le (∫ u, freeKernel 1 (z - u) * (Z u * φ u)) (ψ z)
    have := le_abs_self ((∫ u, freeKernel 1 (z - u) * (Z u * φ u)) + ψ z)
    have : |ψ z| ≤ |ψ y| + |ψ z - ψ y| := by
      have := abs_add_le (ψ y) (ψ z - ψ y)
      rwa [add_sub_cancel] at this
    linarith
  nlinarith

/-- `A_r F(x) = (π r²)⁻¹ ∫_{B(x,r)} F`. -/
theorem setAverage_ball_eq_mul (F : Plane → ℝ) (x : Plane) {r : ℝ} (hr : 0 < r) :
    ⨍ y in ball x r, F y = (π * r ^ 2)⁻¹ * ∫ y in ball x r, F y := by
  rw [setAverage_ball_eq F x hr, integral_ball_eq_integral_ball_zero F x r]

/-- **Averaging the near field.** If unit disks carry `Z`-mass `≤ M'` and
`F ≤ M G₁Z + M a` on `B(x, r)`, `0 < r ≤ 1`, then `A_r F(x) ≤ M (C M' (1 + log(1/r)) + a)`. -/
theorem setAverage_le_of_le_srcPot : ∃ C : ℝ, 0 < C ∧ ∀ {Z F : Plane → ℝ} {q M M' a : ℝ},
    1 < q → Measurable Z → (∀ z, 0 ≤ Z z) → MemLp Z (ENNReal.ofReal q) → 0 ≤ M' →
    (∀ y, ∫ z in ball y 1, Z z ≤ M') → Continuous F → 0 ≤ M → (∀ z, |F z| ≤ M) →
    ∀ (x : Plane) {r : ℝ}, 0 < r → r ≤ 1 →
    (∀ z ∈ ball x r, F z ≤ M * (∫ w, freeKernel 1 (z - w) * Z w) + M * a) →
      ⨍ z in ball x r, F z ≤ M * (C * M' * (1 + log (1 / r)) + a) := by
  obtain ⟨CA, hCA, hA⟩ := lintegral_ball_lintegral_freeKernel_le
  refine ⟨CA / π, by positivity, fun {Z F q M M' a} hq hZm hZ0 hZq hM' hmass hFc hM0 hFM x r hr
    hr1 hFle => ?_⟩
  have hfin : volume (ball x r) < ⊤ := measure_ball_lt_top
  -- the potential `G₁Z`
  obtain ⟨P, hP⟩ : ∃ P : Plane → ℝ, P = fun z => ∫ w, freeKernel 1 (z - w) * Z w := ⟨_, rfl⟩
  have hPm : AEStronglyMeasurable P volume := by
    rw [hP]; exact aestronglyMeasurable_srcPot 1 hZm.aestronglyMeasurable
  have hP0 : ∀ z, 0 ≤ P z := fun z => by
    rw [hP]; exact integral_nonneg fun w => mul_nonneg (LTFixedRank.freeKernel_nonneg 1 _) (hZ0 w)
  obtain ⟨cP, hcP⟩ : ∃ c, ∀ z, |P z| ≤ c :=
    ⟨_, fun z => by rw [hP]; exact abs_srcPot_le one_pos hq hZq (fun y => le_rfl) z⟩
  have hPi : IntegrableOn P (ball x r) :=
    IntegrableOn.of_bound hfin hPm.restrict cP (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hcP z)
  have hFi : IntegrableOn F (ball x r) :=
    IntegrableOn.of_bound hfin hFc.aestronglyMeasurable.restrict M (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hFM z)
  -- the integral of `G₁Z` over the disk
  have hmass' : ∀ y, ∫⁻ z in ball y 1, ENNReal.ofReal (Z z) ≤ ENNReal.ofReal M' := fun y => by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_ball_of_memLp hq.le hZq y 1) (Eventually.of_forall fun z => hZ0 z)]
    exact ENNReal.ofReal_le_ofReal (hmass y)
  have hIP : ∫ z in ball x r, P z ≤ CA * r ^ 2 * M' * (1 + log (1 / r)) := by
    have h1 := hA hZm hM' hmass' x hr hr1
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => hP0 z) hPm.restrict]
    refine ENNReal.toReal_le_of_le_ofReal ?_ (le_trans (lintegral_mono fun z => ?_) h1)
    · have : 0 ≤ log (1 / r) := Real.log_nonneg (by rw [le_div_iff₀ hr]; linarith)
      positivity
    · rw [hP]
      refine (ofReal_integral_le_lintegral_ofReal _).trans (le_of_eq ?_)
      refine lintegral_congr fun w => ?_
      rw [ENNReal.ofReal_mul (LTFixedRank.freeKernel_nonneg 1 _)]
  -- the average
  rw [setAverage_ball_eq_mul F x hr]
  have hvol : 0 < π * r ^ 2 := by positivity
  have hint : ∫ z in ball x r, F z ≤ M * (CA * r ^ 2 * M' * (1 + log (1 / r))) +
      M * a * (π * r ^ 2) := by
    have h1 : ∫ z in ball x r, F z ≤ ∫ z in ball x r, (M * P z + M * a) :=
      setIntegral_mono_on hFi ((hPi.const_mul M).add (integrableOn_const hfin.ne))
        measurableSet_ball fun z hz => by rw [hP]; exact hFle z hz
    have h2 : ∫ z in ball x r, (M * P z + M * a) = M * (∫ z in ball x r, P z) +
        M * a * (π * r ^ 2) := by
      rw [integral_add (hPi.const_mul M) (integrableOn_const hfin.ne), integral_const_mul,
        setIntegral_const, smul_eq_mul, measureReal_def, volume_ball_eq, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal Real.pi_pos.le]
      ring
    rw [h2] at h1
    refine h1.trans ?_
    gcongr
  calc (π * r ^ 2)⁻¹ * ∫ z in ball x r, F z
      ≤ (π * r ^ 2)⁻¹ * (M * (CA * r ^ 2 * M' * (1 + log (1 / r))) + M * a * (π * r ^ 2)) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = M * (CA / π * M' * (1 + log (1 / r)) + a) := by
        field_simp

/-- **Small averages near the wells** (paper, lines 371–380): if `d(x, K) ≤ 2g`, then
`A_{2g²}F(x) ≤ C α M` for every bound `M ≥ F = (Σ_j f_j²)^{1/2}`. -/
theorem near_avg : ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in 𝓝[>] 0,
    ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ),
      LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 →
      ∀ (C₀ : ℝ) (m : ℕ) (k : Fin m → ℝ) (f : Fin m → Plane → ℝ),
        ElFields g lam ε C₀ Z m k f → ∀ M : ℝ, (∀ y, √(∑ j, f j y ^ 2) ≤ M) →
        ∀ x, infDist x (wellSet g Z) ≤ 2 * g →
          ⨍ y in ball x (2 * g ^ 2), √(∑ j, f j y ^ 2) ≤ C * alpha g * M := by
  obtain ⟨CB, hCB, hout⟩ := outer_field_le
  obtain ⟨Cu, hCu, hunit⟩ := unit_disk
  obtain ⟨CA, hCA, havg⟩ := setAverage_le_of_le_srcPot
  refine ⟨3 * CA * Cu + 181 + CB, by positivity, ?_⟩
  filter_upwards [hout, wellSet_nonempty, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 256 by norm_num)]
    with g hgout hgK hg n Cs lam ε Z hZ hε C₀ m k f hf M hM x hx
  obtain ⟨hg0, hg256⟩ := hg
  have hg1 : g ≤ 1 := by linarith
  have hε8 : ε ≤ 1 / 8 :=
    hε.trans ((pow_le_of_le_one hg0.le hg1 (by norm_num)).trans (by linarith))
  obtain ⟨-, hmass⟩ := hunit hg0 hg1 hZ hε8
  obtain ⟨hL4, hgL2⟩ := log_one_div_facts hg0 hg256.le
  obtain ⟨L, hL⟩ : ∃ L, L = log (1 / g) := ⟨_, rfl⟩
  rw [← hL] at hL4 hgL2
  have hα : alpha g = 1 / L := by rw [alpha, hL]
  have hL0 : 0 < L := by linarith
  have hgLα : g * L ≤ alpha g := by rw [hα, le_div_iff₀ hL0]; nlinarith
  have hgα : g ≤ alpha g := by rw [hα, le_div_iff₀ hL0]; nlinarith
  have hα14 : alpha g ≤ 1 / 4 := by rw [hα, div_le_div_iff₀ hL0 (by norm_num)]; linarith
  have hα0 : 0 ≤ alpha g := by rw [hα]; positivity
  have hZp : IsPot g Z := hZ.admissible.isPot
  have hZ0 := hZp.nonneg
  have hq : (1 : ℝ) < 1 + g := by linarith
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans (hM 0)
  -- a well near `x`
  have hKne := hgK n Cs lam ε Z hZ hε8
  obtain ⟨y, hyK, hxy⟩ := (infDist_lt_iff hKne).1 (lt_of_le_of_lt hx
    (lt_add_of_pos_right _ (pow_pos hg0 4)))
  obtain ⟨X, hX⟩ : ∃ X, X = core Z y (g ^ 4) := ⟨_, rfl⟩
  have hXp : IsPot g X := hX ▸ isPot_core hZp y _
  have hμ1 : 1 - alpha g ≤ ‖bsMul X 1‖ := by rw [hX]; exact hyK
  have hμle : ‖bsMul X 1‖ ≤ 1 :=
    (norm_bsMul_mono hg0 hXp hZp (fun u => by rw [hX]; exact core_le hZ0 y _ u) one_pos).trans
      (norm_bsMul_one_of_pole hg0 hZ.admissible hZ.pole_eq).le
  have hμ0 : 0 < ‖bsMul X 1‖ := by linarith
  obtain ⟨H, hHm, hH0, ⟨q', hq', hHq⟩, hH⟩ := exists_groundState_of_norm hg0 hXp hμ0
  have hν : Integrable fun z => X z * H z := by
    refine (integrableOn_ball_of_memLp hq'.le hHq y (g ^ 4)).integrable_of_forall_notMem_eq_zero
      fun z hz => ?_
    rw [hX, core, Set.indicator_of_notMem hz, zero_mul]
  have hm₀ := integral_mul_pos_of_eq hμ0.ne' hXp.nonneg hH0 hν hH
  have hμ : |1 - ‖bsMul X 1‖| ≤ alpha g := by
    rw [abs_le]; constructor <;> linarith
  -- the pointwise bound
  have hpt := fun z => sqrt_sum_sq_le_of_pairing hf.k_pos hf.k_le_one hq hZp.measurable hZ0
    hZp.memLp hf.cont hM hf.eq hX hHm (fun z => (hH0 z).le) hν hm₀ hH hμ
    (B := CB * alpha g) (fun w hw => by rw [hX]; exact hgout n Cs lam ε Z hZ hε y hyK w hw) z
  -- on the disk
  have hball : ∀ z ∈ ball x (2 * g ^ 2), √(∑ j, f j z ^ 2) ≤
      M * (∫ w, freeKernel 1 (z - w) * Z w) + M * ((181 + CB) * alpha g) := by
    intro z hz
    refine (hpt z).trans ?_
    have hzy : dist z y ≤ 3 * g := by
      have h1 := mem_ball.1 hz
      have h2 := dist_triangle z x y
      have h3 : g ^ 2 ≤ g / 256 := by nlinarith
      have h4 : g ^ 4 ≤ g ^ 2 := pow_le_pow_of_le_one hg0.le hg1 (by norm_num)
      linarith
    have hg4 : g ^ 4 ≤ g := pow_le_of_le_one hg0.le hg1 (by norm_num)
    have h1 : 45 * M * dist z y ≤ 45 * M * (3 * g) := by gcongr
    have h2 : M * (45 * g ^ 4) ≤ M * (45 * alpha g) := by gcongr; linarith
    have h3 : M * g ≤ M * alpha g := mul_le_mul_of_nonneg_left hgα hM0
    nlinarith
  have hFM : ∀ z, |√(∑ j, f j z ^ 2)| ≤ M := fun z => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hM z
  have hFc : Continuous fun z => √(∑ j, f j z ^ 2) := by
    have := hf.cont
    fun_prop
  have hr : (0 : ℝ) < 2 * g ^ 2 := by positivity
  have hr1 : 2 * g ^ 2 ≤ 1 := by nlinarith
  have h := havg hq hZp.measurable hZ0 hZp.memLp (by positivity) hmass hFc hM0 hFM x hr hr1 hball
  refine h.trans ?_
  have hlog : log (1 / (2 * g ^ 2)) ≤ 2 * L := by
    have h1 : 1 / (2 * g ^ 2) ≤ (1 / g) ^ 2 := by
      rw [div_pow, one_pow]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    calc log (1 / (2 * g ^ 2)) ≤ log ((1 / g) ^ 2) := Real.log_le_log (by positivity) h1
      _ = 2 * L := by rw [Real.log_pow, hL]; push_cast; ring
  have hgL : g * (1 + log (1 / (2 * g ^ 2))) ≤ 3 * alpha g := by
    have : g * (1 + log (1 / (2 * g ^ 2))) ≤ g * (1 + 2 * L) := by gcongr
    nlinarith
  calc M * (CA * (Cu * g) * (1 + log (1 / (2 * g ^ 2))) + (181 + CB) * alpha g)
      = M * (CA * Cu * (g * (1 + log (1 / (2 * g ^ 2)))) + (181 + CB) * alpha g) := by ring
    _ ≤ M * (CA * Cu * (3 * alpha g) + (181 + CB) * alpha g) := by gcongr
    _ = (3 * CA * Cu + 181 + CB) * alpha g * M := by ring

end LTSmallExp.Disks
