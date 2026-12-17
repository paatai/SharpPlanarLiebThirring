import LTSmallExp.Selection.Extract.Poles
import LTSmallExp.Selection.Extract.Gain
import LTSmallExp.Selection.Extract.Select
import LTSmallExp.Comparison.Setup
import LTSmallExp.Selection.Asymp

/-!
# The weight of the bad candidates in `(extract)` (blueprint `selection.md`, §2.2 (E2)–(E6))

Let `(Y_i, c_i, t_i)` be a packed list under `X`, `W = ∑ Y_i`, `0 < q ≤ 1/6` and `x_i` points with
`Y_i(x_i) ≠ 0`. Then `X = W + (X - W)` is the convex combination of `W/(1 - q)` and `(X - W)/q`;
the moment bound controls `M_∞((X - W)/q)` by `q^{-p} 𝒫(X - W)`, and the compact case of (target)
applies to the templates `Y_i/(1 - q)` with poles `p'_i ∈ [t_i, t_i e^{2q/(cg)}]` and centres `x_i`
(`gain_bound`). Every bad candidate `i` has a faster partner `j` which enters the far maximum of
`i` in `G'_*` with a far term at least `g^3 λ e^{-J/200} t_i^r/3` (`far_term_ge`), so the weight of
`badSet` is controlled by `G'_*` (`bad_le_Gstar`), which is small when
`M_∞(X) ≥ (1 - εa) 𝒫(X)` (`bad_weight_le`).
-/

open MeasureTheory Metric Filter Topology Set

noncomputable section

namespace LTSmallExp.Selection.Extract

open LTSmallExp.Comparison
open LTFixedRank (rescale bsMul)
open LTFixedRank.Exps (p r)
open LTSmallExp.Local (Packed PackedList)

theorem J_mul_le_one {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : Scales.J g * g ≤ 1 := by
  unfold Scales.J
  rw [← Real.rpow_add_one hg.ne']
  exact Real.rpow_le_one hg.le hg1 (by norm_num)

theorem one_le_J {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : 1 ≤ Scales.J g :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by norm_num)

/-! ### Far terms of the bad candidates (E6) -/

section Far

variable {m : ℕ} {g : ℝ} {t t' : Fin m → ℝ} {Y : Fin m → Plane → ℝ} {x : Fin m → Plane}

/-- **(E6)** A close faster neighbour `j` of `i` (`t_j ≥ t_i`, `t_i |x_i - x_j| ≤ 5B₀`) enters the
far maximum of `i` for the poles `t'_i ∈ [t_i, t_i e^s]`, `s ≤ 1`, with a far term at least
`g λ (g²/3) e^{-J/200} t_i^r`. -/
theorem far_term_ge (hg : 0 < g) (hg1 : g < 1) {lam : ℝ} (hlam : 0 ≤ lam) {s : ℝ}
    (hs1 : s ≤ 1) (ht : ∀ i, 0 < t i) (htt' : ∀ i, t i ≤ t' i)
    (ht's : ∀ i, t' i ≤ t i * Real.exp s) (hpack : Packed g t Y) (hx : ∀ i, Y i (x i) ≠ 0)
    {i j : Fin m} (hji : j ≠ i) (htij : t i ≤ t j)
    (hclose : t i * dist (x i) (x j) ≤ 5 * B₀ g) :
    Real.exp (Scales.d₀' g) * t' i < t' j ∧
      g * lam * (g ^ 2 / 3) * Real.exp (-(Scales.J g / 200)) * t i ^ r g ≤
        g * lam * t' i ^ r g * (Lfun (vdist t' x i j) ^ 2 / (1 + sgap t' i j)) := by
  have hti := ht i
  have htj := ht j
  have hJ := Scales.J_pos hg
  have hA := Scales.A_pos hg
  have hJA := Scales.J_lt_A hg hg1
  have hclose' : t i * dist (x i) (x j) ≤ Scales.J g / 2000 := by
    have : 5 * B₀ g = Scales.J g / 2000 := by unfold B₀; ring
    linarith
  obtain ⟨h1, h2⟩ := hpack i j (Ne.symm hji) (x i) (x j) (hx i) (hx j)
  rw [max_eq_right htij] at h1
  have hdpos : 0 < dist (x i) (x j) := by
    rcases (dist_nonneg : 0 ≤ dist (x i) (x j)).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at h1
      linarith
  have hratio : 2000 * t i ≤ t j := by
    have h3 : 2000 * t i * dist (x i) (x j) ≤ t j * dist (x i) (x j) := by
      have e : 2000 * t i * dist (x i) (x j) = 2000 * (t i * dist (x i) (x j)) := by ring
      rw [e]
      linarith
    exact le_of_mul_le_mul_right h3 hdpos
  have hti' : 0 < t' i := lt_of_lt_of_le hti (htt' i)
  have htj' : 0 < t' j := lt_of_lt_of_le htj (htt' j)
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hes : Real.exp s ≤ 3 := (Real.exp_le_exp.2 hs1).trans he3.le
  have ht'i : t' i ≤ 3 * t i := by
    calc t' i ≤ t i * Real.exp s := ht's i
      _ ≤ t i * 3 := mul_le_mul_of_nonneg_left hes hti.le
      _ = 3 * t i := by ring
  have hd0 := Scales.d₀'_pos hg
  have hd1 : Scales.d₀' g ≤ 1 := Real.rpow_le_one hg.le hg1.le (by norm_num)
  have hed : Real.exp (Scales.d₀' g) ≤ 3 := (Real.exp_le_exp.2 hd1).trans he3.le
  have hfar : Real.exp (Scales.d₀' g) * t' i < t' j := by
    calc Real.exp (Scales.d₀' g) * t' i ≤ 3 * (3 * t i) :=
          mul_le_mul hed ht'i hti'.le (by norm_num)
      _ < 2000 * t i := by linarith
      _ ≤ t j := hratio
      _ ≤ t' j := htt' j
  refine ⟨hfar, ?_⟩
  have hij' : t' i ≤ t' j := by
    have : t' i ≤ Real.exp (Scales.d₀' g) * t' i :=
      le_mul_of_one_le_left hti'.le (Real.one_le_exp hd0.le)
    linarith
  have hv0 : 0 ≤ vdist t' x i j := mul_nonneg (le_min hti'.le htj'.le) dist_nonneg
  have hv : vdist t' x i j ≤ 3 * Scales.J g / 2000 := by
    unfold vdist
    rw [min_eq_left hij']
    calc t' i * dist (x i) (x j) ≤ 3 * t i * dist (x i) (x j) :=
          mul_le_mul_of_nonneg_right ht'i dist_nonneg
      _ = 3 * (t i * dist (x i) (x j)) := by ring
      _ ≤ 3 * Scales.J g / 2000 := by linarith
  have hlog : Real.log (t j / t i) < Scales.J g / g := by
    by_contra hcon
    have hge : 1 ≤ t j / t i := by rw [le_div_iff₀ hti]; linarith
    have e : Real.log (t i / t j) = -Real.log (t j / t i) := by rw [← Real.log_inv, inv_div]
    have habs : Scales.J g / g ≤ |Real.log (t i / t j)| := by
      rw [e, abs_neg, abs_of_nonneg (Real.log_nonneg hge)]
      exact not_lt.1 hcon
    have h4 := h2 habs
    rw [min_eq_left htij] at h4
    linarith
  have hsg0 : 0 ≤ sgap t' i j := abs_nonneg _
  have hsg : sgap t' i j ≤ Scales.J g / g + 1 := by
    unfold sgap
    have hge' : 1 ≤ t' j / t' i := by rw [le_div_iff₀ hti']; linarith
    have e : Real.log (t' i / t' j) = -Real.log (t' j / t' i) := by
      rw [← Real.log_inv, inv_div]
    rw [e, abs_neg, abs_of_nonneg (Real.log_nonneg hge')]
    have hq : t' j / t' i ≤ t j / t i * Real.exp s := by
      rw [div_le_iff₀ hti']
      calc t' j ≤ t j * Real.exp s := ht's j
        _ = t j / t i * Real.exp s * t i := by
          rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hti.ne']
        _ ≤ t j / t i * Real.exp s * t' i :=
          mul_le_mul_of_nonneg_left (htt' i) (by positivity)
    have hl := Real.log_le_log (by positivity) hq
    rw [Real.log_mul (by positivity : (0 : ℝ) < t j / t i).ne' (Real.exp_pos _).ne',
      Real.log_exp] at hl
    linarith
  have hJg := J_mul_le_one hg hg1.le
  have hS : g ^ 2 / 3 ≤ 1 / (1 + sgap t' i j) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith), one_mul]
    have h5 : g ^ 2 * (1 + sgap t' i j) ≤ g ^ 2 * (Scales.J g / g + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg g)
    have h6 : g ^ 2 * (Scales.J g / g + 2) = Scales.J g * g + 2 * g ^ 2 := by
      have := hg.ne'
      field_simp
    have h7 : g ^ 2 ≤ 1 := pow_le_one₀ hg.le hg1.le
    linarith
  have hL := Lfun_sq_ge hv0 hv
  have hL' : Real.exp (-(Scales.J g / 200)) ≤
      Real.exp (-2 * (3 * Scales.J g / 2000)) / (1 + 3 * Scales.J g / 2000) := by
    rw [le_div_iff₀ (by positivity)]
    have h8 : 1 + 3 * Scales.J g / 2000 ≤ Real.exp (3 * Scales.J g / 2000) := by
      have := Real.add_one_le_exp (3 * Scales.J g / 2000)
      linarith
    calc Real.exp (-(Scales.J g / 200)) * (1 + 3 * Scales.J g / 2000)
        ≤ Real.exp (-(Scales.J g / 200)) * Real.exp (3 * Scales.J g / 2000) :=
          mul_le_mul_of_nonneg_left h8 (Real.exp_pos _).le
      _ = Real.exp (-(Scales.J g / 200) + 3 * Scales.J g / 2000) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-2 * (3 * Scales.J g / 2000)) := Real.exp_le_exp.2 (by linarith)
  have htr : t i ^ r g ≤ t' i ^ r g :=
    Real.rpow_le_rpow hti.le (htt' i) (LTFixedRank.Exps.r_pos hg).le
  have hgl : 0 ≤ g * lam := mul_nonneg hg.le hlam
  calc g * lam * (g ^ 2 / 3) * Real.exp (-(Scales.J g / 200)) * t i ^ r g
      = g * lam * (t i ^ r g * (Real.exp (-(Scales.J g / 200)) * (g ^ 2 / 3))) := by ring
    _ ≤ g * lam * (t' i ^ r g * (Lfun (vdist t' x i j) ^ 2 * (1 / (1 + sgap t' i j)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul htr
          (mul_le_mul (hL'.trans hL) hS (by positivity) (sq_nonneg _)) (by positivity)
          (Real.rpow_nonneg hti'.le _)) hgl
    _ = g * lam * t' i ^ r g * (Lfun (vdist t' x i j) ^ 2 / (1 + sgap t' i j)) := by ring

/-- **(E6)** The weight of `badSet` is controlled by the gain `G'_*` for the poles `t'`. -/
theorem bad_le_Gstar (hg : 0 < g) (hg1 : g < 1) {lam : ℝ} (hlam : 0 ≤ lam) {s : ℝ}
    (hs1 : s ≤ 1) (ht : ∀ i, 0 < t i) (htt' : ∀ i, t i ≤ t' i)
    (ht's : ∀ i, t' i ≤ t i * Real.exp s) (hpack : Packed g t Y) (hx : ∀ i, Y i (x i) ≠ 0) :
    g * lam * (g ^ 2 / 3) * Real.exp (-(Scales.J g / 200)) * ∑ i ∈ badSet g t x, t i ^ r g ≤
      Gstar g (Scales.d₀' g) lam t' x := by
  classical
  have hw : ∀ i ∈ badSet g t x, ∃ j, j ≠ i ∧ t i ≤ t j ∧ t i * dist (x i) (x j) ≤ 5 * B₀ g :=
    fun i hi => by simpa [badSet] using hi
  set w : Fin m → Fin m := fun i =>
    if h : ∃ j, j ≠ i ∧ t i ≤ t j ∧ t i * dist (x i) (x j) ≤ 5 * B₀ g then h.choose else i
    with hw_def
  have hw' : ∀ i ∈ badSet g t x,
      w i ≠ i ∧ t i ≤ t (w i) ∧ t i * dist (x i) (x (w i)) ≤ 5 * B₀ g := by
    intro i hi
    have h := hw i hi
    simp only [hw_def, dite_eq_left h]
    exact h.choose_spec
  have hpos : ∀ i, 0 < t' i := fun i => lt_of_lt_of_le (ht i) (htt' i)
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) (far_le_Gstar hg.le hlam hpos x _ w
    fun i hi => (far_term_ge hg hg1 hlam hs1 ht htt' ht's hpack hx (hw' i hi).1 (hw' i hi).2.1
      (hw' i hi).2.2).1)
  exact (far_term_ge hg hg1 hlam hs1 ht htt' ht's hpack hx (hw' i hi).1 (hw' i hi).2.1
    (hw' i hi).2.2).2

end Far

/-! ### The gain of the strengthened templates (E2)–(E5) -/

section GainBound

variable {m : ℕ} {g ν b q cc CM c' M δ₁ : ℝ} {X : Plane → ℝ} {Y : Fin m → Plane → ℝ}
  {c : Fin m → Plane} {t : Fin m → ℝ} {x : Fin m → Plane}

/-- `∑ t_i^r ≤ 𝒫(W)` and `𝒫(W) + 𝒫(X - W) ≤ 𝒫(X)` for `W = ∑ Y_i`. -/
theorem sum_rpow_le_price (hg : 0 < g) (hX : IsPot g X) (hPL : PackedList g ν b X m Y c t) :
    ∑ i, t i ^ r g ≤ price g (fun y => ∑ i, Y i y) ∧
      price g (fun y => ∑ i, Y i y) + price g (X - fun y => ∑ i, Y i y) ≤ price g X := by
  have ht := hPL.t_pos
  have hT := hPL.template
  have hY : ∀ i, IsPot g (Y i) := fun i => (admissible_of_isTemplateAt hg (ht i) (hT i)).isPot
  have hW := isPot_sum Finset.univ hY
  refine ⟨?_, ?_⟩
  · calc ∑ i, t i ^ r g = ∑ i, pole (Y i) ^ r g :=
          Finset.sum_congr rfl fun i _ => by rw [(hT i).pole_eq (ht i)]
      _ ≤ ∑ i, price g (Y i) := Finset.sum_le_sum fun i _ =>
          pole_rpow_le_price hg (admissible_of_isTemplateAt hg (ht i) (hT i))
      _ ≤ _ := sum_price_le hg Finset.univ hY
  · have h := price_add_le hg hW (hX.sub_of_le hW hPL.sum_le)
    have e : ((fun y => ∑ i, Y i y) + (X - fun y => ∑ i, Y i y)) = X := by
      funext y
      simp
    rwa [e] at h

/-- **(E2)–(E4)** Convex combination and the compact case of (target) for `Y_i/(1 - q)`:
`(1 - εa) 𝒫(X) + c' r G'_* ≤ ∑ p'^r_i + C_M q^{-p} δ₁ 𝒫(X)` with `p'_i = k₁(Y_i/(1 - q))`. -/
theorem gain_bound (hg : 0 < g) (hg1 : g ≤ 1) (hν : 0 < ν) (hcc : 0 < cc)
    (hch : ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ X : Plane → ℝ, Admissible γ X → price γ X ≤ 2 →
      pole X = 1 → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        ‖bsMul X (Real.exp s)‖ ≤ 1 - cc * γ * s ∧ 1 + cc * γ * s ≤ ‖bsMul X (Real.exp (-s))‖)
    (hCM : ∀ V : Plane → ℝ, Admissible g V → momentSum ⊤ g V ≤ ENNReal.ofReal (CM * price g V))
    (hCM0 : 0 ≤ CM) (hc' : 0 ≤ c')
    (hspec : ∀ (ι : Type) [Fintype ι] (cf : CompactConfig ι), cf.Hyp g (b / 2) (2 * ν) →
      momentSum ⊤ g cf.V +
          ENNReal.ofReal (c' * r g * Gstar g (Scales.d₀' g) (g ^ M) cf.t cf.x) ≤
        ENNReal.ofReal (∑ i, cf.t i ^ r g))
    (hq : 0 < q) (hq2 : q < 1 / 2) (hs : 2 * q / (cc * g) ≤ 1)
    (hqp : ((1 - q)⁻¹) ^ p g ≤ 3 / 2) (hqν : q * (1 + 2 * ν) ≤ ν)
    (hrad : 2 * Real.exp 1 * Real.exp (-b / g) ≤ Real.exp (-(b / 2) / g))
    (hJs : 2 * (2 * q / (cc * g)) ≤ Scales.J g / g)
    (hX : IsPot g X) (hXb : BddAbove (Set.range X)) (hεa : εa g ≤ 1)
    (hMX : ENNReal.ofReal ((1 - εa g) * price g X) ≤ momentSum ⊤ g X)
    (hPL : PackedList g ν b X m Y c t) (hx : ∀ i, Y i (x i) ≠ 0)
    (hfirst : price g X - ∑ i, t i ^ r g ≤ δ₁ * price g X) (hδ₁ : 0 ≤ δ₁) :
    (1 - εa g) * price g X +
        c' * r g * Gstar g (Scales.d₀' g) (g ^ M) (fun i => pole ((1 - q)⁻¹ • Y i)) x ≤
      ∑ i, pole ((1 - q)⁻¹ • Y i) ^ r g + CM * ((q⁻¹) ^ p g * (δ₁ * price g X)) := by
  classical
  have ht := hPL.t_pos
  have hT := hPL.template
  have hY : ∀ i, IsPot g (Y i) := fun i => (admissible_of_isTemplateAt hg (ht i) (hT i)).isPot
  have hP : 0 ≤ price g X := price_nonneg hX.nonneg
  set W : Plane → ℝ := fun y => ∑ i, Y i y with hW_def
  have hW : IsPot g W := isPot_sum Finset.univ hY
  have hXW : IsPot g (X - W) := hX.sub_of_le hW hPL.sum_le
  obtain ⟨hsumt, hPW⟩ := sum_rpow_le_price hg hX hPL
  -- (E2) the convex combination
  have hsplit : momentSum ⊤ g X ≤
      momentSum ⊤ g (fun y => W y / (1 - q)) + momentSum ⊤ g (fun y => (X - W) y / q) := by
    have h := momentSum_top_add_le hg hW hXW hq (by linarith)
    have e : W + (X - W) = X := by funext y; simp
    rwa [e] at h
  have htail : momentSum ⊤ g (fun y => (X - W) y / q) ≤
      ENNReal.ofReal (CM * ((q⁻¹) ^ p g * (δ₁ * price g X))) := by
    have e : (fun y => (X - W) y / q) = q⁻¹ • (X - W) := by
      funext y
      simp [div_eq_inv_mul]
    rw [e]
    by_cases h0 : (X - W) =ᵐ[volume] 0
    · rw [momentSum_eq_zero_of_ae hg (by filter_upwards [h0] with y hy; simp [hy])]
      positivity
    · refine (hCM _ (admissible_smul (hXW.admissible h0) (inv_pos.2 hq))).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [price_smul hXW.nonneg (inv_pos.2 hq).le]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
        (Real.rpow_nonneg (inv_pos.2 hq).le _)) hCM0
      linarith
  -- (E3), (E4) the compact case for `Y_i/(1 - q)`
  set a : ℝ := (1 - q)⁻¹ with ha
  have ha0 : 0 < a := inv_pos.2 (by linarith)
  let cf : CompactConfig (Fin m) := ⟨fun i => a • Y i, x⟩
  have hpb : ∀ i, t i ≤ pole (a • Y i) ∧ pole (a • Y i) ≤ t i * Real.exp (2 * q / (cc * g)) :=
    fun i => pole_smul_bounds hcc hch hg hg1 hq hq2 hs (ht i) (hT i)
  have hes : Real.exp (2 * q / (cc * g)) ≤ Real.exp 1 := Real.exp_le_exp.2 hs
  have hHyp : cf.Hyp g (b / 2) (2 * ν) :=
    { t_pos := fun i => lt_of_lt_of_le (ht i) (hpb i).1
      template := fun i => templateBounds_smul hg hν hq hq2 hqp hqν hrad (ht i) (hT i) (hx i)
        (hpb i).1 ((hpb i).2.trans (mul_le_mul_of_nonneg_left hes (ht i).le))
      center_mem := fun i => subset_tsupport _ (by
        show (a • Y i) (x i) ≠ 0
        simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_ne_zero ha0.ne' (hx i))
      pack := pack_smul hPL.packed ht (fun i => (hpb i).1) (fun i => (hpb i).2) hJs
        (Scales.A_pos hg).le
      V_bdd := by
        obtain ⟨B, hB⟩ := hXb
        refine ⟨a * B, ?_⟩
        rintro _ ⟨y, rfl⟩
        show ∑ i, (a • Y i) y ≤ a * B
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((hPL.sum_le y).trans (hB ⟨y, rfl⟩)) ha0.le }
  have hV : cf.V = fun y => W y / (1 - q) := by
    funext y
    show ∑ i, (a • Y i) y = W y / (1 - q)
    simp only [Pi.smul_apply, smul_eq_mul, hW_def]
    rw [← Finset.mul_sum, ha, div_eq_inv_mul]
  have hsp := hspec (Fin m) cf hHyp
  rw [hV] at hsp
  have hG0 : 0 ≤ Gstar g (Scales.d₀' g) (g ^ M) cf.t cf.x :=
    Gstar_nonneg _ hg.le (Real.rpow_nonneg hg.le _) fun i => (hHyp.t_pos i).le
  have k1 : ENNReal.ofReal ((1 - εa g) * price g X) ≤ momentSum ⊤ g (fun y => W y / (1 - q)) +
      ENNReal.ofReal (CM * ((q⁻¹) ^ p g * (δ₁ * price g X))) :=
    (hMX.trans hsplit).trans (add_le_add_right htail _)
  have key : ENNReal.ofReal ((1 - εa g) * price g X) +
      ENNReal.ofReal (c' * r g * Gstar g (Scales.d₀' g) (g ^ M) cf.t cf.x) ≤
      ENNReal.ofReal (∑ i, cf.t i ^ r g) +
        ENNReal.ofReal (CM * ((q⁻¹) ^ p g * (δ₁ * price g X))) := by
    calc ENNReal.ofReal ((1 - εa g) * price g X) +
          ENNReal.ofReal (c' * r g * Gstar g (Scales.d₀' g) (g ^ M) cf.t cf.x)
        ≤ (momentSum ⊤ g (fun y => W y / (1 - q)) +
            ENNReal.ofReal (CM * ((q⁻¹) ^ p g * (δ₁ * price g X)))) +
          ENNReal.ofReal (c' * r g * Gstar g (Scales.d₀' g) (g ^ M) cf.t cf.x) :=
          add_le_add_left k1 _
      _ = (momentSum ⊤ g (fun y => W y / (1 - q)) +
            ENNReal.ofReal (c' * r g * Gstar g (Scales.d₀' g) (g ^ M) cf.t cf.x)) +
          ENNReal.ofReal (CM * ((q⁻¹) ^ p g * (δ₁ * price g X))) := add_right_comm _ _ _
      _ ≤ _ := add_le_add_left hsp _
  have hεa0 : 0 ≤ (1 - εa g) * price g X := mul_nonneg (by linarith) hP
  have hrG : 0 ≤ c' * r g * Gstar g (Scales.d₀' g) (g ^ M) cf.t cf.x :=
    mul_nonneg (mul_nonneg hc' (LTFixedRank.Exps.r_pos hg).le) hG0
  have hsum0 : 0 ≤ ∑ i, cf.t i ^ r g :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hHyp.t_pos i).le _
  have hCM' : 0 ≤ CM * ((q⁻¹) ^ p g * (δ₁ * price g X)) :=
    mul_nonneg hCM0 (mul_nonneg (Real.rpow_nonneg (inv_pos.2 hq).le _) (mul_nonneg hδ₁ hP))
  rw [← ENNReal.ofReal_add hεa0 hrG, ← ENNReal.ofReal_add hsum0 hCM',
    ENNReal.ofReal_le_ofReal_iff (add_nonneg hsum0 hCM')] at key
  exact key

/-- **(E5), (E6)** The weight of `badSet`: for `q ≤ 1/6` with `εa ≤ q`, `q^{-p} e^{-J/2} ≤ q` and
`𝒫(X) - ∑ t_i^r ≤ C_f e^{-J/2} 𝒫(X)`,
`c' r · g λ (g²/3) e^{-J/200} ∑_{badSet} t_i^r ≤ (8/c + 1 + C_M C_f) q 𝒫(X)`, `λ = g^M`. -/
theorem bad_weight_le (hg : 0 < g) (hg4 : g ≤ 1 / 4) (hν : 0 < ν) (hcc : 0 < cc)
    (hch : ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ X : Plane → ℝ, Admissible γ X → price γ X ≤ 2 →
      pole X = 1 → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        ‖bsMul X (Real.exp s)‖ ≤ 1 - cc * γ * s ∧ 1 + cc * γ * s ≤ ‖bsMul X (Real.exp (-s))‖)
    (hCM : ∀ V : Plane → ℝ, Admissible g V → momentSum ⊤ g V ≤ ENNReal.ofReal (CM * price g V))
    (hCM0 : 0 ≤ CM) (hc' : 0 ≤ c')
    (hspec : ∀ (ι : Type) [Fintype ι] (cf : CompactConfig ι), cf.Hyp g (b / 2) (2 * ν) →
      momentSum ⊤ g cf.V +
          ENNReal.ofReal (c' * r g * Gstar g (Scales.d₀' g) (g ^ M) cf.t cf.x) ≤
        ENNReal.ofReal (∑ i, cf.t i ^ r g))
    (hq : 0 < q) (hq6 : q ≤ 1 / 6) (hs : 2 * q / (cc * g) ≤ 1) (hqν : q * (1 + 2 * ν) ≤ ν)
    (hq4 : 4 * q / cc ≤ 1) (hεaq : εa g ≤ q)
    (hqJ : (q⁻¹) ^ p g * Real.exp (-(Scales.J g / 2)) ≤ q)
    (hrad : 2 * Real.exp 1 * Real.exp (-b / g) ≤ Real.exp (-(b / 2) / g))
    (hX : IsPot g X) (hXb : BddAbove (Set.range X))
    (hMX : ENNReal.ofReal ((1 - εa g) * price g X) ≤ momentSum ⊤ g X)
    (hPL : PackedList g ν b X m Y c t) (hx : ∀ i, Y i (x i) ≠ 0) {Cf : ℝ} (hCf : 0 ≤ Cf)
    (hfirst : price g X - ∑ i, t i ^ r g ≤ Cf * Real.exp (-(Scales.J g / 2)) * price g X) :
    c' * r g * (g * g ^ M * (g ^ 2 / 3) * Real.exp (-(Scales.J g / 200))) *
        ∑ i ∈ badSet g t x, t i ^ r g ≤ (8 / cc + 1 + CM * Cf) * q * price g X := by
  have hg1 : g ≤ 1 := by linarith
  have hg1' : g < 1 := by linarith
  have hq2 : q < 1 / 2 := by linarith
  have hP : 0 ≤ price g X := price_nonneg hX.nonneg
  have hp2 : p g ≤ 2 := by show 1 + g ≤ 2; linarith
  have hqp : ((1 - q)⁻¹) ^ p g ≤ 3 / 2 := by
    have h1 : 1 ≤ (1 - q)⁻¹ := (one_le_inv₀ (by linarith)).2 (by linarith)
    have h2 : (1 - q)⁻¹ ≤ 6 / 5 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      linarith
    calc ((1 - q)⁻¹) ^ p g ≤ ((1 - q)⁻¹) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hp2
      _ ≤ (6 / 5 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow (by linarith) h2 (by norm_num)
      _ ≤ 3 / 2 := by rw [Real.rpow_two]; norm_num
  have hJ1 := one_le_J hg hg1
  have hJs : 2 * (2 * q / (cc * g)) ≤ Scales.J g / g := by
    have e : 2 * (2 * q / (cc * g)) = 4 * q / cc / g := by
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hg.le
  have hεa1 : εa g ≤ 1 := by linarith
  have hδ₁ : 0 ≤ Cf * Real.exp (-(Scales.J g / 2)) := mul_nonneg hCf (Real.exp_pos _).le
  have hgain := gain_bound hg hg1 hν hcc hch hCM hCM0 hc' hspec hq hq2 hs hqp hqν hrad hJs hX
    hXb hεa1 hMX hPL hx hfirst hδ₁
  have ht := hPL.t_pos
  have hpb : ∀ i, t i ≤ pole ((1 - q)⁻¹ • Y i) ∧
      pole ((1 - q)⁻¹ • Y i) ≤ t i * Real.exp (2 * q / (cc * g)) :=
    fun i => pole_smul_bounds hcc hch hg hg1 hq hq2 hs (ht i) (hPL.template i)
  have hbad := bad_le_Gstar (t' := fun i => pole ((1 - q)⁻¹ • Y i)) hg hg1'
    (Real.rpow_nonneg hg.le M) hs ht (fun i => (hpb i).1) (fun i => (hpb i).2) hPL.packed hx
  have hsum' : ∑ i, pole ((1 - q)⁻¹ • Y i) ^ r g ≤ Real.exp (4 * q / cc) * ∑ i, t i ^ r g := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hti := ht i
    calc pole ((1 - q)⁻¹ • Y i) ^ r g ≤ (t i * Real.exp (2 * q / (cc * g))) ^ r g :=
          Real.rpow_le_rpow (hti.le.trans (hpb i).1) (hpb i).2 (LTFixedRank.Exps.r_pos hg).le
      _ = Real.exp (4 * q / cc) * t i ^ r g := by
          rw [Real.mul_rpow hti.le (Real.exp_pos _).le, ← Real.exp_mul]
          have e : 2 * q / (cc * g) * r g = 4 * q / cc := by
            show 2 * q / (cc * g) * (2 * g) = 4 * q / cc
            field_simp
            ring
          rw [e, mul_comm]
  have hsumP : ∑ i, t i ^ r g ≤ price g X := by
    obtain ⟨h1, h2⟩ := sum_rpow_le_price hg hX hPL
    have hY : ∀ i, IsPot g (Y i) := fun i =>
      (admissible_of_isTemplateAt hg (ht i) (hPL.template i)).isPot
    have h3 : 0 ≤ price g (X - fun y => ∑ i, Y i y) :=
      price_nonneg (hX.sub_of_le (isPot_sum Finset.univ hY) hPL.sum_le).nonneg
    linarith
  have hsum0 : 0 ≤ ∑ i, t i ^ r g := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ht i).le _
  have hexp : Real.exp (4 * q / cc) ≤ 1 + 8 * q / cc := by
    have h0 : 0 ≤ 4 * q / cc := by positivity
    have h := Real.abs_exp_sub_one_sub_id_le (x := 4 * q / cc) (by rw [abs_of_nonneg h0]; exact hq4)
    have h' := (abs_le.1 h).2
    have hsq : (4 * q / cc) ^ 2 ≤ 4 * q / cc := by nlinarith
    have e : 8 * q / cc = 2 * (4 * q / cc) := by ring
    linarith
  have hCMt : CM * ((q⁻¹) ^ p g * (Cf * Real.exp (-(Scales.J g / 2)) * price g X)) ≤
      CM * Cf * q * price g X := by
    have h := mul_le_mul_of_nonneg_left hqJ (mul_nonneg hCM0 hCf)
    have h' := mul_le_mul_of_nonneg_right h hP
    calc CM * ((q⁻¹) ^ p g * (Cf * Real.exp (-(Scales.J g / 2)) * price g X))
        = CM * Cf * ((q⁻¹) ^ p g * Real.exp (-(Scales.J g / 2))) * price g X := by ring
      _ ≤ CM * Cf * q * price g X := h'
  have hES : Real.exp (4 * q / cc) * ∑ i, t i ^ r g ≤ (1 + 8 * q / cc) * price g X :=
    mul_le_mul hexp hsumP hsum0 (by positivity)
  have hεaP : εa g * price g X ≤ q * price g X := mul_le_mul_of_nonneg_right hεaq hP
  have hcr : 0 ≤ c' * r g := mul_nonneg hc' (LTFixedRank.Exps.r_pos hg).le
  have hbad' := mul_le_mul_of_nonneg_left hbad hcr
  have e4 : c' * r g * (g * g ^ M * (g ^ 2 / 3) * Real.exp (-(Scales.J g / 200))) *
      ∑ i ∈ badSet g t x, t i ^ r g = c' * r g * (g * g ^ M * (g ^ 2 / 3) *
        Real.exp (-(Scales.J g / 200)) * ∑ i ∈ badSet g t x, t i ^ r g) := by ring
  have e5 : (8 / cc + 1 + CM * Cf) * q * price g X =
      8 * q / cc * price g X + q * price g X + CM * Cf * q * price g X := by ring
  have e6 : (1 + 8 * q / cc) * price g X = price g X + 8 * q / cc * price g X := by ring
  rw [e4, e5]
  rw [e6] at hES
  linarith

end GainBound

/-! ### The final bookkeeping of the weights -/

theorem eventually_exp_neg_J_le {c C N : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.exp (-(c * Scales.J g)) ≤ C * g ^ N := by
  filter_upwards [eventually_exp_neg_le (a := 50 / 1000) (c := c) (C := C) (N := N)
    (by norm_num) hc hC] with g hg
  exact hg

/-- `δ₁ + δ₂ + δ₁/ε_J ≤ ε_J` for `δ₁ = C_f e^{-J/2}` and
`δ₂ = K e^{-J/5}/(c' r g λ (g²/3) e^{-J/200})`, `λ = g^M`, once
`e^{-3J/10} ≤ 1/(4C_f + 1)` and `e^{-19J/200} ≤ c'/(3K) g^{M+4}`. -/
theorem weight_cond {g M c' K Cf : ℝ} (hg : 0 < g) (hc' : 0 < c') (hK : 0 < K) (hCf : 0 ≤ Cf)
    (hw1 : Real.exp (-(3 / 10 * Scales.J g)) ≤ 1 / (4 * Cf + 1))
    (hw2 : Real.exp (-(19 / 200 * Scales.J g)) ≤ c' / (3 * K) * g ^ (M + 4)) :
    Cf * Real.exp (-(Scales.J g / 2)) +
        K * Real.exp (-(1 / 5 * Scales.J g)) /
          (c' * r g * (g * g ^ M * (g ^ 2 / 3) * Real.exp (-(Scales.J g / 200)))) +
        Cf * Real.exp (-(Scales.J g / 2)) / εJ g ≤ εJ g := by
  unfold εJ
  set u := Scales.J g with hu
  have hu0 : 0 < u := Scales.J_pos hg
  have hE := Real.exp_pos (-(u / 10))
  have h1 : (4 * Cf + 1) * Real.exp (-(3 / 10 * u)) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hw1
    linarith
  have e1 : Real.exp (-(2 / 5 * u)) = Real.exp (-(3 / 10 * u)) * Real.exp (-(u / 10)) := by
    rw [← Real.exp_add]
    ring_nf
  have h2 : Cf * Real.exp (-(u / 2)) ≤ Cf * Real.exp (-(2 / 5 * u)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hCf
  have e2 : Cf * Real.exp (-(u / 2)) / Real.exp (-(u / 10)) = Cf * Real.exp (-(2 / 5 * u)) := by
    rw [mul_div_assoc, ← Real.exp_sub]
    ring_nf
  have h3 : 2 * (Cf * Real.exp (-(2 / 5 * u))) ≤ Real.exp (-(u / 10)) / 2 := by
    rw [e1]
    have h4 : 0 ≤ Real.exp (-(3 / 10 * u)) := (Real.exp_pos _).le
    have h5 : 4 * Cf * Real.exp (-(3 / 10 * u)) ≤ 1 := by linarith
    have h6 := mul_le_mul_of_nonneg_right h5 hE.le
    linarith
  have hden : 0 < c' * r g * (g * g ^ M * (g ^ 2 / 3) * Real.exp (-(u / 200))) := by
    have := LTFixedRank.Exps.r_pos hg
    positivity
  have h7 : K * Real.exp (-(1 / 5 * u)) /
      (c' * r g * (g * g ^ M * (g ^ 2 / 3) * Real.exp (-(u / 200)))) ≤
      Real.exp (-(u / 10)) / 2 := by
    rw [div_le_iff₀ hden]
    have e3 : Real.exp (-(1 / 5 * u)) =
        Real.exp (-(19 / 200 * u)) * (Real.exp (-(u / 10)) * Real.exp (-(u / 200))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      ring_nf
    have e4 : g ^ (M + 4) = g ^ M * g ^ 4 := by
      rw [Real.rpow_add hg, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hr : r g = 2 * g := rfl
    rw [e3, hr]
    rw [e4] at hw2
    have h8 : K * Real.exp (-(19 / 200 * u)) ≤ c' / 3 * (g ^ M * g ^ 4) := by
      have h9 := mul_le_mul_of_nonneg_left hw2 hK.le
      have e5 : K * (c' / (3 * K) * (g ^ M * g ^ 4)) = c' / 3 * (g ^ M * g ^ 4) := by
        field_simp
      linarith
    have hB : 0 ≤ Real.exp (-(u / 10)) * Real.exp (-(u / 200)) := by positivity
    have h10 := mul_le_mul_of_nonneg_right h8 hB
    calc K * (Real.exp (-(19 / 200 * u)) * (Real.exp (-(u / 10)) * Real.exp (-(u / 200))))
        = K * Real.exp (-(19 / 200 * u)) * (Real.exp (-(u / 10)) * Real.exp (-(u / 200))) := by
          ring
      _ ≤ c' / 3 * (g ^ M * g ^ 4) * (Real.exp (-(u / 10)) * Real.exp (-(u / 200))) := h10
      _ = Real.exp (-(u / 10)) / 2 *
          (c' * (2 * g) * (g * g ^ M * (g ^ 2 / 3) * Real.exp (-(u / 200)))) := by ring
  rw [e2]
  linarith

end LTSmallExp.Selection.Extract
