import LTSmallExp.Local.Matrix.Iteration.Interior
import LTSmallExp.Local.Matrix.Iteration.Near
import LTSmallExp.Local.Matrix.Iteration.Strips
import LTSmallExp.Local.Matrix.Iteration.Traces
import LTSmallExp.Local.Matrix.Strip
import LTSmallExp.Local.Matrix.Ring

/-!
# Deleting a disk above `k₀` (paper, lines 779–788)

Blueprint `local-iteration.md` §5, steps 2 and 3. `matrix_bound`: for `1 ≤ R ≤ e^T` and `u ≤ R`
there is a collection `J(R) ⊆ J ⊆ J(2R)` with

`|J| k₀^r + ∫_{(k₀,1]} (n₊M - n₊M_{Jᶜ}) d(k^r) + (cg/T) P(u) ≤ Σ_{i ∈ J} p_i^r + (Cν + η)(1 + Q_R)`.

Proof. `N = ⌈T⁷⌉` strips `(1 + (k-1)/N) R < |x_i - c| ≤ (1 + k/N) R`; `J = J((1 + k/N) R)` and the
interior `I = J((1 + (k-1)/N) R)`.
1. *Rows.* The sites of `J ∖ I` are removed one at a time (`dkr_telescope_rows`): a regular site
   (`σ_i ≥ -20T`, a neighbour within `R`) by (strip) (`strip_main`) with `v_i = p_i d_i`, any
   other site at cost one, i.e. `p_i^r + 2ν`; there are at most `C(1 + D(4R)) + 25` of those
   (`card_lowMarks_le`, `card_isolated_le`). The errors of (strip) are summed by (pairs)
   (`exists_nnDist`, `strip_err_le`) to `C g T⁵ P(4R) + o(1)`, and the strip `k` is chosen to
   carry at most `1/N` of it (`exists_strip_le`): `≤ (C/T)(g/T) P(4R) + o(1)`.
2. *Ring.* `I` splits off from the sites beyond the strip by (ring) (`ring_main`) at cost
   `C g T³ · 2N = o(1)`.
3. *Interior.* `interior_damped_le` for `I`, with `e^{r s̄_i} ≤ p_i^r + 2ν 1_{σ_i < -20T}`,
   `r k₀^r tr M̄_I(k₀)₋ ≤ 2gC T(1 + D(4R))` (`negTrace_raised_le`) and `P(I) ≥ P(u)`.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank.Exps (r)

open Classical in
/-- **Deleting a disk above `k₀`** (lines 779–788). -/
theorem matrix_bound : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ ν η : ℝ, 0 < ν → 0 < η → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x →
        ∀ (c₀ : Plane) (R u : ℝ), 1 ≤ R → R ≤ Real.exp (Scales.T g) → u ≤ R →
        ∃ J : Finset (Fin m), sitesNear x c₀ R ⊆ J ∧ J ⊆ sitesNear x c₀ (2 * R) ∧
          (J.card : ℝ) * Real.exp (-(25 * Scales.T g)) ^ r g +
              dkr (r g) (fun k => subIdx (markMat (markAt g b Z x) x k) Finset.univ -
                subIdx (markMat (markAt g b Z x) x k) Jᶜ) (Real.exp (-(25 * Scales.T g))) 1 +
              c * g / Scales.T g * excessInt g b Z x (sitesNear x c₀ u) ≤
            ∑ i ∈ J, poleAt g b Z x i ^ r g + (C * ν + η) * (1 + iterQ g b Z x c₀ R) := by
  intro b csep hb hcsep
  obtain ⟨C_low, hC_low, hlow⟩ := card_lowMarks_le b csep hb hcsep
  obtain ⟨C_neg, hC_neg, hneg⟩ := negTrace_raised_le b csep hb hcsep
  obtain ⟨c_I, hc_I, hint⟩ := interior_damped_le b csep hb hcsep
  obtain ⟨C_w, hC_w, hnn⟩ := exists_nnDist
  obtain ⟨C_s, hC_s, hstrip⟩ := strip_main csep hcsep
  obtain ⟨C_r, hC_r, hring⟩ := ring_main csep hcsep
  refine ⟨2 * (2 * C_low + 25), c_I, by positivity, hc_I, fun ν η hν hη => ?_⟩
  set K₀ : ℝ := (8 / csep + 1) ^ 2 with hK₀
  have hK₀pos : 0 < K₀ := by positivity
  set A₁ : ℝ := 14762 * C_s * C_w with hA₁
  have hA₁pos : 0 < A₁ := by positivity
  have hexp7 : ∀ᶠ g in 𝓝[>] 0, Scales.T g ^ 7 * Real.exp (-Scales.T g) ≤ 1 / 4 :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 7).comp Scales.tendsto_T).eventually
      (ge_mem_nhds (by norm_num))
  filter_upwards [hlow ν, hneg ν, hint ν, hstrip,
    Scales.tendsto_T.eventually_ge_atTop (max 1 (8 * A₁ / η)),
    eventually_g_mul_T_pow_le (k := 1) (by norm_num)
      (show (0 : ℝ) < min (1 / 100) (η / (16 * C_neg)) by positivity),
    eventually_g_mul_T_pow_le (k := 10) (by norm_num)
      (show (0 : ℝ) < η / (64 * C_r) by positivity), hexp7,
    Ioo_mem_nhdsGT (show (0 : ℝ) < min (1 / 2) (η / (24 * C_s * K₀)) by positivity)]
    with g hlowg hnegg hintg hstripg hTg hgT hgT10 hexp7g hgs n Cs lam ε Z m x H c₀ R u hR1 hR hu
  have hg : 0 < g := hgs.1
  set T := Scales.T g with hT
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hTg
  have hA₁T : A₁ / T ≤ η / 8 := by
    rw [div_le_iff₀ (by linarith)]
    have h := (le_max_right 1 (8 * A₁ / η)).trans hTg
    rw [div_le_iff₀ hη] at h
    linarith
  rw [pow_one] at hgT
  have hgT1 : g * T ≤ 1 / 100 := hgT.trans (min_le_left _ _)
  have hgT2 : g * T ≤ η / (16 * C_neg) := hgT.trans (min_le_right _ _)
  have hg1 : g ≤ 1 / 2 := hgs.2.le.trans (min_le_left _ _)
  have hg2 : g ≤ η / (24 * C_s * K₀) := hgs.2.le.trans (min_le_right _ _)
  set k₀ := Real.exp (-(25 * T)) with hk₀
  have hk₀pos : 0 < k₀ := Real.exp_pos _
  have hk₀1 : k₀ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hρpos : 0 < r g := LTFixedRank.Exps.r_pos hg
  have hρ : r g = 2 * g := rfl
  have hρ1 : r g ≤ 1 := by rw [hρ]; linarith
  have hκ0 : 0 ≤ k₀ ^ r g := Real.rpow_nonneg hk₀pos.le _
  have hκ1 : k₀ ^ r g ≤ 1 := Real.rpow_le_one hk₀pos.le hk₀1 hρpos.le
  have hx := H.sites_injective hcsep
  set J4 := sitesNear x c₀ (4 * R) with hJ4
  set D := staticNeg g b Z x J4 with hD
  set P := excessInt g b Z x J4 with hP
  set Q := iterQ g b Z x c₀ R with hQ
  have hQdef : Q = D + g / T * P := rfl
  have hD0 : 0 ≤ D := staticNeg_nonneg _ _ _ _ _
  have hP0 : 0 ≤ P := excessInt_nonneg _ _ _ _ _
  have hgTP : 0 ≤ g / T * P := by positivity
  have hDQ : D ≤ Q := by linarith
  have hPQ : g / T * P ≤ Q := by linarith
  have hJ24 : sitesNear x c₀ (2 * R) ⊆ J4 := sitesNear_mono x c₀ (by linarith)
  have hlow' : ((J4.filter fun i => markAt g b Z x i < -(3 * T)).card : ℝ) ≤
      C_low * (1 + D) := hlowg n Cs lam ε Z m x H c₀ R hR1 hR
  -- the number of strips
  set N : ℕ := ⌈T ^ 7⌉₊ with hNdef
  have hT7 : 1 ≤ T ^ 7 := one_le_pow₀ hT1
  have hN1 : T ^ 7 ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) ≤ 2 * T ^ 7 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ T ^ 7 by positivity)
    linarith
  have hNpos : 0 < N := Nat.cast_pos.1 (show (0 : ℝ) < N by linarith)
  have hNR : (0 : ℝ) < N := Nat.cast_pos.2 hNpos
  -- nearest neighbours of the regular sites
  obtain ⟨d, hd, hwsum⟩ := hnn g b Z m x hx hg hT1 hgT1 (fun i => H.cores.pole_pos i)
    (fun i => H.markAt_nonpos i) c₀ R (by linarith)
  set G := regSites g b Z x c₀ R with hG
  set err : Fin m → ℝ := fun i => C_s * g * (T + (1 + poleAt g b Z x i * d i) ^ 2) *
    Real.exp (-(2 * (poleAt g b Z x i * d i))) with herr
  have hv0 : ∀ i ∈ G, 0 ≤ poleAt g b Z x i * d i := fun i hi =>
    mul_nonneg (H.cores.pole_pos i).le (hd i hi).1
  have herr0 : ∀ i ∈ G, 0 ≤ err i := fun i hi => by
    have := hv0 i hi
    positivity
  have hGcard : (G.card : ℝ) ≤ K₀ * Real.exp (2 * T) := by
    have h1 : G.card ≤ J4.card :=
      Finset.card_le_card ((regSites_subset g b Z x c₀ R).trans hJ24)
    have h2 := H.card_sitesNear_le_exp hcsep hg c₀ hR
    have h1' : (G.card : ℝ) ≤ J4.card := by exact_mod_cast h1
    linarith
  have herrsum : ∑ i ∈ G, err i ≤ A₁ * g * T ^ 5 * P + 3 * C_s * K₀ * g := by
    have h1 : ∀ i ∈ G, err i ≤ C_s * 14762 * g * T ^ 4 *
        (Real.exp (-(2 * (poleAt g b Z x i * d i))) / (1 + poleAt g b Z x i * d i) ^ 2) +
          C_s * (3 * g * Real.exp (-(10 * T))) := fun i hi => by
      have := strip_err_le hg.le hT1 (hv0 i hi)
      have h := mul_le_mul_of_nonneg_left this hC_s.le
      simp only [herr]
      linarith
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h2
    have h3 : C_s * 14762 * g * T ^ 4 * ∑ i ∈ G, Real.exp (-(2 * (poleAt g b Z x i * d i))) /
        (1 + poleAt g b Z x i * d i) ^ 2 ≤ C_s * 14762 * g * T ^ 4 * (C_w * T * P) :=
      mul_le_mul_of_nonneg_left hwsum (by positivity)
    have h4 : (G.card : ℝ) * (3 * g * Real.exp (-(10 * T))) ≤ 3 * K₀ * g := by
      have he : Real.exp (2 * T) * Real.exp (-(10 * T)) ≤ 1 := by
        rw [← Real.exp_add]
        exact Real.exp_le_one_iff.2 (by linarith)
      have := mul_le_mul_of_nonneg_right hGcard
        (show (0 : ℝ) ≤ 3 * g * Real.exp (-(10 * T)) by positivity)
      have h5 : K₀ * Real.exp (2 * T) * (3 * g * Real.exp (-(10 * T))) =
          3 * K₀ * g * (Real.exp (2 * T) * Real.exp (-(10 * T))) := by ring
      have h6 := mul_le_mul_of_nonneg_left he (show (0 : ℝ) ≤ 3 * K₀ * g by positivity)
      linarith
    have h7 : C_s * 14762 * g * T ^ 4 * (C_w * T * P) = A₁ * g * T ^ 5 * P := by
      rw [hA₁]; ring
    have h9 := mul_le_mul_of_nonneg_left h4 hC_s.le
    linarith
  -- the strip
  obtain ⟨k, hk1, hkN, hkerr⟩ := exists_strip_le x c₀ (R := R) (by linarith) hNpos G
    (regSites_subset g b Z x c₀ R) err herr0
  set t₁ : ℝ := 1 + ((k : ℝ) - 1) / N with ht₁
  set t₂ : ℝ := 1 + (k : ℝ) / N with ht₂
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkNR : (k : ℝ) ≤ N := by exact_mod_cast hkN
  have ht₁1 : 1 ≤ t₁ := by
    have : 0 ≤ ((k : ℝ) - 1) / N := div_nonneg (by linarith) hNR.le
    linarith
  have ht₂2 : t₂ ≤ 2 := by
    have : (k : ℝ) / N ≤ 1 := (div_le_one hNR).2 hkNR
    linarith
  have ht₁₂ : t₂ - t₁ = 1 / N := by rw [ht₁, ht₂]; ring
  have ht₁₂' : t₁ < t₂ := by
    have : (0 : ℝ) < 1 / N := by positivity
    linarith
  set I := sitesNear x c₀ (t₁ * R) with hI
  set J := sitesNear x c₀ (t₂ * R) with hJ
  set Rows := J \ I with hRows
  have hR0 : 0 < R := by linarith
  have hIJ : I ⊆ J := sitesNear_mono x c₀
    (mul_le_mul_of_nonneg_right ht₁₂'.le hR0.le)
  have hRI : sitesNear x c₀ R ⊆ I := sitesNear_mono x c₀ (le_mul_of_one_le_left hR0.le ht₁1)
  have hJ2 : J ⊆ sitesNear x c₀ (2 * R) := sitesNear_mono x c₀
    (mul_le_mul_of_nonneg_right ht₂2 hR0.le)
  have hI4 : I ⊆ J4 := (hIJ.trans hJ2).trans hJ24
  have huI : sitesNear x c₀ u ⊆ I :=
    sitesNear_mono x c₀ (hu.trans (le_mul_of_one_le_left hR0.le ht₁1))
  refine ⟨J, hRI.trans hIJ, hJ2, ?_⟩
  -- integrability
  have hIK : ∀ K : Finset (Fin m), IntegrableOn
      (fun k => subIdx (markMat (markAt g b Z x) x k) K * (r g * k ^ (r g - 1)))
      (Set.Ioc k₀ 1) := fun K => integrableOn_dkr_subIdx_markMat _ x K hk₀pos 1
  have hIK2 : ∀ K K' : Finset (Fin m), IntegrableOn
      (fun k => (subIdx (markMat (markAt g b Z x) x k) K -
        subIdx (markMat (markAt g b Z x) x k) K') * (r g * k ^ (r g - 1))) (Set.Ioc k₀ 1) :=
    fun K K' => ((hIK K).sub (hIK K')).congr_fun
      (fun k _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioc
  -- 1. rows
  set e : Fin m → ℝ := fun i => poleAt g b Z x i ^ r g + (if i ∈ G then err i else 2 * ν)
    with he
  have hrow : ∀ i ∈ Rows, ∀ K : Finset (Fin m), i ∈ K →
      k₀ ^ r g + dkr (r g) (fun k => subIdx (markMat (markAt g b Z x) x k) K -
        subIdx (markMat (markAt g b Z x) x k) (K.erase i)) k₀ 1 ≤ e i := by
    intro i _ K hiK
    by_cases hiG : i ∈ G
    · have hp : 0 < poleAt g b Z x i := H.cores.pole_pos i
      obtain ⟨hd0, -, hdj⟩ := hd i hiG
      obtain ⟨-, hσ20, -⟩ := mem_regSites.1 hiG
      have hexp : Real.exp (markAt g b Z x i) = poleAt g b Z x i := Real.exp_log hp
      have h := hstripg (markAt g b Z x) x H.cores.sep K i (poleAt g b Z x i * d i) hiK
        (hv0 i hiG) (fun j _ hji => by
          rw [hexp]; exact mul_le_mul_of_nonneg_left (hdj j hji) hp.le) hσ20
      rw [← H.pole_rpow_eq i] at h
      show _ ≤ poleAt g b Z x i ^ r g + (if i ∈ G then err i else 2 * ν)
      rw [ite_eq_left hiG]
      exact h
    · have h1 := remove_site_le_one (markAt g b Z x) x K i hρpos hk₀pos hk₀1
      have h2 := H.one_le_pole_rpow_add hg.le i
      show _ ≤ poleAt g b Z x i ^ r g + (if i ∈ G then err i else 2 * ν)
      rw [ite_eq_right hiG]
      linarith
  have htel : (Rows.card : ℝ) * k₀ ^ r g +
      dkr (r g) (fun k => subIdx (markMat (markAt g b Z x) x k) Finset.univ -
        subIdx (markMat (markAt g b Z x) x k) (Finset.univ \ Rows)) k₀ 1 ≤ ∑ i ∈ Rows, e i :=
    dkr_telescope_rows (N := fun K k => subIdx (markMat (markAt g b Z x) x k) K) hIK e Rows hrow
      Finset.univ (Finset.subset_univ _)
  have hirr : ((Rows.filter fun i => ¬ i ∈ G).card : ℝ) ≤ C_low * (1 + D) + 25 := by
    have hsub : Rows.filter (fun i => ¬ i ∈ G) ⊆
        (J4.filter fun i => markAt g b Z x i < -(3 * T)) ∪
          ((sitesNear x c₀ (2 * R)).filter fun i => ∀ j, j ≠ i → R < dist (x i) (x j)) := by
      intro i hi
      obtain ⟨hiR, hiG⟩ := Finset.mem_filter.1 hi
      have hiJ2 : i ∈ sitesNear x c₀ (2 * R) := hJ2 (Finset.mem_sdiff.1 hiR).1
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h1 : markAt g b Z x i < -(20 * T)
      · exact Or.inl ⟨hJ24 hiJ2, by linarith⟩
      · refine Or.inr ⟨hiJ2, fun j hji => ?_⟩
        by_contra h2
        push Not at h2
        exact hiG (mem_regSites.2 ⟨hiJ2, not_lt.1 h1, j, hji, h2⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h3 := card_isolated_le x c₀ hR0
    have h1' : ((Rows.filter fun i => ¬ i ∈ G).card : ℝ) ≤
        ((J4.filter fun i => markAt g b Z x i < -(3 * T)).card : ℝ) +
          (((sitesNear x c₀ (2 * R)).filter
            fun i => ∀ j, j ≠ i → R < dist (x i) (x j)).card : ℝ) := by
      exact_mod_cast h1
    linarith
  have hesum : ∑ i ∈ Rows, e i ≤ ∑ i ∈ Rows, poleAt g b Z x i ^ r g +
      ∑ i ∈ Rows ∩ G, err i + 2 * ν * ((Rows.filter fun i => ¬ i ∈ G).card : ℝ) := by
    simp only [he]
    rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.sum_const,
      nsmul_eq_mul]
    linarith
  -- the errors of (strip) on the chosen strip
  have hE1 : ∑ i ∈ Rows ∩ G, err i ≤ η / 8 * Q + η / 8 := by
    have h1 : ∑ i ∈ Rows ∩ G, err i ≤ (A₁ * g * T ^ 5 * P + 3 * C_s * K₀ * g) / N :=
      hkerr.trans (div_le_div_of_nonneg_right herrsum hNR.le)
    have h2 : A₁ * g * T ^ 5 * P / N ≤ A₁ / T * (g / T * P) := by
      calc A₁ * g * T ^ 5 * P / N ≤ A₁ * g * T ^ 5 * P / T ^ 7 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hN1
        _ = A₁ / T * (g / T * P) := by field_simp
    have h3 : A₁ / T * (g / T * P) ≤ η / 8 * Q :=
      (mul_le_mul_of_nonneg_right hA₁T hgTP).trans
        (mul_le_mul_of_nonneg_left hPQ (by positivity))
    have h4 : 3 * C_s * K₀ * g / N ≤ η / 8 := by
      have h5 : 3 * C_s * K₀ * g / N ≤ 3 * C_s * K₀ * g :=
        div_le_self (by positivity) (by exact_mod_cast hNpos)
      have h6 : 3 * C_s * K₀ * g ≤ η / 8 := by
        have := mul_le_mul_of_nonneg_left hg2 (show (0 : ℝ) ≤ 3 * C_s * K₀ by positivity)
        have h7 : 3 * C_s * K₀ * (η / (24 * C_s * K₀)) = η / 8 := by field_simp; ring
        linarith
      linarith
    rw [add_div] at h1
    linarith
  -- 2. ring
  set S' := Finset.univ \ Rows with hS'
  have hS'I : S' \ I = Jᶜ := by
    ext i
    simp only [hS', hRows, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_compl]
    constructor
    · rintro ⟨h1, h2⟩ hiJ
      exact h1 ⟨hiJ, h2⟩
    · intro hiJ
      exact ⟨fun h => hiJ h.1, fun hiI => hiJ (hIJ hiI)⟩
  have hIS' : I ⊆ S' := fun i hi =>
    Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.1 h).2 hi⟩
  have hIin : ∀ i ∈ I, dist (x i) c₀ ≤ t₁ * R := fun i hi => (Finset.mem_filter.1 hi).2
  have hSout : ∀ i ∈ S', i ∉ I → t₂ * R ≤ dist (x i) c₀ := by
    intro i hiS hiI
    have hiRows : i ∉ Rows := (Finset.mem_sdiff.1 hiS).2
    have hiJ : i ∉ J := fun hiJ => hiRows (Finset.mem_sdiff.2 ⟨hiJ, hiI⟩)
    have : ¬ dist (x i) c₀ ≤ t₂ * R := fun h => hiJ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    linarith [not_le.1 this]
  have hgapeq : t₂ * R - t₁ * R = R / N := by
    rw [← sub_mul, ht₁₂]; ring
  have hgap : Real.exp (-T) ≤ t₂ * R - t₁ * R := by
    rw [hgapeq, le_div_iff₀ hNR]
    have h1 : Real.exp (-T) * N ≤ Real.exp (-T) * (2 * T ^ 7) :=
      mul_le_mul_of_nonneg_left hN2 (Real.exp_pos _).le
    linarith
  have hR₂ : t₂ * R ≤ Real.exp (2 * T) := by
    have h2 : (2 : ℝ) ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
    have h3 : t₂ * R ≤ 2 * Real.exp T :=
      mul_le_mul ht₂2 hR hR0.le (by norm_num)
    have h4 : 2 * Real.exp T ≤ Real.exp T * Real.exp T :=
      mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    rw [show 2 * T = T + T by ring, Real.exp_add]
    linarith
  have ht12 : t₁ * R < t₂ * R := mul_lt_mul_of_pos_right ht₁₂' hR0
  have hring' := hring (markAt g b Z x) x H.cores.sep S' I c₀ T (t₁ * R) (t₂ * R) (r g) k₀ 1
    hIS' hIin hSout hT1 (by positivity) ht12 hgap hR₂ hρpos hρ1 le_rfl hk₀1 le_rfl
  have hringle : C_r * r g * T ^ 3 * (t₂ * R) / (t₂ * R - t₁ * R) ≤ η / 8 := by
    have h1 : C_r * r g * T ^ 3 * (t₂ * R) / (t₂ * R - t₁ * R) =
        C_r * r g * T ^ 3 * (t₂ * N) := by
      rw [hgapeq]; field_simp
    have h2 : t₂ * N ≤ 2 * (2 * T ^ 7) := mul_le_mul ht₂2 hN2 hNR.le (by norm_num)
    have h3 : C_r * r g * T ^ 3 * (t₂ * N) ≤ C_r * r g * T ^ 3 * (2 * (2 * T ^ 7)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : C_r * r g * T ^ 3 * (2 * (2 * T ^ 7)) = 8 * C_r * (g * T ^ 10) := by
      rw [hρ]; ring
    have h5 : 8 * C_r * (g * T ^ 10) ≤ η / 8 := by
      have := mul_le_mul_of_nonneg_left hgT10 (show (0 : ℝ) ≤ 8 * C_r by positivity)
      have h6 : 8 * C_r * (η / (64 * C_r)) = η / 8 := by field_simp; ring
      linarith
    linarith
  have hX2 : dkr (r g) (fun k => subIdx (markMat (markAt g b Z x) x k) S' -
      subIdx (markMat (markAt g b Z x) x k) I -
        subIdx (markMat (markAt g b Z x) x k) (S' \ I)) k₀ 1 ≤ η / 8 :=
    (le_abs_self _).trans (hring'.trans hringle)
  rw [dkr_sub (hIK2 S' I) (hIK _), dkr_sub (hIK _) (hIK _), hS'I] at hX2
  rw [dkr_sub (hIK _) (hIK _)] at htel
  -- 3. interior
  have hint' : (I.card : ℝ) * k₀ ^ r g +
      dkr (r g) (fun k => subIdx (markMat (markAt g b Z x) x k) I) k₀ 1 +
      c_I * g / T * excessInt g b Z x I ≤
      ∑ i ∈ I, Real.exp (r g * raisedMark g b Z x i) +
        r g * k₀ ^ r g * Trace.negTrace (markMat (fun i : I => raisedMark g b Z x i)
          (fun i : I => x i) k₀) := hintg n Cs lam ε Z m x H I
  have hneg' : Trace.negTrace (markMat (fun i : I => raisedMark g b Z x i) (fun i : I => x i)
      k₀) ≤ C_neg * T * (1 + D) := hnegg n Cs lam ε Z m x H c₀ R I hR1 hR hI4
  have hE4 : r g * k₀ ^ r g * Trace.negTrace (markMat (fun i : I => raisedMark g b Z x i)
      (fun i : I => x i) k₀) ≤ η / 8 * (1 + D) := by
    have h1 := mul_le_mul_of_nonneg_left hneg' (mul_nonneg hρpos.le hκ0)
    have h2 : r g * k₀ ^ r g * (C_neg * T * (1 + D)) ≤ r g * (C_neg * T * (1 + D)) := by
      have := mul_le_mul_of_nonneg_right hκ1 (show (0 : ℝ) ≤ C_neg * T * (1 + D) by positivity)
      have h' := mul_le_mul_of_nonneg_left this hρpos.le
      linarith
    have h3 : r g * (C_neg * T * (1 + D)) = 2 * C_neg * (g * T) * (1 + D) := by rw [hρ]; ring
    have h4 : 2 * C_neg * (g * T) ≤ η / 8 := by
      have := mul_le_mul_of_nonneg_left hgT2 (show (0 : ℝ) ≤ 2 * C_neg by positivity)
      have h6 : 2 * C_neg * (η / (16 * C_neg)) = η / 8 := by field_simp; ring
      linarith
    have h5 := mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ 1 + D by linarith)
    linarith
  have hsumI : ∑ i ∈ I, Real.exp (r g * raisedMark g b Z x i) ≤
      ∑ i ∈ I, poleAt g b Z x i ^ r g + 2 * ν * C_low * (1 + D) := by
    have h1 : ∑ i ∈ I, Real.exp (r g * raisedMark g b Z x i) ≤
        ∑ i ∈ I, (poleAt g b Z x i ^ r g +
          2 * ν * (if markAt g b Z x i < -(20 * T) then 1 else 0)) :=
      Finset.sum_le_sum fun i _ => H.exp_raisedMark_le hg i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole] at h1
    have h2 : ((I.filter fun i => markAt g b Z x i < -(20 * T)).card : ℝ) ≤ C_low * (1 + D) := by
      refine le_trans ?_ hlow'
      refine Nat.cast_le.2 (Finset.card_le_card fun i hi => ?_)
      obtain ⟨hiI, hi20⟩ := Finset.mem_filter.1 hi
      exact Finset.mem_filter.2 ⟨hI4 hiI, by linarith⟩
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * ν by positivity)
    linarith
  have hPu : c_I * g / T * excessInt g b Z x (sitesNear x c₀ u) ≤
      c_I * g / T * excessInt g b Z x I :=
    mul_le_mul_of_nonneg_left (excessInt_mono hg b Z hx huI) (by positivity)
  -- 4. sum
  have hcard : (J.card : ℝ) = Rows.card + I.card := by
    rw [hRows]
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card hIJ).symm
  have hsumJ : ∑ i ∈ J, poleAt g b Z x i ^ r g =
      ∑ i ∈ Rows, poleAt g b Z x i ^ r g + ∑ i ∈ I, poleAt g b Z x i ^ r g :=
    (Finset.sum_sdiff hIJ).symm
  have hν1 : 2 * ν * ((Rows.filter fun i => ¬ i ∈ G).card : ℝ) ≤
      2 * ν * (C_low * (1 + D) + 25) := mul_le_mul_of_nonneg_left hirr (by positivity)
  have hν2 : 2 * ν * (C_low * (1 + D) + 25) + 2 * ν * C_low * (1 + D) ≤
      2 * (2 * C_low + 25) * ν * (1 + Q) := by
    have h1 : C_low * (1 + D) + 25 + C_low * (1 + D) ≤ (2 * C_low + 25) * (1 + Q) := by
      have := mul_le_mul_of_nonneg_left hDQ hC_low.le
      linarith
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * ν by positivity)
    linarith
  have hη1 : η / 8 * Q + η / 8 + η / 8 + η / 8 * (1 + D) ≤ η * (1 + Q) := by
    have := mul_le_mul_of_nonneg_left hDQ (show (0 : ℝ) ≤ η / 8 by positivity)
    have hQ0 : 0 ≤ η * Q := mul_nonneg hη.le (by linarith)
    linarith
  rw [dkr_sub (hIK _) (hIK _), hcard, hsumJ]
  linarith

end LTSmallExp.Local
