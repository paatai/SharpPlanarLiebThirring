import LTSmallExp.Selection.Mass
import LTSmallExp.Selection.Step.Price
import LTSmallExp.Selection.Step.Exclusion
import LTSmallExp.Selection.Step.Scales

/-!
# Building the new generation (paper, lines 1984–1998)

For a fixed small `g`, from the output of `(extract)` on `X` and the conclusion of `(cut)`:
the pieces `E_i = min(F_i, R)`; the survivors `ℒ` (candidates with
`𝒟(F_i, E_i) ≤ ε_J t_i^r`), numbered increasingly; centres `x_k` with `E_k(x_k) > 0`; the outer
residual `R_out = R - ∑_ℒ E_i`; the exclusions `ℰ` (survivors with
`𝒫(R_out 1_{B(x_k, 5T/t_k)}) > δ t_k^r/4`); and the cut `Sel ⊂ ℒ ∖ ℰ`.
-/

open MeasureTheory Metric Finset Real

noncomputable section

namespace LTSmallExp.Selection.OneStep

open LTFixedRank.Exps (p r)

/-- **The new generation** (paper, lines 1984–1998), at a fixed `g`, from the output of
`(extract)` on `X` and the conclusion of `(cut)`. -/
theorem build {g ν b c₀ C M : ℝ} (hg0 : 0 < g) (hb : 0 < b)
    (hsc : g ≤ 1 / 2 ∧ 1 ≤ Scales.K g ∧ εJ g + sqrt (Scales.τ g) / εJ g ≤ 1 / 2 ∧
      a₀ * Scales.J g + 2 ≤ 3 * B₀ g ∧ 3 * Scales.K g + 1 ≤ B₀ g / 2 ∧
      (60 * Scales.T₀ g / (a₀ * Scales.J g) + 1) ^ 2 * 2 ^ r g / (1 - 2 ^ (-r g)) *
        (8 / Scales.δ c₀ g) * (2 * εJ g + sqrt (Scales.τ g) / εJ g) ≤
        exp (-(b₀ * Scales.J g)))
    (hcut : ∀ (ι : Type) [Fintype ι] (x : ι → Plane) (t : ι → ℝ) (E : Finset ι),
        Nonempty ι → (∀ i, 0 < t i) →
        (∀ i j, i ≠ j → a₀ * scaleJ g ≤ slowDist x t i j) →
        ∑ i ∈ E, t i ^ (2 * g) ≤ exp (-(b₀ * scaleJ g)) * ∑ i, t i ^ (2 * g) →
        ∃ F : Finset ι, F.Nonempty ∧ Disjoint F E ∧
          (∀ i ∈ F, ∀ j, Arrow g x t i j → exp (1 / scaleT' g) * t i < t j → j ∈ F) ∧
          boundary g x t F ≤ C * (scaleT g / scaleJ g ^ 2) * Gnom g M x t F)
    {R X : Plane → ℝ} (hR : IsPot g R) (hRpos : 0 < price g R) (hRX : ∀ y, R y ≤ X y)
    (hX : IsPot g X) (hdist : priceDist g X R ≤ sqrt (Scales.τ g) * price g R)
    {n : ℕ} {F : Fin n → Plane → ℝ} {c : Fin n → Plane} {t : Fin n → ℝ}
    (ht : ∀ i, 0 < t i) (htmp : ∀ i, IsTemplateAt g ν b 2 (t i) (c i) (F i))
    (hFX : ∀ y, ∑ i, F i y ≤ X y) (hdisj : ∀ i j, i ≠ j → ∀ y, F i y = 0 ∨ F j y = 0)
    (hsepc : ∀ i j, i ≠ j → 3 * B₀ g ≤ min (t i) (t j) * dist (c i) (c j))
    (hmass : (1 - εJ g) * price g X ≤ ∑ i, t i ^ r g)
    (hloc : ∀ i, priceDist g ((ball (c i) (B₀ g / (2 * t i))).indicator X) (F i) ≤
      εJ g * t i ^ r g) :
    ∃ G : Gen, GenOK g ν b c₀ C M R G := by
  classical
  obtain ⟨hg2, hK1, hεs, hsepJ, hKB, hfin⟩ := hsc
  set ε := εJ g with hεdef
  set sτ := sqrt (Scales.τ g) with hsτdef
  have hε0 : 0 < ε := exp_pos _
  have hsτ0 : 0 ≤ sτ := sqrt_nonneg _
  have hsε0 : 0 ≤ sτ / ε := div_nonneg hsτ0 hε0.le
  have hε1 : ε ≤ 1 / 2 := by linarith
  have hr0 : 0 < r g := by show 0 < 2 * g; linarith
  have hJ0 : 0 < Scales.J g := by unfold Scales.J; positivity
  have hT0 : 0 < Scales.T₀ g := by unfold Scales.T₀; positivity
  have hexpb : exp (-b / g) ≤ 1 := by
    rw [exp_le_one_iff, neg_div]; exact neg_nonpos.2 (div_pos hb hg0).le
  -- templates and pieces
  have hFpot : ∀ i, IsPot g (F i) := fun i =>
    (admissible_of_isTemplateAt hg0 (ht i) (htmp i)).isPot
  have hpole : ∀ i, t i ^ r g ≤ price g (F i) := fun i => by
    have := pole_rpow_le_price hg0 (admissible_of_isTemplateAt hg0 (ht i) (htmp i))
    rwa [(htmp i).pole_eq (ht i)] at this
  have hFsupp : ∀ i y, F i y ≠ 0 → dist y (c i) ≤ exp (-b / g) / t i := fun i _ hy =>
    dist_le_of_isTemplateAt (ht i) (htmp i) hy
  set E : Fin n → Plane → ℝ := fun i y => min (F i y) (R y) with hEdef
  have hEpot : ∀ i, IsPot g (E i) := fun i => isPot_min (hFpot i) hR
  have hER : ∀ i y, E i y ≤ R y := fun _ _ => min_le_right _ _
  have hEF : ∀ i y, E i y ≤ F i y := fun _ _ => min_le_left _ _
  have hE0 : ∀ i y, F i y = 0 → E i y = 0 := fun i y h => by
    simp only [hEdef, h]; exact min_eq_left (hR.nonneg y)
  have hEdisj : ∀ i j, i ≠ j → ∀ y, E i y = 0 ∨ E j y = 0 := fun i j hij y =>
    (hdisj i j hij y).imp (hE0 i y) (hE0 j y)
  -- discarded candidates
  set L := univ.filter fun i => priceDist g (F i) (E i) ≤ ε * t i ^ r g with hL
  set D := univ.filter fun i => ¬ priceDist g (F i) (E i) ≤ ε * t i ^ r g with hD
  have hdisc : ε * ∑ i ∈ D, t i ^ r g ≤ sτ * price g R := by
    calc ε * ∑ i ∈ D, t i ^ r g = ∑ i ∈ D, ε * t i ^ r g := mul_sum _ _ _
      _ ≤ ∑ i ∈ D, priceDist g (F i) (E i) :=
          sum_le_sum fun i hi => (not_le.1 (mem_filter.1 hi).2).le
      _ ≤ priceDist g X R :=
          sum_priceDist_min_le hg0 D hFpot hX hR (fun y => (sum_le_sum_of_subset_of_nonneg
            (subset_univ D) (fun i _ _ => (hFpot i).nonneg y)).trans (hFX y)) hdisj hRX
      _ ≤ sτ * price g R := hdist
  have hpRX : price g R ≤ price g X :=
    price_mono hg0 hR.nonneg hX.memLp hX.nonneg hRX hR.measurable.aestronglyMeasurable
  have hsplit : ∑ i, t i ^ r g = ∑ i ∈ L, t i ^ r g + ∑ i ∈ D, t i ^ r g :=
    (sum_filter_add_sum_filter_not univ _ _).symm
  have hD' : ∑ i ∈ D, t i ^ r g ≤ sτ / ε * price g R := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε0]; linarith
  have hmL : (1 - ε - sτ / ε) * price g R ≤ ∑ i ∈ L, t i ^ r g := by
    have h2 : (1 - ε) * price g R ≤ (1 - ε) * price g X :=
      mul_le_mul_of_nonneg_left hpRX (by linarith)
    nlinarith
  have hmL2 : price g R / 2 ≤ ∑ i ∈ L, t i ^ r g := by nlinarith
  have hpE : ∀ i ∈ L, (1 - ε) * t i ^ r g ≤ price g (E i) := fun i hi => by
    have h1 := abs_price_sub_le_priceDist hg0 (hFpot i).nonneg (hFpot i).memLp
      (hEpot i).nonneg (hEpot i).memLp
    have h2 := (mem_filter.1 hi).2
    have h3 := hpole i
    have h4 := le_abs_self (price g (F i) - price g (E i))
    linarith
  -- the outer residual
  set Rout : Plane → ℝ := fun y => R y - ∑ i ∈ L, E i y with hRoutdef
  have hRout : IsPot g Rout := isPot_sub_sum L hEpot hR hER hEdisj
  have hpRout : price g Rout ≤ (2 * ε + sτ / ε) * price g R := by
    have h1 := sum_price_add_le hg0 L hEpot hR hER hEdisj
    have h2 : (1 - ε) * ∑ i ∈ L, t i ^ r g ≤ ∑ i ∈ L, price g (E i) := by
      rw [mul_sum]; exact sum_le_sum hpE
    have h3 : (1 - ε) * ((1 - ε - sτ / ε) * price g R) ≤ (1 - ε) * ∑ i ∈ L, t i ^ r g :=
      mul_le_mul_of_nonneg_left hmL (by linarith)
    have h4 : 0 ≤ ε * (sτ / ε) * price g R := by positivity
    have h5 : 0 ≤ ε ^ 2 * price g R := by positivity
    nlinarith
  -- numbering the survivors
  have hLne : L.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, sum_empty] at hmL2
    linarith
  set m := L.card with hm
  set σ : Fin m ↪o Fin n := L.orderEmbOfFin rfl with hσ
  have hσL : ∀ k, σ k ∈ L := fun k => L.orderEmbOfFin_mem rfl k
  have hsumσ : ∀ f : Fin n → ℝ, ∑ k : Fin m, f (σ k) = ∑ i ∈ L, f i := fun f => by
    conv_rhs => rw [← L.map_orderEmbOfFin_univ rfl]
    rw [sum_map]
    rfl
  have : Nonempty (Fin m) := ⟨⟨0, Finset.card_pos.2 hLne⟩⟩
  set tt : Fin m → ℝ := fun k => t (σ k) with htt
  -- recentring
  have hxex : ∀ k : Fin m, ∃ y, 0 < E (σ k) y := by
    intro k
    by_contra hne
    push Not at hne
    have hz : ∀ y, E (σ k) y = 0 := fun y => le_antisymm (hne y) ((hEpot _).nonneg y)
    have h0 : price g (E (σ k)) = 0 := by
      rw [price_eq]; simp [hz, Real.zero_rpow (LTFixedRank.Exps.p_pos hg0).ne']
    have h1 := hpE (σ k) (hσL k)
    have h2 : 0 < (1 - ε) * t (σ k) ^ r g := mul_pos (by linarith) (rpow_pos_of_pos (ht _) _)
    linarith
  choose x hx using hxex
  have hxc : ∀ k, dist (x k) (c (σ k)) ≤ exp (-b / g) / t (σ k) := fun k =>
    hFsupp _ _ (lt_of_lt_of_le (hx k) (hEF _ _)).ne'
  have hxc1 : ∀ k, dist (x k) (c (σ k)) ≤ 1 / t (σ k) := fun k =>
    (hxc k).trans (div_le_div_of_nonneg_right hexpb (ht _).le)
  -- separation
  have hsep : ∀ k l : Fin m, k ≠ l → a₀ * Scales.J g ≤ slowDist x tt k l := by
    intro k l hkl
    have h1 := hsepc (σ k) (σ l) (σ.injective.ne hkl)
    have htri := dist_triangle4 (c (σ k)) (x k) (x l) (c (σ l))
    rw [dist_comm (c (σ k)) (x k)] at htri
    have hmn0 : 0 < min (t (σ k)) (t (σ l)) := lt_min (ht _) (ht _)
    have hmk : min (t (σ k)) (t (σ l)) * dist (x k) (c (σ k)) ≤ 1 := by
      calc min (t (σ k)) (t (σ l)) * dist (x k) (c (σ k))
          ≤ t (σ k) * (1 / t (σ k)) :=
            mul_le_mul (min_le_left _ _) (hxc1 k) dist_nonneg (ht _).le
        _ = 1 := mul_one_div_cancel (ht _).ne'
    have hml : min (t (σ k)) (t (σ l)) * dist (x l) (c (σ l)) ≤ 1 := by
      calc min (t (σ k)) (t (σ l)) * dist (x l) (c (σ l))
          ≤ t (σ l) * (1 / t (σ l)) :=
            mul_le_mul (min_le_right _ _) (hxc1 l) dist_nonneg (ht _).le
        _ = 1 := mul_one_div_cancel (ht _).ne'
    have h2 : min (t (σ k)) (t (σ l)) * dist (c (σ k)) (c (σ l)) ≤
        min (t (σ k)) (t (σ l)) * dist (x k) (c (σ k)) +
          min (t (σ k)) (t (σ l)) * dist (x k) (x l) +
          min (t (σ k)) (t (σ l)) * dist (x l) (c (σ l)) := by
      rw [← mul_add, ← mul_add]; exact mul_le_mul_of_nonneg_left htri hmn0.le
    show a₀ * Scales.J g ≤ min (t (σ k)) (t (σ l)) * dist (x k) (x l)
    linarith
  -- the local discrepancy
  have hdistR : ∀ k, priceDist g ((ball (x k) (3 * Scales.K g / tt k)).indicator R) (E (σ k)) ≤
      2 * ε * tt k ^ r g := by
    intro k
    have htk := ht (σ k)
    have hBB' : ball (x k) (3 * Scales.K g / tt k) ⊆ ball (c (σ k)) (B₀ g / (2 * tt k)) := by
      intro y hy
      rw [mem_ball] at hy ⊢
      calc dist y (c (σ k)) ≤ dist y (x k) + dist (x k) (c (σ k)) := dist_triangle _ _ _
        _ < 3 * Scales.K g / tt k + 1 / tt k := add_lt_add_of_lt_of_le hy (hxc1 k)
        _ ≤ B₀ g / (2 * tt k) := by
            rw [← add_div, div_le_div_iff₀ htk (by positivity)]
            nlinarith
    have hEB : ∀ y, E (σ k) y ≤ (ball (x k) (3 * Scales.K g / tt k)).indicator R y := by
      intro y
      by_cases hy : E (σ k) y = 0
      · rw [hy]; exact Set.indicator_nonneg (fun z _ => hR.nonneg z) y
      · have hFy : F (σ k) y ≠ 0 := fun h => hy (hE0 _ y h)
        have hyB : y ∈ ball (x k) (3 * Scales.K g / tt k) := by
          rw [mem_ball]
          calc dist y (x k) ≤ dist y (c (σ k)) + dist (x k) (c (σ k)) := dist_triangle_right _ _ _
            _ ≤ exp (-b / g) / tt k + exp (-b / g) / tt k := add_le_add (hFsupp _ _ hFy) (hxc k)
            _ < 3 * Scales.K g / tt k := by
                rw [← add_div]
                exact div_lt_div_of_pos_right (by linarith) htk
        rw [Set.indicator_of_mem hyB]; exact hER _ y
    have hRB := hR.indicator (measurableSet_ball (x := x k) (ε := 3 * Scales.K g / tt k))
    have hXB := hX.indicator (measurableSet_ball (x := c (σ k)) (ε := B₀ g / (2 * tt k)))
    rw [priceDist_eq_sub_of_le hg0 hRB.nonneg hRB.memLp (hEpot _).nonneg (hEpot _).memLp hEB]
    have h1 : price g ((ball (x k) (3 * Scales.K g / tt k)).indicator R) ≤
        price g ((ball (c (σ k)) (B₀ g / (2 * tt k))).indicator X) := by
      refine price_mono hg0 hRB.nonneg hXB.memLp hXB.nonneg (fun y => ?_)
        hRB.measurable.aestronglyMeasurable
      by_cases hy : y ∈ ball (x k) (3 * Scales.K g / tt k)
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hBB' hy)]; exact hRX y
      · rw [Set.indicator_of_notMem hy]; exact hXB.nonneg y
    have h2 := abs_price_sub_le_priceDist hg0 hXB.nonneg hXB.memLp (hFpot (σ k)).nonneg
      (hFpot (σ k)).memLp
    have h3 : priceDist g ((ball (c (σ k)) (B₀ g / (2 * tt k))).indicator X) (F (σ k)) ≤
        ε * tt k ^ r g := hloc (σ k)
    have h4 := abs_price_sub_le_priceDist hg0 (hFpot (σ k)).nonneg (hFpot (σ k)).memLp
      (hEpot (σ k)).nonneg (hEpot (σ k)).memLp
    have h5 : priceDist g (F (σ k)) (E (σ k)) ≤ ε * tt k ^ r g := (mem_filter.1 (hσL k)).2
    have h6 := le_abs_self (price g ((ball (c (σ k)) (B₀ g / (2 * tt k))).indicator X) -
      price g (F (σ k)))
    have h7 := le_abs_self (price g (F (σ k)) - price g (E (σ k)))
    linarith
  -- exclusions
  set δ := Scales.δ c₀ g with hδdef
  have hδ0 : 0 < δ := exp_pos _
  set Ex : Finset (Fin m) := univ.filter fun k =>
    δ * tt k ^ r g / 4 < priceOn g Rout (ball (x k) (5 * Scales.T₀ g / tt k)) with hEx
  obtain ⟨U, hUE, hUdisj, hUsum⟩ := exists_disjoint_sum_rpow_le Ex x tt (T := Scales.T₀ g)
    (a := a₀ * Scales.J g) (r := r g) (fun k _ => ht _) hT0 (mul_pos a₀_pos hJ0) hr0
    (fun k _ l _ hkl => hsep k l hkl)
  have hU : ∑ k ∈ U, tt k ^ r g ≤ 4 / δ * price g Rout := by
    calc ∑ k ∈ U, tt k ^ r g
        ≤ ∑ k ∈ U, 4 / δ * priceOn g Rout (ball (x k) (5 * Scales.T₀ g / tt k)) :=
          sum_le_sum fun k hk => by
            have := (mem_filter.1 (hUE hk)).2
            rw [div_mul_eq_mul_div, le_div_iff₀ hδ0]; linarith
      _ = 4 / δ * ∑ k ∈ U, priceOn g Rout (ball (x k) (5 * Scales.T₀ g / tt k)) := by
          rw [mul_sum]
      _ ≤ 4 / δ * price g Rout :=
          mul_le_mul_of_nonneg_left (sum_priceOn_le hg0 U hRout (fun _ => measurableSet_ball)
            hUdisj) (by positivity)
  have hden0 : 0 < 1 - (2 : ℝ) ^ (-r g) := by
    have : (2 : ℝ) ^ (-r g) < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    linarith
  set Kc := (60 * Scales.T₀ g / (a₀ * Scales.J g) + 1) ^ 2 * 2 ^ r g / (1 - 2 ^ (-r g))
    with hKc
  have hKc0 : 0 ≤ Kc := by
    have : 0 ≤ 60 * Scales.T₀ g / (a₀ * Scales.J g) + 1 := by unfold a₀; positivity
    positivity
  have hsumtt : ∑ k, tt k ^ r g = ∑ i ∈ L, t i ^ r g := hsumσ fun i => t i ^ r g
  have hExcl : ∑ k ∈ Ex, tt k ^ (2 * g) ≤ exp (-(b₀ * scaleJ g)) * ∑ k, tt k ^ (2 * g) := by
    rw [scaleJ_eq]
    have hm0 : 0 ≤ ∑ i ∈ L, t i ^ r g := sum_nonneg fun i _ => (rpow_pos_of_pos (ht i) _).le
    calc ∑ k ∈ Ex, tt k ^ (2 * g) = ∑ k ∈ Ex, tt k ^ r g := rfl
      _ ≤ Kc * ∑ k ∈ U, tt k ^ r g := hUsum
      _ ≤ Kc * (4 / δ * price g Rout) := mul_le_mul_of_nonneg_left hU hKc0
      _ ≤ Kc * (4 / δ * ((2 * ε + sτ / ε) * (2 * ∑ i ∈ L, t i ^ r g))) := by
          gcongr
          exact hpRout.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = Kc * (8 / δ) * (2 * ε + sτ / ε) * ∑ i ∈ L, t i ^ r g := by ring
      _ ≤ exp (-(b₀ * Scales.J g)) * ∑ i ∈ L, t i ^ r g := mul_le_mul_of_nonneg_right hfin hm0
      _ = exp (-(b₀ * Scales.J g)) * ∑ k, tt k ^ (2 * g) := by rw [← hsumtt]; rfl
  -- the cut
  obtain ⟨Sel, hSne, hSdisj, hSclosed, hScost⟩ := hcut (Fin m) x tt Ex inferInstance
    (fun _ => ht _) (fun k l hkl => by rw [scaleJ_eq]; exact hsep k l hkl) hExcl
  rw [scaleT_eq, scaleJ_eq] at hScost
  refine ⟨⟨m, fun k => F (σ k), fun k => c (σ k), tt, x, fun k => E (σ k), Sel⟩, ?_⟩
  exact
    { t_pos := fun _ => ht _
      template := fun _ => htmp _
      disj := fun k l hkl => hdisj _ _ (σ.injective.ne hkl)
      sep := hsep
      center := hxc
      E_eq := fun _ _ => rfl
      E_pos := hx
      dist_F := fun k => (mem_filter.1 (hσL k)).2
      dist_R := hdistR
      outer := fun k hk => by
        have hkE : k ∉ Ex := Finset.disjoint_left.1 hSdisj hk
        simp only [hEx, mem_filter, mem_univ, true_and, not_lt] at hkE
        have hR' : (fun y => R y - ∑ j : Fin m, E (σ j) y) = Rout := by
          funext y
          rw [hsumσ fun i => E i y]
        exact hR' ▸ hkE
      sel_nonempty := hSne
      closed := hSclosed
      cut := hScost }

end LTSmallExp.Selection.OneStep
