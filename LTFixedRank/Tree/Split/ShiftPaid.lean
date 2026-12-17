import LTFixedRank.Tree.Split.Bessel
import LTFixedRank.Tree.Split.Child

/-!
# The shifts are paid by the edges

Paper, Section 6.3, "The same split pays for all these shifts". For the child of class `y` the
shift is `d ≤ C' L⁻¹ Σ_{l_i ≤ y < l_s} K(w D_{is} / e)²`, `w` the lowest assigned root. For such a
pair, `s` is a slower site and `i` is faster than it, so `(s, i)` is an edge pair of the child of
`s`, with gain `α r L⁻¹ K(b_s D_{si})²`. The slower mark is `e^{-cL}` below `w`
(`root_loc`, `sep_le_top`, `mark_le_sep`, and the parent root of rank `#{l ≤ y}` being at level
`y`), and `w D_{is} / e ≥ e^{cL}` (the node limits, `d ≥ max l`), so
`K(w D / e)² ≤ (36 e²)² e^{-w D / e} K(b_s D)²` (`besselK0_sq_le_of_le_half`) with a factor
`e^{-e^{cL}}` that absorbs every constant.
-/

open Filter Topology Finset

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

namespace ShiftPaid

/-- The parent root of rank `#{l ≤ y}` is at level `y`: the sorted value `x` at that rank is at
most `y`. -/
theorem x_le_of_card {P : TreeNode C} (E : WideEq P) {y : ℝ} (a : Fin P.sites.card)
    (ha : (a : ℕ) + 1 = (Finset.univ.filter (E.l · ≤ y)).card) : E.x a ≤ y := by
  classical
  obtain ⟨σ, hσ⟩ := E.perm
  have hc : (Finset.univ.filter (E.x · ≤ y)).card = (Finset.univ.filter (E.l · ≤ y)).card := by
    rw [← Finset.card_map σ.toEmbedding]
    congr 1
    ext b
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩; rwa [hσ]
    · intro hb
      exact ⟨σ.symm b, by rw [← hσ, Equiv.apply_symm_apply]; exact hb, Equiv.apply_symm_apply _ _⟩
  by_contra hlt
  push_neg at hlt
  have hsub : Finset.univ.filter (E.x · ≤ y) ⊆ Finset.Iio a := by
    intro a' ha'
    rw [Finset.mem_filter] at ha'
    rw [Finset.mem_Iio]
    by_contra hge
    push_neg at hge
    exact absurd (hlt.trans_le (E.mono hge)) (not_lt.2 ha'.2)
  have := Finset.card_le_card hsub
  rw [hc, Fin.card_Iio] at this
  omega

/-- The two logarithmic estimates of a pair: `w D / e ≥ e^{Λ₀}` and `b D ≤ (w D / e) / 2`. -/
theorem pair_bounds {R1 R' w m D L lb vc ε Λ₀ : ℝ} (hR1 : 0 < R1) (hR' : 0 < R') (hw : 0 < w)
    (hm : 0 < m) (hD : 0 < D) (hmR : m ≤ R')
    (hloc : Real.log (R' / R1) ≤ -(lb * L) + ε * L) (hwb : Real.log (R1 / w) ≤ (vc + ε) * L)
    (hd : (lb - ε) * L ≤ Real.log (R1 * D)) (hgap : 2 * ε * L ≤ (lb - vc - 2 * ε) * L)
    (hΛ : Λ₀ ≤ 2 * ε * L - 1) (hΛ2 : Real.log 2 ≤ Λ₀) :
    Real.exp Λ₀ ≤ w * D / Real.exp 1 ∧ m * D ≤ w * D / Real.exp 1 / 2 := by
  rw [Real.log_div hR'.ne' hR1.ne'] at hloc
  rw [Real.log_div hR1.ne' hw.ne'] at hwb
  rw [Real.log_mul hR1.ne' hD.ne'] at hd
  have hmR' := Real.log_le_log hm hmR
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  constructor
  · rw [le_div_iff₀ he, ← Real.exp_add, ← Real.exp_log (mul_pos hw hD),
      Real.log_mul hw.ne' hD.ne']
    exact Real.exp_le_exp.2 (by linarith)
  · have h2 : Real.log (2 * Real.exp 1 * m) ≤ Real.log w := by
      rw [Real.log_mul (by positivity) hm.ne', Real.log_mul two_ne_zero he.ne', Real.log_exp]
      linarith
    have h3 := (Real.log_le_log_iff (by positivity) hw).1 h2
    rw [div_div, le_div_iff₀ (by positivity)]
    nlinarith

/-- `K(Y)² ≤ δ K(Z)²` once `Y ≥ e^{Λ₀} ≥ 2`, `0 < Z ≤ Y / 2` and `(36 e²)² e^{-e^{Λ₀}} ≤ δ`. -/
theorem bessel_pair {Y Z Λ₀ δ : ℝ} (hY : Real.exp Λ₀ ≤ Y) (h2 : 2 ≤ Real.exp Λ₀) (hZ : 0 < Z)
    (hZY : Z ≤ Y / 2) (hδ : (36 * Real.exp 2) ^ 2 * Real.exp (-Real.exp Λ₀) ≤ δ) :
    besselK0 Y ^ 2 ≤ δ * besselK0 Z ^ 2 := by
  refine (besselK0_sq_le_of_le_half (h2.trans hY) hZ hZY).trans ?_
  have hK : 0 ≤ besselK0 Z ^ 2 := sq_nonneg _
  have : (36 * Real.exp 2) ^ 2 * Real.exp (-Y) ≤ δ :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hY)) (by positivity)).trans hδ
  exact mul_le_mul_of_nonneg_right this hK

theorem sum_sitesWhere {P : TreeNode C} (p : Fin P.sites.card → Prop) [DecidablePred p]
    (φ : Fin F.q → ℝ) : ∑ i ∈ P.sitesWhere p, φ i = ∑ a ∈ Finset.univ.filter p, φ (P.site a) := by
  rw [TreeNode.sitesWhere, Finset.sum_map]; rfl

end ShiftPaid

open ShiftPaid

set_option maxHeartbeats 1600000 in
/-- **The shifts are paid by the edges**, for any increasing enumeration `v` of the class values. -/
theorem shift_paid_of_specs_proof {P : TreeNode C} {E : WideEq P}
    (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop) {K : ℕ} (v : Fin K ↪o ℝ)
    (hv : ∀ c, v c ∈ Finset.univ.image E.l) (hsurj : ∀ a, ∃ c, v c = E.l a)
    (spec : ∀ c, ChildSpec P E (v c)) {α : ℝ} (hα : 0 < α)
    (hαle : ∀ c, α ≤ (spec c).α) (mark : ℕ → Fin F.q → ℝ)
    (hmark : ∀ n c, ∀ i ∈ (spec c).node.sites, mark n i = (spec c).mark n i) :
    ∀ᶠ n in (𝔘 : Filter ℕ),
      Exps.r (T.γ n) * ∑ c, ((spec c).node.sites.card : ℝ) * (spec c).shift n ≤
        (∑ c, ∑ i ∈ (spec c).node.sites, ∑ f ∈ P.sitesWhere (E.l · < v c),
          α * Exps.r (T.γ n) / P.width n * besselK0 (mark n i * ‖C.x n i - C.x n f‖) ^ 2) / 4 := by
  classical
  -- the gap between distinct class values
  obtain ⟨g, hg, hgap⟩ : ∃ g > 0, ∀ a b : Fin P.sites.card, E.l a < E.l b → g ≤ E.l b - E.l a := by
    set s := (Finset.univ : Finset (Fin P.sites.card × Fin P.sites.card)).filter fun p => E.l p.1 < E.l p.2
    rcases s.eq_empty_or_nonempty with hs | hs
    · refine ⟨1, one_pos, fun a b h => ?_⟩
      have hm : (a, b) ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
      rw [hs] at hm; simp at hm
    · obtain ⟨p, hp, hmin⟩ := s.exists_min_image (fun p => E.l p.2 - E.l p.1) hs
      exact ⟨E.l p.2 - E.l p.1, sub_pos.2 (Finset.mem_filter.1 hp).2, fun a b h =>
        hmin (a, b) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = g / 8 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  -- the constants
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = ∑ c, ((spec c).node.sites.card : ℝ) * (spec c).Csh :=
    ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := hΛdef ▸ Finset.sum_nonneg fun c _ =>
    mul_nonneg (Nat.cast_nonneg _) (spec c).Csh_nonneg
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = α / (4 * (Λ + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; exact div_pos hα (by linarith)
  -- the rank of the lowest assigned root of each child
  set mc : Fin K → ℕ := fun c => (Finset.univ.filter (E.l · ≤ v c)).card with hmc
  have hmc1 : ∀ c, 1 ≤ mc c := fun c => by
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (hv c)
    exact Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha.le⟩⟩
  have hmcN : ∀ c, mc c ≤ P.sites.card := fun c => (Finset.card_filter_le _ _).trans (by simp)
  set ac : Fin K → Fin P.sites.card := fun c => ⟨mc c - 1, by have := hmc1 c; have := hmcN c; omega⟩
  have hac : ∀ c, ((ac c : ℕ) + 1) = mc c := fun c => by simp only [ac]; have := hmc1 c; omega
  have hxac : ∀ c, E.x (ac c) ≤ v c := fun c => x_le_of_card E (ac c) (hac c)
  -- the asymptotic thresholds
  set Λn : ℕ → ℝ := fun n => 2 * ε * P.width n - 1
  have hΛn : Tendsto Λn (𝔘 : Filter ℕ) atTop :=
    tendsto_atTop_add_const_right _ _ (hL.const_mul_atTop (by positivity))
  have hexp : Tendsto (fun n => Real.exp (Λn n)) (𝔘 : Filter ℕ) atTop :=
    Real.tendsto_exp_atTop.comp hΛn
  have hsmall : ∀ᶠ n in (𝔘 : Filter ℕ), (36 * Real.exp 2) ^ 2 * Real.exp (-Real.exp (Λn n)) ≤ δ := by
    have h0 : Tendsto (fun n => (36 * Real.exp 2) ^ 2 * Real.exp (-Real.exp (Λn n))) (𝔘 : Filter ℕ) (𝓝 ((36 * Real.exp 2) ^ 2 * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hexp).const_mul ((36 * Real.exp 2) ^ 2)
    rw [mul_zero] at h0
    exact (h0.eventually (Iio_mem_nhds hδ0)).mono fun n hn => hn.le
  -- the node limits
  have hnx : ∀ c, ∀ᶠ n in (𝔘 : Filter ℕ), P.nx n (ac c) < v c + ε := fun c =>
    (E.tendsto_x (ac c)).eventually (Iio_mem_nhds (by linarith [hxac c]))
  have hnd : ∀ a b, ∀ᶠ n in (𝔘 : Filter ℕ), E.d a b - ε < P.nd n a b := fun a b =>
    (E.tendsto_d a b).eventually (Ioi_mem_nhds (by linarith))
  have hall : ∀ {p : Fin K → ℕ → Prop}, (∀ c, ∀ᶠ n in (𝔘 : Filter ℕ), p c n) →
      ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c, p c n := fun h => Filter.eventually_all.2 h
  filter_upwards [hall fun c => (spec c).root_loc ε hε0, hall fun c => (spec c).mark_pos,
    hall fun c => (spec c).mark_le_sep, hall fun c => (spec c).sep_le_top,
    hall fun c => (spec c).node.hyp.root_pos, hall fun c => (spec c).shift_le,
    P.hyp.root_pos, hall hnx, Filter.eventually_all.2 fun a => Filter.eventually_all.2 (hnd a),
    hL.eventually_gt_atTop 0, hsmall, hexp.eventually_ge_atTop 2,
    hΛn.eventually_ge_atTop (Real.log 2)]
    with n hloc hmpos hmle hstop hcpos hshift hPpos hnxn hndn hW hsm h2 hlog2
  set L := P.width n
  set r := Exps.r (T.γ n)
  have hr : 0 ≤ r := by simp only [r, Exps.r]; linarith [T.γ_pos n]
  have hN1 : 1 ≤ P.sites.card := Finset.card_pos.2 P.hyp.nonempty
  have hR1 : 0 < P.root n 1 := hPpos 1 le_rfl hN1
  set kk : Fin P.sites.card → Fin P.sites.card → ℝ := fun b a =>
    besselK0 (mark n (P.site b) * ‖C.x n (P.site b) - C.x n (P.site a)‖) ^ 2 with hkk
  set S := ∑ b, ∑ a ∈ Finset.univ.filter (fun a => E.l a < E.l b), kk b a with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- the pointwise comparison
  have hpt : ∀ c, ∀ a b : Fin P.sites.card, E.l a ≤ v c → v c < E.l b →
      besselK0 (P.root n (mc c) * ‖C.x n (P.site a) - C.x n (P.site b)‖ / Real.exp 1) ^ 2 ≤
        δ * kk b a := by
    intro c a b hac' hbc
    obtain ⟨cb, hcb⟩ := hsurj b
    have hsb : P.site b ∈ (spec cb).node.sites := by
      rw [(spec cb).sites_eq, TreeNode.sitesWhere]
      exact Finset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcb.symm⟩)
    have hcard : 1 ≤ (spec cb).node.sites.card := Finset.card_pos.2 (spec cb).node.hyp.nonempty
    have hR' : 0 < (spec cb).node.root n 1 := hcpos cb 1 le_rfl hcard
    have hm0 : 0 < mark n (P.site b) := by rw [hmark n cb _ hsb]; exact hmpos cb _ hsb
    have hmR : mark n (P.site b) ≤ (spec cb).node.root n 1 := by
      rw [hmark n cb _ hsb]; exact (hmle cb _ hsb).2.trans (hstop cb _ hsb)
    have hloc' := (abs_le.1 (hloc cb 1 le_rfl hcard)).2
    have hw : 0 < P.root n (mc c) := hPpos _ (hmc1 c) (hmcN c)
    have hab : a ≠ b := fun h => by rw [h] at hac'; linarith
    have hsite : P.site a ≠ P.site b := fun h => hab ((P.sites.orderEmbOfFin rfl).injective h)
    have hD : 0 < ‖C.x n (P.site a) - C.x n (P.site b)‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 (P.hyp.pos_ne n _ (Finset.orderEmbOfFin_mem _ rfl a) _
        (Finset.orderEmbOfFin_mem _ rfl b) hsite))
    have hwb : Real.log (P.root n 1 / P.root n (mc c)) ≤ (v c + ε) * L := by
      have h := hnxn c
      simp only [TreeNode.nx, hac c] at h
      exact ((div_lt_iff₀ hW).1 h).le
    have hd : (E.l b - ε) * L ≤
        Real.log (P.root n 1 * ‖C.x n (P.site a) - C.x n (P.site b)‖) := by
      have h := hndn a b
      simp only [TreeNode.nd, if_neg hab, TreeNode.dist] at h
      have h1 := h.trans_le (min_le_left _ _)
      have h2 : E.l b ≤ E.d a b := (le_max_right _ _).trans (E.d_ge a b hab)
      have := (lt_div_iff₀ hW).1 h1
      nlinarith
    obtain ⟨a₀, -, ha₀⟩ := Finset.mem_image.1 (hv c)
    have hg' : g ≤ E.l b - v c := by
      rw [← ha₀]; exact hgap a₀ b (by rw [ha₀]; exact hbc)
    have hgapL : 2 * ε * L ≤ (E.l b - v c - 2 * ε) * L :=
      mul_le_mul_of_nonneg_right (by rw [hε]; linarith) hW.le
    have hd' : (v cb - ε) * L ≤
        Real.log (P.root n 1 * ‖C.x n (P.site a) - C.x n (P.site b)‖) := by rw [hcb]; exact hd
    have hgapL' : 2 * ε * L ≤ (v cb - v c - 2 * ε) * L := by rw [hcb]; exact hgapL
    obtain ⟨hY, hZ⟩ := pair_bounds hR1 hR' hw hm0 hD hmR (by linarith [hloc'])
      hwb hd' hgapL' le_rfl hlog2
    have := bessel_pair hY h2 (mul_pos hm0 hD) hZ hsm
    simp only [hkk]
    rwa [norm_sub_rev (C.x n (P.site b))]
  -- each shift is at most `Csh L⁻¹ δ S`
  have hshift' : ∀ c, (spec c).shift n ≤ (spec c).Csh / L * (δ * S) := by
    intro c
    refine (hshift c).trans ?_
    rw [sum_sitesWhere]
    simp_rw [sum_sitesWhere]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (spec c).Csh_nonneg hW.le)
    calc ∑ a ∈ Finset.univ.filter (E.l · ≤ v c), ∑ b ∈ Finset.univ.filter (v c < E.l ·),
          besselK0 (P.root n (Finset.univ.filter (E.l · ≤ v c)).card *
            ‖C.x n (P.site a) - C.x n (P.site b)‖ / Real.exp 1) ^ 2
        ≤ ∑ a ∈ Finset.univ.filter (E.l · ≤ v c), ∑ b ∈ Finset.univ.filter (v c < E.l ·),
            δ * kk b a :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
            hpt c a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
      _ = δ * ∑ b ∈ Finset.univ.filter (v c < E.l ·),
            ∑ a ∈ Finset.univ.filter (E.l · ≤ v c), kk b a := by
          rw [Finset.sum_comm, Finset.mul_sum]; simp_rw [Finset.mul_sum]
      _ ≤ δ * S := by
          refine mul_le_mul_of_nonneg_left ?_ hδ0.le
          refine (Finset.sum_le_sum fun b hb => Finset.sum_le_sum_of_subset_of_nonneg
            (fun a ha => Finset.mem_filter.2 ⟨Finset.mem_univ _,
              (Finset.mem_filter.1 ha).2.trans_lt (Finset.mem_filter.1 hb).2⟩)
            fun _ _ _ => sq_nonneg _).trans ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- the right-hand side is `α r L⁻¹ S`
  have hfib : ∀ h : Fin P.sites.card → ℝ,
      ∑ c, ∑ b ∈ Finset.univ.filter (E.l · = v c), h b = ∑ b, h b := by
    intro h
    calc ∑ c, ∑ b ∈ Finset.univ.filter (E.l · = v c), h b
        = ∑ c, ∑ b, if E.l b = v c then h b else 0 := by simp only [Finset.sum_filter]
      _ = ∑ b, ∑ c, if E.l b = v c then h b else 0 := Finset.sum_comm
      _ = ∑ b, h b := Finset.sum_congr rfl fun b _ => by
          obtain ⟨c, hc⟩ := hsurj b
          rw [Finset.sum_eq_single c (fun c' _ hc' => if_neg fun h =>
            hc' (v.injective (h.symm.trans hc.symm))) (fun h => absurd (Finset.mem_univ c) h),
            if_pos hc.symm]
  have hRHS : ∑ c, ∑ i ∈ (spec c).node.sites, ∑ f ∈ P.sitesWhere (E.l · < v c),
      α * r / L * besselK0 (mark n i * ‖C.x n i - C.x n f‖) ^ 2 = α * r / L * S := by
    have e1 : ∀ c, ∑ i ∈ (spec c).node.sites, ∑ f ∈ P.sitesWhere (E.l · < v c),
        α * r / L * besselK0 (mark n i * ‖C.x n i - C.x n f‖) ^ 2 =
        ∑ b ∈ Finset.univ.filter (E.l · = v c),
          α * r / L * ∑ a ∈ Finset.univ.filter (fun a => E.l a < E.l b), kk b a := by
      intro c
      rw [(spec c).sites_eq, sum_sitesWhere]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [sum_sitesWhere, Finset.mul_sum, (Finset.mem_filter.1 hb).2]
    rw [Finset.sum_congr rfl fun c _ => e1 c, hfib, ← Finset.mul_sum]
  rw [hRHS]
  -- assemble
  have hL1 : r * ∑ c, ((spec c).node.sites.card : ℝ) * (spec c).shift n ≤
      r * (Λ * (δ * S) / L) := by
    refine mul_le_mul_of_nonneg_left ?_ hr
    calc ∑ c, ((spec c).node.sites.card : ℝ) * (spec c).shift n
        ≤ ∑ c, ((spec c).node.sites.card : ℝ) * ((spec c).Csh / L * (δ * S)) :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hshift' c) (Nat.cast_nonneg _)
      _ = Λ * (δ * S) / L := by
          rw [hΛdef, Finset.sum_mul, Finset.sum_div]
          exact Finset.sum_congr rfl fun c _ => by ring
  refine hL1.trans ?_
  have hΛδ : Λ * δ ≤ α / 4 := by
    rw [hδdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hrSL : 0 ≤ r * S / L := div_nonneg (mul_nonneg hr hS0) hW.le
  calc r * (Λ * (δ * S) / L) = (Λ * δ) * (r * S / L) := by ring
    _ ≤ α / 4 * (r * S / L) := mul_le_mul_of_nonneg_right hΛδ hrSL
    _ = α * r / L * S / 4 := by ring

end LTFixedRank
