import LTSmallExp.Local.Separation.Static
import LTSmallExp.Local.Separation.Annulus.Walk

/-!
# An empty annulus near a deficient pair (paper, lines 830–841)

Plan: `docs/blueprint/local-separation.md` §1, step 2. For a deficient pair `i, j` (`Deficient`)
some site `c` within `r₊/2` of `j` is surrounded by an empty open annulus `r₀ < |x - x_c| < 𝔑 r₀`
with `r₋ ≤ r₀` and `𝔑 r₀ ≤ r₊`, `𝔑 = T'^{80}`. Otherwise a random walk from `j` which at step `l`
stays or moves, with equal probabilities, to a prescribed site at distance in `(G_l/𝔑, G_l)`,
`G_l = (r₊/4)(8𝔑)^{1-l}`, has an endpoint law `v` with `A[v] + log r₊ = o(𝔡)`, whereas (static)
on `v - e_i` gives `A[v] + log r₊ ≥ .7𝔡`.

Steps are counted from `0` below, so step `t` has length in `(G_t/𝔑, G_t)`,
`G_t = (r₊/4)(8𝔑)^{-t}`.

* `exists_walk_of_annuli`: the walk (lines 831–835). If every annulus of ratio `𝔑` with radii in
  `[r₋, r₊]` around every site within `r₊/2` of `j` contains a site, and `r₋ ≤ r₊ (8𝔑)^{-h}`, then
  the walk with `h` steps has its endpoints `E p`, `p : Fin h → Bool`, within `r₊/2` of `j`, and
  two paths splitting at step `t` end at distance `> r₊ (8𝔑)^{-(t+1)}` (`Annulus/Walk.lean`);
* `walk_form_le`: the counting of split pairs (lines 836–839): for the endpoint law
  `v = 2^{-h} Σ_p e_{E p}` and nonpositive marks, `A[v] ≤ (log c_B - log r₊)(1 - 2^{-h}) +
  2 log(8𝔑)`;
* `walk_form_ge`: (static) on `v - e_i` (lines 840–841): if the endpoints lie within `2d'` of `x_i`,
  then `A[v] ≥ 2 log(c_B/(2d')) - σ_i - 2`;
* `exists_empty_annulus`: the contradiction, for nonpositive marks satisfying (static) around `i`,
  `σ_i = -𝔡 - log d'`, `𝔡 > 1000 (log T')²` and `log T' ≥ 3 |log c_B| + 10`, with
  `h = ⌊𝔡/(4 log(8𝔑))⌋` steps: then `2^{-h} T' ≤ 2` and the two bounds give
  `3𝔡/4 ≤ 2 log(8𝔑) + 3 |log c_B| + 6`;
* `empty_annulus`: the statement under `Hyp`, with `C₁ = 1000`.
-/

open MeasureTheory Metric Filter Topology Matrix Finset

noncomputable section

namespace LTSmallExp.Local

theorem cB_pos : 0 < cB := by unfold cB; positivity

theorem staticMat_apply_of_dist_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℝ)
    (x : ι → Plane) {l l' : ι} (h : 0 < dist (x l) (x l')) :
    staticMat s x l l' = Real.log cB - Real.log (dist (x l) (x l')) := by
  have hne : l ≠ l' := fun he => by rw [he, dist_self] at h; exact lt_irrefl _ h
  rw [staticMat, of_apply, ite_eq_right hne, ← dist_eq_norm, Real.log_div cB_pos.ne' h.ne']

/-- The form of `A` at `c Σ_p e_{E p} - e_i`. -/
theorem dotProduct_mulVec_walk {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (E : κ → ι) (c : ℝ) (i : ι) :
    (c • ∑ p, Pi.single (E p) (1 : ℝ) - Pi.single i 1) ⬝ᵥ
        (A *ᵥ (c • ∑ p, Pi.single (E p) (1 : ℝ) - Pi.single i 1)) =
      c ^ 2 * ∑ p, ∑ p', A (E p) (E p') - c * ∑ p, (A (E p) i + A i (E p)) + A i i := by
  set u : ι → ℝ := ∑ p, Pi.single (E p) (1 : ℝ) with hu
  have huu : u ⬝ᵥ (A *ᵥ u) = ∑ p, ∑ p', A (E p) (E p') := by
    rw [hu, mulVec_sum, sum_dotProduct]
    simp_rw [dotProduct_sum, mulVec_single_one, single_one_dotProduct, col_apply]
  have hue : u ⬝ᵥ (A *ᵥ Pi.single i 1) = ∑ p, A (E p) i := by
    rw [hu, sum_dotProduct]
    simp_rw [mulVec_single_one, single_one_dotProduct, col_apply]
  have heu : Pi.single i 1 ⬝ᵥ (A *ᵥ u) = ∑ p, A i (E p) := by
    rw [hu, mulVec_sum, dotProduct_sum]
    simp_rw [mulVec_single_one, single_one_dotProduct, col_apply]
  have hee : Pi.single i 1 ⬝ᵥ (A *ᵥ Pi.single i 1) = A i i := by
    rw [mulVec_single_one, single_one_dotProduct, col_apply]
  simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, huu, hue, heu, hee, sum_add_distrib]
  ring

/-- **The walk** (lines 831–835). If around every site `c` within `r₊/2` of `j` every open annulus
`r₀ < |x - x_c| < 𝔑 r₀` with `r₋ ≤ r₀` and `𝔑 r₀ ≤ r₊` contains a site, and
`r₋ ≤ r₊ (8𝔑)^{-h}`, then the walk from `j` with `h` steps of lengths in `(G_t/𝔑, G_t)`,
`G_t = (r₊/4)(8𝔑)^{-t}`, has its endpoints within `r₊/2` of `j`, and two paths splitting at step
`t` end at distance `> G_t/𝔑 - 2 Σ_{s > t} G_s ≥ r₊ (8𝔑)^{-(t+1)}`. -/
theorem exists_walk_of_annuli {ι : Type*} (x : ι → Plane) (j : ι) (N rp rm : ℝ) (h : ℕ)
    (hN : 1 ≤ N) (hrp : 0 < rp) (hrm : rm ≤ rp * (8 * N)⁻¹ ^ h)
    (hann : ∀ c r₀, dist (x c) (x j) ≤ rp / 2 → rm ≤ r₀ → N * r₀ ≤ rp →
      ∃ l, r₀ < dist (x l) (x c) ∧ dist (x l) (x c) < N * r₀) :
    ∃ E : (Fin h → Bool) → ι, (∀ p, dist (x (E p)) (x j) ≤ rp / 2) ∧
      ∀ (t : Fin h) (p p' : Fin h → Bool), SplitAt t p p' →
        rp * (8 * N)⁻¹ ^ ((t : ℕ) + 1) < dist (x (E p)) (x (E p')) := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (8 * N)⁻¹ := ⟨_, rfl⟩
  rw [← hq] at hrm ⊢
  have hNpos : 0 < N := by linarith
  have hq_pos : 0 < q := by rw [hq]; positivity
  have hq_le : q ≤ 1 / 2 := by
    rw [hq, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hNq : N * q = 1 / 8 := by
    rw [hq]
    field_simp
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ, ∀ t, G t = rp / 4 * q ^ t := ⟨_, fun _ => rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → ℝ, ∀ t, ρ t = 2 * rp * q ^ (t + 1) := ⟨_, fun _ => rfl⟩
  have hG0 : ∀ t, 0 ≤ G t := fun t => by rw [hG]; positivity
  have hNρ : ∀ t, N * ρ t = G t := by
    intro t
    rw [hρ, hG, pow_succ]
    linear_combination (2 * rp * q ^ t) * hNq
  have hgeom : ∀ a b : ℕ, ∑ t ∈ Ico a b, G t ≤ rp / 2 * q ^ a := by
    intro a b
    have h1 : q ^ a / (1 - q) ≤ 2 * q ^ a := by
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hq_le (pow_pos hq_pos a).le
      linarith
    calc ∑ t ∈ Ico a b, G t = rp / 4 * ∑ t ∈ Ico a b, q ^ t := by simp_rw [hG, mul_sum]
      _ ≤ rp / 4 * (q ^ a / (1 - q)) := by
          gcongr
          exact geom_sum_Ico_le_of_lt_one hq_pos.le (by linarith)
      _ ≤ rp / 4 * (2 * q ^ a) := by gcongr
      _ = rp / 2 * q ^ a := by ring
  have hGsum : ∑ t ∈ range h, G t ≤ rp / 2 := by
    have := hgeom 0 h
    rwa [← range_eq_Ico, pow_zero, mul_one] at this
  obtain ⟨E, hE1, hE2⟩ := exists_walk x h j ρ G (rp / 2) hG0 hGsum (by
    intro t ht a ha
    have hρ_ge : rm ≤ ρ t := by
      have h1 : q ^ h ≤ q ^ (t + 1) :=
        pow_le_pow_of_le_one hq_pos.le (by linarith) (Nat.succ_le_of_lt ht)
      have h2 := mul_le_mul_of_nonneg_left h1 hrp.le
      rw [hρ]
      linarith [mul_pos hrp (pow_pos hq_pos (t + 1))]
    have hρ_le : N * ρ t ≤ rp := by
      rw [hNρ, hG]
      have : q ^ t ≤ 1 := pow_le_one₀ hq_pos.le (by linarith)
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ rp / 4)
      linarith
    obtain ⟨l, hl1, hl2⟩ := hann a (ρ t) ha hρ_ge hρ_le
    exact ⟨l, hl1, by rwa [hNρ] at hl2⟩)
  refine ⟨E, fun p => (hE1 p).trans hGsum, fun t p p' hpp' => ?_⟩
  have h1 := hE2 t p p' hpp'
  have h2 := hgeom ((t : ℕ) + 1) h
  rw [hρ] at h1
  linarith

/-- **The upper bound** (lines 836–839). If the marks are nonpositive and two paths splitting at
step `t` end at distance `> r₊ q^{t+1}`, `0 < q ≤ 1`, then the endpoint law
`v = 2^{-h} Σ_p e_{E p}` has `A[v] ≤ (log c_B - log r₊)(1 - 2^{-h}) - 2 log q`: there are
`4^h 2^{-(t+1)}` ordered pairs splitting at step `t`, and `Σ_{t < h} (t + 1) 2^{-(t+1)} ≤ 2`. -/
theorem walk_form_le {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → Plane) (s : ι → ℝ)
    (hs : ∀ l, s l ≤ 0) {h : ℕ} (E : (Fin h → Bool) → ι) (rp q : ℝ) (hrp : 0 < rp)
    (hq : 0 < q) (hq1 : q ≤ 1)
    (hsplit : ∀ (t : Fin h) (p p' : Fin h → Bool), SplitAt t p p' →
      rp * q ^ ((t : ℕ) + 1) < dist (x (E p)) (x (E p'))) :
    ((2 : ℝ) ^ h)⁻¹ ^ 2 * ∑ p, ∑ p', staticMat s x (E p) (E p') ≤
      (Real.log cB - Real.log rp) * (1 - ((2 : ℝ) ^ h)⁻¹) - 2 * Real.log q := by
  have hlogq : Real.log q ≤ 0 := Real.log_nonpos hq.le hq1
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℝ, ∀ t, B t = Real.log cB - Real.log rp - (t + 1) * Real.log q :=
    ⟨_, fun _ => rfl⟩
  have hoff : ∑ p, ∑ p', (if p = p' then 0 else staticMat s x (E p) (E p')) ≤
      4 ^ h * ∑ t ∈ range h, B t / 2 ^ (t + 1) := by
    refine sum_ne_le_of_splitAt (fun p p' => staticMat s x (E p) (E p')) B fun t p p' hpp' => ?_
    have hd := hsplit t p p' hpp'
    have hpos : 0 < rp * q ^ ((t : ℕ) + 1) := by positivity
    have hlog := Real.log_le_log hpos hd.le
    rw [Real.log_mul hrp.ne' (by positivity), Real.log_pow] at hlog
    rw [staticMat_apply_of_dist_pos s x (hpos.trans hd), hB]
    push_cast at hlog ⊢
    linarith
  have hdiag : ∑ p, ∑ p', (if p = p' then staticMat s x (E p) (E p') else 0) ≤ 0 := by
    simp only [sum_ite_eq, mem_univ, ↓reduceIte]
    exact sum_nonpos fun p _ => by simpa [staticMat] using hs (E p)
  have hS : ∑ p, ∑ p', staticMat s x (E p) (E p') =
      ∑ p, ∑ p', (if p = p' then staticMat s x (E p) (E p') else 0) +
        ∑ p, ∑ p', (if p = p' then 0 else staticMat s x (E p) (E p')) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p' _ => ?_
    split_ifs <;> simp
  have hBsum : ∑ t ∈ range h, B t / 2 ^ (t + 1) ≤
      (Real.log cB - Real.log rp) * (1 - ((2 : ℝ) ^ h)⁻¹) - 2 * Real.log q := by
    have e1 : ∑ t ∈ range h, B t / 2 ^ (t + 1) =
        (Real.log cB - Real.log rp) * ∑ t ∈ range h, (1 : ℝ) / 2 ^ (t + 1) -
          Real.log q * ∑ t ∈ range h, ((t : ℝ) + 1) / 2 ^ (t + 1) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [hB]
      ring
    rw [e1, sum_range_one_div_two_pow, sum_range_succ_div_two_pow, one_div]
    have : 0 ≤ ((h : ℝ) + 2) / 2 ^ h := by positivity
    linarith [mul_nonneg (neg_nonneg.2 hlogq) this]
  have hc2 : ((2 : ℝ) ^ h)⁻¹ ^ 2 * 4 ^ h = 1 := by
    rw [show (4 : ℝ) ^ h = 2 ^ h * 2 ^ h by rw [← mul_pow]; norm_num, ← sq, ← mul_pow,
      inv_mul_cancel₀ (by positivity), one_pow]
  rw [hS]
  calc ((2 : ℝ) ^ h)⁻¹ ^ 2 * (∑ p, ∑ p', (if p = p' then staticMat s x (E p) (E p') else 0) +
        ∑ p, ∑ p', (if p = p' then 0 else staticMat s x (E p) (E p'))) ≤
        ((2 : ℝ) ^ h)⁻¹ ^ 2 * (0 + 4 ^ h * ∑ t ∈ range h, B t / 2 ^ (t + 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add hdiag hoff) (sq_nonneg _)
    _ = ∑ t ∈ range h, B t / 2 ^ (t + 1) := by rw [zero_add, ← mul_assoc, hc2, one_mul]
    _ ≤ _ := hBsum

/-- **The lower bound** (lines 840–841): (static) on `v - e_i`, `v = 2^{-h} Σ_p e_{E p}`, for
endpoints at distance in `(0, 2d']` from `x_i`, `2d' ≤ e^{T'}`, gives
`A[v] ≥ 2 log(c_B/(2d')) - σ_i - 2`. -/
theorem walk_form_ge {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → Plane) (s : ι → ℝ)
    (i : ι) (T d : ℝ) {h : ℕ} (E : (Fin h → Bool) → ι) (hT : 0 ≤ T)
    (hEi : ∀ p, 0 < dist (x (E p)) (x i)) (hEd : ∀ p, dist (x (E p)) (x i) ≤ 2 * d)
    (hdT : 2 * d ≤ Real.exp T)
    (hst : ∀ v : ι → ℝ, ∑ l, v l = 0 → (∀ l, v l ≠ 0 → dist (x l) (x i) ≤ Real.exp T) →
      -(Real.exp (-(20 * T)) * (v ⬝ᵥ v)) ≤ v ⬝ᵥ (staticMat s x *ᵥ v)) :
    2 * (Real.log cB - Real.log (2 * d)) - s i - 2 ≤
      ((2 : ℝ) ^ h)⁻¹ ^ 2 * ∑ p, ∑ p', staticMat s x (E p) (E p') := by
  have hEi' : ∀ p, E p ≠ i := fun p he => by
    have := hEi p
    rw [he, dist_self] at this
    exact lt_irrefl _ this
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((2 : ℝ) ^ h)⁻¹ := ⟨_, rfl⟩
  rw [← hc]
  obtain ⟨w, hw⟩ : ∃ w : ι → ℝ, w = c • ∑ p, Pi.single (E p) (1 : ℝ) - Pi.single i 1 :=
    ⟨_, rfl⟩
  have hc_pos : 0 < c := by rw [hc]; positivity
  have hc1 : c * 2 ^ h = 1 := by rw [hc]; exact inv_mul_cancel₀ (by positivity)
  have hcard : ∑ _p : Fin h → Bool, (1 : ℝ) = 2 ^ h := by simp
  have hsum_w : ∑ l, w l = 0 := by
    rw [← dotProduct_one, hw, sub_dotProduct, smul_dotProduct, sum_dotProduct]
    simp only [single_one_dotProduct, Pi.one_apply, smul_eq_mul]
    rw [hcard, hc1, sub_self]
  have hsupp_w : ∀ l, w l ≠ 0 → dist (x l) (x i) ≤ Real.exp T := by
    intro l hl
    by_cases hli : l = i
    · rw [hli, dist_self]
      exact (Real.exp_pos T).le
    · obtain ⟨p, rfl⟩ : ∃ p, E p = l := by
        by_contra hne
        push Not at hne
        apply hl
        simp [hw, hli, fun p => (hne p).symm]
      exact (hEd p).trans hdT
  have hww : w ⬝ᵥ w ≤ 2 := by
    have h1 : w ⬝ᵥ w = w ⬝ᵥ ((1 : Matrix ι ι ℝ) *ᵥ w) := by rw [one_mulVec]
    rw [h1, hw, dotProduct_mulVec_walk]
    have h2 : ∀ p, (1 : Matrix ι ι ℝ) (E p) i = 0 := fun p => one_apply_ne (hEi' p)
    have h3 : ∀ p, (1 : Matrix ι ι ℝ) i (E p) = 0 := fun p => one_apply_ne (hEi' p).symm
    simp only [h2, h3, add_zero, sum_const_zero, mul_zero, sub_zero, one_apply_eq]
    have h4 : ∑ p : Fin h → Bool, ∑ p' : Fin h → Bool, (1 : Matrix ι ι ℝ) (E p) (E p') ≤
        4 ^ h := by
      calc _ ≤ ∑ _p : Fin h → Bool, ∑ _p' : Fin h → Bool, (1 : ℝ) := by
            refine sum_le_sum fun p _ => sum_le_sum fun p' _ => ?_
            rw [Matrix.one_apply]
            split_ifs <;> norm_num
        _ = 4 ^ h := by
            rw [sum_const, card_univ, hcard, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin]
            push_cast
            rw [← mul_pow]
            norm_num
    have hc2 : c ^ 2 * 4 ^ h = 1 := by
      rw [show (4 : ℝ) ^ h = 2 ^ h * 2 ^ h by rw [← mul_pow]; norm_num]
      calc c ^ 2 * (2 ^ h * 2 ^ h) = (c * 2 ^ h) * (c * 2 ^ h) := by ring
        _ = 1 := by rw [hc1, one_mul]
    linarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg c)]
  have hcross : ∀ p, Real.log cB - Real.log (2 * d) ≤ staticMat s x (E p) i ∧
      Real.log cB - Real.log (2 * d) ≤ staticMat s x i (E p) := by
    intro p
    have hle := Real.log_le_log (hEi p) (hEd p)
    refine ⟨?_, ?_⟩
    · rw [staticMat_apply_of_dist_pos s x (hEi p)]
      linarith
    · rw [staticMat_apply_of_dist_pos s x (by rw [dist_comm]; exact hEi p), dist_comm]
      linarith
  have hcross_sum : 2 * (Real.log cB - Real.log (2 * d)) ≤
      c * ∑ p, (staticMat s x (E p) i + staticMat s x i (E p)) := by
    have h1 : ∑ _p : Fin h → Bool, 2 * (Real.log cB - Real.log (2 * d)) ≤
        ∑ p, (staticMat s x (E p) i + staticMat s x i (E p)) :=
      sum_le_sum fun p _ => by linarith [(hcross p).1, (hcross p).2]
    rw [← mul_one (2 * (Real.log cB - Real.log (2 * d))), ← mul_sum, hcard] at h1
    calc 2 * (Real.log cB - Real.log (2 * d)) =
          c * (2 * (Real.log cB - Real.log (2 * d)) * 1 * 2 ^ h) := by
          linear_combination (-(2 * (Real.log cB - Real.log (2 * d)))) * hc1
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
  have hstatic := hst w hsum_w hsupp_w
  rw [hw, dotProduct_mulVec_walk, ← hw] at hstatic
  have hii : staticMat s x i i = s i := by simp [staticMat]
  rw [hii] at hstatic
  have hwlow : -2 ≤ -(Real.exp (-(20 * T)) * (w ⬝ᵥ w)) := by
    have hexp20 : Real.exp (-(20 * T)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith [mul_le_mul_of_nonneg_left hww (Real.exp_pos (-(20 * T))).le]
  linarith

/-- **The empty annulus** (lines 830–841) for nonpositive marks `s` satisfying (static) around `i`:
with `d' = |x_i - x_j|`, `σ_i = -𝔡 - log d'`, `d' ≤ e^{.8T'}/4`, `𝔡 > 1000 (log T')²` and `T'`
large, some site `c` within `r₊/2` of `j` has an empty open annulus `r₀ < |x - x_c| < 𝔑 r₀` with
`r₋ ≤ r₀`, `𝔑 r₀ ≤ r₊`. -/
theorem exists_empty_annulus {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → Plane)
    (s : ι → ℝ) (i j : ι) (T 𝔡 : ℝ) (hs : ∀ l, s l ≤ 0) (hdpos : 0 < dist (x i) (x j))
    (hsi : s i = -𝔡 - Real.log (dist (x i) (x j)))
    (hd : dist (x i) (x j) ≤ Real.exp (8 * T / 10) / 4)
    (hT : Real.exp (3 * |Real.log cB| + 10) ≤ T) (h𝔡 : 1000 * Real.log T ^ 2 < 𝔡)
    (hst : ∀ v : ι → ℝ, ∑ l, v l = 0 → (∀ l, v l ≠ 0 → dist (x l) (x i) ≤ Real.exp T) →
      -(Real.exp (-(20 * T)) * (v ⬝ᵥ v)) ≤ v ⬝ᵥ (staticMat s x *ᵥ v)) :
    ∃ (c : ι) (r₀ : ℝ), dist (x c) (x j) ≤ dist (x i) (x j) * Real.exp (-(𝔡 / 4)) / 2 ∧
      dist (x i) (x j) * Real.exp (-(𝔡 / 2)) ≤ r₀ ∧
      T ^ 80 * r₀ ≤ dist (x i) (x j) * Real.exp (-(𝔡 / 4)) ∧
      ∀ l, ¬ (r₀ < dist (x l) (x c) ∧ dist (x l) (x c) < T ^ 80 * r₀) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨d, hd_def⟩ : ∃ d, d = dist (x i) (x j) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = T ^ 80 := ⟨_, rfl⟩
  obtain ⟨rp, hrp⟩ : ∃ rp, rp = d * Real.exp (-(𝔡 / 4)) := ⟨_, rfl⟩
  rw [← hd_def] at hdpos hsi hd hcon
  rw [← hN, ← hrp] at hcon
  -- the scales
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hlogT : 3 * |Real.log cB| + 10 ≤ Real.log T := (Real.le_log_iff_exp_le hTpos).2 hT
  have hcB_abs := abs_nonneg (Real.log cB)
  have hlogT10 : 10 ≤ Real.log T := by linarith
  have hT1 : 1 ≤ T := by
    have := Real.add_one_le_exp (3 * |Real.log cB| + 10)
    linarith
  have hNpos : 0 < N := by rw [hN]; positivity
  have hN1 : 1 ≤ N := by rw [hN]; exact one_le_pow₀ hT1
  have hlog2 : 1 / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hlog2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (8 * N) := ⟨_, rfl⟩
  have hL_eq : L = 3 * Real.log 2 + 80 * Real.log T := by
    rw [hL, Real.log_mul (by norm_num) hNpos.ne', hN, Real.log_pow,
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  have hLpos : 0 < L := by rw [hL_eq]; linarith
  have hL81 : L ≤ 81 * Real.log T := by rw [hL_eq]; linarith
  have h𝔡pos : 0 < 𝔡 := lt_of_le_of_lt (by positivity) h𝔡
  have hrp_pos : 0 < rp := by rw [hrp]; positivity
  have hrp_le : rp ≤ d := by
    rw [hrp]
    exact mul_le_of_le_one_right hdpos.le (Real.exp_le_one_iff.2 (by linarith))
  have hlogrp : Real.log rp = Real.log d - 𝔡 / 4 := by
    rw [hrp, Real.log_mul hdpos.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hdT : 2 * d ≤ Real.exp T := by
    have := Real.exp_le_exp.2 (show 8 * T / 10 ≤ T by linarith)
    linarith [Real.exp_pos (8 * T / 10)]
  have hlogd : Real.log d ≤ T := by
    have h1 := Real.log_le_log hdpos (show d ≤ Real.exp T by linarith)
    rwa [Real.log_exp] at h1
  -- the number of steps `h = ⌊𝔡/(4 log(8𝔑))⌋`
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = ⌊𝔡 / (4 * L)⌋₊ := ⟨_, rfl⟩
  have hhL : (h : ℝ) * L ≤ 𝔡 / 4 := by
    have := Nat.floor_le (show 0 ≤ 𝔡 / (4 * L) by positivity)
    rw [← hh, le_div_iff₀ (by positivity)] at this
    linarith
  have hh_lt : 𝔡 / (4 * L) < h + 1 := by rw [hh]; exact Nat.lt_floor_add_one _
  have hrm : d * Real.exp (-(𝔡 / 2)) ≤ rp * (8 * N)⁻¹ ^ h := by
    have hqh : Real.exp (-(𝔡 / 4)) ≤ (8 * N)⁻¹ ^ h := by
      rw [show (8 * N)⁻¹ = Real.exp (-L) by rw [hL, Real.exp_neg, Real.exp_log (by positivity)],
        ← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by linarith)
    have he : Real.exp (-(𝔡 / 2)) = Real.exp (-(𝔡 / 4)) * Real.exp (-(𝔡 / 4)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [he, hrp]
    have := mul_le_mul_of_nonneg_left hqh (mul_pos hdpos (Real.exp_pos (-(𝔡 / 4)))).le
    linarith
  -- the walk and the two bounds for the form at its endpoint law
  obtain ⟨E, hEj, hsplit⟩ := exists_walk_of_annuli x j N rp _ h hN1 hrp_pos hrm hcon
  have hEi_le : ∀ p, dist (x (E p)) (x i) ≤ 2 * d := by
    intro p
    have := dist_triangle (x (E p)) (x j) (x i)
    rw [dist_comm (x j) (x i), ← hd_def] at this
    linarith [hEj p]
  have hEi_pos : ∀ p, 0 < dist (x (E p)) (x i) := by
    intro p
    have := dist_triangle (x i) (x (E p)) (x j)
    rw [dist_comm (x i) (x (E p)), ← hd_def] at this
    linarith [hEj p]
  have hup := walk_form_le x s hs E rp (8 * N)⁻¹ hrp_pos (by positivity)
    (inv_le_one_of_one_le₀ (by linarith)) hsplit
  have hlow := walk_form_ge x s i T d E hTpos.le hEi_pos hEi_le hdT hst
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((2 : ℝ) ^ h)⁻¹ := ⟨_, rfl⟩
  rw [← hc, Real.log_inv, ← hL, hlogrp] at hup
  rw [← hc, hsi, Real.log_mul (by norm_num) hdpos.ne'] at hlow
  have hc_pos : 0 < c := by rw [hc]; positivity
  have hc1 : c ≤ 1 := by rw [hc]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  -- `2^{-h} T' ≤ 2`
  have hcT : c * T ≤ 2 := by
    have h1 : 4 * L * Real.log T ≤ Real.log 2 * 𝔡 := by
      have h2 := mul_le_mul_of_nonneg_right hL81 (by linarith : (0 : ℝ) ≤ Real.log T)
      have h3 := mul_le_mul_of_nonneg_right hlog2.le h𝔡pos.le
      linarith [sq_nonneg (Real.log T)]
    have h4 : Real.log T ≤ ((h + 1 : ℕ) : ℝ) * Real.log 2 := by
      have h5 : Real.log T ≤ Real.log 2 * (𝔡 / (4 * L)) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        linarith
      have h6 := mul_le_mul_of_nonneg_left hh_lt.le (by linarith : (0 : ℝ) ≤ Real.log 2)
      push_cast
      linarith
    have h6 : T ≤ 2 ^ (h + 1) := by
      calc T = Real.exp (Real.log T) := (Real.exp_log hTpos).symm
        _ ≤ Real.exp (((h + 1 : ℕ) : ℝ) * Real.log 2) := Real.exp_le_exp.2 h4
        _ = 2 ^ (h + 1) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    calc c * T ≤ c * 2 ^ (h + 1) := mul_le_mul_of_nonneg_left h6 hc_pos.le
      _ = 2 := by rw [pow_succ, ← mul_assoc, hc, inv_mul_cancel₀ (by positivity), one_mul]
  -- the contradiction
  have f1 : c * Real.log d ≤ c * T := mul_le_mul_of_nonneg_left hlogd hc_pos.le
  have f2 : -(c * Real.log cB) ≤ |Real.log cB| := by
    have h1 := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log cB)) hc_pos.le
    have h2 := mul_le_of_le_one_left hcB_abs hc1
    linarith
  have f3 : 0 ≤ c * 𝔡 := mul_nonneg hc_pos.le h𝔡pos.le
  have f4 := neg_le_abs (Real.log cB)
  have hmain : 3 * 𝔡 / 4 ≤ 4 + 3 * |Real.log cB| + 2 * L + 2 * Real.log 2 := by linarith
  have hX2 : 10 * Real.log T ≤ Real.log T ^ 2 := by
    have := mul_le_mul_of_nonneg_right hlogT10 (by linarith : (0 : ℝ) ≤ Real.log T)
    linarith
  rw [hL_eq] at hmain
  linarith

/-- The random walk and (static) on `v - e_i` (lines 830–841): for a deficient pair, some site
within `r₊/2` of `j` has an empty open annulus of ratio `𝔑` with radii in `[r₋, r₊]`. -/
theorem empty_annulus : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ ν₀ C₁ : ℝ, 0 < ν₀ ∧ 0 < C₁ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x → ∀ C₀ : ℝ, C₁ ≤ C₀ → ∀ i j : Fin m,
          Deficient g b C₀ Z x i j → ∃ (c : Fin m) (r₀ : ℝ), Config g b C₀ Z x i j c r₀ := by
  intro b csep hb hcsep
  obtain ⟨ν₀, hν₀, hst⟩ := static b csep hb hcsep
  refine ⟨ν₀, 1000, hν₀, by norm_num, fun ν hν hνν₀ => ?_⟩
  have hT : Tendsto sepT (𝓝[>] 0) atTop := Scales.tendsto_T.atTop_div_const (by norm_num)
  filter_upwards [hst ν hν hνν₀, hT.eventually_ge_atTop (Real.exp (3 * |Real.log cB| + 10))]
    with g hg hTg
  intro n Cs lam ε Z m x hH C₀ hC₀ i j hD
  have hp : 0 < poleAt g b Z x i := hH.cores.pole_pos i
  have hdpos : 0 < dist (x i) (x j) := lt_of_lt_of_le hcsep (hH.cores.sep i j (Ne.symm hD.ne))
  have hs : ∀ l, markAt g b Z x l ≤ 0 := fun l =>
    Real.log_nonpos (hH.cores.pole_pos l).le (hH.cores.pole_le_one l)
  have hsi : markAt g b Z x i = -deficit g b Z x i j - Real.log (dist (x i) (x j)) := by
    unfold deficit markAt
    rw [Real.log_mul hp.ne' hdpos.ne']
    ring
  have h𝔡 : 1000 * Real.log (sepT g) ^ 2 < deficit g b Z x i j :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hC₀ (sq_nonneg _)) hD.deficit_gt
  have hT50 : Scales.T g / 50 = 20 * sepT g := by unfold sepT; ring
  have hstatic : ∀ v : Fin m → ℝ, ∑ l, v l = 0 →
      (∀ l, v l ≠ 0 → dist (x l) (x i) ≤ Real.exp (sepT g)) →
      -(Real.exp (-(20 * sepT g)) * (v ⬝ᵥ v)) ≤ v ⬝ᵥ (staticMat (markAt g b Z x) x *ᵥ v) := by
    intro v hv hsupp
    have := hg n Cs lam ε Z m x hH i v hv hsupp
    rwa [hT50] at this
  obtain ⟨c, r₀, h1, h2, h3, h4⟩ := exists_empty_annulus x (markAt g b Z x) i j (sepT g)
    (deficit g b Z x i j) hs hdpos hsi hD.close hTg h𝔡 hstatic
  exact ⟨c, r₀, hD, h1, h2, h3, h4⟩

end LTSmallExp.Local
