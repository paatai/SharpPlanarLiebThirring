import LTSmallExp.Comparison.Cubes.Families

/-!
# The combination over annuli

(paper, lines 1408–1414.) Each column `V_k` is the sum over annuli `m` of the pieces `X_{k,m}`,
and for each `m` the pieces of all the columns are dominated by the smaller of the costs of the two
competitors: the piece itself, of cost `K₁ (m + 1)^j e^{−αm}`, and the piece built on the
near-minimizer of the energy `e_k` of the site, of cost `K₂ (m + 1)^j e^{βm} e_k`. If `2β < α`, the
columns are dominated by `K (K₁ + K₂) min(1, e_k)^{2/3}`.

Proof: for fixed `c`, write `Y_m = Σ_k c_k X_{k,m}` and `θ = (α − 2β)/6`. By Cauchy–Schwarz,
`‖Σ_{m<M} Y_m‖² ≤ (Σ_m e^{−θm}) Σ_{m<M} e^{θm} ‖Y_m‖²`, and the per-annulus bound gives
`Σ_{m<M} e^{θm} ‖Y_m‖² ≤ Σ_k |c_k|² Σ_m e^{θm} min(K₁ (m+1)^j e^{−αm}, K₂ (m+1)^j e^{βm} e_k)`.
The series is at most `K₁ Σ_m (m+1)^j e^{(θ−α)m}` and, by `min(x, y) ≤ x^{1/3} y^{2/3}` and
`K₁^{1/3} K₂^{2/3} ≤ K₁ + K₂`, at most `(K₁ + K₂) e_k^{2/3} Σ_m (m+1)^j e^{−(α−2β)m/6}`.
Let `M → ∞`.
-/

open Filter Topology

noncomputable section

namespace LTSmallExp.Comparison.CubesBq

open LTSmallExp.Comparison.Cubes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **The combination over annuli** (paper, lines 1408–1414): pieces dominated on each annulus `m`
by `min(K₁ (m + 1)^j e^{−αm}, K₂ (m + 1)^j e^{βm} e_k)`, with `0 ≤ β` and `2β < α`, sum to columns
dominated by `K (K₁ + K₂) min(1, e_k)^{2/3}`, with `K` depending only on `α`, `β`, `j`. -/
theorem dominated_of_annuli {α β : ℝ} (hβ : 0 ≤ β) (hαβ : 2 * β < α) (j : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {N : ℕ} (V : Fin N → E) (X : Fin N → ℕ → E),
      (∀ k, Tendsto (fun M => ∑ m ∈ Finset.range M, X k m) atTop (𝓝 (V k))) →
      ∀ e : Fin N → ℝ, (∀ k, 0 ≤ e k) → ∀ K₁ K₂ : ℝ, 0 ≤ K₁ → 0 ≤ K₂ →
      (∀ (m : ℕ) (c : Fin N → ℂ), ‖∑ k, c k • X k m‖ ^ 2 ≤
        ∑ k, ‖c k‖ ^ 2 * min (K₁ * ((m : ℝ) + 1) ^ j * Real.exp (-(α * m)))
          (K₂ * ((m : ℝ) + 1) ^ j * Real.exp (β * m) * e k)) →
      Dominated V fun k => K * (K₁ + K₂) * min 1 (e k) ^ (2 / 3 : ℝ) := by
  set θ := (α - 2 * β) / 6 with hθdef
  have hθ : 0 < θ := by rw [hθdef]; linarith
  have h2θ : 2 * θ ≤ α := by rw [hθdef]; linarith
  -- the weights `w_m = (m + 1)^j e^{−θm}` and their sum `T`
  have hw0 : ∀ m : ℕ, 0 ≤ ((m : ℝ) + 1) ^ j * Real.exp (-(θ * m)) := fun m => by positivity
  have hsum : Summable fun m : ℕ => ((m : ℝ) + 1) ^ j * Real.exp (-(θ * m)) := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul j hθ)
    refine (h.mul_left (Real.exp θ)).congr fun m => ?_
    push_cast
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  set T := ∑' m : ℕ, ((m : ℝ) + 1) ^ j * Real.exp (-(θ * m)) with hTdef
  have hT1 : 1 ≤ T := by
    have h := hsum.le_tsum 0 fun m _ => hw0 m
    simpa using h
  have hTM : ∀ M : ℕ, ∑ m ∈ Finset.range M, ((m : ℝ) + 1) ^ j * Real.exp (-(θ * m)) ≤ T :=
    fun M => hsum.sum_le_tsum _ (fun m _ => hw0 m)
  -- `min(x, y) ≤ x^{1/3} y^{2/3}`
  have hminle : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → min x y ≤ x ^ (1 / 3 : ℝ) * y ^ (2 / 3 : ℝ) := by
    intro x y hx hy
    have hm0 : 0 ≤ min x y := le_min hx hy
    calc min x y = min x y ^ (1 / 3 : ℝ) * min x y ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_add' hm0 (by norm_num)]; norm_num
      _ ≤ x ^ (1 / 3 : ℝ) * y ^ (2 / 3 : ℝ) :=
          mul_le_mul (Real.rpow_le_rpow hm0 (min_le_left _ _) (by norm_num))
            (Real.rpow_le_rpow hm0 (min_le_right _ _) (by norm_num)) (by positivity)
            (by positivity)
  refine ⟨T * T, by positivity, ?_⟩
  intro N V X hV e he K₁ K₂ hK₁ hK₂ hX c
  -- the bound of one term of the series of a site
  have hterm : ∀ (k : Fin N) (m : ℕ),
      Real.exp (θ * m) * min (K₁ * ((m : ℝ) + 1) ^ j * Real.exp (-(α * m)))
        (K₂ * ((m : ℝ) + 1) ^ j * Real.exp (β * m) * e k) ≤
      (K₁ + K₂) * min 1 (e k) ^ (2 / 3 : ℝ) * (((m : ℝ) + 1) ^ j * Real.exp (-(θ * m))) := by
    intro k m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hek0 := he k
    set u := ((m : ℝ) + 1) ^ j with hu_def
    have hu0 : 0 < u := by positivity
    by_cases hek : 1 ≤ e k
    · -- the piece itself
      rw [min_eq_left hek, Real.one_rpow, mul_one]
      calc Real.exp (θ * m) * min (K₁ * u * Real.exp (-(α * m))) (K₂ * u * Real.exp (β * m) * e k)
          ≤ Real.exp (θ * m) * (K₁ * u * Real.exp (-(α * m))) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le
        _ = K₁ * (u * Real.exp (θ * m + -(α * m))) := by rw [Real.exp_add]; ring
        _ ≤ (K₁ + K₂) * (u * Real.exp (-(θ * m))) := by
            have h1 := mul_le_mul_of_nonneg_right h2θ hm
            gcongr
            · linarith
            · linarith
    · -- the piece built on the near-minimizer
      rw [min_eq_right (not_le.1 hek).le]
      have hx : 0 ≤ K₁ * u * Real.exp (-(α * m)) := by positivity
      have hy : 0 ≤ K₂ * u * Real.exp (β * m) * e k := by positivity
      have h2 : (K₁ * u * Real.exp (-(α * m))) ^ (1 / 3 : ℝ) *
            (K₂ * u * Real.exp (β * m) * e k) ^ (2 / 3 : ℝ) =
          K₁ ^ (1 / 3 : ℝ) * K₂ ^ (2 / 3 : ℝ) * e k ^ (2 / 3 : ℝ) *
            (u ^ (1 / 3 : ℝ) * u ^ (2 / 3 : ℝ)) *
            (Real.exp (-(α * m)) ^ (1 / 3 : ℝ) * Real.exp (β * m) ^ (2 / 3 : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]
        ring
      have h3 : u ^ (1 / 3 : ℝ) * u ^ (2 / 3 : ℝ) = u := by
        rw [← Real.rpow_add hu0]; norm_num
      have h4 : Real.exp (θ * m) *
          (Real.exp (-(α * m)) ^ (1 / 3 : ℝ) * Real.exp (β * m) ^ (2 / 3 : ℝ)) =
          Real.exp (-(θ * m)) := by
        rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [hθdef]
        ring
      have h5 : K₁ ^ (1 / 3 : ℝ) * K₂ ^ (2 / 3 : ℝ) ≤ K₁ + K₂ := by
        have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / 3) (w₂ := 2 / 3)
          (by norm_num) (by norm_num) hK₁ hK₂ (by norm_num)
        linarith
      calc Real.exp (θ * m) * min (K₁ * u * Real.exp (-(α * m))) (K₂ * u * Real.exp (β * m) * e k)
          ≤ Real.exp (θ * m) * ((K₁ * u * Real.exp (-(α * m))) ^ (1 / 3 : ℝ) *
            (K₂ * u * Real.exp (β * m) * e k) ^ (2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hminle hx hy) (Real.exp_pos _).le
        _ = K₁ ^ (1 / 3 : ℝ) * K₂ ^ (2 / 3 : ℝ) * e k ^ (2 / 3 : ℝ) *
            (u * Real.exp (-(θ * m))) := by
            rw [h2, h3, ← h4]; ring
        _ ≤ (K₁ + K₂) * e k ^ (2 / 3 : ℝ) * (u * Real.exp (-(θ * m))) := by gcongr
  -- the series of a site
  have hsite : ∀ (k : Fin N) (M : ℕ), ∑ m ∈ Finset.range M, Real.exp (θ * m) *
      min (K₁ * ((m : ℝ) + 1) ^ j * Real.exp (-(α * m)))
        (K₂ * ((m : ℝ) + 1) ^ j * Real.exp (β * m) * e k) ≤
      (K₁ + K₂) * min 1 (e k) ^ (2 / 3 : ℝ) * T := by
    intro k M
    have hs0 : 0 ≤ (K₁ + K₂) * min 1 (e k) ^ (2 / 3 : ℝ) :=
      mul_nonneg (add_nonneg hK₁ hK₂) (Real.rpow_nonneg (le_min zero_le_one (he k)) _)
    calc _ ≤ ∑ m ∈ Finset.range M, (K₁ + K₂) * min 1 (e k) ^ (2 / 3 : ℝ) *
          (((m : ℝ) + 1) ^ j * Real.exp (-(θ * m))) :=
          Finset.sum_le_sum fun m _ => hterm k m
      _ = (K₁ + K₂) * min 1 (e k) ^ (2 / 3 : ℝ) *
          ∑ m ∈ Finset.range M, ((m : ℝ) + 1) ^ j * Real.exp (-(θ * m)) := by
          rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hTM M) hs0
  -- the partial sums over the annuli converge to `Σ_k c_k V_k`
  have hlim : Tendsto (fun M => ∑ m ∈ Finset.range M, ∑ k, c k • X k m) atTop
      (𝓝 (∑ k, c k • V k)) := by
    refine (tendsto_finsetSum Finset.univ fun k _ => (hV k).const_smul (c k)).congr
      fun M => ?_
    simp only [Finset.smul_sum]
    exact Finset.sum_comm
  refine le_of_tendsto' (hlim.norm.pow 2) fun M => ?_
  -- Cauchy–Schwarz with the weights `e^{∓θm}`
  have hCS : ‖∑ m ∈ Finset.range M, ∑ k, c k • X k m‖ ^ 2 ≤
      (∑ m ∈ Finset.range M, Real.exp (-(θ * m))) *
        ∑ m ∈ Finset.range M, Real.exp (θ * m) * ‖∑ k, c k • X k m‖ ^ 2 := by
    have e1 : ∀ m : ℕ, Real.exp (-(θ * m) / 2) * (Real.exp (θ * m / 2) *
        ‖∑ k, c k • X k m‖) = ‖∑ k, c k • X k m‖ := fun m => by
      rw [← mul_assoc, ← Real.exp_add, show -(θ * m) / 2 + θ * m / 2 = 0 by ring,
        Real.exp_zero, one_mul]
    have e2 : ∀ m : ℕ, Real.exp (-(θ * m) / 2) ^ 2 = Real.exp (-(θ * m)) := fun m => by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have e3 : ∀ m : ℕ, (Real.exp (θ * m / 2) * ‖∑ k, c k • X k m‖) ^ 2 =
        Real.exp (θ * m) * ‖∑ k, c k • X k m‖ ^ 2 := fun m => by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
    calc ‖∑ m ∈ Finset.range M, ∑ k, c k • X k m‖ ^ 2
        ≤ (∑ m ∈ Finset.range M, ‖∑ k, c k • X k m‖) ^ 2 := by
          gcongr; exact norm_sum_le _ _
      _ = (∑ m ∈ Finset.range M, Real.exp (-(θ * m) / 2) *
            (Real.exp (θ * m / 2) * ‖∑ k, c k • X k m‖)) ^ 2 := by
          rw [Finset.sum_congr rfl fun m _ => e1 m]
      _ ≤ (∑ m ∈ Finset.range M, Real.exp (-(θ * m) / 2) ^ 2) *
            ∑ m ∈ Finset.range M, (Real.exp (θ * m / 2) * ‖∑ k, c k • X k m‖) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = _ := by
          rw [Finset.sum_congr rfl fun m _ => e2 m, Finset.sum_congr rfl fun m _ => e3 m]
  -- the bound on each annulus
  have hann : ∑ m ∈ Finset.range M, Real.exp (θ * m) * ‖∑ k, c k • X k m‖ ^ 2 ≤
      ∑ k, ‖c k‖ ^ 2 * ∑ m ∈ Finset.range M, Real.exp (θ * m) *
        min (K₁ * ((m : ℝ) + 1) ^ j * Real.exp (-(α * m)))
          (K₂ * ((m : ℝ) + 1) ^ j * Real.exp (β * m) * e k) := by
    calc _ ≤ ∑ m ∈ Finset.range M, Real.exp (θ * m) * ∑ k, ‖c k‖ ^ 2 *
          min (K₁ * ((m : ℝ) + 1) ^ j * Real.exp (-(α * m)))
            (K₂ * ((m : ℝ) + 1) ^ j * Real.exp (β * m) * e k) :=
          Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hX m c) (Real.exp_pos _).le
      _ = _ := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring
  have hexp : ∑ m ∈ Finset.range M, Real.exp (-(θ * m)) ≤ T :=
    (Finset.sum_le_sum fun m _ => le_mul_of_one_le_left (Real.exp_pos _).le
      (one_le_pow₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]))).trans (hTM M)
  calc ‖∑ m ∈ Finset.range M, ∑ k, c k • X k m‖ ^ 2
      ≤ (∑ m ∈ Finset.range M, Real.exp (-(θ * m))) *
        ∑ m ∈ Finset.range M, Real.exp (θ * m) * ‖∑ k, c k • X k m‖ ^ 2 := hCS
    _ ≤ T * ∑ k, ‖c k‖ ^ 2 * ∑ m ∈ Finset.range M, Real.exp (θ * m) *
          min (K₁ * ((m : ℝ) + 1) ^ j * Real.exp (-(α * m)))
            (K₂ * ((m : ℝ) + 1) ^ j * Real.exp (β * m) * e k) :=
        mul_le_mul hexp hann
          (Finset.sum_nonneg fun m _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
          (by linarith)
    _ ≤ T * ∑ k, ‖c k‖ ^ 2 * ((K₁ + K₂) * min 1 (e k) ^ (2 / 3 : ℝ) * T) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hsite k M) (sq_nonneg _)) (by linarith)
    _ = ∑ k, ‖c k‖ ^ 2 * (T * T * (K₁ + K₂) * min 1 (e k) ^ (2 / 3 : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring

end LTSmallExp.Comparison.CubesBq
