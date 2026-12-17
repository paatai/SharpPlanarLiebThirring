import LTFixedRank.Cut.Fields
import LTFixedRank.Screen.Joining
import LTFixedRank.Selection.Cells

/-!
# The final stage of the cut construction: records and step statements

Paper, Sections 2–4, output used by Sections 5–7. Along a normalized optimizer sequence
`T : OptSeq j`, choose `m` at the last limiting powered ratio `t_{i+1}/t_i` strictly below one
(`m = 0` if none) and `q = j - m ≥ 1`. In the final units `k_{m+1} = 1` (dilation by
`s₀ = k_{m+1}`), the cut induction of Section 4 (at most `j - 1` transitions, each using the
selection of Section 2, the screening of Section 3 and Prop. `cut`) produces:

* an exterior `Ω` with bounded complement, the compact background `W₀ = V 𝟙_{Ωᶜ}` carrying
  exactly the `m` retained states, all below `-4u²` on the shallow window `I₊`;
* primitive poles `X_l` with native momenta `s_l`, the exterior kernel bounds `(screenout)`
  with depths `T_l(u) = log(s_l/u)` on `I₊`;
* the price bound `L_j ∫_Ω V^p ≤ Σ_{i>m} t_i + o(1)`;
* the retained field bound `(retainF)` on `Ω`;
* the final shallow seeds (one-scale cells) with the pole separation alternatives.

This file holds the records (`FinalStage`, `FinalComponents`, `GroupStage`) and the statements
`StageStep` (proved as `stage_step` in `Cut/NextExterior/Step.lean`, milestone P13-step) and
`StageFinal` (proved as `stage_final` in `Cut/NextExterior.lean`); the assembly
`exists_finalStage` is in `Cut/NextExterior.lean`.
Changes to the records need the coordinator's agreement.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ}

/-- The potential `V_n` of a normalized optimizer sequence. -/
def OptSeq.V (T : OptSeq j) (n : ℕ) : Plane → ℝ := (T.opt n).V

/-- The momentum `k_i` of the optimizer at index `n` (largest momentum `k_1 = 1`). -/
def OptSeq.k (T : OptSeq j) (n i : ℕ) : ℝ := momentum (T.V n) i

/-- The shallow window `I₊ = [h² e^{-γ^{-1/2}}/2, 2 h⁻¹ e^{γ^{-1/2}}]` in final units, where
`h = a_q` is the smallest shallow momentum. -/
def shallowWindow (γ h : ℝ) : Set ℝ :=
  Set.Icc (h ^ 2 * Real.exp (-(γ ^ (-(1 / 2 : ℝ)))) / 2) (2 * h⁻¹ * Real.exp (γ ^ (-(1 / 2 : ℝ))))

/-- Per-pole seed and addition data of a compact background `W = Σ_l (seed l + add l)`
(disjoint supports). In the native coordinates `X̄ = s_l (x - X_l)` of pole `l`: the seed has
mass `≍ γ`, bounded native price, support with `γ log(2 + s_l|x - X_l|) ≤ C`, vanishing squared
logarithmic pair moment about the native reference radius `ρ_l` (`γ |log ρ_l| ≤ C`); the addition
satisfies `(zadd)`: `‖ādd‖_p = o(γ)` and `∫ add (1 + γ log(2 + s_l|x - X_l|))² = o(γ)`. These are
the hypotheses of `stability_test` and give the component properties of `ComponentHyp`.
Integrals are `lintegral`s or Bochner integrals of `L^p` functions. -/
structure PoleCells (γ : ℕ → ℝ) (W : ℕ → Plane → ℝ) (npole : ℕ) (X : ℕ → Fin npole → Plane)
    (s : ℕ → Fin npole → ℝ) where
  seed : ℕ → Fin npole → Plane → ℝ
  add : ℕ → Fin npole → Plane → ℝ
  ρ : ℕ → Fin npole → ℝ
  ρ_pos : ∀ n l, 0 < ρ n l
  seed_measurable : ∀ n l, Measurable (seed n l)
  add_measurable : ∀ n l, Measurable (add n l)
  seed_nonneg : ∀ n l x, 0 ≤ seed n l x
  add_nonneg : ∀ n l x, 0 ≤ add n l x
  seed_memLp : ∀ n l, MemLp (seed n l) (ENNReal.ofReal (1 + γ n))
  add_memLp : ∀ n l, MemLp (add n l) (ENNReal.ofReal (1 + γ n))
  seed_integrable : ∀ n l, Integrable (seed n l)
  add_integrable : ∀ n l, Integrable (add n l)
  sum : ∀ n, W n = ∑ l, (seed n l + add n l)
  seed_add_disjoint : ∀ n l, Disjoint (Function.support (seed n l)) (Function.support (add n l))
  disjoint : ∀ n, Pairwise fun l l' => Disjoint (Function.support (seed n l + add n l))
    (Function.support (seed n l' + add n l'))
  seed_mass : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l,
    ENNReal.ofReal (c * γ n) ≤ ∫⁻ x, ENNReal.ofReal (seed n l x) ∧
      ∫⁻ x, ENNReal.ofReal (seed n l x) ≤ ENNReal.ofReal (C * γ n)
  seed_price : ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l,
    price (γ n) (rescale (s n l) (X n l) (seed n l)) Set.univ ≤ C
  seed_support : ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l x, seed n l x ≠ 0 →
    γ n * Real.log (2 + s n l * ‖x - X n l‖) ≤ C
  seed_pair : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l,
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (seed n l x * seed n l y *
      Real.log (s n l * ‖x - y‖ / ρ n l) ^ 2) ≤ ENNReal.ofReal ε
  ρ_log : ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, γ n * |Real.log (ρ n l)| ≤ C
  add_lp : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l,
    lpNorm (γ n) (rescale (s n l) (X n l) (add n l)) ≤ ε * γ n
  add_log : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l,
    ∫⁻ x, ENNReal.ofReal (add n l x * (1 + γ n * Real.log (2 + s n l * ‖x - X n l‖)) ^ 2) ≤
      ENNReal.ofReal (ε * γ n)

/-- The compact components of a cut (any stage): component `c` is the disc `B(centre c, A c)` with
slowest native momentum `sC c`, containing the poles `l` with `comp l = c` and the supports of their
cells; the cut is the union of the discs; separations divided by the larger radius diverge;
`s_C A → ∞`; `(wf)` (small outer part in disc units); each component carries exactly as many
negative eigenvalues as poles, all with `k² ≥ s_C²/4` (window-independent native counts). -/
structure CutComponents (γ : ℕ → ℝ) (W₀ : ℕ → Plane → ℝ) (Ω : ℕ → Set Plane) (npole : ℕ)
    (X : ℕ → Fin npole → Plane) (s : ℕ → Fin npole → ℝ) (cell : ℕ → Fin npole → Plane → ℝ) where
  nc : ℕ
  centre : ℕ → Fin nc → Plane
  A : ℕ → Fin nc → ℝ
  A_pos : ∀ n c, 0 < A n c
  sC : ℕ → Fin nc → ℝ
  sC_pos : ∀ n c, 0 < sC n c
  comp : Fin npole → Fin nc
  sC_le : ∀ n l, sC n (comp l) ≤ s n l
  /-- `sC` is the slowest pole momentum of its component -/
  sC_eq : ∀ n c, ∃ l, comp l = c ∧ sC n c = s n l
  pole_in : ∀ n l, ‖X n l - centre n (comp l)‖ ≤ A n (comp l)
  cut_sub : ∀ n, (Ω n)ᶜ ⊆ ⋃ c, closedBall (centre n c) (A n c)
  /-- the cut is exactly the union of the component discs -/
  disc_sub : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c, closedBall (centre n c) (A n c) ⊆ (Ω n)ᶜ
  sep : ∀ c c', c ≠ c' → Tendsto (fun n => ‖centre n c - centre n c'‖ / max (A n c) (A n c'))
    (𝔘 : Filter ℕ) atTop
  sA_large : ∀ c, Tendsto (fun n => sC n c * A n c) (𝔘 : Filter ℕ) atTop
  wf : ∀ c, IsO1 fun n => lpNorm (γ n) ({ξ : Plane | 1 / 2 ≤ ‖ξ‖}.indicator
    (rescale (A n c)⁻¹ (centre n c) ((closedBall (centre n c) (A n c)).indicator (W₀ n)))) / γ n
  cell_in : ∀ n l x, cell n l x ≠ 0 → ‖x - centre n (comp l)‖ ≤ A n (comp l)
  count : ∀ c, ∀ᶠ n in (𝔘 : Filter ℕ),
    ENNReal.ofReal (sC n c ^ 2 / 4) ≤
        kSq ((closedBall (centre n c) (A n c)).indicator (W₀ n))
          (Finset.univ.filter fun l => comp l = c).card ∧
      kSq ((closedBall (centre n c) (A n c)).indicator (W₀ n))
          ((Finset.univ.filter fun l => comp l = c).card + 1) = 0

/-- The compact components of the final cut, in final units: component `c` is the disc
`B(centre c, A c)` with slowest native momentum `sC c`, containing the poles `l` with
`comp l = c`; the background `W₀ = V' 𝟙_{Ωᶜ}` is the disjoint sum of the primitive cells `cell l`,
each `o(1)`-close in Hilbert–Schmidt norm to a rank-one operator on its charge, uniformly in the
momentum; each component carries exactly as many negative eigenvalues as poles, all below
`-sC²/4`; `(wf)` gives the small outer part `‖W̃ 𝟙_{|ξ| ≥ 1/2}‖_p = o(γ)` with
`W̃(ξ) = A² W_C(X_C + A ξ)`. -/
structure FinalComponents (T : OptSeq j) (m : ℕ) (V' : ℕ → Plane → ℝ) (Ω : ℕ → Set Plane)
    (npole : ℕ) (X : ℕ → Fin npole → Plane) (s : ℕ → Fin npole → ℝ) where
  nc : ℕ
  centre : ℕ → Fin nc → Plane
  A : ℕ → Fin nc → ℝ
  A_pos : ∀ n c, 0 < A n c
  sC : ℕ → Fin nc → ℝ
  sC_pos : ∀ n c, 0 < sC n c
  comp : Fin npole → Fin nc
  sC_le : ∀ n l, sC n (comp l) ≤ s n l
  pole_in : ∀ n l, ‖X n l - centre n (comp l)‖ ≤ A n (comp l)
  /-- the cut is the union of the component discs -/
  cut_sub : ∀ n, (Ω n)ᶜ ⊆ ⋃ c, closedBall (centre n c) (A n c)
  /-- the cut is exactly the union of the component discs -/
  disc_sub : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c, closedBall (centre n c) (A n c) ⊆ (Ω n)ᶜ
  /-- separations divided by the larger radius diverge -/
  sep : ∀ c c', c ≠ c' → Tendsto (fun n => ‖centre n c - centre n c'‖ / max (A n c) (A n c'))
    (𝔘 : Filter ℕ) atTop
  /-- `s_C A → ∞` -/
  sA_large : ∀ c, Tendsto (fun n => sC n c * A n c) (𝔘 : Filter ℕ) atTop
  /-- `γ T_C ≥ c'` with `T_C = log s_C` (testing momentum `≈ 1`) -/
  depth : ∃ c' > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c, c' ≤ T.γ n * Real.log (sC n c)
  /-- `u A ≤ e^{-κ T_C}` on the window -/
  window_small : ∃ κ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c,
    ∀ u ∈ shallowWindow (T.γ n) (T.k n j / T.k n (m + 1)),
      u * A n c ≤ Real.exp (-(κ * Real.log (sC n c)))
  /-- `(wf)`: small outer part of each component in disc units -/
  wf : ∀ c, IsO1 fun n => lpNorm (T.γ n) ({ξ : Plane | 1 / 2 ≤ ‖ξ‖}.indicator
    (rescale (A n c)⁻¹ (centre n c)
      ((closedBall (centre n c) (A n c)).indicator ((Ω n)ᶜ.indicator (V' n))))) / T.γ n
  cell : ℕ → Fin npole → Plane → ℝ
  ρ : ℕ → Fin npole → ℝ
  ρ_pos : ∀ n l, 0 < ρ n l
  cell_measurable : ∀ n l, Measurable (cell n l)
  cell_nonneg : ∀ n l x, 0 ≤ cell n l x
  cell_memLp : ∀ n l, MemLp (cell n l) (ENNReal.ofReal (1 + T.γ n))
  cells_sum : ∀ n, (Ω n)ᶜ.indicator (V' n) = ∑ l, cell n l
  cells_disjoint : ∀ n, Pairwise fun l l' =>
    Disjoint (Function.support (cell n l)) (Function.support (cell n l'))
  cell_in : ∀ n l x, cell n l x ≠ 0 → ‖x - centre n (comp l)‖ ≤ A n (comp l)
  /-- seed and addition data of the cells (native reference radius `poles.ρ = s ρ`) -/
  poles : PoleCells T.γ (fun n => (Ω n)ᶜ.indicator (V' n)) npole X s
  cell_eq : ∀ n l, cell n l = poles.seed n l + poles.add n l
  ρ_eq : ∀ n l, ρ n l = poles.ρ n l / s n l
  /-- uniform rank-one Hilbert–Schmidt bound for each primitive cell -/
  rank_one : ∀ l, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u > 0,
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (cell n l x * cell n l y *
      (freeKernel u (x - y) - freeKernelAt u (ρ n l)) ^ 2) ≤ ENNReal.ofReal ε
  /-- each component has exactly as many negative eigenvalues as poles, all below `-sC²/4` -/
  count : ∀ c, ∀ᶠ n in (𝔘 : Filter ℕ),
    ENNReal.ofReal (sC n c ^ 2 / 4) ≤
        kSq ((closedBall (centre n c) (A n c)).indicator ((Ω n)ᶜ.indicator (V' n)))
          (Finset.univ.filter fun l => comp l = c).card ∧
      kSq ((closedBall (centre n c) (A n c)).indicator ((Ω n)ᶜ.indicator (V' n)))
          ((Finset.univ.filter fun l => comp l = c).card + 1) = 0

/-- The final stage: data in final units. -/
structure FinalStage (T : OptSeq j) where
  m : ℕ
  q : ℕ
  m_add_q : m + q = j
  one_le_q : 1 ≤ q
  /-- the last strict power gap is at index `m` -/
  gap : 1 ≤ m → ∃ θ < 1, ∀ᶠ n in (𝔘 : Filter ℕ),
    (T.k n (m + 1) / T.k n m) ^ Exps.r (T.γ n) ≤ θ
  /-- no strict power gap after `m`: the shallow powers are asymptotically equal
  (`h^r → 1`, hence `γ log(1/h) → 0`) -/
  shallow_flat : Tendsto (fun n => (T.k n j / T.k n (m + 1)) ^ Exps.r (T.γ n)) (𝔘 : Filter ℕ) (𝓝 1)
  /-- the potential in final units -/
  V' : ℕ → Plane → ℝ
  V'_eq : ∀ n, V' n = rescale (T.k n (m + 1)) 0 (T.V n)
  Ω : ℕ → Set Plane
  Ω_meas : ∀ n, MeasurableSet (Ω n)
  Ω_compl_bdd : ∀ n, Bornology.IsBounded (Ω n)ᶜ
  npole : ℕ
  X : ℕ → Fin npole → Plane
  s : ℕ → Fin npole → ℝ
  s_pos : ∀ n l, 0 < s n l
  /-- the background carries exactly the `m` retained states, below `-4u²` on the window -/
  background : ∀ᶠ n in (𝔘 : Filter ℕ),
    kSq ((Ω n)ᶜ.indicator (V' n)) (m + 1) = 0 ∧ ∀ u ∈ shallowWindow (T.γ n) (T.k n j / T.k n (m + 1)),
      1 ≤ m → ENNReal.ofReal (4 * u ^ 2) ≤ kSq ((Ω n)ᶜ.indicator (V' n)) m
  /-- `(screenout)` on the window, depths `T_l(u) = log(s_l/u)` -/
  screen : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ u ∈ shallowWindow (T.γ n) (T.k n j / T.k n (m + 1)),
      ScreenOut (resolventKernel ((Ω n)ᶜ.indicator (V' n)) u) u (Ω n) (X n)
        (fun l => Real.log (s n l / u)) c C
  /-- the compact components of the cut -/
  components : FinalComponents T m V' Ω npole X s
  /-- every pole is deep on the window: `log(s_l/u) ≥ c/γ` -/
  deep : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, ∀ u ∈ shallowWindow (T.γ n) (T.k n j / T.k n (m + 1)),
    c / T.γ n ≤ Real.log (s n l / u)
  /-- price of the exterior -/
  exterior_price : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
    (L j (T.γ n)).toReal * potInt (T.γ n) (V' n) (Ω n) ≤
      ∑ i ∈ Finset.Ioc m j, (T.k n i / T.k n (m + 1)) ^ Exps.r (T.γ n) + ε
  /-- `(retainF)`: each retained field decays on the exterior away from its own sites, the poles
  with `s_l ≤ κ'_i` and `κ'_i^r ≤ C s_l^r` (paper l.442–445) -/
  retainF : ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin (T.el n).M, (i : ℕ) < m →
    ∀ᵐ x ∂volume, x ∈ Ω n →
      |T.k n (m + 1) ^ (-T.γ n) * elField (T.el n) i ((T.k n (m + 1))⁻¹ • x)| ≤
        C * ((T.el n).κ i / T.k n (m + 1)) ^ T.γ n *
          ∑ l ∈ Finset.univ.filter (fun l => s n l ≤ (T.el n).κ i / T.k n (m + 1) ∧
              ((T.el n).κ i / T.k n (m + 1)) ^ Exps.r (T.γ n) ≤ C * s n l ^ Exps.r (T.γ n)),
            Real.exp (-((T.el n).κ i / T.k n (m + 1)) * ‖x - X n l‖ / 4)
  clearance : ∃ θ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, ∀ x ∈ Ω n,
    Real.exp (θ * Real.log (s n l)) ≤ s n l * ‖x - X n l‖
  /-- the final shallow seeds: centres, reference radii and masses `(4π + o(1))γ` -/
  seed : ℕ → Fin q → Plane
  seedSet : ℕ → Fin q → Set Plane
  seed_meas : ∀ n i, MeasurableSet (seedSet n i)
  seed_disjoint : ∀ n, Pairwise fun i i' => Disjoint (seedSet n i) (seedSet n i')
  seed_in_Ω : ∀ n i, seedSet n i ⊆ Ω n
  seed_radius : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, seedSet n i ⊆
    closedBall (seed n i) (Real.exp (-(1 / 2 - ε) / T.γ n))
  seed_mass : ∀ i, IsO1 fun n => mass (V' n) (seedSet n i) / (4 * Real.pi * T.γ n) - 1
  /-- the seeds are uniformly rank one in Hilbert–Schmidt norm about reference radii
  `ρ_i ≥ e^{-C/γ}` (from the one-scale structure, paper l.522/529) -/
  seed_hs : ∃ ρ : ℕ → Fin q → ℝ, (∃ C : ℝ, ∀ n i, Real.exp (-(C / T.γ n)) ≤ ρ n i) ∧
    ∀ i, ∀ δ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u > 0,
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((seedSet n i).indicator (V' n) x *
        (seedSet n i).indicator (V' n) y *
        (freeKernel u (x - y) - freeKernelAt u (ρ n i)) ^ 2) ≤ ENNReal.ofReal δ
  /-- the unselected exterior price vanishes -/
  seed_residual : IsO1 fun n => price (T.γ n) (V' n) (Ω n \ ⋃ i, seedSet n i)
  /-- separation of shallow seeds, `γ log₊(1/(h D_{ii'})) → 0`, written without division:
  `h D_{ii'} ≥ e^{-ε/γ}` eventually for every `ε > 0` -/
  seed_sep : ∀ i i', i ≠ i' → ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
    Real.exp (-(ε / T.γ n)) ≤ T.k n j / T.k n (m + 1) * ‖seed n i - seed n i'‖
  /-- each pole is either infinitely deep or separated from the seeds
  (`γ log₊(1/|x_i - X_l|) → 0`, written as `|x_i - X_l| ≥ e^{-ε/γ}` eventually) -/
  pole_alt : ∀ l, (Tendsto (fun n => T.γ n * Real.log (s n l)) (𝔘 : Filter ℕ) atTop) ∨
    ∀ i, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), Real.exp (-(ε / T.γ n)) ≤ ‖seed n i - X n l‖

/-- `k_1(0)² = 0`: the free Laplacian has no negative eigenvalue. -/
theorem kSq_zero_one : kSq (0 : Plane → ℝ) 1 = 0 := by
  refine le_antisymm (iSup₂_le fun F hF => iSup_le fun hrank => ?_) bot_le
  obtain ⟨f, hfF, hf0⟩ : ∃ f ∈ F, f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : F = ⊥ := (Submodule.eq_bot_iff F).2 hcon
    rw [this, finrank_bot] at hrank
    exact zero_ne_one hrank
  refine iInf₂_le_of_le f hfF (iInf_le_of_le hf0 ?_)
  have hm := massSq_pos_of_mem (hF hfF) hf0
  have he : 0 ≤ energy 0 f := by
    simp only [energy, Pi.zero_apply, zero_mul, integral_zero, sub_zero]
    exact integral_nonneg fun _ => sq_nonneg _
  simp only [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, neg_nonpos]
  exact div_nonneg he hm.le

/-! ### The induction over groups (Section 4.3)

Groups are maximal lists of comparable powers `t_i = k_i^r`, separated by zero limiting ratios
`t_{i+1}/t_i → 0` (`ZeroGap`). A `GroupStage` records the cut produced before the group starting
at index `a`, in the normalized units `k_1 = 1`:
the exterior `Ω`, the poles with native momenta, the deep count of the compact background
(`a - 1` retained states, below `-4u²` on every window `|log(u/k_a)| ≤ C/γ`), `(screenout)` on
those windows, the price bound `L_j ∫_Ω V^p ≤ Σ_{i ≥ a} t_i + o(t_a)`, infinite depths of the
poles at `k_a`, and `(retainF)` for the retained fields. The empty cut is a `GroupStage` at
`a = 1` (`initial_stage`). Across a zero gap, the selection of Section 2, Prop. `cut`, the fields
of Section 4.2 and the component response of Section 3 produce the next stage (`stage_step`);
at the last group the construction stops at the last strict gap (`stage_final`). -/

/-- The powered ratio `t_{i+1}/t_i = (k_{i+1}/k_i)^r`. -/
def OptSeq.ratio (T : OptSeq j) (n i : ℕ) : ℝ := (T.k n (i + 1) / T.k n i) ^ Exps.r (T.γ n)

/-- A zero limiting powered ratio after index `i`. -/
def OptSeq.ZeroGap (T : OptSeq j) (i : ℕ) : Prop := IsO1 fun n => T.ratio n i

/-- The window `k e^{-C/γ} ≤ u ≤ k e^{C/γ}` of testing momenta. -/
def groupWindow (γ k C : ℝ) : Set ℝ := Set.Icc (k * Real.exp (-(C / γ))) (k * Real.exp (C / γ))

/-- The cut before the group starting at index `a` (normalized units `k_1 = 1`). -/
structure GroupStage (T : OptSeq j) where
  a : ℕ
  one_le_a : 1 ≤ a
  a_le_j : a ≤ j
  prev_gap : a = 1 ∨ T.ZeroGap (a - 1)
  Ω : ℕ → Set Plane
  Ω_meas : ∀ n, MeasurableSet (Ω n)
  Ω_compl_bdd : ∀ n, Bornology.IsBounded (Ω n)ᶜ
  npole : ℕ
  X : ℕ → Fin npole → Plane
  s : ℕ → Fin npole → ℝ
  s_pos : ∀ n l, 0 < s n l
  /-- pole `l` is the retained level `l + 1` -/
  npole_eq : npole = a - 1
  /-- the native momentum of a pole is at most its level's momentum -/
  pole_le : ∀ n (l : Fin npole), s n l ≤ T.k n ((l : ℕ) + 1)
  /-- all marks of one group share the native momentum of its slowest level `g`, which precedes a
  zero gap (paper l.445) -/
  native : ∀ l : Fin npole, ∃ g, (l : ℕ) + 1 ≤ g ∧ g < a ∧ T.ZeroGap g ∧ ∀ n, s n l = T.k n g
  /-- every pole is infinitely deep at the scale `k_a` -/
  deep : ∀ l, Tendsto (fun n => T.γ n * Real.log (s n l / T.k n a)) (𝔘 : Filter ℕ) atTop
  /-- the compact background carries exactly the `a - 1` retained states, far below the window -/
  background : ∀ Cw : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ),
    kSq ((Ω n)ᶜ.indicator (T.V n)) a = 0 ∧ ∀ u ∈ groupWindow (T.γ n) (T.k n a) Cw,
      2 ≤ a → ENNReal.ofReal (4 * u ^ 2) ≤ kSq ((Ω n)ᶜ.indicator (T.V n)) (a - 1)
  /-- `(screenout)` on every window `|log(u/k_a)| ≤ C/γ`, constants uniform in the window -/
  screen : ∃ c C : ℝ, 0 < c ∧ ∀ Cw : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ u ∈ groupWindow (T.γ n) (T.k n a) Cw,
      ScreenOut (resolventKernel ((Ω n)ᶜ.indicator (T.V n)) u) u (Ω n) (X n)
        (fun l => Real.log (s n l / u)) c C
  /-- the price of the exterior -/
  exterior_price : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
    (L j (T.γ n)).toReal * potInt (T.γ n) (T.V n) (Ω n) ≤
      ∑ i ∈ Finset.Icc a j, T.k n i ^ Exps.r (T.γ n) + ε * T.k n a ^ Exps.r (T.γ n)
  /-- `(retainF)` for the retained fields on the exterior, summed over their own sites -/
  retainF : ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin (T.el n).M, (i : ℕ) + 1 < a →
    ∀ᵐ x ∂volume, x ∈ Ω n →
      |elField (T.el n) i x| ≤ C * (T.el n).κ i ^ T.γ n *
        ∑ l ∈ Finset.univ.filter (fun l => s n l ≤ (T.el n).κ i ∧
            (T.el n).κ i ^ Exps.r (T.γ n) ≤ C * s n l ^ Exps.r (T.γ n)),
          Real.exp (-((T.el n).κ i * ‖x - X n l‖ / 4))
  /-- seed and addition data of the background cells, in the poles' native coordinates -/
  cells : PoleCells T.γ (fun n => (Ω n)ᶜ.indicator (T.V n)) npole X s
  /-- extent of the cut: `Ωᶜ ⊆ ⋃_l B(X_l, 2 e^{θ_S log(s_l/k_a)}/s_l)`, with the band height
  `θ_S ≤ 1/8 + 2(a-1)/(16j)` of the transition that made it (bands indexed by the group start);
  each cell lies in its own protected disc of the same radius -/
  extent : ∃ θS : ℝ, 0 < θS ∧ θS ≤ 1 / 8 + 2 * ((a : ℝ) - 1) / (16 * j) ∧
    (∀ᶠ n in (𝔘 : Filter ℕ), (Ω n)ᶜ ⊆
      ⋃ l, closedBall (X n l) (2 * Real.exp (θS * Real.log (s n l / T.k n a)) / s n l)) ∧
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l x, cells.seed n l x + cells.add n l x ≠ 0 →
      x ∈ closedBall (X n l) (2 * Real.exp (θS * Real.log (s n l / T.k n a)) / s n l)
  /-- the compact components of the cut (maintained by `stage_step`) -/
  components : CutComponents T.γ (fun n => (Ω n)ᶜ.indicator (T.V n)) Ω npole X s
    (fun n l => cells.seed n l + cells.add n l)
  /-- upper bound on the component radii: `k_a A_c ≤ e^{-κ log(s_C/k_a)}` -/
  comp_small : ∃ κ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c, T.k n a * components.A n c ≤
    Real.exp (-(κ * Real.log (components.sC n c / T.k n a)))
  /-- clearance of the exterior from the poles, `s_l dist(X_l, Ω) ≥ e^{θ log(s_l/k_a)}` -/
  clearance : ∃ θ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, ∀ x ∈ Ω n,
    Real.exp (θ * Real.log (s n l / T.k n a)) ≤ s n l * ‖x - X n l‖

/-- A strict limiting powered ratio after index `i`. -/
def OptSeq.StrictGap (T : OptSeq j) (i : ℕ) : Prop :=
  ∃ θ < 1, ∀ᶠ n in (𝔘 : Filter ℕ), T.ratio n i ≤ θ

/-- The cut before the shallow list starting at index `a = m + 1` (normalized units `k_1 = 1`),
after the last strict gap: like `GroupStage`, but the poles retained at a positive gap are only
deep at finite rate (`c/γ ≤ log(s_l/k_a)`), the window fields hold on the shallow window
`k_a · I₊`, and the shallow seeds of the last selection are recorded. `PreFinal → FinalStage` is a
rescaling by `k_a` plus checks. -/
structure PreFinal (T : OptSeq j) where
  a : ℕ
  one_le_a : 1 ≤ a
  a_le_j : a ≤ j
  /-- no strict gap after `m = a - 1`: the shallow powers are asymptotically equal -/
  flat : Tendsto (fun n => (T.k n j / T.k n a) ^ Exps.r (T.γ n)) (𝔘 : Filter ℕ) (𝓝 1)
  /-- the gap before the shallow list is strict (or there is no retained state) -/
  prev_gap : a = 1 ∨ T.StrictGap (a - 1)
  Ω : ℕ → Set Plane
  Ω_meas : ∀ n, MeasurableSet (Ω n)
  Ω_compl_bdd : ∀ n, Bornology.IsBounded (Ω n)ᶜ
  npole : ℕ
  X : ℕ → Fin npole → Plane
  s : ℕ → Fin npole → ℝ
  s_pos : ∀ n l, 0 < s n l
  /-- pole `l` is the retained level `l + 1` -/
  npole_eq : npole = a - 1
  /-- the native momentum of a pole is at most its level's momentum -/
  pole_le : ∀ n (l : Fin npole), s n l ≤ T.k n ((l : ℕ) + 1)
  /-- all marks of one group share the native momentum of its slowest level `g`; `g` precedes a
  zero gap, except for the last retained group, whose native level `g = a - 1` precedes the
  strict gap (paper l.445) -/
  native : ∀ l : Fin npole, ∃ g, (l : ℕ) + 1 ≤ g ∧ g < a ∧
    (T.ZeroGap g ∨ (g = a - 1 ∧ T.StrictGap g)) ∧ ∀ n, s n l = T.k n g
  /-- every pole is deep at least at rate `c/γ` -/
  deep : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, c / T.γ n ≤ Real.log (s n l / T.k n a)
  /-- the compact background carries exactly the `a - 1` retained states, below `-4u²` on the
  shallow window -/
  background : ∀ᶠ n in (𝔘 : Filter ℕ),
    kSq ((Ω n)ᶜ.indicator (T.V n)) a = 0 ∧
      ∀ u ∈ shallowWindow (T.γ n) (T.k n j / T.k n a),
        2 ≤ a → ENNReal.ofReal (4 * (T.k n a * u) ^ 2) ≤ kSq ((Ω n)ᶜ.indicator (T.V n)) (a - 1)
  /-- `(screenout)` on the shallow window (testing momenta `k_a u`) -/
  screen : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ u ∈ shallowWindow (T.γ n) (T.k n j / T.k n a),
      ScreenOut (resolventKernel ((Ω n)ᶜ.indicator (T.V n)) (T.k n a * u)) (T.k n a * u) (Ω n)
        (X n) (fun l => Real.log (s n l / (T.k n a * u))) c C
  exterior_price : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
    (L j (T.γ n)).toReal * potInt (T.γ n) (T.V n) (Ω n) ≤
      ∑ i ∈ Finset.Icc a j, T.k n i ^ Exps.r (T.γ n) + ε * T.k n a ^ Exps.r (T.γ n)
  retainF : ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin (T.el n).M, (i : ℕ) + 1 < a →
    ∀ᵐ x ∂volume, x ∈ Ω n →
      |elField (T.el n) i x| ≤ C * (T.el n).κ i ^ T.γ n *
        ∑ l ∈ Finset.univ.filter (fun l => s n l ≤ (T.el n).κ i ∧
            (T.el n).κ i ^ Exps.r (T.γ n) ≤ C * s n l ^ Exps.r (T.γ n)),
          Real.exp (-((T.el n).κ i * ‖x - X n l‖ / 4))
  cells : PoleCells T.γ (fun n => (Ω n)ᶜ.indicator (T.V n)) npole X s
  extent : ∃ θS : ℝ, 0 < θS ∧ θS ≤ 1 / 4 ∧
    (∀ᶠ n in (𝔘 : Filter ℕ), (Ω n)ᶜ ⊆
      ⋃ l, closedBall (X n l) (2 * Real.exp (θS * Real.log (s n l / T.k n a)) / s n l)) ∧
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l x, cells.seed n l x + cells.add n l x ≠ 0 →
      x ∈ closedBall (X n l) (2 * Real.exp (θS * Real.log (s n l / T.k n a)) / s n l)
  components : CutComponents T.γ (fun n => (Ω n)ᶜ.indicator (T.V n)) Ω npole X s
    (fun n l => cells.seed n l + cells.add n l)
  /-- upper bound on the component radii: `k_a A_c ≤ e^{-κ log(s_C/k_a)}` -/
  comp_small : ∃ κ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c, T.k n a * components.A n c ≤
    Real.exp (-(κ * Real.log (components.sC n c / T.k n a)))
  clearance : ∃ θ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, ∀ x ∈ Ω n,
    Real.exp (θ * Real.log (s n l / T.k n a)) ≤ s n l * ‖x - X n l‖
  /-- the shallow seeds of the last selection (`j - a + 1` of them) -/
  seed : ℕ → Fin (j - a + 1) → Plane
  seedSet : ℕ → Fin (j - a + 1) → Set Plane
  seed_meas : ∀ n i, MeasurableSet (seedSet n i)
  seed_disjoint : ∀ n, Pairwise fun i i' => Disjoint (seedSet n i) (seedSet n i')
  seed_in_Ω : ∀ n i, seedSet n i ⊆ Ω n
  seed_radius : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, seedSet n i ⊆
    closedBall (seed n i) (Real.exp (-(1 / 2 - ε) / T.γ n) / T.k n a)
  seed_mass : ∀ i, IsO1 fun n => mass (T.V n) (seedSet n i) / (4 * Real.pi * T.γ n) - 1
  seed_hs : ∃ ρ : ℕ → Fin (j - a + 1) → ℝ,
    (∃ C : ℝ, ∀ n i, Real.exp (-(C / T.γ n)) ≤ T.k n a * ρ n i) ∧
    ∀ i, ∀ δ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u > 0,
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((seedSet n i).indicator (T.V n) x *
        (seedSet n i).indicator (T.V n) y *
        (freeKernel u (x - y) - freeKernelAt u (ρ n i)) ^ 2) ≤ ENNReal.ofReal δ
  seed_residual : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
    price (T.γ n) (T.V n) (Ω n \ ⋃ i, seedSet n i) ≤ ε * T.k n a ^ Exps.r (T.γ n)
  seed_sep : ∀ i i', i ≠ i' → ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
    Real.exp (-(ε / T.γ n)) ≤ T.k n j * ‖seed n i - seed n i'‖
  /-- each pole is either infinitely deep or separated from the shallow seeds -/
  pole_alt : ∀ l, (Tendsto (fun n => T.γ n * Real.log (s n l / T.k n a)) (𝔘 : Filter ℕ) atTop) ∨
    ∀ i, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      Real.exp (-(ε / T.γ n)) ≤ T.k n a * ‖seed n i - X n l‖

/-- Statement of the positive-gap step: at the last group, with the last strict gap at `m ≥ a`
(limit ratio in `(0,1)`), the cut at that gap produces the pre-final stage at `m + 1`. -/
def PositiveGapStep (j : ℕ) : Prop :=
  ∀ {T : OptSeq j} (S : GroupStage T) (m : ℕ), S.a ≤ m → m < j →
    (∀ b, S.a ≤ b → b < j → ¬ T.ZeroGap b) → T.StrictGap m →
    (∀ m', m < m' → m' < j → ¬ T.StrictGap m') → ∃ P : PreFinal T, P.a = m + 1

/-- Statement of the induction step: across the first zero gap `b ≥ a`, the cut construction
produces the stage at `b + 1`. -/
def StageStep (j : ℕ) : Prop :=
  ∀ {T : OptSeq j} (S : GroupStage T) (b : ℕ), S.a ≤ b → b < j → T.ZeroGap b →
    (∀ b', S.a ≤ b' → b' < b → ¬ T.ZeroGap b') → ∃ S' : GroupStage T, S'.a = b + 1

/-- Statement of the final step: at the last group (no zero gap after `a`), the construction
stops at the last strict gap and produces the final stage. -/
def StageFinal (j : ℕ) : Prop :=
  ∀ {T : OptSeq j} (S : GroupStage T), (∀ b, S.a ≤ b → b < j → ¬ T.ZeroGap b) →
    Nonempty (FinalStage T)

end LTFixedRank
