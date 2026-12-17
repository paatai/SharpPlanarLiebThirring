import LTFixedRank.Cut.NextExterior.Seeds

/-!
# Fields of a group and the price on the unprotected region (interface)

Paper, Section 4.2. At a stage `S : GroupStage T` before the group `a = S.a, …, b` (no zero gap
inside, a zero gap at `b` if `b < j`), the selection of Section 2 on the exterior potential
`V 𝟙_Ω` in units `k_a` gives the seeds `Sel : GroupSeeds T S b` (`Cut/NextExterior/Seeds.lean`;
site `l` belongs to level `a + l`). In the
normalized units `k_1 = 1` of `S`:

* `GroupSeeds.X Sel n l = k_a⁻¹ x_l` is the physical centre of site `l`, and
  `GroupSeeds.R Sel n l = ρ e^{v_l/γ} / (P_l k_a)` its outer one-scale radius;
* `deepSet S b Sel n y`: the points of `Ω` at native distance `≥ y` from every retained site
  (old poles with their native momenta `s_l`, new sites with the slowest group momentum `k_b`).

`group_fields` returns `GroupFields`:
* `retainF`: `|F_i(x)| ≤ C k_i^γ Σ_l e^{-k_i |x - X_l|/4}` on `Ω` for the new fields
  (`a ≤ i + 1 ≤ b`), summed over the sites of the group (all its powers are comparable);
* `mass_decay` (i) (for `b < j`): `Σ_{i+1 ≤ b} k_i^{-2} ∫_E V e_i² ≤ C γ⁻¹ e^{-y/4}`;
* `deepfar` (for `b < j`): `L_j ∫_E V^p ≤ Σ_{i = b+1}^{j} t_i + C k_b^r e^{-y/8}` (`lintegral` form, as used
  by `farprice_of_deep`);
* `separation`: `2γ log(1/(k_b (D_{ll'} + R_l + R_{l'}))) ≤ √(Δ_l Δ_{l'}) + o(1)` with
  `Δ_l = log(t_{a+l}/t_b)` (the two-by-two minor and the positivity lower bound of the
  charge entries).

Owned by milestone P12.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j}

namespace GroupSeeds

variable {S : GroupStage T} {b : ℕ}

/-- The physical centre `k_a⁻¹ x_l` of site `l`. -/
def X (Sel : GroupSeeds T S b) (n : ℕ) (l : Fin (b + 1 - S.a)) : Plane :=
  (T.k n S.a)⁻¹ • Sel.sel.x n l

/-- The physical outer one-scale radius `ρ e^{v_l/γ} / (P_l k_a)` of site `l`. -/
def R (Sel : GroupSeeds T S b) (n : ℕ) (l : Fin (b + 1 - S.a)) : ℝ :=
  refRadius (T.γ n) * Real.exp (Sel.sel.v n l / T.γ n) / (Sel.sel.P n l * T.k n S.a)

end GroupSeeds

/-- Points of the exterior at native distance `≥ y` from every retained site: the old poles
(native momenta `s_l`) and the new sites (native momentum `k_b`). -/
def deepSet (S : GroupStage T) (b : ℕ) (Sel : GroupSeeds T S b) (n : ℕ) (y : ℝ) : Set Plane :=
  {x | x ∈ S.Ω n ∧ (∀ l, y ≤ S.s n l * ‖x - S.X n l‖) ∧ ∀ l, y ≤ T.k n b * ‖x - Sel.X n l‖}

/-- The output of Section 4.2 for the group `a, …, b`. -/
structure GroupFields (S : GroupStage T) (b : ℕ) (Sel : GroupSeeds T S b) : Prop where
  /-- `(retainF)` for the new fields on the exterior -/
  retainF : ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin (T.el n).M, S.a ≤ (i : ℕ) + 1 →
    (i : ℕ) + 1 ≤ b → ∀ᵐ x ∂volume, x ∈ S.Ω n →
      |elField (T.el n) i x| ≤ C * (T.el n).κ i ^ T.γ n *
        ∑ l, Real.exp (-((T.el n).κ i * ‖x - Sel.X n l‖ / 4))
  /-- (i): mass of the retained eigenfunctions deep in the exterior -/
  mass_decay : b < j → ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ y : ℝ, (T.γ n)⁻¹ ^ 2 ≤ y →
    ∀ E : Set Plane, MeasurableSet E → E ⊆ deepSet S b Sel n y →
      ∑ i ∈ Finset.univ.filter (fun i : Fin (T.el n).M => (i : ℕ) + 1 ≤ b),
          ((T.el n).κ i)⁻¹ ^ 2 * ∫ x in E, T.V n x * toL2 ((T.el n).e i) x ^ 2 ≤
        C / T.γ n * Real.exp (-(y / 4))
  /-- `(deepfar)`: the price deep in the exterior -/
  deepfar : b < j → ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ y : ℝ, (T.γ n)⁻¹ ^ 2 ≤ y →
    ∀ E : Set Plane, MeasurableSet E → E ⊆ deepSet S b Sel n y →
      ENNReal.ofReal (L j (T.γ n)).toReal * ∫⁻ x in E, ENNReal.ofReal (T.V n x) ^ (1 + T.γ n) ≤
        ENNReal.ofReal (∑ i ∈ Finset.Icc (b + 1) j, T.k n i ^ Exps.r (T.γ n) +
          C * T.k n b ^ Exps.r (T.γ n) * Real.exp (-(y / 8)))
  /-- separation of the sites from the charge matrix -/
  separation : ∀ l l' : Fin (b + 1 - S.a), l ≠ l' → ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
    2 * T.γ n * Real.log (1 / (T.k n b * (‖Sel.X n l - Sel.X n l'‖ + Sel.R n l + Sel.R n l'))) ≤
      Real.sqrt (Exps.r (T.γ n) * Real.log (T.k n (S.a + l) / T.k n b) *
        (Exps.r (T.γ n) * Real.log (T.k n (S.a + l') / T.k n b))) + ε


/-- Points of the exterior at native distance `≥ y` from every retained site: the old poles and the
retained new sites `a, …, m` (native momentum `k_m`). -/
def deepSetR (S : GroupStage T) {b : ℕ} (m : ℕ) (hm : m ≤ b) (Sel : GroupSeeds T S b) (n : ℕ)
    (y : ℝ) : Set Plane :=
  {x | x ∈ S.Ω n ∧ (∀ l, y ≤ S.s n l * ‖x - S.X n l‖) ∧
    ∀ l : Fin (m + 1 - S.a), y ≤ T.k n m * ‖x - Sel.X n (Sel.ret hm l)‖}

/-- The output of Section 4.2 for the selected group `a, …, b` with retained prefix `a, …, m`. -/
structure GroupFieldsR (S : GroupStage T) (b m : ℕ) (hm : m ≤ b) (Sel : GroupSeeds T S b) :
    Prop where
  /-- `(retainF)` for the retained new fields `a ≤ i+1 ≤ m`, summed over the retained new sites -/
  retainF : ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin (T.el n).M, S.a ≤ (i : ℕ) + 1 →
    (i : ℕ) + 1 ≤ m → ∀ᵐ x ∂volume, x ∈ S.Ω n →
      |elField (T.el n) i x| ≤ C * (T.el n).κ i ^ T.γ n *
        ∑ l : Fin (m + 1 - S.a),
          Real.exp (-((T.el n).κ i * ‖x - Sel.X n (Sel.ret hm l)‖ / 4))
  /-- (i): mass of the retained eigenfunctions (levels `≤ m`) deep in the exterior -/
  mass_decay : m < j → ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ y : ℝ, (T.γ n)⁻¹ ^ 2 ≤ y →
    ∀ E : Set Plane, MeasurableSet E → E ⊆ deepSetR S m hm Sel n y →
      ∑ i ∈ Finset.univ.filter (fun i : Fin (T.el n).M => (i : ℕ) + 1 ≤ m),
          ((T.el n).κ i)⁻¹ ^ 2 * ∫ x in E, T.V n x * toL2 ((T.el n).e i) x ^ 2 ≤
        C / T.γ n * Real.exp (-(y / 4))
  /-- `(deepfar)` with the retained end `m` -/
  deepfar : m < j → ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ y : ℝ, (T.γ n)⁻¹ ^ 2 ≤ y →
    ∀ E : Set Plane, MeasurableSet E → E ⊆ deepSetR S m hm Sel n y →
      ENNReal.ofReal (L j (T.γ n)).toReal * ∫⁻ x in E, ENNReal.ofReal (T.V n x) ^ (1 + T.γ n) ≤
        ENNReal.ofReal (∑ i ∈ Finset.Icc (m + 1) j, T.k n i ^ Exps.r (T.γ n) +
          C * T.k n m ^ Exps.r (T.γ n) * Real.exp (-(y / 8)))
  /-- separation of all selected sites (used for the shallow seeds at a positive gap) -/
  separation : ∀ l l' : Fin (b + 1 - S.a), l ≠ l' → ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
    2 * T.γ n * Real.log (1 / (T.k n b * (‖Sel.X n l - Sel.X n l'‖ + Sel.R n l + Sel.R n l'))) ≤
      Real.sqrt (Exps.r (T.γ n) * Real.log (T.k n (S.a + l) / T.k n b) *
        (Exps.r (T.γ n) * Real.log (T.k n (S.a + l') / T.k n b))) + ε

end LTFixedRank
