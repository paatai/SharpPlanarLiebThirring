import LTFixedRank.Shallow.FieldRep

/-!
# Data of the top node

Paper, Section 6.1, at the top of the tree. The blocks `A_{ik}(t) = √Y_i R^𝒲_{e^t} √Y_k` of the
tiny cores against `𝒲 = W + Z₀` are `ShallowCells.topBlock` (`Shallow/FieldRep`); here: the unit charge vectors
`w_i = √Y_i / ‖√Y_i‖`, the masses `μ_i = ∫ Y_i`, and the shallow window in `t`.
-/

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

namespace ShallowCells

variable (C : ShallowCells F)

/-- `√Y_i` as an element of `L²` (`0` if it is not square integrable). -/
def sqrtY (n : ℕ) (i : Fin F.q) : L2 :=
  open Classical in
  if h : MemLp (fun x => Real.sqrt (C.Y n i x)) 2 then h.toLp _ else 0

/-- A fixed unit vector of `L²`. -/
def unitL2 : L2 :=
  open Classical in
  if h : ∃ v : L2, ‖v‖ = 1 then h.choose else 0

/-- Distinct cores have distinct centres (their closed balls of radius `2 s > 0` are disjoint). -/
theorem x_ne' (n : ℕ) {i k : Fin F.q} (hik : i ≠ k) : C.x n i ≠ C.x n k := by
  intro h
  obtain ⟨ε, -, hε⟩ := C.rad_eq
  have hr : 0 ≤ 2 * C.rad n := by rw [hε n]; positivity
  refine Set.disjoint_left.1 (C.disjoint n hik) (mem_closedBall_self hr) ?_
  rw [h]; exact mem_closedBall_self hr

/-- The unit charge vector `w_i = √Y_i / ‖√Y_i‖` (a fixed unit vector if `√Y_i = 0`). -/
def topW (n : ℕ) (i : Fin F.q) : L2 :=
  open Classical in
  if C.sqrtY n i = 0 then unitL2 else ‖C.sqrtY n i‖⁻¹ • C.sqrtY n i

/-- The lower end `log(h² e^{-γ^{-1/2}}/2) + 1` of the top window in `t = log u`: one unit
inside the shallow window, so that `[lo - 1, hi + 1]` still lies in it. -/
def topLo (_C : ShallowCells F) (n : ℕ) : ℝ :=
  Real.log (F.h n ^ 2 * Real.exp (-(T.γ n ^ (-(1 / 2 : ℝ)))) / 2) + 1

/-- The upper end `log(2 h⁻¹ e^{γ^{-1/2}}) - 1` of the top window in `t = log u`. -/
def topHi (_C : ShallowCells F) (n : ℕ) : ℝ :=
  Real.log (2 * (F.h n)⁻¹ * Real.exp (T.γ n ^ (-(1 / 2 : ℝ)))) - 1

/-- The top masses `μ_i = ∫ Y_i`. -/
def topMass (n : ℕ) (i : Fin F.q) : ℝ := ∫ x, C.Y n i x

end ShallowCells

end LTFixedRank
