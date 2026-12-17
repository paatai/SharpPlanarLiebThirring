import LTFixedRank.Cut.Fields.Group.Defs
import LTFixedRank.Cut.Fields.GroupMass
import LTFixedRank.Cut.Fields.Group.Comparable
import LTFixedRank.Cut.Fields.Group.MassDecay
import LTFixedRank.Cut.Fields.Group.DeepFar
import LTFixedRank.Cut.Fields.Group.RetainF
import LTFixedRank.Cut.Fields.Group.Separation
import LTFixedRank.Cut.Fields.Group.RetainFR
import LTFixedRank.Cut.Fields.Group.PrefixDecay

/-!
# Fields of a group: `group_fields`

Paper, Section 4.2; the record `GroupFields` and the notation are in `Cut/Fields/Group/Defs.lean`.
Owned by milestone P12.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j}

/-- `(deepfar)` from the mass decay (i) and the compression (`potInt_le_of_compression`). -/
theorem group_deepfar (hj : 2 ≤ j) (S : GroupStage T) (b : ℕ) (hab : S.a ≤ b) (hbj : b ≤ j)
    (hz : b < j → T.ZeroGap b) (hmin : ∀ b', S.a ≤ b' → b' < b → ¬ T.ZeroGap b')
    (hcount : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l : Fin (b + 1 - S.a),
      1 - ε ≤ eig (bsMul (stageExterior T S n) (groupUnits T S.a n l)) ((l : ℕ) + 1))
    (Sel : GroupSeeds T S b) (hb : b < j)
    (hR : ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin (T.el n).M, S.a ≤ (i : ℕ) + 1 →
      (i : ℕ) + 1 ≤ b → ∀ᵐ x ∂volume, x ∈ S.Ω n →
        |elField (T.el n) i x| ≤ C * (T.el n).κ i ^ T.γ n *
          ∑ l, Real.exp (-((T.el n).κ i * ‖x - Sel.X n l‖ / 4))) :
    ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ y : ℝ, (T.γ n)⁻¹ ^ 2 ≤ y →
      ∀ E : Set Plane, MeasurableSet E → E ⊆ deepSet S b Sel n y →
        ENNReal.ofReal (L j (T.γ n)).toReal * ∫⁻ x in E, ENNReal.ofReal (T.V n x) ^ (1 + T.γ n) ≤
          ENNReal.ofReal (∑ i ∈ Finset.Icc (b + 1) j, T.k n i ^ Exps.r (T.γ n) +
            C * T.k n b ^ Exps.r (T.γ n) * Real.exp (-(y / 8))) := by
  exact group_deepfar_of S b hab hb (hz hb) hmin Sel hR

/-- A strict gap after `m` separates `k_{m+1} < k_m` eventually. -/
lemma OptSeq.k_succ_lt_of_strictGap {m : ℕ} (hm : 1 ≤ m) (hmj : m < j) (hs : T.StrictGap m) :
    ∀ᶠ n in (𝔘 : Filter ℕ), T.k n (m + 1) < T.k n m := by
  obtain ⟨θ, hθ1, hθ⟩ := hs
  filter_upwards [hθ] with n hn
  have hk := T.k_pos n hm hmj.le
  have hk1 := T.k_pos n (i := m + 1) (by omega) (by omega)
  by_contra hge
  push Not at hge
  have h1 : 1 ≤ T.k n (m + 1) / T.k n m := (one_le_div hk).2 hge
  have : 1 ≤ T.ratio n m := by
    unfold OptSeq.ratio
    exact Real.one_le_rpow h1 (by unfold Exps.r; linarith [T.γ_pos n])
  linarith

/-- Section 4.2 for the selected group `a, …, b` with retained prefix `a, …, m`: either `m = b`
(a zero gap at `b < j`, or the last group), or `b = j` with a strict gap after `m < j`. -/
theorem group_fieldsR (hj : 2 ≤ j) (S : GroupStage T) (b m : ℕ) (ham : S.a ≤ m) (hm : m ≤ b)
    (hbj : b ≤ j)
    (hgap : (m = b ∧ (b < j → T.ZeroGap b)) ∨ (b = j ∧ m < j ∧ T.StrictGap m))
    (hmin : ∀ b', S.a ≤ b' → b' < b → ¬ T.ZeroGap b')
    (hcount : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l : Fin (b + 1 - S.a),
      1 - ε ≤ eig (bsMul (stageExterior T S n) (groupUnits T S.a n l)) ((l : ℕ) + 1))
    (Sel : GroupSeeds T S b) : GroupFieldsR S b m hm Sel := by
  have hab : S.a ≤ b := ham.trans hm
  have hz : b < j → T.ZeroGap b := by
    rcases hgap with ⟨-, h⟩ | ⟨h, -, -⟩
    · exact h
    · intro hb; omega
  have hsep := group_separation hj S b hab hbj hz hmin hcount Sel
  have hθ : ∃ θ < 1, m < b → ∀ᶠ n in (𝔘 : Filter ℕ), T.ratio n m ≤ θ := by
    rcases hgap with ⟨hmb, -⟩ | ⟨-, -, θ, hθ1, hθ⟩
    · exact ⟨0, one_pos, fun h => absurd hmb h.ne⟩
    · exact ⟨θ, hθ1, fun _ => hθ⟩
  have hR := group_retainFR hj S b m ham hm hbj hmin hθ Sel hsep
  have hmin' : ∀ b', S.a ≤ b' → b' < m → ¬ T.ZeroGap b' := fun b' h1 h2 =>
    hmin b' h1 (lt_of_lt_of_le h2 hm)
  have hgapk : m < j → ∀ᶠ n in (𝔘 : Filter ℕ), T.k n (m + 1) < T.k n m := by
    intro hmj
    rcases hgap with ⟨hmb, hzb⟩ | ⟨-, -, hs⟩
    · subst hmb; exact T.k_succ_lt_of_zeroGap (by have := S.one_le_a; omega) hmj (hzb hmj)
    · exact T.k_succ_lt_of_strictGap (by have := S.one_le_a; omega) hmj hs
  exact ⟨hR,
    fun hmj => group_mass_decay_gen S m ham hmj (hgapk hmj) hmin'
      (fun n l => Sel.X n (Sel.ret hm l)) hR,
    fun hmj => group_deepfar_gen S m ham hmj (hgapk hmj) hmin'
      (fun n l => Sel.X n (Sel.ret hm l)) hR,
    hsep⟩

/-- Section 4.2 for the group `a, …, b` (`b < j` across a zero gap, or the last group `b = j`),
given the seeds and the free counts used to select them: the case `m = b` of `group_fieldsR`. -/
theorem group_fields (hj : 2 ≤ j) (S : GroupStage T) (b : ℕ) (hab : S.a ≤ b) (hbj : b ≤ j)
    (hz : b < j → T.ZeroGap b) (hmin : ∀ b', S.a ≤ b' → b' < b → ¬ T.ZeroGap b')
    (hcount : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l : Fin (b + 1 - S.a),
      1 - ε ≤ eig (bsMul (stageExterior T S n) (groupUnits T S.a n l)) ((l : ℕ) + 1))
    (Sel : GroupSeeds T S b) : GroupFields S b Sel := by
  have F := group_fieldsR hj S b b hab le_rfl hbj (Or.inl ⟨rfl, hz⟩) hmin hcount Sel
  have hc : ∀ l : Fin (b + 1 - S.a), Sel.ret le_rfl l = l := fun l => Fin.ext rfl
  have hset : ∀ n y, deepSet S b Sel n y ⊆ deepSetR S b le_rfl Sel n y := by
    intro n y x hx
    refine ⟨hx.1, hx.2.1, fun l => ?_⟩
    rw [hc]; exact hx.2.2 l
  refine ⟨?_, fun hb => ?_, fun hb => ?_, F.separation⟩
  · obtain ⟨C, hC⟩ := F.retainF
    refine ⟨C, hC.mono fun n hn i h1 h2 => ?_⟩
    simpa only [hc] using hn i h1 h2
  · obtain ⟨C, hC⟩ := F.mass_decay hb
    exact ⟨C, hC.mono fun n hn y hy E hE hEd => hn y hy E hE (hEd.trans (hset n y))⟩
  · obtain ⟨C, hC⟩ := F.deepfar hb
    exact ⟨C, hC.mono fun n hn y hy E hE hEd => hn y hy E hE (hEd.trans (hset n y))⟩

end LTFixedRank
