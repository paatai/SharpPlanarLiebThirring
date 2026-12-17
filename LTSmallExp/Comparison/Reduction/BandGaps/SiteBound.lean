import LTSmallExp.Comparison.Reduction.BandGaps.Ident

/-!
# The gaps of the band form: the form of one active site

For an active site with site vectors, `⟪√Ŷ_i h, G √Ŷ_i h⟫ ≤ 2‖h‖²` for every input `h`: write
`h = c a_i + e` with `c = ⟪h, √Ŷ_i⟫/∫ξ̂_i dμ_i` and `e ⊥ √Ŷ_i`; the cross term is `2c⟪e, a_i⟫`
(`actIn_neutral`), the active part is `c²(‖a_i‖² + (z_i − x)/2π)` (`actIn_self`), the neutral part
is at most `‖e‖²`, and `c² ≤ 4 m̂_i ‖h‖² ≤ 32πg‖h‖²` when `∫ξ̂_i dμ_i ≥ 1/2`.
-/

open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.BandGaps

open LTFixedRank (L2)

/-- **The form of one active site** on all inputs. -/
theorem site_le_two {ι : Type*} [Fintype ι] (S : BandSites ι) {κc : BandConsts} {ν β x : ℝ}
    (h : S.VecHyp κc) {i : ι} (W : BandWell S.g ν β (S.t i) S.κ (S.x i) (S.C i) (S.σ i))
    (hx : |x - Real.log (pole (S.C i + S.σ i) / S.κ)| < κc.ρ)
    (hx1 : |x - Real.log (pole (S.C i + S.σ i) / S.κ)| ≤ 1)
    (hxi : 1 / 2 ≤ S.xiMean κc x i) (hg : S.g ≤ 1 / 100)
    (hgap : ∀ e : L2, ⟪e, S.wellDir i⟫_ℝ = 0 →
      ⟪mulSqrt (S.bs (S.Y i)) e, resolventL x (mulSqrt (S.bs (S.Y i)) e)⟫_ℝ ≤ ‖e‖ ^ 2)
    (v : L2) :
    ⟪mulSqrt (S.bs (S.Y i)) v, resolventL x (mulSqrt (S.bs (S.Y i)) v)⟫_ℝ ≤ 2 * ‖v‖ ^ 2 := by
  have hg0 : 0 < S.g := W.hg
  have hπ := Real.pi_pos
  have hω2 : ‖S.wellDir i‖ ^ 2 = mass (S.bs (S.Y i)) := W.norm_wellDir_sq
  have hm : mass (S.bs (S.Y i)) ≤ 8 * Real.pi * S.g := W.massY_le
  have hμ0 : 0 < S.xiMean κc x i := by linarith
  have haω := inner_actIn_wellDir S h W hx
  obtain ⟨c, hc⟩ : ∃ c, c = ⟪v, S.wellDir i⟫_ℝ / S.xiMean κc x i := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = v - c • S.actIn κc x i := ⟨_, rfl⟩
  have heω : ⟪e, S.wellDir i⟫_ℝ = 0 := by
    rw [he, inner_sub_left, real_inner_smul_left, haω, hc, div_mul_cancel₀ _ hμ0.ne', sub_self]
  have hv : v = c • S.actIn κc x i + e := by rw [he]; abel
  have hself := actIn_self S h W hx
  have hneu := actIn_neutral S h W hx e heω
  have hgap' := hgap e heω
  have hsymm := FastRes.inner_resolvent_comm (Real.exp_pos x)
    (bddMulL2 (fun y => Real.sqrt (S.bs (S.Y i) y)) (S.actIn κc x i))
    (bddMulL2 (fun y => Real.sqrt (S.bs (S.Y i) y)) e)
  change ⟪bddMulL2 (fun y => Real.sqrt (S.bs (S.Y i) y)) v, LTFixedRank.resolvent 0 (Real.exp x)
    (bddMulL2 (fun y => Real.sqrt (S.bs (S.Y i) y)) v)⟫_ℝ ≤ 2 * ‖v‖ ^ 2
  change ⟪bddMulL2 (fun y => Real.sqrt (S.bs (S.Y i) y)) e, LTFixedRank.resolvent 0 (Real.exp x)
    (bddMulL2 (fun y => Real.sqrt (S.bs (S.Y i) y)) e)⟫_ℝ ≤ ‖e‖ ^ 2 at hgap'
  set A := bddMulL2 (fun y => Real.sqrt (S.bs (S.Y i) y)) with hA
  set R := LTFixedRank.resolvent 0 (Real.exp x) with hR
  set a := S.actIn κc x i with ha
  set z := Real.log (pole (S.C i + S.σ i) / S.κ) with hz
  have hsymm' : ⟪A a, R (A e)⟫_ℝ = ⟪A e, R (A a)⟫_ℝ := by
    rw [← hsymm]; exact real_inner_comm _ _
  have hexp : ⟪A v, R (A v)⟫_ℝ =
      c ^ 2 * ⟪A a, R (A a)⟫_ℝ + 2 * c * ⟪A e, R (A a)⟫_ℝ + ⟪A e, R (A e)⟫_ℝ := by
    rw [hv, map_add, map_smul, map_add, map_smul, inner_add_left, inner_add_right,
      inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, hsymm']
    ring
  have hnorm : ‖v‖ ^ 2 = c ^ 2 * ⟪a, a⟫_ℝ + 2 * c * ⟪e, a⟫_ℝ + ‖e‖ ^ 2 := by
    rw [hv, norm_add_sq_real, norm_smul, real_inner_smul_left, real_inner_comm a e, mul_pow,
      Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq]
    ring
  have hkey : ⟪A v, R (A v)⟫_ℝ ≤ ‖v‖ ^ 2 + c ^ 2 * ((z - x) / (2 * Real.pi)) := by
    have hP : ⟪A a, R (A a)⟫_ℝ = ⟪a, a⟫_ℝ + (z - x) / (2 * Real.pi) := by linarith
    rw [hexp, hnorm, hneu, hP]
    linarith
  have hzx : (z - x) / (2 * Real.pi) ≤ 1 / (2 * Real.pi) :=
    div_le_div_of_nonneg_right (by linarith [(abs_le.1 hx1).1]) (by positivity)
  have hcq : c ^ 2 * ((z - x) / (2 * Real.pi)) ≤ c ^ 2 / (2 * Real.pi) := by
    rw [div_eq_mul_one_div (c ^ 2)]
    exact mul_le_mul_of_nonneg_left hzx (sq_nonneg c)
  have hcμ : c ^ 2 * S.xiMean κc x i ^ 2 = ⟪v, S.wellDir i⟫_ℝ ^ 2 := by
    rw [hc]; field_simp
  have hc4 : c ^ 2 ≤ 4 * ⟪v, S.wellDir i⟫_ℝ ^ 2 := by
    have hμ2 : 1 / 4 ≤ S.xiMean κc x i ^ 2 :=
      calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
        _ ≤ S.xiMean κc x i ^ 2 := pow_le_pow_left₀ (by norm_num) hxi 2
    linarith [mul_le_mul_of_nonneg_left hμ2 (sq_nonneg c)]
  have hcs : ⟪v, S.wellDir i⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 * ‖S.wellDir i‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have hc2 : c ^ 2 / (2 * Real.pi) ≤ 16 / 100 * ‖v‖ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : ‖v‖ ^ 2 * ‖S.wellDir i‖ ^ 2 ≤ ‖v‖ ^ 2 * (8 * Real.pi * S.g) := by
      rw [hω2]; exact mul_le_mul_of_nonneg_left hm (sq_nonneg _)
    have h2 : ‖v‖ ^ 2 * (8 * Real.pi * S.g) ≤ ‖v‖ ^ 2 * (8 * Real.pi * (1 / 100)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (by positivity)) (sq_nonneg _)
    linarith
  linarith [sq_nonneg ‖v‖]

end LTSmallExp.Comparison.BandGaps
