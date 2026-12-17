import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Zorn

/-!
# Ekeland's variational principle

For a lower semicontinuous function `f` bounded below on a complete pseudometric space, an
`ε`-minimizer `x₀` and a slope `ζ > 0`, there is a point `z` with `f z ≤ f x₀`,
`dist z x₀ ≤ ε / ζ`, and `f z ≤ f y + ζ dist(y, z)` for every `y`.

Used in the variational reduction of the paper (Section 6, lines 989–998): applied to
`I = λℬ - M_n` on the potentials with the metric `𝒟`, it produces a local problem
(`LTSmallExp.LocalProblem`) close to a maximizing sequence. Plan:
`docs/blueprint/local-applications.md` §1.

Proof: the relation `a ≼ b :⟺ f a + ζ dist(a, b) ≤ f b` is a preorder. A chain is bounded below
by the limit of a sequence along which `f` tends to its infimum on the chain (comparability makes
the sequence Cauchy, and lower semicontinuity passes the inequalities to the limit). By Zorn's
lemma there is a minimal element below `x₀`; minimality is the last conclusion.
-/

open Filter Topology

namespace LTSmallExp

/-- A nonempty chain for `a ≼ b :⟺ f a + ζ dist(a, b) ≤ f b` has a lower bound. -/
private theorem ekeland_chain_bound {X : Type*} [PseudoMetricSpace X] [CompleteSpace X]
    {f : X → ℝ} (hf : LowerSemicontinuous f) (hbdd : BddBelow (Set.range f)) {ζ : ℝ}
    (hζ : 0 < ζ) {c : Set X} (hc : c.Nonempty)
    (hcomp : ∀ a ∈ c, ∀ b ∈ c, a ≠ b →
      f a + ζ * dist a b ≤ f b ∨ f b + ζ * dist b a ≤ f a) :
    ∃ z, ∀ a ∈ c, f z + ζ * dist z a ≤ f a := by
  set m := sInf (f '' c) with hm
  have hbdd' : BddBelow (f '' c) := hbdd.mono (Set.image_subset_range f c)
  have hne : (f '' c).Nonempty := hc.image f
  have hm_le : ∀ a ∈ c, m ≤ f a := fun a ha => csInf_le hbdd' (Set.mem_image_of_mem f ha)
  have hex : ∀ k : ℕ, ∃ a ∈ c, f a < m + 1 / ((k : ℝ) + 1) := fun k => by
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨a, ha, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (by linarith : m < m + _)
    exact ⟨a, ha, hlt⟩
  choose u hu hfu using hex
  have hlim : Tendsto (fun k => f (u k)) atTop (𝓝 m) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun k => hm_le _ (hu k)) (fun k => (hfu k).le)
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add m
  -- comparability turns differences of values into distances
  have hd : ∀ k l, ζ * dist (u k) (u l) ≤ (f (u k) - m) + (f (u l) - m) := by
    intro k l
    have hk := hm_le _ (hu k)
    have hl := hm_le _ (hu l)
    by_cases h : u k = u l
    · rw [h, dist_self, mul_zero]; linarith
    · rcases hcomp _ (hu k) _ (hu l) h with h1 | h1
      · linarith
      · rw [dist_comm] at h1; linarith
  have hcauchy : CauchySeq u := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 * (1 / ((N : ℝ) + 1)) / ζ)
      (fun n l N hn hl => ?_) ?_
    · have hN : ∀ k, N ≤ k → f (u k) - m < 1 / ((N : ℝ) + 1) := fun k hk => by
        have h1 := hfu k
        have h2 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
        linarith
      have h1 := hd n l
      have h2 := hN n hn
      have h3 := hN l hl
      rw [le_div_iff₀ hζ]
      linarith
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2).div_const ζ
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hfz : f z ≤ m := by
    by_contra hlt
    push Not at hlt
    have h1 : ∀ᶠ k in atTop, (m + f z) / 2 < f (u k) :=
      hz.eventually ((hf z) _ (by linarith))
    have h2 : ∀ᶠ k in atTop, f (u k) < (m + f z) / 2 :=
      hlim.eventually (gt_mem_nhds (by linarith))
    obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
    linarith
  refine ⟨z, fun a ha => ?_⟩
  have hkey : ∀ k, ζ * dist (u k) a ≤ max (f a - f (u k)) (f (u k) - m) := by
    intro k
    by_cases h : u k = a
    · rw [h, dist_self, mul_zero, sub_self]
      exact le_max_left _ _
    · rcases hcomp (u k) (hu k) a ha h with h1 | h1
      · exact le_max_of_le_left (by linarith)
      · refine le_max_of_le_right ?_
        rw [dist_comm] at h1
        linarith [hm_le a ha]
  have hl1 : Tendsto (fun k => ζ * dist (u k) a) atTop (𝓝 (ζ * dist z a)) :=
    (hz.dist tendsto_const_nhds).const_mul ζ
  have hl2 : Tendsto (fun k => max (f a - f (u k)) (f (u k) - m)) atTop
      (𝓝 (max (f a - m) (m - m))) :=
    (tendsto_const_nhds.sub hlim).max (hlim.sub tendsto_const_nhds)
  have h := le_of_tendsto_of_tendsto' hl1 hl2 hkey
  rw [sub_self, max_eq_left (sub_nonneg.2 (hm_le a ha))] at h
  linarith

-- The hypothesis `0 < ε` belongs to the interface; the proof does not need it.
set_option linter.unusedVariables false in
/-- **Ekeland's variational principle.** -/
theorem ekeland {X : Type*} [PseudoMetricSpace X] [CompleteSpace X] {f : X → ℝ}
    (hf : LowerSemicontinuous f) (hbdd : BddBelow (Set.range f)) {ε ζ : ℝ} (hε : 0 < ε)
    (hζ : 0 < ζ) {x₀ : X} (hx₀ : f x₀ ≤ (⨅ x, f x) + ε) :
    ∃ z : X, f z ≤ f x₀ ∧ dist z x₀ ≤ ε / ζ ∧ ∀ y : X, f z ≤ f y + ζ * dist y z := by
  set R : X → X → Prop := fun a b => f a + ζ * dist a b ≤ f b with hR
  have Rtrans : ∀ {a b c : X}, R a b → R b c → R a c := by
    intro a b c hab hbc
    have := mul_le_mul_of_nonneg_left (dist_triangle a b c) hζ.le
    simp only [hR] at *
    linarith
  have hchain : ∀ c : Set {y : X // R y x₀}, IsChain (fun a b => R b.1 a.1) c →
      ∃ ub : {y : X // R y x₀}, ∀ a ∈ c, R ub.1 a.1 := by
    intro c hc
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨⟨x₀, by simp [hR]⟩, fun a ha => absurd ha (Set.notMem_empty a)⟩
    · obtain ⟨z, hz⟩ := ekeland_chain_bound hf hbdd hζ (c := Subtype.val '' c) (hne.image _)
        (by
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
          have hab' : a ≠ b := fun h => hab (congrArg Subtype.val h)
          rcases hc ha hb hab' with h | h
          · exact Or.inr h
          · exact Or.inl h)
      obtain ⟨a₀, ha₀⟩ := hne
      exact ⟨⟨z, Rtrans (hz a₀.1 ⟨a₀, ha₀, rfl⟩) a₀.2⟩, fun a ha => hz a.1 ⟨a, ha, rfl⟩⟩
  obtain ⟨⟨z, hz⟩, hmax⟩ := exists_maximal_of_chains_bounded
    (r := fun a b : {y : X // R y x₀} => R b.1 a.1) hchain (fun hab hbc => Rtrans hbc hab)
  have hz' : f z + ζ * dist z x₀ ≤ f x₀ := hz
  have hd0 : 0 ≤ ζ * dist z x₀ := mul_nonneg hζ.le dist_nonneg
  refine ⟨z, by linarith, ?_, fun y => ?_⟩
  · have hinf : (⨅ x, f x) ≤ f z := ciInf_le hbdd z
    rw [le_div_iff₀ hζ]
    linarith
  · by_contra hlt
    push Not at hlt
    have hyz : R y z := hlt.le
    have hzy : f z + ζ * dist z y ≤ f y := hmax ⟨y, Rtrans hyz hz⟩ hyz
    rw [dist_comm z y] at hzy
    have h2 : 0 ≤ ζ * dist y z := mul_nonneg hζ.le dist_nonneg
    linarith

end LTSmallExp
