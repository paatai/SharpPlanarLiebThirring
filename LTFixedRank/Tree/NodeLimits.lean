import LTFixedRank.Tree.Split.Node
import LTFixedRank.Tree.PointMatrix
import LTFixedRank.Tree.Completions.Columns
import LTFixedRank.Tree.Completions.Strip
import LTFixedRank.Tree.Completions.Endpoints
import LTFixedRank.Tree.Completions.CompF
import LTFixedRank.Tree.NodeLimits.ChargeLimits
import LTFixedRank.Tree.NodeLimits.BlockPoint

/-!
# The two limits of the crossing matrices at a node (interfaces)

Paper, Section 6.2. For a node with sites enumerated increasingly by `site a`
(`a < |G|`), coupled roots `H_1 ≥ ⋯ ≥ H_{|G|}`, top `H = H_1`, bottom `K_* = H_{|G|}`, width
`L = log(H/K_*)` and separate roots `p_i ∈ (K_*, H]`:

* **large width** (`node_large_width`, `L → ∞`): the normalized logarithms
  `x_a = L⁻¹ log(H/H_{a+1})`, `l_a = L⁻¹ log(H/p_a)`, `d_ab = min(L⁻¹ log(H D_ab), 2)` have
  `𝔘`-limits satisfying the hypotheses of `pinching_ineq` (the truncation at `2` does not change
  `(t − d)₊` for `t ≤ 1`), and `Q/(rL) → Σ x − Σ l`. Consequently (`node_large_width_eq`), if
  `Q ≤ o(rL)` the sorted lists agree and `d_ab ≥ max(l_a, l_b)`.
* **bounded width** (`node_bounded_width`): in `K_*` units the limiting matrix splits into
  logarithmic point-interaction matrices over the classes of finite limiting distance, whence
  `liminf Q/r ≥ 0` by `point_matrix_ineq`; equality forces every class to be a singleton, so all
  scaled distances `K_* D_ab` diverge and the sorted separate and coupled log roots agree to `o(1)`.

Divisions by `L` are only used along `𝔘` under `L → ∞` (where `L > 0` eventually).
-/

open Filter Topology

noncomputable section

namespace LTFixedRank

namespace TreeNode

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

/-- The sites of a node, enumerated increasingly. -/
def site (N : TreeNode C) (a : Fin N.sites.card) : Fin F.q := N.sites.orderEmbOfFin rfl a

/-- `D_ab = |x_a − x_b|`, the distance of the cores of two sites. -/
def dist (N : TreeNode C) (n : ℕ) (a b : Fin N.sites.card) : ℝ :=
  ‖C.x n (N.site a) - C.x n (N.site b)‖

/-- `x_a = L⁻¹ log(H_1 / H_{a+1})`. -/
def nx (N : TreeNode C) (n : ℕ) (a : Fin N.sites.card) : ℝ :=
  Real.log (N.root n 1 / N.root n (a + 1)) / N.width n

/-- `l_a = L⁻¹ log(H_1 / p_a)`. -/
def nl (N : TreeNode C) (n : ℕ) (a : Fin N.sites.card) : ℝ :=
  Real.log (N.root n 1 / N.sep n (N.site a)) / N.width n

/-- `d_ab = min(L⁻¹ log(H_1 D_ab), 2)` for `a ≠ b`, and `d_aa = 0`. -/
def nd (N : TreeNode C) (n : ℕ) (a b : Fin N.sites.card) : ℝ :=
  if a = b then 0 else min (Real.log (N.root n 1 * N.dist n a b) / N.width n) 2

/-- The bottom root `K_* = H_{|G|}`. -/
def bottom (N : TreeNode C) (n : ℕ) : ℝ := N.root n N.sites.card

end TreeNode

open TreeNode

namespace NodeLimits

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

lemma root_chain {r : ℕ → ℝ} {s : ℕ} (h : ∀ k, 1 ≤ k → k < s → r (k + 1) ≤ r k) {k k' : ℕ}
    (hk : 1 ≤ k) (hkk : k ≤ k') (hk' : k' ≤ s) : r k' ≤ r k := by
  induction k', hkk using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (h m (by omega) (by omega)).trans (ih (by omega))

/-- Basic facts at a node, valid eventually when the width tends to infinity. -/
structure Good (N : TreeNode C) (n : ℕ) : Prop where
  L_ge : 1 ≤ N.width n
  root_pos : ∀ k, 1 ≤ k → k ≤ N.sites.card → 0 < N.root n k
  root_mem : ∀ k, 1 ≤ k → k ≤ N.sites.card → N.bottom n ≤ N.root n k ∧ N.root n k ≤ N.root n 1
  sep_pos : ∀ i ∈ N.sites, 0 < N.sep n i
  sep_mem : ∀ i ∈ N.sites, N.bottom n ≤ N.sep n i ∧ N.sep n i ≤ N.root n 1
  lo_le : N.hyp.lo n + 1 ≤ Real.log (N.bottom n)
  hi_ge : Real.log (N.root n 1) + 1 ≤ N.hyp.hi n
  width_eq : N.width n = Real.log (N.root n 1) - Real.log (N.bottom n)

lemma card_pos (N : TreeNode C) : 0 < N.sites.card := Finset.card_pos.2 N.hyp.nonempty

lemma eventually_good (N : TreeNode C) (hL : Tendsto N.width (𝔘 : Filter ℕ) atTop) :
    ∀ᶠ n in (𝔘 : Filter ℕ), Good N n := by
  have hs := card_pos N
  filter_upwards [hL.eventually_ge_atTop 1, N.hyp.root_pos, N.hyp.root_anti, N.hyp.sep_pos,
    N.sep_mem_rootInterval, N.hyp.window] with n hL1 hrp hra hsp hsm hw
  have hmem : ∀ k, 1 ≤ k → k ≤ N.sites.card → N.bottom n ≤ N.root n k ∧ N.root n k ≤ N.root n 1 :=
    fun k hk hks => ⟨root_chain hra hk hks le_rfl, root_chain hra le_rfl hk hks⟩
  have hH := hrp 1 le_rfl hs
  have hK := hrp N.sites.card hs le_rfl
  have hlog : Real.log (N.bottom n) ≤ Real.log (N.root n 1) :=
    Real.log_le_log hK (hmem 1 le_rfl hs).1
  have hb : Real.log (N.bottom n) = Real.log (N.root n N.sites.card) := rfl
  refine ⟨hL1, hrp, hmem, hsp, hsm, hw.1, by linarith [hw.2], ?_⟩
  rw [TreeNode.width, Real.log_div hH.ne' hK.ne']; rfl

section Good

variable {N : TreeNode C} {n : ℕ} (hg : Good N n) (hs : 0 < N.sites.card)
include hg hs

lemma Good.H_pos : 0 < N.root n 1 := hg.root_pos 1 le_rfl hs

lemma Good.K_pos : 0 < N.bottom n := hg.root_pos _ hs le_rfl

lemma Good.L_pos : 0 < N.width n := lt_of_lt_of_le one_pos hg.L_ge

lemma Good.root_add_one_pos (a : Fin N.sites.card) : 0 < N.root n ((a : ℕ) + 1) :=
  hg.root_pos _ (by omega) (by omega)

lemma Good.site_mem (a : Fin N.sites.card) : N.site a ∈ N.sites := by
  simp [TreeNode.site, Finset.orderEmbOfFin_mem]

lemma Good.nx_eq (a : Fin N.sites.card) :
    N.nx n a = (Real.log (N.root n 1) - Real.log (N.root n ((a : ℕ) + 1))) / N.width n := by
  rw [TreeNode.nx, Real.log_div (hg.H_pos hs).ne' (hg.root_add_one_pos hs a).ne']

lemma Good.nl_eq (a : Fin N.sites.card) :
    N.nl n a = (Real.log (N.root n 1) - Real.log (N.sep n (N.site a))) / N.width n := by
  rw [TreeNode.nl, Real.log_div (hg.H_pos hs).ne' (hg.sep_pos _ (hg.site_mem hs a)).ne']

lemma Good.nx_mem (a : Fin N.sites.card) : 0 ≤ N.nx n a ∧ N.nx n a ≤ 1 := by
  have hm := hg.root_mem ((a : ℕ) + 1) (by omega) (by omega)
  have h1 := Real.log_le_log (hg.root_add_one_pos hs a) hm.2
  have h2 := Real.log_le_log (hg.K_pos hs) hm.1
  rw [hg.nx_eq hs, div_nonneg_iff, div_le_one (hg.L_pos hs), hg.width_eq]
  exact ⟨Or.inl ⟨by linarith, (hg.L_pos hs).le.trans (by rw [hg.width_eq])⟩, by linarith⟩

lemma Good.nl_mem (a : Fin N.sites.card) : 0 ≤ N.nl n a ∧ N.nl n a ≤ 1 := by
  have hm := hg.sep_mem _ (hg.site_mem hs a)
  have hp := hg.sep_pos _ (hg.site_mem hs a)
  have h1 := Real.log_le_log hp hm.2
  have h2 := Real.log_le_log (hg.K_pos hs) hm.1
  rw [hg.nl_eq hs, div_nonneg_iff, div_le_one (hg.L_pos hs), hg.width_eq]
  exact ⟨Or.inl ⟨by linarith, (hg.L_pos hs).le.trans (by rw [hg.width_eq])⟩, by linarith⟩

lemma Good.nx_mono {a b : Fin N.sites.card} (hab : a ≤ b) (hanti : ∀ k, 1 ≤ k →
    k < N.sites.card → N.root n (k + 1) ≤ N.root n k) : N.nx n a ≤ N.nx n b := by
  rw [hg.nx_eq hs, hg.nx_eq hs]
  apply div_le_div_of_nonneg_right _ (hg.L_pos hs).le
  have := root_chain hanti (k := (a : ℕ) + 1) (k' := (b : ℕ) + 1) (by omega)
    (by have := Fin.le_iff_val_le_val.1 hab; omega) (by omega)
  linarith [Real.log_le_log (hg.root_add_one_pos hs b) this]

end Good

lemma site_injective (N : TreeNode C) : Function.Injective N.site :=
  (N.sites.orderEmbOfFin rfl).injective

lemma dist_pos (N : TreeNode C) (n : ℕ) {a b : Fin N.sites.card} (hab : a ≠ b) :
    0 < N.dist n a b := by
  have hs : ∀ c, N.site c ∈ N.sites := fun c => by simp [TreeNode.site, Finset.orderEmbOfFin_mem]
  exact norm_pos_iff.2 (sub_ne_zero.2 (N.hyp.pos_ne n _ (hs a) _ (hs b)
    ((site_injective N).ne hab)))

lemma dist_comm (N : TreeNode C) (n : ℕ) (a b : Fin N.sites.card) : N.dist n a b = N.dist n b a := by
  simp [TreeNode.dist, norm_sub_rev]

lemma nd_comm (N : TreeNode C) (n : ℕ) (a b : Fin N.sites.card) : N.nd n a b = N.nd n b a := by
  unfold TreeNode.nd
  by_cases h : a = b
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h), dist_comm]

lemma besselK0_ge_log {z : ℝ} (hz : 0 < z) : Real.log z⁻¹ - 2 ≤ besselK0 z := by
  have := abs_besselK0_sub_logPlus_le hz
  rw [abs_le] at this
  linarith [le_max_right 0 (Real.log z⁻¹)]

/-- Lower bound for the normalized distances, from `W_* ≤ (1 + o(1)) L`. -/
lemma nd_lower (N : TreeNode C) (hL : Tendsto N.width (𝔘 : Filter ℕ) atTop) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ a b, -ε ≤ N.nd n a b := by
  intro ε hε
  have hs := card_pos N
  filter_upwards [eventually_good N hL, N.wstar_le (ε / 2) (by positivity),
    hL.eventually_ge_atTop (2 * (ε / 2 + 2) / ε)] with n hg hw hLM
  intro a b
  unfold TreeNode.nd
  split_ifs with hab
  · linarith
  apply le_min _ (by linarith)
  have hD := dist_pos N n hab
  have hK := hg.K_pos hs
  have hH := hg.H_pos hs
  have hLp := hg.L_pos hs
  have hsa : ∀ c, N.site c ∈ N.sites := fun c => hg.site_mem hs c
  have hw' := hw _ (hsa a) _ (hsa b) ((site_injective N).ne hab)
  have hge := besselK0_ge_log (mul_pos hK hD)
  have hdist : C.dist n (N.site a) (N.site b) = N.dist n a b := rfl
  rw [hdist] at hw'
  rw [Real.log_inv, Real.log_mul hK.ne' hD.ne'] at hge
  rw [Real.log_mul hH.ne' hD.ne', le_div_iff₀ hLp]
  have hW := hg.width_eq
  have hb : N.bottom n = N.root n N.sites.card := rfl
  rw [← hb] at hw'
  have h1 : (ε / 2 + 2) ≤ ε / 2 * N.width n := by
    rw [div_le_iff₀ hε] at hLM; nlinarith
  nlinarith

lemma min_two_ultra {A B D L δ : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ) (h : A ≤ L * δ + max B D) :
    min (A / L) 2 ≤ max (min (B / L) 2) (min (D / L) 2) + δ := by
  have key : ∀ y, A ≤ L * δ + y → min (A / L) 2 ≤ min (y / L) 2 + δ := fun y hy => by
    have : A / L ≤ y / L + δ := by
      rw [div_le_iff₀ hL, add_mul, div_mul_cancel₀ _ hL.ne']; linarith
    rcases le_total (y / L) 2 with h1 | h1
    · rw [min_eq_left h1]; exact (min_le_left _ _).trans this
    · rw [min_eq_right h1]; linarith [min_le_right (A / L) 2]
  rcases le_total B D with hBD | hBD
  · rw [max_eq_right hBD] at h
    exact (key D h).trans (by linarith [le_max_right (min (B / L) 2) (min (D / L) 2)])
  · rw [max_eq_left hBD] at h
    exact (key B h).trans (by linarith [le_max_left (min (B / L) 2) (min (D / L) 2)])

lemma nd_le_two (N : TreeNode C) (n : ℕ) (a b : Fin N.sites.card) : N.nd n a b ≤ 2 := by
  unfold TreeNode.nd; split_ifs; · norm_num
  · exact min_le_right _ _

/-! ### The limits `l`, `x`, `d` -/

/-- `l_a`. -/
def limL (N : TreeNode C) (a : Fin N.sites.card) : ℝ := ulim fun n => N.nl n a
/-- `x_a`. -/
def limX (N : TreeNode C) (a : Fin N.sites.card) : ℝ := ulim fun n => N.nx n a
/-- `d_ab`. -/
def limD (N : TreeNode C) (a b : Fin N.sites.card) : ℝ := ulim fun n => N.nd n a b

variable (N : TreeNode C) (hL : Tendsto N.width (𝔘 : Filter ℕ) atTop)
include hL

lemma tendsto_limL (a : Fin N.sites.card) :
    Tendsto (fun n => N.nl n a) (𝔘 : Filter ℕ) (𝓝 (limL N a)) :=
  IsBdd.tendsto_ulim ⟨1, (eventually_good N hL).mono fun n hg => by
    have := hg.nl_mem (card_pos N) a; rw [abs_le]; constructor <;> linarith⟩

lemma tendsto_limX (a : Fin N.sites.card) :
    Tendsto (fun n => N.nx n a) (𝔘 : Filter ℕ) (𝓝 (limX N a)) :=
  IsBdd.tendsto_ulim ⟨1, (eventually_good N hL).mono fun n hg => by
    have := hg.nx_mem (card_pos N) a; rw [abs_le]; constructor <;> linarith⟩

lemma tendsto_limD (a b : Fin N.sites.card) :
    Tendsto (fun n => N.nd n a b) (𝔘 : Filter ℕ) (𝓝 (limD N a b)) :=
  IsBdd.tendsto_ulim ⟨2, (nd_lower N hL 1 one_pos).mono fun n hn => by
    have := hn a b; have := nd_le_two N n a b; rw [abs_le]; constructor <;> linarith⟩

lemma limL_mem (a : Fin N.sites.card) : 0 ≤ limL N a ∧ limL N a ≤ 1 :=
  ⟨ge_of_tendsto (tendsto_limL N hL a) ((eventually_good N hL).mono fun n hg =>
      (hg.nl_mem (card_pos N) a).1),
    le_of_tendsto (tendsto_limL N hL a) ((eventually_good N hL).mono fun n hg =>
      (hg.nl_mem (card_pos N) a).2)⟩

lemma limX_mem (a : Fin N.sites.card) : 0 ≤ limX N a ∧ limX N a ≤ 1 :=
  ⟨ge_of_tendsto (tendsto_limX N hL a) ((eventually_good N hL).mono fun n hg =>
      (hg.nx_mem (card_pos N) a).1),
    le_of_tendsto (tendsto_limX N hL a) ((eventually_good N hL).mono fun n hg =>
      (hg.nx_mem (card_pos N) a).2)⟩

lemma limX_mono : Monotone (limX N) := fun a b hab =>
  le_of_tendsto_of_tendsto (tendsto_limX N hL a) (tendsto_limX N hL b)
    ((eventually_good N hL).and N.hyp.root_anti |>.mono fun n h =>
      h.1.nx_mono (card_pos N) hab h.2)

lemma limD_nonneg (a b : Fin N.sites.card) : 0 ≤ limD N a b := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have := ge_of_tendsto (tendsto_limD N hL a b) ((nd_lower N hL ε hε).mono fun n hn => hn a b)
  linarith

lemma limD_self (a : Fin N.sites.card) : limD N a a = 0 :=
  tendsto_nhds_unique (tendsto_limD N hL a a) (by simp [TreeNode.nd])

lemma limD_comm (a b : Fin N.sites.card) : limD N a b = limD N b a :=
  tendsto_nhds_unique (tendsto_limD N hL a b) (by simpa only [nd_comm] using tendsto_limD N hL b a)

lemma nd_ultra {n : ℕ} (hg : Good N n) {a b c : Fin N.sites.card} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) : N.nd n a c ≤ max (N.nd n a b) (N.nd n b c) + Real.log 2 / N.width n := by
  have hs := card_pos N
  have hH := hg.H_pos hs
  have hLp := hg.L_pos hs
  have h1 := dist_pos N n hab
  have h2 := dist_pos N n hbc
  have h3 := dist_pos N n hac
  have htri : N.dist n a c ≤ 2 * max (N.dist n a b) (N.dist n b c) := by
    have : N.dist n a c ≤ N.dist n a b + N.dist n b c := by
      simp only [TreeNode.dist]
      calc ‖C.x n (N.site a) - C.x n (N.site c)‖
          = ‖(C.x n (N.site a) - C.x n (N.site b)) + (C.x n (N.site b) - C.x n (N.site c))‖ := by
            congr 1; abel
        _ ≤ _ := norm_add_le _ _
    linarith [le_max_left (N.dist n a b) (N.dist n b c), le_max_right (N.dist n a b) (N.dist n b c)]
  have hlog : Real.log (N.root n 1 * N.dist n a c) ≤
      N.width n * (Real.log 2 / N.width n) + max (Real.log (N.root n 1 * N.dist n a b))
        (Real.log (N.root n 1 * N.dist n b c)) := by
    rw [show N.width n * (Real.log 2 / N.width n) = Real.log 2 by field_simp]
    rcases le_total (N.dist n a b) (N.dist n b c) with h | h
    · rw [max_eq_right h] at htri
      have : Real.log (N.root n 1 * N.dist n a c) ≤ Real.log (2 * (N.root n 1 * N.dist n b c)) :=
        Real.log_le_log (mul_pos hH h3) (by nlinarith)
      rw [Real.log_mul (by norm_num) (mul_pos hH h2).ne'] at this
      linarith [le_max_right (Real.log (N.root n 1 * N.dist n a b)) (Real.log (N.root n 1 * N.dist n b c))]
    · rw [max_eq_left h] at htri
      have : Real.log (N.root n 1 * N.dist n a c) ≤ Real.log (2 * (N.root n 1 * N.dist n a b)) :=
        Real.log_le_log (mul_pos hH h3) (by nlinarith)
      rw [Real.log_mul (by norm_num) (mul_pos hH h1).ne'] at this
      linarith [le_max_left (Real.log (N.root n 1 * N.dist n a b)) (Real.log (N.root n 1 * N.dist n b c))]
  unfold TreeNode.nd
  rw [if_neg hac, if_neg hab, if_neg hbc]
  exact min_two_ultra hLp (div_nonneg (Real.log_nonneg (by norm_num)) hLp.le) hlog

lemma limD_ultra (a b c : Fin N.sites.card) : limD N a c ≤ max (limD N a b) (limD N b c) := by
  by_cases hac : a = c
  · subst hac; rw [limD_self N hL]; exact le_max_of_le_left (limD_nonneg N hL _ _)
  by_cases hab : a = b
  · subst hab; rw [limD_self N hL]; exact le_max_right _ _
  by_cases hbc : b = c
  · subst hbc; rw [limD_self N hL]; exact le_max_left _ _
  have hδ : Tendsto (fun n => Real.log 2 / N.width n) (𝔘 : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hL
  have hR := ((tendsto_limD N hL a b).max (tendsto_limD N hL b c)).add hδ
  rw [add_zero] at hR
  exact le_of_tendsto_of_tendsto (tendsto_limD N hL a c) hR
    ((eventually_good N hL).mono fun n hg => nd_ultra N hL hg hab hbc hac)

/-! ### The normalized charge matrix -/

/-- `t = log H − τ L`. -/
def tpar (n : ℕ) (τ : ℝ) : ℝ := Real.log (N.root n 1) - τ * N.width n

omit hL in
lemma Good.tpar_mem {n : ℕ} (hg : Good N n) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    Real.log (N.bottom n) ≤ tpar N n τ ∧ tpar N n τ ≤ Real.log (N.root n 1) := by
  have hLp := hg.L_pos (card_pos N)
  have hW := hg.width_eq
  constructor <;> simp only [tpar] <;> nlinarith [hτ.1, hτ.2]

omit hL in
lemma Good.mem_window {n : ℕ} (hg : Good N n) {u : ℝ}
    (hu : Real.log (N.bottom n) ≤ u ∧ u ≤ Real.log (N.root n 1)) :
    u ∈ Set.Icc (N.hyp.lo n) (N.hyp.hi n) :=
  ⟨by linarith [hg.lo_le, hu.1], by linarith [hg.hi_ge, hu.2]⟩

/-- Diagonal entries: `−f_a(t)/L = τ − l_a + o(1)`. -/
lemma diag_close : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1,
    ∀ a : Fin N.sites.card,
      |-N.compF n (N.site a) (tpar N n τ) / N.width n - (τ - N.nl n a)| ≤ ε := by
  intro ε hε
  set ε' := min ε (1 / 2)
  have hε' : 0 < ε' := by positivity
  have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨K, hK⟩ := N.compF_deriv N.sites subset_rfl
  have hs := card_pos N
  filter_upwards [eventually_good N hL, hK ε' hε', N.compF_sep] with n hg hd hsep
  intro τ hτ a
  have hi : N.site a ∈ N.sites := hg.site_mem hs a
  set f := N.compF n (N.site a)
  set I := Set.Icc (Real.log (N.bottom n)) (Real.log (N.root n 1))
  have hder : ∀ u ∈ I, |deriv f u - 1| ≤ ε' := fun u hu =>
    (hd u (hg.mem_window N hu) _ hi).1
  have hdf : ∀ u ∈ I, DifferentiableAt ℝ f u := fun u hu => by
    apply differentiableAt_of_deriv_ne_zero
    intro h; have := hder u hu; rw [h] at this; norm_num at this; linarith
  have hdiff : ∀ u ∈ I, DifferentiableAt ℝ (fun u => f u - u) u := fun u hu =>
    (hdf u hu).sub differentiableAt_id
  have hbound : ∀ u ∈ I, ‖deriv (fun u => f u - u) u‖ ≤ ε' := fun u hu => by
    rw [((hdf u hu).hasDerivAt.fun_sub (hasDerivAt_id' u)).deriv, Real.norm_eq_abs]
    exact hder u hu
  have hp := hg.sep_mem _ hi
  have hpp := hg.sep_pos _ hi
  have hpI : Real.log (N.sep n (N.site a)) ∈ I :=
    ⟨Real.log_le_log (hg.K_pos hs) hp.1, Real.log_le_log hpp hp.2⟩
  have htI : tpar N n τ ∈ I := hg.tpar_mem N hτ
  have hmvt := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le hdiff hbound hpI htI
  have hf0 : f (Real.log (N.sep n (N.site a))) = 0 := hsep _ hi
  simp only [hf0, Real.norm_eq_abs] at hmvt
  have hLp := hg.L_pos hs
  have hW := hg.width_eq
  have hdist : |tpar N n τ - Real.log (N.sep n (N.site a))| ≤ N.width n := by
    rw [abs_le]; constructor <;> linarith [htI.1, htI.2, hpI.1, hpI.2]
  have hnl := hg.nl_eq hs a
  have key : -f (tpar N n τ) / N.width n - (τ - N.nl n a) =
      -(f (tpar N n τ) - tpar N n τ - (0 - Real.log (N.sep n (N.site a)))) / N.width n := by
    rw [hnl]; simp only [tpar]; field_simp; ring
  rw [key, abs_div, abs_neg, abs_of_pos hLp, div_le_iff₀ hLp]
  calc _ ≤ ε' * |tpar N n τ - Real.log (N.sep n (N.site a))| := hmvt
    _ ≤ ε' * N.width n := mul_le_mul_of_nonneg_left hdist hε'.le
    _ ≤ ε * N.width n := mul_le_mul_of_nonneg_right (min_le_left _ _) hLp.le

omit hL in
lemma max_sub_min_two {τ d : ℝ} (hτ : τ ≤ 1) : max (τ - min d 2) 0 = max (τ - d) 0 := by
  rcases le_total d 2 with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, max_eq_right (by linarith), max_eq_right (by linarith)]

/-- `K(e^t D_ab)/L = (τ − d_ab)₊ + O(1/L)`. -/
lemma besselK0_tpar {n : ℕ} (hg : Good N n) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    {a b : Fin N.sites.card} (hab : a ≠ b) :
    |besselK0 (Real.exp (tpar N n τ) * N.dist n a b) -
      N.width n * max (τ - N.nd n a b) 0| ≤ 2 := by
  have hs := card_pos N
  have hD := dist_pos N n hab
  have hH := hg.H_pos hs
  have hLp := hg.L_pos hs
  have hz : 0 < Real.exp (tpar N n τ) * N.dist n a b := mul_pos (Real.exp_pos _) hD
  have h := abs_besselK0_sub_logPlus_le hz
  have hlog : Real.log (Real.exp (tpar N n τ) * N.dist n a b)⁻¹ =
      N.width n * (τ - Real.log (N.root n 1 * N.dist n a b) / N.width n) := by
    rw [Real.log_inv, Real.log_mul (Real.exp_pos _).ne' hD.ne', Real.log_exp,
      Real.log_mul hH.ne' hD.ne']
    simp only [tpar]; field_simp; ring
  have hmax : max 0 (Real.log (Real.exp (tpar N n τ) * N.dist n a b)⁻¹) =
      N.width n * max (τ - N.nd n a b) 0 := by
    rw [hlog, TreeNode.nd, if_neg hab, max_sub_min_two hτ.2, max_comm,
      mul_max_of_nonneg _ _ hLp.le, mul_zero]
  rwa [hmax] at h

/-- Off-diagonal entries: `c_ab(t)/L = (τ − d_ab)₊ + o(1)`. -/
lemma offdiag_close : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1,
    ∀ a b : Fin N.sites.card, a ≠ b →
      |N.compC n (N.site a) (N.site b) (tpar N n τ) / N.width n - max (τ - N.nd n a b) 0| ≤ ε := by
  intro ε hε
  have hs := card_pos N
  filter_upwards [eventually_good N hL, N.compC_close (ε / 8) (by positivity),
    nd_lower N hL 1 one_pos, hL.eventually_ge_atTop (4 / ε)] with n hg hc hnd hLM
  intro τ hτ a b hab
  have hLp := hg.L_pos hs
  have hia := hg.site_mem hs a
  have hib := hg.site_mem hs b
  have hc' := hc (tpar N n τ) (hg.mem_window N (hg.tpar_mem N hτ)) _ hia _ hib
    ((site_injective N).ne hab)
  have hdist : C.dist n (N.site a) (N.site b) = N.dist n a b := rfl
  rw [hdist] at hc'
  have hK := besselK0_tpar N hL hg hτ hab
  set K := besselK0 (Real.exp (tpar N n τ) * N.dist n a b)
  set M := max (τ - N.nd n a b) 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM2 : M ≤ 2 := max_le (by linarith [hnd a b, hτ.2]) (by norm_num)
  have hKle : K ≤ 4 * N.width n := by
    rw [abs_le] at hK; nlinarith [hg.L_ge]
  have h4 : 4 ≤ ε * N.width n := by rw [div_le_iff₀ hε] at hLM; linarith
  rw [div_sub' hLp.ne', abs_div, abs_of_pos hLp, div_le_iff₀ hLp]
  calc |N.compC n (N.site a) (N.site b) (tpar N n τ) - N.width n * M|
      ≤ |N.compC n (N.site a) (N.site b) (tpar N n τ) - K| + |K - N.width n * M| := by
        have := abs_sub_le (N.compC n (N.site a) (N.site b) (tpar N n τ)) K (N.width n * M)
        linarith
    _ ≤ ε / 8 * K + 2 := add_le_add hc' hK
    _ ≤ ε * N.width n := by nlinarith

omit hL in
/-- The column weight is at most `|G| (2L + 1)` on the root interval. -/
lemma colWeight_le {n : ℕ} (hg : Good N n)
    (hw : ∀ i ∈ N.sites, ∀ k ∈ N.sites, i ≠ k →
      besselK0 (N.root n N.sites.card * C.dist n i k) ≤ (1 + 1) * N.width n + 1)
    {t : ℝ} (ht : Real.log (N.bottom n) ≤ t) {i : Fin F.q} (hi : i ∈ N.sites) :
    C.colWeight n N.sites i t ≤ N.sites.card * (2 * N.width n + 1) := by
  have hs := card_pos N
  have hK := hg.K_pos hs
  have het : N.bottom n ≤ Real.exp t := by
    rw [← Real.exp_log hK]; exact Real.exp_le_exp.2 ht
  unfold ShallowCells.colWeight
  calc ∑ k ∈ N.sites.erase i, besselK0 (Real.exp t * C.dist n i k)
      ≤ ∑ k ∈ N.sites.erase i, (2 * N.width n + 1) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' := Finset.mem_erase.1 hk
        have hD : 0 < C.dist n i k :=
          norm_pos_iff.2 (sub_ne_zero.2 (N.hyp.pos_ne n i hi k hk'.2 (Ne.symm hk'.1)))
        have h1 := hw i hi k hk'.2 (Ne.symm hk'.1)
        have h2 : besselK0 (Real.exp t * C.dist n i k) ≤ besselK0 (N.bottom n * C.dist n i k) :=
          besselK0_antitoneOn (mul_pos hK hD) (mul_pos (Real.exp_pos t) hD)
            (mul_le_mul_of_nonneg_right het hD.le)
        have hb : N.bottom n = N.root n N.sites.card := rfl
        rw [hb] at h2; linarith
    _ ≤ N.sites.card * (2 * N.width n + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have := Finset.card_erase_le (s := N.sites) (a := i)
        have h0 : 0 ≤ 2 * N.width n + 1 := by linarith [hg.L_pos hs]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) h0

/-- `γ L → 0`. -/
lemma gamma_width : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n * N.width n ≤ ε := by
  intro ε hε
  have hsw := (isO1_iff.1 N.hyp.small_window) ε hε
  filter_upwards [eventually_good N hL, hsw] with n hg hn
  have hs := card_pos N
  have hW := hg.width_eq
  have hlog : Real.log (N.bottom n) ≤ Real.log (N.root n 1) :=
    Real.log_le_log (hg.K_pos hs) (hg.root_mem 1 le_rfl hs).1
  have hLle : N.width n ≤ |N.hyp.lo n| + |N.hyp.hi n| := by
    have := hg.lo_le; have := hg.hi_ge
    linarith [neg_abs_le (N.hyp.lo n), le_abs_self (N.hyp.hi n)]
  have hγ := T.γ_pos n
  rw [abs_lt] at hn
  have : T.γ n * N.width n ≤ T.γ n * (|N.hyp.lo n| + |N.hyp.hi n|) :=
    mul_le_mul_of_nonneg_left hLle hγ.le
  linarith [hn.2]

/-- The completion error is `o(L)`. -/
lemma E_small : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1,
    ∀ a b : Fin N.sites.card,
      |N.compE n N.sites (N.site a) (N.site b) (tpar N n τ)| / N.width n ≤ ε := by
  intro ε hε
  have hs := card_pos N
  obtain ⟨K, hK⟩ := N.compE_col N.sites subset_rfl
  set s := (N.sites.card : ℝ)
  have hs0 : 0 < s := Nat.cast_pos.2 hs
  set δ := ε / (9 * s ^ 2 * (|K| + 1))
  filter_upwards [eventually_good N hL, hK, N.wstar_le 1 one_pos, gamma_width N hL δ (by positivity)]
    with n hg hE hw hγL
  intro τ hτ a b
  have hLp := hg.L_pos hs
  have htm := hg.tpar_mem N hτ
  have hia := hg.site_mem hs a
  have hib := hg.site_mem hs b
  have hWa := colWeight_le N hg hw htm.1 hia
  have hWb := colWeight_le N hg hw htm.1 hib
  have hE' := hE (tpar N n τ) (hg.mem_window N htm) _ hia _ hib
  have hγ := T.γ_pos n
  have hWa0 : 0 ≤ C.colWeight n N.sites (N.site a) (tpar N n τ) :=
    Finset.sum_nonneg fun k _ => (besselK0_pos (mul_pos (Real.exp_pos _) (norm_pos_iff.2
      (sub_ne_zero.2 (N.hyp.pos_ne n _ hia k (Finset.mem_erase.1 ‹_›).2
        (Ne.symm (Finset.mem_erase.1 ‹_›).1)))))).le
  have hWb0 : 0 ≤ C.colWeight n N.sites (N.site b) (tpar N n τ) :=
    Finset.sum_nonneg fun k _ => (besselK0_pos (mul_pos (Real.exp_pos _) (norm_pos_iff.2
      (sub_ne_zero.2 (N.hyp.pos_ne n _ hib k (Finset.mem_erase.1 ‹_›).2
        (Ne.symm (Finset.mem_erase.1 ‹_›).1)))))).le
  have hL1 := hg.L_ge
  have hsq : (2 * N.width n + 1) ^ 2 ≤ 9 * N.width n ^ 2 := by nlinarith
  rw [div_le_iff₀ hLp]
  have h1 : |N.compE n N.sites (N.site a) (N.site b) (tpar N n τ)| ≤
      |K| * T.γ n * (s * (2 * N.width n + 1)) * (s * (2 * N.width n + 1)) := by
    refine hE'.trans ?_
    have := le_abs_self K
    gcongr
  have h2 : |K| * T.γ n * (s * (2 * N.width n + 1)) * (s * (2 * N.width n + 1)) ≤
      (|K| + 1) * 9 * s ^ 2 * (T.γ n * N.width n) * N.width n := by
    have hX : (s * (2 * N.width n + 1)) * (s * (2 * N.width n + 1)) ≤
        s ^ 2 * (9 * N.width n ^ 2) := by nlinarith
    calc |K| * T.γ n * (s * (2 * N.width n + 1)) * (s * (2 * N.width n + 1))
        = (|K| * T.γ n) * ((s * (2 * N.width n + 1)) * (s * (2 * N.width n + 1))) := by ring
      _ ≤ (|K| * T.γ n) * (s ^ 2 * (9 * N.width n ^ 2)) :=
          mul_le_mul_of_nonneg_left hX (by positivity)
      _ ≤ ((|K| + 1) * T.γ n) * (s ^ 2 * (9 * N.width n ^ 2)) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by ring
  have h3 : (|K| + 1) * 9 * s ^ 2 * (T.γ n * N.width n) ≤ ε := by
    have : (|K| + 1) * 9 * s ^ 2 * δ = ε := by
      simp only [δ]; field_simp
    rw [← this]
    exact mul_le_mul_of_nonneg_left hγL (by positivity)
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ ε * N.width n := mul_le_mul_of_nonneg_right h3 hLp.le

/-! ### Matrices -/

omit hL in
/-- The increasing enumeration of the sites as an equivalence. -/
def siteEquiv : Fin N.sites.card ≃ N.sites := (N.sites.orderIsoOfFin rfl).toEquiv

omit hL in
lemma siteEquiv_coe (a : Fin N.sites.card) : (siteEquiv N a : Fin F.q) = N.site a := by
  simp [siteEquiv, TreeNode.site, Finset.coe_orderIsoOfFin_apply]

omit hL in
/-- The normalized charge matrix `L⁻¹ M(log H − τ L)` in the increasing enumeration. -/
def normMat (n : ℕ) (τ : ℝ) : Matrix (Fin N.sites.card) (Fin N.sites.card) ℝ :=
  (N.width n)⁻¹ • (N.chargeMat n N.sites (tpar N n τ)).submatrix (siteEquiv N) (siteEquiv N)

omit hL in
lemma normMat_apply (n : ℕ) (τ : ℝ) (a b : Fin N.sites.card) :
    normMat N n τ a b = (N.width n)⁻¹ *
      ((if a = b then -N.compF n (N.site a) (tpar N n τ)
        else N.compC n (N.site a) (N.site b) (tpar N n τ)) +
        N.compE n N.sites (N.site a) (N.site b) (tpar N n τ)) := by
  simp only [normMat, Matrix.smul_apply, Matrix.submatrix_apply, TreeNode.chargeMat,
    Matrix.of_apply, smul_eq_mul, siteEquiv_coe, (siteEquiv N).injective.eq_iff]

omit hL in
/-- `τ + C(τ)`. -/
def shiftMat (l : Fin N.sites.card → ℝ) (d : Fin N.sites.card → Fin N.sites.card → ℝ) (τ : ℝ) :
    Matrix (Fin N.sites.card) (Fin N.sites.card) ℝ :=
  pinchMatrix l d τ + τ • (1 : Matrix (Fin N.sites.card) (Fin N.sites.card) ℝ)

omit hL in
lemma shift_apply (l : Fin N.sites.card → ℝ) (d : Fin N.sites.card → Fin N.sites.card → ℝ)
    (τ : ℝ) (a b : Fin N.sites.card) :
    shiftMat N l d τ a b =
      if a = b then τ - l a else max (τ - d a b) 0 := by
  by_cases h : a = b
  · subst h; simp [shiftMat, pinchMatrix]; ring
  · simp [shiftMat, pinchMatrix, h]

/-- The normalized charge matrix is uniformly close to `τ + C^n(τ)`. -/
lemma normMat_close : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1,
    ∀ a b : Fin N.sites.card,
      |normMat N n τ a b - shiftMat N (N.nl n) (N.nd n) τ a b| ≤ ε := by
  intro ε hε
  filter_upwards [eventually_good N hL, diag_close N hL (ε / 2) (by positivity),
    offdiag_close N hL (ε / 2) (by positivity), E_small N hL (ε / 2) (by positivity)]
    with n hg hd ho hE
  intro τ hτ a b
  have hLp := hg.L_pos (card_pos N)
  rw [normMat_apply, shift_apply]
  have hE' := hE τ hτ a b
  by_cases h : a = b
  · subst h
    simp only [if_true]
    have := hd τ hτ a
    have e : (N.width n)⁻¹ * (-N.compF n (N.site a) (tpar N n τ) +
        N.compE n N.sites (N.site a) (N.site a) (tpar N n τ)) - (τ - N.nl n a) =
        (-N.compF n (N.site a) (tpar N n τ) / N.width n - (τ - N.nl n a)) +
          N.compE n N.sites (N.site a) (N.site a) (tpar N n τ) / N.width n := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos hLp]
    linarith
  · simp only [if_neg h]
    have := ho τ hτ a b h
    have e : (N.width n)⁻¹ * (N.compC n (N.site a) (N.site b) (tpar N n τ) +
        N.compE n N.sites (N.site a) (N.site b) (tpar N n τ)) - max (τ - N.nd n a b) 0 =
        (N.compC n (N.site a) (N.site b) (tpar N n τ) / N.width n - max (τ - N.nd n a b) 0) +
          N.compE n N.sites (N.site a) (N.site b) (tpar N n τ) / N.width n := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos hLp]
    linarith

omit hL in
lemma shift_lipschitz (l l' : Fin N.sites.card → ℝ) (d d' : Fin N.sites.card → Fin N.sites.card → ℝ)
    (τ τ' : ℝ) (a b : Fin N.sites.card) :
    |shiftMat N l d τ a b - shiftMat N l' d' τ' a b| ≤
      |τ - τ'| + |l a - l' a| + |d a b - d' a b| := by
  rw [shift_apply, shift_apply]
  by_cases h : a = b
  · simp only [if_pos h]
    have : τ - l a - (τ' - l' a) = (τ - τ') - (l a - l' a) := by ring
    rw [this]
    linarith [abs_sub (τ - τ') (l a - l' a), abs_nonneg (d a b - d' a b)]
  · simp only [if_neg h]
    have h1 := abs_max_sub_max_le_max (τ - d a b) 0 (τ' - d' a b) 0
    have h2 : |τ - d a b - (τ' - d' a b)| ≤ |τ - τ'| + |d a b - d' a b| := by
      have : τ - d a b - (τ' - d' a b) = (τ - τ') - (d a b - d' a b) := by ring
      rw [this]; exact abs_sub _ _
    have h3 : max |τ - d a b - (τ' - d' a b)| |(0 : ℝ) - 0| = |τ - d a b - (τ' - d' a b)| := by
      simp
    rw [h3] at h1
    linarith [abs_nonneg (l a - l' a)]

omit hL in
lemma Good.tpar_nx {n : ℕ} (hg : Good N n) (a : Fin N.sites.card) :
    tpar N n (N.nx n a) = Real.log (N.root n ((a : ℕ) + 1)) := by
  have hLp := hg.L_pos (card_pos N)
  simp only [tpar, hg.nx_eq (card_pos N) a]
  field_simp; ring

/-- **Crossings in the limit**: `λ_a(τ + C(τ)) = 0` at `τ = x_a`. -/
lemma crossing (a : Fin N.sites.card) :
    eigDesc (shiftMat N (limL N) (limD N) (limX N a)) a = 0 := by
  have hs := card_pos N
  set A := shiftMat N (limL N) (limD N) (limX N a)
  have hA : A.IsHermitian :=
    isHermitian_add_smul_one (Pinching.pinchMatrix_isHermitian (limD_comm N hL) _) _
  set S : ℝ := (N.sites.card : ℝ)
  have hS : 0 < S := Nat.cast_pos.2 hs
  set B : ℝ := (2 * (a : ℝ) + 1) * S ^ 2
  have hB : 0 < B := by positivity
  refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  set δ := ε / (4 * B)
  have hδ : 0 < δ := by positivity
  have hx := (tendsto_limX N hL a).eventually (Metric.closedBall_mem_nhds _ hδ)
  have hl : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ b, N.nl n b ∈ Metric.closedBall (limL N b) δ :=
    Filter.eventually_all.2 fun b => (tendsto_limL N hL b).eventually (Metric.closedBall_mem_nhds _ hδ)
  have hd : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ b c, N.nd n b c ∈ Metric.closedBall (limD N b c) δ :=
    Filter.eventually_all.2 fun b => Filter.eventually_all.2 fun c =>
      (tendsto_limD N hL b c).eventually (Metric.closedBall_mem_nhds _ hδ)
  obtain ⟨n, ⟨⟨⟨⟨⟨⟨hg, hc⟩, hxn⟩, hln⟩, hdn⟩, hsym⟩, hroot⟩⟩ := ((eventually_good N hL).and
    (normMat_close N hL δ hδ) |>.and hx |>.and hl |>.and hd |>.and N.chargeMat_isHermitian
    |>.and N.chargeMat_eigDesc_root).exists
  have hLp := hg.L_pos hs
  set M := normMat N n (N.nx n a)
  -- `M` has its `a`-th eigenvalue at `0`
  have hroot' : N.root n ((a : ℕ) + 1) = N.root n (↑a + 1) := rfl
  have htw := hg.tpar_nx N a
  have hwin : N.hyp.lo n < Real.log (N.root n ((a : ℕ) + 1)) ∧
      Real.log (N.root n ((a : ℕ) + 1)) < N.hyp.hi n := by
    have hm := hg.root_mem ((a : ℕ) + 1) (by omega) (by omega)
    have h1 := Real.log_le_log (hg.K_pos hs) hm.1
    have h2 := Real.log_le_log (hg.root_add_one_pos hs a) hm.2
    constructor <;> linarith [hg.lo_le, hg.hi_ge]
  have hMh0 := hsym _ hwin.1 hwin.2
  have hMh : M.IsHermitian := by
    simp only [M, normMat, htw]
    exact Pinching.isHermitian_smul (hMh0.submatrix _) _
  have hM0 : eigDesc M a = 0 := by
    simp only [M, normMat, htw]
    rw [eigDesc_smul (hMh0.submatrix _) (inv_pos.2 hLp), eigDesc_reindex _ hMh0,
      hroot a a.isLt, mul_zero]
  -- entrywise closeness
  have hent : ∀ b c, |A b c - M b c| ≤ 4 * δ := fun b c => by
    have h1 := shift_lipschitz N (limL N) (N.nl n) (limD N) (N.nd n) (limX N a) (N.nx n a) b c
    have h2 := hc (N.nx n a) ⟨(hg.nx_mem hs a).1, (hg.nx_mem hs a).2⟩ b c
    have e1 : |limX N a - N.nx n a| ≤ δ := by
      rw [abs_sub_comm]; exact Metric.mem_closedBall.1 hxn
    have e2 : |limL N b - N.nl n b| ≤ δ := by
      rw [abs_sub_comm]; exact Metric.mem_closedBall.1 (hln b)
    have e3 : |limD N b c - N.nd n b c| ≤ δ := by
      rw [abs_sub_comm]; exact Metric.mem_closedBall.1 (hdn b c)
    have : A b c - M b c = (A b c - shiftMat N (N.nl n) (N.nd n) (N.nx n a) b c) +
        (shiftMat N (N.nl n) (N.nd n) (N.nx n a) b c - M b c) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm (shiftMat N (N.nl n) (N.nd n) (N.nx n a) b c)]
    linarith
  have hW := abs_eigDesc_sub_le hA hMh a
  rw [hM0, sub_zero] at hW
  have hsum : ∑ b, ∑ c, |A b c - M b c| ≤ S ^ 2 * (4 * δ) := by
    calc ∑ b, ∑ c, |A b c - M b c| ≤ ∑ _b : Fin N.sites.card, ∑ _c : Fin N.sites.card, 4 * δ :=
          Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => hent b c
      _ = S ^ 2 * (4 * δ) := by simp [S]; ring
  calc |eigDesc A a| ≤ (2 * a + 1) * ∑ b, ∑ c, |A b c - M b c| := hW
    _ ≤ (2 * a + 1) * (S ^ 2 * (4 * δ)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ε := by simp only [δ, B]; field_simp

/-! ### The deficit -/

omit hL in
lemma exp_term_limit {u ν : ℕ → ℝ} {ν0 : ℝ} (hu : Tendsto u (𝔘 : Filter ℕ) (𝓝 0))
    (hupos : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < u n) (hν : Tendsto ν (𝔘 : Filter ℕ) (𝓝 ν0))
    (hνm : ∀ᶠ n in (𝔘 : Filter ℕ), 0 ≤ ν n ∧ ν n ≤ 1) :
    Tendsto (fun n => (Real.exp (-(u n * ν n)) - 1) / u n) (𝔘 : Filter ℕ) (𝓝 (-ν0)) := by
  have h0 : Tendsto (fun n => (Real.exp (-(u n * ν n)) - 1) / u n + ν n) (𝔘 : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hu
    filter_upwards [hupos, hνm, hu.eventually (Iic_mem_nhds (zero_lt_one' ℝ))] with n hp hm h1
    have hx : |-(u n * ν n)| ≤ 1 := by
      rw [abs_neg, abs_of_nonneg (mul_nonneg hp.le hm.1)]
      nlinarith [hm.2]
    have hb := Real.abs_exp_sub_one_sub_id_le hx
    rw [Real.norm_eq_abs]
    have e : (Real.exp (-(u n * ν n)) - 1) / u n + ν n =
        (Real.exp (-(u n * ν n)) - 1 - -(u n * ν n)) / u n := by field_simp; ring
    rw [e, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    calc _ ≤ (-(u n * ν n)) ^ 2 := hb
      _ = u n * (u n * ν n ^ 2) := by ring
      _ ≤ u n * u n := by
          apply mul_le_mul_of_nonneg_left _ hp.le
          have hν2 : ν n ^ 2 ≤ 1 := by nlinarith [hm.1, hm.2]
          calc u n * ν n ^ 2 ≤ u n * 1 := mul_le_mul_of_nonneg_left hν2 hp.le
            _ = u n := mul_one _
  have := h0.sub hν
  simp only [add_sub_cancel_right, zero_sub] at this
  exact this

lemma rpow_div_limit (v : ℕ → ℝ) (ν : ℕ → ℝ) (ν0 : ℝ) (hv : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < v n ∧
      ν n = (Real.log (N.root n 1) - Real.log (v n)) / N.width n)
    (hν : Tendsto ν (𝔘 : Filter ℕ) (𝓝 ν0)) (hνm : ∀ᶠ n in (𝔘 : Filter ℕ), 0 ≤ ν n ∧ ν n ≤ 1) :
    Tendsto (fun n => (v n ^ Exps.r (T.γ n) - N.root n 1 ^ Exps.r (T.γ n)) /
      (Exps.r (T.γ n) * N.width n)) (𝔘 : Filter ℕ) (𝓝 (-ν0)) := by
  have hs := card_pos N
  set u : ℕ → ℝ := fun n => Exps.r (T.γ n) * N.width n
  have hu : Tendsto u (𝔘 : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero' ((eventually_good N hL).mono fun n hg => ?_)
      (Filter.Eventually.of_forall fun n => le_rfl) ?_
    · exact mul_nonneg (by simp [Exps.r]; linarith [T.γ_pos n]) (hg.L_pos hs).le
    · rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [gamma_width N hL (ε / 4) (by positivity), eventually_good N hL] with n hn hg
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by simp [Exps.r]; linarith [T.γ_pos n])
        (hg.L_pos hs).le)]
      simp only [u, Exps.r]; linarith
  have hupos : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < u n := (eventually_good N hL).mono fun n hg =>
    mul_pos (by simp [Exps.r]; linarith [T.γ_pos n]) (hg.L_pos hs)
  have hH : Tendsto (fun n => N.root n 1 ^ Exps.r (T.γ n)) (𝔘 : Filter ℕ) (𝓝 1) := by
    have hlog : Tendsto (fun n => Real.log (N.root n 1) * Exps.r (T.γ n)) (𝔘 : Filter ℕ) (𝓝 0) := by
      have hg2 : Tendsto (fun n => 2 * (T.γ n * (|N.hyp.lo n| + |N.hyp.hi n|))) (𝔘 : Filter ℕ)
          (𝓝 0) := by simpa using N.hyp.small_window.const_mul 2
      refine squeeze_zero_norm' ?_ hg2
      · filter_upwards [eventually_good N hL] with n hg
        have hm := hg.root_mem 1 le_rfl hs
        have h1 := Real.log_le_log (hg.K_pos hs) hm.1
        have hγ := T.γ_pos n
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by simp [Exps.r]; linarith : 0 < Exps.r (T.γ n))]
        have : |Real.log (N.root n 1)| ≤ |N.hyp.lo n| + |N.hyp.hi n| := by
          rw [abs_le]; constructor <;>
            linarith [hg.lo_le, hg.hi_ge, neg_abs_le (N.hyp.lo n), le_abs_self (N.hyp.hi n),
              abs_nonneg (N.hyp.lo n), abs_nonneg (N.hyp.hi n)]
        simp only [Exps.r]
        nlinarith [abs_nonneg (Real.log (N.root n 1))]
    have := (Real.continuous_exp.tendsto 0).comp hlog
    simp only [Real.exp_zero] at this
    refine this.congr' ((eventually_good N hL).mono fun n hg => ?_)
    simp only [Function.comp, Real.rpow_def_of_pos (hg.H_pos hs)]
  have hmain := hH.mul (exp_term_limit hu hupos hν hνm)
  rw [one_mul] at hmain
  refine hmain.congr' ((hv.and (eventually_good N hL)).mono fun n h => ?_)
  obtain ⟨⟨hvp, hνe⟩, hg⟩ := h
  have hLp := hg.L_pos hs
  have hHp := hg.H_pos hs
  simp only [u]
  rw [Real.rpow_def_of_pos hvp, Real.rpow_def_of_pos hHp, hνe]
  have e : Real.log (v n) * Exps.r (T.γ n) = Real.log (N.root n 1) * Exps.r (T.γ n) +
      -(Exps.r (T.γ n) * N.width n *
        ((Real.log (N.root n 1) - Real.log (v n)) / N.width n)) := by
    field_simp; ring
  rw [e, Real.exp_add]
  field_simp

omit hL in
lemma Q_eq (n : ℕ) : N.Q n = ∑ a : Fin N.sites.card,
    (N.sep n (N.site a) ^ Exps.r (T.γ n) - N.root n ((a : ℕ) + 1) ^ Exps.r (T.γ n)) := by
  rw [TreeNode.Q, Finset.sum_sub_distrib]
  congr 1
  · rw [← Finset.sum_coe_sort N.sites, ← (siteEquiv N).sum_comp]
    exact Finset.sum_congr rfl fun a _ => by rw [siteEquiv_coe]
  · rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
      ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun a _ => by rw [add_comm 1]

lemma Q_limit : Tendsto (fun n => N.Q n / (Exps.r (T.γ n) * N.width n)) (𝔘 : Filter ℕ)
    (𝓝 (∑ a, limX N a - ∑ a, limL N a)) := by
  have hs := card_pos N
  have hterm : ∀ a : Fin N.sites.card, Tendsto (fun n =>
      (N.sep n (N.site a) ^ Exps.r (T.γ n) - N.root n ((a : ℕ) + 1) ^ Exps.r (T.γ n)) /
        (Exps.r (T.γ n) * N.width n)) (𝔘 : Filter ℕ) (𝓝 (limX N a - limL N a)) := by
    intro a
    have h1 := rpow_div_limit N hL (fun n => N.sep n (N.site a)) (fun n => N.nl n a) (limL N a)
      ((eventually_good N hL).mono fun n hg => ⟨hg.sep_pos _ (hg.site_mem hs a), hg.nl_eq hs a⟩)
      (tendsto_limL N hL a) ((eventually_good N hL).mono fun n hg => hg.nl_mem hs a)
    have h2 := rpow_div_limit N hL (fun n => N.root n ((a : ℕ) + 1)) (fun n => N.nx n a) (limX N a)
      ((eventually_good N hL).mono fun n hg => ⟨hg.root_add_one_pos hs a, hg.nx_eq hs a⟩)
      (tendsto_limX N hL a) ((eventually_good N hL).mono fun n hg => hg.nx_mem hs a)
    have := h1.sub h2
    rw [show -limL N a - -limX N a = limX N a - limL N a by ring] at this
    refine this.congr fun n => ?_
    ring
  have := tendsto_finsetSum Finset.univ fun a _ => hterm a
  rw [Finset.sum_sub_distrib] at this
  refine this.congr fun n => ?_
  rw [Q_eq, Finset.sum_div]

end NodeLimits

namespace NodeBounded

open NodeLimits

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

/-- Basic facts at a node, valid eventually (no width assumption). -/
structure Base (N : TreeNode C) (n : ℕ) : Prop where
  root_pos : ∀ k, 1 ≤ k → k ≤ N.sites.card → 0 < N.root n k
  root_mem : ∀ k, 1 ≤ k → k ≤ N.sites.card → N.bottom n ≤ N.root n k ∧ N.root n k ≤ N.root n 1
  root_anti : ∀ k, 1 ≤ k → k < N.sites.card → N.root n (k + 1) ≤ N.root n k
  sep_pos : ∀ i ∈ N.sites, 0 < N.sep n i
  sep_mem : ∀ i ∈ N.sites, N.bottom n ≤ N.sep n i ∧ N.sep n i ≤ N.root n 1
  lo_le : N.hyp.lo n + 1 ≤ Real.log (N.bottom n)
  hi_ge : Real.log (N.root n 1) + 1 ≤ N.hyp.hi n
  width_eq : N.width n = Real.log (N.root n 1) - Real.log (N.bottom n)

lemma eventually_base (N : TreeNode C) : ∀ᶠ n in (𝔘 : Filter ℕ), Base N n := by
  have hs := card_pos N
  filter_upwards [N.hyp.root_pos, N.hyp.root_anti, N.hyp.sep_pos, N.sep_mem_rootInterval,
    N.hyp.window] with n hrp hra hsp hsm hw
  have hmem : ∀ k, 1 ≤ k → k ≤ N.sites.card → N.bottom n ≤ N.root n k ∧ N.root n k ≤ N.root n 1 :=
    fun k hk hks => ⟨root_chain hra hk hks le_rfl, root_chain hra le_rfl hk hks⟩
  have hH := hrp 1 le_rfl hs
  have hK := hrp N.sites.card hs le_rfl
  have hlog : Real.log (N.bottom n) ≤ Real.log (N.root n 1) :=
    Real.log_le_log hK (hmem 1 le_rfl hs).1
  have hb : Real.log (N.bottom n) = Real.log (N.root n N.sites.card) := rfl
  refine ⟨hrp, hmem, hra, hsp, hsm, hw.1, by linarith [hw.2], ?_⟩
  rw [TreeNode.width, Real.log_div hH.ne' hK.ne']; rfl

section Base

variable {N : TreeNode C} {n : ℕ} (hb : Base N n)
include hb

lemma Base.K_pos : 0 < N.bottom n := hb.root_pos _ (card_pos N) le_rfl
lemma Base.H_pos : 0 < N.root n 1 := hb.root_pos 1 le_rfl (card_pos N)
lemma Base.site_mem (a : Fin N.sites.card) : N.site a ∈ N.sites := by
  simp [TreeNode.site, Finset.orderEmbOfFin_mem]
lemma Base.root_add_one_pos (a : Fin N.sites.card) : 0 < N.root n ((a : ℕ) + 1) :=
  hb.root_pos _ (by omega) (by omega)
lemma Base.width_nonneg : 0 ≤ N.width n := by
  rw [hb.width_eq]
  linarith [Real.log_le_log hb.K_pos (hb.root_mem 1 le_rfl (card_pos N)).1]

end Base

/-- `ℓ_a = log(p_a / K_*)`. -/
def ell (N : TreeNode C) (n : ℕ) (a : Fin N.sites.card) : ℝ :=
  Real.log (N.sep n (N.site a)) - Real.log (N.bottom n)

/-- `τ_a = log(H_{a+1} / K_*)`. -/
def tau (N : TreeNode C) (n : ℕ) (a : Fin N.sites.card) : ℝ :=
  Real.log (N.root n ((a : ℕ) + 1)) - Real.log (N.bottom n)

/-- The cores in `K_*` units. -/
def pos (N : TreeNode C) (n : ℕ) (a : Fin N.sites.card) : Plane := N.bottom n • C.x n (N.site a)

/-- The point-interaction matrix of the node in `K_*` units. -/
def ptMat (N : TreeNode C) (n : ℕ) (θ : ℝ) : Matrix (Fin N.sites.card) (Fin N.sites.card) ℝ :=
  pointMatrix (ell N n) (pos N n) θ

section Base

variable {N : TreeNode C} {n : ℕ} (hb : Base N n)
include hb

lemma Base.ell_mem (a : Fin N.sites.card) : 0 ≤ ell N n a ∧ ell N n a ≤ N.width n := by
  have hm := hb.sep_mem _ (hb.site_mem a)
  have hp := hb.sep_pos _ (hb.site_mem a)
  have h1 := Real.log_le_log hb.K_pos hm.1
  have h2 := Real.log_le_log hp hm.2
  rw [hb.width_eq]; simp only [ell]; constructor <;> linarith

lemma Base.tau_mem (a : Fin N.sites.card) : 0 ≤ tau N n a ∧ tau N n a ≤ N.width n := by
  have hm := hb.root_mem ((a : ℕ) + 1) (by omega) (by omega)
  have h1 := Real.log_le_log hb.K_pos hm.1
  have h2 := Real.log_le_log (hb.root_add_one_pos a) hm.2
  rw [hb.width_eq]; simp only [tau]; constructor <;> linarith

lemma Base.tau_anti {a b : Fin N.sites.card} (hab : a ≤ b) : tau N n b ≤ tau N n a := by
  simp only [tau]
  have := root_chain hb.root_anti (k := (a : ℕ) + 1) (k' := (b : ℕ) + 1) (by omega)
    (by have := Fin.le_iff_val_le_val.1 hab; omega) (by omega)
  linarith [Real.log_le_log (hb.root_add_one_pos b) this]

lemma Base.pos_injective : Function.Injective (pos N n) := by
  intro a b h
  by_contra hab
  have hK := hb.K_pos
  have h' : C.x n (N.site a) = C.x n (N.site b) := by
    have := congrArg (fun v => (N.bottom n)⁻¹ • v) h
    simpa [pos, smul_smul, inv_mul_cancel₀ hK.ne'] using this
  exact N.hyp.pos_ne n _ (hb.site_mem a) _ (hb.site_mem b) ((site_injective N).ne hab) h'

lemma Base.pos_dist (a b : Fin N.sites.card) :
    ‖pos N n a - pos N n b‖ = N.bottom n * N.dist n a b := by
  simp only [pos, TreeNode.dist, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hb.K_pos]

end Base

variable (N : TreeNode C)

/-- The charge matrix at `t = log K_* + θ`, in the increasing enumeration. -/
def chMat (n : ℕ) (θ : ℝ) : Matrix (Fin N.sites.card) (Fin N.sites.card) ℝ :=
  (N.chargeMat n N.sites (Real.log (N.bottom n) + θ)).submatrix (siteEquiv N) (siteEquiv N)

lemma chMat_apply (n : ℕ) (θ : ℝ) (a b : Fin N.sites.card) :
    chMat N n θ a b =
      (if a = b then -N.compF n (N.site a) (Real.log (N.bottom n) + θ)
        else N.compC n (N.site a) (N.site b) (Real.log (N.bottom n) + θ)) +
        N.compE n N.sites (N.site a) (N.site b) (Real.log (N.bottom n) + θ) := by
  simp only [chMat, Matrix.submatrix_apply, TreeNode.chargeMat, Matrix.of_apply, siteEquiv_coe,
    (siteEquiv N).injective.eq_iff]

lemma ptShift_apply (n : ℕ) (θ : ℝ) (a b : Fin N.sites.card) :
    (ptMat N n θ - θ • (1 : Matrix (Fin N.sites.card) (Fin N.sites.card) ℝ)) a b =
      if a = b then ell N n a - θ else besselK0 (Real.exp θ * ‖pos N n a - pos N n b‖) := by
  by_cases h : a = b
  · subst h; simp [ptMat, pointMatrix]
  · simp [ptMat, pointMatrix, h]

lemma Base.colWeight_le {n : ℕ} (hb : Base N n)
    (hw : ∀ i ∈ N.sites, ∀ k ∈ N.sites, i ≠ k →
      besselK0 (N.root n N.sites.card * C.dist n i k) ≤ (1 + 1) * N.width n + 1)
    {t : ℝ} (ht : Real.log (N.bottom n) ≤ t) {i : Fin F.q} (hi : i ∈ N.sites) :
    C.colWeight n N.sites i t ≤ N.sites.card * (2 * N.width n + 1) := by
  have hK := hb.K_pos
  have het : N.bottom n ≤ Real.exp t := by
    rw [← Real.exp_log hK]; exact Real.exp_le_exp.2 ht
  unfold ShallowCells.colWeight
  calc ∑ k ∈ N.sites.erase i, besselK0 (Real.exp t * C.dist n i k)
      ≤ ∑ k ∈ N.sites.erase i, (2 * N.width n + 1) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' := Finset.mem_erase.1 hk
        have hD : 0 < C.dist n i k :=
          norm_pos_iff.2 (sub_ne_zero.2 (N.hyp.pos_ne n i hi k hk'.2 (Ne.symm hk'.1)))
        have h1 := hw i hi k hk'.2 (Ne.symm hk'.1)
        have h2 : besselK0 (Real.exp t * C.dist n i k) ≤ besselK0 (N.bottom n * C.dist n i k) :=
          besselK0_antitoneOn (mul_pos hK hD) (mul_pos (Real.exp_pos t) hD)
            (mul_le_mul_of_nonneg_right het hD.le)
        have hb' : N.bottom n = N.root n N.sites.card := rfl
        rw [hb'] at h2; linarith
    _ ≤ N.sites.card * (2 * N.width n + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have := Finset.card_erase_le (s := N.sites) (a := i)
        have h0 : 0 ≤ 2 * N.width n + 1 := by linarith [hb.width_nonneg]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) h0

variable {N} in
/-- The charge matrix in `K_*` units is uniformly close to `C(θ) − θ`. -/
lemma chMat_close (hB : ∃ B : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), N.width n ≤ B) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ θ, 0 ≤ θ → θ ≤ N.width n → ∀ a b : Fin N.sites.card,
      |chMat N n θ a b -
        (ptMat N n θ - θ • (1 : Matrix (Fin N.sites.card) (Fin N.sites.card) ℝ)) a b| ≤ ε := by
  intro ε hε
  obtain ⟨B, hB⟩ := hB
  have hs := card_pos N
  set ε' := min (ε / (2 * (|B| + 1) * (2 * |B| + 2))) (1 / 2)
  have hε' : 0 < ε' := by positivity
  have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨Kf, hKf⟩ := N.compF_deriv N.sites subset_rfl
  obtain ⟨Ke, hKe⟩ := N.compE_col N.sites subset_rfl
  set S : ℝ := (N.sites.card : ℝ)
  have hS : 0 < S := Nat.cast_pos.2 hs
  set δ := ε / (2 * (|Ke| + 1) * (S * (2 * |B| + 1)) ^ 2)
  have hδ : 0 < δ := by positivity
  filter_upwards [eventually_base N, hB, hKf ε' hε', N.compF_sep, N.compC_close ε' hε', hKe,
    N.wstar_le 1 one_pos, T.γ_lim.eventually (gt_mem_nhds hδ)] with n hb hBn hd hsep hc hE hw hγ
  intro θ hθ0 hθL a b
  have hia := hb.site_mem a
  have hib := hb.site_mem b
  have hK := hb.K_pos
  set t := Real.log (N.bottom n) + θ with ht_def
  have hW := hb.width_eq
  have htI : Real.log (N.bottom n) ≤ t ∧ t ≤ Real.log (N.root n 1) := by
    simp only [t]; constructor <;> linarith
  have htw : t ∈ Set.Icc (N.hyp.lo n) (N.hyp.hi n) :=
    ⟨by linarith [hb.lo_le, htI.1], by linarith [hb.hi_ge, htI.2]⟩
  have hL0 := hb.width_nonneg
  have hLB : N.width n ≤ |B| := hBn.trans (le_abs_self B)
  -- the error term
  have hEt : |N.compE n N.sites (N.site a) (N.site b) t| ≤ ε / 2 := by
    have hWa := hb.colWeight_le N hw htI.1 hia
    have hWb := hb.colWeight_le N hw htI.1 hib
    have hγ0 := T.γ_pos n
    have hWa0 : 0 ≤ C.colWeight n N.sites (N.site a) t :=
      Finset.sum_nonneg fun k _ => (besselK0_pos (mul_pos (Real.exp_pos _) (norm_pos_iff.2
        (sub_ne_zero.2 (N.hyp.pos_ne n _ hia k (Finset.mem_erase.1 ‹_›).2
          (Ne.symm (Finset.mem_erase.1 ‹_›).1)))))).le
    have hWb0 : 0 ≤ C.colWeight n N.sites (N.site b) t :=
      Finset.sum_nonneg fun k _ => (besselK0_pos (mul_pos (Real.exp_pos _) (norm_pos_iff.2
        (sub_ne_zero.2 (N.hyp.pos_ne n _ hib k (Finset.mem_erase.1 ‹_›).2
          (Ne.symm (Finset.mem_erase.1 ‹_›).1)))))).le
    have hWB : S * (2 * N.width n + 1) ≤ S * (2 * |B| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hS.le
    refine (hE t htw _ hia _ hib).trans ?_
    calc Ke * T.γ n * C.colWeight n N.sites (N.site a) t * C.colWeight n N.sites (N.site b) t
        ≤ (|Ke| + 1) * T.γ n * (S * (2 * |B| + 1)) * (S * (2 * |B| + 1)) := by
          have h1 : Ke ≤ |Ke| + 1 := by linarith [le_abs_self Ke]
          have hWa' := hWa.trans hWB
          have hWb' := hWb.trans hWB
          gcongr
      _ ≤ (|Ke| + 1) * δ * (S * (2 * |B| + 1)) * (S * (2 * |B| + 1)) := by
          gcongr
      _ = ε / 2 := by simp only [δ]; field_simp
  rw [chMat_apply, ptShift_apply, ← ht_def]
  by_cases hab : a = b
  · subst hab
    simp only [ite_true]
    set f := N.compF n (N.site a)
    set I := Set.Icc (Real.log (N.bottom n)) (Real.log (N.root n 1))
    have hIw : ∀ u ∈ I, u ∈ Set.Icc (N.hyp.lo n) (N.hyp.hi n) := fun u hu =>
      ⟨by linarith [hb.lo_le, hu.1], by linarith [hb.hi_ge, hu.2]⟩
    have hder : ∀ u ∈ I, |deriv f u - 1| ≤ ε' := fun u hu => (hd u (hIw u hu) _ hia).1
    have hdf : ∀ u ∈ I, DifferentiableAt ℝ f u := fun u hu => by
      apply differentiableAt_of_deriv_ne_zero
      intro h; have := hder u hu; rw [h] at this; norm_num at this; linarith
    have hdiff : ∀ u ∈ I, DifferentiableAt ℝ (fun u => f u - u) u := fun u hu =>
      (hdf u hu).sub differentiableAt_id
    have hbound : ∀ u ∈ I, ‖deriv (fun u => f u - u) u‖ ≤ ε' := fun u hu => by
      rw [((hdf u hu).hasDerivAt.fun_sub (hasDerivAt_id' u)).deriv, Real.norm_eq_abs]
      exact hder u hu
    have hp := hb.sep_mem _ hia
    have hpp := hb.sep_pos _ hia
    have hpI : Real.log (N.sep n (N.site a)) ∈ I :=
      ⟨Real.log_le_log hK hp.1, Real.log_le_log hpp hp.2⟩
    have hmvt := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le hdiff hbound hpI htI
    have hf0 : f (Real.log (N.sep n (N.site a))) = 0 := hsep _ hia
    simp only [hf0, Real.norm_eq_abs] at hmvt
    have hdist : |t - Real.log (N.sep n (N.site a))| ≤ |B| := by
      rw [abs_le]; constructor <;> linarith [htI.1, htI.2, hpI.1, hpI.2]
    have h1 : |-f t - (ell N n a - θ)| ≤ ε / 2 := by
      have e : -f t - (ell N n a - θ) = -(f t - t - (0 - Real.log (N.sep n (N.site a)))) := by
        simp only [ell, t]; ring
      rw [e, abs_neg]
      calc _ ≤ ε' * |t - Real.log (N.sep n (N.site a))| := hmvt
        _ ≤ ε' * |B| := mul_le_mul_of_nonneg_left hdist hε'.le
        _ ≤ ε / (2 * (|B| + 1) * (2 * |B| + 2)) * (|B| + 1) :=
            mul_le_mul (min_le_left _ _) (by linarith) (abs_nonneg _) (by positivity)
        _ ≤ ε / 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            have hB0 := abs_nonneg B
            have := mul_le_mul_of_nonneg_left
              (show (|B| + 1) * 2 ≤ 2 * (|B| + 1) * (2 * |B| + 2) by nlinarith) hε.le
            linarith
    have e : -f t + N.compE n N.sites (N.site a) (N.site a) t - (ell N n a - θ) =
        (-f t - (ell N n a - θ)) + N.compE n N.sites (N.site a) (N.site a) t := by ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  · simp only [if_neg hab]
    have hc' := hc t htw _ hia _ hib ((site_injective N).ne hab)
    have hpd : Real.exp θ * ‖pos N n a - pos N n b‖ = Real.exp t * C.dist n (N.site a) (N.site b) := by
      rw [hb.pos_dist, show t = Real.log (N.bottom n) + θ from rfl, Real.exp_add, Real.exp_log hK]
      simp only [TreeNode.dist, ShallowCells.dist]; ring
    rw [hpd]
    have hD : 0 < C.dist n (N.site a) (N.site b) :=
      norm_pos_iff.2 (sub_ne_zero.2 (N.hyp.pos_ne n _ hia _ hib ((site_injective N).ne hab)))
    have hKle : besselK0 (Real.exp t * C.dist n (N.site a) (N.site b)) ≤ 2 * |B| + 1 := by
      have het : N.bottom n ≤ Real.exp t := by
        rw [← Real.exp_log hK]; exact Real.exp_le_exp.2 htI.1
      have h2 : besselK0 (Real.exp t * C.dist n (N.site a) (N.site b)) ≤
          besselK0 (N.bottom n * C.dist n (N.site a) (N.site b)) :=
        besselK0_antitoneOn (mul_pos hK hD) (mul_pos (Real.exp_pos t) hD)
          (mul_le_mul_of_nonneg_right het hD.le)
      have h3 := hw _ hia _ hib ((site_injective N).ne hab)
      have hb' : N.bottom n = N.root n N.sites.card := rfl
      rw [← hb'] at h3
      linarith
    have h1 : ε' * besselK0 (Real.exp t * C.dist n (N.site a) (N.site b)) ≤ ε / 2 := by
      calc _ ≤ ε / (2 * (|B| + 1) * (2 * |B| + 2)) * (2 * |B| + 2) :=
            mul_le_mul (min_le_left _ _) (by linarith) (besselK0_pos (mul_pos (Real.exp_pos _) hD)).le
              (by positivity)
        _ ≤ ε / 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            have hB0 := abs_nonneg B
            have := mul_le_mul_of_nonneg_left
              (show (2 * |B| + 2) * 2 ≤ 2 * (|B| + 1) * (2 * |B| + 2) by nlinarith) hε.le
            linarith
    have e : N.compC n (N.site a) (N.site b) t + N.compE n N.sites (N.site a) (N.site b) t -
        besselK0 (Real.exp t * C.dist n (N.site a) (N.site b)) =
        (N.compC n (N.site a) (N.site b) t - besselK0 (Real.exp t * C.dist n (N.site a) (N.site b))) +
          N.compE n N.sites (N.site a) (N.site b) t := by ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)

lemma chMat_root {n : ℕ} (hb : Base N n) (a : Fin N.sites.card) :
    chMat N n (tau N n a) = (N.chargeMat n N.sites (Real.log (N.root n ((a : ℕ) + 1)))).submatrix
      (siteEquiv N) (siteEquiv N) := by
  have ht : Real.log (N.bottom n) + tau N n a = Real.log (N.root n ((a : ℕ) + 1)) := by
    simp only [tau]; ring
  rw [chMat, ht]

lemma Base.root_window {n : ℕ} (hb : Base N n) (a : Fin N.sites.card) :
    N.hyp.lo n < Real.log (N.root n ((a : ℕ) + 1)) ∧
      Real.log (N.root n ((a : ℕ) + 1)) < N.hyp.hi n := by
  have hm := hb.root_mem ((a : ℕ) + 1) (by omega) (by omega)
  have h1 := Real.log_le_log hb.K_pos hm.1
  have h2 := Real.log_le_log (hb.root_add_one_pos a) hm.2
  constructor <;> linarith [hb.lo_le, hb.hi_ge]

lemma eigDesc_ptShift (n : ℕ) (τ : ℝ) (a : Fin N.sites.card) :
    eigDesc (ptMat N n τ - τ • (1 : Matrix (Fin N.sites.card) (Fin N.sites.card) ℝ)) a =
      eigDesc (ptMat N n τ) a - τ := by
  have hP := pointMatrix_isHermitian (ell N n) (pos N n) τ
  rw [sub_eq_add_neg, ← neg_smul, ptMat, eigDesc_add_smul_one hP (-τ) (by simp)]; ring

lemma ptShift_isHermitian (n : ℕ) (τ : ℝ) :
    (ptMat N n τ - τ • (1 : Matrix (Fin N.sites.card) (Fin N.sites.card) ℝ)).IsHermitian := by
  rw [sub_eq_add_neg, ← neg_smul]
  exact isHermitian_add_smul_one (pointMatrix_isHermitian (ell N n) (pos N n) τ) _

variable {N} in
/-- Approximate crossings of the point-interaction matrix in `K_*` units. -/
lemma approx_cross (hB : ∃ B : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), N.width n ≤ B) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ a : Fin N.sites.card,
      |eigDesc (ptMat N n (tau N n a)) a - tau N n a| ≤ ε := by
  intro ε hε
  have hs := card_pos N
  have hS : (0 : ℝ) < N.sites.card := Nat.cast_pos.2 hs
  have hδ : 0 < ε / ((2 * (N.sites.card : ℝ) + 1) * (N.sites.card : ℝ) ^ 2) := by positivity
  filter_upwards [eventually_base N, chMat_close hB _ hδ, N.chargeMat_eigDesc_root,
    N.chargeMat_isHermitian] with n hb hc hroot hherm
  intro a
  have hτ := hb.tau_mem a
  have hw := hb.root_window N a
  have hH := hherm _ hw.1 hw.2
  have hM : (chMat N n (tau N n a)).IsHermitian := by
    rw [chMat_root N hb a]; exact hH.submatrix _
  have hM0 : eigDesc (chMat N n (tau N n a)) a = 0 := by
    rw [chMat_root N hb a, eigDesc_reindex _ hH, hroot a a.isLt]
  have hW := abs_eigDesc_sub_le (ptShift_isHermitian N n (tau N n a)) hM a
  rw [eigDesc_ptShift, hM0, sub_zero] at hW
  refine hW.trans ?_
  have hsum : ∑ b, ∑ c, |(ptMat N n (tau N n a) -
      tau N n a • (1 : Matrix (Fin N.sites.card) (Fin N.sites.card) ℝ)) b c -
        chMat N n (tau N n a) b c| ≤
      (N.sites.card : ℝ) ^ 2 * (ε / ((2 * (N.sites.card : ℝ) + 1) * (N.sites.card : ℝ) ^ 2)) := by
    have : ∀ b c, |(ptMat N n (tau N n a) -
        tau N n a • (1 : Matrix (Fin N.sites.card) (Fin N.sites.card) ℝ)) b c -
          chMat N n (tau N n a) b c| ≤
        ε / ((2 * (N.sites.card : ℝ) + 1) * (N.sites.card : ℝ) ^ 2) := fun b c => by
      rw [abs_sub_comm]; exact hc _ hτ.1 hτ.2 b c
    calc _ ≤ ∑ _b : Fin N.sites.card, ∑ _c : Fin N.sites.card,
          ε / ((2 * (N.sites.card : ℝ) + 1) * (N.sites.card : ℝ) ^ 2) :=
          Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => this b c
      _ = _ := by simp; ring
  have ha : (a : ℝ) ≤ N.sites.card := by exact_mod_cast a.isLt.le
  calc _ ≤ (2 * (N.sites.card : ℝ) + 1) * ((N.sites.card : ℝ) ^ 2 *
        (ε / ((2 * (N.sites.card : ℝ) + 1) * (N.sites.card : ℝ) ^ 2))) :=
        mul_le_mul (by linarith) hsum (by positivity) (by positivity)
    _ = ε := by field_simp

/-- Telescoping of approximate crossings for a point-interaction matrix. -/
lemma telescope_le {s : ℕ} (hs : 0 < s) (ℓ : Fin s → ℝ) {P : Fin s → Plane}
    (hP : Function.Injective P) (τ : Fin s → ℝ) (hτ : Antitone τ) :
    ∑ a, eigDesc (pointMatrix ℓ P (τ a)) a ≤ ∑ a, ℓ a := by
  set τ' : ℕ → ℝ := fun i => if h : i < s then τ ⟨i, h⟩ else 0
  have hτ' : ∀ i (h : i < s), τ' i = τ ⟨i, h⟩ := fun i h => by simp only [τ']; rw [dite_eq_left h]
  set K : ℕ → ℕ → ℝ := fun i j => kyFan (pointMatrix ℓ P (τ' i)) j
  have h1 : ∑ a, eigDesc (pointMatrix ℓ P (τ a)) a = ∑ i ∈ Finset.range s, (K i (i + 1) - K i i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => K i (i + 1) - K i i) s]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [K, kyFan_succ, hτ' a a.isLt]; ring
  obtain ⟨m, hm⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  have hr : Finset.range s = Finset.range (m + 1) := by rw [hm]
  rw [h1, hr, sum_crossing_telescope K (by simp [K]) m]
  have htop : K m (m + 1) = ∑ a, ℓ a := by
    have := kyFan_card (pointMatrix_isHermitian ℓ P (τ' m))
    simp only [Fintype.card_fin] at this
    simp only [K, ← hm, this]
    simp [Matrix.trace, pointMatrix]
  have hterm : ∀ i ∈ Finset.range m, K i (i + 1) - K (i + 1) (i + 1) ≤ 0 := fun i hi => by
    rw [Finset.mem_range] at hi
    have hle : τ' (i + 1) ≤ τ' i := by
      rw [hτ' i (by omega), hτ' (i + 1) (by omega)]; exact hτ (Fin.mk_le_mk.2 (Nat.le_succ i))
    simp only [K]
    linarith [kyFan_pointMatrix_le ℓ hP hle (i + 1)]
  linarith [Finset.sum_nonpos hterm]

lemma Base.tau_sum_le {n : ℕ} (hb : Base N n) :
    ∑ a, tau N n a ≤ ∑ a, ell N n a +
      ∑ a, |eigDesc (ptMat N n (tau N n a)) a - tau N n a| := by
  have h := telescope_le (card_pos N) (ell N n) hb.pos_injective (tau N n)
    (fun a b hab => hb.tau_anti hab)
  have h2 : ∑ a, tau N n a ≤ ∑ a, eigDesc (ptMat N n (tau N n a)) a +
      ∑ a, |eigDesc (ptMat N n (tau N n a)) a - tau N n a| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ => by
      linarith [neg_abs_le (eigDesc (ptMat N n (tau N n a)) a - tau N n a)]
  simp only [ptMat] at h2 ⊢
  linarith

lemma exp_div_sub_le {r x : ℝ} (hr : 0 < r) (hrx : |r * x| ≤ 1) :
    |(Real.exp (r * x) - 1) / r - x| ≤ r * x ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le hrx
  have e : (Real.exp (r * x) - 1) / r - x = (Real.exp (r * x) - 1 - r * x) / r := by
    field_simp
  rw [e, abs_div, abs_of_pos hr, div_le_iff₀ hr]
  nlinarith [h]

variable {N} in
/-- `Q / r = Σ ℓ − Σ τ + o(1)` at bounded width. -/
lemma Q_close (hB : ∃ B : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), N.width n ≤ B) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      |N.Q n / Exps.r (T.γ n) - (∑ a, ell N n a - ∑ a, tau N n a)| ≤ ε := by
  intro ε hε
  obtain ⟨B, hB⟩ := hB
  set B' := |B|
  set S : ℝ := (N.sites.card : ℝ)
  have hS : 0 < S := Nat.cast_pos.2 (card_pos N)
  set ρ := min (1 / (2 * (B' + 1))) (ε / (8 * S * (B' ^ 2 + 1)))
  have hρ : 0 < ρ := by positivity
  set κ := min (1 / 4) (ε / (24 * S * (B' + 1)))
  have hκ : 0 < κ := by positivity
  have hγr : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n < ρ := T.γ_lim.eventually (gt_mem_nhds hρ)
  have hsw := (isO1_iff.1 N.hyp.small_window) κ hκ
  filter_upwards [eventually_base N, hB, hγr, hsw] with n hb hBn hγ hsw
  have hγ0 := T.γ_pos n
  set r := Exps.r (T.γ n) with hr_def
  have hr : 0 < r := by simp only [r, Exps.r]; linarith
  have hrρ : r ≤ 2 * ρ := by simp only [r, Exps.r]; linarith
  have hK := hb.K_pos
  have hLB : N.width n ≤ B' := hBn.trans (le_abs_self B)
  -- `|log K_*| ≤ |lo| + |hi|`
  have hlogK : |Real.log (N.bottom n)| ≤ |N.hyp.lo n| + |N.hyp.hi n| := by
    have h1 := hb.lo_le
    have h2 := hb.hi_ge
    have h3 := Real.log_le_log hK (hb.root_mem 1 le_rfl (card_pos N)).1
    rw [abs_le]; constructor <;>
      linarith [neg_abs_le (N.hyp.lo n), le_abs_self (N.hyp.hi n), abs_nonneg (N.hyp.lo n),
        abs_nonneg (N.hyp.hi n)]
  rw [abs_lt] at hsw
  have hrlog : |Real.log (N.bottom n) * r| ≤ 2 * κ := by
    rw [abs_mul, abs_of_pos hr]
    simp only [r, Exps.r]
    nlinarith [hsw.2, abs_nonneg (Real.log (N.bottom n))]
  set X := Real.exp (Real.log (N.bottom n) * r)
  have hX : |X - 1| ≤ 2 * (2 * κ) := by
    have h1 : |Real.log (N.bottom n) * r| ≤ 1 := by
      linarith [min_le_left (1 / 4 : ℝ) (ε / (24 * S * (B' + 1)))]
    exact (Real.abs_exp_sub_one_le h1).trans (by linarith)
  -- one term
  have hterm : ∀ a : Fin N.sites.card,
      |(N.sep n (N.site a) ^ r - N.root n ((a : ℕ) + 1) ^ r) / r - (ell N n a - tau N n a)| ≤
        2 * (2 * κ) * (3 * B') + 2 * (r * B' ^ 2) := by
    intro a
    have hl := hb.ell_mem a
    have ht := hb.tau_mem a
    have hp := hb.sep_pos _ (hb.site_mem a)
    have hH := hb.root_add_one_pos a
    have hrB : r * B' ≤ 1 := by
      have : r ≤ 1 / (B' + 1) := by
        calc r ≤ 2 * ρ := hrρ
          _ ≤ 2 * (1 / (2 * (B' + 1))) := by gcongr; exact min_le_left _ _
          _ = 1 / (B' + 1) := by field_simp
      calc r * B' ≤ 1 / (B' + 1) * B' := mul_le_mul_of_nonneg_right this (abs_nonneg _)
        _ ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
    have hx : ∀ x, 0 ≤ x → x ≤ B' → |r * x| ≤ 1 ∧ |(Real.exp (r * x) - 1) / r - x| ≤ r * B' ^ 2 := by
      intro x hx0 hxB
      have h1 : |r * x| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg hr.le hx0)]
        nlinarith [mul_le_mul_of_nonneg_left hxB hr.le]
      refine ⟨h1, (exp_div_sub_le hr h1).trans ?_⟩
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxB 2) hr.le
    obtain ⟨-, hgl⟩ := hx _ hl.1 (hl.2.trans hLB)
    obtain ⟨-, hgt⟩ := hx _ ht.1 (ht.2.trans hLB)
    have hpw : N.sep n (N.site a) ^ r = X * Real.exp (r * ell N n a) := by
      rw [Real.rpow_def_of_pos hp, ← Real.exp_add]; congr 1; simp only [ell]; ring
    have hHw : N.root n ((a : ℕ) + 1) ^ r = X * Real.exp (r * tau N n a) := by
      rw [Real.rpow_def_of_pos hH, ← Real.exp_add]; congr 1; simp only [tau]; ring
    set gl := (Real.exp (r * ell N n a) - 1) / r
    set gt := (Real.exp (r * tau N n a) - 1) / r
    have e : (N.sep n (N.site a) ^ r - N.root n ((a : ℕ) + 1) ^ r) / r - (ell N n a - tau N n a) =
        (X - 1) * (gl - gt) + (gl - ell N n a) - (gt - tau N n a) := by
      rw [hpw, hHw]; simp only [gl, gt]; field_simp; ring
    have hdiff : |gl - gt| ≤ 3 * B' := by
      have h1 : |ell N n a - tau N n a| ≤ B' := by
        rw [abs_le]; constructor <;> linarith [hl.1, hl.2, ht.1, ht.2]
      have h2 : r * B' ^ 2 ≤ B' := by nlinarith [abs_nonneg B]
      have : gl - gt = (gl - ell N n a) - (gt - tau N n a) + (ell N n a - tau N n a) := by ring
      rw [this]
      calc _ ≤ |(gl - ell N n a) - (gt - tau N n a)| + |ell N n a - tau N n a| := abs_add_le _ _
        _ ≤ (|gl - ell N n a| + |gt - tau N n a|) + B' := by gcongr; exact abs_sub _ _
        _ ≤ 3 * B' := by linarith
    rw [e]
    calc _ ≤ |(X - 1) * (gl - gt) + (gl - ell N n a)| + |gt - tau N n a| := abs_sub _ _
      _ ≤ |(X - 1) * (gl - gt)| + |gl - ell N n a| + |gt - tau N n a| := by
          gcongr; exact abs_add_le _ _
      _ ≤ 2 * (2 * κ) * (3 * B') + r * B' ^ 2 + r * B' ^ 2 := by
          rw [abs_mul]
          gcongr
      _ = _ := by ring
  -- sum
  have hQ : N.Q n / r - (∑ a, ell N n a - ∑ a, tau N n a) =
      ∑ a : Fin N.sites.card, ((N.sep n (N.site a) ^ r - N.root n ((a : ℕ) + 1) ^ r) / r -
        (ell N n a - tau N n a)) := by
    have hq := NodeLimits.Q_eq N n
    rw [← hr_def] at hq
    rw [hq, Finset.sum_div]
    simp only [Finset.sum_sub_distrib]
  rw [hQ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _a : Fin N.sites.card, (2 * (2 * κ) * (3 * B') + 2 * (r * B' ^ 2)) :=
        Finset.sum_le_sum fun a _ => hterm a
    _ = S * (12 * κ * B' + 2 * r * B' ^ 2) := by simp [S]; ring
    _ ≤ ε := by
        have h1 : 12 * κ * B' ≤ ε / S / 2 := by
          have : κ ≤ ε / (24 * S * (B' + 1)) := min_le_right _ _
          have h' : 12 * κ * B' ≤ 12 * (ε / (24 * S * (B' + 1))) * (B' + 1) := by
            gcongr; linarith [abs_nonneg B]
          refine h'.trans (le_of_eq ?_)
          have hB1 : B' + 1 ≠ 0 := by positivity
          field_simp; ring
        have h2 : 2 * r * B' ^ 2 ≤ ε / S / 2 := by
          have : r ≤ 2 * (ε / (8 * S * (B' ^ 2 + 1))) := hrρ.trans (by gcongr; exact min_le_right _ _)
          have h' : 2 * r * B' ^ 2 ≤ 2 * (2 * (ε / (8 * S * (B' ^ 2 + 1)))) * (B' ^ 2 + 1) := by
            gcongr; linarith
          refine h'.trans (le_of_eq ?_)
          have hB1 : B' ^ 2 + 1 ≠ 0 := by positivity
          field_simp; ring
        have : S * (12 * κ * B' + 2 * r * B' ^ 2) ≤ S * (ε / S / 2 + ε / S / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hS.le
        refine this.trans (le_of_eq ?_)
        field_simp
        norm_num

variable {N} in
/-- `liminf Q / r ≥ 0` at bounded width. -/
lemma liminf_Q (hB : ∃ B : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), N.width n ≤ B) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), -(ε * Exps.r (T.γ n)) ≤ N.Q n := by
  intro ε hε
  have hS : (0 : ℝ) < N.sites.card := Nat.cast_pos.2 (card_pos N)
  filter_upwards [eventually_base N, Q_close hB (ε / 2) (by positivity),
    approx_cross hB (ε / (2 * N.sites.card)) (by positivity)] with n hb hq hc
  have hr : 0 < Exps.r (T.γ n) := by simp only [Exps.r]; linarith [T.γ_pos n]
  have hsum := hb.tau_sum_le N
  have hc' : ∑ a, |eigDesc (ptMat N n (tau N n a)) a - tau N n a| ≤ ε / 2 := by
    calc _ ≤ ∑ _a : Fin N.sites.card, ε / (2 * N.sites.card) := Finset.sum_le_sum fun a _ => hc a
      _ = ε / 2 := by simp; field_simp
  rw [abs_le] at hq
  have h1 : -ε ≤ N.Q n / Exps.r (T.γ n) := by linarith
  rw [le_div_iff₀ hr] at h1
  linarith

/-! ### The equality case -/

lemma exists_tendsto_plane {v : ℕ → Plane} {R : ℝ} (hv : ∀ᶠ n in (𝔘 : Filter ℕ), ‖v n‖ ≤ R) :
    ∃ y, Tendsto v (𝔘 : Filter ℕ) (𝓝 y) := by
  obtain ⟨y, -, hy⟩ := (isCompact_closedBall (0 : Plane) R).ultrafilter_le_nhds
    (Ultrafilter.map v 𝔘) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
      exact hv.mono fun n hn => by simpa using hn)
  exact ⟨y, by rwa [Ultrafilter.coe_map] at hy⟩

variable {N} in
/-- The equality case at bounded width: every class is a singleton. -/
theorem part_two (hB : ∃ B : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), N.width n ≤ B)
    (hQ : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), N.Q n ≤ ε * Exps.r (T.γ n)) :
    (∀ a b, a ≠ b → Tendsto (fun n => N.bottom n * N.dist n a b) (𝔘 : Filter ℕ) atTop) ∧
      ∃ σ : Equiv.Perm (Fin N.sites.card), ∀ a,
        IsO1 fun n => Real.log (N.sep n (N.site (σ a))) - Real.log (N.root n ((a : ℕ) + 1)) := by
  classical
  obtain ⟨B, hBn⟩ := hB
  set B' := |B|
  have hs := card_pos N
  have hS : (0 : ℝ) < N.sites.card := Nat.cast_pos.2 hs
  -- limits of `ℓ` and `τ`
  have hbl : ∀ a, IsBdd fun n => ell N n a := fun a => ⟨B', ((eventually_base N).and hBn).mono
    fun n h => by
      have := h.1.ell_mem a; rw [abs_le]; constructor <;> linarith [le_abs_self B, h.2]⟩
  have hbt : ∀ a, IsBdd fun n => tau N n a := fun a => ⟨B', ((eventually_base N).and hBn).mono
    fun n h => by
      have := h.1.tau_mem a; rw [abs_le]; constructor <;> linarith [le_abs_self B, h.2]⟩
  set ℓ : Fin N.sites.card → ℝ := fun a => ulim fun n => ell N n a
  set τ : Fin N.sites.card → ℝ := fun a => ulim fun n => tau N n a
  have hℓ : ∀ a, Tendsto (fun n => ell N n a) (𝔘 : Filter ℕ) (𝓝 (ℓ a)) := fun a => (hbl a).tendsto_ulim
  have hτ : ∀ a, Tendsto (fun n => tau N n a) (𝔘 : Filter ℕ) (𝓝 (τ a)) := fun a => (hbt a).tendsto_ulim
  -- `Σ ℓ = Σ τ`
  have hdiff : Tendsto (fun n => ∑ a, ell N n a - ∑ a, tau N n a) (𝔘 : Filter ℕ)
      (𝓝 (∑ a, ℓ a - ∑ a, τ a)) :=
    (tendsto_finsetSum _ fun a _ => hℓ a).sub (tendsto_finsetSum _ fun a _ => hτ a)
  have hle : ∑ a, ℓ a - ∑ a, τ a ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    refine le_of_tendsto hdiff ?_
    filter_upwards [Q_close ⟨B, hBn⟩ (ε / 2) (by positivity), hQ (ε / 2) (by positivity)] with n h1 h2
    have hr : 0 < Exps.r (T.γ n) := by simp only [Exps.r]; linarith [T.γ_pos n]
    have h3 : N.Q n / Exps.r (T.γ n) ≤ ε / 2 := by rw [div_le_iff₀ hr]; linarith
    rw [abs_le] at h1; linarith
  have hge : 0 ≤ ∑ a, ℓ a - ∑ a, τ a := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    suffices h : -ε ≤ ∑ a, ℓ a - ∑ a, τ a by linarith
    refine ge_of_tendsto hdiff ?_
    filter_upwards [eventually_base N, approx_cross ⟨B, hBn⟩ (ε / N.sites.card) (by positivity)]
      with n hb hc
    have h1 := hb.tau_sum_le N
    have h2 : ∑ a, |eigDesc (ptMat N n (tau N n a)) a - tau N n a| ≤ ε := by
      calc _ ≤ ∑ _a : Fin N.sites.card, ε / N.sites.card := Finset.sum_le_sum fun a _ => hc a
        _ = ε := by simp; field_simp
    linarith
  have heq : ∑ a, ℓ a = ∑ a, τ a := by linarith
  -- the scaled distances
  set D : ℕ → Fin N.sites.card → Fin N.sites.card → ℝ := fun n a b => ‖pos N n a - pos N n b‖
  have hDlow : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ a b, a ≠ b → Real.exp (-(2 * B' + 3)) ≤ D n a b := by
    filter_upwards [eventually_base N, hBn, N.wstar_le 1 one_pos] with n hb hBn' hw
    intro a b hab
    have hd := dist_pos N n hab
    have hz : 0 < N.bottom n * N.dist n a b := mul_pos hb.K_pos hd
    have h1 := hw _ (hb.site_mem a) _ (hb.site_mem b) ((site_injective N).ne hab)
    have hdist : C.dist n (N.site a) (N.site b) = N.dist n a b := rfl
    have hbot : N.root n N.sites.card = N.bottom n := rfl
    rw [hdist, hbot] at h1
    have h2 := NodeLimits.besselK0_ge_log hz
    rw [Real.log_inv] at h2
    have h3 : -(2 * B' + 3) ≤ Real.log (N.bottom n * N.dist n a b) := by
      linarith [hb.width_nonneg, le_abs_self B]
    show Real.exp (-(2 * B' + 3)) ≤ ‖pos N n a - pos N n b‖
    rw [hb.pos_dist]
    calc Real.exp (-(2 * B' + 3)) ≤ Real.exp (Real.log (N.bottom n * N.dist n a b)) :=
          Real.exp_le_exp.2 h3
      _ = _ := Real.exp_log hz
  -- classes of bounded scaled distance
  let Rel : Fin N.sites.card → Fin N.sites.card → Prop := fun a b =>
    ∃ R, ∀ᶠ n in (𝔘 : Filter ℕ), D n a b ≤ R
  have Rrefl : ∀ a, Rel a a := fun a => ⟨0, Filter.Eventually.of_forall fun n => by simp [D]⟩
  have Rsymm : ∀ a b, Rel a b → Rel b a := fun a b ⟨R, h⟩ =>
    ⟨R, h.mono fun n hn => by simpa [D, norm_sub_rev] using hn⟩
  have Rtrans : ∀ a b c, Rel a b → Rel b c → Rel a c := fun a b c ⟨R, h⟩ ⟨R', h'⟩ =>
    ⟨R + R', (h.and h').mono fun n hn => by
      simp only [D] at hn ⊢
      calc ‖pos N n a - pos N n c‖ = ‖(pos N n a - pos N n b) + (pos N n b - pos N n c)‖ := by
            congr 1; abel
        _ ≤ _ := norm_add_le _ _
        _ ≤ R + R' := add_le_add hn.1 hn.2⟩
  have hfar : ∀ a b, ¬ Rel a b → Tendsto (fun n => D n a b) (𝔘 : Filter ℕ) atTop := by
    intro a b h
    rw [Filter.tendsto_atTop]
    intro R
    have h' : ¬ ∀ᶠ n in (𝔘 : Filter ℕ), D n a b ≤ R := fun hh => h ⟨R, hh⟩
    exact (Ultrafilter.eventually_not.2 h').mono fun n hn => (not_le.1 hn).le
  let cls : Fin N.sites.card → Fin N.sites.card := fun a =>
    (Finset.univ.filter (Rel a)).min' ⟨a, by simp [Rrefl]⟩
  have hcls_mem : ∀ a, Rel a (cls a) := fun a =>
    (Finset.mem_filter.1 (Finset.min'_mem (Finset.univ.filter (Rel a)) _)).2
  have hcls : ∀ a b, cls a = cls b ↔ Rel a b := by
    intro a b
    constructor
    · intro h
      have h1 := hcls_mem a
      have h2 := hcls_mem b
      rw [h] at h1
      exact Rtrans _ _ _ h1 (Rsymm _ _ h2)
    · intro h
      have hset : Finset.univ.filter (Rel a) = Finset.univ.filter (Rel b) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hc => Rtrans _ _ _ (Rsymm _ _ h) hc, fun hc => Rtrans _ _ _ h hc⟩
      apply le_antisymm
      · exact Finset.min'_le _ _ (hset ▸ Finset.min'_mem (Finset.univ.filter (Rel b)) _)
      · exact Finset.min'_le _ _ (hset.symm ▸ Finset.min'_mem (Finset.univ.filter (Rel a)) _)
  -- limiting positions
  have hpos : ∀ a, ∃ y, Tendsto (fun n => pos N n a - pos N n (cls a)) (𝔘 : Filter ℕ) (𝓝 y) :=
    fun a => by
      obtain ⟨R, hR⟩ := hcls_mem a
      exact exists_tendsto_plane hR
  choose y hy using hpos
  have hyD : ∀ a b, cls a = cls b → Tendsto (fun n => D n a b) (𝔘 : Filter ℕ) (𝓝 ‖y a - y b‖) := by
    intro a b hc
    have := ((hy a).sub (hy b)).norm
    refine this.congr fun n => ?_
    simp only [D, hc]
    congr 1; abel
  have hsep : BlockPoint.Sep cls y := fun a b hc hab hyy => by
    have h1 := hyD a b hc
    rw [hyy, sub_self, norm_zero] at h1
    have h2 := ge_of_tendsto h1 (hDlow.mono fun n hn => hn a b hab)
    linarith [Real.exp_pos (-(2 * B' + 3))]
  -- limiting crossings
  have hτa : Antitone τ := fun a b hab => le_of_tendsto_of_tendsto (hτ b) (hτ a)
    ((eventually_base N).mono fun n hb => hb.tau_anti hab)
  have hcr : ∀ a, eigDesc (BlockPoint.mat cls ℓ y (τ a)) a = τ a := by
    intro a
    have hent : ∀ b c, Tendsto (fun n => ptMat N n (tau N n a) b c) (𝔘 : Filter ℕ)
        (𝓝 (BlockPoint.mat cls ℓ y (τ a) b c)) := by
      intro b c
      by_cases hbc : b = c
      · subst hbc
        simpa [ptMat, pointMatrix, BlockPoint.mat] using hℓ b
      · have he : ∀ n, ptMat N n (tau N n a) b c =
            besselK0 (Real.exp (tau N n a) * D n b c) := fun n => by
          simp [ptMat, pointMatrix, hbc, D]
        simp only [he]
        by_cases hc : cls b = cls c
        · have hm : BlockPoint.mat cls ℓ y (τ a) b c = besselK0 (Real.exp (τ a) * ‖y b - y c‖) := by
            simp [BlockPoint.mat, hbc, hc]
          rw [hm]
          have hy0 : 0 < ‖y b - y c‖ := norm_pos_iff.2 (sub_ne_zero.2 (hsep b c hc hbc))
          have hz : 0 < Real.exp (τ a) * ‖y b - y c‖ := mul_pos (Real.exp_pos _) hy0
          have hcont : ContinuousAt besselK0 (Real.exp (τ a) * ‖y b - y c‖) :=
            (hasDerivAt_besselK0 hz).continuousAt
          exact hcont.tendsto.comp
            (((Real.continuous_exp.tendsto _).comp (hτ a)).mul (hyD b c hc))
        · have hm : BlockPoint.mat cls ℓ y (τ a) b c = 0 := by simp [BlockPoint.mat, hbc, hc]
          rw [hm]
          have hnr : ¬ Rel b c := fun h => hc ((hcls b c).2 h)
          have hD := hfar b c hnr
          have hlog : Tendsto (fun n => Real.log (1 + 2 / D n b c)) (𝔘 : Filter ℕ) (𝓝 0) := by
            have h1 : Tendsto (fun n => 2 / D n b c) (𝔘 : Filter ℕ) (𝓝 0) :=
              tendsto_const_nhds.div_atTop hD
            have := ((Real.continuousAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).tendsto).comp
              (tendsto_const_nhds.add h1)
            simpa [Function.comp_def] using this
          refine squeeze_zero' ?_ ?_ hlog
          · filter_upwards [hD.eventually_ge_atTop 1] with n hn
            exact (besselK0_pos (mul_pos (Real.exp_pos _) (by linarith))).le
          · filter_upwards [hD.eventually_ge_atTop 1, eventually_base N] with n hn hb
            have hDp : 0 < D n b c := by linarith
            have ht0 := (hb.tau_mem a).1
            calc besselK0 (Real.exp (tau N n a) * D n b c) ≤ besselK0 (D n b c) := by
                  apply besselK0_antitoneOn hDp (mul_pos (Real.exp_pos _) hDp)
                  have : 1 ≤ Real.exp (tau N n a) := Real.one_le_exp ht0
                  calc D n b c = 1 * D n b c := (one_mul _).symm
                    _ ≤ Real.exp (tau N n a) * D n b c := mul_le_mul_of_nonneg_right this hDp.le
              _ ≤ Real.log (1 + 2 / D n b c) := besselK0_le_log hDp
    have hW : Tendsto (fun n => eigDesc (ptMat N n (tau N n a)) a) (𝔘 : Filter ℕ)
        (𝓝 (eigDesc (BlockPoint.mat cls ℓ y (τ a)) a)) := by
      have hsum : Tendsto (fun n => ∑ b, ∑ c, |ptMat N n (tau N n a) b c -
          BlockPoint.mat cls ℓ y (τ a) b c|) (𝔘 : Filter ℕ) (𝓝 0) := by
        have := tendsto_finsetSum (Finset.univ : Finset (Fin N.sites.card)) fun b _ =>
          tendsto_finsetSum (Finset.univ : Finset (Fin N.sites.card)) fun c _ =>
            ((hent b c).sub_const (BlockPoint.mat cls ℓ y (τ a) b c)).abs
        simpa using this
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
        (by simpa using hsum.const_mul (2 * (a : ℝ) + 1))
      rw [Real.norm_eq_abs]
      exact abs_eigDesc_sub_le (pointMatrix_isHermitian _ _ _)
        (BlockPoint.mat_isHermitian cls ℓ y _) a
    have hA : Tendsto (fun n => eigDesc (ptMat N n (tau N n a)) a - tau N n a) (𝔘 : Filter ℕ)
        (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [approx_cross ⟨B, hBn⟩ (ε / 2) (by positivity)] with n hn
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt (hn a) (by linarith)
    have := tendsto_nhds_unique (hW.sub (hτ a)) hA
    linarith
  -- every class is a singleton
  have hblock := BlockPoint.block_ineq ℓ hsep τ hτa hcr
  have hsingle : ∀ a b, a ≠ b → cls a ≠ cls b := fun a b hab hc => by
    have := hblock.2 ⟨a, b, hab, hc⟩
    linarith
  refine ⟨fun a b hab => ?_, ?_⟩
  · have hnr : ¬ Rel a b := fun h => hsingle a b hab ((hcls a b).2 h)
    exact (hfar a b hnr).congr' ((eventually_base N).mono fun n hb => hb.pos_dist a b)
  · have hdiagm : BlockPoint.mat cls ℓ y = fun _ => Matrix.diagonal ℓ := by
      funext θ
      ext a b
      by_cases h : a = b
      · subst h; simp [BlockPoint.mat]
      · simp [BlockPoint.mat, h, hsingle a b h]
    obtain ⟨σ, hσ⟩ := exists_perm_of_eigDesc_diagonal ℓ τ fun a => by
      have := hcr a
      rw [hdiagm] at this
      exact this
    refine ⟨σ, fun a => ?_⟩
    have := (hℓ (σ a)).sub (hτ a)
    rw [hσ a, sub_self] at this
    refine this.congr fun n => ?_
    simp only [ell, tau]
    ring

end NodeBounded

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

/-- **Large-width limit** (Section 6.2): the normalized logarithms have `𝔘`-limits satisfying the
hypotheses of `pinching_ineq`, and `Q / (rL) → Σ x − Σ l`. -/
theorem node_large_width (N : TreeNode C) (hL : Tendsto N.width (𝔘 : Filter ℕ) atTop) :
    ∃ (l x : Fin N.sites.card → ℝ) (d : Fin N.sites.card → Fin N.sites.card → ℝ),
      (∀ a, Tendsto (fun n => N.nl n a) (𝔘 : Filter ℕ) (𝓝 (l a))) ∧
      (∀ a, Tendsto (fun n => N.nx n a) (𝔘 : Filter ℕ) (𝓝 (x a))) ∧
      (∀ a b, Tendsto (fun n => N.nd n a b) (𝔘 : Filter ℕ) (𝓝 (d a b))) ∧
      (∀ a b, 0 ≤ d a b) ∧ (∀ a, d a a = 0) ∧ (∀ a b, d a b = d b a) ∧
      (∀ a b c, d a c ≤ max (d a b) (d b c)) ∧
      (∀ a, 0 ≤ l a ∧ l a ≤ 1) ∧ (∀ a, 0 ≤ x a ∧ x a ≤ 1) ∧ Monotone x ∧
      (∀ a, matEig (pinchMatrix l d (x a)) ((a : ℕ) + 1) = -x a) ∧
      Tendsto (fun n => N.Q n / (Exps.r (T.γ n) * N.width n)) (𝔘 : Filter ℕ)
        (𝓝 (∑ a, x a - ∑ a, l a)) := by
  refine ⟨NodeLimits.limL N, NodeLimits.limX N, NodeLimits.limD N, NodeLimits.tendsto_limL N hL,
    NodeLimits.tendsto_limX N hL, NodeLimits.tendsto_limD N hL, NodeLimits.limD_nonneg N hL,
    NodeLimits.limD_self N hL, NodeLimits.limD_comm N hL, NodeLimits.limD_ultra N hL,
    NodeLimits.limL_mem N hL, NodeLimits.limX_mem N hL, NodeLimits.limX_mono N hL, fun a => ?_,
    NodeLimits.Q_limit N hL⟩
  have h := NodeLimits.crossing N hL a
  have hP := Pinching.pinchMatrix_isHermitian (l := NodeLimits.limL N)
    (NodeLimits.limD_comm N hL) (NodeLimits.limX N a)
  rw [matEig_succ hP]
  simp only [NodeLimits.shiftMat] at h
  rw [eigDesc_add_smul_one hP _ (by simp)] at h
  linarith

/-- **Equality structure at a wide node**: if `Q ≤ o(rL)`, the limiting sorted separate and
coupled log roots agree and `d_ab ≥ max(l_a, l_b)` for `a ≠ b`. -/
theorem node_large_width_eq (N : TreeNode C) (hL : Tendsto N.width (𝔘 : Filter ℕ) atTop)
    (hQ : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), N.Q n ≤ ε * (Exps.r (T.γ n) * N.width n)) :
    ∃ (l x : Fin N.sites.card → ℝ) (d : Fin N.sites.card → Fin N.sites.card → ℝ),
      (∀ a, Tendsto (fun n => N.nl n a) (𝔘 : Filter ℕ) (𝓝 (l a))) ∧
      (∀ a, Tendsto (fun n => N.nx n a) (𝔘 : Filter ℕ) (𝓝 (x a))) ∧
      (∀ a b, Tendsto (fun n => N.nd n a b) (𝔘 : Filter ℕ) (𝓝 (d a b))) ∧
      Monotone x ∧ ∑ a, l a = ∑ a, x a ∧
      (∃ σ : Equiv.Perm (Fin N.sites.card), ∀ a, l (σ a) = x a) ∧
      ∀ a b, a ≠ b → max (l a) (l b) ≤ d a b := by
  obtain ⟨l, x, d, hl, hx, hd, hd0, hdd, hds, hult, hl1, hx1, hxm, hcross, hQlim⟩ :=
    node_large_width N hL
  have hpin := pinching_ineq l d hd0 hdd hds hult hl1 x hx1 hxm hcross
  have hle : ∑ a, x a - ∑ a, l a ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    refine le_of_tendsto hQlim ?_
    have hpos : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < Exps.r (T.γ n) * N.width n := by
      filter_upwards [hL.eventually_gt_atTop 0, eventually_of_mem (Ultrafilter.mem_coe.2
        (Filter.univ_mem)) fun n _ => T.γ_pos n] with n hn hγ
      exact mul_pos (by simp [Exps.r]; linarith) hn
    filter_upwards [hQ ε hε, hpos] with n hn hp
    rw [div_le_iff₀ hp, zero_add]; exact hn
  have heq : ∑ a, l a = ∑ a, x a := le_antisymm hpin.1 (by linarith)
  exact ⟨l, x, d, hl, hx, hd, hxm, heq, (hpin.2 heq).1, (hpin.2 heq).2⟩

/-- **Bounded-width limit** (Section 6.2): `liminf Q/r ≥ 0`; at equality every class of finite
limiting scaled distance is a singleton, so all scaled distances `K_* D_ab` diverge and the sorted
separate and coupled log roots agree to `o(1)`. -/
theorem node_bounded_width (N : TreeNode C)
    (hB : ∃ B : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), N.width n ≤ B) :
    (∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), -(ε * Exps.r (T.γ n)) ≤ N.Q n) ∧
      ((∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), N.Q n ≤ ε * Exps.r (T.γ n)) →
        (∀ a b, a ≠ b → Tendsto (fun n => N.bottom n * N.dist n a b) (𝔘 : Filter ℕ) atTop) ∧
        ∃ σ : Equiv.Perm (Fin N.sites.card), ∀ a,
          IsO1 fun n => Real.log (N.sep n (N.site (σ a))) - Real.log (N.root n ((a : ℕ) + 1))) := by
  exact ⟨NodeBounded.liminf_Q hB, fun hQ => NodeBounded.part_two hB hQ⟩

end LTFixedRank
