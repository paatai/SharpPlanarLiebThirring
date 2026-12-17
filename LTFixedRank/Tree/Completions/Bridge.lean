import LTFixedRank.Tree.Split.Node
import LTFixedRank.Tree.Terminal.Defs
import LTFixedRank.Tree.Completions.Node

/-!
# Bridge from a bounded-width tree node to the terminal comparison (paper §6.4, first paragraph)

A node `N` of the tree with bounded logarithmic width, together with its completion data
(the charge matrix `M = -diag f + [c] + E` of P17 in the variable `t = log u`), yields
`𝔘`-eventually a `TerminalHyp` in `K_*` units (`K_* = H_{|G|}`, `z ↦ z + log K_*`,
`ℓ_i = log(p_i/K_*)`, `D_ij = K_* |x_i - x_j|`, `Z = {log(H_k/K_*)}`).

The completion record `NodeCompletion` lists what is needed from P17, in physical units:
analyticity on a strip about the window, realness and symmetry, `f_i(log p_i) = 0`, slopes
`1 + o(1)`, bounded curvature, `c_ik = (1 + o(1)) K(e^t D_ik)` on the real window and
`|c| ≤ K (1 + K₀(e^{Re z} D_ik))` on the strip, the physical column bound
`|E_ik(z)| ≤ K γ W_i(z) W_k(z)` on the interior strip `{lo + 1/2 < re z < hi - 1/2}`
(`W` = `ShallowCells.colWeightC`), the inertia identification of nullities with root
multiplicities, and the strict crossing. The terminal column bound `E_col` is the physical one
transported to `K_*` units (`e^{re z + log K_*} |x_i - x_k| = e^{re z} D_ik`).
-/

open MeasureTheory Filter Topology Metric Complex
open scoped Matrix

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

/-- The strip `{lo < re z < hi, |im z| < β}` about the node window. -/
def nodeStrip (N : TreeNode C) (β : ℝ) (n : ℕ) : Set ℂ :=
  {z | N.hyp.lo n < z.re ∧ z.re < N.hyp.hi n ∧ |z.im| < β}

/-- The interior strip `{lo + 1/2 < re z < hi - 1/2, |im z| < β}`. -/
def innerNodeStrip (N : TreeNode C) (β : ℝ) (n : ℕ) : Set ℂ :=
  {z | N.hyp.lo n + 1 / 2 < z.re ∧ z.re < N.hyp.hi n - 1 / 2 ∧ |z.im| < β}

/-- Completion data of a node (supplied by P17), in the variable `t = log u`. -/
structure NodeCompletion (N : TreeNode C) where
  f : ℕ → Fin F.q → ℂ → ℂ
  c : ℕ → Fin F.q → Fin F.q → ℂ → ℂ
  E : ℕ → Fin F.q → Fin F.q → ℂ → ℂ
  β : ℝ
  β_pos : 0 < β
  K : ℝ
  an : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ N.sites, ∀ k ∈ N.sites,
    DifferentiableOn ℂ (f n i) (nodeStrip N β n) ∧ DifferentiableOn ℂ (c n i k) (nodeStrip N β n) ∧
      DifferentiableOn ℂ (E n i k) (nodeStrip N β n)
  c_symm : ∀ n i k, c n i k = c n k i
  E_symm : ∀ n i k, E n i k = E n k i
  real : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ N.sites, ∀ k ∈ N.sites, ∀ t : ℝ,
    (t : ℂ) ∈ nodeStrip N β n → (f n i t).im = 0 ∧ (c n i k t).im = 0 ∧ (E n i k t).im = 0
  f_zero : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ N.sites, f n i (Real.log (N.sep n i)) = 0
  f_slope : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ N.sites, ∀ t : ℝ,
    (t : ℂ) ∈ nodeStrip N β n → ‖deriv (f n i) t - 1‖ ≤ ε
  f_curv : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ N.sites, ∀ z ∈ nodeStrip N β n,
    ‖deriv (deriv (f n i)) z‖ ≤ K
  c_close : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ N.sites, ∀ k ∈ N.sites, i ≠ k → ∀ t : ℝ,
    (t : ℂ) ∈ nodeStrip N β n →
      ‖c n i k t - besselK0 (Real.exp t * ‖C.x n i - C.x n k‖)‖ ≤
        ε * besselK0 (Real.exp t * ‖C.x n i - C.x n k‖)
  /-- strip bound for `c` (the window reaches far below `K_*`, where `K₀(e^t D)` is large) -/
  c_bdd : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ N.sites, ∀ k ∈ N.sites, i ≠ k → ∀ z ∈ nodeStrip N β n,
    ‖c n i k z‖ ≤ K * (1 + besselK0 (Real.exp z.re * ‖C.x n i - C.x n k‖))
  /-- physical column bound for `E` on the interior strip -/
  E_col : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ N.sites, ∀ k ∈ N.sites, ∀ z ∈ innerNodeStrip N β n,
    ‖E n i k z‖ ≤ K * T.γ n * C.colWeightC n N.sites K i z * C.colWeightC n N.sites K k z
  /-- the coupled roots are ordered within the root interval `[K_*, H]` -/
  root_mem : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k ∈ Finset.Icc 1 N.sites.card,
    N.root n N.sites.card ≤ N.root n k ∧ N.root n k ≤ N.root n 1
  /-- every separate root lies in the root interval `[K_*, H]` -/
  sep_mem : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ N.sites,
    N.root n N.sites.card ≤ N.sep n i ∧ N.sep n i ≤ N.root n 1
  /-- inertia: at a real point of the window the nullity of the restricted charge matrix is the
  multiplicity of `t` among the logarithmic coupled roots -/
  null_eq : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t : ℝ, (t : ℂ) ∈ nodeStrip N β n →
    chargeNullity (fun i => f n (N.sites.orderEmbOfFin rfl i))
      (fun i k => c n (N.sites.orderEmbOfFin rfl i) (N.sites.orderEmbOfFin rfl k))
      (fun i k => E n (N.sites.orderEmbOfFin rfl i) (N.sites.orderEmbOfFin rfl k)) t =
      ((Finset.Icc 1 N.sites.card).filter fun k => Real.log (N.root n k) = t).card
  /-- strict crossing direction on the kernels -/
  cross : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k ∈ Finset.Icc 1 N.sites.card, ∀ v : Fin N.sites.card → ℂ,
    let M := chargeMatrix (fun i => f n (N.sites.orderEmbOfFin rfl i))
      (fun i k => c n (N.sites.orderEmbOfFin rfl i) (N.sites.orderEmbOfFin rfl k))
      (fun i k => E n (N.sites.orderEmbOfFin rfl i) (N.sites.orderEmbOfFin rfl k))
    M (Real.log (N.root n k)) *ᵥ v = 0 → v ≠ 0 →
      (star v ⬝ᵥ (matDeriv M (Real.log (N.root n k)) *ᵥ v)).re < 0

namespace NodeCompletion

variable {N : TreeNode C} (P : NodeCompletion N)

/-- `log K_*`, `K_* = H_{|G|}` the smallest coupled root. -/
def logKstar (n : ℕ) : ℝ := Real.log (N.root n N.sites.card)

/-- The site embedding `Fin |G| ↪ Fin q`. -/
def site (i : Fin N.sites.card) : Fin F.q := N.sites.orderEmbOfFin rfl i

/-- Terminal data in `K_*` units. -/
def ℓT (n : ℕ) (i : Fin N.sites.card) : ℝ := Real.log (N.sep n (site i)) - logKstar (N := N) n
def DT (n : ℕ) (i k : Fin N.sites.card) : ℝ :=
  N.root n N.sites.card * ‖C.x n (site i) - C.x n (site k)‖
def fT (n : ℕ) (i : Fin N.sites.card) (z : ℂ) : ℂ := P.f n (site i) (z + logKstar (N := N) n)
def cT (n : ℕ) (i k : Fin N.sites.card) (z : ℂ) : ℂ :=
  P.c n (site i) (site k) (z + logKstar (N := N) n)
def ET (n : ℕ) (i k : Fin N.sites.card) (z : ℂ) : ℂ :=
  P.E n (site i) (site k) (z + logKstar (N := N) n)
def ZT (n : ℕ) : Finset ℝ :=
  (Finset.Icc 1 N.sites.card).image fun k => Real.log (N.root n k) - logKstar (N := N) n

end NodeCompletion

namespace NodeCompletion

variable {N : TreeNode C}

lemma sum_erase_site (g : Fin F.q → ℝ) (i : Fin N.sites.card) :
    ∑ a ∈ N.sites.erase (site (N := N) i), g a =
      ∑ k ∈ Finset.univ.erase i, g (site (N := N) k) := by
  have hmap := Finset.map_orderEmbOfFin_univ N.sites (rfl : N.sites.card = N.sites.card)
  conv_lhs => rw [← hmap]
  rw [show site (N := N) i = (N.sites.orderEmbOfFin rfl).toEmbedding i from rfl,
    ← Finset.map_erase, Finset.sum_map]
  rfl

lemma deriv_shift (g : ℂ → ℂ) (L : ℝ) (z : ℂ) :
    deriv (fun w => g (w + L)) z = deriv g (z + L) := deriv_comp_add_const g (L : ℂ) z

lemma deriv2_shift (g : ℂ → ℂ) (L : ℝ) (z : ℂ) :
    deriv (deriv (fun w => g (w + L))) z = deriv (deriv g) (z + L) := by
  have : deriv (fun w => g (w + L)) = fun w => deriv g (w + L) := funext fun w => deriv_shift g L w
  rw [this]; exact deriv_comp_add_const (deriv g) (L : ℂ) z

lemma matDeriv_shift {m : ℕ} (M : ℂ → Matrix (Fin m) (Fin m) ℂ) (L : ℝ) (z : ℂ) :
    matDeriv (fun w => M (w + L)) z = matDeriv M (z + L) := by
  ext i j
  simp only [matDeriv, Matrix.of_apply]
  exact deriv_comp_add_const (fun w => M w i j) (L : ℂ) z

end NodeCompletion

open NodeCompletion

/-- **The bridge.** A node of bounded width with completion data yields, for every `ε > 0`,
`𝔘`-eventually a `TerminalHyp` in `K_*` units, with constants `B, β, C` independent of `ε`
(`B = |lim_𝔘 width| + 1/8`, so that the shifted terminal strip lies in the interior strip). -/
theorem terminalHyp_of_node (N : TreeNode C) (P : NodeCompletion N) (hwidth : IsBdd N.width)
    (hsep : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ N.sites, ∀ k ∈ N.sites, i ≠ k →
      1 ≤ N.root n N.sites.card * ‖C.x n i - C.x n k‖) :
    ∃ B > 0, ∃ β > 0, β ≤ 1 ∧ ∃ Cc ≥ 1, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      TerminalHyp B β Cc ε (T.γ n) (ℓT (N := N) n) (DT (N := N) n) (P.fT n) (P.cT n) (P.ET n)
        (ZT (N := N) n) := by
  classical
  -- the limit width and the constants
  set w := ulim N.width
  have hw := hwidth.tendsto_ulim
  have hev_w : ∀ᶠ n in (𝔘 : Filter ℕ), |N.width n - w| < 1 / 64 := by
    have := (Metric.tendsto_nhds.1 hw) (1 / 64) (by norm_num)
    filter_upwards [this] with n hn
    rwa [Real.dist_eq] at hn
  set B := |w| + 1 / 8
  have hB : 0 < B := by positivity
  set β := min (1 / 64) (P.β / 2)
  have hβ : 0 < β := lt_min (by norm_num) (half_pos P.β_pos)
  have hβ16 : β ≤ 1 / 64 := min_le_left _ _
  have hβP : β ≤ P.β / 2 := min_le_right _ _
  set K' := max P.K 1
  have hK' : 1 ≤ K' := le_max_right _ _
  set Kb := 1 + besselK0 (Real.exp (-1))
  have hKb : 1 ≤ Kb := by have := besselK0_pos (Real.exp_pos (-1)); simp only [Kb]; linarith
  have hexpB1 : 1 ≤ Real.exp (B + 1) := Real.one_le_exp (by linarith)
  set Cc := max 1 (max (K' * Kb) (K' * Real.exp (B + 1)))
  have hCc1 : 1 ≤ Cc := le_max_left _ _
  have hCcKb : K' * Kb ≤ Cc := (le_max_left _ _).trans (le_max_right _ _)
  have hCcB : K' * Real.exp (B + 1) ≤ Cc := (le_max_right _ _).trans (le_max_right _ _)
  have hKC : K' ≤ Cc := (le_mul_of_one_le_right (by linarith) hexpB1).trans hCcB
  refine ⟨B, hB, β, hβ, by linarith, Cc, hCc1, fun ε hε => ?_⟩
  filter_upwards [P.an, P.real, P.f_zero, P.f_slope ε hε, P.f_curv, P.c_close ε hε, P.c_bdd,
    P.E_col, P.root_mem, P.sep_mem, P.null_eq, P.cross, hsep,
    N.hyp.window, N.hyp.root_pos, N.hyp.sep_pos, hev_w] with n han hreal hfz hfs hfc hcc hcb
    hEc hrm hsm hnull hcross hsp hwin hrp hspos hwn
  set L := logKstar (N := N) n
  -- the strip containment
  have hcont : 1 ≤ N.sites.card → ∀ z : ℂ, -(2 * β) < z.re → z.re < B + 2 * β → |z.im| ≤ β →
      z + (L : ℂ) ∈ nodeStrip N P.β n := by
    intro hcard z hz1 hz2 hz3
    have hpK := hrp N.sites.card hcard le_rfl
    have hp1 := hrp 1 le_rfl hcard
    have hk1 := (hrm 1 (Finset.mem_Icc.2 ⟨le_rfl, hcard⟩)).1
    have hwd : N.width n = Real.log (N.root n 1) - L := by
      simp only [TreeNode.width, L, logKstar]; rw [Real.log_div hp1.ne' hpK.ne']
    have hwd0 : 0 ≤ N.width n := by rw [hwd]; simp only [L, logKstar]; linarith [Real.log_le_log hpK hk1]
    have habs : |w| ≤ |N.width n - w| + N.width n := by
      have h := abs_add_le (w - N.width n) (N.width n)
      rw [sub_add_cancel, abs_sub_comm, abs_of_nonneg hwd0] at h
      exact h
    refine ⟨?_, ?_, ?_⟩
    · simp only [Complex.add_re, Complex.ofReal_re]
      have := hwin.1; simp only [L, logKstar]; linarith
    · simp only [Complex.add_re, Complex.ofReal_re]
      have h2 := hwin.2
      have : z.re + L < N.hyp.hi n := by
        simp only [B] at hz2
        have : 2 * Real.log (N.root n 1) - L + 1 = L + 2 * N.width n + 1 := by rw [hwd]; ring
        simp only [L, logKstar] at this ⊢
        linarith
      exact this
    · simp only [Complex.add_im, Complex.ofReal_im, add_zero]
      linarith [P.β_pos]
  have hinner : 1 ≤ N.sites.card → ∀ z ∈ termStrip B β, z + (L : ℂ) ∈ innerNodeStrip N P.β n := by
    intro hcard z hz
    obtain ⟨hz1, hz2, hz3⟩ := hz
    have hpK := hrp N.sites.card hcard le_rfl
    have hp1 := hrp 1 le_rfl hcard
    have hk1 := (hrm 1 (Finset.mem_Icc.2 ⟨le_rfl, hcard⟩)).1
    have hwd : N.width n = Real.log (N.root n 1) - L := by
      simp only [TreeNode.width, L, logKstar]; rw [Real.log_div hp1.ne' hpK.ne']
    have hwd0 : 0 ≤ N.width n := by rw [hwd]; simp only [L, logKstar]; linarith [Real.log_le_log hpK hk1]
    have habs : |w| ≤ |N.width n - w| + N.width n := by
      have h := abs_add_le (w - N.width n) (N.width n)
      rw [sub_add_cancel, abs_sub_comm, abs_of_nonneg hwd0] at h
      exact h
    refine ⟨?_, ?_, ?_⟩
    · simp only [Complex.add_re, Complex.ofReal_re]
      have := hwin.1; simp only [L, logKstar]; linarith
    · simp only [Complex.add_re, Complex.ofReal_re]
      have h2 := hwin.2
      simp only [B] at hz2
      have : 2 * Real.log (N.root n 1) - L + 1 = L + 2 * N.width n + 1 := by rw [hwd]; ring
      simp only [L, logKstar] at this ⊢
      linarith
    · simp only [Complex.add_im, Complex.ofReal_im, add_zero]
      linarith [P.β_pos]
  have hstrip : 1 ≤ N.sites.card → ∀ z ∈ termStrip B β, z + (L : ℂ) ∈ nodeStrip N P.β n := by
    intro hcard z hz
    obtain ⟨h1, h2, h3⟩ := hz
    exact hcont hcard z (by linarith) (by linarith) h3.le
  -- abbreviations
  set f' : Fin N.sites.card → ℂ → ℂ := fun i => P.f n (site (N := N) i)
  set c' : Fin N.sites.card → Fin N.sites.card → ℂ → ℂ :=
    fun i k => P.c n (site (N := N) i) (site (N := N) k)
  set E' : Fin N.sites.card → Fin N.sites.card → ℂ → ℂ :=
    fun i k => P.E n (site (N := N) i) (site (N := N) k)
  have hsite : ∀ i : Fin N.sites.card, site (N := N) i ∈ N.sites := fun i =>
    Finset.orderEmbOfFin_mem N.sites rfl i
  have hsite_ne : ∀ i k : Fin N.sites.card, i ≠ k → site (N := N) i ≠ site (N := N) k :=
    fun i k h h' => h ((N.sites.orderEmbOfFin rfl).injective h')
  have hcardi : ∀ i : Fin N.sites.card, 1 ≤ N.sites.card := fun i => Nat.one_le_iff_ne_zero.2
    (fun h => (Fin.pos i).ne' h)
  have hreal' : ∀ (t : ℝ), 1 ≤ N.sites.card → (t : ℂ) ∈ termStrip B β →
      (((t + L : ℝ)) : ℂ) ∈ nodeStrip N P.β n := fun t hc ht => by
    rw [Complex.ofReal_add]; exact hstrip hc _ ht
  have hshift : ∀ {g : ℂ → ℂ}, 1 ≤ N.sites.card → DifferentiableOn ℂ g (nodeStrip N P.β n) →
      DifferentiableOn ℂ (fun z => g (z + L)) (termStrip B β) := fun hc hg =>
    hg.comp (differentiableOn_id.add_const _) (fun z hz => hstrip hc z hz)
  have hexpL : 1 ≤ N.sites.card → Real.exp L = N.root n N.sites.card := fun hc => by
    simp only [L, logKstar]; exact Real.exp_log (hrp _ hc le_rfl)
  -- the argument identity `e^{t + L} |x_i - x_k| = e^t D_ik`
  have harg : ∀ (i k : Fin N.sites.card) (t : ℝ), Real.exp (t + L) *
      ‖C.x n (site (N := N) i) - C.x n (site (N := N) k)‖ = Real.exp t * DT (N := N) n i k := by
    intro i k t
    rw [Real.exp_add, hexpL (hcardi i)]; simp only [DT]; ring
  have hwB : ∀ k ∈ Finset.Icc 1 N.sites.card, Real.log (N.root n k) - L ≤ B := by
    intro k hk
    have hc : 1 ≤ N.sites.card := (Finset.mem_Icc.1 hk).1.trans (Finset.mem_Icc.1 hk).2
    have hpk := hrp k (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2
    have hp1 := hrp 1 le_rfl hc
    have hpK := hrp N.sites.card hc le_rfl
    have h1 := Real.log_le_log hpk (hrm k hk).2
    have hwd : N.width n = Real.log (N.root n 1) - L := by
      simp only [TreeNode.width, L, logKstar]; rw [Real.log_div hp1.ne' hpK.ne']
    have : N.width n < |w| + 1 / 8 := by
      have := (abs_lt.1 hwn).2; linarith [le_abs_self w]
    simp only [B]; linarith
  refine
    { ell_mem := fun i => ?_
      D_symm := fun i k => by simp only [DT]; rw [norm_sub_rev]
      f_an := fun i => hshift (hcardi i) (han _ (hsite i) _ (hsite i)).1
      f_real := fun i t ht => by
        have := (hreal _ (hsite i) _ (hsite i) (t + L) (hreal' t (hcardi i) ht)).1
        rw [Complex.ofReal_add] at this; exact this
      f_zero := fun i => by
        have := hfz _ (hsite i)
        unfold NodeCompletion.fT NodeCompletion.ℓT; push_cast; rw [sub_add_cancel]; exact this
      f_slope := fun i t ht => by
        unfold NodeCompletion.fT; rw [deriv_shift]
        have := hfs _ (hsite i) (t + L) (hreal' t (hcardi i) ht)
        rw [Complex.ofReal_add] at this; exact this
      f_curv := fun i z hz => by
        unfold NodeCompletion.fT; rw [deriv2_shift]
        exact (hfc _ (hsite i) _ (hstrip (hcardi i) z hz)).trans
          ((le_max_left _ _).trans ((le_mul_of_one_le_right (by linarith) hKb).trans hCcKb))
      c_an := fun i k => hshift (hcardi i) (han _ (hsite i) _ (hsite k)).2.1
      c_symm := fun i k => by unfold NodeCompletion.cT; rw [P.c_symm]
      c_real := fun i k t ht => by
        have := (hreal _ (hsite i) _ (hsite k) (t + L) (hreal' t (hcardi i) ht)).2.1
        rw [Complex.ofReal_add] at this; exact this
      c_bdd := fun i k hik z hz => ?_
      c_close := fun i k hik t ht => by
        have := hcc _ (hsite i) _ (hsite k) (hsite_ne i k hik) (t + L) (hreal' t (hcardi i) ht)
        rw [Complex.ofReal_add, harg] at this; exact this
      E_an := fun i k => hshift (hcardi i) (han _ (hsite i) _ (hsite k)).2.2
      E_symm := fun i k => by unfold NodeCompletion.ET; rw [P.E_symm]
      E_real := fun i k t ht => by
        have := (hreal _ (hsite i) _ (hsite k) (t + L) (hreal' t (hcardi i) ht)).2.2
        rw [Complex.ofReal_add] at this; exact this
      E_col := fun i k z hz => ?_
      Z_mem := fun t ht => ?_
      Z_null := fun t ht => ?_
      Z_sum := ?_
      Z_cross := fun t ht v hv hv0 => ?_ }
  · -- ell_mem
    obtain ⟨h1, h2⟩ := hsm _ (hsite i)
    have hc := hcardi i
    have hpK := hrp N.sites.card hc le_rfl
    have hp := lt_of_lt_of_le hpK h1
    unfold NodeCompletion.ℓT
    refine ⟨?_, ?_⟩
    · simp only [L, logKstar] at *; linarith [Real.log_le_log hpK h1]
    · have := hwB 1 (Finset.mem_Icc.2 ⟨le_rfl, hc⟩)
      have := Real.log_le_log hp h2
      linarith
  · -- c_bdd
    have hb := hcb _ (hsite i) _ (hsite k) (hsite_ne i k hik) _ (hstrip (hcardi i) z hz)
    have hre : (z + (L : ℂ)).re = z.re + L := by simp
    rw [hre, harg] at hb
    unfold NodeCompletion.cT
    have hD1 : 1 ≤ DT (N := N) n i k := hsp _ (hsite i) _ (hsite k) (hsite_ne i k hik)
    have hz1 : -1 ≤ z.re := by have := hz.1; linarith
    have harg1 : Real.exp (-1) ≤ Real.exp z.re * DT (N := N) n i k := by
      calc Real.exp (-1) = Real.exp (-1) * 1 := (mul_one _).symm
        _ ≤ Real.exp z.re * DT (N := N) n i k :=
          mul_le_mul (Real.exp_le_exp.2 hz1) hD1 zero_le_one (Real.exp_pos _).le
    have hK0 : besselK0 (Real.exp z.re * DT (N := N) n i k) ≤ besselK0 (Real.exp (-1)) :=
      besselK0_antitoneOn (Real.exp_pos _) (lt_of_lt_of_le (Real.exp_pos _) harg1) harg1
    have hpos : 0 ≤ 1 + besselK0 (Real.exp z.re * DT (N := N) n i k) := by
      have := besselK0_nonneg (Real.exp z.re * DT (N := N) n i k); linarith
    calc ‖P.c n (site i) (site k) (z + ↑L)‖
        ≤ P.K * (1 + besselK0 (Real.exp z.re * DT (N := N) n i k)) := hb
      _ ≤ K' * Kb := mul_le_mul (le_max_left _ _) (by simp only [Kb]; linarith) hpos (by linarith)
      _ ≤ Cc := hCcKb
  · -- E_col
    have hc := hcardi i
    have hγ := T.γ_pos n
    have hre : (z + (L : ℂ)).re = z.re + L := by simp
    have him : (z + (L : ℂ)).im = z.im := by simp
    have hexpB : Real.exp z.re ≤ Real.exp (B + 1) :=
      Real.exp_le_exp.2 (by have := hz.2.1; linarith)
    have hW : ∀ i', 0 ≤ C.colWeightC n N.sites P.K (site (N := N) i') (z + L) := fun i' =>
      Finset.sum_nonneg fun a _ => mul_nonneg (besselK0_nonneg _) (Real.exp_pos _).le
    have hW' : ∀ i', 0 ≤ colW (DT (N := N) n) Cc i' z := fun i' =>
      Finset.sum_nonneg fun a _ => mul_nonneg (besselK0_nonneg _) (Real.exp_pos _).le
    have hcolT : ∀ i' : Fin N.sites.card,
        C.colWeightC n N.sites P.K (site (N := N) i') (z + L) ≤ colW (DT (N := N) n) Cc i' z := by
      intro i'
      unfold ShallowCells.colWeightC ShallowCells.dist
      rw [sum_erase_site (fun a => besselK0 (Real.exp (z + (L : ℂ)).re *
          ‖C.x n (site (N := N) i') - C.x n a‖) * Real.exp (P.K * (1 + Real.exp (z + (L : ℂ)).re *
          ‖C.x n (site (N := N) i') - C.x n a‖) * |(z + (L : ℂ)).im|)) i', colW]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [hre, him, harg]
      have hD0 : 0 ≤ DT (N := N) n i' a := mul_nonneg (hrp _ hc le_rfl).le (norm_nonneg _)
      have hED : 0 ≤ Real.exp z.re * DT (N := N) n i' a := mul_nonneg (Real.exp_pos _).le hD0
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))) (besselK0_nonneg _)
      have h2 := mul_le_mul_of_nonneg_right hexpB hD0
      calc P.K * (1 + Real.exp z.re * DT (N := N) n i' a)
          ≤ K' * (1 + Real.exp z.re * DT (N := N) n i' a) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
        _ ≤ K' * (Real.exp (B + 1) * (1 + DT (N := N) n i' a)) :=
            mul_le_mul_of_nonneg_left (by rw [mul_add, mul_one]; linarith) (by linarith)
        _ ≤ Cc * (1 + DT (N := N) n i' a) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hCcB (by linarith)
    have hE := hEc _ (hsite i) _ (hsite k) _ (hinner hc z hz)
    unfold NodeCompletion.ET
    calc ‖P.E n (site i) (site k) (z + ↑L)‖
        ≤ P.K * T.γ n * C.colWeightC n N.sites P.K (site (N := N) i) (z + L) *
            C.colWeightC n N.sites P.K (site (N := N) k) (z + L) := hE
      _ = P.K * (T.γ n * C.colWeightC n N.sites P.K (site (N := N) i) (z + L) *
            C.colWeightC n N.sites P.K (site (N := N) k) (z + L)) := by ring
      _ ≤ Cc * (T.γ n * colW (DT (N := N) n) Cc i z * colW (DT (N := N) n) Cc k z) :=
          mul_le_mul ((le_max_left _ _).trans hKC)
            (mul_le_mul (mul_le_mul_of_nonneg_left (hcolT i) hγ.le) (hcolT k) (hW k)
              (mul_nonneg hγ.le (hW' i)))
            (mul_nonneg (mul_nonneg hγ.le (hW i)) (hW k)) (by linarith)
      _ = Cc * T.γ n * colW (DT (N := N) n) Cc i z * colW (DT (N := N) n) Cc k z := by ring
  · -- Z_mem
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
    have hc : 1 ≤ N.sites.card := (Finset.mem_Icc.1 hk).1.trans (Finset.mem_Icc.1 hk).2
    have hpK := hrp N.sites.card hc le_rfl
    refine ⟨?_, hwB k hk⟩
    have := Real.log_le_log hpK (hrm k hk).1
    simp only [L, logKstar]; linarith
  · -- Z_null
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
    have hc : 1 ≤ N.sites.card := (Finset.mem_Icc.1 hk).1.trans (Finset.mem_Icc.1 hk).2
    have hZ := (show ∀ k ∈ Finset.Icc 1 N.sites.card, 0 ≤ Real.log (N.root n k) - L ∧
        Real.log (N.root n k) - L ≤ B from fun k hk => by
      have hc : 1 ≤ N.sites.card := (Finset.mem_Icc.1 hk).1.trans (Finset.mem_Icc.1 hk).2
      have hpK := hrp N.sites.card hc le_rfl
      refine ⟨?_, hwB k hk⟩
      have := Real.log_le_log hpK (hrm k hk).1
      simp only [L, logKstar]; linarith) k hk
    have hmem : (((Real.log (N.root n k) - L + L : ℝ)) : ℂ) ∈ nodeStrip N P.β n := by
      rw [Complex.ofReal_add]
      exact hcont hc _ (by simp; linarith) (by simp; linarith) (by simp; linarith)
    have h := hnull _ hmem
    rw [Complex.ofReal_add] at h
    change 1 ≤ chargeNullity f' c' E' (((Real.log (N.root n k) - L : ℝ) : ℂ) + (L : ℂ))
    exact (Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨hk, by ring⟩⟩).trans_eq h.symm
  · -- Z_sum
    have hZ : ∀ k ∈ Finset.Icc 1 N.sites.card, (((Real.log (N.root n k) - L + L : ℝ)) : ℂ) ∈
        nodeStrip N P.β n := fun k hk => by
      have hc : 1 ≤ N.sites.card := (Finset.mem_Icc.1 hk).1.trans (Finset.mem_Icc.1 hk).2
      have hpK := hrp N.sites.card hc le_rfl
      have h0 : 0 ≤ Real.log (N.root n k) - L := by
        have := Real.log_le_log hpK (hrm k hk).1; simp only [L, logKstar]; linarith
      have h1 := hwB k hk
      rw [Complex.ofReal_add]
      exact hcont hc _ (by simp; linarith) (by simp; linarith) (by simp; linarith)
    unfold NodeCompletion.ZT
    set g : ℕ → ℝ := fun k => Real.log (N.root n k) - L
    calc ∑ t ∈ (Finset.Icc 1 N.sites.card).image g,
          chargeNullity (P.fT n) (P.cT n) (P.ET n) (t : ℂ)
        = ∑ t ∈ (Finset.Icc 1 N.sites.card).image g,
            ((Finset.Icc 1 N.sites.card).filter fun k' => g k' = t).card := by
          refine Finset.sum_congr rfl fun t ht => ?_
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
          have h := hnull _ (hZ k hk)
          rw [Complex.ofReal_add] at h
          refine h.trans ?_
          congr 1
          refine Finset.filter_congr fun k' _ => ?_
          simp only [g]
          constructor <;> intro h' <;> linarith
      _ = (Finset.Icc 1 N.sites.card).card := (Finset.card_eq_sum_card_image g _).symm
      _ = N.sites.card := by simp
  · -- Z_cross
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
    have ht' : ((Real.log (N.root n k) : ℝ) : ℂ) = ((Real.log (N.root n k) - L : ℝ) : ℂ) + (L : ℂ) := by
      push_cast; ring
    have h := hcross k hk v
    dsimp only at h
    rw [ht'] at h
    have hv' : chargeMatrix f' c' E' (((Real.log (N.root n k) - L : ℝ) : ℂ) + (L : ℂ)) *ᵥ v = 0 := hv
    have := h hv' hv0
    have hM : chargeMatrix (P.fT n) (P.cT n) (P.ET n) = fun z => chargeMatrix f' c' E' (z + L) := rfl
    rw [hM, matDeriv_shift]
    exact this

end LTFixedRank
