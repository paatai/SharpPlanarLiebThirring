import LTFixedRank.Tree.Termination.Terminal
import LTFixedRank.Tree.Termination.Match
import LTFixedRank.Tree.Completions.Endpoints
import LTFixedRank.Tree.Completions.Node
import LTFixedRank.Tree.Termination.Margin

/-!
# Matching on the terminal frontier

Paper, Section 6.5, third paragraph. On a terminal frontier every separate-root change and every
coupled change is `o(r)`: the separate changes telescope to `Q_top - Σ Q(N) - (coupled) = o(r)`
and each is at least `-o(r)` because the cumulative shifts are `o(1)`. Since all powers tend to
one, the log changes are `o(1)`: every separate root of a terminal node agrees with the top
separate root, and every coupled root with the top root of its rank, up to a factor `e^{o(1)}`.
-/

open Filter Topology

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F} {P₀ : TreeNode C}

namespace Frontier

variable (Fr : Frontier P₀)

/-- The separate changes telescope. -/
theorem sep_changes_eq (n : ℕ) :
    ∑ c, ∑ i ∈ (Fr.node c).sites,
        (P₀.sep n i ^ Exps.r (T.γ n) - (Fr.node c).sep n i ^ Exps.r (T.γ n)) =
      P₀.Q n - ∑ c, (Fr.node c).Q n - coupSum P₀ Fr.node Fr.off n := by
  set r := Exps.r (T.γ n)
  have h1 := Fr.sum_sites (fun i => P₀.sep n i ^ r)
  have h2 := Fr.tile (fun k => P₀.root n k ^ r)
  simp only [TreeNode.Q, coupSum, Finset.sum_sub_distrib, Fr.top_univ] at h1 h2 ⊢
  rw [h1, ← h2]
  ring

variable {Fr}

theorem shift_tendsto (hQ₀ : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), P₀.Q n ≤ ε * Exps.r (T.γ n))
    (hB : ∀ c, ∃ B : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), (Fr.node c).width n ≤ B) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, Fr.shift n i ≤ ε := by
  intro ε hε
  filter_upwards [Fr.terminal_small hQ₀ hB ε hε, Fr.shift_paid, Fr.shift_nonneg] with n h1 h2 h3 i
  have hr := r_pos (T := T) n
  have hle : Fr.shift n i ≤ ∑ i, Fr.shift n i :=
    Finset.single_le_sum (fun i _ => h3 i) (Finset.mem_univ i)
  have : Exps.r (T.γ n) * Fr.shift n i ≤ ε * Exps.r (T.γ n) := by nlinarith [h1.1]
  nlinarith

theorem rpow_le_of_le_mul_exp {a b s r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (h : a ≤ b * Real.exp s) : a ^ r ≤ b ^ r * Real.exp (r * s) := by
  calc a ^ r ≤ (b * Real.exp s) ^ r := Real.rpow_le_rpow ha h hr
    _ = b ^ r * Real.exp (r * s) := by
      rw [Real.mul_rpow hb (Real.exp_pos _).le, ← Real.exp_mul, mul_comm s r]

/-- Each separate change is `o(r)`. -/
theorem sep_change_small (hQ₀ : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), P₀.Q n ≤ ε * Exps.r (T.γ n))
    (hB : ∀ c, ∃ B : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), (Fr.node c).width n ≤ B)
    (hsep : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, P₀.sep n i ^ Exps.r (T.γ n) ≤ 2) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c, ∀ i ∈ (Fr.node c).sites,
      |P₀.sep n i ^ Exps.r (T.γ n) - (Fr.node c).sep n i ^ Exps.r (T.γ n)| ≤
        ε * Exps.r (T.γ n) := by
  intro ε hε
  set k : ℝ := ((Fintype.card Fr.ι : ℕ) : ℝ)
  set ε' := ε / (4 * (F.q + 2))
  have hε' : 0 < ε' := div_pos hε (by positivity)
  have hcs : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c, ∀ i ∈ (Fr.node c).sites, 0 < (Fr.node c).sep n i :=
    Filter.eventually_all.2 fun c => (Fr.node c).hyp.sep_pos
  filter_upwards [Fr.terminal_small hQ₀ hB ε' hε', Fr.sep_chain, Fr.shift_paid, Fr.shift_nonneg,
    Fr.top_sep_pos, hcs, hsep, shift_tendsto hQ₀ hB 1 one_pos, hQ₀ ε' hε', Fr.coup_nonneg,
    T.γ_lim (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with n hsmall hch hpaid hsh hP hcs hsep hσ1 hq hcp hγ
  have hr := r_pos (T := T) n
  set r := Exps.r (T.γ n)
  have hr1 : r ≤ 1 := by
    simp only [r, Exps.r]; have : T.γ n < 1 / 2 := hγ; linarith
  -- lower bound of each change
  have hlow : ∀ c, ∀ i ∈ (Fr.node c).sites,
      -(4 * (r * Fr.shift n i)) ≤ P₀.sep n i ^ r - (Fr.node c).sep n i ^ r := by
    intro c i hi
    have h1 := rpow_le_of_le_mul_exp (hcs c i hi).le (hP i).le (hsh i) hr.le (hch c i hi)
    have hx : |r * Fr.shift n i| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg hr.le (hsh i))]
      nlinarith [hσ1 i, hsh i]
    have h2 := Real.abs_exp_sub_one_le hx
    rw [abs_of_nonneg (mul_nonneg hr.le (hsh i))] at h2
    have h3 := (abs_le.1 h2).2
    have h4 : 0 ≤ P₀.sep n i ^ r := Real.rpow_nonneg (hP i).le _
    have h6 : 0 ≤ Real.exp (r * Fr.shift n i) - 1 := by
      have := Real.one_le_exp (mul_nonneg hr.le (hsh i)); linarith
    have h5 : P₀.sep n i ^ r * (Real.exp (r * Fr.shift n i) - 1) ≤ 2 * (2 * (r * Fr.shift n i)) :=
      mul_le_mul (hsep i) h3 h6 (by norm_num)
    have e : P₀.sep n i ^ r * Real.exp (r * Fr.shift n i) =
        P₀.sep n i ^ r + P₀.sep n i ^ r * (Real.exp (r * Fr.shift n i) - 1) := by ring
    linarith
  have hsum := Fr.sep_changes_eq n
  have hSs : r * ∑ i, Fr.shift n i ≤ ε' * r := by nlinarith [hsmall.1]
  have hQs : ∀ c, -(ε' * r) ≤ (Fr.node c).Q n := fun c => (abs_le.1 (hsmall.2.2 c)).1
  have hSQ : -(k * (ε' * r)) ≤ ∑ c, (Fr.node c).Q n := by
    have := Finset.sum_le_sum (s := Finset.univ) fun c _ => hQs c
    simpa [Finset.sum_neg_distrib, k] using this
  have hk : k ≤ F.q := by simp only [k]; exact_mod_cast Fr.card_le
  -- the total of the shifted changes
  have hnn : ∀ c, ∀ i ∈ (Fr.node c).sites,
      0 ≤ P₀.sep n i ^ r - (Fr.node c).sep n i ^ r + 4 * (r * Fr.shift n i) := fun c i hi => by
    linarith [hlow c i hi]
  have htot : ∑ c, ∑ i ∈ (Fr.node c).sites,
      (P₀.sep n i ^ r - (Fr.node c).sep n i ^ r + 4 * (r * Fr.shift n i)) =
      (P₀.Q n - ∑ c, (Fr.node c).Q n - coupSum P₀ Fr.node Fr.off n) +
        4 * (r * ∑ i, Fr.shift n i) := by
    rw [← hsum]
    simp only [Finset.sum_add_distrib]
    congr 1
    rw [Fr.sum_sites (fun i => 4 * (r * Fr.shift n i)), ← Finset.mul_sum, ← Finset.mul_sum]
  intro c i hi
  have hone : P₀.sep n i ^ r - (Fr.node c).sep n i ^ r + 4 * (r * Fr.shift n i) ≤
      ∑ c, ∑ i ∈ (Fr.node c).sites,
        (P₀.sep n i ^ r - (Fr.node c).sep n i ^ r + 4 * (r * Fr.shift n i)) := by
    refine le_trans ?_ (Finset.single_le_sum (fun c _ => Finset.sum_nonneg (hnn c))
      (Finset.mem_univ c))
    exact Finset.single_le_sum (hnn c) hi
  have hσi : r * Fr.shift n i ≤ ε' * r := by
    have : Fr.shift n i ≤ ∑ i, Fr.shift n i :=
      Finset.single_le_sum (fun i _ => hsh i) (Finset.mem_univ i)
    nlinarith
  have hε'r : 0 ≤ ε' * r := by positivity
  have hεeq : ε * r = 4 * (F.q + 2) * (ε' * r) := by simp only [ε']; field_simp
  rw [abs_le]
  constructor
  · nlinarith [hlow c i hi]
  · rw [htot] at hone
    have h1 : k * (ε' * r) ≤ (F.q : ℝ) * (ε' * r) := mul_le_mul_of_nonneg_right hk hε'r
    have h2 : (F.q : ℝ) * (ε' * r) + 5 * (ε' * r) ≤ ε * r := by
      rw [hεeq]; nlinarith [Nat.cast_nonneg (α := ℝ) F.q]
    have h3 : 0 ≤ 4 * (r * Fr.shift n i) := by have := hsh i; positivity
    linarith

theorem ratio_tendsto_one {x y : ℕ → ℝ} (hx : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < x n)
    (hy : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < y n)
    (h : Tendsto (fun n => Real.log (x n) - Real.log (y n)) (𝔘 : Filter ℕ) (𝓝 0)) :
    Tendsto (fun n => x n / y n) (𝔘 : Filter ℕ) (𝓝 1) := by
  have := (Real.continuous_exp.tendsto 0).comp h
  rw [Real.exp_zero] at this
  refine this.congr' ?_
  filter_upwards [hx, hy] with n h1 h2
  simp only [Function.comp_def]
  rw [← Real.log_div h1.ne' h2.ne', Real.exp_log (div_pos h1 h2)]

theorem r_tendsto : Tendsto (fun n => Exps.r (T.γ n)) (𝔘 : Filter ℕ) (𝓝 0) := by
  have := T.γ_lim.const_mul 2
  simpa [Exps.r] using this

/-- The separate root of every terminal node agrees with the top separate root. -/
theorem sep_ratio (hQ₀ : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), P₀.Q n ≤ ε * Exps.r (T.γ n))
    (hB : ∀ c, ∃ B : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), (Fr.node c).width n ≤ B)
    (hsepr : ∀ i, Tendsto (fun n => P₀.sep n i ^ Exps.r (T.γ n)) (𝔘 : Filter ℕ) (𝓝 1))
    (c : Fr.ι) (i : Fin F.q) (hi : i ∈ (Fr.node c).sites) :
    Tendsto (fun n => P₀.sep n i / (Fr.node c).sep n i) (𝔘 : Filter ℕ) (𝓝 1) := by
  have hsep2 : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, P₀.sep n i ^ Exps.r (T.γ n) ≤ 2 :=
    Filter.eventually_all.2 fun i => (hsepr i).eventually (ge_mem_nhds (by norm_num))
  have hx : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < P₀.sep n i := by
    filter_upwards [Fr.top_sep_pos] with n h; exact h i
  have hy : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < (Fr.node c).sep n i := by
    filter_upwards [(Fr.node c).hyp.sep_pos] with n h; exact h i hi
  refine ratio_tendsto_one hx hy (log_sub_tendsto_of_small hx hy (fun n => r_pos n) r_tendsto
    (hsepr i) fun ε hε => ?_)
  filter_upwards [sep_change_small hQ₀ hB hsep2 ε hε] with n h
  exact h c i hi

/-- The coupled roots of every terminal node agree with the top roots of their ranks. -/
theorem root_ratio (hQ₀ : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), P₀.Q n ≤ ε * Exps.r (T.γ n))
    (hB : ∀ c, ∃ B : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), (Fr.node c).width n ≤ B)
    (hrootr : ∀ k, 1 ≤ k → k ≤ P₀.sites.card →
      Tendsto (fun n => P₀.root n k ^ Exps.r (T.γ n)) (𝔘 : Filter ℕ) (𝓝 1))
    (c : Fr.ι) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ (Fr.node c).sites.card) :
    Tendsto (fun n => (Fr.node c).root n k / P₀.root n (Fr.off c + k)) (𝔘 : Filter ℕ)
      (𝓝 1) := by
  have hle := Fr.off_le c
  have hx : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < P₀.root n (Fr.off c + k) := by
    filter_upwards [P₀.hyp.root_pos] with n h; exact h _ (by omega) (by omega)
  have hy : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < (Fr.node c).root n k := by
    filter_upwards [(Fr.node c).hyp.root_pos] with n h; exact h k hk1 hk2
  have hlog := log_sub_tendsto_of_small hx hy (fun n => r_pos n) r_tendsto
    (hrootr _ (by omega) (by omega)) fun ε hε => by
      filter_upwards [Fr.terminal_small hQ₀ hB ε hε, Fr.root_ge, P₀.hyp.root_pos]
        with n h1 h2 h3
      have hterm := term_le_coupSum Fr.node Fr.off n Fr.off_le h2 h3 c k
        (Finset.mem_Icc.2 ⟨hk1, hk2⟩)
      have h0 := Real.rpow_le_rpow (h3 _ (by omega) (by omega)).le (h2 c k hk1 hk2)
        (r_pos (T := T) n).le
      rw [abs_le]; constructor <;> linarith [h1.2.1]
  have := ratio_tendsto_one hx hy hlog
  have h' := this.inv₀ one_ne_zero
  rw [inv_one] at h'
  refine h'.congr' ?_
  filter_upwards [hx, hy] with n h1 h2
  rw [inv_div]

/-- The fast root recorded at a split agrees with the top root of its rank. -/
theorem Rf_ratio (hQ₀ : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), P₀.Q n ≤ ε * Exps.r (T.γ n))
    (hB : ∀ c, ∃ B : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), (Fr.node c).width n ≤ B)
    (hrootr : ∀ k, 1 ≤ k → k ≤ P₀.sites.card →
      Tendsto (fun n => P₀.root n k ^ Exps.r (T.γ n)) (𝔘 : Filter ℕ) (𝓝 1))
    (i k : Fin F.q) (hik : Fr.slow i k) :
    Tendsto (fun n => Fr.Rf n i k / P₀.root n (Fr.ρf i k)) (𝔘 : Filter ℕ) (𝓝 1) := by
  obtain ⟨c, hc⟩ := Fr.cover i
  have h1 := Fr.ρf_ge i k hik c hc
  have h2 := Fr.ρf_le i k hik
  have hcard : 1 ≤ (Fr.node c).sites.card := Finset.card_pos.2 (Fr.nonempty c)
  have hx : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < P₀.root n (Fr.ρf i k) := by
    filter_upwards [P₀.hyp.root_pos] with n h; exact h _ (by omega) h2
  have hy : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < Fr.Rf n i k := by
    filter_upwards [hx, Fr.Rf_ge i k hik] with n h h'; linarith [h'.1]
  have hlog := log_sub_tendsto_of_small hx hy (fun n => r_pos n) r_tendsto
    (hrootr _ (by omega) h2) fun ε hε => by
      filter_upwards [Fr.terminal_small hQ₀ hB ε hε, Fr.Rf_ge i k hik, hx] with n h1 h2 h3
      have h0 := Real.rpow_le_rpow h3.le h2.1 (r_pos (T := T) n).le
      rw [abs_le]; constructor <;> linarith [h1.2.1, h2.2]
  have := ratio_tendsto_one hx hy hlog
  have h' := this.inv₀ one_ne_zero
  rw [inv_one] at h'
  refine h'.congr' ?_
  filter_upwards [hx, hy] with n h1 h2
  rw [inv_div]

theorem same_node_of_not_slow {i k : Fin F.q} (h1 : ¬ Fr.slow i k) (h2 : ¬ Fr.slow k i) {c : Fr.ι}
    (hi : i ∈ (Fr.node c).sites) : k ∈ (Fr.node c).sites := by
  obtain ⟨c', hk⟩ := Fr.cover k
  by_cases hcc : c = c'
  · exact hcc ▸ hk
  · exact absurd (Fr.slow_sepd c c' hcc i hi k hk) (by tauto)

/-- Ranks of distinct nodes are disjoint. -/
theorem rank_ne {c c' : Fr.ι} (hcc : c ≠ c') {a a' : ℕ} (ha : a < (Fr.node c).sites.card)
    (ha' : a' < (Fr.node c').sites.card) : Fr.off c + a ≠ Fr.off c' + a' := by
  intro heq
  classical
  set ρ := Fr.off c + a + 1
  have ht := Fr.tile (fun k => if k = ρ then (1 : ℝ) else 0)
  have hρ : ρ ∈ Finset.Icc 1 P₀.sites.card := by
    rw [Finset.mem_Icc]; have := Fr.off_le c; omega
  rw [Finset.sum_ite_eq' _ ρ, if_pos hρ] at ht
  have hnn : ∀ c'', 0 ≤ ∑ k ∈ Finset.Icc 1 (Fr.node c'').sites.card,
      (if Fr.off c'' + k = ρ then (1 : ℝ) else 0) :=
    fun c'' => Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num
  have h1 : (1 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (Fr.node c).sites.card,
      (if Fr.off c + k = ρ then (1 : ℝ) else 0) := by
    have := Finset.single_le_sum (f := fun k => if Fr.off c + k = ρ then (1 : ℝ) else 0)
      (fun k _ => by split_ifs <;> norm_num) (Finset.mem_Icc.2 ⟨Nat.le_add_left 1 a, ha⟩)
    simpa [ρ, add_assoc] using this
  have h2 : (1 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (Fr.node c').sites.card,
      (if Fr.off c' + k = ρ then (1 : ℝ) else 0) := by
    have := Finset.single_le_sum (f := fun k => if Fr.off c' + k = ρ then (1 : ℝ) else 0)
      (fun k _ => by split_ifs <;> norm_num) (Finset.mem_Icc.2 ⟨Nat.le_add_left 1 a', ha'⟩)
    have e : Fr.off c' + (a' + 1) = ρ := by simp only [ρ]; omega
    simpa [e] using this
  have h3 : ∑ c'' ∈ ({c, c'} : Finset Fr.ι), ∑ k ∈ Finset.Icc 1 (Fr.node c'').sites.card,
      (if Fr.off c'' + k = ρ then (1 : ℝ) else 0) ≤
      ∑ c'', ∑ k ∈ Finset.Icc 1 (Fr.node c'').sites.card,
        (if Fr.off c'' + k = ρ then (1 : ℝ) else 0) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c'' _ _ => hnn c''
  rw [Finset.sum_pair hcc] at h3
  linarith

end Frontier

theorem besselK0_sq_antitone {w z : ℝ} (hw : 0 < w) (hwz : w ≤ z) :
    besselK0 z ^ 2 ≤ besselK0 w ^ 2 := by
  have hz : 0 < z := hw.trans_le hwz
  have h1 := besselK0_antitoneOn (Set.mem_Ioi.2 hw) (Set.mem_Ioi.2 hz) hwz
  have h0 : 0 ≤ besselK0 z := le_trans (by positivity) (exp_neg_two_mul_le_besselK0 hz)
  exact pow_le_pow_left₀ h0 h1 2

/-- A singleton node has no deficit: its separate and coupled roots coincide. -/
theorem node_singleton (N : TreeNode C) (h1 : N.sites.card = 1) :
    ∀ᶠ n in (𝔘 : Filter ℕ), 0 ≤ N.Q n := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
  filter_upwards [N.sep_mem_rootInterval] with n h
  have hmem : i ∈ N.sites := by rw [hi]; exact Finset.mem_singleton_self i
  obtain ⟨h2, h3⟩ := h i hmem
  rw [h1] at h2
  have he : N.sep n i = N.root n 1 := le_antisymm h3 h2
  simp only [TreeNode.Q, hi, Finset.sum_singleton, Finset.card_singleton, Finset.Icc_self, he,
    sub_self, le_refl]

/-! ### Ranks of the sites on a terminal frontier -/

namespace Frontier

variable (Fr : Frontier P₀) (σ : ∀ c, Equiv.Perm (Fin (Fr.node c).sites.card))

/-- The node of the frontier containing a site. -/
def nodeOf (i : Fin F.q) : Fr.ι := (Fr.cover i).choose

theorem mem_nodeOf (i : Fin F.q) : i ∈ (Fr.node (Fr.nodeOf i)).sites := (Fr.cover i).choose_spec

theorem nodeOf_eq {i : Fin F.q} {c : Fr.ι} (h : i ∈ (Fr.node c).sites) : Fr.nodeOf i = c := by
  by_contra hne
  exact Finset.disjoint_left.1 (Fr.disjoint hne) (Fr.mem_nodeOf i) h

/-- The position of a site in its node. -/
def idx (i : Fin F.q) : Fin (Fr.node (Fr.nodeOf i)).sites.card :=
  ((Fr.node (Fr.nodeOf i)).sites.orderIsoOfFin rfl).symm ⟨i, Fr.mem_nodeOf i⟩

theorem site_idx (i : Fin F.q) : (Fr.node (Fr.nodeOf i)).site (Fr.idx i) = i := by
  simp only [TreeNode.site, idx]
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

/-- The matched coupled rank (`0`-based within the node) of a site. -/
def aI (i : Fin F.q) : Fin (Fr.node (Fr.nodeOf i)).sites.card := (σ (Fr.nodeOf i)).symm (Fr.idx i)

theorem site_σ_aI (i : Fin F.q) :
    (Fr.node (Fr.nodeOf i)).site (σ (Fr.nodeOf i) (Fr.aI σ i)) = i := by
  simp only [aI, Equiv.apply_symm_apply, site_idx]

/-- The top rank (`0`-based) matched with a site. -/
def rk (i : Fin F.q) : ℕ := Fr.off (Fr.nodeOf i) + Fr.aI σ i

theorem rk_lt (i : Fin F.q) : Fr.rk σ i < F.q := by
  have h1 := Fr.off_le (Fr.nodeOf i)
  have h2 := (Fr.aI σ i).2
  have h3 : P₀.sites.card = F.q := by rw [Fr.top_univ, Finset.card_univ, Fintype.card_fin]
  simp only [rk]; omega

theorem site_σ_aI' {i : Fin F.q} {c : Fr.ι} (h : Fr.nodeOf i = c) :
    (Fr.node c).site (σ c ⟨(Fr.aI σ i : ℕ), h ▸ (Fr.aI σ i).2⟩) = i := by
  subst h; exact Fr.site_σ_aI σ i

theorem rk_injective : Function.Injective (Fr.rk σ) := by
  intro i i' h
  by_cases hc : Fr.nodeOf i = Fr.nodeOf i'
  · have h1 : ((Fr.aI σ i : ℕ)) = (Fr.aI σ i' : ℕ) := by
      have h' := h; simp only [rk] at h'
      have := congrArg Fr.off hc; omega
    have e1 := Fr.site_σ_aI' σ hc
    have e2 := Fr.site_σ_aI' σ (rfl : Fr.nodeOf i' = Fr.nodeOf i')
    refine e1.symm.trans (Eq.trans ?_ e2)
    exact congrArg (fun x => (Fr.node (Fr.nodeOf i')).site (σ (Fr.nodeOf i') x)) (Fin.ext h1)
  · exact absurd h (Fr.rank_ne hc (Fr.aI σ i).2 (Fr.aI σ i').2)

section speeds

variable {Fr}
variable (hQ₀ : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), P₀.Q n ≤ ε * Exps.r (T.γ n))
  (hB : ∀ c, ∃ B : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), (Fr.node c).width n ≤ B)
  (hrootr : ∀ k, 1 ≤ k → k ≤ P₀.sites.card →
    Tendsto (fun n => P₀.root n k ^ Exps.r (T.γ n)) (𝔘 : Filter ℕ) (𝓝 1))
  (hanti : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k k', 1 ≤ k → k ≤ k' → k' ≤ P₀.sites.card →
    P₀.root n k' ≤ P₀.root n k)

include hQ₀ hB hrootr hanti in
/-- Separated pairs: the top roots of the slower block are negligible against those of the
faster block. -/
theorem slow_ratio {i k : Fin F.q} (hik : Fr.slow i k) {ρ ρ' : ℕ} (hρ1 : 1 ≤ ρ)
    (hρ : ρ ≤ Fr.ρf i k) (hρ' : Fr.ρs i k ≤ ρ') (hρ'q : ρ' ≤ P₀.sites.card) :
    Tendsto (fun n => P₀.root n ρ' / P₀.root n ρ) (𝔘 : Filter ℕ) (𝓝 0) := by
  have h1 := Fr.R_ratio i k hik
  have h2 := Rf_ratio hQ₀ hB hrootr i k hik
  have hf := Fr.ρf_le i k hik
  have hs := Fr.ρs_pos i k hik
  have hlim := h1.mul h2
  rw [zero_mul] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [P₀.hyp.root_pos] with n h
    exact div_nonneg (h _ (by omega) hρ'q).le (h _ hρ1 (by omega)).le
  · filter_upwards [P₀.hyp.root_pos, hanti, Fr.Rs_ge i k hik, Fr.Rf_ge i k hik] with n hpos ha hRs hRf
    have hpρ := hpos _ hρ1 (by omega)
    have hpf := hpos _ (by omega) hf
    have hRf0 : 0 < Fr.Rf n i k := hpf.trans_le hRf.1
    have e1 : P₀.root n ρ' ≤ Fr.Rs n i k := (ha _ _ hs hρ' hρ'q).trans hRs
    have e2 : P₀.root n (Fr.ρf i k) ≤ P₀.root n ρ := ha _ _ hρ1 hρ hf
    have hRs0 : 0 ≤ Fr.Rs n i k := (hpos _ hs (by omega)).le.trans hRs
    rw [div_le_iff₀ hpρ]
    calc P₀.root n ρ' ≤ Fr.Rs n i k := e1
      _ = Fr.Rs n i k / Fr.Rf n i k * (Fr.Rf n i k / P₀.root n (Fr.ρf i k)) *
          P₀.root n (Fr.ρf i k) := by field_simp
      _ ≤ Fr.Rs n i k / Fr.Rf n i k * (Fr.Rf n i k / P₀.root n (Fr.ρf i k)) *
          P₀.root n ρ := by
        have : 0 ≤ Fr.Rs n i k / Fr.Rf n i k * (Fr.Rf n i k / P₀.root n (Fr.ρf i k)) := by
          positivity
        exact mul_le_mul_of_nonneg_left e2 this

include hQ₀ hB hrootr in
/-- Within a terminal node the top roots of its block are comparable. -/
theorem block_comparable (c : Fr.ι) : ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in (𝔘 : Filter ℕ),
    P₀.root n (Fr.off c + 1) ≤ A * P₀.root n (Fr.off c + (Fr.node c).sites.card) := by
  obtain ⟨B, hB'⟩ := hB c
  have hcard : 1 ≤ (Fr.node c).sites.card := Finset.card_pos.2 (Fr.nonempty c)
  have h1 := root_ratio hQ₀ hB hrootr c 1 le_rfl hcard
  have h2 := root_ratio hQ₀ hB hrootr c _ hcard le_rfl
  refine ⟨4 * Real.exp B, by positivity, ?_⟩
  filter_upwards [h1.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    h2.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)), hB', P₀.hyp.root_pos,
    (Fr.node c).hyp.root_pos] with n e1 e2 hw hp hr
  have hle := Fr.off_le c
  have p1 := hp (Fr.off c + 1) (by omega) (by omega)
  have p2 := hp (Fr.off c + (Fr.node c).sites.card) (by omega) (by omega)
  have r1 := hr 1 le_rfl hcard
  have r2 := hr _ hcard le_rfl
  rw [lt_div_iff₀ p1] at e1
  rw [div_lt_iff₀ p2] at e2
  have hw' : (Fr.node c).root n 1 ≤ Real.exp B * (Fr.node c).root n (Fr.node c).sites.card := by
    have := (Real.log_le_iff_le_exp (div_pos r1 r2)).1 hw
    rwa [div_le_iff₀ r2] at this
  have hexp := Real.exp_pos B
  nlinarith

end speeds

section matched

variable {Fr σ}
variable (hQ₀ : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), P₀.Q n ≤ ε * Exps.r (T.γ n))
  (hB : ∀ c, ∃ B : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), (Fr.node c).width n ≤ B)
  (hsepr : ∀ i, Tendsto (fun n => P₀.sep n i ^ Exps.r (T.γ n)) (𝔘 : Filter ℕ) (𝓝 1))
  (hrootr : ∀ k, 1 ≤ k → k ≤ P₀.sites.card →
    Tendsto (fun n => P₀.root n k ^ Exps.r (T.γ n)) (𝔘 : Filter ℕ) (𝓝 1))
  (hσ : ∀ c a, Tendsto (fun n => Real.log ((Fr.node c).sep n ((Fr.node c).site (σ c a))) -
    Real.log ((Fr.node c).root n ((a : ℕ) + 1))) (𝔘 : Filter ℕ) (𝓝 0))

include hQ₀ hB hsepr hrootr hσ in
/-- Matching: every top separate root agrees with the top root of its rank. -/
theorem sep_rank_ratio (i : Fin F.q) :
    Tendsto (fun n => P₀.sep n i / P₀.root n (Fr.rk σ i + 1)) (𝔘 : Filter ℕ) (𝓝 1) := by
  set c := Fr.nodeOf i
  have hi := Fr.mem_nodeOf i
  have h1 := sep_ratio hQ₀ hB hsepr c i hi
  have hcard : (Fr.aI σ i : ℕ) < (Fr.node c).sites.card := (Fr.aI σ i).2
  have h3 := root_ratio hQ₀ hB hrootr c ((Fr.aI σ i : ℕ) + 1) (by omega) (by omega)
  have h2 : Tendsto (fun n => (Fr.node c).sep n i / (Fr.node c).root n ((Fr.aI σ i : ℕ) + 1))
      (𝔘 : Filter ℕ) (𝓝 1) := by
    have := hσ c (Fr.aI σ i)
    rw [Fr.site_σ_aI σ i] at this
    refine ratio_tendsto_one ?_ ?_ this
    · filter_upwards [(Fr.node c).hyp.sep_pos] with n h; exact h i hi
    · filter_upwards [(Fr.node c).hyp.root_pos] with n h; exact h _ (by omega) (by omega)
  have := (h1.mul h2).mul h3
  rw [one_mul, one_mul] at this
  refine this.congr' ?_
  filter_upwards [(Fr.node c).hyp.sep_pos, (Fr.node c).hyp.root_pos] with n hs hr
  have hs' := hs i hi
  have hr' := hr ((Fr.aI σ i : ℕ) + 1) (by omega) (by omega)
  simp only [rk, add_assoc]
  field_simp
  rfl

end matched

end Frontier

/-! ### The tree core from a terminal frontier -/

theorem sum_Icc_one_eq_sum_fin (f : ℕ → ℝ) (q : ℕ) :
    ∑ k ∈ Finset.Icc 1 q, f k = ∑ i : Fin q, f ((i : ℕ) + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Fin.sum_univ_castSucc]
    simp

/-- The account of the tree from the top node: run the recursion to a terminal frontier, match
the terminal nodes, and read off the speeds, marks and gains. -/
theorem treeCore_of_top (P₀ : TreeNode C) (hP : P₀.sites = Finset.univ)
    (hsep : ∀ n i, P₀.sep n i = C.sepRoot n i)
    (hroot : ∀ n (i : Fin F.q), P₀.root n ((i : ℕ) + 1) = F.a n i)
    (hQ₀ : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), P₀.Q n ≤ ε * Exps.r (T.γ n))
    (hsepr : ∀ i, Tendsto (fun n => P₀.sep n i ^ Exps.r (T.γ n)) (𝔘 : Filter ℕ) (𝓝 1))
    (hrootr : ∀ k, 1 ≤ k → k ≤ P₀.sites.card →
      Tendsto (fun n => P₀.root n k ^ Exps.r (T.γ n)) (𝔘 : Filter ℕ) (𝓝 1)) :
    Nonempty (TreeCore C) := by
  classical
  have hcardP : P₀.sites.card = F.q := by rw [hP, Finset.card_univ, Fintype.card_fin]
  have hanti : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k k', 1 ≤ k → k ≤ k' → k' ≤ P₀.sites.card →
      P₀.root n k' ≤ P₀.root n k := by
    refine Eventually.of_forall fun n k k' hk hkk hk' => ?_
    rw [hcardP] at hk'
    have e1 := hroot n ⟨k - 1, by omega⟩
    have e2 := hroot n ⟨k' - 1, by omega⟩
    simp only [show k - 1 + 1 = k by omega, show k' - 1 + 1 = k' by omega] at e1 e2
    rw [e1, e2]
    exact F.a_antitone n (Fin.mk_le_mk.2 (by omega))
  obtain ⟨Fr, hB⟩ := Frontier.exists_terminal hQ₀ (Frontier.init hP)
  -- the matching inside every terminal node
  have hQc : ∀ c, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), (Fr.node c).Q n ≤ ε * Exps.r (T.γ n) :=
    fun c ε hε => by
      filter_upwards [Fr.terminal_small hQ₀ hB ε hε] with n h
      exact (abs_le.1 (h.2.2 c)).2
  have hnbw := fun c => (node_bounded_width (Fr.node c) (hB c)).2 (hQc c)
  choose σ hσ using fun c => (hnbw c).2
  -- the margins of the nontrivial terminal nodes
  have hmarg : ∀ c, ∃ κ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), 2 ≤ (Fr.node c).sites.card →
      κ * Exps.r (T.γ n) * ∑ i ∈ (Fr.node c).sites, ∑ k ∈ (Fr.node c).sites.erase i,
        besselK0 ((Fr.node c).sep n i * ‖C.x n i - C.x n k‖) ^ 2 ≤ (Fr.node c).Q n := by
    intro c
    by_cases h2 : 2 ≤ (Fr.node c).sites.card
    · obtain ⟨κ, hκ, h⟩ := node_margin (Fr.node c) h2 (hB c) (hnbw c).1
      exact ⟨κ, hκ, by filter_upwards [h] with n hn _; exact hn⟩
    · exact ⟨1, one_pos, Eventually.of_forall fun n h => absurd h h2⟩
  choose κ hκ hκm using hmarg
  -- ranks and the matching permutation
  have hinj : Function.Injective (fun i => (⟨Fr.rk σ i, Fr.rk_lt σ i⟩ : Fin F.q)) :=
    fun i i' h => Fr.rk_injective σ (congrArg Fin.val h)
  let π : Equiv.Perm (Fin F.q) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
  have hπ : ∀ i, ((π i : Fin F.q) : ℕ) = Fr.rk σ i := fun i => rfl
  have haπ : ∀ n i, F.a n (π i) = P₀.root n (Fr.rk σ i + 1) := fun n i => by
    rw [← hroot n (π i), hπ]
  have hcard1 : ∀ c, 1 ≤ (Fr.node c).sites.card := fun c => Finset.card_pos.2 (Fr.nonempty c)
  have hoffq : ∀ c, Fr.off c + (Fr.node c).sites.card ≤ F.q := fun c => by
    have := Fr.off_le c; rw [hcardP] at this; exact this
  let last : Fr.ι → Fin F.q := fun c =>
    ⟨Fr.off c + (Fr.node c).sites.card - 1, by have := hoffq c; have := hcard1 c; omega⟩
  have hlastR : ∀ n c, F.a n (last c) = P₀.root n (Fr.off c + (Fr.node c).sites.card) := by
    intro n c
    rw [← hroot n (last c)]
    congr 1
    have := hcard1 c
    simp only [last]; omega
  have hrk_le : ∀ i, Fr.rk σ i + 1 ≤ Fr.off (Fr.nodeOf i) + (Fr.node (Fr.nodeOf i)).sites.card :=
    fun i => by have := (Fr.aI σ i).2; simp only [Frontier.rk]; omega
  have hrk_ge : ∀ i, Fr.off (Fr.nodeOf i) + 1 ≤ Fr.rk σ i + 1 :=
    fun i => by simp only [Frontier.rk]; omega
  let v : ℕ → Fin F.q → ℝ := fun n i => F.a n (last (Fr.nodeOf i))
  have hvR : ∀ n i, v n i = P₀.root n (Fr.off (Fr.nodeOf i) + (Fr.node (Fr.nodeOf i)).sites.card) :=
    fun n i => hlastR n _
  have hv_le : ∀ n i, F.h n ≤ v n i ∧ v n i ≤ F.a n (π i) := fun n i =>
    ⟨F.h_le_a n _, F.a_antitone n (Fin.mk_le_mk.2 (by
      have := hrk_le i; have := hcard1 (Fr.nodeOf i); show Fr.rk σ i ≤ _; omega))⟩
  -- gains
  let mrg : Fr.ι → ℕ → ℝ := fun c n => if 2 ≤ (Fr.node c).sites.card then
    κ c * Exps.r (T.γ n) * ∑ i ∈ (Fr.node c).sites, ∑ k ∈ (Fr.node c).sites.erase i,
      besselK0 ((Fr.node c).sep n i * ‖C.x n i - C.x n k‖) ^ 2 else 0
  have hmrg0 : ∀ n c, 0 ≤ mrg c n := fun n c => by
    simp only [mrg]; split_ifs
    · have := hκ c; have := r_pos (T := T) n; positivity
    · exact le_rfl
  have hmrgQ : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c, mrg c n ≤ (Fr.node c).Q n := by
    have h1 := Filter.eventually_all.2 hκm
    have h2 : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c, (Fr.node c).sites.card < 2 → 0 ≤ (Fr.node c).Q n :=
      Filter.eventually_all.2 fun c => by
        by_cases h : (Fr.node c).sites.card < 2
        · filter_upwards [node_singleton (Fr.node c) (by have := hcard1 c; omega)] with n hn _
          exact hn
        · exact Eventually.of_forall fun n h' => absurd h' h
    filter_upwards [h1, h2] with n h1 h2 c
    simp only [mrg]; split_ifs with h
    · exact h1 c h
    · exact h2 c (by omega)
  let S : ℕ → ℝ := fun n => Fr.gain n + ∑ c, mrg c n
  have hSm : ∀ n, 0 ≤ ∑ c, mrg c n := fun n => Finset.sum_nonneg fun c _ => hmrg0 n c
  have hQ₀eq : ∀ n, P₀.Q n = ∑ i, C.sepRoot n i ^ Exps.r (T.γ n) -
      ∑ i, F.a n i ^ Exps.r (T.γ n) := by
    intro n
    simp only [TreeNode.Q, hcardP]
    rw [hP]
    simp only [hsep]
    congr 1
    rw [sum_Icc_one_eq_sum_fin]
    simp only [hroot]
  have htotal : ∀ᶠ n in (𝔘 : Filter ℕ),
      S n / 2 ≤ ∑ i, C.sepRoot n i ^ Exps.r (T.γ n) - ∑ i, F.a n i ^ Exps.r (T.γ n) ∧
        Exps.r (T.γ n) * ∑ i, Fr.shift n i ≤ S n / 4 := by
    filter_upwards [Fr.budget, Fr.coup_nonneg, hmrgQ, Fr.shift_paid] with n hb hc hm hp
    rw [← hQ₀eq]
    have : ∑ c, mrg c n ≤ ∑ c, (Fr.node c).Q n := Finset.sum_le_sum fun c _ => hm c
    have := hSm n
    constructor <;> simp only [S] <;> linarith
  -- the width of the top node is `B`
  have hjq : F.m + 1 + (F.q - 1) = j := by have := F.m_add_q; have := F.one_le_q; omega
  have hk1 : ∀ n, 0 < T.k n (F.m + 1) := fun n =>
    (T.k_top_pos n (by have := F.m_add_q; have := F.one_le_q; omega)).trans_le
      (T.k_antitone n (by omega) (by have := F.m_add_q; have := F.one_le_q; omega))
  have hW : ∀ n, P₀.width n = F.B n := by
    intro n
    have e1 := hroot n ⟨0, F.one_le_q⟩
    have e2 := hroot n ⟨F.q - 1, by have := F.one_le_q; omega⟩
    simp only [Nat.zero_add] at e1
    simp only [show F.q - 1 + 1 = F.q by have := F.one_le_q; omega] at e2
    have ha0 : F.a n ⟨0, F.one_le_q⟩ = 1 := by
      simp only [FinalStage.a, Nat.add_zero]; exact div_self (hk1 n).ne'
    have hah : F.a n ⟨F.q - 1, by have := F.one_le_q; omega⟩ = F.h n := by
      simp only [FinalStage.a, FinalStage.h, hjq]
    simp only [TreeNode.width, FinalStage.B, hcardP, e1, e2, ha0, hah]
  have hB0 : ∀ n, 0 ≤ F.B n := fun n => by
    have h1 := F.h_pos n; have h2 := F.h_le_one n
    have : 1 ≤ 1 / F.h n := by rw [le_div_iff₀ h1]; linarith
    exact Real.log_nonneg this
  -- the shifts vanish
  have hσ0 : ∀ i, Tendsto (fun n => Fr.shift n i) (𝔘 : Filter ℕ) (𝓝 0) := by
    intro i
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Frontier.shift_tendsto hQ₀ hB (ε / 2) (half_pos hε), Fr.shift_nonneg] with n h1 h2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h2 i)]
    linarith [h1 i]
  have hexpσ : ∀ i, Tendsto (fun n => Real.exp (Fr.shift n i)) (𝔘 : Filter ℕ) (𝓝 1) := by
    intro i
    have := (Real.continuous_exp.tendsto 0).comp (hσ0 i)
    rwa [Real.exp_zero] at this
  have hsepA := fun i => Frontier.sep_rank_ratio hQ₀ hB hsepr hrootr (hσ := hσ) i
  -- the speeds of a terminal block
  choose Ab hAb hAbe using fun c => Frontier.block_comparable hQ₀ hB hrootr c
  have hP0 : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k → k ≤ F.q → 0 < P₀.root n k := by
    filter_upwards [P₀.hyp.root_pos] with n h; rwa [hcardP] at h
  have hv0 : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, 0 < v n i := by
    filter_upwards [hP0] with n h i
    rw [hvR]; exact h _ (by have := hcard1 (Fr.nodeOf i); omega) (hoffq _)
  have haπ0 : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, 0 < F.a n (π i) := by
    filter_upwards [hP0] with n h i
    rw [haπ]; exact h _ (by omega) (by have := hrk_le i; have := hoffq (Fr.nodeOf i); omega)
  -- a site's momentum against the speed of its block
  have hcompv : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, F.a n (π i) ≤ Ab (Fr.nodeOf i) * v n i := by
    filter_upwards [Filter.eventually_all.2 hAbe, hanti] with n h ha i
    rw [haπ, hvR]
    refine le_trans ?_ (h (Fr.nodeOf i))
    exact ha _ _ (by omega) (hrk_ge i) (by have := hrk_le i; have := hoffq (Fr.nodeOf i); omega)
  -- speeds of separated pairs
  have hspeed : ∀ i k, Fr.slow i k → Tendsto (fun n => v n k / v n i) (𝔘 : Filter ℕ) (𝓝 0) := by
    intro i k hik
    have h1 := Fr.ρf_ge i k hik _ (Fr.mem_nodeOf i)
    have h2 := Fr.ρs_le i k hik _ (Fr.mem_nodeOf k)
    have := Frontier.slow_ratio hQ₀ hB hrootr hanti hik
      (ρ := Fr.off (Fr.nodeOf i) + (Fr.node (Fr.nodeOf i)).sites.card)
      (ρ' := Fr.off (Fr.nodeOf k) + (Fr.node (Fr.nodeOf k)).sites.card)
      (by have := hcard1 (Fr.nodeOf i); omega)
      h1 (by have := hcard1 (Fr.nodeOf k); omega)
      (by rw [hcardP]; exact hoffq _)
    refine this.congr fun n => ?_
    rw [hvR, hvR]
  have hspeedπ : ∀ i k, Fr.slow i k →
      Tendsto (fun n => F.a n (π k) / F.a n (π i)) (𝔘 : Filter ℕ) (𝓝 0) := by
    intro i k hik
    have h1 := Fr.ρf_ge i k hik _ (Fr.mem_nodeOf i)
    have h2 := Fr.ρs_le i k hik _ (Fr.mem_nodeOf k)
    have := Frontier.slow_ratio hQ₀ hB hrootr hanti hik (ρ := Fr.rk σ i + 1) (ρ' := Fr.rk σ k + 1)
      (by omega) (by have := hrk_le i; omega) (by have := hrk_ge k; omega)
      (by rw [hcardP]; have := hrk_le k; have := hoffq (Fr.nodeOf k); omega)
    refine this.congr fun n => ?_
    rw [haπ, haπ]
  -- marks
  let mark : ℕ → Fin F.q → Fin F.q → ℝ := fun n i k =>
    if Fr.slow i k then Fr.pm n i k else if Fr.slow k i then Fr.pm n k i
    else (Fr.node (Fr.nodeOf i)).sep n i
  let Mf : ℕ → Fin F.q → ℝ := fun n i =>
    ∑ k ∈ Finset.univ.erase i, besselJ (mark n i k * C.D n i k)
  have hmark_pos : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i k, 0 < mark n i k := by
    have h1 : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i k, Fr.slow i k → 0 < Fr.pm n i k :=
      Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k => by
        by_cases h : Fr.slow i k
        · filter_upwards [Fr.pm_pos i k h] with n hn _; exact hn
        · exact Eventually.of_forall fun n h' => absurd h' h
    have h2 : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c, ∀ i ∈ (Fr.node c).sites, 0 < (Fr.node c).sep n i :=
      Filter.eventually_all.2 fun c => (Fr.node c).hyp.sep_pos
    filter_upwards [h1, h2] with n h1 h2 i k
    simp only [mark]
    split_ifs with ha hb
    · exact h1 i k ha
    · exact h1 k i hb
    · exact h2 _ i (Fr.mem_nodeOf i)
  -- the common gain constant
  obtain ⟨c₀, hc₀def⟩ : ∃ x : ℝ, x = min Fr.α₀ 1 * ∏ c, min 1 (κ c) := ⟨_, rfl⟩
  have hprod_pos : 0 < ∏ c, min 1 (κ c) :=
    Finset.prod_pos fun c _ => lt_min one_pos (hκ c)
  have hprod_le : ∀ c, ∏ c, min 1 (κ c) ≤ min 1 (κ c) := fun c => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c)]
    have h1 : ∏ c' ∈ Finset.univ.erase c, min 1 (κ c') ≤ 1 :=
      Finset.prod_le_one₀ (fun c' _ => (lt_min one_pos (hκ c')).le) fun c' _ => min_le_left _ _
    have h2 : 0 ≤ min 1 (κ c) := (lt_min one_pos (hκ c)).le
    nlinarith
  have hprod_le1 : ∏ c, min 1 (κ c) ≤ 1 :=
    Finset.prod_le_one₀ (fun c' _ => (lt_min one_pos (hκ c')).le) fun c' _ => min_le_left _ _
  have hc₀ : 0 < c₀ := hc₀def ▸ mul_pos (lt_min Fr.α₀_pos one_pos) hprod_pos
  have hα1 : 0 < min Fr.α₀ 1 := lt_min Fr.α₀_pos one_pos
  have hc₀α : c₀ ≤ Fr.α₀ := by
    have := min_le_left Fr.α₀ 1
    calc c₀ ≤ min Fr.α₀ 1 * 1 := hc₀def ▸ mul_le_mul_of_nonneg_left hprod_le1 hα1.le
      _ ≤ Fr.α₀ := by linarith
  have hc₀κ : ∀ c, c₀ ≤ κ c := fun c => by
    have h1 := hprod_le c
    have h2 := min_le_right (1 : ℝ) (κ c)
    have h3 := min_le_right Fr.α₀ 1
    calc c₀ ≤ 1 * min 1 (κ c) := hc₀def ▸ mul_le_mul h3 h1 hprod_pos.le zero_le_one
      _ ≤ κ c := by linarith
  have hS0 : ∀ᶠ n in (𝔘 : Filter ℕ), 0 ≤ S n := by
    filter_upwards [Fr.gain_nonneg] with n h; have := hSm n; simp only [S]; linarith
  -- every marked term is paid by the gains
  have hgain : ∀ i k, i ≠ k → ∀ᶠ n in (𝔘 : Filter ℕ),
      c₀ * Exps.r (T.γ n) * besselJ (mark n i k * C.D n i k) ≤ (1 + F.B n) * S n := by
    intro i k hik
    have hr := fun n => r_pos (T := T) n
    by_cases h1 : Fr.slow i k
    · filter_upwards [Fr.pm_gain i k h1, Fr.gain_nonneg] with n hp hg
      simp only [mark, h1, if_true, besselJ, ShallowCells.D]
      rw [hW, abs_of_nonneg (hB0 n)] at hp
      have hJ := sq_nonneg (besselK0 (Fr.pm n i k * ‖C.x n i - C.x n k‖))
      have := hSm n
      have hrJ := mul_nonneg (hr n).le hJ
      calc c₀ * Exps.r (T.γ n) * besselK0 (Fr.pm n i k * ‖C.x n i - C.x n k‖) ^ 2
          ≤ Fr.α₀ * Exps.r (T.γ n) * besselK0 (Fr.pm n i k * ‖C.x n i - C.x n k‖) ^ 2 := by
            rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hc₀α hrJ
        _ ≤ (1 + F.B n) * Fr.gain n := hp
        _ ≤ (1 + F.B n) * S n := by
            have := hB0 n; simp only [S]; nlinarith
    by_cases h2 : Fr.slow k i
    · filter_upwards [Fr.pm_gain k i h2, Fr.gain_nonneg] with n hp hg
      simp only [mark, h1, h2, if_true, if_false, besselJ, ShallowCells.D]
      rw [hW, abs_of_nonneg (hB0 n), norm_sub_rev] at hp
      have hJ := sq_nonneg (besselK0 (Fr.pm n k i * ‖C.x n i - C.x n k‖))
      have := hSm n
      have hrJ := mul_nonneg (hr n).le hJ
      calc c₀ * Exps.r (T.γ n) * besselK0 (Fr.pm n k i * ‖C.x n i - C.x n k‖) ^ 2
          ≤ Fr.α₀ * Exps.r (T.γ n) * besselK0 (Fr.pm n k i * ‖C.x n i - C.x n k‖) ^ 2 := by
            rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hc₀α hrJ
        _ ≤ (1 + F.B n) * Fr.gain n := hp
        _ ≤ (1 + F.B n) * S n := by
            have := hB0 n; simp only [S]; nlinarith
    · set c := Fr.nodeOf i
      have hic : i ∈ (Fr.node c).sites := Fr.mem_nodeOf i
      have hkc : k ∈ (Fr.node c).sites := Fr.same_node_of_not_slow h1 h2 hic
      have hc2 : 2 ≤ (Fr.node c).sites.card := by
        have : ({i, k} : Finset (Fin F.q)) ⊆ (Fr.node c).sites := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have := Finset.card_le_card this
        rwa [Finset.card_pair hik] at this
      filter_upwards [Fr.gain_nonneg] with n hg
      simp only [mark, h1, h2, if_false, besselJ, ShallowCells.D]
      have hterm : κ c * Exps.r (T.γ n) * besselK0 ((Fr.node c).sep n i * ‖C.x n i - C.x n k‖) ^ 2
          ≤ mrg c n := by
        simp only [mrg, if_pos hc2]
        have hnn : ∀ i' ∈ (Fr.node c).sites, 0 ≤ ∑ k' ∈ (Fr.node c).sites.erase i',
            besselK0 ((Fr.node c).sep n i' * ‖C.x n i' - C.x n k'‖) ^ 2 :=
          fun i' _ => Finset.sum_nonneg fun k' _ => sq_nonneg _
        have h1' := Finset.single_le_sum hnn hic
        have h2' := Finset.single_le_sum (f := fun k' =>
          besselK0 ((Fr.node c).sep n i * ‖C.x n i - C.x n k'‖) ^ 2)
          (fun k' _ => sq_nonneg _) (Finset.mem_erase.2 ⟨Ne.symm hik, hkc⟩)
        have := mul_pos (hκ c) (hr n)
        exact mul_le_mul_of_nonneg_left (h2'.trans h1') this.le
      have hmS : mrg c n ≤ S n := by
        have := Finset.single_le_sum (fun c' _ => hmrg0 n c') (Finset.mem_univ c)
        simp only [S]; linarith
      have hJ := sq_nonneg (besselK0 ((Fr.node c).sep n i * ‖C.x n i - C.x n k‖))
      have hrJ := mul_nonneg (hr n).le hJ
      have h3 : c₀ * Exps.r (T.γ n) * besselK0 ((Fr.node c).sep n i * ‖C.x n i - C.x n k‖) ^ 2 ≤
          κ c * Exps.r (T.γ n) * besselK0 ((Fr.node c).sep n i * ‖C.x n i - C.x n k‖) ^ 2 := by
        rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (hc₀κ c) hrJ
      have hS : 0 ≤ S n := by have := hSm n; simp only [S]; linarith
      have := hB0 n
      nlinarith
  -- `M_sum`
  have hMsum : ∃ K > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      Exps.r (T.γ n) * ∑ i, Mf n i ≤ K * (1 + F.B n) * S n := by
    refine ⟨(F.q : ℝ) * F.q / c₀ + 1, by positivity, ?_⟩
    have hall : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i k, i ≠ k →
        c₀ * Exps.r (T.γ n) * besselJ (mark n i k * C.D n i k) ≤ (1 + F.B n) * S n :=
      Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k => by
        by_cases h : i = k
        · exact Eventually.of_forall fun n h' => absurd h h'
        · filter_upwards [hgain i k h] with n hn _; exact hn
    filter_upwards [hall, hS0] with n hall hS
    have hr := r_pos (T := T) n
    have hX : 0 ≤ (1 + F.B n) * S n := mul_nonneg (by linarith [hB0 n]) hS
    have hterm : ∀ i, ∀ k ∈ Finset.univ.erase i,
        Exps.r (T.γ n) * besselJ (mark n i k * C.D n i k) ≤ (1 + F.B n) * S n / c₀ := by
      intro i k hk
      rw [le_div_iff₀ hc₀]
      have := hall i k (Finset.ne_of_mem_erase hk).symm
      linarith
    have h1 : Exps.r (T.γ n) * ∑ i, Mf n i ≤ ∑ i : Fin F.q, ∑ k ∈ Finset.univ.erase i,
        (1 + F.B n) * S n / c₀ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [Mf]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (hterm i)
    have h2 : ∑ i : Fin F.q, ∑ k ∈ Finset.univ.erase i, (1 + F.B n) * S n / c₀ ≤
        (F.q : ℝ) * F.q * ((1 + F.B n) * S n / c₀) := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      have hY : 0 ≤ (1 + F.B n) * S n / c₀ := div_nonneg hX hc₀.le
      have : ∀ i : Fin F.q, ((Finset.univ.erase i).card : ℝ) ≤ F.q := fun i => by
        have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin F.q))) (a := i)
        rw [Finset.card_univ, Fintype.card_fin] at this
        exact_mod_cast this
      calc ∑ i : Fin F.q, ((Finset.univ.erase i).card : ℝ) * ((1 + F.B n) * S n / c₀)
          ≤ ∑ i : Fin F.q, (F.q : ℝ) * ((1 + F.B n) * S n / c₀) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (this i) hY
        _ = (F.q : ℝ) * F.q * ((1 + F.B n) * S n / c₀) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h3 : (F.q : ℝ) * F.q * ((1 + F.B n) * S n / c₀) ≤
        ((F.q : ℝ) * F.q / c₀ + 1) * (1 + F.B n) * S n := by
      have : (F.q : ℝ) * F.q * ((1 + F.B n) * S n / c₀) =
          (F.q : ℝ) * F.q / c₀ * ((1 + F.B n) * S n) := by ring
      rw [this]; nlinarith
    linarith
  -- marks against the true momenta
  have hRA : ∀ k, Tendsto (fun n => P₀.sep n k * Real.exp (Fr.shift n k) / F.a n (π k))
      (𝔘 : Filter ℕ) (𝓝 1) := by
    intro k
    have := (hsepA k).mul (hexpσ k)
    rw [one_mul] at this
    refine this.congr fun n => ?_
    rw [haπ]; ring
  have hRB : ∀ i, Tendsto (fun n => (Fr.node (Fr.nodeOf i)).sep n i / F.a n (π i))
      (𝔘 : Filter ℕ) (𝓝 1) := by
    intro i
    have h1 := (Frontier.sep_ratio hQ₀ hB hsepr _ i (Fr.mem_nodeOf i)).inv₀ one_ne_zero
    rw [inv_one] at h1
    have := h1.mul (hsepA i)
    rw [one_mul] at this
    refine this.congr' ?_
    filter_upwards [Fr.top_sep_pos] with n hp
    rw [haπ, inv_div]
    field_simp [(hp i).ne']
  have hle2 : ∀ {f : ℕ → ℝ}, Tendsto f (𝔘 : Filter ℕ) (𝓝 1) → ∀ᶠ n in (𝔘 : Filter ℕ), f n ≤ 2 :=
    fun h => h.eventually (ge_mem_nhds (by norm_num))
  have hle1 : ∀ {f : ℕ → ℝ}, Tendsto f (𝔘 : Filter ℕ) (𝓝 0) → ∀ᶠ n in (𝔘 : Filter ℕ), f n ≤ 1 :=
    fun h => h.eventually (ge_mem_nhds (by norm_num))
  have hmarkA : ∀ i k, ∃ A > 0, ∀ᶠ n in (𝔘 : Filter ℕ), i ≠ k →
      mark n i k ≤ A * min (v n i) (v n k) := by
    intro i k
    by_cases h1 : Fr.slow i k
    · refine ⟨2 * Ab (Fr.nodeOf k), by have := hAb (Fr.nodeOf k); positivity, ?_⟩
      filter_upwards [Fr.pm_le i k h1, hle2 (hRA k), hcompv, hle1 (hspeed i k h1), hv0,
        haπ0] with n hp hra hc hsp hv ha _
      simp only [mark, h1, if_true]
      rw [div_le_iff₀ (ha k)] at hra
      rw [div_le_iff₀ (hv i), one_mul] at hsp
      rw [min_eq_right hsp]
      have := hc k
      have := hAb (Fr.nodeOf k)
      nlinarith
    by_cases h2 : Fr.slow k i
    · refine ⟨2 * Ab (Fr.nodeOf i), by have := hAb (Fr.nodeOf i); positivity, ?_⟩
      filter_upwards [Fr.pm_le k i h2, hle2 (hRA i), hcompv, hle1 (hspeed k i h2), hv0,
        haπ0] with n hp hra hc hsp hv ha _
      simp only [mark, h1, h2, if_true, if_false]
      rw [div_le_iff₀ (ha i)] at hra
      rw [div_le_iff₀ (hv k), one_mul] at hsp
      rw [min_eq_left hsp]
      have := hc i
      have := hAb (Fr.nodeOf i)
      nlinarith
    · refine ⟨2 * Ab (Fr.nodeOf i), by have := hAb (Fr.nodeOf i); positivity, ?_⟩
      have hkc := Fr.same_node_of_not_slow h1 h2 (Fr.mem_nodeOf i)
      have hnk : Fr.nodeOf k = Fr.nodeOf i := Fr.nodeOf_eq hkc
      filter_upwards [hle2 (hRB i), hcompv, haπ0] with n hrb hc ha _
      simp only [mark, h1, h2, if_false]
      rw [div_le_iff₀ (ha i)] at hrb
      have hvk : v n k = v n i := by simp only [v, hnk]
      rw [hvk, min_self]
      have := hc i
      have := hAb (Fr.nodeOf i)
      nlinarith
  choose Am hAm hAme using hmarkA
  -- `S_lower`
  have hSlow : ∃ c > 0, ∃ A > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i k, i ≠ k →
      c * Exps.r (T.γ n) * besselJ (A * (min (v n i) (v n k) * C.D n i k)) ≤
        (1 + F.B n) * S n := by
    set A := 1 + ∑ i, ∑ k, Am i k
    have hAm_le : ∀ i k, Am i k ≤ A := fun i k => by
      have h1 : Am i k ≤ ∑ k', Am i k' :=
        Finset.single_le_sum (fun k' _ => (hAm i k').le) (Finset.mem_univ k)
      have h2 : ∑ k', Am i k' ≤ ∑ i', ∑ k', Am i' k' :=
        Finset.single_le_sum (f := fun i' => ∑ k', Am i' k')
          (fun i' _ => Finset.sum_nonneg fun k' _ => (hAm i' k').le) (Finset.mem_univ i)
      simp only [A]; linarith
    have hA : 0 < A := by
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
        Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => (hAm i k).le
      simp only [A]; linarith
    refine ⟨c₀, hc₀, A, hA, ?_⟩
    have hall : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i k, i ≠ k →
        c₀ * Exps.r (T.γ n) * besselJ (mark n i k * C.D n i k) ≤ (1 + F.B n) * S n ∧
          mark n i k ≤ Am i k * min (v n i) (v n k) :=
      Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k => by
        by_cases h : i = k
        · exact Eventually.of_forall fun n h' => absurd h h'
        · filter_upwards [hgain i k h, hAme i k] with n h1 h2 _; exact ⟨h1, h2 h⟩
    filter_upwards [hall, hmark_pos, hv0, P₀.hyp.root_pos] with n hall hmp hv _ i k hik
    obtain ⟨h1, h2⟩ := hall i k hik
    have hD : 0 < C.D n i k := by
      simp only [ShallowCells.D]
      exact norm_pos_iff.2 (sub_ne_zero.2 (P₀.hyp.pos_ne n i (by rw [hP]; exact Finset.mem_univ _)
        k (by rw [hP]; exact Finset.mem_univ _) hik))
    have hmin : 0 ≤ min (v n i) (v n k) := le_min (hv i).le (hv k).le
    have h3 : mark n i k * C.D n i k ≤ A * (min (v n i) (v n k) * C.D n i k) := by
      have : mark n i k ≤ A * min (v n i) (v n k) :=
        h2.trans (mul_le_mul_of_nonneg_right (hAm_le i k) hmin)
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right this hD.le
    have h4 := besselK0_sq_antitone (mul_pos (hmp i k) hD) h3
    have := mul_pos hc₀ (r_pos (T := T) n)
    simp only [besselJ] at h1 ⊢
    nlinarith
  -- `mark_case`
  have hcase : ∀ i k, i ≠ k →
      Tendsto (fun n => mark n i k / F.a n (π i)) (𝔘 : Filter ℕ) (𝓝 0) ∨
        ((∃ A, ∀ᶠ n in (𝔘 : Filter ℕ), F.a n (π i) ≤ A * v n k) ∧
          ∀ᶠ n in (𝔘 : Filter ℕ), Real.log (mark n i k / C.sepRoot n i) ≤ Fr.shift n i) := by
    intro i k hik
    by_cases h1 : Fr.slow i k
    · left
      have hlim := (hRA k).mul (hspeedπ i k h1)
      rw [one_mul] at hlim
      refine squeeze_zero' ?_ ?_ hlim
      · filter_upwards [hmark_pos, haπ0] with n hm ha
        exact div_nonneg (hm i k).le (ha i).le
      · filter_upwards [Fr.pm_le i k h1, haπ0] with n hp ha
        simp only [mark, h1, if_true]
        rw [div_le_iff₀ (ha i)]
        have e : P₀.sep n k * Real.exp (Fr.shift n k) / F.a n (π k) *
            (F.a n (π k) / F.a n (π i)) * F.a n (π i) = P₀.sep n k * Real.exp (Fr.shift n k) := by
          field_simp [(ha i).ne', (ha k).ne']
        rw [e]; exact hp
    right
    by_cases h2 : Fr.slow k i
    · refine ⟨⟨1, ?_⟩, ?_⟩
      · have hρ := Fr.ρf_ge k i h2 _ (Fr.mem_nodeOf k)
        have hρs := Fr.ρs_le k i h2 _ (Fr.mem_nodeOf i)
        have := Frontier.slow_ratio hQ₀ hB hrootr hanti h2
          (ρ := Fr.off (Fr.nodeOf k) + (Fr.node (Fr.nodeOf k)).sites.card)
          (ρ' := Fr.rk σ i + 1) (by have := hcard1 (Fr.nodeOf k); omega) hρ
          (by have := hrk_ge i; omega)
          (by rw [hcardP]; have := hrk_le i; have := hoffq (Fr.nodeOf i); omega)
        filter_upwards [hle1 this, hv0] with n h hv
        rw [← haπ, ← hvR, div_le_iff₀ (hv k)] at h
        linarith
      · filter_upwards [Fr.pm_le k i h2, Fr.pm_pos k i h2, Fr.top_sep_pos] with n hp hpp hs
        simp only [mark, h1, h2, if_true, if_false]
        rw [← hsep]
        rw [Real.log_le_iff_le_exp (div_pos hpp (hs i)), div_le_iff₀ (hs i), mul_comm]
        exact hp
    · have hkc := Fr.same_node_of_not_slow h1 h2 (Fr.mem_nodeOf i)
      have hnk : Fr.nodeOf k = Fr.nodeOf i := Fr.nodeOf_eq hkc
      refine ⟨⟨Ab (Fr.nodeOf i), ?_⟩, ?_⟩
      · filter_upwards [hcompv] with n h
        have hvk : v n k = v n i := by simp only [v, hnk]
        rw [hvk]; exact h i
      · have hcs := (Fr.node (Fr.nodeOf i)).hyp.sep_pos
        filter_upwards [Fr.sep_chain, hcs, Fr.top_sep_pos] with n hch hc hs
        simp only [mark, h1, h2, if_false]
        rw [← hsep]
        have hci := hc i (Fr.mem_nodeOf i)
        rw [Real.log_le_iff_le_exp (div_pos hci (hs i)), div_le_iff₀ (hs i), mul_comm]
        exact hch _ i (Fr.mem_nodeOf i)
  -- groups
  let rep : Fr.ι → Fin F.q := fun c => (Fr.node c).site ⟨0, hcard1 c⟩
  have hrep : ∀ c, rep c ∈ (Fr.node c).sites := fun c => Finset.orderEmbOfFin_mem _ _ _
  let grp : Fin F.q → Fin F.q := fun i => rep (Fr.nodeOf i)
  have hgrp : ∀ i k, grp i = grp k → Fr.nodeOf i = Fr.nodeOf k := by
    intro i k h
    have h1 := hrep (Fr.nodeOf i)
    have h2 := hrep (Fr.nodeOf k)
    simp only [grp] at h
    rw [h] at h1
    exact (Fr.nodeOf_eq h1).symm.trans (Fr.nodeOf_eq h2)
  have hmark_le : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i k, i ≠ k →
      besselJ (mark n i k * C.D n i k) ≤ Mf n i :=
    Eventually.of_forall fun n i k hik =>
      Finset.single_le_sum (f := fun k => besselJ (mark n i k * C.D n i k))
        (fun k _ => sq_nonneg _) (Finset.mem_erase.2 ⟨Ne.symm hik, Finset.mem_univ k⟩)
  have hroot_match : ∀ i, Tendsto (fun n => C.sepRoot n i / F.a n (π i)) (𝔘 : Filter ℕ) (𝓝 1) :=
    fun i => (hsepA i).congr fun n => by rw [hsep, haπ]
  have hgroup_v : ∀ n i k, grp i = grp k → v n i = v n k := fun n i k h => by
    simp only [v, hgrp i k h]
  have hv_comp : ∃ A, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, F.a n (π i) ≤ A * v n i := by
    refine ⟨∑ c, Ab c, ?_⟩
    filter_upwards [hcompv, hv0] with n h hv i
    refine (h i).trans (mul_le_mul_of_nonneg_right ?_ (hv i).le)
    exact Finset.single_le_sum (fun c _ => (hAb c).le) (Finset.mem_univ _)
  have hgroup_speed : ∀ i k, grp i ≠ grp k →
      Tendsto (fun n => v n k / v n i) (𝔘 : Filter ℕ) (𝓝 0) ∨
        Tendsto (fun n => v n i / v n k) (𝔘 : Filter ℕ) (𝓝 0) := fun i k h => by
    have hne : Fr.nodeOf i ≠ Fr.nodeOf k := fun h' => h (by simp only [grp, h'])
    rcases Fr.slow_sepd _ _ hne i (Fr.mem_nodeOf i) k (Fr.mem_nodeOf k) with h1 | h1
    · exact Or.inl (hspeed i k h1)
    · exact Or.inr (hspeed k i h1)
  exact ⟨⟨π, v, hv_le, S, Fr.shift, Fr.shift_nonneg, htotal, mark, hmark_pos, Mf, hmark_le,
    hMsum, hcase, hSlow, hroot_match, grp, hgroup_v, hv_comp, hgroup_speed⟩⟩

/-- `h^r → 1`. -/
theorem FinalStage.h_rpow_tendsto (F : FinalStage T) :
    Tendsto (fun n => F.h n ^ Exps.r (T.γ n)) (𝔘 : Filter ℕ) (𝓝 1) := F.shallow_flat

/-- Quantities between `h` and `1` have powers tending to one. -/
theorem rpow_tendsto_one_of_mem {x : ℕ → ℝ} (hx : ∀ᶠ n in (𝔘 : Filter ℕ), F.h n ≤ x n ∧ x n ≤ 1) :
    Tendsto (fun n => x n ^ Exps.r (T.γ n)) (𝔘 : Filter ℕ) (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' F.h_rpow_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [hx] with n h
    exact Real.rpow_le_rpow (F.h_pos n).le h.1 (r_pos n).le
  · filter_upwards [hx] with n h
    exact Real.rpow_le_one ((F.h_pos n).le.trans h.1) h.2 (r_pos n).le

/-- `(tinybudget)` gives `Q_top = o(r)`. -/
theorem topNode_Q_small (C : ShallowCells F) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), C.topNode.Q n ≤ ε * Exps.r (T.γ n) := by
  obtain ⟨K₀, b, hb, hQ⟩ := topNode_Q_le C
  set K := max K₀ 1
  intro ε hε
  have hB := (isO1_iff.1 F.gamma_log_inv_h) (b / 4) (by positivity)
  have hγ : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n < b / (4 * Real.log (K / ε + 2)) := by
    have : 0 < Real.log (K / ε + 2) := Real.log_pos (by
      have : 0 ≤ K / ε := div_nonneg (le_trans zero_le_one (le_max_right _ _)) hε.le; linarith)
    exact T.γ_lim (Iio_mem_nhds (div_pos hb (mul_pos (by norm_num : (0:ℝ) < 4) this)))
  filter_upwards [hQ, hB, hγ] with n hq hB hγ
  have hr := r_pos (T := T) n
  have hh := F.h_pos n
  have hγ0 := T.γ_pos n
  have hK : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hL : 0 < Real.log (K / ε + 2) := Real.log_pos (by
    have : 0 ≤ K / ε := div_nonneg hK.le hε.le; linarith)
  -- `e^{-b/γ} / h² ≤ ε / K`
  have hBn : T.γ n * Real.log (1 / F.h n) < b / 4 := (abs_lt.1 hB).2
  have e1 : Real.exp (-(b / T.γ n)) / F.h n ^ 2 =
      Real.exp (-(b / T.γ n) + 2 * Real.log (1 / F.h n)) := by
    have h2 : Real.exp (2 * Real.log (1 / F.h n)) = (1 / F.h n) ^ 2 := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (1 / F.h n) ^ 2), Real.log_pow]
      norm_num
    rw [Real.exp_add, h2]
    field_simp
  have e2 : -(b / T.γ n) + 2 * Real.log (1 / F.h n) ≤ -Real.log (K / ε + 2) := by
    have h1 : 2 * Real.log (1 / F.h n) ≤ b / (2 * T.γ n) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h2 : Real.log (K / ε + 2) ≤ b / (2 * T.γ n) := by
      rw [le_div_iff₀ (by positivity)]
      rw [lt_div_iff₀ (by positivity)] at hγ
      nlinarith
    have h3 : b / T.γ n = b / (2 * T.γ n) + b / (2 * T.γ n) := by field_simp; ring
    linarith
  have e3 : Real.exp (-(b / T.γ n)) / F.h n ^ 2 ≤ ε / K := by
    rw [e1]
    calc Real.exp (-(b / T.γ n) + 2 * Real.log (1 / F.h n)) ≤ Real.exp (-Real.log (K / ε + 2)) :=
          Real.exp_le_exp.2 e2
      _ = (K / ε + 2)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ ≤ ε / K := by
          rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]; linarith
  have hK₀ : K₀ ≤ K := le_max_left _ _
  have hpos : 0 ≤ Exps.r (T.γ n) * Real.exp (-(b / T.γ n)) / F.h n ^ 2 := by positivity
  calc C.topNode.Q n ≤ K₀ * Exps.r (T.γ n) * Real.exp (-(b / T.γ n)) / F.h n ^ 2 := hq
    _ ≤ K * Exps.r (T.γ n) * Real.exp (-(b / T.γ n)) / F.h n ^ 2 := by
        have := mul_le_mul_of_nonneg_right hK₀ hpos
        have e : ∀ x : ℝ, x * Exps.r (T.γ n) * Real.exp (-(b / T.γ n)) / F.h n ^ 2 =
            x * (Exps.r (T.γ n) * Real.exp (-(b / T.γ n)) / F.h n ^ 2) := fun x => by ring
        rw [e, e]; exact this
    _ = K * Exps.r (T.γ n) * (Real.exp (-(b / T.γ n)) / F.h n ^ 2) := by ring
    _ ≤ K * Exps.r (T.γ n) * (ε / K) :=
        mul_le_mul_of_nonneg_left e3 (by positivity)
    _ = ε * Exps.r (T.γ n) := by field_simp

/-- Section 6.5: termination after at most `q - 1` splits, `(total)`, matching and marks. -/
theorem tree_core (_hj : 2 ≤ j) (C : ShallowCells F) (_hq : 2 ≤ F.q) : Nonempty (TreeCore C) := by
  have hsites : C.topNode.sites.card = F.q := by
    rw [C.topNode_sites, Finset.card_univ, Fintype.card_fin]
  refine treeCore_of_top C.topNode C.topNode_sites (fun n i => rfl) C.topNode_root
    (topNode_Q_small C) (fun i => ?_) (fun k hk1 hk2 => ?_)
  · rw [C.topNode_sep]
    exact rpow_tendsto_one_of_mem (sepRoot_mem C |>.mono fun n h => h i)
  · rw [hsites] at hk2
    have e := fun n => C.topNode_root n ⟨k - 1, by omega⟩
    simp only [show k - 1 + 1 = k by omega] at e
    simp only [e]
    exact rpow_tendsto_one_of_mem (Eventually.of_forall fun n =>
      ⟨F.h_le_a n _, F.a_le_one n _⟩)

end LTFixedRank
