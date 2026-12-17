import LTSmallExp.Comparison.TraceExp.AssemblyDefs
import LTSmallExp.Comparison.TraceExp.AssemblyConfigAsymp

/-!
# Section 10: lemmas for the summation over the bands of a configuration

(paper, lines 1124–1142, 1849, 1864–1885.) The active and fast sites and the active bands of a
configuration, the separation of its centers, the nonnegativity of the inner weights, of the
exterior potentials of the bands and of `𝔅`, and the absorption of the right side of the common
core `AssemblyCore.bandRem_sum`, with the right sides of (inner), (exc), (oneside), its full
version and (offsum) of a configuration, into the right side `D_*/4 + εηℋ + ετ𝒫(R) + Cr(T/J)²𝔅`
of Lemma `spectral`.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank.Exps (r)

namespace AssemblyConfig

/-! ### The sites and bands of a configuration -/

/-- The active sites of the band `n`: `z_i = log(p_i/e^{dn}) = log p_i − dn`. -/
theorem mem_active_iff {ι : Type*} [Fintype ι] {cfg : Config ι} {g : ℝ}
    (hpl : ∀ i, 0 < cfg.pl g i) (n : ℤ) (i : ι) :
    i ∈ cfg.active g (bandMom g n) ↔
      |Real.log (cfg.pl g i) - Scales.d₀' g * n| ≤ 2 * Scales.d₀' g := by
  simp only [Config.active, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Config.IsActive, Config.mark, bandMom, Real.log_div (hpl i).ne' (Real.exp_pos _).ne',
    Real.log_exp]

/-- The fast sites of the band `n` are those of `bandFastSet`: `z_j > 2d`. -/
theorem fast_eq {ι : Type*} [Fintype ι] (cfg : Config ι) (g : ℝ) (n : ℤ) :
    cfg.fast g (bandMom g n) = bandFastSet (Scales.d₀' g) (bandMom g n) (cfg.pl g) := by
  ext i
  simp only [Config.fast, bandFastSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- A band with an active site is an active band: `|log p_i − dn| ≤ 2d` gives
`⌈(log p_i − 2d)/d⌉ ≤ n ≤ ⌊(log p_i + 2d)/d⌋`. -/
theorem mem_activeBands {ι : Type} [Fintype ι] {cfg : Config ι} {g : ℝ} (hg : 0 < g)
    (hpl : ∀ i, 0 < cfg.pl g i) {n : ℤ} {i : ι} (hi : i ∈ cfg.active g (bandMom g n)) :
    n ∈ cfg.activeBands g := by
  have hd := Scales.d₀'_pos hg
  obtain ⟨h1, h2⟩ := abs_le.1 ((mem_active_iff hpl n i).1 hi)
  refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
    Finset.mem_Icc.2 ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩⟩
  · rw [div_le_iff₀ hd]
    linarith [mul_comm (Scales.d₀' g) (n : ℝ)]
  · rw [le_div_iff₀ hd]
    linarith [mul_comm (Scales.d₀' g) (n : ℝ)]

/-- A pole within `e^{1/10}` of the nominal momentum is at least `e^{−1}` times it. -/
theorem exp_neg_one_mul_le {t a : ℝ} (ht : 0 < t) (ha : 0 < a)
    (h : |Real.log (a / t)| ≤ 1 / 10) : Real.exp (-1) * t ≤ a := by
  have h1 : -1 ≤ Real.log (a / t) := by linarith [(abs_le.1 h).1]
  have h2 : Real.exp (-1) ≤ a / t :=
    (Real.exp_le_exp.2 h1).trans (Real.exp_log (div_pos ha ht)).le
  rwa [le_div_iff₀ ht] at h2

/-- The separation `e^{−1}K ≤ max(p_i, p_j)|x_i − x_j|` of the centers of a configuration: by
(i), `K ≤ max(t_i, t_j)|x_i − x_j|`, and `e^{−1}t_i ≤ p_i`. -/
theorem sep_of_hyp {ι : Type*} [Fintype ι] {cfg : Config ι} {g c β ν c₀ : ℝ}
    (hh : cfg.Hyp g c β ν c₀) (ht : ∀ i, 0 < cfg.t i)
    (hpl : ∀ i, Real.exp (-1) * cfg.t i ≤ cfg.pl g i) {i j : ι} (hij : i ≠ j) :
    Real.exp (-1) * Scales.K g ≤ max (cfg.pl g i) (cfg.pl g j) * dist (cfg.x i) (cfg.x j) := by
  have he := (Real.exp_pos (-1)).le
  rcases le_total (cfg.t i) (cfg.t j) with hle | hle
  · have h1 := (div_le_iff₀ (ht j)).1 (hh.sep_center i j hij hle)
    calc Real.exp (-1) * Scales.K g ≤ Real.exp (-1) * (dist (cfg.x i) (cfg.x j) * cfg.t j) :=
          mul_le_mul_of_nonneg_left h1 he
      _ = Real.exp (-1) * cfg.t j * dist (cfg.x i) (cfg.x j) := by ring
      _ ≤ max (cfg.pl g i) (cfg.pl g j) * dist (cfg.x i) (cfg.x j) :=
          mul_le_mul_of_nonneg_right ((hpl j).trans (le_max_right _ _)) dist_nonneg
  · have h1 := (div_le_iff₀ (ht i)).1 (hh.sep_center j i hij.symm hle)
    rw [dist_comm] at h1
    calc Real.exp (-1) * Scales.K g ≤ Real.exp (-1) * (dist (cfg.x i) (cfg.x j) * cfg.t i) :=
          mul_le_mul_of_nonneg_left h1 he
      _ = Real.exp (-1) * cfg.t i * dist (cfg.x i) (cfg.x j) := by ring
      _ ≤ max (cfg.pl g i) (cfg.pl g j) * dist (cfg.x i) (cfg.x j) :=
          mul_le_mul_of_nonneg_right ((hpl i).trans (le_max_left _ _)) dist_nonneg

/-! ### Nonnegativity -/

/-- `I_i ≥ 0`. -/
theorem innerWeight_nonneg {ι : Type*} [Fintype ι] (cfg : Config ι) (g β : ℝ) (n : ℤ) (i : ι) :
    0 ≤ cfg.innerWeight g β n i :=
  integral_nonneg fun y => mul_nonneg (Finset.sum_nonneg fun j _ => cfg.D_nonneg g j y)
    (add_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)))

/-- `Z_κ ≥ 0` for `C_Z ≥ 0`. -/
theorem bandExt_Z_nonneg {ι : Type*} [Fintype ι] (cfg : Config ι) {g c₀ CZ : ℝ} (hCZ : 0 ≤ CZ)
    (n : ℤ) (y : Plane) : 0 ≤ (cfg.bandExt g c₀ CZ n).Z y :=
  mul_nonneg (inv_nonneg.2 (sq_nonneg _))
    (Finset.sum_nonneg fun j _ => cfg.Zj_nonneg hCZ j _)

/-- `b_i ≥ 0`. -/
theorem bSum_nonneg {ι : Type*} (E : ExtData ι) (a : ι → ℝ) (i : ι) : 0 ≤ E.bSum a i :=
  tsum_nonneg fun _ => sq_nonneg _

/-- `𝔅 ≥ 0`. -/
theorem B_nonneg {ι : Type*} [Fintype ι] {cfg : Config ι} {g B : ℝ} (hb : cfg.Basic g)
    (hB : cfg.BoundaryBound g B) : 0 ≤ B := by
  refine le_trans (mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ => ?_)) hB
  split_ifs
  · exact mul_nonneg (Real.rpow_nonneg (hb.t_pos i).le _) (Real.exp_pos _).le
  · exact le_rfl

/-! ### The absorption -/

/-- **Absorption of the right side of the core** (lines 1864–1885): with
`E_in = C_in(g log²(1/g) + β²)(P_in + S)`, `E_exc = e^{−c_x K}(P_in + S) + g²𝔅`,
`E_h = C_h(1 + T/J)𝔅/J + e^{−c_h K}(ℋ + S + P_in) + e^{−c_h T}𝒫(R)`, the same `E_b` with the
factor `C_b e^{C_b dT}` and `D' = S + Σd_i`,
`(2C_I + 1)E_in + C E_exc + rC((1 + T)E_h + e^{−c″K}E_b + e^{−c″dK}D') ≤
D_*/4 + εηℋ + ετ𝒫(R) + C(4C_h + C_b + 1)r(T/J)²𝔅` for small `g`, once `(2C_I + 1)C_in β² ≤ 1/32`
and `c₀ ≤ 10 min(c_h, c_b)`. Here `P = P_in`, `Sd = Σd_i`, `H = ℋ`, `Q = 𝒫(R)`. -/
theorem absorb {CI Cin β C Ch Cb cx ch cb c'' c₀ ε : ℝ} (hCI : 0 ≤ CI) (hCin : 0 < Cin)
    (hβ : (2 * CI + 1) * Cin * β ^ 2 ≤ 1 / 32) (hC : 0 < C) (hCh : 0 < Ch) (hCb : 0 < Cb)
    (hcx : 0 < cx) (hch : 0 < ch) (hcb : 0 < cb) (hc'' : 0 < c'')
    (hc₀s : c₀ ≤ 10 * min ch cb) (hε : 0 < ε) :
    ∀ᶠ g in 𝓝[>] 0, ∀ P S Sd H Q B : ℝ, 0 ≤ P → 0 ≤ S → 0 ≤ Sd → 0 ≤ H → 0 ≤ Q → 0 ≤ B →
      (2 * CI + 1) * (Cin * (g * Real.log (1 / g) ^ 2 + β ^ 2) * (P + S)) +
          C * (Real.exp (-(cx * Scales.K g)) * (P + S) + 1 * g ^ 2 * B) +
          r g * C * ((1 + Scales.T₀ g) * (Ch * (1 + Scales.T₀ g / Scales.J g) * B / Scales.J g +
              Real.exp (-(ch * Scales.K g)) * (H + S + P) + Real.exp (-(ch * Scales.T₀ g)) * Q) +
            Real.exp (-(c'' * Scales.K g)) * (Cb * Real.exp (Cb * Scales.d₀' g * Scales.T₀ g) *
              (1 + Scales.T₀ g / Scales.J g) * B / Scales.J g +
              Real.exp (-(cb * Scales.K g)) * (H + S + P) + Real.exp (-(cb * Scales.T₀ g)) * Q) +
            Real.exp (-(c'' * Scales.d₀' g * Scales.K g)) * (S + Sd)) ≤
        (Sd + P + S) / 4 + ε * Scales.η c₀ g * H + ε * Scales.τ g * Q +
          C * (4 * Ch + Cb + 1) * r g * (Scales.T₀ g / Scales.J g) ^ 2 * B := by
  have hc₀h : c₀ ≤ 10 * ch := hc₀s.trans (by linarith [min_le_left ch cb])
  have hc₀b : c₀ ≤ 10 * cb := hc₀s.trans (by linarith [min_le_right ch cb])
  have hA : 0 < (2 * CI + 1) * Cin := by positivity
  filter_upwards [eventually_mul_log_sq_le (a := 1 / (32 * ((2 * CI + 1) * Cin))) (by positivity),
    eventually_exp_K_le (C := C) (a := 1 / 32) hcx (by norm_num),
    eventually_rT_exp_K_le (a := 1 / 64) hC hch (by norm_num),
    eventually_rT_exp_K_le (a := 1 / 64) hC hcb (by norm_num),
    eventually_rT_exp_K_le_eta hC hch hc₀h hε, eventually_rT_exp_K_le_eta hC hcb hc₀b hε,
    eventually_rT_exp_T_le_tau hC hch hε, eventually_rT_exp_T_le_tau hC hcb hε,
    eventually_r_exp_dK_le (a := 1 / 8) hC hc'' (by norm_num), eventually_exp_dT_le hCb hc'',
    Ioc_mem_nhdsGT one_pos] with g hlog hx hKh hKb hηh hηb hτh hτb hdK hdT hg
  obtain ⟨hg0, hg1⟩ := hg
  intro P S Sd H Q B hP hS hSd hH hQ hB
  have hr : 0 ≤ r g := by
    show 0 ≤ 2 * g
    linarith
  have hT : 0 ≤ Scales.T₀ g := (Real.rpow_pos_of_pos hg0 _).le
  have hcK : Real.exp (-(c'' * Scales.K g)) ≤ 1 + Scales.T₀ g := by
    refine (Real.exp_le_one_iff.2 ?_).trans (by linarith)
    exact neg_nonpos.2 (mul_nonneg hc''.le (Real.rpow_pos_of_pos hg0 _).le)
  have hrC : 0 ≤ r g * C := mul_nonneg hr hC.le
  have hmono : ∀ X : ℝ, 0 ≤ X → r g * C * Real.exp (-(c'' * Scales.K g)) * X ≤
      r g * C * (1 + Scales.T₀ g) * X := fun X hX =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcK hrC) hX
  have hlog' : (2 * CI + 1) * Cin * (g * Real.log (1 / g) ^ 2) ≤ 1 / 32 := by
    have h := mul_le_mul_of_nonneg_left hlog hA.le
    have e : (2 * CI + 1) * Cin * (1 / (32 * ((2 * CI + 1) * Cin))) = 1 / 32 := by
      field_simp
    linarith
  have hPS : 0 ≤ P + S := add_nonneg hP hS
  have hSP : 0 ≤ S + P := add_nonneg hS hP
  have F1 : (2 * CI + 1) * Cin * (g * Real.log (1 / g) ^ 2 + β ^ 2) * (P + S) ≤
      1 / 16 * (P + S) :=
    mul_le_mul_of_nonneg_right (by rw [mul_add]; linarith) hPS
  have F2 : C * Real.exp (-(cx * Scales.K g)) * (P + S) ≤ 1 / 32 * (P + S) :=
    mul_le_mul_of_nonneg_right hx hPS
  have F3 : C * B * g ^ 2 ≤ C * B * (r g * (Scales.T₀ g / Scales.J g) ^ 2) :=
    mul_le_mul_of_nonneg_left (sq_le_r_mul hg0 hg1) (mul_nonneg hC.le hB)
  have F4 : r g * C * Ch * B *
        ((1 + Scales.T₀ g) * (1 + Scales.T₀ g / Scales.J g) / Scales.J g) ≤
      r g * C * Ch * B * (4 * (Scales.T₀ g / Scales.J g) ^ 2) :=
    mul_le_mul_of_nonneg_left (one_add_T_mul_le hg0 hg1)
      (mul_nonneg (mul_nonneg hrC hCh.le) hB)
  have F5 : r g * C * (1 + Scales.T₀ g) * Real.exp (-(ch * Scales.K g)) * H ≤
      ε / 2 * Scales.η c₀ g * H := mul_le_mul_of_nonneg_right hηh hH
  have F6 : r g * C * (1 + Scales.T₀ g) * Real.exp (-(ch * Scales.K g)) * (S + P) ≤
      1 / 64 * (S + P) := mul_le_mul_of_nonneg_right hKh hSP
  have F7 : r g * C * (1 + Scales.T₀ g) * Real.exp (-(ch * Scales.T₀ g)) * Q ≤
      ε / 2 * Scales.τ g * Q := mul_le_mul_of_nonneg_right hτh hQ
  have F8 : r g * C * Cb * B * (Real.exp (-(c'' * Scales.K g)) *
        Real.exp (Cb * Scales.d₀' g * Scales.T₀ g) * (1 + Scales.T₀ g / Scales.J g) /
          Scales.J g) ≤ r g * C * Cb * B * (Scales.T₀ g / Scales.J g) ^ 2 :=
    mul_le_mul_of_nonneg_left hdT (mul_nonneg (mul_nonneg hrC hCb.le) hB)
  have F9 : r g * C * Real.exp (-(c'' * Scales.K g)) * (Real.exp (-(cb * Scales.K g)) * H) ≤
      ε / 2 * Scales.η c₀ g * H := by
    refine (hmono _ (mul_nonneg (Real.exp_pos _).le hH)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hηb hH
  have F10 : r g * C * Real.exp (-(c'' * Scales.K g)) *
        (Real.exp (-(cb * Scales.K g)) * (S + P)) ≤ 1 / 64 * (S + P) := by
    refine (hmono _ (mul_nonneg (Real.exp_pos _).le hSP)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hKb hSP
  have F11 : r g * C * Real.exp (-(c'' * Scales.K g)) *
        (Real.exp (-(cb * Scales.T₀ g)) * Q) ≤ ε / 2 * Scales.τ g * Q := by
    refine (hmono _ (mul_nonneg (Real.exp_pos _).le hQ)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hτb hQ
  have F12 : r g * C * Real.exp (-(c'' * Scales.d₀' g * Scales.K g)) * (S + Sd) ≤
      1 / 8 * (S + Sd) := mul_le_mul_of_nonneg_right hdK (add_nonneg hS hSd)
  linear_combination F1 + F2 + F3 + F4 + F5 + F6 + F7 + F8 + F9 + F10 + F11 + F12 +
    (1 / 8 : ℝ) * hP + (1 / 8 : ℝ) * hSd

end AssemblyConfig

end LTSmallExp.Comparison
