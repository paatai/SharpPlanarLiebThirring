import LTSmallExp.Comparison.Reduction.Profile
import LTSmallExp.Comparison.Fields.Band
import LTSmallExp.Comparison.TraceExp.EmbeddingPack

/-!
# Embedding of the exterior: the excess columns (paper, Section 10, lines 1614–1631)

(Blueprint: `docs/blueprint/comparison.md`, §6.2.) In the band `n` (momentum `κ = κ_n = e^{dn}`,
`bandMom`) the field `Z_κ = Σ_{a_j ≥ γ³} Z_j` (`a_j = p_j/κ`, line 1202) seen from an active
site `i` has the moment `m_i = ∫Z_κ e^{-|y-x_i|/4} dy` in band units (line 1617). Columns with
`m_i > e^{ε'K}` are set to zero at cost one each in the index (`n_exc`, lines 1618–1621); the
retained columns contribute `A'_i = C e^{-c₁K} m_i 1_{m_i ≤ e^{ε'K}}` to the diagonal
(lines 1623–1625).

## Statements
* `ExcStatement`, (exc) (lines 1626–1631):
  `r Σ_n κ_n^r (n_exc + Σ_i A'_i) ≤ e^{-cK}(P_in + S) + o(γ^m) 𝔅` for every fixed `m`.

## Formal readings
* Units. As in (smear) (`Reduction/Profile.lean`) everything is physical. The band rescaling
  `X ↦ κ^{-2} X(·/κ)` preserves `∫Z_κ e^{-|y-x_i|/4} dy` once the weight is written as
  `e^{-κ|y-x_i|/4}`, so `m_i = ∫Z_κ(y) e^{-κ|y-x_i|/4} dy` with the physical `Z_κ`.
* The sums `Σ_i` in band `n` run over the active sites of that band (`Config.active`,
  `|log(p_i/κ_n)| ≤ 2d`). The constants `C`, `c₁` come from the decay of the retained columns;
  the statement holds for all `C₀ > 0` and `0 < ε' ≤ c₁` (the paper takes `ε' < c₁/2`, which
  is needed only for the retained columns), with `c` depending on them, on `c` of (ii) and
  on `C_Z`.
* The band sum is written in `[0, ∞]` as in (smear), and `o(γ^m) 𝔅` means `ε γ^m 𝔅` for every
  `ε > 0` and small `γ`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank.Exps (r)

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) (g : ℝ)

open Classical in
/-- The moment `m_i = ∫Z_κ e^{-|y-x_i|/4}` of the band `n` seen from the site `i` (line 1617),
in physical units: `∫Z_κ(y) e^{-κ_n|y-x_i|/4} dy` with `Z_κ = Σ_{γ³ ≤ p_j/κ_n} Z_j`. -/
def siteMoment (CZ : ℝ) (n : ℤ) (i : ι) : ℝ :=
  ∫ y, (∑ j ∈ Finset.univ.filter (fun j => g ^ 3 ≤ cfg.pl g j / bandMom g n), cfg.Zj g CZ j y) *
    Real.exp (-(bandMom g n * dist y (cfg.x i) / 4))

open Classical in
/-- The excess columns of the band `n` (lines 1618–1621): active sites with `m_i > e^{ε'K}`;
their number is `n_exc`. -/
def excSet (CZ ε' : ℝ) (n : ℤ) : Finset ι :=
  (cfg.active g (bandMom g n)).filter fun i =>
    Real.exp (ε' * Scales.K g) < cfg.siteMoment g CZ n i

open Classical in
/-- `n_exc + Σ_i A'_i` in the band `n`, with `A'_i = C₀ e^{-c₁K} m_i 1_{m_i ≤ e^{ε'K}}` over the
active sites (lines 1621–1625). -/
def excCost (CZ C₀ c₁ ε' : ℝ) (n : ℤ) : ℝ :=
  ((cfg.excSet g CZ ε' n).card : ℝ) +
    ∑ i ∈ (cfg.active g (bandMom g n)).filter
        (fun i => cfg.siteMoment g CZ n i ≤ Real.exp (ε' * Scales.K g)),
      C₀ * Real.exp (-(c₁ * Scales.K g)) * cfg.siteMoment g CZ n i

end Config

/-- **(exc)** (paper, lines 1626–1631): `r Σ_n κ_n^r (n_exc + Σ_i A'_i) ≤ e^{-cK}(P_in + S) +
o(γ^m) 𝔅` for every fixed `m`, in `[0, ∞]`, for all `C₀ > 0` and `0 < ε' ≤ c₁`. The rate `c`
depends on `c` of (ii), `C_Z`, `C₀`, `c₁` and `ε'`. -/
def ExcStatement : Prop := ∀ c : ℝ, 0 < c → ∀ CZ : ℝ, 0 ≤ CZ → ∀ C₀ c₁ ε' : ℝ, 0 < C₀ →
    0 < ε' → ε' ≤ c₁ → ∃ c' : ℝ, 0 < c' ∧
    ∀ β ν c₀ : ℝ, ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι) (B : ℝ), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        cfg.BoundaryBound g B →
        ∑' n : ℤ, ENNReal.ofReal (r g * Real.exp (r g * (Scales.d₀' g * n))) *
            ENNReal.ofReal (cfg.excCost g CZ C₀ c₁ ε' n) ≤
          ENNReal.ofReal (Real.exp (-(c' * Scales.K g)) * (cfg.Pin g + cfg.surplus g) +
            ε * g ^ m * B)

/-- **(exc)** (paper, lines 1626–1631). -/
theorem exc : ExcStatement := by
  intro c hc CZ hCZ C₀ c₁ ε' hC₀ hε' hεc
  obtain ⟨Cs, hCs, hsmear⟩ := smear c hc CZ hCZ
  refine ⟨ε', hε', fun β ν c₀ m ε hε => ?_⟩
  have hA : 0 < (1 + C₀) * packE := mul_pos (by linarith) packE_pos
  filter_upwards [hsmear β ν c₀ m (ε / ((1 + C₀) * packE)) (div_pos hε hA),
    eventually_le_of_tendsto (tendsto_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 992 / 1000))
      (by positivity : (0 : ℝ) < 1 / ((1 + C₀) * packE * Cs)),
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with g hsm hsmall hg
  obtain ⟨hg0, hg1⟩ := hg
  intro ι _ cfg B hb h hB
  have hK := Scales.K_pos hg0
  have hZi : ∀ j, Integrable (cfg.Zj g CZ j) := fun j =>
    (integrable_indicator_iff (s := cfg.Vd j) measurableSet_ball).2
      (integrableOn_const measure_ball_lt_top.ne)
  set E := Real.exp (-(ε' * Scales.K g)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  -- one band: `n_exc + Σ A'_i ≤ (1 + C₀) e^{-ε'K} Σ_i m_i ≤ (1 + C₀) packE e^{-ε'K} ∫Z_κ`
  have hband : ∀ n : ℤ, cfg.excCost g CZ C₀ c₁ ε' n ≤ (1 + C₀) * packE * E *
      ∫ y, ∑ j ∈ Finset.univ.filter (fun j => g ^ 3 ≤ cfg.pl g j / bandMom g n),
        cfg.Zj g CZ j y := by
    intro n
    have hκ : 0 < bandMom g n := Real.exp_pos _
    set Zκ : Plane → ℝ := fun y => ∑ j ∈ Finset.univ.filter
      (fun j => g ^ 3 ≤ cfg.pl g j / bandMom g n), cfg.Zj g CZ j y with hZκ
    have hZκi : Integrable Zκ := integrable_finsetSum _ fun j _ => hZi j
    have hZκ0 : ∀ y, 0 ≤ Zκ y := fun y => Finset.sum_nonneg fun j _ => cfg.Zj_nonneg hCZ j y
    have hmi : ∀ i, Integrable fun y => Zκ y * Real.exp (-(bandMom g n * dist y (cfg.x i) / 4)) :=
      fun i => hZκi.mul_bdd (by fun_prop : Continuous fun y : Plane =>
        Real.exp (-(bandMom g n * dist y (cfg.x i) / 4))).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          have := mul_nonneg hκ.le (dist_nonneg (x := y) (y := cfg.x i))
          linarith)
    have hm0 : ∀ i, 0 ≤ cfg.siteMoment g CZ n i := fun i =>
      integral_nonneg fun y => mul_nonneg (hZκ0 y) (Real.exp_pos _).le
    have hsum : ∑ i ∈ cfg.active g (bandMom g n), cfg.siteMoment g CZ n i ≤
        packE * ∫ y, Zκ y := by
      calc ∑ i ∈ cfg.active g (bandMom g n), cfg.siteMoment g CZ n i
          = ∫ y, ∑ i ∈ cfg.active g (bandMom g n),
              Zκ y * Real.exp (-(bandMom g n * dist y (cfg.x i) / 4)) :=
            (integral_finsetSum _ fun i _ => hmi i).symm
        _ ≤ ∫ y, packE * Zκ y :=
            integral_mono (integrable_finsetSum _ fun i _ => hmi i) (hZκi.const_mul _)
              fun y => by
                rw [← Finset.mul_sum, mul_comm]
                exact mul_le_mul_of_nonneg_right
                  (cfg.sum_active_exp_le hg0 hg1 hc hb h hκ y) (hZκ0 y)
        _ = packE * ∫ y, Zκ y := integral_const_mul _ _
    have hexp : Real.exp (-(c₁ * Scales.K g)) ≤ E := Real.exp_le_exp.2 (by nlinarith)
    have hcard : ((cfg.excSet g CZ ε' n).card : ℝ) ≤
        ∑ i ∈ cfg.excSet g CZ ε' n, E * cfg.siteMoment g CZ n i := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      refine Finset.sum_le_sum fun i hi => ?_
      have hlt := (Finset.mem_filter.1 hi).2
      rw [hE, Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _), one_mul]
      exact hlt.le
    have h1 : ∑ i ∈ cfg.excSet g CZ ε' n, E * cfg.siteMoment g CZ n i ≤
        E * ∑ i ∈ cfg.active g (bandMom g n), cfg.siteMoment g CZ n i := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun i _ _ => hm0 i) hE0.le
    have h2 : ∑ i ∈ (cfg.active g (bandMom g n)).filter
          (fun i => cfg.siteMoment g CZ n i ≤ Real.exp (ε' * Scales.K g)),
        C₀ * Real.exp (-(c₁ * Scales.K g)) * cfg.siteMoment g CZ n i ≤
        C₀ * E * ∑ i ∈ cfg.active g (bandMom g n), cfg.siteMoment g CZ n i := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ i ∈ (cfg.active g (bandMom g n)).filter
              (fun i => cfg.siteMoment g CZ n i ≤ Real.exp (ε' * Scales.K g)),
            C₀ * E * cfg.siteMoment g CZ n i :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp hC₀.le) (hm0 i)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i _ _ => mul_nonneg (by positivity) (hm0 i)
    have hcost : cfg.excCost g CZ C₀ c₁ ε' n ≤
        (1 + C₀) * E * ∑ i ∈ cfg.active g (bandMom g n), cfg.siteMoment g CZ n i := by
      have e : cfg.excCost g CZ C₀ c₁ ε' n = ((cfg.excSet g CZ ε' n).card : ℝ) +
          ∑ i ∈ (cfg.active g (bandMom g n)).filter
            (fun i => cfg.siteMoment g CZ n i ≤ Real.exp (ε' * Scales.K g)),
          C₀ * Real.exp (-(c₁ * Scales.K g)) * cfg.siteMoment g CZ n i := rfl
      rw [e]
      linarith [hcard, h1, h2]
    calc cfg.excCost g CZ C₀ c₁ ε' n
        ≤ (1 + C₀) * E * ∑ i ∈ cfg.active g (bandMom g n), cfg.siteMoment g CZ n i := hcost
      _ ≤ (1 + C₀) * E * (packE * ∫ y, Zκ y) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (1 + C₀) * packE * E * ∫ y, Zκ y := by ring
  have hband' : ∀ n : ℤ, ENNReal.ofReal (cfg.excCost g CZ C₀ c₁ ε' n) ≤
      ENNReal.ofReal ((1 + C₀) * packE * E) *
        ENNReal.ofReal (∫ y, ∑ j ∈ Finset.univ.filter
          (fun j => g ^ 3 ≤ cfg.pl g j / bandMom g n), cfg.Zj g CZ j y) := fun n => by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hband n)
  -- the real estimate: `g (K/J)²/d = g^{0.992}` is absorbed
  have hB0 : 0 ≤ B := le_trans (mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ => by
    have := hb.t_pos i
    split_ifs
    · positivity
    · exact le_rfl)) hB
  have hPS : 0 ≤ cfg.Pin g + cfg.surplus g :=
    add_nonneg (cfg.Pin_nonneg g) (cfg.surplus_nonneg g hg0 hb)
  have hpow : g * (Scales.K g / Scales.J g) ^ 2 / Scales.d₀' g = g ^ (992 / 1000 : ℝ) := by
    have e1 : Scales.K g / Scales.J g = g ^ (11 / 1000 : ℝ) := by
      rw [Scales.K, Scales.J, ← Real.rpow_sub hg0]; norm_num
    have e2 : (g ^ (11 / 1000 : ℝ)) ^ 2 = g ^ (22 / 1000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hg0.le]; norm_num
    rw [e1, e2, Scales.d₀', ← Real.rpow_one_add' hg0.le (by norm_num), ← Real.rpow_sub hg0]
    norm_num
  have hX : (1 + C₀) * packE * (Cs / Scales.d₀' g * g * (Scales.K g / Scales.J g) ^ 2) ≤ 1 := by
    have e : Cs / Scales.d₀' g * g * (Scales.K g / Scales.J g) ^ 2 =
        Cs * (g * (Scales.K g / Scales.J g) ^ 2 / Scales.d₀' g) := by ring
    rw [e, hpow]
    have := (le_div_iff₀ (by positivity)).1 hsmall
    linarith
  have hm : 0 ≤ ε * g ^ m * B := by positivity
  have hreal : (1 + C₀) * packE * E * (Cs / Scales.d₀' g * g * (Scales.K g / Scales.J g) ^ 2 *
      (cfg.Pin g + cfg.surplus g) + ε / ((1 + C₀) * packE) * g ^ m * B) ≤
      E * (cfg.Pin g + cfg.surplus g) + ε * g ^ m * B := by
    have e2 : (1 + C₀) * packE * E * (ε / ((1 + C₀) * packE) * g ^ m * B) =
        E * (ε * g ^ m * B) := by
      have hinv : (1 + C₀) * packE * ((1 + C₀) * packE)⁻¹ = 1 := mul_inv_cancel₀ hA.ne'
      calc (1 + C₀) * packE * E * (ε / ((1 + C₀) * packE) * g ^ m * B)
          = E * (ε * g ^ m * B) * ((1 + C₀) * packE * ((1 + C₀) * packE)⁻¹) := by
            rw [div_eq_mul_inv]; ring
        _ = E * (ε * g ^ m * B) := by rw [hinv, mul_one]
    have e : (1 + C₀) * packE * E * (Cs / Scales.d₀' g * g * (Scales.K g / Scales.J g) ^ 2 *
        (cfg.Pin g + cfg.surplus g) + ε / ((1 + C₀) * packE) * g ^ m * B) =
        E * ((1 + C₀) * packE * (Cs / Scales.d₀' g * g * (Scales.K g / Scales.J g) ^ 2)) *
          (cfg.Pin g + cfg.surplus g) + E * (ε * g ^ m * B) := by
      rw [mul_add, e2]; ring
    rw [e]
    have h1 : E * ((1 + C₀) * packE * (Cs / Scales.d₀' g * g * (Scales.K g / Scales.J g) ^ 2)) *
        (cfg.Pin g + cfg.surplus g) ≤ E * (cfg.Pin g + cfg.surplus g) := by
      rw [mul_assoc]
      nth_rewrite 2 [← one_mul (cfg.Pin g + cfg.surplus g)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX hPS) hE0.le
    have h2 : E * (ε * g ^ m * B) ≤ ε * g ^ m * B := mul_le_of_le_one_left hm hE1
    linarith
  calc ∑' n : ℤ, ENNReal.ofReal (r g * Real.exp (r g * (Scales.d₀' g * n))) *
        ENNReal.ofReal (cfg.excCost g CZ C₀ c₁ ε' n)
      ≤ ∑' n : ℤ, ENNReal.ofReal ((1 + C₀) * packE * E) *
          (ENNReal.ofReal (r g * Real.exp (r g * (Scales.d₀' g * n))) *
            ENNReal.ofReal (∫ y, ∑ j ∈ Finset.univ.filter
              (fun j => g ^ 3 ≤ cfg.pl g j / bandMom g n), cfg.Zj g CZ j y)) :=
        tsum_le_tsum fun n =>
          (mul_le_mul_of_nonneg_left (hband' n) zero_le).trans_eq (mul_left_comm _ _ _)
    _ = ENNReal.ofReal ((1 + C₀) * packE * E) *
          ∑' n : ℤ, ENNReal.ofReal (r g * Real.exp (r g * (Scales.d₀' g * n))) *
            ENNReal.ofReal (∫ y, ∑ j ∈ Finset.univ.filter
              (fun j => g ^ 3 ≤ cfg.pl g j / bandMom g n), cfg.Zj g CZ j y) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal ((1 + C₀) * packE * E) *
          ENNReal.ofReal (Cs / Scales.d₀' g * g * (Scales.K g / Scales.J g) ^ 2 *
            (cfg.Pin g + cfg.surplus g) + ε / ((1 + C₀) * packE) * g ^ m * B) :=
        mul_le_mul_of_nonneg_left (hsm ι cfg B hb h hB) zero_le
    _ = ENNReal.ofReal ((1 + C₀) * packE * E *
          (Cs / Scales.d₀' g * g * (Scales.K g / Scales.J g) ^ 2 *
            (cfg.Pin g + cfg.surplus g) + ε / ((1 + C₀) * packE) * g ^ m * B)) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal (E * (cfg.Pin g + cfg.surplus g) + ε * g ^ m * B) :=
        ENNReal.ofReal_le_ofReal hreal

end LTSmallExp.Comparison
