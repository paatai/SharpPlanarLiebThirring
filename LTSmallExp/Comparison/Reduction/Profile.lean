import LTSmallExp.Comparison.ZCost
import LTSmallExp.Comparison.TraceExp.Summation

/-!
# Reduction to the active sites: physical bounds (paper, Section 9, lines 1417–1432)

(Blueprint: `docs/blueprint/comparison.md`, §5.1.) The bounds at the start of Section 9 for a
configuration of Section 7 (`Config.Basic`, `Config.Hyp`, `LTSmallExp/Comparison/Setup.lean`),
in the notation of Setup.lean: `p_i = pl i` (poles), `t_i`, `x_i`, `L_i = aper i`,
`m'_j = mp j = ∫D_j`, `P_in = Pin`, `S = surplus`, `d = d₀' = γ^{.03}`, `κ_n = e^{dn}` (`bandMom`).

## Statements
* `ProfStatement`, (prof) (lines 1419–1425): on `{W > 0}`, for fixed `a > 0`,
  `Σ_{i : s_i ≥ B} p_i^r e^{-a s_i} ≤ C γ^{-1} e^{-aB/4} V^γ`, `s_i = p_i|y - x_i|`.
* `InnerProfileStatement` (line 1426): `t_j^r ≤ C V^γ` where `D_j > 0`.
* `InnerMassStatement` (line 1427): `Σ_j t_j^r m'_j ≤ C γ (P_in + S)`.
* `SmearStatement`, (smear) (lines 1428–1432): `r Σ_n κ_n^r ∫Z_{κ_n} ≤ (C/d) γ (K/J)² (P_in + S)
  + o(γ^m) 𝔅` for every fixed `m`, where `Z_κ = Σ_{a_j ≥ γ³} Z_j` and `a_j = p_j/κ` (line 1202).

The proofs are `prof`, `inner_profile`, `inner_mass`, `smear` (with explicit constants in
`prof_explicit`, `inner_profile_explicit`, `inner_mass_explicit`).

## Formal readings
* Units. Section 9 works in band units (line 1418), but (prof) is announced as a physical bound,
  and all four statements are invariant under the band rescaling `X ↦ κ^{-2} X(·/κ)`, `t ↦ t/κ`:
  both sides of the first three scale by `κ^{-r}` (`𝒫` and `t^r` do), and in (smear) the mass
  `∫Z_κ` is scale invariant in the plane while `P_in`, `S`, `𝔅` are physical. Everything is
  stated in physical units.
* Quantifiers. As in Setup.lean: the constants come first, then `∀ᶠ γ in 𝓝[>] 0`, uniformly over
  all finite configurations satisfying `Basic` and `Hyp` (and `BoundaryBound` for (smear)). The
  constant of (prof) depends only on `a` ("for fixed `a > 0`"), and so does the smallness of `γ`;
  the inner bounds have absolute constants and do not use `c > 0`; the constant of (smear)
  depends on `c` and `C_Z`, as that of (zcost).
* (prof). The sum is over all sites with `s_i ≥ B` and `B` is an arbitrary real number. The
  hypothesis `W(y) > 0` is pointwise. Sites with `p_i = 0` contribute nothing. The poles enter
  through (i) only via `e^{-1} ≤ p_i/t_i ≤ e` (for `p_i > 0`).
* Inner bounds. `{D_j > 0}` is read pointwise (`0 < D_j(y)`); `m'_j = ∫D_j`; `S` is the surplus
  `𝒫(V) - Σ𝒫(Y_i) - P_in - 𝒫(R)` of Setup.lean.
* (smear). The left side is a sum over all bands `n ∈ ℤ` in `[0, ∞]`, written as in the band
  summation (`TraceExp/Summation.lean`): `ofReal(r e^{rdn}) · ofReal(∫Z_{κ_n})` with
  `e^{rdn} = κ_n^r`. The band condition `a_j ≥ γ³` is `γ³ ≤ p_j/κ_n`; `∫Z_κ` is the integral of
  `Σ_{a_j≥γ³} Z_j`. The term `o(γ^m) 𝔅` is read as: for every `m ∈ ℕ` and `ε > 0`, eventually
  `ε γ^m 𝔅`. The right side is real (`P_in + S ≥ 0`, `𝔅 ≥ 0`), wrapped in `ofReal`.

## Proofs
* (prof) (`prof_explicit`): with `h = (e² e^{1/γ} V(y))^{1/2}`, the profiles lie below `V` on
  `{W > 0}`, so `p_i e^{-3·10⁵ s_i/2} ≤ h` and `h^r ≤ e³ V^γ`. Writing
  `e^{-a s_i} ≤ e^{-aB/4} e^{-3a s_i/4}` on `{s_i ≥ B}`, group the sites in dyadic classes of
  `p_i/h`. Each class is `1/(2eλ)`-separated by (ii) (`Config.class_sum_le`). Below `h` the
  classes contribute `h^r O(Σ_k 2^{-kr}) = h^r O(1/γ)`. Above `h`, the `k`-th class has
  `s_i ≥ c₁ k` and the classes contribute `h^r O(Σ_k 2^{kr} e^{-ac₁k/4}) = h^r O(1)` once
  `4^γ ≤ e^{ac₁/8}`. (The paper packs `e^{-at/4}`; with the factor `e^{-aB/4}` split off, what
  is packed is `e^{-3at/4}` below `h` and `e^{-at/2}` above `h`.)
* Inner bounds (`inner_profile_explicit`, `inner_mass_explicit`): on `{D_j > 0}`,
  `t_j|y - x_j| < 2K` by (iii), so `V > H_j ≥ e^{-1/γ} t_j² e^{-2·10⁵K}` and
  `t_j^r ≤ e² V^γ` once `2·10⁵ γK ≤ 1`. Then
  `Σ_j t_j^r m'_j ≤ e² Σ_j ∫D_j V^γ = e² Σ_j (∫D_j^p + ∫D_j (V^γ - D_j^γ))` and
  `L₁ Σ_j ∫D_j (V^γ - D_j^γ) ≤ S` by the surplus identity (`integral_le_surplus_of_le`).
* (smear) (`smear`): sum over the bands first (`tsum_band_le`),
  `Σ_{κ_n ≤ γ^{-3} p_j} r κ_n^r ≤ (3/d) γ^{-6γ} p_j^r ≤ (3e⁶/d) p_j^r`; then `p_j^r ≤ e² t_j^r`,
  `∫Z_j = C_Z (K/L_j)² m'_j + 1_{L_j<T} π L_j² e^{-2(1+d/4)L_j}`
  (`Config.rpow_mul_integral_Zj_le`), the inner masses, (BoundaryBound) and
  `T² e^{-cdJ/2}/d = o(γ^m)`.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L1)
open LTFixedRank.Exps (p r)

/-! ### Statements -/

/-- **(prof)** (paper, lines 1419–1425): on `{W > 0}`, for fixed `a > 0`,
`Σ_{i : s_i ≥ B} p_i^r e^{-a s_i} ≤ C γ^{-1} e^{-aB/4} V^γ` with `s_i = p_i|y - x_i|`
(`t` in the paper). The constant depends only on `a`; `B` is any real number; the bound is at
each point `y` with `W(y) > 0`. -/
def ProfStatement : Prop := ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ ∀ c β ν c₀ : ℝ, 0 < c →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → ∀ y : Plane, 0 < cfg.W g y → ∀ B : ℝ,
        ∑ i ∈ Finset.univ.filter (fun i => B ≤ cfg.pl g i * dist y (cfg.x i)),
            cfg.pl g i ^ r g * Real.exp (-(a * (cfg.pl g i * dist y (cfg.x i)))) ≤
          C * g⁻¹ * Real.exp (-(a * B / 4)) * cfg.V y ^ g

/-- The profile bound on the inner pieces (paper, line 1426): `t_j^r ≤ C V^γ` at every point
where `D_j > 0`, with an absolute constant. -/
def InnerProfileStatement : Prop := ∃ C : ℝ, 0 < C ∧ ∀ c β ν c₀ : ℝ, ∀ᶠ g in 𝓝[>] 0,
    ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
      ∀ (j : ι) (y : Plane), 0 < cfg.D g j y → cfg.t j ^ r g ≤ C * cfg.V y ^ g

/-- The weighted inner masses (paper, line 1427): `Σ_j t_j^r m'_j ≤ C γ (P_in + S)`, with
`m'_j = ∫D_j` and an absolute constant. -/
def InnerMassStatement : Prop := ∃ C : ℝ, 0 < C ∧ ∀ c β ν c₀ : ℝ, ∀ᶠ g in 𝓝[>] 0,
    ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
      ∑ j, cfg.t j ^ r g * cfg.mp g j ≤ C * g * (cfg.Pin g + cfg.surplus g)

/-- **(smear)** (paper, lines 1428–1432): `r Σ_n κ_n^r ∫Z_{κ_n} ≤ (C/d) γ (K/J)² (P_in + S) +
o(γ^m) 𝔅` for every fixed `m`, in `[0, ∞]`. Here `κ_n = e^{dn}` (`bandMom`), `κ_n^r = e^{rdn}`,
`Z_κ = Σ_{a_j ≥ γ³} Z_j` with `a_j = p_j/κ`, and `o(γ^m) 𝔅` means `ε γ^m 𝔅` for every `ε > 0`
and small `γ`. The constant depends on `c` and `C_Z`. -/
def SmearStatement : Prop := ∀ c : ℝ, 0 < c → ∀ CZ : ℝ, 0 ≤ CZ → ∃ C : ℝ, 0 < C ∧
    ∀ β ν c₀ : ℝ, ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι) (B : ℝ), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        cfg.BoundaryBound g B →
        ∑' n : ℤ, ENNReal.ofReal (r g * Real.exp (r g * (Scales.d₀' g * n))) *
            ENNReal.ofReal (∫ y, ∑ j ∈ Finset.univ.filter
              (fun j => g ^ 3 ≤ cfg.pl g j / bandMom g n), cfg.Zj g CZ j y) ≤
          ENNReal.ofReal (C / Scales.d₀' g * g * (Scales.K g / Scales.J g) ^ 2 *
            (cfg.Pin g + cfg.surplus g) + ε * g ^ m * B)

/-! ### Elementary lemmas -/

/-- Grouping a finite sum by levels: if the terms of level `n` sum to at most `M q^n`, with
`0 ≤ q < 1`, then the whole sum is at most `M/(1 - q)`. -/
theorem sum_le_of_level_sum {ι : Type*} (S : Finset ι) (k : ι → ℕ) (f : ι → ℝ) {q M : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hlev : ∀ n : ℕ, ∑ i ∈ S.filter (fun i => k i = n), f i ≤ M * q ^ n) :
    ∑ i ∈ S, f i ≤ M / (1 - q) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem k hi)]
  calc ∑ n ∈ S.image k, ∑ i ∈ S.filter (fun i => k i = n), f i
      ≤ ∑ n ∈ S.image k, M * q ^ n := Finset.sum_le_sum fun n _ => hlev n
    _ = M * ∑ n ∈ S.image k, q ^ n := (Finset.mul_sum _ _ _).symm
    _ ≤ M * (1 - q)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ hM
        rw [← tsum_geometric_of_lt_one hq0 hq1]
        exact (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ fun n _ => pow_nonneg hq0 n
    _ = M / (1 - q) := (div_eq_mul_inv _ _).symm

/-- `(n + 1)² e^{-bn} ≤ 32 e^{b/4} b⁻² (e^{-3b/4})^n` for `b > 0`. -/
theorem sq_mul_exp_le {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ((n : ℝ) + 1) ^ 2 * Real.exp (-(b * n)) ≤
      32 * Real.exp (b / 4) / b ^ 2 * Real.exp (-(3 * b / 4)) ^ n := by
  have hx : 0 ≤ b * ((n : ℝ) + 1) / 4 := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg hx
  have h1 : ((n : ℝ) + 1) ^ 2 ≤ 32 * Real.exp (b * ((n : ℝ) + 1) / 4) / b ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have e : ((n : ℝ) + 1) ^ 2 * b ^ 2 = 16 * (b * ((n : ℝ) + 1) / 4) ^ 2 := by ring
    rw [e]
    linarith
  have e : Real.exp (b * ((n : ℝ) + 1) / 4) * Real.exp (-(b * n)) =
      Real.exp (b / 4) * Real.exp (-(3 * b / 4)) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc ((n : ℝ) + 1) ^ 2 * Real.exp (-(b * n))
      ≤ 32 * Real.exp (b * ((n : ℝ) + 1) / 4) / b ^ 2 * Real.exp (-(b * n)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 32 / b ^ 2 * (Real.exp (b * ((n : ℝ) + 1) / 4) * Real.exp (-(b * n))) := by ring
    _ = 32 * Real.exp (b / 4) / b ^ 2 * Real.exp (-(3 * b / 4)) ^ n := by rw [e]; ring

/-- The packing constant `(1 + 4e)² · 32 e^{b/4} b⁻²/(1 - e^{-3b/4})` of `sum_exp_le_of_sep`
for the separation `1/(2eλ)`. -/
def packC (b : ℝ) : ℝ :=
  (1 + 4 * Real.exp 1) ^ 2 * (32 * Real.exp (b / 4) / b ^ 2) / (1 - Real.exp (-(3 * b / 4)))

theorem packC_pos {b : ℝ} (hb : 0 < b) : 0 < packC b := by
  have : Real.exp (-(3 * b / 4)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  unfold packC
  have : 0 < 1 - Real.exp (-(3 * b / 4)) := by linarith
  positivity

/-- **Packing with exponential weights**: if the points `x_i`, `i ∈ S`, are `σ/λ`-separated,
then `Σ_{i∈S} e^{-bλ|y - x_i|} ≤ (1 + 2/σ)² · 32 e^{b/4} b⁻²/(1 - e^{-3b/4})`: the shell
`n ≤ λ|y - x_i| < n + 1` contains at most `(1 + 2(n+1)/σ)²` points. -/
theorem sum_exp_le_of_sep {ι : Type*} (S : Finset ι) (x : ι → Plane) (y : Plane) {lam σ b : ℝ}
    (hlam : 0 < lam) (hσ : 0 < σ) (hb : 0 < b)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → σ / lam ≤ dist (x i) (x j)) :
    ∑ i ∈ S, Real.exp (-(b * (lam * dist y (x i)))) ≤
      (1 + 2 / σ) ^ 2 * (32 * Real.exp (b / 4) / b ^ 2) / (1 - Real.exp (-(3 * b / 4))) := by
  classical
  have hq0 : 0 ≤ Real.exp (-(3 * b / 4)) := (Real.exp_pos _).le
  have hq1 : Real.exp (-(3 * b / 4)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine sum_le_of_level_sum S (fun i => ⌊lam * dist y (x i)⌋₊) _ hq0 hq1 (by positivity)
    fun n => ?_
  set T := S.filter (fun i => ⌊lam * dist y (x i)⌋₊ = n) with hT
  have hcard : (T.card : ℝ) ≤ (1 + 2 * (((n : ℝ) + 1) / lam) / (σ / lam)) ^ 2 := by
    refine card_le_of_sep T x y (by positivity) (fun i hi => ?_)
      (fun i hi j hj hij => hsep i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 hij)
    have hki := (Finset.mem_filter.1 hi).2
    have := Nat.lt_floor_add_one (lam * dist y (x i))
    rw [hki] at this
    rw [dist_comm, le_div_iff₀ hlam, mul_comm]
    linarith
  have hw : ∀ i ∈ T, Real.exp (-(b * (lam * dist y (x i)))) ≤ Real.exp (-(b * n)) :=
    fun i hi => by
      have hki := (Finset.mem_filter.1 hi).2
      have := Nat.floor_le (by positivity : 0 ≤ lam * dist y (x i))
      rw [hki] at this
      exact Real.exp_le_exp.2 (by nlinarith)
  have e : 1 + 2 * (((n : ℝ) + 1) / lam) / (σ / lam) = 1 + 2 * ((n : ℝ) + 1) / σ := by
    field_simp
  rw [e] at hcard
  have h3 : 1 + 2 * ((n : ℝ) + 1) / σ ≤ (1 + 2 / σ) * ((n : ℝ) + 1) := by
    have : (1 + 2 / σ) * ((n : ℝ) + 1) - (1 + 2 * ((n : ℝ) + 1) / σ) = n := by
      field_simp
      ring
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h2 : (1 + 2 * ((n : ℝ) + 1) / σ) ^ 2 ≤ (1 + 2 / σ) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h3 2
  calc ∑ i ∈ T, Real.exp (-(b * (lam * dist y (x i))))
      ≤ ∑ i ∈ T, Real.exp (-(b * n)) := Finset.sum_le_sum hw
    _ = (T.card : ℝ) * Real.exp (-(b * n)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 + 2 / σ) ^ 2 * ((n : ℝ) + 1) ^ 2 * Real.exp (-(b * n)) :=
        mul_le_mul_of_nonneg_right (hcard.trans h2) (Real.exp_pos _).le
    _ = (1 + 2 / σ) ^ 2 * (((n : ℝ) + 1) ^ 2 * Real.exp (-(b * n))) := by ring
    _ ≤ (1 + 2 / σ) ^ 2 * (32 * Real.exp (b / 4) / b ^ 2 * Real.exp (-(3 * b / 4)) ^ n) :=
        mul_le_mul_of_nonneg_left (sq_mul_exp_le hb n) (by positivity)
    _ = (1 + 2 / σ) ^ 2 * (32 * Real.exp (b / 4) / b ^ 2) * Real.exp (-(3 * b / 4)) ^ n := by
        ring

/-- `x/(1 + x) ≤ 1 - e^{-x}` for `x ≥ 0`. -/
theorem div_one_add_le_one_sub_exp {x : ℝ} (hx : 0 ≤ x) : x / (1 + x) ≤ 1 - Real.exp (-x) := by
  have h1 : Real.exp (-x) * (1 + x) ≤ 1 := by
    calc Real.exp (-x) * (1 + x) ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp x]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- **Geometric sum over the bands**: for `X, d, ρ > 0`,
`Σ_{n ∈ ℤ, e^{dn} ≤ X} ρ e^{ρdn} ≤ ρ/(1 - e^{-ρd}) X^ρ`. -/
theorem tsum_band_le {d X ρ : ℝ} (hd : 0 < d) (hX : 0 < X) (hρ : 0 < ρ) :
    ∑' n : ℤ, (if Real.exp (d * n) ≤ X then ENNReal.ofReal (ρ * Real.exp (ρ * (d * n)))
      else 0) ≤ ENNReal.ofReal (ρ / (1 - Real.exp (-(ρ * d))) * X ^ ρ) := by
  set N : ℤ := ⌊Real.log X / d⌋ with hN
  have hmem : ∀ n : ℤ, Real.exp (d * n) ≤ X ↔ n ≤ N := fun n => by
    rw [hN, Int.le_floor, le_div_iff₀ hd, ← Real.le_log_iff_exp_le hX, mul_comm]
  set F : ℤ → ℝ≥0∞ := fun n => if Real.exp (d * n) ≤ X then
    ENNReal.ofReal (ρ * Real.exp (ρ * (d * n))) else 0 with hF
  have hinj : Function.Injective (fun k : ℕ => N - (k : ℤ)) := fun k₁ k₂ h => by
    simpa using h
  have hsupp : Function.support F ⊆ Set.range (fun k : ℕ => N - (k : ℤ)) := by
    intro n hn
    have hc : Real.exp (d * n) ≤ X := by
      by_contra hcon
      exact hn (by simp [hF, hcon])
    refine ⟨(N - n).toNat, ?_⟩
    have : 0 ≤ N - n := sub_nonneg.2 ((hmem n).1 hc)
    show N - ((N - n).toNat : ℤ) = n
    rw [Int.toNat_of_nonneg this]
    ring
  show ∑' n : ℤ, F n ≤ _
  rw [← hinj.tsum_eq hsupp]
  have hq0 : 0 ≤ Real.exp (-(ρ * d)) := (Real.exp_pos _).le
  have hq1 : Real.exp (-(ρ * d)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hterm : ∀ k : ℕ, F (N - k) = ENNReal.ofReal (ρ * Real.exp (ρ * (d * N))) *
      ENNReal.ofReal (Real.exp (-(ρ * d)) ^ k) := fun k => by
    have hc : Real.exp (d * ((N - k : ℤ) : ℝ)) ≤ X := (hmem _).2 (by omega)
    simp only [hF]
    rw [ite_eq_left hc, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring
  show ∑' k : ℕ, F (N - k) ≤ _
  rw [tsum_congr hterm, ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
    (fun k => pow_nonneg hq0 k) (summable_geometric_of_lt_one hq0 hq1),
    tsum_geometric_of_lt_one hq0 hq1, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hXN : Real.exp (ρ * (d * N)) ≤ X ^ ρ := by
    have h1 : Real.exp (d * N) ≤ X := (hmem N).2 le_rfl
    calc Real.exp (ρ * (d * N)) = Real.exp (d * N) ^ ρ := by
          rw [← Real.exp_mul]; ring_nf
      _ ≤ X ^ ρ := Real.rpow_le_rpow (Real.exp_pos _).le h1 hρ.le
  have h1q : 0 < 1 - Real.exp (-(ρ * d)) := by linarith
  calc ρ * Real.exp (ρ * (d * N)) * (1 - Real.exp (-(ρ * d)))⁻¹
      ≤ ρ * X ^ ρ * (1 - Real.exp (-(ρ * d)))⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXN hρ.le) (inv_nonneg.2 h1q.le)
    _ = ρ / (1 - Real.exp (-(ρ * d))) * X ^ ρ := by ring

/-- `(X/γ³)^r ≤ e⁶ X^r` for `0 < γ ≤ 1` (as `γ^{-6γ} ≤ e⁶`). -/
theorem div_pow_three_rpow_le {g X : ℝ} (hg : 0 < g) (hX : 0 ≤ X) :
    (X / g ^ 3) ^ r g ≤ Real.exp 6 * X ^ r g := by
  have hlog : -1 ≤ g * Real.log g := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.2 hg)
    rw [Real.log_inv] at h
    have e : g * (g⁻¹ - 1) = 1 - g := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h hg.le]
  have hg3 : 0 < g ^ 3 := by positivity
  rw [Real.div_rpow hX hg3.le, div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hX _)
  rw [Real.rpow_def_of_pos hg3, ← Real.exp_neg, Real.exp_le_exp, Real.log_pow]
  show -(((3 : ℕ) : ℝ) * Real.log g * (2 * g)) ≤ 6
  push_cast
  nlinarith

/-! ### The surplus identity for the inner pieces -/

/-- If `v = Σ a_i + Σ b_i + c` with nonnegative terms, then
`Σ_i b_i (v^γ - b_i^γ) ≤ v^p - Σ a_i^p - Σ b_i^p - c^p` (line 1123). -/
theorem surplus_pointwise_inner {ι : Type*} [Fintype ι] {g : ℝ} (hg : 0 < g) {v c : ℝ}
    {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : 0 ≤ c)
    (hv : v = ∑ i, a i + ∑ i, b i + c) :
    ∑ i, b i * (v ^ g - b i ^ g) ≤ v ^ p g - ∑ i, a i ^ p g - ∑ i, b i ^ p g - c ^ p g := by
  have hA : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha i
  have hB : 0 ≤ ∑ i, b i := Finset.sum_nonneg fun i _ => hb i
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have hpow : ∀ u : ℝ, 0 ≤ u → u ^ p g = u * u ^ g := fun u hu =>
    Real.rpow_one_add' hu (by linarith)
  have hai : ∀ i, a i ≤ v := fun i => by
    have := Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
    linarith
  have hcv : c ≤ v := by linarith
  have h1 : ∑ i, a i ^ p g ≤ ∑ i, a i * v ^ g := Finset.sum_le_sum fun i _ => by
    rw [hpow _ (ha i)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ha i) (hai i) hg.le) (ha i)
  have h2 : ∑ i, b i * (v ^ g - b i ^ g) = ∑ i, b i * v ^ g - ∑ i, b i ^ p g := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hpow _ (hb i)]; ring
  have h3 : c ^ p g ≤ c * v ^ g := by
    rw [hpow c hc]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc hcv hg.le) hc
  have h4 : v * v ^ g = ∑ i, a i * v ^ g + ∑ i, b i * v ^ g + c * v ^ g := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, ← add_mul, ← hv]
  rw [hpow v hv0, h2]
  linarith

/-- **Surplus identity, integrated** (line 1123): if `V = Σ A_i + Σ B_i + R` with nonnegative
measurable terms and `V` is a potential, then `L₁ ∫ f ≤ 𝒫(V) - Σ 𝒫(A_i) - Σ 𝒫(B_i) - 𝒫(R)` for
every `f` with `0 ≤ f ≤ V^p - Σ A_i^p - Σ B_i^p - R^p`. -/
theorem integral_le_surplus_of_le {ι : Type*} [Fintype ι] {g : ℝ} (hg : 0 < g)
    {V R f : Plane → ℝ} {A B : ι → Plane → ℝ} (hV : IsPot g V) (hAm : ∀ i, Measurable (A i))
    (hA0 : ∀ i y, 0 ≤ A i y) (hBm : ∀ i, Measurable (B i)) (hB0 : ∀ i y, 0 ≤ B i y)
    (hRm : Measurable R) (hR0 : ∀ y, 0 ≤ R y) (hdec : ∀ y, V y = ∑ i, A i y + ∑ i, B i y + R y)
    (hf0 : ∀ y, 0 ≤ f y)
    (hf : ∀ y, f y ≤ V y ^ p g - ∑ i, A i y ^ p g - ∑ i, B i y ^ p g - R y ^ p g) :
    L1 g * ∫ y, f y ≤ price g V - ∑ i, price g (A i) - ∑ i, price g (B i) - price g R := by
  have hAV : ∀ i y, A i y ≤ V y := fun i y => by
    have h1 := Finset.single_le_sum (fun j _ => hA0 j y) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ j, B j y := Finset.sum_nonneg fun j _ => hB0 j y
    linarith [hdec y, hR0 y]
  have hBV : ∀ i y, B i y ≤ V y := fun i y => by
    have h1 := Finset.single_le_sum (fun j _ => hB0 j y) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ j, A j y := Finset.sum_nonneg fun j _ => hA0 j y
    linarith [hdec y, hR0 y]
  have hRV : ∀ y, R y ≤ V y := fun y => by
    have h1 : 0 ≤ ∑ j, A j y := Finset.sum_nonneg fun j _ => hA0 j y
    have h2 : 0 ≤ ∑ j, B j y := Finset.sum_nonneg fun j _ => hB0 j y
    linarith [hdec y]
  have hAp : ∀ i, IsPot g (A i) := fun i => hV.of_le (hAm i) (hA0 i) (hAV i)
  have hBp : ∀ i, IsPot g (B i) := fun i => hV.of_le (hBm i) (hB0 i) (hBV i)
  have hRp : IsPot g R := hV.of_le hRm hR0 hRV
  have iV := integrable_rpow_p hg hV.nonneg hV.memLp
  have iA : ∀ i, Integrable fun y => A i y ^ p g := fun i =>
    integrable_rpow_p hg (hAp i).nonneg (hAp i).memLp
  have iB : ∀ i, Integrable fun y => B i y ^ p g := fun i =>
    integrable_rpow_p hg (hBp i).nonneg (hBp i).memLp
  have iR := integrable_rpow_p hg hRp.nonneg hRp.memLp
  have iSA : Integrable fun y => ∑ i, A i y ^ p g := integrable_finsetSum _ fun i _ => iA i
  have iSB : Integrable fun y => ∑ i, B i y ^ p g := integrable_finsetSum _ fun i _ => iB i
  have i1 : Integrable fun y => V y ^ p g - ∑ i, A i y ^ p g := iV.sub iSA
  have i2 : Integrable fun y => V y ^ p g - ∑ i, A i y ^ p g - ∑ i, B i y ^ p g := i1.sub iSB
  have i3 : Integrable fun y =>
      V y ^ p g - ∑ i, A i y ^ p g - ∑ i, B i y ^ p g - R y ^ p g := i2.sub iR
  have key : (∫ y, V y ^ p g) - ∑ i, (∫ y, A i y ^ p g) - ∑ i, (∫ y, B i y ^ p g) -
      ∫ y, R y ^ p g = ∫ y, (V y ^ p g - ∑ i, A i y ^ p g - ∑ i, B i y ^ p g - R y ^ p g) := by
    rw [integral_sub i2 iR, integral_sub i1 iSB, integral_sub iV iSA,
      integral_finsetSum _ fun i _ => iA i, integral_finsetSum _ fun i _ => iB i]
  simp only [price_eq]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, ← mul_sub, ← mul_sub, key]
  exact mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (Eventually.of_forall hf0) i3
    (Eventually.of_forall hf)) (LTSmallExp.L1_nonneg g)

/-! ### Poles and profiles -/

namespace Config

variable {ι : Type*} (cfg : Config ι) {g : ℝ}

/-- `p_i ≤ e t_i`, from (i): `|log(p_i/t_i)| ≤ e^{-cJ} ≤ 1` (line 1124). -/
theorem pl_le_t {c β ν c₀ : ℝ} (hg : 0 < g) (hc : 0 < c) (hb : cfg.Basic g)
    (h : cfg.Hyp g c β ν c₀) (i : ι) : cfg.pl g i ≤ Real.exp 1 * cfg.t i := by
  have ht := hb.t_pos i
  rcases (cfg.pl_nonneg g i).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  have hle : Real.log (cfg.pl g i / cfg.t i) ≤ 1 :=
    (le_abs_self _).trans ((h.pole_close i).trans
      (Real.exp_le_one_iff.2 (by nlinarith [Scales.J_pos hg])))
  have := (Real.log_le_iff_le_exp (div_pos hpos ht)).1 hle
  rwa [div_le_iff₀ ht] at this

/-- `t_i ≤ e p_i` when `p_i > 0`. -/
theorem t_le_pl {c β ν c₀ : ℝ} (hg : 0 < g) (hc : 0 < c) (hb : cfg.Basic g)
    (h : cfg.Hyp g c β ν c₀) {i : ι} (hpos : 0 < cfg.pl g i) :
    cfg.t i ≤ Real.exp 1 * cfg.pl g i := by
  have ht := hb.t_pos i
  have hle : -Real.log (cfg.pl g i / cfg.t i) ≤ 1 :=
    (neg_le_abs _).trans ((h.pole_close i).trans
      (Real.exp_le_one_iff.2 (by nlinarith [Scales.J_pos hg])))
  rw [← Real.log_inv, inv_div] at hle
  have := (Real.log_le_iff_le_exp (div_pos ht hpos)).1 hle
  rwa [div_le_iff₀ hpos] at this

/-- `p_i^r ≤ e² t_i^r`. -/
theorem pl_rpow_le {c β ν c₀ : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hc : 0 < c) (hb : cfg.Basic g)
    (h : cfg.Hyp g c β ν c₀) (i : ι) : cfg.pl g i ^ r g ≤ Real.exp 2 * cfg.t i ^ r g := by
  have ht := hb.t_pos i
  calc cfg.pl g i ^ r g ≤ (Real.exp 1 * cfg.t i) ^ r g :=
        Real.rpow_le_rpow (cfg.pl_nonneg g i) (cfg.pl_le_t hg hc hb h i)
          (LTFixedRank.Exps.r_pos hg).le
    _ = Real.exp (r g) * cfg.t i ^ r g := by
        rw [Real.mul_rpow (Real.exp_pos _).le ht.le, ← Real.exp_mul, one_mul]
    _ ≤ Real.exp 2 * cfg.t i ^ r g :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by show 2 * g ≤ 2; linarith))
          (Real.rpow_nonneg ht.le _)

theorem W_pos_of_D_pos {j : ι} {y : Plane} (hD : 0 < cfg.D g j y) : 0 < cfg.W g y := by
  unfold D at hD
  by_cases hy : y ∈ cfg.inner j
  · rwa [Set.indicator_of_mem hy] at hD
  · rw [Set.indicator_of_notMem hy] at hD
    exact absurd hD (lt_irrefl 0)

theorem sub_Hmax_pos {y : Plane} (hW : 0 < cfg.W g y) : 0 < cfg.V y - cfg.Hmax g y := by
  unfold W at hW
  rcases lt_max_iff.1 hW with h | h
  · exact h
  · exact absurd h (lt_irrefl 0)

theorem V_pos_of_W_pos {y : Plane} (hW : 0 < cfg.W g y) : 0 < cfg.V y := by
  linarith [cfg.sub_Hmax_pos hW, cfg.Hmax_nonneg g y]

/-- On `{W > 0}` every profile lies below `V`: `H_i < V`. -/
theorem profile_lt_V [Finite ι] {y : Plane} (hW : 0 < cfg.W g y) (i : ι) :
    profile g (cfg.t i) (cfg.x i) y < cfg.V y := by
  have h2 : profile g (cfg.t i) (cfg.x i) y ≤ cfg.Hmax g y :=
    le_ciSup (f := fun i => profile g (cfg.t i) (cfg.x i) y) (Set.finite_range _).bddAbove i
  linarith [cfg.sub_Hmax_pos hW]

end Config

/-! ### The inner pieces -/

/-- The profile bound on `{D_j > 0}` with the constant `e²`, once `2·10⁵ γ^{0.961} ≤ 1`. -/
theorem inner_profile_explicit (c β ν c₀ : ℝ) : ∀ᶠ g in 𝓝[>] 0,
    ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
      ∀ (j : ι) (y : Plane), 0 < cfg.D g j y → cfg.t j ^ r g ≤ Real.exp 2 * cfg.V y ^ g := by
  filter_upwards [eventually_le_of_tendsto (tendsto_rpow_nhdsGT_zero
      (by norm_num : (0 : ℝ) < 961 / 1000)) (by norm_num : (0 : ℝ) < 1 / (2 * 10 ^ 5)),
    eventually_mem_nhdsWithin] with g hgK (hg : 0 < g)
  intro ι _ cfg hb h j y hD
  have ht := hb.t_pos j
  have hprof := cfg.profile_lt_V (cfg.W_pos_of_D_pos hD) j
  have hdist := h.inner_support j y hD.ne'
  have hK := Scales.K_pos hg
  have hgK' : g * Scales.K g = g ^ (961 / 1000 : ℝ) := by
    rw [Scales.K, ← Real.rpow_one_add' hg.le (by norm_num)]; norm_num
  rw [lt_div_iff₀ ht] at hdist
  have htd : 10 ^ 5 * cfg.t j * dist y (cfg.x j) ≤ 10 ^ 5 * (2 * Scales.K g) := by
    nlinarith
  have hlow : Real.exp (-(1 / g)) * cfg.t j ^ 2 * Real.exp (-(10 ^ 5 * (2 * Scales.K g))) ≤
      cfg.V y := by
    refine le_trans ?_ hprof.le
    unfold profile
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  have hpow := Real.rpow_le_rpow (by positivity) hlow hg.le
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.exp_mul, ← Real.exp_mul] at hpow
  have ht2 : (cfg.t j ^ 2) ^ g = cfg.t j ^ r g := by
    rw [show r g = 2 * g from rfl, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
  have e1 : -(1 / g) * g = -1 := by field_simp
  rw [ht2, e1] at hpow
  have e2 : Real.exp (-1) ≤ Real.exp (-(10 ^ 5 * (2 * Scales.K g)) * g) :=
    Real.exp_le_exp.2 (by nlinarith)
  have e3 : Real.exp 2 * Real.exp (-1) * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  calc cfg.t j ^ r g = Real.exp 2 * (Real.exp (-1) * cfg.t j ^ r g * Real.exp (-1)) := by
        linear_combination (-(cfg.t j ^ r g)) * e3
    _ ≤ Real.exp 2 * cfg.V y ^ g :=
        mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left e2
          (by positivity)) hpow) (Real.exp_pos _).le

theorem inner_profile : InnerProfileStatement :=
  ⟨Real.exp 2, Real.exp_pos 2, inner_profile_explicit⟩

/-- The weighted inner masses with the constant `e²/c_L`, `c_L/γ ≤ L₁`. -/
theorem inner_mass_explicit {cL : ℝ} (hcL : 0 < cL)
    (hL1 : ∀ γ : ℝ, 0 < γ → γ ≤ 1 → cL / γ ≤ L1 γ) (c β ν c₀ : ℝ) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ →
      ∑ j, cfg.t j ^ r g * cfg.mp g j ≤ Real.exp 2 / cL * g * (cfg.Pin g + cfg.surplus g) := by
  filter_upwards [inner_profile_explicit c β ν c₀, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)]
    with g hprof hg
  obtain ⟨hg0, hg1⟩ := hg
  intro ι _ cfg hb h
  have hP := hprof ι cfg hb h
  obtain ⟨MV, hMV⟩ := hb.V_bdd
  have hVi : Integrable cfg.V := memLp_one_iff_integrable.1
    (hb.V_compact.memLp_of_bound hb.V_meas.aestronglyMeasurable MV
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (hb.V_nonneg y)]; exact hMV ⟨y, rfl⟩))
  have hDi : ∀ j, Integrable (cfg.D g j) := fun j =>
    hVi.mono' (cfg.measurable_D g hb j).aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (cfg.D_nonneg g j y)]; exact cfg.D_le_V g hb.V_nonneg j y)
  have iDV : ∀ j, Integrable fun y => cfg.D g j y * cfg.V y ^ g := fun j =>
    (hDi j).mul_bdd (hb.V_meas.pow_const g).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hb.V_nonneg y) _)]
        exact Real.rpow_le_rpow (hb.V_nonneg y) (hMV ⟨y, rfl⟩) hg0.le)
  have iDp : ∀ j, Integrable fun y => cfg.D g j y ^ p g := fun j =>
    integrable_rpow_p hg0 (cfg.D_nonneg g j) (cfg.isPot_D g hb j).memLp
  have hsplitpt : ∀ j y, cfg.D g j y * cfg.V y ^ g =
      cfg.D g j y ^ p g + cfg.D g j y * (cfg.V y ^ g - cfg.D g j y ^ g) := fun j y => by
    rw [show p g = 1 + g from rfl, Real.rpow_one_add' (cfg.D_nonneg g j y) (by linarith)]
    ring
  have iH : ∀ j, Integrable fun y => cfg.D g j y * (cfg.V y ^ g - cfg.D g j y ^ g) := fun j =>
    ((iDV j).sub (iDp j)).congr (Eventually.of_forall fun y => by
      simp only [Pi.sub_apply]
      rw [hsplitpt j y]
      ring)
  have hsurp : L1 g * ∫ y, ∑ j, cfg.D g j y * (cfg.V y ^ g - cfg.D g j y ^ g) ≤
      cfg.surplus g := by
    have := integral_le_surplus_of_le hg0 (cfg.isPot_V g hb) (cfg.measurable_Y g hb)
      (cfg.Y_nonneg g hb.V_nonneg) (cfg.measurable_D g hb) (cfg.D_nonneg g)
      (cfg.measurable_R g hb) (cfg.R_nonneg g) (cfg.decomp g hb)
      (f := fun y => ∑ j, cfg.D g j y * (cfg.V y ^ g - cfg.D g j y ^ g))
      (fun y => Finset.sum_nonneg fun j _ => mul_nonneg (cfg.D_nonneg g j y)
        (sub_nonneg.2 (Real.rpow_le_rpow (cfg.D_nonneg g j y) (cfg.D_le_V g hb.V_nonneg j y)
          hg0.le)))
      (fun y => surplus_pointwise_inner hg0 (fun i => cfg.Y_nonneg g hb.V_nonneg i y)
        (fun i => cfg.D_nonneg g i y) (cfg.R_nonneg g y) (cfg.decomp g hb y))
    simpa [Config.surplus, Config.Pin] using this
  have hPin : L1 g * ∑ j, ∫ y, cfg.D g j y ^ p g = cfg.Pin g := by
    rw [Config.Pin, Finset.mul_sum]
    simp only [price_eq]
  have hsplit : ∑ j, ∫ y, cfg.D g j y * cfg.V y ^ g = (∑ j, ∫ y, cfg.D g j y ^ p g) +
      ∫ y, ∑ j, cfg.D g j y * (cfg.V y ^ g - cfg.D g j y ^ g) := by
    have hj : ∀ j, ∫ y, cfg.D g j y * cfg.V y ^ g = (∫ y, cfg.D g j y ^ p g) +
        ∫ y, cfg.D g j y * (cfg.V y ^ g - cfg.D g j y ^ g) := fun j => by
      rw [← integral_add (iDp j) (iH j)]
      exact integral_congr_ae (Eventually.of_forall fun y => hsplitpt j y)
    rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_add_distrib,
      integral_finsetSum _ fun j _ => iH j]
  have hmain : ∑ j, cfg.t j ^ r g * cfg.mp g j ≤
      Real.exp 2 * ∑ j, ∫ y, cfg.D g j y * cfg.V y ^ g := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [show cfg.mp g j = ∫ y, cfg.D g j y from rfl, ← integral_const_mul, ← integral_const_mul]
    refine integral_mono ((hDi j).const_mul _) ((iDV j).const_mul _) fun y => ?_
    rcases (cfg.D_nonneg g j y).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · calc cfg.t j ^ r g * cfg.D g j y ≤ Real.exp 2 * cfg.V y ^ g * cfg.D g j y :=
            mul_le_mul_of_nonneg_right (hP j y hpos) hpos.le
        _ = Real.exp 2 * (cfg.D g j y * cfg.V y ^ g) := by ring
  have hfin : L1 g * ∑ j, ∫ y, cfg.D g j y * cfg.V y ^ g ≤ cfg.Pin g + cfg.surplus g := by
    rw [hsplit, mul_add, hPin]
    linarith [hsurp]
  have hS0 : 0 ≤ ∑ j, ∫ y, cfg.D g j y * cfg.V y ^ g := Finset.sum_nonneg fun j _ =>
    integral_nonneg fun y => mul_nonneg (cfg.D_nonneg g j y) (Real.rpow_nonneg (hb.V_nonneg y) _)
  have hX : ∑ j, ∫ y, cfg.D g j y * cfg.V y ^ g ≤ g / cL * (cfg.Pin g + cfg.surplus g) := by
    have h1 : cL / g * ∑ j, ∫ y, cfg.D g j y * cfg.V y ^ g ≤ cfg.Pin g + cfg.surplus g :=
      (mul_le_mul_of_nonneg_right (hL1 g hg0 hg1.le) hS0).trans hfin
    rw [div_mul_eq_mul_div, div_le_iff₀ hg0] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hcL]
    linarith
  calc ∑ j, cfg.t j ^ r g * cfg.mp g j ≤ Real.exp 2 * ∑ j, ∫ y, cfg.D g j y * cfg.V y ^ g := hmain
    _ ≤ Real.exp 2 * (g / cL * (cfg.Pin g + cfg.surplus g)) :=
        mul_le_mul_of_nonneg_left hX (Real.exp_pos _).le
    _ = Real.exp 2 / cL * g * (cfg.Pin g + cfg.surplus g) := by ring

theorem inner_mass : InnerMassStatement := by
  obtain ⟨cL, hcL, hL1⟩ := LTFixedRank.L1_lower
  exact ⟨Real.exp 2 / cL, by positivity, inner_mass_explicit hcL hL1⟩

/-! ### (smear) -/

namespace Config

variable {ι : Type*} (cfg : Config ι) {g : ℝ}

/-- `t_j^r ∫Z_j ≤ C_Z (K/(cJ))² t_j^r m'_j + πT² e^{-cdJ/2} 1_{L_j<T} t_j^r e^{-2L_j}`, from
`∫Z_j = C_Z (K/L_j)² m'_j + 1_{L_j<T} π L_j² e^{-2(1+d/4)L_j}` and `cJ ≤ L_j ≤ T`. -/
theorem rpow_mul_integral_Zj_le {c β ν c₀ CZ : ℝ} (hg : 0 < g) (hc : 0 < c) (hCZ : 0 ≤ CZ)
    (hb : cfg.Basic g) (h : cfg.Hyp g c β ν c₀) (j : ι) :
    cfg.t j ^ r g * ∫ y, cfg.Zj g CZ j y ≤
      CZ * (Scales.K g / (c * Scales.J g)) ^ 2 * (cfg.t j ^ r g * cfg.mp g j) +
      Real.pi * Scales.T₀ g ^ 2 * Real.exp (-(c / 2 * (Scales.d₀' g * Scales.J g))) *
        (if cfg.aper j < Scales.T₀ g then cfg.t j ^ r g * Real.exp (-(2 * cfg.aper j))
          else 0) := by
  have hJ := Scales.J_pos hg
  have hK := Scales.K_pos hg
  have hL := (mul_pos hc hJ).trans_le (h.aper_ge j)
  have ht := hb.t_pos j
  have hπ := Real.pi_pos
  have hρ : 0 ≤ cfg.aper j / cfg.t j := div_nonneg hL.le ht.le
  have hint : ∫ y, cfg.Zj g CZ j y =
      Real.pi * (cfg.aper j / cfg.t j) ^ 2 * (cfg.cfirst g CZ j + cfg.csecond g j) := by
    unfold Zj
    rw [integral_indicator_const (s := cfg.Vd j) _ measurableSet_ball, cfg.volume_real_Vd j hρ,
      smul_eq_mul]
    rfl
  have hfirst : Real.pi * (cfg.aper j / cfg.t j) ^ 2 * cfg.cfirst g CZ j =
      CZ * (Scales.K g / cfg.aper j) ^ 2 * cfg.mp g j := by
    unfold cfirst
    field_simp
  have hKL : (Scales.K g / cfg.aper j) ^ 2 ≤ (Scales.K g / (c * Scales.J g)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (Scales.K_pos hg).le
      (by positivity) (h.aper_ge j)) 2
  have hsecond : cfg.t j ^ r g * (Real.pi * (cfg.aper j / cfg.t j) ^ 2 * cfg.csecond g j) ≤
      Real.pi * Scales.T₀ g ^ 2 * Real.exp (-(c / 2 * (Scales.d₀' g * Scales.J g))) *
        (if cfg.aper j < Scales.T₀ g then cfg.t j ^ r g * Real.exp (-(2 * cfg.aper j))
          else 0) := by
    unfold csecond
    split_ifs with hlt
    · have e1 : (cfg.aper j / cfg.t j) ^ 2 *
          (cfg.t j ^ 2 * Real.exp (-(2 * (1 + Scales.d₀' g / 4) * cfg.aper j))) =
          cfg.aper j ^ 2 * Real.exp (-(2 * (1 + Scales.d₀' g / 4) * cfg.aper j)) := by
        field_simp
      have hexp : Real.exp (-(2 * (1 + Scales.d₀' g / 4) * cfg.aper j)) ≤
          Real.exp (-(c / 2 * (Scales.d₀' g * Scales.J g))) * Real.exp (-(2 * cfg.aper j)) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith [mul_nonneg (Scales.d₀'_pos hg).le (sub_nonneg.2 (h.aper_ge j))]
      have hL2 : cfg.aper j ^ 2 ≤ Scales.T₀ g ^ 2 := pow_le_pow_left₀ hL.le (h.aper_le j) 2
      calc cfg.t j ^ r g * (Real.pi * (cfg.aper j / cfg.t j) ^ 2 *
            (cfg.t j ^ 2 * Real.exp (-(2 * (1 + Scales.d₀' g / 4) * cfg.aper j))))
          = Real.pi * cfg.t j ^ r g *
            (cfg.aper j ^ 2 * Real.exp (-(2 * (1 + Scales.d₀' g / 4) * cfg.aper j))) := by
            rw [← e1]; ring
        _ ≤ Real.pi * cfg.t j ^ r g * (Scales.T₀ g ^ 2 *
            (Real.exp (-(c / 2 * (Scales.d₀' g * Scales.J g))) *
              Real.exp (-(2 * cfg.aper j)))) := by gcongr
        _ = _ := by ring
    · simp
  rw [hint]
  calc cfg.t j ^ r g * (Real.pi * (cfg.aper j / cfg.t j) ^ 2 *
        (cfg.cfirst g CZ j + cfg.csecond g j))
      = cfg.t j ^ r g * (Real.pi * (cfg.aper j / cfg.t j) ^ 2 * cfg.cfirst g CZ j) +
        cfg.t j ^ r g * (Real.pi * (cfg.aper j / cfg.t j) ^ 2 * cfg.csecond g j) := by ring
    _ = CZ * (Scales.K g / cfg.aper j) ^ 2 * (cfg.t j ^ r g * cfg.mp g j) +
        cfg.t j ^ r g * (Real.pi * (cfg.aper j / cfg.t j) ^ 2 * cfg.csecond g j) := by
        rw [hfirst]; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKL hCZ)
        (mul_nonneg (Real.rpow_nonneg ht.le _) (cfg.mp_nonneg j))) hsecond

end Config

/-- **(smear)**, proof (lines 1428–1432). Summing over the bands first,
`Σ_{κ_n ≤ γ^{-3} p_j} r κ_n^r ≤ (3/d) γ^{-6γ} p_j^r ≤ (3e⁶/d) p_j^r` (`tsum_band_le`); then
`p_j^r ≤ e² t_j^r`, `rpow_mul_integral_Zj_le`, the weighted inner masses and (BoundaryBound),
and `T²e^{-cdJ/2}/d = o(γ^m)`. -/
theorem smear : SmearStatement := by
  intro c hc CZ hCZ
  obtain ⟨cL, hcL, hL1⟩ := LTFixedRank.L1_lower
  refine ⟨3 * Real.exp 8 * CZ * (Real.exp 2 / cL) / c ^ 2 + 1, by positivity, ?_⟩
  intro β ν c₀ m ε hε
  set K₀ : ℝ := 3 * Real.exp 8 * Real.pi * Real.exp 20 with hK₀def
  have hK₀ : 0 < K₀ := by positivity
  filter_upwards [inner_mass_explicit hcL hL1 c β ν c₀,
    eventually_le_of_tendsto (tendsto_rpow_mul_exp_neg_rpow (-(146 / 1000) - m)
      (a := 20 / 1000) (b := c / 2) (by norm_num) (by positivity)) (div_pos hε hK₀),
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with g hmass hsm hg
  obtain ⟨hg0, hg1⟩ := hg
  intro ι _ cfg B hb h hB
  have hd0 : 0 < Scales.d₀' g := Scales.d₀'_pos hg0
  have hd1 : Scales.d₀' g ≤ 1 := Real.rpow_le_one hg0.le hg1.le (by norm_num)
  have hJ := Scales.J_pos hg0
  have hK := Scales.K_pos hg0
  have hr0 : 0 < r g := LTFixedRank.Exps.r_pos hg0
  have hg3 : 0 < g ^ 3 := by positivity
  have hZi : ∀ j, Integrable (cfg.Zj g CZ j) := fun j =>
    (integrable_indicator_iff (s := cfg.Vd j) measurableSet_ball).2
      (integrableOn_const measure_ball_lt_top.ne)
  have hI0 : ∀ j, 0 ≤ ∫ y, cfg.Zj g CZ j y := fun j =>
    integral_nonneg fun y => cfg.Zj_nonneg hCZ j y
  -- the band sum as a sum over the sites
  have hstep : ∀ n : ℤ, ENNReal.ofReal (r g * Real.exp (r g * (Scales.d₀' g * n))) *
      ENNReal.ofReal (∫ y, ∑ j ∈ Finset.univ.filter
        (fun j => g ^ 3 ≤ cfg.pl g j / bandMom g n), cfg.Zj g CZ j y) =
      ∑ j, ENNReal.ofReal (∫ y, cfg.Zj g CZ j y) *
        (if Real.exp (Scales.d₀' g * n) ≤ cfg.pl g j / g ^ 3 then
          ENNReal.ofReal (r g * Real.exp (r g * (Scales.d₀' g * n))) else 0) := by
    intro n
    rw [integral_finsetSum _ fun j _ => hZi j, ENNReal.ofReal_sum_of_nonneg fun j _ => hI0 j,
      Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff : g ^ 3 ≤ cfg.pl g j / bandMom g n ↔
        Real.exp (Scales.d₀' g * n) ≤ cfg.pl g j / g ^ 3 := by
      rw [show bandMom g n = Real.exp (Scales.d₀' g * n) from rfl,
        le_div_iff₀ (Real.exp_pos _), le_div_iff₀ hg3, mul_comm (g ^ 3)]
    by_cases hcnd : Real.exp (Scales.d₀' g * n) ≤ cfg.pl g j / g ^ 3
    · rw [ite_eq_left (hiff.2 hcnd), ite_eq_left hcnd, mul_comm]
    · rw [ite_eq_right (fun h' => hcnd (hiff.1 h')), ite_eq_right hcnd, mul_zero, mul_zero]
  -- summing over the bands first
  have hj : ∀ j, ∑' n : ℤ, (if Real.exp (Scales.d₀' g * n) ≤ cfg.pl g j / g ^ 3 then
      ENNReal.ofReal (r g * Real.exp (r g * (Scales.d₀' g * n))) else 0) ≤
      ENNReal.ofReal (3 * Real.exp 6 / Scales.d₀' g * cfg.pl g j ^ r g) := by
    intro j
    rcases (cfg.pl_nonneg g j).eq_or_lt with h0 | hpos
    · have hz : ∀ n : ℤ, (if Real.exp (Scales.d₀' g * n) ≤ cfg.pl g j / g ^ 3 then
          ENNReal.ofReal (r g * Real.exp (r g * (Scales.d₀' g * n))) else 0) = 0 := fun n => by
        rw [← h0, zero_div]
        exact ite_eq_right (not_le.2 (Real.exp_pos _))
      rw [tsum_congr hz, tsum_zero]
      exact zero_le
    · refine (tsum_band_le hd0 (div_pos hpos hg3) hr0).trans (ENNReal.ofReal_le_ofReal ?_)
      have hrd : r g * Scales.d₀' g ≤ 2 := by
        show 2 * g * Scales.d₀' g ≤ 2
        nlinarith [mul_le_mul hg1.le hd1 hd0.le zero_le_one]
      have h1 := div_one_add_le_one_sub_exp (by positivity : 0 ≤ r g * Scales.d₀' g)
      have hden : r g / (1 - Real.exp (-(r g * Scales.d₀' g))) ≤ 3 / Scales.d₀' g := by
        calc r g / (1 - Real.exp (-(r g * Scales.d₀' g)))
            ≤ r g / (r g * Scales.d₀' g / (1 + r g * Scales.d₀' g)) :=
              div_le_div_of_nonneg_left hr0.le (by positivity) h1
          _ = (1 + r g * Scales.d₀' g) / Scales.d₀' g := by field_simp
          _ ≤ 3 / Scales.d₀' g := div_le_div_of_nonneg_right (by linarith) hd0.le
      calc r g / (1 - Real.exp (-(r g * Scales.d₀' g))) * (cfg.pl g j / g ^ 3) ^ r g
          ≤ 3 / Scales.d₀' g * (Real.exp 6 * cfg.pl g j ^ r g) :=
            mul_le_mul hden (div_pow_three_rpow_le hg0 hpos.le)
              (Real.rpow_nonneg (div_pos hpos hg3).le _) (by positivity)
        _ = 3 * Real.exp 6 / Scales.d₀' g * cfg.pl g j ^ r g := by ring
  -- the real estimate
  have hsum : ∑ i, (if cfg.aper i < Scales.T₀ g then
      cfg.t i ^ r g * Real.exp (-(2 * cfg.aper i)) else 0) ≤ Real.exp 20 * B := by
    have hB' : Real.exp (-20) * ∑ i, (if cfg.aper i < Scales.T₀ g then
        cfg.t i ^ r g * Real.exp (-(2 * cfg.aper i)) else 0) ≤ B := hB
    have := mul_le_mul_of_nonneg_left hB' (Real.exp_pos 20).le
    rwa [← mul_assoc, ← Real.exp_add, show (20 : ℝ) + -20 = 0 by norm_num, Real.exp_zero,
      one_mul] at this
  have hB0 : 0 ≤ B := le_trans (mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ => by
    have := hb.t_pos i
    split_ifs
    · positivity
    · exact le_rfl)) hB
  have hPS : 0 ≤ cfg.Pin g + cfg.surplus g :=
    add_nonneg (cfg.Pin_nonneg g) (cfg.surplus_nonneg g hg0 hb)
  have hmass' := hmass ι cfg hb h
  have hsite : ∀ j, (∫ y, cfg.Zj g CZ j y) * (3 * Real.exp 6 / Scales.d₀' g * cfg.pl g j ^ r g) ≤
      3 * Real.exp 8 / Scales.d₀' g * (CZ * (Scales.K g / (c * Scales.J g)) ^ 2 *
        (cfg.t j ^ r g * cfg.mp g j) + Real.pi * Scales.T₀ g ^ 2 *
          Real.exp (-(c / 2 * (Scales.d₀' g * Scales.J g))) *
          (if cfg.aper j < Scales.T₀ g then cfg.t j ^ r g * Real.exp (-(2 * cfg.aper j))
            else 0)) := by
    intro j
    have h1 := cfg.pl_rpow_le hg0 hg1.le hc hb h j
    have h2 := cfg.rpow_mul_integral_Zj_le hg0 hc hCZ hb h j
    have e8 : Real.exp 8 = Real.exp 6 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    calc (∫ y, cfg.Zj g CZ j y) * (3 * Real.exp 6 / Scales.d₀' g * cfg.pl g j ^ r g)
        ≤ (∫ y, cfg.Zj g CZ j y) *
            (3 * Real.exp 6 / Scales.d₀' g * (Real.exp 2 * cfg.t j ^ r g)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (hI0 j)
      _ = 3 * Real.exp 8 / Scales.d₀' g * (cfg.t j ^ r g * ∫ y, cfg.Zj g CZ j y) := by
          rw [e8]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have eT : Scales.T₀ g ^ 2 / Scales.d₀' g = g ^ (m : ℝ) * g ^ (-(146 / 1000 : ℝ) - m) := by
    rw [← Real.rpow_add hg0, Scales.T₀, Scales.d₀', ← Real.rpow_natCast,
      ← Real.rpow_mul hg0.le, ← Real.rpow_sub hg0]
    congr 1
    push_cast
    ring
  have eE : Real.exp (-(c / 2 * (Scales.d₀' g * Scales.J g))) =
      Real.exp (-(c / 2 * g ^ (-(20 / 1000 : ℝ)))) := by
    rw [Scales.d₀', Scales.J, ← Real.rpow_add hg0]; norm_num
  have hkey : K₀ * (Scales.T₀ g ^ 2 / Scales.d₀' g *
      Real.exp (-(c / 2 * (Scales.d₀' g * Scales.J g)))) ≤ ε * g ^ m := by
    rw [eT, eE]
    calc K₀ * (g ^ (m : ℝ) * g ^ (-(146 / 1000 : ℝ) - m) *
          Real.exp (-(c / 2 * g ^ (-(20 / 1000 : ℝ)))))
        = K₀ * g ^ (m : ℝ) * (g ^ (-(146 / 1000 : ℝ) - m) *
            Real.exp (-(c / 2 * g ^ (-(20 / 1000 : ℝ))))) := by ring
      _ ≤ K₀ * g ^ (m : ℝ) * (ε / K₀) := mul_le_mul_of_nonneg_left hsm (by positivity)
      _ = ε * g ^ m := by rw [Real.rpow_natCast]; field_simp
  have hreal : ∑ j, (∫ y, cfg.Zj g CZ j y) *
      (3 * Real.exp 6 / Scales.d₀' g * cfg.pl g j ^ r g) ≤
      (3 * Real.exp 8 * CZ * (Real.exp 2 / cL) / c ^ 2 + 1) / Scales.d₀' g * g *
        (Scales.K g / Scales.J g) ^ 2 * (cfg.Pin g + cfg.surplus g) + ε * g ^ m * B := by
    calc _ ≤ ∑ j, 3 * Real.exp 8 / Scales.d₀' g * (CZ * (Scales.K g / (c * Scales.J g)) ^ 2 *
          (cfg.t j ^ r g * cfg.mp g j) + Real.pi * Scales.T₀ g ^ 2 *
            Real.exp (-(c / 2 * (Scales.d₀' g * Scales.J g))) *
            (if cfg.aper j < Scales.T₀ g then cfg.t j ^ r g * Real.exp (-(2 * cfg.aper j))
              else 0)) := Finset.sum_le_sum fun j _ => hsite j
      _ = 3 * Real.exp 8 / Scales.d₀' g * (CZ * (Scales.K g / (c * Scales.J g)) ^ 2 *
          ∑ j, cfg.t j ^ r g * cfg.mp g j + Real.pi * Scales.T₀ g ^ 2 *
            Real.exp (-(c / 2 * (Scales.d₀' g * Scales.J g))) *
            ∑ j, (if cfg.aper j < Scales.T₀ g then
              cfg.t j ^ r g * Real.exp (-(2 * cfg.aper j)) else 0)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 3 * Real.exp 8 / Scales.d₀' g * (CZ * (Scales.K g / (c * Scales.J g)) ^ 2 *
          (Real.exp 2 / cL * g * (cfg.Pin g + cfg.surplus g)) + Real.pi * Scales.T₀ g ^ 2 *
            Real.exp (-(c / 2 * (Scales.d₀' g * Scales.J g))) * (Real.exp 20 * B)) := by
          gcongr
      _ = 3 * Real.exp 8 * CZ * (Real.exp 2 / cL) / c ^ 2 / Scales.d₀' g * g *
            (Scales.K g / Scales.J g) ^ 2 * (cfg.Pin g + cfg.surplus g) +
          K₀ * (Scales.T₀ g ^ 2 / Scales.d₀' g *
            Real.exp (-(c / 2 * (Scales.d₀' g * Scales.J g)))) * B := by
          rw [hK₀def]; field_simp
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hd0.le)
              hg0.le) (sq_nonneg _)) hPS) (mul_le_mul_of_nonneg_right hkey hB0)
  rw [tsum_congr hstep, Summable.tsum_finsetSum fun j _ => CompleteLattice.summable,
    Finset.sum_congr rfl fun j _ => ENNReal.tsum_mul_left]
  calc _ ≤ ∑ j, ENNReal.ofReal (∫ y, cfg.Zj g CZ j y) *
        ENNReal.ofReal (3 * Real.exp 6 / Scales.d₀' g * cfg.pl g j ^ r g) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hj j) zero_le
    _ = ENNReal.ofReal (∑ j, (∫ y, cfg.Zj g CZ j y) *
        (3 * Real.exp 6 / Scales.d₀' g * cfg.pl g j ^ r g)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hI0 j)
          (mul_nonneg (by positivity) (Real.rpow_nonneg (cfg.pl_nonneg g j) _))]
        exact Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_mul (hI0 j)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-! ### (prof) -/

/-- If `2^n h ≤ p` and `p e^{-X} ≤ h` with `h > 0`, then `n log 2 ≤ X`. -/
theorem nat_mul_log_two_le {p hh X : ℝ} (hh0 : 0 < hh) {n : ℕ} (hl : 2 ^ n * hh ≤ p)
    (h1 : p * Real.exp (-X) ≤ hh) : (n : ℝ) * Real.log 2 ≤ X := by
  have h3 : 2 ^ n * Real.exp (-X) * hh ≤ 1 * hh := by
    have := mul_le_mul_of_nonneg_right hl (Real.exp_pos (-X)).le
    linarith
  have h2 := le_of_mul_le_mul_right h3 hh0
  have e : Real.exp (-X) * Real.exp X = 1 := by rw [← Real.exp_add]; simp
  have h5 : (2 : ℝ) ^ n ≤ Real.exp X :=
    calc (2 : ℝ) ^ n = 2 ^ n * Real.exp (-X) * Real.exp X := by rw [mul_assoc, e, mul_one]
      _ ≤ 1 * Real.exp X := mul_le_mul_of_nonneg_right h2 (Real.exp_pos X).le
      _ = Real.exp X := one_mul _
  have := Real.log_le_log (by positivity) h5
  rwa [Real.log_pow, Real.log_exp] at this

/-- `c₁ = log 2/(3·10⁵/2)`: a site of the class `2^k h ≤ p_i < 2^{k+1} h` has
`p_i|y - x_i| ≥ c₁ k`. -/
def profc₁ : ℝ := Real.log 2 / (3 / 2 * 10 ^ 5)

theorem profc₁_pos : 0 < profc₁ := div_pos (Real.log_pos one_lt_two) (by norm_num)

/-- The constant of (prof): `C(a) = 4e³ (packC(3a/4) + packC(a/2)/(1 - e^{-ac₁/8}))`. -/
def profC (a : ℝ) : ℝ :=
  4 * Real.exp 3 * (packC (3 * a / 4) + packC (a / 2) / (1 - Real.exp (-(a * profc₁ / 8))))

theorem profC_pos {a : ℝ} (ha : 0 < a) : 0 < profC a := by
  have hc₁ := profc₁_pos
  have h1 : Real.exp (-(a * profc₁ / 8)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have h2 : 0 < 1 - Real.exp (-(a * profc₁ / 8)) := by linarith
  have := packC_pos (by positivity : 0 < 3 * a / 4)
  have := packC_pos (by positivity : 0 < a / 2)
  unfold profC
  positivity

namespace Config

variable {ι : Type*} (cfg : Config ι) {g : ℝ}

/-- **Packing in a momentum class**: if `λ ≤ p_i ≤ 2λ` on `S`, then by (ii) the centers are
`1/(2eλ)`-separated, so `Σ_{i∈S} e^{-b p_i|y - x_i|} ≤ packC b`. -/
theorem class_sum_le {c β ν c₀ : ℝ} (hg : 0 < g) (hg1 : g < 1) (hc : 0 < c) (hb : cfg.Basic g)
    (h : cfg.Hyp g c β ν c₀) (S : Finset ι) (y : Plane) {lam b : ℝ} (hlam : 0 < lam)
    (hb' : 0 < b) (hS : ∀ i ∈ S, lam ≤ cfg.pl g i ∧ cfg.pl g i ≤ 2 * lam) :
    ∑ i ∈ S, Real.exp (-(b * (cfg.pl g i * dist y (cfg.x i)))) ≤ packC b := by
  have hK1 : 1 ≤ Scales.K g := (Scales.one_lt_K hg hg1).le
  have he := Real.exp_pos 1
  have key : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → cfg.t i ≤ cfg.t j →
      1 / (2 * Real.exp 1) / lam ≤ dist (cfg.x i) (cfg.x j) := by
    intro i _ j hj hij hle
    have ht := hb.t_pos j
    have htj : cfg.t j ≤ 2 * Real.exp 1 * lam := by
      have := cfg.t_le_pl hg hc hb h (hlam.trans_le (hS j hj).1)
      nlinarith [mul_le_mul_of_nonneg_left (hS j hj).2 he.le]
    calc 1 / (2 * Real.exp 1) / lam = 1 / (2 * Real.exp 1 * lam) := by rw [div_div]
      _ ≤ 1 / cfg.t j := one_div_le_one_div_of_le ht htj
      _ ≤ Scales.K g / cfg.t j := div_le_div_of_nonneg_right hK1 ht.le
      _ ≤ dist (cfg.x i) (cfg.x j) := h.sep_center i j hij hle
  have hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      1 / (2 * Real.exp 1) / lam ≤ dist (cfg.x i) (cfg.x j) := by
    intro i hi j hj hij
    rcases le_total (cfg.t i) (cfg.t j) with hle | hle
    · exact key i hi j hj hij hle
    · rw [dist_comm]; exact key j hj i hi (Ne.symm hij) hle
  have e : 1 + 2 / (1 / (2 * Real.exp 1)) = 1 + 4 * Real.exp 1 := by
    rw [one_div, div_inv_eq_mul]; ring
  calc ∑ i ∈ S, Real.exp (-(b * (cfg.pl g i * dist y (cfg.x i))))
      ≤ ∑ i ∈ S, Real.exp (-(b * (lam * dist y (cfg.x i)))) :=
        Finset.sum_le_sum fun i hi => Real.exp_le_exp.2 (by
          nlinarith [mul_nonneg (mul_nonneg hb'.le (sub_nonneg.2 (hS i hi).1))
            (dist_nonneg (x := y) (y := cfg.x i))])
    _ ≤ (1 + 2 / (1 / (2 * Real.exp 1))) ^ 2 * (32 * Real.exp (b / 4) / b ^ 2) /
          (1 - Real.exp (-(3 * b / 4))) :=
        sum_exp_le_of_sep S cfg.x y hlam (by positivity) hb' hsep
    _ = packC b := by rw [e]; rfl

end Config

/-- **(prof)** with the constant `profC a`, for `γ < min(1/2, ac₁/(8 log 4))` (lines 1419–1425).
With `h = (e² e^{1/γ} V(y))^{1/2}`: on `{W > 0}` the profiles lie below `V`, so
`p_i e^{-3·10⁵ s_i/2} ≤ h` (`s_i = p_i|y - x_i|`, using `e^{-1} ≤ p_i/t_i ≤ e`), and
`h^r ≤ e³ V^γ`. Reduce to `Σ_i p_i^r e^{-3a s_i/4}`. In the classes `h/2^{k+1} < p_i ≤ h/2^k`
packing gives `Σ e^{-3a s_i/4} = O(1)`, and `Σ_k 2^{-kr} ≤ 4/γ`. In the classes
`2^k h ≤ p_i < 2^{k+1} h` one has `s_i ≥ c₁ k`, so `e^{-3a s_i/4} ≤ e^{-ac₁k/4} e^{-a s_i/2}`, and
`Σ_k 2^{(k+1)r} e^{-ac₁k/4}` converges once `4^γ ≤ e^{ac₁/8}`. -/
theorem prof_explicit {a : ℝ} (ha : 0 < a) (c β ν c₀ : ℝ) (hc : 0 < c) : ∀ᶠ g in 𝓝[>] 0,
    ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
      ∀ y : Plane, 0 < cfg.W g y → ∀ B : ℝ,
        ∑ i ∈ Finset.univ.filter (fun i => B ≤ cfg.pl g i * dist y (cfg.x i)),
            cfg.pl g i ^ r g * Real.exp (-(a * (cfg.pl g i * dist y (cfg.x i)))) ≤
          profC a * g⁻¹ * Real.exp (-(a * B / 4)) * cfg.V y ^ g := by
  have hc₁ := profc₁_pos
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hE1 : Real.exp (-(a * profc₁ / 8)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (1 / 2) (a * profc₁ / (8 * Real.log 4)) by
    positivity)] with g hg
  obtain ⟨hg0, hgs⟩ := hg
  have hg1 : g < 1 := hgs.trans_le ((min_le_left _ _).trans (by norm_num))
  have hgq : g * Real.log 4 ≤ a * profc₁ / 8 := by
    have := hgs.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  intro ι _ cfg hb h y hW B
  have hV := cfg.V_pos_of_W_pos hW
  have hr0 : 0 < r g := LTFixedRank.Exps.r_pos hg0
  set s : ι → ℝ := fun i => cfg.pl g i * dist y (cfg.x i) with hs
  set hh : ℝ := Real.sqrt (Real.exp 2 * Real.exp (1 / g) * cfg.V y) with hhh
  have hh0 : 0 < hh := Real.sqrt_pos.2 (by positivity)
  -- `p_i e^{-3·10⁵ s_i/2} ≤ h` on `{W > 0}`
  have hhi : ∀ i, cfg.pl g i * Real.exp (-(3 / 2 * 10 ^ 5 * s i)) ≤ hh := by
    intro i
    rcases (cfg.pl_nonneg g i).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]; exact hh0.le
    have ht := hb.t_pos i
    have hpt := cfg.pl_le_t hg0 hc hb h i
    have htp := cfg.t_le_pl hg0 hc hb h hpos
    have hprof := cfg.profile_lt_V hW i
    unfold profile at hprof
    have hd := dist_nonneg (x := y) (y := cfg.x i)
    have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have h1 : 10 ^ 5 * cfg.t i * dist y (cfg.x i) ≤ 3 * 10 ^ 5 * s i := by
      show 10 ^ 5 * cfg.t i * dist y (cfg.x i) ≤ 3 * 10 ^ 5 * (cfg.pl g i * dist y (cfg.x i))
      nlinarith [mul_le_mul_of_nonneg_right htp hd,
        mul_le_mul_of_nonneg_right he3 (mul_nonneg hpos.le hd)]
    have e1 : Real.exp 1 ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    have e2 : Real.exp (1 / g) * Real.exp (-(1 / g)) = 1 := by rw [← Real.exp_add]; simp
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    calc (cfg.pl g i * Real.exp (-(3 / 2 * 10 ^ 5 * s i))) ^ 2
        = cfg.pl g i ^ 2 * Real.exp (-(3 * 10 ^ 5 * s i)) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      _ ≤ (Real.exp 1 * cfg.t i) ^ 2 * Real.exp (-(10 ^ 5 * cfg.t i * dist y (cfg.x i))) :=
          mul_le_mul (pow_le_pow_left₀ (cfg.pl_nonneg g i) hpt 2)
            (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by positivity)
      _ = Real.exp 2 * Real.exp (1 / g) * (Real.exp (-(1 / g)) * cfg.t i ^ 2 *
            Real.exp (-(10 ^ 5 * cfg.t i * dist y (cfg.x i)))) := by
          rw [mul_pow, e1]
          linear_combination (-(Real.exp 2 * cfg.t i ^ 2 *
            Real.exp (-(10 ^ 5 * cfg.t i * dist y (cfg.x i))))) * e2
      _ ≤ Real.exp 2 * Real.exp (1 / g) * cfg.V y :=
          mul_le_mul_of_nonneg_left hprof.le (by positivity)
  -- `h^r ≤ e³ V^γ`
  have hhr : hh ^ r g ≤ Real.exp 3 * cfg.V y ^ g := by
    have e1 : hh ^ r g = (Real.exp 2 * Real.exp (1 / g) * cfg.V y) ^ g := by
      rw [show r g = 2 * g from rfl, Real.rpow_mul hh0.le, Real.rpow_two, hhh,
        Real.sq_sqrt (by positivity)]
    have e2 : 1 / g * g = 1 := by field_simp
    rw [e1, Real.mul_rpow (by positivity) hV.le, Real.mul_rpow (by positivity) (by positivity),
      ← Real.exp_mul, ← Real.exp_mul, e2]
    calc Real.exp (2 * g) * Real.exp 1 * cfg.V y ^ g ≤ Real.exp 2 * Real.exp 1 * cfg.V y ^ g :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos 1).le) (Real.rpow_nonneg hV.le _)
      _ = Real.exp 3 * cfg.V y ^ g := by rw [← Real.exp_add]; norm_num
  -- reduction to `Σ_i p_i^r e^{-3a s_i/4}`
  set G : ι → ℝ := fun i => cfg.pl g i ^ r g * Real.exp (-(3 * a / 4 * s i)) with hG
  have hG0 : ∀ i, 0 ≤ G i := fun i =>
    mul_nonneg (Real.rpow_nonneg (cfg.pl_nonneg g i) _) (Real.exp_pos _).le
  have hred : ∑ i ∈ Finset.univ.filter (fun i => B ≤ s i),
      cfg.pl g i ^ r g * Real.exp (-(a * s i)) ≤ Real.exp (-(a * B / 4)) * ∑ i, G i := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i => B ≤ s i), Real.exp (-(a * B / 4)) * G i :=
          Finset.sum_le_sum fun i hi => by
            have hBi := (Finset.mem_filter.1 hi).2
            have hexp : Real.exp (-(a * s i)) ≤
                Real.exp (-(a * B / 4)) * Real.exp (-(3 * a / 4 * s i)) := by
              rw [← Real.exp_add, Real.exp_le_exp]
              nlinarith [mul_nonneg ha.le (sub_nonneg.2 hBi)]
            calc cfg.pl g i ^ r g * Real.exp (-(a * s i))
                ≤ cfg.pl g i ^ r g * (Real.exp (-(a * B / 4)) * Real.exp (-(3 * a / 4 * s i))) :=
                  mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg (cfg.pl_nonneg g i) _)
              _ = Real.exp (-(a * B / 4)) * G i := by
                  show _ = Real.exp (-(a * B / 4)) *
                    (cfg.pl g i ^ r g * Real.exp (-(3 * a / 4 * s i)))
                  ring
      _ ≤ ∑ i, Real.exp (-(a * B / 4)) * G i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i _ _ => mul_nonneg (Real.exp_pos _).le (hG0 i)
  -- only the sites with `p_i > 0` contribute; split at `p_i = h`
  set P := Finset.univ.filter (fun i => 0 < cfg.pl g i) with hP
  have hsplit0 : ∑ i, G i = ∑ i ∈ P, G i := by
    refine (Finset.sum_filter_of_ne fun i _ hne => ?_).symm
    rcases (cfg.pl_nonneg g i).eq_or_lt with h0 | hpos
    · exfalso
      apply hne
      show cfg.pl g i ^ r g * Real.exp (-(3 * a / 4 * s i)) = 0
      rw [← h0, Real.zero_rpow hr0.ne', zero_mul]
    · exact hpos
  have hsplit1 : ∑ i ∈ P, G i = ∑ i ∈ P.filter (fun i => cfg.pl g i < hh), G i +
      ∑ i ∈ P.filter (fun i => ¬ cfg.pl g i < hh), G i :=
    (Finset.sum_filter_add_sum_filter_not P _ G).symm
  -- the classes below `h`
  have hq0m : 0 ≤ ((2 : ℝ) ^ r g)⁻¹ := by positivity
  have hq1m : ((2 : ℝ) ^ r g)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hr0)
  have h1qm : g / 4 ≤ 1 - ((2 : ℝ) ^ r g)⁻¹ := by
    have : ((2 : ℝ) ^ r g)⁻¹ ≤ Real.exp (-(g * Real.log 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg, Real.exp_le_exp]
      show -(Real.log 2 * (2 * g)) ≤ -(g * Real.log 2)
      nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    linarith [quarter_le_one_sub_exp hg0 hg1.le]
  have hpk1 := packC_pos (by positivity : 0 < 3 * a / 4)
  have hpk2 := packC_pos (by positivity : 0 < a / 2)
  have hminus : ∑ i ∈ P.filter (fun i => cfg.pl g i < hh), G i ≤
      hh ^ r g * packC (3 * a / 4) * (4 / g) := by
    have hM : 0 ≤ hh ^ r g * packC (3 * a / 4) := by positivity
    have hlev := sum_le_of_level_sum (P.filter (fun i => cfg.pl g i < hh))
      (fun i => ⌊Real.logb 2 (hh / cfg.pl g i)⌋₊) G hq0m hq1m hM ?_
    · calc _ ≤ hh ^ r g * packC (3 * a / 4) / (1 - ((2 : ℝ) ^ r g)⁻¹) := hlev
        _ ≤ hh ^ r g * packC (3 * a / 4) / (g / 4) :=
            div_le_div_of_nonneg_left hM (by positivity) h1qm
        _ = hh ^ r g * packC (3 * a / 4) * (4 / g) := by field_simp
    · intro n
      have e : 2 * (hh / 2 ^ (n + 1)) = hh / 2 ^ n := by
        rw [pow_succ]; field_simp
      have hT : ∀ i ∈ (P.filter (fun i => cfg.pl g i < hh)).filter
          (fun i => ⌊Real.logb 2 (hh / cfg.pl g i)⌋₊ = n),
          hh / 2 ^ (n + 1) ≤ cfg.pl g i ∧ cfg.pl g i ≤ 2 * (hh / 2 ^ (n + 1)) := by
        intro i hi
        obtain ⟨hi1, hk⟩ := Finset.mem_filter.1 hi
        obtain ⟨hi2, hph⟩ := Finset.mem_filter.1 hi1
        have hp : 0 < cfg.pl g i := (Finset.mem_filter.1 hi2).2
        have hu : 1 ≤ hh / cfg.pl g i := by rw [le_div_iff₀ hp]; linarith
        obtain ⟨hl, hu'⟩ := level_spec one_lt_two hu
        rw [hk, le_div_iff₀ hp] at hl
        rw [hk, div_lt_iff₀ hp] at hu'
        rw [e, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
        constructor <;> linarith
      have hcls := cfg.class_sum_le hg0 hg1 hc hb h _ y (by positivity : 0 < hh / 2 ^ (n + 1))
        (by positivity : (0 : ℝ) < 3 * a / 4) hT
      calc _ ≤ ∑ i ∈ (P.filter (fun i => cfg.pl g i < hh)).filter
            (fun i => ⌊Real.logb 2 (hh / cfg.pl g i)⌋₊ = n),
            (hh / 2 ^ n) ^ r g * Real.exp (-(3 * a / 4 * (cfg.pl g i * dist y (cfg.x i)))) :=
            Finset.sum_le_sum fun i hi => by
              have hpi := (hT i hi).2
              rw [e] at hpi
              exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (cfg.pl_nonneg g i) hpi hr0.le) (Real.exp_pos _).le
        _ = (hh / 2 ^ n) ^ r g * ∑ i ∈ (P.filter (fun i => cfg.pl g i < hh)).filter
            (fun i => ⌊Real.logb 2 (hh / cfg.pl g i)⌋₊ = n),
            Real.exp (-(3 * a / 4 * (cfg.pl g i * dist y (cfg.x i)))) := by
            rw [Finset.mul_sum]
        _ ≤ (hh / 2 ^ n) ^ r g * packC (3 * a / 4) :=
            mul_le_mul_of_nonneg_left hcls (by positivity)
        _ = hh ^ r g * packC (3 * a / 4) * ((2 : ℝ) ^ r g)⁻¹ ^ n := by
            rw [Real.div_rpow hh0.le (by positivity), ← Real.rpow_pow_comm (by norm_num),
              inv_pow]
            ring
  -- the classes above `h`
  have hqp0 : 0 ≤ (2 : ℝ) ^ r g * Real.exp (-(a * profc₁ / 4)) := by positivity
  have hqpe : (2 : ℝ) ^ r g * Real.exp (-(a * profc₁ / 4)) ≤ Real.exp (-(a * profc₁ / 8)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, Real.exp_le_exp]
    have e : Real.log 2 * r g = g * Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      show Real.log 2 * (2 * g) = g * (((2 : ℕ) : ℝ) * Real.log 2)
      push_cast
      ring
    rw [e]
    linarith
  have hqp1 : (2 : ℝ) ^ r g * Real.exp (-(a * profc₁ / 4)) < 1 := hqpe.trans_lt hE1
  have hplus : ∑ i ∈ P.filter (fun i => ¬ cfg.pl g i < hh), G i ≤
      hh ^ r g * (4 * packC (a / 2) / (1 - Real.exp (-(a * profc₁ / 8)))) := by
    have hM : 0 ≤ (2 : ℝ) ^ r g * hh ^ r g * packC (a / 2) := by positivity
    have hlev := sum_le_of_level_sum (P.filter (fun i => ¬ cfg.pl g i < hh))
      (fun i => ⌊Real.logb 2 (cfg.pl g i / hh)⌋₊) G hqp0 hqp1 hM ?_
    · have h2r4 : (2 : ℝ) ^ r g ≤ 4 := by
        calc (2 : ℝ) ^ r g ≤ 2 ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by show 2 * g ≤ 2; linarith)
          _ = 4 := by norm_num
      have h1q : 0 < 1 - Real.exp (-(a * profc₁ / 8)) := by linarith
      calc _ ≤ (2 : ℝ) ^ r g * hh ^ r g * packC (a / 2) /
            (1 - (2 : ℝ) ^ r g * Real.exp (-(a * profc₁ / 4))) := hlev
        _ ≤ 4 * hh ^ r g * packC (a / 2) / (1 - Real.exp (-(a * profc₁ / 8))) :=
            div_le_div₀ (by positivity) (by gcongr) h1q (by linarith)
        _ = hh ^ r g * (4 * packC (a / 2) / (1 - Real.exp (-(a * profc₁ / 8)))) := by ring
    · intro n
      have hT : ∀ i ∈ (P.filter (fun i => ¬ cfg.pl g i < hh)).filter
          (fun i => ⌊Real.logb 2 (cfg.pl g i / hh)⌋₊ = n),
          2 ^ n * hh ≤ cfg.pl g i ∧ cfg.pl g i ≤ 2 * (2 ^ n * hh) ∧
            profc₁ * n ≤ cfg.pl g i * dist y (cfg.x i) := by
        intro i hi
        obtain ⟨hi1, hk⟩ := Finset.mem_filter.1 hi
        have hph : hh ≤ cfg.pl g i := not_lt.1 (Finset.mem_filter.1 hi1).2
        have hu : 1 ≤ cfg.pl g i / hh := by rw [le_div_iff₀ hh0]; linarith
        obtain ⟨hl, hu'⟩ := level_spec one_lt_two hu
        rw [hk, le_div_iff₀ hh0] at hl
        rw [hk, div_lt_iff₀ hh0, pow_succ] at hu'
        refine ⟨hl, by linarith, ?_⟩
        have h4 := nat_mul_log_two_le hh0 hl (hhi i)
        unfold profc₁
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
        linarith
      have hcls := cfg.class_sum_le hg0 hg1 hc hb h _ y (by positivity : 0 < 2 ^ n * hh)
        (by positivity : 0 < a / 2) (fun i hi => ⟨(hT i hi).1, (hT i hi).2.1⟩)
      have e1 : ((2 : ℝ) ^ (n + 1) * hh) ^ r g =
          (2 : ℝ) ^ r g * ((2 : ℝ) ^ r g) ^ n * hh ^ r g := by
        rw [Real.mul_rpow (by positivity) hh0.le, ← Real.rpow_pow_comm (by norm_num), pow_succ]
        ring
      have e2 : Real.exp (-(a / 4 * profc₁ * n)) = Real.exp (-(a * profc₁ / 4)) ^ n := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      calc _ ≤ ∑ i ∈ (P.filter (fun i => ¬ cfg.pl g i < hh)).filter
            (fun i => ⌊Real.logb 2 (cfg.pl g i / hh)⌋₊ = n),
            ((2 : ℝ) ^ (n + 1) * hh) ^ r g * Real.exp (-(a / 4 * profc₁ * n)) *
              Real.exp (-(a / 2 * (cfg.pl g i * dist y (cfg.x i)))) :=
            Finset.sum_le_sum fun i hi => by
              obtain ⟨_, hpi, hsi⟩ := hT i hi
              have hp2 : cfg.pl g i ≤ 2 ^ (n + 1) * hh := by rw [pow_succ]; linarith
              have hexp : Real.exp (-(3 * a / 4 * (cfg.pl g i * dist y (cfg.x i)))) ≤
                  Real.exp (-(a / 4 * profc₁ * n)) *
                    Real.exp (-(a / 2 * (cfg.pl g i * dist y (cfg.x i)))) := by
                rw [← Real.exp_add, Real.exp_le_exp]
                nlinarith [mul_nonneg ha.le (sub_nonneg.2 hsi)]
              calc G i = cfg.pl g i ^ r g *
                    Real.exp (-(3 * a / 4 * (cfg.pl g i * dist y (cfg.x i)))) := rfl
                _ ≤ ((2 : ℝ) ^ (n + 1) * hh) ^ r g * (Real.exp (-(a / 4 * profc₁ * n)) *
                    Real.exp (-(a / 2 * (cfg.pl g i * dist y (cfg.x i))))) :=
                    mul_le_mul (Real.rpow_le_rpow (cfg.pl_nonneg g i) hp2 hr0.le) hexp
                      (Real.exp_pos _).le (by positivity)
                _ = _ := by ring
        _ = ((2 : ℝ) ^ (n + 1) * hh) ^ r g * Real.exp (-(a / 4 * profc₁ * n)) *
            ∑ i ∈ (P.filter (fun i => ¬ cfg.pl g i < hh)).filter
              (fun i => ⌊Real.logb 2 (cfg.pl g i / hh)⌋₊ = n),
              Real.exp (-(a / 2 * (cfg.pl g i * dist y (cfg.x i)))) := by
            rw [Finset.mul_sum]
        _ ≤ ((2 : ℝ) ^ (n + 1) * hh) ^ r g * Real.exp (-(a / 4 * profc₁ * n)) * packC (a / 2) :=
            mul_le_mul_of_nonneg_left hcls (by positivity)
        _ = (2 : ℝ) ^ r g * hh ^ r g * packC (a / 2) *
            ((2 : ℝ) ^ r g * Real.exp (-(a * profc₁ / 4))) ^ n := by
            rw [e1, e2, mul_pow]; ring
  -- conclusion
  have htot : ∑ i, G i ≤ profC a * g⁻¹ * cfg.V y ^ g := by
    rw [hsplit0, hsplit1]
    have h1q : 0 < 1 - Real.exp (-(a * profc₁ / 8)) := by linarith
    have hX : 0 ≤ packC (a / 2) / (1 - Real.exp (-(a * profc₁ / 8))) := by positivity
    have h4g : 4 ≤ 4 / g := by rw [le_div_iff₀ hg0]; linarith
    have hhr0 : 0 ≤ hh ^ r g := Real.rpow_nonneg hh0.le _
    calc _ ≤ hh ^ r g * packC (3 * a / 4) * (4 / g) +
          hh ^ r g * (4 * packC (a / 2) / (1 - Real.exp (-(a * profc₁ / 8)))) :=
          add_le_add hminus hplus
      _ ≤ hh ^ r g * (4 / g * (packC (3 * a / 4) +
          packC (a / 2) / (1 - Real.exp (-(a * profc₁ / 8))))) := by
          have := mul_le_mul_of_nonneg_right h4g (mul_nonneg hhr0 hX)
          have e : 4 * packC (a / 2) / (1 - Real.exp (-(a * profc₁ / 8))) =
              4 * (packC (a / 2) / (1 - Real.exp (-(a * profc₁ / 8)))) := by ring
          rw [e]
          nlinarith
      _ ≤ Real.exp 3 * cfg.V y ^ g * (4 / g * (packC (3 * a / 4) +
          packC (a / 2) / (1 - Real.exp (-(a * profc₁ / 8))))) :=
          mul_le_mul_of_nonneg_right hhr (by positivity)
      _ = profC a * g⁻¹ * cfg.V y ^ g := by unfold profC; ring
  show ∑ i ∈ Finset.univ.filter (fun i => B ≤ s i), cfg.pl g i ^ r g * Real.exp (-(a * s i)) ≤ _
  calc _ ≤ Real.exp (-(a * B / 4)) * ∑ i, G i := hred
    _ ≤ Real.exp (-(a * B / 4)) * (profC a * g⁻¹ * cfg.V y ^ g) :=
        mul_le_mul_of_nonneg_left htot (Real.exp_pos _).le
    _ = profC a * g⁻¹ * Real.exp (-(a * B / 4)) * cfg.V y ^ g := by ring

theorem prof : ProfStatement := fun a ha =>
  ⟨profC a, profC_pos ha, fun c β ν c₀ hc => prof_explicit ha c β ν c₀ hc⟩

end LTSmallExp.Comparison
