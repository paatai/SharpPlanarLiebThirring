import LTSmallExp.Comparison.Reduction.Residual.Osc
import LTSmallExp.Comparison.Reduction.Residual.Res

/-!
# Reduction to the active sites: the field of the residual (paper, Section 9, lines 1472–1506)

(Blueprint: `docs/blueprint/comparison.md`, §5.4.) For a real test `f_R`, `s_R = √R f_R`,
`u = G_k s_R`, `u_j = G_k(1_{V_j} s_R)`, `F_j = ∫_{V_j} w_j(R)|f_R|²` and
`[u]_j² = ⨍_{V_j}|u|²` (`Residual/Defs.lean`: `resSrc`, `resField`, `resFieldIn`, `resWeight`,
`apMeanSq`); `q_j = k/t_j` is the native momentum of the site `j`.

## Statements
* `OscStatement`, (osc) (lines 1476–1479): `(u_j(y) - u_j(y'))² ≤ C γ^{-C} δ^{1/p} F_j` for
  `y, y' ∈ V_j`, and `u_j(y)² ≤ C γ^{-C} δ^{1/p} F_j` for `y ∈ V_j` when `q_j ≥ γ`.
* `HomStatement`, (hom) (lines 1480–1481): for `0 ≤ b ≤ 2K` and `t_j|y - x_j| ≤ b`,
  `|u - u_j|²(y) ≤ C L_j(1 + q_j L_j) e^{-2q_j(L_j-b-1)} [u - u_j]_j²`.
* `ResStatement`, (res) (lines 1491–1496): for every `m`, eventually in `γ`,
  `Σ_{slow} ∫|u|² dμ_j + Σ_{active} Var_{μ_j} u + ∫D_m|u|² ≤
  γ^m (∫θ|f_R|² + ∫Z_κ|u|² + τ‖u‖_k²)`.

## Formal readings
* Units. The paper works in band units and, for (osc) and (hom), in `t_j` units. All three
  statements are invariant under the band rescaling `X ↦ κ^{-2} X(·/κ)`, `f ↦ κ^{-1} f(·/κ)`,
  `t ↦ t/κ`, `k ↦ k/κ`: the fields transform as `u ↦ u(·/κ)`, and `F_j`, `[v]_j²`, the site
  measures, `∫D_m|u|²`, `∫Z_κ|u|²`, `∫θ|f_R|²` and `⟨s_R, G_k s_R⟩` are invariant. Everything is
  stated in physical units: `k` is the physical momentum (`κk` in the paper's band units), and
  `q_j = k/t_j` (line 1476). "`|y| ≤ b` in `t_j` units" is `t_j|y - x_j| ≤ b`.
* Tests. A real test is any `f : ℝ² → ℝ` in `L²`; all quantities depend only on its a.e. class.
* (osc). `(osc_{V_j} u_j)²` is the supremum over pairs `y, y' ∈ V_j` of `(u_j(y) - u_j(y'))²`.
  One absolute constant `C` serves for both bounds; `c₀ > 0` (so `δ < 1`), and the smallness
  of `γ` depends only on `c₀` (through `δ^{-γ/(2p)} ≤ 2`). The restriction `a_j ≤ 100K` of the
  sup bound enters only through `q_j ≥ c/K` (line 1487); it is stated under the weaker
  hypothesis `q_j ≥ γ`, i.e. `γ t_j ≤ k`. (For `a_j ≤ 100K` and a band parameter `|z| ≤ d`,
  `q_j ≥ e^{-d - e^{-cJ}}/(100K) ≥ γ` for small `γ`, by (i).)
* (hom). The two radii `b = 1, 2K` are covered by `0 ≤ b ≤ 2K`. The constant is absolute; the
  smallness of `γ` depends on `c` (it uses `L_j ≥ cJ ≥ 4K + 2`).
* (res). "For every fixed `m`, `≤ C_m γ^m (…)`" is read as: for every `m ∈ ℕ`, eventually
  `≤ γ^m (…)` (one power of `γ` absorbs `C_m`). The band is `κ_n = e^{dn}` (`bandMom`), real tests
  have band parameter `|z| ≤ d` (line 1203), i.e. physical momentum
  `κ_n e^{-d} ≤ k ≤ κ_n e^{d}`. Slow and active sites are those of the band `κ_n`
  (`Config.IsSlow`, `Config.active`), `μ_j = siteMeasure Y_j`,
  `Var_{μ_j} u = ∫(u - ∫u dμ_j)² dμ_j`, `D_m = innerMid n` and `Z_κ = Σ_{a_j ≥ γ³} Z_j`
  (`γ³ ≤ p_j/κ_n`) as in (smear). `‖u‖_k²` is the `G_k`-energy
  `⟨s_R, G_k s_R⟩ = srcInner k s_R s_R`, equal to `∫|∇u|² + k²|u|²` (line 1205); this is the
  quantity of the band form in (realform).
  The constant `C_Z > 0` of `Z_j` and the parameters `c, β > 0`, `ν ≤ 1/2` (template masses
  `≥ 2πγ`), `c₀ > 0` are fixed before `γ` is taken small.

## Proof outline
* (osc) (`Residual/Osc.lean`): weighted Cauchy–Schwarz with the weight `w_j(R)`, Hölder with
  `a = 1 + γ/4`, `s = 2a/(a-1)`: `∫_{V_j}(R/w_j(R))^a ≤ (t_j²)^{γ/4}(x + x^e(πL_j²)^{1-e})` with
  `x = δ/L₁`, `e = a(1-γ/2)/p`, from (iii) on `{R > t_j²}` and `{R ≤ t_j²}`; `δ^{-γ/(2p)} ≤ 2`;
  kernel differences by `log₊(2L_j) + log₊(1/(t_j|y-w|)) + log₊(1/(t_j|y'-w|))` in `Lˢ(V_j)`,
  and for `q_j ≥ γ` the kernel itself by `log(3/γ) + log₊(1/(t_j|y-w|))`.
* (hom) (`Residual/Hom.lean`): `u - u_j = G_k(1_{V_j^c} s_R)` is `k`-harmonic on `V_j`;
  circle means `v(y) I₀(kρ) = M_ρ v(y)` averaged over the native radii
  `L_j - b - 1 ≤ t_j ρ ≤ L_j - b`, Cauchy–Schwarz on the annulus, and `I₀(v) ≥ c e^v/√(1+v)`.
* (res) (`Residual/Res.lean`): `k²∫u² ≤ ⟨s_R, G_k s_R⟩` (the `H¹` solution of the resolvent
  equation); active sites by
  interior gradient bounds on the empty disks `B(x_j, 8/t_j) ⊂ U_j`; tails by (B2) and packing;
  slow cores by (hom) with `b = 1` and the second part of `Z_j`; `D_m` by (hom) with `b = 2K`
  and the first part of `Z_j`; `L_j = T` and `a_j < γ³` by dyadic packing of `[u]_j²`;
  `Σ_j F_j = ∫W_R |f_R|² ≤ δ^{-1/8} ∫θ|f_R|²`.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank.Exps (p)

/-- **(osc)** (paper, lines 1476–1479 and 1483–1487): for every site `j`, physical momentum
`k > 0` and real test `f_R ∈ L²`, with `u_j = G_k(1_{V_j} s_R)` and `F_j = ∫_{V_j} w_j(R)|f_R|²`,
`(u_j(y) - u_j(y'))² ≤ C γ^{-C} δ^{1/p} F_j` for `y, y' ∈ V_j`, and
`u_j(y)² ≤ C γ^{-C} δ^{1/p} F_j` for `y ∈ V_j` if `q_j = k/t_j ≥ γ` (the paper's case
`a_j ≤ 100K`, used through `q_j ≥ c/K`). One absolute constant `C`. -/
def OscStatement : Prop := ∃ C : ℝ, 0 < C ∧ ∀ c β ν c₀ : ℝ, 0 < c₀ → ∀ᶠ g in 𝓝[>] 0,
    ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
      ∀ (j : ι) (k : ℝ), 0 < k → ∀ f : Plane → ℝ, MemLp f 2 →
        (∀ y ∈ cfg.Vd j, ∀ y' ∈ cfg.Vd j,
          (cfg.resFieldIn g k f j y - cfg.resFieldIn g k f j y') ^ 2 ≤
            C * g ^ (-C) * Scales.δ c₀ g ^ (1 / p g) * cfg.resWeight g f j) ∧
        (g * cfg.t j ≤ k → ∀ y ∈ cfg.Vd j,
          cfg.resFieldIn g k f j y ^ 2 ≤
            C * g ^ (-C) * Scales.δ c₀ g ^ (1 / p g) * cfg.resWeight g f j)

/-- **(hom)** (paper, lines 1480–1481 and 1488–1489): for every site `j`, physical momentum
`k > 0`, real test `f_R ∈ L²`, `0 ≤ b ≤ 2K` (the paper's `b = 1, 2K`) and `y` with
`t_j|y - x_j| ≤ b`, with `q_j = k/t_j`,
`(u - u_j)(y)² ≤ C L_j (1 + q_j L_j) e^{-2q_j(L_j - b - 1)} [u - u_j]_j²`. The constant is
absolute. -/
def HomStatement : Prop := ∃ C : ℝ, 0 < C ∧ ∀ c β ν c₀ : ℝ, 0 < c → ∀ᶠ g in 𝓝[>] 0,
    ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
      ∀ (j : ι) (k : ℝ), 0 < k → ∀ f : Plane → ℝ, MemLp f 2 →
        ∀ b : ℝ, 0 ≤ b → b ≤ 2 * Scales.K g → ∀ y : Plane, cfg.t j * dist y (cfg.x j) ≤ b →
          (cfg.resField g k f y - cfg.resFieldIn g k f j y) ^ 2 ≤
            C * cfg.aper j * (1 + k / cfg.t j * cfg.aper j) *
              Real.exp (-(2 * (k / cfg.t j) * (cfg.aper j - b - 1))) *
              cfg.apMeanSq j (fun w => cfg.resField g k f w - cfg.resFieldIn g k f j w)

open Classical in
/-- **(res)** (paper, lines 1491–1506): for every `m ∈ ℕ`, eventually in `γ`, in the band
`κ_n = e^{dn}` at a physical momentum `κ_n e^{-d} ≤ k ≤ κ_n e^{d}` and for every real test
`f_R ∈ L²`, with `u = G_k s_R`,
`Σ_{slow} ∫|u|² dμ_j + Σ_{active} Var_{μ_j} u + ∫D_m|u|² ≤
γ^m (∫θ|f_R|² + ∫Z_κ|u|² + τ ⟨s_R, G_k s_R⟩)`,
where `μ_j = siteMeasure Y_j`, `Var_{μ_j} u = ∫(u - ∫u dμ_j)² dμ_j`, `D_m = Σ_{a_j ≤ 100K} D_j`,
`Z_κ = Σ_{a_j ≥ γ³} Z_j` and `‖u‖_k² = ⟨s_R, G_k s_R⟩`. -/
def ResStatement : Prop := ∀ c β ν c₀ CZ : ℝ, 0 < c → 0 < β → ν ≤ 1 / 2 → 0 < c₀ → 0 < CZ →
    ∀ m : ℕ, ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → ∀ (n : ℤ) (k : ℝ), bandMom g n * Real.exp (-Scales.d₀' g) ≤ k →
        k ≤ bandMom g n * Real.exp (Scales.d₀' g) → ∀ f : Plane → ℝ, MemLp f 2 →
          (∑ j ∈ Finset.univ.filter (fun j => cfg.IsSlow g (bandMom g n) j),
              ∫ y, cfg.resField g k f y ^ 2 ∂siteMeasure (cfg.Y g j)) +
            (∑ j ∈ cfg.active g (bandMom g n),
              ∫ y, (cfg.resField g k f y - ∫ y', cfg.resField g k f y' ∂siteMeasure (cfg.Y g j)) ^ 2
                ∂siteMeasure (cfg.Y g j)) +
            ∫ y, cfg.innerMid g n y * cfg.resField g k f y ^ 2 ≤
          g ^ m * ((∫ y, cfg.θ g c₀ y * f y ^ 2) +
            (∫ y, (∑ j ∈ Finset.univ.filter (fun j => g ^ 3 ≤ cfg.pl g j / bandMom g n),
                cfg.Zj g CZ j y) * cfg.resField g k f y ^ 2) +
            Scales.τ g * srcInner k (cfg.resSrc g f) (cfg.resSrc g f))

/-- **(osc)** (paper, lines 1476–1479), with `C = max(24 M², 2)`, `M = max(4, 10 C₀)`
(`Config.osc_explicit`). -/
theorem osc : OscStatement := Config.osc_explicit

/-- **(hom)** (paper, lines 1480–1481), with `C = 2π²e` (`Config.hom_explicit`). -/
theorem hom : HomStatement :=
  ⟨2 * Real.pi ^ 2 * Real.exp 1, by positivity, fun c β ν c₀ hc => Config.hom_explicit c β ν c₀ hc⟩

/-- **(res)** (paper, lines 1491–1506) (`res_explicit`). -/
theorem res : ResStatement := res_explicit

end LTSmallExp.Comparison
