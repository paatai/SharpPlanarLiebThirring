import Mathlib

/-!
# Iterated nonnegative kernels and their path-space representation

For a nonnegative kernel `g` and a weight `v` on a measure space `(α, μ)`:

* `comp μ A w B x y = ∫ A(x,z) w(z) B(z,y) dμ(z)`;
* `iter μ g v n`: `g`, `g ∘_v g`, `g ∘_v g ∘_v g`, …, and `series μ g v = Σ_n iter μ g v n`, which
  satisfies `series = g + g ∘_v series` (`series_eq`) and has row and column integrals at most
  `c (1 - Mc)⁻¹` when the rows and columns of `g` integrate to at most `c` and `v ≤ M`;
* `path μ g n F x y = ∫ g(x,z₀) g(z₀,z₁) ⋯ g(z_{n-1},y) F(z) dμⁿ(z)`, so that
  `iter μ g v n = path μ g n (∏_j v(z_j))` (`iter_eq_path`);
* the additive functional `addPath μ g v n f = path μ g n (∏_j v(z_j) · Σ_j f(z_j))` sums to at
  most `series ∘_{v f} series` (`tsum_addPath_le`);
* `jensen_series`: with `v = M e^{-ℓ}` and the constant weight `M`, for every `m ≤ 0`,
  `e^m (1 - m) S_M ≤ S_v + e^m · (S_M ∘_{M ℓ} S_M)`. This is the tangent-line form of Jensen's
  inequality `E e^{-L} ≥ e^{-E L}` on paths, which replaces the Brownian-bridge Feynman–Kac step.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace LTFixedRank
namespace Repulsive

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

/-- `∫ A(x,z) w(z) B(z,y) dμ(z)`. -/
def comp (A : α → α → ℝ≥0∞) (w : α → ℝ≥0∞) (B : α → α → ℝ≥0∞) (x y : α) : ℝ≥0∞ :=
  ∫⁻ z, A x z * w z * B z y ∂μ

/-- The iterated kernels `g (v g)ⁿ`. -/
def iter (g : α → α → ℝ≥0∞) (v : α → ℝ≥0∞) : ℕ → α → α → ℝ≥0∞
  | 0 => g
  | n + 1 => comp μ g v (iter g v n)

/-- The Neumann series `Σ_n g (v g)ⁿ`. -/
def series (g : α → α → ℝ≥0∞) (v : α → ℝ≥0∞) (x y : α) : ℝ≥0∞ :=
  ∑' n, iter μ g v n x y

variable {μ}

section Comp

variable [SFinite μ]

theorem measurable_app {A : α → α → ℝ≥0∞} (hA : Measurable (Function.uncurry A)) {β : Type*}
    [MeasurableSpace β] {f h : β → α} (hf : Measurable f) (hh : Measurable h) :
    Measurable fun b => A (f b) (h b) :=
  hA.comp (hf.prodMk hh)

theorem measurable_app_left {A : α → α → ℝ≥0∞} (hA : Measurable (Function.uncurry A)) (y : α) :
    Measurable fun x => A x y :=
  hA.comp (measurable_id.prodMk measurable_const)

theorem measurable_app_right {A : α → α → ℝ≥0∞} (hA : Measurable (Function.uncurry A)) (x : α) :
    Measurable fun y => A x y :=
  hA.comp (measurable_const.prodMk measurable_id)

theorem measurable_comp {A B : α → α → ℝ≥0∞} {w : α → ℝ≥0∞}
    (hA : Measurable (Function.uncurry A)) (hw : Measurable w)
    (hB : Measurable (Function.uncurry B)) : Measurable (Function.uncurry (comp μ A w B)) := by
  have : Measurable fun p : (α × α) × α => A p.1.1 p.2 * w p.2 * B p.2 p.1.2 :=
    ((measurable_app hA measurable_fst.fst measurable_snd).mul (hw.comp measurable_snd)).mul
      (measurable_app hB measurable_snd measurable_fst.snd)
  have h2 := this.lintegral_prod_right' (ν := μ)
  exact h2

theorem measurable_comp_left {A B : α → α → ℝ≥0∞} {w : α → ℝ≥0∞}
    (hA : Measurable (Function.uncurry A)) (hw : Measurable w)
    (hB : Measurable (Function.uncurry B)) (y : α) : Measurable fun x => comp μ A w B x y :=
  measurable_app_left (measurable_comp hA hw hB) y

theorem measurable_comp_right {A B : α → α → ℝ≥0∞} {w : α → ℝ≥0∞}
    (hA : Measurable (Function.uncurry A)) (hw : Measurable w)
    (hB : Measurable (Function.uncurry B)) (x : α) : Measurable fun y => comp μ A w B x y :=
  measurable_app_right (measurable_comp hA hw hB) x

omit [SFinite μ] in
theorem comp_mono {A A' B B' : α → α → ℝ≥0∞} {w w' : α → ℝ≥0∞} (hA : A ≤ A') (hw : w ≤ w')
    (hB : B ≤ B') : comp μ A w B ≤ comp μ A' w' B' := fun x y =>
  lintegral_mono fun z => mul_le_mul' (mul_le_mul' (hA x z) (hw z)) (hB z y)

omit [SFinite μ] in
theorem measurable_integrand {A B : α → α → ℝ≥0∞} {w : α → ℝ≥0∞}
    (hA : Measurable (Function.uncurry A)) (hw : Measurable w)
    (hB : Measurable (Function.uncurry B)) (x y : α) :
    Measurable fun z => A x z * w z * B z y :=
  ((measurable_app_right hA _).mul hw).mul
    (measurable_app_left hB _)

omit [SFinite μ] in
theorem comp_add_left {A A' B : α → α → ℝ≥0∞} {w : α → ℝ≥0∞}
    (hA : Measurable (Function.uncurry A)) (hw : Measurable w)
    (hB : Measurable (Function.uncurry B)) (x y : α) :
    comp μ (A + A') w B x y = comp μ A w B x y + comp μ A' w B x y := by
  simp only [comp, Pi.add_apply, add_mul]
  exact lintegral_add_left (measurable_integrand hA hw hB x y) _

omit [SFinite μ] in
theorem comp_finset_sum_right {ι : Type*} (s : Finset ι) {A : α → α → ℝ≥0∞} {w : α → ℝ≥0∞}
    {B : ι → α → α → ℝ≥0∞} (hA : Measurable (Function.uncurry A)) (hw : Measurable w)
    (hB : ∀ i, Measurable (Function.uncurry (B i))) (x y : α) :
    comp μ A w (fun a b => ∑ i ∈ s, B i a b) x y = ∑ i ∈ s, comp μ A w (B i) x y := by
  simp only [comp, Finset.mul_sum]
  exact lintegral_finsetSum _ fun i _ => measurable_integrand hA hw (hB i) x y

omit [SFinite μ] in
theorem comp_tsum_right {A : α → α → ℝ≥0∞} {w : α → ℝ≥0∞} {B : ℕ → α → α → ℝ≥0∞}
    (hA : Measurable (Function.uncurry A)) (hw : Measurable w)
    (hB : ∀ i, Measurable (Function.uncurry (B i))) (x y : α) :
    comp μ A w (fun a b => ∑' i, B i a b) x y = ∑' i, comp μ A w (B i) x y := by
  simp only [comp, ENNReal.tsum_mul_left.symm]
  exact lintegral_tsum fun i => (measurable_integrand hA hw (hB i) x y).aemeasurable

/-- Associativity: `g ∘_v (A ∘_w B) = (g ∘_v A) ∘_w B`. -/
theorem comp_assoc {g A B : α → α → ℝ≥0∞} {v w : α → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) (hv : Measurable v)
    (hA : Measurable (Function.uncurry A)) (hw : Measurable w)
    (hB : Measurable (Function.uncurry B)) (x y : α) :
    comp μ g v (comp μ A w B) x y = comp μ (comp μ g v A) w B x y := by
  simp only [comp]
  have h1 : ∀ z, g x z * v z * ∫⁻ z', A z z' * w z' * B z' y ∂μ =
      ∫⁻ z', g x z * v z * (A z z' * w z' * B z' y) ∂μ := fun z =>
    (lintegral_const_mul _ (measurable_integrand hA hw hB z y)).symm
  simp_rw [h1]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun z' => ?_
    have h2 := lintegral_mul_const (w z' * B z' y) (measurable_integrand hg hv hA x z') (μ := μ)
    rw [mul_assoc _ (w z') (B z' y), ← h2]
    refine lintegral_congr fun z => ?_
    ring
  · exact (((measurable_app hg measurable_const measurable_fst).mul (hv.comp measurable_fst)).mul
      (((measurable_app hA measurable_fst measurable_snd).mul (hw.comp measurable_snd)).mul
        (measurable_app hB measurable_snd measurable_const))).aemeasurable

end Comp

section Series

variable [SFinite μ] {g : α → α → ℝ≥0∞} {v : α → ℝ≥0∞}

theorem measurable_iter (hg : Measurable (Function.uncurry g)) (hv : Measurable v) (n : ℕ) :
    Measurable (Function.uncurry (iter μ g v n)) := by
  induction n with
  | zero => exact hg
  | succ n ih => exact measurable_comp hg hv ih

theorem measurable_series (hg : Measurable (Function.uncurry g)) (hv : Measurable v) :
    Measurable (Function.uncurry (series μ g v)) := by
  have : Function.uncurry (series μ g v) = fun p => ∑' n, Function.uncurry (iter μ g v n) p := by
    ext p; rfl
  rw [this]
  exact Measurable.tsum fun n => measurable_iter hg hv n

omit [SFinite μ] in
theorem iter_le_series (n : ℕ) (x y : α) : iter μ g v n x y ≤ series μ g v x y :=
  le_tsum (fun n => iter μ g v n x y) n

theorem series_eq (hg : Measurable (Function.uncurry g)) (hv : Measurable v) (x y : α) :
    series μ g v x y = g x y + comp μ g v (series μ g v) x y := by
  rw [series, tsum_eq_zero_add' CompleteLattice.summable]
  congr 1
  rw [show (series μ g v) = fun a b => ∑' n, iter μ g v n a b from rfl,
    comp_tsum_right hg hv (measurable_iter hg hv)]
  rfl

variable {c M : ℝ≥0∞}

theorem lintegral_iter_right_le (hg : Measurable (Function.uncurry g)) (hv : Measurable v)
    (hrow : ∀ x, ∫⁻ y, g x y ∂μ ≤ c) (hM : ∀ z, v z ≤ M) (n : ℕ) (x : α) :
    ∫⁻ y, iter μ g v n x y ∂μ ≤ c * (M * c) ^ n := by
  induction n generalizing x with
  | zero => simpa [iter] using hrow x
  | succ n ih =>
    simp only [iter, comp]
    rw [lintegral_lintegral_swap (((measurable_app hg measurable_const measurable_snd).mul
      (hv.comp measurable_snd)).mul (measurable_app (measurable_iter hg hv n) measurable_snd
        measurable_fst) : Measurable fun p : α × α =>
          g x p.2 * v p.2 * iter μ g v n p.2 p.1).aemeasurable]
    calc ∫⁻ z, ∫⁻ y, g x z * v z * iter μ g v n z y ∂μ ∂μ
        = ∫⁻ z, g x z * v z * ∫⁻ y, iter μ g v n z y ∂μ ∂μ := by
          refine lintegral_congr fun z => ?_
          exact lintegral_const_mul _ (measurable_app_right (measurable_iter hg hv n) _)
      _ ≤ ∫⁻ z, g x z * (M * (c * (M * c) ^ n)) ∂μ := by
          refine lintegral_mono fun z => ?_
          rw [mul_assoc]
          exact mul_le_mul' le_rfl (mul_le_mul' (hM z) (ih z))
      _ = (∫⁻ z, g x z ∂μ) * (M * (c * (M * c) ^ n)) :=
          lintegral_mul_const _ (measurable_app_right hg _)
      _ ≤ c * (M * (c * (M * c) ^ n)) := mul_le_mul' (hrow x) le_rfl
      _ = c * (M * c) ^ (n + 1) := by ring

theorem lintegral_iter_left_le (hg : Measurable (Function.uncurry g)) (hv : Measurable v)
    (hcol : ∀ y, ∫⁻ x, g x y ∂μ ≤ c) (hM : ∀ z, v z ≤ M) (n : ℕ) (y : α) :
    ∫⁻ x, iter μ g v n x y ∂μ ≤ c * (M * c) ^ n := by
  induction n generalizing y with
  | zero => simpa [iter] using hcol y
  | succ n ih =>
    simp only [iter, comp]
    rw [lintegral_lintegral_swap (((measurable_app hg measurable_fst measurable_snd).mul
      (hv.comp measurable_snd)).mul (measurable_app (measurable_iter hg hv n) measurable_snd
        measurable_const) : Measurable fun p : α × α =>
          g p.1 p.2 * v p.2 * iter μ g v n p.2 y).aemeasurable]
    calc ∫⁻ z, ∫⁻ x, g x z * v z * iter μ g v n z y ∂μ ∂μ
        = ∫⁻ z, (∫⁻ x, g x z ∂μ) * v z * iter μ g v n z y ∂μ := by
          refine lintegral_congr fun z => ?_
          rw [lintegral_mul_const _ ((measurable_app_left hg _).mul_const _),
            lintegral_mul_const _ (measurable_app_left hg _)]
      _ ≤ ∫⁻ z, c * M * iter μ g v n z y ∂μ := by
          refine lintegral_mono fun z => ?_
          exact mul_le_mul' (mul_le_mul' (hcol z) (hM z)) le_rfl
      _ = c * M * ∫⁻ z, iter μ g v n z y ∂μ :=
          lintegral_const_mul _ (measurable_app_left (measurable_iter hg hv n) _)
      _ ≤ c * M * (c * (M * c) ^ n) := mul_le_mul' le_rfl (ih y)
      _ = c * (M * c) ^ (n + 1) := by ring

theorem lintegral_series_right_le (hg : Measurable (Function.uncurry g)) (hv : Measurable v)
    (hrow : ∀ x, ∫⁻ y, g x y ∂μ ≤ c) (hM : ∀ z, v z ≤ M) (x : α) :
    ∫⁻ y, series μ g v x y ∂μ ≤ c * (1 - M * c)⁻¹ := by
  simp only [series]
  rw [lintegral_tsum fun n => (measurable_app_right (measurable_iter hg hv n) _).aemeasurable, ← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun n => lintegral_iter_right_le hg hv hrow hM n x

theorem lintegral_series_left_le (hg : Measurable (Function.uncurry g)) (hv : Measurable v)
    (hcol : ∀ y, ∫⁻ x, g x y ∂μ ≤ c) (hM : ∀ z, v z ≤ M) (y : α) :
    ∫⁻ x, series μ g v x y ∂μ ≤ c * (1 - M * c)⁻¹ := by
  simp only [series]
  rw [lintegral_tsum fun n => (measurable_app_left (measurable_iter hg hv n) _).aemeasurable, ← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun n => lintegral_iter_left_le hg hv hcol hM n y

omit [SFinite μ] in
theorem series_mono {v' : α → ℝ≥0∞} (h : v ≤ v') : series μ g v ≤ series μ g v' := by
  have : ∀ n, iter μ g v n ≤ iter μ g v' n := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact comp_mono le_rfl h ih
  exact fun x y => tsum_le_tsum fun n => this n x y

end Series

section Identity

variable [SFinite μ] {g : α → α → ℝ≥0∞}

omit [SFinite μ] in
theorem comp_add_weight {A B : α → α → ℝ≥0∞} {w w' : α → ℝ≥0∞}
    (hA : Measurable (Function.uncurry A)) (hw : Measurable w)
    (hB : Measurable (Function.uncurry B)) (x y : α) :
    comp μ A (w + w') B x y = comp μ A w B x y + comp μ A w' B x y := by
  simp only [comp, Pi.add_apply, mul_add, add_mul]
  exact lintegral_add_left (measurable_integrand hA hw hB x y) _

omit [SFinite μ] in
theorem comp_add_right {A B B' : α → α → ℝ≥0∞} {w : α → ℝ≥0∞}
    (hA : Measurable (Function.uncurry A)) (hw : Measurable w)
    (hB : Measurable (Function.uncurry B)) (x y : α) :
    comp μ A w (B + B') x y = comp μ A w B x y + comp μ A w B' x y := by
  simp only [comp, Pi.add_apply, mul_add]
  exact lintegral_add_left (measurable_integrand hA hw hB x y) _

omit [SFinite μ] in
theorem comp_finset_sum_left {ι : Type*} (s : Finset ι) {A : ι → α → α → ℝ≥0∞}
    {w : α → ℝ≥0∞} {B : α → α → ℝ≥0∞} (hA : ∀ i, Measurable (Function.uncurry (A i)))
    (hw : Measurable w) (hB : Measurable (Function.uncurry B)) (x y : α) :
    comp μ (fun a b => ∑ i ∈ s, A i a b) w B x y = ∑ i ∈ s, comp μ (A i) w B x y := by
  simp only [comp, Finset.sum_mul]
  exact lintegral_finsetSum _ fun i _ => measurable_integrand (hA i) hw hB x y

omit [SFinite μ] in
theorem comp_zero_right {A : α → α → ℝ≥0∞} {w : α → ℝ≥0∞} (x y : α) :
    comp μ A w (fun _ _ => 0) x y = 0 := by
  simp [comp]

/-- Right recursion of the iterated kernels: `g (v g)^{n+1} = (g (v g)ⁿ) v g`. -/
theorem iter_succ_right {v : α → ℝ≥0∞} (hg : Measurable (Function.uncurry g))
    (hv : Measurable v) (n : ℕ) (x y : α) :
    iter μ g v (n + 1) x y = comp μ (iter μ g v n) v g x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have : iter μ g v (n + 1) = comp μ (iter μ g v n) v g := by ext a b; exact ih a b
    change comp μ g v (iter μ g v (n + 1)) x y = comp μ (iter μ g v (n + 1)) v g x y
    conv_lhs => rw [this]
    rw [comp_assoc hg hv (measurable_iter hg hv n) hv hg]
    rfl

theorem sum_range_iter_succ {v : α → ℝ≥0∞} (hg : Measurable (Function.uncurry g))
    (hv : Measurable v) (N : ℕ) (x y : α) :
    ∑ n ∈ Finset.range (N + 1), iter μ g v n x y =
      g x y + comp μ g v (fun a b => ∑ n ∈ Finset.range N, iter μ g v n a b) x y := by
  rw [Finset.sum_range_succ', comp_finset_sum_right _ hg hv (measurable_iter hg hv), add_comm]
  rfl

theorem sum_range_iter_succ_right {v : α → ℝ≥0∞} (hg : Measurable (Function.uncurry g))
    (hv : Measurable v) (N : ℕ) (x y : α) :
    ∑ n ∈ Finset.range (N + 1), iter μ g v n x y =
      g x y + comp μ (fun a b => ∑ n ∈ Finset.range N, iter μ g v n a b) v g x y := by
  rw [Finset.sum_range_succ', comp_finset_sum_left _ (measurable_iter hg hv) hv hg, add_comm]
  simp_rw [iter_succ_right hg hv]
  rfl

theorem series_eq_right {v : α → ℝ≥0∞} (hg : Measurable (Function.uncurry g))
    (hv : Measurable v) (x y : α) :
    series μ g v x y = g x y + comp μ (series μ g v) v g x y := by
  rw [series, tsum_eq_zero_add' CompleteLattice.summable]
  congr 1
  simp only [comp, series]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [lintegral_tsum fun n => (measurable_integrand (measurable_iter hg hv n) hv hg x y).aemeasurable]
  refine tsum_congr fun n => ?_
  rw [iter_succ_right hg hv]
  rfl

theorem measurable_finset_iter {v : α → ℝ≥0∞} (hg : Measurable (Function.uncurry g))
    (hv : Measurable v) (N : ℕ) :
    Measurable (Function.uncurry fun a b => ∑ n ∈ Finset.range N, iter μ g v n a b) := by
  have : (Function.uncurry fun a b => ∑ n ∈ Finset.range N, iter μ g v n a b) =
      fun p => ∑ n ∈ Finset.range N, Function.uncurry (iter μ g v n) p := by ext p; rfl
  rw [this]
  exact Finset.measurable_sum _ fun n _ => measurable_iter hg hv n

/-- The resolvent identity for Neumann series: with `w = v + U`,
`S_w = S_v + S_w ∘_U S_v` (pointwise, in `ℝ≥0∞`). -/
theorem series_resolvent_identity {v U w : α → ℝ≥0∞} (hg : Measurable (Function.uncurry g))
    (hv : Measurable v) (hU : Measurable U) (hw : w = v + U) (x y : α) :
    series μ g w x y = series μ g v x y + comp μ (series μ g w) U (series μ g v) x y := by
  have hwm : Measurable w := hw ▸ hv.add hU
  set Sw := series μ g w
  set Sv := series μ g v
  have hSw := measurable_series (μ := μ) hg hwm
  have hSv := measurable_series (μ := μ) hg hv
  refine le_antisymm ?_ ?_
  · -- `S_w` is the least solution of `X = g + g ∘_w X`
    set X : α → α → ℝ≥0∞ := fun a b => Sv a b + comp μ Sw U Sv a b
    have hX : ∀ a b, X a b = g a b + comp μ g w X a b := by
      intro a b
      have e1 : Sw = g + comp μ g w Sw := by ext a' b'; exact series_eq hg hwm a' b'
      have e2 : comp μ Sw U Sv a b = comp μ g U Sv a b + comp μ g w (comp μ Sw U Sv) a b := by
        conv_lhs => rw [e1]
        rw [comp_add_left hg hU hSv, ← comp_assoc hg hwm hSw hU hSv]
      have eSv : Sv a b = g a b + comp μ g v Sv a b := series_eq hg hv a b
      have e4 : comp μ g w Sv a b = comp μ g v Sv a b + comp μ g U Sv a b := by
        rw [hw]; exact comp_add_weight hg hv hSv a b
      show Sv a b + comp μ Sw U Sv a b = g a b + comp μ g w (Sv + comp μ Sw U Sv) a b
      rw [comp_add_right hg hwm hSv, eSv, e2, e4]
      ring
    have hP : ∀ N a b, ∑ n ∈ Finset.range N, iter μ g w n a b ≤ X a b := by
      intro N
      induction N with
      | zero => intro a b; simp
      | succ N ih =>
        intro a b
        rw [sum_range_iter_succ hg hwm, hX]
        exact add_le_add le_rfl (comp_mono le_rfl le_rfl ih a b)
    change ∑' n, iter μ g w n x y ≤ X x y
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le fun N => hP N x y
  · -- partial sums from the right
    set Q : ℕ → α → α → ℝ≥0∞ := fun N a b => ∑ n ∈ Finset.range N, iter μ g v n a b
    have hQm : ∀ N, Measurable (Function.uncurry (Q N)) := measurable_finset_iter hg hv
    have hY : ∀ N a b, Q N a b + comp μ Sw U (Q N) a b ≤ Sw a b := by
      intro N
      induction N with
      | zero => intro a b; simp [Q, comp]
      | succ N ih =>
        intro a b
        have e1 : Q (N + 1) = g + comp μ (Q N) v g := by
          ext a' b'; exact sum_range_iter_succ_right hg hv N a' b'
        rw [e1, comp_add_right hSw hU hg, comp_assoc hSw hU (hQm N) hv hg]
        have e2 : comp μ (Q N) v g a b + comp μ (comp μ Sw U (Q N)) v g a b =
            comp μ (Q N + comp μ Sw U (Q N)) v g a b := (comp_add_left (hQm N) hv hg a b).symm
        calc (g + comp μ (Q N) v g) a b + (comp μ Sw U g a b + comp μ (comp μ Sw U (Q N)) v g a b)
            = g a b + (comp μ (Q N) v g a b + comp μ (comp μ Sw U (Q N)) v g a b) +
                comp μ Sw U g a b := by simp only [Pi.add_apply]; ring
          _ = g a b + comp μ (Q N + comp μ Sw U (Q N)) v g a b + comp μ Sw U g a b := by
                rw [e2]
          _ ≤ g a b + comp μ Sw v g a b + comp μ Sw U g a b := by
                refine add_le_add (add_le_add le_rfl (comp_mono (fun a' b' => ih a' b') le_rfl
                  le_rfl a b)) le_rfl
          _ = Sw a b := by
                rw [add_assoc, ← comp_add_weight hSw hv hg, ← hw]
                exact (series_eq_right hg hwm a b).symm
    have hlim : Sv x y + comp μ Sw U Sv x y =
        ⨆ N, (Q N x y + comp μ Sw U (Q N) x y) := by
      have e1 : comp μ Sw U Sv x y = ∑' n, comp μ Sw U (iter μ g v n) x y :=
        comp_tsum_right hSw hU (measurable_iter hg hv) x y
      rw [e1]
      change ∑' n, iter μ g v n x y + _ = _
      rw [← tsum_add, ENNReal.tsum_eq_iSup_nat]
      refine iSup_congr fun N => ?_
      rw [Finset.sum_add_distrib, comp_finset_sum_right _ hSw hU (measurable_iter hg hv)]
    rw [hlim]
    exact iSup_le fun N => hY N x y

end Identity

section Path

/-- The path density `g(x,z₀) g(z₀,z₁) ⋯ g(z_{n-1},y)`. -/
def dens (g : α → α → ℝ≥0∞) : (n : ℕ) → α → (Fin n → α) → α → ℝ≥0∞
  | 0, x, _, y => g x y
  | n + 1, x, z, y => g x (z 0) * dens g n (z 0) (Fin.tail z) y

variable (μ) in
/-- The path integral `∫ dens(x,z,y) F(z) dμⁿ(z)`. -/
def path (g : α → α → ℝ≥0∞) (n : ℕ) (F : (Fin n → α) → ℝ≥0∞) (x y : α) : ℝ≥0∞ :=
  ∫⁻ z, dens g n x z y * F z ∂(Measure.pi fun _ => μ)

variable {g : α → α → ℝ≥0∞}

theorem measurable_cons_const (z₀ : α) (n : ℕ) :
    Measurable fun t : Fin n → α => (Fin.cons z₀ t : Fin (n + 1) → α) :=
  measurable_pi_iff.2 fun i => Fin.cases measurable_const (fun j => measurable_pi_apply j) i

theorem measurable_dens (hg : Measurable (Function.uncurry g)) (n : ℕ) :
    Measurable fun p : α × (Fin n → α) × α => dens g n p.1 p.2.1 p.2.2 := by
  induction n with
  | zero => exact hg.comp (measurable_fst.prodMk measurable_snd.snd)
  | succ n ih =>
    simp only [dens]
    have h1 : Measurable fun p : α × (Fin (n + 1) → α) × α => p.2.1 0 :=
      (measurable_pi_apply 0).comp measurable_snd.fst
    have h2 : Measurable fun p : α × (Fin (n + 1) → α) × α => Fin.tail p.2.1 :=
      (measurable_pi_iff.2 fun (i : Fin n) => measurable_pi_apply i.succ).comp measurable_snd.fst
    have h3 : Measurable fun p : α × (Fin (n + 1) → α) × α =>
        dens g n (p.2.1 0) (Fin.tail p.2.1) p.2.2 :=
      ih.comp (h1.prodMk (h2.prodMk measurable_snd.snd))
    exact (measurable_app hg measurable_fst h1).mul h3

theorem measurable_dens_mid (hg : Measurable (Function.uncurry g)) (n : ℕ) (x y : α) :
    Measurable fun z : Fin n → α => dens g n x z y :=
  (measurable_dens hg n).comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

theorem path_mono {n : ℕ} {F F' : (Fin n → α) → ℝ≥0∞} (h : F ≤ F') (x y : α) :
    path μ g n F x y ≤ path μ g n F' x y :=
  lintegral_mono fun z => mul_le_mul' le_rfl (h z)

theorem path_add (hg : Measurable (Function.uncurry g)) {n : ℕ} {F F' : (Fin n → α) → ℝ≥0∞}
    (hF : Measurable F) (x y : α) :
    path μ g n (F + F') x y = path μ g n F x y + path μ g n F' x y := by
  simp only [path, Pi.add_apply, mul_add]
  have hm : Measurable fun z => dens g n x z y * F z := (measurable_dens_mid hg n x y).mul hF
  exact lintegral_add_left hm _

theorem path_const_mul (hg : Measurable (Function.uncurry g)) {n : ℕ}
    {F : (Fin n → α) → ℝ≥0∞} (hF : Measurable F) (a : ℝ≥0∞) (x y : α) :
    path μ g n (fun z => a * F z) x y = a * path μ g n F x y := by
  simp only [path]
  have hm : Measurable fun z => dens g n x z y * F z := (measurable_dens_mid hg n x y).mul hF
  rw [← lintegral_const_mul a hm]
  exact lintegral_congr fun z => by ring

variable [SigmaFinite μ]

theorem path_succ (hg : Measurable (Function.uncurry g)) {n : ℕ}
    {F : (Fin (n + 1) → α) → ℝ≥0∞} (hF : Measurable F) (x y : α) :
    path μ g (n + 1) F x y =
      ∫⁻ z₀, g x z₀ * path μ g n (fun t => F (Fin.cons z₀ t)) z₀ y ∂μ := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
  have hH : Measurable fun z : Fin (n + 1) → α => dens g (n + 1) x z y * F z :=
    (measurable_dens_mid hg (n + 1) x y).mul hF
  have he : ∀ z₀ t, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0).symm (z₀, t) =
      Fin.cons z₀ t := by
    intro z₀ t
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hH' : Measurable fun p : α × (Fin n → α) =>
      dens g (n + 1) x (Fin.cons p.1 p.2) y * F (Fin.cons p.1 p.2) := by
    have := hH.comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0).symm.measurable
    convert this using 2 with p
    simp only [Function.comp_apply, he]
  simp only [path]
  rw [← hmp.symm.lintegral_comp_emb
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0).symm.measurableEmbedding]
  simp only [he]
  rw [lintegral_prod _ hH'.aemeasurable]
  refine lintegral_congr fun z₀ => ?_
  have hm : Measurable fun t : Fin n → α => dens g n z₀ t y * F (Fin.cons z₀ t) :=
    (measurable_dens_mid hg n z₀ y).mul (hF.comp (measurable_cons_const z₀ n))
  rw [← lintegral_const_mul _ hm]
  refine lintegral_congr fun t => ?_
  simp only [dens, Fin.cons_zero, Fin.tail_cons]
  ring

omit [SigmaFinite μ] in
theorem path_zero (F : (Fin 0 → α) → ℝ≥0∞) (x y : α) :
    path μ g 0 F x y = g x y * F Fin.elim0 := by
  simp only [path, dens]
  have : ∀ z : Fin 0 → α, g x y * F z = g x y * F Fin.elim0 := fun z => by
    rw [Subsingleton.elim z Fin.elim0]
  simp_rw [this]
  rw [lintegral_const, Measure.pi_of_empty (fun _ => μ) Fin.elim0]
  simp

variable {v : α → ℝ≥0∞}

theorem measurable_prod_v (hv : Measurable v) (n : ℕ) :
    Measurable fun z : Fin n → α => ∏ j, v (z j) :=
  Finset.measurable_prod _ fun j _ => hv.comp (measurable_pi_apply j)

theorem iter_eq_path (hg : Measurable (Function.uncurry g)) (hv : Measurable v) (n : ℕ)
    (x y : α) : iter μ g v n x y = path μ g n (fun z => ∏ j, v (z j)) x y := by
  induction n generalizing x y with
  | zero => simp [path_zero, iter]
  | succ n ih =>
    rw [path_succ hg (measurable_prod_v hv _)]
    simp only [iter, comp]
    refine lintegral_congr fun z₀ => ?_
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [path_const_mul hg (measurable_prod_v hv n), ← ih]
    ring

variable (μ) in
/-- The additive functional `path (∏_j v(z_j) · Σ_j f(z_j))`. -/
def addPath (g : α → α → ℝ≥0∞) (v f : α → ℝ≥0∞) (n : ℕ) (x y : α) : ℝ≥0∞ :=
  path μ g n (fun z => (∏ j, v (z j)) * ∑ j, f (z j)) x y

theorem measurable_addPath_fun (hv : Measurable v) {f : α → ℝ≥0∞} (hf : Measurable f) (n : ℕ) :
    Measurable fun z : Fin n → α => (∏ j, v (z j)) * ∑ j, f (z j) :=
  (measurable_prod_v hv n).mul (Finset.measurable_sum _ fun j _ => hf.comp (measurable_pi_apply j))

theorem measurable_addPath (hg : Measurable (Function.uncurry g)) (hv : Measurable v)
    {f : α → ℝ≥0∞} (hf : Measurable f) (n : ℕ) :
    Measurable (Function.uncurry (addPath μ g v f n)) := by
  have : Measurable fun p : (α × α) × (Fin n → α) =>
      dens g n p.1.1 p.2 p.1.2 * ((∏ j, v (p.2 j)) * ∑ j, f (p.2 j)) :=
    ((measurable_dens hg n).comp (measurable_fst.fst.prodMk (measurable_snd.prodMk
      measurable_fst.snd))).mul ((measurable_addPath_fun hv hf n).comp measurable_snd)
  exact this.lintegral_prod_right'

omit [SigmaFinite μ] in
theorem addPath_zero (f : α → ℝ≥0∞) (x y : α) : addPath μ g v f 0 x y = 0 := by
  simp [addPath, path_zero]

theorem addPath_succ (hg : Measurable (Function.uncurry g)) (hv : Measurable v)
    {f : α → ℝ≥0∞} (hf : Measurable f) (n : ℕ) (x y : α) :
    addPath μ g v f (n + 1) x y =
      comp μ g (fun z => v z * f z) (iter μ g v n) x y + comp μ g v (addPath μ g v f n) x y := by
  rw [addPath, path_succ hg (measurable_addPath_fun hv hf _)]
  simp only [comp]
  rw [← lintegral_add_left]
  · refine lintegral_congr fun z₀ => ?_
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hsplit : (fun t : Fin n → α => (v z₀ * ∏ j, v (t j)) * (f z₀ + ∑ j, f (t j))) =
        (fun t => (v z₀ * f z₀) * ∏ j, v (t j)) + fun t => v z₀ * ((∏ j, v (t j)) *
          ∑ j, f (t j)) := by
      ext t; simp only [Pi.add_apply]; ring
    rw [hsplit, path_add hg ((measurable_prod_v hv n).const_mul _),
      path_const_mul hg (measurable_prod_v hv n), path_const_mul hg (measurable_addPath_fun hv hf n),
      ← iter_eq_path hg hv]
    simp only [addPath]
    ring
  · exact ((measurable_app_right hg x).mul (hv.mul hf)).mul
      (measurable_app_left (measurable_iter hg hv n) y)

/-- The additive functional summed over all path lengths is at most `S ∘_{v f} S`. -/
theorem tsum_addPath_le (hg : Measurable (Function.uncurry g)) (hv : Measurable v)
    {f : α → ℝ≥0∞} (hf : Measurable f) (x y : α) :
    ∑' n, addPath μ g v f n x y ≤
      comp μ (series μ g v) (fun z => v z * f z) (series μ g v) x y := by
  set S := series μ g v
  set T := comp μ S (fun z => v z * f z) S
  have hS := measurable_series (μ := μ) hg hv
  have hvf : Measurable fun z => v z * f z := hv.mul hf
  have hT : ∀ a b, T a b = comp μ g (fun z => v z * f z) S a b + comp μ g v T a b := by
    intro a b
    have : S = g + comp μ g v S := by
      ext a' b'; exact series_eq hg hv a' b'
    have e1 : T a b = comp μ (g + comp μ g v S) (fun z => v z * f z) S a b := by
      rw [← this]
    rw [e1, comp_add_left hg hvf hS, comp_assoc hg hv hS hvf hS]
  have hpart : ∀ N a b, ∑ n ∈ Finset.range N, addPath μ g v f n a b ≤ T a b := by
    intro N
    induction N with
    | zero => intro a b; simp
    | succ N ih =>
      intro a b
      rw [Finset.sum_range_succ', addPath_zero, add_zero]
      simp_rw [addPath_succ hg hv hf]
      rw [Finset.sum_add_distrib, ← comp_finset_sum_right _ hg hvf (measurable_iter hg hv),
        ← comp_finset_sum_right _ hg hv (measurable_addPath hg hv hf), hT]
      refine add_le_add (comp_mono le_rfl le_rfl (fun a' b' => ?_) a b)
        (comp_mono le_rfl le_rfl ih a b)
      exact sum_le_tsum (f := fun n => iter μ g v n a' b') _
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun N => hpart N x y

/-- Tangent-line Jensen inequality on paths. With `v = M e^{-ℓ}` and the constant weight `M`,
for every `m ≤ 0`: `e^m (1 - m) S_M ≤ S_v + e^m (S_M ∘_{M ℓ} S_M)`. -/
theorem jensen_series (hg : Measurable (Function.uncurry g)) {M : ℝ} (hM : 0 ≤ M)
    {ℓ : α → ℝ} (hℓ : Measurable ℓ) (hℓ0 : ∀ z, 0 ≤ ℓ z)
    (hv : ∀ z, v z = ENNReal.ofReal (M * Real.exp (-ℓ z))) (hvm : Measurable v) {m : ℝ}
    (hm : m ≤ 0) (x y : α) :
    ENNReal.ofReal (Real.exp m * (1 - m)) * series μ g (fun _ => ENNReal.ofReal M) x y ≤
      series μ g v x y + ENNReal.ofReal (Real.exp m) *
        comp μ (series μ g fun _ => ENNReal.ofReal M)
          (fun z => ENNReal.ofReal M * ENNReal.ofReal (ℓ z))
          (series μ g fun _ => ENNReal.ofReal M) x y := by
  set vM : α → ℝ≥0∞ := fun _ => ENNReal.ofReal M
  have hvM : Measurable vM := measurable_const
  have hℓe : Measurable fun z => ENNReal.ofReal (ℓ z) := ENNReal.measurable_ofReal.comp hℓ
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul' le_rfl (tsum_addPath_le hg hvM hℓe x y)))
  simp only [series]
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun n => ?_
  rw [iter_eq_path hg hvM, iter_eq_path hg hvm, addPath,
    ← path_const_mul hg (measurable_prod_v hvM n),
    ← path_const_mul hg (measurable_addPath_fun hvM hℓe n),
    ← path_add hg (measurable_prod_v hvm n)]
  refine path_mono (fun z => ?_) x y
  simp only [Pi.add_apply, vM, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hv]
  have hem := Real.exp_pos m
  have hMn := pow_nonneg hM n
  set L := ∑ j, ℓ (z j)
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun j _ => hℓ0 (z j)
  have hprod : ∏ j, M * Real.exp (-ℓ (z j)) = M ^ n * Real.exp (-L) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, Finset.sum_neg_distrib]
  have h1 : ENNReal.ofReal (Real.exp m * (1 - m)) * ENNReal.ofReal M ^ n =
      ENNReal.ofReal (Real.exp m * (1 - m) * M ^ n) := by
    rw [← ENNReal.ofReal_pow hM, ← ENNReal.ofReal_mul (mul_nonneg hem.le (by linarith))]
  have h2 : ∏ j, ENNReal.ofReal (M * Real.exp (-ℓ (z j))) =
      ENNReal.ofReal (M ^ n * Real.exp (-L)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => mul_nonneg hM (Real.exp_pos _).le, hprod]
  have h3 : ENNReal.ofReal (Real.exp m) * (ENNReal.ofReal M ^ n * ∑ j, ENNReal.ofReal (ℓ (z j))) =
      ENNReal.ofReal (Real.exp m * (M ^ n * L)) := by
    rw [ENNReal.ofReal_mul hem.le, ENNReal.ofReal_mul hMn, ← ENNReal.ofReal_pow hM,
      ENNReal.ofReal_sum_of_nonneg fun j _ => hℓ0 (z j)]
  rw [h1, h2, h3, ← ENNReal.ofReal_add (mul_nonneg hMn (Real.exp_pos _).le)
    (mul_nonneg hem.le (mul_nonneg hMn hL0))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hL := Real.add_one_le_exp (-L - m)
  have : Real.exp (-L) = Real.exp m * Real.exp (-L - m) := by
    rw [← Real.exp_add]; ring_nf
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left hL (mul_nonneg hMn hem.le)]

end Path

end Repulsive
end LTFixedRank
