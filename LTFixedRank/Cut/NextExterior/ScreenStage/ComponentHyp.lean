import LTFixedRank.Cut.NextExterior.ScreenStage.NativeCells
import LTFixedRank.Cut.NextExterior.ScreenStage.Transfer
import LTFixedRank.Cut.NextExterior.FinalUnits
import LTFixedRank.Cut.NextExterior.FinalAux
import LTFixedRank.Scalar.RankOne

/-!
# Each component of a stage satisfies the hypotheses of Section 3.1 (interface)

Paper, Section 4.3, last paragraph: "every compact component of the cut satisfies the hypotheses
of Section 3.1 in its slowest native units". Used by `screen_of_stage_seq`
(`Cut/NextExterior/ScreenStage.lean`).

Component `i` in its slowest native units, centred at its centre: the potential
`discNative (sC i) (centre i) (A i) W₀ = rescale (sC i) (centre i) (𝟙_{B(centre i, A i)} W₀)`,
testing momentum `u/sC`, radii `S = sC A` and `S' = sC A'` (`A'` the inner radius of the cut),
`h₀` the number of poles of the component. The data are reindexed along some `σ` with
`σ n = n` eventually (the copy trick: the `∀ n` fields of `ComponentHyp` hold only eventually).

Route, field by field (`T_i = log(sC_i/k)`, `log(sC_i/u) = (1 + o(1)) T_i` by `huw`):
* cells: `cell l = rescale sC centre (seed l + add l)` for the poles `l` of the component (indexed
  through `(Finset.univ.filter fun l => Cc.comp l = i).equivFin`), `native l = s_l/sC ≥ 1`
  (`Cc.sC_le`), `slowest` from `Cc.sC_eq`, `centre l = sC • (X_l - centre)`, `ρ = P.ρ`;
* `sum_cells`: `𝟙_B W₀ = Σ_{comp l = i} (seed l + add l)` from `P.sum`, `Cc.cell_in` and the
  eventual disjointness of the discs (`Cc.sep`), as in `ball_split` (`Cut/NextExterior/Counts.lean`);
* `admissible`, `integrable`, `cell_admissible`, `cell_integrable`, `cells_disjoint`: from the
  `PoleCells` fields (nonzero by `seed_mass`), `measurable_rescale`, `memLp`/`integrable` of rescales;
* `support`, `radii`, `S'_lim`: from the disc, `hA'` and `hsA'`;
* `depth_large`: `hdeep`; `ell0`: `log(sC/u) - log(sC A) = log(1/(uA)) ≥ κ T` by `hsmall`;
  `gap_log`: `hgap'`; `far`: `hfar` (the rescaled indicator of `{A'/16 ≤ |x - centre|}` is the
  indicator of `{S'/16 ≤ |x|}`);
* `count`: `Cc.count` and `kSq_rescale` (`Selection/Cells/Rescale.lean`);
* `mass_le`, `cell_mass`: `seed_mass`, `add_log`, `mass_rescale` (`Cut/NextExterior/FinalAux.lean`);
* `cell_price`: `seed_price`, `add_lp`, `price_rescale` (`Selection/Cells/Rescale.lean`), the
  factor `native^{2γ}` between the units of `s_l` and of `sC`;
* `cell_logmoment`: `seed_support` with `seed_mass`, and `add_log` (`native ‖x - centre l‖` in
  component units is `s_l ‖x - X_l‖`);
* `rho_log`: `P.ρ_log`;
* `rank_one`: `PoleCells.rank_one_native` and `hsInt_rescale` (`ScreenStage/Transfer.lean`) with
  `s = native`;
* `neutral`: `neutral_of_rank_one` with `δ = ε / h₀`.
-/

open MeasureTheory Filter Topology Metric

noncomputable section

namespace LTFixedRank

namespace ScreenStage

/-- The part of `W` in the disc `B(c, A)`, in the units of the momentum `s`, centred at `c`. -/
def discNative (s : ℝ) (c : Plane) (A : ℝ) (W : Plane → ℝ) : Plane → ℝ :=
  rescale s c ((closedBall c A).indicator W)

/-- The copy trick: an eventual property along `𝔘` holds at every index after reindexing by some
`σ` with `σ n = n` eventually. -/
theorem exists_reindex {G : ℕ → Prop} (hG : ∀ᶠ n in (𝔘 : Filter ℕ), G n) :
    ∃ σ : ℕ → ℕ, (∀ᶠ n in (𝔘 : Filter ℕ), σ n = n) ∧ ∀ n, G (σ n) := by
  classical
  obtain ⟨n₀, hn₀⟩ := hG.exists
  refine ⟨fun n => if G n then n else n₀, hG.mono fun n hn => by simp [hn], fun n => ?_⟩
  by_cases h : G n
  · simp [h]
  · simp [h, hn₀]

theorem tendsto_comp_reindex {σ : ℕ → ℕ} (hσ : ∀ᶠ n in (𝔘 : Filter ℕ), σ n = n) {β : Type*}
    {f : ℕ → β} {l : Filter β} (hf : Tendsto f (𝔘 : Filter ℕ) l) :
    Tendsto (fun n => f (σ n)) (𝔘 : Filter ℕ) l :=
  hf.congr' (hσ.mono fun n hn => by simp only [hn])

theorem eventually_comp_reindex {σ : ℕ → ℕ} (hσ : ∀ᶠ n in (𝔘 : Filter ℕ), σ n = n)
    {P : ℕ → Prop} (hP : ∀ᶠ n in (𝔘 : Filter ℕ), P n) : ∀ᶠ n in (𝔘 : Filter ℕ), P (σ n) := by
  filter_upwards [hσ, hP] with n h1 h2; rw [h1]; exact h2

theorem ch_rescale_sum {ι : Type*} (t : Finset ι) (s : ℝ) (x₀ : Plane) (f : ι → Plane → ℝ) :
    rescale s x₀ (∑ l ∈ t, f l) = ∑ l ∈ t, rescale s x₀ (f l) := by
  funext x; simp [rescale, Finset.mul_sum]

theorem ch_rescale_ne_zero {s : ℝ} {x₀ : Plane} {V : Plane → ℝ} {x : Plane}
    (h : rescale s x₀ V x ≠ 0) : V (x₀ + s⁻¹ • x) ≠ 0 := by
  intro h0; exact h (by simp [rescale, h0])

theorem ch_support_rescale {s : ℝ} (hs : 0 < s) {x₀ : Plane} {V : Plane → ℝ} {x : Plane} :
    rescale s x₀ V x ≠ 0 ↔ V (x₀ + s⁻¹ • x) ≠ 0 := by
  refine ⟨ch_rescale_ne_zero, fun h => ?_⟩
  simp only [rescale]; exact mul_ne_zero (by positivity) h

theorem ch_disjoint_rescale {s : ℝ} (hs : 0 < s) (x₀ : Plane) {f g : Plane → ℝ}
    (h : Disjoint (Function.support f) (Function.support g)) :
    Disjoint (Function.support (rescale s x₀ f)) (Function.support (rescale s x₀ g)) := by
  rw [Set.disjoint_left] at h ⊢
  intro x hf hg
  exact h (ch_support_rescale hs |>.1 hf) (ch_support_rescale hs |>.1 hg)

theorem ch_integrable_rescale {s : ℝ} (hs : 0 < s) (x₀ : Plane) {V : Plane → ℝ}
    (hV : Integrable V) : Integrable (rescale s x₀ V) := by
  have h1 : Integrable (fun x : Plane => V (x₀ + x)) :=
    (measurePreserving_add_left (volume : Measure Plane) x₀).integrable_comp_of_integrable hV
  unfold rescale
  exact (h1.comp_smul (inv_ne_zero hs.ne')).const_mul (s⁻¹ ^ 2)

/-- Native units of a pole from the units of its component. -/
theorem ch_rescale_rescale {sC sl : ℝ} (hsC : 0 < sC) (hsl : 0 < sl) (c X : Plane)
    (f : Plane → ℝ) :
    rescale sl X f = rescale (sl / sC) (sC • (X - c)) (rescale sC c f) := by
  funext w
  simp only [rescale]
  have e : c + sC⁻¹ • (sC • (X - c) + (sl / sC)⁻¹ • w) = X + sl⁻¹ • w := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hsC.ne', one_smul, smul_smul]
    have : sC⁻¹ * (sl / sC)⁻¹ = sl⁻¹ := by field_simp
    rw [this]; abel
  rw [e]
  field_simp

theorem ch_integral_le {f : Plane → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfm : Measurable f) {B : ℝ}
    (hB : 0 ≤ B) (h : ∫⁻ x, ENNReal.ofReal (f x) ≤ ENNReal.ofReal B) : ∫ x, f x ≤ B := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0) hfm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hB h

theorem ch_le_integral {f : Plane → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable f) {B : ℝ}
    (h : ENNReal.ofReal B ≤ ∫⁻ x, ENNReal.ofReal (f x)) : B ≤ ∫ x, f x := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0) hfi.aestronglyMeasurable]
  exact (ENNReal.ofReal_le_iff_le_toReal (hfi.lintegral_lt_top).ne).1 h

theorem ch_lintegral_le_weighted {f L : Plane → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) (hf0 : ∀ x, 0 ≤ f x)
    (hL : ∀ x, 0 ≤ L x) :
    ∫⁻ x, ENNReal.ofReal (f x) ≤ ∫⁻ x, ENNReal.ofReal (f x * (1 + γ * L x) ^ 2) := by
  refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
  have h1 : 1 ≤ (1 + γ * L x) ^ 2 := by nlinarith [mul_nonneg hγ (hL x)]
  nlinarith [hf0 x]

/-- The part of a disjoint sum in one of several disjoint discs. -/
theorem ch_disc_indicator {ι κ : Type*} [Fintype ι] [DecidableEq κ] (W : Plane → ℝ)
    (g : ι → Plane → ℝ) (hW : W = ∑ l, g l) (comp : ι → κ) (c : κ → Plane) (A : κ → ℝ)
    (hin : ∀ l x, g l x ≠ 0 → ‖x - c (comp l)‖ ≤ A (comp l)) (i : κ)
    (hdisj : ∀ c', c' ≠ i → Disjoint (closedBall (c i) (A i)) (closedBall (c c') (A c'))) :
    (closedBall (c i) (A i)).indicator W = ∑ l ∈ Finset.univ.filter (fun l => comp l = i), g l := by
  funext x
  rw [hW, Finset.sum_apply, Finset.sum_filter]
  by_cases hx : x ∈ closedBall (c i) (A i)
  · rw [Set.indicator_of_mem hx, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with hl
    · rfl
    · by_contra hne
      have h1 := hin l x hne
      exact Set.disjoint_left.1 (hdisj (comp l) hl) hx (by rw [mem_closedBall, dist_eq_norm]; exact h1)
  · rw [Set.indicator_of_notMem hx]
    symm
    refine Finset.sum_eq_zero fun l _ => ?_
    split_ifs with hl
    · by_contra hne
      have h1 := hin l x hne
      rw [hl] at h1
      exact hx (by rw [mem_closedBall, dist_eq_norm]; exact h1)
    · rfl

theorem ch_integrable_potPow {γ : ℝ} (hγ : 0 < γ) {f : Plane → ℝ} (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hfL : MemLp f (ENNReal.ofReal (1 + γ))) :
    Integrable fun x => f x ^ Exps.p γ := by
  have := (integrable_norm_rpow_iff hfm.aestronglyMeasurable
    (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top).2 hfL
  rw [ENNReal.toReal_ofReal (by linarith)] at this
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
  rfl

theorem ch_price_add {γ : ℝ} (hγ : 0 < γ) {f g : Plane → ℝ} (hfm : Measurable f)
    (hgm : Measurable g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfL : MemLp f (ENNReal.ofReal (1 + γ))) (hgL : MemLp g (ENNReal.ofReal (1 + γ)))
    (hd : Disjoint (Function.support f) (Function.support g)) :
    price γ (f + g) Set.univ = price γ f Set.univ + price γ g Set.univ := by
  have hp : Exps.p γ ≠ 0 := by unfold Exps.p; linarith
  have hpt : ∀ x, (f + g) x ^ Exps.p γ = f x ^ Exps.p γ + g x ^ Exps.p γ := fun x => by
    simp only [Pi.add_apply]
    by_cases hfx : f x = 0
    · rw [hfx, zero_add, Real.zero_rpow hp, zero_add]
    · have hgx : g x = 0 := by
        by_contra hgx
        exact Set.disjoint_left.1 hd (Function.mem_support.2 hfx) (Function.mem_support.2 hgx)
      rw [hgx, add_zero, Real.zero_rpow hp, add_zero]
  unfold price potInt
  simp only [Measure.restrict_univ, hpt]
  rw [integral_add (ch_integrable_potPow hγ hfm hf0 hfL) (ch_integrable_potPow hγ hgm hg0 hgL)]
  ring

theorem ch_price_le_of_lpNorm {γ CL : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hL : L1 γ ≤ CL / γ)
    {f : Plane → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hlp : lpNorm γ f ≤ 1 * γ) :
    price γ f Set.univ ≤ CL := by
  have hp : 0 < Exps.p γ := by unfold Exps.p; linarith
  have hpot0 : 0 ≤ potInt γ f Set.univ :=
    integral_nonneg fun x => Real.rpow_nonneg (hf0 x) _
  have hpot : potInt γ f Set.univ = lpNorm γ f ^ Exps.p γ := by
    unfold lpNorm
    rw [← Real.rpow_mul hpot0, one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]
  have hlp0 : 0 ≤ lpNorm γ f := Real.rpow_nonneg hpot0 _
  have h1 : potInt γ f Set.univ ≤ γ := by
    rw [hpot, one_mul] at *
    calc lpNorm γ f ^ Exps.p γ ≤ γ ^ Exps.p γ := Real.rpow_le_rpow hlp0 hlp hp.le
      _ ≤ γ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hγ hγ1 (by unfold Exps.p; linarith)
      _ = γ := Real.rpow_one γ
  have hL0 : 0 ≤ L1 γ := ENNReal.toReal_nonneg
  unfold price
  calc L1 γ * potInt γ f Set.univ ≤ (CL / γ) * γ :=
        mul_le_mul hL h1 hpot0 (hL0.trans hL)
    _ = CL := by field_simp

set_option maxHeartbeats 1000000 in
theorem componentHyp_of_cut {j : ℕ} {T : OptSeq j} {Ω : ℕ → Set Plane} {npole : ℕ}
    {X : ℕ → Fin npole → Plane} {s : ℕ → Fin npole → ℝ}
    (P : PoleCells T.γ (fun n => (Ω n)ᶜ.indicator (T.V n)) npole X s)
    (Cc : CutComponents T.γ (fun n => (Ω n)ᶜ.indicator (T.V n)) Ω npole X s
      (fun n l => P.seed n l + P.add n l))
    (k : ℕ → ℝ) (hk : ∀ n, 0 < k n)
    (hdeep : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, c / T.γ n ≤ Real.log (Cc.sC n i / k n))
    (hsmall : ∃ κ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
      k n * Cc.A n i ≤ Real.exp (-(κ * Real.log (Cc.sC n i / k n))))
    (A' : ℕ → Fin Cc.nc → ℝ) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hA' : ∀ n i, 0 < A' n i ∧ A' n i < Cc.A n i)
    (hsA' : ∀ i, Tendsto (fun n => Cc.sC n i * A' n i) (𝔘 : Filter ℕ) atTop)
    (hgap' : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
      c₀ * Real.log (Cc.sC n i / k n) ≤ Real.log (Cc.A n i / A' n i))
    (hfar : ∀ i, IsO1 fun n => Real.log (Cc.sC n i / k n) *
      (Cc.sC n i * Cc.A n i) ^ (2 / Exps.Q (T.γ n)) *
      lpNorm (T.γ n) (rescale (Cc.sC n i) (Cc.centre n i)
        ({x | A' n i / 16 ≤ ‖x - Cc.centre n i‖}.indicator
          ((closedBall (Cc.centre n i) (Cc.A n i)).indicator ((Ω n)ᶜ.indicator (T.V n))))))
    (u : ℕ → ℝ) (hu : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < u n)
    (huw : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
      |Real.log (u n / k n)| ≤ ε * Real.log (Cc.sC n i / k n))
    (i : Fin Cc.nc) :
    ∃ σ : ℕ → ℕ, (∀ᶠ n in (𝔘 : Filter ℕ), σ n = n) ∧
      Nonempty (ComponentHyp (fun n => T.γ (σ n))
        (fun n => discNative (Cc.sC (σ n) i) (Cc.centre (σ n) i) (Cc.A (σ n) i)
          ((Ω (σ n))ᶜ.indicator (T.V (σ n))))
        (fun n => u (σ n) / Cc.sC (σ n) i)
        (fun n => Cc.sC (σ n) i * Cc.A (σ n) i)
        (fun n => Cc.sC (σ n) i * A' (σ n) i)
        (Finset.univ.filter fun l => Cc.comp l = i).card) := by
  classical
  obtain ⟨cd, hcd, hdeepE⟩ := hdeep
  obtain ⟨κ, hκ, hsmallE⟩ := hsmall
  obtain ⟨Cρ, hρE⟩ := P.ρ_log
  obtain ⟨cs, Cs, hcs, hsmE⟩ := P.seed_mass
  obtain ⟨Cp, hpE⟩ := P.seed_price
  obtain ⟨Csup, hsupE⟩ := P.seed_support
  set Ls := Finset.univ.filter fun l => Cc.comp l = i with hLs
  set h₀ := Ls.card
  set e := Ls.equivFin
  set pole : Fin h₀ → Fin npole := fun m => (e.symm m).1 with hpole_def
  have hpole : ∀ m, Cc.comp (pole m) = i := fun m => (Finset.mem_filter.1 (e.symm m).2).2
  have hpole_inj : Function.Injective pole := fun m m' h => e.symm.injective (Subtype.ext h)
  set ε₁ := min (1 / 2 : ℝ) (κ / 4)
  have hε₁ : 0 < ε₁ := lt_min (by norm_num) (by positivity)
  -- the good indices
  have hdisjE : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c', c' ≠ i →
      Disjoint (closedBall (Cc.centre n i) (Cc.A n i)) (closedBall (Cc.centre n c') (Cc.A n c')) := by
    rw [Filter.eventually_all]
    intro c'
    by_cases hc' : c' = i
    · exact Filter.Eventually.of_forall fun n h => absurd hc' h
    · filter_upwards [(Cc.sep i c' (Ne.symm hc')).eventually (Filter.eventually_gt_atTop 2)] with n hn _
      refine closedBall_disjoint_closedBall ?_
      have hm : 0 < max (Cc.A n i) (Cc.A n c') := lt_max_of_lt_left (Cc.A_pos n i)
      rw [lt_div_iff₀ hm] at hn
      rw [dist_eq_norm]
      have := le_max_left (Cc.A n i) (Cc.A n c')
      have := le_max_right (Cc.A n i) (Cc.A n c')
      linarith
  have hS'E : ∀ᶠ n in (𝔘 : Filter ℕ), 1 ≤ Cc.sC n i * A' n i :=
    (hsA' i).eventually (Filter.eventually_ge_atTop 1)
  set G : ℕ → Prop := fun n => 0 < u n ∧
    (∀ c', c' ≠ i → Disjoint (closedBall (Cc.centre n i) (Cc.A n i))
      (closedBall (Cc.centre n c') (Cc.A n c'))) ∧
    (ENNReal.ofReal (Cc.sC n i ^ 2 / 4) ≤
        kSq ((closedBall (Cc.centre n i) (Cc.A n i)).indicator ((Ω n)ᶜ.indicator (T.V n))) h₀ ∧
      kSq ((closedBall (Cc.centre n i) (Cc.A n i)).indicator ((Ω n)ᶜ.indicator (T.V n)))
        (h₀ + 1) = 0) ∧
    cd / T.γ n ≤ Real.log (Cc.sC n i / k n) ∧
    k n * Cc.A n i ≤ Real.exp (-(κ * Real.log (Cc.sC n i / k n))) ∧
    c₀ * Real.log (Cc.sC n i / k n) ≤ Real.log (Cc.A n i / A' n i) ∧
    |Real.log (u n / k n)| ≤ ε₁ * Real.log (Cc.sC n i / k n) ∧
    1 ≤ Cc.sC n i * A' n i ∧
    (∀ l, T.γ n * |Real.log (P.ρ n l)| ≤ Cρ) ∧
    (∀ l, ENNReal.ofReal (cs * T.γ n) ≤ ∫⁻ x, ENNReal.ofReal (P.seed n l x) ∧
      ∫⁻ x, ENNReal.ofReal (P.seed n l x) ≤ ENNReal.ofReal (Cs * T.γ n)) ∧
    ((∀ l, price (T.γ n) (rescale (s n l) (X n l) (P.seed n l)) Set.univ ≤ Cp) ∧
      (∀ l x, P.seed n l x ≠ 0 → T.γ n * Real.log (2 + s n l * ‖x - X n l‖) ≤ Csup) ∧
      (∀ l, lpNorm (T.γ n) (rescale (s n l) (X n l) (P.add n l)) ≤ 1 * T.γ n) ∧
      (∀ l, ∫⁻ x, ENNReal.ofReal (P.add n l x * (1 + T.γ n *
        Real.log (2 + s n l * ‖x - X n l‖)) ^ 2) ≤ ENNReal.ofReal (1 * T.γ n)) ∧
      T.γ n ≤ 1)
  have hGE : ∀ᶠ n in (𝔘 : Filter ℕ), G n := by
    filter_upwards [hu, hdisjE, Cc.count i, hdeepE, hsmallE, hgap', huw ε₁ hε₁, hS'E, hρE,
      hsmE, hpE, hsupE, P.add_lp 1 one_pos, P.add_log 1 one_pos,
      (T.γ_lim.eventually (gt_mem_nhds one_pos))] with
      n h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    exact ⟨h1, h2, h3, h4 i, h5 i, h6 i, h7 i, h8, h9, h10, h11, h12, h13, h14, h15.le⟩
  obtain ⟨σ, hσ, hG⟩ := exists_reindex hGE
  -- notation along the reindexed sequence
  have hsC : ∀ n, 0 < Cc.sC (σ n) i := fun n => Cc.sC_pos _ i
  have hspos : ∀ n l, 0 < s (σ n) l := fun n l =>
    (Cc.sC_pos (σ n) (Cc.comp l)).trans_le (Cc.sC_le (σ n) l)
  set cellF : ℕ → Fin h₀ → Plane → ℝ := fun n m =>
    rescale (Cc.sC (σ n) i) (Cc.centre (σ n) i) (P.seed (σ n) (pole m) + P.add (σ n) (pole m))
    with hcellF
  have hsum : ∀ n, discNative (Cc.sC (σ n) i) (Cc.centre (σ n) i) (Cc.A (σ n) i)
      ((Ω (σ n))ᶜ.indicator (T.V (σ n))) = ∑ m, cellF n m := by
    intro n
    have hdisc := ch_disc_indicator ((Ω (σ n))ᶜ.indicator (T.V (σ n)))
      (fun l => P.seed (σ n) l + P.add (σ n) l) (P.sum (σ n)) Cc.comp (Cc.centre (σ n))
      (Cc.A (σ n)) (Cc.cell_in (σ n)) i (hG n).2.1
    rw [discNative, hdisc, ch_rescale_sum]
    rw [← Finset.sum_coe_sort Ls]
    exact (Equiv.sum_comp e.symm (fun x : Ls => rescale (Cc.sC (σ n) i) (Cc.centre (σ n) i)
      (P.seed (σ n) x.1 + P.add (σ n) x.1))).symm
  have hcellAdm : ∀ n m, Admissible (T.γ (σ n)) (P.seed (σ n) (pole m) + P.add (σ n) (pole m)) := by
    intro n m
    refine ⟨(P.seed_measurable _ _).add (P.add_measurable _ _),
      fun x => add_nonneg (P.seed_nonneg _ _ x) (P.add_nonneg _ _ x),
      (P.seed_memLp _ _).add (P.add_memLp _ _), fun h0 => ?_⟩
    have hlow := ((hG n).2.2.2.2.2.2.2.2.2.1 (pole m)).1
    have hz : ∫⁻ x, ENNReal.ofReal (P.seed (σ n) (pole m) x) = 0 := by
      rw [lintegral_eq_zero_iff (P.seed_measurable _ _).ennreal_ofReal]
      filter_upwards [h0] with x hx
      have h1 := P.seed_nonneg (σ n) (pole m) x
      have h2 := P.add_nonneg (σ n) (pole m) x
      simp only [Pi.add_apply, Pi.zero_apply] at hx
      simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero]
      linarith
    rw [hz, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hlow
    have := T.γ_pos (σ n)
    nlinarith
  have hcellAdm' : ∀ n m, Admissible (T.γ (σ n)) (cellF n m) := fun n m =>
    Cells.admissible_rescale (T.γ_pos _) (hsC n) (Cc.centre (σ n) i) (hcellAdm n m)
  have hcellMass : ∀ n m, cs * T.γ (σ n) ≤ ∫ x, cellF n m x ∧
      ∫ x, cellF n m x ≤ (Cs + 1) * T.γ (σ n) := by
    intro n m
    have hγ := T.γ_pos (σ n)
    have hsm := (hG n).2.2.2.2.2.2.2.2.2.1 (pole m)
    have hlog := (hG n).2.2.2.2.2.2.2.2.2.2.2.2.2.1 (pole m)
    have hcell : ∫ x, cellF n m x = (∫ x, P.seed (σ n) (pole m) x) + ∫ x, P.add (σ n) (pole m) x := by
      rw [show (∫ x, cellF n m x) = ∫ x, rescale (Cc.sC (σ n) i) (Cc.centre (σ n) i)
        (P.seed (σ n) (pole m) + P.add (σ n) (pole m)) x from rfl,
        FinalAux.integral_rescale (hsC n)]
      simp only [Pi.add_apply]
      exact integral_add (P.seed_integrable (σ n) (pole m)) (P.add_integrable (σ n) (pole m))
    have hadd0 : 0 ≤ ∫ x, P.add (σ n) (pole m) x := integral_nonneg (P.add_nonneg _ _)
    have hadd : ∫ x, P.add (σ n) (pole m) x ≤ 1 * T.γ (σ n) := by
      refine ch_integral_le (P.add_nonneg _ _) (P.add_measurable _ _) (by positivity)
        ((ch_lintegral_le_weighted hγ.le (P.add_nonneg _ _) (fun x => Real.log_nonneg
          (by have := norm_nonneg (x - X (σ n) (pole m)); nlinarith [hspos n (pole m)]))).trans
          hlog)
    have hs1 := ch_le_integral (P.seed_nonneg _ _) (P.seed_integrable _ _) hsm.1
    have hCs : 0 ≤ Cs * T.γ (σ n) := by
      rcases (ENNReal.ofReal_le_ofReal_iff'.1 (hsm.1.trans hsm.2)) with h | h
      · exact le_trans (by positivity) h
      · nlinarith
    have hs2 := ch_integral_le (P.seed_nonneg _ _) (P.seed_measurable _ _) hCs hsm.2
    rw [hcell]
    exact ⟨le_trans hs1 (le_add_of_nonneg_right hadd0),
      le_trans (add_le_add hs2 hadd) (by ring_nf; exact le_rfl)⟩
  have hrank : ∀ m, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u > 0,
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (cellF n m x * cellF n m y *
        (freeKernel u (x - y) - freeKernelAt u (P.ρ (σ n) (pole m) /
          (s (σ n) (pole m) / Cc.sC (σ n) i))) ^ 2) ≤ ENNReal.ofReal ε := by
    intro m ε hε
    have h := PoleCells.rank_one_native T.γ_pos T.γ_lim (fun n l => (Cc.sC_pos n (Cc.comp l)).trans_le
      (Cc.sC_le n l)) P (pole m) ε hε
    filter_upwards [eventually_comp_reindex hσ h] with n hn u hu
    have hnat : 0 < s (σ n) (pole m) / Cc.sC (σ n) i := div_pos (hspos n _) (hsC n)
    have e := hsInt_rescale hnat (Cc.sC (σ n) i • (X (σ n) (pole m) - Cc.centre (σ n) i))
      (cellF n m) u (P.ρ (σ n) (pole m) / (s (σ n) (pole m) / Cc.sC (σ n) i))
    rw [mul_div_cancel₀ _ hnat.ne', ← ch_rescale_rescale (hsC n) (hspos n _)] at e
    rw [← e]
    exact hn (u / (s (σ n) (pole m) / Cc.sC (σ n) i)) (div_pos hu hnat)
  refine ⟨σ, hσ, ⟨{
    cell := cellF
    ρ := fun n m => P.ρ (σ n) (pole m)
    centre := fun n m => Cc.sC (σ n) i • (X (σ n) (pole m) - Cc.centre (σ n) i)
    native := fun n m => s (σ n) (pole m) / Cc.sC (σ n) i
    γ_pos := fun n => T.γ_pos _
    γ_lim := tendsto_comp_reindex hσ T.γ_lim
    admissible := ?admissible
    integrable := ?integrable
    cell_admissible := ?cell_admissible
    cell_integrable := ?cell_integrable
    sum_cells := hsum
    cells_disjoint := fun n m m' hmm' =>
      ch_disjoint_rescale (hsC n) _ (P.disjoint (σ n) (hpole_inj.ne hmm'))
    support := ?support
    k_pos := fun n => div_pos (hG n).1 (hsC n)
    depth_large := ?depth_large
    radii := fun n => ⟨(hG n).2.2.2.2.2.2.2.1, mul_lt_mul_of_pos_left (hA' (σ n) i).2 (hsC n)⟩
    S'_lim := tendsto_comp_reindex hσ (hsA' i)
    gap_log := ?gap_log
    ell0 := ?ell0
    count := ?count
    mass_le := ?mass_le
    far := ?far
    rank_one := ?rank_one
    neutral := ?neutral
    native_ge := fun n m => by
      rw [le_div_iff₀ (hsC n), one_mul, ← hpole m]; exact Cc.sC_le (σ n) (pole m)
    slowest := fun n => by
      obtain ⟨l, hl, hl'⟩ := Cc.sC_eq (σ n) i
      have hlL : l ∈ Ls := Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩
      refine ⟨e ⟨l, hlL⟩, ?_⟩
      have : pole (e ⟨l, hlL⟩) = l := by simp [pole]
      rw [this, ← hl', div_self (hsC n).ne']
    ρ_pos := fun n m => P.ρ_pos _ _
    cell_mass := ?cell_mass
    cell_price := ?cell_price
    cell_logmoment := ?cell_logmoment
    rho_log := ⟨Cρ, fun n m => (hG n).2.2.2.2.2.2.2.2.1 (pole m)⟩ }⟩⟩
  case support =>
    intro n x hx
    have h := ch_rescale_ne_zero hx
    have hmem := Set.mem_of_indicator_ne_zero h
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.2 (hsC n).le), inv_mul_le_iff₀ (hsC n)] at hmem
    exact hmem
  case count =>
    intro n
    obtain ⟨h1, h2⟩ := (hG n).2.2.1
    refine ⟨?_, ?_⟩
    · rw [discNative, Cells.kSq_rescale (hsC n)]
      calc ENNReal.ofReal (1 / 4) = ENNReal.ofReal ((Cc.sC (σ n) i)⁻¹ ^ 2) *
            ENNReal.ofReal (Cc.sC (σ n) i ^ 2 / 4) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            have := (hsC n).ne'
            congr 1; field_simp
        _ ≤ _ := by gcongr
    · rw [discNative, Cells.kSq_rescale (hsC n), h2, mul_zero]
  case depth_large =>
    refine ⟨cd / 2, by positivity, fun n => ?_⟩
    obtain ⟨hu0, -, -, hd, -, -, hw, -⟩ := hG n
    have hk0 := hk (σ n)
    have hγ := T.γ_pos (σ n)
    have hlog : Real.log (1 / (u (σ n) / Cc.sC (σ n) i)) =
        Real.log (Cc.sC (σ n) i / k (σ n)) - Real.log (u (σ n) / k (σ n)) := by
      rw [one_div_div, Real.log_div (hsC n).ne' hu0.ne', Real.log_div (hsC n).ne' hk0.ne',
        Real.log_div hu0.ne' hk0.ne']; ring
    rw [hlog]
    have hT : cd / T.γ (σ n) ≤ Real.log (Cc.sC (σ n) i / k (σ n)) := hd
    have hε : ε₁ ≤ 1 / 2 := min_le_left _ _
    have h1 := (abs_le.1 hw).2
    have hT0 : 0 ≤ Real.log (Cc.sC (σ n) i / k (σ n)) := le_trans (by positivity) hT
    have h2 : cd ≤ T.γ (σ n) * Real.log (Cc.sC (σ n) i / k (σ n)) := by
      rw [div_le_iff₀ hγ] at hT; linarith
    nlinarith
  case gap_log =>
    refine ⟨c₀ / 2, by positivity, fun n => ?_⟩
    obtain ⟨hu0, -, -, hd, -, hg, hw, -⟩ := hG n
    have hk0 := hk (σ n)
    have hγ := T.γ_pos (σ n)
    have hlog : Real.log (1 / (u (σ n) / Cc.sC (σ n) i)) =
        Real.log (Cc.sC (σ n) i / k (σ n)) - Real.log (u (σ n) / k (σ n)) := by
      rw [one_div_div, Real.log_div (hsC n).ne' hu0.ne', Real.log_div (hsC n).ne' hk0.ne',
        Real.log_div hu0.ne' hk0.ne']; ring
    have hSS : Cc.sC (σ n) i * Cc.A (σ n) i / (Cc.sC (σ n) i * A' (σ n) i) =
        Cc.A (σ n) i / A' (σ n) i := mul_div_mul_left _ _ (hsC n).ne'
    rw [hlog, hSS]
    have hT0 : 0 ≤ Real.log (Cc.sC (σ n) i / k (σ n)) := le_trans (by positivity) hd
    have hε : ε₁ ≤ 1 / 2 := min_le_left _ _
    have h1 := (abs_le.1 hw).1
    have h2 : -Real.log (u (σ n) / k (σ n)) ≤ Real.log (Cc.sC (σ n) i / k (σ n)) := by
      nlinarith [mul_le_mul_of_nonneg_right hε hT0]
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt (half_pos hc₀))
    nlinarith
  case ell0 =>
    refine ⟨3 * κ / 8, by positivity, fun n => ?_⟩
    obtain ⟨hu0, -, -, hd, hsm, -, hw, -⟩ := hG n
    have hk0 := hk (σ n)
    have hA0 := Cc.A_pos (σ n) i
    have hγ := T.γ_pos (σ n)
    have hlog : Real.log (1 / (u (σ n) / Cc.sC (σ n) i)) =
        Real.log (Cc.sC (σ n) i / k (σ n)) - Real.log (u (σ n) / k (σ n)) := by
      rw [one_div_div, Real.log_div (hsC n).ne' hu0.ne', Real.log_div (hsC n).ne' hk0.ne',
        Real.log_div hu0.ne' hk0.ne']; ring
    have hlog2 : Real.log (1 / (u (σ n) / Cc.sC (σ n) i)) -
        Real.log (Cc.sC (σ n) i * Cc.A (σ n) i) =
          -Real.log (u (σ n) / k (σ n)) - Real.log (k (σ n) * Cc.A (σ n) i) := by
      rw [one_div_div, Real.log_div (hsC n).ne' hu0.ne', Real.log_mul (hsC n).ne' hA0.ne',
        Real.log_div hu0.ne' hk0.ne', Real.log_mul hk0.ne' hA0.ne']; ring
    have hkA : Real.log (k (σ n) * Cc.A (σ n) i) ≤ -(κ * Real.log (Cc.sC (σ n) i / k (σ n))) := by
      have := Real.log_le_log (by positivity) hsm
      rwa [Real.log_exp] at this
    rw [hlog2, hlog]
    have hT0 : 0 ≤ Real.log (Cc.sC (σ n) i / k (σ n)) := le_trans (by positivity) hd
    have hε1 : ε₁ ≤ 1 / 2 := min_le_left _ _
    have hε2 : ε₁ ≤ κ / 4 := min_le_right _ _
    have h1 := abs_le.1 hw
    nlinarith [mul_le_mul_of_nonneg_right hε2 hT0, mul_le_mul_of_nonneg_right hε1 hT0]
  case far =>
    have hfarσ : IsO1 fun n => Real.log (Cc.sC (σ n) i / k (σ n)) *
        (Cc.sC (σ n) i * Cc.A (σ n) i) ^ (2 / Exps.Q (T.γ (σ n))) *
        lpNorm (T.γ (σ n)) (rescale (Cc.sC (σ n) i) (Cc.centre (σ n) i)
          ({x | A' (σ n) i / 16 ≤ ‖x - Cc.centre (σ n) i‖}.indicator
            ((closedBall (Cc.centre (σ n) i) (Cc.A (σ n) i)).indicator
              ((Ω (σ n))ᶜ.indicator (T.V (σ n)))))) :=
      tendsto_comp_reindex hσ (hfar i)
    have hratio : IsBdd fun n => Real.log (1 / (u (σ n) / Cc.sC (σ n) i)) /
        Real.log (Cc.sC (σ n) i / k (σ n)) := by
      refine ⟨2, Filter.Eventually.of_forall fun n => ?_⟩
      obtain ⟨hu0, -, -, hd, -, -, hw, -⟩ := hG n
      have hk0 := hk (σ n)
      have hγ := T.γ_pos (σ n)
      have hT : 0 < Real.log (Cc.sC (σ n) i / k (σ n)) := lt_of_lt_of_le (by positivity) hd
      have hlog : Real.log (1 / (u (σ n) / Cc.sC (σ n) i)) =
          Real.log (Cc.sC (σ n) i / k (σ n)) - Real.log (u (σ n) / k (σ n)) := by
        rw [one_div_div, Real.log_div (hsC n).ne' hu0.ne', Real.log_div (hsC n).ne' hk0.ne',
          Real.log_div hu0.ne' hk0.ne']; ring
      have hε : ε₁ ≤ 1 / 2 := min_le_left _ _
      have h1 := abs_le.1 hw
      rw [abs_div, abs_of_pos hT, div_le_iff₀ hT, hlog, abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_right hε hT.le]
    refine (hfarσ.mul_isBdd hratio).congr' (Filter.Eventually.of_forall fun n => ?_)
    obtain ⟨hu0, -, -, hd, -, -, -, -⟩ := hG n
    have hT : 0 < Real.log (Cc.sC (σ n) i / k (σ n)) :=
      lt_of_lt_of_le (by have := T.γ_pos (σ n); positivity) hd
    have hset : Cells.unscaleSet (Cc.sC (σ n) i) (Cc.centre (σ n) i)
        {x | Cc.sC (σ n) i * A' (σ n) i / 16 ≤ ‖x‖} =
          {x | A' (σ n) i / 16 ≤ ‖x - Cc.centre (σ n) i‖} := by
      ext y
      simp only [Cells.unscaleSet, Set.mem_setOf_eq, norm_smul, Real.norm_of_nonneg (hsC n).le]
      constructor <;> intro h <;> nlinarith [hsC n]
    simp only [Pi.mul_apply, discNative]
    rw [Cells.indicator_rescale (hsC n), hset]
    field_simp
  case cell_admissible =>
    exact fun n m => Cells.admissible_rescale (T.γ_pos _) (hsC n) _ (hcellAdm n m)
  case cell_integrable =>
    exact fun n m => ch_integrable_rescale (hsC n) _
      ((P.seed_integrable _ _).add (P.add_integrable _ _))
  case admissible =>
    intro n
    rw [hsum n]
    have hne : Nonempty (Fin h₀) := by
      obtain ⟨l, hl, -⟩ := Cc.sC_eq (σ n) i
      exact ⟨e ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩⟩
    obtain ⟨m₀⟩ := hne
    have hadm := fun m => Cells.admissible_rescale (T.γ_pos (σ n)) (hsC n) (Cc.centre (σ n) i)
      (hcellAdm n m)
    refine ⟨by
      convert Finset.measurable_sum Finset.univ (fun m _ => (hadm m).1) using 1
      ext x; simp [Finset.sum_apply, cellF], fun x => by
      rw [Finset.sum_apply]; exact Finset.sum_nonneg fun m _ => (hadm m).2.1 x,
      memLp_finsetSum' _ fun m _ => (hadm m).2.2.1, fun h0 => (hadm m₀).2.2.2 ?_⟩
    filter_upwards [h0] with x hx
    have h1 : cellF n m₀ x ≤ ∑ m, cellF n m x :=
      Finset.single_le_sum (f := fun m => cellF n m x) (fun m _ => (hadm m).2.1 x)
        (Finset.mem_univ m₀)
    have h2 := (hadm m₀).2.1 x
    simp only [Finset.sum_apply, Pi.zero_apply] at hx
    simp only [Pi.zero_apply]
    linarith
  case integrable =>
    intro n
    rw [hsum n]
    exact integrable_finsetSum' _ fun m _ => ch_integrable_rescale (hsC n) _
      ((P.seed_integrable _ _).add (P.add_integrable _ _))
  case mass_le =>
    refine ⟨Cs + 1, fun n => ?_⟩
    simp only [mass, Measure.restrict_univ]
    rw [hsum n]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun m _ => ch_integrable_rescale (hsC n) _
      ((P.seed_integrable _ _).add (P.add_integrable _ _))]
    calc ∑ m, ∫ x, cellF n m x ≤ ∑ _m : Fin h₀, (Cs + 1) * T.γ (σ n) :=
          Finset.sum_le_sum fun m _ => (hcellMass n m).2
      _ = (Cs + 1) * h₀ * T.γ (σ n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  case rank_one => exact hrank
  case neutral =>
    intro ε hε
    set δ := ε / ((h₀ : ℝ) + 1) with hδdef
    have hδ : 0 < δ := by positivity
    have hall : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ m, ∀ u > 0,
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (cellF n m x * cellF n m y *
          (freeKernel u (x - y) - freeKernelAt u (P.ρ (σ n) (pole m) /
            (s (σ n) (pole m) / Cc.sC (σ n) i))) ^ 2) ≤ ENNReal.ofReal (δ ^ 2) := by
      rw [Filter.eventually_all]
      exact fun m => hrank m (δ ^ 2) (by positivity)
    filter_upwards [hall] with n hn u hu f hf
    have h := neutral_of_rank_one (T.γ_pos (σ n)) hu hδ.le (cellF n)
      (fun m => P.ρ (σ n) (pole m) / (s (σ n) (pole m) / Cc.sC (σ n) i))
      (fun m => Cells.admissible_rescale (T.γ_pos _) (hsC n) _ (hcellAdm n m))
      (fun m => ch_integrable_rescale (hsC n) _
        ((P.seed_integrable _ _).add (P.add_integrable _ _)))
      (fun m m' hmm' => ch_disjoint_rescale (hsC n) _ (P.disjoint (σ n) (hpole_inj.ne hmm')))
      (fun m => hn m u hu) f hf
    rw [hsum n]
    refine h.trans ?_
    have hf2 := sq_nonneg ‖f‖
    have : (h₀ : ℝ) * δ ≤ ε := by
      rw [hδdef, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    nlinarith
  case cell_mass =>
    refine ⟨cs, Cs + 1, hcs, fun n m => ?_⟩
    simp only [mass, Measure.restrict_univ]
    exact hcellMass n m
  case cell_price =>
    obtain ⟨cL, CL, hcL, hCL, hL1⟩ := L1_bounds
    refine ⟨Cp + CL, fun n m => ?_⟩
    have hγ := T.γ_pos (σ n)
    obtain ⟨hpr, -, hlp, -, hγ1⟩ := (hG n).2.2.2.2.2.2.2.2.2.2
    have hsl := hspos n (pole m)
    have hnat : 0 < s (σ n) (pole m) / Cc.sC (σ n) i := div_pos hsl (hsC n)
    have hcell0 : ∀ x, 0 ≤ cellF n m x := (hcellAdm' n m).2.1
    have e1 := Cells.price_rescale (γ := T.γ (σ n)) hnat
      (Cc.sC (σ n) i • (X (σ n) (pole m) - Cc.centre (σ n) i)) hcell0
    rw [← ch_rescale_rescale (hsC n) hsl] at e1
    have hr : Exps.r (T.γ (σ n)) = 2 * T.γ (σ n) := rfl
    rw [hr] at e1
    show (s (σ n) (pole m) / Cc.sC (σ n) i) ^ (-(2 * T.γ (σ n))) * price (T.γ (σ n)) (cellF n m)
      Set.univ ≤ Cp + CL
    rw [← e1]
    have hadd : rescale (s (σ n) (pole m)) (X (σ n) (pole m))
        (P.seed (σ n) (pole m) + P.add (σ n) (pole m)) =
        rescale (s (σ n) (pole m)) (X (σ n) (pole m)) (P.seed (σ n) (pole m)) +
          rescale (s (σ n) (pole m)) (X (σ n) (pole m)) (P.add (σ n) (pole m)) := by
      funext x; simp only [rescale, Pi.add_apply]; ring
    have hmeas : ∀ f : Plane → ℝ, Measurable f → Measurable (rescale (s (σ n) (pole m))
        (X (σ n) (pole m)) f) := fun f hf =>
      measurable_const.mul (hf.comp (measurable_const.add (measurable_const_smul _)))
    have hnn : ∀ f : Plane → ℝ, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ rescale (s (σ n) (pole m))
        (X (σ n) (pole m)) f x := fun f hf x => by
      simp only [rescale]; exact mul_nonneg (by positivity) (hf _)
    rw [hadd, ch_price_add hγ (hmeas _ (P.seed_measurable _ _)) (hmeas _ (P.add_measurable _ _))
      (hnn _ (P.seed_nonneg _ _)) (hnn _ (P.add_nonneg _ _))
      (Cells.memLp_rescale hγ hsl _ (P.seed_measurable _ _) (P.seed_nonneg _ _) (P.seed_memLp _ _))
      (Cells.memLp_rescale hγ hsl _ (P.add_measurable _ _) (P.add_nonneg _ _) (P.add_memLp _ _))
      (ch_disjoint_rescale hsl _ (P.seed_add_disjoint _ _))]
    exact add_le_add (hpr (pole m))
      (ch_price_le_of_lpNorm hγ hγ1 (hL1 _ hγ hγ1).2 (hnn _ (P.add_nonneg _ _)) (hlp (pole m)))
  case cell_logmoment =>
    refine ⟨Csup ^ 2 * max Cs 0 + 1, fun n m => ?_⟩
    have hγ := T.γ_pos (σ n)
    obtain ⟨-, hsup, -, hlog, -⟩ := (hG n).2.2.2.2.2.2.2.2.2.2
    have hsm := ((hG n).2.2.2.2.2.2.2.2.2.1 (pole m)).2
    have hsl := hspos n (pole m)
    set Lf : Plane → ℝ := fun y => Real.log (2 + s (σ n) (pole m) * ‖y - X (σ n) (pole m)‖)
      with hLf
    have hL0 : ∀ y, 0 ≤ Lf y := fun y => Real.log_nonneg
      (by have := norm_nonneg (y - X (σ n) (pole m)); nlinarith)
    have hcv : ∫⁻ x, ENNReal.ofReal (cellF n m x * Lf (Cc.centre (σ n) i + (Cc.sC (σ n) i)⁻¹ • x) ^ 2) =
        ∫⁻ y, ENNReal.ofReal ((P.seed (σ n) (pole m) + P.add (σ n) (pole m)) y * Lf y ^ 2) :=
      FinalUnits.lintegral_ofReal_rescale' (hsC n) (Cc.centre (σ n) i)
        (f := P.seed (σ n) (pole m) + P.add (σ n) (pole m))
        (fun y => add_nonneg (P.seed_nonneg (σ n) (pole m) y) (P.add_nonneg (σ n) (pole m) y))
        (fun y => Lf y ^ 2)
    have hpt : ∀ x, Real.log (2 + s (σ n) (pole m) / Cc.sC (σ n) i *
        ‖x - Cc.sC (σ n) i • (X (σ n) (pole m) - Cc.centre (σ n) i)‖) =
          Lf (Cc.centre (σ n) i + (Cc.sC (σ n) i)⁻¹ • x) := fun x => by
      simp only [hLf]
      have e : Cc.centre (σ n) i + (Cc.sC (σ n) i)⁻¹ • x - X (σ n) (pole m) =
          (Cc.sC (σ n) i)⁻¹ • (x - Cc.sC (σ n) i • (X (σ n) (pole m) - Cc.centre (σ n) i)) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ (hsC n).ne', one_smul]; abel
      rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hsC n).le)]
      congr 2
      field_simp
    show ENNReal.ofReal (T.γ (σ n)) * ∫⁻ x, ENNReal.ofReal (cellF n m x *
      Real.log (2 + s (σ n) (pole m) / Cc.sC (σ n) i *
        ‖x - Cc.sC (σ n) i • (X (σ n) (pole m) - Cc.centre (σ n) i)‖) ^ 2) ≤ _
    simp only [hpt]
    rw [hcv, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hmeas : Measurable fun y =>
        ENNReal.ofReal ((T.γ (σ n))⁻¹ * Csup ^ 2 * P.seed (σ n) (pole m) y) :=
      ((P.seed_measurable _ _).const_mul _).ennreal_ofReal
    calc ∫⁻ y, ENNReal.ofReal (T.γ (σ n)) *
          ENNReal.ofReal ((P.seed (σ n) (pole m) + P.add (σ n) (pole m)) y * Lf y ^ 2)
        ≤ ∫⁻ y, (ENNReal.ofReal ((T.γ (σ n))⁻¹ * Csup ^ 2 * P.seed (σ n) (pole m) y) +
          ENNReal.ofReal ((T.γ (σ n))⁻¹ *
            (P.add (σ n) (pole m) y * (1 + T.γ (σ n) * Lf y) ^ 2))) := by
          refine lintegral_mono fun y => ?_
          rw [← ENNReal.ofReal_mul hγ.le]
          refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
          have ha0 := P.seed_nonneg (σ n) (pole m) y
          have hb0 := P.add_nonneg (σ n) (pole m) y
          have hγL := mul_nonneg hγ.le (hL0 y)
          have ha : T.γ (σ n) * (P.seed (σ n) (pole m) y * Lf y ^ 2) ≤
              (T.γ (σ n))⁻¹ * Csup ^ 2 * P.seed (σ n) (pole m) y := by
            by_cases h : P.seed (σ n) (pole m) y = 0
            · simp [h]
            · have h1 : T.γ (σ n) * Lf y ≤ Csup := hsup (pole m) y h
              have h2 : (T.γ (σ n) * Lf y) ^ 2 ≤ Csup ^ 2 := pow_le_pow_left₀ hγL h1 2
              have e : T.γ (σ n) * (P.seed (σ n) (pole m) y * Lf y ^ 2) =
                  (T.γ (σ n))⁻¹ * P.seed (σ n) (pole m) y * (T.γ (σ n) * Lf y) ^ 2 := by
                field_simp
              rw [e]
              calc (T.γ (σ n))⁻¹ * P.seed (σ n) (pole m) y * (T.γ (σ n) * Lf y) ^ 2
                  ≤ (T.γ (σ n))⁻¹ * P.seed (σ n) (pole m) y * Csup ^ 2 :=
                    mul_le_mul_of_nonneg_left h2 (mul_nonneg (inv_nonneg.2 hγ.le) ha0)
                _ = _ := by ring
          have hb : T.γ (σ n) * (P.add (σ n) (pole m) y * Lf y ^ 2) ≤
              (T.γ (σ n))⁻¹ * (P.add (σ n) (pole m) y * (1 + T.γ (σ n) * Lf y) ^ 2) := by
            have e : T.γ (σ n) * (P.add (σ n) (pole m) y * Lf y ^ 2) =
                (T.γ (σ n))⁻¹ * (P.add (σ n) (pole m) y * (T.γ (σ n) * Lf y) ^ 2) := by
              field_simp
            rw [e]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hb0)
              (inv_nonneg.2 hγ.le)
            nlinarith
          have e : T.γ (σ n) * ((P.seed (σ n) (pole m) + P.add (σ n) (pole m)) y * Lf y ^ 2) =
              T.γ (σ n) * (P.seed (σ n) (pole m) y * Lf y ^ 2) +
                T.γ (σ n) * (P.add (σ n) (pole m) y * Lf y ^ 2) := by
            simp only [Pi.add_apply]; ring
          rw [e]
          exact add_le_add ha hb
      _ = ENNReal.ofReal ((T.γ (σ n))⁻¹ * Csup ^ 2) *
            (∫⁻ y, ENNReal.ofReal (P.seed (σ n) (pole m) y)) +
          ENNReal.ofReal ((T.γ (σ n))⁻¹) * ∫⁻ y, ENNReal.ofReal (P.add (σ n) (pole m) y *
            (1 + T.γ (σ n) * Lf y) ^ 2) := by
          rw [lintegral_add_left hmeas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          · exact lintegral_congr fun y => ENNReal.ofReal_mul (by positivity)
          · exact lintegral_congr fun y => ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal ((T.γ (σ n))⁻¹ * Csup ^ 2) * ENNReal.ofReal (max Cs 0 * T.γ (σ n)) +
          ENNReal.ofReal ((T.γ (σ n))⁻¹) * ENNReal.ofReal (1 * T.γ (σ n)) := by
          gcongr
          · exact hsm.trans (ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right (le_max_left _ _) hγ.le))
          · exact hlog (pole m)
      _ = ENNReal.ofReal (Csup ^ 2 * max Cs 0 + 1) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          field_simp


end ScreenStage

end LTFixedRank
