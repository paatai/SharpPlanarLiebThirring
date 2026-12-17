import LTFixedRank.Tree.Split.Cauchy
import LTFixedRank.Tree.Split.Node

/-!
# Cauchy bounds for the child strip

The child blocks `A⁰ = A_GG + A_GF R_F A_FG` need Cauchy bounds with separate constants for the
norm and the derivatives (`‖A_GF‖ ≈ γ l` but `‖A_GF'‖ ≈ γ`) and an inverse bound whose radius
does not shrink with `M ≈ ‖R_F‖`: the right parameter is `b M`, with `b` the derivative constant.

* `cauchy_comp_split`: `‖(f ∘ g)⁽ᵐ⁾‖ ≤ (a₁ b₂ + b₁ a₂ + b₁ b₂) m! (ρ/2)⁻ᵐ`.
* `cauchy_inverse_small`: `‖R⁽ᵐ⁾‖ ≤ b M² m! (ρ/6)⁻ᵐ` for `R = (1 - B)⁻¹`, when `b M ≤ 1`.
* `fastElim_strip`: the fast elimination `A + A_{·F} (1 - A_F - boost)⁻¹ A_{F·}`.
-/

open Set Filter Topology Finset
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

section DBound

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- `f` is smooth on `U` and `‖f⁽ᵐ⁾(t)‖ ≤ c m` for `t ∈ s`, `m ≥ 1`. -/
structure DBound (f : ℝ → E) (U s : Set ℝ) (c : ℕ → ℝ) : Prop where
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) f U
  bound : ∀ t ∈ s, ∀ m : ℕ, 1 ≤ m → ‖iteratedDeriv m f t‖ ≤ c m

namespace DBound

variable {f g : ℝ → E} {U s : Set ℝ} {c d : ℕ → ℝ}

theorem mono (h : DBound f U s c) (hcd : ∀ m, 1 ≤ m → c m ≤ d m) : DBound f U s d :=
  ⟨h.smooth, fun t ht m hm => (h.bound t ht m hm).trans (hcd m hm)⟩

theorem subset (h : DBound f U s c) {U' s' : Set ℝ} (hU : U' ⊆ U) (hs : s' ⊆ s) :
    DBound f U' s' c :=
  ⟨h.smooth.mono hU, fun t ht m hm => h.bound t (hs ht) m hm⟩

theorem const (v : E) (U s : Set ℝ) : DBound (fun _ => v) U s fun _ => 0 :=
  ⟨contDiffOn_const, fun t _ m hm => by rw [iteratedDeriv_const, if_neg (by omega), norm_zero]⟩

theorem add (hf : DBound f U s c) (hg : DBound g U s d) (hU : IsOpen U) (hsU : s ⊆ U) :
    DBound (fun t => f t + g t) U s fun m => c m + d m := by
  refine ⟨hf.smooth.add hg.smooth, fun t ht m hm => ?_⟩
  have hUt : U ∈ 𝓝 t := hU.mem_nhds (hsU ht)
  have e : iteratedDeriv m (fun t => f t + g t) t = iteratedDeriv m f t + iteratedDeriv m g t :=
    iteratedDeriv_add ((hf.smooth.contDiffAt hUt).of_le (by exact_mod_cast le_top))
      ((hg.smooth.contDiffAt hUt).of_le (by exact_mod_cast le_top))
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (hf.bound t ht m hm) (hg.bound t ht m hm))

theorem clm (hf : DBound f U s c) (hU : IsOpen U) (hsU : s ⊆ U) (L : E →L[ℝ] F) {k : ℝ}
    (hk : 0 ≤ k) (hL : ‖L‖ ≤ k) : DBound (fun t => L (f t)) U s fun m => k * c m := by
  refine ⟨L.contDiff.comp_contDiffOn hf.smooth, fun t ht m hm => ?_⟩
  have h := ContinuousLinearMap.norm_iteratedFDeriv_comp_left L
    (hf.smooth.contDiffAt (hU.mem_nhds (hsU ht))) (n := m) (by exact_mod_cast le_top)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  exact h.trans (mul_le_mul hL (hf.bound t ht m hm) (norm_nonneg _) hk)

theorem sum {ι : Type*} (I : Finset ι) {f : ι → ℝ → E} {c : ι → ℕ → ℝ}
    (hf : ∀ i ∈ I, DBound (f i) U s (c i)) (hU : IsOpen U) (hsU : s ⊆ U) :
    DBound (fun t => ∑ i ∈ I, f i t) U s fun m => ∑ i ∈ I, c i m := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using DBound.const (0 : E) U s
  | insert a I ha ih =>
    have h := (hf a (Finset.mem_insert_self a I)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) hU hsU
    exact ⟨by simpa [Finset.sum_insert ha] using h.smooth,
      fun t ht m hm => by simpa [Finset.sum_insert ha] using h.bound t ht m hm⟩

end DBound

end DBound

/-- `ρ⁻ᵐ ≤ (ρ/c)⁻ᵐ` for `c ≥ 1`. -/
theorem inv_pow_le_div {ρ c : ℝ} (hρ : 0 < ρ) (hc : 1 ≤ c) (m : ℕ) :
    ρ⁻¹ ^ m ≤ (ρ / c)⁻¹ ^ m := by
  apply pow_le_pow_left₀ (by positivity)
  rw [inv_div]
  calc ρ⁻¹ = 1 / ρ := (one_div ρ).symm
    _ ≤ c / ρ := by gcongr

section Split

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Composition with split constants.** If `‖f‖ ≤ a₁`, `‖f⁽ᵐ⁾‖ ≤ b₁ m! ρ⁻ᵐ` (`m ≥ 1`), and the
same for `g` with `a₂, b₂`, on `s`, then `‖(f ∘ g)⁽ᵐ⁾‖ ≤ (a₁ b₂ + b₁ a₂ + b₁ b₂) m! (ρ/2)⁻ᵐ`
(`m ≥ 1`) on `s`. -/
theorem split_comp {f : ℝ → (F →L[ℝ] G)} {g : ℝ → (E →L[ℝ] F)} {U s : Set ℝ} (hU : IsOpen U)
    (hsU : s ⊆ U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    {a₁ b₁ a₂ b₂ ρ : ℝ} (hρ : 0 < ρ) (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (hf0 : ∀ t ∈ s, ‖f t‖ ≤ a₁)
    (hfm : ∀ t ∈ s, ∀ m : ℕ, 1 ≤ m → ‖iteratedDeriv m f t‖ ≤ b₁ * m.factorial * ρ⁻¹ ^ m)
    (hg0 : ∀ t ∈ s, ‖g t‖ ≤ a₂)
    (hgm : ∀ t ∈ s, ∀ m : ℕ, 1 ≤ m → ‖iteratedDeriv m g t‖ ≤ b₂ * m.factorial * ρ⁻¹ ^ m) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t => f t ∘L g t) U ∧
    ∀ t ∈ s, ∀ m : ℕ, 1 ≤ m → ‖iteratedDeriv m (fun t => f t ∘L g t) t‖ ≤
      (a₁ * b₂ + b₁ * a₂ + b₁ * b₂) * m.factorial * (ρ / 2)⁻¹ ^ m := by
  set Bm := ContinuousLinearMap.compL ℝ E F G
  have hBm := ContinuousLinearMap.norm_compL_le ℝ E F G
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun t => Bm (f t) (g t)) U :=
    Bm.isBoundedBilinearMap.contDiff.comp_contDiffOn (hf.prodMk hg)
  refine ⟨hsm, fun t ht m hm => ?_⟩
  have htU := hsU ht
  have h := ContinuousLinearMap.norm_iteratedFDerivWithin_le_of_bilinear Bm hf hg
    hU.uniqueDiffOn htU (n := m) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen m hU htU, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  have hsum : ∀ i ∈ range (m + 1), (m.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f U t‖ *
      ‖iteratedFDerivWithin ℝ (m - i) g U t‖ =
      (m.choose i : ℝ) * ‖iteratedDeriv i f t‖ * ‖iteratedDeriv (m - i) g t‖ := fun i _ => by
    rw [iteratedFDerivWithin_of_isOpen i hU htU, iteratedFDerivWithin_of_isOpen (m - i) hU htU,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  rw [Finset.sum_congr rfl hsum] at h
  set T := (a₁ * b₂ + b₁ * a₂ + b₁ * b₂) * m.factorial * ρ⁻¹ ^ m
  have hterm : ∀ i ∈ range (m + 1), (m.choose i : ℝ) * ‖iteratedDeriv i f t‖ *
      ‖iteratedDeriv (m - i) g t‖ ≤ T := by
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hc : (0 : ℝ) ≤ m.choose i := by positivity
    have hP : 0 ≤ (m.factorial : ℝ) * ρ⁻¹ ^ m := by positivity
    have hfac : (m.choose i : ℝ) * (i.factorial * ρ⁻¹ ^ i) * ((m - i).factorial * ρ⁻¹ ^ (m - i)) =
        m.factorial * ρ⁻¹ ^ m := by
      rw [← choose_mul_factorial_real him, ← pow_mul_pow_sub (x := ρ⁻¹) him]; ring
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have h2 := hgm t ht m hm
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero]
      calc ‖f t‖ * ‖iteratedDeriv m g t‖ ≤ a₁ * (b₂ * m.factorial * ρ⁻¹ ^ m) :=
            mul_le_mul (hf0 t ht) h2 (norm_nonneg _) ha₁
        _ ≤ T := by simp only [T]; nlinarith [mul_nonneg hb₁ ha₂, mul_nonneg hb₁ hb₂]
    rcases eq_or_lt_of_le him with rfl | him'
    · have h1 := hfm t ht i hi0
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero]
      calc ‖iteratedDeriv i f t‖ * ‖g t‖ ≤ (b₁ * i.factorial * ρ⁻¹ ^ i) * a₂ :=
            mul_le_mul h1 (hg0 t ht) (norm_nonneg _) (by positivity)
        _ ≤ T := by simp only [T]; nlinarith [mul_nonneg ha₁ hb₂, mul_nonneg hb₁ hb₂]
    · have h1 := hfm t ht i hi0
      have h2 := hgm t ht (m - i) (by omega)
      calc (m.choose i : ℝ) * ‖iteratedDeriv i f t‖ * ‖iteratedDeriv (m - i) g t‖
          ≤ (m.choose i : ℝ) * (b₁ * i.factorial * ρ⁻¹ ^ i) *
              (b₂ * (m - i).factorial * ρ⁻¹ ^ (m - i)) := by gcongr
        _ = b₁ * b₂ * ((m.choose i : ℝ) * (i.factorial * ρ⁻¹ ^ i) *
              ((m - i).factorial * ρ⁻¹ ^ (m - i))) := by ring
        _ = b₁ * b₂ * (m.factorial * ρ⁻¹ ^ m) := by rw [hfac]
        _ ≤ T := by simp only [T]; nlinarith [mul_nonneg ha₁ hb₂, mul_nonneg hb₁ ha₂]
  have hnn : 0 ≤ ∑ i ∈ range (m + 1), (m.choose i : ℝ) * ‖iteratedDeriv i f t‖ *
      ‖iteratedDeriv (m - i) g t‖ := Finset.sum_nonneg fun i _ => by positivity
  have hstep : ‖iteratedDeriv m (fun t => Bm (f t) (g t)) t‖ ≤ ((m + 1 : ℕ) : ℝ) * T := by
    refine (h.trans (mul_le_mul_of_nonneg_right hBm hnn)).trans ?_
    rw [one_mul]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have e : (fun t => f t ∘L g t) = fun t => Bm (f t) (g t) := rfl
  rw [e]
  refine hstep.trans ?_
  have hm2 : ((m + 1 : ℕ) : ℝ) ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : (ρ / 2)⁻¹ ^ m = 2 ^ m * ρ⁻¹ ^ m := by rw [inv_div, div_eq_mul_inv, mul_pow]
  have hT : 0 ≤ T := by simp only [T]; positivity
  calc ((m + 1 : ℕ) : ℝ) * T ≤ 2 ^ m * T := by gcongr
    _ = _ := by rw [h2]; simp only [T]; ring

end Split

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **(1) Composition with split norm and derivative constants.** -/
theorem cauchy_comp_split {f g : ℝ → (H →L[ℝ] H)} {U s : Set ℝ} (hU : IsOpen U) (hsU : s ⊆ U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    {a₁ b₁ a₂ b₂ ρ : ℝ} (hρ : 0 < ρ) (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (hf0 : ∀ t ∈ s, ‖f t‖ ≤ a₁)
    (hfm : ∀ t ∈ s, ∀ m : ℕ, 1 ≤ m → ‖iteratedDeriv m f t‖ ≤ b₁ * m.factorial * ρ⁻¹ ^ m)
    (hg0 : ∀ t ∈ s, ‖g t‖ ≤ a₂)
    (hgm : ∀ t ∈ s, ∀ m : ℕ, 1 ≤ m → ‖iteratedDeriv m g t‖ ≤ b₂ * m.factorial * ρ⁻¹ ^ m) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t => f t ∘L g t) U ∧
    ∀ t ∈ s, ∀ m : ℕ, 1 ≤ m → ‖iteratedDeriv m (fun t => f t ∘L g t) t‖ ≤
      (a₁ * b₂ + b₁ * a₂ + b₁ * b₂) * m.factorial * (ρ / 2)⁻¹ ^ m :=
  split_comp hU hsU hf hg hρ ha₁ hb₁ ha₂ hb₂ hf0 hfm hg0 hgm

variable [CompleteSpace H]

/-- **(2) Inverse of a small perturbation, with parameter `b M`.** If `‖(1 - B)⁻¹‖ ≤ M` and
`‖B⁽ᵐ⁾‖ ≤ b m! ρ⁻ᵐ` (`m ≥ 1`) on `s`, with `b M ≤ 1`, then `R = (1 - B)⁻¹` is smooth on an open
neighbourhood of `s` and `‖R⁽ᵐ⁾‖ ≤ b M² m! (ρ/6)⁻ᵐ` (`m ≥ 1`) on `s`. -/
theorem cauchy_inverse_small {B : ℝ → (H →L[ℝ] H)} {U s : Set ℝ} (hU : IsOpen U) (hsU : s ⊆ U)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) B U) {b M ρ : ℝ} (hρ : 0 < ρ) (hb : 0 ≤ b) (hM0 : 0 ≤ M)
    (hbM : b * M ≤ 1) (hunit : ∀ t ∈ s, IsUnit (1 - B t))
    (hM : ∀ t ∈ s, ‖Ring.inverse (1 - B t)‖ ≤ M)
    (hBm : ∀ t ∈ s, ∀ m : ℕ, 1 ≤ m → ‖iteratedDeriv m B t‖ ≤ b * m.factorial * ρ⁻¹ ^ m) :
    (∃ U' : Set ℝ, IsOpen U' ∧ s ⊆ U' ∧ U' ⊆ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun t => Ring.inverse (1 - B t)) U') ∧
    ∀ t ∈ s, ∀ m : ℕ, 1 ≤ m → ‖iteratedDeriv m (fun t => Ring.inverse (1 - B t)) t‖ ≤
      b * M ^ 2 * m.factorial * (ρ / 6)⁻¹ ^ m := by
  rcases hM0.eq_or_lt with hM0' | hMpos
  · -- `M = 0`: the operator space is trivial on `s`
    subst hM0'
    have htriv : s.Nonempty → Subsingleton (H →L[ℝ] H) := fun ⟨t, ht⟩ => by
      have h0 : Ring.inverse (1 - B t) = 0 := norm_le_zero_iff.1 (hM t ht)
      have hu := (hunit t ht).ringInverse
      rw [h0] at hu
      exact subsingleton_of_zero_eq_one (isUnit_zero_iff.1 hu)
    have hBK : ∀ t ∈ s, ∀ m : ℕ, 1 ≤ m →
        ‖iteratedDeriv m B t‖ ≤ 0 * 0 * m.factorial * ρ⁻¹ ^ m := fun t ht m _ => by
      have := htriv ⟨t, ht⟩
      simp [Subsingleton.elim (iteratedDeriv m B t) 0]
    obtain ⟨hR, -⟩ := cauchy_inverse_eps_on hU hsU hB hρ le_rfl le_rfl le_rfl zero_le_one hunit hM
      hBK
    refine ⟨hR, fun t ht m _ => ?_⟩
    have := htriv ⟨t, ht⟩
    simp [Subsingleton.elim (iteratedDeriv m (fun t => Ring.inverse (1 - B t)) t) 0]
  · have hBK : ∀ t ∈ s, ∀ m : ℕ, 1 ≤ m →
        ‖iteratedDeriv m B t‖ ≤ M⁻¹ * (b * M) * m.factorial * ρ⁻¹ ^ m := fun t ht m hm => by
      rw [show M⁻¹ * (b * M) = b by field_simp]; exact hBm t ht m hm
    obtain ⟨hR, hbd⟩ := cauchy_inverse_eps_on hU hsU hB hρ (inv_nonneg.2 hM0) hM0
      (mul_nonneg hb hM0) hbM hunit hM hBK
    refine ⟨hR, fun t ht m hm => ?_⟩
    have h := hbd t ht m hm
    rwa [show 2 + 4 * M⁻¹ * M = 6 by field_simp; norm_num,
      show M * (b * M) = b * M ^ 2 by ring] at h

end Operators

/-! ### The fast elimination -/

section FastElim

variable {q : ℕ}

/-- The boosted fast block `[A_{ff'} + β_f δ_{ff'} |w_f⟩⟨w_f|]_{f, f' ∈ Fs}`. -/
def boostOp (A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)) (w : Fin q → L2) (β : Fin q → ℝ)
    (Fs : Finset (Fin q)) (t : ℝ) : SiteSpace q →L[ℝ] SiteSpace q :=
  blockOp (fun i k => A i k t + if i = k then β i • rankOneOp (w i) (w i) else 0) Fs

/-- The row `[A_{if}]_{f ∈ Fs}`. -/
def rowOp (A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)) (i : Fin q) (Fs : Finset (Fin q)) (t : ℝ) :
    SiteSpace q →L[ℝ] L2 :=
  ∑ f ∈ Fs, A i f t ∘L PiLp.proj 2 (fun _ : Fin q => L2) f

/-- The column `[A_{fk}]_{f ∈ Fs}`. -/
def colOp (A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)) (Fs : Finset (Fin q)) (k : Fin q) (t : ℝ) :
    L2 →L[ℝ] SiteSpace q :=
  ∑ f ∈ Fs, (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q => L2)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℝ (fun _ : Fin q => L2) f ∘L A f k t

/-- The fast elimination `A_{ik} + A_{iF} (1 - A_F - boost)⁻¹ A_{Fk}`. -/
def fastElim (A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)) (w : Fin q → L2) (β : Fin q → ℝ)
    (Fs : Finset (Fin q)) (i k : Fin q) (t : ℝ) : L2 →L[ℝ] L2 :=
  A i k t + rowOp A i Fs t ∘L Ring.inverse (1 - boostOp A w β Fs t) ∘L colOp A Fs k t

/-- The site projection `x ↦ x f`. -/
private def projL (f : Fin q) : SiteSpace q →L[ℝ] L2 := PiLp.proj 2 (fun _ : Fin q => L2) f

private theorem norm_projL_le (f : Fin q) : ‖(projL f : SiteSpace q →L[ℝ] L2)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact PiLp.norm_apply_le x f

/-- The site embedding `e_f`. -/
private def sing (f : Fin q) : L2 →L[ℝ] SiteSpace q :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q => L2)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℝ (fun _ : Fin q => L2) f

private theorem norm_sing_le (f : Fin q) : ‖(sing f : L2 →L[ℝ] SiteSpace q)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    have : sing f x = PiLp.single 2 f x := rfl
    rw [this, PiLp.norm_single]

/-- `T ↦ T ∘ proj_f`. -/
private def rightL (f : Fin q) : (L2 →L[ℝ] L2) →L[ℝ] (SiteSpace q →L[ℝ] L2) :=
  (ContinuousLinearMap.compL ℝ (SiteSpace q) L2 L2).flip (projL f)

private theorem rightL_apply (f : Fin q) (T : L2 →L[ℝ] L2) : rightL f T = T ∘L projL f := rfl

private theorem norm_rightL_le (f : Fin q) : ‖(rightL f : (L2 →L[ℝ] L2) →L[ℝ] _)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
    rw [one_mul, rightL_apply]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_projL_le f))

/-- `T ↦ e_f ∘ T`. -/
private def leftL (f : Fin q) : (L2 →L[ℝ] L2) →L[ℝ] (L2 →L[ℝ] SiteSpace q) :=
  ContinuousLinearMap.compL ℝ L2 L2 (SiteSpace q) (sing f)

private theorem leftL_apply (f : Fin q) (T : L2 →L[ℝ] L2) : leftL f T = sing f ∘L T := rfl

private theorem norm_leftL_le (f : Fin q) : ‖(leftL f : (L2 →L[ℝ] L2) →L[ℝ] (L2 →L[ℝ] SiteSpace q))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
    rw [one_mul, leftL_apply]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_sing_le f))

/-- `T ↦ e_i ∘ T ∘ proj_k`. -/
private def blkL (i k : Fin q) : (L2 →L[ℝ] L2) →L[ℝ] (SiteSpace q →L[ℝ] SiteSpace q) :=
  ContinuousLinearMap.compL ℝ (SiteSpace q) L2 (SiteSpace q) (sing i) ∘L rightL k

private theorem blkL_apply (i k : Fin q) (T : L2 →L[ℝ] L2) :
    blkL i k T = sing i ∘L (T ∘L projL k) := rfl

private theorem norm_blkL_le (i k : Fin q) :
    ‖(blkL i k : (L2 →L[ℝ] L2) →L[ℝ] (SiteSpace q →L[ℝ] SiteSpace q))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
    rw [one_mul, blkL_apply]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_sing_le i)).trans ?_
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_projL_le k))

private theorem rowOp_eq (A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)) (i : Fin q)
    (Fs : Finset (Fin q)) : rowOp A i Fs = fun t => ∑ f ∈ Fs, rightL f (A i f t) := rfl

private theorem colOp_eq (A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)) (Fs : Finset (Fin q))
    (k : Fin q) : colOp A Fs k = fun t => ∑ f ∈ Fs, leftL f (A f k t) := by
  funext t
  exact Finset.sum_congr rfl fun f _ => ContinuousLinearMap.ext fun x => rfl

private theorem boostOp_eq (A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)) (w : Fin q → L2)
    (β : Fin q → ℝ) (Fs : Finset (Fin q)) :
    boostOp A w β Fs = fun t => ∑ i ∈ Fs, ∑ k ∈ Fs,
      blkL i k (A i k t + if i = k then β i • rankOneOp (w i) (w i) else 0) := by
  funext t
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    ContinuousLinearMap.ext fun x => rfl

set_option maxHeartbeats 1000000 in
/-- **(3) Cauchy bounds for the fast elimination.** With mixed legs `‖A_{iF}‖, ‖A_{Fk}‖ ≤ a`,
derivatives `≤ b m! ρ⁻ᵐ`, `‖(1 - boost)⁻¹‖ ≤ M` and `|Fs|² b M ≤ 1`: the correction
`fastElim - A` has norm `≤ |Fs|² a² M` and derivatives
`≤ 4 |Fs|⁴ (a b M + a² b M² + b² M) m! (ρ/24)⁻ᵐ`. -/
theorem fastElim_strip {A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)} {w : Fin q → L2}
    {β : Fin q → ℝ} {Fs G : Finset (Fin q)} {U s : Set ℝ} (hU : IsOpen U) (hsU : s ⊆ U)
    {a b M ρ : ℝ} (hρ : 0 < ρ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hM0 : 0 ≤ M)
    (hA : ∀ x ∈ Fs ∪ G, ∀ y ∈ Fs ∪ G, ContDiffOn ℝ (⊤ : ℕ∞) (A x y) U)
    (hrow : ∀ t ∈ s, ∀ i ∈ G, ∀ f ∈ Fs, ‖A i f t‖ ≤ a)
    (hcol : ∀ t ∈ s, ∀ f ∈ Fs, ∀ k ∈ G, ‖A f k t‖ ≤ a)
    (hder : ∀ t ∈ s, ∀ x ∈ Fs ∪ G, ∀ y ∈ Fs ∪ G, ∀ m : ℕ, 1 ≤ m →
      ‖iteratedDeriv m (A x y) t‖ ≤ b * m.factorial * ρ⁻¹ ^ m)
    (hunit : ∀ t ∈ s, IsUnit (1 - boostOp A w β Fs t))
    (hM : ∀ t ∈ s, ‖Ring.inverse (1 - boostOp A w β Fs t)‖ ≤ M)
    (hsmall : (Fs.card : ℝ) ^ 2 * b * M ≤ 1) :
    ∃ U' : Set ℝ, IsOpen U' ∧ s ⊆ U' ∧ U' ⊆ U ∧
      (∀ i ∈ G, ∀ k ∈ G, ContDiffOn ℝ (⊤ : ℕ∞) (fastElim A w β Fs i k) U') ∧
      (∀ t ∈ s, ∀ i ∈ G, ∀ k ∈ G, ‖fastElim A w β Fs i k t - A i k t‖ ≤
        (Fs.card : ℝ) ^ 2 * a ^ 2 * M) ∧
      ∀ t ∈ s, ∀ i ∈ G, ∀ k ∈ G, ∀ m : ℕ, 1 ≤ m →
        ‖iteratedDeriv m (fun t => fastElim A w β Fs i k t - A i k t) t‖ ≤
          4 * (Fs.card : ℝ) ^ 4 * (a * b * M + a ^ 2 * b * M ^ 2 + b ^ 2 * M) *
            m.factorial * (ρ / 24)⁻¹ ^ m := by
  set N : ℝ := (Fs.card : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hF : ∀ f ∈ Fs, f ∈ Fs ∪ G := fun f hf => Finset.mem_union_left G hf
  have hG : ∀ i ∈ G, i ∈ Fs ∪ G := fun i hi => Finset.mem_union_right Fs hi
  set c : ℕ → ℝ := fun m => b * m.factorial * ρ⁻¹ ^ m with hc
  have hc0 : ∀ m, 0 ≤ c m := fun m => by simp only [hc]; positivity
  have hAd : ∀ x ∈ Fs ∪ G, ∀ y ∈ Fs ∪ G, DBound (A x y) U s c :=
    fun x hx y hy => ⟨hA x hx y hy, fun t ht m hm => hder t ht x hx y hy m hm⟩
  -- the boosted block
  have hBd : DBound (boostOp A w β Fs) U s fun m => N ^ 2 * c m := by
    rw [boostOp_eq]
    have h := DBound.sum Fs (fun i hi => DBound.sum Fs (fun k hk =>
      (((hAd i (hF i hi) k (hF k hk)).add (DBound.const (if i = k then β i • rankOneOp (w i) (w i) else 0) U s) hU hsU).clm
        hU hsU (blkL i k)
        zero_le_one (norm_blkL_le i k))) hU hsU) hU hsU
    refine h.mono fun m _ => le_of_eq ?_
    simp [Finset.sum_const, hN, sq, mul_assoc]
  obtain ⟨⟨U₁, hU₁o, hsU₁, hU₁U, hRs⟩, hRd⟩ := cauchy_inverse_small hU hsU hBd.smooth hρ
    (by positivity : 0 ≤ N ^ 2 * b) hM0 (by rw [hN]; linarith) hunit hM
    (fun t ht m hm => by simpa [hc, mul_assoc] using hBd.bound t ht m hm)
  refine ⟨U₁, hU₁o, hsU₁, hU₁U, ?_⟩
  -- rows and columns
  have hrowd : ∀ i ∈ G, DBound (rowOp A i Fs) U s fun m => N * c m := fun i hi => by
    rw [rowOp_eq]
    have h := DBound.sum Fs (fun f hf => (hAd i (hG i hi) f (hF f hf)).clm hU hsU (rightL f)
      zero_le_one (norm_rightL_le f)) hU hsU
    exact h.mono fun m _ => le_of_eq (by simp [Finset.sum_const, hN])
  have hcold : ∀ k ∈ G, DBound (colOp A Fs k) U s fun m => N * c m := fun k hk => by
    rw [colOp_eq]
    have h := DBound.sum Fs (fun f hf => (hAd f (hF f hf) k (hG k hk)).clm hU hsU (leftL f)
      zero_le_one (norm_leftL_le f)) hU hsU
    exact h.mono fun m _ => le_of_eq (by simp [Finset.sum_const, hN])
  have hrown : ∀ t ∈ s, ∀ i ∈ G, ‖rowOp A i Fs t‖ ≤ N * a := fun t ht i hi => by
    rw [rowOp_eq]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ f ∈ Fs, ‖rightL f (A i f t)‖ ≤ ∑ _f ∈ Fs, a := Finset.sum_le_sum fun f hf =>
          ((rightL f).le_opNorm _).trans
            (by nlinarith [norm_rightL_le f, hrow t ht i hi f hf, norm_nonneg (A i f t),
              norm_nonneg (rightL f : (L2 →L[ℝ] L2) →L[ℝ] (SiteSpace q →L[ℝ] L2))])
      _ = N * a := by simp [Finset.sum_const, hN]
  have hcoln : ∀ t ∈ s, ∀ k ∈ G, ‖colOp A Fs k t‖ ≤ N * a := fun t ht k hk => by
    rw [colOp_eq]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ f ∈ Fs, ‖leftL f (A f k t)‖ ≤ ∑ _f ∈ Fs, a := Finset.sum_le_sum fun f hf =>
          ((leftL f).le_opNorm _).trans
            (by nlinarith [norm_leftL_le f, hcol t ht f hf k hk, norm_nonneg (A f k t),
              norm_nonneg (leftL f : (L2 →L[ℝ] L2) →L[ℝ] (L2 →L[ℝ] SiteSpace q))])
      _ = N * a := by simp [Finset.sum_const, hN]
  -- the two compositions
  have hX : ∀ k ∈ G, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun t => Ring.inverse (1 - boostOp A w β Fs t) ∘L colOp A Fs k t) U₁ ∧
      ∀ t ∈ s, ∀ m : ℕ, 1 ≤ m → ‖iteratedDeriv m
        (fun t => Ring.inverse (1 - boostOp A w β Fs t) ∘L colOp A Fs k t) t‖ ≤
        (M * (N * b) + N ^ 2 * b * M ^ 2 * (N * a) + N ^ 2 * b * M ^ 2 * (N * b)) *
          m.factorial * (ρ / 6 / 2)⁻¹ ^ m := fun k hk =>
    split_comp hU₁o hsU₁ hRs ((hcold k hk).smooth.mono hU₁U) (by positivity) hM0
      (by positivity) (by positivity) (by positivity) hM
      (fun t ht m hm => (hRd t ht m hm).trans_eq (by ring)) (fun t ht => hcoln t ht k hk)
      (fun t ht m hm => ((hcold k hk).bound t ht m hm).trans (by
        simp only [hc]
        have := inv_pow_le_div hρ (by norm_num : (1 : ℝ) ≤ 6) m
        have : 0 ≤ N * b * m.factorial := by positivity
        nlinarith))
  have hXn : ∀ t ∈ s, ∀ k ∈ G,
      ‖Ring.inverse (1 - boostOp A w β Fs t) ∘L colOp A Fs k t‖ ≤ M * (N * a) := fun t ht k hk =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hM t ht) (hcoln t ht k hk) (norm_nonneg _) hM0)
  have hY : ∀ i ∈ G, ∀ k ∈ G, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun t => rowOp A i Fs t ∘L Ring.inverse (1 - boostOp A w β Fs t) ∘L colOp A Fs k t) U₁ ∧
      ∀ t ∈ s, ∀ m : ℕ, 1 ≤ m → ‖iteratedDeriv m
        (fun t => rowOp A i Fs t ∘L Ring.inverse (1 - boostOp A w β Fs t) ∘L colOp A Fs k t) t‖ ≤
        (N * a * (M * (N * b) + N ^ 2 * b * M ^ 2 * (N * a) + N ^ 2 * b * M ^ 2 * (N * b)) +
          N * b * (M * (N * a)) +
          N * b * (M * (N * b) + N ^ 2 * b * M ^ 2 * (N * a) + N ^ 2 * b * M ^ 2 * (N * b))) *
          m.factorial * (ρ / 6 / 2 / 2)⁻¹ ^ m := fun i hi k hk =>
    split_comp hU₁o hsU₁ ((hrowd i hi).smooth.mono hU₁U) (hX k hk).1 (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity)
      (fun t ht => hrown t ht i hi)
      (fun t ht m hm => ((hrowd i hi).bound t ht m hm).trans (by
        simp only [hc]
        have h12 : ρ / 6 / 2 = ρ / 12 := by ring
        rw [h12]
        have := inv_pow_le_div hρ (by norm_num : (1 : ℝ) ≤ 12) m
        have : 0 ≤ N * b * m.factorial := by positivity
        nlinarith))
      (fun t ht => hXn t ht k hk) (hX k hk).2
  have hdiff : ∀ i k, (fun t => fastElim A w β Fs i k t - A i k t) =
      fun t => rowOp A i Fs t ∘L Ring.inverse (1 - boostOp A w β Fs t) ∘L colOp A Fs k t :=
    fun i k => funext fun t => add_sub_cancel_left _ _
  refine ⟨fun i hi k hk => ((hA i (hG i hi) k (hG k hk)).mono hU₁U).add (hY i hi k hk).1,
    fun t ht i hi k hk => ?_, fun t ht i hi k hk m hm => ?_⟩
  · rw [show fastElim A w β Fs i k t - A i k t =
        rowOp A i Fs t ∘L Ring.inverse (1 - boostOp A w β Fs t) ∘L colOp A Fs k t from
      add_sub_cancel_left _ _]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖rowOp A i Fs t‖ * ‖Ring.inverse (1 - boostOp A w β Fs t) ∘L colOp A Fs k t‖
        ≤ (N * a) * (M * (N * a)) :=
          mul_le_mul (hrown t ht i hi) (hXn t ht k hk) (norm_nonneg _) (by positivity)
      _ = N ^ 2 * a ^ 2 * M := by ring
  · rw [hdiff]
    refine ((hY i hi k hk).2 t ht m hm).trans ?_
    rw [show ρ / 6 / 2 / 2 = ρ / 24 by ring]
    have hP : 0 ≤ (m.factorial : ℝ) * (ρ / 24)⁻¹ ^ m := by positivity
    have hx : N ^ 2 * b * M ≤ 1 := by rw [hN]; exact hsmall
    have hN24 : N ^ 2 ≤ N ^ 4 := by
      rcases Nat.eq_zero_or_pos Fs.card with h0 | h1
      · simp [hN, h0]
      · have : (1 : ℝ) ≤ N := by rw [hN]; exact_mod_cast h1
        exact pow_le_pow_right₀ this (by norm_num)
    set P := N ^ 2 * (a * b * M)
    set Q := N ^ 2 * (b ^ 2 * M)
    have hP0 : 0 ≤ P := by positivity
    have hQ0 : 0 ≤ Q := by positivity
    have hPx : P * (N ^ 2 * b * M) ≤ P := mul_le_of_le_one_right hP0 hx
    have hQx : Q * (N ^ 2 * b * M) ≤ Q := mul_le_of_le_one_right hQ0 hx
    have hD : N * a * (M * (N * b) + N ^ 2 * b * M ^ 2 * (N * a) + N ^ 2 * b * M ^ 2 * (N * b)) +
          N * b * (M * (N * a)) +
          N * b * (M * (N * b) + N ^ 2 * b * M ^ 2 * (N * a) + N ^ 2 * b * M ^ 2 * (N * b)) =
        2 * P + N ^ 4 * (a ^ 2 * b * M ^ 2) + 2 * (P * (N ^ 2 * b * M)) + Q +
          Q * (N ^ 2 * b * M) := by simp only [P, Q]; ring
    have h1 : P ≤ N ^ 4 * (a * b * M) := by
      simp only [P]; exact mul_le_mul_of_nonneg_right hN24 (by positivity)
    have h2 : Q ≤ N ^ 4 * (b ^ 2 * M) := by
      simp only [Q]; exact mul_le_mul_of_nonneg_right hN24 (by positivity)
    have h3 : 0 ≤ N ^ 4 * (a ^ 2 * b * M ^ 2) := by positivity
    have hDle : N * a * (M * (N * b) + N ^ 2 * b * M ^ 2 * (N * a) + N ^ 2 * b * M ^ 2 * (N * b)) +
          N * b * (M * (N * a)) +
          N * b * (M * (N * b) + N ^ 2 * b * M ^ 2 * (N * a) + N ^ 2 * b * M ^ 2 * (N * b)) ≤
        4 * N ^ 4 * (a * b * M + a ^ 2 * b * M ^ 2 + b ^ 2 * M) := by
      rw [hD]; nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDle (by positivity))
      (by positivity)

end FastElim

end LTFixedRank
