import LTSmallExp.Local.Applications.Hole.Claim
import LTSmallExp.Local.Applications.Hole.Dilation
import LTSmallExp.Local.Applications.Hole.Lipschitz
import LTSmallExp.Local.Applications.Templates
import LTSmallExp.Local.Separation.Incompat
import LTSmallExp.Disks.Loc
import LTSmallExp.Selection.Asymp

/-!
# (hole) for finitely many eigenvalues: the reduction to `incompat` (paper, lines 1080–1086)

`M_n(B) ≤ (1 + τ^2)(𝒫(B) - η Π(B))` for every finite `n`, every valid list and every potential
`B`, for `g` small depending on `c` and `c₀`.

Proof (`docs/blueprint/local-applications.md` §4.2–4.3). Apply the variational reduction
(`reduction_of_lt`) to `ℬ_L = 𝒫 - η Π_L` (`holeB`) over valid lists `L`, with the dilation of
lists (`validDil`): `ℬ_L - 𝒫` is `β = η (g^{-C₁} + g^{-2})`-Lipschitz (`holePi_lipschitz`),
`ℬ_L(0) = 0`, `ℬ_L ≥ 𝒫 / 2`, and `M_n ≤ C₀ 𝒫` (`moment_le_price`). If (hole) fails one obtains a
local problem `Z` with `λ ∈ (1 + τ^2, 2 C₀]`, functional `𝒞 = λ ℬ_L + ζ 𝒟(·, Z)` with
`ζ = τ^2 / 4` and error `max(λβ + ζ, 1 - λ) ≤ g^{10}`. By Lemma `loc` it has local cores with
tolerance `ν = min(ν₀, 1/4)`, `ν₀` of Lemma `incompat`. By `holePi_sub_delete_le`, together with
`𝒫(Z) - 𝒫(Z - Σ_J C_i) ≥ Σ_J 𝒫(C_i)`, `𝒫(C_i) ≥ p_i^r` and `𝒫(C_i) ≥ 3/4`, inequality (extra)
holds for every set `J` of cores (`extra_of_delete`), contradicting Lemma `incompat`.
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L1 rescale)
open LTFixedRank.Exps (p r p_pos)

/-- The functional `ℬ_L = 𝒫 - η Π_L` of the reduction (paper, line 1081). -/
def holeB (g c₀ C₁ C₂ : ℝ) (L : HoleList) (X : Plane → ℝ) : ℝ :=
  price g X - Scales.η c₀ g * holePi g c₀ C₁ C₂ L X

/-- The dilation of valid lists (the identity for `k ≤ 0`). -/
def validDil (g c k : ℝ) (L : {L : HoleList // L.Valid g c}) : {L : HoleList // L.Valid g c} :=
  if hk : 0 < k then ⟨L.1.dil k, L.2.dil hk⟩ else L

theorem validDil_of_pos {g c k : ℝ} (hk : 0 < k) (L : {L : HoleList // L.Valid g c}) :
    (validDil g c k L).1 = L.1.dil k := by
  simp only [validDil, hk, ↓reduceDIte]

/-- The scales used in the reduction. -/
theorem hole_finite_scales {C₀ C₁ cd c₀ b csep : ℝ} (hC₀ : 0 < C₀) (hcd : 0 < cd)
    (hc₀ : 0 < c₀) (hb : 0 < b) (hcsep : 0 < csep) : ∀ᶠ g in 𝓝[>] 0,
      g ≤ 1 ∧ Scales.η c₀ g * (g ^ (-C₁) + g ^ (-2 : ℝ)) ≤ 1 / 2 ∧
      4 * C₀ * (Scales.η c₀ g * (g ^ (-C₁) + g ^ (-2 : ℝ))) ≤ g ^ 10 ∧
      Scales.τ g ^ 2 / 4 ≤ g ^ 10 / 2 ∧
      Real.exp (-(3 * Scales.H₀ g)) + 2 * C₀ * Scales.η c₀ g * Real.exp (-cd / g) ≤
        9 / 16 * Scales.τ g ^ 2 ∧
      2 * Disks.coreRad b g ≤ csep := by
  set M : ℝ := min (1 / 4) (1 / (8 * C₀)) with hMdef
  have hM : 0 < M := lt_min (by norm_num) (by positivity)
  have ha : (0 : ℝ) < 39 / 1000 := by norm_num
  have hc20 : 0 < c₀ / 20 := by positivity
  have hηC := Selection.eventually_exp_neg_le (N := 10 + C₁) ha hc20 hM
  have hη2 := Selection.eventually_exp_neg_le (N := 12) ha hc20 hM
  have hτ := Selection.eventually_exp_neg_le (N := 10) (by norm_num : (0 : ℝ) < 54 / 1000)
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
  have hH := Scales.tendsto_H₀.eventually_ge_atTop (max (Real.log 4) |Real.log (8 * C₀)|)
  have hcd' := Selection.eventually_mul_rpow_neg_le (a := 54 / 1000) (a' := 1) (C := 4 / cd)
    (by norm_num)
  have hcore := Selection.eventually_exp_neg_le (N := 0) (by norm_num : (0 : ℝ) < 1) hb
    (half_pos hcsep)
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1), hηC, hη2, hτ, hH, hcd', hcore] with
    g hg01 hηC hη2 hτ hH hcd' hcore
  obtain ⟨hg, hg1⟩ := hg01
  have hgpos : ∀ s : ℝ, 0 < g ^ s := fun s => Real.rpow_pos_of_pos hg s
  have e10 : g ^ (10 : ℝ) = g ^ (10 : ℕ) := by exact_mod_cast Real.rpow_natCast g 10
  have hη : Scales.η c₀ g = Real.exp (-(c₀ / 20 * g ^ (-(39 / 1000 : ℝ)))) := by
    rw [Scales.η_eq, Scales.K]; ring_nf
  -- `η (g^{-C₁} + g^{-2}) ≤ 2 M g^{10}`
  have h1 : Scales.η c₀ g * g ^ (-C₁) ≤ M * g ^ (10 : ℕ) := by
    have e : g ^ (10 + C₁) * g ^ (-C₁) = g ^ (10 : ℝ) := by
      rw [← Real.rpow_add hg]; ring_nf
    calc Scales.η c₀ g * g ^ (-C₁) ≤ M * g ^ (10 + C₁) * g ^ (-C₁) := by
          rw [hη]; exact mul_le_mul_of_nonneg_right hηC (hgpos _).le
      _ = M * g ^ (10 : ℕ) := by rw [mul_assoc, e, e10]
  have h2 : Scales.η c₀ g * g ^ (-2 : ℝ) ≤ M * g ^ (10 : ℕ) := by
    have e : g ^ (12 : ℝ) * g ^ (-2 : ℝ) = g ^ (10 : ℝ) := by
      rw [← Real.rpow_add hg]; norm_num
    calc Scales.η c₀ g * g ^ (-2 : ℝ) ≤ M * g ^ (12 : ℝ) * g ^ (-2 : ℝ) := by
          rw [hη]; exact mul_le_mul_of_nonneg_right hη2 (hgpos _).le
      _ = M * g ^ (10 : ℕ) := by rw [mul_assoc, e, e10]
  have hβ : Scales.η c₀ g * (g ^ (-C₁) + g ^ (-2 : ℝ)) ≤ 2 * M * g ^ (10 : ℕ) := by
    rw [mul_add]; linarith
  have hg10 : g ^ (10 : ℕ) ≤ 1 := pow_le_one₀ hg.le hg1.le
  have hg10' : 0 ≤ g ^ (10 : ℕ) := by positivity
  have hM4 : M ≤ 1 / 4 := min_le_left _ _
  have hM8 : M ≤ 1 / (8 * C₀) := min_le_right _ _
  have hM8' : 8 * C₀ * M ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hM8; linarith
  -- `τ^2 = e^{-2 H₀}`
  have hτ2 : Scales.τ g ^ 2 = Real.exp (-(2 * Scales.H₀ g)) := by
    rw [Scales.τ, sq, ← Real.exp_add]; ring_nf
  have hH4 : Real.log 4 ≤ Scales.H₀ g := (le_max_left _ _).trans hH
  have hHC : |Real.log (8 * C₀)| ≤ Scales.H₀ g := (le_max_right _ _).trans hH
  refine ⟨hg1.le, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have : Scales.τ g ^ 2 ≤ 2 * g ^ (10 : ℕ) := by
      rw [hτ2, ← e10]; simpa [Scales.H₀] using hτ
    linarith
  · -- `e^{-3H₀} ≤ τ^2 / 4`
    have hA : Real.exp (-(3 * Scales.H₀ g)) ≤ 1 / 4 * Scales.τ g ^ 2 := by
      have e : Real.exp (-(3 * Scales.H₀ g)) =
          Real.exp (-Scales.H₀ g) * Real.exp (-(2 * Scales.H₀ g)) := by
        rw [← Real.exp_add]; ring_nf
      have h4 : Real.exp (-Scales.H₀ g) ≤ 1 / 4 := by
        calc Real.exp (-Scales.H₀ g) ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.2 (by linarith)
          _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      rw [e, hτ2]
      exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    -- `2 C₀ η e^{-cd/g} ≤ τ^2 / 4`
    have hη1 : Scales.η c₀ g ≤ 1 := by
      rw [hη, Real.exp_le_one_iff]
      have := hgpos (-(39 / 1000 : ℝ))
      nlinarith
    have hB : 8 * C₀ * Real.exp (-cd / g) ≤ Real.exp (-(2 * Scales.H₀ g)) := by
      have hcdg : 4 * Scales.H₀ g ≤ cd / g := by
        have e1 : g ^ (-(1 : ℝ)) = g⁻¹ := by rw [Real.rpow_neg_one]
        rw [e1] at hcd'
        have : 4 / cd * Scales.H₀ g ≤ g⁻¹ := by simpa [Scales.H₀] using hcd'
        rw [div_eq_mul_inv cd g]
        have h' := mul_le_mul_of_nonneg_left this hcd.le
        rw [← mul_assoc, mul_div_cancel₀ _ hcd.ne'] at h'
        exact h'
      have hlog : Real.log (8 * C₀) ≤ Scales.H₀ g := (le_abs_self _).trans hHC
      calc 8 * C₀ * Real.exp (-cd / g)
          = Real.exp (Real.log (8 * C₀) + -cd / g) := by
            rw [Real.exp_add, Real.exp_log (by positivity)]
        _ ≤ Real.exp (-(2 * Scales.H₀ g)) := Real.exp_le_exp.2 (by
            rw [neg_div]; linarith [(abs_nonneg (Real.log (8 * C₀))).trans hHC])
    have hC : 2 * C₀ * Scales.η c₀ g * Real.exp (-cd / g) ≤ 1 / 4 * Scales.τ g ^ 2 := by
      rw [hτ2]
      have he := (Real.exp_pos (-cd / g)).le
      have := mul_le_mul_of_nonneg_right hη1 (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * C₀) he)
      nlinarith
    have hτ0 := sq_nonneg (Scales.τ g)
    linarith
  · have e1 : g ^ (-(1 : ℝ)) = g⁻¹ := by rw [Real.rpow_neg_one]
    rw [e1, Real.rpow_zero, mul_one] at hcore
    have : Disks.coreRad b g ≤ csep / 2 := by
      rw [Disks.coreRad, neg_div, div_eq_mul_inv]; exact hcore
    linarith

/-- (extra) for every set of cores, from the deletion bound for `Π`. -/
theorem extra_of_delete {g b csep ν C₀ η lam cd : ℝ} (hg : 0 < g) {Z : Plane → ℝ}
    (hZ : IsPot g Z) {m : ℕ} {x : Fin m → Plane} (hx : Disks.LocalCores g ν b csep Z m x)
    (hν4 : ν ≤ 1 / 4) (hcore : 2 * Disks.coreRad b g ≤ csep) (Pi : (Plane → ℝ) → ℝ)
    (hη : 0 ≤ η) (hlam : 1 + Scales.τ g ^ 2 < lam) (hlamC : lam ≤ 2 * C₀)
    (hdel : ∀ J : Finset (Fin m),
      Pi Z - Pi (Z - ∑ i ∈ J, coreAt g b Z x i) ≤ J.card * Real.exp (-cd / g))
    (hE : Real.exp (-(3 * Scales.H₀ g)) + 2 * C₀ * η * Real.exp (-cd / g) ≤
      9 / 16 * Scales.τ g ^ 2)
    (J : Finset (Fin m)) :
    Extra g b (fun Y => lam * (price g Y - η * Pi Y) + Scales.τ g ^ 2 / 4 * priceDist g Y Z)
      Z x J := by
  set S : Plane → ℝ := ∑ i ∈ J, coreAt g b Z x i with hS
  have hCi : ∀ i, IsPot g (coreAt g b Z x i) := fun i => Disks.isPot_core hZ _ _
  have hSp : IsPot g S := Disks.isPot_finset_sum J fun i _ => hCi i
  have hdisj : ∀ i j, i ≠ j → 2 * Disks.coreRad b g ≤ dist (x i) (x j) := fun i j hij =>
    hcore.trans (hx.sep i j hij)
  have hSZ : ∀ y, S y ≤ Z y := fun y => by
    rw [hS, Finset.sum_apply]
    calc ∑ i ∈ J, coreAt g b Z x i y ≤ ∑ i, coreAt g b Z x i y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) fun i _ _ =>
            Disks.core_nonneg hZ.nonneg _ _ _
      _ ≤ Z y := Disks.sum_core_le hZ.nonneg hdisj y
  have hZS : IsPot g (Z - S) := hZ.sub_of_le hSp hSZ
  have hP : ∑ i ∈ J, price g (coreAt g b Z x i) ≤ price g Z - price g (Z - S) := by
    have h1 := sum_price_le_price_sum hg J hCi
    have h2 := price_add_le hg hZS hSp
    rw [sub_add_cancel] at h2
    linarith
  have hD : priceDist g (Z - S) Z = price g Z - price g (Z - S) := by
    rw [priceDist_comm]
    exact priceDist_eq_sub_of_le hg hZ.nonneg hZ.memLp hZS.nonneg hZS.memLp fun y =>
      sub_le_self _ (hSp.nonneg y)
  have hPc : ∀ i, 3 / 4 ≤ price g (coreAt g b Z x i) := fun i => by
    have := (abs_le.1 (hx.price i)).1
    change 3 / 4 ≤ price g (Disks.core Z (x i) (Disks.coreRad b g))
    linarith
  have hpole : ∀ i, poleAt g b Z x i ^ r g ≤ price g (coreAt g b Z x i) := fun i => by
    have hne : ¬ coreAt g b Z x i =ᵐ[volume] 0 := fun h => by
      have := price_eq_zero_of_ae hg h
      linarith [hPc i]
    exact pole_rpow_le_price hg ((hCi i).admissible hne)
  have hsp : ∑ i ∈ J, poleAt g b Z x i ^ r g ≤ ∑ i ∈ J, price g (coreAt g b Z x i) :=
    Finset.sum_le_sum fun i _ => hpole i
  have hs34 : 3 / 4 * (J.card : ℝ) ≤ ∑ i ∈ J, price g (coreAt g b Z x i) := by
    have := Finset.card_nsmul_le_sum J (fun i => price g (coreAt g b Z x i)) (3 / 4)
      fun i _ => hPc i
    rw [nsmul_eq_mul] at this
    linarith
  have hext : extraErr g b Z x J ≤ Real.exp (-(3 * Scales.H₀ g)) * J.card := by
    classical
    unfold extraErr
    have h1 := Finset.card_filter_le J (IsGood g b Z x)
    have h1' : ((J.filter (IsGood g b Z x)).card : ℝ) ≤ J.card := by exact_mod_cast h1
    have h2 : 0 ≤ Real.exp (-(Scales.F₀ g / 2)) *
        ((J.filter fun i => ¬ IsGood g b Z x i).card : ℝ) := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1' (Real.exp_pos (-(3 * Scales.H₀ g))).le
    linarith
  have hPi := hdel J
  rw [← hS] at hPi
  unfold Extra
  rw [← hS]
  simp only [priceDist_self, mul_zero, add_zero]
  rw [hD]
  set τ2 := Scales.τ g ^ 2 with hτ2
  have hτ0 : 0 ≤ τ2 := sq_nonneg _
  set n : ℝ := (J.card : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  set e := Real.exp (-cd / g)
  have he : 0 ≤ e := (Real.exp_pos _).le
  set sP := ∑ i ∈ J, price g (coreAt g b Z x i)
  have hsP : 0 ≤ sP := by linarith
  have k1 : (lam - τ2 / 4) * sP ≤ (lam - τ2 / 4) * (price g Z - price g (Z - S)) :=
    mul_le_mul_of_nonneg_left hP (by linarith)
  have k2 : (3 / 4 * τ2) * sP ≤ (lam - 1 - τ2 / 4) * sP :=
    mul_le_mul_of_nonneg_right (by linarith) hsP
  have k3 : (3 / 4 * τ2) * (3 / 4 * n) ≤ (3 / 4 * τ2) * sP :=
    mul_le_mul_of_nonneg_left hs34 (by positivity)
  have k4 : lam * η * (Pi Z - Pi (Z - S)) ≤ lam * η * (n * e) :=
    mul_le_mul_of_nonneg_left hPi (mul_nonneg (by linarith) hη)
  have k5 : lam * η * (n * e) ≤ 2 * C₀ * η * (n * e) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlamC hη) (mul_nonneg hn he)
  have k6 : (Real.exp (-(3 * Scales.H₀ g)) + 2 * C₀ * η * e) * n ≤ 9 / 16 * τ2 * n :=
    mul_le_mul_of_nonneg_right hE hn
  linarith

/-- (hole) for finite `n` (paper, line 1080). -/
theorem hole_finite : ∃ C₁ C₂ : ℝ, ∀ c c₀ : ℝ, 0 < c → 0 < c₀ → ∀ᶠ g in 𝓝[>] 0,
    ∀ (n : ℕ) (L : HoleList), L.Valid g c → ∀ B : Plane → ℝ, IsPot g B →
      moment (n : ℕ∞) g B ≤
        (1 + Scales.τ g ^ 2) * (price g B - Scales.η c₀ g * holePi g c₀ C₁ C₂ L B) := by
  obtain ⟨b, csep, cmax, hb, hcsep, hcmax, hloc⟩ := Disks.loc
  obtain ⟨ν₀, hν₀, hinc⟩ := incompat_of_le hb hcsep hcmax
  have hν : 0 < min ν₀ (1 / 4) := lt_min hν₀ (by norm_num)
  obtain ⟨C₁, C₂, hclaim⟩ := holePi_sub_delete_le hb hcsep hν (min_le_right _ _)
  obtain ⟨C₀, hC₀, hmom⟩ := moment_le_price
  refine ⟨C₁, C₂, fun c c₀ hc hc₀ => ?_⟩
  obtain ⟨cd, hcd, hcl⟩ := hclaim c c₀ hc hc₀
  filter_upwards [hloc _ hν, hinc, hcl, holePi_lipschitz, self_mem_nhdsWithin,
    hole_finite_scales (C₁ := C₁) hC₀ hcd hc₀ hb hcsep] with g hlocg hincg hclg hlipg hg
    hsc n L hL B hB
  obtain ⟨hg1, hβ2, hβ4, hζ, hE, hcore⟩ := hsc
  have hg : 0 < g := hg
  by_contra hfail
  push Not at hfail
  set β := Scales.η c₀ g * (g ^ (-C₁) + g ^ (-2 : ℝ)) with hβdef
  have hη := Scales.η_pos c₀ g
  have hβ0 : 0 ≤ β := by positivity
  have hlip : ∀ (L : {L : HoleList // L.Valid g c}) (Y₁ Y₂ : Plane → ℝ), IsPot g Y₁ →
      IsPot g Y₂ → |(holeB g c₀ C₁ C₂ L.1 Y₁ - price g Y₁) -
        (holeB g c₀ C₁ C₂ L.1 Y₂ - price g Y₂)| ≤ β * priceDist g Y₁ Y₂ := by
    intro L Y₁ Y₂ h₁ h₂
    have e : (holeB g c₀ C₁ C₂ L.1 Y₁ - price g Y₁) - (holeB g c₀ C₁ C₂ L.1 Y₂ - price g Y₂) =
        -(Scales.η c₀ g * (holePi g c₀ C₁ C₂ L.1 Y₁ - holePi g c₀ C₁ C₂ L.1 Y₂)) := by
      unfold holeB; ring
    rw [e, abs_neg, abs_mul, abs_of_pos hη, hβdef, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlipg c c₀ C₁ C₂ L.1 L.2 Y₁ Y₂ h₁ h₂) hη.le
  have h0 : ∀ L : {L : HoleList // L.Valid g c}, holeB g c₀ C₁ C₂ L.1 0 = 0 := fun L => by
    unfold holeB
    rw [price_eq_zero_of_ae hg (ae_eq_refl _), holePi_zero hg, mul_zero, sub_zero]
  have hcov : ∀ k : ℝ, 0 < k → ∀ (L : {L : HoleList // L.Valid g c}) (X : Plane → ℝ),
      IsPot g X → holeB g c₀ C₁ C₂ (validDil g c k L).1 (rescale k 0 X) =
        k ^ (-r g) * holeB g c₀ C₁ C₂ L.1 X := by
    intro k hk L X hX
    rw [validDil_of_pos hk]
    unfold holeB
    rw [price_rescale hk 0 hX.nonneg, holePi_dil hg hk L.2.t_pos hX]
    ring
  have hC : ∀ (L : {L : HoleList // L.Valid g c}) (X : Plane → ℝ), IsPot g X →
      moment (n : ℕ∞) g X ≤ 2 * C₀ * holeB g c₀ C₁ C₂ L.1 X := by
    intro L X hX
    have h1 := (abs_le.1 (abs_sub_price_le hg (hlip L) (h0 L) hX)).1
    have h2 := hmom g hg hg1 n X hX
    have h3 := price_nonneg (γ := g) hX.nonneg
    have h4 : β * price g X ≤ 1 / 2 * price g X := mul_le_mul_of_nonneg_right hβ2 h3
    nlinarith
  obtain ⟨lam, hlam₀, hlamC, L', Z, hZ⟩ := reduction_of_lt hg hg1 n (validDil g c)
    (fun L X => holeB g c₀ C₁ C₂ L.1 X) (div_pos (pow_pos (Scales.τ_pos g) 2) four_pos) hβ0
    (by linarith) hcov hlip h0 hC ⟨⟨L, hL⟩, B, hB, hfail⟩
  have hε : max (lam * β + Scales.τ g ^ 2 / 4) (1 - lam) ≤ g ^ 10 := by
    refine max_le ?_ ?_
    · have := mul_le_mul_of_nonneg_right hlamC hβ0
      nlinarith
    · have := sq_nonneg (Scales.τ g)
      have := pow_nonneg hg.le 10
      linarith
  obtain ⟨m, x, hx, hmax⟩ := hlocg n _ lam _ Z hZ hε
  refine hincg (min ν₀ (1 / 4)) (min_le_left _ _) n _ lam _ Z hZ hε m x hx hmax fun J _ _ => ?_
  exact extra_of_delete hg hZ.admissible.isPot hx (min_le_right _ _) hcore
    (holePi g c₀ C₁ C₂ L'.1) hη.le hlam₀ hlamC (hclg n _ lam _ Z hZ hε m x hx L'.1 L'.2) hE J

end LTSmallExp.Local
