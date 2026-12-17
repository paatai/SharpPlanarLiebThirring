import LTSmallExp.Comparison.Fields.Affine.RoughPart

/-!
# (A1): summation over the sites

The bound `site_rem_le` is summed over all sites. Within a group the disks are disjoint, so the
integrals over the enlarged disks add up (`sum_sites_le`). Over the groups the scales
`R_n 2^{-i} = (e^{-h} 2^{-i}) e^{-nh}` are lacunary, and the square function estimate
`sum_sq_conv_le` applies to the mean-zero kernels `Θ_a`, `Δ = φ'_{1/2} - φ'` and `∂_a φ'`.
Finally the mollification scale `R 2^{-N}` is sent to `0`.
-/

open MeasureTheory Metric Set Function
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison.AffineApprox

/-! ### The derivatives of the bump have mean zero -/

theorem bump_neg (y : Plane) : bump (-y) = bump y := by
  simp only [bump, bump0, norm_neg]

theorem dbump_neg (a : Fin 2) (y : Plane) : dbump a (-y) = -dbump a y := by
  have hd : ∀ z, DifferentiableAt ℝ bump z := fun z => bump_mem.1.differentiable (by simp) z
  have h1 : HasFDerivAt (fun z => bump (-z))
      ((fderiv ℝ bump (-y)).comp (-ContinuousLinearMap.id ℝ Plane)) y :=
    (hd (-y)).hasFDerivAt.comp y (hasFDerivAt_id y).neg
  have he : (fun z => bump (-z)) = bump := funext bump_neg
  rw [he] at h1
  simp only [dbump]
  rw [h1.fderiv]
  simp

theorem integral_dbump (a : Fin 2) : ∫ y, dbump a y = 0 := by
  have h : ∫ y, dbump a y = -∫ y, dbump a y := by
    calc ∫ y, dbump a y = ∫ y, dbump a (-y) := (integral_neg_eq_self _ _).symm
      _ = ∫ y, -dbump a y := by simp_rw [dbump_neg]
      _ = -∫ y, dbump a y := integral_neg _
  linarith

/-! ### Square function bounds along lacunary scales -/

/-- The square function bound for the kernel `k` along the scales `c e^{-nh}`, `n ∈ ℤ`. -/
def SquareBound (h C : ℝ) (k : Plane → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ S : Finset ℤ, ∀ G ∈ testFunctions,
    ∑ n ∈ S, ∫ y, conv (dil (c * Real.exp (-((n : ℝ) * h))) k) G y ^ 2 ≤ C * ∫ y, G y ^ 2

theorem SquareBound.mono {h C C' : ℝ} {k : Plane → ℝ} (hk : SquareBound h C k) (hCC : C ≤ C') :
    SquareBound h C' k := fun c hc S G hG =>
  (hk c hc S G hG).trans (mul_le_mul_of_nonneg_right hCC (integral_nonneg fun _ => sq_nonneg _))

theorem squareBound_of_mean_zero {k : Plane → ℝ} (hk : k ∈ testFunctions) (hk0 : ∫ y, k y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, Real.log 2 ≤ h → SquareBound h C k := by
  obtain ⟨C, hC0, hC⟩ := sum_sq_conv_le hk hk0
  exact ⟨C, hC0, fun h hh c hc S G hG => hC c hc h hh S G hG⟩

theorem groupRad_eq (h : ℝ) (n : ℤ) :
    groupRad h n = Real.exp (-h) * Real.exp (-((n : ℝ) * h)) := by
  rw [groupRad, ← Real.exp_add]; congr 1; ring

theorem groupRad_div_pow (h : ℝ) (n : ℤ) (i : ℕ) :
    groupRad h n / 2 ^ i = Real.exp (-h) / 2 ^ i * Real.exp (-((n : ℝ) * h)) := by
  rw [groupRad_eq]; ring

/-! ### Summation over the sites of one group -/

open scoped Classical in
/-- Summation by groups: the integrals of a nonnegative group-dependent function over the
enlarged disks `B(x_j, c R_j)` add up to at most `(c+1)²` times the sum over the groups of the
total integrals, because the disks `B(x_j, R_j)` of a group are disjoint. -/
theorem sum_sites_le {ι : Type*} [Fintype ι] (h : ℝ) (x : ι → Plane) (m : ι → ℤ)
    (hsep : GroupSeparated h x m) {c : ℝ} (hc : 0 ≤ c) (G : ℤ → Plane → ℝ)
    (hG0 : ∀ n y, 0 ≤ G n y) (hG : ∀ n, Integrable (G n)) :
    ∑ j, ∫ y in ball (x j) (c * groupRad h (m j)), G (m j) y ≤
      (c + 1) ^ 2 * ∑ n ∈ Finset.univ.image m, ∫ y, G n y := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := m) (t := Finset.univ.image m)
    (fun j _ => Finset.mem_image_of_mem m (Finset.mem_univ j)), Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  have e : ∑ j ∈ Finset.univ.filter (fun j => m j = n),
      ∫ y in ball (x j) (c * groupRad h (m j)), G (m j) y =
      ∑ j ∈ Finset.univ.filter (fun j => m j = n), ∫ y in ball (x j) (c * groupRad h n), G n y :=
    Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
  rw [e]
  refine sum_setIntegral_ball_le _ (groupRad_pos h n) hc ?_ (hG0 n) (hG n)
  intro i hi j hj hij
  have hi' := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
  have hj' := (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
  have := hsep i j hij (hi'.trans hj'.symm)
  rw [hi', hj'] at this
  exact this

/-! ### `L²` bounds for the rough parts -/

theorem integral_sq_add_le {A B : Plane → ℝ} (hA : A ∈ testFunctions) (hB : B ∈ testFunctions) :
    ∫ y, (A y + B y) ^ 2 ≤ 2 * (∫ y, A y ^ 2) + 2 * ∫ y, B y ^ 2 := by
  have iA := integrable_of_mem_testFunctions (sq_mem_testFunctions hA)
  have iB := integrable_of_mem_testFunctions (sq_mem_testFunctions hB)
  have iAB : Integrable fun y => (A y + B y) ^ 2 :=
    integrable_of_mem_testFunctions (sq_mem_testFunctions (F := fun y => A y + B y)
      ⟨hA.1.add hB.1, hA.2.add hB.2⟩)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (iA.const_mul 2) (iB.const_mul 2)]
  refine integral_mono iAB ((iA.const_mul 2).add (iB.const_mul 2)) fun y => ?_
  show (A y + B y) ^ 2 ≤ 2 * A y ^ 2 + 2 * B y ^ 2
  nlinarith [sq_nonneg (A y - B y)]

theorem integral_sq_two_conv_le {s : ℝ} (hs : 0 < s) {V : Plane → ℝ} (hV : V ∈ testFunctions) :
    ∫ y, (conv (dil (s / 2) bump) V y + conv (dil s bump) V y) ^ 2 ≤ 4 * ∫ y, V y ^ 2 := by
  have hb2 := dil_mem (by positivity : 0 < s / 2) bump_mem
  have hb1 := dil_mem hs bump_mem
  have h1 := integral_sq_add_le (conv_mem hb2 hV) (conv_mem hb1 hV)
  have h2 := integral_sq_conv_le hb2 (dil_nonneg bump_nonneg) (integral_dil_bump (by positivity)) hV
  have h3 := integral_sq_conv_le hb1 (dil_nonneg bump_nonneg) (integral_dil_bump hs) hV
  linarith

theorem integral_sq_roughW_le {s : ℝ} (hs : 0 < s) {F : Fin 2 → Plane → ℝ}
    (hF : ∀ a, F a ∈ testFunctions) :
    ∫ y, roughW s F y ^ 2 ≤ 8 * ∑ a, ∫ y, conv (dil s (theta a)) (F a) y ^ 2 := by
  have h1 := integral_sq_two_conv_le hs (roughV_mem hs hF)
  have h4 := integral_sq_add_le (conv_mem (theta_dil_mem hs 0) (hF 0))
    (conv_mem (theta_dil_mem hs 1) (hF 1))
  have e : ∀ y, roughV s F y =
      conv (dil s (theta 0)) (F 0) y + conv (dil s (theta 1)) (F 1) y := fun y => by
    simp [roughV, Fin.sum_univ_two]
  have e' : ∫ y, roughV s F y ^ 2 =
      ∫ y, (conv (dil s (theta 0)) (F 0) y + conv (dil s (theta 1)) (F 1) y) ^ 2 := by
    simp_rw [e]
  simp only [roughW, Fin.sum_univ_two]
  linarith

theorem integral_sq_roughE_le {s : ℝ} (hs : 0 < s) {F : Fin 2 → Plane → ℝ}
    (hF : ∀ a, F a ∈ testFunctions) (b : Fin 2) :
    ∫ y, roughE s F b y ^ 2 ≤ 4 * ∫ y, conv (dil s bumpDiff) (F b) y ^ 2 :=
  integral_sq_two_conv_le hs (conv_mem (dil_mem hs bumpDiff_mem) (hF b))

/-! ### The site quantities summed over all sites -/

/-- The level-`i` quantity of the site with disk `B(x, R)`, as in `site_rem_le`. -/
def levelZ (M L R : ℝ) (x : Plane) (F : Fin 2 → Plane → ℝ) (i : ℕ) : ℝ :=
  (1 + 72 * M ^ 2) * (∫ y in ball x ((L + 1 / 2) * R), roughW (R / 2 ^ i) F y ^ 2) +
    2 * ∑ b, ∫ y in ball x ((L + 1 / 2) * R), roughE (R / 2 ^ i) F b y ^ 2

/-- The smooth-part quantity of the site with disk `B(x, R)`, as in
`sq_smoothOp_sub_affineApprox_le`. -/
def smoothZ (L R : ℝ) (x : Plane) (F : Fin 2 → Plane → ℝ) : ℝ :=
  ∑ a, ∑ b, ∫ z in ball x ((L + 1) * R), conv (dil R (dbump a)) (F b) z ^ 2

theorem sum_levelZ_le (M : ℝ) {h L : ℝ} (hL : 1 ≤ L) {ι : Type*} [Fintype ι] (x : ι → Plane)
    (m : ι → ℤ) (hsep : GroupSeparated h x m) {F : Fin 2 → Plane → ℝ}
    (hF : ∀ b, F b ∈ testFunctions) {Cθ CΔ : ℝ} (hθ : ∀ a, SquareBound h Cθ (theta a))
    (hΔ : SquareBound h CΔ bumpDiff) (i : ℕ) :
    ∑ j, levelZ M L (groupRad h (m j)) (x j) F i ≤
      (L + 3 / 2) ^ 2 * (8 * (1 + 72 * M ^ 2) * Cθ + 8 * CΔ) * ∑ b, ∫ y, F b y ^ 2 := by
  classical
  have hc0 : 0 < Real.exp (-h) / 2 ^ i := by positivity
  have hL0 : (0 : ℝ) ≤ L + 1 / 2 := by linarith
  have hr : ∀ n : ℤ, 0 < groupRad h n / 2 ^ i := fun n => by
    have := groupRad_pos h n; positivity
  have hW : ∑ j, ∫ y in ball (x j) ((L + 1 / 2) * groupRad h (m j)),
      roughW (groupRad h (m j) / 2 ^ i) F y ^ 2 ≤
      (L + 3 / 2) ^ 2 * (8 * Cθ * ∑ b, ∫ y, F b y ^ 2) := by
    have h1 := sum_sites_le h x m hsep hL0 (fun n y => roughW (groupRad h n / 2 ^ i) F y ^ 2)
      (fun n y => sq_nonneg _)
      (fun n => integrable_of_mem_testFunctions (sq_mem_testFunctions (roughW_mem (hr n) hF)))
    have h2 : ∑ n ∈ Finset.univ.image m, ∫ y, roughW (groupRad h n / 2 ^ i) F y ^ 2 ≤
        8 * Cθ * ∑ b, ∫ y, F b y ^ 2 := by
      calc ∑ n ∈ Finset.univ.image m, ∫ y, roughW (groupRad h n / 2 ^ i) F y ^ 2
          ≤ ∑ n ∈ Finset.univ.image m,
              8 * ∑ a, ∫ y, conv (dil (groupRad h n / 2 ^ i) (theta a)) (F a) y ^ 2 :=
            Finset.sum_le_sum fun n _ => integral_sq_roughW_le (hr n) hF
        _ = 8 * ∑ a, ∑ n ∈ Finset.univ.image m, ∫ y,
              conv (dil (Real.exp (-h) / 2 ^ i * Real.exp (-((n : ℝ) * h))) (theta a)) (F a) y ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            simp only [groupRad_div_pow]
        _ ≤ 8 * ∑ a, Cθ * ∫ y, F a y ^ 2 := by
            gcongr with a; exact hθ a _ hc0 _ (F a) (hF a)
        _ = 8 * Cθ * ∑ b, ∫ y, F b y ^ 2 := by rw [← Finset.mul_sum]; ring
    calc _ ≤ (L + 1 / 2 + 1) ^ 2 * ∑ n ∈ Finset.univ.image m,
          ∫ y, roughW (groupRad h n / 2 ^ i) F y ^ 2 := h1
      _ ≤ (L + 1 / 2 + 1) ^ 2 * (8 * Cθ * ∑ b, ∫ y, F b y ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = _ := by ring
  have hE : ∀ b, ∑ j, ∫ y in ball (x j) ((L + 1 / 2) * groupRad h (m j)),
      roughE (groupRad h (m j) / 2 ^ i) F b y ^ 2 ≤
      (L + 3 / 2) ^ 2 * (4 * CΔ * ∫ y, F b y ^ 2) := by
    intro b
    have h1 := sum_sites_le h x m hsep hL0 (fun n y => roughE (groupRad h n / 2 ^ i) F b y ^ 2)
      (fun n y => sq_nonneg _)
      (fun n => integrable_of_mem_testFunctions (sq_mem_testFunctions (roughE_mem (hr n) hF b)))
    have h2 : ∑ n ∈ Finset.univ.image m, ∫ y, roughE (groupRad h n / 2 ^ i) F b y ^ 2 ≤
        4 * CΔ * ∫ y, F b y ^ 2 := by
      calc ∑ n ∈ Finset.univ.image m, ∫ y, roughE (groupRad h n / 2 ^ i) F b y ^ 2
          ≤ ∑ n ∈ Finset.univ.image m,
              4 * ∫ y, conv (dil (groupRad h n / 2 ^ i) bumpDiff) (F b) y ^ 2 :=
            Finset.sum_le_sum fun n _ => integral_sq_roughE_le (hr n) hF b
        _ = 4 * ∑ n ∈ Finset.univ.image m, ∫ y,
              conv (dil (Real.exp (-h) / 2 ^ i * Real.exp (-((n : ℝ) * h))) bumpDiff) (F b) y ^ 2 := by
            rw [← Finset.mul_sum]
            simp only [groupRad_div_pow]
        _ ≤ 4 * (CΔ * ∫ y, F b y ^ 2) := by
            gcongr; exact hΔ _ hc0 _ (F b) (hF b)
        _ = _ := by ring
    calc _ ≤ (L + 1 / 2 + 1) ^ 2 * ∑ n ∈ Finset.univ.image m,
          ∫ y, roughE (groupRad h n / 2 ^ i) F b y ^ 2 := h1
      _ ≤ (L + 1 / 2 + 1) ^ 2 * (4 * CΔ * ∫ y, F b y ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = _ := by ring
  have hE' : ∑ b, ∑ j, ∫ y in ball (x j) ((L + 1 / 2) * groupRad h (m j)),
      roughE (groupRad h (m j) / 2 ^ i) F b y ^ 2 ≤
      (L + 3 / 2) ^ 2 * (4 * CΔ * ∑ b, ∫ y, F b y ^ 2) := by
    calc _ ≤ ∑ b, (L + 3 / 2) ^ 2 * (4 * CΔ * ∫ y, F b y ^ 2) :=
          Finset.sum_le_sum fun b _ => hE b
      _ = _ := by simp only [Finset.mul_sum]
  have e : ∑ j, levelZ M L (groupRad h (m j)) (x j) F i =
      (1 + 72 * M ^ 2) * (∑ j, ∫ y in ball (x j) ((L + 1 / 2) * groupRad h (m j)),
        roughW (groupRad h (m j) / 2 ^ i) F y ^ 2) +
      2 * ∑ b, ∑ j, ∫ y in ball (x j) ((L + 1 / 2) * groupRad h (m j)),
        roughE (groupRad h (m j) / 2 ^ i) F b y ^ 2 := by
    simp only [levelZ, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [e]
  have hM1 : 0 ≤ 1 + 72 * M ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hW hM1
  linarith

theorem sum_smoothZ_le {h L : ℝ} (hL : 1 ≤ L) {ι : Type*} [Fintype ι] (x : ι → Plane)
    (m : ι → ℤ) (hsep : GroupSeparated h x m) {F : Fin 2 → Plane → ℝ}
    (hF : ∀ b, F b ∈ testFunctions) {Cd : ℝ} (hd : ∀ a, SquareBound h Cd (dbump a)) :
    ∑ j, smoothZ L (groupRad h (m j)) (x j) F ≤ (L + 2) ^ 2 * (2 * Cd) * ∑ b, ∫ y, F b y ^ 2 := by
  classical
  have hL0 : (0 : ℝ) ≤ L + 1 := by linarith
  have key : ∀ a b, ∑ j, ∫ z in ball (x j) ((L + 1) * groupRad h (m j)),
      conv (dil (groupRad h (m j)) (dbump a)) (F b) z ^ 2 ≤ (L + 2) ^ 2 * (Cd * ∫ y, F b y ^ 2) := by
    intro a b
    have h1 := sum_sites_le h x m hsep hL0
      (fun n z => conv (dil (groupRad h n) (dbump a)) (F b) z ^ 2) (fun n z => sq_nonneg _)
      (fun n => integrable_of_mem_testFunctions (sq_mem_testFunctions
        (conv_mem (dil_mem (groupRad_pos h n) (dbump_mem a)) (hF b))))
    have h2 : ∑ n ∈ Finset.univ.image m, ∫ z, conv (dil (groupRad h n) (dbump a)) (F b) z ^ 2 ≤
        Cd * ∫ y, F b y ^ 2 := by
      simp only [groupRad_eq]
      exact hd a _ (Real.exp_pos _) _ (F b) (hF b)
    calc _ ≤ (L + 1 + 1) ^ 2 * ∑ n ∈ Finset.univ.image m,
          ∫ z, conv (dil (groupRad h n) (dbump a)) (F b) z ^ 2 := h1
      _ ≤ (L + 1 + 1) ^ 2 * (Cd * ∫ y, F b y ^ 2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = _ := by ring
  calc ∑ j, smoothZ L (groupRad h (m j)) (x j) F
      = ∑ a, ∑ b, ∑ j, ∫ z in ball (x j) ((L + 1) * groupRad h (m j)),
          conv (dil (groupRad h (m j)) (dbump a)) (F b) z ^ 2 := by
        simp only [smoothZ]
        exact Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => Finset.sum_comm)
    _ ≤ ∑ a : Fin 2, ∑ b, (L + 2) ^ 2 * (Cd * ∫ y, F b y ^ 2) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => key a b
    _ = _ := by simp only [Fin.sum_univ_two]; ring

/-! ### All sites at a fixed mollification scale -/

theorem sum_site_rem_le {M : ℝ} (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M) {Q : ℝ}
    (hQ : 1 ≤ Q) {f : Plane → ℝ} (hf : f ∈ testFunctions) {h L : ℝ} (hL : 1 ≤ L)
    {ι : Type*} [Fintype ι] (x : ι → Plane) (m : ι → ℤ) {F : Fin 2 → Plane → ℝ}
    (hF : ∀ b, F b ∈ testFunctions)
    (hFf : ∀ j b, ∀ y ∈ closedBall (x j) ((L + 3 / 4) * groupRad h (m j)),
      F b y = fderiv ℝ f y (ev b))
    (N : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ j, ∀ y ∈ ball (x j) (L * groupRad h (m j)),
      |f y - smoothOp (groupRad h (m j) / 2 ^ N) f y| ≤ δ) :
    ∑ j, (⨍ y in ball (x j) (L * groupRad h (m j)),
        |affineRem (groupRad h (m j)) (x j) f y| ^ (2 * Q)) ^ Q⁻¹ ≤
      (4 * Q + 1) ^ 2 * (gnA * Q ^ 2 * ∑ i ∈ Finset.range N, ((2 : ℝ) ^ (-(Q⁻¹ ^ 2))) ^ i *
          ∑ j, levelZ M L (groupRad h (m j)) (x j) F i +
        2 * Fintype.card ι * δ ^ 2 +
        2 * (L ^ 4 * bumpMass⁻¹ * ∑ j, smoothZ L (groupRad h (m j)) (x j) F)) := by
  calc _ ≤ ∑ j, (4 * Q + 1) ^ 2 * (gnA * Q ^ 2 * ∑ i ∈ Finset.range N,
          ((2 : ℝ) ^ (-(Q⁻¹ ^ 2))) ^ i * levelZ M L (groupRad h (m j)) (x j) F i +
        2 * δ ^ 2 + 2 * (L ^ 4 * bumpMass⁻¹ * smoothZ L (groupRad h (m j)) (x j) F)) :=
        Finset.sum_le_sum fun j _ =>
          site_rem_le hM hQ hf (groupRad_pos h (m j)) hL hF (hFf j) N hδ0 (hδ j)
    _ = _ := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        rw [Finset.sum_comm]
        ring

/-! ### Bookkeeping of the constants -/

theorem constants_le {g Q L K₁ Cd D : ℝ} (hg : 0 < g) (hQ1 : 1 ≤ Q) (hQg : Q ≤ 2 / g)
    (hL : 1 ≤ L) (hK₁ : 0 ≤ K₁) (hCd : 0 ≤ Cd) (hD : 0 ≤ D) :
    (4 * Q + 1) ^ 2 * (gnA * Q ^ 2 * (4 * Q ^ 2 * ((L + 3 / 2) ^ 2 * K₁ * D)) +
        2 * (L ^ 4 * bumpMass⁻¹ * ((L + 2) ^ 2 * (2 * Cd) * D))) ≤
      1600 * (25 * gnA * K₁ + 36 * bumpMass⁻¹ * Cd) * g ^ (-6 : ℝ) * L ^ 6 * D := by
  have hG : 0 ≤ gnA := zero_le_one.trans one_le_gnA
  have hb : 0 ≤ bumpMass⁻¹ := inv_nonneg.2 bumpMass_pos.le
  have hQ0 : 0 ≤ Q := by linarith
  have hL0 : 0 ≤ L := by linarith
  have h1 : (4 * Q + 1) ^ 2 ≤ 25 * Q ^ 2 := by nlinarith
  have h2 : (L + 3 / 2) ^ 2 ≤ 25 / 4 * L ^ 6 := by
    have : L ^ 2 ≤ L ^ 6 := pow_le_pow_right₀ hL (by norm_num)
    nlinarith
  have h3 : L ^ 4 * (L + 2) ^ 2 ≤ 9 * L ^ 6 := by
    have : (L + 2) ^ 2 ≤ 9 * L ^ 2 := by nlinarith
    calc L ^ 4 * (L + 2) ^ 2 ≤ L ^ 4 * (9 * L ^ 2) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 9 * L ^ 6 := by ring
  have hQ4 : 1 ≤ Q ^ 4 := one_le_pow₀ hQ1
  have hQ6 : Q ^ 6 ≤ 64 * g ^ (-6 : ℝ) := by
    have hQg' : Q * g ≤ 2 := by rwa [le_div_iff₀ hg] at hQg
    rw [Real.rpow_neg hg.le, show ((6 : ℝ)) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      le_mul_inv_iff₀ (by positivity)]
    calc Q ^ 6 * g ^ 6 = (Q * g) ^ 6 := by ring
      _ ≤ 2 ^ 6 := pow_le_pow_left₀ (by positivity) hQg' 6
      _ = 64 := by norm_num
  have hbr : gnA * Q ^ 2 * (4 * Q ^ 2 * ((L + 3 / 2) ^ 2 * K₁ * D)) +
        2 * (L ^ 4 * bumpMass⁻¹ * ((L + 2) ^ 2 * (2 * Cd) * D)) ≤
      Q ^ 4 * L ^ 6 * (25 * gnA * K₁ + 36 * bumpMass⁻¹ * Cd) * D := by
    have i1 : 4 * gnA * Q ^ 4 * K₁ * D * (L + 3 / 2) ^ 2 ≤
        4 * gnA * Q ^ 4 * K₁ * D * (25 / 4 * L ^ 6) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have i2 : 4 * bumpMass⁻¹ * Cd * D * (L ^ 4 * (L + 2) ^ 2) ≤
        4 * bumpMass⁻¹ * Cd * D * (9 * L ^ 6) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have i3 : 36 * bumpMass⁻¹ * Cd * D * L ^ 6 ≤ 36 * bumpMass⁻¹ * Cd * D * L ^ 6 * Q ^ 4 :=
      le_mul_of_one_le_right (by positivity) hQ4
    linarith
  have hbr0 : 0 ≤ gnA * Q ^ 2 * (4 * Q ^ 2 * ((L + 3 / 2) ^ 2 * K₁ * D)) +
      2 * (L ^ 4 * bumpMass⁻¹ * ((L + 2) ^ 2 * (2 * Cd) * D)) := by positivity
  have hK : 0 ≤ 25 * gnA * K₁ + 36 * bumpMass⁻¹ * Cd := by positivity
  calc _ ≤ 25 * Q ^ 2 * (Q ^ 4 * L ^ 6 * (25 * gnA * K₁ + 36 * bumpMass⁻¹ * Cd) * D) :=
        mul_le_mul h1 hbr hbr0 (by positivity)
    _ = 25 * Q ^ 6 * (L ^ 6 * (25 * gnA * K₁ + 36 * bumpMass⁻¹ * Cd) * D) := by ring
    _ ≤ 25 * (64 * g ^ (-6 : ℝ)) * (L ^ 6 * (25 * gnA * K₁ + 36 * bumpMass⁻¹ * Cd) * D) := by
        gcongr
    _ = _ := by ring

/-! ### (A1) -/

set_option maxHeartbeats 1000000 in
/-- **(A1)**, proved modulo the square function estimate `sum_sq_conv_le`. -/
theorem sum_affineRem_le : ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ, 0 < g → g ≤ 1 → ∀ h : ℝ, Real.log 2 ≤ h →
    ∀ L : ℝ, 1 ≤ L → ∀ {ι : Type} [Fintype ι] (x : ι → Plane) (m : ι → ℤ),
    GroupSeparated h x m → ∀ f ∈ testFunctions,
    ∑ j, (⨍ y in ball (x j) (L * groupRad h (m j)),
        |affineRem (groupRad h (m j)) (x j) f y| ^ (2 * LTFixedRank.Exps.Q g)) ^
          (LTFixedRank.Exps.Q g)⁻¹
      ≤ C * g ^ (-C) * L ^ C * ∫ y in siteRegion h L x m, ‖fderiv ℝ f y‖ ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := exists_deriv_smoothTransition_le
  choose Cθ hCθ0 hCθ using fun a => squareBound_of_mean_zero (theta_mem a) (integral_theta a)
  obtain ⟨CΔ, hCΔ0, hCΔ⟩ := squareBound_of_mean_zero bumpDiff_mem integral_bumpDiff
  choose Cd hCd0 hCd using fun a => squareBound_of_mean_zero (dbump_mem a) (integral_dbump a)
  have hCθ' : 0 ≤ ∑ a, Cθ a := Finset.sum_nonneg fun a _ => hCθ0 a
  have hCd' : 0 ≤ ∑ a, Cd a := Finset.sum_nonneg fun a _ => hCd0 a
  set K₁ := 8 * (1 + 72 * M ^ 2) * (∑ a, Cθ a) + 8 * CΔ with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set K₂ := 25 * gnA * K₁ + 36 * bumpMass⁻¹ * (∑ a, Cd a) with hK₂
  set C := max 6 (1600 * K₂) with hC
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro g hg hg1 h hh L hL ι _ x m hsep f hf
  set Q := LTFixedRank.Exps.Q g with hQdef
  have hQ1 : 1 ≤ Q := by
    rw [hQdef, LTFixedRank.Exps.Q, le_div_iff₀ hg]; linarith
  have hQg : Q ≤ 2 / g := by
    rw [hQdef, LTFixedRank.Exps.Q]; exact div_le_div_of_nonneg_right (by linarith) hg.le
  have hG : 0 ≤ gnA := zero_le_one.trans one_le_gnA
  obtain ⟨χ, hχ, hχ0, hχ1, hχΩ, hχB⟩ := exists_region_cutoff h L (by linarith) x m
  set F : Fin 2 → Plane → ℝ := cutGrad χ f with hFdef
  have hF : ∀ b, F b ∈ testFunctions := cutGrad_mem hχ hf
  have hFf : ∀ j b, ∀ y ∈ closedBall (x j) ((L + 3 / 4) * groupRad h (m j)),
      F b y = fderiv ℝ f y (ev b) := by
    intro j b y hy
    simp only [hFdef, cutGrad, hχB j y hy, one_mul]
  have hΩ : MeasurableSet (siteRegion h L x m) :=
    (isOpen_iUnion fun j => isOpen_ball).measurableSet
  set D := ∫ y in siteRegion h L x m, ‖fderiv ℝ f y‖ ^ 2 with hD
  have hD0 : 0 ≤ D := setIntegral_nonneg hΩ fun y _ => sq_nonneg _
  have hDF : ∑ b, ∫ y, F b y ^ 2 ≤ D := sum_integral_sq_cutGrad_le hΩ hχ hχ0 hχ1 hχΩ hf
  have hθ : ∀ a, SquareBound h (∑ a, Cθ a) (theta a) := fun a =>
    (hCθ a h hh).mono (Finset.single_le_sum (fun a _ => hCθ0 a) (Finset.mem_univ a))
  have hd : ∀ a, SquareBound h (∑ a, Cd a) (dbump a) := fun a =>
    (hCd a h hh).mono (Finset.single_le_sum (fun a _ => hCd0 a) (Finset.mem_univ a))
  have hZ : ∀ i, ∑ j, levelZ M L (groupRad h (m j)) (x j) F i ≤ (L + 3 / 2) ^ 2 * K₁ * D := by
    intro i
    refine (sum_levelZ_le M hL x m hsep hF hθ (hCΔ h hh) i).trans ?_
    exact mul_le_mul_of_nonneg_left hDF (by positivity)
  have hS : ∑ j, smoothZ L (groupRad h (m j)) (x j) F ≤ (L + 2) ^ 2 * (2 * ∑ a, Cd a) * D :=
    (sum_smoothZ_le hL x m hsep hF hd).trans (mul_le_mul_of_nonneg_left hDF (by positivity))
  set B := (4 * Q + 1) ^ 2 * (gnA * Q ^ 2 * (4 * Q ^ 2 * ((L + 3 / 2) ^ 2 * K₁ * D)) +
        2 * (L ^ 4 * bumpMass⁻¹ * ((L + 2) ^ 2 * (2 * ∑ a, Cd a) * D))) with hB
  have hmain : ∑ j, (⨍ y in ball (x j) (L * groupRad h (m j)),
      |affineRem (groupRad h (m j)) (x j) f y| ^ (2 * Q)) ^ Q⁻¹ ≤ B := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨δ, hδ0, hδη⟩ : ∃ δ : ℝ, 0 < δ ∧
        (4 * Q + 1) ^ 2 * (2 * Fintype.card ι * δ ^ 2) ≤ η := by
      set K := (4 * Q + 1) ^ 2 * (2 * (Fintype.card ι + 1)) with hK
      have hKpos : 0 < K := by positivity
      have hd0 : 0 < min 1 (η / K) := lt_min one_pos (div_pos hη hKpos)
      have hd1 : min 1 (η / K) ≤ 1 := min_le_left _ _
      have hd2 : min 1 (η / K) ≤ η / K := min_le_right _ _
      have hsq : min 1 (η / K) ^ 2 ≤ η / K := by nlinarith
      have hc : (Fintype.card ι : ℝ) ≤ Fintype.card ι + 1 := by linarith
      refine ⟨min 1 (η / K), hd0, ?_⟩
      calc (4 * Q + 1) ^ 2 * (2 * Fintype.card ι * min 1 (η / K) ^ 2)
          ≤ (4 * Q + 1) ^ 2 * (2 * (Fintype.card ι + 1) * (η / K)) := by gcongr
        _ = η := by rw [hK]; field_simp
    have huc := hf.2.uniformContinuous_of_continuous hf.1.continuous
    obtain ⟨ε, hε, hεf⟩ := Metric.uniformContinuous_iff.1 huc δ hδ0
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((∑ j, groupRad h (m j)) / (16 * ε))
      (one_lt_two : (1 : ℝ) < 2)
    have hδ : ∀ j, ∀ y ∈ ball (x j) (L * groupRad h (m j)),
        |f y - smoothOp (groupRad h (m j) / 2 ^ N) f y| ≤ δ := by
      intro j y _
      have hRj : groupRad h (m j) ≤ ∑ j, groupRad h (m j) :=
        Finset.single_le_sum (fun j _ => (groupRad_pos h (m j)).le) (Finset.mem_univ j)
      have hRj0 := groupRad_pos h (m j)
      refine abs_sub_smoothOp_le hf (by positivity) hδ0.le (fun y y' hyy' => ?_) y
      have hyy : dist y y' < ε := by
        refine hyy'.trans_le ?_
        rw [div_lt_iff₀ (by positivity)] at hN
        rw [div_div, div_le_iff₀ (by positivity)]
        nlinarith
      rw [← Real.dist_eq]
      exact (hεf hyy).le
    have hsum := sum_site_rem_le hM hQ1 hf hL x m hF hFf N hδ0.le hδ
    have hQ0 : 0 < Q := by linarith
    have hgeom : ∑ i ∈ Finset.range N, ((2 : ℝ) ^ (-(Q⁻¹ ^ 2))) ^ i ≤ 4 * Q ^ 2 := by
      have := sum_rpow_two_neg_le (pow_pos (inv_pos.2 hQ0) 2)
        (pow_le_one₀ (inv_nonneg.2 hQ0.le) (inv_le_one_of_one_le₀ hQ1)) N
      calc _ ≤ 4 / Q⁻¹ ^ 2 := this
        _ = 4 * Q ^ 2 := by field_simp
    have hlev : ∑ i ∈ Finset.range N, ((2 : ℝ) ^ (-(Q⁻¹ ^ 2))) ^ i *
        ∑ j, levelZ M L (groupRad h (m j)) (x j) F i ≤
        4 * Q ^ 2 * ((L + 3 / 2) ^ 2 * K₁ * D) := by
      calc _ ≤ ∑ i ∈ Finset.range N, ((2 : ℝ) ^ (-(Q⁻¹ ^ 2))) ^ i * ((L + 3 / 2) ^ 2 * K₁ * D) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hZ i) (by positivity)
        _ = (∑ i ∈ Finset.range N, ((2 : ℝ) ^ (-(Q⁻¹ ^ 2))) ^ i) *
              ((L + 3 / 2) ^ 2 * K₁ * D) := by rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hgeom (by positivity)
    have hGQ : 0 ≤ gnA * Q ^ 2 := by positivity
    have hLb : 0 ≤ L ^ 4 * bumpMass⁻¹ := by
      have := bumpMass_pos; positivity
    calc _ ≤ _ := hsum
      _ ≤ (4 * Q + 1) ^ 2 * (gnA * Q ^ 2 * (4 * Q ^ 2 * ((L + 3 / 2) ^ 2 * K₁ * D)) +
            2 * Fintype.card ι * δ ^ 2 +
            2 * (L ^ 4 * bumpMass⁻¹ * ((L + 2) ^ 2 * (2 * ∑ a, Cd a) * D))) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left hlev hGQ) le_rfl) ?_
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hLb) (by norm_num)
      _ = B + (4 * Q + 1) ^ 2 * (2 * Fintype.card ι * δ ^ 2) := by rw [hB]; ring
      _ ≤ B + η := by linarith
  have hC6 : (6 : ℝ) ≤ C := le_max_left _ _
  have hCK : 1600 * K₂ ≤ C := le_max_right _ _
  have hg6 : g ^ (-6 : ℝ) ≤ g ^ (-C) := Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith)
  have hL6 : L ^ 6 ≤ L ^ C := by
    rw [show (L ^ 6 : ℝ) = L ^ ((6 : ℕ) : ℝ) by rw [Real.rpow_natCast]]
    exact Real.rpow_le_rpow_of_exponent_le hL (by exact_mod_cast hC6)
  have hK₂0 : 0 ≤ K₂ := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hG) hK₁0)
    (mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.2 bumpMass_pos.le)) hCd')
  calc _ ≤ B := hmain
    _ ≤ 1600 * K₂ * g ^ (-6 : ℝ) * L ^ 6 * D := constants_le hg hQ1 hQg hL hK₁0 hCd' hD0
    _ ≤ C * g ^ (-C) * L ^ C * D := by gcongr

end LTSmallExp.Comparison.AffineApprox
