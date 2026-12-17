import LTFixedRank.Spectral.CompactMinMax
import LTFixedRank.Matrix.EigBridge
import LTFixedRank.Matrix.SchurMultiplier

/-!
# The large-width limit: the pinching inequality (interface)

Paper, Section 6.2, first part. The limiting crossing matrices of a node of growing logarithmic
width are `C(t)_{ii} = -l_i`, `C(t)_{ik} = (t - d_{ik})₊` (`i ≠ k`), `t ∈ [0, 1]`, with an
ultrametric `d ≥ 0`. If the decreasingly ordered eigenvalues cross at `λ_j(C(x_j)) = -x_j` with
`0 ≤ x_1 ≤ ⋯ ≤ x_n`, then `Σ_j x_j ≥ Σ_i l_i` (pinching and Ky Fan sums), with equality only if
the sorted lists agree and `d_{ik} ≥ max(l_i, l_k)` for `i ≠ k`. Eigenvalues are the max–min
values `eig` (indexed from `1`) of the matrix acting on Euclidean space.
Proof owned by milestone P18.
-/

open Matrix

noncomputable section

namespace LTFixedRank

/-- The limiting large-width crossing matrix `C(t)`. -/
def pinchMatrix {n : ℕ} (l : Fin n → ℝ) (d : Fin n → Fin n → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k => if i = k then -l i else max (t - d i k) 0

/-- `j`-th largest eigenvalue (`j ≥ 1`) of a real square matrix, as a max–min value. -/
def matEig {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) : ℝ :=
  eig (Matrix.toEuclideanCLM (𝕜 := ℝ) A) j

/-- `matEig A (k + 1)` is the `k`-th largest eigenvalue `eigDesc A k` (0-indexed) of a symmetric
matrix; both vanish for `k ≥ n`. -/
theorem matEig_succ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (k : ℕ) :
    matEig A (k + 1) = eigDesc A k :=
  eig_toEuclideanCLM_succ hA k

/-- Telescoping of crossing identities:
`∑_{i ≤ m} (K i (i+1) − K i i) = K m (m+1) + ∑_{i < m} (K i (i+1) − K (i+1) (i+1))`. -/
lemma sum_crossing_telescope (K : ℕ → ℕ → ℝ) (h0 : K 0 0 = 0) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (K i (i + 1) - K i i) =
      K m (m + 1) + ∑ i ∈ Finset.range m, (K i (i + 1) - K (i + 1) (i + 1)) := by
  induction m with
  | zero => simp [h0]
  | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

namespace Pinching

/-- Telescoping of a tail sum: `∑_{k < m, a ≤ k} (G k − G (k+1)) = G a − G m` for `a ≤ m`. -/
lemma sum_range_ite_sub (G : ℕ → ℝ) (a : ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range m, (if a ≤ k then G k - G (k + 1) else 0) =
      if a ≤ m then G a - G m else 0 := by
  induction m with
  | zero => by_cases h : a = 0 <;> simp [h]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h1 : a ≤ m
    · simp [h1, show a ≤ m + 1 by omega]
    · by_cases h2 : a = m + 1
      · subst h2; simp
      · simp [h1, show ¬ a ≤ m + 1 by omega]

/-- **Ultrametric matrices.** If `d` is an ultrametric (`d ≥ 0`, `d_ii = 0`, symmetric,
`d_ik ≤ max(d_ij, d_jk)`) and `g` is nonnegative and antitone on `[0, ∞)`, then `[g(d_ik)]` is
positive semidefinite: it is a nonnegative combination of the block 0/1 matrices of the
partitions `{d ≤ s}`. -/
theorem ultra_posSemidef {n : ℕ} (d : Fin n → Fin n → ℝ) (hd0 : ∀ i k, 0 ≤ d i k)
    (hdd : ∀ i, d i i = 0) (hds : ∀ i k, d i k = d k i)
    (hult : ∀ i k p, d i p ≤ max (d i k) (d k p)) (g : ℝ → ℝ)
    (hg : ∀ a b, 0 ≤ a → a ≤ b → g b ≤ g a) (hg0 : ∀ a, 0 ≤ a → 0 ≤ g a) :
    (Matrix.of fun i k => g (d i k)).PosSemidef := by
  set S : Finset ℝ := Finset.univ.image fun p : Fin n × Fin n => d p.1 p.2
  set m := S.card
  set σ := S.orderEmbOfFin rfl
  have hσS : ∀ k, σ k ∈ S := fun k => S.orderEmbOfFin_mem rfl k
  have hσ0 : ∀ k, 0 ≤ σ k := fun k => by
    obtain ⟨p, -, hp⟩ := Finset.mem_image.1 (hσS k); rw [← hp]; exact hd0 _ _
  have hdS : ∀ i k, ∃ a, σ a = d i k := fun i k => by
    have : d i k ∈ Set.range σ := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image.2 ⟨(i, k), Finset.mem_univ _, rfl⟩
    exact this
  -- block matrices of the partitions `{d ≤ s}`
  set cls : Fin m → Fin n → Finset (Fin n) := fun k i => Finset.univ.filter fun j => d i j ≤ σ k
  have hcls : ∀ k i i', cls k i = cls k i' ↔ d i i' ≤ σ k := by
    intro k i i'
    constructor
    · intro h
      have : i' ∈ cls k i' := by simp [cls, hdd, hσ0]
      rw [← h] at this; simpa [cls] using this
    · intro h
      ext j
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj; exact (hult i' i j).trans (max_le (by rw [hds]; exact h) hj)
      · intro hj; exact (hult i i' j).trans (max_le h hj)
  set G : ℕ → ℝ := fun k => if h : k < m then g (σ ⟨k, h⟩) else 0
  set c : Fin m → ℝ := fun k => G k - G (k + 1)
  have hc : ∀ k, 0 ≤ c k := fun k => by
    simp only [c, G, dite_eq_left k.isLt]
    by_cases h : (k : ℕ) + 1 < m
    · rw [dite_eq_left h]
      exact sub_nonneg.2 (hg _ _ (hσ0 k) (σ.monotone (Fin.mk_le_mk.2 (Nat.le_succ _))))
    · rw [dite_eq_right h, sub_zero]; exact hg0 _ (hσ0 k)
  have hM : (Matrix.of fun i k => g (d i k)) = ∑ k, c k • blockCorr (cls k) := by
    ext i i'
    obtain ⟨a, ha⟩ := hdS i i'
    rw [Matrix.of_apply, Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, blockCorr, Matrix.of_apply, hcls, ← ha,
      σ.le_iff_le, mul_ite, mul_one, mul_zero]
    have h1 : g (σ a) = G a := by
      simp only [G]; rw [dite_eq_left (show (a : ℕ) < m from a.isLt)]
    have h2 : ∑ k : Fin m, (if a ≤ k then c k else 0) =
        ∑ k ∈ Finset.range m, (if a.1 ≤ k then G k - G (k + 1) else 0) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => if a.1 ≤ k then G k - G (k + 1) else 0) m]
      exact Finset.sum_congr rfl fun k _ => by simp only [c, Fin.le_def]
    have hGm : G m = 0 := by simp [G]
    rw [h1, h2, sum_range_ite_sub, ite_eq_left (show (a : ℕ) ≤ m from a.isLt.le), hGm, sub_zero]
  rw [hM]
  exact Finset.sum_induction _ (fun M : Matrix (Fin n) (Fin n) ℝ => M.PosSemidef)
    (fun _ _ h1 h2 => h1.add h2) PosSemidef.zero
    (fun k _ => (blockCorr_posSemidef (cls k)).smul (hc k))

variable {n : ℕ} {l : Fin n → ℝ} {d : Fin n → Fin n → ℝ}

lemma pinchMatrix_isHermitian (hds : ∀ i k, d i k = d k i) (t : ℝ) :
    (pinchMatrix l d t).IsHermitian := by
  ext i k
  by_cases h : i = k
  · subst h; simp [pinchMatrix]
  · simp [pinchMatrix, h, Ne.symm h, hds]

lemma pinchMatrix_diag (t : ℝ) (i : Fin n) : pinchMatrix l d t i i = -l i := by
  simp [pinchMatrix]

lemma pinchMatrix_hadamard_one (hd0 : ∀ i k, 0 ≤ d i k) (t : ℝ) :
    pinchMatrix l d t ⊙ 1 = pinchMatrix l d 0 := by
  ext i k
  by_cases h : i = k
  · subst h; simp [pinchMatrix, hadamard_apply]
  · simp [pinchMatrix, hadamard_apply, h, hd0 i k]

lemma kyFan_zero_le (hd0 : ∀ i k, 0 ≤ d i k) (hds : ∀ i k, d i k = d k i) (t : ℝ) (j : ℕ) :
    kyFan (pinchMatrix l d 0) j ≤ kyFan (pinchMatrix l d t) j := by
  rw [← pinchMatrix_hadamard_one hd0 t]
  exact kyFan_hadamard_le (pinchMatrix_isHermitian hds t) PosSemidef.one (fun i => by simp) j

lemma isHermitian_smul {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (c • A).IsHermitian := by
  simpa [IsHermitian, conjTranspose_smul] using congrArg (c • ·) hA.eq

/-- The ratio bound `U_j(x) ≤ (x/y) U_j(y)` for `0 < x ≤ y`, `U_j(t) = T_j(C(t)) − T_j(C(0))`:
`C(x) = (1 − x/y) C(0) + (x/y) (C(y) ⊙ Ψ)` with an ultrametric correlation matrix `Ψ`. -/
theorem kyFan_ratio (hd0 : ∀ i k, 0 ≤ d i k) (hdd : ∀ i, d i i = 0)
    (hds : ∀ i k, d i k = d k i) (hult : ∀ i k p, d i p ≤ max (d i k) (d k p))
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (j : ℕ) :
    kyFan (pinchMatrix l d x) j - kyFan (pinchMatrix l d 0) j ≤
      x / y * (kyFan (pinchMatrix l d y) j - kyFan (pinchMatrix l d 0) j) := by
  have hy : 0 < y := hx.trans_le hxy
  set ψ : ℝ → ℝ := fun v => y * max (x - v) 0 / (x * max (y - v) 0)
  have hψ0 : ∀ v, 0 ≤ ψ v := fun v => by
    simp only [ψ]; exact div_nonneg (mul_nonneg hy.le (le_max_right _ _))
      (mul_nonneg hx.le (le_max_right _ _))
  have hψ1 : ψ 0 = 1 := by
    simp only [ψ, sub_zero, max_eq_left hx.le, max_eq_left hy.le]; field_simp
  have hψa : ∀ a b, 0 ≤ a → a ≤ b → ψ b ≤ ψ a := by
    intro a b ha hab
    by_cases hb : x ≤ b
    · have : ψ b = 0 := by simp [ψ, max_eq_right (by linarith : x - b ≤ 0)]
      rw [this]; exact hψ0 a
    · push Not at hb
      simp only [ψ, max_eq_left (by linarith : (0 : ℝ) ≤ x - b), max_eq_left (by linarith : (0 : ℝ) ≤ x - a),
        max_eq_left (by linarith : (0 : ℝ) ≤ y - b), max_eq_left (by linarith : (0 : ℝ) ≤ y - a)]
      rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
      have key : (x - b) * (y - a) ≤ (x - a) * (y - b) := by nlinarith
      have hxy' : 0 ≤ y * x := by positivity
      nlinarith [mul_le_mul_of_nonneg_left key hxy']
  set Ψ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k => ψ (d i k)
  have hΨ : Ψ.PosSemidef := ultra_posSemidef d hd0 hdd hds hult ψ hψa fun a _ => hψ0 a
  have hΨd : ∀ i, Ψ i i = 1 := fun i => by simp [Ψ, hdd, hψ1]
  have hdec : pinchMatrix l d x =
      (1 - x / y) • pinchMatrix l d 0 + (x / y) • (pinchMatrix l d y ⊙ Ψ) := by
    ext i k
    by_cases h : i = k
    · subst h
      simp only [Matrix.add_apply, Matrix.smul_apply, hadamard_apply, pinchMatrix_diag, hΨd,
        smul_eq_mul]
      ring
    · simp only [pinchMatrix, Matrix.add_apply, Matrix.smul_apply, hadamard_apply, of_apply, h,
        ite_false, smul_eq_mul, Ψ, ψ, max_eq_right (by linarith [hd0 i k] : 0 - d i k ≤ 0),
        mul_zero, zero_add]
      by_cases hd : y ≤ d i k
      · rw [max_eq_right (by linarith : y - d i k ≤ 0), max_eq_right (by linarith : x - d i k ≤ 0)]
        simp
      · push Not at hd
        rw [max_eq_left (by linarith : (0 : ℝ) ≤ y - d i k)]
        have : y - d i k ≠ 0 := by linarith
        field_simp
  have hH0 := pinchMatrix_isHermitian (l := l) hds 0
  have hHy := (pinchMatrix_isHermitian (l := l) hds y).hadamard hΨ.isHermitian
  have h1 := kyFan_add_le (isHermitian_smul hH0 (1 - x / y)) (isHermitian_smul hHy (x / y)) j
  have hxy1 : 0 ≤ 1 - x / y := by rw [sub_nonneg, div_le_one hy]; exact hxy
  have hxy0 : 0 ≤ x / y := div_nonneg hx.le hy.le
  rw [kyFan_smul hH0 hxy1, kyFan_smul hHy hxy0, ← hdec] at h1
  have h2 := kyFan_hadamard_le (pinchMatrix_isHermitian (l := l) hds y) hΨ hΨd j
  nlinarith [mul_le_mul_of_nonneg_left h2 hxy0]

/-- `T_j(C(t))` is monotone in `t ≥ 0`. -/
theorem kyFan_mono (hd0 : ∀ i k, 0 ≤ d i k) (hdd : ∀ i, d i i = 0)
    (hds : ∀ i k, d i k = d k i) (hult : ∀ i k p, d i p ≤ max (d i k) (d k p))
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (j : ℕ) :
    kyFan (pinchMatrix l d x) j ≤ kyFan (pinchMatrix l d y) j := by
  rcases eq_or_lt_of_le hx with rfl | hx
  · exact kyFan_zero_le hd0 hds y j
  have h := kyFan_ratio (l := l) hd0 hdd hds hult hx hxy j
  have hU := kyFan_zero_le (l := l) hd0 hds y j
  have hy : 0 < y := hx.trans_le hxy
  have : x / y ≤ 1 := (div_le_one hy).2 hxy
  nlinarith [mul_le_mul_of_nonneg_right this (sub_nonneg.2 hU)]

lemma kyFan_card_eq (hds : ∀ i k, d i k = d k i) (t : ℝ) :
    kyFan (pinchMatrix l d t) n = kyFan (pinchMatrix l d 0) n := by
  have h1 := kyFan_card (pinchMatrix_isHermitian (l := l) hds t)
  have h2 := kyFan_card (pinchMatrix_isHermitian (l := l) hds 0)
  simp only [Fintype.card_fin] at h1 h2
  rw [h1, h2]; simp [trace, pinchMatrix_diag]

/-- At a strict gap with equal Ky Fan sums at both ends, the sum equals its value at `0`. -/
lemma gap (hd0 : ∀ i k, 0 ≤ d i k) (hdd : ∀ i, d i i = 0)
    (hds : ∀ i k, d i k = d k i) (hult : ∀ i k p, d i p ≤ max (d i k) (d k p))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {j : ℕ}
    (heq : kyFan (pinchMatrix l d a) j = kyFan (pinchMatrix l d b) j) :
    kyFan (pinchMatrix l d b) j = kyFan (pinchMatrix l d 0) j := by
  rcases eq_or_lt_of_le ha with rfl | ha
  · exact heq.symm
  have h := kyFan_ratio (l := l) hd0 hdd hds hult ha hab.le j
  have hU := kyFan_zero_le (l := l) hd0 hds b j
  have hb : 0 < b := ha.trans hab
  have h1 : a / b < 1 := (div_lt_one hb).2 hab
  rw [heq] at h
  have : (1 - a / b) * (kyFan (pinchMatrix l d b) j - kyFan (pinchMatrix l d 0) j) ≤ 0 := by
    nlinarith
  have h2 : kyFan (pinchMatrix l d b) j - kyFan (pinchMatrix l d 0) j ≤ 0 := by
    by_contra hc; push Not at hc
    have := mul_pos (by linarith : 0 < 1 - a / b) hc
    linarith
  linarith

/-- The block argument of the equality case. -/
lemma block (hd0 : ∀ i k, 0 ≤ d i k) (hdd : ∀ i, d i i = 0)
    (hds : ∀ i k, d i k = d k i) (hult : ∀ i k p, d i p ≤ max (d i k) (d k p))
    (xx : ℕ → ℝ) (hxnn : ∀ i, i < n → 0 ≤ xx i) (hxm : ∀ i k, i ≤ k → k < n → xx i ≤ xx k)
    (hcr : ∀ i, i < n → eigDesc (pinchMatrix l d (xx i)) i = -xx i)
    (hz : ∀ i, i + 1 < n →
      kyFan (pinchMatrix l d (xx i)) (i + 1) = kyFan (pinchMatrix l d (xx (i + 1))) (i + 1))
    {c : ℕ} (hc : c < n) :
    ∃ p, p ≤ c ∧ (∀ i, i < n → (xx i < xx c ↔ i < p)) ∧
      kyFan (pinchMatrix l d (xx c)) p = kyFan (pinchMatrix l d 0) p ∧
      eigDesc (pinchMatrix l d (xx c)) p = -xx c ∧ eigDesc (pinchMatrix l d 0) c = -xx c := by
  set t := xx c
  set C := pinchMatrix l d
  have hC0 := pinchMatrix_isHermitian (l := l) hds 0
  -- the block `[p, s)` of indices with `xx i = t`
  have hpex : ∃ i, i = n ∨ (i < n ∧ t ≤ xx i) := ⟨c, Or.inr ⟨hc, le_rfl⟩⟩
  have hsex : ∃ i, i = n ∨ (i < n ∧ t < xx i) := ⟨n, Or.inl rfl⟩
  classical
  set p := Nat.find hpex
  set s := Nat.find hsex
  have hpc : p ≤ c := Nat.find_min' hpex (Or.inr ⟨hc, le_rfl⟩)
  have hsn : s ≤ n := Nat.find_min' hsex (Or.inl rfl)
  have hp : ∀ i, i < n → (xx i < t ↔ i < p) := by
    intro i hi
    constructor
    · intro h; by_contra hpi; push Not at hpi
      rcases Nat.find_spec hpex with h' | ⟨h', h''⟩
      · omega
      · linarith [hxm p i hpi hi]
    · intro h
      have := Nat.find_min hpex h
      push Not at this
      exact this.2 hi
  have hs : ∀ i, i < n → (xx i ≤ t ↔ i < s) := by
    intro i hi
    constructor
    · intro h; by_contra hsi; push Not at hsi
      rcases Nat.find_spec hsex with h' | ⟨h', h''⟩
      · omega
      · linarith [hxm s i hsi hi]
    · intro h
      have := Nat.find_min hsex h
      push Not at this
      exact this.2 hi
  have hcs : c < s := (hs c hc).1 le_rfl
  have hblk : ∀ i, p ≤ i → i < s → xx i = t := fun i hpi his => by
    have hi : i < n := lt_of_lt_of_le his hsn
    exact le_antisymm ((hs i hi).2 his) (not_lt.1 fun h => absurd ((hp i hi).1 h) (not_lt.2 hpi))
  -- `U_p(t) = U_s(t) = 0`
  have hUp : kyFan (C t) p = kyFan (C 0) p := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · rw [h0, kyFan_zero, kyFan_zero]
    · obtain ⟨i, hi⟩ : ∃ i, p = i + 1 := ⟨p - 1, by omega⟩
      have hxp : xx (i + 1) = t := hblk (i + 1) (by omega) (by omega)
      have hlt : xx i < xx (i + 1) := by
        rw [hxp]; exact (hp i (by omega)).2 (by omega)
      have := gap (l := l) hd0 hdd hds hult (hxnn i (by omega)) hlt (hz i (by omega))
      rw [hxp, ← hi] at this
      exact this
  have hUs : kyFan (C t) s = kyFan (C 0) s := by
    rcases eq_or_lt_of_le hsn with h0 | h0
    · rw [h0]; exact kyFan_card_eq hds t
    · obtain ⟨i, hi⟩ : ∃ i, s = i + 1 := ⟨s - 1, by omega⟩
      have hxi : xx i = t := hblk i (by omega) (by omega)
      have hlt : xx i < xx (i + 1) := by
        rw [hxi, ← hi]; exact lt_of_not_ge fun h => by have := (hs s h0).1 h; omega
      have := gap (l := l) hd0 hdd hds hult (hxnn i (by omega)) hlt (hz i (by omega))
      rw [← (hz i (by omega)), hxi, ← hi] at this
      exact this
  -- the block crossings
  have hcrt : ∀ i, p ≤ i → i < s → eigDesc (C t) i = -t := fun i h1 h2 => by
    have := hcr i (by omega); rwa [hblk i h1 h2] at this
  have hsumC : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      kyFan A s - kyFan A p = ∑ i ∈ Finset.Ico p s, eigDesc A i := fun A => by
    rw [Finset.sum_Ico_eq_sub _ (by omega : p ≤ s)]; rfl
  have hsum0 : ∑ i ∈ Finset.Ico p s, eigDesc (C 0) i = ∑ i ∈ Finset.Ico p s, -t := by
    rw [← hsumC, ← hUp, ← hUs, hsumC]
    exact Finset.sum_congr rfl fun i hi => by
      rw [Finset.mem_Ico] at hi; exact hcrt i hi.1 hi.2
  have hpt : eigDesc (C 0) p ≤ -t := by
    have h1 := kyFan_zero_le (l := l) hd0 hds t (p + 1)
    rw [kyFan_succ, kyFan_succ, hUp, hcrt p le_rfl (by omega)] at h1
    linarith
  have hle : ∀ i ∈ Finset.Ico p s, eigDesc (C 0) i ≤ -t := fun i hi => by
    rw [Finset.mem_Ico] at hi
    exact (eigDesc_antitone hC0 hi.1 (by simp; omega)).trans hpt
  have hall := (Finset.sum_eq_sum_iff_of_le hle).1 hsum0
  exact ⟨p, hpc, hp, hUp, hcrt p le_rfl (by omega), hall c (Finset.mem_Ico.2 ⟨hpc, hcs⟩)⟩

end Pinching

open Pinching in
theorem pinching_ineq {n : ℕ} (l : Fin n → ℝ) (d : Fin n → Fin n → ℝ)
    (hd0 : ∀ i k, 0 ≤ d i k) (hdd : ∀ i, d i i = 0) (hds : ∀ i k, d i k = d k i)
    (hult : ∀ i k p, d i p ≤ max (d i k) (d k p))
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ 1)
    (x : Fin n → ℝ) (hx0 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxmono : Monotone x)
    (hcross : ∀ i : Fin n, matEig (pinchMatrix l d (x i)) ((i : ℕ) + 1) = -x i) :
    ∑ i, l i ≤ ∑ i, x i ∧
      (∑ i, l i = ∑ i, x i →
        (∃ σ : Equiv.Perm (Fin n), ∀ i, l (σ i) = x i) ∧
          ∀ i k, i ≠ k → max (l i) (l k) ≤ d i k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨by simp, fun _ => ⟨⟨Equiv.refl _, fun i => i.elim0⟩, fun i => i.elim0⟩⟩
  set xx : ℕ → ℝ := fun i => if h : i < n then x ⟨i, h⟩ else 0
  have hxx : ∀ i (h : i < n), xx i = x ⟨i, h⟩ := fun i h => by
    simp only [xx]; rw [dite_eq_left h]
  have hC : ∀ t, (pinchMatrix l d t).IsHermitian := pinchMatrix_isHermitian hds
  set K : ℕ → ℕ → ℝ := fun i j => kyFan (pinchMatrix l d (xx i)) j
  have hcr : ∀ i, i < n → eigDesc (pinchMatrix l d (xx i)) i = -xx i := fun i hi => by
    have h := hcross ⟨i, hi⟩
    rw [matEig_succ (hC _), ← hxx i hi] at h; exact h
  have hxnn : ∀ i, i < n → 0 ≤ xx i := fun i hi => by rw [hxx i hi]; exact (hx0 _).1
  have hxm : ∀ i k, i ≤ k → k < n → xx i ≤ xx k := fun i k hik hk => by
    rw [hxx i (by omega), hxx k hk]; exact hxmono (Fin.mk_le_mk.2 hik)
  have hsum : ∑ i, x i = -∑ i ∈ Finset.range n, (K i (i + 1) - K i i) := by
    rw [← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range (fun i => -(K i (i + 1) - K i i)) n]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [K, kyFan_succ]; rw [hcr i i.isLt, hxx i i.isLt]; ring
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have htel := sum_crossing_telescope K (by simp [K]) m
  have htop : K m (m + 1) = -∑ i, l i := by
    simp only [K]; rw [kyFan_card_eq hds]
    have := kyFan_card (hC 0); simp only [Fintype.card_fin] at this; rw [this]
    simp [trace, pinchMatrix_diag]
  have hterm : ∀ i < m, K i (i + 1) - K (i + 1) (i + 1) ≤ 0 := fun i hi => by
    simp only [K]
    linarith [kyFan_mono (l := l) hd0 hdd hds hult (hxnn i (by omega))
      (hxm i (i + 1) (by omega) (by omega)) (i + 1)]
  have hle : ∑ i ∈ Finset.range m, (K i (i + 1) - K (i + 1) (i + 1)) ≤ 0 :=
    Finset.sum_nonpos fun i hi => hterm i (Finset.mem_range.1 hi)
  refine ⟨by linarith, fun heq => ?_⟩
  have hz0 : ∑ i ∈ Finset.range m, (K i (i + 1) - K (i + 1) (i + 1)) = 0 := by linarith
  have hz : ∀ i, i + 1 < m + 1 → K i (i + 1) = K (i + 1) (i + 1) := fun i hi => by
    have := (Finset.sum_eq_zero_iff_of_nonpos fun j hj => hterm j (Finset.mem_range.1 hj)).1 hz0 i
      (Finset.mem_range.2 (by omega))
    linarith
  have hB := fun c (hc : c < m + 1) => block (l := l) hd0 hdd hds hult xx hxnn hxm hcr hz hc
  have hG : ∀ k, k < m + 1 → eigDesc (pinchMatrix l d 0) k = -xx k := fun k hk => by
    obtain ⟨-, -, -, -, -, h⟩ := hB k hk; exact h
  -- the sorted lists agree
  have hdiag : pinchMatrix l d 0 = diagonal fun i => -l i := by
    ext i k
    by_cases h : i = k
    · subst h; simp [pinchMatrix]
    · simp [pinchMatrix, h, hd0 i k]
  obtain ⟨σ, hσ⟩ := exists_perm_of_eigDesc_diagonal (fun i => -l i) (fun a => -x a) fun a => by
    rw [← hdiag, hG a a.isLt, hxx a a.isLt]
  have hσ' : ∀ a, l (σ a) = x a := fun a => by have := hσ a; linarith
  refine ⟨⟨σ, hσ'⟩, ?_⟩
  -- the distances
  have key : ∀ a b : Fin (m + 1), a ≠ b → l a ≤ l b → l b ≤ d a b := by
    intro a b hab hlab
    set c := σ.symm b
    have hxc : xx c = l b := by rw [hxx c c.isLt, ← hσ' c]; simp [c]
    obtain ⟨p, hpc, hp, hKp, hep, -⟩ := hB c c.isLt
    rw [hxc] at hp hKp hep
    set t := l b
    set A := pinchMatrix l d t
    set S := (Finset.univ.filter fun e : Fin (m + 1) => (e : ℕ) < p).map σ.toEmbedding
    have hScard : S.card = p := by
      rw [Finset.card_map, Fin.card_filter_val_lt, min_eq_right (by omega)]
    have hmem : ∀ i, i ∈ S ↔ l i < t := fun i => by
      simp only [S, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hp _ (σ.symm i).isLt, hxx _ (σ.symm i).isLt, ← hσ']
      simp
    have hSdiag : ∑ i ∈ S, A i i = kyFan A S.card := by
      rw [hScard, hKp]
      have h1 : ∑ i ∈ S, A i i = ∑ k ∈ Finset.range p, -xx k := by
        rw [Finset.sum_map]
        simp only [Equiv.coe_toEmbedding, A, pinchMatrix_diag, hσ']
        rw [Finset.sum_filter]
        calc ∑ e : Fin (m + 1), (if (e : ℕ) < p then -x e else 0)
            = ∑ e : Fin (m + 1), (if (e : ℕ) < p then -xx e else 0) :=
              Finset.sum_congr rfl fun e _ => by rw [hxx e e.isLt]
          _ = ∑ k ∈ Finset.range (m + 1), (if k < p then -xx k else 0) :=
              Fin.sum_univ_eq_sum_range (fun k => if k < p then -xx k else 0) (m + 1)
          _ = ∑ k ∈ Finset.range p, -xx k := by
              rw [← Finset.sum_filter]; congr 1; ext k; simp; omega
      have h2 : kyFan (pinchMatrix l d 0) p = ∑ k ∈ Finset.range p, -xx k :=
        Finset.sum_congr rfl fun k hk => hG k (by simp at hk; omega)
      rw [h1, h2]
    by_cases hlt : l a < t
    · have h0 := offdiag_eq_zero_of_sum_diag_eq_kyFan (hC t) hSdiag ((hmem a).2 hlt)
        (by rw [hmem]; exact lt_irrefl _)
      simp only [pinchMatrix, of_apply, hab, ite_false] at h0
      linarith [le_max_left (t - d a b) 0]
    · have hat : l a = t := le_antisymm hlab (not_lt.1 hlt)
      set w : Fin (m + 1) → ℝ := Pi.single a 1 + Pi.single b 1
      have hw : ∀ e ∈ S, w e = 0 := fun e he => by
        have hle := (hmem e).1 he
        have hea : e ≠ a := fun h => by rw [h, hat] at hle; exact lt_irrefl _ hle
        have heb : e ≠ b := fun h => by rw [h] at hle; exact lt_irrefl _ hle
        simp [w, hea, heb]
      have hw0 : w ≠ 0 := fun h => by
        have := congrFun h a; simp [w, hab] at this
      have h := sum_diag_add_le_kyFan (hC t) S hw hw0
      rw [kyFan_succ, ← hSdiag, hScard, hep] at h
      have hww : ∑ e, w e ^ 2 = 2 := by
        have : ∀ e, w e ^ 2 = (if e = a then 1 else 0) + (if e = b then 1 else 0) := fun e => by
          by_cases h1 : e = a
          · subst h1; simp [w, hab]
          · by_cases h2 : e = b
            · subst h2; simp [w, h1]
            · simp [w, h1, h2]
        simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        norm_num
      have hwAw : w ⬝ᵥ (A *ᵥ w) = A a a + A a b + A b a + A b b := by
        simp only [w, mulVec_add, add_dotProduct, dotProduct_add, mulVec_single,
          single_dotProduct, one_mul]
        simp [Matrix.col_apply]
        ring
      have hAab : A a b = max (t - d a b) 0 := by simp [A, pinchMatrix, hab]
      have hAba : A b a = max (t - d a b) 0 := by simp [A, pinchMatrix, Ne.symm hab, hds b a]
      rw [hww, hwAw, hAab, hAba, show A a a = -t by simp [A, pinchMatrix_diag, hat],
        show A b b = -t by simp [A, pinchMatrix_diag, t]] at h
      linarith [le_max_left (t - d a b) 0]
  intro a b hab
  rcases le_total (l a) (l b) with h | h
  · exact max_le (h.trans (key a b hab h)) (key a b hab h)
  · rw [hds a b]; exact max_le (key b a (Ne.symm hab) h) (h.trans (key b a (Ne.symm hab) h))

end LTFixedRank
