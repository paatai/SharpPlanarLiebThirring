import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

/-!
# Completing the squares: the bookkeeping

The arithmetic of lines 1546–1550. Write `N_v = ‖v‖_k²`, `A = Σ|A_j w|²`, `G_V = gΣ Var_j w`,
`N₁, N₂, N₃` for the `k`-norms of the nonfast fields off and on the fast unit disks and of the
`D_m` field, `R_N = ‖u‖_k²`, and `U₀, U_l, U_*, 𝒯` for the gradient and source parts of
`‖𝒰c‖²`. Given the estimates (variance), (tails), (very), the form bounds and the competitor
bound for the response energy, the cost `Ξ = −N_v − gA + Σ m_j Var_j w + Σ∫σ_j w² +
Σ∫D_j w²` is at most `−λE` plus the costs of line 1546 and the remainder of line 1550.
-/

namespace LTSmallExp.Comparison.Squares

theorem squares_arith {g ε a b lam Bc Bt Bm κ2 Nv Am GV Var Tl Vf N1 N2 N3 RN UG0 UGl UGs SG UGr
    NC Θ Zt E Gc Du TG Ds Ip Iq E₁ E₂ P : ℝ}
    (hg1 : g ≤ 1) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 400) (ha0 : 0 ≤ a) (ha : 100 * a ≤ g)
    (hb0 : 0 ≤ b) (hb : 100 * b ≤ g) (hl0 : 0 ≤ lam) (hl : lam ≤ 1 / 6)
    (hκ2 : 0 ≤ κ2) (hNv : 0 ≤ Nv) (hAm : 0 ≤ Am) (hRN : 0 ≤ RN)
    (hUG0 : 0 ≤ UG0) (hUGs : 0 ≤ UGs) (hSG : 0 ≤ SG) (hNC : 0 ≤ NC)
    (hVar : Var ≤ 19 * GV)
    (hGV : GV ≤ ε * Gc + a * (Du + Am + κ2 * SG))
    (hGc : Gc ≤ 2 * Nv + 4 * N2 + 4 * N3)
    (hDu : Du ≤ 2 * UG0 + 4 * RN + 4 * N1)
    (hTl : Tl ≤ a * (Am + TG))
    (hTG : TG ≤ 2 * UGl + 32 * (RN + N1 + N2 + N3) + 8 * Nv)
    (hVf : Vf ≤ b * (Ds + Am) + g * Θ + Zt / 4)
    (hDs : Ds ≤ 2 * UGs + 8 * N1 + 16 * N2 + 16 * N3 + 4 * Nv)
    (hUG : UGs + UGl + SG ≤ UGr) (hUG0l : UG0 ≤ UGl)
    (hF1 : N1 ≤ Bc * NC) (hF2 : N2 ≤ Bt * NC) (hF3 : N3 ≤ Bm * NC)
    (hE : E ≤ Ip + Iq) (hIp : Ip ≤ 2 * Nv + 4 * N1 + 8 * N2 + 8 * N3) (hIq : Iq ≤ g * Am + GV)
    (hcN : (108 * a + 8 * b) * Bc + (76 * ε + 32 * a + 16 * b) * (Bt + Bm) ≤ E₁)
    (hcU : 40 * a + 2 * b + 19 * a * κ2 ≤ E₁)
    (hcR : 108 * a ≤ E₂)
    (hlN : (4 + 4 * a) * Bc + (8 + 4 * ε) * (Bt + Bm) ≤ P)
    (hlU : 2 * a + a * κ2 ≤ E₂) :
    -Nv - g * Am + Var + Tl + Vf ≤
      -lam * E + (E₁ * (UGr + NC) + E₂ * RN + g * Θ + Zt / 4 +
        lam * (P * NC + E₂ * (UGr + RN))) := by
  have ha1 : a ≤ 1 / 100 := by linarith
  have hb1 : b ≤ 1 / 100 := by linarith
  have hUGl : 0 ≤ UGl := hUG0.trans hUG0l
  have hUGr : 0 ≤ UGr := by linarith
  have hg0 : 0 ≤ g := by linarith
  have hgA : 0 ≤ g * Am := mul_nonneg hg0 hAm
  -- the bound for `G_V`
  have e1 := mul_le_mul_of_nonneg_left hGc hε0
  have e2 : a * (Du + Am + κ2 * SG) ≤ a * (2 * UG0 + 4 * RN + 4 * N1 + Am + κ2 * SG) :=
    mul_le_mul_of_nonneg_left (by linarith) ha0
  have h1 : GV ≤ ε * (2 * Nv + 4 * N2 + 4 * N3) +
      a * (2 * UG0 + 4 * RN + 4 * N1 + Am + κ2 * SG) := by linarith
  have h2 : Tl ≤ a * (Am + (2 * UGl + 32 * (RN + N1 + N2 + N3) + 8 * Nv)) :=
    hTl.trans (mul_le_mul_of_nonneg_left (by linarith) ha0)
  have e3 : b * (Ds + Am) ≤ b * (2 * UGs + 8 * N1 + 16 * N2 + 16 * N3 + 4 * Nv + Am) :=
    mul_le_mul_of_nonneg_left (by linarith) hb0
  have h4 : lam * E ≤ lam * (2 * Nv + 4 * N1 + 8 * N2 + 8 * N3 + g * Am +
      (ε * (2 * Nv + 4 * N2 + 4 * N3) + a * (2 * UG0 + 4 * RN + 4 * N1 + Am + κ2 * SG))) :=
    mul_le_mul_of_nonneg_left (by linarith) hl0
  -- the form bounds
  have hN23 : N2 + N3 ≤ (Bt + Bm) * NC := by linarith
  have hc1 : 0 ≤ 108 * a + 8 * b := by linarith
  have hc2 : 0 ≤ 76 * ε + 32 * a + 16 * b := by linarith
  have hX1 : (108 * a + 8 * b) * N1 + (76 * ε + 32 * a + 16 * b) * (N2 + N3) ≤ E₁ * NC := by
    have f1 := mul_le_mul_of_nonneg_left hF1 hc1
    have f2 := mul_le_mul_of_nonneg_left hN23 hc2
    have f3 := mul_le_mul_of_nonneg_right hcN hNC
    linarith
  have hY1 : (4 + 4 * a) * N1 + (8 + 4 * ε) * (N2 + N3) ≤ P * NC := by
    have f1 := mul_le_mul_of_nonneg_left hF1 (show 0 ≤ 4 + 4 * a by linarith)
    have f2 := mul_le_mul_of_nonneg_left hN23 (show 0 ≤ 8 + 4 * ε by linarith)
    have f3 := mul_le_mul_of_nonneg_right hlN hNC
    linarith
  have hY1l := mul_le_mul_of_nonneg_left hY1 hl0
  -- the gradient and source parts of `‖𝒰c‖²`
  have haκ : 0 ≤ a * κ2 := mul_nonneg ha0 hκ2
  have hX2 : 38 * a * UG0 + 2 * a * UGl + 2 * b * UGs + 19 * a * κ2 * SG ≤ E₁ * UGr := by
    have f1 : a * UG0 ≤ a * UGr := mul_le_mul_of_nonneg_left (by linarith) ha0
    have f2 : a * UGl ≤ a * UGr := mul_le_mul_of_nonneg_left (by linarith) ha0
    have f3 : b * UGs ≤ b * UGr := mul_le_mul_of_nonneg_left (by linarith) hb0
    have f4 : a * κ2 * SG ≤ a * κ2 * UGr := mul_le_mul_of_nonneg_left (by linarith) haκ
    have f5 := mul_le_mul_of_nonneg_right hcU hUGr
    linarith
  have hY2 : 2 * a * UG0 + a * κ2 * SG ≤ E₂ * UGr := by
    have f1 : a * UG0 ≤ a * UGr := mul_le_mul_of_nonneg_left (by linarith) ha0
    have f4 : a * κ2 * SG ≤ a * κ2 * UGr := mul_le_mul_of_nonneg_left (by linarith) haκ
    have f5 := mul_le_mul_of_nonneg_right hlU hUGr
    linarith
  have hY2l := mul_le_mul_of_nonneg_left hY2 hl0
  have hX3 : 108 * a * RN ≤ E₂ * RN := mul_le_mul_of_nonneg_right hcR hRN
  have hY3 : lam * (4 * a * RN) ≤ lam * (E₂ * RN) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hRN) hl0
  -- the main variables
  have hn1 : ε * Nv ≤ 1 / 400 * Nv := mul_le_mul_of_nonneg_right hε hNv
  have hn2 : a * Nv ≤ 1 / 100 * Nv := mul_le_mul_of_nonneg_right ha1 hNv
  have hn3 : b * Nv ≤ 1 / 100 * Nv := mul_le_mul_of_nonneg_right hb1 hNv
  have hn4 : lam * Nv ≤ 1 / 6 * Nv := mul_le_mul_of_nonneg_right hl hNv
  have hn5 : lam * (ε * Nv) ≤ 1 / 6 * (1 / 400 * Nv) :=
    mul_le_mul hl hn1 (mul_nonneg hε0 hNv) (by norm_num)
  have hm1 : a * Am ≤ (g / 100) * Am := mul_le_mul_of_nonneg_right (by linarith) hAm
  have hm2 : b * Am ≤ (g / 100) * Am := mul_le_mul_of_nonneg_right (by linarith) hAm
  have hm3 : lam * (g * Am) ≤ 1 / 6 * (g * Am) := mul_le_mul_of_nonneg_right hl hgA
  have hm4 : lam * (a * Am) ≤ 1 / 6 * ((g / 100) * Am) :=
    mul_le_mul hl hm1 (mul_nonneg ha0 hAm) (by norm_num)
  linarith

end LTSmallExp.Comparison.Squares
