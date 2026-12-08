import Init.Grind.Ring
import Init.Grind.Ordered

/-!
# OneAmosThreeSites: Standalone Zero-Mathlib Lean 4.36.0 Formalization

One Amos Bound, Three Consumer Sites: Unified Calibration-Slack Calculus,
Four-Corner Global Slack Floor, Exact Series/Remainder Interfaces, and
Machine-Checked Closure for Two-Dimensional Lattice Gauge Expansions.

Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
Record: ARR-2026-6DP8SDRZ678H9AY9 (v2)
License: MIT
-/

namespace OneAmosThreeSites

open Lean.Grind

section OrderedFieldCore

variable {F : Type} [Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

/-- Canonical embedding of natural numbers into `F`. -/
def nc : Nat → F
  | 0 => 0
  | n + 1 => nc n + 1

private theorem nc_nonneg (n : Nat) : (0 : F) ≤ nc n := by
  induction n with
  | zero => exact Std.IsPreorder.le_refl 0
  | succ k ih =>
    change 0 ≤ nc k + 1
    have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
    grind

private theorem nc_pos_succ (n : Nat) : (0 : F) < nc (n + 1) := by
  change 0 < nc n + 1
  have hnn : (0 : F) ≤ nc n := nc_nonneg n
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  grind

private theorem two_pos : (0 : F) < 2 := by
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  grind

private theorem ne_zero_of_pos {a : F} (ha : 0 < a) : a ≠ 0 := by
  intro h; rw [h] at ha; grind

omit [Std.LawfulOrderLT F] in
private theorem mul_pos_of_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  OrderedRing.mul_pos ha hb

private theorem inv_pos_of_pos {a : F} (ha : 0 < a) : 0 < a⁻¹ := by
  apply Classical.byContradiction
  intro h
  have hle : a⁻¹ ≤ 0 := by grind
  have hmul : a * a⁻¹ ≤ a * 0 := OrderedRing.mul_le_mul_of_nonneg_left hle (by grind)
  have hinv : a * a⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos ha)
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  grind

private theorem div_pos_of_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have h : a / b = a * b⁻¹ := Field.div_eq_mul_inv a b
  rw [h]
  exact mul_pos_of_pos ha (inv_pos_of_pos hb)

private theorem sq_nonneg (a : F) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact OrderedRing.mul_nonneg h h
  · have hneg : 0 ≤ -a := by grind
    have hprod : 0 ≤ (-a) * (-a) := OrderedRing.mul_nonneg hneg hneg
    grind

private theorem lt_of_sq_lt {a b : F} (ha : 0 ≤ a) (hb : 0 < b) (hsq : a * a < b * b) : a < b := by
  apply Classical.byContradiction
  intro h
  have hba : b ≤ a := by grind
  have h1 : b * b ≤ b * a := OrderedRing.mul_le_mul_of_nonneg_left hba (by grind)
  have h2 : b * a ≤ a * a := OrderedRing.mul_le_mul_of_nonneg_right hba ha
  grind

private theorem le_of_sq_le {a b : F} (hb : 0 ≤ b) (hsq : a * a ≤ b * b) : a ≤ b := by
  apply Classical.byContradiction
  intro h
  have hba : b < a := by grind
  have h1 : b * b ≤ b * a := OrderedRing.mul_le_mul_of_nonneg_left (by grind) hb
  have h2 : b * a < a * a := by
    have hdiff : 0 < (a - b) * a := mul_pos_of_pos (by grind) (by grind)
    grind
  grind

/-! ### Section 1: Unified Calibration-Slack Engine -/

/-- The calibrated Amos upper bound `A(nu, x) = x / ((nu + 1/2) + s)` with `s = sqrt((nu+1/2)^2 + x^2)`. -/
def amosRHS (nu x s : F) : F := x / ((nu + (2 : F)⁻¹) + s)

/-- The single named hypothesis consumed by all three lattice-gauge sites. -/
def AmosBound (nu x s r : F) : Prop := r < amosRHS nu x s

/-- The unified calibration-slack functional `sigma(nu, x, r) = (1/r - r) - (2*nu + 1)/x`. -/
def calibSlack (nu x r : F) : F := (r⁻¹ - r) - (2 * nu + 1) / x

/-- Theorem 1: `A(nu, x) > 0` for all `nu >= 0`, `x > 0`, `s > 0`. -/
theorem amosRHS_pos {nu x s : F} (hnu : 0 ≤ nu) (hx : 0 < x) (hs : 0 < s) :
    0 < amosRHS nu x s := by
  unfold amosRHS
  have hhalf : (0 : F) < (2 : F)⁻¹ := inv_pos_of_pos two_pos
  have hden : 0 < (nu + (2 : F)⁻¹) + s := by grind
  exact div_pos_of_pos hx hden

/-- Theorem 2: `A(nu, x) < 1` whenever `nu >= 0`, `x > 0`, `s > 0`, `s^2 = (nu+1/2)^2 + x^2`. -/
theorem amosRHS_lt_one {nu x s : F} (hnu : 0 ≤ nu) (hx : 0 < x) (hs : 0 < s)
    (hs_sq : s * s = (nu + (2 : F)⁻¹) * (nu + (2 : F)⁻¹) + x * x) :
    amosRHS nu x s < 1 := by
  unfold amosRHS
  have hhalf : (0 : F) < (2 : F)⁻¹ := inv_pos_of_pos two_pos
  have ha : 0 < nu + (2 : F)⁻¹ := by grind
  have ha2 : 0 < (nu + (2 : F)⁻¹) * (nu + (2 : F)⁻¹) := mul_pos_of_pos ha ha
  have hx_lt_s : x < s := lt_of_sq_lt (by grind) hs (by grind)
  have hden : 0 < (nu + (2 : F)⁻¹) + s := by grind
  have hinv : 0 < ((nu + (2 : F)⁻¹) + s)⁻¹ := inv_pos_of_pos hden
  have hmul : x * ((nu + (2 : F)⁻¹) + s)⁻¹ < ((nu + (2 : F)⁻¹) + s) * ((nu + (2 : F)⁻¹) + s)⁻¹ := by
    have hdiff : 0 < (((nu + (2 : F)⁻¹) + s) - x) * ((nu + (2 : F)⁻¹) + s)⁻¹ :=
      mul_pos_of_pos (by grind) hinv
    grind
  have hcancel : ((nu + (2 : F)⁻¹) + s) * ((nu + (2 : F)⁻¹) + s)⁻¹ = 1 :=
    Field.mul_inv_cancel (ne_zero_of_pos hden)
  have hdiv : x / ((nu + (2 : F)⁻¹) + s) = x * ((nu + (2 : F)⁻¹) + s)⁻¹ := Field.div_eq_mul_inv _ _
  grind

/-- Theorem 3: Exact calibration identity `1/A(nu,x) - A(nu,x) = (2*nu + 1)/x`. -/
theorem amos_exact_calibration {nu x s : F} (hnu : 0 ≤ nu) (hx : 0 < x) (hs : 0 < s)
    (hs_sq : s * s = (nu + (2 : F)⁻¹) * (nu + (2 : F)⁻¹) + x * x) :
    (amosRHS nu x s)⁻¹ - amosRHS nu x s = (2 * nu + 1) / x := by
  unfold amosRHS
  let a : F := nu + (2 : F)⁻¹
  change (x / (a + s))⁻¹ - x / (a + s) = (2 * nu + 1) / x
  have hhalf : (0 : F) < (2 : F)⁻¹ := inv_pos_of_pos two_pos
  have ha : 0 < a := by grind
  have hden : 0 < a + s := by grind
  have h2a : 2 * a = 2 * nu + 1 := by
    have h2inv : (2 : F) * (2 : F)⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos two_pos)
    grind
  have hx_ne : x ≠ 0 := ne_zero_of_pos hx
  have hden_ne : a + s ≠ 0 := ne_zero_of_pos hden
  have hU_inv : (x / (a + s))⁻¹ = (a + s) / x := by
    have h1 : x / (a + s) = x * (a + s)⁻¹ := Field.div_eq_mul_inv _ _
    have h2 : (a + s) / x = (a + s) * x⁻¹ := Field.div_eq_mul_inv _ _
    have hprod : (x * (a + s)⁻¹) * ((a + s) * x⁻¹) = 1 := by
      have hc1 : x * x⁻¹ = 1 := Field.mul_inv_cancel hx_ne
      have hc2 : (a + s)⁻¹ * (a + s) = 1 := Field.inv_mul_cancel hden_ne
      grind
    have hne : x * (a + s)⁻¹ ≠ 0 := by
      intro hz
      have : (x * (a + s)⁻¹) * ((a + s) * x⁻¹) = 0 := by rw [hz]; grind
      have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
      grind
    have hleft : (x * (a + s)⁻¹)⁻¹ * (x * (a + s)⁻¹) = 1 := Field.inv_mul_cancel hne
    rw [h1, h2]
    grind
  rw [hU_inv]
  have hd1 : (a + s) / x = (a + s) * x⁻¹ := Field.div_eq_mul_inv _ _
  have hd2 : x / (a + s) = x * (a + s)⁻¹ := Field.div_eq_mul_inv _ _
  have hd3 : (2 * nu + 1) / x = (2 * nu + 1) * x⁻¹ := Field.div_eq_mul_inv _ _
  rw [hd1, hd2, hd3]
  have hcx : x * x⁻¹ = 1 := Field.mul_inv_cancel hx_ne
  have hcd : (a + s) * (a + s)⁻¹ = 1 := Field.mul_inv_cancel hden_ne
  have hkey : (a + s) * (a + s) - x * x = 2 * a * (a + s) := by grind
  have hmul_eq : ((a + s) * x⁻¹ - x * (a + s)⁻¹) * (x * (a + s)) =
      ((2 * nu + 1) * x⁻¹) * (x * (a + s)) := by
    have hL : ((a + s) * x⁻¹ - x * (a + s)⁻¹) * (x * (a + s)) = (a + s) * (a + s) - x * x := by grind
    have hR : ((2 * nu + 1) * x⁻¹) * (x * (a + s)) = (2 * nu + 1) * (a + s) := by grind
    grind
  have hxd_pos : 0 < x * (a + s) := mul_pos_of_pos hx hden
  have hxd_inv : (x * (a + s)) * (x * (a + s))⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos hxd_pos)
  grind

/-- Theorem 4: Exact rationalized slack identity `sigma(nu, x, r) = (A - r) * (1 + (r*A)^(-1))`. -/
theorem slack_rationalized_identity {nu x s r : F} (hnu : 0 ≤ nu) (hx : 0 < x) (hs : 0 < s)
    (hs_sq : s * s = (nu + (2 : F)⁻¹) * (nu + (2 : F)⁻¹) + x * x) (hr : 0 < r) :
    calibSlack nu x r =
      (amosRHS nu x s - r) * (1 + (r * amosRHS nu x s)⁻¹) := by
  unfold calibSlack
  have hcal := amos_exact_calibration hnu hx hs hs_sq
  rw [← hcal]
  let U : F := amosRHS nu x s
  change r⁻¹ - r - (U⁻¹ - U) = (U - r) * (1 + (r * U)⁻¹)
  have hU : 0 < U := amosRHS_pos hnu hx hs
  have hr_ne : r ≠ 0 := ne_zero_of_pos hr
  have hU_ne : U ≠ 0 := ne_zero_of_pos hU
  have hrU_pos : 0 < r * U := mul_pos_of_pos hr hU
  have h1 : r * r⁻¹ = 1 := Field.mul_inv_cancel hr_ne
  have h2 : U * U⁻¹ = 1 := Field.mul_inv_cancel hU_ne
  have h3 : (r * U) * (r * U)⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos hrU_pos)
  have hprod : (r⁻¹ - U⁻¹) * (r * U) = U - r := by grind
  have hinv_diff : r⁻¹ - U⁻¹ = (U - r) * (r * U)⁻¹ := by grind
  grind

/-- Theorem 5: Bidirectional equivalence `AmosBound nu x s r ↔ calibSlack nu x r > 0` for `r > 0`. -/
theorem amos_calibration_iff {nu x s r : F} (hnu : 0 ≤ nu) (hx : 0 < x) (hs : 0 < s)
    (hs_sq : s * s = (nu + (2 : F)⁻¹) * (nu + (2 : F)⁻¹) + x * x) (hr : 0 < r) :
    AmosBound nu x s r ↔ 0 < calibSlack nu x r := by
  rw [slack_rationalized_identity hnu hx hs hs_sq hr]
  unfold AmosBound
  have hU : 0 < amosRHS nu x s := amosRHS_pos hnu hx hs
  have hfac : 0 < 1 + (r * amosRHS nu x s)⁻¹ := by
    have hinv := inv_pos_of_pos (mul_pos_of_pos hr hU)
    have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
    grind
  constructor
  · intro hlt
    exact mul_pos_of_pos (by grind) hfac
  · intro hpos
    apply Classical.byContradiction
    intro hge
    have hle : amosRHS nu x s - r ≤ 0 := by grind
    have hprod : (amosRHS nu x s - r) * (1 + (r * amosRHS nu x s)⁻¹) ≤ 0 := by
      have hnonpos := OrderedRing.mul_le_mul_of_nonneg_right hle (by grind : 0 ≤ 1 + (r * amosRHS nu x s)⁻¹)
      grind
    grind

/-- Theorem 6: Amos smallness `r < x / (2*nu + 1)` from `AmosBound`. -/
theorem amos_smallness {nu x s r : F} (hnu : 0 ≤ nu) (hx : 0 < x) (hs : 0 < s)
    (hs_sq : s * s = (nu + (2 : F)⁻¹) * (nu + (2 : F)⁻¹) + x * x)
    (hr : 0 < r) (hAmos : AmosBound nu x s r) :
    r < x / (2 * nu + 1) := by
  have hsig : 0 < calibSlack nu x r := (amos_calibration_iff hnu hx hs hs_sq hr).mp hAmos
  unfold calibSlack at hsig
  have h1 : (2 * nu + 1) / x < r⁻¹ := by grind
  have h2n1 : 0 < 2 * nu + 1 := by
    have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
    grind
  have hcx : x * x⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos hx)
  have hcr : r * r⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos hr)
  have hc2 : (2 * nu + 1) * (2 * nu + 1)⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos h2n1)
  have hd1 : (2 * nu + 1) / x = (2 * nu + 1) * x⁻¹ := Field.div_eq_mul_inv _ _
  have hd2 : x / (2 * nu + 1) = x * (2 * nu + 1)⁻¹ := Field.div_eq_mul_inv _ _
  rw [hd1] at h1
  rw [hd2]
  have hpos_fac : 0 < r * x * (2 * nu + 1)⁻¹ :=
    mul_pos_of_pos (mul_pos_of_pos hr hx) (inv_pos_of_pos h2n1)
  have hmul : 0 < (r⁻¹ - (2 * nu + 1) * x⁻¹) * (r * x * (2 * nu + 1)⁻¹) :=
    mul_pos_of_pos (by grind) hpos_fac
  have hsimp : (r⁻¹ - (2 * nu + 1) * x⁻¹) * (r * x * (2 * nu + 1)⁻¹) = x * (2 * nu + 1)⁻¹ - r := by
    grind
  rw [hsimp] at hmul
  grind

/-- Theorem 7: Quantitative slack-to-margin upper bound `A - r < (A^2 / (1 + A^2)) * sigma`. -/
theorem slack_gap_upper_bound {nu x s r : F} (hnu : 0 ≤ nu) (hx : 0 < x) (hs : 0 < s)
    (hs_sq : s * s = (nu + (2 : F)⁻¹) * (nu + (2 : F)⁻¹) + x * x)
    (hr : 0 < r) (hAmos : AmosBound nu x s r) :
    amosRHS nu x s - r <
      ((amosRHS nu x s * amosRHS nu x s) / (1 + amosRHS nu x s * amosRHS nu x s)) *
        calibSlack nu x r := by
  let U : F := amosRHS nu x s
  change U - r < ((U * U) / (1 + U * U)) * calibSlack nu x r
  have hU : 0 < U := amosRHS_pos hnu hx hs
  have hU2 : 0 < U * U := mul_pos_of_pos hU hU
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have h1U2 : 0 < 1 + U * U := by grind
  have hsid : calibSlack nu x r = (U - r) * (1 + (r * U)⁻¹) :=
    slack_rationalized_identity hnu hx hs hs_sq hr
  rw [hsid]
  have hlt : r < U := hAmos
  have hU_r : 0 < U - r := by grind
  have hrU : 0 < r * U := mul_pos_of_pos hr hU
  have hrU_lt : r * U < U * U := by
    have hd : 0 < (U - r) * U := mul_pos_of_pos hU_r hU
    grind
  have hinv_gt : (U * U)⁻¹ < (r * U)⁻¹ := by
    have hdiff : 0 < (U * U - r * U) * ((U * U)⁻¹ * (r * U)⁻¹) :=
      mul_pos_of_pos (by grind) (mul_pos_of_pos (inv_pos_of_pos hU2) (inv_pos_of_pos hrU))
    have hc1 : (U * U) * (U * U)⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos hU2)
    have hc2 : (r * U) * (r * U)⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos hrU)
    have hsimp : (U * U - r * U) * ((U * U)⁻¹ * (r * U)⁻¹) = (r * U)⁻¹ - (U * U)⁻¹ := by grind
    rw [hsimp] at hdiff
    grind
  have hcoef : 0 < (U * U) / (1 + U * U) := div_pos_of_pos hU2 h1U2
  have hd : (U * U) / (1 + U * U) = (U * U) * (1 + U * U)⁻¹ := Field.div_eq_mul_inv _ _
  have hc1 : (1 + U * U) * (1 + U * U)⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos h1U2)
  have hc2 : (U * U) * (U * U)⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos hU2)
  have hprod_one : ((U * U) / (1 + U * U)) * (1 + (U * U)⁻¹) = 1 := by
    rw [hd]; grind
  have hstep : 0 < ((U * U) / (1 + U * U)) * ((U - r) * ((r * U)⁻¹ - (U * U)⁻¹)) :=
    mul_pos_of_pos hcoef (mul_pos_of_pos hU_r (by grind))
  have hdiff_eq : ((U * U) / (1 + U * U)) * ((U - r) * (1 + (r * U)⁻¹)) - (U - r) =
      ((U * U) / (1 + U * U)) * ((U - r) * ((r * U)⁻¹ - (U * U)⁻¹)) := by
    rw [hd] at hprod_one ⊢
    grind
  grind

/-! ### Section 2: Consumer Site 1 — Surface-Expansion `phi`-Monotonicity -/

/-- Explicit surface-expansion sequence `phi_m`. -/
def phiVal (m R0 R1 : F) : F := ((m - 1) / (R0 * R0) + (m + 1) * (R1 * R1)) / m

/-- Explicit next-order surface-expansion sequence `phi_{m+1}` (explicitly stated, resolving v1). -/
def phiNext (m R1 R2 : F) : F := (m / (R1 * R1) + (m + 2) * (R2 * R2)) / (m + 1)

/-- Theorem 8: Exact positive-quadratic calibration-slack identity for `phi_{m+1} - phi_m`. -/
theorem phi_step_exact_quadratic {m b R0 R1 R2 : F}
    (hm : 1 ≤ m) (hb : 0 < b) (hR0 : 0 < R0) (hR1 : 0 < R1)
    (hrec0 : R0⁻¹ = R1 + 2 * m / b)
    (hrec2 : R2 = R1⁻¹ - 2 * (m + 1) / b) :
    phiNext m R1 R2 - phiVal m R0 R1 =
      2 * (calibSlack m b R1 * calibSlack m b R1)
      + 4 * (R1 + (m - 1) / b) * calibSlack m b R1
      + 2 * (2 * m + 1) / (b * b) := by
  unfold phiNext phiVal calibSlack
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have hm_pos : 0 < m := by grind
  have hm1_pos : 0 < m + 1 := by grind
  have hm_ne : m ≠ 0 := ne_zero_of_pos hm_pos
  have hm1_ne : m + 1 ≠ 0 := ne_zero_of_pos hm1_pos
  have hb_ne : b ≠ 0 := ne_zero_of_pos hb
  have hb2_ne : b * b ≠ 0 := ne_zero_of_pos (mul_pos_of_pos hb hb)
  have hR0_ne : R0 ≠ 0 := ne_zero_of_pos hR0
  have hR1_ne : R1 ≠ 0 := ne_zero_of_pos hR1
  have hR02_ne : R0 * R0 ≠ 0 := ne_zero_of_pos (mul_pos_of_pos hR0 hR0)
  have hR12_ne : R1 * R1 ≠ 0 := ne_zero_of_pos (mul_pos_of_pos hR1 hR1)
  have hinvR0sq : (R0 * R0)⁻¹ = R0⁻¹ * R0⁻¹ := by
    have hc : (R0 * R0) * (R0 * R0)⁻¹ = 1 := Field.mul_inv_cancel hR02_ne
    have hcr : R0 * R0⁻¹ = 1 := Field.mul_inv_cancel hR0_ne
    have : (R0 * R0) * (R0⁻¹ * R0⁻¹) = 1 := by grind
    grind
  have hinvR1sq : (R1 * R1)⁻¹ = R1⁻¹ * R1⁻¹ := by
    have hc : (R1 * R1) * (R1 * R1)⁻¹ = 1 := Field.mul_inv_cancel hR12_ne
    have hcr : R1 * R1⁻¹ = 1 := Field.mul_inv_cancel hR1_ne
    have : (R1 * R1) * (R1⁻¹ * R1⁻¹) = 1 := by grind
    grind
  have hinvbsq : (b * b)⁻¹ = b⁻¹ * b⁻¹ := by
    have hc : (b * b) * (b * b)⁻¹ = 1 := Field.mul_inv_cancel hb2_ne
    have hcb : b * b⁻¹ = 1 := Field.mul_inv_cancel hb_ne
    have : (b * b) * (b⁻¹ * b⁻¹) = 1 := by grind
    grind
  simp only [Field.div_eq_mul_inv] at hrec0 hrec2 ⊢
  rw [hinvR0sq, hinvR1sq, hinvbsq, hrec0, hrec2]
  have hcm : m * m⁻¹ = 1 := Field.mul_inv_cancel hm_ne
  have hcm1 : (m + 1) * (m + 1)⁻¹ = 1 := Field.mul_inv_cancel hm1_ne
  have hcr1 : R1 * R1⁻¹ = 1 := Field.mul_inv_cancel hR1_ne
  have hcb : b * b⁻¹ = 1 := Field.mul_inv_cancel hb_ne
  have hphi_m : ((m - 1) * ((R1 + 2 * m * b⁻¹) * (R1 + 2 * m * b⁻¹)) + (m + 1) * (R1 * R1)) * m⁻¹ =
      2 * (R1 * R1) + 4 * (m - 1) * R1 * b⁻¹ + 4 * m * (m - 1) * (b⁻¹ * b⁻¹) := by
    have h1 : (m - 1) * ((R1 + 2 * m * b⁻¹) * (R1 + 2 * m * b⁻¹)) + (m + 1) * (R1 * R1) =
        m * (2 * (R1 * R1) + 4 * (m - 1) * R1 * b⁻¹ + 4 * m * (m - 1) * (b⁻¹ * b⁻¹)) := by grind
    rw [h1]; grind
  have hphi_mp1 : (m * (R1⁻¹ * R1⁻¹) + (m + 2) * ((R1⁻¹ - 2 * (m + 1) * b⁻¹) * (R1⁻¹ - 2 * (m + 1) * b⁻¹))) * (m + 1)⁻¹ =
      2 * (R1⁻¹ * R1⁻¹) - 4 * (m + 2) * R1⁻¹ * b⁻¹ + 4 * (m + 1) * (m + 2) * (b⁻¹ * b⁻¹) := by
    have h2 : m * (R1⁻¹ * R1⁻¹) + (m + 2) * ((R1⁻¹ - 2 * (m + 1) * b⁻¹) * (R1⁻¹ - 2 * (m + 1) * b⁻¹)) =
        (m + 1) * (2 * (R1⁻¹ * R1⁻¹) - 4 * (m + 2) * R1⁻¹ * b⁻¹ + 4 * (m + 1) * (m + 2) * (b⁻¹ * b⁻¹)) := by grind
    rw [h2]; grind
  rw [hphi_m, hphi_mp1]
  grind

/-- Theorem 9: Quantitative Site-1 floor `phi_{m+1} - phi_m > 2*(2*m+1)/b^2` under `AmosBound`. -/
theorem phi_step_quantitative_floor {m b s R0 R1 R2 : F}
    (hm : 1 ≤ m) (hb : 0 < b) (hs : 0 < s)
    (hs_sq : s * s = (m + (2 : F)⁻¹) * (m + (2 : F)⁻¹) + b * b)
    (hR0 : 0 < R0) (hR1 : 0 < R1)
    (hrec0 : R0⁻¹ = R1 + 2 * m / b)
    (hrec2 : R2 = R1⁻¹ - 2 * (m + 1) / b)
    (hAmos : AmosBound m b s R1) :
    2 * (2 * m + 1) / (b * b) < phiNext m R1 R2 - phiVal m R0 R1 := by
  rw [phi_step_exact_quadratic hm hb hR0 hR1 hrec0 hrec2]
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have hsig : 0 < calibSlack m b R1 :=
    (amos_calibration_iff (by grind : 0 ≤ m) hb hs hs_sq hR1).mp hAmos
  have hsq : 0 < calibSlack m b R1 * calibSlack m b R1 := mul_pos_of_pos hsig hsig
  have hlin_coef : 0 < R1 + (m - 1) / b := by
    have hdiv_nn : 0 ≤ (m - 1) / b := by
      rw [Field.div_eq_mul_inv]
      exact OrderedRing.mul_nonneg (by grind) (by have := inv_pos_of_pos hb; grind)
    grind
  have hlin : 0 < 4 * (R1 + (m - 1) / b) * calibSlack m b R1 :=
    mul_pos_of_pos (mul_pos_of_pos (by grind : (0 : F) < 4) hlin_coef) hsig
  have hquad : 0 < 2 * (calibSlack m b R1 * calibSlack m b R1) := mul_pos_of_pos two_pos hsq
  grind

/-- Theorem 10: Even at the exact Amos boundary `R1 = A(m, b)` (`sigma = 0`), `phi_{m+1} - phi_m > 0`. -/
theorem phi_step_strict_at_boundary {m b s R0 R2 : F}
    (hm : 1 ≤ m) (hb : 0 < b) (hs : 0 < s)
    (hs_sq : s * s = (m + (2 : F)⁻¹) * (m + (2 : F)⁻¹) + b * b)
    (hR0 : 0 < R0)
    (hrec0 : R0⁻¹ = amosRHS m b s + 2 * m / b)
    (hrec2 : R2 = (amosRHS m b s)⁻¹ - 2 * (m + 1) / b) :
    phiNext m (amosRHS m b s) R2 - phiVal m R0 (amosRHS m b s) = 2 * (2 * m + 1) / (b * b) ∧
    0 < phiNext m (amosRHS m b s) R2 - phiVal m R0 (amosRHS m b s) := by
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have hU : 0 < amosRHS m b s := amosRHS_pos (by grind) hb hs
  have hq := phi_step_exact_quadratic hm hb hR0 hU hrec0 hrec2
  have hcal := amos_exact_calibration (by grind : 0 ≤ m) hb hs hs_sq
  have hsig0 : calibSlack m b (amosRHS m b s) = 0 := by
    unfold calibSlack; grind
  rw [hsig0] at hq
  have heq : phiNext m (amosRHS m b s) R2 - phiVal m R0 (amosRHS m b s) = 2 * (2 * m + 1) / (b * b) := by
    grind
  refine ⟨heq, ?_⟩
  rw [heq]
  exact div_pos_of_pos (mul_pos_of_pos two_pos (by grind)) (mul_pos_of_pos hb hb)

/-- Theorem 11: Multi-step telescoping floor `phi(m+N) - phi(m) > 2*N*(2*m + N)/b^2` for `N >= 1`. -/
theorem phi_step_telescoping_floor {m b : F} (phi : Nat → F) :
    ∀ N : Nat,
      (∀ j : Nat, j < N → 2 * (2 * (m + nc j) + 1) / (b * b) < phi (j + 1) - phi j) →
      (N > 0 → 2 * nc N * (2 * m + nc N) / (b * b) < phi N - phi 0) := by
  intro N
  induction N with
  | zero => intro _ h0; cases h0
  | succ k ih =>
    intro hstep _
    have hlast := hstep k (Nat.lt_succ_self k)
    cases k with
    | zero =>
      change 2 * (0 + 1) * (2 * m + (0 + 1)) / (b * b) < phi 1 - phi 0
      change 2 * (2 * (m + 0) + 1) / (b * b) < phi 1 - phi 0 at hlast
      simp only [Field.div_eq_mul_inv] at hlast ⊢
      grind
    | succ j =>
      have hprev := ih (fun i hi => hstep i (Nat.lt_trans hi (Nat.lt_succ_self _))) (Nat.succ_pos j)
      have hsum : 2 * nc (j + 1 + 1) * (2 * m + nc (j + 1 + 1)) / (b * b) =
          2 * nc (j + 1) * (2 * m + nc (j + 1)) / (b * b) +
          2 * (2 * (m + nc (j + 1)) + 1) / (b * b) := by
        change 2 * (nc (j + 1) + 1) * (2 * m + (nc (j + 1) + 1)) / (b * b) = _
        simp only [Field.div_eq_mul_inv]
        grind
      grind

/-! ### Section 3: Consumer Site 2 — Feynman-Hellmann Unit-Step Log-Derivative Monotonicity -/

/-- Theorem 12: Exact identity connecting the log-derivative step, unit-step difference, and `calibSlack`. -/
theorem unit_step_slack_identity {nu x I0 I1 I2 : F}
    (hI0 : 0 < I0) (hI1 : 0 < I1)
    (hrec : I0 - I2 = (2 * (nu + 1) / x) * I1) :
    (I2 / I1 + (nu + 1) / x) - (I1 / I0 + nu / x) = calibSlack nu x (I1 / I0) ∧
    (1 / x) - (I1 / I0 - I2 / I1) = calibSlack nu x (I1 / I0) := by
  unfold calibSlack
  have hI0_ne : I0 ≠ 0 := ne_zero_of_pos hI0
  have hI1_ne : I1 ≠ 0 := ne_zero_of_pos hI1
  have hr0_inv : (I1 / I0)⁻¹ = I0 / I1 := by
    simp only [Field.div_eq_mul_inv]
    have hprod : (I1 * I0⁻¹) * (I0 * I1⁻¹) = 1 := by
      have c0 : I0⁻¹ * I0 = 1 := Field.inv_mul_cancel hI0_ne
      have c1 : I1 * I1⁻¹ = 1 := Field.mul_inv_cancel hI1_ne
      grind
    have hne : I1 * I0⁻¹ ≠ 0 := by
      intro hz; rw [hz] at hprod
      have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
      grind
    have hleft : (I1 * I0⁻¹)⁻¹ * (I1 * I0⁻¹) = 1 := Field.inv_mul_cancel hne
    grind
  rw [hr0_inv]
  simp only [Field.div_eq_mul_inv] at hrec ⊢
  have c1 : I1 * I1⁻¹ = 1 := Field.mul_inv_cancel hI1_ne
  have hratio : I2 * I1⁻¹ = I0 * I1⁻¹ - 2 * (nu + 1) * x⁻¹ := by
    have hmul : (I0 - I2) * I1⁻¹ = (2 * (nu + 1) * x⁻¹ * I1) * I1⁻¹ := by rw [hrec]
    grind
  constructor <;> grind

/-- Theorem 13: Exact iff equivalence `r0 - r1 < 1/x ↔ AmosBound nu x s r0`. -/
theorem unit_step_iff_amos {nu x s I0 I1 I2 : F}
    (hnu : 0 ≤ nu) (hx : 0 < x) (hs : 0 < s)
    (hs_sq : s * s = (nu + (2 : F)⁻¹) * (nu + (2 : F)⁻¹) + x * x)
    (hI0 : 0 < I0) (hI1 : 0 < I1)
    (hrec : I0 - I2 = (2 * (nu + 1) / x) * I1) :
    (I1 / I0 - I2 / I1 < 1 / x) ↔ AmosBound nu x s (I1 / I0) := by
  have ⟨_, h2⟩ := unit_step_slack_identity hI0 hI1 hrec
  have hr0 : 0 < I1 / I0 := div_pos_of_pos hI1 hI0
  have hiff := amos_calibration_iff hnu hx hs hs_sq hr0
  constructor
  · intro hlt
    exact hiff.mpr (by grind)
  · intro hA
    have hpos := hiff.mp hA
    grind

/-- Theorem 14: Strict order-monotonicity of `(log I_nu)' = rho_nu + nu/x` under `AmosBound`. -/
theorem logderiv_unit_step_increase {nu x s I0 I1 I2 : F}
    (hnu : 0 ≤ nu) (hx : 0 < x) (hs : 0 < s)
    (hs_sq : s * s = (nu + (2 : F)⁻¹) * (nu + (2 : F)⁻¹) + x * x)
    (hI0 : 0 < I0) (hI1 : 0 < I1)
    (hrec : I0 - I2 = (2 * (nu + 1) / x) * I1)
    (hAmos : AmosBound nu x s (I1 / I0)) :
    I1 / I0 + nu / x < I2 / I1 + (nu + 1) / x := by
  have ⟨h1, _⟩ := unit_step_slack_identity hI0 hI1 hrec
  have hr0 : 0 < I1 / I0 := div_pos_of_pos hI1 hI0
  have hpos := (amos_calibration_iff hnu hx hs hs_sq hr0).mp hAmos
  grind

/-- Finite sum helper over `0 .. k-1`. -/
def finSum (f : Nat → F) : Nat → F
  | 0 => 0
  | k + 1 => finSum f k + f k

/-- Theorem 15: Multi-step log-derivative telescoping `L_k - L_0 = sum_{j<k} sigma_j > 0`. -/
theorem logderiv_multistep_telescope (L sigma : Nat → F) :
    ∀ k : Nat,
      (∀ j : Nat, j < k → L (j + 1) - L j = sigma j ∧ 0 < sigma j) →
      L k - L 0 = finSum sigma k ∧ (k > 0 → L 0 < L k) := by
  intro k
  induction k with
  | zero =>
    intro _; refine ⟨by unfold finSum; grind, fun h => by cases h⟩
  | succ n ih =>
    intro h
    have ⟨heq_n, hlt_n⟩ := ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n)))
    have ⟨hlast_eq, hlast_pos⟩ := h n (Nat.lt_succ_self n)
    refine ⟨?_, ?_⟩
    · change L (n + 1) - L 0 = finSum sigma n + sigma n
      grind
    · intro _
      cases n with
      | zero => grind
      | succ m =>
        have hprev := hlt_n (Nat.succ_pos m)
        grind

/-! ### Section 4: Consumer Site 3 — 2D Lattice-Gauge Mean Plaquette & String-Tension Calculus -/

/-- Theorem 16: Riccati-slack factorization `1 - ((2*nu+1)/beta)*r - r^2 = r * calibSlack nu beta r`. -/
theorem riccati_slack_unification {nu beta r : F} (hr : 0 < r) :
    1 - ((2 * nu + 1) / beta) * r - r * r = r * calibSlack nu beta r := by
  unfold calibSlack
  have hcr : r * r⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos hr)
  grind

/-- Theorem 17: Plaquette susceptibility `chi = rho' > 0` and string-tension decay `rho'/rho = sigma > 0`. -/
theorem plaquette_susceptibility_pos {nu beta s r r' : F}
    (hnu : 0 ≤ nu) (hbeta : 0 < beta) (hs : 0 < s)
    (hs_sq : s * s = (nu + (2 : F)⁻¹) * (nu + (2 : F)⁻¹) + beta * beta)
    (hr : 0 < r) (hric : r' = 1 - ((2 * nu + 1) / beta) * r - r * r)
    (hAmos : AmosBound nu beta s r) :
    0 < r' ∧ r' / r = calibSlack nu beta r ∧ 0 < r' / r := by
  have hfac := riccati_slack_unification (nu := nu) (beta := beta) hr
  have hsig : 0 < calibSlack nu beta r :=
    (amos_calibration_iff hnu hbeta hs hs_sq hr).mp hAmos
  have hr'eq : r' = r * calibSlack nu beta r := by grind
  have hpos : 0 < r' := by rw [hr'eq]; exact mul_pos_of_pos hr hsig
  have hdiv : r' / r = calibSlack nu beta r := by
    rw [hr'eq, Field.div_eq_mul_inv]
    have hc : r * r⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos hr)
    grind
  exact ⟨hpos, hdiv, by rw [hdiv]; exact hsig⟩

/-- Theorem 18: Site 2 / Site 3 exact unification `rho'/rho = (log I_{nu+1})' - (log I_nu)' = sigma`. -/
theorem site2_site3_unification {nu beta I0 I1 I2 r' : F}
    (hI0 : 0 < I0) (hI1 : 0 < I1)
    (hrec : I0 - I2 = (2 * (nu + 1) / beta) * I1)
    (hric : r' = 1 - ((2 * nu + 1) / beta) * (I1 / I0) - (I1 / I0) * (I1 / I0)) :
    r' / (I1 / I0) = (I2 / I1 + (nu + 1) / beta) - (I1 / I0 + nu / beta) := by
  have hr0 : 0 < I1 / I0 := div_pos_of_pos hI1 hI0
  have hfac := riccati_slack_unification (nu := nu) (beta := beta) hr0
  have ⟨hsite2, _⟩ := unit_step_slack_identity hI0 hI1 hrec
  have hr'eq : r' = (I1 / I0) * calibSlack nu beta (I1 / I0) := by grind
  have hdiv : r' / (I1 / I0) = calibSlack nu beta (I1 / I0) := by
    rw [hr'eq, Field.div_eq_mul_inv]
    have hc : (I1 / I0) * (I1 / I0)⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos hr0)
    grind
  grind

/-- Theorem 19: Algebraic arsinh identity `(A^(-1) - A)/2 = (nu + 1/2)/beta` and `A^(-1) = (a + s)/beta`. -/
theorem amos_reciprocal_arsinh_identity {nu beta s : F}
    (hnu : 0 ≤ nu) (hbeta : 0 < beta) (hs : 0 < s)
    (hs_sq : s * s = (nu + (2 : F)⁻¹) * (nu + (2 : F)⁻¹) + beta * beta) :
    ((amosRHS nu beta s)⁻¹ - amosRHS nu beta s) / 2 = (nu + (2 : F)⁻¹) / beta ∧
    (amosRHS nu beta s)⁻¹ = ((nu + (2 : F)⁻¹) + s) / beta := by
  have hcal := amos_exact_calibration hnu hbeta hs hs_sq
  have h2ne : (2 : F) ≠ 0 := ne_zero_of_pos two_pos
  have hc2 : (2 : F) * (2 : F)⁻¹ = 1 := Field.mul_inv_cancel h2ne
  have h1 : ((amosRHS nu beta s)⁻¹ - amosRHS nu beta s) / 2 = (nu + (2 : F)⁻¹) / beta := by
    rw [hcal]
    simp only [Field.div_eq_mul_inv]
    grind
  have h2 : (amosRHS nu beta s)⁻¹ = ((nu + (2 : F)⁻¹) + s) / beta := by
    unfold amosRHS
    let d : F := (nu + (2 : F)⁻¹) + s
    change (beta / d)⁻¹ = d / beta
    have hhalf : (0 : F) < (2 : F)⁻¹ := inv_pos_of_pos two_pos
    have hd : 0 < d := by grind
    simp only [Field.div_eq_mul_inv]
    have hc_b : beta * beta⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos hbeta)
    have hc_d : d⁻¹ * d = 1 := Field.inv_mul_cancel (ne_zero_of_pos hd)
    have hprod : (beta * d⁻¹) * (d * beta⁻¹) = 1 := by grind
    have hne : beta * d⁻¹ ≠ 0 := by
      intro hz; rw [hz] at hprod
      have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one; grind
    have hl : (beta * d⁻¹)⁻¹ * (beta * d⁻¹) = 1 := Field.inv_mul_cancel hne
    grind
  exact ⟨h1, h2⟩

/-- Theorem 20: Complete four-barrier strict ordering `V < L* < U* < A` for all `a > 0, beta > 0`. -/
theorem string_tension_sandwich_algebra {a beta sV sL sU sA : F}
    (ha : 0 < a) (hbeta : 0 < beta)
    (hsV : 0 < sV) (hsL : 0 < sL) (hsU : 0 < sU) (hsA : 0 < sA)
    (hV_sq : sV * sV = (a + (2 : F)⁻¹) * (a + (2 : F)⁻¹) + beta * beta)
    (hL_sq : sL * sL = (a + 1) * (a + 1) + beta * beta)
    (hU_sq : sU * sU = a * (a + 1) + beta * beta)
    (hA_sq : sA * sA = a * a + beta * beta) :
    beta / ((a + (2 : F)⁻¹) + sV) < beta / (a + sL) ∧
    beta / (a + sL) < beta / (a + sU) ∧
    beta / (a + sU) < beta / (a + sA) := by
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have hhalf : (0 : F) < (2 : F)⁻¹ := inv_pos_of_pos two_pos
  have hc2 : (2 : F) * (2 : F)⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos two_pos)
  have div_antitone : ∀ d1 d2 : F, 0 < d1 → d1 < d2 → beta / d2 < beta / d1 := by
    intro d1 d2 hd1 hlt
    have hd2 : 0 < d2 := by grind
    simp only [Field.div_eq_mul_inv]
    have hdiff : 0 < beta * (d2 - d1) * (d1⁻¹ * d2⁻¹) :=
      mul_pos_of_pos (mul_pos_of_pos hbeta (by grind))
        (mul_pos_of_pos (inv_pos_of_pos hd1) (inv_pos_of_pos hd2))
    have c1 : d1 * d1⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos hd1)
    have c2 : d2 * d2⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos hd2)
    have hsimp : beta * (d2 - d1) * (d1⁻¹ * d2⁻¹) = beta * d1⁻¹ - beta * d2⁻¹ := by grind
    rw [hsimp] at hdiff
    grind
  have hL_gt_a1 : a + 1 < sL := lt_of_sq_lt (by grind) hsL (by
    have hb2 : 0 < beta * beta := mul_pos_of_pos hbeta hbeta; grind)
  have hV_gt_ah : a + (2 : F)⁻¹ < sV := lt_of_sq_lt (by grind) hsV (by
    have hb2 : 0 < beta * beta := mul_pos_of_pos hbeta hbeta; grind)
  have hsum_LV : 2 * a + 1 + (2 : F)⁻¹ < sL + sV := by grind
  have hdiff_sq : (sL - sV) * (sL + sV) = (2 : F)⁻¹ * (2 * a + 1 + (2 : F)⁻¹) := by grind
  have hsL_sub_sV : sL - sV < (2 : F)⁻¹ := by
    have hrhs : (2 : F)⁻¹ * (2 * a + 1 + (2 : F)⁻¹) < (2 : F)⁻¹ * (sL + sV) := by
      have hmul : 0 < (2 : F)⁻¹ * ((sL + sV) - (2 * a + 1 + (2 : F)⁻¹)) :=
        mul_pos_of_pos hhalf (by grind)
      grind
    apply Classical.byContradiction
    intro hge
    have hle : (2 : F)⁻¹ * (sL + sV) ≤ (sL - sV) * (sL + sV) :=
      OrderedRing.mul_le_mul_of_nonneg_right (by grind) (by grind)
    grind
  have h1 : beta / ((a + (2 : F)⁻¹) + sV) < beta / (a + sL) :=
    div_antitone (a + sL) ((a + (2 : F)⁻¹) + sV) (by grind) (by grind)
  have hsU_lt_sL : sU < sL := lt_of_sq_lt (by grind) hsL (by grind)
  have h2 : beta / (a + sL) < beta / (a + sU) :=
    div_antitone (a + sU) (a + sL) (by grind) (by grind)
  have hsA_lt_sU : sA < sU := lt_of_sq_lt (by grind) hsU (by grind)
  have h3 : beta / (a + sU) < beta / (a + sA) :=
    div_antitone (a + sA) (a + sU) (by grind) (by grind)
  exact ⟨h1, h2, h3⟩

/-- Theorem 21: Representation-convexity ratio sandwich `1 < r0/r1 < 1 + 1/(beta*r1)`. -/
theorem string_tension_convexity_increment {beta r0 r1 : F}
    (hbeta : 0 < beta) (hr1 : 0 < r1)
    (hturan : 0 < r0 - r1) (hstep : r0 - r1 < 1 / beta) :
    1 < r0 / r1 ∧ r0 / r1 < 1 + 1 / (beta * r1) := by
  have hr1_ne : r1 ≠ 0 := ne_zero_of_pos hr1
  have hbr1_pos : 0 < beta * r1 := mul_pos_of_pos hbeta hr1
  have c1 : r1 * r1⁻¹ = 1 := Field.mul_inv_cancel hr1_ne
  have cb : beta * beta⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos hbeta)
  have cbr : (beta * r1) * (beta * r1)⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos hbr1_pos)
  have hinv_prod : (beta * r1)⁻¹ = beta⁻¹ * r1⁻¹ := by
    have : (beta * r1) * (beta⁻¹ * r1⁻¹) = 1 := by grind
    grind
  simp only [Field.div_eq_mul_inv] at hstep ⊢
  rw [hinv_prod]
  have h1 : 1 < r0 * r1⁻¹ := by
    have hd : 0 < (r0 - r1) * r1⁻¹ := mul_pos_of_pos hturan (inv_pos_of_pos hr1)
    grind
  have h2 : r0 * r1⁻¹ < 1 + 1 * (beta⁻¹ * r1⁻¹) := by
    have hd : 0 < (1 * beta⁻¹ - (r0 - r1)) * r1⁻¹ := mul_pos_of_pos (by grind) (inv_pos_of_pos hr1)
    grind
  exact ⟨h1, h2⟩

/-! ### Section 5: Riccati Barrier Defects, Global Slack Envelopes & Four-Corner Log-Convexity -/

/-- Theorem 22: Positivity of the exact Riccati barrier defect numerator for `U_nu^*`. -/
theorem riccati_defect_Ustar_pos {a x S1 : F}
    (ha : 0 < a) (hx : 0 < x) (hS1 : 0 < S1)
    (hS1_sq : S1 * S1 = a * (a + 1) + x * x) :
    let U := x / (a + S1)
    (a * S1 + a * (a + 1)) / (S1 * (a + S1) * (a + S1)) - (1 - (2 * a / x) * U - U * U) =
      (a * (a + 1)) / (S1 * (a + S1) * (a + S1)) ∧
    0 < (a * (a + 1)) / (S1 * (a + S1) * (a + S1)) := by
  intro U
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have haS : 0 < a + S1 := by grind
  have hden : 0 < S1 * (a + S1) * (a + S1) := mul_pos_of_pos (mul_pos_of_pos hS1 haS) haS
  have hx_ne : x ≠ 0 := ne_zero_of_pos hx
  have hS1_ne : S1 ≠ 0 := ne_zero_of_pos hS1
  have haS_ne : a + S1 ≠ 0 := ne_zero_of_pos haS
  have hden_ne : S1 * (a + S1) * (a + S1) ≠ 0 := ne_zero_of_pos hden
  have hinv_den : (S1 * (a + S1) * (a + S1))⁻¹ = S1⁻¹ * (a + S1)⁻¹ * (a + S1)⁻¹ := by
    have cS : S1 * S1⁻¹ = 1 := Field.mul_inv_cancel hS1_ne
    have cA : (a + S1) * (a + S1)⁻¹ = 1 := Field.mul_inv_cancel haS_ne
    have cD : (S1 * (a + S1) * (a + S1)) * (S1 * (a + S1) * (a + S1))⁻¹ = 1 := Field.mul_inv_cancel hden_ne
    have : (S1 * (a + S1) * (a + S1)) * (S1⁻¹ * (a + S1)⁻¹ * (a + S1)⁻¹) = 1 := by grind
    grind
  have heq : (a * S1 + a * (a + 1)) / (S1 * (a + S1) * (a + S1)) - (1 - (2 * a / x) * U - U * U) =
      (a * (a + 1)) / (S1 * (a + S1) * (a + S1)) := by
    simp only [U, Field.div_eq_mul_inv]
    rw [hinv_den]
    have cx : x * x⁻¹ = 1 := Field.mul_inv_cancel hx_ne
    have cS : S1 * S1⁻¹ = 1 := Field.mul_inv_cancel hS1_ne
    have cA : (a + S1) * (a + S1)⁻¹ = 1 := Field.mul_inv_cancel haS_ne
    have hric_simp : 1 - 2 * a * x⁻¹ * (x * (a + S1)⁻¹) - (x * (a + S1)⁻¹) * (x * (a + S1)⁻¹) =
        a * (a + S1)⁻¹ * (a + S1)⁻¹ := by
      have hnum : (a + S1) * (a + S1) - 2 * a * (a + S1) - x * x = a := by grind
      grind
    rw [hric_simp]
    grind
  refine ⟨heq, div_pos_of_pos (mul_pos_of_pos ha (by grind)) hden⟩

/-- Theorem 23: Negativity of the exact Riccati barrier defect for `L_nu^*`. -/
theorem riccati_defect_Lstar_neg {a x S2 : F}
    (ha : 0 < a) (hx : 0 < x) (hS2 : 0 < S2)
    (hS2_sq : S2 * S2 = (a + 1) * (a + 1) + x * x) :
    let L := x / (a + S2)
    (a * S2 + (a + 1) * (a + 1)) / (S2 * (a + S2) * (a + S2)) - (1 - (2 * a / x) * L - L * L) =
      -((a + 1) * (S2 - (a + 1))) / (S2 * (a + S2) * (a + S2)) ∧
    -((a + 1) * (S2 - (a + 1))) / (S2 * (a + S2) * (a + S2)) < 0 := by
  intro L
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have haS : 0 < a + S2 := by grind
  have hden : 0 < S2 * (a + S2) * (a + S2) := mul_pos_of_pos (mul_pos_of_pos hS2 haS) haS
  have hx_ne : x ≠ 0 := ne_zero_of_pos hx
  have hS2_ne : S2 ≠ 0 := ne_zero_of_pos hS2
  have haS_ne : a + S2 ≠ 0 := ne_zero_of_pos haS
  have hden_ne : S2 * (a + S2) * (a + S2) ≠ 0 := ne_zero_of_pos hden
  have hinv_den : (S2 * (a + S2) * (a + S2))⁻¹ = S2⁻¹ * (a + S2)⁻¹ * (a + S2)⁻¹ := by
    have cS : S2 * S2⁻¹ = 1 := Field.mul_inv_cancel hS2_ne
    have cA : (a + S2) * (a + S2)⁻¹ = 1 := Field.mul_inv_cancel haS_ne
    have cD : (S2 * (a + S2) * (a + S2)) * (S2 * (a + S2) * (a + S2))⁻¹ = 1 := Field.mul_inv_cancel hden_ne
    have : (S2 * (a + S2) * (a + S2)) * (S2⁻¹ * (a + S2)⁻¹ * (a + S2)⁻¹) = 1 := by grind
    grind
  have heq : (a * S2 + (a + 1) * (a + 1)) / (S2 * (a + S2) * (a + S2)) - (1 - (2 * a / x) * L - L * L) =
      -((a + 1) * (S2 - (a + 1))) / (S2 * (a + S2) * (a + S2)) := by
    simp only [L, Field.div_eq_mul_inv]
    rw [hinv_den]
    have cx : x * x⁻¹ = 1 := Field.mul_inv_cancel hx_ne
    have cS : S2 * S2⁻¹ = 1 := Field.mul_inv_cancel hS2_ne
    have cA : (a + S2) * (a + S2)⁻¹ = 1 := Field.mul_inv_cancel haS_ne
    have hric_simp : 1 - 2 * a * x⁻¹ * (x * (a + S2)⁻¹) - (x * (a + S2)⁻¹) * (x * (a + S2)⁻¹) =
        (2 * a + 1) * (a + S2)⁻¹ * (a + S2)⁻¹ := by
      have hnum : (a + S2) * (a + S2) - 2 * a * (a + S2) - x * x = 2 * a + 1 := by grind
      grind
    rw [hric_simp]
    grind
  have hS2_gt : a + 1 < S2 := lt_of_sq_lt (by grind) hS2 (by
    have hx2 : 0 < x * x := mul_pos_of_pos hx hx; grind)
  have hpos_num : 0 < (a + 1) * (S2 - (a + 1)) := mul_pos_of_pos (by grind) (by grind)
  have hpos_q : 0 < ((a + 1) * (S2 - (a + 1))) / (S2 * (a + S2) * (a + S2)) :=
    div_pos_of_pos hpos_num hden
  have hneg : -((a + 1) * (S2 - (a + 1))) / (S2 * (a + S2) * (a + S2)) =
      -(((a + 1) * (S2 - (a + 1))) / (S2 * (a + S2) * (a + S2))) := by
    simp only [Field.div_eq_mul_inv]; grind
  exact ⟨heq, by rw [hneg]; grind⟩

/-- Theorem 24: Closed-form global slack lower envelope `A(nu,x) - U_nu^*(x)`. -/
theorem slack_lower_envelope_identity {a x S0 S1 : F}
    (ha : 0 < a) (hx : 0 < x) (hS0 : 0 < S0) (hS1 : 0 < S1)
    (hS0_sq : S0 * S0 = a * a + x * x)
    (hS1_sq : S1 * S1 = a * (a + 1) + x * x) :
    x / (a + S0) - x / (a + S1) = a * x / ((a + S0) * (a + S1) * (S0 + S1)) ∧
    0 < a * x / ((a + S0) * (a + S1) * (S0 + S1)) := by
  have hd0 : 0 < a + S0 := by grind
  have hd1 : 0 < a + S1 := by grind
  have hss : 0 < S0 + S1 := by grind
  have hden : 0 < (a + S0) * (a + S1) * (S0 + S1) := mul_pos_of_pos (mul_pos_of_pos hd0 hd1) hss
  have hinv_den : ((a + S0) * (a + S1) * (S0 + S1))⁻¹ = (a + S0)⁻¹ * (a + S1)⁻¹ * (S0 + S1)⁻¹ := by
    have c0 : (a + S0) * (a + S0)⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos hd0)
    have c1 : (a + S1) * (a + S1)⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos hd1)
    have cs : (S0 + S1) * (S0 + S1)⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos hss)
    have cD : ((a + S0) * (a + S1) * (S0 + S1)) * ((a + S0) * (a + S1) * (S0 + S1))⁻¹ = 1 :=
      Field.mul_inv_cancel (ne_zero_of_pos hden)
    have : ((a + S0) * (a + S1) * (S0 + S1)) * ((a + S0)⁻¹ * (a + S1)⁻¹ * (S0 + S1)⁻¹) = 1 := by grind
    grind
  have heq : x / (a + S0) - x / (a + S1) = a * x / ((a + S0) * (a + S1) * (S0 + S1)) := by
    simp only [Field.div_eq_mul_inv]
    rw [hinv_den]
    have c0 : (a + S0) * (a + S0)⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos hd0)
    have c1 : (a + S1) * (a + S1)⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos hd1)
    have cs : (S0 + S1) * (S0 + S1)⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos hss)
    have hdiff : (S1 - S0) * (S0 + S1) = a := by grind
    grind
  exact ⟨heq, div_pos_of_pos (mul_pos_of_pos ha hx) hden⟩

/-- Theorem 25: Zero-calculus small-argument slack lower bound `A(nu,x) - x/(2*nu+2) > 0` for `x^2 < 2*nu+2`. -/
theorem small_x_series_slack_identity {nu x S0 : F}
    (hnu : 0 ≤ nu) (hx : 0 < x) (hS0 : 0 < S0)
    (hS0_sq : S0 * S0 = (nu + (2 : F)⁻¹) * (nu + (2 : F)⁻¹) + x * x)
    (hx_small : x * x < 2 * nu + 2) :
    let a := nu + (2 : F)⁻¹
    amosRHS nu x S0 - x / (2 * nu + 2) =
      x * ((2 * nu + 2) - x * x) / ((2 * nu + 2) * (a + S0) * (a + 1 + S0)) ∧
    0 < x * ((2 * nu + 2) - x * x) / ((2 * nu + 2) * (a + S0) * (a + 1 + S0)) := by
  intro a
  unfold amosRHS
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have hhalf : (0 : F) < (2 : F)⁻¹ := inv_pos_of_pos two_pos
  have hc2 : (2 : F) * (2 : F)⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos two_pos)
  have hd1 : 0 < 2 * nu + 2 := by grind
  have hd2 : 0 < a + S0 := by grind
  have hd3 : 0 < a + 1 + S0 := by grind
  have hden : 0 < (2 * nu + 2) * (a + S0) * (a + 1 + S0) :=
    mul_pos_of_pos (mul_pos_of_pos hd1 hd2) hd3
  have hinv_den : ((2 * nu + 2) * (a + S0) * (a + 1 + S0))⁻¹ =
      (2 * nu + 2)⁻¹ * (a + S0)⁻¹ * (a + 1 + S0)⁻¹ := by
    have c1 : (2 * nu + 2) * (2 * nu + 2)⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos hd1)
    have c2 : (a + S0) * (a + S0)⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos hd2)
    have c3 : (a + 1 + S0) * (a + 1 + S0)⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos hd3)
    have cD : ((2 * nu + 2) * (a + S0) * (a + 1 + S0)) * ((2 * nu + 2) * (a + S0) * (a + 1 + S0))⁻¹ = 1 :=
      Field.mul_inv_cancel (ne_zero_of_pos hden)
    have : ((2 * nu + 2) * (a + S0) * (a + 1 + S0)) * ((2 * nu + 2)⁻¹ * (a + S0)⁻¹ * (a + 1 + S0)⁻¹) = 1 := by grind
    grind
  have heq : x / (a + S0) - x / (2 * nu + 2) =
      x * ((2 * nu + 2) - x * x) / ((2 * nu + 2) * (a + S0) * (a + 1 + S0)) := by
    simp only [Field.div_eq_mul_inv]
    rw [hinv_den]
    have c1 : (2 * nu + 2) * (2 * nu + 2)⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos hd1)
    have c2 : (a + S0) * (a + S0)⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos hd2)
    have c3 : (a + 1 + S0) * (a + 1 + S0)⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos hd3)
    have hdiff : ((a + 1) - S0) * (a + 1 + S0) = (2 * nu + 2) - x * x := by grind
    grind
  exact ⟨heq, div_pos_of_pos (mul_pos_of_pos hx (by grind)) hden⟩

/-- Theorem 26: Midpoint log-convexity preservation under addition (Cauchy-Schwarz core of the
    Four-Corner Global Slack Floor Theorem). -/
theorem cauchy_schwarz_log_convexity_core {p1 p2 pm q1 q2 qm : F}
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hqm : 0 ≤ qm)
    (hp : pm * pm ≤ p1 * p2) (hq : qm * qm ≤ q1 * q2) :
    (pm + qm) * (pm + qm) ≤ (p1 + q1) * (p2 + q2) := by
  have hcs_sq : (2 * (pm * qm)) * (2 * (pm * qm)) ≤ (p1 * q2 + p2 * q1) * (p1 * q2 + p2 * q1) := by
    have hmul1 : (pm * pm) * (qm * qm) ≤ (p1 * p2) * (qm * qm) :=
      OrderedRing.mul_le_mul_of_nonneg_right hp (OrderedRing.mul_nonneg hqm hqm)
    have hmul2 : (p1 * p2) * (qm * qm) ≤ (p1 * p2) * (q1 * q2) :=
      OrderedRing.mul_le_mul_of_nonneg_left hq (OrderedRing.mul_nonneg hp1 hp2)
    have hsq_diff : 0 ≤ (p1 * q2 - p2 * q1) * (p1 * q2 - p2 * q1) := sq_nonneg _
    grind
  have hrhs_nn : 0 ≤ p1 * q2 + p2 * q1 := by
    have h1 := OrderedRing.mul_nonneg hp1 hq2
    have h2 := OrderedRing.mul_nonneg hp2 hq1
    grind
  have hcross : 2 * (pm * qm) ≤ p1 * q2 + p2 * q1 := le_of_sq_le hrhs_nn hcs_sq
  grind

/-! ### Section 6: Integer-Order Power Series Interface & Remainder-Enclosure Soundness -/

/-- Factorial embedded in `F`. -/
def factF : Nat → F
  | 0 => 1
  | n + 1 => nc (n + 1) * factF n

private theorem factF_pos (n : Nat) : (0 : F) < factF n := by
  induction n with
  | zero => exact OrderedRing.zero_lt_one
  | succ k ih => exact mul_pos_of_pos (nc_pos_succ k) ih

/-- Power `a^n` in `F`. -/
def powF (a : F) : Nat → F
  | 0 => 1
  | n + 1 => powF a n * a

omit [Std.LawfulOrderLT F] in
private theorem powF_pos {a : F} (ha : 0 < a) (n : Nat) : 0 < powF a n := by
  induction n with
  | zero => exact OrderedRing.zero_lt_one
  | succ k ih => exact mul_pos_of_pos ih ha

/-- The `k`-th power-series term `t_{n,k}(x) = (x/2)^(n+2k) / (k! (n+k)!)` (valid for ALL `x : F`). -/
def besselTerm (n k : Nat) (x : F) : F :=
  powF (x / 2) (n + 2 * k) / (factF k * factF (n + k))

/-- Partial sum `S_{n,K}(x) = sum_{k=0}^{K-1} t_{n,k}(x)`. -/
def besselPartialSum (n K : Nat) (x : F) : F :=
  finSum (fun k => besselTerm n k x) K

/-- Formal termwise derivative of `besselTerm n k x`: `((n + 2*k) / x) * besselTerm n k x`. -/
def besselTermDeriv (n k : Nat) (x : F) : F :=
  (nc (n + 2 * k) / x) * besselTerm n k x

/-- Termwise derivative of the partial sum `S_{n,K}(x)`. -/
def besselPartialSumDeriv (n K : Nat) (x : F) : F :=
  finSum (fun k => besselTermDeriv n k x) K

private theorem nc_add (a b : Nat) : (nc (a + b) : F) = nc a + nc b := by
  induction b with
  | zero => change nc a = nc a + 0; grind
  | succ k ih =>
    change nc (a + k) + 1 = nc a + (nc k + 1)
    grind

/-- Theorem 27: Strict decrease of the series term ratio `q_k(n,x) = (x/2)^2 / ((k+1)(n+k+1))` in `k`. -/
theorem bessel_term_ratio_decreasing (n k : Nat) {x : F} (hx : x ≠ 0) :
    ((x / 2) * (x / 2)) / (nc (k + 2) * nc (n + k + 2)) <
    ((x / 2) * (x / 2)) / (nc (k + 1) * nc (n + k + 1)) := by
  have hx2 : 0 < (x / 2) * (x / 2) := by
    have hne : x / 2 ≠ 0 := by
      rw [Field.div_eq_mul_inv]
      intro h
      have h2 : (2 : F) * (2 : F)⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos two_pos)
      have : x = 0 := by grind
      exact hx this
    by_cases hpos : 0 < x / 2
    · exact mul_pos_of_pos hpos hpos
    · have hneg : 0 < -(x / 2) := by grind
      have hp := mul_pos_of_pos hneg hneg
      grind
  let a1 : F := nc (k + 1)
  let a2 : F := nc (k + 2)
  let b1 : F := nc (n + k + 1)
  let b2 : F := nc (n + k + 2)
  change ((x / 2) * (x / 2)) / (a2 * b2) < ((x / 2) * (x / 2)) / (a1 * b1)
  have ha1 : 0 < a1 := nc_pos_succ k
  have ha2 : 0 < a2 := nc_pos_succ (k + 1)
  have hb1 : 0 < b1 := nc_pos_succ (n + k)
  have hb2 : 0 < b2 := nc_pos_succ (n + k + 1)
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have hlt1 : a1 < a2 := by change nc (k + 1) < nc (k + 1) + 1; grind
  have hlt2 : b1 < b2 := by change nc (n + k + 1) < nc (n + k + 1) + 1; grind
  have hd1 : 0 < a1 * b1 := mul_pos_of_pos ha1 hb1
  have hd2 : 0 < a2 * b2 := mul_pos_of_pos ha2 hb2
  have hden_lt : a1 * b1 < a2 * b2 := by
    have h1 : a1 * b1 < a2 * b1 := by
      have hd : 0 < (a2 - a1) * b1 := mul_pos_of_pos (by grind) hb1
      grind
    have h2 : a2 * b1 < a2 * b2 := by
      have hd : 0 < a2 * (b2 - b1) := mul_pos_of_pos ha2 (by grind)
      grind
    grind
  simp only [Field.div_eq_mul_inv]
  have hdiff : 0 < ((x / 2) * (x / 2)) * (a2 * b2 - a1 * b1) * ((a1 * b1)⁻¹ * (a2 * b2)⁻¹) :=
    mul_pos_of_pos (mul_pos_of_pos hx2 (by grind))
      (mul_pos_of_pos (inv_pos_of_pos hd1) (inv_pos_of_pos hd2))
  have c1 : (a1 * b1) * (a1 * b1)⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos hd1)
  have c2 : (a2 * b2) * (a2 * b2)⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos hd2)
  have hsimp : ((x * 2⁻¹) * (x * 2⁻¹)) * (a2 * b2 - a1 * b1) * ((a1 * b1)⁻¹ * (a2 * b2)⁻¹) =
      ((x * 2⁻¹) * (x * 2⁻¹)) * (a1 * b1)⁻¹ - ((x * 2⁻¹) * (x * 2⁻¹)) * (a2 * b2)⁻¹ := by grind
  simp only [Field.div_eq_mul_inv] at hdiff
  rw [hsimp] at hdiff
  grind

/-- Exact termwise recurrence identity (for `k >= 1` and all `x ≠ 0`). -/
private theorem besselTerm_step (n k : Nat) {x : F} (hx : x ≠ 0) :
    besselTerm n (k + 1) x - besselTerm (n + 2) k x =
      (2 * nc (n + 1) / x) * besselTerm (n + 1) (k + 1) x := by
  unfold besselTerm
  have hpow1 : n + 2 * (k + 1) = (n + 2) + 2 * k := by omega
  have hidx1 : n + (k + 1) = (n + k) + 1 := by omega
  have hidx2 : (n + 2) + k = (n + k) + 2 := by omega
  have hidx3 : (n + 1) + (k + 1) = (n + k) + 2 := by omega
  rw [hpow1, hidx1, hidx2, hidx3]
  have hp : powF (x / 2) ((n + 1) + 2 * (k + 1)) = powF (x / 2) ((n + 2) + 2 * k) * (x / 2) := by
    have heq : (n + 1) + 2 * (k + 1) = ((n + 2) + 2 * k) + 1 := by omega
    rw [heq]; rfl
  rw [hp]
  let ck : F := nc (k + 1)
  let cnk : F := nc (n + k + 2)
  let cn1 : F := nc (n + 1)
  let fk : F := factF k
  let fnk : F := factF (n + k + 1)
  let P : F := powF (x / 2) ((n + 2) + 2 * k)
  change P / ((ck * fk) * fnk) - P / (fk * (cnk * fnk)) =
         (2 * cn1 / x) * ((P * (x / 2)) / ((ck * fk) * (cnk * fnk)))
  have hck : 0 < ck := nc_pos_succ k
  have hcnk : 0 < cnk := nc_pos_succ (n + k + 1)
  have hfk : 0 < fk := factF_pos k
  have hfnk : 0 < fnk := factF_pos (n + k + 1)
  have hnc_diff : cnk - ck = cn1 := by
    have h1 : n + k + 2 = (n + 1) + (k + 1) := by omega
    have hadd : (nc (n + k + 2) : F) = nc (n + 1) + nc (k + 1) := by rw [h1, nc_add]
    change (nc (n + k + 2) : F) - nc (k + 1) = nc (n + 1)
    grind
  have hd1 : (ck * fk) * fnk ≠ 0 := ne_zero_of_pos (mul_pos_of_pos (mul_pos_of_pos hck hfk) hfnk)
  have hd2 : fk * (cnk * fnk) ≠ 0 := ne_zero_of_pos (mul_pos_of_pos hfk (mul_pos_of_pos hcnk hfnk))
  have hd3 : (ck * fk) * (cnk * fnk) ≠ 0 :=
    ne_zero_of_pos (mul_pos_of_pos (mul_pos_of_pos hck hfk) (mul_pos_of_pos hcnk hfnk))
  simp only [Field.div_eq_mul_inv]
  have c1 := Field.mul_inv_cancel hd1
  have c2 := Field.mul_inv_cancel hd2
  have c3 := Field.mul_inv_cancel hd3
  have cx := Field.mul_inv_cancel hx
  have c2f := Field.mul_inv_cancel (ne_zero_of_pos (two_pos (F := F)))
  have hmul : (P * ((ck * fk) * fnk)⁻¹ - P * (fk * (cnk * fnk))⁻¹) * ((ck * fk) * (cnk * fnk)) =
      (2 * cn1 * x⁻¹ * (P * (x * 2⁻¹) * ((ck * fk) * (cnk * fnk))⁻¹)) * ((ck * fk) * (cnk * fnk)) := by
    have hL : (P * ((ck * fk) * fnk)⁻¹ - P * (fk * (cnk * fnk))⁻¹) * ((ck * fk) * (cnk * fnk)) =
        P * (cnk - ck) := by grind
    have hR : (2 * cn1 * x⁻¹ * (P * (x * 2⁻¹) * ((ck * fk) * (cnk * fnk))⁻¹)) * ((ck * fk) * (cnk * fnk)) =
        P * cn1 := by grind
    grind
  grind

/-- Theorem 28: Exact zero-boundary-error finite partial-sum recurrence for ALL `K : Nat` and ALL `x ≠ 0`. -/
theorem bessel_partial_sum_recurrence (n : Nat) {x : F} (hx : x ≠ 0) :
    ∀ K : Nat,
      besselPartialSum n (K + 1) x - besselPartialSum (n + 2) K x =
        (2 * nc (n + 1) / x) * besselPartialSum (n + 1) (K + 1) x := by
  intro K
  induction K with
  | zero =>
    simp only [besselPartialSum, finSum, besselTerm, Nat.mul_zero, Nat.add_zero]
    let cn1 : F := nc (n + 1)
    let fn : F := factF n
    let P : F := powF (x / 2) n
    change 0 + P / (1 * fn) - 0 = (2 * cn1 / x) * (0 + (P * (x / 2)) / (1 * (cn1 * fn)))
    simp only [Field.div_eq_mul_inv]
    have cx := Field.mul_inv_cancel hx
    have c2 := Field.mul_inv_cancel (ne_zero_of_pos (two_pos (F := F)))
    have hfn : 0 < fn := factF_pos n
    have hcn1 : 0 < cn1 := nc_pos_succ n
    have cfn : (1 * fn) * (1 * fn)⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos (by grind))
    have cfn1 : (1 * (cn1 * fn)) * (1 * (cn1 * fn))⁻¹ = 1 :=
      Field.mul_inv_cancel (ne_zero_of_pos (by have := mul_pos_of_pos hcn1 hfn; grind))
    have hmul : (0 + P * (1 * fn)⁻¹ - 0) * (cn1 * fn) =
        (2 * cn1 * x⁻¹ * (0 + P * (x * 2⁻¹) * (1 * (cn1 * fn))⁻¹)) * (cn1 * fn) := by
      grind
    have hcfn_all := Field.mul_inv_cancel (ne_zero_of_pos (mul_pos_of_pos hcn1 hfn))
    grind
  | succ k ih =>
    change besselPartialSum n (k + 1) x + besselTerm n (k + 1) x -
        (besselPartialSum (n + 2) k x + besselTerm (n + 2) k x) =
      (2 * nc (n + 1) / x) * (besselPartialSum (n + 1) (k + 1) x + besselTerm (n + 1) (k + 1) x)
    have hstep := besselTerm_step n k hx
    grind

/-- Exact termwise derivative identity for `k >= 1` and ALL `x ≠ 0` (positive OR negative). -/
private theorem besselTermDeriv_step (n k : Nat) {x : F} (hx : x ≠ 0) :
    besselTermDeriv n (k + 1) x - (nc n / x) * besselTerm n (k + 1) x =
      besselTerm (n + 1) k x := by
  unfold besselTermDeriv besselTerm
  have hnc : (nc (n + 2 * (k + 1)) : F) = nc n + 2 * nc (k + 1) := by
    have h1 : n + 2 * (k + 1) = n + ((k + 1) + (k + 1)) := by omega
    rw [h1, nc_add, nc_add]; grind
  have hpow : n + 2 * (k + 1) = ((n + 1) + 2 * k) + 1 := by omega
  have hidx : n + (k + 1) = (n + 1) + k := by omega
  rw [hnc, hpow, hidx]
  let ck : F := nc (k + 1)
  let cn : F := nc n
  let fk : F := factF k
  let fn1k : F := factF ((n + 1) + k)
  let P : F := powF (x / 2) ((n + 1) + 2 * k)
  change ((cn + 2 * ck) / x) * ((P * (x / 2)) / ((ck * fk) * fn1k)) -
    (cn / x) * ((P * (x / 2)) / ((ck * fk) * fn1k)) = P / (fk * fn1k)
  simp only [Field.div_eq_mul_inv]
  have cx := Field.mul_inv_cancel hx
  have c2 := Field.mul_inv_cancel (ne_zero_of_pos (two_pos (F := F)))
  have hck : 0 < ck := nc_pos_succ k
  have hfk : 0 < fk := factF_pos k
  have hfn1k : 0 < fn1k := factF_pos ((n + 1) + k)
  have hd1 := ne_zero_of_pos (mul_pos_of_pos hfk hfn1k)
  have hd2 := ne_zero_of_pos (mul_pos_of_pos (mul_pos_of_pos hck hfk) hfn1k)
  have c1 := Field.mul_inv_cancel hd1
  have c2d := Field.mul_inv_cancel hd2
  have hmul : (((cn + 2 * ck) * x⁻¹) * ((P * (x * 2⁻¹)) * ((ck * fk) * fn1k)⁻¹) -
      (cn * x⁻¹) * ((P * (x * 2⁻¹)) * ((ck * fk) * fn1k)⁻¹)) * ((ck * fk) * fn1k) =
      (P * (fk * fn1k)⁻¹) * ((ck * fk) * fn1k) := by
    have hL : (((cn + 2 * ck) * x⁻¹) * ((P * (x * 2⁻¹)) * ((ck * fk) * fn1k)⁻¹) -
      (cn * x⁻¹) * ((P * (x * 2⁻¹)) * ((ck * fk) * fn1k)⁻¹)) * ((ck * fk) * fn1k) =
      ck * P := by grind
    have hR : (P * (fk * fn1k)⁻¹) * ((ck * fk) * fn1k) = ck * P := by grind
    grind
  grind

/-- Theorem 29: Exact finite partial-sum derivative identity `S'_{n,K+1}(x) - (n/x) S_{n,K+1}(x) = S_{n+1,K}(x)`
    valid for ALL `x ≠ 0` (positive OR negative, resolving v1 Sec. 7's negative-argument discrepancy). -/
theorem bessel_partial_sum_deriv_identity (n : Nat) {x : F} (hx : x ≠ 0) :
    ∀ K : Nat,
      besselPartialSumDeriv n (K + 1) x - (nc n / x) * besselPartialSum n (K + 1) x =
        besselPartialSum (n + 1) K x := by
  intro K
  induction K with
  | zero =>
    simp only [besselPartialSumDeriv, besselPartialSum, finSum, besselTermDeriv, Nat.mul_zero, Nat.add_zero]
    grind
  | succ k ih =>
    change besselPartialSumDeriv n (k + 1) x + besselTermDeriv n (k + 1) x -
        (nc n / x) * (besselPartialSum n (k + 1) x + besselTerm n (k + 1) x) =
      besselPartialSum (n + 1) k x + besselTerm (n + 1) k x
    have hstep := besselTermDeriv_step n k hx
    grind

/-- Theorem 30: Global finite-sum upper ratio bound `S_{n+1,K}(x) <= (x/(2n+2)) S_{n,K}(x)` for `x > 0`
    (with strict inequality for `K >= 2`). -/
theorem bessel_partial_sum_ratio_upper (n : Nat) {x : F} (hx : 0 < x) :
    ∀ K : Nat,
      besselPartialSum (n + 1) K x ≤ (x / (2 * nc (n + 1))) * besselPartialSum n K x ∧
      (K ≥ 2 → besselPartialSum (n + 1) K x < (x / (2 * nc (n + 1))) * besselPartialSum n K x) := by
  have hterm : ∀ k : Nat,
      besselTerm (n + 1) k x ≤ (x / (2 * nc (n + 1))) * besselTerm n k x ∧
      (k ≥ 1 → besselTerm (n + 1) k x < (x / (2 * nc (n + 1))) * besselTerm n k x) := by
    intro k
    unfold besselTerm
    have hp : (n + 1) + 2 * k = (n + 2 * k) + 1 := by omega
    have hi : (n + 1) + k = (n + k) + 1 := by omega
    rw [hp, hi]
    let P : F := powF (x / 2) (n + 2 * k)
    let fk : F := factF k
    let fnk : F := factF (n + k)
    let cn1 : F := nc (n + 1)
    let cnk1 : F := nc (n + k + 1)
    change (P * (x / 2)) / (fk * (cnk1 * fnk)) ≤ (x / (2 * cn1)) * (P / (fk * fnk)) ∧
           (k ≥ 1 → (P * (x / 2)) / (fk * (cnk1 * fnk)) < (x / (2 * cn1)) * (P / (fk * fnk)))
    have hP : 0 < P := powF_pos (div_pos_of_pos hx two_pos) _
    have hfk : 0 < fk := factF_pos k
    have hfnk : 0 < fnk := factF_pos (n + k)
    have hcn1 : 0 < cn1 := nc_pos_succ n
    have hcnk1 : 0 < cnk1 := nc_pos_succ (n + k)
    have c2 := Field.mul_inv_cancel (ne_zero_of_pos (two_pos (F := F)))
    have hle_nc : cn1 ≤ cnk1 := by
      have heq : n + k + 1 = (n + 1) + k := by omega
      have hadd : (nc (n + k + 1) : F) = nc (n + 1) + nc k := by rw [heq, nc_add]
      have hnn : (0 : F) ≤ nc k := nc_nonneg k
      change (nc (n + 1) : F) ≤ nc (n + k + 1)
      grind
    let D : F := (2 * cn1) * (fk * (cnk1 * fnk))
    have hD : 0 < D := mul_pos_of_pos (mul_pos_of_pos two_pos hcn1) (mul_pos_of_pos hfk (mul_pos_of_pos hcnk1 hfnk))
    have hpx : 0 < P * x := mul_pos_of_pos hP hx
    have hdiff_id :
        ((x / (2 * cn1)) * (P / (fk * fnk)) - (P * (x / 2)) / (fk * (cnk1 * fnk))) * D =
        (cnk1 - cn1) * (P * x) := by
      simp only [D, Field.div_eq_mul_inv]
      have cd1 := Field.mul_inv_cancel (ne_zero_of_pos (mul_pos_of_pos two_pos hcn1))
      have cd2 := Field.mul_inv_cancel (ne_zero_of_pos (mul_pos_of_pos hfk hfnk))
      have cd3 := Field.mul_inv_cancel (ne_zero_of_pos (mul_pos_of_pos hfk (mul_pos_of_pos hcnk1 hfnk)))
      grind
    have hD_inv : 0 < D⁻¹ := inv_pos_of_pos hD
    have cD := Field.mul_inv_cancel (ne_zero_of_pos hD)
    have hdiff_eq : (x / (2 * cn1)) * (P / (fk * fnk)) - (P * (x / 2)) / (fk * (cnk1 * fnk)) =
        ((cnk1 - cn1) * (P * x)) * D⁻¹ := by grind
    refine ⟨?_, ?_⟩
    · have hnn : 0 ≤ ((cnk1 - cn1) * (P * x)) * D⁻¹ :=
        OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) (by grind)) (by grind)
      grind
    · intro hk1
      have hlt_nc : cn1 < cnk1 := by
        cases k with
        | zero => omega
        | succ m =>
          have heq : n + (m + 1) + 1 = (n + 1) + (m + 1) := by omega
          have hadd : (nc (n + (m + 1) + 1) : F) = nc (n + 1) + nc (m + 1) := by rw [heq, nc_add]
          have hmpos : (0 : F) < nc (m + 1) := nc_pos_succ m
          change (nc (n + 1) : F) < nc (n + (m + 1) + 1)
          grind
      have hpos : 0 < ((cnk1 - cn1) * (P * x)) * D⁻¹ :=
        mul_pos_of_pos (mul_pos_of_pos (by grind) hpx) hD_inv
      grind
  intro K
  induction K with
  | zero =>
    unfold besselPartialSum finSum
    exact ⟨by grind, fun h => by omega⟩
  | succ k ih =>
    have ⟨ih_le, _⟩ := ih
    have ⟨ht_le, ht_lt⟩ := hterm k
    change besselPartialSum (n + 1) k x + besselTerm (n + 1) k x ≤
        (x / (2 * nc (n + 1))) * (besselPartialSum n k x + besselTerm n k x) ∧
      (k + 1 ≥ 2 → besselPartialSum (n + 1) k x + besselTerm (n + 1) k x <
        (x / (2 * nc (n + 1))) * (besselPartialSum n k x + besselTerm n k x))
    refine ⟨by grind, ?_⟩
    intro hk2
    cases k with
    | zero => omega
    | succ j =>
      have hlt_last := ht_lt (by omega)
      grind

/-- Theorem 31: Soundness of the corrected geometric remainder majorant `t_0/(1-q)` AND
    exact algebraic diagnosis of v1 Remark 5.1's `t_0*q/(1-q)` omission gap. -/
theorem remainder_majorant_soundness {t0 q : F} (ht0 : 0 ≤ t0) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (t : Nat → F) (hbnd : ∀ j : Nat, t j ≤ t0 * powF q j) :
    (∀ M : Nat, finSum t M ≤ t0 / (1 - q)) ∧
    (t0 / (1 - q) - (t0 * q) / (1 - q) = t0) := by
  have h1mq : 0 < 1 - q := by grind
  have hinv := inv_pos_of_pos h1mq
  have hc := Field.mul_inv_cancel (ne_zero_of_pos h1mq)
  have hgeo : ∀ M : Nat, finSum (fun j => t0 * powF q j) M = t0 * (1 - powF q M) / (1 - q) := by
    intro M
    induction M with
    | zero =>
      change 0 = t0 * (1 - 1) / (1 - q)
      simp only [Field.div_eq_mul_inv]; grind
    | succ k ih =>
      change finSum (fun j => t0 * powF q j) k + t0 * powF q k = t0 * (1 - powF q k * q) / (1 - q)
      rw [ih]
      simp only [Field.div_eq_mul_inv]
      grind
  have hpow_nn : ∀ M : Nat, 0 ≤ powF q M := by
    intro M
    induction M with
    | zero =>
      unfold powF
      have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one; grind
    | succ k ih =>
      unfold powF
      exact OrderedRing.mul_nonneg ih hq0
  have hsum_le : ∀ M : Nat, finSum t M ≤ finSum (fun j => t0 * powF q j) M := by
    intro M
    induction M with
    | zero => unfold finSum; exact Std.IsPreorder.le_refl 0
    | succ k ih =>
      change finSum t k + t k ≤ finSum (fun j => t0 * powF q j) k + t0 * powF q k
      have hk := hbnd k
      grind
  refine ⟨?_, ?_⟩
  · intro M
    have h1 := hsum_le M
    rw [hgeo M] at h1
    have hdiff : 0 ≤ (t0 * powF q M) * (1 - q)⁻¹ :=
      OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ht0 (hpow_nn M)) (by grind)
    simp only [Field.div_eq_mul_inv] at h1 ⊢
    grind
  · simp only [Field.div_eq_mul_inv]; grind

/-- Theorem 32: Continuous zero-gap monotone-box interval certification soundness. -/
theorem monotone_interval_box_soundness {A_lo A_xL A_x rho_x rho_xR rho_hi : F}
    (hA_enc : A_lo ≤ A_xL) (hA_mono : A_xL ≤ A_x)
    (hrho_mono : rho_x ≤ rho_xR) (hrho_enc : rho_xR ≤ rho_hi)
    (hgap : rho_hi < A_lo) :
    rho_x < A_x ∧ A_lo - rho_hi ≤ A_x - rho_x := by
  grind

/-! ### Section 7: Concrete Pythagorean Non-Vacuity Witnesses (All Three Consumer Sites, Any Ordered Field `F`) -/

/-- Theorem 33: Concrete Pythagorean witness at `(nu=1, x=2, r=2/5)` over ANY ordered field `F`,
    instantiating `AmosBound` and all three consumer sites simultaneously. -/
theorem witness_nu1_x2_all_three_sites :
    let nu : F := 1
    let x : F := 2
    let a : F := nu + (2 : F)⁻¹
    let s : F := 5 / 2
    let r : F := 2 / 5
    let R0 : F := 5 / 7
    let R2 : F := 1 / 2
    s * s = a * a + x * x ∧
    amosRHS nu x s = 1 / 2 ∧
    AmosBound nu x s r ∧
    calibSlack nu x r = 3 / 5 ∧
    R0⁻¹ = r + 2 * nu / x ∧
    R2 = r⁻¹ - 2 * (nu + 1) / x ∧
    phiVal nu R0 r = 8 / 25 ∧
    phiNext nu r R2 = 7 / 2 ∧
    phiNext nu r R2 - phiVal nu R0 r = 159 / 50 ∧
    (R2 + (nu + 1) / x) - (r + nu / x) = 3 / 5 ∧
    1 - ((2 * nu + 1) / x) * r - r * r = 6 / 25 := by
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have c2 : (2 : F) * 2⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have c4 : (4 : F) * 4⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have c5 : (5 : F) * 5⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have c7 : (7 : F) * 7⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have c25 : (25 : F) * 25⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have c50 : (50 : F) * 50⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have h25_inv : (25 : F)⁻¹ = 5⁻¹ * 5⁻¹ := by
    have : (25 : F) * (5⁻¹ * 5⁻¹) = 1 := by grind
    grind
  have h50_inv : (50 : F)⁻¹ = 2⁻¹ * 5⁻¹ * 5⁻¹ := by
    have : (50 : F) * (2⁻¹ * 5⁻¹ * 5⁻¹) = 1 := by grind
    grind
  have h4_inv : (4 : F)⁻¹ = 2⁻¹ * 2⁻¹ := by
    have : (4 : F) * (2⁻¹ * 2⁻¹) = 1 := by grind
    grind
  have hr_inv : ((2 : F) * 5⁻¹)⁻¹ = 5 * 2⁻¹ := by
    have hprod : ((2 : F) * 5⁻¹) * (5 * 2⁻¹) = 1 := by grind
    have hne : (2 : F) * 5⁻¹ ≠ 0 := by intro hz; rw [hz] at hprod; grind
    have hl := Field.inv_mul_cancel hne
    grind
  have hR0_inv : ((5 : F) * 7⁻¹)⁻¹ = 7 * 5⁻¹ := by
    have hprod : ((5 : F) * 7⁻¹) * (7 * 5⁻¹) = 1 := by grind
    have hne : (5 : F) * 7⁻¹ ≠ 0 := by intro hz; rw [hz] at hprod; grind
    have hl := Field.inv_mul_cancel hne
    grind
  have hr2_inv : (((2 : F) * 5⁻¹) * ((2 : F) * 5⁻¹))⁻¹ = 25 * 4⁻¹ := by
    have hprod : (((2 : F) * 5⁻¹) * ((2 : F) * 5⁻¹)) * (25 * 4⁻¹) = 1 := by grind
    have hne : ((2 : F) * 5⁻¹) * ((2 : F) * 5⁻¹) ≠ 0 := by intro hz; rw [hz] at hprod; grind
    have hl := Field.inv_mul_cancel hne
    grind
  have hR02_inv : (((5 : F) * 7⁻¹) * ((5 : F) * 7⁻¹))⁻¹ = 49 * 25⁻¹ := by
    have hprod : (((5 : F) * 7⁻¹) * ((5 : F) * 7⁻¹)) * (49 * 25⁻¹) = 1 := by grind
    have hne : ((5 : F) * 7⁻¹) * ((5 : F) * 7⁻¹) ≠ 0 := by intro hz; rw [hz] at hprod; grind
    have hl := Field.inv_mul_cancel hne
    grind
  have hlt : (2 : F) * 5⁻¹ < 1 * 2⁻¹ := by
    have hd : (0 : F) < 1 * (2⁻¹ * 5⁻¹) := mul_pos_of_pos h01 (mul_pos_of_pos (inv_pos_of_pos two_pos) (inv_pos_of_pos (by grind)))
    have hsimp : (1 : F) * 2⁻¹ - 2 * 5⁻¹ = 1 * (2⁻¹ * 5⁻¹) := by grind
    grind
  have hden_inv : (1 + (2 : F)⁻¹ + 5 * 2⁻¹)⁻¹ = 4⁻¹ := by
    have : (1 + (2 : F)⁻¹ + 5 * 2⁻¹) = 4 := by grind
    rw [this]
  unfold AmosBound amosRHS calibSlack phiVal phiNext
  simp only [Field.div_eq_mul_inv]
  rw [hden_inv, hr_inv, hR0_inv, hr2_inv, hR02_inv]
  have c1 : (1 : F)⁻¹ = 1 := by
    have h1 : (1 : F) * 1⁻¹ = 1 := Field.mul_inv_cancel (by grind)
    grind
  rw [c1]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- Theorem 34: Second concrete Pythagorean witness at `(nu=3, x=12, r=7/10)` over ANY ordered field `F`. -/
theorem witness_nu3_x12_all_three_sites :
    let nu : F := 3
    let x : F := 12
    let a : F := nu + (2 : F)⁻¹
    let s : F := 25 / 2
    let r : F := 7 / 10
    let R0 : F := 5 / 6
    let R2 : F := 16 / 21
    s * s = a * a + x * x ∧
    amosRHS nu x s = 3 / 4 ∧
    AmosBound nu x s r ∧
    calibSlack nu x r = 61 / 420 ∧
    R0⁻¹ = r + 2 * nu / x ∧
    R2 = r⁻¹ - 2 * (nu + 1) / x ∧
    phiVal nu R0 r = 121 / 75 ∧
    phiNext nu r R2 = 995 / 441 ∧
    phiNext nu r R2 - phiVal nu R0 r = 7088 / 11025 ∧
    (R2 + (nu + 1) / x) - (r + nu / x) = 61 / 420 ∧
    1 - ((2 * nu + 1) / x) * r - r * r = 61 / 600 := by
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have c2 : (2 : F) * 2⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have c3 : (3 : F) * 3⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have c4 : (4 : F) * 4⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have c5 : (5 : F) * 5⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have c6 : (6 : F) * 6⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have c7 : (7 : F) * 7⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have c10 : (10 : F) * 10⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have c12 : (12 : F) * 12⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have c16 : (16 : F) * 16⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have c21 : (21 : F) * 21⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have c25 : (25 : F) * 25⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have c49 : (49 : F) * 49⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have c75 : (75 : F) * 75⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have c420 : (420 : F) * 420⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have c441 : (441 : F) * 441⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have c600 : (600 : F) * 600⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have c11025 : (11025 : F) * 11025⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have hinv_eq : ∀ u v : F, u * v = 1 → u⁻¹ = v := by
    intro u v huv
    have hu : u ≠ 0 := by intro hz; rw [hz] at huv; grind
    have hl := Field.inv_mul_cancel hu
    grind
  have hr_inv : ((7 : F) * 10⁻¹)⁻¹ = 10 * 7⁻¹ := hinv_eq _ _ (by grind)
  have hR0_inv : ((5 : F) * 6⁻¹)⁻¹ = 6 * 5⁻¹ := hinv_eq _ _ (by grind)
  have hr2_inv : (((7 : F) * 10⁻¹) * ((7 : F) * 10⁻¹))⁻¹ = 100 * 49⁻¹ := hinv_eq _ _ (by grind)
  have hR02_inv : (((5 : F) * 6⁻¹) * ((5 : F) * 6⁻¹))⁻¹ = 36 * 25⁻¹ := hinv_eq _ _ (by grind)
  have hden_inv : (3 + (2 : F)⁻¹ + 25 * 2⁻¹)⁻¹ = 16⁻¹ := by
    have : (3 + (2 : F)⁻¹ + 25 * 2⁻¹) = 16 := by grind
    rw [this]
  have hlt : (7 : F) * 10⁻¹ < 12 * 16⁻¹ := by
    have hd : (0 : F) < 8 * (10⁻¹ * 16⁻¹) :=
      mul_pos_of_pos (by grind) (mul_pos_of_pos (inv_pos_of_pos (by grind)) (inv_pos_of_pos (by grind)))
    have hsimp : (12 : F) * 16⁻¹ - 7 * 10⁻¹ = 8 * (10⁻¹ * 16⁻¹) := by grind
    grind
  unfold AmosBound amosRHS calibSlack phiVal phiNext
  simp only [Field.div_eq_mul_inv]
  rw [hden_inv, hr_inv, hR0_inv, hr2_inv, hR02_inv]
  have h420 : (420 : F)⁻¹ = 7⁻¹ * 10⁻¹ * 6⁻¹ := hinv_eq _ _ (by grind)
  have h600 : (600 : F)⁻¹ = 10⁻¹ * 10⁻¹ * 6⁻¹ := hinv_eq _ _ (by grind)
  have h75 : (75 : F)⁻¹ = 3⁻¹ * 25⁻¹ := hinv_eq _ _ (by grind)
  have h441 : (441 : F)⁻¹ = 21⁻¹ * 21⁻¹ := hinv_eq _ _ (by grind)
  have h11025 : (11025 : F)⁻¹ = 25⁻¹ * 441⁻¹ := hinv_eq _ _ (by grind)
  have h49 : (49 : F)⁻¹ = 7⁻¹ * 7⁻¹ := hinv_eq _ _ (by grind)
  have h12 : (12 : F)⁻¹ = 2⁻¹ * 6⁻¹ := hinv_eq _ _ (by grind)
  have h21 : (21 : F)⁻¹ = 3⁻¹ * 7⁻¹ := hinv_eq _ _ (by grind)
  have h10 : (10 : F)⁻¹ = 2⁻¹ * 5⁻¹ := hinv_eq _ _ (by grind)
  have h6 : (6 : F)⁻¹ = 2⁻¹ * 3⁻¹ := hinv_eq _ _ (by grind)
  have h4 : (4 : F)⁻¹ = 2⁻¹ * 2⁻¹ := hinv_eq _ _ (by grind)
  have h16 : (16 : F)⁻¹ = 4⁻¹ * 4⁻¹ := hinv_eq _ _ (by grind)
  have h25 : (25 : F)⁻¹ = 5⁻¹ * 5⁻¹ := hinv_eq _ _ (by grind)
  refine ⟨by grind, by grind, hlt, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

end OrderedFieldCore

end OneAmosThreeSites
