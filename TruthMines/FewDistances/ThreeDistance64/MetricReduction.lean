module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring

/-! # Metric reductions for three distances

The arithmetic palette cases and the signed-centre construction reduce the main
problem to a packing estimate and a strict ultrametric case.
-/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

/-- The normalized palette, with zero included to handle coincident points. -/
def InPalette (b c d : ℝ) : Prop :=
  d = 0 ∨ d = 1 ∨ d = b ∨ d = c

theorem strict_palette_triangle {b c p q r : ℝ}
    (hb : 2 < b) (hc : 2 * b < c)
    (hp : InPalette b c p) (hq : InPalette b c q) (hr : InPalette b c r)
    (htri : p ≤ q + r) : p ≤ max q r := by
  by_contra! h
  have hq' : q < p := (le_max_left q r).trans_lt h
  have hr' : r < p := (le_max_right q r).trans_lt h
  rcases hp with rfl | rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl | rfl <;> linarith

theorem short_step_stays_below_middle {b c p q : ℝ}
    (hb : 1 ≤ b) (hgap : b + 1 < c) (hp : p ≤ b)
    (hq : InPalette b c q) (hstep : q ≤ p + 1) : q ≤ b := by
  rcases hq with rfl | rfl | rfl | rfl <;> linarith

theorem long_label_constant_along_short_step {b c p q : ℝ}
    (hgap : b + 1 < c) (hp : p = b ∨ p = c) (hq : q = b ∨ q = c)
    (hstep : |p - q| ≤ 1) : p = q := by
  have bounds := abs_le.mp hstep
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
    first | rfl | linarith [bounds.1, bounds.2]

section SignedCenters

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The signed centre with displacement along a cell chord. -/
noncomputable def signedCenter (s : ℝ) (x y : E) : E :=
  s • x + ((1 - s) / 2) • (x - y)

theorem signedCenter_eq_weighted_sub (s : ℝ) (x y : E) :
    signedCenter s x y = ((1 + s) / 2) • x - ((1 - s) / 2) • y := by
  unfold signedCenter
  module

theorem signedCenter_sub (s : ℝ) (x y u v : E) :
    signedCenter s x y - signedCenter s u v =
      s • (x - u) + ((1 - s) / 2) • ((x - y) - (u - v)) := by
  unfold signedCenter
  module

/-- A normalized signed transform makes the two cells unit-separated. -/
theorem signedCenter_pair_separation {x y u v : E} {m eta : ℝ}
    (hm : 1 ≤ m) (heta : 0 ≤ eta)
    (hmin : m ≤ ‖x - u‖)
    (hyu : ‖y - u‖ ≤ ‖x - u‖ + eta)
    (hxv : ‖x - v‖ ≤ ‖x - u‖ + eta) :
    let s := (1 + eta) / (m + eta)
    1 ≤ ‖signedCenter s x y - signedCenter s u v‖ := by
  let s := (1 + eta) / (m + eta)
  change 1 ≤ ‖signedCenter s x y - signedCenter s u v‖
  have hd : 0 < m + eta := by linarith
  have hs : 0 ≤ s := div_nonneg (by linarith) hd.le
  have hs' : s ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
  have hb : 0 ≤ (1 - s) / 2 := by linarith
  have hsprod : s * (m + eta) = 1 + eta := div_mul_cancel₀ _ hd.ne'
  have hanchor : s * m - (1 - s) * eta = 1 := by
    rw [show s * m - (1 - s) * eta = s * (m + eta) - eta by ring, hsprod]
    ring
  obtain ⟨f, hfn, hfEntry⟩ := exists_dual_vector'' ℝ (x - u)
  have hfxu : f (x - u) = ‖x - u‖ := by simpa using hfEntry
  have upper (z : E) : f z ≤ ‖z‖ := by
    calc
      f z ≤ |f z| := le_abs_self _
      _ = ‖f z‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖f‖ * ‖z‖ := f.le_opNorm _
      _ ≤ ‖z‖ := by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hfn (norm_nonneg z)
  have hxy : -eta ≤ f (x - y) := by
    have hf := (upper (y - u)).trans hyu
    rw [show y - u = (x - u) - (x - y) by abel, map_sub, hfxu] at hf
    linarith
  have huv : f (u - v) ≤ eta := by
    have hf := (upper (x - v)).trans hxv
    rw [show x - v = (x - u) + (u - v) by abel, map_add, hfxu] at hf
    linarith
  have hcomb : -2 * eta ≤ f (x - y) - f (u - v) := by linarith
  calc
    1 = s * m + ((1 - s) / 2) * (-2 * eta) := by nlinarith [hanchor]
    _ ≤ s * ‖x - u‖ + ((1 - s) / 2) * (f (x - y) - f (u - v)) :=
      add_le_add (mul_le_mul_of_nonneg_left hmin hs)
        (mul_le_mul_of_nonneg_left hcomb hb)
    _ = f (signedCenter s x y - signedCenter s u v) := by
      rw [signedCenter_sub, ← hfxu]
      simp only [map_add, map_smul, map_sub, smul_eq_mul]
    _ ≤ ‖signedCenter s x y - signedCenter s u v‖ := upper _

/-- The signed transform has the diameter bound used in the packing lemma. -/
theorem signedCenter_pair_diameter {x y u v : E} {s L D : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hxu : ‖x - u‖ ≤ L) (hxy : ‖x - y‖ ≤ D) (huv : ‖u - v‖ ≤ D) :
    ‖signedCenter s x y - signedCenter s u v‖ ≤ s * L + (1 - s) * D := by
  have hb : 0 ≤ (1 - s) / 2 := by linarith
  have hc : ‖(x - y) - (u - v)‖ ≤ 2 * D := by
    calc
      ‖(x - y) - (u - v)‖ ≤ ‖x - y‖ + ‖u - v‖ := norm_sub_le _ _
      _ ≤ 2 * D := by linarith
  rw [signedCenter_sub]
  calc
    _ ≤ ‖s • (x - u)‖ + ‖((1 - s) / 2) • ((x - y) - (u - v))‖ :=
      norm_add_le _ _
    _ = s * ‖x - u‖ + ((1 - s) / 2) * ‖(x - y) - (u - v)‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hs, abs_of_nonneg hb]
    _ ≤ s * L + ((1 - s) / 2) * (2 * D) :=
      add_le_add (mul_le_mul_of_nonneg_left hxu hs) (mul_le_mul_of_nonneg_left hc hb)
    _ = s * L + (1 - s) * D := by ring

end SignedCenters

end TruthMines.FewDistances.ThreeDistance64
