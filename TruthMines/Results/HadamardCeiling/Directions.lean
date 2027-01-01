module

public import TruthMines.Results.HadamardCeiling.Profiles
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace TruthMines.Results.HadamardCeiling

open Finset
open scoped BigOperators Classical

/-!
Use full rank-one increments for the base and the column direction,
then increments with zero top row for the mask direction. Two
translation couplings average both directions exactly. All movement
is paid for in terms of the original affine walk.
-/

variable {m n : ℕ} {X : Type} [MetricSpace X]

def bill (f : Board m n → X) : ℝ := 𝔼 u : Word m, 𝔼 v : Word n, price f (inc u v)

theorem bill_nn (f : Board m n → X) : 0 ≤ bill f :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => price_nn _ _

abbrev Lower (m n : ℕ) := Word n × Word m

def bottom (m n : ℕ) (w : Lower m n) : Board m n := (0, tensor m n w)

private theorem inc_tag (u a : Word m) (v : Word n) :
    inc (u+a) v = inc u v + bottom m n (v,a) := by
  apply Prod.ext
  · exact (add_zero _).symm
  · funext i
    exact add_smul (u i) (a i) v

private theorem price_sub {A : Type} [AddCommGroup A] [Fintype A]
    (f : A → X) (x y : A) : price f (x+y) ≤ price f x + price f y := by
  have h := mean_le fun z : A => dist_triangle (f z) (f (z+x)) (f (z+x+y))
  rw [expect_add_distrib, shift_right x (fun z => dist (f z) (f (z+y)))] at h
  simpa only [price, profile, add_assoc] using h

private theorem bottom_bound (f : Board m n → X) (v : Word n) (a : Word m) :
    price f (bottom m n (v,a)) ≤ 2*𝔼 u, price f (inc u v) := by
  have he (u : Word m) : inc u v + inc (u+a) v = bottom m n (v,a) := by
    rw [inc_tag, ← add_assoc, board_self, zero_add]
  have hp (u : Word m) : price f (bottom m n (v,a)) ≤
      price f (inc u v) + price f (inc (u+a) v) := by
    simpa only [he] using price_sub f (inc u v) (inc (u+a) v)
  have h := mean_le hp
  rw [Fintype.expect_const, expect_add_distrib, shift_right a (fun u => price f (inc u v))] at h
  linarith

theorem bottom_toll (f : Board m n → X) : toll (bottom m n) f ≤ 2*bill f := by
  change (𝔼 w, price f (bottom m n w)) ≤ 2 * bill f
  unfold bill
  rw [mean_prod, expect_comm (f := fun u v => price f (inc u v)), mul_expect]
  exact mean_le fun v => (mean_le (bottom_bound f v)).trans_eq (Fintype.expect_const _)

theorem full_toll (f : Board m n → X) : toll (full m n) f ≤ 2*bill f := by
  change (𝔼 w, price f (full m n w)) ≤ 2 * bill f
  have z (v : Word n) (u : Word m) : full m n (v,0,u) = bottom m n (v,u) := by
    simp only [full, extend, zero_smul, bottom]
  have o (v : Word n) (u : Word m) : full m n (v,1,u) = inc u v := by
    apply Prod.ext
    · exact one_smul (ZMod 2) v
    · rfl
  have h := bottom_toll f
  change (𝔼 w, price f (bottom m n w)) ≤ 2*bill f at h
  rw [mean_prod] at h
  simp only [mean_prod, two_bits, z, o]
  have he : (𝔼 v, 𝔼 u, price f (inc u v)) = bill f := by unfold bill; rw [expect_comm]
  simp only [div_eq_mul_inv, ← expect_mul, expect_add_distrib, he]
  linarith [bill_nn f]

private theorem col_shift (u : Word m) (v : Word n) (w : Test m n) :
    inc u v + full m n (w+(0,1,u)) = full m n w + inc u (v+w.1) := by
  have e : full m n (w+(0,1,u)) = full m n w + inc u w.1 := by
    apply Prod.ext
    · change (w.2.1+1) • (w.1+0) = w.2.1 • w.1 + w.1
      rw [add_zero, add_smul, one_smul]
    · funext i
      change (w.2.2 i + u i) • (w.1+0) = w.2.2 i • w.1 + u i • w.1
      rw [add_zero, add_smul]
  rw [e, map_add, add_left_comm]

private theorem row_shift (u : Word m) (v : Word n) (w : Lower m n) :
    inc u v + bottom m n (w+(v,0)) = bottom m n w + inc (u+w.2) v := by
  have e : bottom m n (w+(v,0)) = bottom m n w + bottom m n (v,w.2) := by
    apply Prod.ext
    · exact (zero_add _).symm
    · funext i
      change (w.2 i + 0) • (w.1+v) = w.2 i • w.1 + w.2 i • v
      rw [add_zero, smul_add]
  rw [e, inc_tag, add_left_comm]

private theorem average_col {M : (Test m n → X) → X} (hM : Means M)
    {f g : Board m n → X} {r : ℝ} (h : ∀ a, Covered g a (price f a) r)
    (u : Word m) (v : Word n) :
    Covered (smear M (full m n) g) (inc u v) (𝔼 b, price f (inc u b)) r := by
  have h1 := smear_shift hM (inc u v) (0,1,u) (fun w => inc u (v+w.1)) (col_shift u v)
    (fun w => price f (inc u (v+w.1))) (fun _ => h _)
  rw [mean_prod] at h1
  simpa only [Fintype.expect_const, shift_mean v (fun b => price f (inc u b))] using h1

private theorem average_row {M : (Lower m n → X) → X} (hM : Means M)
    {f g : Board m n → X} {r : ℝ}
    (h : ∀ u v, Covered g (inc u v) (𝔼 b, price f (inc u b)) r)
    (u : Word m) (v : Word n) :
    Covered (smear M (bottom m n) g) (inc u v) (bill f) r := by
  have h1 := smear_shift hM (inc u v) (v,0) (fun w => inc (u+w.2) v) (row_shift u v)
    (fun w => 𝔼 b, price f (inc (u+w.2) b)) (fun w => h _ _)
  rw [mean_prod] at h1
  simpa only [bill, Fintype.expect_const, shift_mean u (fun a => 𝔼 b, price f (inc a b))] using h1

private theorem full_zero (w : Test m n) : w+w = 0 :=
  Prod.ext (word_self _) (Prod.ext ((show ∀ a : ZMod 2, a+a=0 by decide) _) (word_self _))

private theorem lower_zero (w : Lower m n) : w+w = 0 :=
  Prod.ext (word_self _) (word_self _)

/-- A map with all its directional second moments simultaneously
controlled by the *square* of the original first moment. -/
theorem smooth [CompleteSpace X] (hX : CN X) (f : Board m n → X)
    (hf : 0 < spread f) (t : ℕ) :
    ∃ h : Board m n → X, motion f h ≤ (228+2*(t:ℝ))*bill f ∧
      ∀ u v, (𝔼 x, dist (h x) (h (x+inc u v)) ^ 2) ≤
        bill f ^ 2 + (8*spread f)^2 / 2^t := by
  obtain ⟨M, hM⟩ := means_exist hX (full_zero (m := m) (n := n))
  obtain ⟨N, hN⟩ := means_exist hX (lower_zero (m := m) (n := n))
  obtain ⟨b, hb, hd, hc⟩ := clip hX (full m n) (full_mixes m n) f hf
  have hbp (a) : price b a ≤ price f a := mean_le fun x => hb x (x+a)
  obtain ⟨g, hg, hp, h⟩ := relax hM (full_mixes m n) hd t
  let j := smear M (full m n) g
  let k := smear N (bottom m n) j
  have hx (a) : price g a ≤ price f a := (hp a).trans (hbp a)
  have hy (a) : price j a ≤ price f a := (smear_price hM _ _ _).trans (hx a)
  refine ⟨k, ?_, fun u v => ?_⟩
  · have h1 : motion f b ≤ 224 * bill f := by linarith [full_toll f]
    have h2 : motion b g ≤ (t:ℝ) * (2 * bill f) :=
      hg.trans (mul_le_mul_of_nonneg_left ((toll_mono hbp _).trans (full_toll f)) (by positivity))
    have h3 : motion g j ≤ 2 * bill f :=
      (smear_motion hM _ _).trans ((toll_mono hx _).trans (full_toll f))
    have h4 : motion j k ≤ 2 * bill f :=
      (smear_motion hN _ _).trans ((toll_mono hy _).trans (bottom_toll f))
    linarith [motion_triangle f b g, motion_triangle f g j, motion_triangle f j k]
  · have h1 := (average_row hN (average_col hM h) u v).finish
    have h2 : bill b ≤ bill f := mean_le fun i => mean_le fun z => hbp (inc i z)
    exact h1.trans (add_le_add (pow_le_pow_left₀ (bill_nn b) h2 2) le_rfl)

end TruthMines.Results.HadamardCeiling
