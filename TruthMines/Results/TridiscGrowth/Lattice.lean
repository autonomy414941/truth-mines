module

public import TruthMines.Results.TridiscGrowth.Switch
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Algebra.Order.Sub.Prod
public import Mathlib.Data.Pi.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.Complex.Basic

/-!
# The reflected lattice and its truncated Hankel map

Arrays are unrestricted outside the box. They will be passed to the range
of a finite-dimensional linear map whose kernel contains those tails.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.TridiscGrowth

variable {m : ℕ}

def size (m : ℕ) := 2 * 4 ^ (m ^ 3 : ℕ)

def box (m : ℕ) : Finset Point := Iic (fun _ => size m)

lemma in_box {m : ℕ} {v : Point} : v ∈ box m ↔ ∀ a, v a ≤ size m :=
  mem_Iic

lemma below_tip {j : Leaf m} {v : Point} (h : v ≤ tip j) : v ∈ box m := by
  refine in_box.mpr fun a => (h a).trans ?_
  have hpow := Nat.pow_le_pow_right (n := 4) (by decide) (rank_lt a j).le
  exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left 2 hpow)

@[simp] lemma zero_in_box (m : ℕ) : 0 ∈ box m :=
  in_box.mpr fun _ => Nat.zero_le _

abbrev Coeff := Point → ℂ

def move (d : Point) : Coeff →ₗ[ℂ] Coeff where
  toFun f v := if d ≤ v then f (v - d) else 0
  map_add' f g := by ext v : 1; simp [ite_add_ite]
  map_smul' c f := by ext v : 1; simp

lemma move_apply (d : Point) (f : Coeff) (v : Point) :
    move d f v = if d ≤ v then f (v - d) else 0 := rfl

@[simp] lemma move_add (d v : Point) (f : Coeff) : move d f (v + d) = f v := by
  rw [move_apply, ite_eq_left (show d ≤ v + d from fun _ => Nat.le_add_left _ _),
    add_tsub_cancel_right]

@[simp] lemma move_zero (f : Coeff) : move 0 f = f := by
  funext v
  rw [move_apply, ite_eq_left (show 0 ≤ v from fun _ => Nat.zero_le _), tsub_zero]

lemma move_move (d e : Point) (f : Coeff) : move d (move e f) = move (d + e) f := by
  funext v
  rw [move_apply, move_apply, move_apply]
  by_cases hd : d ≤ v
  · simp only [hd, ite_true, le_tsub_iff_right hd, add_comm e d, tsub_tsub]
  · have hde : ¬d + e ≤ v := fun h =>
      hd ((show d ≤ d + e from fun _ => Nat.le_add_right _ _).trans h)
    rw [ite_eq_right hd, ite_eq_right hde]

/-- Reflection of an edge about one endpoint. -/
def mirror (a : Axis) (j : Leaf m) (r : Point) : Point := tip j - (r + step a)

lemma Cross.mirror_cross {j : Leaf m} {a : Axis} {r : Point} (h : Cross a j r) :
    Cross a j (mirror a j r) :=
  h.reflect (add_tsub_cancel_of_le h.1)

lemma Cross.mirror_twice {j : Leaf m} {a : Axis} {r : Point} (h : Cross a j r) :
    mirror a j (mirror a j r) = r := by
  have he : r + (mirror a j r + step a) = tip j := by
    rw [add_comm (mirror a j r), ← add_assoc]
    exact add_tsub_cancel_of_le h.1
  unfold mirror at *
  conv_lhs => lhs; rw [← he]
  exact add_tsub_cancel_right _ _

lemma Cross.mem_box {j : Leaf m} {a : Axis} {r : Point} (h : Cross a j r) :
    r ∈ box m := below_tip ((le_step r a).trans h.1)

/-- At displacement `r`, read coefficients at the reflected sites that
have already crossed two thresholds. -/
def readSite (f : Coeff) (r : Point) (j : Leaf m) : ℂ :=
  if r ≤ tip j ∧ Active j (tip j - r) then f (tip j - r) else 0

def hankel (m : ℕ) : Coeff →ₗ[ℂ] Coeff where
  toFun f r := ∑ j : Leaf m, readSite f r j
  map_add' f g := by
    funext r
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold readSite
    split <;> simp
  map_smul' c f := by
    funext r
    simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]
    apply sum_congr rfl
    intro j _
    unfold readSite
    split <;> simp

lemma hankel_apply (f : Coeff) (r : Point) :
    hankel m f r = ∑ j : Leaf m, readSite f r j := rfl

lemma hankel_zero (m : ℕ) (f : Coeff) :
    hankel m f 0 = ∑ j : Leaf m, f (tip j) := by
  rw [hankel_apply]
  refine sum_congr rfl fun j _ => ?_
  simp [readSite, active_tip, show 0 ≤ tip j from fun _ => Nat.zero_le _]

lemma hankel_out {r : Point} (hr : r ∉ box m) (f : Coeff) : hankel m f r = 0 := by
  rw [hankel_apply]
  refine sum_eq_zero fun j _ => ?_
  have hn : ¬r ≤ tip j := fun h => hr (below_tip h)
  simp [readSite, hn]

lemma read_move (a : Axis) (j : Leaf m) (f : Coeff) (r : Point) :
    readSite (move (step a) f) r j = readSite f (r + step a) j +
      if Cross a j r then f (mirror a j r) else 0 := by
  unfold readSite
  rw [move_apply]
  by_cases h : r + step a ≤ tip j
  · have hr := (le_step r a).trans h
    have he := (le_tsub_iff_right hr).mpr (show step a + r ≤ tip j by rw [add_comm]; exact h)
    have h₁ := reflected (tsub_add_cancel_of_le hr)
    have h₂ := reflected (tsub_add_cancel_of_le h)
    rw [ite_eq_left he, tsub_tsub, h₁, h₂]
    simp only [hr, h, true_and, Cross, mirror]
    have hm := fun g : Active j r => g.mono (le_step r a)
    by_cases hact : Active j r
    · simp [hact, hm hact]
    · by_cases hact' : Active j (r + step a) <;> simp [hact, hact']
  · have hno : ¬Cross a j r := fun g => h g.1
    simp only [h, hno, false_and, ite_false, add_zero]
    split
    · next hr =>
        have hn : ¬ step a ≤ tip j - r := fun he =>
          h (by rw [add_comm]; exact (le_tsub_iff_right hr.1).mp he)
        rw [ite_eq_right hn]
    · rfl

lemma hankel_move (m : ℕ) (a : Axis) (f : Coeff) (r : Point) :
    hankel m (move (step a) f) r = hankel m f (r + step a) +
      ∑ j : Leaf m, if Cross a j r then f (mirror a j r) else 0 := by
  simp only [hankel_apply, read_move, sum_add_distrib]

end TruthMines.Results.TridiscGrowth
