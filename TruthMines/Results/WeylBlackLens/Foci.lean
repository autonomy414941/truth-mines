module

public import TruthMines.Results.WeylBlackLens.Differentials
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polar coordinates at a point of the Weyl axis
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

variable {p : Plane} {i : ℝ}

@[fun_prop] theorem rad_cont (i : ℝ) : Continuous (rad i) := by unfold rad; fun_prop

theorem rad_sq (i : ℝ) (p : Plane) : rad i p ^ 2 = p.1^2+(p.2-i)^2 :=
  Real.sq_sqrt (by positivity)

theorem rad_axis (i x : ℝ) : rad i (0,x) = |x-i| := by
  simp [rad,Real.sqrt_sq_eq_abs]

theorem rad_open (i : ℝ) (hp : 0 < p.1) : 0 < rad i p := by unfold rad; positivity

theorem rad_ne (h : smoothPoint {0,1} p) (hi : i ∈ ({0,1} : Finset ℝ)) : rad i p ≠ 0 := by
  rcases h.1.eq_or_lt with he|he
  · have hn : p.2-i ≠ 0 := sub_ne_zero.mpr (fun ht => h.2 he.symm (ht ▸ hi))
    unfold rad
    positivity
  · exact (rad_open i he).ne'

theorem trig (h : rad i p ≠ 0) : cs i p ^ 2 + sn i p ^ 2 = 1 := by
  unfold cs sn
  field_simp
  rw [rad_sq]
  ring

theorem trig_bound (i : ℝ) (p : Plane) : |cs i p| ≤ 1 ∧ |sn i p| ≤ 1 := by
  by_cases h : rad i p = 0
  · simp [cs,sn,h]
  · have hh := trig h
    rw [abs_le,abs_le]
    constructor <;> constructor <;> nlinarith [sq_nonneg (cs i p),sq_nonneg (sn i p)]

theorem rad_diff (h : rad i p ≠ 0) : Diff (rad i) p (sn i p) (cs i p) := by
  have hn : p.1^2+(p.2-i)^2 ≠ 0 := by rw [← rad_sq]; exact pow_ne_zero 2 h
  have hh := ((Diff.fst p).square.add (Diff.shifted p i).square).sqrt hn
  simp only [mul_one,mul_zero,add_zero,zero_add] at hh
  unfold rad cs sn
  unfold rad
  convert hh using 1 <;> ring

theorem cs_diff (h : rad i p ≠ 0) :
    Diff (cs i) p (-((p.2-i)*p.1)/rad i p^3) (p.1^2/rad i p^3) := by
  have hh := (Diff.shifted p i).div (rad_diff h) h
  unfold cs
  convert hh using 1
  · simp only [sn]
    field_simp
    ring
  · simp only [cs]
    field_simp
    nlinarith [rad_sq i p]

theorem sn_diff (h : rad i p ≠ 0) :
    Diff (sn i) p ((p.2-i)^2/rad i p^3) (-((p.2-i)*p.1)/rad i p^3) := by
  have hh := (Diff.fst p).div (rad_diff h) h
  unfold sn
  convert hh using 1
  · simp only [sn]
    field_simp
    nlinarith [rad_sq i p]
  · simp only [cs]
    field_simp
    ring

end

end TruthMines.Results.WeylBlackLens
