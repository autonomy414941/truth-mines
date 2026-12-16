module

public import TruthMines.AdderRenyi.Product

/-!
# Binary integer sums, power tilts and consistency tests
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderRenyi

open Finset Function Real
open scoped Classical

open Sandglass

/-- Coordinatewise integer addition. -/
def symbol (x y : Bool) : Fin 3 :=
  ⟨x.toNat + y.toNat, by cases x <;> cases y <;> decide⟩

def output {I : Type} (x y : I → Bool) : I → Fin 3 :=
  fun i ↦ symbol (x i) (y i)

/-- The density of the uniform law on the possible first bits given s,
relative to a fair bit. -/
def test (s : Fin 3) (x : Bool) : ℝ :=
  if s = 1 then 1 else if s = symbol x x then 2 else 0

theorem test_nonneg (s : Fin 3) (x : Bool) : 0 ≤ test s x := by
  unfold test
  split_ifs <;> norm_num

def fairSum (s : Fin 3) : ℝ := if s = 1 then 1/2 else 1/4

theorem fairSum_pos (s : Fin 3) : 0 < fairSum s := by
  unfold fairSum
  split <;> norm_num

structure Tilt where
  t : ℝ
  pos : 0 < t
  le : t ≤ 1

namespace Tilt

variable (v : Tilt)

def sumLaw : Law (Fin 3) where
  w s := (if s = 1 then 2 * v.t else 1) / (2 * (1 + v.t))
  nonneg s := by have := v.pos; split <;> positivity
  total := by
    have := v.pos
    norm_num [Fin.sum_univ_succ]
    field_simp
    ring

/-- Keep each coordinate with probability 1−t. -/
def retain : Law Bool where
  w b := if b then 1 - v.t else v.t
  nonneg b := by split; exact sub_nonneg.mpr v.le; exact v.pos.le
  total := by simp

/-- After absorbing the density ratio, the remaining masks have a different law. -/
def mark : Law Bool where
  w b := (if b then 1 - v.t else 2 * v.t) / (1 + v.t)
  nonneg b := by
    have := v.pos
    have := sub_nonneg.mpr v.le
    split <;> positivity
  total := by
    have := v.pos
    simp
    field_simp
    ring

theorem mean_test (x : Bool) : v.sumLaw.mean (fun s ↦ test s x) = 1 := by
  have := v.pos
  cases x <;> norm_num [Law.mean, sumLaw, Fin.sum_univ_succ, test, symbol] <;>
    field_simp
  ring

def ratio (s : Fin 3) := v.sumLaw.w s / fairSum s

theorem ratio_nonneg (s : Fin 3) : 0 ≤ v.ratio s :=
  div_nonneg (v.sumLaw.nonneg _) (fairSum_pos _).le

end Tilt

end TruthMines.AdderRenyi
