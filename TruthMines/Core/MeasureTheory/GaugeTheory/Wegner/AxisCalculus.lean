module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Cyclic coordinate contractions over the Boolean ring

The primitive on a periodic coordinate is the partial sum starting at zero.
Its forward difference agrees with the original function except for the
full coordinate sum placed at the wrapping link. This is the elementary
one-dimensional cochain homotopy underlying all cubical torus sectors.
-/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.Wegner

open scoped BigOperators

variable {n : ℕ} [NeZero n]

/-- Whole-cycle sum in the canonical representatives of a cyclic coordinate. -/
def cycleSum (f : ZMod n → Bool) : Bool :=
  ∑ j ∈ Finset.range n, f (j : ZMod n)

/-- The discrete integral starting at coordinate zero, before the given site. -/
def primitive (f : ZMod n → Bool) (z : ZMod n) : Bool :=
  ∑ j ∈ Finset.range z.val, f (j : ZMod n)

private theorem sum_difference (f : ZMod n → Bool) (k : ℕ) :
    (∑ j ∈ Finset.range k, (f ((j : ZMod n)+1)+f (j : ZMod n))) =
      f (k : ZMod n) + f 0 := by
  induction k with
  | zero => simp [BooleanRing.add_self]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    calc
      _ = (f (k : ZMod n) + f (k : ZMod n)) +
          (f ((k : ZMod n)+1)+f 0) := by ac_rfl
      _ = _ := by simp [BooleanRing.add_self]

/-- The sum of a periodic forward difference is zero. -/
theorem cycleSum_difference (f : ZMod n → Bool) :
    cycleSum (fun z => f (z+1)+f z) = 0 := by
  rw [cycleSum,sum_difference,ZMod.natCast_self]
  exact BooleanRing.add_self _

/-- Integrating a forward difference recovers the function relative to its
value at the anchor. -/
theorem primitive_difference (f : ZMod n → Bool) (z : ZMod n) :
    primitive (fun q => f (q+1)+f q) z = f z + f 0 := by
  rw [primitive,sum_difference,ZMod.natCast_zmod_val]

/-- The wrapping link carries precisely the obstruction to a cyclic primitive. -/
theorem difference_primitive (f : ZMod n → Bool) (z : ZMod n) :
    primitive f (z+1)+primitive f z =
      f z + (if z.val+1=n then cycleSum f else 0) := by
  have hc : z+1 = (((z.val+1 : ℕ) : ZMod n)) := by simp
  by_cases h : z.val+1=n
  · have hz : z+1 = 0 := by rw [hc,h,ZMod.natCast_self]
    rw [hz,if_pos h]
    have hsum : cycleSum f = primitive f z + f z := by
      unfold cycleSum primitive
      rw [show Finset.range n = Finset.range (z.val+1) by rw [h],Finset.sum_range_succ,ZMod.natCast_zmod_val]
    rw [hsum]
    simp only [primitive,ZMod.val_zero,Finset.range_zero,Finset.sum_empty,zero_add]
    symm
    calc
      _ = (f z+f z) + (∑ j ∈ Finset.range z.val, f (j : ZMod n)) := by ac_rfl
      _ = _ := by simp [BooleanRing.add_self]
  · have hl : z.val+1<n := by have := ZMod.val_lt z; omega
    have hz : (z+1).val = z.val+1 := by rw [hc,ZMod.val_natCast_of_lt hl]
    rw [primitive,primitive,hz,Finset.sum_range_succ,ZMod.natCast_zmod_val,if_neg h]
    calc
      _ = ((∑ j ∈ Finset.range z.val, f (j : ZMod n))+
          (∑ j ∈ Finset.range z.val, f (j : ZMod n))) + f z := by ac_rfl
      _ = _ := by simp [BooleanRing.add_self]

variable {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

/-- Forward coboundary in a single coordinate of the physical torus. -/
def axisDiff (i : Fin 4) (f : Site4D L → Bool) (x : Site4D L) : Bool :=
  f (shiftSite x i)+f x

/-- Sum out one cyclic coordinate. -/
def axisSum (i : Fin 4) (f : Site4D L → Bool) (x : Site4D L) : Bool :=
  cycleSum (fun z => f (Function.update x i z))

/-- Integrate along one coordinate from zero to the current site. -/
def axisPrimitive (i : Fin 4) (f : Site4D L → Bool) (x : Site4D L) : Bool :=
  primitive (fun z => f (Function.update x i z)) (x i)

/-- Projection in degree zero on one axis. -/
def anchor (i : Fin 4) (f : Site4D L → Bool) (x : Site4D L) : Bool :=
  f (Function.update x i 0)

/-- Projection in degree one, supported at the wrapping link. -/
def seamSum (i : Fin 4) (f : Site4D L → Bool) (x : Site4D L) : Bool :=
  if (x i).val+1=L i then axisSum i f x else 0

omit [∀ i, NeZero (L i)] in
theorem axisDiff_comm (i j : Fin 4) (f : Site4D L → Bool) (x : Site4D L) :
    axisDiff i (axisDiff j f) x = axisDiff j (axisDiff i f) x := by
  unfold axisDiff
  rw [shiftSite_comm x i j]
  ac_rfl

theorem axisPrimitive_diff (i : Fin 4) (f : Site4D L → Bool) (x : Site4D L) :
    axisPrimitive i (axisDiff i f) x = f x + anchor i f x := by
  unfold axisPrimitive axisDiff anchor
  have e (z : ZMod (L i)) : shiftSite (Function.update x i z) i = Function.update x i (z+1) := by
    simp [shiftSite]
  rw [show (fun z => f (shiftSite (Function.update x i z) i) + f (Function.update x i z)) =
      (fun z => f (Function.update x i (z+1)) + f (Function.update x i z)) from
        funext (fun z => congrArg (fun y => f y + f (Function.update x i z)) (e z)),
      primitive_difference (fun z => f (Function.update x i z)),Function.update_eq_self]

theorem axisDiff_primitive (i : Fin 4) (f : Site4D L → Bool) (x : Site4D L) :
    axisDiff i (axisPrimitive i f) x = f x + seamSum i f x := by
  unfold axisDiff axisPrimitive seamSum axisSum
  have e (z : ZMod (L i)) :
      Function.update (shiftSite x i) i z = Function.update x i z := by simp [shiftSite]
  simp_rw [e]
  rw [show (shiftSite x i) i = x i+1 by simp [shiftSite], difference_primitive]
  simp

theorem axisSum_diff (i : Fin 4) (f : Site4D L → Bool) (x : Site4D L) :
    axisSum i (axisDiff i f) x = 0 := by
  unfold axisSum axisDiff
  have e (z : ZMod (L i)) : shiftSite (Function.update x i z) i = Function.update x i (z+1) := by
    simp [shiftSite]
  rw [show (fun z => f (shiftSite (Function.update x i z) i) + f (Function.update x i z)) =
      (fun z => f (Function.update x i (z+1)) + f (Function.update x i z)) from
        funext (fun z => congrArg (fun y => f y + f (Function.update x i z)) (e z)),
      cycleSum_difference (fun z => f (Function.update x i z))]

omit [∀ i, NeZero (L i)] in
theorem axisPrimitive_add (i : Fin 4) (f g : Site4D L → Bool) (x : Site4D L) :
    axisPrimitive i (fun y => f y+g y) x = axisPrimitive i f x + axisPrimitive i g x := by
  unfold axisPrimitive primitive
  rw [Finset.sum_add_distrib]

omit [∀ i, NeZero (L i)] in
theorem axisPrimitive_sum {A : Type*} (s : Finset A) (i : Fin 4)
    (f : A → Site4D L → Bool) (x : Site4D L) :
    axisPrimitive i (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, axisPrimitive i (f a) x := by
  unfold axisPrimitive primitive
  rw [Finset.sum_comm]

omit [∀ i, NeZero (L i)] in
theorem axisPrimitive_comm_diff {i j : Fin 4} (hij : i ≠ j)
    (f : Site4D L → Bool) (x : Site4D L) :
    axisPrimitive i (axisDiff j f) x = axisDiff j (axisPrimitive i f) x := by
  unfold axisPrimitive primitive axisDiff
  dsimp only
  rw [show (shiftSite x j) i = x i by simp [shiftSite, Function.update_of_ne hij]]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have e : shiftSite (Function.update x i (k : ZMod (L i))) j =
      Function.update (shiftSite x j) i (k : ZMod (L i)) := by
    unfold shiftSite
    rw [Function.update_of_ne hij.symm,Function.update_comm hij]
  rw [e]

end TruthMines.Core.MeasureTheory.GaugeTheory.Wegner
