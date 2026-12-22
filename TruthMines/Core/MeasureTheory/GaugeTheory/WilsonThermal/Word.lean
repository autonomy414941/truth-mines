module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.SliceObs

/-!
# Products and reflections of finite spatial slabs
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal

open scoped InnerProductSpace
open WilsonTransfer
open TruthMines.Core.OperatorTheory.OsterwalderSchrader


/-- A width-`w` word has `w` entries before its terminal multiplier.
Thus both boundary slices are included, also when they coincide. -/
structure Word (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] (N : ℕ) where
  front : List (SliceObs S N)
  last : SliceObs S N

variable {N : ℕ} {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {β : ℝ}

namespace Word

open SliceObs

def width (x : Word S N) : ℕ := x.front.length

/-- Transfer insertion on the original physical space. -/
def op (β : ℝ) (x : Word S N) :
    gaugeFixed (S := S) (N := N) →L[ℂ] gaugeFixed (S := S) (N := N) :=
  steps β x.front * M x.last

/-- Merge the terminal and initial functions on the shared slice. -/
def join (x y : Word S N) : Word S N :=
  match y.front with
  | [] => ⟨x.front, x.last * y.last⟩
  | f :: l => ⟨x.front ++ (x.last * f) :: l, y.last⟩

@[simp] theorem width_join (x y : Word S N) : (x.join y).width = x.width + y.width := by
  obtain ⟨_ | ⟨f, l⟩, g⟩ := y <;> simp [width, join]

@[simp] theorem op_join (β : ℝ) (x y : Word S N) :
    (x.join y).op β = x.op β * y.op β := by
  obtain ⟨_ | ⟨f, l⟩, g⟩ := y <;> simp [op, join, mul_assoc]

/-- A stretch with no observables. -/
def free (n : ℕ) : Word S N := ⟨List.replicate n 1, 1⟩

@[simp] theorem width_free (n : ℕ) : (free (S := S) (N := N) n).width = n := by
  simp [width, free]

@[simp] theorem op_free (β : ℝ) (n : ℕ) :
    (free (S := S) (N := N) n).op β = spatialPhysicalWilsonTransfer β ^ n := by
  simp [op, free]

/-- Reverse the order of all the slices and conjugate the functions. -/
def reflect (x : Word S N) : Word S N :=
  x.front.foldr (fun f y => ⟨y.front ++ [y.last], star f⟩) ⟨[], star x.last⟩

@[simp] theorem width_reflect (x : Word S N) : x.reflect.width = x.width := by
  obtain ⟨l, g⟩ := x
  induction l with
  | nil => rfl
  | cons f l ih =>
    change (Word.mk ((Word.mk l g).reflect.front ++ [(Word.mk l g).reflect.last])
      (star f)).width = l.length + 1
    simpa only [width, List.length_append, List.length_singleton] using congrArg (· + 1) ih

theorem op_reflect (hβ : 0 ≤ β) (x : Word S N) :
    x.reflect.op β = star (x.op β) := by
  obtain ⟨l, g⟩ := x
  have ht : star (spatialPhysicalWilsonTransfer (S := S) (N := N) β) =
      spatialPhysicalWilsonTransfer β := (spatialPhysicalWilsonTransfer_positive hβ).isSelfAdjoint
  induction l with
  | nil => simp [reflect, op]
  | cons f l ih =>
    change (Word.mk ((Word.mk l g).reflect.front ++ [(Word.mk l g).reflect.last])
      (star f)).op β = _
    rw [show (Word.mk (f :: l) g).op β =
        M f * spatialPhysicalWilsonTransfer β * (Word.mk l g).op β by simp [op, mul_assoc]]
    have sm (a b : gaugeFixed (S := S) (N := N) →L[ℂ] gaugeFixed (S := S) (N := N)) :
        star (a*b) = star b * star a := star_mul a b
    rw [sm, ← ih, sm, ht]
    simp [op, mul_assoc]

/-- A reflected slab, a free delay, and the original slab. -/
def reflectedPair (x : Word S N) (n : ℕ) : Word S N := (x.reflect.join (free n)).join x

@[simp] theorem width_reflectedPair (x : Word S N) (n : ℕ) :
    (x.reflectedPair n).width = 2*x.width + n := by
  simp only [reflectedPair, width_join, width_reflect, width_free]
  omega

theorem op_reflectedPair (hβ : 0 ≤ β) (x : Word S N) (n : ℕ) :
    (x.reflectedPair n).op β = star (x.op β) * spatialPhysicalWilsonTransfer β ^ n * x.op β := by
  simp only [reflectedPair, op_join, op_reflect hβ, op_free]

end Word

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal

