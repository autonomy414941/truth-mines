module

public import TruthMines.Results.RingSpinMoments.Statement.Symbol

/-! Linear differential responses at infinity, written on components in the
Cartesian frame after removing the common decay factor. -/
@[expose] public noncomputable section
open Matrix
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


abbrev Tensor := Slot → Slot → FieldFn

/-- Repeated physical derivative acting on a component with t divided
out, using the ordered list of coordinate directions w. -/
def iterAct : {d : ℕ} → Word d → FieldFn → FieldFn
  | 0, _, f => f
  | d+1, w, f => act (w 0) (iterAct (d := d) (fun i => w i.succ) f)

/-- Scalar field times a fixed matrix. -/
def times (f : FieldFn) (M : Mat) : MatFn :=
  Matrix.of fun i j => M i j • f

/-- A differential monomial on an extended two-tensor, with arbitrary
constant coefficients. -/
def response {d : ℕ} (L : Operator d) (T : Tensor) (i : Axis) : MatFn :=
  ∑ p, ∑ q, ∑ w, ∑ j, ∑ k,
    times (L w p q i j k • iterAct w (T p q)) (bivector j k)

/-- The first-derivative spatial two-tensor slot may contain the
anisotropic tensor B and arbitrary trace. All scalar and vector slots
are free. At other differential orders even the spatial tensor is free.
This allows metric curvature and all its derivatives. -/
structure Correction (B : MatFn) where
  order : ℕ
  coefficients : Operator order
  invariant : Isotropic coefficients
  input : Tensor
  first : order = 1 → ∃ (c : ℂ) (f : FieldFn), ∀ i j,
    input (some i) (some j) = c • B i j + if i = j then f else 0

def Correction.apply {B : MatFn} (C : Correction B) : Axis → MatFn :=
  response C.coefficients C.input

def corrections {B : MatFn} (cs : List (Correction B)) : Axis → MatFn :=
  (cs.map Correction.apply).sum

end Kelvin

end TruthMines.Results.RingSpinMoments
