module

public import TruthMines.BiquadraticDicksonK3.Trace
public import TruthMines.BiquadraticDicksonK3.Eigen
import Mathlib.Tactic.Ring

/-!
# The two pull-push correspondences

Pull the form back along the projection after a first-factor
rotation and its inverse. Add the results and take the normalized
field trace along the original projection. These are operations on
the entire rational exterior line, including nonconstant multiples
of the plane form.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

private theorem sub_double_smul {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (a : F) (x : V) : (1 - (a + a)) • x = x - (a • x + a • x) := by
  rw [sub_smul, add_smul, one_smul]

namespace Parameters

variable {K : Type*} [Field K] [CharZero K] (p : Parameters K)

abbrev Forms := TwoForm (Plane.ground p.b p.c)

def coordinate (w : p.Forms) : Plane p.b p.c :=
  (Plane.omega_basis p.b p.c p.plane_w_ne w).choose

theorem coordinate_spec (w : p.Forms) : p.coordinate w • Plane.omega p.b p.c = w :=
  (Plane.omega_basis p.b p.c p.plane_w_ne w).choose_spec.1

theorem coordinate_smul (a : Plane p.b p.c) : p.coordinate (a • Plane.omega p.b p.c) = a :=
  smul_left_injective _ p.omega_ne (p.coordinate_spec _)

theorem coordinate_add (w z : p.Forms) : p.coordinate (w + z) = p.coordinate w + p.coordinate z := by
  apply smul_left_injective _ p.omega_ne
  simp only [add_smul, coordinate_spec]

/-- Pullback along the projection preceded by a first-factor rotation. -/
def rotatePull (g : Deck K) (w : p.Forms) : TwoForm p.const :=
  p.rotation g 1 (p.projection.hom (p.coordinate w)) • p.orbit g 1

theorem rotatePull_add (g : Deck K) (w z : p.Forms) :
    p.rotatePull g (w + z) = p.rotatePull g w + p.rotatePull g z := by
  simp only [rotatePull, coordinate_add, map_add, add_smul]

theorem rotatePull_const (g : Deck K) (a : K) :
    p.rotatePull g (Plane.ground p.b p.c a • Plane.omega p.b p.c) = p.const a • p.orbit g 1 := by
  rw [rotatePull, coordinate_smul, PlaneMap.constants, rotation_const]

def correspondence (g : Deck K) : p.Forms →+ p.Forms where
  toFun w := p.average (p.rotatePull g w + p.rotatePull g⁻¹ w)
  map_zero' := by
    have e : p.coordinate 0 = 0 := by simpa using p.coordinate_smul 0
    simp [rotatePull, e, average]
  map_add' w z := by rw [rotatePull_add, rotatePull_add, add_add_add_comm, average_add]

/-- The linear combination with eigenvalue whose square is five. -/
def complement (g : Deck K) : p.Forms →+ p.Forms :=
  AddMonoidHom.id p.Forms - (p.correspondence g + p.correspondence g)

variable [IsAlgClosed K]

theorem correspondence_const {g : Deck K} {b : K} (a : K)
    (h : p.orbit g 1 + p.orbit g⁻¹ 1 = p.const b • p.pulled) :
    p.correspondence g (Plane.ground p.b p.c a • Plane.omega p.b p.c) =
      Plane.ground p.b p.c (a * b) • Plane.omega p.b p.c := by
  change p.average (p.rotatePull g _ + p.rotatePull g⁻¹ _) = _
  rw [rotatePull_const, rotatePull_const, ← smul_add, h, smul_smul, ← map_mul, average_const]

variable {u v : K}

theorem x_eigen (hu : IsPrimitiveRoot u 8) :
    p.correspondence (xDeck hu) (Plane.omega p.b p.c) =
      Plane.ground p.b p.c (alpha u) • Plane.omega p.b p.c := by
  simpa using p.correspondence_const 1 (p.x_action hu)

theorem v_eigen (hv : IsPrimitiveRoot v 10) :
    p.correspondence (vDeck hv) (Plane.omega p.b p.c) =
      Plane.ground p.b p.c (beta v) • Plane.omega p.b p.c := by
  simpa using p.correspondence_const 1 (p.v_action hv)

theorem complement_eigen (hv : IsPrimitiveRoot v 10) :
    p.complement (vDeck hv) (Plane.omega p.b p.c) =
      Plane.ground p.b p.c (1 - 2 * beta v) • Plane.omega p.b p.c := by
  change Plane.omega p.b p.c - (p.correspondence (vDeck hv) (Plane.omega p.b p.c) +
    p.correspondence (vDeck hv) (Plane.omega p.b p.c)) = _
  rw [v_eigen, map_sub, map_one, two_mul, map_add]
  exact (sub_double_smul (Plane.ground p.b p.c (beta v)) (Plane.omega p.b p.c)).symm

theorem product_eigen (hu : IsPrimitiveRoot u 8) (hv : IsPrimitiveRoot v 10) :
    p.correspondence (xDeck hu) (p.complement (vDeck hv) (Plane.omega p.b p.c)) =
      Plane.ground p.b p.c (alpha u * (1 - 2 * beta v)) • Plane.omega p.b p.c := by
  rw [p.complement_eigen hv, p.correspondence_const _ (p.x_action hu), mul_comm]

end Parameters


end TruthMines.BiquadraticDicksonK3
