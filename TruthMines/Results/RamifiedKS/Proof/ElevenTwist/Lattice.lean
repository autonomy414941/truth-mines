module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Forms

/-!
# Root lifts for a nonsquare-discriminant four-space

The basis uses 1,u on each axis for u² = 1+u. The last reflection
appears twice. Recording the relation on the K3 lattice controls
the local system on the entire orthogonal complement as well.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


/-- The action induced on the integral rank-n system by a local isometry. -/
structure LiftAt {n : ℕ} (b : Rect 20 n) (x : Sq n) (a : Sq 20) : Prop where
  order : a * a = 1
  preserves : aᵀ * k3 * a = k3
  agrees : a * b = b * x

/-- At a finite cone point the lift belongs to the Weyl group. -/
structure FiniteLift {n : ℕ} (b : Rect 20 n) (x : Sq n) (a : Sq 20) : Prop extends LiftAt b x a where
  weyl : Weyl k3 a
  roots : ∃ (k : ℕ) (R : Rect 20 k), OrthogonalRoots k3 a R

theorem finiteLift_of_roots {n : ℕ} {b : Rect 20 n} {x : Sq n} {a : Sq 20}
    {k : ℕ} {R : Rect 20 k} (hr : OrthogonalRoots k3 a R)
    (e : a * b = b * x) : FiniteLift b x a :=
  ⟨⟨hr.involution, hr.isometry k3_symm, e⟩, hr.weyl, k, R, hr⟩

theorem marking_injective {n : ℕ} {b : Rect 20 n} {q t : Sq n} {d : ℤ}
    (hg : bᵀ * k3 * b = q) (ht : t * q = d • (1 : Sq n)) (hd : d ≠ 0) :
    Function.Injective b.mulVec := by
  intro x y h
  have he := congrArg (fun z => t *ᵥ (bᵀ * k3) *ᵥ z) h
  change t *ᵥ (bᵀ * k3) *ᵥ b *ᵥ x = t *ᵥ (bᵀ * k3) *ᵥ b *ᵥ y at he
  simp only [Matrix.mulVec_mulVec, hg, ht, Matrix.smul_mulVec, Matrix.one_mulVec] at he
  funext i
  exact mul_left_cancel₀ hd (congrFun he i)

def eight : Rect 8 8 := Entries.read 8 8
  [[-6, -4, -2, -5, -4, -10, -2, -5],
   [-4, -10, -5, -7, -10, -14, -5, -7],
   [-2, -5, -2, 0, -3, -2, -3, -2],
   [-5, -7, 0, -2, -2, -5, -2, -5],
   [-4, -10, -3, -2, -6, -4, -5, -7],
   [-10, -14, -2, -5, -4, -10, -7, -12],
   [-2, -5, -3, -2, -5, -7, -6, -4],
   [-5, -7, -2, -5, -7, -12, -4, -10]]

def scaled : Rect 8 8 := Entries.read 8 8
  [[-26, -32, -16, -29, -32, -58, -16, -29],
   [-32, -58, -29, -45, -58, -90, -29, -45],
   [-16, -29, -6, -4, -13, -16, -13, -16],
   [-29, -45, -4, -10, -16, -29, -16, -29],
   [-32, -58, -13, -16, -26, -32, -29, -45],
   [-58, -90, -16, -29, -32, -58, -45, -74],
   [-16, -29, -13, -16, -29, -45, -26, -32],
   [-29, -45, -16, -29, -45, -74, -32, -58]]

def axis1 : Rect 8 8 := Entries.read 8 8
  [[-1, 0, 0, -1, 0, -2, 0, -1],
   [0, -1, -1, -1, -2, -2, -1, -1],
   [0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 1, 0, 0, 0, 0],
   [0, 0, 0, 0, 1, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 1]]

def axis2 : Rect 8 8 := Entries.read 8 8
  [[1, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0, 0, 0],
   [-2, -5, -1, 0, -3, -2, -3, -2],
   [-5, -7, 0, -1, -2, -5, -2, -5],
   [0, 0, 0, 0, 1, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 1]]

def axis3 : Rect 8 8 := Entries.read 8 8
  [[1, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 1, 0, 0, 0, 0],
   [0, -2, -1, 0, -1, 0, -1, -1],
   [-2, -2, 0, -1, 0, -1, -1, -2],
   [0, 0, 0, 0, 0, 0, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 1]]

def axis4 : Rect 8 8 := Entries.read 8 8
  [[1, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 1, 0, 0, 0, 0],
   [0, 0, 0, 0, 1, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0],
   [0, -1, -1, 0, -1, -1, -1, 0],
   [-1, -1, 0, -1, -1, -2, 0, -1]]

def Lifts (g : Sq 8) : Prop :=
  ∃ (b : Rect 20 8) (a₁ a₂ a₃ a₄ : Sq 20),
    Function.Injective b.mulVec ∧ bᵀ * k3 * b = g ∧
    FiniteLift b axis1 a₁ ∧ FiniteLift b axis2 a₂ ∧
    FiniteLift b axis3 a₃ ∧ FiniteLift b axis4 a₄ ∧
    (a₁ * a₂ * a₃ * a₄ * a₄) ^ 10 = 1

end Bend

end

end TruthMines.ElevenTwist
