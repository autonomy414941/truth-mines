module

public import TruthMines.Core.InformationTheory.FiniteEntropy
public import TruthMines.Core.LinearAlgebra.Unitary
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Local assignment tests for opposite exchange symmetries on a path. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.SwapComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

variable {A B Q E T J : Type} [Fintype A] [Fintype B] [Fintype Q] [Fintype E]
  [Fintype T] [Fintype J]

abbrev Vec (I : Type) := EuclideanSpace ℂ I

def prodVec (x : Vec A) (u : Vec B) : Vec (A × B) :=
  WithLp.toLp 2 fun p => x p.1 * u p.2

def slice (w : Vec (A × B)) (b : B) : Vec A :=
  WithLp.toLp 2 fun i => w (i,b)

def record (v : Vec A) (w : Vec (A × B)) : Vec B :=
  WithLp.toLp 2 fun b => ⟪v, slice w b⟫_ℂ

/-- Probability of seeing a specified codeword at the shared vertex. -/
def prob (v : Vec A) (w : Vec (A × B)) : ℝ := ‖record v w‖ ^ 2

/-- The alphabet has a distinguished value and |J| alternatives. -/
abbrev Letter (J : Type) := Option J

def atom (j : Letter J) : Vec (Letter J) := EuclideanSpace.single j 1

/-- The logical assignments whose images are assessed on individual edges. -/
def pair (b : Bool) (j : J) : Vec (Letter J × Letter J) :=
  (↑(Real.sqrt 2)⁻¹ : ℂ) •
    (prodVec (atom none) (atom (some j)) +
     (if b then -1 else 1 : ℂ) • prodVec (atom (some j)) (atom none))

def good (b : Bool) (w : Vec (A × A)) : Prop :=
  ‖w‖ = 1 ∧ ∀ i j, w (j,i) = (if b then -1 else 1 : ℂ) * w (i,j)

abbrev Triple (A : Type) := A × A × A

/-- Exchange the centre (first coordinate) with one of its two neighbours. -/
def exchange (b : Bool) (w : Vec (Triple A)) : Vec (Triple A) :=
  WithLp.toLp 2 fun ⟨x,y,z⟩ => if b then w (z,y,x) else w (y,x,z)

/-- Mean of the antisymmetric projector on the left and the symmetric
projector on the right, evaluated on a unit vector. -/
def logical (w : Vec (Triple A)) : ℝ :=
  (2 - (⟪w,exchange false w - exchange true w⟫_ℂ).re) / 4

/-- Each term sends a q-dimensional subsystem of the centre to a joint
binary measurement with the unrestricted private register B. The energy
uses the Hermitian part of a contraction, rescaled from [-1,1] to [0,1].
Every binary effect M is included by using 2M-I. -/
structure Tester (A B Q E T : Type)
    [Fintype A] [Fintype B] [Fintype Q] [Fintype E] [Fintype T] where
  law : Law T
  read : T → Vec A →ₗᵢ[ℂ] Vec (Q × E)
  op : T → Module.End ℂ (Vec (Q × B))
  contract : ∀ t u, ‖op t u‖ ≤ ‖u‖

/-- The column indexed by e of the joint state after the readout. -/
def observed (U : Vec A →ₗᵢ[ℂ] Vec (Q × E)) (w : Vec (A × B)) (e : E) : Vec (Q × B) :=
  WithLp.toLp 2 fun p => U (slice w p.2) (p.1,e)

def Tester.form (H : Tester A B Q E T) (t : T) (x y : Vec (A × B)) : ℂ :=
  ∑ e, ⟪observed (H.read t) x e, H.op t (observed (H.read t) y e)⟫_ℂ

def Tester.energy (H : Tester A B Q E T) (w : Vec (A × B)) : ℝ :=
  H.law.mean fun t => (1 + (H.form t w w).re) / 2

/-- Positive deficits on the two outcomes of the logical assignment.
No preservation of off-diagonal entries or purification is required. -/
def missing (v : Letter J → Vec A) (w : Vec (A × B)) (b : Bool) (j : J) : ℝ :=
  let loss := fun i => max 0 (prob (atom i) (pair b j) - prob (v i) w)
  loss none + loss (some j)

def avg [Nonempty J] (f : Bool → J → ℝ) : ℝ :=
  (Law.uniform Bool).mean fun b => (Law.uniform J).mean (f b)

/-- The logical gap, exact local assignments, and a universal upper bound
on joint physical soundness from their separate energies and probability
deficits. The two copies of B are disjoint. The conclusion uses one
product assignment to all three registers and a single centre value. -/
def Claim.signedSwap : Prop :=
  ∀ (J : Type) [Fintype J] [Nonempty J],
    (∀ w : Vec (Triple (Letter J)), ‖w‖ = 1 → (2 - Real.sqrt 3)/4 ≤ logical w) ∧
    (∀ (b : Bool) (j : J), good b (pair b j)) ∧
    ∀ (A B Q E T : Type) [Fintype A] [Fintype B] [Fintype Q] [Fintype E]
      [Fintype T] [Nonempty Q] [Nonempty B]
      (H : Bool → Tester A B Q E T) (v : Letter J → Vec A)
      (w : Bool → J → Vec (A × B)), Orthonormal ℂ v → (∀ b j, ‖w b j‖ = 1) →
      let a := avg fun b j => (H b).energy (w b j)
      let η := avg fun b j => missing v (w b j) b j
      ∃ (i : Letter J) (u : Bool → Vec B), (∀ b, ‖u b‖ = 1) ∧
        (Law.uniform Bool).mean (fun b => (H b).energy (prodVec (v i) (u b))) ≤
        a + Real.sqrt (2 * η) +
          Real.sqrt ((Fintype.card Q : ℝ)^2 - 1) / (2 * Real.sqrt (Fintype.card J))

end TruthMines.Results.SwapComposition
