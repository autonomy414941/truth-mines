/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo.CubeWalsh
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Genuine twelve-link cube, Bianchi cycle and finite conjugation table

Every positive edge of the actual binary 3-cube is assigned an element
of one group, in particular SU(2). Negative edges are inverses of those
same links. All near/far face holonomies are words in these twelve links.
The spanning-tree and 48 conjugation-word assertions below are universal
group identities, not sampled numerical SU(2) tests.
-/

@[expose] public section
open Finset
open scoped BigOperators

namespace TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo

abbrev CubeLinks (G : Type*) := Fin 3 → Bool → Bool → G

def flipVertex (v : CubeVertex) (i : Fin 3) : CubeVertex :=
  if i=0 then (!v.1,v.2.1,v.2.2)
  else if i=1 then (v.1,!v.2.1,v.2.2)
  else (v.1,v.2.1,!v.2.2)

def startVertex (i : Fin 3) (a b : Bool) : CubeVertex :=
  if i=0 then (false,a,b) else if i=1 then (a,false,b) else (a,b,false)

def vertexBit (v : CubeVertex) (i : Fin 3) : Bool :=
  if i=0 then v.1 else if i=1 then v.2.1 else v.2.2

def signedCubeLink {G : Type*} [Group G] (U : CubeLinks G) (v : CubeVertex) (i : Fin 3) : G :=
  let g := if i=0 then U i v.2.1 v.2.2
    else if i=1 then U i v.1 v.2.2 else U i v.1 v.2.1
  if vertexBit v i then g⁻¹ else g

theorem flipVertex_flip (v : CubeVertex) (i : Fin 3) :
    flipVertex (flipVertex v i) i = v := by
  rcases v with ⟨a,b,c⟩
  fin_cases i <;> simp [flipVertex]

theorem flipVertex_comm (v : CubeVertex) (i j : Fin 3) :
    flipVertex (flipVertex v i) j = flipVertex (flipVertex v j) i := by
  rcases v with ⟨a,b,c⟩
  fin_cases i <;> fin_cases j <;> simp [flipVertex]

theorem signedCubeLink_flip {G : Type*} [Group G] (U : CubeLinks G) (v : CubeVertex) (i : Fin 3) :
    signedCubeLink U (flipVertex v i) i = (signedCubeLink U v i)⁻¹ := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> fin_cases i <;>
    simp [signedCubeLink,flipVertex,vertexBit]

def cubePlaquette {G : Type*} [Group G] (U : CubeLinks G) (v : CubeVertex) (i j : Fin 3) : G :=
  signedCubeLink U v i * signedCubeLink U (flipVertex v i) j *
    (signedCubeLink U (flipVertex v j) i)⁻¹ * (signedCubeLink U v j)⁻¹

def cubeFarPlaquette {G : Type*} [Group G] (U : CubeLinks G) (v : CubeVertex) (i j k : Fin 3) : G :=
  signedCubeLink U v k * cubePlaquette U (flipVertex v k) i j *
    (signedCubeLink U v k)⁻¹

def nearFace {G : Type*} [Group G] (U : CubeLinks G) (v : CubeVertex) (i : Fin 3) : G :=
  if i=0 then cubePlaquette U v 1 2
  else if i=1 then cubePlaquette U v 2 0 else cubePlaquette U v 0 1

def farFace {G : Type*} [Group G] (U : CubeLinks G) (v : CubeVertex) (i : Fin 3) : G :=
  if i=0 then cubeFarPlaquette U v 1 2 0
  else if i=1 then cubeFarPlaquette U v 2 0 1 else cubeFarPlaquette U v 0 1 2

/-- The exact noncommutative Bianchi cycle of the six faces at each corner. -/
theorem twelveLink_cube_bianchi {G : Type*} [Group G] (U : CubeLinks G) (v : CubeVertex) :
    nearFace U v 2 * (farFace U v 1)⁻¹ * nearFace U v 0 =
      farFace U v 0 * (nearFace U v 1)⁻¹ * farFace U v 2 := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;>
    simp [nearFace,farFace,cubePlaquette,cubeFarPlaquette,signedCubeLink,flipVertex,vertexBit] <;> group

def cubeGauge {G : Type*} [Group G] (g : CubeVertex → G) (U : CubeLinks G) : CubeLinks G :=
  fun i a b => g (startVertex i a b) * U i a b * (g (flipVertex (startVertex i a b) i))⁻¹

theorem signedCubeLink_gauge {G : Type*} [Group G] (g : CubeVertex → G)
    (U : CubeLinks G) (v : CubeVertex) (i : Fin 3) :
    signedCubeLink (cubeGauge g U) v i =
      g v * signedCubeLink U v i * (g (flipVertex v i))⁻¹ := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> fin_cases i <;>
    simp [signedCubeLink,cubeGauge,startVertex,flipVertex,vertexBit] <;> group

theorem cubePlaquette_gauge {G : Type*} [Group G] (g : CubeVertex → G)
    (U : CubeLinks G) (v : CubeVertex) (i j : Fin 3) :
    cubePlaquette (cubeGauge g U) v i j = g v * cubePlaquette U v i j * (g v)⁻¹ := by
  simp only [cubePlaquette,signedCubeLink_gauge]
  rw [flipVertex_comm v j i]
  group

theorem cubeFarPlaquette_gauge {G : Type*} [Group G] (g : CubeVertex → G)
    (U : CubeLinks G) (v : CubeVertex) (i j k : Fin 3) :
    cubeFarPlaquette (cubeGauge g U) v i j k =
      g v * cubeFarPlaquette U v i j k * (g v)⁻¹ := by
  simp only [cubeFarPlaquette,signedCubeLink_gauge,cubePlaquette_gauge]
  group

/-- Explicit root-to-vertex path along the seven chosen tree edges:
first x at y=z=0, then y at z=0, then z. -/
def treeGauge {G : Type*} [Group G] (U : CubeLinks G) (v : CubeVertex) : G :=
  (if v.1 then U 0 false false else 1) *
    (if v.2.1 then U 1 v.1 false else 1) *
    (if v.2.2 then U 2 v.1 v.2.1 else 1)

def IsCubeTreeGauge {G : Type*} [Group G] (U : CubeLinks G) : Prop :=
  U 0 false false = 1 ∧ (∀ a, U 1 a false = 1) ∧ (∀ a b, U 2 a b = 1)

theorem cube_tree_gauge_exists {G : Type*} [Group G] (U : CubeLinks G) :
    IsCubeTreeGauge (cubeGauge (treeGauge U) U) := by
  refine ⟨?_,?_,?_⟩
  · simp [cubeGauge,startVertex,flipVertex,treeGauge]
  · intro a; cases a <;> simp [cubeGauge,startVertex,flipVertex,treeGauge]
  · intro a b; cases a <;> cases b <;>
      simp [cubeGauge,startVertex,flipVertex,treeGauge]

def normalizedCube {G : Type*} [Group G] (P : Fin 5 → G) : CubeLinks G :=
  fun i a b =>
    if i=0 then
      if a then (if b then P 3*(P 4)⁻¹ else (P 4)⁻¹)
      else if b then P 2 else 1
    else if i=1 then
      if b then (if a then (P 1)⁻¹ else (P 0)⁻¹) else 1
    else 1

theorem normalizedCube_surjective_on_tree {G : Type*} [Group G]
    (U : CubeLinks G) (hU : IsCubeTreeGauge U) :
    ∃ P : Fin 5 → G, normalizedCube P = U := by
  let P : Fin 5 → G := ![(U 1 false true)⁻¹,(U 1 true true)⁻¹,
    U 0 false true,U 0 true true*(U 0 true false)⁻¹,(U 0 true false)⁻¹]
  refine ⟨P,?_⟩
  funext i a b
  fin_cases i <;> cases a <;> cases b <;>
    simp [P,normalizedCube,hU.1,hU.2.1,hU.2.2,mul_assoc]

def baseFace {G : Type*} [Group G] (P : Fin 5 → G) (f : Fin 6) : G :=
  ![P 0,P 1,P 2,P 3,P 4,P 2*(P 1)⁻¹*P 4*(P 3)⁻¹*P 0] f

def vertexNumber (v : CubeVertex) : ℕ :=
  (if v.1 then 4 else 0)+(if v.2.1 then 2 else 0)+(if v.2.2 then 1 else 0)

def baseFaceIndex (v : CubeVertex) (isFar : Bool) (i : Fin 3) : Fin 6 :=
  ⟨2*i.val + (if vertexBit v i = isFar then 0 else 1), by
    have hi := i.isLt
    split <;> omega⟩

def faceOrientation (v : CubeVertex) (i : Fin 3) : Bool :=
  if i=0 then v.2.1 == v.2.2 else if i=1 then v.2.2 == v.1 else v.1 == v.2.1

def orientedBaseFace {G : Type*} [Group G] (P : Fin 5 → G)
    (v : CubeVertex) (isFar : Bool) (i : Fin 3) : G :=
  if faceOrientation v i then baseFace P (baseFaceIndex v isFar i)
  else (baseFace P (baseFaceIndex v isFar i))⁻¹

abbrev CWord := List (Fin 5 × Bool)

def cubeWordTable : List CWord :=
[
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(2, true)],
  [(0, false)],
  [],
  [],
  [],
  [],
  [(4, false)],
  [],
  [(0, true)],
  [],
  [],
  [(0, true)],
  [(3, true), (4, false)],
  [(0, true)],
  [],
  [],
  [],
  [],
  [],
  [(4, true)],
  [(2, false)],
  [],
  [],
  [(2, false)],
  [(2, false)],
  [(1, false), (4, true)],
  [],
  [],
  [(4, true)],
  [],
  [(4, true)],
  [],
  [(1, true), (2, false)],
  [],
  [(4, true)],
  [(1, true), (2, false)],
  [(4, true), (3, false)],
  [(1, true)],
  []
]

def cubeConjugator (v : CubeVertex) (isFar : Bool) (i : Fin 3) : CWord :=
  cubeWordTable.getD (6*vertexNumber v+(if isFar then 3 else 0)+i.val) []

def cubeWordEval {G : Type*} [Group G] (P : Fin 5 → G) : CWord → G
  | [] => 1
  | (i,b)::w => (if b then P i else (P i)⁻¹)*cubeWordEval P w

def vertexFace {G : Type*} [Group G] (U : CubeLinks G)
    (v : CubeVertex) (isFar : Bool) (i : Fin 3) : G :=
  if isFar then farFace U v i else nearFace U v i

/-- All 48 actual corner-face words have the certified conjugators of
length at most two in the chosen tree gauge. -/
theorem cube_conjugation_table {G : Type*} [Group G] (P : Fin 5 → G)
    (v : CubeVertex) (isFar : Bool) (i : Fin 3) :
    vertexFace (normalizedCube P) v isFar i =
      cubeWordEval P (cubeConjugator v isFar i) * orientedBaseFace P v isFar i *
        (cubeWordEval P (cubeConjugator v isFar i))⁻¹ := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> cases isFar <;> fin_cases i <;>
    simp [vertexFace,nearFace,farFace,cubePlaquette,cubeFarPlaquette,signedCubeLink,flipVertex,vertexBit,
      normalizedCube,cubeWordEval,cubeConjugator,cubeWordTable,vertexNumber,
      orientedBaseFace,baseFace,baseFaceIndex,faceOrientation] <;> group

theorem cube_conjugation_length (v : CubeVertex) (isFar : Bool) (i : Fin 3) :
    (cubeConjugator v isFar i).length ≤ 2 := by
  revert v isFar i
  decide

theorem cube_conjugation_counts :
    ((Finset.univ : Finset (CubeVertex × Bool × Fin 3)).filter
      (fun p => (cubeConjugator p.1 p.2.1 p.2.2).length=0)).card = 29 ∧
    ((Finset.univ : Finset (CubeVertex × Bool × Fin 3)).filter
      (fun p => (cubeConjugator p.1 p.2.1 p.2.2).length=1)).card = 14 ∧
    ((Finset.univ : Finset (CubeVertex × Bool × Fin 3)).filter
      (fun p => (cubeConjugator p.1 p.2.1 p.2.2).length=2)).card = 5 := by
  decide

end TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo
