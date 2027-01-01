/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases

/-! # The balanced sixteen-vertex cell tree

The explicit parent table is the branch-size-balancing choice of parents
in the four-dimensional binary cell: lexicographically ordered vertices,
then choose a lower-weight parent from the smallest current root branch.
Every listed directed edge increments precisely one zero bit, so the
tree is genuinely internal to the cell. The fifteen paths are checked
against their parents and the four nonroot branch sizes are (3,4,4,4).

The actual noncommutative root-pinned gauge is constructed by ordered
path multiplication, allowing arbitrary prescribed reference tree links.
The integer tree incidence matrix and its integral path inverse are
defined using the very same tree.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell

abbrev Vertex := Fin 16
abbrev Nonroot := Fin 15
abbrev Axis := Fin 4
abbrev CellEdge := Vertex × Axis

/-- The binary coordinate of a lexicographically ordered cell vertex. -/
def vertexBit (v : Vertex) (i : Axis) : Bool :=
  decide ((v.val / 2^(3-i.val)) % 2 = 1)

/-- The endpoint in the binary cell (with wraparound to the next coarse
cell when the source bit is one). -/
def cellStep (v : Vertex) (i : Axis) : Vertex :=
  ⟨(if vertexBit v i then v.val-2^(3-i.val) else v.val+2^(3-i.val)) % 16, Nat.mod_lt _ (by decide)⟩

def parent : Vertex → Vertex :=
  ![0,0,0,1,0,4,2,3,0,8,2,9,4,5,6,7]

def parentAxis : Vertex → Axis :=
  ![0,3,2,2,1,3,1,1,0,3,0,2,0,0,0,0]

def rootBranch : Vertex → Axis :=
  ![0,3,2,3,1,1,2,3,0,0,2,0,1,1,2,3]

/-- Edge indices are the corresponding target vertex's index minus one. -/
def treeEdge (i : Nonroot) : CellEdge := (parent i.succ,parentAxis i.succ)

theorem treeEdge_target (i : Nonroot) : cellStep (treeEdge i).1 (treeEdge i).2=i.succ := by
  revert i
  decide

theorem treeEdge_internal (i : Nonroot) : vertexBit (treeEdge i).1 (treeEdge i).2=false := by
  revert i
  decide

theorem parent_lt (i : Nonroot) : parent i.succ < i.succ := by
  revert i
  decide

theorem rootBranch_parent (i : Nonroot) :
    rootBranch i.succ =
      if parent i.succ=0 then parentAxis i.succ else rootBranch (parent i.succ) := by
  revert i
  decide

theorem treeEdge_injective : Function.Injective treeEdge := by
  intro i j h
  have hh := congrArg (fun e : CellEdge => cellStep e.1 e.2) h
  rw [treeEdge_target,treeEdge_target] at hh
  exact Fin.succ_inj.mp hh

def treeEdges : Finset CellEdge := Finset.univ.image treeEdge

theorem treeEdges_card : treeEdges.card=15 := by
  rw [treeEdges,Finset.card_image_of_injective _ treeEdge_injective,Finset.card_univ]
  decide

theorem treeEdge_mem (i : Nonroot) : treeEdge i∈treeEdges :=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem treeBranch_sizes :
    (fun a : Axis => (Finset.univ.filter (fun i : Nonroot => rootBranch i.succ=a)).card) =
      ![3,4,4,4] := by
  funext a
  revert a
  decide

abbrev Chord := { e : CellEdge // e∉treeEdges }

theorem chord_card : Fintype.card Chord=49 := by
  rw [Fintype.card_subtype_compl]
  have hT : Fintype.card {e : CellEdge // e∈treeEdges}=15 := by
    simpa using treeEdges_card
  rw [hT,Fintype.card_prod]
  decide

/-- Paths in target-edge numbering, from the unique root to the vertex. -/
def treePath : Vertex → List Nonroot :=
  ![[],[0],[1],[0,2],[3],[3,4],[1,5],[0,2,6],
    [7],[7,8],[1,9],[7,8,10],[3,11],[3,4,12],[1,5,13],[0,2,6,14]]

@[simp] theorem treePath_root : treePath 0=[] := rfl

theorem treePath_succ (i : Nonroot) :
    treePath i.succ=treePath (parent i.succ)++[i] := by
  revert i
  decide

/-- Each root-to-leaf path step sets the oriented link equal to the
prescribed reference link. -/
def vertexGauge {G : Type*} [Group G] (uStar u : Nonroot→G) (v : Vertex) : G :=
  (treePath v).foldl (fun g i => (uStar i)⁻¹*g*u i) 1

@[simp] theorem vertexGauge_root {G : Type*} [Group G] (uStar u : Nonroot→G) :
    vertexGauge uStar u 0=1 := rfl

theorem vertexGauge_succ {G : Type*} [Group G] (uStar u : Nonroot→G) (i : Nonroot) :
    vertexGauge uStar u i.succ=(uStar i)⁻¹*vertexGauge uStar u (parent i.succ)*u i := by
  unfold vertexGauge
  rw [treePath_succ,List.foldl_append]
  rfl

theorem vertexGauge_pins {G : Type*} [Group G] (uStar u : Nonroot→G) (i : Nonroot) :
    vertexGauge uStar u (treeEdge i).1*u i*(vertexGauge uStar u i.succ)⁻¹=uStar i := by
  change vertexGauge uStar u (parent i.succ)*u i*(vertexGauge uStar u i.succ)⁻¹=uStar i
  rw [vertexGauge_succ]
  group

/-- There is exactly one gauge transformation fixing the root and
normalizing the fifteen original links to these prescribed values. -/
theorem vertexGauge_unique {G : Type*} [Group G] (uStar u : Nonroot→G)
    (g : Vertex→G) (hg0 : g 0=1)
    (hg : ∀ i, g (parent i.succ)*u i*(g i.succ)⁻¹=uStar i) :
    g=vertexGauge uStar u := by
  have hstep (i : Nonroot) : g i.succ=(uStar i)⁻¹*g (parent i.succ)*u i := by
    rw [← hg i]
    group
  have h (n : ℕ) : ∀ v : Vertex, v.val=n→g v=vertexGauge uStar u v := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro v hv
      by_cases hv0 : v=0
      · subst v
        rw [hg0,vertexGauge_root]
      · have hvv : v.val≠0 := fun h0 => hv0 (Fin.ext h0)
        let i : Nonroot := ⟨v.val-1,by omega⟩
        have hi : i.succ=v := by apply Fin.ext; dsimp [i];omega
        have hlt : (parent i.succ).val<n := by
          have hh := parent_lt i
          rw [hi] at hh
          change (parent v).val < v.val at hh
          rw [hi]
          exact hv ▸ hh
        rw [← hi,hstep,vertexGauge_succ,ih _ hlt _ rfl]
  funext v
  exact h v.val v rfl

/-- Root-deleted actual oriented tree incidence. Row i is the edge
parent(i+1) → i+1 and column j is the nonroot vertex j+1. -/
def treeIncidence : Matrix Nonroot Nonroot ℤ :=
  fun i j => (if i=j then 1 else 0) - (if parent i.succ=j.succ then 1 else 0)

/-- Inverse by summing precisely the oriented edges on the tree path. -/
def treePathMatrix : Matrix Nonroot Nonroot ℤ :=
  fun i j => if j∈treePath i.succ then 1 else 0

theorem treeIncidence_mul_path : treeIncidence * treePathMatrix=1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  revert i j
  decide

theorem treePath_mul_incidence : treePathMatrix * treeIncidence=1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  revert i j
  decide

end TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell
end
