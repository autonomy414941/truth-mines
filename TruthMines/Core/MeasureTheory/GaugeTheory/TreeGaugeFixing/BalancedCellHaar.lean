/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing.BalancedCellTree
public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraphHaar
import TruthMines.Core.MeasureTheory.GaugeTheory.TimeReflectionAction
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Root-pinned balanced cell-tree gauge: exact compact-group Haar law

Use the actual fine oriented links on a finite family of binary cells.
A link whose bit is already one crosses to the prescribed next coarse
cell. All fifteen tree links are internal, whereas all forty-nine
complementary links, including crossing links, stay in the chord space.
The gauge is root-fixed in every cell and pins the actual tree links to
arbitrary prescribed reference values, not merely to an identity model.

The product-Haar integral for any integrable root-gauge-invariant
observable is exactly its chord-product-Haar integral with the tree
values pinned. This is the measure-theoretic unit Jacobian statement;
no determinant in unverified coordinates is used.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped Topology ENNReal
namespace TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell

open CompactGraph

variable {C G : Type*}

abbrev FineVertex (C : Type*) := C × Vertex
abbrev FineEdge (C : Type*) := C × CellEdge

def fineSource (e : FineEdge C) : FineVertex C := (e.1,e.2.1)

def fineTarget (next : C→Axis→C) (e : FineEdge C) : FineVertex C :=
  (if vertexBit e.2.1 e.2.2 then next e.1 e.2.2 else e.1,cellStep e.2.1 e.2.2)

def InTree (e : FineEdge C) : Prop := e.2∈treeEdges

instance : DecidablePred (InTree (C:=C)) := fun _ => inferInstanceAs (Decidable (_∈treeEdges))

abbrev TreeLink (C : Type*) := {e : FineEdge C // InTree e}
abbrev ChordLink (C : Type*) := {e : FineEdge C // ¬InTree e}

def treeLink (c : C) (i : Nonroot) : TreeLink C :=
  ⟨(c,treeEdge i),treeEdge_mem i⟩

theorem treeLink_source (c : C) (i : Nonroot) :
    fineSource (treeLink c i).1=(c,parent i.succ) := rfl

theorem treeLink_target (next : C→Axis→C) (c : C) (i : Nonroot) :
    fineTarget next (treeLink c i).1=(c,i.succ) := by
  change (if vertexBit (treeEdge i).1 (treeEdge i).2 then next c (treeEdge i).2 else c,
    cellStep (treeEdge i).1 (treeEdge i).2)=(c,i.succ)
  rw [treeEdge_internal,treeEdge_target]
  rfl

theorem treeLink_surjective : ∀ e : TreeLink C, ∃ c i, e=treeLink c i := by
  intro e
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp e.property
  exact ⟨e.1.1,i,Subtype.ext (Prod.ext rfl hi.symm)⟩

def assemble (uT : TreeLink C→G) (uC : ChordLink C→G) (e : FineEdge C) : G :=
  if he : InTree e then uT ⟨e,he⟩ else uC ⟨e,he⟩

@[simp] theorem assemble_tree (uT : TreeLink C→G) (uC : ChordLink C→G) (e : TreeLink C) :
    assemble uT uC e.1=uT e := by simp [assemble,e.property]

@[simp] theorem assemble_chord (uT : TreeLink C→G) (uC : ChordLink C→G) (e : ChordLink C) :
    assemble uT uC e.1=uC e := by simp [assemble,e.property]

variable [Group G]

/-- The actual cellwise path gauge with the root of every coarse cell
fixed. Its input is exactly the fifteen original tree coordinates. -/
def cellGauge (uStar uT : TreeLink C→G) (v : FineVertex C) : G :=
  vertexGauge (fun i => uStar (treeLink v.1 i)) (fun i => uT (treeLink v.1 i)) v.2

@[simp] theorem cellGauge_root (uStar uT : TreeLink C→G) (c : C) :
    cellGauge uStar uT (c,0)=1 := vertexGauge_root _ _

theorem cellGauge_pins (next : C→Axis→C) (uStar uT : TreeLink C→G)
    (uC : ChordLink C→G) (e : TreeLink C) :
    edgeAction fineSource (fineTarget next) (cellGauge uStar uT) (assemble uT uC) e.1 =
      uStar e := by
  obtain ⟨c,i,rfl⟩ := treeLink_surjective e
  unfold edgeAction
  rw [treeLink_source,treeLink_target,assemble_tree]
  exact vertexGauge_pins _ _ i

theorem cellGauge_unique (next : C→Axis→C) (uStar uT : TreeLink C→G)
    (uC : ChordLink C→G) (g : FineVertex C→G)
    (hg₀ : ∀ c, g (c,0)=1)
    (hg : ∀ e : TreeLink C, edgeAction fineSource (fineTarget next) g (assemble uT uC) e.1=uStar e) :
    g=cellGauge uStar uT := by
  funext v
  have h (i : Nonroot) :
      g (v.1,parent i.succ)*uT (treeLink v.1 i)*(g (v.1,i.succ))⁻¹=uStar (treeLink v.1 i) := by
    have hh := hg (treeLink v.1 i)
    unfold edgeAction at hh
    rwa [treeLink_source,treeLink_target,assemble_tree] at hh
  have hh := vertexGauge_unique (fun i => uStar (treeLink v.1 i))
    (fun i => uT (treeLink v.1 i)) (fun a => g (v.1,a)) (hg₀ v.1) h
  exact congrFun hh v.2

/-- The actual transformation of the forty-nine complementary links
(including coarse-cell crossings). -/
def chordGauge (next : C→Axis→C) (g : FineVertex C→G) (uC : ChordLink C→G) :
    ChordLink C→G :=
  edgeAction (fun e => fineSource e.1) (fun e => fineTarget next e.1) g uC

theorem cellGauge_normalizes (next : C→Axis→C) (uStar uT : TreeLink C→G)
    (uC : ChordLink C→G) :
    edgeAction fineSource (fineTarget next) (cellGauge uStar uT) (assemble uT uC) =
      assemble uStar (chordGauge next (cellGauge uStar uT) uC) := by
  funext e
  by_cases he : InTree e
  · exact (cellGauge_pins next uStar uT uC ⟨e,he⟩).trans (assemble_tree _ _ ⟨e,he⟩).symm
  · let ec : ChordLink C := ⟨e,he⟩
    change _ = assemble uStar (chordGauge next (cellGauge uStar uT) uC) ec.1
    rw [assemble_chord]
    unfold edgeAction chordGauge
    rw [assemble_chord uT uC ec]
    rfl

section Haar

variable [Fintype C] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
      [Measure.IsMulRightInvariant μ]

abbrev fullHaar (μ : Measure G) (C : Type*) [Fintype C] :=
  Measure.pi (fun _ : FineEdge C => μ)
abbrev forestHaar (μ : Measure G) (C : Type*) [Fintype C] :=
  Measure.pi (fun _ : TreeLink C => μ)
abbrev cotreeHaar (μ : Measure G) (C : Type*) [Fintype C] :=
  Measure.pi (fun _ : ChordLink C => μ)

theorem chordGauge_measurePreserving (next : C→Axis→C) (g : FineVertex C→G) :
    MeasurePreserving (chordGauge next g) (cotreeHaar μ C) (cotreeHaar μ C) :=
  CompactGraph.measurePreserving_edgeAction μ _ _ g

def chordGaugeEquiv (next : C→Axis→C) (g : FineVertex C→G) :
    (ChordLink C→G) ≃ᵐ (ChordLink C→G) where
  toFun := chordGauge next g
  invFun := chordGauge next g⁻¹
  left_inv := by
    intro u
    unfold chordGauge
    rw [← edgeAction_mul,inv_mul_cancel]
    ext e
    simp [edgeAction]
  right_inv := by
    intro u
    unfold chordGauge
    rw [← edgeAction_mul,mul_inv_cancel]
    ext e
    simp [edgeAction]
  measurable_toFun := (chordGauge_measurePreserving (μ:=μ) next g).measurable
  measurable_invFun := (chordGauge_measurePreserving (μ:=μ) next g⁻¹).measurable

/-- Exact factorization of the true compact-group product Haar integral,
with precisely the root-fixed gauge invariance needed by a blocking
kernel. No ghost determinant, Gribov multiplicity, or special group
representation is introduced. -/
theorem integral_fullHaar_eq_cotreeHaar {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (next : C→Axis→C) (uStar : TreeLink C→G) (F : (FineEdge C→G)→E)
    (hF : Integrable F (fullHaar μ C))
    (hinv : ∀ (g : FineVertex C→G), (∀ c,g (c,0)=1) → ∀ u,
      F (edgeAction fineSource (fineTarget next) g u)=F u) :
    ∫ u, F u ∂(fullHaar μ C) = ∫ uC, F (assemble uStar uC) ∂(cotreeHaar μ C) := by
  let sp := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : FineEdge C => G) InTree
  have hmp : MeasurePreserving sp (fullHaar μ C) ((forestHaar μ C).prod (cotreeHaar μ C)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : FineEdge C => μ) InTree
  have he (p : (TreeLink C→G)×(ChordLink C→G)) : sp.symm p=assemble p.1 p.2 := by
    funext e
    by_cases he : InTree e
    · rw [assemble_tree _ _ ⟨e,he⟩]
      exact MeasurableEquiv.piEquivPiSubtypeProd_symm_apply_pos (fun _ : FineEdge C => G) InTree p he
    · rw [assemble_chord _ _ ⟨e,he⟩]
      exact MeasurableEquiv.piEquivPiSubtypeProd_symm_apply_neg (fun _ : FineEdge C => G) InTree p he
  have hi : Integrable (fun p => F (sp.symm p)) ((forestHaar μ C).prod (cotreeHaar μ C)) :=
    hmp.symm.integrable_comp_of_integrable hF
  rw [← hmp.symm.integral_comp' F,integral_prod _ hi]
  have hfib (uT : TreeLink C→G) :
      (∫ uC, F (sp.symm (uT,uC)) ∂(cotreeHaar μ C)) =
        ∫ uC, F (assemble uStar uC) ∂(cotreeHaar μ C) := by
    let g := cellGauge uStar uT
    let ec := chordGaugeEquiv (μ:=μ) next g
    have hmpC : MeasurePreserving ec (cotreeHaar μ C) (cotreeHaar μ C) :=
      chordGauge_measurePreserving next g
    have hpt (uC : ChordLink C→G) :
        F (sp.symm (uT,uC))=F (assemble uStar (ec uC)) := by
      rw [he,← hinv g (cellGauge_root _ _),cellGauge_normalizes]
      rfl
    simp_rw [hpt]
    exact hmpC.integral_comp' (fun uC => F (assemble uStar uC))
  simp_rw [hfib]
  rw [integral_const]
  simp [Measure.real]

end Haar
end TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell
end
