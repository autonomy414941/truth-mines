module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Compactness.Compact

/-! # Right flows and the two universal properties

We use the right action conventions of Bartošová and Zucker,
“Fraïssé structures and a conjecture of Furstenberg”, pp. 1–3.
Compactness and the Hausdorff property of the carriers are typeclass
hypotheses at the places where they are needed. The universe of the
test flows is a separate parameter. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Set Filter Topology
namespace TruthMines.Pestov

universe v

structure Action (G X : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace X] where
  act : X → G → X
  unit : ∀ x, act x 1 = x
  mul : ∀ x g h, act x (g*h) = act (act x g) h
  cont : Continuous (fun p : X × G => act p.1 p.2)

variable {G X Y : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace Y]

namespace Action

def Hom (a : Action G X) (b : Action G Y) (f : X → Y) : Prop :=
  Continuous f ∧ ∀ x g, f (a.act x g) = b.act (f x) g

def IsMinimal (a : Action G X) : Prop :=
  Nonempty X ∧ ∀ x : X, DenseRange (a.act x)

/-- A distinguished point has dense orbit and maps to the
distinguished point of every compact Hausdorff ambit. -/
def Greatest (a : Action G X) (s : X) : Prop :=
  DenseRange (a.act s) ∧
  ∀ {Z : Type v} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (b : Action G Z) (z : Z), DenseRange (b.act z) →
      ∃ f : X → Z, a.Hom b f ∧ Function.Surjective f ∧ f s = z

def UniversalMinimal (a : Action G X) : Prop :=
  a.IsMinimal ∧
  ∀ {Z : Type v} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (b : Action G Z), b.IsMinimal →
      ∃ f : X → Z, a.Hom b f ∧ Function.Surjective f

variable (a : Action G X) (b : Action G Y)

theorem cont_at_group (g : G) : Continuous fun x => a.act x g :=
  a.cont.comp (continuous_id.prodMk continuous_const)

theorem hom_of_dense [T2Space Y] {s : X} {t : Y} (hs : DenseRange (a.act s))
    {f : X → Y} (hf : Continuous f) (ht : ∀ g, f (a.act s g) = b.act t g) :
    a.Hom b f ∧ f s = t := by
  refine ⟨⟨hf, ?_⟩, by simpa only [a.unit, b.unit] using ht 1⟩
  intro x g
  have hh : (fun y => f (a.act y g)) = fun y => b.act (f y) g := by
    refine hs.equalizer (hf.comp (a.cont_at_group g)) ((b.cont_at_group g).comp hf) ?_
    funext h
    change f (a.act (a.act s h) g) = b.act (f (a.act s h)) g
    rw [← a.mul, ht, ht, b.mul]
  exact congrFun hh x

end Action

theorem onto_of_dense [CompactSpace X] [T2Space Y] {f : X → Y} (hf : Continuous f)
    (hd : DenseRange f) : Function.Surjective f := by
  intro y
  have h : y ∈ closure (Set.range f) := hd y
  rwa [(isCompact_range hf).isClosed.closure_eq] at h

end TruthMines.Pestov
