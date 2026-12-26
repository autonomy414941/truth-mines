module

public import TruthMines.Results.EDSAbelianUnits.ChartFactors
public import TruthMines.Results.EDSAbelianUnits.FactorShape
public import TruthMines.Results.EDSAbelianUnits.Budget
public import Mathlib.Data.Fintype.Pi

/-! Numerical data of a connected Abelian chart after discarding
its constant factors. -/

@[expose] public section

namespace TruthMines.Results.EDSAbelianUnits.ChartAtlas

open TruthMines.Results.EDSAbelianUnits.ChartProduct
open scoped BigOperators
open TruthMines.Results.EDSAbelianUnits.ChartFactors
open TruthMines.Results.EDSAbelianUnits.FactorShape

variable {G P I V : Type*} [CommGroup G] [AddCommGroup V]

structure Atlas (G P I V : Type*) [CommGroup G] where
  act : CoordinateAction G P I V
  base : P
  injective_read : Function.Injective act.read
  transitive : ∀ x y : P, ∃ g, act.point g x = y
  connected : ∀ x : P, Relation.ReflTransGen (Edge act) base x

variable (T : Atlas G P I V)

def LiveName (j : I) : Prop := ∃ x y : P, T.act.read x j ≠ T.act.read y j

def liveOrbit (o : Aggregate T.act) : Prop :=
  ∃ i, name T.act i = o ∧ LiveName T i

abbrev Leaf := {o : Aggregate T.act // liveOrbit T o}

def leafOf {j : I} (hj : LiveName T j) : Leaf T := ⟨name T.act j,j,rfl,hj⟩

omit [AddCommGroup V] in
theorem inactive_subsingleton (o : Aggregate T.act) (h : ¬liveOrbit T o) :
    Subsingleton (Factor T.act o) := by
  refine ⟨fun x y => Quotient.inductionOn₂ x y ?_⟩
  intro a b
  exact Quotient.sound (fun i hi => Classical.byContradiction (fun he => h ⟨i,hi,a,b,he⟩))

instance leaf_nontrivial (o : Leaf T) : Nontrivial (Factor T.act o.val) := by
  obtain ⟨i,hi,x,y,hne⟩ := o.property
  exact ⟨⟨project T.act o.val x,project T.act o.val y,fun he =>
    hne ((Quotient.exact he) i hi)⟩⟩

instance factorName_nonempty (o : Aggregate T.act) : Nonempty (FactorName T.act o) := by
  obtain ⟨i,hi⟩ := Quotient.exists_rep o
  exact ⟨⟨i,hi⟩⟩

omit [AddCommGroup V] in
theorem live_in_factor {j : I} (hj : LiveName T j) :
    ∃ u v : Factor T.act (leafOf T hj).val,
      read T.act (leafOf T hj).val u ⟨j,rfl⟩ ≠ read T.act (leafOf T hj).val v ⟨j,rfl⟩ := by
  obtain ⟨x,y,hxy⟩ := hj
  exact ⟨project T.act _ x,project T.act _ y,hxy⟩

omit [AddCommGroup V] in
theorem connected_factor (o : Aggregate T.act) (x y : Factor T.act o) :
    Relation.ReflTransGen (Edge (factorAction T.act o)) x y := by
  have rev (x : Factor T.act o) :
      Relation.ReflTransGen (Edge (factorAction T.act o)) x (project T.act o T.base) := by
    have h := factor_connected T.act o T.base T.connected x
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ he ih =>
      obtain ⟨i,hi⟩ := he
      exact (Relation.ReflTransGen.single ⟨i,fun j hj => (hi j hj).symm⟩).trans ih
  exact (rev x).trans (factor_connected T.act o T.base T.connected y)

variable [Fintype P] [Fintype I] [Nonempty I]

noncomputable instance (o : Aggregate T.act) : Fintype (Factor T.act o) :=
  Fintype.ofFinite _

noncomputable instance : Fintype (Aggregate T.act) := Fintype.ofFinite _
noncomputable instance : Fintype (Leaf T) := Fintype.ofFinite _

noncomputable def liveCart : P ≃ ∀ o : Leaf T, Factor T.act o.val := by
  classical
  let e := cartEquiv T.act T.base T.injective_read T.transitive T.connected
  refine {
    toFun := fun x o => project T.act o.val x
    invFun := fun f => e.symm (fun o => if ho : liveOrbit T o then f ⟨o,ho⟩ else project T.act o T.base)
    left_inv := ?_
    right_inv := ?_
  }
  · intro x
    apply e.injective
    rw [Equiv.apply_symm_apply]
    funext o
    change (if ho : liveOrbit T o then project T.act o x else project T.act o T.base) = project T.act o x
    split
    · rfl
    · exact (inactive_subsingleton T o ‹_›).elim _ _
  · intro f
    funext o
    change e (e.symm (fun q => if hq : liveOrbit T q then f ⟨q,hq⟩ else project T.act q T.base)) o.val = _
    rw [Equiv.apply_symm_apply,dite_eq_left o.property]

noncomputable def ShapeAt (o : Leaf T) : Shape (factorAction T.act o.val) :=
  Classical.choice (by
    have h := clique_or_cycle (factorAction T.act o.val) (read_injective T.act o.val)
      (project T.act o.val T.base) (factor_connected T.act o.val T.base T.connected)
      (point_transitive T.act o.val T.transitive) (slot_transitive T.act o.val)
    rcases h with he | hC
    · exact ⟨Shape.clique he⟩
    · exact hC.elim (fun C => ⟨Shape.cycle C⟩))

noncomputable def cutCost (o : Leaf T) : ℕ := (ShapeAt T o).cost
noncomputable def volume (o : Leaf T) : ℕ := Fintype.card (Factor T.act o.val)

omit [Fintype I] [Nonempty I] in
theorem volume_min (o : Leaf T) : 2^(cutCost T o) ≤ volume T o :=
  Shape.min_size (factorAction T.act o.val) (ShapeAt T o)

omit [AddCommGroup V] in
theorem card_eq_volume_product : Fintype.card P = ∏ o : Leaf T, volume T o := by
  classical
  rw [Fintype.card_congr (liveCart T), Fintype.card_pi]
  rfl

instance [Nontrivial P] : Nonempty (Leaf T) := by
  classical
  obtain ⟨x,y,hxy⟩ := exists_pair_ne P
  have h : ∃ i, T.act.read x i ≠ T.act.read y i := by
    by_contra! h
    exact hxy (T.injective_read (funext h))
  obtain ⟨i,hi⟩ := h
  exact ⟨leafOf T (show LiveName T i from ⟨x,y,hi⟩)⟩

theorem numerical [Nontrivial P] :
    ((∑ o : Leaf T, cutCost T o)-1)*(∑ o : Leaf T, volume T o)+4 ≤ 2*Fintype.card P := by
  rw [card_eq_volume_product T]
  exact TruthMines.Results.EDSAbelianUnits.Budget.factor_budget _ _
    (fun o => Shape.cost_cases (factorAction T.act o.val) (ShapeAt T o)) (volume_min T)

end TruthMines.Results.EDSAbelianUnits.ChartAtlas
