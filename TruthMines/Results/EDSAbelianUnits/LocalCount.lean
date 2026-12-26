module

public import TruthMines.Results.EDSAbelianUnits.ChartAtlas
public import TruthMines.Results.EDSAbelianUnits.ProductPaths

/-! Count deletion-component return nodes in one Cartesian chart. -/

@[expose] public section

namespace TruthMines.Results.EDSAbelianUnits.LocalCount

open TruthMines.Results.EDSAbelianUnits.ChartProduct
open TruthMines.Results.EDSAbelianUnits.ChartFactors
open TruthMines.Results.EDSAbelianUnits.ChartAtlas
open TruthMines.Results.EDSAbelianUnits.FactorShape
open TruthMines.Results.EDSAbelianUnits.ProductPaths
open scoped BigOperators

variable {G P I V : Type*} [CommGroup G] [AddCommGroup V]

def cut (M : CoordinateAction G P I V) (j : I) : Setoid P where
  r := Relation.ReflTransGen (Avoid M j)
  iseqv := ⟨fun _ => Relation.ReflTransGen.refl, by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hE ih =>
      obtain ⟨i,hi,hEq⟩ := hE
      exact (Relation.ReflTransGen.single ⟨i,hi,fun k hk => (hEq k hk).symm⟩).trans ih,
    fun h h' => h.trans h'⟩

abbrev Nodes (M : CoordinateAction G P I V) :=
  Σ j : {j : I // ∃ x y, M.read x j ≠ M.read y j}, Quotient (cut M j.val)

noncomputable def nodeIndex [Fintype P] [DecidableEq I] (M : CoordinateAction G P I V)
    (S : Shape M) (hR : Function.Injective M.read)
    (p : P) (hC : ∀ x, Relation.ReflTransGen (Edge M) p x) : Nodes M → P :=
  fun ⟨i,q⟩ => Quotient.lift
    (fun x => cutIndex M S hR p hC i.val i.property x)
    (fun x y h => (cutIndex_eq_iff M S hR p hC i.val i.property x y).2 h) q

theorem nodeIndex_injective [Fintype P] [DecidableEq I] (M : CoordinateAction G P I V)
    (S : Shape M) (hR : Function.Injective M.read)
    (p : P) (hC : ∀ x, Relation.ReflTransGen (Edge M) p x) :
    Function.Injective (nodeIndex M S hR p hC) := by
  rintro ⟨i,q⟩ ⟨j,r⟩
  refine Quotient.inductionOn₂ q r ?_
  intro x y h
  change cutIndex M S hR p hC i.val i.property x = cutIndex M S hR p hC j.val j.property y at h
  have he : i = j := Subtype.ext (cutIndex_same_colour M S hR p hC i.property j.property h)
  subst j
  apply congrArg (Sigma.mk i)
  exact Quotient.sound ((cutIndex_eq_iff M S hR p hC i.val i.property x y).1 h)

variable [Fintype P] [Fintype I] [Nonempty I] (T : Atlas G P I V)

abbrev Live (o : Leaf T) :=
  {i : FactorName T.act o.val // ∃ x y, read T.act o.val x i ≠ read T.act o.val y i}

omit [AddCommGroup V] [Fintype P] [Fintype I] [Nonempty I] in
theorem factor_live_from_name {j : I} (hj : LiveName T j) :
    ∃ x y, read T.act (leafOf T hj).val x ⟨j,rfl⟩ ≠ read T.act (leafOf T hj).val y ⟨j,rfl⟩ :=
  live_in_factor T hj

omit [AddCommGroup V] [Fintype P] [Fintype I] [Nonempty I] in
theorem live_from_factor (o : Leaf T) (i : Live T o) : LiveName T i.val.val := by
  obtain ⟨x,y,hxy⟩ := i.property
  obtain ⟨p,rfl⟩ := Quotient.exists_rep x
  obtain ⟨q,rfl⟩ := Quotient.exists_rep y
  exact ⟨p,q,hxy⟩

noncomputable def nameEquiv : {i : I // LiveName T i} ≃ Σ o : Leaf T, Live T o :=
  Equiv.ofBijective
    (fun j => ⟨leafOf T j.property,⟨⟨j.val,rfl⟩,factor_live_from_name T j.property⟩⟩) (by
    constructor
    · intro x y h
      exact Subtype.ext (congrArg (fun k : Σ o : Leaf T, Live T o => k.2.val.val) h)
    · rintro ⟨⟨o,ho⟩,⟨⟨i,hi⟩,ha⟩⟩
      change name T.act i = o at hi
      subst o
      exact ⟨⟨i,live_from_factor T ⟨_,ho⟩ ⟨⟨i,rfl⟩,ha⟩⟩,rfl⟩)

noncomputable def cutsOfFactor (j : I) :
    Quotient (cut T.act j) ≃
      Quotient (cut (factorAction T.act (name T.act j)) ⟨j,rfl⟩) := by
  classical
  let e := cartEquiv T.act T.base T.injective_read T.transitive T.connected
  have he (x : P) (o : Aggregate T.act) : e x o = project T.act o x := rfl
  have equivalence (x y : P) :
      (cut T.act j).r x y ↔
      (cut (factorAction T.act (name T.act j)) ⟨j,rfl⟩).r
        (project T.act (name T.act j) x) (project T.act (name T.act j) y) := by
    have h := avoids_iff_factor T.act e he j x y (connected_factor T)
    change Relation.ReflTransGen (ChartAvoid T.act j) x y ↔
      Relation.ReflTransGen (Avoid (factorAction T.act (name T.act j)) ⟨j,rfl⟩)
        (project T.act (name T.act j) x) (project T.act (name T.act j) y)
    rw [h]
    have convert {u v : Factor T.act (name T.act j)} :
        Relation.ReflTransGen (FactorAvoid T.act j) u v ↔
        Relation.ReflTransGen (Avoid (factorAction T.act (name T.act j)) ⟨j,rfl⟩) u v := by
      constructor
      · intro hr
        induction hr with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ he ih =>
          obtain ⟨k,hk,h⟩ := he
          exact ih.tail ⟨k,fun e => hk (congrArg Subtype.val e),h⟩
      · intro hr
        induction hr with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ he ih =>
          obtain ⟨k,hk,h⟩ := he
          exact ih.tail ⟨k,fun e => hk (Subtype.ext e),h⟩
    exact convert
  -- Use the factor projection and retain all other factors of a base point.
  let put (q : Factor T.act (name T.act j)) := adjust T.act e T.base (name T.act j) q
  have hPut (q : Factor T.act (name T.act j)) : project T.act (name T.act j) (put q) = q := by
    change project T.act _ (adjust T.act e T.base (name T.act j) q) = q
    rw [adjust_project T.act e he,Function.update_self]
  refine {
    toFun := Quotient.map (project T.act (name T.act j)) (fun {x y} h => (equivalence x y).1 h)
    invFun := Quotient.map put (fun {x y} h => (equivalence (put x) (put y)).2 (by rwa [hPut,hPut]))
    left_inv := ?_
    right_inv := ?_
  }
  · intro z
    refine Quotient.inductionOn z ?_
    intro x
    apply Quotient.sound
    apply (equivalence (put (project T.act (name T.act j) x)) x).2
    rw [hPut]
  · intro z
    refine Quotient.inductionOn z ?_
    intro x
    exact congrArg (Quotient.mk _) (hPut x)

noncomputable def countEquiv : Nodes T.act ≃
    Σ o : Leaf T, Nodes (factorAction T.act o.val) :=
  (Equiv.sigmaCongr (nameEquiv T) (fun j => cutsOfFactor T j.val)).trans (Equiv.sigmaAssoc _)

noncomputable instance (M : CoordinateAction G P I V) : Fintype (Nodes M) := Fintype.ofFinite _

theorem count_le : Fintype.card (Nodes T.act) ≤ ∑ o : Leaf T, volume T o := by
  classical
  let : ∀ o : Leaf T, Fintype (Nodes (factorAction T.act o.val)) :=
    fun _ => Fintype.ofFinite _
  rw [Fintype.card_congr (countEquiv T),Fintype.card_sigma]
  apply Finset.sum_le_sum
  intro o _
  let F := factorAction T.act o.val
  exact Fintype.card_le_of_injective _
    (nodeIndex_injective F (ShapeAt T o) (read_injective T.act o.val)
      (project T.act o.val T.base) (factor_connected T.act o.val T.base T.connected))

end TruthMines.Results.EDSAbelianUnits.LocalCount
