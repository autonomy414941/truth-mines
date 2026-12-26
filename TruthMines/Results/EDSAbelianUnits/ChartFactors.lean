module

public import TruthMines.Results.EDSAbelianUnits.ChartProduct

/-! The factors of an Abelian code chart and the induced actions. -/

@[expose] public section

namespace TruthMines.Results.EDSAbelianUnits.ChartFactors

open TruthMines.Results.EDSAbelianUnits.ChartProduct
open TruthMines.Results.EDSAbelianUnits.FibreAction

variable {G P I V : Type*} [CommGroup G] (M : CoordinateAction G P I V)

def aggSetoid (o : Aggregate M) : Setoid P where
  r := Agree M o
  iseqv := ⟨fun _ _ _ => rfl, (fun h i hi => (h i hi).symm), fun h h' i hi => (h i hi).trans (h' i hi)⟩

abbrev Factor (o : Aggregate M) := Quotient (aggSetoid M o)
abbrev FactorName (o : Aggregate M) := {i : I // name M i = o}

def project (o : Aggregate M) (x : P) : Factor M o := Quotient.mk (aggSetoid M o) x

def read (o : Aggregate M) (x : Factor M o) (i : FactorName M o) : V :=
  Quotient.lift (s := aggSetoid M o) (fun p => M.read p i.val)
    (fun a b h => (show Agree M o a b from h) i.val i.property) x

@[simp] theorem read_project (o : Aggregate M) (x : P) (i : FactorName M o) :
    read M o (project M o x) i = M.read x i.val := rfl

theorem read_injective (o : Aggregate M) : Function.Injective (read M o) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro p q h
  exact Quotient.sound (fun i hi => congrFun h ⟨i,hi⟩)

def pointPerm (o : Aggregate M) : G →* Equiv.Perm (Factor M o) where
  toFun g := {
    toFun := Quotient.map (M.point g) (fun {x y} h => (agree_translate M o g x y).2 h)
    invFun := Quotient.map (M.point g⁻¹) (fun {x y} h => (agree_translate M o g⁻¹ x y).2 h)
    left_inv := fun x => Quotient.inductionOn x (fun p => congrArg (project M o) (inv_cancel M.point g p))
    right_inv := fun x => Quotient.inductionOn x (fun p => congrArg (project M o) (cancel_inv M.point g p))
  }
  map_one' := Equiv.ext fun x => Quotient.inductionOn x (fun p => by
    change project M o (M.point 1 p) = project M o p
    rw [map_one]
    rfl)
  map_mul' g h := Equiv.ext fun x => Quotient.inductionOn x (fun p => by
    change project M o (M.point (g*h) p) = project M o (M.point g (M.point h p))
    rw [map_mul]
    rfl)

def slotPerm (o : Aggregate M) : G →* Equiv.Perm (FactorName M o) where
  toFun g := {
    toFun := fun i => ⟨M.slot g i.val,(name_slot M g i.val).trans i.property⟩
    invFun := fun i => ⟨M.slot g⁻¹ i.val,(name_slot M g⁻¹ i.val).trans i.property⟩
    left_inv := fun i => Subtype.ext (inv_cancel M.slot g i.val)
    right_inv := fun i => Subtype.ext (cancel_inv M.slot g i.val)
  }
  map_one' := Equiv.ext fun i => Subtype.ext (by
    change M.slot 1 i.val = i.val
    rw [map_one]
    rfl)
  map_mul' g h := Equiv.ext fun i => Subtype.ext (by
    change M.slot (g*h) i.val = M.slot g (M.slot h i.val)
    rw [map_mul]
    rfl)

def factorAction (o : Aggregate M) : CoordinateAction G (Factor M o) (FactorName M o) V where
  point := pointPerm M o
  slot := slotPerm M o
  read := read M o
  same_read g i x y := Quotient.inductionOn₂ x y (fun p q => M.same_read g i.val p q)

theorem point_transitive (o : Aggregate M) (hP : ∀ x y : P, ∃ g, M.point g x = y)
    (x y : Factor M o) : ∃ g, (factorAction M o).point g x = y := by
  refine Quotient.inductionOn₂ x y ?_
  intro p q
  obtain ⟨g,hg⟩ := hP p q
  exact ⟨g,congrArg (project M o) hg⟩

theorem slot_transitive (o : Aggregate M) (i j : FactorName M o) :
    ∃ g, (factorAction M o).slot g i = j := by
  have he : name M i.val = name M j.val := i.property.trans j.property.symm
  obtain ⟨g,hg⟩ := Quotient.exact he
  exact ⟨g,Subtype.ext hg⟩

theorem edge_projects (o : Aggregate M) {x y : P} (h : Edge M x y) :
    Relation.ReflTransGen (Edge (factorAction M o)) (project M o x) (project M o y) := by
  classical
  obtain ⟨i,hi⟩ := h
  by_cases he : name M i = o
  · apply Relation.ReflTransGen.single
    refine ⟨⟨i,he⟩,fun j hj => hi j.val ?_⟩
    exact fun hji => hj (Subtype.ext hji)
  · have hp : project M o x = project M o y := Quotient.sound
      (fun j hj => hi j (fun hji => he (hji ▸ hj)))
    simpa only [hp] using (Relation.ReflTransGen.refl : Relation.ReflTransGen
      (Edge (factorAction M o)) (project M o y) (project M o y))

theorem path_projects (o : Aggregate M) {x y : P}
    (h : Relation.ReflTransGen (Edge M) x y) :
    Relation.ReflTransGen (Edge (factorAction M o)) (project M o x) (project M o y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ he ih => exact ih.trans (edge_projects M o he)

theorem factor_connected (o : Aggregate M) (p : P)
    (hC : ∀ x : P, Relation.ReflTransGen (Edge M) p x) (x : Factor M o) :
    Relation.ReflTransGen (Edge (factorAction M o)) (project M o p) x :=
  Quotient.inductionOn x (fun q => path_projects M o (hC q))

noncomputable def cartEquiv [Fintype I] [Nonempty I] (p : P)
    (hRead : Function.Injective M.read) (hP : ∀ x y : P, ∃ g, M.point g x = y)
    (hC : ∀ x : P, Relation.ReflTransGen (Edge M) p x) :
    P ≃ ∀ o : Aggregate M, Factor M o :=
  Equiv.ofBijective (fun x o => project M o x) (by
    constructor
    · intro x y h
      apply hRead
      funext i
      have he := Quotient.exact (congrFun h (name M i))
      exact he i rfl
    · intro z
      let pick (o : Aggregate M) : P := (z o).out
      obtain ⟨x,hx⟩ := amalgamate M p hP hC pick
      refine ⟨x,funext fun o => ?_⟩
      exact (Quotient.sound (hx o)).trans (Quotient.out_eq (z o)))

end TruthMines.Results.EDSAbelianUnits.ChartFactors
