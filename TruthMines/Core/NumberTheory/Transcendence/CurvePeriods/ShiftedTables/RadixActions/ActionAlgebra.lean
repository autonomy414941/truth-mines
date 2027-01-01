module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.FiniteCoefficients
import TruthMines.Core.FieldTheory.LinearDisjointOver

/-!
# An algebra of constants acting on rational residue families

The degree and the exponential height budget are fixed before the
accuracy is requested. The residue family itself may depend on the
accuracy. The product construction permits different families in a
single relation.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions

open TruthMines.Core.Combinatorics.Words (Sampling)

open Core.NumberTheory.Transcendence

variable [Sampling] {F : IntermediateField ℚ ℂ} {s t : Set ℂ} {a b : ℂ}

/-- One list of coordinates and one residue family work simultaneously. -/
def JointAction (F : IntermediateField ℚ ℂ) (s : Set ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → ℕ → ℚ), (∀ i, LinearHeight (x i)) ∧
    ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ W, ∃ R : ResidueFamily C,
      ∀ a ∈ s, Acts F x R W d 1 (fun _ => a)

theorem Representable.action (h : Representable a F) : JointAction F {a} := by
  obtain ⟨ι, _, x, hx, B, k, hk⟩ := h
  obtain ⟨τ, ft, y, hy, ha⟩ := digit_actions (y := fun _ : Unit => a) hx (fun _ => hk)
  refine ⟨τ,ft,y,hy,_,k,cost_nonneg B, fun W => ?_⟩
  obtain ⟨R,hR⟩ := ha W
  exact ⟨R, by rintro _ rfl; exact hR ()⟩

theorem JointAction.subset (hs : JointAction F s) (h : t ⊆ s) : JointAction F t := by
  obtain ⟨ι,ft,x,hx,C,d,hC,ha⟩ := hs
  refine ⟨ι,ft,x,hx,C,d,hC,fun W => ?_⟩
  obtain ⟨R,hR⟩ := ha W
  exact ⟨R,fun a ha => hR a (h ha)⟩

theorem JointAction.union (hs : JointAction F s) (ht : JointAction F t) :
    JointAction F (s ∪ t) := by
  obtain ⟨ι, fi, x, hx, C, d, hC, h⟩ := hs
  obtain ⟨κ, fj, y, hy, D, l, hD, g⟩ := ht
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim x y, ?_, C+D,max d l,add_nonneg hC hD, fun W => ?_⟩
  · rintro (i|j)
    · exact hx i
    · exact hy j
  obtain ⟨R, hR⟩ := h W
  obtain ⟨S, hS⟩ := g W
  refine ⟨R.prod S, ?_⟩
  rintro a (ha|ha)
  · apply ((hR a ha).left S).mono _ le_rfl (le_max_left ..) le_rfl
    rintro _ ⟨i,rfl⟩
    exact ⟨.inl i,rfl⟩
  · apply ((hS a ha).right R).mono _ le_rfl (le_max_right ..) le_rfl
    rintro _ ⟨j,rfl⟩
    exact ⟨.inr j,rfl⟩

theorem JointAction.add (h : JointAction F {a}) (g : JointAction F {b}) :
    JointAction F {a+b} := by
  obtain ⟨ι,ft,x,hx,C,d,hC,ha⟩ := h.union g
  refine ⟨ι,ft,x,hx,C,d,hC,fun W => ?_⟩
  obtain ⟨R,hR⟩ := ha W
  refine ⟨R, ?_⟩
  rintro _ rfl
  exact (hR a (Or.inl rfl)).add (hR b (Or.inr rfl))

theorem JointAction.mul (h : JointAction F {a}) (g : JointAction F {b}) :
    JointAction F {a*b} := by
  obtain ⟨ι,ft,x,hx,C,d,hC,ha⟩ := h.union g
  obtain ⟨H,hH,hb⟩ := height_monomials hx
  refine ⟨ι,ft,x,hx,C,d+d,hC,fun W => ?_⟩
  obtain ⟨R,hR⟩ := ha (W + d*H)
  refine ⟨R.stride (1+1), ?_⟩
  rintro _ rfl
  exact ((hR a (Or.inl rfl)).mul (hR b (Or.inr rfl)) (growth.const b)
    (generators_growth hb) le_rfl (by rw [add_zero]; exact le_add_of_nonneg_right (by positivity))).stride

theorem JointAction.finite (hs : s.Finite) (h : ∀ a ∈ s, JointAction F {a}) :
    JointAction F s := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact (Representable.of_field (0 : F)).action.subset (Set.empty_subset _)
  | @insert a s _ _ ih =>
    rw [← Set.singleton_union]
    exact (h a (Set.mem_insert _ _)).union (ih fun b hb => h b (Set.mem_insert_of_mem _ hb))

/-- The number field of the coefficients can depend on the constant. -/
def HasAction (a : ℂ) : Prop :=
  ∃ F : IntermediateField ℚ ℂ, Module.Finite ℚ F ∧
    ∀ G : IntermediateField ℚ ℂ, F ≤ G → JointAction G {a}

theorem FiniteRep.hasAction (h : FiniteRep a) : HasAction a := by
  obtain ⟨F,hF,h⟩ := h
  exact ⟨F,hF,fun _ hle => (h.mono hle).action⟩

def actionAlgebra : Subalgebra qbar ℂ where
  carrier := {a | HasAction a}
  add_mem' := by
    rintro a b ⟨F,hF,h⟩ ⟨G,hG,g⟩
    exact ⟨F ⊔ G,inferInstance,fun L hL =>
      (h L (le_sup_left.trans hL)).add (g L (le_sup_right.trans hL))⟩
  mul_mem' := by
    rintro a b ⟨F,hF,h⟩ ⟨G,hG,g⟩
    exact ⟨F ⊔ G,inferInstance,fun L hL =>
      (h L (le_sup_left.trans hL)).mul (g L (le_sup_right.trans hL))⟩
  algebraMap_mem' := fun a => (FiniteRep.of_mem a.property).hasAction
  zero_mem' := (FiniteRep.of_mem (zero_mem _)).hasAction
  one_mem' := (FiniteRep.of_mem (one_mem _)).hasAction

def actionField : IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar (actionAlgebra : Set ℂ)

theorem HasAction.mem (h : HasAction a) : a ∈ actionField :=
  IntermediateField.subset_adjoin qbar (actionAlgebra : Set ℂ) h

theorem finiteApproximationField_le_actionField : finiteApproximationField ≤ actionField :=
  IntermediateField.adjoin_le_iff.mpr fun _ h => (FiniteRep.hasAction h).mem

variable {E : Type} [Field E] [CharZero E] [Algebra E ℂ] {I : Type} {y : I → ℂ}

theorem action_linearIndependent (hsub : ProductBound E) (h : ∀ i, y i ∈ actionField)
    (hy : LinearIndependent qbar y) : LinearIndependent E y := by
  classical
  refine independent_adjoin (A := actionAlgebra) ?_ h hy
  intro J _ z hz hz'
  change ∀ j, HasAction (z j) at hz
  unfold HasAction at hz
  choose F hf h using hz
  let G := Finset.univ.sup F
  have : Module.Finite ℚ G := finite_sup hf _
  have hs : JointAction G (Set.range z) := by
    apply JointAction.finite (Set.finite_range _)
    rintro _ ⟨j,rfl⟩
    exact h j _ (Finset.le_sup (Finset.mem_univ _))
  obtain ⟨ι,ft,x,hx,C,d,hC,ha⟩ := hs
  refine independent_of_actions (F := G) (d := d) hsub hx hC (fun W => ?_) hz'
  obtain ⟨R,hR⟩ := ha W
  exact ⟨R,fun j => hR _ (Set.mem_range_self j)⟩

theorem action_algebraicIndependent (hsub : ProductBound E) (h : ∀ i, y i ∈ actionField)
    (hy : AlgebraicIndependent qbar y) : AlgebraicIndependent E y := by
  rw [TruthMines.Core.FieldTheory.algebraicIndependent_iff_monomials] at hy ⊢
  exact action_linearIndependent hsub
    (fun n => actionField.prod_mem fun i _ => actionField.pow_mem (h i) (n i)) hy

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
