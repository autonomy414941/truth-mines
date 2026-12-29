module

public import TruthMines.Results.MahlerPeriods.Relations
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Approximation over number fields

A different number field may be used for each value. The field for any
one value must work for all requested precisions. Finitely many values
can therefore be treated over their compositum before we choose the
number of multiplication steps in the transfer argument.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Core.NumberTheory.Transcendence IntermediateField

variable {F G : IntermediateField ℚ ℂ}

private lemma mul_tower [Algebra F G] [IsScalarTower F G ℂ]
    {M N : Submodule F (ℕ → ℂ)} {P Q : Submodule G (ℕ → ℂ)}
    (hm : M ≤ P.restrictScalars F) (hn : N ≤ Q.restrictScalars F) :
    M * N ≤ (P * Q).restrictScalars F :=
  Submodule.mul_le.mpr fun x hx y hy => by
    change x * y ∈ P * Q
    exact Submodule.mul_mem_mul (show x ∈ P from hm hx) (show y ∈ Q from hn hy)

private lemma pow_tower [Algebra F G] [IsScalarTower F G ℂ]
    {M : Submodule F (ℕ → ℂ)} {P : Submodule G (ℕ → ℂ)}
    (hm : M ≤ P.restrictScalars F) (n : ℕ) :
    M ^ n ≤ (P ^ n).restrictScalars F := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Submodule.one_le]
    change (1 : ℕ → ℂ) ∈ (1 : Submodule G (ℕ → ℂ))
    exact (Submodule.one_le.mp (le_refl (1 : Submodule G (ℕ → ℂ))))
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mul_tower ih hm

variable {ι : Type} {x : ι → ℕ → ℚ} {v : ℕ → ℂ}

theorem generators_mono_field (h : F ≤ G) (hv : v ∈ generators F x) : v ∈ generators G x := by
  let : Algebra F G := (IntermediateField.inclusion h).toAlgebra
  let : IsScalarTower F G ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hg : generators F x ≤ (generators G x).restrictScalars F := by
    refine sup_le (Submodule.one_le.mpr ?_) ?_
    · change (1 : ℕ → ℂ) ∈ generators G x
      exact Submodule.one_le.mp one_le_generators
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact mem_generators x i
  exact hg hv

theorem finite_generators (hv : v ∈ generators qbar x) :
    ∃ G : IntermediateField ℚ ℂ, Module.Finite ℚ G ∧ v ∈ generators G x := by
  rw [generators, Submodule.one_eq_span, ← Submodule.span_union] at hv
  induction hv using Submodule.span_induction with
  | mem z hz =>
    refine ⟨⊥, inferInstance, ?_⟩
    rcases hz with h | ⟨i, rfl⟩
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact Submodule.one_le.mp one_le_generators
    · exact mem_generators _ i
  | zero => exact ⟨⊥, inferInstance, Submodule.zero_mem _⟩
  | add z t _ _ p q =>
    obtain ⟨A, ha, hp⟩ := p
    obtain ⟨B, hb, hq⟩ := q
    exact ⟨A ⊔ B, inferInstance, Submodule.add_mem _ (generators_mono_field le_sup_left hp)
      (generators_mono_field le_sup_right hq)⟩
  | smul a z _ p =>
    obtain ⟨A, ha, hp⟩ := p
    have := adjoin.finiteDimensional (mem_algebraicClosure_iff.mp a.property).isIntegral
    let B := A ⊔ ℚ⟮(a : ℂ)⟯
    have h : (a : ℂ) ∈ B := (show ℚ⟮(a : ℂ)⟯ ≤ B from le_sup_right)
      (mem_adjoin_simple_self _ _)
    exact ⟨B, inferInstance, Submodule.smul_mem _ (⟨a, h⟩ : B)
      (generators_mono_field (show A ≤ B from le_sup_left) hp)⟩

variable [Sampling] {z : ℂ}

theorem Representable.mono (hz : Representable z F) (h : F ≤ G) :
    Representable z G := by
  let : Algebra F G := (IntermediateField.inclusion h).toAlgebra
  let : IsScalarTower F G ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨ι, fi, x, hx, B, k, hk⟩ := hz
  have hg : generators F x ≤ (generators G x).restrictScalars F :=
    fun _ hx => generators_mono_field h hx
  have hp : parameters F x ≤ (parameters G x).restrictScalars F :=
    fun _ hu => ⟨hg hu.1, hu.2⟩
  have hs : shifts F B ≤ (shifts G B).restrictScalars F := Submodule.span_le.mpr
    (by rintro _ ⟨s, rfl⟩; exact mem_shifts B s)
  have hl : level F x k ≤ (level G x k).restrictScalars F := by
    refine iSup_le fun j => ?_
    refine (mul_tower (pow_tower hg k) (pow_tower hp j)).trans ?_
    exact Submodule.restrictScalars_mono F (le_iSup
      (fun l : ℕ => generators G x ^ k * parameters G x ^ l) j)
  refine ⟨ι, fi, x, hx, B, k, fun w => ?_⟩
  obtain ⟨u, hu, he⟩ := hk w
  exact ⟨u, mul_tower hl hs hu, he⟩

/-- Representations whose entire set of coefficients lies in a fixed
finite extension of the rationals. -/
def FiniteRep (z : ℂ) : Prop :=
  ∃ F : IntermediateField ℚ ℂ, Module.Finite ℚ F ∧ Representable z F

theorem FiniteRep.of_mem (hz : z ∈ qbar) : FiniteRep z := by
  have hf := adjoin.finiteDimensional (mem_algebraicClosure_iff.mp hz).isIntegral
  exact ⟨ℚ⟮z⟯, hf, Representable.of_field (⟨z, mem_adjoin_simple_self ℚ z⟩ : ℚ⟮z⟯)⟩

theorem FiniteRep.representable (hz : FiniteRep z) : Representable z := by
  obtain ⟨F, hf, h⟩ := hz
  exact h.mono (le_algebraicClosure ℚ ℂ F)

variable {a b : ℂ}

theorem FiniteRep.add (ha : FiniteRep a) (hb : FiniteRep b) : FiniteRep (a+b) := by
  obtain ⟨F, hf, h⟩ := ha
  obtain ⟨G, hg, g⟩ := hb
  exact ⟨F ⊔ G, inferInstance, (h.mono le_sup_left).add (g.mono le_sup_right)⟩

theorem FiniteRep.mul (ha : FiniteRep a) (hb : FiniteRep b) : FiniteRep (a*b) := by
  obtain ⟨F, hf, h⟩ := ha
  obtain ⟨G, hg, g⟩ := hb
  exact ⟨F ⊔ G, inferInstance, (h.mono le_sup_left).mul (g.mono le_sup_right)⟩

/-- The subalgebra represented over number fields. -/
def finiteRepresented : Subalgebra qbar ℂ where
  carrier := {z | FiniteRep z}
  add_mem' := fun ha hb => FiniteRep.add ha hb
  mul_mem' := fun ha hb => FiniteRep.mul ha hb
  algebraMap_mem' := fun z => FiniteRep.of_mem z.property
  zero_mem' := FiniteRep.of_mem (zero_mem _)
  one_mem' := FiniteRep.of_mem (one_mem _)

/-- The field generated by approximations over number fields. -/
def finiteApproximationField : IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar (finiteRepresented : Set ℂ)

theorem FiniteRep.mem (hz : FiniteRep z) : z ∈ finiteApproximationField :=
  IntermediateField.subset_adjoin qbar (finiteRepresented : Set ℂ) hz

theorem finiteApproximationField_le : finiteApproximationField ≤ approximationField :=
  IntermediateField.adjoin_le_iff.mpr fun _ hx => (FiniteRep.representable hx).mem

variable {I : Type} {y : I → ℂ}

omit [Sampling] in
theorem finite_sup {A : I → IntermediateField ℚ ℂ}
    (hf : ∀ i, Module.Finite ℚ (A i)) (s : Finset I) : Module.Finite ℚ ↥(s.sup A) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; infer_instance
  | @insert i s hi ih =>
    rw [Finset.sup_insert]
    have := hf i
    infer_instance

theorem common_field [Fintype I] (hy : ∀ i, FiniteRep (y i)) :
    ∃ F : IntermediateField ℚ ℂ, Module.Finite ℚ F ∧ ∀ i, Representable (y i) F := by
  classical
  choose F hf h using hy
  exact ⟨_, finite_sup hf Finset.univ, fun i => (h i).mono (Finset.le_sup (Finset.mem_univ _))⟩

/-- A product estimate in the coefficient field suffices. That field
need not contain all algebraic numbers. -/
theorem finite_linearIndependent {E : Type} [Field E] [CharZero E] [Algebra E ℂ]
    (hsub : ProductBound E) (h : ∀ i, y i ∈ finiteApproximationField)
    (hy : LinearIndependent qbar y) : LinearIndependent E y := by
  refine independent_adjoin (A := finiteRepresented) ?_ h hy
  intro J _ z hz hz'
  obtain ⟨F, hf, hF⟩ := common_field (y := z) hz
  exact independent_of_finite_representable hsub hF hz'

theorem finite_algebraicIndependent {E : Type} [Field E] [CharZero E] [Algebra E ℂ]
    (hsub : ProductBound E) (h : ∀ i, y i ∈ finiteApproximationField)
    (hy : AlgebraicIndependent qbar y) : AlgebraicIndependent E y := by
  rw [monomials_iff] at hy ⊢
  exact finite_linearIndependent hsub
    (fun n => finiteApproximationField.prod_mem fun i _ =>
      finiteApproximationField.pow_mem (h i) (n i)) hy

end TruthMines.MahlerPeriods
