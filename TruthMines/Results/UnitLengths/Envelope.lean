module

public import TruthMines.Results.UnitLengths.Specialize
public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Simultaneous action on all embeddings

The action is on the original ring homomorphisms into the ambient
field. Equal stabilizers recover isomorphic fields, with no normality
assumption on either of the two input fields.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UnitLengths.Envelope
open NumberField IntermediateField MulAction

variable {F L K : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Field K] [CharZero K]

lemma normal [IsAlgClosed K] : Normal ℚ (normalClosure ℚ F K) := by
  have hc : IsNormalClosure ℚ F (normalClosure ℚ F K) :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  exact hc.normal

lemma common (F L K : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ E : IntermediateField ℚ K, NumberField E ∧ Normal ℚ E ∧
      normalClosure ℚ F K ≤ E ∧ normalClosure ℚ L K ≤ E := by
  have := normal (K := K) (F := F)
  have := normal (K := K) (F := L)
  exact ⟨normalClosure ℚ F K ⊔ normalClosure ℚ L K,NumberField.of_module_finite ℚ _,
    inferInstance,le_sup_left,le_sup_right⟩

variable {E : IntermediateField ℚ K} (hF : normalClosure ℚ F K ≤ E)

def up (σ : F →+* K) : F →+* E :=
  σ.codRestrict E fun x => hF (σ.toRatAlgHom.fieldRange_le_normalClosure ⟨x,rfl⟩)

@[simp] lemma up_apply (σ : F →+* K) (x : F) : (up hF σ x : K) = σ x := rfl

def move (g : E ≃ₐ[ℚ] E) (σ : F →+* K) : F →+* K :=
  E.val.toRingHom.comp (g.toRingEquiv.toRingHom.comp (up hF σ))

lemma move_mul (g k : E ≃ₐ[ℚ] E) (σ : F →+* K) :
    move hF (g*k) σ = move hF g (move hF k σ) := by
  ext x
  exact congrArg (fun z : E => (g z : K)) (Subtype.ext (show
    (k (up hF σ x) : K) = (up hF (move hF k σ) x : K) from rfl))

@[instance_reducible] def action : MulAction (E ≃ₐ[ℚ] E) (F →+* K) where
  smul := move hF
  mul_smul := move_mul hF
  one_smul _ := rfl

lemma transitive [NumberField E] [Normal ℚ E] :
    let _ := action hF
    IsPretransitive (E ≃ₐ[ℚ] E) (F →+* K) := by
  let _ := action hF
  constructor
  intro σ τ
  let : Algebra F E := (up hF σ).toAlgebra
  let ψ := (up hF τ).toRatAlgHom.liftNormal E
  refine ⟨AlgEquiv.ofBijective ψ ψ.bijective,RingHom.ext fun x => ?_⟩
  exact congrArg (fun z : E => (z : K)) ((up hF τ).toRatAlgHom.liftNormal_commutes E x)

lemma stabilizer_eq (σ : F →+* K) :
    let _ := action hF
    stabilizer (E ≃ₐ[ℚ] E) σ = (up hF σ).toRatAlgHom.fieldRange.fixingSubgroup := by
  let _ := action hF
  ext g
  rw [mem_stabilizer_iff, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    obtain ⟨a,rfl⟩ := hx
    exact Subtype.ext (DFunLike.congr_fun h a)
  · intro h
    exact RingHom.ext fun a => congrArg (fun z : E => (z : K)) (h _ ⟨a,rfl⟩)

variable (hL : normalClosure ℚ L K ≤ E) [NumberField E] [Normal ℚ E]

lemma identify (σ : F →+* K) (τ : L →+* K)
    (he : let _ := action hF
          let _ := action hL
          stabilizer (E ≃ₐ[ℚ] E) σ = stabilizer (E ≃ₐ[ℚ] E) τ) :
    Nonempty (F ≃ₐ[ℚ] L) := by
  have : IsGalois ℚ E := .mk
  have h := (stabilizer_eq hF σ).symm.trans (he.trans (stabilizer_eq hL τ))
  have hs := congrArg fixedField h
  rw [IsGalois.fixedField_fixingSubgroup, IsGalois.fixedField_fixingSubgroup] at hs
  exact ⟨(up hF σ).toRatAlgHom.equivFieldRange.trans ((equivOfEq hs).trans
    (up hL τ).toRatAlgHom.equivFieldRange.symm)⟩

end TruthMines.Results.UnitLengths.Envelope
