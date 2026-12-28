module

public import TruthMines.Results.JacobianElliptic.Scaling
public import TruthMines.Results.JacobianIntermediate.Change

/-!
# Extending a Weierstrass presentation with its generation condition
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}

variable (E : Type*) [Field E] [Algebra K E]

private theorem extend_mem {S : Set (Plane K)} {D : IntermediateField E (Plane E)}
    (hs : ∀ z∈S, changeField E z∈D) (hx : x∈IntermediateField.adjoin K S) :
    changeField E x∈D := by
  induction hx using IntermediateField.adjoin_induction with
  | mem a ha => exact hs _ ha
  | algebraMap a =>
    rw [change_constant]
    exact D.algebraMap_mem _
  | add a b _ _ ha hb => rw [map_add];exact D.add_mem ha hb
  | inv a _ ha => rw [map_inv₀];exact D.inv_mem ha
  | mul a b _ _ ha hb => rw [map_mul];exact D.mul_mem ha hb

theorem change_ground (hx : x∈ground P) :
    changeField E x∈ground (extend E P) := by
  apply extend_mem E (S:={inc P}) _ hx
  intro z hz
  rw [show z=inc P from hz,change_inc]
  exact IntermediateField.mem_adjoin_simple_self _ _

theorem change_spans (h : Spans P x y) :
    Spans (extend E P) (changeField E x) (changeField E y) := by
  let D := IntermediateField.adjoin E
    ({inc (extend E P),changeField E x,changeField E y} : Set (Plane E))
  have h₁ (u : Plane K) : changeField E u∈D := by
    apply extend_mem E (S:={inc P,x,y})
    · intro z hz
      apply IntermediateField.subset_adjoin
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz ⊢
      rcases hz with rfl|rfl|rfl <;> simp [change_inc]
    rw [show IntermediateField.adjoin K ({inc P,x,y} : Set (Plane K))=⊤ from h]
    exact IntermediateField.mem_top
  have h₂ (F : MvPolynomial (Fin 2) E) : inc F∈D := by
    induction F using MvPolynomial.induction_on with
    | C a => exact D.algebraMap_mem a
    | add a b ha hb => rw [map_add];exact D.add_mem ha hb
    | mul_X a i ha =>
      have hi := h₁ (inc (MvPolynomial.X i))
      rw [change_inc,extend,MvPolynomial.map_X] at hi
      rw [map_mul]
      exact D.mul_mem ha hi
  change D=⊤
  apply top_unique
  intro u _
  obtain ⟨F,G,_,he⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 2) E) u
  exact he ▸ D.div_mem (h₂ F) (h₂ G)

theorem change_degree (F : MvPolynomial (Fin 2) K) :
    (extend E F).totalDegree=F.totalDegree := by
  rw [extend,MvPolynomial.totalDegree,MvPolynomial.totalDegree,
    MvPolynomial.support_map_of_injective _ (algebraMap K E).injective]

theorem change_presents (h : Presents P a b) :
    Presents (extend E P) (changeField E a) (changeField E b) := by
  obtain ⟨hd,x,y,he,hg⟩ := h
  have hd' := (map_ne_zero_iff (changeField E (K:=K)) (changeField E (K:=K)).injective).mpr hd
  have he' := congrArg (changeField E) he
  simp only [map_add,map_mul,map_pow,map_ofNat] at hd' he'
  exact ⟨hd',_,_,he',change_spans E hg⟩

end
end TruthMines.JacobianElliptic
