module

public import TruthMines.Results.JacobianIntermediate.Project

/-!
# Extension of the constants in a Keller pair and its function field
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianIntermediate


noncomputable section

variable {K : Type*} [Field K]

variable {E : Type*} [Field E] [Algebra K E]
variable {P Q H F G : MvPolynomial (Fin 2) K} {x y : Plane K}
variable {U V : MvPolynomial (Fin 2) E} {u v : Plane E}

variable (E)

theorem extend_inj : Function.Injective (extend E (K:=K)) :=
  MvPolynomial.map_injective _ (algebraMap K E).injective

def changeField : Plane K →+* Plane E :=
  IsFractionRing.lift (K:=Plane K) (g:=inc.comp (extend E (K:=K))) (inc_inj.comp (extend_inj E))

theorem change_inc (P : MvPolynomial (Fin 2) K) :
    changeField E (inc P) = inc (extend E P) :=
  IsFractionRing.lift_algebraMap (K:=Plane K) (g:=inc.comp (extend E (K:=K)))
    (inc_inj.comp (extend_inj E)) P

theorem change_constant (c : K) :
    changeField E (algebraMap K (Plane K) c) =
      algebraMap E (Plane E) (algebraMap K E c) := by
  change changeField E (inc (MvPolynomial.C c))=inc (MvPolynomial.C (algebraMap K E c))
  rw [change_inc,extend,MvPolynomial.map_C]

theorem change_keller (h : IsPlanarKellerPair P Q) :
    IsPlanarKellerPair (extend E P) (extend E Q) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨Units.map (algebraMap K E).toMonoidHom c,?_⟩
  have he := congrArg (extend E) hc
  rw [jacobianBracket,extend,map_sub,map_mul,map_mul,MvPolynomial.map_C] at he
  rw [jacobianBracket,extend,MvPolynomial.pderiv_map,MvPolynomial.pderiv_map,
    MvPolynomial.pderiv_map,MvPolynomial.pderiv_map]
  exact he

theorem change_mem (h : y∈generated P x) :
    changeField E y∈generated (extend E P) (changeField E x) := by
  rw [gen_iff] at h
  let D := generated (extend E P) (changeField E x)
  induction h using IntermediateField.adjoin_induction with
  | mem a ha =>
    rcases ha with rfl|ha
    · rw [change_inc]
      exact ground_le _ (IntermediateField.mem_adjoin_simple_self E _)
    have he : a=x := ha
    rw [he]
    exact gen_var _ _
  | algebraMap a =>
    rw [change_constant]
    exact ground_le _ ((ground (extend E P)).algebraMap_mem _)
  | add a b _ _ ha hb => rw [map_add];exact D.add_mem ha hb
  | inv a _ ha => rw [map_inv₀];exact D.inv_mem ha
  | mul a b _ _ ha hb => rw [map_mul];exact D.mul_mem ha hb

end
end TruthMines.JacobianIntermediate
