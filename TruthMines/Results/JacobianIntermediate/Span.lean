module

public import TruthMines.Results.JacobianIntermediate.Project

/-!
# Projecting the algebra generated over the larger constant field
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture

noncomputable section

variable {K : Type*} [Field K]

variable {E : Type*} [Field E] [Algebra K E]
variable {P Q H F G : MvPolynomial (Fin 2) K} {x y : Plane K}
variable {U V : MvPolynomial (Fin 2) E} {u v : Plane E}

/-- Every coefficient functional yields an element of the original
field. In the induction this property is tested on all right factors. -/
def projects (P Q : MvPolynomial (Fin 2) K) (U : MvPolynomial (Fin 2) E) : Prop :=
  ∀ φ : E →ₗ[K] K, inc (project φ U) ∈ generated P (inc Q)

theorem projects.mul (h : projects P Q U) (hh : inc H ∈ generated P (inc Q)) :
    projects P Q (extend E H*U) := by
  intro φ
  rw [project_mul,map_mul]
  exact (generated P (inc Q)).mul_mem hh (h φ)

private theorem acts (hu : u ∈ Algebra.adjoin E
    ({inc (extend E P),inc (extend E Q)} : Set (Plane E))) :
    ∃ U, inc U=u ∧ ∀ V, projects P Q V → projects P Q (U*V) := by
  induction hu using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with rfl|ha
    · exact ⟨_,rfl,fun V hv => hv.mul
        (ground_le _ (IntermediateField.mem_adjoin_simple_self K (inc P)))⟩
    have he : a=inc (extend E Q) := ha
    exact ⟨_,he.symm,fun V hv => hv.mul (gen_var P _)⟩
  | algebraMap a =>
    refine ⟨MvPolynomial.C a,rfl,?_⟩
    intro V hv φ
    rw [project_scale]
    exact hv _
  | add a b _ _ ha hb =>
    obtain ⟨U,rfl,hU⟩ := ha
    obtain ⟨W,rfl,hW⟩ := hb
    refine ⟨U+W,map_add _ _ _,?_⟩
    intro V hv φ
    rw [add_mul,map_add,map_add]
    exact (generated P (inc Q)).add_mem (hU V hv φ) (hW V hv φ)
  | mul a b _ _ ha hb =>
    obtain ⟨U,rfl,hU⟩ := ha
    obtain ⟨W,rfl,hW⟩ := hb
    refine ⟨U*W,map_mul _ _ _,?_⟩
    intro V hv
    rw [mul_assoc]
    exact hU _ (hW V hv)

theorem projected (hu : u ∈ Algebra.adjoin E
    ({inc (extend E P),inc (extend E Q)} : Set (Plane E))) :
    ∃ U, inc U=u ∧ projects P Q U := by
  obtain ⟨U,he,h⟩ := acts hu
  have ho : projects P Q (1:MvPolynomial (Fin 2) E) := by
    intro φ
    rw [← map_one (MvPolynomial.C : E →+* MvPolynomial (Fin 2) E),project_C]
    exact ground_le _ ((ground P).algebraMap_mem _)
  exact ⟨_,he,by simpa only [mul_one] using h 1 ho⟩

end
end TruthMines.JacobianIntermediate
