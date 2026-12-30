module

public import TruthMines.Results.JacobianIntermediate.Operations

/-!
# Residues on the pole charts belong to the base
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianDegreeColumn JacobianF11

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {B : Polynomial K} {z c : K} {A : ℕ → Polynomial K}
variable {x y t u v : Plane K}

namespace Lens
variable (L : Lens P Q)

private theorem compose_linear {p : Polynomial K} (hp : p.natDegree=1) (q : Polynomial K) :
    ∃ b : Polynomial K, b.comp p=q := by
  have hn : p≠0 := by intro e;rw [e,Polynomial.natDegree_zero] at hp;contradiction
  have he : p.degree=1 := by rw [Polynomial.degree_eq_natDegree hn,hp,Nat.cast_one]
  have h := Polynomial.eq_X_add_C_of_degree_eq_one he
  let b := Polynomial.C (p.leadingCoeff⁻¹)*(Polynomial.X-Polynomial.C (p.coeff 0))
  have hb : b.comp p=Polynomial.X := by
    rw [show b=Polynomial.C (p.leadingCoeff⁻¹)*(Polynomial.X-Polynomial.C (p.coeff 0)) by rfl,
      Polynomial.mul_comp,Polynomial.sub_comp,Polynomial.X_comp,Polynomial.C_comp,Polynomial.C_comp]
    have he' : p-Polynomial.C (p.coeff 0) = Polynomial.C p.leadingCoeff*Polynomial.X :=
      sub_eq_iff_eq_add.mpr h
    rw [he',← mul_assoc,← map_mul,inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hn),
      map_one,one_mul]
  exact ⟨q.comp b,by rw [Polynomial.comp_assoc,hb,Polynomial.comp_X]⟩

theorem matching (hf : F≠0) : ∃ a : Polynomial K, a≠0 ∧
    L.initial (Polynomial.aeval P a)=L.initial F := by
  obtain ⟨a,he⟩ := compose_linear L.linear (L.initial F)
  have hn : a≠0 := by
    intro h
    rw [h,Polynomial.zero_comp] at he
    exact L.init_ne hf he.symm
  exact ⟨a,hn,by rw [L.initial_eq (L.base hn),(L.on_base a).2,he]⟩

theorem cancel (hf : F≠0) (hg : G≠0) (hw : L.wt F=L.wt G)
    (he : L.initial F=L.initial G) (hn : F-G≠0) :
    L.wt (F-G)<L.wt G := by
  have hb := L.sharp hf
  rw [hw] at hb
  have hl := vWeight_le_of_bound (L.sharp hn).ne
    (show Bound L.r L.s (L.wt G) (L.f (F-G)) by
      rw [map_sub];exact hb.lim.sub (L.sharp hg).lim)
  change L.wt (F-G) ≤ L.wt G at hl
  apply lt_of_le_of_ne hl
  intro hh
  apply L.init_ne hn
  rw [initial,hh,map_sub,face_sub]
  rw [initial,initial,hw] at he
  exact sub_eq_zero.mpr he

end Lens

end
end TruthMines.JacobianIntermediate
