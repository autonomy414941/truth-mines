module

public import TruthMines.Results.JacobianElliptic.Index

/-!
# Equality in the upper weight comparison
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)
open JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H Z T : MvPolynomial (Fin 2) K}
variable {r s d j w i l u v : ℤ} {z c : K} {A B : Polynomial K}
variable {f : MvPolynomial (Fin 2) K →+* LaurentPolyY K}
variable {m n g : ℕ} {a b x y t : Plane K}
variable {D : Contact P Q} {L : Pole P Q}

namespace Leg

variable [CharZero K]

theorem edge (p : Leg D z L) (hf : F≠0)
    (h : L.wt F=D.wt F-D.wt P*((L.lens.initial F).natDegree:ℤ)) :
    (L.lens.initial F).natDegree=(D.init F).rootMultiplicity z := by
  apply le_antisymm (p.le_order hf)
  obtain ⟨i,hi,he⟩ := top_point (L.sharp hf).top
  have ht : LaurentPolyY.weight 1 (D.r+D.s-1)
      (i,(L.lens.initial F).natDegree)=D.wt F := by
    change L.r*i+L.s*((L.lens.initial F).natDegree:ℤ)=L.wt F at he
    rw [p.first,p.last] at he
    unfold LaurentPolyY.weight
    dsimp only
    linarith only [h,he]
  have hn := Polynomial.natTrailingDegree_le_of_ne_zero (face_spot (by decide) hi ht)
  rw [(p.retain hf).2] at hn
  exact hn

variable [IsAlgClosed K]

theorem equality (p : Leg D z L) (hf : F≠0) (vg : Vertical P G)
    (h : L.wt F-L.wt G+D.wt P*(((L.lens.initial F).natDegree:ℤ)-(L.lens.initial G).natDegree)≥
      D.wt F-D.wt G) :
    L.wt F-L.wt G+D.wt P*(((L.lens.initial F).natDegree:ℤ)-(L.lens.initial G).natDegree)=
      D.wt F-D.wt G ∧ (L.lens.initial F).natDegree=(D.init F).rootMultiplicity z := by
  have h₁ := (p.bounds hf).2
  have h₂ := p.exact_weight vg
  rw [← p.degree vg] at h₂
  exact ⟨le_antisymm (by linarith only [h₁,h₂]) h,p.edge hf (by linarith only [h₁,h₂,h])⟩

end Leg

end
end TruthMines.JacobianElliptic
