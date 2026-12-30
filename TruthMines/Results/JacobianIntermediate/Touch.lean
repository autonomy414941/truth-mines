module

public import TruthMines.Results.JacobianIntermediate.Lift
public import TruthMines.Results.JacobianIntermediate.Hit

/-!
# The first equal weight between two directions
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)

noncomputable section

variable {K : Type*} [Field K]

variable {r s u v d j l a e i M N : ℤ} {k m n b : ℕ}
variable {P Q F G E R W T Y : LaurentPolyY K} {z c : K}

/-- Every top point of F must meet a top point of G that was strictly
higher at the start. The direction need not be primitive. -/
theorem touch (hf : F≠0) (hg : G≠0)
    (hl : vWeight r s F < vWeight r s G) (hh : vWeight u v G ≤ vWeight u v F) :
    ∃ a b : ℤ, 0≤a ∧ 0<b ∧
      let x := a*r+b*u
      let y := a*s+b*v
      vWeight x y F=vWeight x y G ∧
      ∀ p ∈ F.coeff.support, weight x y p=vWeight x y F →
        ∃ q ∈ G.coeff.support, weight x y q=weight x y p ∧ weight r s p < weight r s q := by
  obtain ⟨q,hq,he⟩ := exists_mem_support_weight_eq_vWeight r s hg
  obtain ⟨p,hp,hd⟩ := exists_mem_support_weight_eq_vWeight u v hf
  have ha (i) (hi : i∈F.coeff.support) :
      ∃ j ∈ G.coeff.support, weight r s i < weight r s j :=
    ⟨q,hq,(weight_le_vWeight hi).trans_lt (hl.trans_eq he.symm)⟩
  obtain ⟨a,b,h₀,h₁,⟨w,hw,hmax⟩,hx⟩ := first_hit (r:=weight u v) ha
    ⟨p,hp,fun i hi => (weight_le_vWeight hi).trans (hh.trans_eq hd.symm)⟩
  refine ⟨a,b,h₀,h₁,?_⟩
  intro x y
  have eq (j) : a*weight r s j+b*weight u v j=weight x y j := by
    unfold weight x y
    ring
  simp only [eq] at hmax hx
  have hm : vWeight x y G ≤ vWeight x y F := by
    obtain ⟨z,hz,he⟩ := exists_mem_support_weight_eq_vWeight x y hg
    exact he.symm.le.trans ((hmax z hz).trans (weight_le_vWeight hw))
  have hj (i) (hi : i∈F.coeff.support) (he : weight x y i=vWeight x y F) :
      ∃ j ∈ G.coeff.support, weight x y j=weight x y i ∧ weight r s i<weight r s j :=
    hx i hi (fun j h => (weight_le_vWeight h).trans (hm.trans_eq he.symm))
  refine ⟨le_antisymm ?_ hm,hj⟩
  obtain ⟨i,hi,he⟩ := exists_mem_support_weight_eq_vWeight x y hf
  obtain ⟨j,hj',ht,_⟩ := hj i hi he
  exact (ht.trans he).symm.le.trans (weight_le_vWeight hj')

end
end TruthMines.JacobianIntermediate
