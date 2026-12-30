module

public import TruthMines.Results.JacobianIntermediate.Touch

/-!
# Approaching equal weights from either side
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

theorem face_spot {p : ℤ × ℕ} (hr : 0<r) (hp : p∈F.coeff.support) (he : weight r s p=d) :
    (face r s d F).coeff p.2≠0 := by
  rw [coeff_face hr.ne' (show r*p.1+s*p.2=d from he)]
  exact Finsupp.mem_support_iff.mp hp

theorem approach_up (hr : 0<r) (hs : s<r*i) (hf : F≠0) (hg : G≠0)
    (hl : vWeight r s F < vWeight r s G) (hh : vWeight 1 i G ≤ vWeight 1 i F) :
    ∃ x y w : ℤ, 0<x ∧ x*s<r*y ∧ y≤x*i ∧ Sharp x y w F ∧ Sharp x y w G ∧
      (face x y w G).rootMultiplicity 0 < (face x y w F).rootMultiplicity 0 := by
  obtain ⟨a,b,ha,hb,h⟩ := touch hf hg hl hh
  let x := a*r+b*1
  let y := a*s+b*i
  obtain ⟨he,h⟩ := h
  have hx : 0<x := add_pos_of_nonneg_of_pos (mul_nonneg ha hr.le) (by simpa)
  have h₁ : x*s<r*y := by unfold x y;linarith only [mul_lt_mul_of_pos_left hs hb]
  have h₂ : y≤x*i := by unfold x y;linarith only [mul_le_mul_of_nonneg_left hs.le ha]
  have hf' := sharp_exact hx.ne' y hf
  have hg' := sharp_exact hx.ne' y hg
  change vWeight x y F=vWeight x y G at he
  rw [← he] at hg'
  refine ⟨x,y,_,hx,h₁,h₂,hf',hg',?_⟩
  simp only [Polynomial.rootMultiplicity_eq_natTrailingDegree,map_zero,add_zero,Polynomial.comp_X]
  obtain ⟨j,hj,ht⟩ := first_point hf'.top rfl
  let p := (j,(face x y (vWeight x y F) F).natTrailingDegree)
  obtain ⟨q,hq,heq,hlt⟩ := h p hj ht
  have hc := face_spot hx hq (show weight x y q=vWeight x y F from heq.trans ht)
  apply (Polynomial.natTrailingDegree_le_of_ne_zero hc).trans_lt
  change q.2<p.2
  apply Int.ofNat_lt.mp
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr h₁.le)
  change weight x y q=weight x y p at heq
  linarith only [weights r s x y q,weights r s x y p,
    mul_lt_mul_of_pos_left hlt hx,congrArg (r*·) heq]

theorem approach_down (hr : 0<r) (hs : s<r*i) (hf : F≠0) (hg : G≠0)
    (hl : vWeight 1 i F < vWeight 1 i G) (hh : vWeight r s G ≤ vWeight r s F) :
    ∃ x y w : ℤ, 0<x ∧ x*s≤r*y ∧ y<x*i ∧ Sharp x y w F ∧ Sharp x y w G ∧
      (face x y w F).natDegree < (face x y w G).natDegree := by
  obtain ⟨a,b,ha,hb,h⟩ := touch hf hg hl hh
  let x := a*1+b*r
  let y := a*i+b*s
  obtain ⟨he,h⟩ := h
  have hx : 0<x := add_pos_of_nonneg_of_pos (by simpa) (mul_pos hb hr)
  have h₁ : x*s≤r*y := by unfold x y;linarith only [mul_le_mul_of_nonneg_left hs.le ha]
  have h₂ : y<x*i := by unfold x y;linarith only [mul_lt_mul_of_pos_left hs hb]
  have hf' := sharp_exact hx.ne' y hf
  have hg' := sharp_exact hx.ne' y hg
  change vWeight x y F=vWeight x y G at he
  rw [← he] at hg'
  refine ⟨x,y,_,hx,h₁,h₂,hf',hg',?_⟩
  obtain ⟨j,hj,ht⟩ := top_point hf'.top
  let p := (j,(face x y (vWeight x y F) F).natDegree)
  obtain ⟨q,hq,heq,hlt⟩ := h p hj ht
  have hc := face_spot hx hq (show weight x y q=vWeight x y F from heq.trans ht)
  apply lt_of_lt_of_le _ (Polynomial.le_natDegree_of_ne_zero hc)
  change p.2<q.2
  apply Int.ofNat_lt.mp
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr h₂.le)
  change weight x y q=weight x y p at heq
  linarith only [weights x y 1 i q,weights x y 1 i p,
    mul_lt_mul_of_pos_left hlt hx,heq]

end
end TruthMines.JacobianIntermediate
