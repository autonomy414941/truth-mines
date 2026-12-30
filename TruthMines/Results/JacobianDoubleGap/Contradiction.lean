module

public import TruthMines.Results.JacobianDoubleGap.Quotients

/-!
# A constant product rules out the second commutation
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {m b k n : ℕ} {r s u v d D i w j : ℤ}
variable {P Q H V F G R T Y Z : LaurentPolyY K}
variable {B I J : Polynomial K} {z : K}

private theorem constant_left {c : K} (hf : Regular F) (hg : Regular G)
    (hc : c≠0) (he : F*G=C c) : F=C (F.coeff (0,0)) := by
  have hn : G≠0 := by
    intro hz
    rw [hz,mul_zero,C_eq_monom] at he
    have hh := congrArg (fun R : LaurentPolyY K => R.coeff (0,0)) he
    rw [coeff_zero,coeff_monom_same] at hh
    exact hc hh.symm
  obtain ⟨p,hp,hw⟩ := exists_mem_support_weight_eq_vWeight 1 1 hn
  have ht : 0≤vWeight 1 1 G := by
    rw [← hw,weight,one_mul,one_mul]
    exact add_nonneg (reg_iff.mp hg _ hp) (Int.natCast_nonneg _)
  have hb : Bound 1 1 0 F := by
    apply limit_mul_cancel (exact_limit _ _ G) (exact_face (by decide : (1:ℤ)≠0) 1 hn) (by decide)
    rw [mul_comm,he,add_zero]
    exact (bound_C _ _ _).weaken ht
  apply ext_coeff
  intro x y
  rw [C_eq_monom,coeff_monom]
  split_ifs with e
  · rw [e]
  by_contra h
  have hy : (x,y) ∈ F.coeff.support := Finsupp.mem_support_iff.mpr h
  have h₁ : 0≤x := reg_iff.mp hf _ hy
  have h₂ : 1*x+1*(y:ℤ)≤0 := hb _ hy
  exact e (Prod.ext (by simp;omega) (by simp;omega))

theorem reg_subAt (h : Regular H) (I : Polynomial K) : Regular (subAt H I) :=
  (subAt_bound h le_rfl (le_refl I.natDegree)).weaken (by rw [mul_zero])

theorem impossible [CharZero K] {c : K} (hp : Regular P) (hh : Regular H)
    (hc : c≠0) (hj : laurentBracket P Q=C c)
    (hu : laurentBracket P (upper I J P Q H)=0) : False := by
  let A := diff I P H
  let E := A^2+subAt H (extra I J)
  have ha : Regular A := hp.sub (reg_subAt hh _)
  have he : Regular E := ((ha.pow 2).weaken (by simp)).add (reg_subAt hh _)
  have ht := upper_bracket I J P Q H
  rw [hj,hu,zero_add,num_eq,← C_mul] at ht
  have hn : (2:K)*c≠0 := mul_ne_zero (by norm_num) hc
  have hv : E=C (E.coeff (0,0)) :=
    constant_left he (regular_bracket hp hh) hn ht.symm
  have hv' : laurentBracket P H≠0 := by
    intro hz
    rw [hz,mul_zero,C_eq_monom] at ht
    have hx := congrArg (fun R : LaurentPolyY K => R.coeff (0,0)) ht
    rw [coeff_monom_same,coeff_zero] at hx
    exact hn hx
  have h₁ : laurentBracket H E=0 := by rw [hv,laurentBracket_C_right]
  unfold E at h₁
  rw [laurentBracket_add_right,subAt_deriv,laurentBracket_self,mul_zero,add_zero,
    laurentBracket_skew,pow_two,laurentBracket_mul_left,
    show laurentBracket A H=laurentBracket P H from diff_bracket _ _ _] at h₁
  have hn₂ : C (2:K)≠0 := by
    intro h
    rw [C_eq_monom] at h
    have hx := congrArg (fun R : LaurentPolyY K => R.coeff (0,0)) h
    rw [coeff_monom_same,coeff_zero] at hx
    norm_num at hx
  have h₂ : A=0 := by
    refine (mul_eq_zero.mp (show A*laurentBracket P H=0 from ?_)).resolve_right hv'
    apply mul_left_cancel₀ hn₂
    rw [← num_eq, mul_zero]
    linear_combination -h₁
  apply hv'
  rw [← diff_bracket I,show diff I P H=0 from h₂,laurentBracket_zero_left]

theorem Strict.obstruction [CharZero K] [IsAlgClosed K] (h : Strict m b 1 1 b P Q B)
    (hp : PureTop (m*b) P) (hq : Regular Q) : False := by
  have hm := Nat.mul_pos (show 0<m by have := h.hm;omega) h.pos
  obtain ⟨V,H,hv,hh,hs⟩ := quotients hp hm hq
  obtain ⟨I,J,hlo,hhi⟩ := h.both_powers (by have := h.pos;omega) hs
  have hr : Regular (lower I P V H) :=
    (hv.sub (regular_mul hp.reg hh)).add (reg_subAt hh _)
  have he := commute hp hm hr hlo
  have ht : Regular (upper I J P Q H) := by
    apply Bound.sub
    · exact ((times_bound hq 2).sub
        (regular_mul ((hp.reg.pow 2).weaken (by simp)) hh)).add
          (regular_mul (times_bound hp.reg 2) (reg_subAt hh _))
    exact reg_subAt hh _
  obtain ⟨c,hc,hj⟩ := h.pair.unit
  exact impossible hp.reg hh hc hj (commute hp hm ht (hhi he))

end
end TruthMines.JacobianDoubleGap
