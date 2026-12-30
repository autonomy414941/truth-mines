module

public import TruthMines.Results.JacobianConsecutive.Fibers
public import TruthMines.Results.JacobianConsecutive.Division
public import TruthMines.Results.JacobianConsecutive.Tree


/-!
# The uniform power bound contradicts the constant bracket
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G H J R T : LaurentPolyY K} {m n b g i j : ℕ} {a : ℕ → K} {c : K}

private theorem constant_of_zero (hf : Regular F) (h : Bound 1 1 0 F) :
    F = C (F.coeff (0,0)) := by
  apply ext_coeff
  intro x y
  rw [C_eq_monom,coeff_monom]
  split_ifs with he
  · rw [he]
  by_contra hn
  have hp : (x,y) ∈ F.coeff.support := Finsupp.mem_support_iff.mpr hn
  have hx : 0 ≤ x := reg_iff.mp hf _ hp
  have hw : 1*x+1*(y:ℤ) ≤ 0 := h _ hp
  exact he (Prod.ext (by simp;omega) (by simp;omega))

private theorem product_constant (hf : Regular F) (hg : Regular G)
    (hc : c ≠ 0) (he : F*G=C c) : F = C (F.coeff (0,0)) := by
  have hn : F*G ≠ 0 := by
    rw [he,C_eq_monom]
    intro h
    have hh := congrArg (fun H : LaurentPolyY K => H.coeff (0,0)) h
    rw [coeff_monom_same,coeff_zero] at hh
    exact hc hh
  have h₁ : F ≠ 0 := left_ne_zero_of_mul hn
  have h₂ : G ≠ 0 := right_ne_zero_of_mul hn
  obtain ⟨p,hp,hw⟩ := exists_mem_support_weight_eq_vWeight 1 1 h₂
  have h₀ : 0 ≤ vWeight 1 1 G := by
    rw [← hw,weight,one_mul,one_mul]
    exact add_nonneg (reg_iff.mp hg _ hp) (Int.natCast_nonneg _)
  have h₃ := vWeight_le_of_bound (ρ:=1) (σ:=1) (B:=0) hn
    (by rw [he];exact bound_C _ _ _)
  rw [(vWeight_and_leadForm_mul 1 1 h₁ h₂).1] at h₃
  exact constant_of_zero hf ((exact_limit _ _ _).weaken (by omega))

theorem conflict (hp : Regular P) (hh : Regular H) (hc : c ≠ 0)
    (hj : laurentBracket P Q = C c) (hw : laurentBracket P (work m a P Q H) = 0) :
    False := by
  have he := work_bracket m a P Q H
  rw [hj,hw,zero_add] at he
  have hr : Regular (err m a P H) := hp.sub (regular_val hh _ _)
  have ht := product_constant hr (regular_bracket hr hh) hc he.symm
  rw [ht,laurentBracket_C_left,mul_zero,C_eq_monom] at he
  have hv := congrArg (fun F : LaurentPolyY K => F.coeff (0,0)) he
  rw [coeff_monom_same,coeff_zero] at hv
  exact hc hv

theorem from_power_bounds [CharZero K] (hp : PureTop (m*b) P) (hm : 0 < m*b)
    (hq : Regular Q) (hh : Regular H) (hc : c ≠ 0)
    (hj : laurentBracket P Q = C c)
    (hw : FacePowers m b 1 1 b a P Q H) : False := by
  apply conflict (m:=m) (a:=a) hp.reg hh hc hj
  apply hp.dependent hm
  intro t i
  have hr : Regular ((work m a P Q H)^i) :=
    ((regular_work hp.reg hq hh).pow _).weaken (by rw [mul_zero])
  obtain ⟨J,R,he,_,hR,hs⟩ := (hp.fiber hm t).divide hr
  refine ⟨R,⟨J,by rw [he,add_sub_cancel_right]⟩,hR,?_⟩
  rw [Nat.cast_mul] at hs ⊢
  exact hw he (short_at_start hs)

theorem initial_obstruction [CharZero K] [IsAlgClosed K] {B : Polynomial K}
    (hp : PureTop (m*b) P) (hq : Regular Q) (g : Stage m b 1 1 b P Q B) : False := by
  have hm : 0 < m*b := Nat.mul_pos (by have := g.hm;omega) g.pos
  have hd : PureTop (m*b-1) (pderivY P) :=
    PureTop.deriv (by rw [Nat.sub_add_cancel hm];exact hp)
  obtain ⟨H,R,he,hh,_,hs⟩ := hd.divide (show Regular (pderivY Q) from
    (dy_limit hq).weaken (by decide))
  have hr : defect P Q H = R := by rw [defect,he]; ring
  have hx : Short 1 1 (limit m 1 1 b) ((m:ℤ)*b-1) (defect P Q H) := by
    rw [hr]
    rw [Nat.cast_sub hm,Nat.cast_mul,Nat.cast_one] at hs
    exact short_at_start hs
  obtain ⟨a,ha⟩ := g.uniform (by have := g.pos;omega) hx
  obtain ⟨c,hc,hj⟩ := g.pair.unit
  exact from_power_bounds hp hm hq hh hc hj ha

end
end TruthMines.JacobianConsecutive
