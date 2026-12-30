module

public import TruthMines.Results.JacobianConsecutive.Stage
public import TruthMines.Results.JacobianConsecutive.Cleared
public import TruthMines.Results.JacobianConsecutive.Linked


/-!
# Orders of the numerator at a strict face
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {m b k : ℕ} {r s u v d D I : ℤ} {P Q H : LaurentPolyY K}
variable {B : Polynomial K} {z : K} {a : ℕ → K}

open Polynomial in
theorem derivative_order {F : K[X]} [CharZero K] (hz : 0 < F.rootMultiplicity z) :
    (derivative F).rootMultiplicity z + 1 = F.rootMultiplicity z := by
  classical
  have hf := (rootMultiplicity_pos'.mp hz).1
  obtain ⟨D,hD,hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd F hf z
  have hn' : eval z D ≠ 0 := fun w => hn (dvd_iff_isRoot.mpr w)
  let k := F.rootMultiplicity z
  let H := Polynomial.X - Polynomial.C z
  have hh : H ≠ 0 := X_sub_C_ne_zero z
  let G := Polynomial.C (k:K)*D + H*derivative D
  have hg : ¬G.IsRoot z := by
    simp only [IsRoot.def,G,H,eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,
      add_zero]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hz.ne') hn'
  have hg' : G ≠ 0 := fun e => hg (by simp [e])
  have eq : H*derivative F = H^k*G := by
    have hp := derivative_times_power H k
    have hh' : derivative H = 1 := by simp [H]
    rw [hh'] at hp
    change F=H^k*D at hD
    rw [hD,derivative_mul]
    unfold G
    linear_combination D*hp
  have hw := mul_ne_zero (pow_ne_zero k hh) hg'
  have hx := congrArg (fun R : K[X] => R.rootMultiplicity z) eq
  simp only [rootMultiplicity_mul (show H*derivative F ≠ 0 by rw [eq];exact hw),
    rootMultiplicity_mul hw,mult_power hh,rootMultiplicity_eq_zero hg,
    show H.rootMultiplicity z = 1 by simp [H,rootMultiplicity_X_sub_C],mul_one,add_zero] at hx
  exact (Nat.add_comm _ _).trans hx

/-- A positive leading discrepancy, measured after removing the denominator weight. -/
structure Excess (m : ℕ) (r s d j : ℤ) (a : ℕ → K) (P Q : LaurentPolyY K) : Prop where
  pos : 0 < j
  top : Bound r s ((m+1)*(m*d-s)+j) (num m a P Q)
  ne : face r s ((m+1)*(m*d-s)+j) (num m a P Q) ≠ 0

theorem excess_of_point {p : ℤ × ℕ} (hr : 0 < r) (hp : p ∈ (num m a P Q).coeff.support)
    (hh : (m+1)*(m*d-s) < weight r s p) : ∃ j, Excess m r s d j a P Q := by
  have he : num m a P Q ≠ 0 := by
    intro hz
    simp [hz] at hp
  refine ⟨vWeight r s (num m a P Q)-(m+1)*(m*d-s),
    sub_pos.mpr (hh.trans_le (weight_le_vWeight hp)),?_,?_⟩
  · rw [add_sub_cancel]
    exact exact_limit _ _ _
  rw [add_sub_cancel]
  exact exact_face hr.ne' s he

variable {j : ℤ} [CharZero K]

theorem Stage.ft (h : Stage m b r s d P Q B) :
    face r s (m*d-s) (pderivY P) ≠ 0 := by
  rw [face_dy h.hp,Polynomial.derivative_ne_zero,h.dp]
  exact (Nat.mul_pos (by have := h.hm; omega) h.pos).ne'

omit [CharZero K] in
theorem denominator_face (h : Bound r s (m*d) P) :
    face r s ((m+1)*(m*d-s)) ((pderivY P)^(m+1)) =
      (face r s (m*d-s) (pderivY P))^(m+1) := by
  simpa only [Nat.cast_succ] using (dy_limit h).face_pow (m+1)

theorem Stage.ratio (h : Stage m b r s d P Q B) (e : Excess m r s d j a P Q) :
    Ratio d j B (face r s ((m+1)*(m*d-s)+j) (num m a P Q))
      ((face r s (m*d-s) (pderivY P))^(m+1)) := by
  obtain ⟨c,_,hc⟩ := h.pair.unit
  obtain ⟨t,ht,hf⟩ := h.fp
  have he := numerator_top h.hp h.hq h.hd.le h.margin hc a e.pos e.top
  dsimp only at he
  rw [denominator_face h.hp,hf] at he
  exact Ratio.basic he ht (by have := h.hm; omega) h.hb

theorem Stage.degree_num (h : Stage m b r s d P Q B) (e : Excess m r s d j a P Q) :
    d * (((face r s ((m+1)*(m*d-s)+j) (num m a P Q)).natDegree:ℤ) -
      (m+1)*(m*b-1)) = j*b := by
  have he := ((h.ratio e).indices h.hd e.pos h.hb e.ne (pow_ne_zero _ h.ft) 0).1
  have hp := Nat.mul_pos (show 0 < m by have := h.hm;omega) h.pos
  rw [h.deg,Polynomial.natDegree_pow,face_dy h.hp,Polynomial.natDegree_derivative,h.dp,
    Nat.cast_mul,Nat.cast_succ,Nat.cast_sub hp,Nat.cast_mul,Nat.cast_one] at he
  exact he

theorem Stage.order_num (h : Stage m b r s d P Q B) (e : Excess m r s d j a P Q)
    (hz : B.rootMultiplicity z = k) (hk : 0 < k) :
    d * (((face r s ((m+1)*(m*d-s)+j) (num m a P Q)).rootMultiplicity z:ℤ) -
      (m+1)*(m*k-1)) = j*k := by
  have he := ((h.ratio e).indices h.hd e.pos h.hb e.ne (pow_ne_zero _ h.ft) z).2
  have hx := h.fp.mult h.hb z
  rw [hz] at hx
  have hm := Nat.mul_pos (show 0 < m by have := h.hm;omega) hk
  have ho := (derivative_order (hx.symm ▸ hm : 0 < (face r s (m*d) P).rootMultiplicity z)).trans hx
  have hy : (↑((face r s (m*d) P).derivative.rootMultiplicity z):ℤ) = m*k-1 := by
    rw [← Nat.cast_mul]
    omega
  rw [hz,mult_power h.ft,face_dy h.hp,Nat.cast_mul,Nat.cast_succ,hy] at he
  exact he

end
end TruthMines.JacobianConsecutive
