module

public import TruthMines.Results.JacobianConsecutive.Escape


/-!
# Eliminating the current layer of the common expression
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {m : ℕ} {r s u v d D L k : ℤ} {P Q Z : LaurentPolyY K} {a : ℕ → K}

theorem Window.drop (h : Window m r s u v d D L) (hk : 0 < k)
    (hp : Bound r s (m*d) P) (hp' : Bound u v (m*D) P)
    (hq : Bound r s ((m+1)*d) Q) (hq' : Bound u v ((m+1)*D) Q)
    (hz : Bound r s d Z) (hz' : Bound u v D Z)
    (ht : k < (m+1)*d)
    (hf : ((face r s (m*d-s) (pderivY P)).natDegree:ℤ) = m-1)
    (hu : Bound u v ((m+1)*(m*D-v)) (num m a P Q))
    (ha : Band r s u v (m*d) L k (m-2) (err m a P Z))
    (hb : Bound r s ((m+1)*d-k) (work m a P Q Z)) :
    Bound r s ((m+1)*d-k-1) (work m a P Q Z) := by
  apply hb.drop h.hr.ne'
  by_contra hn
  let B := face r s ((m+1)*d-k) (work m a P Q Z)
  let M : ℤ := B.natDegree
  have hM : 0 ≤ M := Int.natCast_nonneg _
  have hc : Cap r s ((m+1)*d-k-s) M (pderivY (work m a P Q Z)) := by
    apply cap_of_face h.hr.ne'
    rw [face_dy hb]
    exact Int.ofNat_le.mpr ((Polynomial.natDegree_derivative_le B).trans (Nat.sub_le _ _))
  have ba := ha.weaken le_rfl (show (m:ℤ)-2 ≤ m-2+M by omega)
  have bd := h.defect_band hk hz hz' ba hb hc
  have e₁ := h.first_error hk hp hp' ba bd
  have e₂ := h.second_error (a := a) hk hp hp' hq hq' hz hz' bd
  let G := (pderivY P)^(m+1) * work m a P Q Z
  let w := ((↑(m+1) : ℤ)*(m*d-s))+((m+1)*d-k)
  let j := (face r s w G).natDegree
  have hne : face r s (m*d-s) (pderivY P) ≠ 0 := by
    intro ht
    rw [ht,Polynomial.natDegree_zero,Nat.cast_zero] at hf
    have := h.hm
    omega
  have deg : (j:ℤ) = (m+1)*(m-1)+M := by
    unfold j w G
    rw [((dy_limit hp).pow (m+1)).face_mul hb,(dy_limit hp).face_pow,
      Polynomial.natDegree_mul (pow_ne_zero _ hne) hn,Polynomial.natDegree_pow]
    push_cast
    rw [hf]
  have hn' : face r s w G ≠ 0 := by
    unfold w G
    rw [((dy_limit hp).pow (m+1)).face_mul hb,(dy_limit hp).face_pow]
    exact mul_ne_zero (pow_ne_zero _ hne) hn
  have hj : (face r s w G).coeff j ≠ 0 := by
    unfold j
    rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hn'
  obtain ⟨i,hi,he⟩ := point_of_face_coeff hj
  have lw : (m+1)*(m*d-s) < w := by unfold w; push_cast; omega
  have lo := h.large lw he (by omega)
  have we : r*i+s*j=(m+1)*(m*d-s)+(m+1)*d-k := by
    rw [he]; unfold w; push_cast; ring
  have ej : (m+1)*(m-1)+M-1 < (j:ℤ) := by omega
  have z₁ := e₁.vanish we lo ej
  have z₂ := e₂.vanish we lo ej
  have z : (num m a P Q).coeff (i,j) = 0 := by
    by_contra h'
    exact lo.not_ge (hu _ (Finsupp.mem_support_iff.mpr h'))
  rw [num_expand m a P Q Z,coeff_add,coeff_sub,z₁,z₂,sub_zero,add_zero] at z
  exact Finsupp.mem_support_iff.mp hi z

end
end TruthMines.JacobianConsecutive
