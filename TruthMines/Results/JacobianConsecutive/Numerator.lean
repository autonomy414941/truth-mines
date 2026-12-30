module

public import TruthMines.Results.JacobianConsecutive.Contact


/-!
# The top weight of the cleared polynomial
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {m : ℕ} {r s d : ℤ} {P Q : LaurentPolyY K}
variable {a : ℕ → K}

def Fitted (m : ℕ) (r s d : ℤ) (a : ℕ → K) (P Q : LaurentPolyY K) : Prop :=
  Bound r s ((m+1)*(m*d-s)) (num m a P Q)

theorem num_bound (hp : Bound r s (m*d) P) (hq : Bound r s ((m+1)*d) Q)
    (hd : 0 ≤ d) (a : ℕ → K) :
    Bound r s ((m+1)*((m+1)*d-s)) (num m a P Q) := by
  have ht := dy_limit hp
  have hv := dy_limit hq
  apply Bound.add
  · apply Bound.sub
    · exact (hq.mul (ht.pow (m+1))).weaken (by push_cast; linarith)
    exact ((hp.mul hv).mul (ht.pow m)).weaken (by linarith)
  rw [show (↑m+1:ℤ)*d-s=m*d-s+d by ring,← Nat.cast_succ]
  exact bin_bound ht (hv.weaken (by linarith)) hd _ _

theorem num_face (hp : Bound r s (m*d) P) (hq : Bound r s ((m+1)*d) Q)
    (hd : 0 < d) (a : ℕ → K) :
    face r s ((m+1)*((m+1)*d-s)) (num m a P Q) =
      face r s ((m+1)*d) Q * (face r s (m*d) P).derivative^(m+1) -
      face r s (m*d) P * (face r s ((m+1)*d) Q).derivative *
        (face r s (m*d) P).derivative^m +
      Polynomial.C (a (m+1)) * (face r s ((m+1)*d) Q).derivative^(m+1) := by
  have ht := dy_limit hp
  have hv := dy_limit hq
  have h₁ := hq.face_mul (ht.pow (m+1))
  have h₂ := (hp.mul hv).face_mul (ht.pow m)
  have h₃ := bin_face ht (hv.weaken (by linarith : ((m:ℤ)+1)*d-s ≤ m*d-s+d)) hd (m+1) a
  rw [show (m+1)*d+↑(m+1:ℕ)*(m*d-s) = (m+1)*((m+1)*d-s) by push_cast; ring,
    ht.face_pow,face_dy hp] at h₁
  rw [show m*d+((m+1)*d-s)+m*(m*d-s) = (m+1)*((m+1)*d-s) by ring,
    hp.face_mul hv,ht.face_pow,face_dy hp,face_dy hq] at h₂
  rw [show m*d-s+d = (m+1)*d-s by ring,Nat.cast_succ,face_dy hq] at h₃
  rw [num,face_add,face_sub,h₁,h₂,h₃]

theorem mix_limits {u v D : ℤ} (ho : Bound u v D P) (hw : Bound r s d P) :
    Bound (u+r) (v+s) (D+d) P := by
  intro p hp
  convert add_le_add (ho p hp) (hw p hp) using 1
  unfold weight; ring

theorem mixed_face {u v D I : ℤ} {j : ℕ} (hr : 0 < r)
    (hu : 0 < u) (hs : u*s < r*v) (ho : Bound u v D P)
    (hw : Bound r s d P) (hi : r*I+s*j=d) (hi' : u*I+v*j=D) :
    face (u+r) (v+s) (D+d) P = Polynomial.C (P.coeff (I,j)) * Polynomial.X^j := by
  apply Polynomial.ext
  intro b
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with he
  · subst b
    exact coeff_face (by omega) (by linarith) _
  by_contra hn
  obtain ⟨i,hx,heq⟩ := point_of_face_coeff hn
  have hu' : u*i+v*b ≤ D := ho _ hx
  have hr' : r*i+s*b ≤ d := hw _ hx
  have e₁ : u*i+v*b = D := by linarith
  have e₂ : r*i+s*b = d := by linarith
  have g : (r*v-u*s)*(b:ℤ) = (r*v-u*s)*(j:ℤ) := by
    linear_combination r*e₁ - u*e₂ - r*hi' + u*hi
  have := Int.ofNat_inj.mp (mul_left_cancel₀ (sub_pos.mpr hs).ne' g)
  omega

theorem mixed_num {u v D : ℤ}
    (hp : Bound r s (m*d) P) (hq : Bound r s ((m+1)*d) Q)
    (hd : 0 < d) (hD : 0 < D) (ho : Fitted m u v D a P Q) :
    face (u+r) (v+s) ((m+1)*((m+1)*(D+d)-(v+s))) (num m a P Q) = 0 := by
  apply (mix_limits ho (num_bound hp hq hd.le a)).face_zero
  have := mul_pos (show 0 < (m:ℤ)+1 by omega) hD
  linarith

end
end TruthMines.JacobianConsecutive
