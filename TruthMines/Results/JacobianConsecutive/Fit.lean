module

public import TruthMines.Results.JacobianConsecutive.Integral


/-!
# One polynomial for all branches
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {m b k : ℕ} {r s u v d D I : ℤ} {P Q H : LaurentPolyY K}
variable {B : Polynomial K} {z : K} {a : ℕ → K}

variable [CharZero K]

theorem Stage.ratio_faces (h : Stage m b r s d P Q B) :
    ∃ t : K, t ≠ 0 ∧ face r s ((m+1)*d-s) (pderivY Q) =
      Polynomial.C t*B*face r s (m*d-s) (pderivY P) := by
  obtain ⟨c,hc,hp⟩ := h.fp
  obtain ⟨e,he,hq⟩ := h.fq
  have hm : (m:K) ≠ 0 := Nat.cast_ne_zero.mpr (by have := h.hm;omega)
  have hn : (↑(m+1:ℕ):K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let t := e*↑(m+1:ℕ)/(c*m)
  have ht : t*(c*m)=e*↑(m+1:ℕ) := div_mul_cancel₀ _ (mul_ne_zero hc hm)
  have hx := congrArg (Polynomial.C : K →+* Polynomial K) ht
  simp only [map_mul] at hx
  refine ⟨t,div_ne_zero (mul_ne_zero he hn) (mul_ne_zero hc hm),?_⟩
  rw [Nat.cast_succ] at hq
  rw [face_dy h.hp,face_dy h.hq,hq,hp,Polynomial.derivative_C_mul,Polynomial.derivative_C_mul]
  have hy := derivative_times_power B (m+1)
  rw [pow_succ] at hy ⊢
  apply mul_left_cancel₀ h.hb
  linear_combination Polynomial.C e*hy - Polynomial.C t*Polynomial.C c*B*
    (derivative_times_power B m) - B*B^m*B.derivative*hx

theorem Stage.correction (h : Stage m b r s d P Q B) (hk : k ≤ m+1)
    (e : Excess m r s d (d*k) a P Q) :
    ∃ a' : ℕ → K, Bound r s ((m+1)*(m*d-s)+d*k-1) (num m a' P Q) := by
  obtain ⟨c,_,hf⟩ := (h.ratio e).integer h.hd h.hb e.ne (pow_ne_zero _ h.ft)
  obtain ⟨t,ht,he⟩ := h.ratio_faces
  let w := c/(t^k)
  let T := pderivY P
  let V := pderivY Q
  let a' := fun i => a i - if i=k then w else 0
  have hn : num m a' P Q = num m a P Q - C w*T^(m+1-k)*V^k := by
    unfold a' num T V
    rw [bin_modify _ _ hk,← add_sub_assoc]
  have hb : (↑m+1)*(m*d-s)+d*k = ↑(m+1-k:ℕ)*(m*d-s)+k*((m+1)*d-s) := by
    rw [Nat.cast_sub hk,Nat.cast_succ]
    ring
  have hx := (((dy_limit h.hp).pow (m+1-k)).scale w).mul ((dy_limit h.hq).pow k)
  refine ⟨a',?_⟩
  rw [hn]
  apply (e.top.sub (by rw [hb];exact hx)).drop h.hr.ne'
  rw [face_sub,hf,sub_eq_zero,hb,(((dy_limit h.hp).pow _).scale w).face_mul
    ((dy_limit h.hq).pow _),((dy_limit h.hp).pow _).face_scale,(dy_limit h.hp).face_pow,
    (dy_limit h.hq).face_pow,he]
  have hc : Polynomial.C w * (Polynomial.C t)^k = Polynomial.C c := by
    rw [← map_pow,← map_mul,div_mul_cancel₀ _ (pow_ne_zero _ ht)]
  have ht' : (face r s (m*d-s) T)^(m+1) =
      (face r s (m*d-s) T)^(m+1-k)*(face r s (m*d-s) T)^k := by
    rw [← pow_add,Nat.sub_add_cancel hk]
  unfold T at ht'
  rw [ht',← hc,mul_pow,mul_pow]
  ring

/-- Remove the top positive weight repeatedly. Only powers of the
derivative ratio with integer exponents in [1,m+1] are needed. -/
theorem Stage.fit [IsAlgClosed K] (h : Stage m b r s d P Q B) (hh : d < (r+s)*b) :
    ∃ a : ℕ → K, Fitted m r s d a P Q := by
  have aux : ∀ (j : ℕ) (a : ℕ → K), (j:ℤ) ≤ (m+1)*d →
      Bound r s ((m+1)*(m*d-s)+j) (num m a P Q) →
      ∃ a : ℕ → K, Fitted m r s d a P Q := by
    intro j
    induction j with
    | zero =>
      intro a _ ha
      exact ⟨a,by simpa only [Fitted,Nat.cast_zero,add_zero] using ha⟩
    | succ j ih =>
      intro a hj ha
      have h₁ : (0:ℤ) < ↑(j+1:ℕ) := by omega
      have step (a' : ℕ → K) (h' : Bound r s ((m+1)*(m*d-s)+↑(j+1:ℕ)-1) (num m a' P Q)) :
          ∃ a : ℕ → K, Fitted m r s d a P Q :=
        ih a' (by omega) (h'.weaken (by omega))
      by_cases hz : face r s ((m+1)*(m*d-s)+↑(j+1:ℕ)) (num m a P Q) = 0
      · exact step a (ha.drop h.hr.ne' hz)
      have e : Excess m r s d ↑(j+1:ℕ) a P Q := ⟨h₁,ha,hz⟩
      obtain ⟨x,hx⟩ := h.integer hh e
      have hx' := pos_of_mul_pos_right (show 0 < d*x by omega) h.hd.le
      obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le hx'.le
      have hk : k ≤ m+1 := by
        have := le_of_mul_le_mul_left (show d*k ≤ d*(m+1) by linarith) h.hd
        omega
      rw [hx] at e
      obtain ⟨a',ho⟩ := h.correction hk e
      exact step a' (by rw [hx];exact ho)
  obtain ⟨j,hj⟩ := Int.eq_ofNat_of_zero_le (mul_nonneg (show (0:ℤ) ≤ m+1 by omega) h.hd.le)
  exact aux j (fun _ => 0) hj.ge ((num_bound h.hp h.hq h.hd.le _).weaken (by linarith))

end
end TruthMines.JacobianConsecutive
