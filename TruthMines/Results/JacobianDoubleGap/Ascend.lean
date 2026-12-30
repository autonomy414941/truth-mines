module

public import TruthMines.Results.JacobianDoubleGap.Defects
public import TruthMines.Results.JacobianConsecutive.Across

/-!
# Lifting a numerator bound from the children of a strict face
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {m b k n : ℕ} {r s u v d D i w j : ℤ}
variable {P Q H V F G R T Y Z : LaurentPolyY K}
variable {B I J : Polynomial K} {z : K} {x y : RatY K}

variable [CharZero K] [IsAlgClosed K]

theorem Strict.missing (h : Strict m b r s d P Q B)
    (hf : Sharp r s w F) (he : inc (pderivY P^n)*(x-inc H)=inc F)
    (hk : Small r s j (ham P x))
    (hm : j<m*d+(w-n*(m*d-s))-(r+s))
    (hl : ((face r s w F).natDegree:ℤ)<n*(m*b-1)) :
    ∃ z, 0<B.rootMultiplicity z ∧
      ((face r s w F).rootMultiplicity z:ℤ)<n*(m*B.rootMultiplicity z-1) := by
  have ht := h.first_den.pow n
  have hd : ((face r s (n*(m*d-s)) (pderivY P^n)).natDegree:ℤ) = n*(m*b-1) := by
    rw [h.first_den.lim.face_pow,Polynomial.natDegree_pow,face_dy h.hp,
      Polynomial.natDegree_derivative,h.dp,Nat.cast_mul,Nat.cast_sub
        (Nat.mul_pos (show 0<m by have := h.hm;omega) h.pos),Nat.cast_mul,Nat.cast_one]
  obtain ⟨z,hz⟩ := missing_order (Int.ofNat_lt.mp (hl.trans_eq hd.symm))
  have hb : (face r s (m*d) P).IsRoot z := by
    apply regular_pole (z:=z) (w:=w-n*(m*d-s)) h.hr.ne' h.hp h.md ht _ he hk hm
    · rw [add_sub_cancel];exact hz
    rw [add_sub_cancel];exact hf
  have hp := (Polynomial.rootMultiplicity_pos (h.fp.ne h.hb)).mpr hb
  have hx := h.fp.mult h.hb z
  have hk' : 0<B.rootMultiplicity z := Nat.pos_of_mul_pos_left (hx ▸ hp : 0<m*B.rootMultiplicity z)
  have ht' := (derivative_order hp).trans hx
  rw [h.first_den.lim.face_pow,mult_power h.first_den.top,face_dy h.hp] at hz
  have hy : ((face r s (m*d) P).derivative.rootMultiplicity z:ℤ) =
      m*B.rootMultiplicity z-1 := by rw [← Nat.cast_mul];omega
  refine ⟨z,hk',?_⟩
  rw [← hy,← Nat.cast_mul]
  exact_mod_cast hz

/-- The child bound is needed only when a low transverse exponent
witnesses its possible failure. The Jacobian calculation forces the
witness to lie over an actual root of the common basic face. -/
theorem Strict.ascend (h : Strict m b r s d P Q B)
    (he : inc (pderivY P^n)*(x-inc H)=inc F)
    (hk : Small r s j (ham P x))
    (hm : ∀ w, i<w → j<m*d+(w-n*(m*d-s))-(r+s))
    (hl : Short r s (2*i) (n*(m*b-1)) F)
    (down : ∀ {k z u v a} (t : Turn r s u v z), B.rootMultiplicity z=k →
      Entry m k u v d a (t.f P) (t.f Q) →
      Witness u v (2*(n*(s-v)+i)) (n*(m*k-1)) (t.L^n*t.f F) →
      Bound u v (n*(s-v)+i) (t.L^n*t.f F)) :
    Bound r s i F := by
  intro p hp
  by_contra! hh
  let w := vWeight r s F
  have hw : i<w := hh.trans_le (weight_le_vWeight hp)
  have hf := sharp_exact h.hr.ne' s (show F≠0 by intro e;simp [e] at hp)
  obtain ⟨z,hk',hz⟩ := h.missing hf he hk (hm _ hw)
    (hl (by change 2*i<2*w;omega) hf.lim hf.top)
  obtain ⟨u,v,a,t,g⟩ := h.follow rfl hk'
  obtain ⟨hg,eq⟩ := t.shift n hf.lim
  have hx : face u v (n*(s-v)+w) (t.L^n*t.f F)≠0 := by
    rw [eq,ne_eq,Polynomial.comp_X_add_C_eq_zero_iff];exact hf.top
  obtain ⟨l,h₁,h₂⟩ := first_point hx (show _=(face r s w F).rootMultiplicity z by
    rw [eq,Polynomial.rootMultiplicity_eq_natTrailingDegree])
  have hy : weight u v (l,(face r s w F).rootMultiplicity z)=n*(s-v)+w := h₂
  have ha := down t rfl g (fun q hq _ => ⟨_,h₁,(hg _ hq).trans_eq hy.symm,hz⟩) _ h₁
  rw [hy] at ha
  omega

end
end TruthMines.JacobianDoubleGap
