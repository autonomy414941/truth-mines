module

public import TruthMines.Results.JacobianIntermediate.Leading
public import TruthMines.Results.JacobianIntermediate.Estimate

/-!
# Leading forms at positive base weight and equal argument weights
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {B : Polynomial K} {z c : K} {A : ℕ → Polynomial K}
variable {f : MvPolynomial (Fin 2) K →+* LaurentPolyY K} {r s D w : ℤ}

theorem coefficient_face (hc : ∀ c, f (MvPolynomial.C c)=C c)
    (hp : Sharp r s D (f P)) (hd : 0<D) (hb : B.natDegree≤m) :
    Bound r s (↑m*D) (f (Polynomial.aeval P B)) ∧
    face r s (↑m*D) (f (Polynomial.aeval P B))=
      Polynomial.C (B.coeff m)*(face r s D (f P))^m := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hb),map_sum]
  have h (i : ℕ) : Bound r s (↑i*D) (f (B.coeff i • P^i)) := by
    rw [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,hc,map_pow]
    simpa only [zero_add] using (bound_C r s (B.coeff i)).mul (hp.lim.pow i)
  constructor
  · apply sum_limit
    intro i hi
    exact (h i).weaken (mul_le_mul_of_nonneg_right
      (Int.ofNat_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) hd.le)
  rw [face_sum,Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (by omega))]
  · rw [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,hc,map_pow]
    have he := (bound_C r s (B.coeff m)).face_mul (hp.lim.pow m)
    rw [zero_add,face_C,hp.lim.face_pow] at he
    exact he
  intro i hi he
  have hi' : i<m := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) he
  exact (h i).face_zero (mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr hi') hd)

theorem Leading.initial (h : Leading A d m k) (hc : ∀ c, f (MvPolynomial.C c)=C c)
    (hp : Sharp r s D (f P)) (hd : 0<D) (hf : Sharp r s w (f F)) (hg : Sharp r s w (f G))
    {W : Place K} (hw : W.val (face r s w (f G)) < W.val (face r s w (f F))) :
    Sharp r s (↑m*D+↑d*w) (f (form P A d F G)) ∧
    face r s (↑m*D+↑d*w) (f (form P A d F G)) =
      (face r s D (f P))^m * residueForm A d m (face r s w (f F)) (face r s w (f G)) := by
  have he (i : ℕ) (hi : i≤d) :
      ↑m*D+↑i*w+↑(d-i:ℕ)*w=↑m*D+↑d*w := by rw [Nat.cast_sub hi];ring
  have hb : Bound r s (↑m*D+↑d*w) (f (form P A d F G)) := by
    rw [form,map_sum]
    apply sum_limit
    intro i hi
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [← he i hi',map_mul,map_mul,map_pow,map_pow]
    exact ((coefficient_face hc hp hd (h.degree i hi')).1.mul (hf.lim.pow i)).mul
      (hg.lim.pow (d-i))
  suffices hl : face r s (↑m*D+↑d*w) (f (form P A d F G)) =
      (face r s D (f P))^m * residueForm A d m (face r s w (f F)) (face r s w (f G)) by
    refine ⟨⟨hb,?_⟩,hl⟩
    rw [hl]
    exact mul_ne_zero (pow_ne_zero _ hp.top) (h.value W hf.top hg.top hw).1
  rw [form,map_sum,face_sum,residueForm,binary,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  obtain ⟨hb',ha⟩ := coefficient_face hc hp hd (h.degree i hi')
  rw [← he i hi',map_mul,map_mul,map_pow,map_pow,(hb'.mul (hf.lim.pow i)).face_mul
    (hg.lim.pow (d-i)),hb'.face_mul (hf.lim.pow i),ha,hf.lim.face_pow,hg.lim.face_pow]
  ring

end
end TruthMines.JacobianIntermediate
