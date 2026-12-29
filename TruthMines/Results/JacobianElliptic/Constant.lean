module

public import TruthMines.Results.JacobianElliptic.Total

/-!
# Constant coefficients would force a constant map to the cubic
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}
variable {A B U V : Polynomial K} {c : K}

open MvPolynomial

private theorem coordinate_motion (h : diff P x≠0) :
    ∃ F G : MvPolynomial (Fin 2) K, IsPlanarKellerPair F G ∧ F.totalDegree=1 ∧ diff F x≠0 := by
  obtain ⟨U,V,hu,hv⟩ := expose x
  by_cases h₀ : diff (X (0:Fin 2)) x=0
  · refine ⟨X 1,X 0,⟨-1,by simp [jacobianBracket,pderiv_X]⟩,totalDegree_X _,?_⟩
    intro h₁
    apply h
    have a := diff_eq (X 0) hu hv
    have b := diff_eq (X 1) hu hv
    rw [h₀,mul_zero,zero_add] at a
    rw [h₁,mul_zero,zero_add] at b
    simp [jacobianBracket,pderiv_X] at a b
    have hp := diff_eq P hu hv
    simp only [jacobianBracket,map_sub,map_mul] at hp
    apply mul_left_cancel₀ (inc_ne hu)
    rw [mul_zero]
    linear_combination hp-inc (pderiv 0 P)*a+inc (pderiv 1 P)*b
  exact ⟨X 0,X 1,⟨1,by simp [jacobianBracket,pderiv_X]⟩,totalDegree_X _,h₀⟩

private theorem baseAt_C (P : MvPolynomial (Fin 2) K) (c : K) :
    baseAt P (Polynomial.C c)=inc (C c) := by
  change inc (Polynomial.aeval P (Polynomial.C c))=_
  rw [Polynomial.aeval_C,algebraMap_eq]

private theorem constant_minimal {c d : K}
    (hd : 4*(inc (C c))^3+27*(inc (C d))^2≠0) :
    MinimalPair (Polynomial.C c) (Polynomial.C d) := by
  intro z hc hd'
  have zero {e : K} {i : ℕ} (hi : 0 < i)
      (hh : (Polynomial.X-Polynomial.C z)^i ∣ Polynomial.C e) : e=0 := by
    by_contra he
    have h := Polynomial.natDegree_le_of_dvd hh (Polynomial.C_ne_zero.mpr he)
    rw [Polynomial.natDegree_C,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] at h
    omega
  apply hd
  rw [zero (by decide : 0<4) hc,zero (by decide : 0<6) hd',map_zero,map_zero]
  ring

theorem Model.varying [CharZero K] [IsAlgClosed K]
    (f : Model P (baseAt P A) (baseAt P B) x y t) :
    0<A.natDegree ∨ 0<B.natDegree := by
  by_contra! hh
  obtain ⟨c,rfl⟩ := Polynomial.natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hh.1)
  obtain ⟨d,rfl⟩ := Polynomial.natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hh.2)
  obtain ⟨F,G,h,he,hn⟩ := coordinate_motion (show diff P x≠0 by
    rw [f.dx];exact mul_ne_zero f.tn f.yn)
  rw [baseAt_C,baseAt_C] at f
  have hf : Flow F (baseAt F (Polynomial.C c)) (baseAt F (Polynomial.C d)) x y
      (diff F x/y) := by
    rw [baseAt_C,baseAt_C]
    exact flow (diff_con _ _) (diff_con _ _) f.nonsingular f.cubic (.inl hn)
  have hu := hf.nonlinear h (constant_minimal f.nonsingular) (by
    rw [baseAt_C,baseAt_C];exact f.nonsingular)
  omega

end
end TruthMines.JacobianElliptic
