module

public import TruthMines.Results.JacobianElliptic.Transverse

/-!
# A bracket derivation preserves regularity on the affine plane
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

theorem regular_term (he : Prime E) (P F : MvPolynomial (Fin 2) K) :
    AtMost (liftWeight (along he)) 0 (diff P (inc F)) := by
  rw [diff_inc]
  intro hn
  rw [lift_inc _ ((map_ne_zero_iff _ inc_inj).mp hn)]
  exact along_nonpos he _

theorem reduced_sign (he : Prime E) (hf : F≠0) (hg : G≠0) (hr : IsRelPrime F G)
    (e : x=inc F/inc G) (hs : (liftWeight (along he)).val x≤0) :
    (liftWeight (along he)).val (inc G)=0 ∧
      (liftWeight (along he)).val x=(liftWeight (along he)).val (inc F) := by
  rw [e,value_div _ (inc_ne hf) (inc_ne hg),lift_inc _ hf,lift_inc _ hg] at hs ⊢
  have hu : ¬E ∣ G := by
    intro hd
    have h := along_negative he hg hd
    have h' := (along_zero he hf).mpr (fun he' => he.not_isUnit (hr he' hd))
    omega
  rw [(along_zero he hg).mpr hu,sub_zero]
  exact ⟨rfl,rfl⟩

theorem diff_regular (he : Prime E) (P : MvPolynomial (Fin 2) K)
    (hx : x≠0) (hs : (liftWeight (along he)).val x≤0) :
    AtMost (liftWeight (along he)) 0 (diff P x) := by
  let W := liftWeight (along he)
  obtain ⟨F,G,hf,hg,hr,e⟩ := fraction hx
  have hG := (reduced_sign he hf hg hr e hs).1
  have hh := (regular_term he P F).sub
    (((AtMost.self W x).mul (regular_term he P G)).weaken (by simpa only [add_zero] using hs))
  have eu : diff P (inc F)-x*diff P (inc G)=inc G*diff P x := by
    rw [e,diff_div P _ (inc_ne hg)]
  rw [eu] at hh
  intro h
  have h₁ := hh (mul_ne_zero (inc_ne hg) h)
  rwa [W.mul (inc_ne hg) h,hG,zero_add] at h₁

theorem order_diff [CharZero K] (he : Prime E) (ht : ¬E ∣ jacobianBracket P E)
    (hx : x≠0) (hs : (liftWeight (along he)).val x<0) :
    diff P x≠0 ∧ (liftWeight (along he)).val (diff P x) =
      (liftWeight (along he)).val x+1 := by
  let W := liftWeight (along he)
  obtain ⟨F,G,hf,hg,hr,e⟩ := fraction hx
  obtain ⟨hG,hF⟩ := reduced_sign he hf hg hr e hs.le
  have hd : E ∣ F := by
    by_contra h
    rw [hF,lift_inc _ hf,(along_zero he hf).mpr h] at hs
    omega
  obtain ⟨hn,heq⟩ := transverse_order he ht hf hd
  have hh := (AtMost.self W x).mul (regular_term he P G)
  have hw : W.val x+0<W.val (diff P (inc F)) := by
    rw [heq,hF]
    omega
  obtain ⟨h₁,h₂⟩ := strict_sub hn hh hw
  have eu : diff P (inc F)-x*diff P (inc G)=inc G*diff P x := by
    rw [e,diff_div P _ (inc_ne hg)]
  rw [eu] at h₁ h₂
  rw [W.mul (inc_ne hg) (right_ne_zero_of_mul h₁),hG,zero_add,heq,← hF] at h₂
  exact ⟨right_ne_zero_of_mul h₁,h₂⟩

end
end TruthMines.JacobianElliptic
