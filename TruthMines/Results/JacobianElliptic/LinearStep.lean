module

public import TruthMines.Results.JacobianElliptic.Level

/-!
# A simple zero lowers the weight by one and gives a linear face
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)
open JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {r s u v d j l a e i M N : ℤ} {k m n b : ℕ}
variable {P Q F G E R W T Y : LaurentPolyY K} {z c : K}

theorem unit_step (hp : Sharp 1 s d P)
    (hz : (face 1 s d P).natTrailingDegree=1) :
    Sharp 1 (s-1) (d-1) P ∧ (face 1 (s-1) (d-1) P).natDegree=1 := by
  have hb : Bound 1 (s-1) (d-1) P := by
    rintro ⟨x,n⟩ hx
    have h := hp.lim _ hx
    by_cases hn : n=0
    · have hn' := h.lt_of_ne (by
        intro e
        have := Polynomial.natTrailingDegree_le_of_ne_zero (face_spot (by decide) hx e)
        change _ ≤ n at this
        omega)
      simp only [weight,hn,Nat.cast_zero,mul_zero,add_zero] at hn' ⊢
      omega
    have h₁ : (1:ℤ)≤n := by omega
    unfold weight at h ⊢
    dsimp only at h ⊢
    linarith only [h,h₁]
  obtain ⟨x,hx,he⟩ := first_point hp.top hz
  have h₁ : (face 1 (s-1) (d-1) P).coeff 1≠0 :=
    face_spot (by decide) hx (by simp at he;simp [weight];omega)
  have hn : face 1 (s-1) (d-1) P≠0 := fun e => h₁ (by rw [e,Polynomial.coeff_zero])
  refine ⟨⟨hb,hn⟩,le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero h₁)⟩
  obtain ⟨y,hy,hf⟩ := top_point hn
  have h := hp.lim _ hy
  simp only [weight,one_mul,sub_mul] at hf h
  omega

theorem lower_constant (hp : Sharp 1 s d P)
    (hz : (face 1 s d P).natTrailingDegree=0) (hv : v≤s) : Sharp 1 v d P := by
  constructor
  · intro p hh
    apply le_trans _ (hp.lim _ hh)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hv (Int.natCast_nonneg p.2))
  obtain ⟨x,hx,he⟩ := first_point hp.top hz
  exact Tip.face_ne (show Tip x 0 P from Finsupp.mem_support_iff.mp hx)
    (by decide) (by simpa using he)

end
end TruthMines.JacobianElliptic
