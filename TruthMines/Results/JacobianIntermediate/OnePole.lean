module

public import TruthMines.Results.JacobianIntermediate.Derived

/-!
# The obstruction for a single pole of order at least two
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive JacobianDoubleGap

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {B : Polynomial K} {z c : K} {A : ℕ → Polynomial K}

variable [CharZero K] [IsAlgClosed K]

/-- With no negative terms F need not be vertical. After cancellation
the derivative is vertical. Raising it to the map degree eliminates
the initial polynomial of F from the comparison. -/
theorem one_pole (h : IsPlanarKellerPair P Q) (hf : F≠0) (hg : G≠0)
    (vg : Vertical P G) (hb : B≠0) (hn : 0<n) (ht : A (n+1)≠0)
    (he : Polynomial.aeval P B * Q * F^0 * G^(n+1) = form P A (0+(n+1)) F G) :
    False := by
  obtain ⟨L⟩ := has_lens h
  obtain ⟨c,hc⟩ := id h
  let S := form P (derived A) n F G
  let V := Polynomial.aeval P B * G^(n+1)
  let T := Polynomial.aeval P (A (n+1))
  have hs : S ∣ MvPolynomial.C (c:K) * Polynomial.aeval P B * G^(n+1+1) := by
    rw [derived_identity hc hf he]
    exact dvd_mul_left _ _
  have vb := vertical_base P hb
  have vs : Vertical P S := (((vertical_C P c.ne_zero).mul vb).mul (vg.pow _)).of_dvd hs
  have ns : S≠0 := ne_zero_of_dvd_ne_zero (mul_ne_zero
    (mul_ne_zero (MvPolynomial.C_ne_zero.mpr c.ne_zero) (L.base_ne hb)) (pow_ne_zero _ hg)) hs
  have nv : V≠0 := mul_ne_zero (L.base_ne hb) (pow_ne_zero _ hg)
  have nt : T≠0 := L.base_ne ht
  have hV : form P A (n+1) F G=Q*V := by
    rw [Nat.zero_add] at he
    rw [← he];unfold V;ring
  apply vertical_obstruction h (pow_ne_zero (n+1) ns) (mul_ne_zero nt (pow_ne_zero n nv))
    (vs.pow _) ((vertical_base P ht).mul ((vb.mul (vg.pow _)).pow _))
  intro X
  have hl := (X.alternatives hf hg hb he).resolve_right (fun hx => (Nat.lt_irrefl 0) hx.1)
  obtain ⟨hw,h₁⟩ := X.derived_face hf hg hl ht ns
  rw [hV,X.wt_mul X.q_ne nv,X.q_wt] at hw
  rw [hV,X.init_mul X.q_ne nv] at h₁
  obtain ⟨b,hb',hq⟩ := X.q_initial
  have hc' : (↑(n+1:ℕ):K)≠0 := by exact_mod_cast Nat.succ_ne_zero n
  refine ⟨?_,(↑(n+1:ℕ):K)^(n+1)*b^n,mul_ne_zero (pow_ne_zero _ hc') (pow_ne_zero _ hb'),?_⟩
  · rw [X.wt_mul nt (pow_ne_zero n nv),X.wt_pow nv,show X.wt T=0 from X.base_wt ht,zero_add]
    unfold S
    rw [hw,mul_add]
    exact lt_add_of_pos_left _ (mul_pos (by exact_mod_cast hn) X.pole)
  rw [X.init_mul nt (pow_ne_zero n nv),X.init_pow nv]
  unfold S T
  rw [h₁,hq,mul_pow,map_mul,map_pow Polynomial.C b n]
  ring

end
end TruthMines.JacobianIntermediate
