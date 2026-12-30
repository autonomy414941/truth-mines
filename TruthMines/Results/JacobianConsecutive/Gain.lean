module

public import TruthMines.Results.JacobianConsecutive.Transport
public import TruthMines.Results.JacobianConsecutive.Window


/-!
# Gaining one more layer in the incoming direction
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {m : ℕ} {r s u v d D L k : ℤ} {P Q Z : LaurentPolyY K} {a : ℕ → K}
variable {c : K}

/-- Control by the incoming line above the indicated terminal level. -/
def Above (r s u v w o : ℤ) (F : LaurentPolyY K) : Prop :=
  ∀ p ∈ F.coeff.support, w < weight r s p → weight u v p ≤ o

private theorem gain_face (m : ℕ) (a : ℕ → K) {G F : LaurentPolyY K}
    (hs : Bound r s ((m+1)*d-k-1) (work m a P Q Z)) (hk : 0 < k)
    (hp : Bound r s (m*d) P) (hc : laurentBracket P Q = C c)
    (ht : r+s = (2*m+1)*d) (he : err m a P Z = G+F) :
    face r s (-k) (F * laurentBracket (err m a P Z) Z + G * laurentBracket F Z) =
      -face r s (-k) (G * laurentBracket G Z) := by
  have hj := work_bracket m a P Q Z
  rw [hc,he,laurentBracket_add_left] at hj
  have h : F * laurentBracket (err m a P Z) Z + G * laurentBracket F Z =
      C c - laurentBracket P (work m a P Q Z) - G*laurentBracket G Z := by
    rw [he,laurentBracket_add_left]
    linear_combination -hj
  rw [h,face_sub,face_sub,(hp.bracket hs).face_zero (by linarith),
    show face r s (-k) (C c) = 0 by
      unfold face
      have hh : IsWeightedHomog r s 0 (C c) := by
        simpa only [weight,C_eq_monom,Nat.cast_zero,mul_zero,add_zero] using
          isWeightedHomog_monom r s 0 0 c
      have ht' : homogPart r s (-k) (C c) = 0 := by
        apply ext_coeff
        intro i j
        rw [coeff_homogPart,coeff_zero]
        split_ifs with ha
        · by_contra hn
          exact (by have := hh _ (Finsupp.mem_support_iff.mpr hn); omega : False)
        rfl
      rw [ht',map_zero],
    sub_zero,zero_sub]

theorem Window.gain [CharZero K] (h : Window m r s u v d D L) (hk : 0 < k)
    (ht : k < (m+1)*d) (hp : Bound r s (m*d) P)
    (hz : Bound r s d Z) (hz' : Bound u v D Z)
    (ha : Band r s u v (m*d) L k (m-2) (err m a P Z))
    (hs : Bound r s ((m+1)*d-k-1) (work m a P Q Z))
    (hc : laurentBracket P Q = C c)
    {b t : K} (hb : b ≠ 0) (hn : t ≠ 0)
    (fz : face r s d Z = Polynomial.C b * Polynomial.X)
    (fa : face r s (m*d) (err m a P Z) = Polynomial.C t) :
    Above r s u v (m*d-(k+1)) L (err m a P Z) := by
  obtain ⟨G,F,he,hg,hg',hf⟩ := ha.split
  rintro ⟨i,j⟩ hi hh
  by_contra! ho
  rcases ha.cut _ hi (by omega) with ha' | ⟨hw,hj⟩
  · exact ho.not_ge ha'
  change u*i+v*j > L at ho
  change r*i+s*j = m*d-k at hw
  change (j:ℤ) ≤ m-2 at hj
  have hF : F.coeff (i,j) ≠ 0 := by
    rw [Finsupp.mem_support_iff,he,coeff_add,coeff_absent hg' ho,zero_add] at hi
    exact hi
  have fg : face r s (m*d) G = Polynomial.C t :=
    (face_add_of_lower he hf (by omega : m*d-k < m*d)).symm.trans fa
  have hlt : d*j < 2*(m*d)-k := by
    have hdj := mul_le_mul_of_nonneg_left hj h.hd.le
    linarith [h.hd]
  have hne := transport_nonzero ha.bound hg hf hz fa fg fz
    (by linarith [h.terminal]) hn hb hw h.hr.ne' hlt hF
  rw [gain_face m a hs hk hp hc h.terminal he,Polynomial.coeff_neg,neg_ne_zero] at hne
  obtain ⟨l,hl,hw'⟩ := point_of_face_coeff hne
  have hl' : u*l+v*j ≤ L+(L+D-(u+v)) := (hg'.mul (hg'.bracket hz')) _ hl
  have heq : r*(u*l+v*j) = r*(u*i+v*j-L) := by
    linear_combination u*hw' - u*hw + h.scale
  have := mul_left_cancel₀ h.hr.ne' heq
  linarith [h.incoming]

end
end TruthMines.JacobianConsecutive
