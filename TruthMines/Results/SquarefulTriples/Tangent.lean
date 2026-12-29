module

public import TruthMines.Results.SquarefulTriples.ChartDisk

/-!
# Counting the tangent line modulo an odd prime

When AC = B² the binary form collapses to a double line. We count
its zeros including the origin, treating the vertical line separately.
-/

open Finset

@[expose] public noncomputable section

namespace SquarefulTriples

namespace Tangent

variable {p : ℕ} [Fact p.Prime] {A B C : ZMod p}

def quad (A B C : ZMod p) (v : ClassPair p) := A*v.1^2 + 2*B*v.1*v.2 + C*v.2^2

lemma as_square (ha : A ≠ 0) (hd : A*C = B^2) (v : ClassPair p) :
    quad A B C v = 0 ↔ v.1 = (-B/A)*v.2 := by
  have he : A*quad A B C v = (A*v.1+B*v.2)^2 := by
    unfold quad
    linear_combination v.2^2 * hd
  rw [← mul_eq_zero_iff_left ha,he,sq_eq_zero_iff,div_mul_eq_mul_div,eq_div_iff ha,
    neg_mul,← add_eq_zero_iff_eq_neg,mul_comm v.1]

lemma vertical (hc : C ≠ 0) (v : ClassPair p) :
    quad 0 0 C v = 0 ↔ v.2 = 0 := by
  simp [quad,hc]

lemma zeros (hn : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) (hd : A*C = B^2) :
    #{v : ClassPair p | quad A B C v = 0} = p := by
  by_cases ha : A = 0
  · have hb : B = 0 := by simpa [ha] using hd.symm
    subst A B
    have hc : C ≠ 0 := by simpa using hn
    let i : ZMod p → ClassPair p := fun x => (x,0)
    have hs : ({v : ClassPair p | quad 0 0 C v = 0} : Finset _) = univ.image i := by
      ext v
      simp [vertical hc,i,Prod.ext_iff,eq_comm]
    rw [hs,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),card_univ,ZMod.card]
  · let i : ZMod p → ClassPair p := fun y => ((-B/A)*y,y)
    have hs : ({v : ClassPair p | quad A B C v = 0} : Finset _) = univ.image i := by
      ext v
      simp [as_square ha hd,i,Prod.ext_iff,eq_comm]
    rw [hs,card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),card_univ,ZMod.card]

theorem complement (hn : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) (hd : A*C = B^2) :
    (#{v : ClassPair p | quad A B C v ≠ 0} : ℝ) = (1-1/(p:ℝ)) * p^2 := by
  have h := card_filter_add_card_filter_not (s := univ) (fun v => quad A B C v = 0)
  rw [zeros hn hd,card_univ,Fintype.card_prod,ZMod.card] at h
  have hx : (p : ℝ) + #{v : ClassPair p | quad A B C v ≠ 0} = (p : ℝ)*p := by
    exact_mod_cast h
  have hp := (Fact.out : p.Prime).pos
  rw [show (1-1/(p:ℝ))*p^2 = (p:ℝ)*p-p by field_simp]
  linarith

end Tangent

end SquarefulTriples
