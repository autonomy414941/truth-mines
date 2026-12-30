module

public import TruthMines.Results.JacobianIntermediate.Higher

/-!
# Integral weight ratios can occur only after the Jacobian contact
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)

noncomputable section

variable {K : Type*} [Field K]

variable {r s u v d j l a e i M N : ℤ} {k m n b : ℕ}
variable {P Q F G E R W T Y : LaurentPolyY K} {z c : K}

private theorem unequal_heights (hr : 0<r) (hs : s≤r*i)
    (hf : Sharp r s d F) (hg : Sharp r s d G)
    (hh : vWeight 1 i F ≠ vWeight 1 i G) :
    ∃ x y w : ℤ, 0<x ∧ x*s≤r*y ∧ Sharp x y w F ∧ Sharp x y w G ∧
      (face x y w F).natDegree ≠ (face x y w G).natDegree := by
  have h : s<r*i := by
    apply hs.lt_of_ne
    intro he
    rw [he] at hf hg
    have hf' := scale_sharp hr (sharp_exact (by decide : (1:ℤ)≠0) i hf.ne)
    have hg' := scale_sharp hr (sharp_exact (by decide : (1:ℤ)≠0) i hg.ne)
    apply hh
    apply mul_left_cancel₀ hr.ne'
    rw [← wt_sharp hf',← wt_sharp hg',wt_sharp hf,wt_sharp hg]
  have hx := (wt_sharp hf).trans (wt_sharp hg).symm
  rcases lt_or_gt_of_ne hh with he|he
  · obtain ⟨x,y,w,hx,hy,_,ha,hb,hd⟩ := approach_down hr h hf.ne hg.ne he hx.ge
    exact ⟨x,y,w,hx,hy,ha,hb,hd.ne⟩
  obtain ⟨x,y,w,hx,hy,_,ha,hb,hd⟩ := approach_down hr h hg.ne hf.ne he hx.le
  exact ⟨x,y,w,hx,hy,hb,ha,hd.ne'⟩

/-- At the first equality of Q and a positive power of P when coming
down from the upper weight, the top transverse degrees differ. The
bracket identity forces degrees one and zero there and hence below. -/
theorem late [CharZero K] (hr : 0<r) (hs : s≤r*i) (hj : Pair 2 3 P Q)
    (hp : Sharp r s d P) (hq : Sharp r s (n*d) Q) (hd : 0<d) (hn : 0<n)
    (hk : 0<(face r s d P).natDegree) (hh : vWeight 1 i (P^n) ≠ vWeight 1 i Q) :
    (face r s d P).natDegree=1 ∧ (face r s (n*d) Q).natDegree=0 := by
  obtain ⟨x,y,w,hx,hy,ha,hb,ht⟩ := unequal_heights hr hs (hp.pow n) hq hh
  let b := vWeight x y P
  have hp' := sharp_exact hx.ne' y hp.ne
  have hp₀ : 0<b := higher_pos hr hx hy hp hd
  have hw : w=↑n*b := (wt_sharp ha).symm.trans (wt_sharp (hp'.pow n))
  have hk' := degree_monotone hr hx hy hp hp'
  have hw' : 0<w := by rw [hw];exact mul_pos (by exact_mod_cast hn) hp₀
  rcases top_ratio hj hp' hb (hk.trans_le hk') hw' with he|⟨h₁,h₂⟩
  · rw [hw] at he ht
    rw [hp'.lim.face_pow,Polynomial.natDegree_pow] at ht
    apply False.elim
    apply ht
    apply Int.ofNat_inj.mp
    rw [Nat.cast_mul]
    apply mul_left_cancel₀ hp₀.ne'
    change b * _ = _ at he
    linear_combination -he
  have hq' := degree_monotone hr hx hy hq hb
  omega

end
end TruthMines.JacobianIntermediate
