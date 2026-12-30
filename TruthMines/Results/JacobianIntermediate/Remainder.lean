module

public import TruthMines.Results.JacobianIntermediate.Seeing
public import TruthMines.Results.JacobianConsecutive.Across

/-!
# A remainder forced to descend through a root
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive JacobianDoubleGap

noncomputable section

variable {K : Type*} [Field K]

variable {r s u v d j l a e i M N : ℤ} {k m n b : ℕ}
variable {P Q F G E R W T Y : LaurentPolyY K} {z c : K}

theorem Step.budget (w : Step u v i k P r s) (hu : 0<u)
    (hg : Bound u v (u*a) G) : Bound r s (r*a) G := by
  intro p hp
  have hs := mul_le_mul_of_nonneg_right w.slope.le (Int.natCast_nonneg p.2)
  have hx := mul_le_mul_of_nonneg_right (hg _ hp) w.pos.le
  unfold weight at hx ⊢
  apply le_of_mul_le_mul_left _ hu
  linarith only [hs,hx]

theorem Step.cross (w : Step u v i k P r s) (hu : 0<u) (a : ℤ) :
    Crossing u v r s (2*(u*i+v*k+u*a)) (2*(r*i+s*k+r*a)) k := by
  have hs : u*s<r*v := by rw [mul_comm r];exact w.slope
  exact ⟨hu,w.pos,hs,by linarith only [hs],by linarith only⟩

variable [CharZero K] [IsAlgClosed K]

/-- If the bound fails, the leading face of the remainder is missing
a multiplicity at some root of the fiber. The translation makes this
deficit a witness at the next vertex. -/
theorem follow_remainder (hr : 0<r) (hp : Sharp r s d P)
    (hn : (face r s d P).natDegree=k)
    (hl : Short r s (2*(d+r*a)) k R) (hx : ¬ Bound r s (d+r*a) R) :
    ∃ (z : K) (b : ℕ) (i : ℤ) (t : Turn r s 1 (r+s-1) z),
      (∀ M, s≤r*M → Lift t.f M (r+r*M-1) r) ∧
      (face r s d P).rootMultiplicity z=b ∧ 0<b ∧
      1*i+(r+s-1)*b=d ∧ Bottom 1 (r+s-1) i b (t.f P) ∧
      Witness 1 (r+s-1) (2*(d+r*a)) b (t.f R) ∧ ¬ Bound 1 (r+s-1) (d+r*a) (t.f R) := by
  unfold Bound at hx
  push Not at hx
  obtain ⟨p,hp',hh⟩ := hx
  let w := vWeight r s R
  have hw : d+r*a<w := hh.trans_le (weight_le_vWeight hp')
  have hf := sharp_exact hr.ne' s (show R≠0 by intro e;simp [e] at hp')
  have hn' : (face r s w R).natDegree < (face r s d P).natDegree := by
    rw [hn]
    exact Int.ofNat_lt.mp (hl (by omega) hf.lim hf.top)
  obtain ⟨z,hz⟩ := missing_order hn'
  let t := Turn.translated hr s z
  obtain ⟨l,he,ht⟩ := turn_bottom t hp rfl
  have hq := t.leading hf.lim
  have hy : face 1 (r+s-1) w (t.f R)≠0 := by
    rw [hq,ne_eq,Polynomial.comp_X_add_C_eq_zero_iff]
    exact hf.top
  obtain ⟨x,h₁,h₂⟩ := first_point hy
    (show _=(face r s w R).rootMultiplicity z by
      rw [hq,Polynomial.rootMultiplicity_eq_natTrailingDegree])
  have h₃ : weight 1 (r+s-1) (x,(face r s w R).rootMultiplicity z)=w := h₂
  refine ⟨z,_,l,t,fun _ h => turn_lift hr h z,rfl,by omega,he,ht,?_,?_⟩
  · intro q hq' _
    exact ⟨_,h₁,(t.push hf.lim _ hq').trans_eq h₃.symm,Int.ofNat_lt.mpr hz⟩
  exact fun h => hw.not_ge (h₃ ▸ (show weight 1 (r+s-1)
    (x,(face r s w R).rootMultiplicity z) ≤ d+r*a from h _ h₁))

end
end TruthMines.JacobianIntermediate
