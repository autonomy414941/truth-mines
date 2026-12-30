module

public import TruthMines.Results.JacobianConsecutive.Orders
public import TruthMines.Results.JacobianConsecutive.Threshold


/-!
# Zeros of the leading derivative away from the basic face
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {m b k : ℕ} {r s u v d D I : ℤ} {P Q H : LaurentPolyY K}
variable {B : Polynomial K} {z : K} {a : ℕ → K}

theorem missing_order [IsAlgClosed K] {F G : Polynomial K} (h : F.natDegree < G.natDegree) :
    ∃ z : K, F.rootMultiplicity z < G.rootMultiplicity z := by
  classical
  by_contra! hn
  have hx : G.roots ≤ F.roots :=
    Multiset.le_iff_count.mpr fun z => by simpa only [Polynomial.count_roots] using hn z
  rw [(IsAlgClosed.splits F).natDegree_eq_card_roots,
    (IsAlgClosed.splits G).natDegree_eq_card_roots] at h
  exact h.not_ge (Multiset.card_le_card hx)

private theorem dx (hp : Bound r s d P) :
    Bound r s (d-r) (pderivX P) ∧
    Polynomial.C (r:K)*face r s (d-r) (pderivX P) =
      Polynomial.C (d:K)*face r s d P -
      Polynomial.C (s:K)*(face r s d P).derivative*Polynomial.X := by
  have he : laurentBracket P Y = pderivX P := by
    rw [laurentBracket,pderivY_Y,pderivX_Y,mul_one,mul_zero,sub_zero]
  have ht : d+s-(r+s) = d-r := by ring
  have h₁ := hp.bracket (bound_Y _ _)
  have h₂ := hp.face_bracket (bound_Y _ _)
  rw [ht,he] at h₁ h₂
  rw [face_Y,Polynomial.derivative_X,mul_one] at h₂
  exact ⟨h₁,h₂⟩

variable {w : ℤ} [CharZero K]

/-- With an excessive quotient error the constant determinant drops
out. Its remaining leading terms force a polynomial divisibility. -/
theorem Stage.determinant (h : Stage m b r s d P Q B)
    (hh : limit m r s d < 2*w) (ht : Bound r s w (defect P Q H)) :
    (face r s (m*d) P).derivative ∣
      Polynomial.C ((m*d:ℤ):K)*face r s (m*d) P*face r s w (defect P Q H) := by
  have hm : 0 < (m:ℤ)*d := mul_pos (by have := h.hm;omega) h.hd
  have hw : 0 < m*d-r+w := by
    unfold limit at hh
    have := h.margin
    omega
  let U := pderivX Q-H*pderivX P
  obtain ⟨c,_,hj⟩ := h.pair.unit
  have hx : pderivX P*defect P Q H - pderivY P*U = C c := by
    rw [← hj,defect,laurentBracket]
    unfold U
    ring
  obtain ⟨hb,he⟩ := dx h.hp
  have hu : Bound r s (w+s-r) U := by
    apply limit_mul_cancel (dy_limit h.hp) h.ft h.hr.ne'
    rw [show m*d-s+(w+s-r) = m*d-r+w by ring,show pderivY P*U = pderivX P*defect P Q H - C c by linear_combination -hx]
    exact (hb.mul ht).sub ((bound_C _ _ _).weaken hw.le)
  have h₁ := (bound_C r s c).face_zero hw
  have h₂ := (dy_limit h.hp).face_mul hu
  rw [show m*d-s+(w+s-r) = m*d-r+w by ring,face_dy h.hp] at h₂
  rw [← hx,face_sub,hb.face_mul ht,h₂] at h₁
  refine ⟨Polynomial.C (r:K)*face r s (w+s-r) U +
    Polynomial.C (s:K)*Polynomial.X*face r s w (defect P Q H),?_⟩
  linear_combination Polynomial.C (r:K)*h₁ - face r s w (defect P Q H)*he

/-- A low transverse degree supplies a root that must be followed.
A zero of the derivative away from P cannot supply that root. -/
theorem Stage.missing [IsAlgClosed K] (h : Stage m b r s d P Q B)
    (hh : limit m r s d < 2*w) (ht : Bound r s w (defect P Q H))
    (hn : face r s w (defect P Q H) ≠ 0)
    (hl : (face r s w (defect P Q H)).natDegree+1 < m*b) :
    ∃ z : K, (face r s w (defect P Q H)).rootMultiplicity z + 1 < m*B.rootMultiplicity z := by
  have hd : (face r s w (defect P Q H)).natDegree < (face r s (m*d) P).derivative.natDegree := by
    rw [Polynomial.natDegree_derivative,h.dp]
    omega
  obtain ⟨z,hz⟩ := missing_order hd
  have hm : 0 < (m:ℤ)*d := mul_pos (by have := h.hm;omega) h.hd
  have hc : ((m*d:ℤ):K) ≠ 0 := by exact_mod_cast hm.ne'
  have h₁ := mul_ne_zero (Polynomial.C_ne_zero.mpr hc) (h.fp.ne h.hb)
  have h₂ := mul_ne_zero h₁ hn
  have hp : 0 < (face r s (m*d) P).rootMultiplicity z := by
    obtain ⟨G,hg⟩ := h.determinant hh ht
    have hx := congrArg (fun F : Polynomial K => F.rootMultiplicity z) hg
    have hw := h₂
    rw [hg] at hw
    rw [Polynomial.rootMultiplicity_mul h₂,Polynomial.rootMultiplicity_mul h₁,
      Polynomial.rootMultiplicity_eq_zero (p:=Polynomial.C ((m*d:ℤ):K))
        (by rw [Polynomial.IsRoot.def,Polynomial.eval_C];exact hc),Polynomial.rootMultiplicity_mul hw] at hx
    omega
  refine ⟨z,?_⟩
  rw [← h.fp.mult h.hb,← derivative_order hp]
  exact Nat.add_lt_add_right hz 1

end
end TruthMines.JacobianConsecutive
