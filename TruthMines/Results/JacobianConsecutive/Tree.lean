module

public import TruthMines.Results.JacobianConsecutive.Across
public import TruthMines.Results.JacobianConsecutive.Fit


/-!
# A bound valid at the root for every fiber and every power
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {m b k : ℕ} {r s u v d D I : ℤ} {P Q H : LaurentPolyY K}
variable {B : Polynomial K} {z : K} {a : ℕ → K}
variable [CharZero K] [IsAlgClosed K]

/-- Termination is lexicographic on the basic height and incoming
basic weight. Only the strict case needs a recursive call. -/
theorem Branch.all {b : ℕ} {u v D I : ℤ} {P Q H : LaurentPolyY K}
    (h : Branch m b u v D I P Q) (ho : Fitted m u v D a P Q)
    (hl : Low m b u v D (defect P Q H)) : OnBranch m b u v D a P Q H := by
  obtain ⟨r,s,hs,w⟩ := h.turn.next h.pos
  rcases le_or_gt (r*I+s*b) 0 with hd|hd
  · exact h.finite w rfl hd hl
  rcases w.limit.1.eq_or_lt with ht|ht
  · exact h.pole w hs rfl hd ht.symm ho hl
  obtain ⟨B,g,hz⟩ := h.strict w rfl hd ht
  have hf := h.keep_fit rfl g ho
  have down : Children m r s (r*I+s*b) B a P Q H := by
    intro k z x y J t hk f hh
    exact f.all (t.fit hf) hh
  have hx := h.derivative_cross w.hr hs rfl
  have ht' := g.tight down (hx.short hl.witness)
  exact h.combine w.hr hs rfl (hx.back hl.witness ht') (g.powers down ht')
termination_by (b,D.toNat)
decreasing_by exact h.smaller g hs rfl hz hk

/-- The single choice of a is made before taking any root. -/
theorem Stage.uniform (h : Stage m b r s d P Q B) (hh : d < (r+s)*b)
    (hl : Short r s (limit m r s d) ((m:ℤ)*b-1) (defect P Q H)) :
    ∃ a : ℕ → K, FacePowers m b r s d a P Q H := by
  obtain ⟨a,ha⟩ := h.fit hh
  have down : Children m r s d B a P Q H := by
    intro k z u v I t hk f h₀
    exact f.all (t.fit ha) h₀
  exact ⟨a,h.powers down (h.tight down hl)⟩

end
end TruthMines.JacobianConsecutive
