module

public import TruthMines.OddTrace.Transpose
public import TruthMines.OddTrace.Branch
public import Mathlib.RingTheory.Algebraic.Integral

/-!
# Dominance of the two projections

The two abscissas have the same quintic invariant. If one is
transcendental over a field of definition, then so is the other.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Branch

open Polynomial Cover

variable {k L : Type*} [Field k] [Field L] [Algebra k L] [CharZero k]

theorem transcendental_phi : Transcendental k (phi 0 : k[X]) := by
  have h : (phi (0:k)).natDegree ≠ 0 := by
    intro e
    have he := eq_C_of_natDegree_eq_zero e
    have h₁ := congrArg (eval 2) he
    have h₂ := congrArg (eval (-2)) he
    rw [eval_C] at h₁ h₂
    have h' := h₁.trans h₂.symm
    norm_num [phi] at h'
  exact Polynomial.transcendental _ h (mem_nonZeroDivisors_iff_ne_zero.mpr
    (leadingCoeff_ne_zero.mpr (fun he => h (by rw [he,natDegree_zero]))))

theorem transcendental_dickson (x : L) :
    Transcendental k (dickson x) ↔ Transcendental k x := by
  have he : dickson x = aeval x (phi (0:k)) := by
    simp [dickson,phi,map_ofNat]
  rw [he,transcendental_aeval_iff,and_iff_left transcendental_phi]

variable [CharZero L] {g σ τ r : L} {x : Surface g σ} {y : Surface g τ}

theorem common_quintic (hs : σ^2 = 1) (ht : τ^2 = 1) (hr : r^5 = 1)
    (hne : r ≠ r⁻¹) (h : Incident r x y) : dickson x.x = dickson y.x := by
  obtain ⟨a,rfl,rfl⟩ := (incident_iff hs ht hr hne x y).mp h
  change dickson (coord a.z) = dickson (coord (r*a.z))
  rw [dickson_coord a.nz,dickson_coord (mul_ne_zero (fifth_ne hr) a.nz),
    mul_pow,hr,one_mul]

theorem dominant (hs : σ^2 = 1) (ht : τ^2 = 1) (hr : r^5 = 1)
    (hne : r ≠ r⁻¹) (h : Incident r x y) (hx : Transcendental k x.x) :
    Transcendental k y.x := by
  rw [← transcendental_dickson,← common_quintic hs ht hr hne h,transcendental_dickson]
  exact hx

end Branch

end Twist

end

end TruthMines.OddTrace
