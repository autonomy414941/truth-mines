module

public import TruthMines.Results.JacobianDegreeColumn.Ordinary


/-!
# Reducing positive weights to a vertex on the axis
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDegreeColumn

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11

noncomputable section

variable {K : Type*} [Field K]

variable {r s d : ℤ} {m n : ℕ} {P Q : LaurentPolyY K} {B : Polynomial K}
variable {b g : ℕ}

/-- The remaining ordinary configurations have their common endpoint on the axis. -/
structure Axis (g : ℕ) (r s : ℤ) (b m n : ℕ) (P Q : LaurentPolyY K) : Prop where
  poly : Ordinary m n P Q
  vertex : Vertex r s 0 b m n P Q
  height : 0 < b
  small : b ≤ g
  avoid : ¬ Start K g m n

variable [CharZero K] [IsAlgClosed K]

/-- For an integral positive direction either the upper end after swapping
variables or the lower end after translation lies strictly above the diagonal.
The preceding descent then forces the first coordinate to vanish. -/
theorem Ordinary.positive_axis (h : Ordinary m n P Q) (f : Chart 1 s d m n P Q B)
    (avoid : ¬ Start K g m n) (hs : 0 < s) (hd : d ≤ g) (hc : B.natDegree = 0 → s = 1) :
    ∃ k : ℕ, ∃ U V : LaurentPolyY K, s*k = d ∧ Axis g 1 s k m n U V := by
  have h₁ : 1 ≤ s := by omega
  rcases le_or_gt d ((1+s)*B.natDegree) with hl|hl
  · obtain ⟨T,c,ht,-⟩ := f.aux
    obtain ⟨z,hz⟩ := ht.high hl
    let k := B.rootMultiplicity z
    let I := d-s*k
    have hw : 1*I+s*k = d := by unfold I; ring
    have v := f.translate (z := z) hw rfl
    have poly := h.translate hs.le z
    have hlt : I < (k : ℤ) := by unfold I k; linarith
    have hu : I+k ≤ g := by
      unfold I
      linarith [mul_le_mul_of_nonneg_right h₁ (show (0 : ℤ) ≤ k by omega)]
    have he := poly.forces_axis avoid v hs hlt hu
    rw [he] at v hw
    exact ⟨k,_,_,by simpa using hw,poly,v,by omega,by omega,avoid⟩
  obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le
    (show 0 ≤ d-s*B.natDegree by linarith [show 0 ≤ (B.natDegree : ℤ) by omega])
  have hw : (k : ℤ)+s*B.natDegree = d := by linarith
  have v := h.upper f hs hw
  have ht : (B.natDegree : ℤ) < k := by linarith
  have hu : (B.natDegree : ℤ)+k ≤ g := by
    linarith [mul_le_mul_of_nonneg_right h₁ (show (0 : ℤ) ≤ B.natDegree by omega)]
  have he := h.flip_pair.forces_axis avoid v (by decide) ht hu
  have hh : B.natDegree = 0 := by omega
  have hs₀ := hc hh
  subst s
  rw [he] at v hw
  exact ⟨k,_,_,by omega,h.flip_pair,v,by omega,by omega,avoid⟩

end
end TruthMines.JacobianDegreeColumn
