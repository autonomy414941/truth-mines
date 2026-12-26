module

public import TruthMines.Results.LefschetzPrimitiveLifting.Intersection
public import TruthMines.Results.LefschetzPrimitiveLifting.Centralizer
public import TruthMines.Results.LefschetzPrimitiveLifting.Witness

/-! The negative one-square witness and exclusion of ambient lifts. -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.LefschetzPrimitiveLifting
noncomputable section

open LinearMap Module Equiv
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] {n : ℕ}
  {R : Subalgebra ℚ (End K (ι → K))}
  {z h e f ε : End K (ι → K)} {D : End K (End K (ι → K))}

omit [Fintype ι] in
theorem base_obstruction (hr : Correspondences n R h e ε D)
    (hhe : ⁅h,e⁆ = (2 : K) • e) (hef : ⁅e,f⁆ = h)
    (hzr : z ∈ R) (hz : z ∈ weakCentralizer (linearHull R) h e)
    {q : ℚ} (hq : 0 < q) (ht : trace K _ (h*z) = (q : K))
    (hu : trace K _ (D z*z) = -(q : K)) :
    ∃ x, middle R h e ε D x ∧ negative n ε D x ∧ x ∉ liftable R e ε D := by
  obtain ⟨s, hs, hss, hsh, hse, hd⟩ := hr.phase_operator hhe
  have hsc := hr.system.le hs
  refine ⟨s*z, hr.middle_iff.mpr ⟨R.mul_mem hs hzr,
    signed_primitive hsc hsh hse hz.1 hz.2.1 hz.2.2⟩, ?_, ?_⟩
  · refine ⟨-q, neg_neg_of_pos hq, ?_⟩
    rw [← hr.square_intersection hd, signedSquare, ← mul_assoc s s z, hss, one_mul, hu, Rat.cast_neg]
  · rw [hr.lifting]
    intro hl
    obtain ⟨y, hy, hy'⟩ := unsigned_lift hsc hse hl
    rw [← mul_assoc, hss, one_mul] at hy'
    have ha := trace_from_bracket _ (hr.system.le hr.grading.mem) hef hy hy'
    rw [ht, Rat.cast_eq_zero] at ha
    exact hq.ne' ha

end
end TruthMines.Results.LefschetzPrimitiveLifting
