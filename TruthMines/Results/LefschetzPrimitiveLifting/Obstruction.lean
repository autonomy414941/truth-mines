module

public import TruthMines.Results.LefschetzPrimitiveLifting.Powers
public import TruthMines.Results.LefschetzPrimitiveLifting.Centralizer

/-!
# The two obstruction statements

A single witness works on the square with no power hypotheses. Extend
it to a space of rational middle classes and measure the dimension after
extension of coefficients modulo all ambient primitive representatives.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.LefschetzPrimitiveLifting
noncomputable section

open LinearMap Module Equiv
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] {m n : ℕ}
  {R : Subalgebra ℚ (End K (ι → K))} {N : Subalgebra ℚ (End K (Power K ι m))}
  {z h e f ε : End K (ι → K)} {D : End K (End K (ι → K))}
  {s δ : End K (Power K ι m)} {Dt : End K (End K (Power K ι m))}

local notation "P" => place K ι

theorem obstruction_mono {U : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [Module ℚ U] [IsScalarTower ℚ K U] (S : Set (End K U)) (L : Submodule K (End K U)) :
    obstructionRank (Submodule.span K S) L ≤
    obstructionRank (Submodule.span K (Submodule.span ℚ S : Set (End K U))) L := by
  apply Submodule.finrank_mono
  apply Submodule.map_mono
  exact Submodule.span_mono Submodule.subset_span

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

theorem power_obstruction (hr : Correspondences n R h e ε D)
    (hhe : ⁅h,e⁆ = (2 : K) • e) (hef : ⁅e,f⁆ = h)
    (hzr : z ∈ R) (hz : z ∈ weakCentralizer (linearHull R) h e)
    {q : ℚ} (hq : 0 < q) (ht : trace K _ (h*z) = (q : K))
    (hu : trace K _ (D z*z) = -(q : K)) (hc : Compatible n R h e ε D m N δ Dt) :
    ∃ W : Submodule ℚ (End K (Power K ι m)),
      (∀ x ∈ W, middle N (total m h) (total m e) δ Dt x) ∧
      (∀ x ∈ W, x ≠ 0 → negative (n*(m+1)) δ Dt x ∧ x ∉ liftable N (total m e) δ Dt) ∧
      let d := Fintype.card ι
      d ^ (2*m) ≤ obstructionRank (Submodule.span K (W : Set _))
        (liftable N (total m e) δ Dt) * (d ^ 2 + m - 1).choose m := by
  obtain ⟨s, hs, hss, hsh, hse, hd⟩ :=
    hc.system.phase_operator (Compatible.total_raise hhe)
  have hsc := hc.system.system.le hs
  have hh := hc.system.system.le (hc.first _ hr.grading.mem)
  let S := Set.range (fun σ : Perm (Fin m) => s * TensorProduct.map z (P σ))
  let W := Submodule.span ℚ S
  let Q := numericalPrimitive (linearHull N) (total m h) (total m e)
  refine ⟨W, ?_, ?_, ?_⟩
  · have hrat : W ≤ N.toSubmodule := by
      apply Submodule.span_le.mpr
      rintro _ ⟨σ, rfl⟩
      exact N.mul_mem hs (hc.tensor_mem hzr σ)
    have hnum : W ≤ Q.restrictScalars ℚ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨σ, rfl⟩
      exact extend_witness (hc.partial_trace hr) hc.first_hull hc.place_mem hsc hsh hse
        hz.1 hz.2.1 hz.2.2 σ
    exact fun _ hx => hc.system.middle_iff.mpr ⟨hrat hx, hnum hx⟩
  · intro x hx hne
    obtain ⟨hl, r, hrn, heq⟩ := negative_span hef hh hc.place_mem hsc hss hse
      (hc.transpose z hzr) hq ht hu hx hne
    rw [hc.system.square_intersection hd] at heq
    rw [hc.system.lifting]
    exact ⟨⟨r, hrn, heq⟩, hl⟩
  · have hne : trace K _ (h*z) ≠ 0 := by rw [ht, Ne, Rat.cast_eq_zero]; exact hq.ne'
    have hk := gram_le_defect hc.place_mem hh hef hsc hss hse hne
    rw [hc.system.lifting]
    exact (gram_bound K ι m).trans (Nat.mul_le_mul_right _ (hk.trans (obstruction_mono S _)))

end
end TruthMines.Results.LefschetzPrimitiveLifting
