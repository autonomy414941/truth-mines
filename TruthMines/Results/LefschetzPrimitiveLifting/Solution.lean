module

public import TruthMines.Results.LefschetzPrimitiveLifting.Statement
import TruthMines.Results.LefschetzPrimitiveLifting.Obstruction
import TruthMines.Results.LefschetzPrimitiveLifting.Models

/-!
# A signed dichotomy for numerical middle primitives

A trace projection in the weak centralizer gives a rational negative
direction. It has no ambient primitive representative. The same
direction detects an entire negative definite space on each power.
-/

set_option autoImplicit false
namespace TruthMines.Results.LefschetzPrimitiveLifting

public theorem tensorGap : Claim.tensorGap := by
  intro K ι _ _ _ _ _ n R h e f ε D hr hhe hhf hef
  change ⁅h, e⁆ = (2 : K) • e at hhe
  change ⁅h, f⁆ = (-2 : K) • f at hhf
  change ⁅e, f⁆ = h at hef
  by_cases hf : f ∈ R
  · exact .inl ⟨hf, hr.repair_of_lowering hf hhe hhf hef,
      fun _ _ _ _ hc => hc.repair_power hf hhe hhf hef⟩
  obtain ⟨z, hzr, hz, q, hq, ht, hu⟩ :=
    signed_witness hr.system hr.transpose hf hr.grading.semisimple hhe hhf hef
  refine .inr ⟨?_, base_obstruction hr hhe hef hzr hz hq ht hu,
    fun _ _ _ _ hc => power_obstruction hr hhe hef hzr hz hq ht hu hc⟩
  rw [linearHull_span]
  apply excludes_lowering hef hz
  rw [ht, Ne, Rat.cast_eq_zero]
  exact hq.ne'

open Module

/-- A check on the hypotheses, separate from the proof above. Both
answers occur, even requiring compatible algebras in all powers. -/
private theorem check_branches (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    (full : Bool) :
    ∃ (R : Subalgebra ℚ (End K (Bool → K))) (h e f ε : End K (Bool → K))
      (D : End K (End K (Bool → K))),
      Correspondences 1 R h e ε D ∧ h*e - e*h = (2 : K) • e ∧
      h*f - f*h = (-2 : K) • f ∧ e*f - f*e = h ∧
      (∀ m, ∃ N δ Dt, Compatible 1 R h e ε D m N δ Dt) ∧
      (f ∈ R ↔ full = true) ∧ (repair R h e ε D ↔ full = true) := by
  obtain ⟨R,h,e,f,ε,D,hr,he,hf,hef,hm,hc⟩ := Model.realized K full
  refine ⟨R,h,e,f,ε,D,hr,he,hf,hef,hc,hm,?_⟩
  rcases tensorGap 1 R h e f ε D hr he hf hef with ⟨hfr,hp,_⟩ | ⟨hfn,⟨x,hx,_,hn⟩,_⟩
  · exact iff_of_true hp (hm.mp hfr)
  · refine iff_of_false ?_ (fun ht => hfn (Submodule.subset_span (hm.mpr ht)))
    intro hp
    obtain ⟨y, _, _, hy, hy'⟩ := hp x hx
    exact hn (Submodule.mem_sup.mpr ⟨y, LinearMap.mem_ker.mpr hy, x-y, hy', add_sub_cancel _ _⟩)

end TruthMines.Results.LefschetzPrimitiveLifting
