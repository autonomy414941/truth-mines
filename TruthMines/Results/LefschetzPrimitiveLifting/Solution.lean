module

public import TruthMines.Results.LefschetzPrimitiveLifting.Statement
import TruthMines.Results.LefschetzPrimitiveLifting.Obstruction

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

end TruthMines.Results.LefschetzPrimitiveLifting
