module

public import TruthMines.Results.LefschetzPrimitiveLifting.Statement
import TruthMines.Results.LefschetzPrimitiveLifting.Witness

/-!
# The primitive lifting dichotomy

Numerical trace duality produces a single obstruction. Partial trace
extends it to each auxiliary permutation. Testing all of them gives the
trace Gram matrix, whose rank is exponentially large.
-/

set_option autoImplicit false
namespace TruthMines.Results.LefschetzPrimitiveLifting

public theorem tensorGap : Claim.tensorGap := by
  intro K ι _ _ _ _ A h e f hh he hss hhe hhf hef m C hfirst haux hp ht s hs hsq hsh hse
  change ⁅h, e⁆ = (2 : K) • e at hhe
  change ⁅h, f⁆ = (-2 : K) • f at hhf
  change ⁅e, f⁆ = h at hef
  by_cases hf : f ∈ A
  · have hmem : ∀ a ∈ A, total m a ∈ C :=
      fun a ha => C.add_mem (hfirst a ha) (haux a ha)
    have hr : ⁅total m h, total m e⁆ = (2 : K) • total m e := by
      rw [total_bracket, hhe, total_smul]
    have hl : ⁅total m h, total m f⁆ = (-2 : K) • total m f := by
      rw [total_bracket, hhf, total_smul]
    have hb : ⁅total m e, total m f⁆ = total m h := by rw [total_bracket, hef]
    exact .inl ⟨hf, zero_defect (hmem h hh) (hmem e he) (hmem f hf) hr hl hb hs hsq hsh hse⟩
  · obtain ⟨z, hz, hz0, hz1, hne⟩ := trace_witness hh he hf hss hhe hhf hef
    have hr := gram_le_defect ht hfirst hp hh hef hs hsq hsh hse hz hz0 hz1 hne
    exact .inr ⟨hf, (gram_bound K ι m).trans (Nat.mul_le_mul_right _ hr)⟩

end TruthMines.Results.LefschetzPrimitiveLifting
