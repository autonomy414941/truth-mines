module

public import TruthMines.Results.LefschetzPrimitiveLifting.Statement
import TruthMines.Results.LefschetzPrimitiveLifting.Signed
import TruthMines.Results.LefschetzPrimitiveLifting.Centralizer

/-!
# A signed dichotomy for numerical primitives

A trace projection in the weak centralizer produces a rational negative
direction. Extending it by permutations simultaneously gives a negative
definite space and a family of independent tests modulo ambient lifts.
-/

set_option autoImplicit false
namespace TruthMines.Results.LefschetzPrimitiveLifting

public theorem tensorGap : Claim.tensorGap := by
  intro K ι _ _ _ _ _ A R h e f D hr hd hss hhe hhf hef m C hfirst haux hp ht Dt hdt s hs hsq hsh hse
  change ⁅h, e⁆ = (2 : K) • e at hhe
  change ⁅h, f⁆ = (-2 : K) • f at hhf
  change ⁅e, f⁆ = h at hef
  have hh := hr.le hr.2.2.1
  have he := hr.le hr.2.2.2.1
  by_cases hf : f ∈ R
  · have hfm := hr.le hf
    have hmem : ∀ a ∈ A, total m a ∈ C :=
      fun a ha => C.add_mem (hfirst a ha) (haux a ha)
    have hr : ⁅total m h, total m e⁆ = (2 : K) • total m e := by
      rw [total_bracket, hhe, total_smul]
    have hl : ⁅total m h, total m f⁆ = (-2 : K) • total m f := by
      rw [total_bracket, hhf, total_smul]
    have hb : ⁅total m e, total m f⁆ = total m h := by rw [total_bracket, hef]
    exact .inl ⟨hf, zero_defect (hmem h hh) (hmem e he) (hmem f hfm) hr hl hb hs hsq hsh hse⟩
  · obtain ⟨z, hzr, hz, q, hq, htest, hneg⟩ := signed_witness hr hd hf hss hhe hhf hef
    have hne : LinearMap.trace K _ (h*z) ≠ 0 := by
      rw [htest, Ne, Rat.cast_eq_zero]
      exact hq.ne'
    have hfa := excludes_lowering hef hz hne
    refine .inr ⟨hfa, z, hzr, ?_, ?_, ?_⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨σ, rfl⟩
      exact extend_witness ht hfirst hp hs hsh hse hz.1 hz.2.1 hz.2.2 σ
    · have hk := gram_le_defect hp (hfirst h hh) hef hs hsq hse hne
      exact (gram_bound K ι m).trans (Nat.mul_le_mul_right _ hk)
    · exact fun _ hx hne => negative_span hef (hfirst h hh) hp hs hsq hse (hdt z hzr)
        hq htest hneg hx hne

end TruthMines.Results.LefschetzPrimitiveLifting
