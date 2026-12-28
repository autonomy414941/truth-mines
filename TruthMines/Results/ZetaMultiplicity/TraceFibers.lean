module

public import TruthMines.Results.ZetaMultiplicity.Affine
import all TruthMines.Results.ZetaMultiplicity.SplitTorus
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Summing over the trace fibers of SL₂

With the upper right entry nonzero, the first diagonal entry and the
trace determine the matrix. The remaining matrices lie in the lower
Borel and have the same traces as the split torus.
-/

@[expose] public noncomputable section

open Finset Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type} [Field F]

private def traceParam : (Fˣ × F × F) ⊕ (Fˣ × F) → SL(2,F)
  | .inl (b,a,t) =>
    ⟨!![a,(b:F); (a*(t-a)-1)/(b:F),t-a],by
      rw [det_fin_two_of,mul_div_cancel₀ _ b.ne_zero]
      ring⟩
  | .inr (a,c) => ⟨!![(a:F),0; c,(a⁻¹:Fˣ)],by simp⟩

private theorem traceParam_bijective : Function.Bijective (traceParam (F := F)) := by
  constructor
  · rintro (⟨b,a,t⟩|⟨a,c⟩) (⟨b',a',t'⟩|⟨a',c'⟩) he <;>
      have h := congrArg (fun g : SL(2,F) => g 0 1) he
    · have hb : b = b' := Units.ext h
      have ha : a = a' := congrArg (fun g : SL(2,F) => g 0 0) he
      have ht : t-a = t'-a' := congrArg (fun g : SL(2,F) => g 1 1) he
      rw [ha] at ht
      rw [hb,ha,sub_left_inj.mp ht]
    · exact (b.ne_zero h).elim
    · exact (b'.ne_zero h.symm).elim
    · have ha : a = a' := Units.ext (congrArg (fun g : SL(2,F) => g 0 0) he)
      have hc : c = c' := congrArg (fun g : SL(2,F) => g 1 0) he
      rw [ha,hc]
  · intro g
    have h := g.property
    rw [det_fin_two] at h
    by_cases hz : g 0 1 = 0
    · rw [hz,zero_mul,sub_zero] at h
      have hn := left_ne_zero_of_mul_eq_one h
      refine ⟨.inr (Units.mk0 _ hn,g 1 0),Subtype.ext ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [traceParam,hz]
      exact inv_eq_of_mul_eq_one_right h
    · refine ⟨.inl (Units.mk0 _ hz,g 0 0,g 0 0 + g 1 1),Subtype.ext ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [traceParam]
      rw [div_eq_iff hz]
      linear_combination h

variable [Fintype F]

theorem trace_sum (f : F → ℝ) :
    ∑ g : SL(2,F), f g.val.trace =
      Fintype.card F * ((Fintype.card F:ℝ)-1) * (∑ t : F, f t) +
        Fintype.card F * ∑ g : torus F, f g.val.val.trace := by
  rw [← Equiv.sum_comp (Equiv.ofBijective _ traceParam_bijective),
    Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← Equiv.sum_comp torusEquiv]
  simp only [Fintype.sum_prod_type,Equiv.ofBijective_apply,traceParam,torusEquiv,upper,
    trace_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    add_sub_cancel]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos,Nat.cast_one]
  ring

end TruthMines.ZetaMultiplicity.Odd
