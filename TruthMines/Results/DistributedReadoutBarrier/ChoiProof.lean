module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.DecoderErasure

/-! Spectral collapse for filtered terminal Choi projectors. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Core.OperatorTheory.ManyBody.Detectability.Internal.WindowKernels

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] {m k : ℕ} {ε : ℝ} {D : ChoiTest α}


public theorem choi_verified : Claim.choi_barrier := by
  intro α inst dec m D p ε he hD hp ht hx
  let C := fun i => (D i).contact
  have hc (i) (v) : (1-ε) * vectorNormSq v ≤ energy (C i).prop v + energy (C i).output v :=
    contact_from_kernel (D := C i) he (row_herm _) (row_idem _)
      (choi_coverage (hD i).1 (hD i).2) v
  have hEq : choiHamiltonian D p = paired C p := by
    unfold choiHamiltonian paired
    apply sum_congr rfl
    intro i _
    have heq : (D i).output = (C i).output := by
      ext a b
      by_cases h : a = b
      · subst a
        simp only [C, ChoiTest.output, Contact.output, ChoiTest.contact, Matrix.diagonal_apply_eq]
        have same (r : Prop) (a b : Decidable r) :
            @ite ℂ r a 0 1 = @ite ℂ r b 0 1 := by rw [Subsingleton.elim a b]
        exact same _ _ _
      · simp [ChoiTest.output,Contact.output,h]
    rw [heq]
    rfl
  rw [hEq]
  refine ⟨?_,paired_from_bound ε C p hc hp ht,
    paired_upper C p (fun _ => ⟨row_herm _,row_idem _⟩) hp ht hx⟩
  intro i
  obtain ⟨hh,hi⟩ := raw_projection (hD i).1.1
  exact ⟨hh,hi,sandwich (hD i).1.1,row_herm _,row_idem _⟩

end
end TruthMines.Results.DistributedReadoutBarrier
