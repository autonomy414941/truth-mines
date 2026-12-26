module

public import Mathlib.Data.Matrix.Block
public import Mathlib.RingTheory.Ideal.Span

/-! A folded Koszul complex. The two diagonal blocks have opposite signs.
We only need its square, a distinguished cycle, and explicit homotopies. -/

@[expose] public section

namespace TruthMines.Results.SharpBias
open Matrix
variable {R : Type*} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

def Contracts (D : Matrix ι ι R) (f : R) : Prop :=
  ∃ E : Matrix ι ι R, D * E + E * D = f • 1

private theorem double_zero (D : Matrix ι ι R) (f : R) (h : D * D = 0) :
    let A := fromBlocks D (f • (1 : Matrix ι ι R)) 0 (-D)
    A * A = 0 := by
  simp [fromBlocks_multiply, h]

private theorem double_self (D : Matrix ι ι R) (f : R) :
    Contracts (fromBlocks D (f • (1 : Matrix ι ι R)) 0 (-D)) f := by
  refine ⟨fromBlocks 0 0 1 0, ?_⟩
  simp only [fromBlocks_multiply, fromBlocks_add, zero_mul, mul_zero, one_mul, mul_one,
    add_zero, zero_add, neg_add_cancel]
  rw [← fromBlocks_one, fromBlocks_smul]
  simp

private theorem double_old (D : Matrix ι ι R) (f g : R) (h : Contracts D g) :
    Contracts (fromBlocks D (f • (1 : Matrix ι ι R)) 0 (-D)) g := by
  obtain ⟨E, h⟩ := h
  refine ⟨fromBlocks E 0 0 (-E), ?_⟩
  simp only [fromBlocks_multiply, fromBlocks_add, zero_mul, mul_zero, Matrix.mul_smul,
    Matrix.smul_mul, one_mul, mul_one, add_zero, zero_add, neg_mul_neg, smul_neg,
    neg_add_cancel, h]
  rw [← fromBlocks_one, fromBlocks_smul]
  simp

def Entry (S : Finset R) (x : R) : Prop := x = 0 ∨ x ∈ S ∨ -x ∈ S

theorem folded (S : Finset R) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (D : Matrix α α R) (z : α),
      D * D = 0 ∧ (∀ i, D i z = 0) ∧ (∀ i j, Entry S (D i j)) ∧
        ∀ f ∈ S, Contracts D f := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨Unit, inferInstance, inferInstance, 0, (), by simp [Entry]⟩
  | @insert f S _ ih =>
    obtain ⟨α, _, _, D, z, hD, hz, he, hc⟩ := ih
    refine ⟨α ⊕ α, inferInstance, inferInstance, fromBlocks D (f • 1) 0 (-D),
      .inl z, double_zero D f hD, ?_, ?_, ?_⟩
    · rintro (i | i) <;> simp [hz]
    · rintro (i | i) (j | j)
      · simp [Entry] at he ⊢
        grind
      · by_cases hij : i = j <;> simp [Entry, hij]
      · simp [Entry]
      · simp [Entry] at he ⊢
        grind
    · intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact double_self D g
      · exact double_old D f g (hc g hg)

theorem contract_span {D : Matrix ι ι R} {S : Set R} (h : ∀ f ∈ S, Contracts D f)
    {p : R} (hp : p ∈ Ideal.span S) : Contracts D p := by
  induction hp using Submodule.span_induction with
  | mem f hf => exact h f hf
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨A, hA⟩ := h₁
    obtain ⟨B, hB⟩ := h₂
    exact ⟨A + B, by rw [mul_add, add_mul, add_add_add_comm, hA, hB, add_smul]⟩
  | smul a _ _ ih =>
    obtain ⟨A, hA⟩ := ih
    exact ⟨a • A, by rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hA, smul_assoc]⟩

theorem Contracts.solve {D : Matrix ι ι R} {p : R} (h : Contracts D p)
    {v : ι → R} (hv : D *ᵥ v = 0) : ∃ w, D *ᵥ w = p • v := by
  obtain ⟨E, hE⟩ := h
  refine ⟨E *ᵥ v, ?_⟩
  simpa [add_mulVec, ← mulVec_mulVec, hv, smul_mulVec] using congrArg (· *ᵥ v) hE

end TruthMines.Results.SharpBias
