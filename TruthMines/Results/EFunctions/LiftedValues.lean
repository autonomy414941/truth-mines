module

public import TruthMines.Results.EFunctions.LiftedRows

/-! # Evaluation at 1 in the enlarged module -/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Matrix Finset

variable {α J K ι : Type} [Fintype α] {g : Poly} {A : Matrix α α Poly} {F : α → Series}

/-- The entries of the inverse, after clearing a common denominator,
are rational linear combinations of values of a common system. -/
def InverseSystem (M : Matrix ι ι ℂ) [Fintype ι] (F : α → Series)
    (c : ι → ι → α → ℚ) (a : ℂ) : Prop :=
  ∀ (x : ι → ℂ) (i : ι), x i = ∑ l, (M *ᵥ x) l / a * ∑ k, (c l i k : ℂ) * value (F k)

namespace Enlargement

variable [Fintype J] [Fintype K] [Fintype ι] (e : Enlargement g A J K)

lemma row_value (hf : ∀ i, Arithmetic (F i)) (c : ι → α → ℚ) (u : K) (p : ι × J → Poly) :
    value (e.row F c u p) = ∑ k, (↑(atOne (e.mult c k p) u) : ℂ) * value (F k) := by
  rw [row_apply, value_sum (fun k _ => (hf k).smul _)]
  exact sum_congr rfl fun k _ => value_smul _ (hf k)

lemma evaluate (hf : ∀ i, Arithmetic (F i)) (c : ι → α → ℚ) (p : ι × J → Poly) :
    ∑ u, (e.tgt.init u : ℂ) * value (e.row F c u p) =
      ∑ i, (∑ k, (c i k : ℂ) * value (F k)) *
        (↑(PowerSeries.constantCoeff (e.src.sectionAt p i)) : ℂ) := by
  simp only [e.row_value hf, mul_sum, sum_mul]
  rw [sum_comm]
  conv => rhs; rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have h := congrArg (Rat.cast : ℚ → ℂ) (e.initial c k p)
  unfold dotProduct at h
  push_cast at h
  calc
    _ = (∑ u, (↑(atOne (e.mult c k p) u) : ℂ) * e.tgt.init u) * value (F k) := by
      rw [sum_mul]
      exact sum_congr rfl fun u _ => by ring
    _ = _ := by rw [h, sum_mul]; exact sum_congr rfl fun i _ => by ring

variable [DecidableEq ι]

theorem accounts (hf : ∀ i, Arithmetic (F i)) {M : Matrix ι ι ℂ} {a : ℂ}
    {c : ι → ι → α → ℚ} (hi : InverseSystem M F c a) (x : ι → ℤ) :
    Accounts (fun j : ι × K => e.row F (c j.1) j.2) (e.src.observation ι) x
      (fun j => (e.tgt.init j.2 : ℂ) / a * (M *ᵥ fun i => x i) j.1) := by
  intro p
  let y := fun i => (x i : ℂ)
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i, y i * (↑(PowerSeries.constantCoeff (e.src.sectionAt p i)) : ℂ) := by
      simp [LocalFrame.atOne_observation,y]
    _ = ∑ l, (M *ᵥ y) l / a * ∑ u, (e.tgt.init u : ℂ) * value (e.row F (c l) u p) := by
      conv => lhs; arg 2; ext i; rw [hi y i]
      simp only [sum_mul, e.evaluate hf, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
    _ = _ := by
      simp only [mul_sum,y]
      exact sum_congr rfl fun l _ => sum_congr rfl fun u _ => by ring

end Enlargement
end TruthMines.EFunctions
