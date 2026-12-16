module

public import TruthMines.MaximumDualVC.Cuts
public import TruthMines.MaximumDualVC.Radon

/-!
# Sharp dual VC dimension and Radon number for maximum classes

This answers the maximum-class parts of Open Questions 2 and 3 of Chase,
Chornomaz, Hanneke, Moran and Yehudayoff, *Dual VC Dimension Obstructs
Sample Compression by Embeddings*, COLT 2024. The maximum property is the
explicit cardinality equality of Definition 3.
-/

@[expose] public section

namespace TruthMines.MaximumDualVC

open Finset SharpDualVC

/-- In every dimension a single maximum class attains both bounds. -/
theorem exists_sharp_maximum (d : ℕ) :
    ∃ C : Finset (Finset (Fin (2 ^ (2 * d + 1)))),
      C.card = (∑ k ∈ Iic d, (2 ^ (2 * d + 1) : ℕ).choose k) ∧ C.vcDim = d ∧
        (dual C).vcDim = 2 * d + 1 ∧ radonNumber C = 2 * d + 1 := by
  obtain ⟨v, O, h₁⟩ := exists_cut_vectors d
  have hn : 2 * d + 1 < 2 ^ (2 * d + 1) := Nat.lt_two_pow_self
  have h₂ := dual_vc_le_radon (vectorClass v d O)
  have h₃ := vectorClass_radon_le (by omega) v d O
  exact ⟨vectorClass v d O, vectorClass_card v d O, vectorClass_vcDim v d O (by omega),
    (h₂.trans h₃).antisymm h₁, h₃.antisymm (h₁.trans h₂)⟩

end TruthMines.MaximumDualVC
