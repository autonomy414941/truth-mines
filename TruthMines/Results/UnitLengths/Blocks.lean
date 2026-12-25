module

public import TruthMines.Results.UnitLengths.Rigidity

/-!
# Projection to decomposition-group invariants

We use the unnormalized sum over the subgroup throughout. This
avoids denominators and works for every orbit size.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UnitLengths
open MulAction

variable {G X K : Type*} [Group G] [MulAction G X] (D : Subgroup G) [Fintype D]

/-- Sum over a subgroup, with multiplicities. -/
def block [AddCommMonoid K] (a : X → K) (x : X) : K :=
  ∑ d : D, a (d.val • x)

lemma block_fixed [AddCommMonoid K] (a : X → K) (d : D) (x : X) :
    block D a (d.val • x) = block D a x := by
  exact Fintype.sum_equiv (Equiv.mulRight d) _ _ (by simp [mul_smul])

lemma block_mass [Fintype X] [AddCommMonoid K] (a : X → K) (ha : ∑ i, a i = 0) :
    ∑ i, block D a i = 0 := by
  unfold block
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun d _ => (Equiv.sum_comp (toPerm d.val) a).trans ha

lemma fixed_dot {I : Type*} [Fintype I] [Fintype X]
    (δ : I → G) (u a : X → ℚ) (hu : ∀ i x, u (δ i • x) = u x) :
    u ⬝ᵥ (fun x => ∑ i, a (δ i • x)) = Fintype.card I * (u ⬝ᵥ a) := by
  simp only [dotProduct,Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (i : I) : (∑ x, u x * a (δ i • x)) = ∑ x, u x * a x := by
    exact Fintype.sum_equiv (toPerm (δ i)) _ _ (by simp [hu])
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.mul_sum]

end TruthMines.Results.UnitLengths
