import TruthMines.ExponentialRank.Restriction
import TruthMines.ExponentialRank.Tensors

/-! Any family of additive slotwise tests detecting the extension-field
contraction gives an inequality of biases. -/

namespace TruthMines.ExponentialRank
open Finset Function
noncomputable section

variable {F K S O W : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
  [Fintype S] [DecidableEq S] {I : S → Type} [∀ i, Fintype (I i)]

def simultaneous (T : O → (∀ i, I i) → F) (x : ∀ i, W → I i → F) : Prop :=
  ∀ w o, contract T (fun j => x j w) o = 0

omit [Fintype F] in
theorem separate_tests (T : O → (∀ i, I i) → F) : Separate (simultaneous (W := W) T) := by
  intro i x y h hx hy w o
  have he : contract T (fun j => update x i (x i - y i) j w) o =
      contract T (fun j => x j w) o - contract T (fun j => y j w) o := by
    unfold contract
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro l _
    rw [← mul_sub]
    congr 1
    have hu : (∏ j ∈ univ.erase i, update x i (x i - y i) j w (l j)) =
        ∏ j ∈ univ.erase i, x j w (l j) := by
      exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
    have hv : (∏ j ∈ univ.erase i, y j w (l j)) = ∏ j ∈ univ.erase i, x j w (l j) :=
      prod_congr rfl fun j hj => by rw [h j (mem_erase.mp hj).1]
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _
      (fun j => x j w (l j)) (mem_univ i), ← mul_prod_erase _ (fun j => y j w (l j)) (mem_univ i),
      hu, hv]
    simp only [update_self, Pi.sub_apply, sub_mul]
  rw [he, hx w o, hy w o, sub_zero]

theorem test_bias [Fintype W] [DecidableEq W] (T : O → (∀ i, I i) → F)
    (f : ∀ i, (I i → K) →+ (W → I i → F))
    (hf : ∀ x : ∀ i, I i → K, simultaneous T (fun i => f i (x i)) →
      ∀ o, contract (extend K T) x o = 0) :
    bias T ^ Fintype.card W ≤ bias (extend K T) := by
  classical
  let e := Equiv.piComm (fun i (_ : W) => I i → F)
  rw [bias, ← chance_product, ← chance_equiv e]
  exact (restrict_chance (separate_tests T) f).trans (chance_mono hf)

end
end TruthMines.ExponentialRank
