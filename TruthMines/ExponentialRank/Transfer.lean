import TruthMines.ExponentialRank.Tests
import TruthMines.ExponentialRank.Words

/-! The words give a bias comparison under arbitrary finite extensions. -/

namespace TruthMines.ExponentialRank
open Finset MvPolynomial Module
noncomputable section

variable {F K S O : Type} [Field F] [Field K] [Algebra F K] {n : ℕ}

theorem eval_basis (b : Basis (Fin n) F K) (z : K) :
    aeval b (linear (F := F) (b.repr z)) = z := by
  simpa [linear, Algebra.smul_def] using b.sum_repr z

variable [Fintype S] [DecidableEq S] {I : S → Type} [∀ i, Fintype (I i)]

def testMap (b : Basis (Fin n) F K) (W : Finset (S → Vec F n)) (i : S) :
    (I i → K) →+ (↥W → I i → F) where
  toFun x w l := scalar (b.repr (x l)) (w.val i)
  map_zero' := by ext; simp [scalar]
  map_add' x y := by ext; simp [scalar, add_mul, sum_add_distrib]

variable [Fintype F] [Fintype K]

theorem detect_bias (T : O → (∀ i, I i) → F) (b : Basis (Fin n) F K)
    {W : Finset (S → Vec F n)} (hW : Detect univ W) :
    bias T ^ #W ≤ bias (extend K T) := by
  classical
  rw [← Fintype.card_coe]
  apply test_bias T (testMap (I := I) b W)
  intro x hx o
  let v : (∀ i, I i) → S → Vec F n := fun j i => b.repr (x i (j i))
  have he : expression univ (T o) v = 0 :=
    hW (T o) v (fun w hw => hx ⟨w,hw⟩ o)
  have hh := congrArg (aeval b) he
  simpa only [expression, map_sum, map_prod, map_mul, aeval_C, v, eval_basis, map_zero,
    contract, extend] using hh

theorem bias_le_one (T : O → (∀ i, I i) → F) : bias T ≤ 1 := by
  classical
  rw [bias, chance_eq, div_le_one (by exact_mod_cast Fintype.card_pos)]
  exact_mod_cast Fintype.card_le_of_injective _ Subtype.val_injective

theorem transfer (K : Type) [Field K] [Algebra F K] [Fintype K]
    (T : O → (∀ i, I i) → F) {c : ℝ} (hc : Budget (Fintype.card F) c)
    {h : ℕ} (hs : Fintype.card S < 2 ^ h) :
    ∃ n : ℕ, (n : ℝ) ≤ (Fintype.card K : ℝ)^h * c^Fintype.card S ∧
      bias T ^ n ≤ bias (extend K T) := by
  classical
  let b := finBasis F K
  obtain ⟨W,hw,hn⟩ := words F hc (finrank F K) h (univ : Finset S) (by simpa)
  rw [card_univ, ← Nat.cast_pow, ← Module.card_eq_pow_finrank] at hn
  exact ⟨#W, hn, detect_bias T b hw⟩

end
end TruthMines.ExponentialRank
