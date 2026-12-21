import TruthMines.BorderStrength.Exact
import TruthMines.BorderStrength.Pencil
import Mathlib.Basic.Complex.Basic

/-!
Explicit quartics of exact strength 4k and border strength at most 3k.
The number of variables is linear in k.
-/

namespace TruthMines.BorderStrength

open TruthMines.Core.Algebra.PolynomialStrength.Quartic

noncomputable section

def size (k : ℕ) := 4*k + 4*(4*k - 1) - 3

abbrev Vars (k : ℕ) := (Fin k × Fin 4) ⊕ Fin (size k)

def family (K : Type) [Field K] (k : ℕ) : MvPolynomial (Vars k) K :=
  quartic (weights finProdFinEquiv (fun j : Fin (size k) => (j.val : K)))

theorem gap (K : Type) [Field K] [CharZero K] (k : ℕ) (hk : 0 < k) :
    (family K k).IsHomogeneous 4 ∧ strength (family K k) = 4*k ∧
      BorderAtMost (family K k) (3*k) := by
  let e : (Fin k × Fin 4) ≃ Fin (k*4) := finProdFinEquiv
  let v (j : Fin (size k)) := (j.val : K)
  have hv : Function.Injective v := fun _ _ h => Fin.ext (Nat.cast_injective h)
  have hi : Fintype.card (Fin k × Fin 4) = 4*k := by simp [mul_comm]
  have hd : Fintype.card (Fin k × Fin 4) + 4 * (Fintype.card (Fin k × Fin 4) - 1) ≤
      Fintype.card (Fin (size k)) + 3 := by rw [hi,Fintype.card_fin]; unfold size; omega
  have hw (j) : ∑ i, weights e v i j ≠ 0 := by
    let i := e.symm ⟨0,by omega⟩
    have hh : 0 < ∑ a, j.val ^ (e a).val := by
      refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,Finset.mem_univ _,?_⟩
      simp [i]
    have hn : ((∑ a, j.val ^ (e a).val : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
    simpa [weights,v] using hn
  refine ⟨homogeneous _,(exact_strength _ (vandermonde e v hv) hw (by omega) hd).trans hi,?_⟩
  let : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
  have hb := border (weights e v)
  rw [Fintype.card_fin] at hb
  exact hb

theorem complex_quartic :
    Fintype.card (Vars 1) = 17 ∧ (family ℂ 1).IsHomogeneous 4 ∧
      strength (family ℂ 1) = 4 ∧ BorderAtMost (family ℂ 1) 3 := by
  exact ⟨by simp [Vars,size],gap ℂ 1 (by decide)⟩

end
end TruthMines.BorderStrength
