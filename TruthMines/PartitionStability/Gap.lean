import TruthMines.PartitionStability.High
import TruthMines.PartitionStability.Slices
import TruthMines.CubicStrength.Tower

/-!
Large gaps over one fixed field. The same three legs suffice for the
upper bound in every order. The lower bound tests all bipartitions.
-/

open Module TensorProduct Algebra.TensorProduct
open TruthMines.CubicStrength TruthMines.SliceBoundary

namespace TruthMines.PartitionStability

noncomputable section

variable {ι K E : Type} [Fintype ι] [Nonempty ι] [Field K] [Field E] [Algebra K E] {n m p : ℕ}

theorem upper [Algebra.IsAlgebraic K E] [Fact p.Prime] [CharP E p] (hn : 2 ≤ n)
    (t : Fin (3*m) → E) (ht : ∀ i, ∃ a : K, t i ^ p = algebraMap K E a)
    (D : E →ₗ[K] K) (b : ι → E) (hb : ∀ j, b j ∈ IntermediateField.adjoin K (Set.range t)) :
    rank (change E (productTable n D b)) ≤ 3 * (short m p).card := by
  let u := right K ∘ b
  have he : change E (productTable n D b) = productTable n (extend D) u := by
    funext x o
    simp only [productTable,u,Function.comp_apply,← map_prod,← map_mul]
    simp [right,extend_eval,change,productTable]
  rw [he]
  let S := Algebra.adjoin E (Set.range (CubicStrength.shift K t))
  have hf (x : ι → E) : assemble E u x ∈ S := by
    exact S.sum_mem fun j _ => S.smul_mem (generated t _ (hb j)) (x j)
  obtain ⟨U,hc,hu⟩ := high_space _ (shift_nil t ht) (assemble E u) hf
  obtain ⟨h,v,c,hh,hz⟩ := high_parts u U hu
  exact (three_slices hn _ _ _ _ _ hh hz).trans (Nat.mul_le_mul_left 3 hc)

variable [Fact p.Prime] [CharP K p]

theorem bounds (hn : 2 ≤ n) (h : ¬ ∃ b : List K, Generates p b) (m : ℕ) :
    ∃ T : Tensor n (Fin (p^(3*m))) (Fin (p^(3*m))) K,
      p^(3*m) ≤ rank T ∧ rank (change (AlgebraicClosure K) T) * 32^m ≤
        3 * (p^(3*m) * 27^m) := by
  let E := AlgebraicClosure K
  obtain ⟨t,ht,hd⟩ := independent_roots (E := E) h (3*m)
  let L := IntermediateField.adjoin K (Set.range t)
  have he : finrank K L = p^(3*m) := hd
  have hp := (Fact.out : p.Prime).one_lt
  have hN : 0 < p^(3*m) := pow_pos (by omega) _
  let : Nonempty (Fin (p^(3*m))) := ⟨⟨0,hN⟩⟩
  let : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (he.symm ▸ hN)
  let b := (finBasis K L).reindex (finCongr he)
  obtain ⟨D,hD⟩ := Projective.exists_dual_eq_one K (one_ne_zero : (1 : E) ≠ 0)
  refine ⟨productTable n D (fun j => (b j : E)),?_,?_⟩
  · simpa only [Fintype.card_fin] using full (show 0 < n by omega) L D hD b
  · have hh := upper hn t ht D (fun j => (b j : E)) (fun j => (b j).property)
    refine (Nat.mul_le_mul_right _ hh).trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (tail_bound m p hp)

theorem failure (hn : 2 ≤ n) (h : ¬ ∃ b : List K, Generates p b) (C : ℕ) :
    ∃ (N : ℕ) (T : Tensor n (Fin N) (Fin N) K),
      C * rank (change (AlgebraicClosure K) T) < rank T := by
  let k := C*3
  let m := 5*k
  have he : k * 27^m < 32^m := by
    calc
      _ < 2^k * 27^m := Nat.mul_lt_mul_of_pos_right k.lt_two_pow_self (by positivity)
      _ = (2 * 27^5)^k := by rw [mul_pow, ← pow_mul]
      _ ≤ (32^5)^k := Nat.pow_le_pow_left (by decide) _
      _ = _ := by rw [← pow_mul]
  obtain ⟨T,hg,hu⟩ := bounds hn h m
  refine ⟨_,T,?_⟩
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (32^m))
  rw [mul_assoc]
  calc
    _ ≤ C * (3 * (p^(3*m) * 27^m)) := Nat.mul_le_mul_left _ hu
    _ = p^(3*m) * (k * 27^m) := by unfold k; ac_rfl
    _ < p^(3*m) * 32^m := Nat.mul_lt_mul_of_pos_left he (pow_pos (Fact.out : p.Prime).pos _)
    _ ≤ _ := Nat.mul_le_mul_right _ hg

end
end TruthMines.PartitionStability
