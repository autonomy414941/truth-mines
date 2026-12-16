import TruthMines.SliceProduct.Nilpotent
import TruthMines.CubicStrength.Tower
import TruthMines.CubicStrength.Field

/-!
Squares with an unbounded loss of ordinary slice rank, over a single field
in each positive characteristic and in every order at least three.
-/

namespace TruthMines.SliceProduct
open Module SharpSlice SliceBoundary CubicStrength
noncomputable section

variable {K I : Type} [Field K] {p d : ℕ}

def FieldTable (T : (Fin d → I) → K) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
    (D : L →ₗ[K] K) (b : Basis I K L), D ≠ 0 ∧ T = mult (Fin d) D b

variable [Fact p.Prime] [CharP K p] [NeZero d]

theorem square_bounds (hd : 3 ≤ d) (h : ¬ ∃ b : List K, Generates p b) (m : ℕ) :
    ∃ T : (Fin d → Fin (p^(3*m))) → K, FieldTable T ∧ sliceRank T = p^(3*m) ∧
      sliceRank (kron T T) * 32^m ≤ 3 * ((p^(3*m))^2 * 27^m) := by
  let E := AlgebraicClosure K
  obtain ⟨t,ht,hr⟩ := independent_roots (E := E) h (3*m)
  let L := IntermediateField.adjoin K (Set.range t)
  have he : finrank K L = p^(3*m) := hr
  have hp := (Fact.out : p.Prime).one_lt
  let : FiniteDimensional K L := FiniteDimensional.of_finrank_pos
    (he.symm ▸ pow_pos (show p > 0 by omega) _)
  let u (i : Fin (3*m)) : L := ⟨t i,IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩
  have hu (i) : ∃ a : K, u i ^ p = algebraMap K L a := by
    obtain ⟨a,ha⟩ := ht i
    exact ⟨a,Subtype.ext (show ((u i ^ p : L) : E) = _ by rw [L.coe_pow]; exact ha)⟩
  let M := IntermediateField.adjoin K (Set.range u)
  have hm : L ≤ M.map L.val := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact ⟨u i,IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩,rfl⟩
  have hg (x : L) : x ∈ M := by
    obtain ⟨z,hz,hz'⟩ := (M.mem_map (f := L.val)).mp (hm x.property)
    exact (show z = x from L.val.injective hz') ▸ hz
  let b := finBasisOfFinrankEq K L he
  obtain ⟨D,h₁⟩ := Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  have hD : D ≠ 0 := by intro hz; simp [hz] at h₁
  let T := mult (Fin d) D b
  let : Nontrivial (Fin d) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  refine ⟨T,⟨L,inferInstance,inferInstance,inferInstance,D,b,hD,rfl⟩,(full _ D hD b).trans he,?_⟩
  have hh := three hd u hu D b (fun j => hg (b j))
  rw [kronecker T D hD b,he,mul_assoc]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hh)).trans ?_
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (tail_bound m p hp))).trans ?_
  rw [sq]
  exact le_of_eq (by ac_rfl)

theorem failure (hd : 3 ≤ d) (h : ¬ ∃ b : List K, Generates p b) (C : ℕ) :
    ∃ (N : ℕ) (T : (Fin d → Fin N) → K), FieldTable T ∧ sliceRank T = N ∧
      C * sliceRank (kron T T) < sliceRank T * sliceRank T := by
  let k := C * 3
  let m := 5*k
  have hg : k * 27^m < 32^m := by
    calc
      _ < 2^k * 27^m := Nat.mul_lt_mul_of_pos_right k.lt_two_pow_self (by positivity)
      _ = (2 * 27^5)^k := by rw [mul_pow,← pow_mul]
      _ ≤ (32^5)^k := Nat.pow_le_pow_left (by decide) _
      _ = _ := by rw [← pow_mul]
  obtain ⟨T,hT,he,hu⟩ := square_bounds hd h m
  refine ⟨_,T,hT,he,?_⟩
  rw [he,← sq]
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (32^m))
  rw [mul_assoc]
  refine ((Nat.mul_le_mul_left C hu).trans_lt ?_)
  rw [show C * (3 * ((p^(3*m))^2 * 27^m)) = (p^(3*m))^2 * (k * 27^m) by unfold k; ac_rfl]
  exact Nat.mul_lt_mul_of_pos_left hg (pow_pos (pow_pos (Fact.out : p.Prime).pos _) _)

theorem counterexample (p : ℕ) [Fact p.Prime] (hd : 3 ≤ d) (C : ℕ) :
    ∃ (N : ℕ) (T : (Fin d → Fin N) → RationalField p), FieldTable T ∧ sliceRank T = N ∧
      C * sliceRank (kron T T) < sliceRank T * sliceRank T :=
  failure hd (not_generated p) C

end
end TruthMines.SliceProduct
