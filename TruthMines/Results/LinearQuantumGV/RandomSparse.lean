module
public import TruthMines.Results.LinearQuantumGV.SparseSampling
public import TruthMines.Results.LinearQuantumGV.WeightCounting
public import TruthMines.Results.LinearQuantumGV.UniformFibers
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset Matrix

abbrev SamplePerms {d m : ℕ} (S : SamplingShape d m) (t : ℕ) :=
  Fin t → Equiv.Perm (Fin S.N)

abbrev SampleCoeffs (t m : ℕ) := Fin t → Word m

/-- A sum of t balanced sample matrices with independent per-row binary
coefficients, represented by its bounded number of matching layers. -/
noncomputable def randomSparse {d m t : ℕ} (S : SamplingShape d m)
    (p : SamplePerms S t) (w : SampleCoeffs t m) : SparseMap d m :=
  (List.ofFn fun r => sampledSparseMap (S.sample (p r)) (S.sample_fiber_bound (p r)) (w r)).flatten

theorem sparseMap_matrix_append {d m : ℕ} (A B : SparseMap d m) :
    (A++B : SparseMap d m).matrix = A.matrix+B.matrix := by
  simp [SparseMap.matrix]

theorem sparseMap_matrix_flatten {d m : ℕ} (L : List (SparseMap d m)) :
    (SparseMap.matrix L.flatten) = (L.map SparseMap.matrix).sum := by
  induction L with
  | nil => rfl
  | cons A L ih => simp [List.flatten_cons,sparseMap_matrix_append,ih]

theorem randomSparse_depth {d m t : ℕ} (S : SamplingShape d m)
    (p : SamplePerms S t) (w : SampleCoeffs t m) :
    (randomSparse S p w).depth = t*(S.N/d+1) := by
  simp [randomSparse,SparseMap.depth,List.length_flatten,List.map_ofFn,List.sum_ofFn,
    show ∀ r : Fin t, (sampledSparseMap (S.sample (p r))
        (S.sample_fiber_bound (p r)) (w r)).length = S.N/d+1 from
      fun r => sampledSparseMap_depth _ _ _]

theorem randomSparse_mulVec {d m t : ℕ} (S : SamplingShape d m)
    (p : SamplePerms S t) (w : SampleCoeffs t m) (z : Word d) :
    (randomSparse S p w).matrix.mulVec z =
      fun i => ∑ r : Fin t, w r i * z (S.sample (p r) i) := by
  rw [randomSparse,sparseMap_matrix_flatten,List.map_ofFn,List.sum_ofFn]
  rw [Matrix.sum_mulVec]
  funext i
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro r _
  change ((sampledSparseMap (S.sample (p r)) (S.sample_fiber_bound (p r)) (w r)).matrix.mulVec z) i = _
  rw [sampledSparseMap_mulVec]

/-- Rows where at least one sampled source bit is nonzero. -/
noncomputable def coveredRows {d m t : ℕ} (S : SamplingShape d m)
    (p : SamplePerms S t) (z : Word d) : Finset (Fin m) := by
  classical
  exact univ.filter fun i => ∃ r : Fin t, z (S.sample (p r) i) ≠ 0

theorem mem_coveredRows {d m t : ℕ} (S : SamplingShape d m)
    (p : SamplePerms S t) (z : Word d) (i : Fin m) :
    i ∈ coveredRows S p z ↔ ∃ r : Fin t, z (S.sample (p r) i) ≠ 0 := by
  classical
  simp [coveredRows]

/-- The coefficient action on all covered rows is a genuine linear map
and surjects onto those rows independently. -/
noncomputable def coveredOutput {d m t : ℕ} (S : SamplingShape d m)
    (p : SamplePerms S t) (z : Word d) :
    SampleCoeffs t m →ₗ[Bit] (↥(coveredRows S p z) → Bit) where
  toFun w i := ∑ r : Fin t, w r i.1 * z (S.sample (p r) i.1)
  map_add' w v := by
    funext i
    simp [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a w := by
    funext i
    simp [Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem coveredOutput_apply {d m t : ℕ} (S : SamplingShape d m)
    (p : SamplePerms S t) (z : Word d) (w : SampleCoeffs t m)
    (i : ↥(coveredRows S p z)) :
    coveredOutput S p z w i = (randomSparse S p w).matrix.mulVec z i.1 := by
  rw [randomSparse_mulVec]
  rfl

theorem coveredOutput_surjective {d m t : ℕ} (S : SamplingShape d m)
    (p : SamplePerms S t) (z : Word d) :
    Function.Surjective (coveredOutput S p z) := by
  classical
  let C := coveredRows S p z
  let choose : C → Fin t := fun i => Classical.choose ((mem_coveredRows S p z i.1).1 i.2)
  have hchoose : ∀ i : C, z (S.sample (p (choose i)) i.1) = 1 := by
    intro i
    have hn := Classical.choose_spec ((mem_coveredRows S p z i.1).1 i.2)
    rcases bit_cases (z (S.sample (p (choose i)) i.1)) with h | h
    · exact (hn h).elim
    · exact h
  intro y
  let w : SampleCoeffs t m := fun r i =>
    if hi : i∈C then (if r=choose ⟨i,hi⟩ then y ⟨i,hi⟩ else 0) else 0
  refine ⟨w,?_⟩
  funext i
  change (∑ r : Fin t, w r i.1 * z (S.sample (p r) i.1)) = y i
  rw [Finset.sum_eq_single (choose i)]
  · simp [w,i.property,hchoose]
  · intro r _ hr
    simp [w,i.property,hr]
  · simp

/-- Restricting a word to the covered rows cannot increase its weight. -/
theorem weight_restrict_le {m : ℕ} (C : Finset (Fin m)) (x : Word m) :
    hammingNorm (fun i : C => x i.1) ≤ hammingNorm x := by
  classical
  unfold hammingNorm
  apply Finset.card_le_card_of_injOn (fun i : C => i.1)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  · intro i hi j hj h
    exact Subtype.ext h

end TruthMines.Results.LinearQuantumGV
