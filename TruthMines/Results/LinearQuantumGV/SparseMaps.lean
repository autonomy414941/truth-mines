module
public import TruthMines.Results.LinearQuantumGV.GateAlgebra
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset Matrix

/-- One bipartite matching of source-to-target additions. -/
structure SparseLayer (d m : ℕ) where
  edges : Finset (Fin m × Fin d)
  row_unique : ∀ e ∈ edges, ∀ f ∈ edges, e.1 = f.1 → e = f
  col_unique : ∀ e ∈ edges, ∀ f ∈ edges, e.2 = f.2 → e = f

def SparseLayer.matrix {d m : ℕ} (L : SparseLayer d m) : Matrix (Fin m) (Fin d) Bit :=
  Matrix.of fun i j => if (i,j) ∈ L.edges then 1 else 0

theorem SparseLayer.card_edges_le_rows {d m : ℕ} (L : SparseLayer d m) :
    L.edges.card ≤ m := by
  classical
  calc
    L.edges.card = (L.edges.image Prod.fst).card := by
      symm
      exact Finset.card_image_of_injOn (fun e he f hf h => L.row_unique e he f hf h)
    _ ≤ _ := by simpa using Finset.card_le_univ (L.edges.image Prod.fst)

theorem SparseLayer.card_edges_le_cols {d m : ℕ} (L : SparseLayer d m) :
    L.edges.card ≤ d := by
  classical
  calc
    L.edges.card = (L.edges.image Prod.snd).card := by
      symm
      exact Finset.card_image_of_injOn (fun e he f hf h => L.col_unique e he f hf h)
    _ ≤ _ := by simpa using Finset.card_le_univ (L.edges.image Prod.snd)

def SparseLayer.transpose {d m : ℕ} (L : SparseLayer d m) : SparseLayer m d where
  edges := L.edges.map (Equiv.prodComm _ _).toEmbedding
  row_unique := by
    intro e he f hf h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hf
    exact congrArg Prod.swap (L.col_unique a ha b hb h)
  col_unique := by
    intro e he f hf h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hf
    exact congrArg Prod.swap (L.row_unique a ha b hb h)

@[simp] theorem SparseLayer.transpose_matrix {d m : ℕ} (L : SparseLayer d m) :
    L.transpose.matrix = L.matrixᵀ := by
  ext i j
  simp [SparseLayer.transpose,SparseLayer.matrix,Finset.mem_map]

/-- The matching obtained by composing two partial matchings. -/
noncomputable def SparseLayer.comp {d m r : ℕ} (A : SparseLayer m r)
    (B : SparseLayer d m) : SparseLayer d r := by
  classical
  refine ⟨univ.filter (fun e => ∃ j : Fin m, (e.1,j) ∈ A.edges ∧ (j,e.2) ∈ B.edges),?_,?_⟩
  · intro e he f hf h
    rcases (Finset.mem_filter.mp he).2 with ⟨j,hAj,hBj⟩
    rcases (Finset.mem_filter.mp hf).2 with ⟨k,hAk,hBk⟩
    have hjk : j = k := congrArg Prod.snd (A.row_unique _ hAj _ hAk h)
    subst k
    exact Prod.ext h (congrArg (fun v : Fin m × Fin d => v.2) (B.row_unique _ hBj _ hBk rfl))
  · intro e he f hf h
    rcases (Finset.mem_filter.mp he).2 with ⟨j,hAj,hBj⟩
    rcases (Finset.mem_filter.mp hf).2 with ⟨k,hAk,hBk⟩
    have hjk : j = k := congrArg Prod.fst (B.col_unique _ hBj _ hBk h)
    subst k
    exact Prod.ext (congrArg (fun v : Fin r × Fin m => v.1) (A.col_unique _ hAj _ hAk rfl)) h

@[simp] theorem SparseLayer.comp_matrix {d m r : ℕ} (A : SparseLayer m r)
    (B : SparseLayer d m) : (A.comp B).matrix = A.matrix * B.matrix := by
  classical
  ext i k
  simp only [SparseLayer.comp,SparseLayer.matrix,of_apply,mem_filter,mem_univ,true_and,
    Matrix.mul_apply]
  by_cases h : ∃ j : Fin m, (i,j) ∈ A.edges ∧ (j,k) ∈ B.edges
  · rcases h with ⟨j,hAj,hBj⟩
    rw [if_pos ⟨j,hAj,hBj⟩, Finset.sum_eq_single j]
    · simp [hAj,hBj]
    · intro l hl hlj
      have hn : (i,l) ∉ A.edges := fun hal =>
        hlj (congrArg Prod.snd (A.row_unique _ hal _ hAj rfl))
      simp [hn]
    · simp
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro j _
    by_cases ha : (i,j) ∈ A.edges
    · have hb : (j,k) ∉ B.edges := fun hb => h ⟨j,ha,hb⟩
      simp [ha,hb]
    · simp [ha]

abbrev SparseMap (d m : ℕ) := List (SparseLayer d m)

def SparseMap.matrix {d m : ℕ} (A : SparseMap d m) : Matrix (Fin m) (Fin d) Bit :=
  (A.map SparseLayer.matrix).sum

def SparseMap.depth {d m : ℕ} (A : SparseMap d m) : ℕ := A.length

def SparseMap.size {d m : ℕ} (A : SparseMap d m) : ℕ :=
  (A.map fun L => L.edges.card).sum

theorem SparseMap.size_le_rows_mul_depth {d m : ℕ} (A : SparseMap d m) :
    A.size ≤ m * A.depth := by
  induction A with
  | nil => simp [SparseMap.size,SparseMap.depth]
  | cons L A ih =>
    simp [SparseMap.size,SparseMap.depth,Nat.mul_succ] at ih ⊢
    have h := L.card_edges_le_rows
    omega

theorem SparseMap.size_le_cols_mul_depth {d m : ℕ} (A : SparseMap d m) :
    A.size ≤ d * A.depth := by
  induction A with
  | nil => simp [SparseMap.size,SparseMap.depth]
  | cons L A ih =>
    simp [SparseMap.size,SparseMap.depth,Nat.mul_succ] at ih ⊢
    have h := L.card_edges_le_cols
    omega

def SparseMap.transpose {d m : ℕ} (A : SparseMap d m) : SparseMap m d :=
  A.map SparseLayer.transpose

theorem SparseMap.transpose_matrix {d m : ℕ} (A : SparseMap d m) :
    A.transpose.matrix = A.matrixᵀ := by
  induction A with
  | nil => simp [SparseMap.transpose,SparseMap.matrix]
  | cons L A ih =>
    simp only [SparseMap.transpose,List.map_cons,SparseMap.matrix,List.sum_cons,
      Matrix.transpose_add,SparseLayer.transpose_matrix] at ih ⊢
    rw [ih]

noncomputable def SparseMap.comp {d m r : ℕ} (A : SparseMap m r)
    (B : SparseMap d m) : SparseMap d r :=
  A.flatMap (fun L => B.map (fun M => L.comp M))

theorem SparseMap.comp_depth {d m r : ℕ} (A : SparseMap m r) (B : SparseMap d m) :
    (A.comp B).depth = A.depth * B.depth := by
  induction A with
  | nil => simp [SparseMap.comp,SparseMap.depth]
  | cons L A ih =>
    change (B.map (fun M => L.comp M) ++ SparseMap.comp A B).length = (SparseMap.depth A+1)*B.depth
    rw [List.length_append,List.length_map]
    change B.depth + SparseMap.depth (SparseMap.comp A B) = _
    rw [ih,Nat.add_mul,one_mul,add_comm]

private theorem layer_comp_sum {d m r : ℕ} (L : SparseLayer m r) (B : SparseMap d m) :
    ((B.map (fun M => L.comp M)).map SparseLayer.matrix).sum = L.matrix * B.matrix := by
  induction B with
  | nil => simp [SparseMap.matrix]
  | cons M B ih =>
    change (L.comp M).matrix + ((B.map (fun M => L.comp M)).map SparseLayer.matrix).sum =
      L.matrix * (M.matrix+SparseMap.matrix B)
    rw [SparseLayer.comp_matrix,ih,Matrix.mul_add]

theorem SparseMap.comp_matrix {d m r : ℕ} (A : SparseMap m r) (B : SparseMap d m) :
    (A.comp B).matrix = A.matrix * B.matrix := by
  classical
  induction A with
  | nil => simp [SparseMap.comp,SparseMap.matrix]
  | cons L A ih =>
    change (((B.map (fun M => L.comp M)) ++ (SparseMap.comp A B)).map SparseLayer.matrix).sum =
      (L.matrix+SparseMap.matrix A)*B.matrix
    rw [List.map_append,List.sum_append,layer_comp_sum]
    change L.matrix*B.matrix + SparseMap.matrix (SparseMap.comp A B) = _
    rw [ih,Matrix.add_mul]

end TruthMines.Results.LinearQuantumGV
