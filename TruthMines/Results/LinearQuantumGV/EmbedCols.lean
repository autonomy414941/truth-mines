module
public import TruthMines.Results.LinearQuantumGV.ReadoutSplit

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset Matrix

def colEmbedding {d c m : ℕ} (f : Fin d↪Fin c) : (Fin m×Fin d)↪(Fin m×Fin c) :=
  ⟨fun a => (a.1,f a.2), fun a b h =>
    Prod.ext (congrArg (fun q : Fin m×Fin c => q.1) h) (f.injective (congrArg (fun q : Fin m×Fin c => q.2) h))⟩

noncomputable def SparseLayer.embedCols {d c m : ℕ} (L : SparseLayer d m)
    (f : Fin d↪Fin c) : SparseLayer c m := by
  refine ⟨L.edges.map (colEmbedding (m:=m) f),?_,?_⟩
  · intro a ha b hb h
    obtain ⟨a',ha',rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b',hb',rfl⟩ := Finset.mem_map.mp hb
    exact congrArg (colEmbedding (m:=m) f) (L.row_unique _ ha' _ hb' h)
  · intro a ha b hb h
    obtain ⟨a',ha',rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b',hb',rfl⟩ := Finset.mem_map.mp hb
    exact congrArg (colEmbedding (m:=m) f) (L.col_unique _ ha' _ hb' (f.injective h))

noncomputable def SparseMap.embedCols {d c m : ℕ} (A : SparseMap d m)
    (f : Fin d↪Fin c) : SparseMap c m := A.map (fun L => L.embedCols f)

theorem SparseMap.embedCols_depth {d c m : ℕ} (A : SparseMap d m)
    (f : Fin d↪Fin c) : (A.embedCols f).depth=A.depth := by
  simp [SparseMap.embedCols,SparseMap.depth]

theorem SparseLayer.embedCols_matrix_inside {d c m : ℕ} (L : SparseLayer d m)
    (f : Fin d↪Fin c) (i : Fin m) (j : Fin d) :
    (L.embedCols f).matrix i (f j)=L.matrix i j := by
  classical
  have h : (i,f j)∈(L.embedCols f).edges ↔ (i,j)∈L.edges := by
    change colEmbedding f (i,j)∈L.edges.map (colEmbedding f) ↔ _
    constructor
    · intro hh
      obtain ⟨a,ha,he⟩ := Finset.mem_map.mp hh
      simpa [(colEmbedding f).injective he] using ha
    · intro hh
      exact Finset.mem_map.mpr ⟨_,hh,rfl⟩
  simp only [SparseLayer.matrix,Matrix.of_apply,h]

theorem SparseLayer.embedCols_matrix_outside {d c m : ℕ} (L : SparseLayer d m)
    (f : Fin d↪Fin c) (i : Fin m) (j : Fin c) (hj : j∉Set.range f) :
    (L.embedCols f).matrix i j=0 := by
  classical
  simp only [SparseLayer.matrix,Matrix.of_apply]
  rw [if_neg]
  intro hj'
  change (i,j)∈L.edges.map (colEmbedding f) at hj'
  obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hj'
  exact hj ⟨a.2,congrArg Prod.snd ha⟩

theorem SparseLayer.embedCols_mulVec {d c m : ℕ} (L : SparseLayer d m)
    (f : Fin d↪Fin c) (x : Word c) :
    (L.embedCols f).matrix.mulVec x = L.matrix.mulVec (x∘f) := by
  classical
  funext i
  simp only [Matrix.mulVec,dotProduct,Function.comp_apply]
  symm
  calc
    _ = ∑ j∈univ.map f, (L.embedCols f).matrix i j*x j := by
      rw [Finset.sum_map]
      simp only [SparseLayer.embedCols_matrix_inside]
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      simp [L.embedCols_matrix_outside f i j (by simpa using hj)]

theorem SparseMap.embedCols_mulVec {d c m : ℕ} (A : SparseMap d m)
    (f : Fin d↪Fin c) (x : Word c) :
    (A.embedCols f).matrix.mulVec x = A.matrix.mulVec (x∘f) := by
  induction A with
  | nil => simp [SparseMap.embedCols,SparseMap.matrix]
  | cons L A ih =>
    change ((L.embedCols f).matrix+(SparseMap.embedCols A f).matrix).mulVec x =
      (L.matrix+SparseMap.matrix A).mulVec (x∘f)
    rw [Matrix.add_mulVec,Matrix.add_mulVec,SparseLayer.embedCols_mulVec,ih]

end TruthMines.Results.LinearQuantumGV
