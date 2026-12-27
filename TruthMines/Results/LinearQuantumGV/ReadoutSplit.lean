module
public import TruthMines.Results.LinearQuantumGV.SparseWire
public import TruthMines.Results.LinearQuantumGV.WeightCounting
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset Matrix

/-- Pull back the source coordinates of a matching along an injective
coordinate selection. -/
noncomputable def SparseLayer.selectCols {d c m : ℕ} (L : SparseLayer d m)
    (f : Fin c↪Fin d) : SparseLayer c m := by
  classical
  refine ⟨univ.filter (fun a => (a.1,f a.2)∈L.edges),?_,?_⟩
  · intro a ha b hb h
    have hh := L.row_unique _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hb).2 h
    exact Prod.ext h (f.injective (congrArg Prod.snd hh))
  · intro a ha b hb h
    have hh := L.col_unique _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hb).2 (congrArg f h)
    exact Prod.ext (congrArg (fun q : Fin m×Fin d => q.1) hh) h

noncomputable def SparseMap.selectCols {d c m : ℕ} (R : SparseMap d m)
    (f : Fin c↪Fin d) : SparseMap c m := R.map (fun L => L.selectCols f)

theorem SparseMap.selectCols_depth {d c m : ℕ} (R : SparseMap d m)
    (f : Fin c↪Fin d) : (R.selectCols f).depth=R.depth := by
  simp [SparseMap.selectCols,SparseMap.depth]

theorem SparseMap.selectCols_matrix {d c m : ℕ} (R : SparseMap d m)
    (f : Fin c↪Fin d) (i : Fin m) (j : Fin c) :
    (R.selectCols f).matrix i j=R.matrix i (f j) := by
  induction R with
  | nil => rfl
  | cons L R ih =>
    change (L.selectCols f).matrix i j + (SparseMap.selectCols R f).matrix i j =
      L.matrix i (f j)+(SparseMap.matrix R) i (f j)
    rw [ih]
    simp [SparseLayer.selectCols,SparseLayer.matrix]

def leftCol (a b : ℕ) : Fin a↪Fin (a+b) := ⟨Fin.castAdd b,Fin.castAdd_injective a b⟩

def rightCol (a b : ℕ) : Fin b↪Fin (a+b) := ⟨Fin.natAdd a,Fin.natAdd_injective b a⟩

theorem leftCol_apply {a b : ℕ} (i : Fin a) :
    leftCol a b i=Fin.castAdd b i := rfl

theorem rightCol_apply {a b : ℕ} (i : Fin b) :
    rightCol a b i=Fin.natAdd a i := rfl

theorem SparseMap.split_mulVec {a b m : ℕ} (R : SparseMap (a+b) m)
    (x : Word a) (y : Word b) :
    R.matrix.mulVec (Fin.append x y) =
      (R.selectCols (leftCol a b)).matrix.mulVec x+
      (R.selectCols (rightCol a b)).matrix.mulVec y := by
  funext i
  simp only [Matrix.mulVec,dotProduct,Pi.add_apply,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
    SparseMap.selectCols_matrix,leftCol_apply,rightCol_apply]

theorem hammingNorm_append {a b : ℕ} (x : Word a) (y : Word b) :
    hammingNorm (Fin.append x y)=hammingNorm x+hammingNorm y := by
  simp only [hammingNorm_sum_indicator,Fin.sum_univ_add,Fin.append_left,Fin.append_right]

theorem hammingNorm_pos_of_ne_zero {a : ℕ} (x : Word a) (hx : x≠0) :
    0<hammingNorm x := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩

end TruthMines.Results.LinearQuantumGV
