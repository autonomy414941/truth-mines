module
public import TruthMines.Results.LinearQuantumGV.BalancedSampling

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset Matrix

/-- Number of earlier rows using the same source coordinate. -/
def fiberPrefix {d m : ℕ} (f : Fin m → Fin d) (i : Fin m) : Finset (Fin m) :=
  univ.filter fun j => j < i ∧ f j=f i

theorem fiberPrefix_card_lt {d m B : ℕ} (f : Fin m → Fin d)
    (hf : ∀ a, (univ.filter fun j => f j=a).card ≤ B) (i : Fin m) :
    (fiberPrefix f i).card < B := by
  have h : fiberPrefix f i ⊂ (univ.filter fun j => f j=f i) := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_,?_⟩
    · intro j hj
      simp [fiberPrefix] at hj
      simp [hj.2]
    · intro h
      have hi : i ∈ (univ.filter fun j => f j=f i) := by simp
      rw [← h] at hi
      simpa [fiberPrefix] using hi
  exact (Finset.card_lt_card h).trans_le (hf (f i))

theorem fiberPrefix_card_strict {d m : ℕ} (f : Fin m → Fin d)
    {i j : Fin m} (hij : i<j) (hf : f i=f j) :
    (fiberPrefix f i).card < (fiberPrefix f j).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_,?_⟩
  · intro a ha
    simp [fiberPrefix] at ha
    simp [fiberPrefix,ha.1.trans hij,ha.2.trans hf]
  · intro h
    have hi : i ∈ fiberPrefix f j := by simp [fiberPrefix,hij,hf]
    rw [← h] at hi
    simpa [fiberPrefix] using hi

noncomputable def fiberColor {d m B : ℕ} (f : Fin m → Fin d)
    (hf : ∀ a, (univ.filter fun j => f j=a).card ≤ B) (i : Fin m) : Fin B :=
  ⟨(fiberPrefix f i).card, fiberPrefix_card_lt f hf i⟩

theorem fiberColor_inj_on_fiber {d m B : ℕ} (f : Fin m → Fin d)
    (hf : ∀ a, (univ.filter fun j => f j=a).card ≤ B) {i j : Fin m}
    (he : f i=f j) (hc : fiberColor f hf i = fiberColor f hf j) : i=j := by
  by_contra h
  have hh := congrArg Fin.val hc
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact (ne_of_lt (fiberPrefix_card_strict f hlt he)) hh
  · exact (ne_of_gt (fiberPrefix_card_strict f hlt he.symm)) hh

/-- Single sampling map with an optional binary coefficient in each row,
partitioned into matchings by the bounded fiber color. -/
noncomputable def sampledLayer {d m B : ℕ} (f : Fin m → Fin d)
    (hf : ∀ a, (univ.filter fun j => f j=a).card ≤ B)
    (w : Word m) (c : Fin B) : SparseLayer d m where
  edges := (univ.filter fun i => w i=1 ∧ fiberColor f hf i=c).image fun i => (i,f i)
  row_unique := by
    intro e he g hg h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hg
    exact congrArg (fun i => (i,f i)) h
  col_unique := by
    intro e he g hg h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hg
    have hi' := ((Finset.mem_filter.mp hi).2).2
    have hj' := ((Finset.mem_filter.mp hj).2).2
    have heq := fiberColor_inj_on_fiber f hf (i:=i) (j:=j) h (hi'.trans hj'.symm)
    exact congrArg (fun i => (i,f i)) heq

theorem sampledLayer_mem {d m B : ℕ} (f : Fin m → Fin d)
    (hf : ∀ a, (univ.filter fun j => f j=a).card ≤ B)
    (w : Word m) (c : Fin B) (i : Fin m) (j : Fin d) :
    (i,j) ∈ (sampledLayer f hf w c).edges ↔ w i=1 ∧ fiberColor f hf i=c ∧ f i=j := by
  classical
  simp [sampledLayer,Finset.mem_image,Prod.ext_iff,and_assoc]

noncomputable def sampledSparseMap {d m B : ℕ} (f : Fin m → Fin d)
    (hf : ∀ a, (univ.filter fun j => f j=a).card ≤ B) (w : Word m) : SparseMap d m :=
  List.ofFn (sampledLayer f hf w)

theorem sampledSparseMap_depth {d m B : ℕ} (f : Fin m → Fin d)
    (hf : ∀ a, (univ.filter fun j => f j=a).card ≤ B) (w : Word m) :
    (sampledSparseMap f hf w).depth = B := by simp [sampledSparseMap,SparseMap.depth]

theorem sampledSparseMap_matrix {d m B : ℕ} (f : Fin m → Fin d)
    (hf : ∀ a, (univ.filter fun j => f j=a).card ≤ B) (w : Word m) :
    (sampledSparseMap f hf w).matrix = Matrix.of (fun i j => if f i=j then w i else 0) := by
  classical
  ext i j
  simp only [sampledSparseMap,SparseMap.matrix,List.map_ofFn,List.sum_ofFn,
    Matrix.sum_apply,Matrix.of_apply]
  change (∑ c : Fin B, (sampledLayer f hf w c).matrix i j) = _
  simp only [SparseLayer.matrix,Matrix.of_apply,sampledLayer_mem]
  by_cases h : f i=j
  · rcases bit_cases (w i) with hw | hw
    · simp [hw,show (0:Bit)≠1 by decide]
    · simp only [hw,h,true_and,and_true]
      rw [Finset.sum_eq_single (fiberColor f hf i)]
      · simp
      · intro c _ hc
        simp [Ne.symm hc]
      · simp
  · simp [h]

theorem sampledSparseMap_mulVec {d m B : ℕ} (f : Fin m → Fin d)
    (hf : ∀ a, (univ.filter fun j => f j=a).card ≤ B)
    (w : Word m) (x : Word d) :
    (sampledSparseMap f hf w).matrix.mulVec x = fun i => w i*x (f i) := by
  rw [sampledSparseMap_matrix]
  funext i
  simp only [Matrix.mulVec,Matrix.of_apply,dotProduct]
  rw [Finset.sum_eq_single (f i)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

end TruthMines.Results.LinearQuantumGV
