module

public import TruthMines.Results.MultiTrace.Cut

/-!
# Detecting a segment boundary from a common symbol
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real LargeAlphabetDeletion

variable {q t n : ℕ}

def window (m : ℕ) (v : Views t (Fin q)) : Finset (Fin q) :=
  univ.biUnion (fun i => ((v i).take m).toFinset)

def clean (u : Word q) (s : Finset (Fin q)) : Prop :=
  u.Nodup ∧ ∀ c ∈ u, c ∉ s

def visible (y : Views t (Fin q)) (k : ℕ) (c : Fin q) := ∀ i, c ∈ (y i).take k

def meet (y : Views t (Fin q)) := ∃ k c, visible y k c

open scoped Classical in
def first (y : Views t (Fin q)) (h : meet y) := Classical.choose (Nat.find_spec h)

lemma first_visible {y : Views t (Fin q)} {k : ℕ} (h : meet y)
    (hk : ∃ c, visible y k c) : visible y k (first y h) := by
  classical
  have he : visible y (Nat.find h) (first y h) := Classical.choose_spec (Nat.find_spec h)
  intro i
  exact (List.take_subset_take_left _ (Nat.find_min' h hk)) (he i)

lemma meets_last (u v : Views t (Fin q)) {c : Fin q} (hc : ∀ i, c ∈ u i) :
    ∃ b, visible (join u v) (univ.sup (fun i => (u i).length)) b := by
  refine ⟨c,fun i => ?_⟩
  have hi : (u i).length ≤ univ.sup (fun j => (u j).length) :=
    le_sup (f := fun j => (u j).length) (mem_univ i)
  simp [join,List.take_append,List.take_of_length_le hi,hc]

lemma first_shared (ht : 0 < t) (w : Frames t) (x : Word q) (v : Views t (Fin q))
    (h : meet (join (read w x) v)) (hc : ∃ c, ∀ i, c ∈ read w x i)
    (hcl : clean x (window x.length v)) :
    ∀ i, first (join (read w x) v) h ∈ read w x i := by
  let y := read w x
  let b := first (join y v) h
  let k := univ.sup (fun i => (y i).length)
  obtain ⟨c,hc⟩ := hc
  have hv : visible (join y v) k b := first_visible h (meets_last y v hc)
  have hk : k ≤ x.length := Finset.sup_le fun i _ => read_length w x i
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i => (y i).length)
    ⟨⟨0,ht⟩,mem_univ _⟩
  have hh : k ≤ (y j).length := Finset.sup_le hj
  have hx : b ∈ x := by
    have hu := hv j
    rw [join,List.take_append_of_le_length hh] at hu
    exact read_mem (List.mem_of_mem_take hu)
  intro i
  have hu := hv i
  rw [join,List.take_append,List.mem_append] at hu
  rcases hu with hu|hu
  · exact List.mem_of_mem_take hu
  exfalso
  apply hcl.2 b hx
  exact mem_biUnion.mpr ⟨i,mem_univ _,List.mem_toFinset.mpr
    (List.take_subset_take_left _ (by omega : k - (y i).length ≤ x.length) hu)⟩

abbrev Step (t q : ℕ) := Skeleton t × Views t (Fin q)

open scoped Classical in
def detect (y : Views t (Fin q)) : Step t q :=
  if h : meet y then
    let l (i : Fin t) := (y i).idxOf (first y h) + 1
    (infer (before l y), after l y)
  else (infer y, fun _ => [])

lemma detect_correct (ht : 0 < t) (a b : Frames t) (ha : Cut a b) (x z : Word q)
    (hx : x.length = a.length) (hcl : clean x (window x.length (read b z))) :
    detect (join (read a x) (read b z)) = (shape a,read b z) := by
  classical
  rcases ha with ⟨ha,rfl⟩|⟨l,hl,rfl⟩
  · have he : join (read a x) (read ([] : Frames t) z) = read a x := by
      funext i
      simp [join,read]
    have hn : ¬meet (read a x) := by
      rintro ⟨k,c,hc⟩
      exact ha (shared (c := c) hcl.1 ht (fun i => List.mem_of_mem_take (hc i)))
    rw [he,detect,dite_eq_right hn,infer_correct _ _ hcl.1 hx.symm]
    rfl
  have hex : ∃ u c, x = u ++ [c] := by
    cases x using List.reverseRec with
    | nil => simp at hx
    | append_singleton u c => exact ⟨u,c,rfl⟩
  obtain ⟨u,c,rfl⟩ := hex
  obtain ⟨hu,_,hd⟩ := List.nodup_append.mp hcl.1
  have he : l.length = u.length := by simpa using hx.symm
  let y := read (l++[full t]) (u++[c])
  let v := read b z
  have hy (i : Fin t) : y i = read l u i ++ [c] := at_full l u he c i
  have hc (i : Fin t) : c ∈ y i := by simp [hy]
  have hm : meet (join y v) := ⟨_,meets_last y v hc⟩
  have hf : first (join y v) hm = c := by
    by_contra hn
    have hh := first_shared ht _ _ v hm ⟨c,hc⟩ hcl
    apply hl (shared (c := first (join y v) hm) hu ht ?_)
    intro i
    have hb : first (join y v) hm ∈ y i := hh i
    simpa [hy i,hn] using hb
  have hw (i : Fin t) : (join y v i).idxOf (first (join y v) hm) + 1 = (y i).length := by
    have hne : c ∉ read l u i := fun h => hd c (read_mem h) c (by simp) rfl
    rw [hf,join,List.idxOf_append_of_mem (hc i),hy,List.idxOf_append_of_notMem hne]
    simp
  change detect (join y v) = _
  rw [detect,dite_eq_left hm]
  dsimp only
  rw [before_join hw,after_join hw]
  exact Prod.ext (infer_correct _ _ hcl.1 hx.symm) rfl

end

end TruthMines.Results.MultiTrace
