module

public import TruthMines.Results.MultiTrace.Swaps
public import TruthMines.Results.MultiTrace.Cut

/-!
# Which live columns can be first?
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real LargeAlphabetDeletion

variable {t : ℕ} {a b : Mark t} {s : Skeleton t} {w : Frames t}

/-- The selected heads must always agree. Some coloring must mark them
with zero while avoiding zero in all other rows. -/
def candidate (s : Skeleton t) (a : Mark t) : Prop :=
  a ≠ blank t ∧
  (∀ y ∈ s, ∃ c, ∀ i, a i = true → (y i).head? = some c) ∧
  (∃ y ∈ s, ∀ i, if a i then (y i).head? = some 0 else 0 ∉ y i)

lemma candidate_first (ha : a ≠ blank t) (w : Frames t) :
    candidate (shape (a::w)) a := by
  refine ⟨ha,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    cases x with
    | nil => simp at hx
    | cons c x => exact ⟨c,fun i hi => by simp [read,put,front,hi]⟩
  let x := List.replicate w.length (1:ℕ)
  refine ⟨_,⟨0::x,by simp [x],rfl⟩,fun i => ?_⟩
  cases hi : a i
  · simp only [read,put,front,hi,Bool.false_eq_true,ite_false]
    exact fun h => by simpa [x] using read_mem h
  simp [read,put,front,hi]

lemma candidate_sub (ha : candidate s a) (hb : candidate s b)
    {i : Fin t} (hi : a i = true) (hj : b i = true) :
    ∀ j, a j = true → b j = true := by
  obtain ⟨y,hy,he⟩ := hb.2.2
  obtain ⟨c,hc⟩ := ha.2.1 y hy
  have hh := he i
  rw [ite_eq_left hj,hc i hi,Option.some.injEq] at hh
  subst c
  intro j hj
  cases h : b j
  · have hn := he j
    rw [h,ite_eq_right (by decide : false ≠ true)] at hn
    have hu := hc j hj
    cases hv : y j with
    | nil => simp [hv] at hu
    | cons u v => simp [hv] at hu; simp [hv,hu] at hn
  rfl

lemma candidate_apart (ha : candidate s a) (hb : candidate s b) (h : a ≠ b) :
    apart a b := by
  intro i hi
  apply Bool.eq_false_iff.mpr
  intro hj
  apply h
  funext j
  have hu := candidate_sub ha hb hi hj j
  have hv := candidate_sub hb ha hj hi j
  cases ha' : a j <;> cases hb' : b j <;> simp [ha',hb'] at hu hv ⊢

lemma candidate_tail (ha : candidate (shape (b::w)) a) (he : apart a b) :
    candidate (shape w) a := by
  refine ⟨ha.1,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨c,hc⟩ := ha.2.1 _ ⟨0::x,by simp [hx],rfl⟩
    refine ⟨c, fun i hi => ?_⟩
    simpa [read,put,front,he i hi] using hc i hi
  obtain ⟨_,⟨x,hx,rfl⟩,hy⟩ := ha.2.2
  cases x with
  | nil => simp at hx
  | cons c x =>
    refine ⟨_,⟨x,by simpa using hx,rfl⟩,fun i => ?_⟩
    have hu := hy i
    cases hi : a i
    · cases hj : b i <;> simp [hi,hj,read,put,front] at hu ⊢
      · exact hu
      exact hu.2
    simpa [hi,he i hi,read,put,front] using hu

lemma candidate_step (h : candidate (shape (b::w)) a) :
    a = b ∨ (apart a b ∧ candidate (shape w) a) := by
  by_cases hb : b = blank t
  · subst b
    rw [shape_blank] at h
    exact .inr ⟨fun _ _ => rfl,h⟩
  by_cases he : a = b
  · exact .inl he
  have hd := candidate_apart h (candidate_first hb w) he
  exact .inr ⟨hd,candidate_tail h hd⟩

lemma candidate_nil (a : Mark t) : ¬candidate (shape []) a := by
  rintro ⟨ha,_,_,⟨x,hx,rfl⟩,hy⟩
  apply ha
  funext i
  exact Bool.eq_false_iff.mpr fun h => by simpa [h,read] using hy i

end

end TruthMines.Results.MultiTrace
