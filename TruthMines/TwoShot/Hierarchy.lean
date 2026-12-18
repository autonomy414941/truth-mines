module

public import TruthMines.TwoShot.Decide

/-!
# A single-instance criterion and relative robustness for two shots
-/

@[expose] public section

namespace TruthMines.TwoShot

open Function

open scoped Classical
open Wire

variable {P : Type} {T : Object}

namespace Atlas

noncomputable def protocol (A : Atlas P T) : Protocol P (device P T) where
  mem := ⟨fun _ => A.x.start,fun _ => (.object,.blank),fun _ => []⟩
  code := algorithm A

theorem bounded (A : Atlas P T) (input : P → Bool) :
    (A.protocol.start input).Bound (2 + playing A) :=
  fun p => (algorithm_cost A p (input p)).short

theorem complete [Fintype P] (A : Atlas P T) (input : P → Bool) (l : List P) :
    ∃ d, (∃ q, input q = d) ∧ ∀ p y, ((A.protocol.start input).run l).pc p = .done y → y = d := by
  let c := A.protocol.start input
  obtain ⟨m,hm⟩ := Config.finish (Config.bound_run (A.bounded input) l)
  change ((c.run l).run m).Finished at hm
  rw [← Config.run_append] at hm
  choose out ho using hm
  let L := c.tape (l ++ m)
  have st : Start L := ⟨fun _ => rfl,fun _ => rfl⟩
  have init : cell L 0 = A.x.start := rfl
  have h : All L (allTags A) (fun p => algorithm A p (input p)) (fun _ => 0) (fun _ => L.len) out :=
    ⟨fun p _ => Config.did ho p,fun _ _ _ ht _ _ _ => ⟨trivial,Nat.zero_le _,ht.1⟩⟩
  obtain ⟨d,hv,hd⟩ := agreement st init h
  refine ⟨d,hv,?_⟩
  intro p y hp
  have he := ho p
  rw [Config.run_append,Config.retain hp] at he
  exact (Tree.done.inj he).trans (hd p)

theorem solves [Fintype P] (A : Atlas P T) : A.protocol.Solves := by
  refine ⟨⟨_,A.bounded⟩,fun u p i => (algorithm_cost A p (u p)).shots i,?_,?_⟩
  · intro u l i j d e hd he
    obtain ⟨y,_,hy⟩ := A.complete u l
    exact (hy i d hd).trans (hy j e he).symm
  · rintro u d ⟨l,p,hp⟩
    obtain ⟨y,hv,hy⟩ := A.complete u l
    rwa [hy p d hp]

end Atlas

/-- Binary consensus with two calls per process per instance, snapshots,
writes and one log per excluded process. The bank may mix arbitrary types. -/
def Solvable (P : Type) (C : Set Object) : Prop :=
  ∃ K : Kit, (∀ i, K.obj i ∈ C) ∧ ∃ M : Protocol P K, M.Solves

/-- One instance, with the same register and proper-subset helper primitives. -/
def Single (P : Type) (T : Object) : Prop :=
  ∃ M : Protocol P (device P T), M.Solves

theorem Pass.sufficient [Fintype P] (h : Pass P T) : Single P T :=
  let ⟨A⟩ := h.atlas
  ⟨A.protocol,A.solves⟩

/-- The test depends only on the transition function of one type. -/
theorem single_iff [Fintype P] [Nontrivial P] : Single P T ↔ Pass P T := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨_,hp⟩ := h.necessary
    exact hp
  · exact Pass.sufficient

variable {C : Set Object}

/-- Necessity permits any number and mixture of instances. In the reverse
direction a bank consisting of just the witnessing instance suffices. -/
theorem criterion [Fintype P] [Nontrivial P] :
    Solvable P C ↔ ∃ T ∈ C, Pass P T := by
  constructor
  · rintro ⟨K,hK,_,h⟩
    obtain ⟨i,hi⟩ := h.necessary
    exact ⟨_,hK i,hi⟩
  · rintro ⟨T,ht,h⟩
    exact ⟨device P T,fun _ => ht,h.sufficient⟩

/-- Relative robustness at every finite number of processes at least two. -/
theorem robustness [Fintype P] [Nontrivial P] :
    Solvable P C ↔ ∃ T ∈ C, Single P T := by
  simp only [criterion,single_iff]

end TruthMines.TwoShot
