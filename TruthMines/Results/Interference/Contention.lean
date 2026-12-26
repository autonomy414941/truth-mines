module

public import TruthMines.Results.Interference.Critical
public import TruthMines.Results.Interference.Dominate

/-!
# Simultaneous conflicts in a single reachable configuration

The critical state and its matching are chosen together. Every
unexcluded process is poised for an operation conflicting with some
endpoint. The set of events at this state is finite even if the
alphabet of possible operations is infinite.
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset Function

open Graph

variable {P D S U V : Type} [Fintype P] [DecidableEq P] [Fintype D] [DecidableEq U]
  {M : Protocol P D S U V} {R : Plan M} {k : ℕ}
  {x : State P D S V} {i j : P × U}

def compatible (R : Plan M) (x : State P D S V) (i j : P × U) :=
  i = j ∨ R.compat x.mem i j

omit [Fintype P] [Fintype D] [DecidableEq U] [DecidableEq P] in
theorem compatible_law (R : Plan M) (x : State P D S V) :
    GraphLaw (compatible R x) :=
  ⟨fun _ => .inl rfl,fun h => h.imp Eq.symm R.symm⟩

omit [Fintype D] [DecidableEq U] [DecidableEq P] in
private theorem poised_finset (M : Protocol P D S U V) (x : State P D S V) (X : Finset P) :
    ∃ A : Finset (P × U), ∀ e, e ∈ A ↔ M.Poised x e ∧ e.1 ∉ X := by
  let T := {e : P × U | M.Poised x e ∧ e.1 ∉ X}
  have fin : T.Finite := Set.Finite.of_injOn (f := Prod.fst) (fun _ _ => Set.mem_univ _)
    (fun _ he _ hb h => he.1.unique hb.1 h) Set.finite_univ
  exact ⟨fin.toFinset,fun _ => fin.mem_toFinset⟩

omit [Fintype P] [Fintype D] [DecidableEq P] [DecidableEq U] in
private theorem complex_eq {A : Finset (P × U)} {X : Finset P}
    (h : ∀ e, e ∈ A ↔ M.Poised x e ∧ e.1 ∉ X) :
    Complex R x X = Clique A (compatible R x) := by
  funext s
  apply propext
  constructor
  · intro hs
    refine ⟨fun e he => (h e).mpr (hs.1 e he),?_⟩
    intro i hi j hj
    by_cases ne : i = j
    · exact .inl ne
    exact .inr (hs.2 i hi j hj ne)
  exact fun hs => ⟨fun e he => (h e).mp (hs.1 he),
    fun i hi j hj ne => (hs.2 i hi j hj).resolve_left ne⟩

omit [Fintype P] [Fintype D] [DecidableEq U] in
theorem Protocol.Team.card {A : Finset (P × U)} (h : M.Team x A) :
    (A.image Prod.fst).card = A.card :=
  card_image_of_injOn (fun i hi j hj e => (h i hi).unique (h j hj) e)

theorem contention {r : ℕ} (cost : Budget R r) (hs : M.Safe k) (live : M.WaitFree)
    (many : k < Fintype.card D) :
    ∃ x A Z, M.Reach x ∧ M.Team x A ∧ Z.card ≤ k ∧
      Fintype.card P + r*Z.card ≤ A.card + r*k ∧
      Cover A (compatible R x) Z.card Z := by
  obtain ⟨x,X,s,hr,hf,ha,hole⟩ := critical cost hs live many
  obtain ⟨A,hA⟩ := poised_finset M x X
  have team : M.Team x A := fun e he => ((hA e).mp he).1
  have eq : A.image Prod.fst = univ \ X := by
    ext p
    rw [mem_sdiff,mem_image]
    constructor
    · rintro ⟨e,he,rfl⟩
      exact ⟨mem_univ _,((hA e).mp he).2⟩
    intro hp
    obtain ⟨u,hu⟩ := ha _ hp.2
    exact ⟨(p,u),(hA _).mpr ⟨hu,hp.2⟩,rfl⟩
  have total : A.card + X.card = Fintype.card P := by
    rw [← team.card,eq,card_sdiff_add_card_eq_card (subset_univ _),card_univ]
  rw [complex_eq hA] at hole
  obtain ⟨Z,hZ⟩ := dominate (compatible_law R x) hole
  refine ⟨x,A,Z,hr,team,?_,?_,?_⟩
  · rw [hZ.size]
    exact Nat.le_of_mul_le_mul_left ((Nat.le_add_left _ _).trans hf) cost.1
  · rw [hZ.size]; omega
  exact hZ.size.symm ▸ hZ

end TruthMines.Results.Interference
