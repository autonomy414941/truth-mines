module

public import TruthMines.Results.ReadableSwap.Cover

/-!
# Workers reserved for a cell and its cofaces

We keep the first writers of each address separate from eligible
runners. At dimension d take writer number d for each covered slot,
and the d-th batch of runners. Both lists are zero-based. The k
extra positions in the writer lists protect against rank increases
as a cell is cut down.
-/

@[expose] public section

namespace TruthMines.Results.ReadableSwap

open Finset Function
open TruthMines.Core.Distributed.ExecutionCells (Box)
open TruthMines.Core.Distributed.ExecutionCells.Space (Disk)

variable {P A V S D : Type} [Fintype P] [LinearOrder P]
  [DecidableEq A] [DecidableEq S] [DecidableEq D]
  {M : Model P A V S D} {B : Box P D} {x y : Cell P A V S D}
  {i p : P} {a : A} {s t : Local D S} {c : Cut P D S} {k n : ℕ}

variable [Fintype A] {J : Finset A} {l d : ℕ}

noncomputable def eligible (M : Model P A V S D) (x : Cell P A V S D) (l : ℕ) :=
  (unavailable x ∪ univ.biUnion (fun a => band (writers M x a) 0 l))ᶜ

omit [DecidableEq S] [DecidableEq A] [DecidableEq D] in
theorem mem_eligible : i ∈ eligible M x l ↔ (∃ b, Fixed x i b) ∧
    ∀ a, i ∈ writers M x a → l ≤ rank (writers M x a) i := by
  simp only [eligible,mem_compl,mem_union,mem_unavailable,mem_biUnion,mem_univ,true_and,
    mem_band,Nat.zero_le,not_or,not_forall,not_not,not_exists,not_and,not_lt]

theorem eligible_cut (M : Model P A V S D) (hc : c ∈ x.cuts univ) (l : ℕ) :
    eligible M x l ⊆ eligible M (x.cut c) l := by
  intro i hi
  obtain ⟨⟨b,hb⟩,he⟩ := mem_eligible.mp hi
  refine mem_eligible.mpr ⟨⟨_,hb.cut hc⟩,fun a ha => ?_⟩
  have hn : i ≠ c.1 := by
    rintro rfl
    have := (Disk.mem_cuts.mp hc).2.1
    unfold Fixed at hb
    simp [hb] at this
  have hw := (mem_insert.mp (writers_gain M hc a ha)).resolve_left hn
  exact (he _ hw).trans (rank_mono (writers_cut _ hc _) i)

def width (k n : ℕ) := quota k (n+1) + k

omit [DecidableEq S] [DecidableEq A] [DecidableEq D] in
theorem eligible_size (hs : n + 1 ≤ Fintype.card A + 1)
    (ht : threshold k (Fintype.card A) ≤ Fintype.card P)
    (hb : (unavailable x).card ≤ budget k (Fintype.card A) (n+1)) :
    (k+1) * batch k (Fintype.card A) ≤ (eligible M x (width k n)).card := by
  have hu : (univ.biUnion (fun a => band (writers M x a) 0 (width k n))).card ≤
      Fintype.card A * (quota k (Fintype.card A + 1) + k) := by
    rw [← card_univ (α := A)] at *
    refine union_bound fun a _ => le_trans (band_le ..) ?_
    have := quota_mono (k := k) hs
    unfold width
    omega
  unfold threshold at ht
  have he := card_union_le (unavailable x)
    (univ.biUnion (fun a => band (writers M x a) 0 (width k n)))
  have ht' := hb.trans (budget_max ..)
  rw [eligible,card_compl]
  omega

/-- At the start of the correction take t = d, at its end take t = d+1. -/
def Guard (M : Model P A V S D) (k n : ℕ) (J : Finset A)
    (x : Cell P A V S D) (t : ℕ) (i : P) :=
  (∃ a ∈ J, i ∈ writers M x a ∧ t ≤ rank (writers M x a) i ∧
    rank (writers M x a) i + x.dim univ < width k n) ∨
  (i ∈ eligible M x (width k n) ∧
    t * batch k (Fintype.card A) ≤ rank (eligible M x (width k n)) i)

def Keeps (x y : Cell P A V S D) (T : P → Prop) :=
  ∀ i, T i → ∀ b, Fixed x i b → Fixed y i b

omit [DecidableEq S] [DecidableEq A] [DecidableEq D] in
theorem Guard.mono {e : ℕ} (h : Guard M k n J x d i) (he : e ≤ d) :
    Guard M k n J x e i := by
  rcases h with ⟨a,ha,hi,hl,hr⟩ | ⟨hi,hl⟩
  · exact .inl ⟨a,ha,hi,he.trans hl,hr⟩
  exact .inr ⟨hi,(Nat.mul_le_mul_right _ he).trans hl⟩

theorem Guard.cut (h : Guard M k n J x (x.dim univ) i) (hc : c ∈ x.cuts univ) :
    Guard M k n J (x.cut c) ((x.cut c).dim univ+1) i := by
  rw [Disk.dim_cut hc]
  rcases h with ⟨a,ha,hi,hl,hr⟩ | ⟨hi,hl⟩
  · refine .inl ⟨a,ha,writers_cut M hc a hi,hl.trans (rank_mono (writers_cut _ hc _) _),?_⟩
    have := rank_step (writers_gain M hc a) i
    have := Disk.dim_cut hc
    omega
  exact .inr ⟨eligible_cut M hc _ hi,hl.trans (rank_mono (eligible_cut _ hc _) _)⟩

noncomputable def runners (M : Model P A V S D) (k n : ℕ) (x : Cell P A V S D) :=
  band (eligible M x (width k n))
    (x.dim univ * batch k (Fintype.card A)) ((x.dim univ+1) * batch k (Fintype.card A))

omit [DecidableEq S] [DecidableEq A] [DecidableEq D] in
theorem runners_size (hs : n + 1 ≤ Fintype.card A + 1)
    (ht : threshold k (Fintype.card A) ≤ Fintype.card P)
    (hb : (unavailable x).card ≤ budget k (Fintype.card A) (n+1))
    (hd : x.dim univ ≤ k) :
    (runners M k n x).card = batch k (Fintype.card A) := by
  unfold runners
  rw [card_band ((Nat.mul_le_mul_right _ (Nat.add_le_add_right hd 1)).trans
    (eligible_size hs ht hb)),Nat.add_mul,one_mul,Nat.add_sub_cancel_left]

omit [DecidableEq S] [DecidableEq A] [DecidableEq D] in
theorem runner (hi : i ∈ runners M k n x) (J : Finset A) :
    (∃ b, Fixed x i b) ∧ Guard M k n J x (x.dim univ) i ∧
      ¬ Guard M k n J x (x.dim univ+1) i := by
  obtain ⟨he,hl,hu⟩ := mem_band.mp hi
  obtain ⟨hf,hr⟩ := mem_eligible.mp he
  refine ⟨hf,.inr ⟨he,hl⟩,?_⟩
  rintro (⟨a,_,ha,_,hh⟩|⟨_,hh⟩)
  · have := hr _ ha
    omega
  exact (not_le.mpr hu) hh

omit [DecidableEq S] [DecidableEq A] [DecidableEq D] in
theorem Layer.mask (h : Layer M k n J x) (hd : x.dim univ ≤ k) (ha : a ∈ J) :
    ∃ i, Ready M x i a ∧ Guard M k n J x (x.dim univ) i ∧
      ¬ Guard M k n J x (x.dim univ+1) i ∧ i ∉ runners M k n x := by
  have hx : x.dim univ < quota k (n+1) := by rw [quota_succ]; omega
  obtain ⟨i,hi,he⟩ := rank_exists (lt_of_lt_of_le hx (mem_covered.mp (h.here ▸ ha)))
  have hr : rank (writers M x a) i + x.dim univ < width k n := by unfold width; omega
  have hn : i ∉ eligible M x (width k n) := by
    intro hm
    have := (mem_eligible.mp hm).2 a hi
    omega
  refine ⟨i,mem_writers.mp hi,.inl ⟨a,ha,hi,he.ge,hr⟩,?_,fun hm => hn (mem_band.mp hm).1⟩
  rintro (⟨a',_,ha',hl,_⟩|⟨he',_⟩)
  · cases (mem_writers.mp hi).unique (mem_writers.mp ha')
    omega
  exact hn he'

omit [DecidableEq S] [DecidableEq A] [DecidableEq D] in
theorem Layer.keep (h : Layer M k n J x) (hd : x.dim univ ≤ k)
    (hk : Keeps x y (Guard M k n J x (x.dim univ+1))) :
    J ⊆ covered M y (quota k n) := by
  intro a ha
  have hm : quota k (n+1) ≤ (writers M x a).card := mem_covered.mp (h.here ▸ ha)
  have he : band (writers M x a) (x.dim univ+1) (quota k (n+1)) ⊆ writers M y a := by
    intro i hi
    obtain ⟨hi,hl,hu⟩ := mem_band.mp hi
    obtain ⟨b,hb,hr⟩ := mem_writers.mp hi
    have g : Guard M k n J x (x.dim univ+1) i :=
      .inl ⟨a,ha,hi,hl,by unfold width; omega⟩
    exact mem_writers.mpr ⟨b,hk i g b hb,hr⟩
  apply mem_covered.mpr
  refine le_trans ?_ (card_le_card he)
  rw [card_band hm,quota_succ]
  omega

end TruthMines.Results.ReadableSwap
