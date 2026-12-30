module

public import TruthMines.Results.BoundedCycleReset.Cycles
public import TruthMines.Core.Automata.LetterCycles.Flow
public import TruthMines.Core.Automata.Krylov

/-!
# A spanning family of short words

Only the numbers of transitions between pairs of cycles matter in
a rotation average. Select a basis of their matrices. This gives
positive total flow between every ordered pair of cycles at a cost
of at most r² words for r cycles, even with an infinite alphabet.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Automata.LetterCycles

namespace TruthMines.Results.BoundedCycleReset

variable {Q α ι : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {c : α} {X : ι → Finset Q} {m : ℕ} {u : Fin m → List α}

def matrix (A : Automaton Q α) (c : α) (X : ι → Finset Q) (w : List α)
    (ij : ι × ι) : ℚ := flow A c (X ij.1) (X ij.2) w

def total (A : Automaton Q α) (c : α) (X : ι → Finset Q) (u : Fin m → List α)
    (i j : ι) : ℕ := ∑ b, flow A c (X i) (X j) (u b)

variable [Fintype ι]

structure Spanning (A : Automaton Q α) (c : α) (X : ι → Finset Q)
    (u : Fin m → List α) : Prop where
  size : m ≤ Fintype.card ι ^ 2
  short : ∀ b, (u b).length ≤ Fintype.card Q
  spans : ∀ w : List α, w.length ≤ Fintype.card Q → matrix A c X w ∈
    Submodule.span ℚ (Set.range (matrix A c X ∘ u))

theorem spanning (A : Automaton Q α) (c : α) (X : ι → Finset Q) :
    ∃ (m : ℕ) (u : Fin m → List α), Spanning A c X u := by
  classical
  let I := {w : List α // w.length ≤ Fintype.card Q}
  let v : I → ι × ι → ℚ := fun w => matrix A c X w.val
  obtain ⟨κ,a,_,hs,hl⟩ := exists_linearIndependent' ℚ v
  let : Finite κ := hl.finite
  let : Fintype κ := Fintype.ofFinite κ
  let e := (Fintype.equivFin κ).symm
  let u := fun b => (a (e b)).val
  have he : Set.range (matrix A c X ∘ u) = Set.range (v ∘ a) := by
    ext z
    constructor
    · rintro ⟨b,rfl⟩
      exact ⟨e b,rfl⟩
    rintro ⟨b,rfl⟩
    obtain ⟨i,rfl⟩ := e.surjective b
    exact ⟨i,rfl⟩
  refine ⟨_,u,?_,fun b => (a (e b)).property,?_⟩
  · simpa only [Module.finrank_pi,Fintype.card_prod,sq] using hl.fintype_card_le_finrank
  intro w hw
  rw [he,hs]
  exact Submodule.subset_span ⟨⟨w,hw⟩,rfl⟩

lemma Spanning.zero (S : Spanning A c X u) (f : (ι × ι → ℚ) → ℚ)
    (h0 : f 0 = 0) (hadd : ∀ v w, f (v+w) = f v + f w)
    (hsmul : ∀ (r : ℚ) v, f (r • v) = r * f v)
    (hz : ∀ b, f (matrix A c X (u b)) = 0) (w : List α)
    (hw : w.length ≤ Fintype.card Q) : f (matrix A c X w) = 0 := by
  have he := S.spans w hw
  generalize matrix A c X w = z at he ⊢
  induction he using Submodule.span_induction with
  | mem v hv => obtain ⟨b,rfl⟩ := hv; exact hz b
  | zero => exact h0
  | add v w _ _ hv hw => rw [hadd,hv,hw,add_zero]
  | smul a v _ hv => rw [hsmul,hv,mul_zero]

lemma Spanning.positive (S : Spanning A c X u) (H : Decomposition A c X)
    (hc : A.IsStronglyConnected) (i j : ι) :
    0 < total A c X u i j := by
  obtain ⟨x,hx⟩ := (H.cycle i).nonempty
  obtain ⟨y,hy⟩ := (H.cycle j).nonempty
  obtain ⟨w,hw,he⟩ := A.exists_word_le_pred_card hc x y
  have hp : 0 < flow A c (X i) (X j) w := by
    refine card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,?_⟩⟩
    unfold land
    rw [he]
    exact (H.cycle j).turn_mem hy _
  by_contra! h
  have hn (b) : matrix A c X (u b) (i,j) = 0 := by
    have hl : flow A c (X i) (X j) (u b) ≤ total A c X u i j :=
      single_le_sum (f := fun b => flow A c (X i) (X j) (u b))
        (fun _ _ => Nat.zero_le _) (mem_univ b)
    change (flow A c (X i) (X j) (u b) : ℚ) = 0
    exact_mod_cast Nat.eq_zero_of_le_zero (hl.trans h)
  have hz := S.zero (fun v => v (i,j)) rfl (fun _ _ => rfl) (fun _ _ => rfl)
    hn w (hw.trans (Nat.pred_le _))
  change (flow A c (X i) (X j) w : ℚ) = 0 at hz
  exact hp.ne' (by exact_mod_cast hz)

end TruthMines.Results.BoundedCycleReset
