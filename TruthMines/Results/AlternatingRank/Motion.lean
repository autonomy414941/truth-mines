module

public import TruthMines.Results.AlternatingRank.Gram
public import TruthMines.Results.AlternatingRank.Tangent

/-!
Moving an anchor along a radical vector. At a maximum-rank tuple, any
one-anchor variation vanishes on two radical vectors. Symmetry moves
the variation to a free slot, so a change along the radical preserves
the entire radical at some nonzero parameter.
-/

@[expose] public section

open Matrix

namespace TruthMines.AlternatingRank

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

def Best (f : Bits ι → K) (l : List (ι → K)) : Prop :=
  ∀ s : List (ι → K), s.length = l.length → (gram f s).rank ≤ (gram f l).rank

theorem exists_best (f : Bits ι → K) (k : ℕ) :
    ∃ l : List (ι → K), l.length = k ∧ Best f l := by
  let S := {r : ℕ | ∃ l : List (ι → K), l.length = k ∧ (gram f l).rank = r}
  have hs : S.Nonempty :=
    ⟨_, List.replicate k 0, List.length_replicate, rfl⟩
  have hb : BddAbove S := by
    refine ⟨Fintype.card ι, ?_⟩
    rintro r ⟨l,_,rfl⟩
    exact Matrix.rank_le_card_width _
  obtain ⟨l,hl,hr⟩ := Nat.sSup_mem hs hb
  refine ⟨l,hl, fun s he => ?_⟩
  rw [hr]
  exact le_csSup hb ⟨s, he.trans hl, rfl⟩

theorem Best.perm {f : Bits ι → K} {l l' : List (ι → K)} (h : Best f l)
    (e : List.Perm l l') : Best f l' := by
  intro s hs
  rw [← gram_perm f e]
  exact h _ (hs.trans e.length_eq.symm)

variable [Infinite K]

theorem radical_pair {f : Bits ι → K} {a : ι → K} {l : List (ι → K)}
    (h : Best f (a::l)) (v u w : ι → K)
    (hu : gram f (a::l) *ᵥ u = 0) (hw : gram f (a::l) *ᵥ w = 0) :
    u ⬝ᵥ gram f (v::l) *ᵥ w = 0 := by
  have hr (t : K) : (gram f (a::l) + t • gram f (v::l)).rank ≤ (gram f (a::l)).rank := by
    rw [← gram_smul, ← gram_add]
    exact h _ rfl
  obtain ⟨z,hz⟩ := rank_tangent _ _ hr w hw
  rw [← hz, mulVecLin_apply, dotProduct_mulVec, ← Matrix.mulVec_transpose,
    gram_symm, hu, zero_dotProduct]

theorem radical_change {f : Bits ι → K} {a : ι → K} {l : List (ι → K)}
    (h : Best f (a::l)) (u w : ι → K)
    (hu : gram f (a::l) *ᵥ u = 0) (hw : gram f (a::l) *ᵥ w = 0) :
    gram f (u::l) *ᵥ w = 0 := by
  funext i
  have ht := radical_pair h (Pi.single i 1) u w hu hw
  rw [gram_rotate, single_dotProduct, one_mul] at ht
  exact ht

theorem move {f : Bits ι → K} {a : ι → K} {l : List (ι → K)}
    (h : Best f (a::l)) (u : ι → K) (hu : gram f (a::l) *ᵥ u = 0) :
    ∃ t : K, t ≠ 0 ∧ Best f ((a + t • u)::l) ∧
      ∀ w, gram f (a::l) *ᵥ w = 0 → gram f ((a + t • u)::l) *ᵥ w = 0 := by
  obtain ⟨t,ht,hr⟩ := rank_step (gram f (a::l)) (gram f (u::l))
  refine ⟨t, ht, ?_, ?_⟩
  · intro s hs
    rw [gram_add, gram_smul]
    exact (h s hs).trans hr
  · intro w hw
    rw [gram_add, gram_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
      hw, radical_change h u w hu hw, smul_zero, add_zero]

end TruthMines.AlternatingRank
