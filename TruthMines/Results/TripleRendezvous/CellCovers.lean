module

public import TruthMines.Results.TripleRendezvous.PairPrices
public import TruthMines.Core.Automata.SubsetReset.Avoidance

/-!
# Minimum-cost covers

Cover the state set by cells that can be merged in at most `B` letters.
Charge each nonempty cell the base price of one singleton plus its surcharge.
Pulling all cells back by the same word still covers the state set. We
can compare costs even when a new pair takes longer than `B` to merge,
since it then costs exactly as much as its two singletons.
-/

@[expose] public section

open TruthMines.Core.Automata Finset

open TruthMines.Core.Automata.SubsetReset

namespace TruthMines.Results.TripleRendezvous.Pricing

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {B D b T : ℕ}

namespace Prices

variable (p : Prices A B D b) {F : Finset Q}

/-- An empty cell incurs no cost. -/
noncomputable def cost (F : Finset Q) : ℚ :=
  if F = ∅ then 0 else 64 * Fintype.card Q + p.fee (time A F)

@[simp] lemma cost_empty : p.cost ∅ = 0 := by simp [cost]

lemma cost_of_nonempty (hF : F.Nonempty) :
    p.cost F = 64 * Fintype.card Q + p.fee (time A F) := by
  simp only [cost, ite_eq_right hF.ne_empty]

lemma cost_nonneg (F : Finset Q) : 0 ≤ p.cost F := by
  unfold cost
  split
  · exact le_rfl
  · exact add_nonneg (by positivity) (p.nonneg _)

lemma cost_base (hF : F.Nonempty) : 64 * (Fintype.card Q : ℚ) ≤ p.cost F := by
  rw [p.cost_of_nonempty hF]
  exact le_add_of_nonneg_right (p.nonneg _)

lemma cost_le (F : Finset Q) : p.cost F ≤ 128 * Fintype.card Q := by
  unfold cost
  split
  · positivity
  · linarith [p.bound (time A F)]

@[simp] lemma cost_singleton (x : Q) : p.cost {x} = 64 * Fintype.card Q := by
  rw [p.cost_of_nonempty (singleton_nonempty x), time_singleton, p.cheap (Nat.zero_le _), add_zero]

lemma cost_singles (F : Finset Q) :
    ∑ S ∈ F.image (fun y => {y}), p.cost S = (F.card : ℚ) * (64 * Fintype.card Q) := by
  rw [sum_image (by intro x _ y _ h; simpa using h)]
  simp

private lemma cost_union (C : Finset (Finset Q)) (g : Finset Q → Finset (Finset Q)) :
    ∑ S ∈ C.biUnion g, p.cost S ≤ ∑ F ∈ C, ∑ S ∈ g F, p.cost S := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert F C hF ih =>
    rw [biUnion_insert, sum_insert hF]
    refine le_trans ?_ (add_le_add le_rfl ih)
    have h := sum_union_inter (s₁ := g F) (s₂ := C.biUnion g) (f := p.cost)
    exact (le_add_of_nonneg_right (sum_nonneg fun S _ => p.cost_nonneg S)).trans h.le

end Prices

/-- Valid covers permit overlaps. The cost of the all-singleton cover
still bounds the number of cells in a minimizer by the number of states. -/
structure Cover (A : Automaton Q α) (B : ℕ) (C : Finset (Finset Q)) : Prop where
  covers : ∀ x : Q, ∃ F ∈ C, x ∈ F
  valid : ∀ F ∈ C, F.Nonempty ∧ time A F ≤ B

variable {C : Finset (Finset Q)}

structure Optimal (p : Prices A B D b) (C : Finset (Finset Q)) : Prop extends Cover A B C where
  minimal : ∀ C', Cover A B C' → ∑ F ∈ C, p.cost F ≤ ∑ F ∈ C', p.cost F

private lemma singles_cover (A : Automaton Q α) (B : ℕ) :
    Cover A B (univ.image fun x : Q => ({x} : Finset Q)) := by
  constructor
  · intro x
    exact ⟨{x}, mem_image.mpr ⟨x, mem_univ _, rfl⟩, mem_singleton_self x⟩
  · intro F hF
    obtain ⟨x, _, rfl⟩ := mem_image.mp hF
    exact ⟨singleton_nonempty _, (time_singleton _ _).le.trans (Nat.zero_le _)⟩

lemma exists_optimal (p : Prices A B D b) : ∃ C, Optimal p C := by
  classical
  let S := univ.filter (Cover A B)
  have hS : S.Nonempty :=
    ⟨_, mem_filter.mpr ⟨mem_univ _, singles_cover A B⟩⟩
  obtain ⟨C, hC, hmin⟩ := S.exists_min_image (fun C => ∑ F ∈ C, p.cost F) hS
  exact ⟨C, (mem_filter.mp hC).2, fun C' hc => hmin C' (mem_filter.mpr ⟨mem_univ _, hc⟩)⟩

namespace Optimal

variable {p : Prices A B D b} (opt : Optimal p C)
include opt

lemma card (hn : 0 < Fintype.card Q) : C.card ≤ Fintype.card Q := by
  have hmin := opt.minimal _ (singles_cover A B)
  rw [p.cost_singles, card_univ] at hmin
  have h := (sum_le_sum (s := C) (fun F hF => p.cost_base (opt.valid F hF).1)).trans hmin
  rw [sum_const, nsmul_eq_mul] at h
  exact Nat.cast_le.mp (le_of_mul_le_mul_right h (by positivity))

lemma small_pull (hs : A.IsSynchronizing) (h : NoTriple A T)
    {w : List α} (hw : B + w.length ≤ T) {F : Finset Q} (hF : F ∈ C) :
    (A.preimage F w).card ≤ 2 :=
  FiberBound.card_le (B := 2) h hs ((time_pull hs _ _).trans ((Nat.add_le_add_right (opt.valid F hF).2 _).trans hw))

/-- Split any inadmissible preimage into singletons. Empty preimages
contribute no new cells. -/
lemma pull_cost (hs : A.IsSynchronizing) (h : NoTriple A T)
    {w : List α} (hw : B + w.length ≤ T) :
    ∑ F ∈ C, p.cost F ≤ ∑ F ∈ C, p.cost (A.preimage F w) := by
  classical
  let pieces (F : Finset Q) :=
    let G := A.preimage F w
    if G.Nonempty ∧ time A G ≤ B then {G} else G.image (fun y => {y})
  have hv : Cover A B (C.biUnion pieces) := by
    constructor
    · intro x
      obtain ⟨F, hF, hx⟩ := opt.covers (A.eval x w)
      have hx' := A.mem_preimage.mpr hx
      by_cases hg : (A.preimage F w).Nonempty ∧ time A (A.preimage F w) ≤ B
      · exact ⟨_, mem_biUnion.mpr ⟨F, hF, by simp [pieces, hg]⟩, hx'⟩
      · exact ⟨{x}, mem_biUnion.mpr ⟨F, hF, by
          simp only [pieces, ite_eq_right hg]
          exact mem_image.mpr ⟨x, hx', rfl⟩⟩, mem_singleton_self _⟩
    · intro G hG
      obtain ⟨F, hF, hG⟩ := mem_biUnion.mp hG
      unfold pieces at hG
      dsimp only at hG
      split at hG
      · rwa [mem_singleton.mp hG]
      · obtain ⟨x, _, rfl⟩ := mem_image.mp hG
        exact ⟨singleton_nonempty _, (time_singleton _ _).le.trans (Nat.zero_le _)⟩
  refine ((opt.minimal _ hv).trans (p.cost_union _ _)).trans (sum_le_sum ?_)
  intro F hF
  have hcard := opt.small_pull hs h hw hF
  unfold pieces
  dsimp only
  split
  · simp
  · rename_i hbad
    rw [p.cost_singles]
    rcases (A.preimage F w).eq_empty_or_nonempty with he | he
    · simp [he]
    have ht : B < time A (A.preimage F w) := lt_of_not_ge fun ht => hbad ⟨he, ht⟩
    rw [p.cost_of_nonempty he, p.full ht.le]
    have hcard' : ((A.preimage F w).card : ℚ) ≤ 2 := by exact_mod_cast hcard
    exact (mul_le_mul_of_nonneg_right hcard' (by positivity)).trans (by linarith)

end Optimal

end TruthMines.Results.TripleRendezvous.Pricing
