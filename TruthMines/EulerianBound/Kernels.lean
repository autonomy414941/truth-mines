import TruthMines.EulerianBound.Balance
import TruthMines.EulerianBound.Cube

/-!
# Common kernels of short-word tests

Take the subspace of all observables whose sum is unchanged under
pullback by words of length at most L. As long as a nontrivial subset
survives, every preceding inclusion of subspaces is strict. This
gives a count of the entire family of delayed subsets.
-/

open Finset Module TruthMines.CernyCubicResetBound

namespace TruthMines.EulerianBound

variable {Q α : Type*} [Fintype Q] {A : Automaton Q α} {L i j : ℕ}

noncomputable def tests (A : Automaton Q α) (L : ℕ) : Submodule ℝ (Q → ℝ) where
  carrier := {f | ∀ w : List α, w.length ≤ L → ∑ x, f (A.eval x w) = ∑ x, f x}
  zero_mem' := by intro w _; simp
  add_mem' := by
    intro f g hf hg w hw
    simp only [Pi.add_apply,sum_add_distrib,hf w hw,hg w hw]
  smul_mem' := by
    intro c f hf w hw
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,hf w hw]

private lemma shrink (A : Automaton Q α) (h : i ≤ j) : tests A j ≤ tests A i :=
  fun _ hf w hw => hf w (hw.trans h)

/-- Equality of consecutive test spaces makes the earlier one
invariant under all single-letter pullbacks. -/
private lemma stable (he : tests A i = tests A (i+1)) {f : Q → ℝ}
    (hf : f ∈ tests A i) (w : List α) : ∑ x, f (A.eval x w) = ∑ x, f x := by
  induction w using List.reverseRecOn generalizing f with
  | nil => rfl
  | append_singleton w a ih =>
    have hh := he ▸ hf
    have ha := hh [a] (by simp)
    let g (x) := f (A.eval x [a])
    have hg : g ∈ tests A i := by
      intro v hv
      unfold g
      simp only [← Automaton.eval_append]
      rw [hh _ (by simp [hv]),ha]
    simp only [Automaton.eval_append]
    exact (ih hg).trans ha

variable [DecidableEq Q] {S : Finset Q}

lemma bit_mem : bit S ∈ tests A L ↔ Flat A L S := by
  have count (w : List α) : ∑ x, bit S (A.eval x w) = (#(A.preimage S w):ℝ) := by
    simp only [bit,Automaton.preimage,sum_boole]
  have sum : ∑ x, bit S x = (#S:ℝ) := by
    simpa only [Automaton.eval_nil,show A.preimage S [] = S by ext; simp] using count []
  constructor
  · intro h w hw
    exact Nat.cast_injective (R := ℝ) ((count w).symm.trans ((h w hw).trans sum))
  intro h w hw
  rw [count,sum,h w hw]

lemma reset_changes (hs : A.IsSynchronizing) (hl : 0 < #S) (hr : #S < Fintype.card Q) :
    ∃ w, #(A.preimage S w) ≠ #S := by
  obtain ⟨w,z,hw⟩ := hs
  refine ⟨w,?_⟩
  by_cases hz : z ∈ S
  · rw [show A.preimage S w = univ by ext; simp [hw,hz],card_univ]
    omega
  rw [show A.preimage S w = ∅ by ext; simp [hw,hz],card_empty]
  omega

private lemma drop (hs : A.IsSynchronizing) (hl : 0 < #S) (hr : #S < Fintype.card Q)
    (hf : Flat A L S) (hi : i ≤ L) : tests A (i+1) < tests A i := by
  apply lt_of_le_of_ne (shrink A (Nat.le_succ i))
  intro he
  obtain ⟨w,hw⟩ := reset_changes hs hl hr
  have hm := shrink A hi (bit_mem.mpr hf)
  have hh : bit S ∈ tests A w.length := fun v _ => stable he.symm hm v
  exact hw ((bit_mem.mp hh) w le_rfl)

private lemma dimension (hs : A.IsSynchronizing) (hl : 0 < #S) (hr : #S < Fintype.card Q)
    (hf : Flat A L S) (hi : i ≤ L) : finrank ℝ (tests A i) + i ≤ Fintype.card Q := by
  induction i with
  | zero =>
    have := (tests A 0).finrank_le
    rw [Module.finrank_pi] at this
    exact this
  | succ i ih =>
    have h := ih (by omega)
    have := Submodule.finrank_lt_finrank_of_lt (drop hs hl hr hf (by omega : i ≤ L))
    omega

noncomputable def family (A : Automaton Q α) (L : ℕ) : Finset (Finset Q) := by
  classical
  exact univ.filter (Flat A L)

lemma mem_family : S ∈ family A L ↔ Flat A L S := by
  classical
  simp [family]

theorem family_bound (hs : A.IsSynchronizing) (hL : L < Fintype.card Q) :
    #(family A L) ≤ 2 ^ (Fintype.card Q - L) := by
  by_cases ha : ∃ S ∈ family A L, 0 < #S ∧ #S < Fintype.card Q
  · obtain ⟨S,hS,hl,hr⟩ := ha
    have hd := dimension hs hl hr (mem_family.mp hS) le_rfl
    have hc := cube (tests A L) (family A L) (fun _ hx => bit_mem.mpr (mem_family.mp hx))
    exact hc.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hf : family A L ⊆ {∅,univ} := by
    intro S hS
    by_cases hz : #S = 0
    · simp [card_eq_zero.mp hz]
    have hn : Fintype.card Q ≤ #S := le_of_not_gt (fun h => ha ⟨S,hS,by omega,h⟩)
    have := eq_of_subset_of_card_le (subset_univ S) (by rwa [card_univ])
    simp [this]
  have hh : #({∅,univ} : Finset (Finset Q)) ≤ 2 := (card_insert_le ..).trans (by simp)
  exact (card_le_card hf).trans (hh.trans (by
    simpa using Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ Fintype.card Q-L by omega)))

end TruthMines.EulerianBound
