import TruthMines.EulerianBound.Kernels

/-!
# Charging excess length to distinct sets

Follow a shortest extension backwards. Until the last L steps, the
current set has no extension in L steps. Its size therefore stays
constant and it belongs to the family counted by the common kernel.
Each step reduces the remaining shortest length, so no set can
be charged twice.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.EulerianBound

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {L k : ℕ} {S : Finset Q}

private def Can (A : Automaton Q α) (S : Finset Q) (k : ℕ) :=
  ∃ w : List α, w.length ≤ k ∧ #S < #(A.preimage S w)

private def First (A : Automaton Q α) (S : Finset Q) (k : ℕ) :=
  Can A S k ∧ ∀ i < k, ¬ Can A S i

private lemma Can.mono {i : ℕ} (h : Can A S i) (hi : i ≤ k) : Can A S k := by
  obtain ⟨w,hw,hg⟩ := h
  exact ⟨w,hw.trans hi,hg⟩

private noncomputable def pool (A : Automaton Q α) (L b k : ℕ) : Finset (Finset Q) := by
  classical
  exact (family A L).filter (fun T => #T = b ∧ Can A T k)

private lemma mem_pool {b : ℕ} :
    S ∈ pool A L b k ↔ Flat A L S ∧ #S = b ∧ Can A S k := by
  classical
  simp [pool,mem_family]

variable [Fintype α] {p : α → ℝ}

private lemma first_exists (h : Balanced A p) (hs : A.IsSynchronizing)
    (hl : 0 < #S) (hr : #S < Fintype.card Q) : ∃ k, First A S k := by
  classical
  obtain ⟨w,hw⟩ := reset_changes hs hl hr
  have he : ∃ k, Can A S k := by
    refine ⟨w.length,?_⟩
    by_contra hn
    have hh := h.flat (S := S) (L := w.length)
      (fun v hv => le_of_not_gt (fun hg => hn ⟨v,hv,hg⟩))
    exact hw (hh w le_rfl)
  exact ⟨Nat.find he,Nat.find_spec he,fun _ hi => Nat.find_min he hi⟩

omit [Fintype α] in
private lemma First.remaining (h : First A S (k+1)) (hf : Flat A L S) (hL : 1 ≤ L) :
    ∃ T : Finset Q, #T = #S ∧ First A T k := by
  obtain ⟨⟨w,hw,hg⟩,hm⟩ := h
  induction w using List.reverseRecOn with
  | nil =>
    rw [show A.preimage S [] = S by ext; simp] at hg
    omega
  | append_singleton v a _ =>
    let T := A.preimage S [a]
    have he : #T = #S := hf [a] hL
    rw [pull_append] at hg
    rw [List.length_append,List.length_singleton] at hw
    refine ⟨T,he,⟨v,by omega,by rw [he]; exact hg⟩,?_⟩
    rintro i hi ⟨u,hu,hu'⟩
    apply hm (i+1) (by omega)
    exact ⟨u++[a],by simp [hu],by rw [pull_append,← he]; exact hu'⟩

private lemma charge (h : Balanced A p) (hL : 1 ≤ L) (hf : First A S k) :
    k ≤ L + #(pool A L #S k) := by
  induction k generalizing S with
  | zero => omega
  | succ k ih =>
    by_cases hk : k+1 ≤ L
    · omega
    have he : Flat A L S :=
      h.flat (fun w hw => le_of_not_gt (fun hg => hf.2 L (by omega) ⟨w,hw,hg⟩))
    obtain ⟨T,ht,ht'⟩ := hf.remaining he hL
    have hlt : pool A L #T k ⊂ pool A L #S (k+1) := by
      constructor
      · intro R hr
        obtain ⟨hr',hh,hg⟩ := mem_pool.mp hr
        exact mem_pool.mpr ⟨hr',hh.trans ht,hg.mono (by omega)⟩
      intro hsub
      exact hf.2 k (by omega) (mem_pool.mp (hsub (mem_pool.mpr ⟨he,rfl,hf.1⟩))).2.2
    have := card_lt_card hlt
    have := ih ht'
    omega

lemma extend (h : Balanced A p) (hs : A.IsSynchronizing) (hL : 1 ≤ L)
    (hl : 0 < #S) (hr : #S < Fintype.card Q) :
    ∃ w : List α, #S < #(A.preimage S w) ∧
      w.length ≤ L + #((family A L).filter fun T => #T = #S) := by
  obtain ⟨k,hk⟩ := first_exists h hs hl hr
  obtain ⟨w,hw,hg⟩ := hk.1
  refine ⟨w,hg,hw.trans ((charge h hL hk).trans (Nat.add_le_add_left ?_ L))⟩
  apply card_le_card
  intro T ht
  obtain ⟨hh,he,_⟩ := mem_pool.mp ht
  exact mem_filter.mpr ⟨mem_family.mpr hh,he⟩

end TruthMines.EulerianBound
