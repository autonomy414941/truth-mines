import TruthMines.ShannonCapacityComputability.ReversibleCapacity

/-!
# Normal-Form Reversible Capacity: Strongly Connected DFAs and Meiburg's Algorithm 1

In Sections 3 and 5 of *"Bounding the Graph Capacity With Quantum Mechanics and Finite Automata"*,
*IEEE Transactions on Information Theory* **71**(5), 3305–3316 (May 2025),
`DOI: 10.1109/TIT.2025.3544970` (`arXiv:2403.10985v1`), Meiburg reduces finite-automaton zero-error
graph languages (after discarding the absorbing sink `none`) to **strongly connected** partial DFAs
(Section 3.1, Theorem 4) whose **single accepting state equals the initial state** (`accept = {s₀}`,
Section 3.2, Theorem 6), and characterizes distinguishability on such automata via the
backwards-reachability condition computed by **Algorithm 1** (Section 3.3).

To ensure complete model fidelity across both the unrestricted Section 2 / Section 5 operational
definition (`reversibleCapacity G`) and the Section 3 normal-form definition
(`sccReversibleCapacity G`), this module formalizes the declarative backwards-reachability
acceptance condition (`ConfusableToDiag`, `PassesAlgorithm1`) corresponding to the least fixed point
`Final` computed by Algorithm 1 and proves:

* **Soundness and Completeness of the Algorithm-1 Acceptance Condition
  (`passesAlgorithm1_iff_isDistinguishable`)**:
  `PassesAlgorithm1 G M` is sound for every reversible partial DFA `M` with `accept = {s₀}`, and is
  both sound and complete whenever `M` is strongly connected (`IsStronglyConnectedDFA M`).
* **Exact Equality in Strongly Connected Normal Form
  (`sccReversibleCapacity_eq_shannonCapacity_of_isVertexTransitive`)**:
  Trimming `autCarryTypedFrom` at a minimal-reachability carry-slot state `sl₀` to its
  bi-reachable component produces a finite **strongly connected** reversible partial DFA with
  `accept = {init}` satisfying `PassesAlgorithm1 G` and achieving growth rate at least `|S|^{1/m}`.
  Consequently, for every nonempty finite simple vertex-transitive graph `G`,
  `sccReversibleCapacity G = reversibleCapacity G = shannonCapacity G`.
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacityComputability

open SimpleGraph Filter TruthMines.ShannonCapacitySevenCycle

noncomputable section

/-! ## Section 1: Strongly connected reversible partial DFAs and Algorithm-1 condition (Meiburg Section 3) -/

/-- After discarding the absorbing sink `none`, a `k`-state reversible partial DFA `M` is strongly
connected if every state `t` is reachable from every state `s` via some input word
(Meiburg `arXiv:2403.10985v1`, Section 3.1, Theorem 4). -/
def IsStronglyConnectedDFA {V : Type*} {k : ℕ} (M : ReversiblePartialDFA V k) : Prop :=
  ∀ s t : Fin k, ∃ w : List V, runList M w s = some t

/-- Declarative backwards-reachability relation corresponding to the least fixed-point set `Final`
computed by Meiburg's Section 3.3 Algorithm 1 (rather than its imperative worklist procedure):
a state pair `(s₁, s₂)` lies in `Final` iff some equal-length symbol-wise confusable pair of words
`(w₁, w₂)` drives `s₁` and `s₂` to a common state `q` on the diagonal. -/
def ConfusableToDiag {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (M : ReversiblePartialDFA V k) (s₁ s₂ : Fin k) : Prop :=
  ∃ (w₁ w₂ : List V) (q : Fin k),
    List.Forall₂ (fun a b => a = b ∨ G.Adj a b) w₁ w₂ ∧
      runList M w₁ s₁ = some q ∧ runList M w₂ s₂ = some q

/-- Declarative acceptance predicate of Meiburg's Section 3.3 Algorithm 1 (`arXiv:2403.10985v1`,
Algorithm 1, lines 13–17, expressed directly in terms of `ConfusableToDiag G M` rather than the
iterative worklist loop): no state `s` and adjacent symbol pair `G.Adj g h` transition to a state
pair `(t₁, t₂)` in `ConfusableToDiag G M`. -/
def PassesAlgorithm1 {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (M : ReversiblePartialDFA V k) : Prop :=
  ∀ (s : Fin k) (g h : V), G.Adj g h →
    ∀ t₁ t₂ : Fin k, M.step g s = some t₁ → M.step h s = some t₂ →
      ¬ ConfusableToDiag G M t₁ t₂

/-- Meiburg's Section 3.2 Theorem 6 normal-form automaton attached to a reversible partial DFA `M`
and state `s₀ : Fin k`, with `init = s₀` and single accepting state `accept = {s₀}`. -/
def singleStateAutomaton {V : Type*} {k : ℕ}
    (M : ReversiblePartialDFA V k) (s₀ : Fin k) : ReversibleGraphAutomaton V k where
  dfa := M
  init := s₀
  accept := {s₀}

private theorem confList_refl {V : Type*} (G : SimpleGraph V) :
    ∀ w : List V, List.Forall₂ (fun a b => a = b ∨ G.Adj a b) w w
  | [] => List.Forall₂.nil
  | _x :: xs => List.Forall₂.cons (Or.inl rfl) (confList_refl G xs)

private theorem confList_append {V : Type*} {G : SimpleGraph V}
    {u₁ u₂ v₁ v₂ : List V}
    (hu : List.Forall₂ (fun a b => a = b ∨ G.Adj a b) u₁ u₂)
    (hv : List.Forall₂ (fun a b => a = b ∨ G.Adj a b) v₁ v₂) :
    List.Forall₂ (fun a b => a = b ∨ G.Adj a b) (u₁ ++ v₁) (u₂ ++ v₂) := by
  induction hu with
  | nil => exact hv
  | cons hab _ ih => exact List.Forall₂.cons hab ih

private theorem confList_ofFn {V : Type*} {G : SimpleGraph V} :
    ∀ {n : ℕ} {f g : Fin n → V},
      (∀ i : Fin n, f i = g i ∨ G.Adj (f i) (g i)) →
      List.Forall₂ (fun a b => a = b ∨ G.Adj a b) (List.ofFn f) (List.ofFn g)
  | 0, f, g, _ => by simp
  | n + 1, f, g, hcoord => by
      rw [List.ofFn_succ, List.ofFn_succ]
      exact List.Forall₂.cons (hcoord 0) (confList_ofFn fun i => hcoord i.succ)

private theorem confList_getElem {V : Type*} {G : SimpleGraph V} :
    ∀ {L₁ L₂ : List V},
      List.Forall₂ (fun a b => a = b ∨ G.Adj a b) L₁ L₂ →
      ∀ (i : ℕ) (h₁ : i < L₁.length) (h₂ : i < L₂.length),
        L₁[i] = L₂[i] ∨ G.Adj L₁[i] L₂[i]
  | _, _, List.Forall₂.nil, _, h₁, _ => nomatch h₁
  | _ :: _, _ :: _, List.Forall₂.cons hab _, 0, _, _ => hab
  | _ :: _, _ :: _, List.Forall₂.cons _ hrest, i + 1, h₁, h₂ =>
      confList_getElem hrest i (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)

private theorem ofFn_getElem_eq {V : Type*} (L : List V) :
    List.ofFn (fun i : Fin L.length => L[i.val]) = L := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

private theorem eq_of_passesAlgorithm1_confusable {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {M : ReversiblePartialDFA V k} (hpass : PassesAlgorithm1 G M) :
    ∀ {w₁ w₂ : List V},
      List.Forall₂ (fun a b => a = b ∨ G.Adj a b) w₁ w₂ →
      ∀ {s q : Fin k}, runList M w₁ s = some q → runList M w₂ s = some q → w₁ = w₂
  | _, _, List.Forall₂.nil, _, _, _, _ => rfl
  | a :: w₁, b :: w₂, List.Forall₂.cons hab hrest, s, q, h₁, h₂ => by
      rw [runList_cons] at h₁ h₂
      cases ht₁ : M.step a s with
      | none => rw [ht₁] at h₁; nomatch h₁
      | some t₁ =>
          cases ht₂ : M.step b s with
          | none => rw [ht₂] at h₂; nomatch h₂
          | some t₂ =>
              rw [ht₁] at h₁
              rw [ht₂] at h₂
              rcases hab with rfl | hadj
              · have htt : t₁ = t₂ := Option.some.inj (ht₁.symm.trans ht₂)
                subst htt
                exact congrArg (List.cons a)
                  (eq_of_passesAlgorithm1_confusable hpass hrest h₁ h₂)
              · exfalso
                exact hpass s a b hadj t₁ t₂ ht₁ ht₂ ⟨w₁, w₂, q, hrest, h₁, h₂⟩

/-- **Soundness of Meiburg's Algorithm 1**:
If a reversible partial DFA `M` passes Algorithm 1 on `G`, then for every state `s₀ : Fin k`,
`singleStateAutomaton M s₀` recognizes a distinguishable language on `G`. -/
theorem isDistinguishable_singleStateAutomaton_of_passesAlgorithm1
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {M : ReversiblePartialDFA V k} (hpass : PassesAlgorithm1 G M) (s₀ : Fin k) :
    IsDistinguishable G (singleStateAutomaton M s₀) := by
  intro n
  rw [isIndepSet_iff]
  intro f hf g hg hne hadj
  rcases (mem_acceptedWords_iff (singleStateAutomaton M s₀) f).mp hf with ⟨qf, hqf, hrf⟩
  rcases (mem_acceptedWords_iff (singleStateAutomaton M s₀) g).mp hg with ⟨qg, hqg, hrg⟩
  simp only [singleStateAutomaton, Finset.mem_singleton] at hqf hqg hrf hrg
  subst hqf; subst hqg
  have hfor : List.Forall₂ (fun a b => a = b ∨ G.Adj a b) (List.ofFn f) (List.ofFn g) :=
    confList_ofFn hadj.2
  have hlist_eq : List.ofFn f = List.ofFn g :=
    eq_of_passesAlgorithm1_confusable hpass hfor hrf hrg
  apply hne
  funext i
  have hi := congrArg (fun L : List V => L[i.val]?) hlist_eq
  simpa using hi

/-- **Completeness of Meiburg's Algorithm 1 on Strongly Connected DFAs**:
If `M` is strongly connected and `singleStateAutomaton M s₀` recognizes a distinguishable language
on `G`, then `M` passes Algorithm 1. -/
theorem passesAlgorithm1_of_isStronglyConnected_isDistinguishable
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {M : ReversiblePartialDFA V k} (hsc : IsStronglyConnectedDFA M) {s₀ : Fin k}
    (hdist : IsDistinguishable G (singleStateAutomaton M s₀)) :
    PassesAlgorithm1 G M := by
  rintro s g h hadj t₁ t₂ ht₁ ht₂ ⟨w₁, w₂, q, hfor, hw₁, hw₂⟩
  rcases hsc s₀ s with ⟨u, hu⟩
  rcases hsc q s₀ with ⟨v, hv⟩
  let L₁ : List V := u ++ (g :: (w₁ ++ v))
  let L₂ : List V := u ++ (h :: (w₂ ++ v))
  have hlen_w : w₁.length = w₂.length := hfor.length_eq
  have hlen : L₁.length = L₂.length := by simp [L₁, L₂, hlen_w]
  let n : ℕ := L₁.length
  let f₁ : Fin n → V := fun i => L₁[i.val]'i.isLt
  let f₂ : Fin n → V := fun i => L₂[i.val]'(hlen ▸ i.isLt)
  have hof₁ : List.ofFn f₁ = L₁ := ofFn_getElem_eq L₁
  have hof₂ : List.ofFn f₂ = L₂ := by
    apply List.ext_getElem
    · simp [n, hlen]
    · intro i h₁ h₂
      simp [f₂]
  have hrun₁ : runWord M f₁ s₀ = some s₀ := by
    unfold runWord
    rw [hof₁]
    simp only [L₁, runList_append, hu, Option.bind, runList_cons, ht₁, hw₁, hv]
  have hrun₂ : runWord M f₂ s₀ = some s₀ := by
    unfold runWord
    rw [hof₂]
    simp only [L₂, runList_append, hu, Option.bind, runList_cons, ht₂, hw₂, hv]
  have hf₁_acc : f₁ ∈ acceptedWords (singleStateAutomaton M s₀) n :=
    (mem_acceptedWords_iff _ _).mpr ⟨s₀, Finset.mem_singleton_self s₀, hrun₁⟩
  have hf₂_acc : f₂ ∈ acceptedWords (singleStateAutomaton M s₀) n :=
    (mem_acceptedWords_iff _ _).mpr ⟨s₀, Finset.mem_singleton_self s₀, hrun₂⟩
  have hidx_lt : u.length < n := by simp [n, L₁]
  let idx : Fin n := ⟨u.length, hidx_lt⟩
  have hf₁_idx : f₁ idx = g := by
    change L₁[u.length]'hidx_lt = g
    simp [L₁]
  have hf₂_idx : f₂ idx = h := by
    change L₂[u.length]'(hlen ▸ hidx_lt) = h
    simp [L₂]
  have hf_ne : f₁ ≠ f₂ := by
    intro heq
    have hgh : g = h := by
      rw [← hf₁_idx, ← hf₂_idx, heq]
    exact G.ne_of_adj hadj hgh
  have hfor_L : List.Forall₂ (fun a b => a = b ∨ G.Adj a b) L₁ L₂ :=
    confList_append (confList_refl G u)
      (List.Forall₂.cons (Or.inr hadj) (confList_append hfor (confList_refl G v)))
  have hadj_f : (strongPower G n).Adj f₁ f₂ := by
    refine ⟨hf_ne, fun i => ?_⟩
    exact confList_getElem hfor_L i.val i.isLt (hlen ▸ i.isLt)
  have hind := hdist n
  rw [isIndepSet_iff] at hind
  exact hind hf₁_acc hf₂_acc hf_ne hadj_f

/-- **Exact Soundness and Completeness of Meiburg's Algorithm 1 on Strongly Connected DFAs**:
For any strongly connected `k`-state reversible partial DFA `M` and state `s₀ : Fin k`,
`M` passes Algorithm 1 if and only if `singleStateAutomaton M s₀` recognizes a distinguishable
language on `G`. -/
theorem passesAlgorithm1_iff_isDistinguishable
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {M : ReversiblePartialDFA V k} (hsc : IsStronglyConnectedDFA M) (s₀ : Fin k) :
    PassesAlgorithm1 G M ↔ IsDistinguishable G (singleStateAutomaton M s₀) :=
  ⟨fun h => isDistinguishable_singleStateAutomaton_of_passesAlgorithm1 h s₀,
   passesAlgorithm1_of_isStronglyConnected_isDistinguishable hsc⟩

/-! ## Section 2: Normal-form reversible capacity `sccReversibleCapacity G` -/

/-- Set of growth rates attained by strongly connected finite reversible partial DFAs with a single
accepting state equal to the initial state (`accept = {s₀}`) passing Meiburg's Section 3.3
Algorithm 1. -/
def sccReversibleGrowthScoreSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Set ℝ :=
  { r : ℝ | ∃ (k : ℕ) (M : ReversiblePartialDFA V k) (s₀ : Fin k),
      IsStronglyConnectedDFA M ∧ PassesAlgorithm1 G M ∧
        r = growthRate (singleStateAutomaton M s₀) }

/-- Reversible capacity `Θ_REV^{SCC}(G)` defined strictly over Meiburg's Section 3 normal form:
strongly connected finite reversible partial DFAs with `accept = {init}` passing Algorithm 1. -/
def sccReversibleCapacity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℝ :=
  sSup (sccReversibleGrowthScoreSet G)

theorem sccReversibleGrowthScoreSet_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    sccReversibleGrowthScoreSet G ⊆ reversibleGrowthScoreSet G := by
  rintro _ ⟨k, M, s₀, _, hpass, rfl⟩
  exact ⟨k, singleStateAutomaton M s₀,
    isDistinguishable_singleStateAutomaton_of_passesAlgorithm1 hpass s₀, rfl⟩

theorem nonempty_sccReversibleGrowthScoreSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : (sccReversibleGrowthScoreSet G).Nonempty := by
  let M₀ : ReversiblePartialDFA V 1 := (emptyReversibleAutomaton V).dfa
  have hsc : IsStronglyConnectedDFA M₀ := by
    intro s t
    have hst : s = t := Subsingleton.elim s t
    subst hst
    exact ⟨[], rfl⟩
  have hpass : PassesAlgorithm1 G M₀ := by
    intro s g _ _ t₁ _ ht₁
    nomatch ht₁
  exact ⟨growthRate (singleStateAutomaton M₀ 0), 1, M₀, 0, hsc, hpass, rfl⟩

theorem bddAbove_sccReversibleGrowthScoreSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : BddAbove (sccReversibleGrowthScoreSet G) :=
  (bddAbove_reversibleGrowthScoreSet G).mono (sccReversibleGrowthScoreSet_subset G)

theorem sccReversibleCapacity_le_reversibleCapacity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    sccReversibleCapacity G ≤ reversibleCapacity G :=
  csSup_le_csSup (bddAbove_reversibleGrowthScoreSet G)
    (nonempty_sccReversibleGrowthScoreSet G) (sccReversibleGrowthScoreSet_subset G)

/-! ## Section 3: Minimal sink-SCC trim of `autCarryTyped` and exact vertex-transitive equality -/

/-- Directed reachability between states of `autCarryTyped`. -/
def CarryReach {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v₀ : V}
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin m → V))
    (s t : CarryState G v₀ m) : Prop :=
  ∃ w : List V, (autCarryTyped v₀ τ hτ hm S).runList w s = some t

private theorem carryReach_refl {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v₀ : V}
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin m → V)) (s : CarryState G v₀ m) :
    CarryReach τ hτ hm S s s :=
  ⟨[], rfl⟩

private theorem carryReach_trans {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v₀ : V}
    {τ : V → (G ≃g G)} {hτ : ∀ x : V, τ x v₀ = x}
    {m : ℕ} {hm : 0 < m} {S : Finset (Fin m → V)}
    {a b c : CarryState G v₀ m}
    (hab : CarryReach τ hτ hm S a b) (hbc : CarryReach τ hτ hm S b c) :
    CarryReach τ hτ hm S a c := by
  rcases hab with ⟨w₁, hw₁⟩
  rcases hbc with ⟨w₂, hw₂⟩
  refine ⟨w₁ ++ w₂, ?_⟩
  rw [TypedReversibleAutomaton.runList_append, hw₁]
  exact hw₂

/-- Finite set of phase-`0` carry-slot vectors reachable from `(0, sl)` in `autCarryTyped`. -/
def reachSlotSet {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (v₀ : V)
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin m → V))
    (sl : Fin (m - 1) → V × Stab G v₀) : Finset (Fin (m - 1) → V × Stab G v₀) :=
  open Classical in
  Finset.univ.filter fun sl' => CarryReach τ hτ hm S (⟨0, hm⟩, sl) (⟨0, hm⟩, sl')

private theorem mem_reachSlotSet_self {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (v₀ : V)
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin m → V))
    (sl : Fin (m - 1) → V × Stab G v₀) :
    sl ∈ reachSlotSet v₀ τ hτ hm S sl := by
  classical
  simp [reachSlotSet, carryReach_refl]

private theorem carryReach_return_of_min_reachSlotSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (v₀ : V)
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin m → V))
    {sl₀ : Fin (m - 1) → V × Stab G v₀}
    (hmin : ∀ sl, (reachSlotSet v₀ τ hτ hm S sl₀).card ≤ (reachSlotSet v₀ τ hτ hm S sl).card)
    {sl' : Fin (m - 1) → V × Stab G v₀}
    (hreach : CarryReach τ hτ hm S (⟨0, hm⟩, sl₀) (⟨0, hm⟩, sl')) :
    CarryReach τ hτ hm S (⟨0, hm⟩, sl') (⟨0, hm⟩, sl₀) := by
  classical
  have hsub : reachSlotSet v₀ τ hτ hm S sl' ⊆ reachSlotSet v₀ τ hτ hm S sl₀ := by
    intro sl'' hsl''
    have hr'' : CarryReach τ hτ hm S (⟨0, hm⟩, sl') (⟨0, hm⟩, sl'') :=
      (Finset.mem_filter.mp hsl'').2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, carryReach_trans hreach hr''⟩
  have heq : reachSlotSet v₀ τ hτ hm S sl' = reachSlotSet v₀ τ hτ hm S sl₀ :=
    Finset.eq_of_subset_of_card_le hsub (hmin sl')
  have hmem : sl₀ ∈ reachSlotSet v₀ τ hτ hm S sl' := by
    rw [heq]
    exact mem_reachSlotSet_self v₀ τ hτ hm S sl₀
  exact (Finset.mem_filter.mp hmem).2

/-- Bi-reachability predicate defining the strongly connected component of `q₀` in `autCarryTyped`. -/
def IsBiReach {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v₀ : V}
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin m → V))
    (q₀ q : CarryState G v₀ m) : Prop :=
  CarryReach τ hτ hm S q₀ q ∧ CarryReach τ hτ hm S q q₀

/-- Subtype of states mutually reachable with `q₀` in `autCarryTyped`. -/
def BiReachState {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v₀ : V}
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin m → V))
    (q₀ : CarryState G v₀ m) : Type _ :=
  { q : CarryState G v₀ m // IsBiReach τ hτ hm S q₀ q }

noncomputable instance fintypeBiReachState {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v₀ : V}
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin m → V))
    (q₀ : CarryState G v₀ m) :
    Fintype (BiReachState τ hτ hm S q₀) :=
  open Classical in Subtype.fintype (fun q => IsBiReach τ hτ hm S q₀ q)

/-- Typed reversible partial DFA obtained by restricting `autCarryTyped` to the bi-reachable
strongly connected component of `q₀`, with single accepting state equal to `q₀`. -/
def biReachTyped {V : Type*} [DecidableEq V] {G : SimpleGraph V} (v₀ : V)
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin m → V))
    (q₀ : CarryState G v₀ m) :
    TypedReversibleAutomaton V (BiReachState τ hτ hm S q₀) :=
  open Classical in
  { step := fun X q =>
      match autCarryStep τ hτ hm S X q.1 with
      | none => none
      | some q' => if h : IsBiReach τ hτ hm S q₀ q' then some ⟨q', h⟩ else none
    step_inj := by
      intro X q₁ q₂ tgt h₁ h₂
      cases hs₁ : autCarryStep τ hτ hm S X q₁.1 with
      | none => simp [hs₁] at h₁
      | some q₁' =>
          cases hs₂ : autCarryStep τ hτ hm S X q₂.1 with
          | none => simp [hs₂] at h₂
          | some q₂' =>
              simp only [hs₁] at h₁
              simp only [hs₂] at h₂
              split_ifs at h₁ with hb₁
              split_ifs at h₂ with hb₂
              have hq' : q₁' = q₂' :=
                congrArg Subtype.val ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
              subst hq'
              exact Subtype.ext (autCarryStep_inj τ hτ hm S X hs₁ hs₂)
    init := ⟨q₀, carryReach_refl τ hτ hm S q₀, carryReach_refl τ hτ hm S q₀⟩
    accept := fun q => q.1 = q₀ }

private theorem biReach_runList_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} (v₀ : V)
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin m → V))
    (q₀ : CarryState G v₀ m) :
    ∀ (w : List V) (s t : BiReachState τ hτ hm S q₀),
      (biReachTyped v₀ τ hτ hm S q₀).runList w s = some t ↔
        (autCarryTyped v₀ τ hτ hm S).runList w s.1 = some t.1
  | [], s, t => by
      simp only [TypedReversibleAutomaton.runList, Option.some.injEq]
      exact Subtype.ext_iff
  | X :: w, s, t => by
      classical
      simp only [TypedReversibleAutomaton.runList]
      constructor
      · intro h
        dsimp only [biReachTyped] at h
        cases hs : autCarryStep τ hτ hm S X s.1 with
        | none => simp [hs] at h
        | some q' =>
            simp only [hs] at h
            split_ifs at h with hbi
            · dsimp only [Option.bind] at h
              have ih := (biReach_runList_iff v₀ τ hτ hm S q₀ w ⟨q', hbi⟩ t).mp h
              change (autCarryStep τ hτ hm S X s.1).bind ((autCarryTyped v₀ τ hτ hm S).runList w) =
                some t.1
              rw [hs]
              exact ih
            · nomatch h
      · intro h
        change (autCarryStep τ hτ hm S X s.1).bind ((autCarryTyped v₀ τ hτ hm S).runList w) =
          some t.1 at h
        cases hs : autCarryStep τ hτ hm S X s.1 with
        | none => rw [hs] at h; nomatch h
        | some q' =>
            rw [hs] at h
            dsimp only [Option.bind] at h
            have hstep_reach : CarryReach τ hτ hm S s.1 q' :=
              ⟨[X], by
                change (autCarryStep τ hτ hm S X s.1).bind
                  ((autCarryTyped v₀ τ hτ hm S).runList []) = some q'
                rw [hs]; rfl⟩
            have hbi : IsBiReach τ hτ hm S q₀ q' :=
              ⟨carryReach_trans s.2.1 hstep_reach, carryReach_trans ⟨w, h⟩ t.2.2⟩
            dsimp only [biReachTyped]
            simp only [hs, hbi, ↓reduceDIte, Option.bind]
            exact (biReach_runList_iff v₀ τ hτ hm S q₀ w ⟨q', hbi⟩ t).mpr h

private theorem biReach_toFin_eq_singleState {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (v₀ : V)
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin m → V))
    (q₀ : CarryState G v₀ m) :
    let T_bi := biReachTyped v₀ τ hτ hm S q₀
    let e := Fintype.equivFin (BiReachState τ hτ hm S q₀)
    T_bi.toFinAutomaton e = singleStateAutomaton (T_bi.toFinAutomaton e).dfa (e T_bi.init) := by
  classical
  intro T_bi e
  cases hA : T_bi.toFinAutomaton e with
  | mk dfa init accept =>
      have hinit : init = e T_bi.init := by
        have := congrArg ReversibleGraphAutomaton.init hA
        exact this.symm
      subst hinit
      have hdfa : dfa = (T_bi.toFinAutomaton e).dfa := by
        have := congrArg ReversibleGraphAutomaton.dfa hA
        exact this.symm
      subst hdfa
      unfold singleStateAutomaton
      congr 1
      have hacc : accept = Finset.univ.filter (fun i => T_bi.accept (e.symm i)) := by
        have := congrArg ReversibleGraphAutomaton.accept hA
        exact this.symm
      rw [hacc]
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hi
        have hq : e.symm i = T_bi.init := Subtype.ext hi
        rw [← hq, Equiv.apply_symm_apply]
      · rintro rfl
        rw [Equiv.symm_apply_apply]
        rfl

private theorem biReach_isStronglyConnectedDFA {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (v₀ : V)
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin m → V))
    (q₀ : CarryState G v₀ m) :
    let T_bi := biReachTyped v₀ τ hτ hm S q₀
    let e := Fintype.equivFin (BiReachState τ hτ hm S q₀)
    IsStronglyConnectedDFA (T_bi.toFinAutomaton e).dfa := by
  intro T_bi e i j
  let s := e.symm i
  let t := e.symm j
  rcases s.2.2 with ⟨w₁, hw₁⟩
  rcases t.2.1 with ⟨w₂, hw₂⟩
  refine ⟨w₁ ++ w₂, ?_⟩
  have hrun_T : (autCarryTyped v₀ τ hτ hm S).runList (w₁ ++ w₂) s.1 = some t.1 := by
    rw [TypedReversibleAutomaton.runList_append, hw₁]
    exact hw₂
  have hrun_bi : T_bi.runList (w₁ ++ w₂) s = some t :=
    (biReach_runList_iff v₀ τ hτ hm S q₀ (w₁ ++ w₂) s t).mpr hrun_T
  have hfin := T_bi.runList_toFinAutomaton e (w₁ ++ w₂) s
  simp only [s, t, Equiv.apply_symm_apply] at hfin hrun_bi
  rw [hfin, hrun_bi]
  simp

private theorem bernoulli_pow {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ N : ℕ, 1 + (N : ℝ) * δ ≤ (1 + δ) ^ N
  | 0 => by simp
  | N + 1 => by
      have ih := bernoulli_pow hδ N
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      have hnn : 0 ≤ (N : ℝ) * (δ * δ) := by positivity
      nlinarith

/-- Finite-power lower bound `|S|^{1/m} ≤ sccReversibleCapacity G` in Meiburg's strongly connected
single-state Algorithm-1 normal form on every finite vertex-transitive graph. -/
theorem rpow_card_le_sccReversibleCapacity_of_isVertexTransitive
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hvt : IsVertexTransitive G) {m : ℕ} (hm : 0 < m)
    {S : Finset (Fin m → V)} (hS : (strongPower G m).IsIndepSet (S : Set (Fin m → V))) :
    (S.card : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤ sccReversibleCapacity G := by
  classical
  by_cases hSne : S.Nonempty
  · have hVne : Nonempty V := by
      rcases hSne with ⟨c₀, _⟩
      exact ⟨c₀ ⟨0, hm⟩⟩
    obtain ⟨v₀⟩ := hVne
    let τ : V → (G ≃g G) := fun x => Classical.choose (hvt v₀ x)
    have hτ : ∀ x : V, τ x v₀ = x := fun x => Classical.choose_spec (hvt v₀ x)
    let Slots := Fin (m - 1) → V × Stab G v₀
    have hslots_ne : (Finset.univ : Finset Slots).Nonempty :=
      ⟨defaultCarrySlots v₀ m, Finset.mem_univ _⟩
    rcases Finset.exists_min_image Finset.univ
        (fun sl : Slots => (reachSlotSet v₀ τ hτ hm S sl).card) hslots_ne with
      ⟨sl₀, _, hsl₀_min⟩
    have hmin : ∀ sl : Slots,
        (reachSlotSet v₀ τ hτ hm S sl₀).card ≤ (reachSlotSet v₀ τ hτ hm S sl).card :=
      fun sl => hsl₀_min sl (Finset.mem_univ sl)
    let q₀ : CarryState G v₀ m := (⟨0, hm⟩, sl₀)
    let T_bi := biReachTyped v₀ τ hτ hm S q₀
    let e := Fintype.equivFin (BiReachState τ hτ hm S q₀)
    let M_scc := (T_bi.toFinAutomaton e).dfa
    let s₀ := e T_bi.init
    let A_scc := singleStateAutomaton M_scc s₀
    have hA_eq : T_bi.toFinAutomaton e = A_scc :=
      biReach_toFin_eq_singleState v₀ τ hτ hm S q₀
    have hsc : IsStronglyConnectedDFA M_scc :=
      biReach_isStronglyConnectedDFA v₀ τ hτ hm S q₀
    have hsub_acc : ∀ n : ℕ,
        acceptedWords A_scc n ⊆ acceptedWords (autCarryAutomatonFrom v₀ τ hτ hm S sl₀) n := by
      intro n f hf
      rw [← hA_eq, TypedReversibleAutomaton.mem_acceptedWords_toFinAutomaton] at hf
      rcases hf with ⟨q, hq_acc, hrun_bi⟩
      have hq_eq : q = T_bi.init := Subtype.ext hq_acc
      subst hq_eq
      have hrun_T : (autCarryTyped v₀ τ hτ hm S).runList (List.ofFn f) q₀ = some q₀ :=
        (biReach_runList_iff v₀ τ hτ hm S q₀ (List.ofFn f) T_bi.init T_bi.init).mp hrun_bi
      rw [mem_autCarryFrom_acceptedWords_iff]
      refine ⟨sl₀, ?_⟩
      unfold TypedReversibleAutomaton.runWord
      rwa [autCarryTypedFrom_runList_eq v₀ τ hτ hm S sl₀ (defaultCarrySlots v₀ m)]
    have hdist_scc : IsDistinguishable G A_scc := by
      intro n
      exact (autCarryFrom_isDistinguishable v₀ τ hτ hm hS sl₀ n).mono
        (Finset.coe_subset.mpr (hsub_acc n))
    have hpass : PassesAlgorithm1 G M_scc :=
      (passesAlgorithm1_iff_isDistinguishable hsc s₀).mpr hdist_scc
    have hmem_score : growthRate A_scc ∈ sccReversibleGrowthScoreSet G :=
      ⟨Fintype.card (BiReachState τ hτ hm S q₀), M_scc, s₀, hsc, hpass, rfl⟩
    suffices hgrow : (S.card : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤ growthRate A_scc by
      exact le_trans hgrow (le_csSup (bddAbove_sccReversibleGrowthScoreSet G) hmem_score)
    let RSet := reachSlotSet v₀ τ hτ hm S sl₀
    have hRSet_ne : RSet.Nonempty := ⟨sl₀, mem_reachSlotSet_self v₀ τ hτ hm S sl₀⟩
    let K : ℕ := RSet.card
    have hK_pos : 0 < K := Finset.Nonempty.card_pos hRSet_ne
    let retList : Slots → List V := fun sl' =>
      if h : sl' ∈ RSet then
        Classical.choose (carryReach_return_of_min_reachSlotSet v₀ τ hτ hm S hmin
          (Finset.mem_filter.mp h).2)
      else []
    have hretList_spec : ∀ {sl' : Slots}, sl' ∈ RSet →
        (autCarryTyped v₀ τ hτ hm S).runList (retList sl') (⟨0, hm⟩, sl') = some q₀ := by
      intro sl' hsl'
      dsimp only [retList]
      simp only [hsl', ↓reduceDIte]
      exact Classical.choose_spec (carryReach_return_of_min_reachSlotSet v₀ τ hτ hm S hmin
        (Finset.mem_filter.mp hsl').2)
    let L_max : ℕ := RSet.sup (fun sl' => (retList sl').length)
    have hpigeon : ∀ N : ℕ, ∃ ℓ : ℕ, ℓ ≤ L_max ∧
        S.card ^ N ≤ K * (acceptedWords A_scc (N * m + ℓ)).card := by
      intro N
      let W := acceptedWords (autCarryAutomatonFrom v₀ τ hτ hm S sl₀) (N * m)
      have hW_card : W.card = S.card ^ N :=
        autCarryFrom_acceptedWords_card_mul v₀ τ hτ hm S sl₀ N
      let endSl : (Fin (N * m) → V) → Slots := autCarryEndSlotsFrom v₀ τ hτ hm S sl₀
      have hend_mem : ∀ u ∈ W, endSl u ∈ RSet ∧
          (autCarryTyped v₀ τ hτ hm S).runWord u q₀ = some (⟨0, hm⟩, endSl u) := by
        intro u hu
        rcases (mem_autCarryFrom_acceptedWords_iff v₀ τ hτ hm S sl₀ u).mp hu with ⟨sl_u, hrun_u⟩
        have heq : endSl u = sl_u := by simp [endSl, autCarryEndSlotsFrom, hrun_u]
        have hrun_u' : (autCarryTyped v₀ τ hτ hm S).runWord u q₀ = some (⟨0, hm⟩, sl_u) := by
          rwa [← autCarryTypedFrom_runWord_eq v₀ τ hτ hm S sl₀ (defaultCarrySlots v₀ m)]
        rw [heq]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨List.ofFn u, hrun_u'⟩⟩, hrun_u'⟩
      let fib : Slots → Finset (Fin (N * m) → V) := fun sl' => W.filter (fun u => endSl u = sl')
      have hW_sub : W ⊆ RSet.biUnion fib := by
        intro u hu
        exact Finset.mem_biUnion.mpr ⟨endSl u, (hend_mem u hu).1,
          Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
      rcases Finset.exists_max_image RSet (fun sl' => (fib sl').card) hRSet_ne with
        ⟨sl', hsl'_mem, hsl'_max⟩
      have hcard_pigeon : S.card ^ N ≤ K * (fib sl').card := by
        rw [← hW_card]
        calc
          W.card ≤ (RSet.biUnion fib).card := Finset.card_le_card hW_sub
          _ ≤ ∑ x ∈ RSet, (fib x).card := Finset.card_biUnion_le
          _ ≤ ∑ _x ∈ RSet, (fib sl').card := Finset.sum_le_sum fun x hx => hsl'_max x hx
          _ = K * (fib sl').card := by simp [K]
      let rL := retList sl'
      let ℓ : ℕ := rL.length
      have hℓ_le : ℓ ≤ L_max := Finset.le_sup (f := fun x => (retList x).length) hsl'_mem
      let rVec : Fin ℓ → V := fun i => rL[i.val]'i.isLt
      have hrVec_ofFn : List.ofFn rVec = rL := ofFn_getElem_eq rL
      let extFn : (Fin (N * m) → V) → (Fin (N * m + ℓ) → V) := fun u => concatWords u rVec
      have hext_inj : Function.Injective extFn := by
        intro u₁ u₂ h
        funext i
        have hi := congrFun h (Fin.castAdd ℓ i)
        simpa [extFn] using hi
      have himg_sub : (fib sl').map ⟨extFn, hext_inj⟩ ⊆ acceptedWords A_scc (N * m + ℓ) := by
        intro w hw
        rcases Finset.mem_map.mp hw with ⟨u, hu_fib, rfl⟩
        rcases Finset.mem_filter.mp hu_fib with ⟨hu_W, hu_sl⟩
        have hrun_u : (autCarryTyped v₀ τ hτ hm S).runWord u q₀ = some (⟨0, hm⟩, sl') := by
          rw [← hu_sl]
          exact (hend_mem u hu_W).2
        have hrun_r : (autCarryTyped v₀ τ hτ hm S).runWord rVec (⟨0, hm⟩, sl') = some q₀ := by
          unfold TypedReversibleAutomaton.runWord
          rw [hrVec_ofFn]
          exact hretList_spec hsl'_mem
        have hrun_cat : (autCarryTyped v₀ τ hτ hm S).runWord (extFn u) q₀ = some q₀ := by
          dsimp only [extFn]
          rw [TypedReversibleAutomaton.runWord_concatWords, hrun_u, Option.bind, hrun_r]
        have hrun_bi : T_bi.runWord (extFn u) T_bi.init = some T_bi.init :=
          (biReach_runList_iff v₀ τ hτ hm S q₀ (List.ofFn (extFn u)) T_bi.init T_bi.init).mpr
            hrun_cat
        rw [← hA_eq, TypedReversibleAutomaton.mem_acceptedWords_toFinAutomaton]
        exact ⟨T_bi.init, rfl, hrun_bi⟩
      refine ⟨ℓ, hℓ_le, le_trans hcard_pigeon (Nat.mul_le_mul_left K ?_)⟩
      calc
        (fib sl').card = ((fib sl').map ⟨extFn, hext_inj⟩).card := (Finset.card_map _).symm
        _ ≤ (acceptedWords A_scc (N * m + ℓ)).card := Finset.card_le_card himg_sub
    have hScard_pos : 1 ≤ S.card := Finset.Nonempty.card_pos hSne
    have hgrow_ge_one : (1 : ℝ) ≤ growthRate A_scc := by
      apply Filter.le_limsup_of_frequently_le ?_ (isBoundedUnder_wordRate A_scc)
      rw [Filter.frequently_atTop]
      intro b
      let N : ℕ := b + 1
      rcases hpigeon N with ⟨ℓ, _, hcardN⟩
      have hpos_acc : 1 ≤ (acceptedWords A_scc (N * m + ℓ)).card := by
        by_contra hlt1
        have hz : (acceptedWords A_scc (N * m + ℓ)).card = 0 := by omega
        rw [hz, Nat.mul_zero] at hcardN
        have hpow_pos : 1 ≤ S.card ^ N := Nat.one_le_pow N S.card hScard_pos
        omega
      refine ⟨N * m + ℓ, ?_, ?_⟩
      · calc
          b ≤ N := Nat.le_succ b
          _ = N * 1 := (Nat.mul_one N).symm
          _ ≤ N * m := Nat.mul_le_mul_left N hm
          _ ≤ N * m + ℓ := Nat.le_add_right _ _
      · unfold wordRate
        calc
          (1 : ℝ) = (1 : ℝ) ^ ((1 : ℝ) / ((N * m + ℓ : ℕ) : ℝ)) := by simp
          _ ≤ ((acceptedWords A_scc (N * m + ℓ)).card : ℝ) ^
                ((1 : ℝ) / ((N * m + ℓ : ℕ) : ℝ)) :=
              Real.rpow_le_rpow zero_le_one (by exact_mod_cast hpos_acc) (by positivity)
    by_contra hlt_grow
    push Not at hlt_grow
    let target : ℝ := (S.card : ℝ) ^ ((1 : ℝ) / (m : ℝ))
    let r : ℝ := (growthRate A_scc + target) / 2
    have hr_gt_grow : growthRate A_scc < r := by dsimp [r]; linarith
    have hr_lt_target : r < target := by dsimp [r]; linarith
    have hr_ge_one : 1 ≤ r := by dsimp [r]; linarith
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge_one
    have hrm_lt : r ^ m < (S.card : ℝ) := by
      have hpow_lt : r ^ m < target ^ m :=
        pow_lt_pow_left₀ hr_lt_target hr_pos.le hm.ne'
      have htarget_m : target ^ m = (S.card : ℝ) := by
        dsimp only [target]
        rw [← Real.rpow_natCast _ m, ← Real.rpow_mul (Nat.cast_nonneg _),
          one_div_mul_cancel (Nat.cast_ne_zero.mpr hm.ne'), Real.rpow_one]
      rwa [htarget_m] at hpow_lt
    have hrm_pos : 0 < r ^ m := pow_pos hr_pos m
    let q : ℝ := (S.card : ℝ) / (r ^ m)
    have hq_gt_one : 1 < q := (one_lt_div hrm_pos).mpr hrm_lt
    let δ : ℝ := q - 1
    have hδ_pos : 0 < δ := sub_pos.mpr hq_gt_one
    have hr_le_grow : r ≤ growthRate A_scc := by
      apply Filter.le_limsup_of_frequently_le ?_ (isBoundedUnder_wordRate A_scc)
      rw [Filter.frequently_atTop]
      intro b
      let C : ℝ := (K : ℝ) * r ^ L_max
      let N : ℕ := max (b + 1) (Nat.ceil (C / δ))
      have hN_pos : 0 < N := lt_of_lt_of_le (Nat.succ_pos b) (le_max_left _ _)
      rcases hpigeon N with ⟨ℓ, hℓ_le, hcardN⟩
      let n : ℕ := N * m + ℓ
      have hn_pos : 0 < n := by
        have : 0 < N * m := Nat.mul_pos hN_pos hm
        omega
      have hn_ge_b : b ≤ n := by
        calc
          b ≤ b + 1 := Nat.le_succ b
          _ ≤ N := le_max_left _ _
          _ = N * 1 := (Nat.mul_one N).symm
          _ ≤ N * m := Nat.mul_le_mul_left N hm
          _ ≤ n := Nat.le_add_right _ _
      have hC_le_qN : C ≤ q ^ N := by
        have hceil : C / δ ≤ (N : ℝ) := by
          calc
            C / δ ≤ (Nat.ceil (C / δ) : ℝ) := Nat.le_ceil _
            _ ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
        have hC_le_Nδ : C ≤ (N : ℝ) * δ := (div_le_iff₀ hδ_pos).mp hceil
        have hbern : 1 + (N : ℝ) * δ ≤ (1 + δ) ^ N := bernoulli_pow hδ_pos.le N
        have h1δ : 1 + δ = q := by dsimp [δ]; ring
        rw [h1δ] at hbern
        linarith
      have hKrn_le : (K : ℝ) * r ^ n ≤ (S.card : ℝ) ^ N := by
        have hr_ell : r ^ ℓ ≤ r ^ L_max := pow_le_pow_right₀ hr_ge_one hℓ_le
        have hrn_eq : r ^ n = (r ^ m) ^ N * r ^ ℓ := by
          dsimp only [n]
          rw [pow_add, mul_comm N m, pow_mul]
        calc
          (K : ℝ) * r ^ n = (K : ℝ) * ((r ^ m) ^ N * r ^ ℓ) := by rw [hrn_eq]
          _ ≤ (K : ℝ) * ((r ^ m) ^ N * r ^ L_max) := by
              have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
              have hrmN_nn : 0 ≤ (r ^ m) ^ N := pow_nonneg hrm_pos.le N
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hr_ell hrmN_nn) hK_nn
          _ = C * (r ^ m) ^ N := by dsimp [C]; ring
          _ ≤ q ^ N * (r ^ m) ^ N :=
              mul_le_mul_of_nonneg_right hC_le_qN (pow_nonneg hrm_pos.le N)
          _ = (q * r ^ m) ^ N := (mul_pow q (r ^ m) N).symm
          _ = (S.card : ℝ) ^ N := by
              have hqrm : q * r ^ m = (S.card : ℝ) := div_mul_cancel₀ _ hrm_pos.ne'
              rw [hqrm]
      have hrn_le_acc : r ^ n ≤ ((acceptedWords A_scc n).card : ℝ) := by
        have hcast : (S.card : ℝ) ^ N ≤ (K : ℝ) * ((acceptedWords A_scc n).card : ℝ) := by
          exact_mod_cast hcardN
        have hK_posR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
        exact le_of_mul_le_mul_left (le_trans hKrn_le hcast) hK_posR
      refine ⟨n, hn_ge_b, ?_⟩
      unfold wordRate
      have hr_rpow : (r ^ n) ^ ((1 : ℝ) / (n : ℝ)) = r := by
        rw [← Real.rpow_natCast r n, ← Real.rpow_mul hr_pos.le,
          mul_one_div_cancel (Nat.cast_ne_zero.mpr hn_pos.ne'), Real.rpow_one]
      rw [← hr_rpow]
      exact Real.rpow_le_rpow (pow_nonneg hr_pos.le n) hrn_le_acc (by positivity)
    exact not_le_of_gt hr_gt_grow hr_le_grow
  · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    rw [hSempty, Finset.card_empty, Nat.cast_zero,
      Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr hm.ne'))]
    rcases nonempty_sccReversibleGrowthScoreSet G with ⟨r, ⟨k, M, s₀, hsc, hpass, rfl⟩⟩
    have h0 : (0 : ℝ) ≤ growthRate (singleStateAutomaton M s₀) := by
      apply Filter.le_limsup_of_frequently_le ?_
        (isBoundedUnder_wordRate (singleStateAutomaton M s₀))
      exact Filter.Frequently.of_forall (wordRate_nonneg (singleStateAutomaton M s₀))
    exact le_trans h0
      (le_csSup (bddAbove_sccReversibleGrowthScoreSet G) ⟨k, M, s₀, hsc, hpass, rfl⟩)

/-- **Exact Equality `Θ_REV^{SCC}(G) = Θ_REV(G) = Θ(G)` on All Finite Vertex-Transitive Graphs**:
For every nonempty finite simple vertex-transitive graph `G`, its reversible capacity — even when
restricted strictly to Meiburg's Section 3 normal form of strongly connected reversible partial
DFAs with single accepting state equal to the initial state (`accept = {init}`) passing Section 3.3
Algorithm 1 — equals its Shannon capacity. -/
theorem sccReversibleCapacity_eq_shannonCapacity_of_isVertexTransitive
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    (hvt : IsVertexTransitive G) :
    sccReversibleCapacity G = shannonCapacity G := by
  apply le_antisymm
  · exact le_trans (sccReversibleCapacity_le_reversibleCapacity G)
      (reversibleCapacity_le_shannonCapacity G)
  · unfold shannonCapacity
    have : Nonempty {n : ℕ // 0 < n} := ⟨⟨1, Nat.one_pos⟩⟩
    refine ciSup_le fun ⟨m, hm⟩ => ?_
    rcases (strongPower G m).exists_isNIndepSet_indepNum with ⟨S, hS, hcard⟩
    rw [← hcard]
    exact rpow_card_le_sccReversibleCapacity_of_isVertexTransitive hvt hm hS

/-- Cycle-graph corollary in strongly connected Algorithm-1 normal form (`n ≥ 1`). -/
theorem sccReversibleCapacity_cycleGraph (n : ℕ) [NeZero n] :
    sccReversibleCapacity (SimpleGraph.cycleGraph n) =
      shannonCapacity (SimpleGraph.cycleGraph n) :=
  sccReversibleCapacity_eq_shannonCapacity_of_isVertexTransitive (isVertexTransitive_cycleGraph n)

end
end TruthMines.ShannonCapacityComputability
