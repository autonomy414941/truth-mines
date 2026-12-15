import TruthMines.SubcubicSynchronization.Scales

/-!
# An equivalent problem about the cost per state lost

A single slow compression can be followed by many cheap ones. To retain
exactly the subcubic question, charge for the total decrease produced by
each word. The reverse implication uses the two-sided comparisons from
`Optimal`, which also give a more restrictive equivalent problem.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.SubcubicSynchronization

universe u v

/-- Uniform little-o bound, using positive integer denominators for ε.
There is no bound on the alphabet and no connectivity assumption. -/
def Subcubic : Prop :=
  ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ {Q : Type u} {α : Type v}
    [Fintype Q] [DecidableEq Q] [Nonempty Q] (A : Automaton Q α),
    N ≤ Fintype.card Q → A.IsSynchronizing → k * A.resetThreshold ≤ Fintype.card Q ^ 3

variable {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
  {A : Automaton Q α} {k : ℕ}

/-- Losing `h` states costs at least `h*n²/k` letters. -/
def Slow (A : Automaton Q α) (k : ℕ) (S : Finset Q) : Prop :=
  ∀ u : List α, Fintype.card Q ^ 2 * (#S - #(A.image S u)) ≤ k * u.length

/-- A witness has both a long prefix already paid for and a linear
number of states still to remove. -/
structure Witness (A : Automaton Q α) (k : ℕ) (w : List α) : Prop where
  optimal : Optimal A (Fintype.card Q ^ 2 / k + 1) w
  long : Fintype.card Q ^ 3 / k < w.length
  large : Fintype.card Q < k * (rank A w - 1)

lemma Witness.slow {w : List α} (hw : Witness A k w) (hk : 0 < k) :
    Slow A k (A.image univ w) := by
  intro u
  have h := hw.optimal.sandwich [] u
  rw [List.nil_append, List.length_nil, zero_add] at h
  unfold rank at h
  rw [A.image_append] at h
  have he : Fintype.card Q ^ 2 ≤ k * (Fintype.card Q ^ 2 / k + 1) := by
    exact (Nat.lt_mul_div_succ _ hk).le
  exact (Nat.mul_le_mul_right _ he).trans (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left k h)

lemma Witness.independent {w : List α} (hw : Witness A k w) :
    A.IsMergeIndependent (Fintype.card Q ^ 2 / k) (A.image univ w) := by
  intro x hx y hy hm
  obtain ⟨hne,t,ht,he⟩ := A.mem_mergeNeighbors.mp hm
  exact hne (hw.optimal.append (Nat.lt_succ_of_le ht) hx hy he)

/-- A large slow set alone certifies a cubic lower bound. -/
theorem Slow.cubic [Nonempty Q] {S : Finset Q} (h : Slow A k S)
    (hs : A.IsSynchronizing) (hl : Fintype.card Q < k * (#S-1)) :
    Fintype.card Q ^ 3 < k^2 * A.resetThreshold := by
  obtain ⟨w, hw, hr⟩ := A.exists_resetWord_of_isSynchronizing hs
  have hc : #(A.image S w) ≤ 1 :=
    (card_le_card (A.image_subset_image (subset_univ S) w)).trans
      ((A.isResetWord_iff_card_image_univ_le_one w).mp hr)
  calc
    _ = Fintype.card Q ^ 2 * Fintype.card Q := by ring
    _ < Fintype.card Q ^ 2 * (k * (#S-1)) :=
      Nat.mul_lt_mul_of_pos_left hl (by have := Fintype.card_pos (α := Q); positivity)
    _ = k * (Fintype.card Q ^ 2 * (#S-1)) := by ring
    _ ≤ k * (k * w.length) := Nat.mul_le_mul_left k
      ((Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hc _)).trans (h w))
    _ = _ := by rw [hw,sq,Nat.mul_assoc]

private lemma budget {n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    k * (n^3/k + (n^2/k+1)*n + n^2*(n/k+1)) ≤ 5*n^3 := by
  have h₁ := Nat.mul_div_le (n^3) k
  have h₂ := Nat.mul_le_mul_right n (Nat.mul_div_le (n^2) k)
  have h₃ := Nat.mul_le_mul_left (n^2) (Nat.mul_div_le n k)
  have h₄ := Nat.mul_le_mul_right n hn
  have h₅ := Nat.mul_le_mul_left (n^2) hn
  have h₆ : n^2 ≤ n^3 := by
    rw [pow_succ n 2]
    exact Nat.le_mul_of_pos_right _ (hk.trans_le hn)
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

/-- A sufficiently large reset threshold always supplies a witness. -/
theorem exists_witness [Nonempty Q] (hs : A.IsSynchronizing) (hk : 0 < k)
    (hn : k ≤ Fintype.card Q) (hc : 5 * Fintype.card Q ^ 3 < k * A.resetThreshold) :
    ∃ w : List α, Witness A k w := by
  have h := Nat.lt_of_mul_lt_mul_left ((budget hk hn).trans_lt hc)
  obtain ⟨w, ho, hl, hr⟩ := exists_long_optimal hs _ _ _ h
  refine ⟨w,ho,hl,?_⟩
  exact (Nat.lt_mul_div_succ _ hk).trans_le (Nat.mul_le_mul_left k (by omega))


/-- The state-count threshold is allowed to be larger for general
automata, since their sink components may stay small. -/
private theorem of_strong (H : ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ {P : Type u} {β : Type v}
    [Fintype P] [DecidableEq P] [Nonempty P] (D : Automaton P β),
    N ≤ Fintype.card P → D.IsStronglyConnected → D.IsSynchronizing →
    k * D.resetThreshold ≤ Fintype.card P ^ 3) : Subcubic.{u,v} := by
  intro k hk
  obtain ⟨N,hN⟩ := H (2*k) (by omega)
  refine ⟨2*k*(N+1),?_⟩
  intro Q α _ _ _ A hn hs
  obtain ⟨q,hq⟩ := A.sinkFinset_nonempty_of_isSynchronizing hs
  let _ : Nonempty A.SinkState := ⟨⟨q,hq⟩⟩
  have hsync := A.sinkAutomaton_isSynchronizing hs
  let n := Fintype.card Q
  let m := Fintype.card A.SinkState
  have hmn : m ≤ n := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hsmall : 2*k*A.sinkAutomaton.resetThreshold ≤ n^3 := by
    rcases le_total N m with h | h
    · exact (hN _ h A.sinkAutomaton_isStronglyConnected hsync).trans
        (Nat.pow_le_pow_left hmn _)
    have hrt : A.sinkAutomaton.resetThreshold ≤ m^3 := by
      have := A.sinkAutomaton.six_mul_resetThreshold_le_cube_sub hsync
      unfold m
      omega
    calc
      _ ≤ 2*k*(m^3) := Nat.mul_le_mul_left _ hrt
      _ = 2*k*m*m^2 := by ring
      _ ≤ n*n^2 := Nat.mul_le_mul
        ((Nat.mul_le_mul_left _ (Nat.le_succ_of_le h)).trans hn) (Nat.pow_le_pow_left hmn _)
      _ = n^3 := by ring
  have hlarge : 2*k*(n - A.sinkFinset.card)^2 ≤ n^3 := by
    have hkn : 2*k ≤ n := (Nat.le_mul_of_pos_right _ (Nat.succ_pos N)).trans hn
    rw [show n^3 = n*n^2 by ring]
    exact Nat.mul_le_mul hkn (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have he := Nat.mul_le_mul_left (2*k) (A.resetThreshold_le_sq_add_sinkAutomaton hs)
  rw [Nat.mul_add, Nat.mul_assoc 2 k A.resetThreshold] at he
  unfold n at *
  omega

/-- It suffices to rule out two-sided optimal words in strongly
connected automata. -/
theorem subcubic_iff_no_witness : Subcubic.{u,v} ↔
    ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ {Q : Type u} {α : Type v}
      [Fintype Q] [DecidableEq Q] [Nonempty Q] (A : Automaton Q α),
      N ≤ Fintype.card Q → A.IsStronglyConnected → A.IsSynchronizing →
      ∀ w : List α, ¬ Witness A k w := by
  constructor
  · intro h k hk
    obtain ⟨N,hN⟩ := h (k^2) (by positivity)
    refine ⟨N,?_⟩
    intro Q α _ _ _ A hn _ hs w hw
    exact (hN A hn hs).not_gt ((hw.slow hk).cubic hs hw.large)
  · intro h
    apply of_strong
    intro k hk
    obtain ⟨N,hN⟩ := h (5*k) (by omega)
    refine ⟨max N (5*k),?_⟩
    intro Q α _ _ _ A hn hc hs
    obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
    by_contra! hrt
    have hrt' := Nat.mul_lt_mul_of_pos_left hrt (by decide : 0 < 5)
    rw [← Nat.mul_assoc] at hrt'
    obtain ⟨w, hw⟩ := exists_witness hs (by omega) hn₂ hrt'
    exact hN _ hn₁ hc hs w hw

/-- The amortized condition is equivalent to the full target even when
required for arbitrary sets and tested only in strongly connected automata. -/
theorem subcubic_iff_no_slow : Subcubic.{u,v} ↔
    ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ {Q : Type u} {α : Type v}
      [Fintype Q] [DecidableEq Q] [Nonempty Q] (A : Automaton Q α),
      N ≤ Fintype.card Q → A.IsStronglyConnected → A.IsSynchronizing →
      ∀ S : Finset Q, Fintype.card Q < k * (#S-1) → ¬ Slow A k S := by
  constructor
  · intro h k hk
    obtain ⟨N,hN⟩ := h (k^2) (by positivity)
    refine ⟨N,?_⟩
    intro Q α _ _ _ A hn _ hs S hS hslow
    exact (hN A hn hs).not_gt (hslow.cubic hs hS)
  · intro h
    apply subcubic_iff_no_witness.mpr
    intro k hk
    obtain ⟨N,hN⟩ := h k hk
    refine ⟨N,?_⟩
    intro Q α _ _ _ A hn hc hs w hw
    exact hN A hn hc hs _ hw.large (hw.slow hk)


/-- For any fixed accuracy function one can also insist on an image with
uniformly sparse graphs at a quadratic time. The constant `B` is chosen
before the automaton, the witness and even the number of states. -/
theorem witness_sparse (k : ℕ) (hk : 0 < k) (f : ℕ → ℕ) (hf : ∀ i, 0 < f i) :
    ∃ B > 0, ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q] [Nonempty Q]
      (A : Automaton Q α), k * B ≤ Fintype.card Q →
      A.IsStronglyConnected → A.IsSynchronizing → ∀ w : List α, Witness A k w →
      ∃ c, 0 < c ∧ c ≤ B ∧ ∃ (v : List α) (e : ℕ), v.length ≤ Fintype.card Q ^ 2 / (k*c) ∧
        Returns A v (Fintype.card Q ^ 2 / (k*B)) e ∧ f c * e ≤ Fintype.card Q ∧
        ∀ u : List α, u.length ≤ Fintype.card Q ^ 2 / (k*c) →
          f c * topDegree A (A.image (A.image univ v) u) (Fintype.card Q ^ 2 / (k*c))
            ≤ Fintype.card Q := by
  obtain ⟨B,hB,h⟩ := sparse_images k hk f hf
  refine ⟨B,hB,?_⟩
  intro Q α _ _ _ A hn hc hs w hw
  have ht : B * Fintype.card Q ≤ Fintype.card Q ^ 2 / k := by
    rw [Nat.le_div_iff_mul_le hk, Nat.mul_comm _ k, ← Nat.mul_assoc, sq]
    exact Nat.mul_le_mul_right _ hn
  have hsize := hw.large.le.trans (Nat.mul_le_mul_left k (Nat.sub_le _ _))
  obtain ⟨c,hc₁,hc₂,v,e,hv,hr,he,hdeg⟩ := h A _ _ hc hs ht hsize hw.independent
  simp only [Nat.div_div_eq_div_mul] at hv hr hdeg
  exact ⟨c,hc₁,hc₂,v,e,hv,hr,he,hdeg⟩

end TruthMines.SubcubicSynchronization
