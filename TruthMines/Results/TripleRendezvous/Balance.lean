module

public import TruthMines.Results.TripleRendezvous.ReachablePairs
public import TruthMines.Results.TripleRendezvous.Plateau

/-!
# Balancing the two corank estimates

Write `d` for the maximum corank at a short time scale. Up to errors, the
two estimates give `4 T + 4 d² ≤ n²` and `2 T ≤ d²`. It is important that
they use the same time scale. We first choose a scale on which the corank
changes very little even after the time available is tripled.
-/

@[expose] public section

open TruthMines.Core.Automata
open Finset

namespace TruthMines.Results.TripleRendezvous

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q] {A : Automaton Q α}

/-- Pigeonhole on any geometric sequence of time scales. -/
lemma slow_growth_at (A : Automaton Q α) (N : ℕ) {K M : ℕ} (hK : 0 < K) (hM : 0 < M) :
    ∃ L, N ≤ L ∧ L ≤ K^M * N ∧
      A.maxCorankAtLength (K*L) ≤ A.maxCorankAtLength L + Fintype.card Q / M := by
  let s (i : ℕ) := K^i * N
  have hmono : Monotone s := fun _ _ h =>
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hK h)
  obtain ⟨i, hi, hstep⟩ := exists_calm_step
    (seq := fun i => A.maxCorankAtLength (s i))
    (fun i => A.maxCorankAtLength_mono (hmono (Nat.le_succ i)))
    (fun i => (A.maxCorankAtLength_lt_card (s i)).le) hM 0 1
  simp only [Nat.zero_add, Nat.mul_one] at hstep
  have hlo : N ≤ s i := by
    simpa [s] using hmono (Nat.zero_le i)
  have hmul : s (i+1) = K * s i := by simp only [s, pow_succ]; ring
  refine ⟨s i, hlo, hmono hi.le, ?_⟩
  rw [← hmul]
  omega

/-- A time scale with little room to lower the rank by composing short words. -/
lemma slow_growth (A : Automaton Q α) (P : ℕ) {M : ℕ} (hM : 0 < M) :
    ∃ L, 2*P + Fintype.card Q ≤ L ∧ L ≤ 3^M * (2*P + Fintype.card Q) ∧
      A.maxCorankAtLength (2*L + Fintype.card Q + 2*P) ≤
        A.maxCorankAtLength L + Fintype.card Q / M := by
  obtain ⟨L, hl, hu, hs⟩ :=
    slow_growth_at A (2*P + Fintype.card Q) (by decide : 0 < 3) hM
  exact ⟨L, hl, hu, (A.maxCorankAtLength_mono (by omega)).trans hs⟩

private lemma balance (hsync : A.IsSynchronizing) (hsc : A.IsStronglyConnected)
    (hn : 3 ≤ Fintype.card Q) {T L P b h r : ℕ} (hT : NoTriple A T)
    (hL : 2*P + Fintype.card Q ≤ L)
    (hslow : A.maxCorankAtLength (2*L + Fintype.card Q + 2*P) ≤
      A.maxCorankAtLength L + r)
    (hb : 0 < b) (herr : 4*b^2*r ≤ Fintype.card Q) (hsmall : 10*r < h)
    (hsep : 4*Fintype.card Q^2 ≤ b*h^2)
    (hP : b^b * Fintype.card Q < P) :
    12*T ≤ Fintype.card Q^2 + 4*(12*r + 4*h + b^b*(6*r))*Fintype.card Q + 48*L := by
  let t := T - (2*L + Fintype.card Q + 3*P)
  by_cases ht : 2*L + Fintype.card Q + 3*P ≤ T
  · have hlo := low_corank_bound hsync hsc hn hT (by omega : 1 ≤ L)
      (by dsimp [t]; omega : 2*L + Fintype.card Q + 3*P + t ≤ T) hslow hb herr hsmall hsep hP
    have hhi := high_corank_bound hsync hn hT (by omega : L ≤ T)
    rw [mul_assoc 4 _ (Fintype.card Q)]
    dsimp [t] at hlo
    omega
  · omega

/-- Choose the degree threshold first, then the packing bound, then the precision
of the rank estimate. All constants are uniform in the automaton and in `n`. -/
lemma parameters (k : ℕ) (hk : 0 < k) :
    ∃ D : ℕ, ∀ n : ℕ, 0 < n → ∃ b h M P : ℕ,
      0 < M ∧ 0 < b ∧ 4*b^2*(n/M) ≤ n ∧ 10*(n/M) < h ∧ 4*n^2 ≤ b*h^2 ∧
      b^b * n < P ∧ 3^M * (2*P + n) ≤ D*n ∧
      4*k*(12*(n/M) + 4*h + b^b*(6*(n/M))) ≤ n + 16*k := by
  let c := 32*k
  let b := 4*c^2
  let M := 4*b^2 + 10*c + 8*k*(12 + 6*b^b)
  have hc : 0 < c := by unfold c; positivity
  have hb : 0 < b := by unfold b; positivity
  have hM : 0 < M := by unfold M; positivity
  refine ⟨3^M * (2*(b^b+1) + 1), fun n hn =>
    ⟨b, n/c+1, M, (b^b+1)*n, hM, hb, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (Nat.mul_le_mul_right (n/M) (show 4*b^2 ≤ M by unfold M; omega)).trans
      (Nat.mul_div_le n M)
  · have h₁ := (Nat.mul_le_mul_right (n/M) (show 10*c ≤ M by unfold M; omega)).trans
      (Nat.mul_div_le n M)
    have h₂ : c*(10*(n/M)) ≤ n := by rwa [show c*(10*(n/M)) = 10*c*(n/M) by ring]
    exact Nat.lt_of_mul_lt_mul_left (h₂.trans_lt (Nat.lt_mul_div_succ n hc))
  · have hl := Nat.pow_le_pow_left (Nat.lt_mul_div_succ n hc).le 2
    rw [mul_pow] at hl
    exact (Nat.mul_le_mul_left 4 hl).trans (le_of_eq (by unfold b; ring))
  · rw [Nat.add_mul, one_mul]
    omega
  · exact le_of_eq (by ring)
  · have h₁ := (Nat.mul_le_mul_right (n/M)
      (show 8*k*(12 + 6*b^b) ≤ M by unfold M; omega)).trans (Nat.mul_div_le n M)
    have h₂ : 32*k*(n/c) ≤ n := Nat.mul_div_le n c
    linarith

/-- For every positive integer `k` there is a uniform linear error constant.
This is the strongly connected case of the triple rendezvous bound, in the
contrapositive formulation. -/
theorem noTriple_bound (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
      (A : Automaton Q α), A.IsSynchronizing → A.IsStronglyConnected →
      3 ≤ Fintype.card Q → ∀ T, NoTriple A T →
      12*k*T ≤ (k+1)*Fintype.card Q^2 + C*Fintype.card Q := by
  obtain ⟨D, hp⟩ := parameters k hk
  refine ⟨16*k + 48*k*D, ?_⟩
  intro Q α _ _ _ A hsync hsc hn T hT
  obtain ⟨b, h, M, P, hM, hb, herr, hsmall, hsep, hP, hscale, hcost⟩ :=
    hp (Fintype.card Q) (by omega)
  obtain ⟨L, hL, hu, hslow⟩ := slow_growth A P hM
  have h₁ := balance hsync hsc hn hT hL hslow hb herr hsmall hsep hP
  have h₂ := Nat.mul_le_mul_right (Fintype.card Q) hcost
  have h₃ := Nat.mul_le_mul_left (48*k) (hu.trans hscale)
  linarith [Nat.mul_le_mul_left k h₁]

end TruthMines.Results.TripleRendezvous
