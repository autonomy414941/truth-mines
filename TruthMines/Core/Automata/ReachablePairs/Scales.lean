module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import TruthMines.Core.Automata.MergeGraph

/-!
# Uniform scales for reachable-pair counting

On a geometric sequence of time scales the maximum corank changes slowly
at a suitable step. The accompanying parameter choice supplies the
degree, packing, and corank precision bounds with a uniform linear error.
-/

@[expose] public section

open TruthMines.Core.Automata Finset

namespace TruthMines.Core.Automata.ReachablePairs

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

/-- Choose the degree threshold first, then the packing bound, then the precision
of the rank estimate. All constants are uniform in the automaton and in `n`. -/
lemma exists_uniform_scale_parameters (k : ℕ) (hk : 0 < k) :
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

end TruthMines.Core.Automata.ReachablePairs
