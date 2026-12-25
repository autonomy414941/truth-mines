module

public import TruthMines.Results.GraphReconstruction.Posterior
public import TruthMines.Results.GraphReconstruction.Reports

/-!
# Worst-case list bounds for the vertex reconstruction conjecture

For a fixed report of n cards, count pairwise nonisomorphic n-vertex
graphs agreeing with at least t of the cards. The agreement need not
occur at the same slots for different candidates. At t = n this bounds
the size of an arbitrary equivalence class under deck equality.
-/

@[expose] public section

open SimpleGraph Finset
open scoped Classical

namespace TruthMines.Results.GraphReconstruction

open Projection

variable {V ι : Type*}

private def matrix (G : ι → SimpleGraph V) (x : ι × Equiv.Perm V) (e : V × V) : Prop :=
  (G x.1).Adj (x.2 e.1) (x.2 e.2)

private theorem separates (G : ι → SimpleGraph V)
    (hpair : ∀ i j, Nonempty (G i ≃g G j) → i = j)
    (x y : ι × Equiv.Perm V) (h : matrix G x = matrix G y) : x.1 = y.1 := by
  refine hpair _ _ ⟨⟨x.2.symm.trans y.2, ?_⟩⟩
  intro a b
  have he := (congrFun h (x.2.symm a, x.2.symm b)).symm
  simpa only [matrix, Equiv.trans_apply, Equiv.apply_symm_apply] using Iff.of_eq he

variable [Fintype V]

private noncomputable def positions (v : V) : Finset (V × V) :=
  univ.filter fun e => e.1 ≠ v ∧ e.2 ≠ v

private theorem erased_twice {I : Type*} (D : V → Finset I) (e : I) (a b : V)
    (h : ∀ v, v ≠ a → v ≠ b → e ∈ D v) :
    (univ.filter fun v => e ∉ D v).card ≤ 2 := by
  have hs : (univ.filter fun v => e ∉ D v) ⊆ {a, b} := by
    intro v hv
    by_contra he
    simp only [mem_insert, mem_singleton, not_or] at he
    exact (mem_filter.mp hv).2 (h v he.1 he.2)
  exact (card_le_card hs).trans (by simpa using card_insert_le a ({b} : Finset V))

private theorem matches_per_sample (S : Finset V) (p : Equiv.Perm V)
    (good : V → Prop) (hg : ∀ v, good v ↔ p v ∈ S) :
    (univ.filter good).card = S.card := by
  have he : univ.filter good = univ.filter fun v => p v ∈ S :=
    filter_congr fun v _ => hg v
  rw [he, card_filter, Equiv.sum_comp p (fun v => if v ∈ S then (1 : ℕ) else 0)]
  simp

omit [Fintype V] in
private theorem inject_report (v : V) (S : Finset V) (f : V → Equiv.Perm V)
    (hf : Set.InjOn (fun a => f a a) S) :
    Set.InjOn (fun p : Equiv.Perm V => p.trans (f (p v))) {p | p v ∈ S} := by
  intro p hp q hq h
  have he : p v = q v := hf hp hq (congrArg (fun r : Equiv.Perm V => r v) h)
  change p.trans (f (p v)) = q.trans (f (q v)) at h
  rw [he] at h
  ext a
  exact (f (q v)).injective (congrArg (fun r : Equiv.Perm V => r a) h)

private def report_view (D : V → SimpleGraph V) (v : V) (q : Equiv.Perm V) (e : V × V) : Prop :=
  (e.1 ≠ v ∧ e.2 ≠ v) ∧ (D (q v)).Adj (q e.1) (q e.2)

private theorem transport (G : ι → SimpleGraph V) (D : V → SimpleGraph V)
    (v : V) (i : ι) (p f : Equiv.Perm V)
    (h : ∀ a, a ≠ p v → ∀ b, b ≠ p v →
      ((G i).Adj a b ↔ (D (f (p v))).Adj (f a) (f b))) :
    view (matrix G) (positions v) (i, p) = report_view D v (p.trans f) := by
  funext e
  apply propext
  simp only [view, matrix, positions, mem_filter, mem_univ, true_and, report_view,
    Equiv.trans_apply]
  exact and_congr_right fun he => h _ (p.injective.ne he.1) _ (p.injective.ne he.2)

private theorem integer_bound {m n t : ℕ} (hm : 0 < m) (hn : 0 < n) (ht : 3 ≤ t)
    (hl : (t : ℝ) * Real.log (m * (t : ℝ) / n) ≤ 2 * Real.log (m * (n.factorial : ℝ))) :
    m ^ (t - 2) * t ^ t ≤ n.factorial ^ 2 * n ^ t := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht' : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have he : (m : ℝ) ^ (t - 2) * (t : ℝ) ^ t ≤ (n.factorial : ℝ) ^ 2 * (n : ℝ) ^ t := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_div (mul_pos hm' ht').ne' hn'.ne', Real.log_mul hm'.ne' ht'.ne',
      Real.log_mul hm'.ne' hf.ne'] at hl
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
      Nat.cast_sub (show 2 ≤ t by omega), Nat.cast_ofNat]
    linarith
  exact_mod_cast he

variable [Fintype ι]

/-- At least t common cards with a fixed multiset of n cards, with
multiplicity. The multiset can be arbitrary. The list bound is polynomial
in n for any fixed positive lower bound on the fraction of agreement. -/
theorem reconstruction_list_bound_aux {t : ℕ} (ht : 3 ≤ t) (D : V → SimpleGraph V)
    (G : ι → SimpleGraph V) (hpair : ∀ i j, Nonempty (G i ≃g G j) → i = j)
    (h : ∀ i, MatchesReport (G i) D t) :
    (Fintype.card ι) ^ (t - 2) * t ^ t ≤
      (Fintype.card V).factorial ^ 2 * (Fintype.card V) ^ t := by
  by_cases hm : Fintype.card ι = 0
  · rw [hm, zero_pow (show t - 2 ≠ 0 by omega), zero_mul]
    exact Nat.zero_le _
  have hm' := Nat.pos_of_ne_zero hm
  have : Nonempty ι := Fintype.card_pos_iff.mp hm'
  choose S hS f hf hj using fun i => (h i).on_labels
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have ht' : 0 < t := by omega
  have hn : 0 < Fintype.card V := ht'.trans_le ((hS i₀) ▸ card_le_univ (S i₀))
  have : Nonempty V := Fintype.card_pos_iff.mp hn
  have hl := list_log (matrix G) positions (fun v x => x.2 v ∈ S x.1) (report_view D)
    (fun v i p => p.trans (f i (p v))) (separates G hpair)
    (fun e => erased_twice positions e e.1 e.2 fun _ ha hb =>
      mem_filter.mpr ⟨mem_univ _, Ne.symm ha, Ne.symm hb⟩) ht'
    (fun x => (matches_per_sample (S x.1) x.2 _ (fun _ => Iff.rfl)).trans (hS x.1))
    (fun v i => inject_report v (S i) (f i) (hf i))
    (fun v i p hp => transport G D v i p _ (hj i (p v) hp))
  rw [Fintype.card_perm] at hl
  exact integer_bound hm' hn ht hl

/-- All candidates have the same ordinary vertex deck. No hypotheses
on the degree sequence, symmetries or distinctness of cards. -/
theorem reconstruction_multiplicity_aux (hn : 3 ≤ Fintype.card V)
    (H : SimpleGraph V) (G : ι → SimpleGraph V)
    (hpair : ∀ i j, Nonempty (G i ≃g G j) → i = j) (h : ∀ i, SameDeck (G i) H) :
    (Fintype.card ι) ^ (Fintype.card V - 2) ≤ (Fintype.card V).factorial ^ 2 :=
  Nat.le_of_mul_le_mul_right
    (reconstruction_list_bound_aux hn (fun _ => H) G hpair (fun i => (h i).matchesReport))
    (pow_pos (by omega) _)

private theorem factorial_bound {n : ℕ} (hn : 5 ≤ n) : n.factorial ≤ n ^ (n - 2) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ, show n + 1 - 2 = n - 2 + 1 by omega, pow_succ, mul_comm]
    exact Nat.mul_le_mul_right _ (ih.trans (Nat.pow_le_pow_left (Nat.le_succ n) _))

/-- The worst-case number of unlabelled realizations of one vertex deck
is at most quadratic. The conjecture would replace this bound by one. -/
theorem reconstruction_quadratic_aux (hn : 5 ≤ Fintype.card V)
    (H : SimpleGraph V) (G : ι → SimpleGraph V)
    (hpair : ∀ i j, Nonempty (G i ≃g G j) → i = j) (h : ∀ i, SameDeck (G i) H) :
    Fintype.card ι ≤ (Fintype.card V) ^ 2 := by
  apply (Nat.pow_le_pow_iff_left (show Fintype.card V - 2 ≠ 0 by omega)).mp
  refine (reconstruction_multiplicity_aux (by omega) H G hpair h).trans ?_
  rw [← pow_mul, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (factorial_bound hn) _

end TruthMines.Results.GraphReconstruction
