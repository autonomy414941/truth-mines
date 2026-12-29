module

public import TruthMines.Core.Combinatorics.FiniteRelationCounting
public import TruthMines.Core.Automata.ReachablePairs.Closure
public import TruthMines.Core.Automata.ReachablePairs.Basic
public import TruthMines.Core.Combinatorics.FiniteRelationPacking

/-!
# Covering all reachable pairs by closures

A packing estimate bounds the number of different closures at step zero.
At subsequent steps these classes can merge. We activate a representative's
closure when a word of length at most the step index has the same closure.
There is a step at which all the activated sets are stationary. They then
cover the images of `R` under arbitrary words.
-/

@[expose] public section

open TruthMines.Core.Automata TruthMines.Core.Combinatorics.FiniteRelationPacking Finset
open scoped Classical

open TruthMines.Core.Combinatorics.FiniteRelationCounting

namespace TruthMines.Core.Automata.ReachablePairs

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
  {R : Finset Q} {t P h b e k : ℕ}

private lemma cover_all (hR : R.Nonempty)
    {J : Finset (List α)} {q : ℕ} (hP : J.card * (Fintype.card Q - q) < P)
    (hlarge : ∀ j ∈ J, q < #(A.image R j))
    (hrep : ∀ u : List α, u.length ≤ P → ∃ j ∈ J,
      hull A R t P k 0 (A.image R u) = hull A R t P k 0 (A.image R j))
    (hloss : ∀ w : List α, w.length ≤ 2*P → R.card ≤ #(A.image R w) + e) :
    ∃ U : List α → Finset Q, (∀ w : List α, ∃ j ∈ J, A.image R w ⊆ U j) ∧
      ∀ j ∈ J, Generated (A.AreMergedWithin t) (k-e) (A.image R j) (U j) := by
  let H := fun i w => hull A R t P k i (A.image R w)
  let Active := fun (i : ℕ) j => ∃ u : List α, u.length ≤ i ∧ H i u = H i j
  let U := fun i j => if Active i j then H i j else ∅
  have hmono (i : ℕ) (j : List α) : U i j ⊆ U (i+1) j := by
    by_cases ha : Active i j
    · have ha' : Active (i+1) j := by
        obtain ⟨u, hu, he⟩ := ha
        exact ⟨u, by omega, hull_eq_step he⟩
      simp only [U, ite_eq_left ha, ite_eq_left ha']
      exact hull_step
    · simp [U, ha]
  have hsize (i : ℕ) (j : List α) (hj : j ∈ J) (hn : (U i j).Nonempty) : q < #(U i j) := by
    by_cases ha : Active i j
    · simp only [U, ite_eq_left ha]
      exact lt_of_lt_of_le (hlarge j hj) (card_le_card subset_hull)
    · simp [U, ha] at hn
  obtain ⟨i, hi, hstep⟩ := simultaneous_step_above J U hmono hsize hP
  have cover (u : List α) (hu : u.length ≤ i+1) : ∃ j ∈ J, H (i+1) u = U i j := by
    obtain ⟨j, hj, he⟩ := hrep u (by omega)
    have hall (l : ℕ) : H l u = H l j := by
      induction l with
      | zero => exact he
      | succ l ih => exact hull_eq_step ih
    have ha : Active (i+1) j := ⟨u, hu, hall _⟩
    exact ⟨j, hj, by rw [← hstep j hj]; simp only [U, ite_eq_left ha, hall]⟩
  refine ⟨U i, ?_, ?_⟩
  · intro w
    induction w using List.reverseRecOn with
    | nil =>
      obtain ⟨j, hj, he⟩ := cover [] (by simp)
      exact ⟨j, hj, by rw [← he]; exact subset_hull⟩
    | append_singleton w a ih =>
      obtain ⟨j, hj, hs⟩ := ih
      have ha : Active i j := by
        by_contra hn
        have hn' := (A.image_nonempty hR w).mono hs
        simp [U, hn] at hn'
      simp only [U, ite_eq_left ha] at hs
      obtain ⟨u, hu, he⟩ := ha
      rw [← he] at hs
      obtain ⟨j', hj', he'⟩ := cover (u ++ [a]) (by simpa using hu)
      refine ⟨j', hj', ?_⟩
      rw [A.image_append, ← he']
      dsimp only [H]
      rw [A.image_append]
      exact (A.image_subset_image hs [a]).trans (hull_letter hi a)
  · intro j _
    by_cases ha : Active i j
    · simp only [U, ite_eq_left ha]
      exact hull_generated hi.le hloss
    · simp only [U, ite_eq_right ha]
      exact fun _ _ _ => empty_subset _

/-- Use a packing hypothesis and a bound on the actual number of seed edges.
A lower bound on short image size reduces the time needed to stabilize. -/
lemma reachable_count_of_packing {q cost N : ℕ} (hR : R.Nonempty)
    (hP : N * (Fintype.card Q - q) < P)
    (hlarge : ∀ w : List α, w.length ≤ P → q < #(A.image R w))
    (hcost : ∀ w : List α, w.length ≤ P →
      #(Rel.interedges (A.AreMergedWithin (t+P)) (A.image R w) (A.image R w)) ≤ cost)
    (hpack : ∀ S : Finset (List α), (∀ w ∈ S, w.length ≤ P) →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v →
        h^2 ≤ #(Rel.interedges (A.AreMergedWithin (t+P)) (A.image R u) (A.image R v))) →
      S.card ≤ N)
    (hloss : ∀ w : List α, w.length ≤ 2*P → R.card ≤ #(A.image R w) + e)
    (hd : ∀ w : List α, w.length ≤ P → ∀ x ∈ A.image R w,
      #(bipartiteAbove (A.AreMergedWithin (t+P)) (A.image R w) x) ≤ e) :
    #(Rel.interedges (Reachable A R t) univ univ) ≤
      (Fintype.card Q - (R.card - (h+2*e) - e) + 2)^2 + N * cost := by
  let k := R.card - (h+2*e)
  let H := fun u => hull A R t P k 0 (A.image R u)
  have packing (S : Finset (List α)) (hs : ∀ w ∈ S, w.length ≤ P)
      (hdiff : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ H u = H v) : S.card ≤ N := by
    apply hpack S hs
    intro u hu v hv hne
    refine le_of_not_gt fun hlt => ?_
    exact hdiff u hu v hv hne (hull_eq_of_cross (hs _ hu) (hs _ hv) hloss hd hlt)
  obtain ⟨J, hJ, hlen, hrep⟩ := exists_representatives (fun u : List α => u.length ≤ P)
    (fun u v => H u = H v) (fun _ _ => rfl) (fun _ _ _ _ he => he.symm) packing
  obtain ⟨U, hcover, hg⟩ := cover_all (t := t) (k := k) hR
    ((Nat.mul_le_mul_right _ hJ).trans_lt hP) (fun j hj => hlarge j (hlen j hj)) hrep hloss
  have hseed (j : List α) (hj : j ∈ J) :
      #(Rel.interedges (A.AreMergedWithin t) (A.image R j) (A.image R j)) ≤ cost :=
    (card_le_card (interedges_mono_rel (fun _ _ => A.areMergedWithin_mono (Nat.le_add_right t P))
      (subset_refl _) (subset_refl _))).trans (hcost j (hlen j hj))
  have hu := generated_count_of_cost (S := Rel.interedges (Reachable A R t) univ univ)
    (A.not_areMergedWithin_self t) (fun _ _ => A.areMergedWithin_symm) hseed hg
    (by rintro ⟨x,y⟩ he; exact (Rel.mk_mem_interedges_iff.mp he).2.2.1)
    (by
      rintro ⟨x,y⟩ he
      obtain ⟨w, hx, hy⟩ := (Rel.mk_mem_interedges_iff.mp he).2.2.2
      obtain ⟨j, hj, hs⟩ := hcover w
      exact ⟨j, hj, hs hx, hs hy⟩)
  exact hu.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hJ) _)

/-- Count all fast ordered pairs appearing together in any image of `R`,
assuming only loss and degree bounds on short images. -/
lemma sparse_reachable_count (hn : 0 < Fintype.card Q) (hR : R.Nonempty)
    (hb : 0 < b) (herr : 2*b^2*e ≤ Fintype.card Q)
    (hsep : 4*Fintype.card Q^2 ≤ b*h^2)
    (hP : b^b * Fintype.card Q < P)
    (hloss : ∀ w : List α, w.length ≤ 2*P → R.card ≤ #(A.image R w) + e)
    (hd : ∀ w : List α, w.length ≤ P → ∀ x ∈ A.image R w,
      #(bipartiteAbove (A.AreMergedWithin (t+P)) (A.image R w) x) ≤ e) :
    #(Rel.interedges (Reachable A R t) univ univ) ≤
      (Fintype.card Q - (R.card - (h+2*e) - e) + 2)^2 + b^b * e * Fintype.card Q := by
  rw [mul_assoc (b^b)]
  refine reachable_count_of_packing (q := 0) hR hP
    (fun w _ => card_pos.mpr (A.image_nonempty hR w)) ?_ ?_ hloss hd
  · intro w hw
    rw [mul_comm e]
    exact (count_le_of_degree (hd w hw)).trans (Nat.mul_le_mul_right _ (card_le_univ _))
  · intro S hs hc
    exact packing_bound hn hb herr S (fun w hw => hd w (hs w hw))
      (fun u hu v hv hne => hsep.trans (Nat.mul_le_mul_left b (hc u hu v hv hne)))

/-- Express the closure bound as the square of the corank plus the
linear cost of the errors in degree and rank. -/
lemma square_estimate {n m c : ℕ} (hn : 2 ≤ n) (hc : m + c = n)
    (hu : 2*t ≤ (n - (m - (h+2*e) - e) + 2)^2 + b^b*e*n) :
    2*t ≤ c^2 + (3*h + 9*e + 6 + b^b*e)*n := by
  let s := n - (m - (h+2*e) - e) + 2
  have hs : s ≤ c + (h + 3*e + 2) := by unfold s; omega
  have hs' : s + c ≤ 3*n := by unfold s; omega
  have hsqr : s^2 ≤ c^2 + (h + 3*e + 2)*(3*n) := by
    have hmul := Nat.mul_le_mul_right (s+c) hs
    have hmul' := Nat.mul_le_mul_left (h+3*e+2) hs'
    linarith only [hmul, hmul']
  change 2*t ≤ s^2 + b^b*e*n at hu
  change 2*t ≤ c^2 + (3*h + 9*e + 6 + b^b*e)*n
  linarith only [hu, hsqr]

end TruthMines.Core.Automata.ReachablePairs
