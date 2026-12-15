import TruthMines.CompressWithAnother.Closure
import TruthMines.TripleRendezvous.ReachablePairs

/-!
# Covering all reachable pairs by closures

A packing estimate bounds the number of different closures at step zero.
At subsequent steps these classes can merge. We activate a representative's
closure when a word of length at most the step index has the same closure.
There is a step at which all the activated sets are stationary. They then
cover the images of `R` under arbitrary words.
-/

open TruthMines.CernyCubicResetBound TruthMines.TripleRendezvous Finset
open scoped Classical

namespace TruthMines.CompressWithAnother

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
  {R : Finset Q} {t P h b e k : ℕ}

private lemma cover_all (hR : R.Nonempty)
    {J : Finset (List α)} (hP : J.card * Fintype.card Q < P)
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
  obtain ⟨i, hi, hstep⟩ := simultaneous_step J U hmono hP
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

/-- Count all fast ordered pairs appearing together in any image of `R`,
assuming only loss and degree bounds on short images. -/
lemma sparse_reachable_count (hn : 0 < Fintype.card Q) (hR : R.Nonempty)
    (hb : 0 < b) (herr : 2*b^2*e ≤ Fintype.card Q)
    (hsep : 4*Fintype.card Q^2 ≤ b*h^2)
    (hP : b^b * Fintype.card Q < P)
    (hloss : ∀ w : List α, w.length ≤ 2*P → R.card ≤ #(A.image R w) + e)
    (hd : ∀ w : List α, w.length ≤ P → ∀ x ∈ A.image R w,
      #(neighbors (A.AreMergedWithin (t+P)) (A.image R w) x) ≤ e) :
    #(edges (Reachable A R t) univ univ) ≤
      (Fintype.card Q - (R.card - (h+2*e) - e) + 2)^2 + b^b * e * Fintype.card Q := by
  let k := R.card - (h+2*e)
  let H := fun u => hull A R t P k 0 (A.image R u)
  have packing (S : Finset (List α)) (hs : ∀ w ∈ S, w.length ≤ P)
      (hdiff : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ H u = H v) : S.card ≤ b^b := by
    apply packing_bound (X := A.image R) (E := A.AreMergedWithin (t+P)) hn hb herr S
      (fun w hw => hd w (hs w hw))
    intro u hu v hv hne
    refine hsep.trans (Nat.mul_le_mul_left b (le_of_not_gt fun hlt => ?_))
    exact hdiff u hu v hv hne (hull_eq_of_cross (hs _ hu) (hs _ hv) hloss hd hlt)
  obtain ⟨J, hJ, hlen, hrep⟩ := exists_representatives (fun u : List α => u.length ≤ P)
    (fun u v => H u = H v) (fun _ _ => rfl) (fun _ _ _ _ he => he.symm) packing
  obtain ⟨U, hcover, hg⟩ := cover_all (t := t) (k := k) hR
    ((Nat.mul_le_mul_right _ hJ).trans_lt hP) hrep hloss
  have hdeg (j : List α) (hj : j ∈ J) (x : Q) (hx : x ∈ A.image R j) :
      #(neighbors (A.AreMergedWithin t) (A.image R j) x) ≤ e := by
    refine le_trans (card_le_card ?_) (hd j (hlen j hj) x hx)
    intro y hy
    obtain ⟨hy, he⟩ := mem_neighbors.mp hy
    exact mem_neighbors.mpr ⟨hy, A.areMergedWithin_mono (Nat.le_add_right _ _) he⟩
  have hu := generated_count (S := edges (Reachable A R t) univ univ)
    (A.not_areMergedWithin_self t) (fun _ _ => A.areMergedWithin_symm) hdeg hg
    (by rintro ⟨x,y⟩ he; exact (mem_edges.mp he).2.2.1)
    (by
      rintro ⟨x,y⟩ he
      obtain ⟨w, hx, hy⟩ := (mem_edges.mp he).2.2.2
      obtain ⟨j, hj, hs⟩ := hcover w
      exact ⟨j, hj, hs hx, hs hy⟩)
  exact hu.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hJ)) _)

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

end TruthMines.CompressWithAnother
