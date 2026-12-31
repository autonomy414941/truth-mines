module

public import TruthMines.Core.Combinatorics.GraphSpectrum.Maximum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-!
# Partial maps on graphs with infinite alphabets

A finite family of partial maps with coverage at least b/a everywhere
costs a factor at most a/b at every spectral point. To count uncovered
words it suffices to count their sequences of incidence patterns, of
which there are finitely many even on an infinite alphabet.
-/

@[expose] public noncomputable section

open TruthMines.Core.Combinatorics.GraphSpectrum Finset
open scoped Classical

namespace TruthMines.Results.GraphCompleteness

variable {G H : Graph} {F : Graph → ℝ} {C : Type} [Fintype C]

open scoped Cardinal in
theorem power_eligible (g : G.Eligible) (n : ℕ) : (G.power n).Eligible := by
  obtain ⟨T, t, f, hf⟩ := g.target
  apply Graph.eligible_of_target _ (t.power n)
    (show (G.power n).Maps (T.power n) from
      ⟨fun x i => f (x i), by rintro x y ⟨i, e⟩; exact ⟨i, hf e⟩⟩)
  change #(Fin n → G.V) ≤ 𝔠
  simp only [Cardinal.mk_arrow, Cardinal.lift_id]
  exact (Cardinal.power_le_power_right g.1).trans
    ((Cardinal.power_le_power_left Cardinal.continuum_ne_zero
      Cardinal.mk_le_aleph0).trans_eq Cardinal.continuum_power_aleph0)

theorem power_eval (s : Spectral Graph.Eligible F) (g : G.Eligible) (n : ℕ) :
    F (G.power n) = F G ^ n := by
  induction n with
  | zero =>
    have u : (Graph.power G 0).Maps (.clique 1) := by
      refine ⟨fun _ => (0 : Fin 1), ?_⟩
      rintro _ _ ⟨i, _⟩
      exact Fin.elim0 i
    have v : (Graph.clique 1).Maps (G.power 0) := by
      exact ⟨fun _ => Fin.elim0, fun x y e => False.elim
        (e.ne (Subsingleton.elim (α := Fin 1) x y))⟩
    have a := (Graph.small_clique 1).eligible
    have eq := (s.mono (power_eligible g 0) a u).antisymm (s.mono a (power_eligible g 0) v)
    simpa [s.norm] using eq
  | succ n ih =>
    have u : (G.power (n+1)).Maps (G.prod (G.power n)) := by
      refine ⟨fun x => (x 0, fun i => x i.succ), ?_⟩
      rintro x y ⟨i, e⟩
      cases i using Fin.cases with
      | zero => exact Or.inl e
      | succ i => exact Or.inr ⟨i, e⟩
    have v : (G.prod (G.power n)).Maps (G.power (n+1)) := by
      refine ⟨fun x => Fin.cons (α := fun _ => G.V) x.1 x.2, ?_⟩
      rintro x y (e|⟨i,e⟩)
      · exact ⟨0,e⟩
      · exact ⟨i.succ,e⟩
    have a := power_eligible g (n+1)
    have b := g.prod (power_eligible g n)
    rw [(s.mono a b u).antisymm (s.mono b a v), s.mul g (power_eligible g n), ih, pow_succ']

private abbrev Pattern (C : Type) (b : ℕ) := {u : Finset C // b ≤ #u}

private theorem lists {b : ℕ} (p : 0 < b) (h : b ≤ Fintype.card C) (n : ℕ) :
    ∃ (t : ℕ) (w : Fin t → Fin n → C),
      (t : ℝ) ≤ 2 * (Fintype.card (Pattern C b)*n + 1) * ((Fintype.card C : ℝ) / b)^n ∧
      ∀ x : Fin n → Pattern C b, ∃ j, ∀ i, w j i ∈ (x i).val := by
  let m := Fintype.card (Pattern C b)
  obtain ⟨t, ht, bound⟩ := trials m n (Nat.pow_pos p : 0 < b^n) (Nat.pow_le_pow_left h n)
  let A (x : Fin n → Pattern C b) := Fintype.piFinset fun i => (x i).val
  have large (x : Fin n → Pattern C b) : b^n ≤ #(A x) := by
    unfold A
    rw [Fintype.card_piFinset]
    have hprod := prod_le_prod (s := (univ : Finset (Fin n))) (f := fun _ => b)
      (g := fun i => #((x i).val)) (fun i _ => (x i).property)
    simpa using hprod
  let bad (x : Fin n → Pattern C b) := Fintype.piFinset fun _ : Fin t => univ \ A x
  have few : #(univ.biUnion bad) < #(univ : Finset (Fin t → Fin n → C)) := calc
    _ ≤ ∑ x, #(bad x) := card_biUnion_le
    _ ≤ ∑ _ : Fin n → Pattern C b, (Fintype.card C ^ n - b^n)^t := by
      apply sum_le_sum
      intro x _
      unfold bad
      rw [Fintype.card_piFinset_const, card_sdiff_of_subset (subset_univ _),
        card_univ, Fintype.card_pi_const]
      exact Nat.pow_le_pow_left (Nat.sub_le_sub_left (large x) _) _
    _ = m^n * (Fintype.card C ^ n - b^n)^t := by simp [m]
    _ < (Fintype.card C ^ n)^t := ht
    _ = _ := by simp
  obtain ⟨w, _, ok⟩ := exists_mem_notMem_of_card_lt_card few
  refine ⟨t, w, by simpa only [m, div_pow, Nat.cast_pow] using bound, ?_⟩
  intro x
  have hit : ∃ j, w j ∈ A x := by
    by_contra! e
    exact ok <| mem_biUnion.mpr ⟨x, mem_univ _, Fintype.mem_piFinset.mpr fun j =>
      mem_sdiff.mpr ⟨mem_univ _, e j⟩⟩
  obtain ⟨j, hj⟩ := hit
  exact ⟨j, Fintype.mem_piFinset.mp hj⟩

theorem partial_bound (s : Spectral Graph.Eligible F) (g : G.Eligible) (h : H.Eligible)
    (hp : 0 < F H) (p : G.V → Finset C) (f : C → G.V → H.V) {b : ℕ}
    (bp : 0 < b) (bu : b ≤ Fintype.card C) (good : ∀ x, b ≤ #(p x))
    (pres : ∀ ⦃x y⦄, G.D.Adj x y → ∀ i ∈ p x, i ∈ p y → H.D.Adj (f i x) (f i y)) :
    F G ≤ ((Fintype.card C : ℝ) / b) * F H := by
  have ap : 0 < Fintype.card C := bp.trans_le bu
  apply strip_linear (Fintype.card (Pattern C b)) (by positivity)
  intro n
  obtain ⟨t, w, ht, hit⟩ := lists bp bu n
  have chooseList (x : (G.power n).V) : ∃ j, ∀ i, w j i ∈ p (x i) :=
    hit fun i => ⟨p (x i), good (x i)⟩
  choose c hc using chooseList
  have u : (G.power n).Maps ((Graph.clique t).prod (H.power n)) := by
    refine ⟨fun x => (c x, fun i => f (w (c x) i) (x i)), ?_⟩
    rintro x y ⟨i, e⟩
    by_cases eq : c x = c y
    · right
      refine ⟨i, ?_⟩
      change H.D.Adj (f (w (c x) i) (x i)) (f (w (c y) i) (y i))
      rw [eq]
      exact pres e _ (eq ▸ hc x i) (hc y i)
    · exact Or.inl eq
  have a := (Graph.small_clique t).eligible
  have bnd := s.mono (power_eligible g n) (a.prod (power_eligible h n)) u
  rw [power_eval s g, s.mul a (power_eligible h n), s.norm, power_eval s h] at bnd
  rw [mul_pow, ← mul_assoc]
  exact bnd.trans (mul_le_mul_of_nonneg_right ht (pow_nonneg hp.le _))

end TruthMines.Results.GraphCompleteness
