module

public import TruthMines.Results.LocalCarving.Statement
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

noncomputable section

namespace TruthMines.Results.LocalCarving

open Finset
open scoped BigOperators Classical

variable {V L B : Type} [Fintype L]

/-- Endpoint set after at most n steps. -/
def ball (s : L → V → V) : ℕ → V → Finset V
  | 0, x => {x}
  | n+1, x => ball s n x ∪ univ.biUnion (fun i => (ball s n x).image (s i))

theorem stay (s : L → V → V) {n : ℕ} {x : V} :
    ball s n x ⊆ ball s (n+1) x := by
  rw [ball]
  exact subset_union_left

theorem enlarge (s : L → V → V) {m n : ℕ} (h : m ≤ n) (x : V) :
    ball s m x ⊆ ball s n x := by
  induction n, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ _ _ ih => exact ih.trans (stay s)

theorem at_start (s : L → V → V) (n : ℕ) (x : V) : x ∈ ball s n x :=
  enlarge s (Nat.zero_le n) x (by simp [ball])

theorem step (s : L → V → V) {n : ℕ} {x y : V} (h : y ∈ ball s n x) (i : L) :
    s i y ∈ ball s (n+1) x := by
  rw [ball]
  exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_image_of_mem (s i) h⟩)

private theorem prepend (s : L → V → V) (n : ℕ) (x : V) (i : L) :
    ball s n (s i x) ⊆ ball s (n+1) x := by
  induction n with
  | zero =>
    rw [ball, singleton_subset_iff]
    exact step s (at_start s 0 x) i
  | succ n ih =>
    intro y hy
    rw [ball] at hy
    rcases mem_union.mp hy with hy | hy
    · exact stay s (ih hy)
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hj
    exact step s (ih hz) j

private theorem reverse (s : L → V → V) (hi : ∀ i, Function.Involutive (s i))
    {n : ℕ} {x y : V} (h : y ∈ ball s n x) : x ∈ ball s n y := by
  induction n generalizing y with
  | zero =>
    have he : y = x := by simpa [ball] using h
    rw [he]
    exact at_start _ _ _
  | succ n ih =>
    rw [ball] at h
    rcases mem_union.mp h with h | h
    · exact stay s (ih h)
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp h
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hj
    apply prepend s n _ j
    rw [hi j z]
    exact ih hz

private theorem count_ball (s : L → V → V) (n : ℕ) (x : V) :
    #(ball s n x) ≤ (Fintype.card L + 1) ^ n := by
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    rw [ball, pow_succ', Nat.add_mul, Nat.one_mul, add_comm]
    have hu := card_biUnion_le_card_mul univ
      (fun i => (ball s n x).image (s i)) _ (fun _ _ => card_image_le.trans ih)
    rw [card_univ] at hu
    exact (card_union_le _ _).trans (Nat.add_le_add ih hu)

/-- A proper colouring on every ball of radius R simultaneously. -/
def Separate (s : L → V → V) (R : ℕ) (χ : V → B) : Prop :=
  ∀ x u v, u ∈ ball s R x → v ∈ ball s R x → χ u = χ v → u = v

private theorem colour_on (s : L → V → V) (R : ℕ) (hi : ∀ i, Function.Involutive (s i))
    (U : Finset V) :
    ∃ χ : V → Fin (((Fintype.card L + 1)^R)^2 + 1),
      ∀ x u v, u ∈ U → v ∈ U → u ∈ ball s R x → v ∈ ball s R x → χ u = χ v → u = v := by
  induction U using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun _ _ _ h => False.elim (notMem_empty _ h)⟩
  | insert y U hy ih =>
    obtain ⟨χ, hχ⟩ := ih
    let T := (ball s R y).biUnion (ball s R)
    have hc : #T ≤ ((Fintype.card L+1)^R)^2 := by
      rw [sq]
      exact (card_biUnion_le_card_mul _ _ _ (fun z _ => count_ball s R z)).trans
        (Nat.mul_le_mul_right _ (count_ball s R y))
    have hh : #(T.image χ) < #(univ : Finset (Fin (((Fintype.card L+1)^R)^2+1))) := by
      rw [card_fin]
      exact Nat.lt_succ_of_le (card_image_le.trans hc)
    obtain ⟨c, _, hbad⟩ := exists_mem_notMem_of_card_lt_card hh
    have hgood {x u : V} (hx : y ∈ ball s R x) (hu : u ∈ ball s R x) : χ u ≠ c := by
      intro h
      exact hbad (mem_image.mpr ⟨u, mem_biUnion.mpr ⟨x, reverse s hi hx, hu⟩, h⟩)
    refine ⟨fun z => if z = y then c else χ z, ?_⟩
    intro x u v hu hv hux hvx he
    dsimp only at he
    by_cases hui : u = y
    · subst u
      by_cases hvj : v = y
      · exact hvj.symm
      simp only [ite_true, hvj, ite_false] at he
      exact False.elim (hgood hux hvx he.symm)
    by_cases hvj : v = y
    · subst v
      simp only [ite_true, hui, ite_false] at he
      exact False.elim (hgood hvx hux he)
    simp only [hui, hvj, ite_false] at he
    exact hχ x u v ((mem_insert.mp hu).resolve_left hui) ((mem_insert.mp hv).resolve_left hvj)
      hux hvx he

theorem palette (s : L → V → V) [Fintype V] (R : ℕ) (hi : ∀ i, Function.Involutive (s i)) :
    ∃ χ : V → Fin (((Fintype.card L + 1)^R)^2 + 1), Separate s R χ := by
  obtain ⟨χ, hχ⟩ := colour_on s R hi univ
  exact ⟨χ, fun x u v => hχ x u v (mem_univ _) (mem_univ _)⟩

/-- Agreement after all words in the matching labels of length at most n. -/
def Agree (s : L → V → V) (χ : V → B) : ℕ → V → V → Prop
  | 0, u, v => χ u = χ v
  | n+1, u, v => Agree s χ n u v ∧ ∀ i, Agree s χ n (s i u) (s i v)

omit [Fintype L] in
theorem agree_self (s : L → V → V) (χ : V → B) (n : ℕ) (u : V) :
    Agree s χ n u u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => exact ⟨ih _, fun _ => ih _⟩

omit [Fintype L] in
theorem agree_le {s : L → V → V} {χ : V → B} {n m : ℕ} {u v : V} (hm : m ≤ n)
    (h : Agree s χ n u v) : Agree s χ m u v := by
  induction n, hm using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih h.1

omit [Fintype L] in
theorem agree_via {s : L → V → V} {χ : V → B} {n : ℕ} {u v z : V}
    (h : Agree s χ n v u) (e : Agree s χ n v z) : Agree s χ n u z := by
  induction n generalizing u v z with
  | zero =>
    simp only [Agree] at *
    exact h.symm.trans e
  | succ n ih => exact ⟨ih h.1 e.1, fun i => ih (h.2 i) (e.2 i)⟩

/-- Choose a finite alphabet for the records before receiving any graph. -/
theorem records (L B : Type) [Fintype L] [Fintype B] (n : ℕ) :
    ∃ (C : Type) (_ : Fintype C),
      Fintype.card C = (Fintype.card B)^((Fintype.card L+1)^n) ∧
      ∀ (V : Type) (s : L → V → V) (χ : V → B), ∃ τ : V → C,
        ∀ u v, τ u = τ v → Agree s χ n u v := by
  induction n with
  | zero => exact ⟨B, inferInstance, by simp, fun _ _ χ => ⟨χ, fun _ _ h => h⟩⟩
  | succ n ih =>
    obtain ⟨C, t, hcard, ht⟩ := ih
    refine ⟨C × (L → C), inferInstance, ?_, ?_⟩
    · rw [Fintype.card_prod, Fintype.card_fun, hcard]
      rw [← pow_succ', ← pow_mul, pow_succ (Fintype.card L + 1)]
    intro V s χ
    obtain ⟨τ, hτ⟩ := ht V s χ
    refine ⟨fun x => (τ x, fun i => τ (s i x)), ?_⟩
    intro u v h
    exact ⟨hτ u v (congrArg Prod.fst h), fun i => hτ _ _ (congrFun (congrArg Prod.snd h) i)⟩

end TruthMines.Results.LocalCarving
