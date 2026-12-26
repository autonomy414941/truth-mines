module

public import TruthMines.Results.Switching.Binary
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Powerset

/-! A one-sided prediction rule at each ordered pair of different
palettes. An inefficient finite version of complete bipartite hat
guessing suffices, as the alphabet is fixed before the word length. -/

@[expose] public noncomputable section

open scoped Classical
open Finset
namespace TruthMines.Results.Switching

abbrev Word (n : ℕ) := Fin n → Letter

private abbrev Test := (Letter → Letter) → Letter

private theorem predict (y : Test → Letter) :
    ∃ p : Letter → Letter, ∀ x : Letter → Letter,
      (∃ i, p i = x i) ∨ ∃ t, y t = t x := by
  let S := {x : Letter → Letter // ∀ t, y t ≠ t x}
  have h : Fintype.card S < Fintype.card Letter := by
    by_contra! h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
    let f (i : Letter) := (e i).val
    have hf : Function.Injective f := fun _ _ he => e.injective (Subtype.ext he)
    let t : Test := Function.extend f id (fun _ => 0)
    exact (e (y t)).property t (hf.extend_apply id (fun _ => 0) (y t)).symm
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h.le
  let g (s : S) := s.val (e s)
  refine ⟨Function.extend e g (fun _ => 0), fun x => or_iff_not_imp_right.mpr ?_⟩
  intro hx
  push Not at hx
  let s : S := ⟨x,hx⟩
  exact ⟨e s,e.injective.extend_apply g (fun _ => 0) s⟩

private theorem two_rules :
    ∃ k : ℕ, ∀ n : ℕ, ∀ P Q : Finset (Fin n),
      ∃ f g : Word n → Word n,
      k ≤ #(P \ Q) → k ≤ #(Q \ P) → ∀ x y : Word n,
        (∃ i ∈ P \ Q, f x i = y i) ∨ ∃ j ∈ Q \ P, g y j = x j := by
  refine ⟨max (Fintype.card Letter) (Fintype.card Test), fun n P Q => ?_⟩
  by_cases h : max (Fintype.card Letter) (Fintype.card Test) ≤ #(P \ Q) ∧
      max (Fintype.card Letter) (Fintype.card Test) ≤ #(Q \ P)
  · obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card Letter ≤ Fintype.card ↥(P \ Q) by
        rw [Fintype.card_coe]; exact (le_max_left _ _).trans h.1)
    obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card Test ≤ Fintype.card ↥(Q \ P) by
        rw [Fintype.card_coe]; exact (le_max_right _ _).trans h.2)
    let u (i : Letter) := (a i).val
    let v (t : Test) := (b t).val
    have hu : Function.Injective u := fun _ _ e => a.injective (Subtype.ext e)
    have hv : Function.Injective v := fun _ _ e => b.injective (Subtype.ext e)
    choose p hp using predict
    refine ⟨fun x => Function.extend u (p (x ∘ v)) (fun _ => 0),
      fun y => Function.extend v (fun t => t (y ∘ u)) (fun _ => 0), fun _ _ x y => ?_⟩
    rcases hp (x ∘ v) (y ∘ u) with ⟨i,hi⟩|⟨t,ht⟩
    · exact .inl ⟨u i,(a i).property,(hu.extend_apply _ _ _).trans hi⟩
    · exact .inr ⟨v t,(b t).property,(hv.extend_apply _ _ _).trans ht.symm⟩
  exact ⟨id,id,fun hp hq => False.elim (h ⟨hp,hq⟩)⟩

/-- Each side predicts using just its own word and the two palettes.
One of the sides makes a correct prediction in its own difference. -/
theorem forecast :
    ∃ k : ℕ, ∀ n : ℕ, ∃ f : Finset (Fin n) → Finset (Fin n) → Word n → Word n,
      ∀ P Q, P ≠ Q → k ≤ #(P \ Q) → k ≤ #(Q \ P) → ∀ x y,
        (∃ i ∈ P \ Q, f P Q x i = y i) ∨ ∃ i ∈ Q \ P, f Q P y i = x i := by
  obtain ⟨k,hk⟩ := two_rules
  refine ⟨k,fun n => ?_⟩
  choose f g h using hk n
  let idx := Fintype.equivFin (Finset (Fin n))
  refine ⟨fun P Q => if idx P < idx Q then f P Q else g Q P, fun P Q ne hp hq x y => ?_⟩
  rcases (idx.injective.ne ne).lt_or_gt with a|a
  · simpa only [ite_eq_left a,ite_eq_right a.not_gt] using h P Q hp hq x y
  · simpa only [ite_eq_left a,ite_eq_right a.not_gt] using (h Q P hq hp y x).symm

end TruthMines.Results.Switching
