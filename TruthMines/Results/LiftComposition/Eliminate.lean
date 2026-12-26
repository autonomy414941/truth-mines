module

public import TruthMines.Results.LiftComposition.Columns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Conditional selection of legal column vectors without discarding edges. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

variable {Ω X Y U T I J : Type} [Fintype Ω] [Fintype Y] [Fintype U] [Fintype T]
  [Fintype I] [Fintype J]

namespace Table

variable [DecidableEq J] (B : Table Ω X Y U T I J) (ready : Finset J → Law Ω → Prop)
  (legal : J → (I → X → ℝ) → Prop)
  {δ M K : ℝ}

omit [Fintype J] in
private theorem eliminate_aux (hb : B.bounded M)
    (obs : ∀ s j p, j ∉ s → ready (insert j s) p → ∀ y, 0 < p.cell (B.y j) y →
      ready s (given p (B.y j) y))
    (pick : ∀ s j p, j ∉ s → ready (insert j s) p → ∃ f, legal j f ∧
      δ * p.mean (B.unary f) ≤ δ * B.independent p j + K)
    (s : Finset J) (p : Law Ω) (hp : ready s p) (G : Ω → ℝ) :
    ∃ q, ∃ (v : J → I → X → ℝ), ready ∅ q ∧ (∀ j ∈ s, legal j (v j)) ∧
      δ * q.mean (fun w => G w + ∑ j ∈ s, B.unary (v j) w) + B.potential q ≤
      δ * p.mean (fun w => G w + ∑ j ∈ s, B.live j w) + B.potential p +
        s.card * (K + Fintype.card I * (δ*M)^2) := by
  induction s using Finset.induction_on generalizing p G with
  | empty => exact ⟨p,fun _ _ _ => 0,hp,by simp,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨f,hf,he⟩ := pick s j p hj hp
    obtain ⟨y,hy,h⟩ := B.step p j (fun w => G w + ∑ l ∈ s, B.live l w) f δ M K hb he
    let r := given p (B.y j) y
    obtain ⟨q,v,hq,hv,h'⟩ := ih r (obs s j p hj hp y hy) (fun w => G w + B.unary f w)
    let v' := Function.update v j f
    have hne (k) (hk : k ∈ s) : v' k = v k :=
      Function.update_of_ne (show k ≠ j from fun e => hj (e ▸ hk)) f v
    refine ⟨q,v',hq,?_,?_⟩
    · intro k hk
      rcases mem_insert.mp hk with eq|hs
      · subst k
        simpa [v'] using hf
      rw [hne _ hs]
      exact hv _ hs
    have vl (w) : G w + (∑ l ∈ insert j s, B.unary (v' l) w) =
        G w + B.unary f w + ∑ l ∈ s, B.unary (v l) w := by
      rw [sum_insert hj,show v' j = f from Function.update_self ..,add_assoc]
      congr 2
      exact sum_congr rfl fun k hk => by rw [hne k hk]
    have vr (w) : G w + (∑ l ∈ insert j s, B.live l w) =
        G w + (∑ l ∈ s, B.live l w) + B.live j w := by
      rw [sum_insert hj, add_assoc, add_comm (B.live j w)]
    simp only [vl,vr,card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
    dsimp only at h
    have hi : (fun w => G w + B.unary f w + ∑ l ∈ s, B.live l w) =
        (fun w => G w + (∑ l ∈ s, B.live l w) + B.unary f w) := by
      funext w
      exact add_right_comm ..
    rw [hi] at h'
    unfold r at h'
    linarith only [h,h']

/-- Each column is selected once and then charged as unary costs.
The conditional law at termination still supports legal left vectors. -/
theorem eliminate [Nonempty U] (hb : B.bounded M)
    (obs : ∀ s j p, j ∉ s → ready (insert j s) p → ∀ y, 0 < p.cell (B.y j) y →
      ready s (given p (B.y j) y))
    (pick : ∀ s j p, j ∉ s → ready (insert j s) p → ∃ f, legal j f ∧
      δ * p.mean (B.unary f) ≤ δ * B.independent p j + K)
    (p : Law Ω) (hp : ready univ p) :
    ∃ q, ∃ (v : J → I → X → ℝ), ready ∅ q ∧ (∀ j, legal j (v j)) ∧
      δ * q.mean (fun w => ∑ j, B.unary (v j) w) ≤
      δ * p.mean (fun w => ∑ j, B.live j w) +
        Fintype.card I * Real.log (Fintype.card U) +
        Fintype.card J * (K + Fintype.card I * (δ*M)^2) := by
  obtain ⟨q,v,hq,hv,h⟩ := B.eliminate_aux ready legal hb obs pick univ p hp (fun _ => 0)
  refine ⟨q,v,hq,fun j => hv j (mem_univ _),?_⟩
  simp only [zero_add,card_univ] at h
  linarith only [h,B.potential_le p,B.potential_nn q]

end Table

end TruthMines.Results.LiftComposition
