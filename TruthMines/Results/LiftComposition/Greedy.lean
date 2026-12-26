module

public import TruthMines.Results.LiftComposition.Sheet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Two nested conditional selections on one component. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

variable {R X U T : Type} [Fintype R] [Fintype X] [Fintype U] [Fintype T]

namespace Sheet
variable (H : Gadget R X U T) (s : Bool)

/-- Select the whole column by first solving a star with the present
left marginals inserted in the edge costs. No conditioning is imposed
on the global law by this auxiliary existence argument. -/
theorem select_column [Nonempty U] (δ M : ℝ) (hδ : 0 ≤ δ)
    (hb : ∀ i j t u v z, |H.score i j t u v z| ≤ M)
    (J : Finset (Part R)) (j : Part R) (p : Law (Layout R X))
    (hp : ready H s (insert j J) p) :
    ∃ f, legal H j f ∧
      δ * p.mean ((table H s).unary f) ≤ δ * (table H s).independent p j +
        (Real.log (Fintype.card U) + Fintype.card (Part R) * (δ*M)^2) := by
  obtain ⟨u,v,hu,hv,h⟩ :=
    Star.round (b s j) (c s j) (H.vertex (true,j)) (fun i => H.auxiliary i j)
      H.law (H.second j) (averaged H s p j) p δ M hδ (averaged_bound H s M hb p j)
      (fun i => by simp [c,b]) (by intro i k h; simpa [c] using h)
      (hp.2 j (mem_insert_self ..))
  refine ⟨fun i => fixed H i j u (v i),⟨u,v,hu,hv,fun i => rfl⟩,?_⟩
  rw [unary_eq,independent_eq]
  exact h

/-- One fixed choice per base vertex and base edge. -/
structure Assignment (H : Gadget R X U T) where
  l : Part R → X → ℂ
  r : Part R → X → ℂ
  z : Part R → Part R → X → ℂ
  hl : ∀ i, fits (H.vertex (false,i)) (l i)
  hr : ∀ j, fits (H.vertex (true,j)) (r j)
  hz : ∀ i j, fits (H.auxiliary i j) (z i j)

def cost (H : Gadget R X U T) (d : Assignment H) : ℝ :=
  ∑ i, ∑ j, pay (d.l i) (fixed H i j (d.r j) (d.z i j))

omit [Fintype U] in
theorem select_rows (p : Law (Layout R X)) (hp : ready H s ∅ p)
    (g : Part R → Part R → X → ℝ) (hg : ∀ j, legal H j (g j)) :
    ∃ d, cost H d ≤ p.mean (fun w => ∑ j, (table H s).unary (g j) w) := by
  unfold legal at hg
  choose u v hu hv he using hg
  choose l hl hl' hh using fun i => select_vector p _ _ (hp.1 i)
    (fun x => ∑ j, g j i x)
  refine ⟨⟨l,u,fun i j => v j i,fun i => ⟨hl' i,hl i⟩,hu,fun i j => hv j i⟩,?_⟩
  have h := sum_le_sum (s := univ) fun i _ => hh i
  change (∑ i, pay (l i) (fun x => ∑ j, g j i x)) ≤ _ at h
  simp_rw [pay_sum] at h
  simp only [Table.unary,Law.sum_mean] at h ⊢
  rw [sum_comm (f := fun j i => p.mean fun w => g j i ((table H s).x i w))]
  simp_rw [he] at h ⊢
  exact h

def original (H : Gadget R X U T) (s : Bool) (w : Layout R X) : ℝ :=
  ∑ i, ∑ j, H.edge i j (w (a s i)) (w (b s j)) (w (c s j i))

theorem select_sheet [Nonempty U] (p : Law (Layout R X)) (hp : ready H s univ p)
    (δ M : ℝ) (hδ : 0 ≤ δ) (hb : ∀ i j t u v z, |H.score i j t u v z| ≤ M) :
    ∃ d, δ * cost H d ≤ δ * p.mean (original H s) +
      2 * Fintype.card (Part R) * (Real.log (Fintype.card U) +
        Fintype.card (Part R) * (δ*M)^2) := by
  let B := table H s
  have ht : B.bounded M := fun i j t u y => hb i j t u (H.second j t y.1) (y.2 i)
  obtain ⟨q,g,hq,hg,h⟩ := B.eliminate (ready H s) (legal H) (δ := δ)
    (K := Real.log (Fintype.card U) + Fintype.card (Part R) * (δ*M)^2) ht
    (preserve H s) (fun J j p _ => select_column H s δ M hδ hb J j p) p hp
  obtain ⟨d,hd⟩ := select_rows H s q hq g hg
  refine ⟨d,(mul_le_mul_of_nonneg_left hd hδ).trans (h.trans ?_)⟩
  have he : (fun w => ∑ j, B.live j w) = original H s := by
    funext w
    rw [original,sum_comm]
    rfl
  rw [he]
  exact le_of_eq (by ring)

end Sheet

end TruthMines.Results.LiftComposition
