module

public import TruthMines.Results.LiftComposition.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Eliminating one column while keeping a linear cost in the other variables. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

variable {Ω X Y U T I J : Type} [Fintype Ω] [Fintype Y] [Fintype U] [Fintype T]
  [Fintype I] [Fintype J]

/-- The two levels use the same bipartite calculation. A column can be a
right vertex with all its incident private systems, or a single private system. -/
structure Table (Ω X Y U T I J : Type) [Fintype T] where
  law : Law T
  x : I → Ω → X
  y : J → Ω → Y
  read : I → T → X → U
  score : I → J → T → U → Y → ℝ

namespace Table

variable (B : Table Ω X Y U T I J)

def bounded (M : ℝ) : Prop := ∀ i j t u y, |B.score i j t u y| ≤ M

def edge (i : I) (j : J) (x : X) (y : Y) : ℝ :=
  B.law.mean fun t => B.score i j t (B.read i t x) y

def live (j : J) (w : Ω) : ℝ :=
  ∑ i, B.edge i j (B.x i w) (B.y j w)

def unary (f : I → X → ℝ) (w : Ω) : ℝ := ∑ i, f i (B.x i w)

def independent (p : Law Ω) (j : J) : ℝ :=
  ∑ i, p.mean fun w => p.mean fun z => B.edge i j (B.x i w) (B.y j z)

def potential (p : Law Ω) : ℝ := ∑ i, reserve p B.law (B.x i) (B.read i)

omit [Fintype J] [Fintype Y] in
theorem potential_nn (p : Law Ω) : 0 ≤ B.potential p :=
  sum_nonneg fun _ _ => reserve_nn ..

omit [Fintype J] [Fintype Y] in
theorem potential_le [Nonempty U] (p : Law Ω) :
    B.potential p ≤ Fintype.card I * Real.log (Fintype.card U) := by
  have h := sum_le_sum (s := univ) fun i _ => reserve_le p B.law (B.x i) (B.read i)
  simpa [potential] using h

omit [Fintype J] in
theorem column_price (p : Law Ω) (j : J) (δ M : ℝ) (hb : B.bounded M) :
    δ * (B.independent p j - p.mean (B.live j)) +
    (p.observe (B.y j)).mean (fun y => B.potential (given p (B.y j) y)) ≤
    B.potential p + Fintype.card I * (δ*M)^2 := by
  have h := sum_le_sum (s := univ) fun i _ =>
    price_mix p (B.y j) B.law (B.x i) (B.read i) (B.score i j) δ M (hb i j)
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at h
  unfold live
  simp only [independent,potential,Law.sum_mean]
  exact h

omit [Fintype J] in
/-- A selected column supplies unary costs on the left. The new law
conditions on a single outcome of the old column. The continuation F
includes all previously frozen costs and all as yet untreated edges. -/
theorem step (p : Law Ω) (j : J) (F : Ω → ℝ) (f : I → X → ℝ)
    (δ M K : ℝ) (hb : B.bounded M)
    (hf : δ * p.mean (B.unary f) ≤ δ * B.independent p j + K) :
    ∃ y, 0 < p.cell (B.y j) y ∧
      let q := given p (B.y j) y
      δ * q.mean (fun w => F w + B.unary f w) + B.potential q ≤
        δ * p.mean (fun w => F w + B.live j w) + B.potential p +
          (K + Fintype.card I * (δ*M)^2) := by
  let g := B.y j
  obtain ⟨y, hy, h⟩ := choose_le (p.observe g) fun z =>
    δ * (given p g z).mean (fun w => F w + B.unary f w) + B.potential (given p g z)
  refine ⟨y,hy,h.trans ?_⟩
  rw [Law.add,Law.mul,tower,Law.add,Law.add]
  unfold g
  linarith only [hf,B.column_price p j δ M hb]

end Table

end TruthMines.Results.LiftComposition
