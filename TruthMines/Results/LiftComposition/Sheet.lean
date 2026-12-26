module

public import TruthMines.Results.LiftComposition.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The right and auxiliary registers in a sheet form disjoint columns. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

variable {R X U T : Type} [Fintype R] [Fintype X] [Fintype U] [Fintype T]

namespace Sheet

def a (s : Bool) (i : Part R) : Site R := .inl (left s i)
def b (s : Bool) (j : Part R) : Site R := .inl (s,true,j)
def c (s : Bool) (j i : Part R) : Site R := .inr (s,i,j)

variable (H : Gadget R X U T) (s : Bool)

def obs (s : Bool) (j : Part R) (w : Layout R X) : X × (Part R → X) :=
  (w (b s j),fun i => w (c s j i))

def table : Table (Layout R X) X (X × (Part R → X)) U T (Part R) (Part R) where
  law := H.law
  x i w := w (a s i)
  y := obs s
  read := H.first
  score i j t u y := H.score i j t u (H.second j t y.1) (y.2 i)

def ready (J : Finset (Part R)) (p : Law (Layout R X)) : Prop :=
  (∀ i, admissible p (a s i) (H.vertex (false,i))) ∧
  ∀ j ∈ J, Star.ready (b s j) (c s j) (H.vertex (true,j))
    (fun i => H.auxiliary i j) univ p

omit [Fintype U] in
theorem preserve (J : Finset (Part R)) (j : Part R) (p : Law (Layout R X))
    (hj : j ∉ J) (hp : ready H s (insert j J) p)
    (y : X × (Part R → X)) (hy : 0 < p.cell (obs s j) y) :
    ready H s J (given p (obs s j) y) := by
  constructor
  · intro i
    refine adm_observe _ _ _ (hp.1 i) (obs s j) (fun w x => ?_) y hy
    simp [obs, b,c,a,left]
  intro k hk
  have h : j ≠ k := fun e => hj (e.symm ▸ hk)
  have hc := hp.2 k (mem_insert_of_mem hk)
  constructor
  · refine adm_observe _ _ _ hc.1 (obs s j) (fun w x => ?_) y hy
    simp [obs, b,c,h]
  intro i hi
  refine adm_observe _ _ _ (hc.2 _ hi) (obs s j) (fun w x => ?_) y hy
  simp [obs,b,c,h]

/-- The cost left by a choice of right vector and private vector. -/
def fixed (i j : Part R) (u v : X → ℂ) (x : X) : ℝ :=
  pay u fun y => pay v (H.edge i j x y)

def legal (j : Part R) (F : Part R → X → ℝ) : Prop :=
  ∃ u, ∃ v : Part R → X → ℂ, fits (H.vertex (true,j)) u ∧
    (∀ i, fits (H.auxiliary i j) (v i)) ∧
    ∀ i, F i = fixed H i j u (v i)

def averaged (p : Law (Layout R X)) (j i : Part R) (t : T) (u : U) (z : X) : ℝ :=
  p.mean fun w => H.score i j t (H.first i t (w (a s i))) u z

omit [Fintype U] in
theorem averaged_bound (M : ℝ) (hb : ∀ i j t u v z, |H.score i j t u v z| ≤ M)
    (p : Law (Layout R X)) (j i : Part R) (t : T) (u : U) (z : X) :
    |averaged H s p j i t u z| ≤ M := by
  rw [averaged, abs_le]
  exact ⟨p.le_mean (fun _ _ => (abs_le.mp (hb ..)).1),
    p.mean_le (fun _ _ => (abs_le.mp (hb ..)).2)⟩

omit [Fintype U] in
theorem averaged_score (p : Law (Layout R X)) (j i : Part R) (y z : X) :
    Star.score H.law (H.second j) (averaged H s p j) i y z =
    p.mean (fun w => H.edge i j (w (a s i)) y z) :=
  exchange_mean H.law p fun t w =>
    H.score i j t (H.first i t (w (a s i))) (H.second j t y) z

omit [Fintype U] in
theorem independent_eq (p : Law (Layout R X)) (j : Part R) :
    (table H s).independent p j =
    p.mean (fun w => ∑ i, Star.score H.law (H.second j) (averaged H s p j) i
      (w (b s j)) (w (c s j i))) := by
  rw [Law.sum_mean]
  unfold Table.independent
  apply sum_congr rfl
  intro i _
  simp_rw [averaged_score]
  exact exchange_mean p p (fun w z => H.edge i j (w (a s i)) (z (b s j)) (z (c s j i)))

omit [Fintype U] in
theorem unary_eq (p : Law (Layout R X)) (j : Part R) (u : X → ℂ)
    (v : Part R → X → ℂ) :
    p.mean ((table H s).unary fun i => fixed H i j u (v i)) =
    ∑ i, pay u fun y => pay (v i) (Star.score H.law (H.second j) (averaged H s p j) i y) := by
  unfold Table.unary
  rw [Law.sum_mean]
  refine sum_congr rfl fun i _ => ?_
  change p.mean (fun w => pay u (fun y => pay (v i) (H.edge i j (w (a s i)) y))) = _
  rw [pay_mean]
  have he (y : X) : p.mean (fun w => pay (v i) (H.edge i j (w (a s i)) y)) =
      pay (v i) (Star.score H.law (H.second j) (averaged H s p j) i y) := by
    rw [pay_mean]
    exact congrArg (pay (v i)) (funext fun z => (averaged_score H s p j i y z).symm)
  simp_rw [he]

end Sheet

end TruthMines.Results.LiftComposition
