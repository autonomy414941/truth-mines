module

public import TruthMines.Results.LiftComposition.Eliminate
public import TruthMines.Results.LiftComposition.Slices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Applying the selection lemma to one right vertex and all its private systems. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

variable {A X U T I J : Type} [Fintype A] [DecidableEq A] [Fintype X]
  [Fintype U] [Fintype T] [Fintype I] [Fintype J]

def fits (S : Submodule ℂ (X → ℂ)) (u : X → ℂ) : Prop := unit u ∧ u ∈ S

def pay (u : X → ℂ) (f : X → ℝ) : ℝ := ∑ x, ‖u x‖^2 * f x

theorem pay_sum (u : X → ℂ) (f : I → X → ℝ) :
    pay u (fun x => ∑ i, f i x) = ∑ i, pay u (f i) := by
  simp only [pay,mul_sum]
  exact sum_comm

theorem pay_mean {Ω : Type} [Fintype Ω] (u : X → ℂ) (p : Law Ω) (f : Ω → X → ℝ) :
    p.mean (fun w => pay u (f w)) = pay u (fun x => p.mean fun w => f w x) := by
  simp only [pay, Law.mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

namespace Star

variable (b : A) (c : I → A)
  (S : Submodule ℂ (X → ℂ)) (Z : I → Submodule ℂ (X → ℂ))

def ready (s : Finset I) (p : Law (A → X)) : Prop :=
  admissible p b S ∧ ∀ i ∈ s, admissible p (c i) (Z i)

omit [Fintype I] in
theorem update_ready (hb : ∀ i, c i ≠ b) (hc : Function.Injective c)
    (s : Finset I) (i : I) (p : Law (A → X)) (hi : i ∉ s)
    (hp : ready b c S Z (insert i s) p) (z : X) (hz : 0 < p.cell (fun w => w (c i)) z) :
    ready b c S Z s (given p (fun w => w (c i)) z) := by
  refine ⟨adm_observe p b S hp.1 _ (fun w x => Function.update_of_ne (hb i) x w) z hz,?_⟩
  intro k hk
  have h : c i ≠ c k := fun e => hi ((hc e).symm ▸ hk)
  exact adm_observe p (c k) (Z k) (hp.2 _ (mem_insert_of_mem hk)) _
    (fun w x => Function.update_of_ne h x w) z hz

variable (μ : Law T) (read : T → X → U) (test : I → T → U → X → ℝ)

def score (i : I) (y z : X) : ℝ := μ.mean fun t => test i t (read t y) z

def table : Table (A → X) X X U T Unit I where
  law := μ
  x _ w := w b
  y i w := w (c i)
  read _ := read
  score _ := test

def legal (i : I) (g : Unit → X → ℝ) : Prop :=
  ∃ v, fits (Z i) v ∧ ∀ y, g () y = pay v (score μ read test i y)

omit [Fintype I] [Fintype U] in
theorem select_leaf (δ : ℝ) (hδ : 0 ≤ δ)
    (s : Finset I) (i : I) (p : Law (A → X))
    (hp : ready b c S Z (insert i s) p) :
    let B := table b c μ read test
    ∃ f, legal Z μ read test i f ∧
      δ * p.mean (B.unary f) ≤ δ * B.independent p i + 0 := by
  let F := score μ read test i
  obtain ⟨v,hv,hu,h⟩ := select_vector p _ _ (hp.2 i (mem_insert_self ..))
    (fun z => p.mean fun w => F (w b) z)
  refine ⟨fun _ y => pay v (F y), ⟨v,⟨hu,hv⟩,fun _ => rfl⟩,?_⟩
  rw [add_zero]
  apply mul_le_mul_of_nonneg_left _ hδ
  unfold Table.unary Table.independent
  simp only [Fintype.sum_unique]
  change p.mean (fun w => pay v (F (w b))) ≤
    p.mean (fun w => p.mean fun z => F (w b) (z (c i)))
  rw [pay_mean,exchange_mean p p (fun w z => F (w b) (z (c i)))]
  exact h

theorem round [Nonempty U] (p : Law (A → X)) (δ M : ℝ) (hδ : 0 ≤ δ)
    (ht : ∀ i t u z, |test i t u z| ≤ M)
    (hb : ∀ i, c i ≠ b) (hc : Function.Injective c)
    (hp : ready b c S Z univ p) :
    ∃ u, ∃ v : I → X → ℂ, fits S u ∧ (∀ i, fits (Z i) (v i)) ∧
      δ * (∑ i, pay u fun y => pay (v i) (score μ read test i y)) ≤
        δ * p.mean (fun w => ∑ i, score μ read test i (w b) (w (c i))) +
        (Real.log (Fintype.card U) + Fintype.card I * (δ*M)^2) := by
  let B := table b c μ read test
  obtain ⟨q,g,hq,hg,h⟩ := B.eliminate (ready b c S Z) (legal Z μ read test)
    (δ := δ) (K := 0) (M := M) (fun _ => ht) (update_ready b c S Z hb hc)
    (fun s i p _ => select_leaf b c S Z μ read test δ hδ s i p) p hp
  unfold legal at hg
  choose v hv he using hg
  obtain ⟨u,hu,hu',hu''⟩ := select_vector q b S hq.1 (fun y => ∑ i, g i () y)
  refine ⟨u,v,⟨hu',hu⟩,hv,?_⟩
  simp only [Table.unary,Table.live,Fintype.sum_unique,Fintype.card_unit,
    Nat.cast_one,one_mul,zero_add] at h
  have hu₀ : pay u (fun y => ∑ i, g i () y) ≤ q.mean fun w => ∑ i, g i () (w b) := hu''
  rw [pay_sum] at hu₀
  simp_rw [← he]
  rw [← add_assoc]
  exact (mul_le_mul_of_nonneg_left hu₀ hδ).trans h

end Star

end TruthMines.Results.LiftComposition
