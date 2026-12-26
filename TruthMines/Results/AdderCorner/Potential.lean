module

public import TruthMines.Results.AdderCorner.Query
public import TruthMines.Results.AdderCorner.Cube

/-!
# Entropy of a random projection as a potential

A fresh coordinate is included in the projection with probability 1/2.
The noisy query therefore consumes at most half the entropy of its bit,
including both removal of the coordinate and updating the law.
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderCorner

open Finset Function Real TruthMines.Core.InformationTheory
open scoped Classical

variable {I Ω : Type} [Fintype I] [Fintype Ω] (X : Ω → Word I) (p : Law Ω)

def potential (s : Finset I) : ℝ :=
  (fair I).mean (fun r ↦ p.info (mask s r ∘ X))

@[simp] theorem potential_empty : potential X p ∅ = 0 := by
  have he (r : Word I) : mask ∅ r ∘ X = fun _ _ ↦ false := by
    funext a i
    simp [mask,restrict]
  simp [potential,he]

variable {s : Finset I} {i : I} (hi : i ∉ s)

include hi

omit [Fintype I] in
private theorem without (r : Word I) : mask (insert i s) (update r i false) = mask s r := by
  funext x j
  by_cases hj : j = i
  · simp [hj,mask,restrict,hi]
  · simp [mask,restrict,hj]

omit [Fintype I] in
private theorem with_bit (r : Word I) :
    p.info (mask (insert i s) (update r i true) ∘ X) =
    p.info (Law.join (fun a ↦ X a i) (mask s r ∘ X)) := by
  apply p.info_eq
  intro a b
  simp only [comp_apply,Law.join,Prod.mk.injEq]
  constructor
  · intro h
    refine ⟨by simpa [mask,restrict] using congrFun h i,?_⟩
    funext j
    by_cases hj : j = i
    · simp [mask,restrict,hj,hi]
    · simpa [mask,restrict,hj] using congrFun h j
  · rintro ⟨h,e⟩
    funext j
    by_cases hj : j = i
    · simp [mask,restrict,hj,h]
    · simpa [mask,restrict,hj] using congrFun e j

theorem potential_step :
    2 * potential X p (insert i s) ≤
      potential X (query p (fun a ↦ X a i) true) s +
      potential X (query p (fun a ↦ X a i) false) s + p.info (fun a ↦ X a i) := by
  have hh := (fair I).mono (fun r _ ↦ query_projection p (fun a ↦ X a i) (mask s r ∘ X))
  rw [Law.sub,Law.add,Law.const,Law.add] at hh
  unfold potential
  rw [← fair_pair i]
  simp_rw [without hi,with_bit X p hi]
  linarith only [hh]

end TruthMines.AdderCorner
