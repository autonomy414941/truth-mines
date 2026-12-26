module

public import TruthMines.Results.FiniteSums.Block

/-!
# Averaging a swap across a cut of the alphabet
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FiniteSums

open Finset Function Real
open scoped Classical

namespace Law

variable {A B C G : Type} [AddCommGroup G]

def cross (b c : G) (d : Finset G → ℝ) (t : Finset G) :=
  if b ∈ t ∧ c ∉ t then 4 * d t else 0

omit [AddCommGroup G] in
theorem cross_mean {b c : G} {s : Finset G}
    (hne : b ≠ c) (hb : b ∉ s) (hc : c ∉ s) (d : Finset G → ℝ) :
    (subsets (insert b (insert c s))).E (cross b c d) =
      (subsets s).E (fun t ↦ d (insert b t)) := by
  rw [E_insert (by simp [hne,hb]), E_insert hc, E_insert hc]
  have h₀ : (subsets s).E (cross b c d) = 0 := by
    refine Eq.trans ((subsets s).congr (h := fun _ ↦ 0) ?_) (const ..)
    intro t ht
    have hh : b ∉ t := fun h ↦ hb (mem_powerset.mp ht h)
    simp [cross,hh]
  have h₁ : (subsets s).E (fun t ↦ cross b c d (insert b t)) =
      4 * (subsets s).E (fun t ↦ d (insert b t)) := by
    rw [← mul]
    apply (subsets s).congr
    intro t ht
    have hh : c ∉ t := fun h ↦ hc (mem_powerset.mp ht h)
    simp [cross,hh,hne.symm]
  rw [h₀,h₁]
  simp [cross]
  ring

omit [AddCommGroup G] in
theorem cross_bound (p : Law G) (t : Finset G) (d : Finset G → ℝ) (hd : 0 ≤ d t) :
    p.D (fun b c ↦ cross b c d t) ≤ d t := by
  let z := p.E fun b ↦ if b ∈ t then 1 else 0
  have he (b c : G) :
      cross b c d t = (if b ∈ t then 1 else 0) *
        (4 * d t * (1 - (if c ∈ t then 1 else 0))) := by
    by_cases h : b ∈ t <;> by_cases k : c ∈ t <;> simp [cross,h,k]
  have h : p.D (fun b c ↦ cross b c d t) = 4 * d t * (1-z) * z := by
    simp only [D, he, mul, sub, const]
    rw [← mul]
    exact p.congr fun x _ ↦ mul_comm _ _
  rw [h]
  nlinarith [mul_nonneg hd (sq_nonneg (2*z-1))]

end Law

end TruthMines.Results.FiniteSums
