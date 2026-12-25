module

public import TruthMines.Results.ModularSwitch.List
public import TruthMines.Results.ModularSwitch.Residue

/-!
# Multilinear polynomials on the copy switches
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ModularSwitch

open Finset

variable {K : Type} [Field K] {t n s p c d : ℕ}

def mon (K : Type) [Field K] (I S : Point t) : K := if I ⊆ S then 1 else 0

def small (t d : ℕ) : Finset (Point t) := univ.filter fun I => I.card ≤ d

@[simp] theorem mem_small (I : Point t) : I ∈ small t d ↔ I.card ≤ d := by simp [small]

theorem mon_mul (I J : Point t) :
    (fun S => mon K I S * mon K J S) = mon K (I ∪ J) := by
  funext S
  by_cases hi : I ⊆ S <;> by_cases hj : J ⊆ S <;> simp [mon, union_subset_iff, hi, hj]

/-- A multilinear monomial is the indicator that its support is
contained in the input. Multiplication takes the union of supports. -/
def degree (t : ℕ) (K : Type) [Field K] : Filtration (Point t) K where
  mem d f := InList (mon K) (small t d) f
  constant a := by
    have h := InList.scale a (InList.gen (a := mon K) (S := small t 0) ∅ (by simp))
    simpa [mon] using h
  mono h hf := hf.mono fun I hi => (mem_small I).mpr (((mem_small I).mp hi).trans h)
  add hf hg := hf.add hg
  mul hf hg := by
    apply hf.mul hg
    intro I hi J hj
    rw [mon_mul]
    exact .gen _ ((mem_small _).mpr ((card_union_le _ _).trans
      (Nat.add_le_add ((mem_small _).mp hi) ((mem_small _).mp hj))))

theorem one_bit {α : Type} (i : Fin t) (a b : α) (f : α → K) :
    (degree t K).mem 1 (fun S => f (if i ∈ S then a else b)) := by
  have hg : (degree t K).mem 1 (mon K {i}) :=
    InList.gen _ (by simp)
  have he : (fun S : Point t => f (if i ∈ S then a else b)) =
      (fun S => f b + (f a - f b) * mon K {i} S) := by
    funext S
    by_cases h : i ∈ S <;> simp [mon, h]
  rw [he]
  exact (degree t K).add ((degree t K).const _ _) ((degree t K).scale _ hg)

theorem affine_table [Fact p.Prime] [CharP K p] (w : Fin t → ZMod (p^c)) (b : ZMod (p^c))
    (g : ZMod (p^c) → K) :
    (degree t K).mem (p^c-1) (fun S => g (b + ∑ i ∈ S, w i)) := by
  have h := (degree t K).residue_affine (s := univ)
    (w := fun i S => if i ∈ S then w i else 0) (d := 1) (p := p) (a := c)
    (fun i _ f => one_bit i _ _ f) b g
  simpa [← sum_filter] using h


end TruthMines.Results.ModularSwitch
