module

public import TruthMines.Composition.Fiber
public import TruthMines.Composition.Collision

/-!
# The probability distribution of a uniform histogram
-/

@[expose] public section

noncomputable section

namespace TruthMines.Composition

open Finset Function Real
open scoped Classical

open EvenSums TruthMines.Core.InformationTheory.SubsetSum

variable {q s : ℕ}

def histograms (q s : ℕ) := (univ : Finset (Fin s → Fin q)).image tally

theorem fiber_pos {u : Fin q → ℕ} (ht : ∑ j, u j = s) : 0 < (fiber s u).card := by
  by_contra! h
  have he := fiber_size u ht
  rw [Nat.eq_zero_of_le_zero h,zero_mul] at he
  exact (Nat.factorial_pos s).ne he

theorem mem_histograms {u : Fin q → ℕ} :
    u ∈ histograms q s ↔ ∑ j, u j = s := by
  constructor
  · intro h
    obtain ⟨w,_,rfl⟩ := mem_image.mp h
    exact tally_sum _
  · intro h
    obtain ⟨w,hw⟩ := card_pos.mp (fiber_pos h)
    exact mem_image.mpr ⟨w,mem_univ _,(mem_filter.mp hw).2⟩

theorem regroup (q s : ℕ) (g : (Fin q → ℕ) → ℝ) :
    ∑ w : Fin s → Fin q, g (tally w) =
    ∑ u ∈ histograms q s, (fiber s u).card * g u := by
  have hh := sum_fiberwise_of_maps_to
    (s := (univ : Finset (Fin s → Fin q))) (t := histograms q s) (g := tally)
    (fun w hw ↦ mem_image_of_mem _ hw) (fun w ↦ g (tally w))
  refine hh.symm.trans (sum_congr rfl ?_)
  intro u _
  refine (sum_congr rfl (fun w hw ↦ congrArg g (mem_filter.mp hw).2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  rfl

def halves (q s : ℕ) : ((Fin s → Fin q) × (Fin s → Fin q)) ≃ Tuple s (Fin q) where
  toFun p j := if j.1 then p.1 j.2 else p.2 j.2
  invFun v := (half v true,half v false)
  left_inv p := rfl
  right_inv v := by
    funext j
    rcases j with ⟨_|_,k⟩ <;> rfl

theorem collision_sum (q s : ℕ) :
    ((ties q s).card : ℝ) = ∑ u ∈ histograms q s, ((fiber s u).card : ℝ)^2 := by
  rw [ties,← sum_boole,← Equiv.sum_comp (halves q s),Fintype.sum_prod_type]
  have hi (w : Fin s → Fin q) :
      ∑ v : Fin s → Fin q, (if balanced (halves q s (w,v)) then (1:ℝ) else 0) =
      (fiber s (tally w)).card := by
    have h (v : Fin s → Fin q) : balanced (halves q s (w,v)) ↔ tally v = tally w := eq_comm
    simp [h,fiber]
  simp_rw [hi]
  rw [regroup q s (fun u ↦ ((fiber s u).card:ℝ))]
  simp only [sq]

theorem total_size (q s : ℕ) :
    ∑ u ∈ histograms q s, ((fiber s u).card:ℝ) = (q:ℝ)^s := by
  simpa using (regroup q s (fun _ ↦ 1)).symm

def likelihood (s : ℕ) (u : Fin q → ℕ) :=
  ((fiber s u).card:ℝ)/(q:ℝ)^s

def benchmark (q s : ℕ) :=
  (∑ u ∈ histograms q s, negMulLog (likelihood s u)) / s

end TruthMines.Composition
