module
public import TruthMines.Results.DistributedReadoutBarrier.PairMass
public import TruthMines.Results.DistributedReadoutBarrier.History
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Separating single-site and joint faults retains the square of the
occupied fraction on the double-fault term. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {n b d c q : ℕ}

open Function (update)

variable {P Q : Port d} {i j : Fin b} {v : Vec b d c q}

variable {W : Network n b d c q} {ρ τ : ℝ}

private theorem upd0 (i : Fin b) : update (0 : Labels b d) i 0 = 0 :=
  Function.update_eq_self i _

private theorem pair_sum (hij : i ≠ j) (g : Labels b d → ℝ) :
    ∑ f : Labels b d, (by
      classical
      exact if sameOff {i,j} f 0 then g f else 0 : ℝ) =
    ∑ t : Letter d, ∑ a : Letter d, g (update (update (0 : Labels b d) j t) i a) := by
  classical
  have h (f : Labels b d) (hf : sameOff {i,j} f 0) :
      update (update (0 : Labels b d) j (f j)) i (f i) = f := by
    funext k
    by_cases hk : k = i
    · subst k
      simp
    by_cases hl : k = j
    · subst k
      simp [hk]
    · rw [Function.update_of_ne hk, Function.update_of_ne hl]
      exact (hf k (by simp [hk,hl])).symm
  rw [← sum_filter, ← Fintype.sum_prod_type
    (fun p : Letter d × Letter d => g (update (update (0 : Labels b d) j p.1) i p.2))]
  apply sum_bij' (fun f _ => (f j,f i)) (fun p _ => update (update (0 : Labels b d) j p.1) i p.2)
  · intro _ _
    exact mem_univ _
  · intro p _
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro k hk
    simp only [mem_insert, mem_singleton, not_or] at hk
    rw [Function.update_of_ne hk.1, Function.update_of_ne hk.2]
  · intro f hf
    exact h f (mem_filter.mp hf).2
  · intro p _
    simp [Function.update_of_ne hij.symm]
  · intro f hf
    rw [h f (mem_filter.mp hf).2]

private theorem coeff_pair (hij : i ≠ j) (hc : W.coeff 0 = 1)
    (hg : W.grouped {i,j} (fun _ => ρ) (d * ρ^2))
    (t a : Letter d) :
    ‖W.coeff (update (update (0 : Labels b d) j t) i a)‖^2 =
      (if a = 0 then 1 else ρ^2) * (if t = 0 then 1 else ρ^2) := by
  have h : ‖W.coeff (update (0 : Labels b d) j t)‖^2 = if t = 0 then 1 else ρ^2 := by
    split
    · next e => rw [e, upd0, hc]; simp
    · next e =>
      rw [(hg j (by simp)).2 _ (by rwa [Function.update_self]), Function.update_idem, upd0, hc]
      simp
  by_cases ha : a = 0
  · rw [ha, Function.update_comm hij.symm, upd0, h, ite_eq_left rfl, one_mul]
  · rw [(hg i (by simp)).2 _ (by rwa [Function.update_self]), Function.update_idem,
      Function.update_comm hij.symm, upd0, h, ite_eq_right ha]

private theorem charge (hij : i ≠ j) (hc : W.coeff 0 = 1)
    (hg : W.grouped {i,j} (fun _ => ρ) (d * ρ^2)) (v : Vec b d c q) (t a : Letter d) :
    (if update (update (0 : Labels b d) j t) i a = (0 : Labels b d) then (0 : ℝ) else
      ‖W.coeff (update (update (0 : Labels b d) j t) i a)‖^2 * massAt v (update (update (0 : Labels b d) j t) i a)) ≤
      ((if t = 0 then ρ^2 * massAt v (update (0 : Labels b d) i a) else 0) +
       (if a = 0 then ρ^2 * massAt v (update (0 : Labels b d) j t) else 0)) +
        ρ^4 * massAt v (update (update (0 : Labels b d) j t) i a) := by
  have e := massAt_nonneg v (update (update (0 : Labels b d) j t) i a)
  have es := massAt_nonneg v (update (0 : Labels b d) i a)
  have et := massAt_nonneg v (update (0 : Labels b d) j t)
  rw [coeff_pair hij hc hg]
  split
  · split_ifs <;> positivity
  · next hz =>
    by_cases ht : t = 0
    · subst t
      have ha : a ≠ 0 := by rintro rfl; apply hz; rw [upd0, upd0]
      rw [upd0, ite_eq_right ha, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right ha,
        mul_one, add_zero]
      exact le_add_of_nonneg_right (by positivity)
    · rw [ite_eq_right ht, ite_eq_right ht, zero_add]
      by_cases ha : a = 0
      · subst a
        rw [Function.update_comm hij.symm, upd0, ite_eq_left rfl, ite_eq_left rfl, one_mul]
        exact le_add_of_nonneg_right (by positivity)
      · rw [ite_eq_right ha, ite_eq_right ha, zero_add]
        exact le_of_eq (by ring)

public theorem pair_fault (hij : i ≠ j) (hc : W.coeff 0 = 1)
    (hg : W.grouped {i,j} (fun _ => ρ) (d * ρ^2)) (v : Vec b d c q) (x : Input n) :
    ({W with branch := fun _ f z => v (f,z)} : Network n b d c q).faultMass {i,j} x ≤
      (ρ^2 * ∑ a : Letter d, massAt v (update (0 : Labels b d) i a)) +
      (ρ^2 * ∑ t : Letter d, massAt v (update (0 : Labels b d) j t)) +
      ρ^4 * ∑ t : Letter d, ∑ a : Letter d, massAt v (update (update (0 : Labels b d) j t) i a) := by
  classical
  let g (f : Labels b d) := if f = 0 then (0 : ℝ) else ‖W.coeff f‖^2 * massAt v f
  have he : ({W with branch := fun _ f z => v (f,z)} : Network n b d c q).faultMass {i,j} x =
      ∑ f, if sameOff {i,j} f 0 then g f else 0 := by
    unfold Network.faultMass
    apply sum_congr rfl
    intro f _
    by_cases hs : sameOff {i,j} f 0 <;> by_cases hf : f = 0 <;>
      simp [hs, hf, g, massAt, vectorNormSq]
  rw [he, pair_sum hij]
  refine le_trans (sum_le_sum fun t _ => sum_le_sum fun a _ => charge hij hc hg v t a) ?_
  simp only [sum_add_distrib, sum_ite_irrel, Fintype.sum_ite_eq', sum_const_zero, mul_sum]
  exact le_rfl

end
end TruthMines.Results.DistributedReadoutBarrier
