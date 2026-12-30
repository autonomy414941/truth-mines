module
public import TruthMines.Results.DistributedReadoutBarrier.PhysicalSlices
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Componentwise comparison on the full Hilbert space, including arbitrary
entanglement across components on the completeness side. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α : Type} [Fintype α] {G H : Op α} {C : Dressed α} {ε μ ρ : ℝ}

variable {r : ℕ}

@[expose] public def tensorWitness (v : Fin r → α → ℂ) (x : Fin r → α) : ℂ :=
  ∏ i, v i (x i)

public theorem tensor_unit {v : Fin r → α → ℂ} (hv : ∀ i, vectorNormSq (v i) = 1) :
    vectorNormSq (tensorWitness v) = 1 := by
  unfold vectorNormSq tensorWitness
  simp_rw [norm_prod, ← prod_pow]
  rw [← Fintype.prod_sum (κ := fun _ : Fin r => α) (fun i x => ‖v i x‖^2)]
  exact prod_eq_one fun i _ => hv i

omit [Fintype α] in
private theorem slice_tensor [Nonempty α] (v : Fin r → α → ℂ) (i : Fin r)
    (y : {j : Fin r // j ≠ i} → α) :
    ∃ z : ℂ, (fun x => tensorWitness v ((Equiv.piSplitAt i (fun _ => α)).symm (x,y))) =
      z • v i := by
  let e := Equiv.piSplitAt i (fun _ => α)
  let f (x : α) := e.symm (x,y)
  let a := Classical.choice (inferInstance : Nonempty α)
  have hf (x : α) : (f x i, fun j : {j : Fin r // j ≠ i} => f x j) = (x,y) :=
    e.apply_symm_apply _
  refine ⟨∏ k ∈ univ.erase i, v k (f a k),?_⟩
  funext x
  change ∏ k, v k (f x k) = _ * v i x
  rw [← prod_erase_mul _ _ (mem_univ i), show f x i = x from congrArg Prod.fst (hf x)]
  apply congrArg (fun s => s * v i x)
  apply prod_congr rfl
  intro k hk
  have he (u : α) : f u k = y ⟨k,(mem_erase.mp hk).1⟩ :=
    congrFun (congrArg Prod.snd (hf u)) ⟨k,(mem_erase.mp hk).1⟩
  rw [he x, he a]

variable [DecidableEq α]

public theorem component_energy [Nonempty α] {v : Fin r → α → ℂ}
    (hv : ∀ i, vectorNormSq (v i) = 1) (i : Fin r) (H : Op α) :
    energy (inflate (Equiv.piSplitAt i (fun _ => α)) H) (tensorWitness v) =
    energy H (v i) := by
  let e := Equiv.piSplitAt i (fun _ => α)
  have hn := norm_slices e (tensorWitness v)
  rw [tensor_unit hv] at hn
  rw [energy_slices]
  refine Eq.trans ?_ ((congrArg (fun z => z * energy H (v i)) hn.symm).trans (one_mul _))
  rw [sum_mul]
  apply sum_congr rfl
  intro y _
  obtain ⟨c,hc⟩ := slice_tensor v i y
  unfold e
  rw [hc, energy_scalar, norm_scalar, hv, mul_one]

public theorem assemble_comparison [Nonempty α] (hr : 0 < r)
    (N Y : Fin r → Op α) (cost : Fin r → ℝ)
    (h : ∀ i, ∀ v : α → ℂ, vectorNormSq v = 1 →
      ∃ u : α → ℂ, vectorNormSq u = 1 ∧ energy (N i) u ≤ energy (Y i) v + cost i)
    (ψ : (Fin r → α) → ℂ) (hψ : vectorNormSq ψ = 1) :
    ∃ φ : (Fin r → α) → ℂ, vectorNormSq φ = 1 ∧ energy (assembled N) φ ≤
      energy (assembled Y) ψ + (r : ℝ)⁻¹ * ∑ i, cost i := by
  have localChoice (i : Fin r) :
      ∃ u : α → ℂ, vectorNormSq u = 1 ∧ energy (N i) u ≤
        energy (inflate (Equiv.piSplitAt i (fun _ => α)) (Y i)) ψ + cost i := by
    obtain ⟨v,hv,he⟩ := choose_slice (Equiv.piSplitAt i (fun _ => α)) (Y i) ψ hψ
    obtain ⟨u,hu,hc⟩ := h i v hv
    exact ⟨u,hu,hc.trans (add_le_add_left he _)⟩
  choose v hv hle using localChoice
  refine ⟨tensorWitness v,tensor_unit hv,?_⟩
  unfold assembled
  rw [energy_weighted, energy_weighted, ← mul_sum, ← mul_sum, ← mul_add, ← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro i _
  rw [component_energy hv]
  exact hle i

end
end TruthMines.Results.DistributedReadoutBarrier
