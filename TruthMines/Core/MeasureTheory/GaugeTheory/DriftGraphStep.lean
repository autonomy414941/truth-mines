module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DriftGraphRefresh
import Mathlib.Tactic

/-!
# One step of elimination on a directed cycle

A vertex with one distinct predecessor is integrated by composition.
A final vertex with a self-edge is integrated by the controlled trace.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DriftGraph

open _root_.MeasureTheory DriftKernel Finset Function SlabPowers

variable {I X : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : I → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
  {S : Finset I} {f : I → I} {K : I → C(X × X, ℝ)} {i j : I}

omit [T2Space X] in
theorem fixed (hi : i ∈ S) (hf : f i = i) (h : ∀ k ∈ S, f k = i → k = i) :
    total μ S f K =
      (∫ x, K i (x,x) ∂μ i) * total μ (S.erase i) f K := by
  unfold total
  rw [refresh μ i _ (weight_cont _ _ _), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have he (v : X) : weight S f K (update x i v) =
      K i (v,v) * weight (S.erase i) f K x := by
    unfold weight
    rw [← mul_prod_erase _ _ hi, hf, update_self]
    exact congrArg (_ * ·) (off x v (notMem_erase i S)
      (fun k hk e => (mem_erase.mp hk).1 (h k (mem_of_mem_erase hk) e)))
  simp_rw [he]
  rw [integral_mul_const]

theorem splice (hi : i ∈ S) (hj : j ∈ S) (hj' : j ≠ i)
    (hf : f j = i) (h : ∀ k ∈ S, f k = i → k = j) :
    total μ S f K = total μ (S.erase i) (update f j (f i))
      (update K j (join (μ i) (K j) (K i))) := by
  have hx : f i ≠ i := fun e => hj' (h i hi e).symm
  have ha : j ∈ S.erase i := mem_erase.mpr ⟨hj',hj⟩
  unfold total
  rw [refresh μ i _ (weight_cont _ _ _)]
  apply integral_congr_ae
  filter_upwards with x
  let D := (S.erase i).erase j
  have he (v : X) : weight S f K (update x i v) =
      K j (x j,v) * K i (v,x (f i)) * weight D f K x := by
    unfold weight
    rw [← mul_prod_erase _ _ hi, ← mul_prod_erase _ _ ha,hf,
      update_self,update_of_ne hx, update_of_ne hj', ← mul_assoc,
      mul_comm (K i (v,x (f i)))]
    exact congrArg (_ * ·) (off (S := D) x v (by simp [D]) (fun k hk e =>
      (mem_erase.mp hk).1 (h k (mem_of_mem_erase (mem_of_mem_erase hk)) e)))
  simp_rw [he]
  rw [integral_mul_const]
  unfold weight
  rw [← mul_prod_erase (S.erase i) _ ha, update_self, update_self, join_apply]
  apply congrArg (_ * ·)
  apply prod_congr rfl
  intro k hk
  simp [(mem_erase.mp hk).1]

omit [Fintype I] [DecidableEq I] in
theorem trace {ν : Measure X} [IsProbabilityMeasure ν]
    {L : C(X × X, ℝ)} {r : ℝ} {d k : ℕ} (h : DriftKernel.Path r ν ν L k)
    (hr : 0 ≤ r) (hu : r ≤ 1) (hd : 1 < d) (hk : d ≤ k) :
    |(∫ x, L (x,x) ∂ν)-1| ≤ r^d := by
  refine le_trans ?_ (pow_le_pow_of_le_one hr hu hk)
  cases h with
  | one => omega
  | append a b => exact a.loop b

end TruthMines.Core.MeasureTheory.GaugeTheory.DriftGraph
