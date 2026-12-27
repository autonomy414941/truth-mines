module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DriftHaarPath
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-!
# Refreshing one spin in a product of directed kernels

Probabilities may differ from site to site. The graph can have trees
entering its cycles. Integrating a source removes its incident edge.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DriftGraph

open _root_.MeasureTheory DriftKernel Finset Function

variable {I X : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace X]
  [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : I → Measure X) [∀ i, IsProbabilityMeasure (μ i)]

theorem refresh (i : I) (F : (I → X) → ℝ) (hF : Continuous F) :
    (∫ x, F x ∂Measure.pi μ) =
      ∫ x, ∫ v, F (update x i v) ∂μ i ∂Measure.pi μ := by
  let T : (I → X) × X → (I → X) := fun p => update p.1 i p.2
  have hc : Continuous T := continuous_update (A := fun _ : I => X) i
  have hmap : Measure.pi μ = ((Measure.pi μ).prod (μ i)).map T := by
    apply Measure.pi_eq
    intro s hs
    have he : T ⁻¹' (Set.univ.pi s) =
        ((↑(univ.erase i) : Set I).pi s) ×ˢ (s i) := by
      ext p
      simp only [Set.mem_preimage,Set.mem_prod,Set.mem_pi,Set.mem_univ,true_implies,
        mem_coe,mem_erase,mem_univ,and_true,T]
      constructor
      · intro h
        exact ⟨fun j hj => by simpa [hj] using h j, by simpa using h i⟩
      · rintro ⟨h,h'⟩ j
        by_cases hj : j = i
        · subst j
          simpa using h'
        · simpa [hj] using h j hj
    rw [Measure.map_apply hc.measurable (MeasurableSet.univ_pi hs), he, Measure.prod_prod,
      Measure.pi_pi_finset, prod_erase_mul _ _ (mem_univ i)]
  have e := integral_map (μ := (Measure.pi μ).prod (μ i)) hc.measurable.aemeasurable
    hF.aestronglyMeasurable
  rw [← hmap, integral_prod (fun p => F (T p)) (finite (hF.comp hc))] at e
  exact e

omit [Fintype I] [DecidableEq I] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] in
def weight (S : Finset I) (f : I → I) (K : I → C(X × X, ℝ)) (x : I → X) :=
  ∏ i ∈ S, K i (x i,x (f i))

omit [Fintype I] [DecidableEq I] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] in
theorem weight_cont (S : Finset I) (f : I → I) (K : I → C(X × X, ℝ)) :
    Continuous (weight S f K) := by
  unfold weight
  fun_prop

def total (S : Finset I) (f : I → I) (K : I → C(X × X, ℝ)) :=
  ∫ x, weight S f K x ∂Measure.pi μ

variable {S : Finset I} {f : I → I} {K : I → C(X × X, ℝ)} {i : I}

omit [Fintype I] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] in
theorem off (x : I → X) (v : X) (a : i ∉ S) (b : ∀ j ∈ S, f j ≠ i) :
    weight S f K (update x i v) = weight S f K x := by
  apply prod_congr rfl
  intro j hj
  have e : j ≠ i := by rintro rfl; exact a hj
  simp [e,b j hj]

theorem leaf (hi : i ∈ S) (h : ∀ j ∈ S, f j ≠ i)
    (hc : mean (μ i) (K i) 1) :
    total μ S f K = total μ (S.erase i) f K := by
  unfold total
  rw [refresh μ i _ (weight_cont _ _ _)]
  apply integral_congr_ae
  filter_upwards with x
  have he (v : X) : weight S f K (update x i v) =
      K i (v,x (f i)) * weight (S.erase i) f K x := by
    unfold weight
    rw [← mul_prod_erase _ _ hi, update_self,update_of_ne (h i hi)]
    exact congrArg (_ * ·) (off x v (notMem_erase i S)
      (fun j hj => h j (mem_of_mem_erase hj)))
  simp_rw [he]
  rw [integral_mul_const,hc _,one_mul]

end TruthMines.Core.MeasureTheory.GaugeTheory.DriftGraph
