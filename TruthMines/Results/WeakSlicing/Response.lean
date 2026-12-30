module

public import TruthMines.Results.WeakSlicing.Translated
public import TruthMines.Results.WeakSlicing.Abel

/-!
# Projected transport controls every translated slice
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeakSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar

open Finset

variable {d n : ℕ} (μ ν : Measure (Disk d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def delta : Test d →ₗ[ℝ] ℝ where
  toFun f := (∫ x, f x.val ∂μ) - ∫ x, f x.val ∂ν
  map_add' f g := by
    simp only [ContinuousMap.add_apply]
    rw [integral_add (compact_int (by fun_prop)) (compact_int (by fun_prop)),
      integral_add (compact_int (by fun_prop)) (compact_int (by fun_prop))]
    ring
  map_smul' c f := by
    simp only [ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul, integral_const_mul]
    ring

lemma delta_apply (f : Test d) :
    delta μ ν f = (∫ x, f x.val ∂μ) - ∫ x, f x.val ∂ν := rfl

lemma sliced_nn (V : Submodule ℝ (Space d)) : 0 ≤ sliced μ ν V :=
  integral_nonneg (projected_nonneg μ ν V)

namespace Slab

variable {l : ℕ} (A : Slab d n l) (K R : ℝ)

def response (f : Test d) (s : ℝ) :=
  (∫ x, A.shifted K R f s x ∂μ) - ∫ x, A.shifted K R f s x ∂ν

lemma response_cont (f : Test d) : Continuous (A.response μ ν K R f) := by
  apply Continuous.sub <;> apply average_cont <;> unfold Function.uncurry <;> fun_prop

variable {K R}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma response_high {f : Test d} (hK : 0 < K) (hf : vanishes f (5*R)) (s : ℝ) (hs : (5*R+K)^2 < s) :
    A.response μ ν K R f s = 0 := by
  simp [response,A.shifted_high hK hf hs]

private lemma response_upper (hK : 0 < K) (hR : 0 < R) {f : Test d} {L : ℝ} (hL : 0 < L)
    (h : ∀ x y, |f x - f y| ≤ L * dist x y) (s : ℝ) :
    A.response μ ν K R f s ≤ (5*R)^(2*n+l) * unitVolume A.V * (L*K) * sliced μ ν A.V := by
  let G (g : Orth d) (x : Disk d) := A.test K R f s g (proj A.V g x)
  have hc : Continuous (Function.uncurry G) := by unfold G Function.uncurry; fun_prop
  have he (ρ : Measure (Disk d)) [IsProbabilityMeasure ρ] :
      (∫ x, A.shifted K R f s x ∂ρ) = ∫ g, ∫ x, G g x ∂ρ ∂orthHaar d :=
    (integral_integral_swap (f := G) (compact_int hc)).symm
  have hv := unitVolume_pos A.V
  rw [response,he μ,he ν,
    ← integral_sub (compact_int (average_cont hc)) (compact_int (average_cont hc)),
    sliced, ← integral_const_mul]
  exact integral_mono ((compact_int (average_cont hc)).sub (compact_int (average_cont hc)))
    ((projected_int μ ν A.V).const_mul _) fun g =>
      projected_test μ ν A.V g (f := A.test K R f s g) (by fun_prop)
        (by positivity) (A.test_lip hK hR h s g)

lemma response_bound (hK : 0 < K) (hR : 0 < R) {f : Test d} {L : ℝ} (hL : 0 < L)
    (h : ∀ x y, |f x - f y| ≤ L * dist x y) (s : ℝ) :
    |A.response μ ν K R f s| ≤ (5*R)^(2*n+l) * unitVolume A.V * (L*K) * sliced μ ν A.V := by
  refine abs_le.mpr ⟨?_,A.response_upper μ ν hK hR hL h s⟩
  have e := A.response_upper μ ν hK hR (f := -f) hL (fun x y => by
    simpa only [ContinuousMap.neg_apply,neg_sub_neg,abs_sub_comm (f y) (f x)] using h x y) s
  have hn (x : Disk d) : A.shifted K R (-f) s x = - A.shifted K R f s x := by
    simp only [shifted,test,ContinuousMap.neg_apply,integral_neg]
  simp only [response,hn,integral_neg] at e
  unfold response
  linarith

end Slab

end TruthMines.WeakSlicing
