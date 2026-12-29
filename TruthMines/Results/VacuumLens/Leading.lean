module

public import TruthMines.Results.VacuumLens.MinorLimit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The determinant identities for the leading and next coefficients
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset


open Filter Topology
open scoped Matrix

variable {F : ℝ → Mat} {h a : ℝ} {s : Finset ℝ} {D R : Mat}

namespace Leading

theorem symmetric (hd : Leading F h a D) (hs : ∀ᶠ x in 𝓝[≠] a, (F x)ᵀ = F x)
    (i j : Fin 3) : D i j = D j i := by
  apply tendsto_nhds_unique (hd i j)
  refine (hd j i).congr' ?_
  filter_upwards [hs] with x hx
  exact congrArg (weight h a x * ·) (congrFun (congrFun hx i) j)

theorem trace (hd : Leading F h a D) :
    Tendsto (fun x => weight h a x*(F x).trace) (𝓝[≠] a) (𝓝 D.trace) := by
  simp only [Matrix.trace,Matrix.diag_apply,Finset.mul_sum]
  exact tendsto_finsetSum _ fun i _ => hd i i

theorem positive (hd : Leading F h a D) (hs : poleSign h a F) (hn : a ≠ 0 ∨ h=0) :
    0 < D.trace := by
  obtain ⟨c,hc,ht⟩ := hs
  suffices c=D.trace by exact this ▸ hc
  refine tendsto_nhds_unique ht (hd.trace.congr' ?_)
  refine Eventually.of_forall fun x => ?_
  by_cases ha : a=0
  · simp [ha,hn.resolve_left (not_not.mpr ha),weight]
  simp [ha,weight]

theorem negative (hd : Leading F h 0 D) (hs : poleSign h 0 F) (hn : h≠0) :
    0 < (-D).trace := by
  obtain ⟨c,hc,ht⟩ := hs
  rw [Matrix.trace_neg]
  have he : c= -D.trace := by
    refine tendsto_nhds_unique ht (hd.trace.neg.congr' ?_)
    exact Eventually.of_forall fun x => by simp [hn,weight]
  exact he ▸ hc

theorem minors (hd : Leading F h a D) (hp : MinorOrder s h F) (ha : a ∈ s)
    (i j k : Fin 3) : pivot i j k D = 0 := by
  obtain ⟨c,hc⟩ := hp.pivot_order ha i j k
  have ht := (weight_zero h a).mul hc
  rw [zero_mul] at ht
  have hm := ((hd i j).mul (hd k k)).sub ((hd i k).mul (hd k j))
  unfold pivot
  refine tendsto_nhds_unique hm (ht.congr' ?_)
  exact Eventually.of_forall fun x => by unfold pivot; ring

theorem tangent (hd : Leading F 0 0 D) (hr : Subleading F D R)
    (hp : MinorOrder s 0 F) (ha : 0 ∈ s) (i j k : Fin 3) :
    R i j*D k k + D i j*R k k - R i k*D k j - D i k*R k j = 0 := by
  obtain ⟨c,hc⟩ := hp.pivot_order ha i j k
  have ht := (punctured_id 0).mul hc
  rw [zero_mul] at ht
  have hm := ((((hr i j).mul (hd k k)).add ((hr k k).const_mul (D i j))).sub
    ((hr i k).mul (hd k j))).sub ((hr k j).const_mul (D i k))
  refine tendsto_nhds_unique hm (ht.congr' ?_)
  filter_upwards [punctured_ne 0 0] with x hx
  have he := hd.minors hp ha i j k
  simp [weight,pivot] at he ⊢
  field_simp
  linear_combination he

theorem next_symmetric (hd : Leading F 0 0 D) (hr : Subleading F D R)
    (hs : ∀ᶠ x in 𝓝[≠] 0, (F x)ᵀ = F x) (i j : Fin 3) : R i j = R j i := by
  apply tendsto_nhds_unique (hr i j)
  refine (hr j i).congr' ?_
  filter_upwards [hs] with x hx
  have he : F x j i = F x i j := congrFun (congrFun hx i) j
  rw [he,hd.symmetric hs j i]

end Leading

end TruthMines.Results.VacuumLens
