module

public import TruthMines.Results.VacuumHarmonicContinuation.TraceFree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The tensor wave equation for the harmonic Hessian -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ} {d : Idx}

theorem fourth_swap (h : Region g U) (hp : p ∈ U) (a b i : Idx) :
    T g 4 p ![a,a,b,i] - T g 4 p ![a,b,a,i] =
      (∑ j, bend (entries (row (field g 1 p) a)) a b i j * T g 1 p ![j]) +
        ∑ j, bend (entries (field g 0 p)) a b i j * T g 2 p ![a,j] := by
  have he := congrFun (firstCommute h hp 1 a) ![a,b,i]
  rw [Pi.add_apply,twist_one,twist_one] at he
  exact he

theorem fourth_curl (h : Region g U) (hp : p ∈ U) (a b i : Idx) :
    curl (T g 4 p) ![a,b,a,i] =
      (∑ j, bend (entries (field g 0 p)) a b a j * T g 2 p ![j,i]) +
        ∑ j, bend (entries (field g 0 p)) a b i j * T g 2 p ![a,j] :=
  (congrFun (commute h hp 2) ![a,b,a,i]).trans (twist_two _ _ a b a i)

def residue (A : Arr 4) : Arr 2 := tr A - crossTr (curl A) - crossTr (curl A)

theorem para_residue : Parallel residue :=
  (para_tr.sub (para_cross.comp para_curl)).sub (para_cross.comp para_curl)

theorem fourth_relation (h : Region g U) (hp : p ∈ U) (hw : waveTime g U) :
    residue (T g 4 p) = 0 := by
  apply zero_pair
  intro b i
  let e (a : Idx) := ∑ j, bend (entries (row (field g 1 p) a)) a b i j * T g 1 p ![j]
  let v (a : Idx) := ∑ j, bend (entries (field g 0 p)) a b a j * T g 2 p ![j,i]
  have he : (∑ a, sign a * e a) = 0 := by
    unfold e
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc,← Finset.sum_mul,bend_bianchi h hp,zero_mul,Finset.sum_const_zero]
  have hv : (∑ a, sign a * v a) = 0 := by
    unfold v
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc,← Finset.sum_mul,bend_ricci h hp,zero_mul,Finset.sum_const_zero]
  have hr (a : Idx) :
      T g 4 p ![a,a,b,i] - curl (T g 4 p) ![a,b,a,i] - curl (T g 4 p) ![a,b,a,i] =
        T g 4 p ![b,a,a,i] + e a - v a := by
    have hc : curl (T g 4 p) ![a,b,a,i] = T g 4 p ![a,b,a,i] - T g 4 p ![b,a,a,i] := rfl
    unfold e v
    linarith only [hc,fourth_swap h hp a b i,fourth_curl h hp a b i]
  change (∑ a, sign a * T g 4 p ![a,a,b,i]) -
      (∑ a, sign a * curl (T g 4 p) ![a,b,a,i]) -
      (∑ a, sign a * curl (T g 4 p) ![a,b,a,i]) = 0
  simp only [← Finset.sum_sub_distrib,← mul_sub,hr]
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    fourth_zero h hp hw,he,hv,add_zero,sub_zero]

theorem sixth_relation (h : Region g U) (hp : p ∈ U) (hw : waveTime g U) (a b : Idx) :
    residue (slice (T g 6 p) a b) = 0 :=
  para_residue.slice_zero h hp (A := T g 4) (B := T g 5) (C := T g 6)
    (fun _ hq => stepT h hq 4) (stepT h hp 5) (fun _ hq => fourth_relation h hq hw) a b

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
