module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration.Weight

/-! # The regular radial logarithmic derivative of the Weyl density

The derivative is the global continuous `weightPrime`. On regular
points its logarithmic derivative has the usual root-pair expression.
This identity is derived by differentiating the actual Vandermonde
product, with no assumed Jacobian formula.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Finset Matrix
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration

variable {N : ℕ}

private theorem hasDerivAt_prod_log {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (c : ι → ℂ) (t : ℝ)
    (h : ∀ i ∈ s, HasDerivAt (F i) (F i t * c i) t) :
    HasDerivAt (fun u => ∏ i ∈ s, F i u)
      ((∏ i ∈ s, F i t) * ∑ i ∈ s, c i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (1 : ℂ)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    have hh := (h i (Finset.mem_insert_self _ _)).fun_mul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
    convert hh using 1; ring

/-- Logarithmic derivative of one root pair away from its collision
hyperplane, in the exact centered angle direction. -/
def rootDrift (a i j : Fin N) (t : Torus N) : ℂ :=
  Complex.I * ((angleDirection a j : ℂ) - (angleDirection a i : ℂ)) *
    ((coord t j + coord t i)/(coord t j - coord t i))

/-- The sum of the positive-root logarithmic derivatives. -/
def logDrift (a : Fin N) (t : Torus N) : ℂ :=
  ∑ i : Fin N, ∑ j ∈ Ioi i, rootDrift a i j t

private def rootFactor (t : Torus N) (i j : Fin N) : ℂ :=
  star (coord t j-coord t i)*(coord t j-coord t i)

private theorem rootFactor_deriv (hN : 0 < N) (t : Torus N) (a i j : Fin N)
    (hne : coord t j ≠ coord t i) :
    HasDerivAt (fun s => rootFactor (torusMotion hN a s t) i j)
      (rootFactor t i j * rootDrift a i j t) 0 := by
  have h := (hasDerivAt_coord_motion hN a j t 0).fun_sub
    (hasDerivAt_coord_motion hN a i t 0)
  have hh := h.star.fun_mul h
  simp only [torusMotion_zero] at hh
  convert hh using 1
  · rfl
  · unfold rootFactor rootDrift
    simp only [star_sub,star_mul,coord_star]
    simp only [Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
    field_simp [coord_ne_zero t j,coord_ne_zero t i,sub_ne_zero.mpr hne]
    ring

/-- On the regular torus, the genuine continuous derivative of the Weyl
weight is its logarithmic root derivative times the weight. -/
theorem weightPrime_apply_regular (hN : 0 < N) (t : Torus N) (ht : t ∈ regularSet N)
    (a : Fin N) : weightPrime a t = weylWeight N t * logDrift a t := by
  have hinj : Function.Injective (coord t) := ht
  have he (i : Fin N) :
      HasDerivAt (fun s => ∏ j ∈ Ioi i, rootFactor (torusMotion hN a s t) i j)
        ((∏ j ∈ Ioi i, rootFactor (torusMotion hN a 0 t) i j) *
          ∑ j ∈ Ioi i, rootDrift a i j t) 0 := by
    apply hasDerivAt_prod_log
    intro j hj
    simpa only [torusMotion_zero] using rootFactor_deriv hN t a i j
      (fun heq => ne_of_gt (Finset.mem_Ioi.mp hj) (hinj heq))
  have hh := hasDerivAt_prod_log (Finset.univ : Finset (Fin N))
    (fun i s => ∏ j ∈ Ioi i, rootFactor (torusMotion hN a s t) i j)
    (fun i => ∑ j ∈ Ioi i, rootDrift a i j t) 0 (fun i _ => he i)
  simp only [torusMotion_zero] at hh
  have hprod (z : Torus N) : weylWeight N z = ∏ i : Fin N, ∏ j ∈ Ioi i, rootFactor z i j :=
    weylWeight_product z
  have hder : HasDerivAt (fun s => weylWeight N (torusMotion hN a s t))
      (weylWeight N t * logDrift a t) 0 := by
    simpa only [hprod, logDrift] using hh
  have hactual := weightPrime_spec hN a t 0
  change HasDerivAt (fun s => weylWeight N (torusMotion hN a s t))
    (weightPrime a (torusMotion hN a 0 t)) 0 at hactual
  rw [torusMotion_zero] at hactual
  exact hactual.unique hder

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration
