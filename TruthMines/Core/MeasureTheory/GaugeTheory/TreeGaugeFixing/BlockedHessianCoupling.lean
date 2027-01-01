/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing.BlockedHessianSymbols
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Actual longitudinal and transverse coupling bounds

These estimates are for the actual projected Fourier vectors, not an
assumed block matrix. The longitudinal floor uses the zero and four
single-flip fibers. The two pieces of the projected adjoint of the
coarse gradient satisfy the sharp alias sums proved in AliasAlgebra.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell

open Wegner

def aliasGradient (z : FourierLink) (l : Vertex) : FourierLink :=
  fineGradient (aliasPhase z l)

def aliasDelta (z : FourierLink) (l : Vertex) : ℝ :=
  fourierEnergy (aliasGradient z l)

def coarseDelta (z : FourierLink) : ℝ := fourierEnergy (coarseGradient z)

theorem aliasDelta_eq {z : FourierLink} (hz : ∀ i,‖z i‖=1) (l : Vertex) :
    aliasDelta z l=4*aliasSigma (halfS z) l := aliasGradient_energy hz l

theorem coarseDelta_eq {z : FourierLink} (hz : ∀ i,‖z i‖=1) :
    coarseDelta z=4*∑ i,baseU (halfS z) i := coarseGradient_energy hz

theorem aliasDelta_pos {z : FourierLink} (hz : ∀ i,‖z i‖=1) (hRe : ∀ i,0≤(z i).re)
    (hK : 0<coarseDelta z) (l : Vertex) : 0<aliasDelta z l := by
  have hs := halfS_nonneg z
  have hs' : ∀ i,halfS z i≤1 := fun i=>(halfS_le_half hz hRe i).trans (by norm_num)
  have h := aliasSigma_lower (halfS z) hs hs' l
  rw [aliasDelta_eq hz]
  rw [coarseDelta_eq hz] at hK
  linarith

theorem fineGradient_component_energy {z : FourierLink} (hz : ∀ i,‖z i‖=1)
    (l : Vertex) (i : Axis) : Complex.normSq (aliasGradient z l i)=4*aliasS (halfS z) l i := by
  have h := aliasPhase_halfS hz l i
  change Complex.normSq (aliasGradient z l i)/4=_ at h
  linarith

private theorem vertexBit_zero (i : Axis) : vertexBit 0 i=false := by revert i; decide

theorem aliasSigma_zero (s : Axis→ℝ) : aliasSigma s 0=∑ i,s i := by
  unfold aliasSigma
  apply Finset.sum_congr rfl
  intro i _
  simp [aliasS,aliasC,vertexBit_zero]

private theorem sigma_single (s : Axis→ℝ) (hs : ∀ i,0≤s i)
    (l : Vertex) (hl : l∈({1,2,4,8} : Finset Vertex)) :
    aliasSigma s l≤1+∑ i,s i := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hl
  rcases hl with rfl|rfl|rfl|rfl <;>
    norm_num [aliasSigma,aliasS,aliasC,vertexBit,Fin.sum_univ_succ] <;>
    linarith [hs 0,hs 1,hs 2,hs 3]

/-- The actual surviving normalized gradient line has squared coupling
at least four, uniformly at every nonzero coarse momentum. -/
theorem longitudinalCoupling_floor {z : FourierLink} (hz : ∀ i,‖z i‖=1)
    (hRe : ∀ i,0≤(z i).re) (hK : 0<coarseDelta z) :
    4≤coarseDelta z*∑ l,1/aliasDelta z l := by
  let s := halfS z
  let σ := ∑ i,s i
  have hs := halfS_nonneg z
  have hs' := halfS_le_half hz hRe
  have hd := aliasDelta_pos hz hRe hK
  have hσ : 0<σ := by
    have h := hd 0
    rw [aliasDelta_eq hz,aliasSigma_zero] at h
    dsimp [σ,s]
    linarith
  have hK' : coarseDelta z=16*(σ-∑ i,(s i)^2) := by
    rw [coarseDelta_eq hz]
    dsimp [σ,s]
    simp [baseU,Fin.sum_univ_succ]
    ring
  have htail : (4:ℝ)/(4*(1+σ))≤∑ l∈({1,2,4,8} : Finset Vertex),1/aliasDelta z l := by
    calc
      _=∑ l∈({1,2,4,8} : Finset Vertex),1/(4*(1+σ)) := by norm_num; field_simp
      _≤_ := Finset.sum_le_sum fun l hl => by
        apply one_div_le_one_div_of_le (hd l)
        rw [aliasDelta_eq hz]
        exact mul_le_mul_of_nonneg_left (sigma_single s hs l hl) (by norm_num)
  have hsubset : insert (0:Vertex) ({1,2,4,8} : Finset Vertex)⊆Finset.univ := Finset.subset_univ _
  have hsum : 1/(4*σ)+4/(4*(1+σ))≤∑ l,1/aliasDelta z l := by
    calc
      _≤1/aliasDelta z 0+∑ l∈({1,2,4,8} : Finset Vertex),1/aliasDelta z l := by
        rw [aliasDelta_eq hz 0,aliasSigma_zero]
        exact add_le_add_right htail _
      _=∑ l∈insert (0:Vertex) ({1,2,4,8} : Finset Vertex),1/aliasDelta z l := by
        rw [Finset.sum_insert (by decide : (0:Vertex)∉({1,2,4,8} : Finset Vertex))]
      _≤_ := Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun l _ _=>one_div_nonneg.mpr (hd l).le)
  have hfive := longitudinalFiveFiber_floor s hs hs' hσ
  refine hfive.trans ?_
  have hh := mul_le_mul_of_nonneg_left hsum hK.le
  rw [hK'] at hh ⊢
  change 4*(σ-∑ i,(s i)^2)*(1/σ+4/(1+σ))≤_
  convert hh using 1
  field_simp [(show 1+σ≠0 by linarith),hσ.ne']
  ring

/-- The projected adjoint of the coarse gradient, without normalization
by its norm. The two terms are kept distinct for the exact bounds. -/
def couplingA (z : FourierLink) (l : Vertex) : FourierLink :=
  fourierProject (aliasGradient z l) (fun i=>
    ((4*aliasAv (halfS z) l*aliasC (halfS z) l i:ℝ):ℂ)*aliasGradient z l i)

def couplingB (z : FourierLink) (l : Vertex) : FourierLink :=
  fourierProject (aliasGradient z l) (fun i=>
    ((coarseDelta z*shapley (aliasC (halfS z) l) i:ℝ):ℂ)*aliasGradient z l i)

theorem couplingA_energy {z : FourierLink} (hz : ∀ i,‖z i‖=1)
    (hRe : ∀ i,0≤(z i).re) (hK : 0<coarseDelta z) (l : Vertex) :
    fourierEnergy (couplingA z l)/coarseDelta z ≤
      64/(∑ i,baseU (halfS z) i)^2*
        (∑ p : PlaneAxes,(aliasAv (halfS z) l)^2*aliasS (halfS z) l p.1.1*
          aliasS (halfS z) l p.1.2*(aliasC (halfS z) l p.1.1-aliasC (halfS z) l p.1.2)^2) := by
  let s := halfS z
  let U := ∑ i,baseU s i
  have hs := halfS_nonneg z
  have hs' : ∀ i,s i≤1 := fun i=>(halfS_le_half hz hRe i).trans (by norm_num)
  have hd := aliasDelta_pos hz hRe hK l
  have hU : 0<U := by have h := coarseDelta_eq hz; linarith
  have hden : U/4≤aliasSigma s l := aliasSigma_lower s hs hs' l
  have hσ : 0<aliasSigma s l := by linarith
  unfold couplingA
  rw [fourierProject_diagonal_variance hd]
  change _/aliasDelta z l/coarseDelta z≤_
  rw [aliasDelta_eq hz,coarseDelta_eq hz]
  simp_rw [fineGradient_component_energy hz]
  have hterm (p : PlaneAxes) :
      4*aliasS s l p.1.1*(4*aliasS s l p.1.2)*
        (4*aliasAv s l*aliasC s l p.1.1-4*aliasAv s l*aliasC s l p.1.2)^2 =
        256*((aliasAv s l)^2*aliasS s l p.1.1*aliasS s l p.1.2*
          (aliasC s l p.1.1-aliasC s l p.1.2)^2) := by ring
  change (∑ p : PlaneAxes,4*aliasS s l p.1.1*(4*aliasS s l p.1.2)*
      (4*aliasAv s l*aliasC s l p.1.1-4*aliasAv s l*aliasC s l p.1.2)^2)/
        (4*aliasSigma s l)/(4*U)≤_
  simp_rw [hterm,← Finset.mul_sum]
  let T := ∑ p : PlaneAxes,(aliasAv s l)^2*aliasS s l p.1.1*aliasS s l p.1.2*
      (aliasC s l p.1.1-aliasC s l p.1.2)^2
  have hT : 0≤T := Finset.sum_nonneg fun p _=>mul_nonneg
    (mul_nonneg (mul_nonneg (sq_nonneg _) (aliasS_nonneg s hs hs' l _))
      (aliasS_nonneg s hs hs' l _)) (sq_nonneg _)
  change 256*T/(4*aliasSigma s l)/(4*U)≤64/U^2*T
  apply (div_le_iff₀ (show 0<4*U by positivity)).2
  apply (div_le_iff₀ (show 0<4*aliasSigma s l by positivity)).2
  field_simp
  have hh := mul_le_mul_of_nonneg_right hden (show 0≤1024*U*T by positivity)
  nlinarith


theorem couplingB_energy {z : FourierLink} (hz : ∀ i,‖z i‖=1)
    (hRe : ∀ i,0≤(z i).re) (hK : 0<coarseDelta z) (l : Vertex) :
    fourierEnergy (couplingB z l)/coarseDelta z ≤
       64*(∑ p : PlaneAxes,aliasS (halfS z) l p.1.1*aliasS (halfS z) l p.1.2*
         (aliasC (halfS z) l p.1.1-aliasC (halfS z) l p.1.2)^2*
         (shapleyRest (aliasC (halfS z) l) p)^2) := by
  let s := halfS z
  let U := ∑ i,baseU s i
  have hs := halfS_nonneg z
  have hs' : ∀ i,s i≤1 := fun i=>(halfS_le_half hz hRe i).trans (by norm_num)
  have hd := aliasDelta_pos hz hRe hK l
  have hU : 0<U := by have h := coarseDelta_eq hz; linarith
  have hden : U/4≤aliasSigma s l := aliasSigma_lower s hs hs' l
  have hσ : 0<aliasSigma s l := by linarith
  unfold couplingB
  rw [fourierProject_diagonal_variance hd]
  change _/aliasDelta z l/coarseDelta z≤_
  rw [aliasDelta_eq hz,coarseDelta_eq hz]
  simp_rw [fineGradient_component_energy hz]
  have hterm (p : PlaneAxes) :
      4*aliasS s l p.1.1*(4*aliasS s l p.1.2)*
        (4*U*shapley (aliasC s l) p.1.1-4*U*shapley (aliasC s l) p.1.2)^2 =
      256*U^2*(aliasS s l p.1.1*aliasS s l p.1.2*
        (aliasC s l p.1.1-aliasC s l p.1.2)^2*(shapleyRest (aliasC s l) p)^2) := by
    rw [← mul_sub,shapley_difference]
    ring
  change (∑ p : PlaneAxes,4*aliasS s l p.1.1*(4*aliasS s l p.1.2)*
      (4*U*shapley (aliasC s l) p.1.1-4*U*shapley (aliasC s l) p.1.2)^2)/
        (4*aliasSigma s l)/(4*U)≤_
  simp_rw [hterm,← Finset.mul_sum]
  let T := ∑ p : PlaneAxes,aliasS s l p.1.1*aliasS s l p.1.2*
    (aliasC s l p.1.1-aliasC s l p.1.2)^2*(shapleyRest (aliasC s l) p)^2
  have hT : 0≤T := Finset.sum_nonneg fun p _=>mul_nonneg
    (mul_nonneg (mul_nonneg (aliasS_nonneg s hs hs' l _) (aliasS_nonneg s hs hs' l _))
      (sq_nonneg _)) (sq_nonneg _)
  change 256*U^2*T/(4*aliasSigma s l)/(4*U)≤64*T
  apply (div_le_iff₀ (show 0<4*U by positivity)).2
  apply (div_le_iff₀ (show 0<4*aliasSigma s l by positivity)).2
  have hh := mul_le_mul_of_nonneg_right hden (show 0≤1024*U*T by positivity)
  nlinarith

theorem couplingA_sum_cap {z : FourierLink} (hz : ∀ i,‖z i‖=1)
    (hRe : ∀ i,0≤(z i).re) (hK : 0<coarseDelta z) :
    (∑ l,fourierEnergy (couplingA z l))/coarseDelta z≤3/8 := by
  have hU : 0<∑ i,baseU (halfS z) i := by rw [coarseDelta_eq hz] at hK; linarith
  rw [Finset.sum_div]
  refine (Finset.sum_le_sum fun l _=>couplingA_energy hz hRe hK l).trans ?_
  rw [← Finset.mul_sum]
  exact aliasPartA_cap _ (halfS_nonneg z)
    (fun i=>(halfS_le_half hz hRe i).trans (by norm_num)) hU

theorem couplingB_sum_cap {z : FourierLink} (hz : ∀ i,‖z i‖=1)
    (hRe : ∀ i,0≤(z i).re) (hK : 0<coarseDelta z) :
    (∑ l,fourierEnergy (couplingB z l))/coarseDelta z≤73/72 := by
  rw [Finset.sum_div]
  refine (Finset.sum_le_sum fun l _=>couplingB_energy hz hRe hK l).trans ?_
  rw [← Finset.mul_sum]
  exact aliasPartB_cap _ (halfS_nonneg z) (fun i=>(halfS_le_half hz hRe i).trans (by norm_num))

theorem fourierEnergy_add_weighted (v w : FourierLink) :
    fourierEnergy (v+w)≤(8/3)*fourierEnergy v+(8/5)*fourierEnergy w := by
  unfold fourierEnergy
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp [Complex.normSq_apply]
  nlinarith [sq_nonneg (5*(v i).re-3*(w i).re),
    sq_nonneg (5*(v i).im-3*(w i).im)]

/-- The actual total projected adjoint norm bound at arbitrary unit phases. -/
theorem transverseCoupling_cap {z : FourierLink} (hz : ∀ i,‖z i‖=1)
    (hRe : ∀ i,0≤(z i).re) (hK : 0<coarseDelta z) :
    (∑ l,fourierEnergy (couplingA z l+couplingB z l))/coarseDelta z≤21/8 := by
  have h := Finset.sum_le_sum (fun l (_ : l∈Finset.univ) =>
    fourierEnergy_add_weighted (couplingA z l) (couplingB z l))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h
  have hh := div_le_div_of_nonneg_right h hK.le
  rw [add_div,mul_div_assoc,mul_div_assoc] at hh
  nlinarith [couplingA_sum_cap hz hRe hK,couplingB_sum_cap hz hRe hK]

end TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell
end
