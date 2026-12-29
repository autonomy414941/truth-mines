module

public import TruthMines.Results.VacuumCumulativeContinuation.Adapted
import Mathlib.Tactic.FinCases

/-! # Metric compatibility without a bound on the spatial connection -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar

variable {g : Sym2Field4} {U : Set V} {p : V}

def two (B : Axes) : GenTensorVal4 2 := fun K => B (K 0) (K 1)

theorem view_two (B E : Axes) (i j : Idx) :
    view E (two B) ![i,j] = dotProduct (E i) (Matrix.mulVec B (E j)) := by
  change ∑ μ, E i μ * (∑ ν, E j ν * B μ ν) =
    ∑ μ, E i μ * (∑ ν, B μ ν * E j ν)
  simp_rw [fun ν μ => mul_comm (E j ν) (B μ ν)]

theorem slots_two (C : Axes) (A : GenTensorVal4 2) (i j : Idx) :
    slots C A ![i,j] = (∑ k, C i k * A ![k,j]) + ∑ k, C j k * A ![i,k] := by
  have h₀ (k : Idx) : Function.update ![i,j] 0 k = ![k,j] := by
    funext a; fin_cases a <;> simp
  have h₁ (k : Idx) : Function.update ![i,j] 1 k = ![i,k] := by
    funext a; fin_cases a <;> simp
  simp [slots,Fin.sum_univ_two,h₀,h₁]

theorem Region.dmetric (h : Region g U) (hp : p ∈ U) (μ : Idx) :
    row (covDerivGen4 g (fun q => two (g q)) p) μ = (fun _ => 0) := by
  rw [cov_as_slots]
  funext I
  have hI : I = ![I 0,I 1] := by funext k; fin_cases k <;> rfl
  conv_lhs => rw [hI]
  rw [slots_two]
  change pderivE4 μ (fun q => g q (I 0) (I 1)) p -
      ((∑ k, christoffel4 g p k μ (I 0) * g p k (I 1)) +
       ∑ k, christoffel4 g p k μ (I 1) * g p (I 0) k) = 0
  have hs (i j : Idx) : g p i j = g p j i := congrFun
    (congrFun (h.vacuum.lorentzian.symm p hp).eq j) i
  rw [pderivE4_g4_eq_christoffel4 h.domain h.vacuum.lorentzian hp,sub_eq_zero]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by rw [hs _ k,mul_comm]
  · exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem Region.omega_skew (h : Region g U) (hp : p ∈ U) (μ i j : Idx) :
    sign j * omega g p μ i j + sign i * omega g p μ j i = 0 := by
  let A : GenTensorField4 2 := fun q => two (g q)
  have hA (q : V) (hq : q ∈ U) (i j : Idx) :
      components g A q ![i,j] = (if i = j then sign i else 0) := by
    unfold components A
    rw [view_two,h.ortho q hq]
    exact Matrix.diagonal_apply _ _ _
  have ev : (fun q => components g A q ![i,j]) =ᶠ[𝓝 p] (fun _ => if i = j then sign i else 0) :=
    (h.domain.eventually_mem hp).mono fun q hq => hA q hq i j
  have eq := h.coord_rate hp A (fun K => h.diff hp (h.smooth (K 0) (K 1))) μ ![i,j]
  have ez : pderivE4 μ (fun q => components g A q ![i,j]) p = 0 := by
    unfold pderivE4
    rw [ev.fderiv_eq,fderiv_const_apply]
    rfl
  have eo : view (adapted g p) (row (covDerivGen4 g A p) μ) ![i,j] = 0 := by
    rw [show row (covDerivGen4 g A p) μ = _ from h.dmetric hp μ]
    exact genFrameTransform4_zero _ _
  rw [ez,eo,zero_add,slots_two] at eq
  simp only [hA p hp,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.sum_ite_eq,
    Finset.mem_univ,ite_true] at eq
  rw [mul_comm,mul_comm (sign i)]
  exact eq.symm

theorem Region.generate (h : Region g U) (hp : p ∈ U) (a : Idx) :
    gamma g p a = generator (block (gamma g p a)) (boost (gamma g p a)) := by
  apply skew_frame
  intro i j
  unfold gamma
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun μ _ => ?_
  rw [mul_left_comm,mul_left_comm (sign i),← mul_add,h.omega_skew hp,mul_zero]

end TruthMines.Results.VacuumCumulativeContinuation
