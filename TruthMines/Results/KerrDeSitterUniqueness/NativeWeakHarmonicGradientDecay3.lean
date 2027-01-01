/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeWeakHarmonicScalarDecay3
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import TruthMines.Core.Analysis.EllipticRegularity.DivergenceOperator
import Mathlib.Tactic

/-! # Actual weak harmonic gradient decay on the Euclidean ball

Each actual weak derivative of a harmonic H¹ function is
distributionally harmonic by differentiating the compact test.
The scalar weak harmonic decay therefore applies to all three
components. The actual Euclidean vector means and oscillations
are the sums of the corresponding coordinate squared oscillations.
This is precisely the constant-coefficient gradient input in the
scalar freezing argument. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory MeasureTheory.Measure Metric Function
open scoped Topology ContDiff BigOperators ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.EllipticRegularity.DivergenceEllipticOp
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.Campanato

local notation "E" => Euclidean 3

/-- Open and closed ball restrictions are exactly the same Lebesgue
measure in dimension three; the sphere is null. -/
theorem closedBall_three_restrict_eq_ball (c:E)(R:ℝ):
    (volume:Measure E).restrict (closedBall c R)=volume.restrict (ball c R):=by
  apply Measure.restrict_congr_set
  have hS:∀ᵐ z:E∂volume,z∉sphere c R:=by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using addHaar_sphere (volume:Measure E) c R
  filter_upwards [hS] with z hz
  apply propext
  constructor
  · intro h
    exact mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp h) (fun he=>hz (mem_sphere.mpr he)))
  · exact fun h=>ball_subset_closedBall h

private theorem weakHarmonic_gradient_distribution {c:E}{R:ℝ}
    {u:E→ℝ}{gu:Fin 3→E→ℝ}
    (hsol:(negLaplacianOp 3).IsWeakSolutionWithGradOn (ball c R) (fun _=>0) u gu)
    (i:Fin 3)(φ:E→ℝ)(hφ:IsSmoothTestOn (ball c R) φ):
    (∫z,gu i z*Δ φ z)=0:=by
  let U:=ball c R
  have hu:=hsol.1
  have htest:=hφ.partialDeriv_test i
  have hweak:= (hsol.2 _ htest).2.2
  have hw:(∫z in U,∑j:Fin 3,gu j z*partialDeriv j (partialDeriv i φ) z)=0:=by
    simpa [U,DivergenceEllipticOp.bilinearFormOn,DivergenceEllipticOp.bilinearIntegrand,
      negLaplacianOp] using hweak
  rw [←(euclidean_laplacian_test hφ).integral_restrict_eq (gu i)]
  simp_rw [euclidean_laplacian_eq_sum hφ.1,Finset.mul_sum]
  have hI(j:Fin 3):IntegrableOn (fun z=>gu i z*partialDeriv j (partialDeriv j φ) z) U:=
    (hu.2 i).1.integrable_mul ((hφ.partialDeriv_test j).memLp_partialDeriv_restrict j 2)
  have hJ(j:Fin 3):IntegrableOn (fun z=>gu j z*partialDeriv j (partialDeriv i φ) z) U:=
    (hu.2 j).1.integrable_mul (htest.memLp_partialDeriv_restrict j 2)
  rw [integral_finsetSum _ (fun j _=>hI j)]
  rw [integral_finsetSum _ (fun j _=>hJ j)] at hw
  refine (Finset.sum_congr rfl ?_).trans hw
  intro j _
  have A:=(hu.2 i).2.2.2 (partialDeriv j (partialDeriv j φ)) ((hφ.partialDeriv_test j).partialDeriv_test j)
  have B:=(hu.2 j).2.2.2 (partialDeriv i (partialDeriv j φ)) ((hφ.partialDeriv_test j).partialDeriv_test i)
  have E0:partialDeriv i (partialDeriv j (partialDeriv j φ))=
      partialDeriv j (partialDeriv i (partialDeriv j φ)):=
    funext (partialDeriv_comm_of_smooth (partialDeriv_smooth hφ.1 j) i j)
  rw [E0] at A
  have E1:partialDeriv i (partialDeriv j φ)=partialDeriv j (partialDeriv i φ):=
    funext (partialDeriv_comm_of_smooth hφ.1 i j)
  rw [E1] at A B
  linarith [A,B]

/-- The native vector field made from the genuine weak partial
derivatives, not an arbitrary norm or a coordinate proxy. -/
def weakGradientVector3 (gu:Fin 3→E→ℝ)(z:E):E:=WithLp.toLp 2 (fun i=>gu i z)

theorem weakGradientVector3_memLp {μ:Measure E}{gu:Fin 3→E→ℝ}
    (h:∀i,MemLp (gu i) 2 μ):MemLp (weakGradientVector3 gu) 2 μ:=
  memLp_piLp_iff.mpr h

private theorem vector_ball_mean_component {c:E}{r:ℝ}{gu:Fin 3→E→ℝ}
    (h:∀i,MemLp (gu i) 2 (volume.restrict (closedBall c r)))(i:Fin 3):
    (ballL2Mean (weakGradientVector3 gu) c r) i=ballL2Mean (gu i) c r:=by
  let μ:=volume.restrict (closedBall c r)
  let :IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hG:Integrable (weakGradientVector3 gu) μ:=(weakGradientVector3_memLp h).integrable (by norm_num)
  change (average μ (weakGradientVector3 gu)) i=average μ (gu i)
  rw [average_eq,average_eq]
  have J:=((EuclideanSpace.proj i:E→L[ℝ]ℝ).integral_comp_comm hG).symm
  change (∫z,weakGradientVector3 gu z ∂μ) i=∫z,gu i z ∂μ at J
  change _*((∫z,weakGradientVector3 gu z ∂μ) i)=_*(∫z,gu i z ∂μ)
  rw [J]

theorem vector_ball_oscillation_sum {c:E}{r:ℝ}{gu:Fin 3→E→ℝ}
    (h:∀i,MemLp (gu i) 2 (volume.restrict (closedBall c r))):
    ballL2Oscillation (weakGradientVector3 gu) c r=∑i:Fin 3,ballL2Oscillation (gu i) c r:=by
  let μ:=volume.restrict (closedBall c r)
  let :IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  unfold ballL2Oscillation
  have E0(z:E):‖weakGradientVector3 gu z-ballL2Mean (weakGradientVector3 gu) c r‖^2=
      ∑i:Fin 3,‖gu i z-ballL2Mean (gu i) c r‖^2:=by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    change ‖gu i z-(ballL2Mean (weakGradientVector3 gu) c r) i‖^2=_
    rw [vector_ball_mean_component h]
  simp_rw [E0]
  have hi(i:Fin 3):IntegrableOn (fun z=>‖gu i z-ballL2Mean (gu i) c r‖^2) (closedBall c r):=
    ((h i).sub (memLp_const _)).norm.integrable_sq
  exact integral_finsetSum _ (fun i _=>hi i)

/-- Actual homogeneous frozen replacement gradient has both the
total energy and centered oscillation decay needed for the
subsequent Schauder argument. It takes the native weak equation
and never assumes smoothness of the original representative. -/
theorem weakHarmonic_gradient_ball_decay_three:
    ∃C≥0,∀(c:E){R:ℝ},0<R→∀(u:E→ℝ)(gu:Fin 3→E→ℝ),
      (negLaplacianOp 3).IsWeakSolutionWithGradOn (ball c R) (fun _=>0) u gu→
      MemLp (weakGradientVector3 gu) 2 (volume.restrict (closedBall c R))∧
      ∀ρ:ℝ,0<ρ→ρ≤R→
        (∫z in closedBall c ρ,‖weakGradientVector3 gu z‖^2)≤
          C*(ρ/R)^3*(∫z in closedBall c R,‖weakGradientVector3 gu z‖^2)∧
        ballL2Oscillation (weakGradientVector3 gu) c ρ≤
          C*(ρ/R)^5*ballL2Oscillation (weakGradientVector3 gu) c R:=by
  obtain ⟨C,hC,H⟩:=weakHarmonic_scalar_ball_decay_three
  refine ⟨C,hC,?_⟩
  intro c R hR u gu hsol
  have hgu(i:Fin 3):MemLp (gu i) 2 (volume.restrict (closedBall c R)):=by
    rw [closedBall_three_restrict_eq_ball]
    exact (hsol.1.2 i).1
  refine ⟨weakGradientVector3_memLp hgu,?_⟩
  intro ρ hρ hρR
  have hJ(i:Fin 3):ballEnergy (gu i) c ρ≤C*(ρ/R)^3*ballEnergy (gu i) c R∧
      ballL2Oscillation (gu i) c ρ≤C*(ρ/R)^5*ballL2Oscillation (gu i) c R:=
    H c hR (gu i) (hgu i) (weakHarmonic_gradient_distribution hsol i) ρ hρ hρR
  have hs(i:Fin 3):MemLp (gu i) 2 (volume.restrict (closedBall c ρ)):=
    (hgu i).mono_measure (Measure.restrict_mono (closedBall_subset_closedBall hρR) le_rfl)
  have hE {r:ℝ}(h:∀i,MemLp (gu i) 2 (volume.restrict (closedBall c r))):
      (∫z in closedBall c r,‖weakGradientVector3 gu z‖^2)=∑i:Fin 3,ballEnergy (gu i) c r:=by
    simp_rw [EuclideanSpace.norm_sq_eq]
    have E0(z:E):∑i:Fin 3,‖weakGradientVector3 gu z i‖^2=∑i:Fin 3,(gu i z)^2:=by
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.norm_eq_abs,sq_abs]
      rfl
    simp_rw [E0]
    rw [integral_finsetSum _ (fun i _=>(h i).integrable_sq)]
    rfl
  constructor
  · rw [hE hs,hE hgu,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _=>(hJ i).1
  · rw [vector_ball_oscillation_sum hs,vector_ball_oscillation_sum hgu,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _=>(hJ i).2

end TruthMines.Results.KerrDeSitterUniqueness.Campanato
