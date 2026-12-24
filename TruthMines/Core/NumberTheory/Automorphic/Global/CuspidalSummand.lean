/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalFixedCharacter
public import TruthMines.Core.NumberTheory.Automorphic.Global.HilbertContragredient
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Measure.Regular

/-! # Rank one and the local parameters of genuine cuspidal summands -/
@[expose] public noncomputable section
set_option autoImplicit false
open NumberField Matrix MeasureTheory Set Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.MeasureTheory.InverseCoset
open scoped ENNReal TruthMines.Core.NumberTheory.Automorphic.Spherical
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {K : Type*} [Field K] [NumberField K]

private def rankOneLift (F : normOneAutomorphicQuotient 1 K → ℂ)
    (hF : Continuous F) : cuspidalFunctionSubmodule 1 K :=
  ⟨fun g => F (inverseCoset (rationalNormOneGL 1 K).range (normOneProjection (by decide) g)), by
    constructor
    · exact hF.comp (QuotientGroup.continuous_mk.comp (continuous_inv.comp (continuous_normOneProjection _)))
    · intro γ g
      let u := rationalNormOneGL 1 K γ
      have hu : normOneProjection (by decide) (rationalGL 1 K γ) = u :=
        normOneProjection_normOne (by decide) u
      change F (inverseCoset _ (normOneProjection _ (rationalGL 1 K γ * g))) = _
      rw [map_mul, hu, inverseCoset_subgroup_mul (rationalNormOneGL 1 K).range ⟨u,γ,rfl⟩]
    · intro p hp
      obtain ⟨_, i, j, hij⟩ := hp
      exact ((ne_of_lt hij) (congrArg p (Subsingleton.elim i j))).elim⟩

private theorem descent_rankOneLift (F : normOneAutomorphicQuotient 1 K → ℂ)
    (hF : Continuous F) : descentCusp (rankOneLift F hF) = F := by
  funext q
  change F (inverseCoset (rationalNormOneGL 1 K).range (normOneProjection _ (q.out⁻¹ : normOneGL 1 K).val)) = F q
  rw [normOneProjection_normOne, inverseCoset_out_inv]

/-- In rank one, all of the genuine automorphic quotient Hilbert space is
cuspidal, with no finite volume or spectral decomposition assumed. -/
theorem cuspHilbert_rankOne_eq_top (μ : Measure (normOneGL 1 K))
    [μ.IsHaarMeasure] : cuspHilbert μ = ⊤ := by
  apply top_unique
  intro f _
  change f ∈ closure (LinearMap.range (cuspToL2 μ) : Set (normOneL2 1 μ))
  apply (mem_closure_iff_nhds_basis Metric.nhds_basis_closedEBall).2
  intro ε hε
  let ν := normOneAutomorphicMeasure 1 μ
  have : T2Space (normOneAutomorphicQuotient 1 K) := inferInstance
  have : LocallyCompactSpace (normOneAutomorphicQuotient 1 K) := inferInstance
  have : SecondCountableTopology (normOneAutomorphicQuotient 1 K) := inferInstance
  have : TopologicalSpace.PseudoMetrizableSpace (normOneAutomorphicQuotient 1 K) := inferInstance
  have : (normOneAutomorphicMeasure 1 μ).WeaklyRegular := inferInstance
  obtain ⟨F, hb, hF⟩ := (Lp.memLp f).exists_boundedContinuous_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hε.ne'
  let a : squareIntegrableCusp μ := ⟨rankOneLift F F.continuous, by
    change MemLp (descentCusp _) 2 ν
    rw [descent_rankOneLift]; exact hF⟩
  have ha : cuspToL2 μ a = hF.toLp F := by
    apply Lp.ext
    exact (cuspToL2_ae μ a).trans ((Filter.EventuallyEq.of_eq (descent_rankOneLift F F.continuous)).trans
      hF.coeFn_toLp.symm)
  refine ⟨hF.toLp F, ⟨a,ha⟩,?_⟩
  rwa [Metric.mem_closedEBall', ← Lp.toLp_coeFn f (Lp.memLp f), Lp.edist_toLp_toLp]

/-- Nonvacuity at each prescribed continuous unitary central character in
rank one: lift a compactly supported bump nonzero at the rational identity.
No assumption about the volume of the entire idele class group enters. -/
theorem exists_nonzero_rankOne_fixedCusp (μ : Measure (normOneGL 1 K)) [μ.IsHaarMeasure]
    (χ : Multiplicative ℝ →* Circle) (hχ : Continuous fun t : ℝ => χ (Multiplicative.ofAdd t)) :
    ∃ f : squareCuspWithCharacter χ μ, centralCuspToL2 χ μ f ≠ 0 := by
  let q₀ := inverseCoset (rationalNormOneGL 1 K).range 1
  obtain ⟨b,hb,_,hb0⟩ : ∃ b : C(normOneAutomorphicQuotient 1 K,ℝ),
      HasCompactSupport b ∧ 0 ≤ b ∧ b q₀ ≠ 0 := exists_continuous_nonneg_pos q₀
  let F : normOneAutomorphicQuotient 1 K → ℂ := fun q => b q
  have hF : Continuous F := Complex.continuous_ofReal.comp b.continuous
  have hFs : HasCompactSupport F := hb.comp_left (g := Complex.ofReal) (by simp)
  let a : squareIntegrableCusp μ := ⟨rankOneLift F hF,by
    change MemLp (descentCusp _) 2 _
    rw [descent_rankOneLift]
    exact hF.memLp_of_hasCompactSupport hFs⟩
  have ha : cuspToL2 μ a ≠ 0 := by
    intro he
    have he' : cuspToL2 μ a = cuspToL2 μ 0 := by simpa using he
    have hv := (cuspToL2_eq_iff μ a 0).mp he' (1 : normOneGL 1 K)
    have e : (normOneProjection (K := K) (by decide : 0 < 1) (1 : AdelicGL 1 K)) = 1 := map_one _
    change F (inverseCoset (rationalNormOneGL 1 K).range (normOneProjection _ (1 : AdelicGL 1 K))) = 0 at hv
    rw [e] at hv
    exact hb0 (Complex.ofReal_eq_zero.mp hv)
  have hm : cuspToL2 μ a ∈ LinearMap.range (centralCuspToL2 χ μ) := by
    rw [centralCuspToL2_range_eq (by decide : 0 < 1) χ μ hχ]
    exact ⟨a,rfl⟩
  obtain ⟨f,he⟩ := hm
  exact ⟨f,he.symm ▸ ha⟩

variable {n : ℕ} (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ : Multiplicative ℝ →* Circle)
variable (S : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS : ∀ g x, x ∈ S → cuspHilbertAction μ (Nat.succ_pos n) χ g x ∈ S)

/-- An actual cuspidal closed subrepresentation on Petersson classes, not
a new choice of local components or abstract Satake eigenvalues. -/
abbrev cuspidalSummandAction :=
  closedAction (cuspHilbertAction μ (Nat.succ_pos n) χ) S hS

/-- Native unramified parameters on a Hilbert representation and its actual
continuous dual. Naming the full endpoint avoids re-elaborating ambient
nested closed-subspace instances at every consumer. -/
def HasCofiniteReciprocalParameter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (ρ : AdelicGL (n+1) K →* (E →L[ℂ] E)) : Prop :=
  ∀ᶠ v : FinPlace K in Filter.cofinite, ∃! a : SatakeParameter (n+1),
    Spherical.IsAdelicSatakeParameter ρ v a ∧
    Spherical.IsAdelicSatakeParameter (Spherical.hilbertContragredient ρ) v a.reciprocal

private theorem reciprocal_of_irreducible {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [Nontrivial E] (ρ : AdelicGL (n+1) K →* (E →L[ℂ] E))
    (hc : ∀ x : E, Continuous fun g => ρ g x) (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹)
    (hirr : ∀ x : E, x ≠ 0 →
      (Submodule.span ℂ (Set.range fun g => ρ g x)).topologicalClosure = ⊤) :
    HasCofiniteReciprocalParameter ρ :=
  Spherical.eventually_adelicSatake_with_hilbertContragredient ρ hc hu hirr

private theorem parameter_of_closed_action {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V]
    (R : AdelicGL (n+1) K →* (V →L[ℂ] V)) (T : ClosedSubmodule ℂ V) [Nontrivial T]
    (hT : ∀ g x, x ∈ T → R g x ∈ T)
    (hc : ∀ x : V, Continuous fun g => R g x) (hu : ∀ g, (R g).adjoint = R g⁻¹)
    (hr : ∀ x : T, x ≠ 0 →
      (Submodule.span ℂ (Set.range fun g => closedAction R T hT g x)).topologicalClosure = ⊤) :
    HasCofiniteReciprocalParameter (K := K) (n := n) (E := T) (closedAction R T hT) :=
  reciprocal_of_irreducible (K := K) (n := n) (E := T) (closedAction R T hT)
    (closedAction_continuous R T hT hc) (closedAction_unitary R T hT hu) hr

set_option maxHeartbeats 800000 in
/-- For an irreducible, nonzero closed summand of the genuine cuspidal
Petersson realization, almost every finite place has a unique true
hyperspecial parameter and the continuous contragredient has its reciprocal. -/
theorem cuspidalSummand_unramified_reciprocal [Nontrivial S]
    (hχ : Continuous fun t : ℝ => χ (Multiplicative.ofAdd t))
    (hirr : ∀ x : S, x ≠ 0 →
      (Submodule.span ℂ (Set.range fun g => cuspidalSummandAction μ χ S hS g x)).topologicalClosure = ⊤) :
    HasCofiniteReciprocalParameter (K := K) (n := n) (E := S) (cuspidalSummandAction μ χ S hS) :=
  parameter_of_closed_action (K := K) (n := n) (V := cuspHilbert μ)
    (cuspHilbertAction μ (Nat.succ_pos n) χ) S hS
    (cuspHilbertAction_strongContinuous μ (Nat.succ_pos n) χ hχ)
    (cuspHilbertAction_unitary μ (Nat.succ_pos n) χ) hirr

end TruthMines.Core.NumberTheory.Automorphic.Global
