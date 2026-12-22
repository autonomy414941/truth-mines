module

public import Mathlib.Analysis.RCLike.ContinuousMap
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneCalculus
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickSemigroup
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.HamiltonianCalculus

/-! # Identifying continuous functional calculus with the analytically reconstructed transfer

The scalar L² spectral representation of an arbitrary vector is already defined on the
entire closed cyclic subspace. Density of coordinate powers identifies its value on every
continuous spectral test with the original continuous functional calculus. -/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick

open MeasureTheory CyclicSpectrum ComplexTime StoneEvolution LogHamiltonian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem ext_from_powers {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {L M : C(unitInterval, ℂ) →L[ℂ] E} (h : ∀ n : ℕ, L (complexTime^n) = M (complexTime^n))
    (f : C(unitInterval, ℂ)) : L f = M f := by
  refine continuous_timePowers_dense.induction_on f (p := fun g => L g = M g)
    (isClosed_eq L.continuous M.continuous) ?_
  intro p
  change L.toLinearMap _ = M.toLinearMap _
  rw [Finsupp.apply_linearCombination, Finsupp.apply_linearCombination]
  exact congrArg (fun v : ℕ → E => Finsupp.linearCombination ℂ v p) (funext h)

/-- On every continuous spectral test the pre-existing cyclic spectral isometry equals
the global continuous functional calculus acting on its original vector. -/
theorem cyclic_calculus (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1) (x : H)
    (ν : Measure unitInterval) [IsFiniteMeasure ν] (J : Lp ℂ 2 ν ≃ₗᵢ[ℂ] timeCyclicSubspace T x)
    (hj : ∀ n : ℕ, (J (ContinuousMap.toLp 2 ν ℂ (complexTime^n)) : H) = (T^n) x)
    (f : C(unitInterval, ℂ)) :
    (J (ContinuousMap.toLp 2 ν ℂ f) : H) = calculus T hT hn f x := by
  let L := (timeCyclicSubspace T x).subtypeL.comp
    (J.toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousMap.toLp 2 ν ℂ))
  let φ : C(unitInterval,ℂ) →L[ℂ] (H →L[ℂ] H) :=
    ⟨(calculus T hT hn).toAlgHom.toLinearMap, continuous_calculus T hT hn⟩
  let M := (ContinuousLinearMap.apply ℂ H x).comp φ
  change L f = M f
  apply ext_from_powers
  intro n
  change (J (ContinuousMap.toLp 2 ν ℂ (complexTime^n)) : H) = calculus T hT hn (complexTime^n) x
  rw [hj, map_pow, calculus_coord]

/-- A bounded intertwiner of positive contractions intertwines their continuous
complex calculi, including the isometric embedding of their support spaces. -/
theorem intertwines_calculus {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1)
    (S : K →L[ℂ] K) (hS : S.IsPositive) (hm : ‖S‖ ≤ 1) (V : H →L[ℂ] K)
    (inter : ∀ x, V (T x) = S (V x)) (f : C(unitInterval,ℂ)) (x : H) :
    V (calculus T hT hn f x) = calculus S hS hm f (V x) := by
  let φ : C(unitInterval,ℂ) →L[ℂ] (H →L[ℂ] H) :=
    ⟨(calculus T hT hn).toAlgHom.toLinearMap, continuous_calculus T hT hn⟩
  let ψ : C(unitInterval,ℂ) →L[ℂ] (K →L[ℂ] K) :=
    ⟨(calculus S hS hm).toAlgHom.toLinearMap, continuous_calculus S hS hm⟩
  let L := V.comp ((ContinuousLinearMap.apply ℂ H x).comp φ)
  let M := (ContinuousLinearMap.apply ℂ K (V x)).comp ψ
  change L f = M f
  apply ext_from_powers
  intro n
  change V (calculus T hT hn (complexTime^n) x) = calculus S hS hm (complexTime^n) (V x)
  simp only [map_pow, calculus_coord]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' T, pow_succ' S]
    change V (T ((T^n) x)) = S ((S^n) (V x))
    rw [inter, ih]


/-- Complex and real interval calculus agree on the real-valued spectral tests. -/
theorem calculus_real (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1)
    (f : C(unitInterval, ℝ)) :
    calculus T hT hn (f.realToRCLike ℂ) = realCalculus T hT hn f := by
  let φ := calculus T hT hn
  let φr : C(unitInterval,ℂ) →⋆ₐ[ℝ] (H →L[ℂ] H) :=
    φ.restrictScalars ℝ
  let ψ := φr.comp (ContinuousMap.realToRCLikeStarAlgHom unitInterval ℂ)
  have e : ψ = realCalculus T hT hn := by
    apply ContinuousMap.UniqueHom.eq_of_continuous_of_map_id (Set.Icc (0:ℝ) 1)
    · exact (continuous_calculus T hT hn).comp (ContinuousMap.continuous_realToRCLike unitInterval ℂ)
    · exact cfcHomSuperset_continuous _ _
    · change calculus T hT hn complexTime = realCalculus T hT hn timeCoordinate
      rw [calculus_coord,realCalculus_coordinate]
  exact DFunLike.congr_fun e f

/-- Reparametrization of the full complex-valued calculus under the genuine
logarithmic-resolvent homeomorphism (including the possible atom at zero). -/
theorem calculus_log_resolvent (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1)
    (f : C(unitInterval,ℂ)) :
    calculus (boundedLogResolvent T hT hn) (boundedLogResolvent_positive T hT hn)
      (norm_boundedLogResolvent T hT hn) f =
    calculus T hT hn (f.comp (⟨logarithmicCoordinates, logarithmicCoordinates.continuous⟩ : C(unitInterval,unitInterval))) := by
  let R := boundedLogResolvent T hT hn
  let hR := boundedLogResolvent_positive T hT hn
  let hr := norm_boundedLogResolvent T hT hn
  let φ := calculus R hR hr
  let pre := (⟨logarithmicCoordinates, logarithmicCoordinates.continuous⟩ : C(unitInterval,unitInterval)).compStarAlgHom' ℂ ℂ
  let ψ := (calculus T hT hn).comp pre
  let L : C(unitInterval,ℂ) →L[ℂ] (H →L[ℂ] H) := ⟨φ.toAlgHom.toLinearMap, continuous_calculus R hR hr⟩
  let M : C(unitInterval,ℂ) →L[ℂ] (H →L[ℂ] H) := ⟨ψ.toAlgHom.toLinearMap,
    (continuous_calculus T hT hn).comp (ContinuousMap.continuous_precomp _)⟩
  change L f = M f
  apply ext_from_powers
  intro n
  change φ (complexTime^n) = ψ (complexTime^n)
  simp only [map_pow]
  have h : φ complexTime = ψ complexTime := by
    change calculus R hR hr complexTime = calculus T hT hn (resolventCoordinate.realToRCLike ℂ)
    rw [calculus_coord,calculus_real]
    rfl
  rw [h]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
