module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.HamiltonianCalculus

/-!
# The resolvent preserves the zero and vacuum spectral fibers

The genuine positive vector spectral measure identifies the nullspace of f(T) with
the vanishing of the continuous coordinate f almost everywhere. Thus the logarithmic
resolvent has exactly the original kernel, and fixes exactly the original vacuum space.
No discrete spectral basis or compact transfer is used.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.LogHamiltonian

open MeasureTheory CyclicSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem calculus_apply_eq_zero_iff (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1)
    (f : C(unitInterval,ℝ)) (x : H) :
    (realCalculus T hT hn f) x = 0 ↔
        ∀ᵐ t ∂vectorMeasure T hT hn x, f t = 0 := by
  let φ := realCalculus T hT hn
  have hs : IsSelfAdjoint (φ f) := by
    change star (φ f) = φ f
    rw [← map_star]
    rfl
  have hm : (∫ t, (f t)^2 ∂(vectorMeasure T hT hn x)) = ‖φ f x‖^2 := by
    calc
      _ = (inner ℂ x ((φ (f^2)) x)).re := integral_vectorMeasure T hT hn x (f^2)
      _ = (inner ℂ ((φ f) x) ((φ f) x)).re := by
        rw [map_pow, sq]
        exact congrArg Complex.re (hs.isSymmetric x ((φ f) x)).symm
      _ = _ := inner_self_eq_norm_sq (𝕜 := ℂ) _
  let ν := vectorMeasure T hT hn x
  have hint : Integrable (fun t => (f t)^2) ν :=
    (f.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzero := integral_eq_zero_iff_of_nonneg_ae (μ := ν)
    (Filter.Eventually.of_forall (fun t => sq_nonneg (f t))) hint
  constructor
  · intro h
    have hz : (∫ t, (f t)^2 ∂ν) = 0 := by rw [hm]; simp [φ, h]
    filter_upwards [hzero.mp hz] with t ht
    exact sq_eq_zero_iff.mp ht
  · intro h
    have hz : (∫ t, (f t)^2 ∂ν) = 0 := hzero.mpr (by
      filter_upwards [h] with t ht
      simp [ht])
    rw [hm] at hz
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

private theorem coordinate_zero : logarithmicCoordinates 0 = 0 := by
  apply Subtype.ext
  simp [energyResolventVal]

private theorem coordinate_one : logarithmicCoordinates 1 = 1 := by
  apply Subtype.ext
  simp [energyResolventVal]

theorem boundedLogResolvent_ker (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1) :
    (boundedLogResolvent T hT hn).ker = T.ker := by
  ext x
  change (boundedLogResolvent T hT hn) x = 0 ↔ T x = 0
  change (realCalculus T hT hn resolventCoordinate) x = 0 ↔ T x = 0
  conv_rhs => rw [← realCalculus_coordinate T hT hn]
  rw [calculus_apply_eq_zero_iff, calculus_apply_eq_zero_iff]
  apply Filter.eventually_congr
  refine .of_forall fun t => ?_
  change ((logarithmicCoordinates t : unitInterval):ℝ)=0 ↔ (t:ℝ)=0
  have h (u : unitInterval) : (u:ℝ)=0 ↔ u=0 :=
    ⟨fun hx => Subtype.ext (by simpa using hx), fun hx => by simp [hx]⟩
  have he : logarithmicCoordinates t = 0 ↔ t = 0 :=
    ⟨fun hx => logarithmicCoordinates.injective (hx.trans coordinate_zero.symm), fun hx => hx ▸ coordinate_zero⟩
  exact (h _).trans (he.trans (h _).symm)

theorem boundedLogResolvent_fixed (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1) (x : H) :
    (boundedLogResolvent T hT hn) x = x ↔ T x = x := by
  let φ := realCalculus T hT hn
  have hc (f : C(unitInterval,ℝ)) : φ f x = x ↔ φ (f-1) x = 0 := by
    rw [map_sub, map_one]
    exact sub_eq_zero.symm
  change φ resolventCoordinate x = x ↔ T x = x
  have hstep : φ timeCoordinate = T := realCalculus_coordinate T hT hn
  rw [← hstep, hc, hc]
  change (realCalculus T hT hn (resolventCoordinate-1)) x = 0 ↔
    (realCalculus T hT hn (timeCoordinate-1)) x = 0
  rw [calculus_apply_eq_zero_iff, calculus_apply_eq_zero_iff]
  apply Filter.eventually_congr
  refine .of_forall fun t => ?_
  change (((logarithmicCoordinates t : unitInterval):ℝ)-1)=0 ↔ (t:ℝ)-1=0
  rw [sub_eq_zero, sub_eq_zero]
  have h (u : unitInterval) : (u:ℝ)=1 ↔ u=1 :=
    ⟨fun hx => Subtype.ext (by simpa using hx), fun hx => by simp [hx]⟩
  have he : logarithmicCoordinates t = 1 ↔ t = 1 :=
    ⟨fun hx => logarithmicCoordinates.injective (hx.trans coordinate_one.symm), fun hx => hx ▸ coordinate_one⟩
  exact (h _).trans (he.trans (h _).symm)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.LogHamiltonian
