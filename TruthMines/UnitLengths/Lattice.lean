module

public import TruthMines.UnitLengths.Infinite
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-!
# The isometry conjecture for log-unit lattices in prime degree

Use all the coordinates in the Euclidean metric. Deleting a
coordinate, as in one formulation of Dirichlet's theorem, would
change the metric. An isometry need not preserve the origin.
-/

@[expose] public noncomputable section

namespace TruthMines.UnitLengths
open NumberField

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]

/-- Full vector of logarithms, with one coordinate per embedding. -/
def logVector (u : (𝓞 F)ˣ) : EuclideanSpace ℝ (F →+* ℂ) :=
  WithLp.toLp 2 fun σ => Real.log ‖σ (unitVal u)‖

/-- The log-unit lattice with its induced Euclidean distance. -/
def logLattice (F : Type) [Field F] [NumberField F] : Set (EuclideanSpace ℝ (F →+* ℂ)) :=
  Set.range (logVector (F := F))

lemma log_distance (u v : (𝓞 F)ˣ) :
    dist (logVector u) (logVector v) ^ 2 = lengthSq (u/v) := by
  have he : unitVal (u/v) = unitVal u / unitVal v := by
    apply (eq_div_iff (unitVal_ne v)).mpr
    change unitVal (u/v*v) = _
    rw [div_mul_cancel]
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, lengthSq]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change (Real.log ‖σ (unitVal u)‖ - Real.log ‖σ (unitVal v)‖)^2 = _
  rw [he,map_div₀,norm_div,Real.log_div
    (norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr (unitVal_ne u)))
    (norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr (unitVal_ne v)))]

lemma nonzero_length [IsTotallyReal F] (hp : (Module.finrank ℚ F).Prime) :
    ∃ u : (𝓞 F)ˣ, lengthSq u ≠ 0 := by
  have hr : 0 < NumberField.Units.rank F := by
    rw [NumberField.Units.rank,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.nrComplexPlaces_eq_zero,← IsTotallyReal.finrank]
    have := hp.one_lt
    omega
  let i : Fin (NumberField.Units.rank F) := ⟨0,hr⟩
  let u := NumberField.Units.fundSystem F i
  refine ⟨u,fun h => ?_⟩
  have hz (σ : F →+* ℂ) : Real.log ‖σ (unitVal u)‖ = 0 :=
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
      h σ (Finset.mem_univ _))
  have he : NumberField.Units.logEmbedding F (Additive.ofMul u) = 0 := by
    funext w
    have hw := hz w.val.embedding
    rw [InfinitePlace.norm_embedding_eq] at hw
    change InfinitePlace.mult w.val * Real.log (w.val (unitVal u)) = 0
    rw [hw,mul_zero]
  apply (NumberField.Units.basisUnitLattice F).ne_zero i
  exact Subtype.ext ((NumberField.Units.logEmbedding_fundSystem F i).symm.trans he)

/-- Cruz's isometry conjecture in prime degree. Even an isometric
embedding suffices. The target need not be totally real. -/
theorem isometry [IsTotallyReal F] (hp : (Module.finrank ℚ F).Prime)
    (hq : (Module.finrank ℚ L).Prime) {e : logLattice F → logLattice L} (he : Isometry e) :
    Nonempty (F ≃ₐ[ℚ] L) := by
  obtain ⟨u,hu⟩ := nonzero_length hp
  let x : logLattice F := ⟨logVector u,u,rfl⟩
  let y : logLattice F := ⟨logVector 1,1,rfl⟩
  obtain ⟨v,hv⟩ := (e x).property
  obtain ⟨w,hw⟩ := (e y).property
  refine single_length hp hq u (v/w) hu ?_
  have hd := congrArg (fun r : ℝ => r^2) (he.dist_eq x y)
  rw [Subtype.dist_eq,Subtype.dist_eq,← hv,← hw,log_distance] at hd
  change _ = dist (logVector u) (logVector 1)^2 at hd
  rwa [log_distance,div_one,eq_comm] at hd

end TruthMines.UnitLengths
