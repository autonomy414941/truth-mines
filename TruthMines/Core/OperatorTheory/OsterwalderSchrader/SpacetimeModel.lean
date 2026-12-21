module

public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Normed.Module.Span
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Joint spectral coordinates for a positive time transfer and three spatial translations

The spatial frequencies are points of the compact Brillouin torus, not eigenvectors or a
chosen branch of a logarithm. The endpoint zero of the transfer coordinate is retained.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum

open MeasureTheory
open scoped ENNReal BigOperators

/-- Transfer parameter and three unit-circle momenta. -/
abbrev SpectralBox := unitInterval × (Fin 3 → Circle)

/-- The transfer coordinate as a complex-valued continuous function. -/
def lambda : C(SpectralBox, ℂ) :=
  ⟨fun p => (p.1.val : ℂ), Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)⟩

/-- The character of the spatial lattice indexed by any signed displacement. -/
def character (a : Fin 3 → ℤ) : C(SpectralBox, ℂ) := by
  let z : C(SpectralBox, Circle) := ⟨fun p => ∏ i, (p.2 i)^(a i), by fun_prop⟩
  exact ⟨fun p => (z p : ℂ), continuous_subtype_val.comp z.continuous⟩

/-- Fourier in the three spatial coordinates and Hausdorff powers in integer time. -/
def kernel (n : ℕ) (a : Fin 3 → ℤ) : C(SpectralBox, ℂ) := lambda^n * character a

section MultiplicationOnCompactMetric

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Multiplication on L² by an actual bounded continuous spectral test function. -/
def multiplier (ν : Measure K) [IsFiniteMeasure ν] (g : C(K, ℂ)) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL ν ∞ 2 2 (ContinuousMap.toLp ∞ ν ℂ g)

theorem multiplier_ae (ν : Measure K) [IsFiniteMeasure ν]
    (g : C(K, ℂ)) (f : Lp ℂ 2 ν) :
    multiplier ν g f =ᵐ[ν] (fun p => g p * f p) := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder
    (r := 2) (ContinuousMap.toLp ∞ ν ℂ g) f, ContinuousMap.coeFn_toLp (p := ∞) ν (𝕜 := ℂ) g]
    with p hp hg
  exact hp.trans (congrArg (· * f p) hg)

end MultiplicationOnCompactMetric

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The entire joint cyclic sector of one vector, not the whole physical space by fiat. -/
def cyclic (T : H →L[ℂ] H) (U : (Fin 3 → ℤ) → H ≃ₗᵢ[ℂ] H) (x : H) : Submodule ℂ H :=
  (Submodule.span ℂ (Set.range fun i : ℕ × (Fin 3 → ℤ) => (T^i.1) (U i.2 x))).topologicalClosure

/-- The single unitary intertwines all physical generators on all L² functions. -/
def HasCyclicModel (T : H →L[ℂ] H) (U : (Fin 3 → ℤ) → H ≃ₗᵢ[ℂ] H) (x : H)
    (ν : Measure SpectralBox) [IsFiniteMeasure ν] : Prop :=
  ∃ J : Lp ℂ 2 ν ≃ₗᵢ[ℂ] cyclic T U x,
    (∀ (n : ℕ) (a : Fin 3 → ℤ), (J (ContinuousMap.toLp 2 ν ℂ (kernel n a)) : H) =
      (T^n) (U a x)) ∧
    (∀ f : Lp ℂ 2 ν, (J (multiplier ν lambda f) : H) = T (J f)) ∧
    ∀ (a : Fin 3 → ℤ) (f : Lp ℂ 2 ν), (J (multiplier ν (character a) f) : H) = U a (J f)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum
