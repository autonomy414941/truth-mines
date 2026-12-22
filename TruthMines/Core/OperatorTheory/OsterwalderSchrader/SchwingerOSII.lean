
module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerScaleLimit
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped SchwartzMap Topology

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

abbrev ScalarFamily := Family (PUnit : Type)
abbrev SpatialGap := EuclideanSpace ℝ (Fin 3)

/-- OS II restricts the original Euclidean distributions to tests whose
entire jet vanishes at every coincident pair of complete spacetime slots. -/
def CollisionFlat {n : ℕ} (f : Test n) : Prop :=
  ∀ x : Fin n → Euclidean4, (∃ i j : Fin n, i ≠ j ∧ x i = x j) →
    f x = 0 ∧ ∀ r : ℕ, iteratedFDeriv ℝ r (f : (Fin n → Euclidean4) → ℂ) x = 0

/-- The standard corrected scalar OS assumptions on the collision-flat
subspace, represented by a full Schwartz family. No result is asserted
on particular contact terms and no analytic continuation is an axiom. -/
structure CorrectedScalarOSAxioms (F : ScalarFamily) : Prop where
  normalized : ∀ (w : Fin 0 → PUnit) (f : Test 0), F 0 w f = f 0
  linear_growth : ∃ (s : ℕ) (A b : ℝ), 0 < s ∧ 0 < A ∧ 0 ≤ b ∧
    ∀ n (w : Fin n → PUnit) (f : Test n), CollisionFlat f →
      ‖F n w f‖ ≤ A * (n.factorial : ℝ)^b * osGrowthNorm (n*s) f
  translations : ∀ n (w : Fin n → PUnit) (f : Test n), CollisionFlat f →
    ∀ a : Euclidean4, F n w f = F n w (translationTest n a f)
  rotations : ∀ n (w : Fin n → PUnit) (f : Test n), CollisionFlat f →
    ∀ R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4,
      LinearMap.det R.toLinearEquiv.toLinearMap = 1 → F n w f = F n w (rotateTest n R f)
  reflected : ReflectionPositiveSchwinger F
  permutations : ∀ n (w : Fin n → PUnit) (f : Test n), CollisionFlat f →
    ∀ p : Equiv.Perm (Fin n), F n w f = F n (w ∘ p) (permutationTest n p f)
  clustering : ∀ (x y : PositiveWord PUnit) (a : Euclidean4), a 0 = 0 → a ≠ 0 →
    Tendsto (fun r : ℝ => reflectedSpatialClusterMoment F x y (r • a)) atTop (𝓝 0)

/-- The already implemented common continuum OS input can be passed to the
classical version without an additional full-test growth obligation. -/
theorem ScalarOsterwalderSchrader.correctedAxioms {F : ScalarFamily}
    (h : ScalarOsterwalderSchrader F) : CorrectedScalarOSAxioms F := by
  refine ⟨h.normalized, ?_,fun n w f _ => h.translations n w f,
    fun n w f _ => h.rotations n w f,h.reflected,fun n w f _ => h.permutations n w f,h.clustering⟩
  obtain ⟨s,A,b,hs,hA,hb,hbound⟩ := h.linear_growth
  exact ⟨s,A,b,hs,hA,hb,fun n w f _ => hbound n w f⟩

def ChronologicalFlat {n : ℕ} (f : Test n) : Prop :=
  ∀ x : Fin n → Euclidean4, ¬ StrictMono (fun i => x i 0) →
    f x = 0 ∧ ∀ r : ℕ, iteratedFDeriv ℝ r (f : (Fin n → Euclidean4) → ℂ) x = 0

def timeGaps {k : ℕ} (x : Fin (k+1) → Euclidean4) : Fin k → ℂ :=
  fun i => ((x i.succ 0-x i.castSucc 0:ℝ):ℂ)

def spaceGaps {k : ℕ} (x : Fin (k+1) → Euclidean4) : Fin k → SpatialGap :=
  fun i => WithLp.toLp 2 fun j : Fin 3 => x i.succ j.succ-x i.castSucc j.succ

def positiveProductTube (k : ℕ) : Set (Fin k → ℂ) :=
  {z | ∀ j, 0 < (z j).re}

/-- Output of OS II Theorems 4.1 and 4.3, before taking Minkowski boundary
values. The value must represent the original full nonseparated ordered
Schwinger distribution, and its exponent is linear in the number of gaps. -/
structure TemperedSchwingerTimeTube (F : ScalarFamily) where
  eval : (k : ℕ) → (Fin k → ℂ) → (Fin k → SpatialGap) → ℂ
  time_hol : ∀ k x, DifferentiableOn ℂ (fun z => eval k z x) (positiveProductTube k)
  joint_cont : ∀ k, ContinuousOn (fun p : (Fin k → ℂ) × (Fin k → SpatialGap) =>
    eval k p.1 p.2) (positiveProductTube k ×ˢ (univ : Set (Fin k → SpatialGap)))
  original_distribution : ∀ k (f : Test (k+1)), ChronologicalFlat f →
    Integrable (fun x : Fin (k+1) → Euclidean4 => eval k (timeGaps x) (spaceGaps x)*f x) ∧
    F (k+1) (fun _ => PUnit.unit) f =
      ∫ x : Fin (k+1) → Euclidean4, eval k (timeGaps x) (spaceGaps x) * f x
  linear_tube_growth : ∃ (M : ℕ) (A B : ℝ), 0 < M ∧ 0 < A ∧ 0 < B ∧
    ∀ k z, z ∈ positiveProductTube k → ∀ x,
      ‖eval k z x‖ ≤ A * Real.exp (B*(k:ℝ)^2) *
        (((1+‖x‖) * (1+∑ j, ‖z j‖) * (1+∑ j, (z j).re⁻¹))^(M*k))

/-- Precise unproved target for the integrated first analytic stage of
classical OS-to-Wightman reconstruction. -/
def corrected_OSII_tempered_time_tube_statement : Prop :=
  ∀ (F : ScalarFamily), CorrectedScalarOSAxioms F → Nonempty (TemperedSchwingerTimeTube F)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
