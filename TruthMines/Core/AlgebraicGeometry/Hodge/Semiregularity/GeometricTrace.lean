module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.ProjectedConnection

/-!
# Semiregularity with values in the Hodge-truncated de Rham complex

The trace of the (k+1)-st power of the endomorphism ideal lands in
F^(k+1) of the scalar forms. This suffices to descend semiregularity
to the usual geometric target without a factorization theorem for
global sections.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity

open SmoothFormMatrix Forms TensorProduct
open scoped Manifold ContDiff

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The scalar de Rham complex modulo the q-th Hodge filtration. -/
def Forms.truncated (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (q : ℕ) : Pair.QuotientData (degree E M) (d (E := E) (M := M)) where
  N := (filtration E M q).sub
  graded := (filtration E M q).homogeneous
  stable := (filtration E M q).stable
  square x := by
    change smoothExteriorDifferential (smoothExteriorDifferential x) ∈ (filtration E M q).sub
    rw [smoothExteriorDifferential_sq]
    exact Submodule.zero_mem _

namespace ProjectedConnection

variable [Fintype ι] [DecidableEq ι] (c : ProjectedConnection E M ι)

theorem power_mem (k : ℕ) (x : c.summand.End) (hx : x ∈ c.pair.I ^ k * ⊤) (i j : ι) :
    FilteredSum k (x.val i j) := by
  induction k generalizing x i j with
  | zero => exact FilteredSum.all _
  | succ k ih =>
    rw [pow_succ', mul_assoc] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      change FilteredSum (k+1) ((a.val * b.val) i j)
      rw [Matrix.mul_apply, Nat.add_comm k 1]
      refine Finset.sum_induction _ _ (fun _ _ => FilteredSum.add) (FilteredSum.zero _) ?_
      intro r _
      have h : FilteredSum 1 (a.val i r) := ha i r
      exact h.mul (ih b hb r j)
    · intro a b ha hb
      exact ha.add hb

theorem trace_mem (k : ℕ) :
    (c.trace.target k).N ≤ (truncated E M (k+1)).N := by
  rintro _ ⟨x, hx, rfl⟩
  change FilteredSum (k+1) x.val.trace
  exact Finset.sum_induction _ _ (fun _ _ => FilteredSum.add) (FilteredSum.zero _)
    (fun i _ => c.power_mem _ x hx i i)

/-- Geometric semiregularity into H^(2k+2)(A*(X)/F^(k+1)). -/
def sigma (k : ℕ) :
    c.pair.lieQuotient.H 2 →ₗ[ℂ] (truncated E M (k+1)).H (2*(k:ℤ)+2) :=
  c.trace.sigmaTo k _ (c.trace_mem k)

private theorem power_action (k : ℕ) (z : c.summand.End) :
    (c.pair.F ^ k * z).val = ofHomogeneous c.curvature ^ k * z.val := by
  induction k with
  | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
    exact congrArg₂ (· * ·) c.curvature_eq ih

/-- The cocycle representing the k-th component, before dividing by k!. -/
def tracedPower (k : ℕ) (z : c.pair.lieQuotient.cycles 2) :
    (truncated E M (k+1)).cycles (2*(k:ℤ)+2) :=
  c.trace.onCycles k _ (c.trace_mem k) _ (c.pair.powerOnCycles k z)

theorem tracedPower_val (k : ℕ) (z : c.pair.lieQuotient.cycles 2) :
    (c.tracedPower k z).val = (ofHomogeneous c.curvature ^ k * z.val.val).trace :=
  congrArg Matrix.trace (c.power_action k z.val)

theorem sigma_apply (k : ℕ) (z : c.pair.lieQuotient.cycles 2) :
    c.sigma k (c.pair.lieQuotient.toH 2 z) =
      (k.factorial : ℂ)⁻¹ • (truncated E M (k+1)).toH _ (c.tracedPower k z) :=
  c.trace.sigmaTo_apply k _ (c.trace_mem k) z

variable {B C : Type*} [CommRing B] [Algebra ℂ B] [CommRing C] [Algebra ℂ C]

/-- **Geometric annihilation.** All actual fixed-space Maurer–Cartan
obstruction classes of the endomorphism complex map to zero. -/
theorem sigma_obstruction {m J : Ideal B} {x : B ⊗[ℂ] c.summand.End}
    (h : c.pair.Lift m J x) (k : ℕ) :
    (c.sigma k).lTensor (J.restrictScalars ℂ) h.obstructionTensor = 0 :=
  c.trace.sigmaTo_obstruction h k _ (c.trace_mem k)

/-- Under joint injectivity every Maurer–Cartan representative lifts
over every small extension of the coefficient ring. -/
theorem lift_of_semiregular {m : Ideal C} {q : B →ₐ[ℂ] C}
    {y : C ⊗[ℂ] c.summand.End} (hq : Function.Surjective q)
    (h : Small (m.comap q) (RingHom.ker q)) (hy : c.pair.MaurerCartan m y)
    (hinj : Function.Injective (fun z : c.pair.lieQuotient.H 2 => fun k => c.sigma k z)) :
    ∃ x : B ⊗[ℂ] c.summand.End, c.pair.MaurerCartan (m.comap q) x ∧
      q.toLinearMap.rTensor c.summand.End x = y :=
  c.trace.lift_of_semiregular hq h hy (fun k => truncated E M (k+1)) c.trace_mem hinj

end ProjectedConnection
end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity
