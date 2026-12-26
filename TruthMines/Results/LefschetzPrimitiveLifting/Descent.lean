module

public import TruthMines.Results.LefschetzPrimitiveLifting.Grading
public import TruthMines.Results.LefschetzPrimitiveLifting.Operators
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Rational descent for arbitrary trace tests

A rational-linear retraction of the coefficient field suffices. Project
each coefficient in a finite expression, keeping every equation which
already had a rational right hand side.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.LefschetzPrimitiveLifting
noncomputable section

open LinearMap Module

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [Module ℚ V] [IsScalarTower ℚ K V]

/-- Simultaneously realize any number of rational equations by one
rational vector, without assuming that the rational space injects after
extension of scalars. -/
theorem rational_descent (R : Submodule ℚ V) {x : V}
    (hx : x ∈ Submodule.span K (R : Set V)) :
    ∃ y ∈ R, ∀ g : V →ₗ[K] K, (∀ b ∈ R, ∃ q : ℚ, g b = (q : K)) →
      (∃ q : ℚ, g x = (q : K)) → g y = g x := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := K))
  have hlq (q : ℚ) : l (q : K) = q := by
    have h := map_smul l q (1 : K)
    rw [Rat.smul_def, mul_one, hl, smul_eq_mul, mul_one] at h
    exact h
  have aux {w : V} (hw : w ∈ Submodule.span K (R : Set V)) :
      ∀ c : K, ∃ y ∈ R, ∀ g : V →ₗ[K] K, (∀ b ∈ R, ∃ q : ℚ, g b = (q : K)) →
        g y = (l (c * g w) : K) := by
    induction hw using Submodule.span_induction with
    | mem a ha =>
      intro c
      refine ⟨l c • a, R.smul_mem _ ha, ?_⟩
      intro g hg
      obtain ⟨q, hq⟩ := hg a ha
      rw [← Rat.cast_smul_eq_qsmul K, map_smul, hq, smul_eq_mul, mul_comm c,
        ← Rat.smul_def q c, map_smul, smul_eq_mul, Rat.cast_mul, mul_comm]
    | zero => exact fun _ => ⟨0, R.zero_mem, by simp⟩
    | add a b _ _ ha hb =>
      intro c
      obtain ⟨u, hu, he⟩ := ha c
      obtain ⟨v, hv, hf⟩ := hb c
      refine ⟨u+v, R.add_mem hu hv, ?_⟩
      intro g hg
      rw [map_add, he g hg, hf g hg, map_add g, mul_add, map_add l, Rat.cast_add]
    | smul a b _ hb =>
      intro c
      obtain ⟨y, hy, he⟩ := hb (c*a)
      refine ⟨y, hy, ?_⟩
      intro g hg
      rw [he g hg, map_smul, smul_eq_mul, mul_assoc]
  obtain ⟨y, hy, he⟩ := aux hx 1
  refine ⟨y, hy, ?_⟩
  rintro g hg ⟨q, hq⟩
  rw [he g hg, one_mul, hq, hlq]

variable [FiniteDimensional K V] {R : Subalgebra ℚ (End K V)}
  {A : Subalgebra K (End K V)} {h e z : End K V}

omit [FiniteDimensional K V] in
theorem rationalSystem.le (hs : rationalSystem R A h e) {x : End K V} (hx : x ∈ R) :
    x ∈ A := by
  change x ∈ A.toSubmodule
  rw [← hs.1]
  exact Submodule.subset_span hx

omit [FiniteDimensional K V] in
theorem rationalSystem.null (hs : rationalSystem R A h e)
    (ht : ∀ b ∈ R, trace K V (z*b) = 0) : z ∈ traceAnnihilator A := by
  intro b hb
  change b ∈ A.toSubmodule at hb
  rw [← hs.1] at hb
  induction hb using Submodule.span_induction with
  | mem a ha => exact ht a ha
  | zero => rw [mul_zero, map_zero]
  | add a b _ _ ha hb => rw [mul_add, map_add, ha, hb, zero_add]
  | smul c a _ ha => rw [mul_smul_comm, map_smul, ha, smul_zero]

omit [FiniteDimensional K V] in
theorem descended_tests (hs : rationalSystem R A h e) (hz : z ∈ A) {c : K}
    (hc : h*z - z*h = c • z) :
    ∃ y ∈ R, h*y - y*h = c • y ∧ ∀ a ∈ R,
      (∃ q : ℚ, trace K V (z*a) = (q : K)) → trace K V (y*a) = trace K V (z*a) := by
  obtain ⟨F, hF, hFc, hFi⟩ := grading_cut hs.2.2.2.2 c
  change z ∈ A.toSubmodule at hz
  rw [← hs.1] at hz
  obtain ⟨y, hy, ht⟩ := rational_descent R.toSubmodule hz
  refine ⟨F y, hF y hy, hFc _, ?_⟩
  intro a ha hq
  let g := trace K V ∘ₗ mulRight K a ∘ₗ F
  have he : g z = trace K V (z*a) := congrArg (fun x => trace K V (x*a)) (hFi z hc)
  have hrat : ∀ b ∈ R.toSubmodule, ∃ q : ℚ, g b = (q : K) := fun b hb =>
    hs.2.1 _ (R.mul_mem (hF b hb) ha)
  exact (ht g hrat (he.symm ▸ hq)).trans he

end
end TruthMines.Results.LefschetzPrimitiveLifting
