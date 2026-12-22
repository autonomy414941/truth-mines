module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation.Positive

/-!
# Recovering the input Hilbert space by OS quantization

Evaluation at zero identifies the radical quotient isometrically.
The time-zero vectors already map onto the completed physical space.
Under this unitary the OS semigroup is the given Hermitian semigroup.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation

open scoped NNReal Topology

open HermitianFlow

namespace Ambient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : ℝ≥0 → H →L[ℂ] H} [Fact (kernel C).PosSemidef]

variable (h : HermitianFlow C)

theorem inner_q (v w : (space h).positive) :
    inner ℂ ((space h).q v) ((space h).q w) = inner ℂ (v.val 0) (w.val 0) := by
  rw [ReflectionPositiveSpace.q, FormDomain.inner_quantize]
  exact reflected h v.property w.property

def insertZero : H →ₗ[ℂ] (space h).positive :=
  (slice h).toLinearMap.codRestrict _ (slice_future h)

theorem insertZero_value (x : H) : (insertZero h x).val 0 = x := slice_value h x

/-- The zero-time copy in the completed physical Hilbert space. -/
def embed : H →ₗᵢ[ℂ] (space h).PhysicalHilbert where
  toLinearMap := (space h).q.comp (insertZero h)
  norm_map' x := by
    change ‖(space h).q (insertZero h x)‖ = ‖x‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) x,
      inner_q, insertZero_value]

theorem q_eq (v : (space h).positive) :
    (space h).q v = embed h (v.val 0) := by
  change (space h).q v = (space h).q (insertZero h (v.val 0))
  refine ext_inner_right ℂ fun y => ?_
  refine (FormDomain.denseRange_quantize (space h).form).induction_on y
    (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id)) ?_
  intro w
  change inner ℂ ((space h).q v) ((space h).q w) =
    inner ℂ ((space h).q (insertZero h (v.val 0))) ((space h).q w)
  rw [inner_q, inner_q, insertZero_value]

/-- The physical unitary induced by the canonical slice. -/
def identify : H ≃ₗᵢ[ℂ] (space h).PhysicalHilbert :=
  LinearIsometryEquiv.ofSurjective (embed h) (by
    have hs : Set.range (space h).q ⊆ Set.range (embed h) := by
      rintro _ ⟨v, rfl⟩
      exact ⟨v.val 0, (q_eq h v).symm⟩
    have hd : Dense (Set.range (space h).q) := FormDomain.denseRange_quantize _
    rw [← Set.range_eq_univ, ← (embed h).isometry.isClosedEmbedding.isClosed_range.closure_eq]
    exact (hd.mono hs).closure_eq)

/-- All times intertwine, on the full Hilbert space. -/
theorem transfer (t : ℝ≥0) (x : H) :
    (flow h).timeTransfer t (identify h x) = identify h (C t x) := by
  change ((flow h).forward t).transfer ((space h).q (insertZero h x)) = embed h (C t x)
  rw [ReflectionPositiveSpace.ForwardUnitary.transfer_q, q_eq]
  change embed h ((translate C t (slice h x)) 0) = _
  rw [translate_value, zero_sub, past h (slice_future h x), slice_value]

theorem cyclic :
    (Submodule.span ℂ {v : Ambient C | ∃ (t : ℝ) (x : H),
      (flow h).action t (slice h x) = v}).topologicalClosure = ⊤ := by
  have he (t : ℝ) (x : H) : (flow h).action t (slice h x) = atTime C t x := by
    change translate C t (atTime C 0 x) = _
    rw [translate_atTime, add_zero]
  simp_rw [he]
  have hs : {v : Ambient C | ∃ (t : ℝ) (x : H), atTime C t x = v} =
      Set.range (fun p : ℝ × H => atTime C p.1 p.2) := by
    ext v
    exact ⟨fun ⟨t,x,h⟩ => ⟨(t,x),h⟩, fun ⟨p,h⟩ => ⟨p.1,p.2,h⟩⟩
  rw [hs]
  exact total C

def realization : Realization C (Ambient C) where
  space := space h
  flow := flow h
  futureClosed := Submodule.isClosed_topologicalClosure _
  slice := slice h
  atZero := timeZero h
  cyclic := cyclic h
  physical := identify h
  quotient _ _ := rfl
  intertwines := transfer h

end Ambient

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation
