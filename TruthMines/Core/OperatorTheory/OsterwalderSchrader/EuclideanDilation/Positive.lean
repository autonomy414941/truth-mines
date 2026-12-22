module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation.Continuity
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation.Future

/-!
# Reflection positivity and the time-zero slice in the minimal dilation

The future is the closed span of the kernel vectors for nonnegative
times. Its fixed vectors under reflection are precisely the kernel
vectors at zero, including when there is a stationary sector.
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

/-- The Euclidean triple on the vector-valued reproducing kernel space. -/
def space (h : HermitianFlow C) : ReflectionPositiveSpace (Ambient C) where
  reflection := reverse C
  involutive f := by
    apply RKHS.ext
    intro s
    rw [reverse_value, reverse_value, neg_neg]
  positive := future C
  nonnegative v := by
    rw [reflected h v.property v.property]
    exact inner_self_nonneg (𝕜 := ℂ) (x := (v : Ambient C) 0)

/-- Real translations in the Euclidean time coordinate. -/
def flow (h : HermitianFlow C) : (space h).ReflectionPositiveFlow where
  action := translate C
  zero_apply f := by
    apply RKHS.ext
    intro s
    rw [translate_value, sub_zero]
  add_apply a b f := by
    apply RKHS.ext
    intro s
    rw [translate_value, translate_value, translate_value, sub_add_eq_sub_sub]
  timeReverse a f := by
    change reverse C (translate C a f) = translate C (-a) (reverse C f)
    apply RKHS.ext
    intro s
    rw [reverse_value, translate_value, translate_value, reverse_value,
      show -s - a = -(s - -a) by abel]
  preserves a ha _ hf := translate_future a ha hf
  continuous_orbit := continuous_translate h

/-- The isometric embedding at time zero. -/
def slice (h : HermitianFlow C) : H →ₗᵢ[ℂ] Ambient C where
  toLinearMap := (atTime C 0).toLinearMap
  norm_map' x := by
    change ‖atTime C 0 x‖ = ‖x‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) x,
      gram, nndist_self, h.zero]

theorem slice_future (x : H) : slice h x ∈ (space h).positive :=
  atTime_future 0 x

theorem slice_value (x : H) : (slice h x) 0 = x := by
  change (atTime C 0 x) 0 = x
  rw [value, nndist_self, h.zero]

theorem slice_reverse (x : H) : (space h).reflection (slice h x) = slice h x := by
  change reverse C (atTime C 0 x) = atTime C 0 x
  rw [reverse_atTime, neg_zero]

theorem timeZero : Set.range (slice h) = zeroTime (space h) := by
  ext f
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨slice_future h x, slice_reverse h x⟩
  · rintro ⟨hf, hfix⟩
    have he (s : ℝ≥0) : f (-(s : ℝ)) = slice h (f 0) (-(s : ℝ)) := by
      rw [past h hf, past h (slice_future h _), slice_value]
    refine ⟨f 0, ?_⟩
    apply RKHS.ext
    intro s
    rcases le_total s 0 with hs | hs
    · have hb : f (- -s) = slice h (f 0) (- -s) := he ⟨-s, neg_nonneg.mpr hs⟩
      rw [neg_neg] at hb
      exact hb.symm
    · have hx : reverse C f = f := hfix
      have hy : reverse C (slice h (f 0)) = slice h (f 0) := slice_reverse _ _
      have hb : f (-s) = slice h (f 0) (-s) := he ⟨s, hs⟩
      rw [← reverse_value, ← reverse_value, hx, hy] at hb
      exact hb.symm

end Ambient

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation
