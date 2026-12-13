module

public import TruthMines.PhaseOverlap.Chart

/-!
# The projective phase itself

In orthonormal coordinates on a plane, the three independent entries
of the rank-one projector onto the projected direction are
(cos² α, cos α sin α, sin² α). They encode exactly α modulo π. A zero
projection is recorded as the zero matrix.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PhaseOverlap

def projector (s t : ℝ) : ℝ × ℝ × ℝ :=
  (s^2 / (s^2+t^2), s*t / (s^2+t^2), t^2 / (s^2+t^2))

private def evaluate (a b c d : ℝ) (M : ℝ × ℝ × ℝ) :=
  a*c*M.1 + (a*d+b*c)*M.2.1 + b*d*M.2.2

private def decode (a b c d : ℝ) (M : ℝ × ℝ × ℝ) :=
  evaluate a b c d M / evaluate a b a b M

private lemma evaluate_projector (a b c d s t : ℝ) :
    evaluate a b c d (projector s t) =
      (c*s+d*t)*(a*s+b*t)/(s^2+t^2) := by
  simp only [evaluate, projector]
  ring

private lemma decode_projector (a b c d s t : ℝ) :
    decode a b c d (projector s t) = (c*s+d*t)/(a*s+b*t) := by
  rw [decode, evaluate_projector, evaluate_projector]
  by_cases hh : a*s+b*t = 0
  · simp [hh]
  have hn : s^2+t^2 ≠ 0 := by
    intro he
    have hs : s = 0 := by nlinarith [sq_nonneg t]
    have ht : t = 0 := by nlinarith [sq_nonneg s]
    simp [hs, ht] at hh
  rw [div_div_div_cancel_right₀ hn, mul_div_mul_right _ _ hh]

private lemma singular_of_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} {f : X → Y} (hf : Measurable f)
    (hs : μ.map f ⟂ₘ ν.map f) : μ ⟂ₘ ν := by
  obtain ⟨S, h, h₁, h₂⟩ := hs
  rw [Measure.map_apply hf h] at h₁
  rw [Measure.map_apply hf h.compl] at h₂
  exact ⟨f ⁻¹' S, hf h, h₁, h₂⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]

def planePhase (e f : E) (x : sphere (0 : E) 1) :=
  projector ⟪(x : E), e⟫ ⟪(x : E), f⟫

lemma measurable_planePhase (e f : E) : Measurable (planePhase e f) := by
  unfold planePhase projector
  fun_prop

theorem singular_planePhase {μ ν : Measure (sphere (0 : E) 1)} {h g : E}
    (hs : μ.map (phase h g) ⟂ₘ ν.map (phase h g))
    (e f : E) (hh : h ∈ Submodule.span ℝ ({e,f} : Set E))
    (hg : g ∈ Submodule.span ℝ ({e,f} : Set E)) :
    μ.map (planePhase e f) ⟂ₘ ν.map (planePhase e f) := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hh
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hg
  have hm : Measurable (decode a b c d) := by unfold decode evaluate; fun_prop
  have he : decode a b c d ∘ planePhase e f =
      phase (a • e + b • f) (c • e + d • f) := by
    ext x
    simp only [Function.comp_apply, planePhase, decode_projector, phase, inner_add_right,
      real_inner_smul_right]
  apply singular_of_map hm
  rwa [Measure.map_map hm (measurable_planePhase e f),
    Measure.map_map hm (measurable_planePhase e f), he]

end TruthMines.PhaseOverlap
