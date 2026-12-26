module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudeGauge

/-!
# Moving the angular connection through the pole factors
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Latitude
open Filter Set Topology
open scoped ContDiff RealInnerProductSpace


lemma cancel_section {p f g : A} (hp : Nonzero p) (h : p*f = p*g) : f = g := by
  apply ext
  intro z
  have hz := congrArg (ev z) h
  rw [map_mul, map_mul] at hz
  exact mul_left_cancel₀ (hp z) hz

/-- A pair of incident weights p,q, and the weights before and after
four ordinary differentiations of the first amplitude. -/
structure Weights (m : ℝ) (p q a d : A) : Prop where
  nz : Nonzero p
  carrier : p * D a = a * L (plain m) p
  ratio : a * invR^2 * q = p * d

namespace Weights
variable {m : ℝ} {p q a d : A} (w : Weights m p q a d)

include w in
lemma step {b δ : ℝ} {u v : A}
    (h : p*u = (a * frame b m δ) * v) :
    p * D u = (a * frame b m δ) * L (connection b m δ) v := by
  have ht := congrArg D h
  rw [D_mul, D_mul, D_mul, D_frame] at ht
  have hk := w.carrier
  unfold L at hk ⊢
  apply cancel_section w.nz
  linear_combination p * ht - D p * h + frame b m δ * v * hk

include w in
lemma apply_four {b δ : ℝ} {f g : A}
    (h : Equation b m δ (p*f) (q*g)) :
    D (D (D (D (a * (frame b m δ * f))))) = d * (-link b m δ * (frame (-b) (-m) δ * g)) := by
  have h₀ : p * (a * (frame b m δ * f)) = (a * frame b m δ) * (p*f) := by ring
  have h₄ := w.step (w.step (w.step (w.step h₀)))
  apply cancel_section w.nz
  rw [h₄]
  change a * frame b m δ * powerFour _ _ = _
  rw [h]
  calc
    _ = -(a * (frame b m δ * potential b m δ) * q * g) := by ring
    _ = -(a * invR^2 * q * link b m δ * frame (-b) (-m) δ * g) := by
      rw [frame_potential]; ring
    _ = _ := by rw [w.ratio]; ring

end Weights

end TruthMines.SubextremalKerrHorizonGluing.Latitude
