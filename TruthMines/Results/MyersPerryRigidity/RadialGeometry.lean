module
public import TruthMines.Results.MyersPerryRigidity.OpticalIntegral

/-! Total geodesy and the uniform radial geometry, from the public hypotheses alone. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Multiplier
namespace Comparison

theorem hessian_coords (g : MetricField) (y : Vec5) (X : E) :
    H g (coords y) X = form (of (Hess (g ∘ coords) radius y)) X X := by
  simp only [form,of_apply,Hess,Ref.radial_DD,Ref.radial_D,christoffel_coords]
  unfold H hess
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm,mul_assoc]
  rfl

/-- No analyticity, causal development or assumption of horizon symmetry. -/
theorem total_geodesy {g : MetricField} {U : Set E} (h : StationaryVacuum g U)
    (hi : horizonInput (g ∘ coords)) : horizonFlat g := by
  intro x X hx ht
  let y := coords.symm x
  have hy : radius y = 1 := by simpa [radius,y] using hx
  have he := Optics.critical h hy (fun z hz => by
    rw [Optics.expansion_zero h hi hy,Optics.expansion_zero h hi hz])
  rw [Optics.expansion_zero h hi hy,mul_zero] at he
  have hn : Optics.cov radius y ⬝ᵥ X = 0 := by
    rw [Optics.cov_radius (zero_lt_one.trans_le hy.ge),show coords y = x from coords.apply_symm_apply x]
    exact ht
  have hz := (Optics.optical_bound h hy).2 he.symm X hn
  rw [← hessian_coords,show coords y = x from coords.apply_symm_apply x] at hz
  exact hz

/-- The same ε works at all radii. Neither the germ nor any auxiliary
field enters this theorem. In particular ε is chosen before the metric,
its domain and the width of a signed null tube. -/
theorem full_geometry (a b : ℝ) (hspin : 0 < a^2+b^2) (hab : a^2*b^2 < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/40 ∧ ∀ g U, StationaryVacuum g U →
      Close g (reference a b) (2+(1+a^2)*(1+b^2)) ε →
        horizonInput (g ∘ coords) ∧ horizonFlat g ∧
        (∃ y : Vec5, radius y = 1 ∧ 0 < (g ∘ coords) y 0 0) ∧
        (∀ y, 1 < radius y → strictLevel (g ∘ coords) y) := by
  obtain ⟨ε,he,hε,hw⟩ := uniform_geometry a b hspin hab
  refine ⟨ε,he,hε,fun g U h hc => ?_⟩
  obtain ⟨hi,hp,hs⟩ := hw g U h hc
  have hf := total_geodesy h hi
  exact ⟨hi,hf,hp,hs hf⟩

end Comparison

end TruthMines.Results.MyersPerryRigidity
