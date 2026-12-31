module

public import TruthMines.Results.PhaseOverlap.Tests
public import TruthMines.Results.PhaseOverlap.Scale
public import TruthMines.Results.PhaseOverlap.Weight
import TruthMines.Core.Probability.GaussianProjection

/-!
# Transport of the overlap and the charges

Both measures commute with invertible changes of slope. The affine
change coming from Gram–Schmidt needs an admissible first column.
Swapping columns is totalized inversion and works for every pair.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PhaseOverlap

private lemma map_inf {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfg : Function.LeftInverse f g) (hgf : Function.LeftInverse g f)
    (α β : Measure ℝ) :
    (α ⊓ β).map f = α.map f ⊓ β.map f := by
  refine le_antisymm (le_inf (Measure.map_mono inf_le_left hf)
    (Measure.map_mono inf_le_right hf)) ?_
  let ρ := α.map f ⊓ β.map f
  have he (σ : Measure ℝ) : (σ.map f).map g = σ := by
    rw [Measure.map_map hg hf, hgf.id, Measure.map_id]
  have h : ρ.map g ≤ α ⊓ β :=
    le_inf ((Measure.map_mono (inf_le_left : ρ ≤ _) hg).trans_eq (he α))
      ((Measure.map_mono (inf_le_right : ρ ≤ _) hg).trans_eq (he β))
  have hs := Measure.map_mono h hf
  rwa [Measure.map_map hf hg, hfg.id, Measure.map_id] at hs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "S" => sphere (0 : E) 1
local notation "G" => Measure.prod (stdGaussian E) (stdGaussian E)

variable {μ ν : Measure (sphere (0 : E) 1)}

omit [FiniteDimensional ℝ E] in
lemma transport (l r : Label (sphere (0 : E) 1)) {p q : E × E}
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfg : Function.LeftInverse f g) (hgf : Function.LeftInverse g f)
    (h₁ : f ∘ phase p.1 p.2 =ᵐ[μ] phase q.1 q.2)
    (h₂ : f ∘ phase p.1 p.2 =ᵐ[ν] phase q.1 q.2) :
    (common μ ν p).map f = common μ ν q ∧ (paid μ ν l r p).map f = paid μ ν l r q := by
  have he {ρ : Measure S} (h : f ∘ phase p.1 p.2 =ᵐ[ρ] phase q.1 q.2) :
      (ρ.map (phase p.1 p.2)).map f = ρ.map (phase q.1 q.2) := by
    rw [Measure.map_map hf (measurable_phase _ _), Measure.map_congr h]
  constructor
  · rw [common, common, map_inf hf hg hfg hgf, he h₁, he h₂]
  rw [paid, paid, charge, charge, Measure.map_add _ _ hf,
    he ((withDensity_absolutelyContinuous μ l).ae_le h₁),
    he ((withDensity_absolutelyContinuous ν r).ae_le h₂)]

omit [FiniteDimensional ℝ E] in
lemma transport_swap (l r : Label (sphere (0 : E) 1)) (p : E × E) :
    (common μ ν p).map Inv.inv = common μ ν p.swap ∧
      (paid μ ν l r p).map Inv.inv = paid μ ν l r p.swap := by
  apply transport l r measurable_inv measurable_inv inv_inv inv_inv <;>
    exact ae_of_all _ fun x => inv_div _ _

namespace Frame

def offset (p : E × E) := ⟪NormedSpace.normalize p.1,p.2⟫ / ‖perp p‖

def change (p : E × E) (t : ℝ) := scale p * t - offset p

lemma measurable_change : Measurable (fun z : (E × E) × ℝ => change z.1 z.2) := by
  have hm : Measurable (offset (E := E)) := by
    unfold offset NormedSpace.normalize
    exact (by fun_prop : Measurable (fun p : E × E => ⟪‖p.1‖⁻¹ • p.1,p.2⟫)).div
      measurable_perp.norm
  exact ((measurable_scale.comp measurable_fst).mul measurable_snd).sub (hm.comp measurable_fst)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma scale_pos {p : E × E} (hp : p.1 ≠ 0 ∧ perp p ≠ 0) : 0 < scale p :=
  div_pos (norm_pos_iff.mpr hp.1) (norm_pos_iff.mpr hp.2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma phase_change {p : E × E} (hp : p.1 ≠ 0 ∧ perp p ≠ 0) (a : S)
    (ha : ⟪(a : E),p.1⟫ ≠ 0) :
    change p (phase p.1 p.2 a) = phase (gram p).1 (gram p).2 a := by
  have h : ‖p.1‖ ≠ 0 := norm_ne_zero_iff.mpr hp.1
  have h' : ‖perp p‖ ≠ 0 := norm_ne_zero_iff.mpr hp.2
  have he : ⟪(a : E),perp p⟫ = ⟪(a : E),p.2⟫ -
      ⟪NormedSpace.normalize p.1,p.2⟫ * (‖p.1‖⁻¹ * ⟪(a : E),p.1⟫) := by
    simp only [perp, NormedSpace.normalize, inner_sub_right, real_inner_smul_right]
  simp only [change, scale, phase, gram, NormedSpace.normalize, real_inner_smul_right, he, offset]
  field_simp

lemma typical_admissible (μ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure μ] :
    ∀ᵐ p ∂G, ∀ᵐ a : S ∂μ, ⟪(a : E), p.1⟫ ≠ 0 := by
  apply (Measure.ae_ae_comm (by
    exact (measurableSet_eq_fun
      (show Measurable (fun z : (E × E) × S => ⟪(z.2 : E),z.1.1⟫) by fun_prop)
      measurable_const).compl)).mpr
  refine ae_of_all _ fun a => ?_
  have h : (a : E) ≠ 0 := norm_ne_zero_iff.mp
    (by rw [ReciprocalCapacity.unit_norm]; exact one_ne_zero)
  exact (Measure.quasiMeasurePreserving_fst.ae (TruthMines.Core.Probability.GaussianProjection.ae_inner_ne h))

theorem transport_change (l r : Label (sphere (0 : E) 1)) {p : E × E}
    (hp : p.1 ≠ 0 ∧ perp p ≠ 0)
    (h₁ : ∀ᵐ a : S ∂μ, ⟪(a : E), p.1⟫ ≠ 0)
    (h₂ : ∀ᵐ a : S ∂ν, ⟪(a : E), p.1⟫ ≠ 0) :
    (common μ ν p).map (change p) = common μ ν (gram p) ∧
      (paid μ ν l r p).map (change p) = paid μ ν l r (gram p) := by
  have hm : Measurable (change p) := measurable_change.comp measurable_prodMk_left
  refine transport l r hm (g := fun y => (y + offset p) / scale p) (by fun_prop)
    (fun y => ?_) (fun t => ?_) (h₁.mono (phase_change hp)) (h₂.mono (phase_change hp))
  · rw [change, mul_div_cancel₀ _ (scale_pos hp).ne', add_sub_cancel_right]
  dsimp only
  rw [change, sub_add_cancel, mul_div_cancel_left₀ _ (scale_pos hp).ne']

end Frame

end TruthMines.PhaseOverlap
