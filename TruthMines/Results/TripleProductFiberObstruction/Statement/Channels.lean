/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.Whittaker

/-!
# Fourier coefficients before the zeta restriction

A channel records the determinant valuation, the valuation of the
inverse Mellin variable t and the character of its unit part. Take
probability Haar measure on the units. No conductor cutoff is imposed.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open MeasureTheory Matrix Topology
open TruthMines.Results.SelfDualConverseSharpness

abbrev Units₀ := ↥(unitGroup0 ground)

scoped instance compact₀ : CompactSpace Units₀ := by
  apply isCompact_iff_compactSpace.mp
  rw [Units.isOpenEmbedding_val.isEmbedding.isCompact_iff]
  have he : Units.val '' (unitGroup0 ground : Set Kˣ) = Metric.sphere (0 : K) 1 := by
    ext x
    rw [mem_sphere_zero_iff_norm]
    exact ⟨by rintro ⟨u,hu,rfl⟩; exact hu,
      fun h => ⟨Units.mk0 x (by intro hx; simp [hx] at h),h,rfl⟩⟩
  rw [he]
  exact isCompact_sphere _ _

def unitMass : Measure Units₀ :=
  Measure.haarMeasure ⟨⟨Set.univ,isCompact_univ⟩, by simp⟩

scoped instance : Measure.IsHaarMeasure unitMass := by unfold unitMass; infer_instance

scoped instance : IsProbabilityMeasure unitMass := by
  constructor
  exact Measure.haarMeasure_self (K₀ := ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩)

/-- Characters of the unit group extended trivially across 19. -/
structure Angular where
  char : BaseChar
  unitary : ∀ t, ‖(char.toHom t : ℂ)‖ = 1
  normalized : char.toHom (uniformizer19 ground) = 1

instance : Inv Angular where
  inv χ := ⟨χ.char⁻¹,fun t => by
    change ‖((χ.char.toHom t)⁻¹ : ℂˣ).val‖ = 1
    rw [Units.val_inv_eq_inv_val,norm_inv,χ.unitary,inv_one],by
    change (χ.char.toHom (uniformizer19 ground))⁻¹ = 1
    rw [χ.normalized,inv_one]⟩

instance : One Angular where
  one := ⟨1,fun _ => norm_one,rfl⟩

structure Channel where
  L : ℤ
  m : ℤ
  χ : Angular

def point (m : ℤ) (x : Units₀) : Kˣ := uniformizer19 ground ^ m * x.val

def angularIntegral (c : Channel) (f : Kˣ → ℂ) : ℂ :=
  ∫ x, (c.χ.char.toHom x.val : ℂ) * f (point c.m x) ∂unitMass

def output {U : Type} [TopologicalSpace U] (D : InducingData)
    (A : Whittaker D 1 4) (B : Whittaker D (-1) 2) (h : SectionLift U)
    (p : Label) (c : Channel) (u : U) : ℂ :=
  angularIntegral c (fun t => shell D A B h p c.L t u)

end TruthMines.Results.TripleProductFiberObstruction.Chart
