/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorSectionZeroIdeal
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.WhitneyChowCoefficients
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveLineKernelEquation

/-! # Two-stage zero schemes for sections in a vector bundle extension

First cut by the quotient section. On its genuine zero scheme the section
lifts to the actual restricted kernel. Cutting by the residual section
recovers the original closed subscheme, not just its reduced support. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorSection
open Projectivization
universe u
variable {X Y : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem ideal_ext_by_closed {I J : X.IdealSheafData}
    (h : ∀ (T : Scheme.{u}) [_root_.AlgebraicGeometry.IsNoetherian T] (f : T ⟶ X) [IsClosedImmersion f],
      I ≤ f.ker ↔ J ≤ f.ker) : I=J := by
  have : _root_.AlgebraicGeometry.IsNoetherian I.subscheme := noetherian_of_immersion I.subschemeι
  have : _root_.AlgebraicGeometry.IsNoetherian J.subscheme := noetherian_of_immersion J.subschemeι
  exact le_antisymm (by simpa only [Scheme.IdealSheafData.ker_subschemeι] using
    (h J.subscheme J.subschemeι).mpr (by rw [Scheme.IdealSheafData.ker_subschemeι])) (by
    simpa only [Scheme.IdealSheafData.ker_subschemeι] using
      (h I.subscheme I.subschemeι).mp (by rw [Scheme.IdealSheafData.ker_subschemeι]))

theorem zeroIdeal_map_le {E F : X.Modules} {r t : ℕ} (a : E ⟶ F)
    (hE : HasLocalFrames E r) (hF : HasLocalFrames F t) (v : Γ(E,⊤)) :
    zeroIdeal hF (a.app ⊤ v) ≤ zeroIdeal hE v := by
  let I := zeroIdeal hE v
  let : _root_.AlgebraicGeometry.IsNoetherian I.subscheme := noetherian_of_immersion I.subschemeι
  have hv := (zeroIdeal_le_ker I.subschemeι hE v).mp (by rw [Scheme.IdealSheafData.ker_subschemeι])
  rw [show zeroIdeal hE v = I.subschemeι.ker from I.ker_subschemeι.symm,zeroIdeal_le_ker,pullModuleSection_natural,hv,map_zero]

omit [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y] in
private theorem pull_first_injective (S : ShortComplex X.Modules) (h : LocallySplit S) (f : Y ⟶ X)
    (U : Y.Opens) : Function.Injective (((Scheme.Modules.pullback f).map S.f).app U) := by
  let F := Scheme.Modules.pullback f
  let G := SheafOfModules.evaluation (R:=Y.ringCatSheaf) (op U)
  let : Mono (F.map S.f) := (h.pullback f).shortExact.mono_f
  exact (ModuleCat.mono_iff_injective (G.map (F.map S.f))).mp inferInstance

/-- A universally injective locally split inclusion preserves the scheme
of zeros under composition; this need not hold for an arbitrary monomorphism. -/
theorem zeroIdeal_first (S : ShortComplex X.Modules) (h : LocallySplit S)
    {r t : ℕ} (hK : HasLocalFrames S.X₁ r) (hE : HasLocalFrames S.X₂ t) (w : Γ(S.X₁,⊤)) :
    zeroIdeal hE (S.f.app ⊤ w)=zeroIdeal hK w := by
  apply ideal_ext_by_closed
  intro T _ f _
  rw [zeroIdeal_le_ker,zeroIdeal_le_ker,pullModuleSection_natural]
  exact ⟨fun hz ↦ pull_first_injective S h f _ (hz.trans (map_zero _).symm),fun hz ↦ hz ▸ map_zero _⟩

variable (S : ShortComplex X.Modules) (h : LocallySplit S)
  {r q t : ℕ} (hK : HasLocalFrames S.X₁ r) (hE : HasLocalFrames S.X₂ q) (hF : HasLocalFrames S.X₃ t)
  (v : Γ(S.X₂,⊤))

omit [_root_.AlgebraicGeometry.IsNoetherian X] in
private theorem map_comap_of_contains {I J : X.IdealSheafData} (h : J ≤ I) :
    (I.comap J.subschemeι).map J.subschemeι = I := by
  let a := Scheme.IdealSheafData.inclusion h
  have he : a.ker.map J.subschemeι = I := by
    rw [Scheme.IdealSheafData.map_ker]
    simp [a]
  exact le_antisymm ((Scheme.IdealSheafData.map_mono _
    (Scheme.IdealSheafData.le_map_iff_comap_le.mp he.ge)).trans he.le)
      (I.le_map_comap _)

/-- The closed immersion cut out by the quotient component. -/
abbrev quotientZeroι (S : ShortComplex X.Modules) {t : ℕ}
    (hF : HasLocalFrames S.X₃ t) (v : Γ(S.X₂,⊤)) :=
  (zeroIdeal hF (S.g.app ⊤ v)).subschemeι

include h in
theorem residualSection_exists :
    ∃ w : Γ((Scheme.Modules.pullback (quotientZeroι S hF v)).obj S.X₁,⊤),
      ((Scheme.Modules.pullback (quotientZeroι S hF v)).map S.f).app ⊤ w=pullModuleSection (quotientZeroι S hF v) S.X₂ ⊤ v := by
  let : _root_.AlgebraicGeometry.IsNoetherian (zeroIdeal hF (S.g.app ⊤ v)).subscheme := noetherian_of_immersion (quotientZeroι S hF v)
  let F := Scheme.Modules.pullback (quotientZeroι S hF v)
  let T := S.map F
  have hz := (zeroIdeal_le_ker (quotientZeroι S hF v) hF (S.g.app ⊤ v)).mp (by rw [Scheme.IdealSheafData.ker_subschemeι])
  rw [pullModuleSection_natural] at hz
  have hm : pullModuleSection (quotientZeroι S hF v) S.X₂ ⊤ v ∈ LinearMap.ker (Quotient.sections T.g ⊤) := hz
  rw [Quotient.sections_ker T (h.pullback (quotientZeroι S hF v)).shortExact] at hm
  exact hm

/-- The actual lift of the restricted section to the inverse image of the kernel. -/
def residualSection (S : ShortComplex X.Modules) (h : LocallySplit S) {t : ℕ}
    (hF : HasLocalFrames S.X₃ t) (v : Γ(S.X₂,⊤)) : Γ((Scheme.Modules.pullback (quotientZeroι S hF v)).obj S.X₁,⊤) :=
  (residualSection_exists S h hF v).choose

@[simp] theorem residualSection_spec :
    ((Scheme.Modules.pullback (quotientZeroι S hF v)).map S.f).app ⊤ (residualSection S h hF v) =
      pullModuleSection (quotientZeroι S hF v) S.X₂ ⊤ v := (residualSection_exists S h hF v).choose_spec

theorem residual_zeroIdeal :
    letI := noetherian_of_immersion (quotientZeroι S hF v)
    zeroIdeal (hK.pullback (quotientZeroι S hF v)) (residualSection S h hF v) = (zeroIdeal hE v).comap (quotientZeroι S hF v) := by
  let := noetherian_of_immersion (quotientZeroι S hF v)
  rw [zeroIdeal_comap]
  exact (zeroIdeal_first (S.map (Scheme.Modules.pullback (quotientZeroι S hF v))) (h.pullback (quotientZeroι S hF v))
    (hK.pullback (quotientZeroι S hF v)) (hE.pullback (quotientZeroι S hF v)) (residualSection S h hF v)).symm.trans
    (congrArg (zeroIdeal (hE.pullback (quotientZeroι S hF v))) (residualSection_spec S h hF v))

/-- The composite closed immersion has exactly the original vanishing ideal,
including all nilpotent structure and all embedded components. -/
theorem residual_composite_zeroIdeal :
    letI := noetherian_of_immersion (quotientZeroι S hF v)
    (zeroIdeal (hK.pullback (quotientZeroι S hF v)) (residualSection S h hF v)).map (quotientZeroι S hF v) = zeroIdeal hE v := by
  let := noetherian_of_immersion (quotientZeroι S hF v)
  rw [residual_zeroIdeal S h hK hE hF v]
  exact map_comap_of_contains (zeroIdeal_map_le S.g hE hF v)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorSection
