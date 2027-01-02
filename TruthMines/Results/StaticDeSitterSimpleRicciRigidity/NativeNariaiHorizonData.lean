/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeNariaiLapse
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Ring

/-!
# Native horizon and orientation data of the Nariai witness

The two connected boundary components and the smooth nonvanishing alternating
orientation form are actual geometric data. The lapse is positive on the
manifold interior and its full gradient is nonzero at both horizons.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 12
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity

open Set Metric Bundle
open scoped Manifold ContDiff Topology RealInnerProductSpace
open TruthMines.Core.Geometry.Lorentzian

theorem cylinderSphere_connected : IsConnected (sphere (0 : Euc3) 1) :=
  isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by
    rw [finrank_euclideanSpace_fin]
    decide)) 0 zero_le_one

instance cylinderSphere_connectedSpace : ConnectedSpace (sphere (0 : Euc3) 1) :=
  isConnected_iff_connectedSpace.mp cylinderSphere_connected

theorem closedCylinder_connectedSpace (L : ℝ) [Fact (0 < L)] :
    ConnectedSpace (ClosedCylinder3 L) := by
  let : ConnectedSpace (Icc (0 : ℝ) L) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc (le_of_lt Fact.out))
  infer_instance

/-- First and second genuine boundary components of the closed cylinder. -/
def cylinderHorizon {L : ℝ} (s : ℝ) : Set (ClosedCylinder3 L) :=
  {z | (z.1 : ℝ) = s}

theorem cylinderHorizon_closed {L s : ℝ} :
    IsClosed (cylinderHorizon (L := L) s) :=
  isClosed_eq (continuous_subtype_val.comp continuous_fst) continuous_const

theorem cylinderHorizon_nonempty {L s : ℝ} (hs : s ∈ Icc (0 : ℝ) L) :
    (cylinderHorizon (L := L) s).Nonempty := by
  obtain ⟨u, hu⟩ := cylinderSphere_connected.nonempty
  exact ⟨(⟨s, hs⟩, ⟨u, hu⟩), rfl⟩

theorem cylinderHorizon_connected {L s : ℝ} (hs : s ∈ Icc (0 : ℝ) L) :
    IsConnected (cylinderHorizon (L := L) s) := by
  let f : sphere (0 : Euc3) 1 → ClosedCylinder3 L := fun u => (⟨s,hs⟩,u)
  have hf : Continuous f := continuous_const.prodMk continuous_id
  have himg : f '' (univ : Set (sphere (0 : Euc3) 1)) = cylinderHorizon s := by
    ext z
    constructor
    · rintro ⟨u, _, rfl⟩
      rfl
    · intro hz
      exact ⟨z.2, trivial, Prod.ext (Subtype.ext hz.symm) rfl⟩
  rw [← himg]
  exact isConnected_univ.image f hf.continuousOn

/-- The two genuine connected boundary components, without a chosen
independent boundary set. -/
def closedCylinderHorizonData (L : ℝ) [Fact (0 < L)] :
    TwoConnectedHorizonData (M := ClosedCylinder3 L) where
  Hb := cylinderHorizon 0
  Hc := cylinderHorizon L
  isClosed_Hb := cylinderHorizon_closed
  isClosed_Hc := cylinderHorizon_closed
  nonempty_Hb := cylinderHorizon_nonempty ⟨le_rfl, le_of_lt Fact.out⟩
  nonempty_Hc := cylinderHorizon_nonempty ⟨le_of_lt Fact.out, le_rfl⟩
  isConnected_Hb := cylinderHorizon_connected ⟨le_rfl, le_of_lt Fact.out⟩
  isConnected_Hc := cylinderHorizon_connected ⟨le_of_lt Fact.out, le_rfl⟩
  disjoint := by
    apply Set.disjoint_left.mpr
    intro z h₀ hL
    change (z.1 : ℝ) = 0 at h₀
    change (z.1 : ℝ) = L at hL
    exact (ne_of_gt (Fact.out : 0 < L)) (hL.symm.trans h₀)
  union_eq_boundary := (closedCylinder_boundary L).symm

/-- The literal scalar triple product, in the ambient Euclidean coordinates. -/
def euclideanTriple (a b c : Euc3) : ℝ :=
  a 0 * b 1 * c 2 + a 1 * b 2 * c 0 + a 2 * b 0 * c 1 -
  a 0 * b 2 * c 1 - a 1 * b 0 * c 2 - a 2 * b 1 * c 0

abbrev EucTriForm := Euc3 →L[ℝ] Euc3 →L[ℝ] Euc3 →L[ℝ] ℝ

abbrev CylinderTriForm {L : ℝ} [Fact (0 < L)] (z : ClosedCylinder3 L) :=
  TangentSpace I3 z →L[ℝ] TangentSpace I3 z →L[ℝ] TangentSpace I3 z →L[ℝ] ℝ

def cylinderVolumeTerm {L : ℝ} [Fact (0 < L)] (z : ClosedCylinder3 L)
    (i j k : Fin 3) : EucTriForm :=
  let D : Euc3 →L[ℝ] Euc3 := nariaiDerivative z
  let F := fun l : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) l).comp D
  (F i).smulRight ((F j).smulRight (F k))

theorem cylinderVolumeTerm_apply {L : ℝ} [Fact (0 < L)] (z : ClosedCylinder3 L)
    (i j k : Fin 3) (a b c : TangentSpace I3 z) :
    cylinderVolumeTerm z i j k a b c =
      (nariaiDerivative z a) i * (nariaiDerivative z b) j * (nariaiDerivative z c) k := by
  change (nariaiDerivative z a) i * ((nariaiDerivative z b) j * (nariaiDerivative z c) k) = _
  ring

/-- Pull back the standard ambient orientation along the true bijective
tangent differential. -/
def nariaiVolumeForm {L : ℝ} [Fact (0 < L)] (z : ClosedCylinder3 L) : CylinderTriForm z :=
  cylinderVolumeTerm z 0 1 2 + cylinderVolumeTerm z 1 2 0 + cylinderVolumeTerm z 2 0 1 -
    cylinderVolumeTerm z 0 2 1 - cylinderVolumeTerm z 1 0 2 - cylinderVolumeTerm z 2 1 0

theorem nariaiVolumeForm_apply {L : ℝ} [Fact (0 < L)] (z : ClosedCylinder3 L)
    (a b c : TangentSpace I3 z) :
    nariaiVolumeForm z a b c = euclideanTriple
      (nariaiDerivative z a) (nariaiDerivative z b) (nariaiDerivative z c) := by
  simp only [nariaiVolumeForm, add_apply, sub_apply, euclideanTriple]
  let x : Euc3 := nariaiDerivative z a
  let y : Euc3 := nariaiDerivative z b
  let w : Euc3 := nariaiDerivative z c
  change x 0 * (y 1 * w 2) + x 1 * (y 2 * w 0) + x 2 * (y 0 * w 1) -
    x 0 * (y 2 * w 1) - x 1 * (y 0 * w 2) - x 2 * (y 1 * w 0) = _
  ring

theorem nariaiVolumeForm_alt₁₂ {L : ℝ} [Fact (0 < L)] (z : ClosedCylinder3 L)
    (a b : TangentSpace I3 z) : nariaiVolumeForm z a a b = 0 := by
  rw [nariaiVolumeForm_apply]
  unfold euclideanTriple
  ring

theorem nariaiVolumeForm_alt₂₃ {L : ℝ} [Fact (0 < L)] (z : ClosedCylinder3 L)
    (a b : TangentSpace I3 z) : nariaiVolumeForm z a b b = 0 := by
  rw [nariaiVolumeForm_apply]
  unfold euclideanTriple
  ring

theorem nariaiVolumeForm_nonvanishing {L : ℝ} [Fact (0 < L)] (z : ClosedCylinder3 L) :
    nariaiVolumeForm z ≠ 0 := by
  intro h
  have hd := (nariaiDerivative_invertible z).surjective
  obtain ⟨a, ha⟩ := hd (EuclideanSpace.single 0 1)
  obtain ⟨b, hb⟩ := hd (EuclideanSpace.single 1 1)
  obtain ⟨c, hc⟩ := hd (EuclideanSpace.single 2 1)
  have he := congrArg (fun T : CylinderTriForm z => T a b c) h
  rw [nariaiVolumeForm_apply, ha, hb, hc] at he
  norm_num [euclideanTriple, PiLp.single_apply] at he

/-- A smooth tangent field pushed into ambient Euclidean coordinates remains
smooth, because this is the actual tangent map. -/
theorem nariaiDerivative_push_smoothOn {L : ℝ} [Fact (0 < L)]
    {U : Set (ClosedCylinder3 L)}
    (X : PseudoRiemannianMetric.TangentField I3 (ClosedCylinder3 L))
    (hX : ContMDiffOn I3 I3.tangent ∞ (T% X) U) :
    ContMDiffOn I3 𝓘(ℝ,Euc3) ∞ (fun z => nariaiDerivative z (X z)) U := by
  have hF : ContMDiff I3 𝓘(ℝ,Euc3) ∞ (nariaiParam (L := L)) :=
    closedCylinder_param_smooth L
  have ht := hF.contMDiff_tangentMap (m := ∞) (by simp)
  exact (contMDiff_snd_tangentBundle_modelSpace (n := ∞) Euc3 𝓘(ℝ,Euc3)).comp_contMDiffOn
    (ht.comp_contMDiffOn hX)

/-- Smoothness of every actual evaluation of the orientation form. -/
theorem nariaiVolumeForm_smooth {L : ℝ} [Fact (0 < L)] (U : Set (ClosedCylinder3 L))
    (X Y Z : PseudoRiemannianMetric.TangentField I3 (ClosedCylinder3 L))
    (hX : ContMDiffOn I3 I3.tangent ∞ (T% X) U)
    (hY : ContMDiffOn I3 I3.tangent ∞ (T% Y) U)
    (hZ : ContMDiffOn I3 I3.tangent ∞ (T% Z) U) :
    ContMDiffOn I3 𝓘(ℝ,ℝ) ∞ (fun z => nariaiVolumeForm z (X z) (Y z) (Z z)) U := by
  have hterm (i j k : Fin 3) :
      ContMDiffOn I3 𝓘(ℝ,ℝ) ∞
        (fun z => (nariaiDerivative z (X z)) i * (nariaiDerivative z (Y z)) j *
          (nariaiDerivative z (Z z)) k) U := by
    have hX' := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp_contMDiffOn (nariaiDerivative_push_smoothOn X hX)
    have hY' := (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contMDiff.comp_contMDiffOn (nariaiDerivative_push_smoothOn Y hY)
    have hZ' := (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contMDiff.comp_contMDiffOn (nariaiDerivative_push_smoothOn Z hZ)
    have hm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1 * p.2) :=
      contDiff_fst.mul contDiff_snd
    exact hm.contMDiff.comp_contMDiffOn
      ((hm.contMDiff.comp_contMDiffOn (hX'.prodMk_space hY')).prodMk_space hZ')
  simp only [nariaiVolumeForm_apply, euclideanTriple]
  exact (((((hterm 0 1 2).add (hterm 1 2 0)).add (hterm 2 0 1)).sub
    (hterm 0 2 1)).sub (hterm 1 0 2)).sub (hterm 2 1 0)

section Nariai

local instance : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

theorem nariaiLapse_pos_interior (z : ClosedCylinder3 Real.pi)
    (hz : z ∈ I3.interior (ClosedCylinder3 Real.pi)) : 0 < nariaiLapse z := by
  have hnb : z ∉ I3.boundary (ClosedCylinder3 Real.pi) := by
    rw [← ModelWithCorners.compl_interior]
    exact fun h => h hz
  rw [closedCylinder_boundary] at hnb
  have hs : ¬((z.1 : ℝ) = 0 ∨ (z.1 : ℝ) = Real.pi) := hnb
  exact Real.sin_pos_of_pos_of_lt_pi
    (lt_of_le_of_ne z.1.property.1 (fun h => hs (Or.inl h.symm)))
    (lt_of_le_of_ne z.1.property.2 (fun h => hs (Or.inr h)))

theorem nariaiLapse_zero_boundary (z : ClosedCylinder3 Real.pi)
    (hz : z ∈ I3.boundary (ClosedCylinder3 Real.pi)) : nariaiLapse z = 0 := by
  rw [closedCylinder_boundary] at hz
  change (z.1 : ℝ) = 0 ∨ (z.1 : ℝ) = Real.pi at hz
  rcases hz with h | h
  · change Real.sin (z.1 : ℝ) = 0
    rw [h, Real.sin_zero]
  · change Real.sin (z.1 : ℝ) = 0
    rw [h, Real.sin_pi]

theorem nariaiLapse_gradient_nonvanishing_boundary (z : ClosedCylinder3 Real.pi)
    (hz : z ∈ I3.boundary (ClosedCylinder3 Real.pi)) :
    riemannianGrad nariaiCylinderMetric nariaiLapse z ≠ 0 := by
  have hunit : nariaiRadialUnit z ≠ 0 := by
    intro h
    have hp := nariaiRadialUnit_norm z
    rw [h, map_zero] at hp
    exact zero_ne_one hp
  rw [nariaiLapse_gradient, closedCylinder_boundary] at *
  change (z.1 : ℝ) = 0 ∨ (z.1 : ℝ) = Real.pi at hz
  change Real.cos (z.1 : ℝ) • nariaiRadialUnit z ≠ 0
  rcases hz with h | h
  · simpa only [h, Real.cos_zero, one_smul] using hunit
  · rw [h, Real.cos_pi, neg_one_smul, neg_ne_zero]
    exact hunit

end Nariai

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
