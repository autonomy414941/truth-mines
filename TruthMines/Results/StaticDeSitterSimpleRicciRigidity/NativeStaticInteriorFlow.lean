/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticInteriorMetric
public import TruthMines.Core.Geometry.Lorentzian.ManifoldFlow.FundamentalTheorem
public import TruthMines.Core.Geometry.Lorentzian.ManifoldFlow.CompactEscape

/-! # The actual maximal conformal-line flow on the open cover interior

The native maximal-flow domain is retained, with genuine differential
equations and translated domains. In particular no completeness of
this flow through the horizons is assumed. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldFlow

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity.StaticEigenlineCover
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
variable (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
local notation "C" => StaticEigenlineCover S hgap
local notation "A" => StaticInterior C
local notation "I₀" => 𝓘(ℝ,Euc3)
local notation "ι" => (StaticInterior.val (N:=C))

def interiorMetric : PseudoRiemannianMetric I₀ A := StaticInterior.metric (conformalMetric S hgap)

def interiorCov : CovariantDerivative I₀ Euc3 (TangentSpace I₀ : A→Type _) :=
  StaticInterior.cov (conformalMetric S hgap)

def interiorLine : PseudoRiemannianMetric.TangentField I₀ A :=
  StaticInterior.field (conformalLine S hgap)

theorem interiorLine_smooth : ContMDiff I₀ (I₀).tangent ∞ (T% (interiorLine S hgap)) :=
  StaticInterior.field_smooth _ (conformalLine_smooth S hgap)

theorem interiorLine_push (p : A) :
    mfderiv I₀ I3 ι p (interiorLine S hgap p)=conformalLine S hgap (ι p) :=
  StaticInterior.field_push _ p

theorem interiorLine_unit (p : A) :
    (interiorMetric S hgap).form p (interiorLine S hgap p) (interiorLine S hgap p)=1 := by
  rw [interiorMetric,StaticInterior.metric_pair,interiorLine_push]
  exact conformalLine_unit S hgap (ι p)

theorem interiorCov_compatible :
    (interiorMetric S hgap).Compatible (interiorCov S hgap) :=
  StaticInterior.cov_compatible _

theorem interiorCov_torsionFree : (interiorCov S hgap).torsion=0 :=
  StaticInterior.cov_torsionFree _

variable [T2Space M]

/-- Genuine maximal flow, not a totalization of the closed shell flow. -/
def interiorFlow : NativeMaximalFlow (interiorLine S hgap) :=
  fundamental_theorem_on_flows (interiorLine_smooth S hgap)

def timeDomain (p : A) : Set ℝ := {t | (t,p)∈(interiorFlow S hgap).domain}

def coverTrajectory (p : A) (t : ℝ) : C := ι ((interiorFlow S hgap).flow t p)

theorem coverTrajectory_smooth (p : A) :
    ContMDiffOn 𝓘(ℝ,ℝ) I3 ∞ (coverTrajectory S hgap p) (timeDomain S hgap p) :=
  ((StaticInterior.val_smooth (N:=C)).contMDiffOn : ContMDiffOn I₀ I3 ∞ ι univ).comp
    ((interiorFlow S hgap).trajectory_smooth p) (mapsTo_univ _ _)

theorem coverTrajectory_integral (p : A) (t : ℝ) (ht : t∈timeDomain S hgap p) :
    mfderiv 𝓘(ℝ,ℝ) I3 (coverTrajectory S hgap p) t (1:ℝ) =
      conformalLine S hgap (coverTrajectory S hgap p t) := by
  let F := interiorFlow S hgap
  have hJ : IsOpen (timeDomain S hgap p) := F.open_domain.preimage (continuous_id.prodMk continuous_const)
  have hγ := (F.trajectory_smooth p).contMDiffAt (hJ.mem_nhds ht)
  have hcurve := (F.integral p t ht).hasMFDerivAt (hJ.mem_nhds ht)
  change mfderiv 𝓘(ℝ,ℝ) I3 (ι ∘ fun s=>F.flow s p) t (1:ℝ)=_
  rw [mfderiv_comp t ((StaticInterior.val_smooth (F.flow t p)).mdifferentiableAt (by simp))
    (hγ.mdifferentiableAt (by simp))]
  change mfderiv I₀ I3 ι (F.flow t p) (mfderiv 𝓘(ℝ,ℝ) I₀ (fun s=>F.flow s p) t (1:ℝ))=_
  rw [hcurve.mfderiv]
  change mfderiv I₀ I3 ι (F.flow t p) ((1:ℝ) • interiorLine S hgap (F.flow t p))=_
  rw [one_smul,interiorLine_push]
  rfl

/-- Any finite missing interior time cannot have an interior compact
cluster orbit. This is the actual maximal-flow compact escape lemma. -/
theorem interiorFlow_escape {p : A} {t : ℝ} (ht : t∉timeDomain S hgap p)
    {K : Set A} (hK : IsCompact K) :
    ∀ᶠ s in 𝓝[timeDomain S hgap p] t,(interiorFlow S hgap).flow s p∉K :=
  (interiorFlow S hgap).eventually_escape_compact ht hK

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

theorem interiorLine_parallel (p : A) (u : TangentSpace I₀ p) :
    interiorCov S hgap (interiorLine S hgap) p u=0 :=
  StaticInterior.field_parallel _ _ (conformalCov_compatible S hgap) (conformalCov_torsionFree S hgap)
    _ (conformalLine_smooth S hgap) (conformalLine_parallel S hgap) p u

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity.StaticEigenlineCover
