/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticEigenlineGerm
public import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Tactic.Linarith

/-! # Unit eigenline double cover of the genuine closed static shell -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology RealInnerProductSpace
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity

variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I3 M

/-- The actual unit vectors of the simple signed Weyl eigenline, as a
subspace of the native tangent total space. -/
def StaticEigenlineCover (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) :=
  {z : TangentBundle I3 M // S.g.form z.proj z.2 z.2=1 ∧
    ∀ u, staticWeyl3 S z.proj z.2 u=staticWeylLargest S hgap z.proj*S.g.form z.proj z.2 u}

namespace StaticEigenlineCover
variable (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
local notation "C" => StaticEigenlineCover S hgap

instance : TopologicalSpace C := inferInstanceAs
    (TopologicalSpace {z : TangentBundle I3 M // S.g.form z.proj z.2 z.2=1 ∧
      ∀ u, staticWeyl3 S z.proj z.2 u=staticWeylLargest S hgap z.proj*S.g.form z.proj z.2 u})

def proj (z : C) : M := z.1.proj
def vec (z : C) : TangentSpace I3 (proj S hgap z) := z.1.2

theorem unit (z : C) : S.g.form (proj S hgap z) (vec S hgap z) (vec S hgap z)=1 := z.2.1

theorem eigen (z : C) (u : TangentSpace I3 (proj S hgap z)) :
    staticWeyl3 S (proj S hgap z) (vec S hgap z) u =
      staticWeylLargest S hgap (proj S hgap z) * S.g.form (proj S hgap z) (vec S hgap z) u :=
  z.2.2 u

def lift (p : M) (ν : TangentSpace I3 p) (hn : S.g.form p ν ν=1)
    (he : ∀ u, staticWeyl3 S p ν u=staticWeylLargest S hgap p*S.g.form p ν u) : C :=
  ⟨⟨p,ν⟩,hn,he⟩

theorem proj_continuous : Continuous (proj S hgap) :=
  (FiberBundle.continuous_proj Euc3 (TangentSpace I3)).comp
    (show Continuous (fun z : C => z.1) from continuous_subtype_val)

theorem proj_surjective : Function.Surjective (proj S hgap) := by
  intro p
  obtain ⟨U,ν,_,hp,_,h⟩ := staticWeyl_exists_local_unit_eigenline S hgap p
  exact ⟨lift S hgap p (ν p) (h p hp).1 (h p hp).2,rfl⟩

/-- An arbitrary pointwise section, used only to totalize local inverse maps. -/
def arbitrarySection : M → C := (proj_surjective S hgap).hasRightInverse.choose

theorem arbitrarySection_proj (p : M) : proj S hgap (arbitrarySection S hgap p)=p :=
  (proj_surjective S hgap).hasRightInverse.choose_spec p

theorem vec_sign (z : C) (ν : TangentSpace I3 (proj S hgap z))
    (hn : S.g.form (proj S hgap z) ν ν=1)
    (he : ∀ u, staticWeyl3 S (proj S hgap z) ν u=
      staticWeylLargest S hgap (proj S hgap z)*S.g.form (proj S hgap z) ν u) :
    vec S hgap z=ν ∨ vec S hgap z= -ν :=
  staticWeyl_unit_sections_sign S hgap (proj S hgap z) ν (vec S hgap z) hn
    (unit S hgap z) he (eigen S hgap z)

def flip (z : C) : C :=
  lift S hgap (proj S hgap z) (-vec S hgap z)
    (by simp [unit S hgap z])
    (by intro u; simp only [map_neg,neg_apply,eigen S hgap z u,mul_neg])

theorem flip_involutive : Function.Involutive (flip S hgap) := by
  intro z
  apply Subtype.ext
  cases z with
  | mk z hz =>
    cases z with
    | mk p v =>
      change (TotalSpace.mk' Euc3 p (- -v)) = TotalSpace.mk' Euc3 p v
      rw [neg_neg]

theorem flip_ne (z : C) : flip S hgap z≠z := by
  intro h
  have h0 : -vec S hgap z=vec S hgap z := by
    cases z with
    | mk z hz =>
      cases z with
      | mk p v =>
        have hv := congrArg Subtype.val h
        change (TotalSpace.mk' Euc3 p (-v))=(TotalSpace.mk' Euc3 p v) at hv
        exact TotalSpace.mk_injective p hv
  have hg := unit S hgap z
  have hneg : S.g.form (proj S hgap z) (-vec S hgap z) (vec S hgap z)=
      S.g.form (proj S hgap z) (vec S hgap z) (vec S hgap z) :=
    congrArg (fun w => S.g.form (proj S hgap z) w (vec S hgap z)) h0
  simp only [map_neg,neg_apply,hg] at hneg
  linarith

/-- A section that is genuine on its specified domain; elsewhere its
arbitrary value is irrelevant. -/
def localSection (U : Set M) (ν : Fld)
    (hn : ∀ p∈U, S.g.form p (ν p) (ν p)=1)
    (he : ∀ p∈U,∀ u,staticWeyl3 S p (ν p) u=staticWeylLargest S hgap p*S.g.form p (ν p) u) :
    M→C := by
  classical
  exact fun p => if hp : p∈U then lift S hgap p (ν p) (hn p hp) (he p hp)
      else arbitrarySection S hgap p

theorem localSection_val {U : Set M} (ν : Fld)
    (hn : ∀ p∈U, S.g.form p (ν p) (ν p)=1)
    (he : ∀ p∈U,∀ u,staticWeyl3 S p (ν p) u=staticWeylLargest S hgap p*S.g.form p (ν p) u)
    {p : M} (hp : p∈U) :
    (localSection S hgap U ν hn he p).1=TotalSpace.mk' Euc3 p (ν p) := by
  simp [localSection,hp,lift]

theorem localSection_proj {U : Set M} (ν : Fld)
    (hn : ∀ p∈U, S.g.form p (ν p) (ν p)=1)
    (he : ∀ p∈U,∀ u,staticWeyl3 S p (ν p) u=staticWeylLargest S hgap p*S.g.form p (ν p) u)
    (p : M) : proj S hgap (localSection S hgap U ν hn he p)=p := by
  by_cases hp : p∈U
  · rw [proj,localSection_val S hgap ν hn he hp]
  · simp [localSection,hp,arbitrarySection_proj S hgap]

theorem localSection_continuousOn {U : Set M} (ν : Fld)
    (hν : ContMDiffOn I3 I3.tangent ∞ (T% ν) U)
    (hn : ∀ p∈U, S.g.form p (ν p) (ν p)=1)
    (he : ∀ p∈U,∀ u,staticWeyl3 S p (ν p) u=staticWeylLargest S hgap p*S.g.form p (ν p) u) :
    ContinuousOn (localSection S hgap U ν hn he) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_induced_rng.mpr
  have h := hν.continuousOn.domRestrict
  convert h using 1
  funext p
  exact localSection_val S hgap ν hn he p.property

end StaticEigenlineCover
end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
