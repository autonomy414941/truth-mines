/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.OpenCoinducedTrace
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeContinuousGroupConnecting

/-! The actual coinduction functor is exact, and its evaluation and
finite trace give morphisms of the actual coefficient sequences. -/

@[expose] public noncomputable section

open CategoryTheory
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (S : OpenSubgroup G)

/-- The actual coinduced short complex, using Mathlib's coinduced
coefficient maps. -/
def openCoinducedSequence (X : ShortComplex (Rep.{u} k S)) :
    ShortComplex (Rep.{u} k G) :=
  ShortComplex.mk (Rep.coindMap S.toSubgroup.subtype X.f)
    (Rep.coindMap S.toSubgroup.subtype X.g) (by
      ext a x
      change X.g.hom (X.f.hom (a.val x)) = 0
      exact congrArg (fun f => f.hom (a.val x)) X.zero)

set_option backward.isDefEq.respectTransparency false in
/-- Coinduction is exact: injectivity and exactness are pointwise
(the unique lift inherits equivariance), and Mathlib's coinduction
preserves epimorphisms. -/
theorem openCoinducedSequence_shortExact {X : ShortComplex (Rep.{u} k S)}
    (hX : X.ShortExact) : (openCoinducedSequence S X).ShortExact := by
  let C := openCoinducedSequence S X
  have hf : Function.Injective X.f.hom := (Rep.mono_iff_injective _).1 hX.mono_f
  have he : Function.Exact X.f.hom X.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (hX.exact.map (forget₂ (Rep.{u} k S) (ModuleCat.{u} k)))
  refine ShortComplex.ShortExact.mk'
    ((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).reflects_exact_of_faithful C ?_) ?_ ?_
  · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
    change Function.Exact C.f.hom C.g.hom
    intro a
    constructor
    · intro hz
      have hzv (x : G) : X.g.hom (a.val x) = 0 :=
        congrArg (fun f : openCoinduced S X.X₃ => f.val x) hz
      choose b hb using fun x => (he _).1 (hzv x)
      have hE (s : S) (x : G) : b ((s : G)*x) = X.X₁.ρ s (b x) := by
        apply hf
        rw [hb,Rep.hom_comm_apply,hb]
        exact a.prop s x
      let c : openCoinduced S X.X₁ := ⟨b,hE⟩
      exact ⟨c, Subtype.ext (funext hb)⟩
    · rintro ⟨a,rfl⟩
      apply Subtype.ext
      funext x
      exact (he _).2 ⟨a.val x,rfl⟩
  · apply (Rep.mono_iff_injective _).2
    intro a b hab
    apply Subtype.ext
    funext x
    apply hf
    exact congrArg (fun f : openCoinduced S X.X₂ => f.val x) hab
  · letI : Epi X.g := hX.epi_g
    change Epi ((Rep.coindFunctor k S.toSubgroup.subtype).map X.g)
    infer_instance

/-- The coinduction evaluation counits form an actual map of the
restricted coefficient sequences. -/
def openCoinducedSequenceEvaluation (X : ShortComplex (Rep.{u} k S)) :
    (openCoinducedSequence S X).map (Rep.resFunctor S.toSubgroup.subtype) ⟶ X where
  τ₁ := openCoinducedEvaluation S X.X₁
  τ₂ := openCoinducedEvaluation S X.X₂
  τ₃ := openCoinducedEvaluation S X.X₃
  comm₁₂ := by ext a; rfl
  comm₂₃ := by ext a; rfl

variable [CompactSpace G]

/-- Finite coefficient trace is a morphism of the actual short
complexes, by the previously established trace naturality. -/
def openCoinducedSequenceTrace (X : ShortComplex (Rep.{u} k G)) :
    openCoinducedSequence S (X.map (Rep.resFunctor S.toSubgroup.subtype)) ⟶ X where
  τ₁ := openCoinducedTrace S X.X₁
  τ₂ := openCoinducedTrace S X.X₂
  τ₃ := openCoinducedTrace S X.X₃
  comm₁₂ := by ext a; exact (openCoinducedTrace_natural S X.X₁ X.f a).symm
  comm₂₃ := by ext a; exact (openCoinducedTrace_natural S X.X₂ X.g a).symm

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
