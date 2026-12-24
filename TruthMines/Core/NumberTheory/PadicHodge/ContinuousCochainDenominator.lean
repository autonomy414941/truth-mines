module

public import TruthMines.Core.NumberTheory.PadicHodge.ContinuousCochainScalarMap
public import Mathlib.RingTheory.Localization.Defs

/-!
# Uniform denominators in native continuous cochains

For a compact locally compact acting group, a topological lattice
embedding with uniform denominators on compact families gives
uniform denominators in every term of the actual iterated
continuous-function resolution. The proof inductively uncurries a
compact family, uses one denominator on the compact product, and
lifts continuously through the lattice embedding. Invariance of
the lift follows from equivariance and injectivity.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open CategoryTheory TopRep ContRepresentation
open scoped nonZeroDivisors

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {R S G : Type} [CommRing R] [CommRing S] [Algebra R S]
  [TopologicalSpace R] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]
variable {A : TopRep R G} {B : TopRep S G}
variable (i : (A : Type) →+ B) (hc : Continuous i)

variable (hemb : Topology.IsEmbedding i)

include hemb in
/-- Postcomposition by the lattice embedding remains an embedding
at every level of the continuous resolution. -/
theorem resolutionScalarMap_isEmbedding (n : ℕ) :
    Topology.IsEmbedding (resolutionScalarMap i hc n).val := by
  induction n with
  | zero => exact hemb
  | succ n ih =>
    exact ContinuousMap.isEmbedding_postcomp (X := G)
      ⟨(resolutionScalarMap i hc n).val,(resolutionScalarMap i hc n).prop⟩ ih

variable [CompactSpace G] [LocallyCompactSpace G]
variable (hden : ∀ (D : Type) [TopologicalSpace D] [CompactSpace D]
    (f : D → B), Continuous f → ∃ s : R⁰, ∀ u, ∃ x : A,
      i x = (algebraMap R S (s : R)) • f u)

include hemb hden in
/-- A compact family in any term of the actual resolution has one
denominator, not a separate denominator at each group tuple. -/
theorem resolutionScalarMap_uniformDenominator (n : ℕ)
    (D : Type) [TopologicalSpace D] [CompactSpace D]
    (f : D → resolutionX B n) (hf : Continuous f) :
    ∃ s : R⁰, ∀ u, ∃ x : resolutionX A n,
      (resolutionScalarMap i hc n).val x = (algebraMap R S (s : R)) • f u := by
  induction n generalizing D with
  | zero => exact hden D f hf
  | succ n ih =>
    let F : D × G → resolutionX B n := fun p => f p.1 p.2
    have hF : Continuous F := continuous_eval.comp
      ((hf.comp continuous_fst).prodMk continuous_snd)
    obtain ⟨s,hs⟩ := ih (D × G) F hF
    refine ⟨s, fun u => ?_⟩
    let g : G → resolutionX A n := fun x => (hs (u,x)).choose
    have hg (x : G) : (resolutionScalarMap i hc n).val (g x) =
        (algebraMap R S (s : R)) • f u x := (hs (u,x)).choose_spec
    have hgc : Continuous g := by
      apply (resolutionScalarMap_isEmbedding i hc hemb n).isInducing.continuous_iff.2
      change Continuous ((resolutionScalarMap i hc n).val ∘ g)
      rw [show (resolutionScalarMap i hc n).val ∘ g =
        (fun x => (algebraMap R S (s : R)) • f u x) from funext hg]
      exact continuous_const.smul (f u).continuous
    refine ⟨⟨g,hgc⟩, ?_⟩
    apply ContinuousMap.ext
    intro x
    exact hg x

variable (he : ∀ g x, i (A.ρ g x) = B.ρ g (i x))

include hemb in
theorem homogeneousScalarMap_injective (n : ℕ) :
    Function.Injective (homogeneousScalarMap i hc he n) := by
  intro x y h
  apply Subtype.ext
  apply (resolutionScalarMap_isEmbedding i hc hemb (n+1)).injective
  exact congrArg Subtype.val h

include hemb hden in
/-- Every actual homogeneous cochain over the fraction field has an
integral multiple which is an invariant homogeneous cochain. -/
theorem homogeneousScalarMap_denominator (n : ℕ) (y : (homogeneousCochains B).X n) :
    ∃ s : R⁰, ∃ x : (homogeneousCochains A).X n,
      homogeneousScalarMap i hc he n x = (algebraMap R S (s : R)) • y := by
  obtain ⟨s,hs⟩ := resolutionScalarMap_uniformDenominator i hc hemb hden (n+1)
    Unit (fun _ => y.val) continuous_const
  obtain ⟨x,hx⟩ := hs ()
  have hxi : x ∈ (resolutionX A (n+1)).ρ.invariants := by
    intro g
    apply (resolutionScalarMap_isEmbedding i hc hemb (n+1)).injective
    rw [resolutionScalarMap_equivariant i hc he, hx, map_smul, y.prop g]
  exact ⟨s,⟨x,hxi⟩,Subtype.ext hx⟩

end TruthMines.Core.NumberTheory.PadicHodge
