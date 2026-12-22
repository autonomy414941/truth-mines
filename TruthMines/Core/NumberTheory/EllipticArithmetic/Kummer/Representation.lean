module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
public import Mathlib.Topology.LocallyConstant.Basic

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open CategoryTheory ShortComplex

@[expose] public noncomputable section

universe u

variable {G : Type u} [Group G]

/-- The integral endomorphism given by multiplication by a natural integer. -/
def repMultiplication (A : Rep ℤ G) (n : ℕ) : A ⟶ A :=
  Rep.ofHom ⟨n • LinearMap.id, fun g => by ext a; simp [map_nsmul]⟩

abbrev multiplicationKernel (A : Rep ℤ G) (n : ℕ) :=
  LinearMap.ker (repMultiplication A n).hom.toLinearMap

theorem multiplicationKernel_stable (A : Rep ℤ G) (n : ℕ) :
    ∀ g, multiplicationKernel A n ≤ (multiplicationKernel A n).comap (A.ρ g) := by
  intro g a ha
  change n • a = 0 at ha
  change n • (A.ρ g a) = 0
  rw [← map_nsmul,ha,map_zero]

/-- The actual torsion subgroup with the induced Galois action. -/
abbrev repTorsion (A : Rep ℤ G) (n : ℕ) : Rep ℤ G :=
  A.subrepresentation (multiplicationKernel A n) (multiplicationKernel_stable A n)

abbrev repTorsionInclusion (A : Rep ℤ G) (n : ℕ) : repTorsion A n ⟶ A :=
  A.subtype _ (multiplicationKernel_stable A n)

abbrev multiplicationSequence (A : Rep ℤ G) (n : ℕ) : ShortComplex (Rep ℤ G) :=
  ShortComplex.mk (repTorsionInclusion A n) (repMultiplication A n) (by
    apply Rep.hom_ext
    apply DFunLike.ext
    intro a
    exact a.prop)

theorem multiplicationSequence_shortExact (A : Rep ℤ G) (n : ℕ)
    (hs : Function.Surjective (fun a : A => n • a)) :
    (multiplicationSequence A n).ShortExact := by
  let S := multiplicationSequence A n
  refine ShortExact.mk' ((forget₂ (Rep ℤ G) (ModuleCat ℤ)).reflects_exact_of_faithful S ?_) ?_ ?_
  · apply (ShortExact.moduleCat_exact_iff_function_exact _).2
    intro a
    change n • a = 0 ↔ ∃ b : multiplicationKernel A n, b.val = a
    exact ⟨fun h => ⟨⟨a,h⟩,rfl⟩, fun ⟨b,hb⟩ => hb ▸ b.prop⟩
  · exact (Rep.mono_iff_injective _).2 Subtype.val_injective
  · exact (Rep.epi_iff_surjective _).2 hs

variable [TopologicalSpace G]

theorem repTorsion_locallyConstant (A : Rep ℤ G) (n : ℕ)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) (a : repTorsion A n) :
    IsLocallyConstant (fun g : G => (repTorsion A n).ρ g a) :=
  IsLocallyConstant.desc _ Subtype.val (hA a.val) Subtype.val_injective


end
end TruthMines.Core.NumberTheory.EllipticArithmetic
