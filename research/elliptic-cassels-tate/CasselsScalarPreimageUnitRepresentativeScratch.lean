import CasselsResidualValuationCoboundaryScratch

set_option autoImplicit false
noncomputable section

namespace CasselsScalarPreimageUnitRepresentativeScratch

open CategoryTheory Rep groupCohomology
open CasselsNativeScalarLiftScratch CasselsScalarObstructionLiftScratch
open CasselsResidualValuationCoboundaryScratch

variable {G : Type} [Group G] {A B : Rep ℤ G}

/-- A scalar preimage whose rational representative has value zero
has a scalar representative of value zero as well. The coboundary
connecting the two representatives need not have value zero. -/
theorem exists_unit_representative_of_rational_preimage
    (i : A ⟶ B) (ν : A →+ ℤ) (μ : B →+ ℤ) (j : ℤ →+ A)
    (hj : ∀ n, ν (j n) = n)
    (hi : ∀ a, μ (i.hom a) = ν a)
    (hν : ∀ g a, ν (A.ρ g a) = ν a)
    (hμ : ∀ g b, μ (B.ρ g b) = μ b)
    (f : cocycles₂ B) (hf : ∀ g h, μ (f (g,h)) = 0)
    (Z : H2 A) (hZ : groupCohomology.map (MonoidHom.id G) i 2 Z = H2π B f) :
    ∃ z₀ : cocycles₂ A, H2π A z₀ = Z ∧ ∀ g h, ν (z₀ (g,h)) = 0 := by
  revert hZ
  refine H2_induction_on Z (fun z => ?_)
  intro hZ
  let iz := mapCocycles₂ (MonoidHom.id G) i z
  have hEq : H2π B iz = H2π B f :=
    (H2π_comp_map_apply (MonoidHom.id G) i z).symm.trans hZ
  obtain ⟨l,hl⟩ := (H2π_eq_iff f iz).1 hEq.symm
  have hrel (g h : G) : i.hom (z (g,h)) = f (g,h) - d₁ (action B) l g h := by
    have hh := congrFun hl (g,h)
    change d₁ (action B) l g h = f (g,h) - i.hom (z (g,h)) at hh
    rw [hh]
    abel
  have hv := residual_valuation_is_coboundary i ν μ hi hμ z f l hf hrel
  exact exists_valuation_zero_representative ν j hj hν z (fun g => -μ (l g)) hv

#print axioms exists_unit_representative_of_rational_preimage

end CasselsScalarPreimageUnitRepresentativeScratch
