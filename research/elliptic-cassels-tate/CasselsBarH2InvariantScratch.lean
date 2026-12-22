import CasselsCyclicBarNormScratch
import CasselsRationalCircleTorsionScratch
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.Algebra.Group.Subgroup.Basic

open CategoryTheory Rep groupCohomology
open CasselsCyclicBarNormScratch CasselsRationalCircleTorsionScratch

set_option autoImplicit false
noncomputable section

namespace CasselsBarH2InvariantScratch

variable {G : Type} [Group G] (A : Rep ℤ G) (g : G) (n : ℕ)

/-- Sum the ordinary inhomogeneous bar cocycle at the ordered pairs
(g^j,g), then evaluate using the invariant integer-valued homomorphism. -/
def barOrderSum (ord : A →+ ℤ) : cocycles₂ A →+ ℤ where
  toFun c := ∑ j ∈ Finset.range n, ord (c (g^j,g))
  map_zero' := by
    change (∑ j ∈ Finset.range n, ord ((0 : cocycles₂ A) (g^j,g))) = 0
    have h (j : ℕ) : ord ((0 : cocycles₂ A) (g^j,g)) = 0 := map_zero ord
    simp only [h,Finset.sum_const_zero]
  map_add' c d := by
    change (∑ j ∈ Finset.range n, ord ((c+d) (g^j,g))) =
      (∑ j ∈ Finset.range n, ord (c (g^j,g))) + (∑ j ∈ Finset.range n, ord (d (g^j,g)))
    have h (j : ℕ) : ord ((c+d) (g^j,g)) = ord (c (g^j,g)) + ord (d (g^j,g)) :=
      map_add ord _ _
    simp only [h,Finset.sum_add_distrib]

private abbrev barOrderMod (ord : A →+ ℤ) : cocycles₂ A →+ ZMod n :=
  (Int.castAddHom (ZMod n)).comp (barOrderSum A g n ord)

variable (hg : g^n = 1) (ord : A →+ ℤ) (hi : ∀ s x, ord (A.ρ s x) = ord x)

include hg hi in
private theorem barOrderSum_boundary (c : cocycles₂ A) (hc : H2π A c = 0) :
    (n : ℤ) ∣ barOrderSum A g n ord c := by
  obtain ⟨a,ha⟩ := (H2π_eq_zero_iff c).1 hc
  refine ⟨ord (a g),?_⟩
  have he (j : ℕ) : ord (c (g^j,g)) = ord (a g) - ord (a (g^(j+1))) + ord (a (g^j)) := by
    have h : A.ρ (g^j) (a g) - a (g^j*g) + a (g^j) = c (g^j,g) :=
      congrFun ha (g^j,g)
    rw [← h,map_add,map_sub,hi,pow_succ]
  change (∑ j ∈ Finset.range n, ord (c (g^j,g))) = _
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [sum_shift_period (fun j => ord (a (g^j))) n (by rw [hg,pow_zero])]
  simp

private abbrev h2Projection : cocycles₂ A →+ H2 A :=
  (H2π A).hom.toAddMonoidHom

private theorem h2Projection_surjective : Function.Surjective (h2Projection A) :=
  (ModuleCat.epi_iff_surjective (H2π A)).1 inferInstance

include hg hi in
private theorem barOrderMod_kills : (h2Projection A).ker ≤ (barOrderMod A g n ord).ker := by
  intro c hc
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2
    (barOrderSum_boundary A g n hg ord hi c hc)

/-- The normalized bar valuation of a relative cohomology class modulo
the degree. Coincides with the usual cocycle formula, with no choice of
comparison signs for resolutions. -/
def barH2Valuation : H2 A →+ ZMod n :=
  (h2Projection A).liftOfSurjective (h2Projection_surjective A)
    ⟨barOrderMod A g n ord,barOrderMod_kills A g n hg ord hi⟩

theorem barH2Valuation_on_cocycle (c : cocycles₂ A) :
    barH2Valuation A g n hg ord hi (H2π A c) =
      (barOrderSum A g n ord c : ZMod n) := by
  exact (h2Projection A).liftOfRightInverse_comp_apply _
    (Function.rightInverse_surjInv (h2Projection_surjective A))
    ⟨barOrderMod A g n ord,barOrderMod_kills A g n hg ord hi⟩ c

variable [NeZero n]

/-- The rational class defined by the bar sum divided by the degree. -/
def barH2Invariant : H2 A →+ rationalModIntegers :=
  (finiteInvariantIntoRationalModIntegers n).comp (barH2Valuation A g n hg ord hi)

theorem barH2Invariant_on_cocycle (c : cocycles₂ A) :
    barH2Invariant A g n hg ord hi (H2π A c) =
      rationalClass ((barOrderSum A g n ord c : ℚ) / (n : ℚ)) := by
  change finiteInvariantIntoRationalModIntegers _
    (barH2Valuation A g n hg ord hi (H2π A c)) = _
  rw [barH2Valuation_on_cocycle,finiteInvariantIntoRationalModIntegers_intCast]

#print axioms barH2Invariant_on_cocycle

end CasselsBarH2InvariantScratch
