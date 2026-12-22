import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Tactic.Abel

open CategoryTheory Rep groupCohomology
open scoped BigOperators

set_option autoImplicit false
noncomputable section

namespace CasselsFiniteH2AnnihilatorScratch

variable {k G : Type} [CommRing k] [Group G] [Fintype G]

/-- The order of a finite group annihilates its native H², by summing
the actual inhomogeneous degree-two cocycle identity over the last
argument. -/
theorem card_nsmul_nativeH2_eq_zero (A : Rep k G) (x : H2 A) :
    Fintype.card G • x = 0 := by
  induction x using H2_induction_on with
  | _ c =>
    rw [← map_nsmul]
    apply (H2π_eq_zero_iff (Fintype.card G • c)).2
    let z : G × G → A := c
    let b (g : G) : A := ∑ t : G, z (g,t)
    refine ⟨b,?_⟩
    funext p
    obtain ⟨g,h⟩ := p
    have hshift : (∑ t : G, z (g,h*t)) = b g :=
      Fintype.sum_bijective (fun t => h*t) (Group.mulLeft_bijective h) _ _ (fun _ => rfl)
    have hrho : (∑ t : G, A.ρ g (z (h,t))) = A.ρ g (b h) := (map_sum _ _ _).symm
    have hsum : b (g*h) + Fintype.card G • z (g,h) = A.ρ g (b h) + b g := by
      have ht := Finset.sum_congr (rfl : (Finset.univ : Finset G) = Finset.univ)
        (fun j _ => (mem_cocycles₂_iff z).1 c.prop g h j)
      have htemp : b (g*h) + Fintype.card G • z (g,h) =
          (∑ t : G, A.ρ g (z (h,t))) + ∑ t : G, z (g,h*t) := by
        simpa only [b,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ] using ht
      exact htemp.trans (congrArg₂ (· + ·) hrho hshift)
    change A.ρ g (b h) - b (g*h) + b g = Fintype.card G • z (g,h)
    calc
      _ = (A.ρ g (b h) + b g) - b (g*h) := by abel
      _ = _ := by rw [← hsum]; abel

#print axioms card_nsmul_nativeH2_eq_zero

end CasselsFiniteH2AnnihilatorScratch
