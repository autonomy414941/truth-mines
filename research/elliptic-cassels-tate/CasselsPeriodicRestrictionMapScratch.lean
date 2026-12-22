import CasselsPeriodicRestrictionScratch
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

open CategoryTheory Finset Rep

set_option autoImplicit false
noncomputable section
namespace CasselsPeriodicRestrictionMapScratch

variable {H G : Type} [Group H] [Group G]

/-- The even-degree component of the standard comparison between
the cyclic regular resolutions. -/
def evenComponent (f : H →* G) :
    leftRegular ℤ H ⟶ res f (leftRegular ℤ G) :=
  leftRegularHom _ (MonoidAlgebra.single (1 : G) (1 : ℤ))

/-- The odd-degree component: the regular generator maps to the sum
of the powers of the ambient generator over a coset interval. -/
def oddComponent (f : H →* G) (g : G) (d : ℕ) :
    leftRegular ℤ H ⟶ res f (leftRegular ℤ G) :=
  leftRegularHom _ (∑ i ∈ range d, MonoidAlgebra.single (g ^ i) (1 : ℤ))

theorem evenComponent_single (f : H →* G) (h : H) :
    (evenComponent f).hom (MonoidAlgebra.single h 1) =
      MonoidAlgebra.single (f h) (1 : ℤ) := by
  rw [evenComponent,leftRegularHom_hom_single,one_smul]
  change (leftRegular ℤ G).ρ (f h) (MonoidAlgebra.single 1 1) = _
  simp

theorem oddComponent_single (f : H →* G) (g : G) (d : ℕ) (h : H) :
    (oddComponent f g d).hom (MonoidAlgebra.single h 1) =
      ∑ i ∈ range d, MonoidAlgebra.single (f h * g ^ i) (1 : ℤ) := by
  rw [oddComponent,leftRegularHom_hom_single,one_smul]
  change (leftRegular ℤ G).ρ (f h) (∑ i ∈ range d, MonoidAlgebra.single (g ^ i) 1) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem hom_eq_at_regular_generator {A : Rep ℤ H}
    {P Q : leftRegular ℤ H ⟶ A}
    (he : P.hom (MonoidAlgebra.single 1 1) = Q.hom (MonoidAlgebra.single 1 1)) :
    P = Q := by
  apply (leftRegularHomEquiv A).injective
  have hP := leftRegularHomEquiv_symm_single (leftRegularHomEquiv A P) (1 : H)
  have hQ := leftRegularHomEquiv_symm_single (leftRegularHomEquiv A Q) (1 : H)
  rw [(leftRegularHomEquiv A).symm_apply_apply,map_one] at hP hQ
  exact hP.symm.trans (he.trans hQ)

private theorem comp_on_value {A B C : Rep ℤ H}
    (f : A ⟶ B) (g : B ⟶ C) (z : A) :
    (f ≫ g).hom z = g.hom (f.hom z) := rfl

private theorem res_map_on_value {A B : Rep ℤ G} (f : H →* G) (a : A ⟶ B) (z : res f A) :
    ((resFunctor f).map a).hom z = a.hom z := rfl

section CommGroup

variable {H' G' : Type} [CommGroup H'] [CommGroup G']

private theorem gen_diff_on_value (A : Rep ℤ G') (g : G') (x : A) :
    (Rep.applyAsHom A g - 𝟙 A).hom x = A.ρ g x - x := rfl

/-- The degree-one differential square between regular cyclic resolutions.
The norm square and the comparison with bar restriction are separate. -/
theorem odd_differential_commutes (f : H' →* G') (h : H') (g : G') (d : ℕ)
    (he : f h = g ^ d) :
    oddComponent f g d ≫ (resFunctor f).map (Rep.applyAsHom (leftRegular ℤ G') g - 𝟙 _) =
      (Rep.applyAsHom (leftRegular ℤ H') h - 𝟙 _) ≫ evenComponent f := by
  apply hom_eq_at_regular_generator
  let p := (∑ i ∈ range d, MonoidAlgebra.single (g ^ i) (1 : ℤ))
  have hStart : (leftRegular ℤ H').ρ h (MonoidAlgebra.single 1 1) =
      MonoidAlgebra.single h 1 := by simp
  rw [comp_on_value,comp_on_value,res_map_on_value,gen_diff_on_value,gen_diff_on_value,
    oddComponent_single]
  simp only [map_one,one_mul,map_sub,hStart]
  have hComp := congrArg₂ (fun x y : MonoidAlgebra ℤ G' => x - y)
    (evenComponent_single f h) (evenComponent_single f (1 : H'))
  rw [map_one] at hComp
  refine Eq.trans ?_ hComp.symm
  change (leftRegular ℤ G').ρ g p - p =
    MonoidAlgebra.single (f h) 1 - MonoidAlgebra.single 1 1
  have hAction : (leftRegular ℤ G').ρ g p = MonoidAlgebra.single g 1 * p := by
    dsimp only [p]
    rw [map_sum,mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Representation.ofMulAction_single,MonoidAlgebra.single_mul_single]
  let x : MonoidAlgebra ℤ G' := MonoidAlgebra.of ℤ G' g
  have hp : p = ∑ i ∈ range d, x ^ i := by
    apply Finset.sum_congr rfl
    intro i _
    exact map_pow (MonoidAlgebra.of ℤ G') g i
  rw [hAction,hp,he]
  change x * (∑ i ∈ range d, x ^ i) - (∑ i ∈ range d, x ^ i) =
    MonoidAlgebra.single (g ^ d) 1 - 1
  calc
    _ = (x - 1) * (∑ i ∈ range d, x ^ i) := by rw [sub_mul,one_mul]
    _ = x ^ d - 1 := mul_geom_sum x d
    _ = _ := congrArg (fun y : MonoidAlgebra ℤ G' => y - 1)
      ((MonoidAlgebra.of ℤ G').map_pow g d).symm

private theorem regular_norm_on_one (Q : Type) [CommGroup Q] [Fintype Q] :
    (Rep.norm (leftRegular ℤ Q)).asHom.hom (MonoidAlgebra.single 1 1) =
      ∑ s : Q, MonoidAlgebra.single s (1 : ℤ) := by
  rw [Rep.norm_apply,Representation.norm,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro s _
  simp

/-- The other differential square, with the two regular norms written
in their cyclic generator enumerations. -/
theorem even_norm_differential_commutes (f : H' →* G') (g : G') (d n : ℕ)
    [Fintype G'] [Fintype H']
    (hH : (∑ s : H', MonoidAlgebra.single (f s) (1 : ℤ)) =
      ∑ j ∈ range n, ((MonoidAlgebra.of ℤ G' g) ^ d) ^ j)
    (hG : (∑ s : G', MonoidAlgebra.single s (1 : ℤ)) =
      ∑ t ∈ range (d*n), (MonoidAlgebra.of ℤ G' g) ^ t) :
    evenComponent f ≫ (resFunctor f).map (Rep.norm (leftRegular ℤ G')).asHom =
      (Rep.norm (leftRegular ℤ H')).asHom ≫ oddComponent f g d := by
  apply hom_eq_at_regular_generator
  rw [comp_on_value,comp_on_value,res_map_on_value,evenComponent_single f 1,map_one,
    regular_norm_on_one,regular_norm_on_one,map_sum]
  let x : MonoidAlgebra ℤ G' := MonoidAlgebra.of ℤ G' g
  let p := ∑ i ∈ range d, MonoidAlgebra.single (g ^ i) (1 : ℤ)
  have hp : p = ∑ i ∈ range d, x ^ i := by
    apply Finset.sum_congr rfl
    intro i _
    exact map_pow (MonoidAlgebra.of ℤ G') g i
  have hs : (∑ s : H', (oddComponent f g d).hom (MonoidAlgebra.single s 1)) =
      (∑ s : H', MonoidAlgebra.single (f s) 1) * p := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [oddComponent_single]
    dsimp only [p]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [MonoidAlgebra.single_mul_single]
  rw [hs,hH,hG,hp]
  exact (CasselsPeriodicRestrictionScratch.norm_blocks x d n).symm

end CommGroup

#print axioms evenComponent_single
#print axioms oddComponent_single
#print axioms odd_differential_commutes
#print axioms even_norm_differential_commutes

end CasselsPeriodicRestrictionMapScratch
