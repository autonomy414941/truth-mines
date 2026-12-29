module

public import TruthMines.Results.GenericCayleyOrderTwo.GraphRing

/-! The exact Schur cokernel isomorphism on degree-zero divisors. -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.GenericCayleyOrderTwo

open scoped Classical BigOperators Matrix
open AddMonoidAlgebra

variable {R : Type*} [CommRing R]

abbrev AugZero (R : Type*) [CommRing R] (d : ℕ) :=
  (augment : BRing R d →+* R).toAddMonoidHom.ker

def ringIntoAugZero {d : ℕ} (a : BRing R d) (ha : augment a=0) :
    BRing R d →+ AugZero R d where
  toFun x := ⟨a*x,by change augment (a*x)=0; rw [map_mul,ha,zero_mul]⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by apply Subtype.ext; simp [mul_add]

abbrev AugCokernel {d : ℕ} (a : BRing R d) (ha : augment a=0) :=
  AugZero R d ⧸ (ringIntoAugZero a ha).range

def coeffDegreeEquiv (R : Type*) [CommRing R] (d : ℕ) :
    AugZero R d ≃+ DegreeZero R d :=
  { toEquiv := by
      apply Equiv.subtypeEquiv (coeffCoordinates (R := R) (G := Vertex d)).toEquiv
      intro a
      change augment a=0 ↔ (∑ v, coeffCoordinates a v)=0
      rw [augment_sum]
      simp
    map_add' := fun x y => by
      apply Subtype.ext
      exact map_add (coeffCoordinates (R := R) (G := Vertex d)) x.val y.val }

theorem lapAug_range_map {d : ℕ} (w : Vertex d → ℕ) :
    (ringIntoAugZero (ringLaplacian R w) (ringLaplacian_aug w)).range.map
      (coeffDegreeEquiv R d).toAddMonoidHom = (lapIntoDegreeZero R w).range := by
  ext y
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    refine ⟨coeffCoordinates x,?_⟩
    apply Subtype.ext
    change laplacian R w *ᵥ coeffCoordinates x = coeffCoordinates (ringLaplacian R w*x)
    rw [convolutionMatrix_action,convolutionMatrix_laplacian]
  · rintro ⟨x,rfl⟩
    refine ⟨ringIntoAugZero (ringLaplacian R w) (ringLaplacian_aug w)
      (coeffCoordinates.symm x), ⟨_,rfl⟩,?_⟩
    apply Subtype.ext
    change coeffCoordinates (ringLaplacian R w*coeffCoordinates.symm x) =
      laplacian R w *ᵥ x
    rw [convolutionMatrix_action,convolutionMatrix_laplacian,LinearEquiv.apply_symm_apply]

def augCokernel_laplacian {d : ℕ} (w : Vertex d → ℕ) :
    AugCokernel (ringLaplacian R w) (ringLaplacian_aug w) ≃+ CriticalCokernel R w :=
  QuotientAddGroup.congr _ _ (coeffDegreeEquiv R d) (lapAug_range_map w)

theorem ringLaplacian_twice {d : ℕ} (w : Vertex d → ℕ) :
    ringLaplacian R (fun v => 2*w v) = 2*ringLaplacian R w := by
  simp only [ringLaplacian,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [show (2 : BRing R d)=single 0 (2:R) from AddMonoidAlgebra.natCast_def (R:=R) (M:=Vertex d) 2,
    mul_sub,single_mul_single,single_mul_single]
  simp [Nat.cast_mul]

/-- The same Schur map restricted to degree-zero divisors. The source
and target are the actual augmentation-zero quotients, not just
abstract groups of equal order. -/
def pivotAugCokernel {d : ℕ}
    (e : Vertex (d+1) ≃ₗ[ZMod 2] ZMod 2 × Vertex d)
    (a : BRing R (d+1)) (ha : augment a=0) (U : BRing R d) (v : (BRing R d)ˣ)
    (hcoords : binaryCoordinates R e a=(U,(v : BRing R d))) :
    AugCokernel a ha ≃+ AugCokernel (2*U-U*U*(↑v⁻¹ : BRing R d))
      (by have hU : augment U=0 := by
            rw [← show (binaryCoordinates R e a).1=U from congrArg Prod.fst hcoords,augment_first,ha]
          simp [hU]) := by
  let S := BRing R d
  let T : S := 2*U-U*U*(↑v⁻¹ : S)
  let E := binaryCoordinates R e
  have hU : augment U=0 := by
    rw [← show (E a).1=U from congrArg Prod.fst hcoords,augment_first,ha]
  have hT : augment T=0 := by simp [T,hU]
  let q := QuotientAddGroup.mk' (ringIntoAugZero T hT).range
  let ψ : AugZero R (d+1) →+ AugZero R d :=
    { toFun x := ⟨(E x.val).1-U*(↑v⁻¹ : S)*(E x.val).2,by
        change augment ((E x.val).1-U*(↑v⁻¹ : S)*(E x.val).2)=0
        rw [map_sub,augment_first]
        simp [hU,show augment x.val=0 from x.property]⟩
      map_zero' := by apply Subtype.ext; simp [E]
      map_add' := fun p t => by apply Subtype.ext; simp [E,mul_add]; abel }
  let F := q.comp ψ
  have hf (x : AugZero R (d+1)) : F x=q (ψ x) := rfl
  have hv : (↑v⁻¹ : S)*(v:S)=1 := Units.inv_mul v
  have hv' : (v:S)*(↑v⁻¹ : S)=1 := Units.mul_inv v
  have hsurj : Function.Surjective F := by
    intro z
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective _ z
    let x : AugZero R (d+1) := ⟨E.symm (y.val,0),by
      change augment (E.symm (y.val,0))=0
      rw [← augment_first e (E.symm (y.val,0)),LinearEquiv.apply_symm_apply]
      exact y.property⟩
    refine ⟨x,?_⟩
    rw [hf]
    congr
    apply Subtype.ext
    change (E (E.symm (y.val,0))).1-U*(↑v⁻¹ : S)*(E (E.symm (y.val,0))).2=y.val
    rw [LinearEquiv.apply_symm_apply]
    simp
  have hker : F.ker = (ringIntoAugZero a ha).range := by
    ext x
    constructor
    · intro hx
      change F x=0 at hx
      rw [hf] at hx
      obtain ⟨b,hb⟩ := (QuotientAddGroup.eq_zero_iff _).mp hx
      let c := (↑v⁻¹ : S)*((E x.val).2-(U-2*(v:S))*b)
      let z := E.symm (c,b)
      refine ⟨z,?_⟩
      apply Subtype.ext
      change a*z=x.val
      apply E.injective
      change binaryCoordinates R e (a*z) = E x.val
      rw [binaryCoordinates_mul,hcoords,show binaryCoordinates R e z=(c,b) from LinearEquiv.apply_symm_apply _ _]
      apply Prod.ext
      · change U*c=(E x.val).1
        have hb' := congrArg Subtype.val hb
        change T*b=(E x.val).1-U*(↑v⁻¹ : S)*(E x.val).2 at hb'
        calc
          _ = U*(↑v⁻¹ : S)*(E x.val).2 - U*(↑v⁻¹ : S)*U*b +
            2*U*b*((↑v⁻¹ : S)*(v:S)) := by simp only [c]; ring
          _ = U*(↑v⁻¹ : S)*(E x.val).2+T*b := by rw [hv]; simp only [T]; ring
          _ = _ := by rw [hb']; ring
      · change (v:S)*c+(U-2*(v:S))*b=(E x.val).2
        change (v:S)*((↑v⁻¹ : S)*((E x.val).2-(U-2*(v:S))*b))+
          (U-2*(v:S))*b=(E x.val).2
        rw [← mul_assoc,hv',one_mul,sub_add_cancel]
    · rintro ⟨z,rfl⟩
      change F (ringIntoAugZero a ha z)=0
      rw [hf]
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      refine ⟨(E z).2,?_⟩
      apply Subtype.ext
      change T*(E z).2 = (binaryCoordinates R e (a*z)).1-U*(↑v⁻¹ : S)*
        (binaryCoordinates R e (a*z)).2
      rw [binaryCoordinates_mul,hcoords]
      change T*(E z).2 =
        U*(E z).1-U*(↑v⁻¹ : S)*((v:S)*(E z).1+(U-2*(v:S))*(E z).2)
      calc
        _ = U*(E z).1*(1-(↑v⁻¹ : S)*(v:S)) +
          (2*U*((↑v⁻¹ : S)*(v:S))-U*U*(↑v⁻¹ : S))*(E z).2 := by
            rw [hv]; simp only [T]; ring
        _ = _ := by ring
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective F hsurj)

end TruthMines.Results.GenericCayleyOrderTwo
