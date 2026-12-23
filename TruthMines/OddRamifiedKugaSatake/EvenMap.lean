module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv

/-!
# The even Clifford functor on quadratic isometries

The even algebra maps are obtained from the bilinear universal
property. We relate them to the underlying Clifford algebra maps
to allow calculations with products containing odd elements.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace Spin

open CliffordAlgebra

variable {K V W : Type*} [CommRing K] [AddCommGroup V] [AddCommGroup W]
  [Module K V] [Module K W] {q : QuadraticForm K V} {r : QuadraticForm K W}

/-- Apply an isometry to each vector in an even Clifford product. -/
def evenMap (f : q →qᵢ r) : even q →ₐ[K] even r :=
  even.lift q {
    bilin := (even.ι r).bilin.compl₁₂ f.toLinearMap f.toLinearMap
    contract := fun v => by
      change (even.ι r).bilin (f v) (f v) = _
      rw [EvenHom.contract, f.map_app]
    contract_mid := fun x y z => by
      change (even.ι r).bilin (f x) (f y) * (even.ι r).bilin (f y) (f z) =
        q y • (even.ι r).bilin (f x) (f z)
      rw [EvenHom.contract_mid, f.map_app] }

@[simp] theorem evenMap_ι (f : q →qᵢ r) (x y : V) :
    evenMap f ((even.ι q).bilin x y) = (even.ι r).bilin (f x) (f y) :=
  even.lift_ι _ _ x y

theorem evenMap_inverse (e : q.IsometryEquiv r) :
    (evenMap e.symm.toIsometry).comp (evenMap e.toIsometry) = AlgHom.id K _ := by
  ext x y : 4
  change evenMap e.symm.toIsometry (evenMap e.toIsometry ((even.ι q).bilin x y)) =
    (even.ι q).bilin x y
  rw [evenMap_ι, evenMap_ι]
  change (even.ι q).bilin (e.symm (e x)) (e.symm (e y)) = _
  simp

/-- The induced algebra isomorphism of the even subalgebras. -/
def evenEquiv (e : q.IsometryEquiv r) : even q ≃ₐ[K] even r :=
  AlgEquiv.ofAlgHom (evenMap e.toIsometry) (evenMap e.symm.toIsometry)
    (evenMap_inverse e.symm) (evenMap_inverse e)

@[simp] theorem evenEquiv_ι (e : q.IsometryEquiv r) (x y : V) :
    evenEquiv e ((even.ι q).bilin x y) = (even.ι r).bilin (e x) (e y) :=
  evenMap_ι e.toIsometry x y

theorem evenMap_val (f : q →qᵢ r) (a : even q) :
    (evenMap f a : CliffordAlgebra r) = CliffordAlgebra.map f a := by
  have h : (even r).val.comp (evenMap f) =
      (CliffordAlgebra.map f).comp (even q).val := by
    ext x y : 4
    change (evenMap f ((even.ι q).bilin x y) : CliffordAlgebra r) =
      CliffordAlgebra.map f (ι q x * ι q y)
    rw [evenMap_ι]
    change ι r (f x) * ι r (f y) = CliffordAlgebra.map f (ι q x * ι q y)
    rw [map_mul, map_apply_ι, map_apply_ι]
  exact DFunLike.congr_fun h a

@[simp] theorem evenEquiv_val (e : q.IsometryEquiv r) (a : even q) :
    (evenEquiv e a : CliffordAlgebra r) = equivOfIsometry e a :=
  evenMap_val e.toIsometry a

end Spin

end TruthMines.OddRamifiedKugaSatake
