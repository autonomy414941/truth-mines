module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv

/-!
# The prescribed Kuga–Satake tensor on the rational even Clifford algebra

We use right multiplication by a fixed auxiliary vector. The correction for an
isometry and a change of auxiliary is a single even right multiplication.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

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

namespace Spin

open CliffordAlgebra

variable {K V W : Type*} [Field K] [AddCommGroup V] [AddCommGroup W]
  [Module K V] [Module K W] {q : QuadraticForm K V} {r : QuadraticForm K W}

theorem sandwich_even (x e : V) (c : even q) : ι q x * c.val * ι q e ∈ even q := by
  have hc : c.val ∈ evenOdd q 0 := c.property
  have h := SetLike.mul_mem_graded
    (SetLike.mul_mem_graded (ι_mem_evenOdd_one q x) hc) (ι_mem_evenOdd_one q e)
  rw [show (1 : ZMod 2) + 0 + 1 = 0 by decide] at h
  exact h

/-- The standard tensor sends x to the endomorphism c ↦ x c e of C⁺. -/
def kappa (q : QuadraticForm K V) (e : V) : V →ₗ[K] Module.End K (even q) :=
  LinearMap.mk₂ K (fun x c => (⟨ι q x * c.val * ι q e, sandwich_even x e c⟩ : even q))
    (fun x y c => by
      apply Subtype.ext
      simp [add_mul])
    (fun a x c => by
      apply Subtype.ext
      simp)
    (fun x c d => by
      apply Subtype.ext
      simp [mul_add, add_mul])
    (fun a x c => by
      apply Subtype.ext
      simp)

@[simp] theorem kappa_val (e x : V) (c : even q) :
    (kappa q e x c : CliffordAlgebra q) = ι q x * c.val * ι q e := rfl

/-- The right correction is the even element d⁻¹g(e). -/
def correction (g : q.IsometryEquiv r) (e : V) (d : W) : even r :=
  (r d)⁻¹ • (even.ι r).bilin d (g e)

theorem change_auxiliary (d y x : W) (hd : r d ≠ 0) (c : even r) :
    kappa r d x c * ((r d)⁻¹ • (even.ι r).bilin d y) = kappa r y x c := by
  apply Subtype.ext
  change ι r x * c.val * ι r d * ((r d)⁻¹ • (ι r d * ι r y)) =
    ι r x * c.val * ι r y
  rw [mul_smul_comm, mul_assoc (ι r x * c.val), ← mul_assoc (ι r d),
    ι_sq_scalar, ← Algebra.smul_def, mul_smul_comm, inv_smul_smul₀ hd]

theorem transport (g : q.IsometryEquiv r) (e x : V) (d : W) (hd : r d ≠ 0)
    (c : even q) :
    kappa q e x c = (evenEquiv g).symm
      (kappa r d (g x) (evenEquiv g c) * correction g e d) := by
  apply (evenEquiv g).injective
  rw [AlgEquiv.apply_symm_apply, correction, change_auxiliary d (g e) (g x) hd]
  apply Subtype.ext
  rw [evenEquiv_val, kappa_val, kappa_val, evenEquiv_val, map_mul, map_mul]
  simp only [equivOfIsometry_apply, map_apply_ι]
  rfl

theorem evenEquiv_symm (g : q.IsometryEquiv r) :
    evenEquiv g.symm = (evenEquiv g).symm := rfl

theorem natural (g : q.IsometryEquiv r) (e x : V) (c : even q) :
    evenEquiv g.symm (kappa r (g e) (g x) (evenEquiv g c)) = kappa q e x c := by
  rw [evenEquiv_symm]
  apply (evenEquiv g).injective
  rw [AlgEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [kappa_val, evenEquiv_val, evenEquiv_val, kappa_val, map_mul, map_mul]
  simp only [equivOfIsometry_apply, map_apply_ι]
  rfl

end Spin

end TruthMines.KugaSatakeContractions
