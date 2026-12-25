/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.NilpotentNorm
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.ScalarMatrixNorm
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.PrimaryTensor
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.PrimaryMatrixNorm

/-!
# Lifting primary norms

For a primary-power quotient, a scalar norm condition at its residue
field lifts through the nilpotent ideal. Prime cyclic degree then lifts
that determinant condition to the actual matrix norm. The block diagonal
lift maps these matrices back into the full polynomial endomorphism ring.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Matrix Polynomial Module Algebra
open scoped TensorProduct
open TruthMines.Core.LinearAlgebra.CyclicModules TruthMines.Core.LinearAlgebra.CyclicModules.Primary
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Order
namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.PrimaryNorm
open TensorNorm
attribute [local instance] coeffInvPair coeffInvPairSymm

variable {F E : Type*} [Field F] [Field E] [CharZero F] [Algebra F E]
  [FiniteDimensional F E] [IsGalois F E]

/-- Lift the determinant norm from the residue polynomial algebra to
its primary-power quotient using the actual tensor determinant norm. -/
theorem primaryPower_norm_lift (p : F[X]) (k m : ℕ) (hk : 0 < k)
    (u : (AdjoinRoot (p^k))ˣ) (hu : u.val = AdjoinRoot.root (p^k))
    (h : ∃ y : (AdjoinRoot p ⊗[F] E)ˣ,
      Algebra.norm (AdjoinRoot p) y.val = (AdjoinRoot.root p)^m) :
    ∃ y : (AdjoinRoot (p^k) ⊗[F] E)ˣ,
      Algebra.norm (AdjoinRoot (p^k)) y.val = u.val^m := by
  classical
  let T := AdjoinRoot (p^k)
  let D := AdjoinRoot p
  let J₀ : Ideal F[X] := Ideal.span {p^k}
  let J : Ideal F[X] := Ideal.span {p}
  let I : Ideal T := J.map (Ideal.Quotient.mkₐ F J₀)
  have hI : IsNilpotent I := by
    refine ⟨k,?_⟩
    change (J.map (Ideal.Quotient.mk J₀))^k = 0
    dsimp only [J]
    rw [← Ideal.map_pow,Ideal.span_singleton_pow,Ideal.map_quotient_self]
    rfl
  have hle : J₀ ≤ J := Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self p hk.ne')
  let e : (T ⧸ I) ≃ₐ[F] D := DoubleQuot.quotQuotEquivQuotOfLEₐ F hle
  let g := Algebra.TensorProduct.congr (S:=F) e (AlgEquiv.refl : E ≃ₐ[F] E)
  have hnorm (x : (T ⧸ I) ⊗[F] E) : e (Algebra.norm (T ⧸ I) x) = Algebra.norm D (g x) := by
    apply e.symm.injective
    rw [e.symm_apply_apply]
    exact Algebra.norm_eq_of_equiv_equiv e.toRingEquiv g.toRingEquiv (by
      apply RingHom.ext
      intro a
      change e a ⊗ₜ[F] (1:E) = g (a ⊗ₜ[F] (1:E))
      dsimp only [g]
      rw [Algebra.TensorProduct.congr_apply,Algebra.TensorProduct.map_tmul]
      rfl) x
  have hroot : e (Ideal.Quotient.mk I u.val) = AdjoinRoot.root p := by rw [hu]; rfl
  have hd : IsUnit (Fintype.card Gal(E/F) : T) := by
    have hz : (Fintype.card Gal(E/F) : F) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simpa only [map_natCast] using (IsUnit.mk0 _ hz).map (algebraMap F T)
  obtain ⟨y,hy⟩ := h
  let y' := Units.map g.symm.toMonoidHom y
  have hy' : Algebra.norm (T ⧸ I) y'.val = Ideal.Quotient.mk I (u^m).val := by
    apply e.injective
    rw [hnorm,Units.val_pow_eq_pow_val,map_pow,map_pow,hroot]
    exact (congrArg (Algebra.norm D) (g.apply_symm_apply y.val)).trans hy
  obtain ⟨z,hz⟩ := norm_lift_nilpotent F E T I hI hd (u^m) ⟨y',hy'⟩
  exact ⟨z,hz.trans (Units.val_pow_eq_pow_val _ _)⟩

omit [CharZero F] [FiniteDimensional F E] [IsGalois F E] in
/-- Transport the actual scalar-matrix norm to a polynomial quotient over
the extension, using the canonical tensor equivalence and exact root. -/
theorem tensor_to_quotient_norm (q : F[X]) (q' : E[X]) (hq : q.map (algebraMap F E) = q')
    (σ : Gal(E/F)) (hfix : q'.map σ.toRingHom = q') (m : ℕ)
    (u : (AdjoinRoot q)ˣ) (hu : u.val = AdjoinRoot.root q)
    (a : GeneralLinearGroup (Fin m) (AdjoinRoot q ⊗[F] E))
    (ha : twistedNorm (tensorMatrixAut F E (AdjoinRoot q) σ m) (orderOf σ) a =
      GeneralLinearGroup.map (algebraMap (AdjoinRoot q) (AdjoinRoot q ⊗[F] E))
        (GeneralLinearGroup.scalar (Fin m) u)) :
    ∃ b : GeneralLinearGroup (Fin m) (Block q'),
      (twistedNorm (Units.mapEquiv (quotientAut σ.toRingEquiv q' hfix).mapMatrix.toMulEquiv)
        (orderOf σ) b).val = Matrix.scalar (Fin m) (Ideal.Quotient.mk _ (X : E[X])) := by
  subst q'
  let g := rootBaseChange (E:=E) q
  let f := GeneralLinearGroup.map (n:=Fin m) g.toRingHom
  have hi (x : GeneralLinearGroup (Fin m) (AdjoinRoot q ⊗[F] E)) :
      f (tensorMatrixAut F E (AdjoinRoot q) σ m x) =
        (Units.mapEquiv (quotientAut σ.toRingEquiv _ hfix).mapMatrix.toMulEquiv) (f x) := by
    apply Units.ext
    ext i j
    exact rootBaseChange_galois q σ (x i j)
  refine ⟨f a,?_⟩
  have hn := twistedNorm_map_intertwining f _ _ hi (orderOf σ) a
  have hx := congrArg (fun x : GeneralLinearGroup (Fin m) (AdjoinRoot (q.map (algebraMap F E))) => x.val)
    (hn.symm.trans (congrArg f ha))
  refine hx.trans ?_
  change (GeneralLinearGroup.map g.toRingHom _).val = _
  rw [TruthMines.Core.LinearAlgebra.GeneralLinear.Gn.map_scalar,
    TruthMines.Core.LinearAlgebra.GeneralLinear.Gn.map_scalar]
  change Matrix.scalar (Fin m) (g (u.val ⊗ₜ[F] (1:E))) = _
  rw [hu,rootBaseChange_root]
  rfl

/-- The scalar-matrix primary-power norm criterion for a genuine irreducible
factor in a prime-degree cyclic extension. -/
theorem primaryPower_matrix_norm (p : F[X]) (k m : ℕ) (hk : 0 < k)
    [Nontrivial (AdjoinRoot (p^k))]
    (u : (AdjoinRoot (p^k))ˣ) (hu : u.val = AdjoinRoot.root (p^k))
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤) (hd : (Module.finrank F E).Prime)
    (hfix : ((p.map (algebraMap F E))^k).map σ.toRingHom = (p.map (algebraMap F E))^k)
    (h : ∃ y : (AdjoinRoot p ⊗[F] E)ˣ,
      Algebra.norm (AdjoinRoot p) y.val = (AdjoinRoot.root p)^m) :
    ∃ b : GeneralLinearGroup (Fin m) (Block ((p.map (algebraMap F E))^k)),
      (twistedNorm (Units.mapEquiv (quotientAut σ.toRingEquiv _ hfix).mapMatrix.toMulEquiv)
        (orderOf σ) b).val = Matrix.scalar (Fin m) (Ideal.Quotient.mk _ (X : E[X])) := by
  obtain ⟨y,hy⟩ := primaryPower_norm_lift p k m hk u hu h
  have hy' : u^m ∈ (Units.map (Algebra.norm (AdjoinRoot (p^k))) :
      (AdjoinRoot (p^k) ⊗[F] E)ˣ →* (AdjoinRoot (p^k))ˣ).range :=
    ⟨y,Units.ext hy⟩
  obtain ⟨a,ha⟩ := (tensorScalar_exact_norm_iff F E (AdjoinRoot (p^k)) σ hσ hd m u).mpr hy'
  exact tensor_to_quotient_norm (p^k) ((p.map (algebraMap F E))^k)
    (Polynomial.map_pow _ _) σ hfix m u hu a ha

section BlockProduct
variable {β : Type*} [Fintype β] [DecidableEq β]
variable (p : β → E[X]) (k m : β → ℕ)
variable (σ : Gal(E/F)) (hpoly : ∀ b,(p b).map (σ.toRingEquiv : E →+* E) = p b)

omit [CharZero F] [FiniteDimensional F E] [IsGalois F E] [Fintype β] [DecidableEq β] in
/-- The native units of the product of primary block matrix rings lift
simultaneously to the whole endomorphism group. -/
theorem primaryNorm_of_blockNorms
    (h : ∀ b, ∃ a : GeneralLinearGroup (Fin (m b)) (Block (p b ^ k b)),
      (twistedNorm (Units.mapEquiv (quotientAut σ.toRingEquiv (p b^k b)
        (by rw [Polynomial.map_pow,hpoly])).mapMatrix.toMulEquiv) (orderOf σ) a).val =
        Matrix.scalar (Fin (m b)) (Ideal.Quotient.mk _ (X : E[X]))) :
    ∃ a : (Module.End E[X] (V p k m))ˣ,
      (twistedNorm (primaryEndAut p k m σ hpoly) (orderOf σ) a).val =
        Algebra.lsmul E[X] E[X] (V p k m) (X : E[X]) := by
  classical
  choose a ha using h
  let G (b : β) := GeneralLinearGroup (Fin (m b)) (Block (p b^k b))
  let θ (b : β) : MulAut (G b) := Units.mapEquiv (quotientAut σ.toRingEquiv (p b^k b)
    (by rw [Polynomial.map_pow,hpoly])).mapMatrix.toMulEquiv
  let ρ : MulAut ((b : β) → G b) := MulEquiv.piCongrRight θ
  let f : ((b : β) → G b) →* (Module.End E[X] (V p k m))ˣ :=
    (Units.map (blockDiagonalEndHom p k m).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom
  have hi (x : (b : β) → G b) : f (ρ x) = primaryEndAut p k m σ hpoly (f x) := by
    apply Units.ext
    change blockDiagonalEnd p k m (fun b => (x b).val.map
      (quotientAut σ.toRingEquiv (p b^k b) (by rw [Polynomial.map_pow,hpoly])).toRingHom) = _
    exact (blockDiagonalEnd_coefficients p k m σ.toRingEquiv hpoly (fun b => (x b).val)).symm
  refine ⟨f a,?_⟩
  have hn := twistedNorm_map_intertwining f ρ (primaryEndAut p k m σ hpoly) hi (orderOf σ) a
  rw [← hn]
  change blockDiagonalEnd p k m (fun b => ((twistedNorm ρ (orderOf σ) a) b).val) = _
  have he (b : β) : (twistedNorm ρ (orderOf σ) a) b = twistedNorm (θ b) (orderOf σ) (a b) :=
    twistedNorm_map_intertwining (Pi.evalMonoidHom G b) ρ (θ b) (fun _ => rfl) _ _
  have hh : (fun b => ((twistedNorm ρ (orderOf σ) a) b).val) =
      fun b => Matrix.scalar (Fin (m b)) (Ideal.Quotient.mk _ (X : E[X])) := by
    funext b
    rw [he,ha]
  rw [hh,blockDiagonalEnd_X]
end BlockProduct
end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.PrimaryNorm
