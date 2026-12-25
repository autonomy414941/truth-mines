/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.AdjointDeterminant
public import TruthMines.Core.LinearAlgebra.Matrix.RegularCentralizer

/-!
# The fixed Lie algebra and the twisted Weyl discriminant

For an exact regular rational norm, the fixed subspace of the true
semilinear adjoint consists precisely of the scalar extensions of the
ordinary rational centralizer Lie algebra. Thus the actual quotient
adjoint determinant acquires exactly the cyclic degree factor.
-/

@[expose] public section
noncomputable section

open Matrix Module
open TruthMines.Core.LinearAlgebra.Matrix.RegularCentralizer

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

variable {F : Type*} [Field F] {n : ℕ}
local notation "B" => GeneralLinearGroup (Fin n) F
local notation "M" => Matrix (Fin n) (Fin n) F

/-- The actual rational torus Lie algebra, the fixed space of its
ordinary adjoint in the native matrix space. -/
abbrev lieTorus (u : B) : Submodule F M := (matrixAdjoint u).eigenspace 1

theorem mem_lieTorus_iff (u : B) (X : M) : X ∈ lieTorus u ↔ Commute X u.val := by
  rw [Module.End.mem_eigenspace_iff,one_smul,matrixAdjoint_apply]
  constructor
  · intro h
    change X*u.val = u.val*X
    calc
      X*u.val = (u.val*X*u⁻¹.val)*u.val := congrArg (· * u.val) h.symm
      _ = u.val*X := by rw [Matrix.mul_assoc,Units.inv_mul,mul_one]
  · intro h
    rw [← h.eq,Matrix.mul_assoc,Units.mul_inv,mul_one]

theorem matrixAdjoint_fixes_lieTorus (u : B) (X : M) (h : X ∈ lieTorus u) :
    matrixAdjoint u X = X := by
  rw [Module.End.mem_eigenspace_iff,one_smul] at h
  exact h

/-- The ordinary Weyl discriminant, before taking the local module,
on the genuine Lie-algebra quotient. -/
def ordinaryWeylDiscriminant (u : B) : F :=
  (LinearMap.id - quotientOfFixed (matrixAdjoint u) (lieTorus u)
    (matrixAdjoint_fixes_lieTorus u)).det

/-- The true ordinary discriminant of any regular semisimple invertible
matrix is nonzero. The quotient kernel vanishes by the regular
centralizer's trivial intersection with the commutator image. -/
theorem ordinaryWeylDiscriminant_ne_zero (u : B) (hu : u.val.charpoly.Separable) :
    ordinaryWeylDiscriminant u ≠ 0 := by
  let K := lieTorus u
  let L := LinearMap.id - quotientOfFixed (matrixAdjoint u) K (matrixAdjoint_fixes_lieTorus u)
  have hker : L.ker = ⊥ := by
    apply bot_unique
    intro q hq
    change q = 0
    obtain ⟨Y,rfl⟩ := K.mkQ_surjective q
    have he : K.mkQ (Y - matrixAdjoint u Y) = 0 := by
      change L (K.mkQ Y) = 0 at hq
      simpa [L,quotientOfFixed,map_sub] using hq
    have hy : Y - matrixAdjoint u Y ∈ K := by
      rw [← Submodule.ker_mkQ K,LinearMap.mem_ker]
      exact he
    let X := Y - matrixAdjoint u Y
    have hc : Commute X u.val := (mem_lieTorus_iff _ _).mp hy
    have hc' : Commute (X*u.val) u.val := by
      change (X*u.val)*u.val = u.val*(X*u.val)
      rw [← Matrix.mul_assoc u.val X u.val,← hc.eq]
    have hz := commuting_matrix_eq_zero_of_commutator u.val (X*u.val) Y hu hc' (by
      unfold X
      rw [Matrix.sub_mul,matrixAdjoint_apply,Matrix.mul_assoc (u.val*Y),Units.inv_mul,mul_one])
    have hz' := congrArg (fun z : M => z*u⁻¹.val) hz
    have hX : X=0 := by simpa [Matrix.mul_assoc,Units.mul_inv] using hz'
    have hY : Y ∈ K := by
      rw [Module.End.mem_eigenspace_iff,one_smul]
      exact (sub_eq_zero.mp hX).symm
    exact (LinearMap.mem_ker.mp (show Y ∈ K.mkQ.ker by rw [Submodule.ker_mkQ]; exact hY))
  change L.det ≠ 0
  intro h
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) hker

variable {E : Type*} [Field E] [Algebra F E]
local notation "G" => GeneralLinearGroup (Fin n) E
local notation "ME" => Matrix (Fin n) (Fin n) E
local notation "φ" => GeneralLinearGroup.map (algebraMap F E)

/-- The actual fixed Lie algebra of twisted conjugation. -/
abbrev twistedLieTorus (σ : Gal(E/F)) (δ : G) : Submodule F ME :=
  (twistedAdjoint σ δ).eigenspace 1

theorem twistedAdjoint_fixes_lieTorus (σ : Gal(E/F)) (δ : G) (X : ME)
    (h : X ∈ twistedLieTorus σ δ) : twistedAdjoint σ δ X = X := by
  rw [Module.End.mem_eigenspace_iff,one_smul] at h
  exact h

/-- The actual twisted quotient discriminant, before taking the module. -/
def twistedWeylDiscriminant (σ : Gal(E/F)) (δ : G) : F :=
  (LinearMap.id - quotientOfFixed (twistedAdjoint σ δ) (twistedLieTorus σ δ)
    (twistedAdjoint_fixes_lieTorus σ δ)).det

/-- True entrywise scalar extension on the matrix Lie algebra. -/
def matrixScalarExtension : M →ₗ[F] ME where
  toFun X := X.map (algebraMap F E)
  map_add' X Y := by ext i j; exact map_add (algebraMap F E) (X i j) (Y i j)
  map_smul' a X := by
    ext i j
    change algebraMap F E (a * X i j) = a • algebraMap F E (X i j)
    rw [map_mul,Algebra.smul_def]

theorem matrixScalarExtension_injective : Function.Injective (matrixScalarExtension (F:=F) (E:=E) (n:=n)) :=
  Matrix.map_injective (algebraMap F E).injective

private theorem reg_base (u : B) (hu : u.val.charpoly.Separable) :
    (φ u).val.charpoly.Separable := by
  change (u.val.map (algebraMap F E)).charpoly.Separable
  rw [Matrix.charpoly_map]
  exact hu.map

private theorem commute_exactNorm {σ : Gal(E/F)} {δ : G} {u : B}
    (hu : u.val.charpoly.Separable) (hN : cyclicNorm σ n δ = φ u)
    {X : ME} (hX : Commute X (φ u).val) : Commute X δ.val :=
  commute_matrix_of_charpoly_separable _ _ _ (reg_base u hu) hX
    (congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.mp (mem_rationalNorm_centralizer hN)))

theorem scalarExtension_mem_twistedLieTorus (σ : Gal(E/F)) (δ : G) (u : B)
    (hu : u.val.charpoly.Separable) (hN : cyclicNorm σ n δ = φ u) (X : M)
    (hX : X ∈ lieTorus u) : matrixScalarExtension X ∈ twistedLieTorus σ δ := by
  have hc : Commute (matrixScalarExtension X) (φ u).val := by
    change Commute (X.map (algebraMap F E)) (u.val.map (algebraMap F E))
    change _ * _ = _ * _
    rw [← Matrix.map_mul,← Matrix.map_mul,(mem_lieTorus_iff u X).mp hX |>.eq]
  have hd := commute_exactNorm hu hN hc
  have hσ : (matrixScalarExtension X).map σ.toRingHom = matrixScalarExtension X := by
    ext i j
    exact σ.commutes (X i j)
  rw [Module.End.mem_eigenspace_iff,one_smul,twistedAdjoint_apply,hσ,← hd.eq,Matrix.mul_assoc,
    Units.mul_inv,mul_one]

variable [FiniteDimensional F E] [IsGalois F E]

theorem exists_scalarExtension_of_twistedLieTorus (σ : Gal(E/F))
    (hσ : Subgroup.zpowers σ = ⊤) (δ : G) (u : B) (hu : u.val.charpoly.Separable)
    (hN : cyclicNorm σ n δ = φ u) (X : ME) (hX : X ∈ twistedLieTorus σ δ) :
    ∃ Y : lieTorus u, matrixScalarExtension Y.val = X := by
  have hx := twistedAdjoint_fixes_lieTorus σ δ X hX
  have hp : ∀ k : ℕ, (twistedAdjoint σ δ ^ k) X = X := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ,Module.End.mul_apply,hx,ih]
  have he := hp (orderOf σ)
  rw [twistedAdjoint_cycle_exact σ δ u hN] at he
  have hc : Commute X (φ u).val :=
    (mem_lieTorus_iff _ _).mp (by rw [Module.End.mem_eigenspace_iff,one_smul,he])
  have hd := commute_exactNorm hu hN hc
  rw [twistedAdjoint_apply] at hx
  have hfix : X.map σ.toRingHom = X := by
    calc
      X.map σ.toRingHom = δ⁻¹.val * (δ.val * X.map σ.toRingHom * δ⁻¹.val) * δ.val := by
        simp [← Matrix.mul_assoc]
      _ = δ⁻¹.val * X * δ.val := by rw [hx]
      _ = X := by rw [Matrix.mul_assoc,hd.eq,← Matrix.mul_assoc,Units.inv_mul,one_mul]
  have hr (i j : Fin n) : X i j ∈ Set.range (algebraMap F E) :=
    fixed_in_base σ hσ (X i j) (congrArg (fun Y : ME => Y i j) hfix)
  choose a ha using hr
  let Y : M := fun i j => a i j
  have hY : matrixScalarExtension Y = X := Matrix.ext fun i j => ha i j
  have hy : Y ∈ lieTorus u := by
    apply (mem_lieTorus_iff _ _).mpr
    change Y*u.val = u.val*Y
    apply Matrix.map_injective (algebraMap F E).injective
    change (Y*u.val).map (algebraMap F E) = (u.val*Y).map (algebraMap F E)
    rw [Matrix.map_mul,Matrix.map_mul]
    exact (show Y.map (algebraMap F E) * (φ u).val =
      (φ u).val * Y.map (algebraMap F E) by change matrixScalarExtension Y * _ = _ * matrixScalarExtension Y; rw [hY,hc.eq])
  exact ⟨⟨Y,hy⟩,hY⟩

/-- Actual scalar extension is a fixed-field linear isomorphism from
the ordinary rational fixed Lie algebra to the twisted fixed Lie algebra
at an exact regular norm. -/
def exactNormLieEquiv (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤)
    (δ : G) (u : B) (hu : u.val.charpoly.Separable) (hN : cyclicNorm σ n δ = φ u) :
    lieTorus u ≃ₗ[F] twistedLieTorus σ δ := by
  let f : lieTorus u →ₗ[F] twistedLieTorus σ δ :=
    { toFun := fun X => ⟨matrixScalarExtension X.val,
        scalarExtension_mem_twistedLieTorus σ δ u hu hN X.val X.prop⟩
      map_add' := fun X Y => Subtype.ext (map_add _ _ _)
      map_smul' := fun a X => Subtype.ext (map_smul _ _ _) }
  apply LinearEquiv.ofBijective f
  constructor
  · intro X Y he
    exact Subtype.ext (matrixScalarExtension_injective (congrArg Subtype.val he))
  · intro X
    obtain ⟨Y,hY⟩ := exists_scalarExtension_of_twistedLieTorus σ hσ δ u hu hN X.val X.prop
    exact ⟨Y,Subtype.ext hY⟩

/-- The exact discriminant comparison for the actual twisted tangent
quotient. The degree factor cancels with the local torus norm Jacobian. -/
theorem twistedWeylDiscriminant_exact (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤)
    (δ : G) (u : B) (hu : u.val.charpoly.Separable) (hN : cyclicNorm σ n δ = φ u)
    [CharZero F] :
    twistedWeylDiscriminant σ δ =
      (orderOf σ : F)^Module.finrank F (lieTorus u) * ordinaryWeylDiscriminant u := by
  have hd := (exactNormLieEquiv σ hσ δ u hu hN).finrank_eq
  have he := det_quotient_cyclic_degree (twistedAdjoint σ δ) (matrixAdjoint u)
    (twistedLieTorus σ δ) (lieTorus u) (twistedAdjoint_fixes_lieTorus σ δ)
    (matrixAdjoint_fixes_lieTorus u) hd.symm (orderOf σ) (twistedAdjoint_det_identity σ hσ δ u hN)
  simpa only [twistedWeylDiscriminant,ordinaryWeylDiscriminant,hd.symm] using he

/-- Nonvanishing of the actual twisted quotient discriminant at any
regular exact rational norm in characteristic zero. -/
theorem twistedWeylDiscriminant_ne_zero (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤)
    (δ : G) (u : B) (hu : u.val.charpoly.Separable) (hN : cyclicNorm σ n δ = φ u)
    [CharZero F] : twistedWeylDiscriminant σ δ ≠ 0 := by
  rw [twistedWeylDiscriminant_exact σ hσ δ u hu hN]
  exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (orderOf_pos σ).ne'))
    (ordinaryWeylDiscriminant_ne_zero u hu)

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
