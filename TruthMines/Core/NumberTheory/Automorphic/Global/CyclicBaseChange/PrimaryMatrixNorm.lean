/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.Matrix.CentralizerEnd
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.PrimaryNorm

/-!
# The actual primary matrix norm

The canonical grouped power-basis realization intertwines the full
matrix centralizer with polynomial endomorphisms and their Galois
coefficient action. This is the bridge between the determinants of
primary residue blocks and the original general linear group.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Matrix Polynomial Module
open TruthMines.Core.LinearAlgebra.CyclicModules TruthMines.Core.LinearAlgebra.CyclicModules.Primary
open TruthMines.Core.NumberTheory.Automorphic.Shintani
namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.PrimaryNorm
attribute [local instance] coeffInvPair coeffInvPairSymm

variable {L β κ : Type*} [Field L] [Fintype β] [DecidableEq β]
  [Fintype κ] [DecidableEq κ]
variable (p : β → L[X]) (k m : β → ℕ)
abbrev primaryPolynomials (i : Σ b,Fin (m b)) := p i.1 ^ k i.1
abbrev primaryDegrees (i : Σ b,Fin (m b)) := (p i.1 ^ k i.1).natDegree
variable (e : (Σ i : Σ b,Fin (m b),Fin ((primaryDegrees p k m) i)) ≃ κ)
variable (hp : ∀ b,(p b).Monic)

abbrev primaryBlockMatrix := blockMatrix (primaryPolynomials p k m) (primaryDegrees p k m) e

def primaryModuleEquiv : MatrixModule (primaryBlockMatrix p k m e) ≃ₗ[L[X]] V p k m :=
  blockModuleEquiv (primaryPolynomials p k m) (primaryDegrees p k m) e (fun i => (hp i.1).pow (k i.1)) (fun _ => rfl)

def primaryCentralizerEquiv :
    Centralizer (primaryBlockMatrix p k m e) ≃+* Module.End L[X] (V p k m) :=
  (centralizerEndEquiv (primaryBlockMatrix p k m e)).trans
    (primaryModuleEquiv p k m e hp).conjRingEquiv

/-- The equivalence uses precisely the original matrix-vector action. -/
theorem primaryCentralizerEquiv_apply
    (a : Centralizer (primaryBlockMatrix p k m e)) (v : κ → L) :
    let g := primaryModuleEquiv p k m e hp
    let f := Module.AEval'.of (Matrix.toLin' (primaryBlockMatrix p k m e))
    primaryCentralizerEquiv p k m e hp a (g (f v)) = g (f (a.val *ᵥ v)) := by
  dsimp only
  change (primaryModuleEquiv p k m e hp).conj
      (centralizerEnd (primaryBlockMatrix p k m e) a) _ = _
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,centralizerEnd_apply]
  rfl

def primaryEndToMatrix : Module.End L[X] (V p k m) →+* Matrix κ κ L :=
  (Centralizer (primaryBlockMatrix p k m e)).val.toRingHom.comp
    (primaryCentralizerEquiv p k m e hp).symm.toRingHom

theorem primaryEndToMatrix_injective : Function.Injective (primaryEndToMatrix p k m e hp) :=
  Subtype.val_injective.comp (primaryCentralizerEquiv p k m e hp).symm.injective

theorem primaryEndToMatrix_X :
    primaryEndToMatrix p k m e hp (Algebra.lsmul L[X] L[X] (V p k m) (X : L[X])) =
      primaryBlockMatrix p k m e := by
  let A := primaryBlockMatrix p k m e
  let a : Centralizer A := ⟨A,(Subalgebra.mem_centralizer_iff L).mpr (by
    intro b hb; rw [Set.mem_singleton_iff.mp hb])⟩
  have h : primaryCentralizerEquiv p k m e hp a =
      Algebra.lsmul L[X] L[X] (V p k m) (X : L[X]) := by
    apply LinearMap.ext
    intro w
    let g := primaryModuleEquiv p k m e hp
    let f := Module.AEval'.of (Matrix.toLin' A)
    obtain ⟨v,rfl⟩ := g.surjective w
    obtain ⟨v,rfl⟩ := f.surjective v
    rw [primaryCentralizerEquiv_apply]
    change g (f (Matrix.toLin' A v)) = (X : L[X]) • g (f v)
    rw [← g.map_smul,Module.AEval'.X_smul_of]
  rw [← h]
  exact congrArg Subtype.val ((primaryCentralizerEquiv p k m e hp).symm_apply_apply a)

/-- Map units back to the original matrix group. -/
def primaryGL : (Module.End L[X] (V p k m))ˣ →* GeneralLinearGroup κ L :=
  Units.map (primaryEndToMatrix p k m e hp).toMonoidHom

theorem primaryGL_of_commute (a : GeneralLinearGroup κ L)
    (ha : Commute a.val (primaryBlockMatrix p k m e)) :
    ∃ u : (Module.End L[X] (V p k m))ˣ, primaryGL p k m e hp u = a := by
  let A := primaryBlockMatrix p k m e
  have mem (b : Matrix κ κ L) (h : Commute b A) : b ∈ Centralizer A :=
    (Subalgebra.mem_centralizer_iff L).mpr (by
      intro t ht; rw [Set.mem_singleton_iff.mp ht]; exact h.eq.symm)
  let v : (Centralizer A)ˣ :=
    ⟨⟨a.val,mem a.val ha⟩,⟨a.inv,mem a.inv (Commute.units_inv_left (u:=a) ha)⟩,
      Subtype.ext a.val_inv,Subtype.ext a.inv_val⟩
  refine ⟨Units.map (primaryCentralizerEquiv p k m e hp).toMonoidHom v, Units.ext ?_⟩
  exact congrArg Subtype.val ((primaryCentralizerEquiv p k m e hp).symm_apply_apply v.val)

include hp in
/-- The actual root of each nonempty primary block of an invertible
matrix is a unit in its primary-power quotient. -/
theorem primaryRoot_isUnit (u : GeneralLinearGroup κ L)
    (hu : u.val = primaryBlockMatrix p k m e) (b : β) (hm : 0 < m b) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {p b ^ k b}) (X : L[X])) := by
  have hcomm : Commute u.val (primaryBlockMatrix p k m e) := by rw [← hu]
  obtain ⟨a,ha⟩ := primaryGL_of_commute p k m e hp u hcomm
  have hval : a.val = Algebra.lsmul L[X] L[X] (V p k m) (X : L[X]) := by
    apply primaryEndToMatrix_injective p k m e hp
    rw [primaryEndToMatrix_X,← hu]
    exact congrArg Units.val ha
  let i : Σ b,Fin (m b) := ⟨b,⟨0,hm⟩⟩
  let v : V p k m := Pi.single i 1
  let x := a.inv v i
  have hh := congrArg (fun f : Module.End L[X] (V p k m) => f v i) a.val_inv
  change a.val (a.inv v) i = v i at hh
  have hv : v i = 1 := Pi.single_eq_same _ _
  rw [hval,hv] at hh
  change (Ideal.Quotient.mk _ (X : L[X])) * x = 1 at hh
  exact ⟨⟨_,x,hh,by rw [mul_comm]; exact hh⟩,rfl⟩

section Coefficients
variable (σ : L ≃+* L) (hpoly : ∀ b,(p b).map σ = p b)
variable (hn : ∀ b,p b ^ k b ≠ 1)

include hn in
private theorem primaryModuleEquiv_coefficients (v : κ → L) :
    let g := primaryModuleEquiv p k m e hp
    let f := Module.AEval'.of (Matrix.toLin' (primaryBlockMatrix p k m e))
    familyCoefficients p k m σ hpoly (g (f v)) = g (f (fun j => σ (v j))) := by
  dsimp only
  funext i
  exact blockModuleEquiv_coefficients (primaryPolynomials p k m) (primaryDegrees p k m) e (fun i => (hp i.1).pow (k i.1))
    (fun _ => rfl) (fun i => hn i.1) σ
    (fun i => by rw [Polynomial.map_pow,hpoly])
    (fun i => quotientAut σ ((primaryPolynomials p k m) i) (by rw [Polynomial.map_pow,hpoly]))
    (fun i t => quotientAut_mk σ ((primaryPolynomials p k m) i) _ t) v i

include hn in
/-- Coefficient action on the full endomorphism algebra is the original
entrywise matrix action, even for mixed primary lengths. -/
theorem primaryEndToMatrix_coefficients (a : Module.End L[X] (V p k m)) :
    primaryEndToMatrix p k m e hp ((familyCoefficients p k m σ hpoly).conj a) =
      (primaryEndToMatrix p k m e hp a).map σ.toRingHom := by
  let A := primaryBlockMatrix p k m e
  let c := primaryCentralizerEquiv p k m e hp
  let f := Module.AEval'.of (Matrix.toLin' A)
  let g := primaryModuleEquiv p k m e hp
  let s := familyCoefficients p k m σ hpoly
  let b := c.symm a
  let b' := c.symm (s.conj a)
  change b'.val = b.val.map σ.toRingHom
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  obtain ⟨v,rfl⟩ := (Equiv.piCongrRight (fun _ : κ => σ.toEquiv)).surjective v
  change b'.val *ᵥ (fun j => σ (v j)) = b.val.map σ.toRingHom *ᵥ (fun j => σ (v j))
  apply (g.injective.comp f.injective)
  change g (f (b'.val *ᵥ (fun j => σ (v j)))) =
    g (f (b.val.map σ.toRingHom *ᵥ (fun j => σ (v j))))
  have h₁ := primaryCentralizerEquiv_apply p k m e hp b v
  have h₂ := primaryCentralizerEquiv_apply p k m e hp b' (fun j => σ (v j))
  change c b (g (f v)) = g (f (b.val *ᵥ v)) at h₁
  change c b' (g (f (fun j => σ (v j)))) = g (f (b'.val *ᵥ (fun j => σ (v j)))) at h₂
  rw [← h₂,show c b' = s.conj a from c.apply_symm_apply _,
    ← primaryModuleEquiv_coefficients p k m e hp σ hpoly hn v,
    LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,← show c b = a from c.apply_symm_apply _, h₁,
    primaryModuleEquiv_coefficients p k m e hp σ hpoly hn]
  congr 2
  funext i
  exact RingHom.map_mulVec σ.toRingHom b.val v i
end Coefficients

section FieldExtension
variable {M : Type*} [Field M] (f : L →+* M)

omit [Fintype β] [Fintype κ] [DecidableEq κ] in
include hp in
/-- Scalar extension of the actual grouped block matrix has a power-basis
realization using the same grouping and primary lengths. -/
theorem primaryBlockMatrix_map_exists :
    ∃ e' : (Σ i : Σ b,Fin (m b),Fin (primaryDegrees (fun b => (p b).map f) k m i)) ≃ κ,
      (primaryBlockMatrix p k m e).map f = primaryBlockMatrix (fun b => (p b).map f) k m e' := by
  let q := primaryPolynomials p k m
  let q' := primaryPolynomials (fun b => (p b).map f) k m
  let d := primaryDegrees p k m
  let d' := primaryDegrees (fun b => (p b).map f) k m
  have hq : (fun i => (q i).map f) = q' := by
    funext i
    exact Polynomial.map_pow f _
  have hd : d' = d := by
    funext i
    change (q' i).natDegree = (q i).natDegree
    rw [← hq,Polynomial.natDegree_map_eq_of_injective f.injective]
  have h (d₀ : (Σ b,Fin (m b)) → ℕ) (h₀ : d₀ = d) :
      ∃ e₀ : (Σ i,Fin (d₀ i)) ≃ κ, blockMatrix q' d e = blockMatrix q' d₀ e₀ := by
    subst d₀
    exact ⟨e,rfl⟩
  obtain ⟨e',he'⟩ := h d' hd
  refine ⟨e',?_⟩
  change (blockMatrix q d e).map f = blockMatrix q' d' e'
  rw [blockMatrix_map q d e (fun i => (hp i.1).pow (k i.1)),hq,he']
end FieldExtension

section ActualNorm
variable {K : Type*} [Field K] [Algebra K L]
variable {n : ℕ} (e₀ : (Σ i : Σ b,Fin (m b),Fin (primaryDegrees p k m i)) ≃ Fin n)
variable (σ : Gal(L/K)) (hpoly : ∀ b,(p b).map σ.toRingHom = p b)
variable (hn : ∀ b,p b ^ k b ≠ 1)

include hn in
theorem primaryGL_intertwining (a : (Module.End L[X] (V p k m))ˣ) :
    primaryGL p k m e₀ hp (primaryEndAut p k m σ hpoly a) =
      glCoefficients n σ (primaryGL p k m e₀ hp a) := by
  apply Units.ext
  exact primaryEndToMatrix_coefficients p k m e₀ hp σ.toRingEquiv hpoly hn a.val

include hp hn in
/-- Equality with the rational block matrix in the actual cyclic group is
exactly the norm equation on the full primary polynomial endomorphism algebra. -/
theorem primary_exact_norm_iff (u : GeneralLinearGroup (Fin n) K)
    (hu : u.val.map (algebraMap K L) = primaryBlockMatrix p k m e₀) :
    (∃ a : GeneralLinearGroup (Fin n) L, cyclicNorm σ n a = GeneralLinearGroup.map (algebraMap K L) u) ↔
      ∃ x : (Module.End L[X] (V p k m))ˣ,
        (twistedNorm (primaryEndAut p k m σ hpoly) (orderOf σ) x).val =
          Algebra.lsmul L[X] L[X] (V p k m) (X : L[X]) := by
  let f := primaryGL p k m e₀ hp
  have ht (x : (Module.End L[X] (V p k m))ˣ) :
      f (twistedNorm (primaryEndAut p k m σ hpoly) (orderOf σ) x) = cyclicNorm σ n (f x) :=
    twistedNorm_map_intertwining f _ _ (primaryGL_intertwining p k m hp e₀ σ hpoly hn) _ _
  constructor
  · rintro ⟨a,ha⟩
    have hcomm : Commute a.val (primaryBlockMatrix p k m e₀) := by
      rw [← hu]
      exact congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.mp (mem_rationalNorm_centralizer ha))
    obtain ⟨x,hx⟩ := primaryGL_of_commute p k m e₀ hp a hcomm
    refine ⟨x,?_⟩
    apply primaryEndToMatrix_injective p k m e₀ hp
    change (f (twistedNorm (primaryEndAut p k m σ hpoly) (orderOf σ) x)).val = _
    rw [primaryEndToMatrix_X,ht,hx,ha,← hu]
    rfl
  · rintro ⟨x,hx⟩
    refine ⟨f x, Units.ext ?_⟩
    rw [← ht]
    change primaryEndToMatrix p k m e₀ hp (twistedNorm (primaryEndAut p k m σ hpoly) (orderOf σ) x).val = _
    rw [hx,primaryEndToMatrix_X,← hu]
    rfl
end ActualNorm

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.PrimaryNorm
