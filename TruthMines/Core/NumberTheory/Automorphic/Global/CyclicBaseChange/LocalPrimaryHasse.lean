/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.PrimaryMatrixNorm
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.PrimeDecomposition
public import TruthMines.Core.NumberTheory.Arith.CFT.HasseNorm
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.Compositum
import TruthMines.Core.NumberTheory.Arith.Place.Approx
import TruthMines.Core.NumberTheory.Arith.Place.LocalGlobal
import TruthMines.Core.NumberTheory.Arith.Adele.Global

/-!
# Completion norms of primary roots

The actual local cyclic matrix norm at a fixed place induces the norm
in any nonsplit completion of a compositum. At a split completion the
scalar norm is onto. The primary residue determinant therefore gives the
scalar input at every place of the residue field, rather than just a
subset of good or unramified places.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Matrix Polynomial Module Algebra
open scoped TensorProduct
open TruthMines.Core.LinearAlgebra.CyclicModules TruthMines.Core.LinearAlgebra.CyclicModules.Primary
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open MulAction
namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.PrimaryNorm
open PrimeDecomposition

variable {F E T M : Type} [Field F] [Field E] [Field T] [Field M]
  [NumberField F] [NumberField E] [NumberField T] [NumberField M]
  [Algebra F E] [Algebra F T] [Algebra F M] [Algebra E M] [Algebra T M]
  [IsScalarTower F E M] [IsScalarTower F T M]
  [IsGalois F E] [IsGalois T M]

omit [NumberField F] in
/-- Transport the genuine ordered norm of an actual adelic component to
the completion of a compositum when the decomposition generator restricts
to the given generator of the prime cyclic Galois group. -/
theorem completion_cyclic_norm_of_adelic (σ : Gal(E/F)) (n : ℕ)
    (u : GeneralLinearGroup (Fin n) F) {v : Place T} {W : Place M}
    (hv : W.comap (algebraMap T M) = v) (τ : stabilizer Gal(M/T) W)
    (hτ : TensorCompositum.restrictAut (F:=F) (E:=E) τ.val = σ)
    (horder : orderOf τ = orderOf σ)
    (hw : (W.comap (algebraMap E M)).comap σ.toRingHom = W.comap (algebraMap E M))
    (a : AdelicGL n E)
    (ha : adelicGLEval n (W.comap (algebraMap E M))
      (twistedNorm (adelicGalois n σ) (orderOf σ) a) =
      adelicGLEval n (W.comap (algebraMap E M))
        (rationalGL n E (GeneralLinearGroup.map (algebraMap F E) u))) :
    letI := Place.mapAlgebra (algebraMap T M) hv
    ∃ b : PlaceGL n W,
      cyclicNorm (Place.stabilizerEquiv hv τ) n b =
        GeneralLinearGroup.map (algebraMap v.Completion W.Completion)
          (GeneralLinearGroup.map (algebraMap T v.Completion)
            (GeneralLinearGroup.map (algebraMap F T) u)) := by
  let := Place.mapAlgebra (algebraMap T M) hv
  let w := W.comap (algebraMap E M)
  let j := Place.map (algebraMap E M) (rfl : W.comap (algebraMap E M) = w)
  let f := GeneralLinearGroup.map (n:=Fin n) j
  let ρ := placeGalois σ n w hw
  let θ := placeGalois τ.val n W (Place.stabilizer_comap τ)
  have hi (x : PlaceGL n w) : f (ρ x) = θ (f x) := by
    apply Units.ext
    ext i l
    change j (Place.map σ.toRingHom hw (x i l)) = Place.map τ.val.toRingHom (Place.stabilizer_comap τ) (j (x i l))
    exact congrArg (fun h : w.Completion →+* W.Completion => h (x i l))
      (completion_restrict_naturality σ W τ hτ hw).symm
  have hn := twistedNorm_map_intertwining f ρ θ hi (orderOf σ) (adelicGLEval n w a)
  refine ⟨f (adelicGLEval n w a),?_⟩
  rw [completionCyclicNorm_eq_placeNorm,horder]
  change twistedNorm θ (orderOf σ) (f (adelicGLEval n w a)) = _
  rw [← hn]
  change f (twistedNorm (placeGalois σ n w hw) (orderOf σ) (adelicGLEval n w a)) = _
  rw [← adelicGLEval_twistedNorm_fixed σ n _ w hw a,ha,adelicGLEval_rationalGL]
  apply Units.ext
  ext i l
  change j (algebraMap E w.Completion (algebraMap F E (u i l))) =
    Place.map (algebraMap T M) hv (algebraMap T v.Completion (algebraMap F T (u i l)))
  rw [Place.map_algebraMap,Place.map_algebraMap,← IsScalarTower.algebraMap_apply F E M,
    ← IsScalarTower.algebraMap_apply F T M]

section RootDeterminant
variable {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
variable (p : β → F[X]) (k m : β → ℕ)
variable (e : (Σ i : Σ b,Fin (m b),Fin (primaryDegrees p k m i)) ≃ Fin n)
variable (hp : ∀ b, (p b).Monic ∧ Irreducible (p b))
variable (hk : ∀ b,0 < k b) (hinj : Function.Injective (fun b => (p b,k b)))

omit [NumberField F] in
include hp hk hinj in
/-- The full primary residue determinant of an actual ordered norm over
a local field extension gives the norm of the corresponding scalar root. -/
theorem local_primary_root_power_norm {K L : Type*} [Field K] [Field L]
    [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]
    [FiniteDimensional K L] [IsGalois K L]
    (σ : Gal(L/K)) (hσ : Subgroup.zpowers σ = ⊤)
    (u : GeneralLinearGroup (Fin n) F) (hu : u.val = primaryBlockMatrix p k m e)
    (h : ∃ a : GeneralLinearGroup (Fin n) L,
      cyclicNorm σ n a = GeneralLinearGroup.map (algebraMap K L) (GeneralLinearGroup.map (algebraMap F K) u))
    (b : β) (r : K) (hr : (p b).eval₂ (algebraMap F K) r = 0) :
    ∃ y : Lˣ, Algebra.norm K y.val = r^m b := by
  classical
  let q : β → L[X] := fun b => (p b).map (algebraMap F L)
  have hq (b : β) : (q b).Monic := (hp b).1.map _
  have hqpair (a b : β) : q a = q b ∨ IsCoprime (q a) (q b) := by
    by_cases hab : p a = p b
    · exact Or.inl (congrArg (Polynomial.map (algebraMap F L)) hab)
    · have hc : IsCoprime (p a) (p b) := (hp a).2.coprime_iff_not_dvd.mpr (by
        intro hdiv
        exact hab (Polynomial.eq_of_monic_of_associated (hp a).1 (hp b).1 ((hp a).2.associated_of_dvd (hp b).2 hdiv)))
      exact Or.inr (hc.map (Polynomial.mapRingHom (algebraMap F L)))
  have hqi : Function.Injective (fun b => (q b,k b)) := by
    intro a b hab
    apply hinj
    apply Prod.ext
    · exact Polynomial.map_injective (algebraMap F L) (algebraMap F L).injective
        (congrArg (fun x : L[X] × ℕ => x.1) hab)
    · exact congrArg (fun x : L[X] × ℕ => x.2) hab
  have hfix (b : β) : (q b).map σ.toRingHom = q b := by
    unfold q
    rw [Polynomial.map_map]
    congr 1
    ext x
    change σ (algebraMap F L x) = algebraMap F L x
    rw [IsScalarTower.algebraMap_apply F K L,σ.commutes]
  have hn (b : β) : q b ^ k b ≠ 1 := by
    intro he
    have hpdeg : 0 < (p b).natDegree := (hp b).2.natDegree_pos
    have hd : (q b).natDegree = (p b).natDegree := Polynomial.natDegree_map_eq_of_injective (algebraMap F L).injective _
    have hh : 0 < (q b ^ k b).natDegree := by rw [(hq b).natDegree_pow,hd]; exact Nat.mul_pos (hk b) hpdeg
    rw [he,Polynomial.natDegree_one] at hh
    exact (Nat.lt_irrefl 0) hh
  obtain ⟨e',he'⟩ := primaryBlockMatrix_map_exists p k m e (fun b => (hp b).1) (algebraMap F L)
  let u' := GeneralLinearGroup.map (algebraMap F K) u
  have hu' : u'.val.map (algebraMap K L) = primaryBlockMatrix q k m e' := by
    change (u.val.map (algebraMap F K)).map (algebraMap K L) = _
    rw [Matrix.map_map]
    change u.val.map ((algebraMap K L).comp (algebraMap F K)) = _
    rw [← IsScalarTower.algebraMap_eq F K L,hu,he']
  obtain ⟨x,hx⟩ := (primary_exact_norm_iff q k m hq e' σ hfix hn u' hu').mp h
  have hr' : (q b).eval (algebraMap K L r) = 0 := by
    have he := congrArg (algebraMap K L) hr
    rw [Polynomial.hom_eval₂,map_zero,← IsScalarTower.algebraMap_eq F K L] at he
    simpa only [q,Polynomial.eval_map] using he
  exact local_root_power_norm q k m σ hfix hk hσ hq hqpair hqi b r hr' x hx
end RootDeterminant
end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.PrimaryNorm
