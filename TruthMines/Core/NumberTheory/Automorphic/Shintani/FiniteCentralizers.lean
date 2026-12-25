module

public import TruthMines.Core.NumberTheory.Automorphic.Shintani.RationalNorm
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Centralizer

/-!
# Finite centralizers in Shintani's norm correspondence

The finite extension stabilizer and the finite base centralizer are
identified as actual subgroups of the respective matrix groups.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani

variable {k K E : Type*} [Field k] [Fintype k] [Field K] [Finite K] [Field E]
variable [Algebra k K] [Algebra k E] [Algebra.IsAlgebraic k E]

/-- The stabilizer of `X` for genuine Frobenius-twisted conjugation. -/
def finiteTwistedCentralizer (k : Type*) [Field k] [Fintype k] [Algebra k K]
    {n : ℕ} (X : GeneralLinearGroup (Fin n) K) : Subgroup (GeneralLinearGroup (Fin n) K) :=
  ((MulAut.conj X * glFrobenius k K n).toMonoidHom).eqLocus (MonoidHom.id _)

private theorem finiteTwistedCentralizer_map (e : K →ₐ[k] E) {n : ℕ}
    (X : GeneralLinearGroup (Fin n) K) :
    (finiteTwistedCentralizer k X).map (GeneralLinearGroup.map e.toRingHom) =
      twistedCentralizer (glFrobenius k E n) (Module.finrank k K) (finiteExtensionGLFixedEquiv e n X) := by
  let j := finiteExtensionGLFixedEquiv e n
  let f := glFrobenius k E n
  let i : GeneralLinearGroup (Fin n) K →* GeneralLinearGroup (Fin n) E :=
    GeneralLinearGroup.map e.toRingHom
  have hj (u : GeneralLinearGroup (Fin n) K) : i u = j u :=
    (finiteExtensionGLFixedEquiv_coe e n u).symm
  have hT (u : GeneralLinearGroup (Fin n) K) :
      i (X * glFrobenius k K n u * X⁻¹) = i X * f (i u) * (i X)⁻¹ := by
    rw [map_mul, map_mul, map_inv]
    simpa only [hj] using
      congrArg (fun z : GeneralLinearGroup (Fin n) E ↦ (j X : GeneralLinearGroup (Fin n) E) * z * (j X : GeneralLinearGroup (Fin n) E)⁻¹)
        (finiteExtensionGLFixedEquiv_frob e n u)
  have hi : Function.Injective i := fun u v huv ↦
    j.injective (Subtype.ext ((hj u).symm.trans (huv.trans (hj v))))
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    change (f ^ Module.finrank k K) (i u) = i u ∧
      (j X : GeneralLinearGroup (Fin n) E) * f (i u) * (j X : GeneralLinearGroup (Fin n) E)⁻¹ = i u
    refine ⟨by rw [hj]; exact (j u).property, ?_⟩
    rw [← hj, ← hT]
    exact congrArg i hu
  · intro hv
    change (f ^ Module.finrank k K) v = v ∧
      (j X : GeneralLinearGroup (Fin n) E) * f v * (j X : GeneralLinearGroup (Fin n) E)⁻¹ = v at hv
    obtain ⟨u, hu⟩ := j.surjective ⟨v, hv.1⟩
    have hu' : i u = v := (hj u).trans (congrArg Subtype.val hu)
    refine ⟨u, ?_, hu'⟩
    change X * glFrobenius k K n u * X⁻¹ = u
    apply hi
    rw [hT, hj X, hu']
    exact hv.2

private theorem baseCentralizer_map {n : ℕ} (Y : GeneralLinearGroup (Fin n) k) :
    (Subgroup.centralizer ({Y} : Set (GeneralLinearGroup (Fin n) k))).map
        (GeneralLinearGroup.map (algebraMap k E)) =
      fixedCentralizer (glFrobenius k E n) (baseGLFixedEquiv k E n Y) := by
  let j := baseGLFixedEquiv k E n
  let i : GeneralLinearGroup (Fin n) k →* GeneralLinearGroup (Fin n) E :=
    GeneralLinearGroup.map (algebraMap k E)
  have hj (u : GeneralLinearGroup (Fin n) k) : i u = j u :=
    (baseGLFixedEquiv_coe n u).symm
  have hi : Function.Injective i := fun u v huv ↦
    j.injective (Subtype.ext ((hj u).symm.trans (huv.trans (hj v))))
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    change glFrobenius k E n (i u) = i u ∧
      i u ∈ Subgroup.centralizer ({(j Y : GeneralLinearGroup (Fin n) E)} : Set (GeneralLinearGroup (Fin n) E))
    refine ⟨by rw [hj]; exact (j u).property, ?_⟩
    change u ∈ Subgroup.centralizer ({Y} : Set (GeneralLinearGroup (Fin n) k)) at hu
    rw [Subgroup.mem_centralizer_iff] at hu ⊢
    simp only [Set.mem_singleton_iff, forall_eq] at hu ⊢
    rw [← hj, ← map_mul, ← map_mul, hu]
  · intro hv
    change glFrobenius k E n v = v ∧
      v ∈ Subgroup.centralizer ({(j Y : GeneralLinearGroup (Fin n) E)} : Set (GeneralLinearGroup (Fin n) E)) at hv
    obtain ⟨u, hu⟩ := j.surjective ⟨v, hv.1⟩
    have hu' : i u = v := (hj u).trans (congrArg Subtype.val hu)
    refine ⟨u, ?_, hu'⟩
    have h := hv.2
    change u ∈ Subgroup.centralizer ({Y} : Set (GeneralLinearGroup (Fin n) k))
    rw [Subgroup.mem_centralizer_iff] at h ⊢
    simp only [Set.mem_singleton_iff, forall_eq] at h ⊢
    apply hi
    rw [map_mul, map_mul, hu', hj]
    exact h

/-- The exact twisted centralizer over the finite extension is isomorphic
to the ordinary centralizer of its finite-field norm representative. -/
@[no_expose] def finiteCentralizersEquiv (e : K →ₐ[k] E) {n : ℕ}
    (X : GeneralLinearGroup (Fin n) K) (a : GeneralLinearGroup (Fin n) E)
    (ha : glFrobenius k E n a = a * finiteExtensionGLFixedEquiv e n X) :
    finiteTwistedCentralizer k X ≃*
      Subgroup.centralizer
        (Set.singleton ((baseGLFixedEquiv k E n).symm
          (normRepresentative (glFrobenius k E n) (Module.finrank k K)
            (finiteExtensionGLFixedEquiv e n X) a ha))) := by
  let x := finiteExtensionGLFixedEquiv e n X
  let f := glFrobenius k E n
  let d := Module.finrank k K
  let y := normRepresentative f d x a ha
  let Y := (baseGLFixedEquiv k E n).symm y
  have hY := baseCentralizer_map (E := E) Y
  rw [show baseGLFixedEquiv k E n Y = y from MulEquiv.apply_symm_apply _ _] at hY
  let eX := ((finiteTwistedCentralizer k X).equivMapOfInjective _
      (Units.map_injective (Matrix.map_injective e.injective))).trans
    (MulEquiv.subgroupCongr (finiteTwistedCentralizer_map e X))
  let eY := ((Subgroup.centralizer ({Y} : Set (GeneralLinearGroup (Fin n) k))).equivMapOfInjective _
      (Units.map_injective (Matrix.map_injective (algebraMap k E).injective))).trans
    (MulEquiv.subgroupCongr hY)
  exact eX.trans ((centralizerEquiv f d x a ha).trans eY.symm)

/-- The map's output class simultaneously has the genuine norm
description and the exact finite centralizer identification. -/
theorem residueShintaniNorm_matching (n : ℕ) (X : GeneralLinearGroup (Fin n) K) :
    ∃ Y : GeneralLinearGroup (Fin n) k,
      residueShintaniNorm k K n (Quotient.mk _ X) = ConjClasses.mk Y ∧
      IsConj (twistedNorm (glFrobenius k K n) (Module.finrank k K) X)
        (GeneralLinearGroup.map (algebraMap k K) Y) ∧
      Nonempty (finiteTwistedCentralizer k X ≃*
        (Subgroup.centralizer ({Y} : Set (GeneralLinearGroup (Fin n) k)))) := by
  let e : K →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  obtain ⟨a, ha⟩ := lang_surjective_glFrobenius (k := k) (E := AlgebraicClosure k) n
    (finiteExtensionGLFixedEquiv e n X : GeneralLinearGroup (Fin n) (AlgebraicClosure k))
  exact ⟨_, finiteShintaniNorm_mk_eq_lang e n X a ha, isConj_twistedNorm_lang_over_extension e n X a ha,
    ⟨finiteCentralizersEquiv e X a ha⟩⟩

end TruthMines.Core.NumberTheory.Automorphic.Shintani
