/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LocalEquationIndex
public import Mathlib.Algebra.Module.Lattice
public import Mathlib.RingTheory.Localization.Submodule

/-! # Relative colength for the determinant formula

The lattice is a finite module spanning a vector space over the fraction field.
No freeness or normality assumption is made. The signed relative colength will
compute the order of a determinant in the proof of proper pushforward of divisors.
-/

@[expose] public noncomputable section

open Function Module Submodule

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Relative quotient, equal to `U/L` whenever `L ≤ U`. -/
abbrev RelativeQuotient (L U : Submodule R V) := U ⧸ L.comap U.subtype

/-- The interval exact sequence for three nested submodules. -/
theorem length_relativeQuotient_chain {L M N : Submodule R V} (hLM : L ≤ M) (hMN : M ≤ N) :
    Module.length R (RelativeQuotient L N) =
      Module.length R (RelativeQuotient L M) + Module.length R (RelativeQuotient M N) := by
  let i : RelativeQuotient L M →ₗ[R] RelativeQuotient L N :=
    (L.comap M.subtype).mapQ (L.comap N.subtype) (Submodule.inclusion hMN) (fun _ hx ↦ hx)
  let p : RelativeQuotient L N →ₗ[R] RelativeQuotient M N :=
    Submodule.factor (Submodule.comap_mono (f := N.subtype) hLM)
  apply Module.length_eq_add_of_exact i p
  · apply (injective_iff_map_eq_zero i).mpr
    intro x hx
    obtain ⟨v, rfl⟩ := (L.comap M.subtype).mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((Submodule.Quotient.mk_eq_zero (L.comap N.subtype)).mp hx)
  · exact Submodule.factor_surjective _
  · intro x
    obtain ⟨v,rfl⟩ := (L.comap N.subtype).mkQ_surjective x
    constructor
    · intro hv
      have hm : v.1 ∈ M := (Submodule.Quotient.mk_eq_zero (M.comap N.subtype)).mp hv
      exact ⟨(L.comap M.subtype).mkQ ⟨v.1, hm⟩, rfl⟩
    · rintro ⟨b, hb⟩
      obtain ⟨w,rfl⟩ := (L.comap M.subtype).mkQ_surjective b
      rw [← hb]
      exact (Submodule.Quotient.mk_eq_zero _).mpr w.property

section FractionField

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
variable [Module K V] [IsScalarTower R K V]

/-- Every vector has a nonzero denominator with respect to a full lattice.
This uses the native localization statement about spans. -/
private theorem exists_denominator (L : Submodule R V) [Submodule.IsLattice K L] (v : V) :
    ∃ a : nonZeroDivisors R, (a : R) • v ∈ L := by
  have hv : v ∈ Submodule.span K (L : Set V) := by
    rw [Submodule.IsLattice.span_eq_top]
    trivial
  obtain ⟨u, hu, z, rfl⟩ := (IsLocalization.mem_span_iff (nonZeroDivisors R)).mp hv
  refine ⟨z, ?_⟩
  rw [← IsScalarTower.algebraMap_smul K, smul_smul, mul_comm, IsLocalization.mk'_spec,
    map_one, one_smul]
  exact (Submodule.span_le.mpr (le_refl (L : Set V))) hu

private theorem relativeQuotient_torsion (L U : Submodule R V) [Submodule.IsLattice K L] :
    Module.IsTorsion R (RelativeQuotient L U) := by
  intro x
  obtain ⟨v, rfl⟩ := (L.comap U.subtype).mkQ_surjective x
  obtain ⟨a, ha⟩ := exists_denominator (K := K) L v.1
  refine ⟨a, ?_⟩
  change (a : R) • (L.comap U.subtype).mkQ v = 0
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ha

/-- Over a one-dimensional noetherian domain the index of two full lattices
is a difference of finite lengths, including when the local ring is singular. -/
theorem finiteLength_relativeQuotient [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    (L U : Submodule R V) [Submodule.IsLattice K L] [Submodule.IsLattice K U] :
    IsFiniteLength R (RelativeQuotient L U) := by
  let Q := RelativeQuotient L U
  let : Module.Finite R U := Submodule.IsLattice.finite K U
  obtain ⟨a, ham, ha⟩ := Submodule.annihilator_top_inter_nonZeroDivisors
    (relativeQuotient_torsion (K := K) L U)
  have hz (x : Q) : a • x = 0 := Submodule.mem_annihilator.mp ham x (by trivial)
  have hle : (a • (LinearMap.id : Q →ₗ[R] Q)).range ≤ LinearMap.ker LinearMap.id := by
    rintro _ ⟨q, rfl⟩
    exact hz q
  let f : scalarQuotient a Q →ₗ[R] Q :=
    (a • (LinearMap.id : Q →ₗ[R] Q)).range.liftQ LinearMap.id hle
  apply (scalarQuotient_finiteLength ha Q).of_surjective (f := f)
  exact fun x ↦ ⟨Submodule.Quotient.mk x, rfl⟩


/-- The unsigned colength for an inclusion, as an integer for relative-index
arithmetic. Finiteness is proved above for lattices. -/
def colength (L U : Submodule R V) : ℤ := (Module.length R (RelativeQuotient L U)).toNat

/-- The relative colength is positive when the second lattice is properly
contained in the first. -/
def relativeColength (L M : Submodule R V) : ℤ :=
  colength M (L ⊔ M) - colength L (L ⊔ M)

variable [IsNoetherianRing R] [Ring.KrullDimLE 1 R]

private theorem colength_chain {L M N : Submodule R V}
    [Submodule.IsLattice K L] [Submodule.IsLattice K M] [Submodule.IsLattice K N]
    (hLM : L ≤ M) (hMN : M ≤ N) :
    colength L N = colength L M + colength M N := by
  have h₁ := Module.length_ne_top_iff.mpr (finiteLength_relativeQuotient (K := K) L M)
  have h₂ := Module.length_ne_top_iff.mpr (finiteLength_relativeQuotient (K := K) M N)
  simp only [colength,length_relativeQuotient_chain hLM hMN, ENat.toNat_add h₁ h₂,
    Nat.cast_add]

/-- The same difference may be computed against any common containing lattice. -/
theorem relativeColength_eq_difference {L M U : Submodule R V}
    [Submodule.IsLattice K L] [Submodule.IsLattice K M] [Submodule.IsLattice K U]
    (hL : L ≤ U) (hM : M ≤ U) :
    relativeColength L M = colength M U - colength L U := by
  have hs : L ⊔ M ≤ U := sup_le hL hM
  have h₁ := colength_chain (K := K) (show L ≤ L ⊔ M from le_sup_left) hs
  have h₂ := colength_chain (K := K) (show M ≤ L ⊔ M from le_sup_right) hs
  unfold relativeColength
  omega

/-- The index cocycle law, without principal ideal or regularity assumptions. -/
theorem relativeColength_add (L M N : Submodule R V)
    [Submodule.IsLattice K L] [Submodule.IsLattice K M] [Submodule.IsLattice K N] :
    relativeColength L M + relativeColength M N = relativeColength L N := by
  let U := (L ⊔ M) ⊔ N
  have hL : L ≤ U := le_sup_left.trans le_sup_left
  have hM : M ≤ U := le_sup_right.trans le_sup_left
  have hN : N ≤ U := le_sup_right
  rw [relativeColength_eq_difference (K := K) hL hM,
    relativeColength_eq_difference (K := K) hM hN,
    relativeColength_eq_difference (K := K) hL hN]
  abel

end FractionField

variable {W : Type*} [AddCommGroup W] [Module R W]

/-- Transport of an interval of submodules induces an isomorphism of the
relative quotients. -/
private def relativeQuotientEquiv (e : V ≃ₗ[R] W) (L U : Submodule R V) :
    RelativeQuotient L U ≃ₗ[R] RelativeQuotient (L.map e.toLinearMap) (U.map e.toLinearMap) :=
  Submodule.Quotient.equiv _ _ (e.submoduleMap U) (by
    ext x
    simp only [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.subtype_apply,
      LinearEquiv.submoduleMap_symm_apply])

theorem relativeColength_map (e : V ≃ₗ[R] W) (L M : Submodule R V) :
    relativeColength (L.map e.toLinearMap) (M.map e.toLinearMap) = relativeColength L M := by
  rw [relativeColength, relativeColength, ← Submodule.map_sup]
  simp only [colength, ← (relativeQuotientEquiv e M (L ⊔ M)).length_eq,
    ← (relativeQuotientEquiv e L (L ⊔ M)).length_eq]


section Transport

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
variable [Module K V] [IsScalarTower R K V] [Module K W] [IsScalarTower R K W]

/-- The ordinary linear image of an integral lattice by a fraction-field linear
equivalence, retaining the original scalar ring. -/
abbrev latticeImage (e : V ≃ₗ[K] W) (L : Submodule R V) : Submodule R W :=
  L.map (e.restrictScalars R).toLinearMap

instance latticeImage_isLattice (e : V ≃ₗ[K] W) (L : Submodule R V)
    [Submodule.IsLattice K L] : Submodule.IsLattice K (latticeImage e L) where
  fg := Submodule.FG.map _ (Submodule.IsLattice.fg (A := K) (M := L))
  span_eq_top := by
    change Submodule.span K (e.toLinearMap '' (L : Set V)) = ⊤
    rw [← Submodule.map_span, Submodule.IsLattice.span_eq_top, Submodule.map_top,
      LinearMap.range_eq_top.mpr e.surjective]

variable [IsNoetherianRing R] [Ring.KrullDimLE 1 R]

/-- The index of an automorphism is independent of the lattice in which the
displacement is measured. This is the key step allowing singular local orders
to be compared to a free coordinate lattice. -/
theorem relativeColength_image_independent (e : V ≃ₗ[K] V) (L M : Submodule R V)
    [Submodule.IsLattice K L] [Submodule.IsLattice K M] :
    relativeColength L (latticeImage e L) = relativeColength M (latticeImage e M) := by
  have h₁ := relativeColength_add (K := K) L M (latticeImage e M)
  have h₂ := relativeColength_add (K := K) L (latticeImage e L) (latticeImage e M)
  have h₃ := relativeColength_map (e.restrictScalars R) L M
  change relativeColength (latticeImage e L) (latticeImage e M) = relativeColength L M at h₃
  omega

theorem relativeColength_image_trans (e f : V ≃ₗ[K] V) (L : Submodule R V)
    [Submodule.IsLattice K L] :
    relativeColength L (latticeImage (e.trans f) L) =
      relativeColength L (latticeImage e L) + relativeColength L (latticeImage f L) := by
  have h := relativeColength_add (K := K) L (latticeImage e L)
    (latticeImage f (latticeImage e L))
  rw [relativeColength_image_independent f (latticeImage e L) L] at h
  have hm : latticeImage f (latticeImage e L) = latticeImage (e.trans f) L := by
    ext x
    simp only [latticeImage, Submodule.mem_map_equiv]
    rfl
  simpa only [hm] using h.symm
end Transport

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
