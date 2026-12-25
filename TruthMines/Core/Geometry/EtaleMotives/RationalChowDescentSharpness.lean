/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.RationalChowProperDescent

/-! # The exact integral obstruction for a finite field extension

For the finite proper map from Spec L to Spec K the integral push has
image precisely [L:K] times the integers, including purely inseparable
extensions. Hence rational proper descent cannot simply be restated
with integer coefficients for arbitrary proper surjections.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace TruthMines.Core.Geometry.EtaleMotives.ChowPush
universe u
variable (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- Exact integral image under the canonical CH₀(Spec K) ≃ ℤ.
For finite inseparable extensions the whole degree still appears. -/
theorem fieldExtension_degree_range (n : ℤ) :
    let s := Spec.map (CommRingCat.ofHom (algebraMap K L))
    have : IsFinite s := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr (show Module.Finite K L from inferInstance))
    n ∈ Set.range (chowDegree s) ↔ (Module.finrank K L : ℤ) ∣ n := by
  dsimp only
  let s := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have : IsFinite s := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr (show Module.Finite K L from inferInstance))
  let x := (default : Spec (.of L))
  have dx : (CycleDimensionFunction.ofField s).dim x = 0 := by
    have h := fieldDimension_quasiFinite s (𝟙 _) x
    rw [ofField_congr (Category.comp_id s)] at h
    exact h.trans (point_dim K _)
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ v
    rw [chowDegree_eq_finsum,finsum_unique]
    refine ⟨a.val x,?_⟩
    change (s.residueDegree x : ℕ) • a.val x = _
    let q : PrimeSpectrum L := x
    have he : s.residueDegree x = Module.finrank K L := calc
      s.residueDegree x = q.asIdeal.inertiaDeg K := spec_residueDegree_eq_inertiaDeg (A := K) q
      _ = Module.finrank K L := by rw [Ideal.eq_bot_of_prime q.asIdeal,Ideal.inertiaDeg_bot_eq_finrank]
    rw [he,nsmul_eq_mul]
  · rintro ⟨m,rfl⟩
    let v : ChowGroup (.ofField s) 0 := QuotientAddGroup.mk' _
      ⟨pointBasisOne (Spec (.of L)) x,pointBasisOne_mem_degree _ _ x dx⟩
    refine ⟨m • v,?_⟩
    rw [map_zsmul,show chowDegree s v = (Module.finrank K L : ℤ) from chowDegree_field_extension (K := K) L,zsmul_eq_mul,mul_comm]
    simp

/-- A finite surjection of field points of degree greater than one is
not integrally Chow-surjective. -/
theorem fieldExtension_not_integralChowSurjective (h : 1 < Module.finrank K L) :
    let s := Spec.map (CommRingCat.ofHom (algebraMap K L))
    have : IsFinite s := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr (show Module.Finite K L from inferInstance))
    ¬ Function.Surjective (properChowPushOver s (𝟙 _) s (Category.comp_id s) 0) := by
  dsimp only
  let s := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have : IsFinite s := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr (show Module.Finite K L from inferInstance))
  intro hf
  have hs : Function.Surjective (chowDegree s) := by
    rw [chowDegree_eq_structural]
    exact (chowPointEquivInt K).surjective.comp hf
  have hd := (fieldExtension_degree_range K L 1).mp (hs 1)
  have hz : (Module.finrank K L : ℤ) ≤ 1 := Int.le_of_dvd (by decide) hd
  omega

end TruthMines.Core.Geometry.EtaleMotives.ChowPush
