/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RationalChowProperDescent

/-! # The exact integral obstruction for a finite field extension

For the finite proper map from Spec L to Spec K the integral push has
image precisely [L:K] times the integers, including purely inseparable
extensions. Hence rational proper descent cannot simply be restated
with integer coefficients for arbitrary proper surjections.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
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
  let e : degreeCycles (.ofField s) 0 :=
    ⟨pointBasisOne (Spec (.of L)) x,pointBasisOne_mem_degree _ _ x dx⟩
  let v : ChowGroup (.ofField s) 0 := QuotientAddGroup.mk' _ e
  have hv : chowDegree s v = (Module.finrank K L : ℤ) := chowDegree_field_extension (K := K) L
  constructor
  · rintro ⟨c,rfl⟩
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ c
    have hpoint : a = a.val x • e := by
      apply Subtype.ext
      ext y
      obtain rfl := Subsingleton.elim x y
      change a.val x = (a.val x) • pointBasisOne (Spec (.of L)) x x
      simp [pointBasisOne_apply]
    refine ⟨a.val x,?_⟩
    conv_lhs => rw [hpoint,map_zsmul,map_zsmul]
    change a.val x • chowDegree s v = _
    rw [hv,zsmul_eq_mul,mul_comm]; simp
  · rintro ⟨m,rfl⟩
    refine ⟨m • v,?_⟩
    rw [map_zsmul,hv,zsmul_eq_mul,mul_comm]; simp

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

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
