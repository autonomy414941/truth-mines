/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.SeparateUnits
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Uniqueness of the angular expansion

Finite conductor characters separate points. Apply complex
Stone–Weierstrass and use full support of Haar measure to recover
the values on a whole shell.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open MeasureTheory
open scoped ComplexConjugate

private def basisChar (χ : Angular) : C(Units₀, ℂ) :=
  ⟨fun t => (χ.char.toHom t.val : ℂ), continuous_char χ.char⟩

private lemma star_char (χ : Angular) : basisChar χ⁻¹ = star (basisChar χ) := by
  ext1 t
  change ((χ.char.toHom t.val)⁻¹ : ℂˣ).val = conj (χ.char.toHom t.val : ℂ)
  rw [Units.val_inv_eq_inv_val,Complex.inv_eq_conj (χ.unitary _)]

private def generated : StarSubalgebra ℂ C(Units₀, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (Set.range basisChar)
  star_mem' := by
    change Algebra.adjoin ℂ (Set.range basisChar) ≤ star (Algebra.adjoin ℂ (Set.range basisChar))
    apply Algebra.adjoin_le
    rintro _ ⟨χ,rfl⟩
    exact Algebra.subset_adjoin ⟨χ⁻¹,star_char χ⟩

private lemma separates : generated.SeparatesPoints := by
  intro x y h
  obtain ⟨χ,hχ⟩ := angular_separates h
  exact ⟨_,⟨basisChar χ,Algebra.subset_adjoin ⟨χ,rfl⟩,rfl⟩,hχ⟩

private lemma dense :
    (Submodule.span ℂ (Set.range basisChar)).topologicalClosure = ⊤ := by
  have eq : generated.toSubalgebra.toSubmodule = Submodule.span ℂ (Set.range basisChar) := by
    apply Algebra.adjoin_eq_span_of_subset
    refine Set.Subset.trans ?_ Submodule.subset_span
    intro f hf
    induction hf using Submonoid.closure_induction with
    | mem g hg => exact hg
    | one => exact ⟨1,rfl⟩
    | mul _ _ _ _ h₁ h₂ =>
      obtain ⟨χ,rfl⟩ := h₁
      obtain ⟨ξ,rfl⟩ := h₂
      have hn (t : Kˣ) : ‖((χ.char * ξ.char).toHom t : ℂ)‖ = 1 := by
        change ‖(χ.char.toHom t : ℂ) * (ξ.char.toHom t : ℂ)‖ = 1
        rw [norm_mul,χ.unitary,ξ.unitary,mul_one]
      have hp : (χ.char * ξ.char).toHom (uniformizer19 ground) = 1 := by
        change χ.char.toHom _ * ξ.char.toHom _ = 1
        rw [χ.normalized,ξ.normalized,mul_one]
      exact ⟨⟨_,hn,hp⟩,rfl⟩
  rw [← eq]
  exact congrArg (fun A : StarSubalgebra ℂ C(Units₀, ℂ) => A.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints generated separates)

private abbrev incl : C(Units₀, ℂ) →L[ℂ] Lp ℂ 2 unitMass :=
  ContinuousMap.toLp 2 unitMass ℂ

private lemma pairing (g f : C(Units₀, ℂ)) :
    inner ℂ (incl (star g)) (incl f) = ∫ t, f t * g t ∂unitMass := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) unitMass (star g),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) unitMass f] with t ht hf
  rw [RCLike.inner_apply, show incl f t = _ from hf,show incl (star g) t = _ from ht]
  simp

private lemma unit_unique (g : C(Units₀, ℂ))
    (h : ∀ χ, (∫ t, basisChar χ t * g t ∂unitMass) = 0) : g = 0 := by
  let T := (innerSL ℂ (incl (star g))).comp incl
  have ht : Submodule.span ℂ (Set.range basisChar) ≤ LinearMap.ker T.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨χ,rfl⟩
    change inner ℂ (incl (star g)) (incl (basisChar χ)) = 0
    exact (pairing _ _).trans (h χ)
  have ht' := Submodule.topologicalClosure_minimal _ ht T.isClosed_ker
  rw [dense] at ht'
  have hz : inner ℂ (incl (star g)) (incl (star g)) = 0 := ht' (Submodule.mem_top)
  have he : incl (star g) = 0 := inner_self_eq_zero.mp hz
  have hs : star g = 0 := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) unitMass
    (he.trans (map_zero incl).symm)
  simpa using congrArg star hs

public lemma angular_injective {f g : Kˣ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (L : ℤ) (h : ∀ m χ, angularIntegral ⟨L,m,χ⟩ f = angularIntegral ⟨L,m,χ⟩ g) :
    f = g := by
  funext t
  let m := TruthMines.Results.SelfDualConverseSharpness.ordInt ground t
  let f' : C(Units₀,ℂ) := ⟨_,hf.comp (continuous_point m)⟩
  let g' : C(Units₀,ℂ) := ⟨_,hg.comp (continuous_point m)⟩
  have he (χ : Angular) : (∫ x, basisChar χ x * (f'-g') x ∂unitMass) = 0 := by
    simp_rw [ContinuousMap.sub_apply,mul_sub]
    erw [integral_sub (((basisChar χ).continuous.mul f'.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (((basisChar χ).continuous.mul g'.continuous
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact sub_eq_zero.mpr (h m χ)
  have he' := DFunLike.congr_fun (sub_eq_zero.mp (unit_unique _ he)) (unitPart t)
  change f (point m (unitPart t)) = g (point m (unitPart t)) at he'
  rw [show point m (unitPart t) = t from point_unit _] at he'
  exact he'

end TruthMines.Results.TripleProductFiberObstruction.Chart
