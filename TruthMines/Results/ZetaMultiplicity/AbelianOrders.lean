module

public import TruthMines.Results.ZetaMultiplicity.BorelCharacters
public import TruthMines.Results.ZetaMultiplicity.TorusMeans
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Monotonicity of orders through abelian quotients

The fixed-field order for the smaller subgroup is the sum of all the
linear-character orders on the quotient. This gives monotonicity on
the interval from the translation group to the Borel.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence
open Finset
open scoped MatrixGroups Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity

variable {G M : Type} [Group G] [Fintype G] [Field M] [NumberField M]
    {ρ : G →* Gal(M/ℚ)} {s : ℂ} {v : G → qbar}

namespace Heilbronn

theorem Local.mean (hv : Local ρ s v) (K : Subgroup G) :
    classMean (fun x => (v x : ℂ).re) K = (multiplicity (subfield ρ K) s : ℝ) := by
  have he := hv.fixed K.subtype K.subtype_injective
  rw [Subgroup.range_subtype, coeff] at he
  replace he := congrArg (fun z : qbar => (Nat.card K : qbar) * z) he
  rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at he
  simp only [Function.comp_apply, Subgroup.subtype_apply, MonoidHom.one_apply, mul_one] at he
  rw [classMean, div_eq_iff (by exact_mod_cast (Nat.card_pos (α := K)).ne'), mul_comm]
  have e := congrArg (fun z : qbar => (z : ℂ).re) he
  simpa [Complex.re_sum] using e

theorem Local.abelian (hv : Local ρ s v) {K J : Subgroup G} (hle : K ≤ J)
    (hc : ∀ x y : J, (x * y / (y * x)).val ∈ K) :
    multiplicity (subfield ρ J) s ≤ multiplicity (subfield ρ K) s := by
  let L := K.subgroupOf J
  have h (x y : J) : x * y / (y * x) ∈ L := hc x y
  let : L.Normal := by
    refine ⟨fun y hy x => ?_⟩
    simpa [div_eq_mul_inv, mul_assoc] using L.mul_mem (h x y) hy
  let : CommGroup (J ⧸ L) :=
    { (inferInstance : Group (J ⧸ L)) with
      mul_comm := fun x y => QuotientGroup.induction_on x fun a =>
        QuotientGroup.induction_on y fun b => QuotientGroup.eq_iff_div_mem.mpr (h a b) }
  let φ : Dual (J ⧸ L) →* Dual J :=
    { toFun := fun χ => χ.comp (QuotientGroup.mk' L)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hk : common φ = L := by
    ext x
    rw [mem_common, ← QuotientGroup.eq_one_iff]
    change (∀ χ : Dual (J ⧸ L), χ (x : J ⧸ L) = 1) ↔ _
    constructor
    · intro he
      by_contra hn
      obtain ⟨χ,hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (J ⧸ L) qbar hn
      exact hχ (he χ)
    · intro he χ
      rw [he, map_one]
  have he := hv.weight_sum J.subtype_injective φ
  rw [hk, show L.map J.subtype = K from Subgroup.map_subgroupOf_eq_of_le hle,
    card_dual, ← L.card_eq_card_quotient_mul_card_subgroup] at he
  replace he := mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.card_pos (α := J)).ne') he
  have ht : weight (v ∘ J.subtype) (φ 1) = multiplicity (subfield ρ J) s := by
    apply Int.cast_injective (α := qbar)
    rw [weight_cast hv.positive J.subtype_injective, map_one]
    have he := hv.fixed J.subtype J.subtype_injective
    rw [Subgroup.range_subtype] at he
    exact he
  rw [← he, ← ht]
  exact single_le_sum (f := fun χ => weight (v ∘ J.subtype) (φ χ))
    (fun _ _ => weight_nonneg _ _) (mem_univ _)

end Heilbronn

namespace Split

variable {F : Type} [Field F] [Fintype F] {K J : Subgroup SL(2,F)}

theorem affine_le {ρ : SL(2,F) →* Gal(M/ℚ)} {v : SL(2,F) → qbar} (hv : Heilbronn.Local ρ s v)
    (hu : Odd.translations F ≤ K) (hle : K ≤ J) (hb : J ≤ borel F) :
    multiplicity (subfield ρ J) s ≤ multiplicity (subfield ρ K) s := by
  apply hv.abelian hle
  intro x y
  apply hu
  let i := Subgroup.inclusion hb
  have he : projection F (i (x * y / (y * x))) = 1 := by
    rw [map_div, map_div, map_mul, map_mul, map_mul, map_mul, mul_comm, div_self']
  change (i (x * y / (y * x))).val ∈ Odd.translations F
  generalize i (x * y / (y * x)) = z at *
  obtain ⟨_,a,b,rfl⟩ := z
  rw [projection_upper] at he
  exact ⟨b,by rw [he]⟩

end Split
end TruthMines.ZetaMultiplicity
