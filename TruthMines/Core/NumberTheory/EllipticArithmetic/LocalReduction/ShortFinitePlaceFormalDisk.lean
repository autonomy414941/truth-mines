/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.UltrametricFormalDisk
public import TruthMines.Core.NumberTheory.EllipticArithmetic.ShortPointMaps
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.NumberFieldSmoothReduction
import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.FormalDiscFiniteIndex
import Mathlib.Analysis.Real.Sqrt
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Short-model formal discs over finite places of number fields

The identity disc on the genuine short Weierstrass point group over a number
field is an additive subgroup, by the existing ultrametric addition law.
Positive multiple clearing is the pullback of the finite quotient by the
identity specialization subgroup in the native completion. A single positive
multiple simultaneously works at all bad places.
-/

@[expose] public section

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain
open scoped BigOperators
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.Arith (PPlace)
open TruthMines.Core.NumberTheory.Arith.Local (integers)

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

theorem finitePlace_intCast_le_one {L : Type*} [Field L] [NumberField L]
    (v : FinitePlace L) (n : ℤ) :
    v (n : L) ≤ 1 := by
  exact (show IsNonarchimedean (fun x : L => v x) from FinitePlace.add_le v).apply_intCast_le_one
    (by simp) (map_one v) (map_neg_eq_map v)

/-- Membership in the `v`-adic formal disk `E₁(L_v) ∩ E(L) = {O} ∪ {(x, y) ∈ E(L) : 1 < v x}`. -/
def inFinitePlaceFormalDisk {L : Type*} [Field L] [NumberField L]
    (A B : ℤ) (v : FinitePlace L)
    (P : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point) : Prop :=
  P = 0 ∨ ∃ x y hns, P = Point.some x y hns ∧ 1 < v x

theorem inFinitePlaceFormalDisk_add {L : Type*} [Field L] [NumberField L] [DecidableEq L]
    (A B : ℤ) (v : FinitePlace L)
    {P₁ P₂ : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point}
    (h₁ : inFinitePlaceFormalDisk A B v P₁) (h₂ : inFinitePlaceFormalDisk A B v P₂) :
    inFinitePlaceFormalDisk A B v (P₁ + P₂) := by
  classical
  let Lv := v.maximalIdeal.adicCompletion L
  let emb : L →+* Lv := FinitePlace.embedding v.maximalIdeal
  have : CharZero Lv := charZero_of_injective_ringHom emb.injective
  have hnorm_eq : ∀ x : L, ‖emb x‖ = v x := FinitePlace.norm_embedding_eq v
  have hA : ‖(A : Lv)‖ ≤ 1 := by
    rw [← map_intCast emb A, hnorm_eq]; exact finitePlace_intCast_le_one v A
  have hB : ‖(B : Lv)‖ ≤ 1 := by
    rw [← map_intCast emb B, hnorm_eq]; exact finitePlace_intCast_le_one v B
  let r₀ : ℝ := Real.sqrt (1 / 2)
  have hr₀_0 : 0 ≤ r₀ := Real.sqrt_nonneg _
  have hr₀_1 : r₀ < 1 := by
    dsimp [r₀]
    rw [Real.sqrt_lt' zero_lt_one]
    norm_num
  have hto_disk : ∀ {Q : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point},
      inFinitePlaceFormalDisk A B v Q →
      inUltrametricFormalDisk (A : Lv) (B : Lv) r₀ (mapShortPointRingHom A B emb Q) := by
    intro Q hQ
    rcases hQ with rfl | ⟨x, y, hns, rfl, hvx⟩
    · exact Or.inl (map_zero (mapShortPointRingHom A B emb))
    · rw [mapShortPointRingHom_some]
      have hx_gt : 1 < ‖emb x‖ := by rwa [hnorm_eq]
      have hx_ge2 : 2 ≤ ‖emb x‖ :=
        FinitePlace.two_le_norm_of_one_lt_norm L (emb x) hx_gt
      have hns_v := shortNonsingular_map emb hns
      obtain ⟨_, _, _, hz_sq, _, _, _⟩ :=
        ultrametric_norm_y_sq_eq_cube_of_one_lt hA hB hns_v.1 hx_gt
      have hz_le : ‖-emb x / emb y‖ ≤ r₀ := by
        have hsq_le : ‖-emb x / emb y‖ ^ 2 ≤ r₀ ^ 2 := by
          rw [hz_sq]
          dsimp [r₀]
          rw [Real.sq_sqrt (by norm_num), one_div]
          exact inv_anti₀ (by norm_num) hx_ge2
        nlinarith [norm_nonneg (-emb x / emb y), hr₀_0]
      refine Or.inr ⟨emb x, emb y, hns_v, rfl, hx_gt, ?_⟩
      simpa only [nativeZ_some] using hz_le
  have hsum := (ultrametricFormalDisk_add hA hB hr₀_0 hr₀_1 (hto_disk h₁) (hto_disk h₂)).1
  rw [← map_add (mapShortPointRingHom A B emb) P₁ P₂] at hsum
  rcases hPP : P₁ + P₂ with _ | ⟨x₃, y₃, hns₃⟩
  · exact Or.inl rfl
  · rw [hPP, mapShortPointRingHom_some] at hsum
    rcases hsum with h0 | ⟨x', y', _, hpt, hx', _⟩
    · exact nomatch h0
    · obtain ⟨rfl, _⟩ := Point.some.inj hpt
      rw [hnorm_eq] at hx'
      exact Or.inr ⟨x₃, y₃, hns₃, rfl, hx'⟩

/-- The `v`-adic formal disk `E₁(L_v) ∩ E(L)` as an `AddSubgroup` of `E(L)`. -/
def finitePlaceFormalDiskSubgroup {L : Type*} [Field L] [NumberField L] [DecidableEq L]
    (A B : ℤ) (v : FinitePlace L) :
    AddSubgroup (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point where
  carrier := {P | inFinitePlaceFormalDisk A B v P}
  zero_mem' := Or.inl rfl
  add_mem' := inFinitePlaceFormalDisk_add A B v
  neg_mem' := by
    intro P hP
    rcases hP with rfl | ⟨x, y, hns, rfl, hvx⟩
    · exact Or.inl neg_zero
    · rw [Affine.Point.neg_some]
      exact Or.inr ⟨x, _, _, rfl, hvx⟩

private theorem short_disc_int_ne_zero {A B : ℤ}
    [hEll : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] :
    4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
  intro h0
  have hΔ : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).Δ =
      -16 * ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℚ) := by
    rw [shortWeierstrassCurve_Δ]
    push_cast; ring
  have hne : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).Δ ≠ 0 := hEll.isUnit.ne_zero
  rw [h0, Int.cast_zero, mul_zero] at hΔ
  exact hne hΔ

/-- At every finite place, every global point has a positive multiple in the
formal disc. Map to the native completion and use the existing finite quotient
by the identity-specialization subgroup, then pull membership back. -/
theorem exists_pos_nsmul_mem_formalDisk_at_place {L : Type*} [Field L] [NumberField L] [DecidableEq L]
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (v : FinitePlace L) (P : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point) :
    ∃ N : ℕ, 1 ≤ N ∧ N • P ∈ finitePlaceFormalDiskSubgroup A B v := by
  classical
  let z : TruthMines.Core.NumberTheory.Arith.FinPlace L := v.maximalIdeal
  let : Fact z.resPrime.val.Prime := ⟨z.resPrime.property⟩
  let vp : PPlace L z.resPrime.val := ⟨z, rfl⟩
  let K := vp.place.Completion
  let W := shortWeierstrassCurve (A : K) (B : K)
  let f : L →+* K := algebraMap L K
  have hW : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).map (algebraMap ℚ K) = W := by
    ext <;> simp [W, shortWeierstrassCurve]
  let : W.IsElliptic := hW ▸
    (inferInstance : ((shortWeierstrassCurve (A : ℚ) (B : ℚ)).map (algebraMap ℚ K)).IsElliptic)
  let : W.IsIntegral (integers K) := by
    refine ⟨⟨shortWeierstrassCurve (A : integers K) (B : integers K), ?_⟩⟩
    ext <;> simp [W, shortWeierstrassCurve, WeierstrassCurve.baseChange]
  have hnorm (x : L) : ‖f x‖ ^ z.deg = v x := by
    change ‖algebraMap L vp.place.Completion x‖ ^ z.deg = v x
    rw [vp.place.norm_algebraMap]
    change z.abv x ^ z.deg = v x
    rw [z.abv_pow_deg]
    change NumberField.FinitePlace.equivHeightOneSpectrum.symm
      (NumberField.FinitePlace.equivHeightOneSpectrum v) x = v x
    rw [Equiv.symm_apply_apply]
  let H := placeNativeFormalDisc vp W
  let : Finite (W.toAffine.Point ⧸ H) :=
    nativeInftyCoset_finiteQuotient W H (fun _ h => h)
  let F := mapShortPointRingHom A B f
  let q := QuotientAddGroup.mk' H (F P)
  let N := addOrderOf q
  have hN : 1 ≤ N := addOrderOf_pos q
  have hmem : F (N • P) ∈ H := by
    rw [← QuotientAddGroup.eq_zero_iff]
    change QuotientAddGroup.mk' H (F (N • P)) = 0
    rw [map_nsmul, map_nsmul]
    exact addOrderOf_nsmul_eq_zero q
  refine ⟨N, hN, ?_⟩
  change inFinitePlaceFormalDisk A B v (N • P)
  rcases hNP : N • P with _ | ⟨x, y, hns⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨x, y, hns, rfl, ?_⟩
    rw [hNP] at hmem
    dsimp only [F] at hmem
    rw [mapShortPointRingHom_some] at hmem
    have hspec : nativeProjectiveSpecializesInfinity W
        (Point.some (f x) (f y) (shortNonsingular_map f hns)) := hmem
    have hred := (nativeProjectiveSpecializesInfinity_iff W _).mp hspec
    have hy : 1 < ‖f y‖ := (reduces_infinity_affine_iff.mp hred).1
    have hx : 1 < ‖f x‖ := by
      by_contra! hle
      exact (not_lt_of_ge (norm_y_le_one_of_integral_x W (normIntegral_of_isIntegral W)
        (shortNonsingular_map f hns).1 hle)) hy
    rw [← hnorm x]
    exact one_lt_pow₀ hx z.deg_pos.ne'

/-- Simultaneous bad-place formal-disk clearing across all finite places `v : FinitePlace L` with
`v (2 * (4 A³ + 27 B²)) < 1`. -/
theorem exists_pos_nsmul_mem_bad_formalDisk {L : Type*} [Field L] [NumberField L] [DecidableEq L]
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (P : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ v : FinitePlace L, v ((2 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : L) < 1 →
        N • P ∈ finitePlaceFormalDiskSubgroup A B v := by
  classical
  let D_bad : ℤ := 2 * (4 * A ^ 3 + 27 * B ^ 2)
  have hD_ne : (D_bad : L) ≠ 0 :=
    Int.cast_ne_zero.mpr (mul_ne_zero two_ne_zero short_disc_int_ne_zero)
  have hfin_bad : ({v : FinitePlace L | v (D_bad : L) < 1}).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hD_ne).subset fun v hv ↦ ?_
    change v (D_bad : L) ≠ 1
    exact ne_of_lt hv
  let S_bad : Finset (FinitePlace L) := hfin_bad.toFinset
  choose nFn hnFn_ge1 hnFn_mem using fun v : FinitePlace L ↦
    exists_pos_nsmul_mem_formalDisk_at_place (A := A) (B := B) v P
  refine ⟨∏ v ∈ S_bad, nFn v, ?_, fun v hv ↦ ?_⟩
  · exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Finset.prod_pos fun v _ ↦ by linarith [hnFn_ge1 v]))
  · have hv_mem : v ∈ S_bad := hfin_bad.mem_toFinset.mpr hv
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem nFn hv_mem
    rw [hk, mul_comm, mul_nsmul']
    exact nsmul_mem (hnFn_mem v) k

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

end
