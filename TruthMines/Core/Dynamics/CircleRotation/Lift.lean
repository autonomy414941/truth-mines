/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Instances.ZMultiples
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.UniformSpace.Compact

set_option autoImplicit false

/-!
# Degree-1 Lifts and Orientation-Preserving Circle Homeomorphisms

This module bridges Mathlib's `CircleDeg1Lift` / `CircleDeg1Liftˣ` with homeomorphisms of the
unit additive circle `AddCircle (1 : ℝ)` (`ℝ / ℤ`), establishing the topological lifting and
degree classification results underlying Poincaré's theory of circle homeomorphisms
(Katok–Hasselblatt 1995, §11.1; de Melo–van Strien 1993, Chapter I, §1; Brin–Stuck 2002, §7.1):

* `continuous_of_units`, `strictMono_of_units`, `toHomeomorphReal`: every unit `F : CircleDeg1Liftˣ`
  is a continuous, strictly increasing homeomorphism `ℝ ≃ₜ ℝ`.
* `abs_sub_sub_le_one`, `abs_sub_sub_lt_one`: bounded oscillation of the displacement `x ↦ F x - x`.
* `toCircleMap` and `toCircleHomeomorph`: canonical descent of continuous `CircleDeg1Lift` maps
  to `C(AddCircle (1 : ℝ), AddCircle (1 : ℝ))`, and of `CircleDeg1Liftˣ` to circle homeomorphisms
  `AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)`, respecting composition, inverses, and iterates.
* `existsUnique_continuous_lift`, `exists_degree_of_continuous_lift`, `lift_unique_up_to_int`:
  universal covering lifting of continuous circle maps via `AddCircle.isCoveringMap_coe`, existence
  of an integer degree `d`, and uniqueness of lifts up to integer translation.
* `exists_homeomorph_lift`, `degree_eq_one_or_neg_one_of_homeomorph_lift`: every circle
  homeomorphism `f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)` lifts to a homeomorphism `ℝ ≃ₜ ℝ`
  of degree `+1` (strictly increasing, orientation-preserving) or `-1` (strictly decreasing,
  orientation-reversing).
* `IsOrientationPreserving`, `IsOrientationReversing`, `isOrientationPreserving_or_reversing`,
  `not_isOrientationPreserving_and_reversing`, and `toCircleHomeomorph_eq_iff`: exact
  correspondence between orientation-preserving circle homeomorphisms and `CircleDeg1Liftˣ`
  modulo integer translations `ℤ`.
-/

@[expose] public section

open Filter Set Function
open scoped Topology

namespace TruthMines.Core.Dynamics.CircleRotation

/-! ### Basic regularity and oscillation bounds for `CircleDeg1Lift` and `CircleDeg1Liftˣ` -/

lemma bijective_of_units (F : CircleDeg1Liftˣ) : Function.Bijective (F : ℝ → ℝ) :=
  CircleDeg1Lift.isUnit_iff_bijective.mp F.isUnit

lemma strictMono_of_units (F : CircleDeg1Liftˣ) : StrictMono (F : ℝ → ℝ) :=
  (F : CircleDeg1Lift).strictMono_iff_injective.mpr (bijective_of_units F).1

lemma surjective_of_units (F : CircleDeg1Liftˣ) : Function.Surjective (F : ℝ → ℝ) :=
  (bijective_of_units F).2

lemma continuous_of_units (F : CircleDeg1Liftˣ) : Continuous (F : ℝ → ℝ) :=
  (F : CircleDeg1Lift).continuous_iff_surjective.mpr (surjective_of_units F)

/-- A unit `F : CircleDeg1Liftˣ` defines a homeomorphism of `ℝ`. -/
def toHomeomorphReal (F : CircleDeg1Liftˣ) : ℝ ≃ₜ ℝ where
  toFun := F
  invFun := (F⁻¹ : CircleDeg1Liftˣ)
  left_inv := CircleDeg1Lift.units_inv_apply_apply F
  right_inv := CircleDeg1Lift.units_apply_inv_apply F
  continuous_toFun := continuous_of_units F
  continuous_invFun := continuous_of_units F⁻¹

@[simp]
lemma coe_toHomeomorphReal (F : CircleDeg1Liftˣ) : ⇑(toHomeomorphReal F) = (F : ℝ → ℝ) :=
  rfl

@[simp]
lemma toHomeomorphReal_symm (F : CircleDeg1Liftˣ) :
    (toHomeomorphReal F).symm = toHomeomorphReal F⁻¹ :=
  rfl

@[simp]
lemma toHomeomorphReal_one : toHomeomorphReal 1 = Homeomorph.refl ℝ := by
  ext x
  rfl

lemma toHomeomorphReal_mul (F G : CircleDeg1Liftˣ) :
    toHomeomorphReal (F * G) = (toHomeomorphReal G).trans (toHomeomorphReal F) := by
  ext x
  rfl

/-- For any `F : CircleDeg1Lift`, the displacement `x ↦ F x - x` oscillates by at most `1`. -/
theorem abs_sub_sub_le_one (F : CircleDeg1Lift) (x y : ℝ) :
    |(F x - x) - (F y - y)| ≤ 1 := by
  have h1 : ∀ a b : ℝ, (F a - a) - (F b - b) ≤ 1 := by
    intro a b
    have hfa : F (Int.fract a) - Int.fract a = F a - a := F.map_fract_sub_fract_eq a
    have hfb : F (Int.fract b) - Int.fract b = F b - b := F.map_fract_sub_fract_eq b
    rw [← hfa, ← hfb]
    set u := Int.fract a
    set v := Int.fract b
    have hu0 : 0 ≤ u := Int.fract_nonneg a
    have hu1 : u < 1 := Int.fract_lt_one a
    have hv0 : 0 ≤ v := Int.fract_nonneg b
    have hv1 : v < 1 := Int.fract_lt_one b
    by_cases huv : u ≤ v
    · have hF : F u ≤ F v := F.mono huv
      linarith
    · have hvu : v < u := not_le.mp huv
      have hF : F u ≤ F (v + 1) := F.mono (by linarith)
      rw [F.map_add_one] at hF
      linarith
  exact abs_le.mpr ⟨by linarith [h1 y x], h1 x y⟩

/-- For any strictly monotone `F : CircleDeg1Lift` (in particular any unit `F : CircleDeg1Liftˣ`),
the displacement `x ↦ F x - x` oscillates by strictly less than `1`. -/
theorem abs_sub_sub_lt_one_of_strictMono {F : CircleDeg1Lift} (hF : StrictMono F) (x y : ℝ) :
    |(F x - x) - (F y - y)| < 1 := by
  have h1 : ∀ a b : ℝ, (F a - a) - (F b - b) < 1 := by
    intro a b
    have hfa : F (Int.fract a) - Int.fract a = F a - a := F.map_fract_sub_fract_eq a
    have hfb : F (Int.fract b) - Int.fract b = F b - b := F.map_fract_sub_fract_eq b
    rw [← hfa, ← hfb]
    set u := Int.fract a
    set v := Int.fract b
    have hu0 : 0 ≤ u := Int.fract_nonneg a
    have hu1 : u < 1 := Int.fract_lt_one a
    have hv0 : 0 ≤ v := Int.fract_nonneg b
    have hv1 : v < 1 := Int.fract_lt_one b
    by_cases huv : u ≤ v
    · have hF' : F u ≤ F v := hF.monotone huv
      linarith
    · have hvu : v < u := not_le.mp huv
      have hF' : F u < F (v + 1) := hF (by linarith)
      rw [F.map_add_one] at hF'
      linarith
  exact abs_lt.mpr ⟨by linarith [h1 y x], h1 x y⟩

theorem abs_sub_sub_lt_one (F : CircleDeg1Liftˣ) (x y : ℝ) :
    |(F x - x) - (F y - y)| < 1 :=
  abs_sub_sub_lt_one_of_strictMono (strictMono_of_units F) x y

/-- Every continuous `CircleDeg1Lift` is uniformly continuous on `ℝ` because `x ↦ F x - x` is
continuous and `1`-periodic. -/
theorem uniformContinuous_of_continuous {F : CircleDeg1Lift} (hF : Continuous F) :
    UniformContinuous F := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 2) := isCompact_Icc
  have huc := IsCompact.uniformContinuousOn_of_continuous hcomp hF.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδpos, hδ⟩ := huc ε hε
  refine ⟨min δ 1, lt_min hδpos zero_lt_one, ?_⟩
  intro x y hxy
  have hxy_lt1 : |x - y| < 1 := lt_of_lt_of_le (by simpa [Real.dist_eq] using hxy) (min_le_right _ _)
  have hxy_ltδ : |x - y| < δ := lt_of_lt_of_le (by simpa [Real.dist_eq] using hxy) (min_le_left _ _)
  set k : ℤ := ⌊min x y⌋
  have hx_mem : x - k ∈ Set.Icc (0 : ℝ) 2 := by
    have hk_le : (k : ℝ) ≤ min x y := Int.floor_le _
    have hlt_k : min x y < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hmin_le : min x y ≤ x := min_le_left x y
    have hx_le : x ≤ min x y + 1 := by
      cases le_total x y with
      | inl h => rw [min_eq_left h]; linarith
      | inr h => rw [min_eq_right h]; linarith [(abs_lt.mp hxy_lt1).2]
    exact ⟨by linarith, by linarith⟩
  have hy_mem : y - k ∈ Set.Icc (0 : ℝ) 2 := by
    have hk_le : (k : ℝ) ≤ min x y := Int.floor_le _
    have hlt_k : min x y < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hmin_le : min x y ≤ y := min_le_right x y
    have hy_le : y ≤ min x y + 1 := by
      cases le_total x y with
      | inl h => rw [min_eq_left h]; linarith [(abs_lt.mp hxy_lt1).1]
      | inr h => rw [min_eq_right h]; linarith
    exact ⟨by linarith, by linarith⟩
  have hdist_shift : dist (x - k) (y - k) < δ := by
    simpa [Real.dist_eq, sub_sub_sub_cancel_right] using hxy_ltδ
  have hres := hδ (x - k) hx_mem (y - k) hy_mem hdist_shift
  simpa [Real.dist_eq, F.map_sub_int, sub_sub_sub_cancel_right] using hres

/-! ### Descent to `AddCircle (1 : ℝ)` -/

lemma addCircle_coe_eq_iff (x y : ℝ) :
    (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) ↔ ∃ k : ℤ, y = x + k := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    linarith
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    simp [zsmul_eq_mul]

/-- A continuous `CircleDeg1Lift` descends to a continuous self-map of `AddCircle (1 : ℝ)`. -/
def toCircleMap (F : CircleDeg1Lift) (hF : Continuous F) :
    C(AddCircle (1 : ℝ), AddCircle (1 : ℝ)) where
  toFun := Quotient.lift (fun x : ℝ => (F x : AddCircle (1 : ℝ))) fun x y hxy => by
    have hcoe : (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) := Quotient.sound hxy
    obtain ⟨k, rfl⟩ := (addCircle_coe_eq_iff x y).mp hcoe
    simp only [F.map_add_int, AddCircle.coe_add]
    have hk : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨k, by simp⟩
    rw [hk, add_zero]
  continuous_toFun := ((AddCircle.continuous_mk' (1 : ℝ)).comp hF).quotient_lift _

@[simp]
lemma toCircleMap_coe (F : CircleDeg1Lift) (hF : Continuous F) (x : ℝ) :
    toCircleMap F hF (x : AddCircle (1 : ℝ)) = (F x : AddCircle (1 : ℝ)) :=
  rfl

theorem toCircleMap_surjective (F : CircleDeg1Lift) (hF : Continuous F) :
    Function.Surjective (toCircleMap F hF) := by
  intro z
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨x, hx⟩ := (F.continuous_iff_surjective.mp hF) y
  exact ⟨(x : AddCircle (1 : ℝ)), by simp [toCircleMap_coe, hx]⟩

/-- A unit `F : CircleDeg1Liftˣ` descends to an orientation-preserving homeomorphism of
`AddCircle (1 : ℝ)`. -/
def toCircleHomeomorph (F : CircleDeg1Liftˣ) :
    AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ) where
  toFun := toCircleMap (F : CircleDeg1Lift) (continuous_of_units F)
  invFun := toCircleMap ((F⁻¹ : CircleDeg1Liftˣ) : CircleDeg1Lift) (continuous_of_units F⁻¹)
  left_inv z := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    change ((F⁻¹ : CircleDeg1Liftˣ) (F x) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ))
    rw [CircleDeg1Lift.units_inv_apply_apply]
  right_inv z := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    change (F ((F⁻¹ : CircleDeg1Liftˣ) x) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ))
    rw [CircleDeg1Lift.units_apply_inv_apply]
  continuous_toFun := (toCircleMap (F : CircleDeg1Lift) (continuous_of_units F)).continuous
  continuous_invFun :=
    (toCircleMap ((F⁻¹ : CircleDeg1Liftˣ) : CircleDeg1Lift) (continuous_of_units F⁻¹)).continuous

@[simp]
lemma toCircleHomeomorph_coe (F : CircleDeg1Liftˣ) (x : ℝ) :
    toCircleHomeomorph F (x : AddCircle (1 : ℝ)) = (F x : AddCircle (1 : ℝ)) :=
  rfl

@[simp]
lemma toCircleHomeomorph_one : toCircleHomeomorph 1 = Homeomorph.refl (AddCircle (1 : ℝ)) := by
  ext z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  rfl

lemma toCircleHomeomorph_mul (F G : CircleDeg1Liftˣ) :
    toCircleHomeomorph (F * G) = (toCircleHomeomorph G).trans (toCircleHomeomorph F) := by
  ext z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  rfl

lemma toCircleHomeomorph_mul_apply (F G : CircleDeg1Liftˣ) (z : AddCircle (1 : ℝ)) :
    toCircleHomeomorph (F * G) z = toCircleHomeomorph F (toCircleHomeomorph G z) := by
  rw [toCircleHomeomorph_mul, Homeomorph.trans_apply]

@[simp]
lemma toCircleHomeomorph_inv (F : CircleDeg1Liftˣ) :
    toCircleHomeomorph F⁻¹ = (toCircleHomeomorph F).symm :=
  rfl

lemma toCircleHomeomorph_pow_coe (F : CircleDeg1Liftˣ) (n : ℕ) (x : ℝ) :
    (toCircleHomeomorph F)^[n] (x : AddCircle (1 : ℝ)) =
      ((F ^ n : CircleDeg1Liftˣ) x : AddCircle (1 : ℝ)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, toCircleHomeomorph_coe]
    change (F ((F ^ n : CircleDeg1Liftˣ) x) : AddCircle (1 : ℝ)) = _
    rw [pow_succ']
    rfl

lemma toCircleHomeomorph_symm_iterate_coe (F : CircleDeg1Liftˣ) (n : ℕ) (x : ℝ) :
    ((toCircleHomeomorph F).symm)^[n] (x : AddCircle (1 : ℝ)) =
      ((F ^ (-(n : ℤ)) : CircleDeg1Liftˣ) x : AddCircle (1 : ℝ)) := by
  rw [← toCircleHomeomorph_inv, toCircleHomeomorph_pow_coe, zpow_neg, zpow_natCast, inv_pow]

@[simp]
lemma toCircleHomeomorph_translate (α : ℝ) (z : AddCircle (1 : ℝ)) :
    toCircleHomeomorph (CircleDeg1Lift.translate (Multiplicative.ofAdd α)) z =
      z + (α : AddCircle (1 : ℝ)) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [toCircleHomeomorph_coe, CircleDeg1Lift.translate_apply, AddCircle.coe_add, add_comm]

/-! ### Universal covering lifting and degree classification of circle homeomorphisms -/

private lemma exists_const_int_of_continuous_sub_mem_int {g : ℝ → ℝ} (hg : Continuous g)
    (hint : ∀ x : ℝ, ∃ k : ℤ, g x = k) : ∃ k : ℤ, ∀ x : ℝ, g x = k := by
  obtain ⟨k₀, hk₀⟩ := hint 0
  refine ⟨k₀, fun x => ?_⟩
  by_contra hne
  have hopen_eq : IsOpen {y : ℝ | g y = (k₀ : ℝ)} := by
    have hpre : {y : ℝ | g y = (k₀ : ℝ)} = g ⁻¹' Set.Ioo ((k₀ : ℝ) - 1) ((k₀ : ℝ) + 1) := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo]
      obtain ⟨ky, hky⟩ := hint y
      rw [hky]
      constructor
      · intro h; rw [h]; constructor <;> linarith
      · rintro ⟨h1, h2⟩
        have h1' : k₀ - 1 < ky := by exact_mod_cast h1
        have h2' : ky < k₀ + 1 := by exact_mod_cast h2
        have : ky = k₀ := by omega
        exact_mod_cast this
    rw [hpre]
    exact isOpen_Ioo.preimage hg
  have hclosed_eq : IsClosed {y : ℝ | g y = (k₀ : ℝ)} :=
    isClosed_singleton.preimage hg
  have huniv := isClopen_iff.mp ⟨hclosed_eq, hopen_eq⟩
  rcases huniv with hempty | hfull
  · have h0 : (0 : ℝ) ∈ ({y : ℝ | g y = (k₀ : ℝ)} : Set ℝ) := hk₀
    rw [hempty] at h0
    exact h0
  · have hx : x ∈ ({y : ℝ | g y = (k₀ : ℝ)} : Set ℝ) := by rw [hfull]; trivial
    exact hne hx

/-- **Universal covering lifting theorem for continuous self-maps of `AddCircle (1 : ℝ)`**:
every continuous map `f : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ))` and basepoint lift `a` of `f 0`
determine a unique continuous lift `F : C(ℝ, ℝ)` with `F 0 = a` and `(F x : AddCircle 1) = f x`. -/
theorem existsUnique_continuous_lift (f : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ)))
    {a : ℝ} (ha : (a : AddCircle (1 : ℝ)) = f 0) :
    ∃! F : C(ℝ, ℝ), (∀ x : ℝ, (F x : AddCircle (1 : ℝ)) = f (x : AddCircle (1 : ℝ))) ∧ F 0 = a := by
  have hcov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.isCoveringMap_coe (1 : ℝ)
  let f' : C(ℝ, AddCircle (1 : ℝ)) :=
    f.comp ⟨((↑) : ℝ → AddCircle (1 : ℝ)), AddCircle.continuous_mk' (1 : ℝ)⟩
  have ha' : ((a : ℝ) : AddCircle (1 : ℝ)) = f' 0 := by
    change (a : AddCircle (1 : ℝ)) = f ((0 : ℝ) : AddCircle (1 : ℝ))
    rw [AddCircle.coe_zero, ha]
  obtain ⟨F, ⟨hF0, hFlift⟩, huniq⟩ := hcov.existsUnique_continuousMap_lifts f' 0 a ha'
  refine ⟨F, ⟨fun x => congr_fun hFlift x, hF0⟩, ?_⟩
  rintro G ⟨hGlift, hG0⟩
  exact huniq G ⟨hG0, funext hGlift⟩

/-- Any two continuous lifts of the same continuous map `AddCircle (1 : ℝ) → AddCircle (1 : ℝ)`
differ by a constant integer. -/
theorem lift_unique_up_to_int {f : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ))} {F₁ F₂ : C(ℝ, ℝ)}
    (h₁ : ∀ x : ℝ, (F₁ x : AddCircle (1 : ℝ)) = f (x : AddCircle (1 : ℝ)))
    (h₂ : ∀ x : ℝ, (F₂ x : AddCircle (1 : ℝ)) = f (x : AddCircle (1 : ℝ))) :
    ∃ k : ℤ, ∀ x : ℝ, F₂ x = F₁ x + k := by
  have hsub : ∃ k : ℤ, ∀ x : ℝ, F₂ x - F₁ x = k := by
    apply exists_const_int_of_continuous_sub_mem_int (g := fun x => F₂ x - F₁ x)
      (F₂.continuous.sub F₁.continuous)
    intro x
    have hcoe : (F₁ x : AddCircle (1 : ℝ)) = (F₂ x : AddCircle (1 : ℝ)) := (h₁ x).trans (h₂ x).symm
    obtain ⟨k, hk⟩ := (addCircle_coe_eq_iff (F₁ x) (F₂ x)).mp hcoe
    exact ⟨k, by linarith⟩
  obtain ⟨k, hk⟩ := hsub
  exact ⟨k, fun x => by linarith [hk x]⟩

/-- Every continuous lift `F : C(ℝ, ℝ)` of a continuous circle map has an integer degree `d` such
that `F (x + 1) = F x + d` for all `x : ℝ`. -/
theorem exists_degree_of_continuous_lift {f : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ))}
    {F : C(ℝ, ℝ)}
    (hF : ∀ x : ℝ, (F x : AddCircle (1 : ℝ)) = f (x : AddCircle (1 : ℝ))) :
    ∃ d : ℤ, ∀ x : ℝ, F (x + 1) = F x + d := by
  have hsub : ∃ d : ℤ, ∀ x : ℝ, F (x + 1) - F x = d := by
    apply exists_const_int_of_continuous_sub_mem_int (g := fun x => F (x + 1) - F x)
      ((F.continuous.comp (continuous_id.add continuous_const)).sub F.continuous)
    intro x
    have hcoe : (F x : AddCircle (1 : ℝ)) = (F (x + 1) : AddCircle (1 : ℝ)) := by
      rw [hF x, hF (x + 1), AddCircle.coe_add_period]
    obtain ⟨d, hd⟩ := (addCircle_coe_eq_iff (F x) (F (x + 1))).mp hcoe
    exact ⟨d, by linarith⟩
  obtain ⟨d, hd⟩ := hsub
  exact ⟨d, fun x => by linarith [hd x]⟩

private lemma map_add_int_of_degree {F : ℝ → ℝ} {d : ℤ} (hdeg : ∀ x : ℝ, F (x + 1) = F x + d) :
    ∀ (x : ℝ) (k : ℤ), F (x + k) = F x + k * d := by
  intro x k
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hstep : F (x + ((n : ℤ) + 1 : ℤ)) = F (x + (n : ℤ) + 1) := by push_cast; ring_nf
    rw [hstep, hdeg, ih]
    push_cast
    ring
  | pred n ih =>
    have hstep : F (x + (-(n : ℤ) - 1 : ℤ) + 1) = F (x + (-(n : ℤ) : ℤ)) := by
      push_cast; ring_nf
    have h := hdeg (x + (-(n : ℤ) - 1 : ℤ))
    rw [hstep, ih] at h
    push_cast at h ⊢
    linarith

/-- Every circle homeomorphism `f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)` lifts to a
homeomorphism `F : ℝ ≃ₜ ℝ` passing through any chosen lift `a` of `f 0`. -/
theorem exists_homeomorph_lift (f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ))
    {a : ℝ} (ha : (a : AddCircle (1 : ℝ)) = f 0) :
    ∃ F : ℝ ≃ₜ ℝ, (∀ x : ℝ, (F x : AddCircle (1 : ℝ)) = f (x : AddCircle (1 : ℝ))) ∧ F 0 = a := by
  obtain ⟨F, ⟨hFlift, hF0⟩, _⟩ := existsUnique_continuous_lift ⟨f, f.continuous⟩ ha
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (f.symm 0)
  obtain ⟨G₀, ⟨hG₀lift, _⟩, _⟩ := existsUnique_continuous_lift ⟨f.symm, f.symm.continuous⟩ hb
  have hGF0 : (G₀ (F 0) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [hG₀lift, hFlift]
    exact f.symm_apply_apply ((0 : ℝ) : AddCircle (1 : ℝ))
  obtain ⟨k, hk⟩ := (addCircle_coe_eq_iff (G₀ (F 0)) 0).mp hGF0
  let G : C(ℝ, ℝ) := ⟨fun x => G₀ x + k, G₀.continuous.add continuous_const⟩
  have hGlift : ∀ x : ℝ, (G x : AddCircle (1 : ℝ)) = f.symm (x : AddCircle (1 : ℝ)) := by
    intro x
    change ((G₀ x + (k : ℝ) : ℝ) : AddCircle (1 : ℝ)) = f.symm (x : AddCircle (1 : ℝ))
    rw [AddCircle.coe_add, hG₀lift]
    have hk0 : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨k, by simp⟩
    rw [hk0, add_zero]
    rfl
  have hGF : ∀ x : ℝ, G (F x) = x := by
    obtain ⟨c, hc⟩ := lift_unique_up_to_int (f := ContinuousMap.id _)
      (F₁ := ContinuousMap.id ℝ) (F₂ := G.comp F)
      (fun _ => rfl) (fun x => by simp [hGlift, hFlift])
    have hc0 : (c : ℝ) = 0 := by
      have h0 := hc 0
      simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, zero_add] at h0
      have hGF0' : G (F 0) = 0 := by change G₀ (F 0) + k = 0; linarith
      linarith
    intro x
    simpa [hc0] using hc x
  have hFG : ∀ x : ℝ, F (G x) = x := by
    obtain ⟨c, hc⟩ := lift_unique_up_to_int (f := ContinuousMap.id _)
      (F₁ := ContinuousMap.id ℝ) (F₂ := F.comp G)
      (fun _ => rfl) (fun x => by simp [hFlift, hGlift])
    have hc0 : (c : ℝ) = 0 := by
      have h0 := hc a
      simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply] at h0
      have hGa : G a = 0 := by rw [← hF0]; exact hGF 0
      rw [hGa, hF0] at h0
      linarith
    intro x
    simpa [hc0] using hc x
  refine ⟨{
    toFun := F
    invFun := G
    left_inv := hGF
    right_inv := hFG
    continuous_toFun := F.continuous
    continuous_invFun := G.continuous
  }, hFlift, hF0⟩

/-- Every continuous lift `F : ℝ ≃ₜ ℝ` of a circle homeomorphism has degree `+1` (strictly
increasing) or `-1` (strictly decreasing). -/
theorem degree_eq_one_or_neg_one_of_homeomorph_lift
    {f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)} {F : ℝ ≃ₜ ℝ}
    (hF : ∀ x : ℝ, (F x : AddCircle (1 : ℝ)) = f (x : AddCircle (1 : ℝ))) :
    (∀ x : ℝ, F (x + 1) = F x + 1) ∨ (∀ x : ℝ, F (x + 1) = F x - 1) := by
  obtain ⟨d, hd⟩ := exists_degree_of_continuous_lift (f := ⟨f, f.continuous⟩)
    (F := ⟨F, F.continuous⟩) hF
  have hFinv_lift : ∀ x : ℝ, (F.symm x : AddCircle (1 : ℝ)) = f.symm (x : AddCircle (1 : ℝ)) := by
    intro x
    have h1 := hF (F.symm x)
    rw [Homeomorph.apply_symm_apply] at h1
    calc
      (F.symm x : AddCircle (1 : ℝ)) = f.symm (f (F.symm x : AddCircle (1 : ℝ))) :=
        (f.symm_apply_apply _).symm
      _ = f.symm (x : AddCircle (1 : ℝ)) := by rw [← h1]
  obtain ⟨e, he⟩ := exists_degree_of_continuous_lift (f := ⟨f.symm, f.symm.continuous⟩)
    (F := ⟨F.symm, F.symm.continuous⟩) hFinv_lift
  have hd' : ∀ x : ℝ, F (x + 1) = F x + d := hd
  have he' : ∀ x : ℝ, F.symm (x + 1) = F.symm x + e := he
  have hmul : (d : ℝ) * (e : ℝ) = 1 := by
    have h1 := map_add_int_of_degree he' (F 0) d
    have h2 : F.symm (F 0 + d) = F.symm (F (0 + 1)) := by rw [hd' 0]
    rw [h2, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply] at h1
    linarith
  have hmulZ : d * e = 1 := by exact_mod_cast hmul
  have hd_cases : d = 1 ∨ d = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hmulZ
  rcases hd_cases with rfl | rfl
  · left; intro x; simpa using hd' x
  · right; intro x; have := hd' x; push_cast at this; linarith

lemma strictMono_of_homeomorph_lift_deg_one {F : ℝ ≃ₜ ℝ}
    (hdeg : ∀ x : ℝ, F (x + 1) = F x + 1) : StrictMono F := by
  rcases F.continuous.strictMono_of_inj F.injective with hmono | hanti
  · exact hmono
  · exfalso
    have hlt : F (0 + 1) < F 0 := hanti (by linarith)
    linarith [hdeg 0]

lemma strictAnti_of_homeomorph_lift_deg_neg_one {F : ℝ ≃ₜ ℝ}
    (hdeg : ∀ x : ℝ, F (x + 1) = F x - 1) : StrictAnti F := by
  rcases F.continuous.strictMono_of_inj F.injective with hmono | hanti
  · exfalso
    have hlt : F 0 < F (0 + 1) := hmono (by linarith)
    linarith [hdeg 0]
  · exact hanti

/-- Package a homeomorphism `F : ℝ ≃ₜ ℝ` satisfying `F (x + 1) = F x + 1` as a unit
`CircleDeg1Liftˣ`. -/
def unitsOfHomeomorphDegOne (F : ℝ ≃ₜ ℝ)
    (hdeg : ∀ x : ℝ, F (x + 1) = F x + 1) : CircleDeg1Liftˣ :=
  have hdeg_symm : ∀ x : ℝ, F.symm (x + 1) = F.symm x + 1 := fun x => by
    apply F.injective
    rw [Homeomorph.apply_symm_apply, hdeg, Homeomorph.apply_symm_apply]
  { val := ⟨⟨F, (strictMono_of_homeomorph_lift_deg_one hdeg).monotone⟩, hdeg⟩
    inv := ⟨⟨F.symm, (strictMono_of_homeomorph_lift_deg_one hdeg_symm).monotone⟩, hdeg_symm⟩
    val_inv := CircleDeg1Lift.ext F.apply_symm_apply
    inv_val := CircleDeg1Lift.ext F.symm_apply_apply }

@[simp]
lemma coe_unitsOfHomeomorphDegOne (F : ℝ ≃ₜ ℝ) (hdeg : ∀ x : ℝ, F (x + 1) = F x + 1) (x : ℝ) :
    (unitsOfHomeomorphDegOne F hdeg) x = F x :=
  rfl

/-! ### Orientation-preserving and orientation-reversing circle homeomorphisms -/

/-- A homeomorphism `f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)` is **orientation-preserving**
if it is induced by a degree-`+1` lift `F : CircleDeg1Liftˣ`. -/
def IsOrientationPreserving (f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) : Prop :=
  ∃ F : CircleDeg1Liftˣ, toCircleHomeomorph F = f

/-- A homeomorphism `f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)` is **orientation-reversing**
if it admits a continuous lift `F : ℝ ≃ₜ ℝ` of degree `-1`, i.e. `F (x + 1) = F x - 1`. -/
def IsOrientationReversing (f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) : Prop :=
  ∃ F : ℝ ≃ₜ ℝ,
    (∀ x : ℝ, (F x : AddCircle (1 : ℝ)) = f (x : AddCircle (1 : ℝ))) ∧
    (∀ x : ℝ, F (x + 1) = F x - 1)

theorem isOrientationPreserving_toCircleHomeomorph (F : CircleDeg1Liftˣ) :
    IsOrientationPreserving (toCircleHomeomorph F) :=
  ⟨F, rfl⟩

/-- Every circle homeomorphism is either orientation-preserving or orientation-reversing. -/
theorem isOrientationPreserving_or_reversing (f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) :
    IsOrientationPreserving f ∨ IsOrientationReversing f := by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (f 0)
  obtain ⟨F, hFlift, _⟩ := exists_homeomorph_lift f ha
  rcases degree_eq_one_or_neg_one_of_homeomorph_lift hFlift with hpos | hneg
  · left
    refine ⟨unitsOfHomeomorphDegOne F hpos, ?_⟩
    ext z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact hFlift x
  · right
    exact ⟨F, hFlift, hneg⟩

/-- No circle homeomorphism is both orientation-preserving and orientation-reversing. -/
theorem not_isOrientationPreserving_and_reversing (f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) :
    ¬ (IsOrientationPreserving f ∧ IsOrientationReversing f) := by
  rintro ⟨⟨F₁, rfl⟩, ⟨F₂, hF₂lift, hF₂deg⟩⟩
  obtain ⟨k, hk⟩ := lift_unique_up_to_int
    (f := ⟨toCircleHomeomorph F₁, (toCircleHomeomorph F₁).continuous⟩)
    (F₁ := ⟨toHomeomorphReal F₁, (toHomeomorphReal F₁).continuous⟩)
    (F₂ := ⟨F₂, F₂.continuous⟩)
    (fun x => rfl) hF₂lift
  have h0 := hk 0
  have h1 := hk 1
  have hdeg1 : (F₁ : CircleDeg1Lift) (0 + 1) = (F₁ : CircleDeg1Lift) 0 + 1 :=
    (F₁ : CircleDeg1Lift).map_add_one 0
  have hdeg2 : F₂ (0 + 1) = F₂ 0 - 1 := hF₂deg 0
  change F₂ 0 = (F₁ : CircleDeg1Lift) 0 + k at h0
  change F₂ 1 = (F₁ : CircleDeg1Lift) 1 + k at h1
  rw [zero_add] at hdeg1 hdeg2
  linarith

/-- Two units `F₁, F₂ : CircleDeg1Liftˣ` induce the same circle homeomorphism if and only if they
differ by an integer translation (`0 → ℤ → CircleDeg1Liftˣ → Homeo⁺(S¹) → 1`). -/
theorem toCircleHomeomorph_eq_iff (F₁ F₂ : CircleDeg1Liftˣ) :
    toCircleHomeomorph F₁ = toCircleHomeomorph F₂ ↔
      ∃ k : ℤ, F₂ = CircleDeg1Lift.translate (Multiplicative.ofAdd (k : ℝ)) * F₁ := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := lift_unique_up_to_int
      (f := ⟨toCircleHomeomorph F₁, (toCircleHomeomorph F₁).continuous⟩)
      (F₁ := ⟨toHomeomorphReal F₁, (toHomeomorphReal F₁).continuous⟩)
      (F₂ := ⟨toHomeomorphReal F₂, (toHomeomorphReal F₂).continuous⟩)
      (fun x => rfl) (fun x => by rw [h]; rfl)
    refine ⟨k, Units.ext <| CircleDeg1Lift.ext fun x => ?_⟩
    have hkx : F₂ x = F₁ x + k := hk x
    change F₂ x = (k : ℝ) + F₁ x
    linarith
  · rintro ⟨k, rfl⟩
    ext z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [toCircleHomeomorph_mul_apply, toCircleHomeomorph_translate]
    have hk : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨k, by simp⟩
    rw [hk, add_zero]

/-! ### Closure properties of orientation-preserving homeomorphisms -/

theorem isOrientationPreserving_refl :
    IsOrientationPreserving (Homeomorph.refl (AddCircle (1 : ℝ))) :=
  ⟨1, toCircleHomeomorph_one⟩

theorem isOrientationPreserving_trans {f g : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)}
    (hf : IsOrientationPreserving f) (hg : IsOrientationPreserving g) :
    IsOrientationPreserving (f.trans g) := by
  rcases hf with ⟨F, rfl⟩
  rcases hg with ⟨G, rfl⟩
  exact ⟨G * F, toCircleHomeomorph_mul G F⟩

theorem isOrientationPreserving_symm {f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)}
    (hf : IsOrientationPreserving f) :
    IsOrientationPreserving f.symm := by
  rcases hf with ⟨F, rfl⟩
  exact ⟨F⁻¹, toCircleHomeomorph_inv F⟩

theorem isOrientationPreserving_addRight (α : AddCircle (1 : ℝ)) :
    IsOrientationPreserving (Homeomorph.addRight α) := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective α
  refine ⟨CircleDeg1Lift.translate (Multiplicative.ofAdd a), ?_⟩
  ext z
  exact toCircleHomeomorph_translate a z

/-- Conjugating a degree-`+1` lift `F` by a degree-`-1` homeomorphism `R : ℝ ≃ₜ ℝ` yields a
degree-`+1` lift `R ∘ F ∘ R⁻¹ : CircleDeg1Liftˣ`. -/
def conjByDegNegOne (F : CircleDeg1Liftˣ) (R : ℝ ≃ₜ ℝ)
    (hR : ∀ x : ℝ, R (x + 1) = R x - 1) : CircleDeg1Liftˣ :=
  let H : ℝ ≃ₜ ℝ := R.symm.trans ((toHomeomorphReal F).trans R)
  unitsOfHomeomorphDegOne H fun x => by
    have hRinv : ∀ y : ℝ, R.symm (y + 1) = R.symm y - 1 := fun y => by
      apply R.injective
      have := hR (R.symm y - 1)
      rw [sub_add_cancel, Homeomorph.apply_symm_apply] at this
      rw [Homeomorph.apply_symm_apply]
      linarith
    have hFsub : (F : CircleDeg1Lift) (R.symm x - 1) = (F : CircleDeg1Lift) (R.symm x) - 1 := by
      have := (F : CircleDeg1Lift).map_add_one (R.symm x - 1)
      rw [sub_add_cancel] at this
      linarith
    have hRsub : R ((F : CircleDeg1Lift) (R.symm x) - 1) =
        R ((F : CircleDeg1Lift) (R.symm x)) + 1 := by
      have := hR ((F : CircleDeg1Lift) (R.symm x) - 1)
      rw [sub_add_cancel] at this
      linarith
    change R (F (R.symm (x + 1))) = R (F (R.symm x)) + 1
    rw [hRinv, hFsub, hRsub]

@[simp]
lemma conjByDegNegOne_apply (F : CircleDeg1Liftˣ) (R : ℝ ≃ₜ ℝ)
    (hR : ∀ x : ℝ, R (x + 1) = R x - 1) (x : ℝ) :
    conjByDegNegOne F R hR x = R (F (R.symm x)) :=
  rfl

theorem isOrientationPreserving_conj_of_reversing
    {f g : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)}
    (hf : IsOrientationPreserving f) (hg : IsOrientationReversing g) :
    IsOrientationPreserving (g.symm.trans (f.trans g)) := by
  rcases hf with ⟨F, rfl⟩
  rcases hg with ⟨R, hRlift, hRdeg⟩
  refine ⟨conjByDegNegOne F R hRdeg, ?_⟩
  ext z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  have hRinv_lift : (R.symm x : AddCircle (1 : ℝ)) = g.symm (x : AddCircle (1 : ℝ)) := by
    have h := hRlift (R.symm x)
    rw [Homeomorph.apply_symm_apply] at h
    calc
      (R.symm x : AddCircle (1 : ℝ)) = g.symm (g (R.symm x : AddCircle (1 : ℝ))) :=
        (g.symm_apply_apply _).symm
      _ = g.symm (x : AddCircle (1 : ℝ)) := by rw [← h]
  simp only [toCircleHomeomorph_coe, conjByDegNegOne_apply, Homeomorph.trans_apply]
  rw [hRlift, ← toCircleHomeomorph_coe, hRinv_lift]

end TruthMines.Core.Dynamics.CircleRotation
