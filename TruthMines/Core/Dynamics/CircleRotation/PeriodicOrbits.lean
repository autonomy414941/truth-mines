/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import TruthMines.Core.Dynamics.CircleRotation.RotationNumber

set_option autoImplicit false

/-!
# Poincaré's Periodic Orbit Criterion, Uniform Minimal Period, and Asymptotic Periodicity

This module develops Poincaré's theory of orientation-preserving circle homeomorphisms with
rational rotation number (Katok–Hasselblatt 1995, Propositions 11.1.4 and 11.2.2;
de Melo–van Strien 1993, Chapter I, §1; Brin–Stuck 2002, §7.1), built on top of Mathlib's
`CircleDeg1Lift.translationNumber_eq_rat_iff`, `Function.IsPeriodicPt`, `Function.minimalPeriod`,
`IsOfFinAddOrder`, `addOrderOf`, and `omegaLimit`:

* `isPeriodicPt_toCircleHomeomorph_iff`, `exists_mem_periodicPts_iff_exists_rat_translationNumber`,
  and `exists_mem_periodicPts_iff_isOfFinAddOrder_rotationNumber`: an orientation-preserving circle
  homeomorphism `f` admits a periodic point if and only if its rotation number has finite additive
  order in `AddCircle (1 : ℝ)` (equivalently, its lift has rational translation number).
* `minimalPeriod_eq_of_translationNumber_eq_div`, `minimalPeriod_eq_addOrderOf_rotationNumber`,
  and `minimalPeriod_eq_of_mem_periodicPts` (**Uniform Minimal Period Theorem**, Katok–Hasselblatt
  Prop. 11.1.4): if `τ(F) = p / q` in lowest terms (`Int.gcd p q = 1`, `0 < q`), then *every*
  periodic point of `f` has exact minimal period `q = addOrderOf (rotationNumber f hf)`.
* `tendsto_pow_mul_sub_of_translationNumber_eq_div`,
  `tendsto_zpow_neg_mul_add_of_translationNumber_eq_div`,
  `exists_minimalPeriod_tendsto_iterate_mul`, and
  `omegaLimit_eq_periodicOrbit_of_isOfFinAddOrder` (**Asymptotic Periodicity**, Katok–Hasselblatt
  Prop. 11.2.2): when `rotationNumber f hf` has finite order `q`, every forward circle orbit
  `n ↦ f^[n * q] z` (and both forward and backward lifted orbits) converges to a `q`-periodic
  point, and the `ω`-limit set of every point is a single periodic orbit of period `q`.
-/

@[expose] public section

open Filter Set Function
open scoped Topology omegaLimit

namespace TruthMines.Core.Dynamics.CircleRotation

/-! ### Periodic points on `AddCircle (1 : ℝ)` and rational rotation number -/

lemma isPeriodicPt_toCircleHomeomorph_iff (F : CircleDeg1Liftˣ) (n : ℕ) (x : ℝ) :
    Function.IsPeriodicPt (toCircleHomeomorph F) n (x : AddCircle (1 : ℝ)) ↔
      ∃ m : ℤ, ((F ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift) x = x + m := by
  change (toCircleHomeomorph F)^[n] (x : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) ↔ _
  rw [toCircleHomeomorph_pow_coe, eq_comm, addCircle_coe_eq_iff]

/-- An orientation-preserving circle homeomorphism induced by `F : CircleDeg1Liftˣ` has a periodic
point if and only if the translation number of `F` is rational. -/
theorem exists_mem_periodicPts_iff_exists_rat_translationNumber (F : CircleDeg1Liftˣ) :
    (∃ z : AddCircle (1 : ℝ), z ∈ Function.periodicPts (toCircleHomeomorph F)) ↔
      ∃ r : ℚ, (F : CircleDeg1Lift).translationNumber = r := by
  constructor
  · rintro ⟨z, n, hn, hper⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    obtain ⟨m, hm⟩ := (isPeriodicPt_toCircleHomeomorph_iff F n x).mp hper
    refine ⟨(m : ℚ) / n, ?_⟩
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    exact ((F : CircleDeg1Lift).translationNumber_eq_rat_iff (continuous_of_units F) hn).mpr
      ⟨x, by simpa [Units.val_pow_eq_pow_val] using hm⟩
  · rintro ⟨r, hr⟩
    have hr' : (F : CircleDeg1Lift).translationNumber = (r.num : ℝ) / r.den := by
      rw [hr, Rat.cast_def]
    obtain ⟨x, hx⟩ :=
      ((F : CircleDeg1Lift).translationNumber_eq_rat_iff (continuous_of_units F) r.pos).mp hr'
    refine ⟨(x : AddCircle (1 : ℝ)), r.den, r.pos, ?_⟩
    exact (isPeriodicPt_toCircleHomeomorph_iff F r.den x).mpr
      ⟨r.num, by simpa [Units.val_pow_eq_pow_val] using hx⟩

/-- An orientation-preserving circle homeomorphism `f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)`
has a periodic point if and only if `rotationNumber f hf` has finite additive order. -/
theorem exists_mem_periodicPts_iff_isOfFinAddOrder_rotationNumber
    (f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) (hf : IsOrientationPreserving f) :
    (∃ z : AddCircle (1 : ℝ), z ∈ Function.periodicPts f) ↔
      IsOfFinAddOrder (rotationNumber f hf) := by
  rcases hf with ⟨F, rfl⟩
  rw [rotationNumber_toCircleHomeomorph, circleRotationNumber,
    exists_mem_periodicPts_iff_exists_rat_translationNumber,
    AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div]
  simp only [div_one, eq_comm]

/-! ### Uniform Minimal Period Theorem (Katok–Hasselblatt Prop. 11.1.4) -/

/-- **Uniform Minimal Period Theorem** (Katok–Hasselblatt, Proposition 11.1.4): if `τ(F) = p / q`
in lowest terms (`0 < q` and `Int.gcd p q = 1`), then *every* periodic point of
`toCircleHomeomorph F` has exact minimal period `q`. -/
theorem minimalPeriod_eq_of_translationNumber_eq_div (F : CircleDeg1Liftˣ)
    {p : ℤ} {q : ℕ} (hq : 0 < q) (hcop : Int.gcd p q = 1)
    (hτ : (F : CircleDeg1Lift).translationNumber = (p : ℝ) / q)
    {z : AddCircle (1 : ℝ)} (hz : z ∈ Function.periodicPts (toCircleHomeomorph F)) :
    Function.minimalPeriod (toCircleHomeomorph F) z = q := by
  set n : ℕ := Function.minimalPeriod (toCircleHomeomorph F) z
  have hn_pos : 0 < n := Function.minimalPeriod_pos_of_mem_periodicPts hz
  have hper_n : Function.IsPeriodicPt (toCircleHomeomorph F) n z :=
    Function.isPeriodicPt_minimalPeriod (toCircleHomeomorph F) z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨m, hm⟩ := (isPeriodicPt_toCircleHomeomorph_iff F n x).mp hper_n
  have hτ_mn : (F : CircleDeg1Lift).translationNumber = (m : ℝ) / n := by
    refine (F : CircleDeg1Lift).translationNumber_of_map_pow_eq_add_int (x := x) ?_ hn_pos
    simpa [Units.val_pow_eq_pow_val] using hm
  have hcrossR : (m : ℝ) * (q : ℝ) = (p : ℝ) * (n : ℝ) := by
    have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have heq : (m : ℝ) / n = (p : ℝ) / q := hτ_mn.symm.trans hτ
    exact (div_eq_div_iff hnne hqne).mp heq
  have hcrossZ : m * (q : ℤ) = p * (n : ℤ) := by exact_mod_cast hcrossR
  have hqdvdZ : (q : ℤ) ∣ p * (n : ℤ) := ⟨m, by linarith⟩
  have hcopNat : Nat.Coprime q p.natAbs := by
    rw [Nat.coprime_comm]
    simpa [Int.gcd] using hcop
  have hqdvd_nat : q ∣ n := by
    have h1 : q ∣ p.natAbs * n := by
      have habs := Int.natAbs_dvd_natAbs.mpr hqdvdZ
      simpa [Int.natAbs_mul] using habs
    exact hcopNat.dvd_of_dvd_mul_left h1
  obtain ⟨k, hk⟩ := hqdvd_nat
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp at hk; omega
    · exact hkpos
  have hm_eq : m = (k : ℤ) * p := by
    have hqneZ : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have h1 : m * (q : ℤ) = ((k : ℤ) * p) * (q : ℤ) := by
      rw [hcrossZ, hk]
      push_cast
      ring
    exact mul_right_cancel₀ hqneZ h1
  have hFq_iter : (((F ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) : ℝ → ℝ)^[k] x =
      x + (k : ℝ) * (p : ℝ) := by
    rw [← CircleDeg1Lift.coe_pow, ← Units.val_pow_eq_pow_val, ← pow_mul, ← hk]
    rw [hm, hm_eq]
    push_cast
    ring
  have hFq_x : ((F ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) x = x + p :=
    (((F ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift).iterate_pos_eq_iff hk_pos).mp hFq_iter
  have hper_q : Function.IsPeriodicPt (toCircleHomeomorph F) q (x : AddCircle (1 : ℝ)) :=
    (isPeriodicPt_toCircleHomeomorph_iff F q x).mpr ⟨p, hFq_x⟩
  have hndvdq : n ∣ q := hper_q.minimalPeriod_dvd
  exact Nat.dvd_antisymm hndvdq ⟨k, hk⟩

/-- Every periodic point of an orientation-preserving circle homeomorphism `f` has minimal period
equal to the additive order of `rotationNumber f hf` in `AddCircle (1 : ℝ)`. -/
theorem minimalPeriod_eq_addOrderOf_rotationNumber
    (f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) (hf : IsOrientationPreserving f)
    {z : AddCircle (1 : ℝ)} (hz : z ∈ Function.periodicPts f) :
    Function.minimalPeriod f z = addOrderOf (rotationNumber f hf) := by
  rcases hf with ⟨F, rfl⟩
  rw [rotationNumber_toCircleHomeomorph, circleRotationNumber]
  obtain ⟨r, hr⟩ := (exists_mem_periodicPts_iff_exists_rat_translationNumber F).mp ⟨z, hz⟩
  have hr' : (F : CircleDeg1Lift).translationNumber = (r.num : ℝ) / r.den := by
    rw [hr, Rat.cast_def]
  have hcop : Int.gcd r.num r.den = 1 := r.reduced
  rw [minimalPeriod_eq_of_translationNumber_eq_div F r.pos hcop hr' hz, hr]
  simpa only [mul_one] using (AddCircle.addOrderOf_coe_rat (p := (1 : ℝ)) (q := r)).symm

/-- All periodic points of an orientation-preserving circle homeomorphism have the same minimal
period. -/
theorem minimalPeriod_eq_of_mem_periodicPts
    (f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) (hf : IsOrientationPreserving f)
    {z₁ z₂ : AddCircle (1 : ℝ)} (h₁ : z₁ ∈ Function.periodicPts f)
    (h₂ : z₂ ∈ Function.periodicPts f) :
    Function.minimalPeriod f z₁ = Function.minimalPeriod f z₂ := by
  rw [minimalPeriod_eq_addOrderOf_rotationNumber f hf h₁,
    minimalPeriod_eq_addOrderOf_rotationNumber f hf h₂]

/-! ### Asymptotic periodicity for rational rotation number (Katok–Hasselblatt Prop. 11.2.2) -/

private lemma shift_pow_eq_sub_int (F : CircleDeg1Liftˣ) (p : ℤ) (q : ℕ) :
    ∀ (n : ℕ) (x : ℝ),
      (((CircleDeg1Lift.translate (Multiplicative.ofAdd (-(p : ℝ))) * F ^ q : CircleDeg1Liftˣ) ^ n :
          CircleDeg1Liftˣ) : CircleDeg1Lift) x =
        ((F ^ (n * q) : CircleDeg1Liftˣ) : CircleDeg1Lift) x - (n : ℝ) * p := by
  set G : CircleDeg1Liftˣ :=
    CircleDeg1Lift.translate (Multiplicative.ofAdd (-(p : ℝ))) * F ^ q
  intro n
  induction n with
  | zero =>
    intro x
    simp [G]
  | succ n ih =>
    intro x
    have hGstep : ((G ^ (n + 1) : CircleDeg1Liftˣ) : CircleDeg1Lift) x =
        G (((G ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift) x) := by
      rw [pow_succ']
      rfl
    rw [hGstep, ih x]
    change -(p : ℝ) + ((F ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift)
        (((F ^ (n * q) : CircleDeg1Liftˣ) : CircleDeg1Lift) x - (n : ℝ) * p) = _
    have hsub : ((F ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift)
        (((F ^ (n * q) : CircleDeg1Liftˣ) : CircleDeg1Lift) x - ((n * p : ℤ) : ℝ)) =
        ((F ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift)
          (((F ^ (n * q) : CircleDeg1Liftˣ) : CircleDeg1Lift) x) - ((n * p : ℤ) : ℝ) :=
      ((F ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift).map_sub_int _ (n * p)
    have hcast : ((n * p : ℤ) : ℝ) = (n : ℝ) * p := by push_cast; rfl
    rw [← hcast, hsub, hcast]
    have hcomp : ((F ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift)
        (((F ^ (n * q) : CircleDeg1Liftˣ) : CircleDeg1Lift) x) =
        ((F ^ ((n + 1) * q) : CircleDeg1Liftˣ) : CircleDeg1Lift) x := by
      have hexp : (n + 1) * q = q + n * q := by ring
      rw [hexp, pow_add]
      rfl
    rw [hcomp]
    push_cast
    ring

/-- **Forward asymptotic periodicity at the lift level** (Katok–Hasselblatt, Proposition 11.2.2):
if `τ(F) = p / q` (`0 < q`), then for every `x : ℝ` the sequence `n ↦ (F^(n*q)) x - n * p`
is monotone and bounded, hence converges to a point `y` satisfying `(F^q) y = y + p`. -/
theorem tendsto_pow_mul_sub_of_translationNumber_eq_div (F : CircleDeg1Liftˣ)
    {p : ℤ} {q : ℕ} (hq : 0 < q) (hτ : (F : CircleDeg1Lift).translationNumber = (p : ℝ) / q)
    (x : ℝ) :
    ∃ y : ℝ, ((F ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) y = y + p ∧
      Tendsto (fun n : ℕ => ((F ^ (n * q) : CircleDeg1Liftˣ) : CircleDeg1Lift) x - (n : ℝ) * p)
        atTop (𝓝 y) := by
  obtain ⟨x₀, hx₀⟩ :=
    ((F : CircleDeg1Lift).translationNumber_eq_rat_iff (continuous_of_units F) hq).mp hτ
  let G : CircleDeg1Liftˣ :=
    CircleDeg1Lift.translate (Multiplicative.ofAdd (-(p : ℝ))) * F ^ q
  have hGx₀ : G x₀ = x₀ := by
    change -(p : ℝ) + ((F ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) x₀ = x₀
    have hx₀' : ((F ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) x₀ = x₀ + p := by
      simpa [Units.val_pow_eq_pow_val] using hx₀
    linarith
  have hGfix_shift : ∀ k : ℤ, G (x₀ + k) = x₀ + k := by
    intro k
    rw [(G : CircleDeg1Lift).map_add_int, hGx₀]
  set k : ℤ := ⌊x - x₀⌋
  have hlo : x₀ + k ≤ x := by linarith [Int.floor_le (x - x₀)]
  have hhi : x ≤ x₀ + (k + 1 : ℤ) := by
    push_cast
    linarith [Int.lt_floor_add_one (x - x₀)]
  have hbound : ∀ n : ℕ, x₀ + k ≤ ((G ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift) x ∧
      ((G ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift) x ≤ x₀ + (k + 1 : ℤ) := by
    intro n
    induction n with
    | zero => exact ⟨hlo, hhi⟩
    | succ n ih =>
      have hstep : ((G ^ (n + 1) : CircleDeg1Liftˣ) : CircleDeg1Lift) x =
          G (((G ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift) x) := by
        rw [pow_succ']
        rfl
      rw [hstep]
      exact ⟨by rw [← hGfix_shift k]; exact (G : CircleDeg1Lift).mono ih.1,
        by rw [← hGfix_shift (k + 1)]; exact (G : CircleDeg1Lift).mono ih.2⟩
  have hconv : ∃ y : ℝ, Tendsto (fun n : ℕ => ((G ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift) x)
      atTop (𝓝 y) := by
    rcases le_total x (G x) with hinc | hdec
    · have hmono : Monotone (fun n : ℕ => ((G ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift) x) := by
        refine monotone_nat_of_le_succ fun n => ?_
        induction n with
        | zero => simpa using hinc
        | succ n ih =>
          have h1 : ((G ^ (n + 1) : CircleDeg1Liftˣ) : CircleDeg1Lift) x =
              G (((G ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift) x) := by rw [pow_succ']; rfl
          have h2 : ((G ^ (n + 2) : CircleDeg1Liftˣ) : CircleDeg1Lift) x =
              G (((G ^ (n + 1) : CircleDeg1Liftˣ) : CircleDeg1Lift) x) := by rw [pow_succ']; rfl
          rw [h1, h2]
          exact (G : CircleDeg1Lift).mono ih
      have hbdd : BddAbove (Set.range (fun n : ℕ => ((G ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift) x)) :=
        ⟨x₀ + (k + 1 : ℤ), by rintro _ ⟨n, rfl⟩; exact (hbound n).2⟩
      exact ⟨_, tendsto_atTop_ciSup hmono hbdd⟩
    · have hanti : Antitone (fun n : ℕ => ((G ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift) x) := by
        refine antitone_nat_of_succ_le fun n => ?_
        induction n with
        | zero => simpa using hdec
        | succ n ih =>
          have h1 : ((G ^ (n + 1) : CircleDeg1Liftˣ) : CircleDeg1Lift) x =
              G (((G ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift) x) := by rw [pow_succ']; rfl
          have h2 : ((G ^ (n + 2) : CircleDeg1Liftˣ) : CircleDeg1Lift) x =
              G (((G ^ (n + 1) : CircleDeg1Liftˣ) : CircleDeg1Lift) x) := by rw [pow_succ']; rfl
          rw [h1, h2]
          exact (G : CircleDeg1Lift).mono ih
      have hbdd : BddBelow (Set.range (fun n : ℕ => ((G ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift) x)) :=
        ⟨x₀ + k, by rintro _ ⟨n, rfl⟩; exact (hbound n).1⟩
      exact ⟨_, tendsto_atTop_ciInf hanti hbdd⟩
  obtain ⟨y, hy⟩ := hconv
  have hGy : G y = y := by
    have h1 : Tendsto (fun n : ℕ => G (((G ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift) x))
        atTop (𝓝 (G y)) :=
      ((continuous_of_units G).tendsto y).comp hy
    have h2 : Tendsto (fun n : ℕ => ((G ^ (n + 1) : CircleDeg1Liftˣ) : CircleDeg1Lift) x)
        atTop (𝓝 y) :=
      hy.comp (tendsto_add_atTop_nat 1)
    have hseq : (fun n : ℕ => G (((G ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift) x)) =
        (fun n : ℕ => ((G ^ (n + 1) : CircleDeg1Liftˣ) : CircleDeg1Lift) x) := by
      funext n
      rw [pow_succ']
      rfl
    rw [hseq] at h1
    exact tendsto_nhds_unique h1 h2
  have hFq_y : ((F ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) y = y + p := by
    change -(p : ℝ) + ((F ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) y = y at hGy
    linarith
  refine ⟨y, hFq_y, ?_⟩
  have hseq : (fun n : ℕ => ((F ^ (n * q) : CircleDeg1Liftˣ) : CircleDeg1Lift) x - (n : ℝ) * p) =
      (fun n : ℕ => ((G ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift) x) := by
    funext n
    exact (shift_pow_eq_sub_int F p q n x).symm
  rw [hseq]
  exact hy

/-- **Backward asymptotic periodicity at the lift level**: if `τ(F) = p / q` (`0 < q`), then for
every `x : ℝ` the sequence `n ↦ (F^(-(n*q))) x + n * p` converges to a point `y` satisfying
`(F^q) y = y + p`. -/
theorem tendsto_zpow_neg_mul_add_of_translationNumber_eq_div (F : CircleDeg1Liftˣ)
    {p : ℤ} {q : ℕ} (hq : 0 < q) (hτ : (F : CircleDeg1Lift).translationNumber = (p : ℝ) / q)
    (x : ℝ) :
    ∃ y : ℝ, ((F ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) y = y + p ∧
      Tendsto (fun n : ℕ => ((F ^ (-(n * q : ℕ) : ℤ) : CircleDeg1Liftˣ) : CircleDeg1Lift) x +
          (n : ℝ) * p) atTop (𝓝 y) := by
  have hτinv : ((F⁻¹ : CircleDeg1Liftˣ) : CircleDeg1Lift).translationNumber = ((-p : ℤ) : ℝ) / q := by
    rw [CircleDeg1Lift.translationNumber_units_inv, hτ]
    push_cast
    ring
  obtain ⟨y, hy_fix, hy_tend⟩ :=
    tendsto_pow_mul_sub_of_translationNumber_eq_div F⁻¹ hq hτinv x
  have hFq_y : ((F ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) y = y + p := by
    have h1 := congrArg (fun u => ((F ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) u) hy_fix
    have hinv_cancel : ((F ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift)
        (((F⁻¹ ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) y) = y := by
      rw [inv_pow]
      exact CircleDeg1Lift.units_apply_inv_apply (F ^ q) y
    rw [hinv_cancel, ((F ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift).map_add_int, Int.cast_neg] at h1
    linarith
  refine ⟨y, hFq_y, ?_⟩
  have hseq : (fun n : ℕ => ((F ^ (-(n * q : ℕ) : ℤ) : CircleDeg1Liftˣ) : CircleDeg1Lift) x +
        (n : ℝ) * p) =
      (fun n : ℕ => (((F⁻¹ ^ (n * q) : CircleDeg1Liftˣ) : CircleDeg1Lift) x -
        (n : ℝ) * ((-p : ℤ) : ℝ))) := by
    funext n
    rw [zpow_neg, zpow_natCast, inv_pow]
    push_cast
    ring
  rw [hseq]
  exact hy_tend

/-- **Asymptotic periodicity on `AddCircle (1 : ℝ)`** (Katok–Hasselblatt, Proposition 11.2.2):
if `rotationNumber f hf` has finite additive order `q := addOrderOf (rotationNumber f hf)`, then
for every `z : AddCircle (1 : ℝ)`, the subsequence `n ↦ f^[n * q] z` converges to a periodic
point `w` of minimal period `q`. -/
theorem exists_minimalPeriod_tendsto_iterate_mul
    (f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) (hf : IsOrientationPreserving f)
    (hord : IsOfFinAddOrder (rotationNumber f hf)) (z : AddCircle (1 : ℝ)) :
    ∃ w : AddCircle (1 : ℝ),
      Function.minimalPeriod f w = addOrderOf (rotationNumber f hf) ∧
      Tendsto (fun n : ℕ => f^[n * addOrderOf (rotationNumber f hf)] z) atTop (𝓝 w) := by
  rcases hf with ⟨F, rfl⟩
  rw [rotationNumber_toCircleHomeomorph] at hord ⊢
  obtain ⟨z₀, hz₀⟩ :=
    (exists_mem_periodicPts_iff_isOfFinAddOrder_rotationNumber (toCircleHomeomorph F)
      (isOrientationPreserving_toCircleHomeomorph F)).mpr
      (by simpa [rotationNumber_toCircleHomeomorph] using hord)
  obtain ⟨r, hr⟩ := (exists_mem_periodicPts_iff_exists_rat_translationNumber F).mp ⟨z₀, hz₀⟩
  have hr' : (F : CircleDeg1Lift).translationNumber = (r.num : ℝ) / r.den := by
    rw [hr, Rat.cast_def]
  have hord_eq : addOrderOf (circleRotationNumber F) = r.den := by
    rw [circleRotationNumber, hr]
    simpa only [mul_one] using AddCircle.addOrderOf_coe_rat (p := (1 : ℝ)) (q := r)
  rw [hord_eq]
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨y, hy_fix, hy_tend⟩ :=
    tendsto_pow_mul_sub_of_translationNumber_eq_div F r.pos hr' x
  have hper_y : (y : AddCircle (1 : ℝ)) ∈ Function.periodicPts (toCircleHomeomorph F) :=
    ⟨r.den, r.pos, (isPeriodicPt_toCircleHomeomorph_iff F r.den y).mpr ⟨r.num, hy_fix⟩⟩
  refine ⟨(y : AddCircle (1 : ℝ)),
    minimalPeriod_eq_of_translationNumber_eq_div F r.pos r.reduced hr' hper_y, ?_⟩
  have hcont : Continuous ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.continuous_mk' (1 : ℝ)
  have htend_coe := (hcont.tendsto y).comp hy_tend
  have hseq : (fun n : ℕ => (toCircleHomeomorph F)^[n * r.den] (x : AddCircle (1 : ℝ))) =
      (fun n : ℕ => (((((F ^ (n * r.den) : CircleDeg1Liftˣ) : CircleDeg1Lift) x -
        (n : ℝ) * (r.num : ℝ) : ℝ)) : AddCircle (1 : ℝ))) := by
    funext n
    rw [toCircleHomeomorph_pow_coe]
    symm
    rw [AddCircle.coe_sub]
    have hmul : (((n : ℝ) * (r.num : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨(n : ℤ) * r.num, by simp only [zsmul_eq_mul, mul_one]; push_cast; ring⟩
    rw [hmul, sub_zero]
  rw [hseq]
  exact htend_coe

/-- Every `ω`-limit set of an orientation-preserving circle homeomorphism with rational rotation
number is a single periodic orbit of period `q = addOrderOf (rotationNumber f hf)`. -/
theorem omegaLimit_eq_periodicOrbit_of_isOfFinAddOrder
    (f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) (hf : IsOrientationPreserving f)
    (hord : IsOfFinAddOrder (rotationNumber f hf)) (z : AddCircle (1 : ℝ)) :
    ∃ w : AddCircle (1 : ℝ),
      Function.minimalPeriod f w = addOrderOf (rotationNumber f hf) ∧
      ω⁺ (fun n u => f^[n] u) {z} =
        Set.range (fun k : Fin (addOrderOf (rotationNumber f hf)) => f^[k.val] w) := by
  set q : ℕ := addOrderOf (rotationNumber f hf)
  have hqpos : 0 < q := addOrderOf_pos_iff.mpr hord
  obtain ⟨w, hw_per, hw_tend⟩ := exists_minimalPeriod_tendsto_iterate_mul f hf hord z
  refine ⟨w, hw_per, Set.Subset.antisymm ?_ ?_⟩
  · intro u hu
    by_contra hu_not
    have hsub_tend : ∀ r : Fin q, Tendsto (fun m : ℕ => f^[m * q + r.val] z) atTop
        (𝓝 (f^[r.val] w)) := by
      intro r
      have hcont : Continuous (f^[r.val]) := f.continuous.iterate r.val
      have h1 := (hcont.tendsto w).comp hw_tend
      have hseq : (fun m : ℕ => f^[m * q + r.val] z) =
          (fun m : ℕ => f^[r.val] (f^[m * q] z)) := by
        funext m
        rw [add_comm, Function.iterate_add_apply]
      rw [hseq]
      exact h1
    have hsep : ∀ r : Fin q, ∃ U V : Set (AddCircle (1 : ℝ)),
        IsOpen U ∧ IsOpen V ∧ u ∈ U ∧ f^[r.val] w ∈ V ∧ Disjoint U V := by
      intro r
      have hne : u ≠ f^[r.val] w := fun heq => hu_not ⟨r, heq.symm⟩
      exact t2_separation hne
    choose U V hUo hVo huU hwV hdisj using hsep
    let U₀ : Set (AddCircle (1 : ℝ)) := ⋂ r : Fin q, U r
    have hU₀o : IsOpen U₀ := isOpen_iInter_of_finite hUo
    have huU₀ : u ∈ U₀ := Set.mem_iInter.mpr huU
    have hev_r : ∀ r : Fin q, ∀ᶠ m : ℕ in atTop, f^[m * q + r.val] z ∈ V r := fun r =>
      (hsub_tend r).eventually ((hVo r).mem_nhds (hwV r))
    have hev_all : ∀ᶠ m : ℕ in atTop, ∀ r : Fin q, f^[m * q + r.val] z ∈ V r :=
      eventually_all.mpr hev_r
    rw [Filter.eventually_atTop] at hev_all
    obtain ⟨M, hM⟩ := hev_all
    have hfreq := (mem_omegaLimit_iff_frequently (f := atTop) (ϕ := fun n u => f^[n] u)
      (s := {z}) u).mp hu U₀ (hU₀o.mem_nhds huU₀)
    rw [Filter.frequently_atTop] at hfreq
    obtain ⟨n, hn_ge, ⟨z', hz', hfz'⟩⟩ := hfreq (M * q)
    rw [Set.mem_singleton_iff] at hz'
    rw [hz'] at hfz'
    have hdiv_ge : M ≤ n / q := (Nat.le_div_iff_mul_le hqpos).mpr hn_ge
    let r : Fin q := ⟨n % q, Nat.mod_lt n hqpos⟩
    have hn_eq : (n / q) * q + r.val = n := by
      dsimp [r]
      rw [mul_comm]
      exact Nat.div_add_mod n q
    have hmemV : f^[n] z ∈ V r := by
      rw [← hn_eq]
      exact hM (n / q) hdiv_ge r
    have hmemU : f^[n] z ∈ U r := Set.mem_iInter.mp hfz' r
    exact Set.disjoint_left.mp (hdisj r) hmemU hmemV
  · rintro _ ⟨r, rfl⟩
    rw [mem_omegaLimit_iff_frequently]
    intro U hU
    have hcont : Continuous (f^[r.val]) := f.continuous.iterate r.val
    have h1 : Tendsto (fun m : ℕ => f^[m * q + r.val] z) atTop (𝓝 (f^[r.val] w)) := by
      have hseq : (fun m : ℕ => f^[m * q + r.val] z) =
          (fun m : ℕ => f^[r.val] (f^[m * q] z)) := by
        funext m
        rw [add_comm, Function.iterate_add_apply]
      rw [hseq]
      exact (hcont.tendsto w).comp hw_tend
    have hev := h1.eventually hU
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M, hM⟩ := hev
    rw [Filter.frequently_atTop]
    intro N
    refine ⟨(max M N) * q + r.val, ?_, ⟨z, Set.mem_singleton z, hM (max M N) (le_max_left M N)⟩⟩
    have h1 : N ≤ max M N := le_max_right M N
    have h2 : max M N ≤ (max M N) * q := Nat.le_mul_of_pos_right _ hqpos
    omega

end TruthMines.Core.Dynamics.CircleRotation
