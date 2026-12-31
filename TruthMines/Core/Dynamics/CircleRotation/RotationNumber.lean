/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TruthMines.Core.Dynamics.CircleRotation.Lift

set_option autoImplicit false

/-!
# Rotation Number of Orientation-Preserving Circle Homeomorphisms and `C⁰` Continuity

This module builds on Mathlib's `CircleDeg1Lift.translationNumber` and `Lift.lean` to develop the
intrinsic circle rotation number `rotationNumber` on `AddCircle (1 : ℝ)` (`ℝ / ℤ`) and establish
its core invariance and `C⁰`-continuity properties (Katok–Hasselblatt 1995, Propositions 11.1.1
and 11.1.6; de Melo–van Strien 1993, Chapter I, §1; Brin–Stuck 2002, §7.1):

* `circleRotationNumber`, `rotationNumber`: well-defined rotation number in `AddCircle (1 : ℝ)`
  of an orientation-preserving circle homeomorphism `f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)`,
  proved independent of the choice of lift `F : CircleDeg1Liftˣ`.
* `rotationNumber_refl`, `rotationNumber_addRight`, `rotationNumber_symm`,
  `rotationNumber_pow`, `rotationNumber_conj_of_preserving`,
  `rotationNumber_conj_of_reversing`: functoriality, orientation-preserving conjugacy invariance,
  and orientation-reversing conjugacy negation.
* `abs_pow_sub_sub_mul_translationNumber_le_one` and
  `abs_pow_sub_sub_mul_translationNumber_lt_one`: sharp universal displacement bounds
  `|(F ^ n) x - x - n * τ(F)| ≤ 1` (and `< 1` for units `CircleDeg1Liftˣ`) valid for all
  `x : ℝ` and all `n : ℕ`.
* `exists_delta_abs_translationNumber_sub_lt`, `tendsto_translationNumber_of_tendstoUniformly`,
  and `tendsto_rotationNumber_of_tendstoUniformly`: `C⁰` continuity of the translation number
  on continuous `CircleDeg1Lift` maps and of the rotation number on orientation-preserving
  homeomorphisms of `AddCircle (1 : ℝ)` (Katok–Hasselblatt, Proposition 11.1.6).
-/

@[expose] public section

open Filter Set Function
open scoped Topology

namespace TruthMines.Core.Dynamics.CircleRotation

/-! ### Lift-shift equivariance and intrinsic circle rotation number -/

/-- Shifting a degree-`1` lift by an integer `k` shifts its translation number by `k`. -/
theorem translationNumber_translate_int_mul (F : CircleDeg1Lift) (k : ℤ) :
    ((CircleDeg1Lift.translate (Multiplicative.ofAdd (k : ℝ)) : CircleDeg1Lift) * F).translationNumber =
      F.translationNumber + k := by
  have hcomm : Commute (CircleDeg1Lift.translate (Multiplicative.ofAdd (k : ℝ)) : CircleDeg1Lift) F := by
    change (CircleDeg1Lift.translate (Multiplicative.ofAdd (k : ℝ)) : CircleDeg1Lift) * F =
      F * (CircleDeg1Lift.translate (Multiplicative.ofAdd (k : ℝ)) : CircleDeg1Lift)
    ext x
    change (k : ℝ) + F x = F ((k : ℝ) + x)
    rw [F.map_int_add]
  rw [CircleDeg1Lift.translationNumber_mul_of_commute hcomm,
    CircleDeg1Lift.translationNumber_translate, add_comm]

/-- The rotation number in `AddCircle (1 : ℝ)` associated to a unit lift `F : CircleDeg1Liftˣ`. -/
noncomputable def circleRotationNumber (F : CircleDeg1Liftˣ) : AddCircle (1 : ℝ) :=
  ((F : CircleDeg1Lift).translationNumber : AddCircle (1 : ℝ))

theorem circleRotationNumber_eq_of_toCircleHomeomorph_eq {F₁ F₂ : CircleDeg1Liftˣ}
    (h : toCircleHomeomorph F₁ = toCircleHomeomorph F₂) :
    circleRotationNumber F₁ = circleRotationNumber F₂ := by
  obtain ⟨k, rfl⟩ := (toCircleHomeomorph_eq_iff F₁ F₂).mp h
  unfold circleRotationNumber
  rw [Units.val_mul, translationNumber_translate_int_mul, AddCircle.coe_add]
  have hk : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]; exact ⟨k, by simp⟩
  rw [hk, add_zero]

/-- The **Poincaré rotation number** `ρ(f) ∈ ℝ / ℤ` (`AddCircle (1 : ℝ)`) of an
orientation-preserving circle homeomorphism `f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)`. -/
noncomputable def rotationNumber (f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ))
    (hf : IsOrientationPreserving f) : AddCircle (1 : ℝ) :=
  circleRotationNumber hf.choose

@[simp]
theorem rotationNumber_toCircleHomeomorph (F : CircleDeg1Liftˣ)
    (hf : IsOrientationPreserving (toCircleHomeomorph F) :=
      isOrientationPreserving_toCircleHomeomorph F) :
    rotationNumber (toCircleHomeomorph F) hf = circleRotationNumber F :=
  circleRotationNumber_eq_of_toCircleHomeomorph_eq hf.choose_spec

theorem rotationNumber_eq_circleRotationNumber {f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)}
    {hf : IsOrientationPreserving f} {F : CircleDeg1Liftˣ} (hF : toCircleHomeomorph F = f) :
    rotationNumber f hf = circleRotationNumber F := by
  subst hF
  exact rotationNumber_toCircleHomeomorph F hf

@[simp]
theorem rotationNumber_refl :
    rotationNumber (Homeomorph.refl (AddCircle (1 : ℝ))) isOrientationPreserving_refl = 0 := by
  rw [rotationNumber_eq_circleRotationNumber toCircleHomeomorph_one]
  simp [circleRotationNumber, CircleDeg1Lift.translationNumber_one]

@[simp]
theorem rotationNumber_addRight (α : AddCircle (1 : ℝ)) :
    rotationNumber (Homeomorph.addRight α) (isOrientationPreserving_addRight α) = α := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective α
  have hlift : toCircleHomeomorph (CircleDeg1Lift.translate (Multiplicative.ofAdd a)) =
      Homeomorph.addRight (a : AddCircle (1 : ℝ)) := by
    ext z
    exact toCircleHomeomorph_translate a z
  rw [rotationNumber_eq_circleRotationNumber hlift]
  simp [circleRotationNumber, CircleDeg1Lift.translationNumber_translate]

theorem rotationNumber_symm {f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)}
    (hf : IsOrientationPreserving f) :
    rotationNumber f.symm (isOrientationPreserving_symm hf) = -rotationNumber f hf := by
  rcases hf with ⟨F, rfl⟩
  rw [rotationNumber_toCircleHomeomorph,
    rotationNumber_eq_circleRotationNumber (toCircleHomeomorph_inv F)]
  simp [circleRotationNumber, CircleDeg1Lift.translationNumber_units_inv]

theorem rotationNumber_pow {F : CircleDeg1Liftˣ} (n : ℕ) :
    circleRotationNumber (F ^ n) = n • circleRotationNumber F := by
  simp only [circleRotationNumber, Units.val_pow_eq_pow_val,
    CircleDeg1Lift.translationNumber_pow, ← nsmul_eq_mul, AddCircle.coe_nsmul]

theorem rotationNumber_conj_of_preserving {f h : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)}
    (hf : IsOrientationPreserving f) (hh : IsOrientationPreserving h) :
    rotationNumber (h.symm.trans (f.trans h))
        (isOrientationPreserving_trans (isOrientationPreserving_symm hh)
          (isOrientationPreserving_trans hf hh)) =
      rotationNumber f hf := by
  rcases hf with ⟨F, rfl⟩
  rcases hh with ⟨H, rfl⟩
  have hlift : toCircleHomeomorph (H * F * H⁻¹) =
      (toCircleHomeomorph H).symm.trans ((toCircleHomeomorph F).trans (toCircleHomeomorph H)) := by
    ext z
    simp [toCircleHomeomorph_mul_apply, toCircleHomeomorph_inv]
  rw [rotationNumber_eq_circleRotationNumber hlift, rotationNumber_toCircleHomeomorph]
  simp [circleRotationNumber, CircleDeg1Lift.translationNumber_conj_eq]

/-! ### Orientation-reversing conjugacy negates translation and rotation numbers -/

private lemma translationNumber_conjByNeg (F : CircleDeg1Liftˣ) :
    ((conjByDegNegOne F (Homeomorph.neg ℝ) (fun x => by simp; ring) : CircleDeg1Liftˣ) :
        CircleDeg1Lift).translationNumber =
      -(F : CircleDeg1Lift).translationNumber := by
  set G : CircleDeg1Liftˣ := conjByDegNegOne F (Homeomorph.neg ℝ) (fun x => by simp; ring)
  have hpow : ∀ n : ℕ, ((G ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift) 0 =
      -(((F ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift) 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : ∀ x : ℝ, ((G ^ (n + 1) : CircleDeg1Liftˣ) : CircleDeg1Lift) x =
          -((F ^ (n + 1) : CircleDeg1Liftˣ) : CircleDeg1Lift) (-x) := by
        clear ih
        induction n with
        | zero =>
          intro x
          simp [G, conjByDegNegOne_apply]
        | succ m ihm =>
          intro x
          have hGstep : ((G ^ (m + 2) : CircleDeg1Liftˣ) : CircleDeg1Lift) x =
              G (((G ^ (m + 1) : CircleDeg1Liftˣ) : CircleDeg1Lift) x) := by
            rw [pow_succ']
            rfl
          have hFstep : ((F ^ (m + 2) : CircleDeg1Liftˣ) : CircleDeg1Lift) (-x) =
              F (((F ^ (m + 1) : CircleDeg1Liftˣ) : CircleDeg1Lift) (-x)) := by
            rw [pow_succ']
            rfl
          rw [hGstep, ihm x, hFstep]
          simp [G, conjByDegNegOne_apply]
      simpa using h1 0
  have htendG : Tendsto (fun n : ℕ => ((G : CircleDeg1Lift) ^ n) 0 / (n : ℝ)) atTop
      (𝓝 ((G : CircleDeg1Lift).translationNumber)) :=
    (G : CircleDeg1Lift).tendsto_translation_number₀
  have htendF : Tendsto (fun n : ℕ => -(((F : CircleDeg1Lift) ^ n) 0 / (n : ℝ))) atTop
      (𝓝 (-(F : CircleDeg1Lift).translationNumber)) :=
    (F : CircleDeg1Lift).tendsto_translation_number₀.neg
  have heq : (fun n : ℕ => ((G : CircleDeg1Lift) ^ n) 0 / (n : ℝ)) =
      (fun n : ℕ => -(((F : CircleDeg1Lift) ^ n) 0 / (n : ℝ))) := by
    funext n
    rw [← Units.val_pow_eq_pow_val, hpow n, Units.val_pow_eq_pow_val, neg_div]
  rw [heq] at htendG
  exact tendsto_nhds_unique htendG htendF

/-- Conjugating a degree-`+1` lift `F` by a degree-`-1` homeomorphism `R : ℝ ≃ₜ ℝ` negates its
translation number. -/
theorem translationNumber_conjByDegNegOne (F : CircleDeg1Liftˣ) (R : ℝ ≃ₜ ℝ)
    (hR : ∀ x : ℝ, R (x + 1) = R x - 1) :
    ((conjByDegNegOne F R hR : CircleDeg1Liftˣ) : CircleDeg1Lift).translationNumber =
      -(F : CircleDeg1Lift).translationNumber := by
  let S_homeo : ℝ ≃ₜ ℝ := R.trans (Homeomorph.neg ℝ)
  have hSdeg : ∀ x : ℝ, S_homeo (x + 1) = S_homeo x + 1 := fun x => by
    change -(R (x + 1)) = -(R x) + 1
    rw [hR]
    ring
  let S : CircleDeg1Liftˣ := unitsOfHomeomorphDegOne S_homeo hSdeg
  have hconj_eq : conjByDegNegOne F R hR =
      conjByDegNegOne (S * F * S⁻¹) (Homeomorph.neg ℝ) (fun x => by simp; ring) := by
    apply Units.ext
    apply CircleDeg1Lift.ext
    intro x
    change R (F (R.symm x)) = -(S (F ((S⁻¹ : CircleDeg1Liftˣ) (-x))))
    have hSinv : (S⁻¹ : CircleDeg1Liftˣ) (-x) = R.symm x := by
      have : S (R.symm x) = -x := by
        change -(R (R.symm x)) = -x
        rw [Homeomorph.apply_symm_apply]
      calc
        (S⁻¹ : CircleDeg1Liftˣ) (-x) = (S⁻¹ : CircleDeg1Liftˣ) (S (R.symm x)) := by rw [this]
        _ = R.symm x := CircleDeg1Lift.units_inv_apply_apply S _
    rw [hSinv]
    change R (F (R.symm x)) = -(-(R (F (R.symm x))))
    ring
  rw [hconj_eq, translationNumber_conjByNeg]
  simp [CircleDeg1Lift.translationNumber_conj_eq]

/-- Conjugating an orientation-preserving circle homeomorphism by an orientation-reversing
homeomorphism negates its rotation number. -/
theorem rotationNumber_conj_of_reversing {f g : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)}
    (hf : IsOrientationPreserving f) (hg : IsOrientationReversing g) :
    rotationNumber (g.symm.trans (f.trans g)) (isOrientationPreserving_conj_of_reversing hf hg) =
      -rotationNumber f hf := by
  rcases hf with ⟨F, rfl⟩
  rcases hg with ⟨R, hRlift, hRdeg⟩
  have hlift : toCircleHomeomorph (conjByDegNegOne F R hRdeg) =
      g.symm.trans ((toCircleHomeomorph F).trans g) := by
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
  rw [rotationNumber_eq_circleRotationNumber hlift, rotationNumber_toCircleHomeomorph]
  simp [circleRotationNumber, translationNumber_conjByDegNegOne]

/-! ### Sharp universal displacement bounds for all basepoints and iterates -/

/-- For any `f : CircleDeg1Lift`, any basepoint `x : ℝ`, and any `n : ℕ`,
`|(f ^ n) x - x - n * τ(f)| ≤ 1`. -/
theorem abs_pow_sub_sub_mul_translationNumber_le_one (f : CircleDeg1Lift) (x : ℝ) (n : ℕ) :
    |((f ^ n : CircleDeg1Lift) x - x) - (n : ℝ) * f.translationNumber| ≤ 1 := by
  let t : CircleDeg1Liftˣ := CircleDeg1Lift.translate (Multiplicative.ofAdd x)
  let g : CircleDeg1Lift := (t⁻¹ : CircleDeg1Liftˣ) * f * t
  have hτ : g.translationNumber = f.translationNumber :=
    CircleDeg1Lift.translationNumber_conj_eq' t f
  have hpow : (g ^ n : CircleDeg1Lift) 0 = (f ^ n : CircleDeg1Lift) x - x := by
    have hg : (g ^ n : CircleDeg1Lift) = (t⁻¹ : CircleDeg1Liftˣ) * (f ^ n : CircleDeg1Lift) * t := by
      simpa [g] using Units.conj_pow' t f n
    rw [hg]
    change -x + (f ^ n : CircleDeg1Lift) (x + 0) = (f ^ n : CircleDeg1Lift) x - x
    ring_nf
  have hdist := g.dist_pow_map_zero_mul_translationNumber_le n
  rw [Real.dist_eq, hpow, hτ] at hdist
  exact hdist

/-- For any unit lift `F : CircleDeg1Liftˣ`, any basepoint `x : ℝ`, and any `n : ℕ`,
`|(F ^ n) x - x - n * τ(F)| < 1`. -/
theorem abs_pow_sub_sub_mul_translationNumber_lt_one (F : CircleDeg1Liftˣ) (x : ℝ) (n : ℕ) :
    |(((F ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift) x - x) -
      (n : ℝ) * (F : CircleDeg1Lift).translationNumber| < 1 := by
  have hcont : Continuous (((F ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift) : ℝ → ℝ) :=
    continuous_of_units (F ^ n)
  obtain ⟨y, hy⟩ := ((F ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift).exists_eq_add_translationNumber hcont
  have hτ : ((F ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift).translationNumber =
      (n : ℝ) * (F : CircleDeg1Lift).translationNumber := by
    rw [Units.val_pow_eq_pow_val, CircleDeg1Lift.translationNumber_pow]
  have hy' : ((F ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift) y - y =
      (n : ℝ) * (F : CircleDeg1Lift).translationNumber := by
    linarith [hτ, hy]
  rw [← hy']
  exact abs_sub_sub_lt_one (F ^ n) x y

/-! ### `C⁰` continuity of translation number and rotation number (Katok–Hasselblatt Prop. 11.1.6) -/

private lemma exists_delta_pow_sub_lt {F : CircleDeg1Lift} (hF : Continuous F) (q : ℕ)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ G : CircleDeg1Lift, (∀ x : ℝ, |G x - F x| < δ) →
      ∀ x : ℝ, |(G ^ q : CircleDeg1Lift) x - (F ^ q : CircleDeg1Lift) x| < η := by
  induction q generalizing η with
  | zero =>
    exact ⟨1, zero_lt_one, fun _ _ x => by simpa using hη⟩
  | succ q ih =>
    have huc := uniformContinuous_of_continuous hF
    rw [Metric.uniformContinuous_iff] at huc
    obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := huc (η / 2) (half_pos hη)
    obtain ⟨δ₂, hδ₂pos, hδ₂⟩ := ih hδ₁pos
    refine ⟨min (η / 2) δ₂, lt_min (half_pos hη) hδ₂pos, fun G hG x => ?_⟩
    have hG_half : ∀ y : ℝ, |G y - F y| < η / 2 := fun y =>
      lt_of_lt_of_le (hG y) (min_le_left _ _)
    have hG_δ₂ : ∀ y : ℝ, |G y - F y| < δ₂ := fun y =>
      lt_of_lt_of_le (hG y) (min_le_right _ _)
    have hq_close : |(G ^ q : CircleDeg1Lift) x - (F ^ q : CircleDeg1Lift) x| < δ₁ :=
      hδ₂ G hG_δ₂ x
    have hstepG : (G ^ (q + 1) : CircleDeg1Lift) x = G ((G ^ q : CircleDeg1Lift) x) := by
      rw [pow_succ']
      rfl
    have hstepF : (F ^ (q + 1) : CircleDeg1Lift) x = F ((F ^ q : CircleDeg1Lift) x) := by
      rw [pow_succ']
      rfl
    rw [hstepG, hstepF]
    have h1 : |G ((G ^ q : CircleDeg1Lift) x) - F ((G ^ q : CircleDeg1Lift) x)| < η / 2 :=
      hG_half _
    have h2 : |F ((G ^ q : CircleDeg1Lift) x) - F ((F ^ q : CircleDeg1Lift) x)| < η / 2 := by
      have := hδ₁ (a := (G ^ q : CircleDeg1Lift) x) (b := (F ^ q : CircleDeg1Lift) x)
        (by simpa [Real.dist_eq] using hq_close)
      simpa [Real.dist_eq] using this
    calc
      |G ((G ^ q : CircleDeg1Lift) x) - F ((F ^ q : CircleDeg1Lift) x)|
          = |(G ((G ^ q : CircleDeg1Lift) x) - F ((G ^ q : CircleDeg1Lift) x)) +
              (F ((G ^ q : CircleDeg1Lift) x) - F ((F ^ q : CircleDeg1Lift) x))| := by ring_nf
      _ ≤ |G ((G ^ q : CircleDeg1Lift) x) - F ((G ^ q : CircleDeg1Lift) x)| +
            |F ((G ^ q : CircleDeg1Lift) x) - F ((F ^ q : CircleDeg1Lift) x)| := abs_add_le _ _
      _ < η / 2 + η / 2 := add_lt_add h1 h2
      _ = η := add_halves η

private lemma exists_delta_translationNumber_le_rat {F : CircleDeg1Lift} (hF : Continuous F)
    {p : ℤ} {q : ℕ} (hq : 0 < q) (hτ : F.translationNumber < (p : ℝ) / q) :
    ∃ δ > 0, ∀ G : CircleDeg1Lift, (∀ x : ℝ, |G x - F x| < δ) →
      G.translationNumber ≤ (p : ℝ) / q := by
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hτq : (F ^ q : CircleDeg1Lift).translationNumber < p := by
    rw [CircleDeg1Lift.translationNumber_pow]
    exact (lt_div_iff₀' hqpos).mp hτ
  have hlt_all : ∀ x : ℝ, (F ^ q : CircleDeg1Lift) x < x + p :=
    (F ^ q : CircleDeg1Lift).map_lt_of_translationNumber_lt_int hτq
  have hFq_cont : Continuous ((F ^ q : CircleDeg1Lift) : ℝ → ℝ) := F.continuous_pow hF q
  obtain ⟨x₀, _, hx₀max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (hFq_cont.sub continuous_id).continuousOn
  set M : ℝ := (F ^ q : CircleDeg1Lift) x₀ - x₀
  have hM_lt : M < p := by
    have := hlt_all x₀
    dsimp [M]
    linarith
  have hηpos : 0 < (p : ℝ) - M := sub_pos.mpr hM_lt
  obtain ⟨δ, hδpos, hδ⟩ := exists_delta_pow_sub_lt hF q hηpos
  refine ⟨δ, hδpos, fun G hG => ?_⟩
  have hG_le : ∀ x : ℝ, (G ^ q : CircleDeg1Lift) x ≤ x + p := by
    intro x
    have hFx_le : (F ^ q : CircleDeg1Lift) x - x ≤ M :=
      (F ^ q : CircleDeg1Lift).forall_map_sub_of_Icc (fun a => a ≤ M) hx₀max x
    have hclose := (abs_lt.mp (hδ G hG x)).2
    linarith
  have hτG_le : (G ^ q : CircleDeg1Lift).translationNumber ≤ p :=
    (G ^ q : CircleDeg1Lift).translationNumber_le_of_le_add_int (hG_le 0)
  rw [CircleDeg1Lift.translationNumber_pow] at hτG_le
  exact (le_div_iff₀' hqpos).mpr hτG_le

private lemma exists_delta_rat_le_translationNumber {F : CircleDeg1Lift} (hF : Continuous F)
    {p : ℤ} {q : ℕ} (hq : 0 < q) (hτ : (p : ℝ) / q < F.translationNumber) :
    ∃ δ > 0, ∀ G : CircleDeg1Lift, (∀ x : ℝ, |G x - F x| < δ) →
      (p : ℝ) / q ≤ G.translationNumber := by
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hτq : (p : ℝ) < (F ^ q : CircleDeg1Lift).translationNumber := by
    rw [CircleDeg1Lift.translationNumber_pow]
    exact (div_lt_iff₀' hqpos).mp hτ
  have hgt_all : ∀ x : ℝ, x + p < (F ^ q : CircleDeg1Lift) x :=
    (F ^ q : CircleDeg1Lift).lt_map_of_int_lt_translationNumber hτq
  have hFq_cont : Continuous ((F ^ q : CircleDeg1Lift) : ℝ → ℝ) := F.continuous_pow hF q
  obtain ⟨x₀, _, hx₀min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    (hFq_cont.sub continuous_id).continuousOn
  set m : ℝ := (F ^ q : CircleDeg1Lift) x₀ - x₀
  have hm_gt : (p : ℝ) < m := by
    have := hgt_all x₀
    dsimp [m]
    linarith
  have hηpos : 0 < m - p := sub_pos.mpr hm_gt
  obtain ⟨δ, hδpos, hδ⟩ := exists_delta_pow_sub_lt hF q hηpos
  refine ⟨δ, hδpos, fun G hG => ?_⟩
  have hG_ge : ∀ x : ℝ, x + p ≤ (G ^ q : CircleDeg1Lift) x := by
    intro x
    have hFx_ge : m ≤ (F ^ q : CircleDeg1Lift) x - x :=
      (F ^ q : CircleDeg1Lift).forall_map_sub_of_Icc (fun a => m ≤ a) hx₀min x
    have hclose := (abs_lt.mp (hδ G hG x)).1
    linarith
  have hτG_ge : (p : ℝ) ≤ (G ^ q : CircleDeg1Lift).translationNumber :=
    (G ^ q : CircleDeg1Lift).le_translationNumber_of_add_int_le (hG_ge 0)
  rw [CircleDeg1Lift.translationNumber_pow] at hτG_ge
  exact (div_le_iff₀' hqpos).mpr hτG_ge

/-- **`C⁰` continuity of the translation number** (Katok–Hasselblatt, Proposition 11.1.6):
at every continuous `F : CircleDeg1Lift`, for every `ε > 0` there exists `δ > 0` such that
every `G : CircleDeg1Lift` uniformly `δ`-close to `F` satisfies `|τ(G) - τ(F)| < ε`. -/
theorem exists_delta_abs_translationNumber_sub_lt {F : CircleDeg1Lift} (hF : Continuous F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ G : CircleDeg1Lift, (∀ x : ℝ, |G x - F x| < δ) →
      |G.translationNumber - F.translationNumber| < ε := by
  obtain ⟨r₁, hr₁_lo, hr₁_hi⟩ := exists_rat_btwn (sub_lt_self F.translationNumber hε)
  obtain ⟨r₂, hr₂_lo, hr₂_hi⟩ := exists_rat_btwn (lt_add_of_pos_right F.translationNumber hε)
  have hr₁_eq : (r₁ : ℝ) = (r₁.num : ℝ) / r₁.den := Rat.cast_def r₁
  have hr₂_eq : (r₂ : ℝ) = (r₂.num : ℝ) / r₂.den := Rat.cast_def r₂
  rw [hr₁_eq] at hr₁_lo hr₁_hi
  rw [hr₂_eq] at hr₂_lo hr₂_hi
  obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := exists_delta_rat_le_translationNumber hF r₁.pos hr₁_hi
  obtain ⟨δ₂, hδ₂pos, hδ₂⟩ := exists_delta_translationNumber_le_rat hF r₂.pos hr₂_lo
  refine ⟨min δ₁ δ₂, lt_min hδ₁pos hδ₂pos, fun G hG => ?_⟩
  have hlo := hδ₁ G (fun x => lt_of_lt_of_le (hG x) (min_le_left _ _))
  have hhi := hδ₂ G (fun x => lt_of_lt_of_le (hG x) (min_le_right _ _))
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Uniform convergence of `CircleDeg1Lift` maps to a continuous limit `F` implies convergence
of their translation numbers. -/
theorem tendsto_translationNumber_of_tendstoUniformly {ι : Type*} {l : Filter ι}
    {G : ι → CircleDeg1Lift} {F : CircleDeg1Lift} (hF : Continuous F)
    (h : TendstoUniformly (fun i x => G i x) F l) :
    Tendsto (fun i => (G i).translationNumber) l (𝓝 F.translationNumber) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := exists_delta_abs_translationNumber_sub_lt hF hε
  rw [Metric.tendstoUniformly_iff] at h
  filter_upwards [h δ hδpos] with i hi
  rw [Real.dist_eq]
  refine hδ (G i) fun x => ?_
  simpa [Real.dist_eq, abs_sub_comm] using hi x

private lemma norm_addCircle_eq_abs_of_abs_lt_half {u : ℝ} (hu : |u| < 1 / 2) :
    ‖(u : AddCircle (1 : ℝ))‖ = |u| := by
  rw [AddCircle.norm_eq]
  have hround : round u = 0 := by
    rw [round_eq_zero_iff]
    exact ⟨by linarith [(abs_lt.mp hu).1], by linarith [(abs_lt.mp hu).2]⟩
  simp [hround]

/-- **`C⁰` continuity of the circle rotation number** (Katok–Hasselblatt, Proposition 11.1.6):
if a family of orientation-preserving homeomorphisms `g i : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)`
converges uniformly to an orientation-preserving homeomorphism `f`, then
`rotationNumber (g i) ⟶ rotationNumber f` in `AddCircle (1 : ℝ)`. -/
theorem tendsto_rotationNumber_of_tendstoUniformly {ι : Type*} {l : Filter ι}
    {g : ι → (AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ))}
    (hg : ∀ i, IsOrientationPreserving (g i))
    {f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)}
    (hf : IsOrientationPreserving f)
    (h : TendstoUniformly (fun i z => g i z) f l) :
    Tendsto (fun i => rotationNumber (g i) (hg i)) l (𝓝 (rotationNumber f hf)) := by
  rcases hf with ⟨F, rfl⟩
  rw [rotationNumber_toCircleHomeomorph]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont_coe : Continuous ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.continuous_mk' (1 : ℝ)
  have hcoe_nhds := (Metric.continuous_iff.mp hcont_coe) (F : CircleDeg1Lift).translationNumber ε hε
  obtain ⟨ε', hε'pos, hε'⟩ := hcoe_nhds
  obtain ⟨δ, hδpos, hδ⟩ := exists_delta_abs_translationNumber_sub_lt (continuous_of_units F) hε'pos
  set η : ℝ := min δ (1 / 4)
  have hηpos : 0 < η := lt_min hδpos (by norm_num)
  rw [Metric.tendstoUniformly_iff] at h
  filter_upwards [h η hηpos] with i hi
  -- Choose a lift `G` of `g i` that is close to `F` at `0`, hence uniformly close everywhere.
  have hgi : IsOrientationPreserving (g i) := hg i
  obtain ⟨G₀, hG₀⟩ := hgi
  have hdist0 : dist ((G₀ 0 : ℝ) : AddCircle (1 : ℝ)) ((F 0 : ℝ) : AddCircle (1 : ℝ)) < η := by
    have h0 := hi ((0 : ℝ) : AddCircle (1 : ℝ))
    rw [dist_comm, ← hG₀, toCircleHomeomorph_coe, toCircleHomeomorph_coe] at h0
    exact h0
  rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq] at hdist0
  simp only [inv_one, one_mul, mul_one] at hdist0
  set k : ℤ := round (G₀ 0 - F 0)
  let G : CircleDeg1Liftˣ := CircleDeg1Lift.translate (Multiplicative.ofAdd (-(k : ℝ))) * G₀
  have hG_lift : toCircleHomeomorph G = g i := by
    rw [← hG₀]
    symm
    exact (toCircleHomeomorph_eq_iff G₀ G).mpr ⟨-k, by simp [G]⟩
  have hG0_close : |G 0 - F 0| < η := by
    have hval : G 0 - F 0 = G₀ 0 - F 0 - k := by
      change (-(k : ℝ) + G₀ 0) - F 0 = G₀ 0 - F 0 - k
      ring
    rw [hval]
    exact hdist0
  -- By connectedness of `ℝ`, `|G x - F x| < 1/2` for all `x`, hence `|G x - F x| < η`.
  have hGF_lt_half : ∀ x : ℝ, |G x - F x| < 1 / 2 := by
    let d : ℝ → ℝ := fun x => G x - F x
    have hd_cont : Continuous d := (continuous_of_units G).sub (continuous_of_units F)
    have hnot_half : ∀ x : ℝ, d x ≠ 1 / 2 ∧ d x ≠ -(1 / 2) := by
      intro x
      have hx_norm : ‖((d x : ℝ) : AddCircle (1 : ℝ))‖ < 1 / 4 := by
        have hx := hi (x : AddCircle (1 : ℝ))
        rw [dist_comm] at hx
        have hx' : dist ((G x : ℝ) : AddCircle (1 : ℝ)) ((F x : ℝ) : AddCircle (1 : ℝ)) < η := by
          rw [← hG_lift, toCircleHomeomorph_coe, toCircleHomeomorph_coe] at hx
          exact hx
        rw [dist_eq_norm, ← AddCircle.coe_sub] at hx'
        exact lt_of_lt_of_le hx' (min_le_right _ _)
      constructor <;> intro hbad
      · rw [hbad, AddCircle.norm_eq] at hx_norm
        simp only [inv_one, one_mul, mul_one] at hx_norm
        set m : ℤ := round (1 / 2 : ℝ)
        have h1 : (0 : ℝ) < (m : ℝ) := by linarith [(abs_lt.mp hx_norm).2]
        have h2 : (m : ℝ) < (1 : ℝ) := by linarith [(abs_lt.mp hx_norm).1]
        have h1' : (0 : ℤ) < m := by exact_mod_cast h1
        have h2' : m < (1 : ℤ) := by exact_mod_cast h2
        omega
      · rw [hbad, AddCircle.norm_eq] at hx_norm
        simp only [inv_one, one_mul, mul_one] at hx_norm
        set m : ℤ := round (-(1 / 2 : ℝ))
        have h1 : (-1 : ℝ) < (m : ℝ) := by linarith [(abs_lt.mp hx_norm).2]
        have h2 : (m : ℝ) < (0 : ℝ) := by linarith [(abs_lt.mp hx_norm).1]
        have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
        have h2' : m < (0 : ℤ) := by exact_mod_cast h2
        omega
    intro x
    by_contra hge
    have h0_in : |d 0| < 1 / 2 := lt_of_lt_of_le hG0_close ((min_le_right _ _).trans (by norm_num))
    rcases le_or_gt (1 / 2 : ℝ) (d x) with hpos | hlt
    · have hle_cases : d 0 ≤ 1 / 2 ∧ 1 / 2 ≤ d x := ⟨(abs_lt.mp h0_in).2.le, hpos⟩
      have hmem : (1 / 2 : ℝ) ∈ Set.Icc (d 0) (d x) := hle_cases
      rcases le_total 0 x with h0x | hx0
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc h0x hd_cont.continuousOn hmem
        exact (hnot_half c).1 hc
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hx0 hd_cont.continuousOn hmem
        exact (hnot_half c).1 hc
    · have hneg : d x ≤ -(1 / 2 : ℝ) := by
        have := not_lt.mp hge
        rcases abs_cases (d x) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> linarith
      have hmem : -(1 / 2 : ℝ) ∈ Set.Icc (d x) (d 0) := ⟨hneg, (abs_lt.mp h0_in).1.le⟩
      rcases le_total 0 x with h0x | hx0
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' h0x hd_cont.continuousOn hmem
        exact (hnot_half c).2 hc
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc hx0 hd_cont.continuousOn hmem
        exact (hnot_half c).2 hc
  have hGF_close : ∀ x : ℝ, |G x - F x| < δ := by
    intro x
    have hx := hi (x : AddCircle (1 : ℝ))
    rw [dist_comm] at hx
    have hx' : dist ((G x : ℝ) : AddCircle (1 : ℝ)) ((F x : ℝ) : AddCircle (1 : ℝ)) < η := by
      rw [← hG_lift, toCircleHomeomorph_coe, toCircleHomeomorph_coe] at hx
      exact hx
    rw [dist_eq_norm, ← AddCircle.coe_sub, norm_addCircle_eq_abs_of_abs_lt_half (hGF_lt_half x)] at hx'
    exact lt_of_lt_of_le hx' (min_le_left _ _)
  have hτ_close : |(G : CircleDeg1Lift).translationNumber - (F : CircleDeg1Lift).translationNumber| < ε' :=
    hδ (G : CircleDeg1Lift) hGF_close
  rw [rotationNumber_eq_circleRotationNumber hG_lift]
  exact hε' (G : CircleDeg1Lift).translationNumber (by simpa [Real.dist_eq] using hτ_close)

end TruthMines.Core.Dynamics.CircleRotation
