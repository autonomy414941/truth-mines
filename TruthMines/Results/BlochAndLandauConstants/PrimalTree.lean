module

public import TruthMines.Results.BlochAndLandauConstants.DualCertificate

/-!
# Soundness of `2 ^ 40` Fixed-Point 3D + 8-Octant Primal Branch-and-Bound Trees

Proves mathematical soundness over `ℝ` and `ℂ` for the zero-Mathlib `PVal` (`2 ^ 40` fixed-point)
interval arithmetic, `coarsenMinorantToP`, `checkPArcTree`, `checkPOctantTrees`,
`checkPLinearCut`, `checkPPrimalTree`, and end-to-end schlicht-disk certification
`schlicht_disk_of_tree_strip_cert`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.BlochAndLandauConstants

open Metric Set

@[simp] private lemma p_int_add_eq (a b : ℤ) : Int.add a b = a + b := rfl
@[simp] private lemma p_int_sub_eq (a b : ℤ) : Int.sub a b = a - b := rfl
@[simp] private lemma p_int_neg_eq (a : ℤ) : Int.neg a = -a := rfl

lemma primalScaleNat_eq_pow : primalScaleNat = 2 ^ 40 := by
  unfold primalScaleNat; norm_num

lemma primalScaleNat_pos : 0 < primalScaleNat := by
  rw [primalScaleNat_eq_pow]; positivity

lemma primalScale_eq_pow : primalScale = (2 : ℤ) ^ 40 := by
  unfold primalScale; rw [primalScaleNat_eq_pow]; push_cast

lemma primalScale_pos : (0 : ℤ) < primalScale := by
  rw [primalScale_eq_pow]; positivity

lemma primalScale_real_pos : (0 : ℝ) < (primalScale : ℝ) := by
  exact_mod_cast primalScale_pos

lemma primalStep_eq_pow : primalStep = (2 : ℤ) ^ 120 := by
  unfold primalStep primalStepNat; norm_num

lemma primalStep_pos : (0 : ℤ) < primalStep := by
  rw [primalStep_eq_pow]; positivity

lemma primalScale_mul_step : primalScale * primalStep = certScale := by
  rw [primalScale_eq_pow, primalStep_eq_pow, certScale_eq_pow]; norm_num

lemma pFloorScale_mul_le (a : ℤ) : pFloorScale a * primalScale ≤ a := by
  have hd : 0 < primalScaleNat := primalScaleNat_pos
  cases a with
  | ofNat m =>
      show (((m / primalScaleNat) * primalScaleNat : ℕ) : ℤ) ≤ (m : ℤ)
      exact_mod_cast Nat.div_mul_le_self m primalScaleNat
  | negSucc m =>
      have hdiv := Nat.div_add_mod m primalScaleNat
      have hmod := Nat.mod_lt m hd
      have hlt : m + 1 ≤ (m / primalScaleNat + 1) * primalScaleNat := by
        have hcomm : primalScaleNat * (m / primalScaleNat) = (m / primalScaleNat) * primalScaleNat :=
          Nat.mul_comm _ _
        have h1 : (m / primalScaleNat + 1) * primalScaleNat =
            (m / primalScaleNat) * primalScaleNat + primalScaleNat := Nat.succ_mul _ _
        omega
      have hZ : -(((m / primalScaleNat + 1) * primalScaleNat : ℕ) : ℤ) ≤ -((m + 1 : ℕ) : ℤ) :=
        neg_le_neg (by exact_mod_cast hlt)
      show Int.negSucc (m / primalScaleNat) * (primalScaleNat : ℤ) ≤ Int.negSucc m
      rw [Int.negSucc_eq, Int.negSucc_eq]
      have hlhs : -(((m / primalScaleNat : ℕ) : ℤ) + 1) * (primalScaleNat : ℤ) =
          -(((m / primalScaleNat + 1) * primalScaleNat : ℕ) : ℤ) := by
        push_cast
        ring
      have hrhs : -((m : ℤ) + 1) = -((m + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      rw [hlhs, hrhs]
      exact hZ

lemma le_pCeilScale_mul (a : ℤ) : a ≤ pCeilScale a * primalScale := by
  unfold pCeilScale
  simp only [p_int_neg_eq]
  have h := pFloorScale_mul_le (-a)
  linarith

/-! ## `PVal` Interval Containment and Soundness -/

def PVal.Contains (A : PVal) (x : ℝ) : Prop :=
  (A.lo : ℝ) / (primalScale : ℝ) ≤ x ∧ x ≤ (A.hi : ℝ) / (primalScale : ℝ)

namespace PVal

lemma contains_pt (n : ℤ) : (PVal.pt n).Contains ((n : ℝ) / (primalScale : ℝ)) :=
  ⟨le_rfl, le_rfl⟩

lemma contains_pt_int (k : ℤ) : (PVal.pt (fastMulInt k primalScale)).Contains (k : ℝ) := by
  have hP : (primalScale : ℝ) ≠ 0 := primalScale_real_pos.ne'
  unfold PVal.Contains PVal.pt
  rw [fastMulInt_eq]
  push_cast
  rw [mul_div_cancel_right₀ (k : ℝ) hP]
  exact ⟨le_rfl, le_rfl⟩

lemma contains_ofRat (num : ℤ) {den : ℤ} (hden : 0 < den) :
    (PVal.ofRat num den).Contains ((num : ℝ) / (den : ℝ)) := by
  have hP : (0 : ℝ) < (primalScale : ℝ) := primalScale_real_pos
  have hD : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  unfold PVal.ofRat PVal.Contains
  dsimp only
  rw [fastMulInt_eq]
  constructor
  · rw [div_le_div_iff₀ hP hD]
    have hfl := divFloor_mul_le (num * primalScale) hden
    have hflR : (divFloor (num * primalScale) den : ℝ) * (den : ℝ) ≤
        (num : ℝ) * (primalScale : ℝ) := by exact_mod_cast hfl
    linarith
  · rw [div_le_div_iff₀ hD hP]
    have hcl := le_divCeil_mul (num * primalScale) hden
    have hclR : (num : ℝ) * (primalScale : ℝ) ≤
        (divCeil (num * primalScale) den : ℝ) * (den : ℝ) := by exact_mod_cast hcl
    linarith

lemma contains_neg {A : PVal} {x : ℝ} (hx : A.Contains x) : A.neg.Contains (-x) := by
  unfold PVal.Contains at hx
  unfold PVal.neg PVal.Contains
  dsimp only
  simp only [p_int_neg_eq, Int.cast_neg, neg_div]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

lemma contains_add {A B : PVal} {x y : ℝ} (hx : A.Contains x) (hy : B.Contains y) :
    (A.add B).Contains (x + y) := by
  unfold PVal.Contains at hx hy
  unfold PVal.add PVal.Contains
  dsimp only
  simp only [p_int_add_eq, Int.cast_add, add_div]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

lemma contains_sub {A B : PVal} {x y : ℝ} (hx : A.Contains x) (hy : B.Contains y) :
    (A.sub B).Contains (x - y) := by
  unfold PVal.Contains at hx hy
  unfold PVal.sub PVal.Contains
  dsimp only
  simp only [p_int_sub_eq, Int.cast_sub, sub_div]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

private lemma bilinear_corners {a₁ a₂ b₁ b₂ u v : ℝ}
    (hu : a₁ ≤ u ∧ u ≤ a₂) (hv : b₁ ≤ v ∧ v ≤ b₂) :
    min (min (a₁ * b₁) (a₁ * b₂)) (min (a₂ * b₁) (a₂ * b₂)) ≤ u * v ∧
      u * v ≤ max (max (a₁ * b₁) (a₁ * b₂)) (max (a₂ * b₁) (a₂ * b₂)) := by
  have hv_min : min (u * b₁) (u * b₂) ≤ u * v ∧ u * v ≤ max (u * b₁) (u * b₂) := by
    rcases le_total 0 u with hu0 | hu0
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hv.1 hu0),
        (mul_le_mul_of_nonneg_left hv.2 hu0).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hv.2 hu0),
        (mul_le_mul_of_nonpos_left hv.1 hu0).trans (le_max_left _ _)⟩
  have hb1 : min (a₁ * b₁) (a₂ * b₁) ≤ u * b₁ ∧ u * b₁ ≤ max (a₁ * b₁) (a₂ * b₁) := by
    rcases le_total 0 b₁ with hb0 | hb0
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hu.1 hb0),
        (mul_le_mul_of_nonneg_right hu.2 hb0).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hu.2 hb0),
        (mul_le_mul_of_nonpos_right hu.1 hb0).trans (le_max_left _ _)⟩
  have hb2 : min (a₁ * b₂) (a₂ * b₂) ≤ u * b₂ ∧ u * b₂ ≤ max (a₁ * b₂) (a₂ * b₂) := by
    rcases le_total 0 b₂ with hb0 | hb0
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hu.1 hb0),
        (mul_le_mul_of_nonneg_right hu.2 hb0).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hu.2 hb0),
        (mul_le_mul_of_nonpos_right hu.1 hb0).trans (le_max_left _ _)⟩
  constructor
  · refine le_trans ?_ hv_min.1
    refine le_min ?_ ?_
    · exact le_trans (le_min ((min_le_left _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans (min_le_left _ _))) hb1.1
    · exact le_trans (le_min ((min_le_left _ _).trans (min_le_right _ _))
        ((min_le_right _ _).trans (min_le_right _ _))) hb2.1
  · refine hv_min.2.trans ?_
    refine max_le ?_ ?_
    · exact hb1.2.trans (max_le ((le_max_left _ _).trans (le_max_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _)))
    · exact hb2.2.trans (max_le ((le_max_right _ _).trans (le_max_left _ _))
        ((le_max_right _ _).trans (le_max_right _ _)))

lemma contains_mul {A B : PVal} {x y : ℝ} (hx : A.Contains x) (hy : B.Contains y) :
    (A.mul B).Contains (x * y) := by
  have hP : (0 : ℝ) < (primalScale : ℝ) := primalScale_real_pos
  have hu : (A.lo : ℝ) ≤ x * (primalScale : ℝ) ∧ x * (primalScale : ℝ) ≤ (A.hi : ℝ) :=
    ⟨(div_le_iff₀ hP).mp hx.1, (le_div_iff₀ hP).mp hx.2⟩
  have hv : (B.lo : ℝ) ≤ y * (primalScale : ℝ) ∧ y * (primalScale : ℝ) ≤ (B.hi : ℝ) :=
    ⟨(div_le_iff₀ hP).mp hy.1, (le_div_iff₀ hP).mp hy.2⟩
  rcases bilinear_corners hu hv with ⟨hmin, hmax⟩
  unfold PVal.mul PVal.Contains
  dsimp only
  simp only [fastMulInt_eq, imin_eq_min, imax_eq_max]
  set mZ : ℤ := min (min (A.lo * B.lo) (A.lo * B.hi)) (min (A.hi * B.lo) (A.hi * B.hi))
  set xZ : ℤ := max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi))
  have hmZR : (mZ : ℝ) ≤ (x * (primalScale : ℝ)) * (y * (primalScale : ℝ)) := by
    dsimp [mZ]; push_cast; exact hmin
  have hxZR : (x * (primalScale : ℝ)) * (y * (primalScale : ℝ)) ≤ (xZ : ℝ) := by
    dsimp [xZ]; push_cast; exact hmax
  constructor
  · rw [div_le_iff₀ hP]
    have hfl : (pFloorScale mZ : ℝ) * (primalScale : ℝ) ≤ (mZ : ℝ) := by
      exact_mod_cast pFloorScale_mul_le mZ
    have h1 : (pFloorScale mZ : ℝ) * (primalScale : ℝ) ≤
        (x * y * (primalScale : ℝ)) * (primalScale : ℝ) := by
      calc (pFloorScale mZ : ℝ) * (primalScale : ℝ) ≤ (mZ : ℝ) := hfl
        _ ≤ (x * (primalScale : ℝ)) * (y * (primalScale : ℝ)) := hmZR
        _ = (x * y * (primalScale : ℝ)) * (primalScale : ℝ) := by ring
    exact le_of_mul_le_mul_right h1 hP
  · rw [le_div_iff₀ hP]
    have hcl : (xZ : ℝ) ≤ (pCeilScale xZ : ℝ) * (primalScale : ℝ) := by
      exact_mod_cast le_pCeilScale_mul xZ
    have h1 : (x * y * (primalScale : ℝ)) * (primalScale : ℝ) ≤
        (pCeilScale xZ : ℝ) * (primalScale : ℝ) := by
      calc (x * y * (primalScale : ℝ)) * (primalScale : ℝ)
          = (x * (primalScale : ℝ)) * (y * (primalScale : ℝ)) := by ring
        _ ≤ (xZ : ℝ) := hxZR
        _ ≤ (pCeilScale xZ : ℝ) * (primalScale : ℝ) := hcl
    exact le_of_mul_le_mul_right h1 hP

lemma contains_sq {A : PVal} {x : ℝ} (hx : A.Contains x) : A.sq.Contains (x ^ 2) := by
  have hP : (0 : ℝ) < (primalScale : ℝ) := primalScale_real_pos
  have hu : (A.lo : ℝ) ≤ x * (primalScale : ℝ) ∧ x * (primalScale : ℝ) ≤ (A.hi : ℝ) :=
    ⟨(div_le_iff₀ hP).mp hx.1, (le_div_iff₀ hP).mp hx.2⟩
  unfold PVal.sq PVal.Contains
  dsimp only
  simp only [fastMulInt_eq, imax_eq_max, p_int_neg_eq]
  set loA : ℤ := max 0 (max A.lo (-A.hi))
  set hiA : ℤ := max (-A.lo) A.hi
  have hloA_nn : (0 : ℝ) ≤ (loA : ℝ) := by
    have : (0 : ℤ) ≤ loA := le_max_left _ _
    exact_mod_cast this
  have hloA_le : (loA : ℝ) ≤ |x * (primalScale : ℝ)| := by
    dsimp [loA]; push_cast
    refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · exact hu.1.trans (le_abs_self _)
    · exact (neg_le_neg hu.2).trans (neg_le_abs _)
  have hhiA_ge : |x * (primalScale : ℝ)| ≤ (hiA : ℝ) := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have hZ : -A.lo ≤ hiA := le_max_left _ _
      have hR : -(A.lo : ℝ) ≤ (hiA : ℝ) := by exact_mod_cast hZ
      linarith [hu.1]
    · have hZ : A.hi ≤ hiA := le_max_right _ _
      have hR : (A.hi : ℝ) ≤ (hiA : ℝ) := by exact_mod_cast hZ
      linarith [hu.2]
  have hsq_lo : (loA : ℝ) * (loA : ℝ) ≤ (x * (primalScale : ℝ)) ^ 2 := by
    calc (loA : ℝ) * (loA : ℝ)
        ≤ |x * (primalScale : ℝ)| * |x * (primalScale : ℝ)| :=
          mul_self_le_mul_self hloA_nn hloA_le
      _ = |x * (primalScale : ℝ)| ^ 2 := (_root_.sq _).symm
      _ = (x * (primalScale : ℝ)) ^ 2 := sq_abs _
  have hsq_hi : (x * (primalScale : ℝ)) ^ 2 ≤ (hiA : ℝ) * (hiA : ℝ) := by
    calc (x * (primalScale : ℝ)) ^ 2
        = |x * (primalScale : ℝ)| ^ 2 := (sq_abs _).symm
      _ = |x * (primalScale : ℝ)| * |x * (primalScale : ℝ)| := _root_.sq _
      _ ≤ (hiA : ℝ) * (hiA : ℝ) := mul_self_le_mul_self (abs_nonneg _) hhiA_ge
  constructor
  · rw [div_le_iff₀ hP]
    have hfl : (pFloorScale (loA * loA) : ℝ) * (primalScale : ℝ) ≤ (loA : ℝ) * (loA : ℝ) := by
      exact_mod_cast pFloorScale_mul_le (loA * loA)
    have h1 : (pFloorScale (loA * loA) : ℝ) * (primalScale : ℝ) ≤
        (x ^ 2 * (primalScale : ℝ)) * (primalScale : ℝ) := by
      calc (pFloorScale (loA * loA) : ℝ) * (primalScale : ℝ) ≤ (loA : ℝ) * (loA : ℝ) := hfl
        _ ≤ (x * (primalScale : ℝ)) ^ 2 := hsq_lo
        _ = (x ^ 2 * (primalScale : ℝ)) * (primalScale : ℝ) := by ring
    exact le_of_mul_le_mul_right h1 hP
  · rw [le_div_iff₀ hP]
    have hcl : (hiA : ℝ) * (hiA : ℝ) ≤ (pCeilScale (hiA * hiA) : ℝ) * (primalScale : ℝ) := by
      exact_mod_cast le_pCeilScale_mul (hiA * hiA)
    have h1 : (x ^ 2 * (primalScale : ℝ)) * (primalScale : ℝ) ≤
        (pCeilScale (hiA * hiA) : ℝ) * (primalScale : ℝ) := by
      calc (x ^ 2 * (primalScale : ℝ)) * (primalScale : ℝ)
          = (x * (primalScale : ℝ)) ^ 2 := by ring
        _ ≤ (hiA : ℝ) * (hiA : ℝ) := hsq_hi
        _ ≤ (pCeilScale (hiA * hiA) : ℝ) * (primalScale : ℝ) := hcl
    exact le_of_mul_le_mul_right h1 hP

lemma contains_split {A : PVal} {x : ℝ} (hx : A.Contains x) :
    A.leftHalf.Contains x ∨ A.rightHalf.Contains x := by
  rcases le_total x ((A.mid : ℝ) / (primalScale : ℝ)) with h | h
  · exact Or.inl ⟨hx.1, h⟩
  · exact Or.inr ⟨h, hx.2⟩

end PVal

/-! ## `coarsenMinorantToP` and `checkMinorantListCached_sound` -/

lemma mem_of_nthOptCore {α : Type} : ∀ {xs : List α} {n : ℕ} {a : α},
    nthOptCore xs n = some a → a ∈ xs
  | [], _, _, h => by simp [nthOptCore] at h
  | x :: _, 0, a, h => by
      simp only [nthOptCore, Option.some.injEq] at h
      subst h; exact List.mem_cons_self
  | _ :: xs, n + 1, a, h => List.mem_cons_of_mem _ (mem_of_nthOptCore h)

lemma coarsenMinorantToP_le {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f)
    (ha3_bound : ‖taylorCoeff f 3‖ ≤ (33 : ℝ) / 10)
    {u : ℂ} (hu : ‖u‖ = 1) (t : ℤ × ℤ × ℤ) :
    let m := coarsenMinorantToP t
    ((m.1 : ℝ) + (m.2.1 : ℝ) * dirRealCoeff f u 2 + (m.2.2 : ℝ) * dirRealCoeff f u 3) /
        (primalScale : ℝ) ≤
      ((t.1 : ℝ) + (t.2.1 : ℝ) * dirRealCoeff f u 2 +
        (t.2.2 : ℝ) * dirRealCoeff f u 3) / (certScale : ℝ) := by
  intro m
  have hstep_pos : (0 : ℤ) < primalStep := primalStep_pos
  have hstepR : (0 : ℝ) < (primalStep : ℝ) := by exact_mod_cast hstep_pos
  have hP : (0 : ℝ) < (primalScale : ℝ) := primalScale_real_pos
  have hS : (0 : ℝ) < (certScale : ℝ) := certScale_real_pos
  let pC : ℤ := divFloor t.2.1 primalStep
  let qC : ℤ := divFloor t.2.2 primalStep
  let remP : ℤ := t.2.1 - pC * primalStep
  let remQ : ℤ := t.2.2 - qC * primalStep
  let eC : ℤ := divFloor (t.1 - remP - divCeil (33 * remQ) 10) primalStep
  have hm_eq : m = (eC, pC, qC) := by
    dsimp [m, eC, pC, qC, remP, remQ]
    unfold coarsenMinorantToP
    simp only [fastMulInt_eq, p_int_sub_eq]
  have hremP_nn : (0 : ℝ) ≤ (remP : ℝ) := by
    have : pC * primalStep ≤ t.2.1 := divFloor_mul_le t.2.1 hstep_pos
    have h0 : (0 : ℤ) ≤ remP := by dsimp [remP]; omega
    exact_mod_cast h0
  have hremQ_nn : (0 : ℝ) ≤ (remQ : ℝ) := by
    have : qC * primalStep ≤ t.2.2 := divFloor_mul_le t.2.2 hstep_pos
    have h0 : (0 : ℤ) ≤ remQ := by dsimp [remQ]; omega
    exact_mod_cast h0
  have heC_le : (eC : ℝ) * (primalStep : ℝ) ≤
      (t.1 : ℝ) - (remP : ℝ) - (divCeil (33 * remQ) 10 : ℝ) := by
    have : eC * primalStep ≤ t.1 - remP - divCeil (33 * remQ) 10 :=
      divFloor_mul_le _ hstep_pos
    exact_mod_cast this
  have hb2_abs : |dirRealCoeff f u 2| ≤ 1 := by
    unfold dirRealCoeff
    calc |(taylorCoeff f 2 * u ^ 2).re| ≤ ‖taylorCoeff f 2 * u ^ 2‖ := Complex.abs_re_le_norm _
      _ = ‖taylorCoeff f 2‖ := by rw [norm_mul, norm_pow, hu, one_pow, mul_one]
      _ ≤ 1 := norm_taylorCoeff_two_le_one hf
  have hb3_abs : |dirRealCoeff f u 3| ≤ (33 : ℝ) / 10 := by
    unfold dirRealCoeff
    calc |(taylorCoeff f 3 * u ^ 3).re| ≤ ‖taylorCoeff f 3 * u ^ 3‖ := Complex.abs_re_le_norm _
      _ = ‖taylorCoeff f 3‖ := by rw [norm_mul, norm_pow, hu, one_pow, mul_one]
      _ ≤ (33 : ℝ) / 10 := ha3_bound
  have hp_diff : -(remP : ℝ) ≤ (remP : ℝ) * dirRealCoeff f u 2 := by
    have h1 := (abs_le.mp hb2_abs).1
    nlinarith
  have hq_diff : -(divCeil (33 * remQ) 10 : ℝ) ≤ (remQ : ℝ) * dirRealCoeff f u 3 := by
    have h1 := (abs_le.mp hb3_abs).1
    have hcl : (33 : ℝ) * (remQ : ℝ) ≤ (divCeil (33 * remQ) 10 : ℝ) * 10 := by
      have : 33 * remQ ≤ divCeil (33 * remQ) 10 * 10 := le_divCeil_mul (33 * remQ) (by norm_num)
      exact_mod_cast this
    nlinarith
  have hnum_le : ((eC : ℝ) + (pC : ℝ) * dirRealCoeff f u 2 + (qC : ℝ) * dirRealCoeff f u 3) *
      (primalStep : ℝ) ≤
      (t.1 : ℝ) + (t.2.1 : ℝ) * dirRealCoeff f u 2 + (t.2.2 : ℝ) * dirRealCoeff f u 3 := by
    have hp_eq : (t.2.1 : ℝ) = (pC : ℝ) * (primalStep : ℝ) + (remP : ℝ) := by
      have : t.2.1 = pC * primalStep + remP := by dsimp [remP]; omega
      exact_mod_cast this
    have hq_eq : (t.2.2 : ℝ) = (qC : ℝ) * (primalStep : ℝ) + (remQ : ℝ) := by
      have : t.2.2 = qC * primalStep + remQ := by dsimp [remQ]; omega
      exact_mod_cast this
    have hdist : ((eC : ℝ) + (pC : ℝ) * dirRealCoeff f u 2 + (qC : ℝ) * dirRealCoeff f u 3) *
        (primalStep : ℝ) =
        (eC : ℝ) * (primalStep : ℝ) + ((pC : ℝ) * (primalStep : ℝ)) * dirRealCoeff f u 2 +
          ((qC : ℝ) * (primalStep : ℝ)) * dirRealCoeff f u 3 := by ring
    have hrhs_dist : (t.1 : ℝ) + (t.2.1 : ℝ) * dirRealCoeff f u 2 +
        (t.2.2 : ℝ) * dirRealCoeff f u 3 =
        (t.1 : ℝ) + ((pC : ℝ) * (primalStep : ℝ)) * dirRealCoeff f u 2 +
          (remP : ℝ) * dirRealCoeff f u 2 +
          ((qC : ℝ) * (primalStep : ℝ)) * dirRealCoeff f u 3 +
          (remQ : ℝ) * dirRealCoeff f u 3 := by
      rw [hp_eq, hq_eq]; ring
    rw [hdist, hrhs_dist]
    linarith
  rw [hm_eq, div_le_div_iff₀ hP hS]
  have hPS : (certScale : ℝ) = (primalScale : ℝ) * (primalStep : ℝ) := by
    exact_mod_cast primalScale_mul_step.symm
  rw [hPS]
  have hmul := mul_le_mul_of_nonneg_left hnum_le hP.le
  linarith

theorem checkMinorantListCached_sound
    {K sden : ℕ} {rc_fn : ℕ → ℕ} {bTable : List ℕ}
    (hsden : sigTailDenLo K = sden)
    (hb : buildCauchyTableAux K rc_fn (K + 1) = some bTable)
    {r_num r_den : ℕ} {rowsList : List (List RowSpec)} {valsList : List (ℤ × ℤ × ℤ)}
    (hlist : checkMinorantListCached K sden bTable r_num r_den rowsList valsList = true)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1)) (hG0 : G 0 = 0)
    (hf : IsNormalizedBlochDeriv (deriv G))
    (ha3_bound : ‖taylorCoeff (deriv G) 3‖ ≤ (33 : ℝ) / 10) :
    ∀ m ∈ valsList.map coarsenMinorantToP, ∀ u : ℂ, ‖u‖ = 1 →
      ((m.1 : ℝ) + (m.2.1 : ℝ) * dirRealCoeff (deriv G) u 2 +
        (m.2.2 : ℝ) * dirRealCoeff (deriv G) u 3) / (primalScale : ℝ) ≤
        ∫ t in (0 : ℝ)..((r_num : ℝ) / (r_den : ℝ)), (deriv G ((t : ℂ) * u)).re := by
  induction rowsList generalizing valsList with
  | nil =>
      cases valsList with
      | nil => intro m hm; simp at hm
      | cons v vs => simp [checkMinorantListCached] at hlist
  | cons rs rss ih =>
      cases valsList with
      | nil => simp [checkMinorantListCached] at hlist
      | cons v vs =>
          simp only [checkMinorantListCached, Bool.and_eq_true, beq_iff_eq] at hlist
          rcases hlist with ⟨hv, hrest⟩
          intro m hm u hu
          simp only [List.mem_map, List.mem_cons] at hm
          rcases hm with ⟨t, rfl | ht_mem, rfl⟩
          · exact (coarsenMinorantToP_le hf ha3_bound hu t).trans
              (radial_integral_ge_affine_of_cert hsden hb hv hG hG0 hf ha3_bound hu)
          · exact ih hrest (coarsenMinorantToP t) (List.mem_map_of_mem ht_mem) u hu

/-! ## `evalPMinorant`, 8-Octant `PArcTree`, and `checkPOctantTrees` Soundness -/

private lemma evalPMinorant_contains {f : ℂ → ℂ} {r₂ u₃ v₃ : ℝ}
    {b0 b1 b2 : PVal} (hb0 : b0.Contains r₂) (hb1 : b1.Contains u₃) (hb2 : b2.Contains v₃)
    (ha2 : taylorCoeff f 2 = -(r₂ : ℂ))
    (ha3 : taylorCoeff f 3 = (u₃ : ℂ) + (v₃ : ℂ) * Complex.I)
    {u : ℂ} (hu : ‖u‖ = 1) {ux uy : PVal}
    (hux : ux.Contains u.re) (huy : uy.Contains u.im)
    (m : ℤ × ℤ × ℤ) :
    (evalPMinorant m b0 b1 b2 ux uy).Contains
      (((m.1 : ℝ) + (m.2.1 : ℝ) * dirRealCoeff f u 2 + (m.2.2 : ℝ) * dirRealCoeff f u 3) /
        (primalScale : ℝ)) := by
  have hxy : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h := complex_norm_sq_eq u; rw [hu] at h; linarith
  have hb2_eq : dirRealCoeff f u 2 = (-r₂) * (1 - 2 * u.im ^ 2) := by
    unfold dirRealCoeff; rw [ha2, sq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
    have hid : -r₂ * (u.re * u.re - u.im * u.im) - (-r₂) * (1 - 2 * u.im ^ 2) =
        -r₂ * (u.re ^ 2 + u.im ^ 2 - 1) := by ring
    rw [hxy, sub_self, mul_zero] at hid; linarith
  have hb3_eq : dirRealCoeff f u 3 =
      u₃ * (u.re * (1 - 4 * u.im ^ 2)) - v₃ * (u.im * (3 - 4 * u.im ^ 2)) := by
    unfold dirRealCoeff; rw [ha3]
    have hu3 : u ^ 3 = u * (u * u) := by ring
    rw [hu3]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add]
    have hid :
        u₃ * (u.re * (u.re * u.re - u.im * u.im) - u.im * (u.re * u.im + u.im * u.re)) -
          v₃ * (u.re * (u.re * u.im + u.im * u.re) + u.im * (u.re * u.re - u.im * u.im)) -
          (u₃ * (u.re * (1 - 4 * u.im ^ 2)) - v₃ * (u.im * (3 - 4 * u.im ^ 2))) =
        (u₃ * u.re - 3 * v₃ * u.im) * (u.re ^ 2 + u.im ^ 2 - 1) := by ring
    rw [hxy, sub_self, mul_zero] at hid; linarith
  have h1_iv : (PVal.pt primalScale).Contains 1 := by
    simpa [fastMulInt_eq] using PVal.contains_pt_int 1
  have hcos2 : ((PVal.pt primalScale).sub ((PVal.pt (fastMulInt 2 primalScale)).mul uy.sq)).Contains
      (1 - 2 * u.im ^ 2) :=
    PVal.contains_sub h1_iv (by
      simpa using PVal.contains_mul (PVal.contains_pt_int 2) (PVal.contains_sq huy))
  have hcos3 : (ux.mul ((PVal.pt primalScale).sub
      ((PVal.pt (fastMulInt 4 primalScale)).mul uy.sq))).Contains
      (u.re * (1 - 4 * u.im ^ 2)) :=
    PVal.contains_mul hux (PVal.contains_sub h1_iv (by
      simpa using PVal.contains_mul (PVal.contains_pt_int 4) (PVal.contains_sq huy)))
  have hsin3 : (uy.mul ((PVal.pt (fastMulInt 3 primalScale)).sub
      ((PVal.pt (fastMulInt 4 primalScale)).mul uy.sq))).Contains
      (u.im * (3 - 4 * u.im ^ 2)) :=
    PVal.contains_mul huy (PVal.contains_sub (by simpa using PVal.contains_pt_int 3) (by
      simpa using PVal.contains_mul (PVal.contains_pt_int 4) (PVal.contains_sq huy)))
  have hrew : ((m.1 : ℝ) + (m.2.1 : ℝ) * dirRealCoeff f u 2 + (m.2.2 : ℝ) * dirRealCoeff f u 3) /
      (primalScale : ℝ) =
      ((m.1 : ℝ) / (primalScale : ℝ) +
        ((m.2.1 : ℝ) / (primalScale : ℝ)) * ((-r₂) * (1 - 2 * u.im ^ 2))) +
        ((m.2.2 : ℝ) / (primalScale : ℝ)) *
          (u₃ * (u.re * (1 - 4 * u.im ^ 2)) - v₃ * (u.im * (3 - 4 * u.im ^ 2))) := by
    rw [hb2_eq, hb3_eq]; ring
  rw [hrew]
  unfold evalPMinorant
  exact PVal.contains_add
    (PVal.contains_add (PVal.contains_pt m.1)
      (PVal.contains_mul (PVal.contains_pt m.2.1)
        (PVal.contains_mul (PVal.contains_neg hb0) hcos2)))
    (PVal.contains_mul (PVal.contains_pt m.2.2)
      (PVal.contains_sub (PVal.contains_mul hb1 hcos3) (PVal.contains_mul hb2 hsin3)))

private lemma checkPArcTree_sound {f : ℂ → ℂ} {I_rad : ℂ → ℝ}
    {minorants : List (ℤ × ℤ × ℤ)}
    (hmin_valid : ∀ m ∈ minorants, ∀ u : ℂ, ‖u‖ = 1 →
      ((m.1 : ℝ) + (m.2.1 : ℝ) * dirRealCoeff f u 2 + (m.2.2 : ℝ) * dirRealCoeff f u 3) /
        (primalScale : ℝ) ≤ I_rad u)
    {b0 b1 b2 : PVal} {r₂ u₃ v₃ : ℝ}
    (hb0 : b0.Contains r₂) (hb1 : b1.Contains u₃) (hb2 : b2.Contains v₃)
    (ha2 : taylorCoeff f 2 = -(r₂ : ℂ))
    (ha3 : taylorCoeff f 3 = (u₃ : ℂ) + (v₃ : ℂ) * Complex.I)
    {cxP cyP rMinP rhoNum rhoDen : ℤ} (hrhoD : 0 < rhoDen) {oct : ℕ}
    {s t : ℝ} (ht_nn : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1)
    {u : ℂ} (hu : ‖u‖ = 1)
    (hoct : ∀ (S T : PVal), S.Contains s → T.Contains t →
      (pOctantXY oct S T).1.Contains u.re ∧ (pOctantXY oct S T).2.Contains u.im) :
    let c : ℂ := (((cxP : ℝ) / (primalScale : ℝ) : ℝ) : ℂ) +
      (((cyP : ℝ) / (primalScale : ℝ) : ℝ) : ℂ) * Complex.I
    ∀ (tr : PArcTree) (S : PVal),
      checkPArcTree minorants b0 b1 b2 cxP cyP rMinP rhoNum rhoDen oct tr S = true →
      S.Contains s →
      (rMinP : ℝ) / (primalScale : ℝ) ≤ I_rad u ∧
        (rhoNum : ℝ) / (rhoDen : ℝ) ≤ I_rad u - (c * star u).re := by
  have hP : (0 : ℝ) < (primalScale : ℝ) := primalScale_real_pos
  have hRD : (0 : ℝ) < (rhoDen : ℝ) := by exact_mod_cast hrhoD
  intro c tr
  induction tr with
  | split l r ihl ihr =>
      intro S hchk hS
      simp only [checkPArcTree, Bool.and_eq_true] at hchk
      rcases PVal.contains_split hS with hl | hr
      · exact ihl S.leftHalf hchk.1 hl
      · exact ihr S.rightHalf hchk.2 hr
  | leaf shiftIdx minIdx tLo tHi =>
      intro S hchk hS
      unfold checkPArcTree at hchk
      dsimp only at hchk
      split at hchk
      swap
      · simp at hchk
      rename_i hcond
      simp only [Bool.and_eq_true, intBle_eq_true_iff, fastMulInt_eq, p_int_add_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨hS0, _⟩, ht0⟩, ht_le⟩, hlo_sq⟩, hhi_sq⟩
      cases hmS : nthOptCore minorants shiftIdx with
      | none => rw [hmS] at hchk; simp at hchk
      | some mShift =>
          rw [hmS] at hchk
          cases hmM : nthOptCore minorants minIdx with
          | none => rw [hmM] at hchk; simp at hchk
          | some mMin =>
              rw [hmM] at hchk
              simp only [Bool.and_eq_true, intBle_eq_true_iff, fastMulInt_eq] at hchk
              rcases hchk with ⟨hrMin_le, hρ_le⟩
              have hS_loR : (S.lo : ℝ) ≤ s * (primalScale : ℝ) := (div_le_iff₀ hP).mp hS.1
              have hS_hiR : s * (primalScale : ℝ) ≤ (S.hi : ℝ) := (le_div_iff₀ hP).mp hS.2
              have hS0R : (0 : ℝ) ≤ (S.lo : ℝ) := by exact_mod_cast hS0
              have ht0R : (0 : ℝ) ≤ (tLo : ℝ) := by exact_mod_cast ht0
              have hloR : (tLo : ℝ) ^ 2 + (S.hi : ℝ) ^ 2 ≤ (primalScale : ℝ) ^ 2 := by
                have : (tLo : ℝ) * (tLo : ℝ) + (S.hi : ℝ) * (S.hi : ℝ) ≤
                    (primalScale : ℝ) * (primalScale : ℝ) := by exact_mod_cast hlo_sq
                linarith [sq (tLo : ℝ), sq (S.hi : ℝ), sq (primalScale : ℝ)]
              have hhiR : (primalScale : ℝ) ^ 2 ≤ (tHi : ℝ) ^ 2 + (S.lo : ℝ) ^ 2 := by
                have : (primalScale : ℝ) * (primalScale : ℝ) ≤
                    (tHi : ℝ) * (tHi : ℝ) + (S.lo : ℝ) * (S.lo : ℝ) := by exact_mod_cast hhi_sq
                linarith [sq (tHi : ℝ), sq (S.lo : ℝ), sq (primalScale : ℝ)]
              have hstP : (s * (primalScale : ℝ)) ^ 2 + (t * (primalScale : ℝ)) ^ 2 =
                  (primalScale : ℝ) ^ 2 := by
                calc (s * (primalScale : ℝ)) ^ 2 + (t * (primalScale : ℝ)) ^ 2
                    = (s ^ 2 + t ^ 2) * (primalScale : ℝ) ^ 2 := by ring
                  _ = (primalScale : ℝ) ^ 2 := by rw [hst, one_mul]
              have hT_cont : (⟨tLo, tHi⟩ : PVal).Contains t := by
                have hsP_nn : 0 ≤ s * (primalScale : ℝ) := hS0R.trans hS_loR
                have htP_nn : 0 ≤ t * (primalScale : ℝ) := mul_nonneg ht_nn hP.le
                have hShi2 : (s * (primalScale : ℝ)) ^ 2 ≤ (S.hi : ℝ) ^ 2 :=
                  mul_self_le_mul_self hsP_nn hS_hiR |> fun h => by simpa [sq] using h
                have hSlo2 : (S.lo : ℝ) ^ 2 ≤ (s * (primalScale : ℝ)) ^ 2 :=
                  mul_self_le_mul_self hS0R hS_loR |> fun h => by simpa [sq] using h
                have htLo2 : (tLo : ℝ) ^ 2 ≤ (t * (primalScale : ℝ)) ^ 2 := by linarith
                have htHi2 : (t * (primalScale : ℝ)) ^ 2 ≤ (tHi : ℝ) ^ 2 := by linarith
                have htHiR_nn : (0 : ℝ) ≤ (tHi : ℝ) := ht0R.trans (by exact_mod_cast ht_le)
                constructor
                · rw [div_le_iff₀ hP]
                  exact (sq_le_sq₀ ht0R htP_nn).mp htLo2
                · rw [le_div_iff₀ hP]
                  exact (sq_le_sq₀ htP_nn htHiR_nn).mp htHi2
              rcases hoct S ⟨tLo, tHi⟩ hS hT_cont with ⟨hUx, hUy⟩
              have hrawM := evalPMinorant_contains hb0 hb1 hb2 ha2 ha3 hu hUx hUy mMin
              have hrawS := evalPMinorant_contains hb0 hb1 hb2 ha2 ha3 hu hUx hUy mShift
              have hI_M := hmin_valid mMin (mem_of_nthOptCore hmM) u hu
              have hI_S := hmin_valid mShift (mem_of_nthOptCore hmS) u hu
              have hc_re : (c * star u).re =
                  ((cxP : ℝ) / (primalScale : ℝ)) * u.re +
                    ((cyP : ℝ) / (primalScale : ℝ)) * u.im := by
                dsimp [c]
                simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
                  Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
                  Complex.conj_re, Complex.conj_im]
                ring
              let U := pOctantXY oct S ⟨tLo, tHi⟩
              have hc_cont : (((PVal.pt cxP).mul U.1).add ((PVal.pt cyP).mul U.2)).Contains
                  ((c * star u).re) := by
                rw [hc_re]
                exact PVal.contains_add
                  (PVal.contains_mul (PVal.contains_pt cxP) hUx)
                  (PVal.contains_mul (PVal.contains_pt cyP) hUy)
              have hsub_cont := PVal.contains_sub hrawS hc_cont
              have hrMin_real : (rMinP : ℝ) / (primalScale : ℝ) ≤
                  ((evalPMinorant mMin b0 b1 b2 U.1 U.2).lo : ℝ) / (primalScale : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast hrMin_le) hP.le
              have hρ_real : (rhoNum : ℝ) / (rhoDen : ℝ) ≤
                  (((evalPMinorant mShift b0 b1 b2 U.1 U.2).sub
                    (((PVal.pt cxP).mul U.1).add ((PVal.pt cyP).mul U.2))).lo : ℝ) /
                    (primalScale : ℝ) := by
                rw [div_le_div_iff₀ hRD hP]
                have hR : (rhoNum : ℝ) * (primalScale : ℝ) ≤
                    (rhoDen : ℝ) *
                      (((evalPMinorant mShift b0 b1 b2 U.1 U.2).sub
                        (((PVal.pt cxP).mul U.1).add ((PVal.pt cyP).mul U.2))).lo : ℝ) := by
                  exact_mod_cast hρ_le
                linarith
              exact ⟨(hrMin_real.trans hrawM.1).trans hI_M,
                (hρ_real.trans hsub_cont.1).trans (sub_le_sub_right hI_S _)⟩

private lemma pArcRoot_contains {s : ℝ} (hs0 : 0 ≤ s) (hs34 : s ≤ (3 : ℝ) / 4) :
    pArcRoot.Contains s := by
  have hdiv : divFloor (fastMulInt 3 primalScale) 4 * 4 = 3 * primalScale := by
    unfold primalScale primalScaleNat divFloor fastMulInt
    decide
  have hP : (0 : ℝ) < (primalScale : ℝ) := primalScale_real_pos
  unfold pArcRoot PVal.Contains
  dsimp only
  rw [Int.cast_zero, zero_div]
  refine ⟨hs0, hs34.trans ?_⟩
  rw [div_le_div_iff₀ (by norm_num) hP]
  have hR : (divFloor (fastMulInt 3 primalScale) 4 : ℝ) * 4 = 3 * (primalScale : ℝ) := by
    exact_mod_cast hdiv
  linarith

theorem checkPOctantTrees_sound {f : ℂ → ℂ} {I_rad : ℂ → ℝ}
    {minorants : List (ℤ × ℤ × ℤ)}
    (hmin_valid : ∀ m ∈ minorants, ∀ u : ℂ, ‖u‖ = 1 →
      ((m.1 : ℝ) + (m.2.1 : ℝ) * dirRealCoeff f u 2 + (m.2.2 : ℝ) * dirRealCoeff f u 3) /
        (primalScale : ℝ) ≤ I_rad u)
    {b0 b1 b2 : PVal} {r₂ u₃ v₃ : ℝ}
    (hb0 : b0.Contains r₂) (hb1 : b1.Contains u₃) (hb2 : b2.Contains v₃)
    (ha2 : taylorCoeff f 2 = -(r₂ : ℂ))
    (ha3 : taylorCoeff f 3 = (u₃ : ℂ) + (v₃ : ℂ) * Complex.I)
    {cxP cyP rMinP rhoNum rhoDen : ℤ} (hrhoD : 0 < rhoDen) {ts : POctantTrees}
    (htrees : checkPOctantTrees minorants b0 b1 b2 cxP cyP rMinP rhoNum rhoDen ts = true) :
    let c : ℂ := (((cxP : ℝ) / (primalScale : ℝ) : ℝ) : ℂ) +
      (((cyP : ℝ) / (primalScale : ℝ) : ℝ) : ℂ) * Complex.I
    ∀ u ∈ sphere (0 : ℂ) 1,
      (rMinP : ℝ) / (primalScale : ℝ) ≤ I_rad u ∧
        (rhoNum : ℝ) / (rhoDen : ℝ) ≤ I_rad u - (c * star u).re := by
  intro c u hu
  rw [mem_sphere_zero_iff_norm] at hu
  unfold checkPOctantTrees at htrees
  simp only [Bool.and_eq_true] at htrees
  rcases htrees with ⟨⟨⟨⟨⟨⟨⟨ht0, ht1⟩, ht2⟩, ht3⟩, ht4⟩, ht5⟩, ht6⟩, ht7⟩
  have hxy : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h := complex_norm_sq_eq u; rw [hu] at h; linarith
  have hor : |u.im| ≤ (3 : ℝ) / 4 ∨ |u.re| ≤ (3 : ℝ) / 4 := by
    by_contra h; push Not at h
    have hx2 : ((3 : ℝ) / 4) ^ 2 < u.re ^ 2 := by rw [← sq_abs u.re]; nlinarith [h.2]
    have hy2 : ((3 : ℝ) / 4) ^ 2 < u.im ^ 2 := by rw [← sq_abs u.im]; nlinarith [h.1]
    linarith
  rcases hor with hy | hx
  · have hst : |u.im| ^ 2 + |u.re| ^ 2 = 1 := by rw [sq_abs, sq_abs]; linarith
    have hroot := pArcRoot_contains (abs_nonneg u.im) hy
    rcases le_total 0 u.im with hy0 | hy0 <;> rcases le_total 0 u.re with hx0 | hx0
    · refine checkPArcTree_sound hmin_valid hb0 hb1 hb2 ha2 ha3 hrhoD (abs_nonneg _) hst hu ?_
        ts.t0 pArcRoot ht0 hroot
      intro S T hS hT; rw [abs_of_nonneg hy0] at hS; rw [abs_of_nonneg hx0] at hT
      exact ⟨hT, hS⟩
    · refine checkPArcTree_sound hmin_valid hb0 hb1 hb2 ha2 ha3 hrhoD (abs_nonneg _) hst hu ?_
        ts.t1 pArcRoot ht1 hroot
      intro S T hS hT; rw [abs_of_nonneg hy0] at hS; rw [abs_of_nonpos hx0] at hT
      simpa [pOctantXY] using And.intro (PVal.contains_neg hT) hS
    · refine checkPArcTree_sound hmin_valid hb0 hb1 hb2 ha2 ha3 hrhoD (abs_nonneg _) hst hu ?_
        ts.t2 pArcRoot ht2 hroot
      intro S T hS hT; rw [abs_of_nonpos hy0] at hS; rw [abs_of_nonneg hx0] at hT
      simpa [pOctantXY] using And.intro hT (PVal.contains_neg hS)
    · refine checkPArcTree_sound hmin_valid hb0 hb1 hb2 ha2 ha3 hrhoD (abs_nonneg _) hst hu ?_
        ts.t3 pArcRoot ht3 hroot
      intro S T hS hT; rw [abs_of_nonpos hy0] at hS; rw [abs_of_nonpos hx0] at hT
      simpa [pOctantXY] using And.intro (PVal.contains_neg hT) (PVal.contains_neg hS)
  · have hst : |u.re| ^ 2 + |u.im| ^ 2 = 1 := by rw [sq_abs, sq_abs]; linarith
    have hroot := pArcRoot_contains (abs_nonneg u.re) hx
    rcases le_total 0 u.re with hx0 | hx0 <;> rcases le_total 0 u.im with hy0 | hy0
    · refine checkPArcTree_sound hmin_valid hb0 hb1 hb2 ha2 ha3 hrhoD (abs_nonneg _) hst hu ?_
        ts.t4 pArcRoot ht4 hroot
      intro S T hS hT; rw [abs_of_nonneg hx0] at hS; rw [abs_of_nonneg hy0] at hT
      exact ⟨hS, hT⟩
    · refine checkPArcTree_sound hmin_valid hb0 hb1 hb2 ha2 ha3 hrhoD (abs_nonneg _) hst hu ?_
        ts.t5 pArcRoot ht5 hroot
      intro S T hS hT; rw [abs_of_nonneg hx0] at hS; rw [abs_of_nonpos hy0] at hT
      simpa [pOctantXY] using And.intro hS (PVal.contains_neg hT)
    · refine checkPArcTree_sound hmin_valid hb0 hb1 hb2 ha2 ha3 hrhoD (abs_nonneg _) hst hu ?_
        ts.t6 pArcRoot ht6 hroot
      intro S T hS hT; rw [abs_of_nonpos hx0] at hS; rw [abs_of_nonneg hy0] at hT
      simpa [pOctantXY] using And.intro (PVal.contains_neg hS) hT
    · refine checkPArcTree_sound hmin_valid hb0 hb1 hb2 ha2 ha3 hrhoD (abs_nonneg _) hst hu ?_
        ts.t7 pArcRoot ht7 hroot
      intro S T hS hT; rw [abs_of_nonpos hx0] at hS; rw [abs_of_nonpos hy0] at hT
      simpa [pOctantXY] using And.intro (PVal.contains_neg hS) (PVal.contains_neg hT)

/-! ## `checkPLinearCut` and `checkPPrimalTree` Soundness -/

private lemma checkPLinearCut_refutes {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f)
    {b0 b1 b2 : PVal} {r₂ u₃ v₃ : ℝ}
    (hb0 : b0.Contains r₂) (hb1 : b1.Contains u₃) (hb2 : b2.Contains v₃)
    (ha2 : taylorCoeff f 2 = -(r₂ : ℂ))
    (ha3 : taylorCoeff f 3 = (u₃ : ℂ) + (v₃ : ℂ) * Complex.I)
    {rhoNum rhoDen m tz : ℤ}
    (hcut : checkPLinearCut b0 b1 b2 rhoNum rhoDen m tz = true) : False := by
  have hP : (0 : ℝ) < (primalScale : ℝ) := primalScale_real_pos
  unfold checkPLinearCut at hcut
  dsimp only at hcut
  split at hcut
  swap
  · simp at hcut
  rename_i hcond
  simp only [Bool.and_eq_true, intBlt_eq_true_iff, fastMulInt_eq] at hcond hcut
  rcases hcond with ⟨⟨hrn_pos, hrd_pos⟩, h11_9⟩
  let zTriple : ℤ × ℤ × ℤ :=
    if intBle m 0 then (-1, 0, 1)
    else (m * m - tz * tz, 2 * m * tz, m * m + tz * tz)
  have hzt_spec : 0 < zTriple.2.2 ∧
      zTriple.1 * zTriple.1 + zTriple.2.1 * zTriple.2.1 = zTriple.2.2 * zTriple.2.2 := by
    dsimp [zTriple]
    by_cases hm : m ≤ 0
    · rw [(intBle_eq_true_iff m 0).mpr hm]; simp
    · have hbf : intBle m 0 = false :=
        Bool.eq_false_iff.mpr fun h => hm ((intBle_eq_true_iff m 0).mp h)
      rw [hbf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hm_pos : 0 < m := lt_of_not_ge hm
      refine ⟨by nlinarith [sq_nonneg tz], by ring⟩
  set nx : ℤ := zTriple.1
  set ny : ℤ := zTriple.2.1
  set dz : ℤ := zTriple.2.2
  have hdz_pos : 0 < dz := hzt_spec.1
  have hdzR : (0 : ℝ) < (dz : ℝ) := by exact_mod_cast hdz_pos
  let ζ : ℂ := (((nx : ℝ) / (dz : ℝ) : ℝ) : ℂ) + (((ny : ℝ) / (dz : ℝ) : ℝ) : ℂ) * Complex.I
  have hζ_norm : ‖ζ‖ = 1 := by
    have hsq : ‖ζ‖ ^ 2 = 1 := by
      rw [complex_norm_sq_eq]
      have hre : ζ.re = (nx : ℝ) / (dz : ℝ) := by simp [ζ]
      have him : ζ.im = (ny : ℝ) / (dz : ℝ) := by simp [ζ]
      rw [hre, him]
      have hpyth : (nx : ℝ) * (nx : ℝ) + (ny : ℝ) * (ny : ℝ) = (dz : ℝ) * (dz : ℝ) := by
        exact_mod_cast hzt_spec.2
      field_simp [hdzR.ne']
      linarith
    nlinarith [norm_nonneg ζ]
  let ρ : ℝ := (rhoNum : ℝ) / (rhoDen : ℝ)
  have hrdR : (0 : ℝ) < (rhoDen : ℝ) := by exact_mod_cast hrd_pos
  have hρ0 : 0 < ρ := div_pos (by exact_mod_cast hrn_pos) hrdR
  have hρ_lt : ρ < (9 : ℝ) / 11 := by
    dsimp [ρ]; rw [div_lt_div_iff₀ hrdR (by norm_num)]
    have : 11 * (rhoNum : ℝ) < 9 * (rhoDen : ℝ) := by exact_mod_cast h11_9
    linarith
  have hbloch := bloch_linear_cut_bound hf ha2 ha3 hρ0 hρ_lt hζ_norm
  have hzt_eq : (if intBle m 0 = true then (-1, 0, 1)
      else (Int.sub (m * m) (tz * tz), 2 * m * tz, Int.add (m * m) (tz * tz))) =
      (nx, ny, dz) := rfl
  rw [hzt_eq] at hcut
  dsimp only at hcut
  simp only [p_int_sub_eq, p_int_neg_eq] at hcut
  have hdz2_pos : 0 < dz * dz := mul_pos hdz_pos hdz_pos
  have hden3_pos : 0 < rhoDen * (dz * dz * dz) :=
    mul_pos hrd_pos (mul_pos hdz2_pos hdz_pos)
  have hc2_cont := PVal.contains_ofRat (-(nx * nx - ny * ny)) hdz2_pos
  have hc3x_cont := PVal.contains_ofRat (rhoNum * (nx * (nx * nx - 3 * (ny * ny)))) hden3_pos
  have hc3y_cont := PVal.contains_ofRat (-(rhoNum * (ny * (3 * (nx * nx) - ny * ny)))) hden3_pos
  have hlhs_cont := PVal.contains_add
    (PVal.contains_add (PVal.contains_mul hc2_cont hb0) (PVal.contains_mul hc3x_cont hb1))
    (PVal.contains_mul hc3y_cont hb2)
  have hlhs_eq :
      ((-(nx * nx - ny * ny) : ℤ) : ℝ) / ((dz * dz : ℤ) : ℝ) * r₂ +
        ((rhoNum * (nx * (nx * nx - 3 * (ny * ny))) : ℤ) : ℝ) /
          ((rhoDen * (dz * dz * dz) : ℤ) : ℝ) * u₃ +
        ((-(rhoNum * (ny * (3 * (nx * nx) - ny * ny))) : ℤ) : ℝ) /
          ((rhoDen * (dz * dz * dz) : ℤ) : ℝ) * v₃ =
      -r₂ * (ζ ^ 2).re + ρ * (u₃ * (ζ ^ 3).re - v₃ * (ζ ^ 3).im) := by
    have hre : ζ.re = (nx : ℝ) / (dz : ℝ) := by simp [ζ]
    have him : ζ.im = (ny : ℝ) / (dz : ℝ) := by simp [ζ]
    have hz2 : (ζ ^ 2).re = ζ.re * ζ.re - ζ.im * ζ.im := by
      rw [sq, Complex.mul_re]
    have hz3_re : (ζ ^ 3).re = ζ.re * (ζ.re * ζ.re - 3 * (ζ.im * ζ.im)) := by
      have h3 : ζ ^ 3 = ζ * (ζ * ζ) := by ring
      rw [h3]; simp only [Complex.mul_re, Complex.mul_im]; ring
    have hz3_im : (ζ ^ 3).im = ζ.im * (3 * (ζ.re * ζ.re) - ζ.im * ζ.im) := by
      have h3 : ζ ^ 3 = ζ * (ζ * ζ) := by ring
      rw [h3]; simp only [Complex.mul_re, Complex.mul_im]; ring
    rw [hz2, hz3_re, hz3_im, hre, him]
    dsimp [ρ]; push_cast; field_simp [hdzR.ne', hrdR.ne']; ring
  rw [hlhs_eq] at hlhs_cont
  have hrd2_sub_pos : 0 < rhoDen * rhoDen - rhoNum * rhoNum := by
    have hrn_lt_rd : rhoNum < rhoDen := by omega
    nlinarith
  have hrhs2_den_pos : 0 < 29160 * rhoDen * (9 * rhoDen - 11 * rhoNum) :=
    mul_pos (mul_pos (by norm_num) hrd_pos) (by omega)
  have hrhs1_cont := PVal.contains_ofRat (rhoDen * rhoDen) hrd2_sub_pos
  have hrhs2_cont := PVal.contains_ofRat (1771561 * (rhoNum * rhoNum)) hrhs2_den_pos
  have hrhs_cont := PVal.contains_add hrhs1_cont hrhs2_cont
  have hrhs_eq :
      ((rhoDen * rhoDen : ℤ) : ℝ) / ((rhoDen * rhoDen - rhoNum * rhoNum : ℤ) : ℝ) +
        ((1771561 * (rhoNum * rhoNum) : ℤ) : ℝ) /
          ((29160 * rhoDen * (9 * rhoDen - 11 * rhoNum) : ℤ) : ℝ) =
      1 / (1 - ρ ^ 2) + ((1771561 : ℝ) / 262440) * ρ ^ 2 * 9 / (9 - 11 * ρ) := by
    have h1mρ2 : 1 - ρ ^ 2 ≠ 0 := by
      have : ρ < 1 := lt_trans hρ_lt (by norm_num)
      nlinarith
    have h9m11 : 9 - 11 * ρ ≠ 0 := by linarith
    have hsub1 : (rhoDen : ℝ) * (rhoDen : ℝ) - (rhoNum : ℝ) * (rhoNum : ℝ) ≠ 0 := by
      have : (0 : ℝ) < ((rhoDen * rhoDen - rhoNum * rhoNum : ℤ) : ℝ) := by
        exact_mod_cast hrd2_sub_pos
      push_cast at this; exact this.ne'
    have hsub2 : 9 * (rhoDen : ℝ) - 11 * (rhoNum : ℝ) ≠ 0 := by
      have : 11 * (rhoNum : ℝ) < 9 * (rhoDen : ℝ) := by exact_mod_cast h11_9
      linarith
    dsimp [ρ]; push_cast
    field_simp [hrdR.ne', h1mρ2, h9m11, hsub1, hsub2]
    ring
  rw [hrhs_eq] at hrhs_cont
  have hcutR : (((PVal.ofRat (rhoDen * rhoDen) (rhoDen * rhoDen - rhoNum * rhoNum)).add
      (PVal.ofRat (1771561 * (rhoNum * rhoNum))
        (29160 * rhoDen * (9 * rhoDen - 11 * rhoNum)))).hi : ℝ) / (primalScale : ℝ) <
      ((((PVal.ofRat (-(nx * nx - ny * ny)) (dz * dz)).mul b0).add
        ((PVal.ofRat (rhoNum * (nx * (nx * nx - 3 * (ny * ny))))
          (rhoDen * (dz * dz * dz))).mul b1)).add
        ((PVal.ofRat (-(rhoNum * (ny * (3 * (nx * nx) - ny * ny))))
          (rhoDen * (dz * dz * dz))).mul b2)).lo / (primalScale : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast hcut) hP
  linarith [hlhs_cont.1, hrhs_cont.2, hbloch]

theorem checkPPrimalTree_sound {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f)
    {I_rad : ℂ → ℝ} {minorants : List (ℤ × ℤ × ℤ)}
    (hmin_valid : ∀ m ∈ minorants, ∀ u : ℂ, ‖u‖ = 1 →
      ((m.1 : ℝ) + (m.2.1 : ℝ) * dirRealCoeff f u 2 + (m.2.2 : ℝ) * dirRealCoeff f u 3) /
        (primalScale : ℝ) ≤ I_rad u)
    {eLoNum eLoDen eHiNum eHiDen rhoNum rhoDen : ℤ}
    (heLoD : 0 < eLoDen) (heHiD : 0 < eHiDen) (hrhoD : 0 < rhoDen)
    {r₂ u₃ v₃ : ℝ}
    (hband_lo : ((eLoNum : ℝ) / (eLoDen : ℝ)) ^ 2 ≤ u₃ ^ 2 + v₃ ^ 2)
    (hband_hi : u₃ ^ 2 + v₃ ^ 2 ≤ ((eHiNum : ℝ) / (eHiDen : ℝ)) ^ 2)
    (ha2 : taylorCoeff f 2 = -(r₂ : ℂ))
    (ha3 : taylorCoeff f 3 = (u₃ : ℂ) + (v₃ : ℂ) * Complex.I) :
    ∀ (tr : PPrimalTree) (b0 b1 b2 : PVal),
      checkPPrimalTree minorants eLoNum eLoDen eHiNum eHiDen rhoNum rhoDen tr b0 b1 b2 = true →
      b0.Contains r₂ → b1.Contains u₃ → b2.Contains v₃ →
      ∃ (c : ℂ) (r_min : ℝ),
        ‖c‖ < r_min ∧
        (∀ u ∈ sphere (0 : ℂ) 1, r_min ≤ I_rad u) ∧
        (∀ u ∈ sphere (0 : ℂ) 1, (rhoNum : ℝ) / (rhoDen : ℝ) ≤ I_rad u - (c * star u).re) := by
  have hP : (0 : ℝ) < (primalScale : ℝ) := primalScale_real_pos
  have heLoDR : (0 : ℝ) < (eLoDen : ℝ) := by exact_mod_cast heLoD
  have heHiDR : (0 : ℝ) < (eHiDen : ℝ) := by exact_mod_cast heHiD
  intro tr
  induction tr with
  | split axis l r ihl ihr =>
      intro b0 b1 b2 hchk hb0 hb1 hb2
      unfold checkPPrimalTree at hchk
      cases axis with
      | zero =>
          simp only [Bool.and_eq_true] at hchk
          rcases PVal.contains_split hb0 with hl | hr
          · exact ihl b0.leftHalf b1 b2 hchk.1 hl hb1 hb2
          · exact ihr b0.rightHalf b1 b2 hchk.2 hr hb1 hb2
      | succ ax1 =>
          cases ax1 with
          | zero =>
              simp only [Bool.and_eq_true] at hchk
              rcases PVal.contains_split hb1 with hl | hr
              · exact ihl b0 b1.leftHalf b2 hchk.1 hb0 hl hb2
              · exact ihr b0 b1.rightHalf b2 hchk.2 hb0 hr hb2
          | succ _ =>
              simp only [Bool.and_eq_true] at hchk
              rcases PVal.contains_split hb2 with hl | hr
              · exact ihl b0 b1 b2.leftHalf hchk.1 hb0 hb1 hl
              · exact ihr b0 b1 b2.rightHalf hchk.2 hb0 hb1 hr
  | leaf w =>
      intro b0 b1 b2 hw hb0 hb1 hb2
      unfold checkPPrimalTree checkPPrimalLeaf at hw
      cases w with
      | bandLoOut =>
          dsimp only at hw
          simp only [intBlt_eq_true_iff, fastMulInt_eq] at hw
          have hsq := PVal.contains_add (PVal.contains_sq hb1) (PVal.contains_sq hb2)
          have hlt : ((b1.sq.add b2.sq).hi : ℝ) / (primalScale : ℝ) <
              ((eLoNum : ℝ) / (eLoDen : ℝ)) ^ 2 := by
            rw [div_pow, div_lt_div_iff₀ hP (pow_pos heLoDR 2)]
            have hR : ((b1.sq.add b2.sq).hi : ℝ) * ((eLoDen : ℝ) * (eLoDen : ℝ)) <
                ((eLoNum : ℝ) * (eLoNum : ℝ)) * (primalScale : ℝ) := by exact_mod_cast hw
            linarith [sq (eLoDen : ℝ), sq (eLoNum : ℝ)]
          linarith [hsq.2]
      | bandHiOut =>
          dsimp only at hw
          simp only [intBlt_eq_true_iff, fastMulInt_eq] at hw
          have hsq := PVal.contains_add (PVal.contains_sq hb1) (PVal.contains_sq hb2)
          have hgt : ((eHiNum : ℝ) / (eHiDen : ℝ)) ^ 2 <
              ((b1.sq.add b2.sq).lo : ℝ) / (primalScale : ℝ) := by
            rw [div_pow, div_lt_div_iff₀ (pow_pos heHiDR 2) hP]
            have hR : ((eHiNum : ℝ) * (eHiNum : ℝ)) * (primalScale : ℝ) <
                ((b1.sq.add b2.sq).lo : ℝ) * ((eHiDen : ℝ) * (eHiDen : ℝ)) := by exact_mod_cast hw
            linarith [sq (eHiDen : ℝ), sq (eHiNum : ℝ)]
          linarith [hsq.1]
      | linearCut cutRhoNum cutRhoDen m tz =>
          exact False.elim (checkPLinearCut_refutes hf hb0 hb1 hb2 ha2 ha3 hw)
      | certified cxP cyP rMinP octTrees =>
          dsimp only at hw
          simp only [Bool.and_eq_true, intBlt_eq_true_iff, fastMulInt_eq, p_int_add_eq] at hw
          rcases hw with ⟨⟨hrMin_pos, hc_sq_lt⟩, hoct⟩
          let c : ℂ := (((cxP : ℝ) / (primalScale : ℝ) : ℝ) : ℂ) +
            (((cyP : ℝ) / (primalScale : ℝ) : ℝ) : ℂ) * Complex.I
          have hall := checkPOctantTrees_sound hmin_valid hb0 hb1 hb2 ha2 ha3 hrhoD hoct
          have hc_lt : ‖c‖ < (rMinP : ℝ) / (primalScale : ℝ) := by
            have hrMinR : (0 : ℝ) < (rMinP : ℝ) / (primalScale : ℝ) :=
              div_pos (by exact_mod_cast hrMin_pos) hP
            have hcsq : ‖c‖ ^ 2 < ((rMinP : ℝ) / (primalScale : ℝ)) ^ 2 := by
              rw [complex_norm_sq_eq]
              have hre : c.re = (cxP : ℝ) / (primalScale : ℝ) := by simp [c]
              have him : c.im = (cyP : ℝ) / (primalScale : ℝ) := by simp [c]
              rw [hre, him, div_pow, div_pow, div_pow, ← add_div]
              refine div_lt_div_of_pos_right ?_ (pow_pos hP 2)
              have hR : (cxP : ℝ) * (cxP : ℝ) + (cyP : ℝ) * (cyP : ℝ) <
                  (rMinP : ℝ) * (rMinP : ℝ) := by exact_mod_cast hc_sq_lt
              linarith [sq (cxP : ℝ), sq (cyP : ℝ), sq (rMinP : ℝ)]
            nlinarith [norm_nonneg c]
          exact ⟨c, (rMinP : ℝ) / (primalScale : ℝ), hc_lt,
            fun u hu => (hall u hu).1, fun u hu => (hall u hu).2⟩

/-- End-to-end 3D primal-tree strip theorem combining certified `evalIntegralMinorantCached`
minorants, radial positivity on `ball 0 (r_num / r_den)`, and `checkPPrimalTree` to produce an
open schlicht disk of radius `rhoNum / rhoDen` inside `G '' ball 0 1`. -/
theorem schlicht_disk_of_tree_strip_cert
    {K sden : ℕ} {rc_fn : ℕ → ℕ} {bTable : List ℕ}
    (hsden : sigTailDenLo K = sden)
    (hb : buildCauchyTableAux K rc_fn (K + 1) = some bTable)
    {r_num r_den : ℕ}
    (hr_pos : 0 < (r_num : ℝ) / (r_den : ℝ))
    (hr_lt1 : (r_num : ℝ) / (r_den : ℝ) < 1)
    {rowsList : List (List RowSpec)} {valsList : List (ℤ × ℤ × ℤ)}
    (hlist : checkMinorantListCached K sden bTable r_num r_den rowsList valsList = true)
    {eLoNum eLoDen eHiNum eHiDen rootHiNum rootHiDen rhoNum rhoDen : ℤ}
    (heLoD : 0 < eLoDen) (heHiD : 0 < eHiDen) (hrootD : 0 < rootHiDen)
    (hrhoN : 0 < rhoNum) (hrhoD : 0 < rhoDen)
    {tree : PPrimalTree}
    (htree : checkPPrimalTree (valsList.map coarsenMinorantToP)
      eLoNum eLoDen eHiNum eHiDen rhoNum rhoDen tree
      (pBandRoot rootHiNum rootHiDen).1
      (pBandRoot rootHiNum rootHiDen).2.1
      (pBandRoot rootHiNum rootHiDen).2.2 = true)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1)) (hG0 : G 0 = 0)
    (hf : IsNormalizedBlochDeriv (deriv G))
    (ha3_bound : ‖taylorCoeff (deriv G) 3‖ ≤ (33 : ℝ) / 10)
    (hre_pos : ∀ z ∈ ball (0 : ℂ) ((r_num : ℝ) / (r_den : ℝ)), 0 < (deriv G z).re)
    {r₂ u₃ v₃ : ℝ}
    (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ ≤ 1)
    (hu₃0 : 0 ≤ u₃) (hv₃0 : 0 ≤ v₃)
    (hu₃_hi : u₃ ≤ (rootHiNum : ℝ) / (rootHiDen : ℝ))
    (hv₃_hi : v₃ ≤ (rootHiNum : ℝ) / (rootHiDen : ℝ))
    (hband_lo : ((eLoNum : ℝ) / (eLoDen : ℝ)) ^ 2 ≤ u₃ ^ 2 + v₃ ^ 2)
    (hband_hi : u₃ ^ 2 + v₃ ^ 2 ≤ ((eHiNum : ℝ) / (eHiDen : ℝ)) ^ 2)
    (ha2 : taylorCoeff (deriv G) 2 = -(r₂ : ℂ))
    (ha3 : taylorCoeff (deriv G) 3 = (u₃ : ℂ) + (v₃ : ℂ) * Complex.I) :
    ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧
      ∃ x, G '' S = ball x ((rhoNum : ℝ) / (rhoDen : ℝ)) ∧ InjOn G S := by
  have hP : (0 : ℝ) < (primalScale : ℝ) := primalScale_real_pos
  have hrootDR : (0 : ℝ) < (rootHiDen : ℝ) := by exact_mod_cast hrootD
  have hρ_pos : (0 : ℝ) < (rhoNum : ℝ) / (rhoDen : ℝ) :=
    div_pos (by exact_mod_cast hrhoN) (by exact_mod_cast hrhoD)
  have hb0 : (pBandRoot rootHiNum rootHiDen).1.Contains r₂ := by
    unfold pBandRoot PVal.Contains; dsimp only
    rw [Int.cast_zero, zero_div, div_self hP.ne']
    exact ⟨hr₂0, hr₂1⟩
  have hhiP_ge : (rootHiNum : ℝ) / (rootHiDen : ℝ) ≤
      (divCeil (fastMulInt rootHiNum primalScale) rootHiDen : ℝ) / (primalScale : ℝ) := by
    rw [fastMulInt_eq, div_le_div_iff₀ hrootDR hP]
    have hcl := le_divCeil_mul (rootHiNum * primalScale) hrootD
    exact_mod_cast hcl
  have hb1 : (pBandRoot rootHiNum rootHiDen).2.1.Contains u₃ := by
    unfold pBandRoot PVal.Contains; dsimp only
    rw [Int.cast_zero, zero_div]; exact ⟨hu₃0, hu₃_hi.trans hhiP_ge⟩
  have hb2 : (pBandRoot rootHiNum rootHiDen).2.2.Contains v₃ := by
    unfold pBandRoot PVal.Contains; dsimp only
    rw [Int.cast_zero, zero_div]; exact ⟨hv₃0, hv₃_hi.trans hhiP_ge⟩
  have hmin_valid := checkMinorantListCached_sound hsden hb hlist hG hG0 hf ha3_bound
  rcases checkPPrimalTree_sound hf hmin_valid heLoD heHiD hrhoD hband_lo hband_hi ha2 ha3
      tree _ _ _ htree hb0 hb1 hb2 with ⟨c, r_min, hc_lt, hrmin_le, hρ_le⟩
  rcases schlicht_disk_of_pos_re_deriv hG hG0 hf.map_zero hr_pos hr_lt1 hρ_pos hc_lt
      hre_pos hrmin_le hρ_le with ⟨S, hSo, hSr, hGS, hGi⟩
  exact ⟨S, hSo, hSr, c, hGS, hGi⟩

end TruthMines.Results.BlochAndLandauConstants
