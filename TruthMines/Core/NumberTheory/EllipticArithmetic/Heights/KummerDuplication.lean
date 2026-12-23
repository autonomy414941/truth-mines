module

public import Mathlib.NumberTheory.Height.EllipticCurve
public import Mathlib.Data.Fintype.Order

/-!
# Shared coordinate radius and Kummer doubling lift

The same height radius and actual Mathlib addition-subtraction polynomials
are used in the Tate series and in the discriminant-normalized local height.
-/

@[expose] public section

set_option autoImplicit false

open WeierstrassCurve MvPolynomial
open scoped Matrix

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.TateKummer

noncomputable section

variable {K : Type*} [Field K]

def radius {ι : Type*} (v : AbsoluteValue K ℝ) (x : ι → K) : ℝ :=
  ⨆ i, v (x i)

theorem radius_nonneg {ι : Type*} (v : AbsoluteValue K ℝ) (x : ι → K) :
    0 ≤ radius v x :=
  Real.iSup_nonneg_of_nonnegHomClass v x

theorem radius_pos {ι : Type*} [Finite ι] (v : AbsoluteValue K ℝ)
    {x : ι → K} (hx : x ≠ 0) : 0 < radius v x := by
  have h : ∃ i, x i ≠ 0 := by
    by_contra! ha
    exact hx (funext ha)
  obtain ⟨i, hi⟩ := h
  exact (v.pos_iff.mpr hi).trans_le (Finite.le_ciSup (v ∘ x) i)

theorem radius_le {ι : Type*} [Finite ι] [Nonempty ι]
    (v : AbsoluteValue K ℝ) (x : ι → K) {b : ℝ} (h : ∀ i, v (x i) ≤ b) :
    radius v x ≤ b :=
  ciSup_le h

theorem radius_eq_value {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : AbsoluteValue K ℝ) (x : ι → K) :
    ∃ i, radius v x = v (x i) := by
  classical
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j ↦ v (x j))
    Finset.univ_nonempty
  exact ⟨i, (radius_le v x (fun j ↦ hi j (Finset.mem_univ _))).antisymm
    (Finite.le_ciSup (v ∘ x) i)⟩

theorem radius_append_zero (v : AbsoluteValue K ℝ) (x : Fin 2 → K) :
    radius v ![x 0, x 1, 0] = radius v x := by
  have hr : 0 ≤ radius v x := radius_nonneg _ _
  have h (i : Fin 2) : v (x i) ≤ radius v x := Finite.le_ciSup (v ∘ x) i
  apply le_antisymm
  · apply radius_le
    intro i
    fin_cases i
    · simpa using h 0
    · simpa using h 1
    · simpa using hr
  · apply radius_le
    intro i
    fin_cases i
    · simpa [radius] using Finite.le_ciSup (v ∘ ![x 0, x 1, 0]) (0 : Fin 3)
    · simpa [radius] using Finite.le_ciSup (v ∘ ![x 0, x 1, 0]) (1 : Fin 3)

theorem radius_fin_two (v : AbsoluteValue K ℝ) (x : Fin 2 → K) :
    radius v x = max (v (x 0)) (v (x 1)) := by
  apply le_antisymm
  · apply radius_le
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Finite.le_ciSup (v ∘ x) (0 : Fin 2)) (Finite.le_ciSup (v ∘ x) (1 : Fin 2))

theorem radius_smul {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : AbsoluteValue K ℝ) (a : K) (x : ι → K) :
    radius v (a • x) = v a * radius v x := by
  apply le_antisymm
  · apply radius_le
    intro i
    rw [Pi.smul_apply, smul_eq_mul, v.map_mul]
    exact mul_le_mul_of_nonneg_left (Finite.le_ciSup (v ∘ x) i) (v.nonneg _)
  · obtain ⟨i, hi⟩ := radius_eq_value v x
    rw [hi, ← v.map_mul]
    exact Finite.le_ciSup (v ∘ (a • x)) i

theorem logRadius_smul (v : AbsoluteValue K ℝ) {a : K} (ha : a ≠ 0)
    {X : Fin 2 → K} (hX : X ≠ 0) :
    Real.log (radius v (a • X)) = Real.log (v a) + Real.log (radius v X) := by
  rw [radius_smul, Real.log_mul (v.ne_zero_iff.mpr ha) (radius_pos v hX).ne']

/-- The genuine Mathlib addition–subtraction map evaluated on homogeneous coordinates. -/
def addSubEval (W : WeierstrassCurve K) (x : Fin 3 → K) : Fin 3 → K :=
  fun i ↦ (W.addSubMap i).eval x

/-- The actual Mathlib addition-subtraction map on the diagonal of Sym²,
viewed as the homogeneous quartic lift of Kummer doubling. -/
def duplicationLift {R : Type*} [CommRing R] (W : WeierstrassCurve R) (X : Fin 2 → R) : Fin 2 → R :=
  fun i ↦ (W.addSubMap i.castSucc).eval ![X 0 ^ 2, 2 * X 0 * X 1, X 1 ^ 2]

theorem duplicationLift_eq {R : Type*} [CommRing R] (W : WeierstrassCurve R) (X : Fin 2 → R) :
    duplicationLift W X =
      ![X 0 ^ 4 - W.b₄ * X 0 ^ 2 * X 1 ^ 2 - 2 * W.b₆ * X 0 * X 1 ^ 3 -
          W.b₈ * X 1 ^ 4,
        4 * X 0 ^ 3 * X 1 + W.b₂ * X 0 ^ 2 * X 1 ^ 2 + 2 * W.b₄ * X 0 * X 1 ^ 3 +
          W.b₆ * X 1 ^ 4] := by
  ext i : 1
  fin_cases i <;> simp [duplicationLift, WeierstrassCurve.addSubMap] <;> ring

/-- The same homogeneous lift may be reduced over an integral coefficient
ring or its quotients. -/
theorem map_duplicationLift {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (W : WeierstrassCurve R) (X : Fin 2 → R) :
    duplicationLift (W.map f) (f ∘ X) = f ∘ duplicationLift W X := by
  rw [duplicationLift_eq, duplicationLift_eq]
  funext i
  fin_cases i <;>
    simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta,
      Matrix.cons_val_one, Matrix.cons_val_zero, Function.comp_apply, map_add, map_sub,
      map_mul, map_pow, map_ofNat, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
      WeierstrassCurve.map_b₆, WeierstrassCurve.map_b₈]

theorem duplicationLift_smul {R : Type*} [CommRing R] (W : WeierstrassCurve R) (a : R) (X : Fin 2 → R) :
    duplicationLift W (a • X) = a ^ 4 • duplicationLift W X := by
  rw [duplicationLift_eq, duplicationLift_eq]
  ext i : 1
  fin_cases i <;> simp <;> ring

theorem duplicationLift_eq_smul_xRep {W : WeierstrassCurve K} [DecidableEq K]
    (P : W.toAffine.Point) :
    ∃ a : K, a ≠ 0 ∧ duplicationLift W P.xRep = a • ((2 : ℕ) • P).xRep := by
  obtain ⟨a, ha, hp⟩ := P.sym2x_add_sub_eq_addSubMap_sym2x P
  rw [sub_self, ← two_nsmul] at hp
  have hdiag : P.sym2x P = ![P.xRep 0 ^ 2, 2 * P.xRep 0 * P.xRep 1, P.xRep 1 ^ 2] := by
    rw [Affine.Point.sym2x_eq]
    ext i : 1
    fin_cases i <;> simp <;> ring
  rw [hdiag] at hp
  refine ⟨a, ha, ?_⟩
  ext i : 1
  have hh := congrFun hp i.castSucc
  fin_cases i <;> simpa [duplicationLift, Affine.Point.sym2x_eq] using hh.symm

/-- Doubling any nonzero scalar representative of an elliptic point gives
a nonzero scalar representative of the doubled point. -/
theorem duplicationLift_eq_smul_of_rep (W : WeierstrassCurve K) [DecidableEq K]
    {P : W.toAffine.Point} {R : Fin 2 → K}
    (hRep : ∃ a : K, a ≠ 0 ∧ R = a • P.xRep) :
    ∃ b : K, b ≠ 0 ∧ duplicationLift W R = b • ((2 : ℕ) • P).xRep := by
  obtain ⟨a, ha, rfl⟩ := hRep
  obtain ⟨b, hb, hEq⟩ := duplicationLift_eq_smul_xRep P
  exact ⟨a ^ 4 * b, mul_ne_zero (pow_ne_zero _ ha) hb,
    by rw [duplicationLift_smul, hEq, smul_smul]⟩

/-- A finite point's standard homogeneous x-representative has second
coordinate one, unlike the representative of the identity. -/
theorem xRep_snd_of_ne_zero {W : WeierstrassCurve K} {P : W.toAffine.Point} (hP : P ≠ 0) :
    P.xRep 1 = 1 := by
  cases P with
  | zero => exact (hP rfl).elim
  | some => rfl

/-- The quartic doubling lift is nonzero on every native point representative,
including the identity and the two-torsion points. -/
theorem duplicationLift_xRep_ne_zero {W : WeierstrassCurve K} (P : W.toAffine.Point) :
    duplicationLift W P.xRep ≠ 0 := by
  classical
  obtain ⟨a, ha, he⟩ := duplicationLift_eq_smul_xRep P
  rw [he]
  exact smul_ne_zero ha ((2 : ℕ) • P).xRep_ne_zero

theorem addSubMap_sym2x_self (W : WeierstrassCurve K) (P : W.toAffine.Point) :
    (fun i ↦ (W.addSubMap i).eval (P.sym2x P)) =
      ![duplicationLift W P.xRep 0, duplicationLift W P.xRep 1, 0] := by
  rw [WeierstrassCurve.Affine.Point.sym2x_eq]
  ext i : 1
  fin_cases i <;> simp [duplicationLift, WeierstrassCurve.addSubMap] <;> ring

end

end TruthMines.Core.NumberTheory.EllipticArithmetic.TateKummer
