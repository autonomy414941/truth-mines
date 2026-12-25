module

public import TruthMines.Results.TotallyRealFiniteFold.WeakDescent
public import TruthMines.Results.TotallyRealFiniteFold.Representative

/-!
# Integral equations for the translation test

Use weighted coordinates `(a,b,t)`, where `x = a/b` and `y = t/b²` on
the affine part of the curve. A chord equation suffices at heights above
all of the test directions. This strict inequality excludes both a tangent
and a vertical chord, without a polynomial test for a nonzero denominator.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold

open TruthMines.Core.NumberTheory.SingleFold Descent NumberField
open WeierstrassCurve.Affine.Point hiding map_zero

abbrev EC (K : Type*) [Field K] := (curve K).Point

variable {K : Type*} [Field K] [NumberField K]

def Cubic (a b t : 𝓞 K) : Prop := t ^ 2 = a ^ 3 * b - 25 * a * b ^ 3

def Tracks (a b t : 𝓞 K) (P : EC K) : Prop :=
  Fits a b P.xRep ∧ match P with
  | .zero => t = 0
  | .some _ y _ => (t : K) = (b : K) ^ 2 * y

omit [NumberField K] in
lemma fits_affine {a b : 𝓞 K} {x : K} (h : pair a b ≠ 0) :
    Fits a b ![x, 1] ↔ (a : K) = (b : K) * x := by
  constructor
  · rintro ⟨c, _, he⟩
    have hc : (b : K) = c := by simpa using congrFun he 1
    rw [hc]
    exact congrFun he 0
  · intro he
    have hn : (b : K) ≠ 0 := by
      intro hz
      apply h
      ext i
      fin_cases i <;> simp [he, hz]
    refine ⟨(b : K), hn, ?_⟩
    ext i
    fin_cases i <;> simp [he]

omit [NumberField K] in
lemma cubic_iff (a b t : 𝓞 K) :
    Cubic a b t ↔ (t : K) ^ 2 = (a : K) ^ 3 * b - 25 * a * (b : K) ^ 3 := by
  have hi : Function.Injective (algebraMap (𝓞 K) K) := Subtype.val_injective
  rw [Cubic, ← hi.eq_iff]
  simp only [map_pow, map_sub, map_mul, map_ofNat]

/-- Every equation solution with a nonzero pair gives an actual point. -/
theorem of_cubic {a b t : 𝓞 K} (h : pair a b ≠ 0) (he : Cubic a b t) :
    ∃ P : EC K, Tracks a b t P := by
  by_cases hb : b = 0
  · subst b
    have ha : a ≠ 0 := (nonzero_of_pair_ne h).resolve_right (by simp)
    refine ⟨0, ⟨(a : K), mt RingOfIntegers.coe_eq_zero_iff.mp ha, ?_⟩, ?_⟩
    · ext i
      fin_cases i <;> simp [xRep_zero]
    · change t = 0
      simpa [Cubic] using he
  have hn := mt RingOfIntegers.coe_eq_zero_iff.mp hb
  let x := (a : K) / b
  let y := (t : K) / (b : K) ^ 2
  have hh : y ^ 2 = x ^ 3 - 25 * x := by
    unfold x y
    rw [div_pow, (cubic_iff ..).mp he]
    field_simp
  have hp : (curve K).Nonsingular x y := (curve K).equation_iff_nonsingular.mp (by
    simpa [WeierstrassCurve.Affine.equation_iff, curve, sub_eq_add_neg] using hh)
  refine ⟨.some x y hp, ?_, ?_⟩
  · rw [xRep_some, fits_affine h]
    exact (mul_div_cancel₀ _ hn).symm
  · exact (mul_div_cancel₀ _ (pow_ne_zero 2 hn)).symm

/-- No denominator beyond the square of the chosen one is required for y. -/
theorem lift_pair {a b : 𝓞 K} {P : EC K} (hf : Fits a b P.xRep) :
    ∃ t : 𝓞 K, Cubic a b t ∧ Tracks a b t P := by
  have hn := hf.ne P.xRep_ne_zero
  cases P with
  | zero =>
    have hb : b = 0 := by
      obtain ⟨c, _, h⟩ := hf
      apply RingOfIntegers.coe_eq_zero_iff.mp
      simpa [xRep] using congrFun h 1
    exact ⟨0, by simp [Cubic, hb], hf, rfl⟩
  | some x y h =>
    have ha : (a : K) = (b : K) * x := (fits_affine hn).mp hf
    let r : 𝓞 K := a ^ 3 * b - 25 * a * b ^ 3
    have he : ((b : K) ^ 2 * y) ^ 2 = (r : K) := by
      unfold r
      simp only [map_pow, map_sub, map_mul, map_ofNat]
      change ((b : K) ^ 2 * y) ^ 2 = (a : K) ^ 3 * b - 25 * a * (b : K) ^ 3
      rw [mul_pow, equation h, ha]
      ring
    let t : 𝓞 K := ⟨(b : K) ^ 2 * y, IsIntegral.of_pow (by decide : 0 < 2)
      (by rw [he]; exact r.property)⟩
    refine ⟨t, ?_, hf, rfl⟩
    apply RingOfIntegers.ext
    change algebraMap (𝓞 K) K (t ^ 2) = (r : K)
    rw [map_pow]
    exact he

/-- Polynomial relation over K, with Q a constant. The direction at
infinity imposes no condition since translation by it is the identity. -/
def Chord (Q : EC K) (a b t r s : 𝓞 K) : Prop :=
  match Q with
  | .zero => True
  | .some z w _ =>
    (r : K) * ((b : K) ^ 2 * ((a : K) - z * b) ^ 2) =
      (s : K) * (((t : K) - w * (b : K) ^ 2) ^ 2 -
        b * ((a : K) + z * b) * ((a : K) - z * b) ^ 2)

lemma height_zero : (0 : EC K).naiveHeight = 0 := by
  rw [naiveHeight_eq_logHeight, xRep_zero, Height.logHeight_swap,
    ← Height.logHeight₁_eq_logHeight]
  simp

omit [NumberField K] in
private lemma chord_algebra (b r s x y z w : K) (hb : b ≠ 0) (h : x ≠ z) :
    r * (b ^ 2 * (b * x - z * b) ^ 2) =
      s * ((b ^ 2 * y - w * b ^ 2) ^ 2 - b * (b * x + z * b) * (b * x - z * b) ^ 2) ↔
    r = s * (((y - w) ^ 2 - (x + z) * (x - z) ^ 2) / (x - z) ^ 2) := by
  rw [← mul_div_assoc, eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr h))]
  conv_rhs => rw [← mul_right_inj' (pow_ne_zero 4 hb)]
  ring_nf

/-- Above the exceptional heights the chord relation tests exactly the
projective coordinate of the translate. -/
theorem chord_iff [DecidableEq K] {P Q : EC K} {a b t r s : 𝓞 K}
    (hp : Tracks a b t P) (hq : Q ≠ 0) (hh : Q.naiveHeight < P.naiveHeight)
    (hn : pair r s ≠ 0) : Chord Q a b t r s ↔ Fits r s (P + Q).xRep := by
  cases Q with
  | zero => exact (hq rfl).elim
  | some z w hz =>
    cases P with
    | zero =>
      rw [show (WeierstrassCurve.Affine.Point.zero : EC K) = 0 from rfl, height_zero, naiveHeight_eq_logHeight] at hh
      exact ((Height.logHeight_nonneg _).not_gt hh).elim
    | some x y hx =>
      have h : x ≠ z := by
        intro he
        simp only [naiveHeight_eq_logHeight, xRep_some, he, lt_self_iff_false] at hh
      have ha := hp.1.ne (xRep_ne_zero _)
      have he : (a : K) = (b : K) * x := (fits_affine ha).mp hp.1
      have hb : (b : K) ≠ 0 := by
        intro h0
        apply ha
        ext i
        fin_cases i <;> simp [he, h0]
      have ht : (t : K) = (b : K) ^ 2 * y := hp.2
      rw [xRep_add_of_X_ne hx hz h, fits_affine hn]
      simp only [Chord, he, ht, zero_mul, add_zero, zero_add]
      exact chord_algebra _ _ _ _ _ _ _ hb h

end TruthMines.Results.TotallyRealFiniteFold
