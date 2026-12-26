module

public import TruthMines.Results.BinaryCubicCampana.Model
public import TruthMines.Core.NumberTheory.PowerFree.BelyiDivisors

/-!
# Homogeneous Belyi pullback and large-residual `abc` tail bound

For any separable binary cubic form `F`, homogenizing a univariate marked Belyi cover
`f : PowerFree.Pullback F'.toPoly` (after an `SL₂(ℤ)` frame change ensuring `0 < F'.c3`)
projects every non-exceptional point `p = (x, y) ∈ positiveSquareful F' B` with residual base
`d = resRoot |F'(x, y)| ≥ D` to a primitive signed `abc` triple `belyiTriple f p` of height
`peak (belyiTriple f p) ≍ max(|x|, |y|)^m` (`m = deg f.P ≥ 2`) and radical product
`productRad (belyiTriple f p) ≪_F max(|x|, |y|)^(m - 1) * rad(|F'(x, y)|)`.

Combining `radical_saving_resRoot` (`d³ * rad(n)⁶ ≤ n³`) with `AbcCounting.signed_count` bounds
the combined cardinality of all strata with `d ≥ D` by `O_{F, ε}(B^(1/2 + ε) / √D)` uniformly for
all `B ≥ 1` and `D ≥ 1`.
-/

@[expose] public section

open Finset Polynomial Real
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.AbcCounting
open scoped Classical

noncomputable section

namespace BinaryCubicCampana

/-! ## Univariate cubic specialization and explicit Bézout separability -/

namespace BinaryCubic

/-- Univariate polynomial `F(X, 1) = c₃ X³ + c₂ X² + c₁ X + c₀ ∈ ℤ[X]`. -/
def toPoly (F : BinaryCubic) : ℤ[X] :=
  C F.c3 * X ^ 3 + C F.c2 * X ^ 2 + C F.c1 * X + C F.c0

private lemma coeff_toPoly_eq (F : BinaryCubic) (n : ℕ) :
    F.toPoly.coeff n =
      if n = 3 then F.c3 else if n = 2 then F.c2 else if n = 1 then F.c1
      else if n = 0 then F.c0 else 0 := by
  unfold toPoly
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  split_ifs <;> omega

lemma coeff_toPoly_zero (F : BinaryCubic) : F.toPoly.coeff 0 = F.c0 := by
  simp [coeff_toPoly_eq]

lemma coeff_toPoly_one (F : BinaryCubic) : F.toPoly.coeff 1 = F.c1 := by
  simp [coeff_toPoly_eq]

lemma coeff_toPoly_two (F : BinaryCubic) : F.toPoly.coeff 2 = F.c2 := by
  simp [coeff_toPoly_eq]

lemma coeff_toPoly_three (F : BinaryCubic) : F.toPoly.coeff 3 = F.c3 := by
  simp [coeff_toPoly_eq]

lemma natDegree_toPoly_le (F : BinaryCubic) : F.toPoly.natDegree ≤ 3 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
    rw [coeff_toPoly_eq]; split_ifs <;> omega

lemma natDegree_toPoly {F : BinaryCubic} (hc : F.c3 ≠ 0) : F.toPoly.natDegree = 3 :=
  le_antisymm F.natDegree_toPoly_le
    (le_natDegree_of_ne_zero (by rw [F.coeff_toPoly_three]; exact hc))

private lemma bezout_toPoly_derivative (F : BinaryCubic) :
    ∃ U V : ℤ[X], U * F.toPoly + V * F.toPoly.derivative = C F.discr := by
  let u1 : ℤ := 6 * F.c3 * (3 * F.c1 * F.c3 - F.c2 ^ 2)
  let u0 : ℤ := -(27 * F.c0 * F.c3 ^ 2 - 15 * F.c1 * F.c2 * F.c3 + 4 * F.c2 ^ 3)
  let v2 : ℤ := -2 * F.c3 * (3 * F.c1 * F.c3 - F.c2 ^ 2)
  let v1 : ℤ := 9 * F.c0 * F.c3 ^ 2 - 7 * F.c1 * F.c2 * F.c3 + 2 * F.c2 ^ 3
  let v0 : ℤ := 3 * F.c0 * F.c2 * F.c3 - 4 * F.c1 ^ 2 * F.c3 + F.c1 * F.c2 ^ 2
  refine ⟨C u1 * X + C u0, C v2 * X ^ 2 + C v1 * X + C v0, ?_⟩
  have hderiv : F.toPoly.derivative = C (3 * F.c3) * X ^ 2 + C (2 * F.c2) * X + C F.c1 := by
    unfold toPoly
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, derivative_X,
      map_mul, map_natCast, map_ofNat]
    ring
  rw [hderiv]
  simp only [toPoly, discr, u1, u0, v2, v1, v0,
    map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
  ring

lemma simple_toPoly {F : BinaryCubic} (hF : F.Separable) :
    PowerFree.Simple F.toPoly := by
  change (F.toPoly.map (algebraMap ℤ ℚ)).Separable
  unfold Polynomial.Separable
  rw [Polynomial.derivative_map]
  obtain ⟨U, V, hUV⟩ := F.bezout_toPoly_derivative
  have hb := congrArg (Polynomial.map (algebraMap ℤ ℚ)) hUV
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
    eq_intCast] at hb
  have hd : (F.discr : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hF
  refine ⟨C (F.discr : ℚ)⁻¹ * U.map (algebraMap ℤ ℚ),
    C (F.discr : ℚ)⁻¹ * V.map (algebraMap ℤ ℚ), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, hb, ← C_mul, inv_mul_cancel₀ hd, C_1]

end BinaryCubic

/-! ## Degree-indexed homogenization of univariate integer polynomials -/

/-- Degree-`d` homogenization `∑_{i=0}^d P_i x^i y^(d-i)` of `P ∈ ℤ[X]`. -/
def homPoly (d : ℕ) (P : ℤ[X]) (p : ℤ × ℤ) : ℤ :=
  ∑ i ∈ range (d + 1), P.coeff i * p.1 ^ i * p.2 ^ (d - i)

private lemma homPoly_at_y_zero (d : ℕ) (P : ℤ[X]) (x : ℤ) :
    homPoly d P (x, 0) = P.coeff d * x ^ d := by
  unfold homPoly
  rw [sum_range_succ]
  have hz : ∑ i ∈ range d, P.coeff i * x ^ i * (0 : ℤ) ^ (d - i) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hpos : 0 < d - i := Nat.sub_pos_of_lt (mem_range.mp hi)
    simp [zero_pow hpos.ne']
  rw [hz, zero_add, Nat.sub_self, pow_zero, mul_one]

private lemma homPoly_cast_rat {d : ℕ} {P : ℤ[X]} (hd : P.natDegree ≤ d)
    {p : ℤ × ℤ} (hy : p.2 ≠ 0) :
    (homPoly d P p : ℚ) =
      (p.2 : ℚ) ^ d * (P.map (algebraMap ℤ ℚ)).eval ((p.1 : ℚ) / (p.2 : ℚ)) := by
  have hyq : (p.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_map_le.trans hd)), mul_sum]
  unfold homPoly
  push_cast
  refine sum_congr rfl fun i hi => ?_
  have hle : i ≤ d := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [coeff_map, eq_intCast, div_pow]
  have hpow : (p.2 : ℚ) ^ d = (p.2 : ℚ) ^ i * (p.2 : ℚ) ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hpow]
  field_simp [hyq]

private lemma homPoly_mul {d1 d2 : ℕ} {P Q : ℤ[X]}
    (hP : P.natDegree ≤ d1) (hQ : Q.natDegree ≤ d2) (p : ℤ × ℤ) :
    homPoly (d1 + d2) (P * Q) p = homPoly d1 P p * homPoly d2 Q p := by
  by_cases hy : p.2 = 0
  · rcases p with ⟨x, y⟩
    dsimp at hy
    subst hy
    rw [homPoly_at_y_zero, homPoly_at_y_zero, homPoly_at_y_zero,
      coeff_mul_add_eq_of_natDegree_le hP hQ, pow_add]
    ring
  · apply Int.cast_injective (α := ℚ)
    have hPQ : (P * Q).natDegree ≤ d1 + d2 :=
      natDegree_mul_le.trans (Nat.add_le_add hP hQ)
    rw [Int.cast_mul, homPoly_cast_rat hPQ hy, homPoly_cast_rat hP hy, homPoly_cast_rat hQ hy,
      Polynomial.map_mul, eval_mul, pow_add]
    ring

private lemma homPoly_pow {d : ℕ} {T : ℤ[X]} (hT : T.natDegree ≤ d) (w : ℕ) (p : ℤ × ℤ) :
    homPoly (w * d) (T ^ w) p = (homPoly d T p) ^ w := by
  induction w with
  | zero =>
    simp [homPoly]
  | succ w ih =>
    have hTw : (T ^ w).natDegree ≤ w * d :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left w hT)
    rw [Nat.succ_mul, add_comm (w * d) d, pow_succ', homPoly_mul hT hTw, ih, pow_succ']

private lemma homPoly_sub_C (P : ℤ[X]) (D : ℤ) (m : ℕ) (p : ℤ × ℤ) :
    homPoly m (P - C D) p = homPoly m P p - D * p.2 ^ m := by
  unfold homPoly
  rw [sum_range_succ', sum_range_succ']
  simp only [coeff_sub, coeff_C_succ, sub_zero, coeff_C_zero, Nat.sub_zero, pow_zero, mul_one]
  ring

private lemma homPoly_toPoly (F : BinaryCubic) (p : ℤ × ℤ) :
    homPoly 3 F.toPoly p = F.eval p := by
  unfold homPoly BinaryCubic.eval
  simp only [sum_range_succ, sum_range_zero, zero_add,
    F.coeff_toPoly_zero, F.coeff_toPoly_one, F.coeff_toPoly_two, F.coeff_toPoly_three]
  ring

private lemma homPoly_natAbs_le (d : ℕ) (P : ℤ[X]) (p : ℤ × ℤ) :
    (homPoly d P p).natAbs ≤
      (∑ i ∈ range (d + 1), (P.coeff i).natAbs) * (height p) ^ d := by
  unfold homPoly
  have hsum_abs : ∀ s : Finset ℕ, ∀ g : ℕ → ℤ,
      (∑ i ∈ s, g i).natAbs ≤ ∑ i ∈ s, (g i).natAbs := fun s g => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [sum_cons, sum_cons]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
  refine (hsum_abs _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hle : i ≤ d := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  calc
    p.1.natAbs ^ i * p.2.natAbs ^ (d - i)
      ≤ (height p) ^ i * (height p) ^ (d - i) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) i)
          (Nat.pow_le_pow_left (le_max_right _ _) (d - i))
    _ = (height p) ^ d := by rw [← pow_add, Nat.add_sub_of_le hle]
/-! ## Homogeneous Belyi triple bounds for `0 < F.c3` -/

section PositiveC3

variable {F : BinaryCubic}

private def belyiRaw (f : PowerFree.Pullback F.toPoly) (p : ℤ × ℤ) : Signed :=
  let m := f.P.natDegree
  (homPoly m f.P p, f.D * p.2 ^ m - homPoly m f.P p, -f.D * p.2 ^ m)

private def belyiTriple (f : PowerFree.Pullback F.toPoly) (p : ℤ × ℤ) : Signed :=
  reduce (common (belyiRaw f p)) (belyiRaw f p)

private lemma belyi_deg_ge_two (hc : 0 < F.c3) (f : PowerFree.Pullback F.toPoly) :
    2 ≤ f.P.natDegree := by
  obtain ⟨G, hG⟩ := f.marked
  have hTne : f.T ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [f.degree]; omega)
  have hGne : G ≠ 0 := right_ne_zero_of_mul (hG ▸ hTne)
  have hFne : F.toPoly ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rw [F.natDegree_toPoly hc.ne']; decide)
  have hdeg := f.degree
  rw [hG, natDegree_mul hFne hGne, F.natDegree_toPoly hc.ne'] at hdeg
  omega

private lemma belyi_hom_support (f : PowerFree.Pullback F.toPoly) (p : ℤ × ℤ) :
    let m := f.P.natDegree
    homPoly m f.P p * (homPoly m f.P p - f.D * p.2 ^ m) ∣
      f.B * (homPoly (m + 1) f.T p) ^ f.w := by
  intro m
  obtain ⟨Q, hQ⟩ := f.support
  have hTne : f.T ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [f.degree]; omega)
  have hTw_ne : f.T ^ f.w ≠ 0 := pow_ne_zero _ hTne
  have hLHS_ne : C f.B * f.T ^ f.w ≠ 0 := by
    intro h0
    have hlead := congrArg leadingCoeff h0
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_zero] at hlead
    exact mul_ne_zero f.b_ne (leadingCoeff_ne_zero.mpr hTw_ne) hlead
  have hQne : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hLHS_ne)
  have hPD_deg : (f.P - C f.D).natDegree = m :=
    natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C]; exact f.positive)
  have hPD_ne : f.P - C f.D ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rw [hPD_deg]; exact f.positive)
  have hP_ne : f.P ≠ 0 := ne_zero_of_natDegree_gt f.positive
  have hdeg_eq : f.w * (m + 1) = (m + m) + Q.natDegree := by
    have h1 : (C f.B * f.T ^ f.w).natDegree = f.w * (m + 1) := by
      rw [natDegree_C_mul f.b_ne, natDegree_pow, f.degree]
    have h2 : (f.P * (f.P - C f.D) * Q).natDegree = (m + m) + Q.natDegree := by
      rw [natDegree_mul (mul_ne_zero hP_ne hPD_ne) hQne, natDegree_mul hP_ne hPD_ne, hPD_deg]
    rw [← h1, hQ, h2]
  refine ⟨homPoly Q.natDegree Q p, ?_⟩
  have hhom := congrArg (fun H => homPoly (f.w * (m + 1)) H p) hQ
  have hL : homPoly (f.w * (m + 1)) (C f.B * f.T ^ f.w) p =
      f.B * (homPoly (m + 1) f.T p) ^ f.w := by
    have hCB : (C f.B : ℤ[X]).natDegree ≤ 0 := (natDegree_C f.B).le
    have hTw : (f.T ^ f.w).natDegree ≤ f.w * (m + 1) := by
      rw [natDegree_pow, f.degree]
    have h0 := homPoly_mul hCB hTw p
    rw [zero_add, homPoly_pow f.degree.le f.w p] at h0
    have hc0 : homPoly 0 (C f.B) p = f.B := by simp [homPoly]
    rwa [hc0] at h0
  rw [hL] at hhom
  have hPPD_le : (f.P * (f.P - C f.D)).natDegree ≤ m + m := by
    rw [natDegree_mul hP_ne hPD_ne, hPD_deg]
  rw [hhom, hdeg_eq, homPoly_mul hPPD_le le_rfl,
    homPoly_mul le_rfl hPD_deg.le, homPoly_sub_C]

private lemma belyi_solution (f : PowerFree.Pullback F.toPoly) {p : ℤ × ℤ}
    (hy : p.2 ≠ 0) (hT : homPoly (f.P.natDegree + 1) f.T p ≠ 0) :
    Solution (belyiRaw f p) := by
  have hrhs : f.B * (homPoly (f.P.natDegree + 1) f.T p) ^ f.w ≠ 0 :=
    mul_ne_zero f.b_ne (pow_ne_zero _ hT)
  have hne := ne_zero_of_dvd_ne_zero hrhs (belyi_hom_support f p)
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hne
  refine ⟨by simp [belyiRaw], h1, ?_, ?_⟩
  · intro h0
    apply h2
    dsimp [belyiRaw] at h0 ⊢
    omega
  · dsimp [belyiRaw]
    exact mul_ne_zero (neg_ne_zero.mpr f.d_ne) (pow_ne_zero _ hy)

private lemma pow_sub_mod_eq (a b : ℤ) :
    ∀ k : ℕ, ∃ K : ℤ, a ^ k = b * K + (a - b) ^ k
  | 0 => ⟨0, by ring⟩
  | k + 1 => by
    obtain ⟨K, hK⟩ := pow_sub_mod_eq a b k
    refine ⟨a * K + (a - b) ^ k, ?_⟩
    rw [pow_succ', hK]
    ring

private lemma belyi_common_le (f : PowerFree.Pullback F.toPoly) {p : ℤ × ℤ}
    (hcop : IsCoprime p.1 p.2) :
    common (belyiRaw f p) ≤ f.D.natAbs * (f.P.coeff f.P.natDegree).natAbs ^ f.P.natDegree := by
  let m := f.P.natDegree
  have hm : 0 < m := f.positive
  have hpm_ne : f.P.coeff m ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hm)
  have htarget_pos : 0 < f.D.natAbs * (f.P.coeff m).natAbs ^ m :=
    Nat.mul_pos (Int.natAbs_pos.mpr f.d_ne) (pow_pos (Int.natAbs_pos.mpr hpm_ne) _)
  apply Nat.le_of_dvd htarget_pos
  let g := common (belyiRaw f p)
  have hd_P : (g : ℤ) ∣ homPoly m f.P p := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hd_sub : (g : ℤ) ∣ f.D * p.2 ^ m - homPoly m f.P p :=
    Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hd_Dy : (g : ℤ) ∣ f.D * p.2 ^ m := by
    simpa using dvd_add hd_sub hd_P
  have hdecomp : ∃ H : ℤ, homPoly m f.P p = f.P.coeff m * p.1 ^ m + p.2 * H := by
    unfold homPoly
    rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    refine ⟨∑ i ∈ range m, f.P.coeff i * p.1 ^ i * p.2 ^ (m - 1 - i), ?_⟩
    rw [add_comm, mul_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hpos : 0 < m - i := Nat.sub_pos_of_lt (mem_range.mp hi)
    have hsub : m - i = (m - 1 - i) + 1 := by omega
    rw [hsub, pow_succ']
    ring
  obtain ⟨H, hH⟩ := hdecomp
  obtain ⟨K, hK⟩ := pow_sub_mod_eq (f.P.coeff m * p.1 ^ m) (homPoly m f.P p) m
  have hdiff : f.P.coeff m * p.1 ^ m - homPoly m f.P p = p.2 * (-H) := by linarith
  have hDx : (g : ℤ) ∣ f.D * (f.P.coeff m) ^ m * p.1 ^ (m * m) := by
    have heq : f.D * (f.P.coeff m) ^ m * p.1 ^ (m * m) =
        homPoly m f.P p * (f.D * K) + (f.D * p.2 ^ m) * (-H) ^ m := by
      have hpow : (f.P.coeff m) ^ m * p.1 ^ (m * m) = (f.P.coeff m * p.1 ^ m) ^ m := by
        rw [mul_pow, pow_mul]
      calc
        f.D * (f.P.coeff m) ^ m * p.1 ^ (m * m)
          = f.D * (f.P.coeff m * p.1 ^ m) ^ m := by rw [mul_assoc, hpow]
        _ = f.D * (homPoly m f.P p * K + (p.2 * (-H)) ^ m) := by rw [hK, hdiff]
        _ = homPoly m f.P p * (f.D * K) + (f.D * p.2 ^ m) * (-H) ^ m := by rw [mul_pow]; ring
    rw [heq]
    exact dvd_add (hd_P.mul_right _) (hd_Dy.mul_right _)
  obtain ⟨U, V, hUV⟩ := hcop.pow (m := m * m) (n := m)
  have htarget_z : (g : ℤ) ∣ f.D * (f.P.coeff m) ^ m := by
    have heq : f.D * (f.P.coeff m) ^ m =
        U * (f.D * (f.P.coeff m) ^ m * p.1 ^ (m * m)) +
          (V * (f.P.coeff m) ^ m) * (f.D * p.2 ^ m) := by
      calc
        f.D * (f.P.coeff m) ^ m
          = (f.D * (f.P.coeff m) ^ m) * (U * p.1 ^ (m * m) + V * p.2 ^ m) := by
              rw [hUV, mul_one]
        _ = _ := by ring
    rw [heq]
    exact dvd_add (hDx.mul_left U) (hd_Dy.mul_left _)
  simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natCast_dvd.mp htarget_z

private lemma belyi_raw_peak_bounds (f : PowerFree.Pullback F.toPoly) :
    let m := f.P.natDegree
    ∃ C_low C_hi : ℕ, 1 ≤ C_low ∧ 1 ≤ C_hi ∧
      ∀ p : ℤ × ℤ,
        (height p) ^ m ≤ C_low * peak (belyiRaw f p) ∧
          peak (belyiRaw f p) ≤ C_hi * (height p) ^ m := by
  intro m
  have hm : 0 < m := f.positive
  have hpm_ne : f.P.coeff m ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hm)
  have hpm_pos : 1 ≤ (f.P.coeff m).natAbs := Int.natAbs_pos.mpr hpm_ne
  have hD_pos : 1 ≤ f.D.natAbs := Int.natAbs_pos.mpr f.d_ne
  let S_low : ℕ := ∑ i ∈ range m, (f.P.coeff i).natAbs
  let M0 : ℕ := 1 + 2 * S_low
  have hM0_pos : 1 ≤ M0 := by dsimp [M0]; omega
  let C_P : ℕ := ∑ i ∈ range (m + 1), (f.P.coeff i).natAbs
  refine ⟨2 * M0 ^ m, C_P + 2 * f.D.natAbs,
    Nat.mul_pos (by decide) (pow_pos hM0_pos m), by omega, fun p => ⟨?_, ?_⟩⟩
  · -- Lower bound on `peak (belyiRaw f p)`
    have hpk1 : (homPoly m f.P p).natAbs ≤ peak (belyiRaw f p) := le_max_left _ _
    have hpk3 : f.D.natAbs * p.2.natAbs ^ m ≤ peak (belyiRaw f p) := by
      have h3 : (-f.D * p.2 ^ m).natAbs ≤ peak (belyiRaw f p) :=
        (le_max_right _ _).trans (le_max_right _ _)
      simpa [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_pow] using h3
    rcases le_or_gt p.1.natAbs (M0 * p.2.natAbs) with hle | hgt
    · have hh_le : height p ≤ M0 * p.2.natAbs :=
        max_le hle (le_mul_of_one_le_left (Nat.zero_le _) hM0_pos)
      calc
        (height p) ^ m ≤ (M0 * p.2.natAbs) ^ m := Nat.pow_le_pow_left hh_le m
        _ = M0 ^ m * (1 * p.2.natAbs ^ m) := by rw [mul_pow, one_mul]
        _ ≤ M0 ^ m * (f.D.natAbs * p.2.natAbs ^ m) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hD_pos)
        _ ≤ M0 ^ m * peak (belyiRaw f p) := Nat.mul_le_mul_left _ hpk3
        _ ≤ (2 * M0 ^ m) * peak (belyiRaw f p) :=
            Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))
    · have hy_le_x : p.2.natAbs ≤ p.1.natAbs :=
        (le_mul_of_one_le_left (Nat.zero_le _) hM0_pos).trans hgt.le
      have hh_eq : height p = p.1.natAbs := max_eq_left hy_le_x
      rw [hh_eq]
      let tailSum : ℤ := ∑ i ∈ range m, f.P.coeff i * p.1 ^ i * p.2 ^ (m - i)
      have hsplit : f.P.coeff m * p.1 ^ m = homPoly m f.P p - tailSum := by
        unfold homPoly tailSum
        rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one]
        ring
      have hsum_abs : ∀ s : Finset ℕ, ∀ g : ℕ → ℤ,
          (∑ i ∈ s, g i).natAbs ≤ ∑ i ∈ s, (g i).natAbs := fun s g => by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [sum_cons, sum_cons]
          exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
      have htail_le : 2 * tailSum.natAbs ≤ p.1.natAbs ^ m := by
        have ht1 : tailSum.natAbs ≤ S_low * (p.1.natAbs ^ (m - 1) * p.2.natAbs) := by
          refine (hsum_abs _ _).trans ?_
          dsimp [S_low]
          rw [sum_mul]
          refine sum_le_sum fun i hi => ?_
          have hi_lt : i < m := mem_range.mp hi
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, mul_assoc]
          refine Nat.mul_le_mul_left _ ?_
          have hsub : m - i = (m - 1 - i) + 1 := by omega
          rw [hsub, pow_succ]
          calc
            p.1.natAbs ^ i * (p.2.natAbs ^ (m - 1 - i) * p.2.natAbs)
              ≤ p.1.natAbs ^ i * (p.1.natAbs ^ (m - 1 - i) * p.2.natAbs) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hy_le_x _))
            _ = (p.1.natAbs ^ i * p.1.natAbs ^ (m - 1 - i)) * p.2.natAbs := by ring
            _ = p.1.natAbs ^ (m - 1) * p.2.natAbs := by
                rw [← pow_add, show i + (m - 1 - i) = m - 1 by omega]
        calc
          2 * tailSum.natAbs
            ≤ (2 * S_low) * (p.1.natAbs ^ (m - 1) * p.2.natAbs) := by
              rw [mul_assoc]; exact Nat.mul_le_mul_left 2 ht1
          _ = (2 * S_low * p.2.natAbs) * p.1.natAbs ^ (m - 1) := by ring
          _ ≤ (M0 * p.2.natAbs) * p.1.natAbs ^ (m - 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp [M0]; omega))
          _ ≤ p.1.natAbs * p.1.natAbs ^ (m - 1) := Nat.mul_le_mul_right _ hgt.le
          _ = p.1.natAbs ^ m := by
              conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ']
      have hlead_ge : p.1.natAbs ^ m ≤ (homPoly m f.P p).natAbs + tailSum.natAbs := by
        calc
          p.1.natAbs ^ m = 1 * p.1.natAbs ^ m := (one_mul _).symm
          _ ≤ (f.P.coeff m).natAbs * p.1.natAbs ^ m := Nat.mul_le_mul_right _ hpm_pos
          _ = (f.P.coeff m * p.1 ^ m).natAbs := by rw [Int.natAbs_mul, Int.natAbs_pow]
          _ = (homPoly m f.P p + (-tailSum)).natAbs := by rw [hsplit, sub_eq_add_neg]
          _ ≤ (homPoly m f.P p).natAbs + tailSum.natAbs := by
              simpa using Int.natAbs_add_le (homPoly m f.P p) (-tailSum)
      have h2x : p.1.natAbs ^ m ≤ 2 * peak (belyiRaw f p) := by omega
      exact h2x.trans (Nat.mul_le_mul_right _
        (by simpa using Nat.mul_le_mul_left 2 (one_le_pow₀ hM0_pos : 1 ≤ M0 ^ m)))
  · -- Upper bound on `peak (belyiRaw f p)`
    have hu1 : (homPoly m f.P p).natAbs ≤ C_P * (height p) ^ m := homPoly_natAbs_le m f.P p
    have hu3 : (-f.D * p.2 ^ m).natAbs ≤ f.D.natAbs * (height p) ^ m := by
      rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_right _ _) m)
    have hu2 : (f.D * p.2 ^ m - homPoly m f.P p).natAbs ≤
        (C_P + f.D.natAbs) * (height p) ^ m := by
      have htr := Int.natAbs_add_le (f.D * p.2 ^ m) (-homPoly m f.P p)
      rw [Int.natAbs_neg] at htr
      have hd_abs : (f.D * p.2 ^ m).natAbs = (-f.D * p.2 ^ m).natAbs := by
        rw [← Int.natAbs_neg]; congr 1; ring
      rw [hd_abs] at htr
      rw [sub_eq_add_neg]
      calc
        (f.D * p.2 ^ m + -homPoly m f.P p).natAbs
          ≤ (-f.D * p.2 ^ m).natAbs + (homPoly m f.P p).natAbs := htr
        _ ≤ f.D.natAbs * (height p) ^ m + C_P * (height p) ^ m := Nat.add_le_add hu3 hu1
        _ = (C_P + f.D.natAbs) * (height p) ^ m := by ring
    unfold peak belyiRaw
    dsimp
    refine max_le (hu1.trans (Nat.mul_le_mul_right _ (by omega)))
      (max_le (hu2.trans (Nat.mul_le_mul_right _ (by omega)))
        (hu3.trans (Nat.mul_le_mul_right _ (by omega))))

private lemma belyi_triple_peak_bounds (f : PowerFree.Pullback F.toPoly) :
    let m := f.P.natDegree
    ∃ C_low C_hi : ℕ, 1 ≤ C_low ∧ 1 ≤ C_hi ∧
      ∀ {p : ℤ × ℤ}, IsCoprime p.1 p.2 → Solution (belyiRaw f p) →
        (height p) ^ m ≤ C_low * peak (belyiTriple f p) ∧
          peak (belyiTriple f p) ≤ C_hi * (height p) ^ m := by
  intro m
  obtain ⟨L0, H0, hL0, hH0, hraw⟩ := belyi_raw_peak_bounds f
  have hpm_ne : f.P.coeff m ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt f.positive)
  let C_comm : ℕ := f.D.natAbs * (f.P.coeff m).natAbs ^ m
  have hC_comm : 1 ≤ C_comm :=
    Nat.mul_pos (Int.natAbs_pos.mpr f.d_ne) (pow_pos (Int.natAbs_pos.mpr hpm_ne) m)
  refine ⟨L0 * C_comm, H0, Nat.mul_pos hL0 hC_comm, hH0, fun {p} hcop hs => ?_⟩
  have hpk_eq : peak (belyiRaw f p) = common (belyiRaw f p) * peak (belyiTriple f p) := by
    rw [← peak_dilate, belyiTriple, recover hs]
  obtain ⟨hl, hh⟩ := hraw p
  refine ⟨?_, ?_⟩
  · calc
      (height p) ^ m ≤ L0 * peak (belyiRaw f p) := hl
      _ = L0 * (common (belyiRaw f p) * peak (belyiTriple f p)) := by rw [hpk_eq]
      _ ≤ L0 * (C_comm * peak (belyiTriple f p)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (belyi_common_le f hcop))
      _ = (L0 * C_comm) * peak (belyiTriple f p) := by ring
  · calc
      peak (belyiTriple f p)
        ≤ common (belyiRaw f p) * peak (belyiTriple f p) :=
          Nat.le_mul_of_pos_left _ (common_pos hs)
      _ = peak (belyiRaw f p) := hpk_eq.symm
      _ ≤ H0 * (height p) ^ m := hh

private lemma belyi_productRad_le (hc : 0 < F.c3) (f : PowerFree.Pullback F.toPoly) :
    let m := f.P.natDegree
    ∃ C_rad : ℕ, 1 ≤ C_rad ∧
      ∀ {p : ℤ × ℤ}, p.2 ≠ 0 → homPoly (m + 1) f.T p ≠ 0 →
        productRad (belyiTriple f p) ≤
          C_rad * (height p) ^ (m - 1) * ABC.radical (F.eval p).natAbs := by
  intro m
  have hm2 : 2 ≤ m := belyi_deg_ge_two hc f
  obtain ⟨G, hG⟩ := f.marked
  have hTne : f.T ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [f.degree]; omega)
  have hGne : G ≠ 0 := right_ne_zero_of_mul (hG ▸ hTne)
  have hFne : F.toPoly ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rw [F.natDegree_toPoly hc.ne']; decide)
  have hG_deg : G.natDegree = m - 2 := by
    have hdeg := f.degree
    rw [hG, natDegree_mul hFne hGne, F.natDegree_toPoly hc.ne'] at hdeg
    omega
  let C_G : ℕ := 1 + ∑ i ∈ range ((m - 2) + 1), (G.coeff i).natAbs
  let C_DB : ℕ := f.D.natAbs * f.B.natAbs
  have hCDB_pos : 1 ≤ C_DB :=
    Nat.mul_pos (Int.natAbs_pos.mpr f.d_ne) (Int.natAbs_pos.mpr f.b_ne)
  refine ⟨C_DB * C_G, Nat.mul_pos hCDB_pos (by dsimp [C_G]; omega), fun {p} hy hT => ?_⟩
  have hs : Solution (belyiRaw f p) := belyi_solution f hy hT
  have hT_split : homPoly (m + 1) f.T p = F.eval p * homPoly (m - 2) G p := by
    have hsum : m + 1 = 3 + (m - 2) := by omega
    rw [hsum, hG, homPoly_mul F.natDegree_toPoly_le hG_deg.le p, homPoly_toPoly]
  have hF_ne : F.eval p ≠ 0 := left_ne_zero_of_mul (hT_split ▸ hT)
  have hG_ne : homPoly (m - 2) G p ≠ 0 := right_ne_zero_of_mul (hT_split ▸ hT)
  let nT := (homPoly (m + 1) f.T p).natAbs
  let nF := (F.eval p).natAbs
  let nG := (homPoly (m - 2) G p).natAbs
  have hnT_eq : nT = nF * nG := by
    dsimp [nT, nF, nG]; rw [hT_split, Int.natAbs_mul]
  have hprod_dvd :
      (belyiTriple f p).1.natAbs * (belyiTriple f p).2.1.natAbs * (belyiTriple f p).2.2.natAbs ∣
        C_DB * p.2.natAbs ^ m * nT ^ f.w := by
    have h1 : (belyiTriple f p).1.natAbs * (belyiTriple f p).2.1.natAbs *
        (belyiTriple f p).2.2.natAbs ∣
        (belyiRaw f p).1.natAbs * (belyiRaw f p).2.1.natAbs * (belyiRaw f p).2.2.natAbs := by
      conv_rhs => rw [← recover hs]
      dsimp [belyiTriple]
      simp only [dilate, Int.natAbs_mul]
      exact mul_dvd_mul (mul_dvd_mul (dvd_mul_left _ _) (dvd_mul_left _ _)) (dvd_mul_left _ _)
    refine h1.trans ?_
    have hsup := Int.natAbs_dvd_natAbs.mpr (belyi_hom_support f p)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow,
      ← Int.natAbs_neg (_ - _), neg_sub] at hsup
    dsimp [belyiRaw, C_DB, nT]
    rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_pow]
    have hrw : (homPoly m f.P p).natAbs * (f.D * p.2 ^ m - homPoly m f.P p).natAbs *
        (f.D.natAbs * p.2.natAbs ^ m) =
        (f.D.natAbs * p.2.natAbs ^ m) *
          ((homPoly m f.P p).natAbs * (f.D * p.2 ^ m - homPoly m f.P p).natAbs) := by ring
    have hrw2 : f.D.natAbs * f.B.natAbs * p.2.natAbs ^ m * (homPoly (m + 1) f.T p).natAbs ^ f.w =
        (f.D.natAbs * p.2.natAbs ^ m) *
          (f.B.natAbs * (homPoly (m + 1) f.T p).natAbs ^ f.w) := by ring
    rw [hrw, hrw2]
    exact mul_dvd_mul_left _ hsup
  have hrhs_ne : C_DB * p.2.natAbs ^ m * nT ^ f.w ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by omega) (pow_ne_zero _ (Int.natAbs_pos.mpr hy).ne'))
      (pow_ne_zero _ (Int.natAbs_pos.mpr hT).ne')
  have hrad_le : productRad (belyiTriple f p) ≤ C_DB * p.2.natAbs * nG * ABC.radical nF := by
    rw [productRad, ABC.radical_eq]
    have hpos_rhs : 0 < C_DB * p.2.natAbs * nG * UniqueFactorizationMonoid.radical nF :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hCDB_pos (Int.natAbs_pos.mpr hy))
        (Int.natAbs_pos.mpr hG_ne)) (Nat.radical_pos _)
    rw [ABC.radical_eq]
    apply Nat.le_of_dvd hpos_rhs
    open UniqueFactorizationMonoid in
      refine (radical_dvd_radical hprod_dvd hrhs_ne).trans ?_
    open UniqueFactorizationMonoid in
      refine radical_mul_dvd.trans ?_
    open UniqueFactorizationMonoid in
      have hleft : radical (C_DB * p.2.natAbs ^ m) ∣ C_DB * p.2.natAbs :=
        radical_mul_dvd.trans (mul_dvd_mul radical_dvd_self
          (radical_pow_dvd.trans radical_dvd_self))
    open UniqueFactorizationMonoid in
      have hright : radical (nT ^ f.w) ∣ nG * radical nF := by
        refine radical_pow_dvd.trans ?_
        rw [hnT_eq, mul_comm nG]
        exact radical_mul_dvd.trans (mul_dvd_mul_left _ radical_dvd_self)
    have hmul := mul_dvd_mul hleft hright
    simpa only [mul_assoc] using hmul
  have hy_le : p.2.natAbs ≤ height p := le_max_right _ _
  have hnG_le : nG ≤ C_G * (height p) ^ (m - 2) :=
    (homPoly_natAbs_le (m - 2) G p).trans (Nat.mul_le_mul_right _ (by dsimp [C_G]; omega))
  calc
    productRad (belyiTriple f p)
      ≤ C_DB * p.2.natAbs * nG * ABC.radical nF := hrad_le
    _ ≤ C_DB * (height p) * (C_G * (height p) ^ (m - 2)) * ABC.radical nF :=
        Nat.mul_le_mul_right _
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ hy_le) hnG_le)
    _ = (C_DB * C_G) * ((height p) * (height p) ^ (m - 2)) * ABC.radical nF := by ring
    _ = (C_DB * C_G) * (height p) ^ (m - 1) * ABC.radical nF := by
        rw [← pow_succ', show (m - 2) + 1 = m - 1 by omega]

private lemma ratio_inj_positive {p q : ℤ × ℤ}
    (hp_cop : IsCoprime p.1 p.2) (hq_cop : IsCoprime q.1 q.2)
    (hp_y : p.2 ≠ 0) (hq_y : q.2 ≠ 0)
    (hp_pos : 0 < F.eval p) (hq_pos : 0 < F.eval q)
    (hrat : (p.1 : ℚ) / (p.2 : ℚ) = (q.1 : ℚ) / (q.2 : ℚ)) :
    p = q := by
  have hp_yq : (p.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp_y
  have hq_yq : (q.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq_y
  have hcross_q : (p.1 : ℚ) * (q.2 : ℚ) = (q.1 : ℚ) * (p.2 : ℚ) :=
    (div_eq_div_iff hp_yq hq_yq).mp hrat
  have hcross : p.1 * q.2 = q.1 * p.2 := by exact_mod_cast hcross_q
  have hd1 : p.2 ∣ q.2 := hp_cop.symm.dvd_of_dvd_mul_left ⟨q.1, by linarith⟩
  have hd2 : q.2 ∣ p.2 := hq_cop.symm.dvd_of_dvd_mul_left ⟨p.1, by linarith⟩
  obtain ⟨u, hu⟩ := hd1
  have hu_unit : IsUnit u := by
    obtain ⟨v, hv⟩ := hd2
    refine isUnit_of_dvd_one ⟨v, ?_⟩
    apply mul_left_cancel₀ hp_y
    calc p.2 * 1 = q.2 * v := by rw [mul_one]; exact hv
      _ = p.2 * (u * v) := by rw [hu]; ring
  rcases Int.isUnit_iff.mp hu_unit with rfl | rfl
  · have hy_eq : q.2 = p.2 := by linarith
    have hx_eq : q.1 = p.1 := by
      apply mul_right_cancel₀ hp_y
      rw [← hcross, hy_eq]
    exact Prod.ext hx_eq.symm hy_eq.symm
  · exfalso
    have hy_eq : q.2 = -p.2 := by linarith
    have hx_eq : q.1 = -p.1 := by
      apply mul_right_cancel₀ hp_y
      have hc2 : (-p.1) * p.2 = q.1 * p.2 := by rw [← hcross, hy_eq]; ring
      exact hc2.symm
    have hneg : F.eval q = -F.eval p := by
      rw [show q = (-p.1, -p.2) from Prod.ext hx_eq hy_eq, F.eval_neg]
    omega

private lemma belyi_multiplicity (f : PowerFree.Pullback F.toPoly)
    (U : Finset (ℤ × ℤ))
    (hU : ∀ p ∈ U, IsCoprime p.1 p.2 ∧ 0 < F.eval p ∧ p.2 ≠ 0 ∧
      homPoly (f.P.natDegree + 1) f.T p ≠ 0) :
    #U ≤ f.P.natDegree * #(U.image (belyiTriple f)) := by
  let m := f.P.natDegree
  apply Finset.card_le_mul_card_image
  intro t ht
  obtain ⟨p, hpU, rfl⟩ := mem_image.mp ht
  obtain ⟨hp_cop, hp_pos, hp_y, hp_T⟩ := hU p hpU
  have hsp : Solution (belyiRaw f p) := belyi_solution f hp_y hp_T
  let PQ : ℚ[X] := f.P.map (algebraMap ℤ ℚ)
  have hPQ_deg : PQ.natDegree = m :=
    natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ) f.P
  let rp : ℚ := (p.1 : ℚ) / (p.2 : ℚ)
  let G : ℚ[X] := PQ - C (PQ.eval rp)
  have hG_deg : G.natDegree = m :=
    (natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, hPQ_deg]; exact f.positive)).trans
      hPQ_deg
  have hG_ne : G ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hG_deg]; exact f.positive)
  have hcard_inj :
      #(U.filter fun q => belyiTriple f q = belyiTriple f p) ≤ #(G.roots.toFinset) := by
    apply Finset.card_le_card_of_injOn (fun q : ℤ × ℤ => (q.1 : ℚ) / (q.2 : ℚ))
    · intro q hq
      obtain ⟨hqU, hq_eq⟩ := mem_filter.mp hq
      obtain ⟨hq_cop, hq_pos, hq_y, hq_T⟩ := hU q hqU
      have hsq : Solution (belyiRaw f q) := belyi_solution f hq_y hq_T
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hG_ne, IsRoot,
        eval_sub, eval_C, sub_eq_zero]
      have hrec_p := recover hsp
      have hrec_q := recover hsq
      change dilate (common (belyiRaw f p)) (belyiTriple f p) = belyiRaw f p at hrec_p
      change dilate (common (belyiRaw f q)) (belyiTriple f q) = belyiRaw f q at hrec_q
      rw [hq_eq] at hrec_q
      let u := belyiTriple f p
      have hu3 : u.2.2 ≠ 0 := (primitive_reduce hsp).1.2.2.2
      have hgp : (common (belyiRaw f p) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (common_pos hsp).ne'
      have hgq : (common (belyiRaw f q) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (common_pos hsq).ne'
      have hp1 : (homPoly m f.P p : ℚ) = (common (belyiRaw f p) : ℚ) * (u.1 : ℚ) := by
        exact_mod_cast (congrArg Prod.fst hrec_p).symm
      have hp3 : (-f.D * p.2 ^ m : ℚ) = (common (belyiRaw f p) : ℚ) * (u.2.2 : ℚ) := by
        exact_mod_cast (congrArg (fun s : Signed => s.2.2) hrec_p).symm
      have hq1 : (homPoly m f.P q : ℚ) = (common (belyiRaw f q) : ℚ) * (u.1 : ℚ) := by
        exact_mod_cast (congrArg Prod.fst hrec_q).symm
      have hq3 : (-f.D * q.2 ^ m : ℚ) = (common (belyiRaw f q) : ℚ) * (u.2.2 : ℚ) := by
        exact_mod_cast (congrArg (fun s : Signed => s.2.2) hrec_q).symm
      have hDq : (f.D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr f.d_ne
      have hp_yq : (p.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp_y
      have hq_yq : (q.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq_y
      have hu3q : (u.2.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu3
      have hdiv_p : PQ.eval ((p.1 : ℚ) / (p.2 : ℚ)) = -(f.D : ℚ) * (u.1 : ℚ) / (u.2.2 : ℚ) := by
        have hcast := homPoly_cast_rat (P := f.P) le_rfl hp_y
        change (homPoly m f.P p : ℚ) = (p.2 : ℚ) ^ m * PQ.eval ((p.1 : ℚ) / (p.2 : ℚ)) at hcast
        have hpy_m : (p.2 : ℚ) ^ m = -(common (belyiRaw f p) : ℚ) * (u.2.2 : ℚ) / (f.D : ℚ) := by
          field_simp [hDq]; linarith
        rw [hp1, hpy_m] at hcast
        field_simp [hgp, hu3q, hDq] at hcast ⊢
        linarith
      have hdiv_q : PQ.eval ((q.1 : ℚ) / (q.2 : ℚ)) = -(f.D : ℚ) * (u.1 : ℚ) / (u.2.2 : ℚ) := by
        have hcast := homPoly_cast_rat (P := f.P) le_rfl hq_y
        change (homPoly m f.P q : ℚ) = (q.2 : ℚ) ^ m * PQ.eval ((q.1 : ℚ) / (q.2 : ℚ)) at hcast
        have hqy_m : (q.2 : ℚ) ^ m = -(common (belyiRaw f q) : ℚ) * (u.2.2 : ℚ) / (f.D : ℚ) := by
          field_simp [hDq]; linarith
        rw [hq1, hqy_m] at hcast
        field_simp [hgq, hu3q, hDq] at hcast ⊢
        linarith
      rw [hdiv_q]
      exact hdiv_p.symm
    · intro q1 hq1 q2 hq2 heq
      obtain ⟨h1, _⟩ := mem_filter.mp hq1
      obtain ⟨h2, _⟩ := mem_filter.mp hq2
      exact ratio_inj_positive (hU q1 h1).1 (hU q2 h2).1 (hU q1 h1).2.2.1 (hU q2 h2).2.2.1
        (hU q1 h1).2.1 (hU q2 h2).2.1 heq
  exact hcard_inj.trans ((Multiset.toFinset_card_le _).trans (card_roots' G |>.trans hG_deg.le))

/-- Explicit finite set containing all coprime pairs `(x, y) ∈ ℤ²` where `y = 0` or
`homPoly (f.P.natDegree + 1) f.T (x, y) = 0`. -/
private def excFinset (f : PowerFree.Pullback F.toPoly) : Finset (ℤ × ℤ) :=
  {(1, 0), (-1, 0)} ∪
    (f.T.map (algebraMap ℤ ℚ)).roots.toFinset.biUnion fun r : ℚ =>
      {(r.num, (r.den : ℤ)), (-r.num, -(r.den : ℤ))}

private lemma mem_excFinset_of_bad (f : PowerFree.Pullback F.toPoly) {p : ℤ × ℤ}
    (hcop : IsCoprime p.1 p.2)
    (hbad : ¬ (p.2 ≠ 0 ∧ homPoly (f.P.natDegree + 1) f.T p ≠ 0)) :
    p ∈ excFinset f := by
  unfold excFinset
  rw [mem_union]
  by_cases hy : p.2 = 0
  · left
    have hu : IsUnit p.1 := isCoprime_zero_right.mp (hy ▸ hcop)
    rcases p with ⟨x, y⟩
    dsimp at hy hu
    subst hy
    rcases Int.isUnit_iff.mp hu with rfl | rfl <;> simp
  · right
    have hT0 : homPoly (f.P.natDegree + 1) f.T p = 0 := by tauto
    let r : ℚ := (p.1 : ℚ) / (p.2 : ℚ)
    let TQ : ℚ[X] := f.T.map (algebraMap ℤ ℚ)
    have hTQ_ne : TQ ≠ 0 := by
      have hdeg : TQ.natDegree = f.P.natDegree + 1 :=
        (natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ) f.T).trans f.degree
      exact ne_zero_of_natDegree_gt (n := 0) (by omega)
    have hr_root : r ∈ TQ.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hTQ_ne, IsRoot]
      have hcast := homPoly_cast_rat f.degree.le hy
      rw [hT0, Int.cast_zero] at hcast
      have hy_pow : (p.2 : ℚ) ^ (f.P.natDegree + 1) ≠ 0 :=
        pow_ne_zero _ (Int.cast_ne_zero.mpr hy)
      exact (mul_eq_zero.mp hcast.symm).resolve_left hy_pow
    rw [mem_biUnion]
    refine ⟨r, hr_root, ?_⟩
    have hr_eq : (p.1 : ℚ) / (p.2 : ℚ) = (r.num : ℚ) / ((r.den : ℤ) : ℚ) := by
      dsimp [r]
      rw [Int.cast_natCast, Rat.num_div_den]
    have hden_ne : (r.den : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hcross_q : (p.1 : ℚ) * ((r.den : ℤ) : ℚ) = (r.num : ℚ) * (p.2 : ℚ) :=
      (div_eq_div_iff (Int.cast_ne_zero.mpr hy) (Int.cast_ne_zero.mpr hden_ne)).mp hr_eq
    have hcross : p.1 * (r.den : ℤ) = r.num * p.2 := by exact_mod_cast hcross_q
    have hr_cop : IsCoprime r.num (r.den : ℤ) := by
      have hgcd1 : Int.gcd r.num (r.den : ℤ) = 1 := by
        simpa [Int.gcd] using r.reduced
      refine ⟨Int.gcdA r.num (r.den : ℤ), Int.gcdB r.num (r.den : ℤ), ?_⟩
      have hbez := Int.gcd_eq_gcd_ab r.num (r.den : ℤ)
      rw [hgcd1, Nat.cast_one] at hbez
      linarith
    have hd1 : p.2 ∣ (r.den : ℤ) := hcop.symm.dvd_of_dvd_mul_left ⟨r.num, by linarith⟩
    have hd2 : (r.den : ℤ) ∣ p.2 := hr_cop.symm.dvd_of_dvd_mul_left ⟨p.1, by linarith⟩
    obtain ⟨u, hu⟩ := hd1
    have hu_unit : IsUnit u := by
      obtain ⟨v, hv⟩ := hd2
      refine isUnit_of_dvd_one ⟨v, ?_⟩
      apply mul_left_cancel₀ hy
      calc p.2 * 1 = (r.den : ℤ) * v := by rw [mul_one]; exact hv
        _ = p.2 * (u * v) := by rw [hu]; ring
    rcases p with ⟨x, y⟩
    dsimp at hy hcross hu
    rcases Int.isUnit_iff.mp hu_unit with rfl | rfl
    · have hy_eq : y = (r.den : ℤ) := by linarith
      have hx_eq : x = r.num := by
        apply mul_right_cancel₀ hy
        rw [hy_eq] at hcross ⊢
        linarith
      simp [hx_eq, hy_eq]
    · have hy_eq : y = -(r.den : ℤ) := by linarith
      have hx_eq : x = -r.num := by
        apply mul_right_cancel₀ hy
        have hd_eq : (r.den : ℤ) = -y := by linarith
        have hc' := hcross
        rw [hd_eq] at hc'
        linear_combination -hc'
      simp [hx_eq, hy_eq]

private lemma tail_bound_pos_c3 (hF : F.Separable) (hc : 0 < F.c3) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B D : ℝ, 1 ≤ B → 1 ≤ D →
      (#((positiveSquareful F B).filter fun p =>
          D ≤ (resRoot (F.eval p).natAbs : ℝ)) : ℝ) ≤
        C * B ^ ((1 : ℝ) / 2 + ε) / D ^ ((1 : ℝ) / 2) := by
  obtain ⟨f⟩ := (F.simple_toPoly hF).cover
  let m := f.P.natDegree
  have hm_pos : 0 < m := f.positive
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  obtain ⟨C_low, C_hi, hC_low, hC_hi, hpeak⟩ := belyi_triple_peak_bounds f
  obtain ⟨C_rad, hC_rad, hrad⟩ := belyi_productRad_le hc f
  obtain ⟨C_abc, hC_abc, habc⟩ := signed_count (ε / (m : ℝ)) (div_pos hε hm_rpos)
  let C_F : ℕ := 1 + F.c3.natAbs + F.c2.natAbs + F.c1.natAbs + F.c0.natAbs
  have hCF_pos : 1 ≤ C_F := by dsimp [C_F]; omega
  let D_exc : ℕ := 1 + ∑ q ∈ excFinset f, resRoot (F.eval q).natAbs
  have hDexc_pos : 1 ≤ D_exc := by dsimp [D_exc]; omega
  let A_const : ℝ := (C_rad : ℝ) * (C_F : ℝ) ^ ((1 : ℝ) / 2) * (C_low : ℝ)
  have hA_pos : 0 < A_const := by
    dsimp [A_const]
    have : (0 : ℝ) < (C_rad : ℝ) := by exact_mod_cast hC_rad
    have : (0 : ℝ) < (C_F : ℝ) := by exact_mod_cast hCF_pos
    have : (0 : ℝ) < (C_low : ℝ) := by exact_mod_cast hC_low
    positivity
  let C_good : ℝ := (m : ℝ) * C_abc * (C_hi : ℝ) ^ (ε / (m : ℝ)) * A_const
  let C_bad : ℝ := ((#(excFinset f) + 1 : ℕ) : ℝ) * (D_exc : ℝ) ^ ((1 : ℝ) / 2)
  have hCgood_pos : 0 < C_good := by
    dsimp [C_good]
    have : (0 : ℝ) < (C_hi : ℝ) := by exact_mod_cast hC_hi
    positivity
  have hCbad_pos : 0 < C_bad := by
    dsimp [C_bad]
    have : (0 : ℝ) < (D_exc : ℝ) := by exact_mod_cast hDexc_pos
    positivity
  refine ⟨C_good + C_bad, by positivity, fun B D hB hD => ?_⟩
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  let S_all := (positiveSquareful F B).filter fun p => D ≤ (resRoot (F.eval p).natAbs : ℝ)
  let P_good (p : ℤ × ℤ) : Prop := p.2 ≠ 0 ∧ homPoly (m + 1) f.T p ≠ 0
  let U_good := S_all.filter P_good
  let U_bad := S_all.filter (fun p => ¬ P_good p)
  have hsplit_card : (#S_all : ℝ) = (#U_good : ℝ) + (#U_bad : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not P_good (s := S_all)).symm
  -- 1. Bound `#U_bad` via `excFinset f`
  have hbad_bound : (#U_bad : ℝ) ≤ C_bad * B ^ ((1 : ℝ) / 2 + ε) / D ^ ((1 : ℝ) / 2) := by
    rcases lt_or_ge D (D_exc : ℝ) with hD_lt | hD_ge
    · have hsub : U_bad ⊆ excFinset f := fun p hp => by
        obtain ⟨hpS, hnot⟩ := mem_filter.mp hp
        obtain ⟨hpC, _⟩ := mem_filter.mp hpS
        exact mem_excFinset_of_bad f (mem_positiveSquareful.mp hpC).1 hnot
      have hcard_le : (#U_bad : ℝ) ≤ ((#(excFinset f) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans (Nat.le_succ _)
      have hDrpow : D ^ ((1 : ℝ) / 2) ≤ (D_exc : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow hD0.le hD_lt.le (by norm_num)
      have hBrpow : 1 ≤ B ^ ((1 : ℝ) / 2 + ε) := Real.one_le_rpow hB (by positivity)
      rw [le_div_iff₀ (by positivity : 0 < D ^ ((1 : ℝ) / 2))]
      calc
        (#U_bad : ℝ) * D ^ ((1 : ℝ) / 2)
          ≤ ((#(excFinset f) + 1 : ℕ) : ℝ) * (D_exc : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul hcard_le hDrpow (by positivity) (by positivity)
        _ = C_bad * 1 := (mul_one C_bad).symm
        _ ≤ C_bad * B ^ ((1 : ℝ) / 2 + ε) := mul_le_mul_of_nonneg_left hBrpow hCbad_pos.le
    · have hemp : U_bad = ∅ := by
        apply eq_empty_of_forall_notMem
        intro p hp
        obtain ⟨hpS, hnot⟩ := mem_filter.mp hp
        obtain ⟨hpC, hd_ge⟩ := mem_filter.mp hpS
        have hp_exc : p ∈ excFinset f :=
          mem_excFinset_of_bad f (mem_positiveSquareful.mp hpC).1 hnot
        have hd_lt_nat : resRoot (F.eval p).natAbs < D_exc := by
          dsimp [D_exc]
          have hle_sum : resRoot (F.eval p).natAbs ≤
              ∑ q ∈ excFinset f, resRoot (F.eval q).natAbs :=
            Finset.single_le_sum (f := fun q => resRoot (F.eval q).natAbs)
              (fun _ _ => Nat.zero_le _) hp_exc
          omega
        have hd_lt : (resRoot (F.eval p).natAbs : ℝ) < (D_exc : ℝ) := by
          exact_mod_cast hd_lt_nat
        linarith
      rw [hemp, card_empty, Nat.cast_zero]
      positivity
  -- 2. Bound `#U_good` via `AbcCounting.signed_count`
  have hgood_bound : (#U_good : ℝ) ≤ C_good * B ^ ((1 : ℝ) / 2 + ε) / D ^ ((1 : ℝ) / 2) := by
    let X_pk : ℝ := (C_hi : ℝ) * B ^ m
    let A : ℝ := A_const * B ^ ((1 : ℝ) / 2) / D ^ ((1 : ℝ) / 2)
    have hX_ge1 : 1 ≤ X_pk := by
      dsimp [X_pk]
      exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hC_hi) (one_le_pow₀ hB)
    have hA_pos2 : 0 < A := by dsimp [A]; positivity
    have hU_props : ∀ p ∈ U_good, IsCoprime p.1 p.2 ∧ 0 < F.eval p ∧ p.2 ≠ 0 ∧
        homPoly (m + 1) f.T p ≠ 0 := fun p hp => by
      obtain ⟨hpS, hpG⟩ := mem_filter.mp hp
      obtain ⟨hpC, _⟩ := mem_filter.mp hpS
      obtain ⟨hcop, _, hpos, _⟩ := mem_positiveSquareful.mp hpC
      exact ⟨hcop, hpos, hpG.1, hpG.2⟩
    have himg : (#(U_good.image (belyiTriple f)) : ℝ) ≤ C_abc * X_pk ^ (ε / (m : ℝ)) * A := by
      refine habc X_pk A hX_ge1 hA_pos2 (U_good.image (belyiTriple f)) ?_
      intro t ht
      obtain ⟨p, hpU, rfl⟩ := mem_image.mp ht
      obtain ⟨hpS, hpG⟩ := mem_filter.mp hpU
      obtain ⟨hpC, hd_ge⟩ := mem_filter.mp hpS
      obtain ⟨hcop, hh_le, hpos, hfull⟩ := mem_positiveSquareful.mp hpC
      have hs : Solution (belyiRaw f p) := belyi_solution f hpG.1 hpG.2
      obtain ⟨hpk_low, hpk_hi⟩ := hpeak hcop hs
      refine ⟨primitive_reduce hs, ?_, ?_⟩
      · calc
          (peak (belyiTriple f p) : ℝ)
            ≤ (C_hi : ℝ) * (height p : ℝ) ^ m := by exact_mod_cast hpk_hi
          _ ≤ (C_hi : ℝ) * B ^ m :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hh_le m)
                (Nat.cast_nonneg _)
      · -- Combine `belyi_productRad_le` with `radical_saving_resRoot`
        let nF := (F.eval p).natAbs
        have hnF_pos : 0 < nF := Int.natAbs_pos.mpr hpos.ne'
        have hnF_le : nF ≤ C_F * (height p) ^ 3 := by
          have h1 := homPoly_natAbs_le 3 F.toPoly p
          rw [homPoly_toPoly] at h1
          refine h1.trans (Nat.mul_le_mul_right _ ?_)
          simp only [sum_range_succ, sum_range_zero, zero_add,
            F.coeff_toPoly_zero, F.coeff_toPoly_one, F.coeff_toPoly_two, F.coeff_toPoly_three]
          dsimp [C_F]; omega
        have hsav := radical_saving_resRoot hnF_pos hfull
        -- `resRoot nF ^ 3 * ABC.radical nF ^ 6 ≤ nF ^ 3 ≤ C_F ^ 3 * (height p) ^ 9`
        have hsav_real :
            ((resRoot nF : ℝ) ^ ((1 : ℝ) / 2) * (ABC.radical nF : ℝ)) ^ (6 : ℕ) ≤
              ((C_F : ℝ) ^ ((1 : ℝ) / 2) * (height p : ℝ) ^ ((3 : ℝ) / 2)) ^ (6 : ℕ) := by
          have hlhs :
              ((resRoot nF : ℝ) ^ ((1 : ℝ) / 2) * (ABC.radical nF : ℝ)) ^ (6 : ℕ) =
                (resRoot nF : ℝ) ^ (3 : ℕ) * (ABC.radical nF : ℝ) ^ (6 : ℕ) := by
            rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
              show ((1 : ℝ) / 2) * (6 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have hrhs :
              ((C_F : ℝ) ^ ((1 : ℝ) / 2) * (height p : ℝ) ^ ((3 : ℝ) / 2)) ^ (6 : ℕ) =
                ((C_F : ℝ) * (height p : ℝ) ^ (3 : ℕ)) ^ (3 : ℕ) := by
            rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
              ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
              show ((1 : ℝ) / 2) * (6 : ℕ) = ((3 : ℕ) : ℝ) by norm_num,
              show ((3 : ℝ) / 2) * (6 : ℕ) = ((9 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast, Real.rpow_natCast, ← pow_mul]
          rw [hlhs, hrhs]
          have hsav_r : (resRoot nF : ℝ) ^ (3 : ℕ) * (ABC.radical nF : ℝ) ^ (6 : ℕ) ≤
              (nF : ℝ) ^ (3 : ℕ) := by exact_mod_cast hsav
          have hnF_r : (nF : ℝ) ≤ (C_F : ℝ) * (height p : ℝ) ^ (3 : ℕ) := by
            exact_mod_cast hnF_le
          exact hsav_r.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hnF_r 3)
        have hrad_nF :
            (D ^ ((1 : ℝ) / 2)) * (ABC.radical nF : ℝ) ≤
              (C_F : ℝ) ^ ((1 : ℝ) / 2) * (height p : ℝ) ^ ((3 : ℝ) / 2) := by
          have h6 : (resRoot nF : ℝ) ^ ((1 : ℝ) / 2) * (ABC.radical nF : ℝ) ≤
              (C_F : ℝ) ^ ((1 : ℝ) / 2) * (height p : ℝ) ^ ((3 : ℝ) / 2) := by
            by_contra! hgt
            exact hsav_real.not_gt
              (pow_lt_pow_left₀ hgt (by positivity) (by decide : (6 : ℕ) ≠ 0))
          exact (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hD0.le hd_ge (by norm_num)) (Nat.cast_nonneg _)).trans h6
        have hp_rad : (productRad (belyiTriple f p) : ℝ) ≤
            (C_rad : ℝ) * (height p : ℝ) ^ (m - 1) * (ABC.radical nF : ℝ) := by
          exact_mod_cast hrad hpG.1 hpG.2
        have hhh_pos : 0 < height p :=
          (Int.natAbs_pos.mpr hpG.1).trans_le (le_max_right _ _)
        have hhr_pos : (0 : ℝ) < (height p : ℝ) := Nat.cast_pos.mpr hhh_pos
        have hexp_eq :
            (height p : ℝ) ^ (m - 1) * (height p : ℝ) ^ ((3 : ℝ) / 2) =
              (height p : ℝ) ^ ((1 : ℝ) / 2) * (height p : ℝ) ^ m := by
          rw [← Real.rpow_natCast (height p : ℝ) (m - 1),
            ← Real.rpow_natCast (height p : ℝ) m,
            ← Real.rpow_add hhr_pos, ← Real.rpow_add hhr_pos]
          congr 1
          rw [Nat.cast_sub hm_pos]
          ring
        have hmul_D :
            D ^ ((1 : ℝ) / 2) * (productRad (belyiTriple f p) : ℝ) ≤
              A_const * B ^ ((1 : ℝ) / 2) * (peak (belyiTriple f p) : ℝ) := by
          calc
            D ^ ((1 : ℝ) / 2) * (productRad (belyiTriple f p) : ℝ)
              ≤ D ^ ((1 : ℝ) / 2) *
                  ((C_rad : ℝ) * (height p : ℝ) ^ (m - 1) * (ABC.radical nF : ℝ)) :=
                mul_le_mul_of_nonneg_left hp_rad (by positivity)
            _ = (C_rad : ℝ) * (height p : ℝ) ^ (m - 1) *
                  (D ^ ((1 : ℝ) / 2) * (ABC.radical nF : ℝ)) := by ring
            _ ≤ (C_rad : ℝ) * (height p : ℝ) ^ (m - 1) *
                  ((C_F : ℝ) ^ ((1 : ℝ) / 2) * (height p : ℝ) ^ ((3 : ℝ) / 2)) :=
                mul_le_mul_of_nonneg_left hrad_nF (by positivity)
            _ = (C_rad : ℝ) * (C_F : ℝ) ^ ((1 : ℝ) / 2) *
                  ((height p : ℝ) ^ (m - 1) * (height p : ℝ) ^ ((3 : ℝ) / 2)) := by ring
            _ = (C_rad : ℝ) * (C_F : ℝ) ^ ((1 : ℝ) / 2) *
                  ((height p : ℝ) ^ ((1 : ℝ) / 2) * (height p : ℝ) ^ m) := by rw [hexp_eq]
            _ ≤ (C_rad : ℝ) * (C_F : ℝ) ^ ((1 : ℝ) / 2) *
                  (B ^ ((1 : ℝ) / 2) * ((C_low : ℝ) * (peak (belyiTriple f p) : ℝ))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) hh_le (by norm_num))
                    (by exact_mod_cast hpk_low) (pow_nonneg (Nat.cast_nonneg _) m) (by positivity))
                  (by positivity)
            _ = A_const * B ^ ((1 : ℝ) / 2) * (peak (belyiTriple f p) : ℝ) := by
                dsimp [A_const]; ring
        dsimp [A]
        rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity : 0 < D ^ ((1 : ℝ) / 2))]
        exact hmul_D
    have hmult : (#U_good : ℝ) ≤ (m : ℝ) * (#(U_good.image (belyiTriple f)) : ℝ) := by
      exact_mod_cast belyi_multiplicity f U_good hU_props
    have hX_pow : X_pk ^ (ε / (m : ℝ)) = (C_hi : ℝ) ^ (ε / (m : ℝ)) * B ^ ε := by
      dsimp [X_pk]
      rw [Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg hB0.le m),
        ← Real.rpow_natCast B m, ← Real.rpow_mul hB0.le,
        mul_div_cancel₀ _ hm_rpos.ne']
    calc
      (#U_good : ℝ)
        ≤ (m : ℝ) * (C_abc * X_pk ^ (ε / (m : ℝ)) * A) :=
          hmult.trans (mul_le_mul_of_nonneg_left himg (Nat.cast_nonneg _))
      _ = C_good * B ^ ((1 : ℝ) / 2 + ε) / D ^ ((1 : ℝ) / 2) := by
          rw [hX_pow]
          dsimp [C_good, A]
          rw [Real.rpow_add hB0]
          ring
  rw [hsplit_card]
  calc
    (#U_good : ℝ) + (#U_bad : ℝ)
      ≤ C_good * B ^ ((1 : ℝ) / 2 + ε) / D ^ ((1 : ℝ) / 2) +
          C_bad * B ^ ((1 : ℝ) / 2 + ε) / D ^ ((1 : ℝ) / 2) :=
        add_le_add hgood_bound hbad_bound
    _ = (C_good + C_bad) * B ^ ((1 : ℝ) / 2 + ε) / D ^ ((1 : ℝ) / 2) := by ring

end PositiveC3

/-- **Uniform Large-Residual `abc` Tail Bound**:
For every separable integer binary cubic form `F` and every `ε > 0`, the number of primitive
positive squareful-value pairs of height at most `B` whose residual cubic base `resRoot |F(x, y)|`
is at least `D` is `O_{F, ε}(B^(1/2 + ε) / √D)` uniformly for all `B ≥ 1` and `D ≥ 1`. -/
theorem tail_bound {F : BinaryCubic} (hF : F.Separable) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B D : ℝ, 1 ≤ B → 1 ≤ D →
      (#((positiveSquareful F B).filter fun p =>
          D ≤ (resRoot (F.eval p).natAbs : ℝ)) : ℝ) ≤
        C * B ^ ((1 : ℝ) / 2 + ε) / D ^ ((1 : ℝ) / 2) := by
  obtain ⟨A, hA_c3⟩ := F.exists_pos_c3 hF
  let F' := F.transform A
  have hF' : F'.Separable := F.separable_transform hF A
  obtain ⟨C', hC', htail'⟩ := tail_bound_pos_c3 hF' hA_c3 hε
  let M : ℝ := (A.inv.norm1 : ℝ)
  have hM_ge1 : 1 ≤ M := Nat.one_le_cast.mpr A.inv.norm1_pos
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  refine ⟨C' * M ^ ((1 : ℝ) / 2 + ε), by positivity, fun B D hB hD => ?_⟩
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  let S := (positiveSquareful F B).filter fun p => D ≤ (resRoot (F.eval p).natAbs : ℝ)
  let S' := (positiveSquareful F' (M * B)).filter fun q => D ≤ (resRoot (F'.eval q).natAbs : ℝ)
  have hinj : #S ≤ #S' := by
    apply Finset.card_le_card_of_injOn A.inv.act
    · intro p hp
      obtain ⟨hpC, hd_ge⟩ := mem_filter.mp hp
      obtain ⟨hcop, hh_le, hpos, hfull⟩ := mem_positiveSquareful.mp hpC
      have hev : F'.eval (A.inv.act p) = F.eval p := by
        dsimp [F']; rw [F.eval_transform, A.act_inv]
      have hh' : (height (A.inv.act p) : ℝ) ≤ M * B := by
        have h1 : (height (A.inv.act p) : ℝ) ≤ M * (height p : ℝ) := by
          dsimp [M]; exact_mod_cast height_act_le A.inv p
        exact h1.trans (mul_le_mul_of_nonneg_left hh_le hM_pos.le)
      exact mem_filter.mpr
        ⟨mem_positiveSquareful.mpr
          ⟨A.inv.isCoprime_of_act hcop, hh', hev ▸ hpos, hev ▸ hfull⟩,
         hev ▸ hd_ge⟩
    · intro p1 _ p2 _ heq
      have h := congrArg A.act heq
      rwa [A.act_inv, A.act_inv] at h
  have hMB_ge1 : 1 ≤ M * B := one_le_mul_of_one_le_of_one_le hM_ge1 hB
  calc
    (#S : ℝ) ≤ (#S' : ℝ) := Nat.cast_le.mpr hinj
    _ ≤ C' * (M * B) ^ ((1 : ℝ) / 2 + ε) / D ^ ((1 : ℝ) / 2) := htail' (M * B) D hMB_ge1 hD
    _ = (C' * M ^ ((1 : ℝ) / 2 + ε)) * B ^ ((1 : ℝ) / 2 + ε) / D ^ ((1 : ℝ) / 2) := by
        rw [Real.mul_rpow hM_pos.le hB0.le]; ring

end BinaryCubicCampana
