module

public import TruthMines.QuinticDelPezzoOneThreeManin.Model

/-!
# Exact `(ℙ¹ × ℙ¹ \ Δ)(ℚ)` Bijection, Cremona Symmetry, and Two-Chamber Partition

For every non-split `(1, 3)` smooth quintic del Pezzo surface `S_c ⊂ ℙ²_ℚ × ℙ¹_ℚ` (`NoRatRoot c`),
blowing down the three conjugate lines `L₀₁, L₀₂, L₀₃` exhibits `S_c` as the blow-up of
`ℙ¹_ℚ × ℙ¹_ℚ` along a closed degree-3 subscheme on the diagonal `Δ ⊂ ℙ¹_ℚ × ℙ¹_ℚ`. Because
`f_c(u, v)` has no rational root, `Δ(ℚ)` meets no blown-up point, and the open complement
`U_c(ℚ)` of all ten geometric `(-1)`-curves is in **exact `1`-to-`1` bijection**
(`card_openPoints_eq_card_primPairs`) with off-diagonal pairs `(z, z')` of canonical primitive pairs
(`IsCanon2 z ∧ IsCanon2 z'`) satisfying `det2 z z' = z'₀ z₁ - z'₁ z₀ ≠ 0`.

Furthermore:
1. **Single-gcd denominator (`gcd_rawX_eq_w1`)**: For the raw reconstruction triple
   `X(c, z, z') = (det2 z z' · z₀, det2 z z' · z₁, Q_c(z, z'))`,
   `gcd(|X₀|, |X₁|, |X₂|) = gcd(|det2 z z'|, |f_c(z₀, z₁)|) =: w₁(c, z, z')`.
2. **Cremona involution gcd symmetry (`w1Nat_comm`)**: For all primitive pairs `z, z'`,
   `gcd(|det2 z z'|, |f_c(z₀, z₁)|) = gcd(|det2 z' z|, |f_c(z'₀, z'₁)|)`.
3. **Two-chamber torsor partition (`card_openPoints_eq_add_chambers`)**: Partitioning
   `primPairPoints c B` by the torsor-projection height comparison into `chamberOne c B`
   (`height2 z ≤ height2 z'`, comparing the height of the primitive projection `z = [x₀ : x₁]`
   with `H(y) = height2 z'`) and `chamberTwo c B` (`height2 z' < height2 z`) gives an exact
   disjoint decomposition `#(openPoints c B) = #(chamberOne c B) + #(chamberTwo c B)`.
-/

open Finset
open scoped Classical

@[expose] public section

noncomputable section

namespace QuinticDelPezzoOneThreeManin

/-- `2 × 2` determinant `Δ(z, z') = z'₀ z₁ - z'₁ z₀`. -/
def det2 (z z' : ℤ × ℤ) : ℤ :=
  z'.1 * z.2 - z'.2 * z.1

/-- Bilinear-quadratic numerator `Q_c(z, z') = z'₀ z₀² + z'₁ (a₁ z₀² + a₂ z₀ z₁ + a₃ z₁²)` of `X₂`. -/
def rawX2 (c : CubicCoeffs) (z z' : ℤ × ℤ) : ℤ :=
  z'.1 * z.1 ^ 2 + z'.2 * (c.a1 * z.1 ^ 2 + c.a2 * z.1 * z.2 + c.a3 * z.2 ^ 2)

/-- Raw unreduced `ℙ²` triple `(X₀, X₁, X₂)` attached to `(z, z')`. -/
def rawX (c : CubicCoeffs) (z z' : ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (det2 z z' * z.1, det2 z z' * z.2, rawX2 c z z')

/-- Scalar gcd denominator `w₁(c, z, z') = gcd(|Δ(z, z')|, |f_c(z₀, z₁)|)`. -/
def w1Nat (c : CubicCoeffs) (z z' : ℤ × ℤ) : ℕ :=
  Nat.gcd (det2 z z').natAbs (evalCubic c z.1 z.2).natAbs

/-- Exact anticanonical height `H(z, z')` on primitive off-diagonal pairs `(z, z')`. -/
def pairHeight (c : CubicCoeffs) (z z' : ℤ × ℤ) : ℕ :=
  (max ((det2 z z').natAbs * height2 z) (rawX2 c z z').natAbs * height2 z') / w1Nat c z z'

/-- Involution on `IsCanon2` representing `[y₀ : y₁] ↦ [y₀ : -y₁]` in `ℙ¹(ℚ)`. -/
def canonNeg2 (y : ℤ × ℤ) : ℤ × ℤ :=
  if y.1 = 0 then (0, y.2) else (y.1, -y.2)

/-- Canonical `ℙ¹` sign normalization of any non-zero primitive pair `z ∈ ℤ²`. -/
def normalize2 (z : ℤ × ℤ) : ℤ × ℤ :=
  if 0 < z.1 ∨ (z.1 = 0 ∧ 0 < z.2) then z else (-z.1, -z.2)

/-- Canonical `ℙ²` sign normalization of any non-zero primitive triple `x ∈ ℤ³`. -/
def normalize3 (x : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  if 0 < x.2.2 ∨ (x.2.2 = 0 ∧ (0 < x.2.1 ∨ (x.2.1 = 0 ∧ 0 < x.1))) then x
  else (-x.1, -x.2.1, -x.2.2)

/-- Enclosing box `[-N, N]² × [-N, N]²` (`N = ⌊max 0 B⌋₊`) for primitive pair representatives. -/
def pairSearchBox (B : ℝ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  let N : ℤ := Nat.floor (max 0 B)
  let I : Finset ℤ := Finset.Icc (-N) N
  (I ×ˢ I) ×ˢ (I ×ˢ I)

/-- Off-diagonal canonical primitive pairs `(z, z')` of anticanonical height `pairHeight c z z' ≤ B`. -/
def primPairPoints (c : CubicCoeffs) (B : ℝ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (pairSearchBox B).filter fun p =>
    IsCanon2 p.1 ∧ IsCanon2 p.2 ∧ det2 p.1 p.2 ≠ 0 ∧ (pairHeight c p.1 p.2 : ℝ) ≤ B

/-- Chamber 1 of `primPairPoints c B`: `height2 z ≤ height2 z'`. -/
def chamberOne (c : CubicCoeffs) (B : ℝ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (primPairPoints c B).filter fun p => height2 p.1 ≤ height2 p.2

/-- Chamber 2 of `primPairPoints c B`: `height2 z' < height2 z`. -/
def chamberTwo (c : CubicCoeffs) (B : ℝ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (primPairPoints c B).filter fun p => height2 p.2 < height2 p.1

/-! ### Fundamental Algebraic Identities and Greatest Common Divisor Exactness -/

lemma z1_mul_rawX2 (c : CubicCoeffs) (z z' : ℤ × ℤ) :
    z.2 * rawX2 c z z' = det2 z z' * z.1 ^ 2 + z'.2 * evalCubic c z.1 z.2 := by
  unfold rawX2 det2 evalCubic
  ring

lemma z0_mul_rawX2 (c : CubicCoeffs) (z z' : ℤ × ℤ) :
    z.1 * rawX2 c z z' =
      z'.1 * evalCubic c z.1 z.2 -
        det2 z z' * (c.a1 * z.1 ^ 2 + c.a2 * z.1 * z.2 + c.a3 * z.2 ^ 2) := by
  unfold rawX2 det2 evalCubic
  ring

lemma rawQ0_eq (c : CubicCoeffs) (z z' : ℤ × ℤ) :
    Q0 (rawX c z z') = z'.2 * det2 z z' * evalCubic c z.1 z.2 := by
  unfold Q0 rawX rawX2 det2 evalCubic
  ring

lemma rawQ1_eq (c : CubicCoeffs) (z z' : ℤ × ℤ) :
    Q1 c (rawX c z z') = z'.1 * det2 z z' * evalCubic c z.1 z.2 := by
  unfold Q1 rawX rawX2 det2 evalCubic
  ring

private lemma int_dvd_of_coprime_pair {g a b m : ℤ}
    (hcop : Nat.Coprime a.natAbs b.natAbs) (h1 : g ∣ a * m) (h2 : g ∣ b * m) : g ∣ m := by
  rw [← Int.natAbs_dvd_natAbs] at h1 h2 ⊢
  rw [Int.natAbs_mul] at h1 h2
  have hg_am_bm : g.natAbs ∣ Nat.gcd (a.natAbs * m.natAbs) (b.natAbs * m.natAbs) :=
    Nat.dvd_gcd h1 h2
  rw [Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul] at hg_am_bm
  exact hg_am_bm

/-- Exactness of the single-gcd denominator: for primitive pairs `z, z'`,
`gcd(|X₀|, |X₁|, |X₂|) = gcd(|det2 z z'|, |evalCubic c z₀ z₁|)`. -/
theorem gcd_rawX_eq_w1 (c : CubicCoeffs) {z z' : ℤ × ℤ}
    (hz : IsPrim2 z) (hz' : IsPrim2 z') :
    let X := rawX c z z'
    Nat.gcd X.1.natAbs (Nat.gcd X.2.1.natAbs X.2.2.natAbs) = w1Nat c z z' := by
  dsimp only [rawX, w1Nat]
  have hcop_z : Nat.Coprime z.1.natAbs z.2.natAbs := hz
  have hcop_zp : Nat.Coprime z'.1.natAbs z'.2.natAbs := hz'
  set D : ℤ := det2 z z'
  set F : ℤ := evalCubic c z.1 z.2
  set X2 : ℤ := rawX2 c z z'
  apply Nat.dvd_antisymm
  · set g : ℕ := Nat.gcd (D * z.1).natAbs (Nat.gcd (D * z.2).natAbs X2.natAbs)
    have hg_X0 : (g : ℤ) ∣ D * z.1 :=
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)).trans Int.natAbs_dvd_self
    have hg_12 : g ∣ Nat.gcd (D * z.2).natAbs X2.natAbs := Nat.gcd_dvd_right _ _
    have hg_X1 : (g : ℤ) ∣ D * z.2 :=
      (Int.natCast_dvd_natCast.mpr ( hg_12.trans (Nat.gcd_dvd_left _ _) )).trans Int.natAbs_dvd_self
    have hg_X2 : (g : ℤ) ∣ X2 :=
      (Int.natCast_dvd_natCast.mpr ( hg_12.trans (Nat.gcd_dvd_right _ _) )).trans Int.natAbs_dvd_self
    have hg_D : (g : ℤ) ∣ D :=
      int_dvd_of_coprime_pair hcop_z (by simpa [mul_comm] using hg_X0)
        (by simpa [mul_comm] using hg_X1)
    have hg_zp1_F : (g : ℤ) ∣ z'.2 * F := by
      have hid : z'.2 * F = z.2 * X2 - D * z.1 ^ 2 := by
        have := z1_mul_rawX2 c z z'; dsimp only [D, F, X2]; linarith
      rw [hid]
      exact dvd_sub (dvd_mul_of_dvd_right hg_X2 z.2) (dvd_mul_of_dvd_left hg_D _)
    have hg_zp0_F : (g : ℤ) ∣ z'.1 * F := by
      have hid : z'.1 * F = z.1 * X2 + D * (c.a1 * z.1 ^ 2 + c.a2 * z.1 * z.2 + c.a3 * z.2 ^ 2) := by
        have := z0_mul_rawX2 c z z'; dsimp only [D, F, X2]; linarith
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_right hg_X2 z.1) (dvd_mul_of_dvd_left hg_D _)
    have hg_F : (g : ℤ) ∣ F := int_dvd_of_coprime_pair hcop_zp hg_zp0_F hg_zp1_F
    exact Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hg_D) (Int.natAbs_dvd_natAbs.mpr hg_F)
  · set w1 : ℕ := Nat.gcd D.natAbs F.natAbs
    have hw_D : (w1 : ℤ) ∣ D :=
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)).trans Int.natAbs_dvd_self
    have hw_F : (w1 : ℤ) ∣ F :=
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans Int.natAbs_dvd_self
    have hw_X0 : w1 ∣ (D * z.1).natAbs :=
      Int.natAbs_dvd_natAbs.mpr (dvd_mul_of_dvd_left hw_D z.1)
    have hw_X1 : w1 ∣ (D * z.2).natAbs :=
      Int.natAbs_dvd_natAbs.mpr (dvd_mul_of_dvd_left hw_D z.2)
    have hw_z1_X2 : (w1 : ℤ) ∣ z.2 * X2 := by
      rw [z1_mul_rawX2]
      exact dvd_add (dvd_mul_of_dvd_left hw_D _) (dvd_mul_of_dvd_right hw_F _)
    have hw_z0_X2 : (w1 : ℤ) ∣ z.1 * X2 := by
      rw [z0_mul_rawX2]
      exact dvd_sub (dvd_mul_of_dvd_right hw_F _) (dvd_mul_of_dvd_left hw_D _)
    have hw_X2 : w1 ∣ X2.natAbs :=
      Int.natAbs_dvd_natAbs.mpr (int_dvd_of_coprime_pair hcop_z hw_z0_X2 hw_z1_X2)
    exact Nat.dvd_gcd hw_X0 (Nat.dvd_gcd hw_X1 hw_X2)

/-- Cremona involution symmetry of the gcd denominator `w₁`:
`gcd(|Δ(z, z')|, |f_c(z₀, z₁)|) = gcd(|Δ(z', z)|, |f_c(z'₀, z'₁)|)` for all primitive pairs `z, z'`. -/
theorem w1Nat_comm (c : CubicCoeffs) {z z' : ℤ × ℤ}
    (hz : IsPrim2 z) (hz' : IsPrim2 z') :
    w1Nat c z z' = w1Nat c z' z := by
  have hsymm : ∀ {u v : ℤ × ℤ}, IsPrim2 u → IsPrim2 v → w1Nat c u v ∣ w1Nat c v u := by
    intro u v hu hv
    set w : ℕ := w1Nat c u v
    have hw_D : (w : ℤ) ∣ det2 u v :=
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)).trans Int.natAbs_dvd_self
    have hw_Fu : (w : ℤ) ∣ evalCubic c u.1 u.2 :=
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans Int.natAbs_dvd_self
    have hdet_neg : det2 v u = -det2 u v := by unfold det2; ring
    have hw_D' : w ∣ (det2 v u).natAbs := by rw [hdet_neg, Int.natAbs_neg]; exact Nat.gcd_dvd_left _ _
    -- Express u_i^3 * f_c(v) - v_i^3 * f_c(u) as a polynomial multiple of det2 u v = v.1*u.2 - v.2*u.1!
    have hid1 : u.2 ^ 3 * evalCubic c v.1 v.2 - v.2 ^ 3 * evalCubic c u.1 u.2 =
        det2 u v * (v.1 ^ 2 * u.2 ^ 2 + v.1 * v.2 * u.1 * u.2 + v.2 ^ 2 * u.1 ^ 2 +
          c.a1 * v.2 * u.2 * (v.1 * u.2 + v.2 * u.1) + c.a2 * v.2 ^ 2 * u.2 ^ 2) := by
      unfold evalCubic det2; ring
    -- Clean polynomial identity for u.1^3 * evalCubic c v - v.1^3 * evalCubic c u:
    have hid0' : u.1 ^ 3 * evalCubic c v.1 v.2 - v.1 ^ 3 * evalCubic c u.1 u.2 =
        det2 u v * (-c.a1 * v.1 ^ 2 * u.1 ^ 2 - c.a2 * v.1 * u.1 * (v.1 * u.2 + v.2 * u.1) -
          c.a3 * (v.1 ^ 2 * u.2 ^ 2 + v.1 * v.2 * u.1 * u.2 + v.2 ^ 2 * u.1 ^ 2)) := by
      unfold evalCubic det2; ring
    have hw_u1_Fv : (w : ℤ) ∣ u.2 ^ 3 * evalCubic c v.1 v.2 := by
      have : u.2 ^ 3 * evalCubic c v.1 v.2 =
          v.2 ^ 3 * evalCubic c u.1 u.2 +
          det2 u v * (v.1 ^ 2 * u.2 ^ 2 + v.1 * v.2 * u.1 * u.2 + v.2 ^ 2 * u.1 ^ 2 +
            c.a1 * v.2 * u.2 * (v.1 * u.2 + v.2 * u.1) + c.a2 * v.2 ^ 2 * u.2 ^ 2) := by
        linarith [hid1]
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_right hw_Fu _) (dvd_mul_of_dvd_left hw_D _)
    have hw_u0_Fv : (w : ℤ) ∣ u.1 ^ 3 * evalCubic c v.1 v.2 := by
      have : u.1 ^ 3 * evalCubic c v.1 v.2 =
          v.1 ^ 3 * evalCubic c u.1 u.2 +
          det2 u v * (-c.a1 * v.1 ^ 2 * u.1 ^ 2 - c.a2 * v.1 * u.1 * (v.1 * u.2 + v.2 * u.1) -
            c.a3 * (v.1 ^ 2 * u.2 ^ 2 + v.1 * v.2 * u.1 * u.2 + v.2 ^ 2 * u.1 ^ 2)) := by
        linarith [hid0']
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_right hw_Fu _) (dvd_mul_of_dvd_left hw_D _)
    have hcop_u3 : Nat.Coprime (u.1 ^ 3).natAbs (u.2 ^ 3).natAbs := by
      rw [Int.natAbs_pow, Int.natAbs_pow]
      exact Nat.Coprime.pow 3 3 hu
    have hw_Fv : w ∣ (evalCubic c v.1 v.2).natAbs :=
      Int.natAbs_dvd_natAbs.mpr (int_dvd_of_coprime_pair hcop_u3 hw_u0_Fv hw_u1_Fv)
    exact Nat.dvd_gcd hw_D' hw_Fv
  exact Nat.dvd_antisymm (hsymm hz hz') (hsymm hz' hz)
/-! ### Canonical Normalization Lemmas and Exact Bijection `openPoints c B ≃ primPairPoints c B` -/

lemma isCanon2_canonNeg2 {y : ℤ × ℤ} (hy : IsCanon2 y) : IsCanon2 (canonNeg2 y) := by
  rcases y with ⟨y0, y1⟩
  unfold canonNeg2 IsCanon2 IsPrim2 at *
  dsimp at *
  split_ifs with h0
  · subst h0; exact hy
  · refine ⟨by simpa [Int.natAbs_neg] using hy.1, ?_⟩
    rcases hy.2 with hpos | ⟨hy0, _⟩
    · exact Or.inl hpos
    · exact (h0 hy0).elim

lemma canonNeg2_involutive {y : ℤ × ℤ} : canonNeg2 (canonNeg2 y) = y := by
  rcases y with ⟨y0, y1⟩
  unfold canonNeg2
  dsimp
  by_cases h0 : y0 = 0
  · subst h0; simp
  · simp [h0]

lemma height2_canonNeg2 (y : ℤ × ℤ) : height2 (canonNeg2 y) = height2 y := by
  rcases y with ⟨y0, y1⟩
  unfold canonNeg2 height2
  dsimp
  by_cases h0 : y0 = 0
  · subst h0; simp
  · simp [h0, Int.natAbs_neg]

lemma isCanon2_normalize2 {z : ℤ × ℤ} (hp : IsPrim2 z) : IsCanon2 (normalize2 z) := by
  unfold normalize2 IsCanon2 IsPrim2 at *
  split_ifs with hc
  · exact ⟨hp, hc⟩
  · refine ⟨by simpa [Int.natAbs_neg] using hp, ?_⟩
    push Not at hc
    by_cases hz1 : z.1 = 0
    · right; refine ⟨by simp [hz1], ?_⟩
      have hle : z.2 ≤ 0 := hc.2 hz1
      have hne : z.2 ≠ 0 := by
        intro hz2
        rw [hz1, hz2] at hp
        norm_num at hp
      omega
    · left
      have hle : z.1 ≤ 0 := hc.1
      omega

lemma normalize2_eq_self_of_isCanon2 {z : ℤ × ℤ} (hz : IsCanon2 z) : normalize2 z = z := by
  unfold normalize2
  exact ite_eq_left_of_eq_true _ _ (eq_true hz.2)

lemma isCanon3_normalize3 {x : ℤ × ℤ × ℤ} (hp : IsPrim3 x) : IsCanon3 (normalize3 x) := by
  rcases x with ⟨x0, x1, x2⟩
  unfold normalize3 IsCanon3 IsPrim3 at *
  dsimp at *
  split_ifs with hc
  · exact ⟨hp, hc⟩
  · refine ⟨by simpa [Int.natAbs_neg] using hp, ?_⟩
    push Not at hc
    dsimp
    by_cases hx3 : x2 = 0
    · right; refine ⟨by simp [hx3], ?_⟩
      by_cases hx2 : x1 = 0
      · right; refine ⟨by simp [hx2], ?_⟩
        have hle : x0 ≤ 0 := (hc.2 hx3).2 hx2
        have hne : x0 ≠ 0 := by
          intro hx1
          rw [hx1, hx2, hx3] at hp
          norm_num at hp
        omega
      · left
        have hle : x1 ≤ 0 := (hc.2 hx3).1
        omega
    · left
      have hle : x2 ≤ 0 := hc.1
      omega

lemma normalize3_eq_self_of_isCanon3 {x : ℤ × ℤ × ℤ} (hx : IsCanon3 x) : normalize3 x = x := by
  unfold normalize3
  exact ite_eq_left_of_eq_true _ _ (eq_true hx.2)

lemma normalize3_smul {x : ℤ × ℤ × ℤ} (hx : IsCanon3 x) {k : ℤ} (hk : k = 1 ∨ k = -1) :
    normalize3 (k * x.1, k * x.2.1, k * x.2.2) = x := by
  rcases hk with rfl | rfl
  · simpa using normalize3_eq_self_of_isCanon3 hx
  · simp only [neg_one_mul]
    unfold normalize3
    have hnot : ¬ (0 < -x.2.2 ∨ (-x.2.2 = 0 ∧ (0 < -x.2.1 ∨ (-x.2.1 = 0 ∧ 0 < -x.1)))) := by
      rcases hx.2 with h3 | ⟨h30, h2 | ⟨h20, h1⟩⟩ <;> omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    cases x with | mk x0 r => cases r with | mk x1 x2 => simp

lemma height3_normalize3 (x : ℤ × ℤ × ℤ) : height3 (normalize3 x) = height3 x := by
  unfold normalize3 height3
  split_ifs <;> simp [Int.natAbs_neg]

/-- Forward reconstruction map `(z, z') ↦ (x, y)` sending an off-diagonal primitive pair to a
canonical rational point on `U_c(ℚ)`, with `[x] = [rawX c z z']` and `[y] = [z'₀ : -z'₁]`
(`y = canonNeg2 z'`). -/
def toSurfacePair (c : CubicCoeffs) (p : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ × ℤ) × (ℤ × ℤ) :=
  let X := rawX c p.1 p.2
  let w : ℤ := w1Nat c p.1 p.2
  (normalize3 (X.1 / w, X.2.1 / w, X.2.2 / w), canonNeg2 p.2)

/-- Inverse projection map `(x, y) ↦ (z, z')` sending a canonical rational point on `U_c(ℚ)`
(`(x₀, x₁) ≠ (0, 0)`) to an off-diagonal pair of canonical primitive pairs. -/
def fromSurfacePair (q : (ℤ × ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let u : ℤ := Nat.gcd q.1.1.natAbs q.1.2.1.natAbs
  (normalize2 (q.1.1 / u, q.1.2.1 / u), canonNeg2 q.2)

lemma w1Nat_pos_of_det_ne_zero (c : CubicCoeffs) {z z' : ℤ × ℤ} (hd : det2 z z' ≠ 0) :
    0 < w1Nat c z z' :=
  Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hd)

lemma pairHeight_ge_mul_heights (c : CubicCoeffs) {z z' : ℤ × ℤ} (hd : det2 z z' ≠ 0) :
    height2 z * height2 z' ≤ pairHeight c z z' := by
  unfold pairHeight
  set w : ℕ := w1Nat c z z'
  have hw_pos : 0 < w := w1Nat_pos_of_det_ne_zero c hd
  have hw_dvd : w ∣ (det2 z z').natAbs := Nat.gcd_dvd_left _ _
  have hw_le_det : w ≤ (det2 z z').natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hw_dvd
  have hnum : w * (height2 z * height2 z') ≤
      max ((det2 z z').natAbs * height2 z) (rawX2 c z z').natAbs * height2 z' := by
    calc w * (height2 z * height2 z')
        = (w * height2 z) * height2 z' := by ring
      _ ≤ ((det2 z z').natAbs * height2 z) * height2 z' :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hw_le_det)
      _ ≤ max ((det2 z z').natAbs * height2 z) (rawX2 c z z').natAbs * height2 z' :=
          Nat.mul_le_mul_right _ (le_max_left _ _)
  exact (Nat.le_div_iff_mul_le hw_pos).mpr (by simpa [mul_comm] using hnum)

private lemma mem_pairSearchBox_of_height_le {c : CubicCoeffs} {p : (ℤ × ℤ) × (ℤ × ℤ)} {B : ℝ}
    (hz : IsCanon2 p.1) (hz' : IsCanon2 p.2) (hd : det2 p.1 p.2 ≠ 0)
    (hB : (pairHeight c p.1 p.2 : ℝ) ≤ B) :
    p ∈ pairSearchBox B := by
  have hz_pos : 1 ≤ height2 p.1 := height2_pos_of_isCanon2 hz
  have hz'_pos : 1 ≤ height2 p.2 := height2_pos_of_isCanon2 hz'
  have hB_nn : 0 ≤ B := le_trans (Nat.cast_nonneg _) hB
  have hN_B : max 0 B = B := max_eq_right hB_nn
  have hprod_le : height2 p.1 * height2 p.2 ≤ Nat.floor (max 0 B) := by
    rw [hN_B]
    exact le_trans (pairHeight_ge_mul_heights c hd) (Nat.le_floor hB)
  have hz_le : height2 p.1 ≤ Nat.floor (max 0 B) :=
    le_trans (Nat.le_mul_of_pos_right _ hz'_pos) hprod_le
  have hz'_le : height2 p.2 ≤ Nat.floor (max 0 B) :=
    le_trans (Nat.le_mul_of_pos_left _ hz_pos) hprod_le
  unfold pairSearchBox height2 at *
  simp only [mem_product, mem_Icc]
  have h1 : p.1.1.natAbs ≤ Nat.floor (max 0 B) := le_trans (le_max_left _ _) hz_le
  have h2 : p.1.2.natAbs ≤ Nat.floor (max 0 B) := le_trans (le_max_right _ _) hz_le
  have h3 : p.2.1.natAbs ≤ Nat.floor (max 0 B) := le_trans (le_max_left _ _) hz'_le
  have h4 : p.2.2.natAbs ≤ Nat.floor (max 0 B) := le_trans (le_max_right _ _) hz'_le
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

theorem mem_primPairPoints {c : CubicCoeffs} {B : ℝ} {p : (ℤ × ℤ) × (ℤ × ℤ)} :
    p ∈ primPairPoints c B ↔
      IsCanon2 p.1 ∧ IsCanon2 p.2 ∧ det2 p.1 p.2 ≠ 0 ∧ (pairHeight c p.1 p.2 : ℝ) ≤ B := by
  unfold primPairPoints
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_pairSearchBox_of_height_le h.1 h.2.1 h.2.2.1 h.2.2.2, h⟩⟩

private lemma div_w1_prim_and_height (c : CubicCoeffs) {z z' : ℤ × ℤ}
    (hz : IsPrim2 z) (hz' : IsPrim2 z') (hd : det2 z z' ≠ 0) :
    let X := rawX c z z'
    let w : ℤ := w1Nat c z z'
    let x := (X.1 / w, X.2.1 / w, X.2.2 / w)
    w * x.1 = X.1 ∧ w * x.2.1 = X.2.1 ∧ w * x.2.2 = X.2.2 ∧
      IsPrim3 x ∧ height3 x * height2 z' = pairHeight c z z' := by
  set X := rawX c z z'
  set wn : ℕ := w1Nat c z z'
  set w : ℤ := (wn : ℤ)
  have hwn_pos : 0 < wn := w1Nat_pos_of_det_ne_zero c hd
  have hw_pos : 0 < w := Int.natCast_pos.mpr hwn_pos
  have hgcd : Nat.gcd X.1.natAbs (Nat.gcd X.2.1.natAbs X.2.2.natAbs) = wn :=
    gcd_rawX_eq_w1 c hz hz'
  have hd0 : w ∣ X.1 :=
    (Int.natCast_dvd_natCast.mpr (hgcd ▸ Nat.gcd_dvd_left _ _)).trans Int.natAbs_dvd_self
  have hd12 : wn ∣ Nat.gcd X.2.1.natAbs X.2.2.natAbs := hgcd ▸ Nat.gcd_dvd_right _ _
  have hd1 : w ∣ X.2.1 :=
    (Int.natCast_dvd_natCast.mpr (hd12.trans (Nat.gcd_dvd_left _ _))).trans Int.natAbs_dvd_self
  have hd2 : w ∣ X.2.2 :=
    (Int.natCast_dvd_natCast.mpr (hd12.trans (Nat.gcd_dvd_right _ _))).trans Int.natAbs_dvd_self
  have hm0 : w * (X.1 / w) = X.1 := Int.mul_ediv_cancel' hd0
  have hm1 : w * (X.2.1 / w) = X.2.1 := Int.mul_ediv_cancel' hd1
  have hm2 : w * (X.2.2 / w) = X.2.2 := Int.mul_ediv_cancel' hd2
  have ha0 : X.1.natAbs = wn * (X.1 / w).natAbs := by
    conv_lhs => rw [← hm0, Int.natAbs_mul, Int.natAbs_natCast]
  have ha1 : X.2.1.natAbs = wn * (X.2.1 / w).natAbs := by
    conv_lhs => rw [← hm1, Int.natAbs_mul, Int.natAbs_natCast]
  have ha2 : X.2.2.natAbs = wn * (X.2.2 / w).natAbs := by
    conv_lhs => rw [← hm2, Int.natAbs_mul, Int.natAbs_natCast]
  have hprim : IsPrim3 (X.1 / w, X.2.1 / w, X.2.2 / w) := by
    unfold IsPrim3
    have hmul : wn * Nat.gcd (X.1 / w).natAbs (Nat.gcd (X.2.1 / w).natAbs (X.2.2 / w).natAbs) =
        wn * 1 := by
      rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← ha0, ← ha1, ← ha2, hgcd, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hwn_pos hmul
  have hht : height3 (X.1 / w, X.2.1 / w, X.2.2 / w) * height2 z' = pairHeight c z z' := by
    unfold pairHeight height3 height2
    have hmax_X : max X.1.natAbs (max X.2.1.natAbs X.2.2.natAbs) =
        max ((det2 z z').natAbs * max z.1.natAbs z.2.natAbs) (rawX2 c z z').natAbs := by
      dsimp only [X, rawX]
      rw [← max_assoc, Int.natAbs_mul, Int.natAbs_mul, ← Nat.mul_max_mul_left]
    have hmax_div : wn * max (X.1 / w).natAbs (max (X.2.1 / w).natAbs (X.2.2 / w).natAbs) =
        max X.1.natAbs (max X.2.1.natAbs X.2.2.natAbs) := by
      rw [ha0, ha1, ha2, Nat.mul_max_mul_left, Nat.mul_max_mul_left]
    have hnum_eq : max ((det2 z z').natAbs * max z.1.natAbs z.2.natAbs) (rawX2 c z z').natAbs *
          max z'.1.natAbs z'.2.natAbs =
        (height3 (X.1 / w, X.2.1 / w, X.2.2 / w) * max z'.1.natAbs z'.2.natAbs) * wn := by
      unfold height3
      rw [← hmax_X, ← hmax_div]
      ring
    rw [hnum_eq, Nat.mul_div_cancel _ hwn_pos]
    rfl
  exact ⟨hm0, hm1, hm2, hprim, hht⟩

theorem toSurfacePair_mem_openPoints {c : CubicCoeffs} (hc : NoRatRoot c) {B : ℝ}
    {p : (ℤ × ℤ) × (ℤ × ℤ)} (hp : p ∈ primPairPoints c B) :
    toSurfacePair c p ∈ openPoints c B := by
  rw [mem_primPairPoints] at hp
  rcases hp with ⟨hz, hz', hd, hB⟩
  rw [mem_openPoints]
  rcases div_w1_prim_and_height c hz.1 hz'.1 hd with ⟨hm0, hm1, hm2, hprim, hht⟩
  set X := rawX c p.1 p.2
  set wn : ℕ := w1Nat c p.1 p.2
  set w : ℤ := (wn : ℤ)
  set x_div := (X.1 / w, X.2.1 / w, X.2.2 / w)
  have hwn_pos : 0 < wn := w1Nat_pos_of_det_ne_zero c hd
  have hw_ne : w ≠ 0 := Nat.cast_ne_zero.mpr hwn_pos.ne'
  have hx_canon : IsCanon3 (toSurfacePair c p).1 := isCanon3_normalize3 hprim
  have hy_canon : IsCanon2 (toSurfacePair c p).2 := isCanon2_canonNeg2 hz'
  have hsurf : OnSurface c (toSurfacePair c p).1 (toSurfacePair c p).2 := by
    -- Check on rawX first: canonNeg2 z' has (y0, y1) = (z'0, -z'1) or -(z'0, -z'1)
    have hraw_surf : (canonNeg2 p.2).1 * Q0 X + (canonNeg2 p.2).2 * Q1 c X = 0 := by
      rw [rawQ0_eq, rawQ1_eq]
      unfold canonNeg2
      split_ifs with h0
      · simp [h0]
      · ring
    have hQ0_scale : w ^ 2 * Q0 x_div = Q0 X := by
      calc w ^ 2 * Q0 x_div
          = (w * x_div.2.1) * (w * x_div.2.2) - (w * x_div.1) ^ 2 := by unfold Q0; ring
        _ = Q0 X := by rw [hm0, hm1, hm2]; rfl
    have hQ1_scale : w ^ 2 * Q1 c x_div = Q1 c X := by
      calc w ^ 2 * Q1 c x_div
          = (w * x_div.1) * (w * x_div.2.2) + c.a1 * (w * x_div.1) ^ 2 +
              c.a2 * (w * x_div.1) * (w * x_div.2.1) + c.a3 * (w * x_div.2.1) ^ 2 := by
            unfold Q1; ring
        _ = Q1 c X := by rw [hm0, hm1, hm2]; rfl
    have hdiv_surf : (canonNeg2 p.2).1 * Q0 x_div + (canonNeg2 p.2).2 * Q1 c x_div = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hw_ne)
      calc w ^ 2 * ((canonNeg2 p.2).1 * Q0 x_div + (canonNeg2 p.2).2 * Q1 c x_div)
          = (canonNeg2 p.2).1 * (w ^ 2 * Q0 x_div) + (canonNeg2 p.2).2 * (w ^ 2 * Q1 c x_div) := by
            ring
        _ = w ^ 2 * 0 := by rw [hQ0_scale, hQ1_scale, hraw_surf, mul_zero]
    unfold toSurfacePair OnSurface normalize3 Q0 Q1 at *
    dsimp only at *
    split_ifs <;> [exact hdiv_surf; (convert hdiv_surf using 1; ring)]
  have hoff : OffExceptional c (toSurfacePair c p).1 (toSurfacePair c p).2 := by
    rw [offLines_iff_ne_zero hc hy_canon]
    have hz_nz : p.1.1 ≠ 0 ∨ p.1.2 ≠ 0 := by
      rcases hz.2 with h1 | ⟨_, h2⟩
      · exact Or.inl h1.ne'
      · exact Or.inr h2.ne'
    have hX_nz : x_div.1 ≠ 0 ∨ x_div.2.1 ≠ 0 := by
      rcases hz_nz with h1 | h2
      · left; intro h0
        have : X.1 = 0 := by rw [← hm0, h0, mul_zero]
        exact mul_ne_zero hd h1 this
      · right; intro h0
        have : X.2.1 = 0 := by rw [← hm1, h0, mul_zero]
        exact mul_ne_zero hd h2 this
    unfold toSurfacePair normalize3
    dsimp only
    split_ifs
    · exact hX_nz
    · rcases hX_nz with h1 | h2
      · exact Or.inl (neg_ne_zero.mpr h1)
      · exact Or.inr (neg_ne_zero.mpr h2)
  have hbiproj : (biprojHeight (toSurfacePair c p) : ℝ) ≤ B := by
    have heq_ht : biprojHeight (toSurfacePair c p) = pairHeight c p.1 p.2 := by
      unfold biprojHeight toSurfacePair
      dsimp only
      rw [height3_normalize3, height2_canonNeg2, hht]
    rw [heq_ht]; exact hB
  exact ⟨hx_canon, hy_canon, hsurf, hoff, hbiproj⟩
lemma normalize2_smul {z : ℤ × ℤ} (hz : IsCanon2 z) {k : ℤ} (hk : k ≠ 0) :
    normalize2 (k * z.1, k * z.2) = (k.natAbs * z.1, k.natAbs * z.2) ∨ False := by
  left
  by_cases hpos : 0 < k
  · have hka : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hpos.le
    rw [hka]
    unfold normalize2
    have hcond : 0 < k * z.1 ∨ (k * z.1 = 0 ∧ 0 < k * z.2) := by
      rcases hz.2 with h1 | ⟨h10, h2⟩
      · exact Or.inl (mul_pos hpos h1)
      · exact Or.inr ⟨by rw [h10, mul_zero], mul_pos hpos h2⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
  · have hneg : k < 0 := lt_of_le_of_ne (not_lt.mp hpos) hk
    have hka : (k.natAbs : ℤ) = -k := by
      have := Int.ofNat_natAbs_of_nonpos hneg.le
      exact this
    rw [hka]
    unfold normalize2
    have hnot : ¬ (0 < k * z.1 ∨ (k * z.1 = 0 ∧ 0 < k * z.2)) := by
      rcases hz.2 with h1 | ⟨h10, h2⟩
      · intro h; rcases h with h | ⟨h0, _⟩
        · linarith [mul_neg_of_neg_of_pos hneg h1]
        · exact (mul_ne_zero hk h1.ne') h0
      · intro h; rcases h with h | ⟨_, h2'⟩
        · rw [h10, mul_zero] at h; omega
        · linarith [mul_neg_of_neg_of_pos hneg h2]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    simp [neg_mul]

lemma fromSurfacePair_toSurfacePair (c : CubicCoeffs) {p : (ℤ × ℤ) × (ℤ × ℤ)}
    (hz : IsCanon2 p.1) (hd : det2 p.1 p.2 ≠ 0) :
    fromSurfacePair (toSurfacePair c p) = p := by
  unfold fromSurfacePair toSurfacePair
  dsimp only
  rw [canonNeg2_involutive]
  set X := rawX c p.1 p.2
  set wn : ℕ := w1Nat c p.1 p.2
  set w : ℤ := (wn : ℤ)
  have hwn_pos : 0 < wn := w1Nat_pos_of_det_ne_zero c hd
  have hw_dvd_D : w ∣ det2 p.1 p.2 :=
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)).trans Int.natAbs_dvd_self
  obtain ⟨m, hm⟩ := hw_dvd_D
  have hm_ne : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hm; exact hd hm
  have hw_ne : w ≠ 0 := Nat.cast_ne_zero.mpr hwn_pos.ne'
  have hx0_div : X.1 / w = m * p.1.1 := by
    dsimp only [X, rawX]
    rw [hm, mul_assoc, Int.mul_ediv_cancel_left _ hw_ne]
  have hx1_div : X.2.1 / w = m * p.1.2 := by
    dsimp only [X, rawX]
    rw [hm, mul_assoc, Int.mul_ediv_cancel_left _ hw_ne]
  -- Under normalize3, the first two coordinates become ε * m * p.1.1 and ε * m * p.1.2 for ε ∈ {1, -1}
  set N3 := normalize3 (X.1 / w, X.2.1 / w, X.2.2 / w)
  have hN3_eps : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ N3.1 = (ε * m) * p.1.1 ∧ N3.2.1 = (ε * m) * p.1.2 := by
    dsimp only [N3]; unfold normalize3
    split_ifs
    · exact ⟨1, Or.inl rfl, by simp [hx0_div], by simp [hx1_div]⟩
    · exact ⟨-1, Or.inr rfl, by simp [hx0_div, neg_mul], by simp [hx1_div, neg_mul]⟩
  rcases hN3_eps with ⟨ε, hε, hN0, hN1⟩
  set k : ℤ := ε * m
  have hk_ne : k ≠ 0 := by
    rcases hε with rfl | rfl <;> simp [k, hm_ne]
  have hgcd_k : Nat.gcd N3.1.natAbs N3.2.1.natAbs = k.natAbs := by
    have hN0' : N3.1.natAbs = k.natAbs * p.1.1.natAbs := by
      have : N3.1 = k * p.1.1 := hN0
      rw [this, Int.natAbs_mul]
    have hN1' : N3.2.1.natAbs = k.natAbs * p.1.2.natAbs := by
      have : N3.2.1 = k * p.1.2 := hN1
      rw [this, Int.natAbs_mul]
    rw [hN0', hN1', Nat.gcd_mul_left, hz.1, mul_one]
  rw [hgcd_k]
  have hka_ne : (k.natAbs : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_pos.mpr hk_ne).ne'
  rcases le_or_gt 0 k with hk_nn | hk_neg
  · have hka : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk_nn
    have h0 : N3.1 / (k.natAbs : ℤ) = p.1.1 := by rw [hN0, hka, Int.mul_ediv_cancel_left _ hk_ne]
    have h1 : N3.2.1 / (k.natAbs : ℤ) = p.1.2 := by rw [hN1, hka, Int.mul_ediv_cancel_left _ hk_ne]
    rw [h0, h1, normalize2_eq_self_of_isCanon2 hz]
  · have hka : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos hk_neg.le
    have h0 : N3.1 / (k.natAbs : ℤ) = -1 * p.1.1 := by
      have : N3.1 = (k.natAbs : ℤ) * (-1 * p.1.1) := by rw [hN0, hka]; ring
      rw [this, Int.mul_ediv_cancel_left _ hka_ne]
    have h1 : N3.2.1 / (k.natAbs : ℤ) = -1 * p.1.2 := by
      have : N3.2.1 = (k.natAbs : ℤ) * (-1 * p.1.2) := by rw [hN1, hka]; ring
      rw [this, Int.mul_ediv_cancel_left _ hka_ne]
    rw [h0, h1]
    rcases normalize2_smul hz (by norm_num : (-1 : ℤ) ≠ 0) with hnorm | hfalse
    · simp only [Int.natAbs_neg, Int.natAbs_one, Nat.cast_one, one_mul] at hnorm
      rw [hnorm]
    · exact hfalse.elim

theorem fromSurfacePair_mem_primPairPoints_and_inv {c : CubicCoeffs} (hc : NoRatRoot c) {B : ℝ}
    {q : (ℤ × ℤ × ℤ) × (ℤ × ℤ)} (hq : q ∈ openPoints c B) :
    fromSurfacePair q ∈ primPairPoints c B ∧ toSurfacePair c (fromSurfacePair q) = q := by
  rw [mem_openPoints] at hq
  rcases hq with ⟨hx, hy, hsurf, hoff, hB⟩
  have hnz : q.1.1 ≠ 0 ∨ q.1.2.1 ≠ 0 := (offLines_iff_ne_zero hc hy).mp hoff
  set un : ℕ := Nat.gcd q.1.1.natAbs q.1.2.1.natAbs
  set u : ℤ := (un : ℤ)
  have hun_pos : 0 < un := by
    rcases hnz with h0 | h1
    · exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr h0)
    · exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr h1)
  have hu_pos : 0 < u := Int.natCast_pos.mpr hun_pos
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have hd0 : u ∣ q.1.1 :=
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)).trans Int.natAbs_dvd_self
  have hd1 : u ∣ q.1.2.1 :=
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans Int.natAbs_dvd_self
  set z_raw : ℤ × ℤ := (q.1.1 / u, q.1.2.1 / u)
  have hm0 : u * z_raw.1 = q.1.1 := Int.mul_ediv_cancel' hd0
  have hm1 : u * z_raw.2 = q.1.2.1 := Int.mul_ediv_cancel' hd1
  have hprim_zr : IsPrim2 z_raw := by
    unfold IsPrim2
    have ha0 : q.1.1.natAbs = un * z_raw.1.natAbs := by
      conv_lhs => rw [← hm0, Int.natAbs_mul, Int.natAbs_natCast]
    have ha1 : q.1.2.1.natAbs = un * z_raw.2.natAbs := by
      conv_lhs => rw [← hm1, Int.natAbs_mul, Int.natAbs_natCast]
    have hmul : un * Nat.gcd z_raw.1.natAbs z_raw.2.natAbs = un * 1 := by
      rw [← Nat.gcd_mul_left, ← ha0, ← ha1, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hun_pos hmul
  set z := normalize2 z_raw
  set z' := canonNeg2 q.2
  have hz_canon : IsCanon2 z := isCanon2_normalize2 hprim_zr
  have hz'_canon : IsCanon2 z' := isCanon2_canonNeg2 hy
  -- Signs linking z_raw = s1 * z and (q.2.1, -q.2.2) = s2 * z'
  have hs1 : ∃ s1 : ℤ, (s1 = 1 ∨ s1 = -1) ∧ z_raw.1 = s1 * z.1 ∧ z_raw.2 = s1 * z.2 := by
    dsimp only [z]; unfold normalize2
    split_ifs
    · exact ⟨1, Or.inl rfl, by simp, by simp⟩
    · exact ⟨-1, Or.inr rfl, by simp, by simp⟩
  have hs2 : ∃ s2 : ℤ, (s2 = 1 ∨ s2 = -1) ∧ q.2.1 = s2 * z'.1 ∧ -q.2.2 = s2 * z'.2 := by
    dsimp only [z']; unfold canonNeg2
    split_ifs with h0
    · exact ⟨-1, Or.inr rfl, by simp [h0], by simp⟩
    · exact ⟨1, Or.inl rfl, by simp, by simp⟩
  rcases hs1 with ⟨s1, hs1_pm, hzr0, hzr1⟩
  rcases hs2 with ⟨s2, hs2_pm, hy0_eq, hy1_eq⟩
  have hs1_sq : s1 ^ 2 = 1 := by rcases hs1_pm with rfl | rfl <;> norm_num
  have hs2_sq : s2 ^ 2 = 1 := by rcases hs2_pm with rfl | rfl <;> norm_num
  have hq0_eq : q.1.1 = (u * s1) * z.1 := by rw [← hm0, hzr0]; ring
  have hq1_eq : q.1.2.1 = (u * s1) * z.2 := by rw [← hm1, hzr1]; ring
  -- Expand OnSurface: q.2.1 * Q0 q.1 + q.2.2 * Q1 c q.1 = 0
  have hlin_x2 : u * (s1 * s2) * det2 z z' * q.1.2.2 =
      u ^ 2 * s2 * rawX2 c z z' := by
    have hs : q.2.1 * (q.1.2.1 * q.1.2.2 - q.1.1 ^ 2) +
        q.2.2 * (q.1.1 * q.1.2.2 + c.a1 * q.1.1 ^ 2 +
          c.a2 * q.1.1 * q.1.2.1 + c.a3 * q.1.2.1 ^ 2) = 0 := hsurf
    have hy2_eq : q.2.2 = -s2 * z'.2 := by linarith [hy1_eq]
    rw [hq0_eq, hq1_eq, hy0_eq, hy2_eq] at hs
    have hrew : s2 * z'.1 * (u * s1 * z.2 * q.1.2.2 - (u * s1 * z.1) ^ 2) +
        (-s2 * z'.2) * (u * s1 * z.1 * q.1.2.2 + c.a1 * (u * s1 * z.1) ^ 2 +
          c.a2 * (u * s1 * z.1) * (u * s1 * z.2) + c.a3 * (u * s1 * z.2) ^ 2) =
        u * (s1 * s2) * det2 z z' * q.1.2.2 - u ^ 2 * s1 ^ 2 * s2 * rawX2 c z z' := by
      unfold det2 rawX2; ring
    rw [hrew, hs1_sq, mul_one] at hs
    linarith
  have hlin_cancel : (s1 * s2) * det2 z z' * q.1.2.2 = u * s2 * rawX2 c z z' := by
    apply mul_left_cancel₀ hu_ne
    linarith [hlin_x2]
  have hs2_ne : s2 ≠ 0 := by rcases hs2_pm with rfl | rfl <;> norm_num
  have hlin_clean : s1 * det2 z z' * q.1.2.2 = u * rawX2 c z z' := by
    apply mul_left_cancel₀ hs2_ne
    calc s2 * (s1 * det2 z z' * q.1.2.2) = (s1 * s2) * det2 z z' * q.1.2.2 := by ring
      _ = s2 * (u * rawX2 c z z') := by rw [hlin_cancel]; ring
  have hd_ne : det2 z z' ≠ 0 := by
    intro hd0_det
    rw [hd0_det, mul_zero, zero_mul] at hlin_clean
    have hX2_0 : rawX2 c z z' = 0 := (mul_eq_zero.mp hlin_clean.symm).resolve_left hu_ne
    have hz1_F : z'.2 * evalCubic c z.1 z.2 = 0 := by
      have := z1_mul_rawX2 c z z'; rw [hX2_0, hd0_det] at this; linarith
    have hz0_F : z'.1 * evalCubic c z.1 z.2 = 0 := by
      have := z0_mul_rawX2 c z z'; rw [hX2_0, hd0_det] at this; linarith
    have hz_nz' : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
      rcases hz_canon.2 with h1 | ⟨_, h2⟩
      · exact Or.inl h1.ne'
      · exact Or.inr h2.ne'
    have hF_ne : evalCubic c z.1 z.2 ≠ 0 := hc z.1 z.2 hz_nz'
    have hzp0 : z'.1 = 0 := (mul_eq_zero.mp hz0_F).resolve_right hF_ne
    have hzp1 : z'.2 = 0 := (mul_eq_zero.mp hz1_F).resolve_right hF_ne
    rcases hz'_canon.2 with h1 | ⟨_, h2⟩ <;> omega
  -- Now compare q.1 with rawX c z z' / w1Nat c z z'!
  -- Notice det2 z z' * q.1 = (s1 * u) * rawX c z z'!!
  have hprop0 : det2 z z' * q.1.1 = (s1 * u) * (rawX c z z').1 := by
    dsimp only [rawX]; rw [hq0_eq]; ring
  have hprop1 : det2 z z' * q.1.2.1 = (s1 * u) * (rawX c z z').2.1 := by
    dsimp only [rawX]; rw [hq1_eq]; ring
  have hprop2 : det2 z z' * q.1.2.2 = (s1 * u) * (rawX c z z').2.2 := by
    dsimp only [rawX]
    calc det2 z z' * q.1.2.2 = s1 ^ 2 * det2 z z' * q.1.2.2 := by rw [hs1_sq, one_mul]
      _ = s1 * (s1 * det2 z z' * q.1.2.2) := by ring
      _ = s1 * (u * rawX2 c z z') := by rw [hlin_clean]
      _ = (s1 * u) * rawX2 c z z' := by ring
  -- Take gcd of natAbs on both sides!
  have hdet_eq_uw : (det2 z z').natAbs = un * w1Nat c z z' := by
    have hg_lhs : Nat.gcd (det2 z z' * q.1.1).natAbs
        (Nat.gcd (det2 z z' * q.1.2.1).natAbs (det2 z z' * q.1.2.2).natAbs) =
        (det2 z z').natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul,
        Nat.gcd_mul_left, Nat.gcd_mul_left, hx.1, mul_one]
    have hs1u_abs : (s1 * u).natAbs = un := by
      rw [Int.natAbs_mul]
      have hs1_abs : s1.natAbs = 1 := by rcases hs1_pm with rfl | rfl <;> rfl
      rw [hs1_abs, one_mul, Int.natAbs_natCast]
    have hg_rhs : Nat.gcd ((s1 * u) * (rawX c z z').1).natAbs
        (Nat.gcd ((s1 * u) * (rawX c z z').2.1).natAbs ((s1 * u) * (rawX c z z').2.2).natAbs) =
        un * w1Nat c z z' := by
      have ha : ((s1 * u) * (rawX c z z').1).natAbs = un * (rawX c z z').1.natAbs := by
        rw [Int.natAbs_mul, hs1u_abs]
      have hb : ((s1 * u) * (rawX c z z').2.1).natAbs = un * (rawX c z z').2.1.natAbs := by
        rw [Int.natAbs_mul, hs1u_abs]
      have hc' : ((s1 * u) * (rawX c z z').2.2).natAbs = un * (rawX c z z').2.2.natAbs := by
        rw [Int.natAbs_mul, hs1u_abs]
      rw [ha, hb, hc', Nat.gcd_mul_left, Nat.gcd_mul_left, gcd_rawX_eq_w1 c hz_canon.1 hz'_canon.1]
    rw [← hg_lhs, hprop0, hprop1, hprop2, hg_rhs]
  -- Hence det2 z z' = ε_d * u * w1Nat c z z' for some ε_d ∈ {1, -1}!
  set wn : ℕ := w1Nat c z z'
  set w : ℤ := (wn : ℤ)
  rcases Int.natAbs_eq (det2 z z') with hdet_pos | hdet_neg
  · -- det2 z z' = u * w
    have hdet_uw : det2 z z' = u * w := by
      rw [hdet_pos, hdet_eq_uw]; push_cast; rfl
    rcases div_w1_prim_and_height c hz_canon.1 hz'_canon.1 hd_ne with ⟨hw0, hw1, hw2, _, hht⟩
    have hq_eq_s1 : q.1 = (s1 * ((rawX c z z').1 / w), s1 * ((rawX c z z').2.1 / w),
        s1 * ((rawX c z z').2.2 / w)) := by
      have h0 : q.1.1 = s1 * ((rawX c z z').1 / w) := by
        apply mul_left_cancel₀ hd_ne
        calc det2 z z' * q.1.1 = (s1 * u) * (w * ((rawX c z z').1 / w)) := by rw [hw0, hprop0]
          _ = det2 z z' * (s1 * ((rawX c z z').1 / w)) := by rw [hdet_uw]; ring
      have h1 : q.1.2.1 = s1 * ((rawX c z z').2.1 / w) := by
        apply mul_left_cancel₀ hd_ne
        calc det2 z z' * q.1.2.1 = (s1 * u) * (w * ((rawX c z z').2.1 / w)) := by rw [hw1, hprop1]
          _ = det2 z z' * (s1 * ((rawX c z z').2.1 / w)) := by rw [hdet_uw]; ring
      have h2 : q.1.2.2 = s1 * ((rawX c z z').2.2 / w) := by
        apply mul_left_cancel₀ hd_ne
        calc det2 z z' * q.1.2.2 = (s1 * u) * (w * ((rawX c z z').2.2 / w)) := by rw [hw2, hprop2]
          _ = det2 z z' * (s1 * ((rawX c z z').2.2 / w)) := by rw [hdet_uw]; ring
      cases q1 : q.1 with | mk a r => cases r with | mk b cc =>
        rw [q1] at h0 h1 h2; dsimp at h0 h1 h2; rw [h0, h1, h2]
    have hnorm_back : normalize3 ((rawX c z z').1 / w, (rawX c z z').2.1 / w,
        (rawX c z z').2.2 / w) = q.1 := by
      have hinv_s1 : ((rawX c z z').1 / w, (rawX c z z').2.1 / w, (rawX c z z').2.2 / w) =
          (s1 * q.1.1, s1 * q.1.2.1, s1 * q.1.2.2) := by
        conv_rhs => rw [hq_eq_s1]
        have : ∀ t : ℤ, s1 * (s1 * t) = t := fun t => by
          calc s1 * (s1 * t) = s1 ^ 2 * t := by ring
            _ = t := by rw [hs1_sq, one_mul]
        simp [this]
      rw [hinv_s1]
      exact normalize3_smul hx hs1_pm
    have hinv_eq : toSurfacePair c (fromSurfacePair q) = q := by
      change (normalize3 ((rawX c z z').1 / w, (rawX c z z').2.1 / w, (rawX c z z').2.2 / w),
        canonNeg2 z') = q
      rw [hnorm_back, canonNeg2_involutive]
    have hht_eq : pairHeight c z z' = biprojHeight q := by
      rw [← hht, ← height3_normalize3 ((rawX c z z').1 / w, _, _), hnorm_back]
      dsimp only [z', biprojHeight]
      rw [height2_canonNeg2]
    refine ⟨mem_primPairPoints.mpr ⟨hz_canon, hz'_canon, hd_ne, ?_⟩, hinv_eq⟩
    change (pairHeight c z z' : ℝ) ≤ B
    rw [hht_eq]; exact hB
  · -- det2 z z' = -(u * w)
    have hdet_uw : det2 z z' = -(u * w) := by
      rw [hdet_neg, hdet_eq_uw]; push_cast; ring
    rcases div_w1_prim_and_height c hz_canon.1 hz'_canon.1 hd_ne with ⟨hw0, hw1, hw2, _, hht⟩
    set s1' : ℤ := -s1
    have hs1'_pm : s1' = 1 ∨ s1' = -1 := by
      rcases hs1_pm with h | h <;> [right; left] <;> simp [s1', h]
    have hs1'_sq : s1' ^ 2 = 1 := by rcases hs1'_pm with h | h <;> rw [h] <;> norm_num
    have hq_eq_s1 : q.1 = (s1' * ((rawX c z z').1 / w), s1' * ((rawX c z z').2.1 / w),
        s1' * ((rawX c z z').2.2 / w)) := by
      have h0 : q.1.1 = s1' * ((rawX c z z').1 / w) := by
        apply mul_left_cancel₀ hd_ne
        calc det2 z z' * q.1.1 = (s1 * u) * (w * ((rawX c z z').1 / w)) := by rw [hw0, hprop0]
          _ = det2 z z' * (s1' * ((rawX c z z').1 / w)) := by rw [hdet_uw]; dsimp [s1']; ring
      have h1 : q.1.2.1 = s1' * ((rawX c z z').2.1 / w) := by
        apply mul_left_cancel₀ hd_ne
        calc det2 z z' * q.1.2.1 = (s1 * u) * (w * ((rawX c z z').2.1 / w)) := by rw [hw1, hprop1]
          _ = det2 z z' * (s1' * ((rawX c z z').2.1 / w)) := by rw [hdet_uw]; dsimp [s1']; ring
      have h2 : q.1.2.2 = s1' * ((rawX c z z').2.2 / w) := by
        apply mul_left_cancel₀ hd_ne
        calc det2 z z' * q.1.2.2 = (s1 * u) * (w * ((rawX c z z').2.2 / w)) := by rw [hw2, hprop2]
          _ = det2 z z' * (s1' * ((rawX c z z').2.2 / w)) := by rw [hdet_uw]; dsimp [s1']; ring
      cases q1 : q.1 with | mk a r => cases r with | mk b cc =>
        rw [q1] at h0 h1 h2; dsimp at h0 h1 h2; rw [h0, h1, h2]
    have hnorm_back : normalize3 ((rawX c z z').1 / w, (rawX c z z').2.1 / w,
        (rawX c z z').2.2 / w) = q.1 := by
      have hinv_s1 : ((rawX c z z').1 / w, (rawX c z z').2.1 / w, (rawX c z z').2.2 / w) =
          (s1' * q.1.1, s1' * q.1.2.1, s1' * q.1.2.2) := by
        conv_rhs => rw [hq_eq_s1]
        have : ∀ t : ℤ, s1' * (s1' * t) = t := fun t => by
          calc s1' * (s1' * t) = s1' ^ 2 * t := by ring
            _ = t := by rw [hs1'_sq, one_mul]
        simp [this]
      rw [hinv_s1]
      exact normalize3_smul hx hs1'_pm
    have hinv_eq : toSurfacePair c (fromSurfacePair q) = q := by
      change (normalize3 ((rawX c z z').1 / w, (rawX c z z').2.1 / w, (rawX c z z').2.2 / w),
        canonNeg2 z') = q
      rw [hnorm_back, canonNeg2_involutive]
    have hht_eq : pairHeight c z z' = biprojHeight q := by
      rw [← hht, ← height3_normalize3 ((rawX c z z').1 / w, _, _), hnorm_back]
      dsimp only [z', biprojHeight]
      rw [height2_canonNeg2]
    refine ⟨mem_primPairPoints.mpr ⟨hz_canon, hz'_canon, hd_ne, ?_⟩, hinv_eq⟩
    change (pairHeight c z z' : ℝ) ≤ B
    rw [hht_eq]; exact hB

/-- **Exact Bijection Theorem**: For every non-split `(1, 3)` quintic del Pezzo surface `S_c`
(`NoRatRoot c`) and every height bound `B : ℝ`, `#(openPoints c B) = #(primPairPoints c B)`. -/
theorem card_openPoints_eq_card_primPairs {c : CubicCoeffs} (hc : NoRatRoot c) (B : ℝ) :
    #(openPoints c B) = #(primPairPoints c B) := by
  symm
  refine Finset.card_bij (fun p _ => toSurfacePair c p)
    (fun p hp => toSurfacePair_mem_openPoints hc hp)
    (fun p₁ hp₁ p₂ hp₂ heq => ?_)
    (fun q hq => ?_)
  · have h1 := mem_primPairPoints.mp hp₁
    have h2 := mem_primPairPoints.mp hp₂
    calc p₁ = fromSurfacePair (toSurfacePair c p₁) :=
          (fromSurfacePair_toSurfacePair c h1.1 h1.2.2.1).symm
      _ = fromSurfacePair (toSurfacePair c p₂) := by rw [heq]
      _ = p₂ := fromSurfacePair_toSurfacePair c h2.1 h2.2.2.1
  · rcases fromSurfacePair_mem_primPairPoints_and_inv hc hq with ⟨hmem, hinv⟩
    exact ⟨fromSurfacePair q, hmem, hinv⟩

/-- **Two-Chamber Partition Theorem**: `#(openPoints c B) = #(chamberOne c B) + #(chamberTwo c B)`. -/
theorem card_openPoints_eq_add_chambers {c : CubicCoeffs} (hc : NoRatRoot c) (B : ℝ) :
    #(openPoints c B) = #(chamberOne c B) + #(chamberTwo c B) := by
  rw [card_openPoints_eq_card_primPairs hc B]
  unfold chamberOne chamberTwo
  have hnot : (primPairPoints c B).filter (fun p => ¬ height2 p.1 ≤ height2 p.2) =
      (primPairPoints c B).filter (fun p => height2 p.2 < height2 p.1) := by
    ext p; simp [not_le]
  rw [← hnot, Finset.card_filter_add_card_filter_not]

end QuinticDelPezzoOneThreeManin
