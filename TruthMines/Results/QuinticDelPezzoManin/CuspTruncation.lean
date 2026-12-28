module

public import Mathlib.Data.Nat.Log
public import TruthMines.Results.QuinticDelPezzoManin.PadicDensity
public import TruthMines.Results.QuinticDelPezzoManin.Torsor

/-!
# Dyadic Cusp, Chamber-Sliver, and Polytope-Boundary Truncation on the Integral Descent Space

This module bridges the discrete chamber point sets `chamberPoints d B k` (`Torsor.lean`) with the
normalized three-dimensional real chamber cones `Cone3D k d posSign \ Cone3DBad k d posSign W T2`
(`RealDensity.lean`) fibered over the five-vertex outer exceptional-divisor pyramid
`IsOuterPolytope B T3` (`vol(𝒬) = 1 / 24 = α(S_d)`).

Using the eleven exact degree-1 and degree-2 Plücker syzygies on the integral descent coordinates,
7-parameter dyadic bucketing (`dyadic_lp_pg0`, bucketing the seven positive size parameters
`(u₀, w₀, w₁, w₂, |m₀|, |m₁|, |m₂|)` on the 6-parameter descent space `(w₁, w₂, m₀, u₀, s₁, s₂)` so
both the divisor scales and the three quadratic-deviation moduli `|m_i|` are tracked simultaneously),
fixed-`d` submultiplicativity of `ν_d(m)`, 1-interval and 2-interval quadratic arithmetic-progression
bounds, and `S₃` Weyl symmetry (`swap01`, `swap02`), we establish for each fixed non-square `d`:
1. `card_torsor_div_le`: `g₀^(-1/6)` divisibility decay (uniform in `X ≥ 1` and `g₀ ≥ 1` for fixed `d`)
   `#{t : IsTorsorTuple d t ∧ chamberHeight k t ≤ X ∧ g₀ ∣ |t.m₀|} ≤ C_d ν_d(g₀) g₀^(-1/6) X (log X + 2)^7`
   (controlling the `k₀ > T₀` Möbius tail in `LatticeSieve.lean`);
2. `card_chamberPoints_sub_goodChamberPoints_le`: quantitative `O_d(B (log B)² log log B)` bound on
   all descent tuples lying in the archimedean cusp, near-diagonal chamber slivers, or outside the
   `T₃`-shaved outer polytope `IsOuterPolytope B (shaveT3 B)`.
-/

open Finset Real
open scoped Classical

@[expose] public section

noncomputable section

namespace QuinticDelPezzoManin

/-! ### Cutoff Schedules, 3D Cone Normalization, and the Outer Polytope -/

/-- Archimedean cusp cutoff `W(B) = (log B)^400`. -/
def cuspW (B : ℝ) : ℝ := (Real.log B) ^ (400 : ℕ)

/-- Chamber-boundary sliver cutoff `T₂(B) = (log B)^400`. -/
def sliverT2 (B : ℝ) : ℝ := (Real.log B) ^ (400 : ℕ)

/-- Primary Möbius truncation cutoff `T₀(B) = ⌊(log B)^400⌋₊` for `gcd(|s₀|, w₀) = 1`. -/
def sieveT0 (B : ℝ) : ℕ := Nat.floor ((Real.log B) ^ (400 : ℕ))

/-- Secondary Möbius truncation cutoff `T₁(B) = ⌊(log B)^2000⌋₊` for `gcd(|s₁|, u₀) = gcd(|s₂|, u₀) = 1`. -/
def sieveT1 (B : ℝ) : ℕ := Nat.floor ((Real.log B) ^ (2000 : ℕ))

/-- Outer polytope facet-shaving cutoff `T₃(B) = (log B)^60000`. -/
def shaveT3 (B : ℝ) : ℝ := (Real.log B) ^ (60000 : ℕ)

/-- Fiberwise 3D normalization scale `A(B, w₁, w₂, m₀) = (B |m₀| / (w₁² w₂²))^(1/3)`. -/
def scaleA (B : ℝ) (w1 w2 m0 : ℤ) : ℝ :=
  (B * |(m0 : ℝ)| / ((w1 : ℝ) ^ 2 * (w2 : ℝ) ^ 2)) ^ (1 / 3 : ℝ)

/-- Normalized 3D cone coordinates `(z₀, (z₁, z₂)) = (u₀ / A, (s₁ / (A w₁), -s₂ / (A w₂)))`. -/
def toCone3D (B : ℝ) (w1 w2 m0 u0 s1 s2 : ℤ) : ℝ × (ℝ × ℝ) :=
  let A := scaleA B w1 w2 m0
  ((u0 : ℝ) / A, ((s1 : ℝ) / (A * (w1 : ℝ)), -(s2 : ℝ) / (A * (w2 : ℝ))))

/-- Non-cuspidal, non-sliver interior of the normalized 3D torsor cone. -/
def Cone3DGood (k : Fin 3) (d : ℤ) (posSign : Bool) (W T2 : ℝ) : Set (ℝ × (ℝ × ℝ)) :=
  Cone3D k d posSign \ Cone3DBad k d posSign W T2

/-- Shaved five-vertex outer exceptional-divisor polytope (`vol(𝒬) = 1 / 24` in `log_B` space). -/
def IsOuterPolytope (B T3 : ℝ) (w1 w2 m0 : ℤ) : Prop :=
  IsOuterTriple w1 w2 m0 ∧
  T3 * (w1 : ℝ) ^ 2 * (w2 : ℝ) ^ 2 ≤ B * |(m0 : ℝ)| ∧
  T3 * (w1 : ℝ) ^ 2 * (m0 : ℝ) ^ 2 ≤ B * (w2 : ℝ) ∧
  T3 * (w2 : ℝ) ^ 2 * (m0 : ℝ) ^ 2 ≤ B * (w1 : ℝ)

/-- Non-cuspidal interior chamber points fibered over `IsOuterPolytope B (shaveT3 B)`. -/
def goodChamberPoints (d : ℤ) (B : ℝ) (k : Fin 3) : Finset RawTorsor :=
  (chamberPoints d B k).filter fun t =>
    IsOuterPolytope B (shaveT3 B) t.w1 t.w2 t.m0 ∧
    toCone3D B t.w1 t.w2 t.m0 t.u0 t.s1 t.s2 ∈
      Cone3DGood k d (decide (0 < t.m0)) (cuspW B) (sliverT2 B)

lemma scaleA_pos {B : ℝ} (hB : 0 < B) {w1 w2 m0 : ℤ}
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hm0 : m0 ≠ 0) :
    0 < scaleA B w1 w2 m0 := by
  unfold scaleA
  have hw1_r : (0 : ℝ) < (w1 : ℝ) := Int.cast_pos.mpr hw1
  have hw2_r : (0 : ℝ) < (w2 : ℝ) := Int.cast_pos.mpr hw2
  have hm0_r : (0 : ℝ) < |(m0 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm0)
  exact Real.rpow_pos_of_pos (by positivity) _

lemma scaleA_cube {B : ℝ} (hB : 0 ≤ B) {w1 w2 m0 : ℤ}
    (hw1 : 0 < w1) (hw2 : 0 < w2) :
    (scaleA B w1 w2 m0) ^ 3 = B * |(m0 : ℝ)| / ((w1 : ℝ) ^ 2 * (w2 : ℝ) ^ 2) := by
  unfold scaleA
  have hw1_r : (0 : ℝ) < (w1 : ℝ) := Int.cast_pos.mpr hw1
  have hw2_r : (0 : ℝ) < (w2 : ℝ) := Int.cast_pos.mpr hw2
  have hbase : 0 ≤ B * |(m0 : ℝ)| / ((w1 : ℝ) ^ 2 * (w2 : ℝ) ^ 2) := by positivity
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hbase]
  norm_num

/-- Exact homogeneity bridge `coneHeight3D k d (toCone3D ...) = chamberHeight k t / B`
whenever `w₁ s₂ + w₂ s₁ = m₀ w₀` and `s₁ s₂ + d u₀² w₁ w₂ = -m₀ s₀` with `w₀ > 0`. -/
lemma coneHeight3D_toCone3D_eq (k : Fin 3) {d : ℤ} {B : ℝ} (hB : 0 < B)
    {t : RawTorsor} (hu0 : 0 < t.u0) (hw0 : 0 < t.w0) (hw1 : 0 < t.w1) (hw2 : 0 < t.w2)
    (hm0 : t.m0 ≠ 0)
    (hlin0 : t.w1 * t.s2 + t.w2 * t.s1 = t.m0 * t.w0)
    (hcross0 : t.s1 * t.s2 + d * t.u0 ^ 2 * t.w1 * t.w2 = -t.m0 * t.s0) :
    coneHeight3D k d (toCone3D B t.w1 t.w2 t.m0 t.u0 t.s1 t.s2) =
      (t.chamberHeight k : ℝ) / B := by
  set A := scaleA B t.w1 t.w2 t.m0
  have hA_pos : 0 < A := scaleA_pos hB hw1 hw2 hm0
  have hA3 : A ^ 3 = B * |(t.m0 : ℝ)| / ((t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2) :=
    scaleA_cube hB.le hw1 hw2
  have hw0_r : (0 : ℝ) < (t.w0 : ℝ) := Int.cast_pos.mpr hw0
  have hw1_r : (0 : ℝ) < (t.w1 : ℝ) := Int.cast_pos.mpr hw1
  have hw2_r : (0 : ℝ) < (t.w2 : ℝ) := Int.cast_pos.mpr hw2
  have hu0_r : (0 : ℝ) < (t.u0 : ℝ) := Int.cast_pos.mpr hu0
  have hm0_r : (0 : ℝ) < |(t.m0 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm0)
  have hA3_mul : A ^ 3 * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2 = B * |(t.m0 : ℝ)| := by
    rw [hA3]; field_simp [hw1_r.ne', hw2_r.ne']
  have hlin0_r : (t.w1 : ℝ) * t.s2 + (t.w2 : ℝ) * t.s1 = (t.m0 : ℝ) * t.w0 := by
    exact_mod_cast hlin0
  have hcross0_r : (t.s1 : ℝ) * t.s2 + (d : ℝ) * (t.u0 : ℝ) ^ 2 * t.w1 * t.w2 =
      -(t.m0 : ℝ) * t.s0 := by
    exact_mod_cast hcross0
  set z := toCone3D B t.w1 t.w2 t.m0 t.u0 t.s1 t.s2
  have hz0 : z.1 = (t.u0 : ℝ) / A := rfl
  have hz1 : z.2.1 = (t.s1 : ℝ) / (A * (t.w1 : ℝ)) := rfl
  have hz2 : z.2.2 = -(t.s2 : ℝ) / (A * (t.w2 : ℝ)) := rfl
  have hdiff : z.2.1 - z.2.2 = ((t.m0 : ℝ) * t.w0) / (A * (t.w1 : ℝ) * (t.w2 : ℝ)) := by
    rw [hz1, hz2]
    have : (t.s1 : ℝ) / (A * (t.w1 : ℝ)) - -(t.s2 : ℝ) / (A * (t.w2 : ℝ)) =
        ((t.w1 : ℝ) * t.s2 + (t.w2 : ℝ) * t.s1) / (A * (t.w1 : ℝ) * (t.w2 : ℝ)) := by
      field_simp [hA_pos.ne', hw1_r.ne', hw2_r.ne']; ring
    rw [this, hlin0_r]
  have hdiff_abs : |z.2.1 - z.2.2| =
      (|(t.m0 : ℝ)| * (t.w0 : ℝ)) / (A * (t.w1 : ℝ) * (t.w2 : ℝ)) := by
    rw [hdiff, abs_div, abs_mul, abs_of_pos hw0_r,
      abs_of_pos (by positivity : 0 < A * (t.w1 : ℝ) * (t.w2 : ℝ))]
  have hquad : z.2.1 * z.2.2 - (d : ℝ) * z.1 ^ 2 =
      ((t.m0 : ℝ) * t.s0) / (A ^ 2 * (t.w1 : ℝ) * (t.w2 : ℝ)) := by
    rw [hz0, hz1, hz2]
    have : ((t.s1 : ℝ) / (A * (t.w1 : ℝ))) * (-(t.s2 : ℝ) / (A * (t.w2 : ℝ))) -
        (d : ℝ) * ((t.u0 : ℝ) / A) ^ 2 =
        -((t.s1 : ℝ) * t.s2 + (d : ℝ) * (t.u0 : ℝ) ^ 2 * t.w1 * t.w2) /
          (A ^ 2 * (t.w1 : ℝ) * (t.w2 : ℝ)) := by
      field_simp [hA_pos.ne', hw1_r.ne', hw2_r.ne']; ring
    rw [this, hcross0_r]; ring
  have hquad_abs : |z.2.1 * z.2.2 - (d : ℝ) * z.1 ^ 2| =
      (|(t.m0 : ℝ)| * |(t.s0 : ℝ)|) / (A ^ 2 * (t.w1 : ℝ) * (t.w2 : ℝ)) := by
    rw [hquad, abs_div, abs_mul,
      abs_of_pos (by positivity : 0 < A ^ 2 * (t.w1 : ℝ) * (t.w2 : ℝ))]
  have hz1_abs : |z.2.1| = |(t.s1 : ℝ)| / (A * (t.w1 : ℝ)) := by
    rw [hz1, abs_div, abs_of_pos (mul_pos hA_pos hw1_r)]
  have hz2_abs : |z.2.2| = |(t.s2 : ℝ)| / (A * (t.w2 : ℝ)) := by
    rw [hz2, neg_div, abs_neg, abs_div, abs_of_pos (mul_pos hA_pos hw2_r)]
  have hnatAbs_cast : ∀ n : ℤ, (n.natAbs : ℝ) = |(n : ℝ)| := fun n => by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hphi_eq : z.1 ^ 2 * |z.2.1 - z.2.2| = (t.phi.natAbs : ℝ) / B := by
    rw [hz0, hdiff_abs, hnatAbs_cast]; unfold RawTorsor.phi; push_cast
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos hu0_r, abs_of_pos hw0_r,
      abs_of_pos hw1_r, abs_of_pos hw2_r]
    apply eq_div_of_mul_eq hB.ne'
    calc ((t.u0 : ℝ) / A) ^ 2 * (|(t.m0 : ℝ)| * (t.w0 : ℝ) / (A * (t.w1 : ℝ) * (t.w2 : ℝ))) * B
        = (t.u0 : ℝ) ^ 2 * t.w0 * t.w1 * t.w2 * (B * |(t.m0 : ℝ)|) /
            (A ^ 3 * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2) := by
          field_simp [hA_pos.ne', hw1_r.ne', hw2_r.ne']
      _ = (t.u0 : ℝ) ^ 2 * t.w0 * t.w1 * t.w2 := by
          rw [hA3_mul, mul_div_cancel_right₀ _ (mul_pos hB hm0_r).ne']
  have hpsi0_eq : z.1 * |z.2.1 * z.2.2 - (d : ℝ) * z.1 ^ 2| = (t.psi0.natAbs : ℝ) / B := by
    rw [hquad_abs, hz0, hnatAbs_cast]; unfold RawTorsor.psi0; push_cast
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hu0_r, abs_of_pos hw1_r, abs_of_pos hw2_r]
    apply eq_div_of_mul_eq hB.ne'
    calc (t.u0 : ℝ) / A * (|(t.m0 : ℝ)| * |(t.s0 : ℝ)| / (A ^ 2 * (t.w1 : ℝ) * (t.w2 : ℝ))) * B
        = (t.u0 : ℝ) * t.w1 * t.w2 * |(t.s0 : ℝ)| * (B * |(t.m0 : ℝ)|) /
            (A ^ 3 * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2) := by
          field_simp [hA_pos.ne', hw1_r.ne', hw2_r.ne']
      _ = (t.u0 : ℝ) * t.w1 * t.w2 * |(t.s0 : ℝ)| := by
          rw [hA3_mul, mul_div_cancel_right₀ _ (mul_pos hB hm0_r).ne']
  have hpsi1_eq : z.1 * |z.2.1 - z.2.2| * |z.2.1| = (t.psi1.natAbs : ℝ) / B := by
    rw [hz0, hdiff_abs, hz1_abs, hnatAbs_cast]; unfold RawTorsor.psi1; push_cast
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hu0_r, abs_of_pos hw0_r, abs_of_pos hw2_r]
    apply eq_div_of_mul_eq hB.ne'
    calc (t.u0 : ℝ) / A * (|(t.m0 : ℝ)| * (t.w0 : ℝ) / (A * (t.w1 : ℝ) * (t.w2 : ℝ))) *
          (|(t.s1 : ℝ)| / (A * (t.w1 : ℝ))) * B
        = (t.u0 : ℝ) * t.w0 * t.w2 * |(t.s1 : ℝ)| * (B * |(t.m0 : ℝ)|) /
            (A ^ 3 * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2) := by
          field_simp [hA_pos.ne', hw1_r.ne', hw2_r.ne']
      _ = (t.u0 : ℝ) * t.w0 * t.w2 * |(t.s1 : ℝ)| := by
          rw [hA3_mul, mul_div_cancel_right₀ _ (mul_pos hB hm0_r).ne']
  have hpsi2_eq : z.1 * |z.2.1 - z.2.2| * |z.2.2| = (t.psi2.natAbs : ℝ) / B := by
    rw [hz0, hdiff_abs, hz2_abs, hnatAbs_cast]; unfold RawTorsor.psi2; push_cast
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hu0_r, abs_of_pos hw0_r, abs_of_pos hw1_r]
    apply eq_div_of_mul_eq hB.ne'
    calc (t.u0 : ℝ) / A * (|(t.m0 : ℝ)| * (t.w0 : ℝ) / (A * (t.w1 : ℝ) * (t.w2 : ℝ))) *
          (|(t.s2 : ℝ)| / (A * (t.w2 : ℝ))) * B
        = (t.u0 : ℝ) * t.w0 * t.w1 * |(t.s2 : ℝ)| * (B * |(t.m0 : ℝ)|) /
            (A ^ 3 * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2) := by
          field_simp [hA_pos.ne', hw1_r.ne', hw2_r.ne']
      _ = (t.u0 : ℝ) * t.w0 * t.w1 * |(t.s2 : ℝ)| := by
          rw [hA3_mul, mul_div_cancel_right₀ _ (mul_pos hB hm0_r).ne']
  have hth0_eq : |z.2.1 - z.2.2| * |z.2.1 * z.2.2| = (t.theta0.natAbs : ℝ) / B := by
    rw [abs_mul z.2.1 z.2.2, hdiff_abs, hz1_abs, hz2_abs, hnatAbs_cast]
    unfold RawTorsor.theta0; push_cast
    rw [abs_mul, abs_mul, abs_of_pos hw0_r]
    apply eq_div_of_mul_eq hB.ne'
    calc |(t.m0 : ℝ)| * (t.w0 : ℝ) / (A * (t.w1 : ℝ) * (t.w2 : ℝ)) *
          (|(t.s1 : ℝ)| / (A * (t.w1 : ℝ)) * (|(t.s2 : ℝ)| / (A * (t.w2 : ℝ)))) * B
        = (t.w0 : ℝ) * |(t.s1 : ℝ)| * |(t.s2 : ℝ)| * (B * |(t.m0 : ℝ)|) /
            (A ^ 3 * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2) := by
          field_simp [hA_pos.ne', hw1_r.ne', hw2_r.ne']
      _ = (t.w0 : ℝ) * |(t.s1 : ℝ)| * |(t.s2 : ℝ)| := by
          rw [hA3_mul, mul_div_cancel_right₀ _ (mul_pos hB hm0_r).ne']
  have hth1_eq : |z.2.2| * |z.2.1 * z.2.2 - (d : ℝ) * z.1 ^ 2| = (t.theta1.natAbs : ℝ) / B := by
    rw [hz2_abs, hquad_abs, hnatAbs_cast]; unfold RawTorsor.theta1; push_cast
    rw [abs_mul, abs_mul, abs_of_pos hw1_r]
    apply eq_div_of_mul_eq hB.ne'
    calc |(t.s2 : ℝ)| / (A * (t.w2 : ℝ)) *
          (|(t.m0 : ℝ)| * |(t.s0 : ℝ)| / (A ^ 2 * (t.w1 : ℝ) * (t.w2 : ℝ))) * B
        = (t.w1 : ℝ) * |(t.s0 : ℝ)| * |(t.s2 : ℝ)| * (B * |(t.m0 : ℝ)|) /
            (A ^ 3 * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2) := by
          field_simp [hA_pos.ne', hw1_r.ne', hw2_r.ne']
      _ = (t.w1 : ℝ) * |(t.s0 : ℝ)| * |(t.s2 : ℝ)| := by
          rw [hA3_mul, mul_div_cancel_right₀ _ (mul_pos hB hm0_r).ne']
  have hth2_eq : |z.2.1| * |z.2.1 * z.2.2 - (d : ℝ) * z.1 ^ 2| = (t.theta2.natAbs : ℝ) / B := by
    rw [hz1_abs, hquad_abs, hnatAbs_cast]; unfold RawTorsor.theta2; push_cast
    rw [abs_mul, abs_mul, abs_of_pos hw2_r]
    apply eq_div_of_mul_eq hB.ne'
    calc |(t.s1 : ℝ)| / (A * (t.w1 : ℝ)) *
          (|(t.m0 : ℝ)| * |(t.s0 : ℝ)| / (A ^ 2 * (t.w1 : ℝ) * (t.w2 : ℝ))) * B
        = (t.w2 : ℝ) * |(t.s0 : ℝ)| * |(t.s1 : ℝ)| * (B * |(t.m0 : ℝ)|) /
            (A ^ 3 * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2) := by
          field_simp [hA_pos.ne', hw1_r.ne', hw2_r.ne']
      _ = (t.w2 : ℝ) * |(t.s0 : ℝ)| * |(t.s1 : ℝ)| := by
          rw [hA3_mul, mul_div_cancel_right₀ _ (mul_pos hB hm0_r).ne']
  have hdiv_max : ∀ x y : ℝ, max (x / B) (y / B) = max x y / B := fun x y => by
    simp only [div_eq_mul_inv]
    rcases max_choice x y with hx | hy
    · have : x ≥ y := by rw [← hx]; exact le_max_right x y
      rw [hx, max_eq_left (mul_le_mul_of_nonneg_right this (inv_nonneg.mpr hB.le))]
    · have : y ≥ x := by rw [← hy]; exact le_max_left x y
      rw [hy, max_eq_right (mul_le_mul_of_nonneg_right this (inv_nonneg.mpr hB.le))]
  fin_cases k <;> {
    unfold coneHeight3D RawTorsor.chamberHeight
    dsimp only
    change max _ _ = _
    rw [hphi_eq, hpsi0_eq, hpsi1_eq, hpsi2_eq]
    try rw [hth0_eq]
    try rw [hth1_eq]
    try rw [hth2_eq]
    simp only [hdiv_max, Nat.cast_max]
  }

/-- On `IsOuterPolytope B T3` with `1 ≤ T2 < T3`, every point of `Cone3DGood` automatically satisfies
strict blow-down ordering `P₀ < P₁ ∧ P₀ < P₂`, hence `InChamberOrder k t` for all `k ∈ Fin 3`. -/
lemma inChamberOrder_of_cone3DGood {k : Fin 3} {d : ℤ} {B W T2 T3 : ℝ}
    (hB : 0 < B) (hT2 : 0 < T2) (hT23 : T2 < T3)
    {t : RawTorsor} (ht : IsTorsorTuple d t)
    (hpoly : IsOuterPolytope B T3 t.w1 t.w2 t.m0)
    (hgood : toCone3D B t.w1 t.w2 t.m0 t.u0 t.s1 t.s2 ∈
      Cone3DGood k d (decide (0 < t.m0)) W T2) :
    InChamberOrder k t := by
  rcases ht with ⟨hu0, hw0, hw1, hw2, hm0, _, _, _, hsq1, hsq2, hlin0, _⟩
  rcases hpoly with ⟨_, _, hf2, hf3⟩
  rcases hgood with ⟨hcone, hnot_bad⟩
  have hnot_s1 : ¬ (|(toCone3D B t.w1 t.w2 t.m0 t.u0 t.s1 t.s2).2.1 -
      (toCone3D B t.w1 t.w2 t.m0 t.u0 t.s1 t.s2).2.2| *
      |(toCone3D B t.w1 t.w2 t.m0 t.u0 t.s1 t.s2).2.2 ^ 2 -
        (d : ℝ) * (toCone3D B t.w1 t.w2 t.m0 t.u0 t.s1 t.s2).1 ^ 2| ≤ T2⁻¹) :=
    fun hs => hnot_bad ⟨hcone, Or.inr (Or.inr (Or.inr (Or.inl hs)))⟩
  have hnot_s2 : ¬ (|(toCone3D B t.w1 t.w2 t.m0 t.u0 t.s1 t.s2).2.1 -
      (toCone3D B t.w1 t.w2 t.m0 t.u0 t.s1 t.s2).2.2| *
      |(toCone3D B t.w1 t.w2 t.m0 t.u0 t.s1 t.s2).2.1 ^ 2 -
        (d : ℝ) * (toCone3D B t.w1 t.w2 t.m0 t.u0 t.s1 t.s2).1 ^ 2| ≤ T2⁻¹) :=
    fun hs => hnot_bad ⟨hcone, Or.inr (Or.inr (Or.inr (Or.inr hs)))⟩
  have hs1_gt : T2⁻¹ < |(toCone3D B t.w1 t.w2 t.m0 t.u0 t.s1 t.s2).2.1 -
      (toCone3D B t.w1 t.w2 t.m0 t.u0 t.s1 t.s2).2.2| *
      |(toCone3D B t.w1 t.w2 t.m0 t.u0 t.s1 t.s2).2.2 ^ 2 -
        (d : ℝ) * (toCone3D B t.w1 t.w2 t.m0 t.u0 t.s1 t.s2).1 ^ 2| := not_le.mp hnot_s1
  have hs2_gt : T2⁻¹ < |(toCone3D B t.w1 t.w2 t.m0 t.u0 t.s1 t.s2).2.1 -
      (toCone3D B t.w1 t.w2 t.m0 t.u0 t.s1 t.s2).2.2| *
      |(toCone3D B t.w1 t.w2 t.m0 t.u0 t.s1 t.s2).2.1 ^ 2 -
        (d : ℝ) * (toCone3D B t.w1 t.w2 t.m0 t.u0 t.s1 t.s2).1 ^ 2| := not_le.mp hnot_s2
  set A := scaleA B t.w1 t.w2 t.m0
  have hA_pos : 0 < A := scaleA_pos hB hw1 hw2 hm0
  have hw0_r : (0 : ℝ) < (t.w0 : ℝ) := Int.cast_pos.mpr hw0
  have hw1_r : (0 : ℝ) < (t.w1 : ℝ) := Int.cast_pos.mpr hw1
  have hw2_r : (0 : ℝ) < (t.w2 : ℝ) := Int.cast_pos.mpr hw2
  have hm0_r : (0 : ℝ) < |(t.m0 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm0)
  have hA3_mul : A ^ 3 * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2 = B * |(t.m0 : ℝ)| := by
    rw [scaleA_cube hB.le hw1 hw2]; field_simp [hw1_r.ne', hw2_r.ne']
  have hlin0_r : (t.w1 : ℝ) * t.s2 + (t.w2 : ℝ) * t.s1 = (t.m0 : ℝ) * t.w0 := by
    exact_mod_cast hlin0
  have hsq1_r : (t.s1 : ℝ) ^ 2 - (d : ℝ) * (t.u0 : ℝ) ^ 2 * (t.w1 : ℝ) ^ 2 =
      (t.m0 : ℝ) * t.m2 := by exact_mod_cast hsq1
  have hsq2_r : (t.s2 : ℝ) ^ 2 - (d : ℝ) * (t.u0 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2 =
      (t.m0 : ℝ) * t.m1 := by exact_mod_cast hsq2
  set z := toCone3D B t.w1 t.w2 t.m0 t.u0 t.s1 t.s2
  have hdiff_abs : |z.2.1 - z.2.2| =
      (|(t.m0 : ℝ)| * (t.w0 : ℝ)) / (A * (t.w1 : ℝ) * (t.w2 : ℝ)) := by
    have : z.2.1 - z.2.2 = ((t.w1 : ℝ) * t.s2 + (t.w2 : ℝ) * t.s1) /
        (A * (t.w1 : ℝ) * (t.w2 : ℝ)) := by
      change (t.s1 : ℝ) / (A * (t.w1 : ℝ)) - -(t.s2 : ℝ) / (A * (t.w2 : ℝ)) = _
      field_simp [hA_pos.ne', hw1_r.ne', hw2_r.ne']; ring
    rw [this, hlin0_r, abs_div, abs_mul, abs_of_pos hw0_r,
      abs_of_pos (mul_pos (mul_pos hA_pos hw1_r) hw2_r)]
  have hnatAbs_cast : ∀ n : ℤ, (n.natAbs : ℝ) = |(n : ℝ)| := fun n => by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hP0_cast : (t.P0 : ℝ) = (t.w1 : ℝ) * (t.w2 : ℝ) * |(t.m0 : ℝ)| := by
    unfold RawTorsor.P0; rw [hnatAbs_cast]; push_cast
    rw [abs_mul, abs_mul, abs_of_pos hw1_r, abs_of_pos hw2_r]
  have hP1_cast : (t.P1 : ℝ) = (t.w0 : ℝ) * (t.w2 : ℝ) * |(t.m1 : ℝ)| := by
    unfold RawTorsor.P1; rw [hnatAbs_cast]; push_cast
    rw [abs_mul, abs_mul, abs_of_pos hw0_r, abs_of_pos hw2_r]
  have hP2_cast : (t.P2 : ℝ) = (t.w0 : ℝ) * (t.w1 : ℝ) * |(t.m2 : ℝ)| := by
    unfold RawTorsor.P2; rw [hnatAbs_cast]; push_cast
    rw [abs_mul, abs_mul, abs_of_pos hw0_r, abs_of_pos hw1_r]
  have hP0_pos : (0 : ℝ) < (t.P0 : ℝ) := by rw [hP0_cast]; positivity
  have hid1 : |z.2.1 - z.2.2| * |z.2.2 ^ 2 - (d : ℝ) * z.1 ^ 2| =
      ((t.P1 : ℝ) / (t.P0 : ℝ)) * ((t.w1 : ℝ) ^ 2 * (t.m0 : ℝ) ^ 2 / (B * (t.w2 : ℝ))) := by
    have hq2 : z.2.2 ^ 2 - (d : ℝ) * z.1 ^ 2 =
        ((t.m0 : ℝ) * t.m1) / (A ^ 2 * (t.w2 : ℝ) ^ 2) := by
      change (-(t.s2 : ℝ) / (A * (t.w2 : ℝ))) ^ 2 - (d : ℝ) * ((t.u0 : ℝ) / A) ^ 2 = _
      have : (-(t.s2 : ℝ) / (A * (t.w2 : ℝ))) ^ 2 - (d : ℝ) * ((t.u0 : ℝ) / A) ^ 2 =
          ((t.s2 : ℝ) ^ 2 - (d : ℝ) * (t.u0 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2) /
            (A ^ 2 * (t.w2 : ℝ) ^ 2) := by
        field_simp [hA_pos.ne', hw2_r.ne']
      rw [this, hsq2_r]
    rw [hdiff_abs, hq2, abs_div, abs_mul, abs_of_pos (by positivity : 0 < A ^ 2 * (t.w2 : ℝ) ^ 2),
      hP0_cast, hP1_cast]
    have hsq_abs : |(t.m0 : ℝ)| ^ 2 = (t.m0 : ℝ) ^ 2 := sq_abs _
    apply mul_right_cancel₀ (by positivity : A ^ 3 * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 3 ≠ 0)
    calc (|(t.m0 : ℝ)| * (t.w0 : ℝ) / (A * (t.w1 : ℝ) * (t.w2 : ℝ)) *
          (|(t.m0 : ℝ)| * |(t.m1 : ℝ)| / (A ^ 2 * (t.w2 : ℝ) ^ 2))) *
          (A ^ 3 * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 3)
        = (t.w0 : ℝ) * |(t.m1 : ℝ)| * (t.w1 : ℝ) * |(t.m0 : ℝ)| ^ 2 := by
          field_simp [hA_pos.ne', hw1_r.ne', hw2_r.ne']
      _ = (t.w0 : ℝ) * |(t.m1 : ℝ)| * (t.w1 : ℝ) * (t.m0 : ℝ) ^ 2 := by rw [hsq_abs]
      _ = ((t.w0 : ℝ) * (t.w2 : ℝ) * |(t.m1 : ℝ)| / ((t.w1 : ℝ) * (t.w2 : ℝ) * |(t.m0 : ℝ)|) *
            ((t.w1 : ℝ) ^ 2 * (t.m0 : ℝ) ^ 2 / (B * (t.w2 : ℝ)))) *
            (B * |(t.m0 : ℝ)| * (t.w2 : ℝ)) := by
          field_simp [hB.ne', hw1_r.ne', hw2_r.ne', hm0_r.ne']
      _ = ((t.w0 : ℝ) * (t.w2 : ℝ) * |(t.m1 : ℝ)| / ((t.w1 : ℝ) * (t.w2 : ℝ) * |(t.m0 : ℝ)|) *
            ((t.w1 : ℝ) ^ 2 * (t.m0 : ℝ) ^ 2 / (B * (t.w2 : ℝ)))) *
            (A ^ 3 * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 3) := by
          have : A ^ 3 * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 3 = B * |(t.m0 : ℝ)| * (t.w2 : ℝ) := by
            calc A ^ 3 * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 3
                = (A ^ 3 * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2) * (t.w2 : ℝ) := by ring
              _ = B * |(t.m0 : ℝ)| * (t.w2 : ℝ) := by rw [hA3_mul]
          rw [this]
  have hid2 : |z.2.1 - z.2.2| * |z.2.1 ^ 2 - (d : ℝ) * z.1 ^ 2| =
      ((t.P2 : ℝ) / (t.P0 : ℝ)) * ((t.w2 : ℝ) ^ 2 * (t.m0 : ℝ) ^ 2 / (B * (t.w1 : ℝ))) := by
    have hq1 : z.2.1 ^ 2 - (d : ℝ) * z.1 ^ 2 =
        ((t.m0 : ℝ) * t.m2) / (A ^ 2 * (t.w1 : ℝ) ^ 2) := by
      change ((t.s1 : ℝ) / (A * (t.w1 : ℝ))) ^ 2 - (d : ℝ) * ((t.u0 : ℝ) / A) ^ 2 = _
      have : ((t.s1 : ℝ) / (A * (t.w1 : ℝ))) ^ 2 - (d : ℝ) * ((t.u0 : ℝ) / A) ^ 2 =
          ((t.s1 : ℝ) ^ 2 - (d : ℝ) * (t.u0 : ℝ) ^ 2 * (t.w1 : ℝ) ^ 2) /
            (A ^ 2 * (t.w1 : ℝ) ^ 2) := by
        field_simp [hA_pos.ne', hw1_r.ne']
      rw [this, hsq1_r]
    rw [hdiff_abs, hq1, abs_div, abs_mul, abs_of_pos (by positivity : 0 < A ^ 2 * (t.w1 : ℝ) ^ 2),
      hP0_cast, hP2_cast]
    have hsq_abs : |(t.m0 : ℝ)| ^ 2 = (t.m0 : ℝ) ^ 2 := sq_abs _
    apply mul_right_cancel₀ (by positivity : A ^ 3 * (t.w1 : ℝ) ^ 3 * (t.w2 : ℝ) ^ 2 ≠ 0)
    calc (|(t.m0 : ℝ)| * (t.w0 : ℝ) / (A * (t.w1 : ℝ) * (t.w2 : ℝ)) *
          (|(t.m0 : ℝ)| * |(t.m2 : ℝ)| / (A ^ 2 * (t.w1 : ℝ) ^ 2))) *
          (A ^ 3 * (t.w1 : ℝ) ^ 3 * (t.w2 : ℝ) ^ 2)
        = (t.w0 : ℝ) * |(t.m2 : ℝ)| * (t.w2 : ℝ) * |(t.m0 : ℝ)| ^ 2 := by
          field_simp [hA_pos.ne', hw1_r.ne', hw2_r.ne']
      _ = (t.w0 : ℝ) * |(t.m2 : ℝ)| * (t.w2 : ℝ) * (t.m0 : ℝ) ^ 2 := by rw [hsq_abs]
      _ = ((t.w0 : ℝ) * (t.w1 : ℝ) * |(t.m2 : ℝ)| / ((t.w1 : ℝ) * (t.w2 : ℝ) * |(t.m0 : ℝ)|) *
            ((t.w2 : ℝ) ^ 2 * (t.m0 : ℝ) ^ 2 / (B * (t.w1 : ℝ)))) *
            (B * |(t.m0 : ℝ)| * (t.w1 : ℝ)) := by
          field_simp [hB.ne', hw1_r.ne', hw2_r.ne', hm0_r.ne']
      _ = ((t.w0 : ℝ) * (t.w1 : ℝ) * |(t.m2 : ℝ)| / ((t.w1 : ℝ) * (t.w2 : ℝ) * |(t.m0 : ℝ)|) *
            ((t.w2 : ℝ) ^ 2 * (t.m0 : ℝ) ^ 2 / (B * (t.w1 : ℝ)))) *
            (A ^ 3 * (t.w1 : ℝ) ^ 3 * (t.w2 : ℝ) ^ 2) := by
          have : A ^ 3 * (t.w1 : ℝ) ^ 3 * (t.w2 : ℝ) ^ 2 = B * |(t.m0 : ℝ)| * (t.w1 : ℝ) := by
            calc A ^ 3 * (t.w1 : ℝ) ^ 3 * (t.w2 : ℝ) ^ 2
                = (A ^ 3 * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2) * (t.w1 : ℝ) := by ring
              _ = B * |(t.m0 : ℝ)| * (t.w1 : ℝ) := by rw [hA3_mul]
          rw [this]
  have hT3_pos : 0 < T3 := lt_trans hT2 hT23
  have hP01 : t.P0 < t.P1 := by
    rw [hid1] at hs1_gt
    have hfac : (t.w1 : ℝ) ^ 2 * (t.m0 : ℝ) ^ 2 / (B * (t.w2 : ℝ)) ≤ T3⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      calc (t.w1 : ℝ) ^ 2 * (t.m0 : ℝ) ^ 2
          = T3⁻¹ * (T3 * (t.w1 : ℝ) ^ 2 * (t.m0 : ℝ) ^ 2) := by
            field_simp [hT3_pos.ne']
        _ ≤ T3⁻¹ * (B * (t.w2 : ℝ)) := mul_le_mul_of_nonneg_left hf2 (by positivity)
    have hgt1 : 1 < (t.P1 : ℝ) / (t.P0 : ℝ) := by
      have h1 : T2⁻¹ < ((t.P1 : ℝ) / (t.P0 : ℝ)) * T3⁻¹ :=
        lt_of_lt_of_le hs1_gt (mul_le_mul_of_nonneg_left hfac (by positivity))
      have h2 : T3 * T2⁻¹ < T3 * (((t.P1 : ℝ) / (t.P0 : ℝ)) * T3⁻¹) :=
        mul_lt_mul_of_pos_left h1 hT3_pos
      have h3 : 1 < T3 * T2⁻¹ := by rw [← div_eq_mul_inv, one_lt_div hT2]; exact hT23
      have h4 : T3 * (((t.P1 : ℝ) / (t.P0 : ℝ)) * T3⁻¹) = (t.P1 : ℝ) / (t.P0 : ℝ) := by
        field_simp [hT3_pos.ne']
      linarith
    have : (t.P0 : ℝ) < (t.P1 : ℝ) := (one_lt_div hP0_pos).mp hgt1
    exact_mod_cast this
  have hP02 : t.P0 < t.P2 := by
    rw [hid2] at hs2_gt
    have hfac : (t.w2 : ℝ) ^ 2 * (t.m0 : ℝ) ^ 2 / (B * (t.w1 : ℝ)) ≤ T3⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      calc (t.w2 : ℝ) ^ 2 * (t.m0 : ℝ) ^ 2
          = T3⁻¹ * (T3 * (t.w2 : ℝ) ^ 2 * (t.m0 : ℝ) ^ 2) := by
            field_simp [hT3_pos.ne']
        _ ≤ T3⁻¹ * (B * (t.w1 : ℝ)) := mul_le_mul_of_nonneg_left hf3 (by positivity)
    have hgt1 : 1 < (t.P2 : ℝ) / (t.P0 : ℝ) := by
      have h1 : T2⁻¹ < ((t.P2 : ℝ) / (t.P0 : ℝ)) * T3⁻¹ :=
        lt_of_lt_of_le hs2_gt (mul_le_mul_of_nonneg_left hfac (by positivity))
      have h2 : T3 * T2⁻¹ < T3 * (((t.P2 : ℝ) / (t.P0 : ℝ)) * T3⁻¹) :=
        mul_lt_mul_of_pos_left h1 hT3_pos
      have h3 : 1 < T3 * T2⁻¹ := by rw [← div_eq_mul_inv, one_lt_div hT2]; exact hT23
      have h4 : T3 * (((t.P2 : ℝ) / (t.P0 : ℝ)) * T3⁻¹) = (t.P2 : ℝ) / (t.P0 : ℝ) := by
        field_simp [hT3_pos.ne']
      linarith
    have : (t.P0 : ℝ) < (t.P2 : ℝ) := (one_lt_div hP0_pos).mp hgt1
    exact_mod_cast this
  fin_cases k <;> {
    unfold InChamberOrder; dsimp only
    exact ⟨by omega, by omega⟩
  }

/-! ### Submultiplicativity of `ν_d(m)` and Quadratic Arithmetic-Progression Counting -/

private lemma nuMod_eq_zero_of_dvd {d : ℤ} {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (hdvd : m ∣ N) (h0 : nuMod d m = 0) : nuMod d N = 0 := by
  have hm_ne : m ≠ 0 := by omega
  have hN_ne : N ≠ 0 := by omega
  let : NeZero m := ⟨hm_ne⟩
  let : NeZero N := ⟨hN_ne⟩
  unfold nuMod at h0 ⊢
  rw [dif_neg hm_ne] at h0
  rw [dif_neg hN_ne]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0 ⊢
  intro r _ hr_sq
  let φ : ZMod N →+* ZMod m := ZMod.castHom hdvd (ZMod m)
  refine h0 (Finset.mem_univ (φ r)) ?_
  calc (φ r) ^ 2 = φ (r ^ 2) := (map_pow φ r 2).symm
    _ = φ (d : ZMod N) := by rw [hr_sq]
    _ = (d : ZMod m) := by simp

private lemma nuMod_prime_pow_add_le {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime) (k l : ℕ) :
    nuMod d (p ^ (k + l)) ≤
      (if p ∣ 4 * d.natAbs then 4 * d.natAbs else 1) * nuMod d (p ^ k) * nuMod d (p ^ l) := by
  by_cases hk0 : k = 0
  · subst hk0; simp only [zero_add, pow_zero, nuMod_one, mul_one]
    have hc : 1 ≤ (if p ∣ 4 * d.natAbs then 4 * d.natAbs else 1) := by
      split_ifs
      · have := Int.natAbs_pos.mpr hd; omega
      · exact le_rfl
    exact Nat.le_mul_of_pos_left _ (by omega)
  by_cases hl0 : l = 0
  · subst hl0; simp only [add_zero, pow_zero, nuMod_one, mul_one]
    have hc : 1 ≤ (if p ∣ 4 * d.natAbs then 4 * d.natAbs else 1) := by
      split_ifs
      · have := Int.natAbs_pos.mpr hd; omega
      · exact le_rfl
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hl1 : 1 ≤ l := Nat.pos_of_ne_zero hl0
  split_ifs with hpd
  · by_cases hzk : nuMod d (p ^ k) = 0
    · rw [nuMod_eq_zero_of_dvd (Nat.one_le_pow k p hp.pos) (Nat.one_le_pow (k + l) p hp.pos)
        (pow_dvd_pow p (Nat.le_add_right k l)) hzk]; simp
    · by_cases hzl : nuMod d (p ^ l) = 0
      · rw [nuMod_eq_zero_of_dvd (Nat.one_le_pow l p hp.pos) (Nat.one_le_pow (k + l) p hp.pos)
          (pow_dvd_pow p (Nat.le_add_left l k)) hzl]; simp
      · have hpk_pos : 1 ≤ nuMod d (p ^ k) := Nat.pos_of_ne_zero hzk
        have hpl_pos : 1 ≤ nuMod d (p ^ l) := Nat.pos_of_ne_zero hzl
        calc nuMod d (p ^ (k + l))
            ≤ 4 * d.natAbs := nuMod_prime_pow_le hd hp (k + l)
          _ = 4 * d.natAbs * 1 * 1 := by ring
          _ ≤ 4 * d.natAbs * nuMod d (p ^ k) * nuMod d (p ^ l) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hpk_pos) hpl_pos
  · have hcop : Nat.Coprime p (4 * d.natAbs) := (hp.coprime_iff_not_dvd).mpr hpd
    have heq_kl : (nuMod d (p ^ (k + l)) : ℝ) = 1 + chiReal d p :=
      nuMod_prime_pow_eq_one_add_chiReal hd hp hcop (by omega)
    have heq_k : (nuMod d (p ^ k) : ℝ) = 1 + chiReal d p :=
      nuMod_prime_pow_eq_one_add_chiReal hd hp hcop hk1
    have heq_l : (nuMod d (p ^ l) : ℝ) = 1 + chiReal d p :=
      nuMod_prime_pow_eq_one_add_chiReal hd hp hcop hl1
    have hnat_kl : nuMod d (p ^ (k + l)) = nuMod d (p ^ k) := by
      exact_mod_cast heq_kl.trans heq_k.symm
    have hnat_l : nuMod d (p ^ l) = nuMod d (p ^ k) := by
      exact_mod_cast heq_l.trans heq_k.symm
    rw [one_mul, hnat_kl, hnat_l]
    exact Nat.le_self_pow (by norm_num : 2 ≠ 0) _ |>.trans (by rw [sq])

/-- Submultiplicativity `ν_d(m n) ≤ (4 |d|)^{4 |d|} · ν_d(m) · ν_d(n)` for fixed `d ≠ 0` and all `m, n ≥ 1`. -/
theorem nuMod_mul_le {d : ℤ} (hd : d ≠ 0) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    nuMod d (m * n) ≤ (4 * d.natAbs) ^ (4 * d.natAbs) * nuMod d m * nuMod d n := by
  set Sbad : ℕ → Finset ℕ := fun N => N.primeFactors.filter (· ∣ 4 * d.natAbs)
  have hQ_pos : 1 ≤ 4 * d.natAbs := by have := Int.natAbs_pos.mpr hd; omega
  have hind : ∀ N : ℕ, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a * b = N →
      nuMod d (a * b) ≤ (4 * d.natAbs) ^ #(Sbad N) * nuMod d a * nuMod d b := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro a b ha hb hab
      by_cases hN1 : N = 1
      · subst hN1
        have ha1 : a = 1 := Nat.eq_one_of_mul_eq_one_right hab
        have hb1 : b = 1 := Nat.eq_one_of_mul_eq_one_left hab
        subst ha1; subst hb1; simp [Sbad, nuMod_one]
      have hN_pos : 1 ≤ N := by rw [← hab]; exact Nat.mul_pos ha hb
      set p : ℕ := N.minFac
      have hp : p.Prime := Nat.minFac_prime hN1
      obtain ⟨k, a', hpa', ha_eq⟩ :=
        Nat.exists_eq_pow_mul_and_not_dvd (by omega : a ≠ 0) p hp.ne_one
      obtain ⟨l, b', hpb', hb_eq⟩ :=
        Nat.exists_eq_pow_mul_and_not_dvd (by omega : b ≠ 0) p hp.ne_one
      have ha'_pos : 1 ≤ a' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at ha_eq; omega
      have hb'_pos : 1 ≤ b' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hb_eq; omega
      have hkl_pos : 1 ≤ k + l := by
        by_contra h0
        have hk0 : k = 0 := by omega
        have hl0 : l = 0 := by omega
        rw [hk0, pow_zero, one_mul] at ha_eq
        rw [hl0, pow_zero, one_mul] at hb_eq
        have hpN : p ∣ a' * b' := by rw [← ha_eq, ← hb_eq, hab]; exact Nat.minFac_dvd N
        rcases hp.dvd_mul.mp hpN with h1 | h2
        · exact hpa' h1
        · exact hpb' h2
      have hab'_lt : a' * b' < N := by
        calc a' * b' = 1 * (a' * b') := (one_mul _).symm
          _ < p ^ (k + l) * (a' * b') :=
            Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ hp.one_lt (by omega))
              (Nat.mul_pos ha'_pos hb'_pos)
          _ = a * b := by rw [ha_eq, hb_eq, pow_add]; ring
          _ = N := hab
      have hcop_a : Nat.Coprime (p ^ k) a' := ((hp.coprime_iff_not_dvd).mpr hpa').pow_left k
      have hcop_b : Nat.Coprime (p ^ l) b' := ((hp.coprime_iff_not_dvd).mpr hpb').pow_left l
      have hcop_ab : Nat.Coprime (p ^ (k + l)) (a' * b') :=
        (((hp.coprime_iff_not_dvd).mpr hpa').mul_right
          ((hp.coprime_iff_not_dvd).mpr hpb')).pow_left (k + l)
      have hprod_eq : a * b = p ^ (k + l) * (a' * b') := by
        rw [ha_eq, hb_eq, pow_add]; ring
      have hp_not_ab' : p ∉ Sbad (a' * b') := by
        dsimp [Sbad]; rw [Finset.mem_filter, Nat.mem_primeFactors]
        rintro ⟨⟨_, hpdvd, _⟩, _⟩
        rcases hp.dvd_mul.mp hpdvd with h1 | h2
        · exact hpa' h1
        · exact hpb' h2
      have hSbad_eq : Sbad N =
          if p ∣ 4 * d.natAbs then insert p (Sbad (a' * b')) else Sbad (a' * b') := by
        ext q
        dsimp [Sbad]
        rw [← hab, hprod_eq, hcop_ab.primeFactors_mul,
          Nat.primeFactors_prime_pow (by omega : k + l ≠ 0) hp]
        split_ifs with hpd
        · simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hq, hqd⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hq, hqd⟩
          · rintro (rfl | ⟨hq, hqd⟩)
            · exact ⟨Or.inl rfl, hpd⟩
            · exact ⟨Or.inr hq, hqd⟩
        · simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | hq, hqd⟩
            · exact (hpd hqd).elim
            · exact ⟨hq, hqd⟩
          · rintro ⟨hq, hqd⟩
            exact ⟨Or.inr hq, hqd⟩
      have hpow_eq : (4 * d.natAbs) ^ #(Sbad N) =
          (if p ∣ 4 * d.natAbs then 4 * d.natAbs else 1) *
            (4 * d.natAbs) ^ #(Sbad (a' * b')) := by
        rw [hSbad_eq]
        split_ifs with hpd
        · rw [Finset.card_insert_of_notMem hp_not_ab', pow_succ']
        · rw [one_mul]
      rw [hprod_eq, nuMod_mul_of_coprime d hcop_ab, ha_eq, nuMod_mul_of_coprime d hcop_a,
        hb_eq, nuMod_mul_of_coprime d hcop_b, hpow_eq]
      have hp_step := nuMod_prime_pow_add_le hd hp k l
      have hih := ih (a' * b') hab'_lt a' b' ha'_pos hb'_pos rfl
      calc nuMod d (p ^ (k + l)) * nuMod d (a' * b')
          ≤ ((if p ∣ 4 * d.natAbs then 4 * d.natAbs else 1) * nuMod d (p ^ k) * nuMod d (p ^ l)) *
              ((4 * d.natAbs) ^ #(Sbad (a' * b')) * nuMod d a' * nuMod d b') :=
            Nat.mul_le_mul hp_step hih
        _ = (if p ∣ 4 * d.natAbs then 4 * d.natAbs else 1) *
              (4 * d.natAbs) ^ #(Sbad (a' * b')) *
              (nuMod d (p ^ k) * nuMod d a') * (nuMod d (p ^ l) * nuMod d b') := by ring
  have hcard_le : #(Sbad (m * n)) ≤ 4 * d.natAbs := by
    have hsub : Sbad (m * n) ⊆ Finset.Icc 1 (4 * d.natAbs) := by
      intro q hq
      dsimp [Sbad] at hq
      rw [Finset.mem_filter, Nat.mem_primeFactors] at hq
      rw [Finset.mem_Icc]
      exact ⟨hq.1.1.pos, Nat.le_of_dvd hQ_pos hq.2⟩
    simpa using Finset.card_le_card hsub
  calc nuMod d (m * n)
      ≤ (4 * d.natAbs) ^ #(Sbad (m * n)) * nuMod d m * nuMod d n :=
        hind (m * n) m n hm hn rfl
    _ ≤ (4 * d.natAbs) ^ (4 * d.natAbs) * nuMod d m * nuMod d n :=
        Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hQ_pos hcard_le))

/-- Arithmetic progression count in an integer interval `[A, B]`. -/
lemma card_ap_Icc_le {M : ℕ} (hM : 1 ≤ M) (r0 : ZMod M) {A B : ℤ} (hAB : A ≤ B) :
    ((#((Finset.Icc A B).filter fun s : ℤ => (s : ZMod M) = r0) : ℕ) : ℝ) ≤
      ((B - A : ℤ) : ℝ) / (M : ℝ) + 1 := by
  set F := (Finset.Icc A B).filter fun s : ℤ => (s : ZMod M) = r0
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hBA_nn : 0 ≤ B - A := sub_nonneg.mpr hAB
  by_cases hne : F.Nonempty
  · set s0 := F.min' hne
    have hs0_mem : s0 ∈ F := Finset.min'_mem F hne
    have hs0_A : A ≤ s0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs0_mem).1).1
    have hs0_mod : (s0 : ZMod M) = r0 := (Finset.mem_filter.mp hs0_mem).2
    set K : ℕ := (B - A).toNat / M
    have hcard_nat : #F ≤ K + 1 := by
      calc #F ≤ #(Finset.range (K + 1)) := by
            refine Finset.card_le_card_of_injOn (fun s => (s - s0).toNat / M) ?_ ?_
            · intro s hs
              have hs_le_B : s ≤ B := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2
              have hs_ge_s0 : s0 ≤ s := Finset.min'_le F s hs
              have hdiff_le : (s - s0).toNat ≤ (B - A).toNat := by omega
              rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
              exact Nat.div_le_div_right hdiff_le
            · intro s1 hs1 s2 hs2 hdiv_eq
              have hs1_ge : s0 ≤ s1 := Finset.min'_le F s1 hs1
              have hs2_ge : s0 ≤ s2 := Finset.min'_le F s2 hs2
              have hd1 : ((M : ℕ) : ℤ) ∣ s1 - s0 := by
                rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
                push_cast
                rw [(Finset.mem_filter.mp hs1).2, hs0_mod, sub_self]
              have hd2 : ((M : ℕ) : ℤ) ∣ s2 - s0 := by
                rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
                push_cast
                rw [(Finset.mem_filter.mp hs2).2, hs0_mod, sub_self]
              have hnd1 : M ∣ (s1 - s0).toNat := by
                rw [← Int.ofNat_dvd, Int.toNat_of_nonneg (sub_nonneg.mpr hs1_ge)]
                exact hd1
              have hnd2 : M ∣ (s2 - s0).toNat := by
                rw [← Int.ofNat_dvd, Int.toNat_of_nonneg (sub_nonneg.mpr hs2_ge)]
                exact hd2
              dsimp only at hdiv_eq
              have h1 : (s1 - s0).toNat = M * ((s1 - s0).toNat / M) :=
                (Nat.mul_div_cancel' hnd1).symm
              have h2 : (s2 - s0).toNat = M * ((s2 - s0).toNat / M) :=
                (Nat.mul_div_cancel' hnd2).symm
              have hto_eq : (s1 - s0).toNat = (s2 - s0).toNat := by rw [h1, hdiv_eq, ← h2]
              omega
        _ = K + 1 := Finset.card_range _
    have hK_le : (K : ℝ) ≤ ((B - A : ℤ) : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hM_pos]
      have h1 : ((K * M : ℕ) : ℝ) ≤ ((B - A).toNat : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (B - A).toNat M
      have h2 : ((B - A).toNat : ℝ) = ((B - A : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hBA_nn
      push_cast at h1
      linarith
    calc (#F : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      _ = (K : ℝ) + 1 := by push_cast; ring
      _ ≤ ((B - A : ℤ) : ℝ) / (M : ℝ) + 1 := by linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ ((B - A : ℤ) : ℝ) / (M : ℝ) := div_nonneg (by exact_mod_cast hBA_nn) hM_pos.le
    linarith

/-- One-interval quadratic congruence bound:
`#{s ∈ F} ≤ 2 (√Y + √|d| X) / M + 1` whenever `|s² - d X²| ≤ Y` and `s ≡ r₀ (mod M)` on `F`. -/
lemma card_quad_ap_one_le {d : ℤ} {M : ℕ} (hM : 1 ≤ M) (r0 : ZMod M)
    {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (F : Finset ℤ)
    (hF : ∀ s ∈ F, |(s : ℝ) ^ 2 - (d : ℝ) * X ^ 2| ≤ Y ∧ (s : ZMod M) = r0) :
    (#F : ℝ) ≤ 2 * (Real.sqrt Y + Real.sqrt |(d : ℝ)| * X) / (M : ℝ) + 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  set R : ℝ := Real.sqrt Y + Real.sqrt |(d : ℝ)| * X
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  have habs_le : ∀ s ∈ F, |(s : ℝ)| ≤ R := fun s hs => by
    have hsq_le : (s : ℝ) ^ 2 ≤ R ^ 2 := by
      have h1 := (abs_le.mp (hF s hs).1).2
      have h2 : (d : ℝ) * X ^ 2 ≤ |(d : ℝ)| * X ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg X)
      have h3 : Y + |(d : ℝ)| * X ^ 2 ≤ R ^ 2 := by
        dsimp [R]
        have hY_sq : (Real.sqrt Y) ^ 2 = Y := Real.sq_sqrt hY.le
        have hd_sq : (Real.sqrt |(d : ℝ)|) ^ 2 = |(d : ℝ)| := Real.sq_sqrt (abs_nonneg _)
        have hcross : 0 ≤ 2 * Real.sqrt Y * (Real.sqrt |(d : ℝ)| * X) := by positivity
        calc Y + |(d : ℝ)| * X ^ 2
            = (Real.sqrt Y) ^ 2 + (Real.sqrt |(d : ℝ)|) ^ 2 * X ^ 2 := by rw [hY_sq, hd_sq]
          _ ≤ (Real.sqrt Y + Real.sqrt |(d : ℝ)| * X) ^ 2 := by nlinarith
      linarith
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le hR_nn)
  by_cases hne : F.Nonempty
  · set s_min := F.min' hne
    set s_max := F.max' hne
    have hmin_le : s_min ≤ s_max := Finset.min'_le F s_max (Finset.max'_mem F hne)
    have hsub : F ⊆ (Finset.Icc s_min s_max).filter (fun s : ℤ => (s : ZMod M) = r0) := by
      intro s hs
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Finset.min'_le F s hs, Finset.le_max' F s hs⟩, (hF s hs).2⟩
    have hdiff_le : ((s_max - s_min : ℤ) : ℝ) ≤ 2 * R := by
      have h1 := (abs_le.mp (habs_le s_min (Finset.min'_mem F hne))).1
      have h2 := (abs_le.mp (habs_le s_max (Finset.max'_mem F hne))).2
      push_cast; linarith
    calc (#F : ℝ)
        ≤ (#((Finset.Icc s_min s_max).filter fun s : ℤ => (s : ZMod M) = r0) : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ((s_max - s_min : ℤ) : ℝ) / (M : ℝ) + 1 := card_ap_Icc_le hM r0 hmin_le
      _ ≤ (2 * R) / (M : ℝ) + 1 := by
          linarith [div_le_div_of_nonneg_right hdiff_le hM_pos.le]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Two-interval quadratic congruence bound (valid uniformly for both `d > 0` and `d < 0`):
`#{s ∈ F} ≤ 6 Y / (M X) + 2` whenever `d ≠ 0`, `|s² - d X²| ≤ Y`, and `s ≡ r₀ (mod M)` on `F`. -/
lemma card_quad_ap_two_le {d : ℤ} (hd : d ≠ 0) {M : ℕ} (hM : 1 ≤ M) (r0 : ZMod M)
    {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (F : Finset ℤ)
    (hF : ∀ s ∈ F, |(s : ℝ) ^ 2 - (d : ℝ) * X ^ 2| ≤ Y ∧ (s : ZMod M) = r0) :
    (#F : ℝ) ≤ 6 * Y / ((M : ℝ) * X) + 2 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hhalf : ∀ (G : Finset ℤ) (r : ZMod M),
      (∀ s ∈ G, 0 ≤ s ∧ |(s : ℝ) ^ 2 - (d : ℝ) * X ^ 2| ≤ Y ∧ (s : ZMod M) = r) →
      (#G : ℝ) ≤ 3 * Y / ((M : ℝ) * X) + 1 := by
    intro G r hG
    by_cases hne : G.Nonempty
    · set s_min := G.min' hne
      set s_max := G.max' hne
      have hmin_mem := Finset.min'_mem G hne
      have hmax_mem := Finset.max'_mem G hne
      have hmin_nn : (0 : ℝ) ≤ (s_min : ℝ) := by exact_mod_cast (hG s_min hmin_mem).1
      have hmin_le : s_min ≤ s_max := Finset.min'_le G s_max hmax_mem
      have hmin_le_r : (s_min : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hmin_le
      have hdiff_le : ((s_max - s_min : ℤ) : ℝ) ≤ 3 * Y / X := by
        push_cast
        by_cases hsum : (2 / 3 : ℝ) * X ≤ (s_max : ℝ) + (s_min : ℝ)
        · have h1 := (abs_le.mp (hG s_max hmax_mem).2.1).2
          have h2 := (abs_le.mp (hG s_min hmin_mem).2.1).1
          have hsq_diff : (s_max : ℝ) ^ 2 - (s_min : ℝ) ^ 2 ≤ 2 * Y := by linarith
          have hprod : ((s_max : ℝ) - (s_min : ℝ)) * ((2 / 3 : ℝ) * X) ≤ 2 * Y := by
            calc ((s_max : ℝ) - (s_min : ℝ)) * ((2 / 3 : ℝ) * X)
                ≤ ((s_max : ℝ) - (s_min : ℝ)) * ((s_max : ℝ) + (s_min : ℝ)) :=
                  mul_le_mul_of_nonneg_left hsum (by linarith)
              _ = (s_max : ℝ) ^ 2 - (s_min : ℝ) ^ 2 := by ring
              _ ≤ 2 * Y := hsq_diff
          rw [le_div_iff₀ hX]
          linarith
        · have hmax_lt : (s_max : ℝ) < (2 / 3 : ℝ) * X := by linarith
          have hmax_sq : (s_max : ℝ) ^ 2 ≤ (4 / 9 : ℝ) * X ^ 2 := by nlinarith
          have hY_ge : (5 / 9 : ℝ) * X ^ 2 ≤ Y := by
            have habs_max := (hG s_max hmax_mem).2.1
            rcases lt_or_gt_of_ne hd with hd_neg | hd_pos
            · have hd_le : (d : ℝ) ≤ -1 := by exact_mod_cast (by omega : d ≤ -1)
              have h1 := (abs_le.mp habs_max).2
              nlinarith
            · have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
              have h1 := (abs_le.mp habs_max).1
              nlinarith
          rw [le_div_iff₀ hX]
          nlinarith
      have hsub : G ⊆ (Finset.Icc s_min s_max).filter (fun s : ℤ => (s : ZMod M) = r) := by
        intro s hs
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨Finset.min'_le G s hs, Finset.le_max' G s hs⟩, (hG s hs).2.2⟩
      calc (#G : ℝ)
          ≤ (#((Finset.Icc s_min s_max).filter fun s : ℤ => (s : ZMod M) = r) : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ ((s_max - s_min : ℤ) : ℝ) / (M : ℝ) + 1 := card_ap_Icc_le hM r hmin_le
        _ ≤ (3 * Y / X) / (M : ℝ) + 1 := by
            linarith [div_le_div_of_nonneg_right hdiff_le hM_pos.le]
        _ = 3 * Y / ((M : ℝ) * X) + 1 := by rw [div_div, mul_comm X (M : ℝ)]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      positivity
  set F_nn := F.filter fun s : ℤ => 0 ≤ s
  set F_neg := F.filter fun s : ℤ => s < 0
  have hsplit : #F = #F_nn + #F_neg := by
    have : F_neg = F.filter (fun s : ℤ => ¬ (0 ≤ s)) := by
      ext s; simp only [F_neg, Finset.mem_filter, not_le]
    rw [this, Finset.card_filter_add_card_filter_not]
  have h1 : (#F_nn : ℝ) ≤ 3 * Y / ((M : ℝ) * X) + 1 :=
    hhalf F_nn r0 fun s hs => by
      rw [Finset.mem_filter] at hs
      exact ⟨hs.2, hF s hs.1⟩
  set G_neg := F_neg.image (fun s : ℤ => -s)
  have hcard_neg : #F_neg = #G_neg :=
    (Finset.card_image_of_injective F_neg neg_injective).symm
  have h2 : (#G_neg : ℝ) ≤ 3 * Y / ((M : ℝ) * X) + 1 :=
    hhalf G_neg (-r0) fun s hs => by
      rw [Finset.mem_image] at hs
      rcases hs with ⟨t, ht, rfl⟩
      rw [Finset.mem_filter] at ht
      obtain ⟨hq, hmod⟩ := hF t ht.1
      refine ⟨by omega, ?_, ?_⟩
      · simpa using hq
      · push_cast; rw [hmod]
  calc (#F : ℝ) = (#F_nn : ℝ) + (#G_neg : ℝ) := by rw [hsplit, hcard_neg]; push_cast; ring
    _ ≤ (3 * Y / ((M : ℝ) * X) + 1) + (3 * Y / ((M : ℝ) * X) + 1) := add_le_add h1 h2
    _ = 6 * Y / ((M : ℝ) * X) + 2 := by ring


/-! ### Seven-Dimensional Dyadic LP Decay Certificates -/

private lemma max3_choice (a b c : ℝ) : max a (max b c) = a ∨ max a (max b c) = b ∨ max a (max b c) = c := by
  rcases max_choice a (max b c) with h1 | h2
  · exact Or.inl h1
  · rcases max_choice b c with h3 | h4
    · exact Or.inr (Or.inl (h2.trans h3))
    · exact Or.inr (Or.inr (h2.trans h4))

private lemma order3_cases (w0 w1 w2 : ℝ) :
    (w0 ≤ w1 ∧ w1 ≤ w2) ∨ (w0 ≤ w2 ∧ w2 ≤ w1) ∨ (w1 ≤ w0 ∧ w0 ≤ w2) ∨
    (w1 ≤ w2 ∧ w2 ≤ w0) ∨ (w2 ≤ w0 ∧ w0 ≤ w1) ∨ (w2 ≤ w1 ∧ w1 ≤ w0) := by
  rcases le_total w0 w1 with h01 | h10 <;> rcases le_total w1 w2 with h12 | h21 <;>
    rcases le_total w0 w2 with h02 | h20
  · exact Or.inl ⟨h01, h12⟩
  · exact Or.inl ⟨h01, h12⟩
  · exact Or.inr (Or.inl ⟨h02, h21⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h20, h01⟩))))
  · exact Or.inr (Or.inr (Or.inl ⟨h10, h02⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h12, h20⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h21, h10⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h21, h10⟩))))

section DyadicLPCore
set_option linter.unusedVariables false

private lemma dyadic_lp_pg0
    {u0 w0 w1 w2 m0 m1 m2 g0 b c z : ℝ}
    (hu0 : 0 ≤ u0) (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
    (hm0 : 0 ≤ m0) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hg0 : 0 ≤ g0) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hg0_le : g0 ≤ m0)
    (hPhi  : 2 * u0 + w0 + w1 + w2 ≤ b + c)
    (hProd : u0 + w0 + w1 + w2 + m0 + m1 + m2 ≤ 2 * b + c)
    (hL0   : u0 + 2 * w0 + m0 ≤ b + c)
    (hL1   : u0 + 2 * w1 + m1 ≤ b + c)
    (hL2   : u0 + 2 * w2 + m2 ≤ b + c)
    (hQ0   : 2 * u0 + 2 * w1 + 2 * w2 + m1 + m2 ≤ 2 * b + c)
    (hQ1   : 2 * u0 + 2 * w0 + 2 * w2 + m0 + m2 ≤ 2 * b + c)
    (hQ2   : 2 * u0 + 2 * w0 + 2 * w1 + m0 + m1 ≤ 2 * b + c)
    (hT0   : 2 * w0 + 2 * m0 + m1 + m2 ≤ 2 * b + c)
    (hT1   : 2 * w1 + m0 + 2 * m1 + m2 ≤ 2 * b + c)
    (hT2   : 2 * w2 + m0 + m1 + 2 * m2 ≤ 2 * b + c)
    (hQ01  : z ≤ u0 + w1 + w2 + m0 - g0 + max (m2 - u0 - w1) 0 + max (w0 - w1) 0 + c)
    (hQ02  : z ≤ u0 + w2 + w1 + m0 - g0 + max (m1 - u0 - w2) 0 + max (w0 - w2) 0 + c)
    (hQ10  : z ≤ u0 + w0 + w2 + m1 + max (m2 - u0 - w0) 0 + max (w1 - w0) 0 + c)
    (hQ12  : z ≤ u0 + w2 + w0 + m1 + max (m0 - g0 - u0 - w2) 0 + max (w1 - w2) 0 + c)
    (hQ20  : z ≤ u0 + w0 + w1 + m2 + max (m1 - u0 - w0) 0 + max (w2 - w0) 0 + c)
    (hQ21  : z ≤ u0 + w1 + w0 + m2 + max (m0 - g0 - u0 - w1) 0 + max (w2 - w1) 0 + c)
    (hI01  : z ≤ u0 + w1 + w2 + m0 - g0 + max ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m0) (max (u0 + w1 - m0) 0) + max (w0 - w1) 0 + c)
    (hI02  : z ≤ u0 + w2 + w1 + m0 - g0 + max ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m0) (max (u0 + w2 - m0) 0) + max (w0 - w2) 0 + c)
    (hI10  : z ≤ u0 + w0 + w2 + m1 + max ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m1) (max (u0 + w0 - m1) 0) + max (w1 - w0) 0 + c)
    (hI12  : z ≤ u0 + w2 + w0 + m1 + max ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m1 - g0) (max (u0 + w2 - m1 - g0) 0) + max (w1 - w2) 0 + c)
    (hI20  : z ≤ u0 + w0 + w1 + m2 + max ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (max (u0 + w0 - m2) 0) + max (w2 - w0) 0 + c)
    (hI21  : z ≤ u0 + w1 + w0 + m2 + max ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m2 - g0) (max (u0 + w1 - m2 - g0) 0) + max (w2 - w1) 0 + c) :
    z + (1 / 6 : ℝ) * g0 ≤ b + 3 * c := by
  rcases order3_cases w0 w1 w2 with ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩
  ·
    have hr_0 : max (w0 - w2) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f0 := hQ02; rw [hr_0] at h_f0
    have hr_1 : max (w2 - w1) 0 = w2 - w1 := max_eq_left (by linarith only [ho1, ho2])
    have h_f1 := hI21; rw [hr_1] at h_f1
    rcases max_choice (m1 - u0 - w2) 0 with hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max3_choice ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m2 - g0) (u0 + w1 - m2 - g0) 0 with hmc_1 | hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hQ1, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL2, hT0, hT1, h_f0, h_f1, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max3_choice ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m2 - g0) (u0 + w1 - m2 - g0) 0 with hmc_1 | hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hQ1, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hL2, hQ1, ho2, h_f0, h_f1, hg0, hc]
  ·
    have hr_0 : max (w0 - w1) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f0 := hQ01; rw [hr_0] at h_f0
    have hr_1 : max (w1 - w2) 0 = w1 - w2 := max_eq_left (by linarith only [ho1, ho2])
    have h_f1 := hI12; rw [hr_1] at h_f1
    rcases max_choice (m2 - u0 - w1) 0 with hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max3_choice ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m1 - g0) (u0 + w2 - m1 - g0) 0 with hmc_1 | hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hQ2, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL1, hT0, hT2, h_f0, h_f1, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max3_choice ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m1 - g0) (u0 + w2 - m1 - g0) 0 with hmc_1 | hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hQ2, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hL1, hQ2, ho2, h_f0, h_f1, hg0, hc]
  ·
    have hr_0 : max (w0 - w2) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f0 := hQ02; rw [hr_0] at h_f0
    have hr_1 : max (w2 - w1) 0 = w2 - w1 := max_eq_left (by linarith only [ho1, ho2])
    have h_f1 := hI21; rw [hr_1] at h_f1
    rcases max_choice (m1 - u0 - w2) 0 with hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max3_choice ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m2 - g0) (u0 + w1 - m2 - g0) 0 with hmc_1 | hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hQ1, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL2, hT0, hT1, h_f0, h_f1, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max3_choice ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m2 - g0) (u0 + w1 - m2 - g0) 0 with hmc_1 | hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hQ1, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hQ1, ho1, h_f0, h_f1, hg0, hc]
  ·
    have hr_0 : max (w0 - w1) 0 = w0 - w1 := max_eq_left (by linarith only [ho1, ho2])
    have h_f0 := hI01; rw [hr_0] at h_f0
    rcases max3_choice ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m0) (u0 + w1 - m0) 0 with hmc_0 | hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      linarith only [hQ1, h_f0, hg0, hc]
    · rw [hmc_0] at h_f0
      linarith only [hPhi, h_f0, hg0, hc]
    · rw [hmc_0] at h_f0
      linarith only [hL0, ho2, h_f0, hg0, hc]
  ·
    have hr_0 : max (w0 - w1) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f0 := hQ01; rw [hr_0] at h_f0
    have hr_1 : max (w1 - w2) 0 = w1 - w2 := max_eq_left (by linarith only [ho1, ho2])
    have h_f1 := hI12; rw [hr_1] at h_f1
    rcases max_choice (m2 - u0 - w1) 0 with hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max3_choice ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m1 - g0) (u0 + w2 - m1 - g0) 0 with hmc_1 | hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hQ2, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL1, hT0, hT2, h_f0, h_f1, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max3_choice ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m1 - g0) (u0 + w2 - m1 - g0) 0 with hmc_1 | hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hQ2, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hQ2, ho1, h_f0, h_f1, hg0, hc]
  ·
    have hr_0 : max (w0 - w1) 0 = w0 - w1 := max_eq_left (by linarith only [ho1, ho2])
    have h_f0 := hI01; rw [hr_0] at h_f0
    rcases max3_choice ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m0) (u0 + w1 - m0) 0 with hmc_0 | hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      linarith only [hQ1, h_f0, hg0, hc]
    · rw [hmc_0] at h_f0
      linarith only [hPhi, h_f0, hg0, hc]
    · rw [hmc_0] at h_f0
      linarith only [hL0, ho1, ho2, h_f0, hg0, hc]

private lemma dyadic_lp_pD1
    {u0 w0 w1 w2 m0 m1 m2 g0 b c z : ℝ}
    (hu0 : 0 ≤ u0) (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
    (hm0 : 0 ≤ m0) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hg0 : 0 ≤ g0) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hg0_le : g0 ≤ m0)
    (hPhi  : 2 * u0 + w0 + w1 + w2 ≤ b + c)
    (hProd : u0 + w0 + w1 + w2 + m0 + m1 + m2 ≤ 2 * b + c)
    (hL0   : u0 + 2 * w0 + m0 ≤ b + c)
    (hL1   : u0 + 2 * w1 + m1 ≤ b + c)
    (hL2   : u0 + 2 * w2 + m2 ≤ b + c)
    (hQ0   : 2 * u0 + 2 * w1 + 2 * w2 + m1 + m2 ≤ 2 * b + c)
    (hQ1   : 2 * u0 + 2 * w0 + 2 * w2 + m0 + m2 ≤ 2 * b + c)
    (hQ2   : 2 * u0 + 2 * w0 + 2 * w1 + m0 + m1 ≤ 2 * b + c)
    (hT0   : 2 * w0 + 2 * m0 + m1 + m2 ≤ 2 * b + c)
    (hT1   : 2 * w1 + m0 + 2 * m1 + m2 ≤ 2 * b + c)
    (hT2   : 2 * w2 + m0 + m1 + 2 * m2 ≤ 2 * b + c)
    (hQ01  : z ≤ u0 + w1 + w2 + m0 - g0 + max (m2 - u0 - w1) 0 + max (w0 - w1) 0 + c)
    (hQ02  : z ≤ u0 + w2 + w1 + m0 - g0 + max (m1 - u0 - w2) 0 + max (w0 - w2) 0 + c)
    (hQ10  : z ≤ u0 + w0 + w2 + m1 + max (m2 - u0 - w0) 0 + max (w1 - w0) 0 + c)
    (hQ12  : z ≤ u0 + w2 + w0 + m1 + max (m0 - g0 - u0 - w2) 0 + max (w1 - w2) 0 + c)
    (hQ20  : z ≤ u0 + w0 + w1 + m2 + max (m1 - u0 - w0) 0 + max (w2 - w0) 0 + c)
    (hQ21  : z ≤ u0 + w1 + w0 + m2 + max (m0 - g0 - u0 - w1) 0 + max (w2 - w1) 0 + c)
    (hI01  : z ≤ u0 + w1 + w2 + m0 - g0 + max ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m0) (max (u0 + w1 - m0) 0) + max (w0 - w1) 0 + c)
    (hI02  : z ≤ u0 + w2 + w1 + m0 - g0 + max ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m0) (max (u0 + w2 - m0) 0) + max (w0 - w2) 0 + c)
    (hI10  : z ≤ u0 + w0 + w2 + m1 + max ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m1) (max (u0 + w0 - m1) 0) + max (w1 - w0) 0 + c)
    (hI12  : z ≤ u0 + w2 + w0 + m1 + max ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m1 - g0) (max (u0 + w2 - m1 - g0) 0) + max (w1 - w2) 0 + c)
    (hI20  : z ≤ u0 + w0 + w1 + m2 + max ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (max (u0 + w0 - m2) 0) + max (w2 - w0) 0 + c)
    (hI21  : z ≤ u0 + w1 + w0 + m2 + max ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m2 - g0) (max (u0 + w1 - m2 - g0) 0) + max (w2 - w1) 0 + c)
    (hg0_z : g0 = 0) :
    z + (1 / 36 : ℝ) * (3 * u0 + 2 * w1 + 2 * w2 - m0 - b) ≤ b + 3 * c := by
  rcases order3_cases w0 w1 w2 with ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩
  ·
    have hr_0 : max (w0 - w1) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f0 := hQ01; rw [hr_0] at h_f0
    have hr_1 : max (w2 - w0) 0 = w2 - w0 := max_eq_left (by linarith only [ho1, ho2])
    have h_f1 := hQ20; rw [hr_1] at h_f1
    have hr_2 : max (w2 - w1) 0 = w2 - w1 := max_eq_left (by linarith only [ho1, ho2])
    have h_f2 := hQ21; rw [hr_2] at h_f2
    rcases max_choice (m2 - u0 - w1) 0 with hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w0) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL2, hQ1, hT2, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hL2, hQ0, hT2, ho2, h_f0, h_f1, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL2, hQ1, ho2, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hL0, hL2, ho2, h_f0, h_f1, h_f2, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w0) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL2, hQ1, hT2, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hL2, hQ0, hT2, ho2, h_f0, h_f1, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL2, hQ1, ho2, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hPhi, hL2, hQ1, ho2, h_f0, h_f2, hg0, hc]
  ·
    have hr_0 : max (w0 - w1) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f0 := hQ01; rw [hr_0] at h_f0
    have hr_1 : max (w1 - w0) 0 = w1 - w0 := max_eq_left (by linarith only [ho1, ho2])
    have h_f1 := hQ10; rw [hr_1] at h_f1
    have hr_2 : max (w1 - w2) 0 = w1 - w2 := max_eq_left (by linarith only [ho1, ho2])
    have h_f2 := hQ12; rw [hr_2] at h_f2
    rcases max_choice (m2 - u0 - w1) 0 with hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max_choice (m2 - u0 - w0) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL1, hQ2, hT1, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hL0, hQ0, hT0, h_f0, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL1, hQ2, ho2, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hL0, hQ0, hT0, h_f0, h_f2, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m2 - u0 - w0) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL1, hQ2, hT1, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hL1, hQ0, hT1, ho2, h_f0, h_f1, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL1, hQ2, ho2, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hPhi, hL1, hQ2, ho2, h_f0, h_f2, hg0, hc]
  ·
    have hr_0 : max (w0 - w1) 0 = w0 - w1 := max_eq_left (by linarith only [ho1, ho2])
    have h_f0 := hQ01; rw [hr_0] at h_f0
    have hr_1 : max (w2 - w0) 0 = w2 - w0 := max_eq_left (by linarith only [ho1, ho2])
    have h_f1 := hQ20; rw [hr_1] at h_f1
    have hr_2 : max (w2 - w1) 0 = w2 - w1 := max_eq_left (by linarith only [ho1, ho2])
    have h_f2 := hQ21; rw [hr_2] at h_f2
    rcases max_choice (m2 - u0 - w1) 0 with hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w0) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL2, hQ1, hT2, h_f0, h_f1, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hL2, hQ1, hT2, h_f0, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL2, hQ1, ho1, ho2, h_f0, h_f1, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hL2, hQ1, ho2, h_f0, h_f2, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w0) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL2, hQ1, hT2, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hL2, hQ0, hT2, h_f0, h_f1, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL2, hQ1, ho1, h_f0, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hPhi, hL2, hQ1, ho1, h_f0, h_f1, hg0, hc]
  ·
    have hr_0 : max (w0 - w1) 0 = w0 - w1 := max_eq_left (by linarith only [ho1, ho2])
    have h_f0 := hQ01; rw [hr_0] at h_f0
    have hr_1 : max (w0 - w2) 0 = w0 - w2 := max_eq_left (by linarith only [ho1, ho2])
    have h_f1 := hQ02; rw [hr_1] at h_f1
    rcases max_choice (m2 - u0 - w1) 0 with hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w2) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hQ1, hT0, hT2, h_f0, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hL0, hQ1, ho1, ho2, h_f0, h_f1, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w2) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hL0, hQ2, ho2, h_f0, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL0, ho2, h_f0, hg0, hc]
  ·
    have hr_0 : max (w0 - w1) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f0 := hQ01; rw [hr_0] at h_f0
    have hr_1 : max (w1 - w0) 0 = w1 - w0 := max_eq_left (by linarith only [ho1, ho2])
    have h_f1 := hQ10; rw [hr_1] at h_f1
    have hr_2 : max (w1 - w2) 0 = w1 - w2 := max_eq_left (by linarith only [ho1, ho2])
    have h_f2 := hQ12; rw [hr_2] at h_f2
    rcases max_choice (m2 - u0 - w1) 0 with hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max_choice (m2 - u0 - w0) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL1, hQ2, hT1, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hL0, hQ0, hT0, h_f0, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hQ2, hT0, hT1, ho1, h_f0, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hL0, hQ0, hT0, h_f0, h_f2, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m2 - u0 - w0) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL1, hQ2, hT1, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hL1, hQ0, hT1, ho1, h_f0, h_f1, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL1, hQ2, ho1, h_f0, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hPhi, hL1, hQ2, ho1, h_f0, h_f2, hg0, hc]
  ·
    have hr_0 : max (w0 - w1) 0 = w0 - w1 := max_eq_left (by linarith only [ho1, ho2])
    have h_f0 := hQ01; rw [hr_0] at h_f0
    have hr_1 : max (w0 - w2) 0 = w0 - w2 := max_eq_left (by linarith only [ho1, ho2])
    have h_f1 := hQ02; rw [hr_1] at h_f1
    rcases max_choice (m2 - u0 - w1) 0 with hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w2) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hQ1, hT0, hT2, h_f0, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hL0, hQ1, ho2, h_f0, h_f1, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w2) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hL0, hQ2, ho1, ho2, h_f0, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL0, ho1, ho2, h_f0, hg0, hc]

private lemma dyadic_lp_mD1
    {u0 w0 w1 w2 m0 m1 m2 g0 b c z : ℝ}
    (hu0 : 0 ≤ u0) (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
    (hm0 : 0 ≤ m0) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hg0 : 0 ≤ g0) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hg0_le : g0 ≤ m0)
    (hPhi  : 2 * u0 + w0 + w1 + w2 ≤ b + c)
    (hProd : u0 + w0 + w1 + w2 + m0 + m1 + m2 ≤ 2 * b + c)
    (hL0   : u0 + 2 * w0 + m0 ≤ b + c)
    (hL1   : u0 + 2 * w1 + m1 ≤ b + c)
    (hL2   : u0 + 2 * w2 + m2 ≤ b + c)
    (hQ0   : 2 * u0 + 2 * w1 + 2 * w2 + m1 + m2 ≤ 2 * b + c)
    (hQ1   : 2 * u0 + 2 * w0 + 2 * w2 + m0 + m2 ≤ 2 * b + c)
    (hQ2   : 2 * u0 + 2 * w0 + 2 * w1 + m0 + m1 ≤ 2 * b + c)
    (hT0   : 2 * w0 + 2 * m0 + m1 + m2 ≤ 2 * b + c)
    (hT1   : 2 * w1 + m0 + 2 * m1 + m2 ≤ 2 * b + c)
    (hT2   : 2 * w2 + m0 + m1 + 2 * m2 ≤ 2 * b + c)
    (hQ01  : z ≤ u0 + w1 + w2 + m0 - g0 + max (m2 - u0 - w1) 0 + max (w0 - w1) 0 + c)
    (hQ02  : z ≤ u0 + w2 + w1 + m0 - g0 + max (m1 - u0 - w2) 0 + max (w0 - w2) 0 + c)
    (hQ10  : z ≤ u0 + w0 + w2 + m1 + max (m2 - u0 - w0) 0 + max (w1 - w0) 0 + c)
    (hQ12  : z ≤ u0 + w2 + w0 + m1 + max (m0 - g0 - u0 - w2) 0 + max (w1 - w2) 0 + c)
    (hQ20  : z ≤ u0 + w0 + w1 + m2 + max (m1 - u0 - w0) 0 + max (w2 - w0) 0 + c)
    (hQ21  : z ≤ u0 + w1 + w0 + m2 + max (m0 - g0 - u0 - w1) 0 + max (w2 - w1) 0 + c)
    (hI01  : z ≤ u0 + w1 + w2 + m0 - g0 + max ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m0) (max (u0 + w1 - m0) 0) + max (w0 - w1) 0 + c)
    (hI02  : z ≤ u0 + w2 + w1 + m0 - g0 + max ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m0) (max (u0 + w2 - m0) 0) + max (w0 - w2) 0 + c)
    (hI10  : z ≤ u0 + w0 + w2 + m1 + max ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m1) (max (u0 + w0 - m1) 0) + max (w1 - w0) 0 + c)
    (hI12  : z ≤ u0 + w2 + w0 + m1 + max ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m1 - g0) (max (u0 + w2 - m1 - g0) 0) + max (w1 - w2) 0 + c)
    (hI20  : z ≤ u0 + w0 + w1 + m2 + max ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (max (u0 + w0 - m2) 0) + max (w2 - w0) 0 + c)
    (hI21  : z ≤ u0 + w1 + w0 + m2 + max ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m2 - g0) (max (u0 + w1 - m2 - g0) 0) + max (w2 - w1) 0 + c)
    (hg0_z : g0 = 0) :
    z - (1 / 36 : ℝ) * (3 * u0 + 2 * w1 + 2 * w2 - m0 - b) ≤ b + 3 * c := by
  rcases order3_cases w0 w1 w2 with ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩
  ·
    have hr_0 : max (w1 - w2) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f0 := hQ12; rw [hr_0] at h_f0
    have hr_1 : max (w2 - w0) 0 = w2 - w0 := max_eq_left (by linarith only [ho1, ho2])
    have h_f1 := hI20; rw [hr_1] at h_f1
    rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (u0 + w0 - m2) 0 with hmc_1 | hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hQ0, hT1, hT2, h_f1, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL0, h_f1, hc]
      · rw [hmc_1] at h_f1
        linarith only [hQ0, hT0, hT2, ho2, h_f0, h_f1, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (u0 + w0 - m2) 0 with hmc_1 | hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hL2, hQ0, hT1, h_f1, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL0, h_f1, hc]
      · rw [hmc_1] at h_f1
        linarith only [hQ0, hT1, hT2, ho1, h_f0, h_f1, hc]
  ·
    have hr_0 : max (w1 - w0) 0 = w1 - w0 := max_eq_left (by linarith only [ho1, ho2])
    have h_f0 := hI10; rw [hr_0] at h_f0
    have hr_1 : max (w2 - w1) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f1 := hQ21; rw [hr_1] at h_f1
    rcases max3_choice ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m1) (u0 + w0 - m1) 0 with hmc_0 | hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hQ0, hT1, hT2, h_f0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hQ0, hT1, hT2, h_f0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL0, h_f0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL0, h_f0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hQ0, hT0, hT1, ho2, h_f0, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hQ0, hT1, ho1, ho2, h_f0, h_f1, hc]
  ·
    have hr_0 : max (w1 - w2) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f0 := hQ12; rw [hr_0] at h_f0
    have hr_1 : max (w2 - w0) 0 = w2 - w0 := max_eq_left (by linarith only [ho1, ho2])
    have h_f1 := hI20; rw [hr_1] at h_f1
    rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (u0 + w0 - m2) 0 with hmc_1 | hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hQ0, hT1, hT2, h_f1, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL0, h_f1, hc]
      · rw [hmc_1] at h_f1
        linarith only [hQ0, hT0, hT1, hT2, h_f0, h_f1, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (u0 + w0 - m2) 0 with hmc_1 | hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hL2, hQ0, hT1, h_f1, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL0, h_f1, hc]
      · rw [hmc_1] at h_f1
        linarith only [hL2, hQ0, hT2, ho2, h_f0, h_f1, hc]
  ·
    have hr_0 : max (w0 - w1) 0 = w0 - w1 := max_eq_left (by linarith only [ho1, ho2])
    have h_f0 := hI01; rw [hr_0] at h_f0
    have hr_1 : max (w0 - w2) 0 = w0 - w2 := max_eq_left (by linarith only [ho1, ho2])
    have h_f1 := hQ02; rw [hr_1] at h_f1
    have hr_2 : max (w1 - w0) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f2 := hQ10; rw [hr_2] at h_f2
    have hr_3 : max (w2 - w0) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f3 := hQ20; rw [hr_3] at h_f3
    rcases max3_choice ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m0) (u0 + w1 - m0) 0 with hmc_0 | hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w2) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hT0, h_f0, h_f1, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hT1, hT2, h_f0, h_f1, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hT0, h_f0, h_f1, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hT2, h_f0, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hQ2, hT0, hT1, hT2, h_f1, h_f2, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hQ2, hT0, hT1, hT2, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hQ2, hT1, h_f1, h_f2, h_f3, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hQ2, hT1, h_f1, h_f2, h_f3, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w2) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hL1, h_f0, h_f1, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hL1, h_f0, h_f1, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hL1, h_f0, h_f1, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hL1, h_f0, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hL1, hQ1, h_f0, h_f1, h_f2, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hL1, hQ1, h_f0, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hL1, hQ1, ho1, h_f0, h_f1, h_f3, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hPhi, hL0, h_f0, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w2) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hQ0, hT0, hT1, hT2, h_f0, h_f3, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hQ0, hQ1, hT0, hT2, h_f0, h_f2, h_f3, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hQ1, hT0, hT1, hT2, h_f0, h_f3, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hQ2, hT1, h_f0, h_f2, h_f3, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hQ0, hT0, ho2, h_f0, h_f1, h_f2, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hQ0, hT0, hT2, h_f0, h_f1, h_f2, h_f3, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hQ2, hT1, h_f1, h_f2, h_f3, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hQ2, hT1, h_f1, h_f2, h_f3, hg0, hc]
  ·
    have hr_0 : max (w1 - w0) 0 = w1 - w0 := max_eq_left (by linarith only [ho1, ho2])
    have h_f0 := hI10; rw [hr_0] at h_f0
    have hr_1 : max (w2 - w1) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f1 := hQ21; rw [hr_1] at h_f1
    rcases max3_choice ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m1) (u0 + w0 - m1) 0 with hmc_0 | hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hQ0, hT1, hT2, h_f0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hQ0, hT1, hT2, h_f0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL0, h_f0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL0, h_f0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hQ0, hT0, hT1, hT2, h_f0, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hL1, hQ0, hT1, ho2, h_f0, h_f1, hc]
  ·
    have hr_0 : max (w0 - w1) 0 = w0 - w1 := max_eq_left (by linarith only [ho1, ho2])
    have h_f0 := hI01; rw [hr_0] at h_f0
    have hr_1 : max (w0 - w2) 0 = w0 - w2 := max_eq_left (by linarith only [ho1, ho2])
    have h_f1 := hQ02; rw [hr_1] at h_f1
    have hr_2 : max (w1 - w0) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f2 := hQ10; rw [hr_2] at h_f2
    have hr_3 : max (w2 - w0) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f3 := hQ20; rw [hr_3] at h_f3
    rcases max3_choice ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m0) (u0 + w1 - m0) 0 with hmc_0 | hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w2) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hT0, h_f0, h_f1, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hT1, hT2, h_f0, h_f1, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hT0, h_f0, h_f1, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hT2, h_f0, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hQ2, hT0, hT1, hT2, h_f1, h_f2, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hQ2, hT0, hT1, hT2, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hQ2, hT1, h_f1, h_f2, h_f3, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hQ2, hT1, h_f1, h_f2, h_f3, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w2) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hL1, h_f0, h_f1, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hL1, h_f0, h_f1, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hL1, h_f0, h_f1, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hL1, h_f0, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hL1, hQ1, h_f0, h_f1, h_f2, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hL1, hQ1, h_f0, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hL1, hQ1, h_f0, h_f1, h_f2, h_f3, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hPhi, hL0, h_f0, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w2) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hQ0, hT0, hT1, hT2, ho1, h_f0, h_f2, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hQ0, hT0, hT2, ho1, h_f0, h_f2, h_f3, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hQ1, hT0, hT1, hT2, h_f0, h_f3, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hQ2, hT1, h_f0, h_f2, h_f3, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hQ0, hT0, hT1, hT2, ho1, h_f0, h_f2, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hQ0, hT0, hT2, ho1, h_f0, h_f2, h_f3, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hQ2, hT1, h_f1, h_f2, h_f3, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hQ2, hT1, h_f1, h_f2, h_f3, hg0, hc]

private lemma dyadic_lp_pD2
    {u0 w0 w1 w2 m0 m1 m2 g0 b c z : ℝ}
    (hu0 : 0 ≤ u0) (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
    (hm0 : 0 ≤ m0) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hg0 : 0 ≤ g0) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hg0_le : g0 ≤ m0)
    (hPhi  : 2 * u0 + w0 + w1 + w2 ≤ b + c)
    (hProd : u0 + w0 + w1 + w2 + m0 + m1 + m2 ≤ 2 * b + c)
    (hL0   : u0 + 2 * w0 + m0 ≤ b + c)
    (hL1   : u0 + 2 * w1 + m1 ≤ b + c)
    (hL2   : u0 + 2 * w2 + m2 ≤ b + c)
    (hQ0   : 2 * u0 + 2 * w1 + 2 * w2 + m1 + m2 ≤ 2 * b + c)
    (hQ1   : 2 * u0 + 2 * w0 + 2 * w2 + m0 + m2 ≤ 2 * b + c)
    (hQ2   : 2 * u0 + 2 * w0 + 2 * w1 + m0 + m1 ≤ 2 * b + c)
    (hT0   : 2 * w0 + 2 * m0 + m1 + m2 ≤ 2 * b + c)
    (hT1   : 2 * w1 + m0 + 2 * m1 + m2 ≤ 2 * b + c)
    (hT2   : 2 * w2 + m0 + m1 + 2 * m2 ≤ 2 * b + c)
    (hQ01  : z ≤ u0 + w1 + w2 + m0 - g0 + max (m2 - u0 - w1) 0 + max (w0 - w1) 0 + c)
    (hQ02  : z ≤ u0 + w2 + w1 + m0 - g0 + max (m1 - u0 - w2) 0 + max (w0 - w2) 0 + c)
    (hQ10  : z ≤ u0 + w0 + w2 + m1 + max (m2 - u0 - w0) 0 + max (w1 - w0) 0 + c)
    (hQ12  : z ≤ u0 + w2 + w0 + m1 + max (m0 - g0 - u0 - w2) 0 + max (w1 - w2) 0 + c)
    (hQ20  : z ≤ u0 + w0 + w1 + m2 + max (m1 - u0 - w0) 0 + max (w2 - w0) 0 + c)
    (hQ21  : z ≤ u0 + w1 + w0 + m2 + max (m0 - g0 - u0 - w1) 0 + max (w2 - w1) 0 + c)
    (hI01  : z ≤ u0 + w1 + w2 + m0 - g0 + max ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m0) (max (u0 + w1 - m0) 0) + max (w0 - w1) 0 + c)
    (hI02  : z ≤ u0 + w2 + w1 + m0 - g0 + max ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m0) (max (u0 + w2 - m0) 0) + max (w0 - w2) 0 + c)
    (hI10  : z ≤ u0 + w0 + w2 + m1 + max ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m1) (max (u0 + w0 - m1) 0) + max (w1 - w0) 0 + c)
    (hI12  : z ≤ u0 + w2 + w0 + m1 + max ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m1 - g0) (max (u0 + w2 - m1 - g0) 0) + max (w1 - w2) 0 + c)
    (hI20  : z ≤ u0 + w0 + w1 + m2 + max ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (max (u0 + w0 - m2) 0) + max (w2 - w0) 0 + c)
    (hI21  : z ≤ u0 + w1 + w0 + m2 + max ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m2 - g0) (max (u0 + w1 - m2 - g0) 0) + max (w2 - w1) 0 + c)
    (hg0_z : g0 = 0) :
    z + (1 / 36 : ℝ) * (3 * w0 + 2 * m0 - w1 - w2 - b) ≤ b + 3 * c := by
  rcases order3_cases w0 w1 w2 with ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩
  ·
    have hr_0 : max (w1 - w0) 0 = w1 - w0 := max_eq_left (by linarith only [ho1, ho2])
    have h_f0 := hQ10; rw [hr_0] at h_f0
    have hr_1 : max (w2 - w0) 0 = w2 - w0 := max_eq_left (by linarith only [ho1, ho2])
    have h_f1 := hI20; rw [hr_1] at h_f1
    rcases max_choice (m2 - u0 - w0) 0 with hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (u0 + w0 - m2) 0 with hmc_1 | hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hL1, hL2, hT1, h_f0, h_f1, hc]
      · rw [hmc_1] at h_f1
        linarith only [hL1, hL2, hT1, h_f0, h_f1, hc]
      · rw [hmc_1] at h_f1
        linarith only [hL2, hT1, hT2, ho2, h_f0, h_f1, hc]
    · rw [hmc_0] at h_f0
      rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (u0 + w0 - m2) 0 with hmc_1 | hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hQ0, hQ1, hQ2, hT1, h_f1, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL0, h_f1, hc]
      · rw [hmc_1] at h_f1
        linarith only [hQ0, hQ1, hQ2, hT1, h_f0, h_f1, hc]
  ·
    have hr_0 : max (w1 - w0) 0 = w1 - w0 := max_eq_left (by linarith only [ho1, ho2])
    have h_f0 := hI10; rw [hr_0] at h_f0
    have hr_1 : max (w2 - w0) 0 = w2 - w0 := max_eq_left (by linarith only [ho1, ho2])
    have h_f1 := hQ20; rw [hr_1] at h_f1
    rcases max3_choice ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m1) (u0 + w0 - m1) 0 with hmc_0 | hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w0) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hL1, hL2, hT1, h_f0, h_f1, hc]
      · rw [hmc_1] at h_f1
        linarith only [hL1, hL2, hQ1, hT1, h_f0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w0) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hL1, hL2, hT1, h_f0, h_f1, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL0, h_f0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w0) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hL1, hL2, hT1, ho2, h_f0, h_f1, hc]
      · rw [hmc_1] at h_f1
        linarith only [hQ0, hQ2, hT1, ho2, h_f0, h_f1, hc]
  ·
    have hr_0 : max (w1 - w0) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f0 := hQ10; rw [hr_0] at h_f0
    have hr_1 : max (w2 - w0) 0 = w2 - w0 := max_eq_left (by linarith only [ho1, ho2])
    have h_f1 := hI20; rw [hr_1] at h_f1
    rcases max_choice (m2 - u0 - w0) 0 with hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (u0 + w0 - m2) 0 with hmc_1 | hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hQ0, hQ1, hT1, h_f1, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL0, h_f1, hc]
      · rw [hmc_1] at h_f1
        linarith only [hL2, hQ0, hT2, ho1, ho2, h_f0, h_f1, hc]
    · rw [hmc_0] at h_f0
      rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (u0 + w0 - m2) 0 with hmc_1 | hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hL1, hL2, hQ1, hT1, h_f1, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL0, h_f1, hc]
      · rw [hmc_1] at h_f1
        linarith only [hL2, hQ0, hQ1, hT2, ho2, h_f0, h_f1, hc]
  ·
    have hr_0 : max (w0 - w1) 0 = w0 - w1 := max_eq_left (by linarith only [ho1, ho2])
    have h_f0 := hI01; rw [hr_0] at h_f0
    have hr_1 : max (w0 - w2) 0 = w0 - w2 := max_eq_left (by linarith only [ho1, ho2])
    have h_f1 := hQ02; rw [hr_1] at h_f1
    have hr_2 : max (w1 - w0) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f2 := hQ10; rw [hr_2] at h_f2
    have hr_3 : max (w2 - w0) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f3 := hQ20; rw [hr_3] at h_f3
    rcases max3_choice ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m0) (u0 + w1 - m0) 0 with hmc_0 | hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w2) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ2, hT0, h_f0, h_f1, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ2, hT0, h_f0, h_f1, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hT0, h_f0, h_f1, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hT2, h_f0, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hT0, hT1, h_f1, h_f2, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hT0, hT1, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL2, hQ2, hT0, ho2, h_f1, h_f2, h_f3, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hQ2, hT1, h_f1, h_f2, h_f3, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w2) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ2, h_f0, h_f1, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ2, h_f0, h_f1, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ2, h_f0, h_f1, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hL1, h_f0, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hQ1, hQ2, hT1, h_f0, h_f1, h_f2, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hQ1, hQ2, hT1, h_f0, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hQ1, hQ2, hT2, h_f0, h_f1, h_f2, h_f3, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hPhi, hL0, h_f0, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w2) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL1, hQ1, hT0, ho2, h_f0, h_f3, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL1, hQ1, hT0, hT2, h_f0, h_f2, h_f3, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ2, hT0, hT2, h_f0, h_f3, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hQ2, hT1, h_f0, h_f2, h_f3, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL1, hQ1, hT0, ho2, h_f0, h_f1, h_f2, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL1, hQ1, hT0, hT2, h_f0, h_f2, h_f3, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ2, hT0, hT2, h_f0, h_f3, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hQ2, hT1, h_f1, h_f2, h_f3, hg0, hc]
  ·
    have hr_0 : max (w1 - w0) 0 = w1 - w0 := max_eq_left (by linarith only [ho1, ho2])
    have h_f0 := hI10; rw [hr_0] at h_f0
    have hr_1 : max (w2 - w0) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f1 := hQ20; rw [hr_1] at h_f1
    rcases max3_choice ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m1) (u0 + w0 - m1) 0 with hmc_0 | hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w0) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hL1, hL2, hQ1, hT1, h_f0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hL1, hL2, hQ1, hT1, h_f0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w0) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL0, h_f0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL0, h_f0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w0) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hL1, hQ0, hT1, ho1, ho2, h_f0, h_f1, hc]
      · rw [hmc_1] at h_f1
        linarith only [hL1, hQ0, hQ2, hT2, ho2, h_f0, h_f1, hc]
  ·
    have hr_0 : max (w0 - w1) 0 = w0 - w1 := max_eq_left (by linarith only [ho1, ho2])
    have h_f0 := hI01; rw [hr_0] at h_f0
    have hr_1 : max (w0 - w2) 0 = w0 - w2 := max_eq_left (by linarith only [ho1, ho2])
    have h_f1 := hQ02; rw [hr_1] at h_f1
    have hr_2 : max (w1 - w0) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f2 := hQ10; rw [hr_2] at h_f2
    have hr_3 : max (w2 - w0) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f3 := hQ20; rw [hr_3] at h_f3
    rcases max3_choice ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m0) (u0 + w1 - m0) 0 with hmc_0 | hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w2) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ2, hT0, h_f0, h_f1, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ2, hT0, h_f0, h_f1, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hT0, h_f0, h_f1, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hT2, h_f0, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hT0, hT1, h_f1, h_f2, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hT0, hT1, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL2, hQ2, hT0, hT1, h_f1, h_f2, h_f3, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hQ2, hT1, h_f1, h_f2, h_f3, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w2) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ2, h_f0, h_f1, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ2, h_f0, h_f1, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ2, h_f0, h_f1, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hL1, h_f0, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hQ1, hQ2, hT1, h_f0, h_f1, h_f2, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hQ1, hQ2, hT1, h_f0, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hQ1, hQ2, hT2, h_f0, h_f1, h_f2, h_f3, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hPhi, hL0, h_f0, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w2) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL1, hQ1, hT0, hT2, ho1, h_f0, h_f2, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL1, hQ1, hT0, ho2, h_f0, h_f2, h_f3, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ2, hT0, hT2, h_f0, h_f3, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hQ2, hT1, h_f0, h_f2, h_f3, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL1, hQ1, hT0, hT2, ho1, h_f0, h_f2, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL1, hQ1, hT0, ho2, h_f0, h_f2, h_f3, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max_choice (m1 - u0 - w0) 0 with hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ2, hT0, hT2, h_f0, h_f3, hg0, hc]
          · rw [hmc_3] at h_f3
            linarith only [hL0, hQ1, hQ2, hT1, h_f1, h_f2, h_f3, hg0, hc]

private lemma dyadic_lp_mD2
    {u0 w0 w1 w2 m0 m1 m2 g0 b c z : ℝ}
    (hu0 : 0 ≤ u0) (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
    (hm0 : 0 ≤ m0) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hg0 : 0 ≤ g0) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hg0_le : g0 ≤ m0)
    (hPhi  : 2 * u0 + w0 + w1 + w2 ≤ b + c)
    (hProd : u0 + w0 + w1 + w2 + m0 + m1 + m2 ≤ 2 * b + c)
    (hL0   : u0 + 2 * w0 + m0 ≤ b + c)
    (hL1   : u0 + 2 * w1 + m1 ≤ b + c)
    (hL2   : u0 + 2 * w2 + m2 ≤ b + c)
    (hQ0   : 2 * u0 + 2 * w1 + 2 * w2 + m1 + m2 ≤ 2 * b + c)
    (hQ1   : 2 * u0 + 2 * w0 + 2 * w2 + m0 + m2 ≤ 2 * b + c)
    (hQ2   : 2 * u0 + 2 * w0 + 2 * w1 + m0 + m1 ≤ 2 * b + c)
    (hT0   : 2 * w0 + 2 * m0 + m1 + m2 ≤ 2 * b + c)
    (hT1   : 2 * w1 + m0 + 2 * m1 + m2 ≤ 2 * b + c)
    (hT2   : 2 * w2 + m0 + m1 + 2 * m2 ≤ 2 * b + c)
    (hQ01  : z ≤ u0 + w1 + w2 + m0 - g0 + max (m2 - u0 - w1) 0 + max (w0 - w1) 0 + c)
    (hQ02  : z ≤ u0 + w2 + w1 + m0 - g0 + max (m1 - u0 - w2) 0 + max (w0 - w2) 0 + c)
    (hQ10  : z ≤ u0 + w0 + w2 + m1 + max (m2 - u0 - w0) 0 + max (w1 - w0) 0 + c)
    (hQ12  : z ≤ u0 + w2 + w0 + m1 + max (m0 - g0 - u0 - w2) 0 + max (w1 - w2) 0 + c)
    (hQ20  : z ≤ u0 + w0 + w1 + m2 + max (m1 - u0 - w0) 0 + max (w2 - w0) 0 + c)
    (hQ21  : z ≤ u0 + w1 + w0 + m2 + max (m0 - g0 - u0 - w1) 0 + max (w2 - w1) 0 + c)
    (hI01  : z ≤ u0 + w1 + w2 + m0 - g0 + max ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m0) (max (u0 + w1 - m0) 0) + max (w0 - w1) 0 + c)
    (hI02  : z ≤ u0 + w2 + w1 + m0 - g0 + max ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m0) (max (u0 + w2 - m0) 0) + max (w0 - w2) 0 + c)
    (hI10  : z ≤ u0 + w0 + w2 + m1 + max ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m1) (max (u0 + w0 - m1) 0) + max (w1 - w0) 0 + c)
    (hI12  : z ≤ u0 + w2 + w0 + m1 + max ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m1 - g0) (max (u0 + w2 - m1 - g0) 0) + max (w1 - w2) 0 + c)
    (hI20  : z ≤ u0 + w0 + w1 + m2 + max ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (max (u0 + w0 - m2) 0) + max (w2 - w0) 0 + c)
    (hI21  : z ≤ u0 + w1 + w0 + m2 + max ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m2 - g0) (max (u0 + w1 - m2 - g0) 0) + max (w2 - w1) 0 + c)
    (hg0_z : g0 = 0) :
    z - (1 / 36 : ℝ) * (3 * w0 + 2 * m0 - w1 - w2 - b) ≤ b + 3 * c := by
  rcases order3_cases w0 w1 w2 with ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩
  ·
    have hr_0 : max (w0 - w2) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f0 := hQ02; rw [hr_0] at h_f0
    have hr_1 : max (w2 - w1) 0 = w2 - w1 := max_eq_left (by linarith only [ho1, ho2])
    have h_f1 := hQ21; rw [hr_1] at h_f1
    have hr_2 : max (w2 - w1) 0 = w2 - w1 := max_eq_left (by linarith only [ho1, ho2])
    have h_f2 := hI21; rw [hr_2] at h_f2
    rcases max_choice (m1 - u0 - w2) 0 with hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max3_choice ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m2 - g0) (u0 + w1 - m2 - g0) 0 with hmc_2 | hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL2, hQ1, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hL2, hQ1, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hQ1, hT0, hT2, h_f0, h_f1, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max3_choice ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m2 - g0) (u0 + w1 - m2 - g0) 0 with hmc_2 | hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hQ0, hT0, hT1, hT2, h_f0, h_f1, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hQ0, hT0, hT1, hT2, h_f0, h_f1, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hPhi, hL2, hT0, hT1, h_f0, h_f1, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max3_choice ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m2 - g0) (u0 + w1 - m2 - g0) 0 with hmc_2 | hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL2, hQ1, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hL2, hQ1, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hL2, hQ1, ho2, h_f0, h_f1, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max3_choice ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m2 - g0) (u0 + w1 - m2 - g0) 0 with hmc_2 | hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hPhi, hL2, hQ1, ho2, h_f0, h_f1, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hPhi, hL2, hQ1, ho2, h_f0, h_f1, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hPhi, hL2, hQ1, ho2, h_f0, h_f1, hg0, hc]
  ·
    have hr_0 : max (w0 - w1) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f0 := hQ01; rw [hr_0] at h_f0
    have hr_1 : max (w1 - w2) 0 = w1 - w2 := max_eq_left (by linarith only [ho1, ho2])
    have h_f1 := hQ12; rw [hr_1] at h_f1
    have hr_2 : max (w1 - w2) 0 = w1 - w2 := max_eq_left (by linarith only [ho1, ho2])
    have h_f2 := hI12; rw [hr_2] at h_f2
    rcases max_choice (m2 - u0 - w1) 0 with hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max3_choice ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m1 - g0) (u0 + w2 - m1 - g0) 0 with hmc_2 | hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL1, hQ2, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hL1, hQ2, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hQ2, hT0, hT1, h_f0, h_f1, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max3_choice ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m1 - g0) (u0 + w2 - m1 - g0) 0 with hmc_2 | hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hQ0, hQ2, hT1, ho1, ho2, h_f0, h_f1, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hQ0, hQ2, hT1, ho1, ho2, h_f0, h_f1, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hPhi, hL1, hT0, hT2, h_f0, h_f1, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max3_choice ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m1 - g0) (u0 + w2 - m1 - g0) 0 with hmc_2 | hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL1, hQ2, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hL1, hQ2, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hL1, hQ2, ho2, h_f0, h_f1, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max3_choice ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m1 - g0) (u0 + w2 - m1 - g0) 0 with hmc_2 | hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hPhi, hL1, hQ2, ho2, h_f0, h_f1, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hPhi, hL1, hQ2, ho2, h_f0, h_f1, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hPhi, hL1, hQ2, ho2, h_f0, h_f1, hg0, hc]
  ·
    have hr_0 : max (w0 - w2) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f0 := hQ02; rw [hr_0] at h_f0
    have hr_1 : max (w2 - w0) 0 = w2 - w0 := max_eq_left (by linarith only [ho1, ho2])
    have h_f1 := hI20; rw [hr_1] at h_f1
    have hr_2 : max (w2 - w1) 0 = w2 - w1 := max_eq_left (by linarith only [ho1, ho2])
    have h_f2 := hQ21; rw [hr_2] at h_f2
    rcases max_choice (m1 - u0 - w2) 0 with hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (u0 + w0 - m2) 0 with hmc_1 | hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL2, hQ1, hT2, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hQ0, hT0, hT1, hT2, h_f0, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL2, hQ1, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hQ0, hT0, hT1, hT2, h_f0, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hQ1, hT0, hT2, ho1, h_f0, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hQ0, hT0, hT1, hT2, h_f0, h_f2, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (u0 + w0 - m2) 0 with hmc_1 | hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL2, hQ1, hT2, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hPhi, hL2, hQ1, ho1, h_f0, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL2, hQ1, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hPhi, hL2, hQ1, ho1, h_f0, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL2, hQ1, ho1, h_f0, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hPhi, hL2, hQ1, ho1, h_f0, h_f2, hg0, hc]
  ·
    have hr_0 : max (w0 - w1) 0 = w0 - w1 := max_eq_left (by linarith only [ho1, ho2])
    have h_f0 := hQ01; rw [hr_0] at h_f0
    have hr_1 : max (w0 - w2) 0 = w0 - w2 := max_eq_left (by linarith only [ho1, ho2])
    have h_f1 := hQ02; rw [hr_1] at h_f1
    rcases max_choice (m2 - u0 - w1) 0 with hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w2) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hT0, hT2, h_f0, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hL0, hQ1, ho1, ho2, h_f0, h_f1, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w2) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hL0, hQ2, ho2, h_f0, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL0, ho2, h_f0, hg0, hc]
  ·
    have hr_0 : max (w0 - w1) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f0 := hQ01; rw [hr_0] at h_f0
    have hr_1 : max (w1 - w0) 0 = w1 - w0 := max_eq_left (by linarith only [ho1, ho2])
    have h_f1 := hI10; rw [hr_1] at h_f1
    have hr_2 : max (w1 - w2) 0 = w1 - w2 := max_eq_left (by linarith only [ho1, ho2])
    have h_f2 := hQ12; rw [hr_2] at h_f2
    rcases max_choice (m2 - u0 - w1) 0 with hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max3_choice ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m1) (u0 + w0 - m1) 0 with hmc_1 | hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL1, hQ2, hT1, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hQ0, hQ2, hT1, ho2, h_f0, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL1, hQ2, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hQ0, hQ2, hT1, ho2, h_f0, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hQ2, hT0, hT1, ho1, h_f0, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hQ0, hQ2, hT1, ho2, h_f0, h_f2, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max3_choice ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m1) (u0 + w0 - m1) 0 with hmc_1 | hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL1, hQ2, hT1, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hPhi, hL1, hQ2, ho1, h_f0, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL1, hQ2, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hPhi, hL1, hQ2, ho1, h_f0, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL1, hQ2, ho1, h_f0, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hPhi, hL1, hQ2, ho1, h_f0, h_f2, hg0, hc]
  ·
    have hr_0 : max (w0 - w1) 0 = w0 - w1 := max_eq_left (by linarith only [ho1, ho2])
    have h_f0 := hQ01; rw [hr_0] at h_f0
    have hr_1 : max (w0 - w2) 0 = w0 - w2 := max_eq_left (by linarith only [ho1, ho2])
    have h_f1 := hQ02; rw [hr_1] at h_f1
    rcases max_choice (m2 - u0 - w1) 0 with hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w2) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hT0, hT2, h_f0, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hL0, hQ1, ho2, h_f0, h_f1, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w2) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hL0, hQ2, ho1, ho2, h_f0, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL0, ho1, ho2, h_f0, hg0, hc]

private lemma dyadic_lp_pD3
    {u0 w0 w1 w2 m0 m1 m2 g0 b c z : ℝ}
    (hu0 : 0 ≤ u0) (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
    (hm0 : 0 ≤ m0) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hg0 : 0 ≤ g0) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hg0_le : g0 ≤ m0)
    (hPhi  : 2 * u0 + w0 + w1 + w2 ≤ b + c)
    (hProd : u0 + w0 + w1 + w2 + m0 + m1 + m2 ≤ 2 * b + c)
    (hL0   : u0 + 2 * w0 + m0 ≤ b + c)
    (hL1   : u0 + 2 * w1 + m1 ≤ b + c)
    (hL2   : u0 + 2 * w2 + m2 ≤ b + c)
    (hQ0   : 2 * u0 + 2 * w1 + 2 * w2 + m1 + m2 ≤ 2 * b + c)
    (hQ1   : 2 * u0 + 2 * w0 + 2 * w2 + m0 + m2 ≤ 2 * b + c)
    (hQ2   : 2 * u0 + 2 * w0 + 2 * w1 + m0 + m1 ≤ 2 * b + c)
    (hT0   : 2 * w0 + 2 * m0 + m1 + m2 ≤ 2 * b + c)
    (hT1   : 2 * w1 + m0 + 2 * m1 + m2 ≤ 2 * b + c)
    (hT2   : 2 * w2 + m0 + m1 + 2 * m2 ≤ 2 * b + c)
    (hQ01  : z ≤ u0 + w1 + w2 + m0 - g0 + max (m2 - u0 - w1) 0 + max (w0 - w1) 0 + c)
    (hQ02  : z ≤ u0 + w2 + w1 + m0 - g0 + max (m1 - u0 - w2) 0 + max (w0 - w2) 0 + c)
    (hQ10  : z ≤ u0 + w0 + w2 + m1 + max (m2 - u0 - w0) 0 + max (w1 - w0) 0 + c)
    (hQ12  : z ≤ u0 + w2 + w0 + m1 + max (m0 - g0 - u0 - w2) 0 + max (w1 - w2) 0 + c)
    (hQ20  : z ≤ u0 + w0 + w1 + m2 + max (m1 - u0 - w0) 0 + max (w2 - w0) 0 + c)
    (hQ21  : z ≤ u0 + w1 + w0 + m2 + max (m0 - g0 - u0 - w1) 0 + max (w2 - w1) 0 + c)
    (hI01  : z ≤ u0 + w1 + w2 + m0 - g0 + max ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m0) (max (u0 + w1 - m0) 0) + max (w0 - w1) 0 + c)
    (hI02  : z ≤ u0 + w2 + w1 + m0 - g0 + max ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m0) (max (u0 + w2 - m0) 0) + max (w0 - w2) 0 + c)
    (hI10  : z ≤ u0 + w0 + w2 + m1 + max ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m1) (max (u0 + w0 - m1) 0) + max (w1 - w0) 0 + c)
    (hI12  : z ≤ u0 + w2 + w0 + m1 + max ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m1 - g0) (max (u0 + w2 - m1 - g0) 0) + max (w1 - w2) 0 + c)
    (hI20  : z ≤ u0 + w0 + w1 + m2 + max ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (max (u0 + w0 - m2) 0) + max (w2 - w0) 0 + c)
    (hI21  : z ≤ u0 + w1 + w0 + m2 + max ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m2 - g0) (max (u0 + w1 - m2 - g0) 0) + max (w2 - w1) 0 + c)
    (hg0_z : g0 = 0) :
    z + (1 / 36 : ℝ) * (3 * m1 + 4 * w1 - 2 * w2 + m0 - 2 * b) ≤ b + 3 * c := by
  rcases order3_cases w0 w1 w2 with ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩
  ·
    have hr_0 : max (w2 - w0) 0 = w2 - w0 := max_eq_left (by linarith only [ho1, ho2])
    have h_f0 := hI20; rw [hr_0] at h_f0
    rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (u0 + w0 - m2) 0 with hmc_0 | hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      linarith only [hL1, hQ0, hT1, h_f0, hc]
    · rw [hmc_0] at h_f0
      linarith only [hPhi, hL1, hQ2, h_f0, hc]
    · rw [hmc_0] at h_f0
      linarith only [hL2, hQ0, hT2, ho2, h_f0, hc]
  ·
    have hr_0 : max (w1 - w0) 0 = w1 - w0 := max_eq_left (by linarith only [ho1, ho2])
    have h_f0 := hI10; rw [hr_0] at h_f0
    have hr_1 : max (w2 - w1) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f1 := hQ21; rw [hr_1] at h_f1
    rcases max3_choice ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m1) (u0 + w0 - m1) 0 with hmc_0 | hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hL1, hQ0, hT1, h_f0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hL1, hQ0, hT2, h_f0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL1, hQ2, h_f0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL1, hQ2, h_f0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hL1, hQ0, hT0, hT1, h_f0, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hL1, hQ0, hT2, ho1, h_f0, h_f1, hc]
  ·
    have hr_0 : max (w2 - w0) 0 = w2 - w0 := max_eq_left (by linarith only [ho1, ho2])
    have h_f0 := hI20; rw [hr_0] at h_f0
    rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (u0 + w0 - m2) 0 with hmc_0 | hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      linarith only [hL1, hQ0, hT1, h_f0, hc]
    · rw [hmc_0] at h_f0
      linarith only [hPhi, hL1, hQ2, h_f0, hc]
    · rw [hmc_0] at h_f0
      linarith only [hL2, hQ0, hT2, ho1, ho2, h_f0, hc]
  ·
    have hr_0 : max (w0 - w1) 0 = w0 - w1 := max_eq_left (by linarith only [ho1, ho2])
    have h_f0 := hI01; rw [hr_0] at h_f0
    have hr_1 : max (w2 - w0) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f1 := hQ20; rw [hr_1] at h_f1
    rcases max3_choice ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m0) (u0 + w1 - m0) 0 with hmc_0 | hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w0) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hL1, hQ1, hT0, h_f0, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hL1, hQ1, hT0, h_f0, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w0) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL1, hQ2, h_f0, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL1, hQ2, h_f0, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w0) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hQ2, hT1, hT2, h_f0, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hQ1, hQ2, hT2, ho1, h_f0, h_f1, hg0, hc]
  ·
    have hr_0 : max (w1 - w0) 0 = w1 - w0 := max_eq_left (by linarith only [ho1, ho2])
    have h_f0 := hI10; rw [hr_0] at h_f0
    have hr_1 : max (w2 - w1) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f1 := hQ21; rw [hr_1] at h_f1
    rcases max3_choice ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m1) (u0 + w0 - m1) 0 with hmc_0 | hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hL1, hQ0, hT1, h_f0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hL1, hQ0, hT2, h_f0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL1, hQ2, h_f0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL1, hQ2, h_f0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hL1, hQ0, hT0, hT1, h_f0, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hL1, hQ0, hT2, ho2, h_f0, h_f1, hc]
  ·
    have hr_0 : max (w0 - w1) 0 = w0 - w1 := max_eq_left (by linarith only [ho1, ho2])
    have h_f0 := hI01; rw [hr_0] at h_f0
    have hr_1 : max (w2 - w0) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f1 := hQ20; rw [hr_1] at h_f1
    rcases max3_choice ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m0) (u0 + w1 - m0) 0 with hmc_0 | hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w0) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hL1, hQ1, hT0, h_f0, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hL1, hQ1, hT0, h_f0, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w0) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL1, hQ2, h_f0, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hPhi, hL1, hQ2, h_f0, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w0) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        linarith only [hQ2, hT1, hT2, h_f0, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        linarith only [hL0, hQ1, hQ2, hT2, ho2, h_f0, h_f1, hg0, hc]

private lemma dyadic_lp_mD3
    {u0 w0 w1 w2 m0 m1 m2 g0 b c z : ℝ}
    (hu0 : 0 ≤ u0) (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
    (hm0 : 0 ≤ m0) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hg0 : 0 ≤ g0) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hg0_le : g0 ≤ m0)
    (hPhi  : 2 * u0 + w0 + w1 + w2 ≤ b + c)
    (hProd : u0 + w0 + w1 + w2 + m0 + m1 + m2 ≤ 2 * b + c)
    (hL0   : u0 + 2 * w0 + m0 ≤ b + c)
    (hL1   : u0 + 2 * w1 + m1 ≤ b + c)
    (hL2   : u0 + 2 * w2 + m2 ≤ b + c)
    (hQ0   : 2 * u0 + 2 * w1 + 2 * w2 + m1 + m2 ≤ 2 * b + c)
    (hQ1   : 2 * u0 + 2 * w0 + 2 * w2 + m0 + m2 ≤ 2 * b + c)
    (hQ2   : 2 * u0 + 2 * w0 + 2 * w1 + m0 + m1 ≤ 2 * b + c)
    (hT0   : 2 * w0 + 2 * m0 + m1 + m2 ≤ 2 * b + c)
    (hT1   : 2 * w1 + m0 + 2 * m1 + m2 ≤ 2 * b + c)
    (hT2   : 2 * w2 + m0 + m1 + 2 * m2 ≤ 2 * b + c)
    (hQ01  : z ≤ u0 + w1 + w2 + m0 - g0 + max (m2 - u0 - w1) 0 + max (w0 - w1) 0 + c)
    (hQ02  : z ≤ u0 + w2 + w1 + m0 - g0 + max (m1 - u0 - w2) 0 + max (w0 - w2) 0 + c)
    (hQ10  : z ≤ u0 + w0 + w2 + m1 + max (m2 - u0 - w0) 0 + max (w1 - w0) 0 + c)
    (hQ12  : z ≤ u0 + w2 + w0 + m1 + max (m0 - g0 - u0 - w2) 0 + max (w1 - w2) 0 + c)
    (hQ20  : z ≤ u0 + w0 + w1 + m2 + max (m1 - u0 - w0) 0 + max (w2 - w0) 0 + c)
    (hQ21  : z ≤ u0 + w1 + w0 + m2 + max (m0 - g0 - u0 - w1) 0 + max (w2 - w1) 0 + c)
    (hI01  : z ≤ u0 + w1 + w2 + m0 - g0 + max ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m0) (max (u0 + w1 - m0) 0) + max (w0 - w1) 0 + c)
    (hI02  : z ≤ u0 + w2 + w1 + m0 - g0 + max ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m0) (max (u0 + w2 - m0) 0) + max (w0 - w2) 0 + c)
    (hI10  : z ≤ u0 + w0 + w2 + m1 + max ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m1) (max (u0 + w0 - m1) 0) + max (w1 - w0) 0 + c)
    (hI12  : z ≤ u0 + w2 + w0 + m1 + max ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m1 - g0) (max (u0 + w2 - m1 - g0) 0) + max (w1 - w2) 0 + c)
    (hI20  : z ≤ u0 + w0 + w1 + m2 + max ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (max (u0 + w0 - m2) 0) + max (w2 - w0) 0 + c)
    (hI21  : z ≤ u0 + w1 + w0 + m2 + max ((1 / 2 : ℝ) * m0 - (1 / 2 : ℝ) * m2 - g0) (max (u0 + w1 - m2 - g0) 0) + max (w2 - w1) 0 + c)
    (hg0_z : g0 = 0) :
    z - (1 / 36 : ℝ) * (3 * m1 + 4 * w1 - 2 * w2 + m0 - 2 * b) ≤ b + 3 * c := by
  rcases order3_cases w0 w1 w2 with ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩
  ·
    have hr_0 : max (w0 - w1) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f0 := hQ01; rw [hr_0] at h_f0
    have hr_1 : max (w1 - w2) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f1 := hQ12; rw [hr_1] at h_f1
    have hr_2 : max (w2 - w0) 0 = w2 - w0 := max_eq_left (by linarith only [ho1, ho2])
    have h_f2 := hQ20; rw [hr_2] at h_f2
    have hr_3 : max (w2 - w0) 0 = w2 - w0 := max_eq_left (by linarith only [ho1, ho2])
    have h_f3 := hI20; rw [hr_3] at h_f3
    have hr_4 : max (w2 - w1) 0 = w2 - w1 := max_eq_left (by linarith only [ho1, ho2])
    have h_f4 := hQ21; rw [hr_4] at h_f4
    rcases max_choice (m2 - u0 - w1) 0 with hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m1 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (u0 + w0 - m2) 0 with hmc_3 | hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, hT2, h_f3, h_f4, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, ho1, h_f1, h_f4, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ0, h_f2, h_f3, h_f4, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hQ0, hQ1, hQ2, ho1, h_f1, h_f3, h_f4, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f3, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f3, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (u0 + w0 - m2) 0 with hmc_3 | hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f2, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f2, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f2, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f2, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f2, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m1 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (u0 + w0 - m2) 0 with hmc_3 | hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL2, hT2, h_f2, h_f3, h_f4, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hPhi, hL2, hT2, h_f0, h_f1, h_f2, h_f4, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL2, hT2, h_f2, h_f3, h_f4, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hPhi, hL2, hT2, h_f0, h_f1, h_f2, h_f4, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hPhi, hL2, hT2, h_f0, h_f1, h_f2, h_f3, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hPhi, hL2, hT2, h_f0, h_f1, h_f2, h_f4, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (u0 + w0 - m2) 0 with hmc_3 | hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ0, hQ1, hT2, h_f0, h_f1, h_f2, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, hT2, h_f0, h_f1, h_f2, h_f4, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ0, hQ1, hT2, h_f0, h_f1, h_f2, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, hT2, h_f0, h_f1, h_f2, h_f4, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ0, hQ1, hT2, h_f0, h_f1, h_f2, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, hT2, ho1, h_f0, h_f1, h_f4, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m1 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (u0 + w0 - m2) 0 with hmc_3 | hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, hT2, h_f3, h_f4, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hQ0, hQ1, hT0, hT2, h_f0, h_f1, h_f4, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ0, h_f2, h_f3, h_f4, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hQ0, hQ1, hQ2, ho1, h_f1, h_f3, h_f4, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f3, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f3, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (u0 + w0 - m2) 0 with hmc_3 | hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f2, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f2, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f2, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f2, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f2, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m1 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (u0 + w0 - m2) 0 with hmc_3 | hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL2, hT2, h_f2, h_f3, h_f4, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ0, hT2, h_f0, h_f1, h_f2, h_f4, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ0, h_f2, h_f3, h_f4, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ0, hT2, h_f0, h_f1, h_f2, h_f4, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ0, hT2, h_f0, h_f1, h_f2, h_f3, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ0, hT2, h_f0, h_f1, h_f2, h_f4, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (u0 + w0 - m2) 0 with hmc_3 | hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL0, hL2, hQ0, h_f0, h_f1, h_f2, h_f4, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hPhi, hL0, hL2, hQ0, h_f0, h_f1, h_f4, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL0, hL2, hQ0, h_f0, h_f1, h_f2, h_f4, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hPhi, hL0, hL2, hQ0, h_f0, h_f1, h_f4, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL0, hL2, hQ0, h_f0, h_f1, h_f2, h_f4, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hPhi, hL0, hL2, hQ0, h_f0, h_f1, h_f4, hg0, hc]
  ·
    have hr_0 : max (w0 - w1) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f0 := hQ01; rw [hr_0] at h_f0
    have hr_1 : max (w1 - w0) 0 = w1 - w0 := max_eq_left (by linarith only [ho1, ho2])
    have h_f1 := hQ10; rw [hr_1] at h_f1
    have hr_2 : max (w1 - w2) 0 = w1 - w2 := max_eq_left (by linarith only [ho1, ho2])
    have h_f2 := hQ12; rw [hr_2] at h_f2
    rcases max_choice (m2 - u0 - w1) 0 with hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max_choice (m2 - u0 - w0) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hT0, hT1, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hQ0, hQ2, hT2, ho1, ho2, h_f0, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL1, hQ2, ho2, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hQ0, hQ2, hT2, ho1, ho2, h_f0, h_f2, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m2 - u0 - w0) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hT0, hT1, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hL1, hQ0, hQ2, ho2, h_f0, h_f1, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL1, hQ2, ho2, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hPhi, hL1, hQ2, ho2, h_f0, h_f2, hg0, hc]
  ·
    have hr_0 : max (w0 - w1) 0 = w0 - w1 := max_eq_left (by linarith only [ho1, ho2])
    have h_f0 := hQ01; rw [hr_0] at h_f0
    have hr_1 : max (w1 - w2) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f1 := hQ12; rw [hr_1] at h_f1
    have hr_2 : max (w2 - w0) 0 = w2 - w0 := max_eq_left (by linarith only [ho1, ho2])
    have h_f2 := hQ20; rw [hr_2] at h_f2
    have hr_3 : max (w2 - w0) 0 = w2 - w0 := max_eq_left (by linarith only [ho1, ho2])
    have h_f3 := hI20; rw [hr_3] at h_f3
    have hr_4 : max (w2 - w1) 0 = w2 - w1 := max_eq_left (by linarith only [ho1, ho2])
    have h_f4 := hQ21; rw [hr_4] at h_f4
    rcases max_choice (m2 - u0 - w1) 0 with hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m1 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (u0 + w0 - m2) 0 with hmc_3 | hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, hT2, h_f0, h_f3, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, hT2, h_f0, h_f3, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, h_f0, h_f2, h_f3, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, h_f0, h_f2, h_f3, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f3, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f3, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (u0 + w0 - m2) 0 with hmc_3 | hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f2, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f2, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f2, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f2, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hPhi, hL2, hT0, hT1, h_f1, h_f2, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m1 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (u0 + w0 - m2) 0 with hmc_3 | hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, hT2, h_f0, h_f3, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, hT2, h_f0, h_f3, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL2, hT2, h_f0, h_f2, h_f3, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, h_f0, h_f2, h_f3, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, hT2, ho2, h_f0, h_f1, h_f3, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, hT2, ho2, h_f0, h_f1, h_f3, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (u0 + w0 - m2) 0 with hmc_3 | hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, hT2, ho2, h_f0, h_f1, h_f2, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, hT2, ho2, h_f0, h_f1, h_f2, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, hT2, ho2, h_f0, h_f1, h_f2, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, ho2, h_f0, h_f1, h_f2, h_f3, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ0, hQ1, ho2, h_f0, h_f1, h_f2, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, hT2, ho2, h_f0, h_f1, h_f2, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m1 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (u0 + w0 - m2) 0 with hmc_3 | hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, hT2, h_f3, h_f4, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, h_f0, h_f2, h_f3, h_f4, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, h_f2, h_f3, h_f4, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ0, h_f0, h_f2, h_f3, h_f4, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f3, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f3, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (u0 + w0 - m2) 0 with hmc_3 | hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f2, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f2, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f2, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f2, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f2, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hQ1, hT1, hT2, h_f1, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m1 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (u0 + w0 - m2) 0 with hmc_3 | hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, hT2, h_f3, h_f4, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, h_f0, h_f2, h_f3, h_f4, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, h_f2, h_f3, h_f4, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, h_f0, h_f2, h_f3, h_f4, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, ho1, h_f0, h_f1, h_f3, h_f4, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hPhi, hL2, hQ1, h_f0, h_f1, h_f3, h_f4, hg0, hc]
        · rw [hmc_2] at h_f2
          rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m2) (u0 + w0 - m2) 0 with hmc_3 | hmc_3 | hmc_3
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, hT2, h_f3, h_f4, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hPhi, hL2, hQ1, h_f0, h_f1, h_f2, h_f4, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, ho1, h_f0, h_f1, h_f2, h_f4, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hPhi, hL2, hQ1, h_f0, h_f1, h_f2, h_f4, hg0, hc]
          · rw [hmc_3] at h_f3
            rcases max_choice (m0 - g0 - u0 - w1) 0 with hmc_4 | hmc_4
            · rw [hmc_4] at h_f4
              linarith only [hL2, hQ1, ho1, h_f0, h_f1, h_f2, h_f4, hg0, hc]
            · rw [hmc_4] at h_f4
              linarith only [hPhi, hL2, hQ1, h_f0, h_f1, h_f2, h_f4, hg0, hc]
  ·
    have hr_0 : max (w0 - w2) 0 = w0 - w2 := max_eq_left (by linarith only [ho1, ho2])
    have h_f0 := hQ02; rw [hr_0] at h_f0
    have hr_1 : max (w0 - w2) 0 = w0 - w2 := max_eq_left (by linarith only [ho1, ho2])
    have h_f1 := hI02; rw [hr_1] at h_f1
    have hr_2 : max (w1 - w0) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f2 := hQ10; rw [hr_2] at h_f2
    rcases max_choice (m1 - u0 - w2) 0 with hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m0) (u0 + w2 - m0) 0 with hmc_1 | hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL0, hQ2, h_f0, h_f1, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hL0, hQ2, h_f0, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL0, hQ2, h_f0, h_f1, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hL0, hQ2, h_f0, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hQ2, hT0, hT1, h_f0, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hL0, hQ2, ho2, h_f0, h_f1, h_f2, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max3_choice ((1 / 2 : ℝ) * m1 - (1 / 2 : ℝ) * m0) (u0 + w2 - m0) 0 with hmc_1 | hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hPhi, hL0, hQ2, h_f1, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hPhi, hL0, hQ2, ho2, h_f0, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL2, hQ2, hT0, ho1, ho2, h_f0, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hPhi, hL0, hQ2, ho2, h_f0, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hQ1, hT1, hT2, h_f0, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hPhi, hL0, hL1, ho2, h_f0, h_f2, hg0, hc]
  ·
    have hr_0 : max (w0 - w1) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f0 := hQ01; rw [hr_0] at h_f0
    have hr_1 : max (w1 - w0) 0 = w1 - w0 := max_eq_left (by linarith only [ho1, ho2])
    have h_f1 := hQ10; rw [hr_1] at h_f1
    have hr_2 : max (w1 - w2) 0 = w1 - w2 := max_eq_left (by linarith only [ho1, ho2])
    have h_f2 := hQ12; rw [hr_2] at h_f2
    rcases max_choice (m2 - u0 - w1) 0 with hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max_choice (m2 - u0 - w0) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hT0, hT1, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hQ0, hQ2, hT1, ho2, h_f0, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hQ2, hT0, hT1, ho1, h_f0, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hQ0, hQ2, hT1, ho2, h_f0, h_f2, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m2 - u0 - w0) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hT0, hT1, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hQ0, hQ2, ho1, ho2, h_f0, h_f1, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m0 - g0 - u0 - w2) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL0, hQ2, ho1, h_f0, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hPhi, hQ2, ho1, ho2, h_f0, h_f2, hg0, hc]
  ·
    have hr_0 : max (w0 - w1) 0 = w0 - w1 := max_eq_left (by linarith only [ho1, ho2])
    have h_f0 := hI01; rw [hr_0] at h_f0
    have hr_1 : max (w0 - w2) 0 = w0 - w2 := max_eq_left (by linarith only [ho1, ho2])
    have h_f1 := hQ02; rw [hr_1] at h_f1
    have hr_2 : max (w1 - w0) 0 = 0 := max_eq_right (by linarith only [ho1, ho2])
    have h_f2 := hQ10; rw [hr_2] at h_f2
    rcases max3_choice ((1 / 2 : ℝ) * m2 - (1 / 2 : ℝ) * m0) (u0 + w1 - m0) 0 with hmc_0 | hmc_0 | hmc_0
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w2) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL0, hQ2, hT0, h_f0, h_f1, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hL0, hQ2, hT0, h_f0, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL2, hQ2, hT0, ho2, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hPhi, hL0, hQ2, ho1, h_f1, h_f2, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w2) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL0, hQ2, h_f0, h_f1, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hL0, hQ2, h_f0, h_f1, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL2, hQ2, hT0, ho2, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hPhi, hL0, hQ2, ho1, h_f1, h_f2, hg0, hc]
    · rw [hmc_0] at h_f0
      rcases max_choice (m1 - u0 - w2) 0 with hmc_1 | hmc_1
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hQ2, hT0, hT1, ho1, h_f0, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hL0, hQ2, ho1, h_f0, h_f1, h_f2, hg0, hc]
      · rw [hmc_1] at h_f1
        rcases max_choice (m2 - u0 - w0) 0 with hmc_2 | hmc_2
        · rw [hmc_2] at h_f2
          linarith only [hL2, hQ2, hT0, ho2, h_f1, h_f2, hg0, hc]
        · rw [hmc_2] at h_f2
          linarith only [hPhi, hL0, hQ2, ho1, h_f1, h_f2, hg0, hc]

end DyadicLPCore


/-! ### Base-2 Logarithm Bridge, Plücker Syzygies, and Single-Pair Dyadic Box Counting -/

private def log2R (x : ℝ) : ℝ := Real.log x / Real.log 2

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

private lemma two_rpow_log2R {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ log2R x = x := by
  unfold log2R
  rw [Real.rpow_def_of_pos zero_lt_two, mul_div_cancel₀ _ log_two_pos.ne', Real.exp_log hx]

private lemma log2R_two_rpow (a : ℝ) : log2R ((2 : ℝ) ^ a) = a := by
  unfold log2R
  rw [Real.log_rpow zero_lt_two, mul_div_cancel_right₀ _ log_two_pos.ne']

private lemma log2R_two_pow (n : ℕ) : log2R ((2 ^ n : ℕ) : ℝ) = (n : ℝ) := by
  push_cast
  rw [← Real.rpow_natCast (2 : ℝ) n]
  exact log2R_two_rpow (n : ℝ)

private lemma log2R_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ log2R x :=
  div_nonneg (Real.log_nonneg hx) log_two_pos.le

private lemma log2R_le_log2R {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) : log2R x ≤ log2R y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hy) log_two_pos.le

private lemma log2R_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2R (x * y) = log2R x + log2R y := by
  unfold log2R; rw [Real.log_mul hx.ne' hy.ne', add_div]

private lemma log2R_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2R (x / y) = log2R x - log2R y := by
  unfold log2R; rw [Real.log_div hx.ne' hy.ne', sub_div]

private lemma log2R_sqrt {x : ℝ} (hx : 0 < x) :
    log2R (Real.sqrt x) = (1 / 2 : ℝ) * log2R x := by
  unfold log2R; rw [Real.log_sqrt hx.le]; ring

private lemma log2R_one : log2R 1 = 0 := by unfold log2R; simp

private lemma log2R_max {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2R (max x y) = max (log2R x) (log2R y) := by
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy, max_eq_right (log2R_le_log2R hx hxy)]
  · rw [max_eq_left hyx, max_eq_left (log2R_le_log2R hy hyx)]

/-- Seven-dimensional dyadic bucket predicate on `(u₀, w₀, w₁, w₂, |m₀|, |m₁|, |m₂|)`. -/
def inDyadicBox (e : Fin 7 → ℕ) (t : RawTorsor) : Prop :=
  2 ^ e 0 ≤ t.u0.natAbs ∧ t.u0.natAbs < 2 ^ (e 0 + 1) ∧
  2 ^ e 1 ≤ t.w0.natAbs ∧ t.w0.natAbs < 2 ^ (e 1 + 1) ∧
  2 ^ e 2 ≤ t.w1.natAbs ∧ t.w1.natAbs < 2 ^ (e 2 + 1) ∧
  2 ^ e 3 ≤ t.w2.natAbs ∧ t.w2.natAbs < 2 ^ (e 3 + 1) ∧
  2 ^ e 4 ≤ t.m0.natAbs ∧ t.m0.natAbs < 2 ^ (e 4 + 1) ∧
  2 ^ e 5 ≤ t.m1.natAbs ∧ t.m1.natAbs < 2 ^ (e 5 + 1) ∧
  2 ^ e 6 ≤ t.m2.natAbs ∧ t.m2.natAbs < 2 ^ (e 6 + 1)

/-- Canonical 7D dyadic index of a torsor record. -/
def dyadicIndex (t : RawTorsor) : Fin 7 → ℕ
  | ⟨0, _⟩ => Nat.log 2 t.u0.natAbs
  | ⟨1, _⟩ => Nat.log 2 t.w0.natAbs
  | ⟨2, _⟩ => Nat.log 2 t.w1.natAbs
  | ⟨3, _⟩ => Nat.log 2 t.w2.natAbs
  | ⟨4, _⟩ => Nat.log 2 t.m0.natAbs
  | ⟨5, _⟩ => Nat.log 2 t.m1.natAbs
  | ⟨6, _⟩ => Nat.log 2 t.m2.natAbs

private lemma inDyadicBox_dyadicIndex {d : ℤ} {t : RawTorsor} (ht : IsTorsorTuple d t) :
    inDyadicBox (dyadicIndex t) t := by
  rcases ht with ⟨hu0, hw0, hw1, hw2, hm0, hm1, hm2, _⟩
  have hbounds : ∀ n : ℤ, n ≠ 0 →
      2 ^ Nat.log 2 n.natAbs ≤ n.natAbs ∧ n.natAbs < 2 ^ (Nat.log 2 n.natAbs + 1) :=
    fun n hn => ⟨Nat.pow_log_le_self 2 (Int.natAbs_ne_zero.mpr hn),
      Nat.lt_pow_succ_log_self one_lt_two n.natAbs⟩
  obtain ⟨h0a, h0b⟩ := hbounds t.u0 hu0.ne'
  obtain ⟨h1a, h1b⟩ := hbounds t.w0 hw0.ne'
  obtain ⟨h2a, h2b⟩ := hbounds t.w1 hw1.ne'
  obtain ⟨h3a, h3b⟩ := hbounds t.w2 hw2.ne'
  obtain ⟨h4a, h4b⟩ := hbounds t.m0 hm0
  obtain ⟨h5a, h5b⟩ := hbounds t.m1 hm1
  obtain ⟨h6a, h6b⟩ := hbounds t.m2 hm2
  exact ⟨h0a, h0b, h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, h5a, h5b, h6a, h6b⟩

/-- Uniform bound on all seven Plücker sections from `chamberHeight k t ≤ X`. -/
private lemma all_plucker_le_of_chamberHeight {d : ℤ} {k : Fin 3} {X : ℝ} {t : RawTorsor}
    (ht : IsTorsorTuple d t) (hX : (t.chamberHeight k : ℝ) ≤ X) :
    let K : ℝ := |(d : ℝ)| + 2
    |(t.phi : ℝ)| ≤ K * X ∧ |(t.psi0 : ℝ)| ≤ K * X ∧ |(t.psi1 : ℝ)| ≤ K * X ∧
      |(t.psi2 : ℝ)| ≤ K * X ∧ |(t.theta0 : ℝ)| ≤ K * X ∧ |(t.theta1 : ℝ)| ≤ K * X ∧
      |(t.theta2 : ℝ)| ≤ K * X := by
  intro K
  have hX_nn : 0 ≤ X := le_trans (Nat.cast_nonneg _) hX
  have hK_ge1 : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg (d : ℝ)]
  have hX_le_KX : X ≤ K * X := le_mul_of_one_le_left hX_nn hK_ge1
  have hnatAbs_r : ∀ n : ℤ, |(n : ℝ)| = (n.natAbs : ℝ) := fun n => by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hbase_nat : max t.phi.natAbs (max t.psi0.natAbs (max t.psi1.natAbs t.psi2.natAbs)) ≤
      t.chamberHeight k := by
    fin_cases k <;> {
      unfold RawTorsor.chamberHeight; exact le_max_left _ _
    }
  have hphi : |(t.phi : ℝ)| ≤ X := by
    rw [hnatAbs_r]; exact le_trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) hbase_nat)) hX
  have hpsi0 : |(t.psi0 : ℝ)| ≤ X := by
    rw [hnatAbs_r]
    exact le_trans (Nat.cast_le.mpr
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hbase_nat))) hX
  have hpsi1 : |(t.psi1 : ℝ)| ≤ X := by
    rw [hnatAbs_r]
    exact le_trans (Nat.cast_le.mpr (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hbase_nat)))) hX
  have hpsi2 : |(t.psi2 : ℝ)| ≤ X := by
    rw [hnatAbs_r]
    exact le_trans (Nat.cast_le.mpr (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hbase_nat)))) hX
  have hsum_r : (t.theta0 : ℝ) + (t.theta1 : ℝ) + (t.theta2 : ℝ) = -(d : ℝ) * (t.phi : ℝ) := by
    exact_mod_cast ht.plucker_sum
  refine ⟨le_trans hphi hX_le_KX, le_trans hpsi0 hX_le_KX, le_trans hpsi1 hX_le_KX,
    le_trans hpsi2 hX_le_KX, ?_⟩
  fin_cases k
  · have hrem_nat : max t.theta1.natAbs t.theta2.natAbs ≤ t.chamberHeight 0 := le_max_right _ _
    have hth1 : |(t.theta1 : ℝ)| ≤ X := by
      rw [hnatAbs_r]; exact le_trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) hrem_nat)) hX
    have hth2 : |(t.theta2 : ℝ)| ≤ X := by
      rw [hnatAbs_r]; exact le_trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hrem_nat)) hX
    have hth0 : |(t.theta0 : ℝ)| ≤ K * X := by
      have heq : (t.theta0 : ℝ) = -(d : ℝ) * (t.phi : ℝ) - (t.theta1 : ℝ) - (t.theta2 : ℝ) := by
        linarith
      calc |(t.theta0 : ℝ)|
          ≤ |-(d : ℝ) * (t.phi : ℝ) - (t.theta1 : ℝ)| + |(t.theta2 : ℝ)| := by
            rw [heq]; exact abs_sub _ _
        _ ≤ |(d : ℝ)| * |(t.phi : ℝ)| + |(t.theta1 : ℝ)| + |(t.theta2 : ℝ)| := by
            have := abs_sub (-(d : ℝ) * (t.phi : ℝ)) (t.theta1 : ℝ)
            rw [abs_mul, abs_neg] at this; linarith
        _ ≤ |(d : ℝ)| * X + X + X := by nlinarith [abs_nonneg (d : ℝ)]
        _ = K * X := by dsimp [K]; ring
    exact ⟨hth0, le_trans hth1 hX_le_KX, le_trans hth2 hX_le_KX⟩
  · have hrem_nat : max t.theta0.natAbs t.theta2.natAbs ≤ t.chamberHeight 1 := le_max_right _ _
    have hth0 : |(t.theta0 : ℝ)| ≤ X := by
      rw [hnatAbs_r]; exact le_trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) hrem_nat)) hX
    have hth2 : |(t.theta2 : ℝ)| ≤ X := by
      rw [hnatAbs_r]; exact le_trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hrem_nat)) hX
    have hth1 : |(t.theta1 : ℝ)| ≤ K * X := by
      have heq : (t.theta1 : ℝ) = -(d : ℝ) * (t.phi : ℝ) - (t.theta0 : ℝ) - (t.theta2 : ℝ) := by
        linarith
      calc |(t.theta1 : ℝ)|
          ≤ |-(d : ℝ) * (t.phi : ℝ) - (t.theta0 : ℝ)| + |(t.theta2 : ℝ)| := by
            rw [heq]; exact abs_sub _ _
        _ ≤ |(d : ℝ)| * |(t.phi : ℝ)| + |(t.theta0 : ℝ)| + |(t.theta2 : ℝ)| := by
            have := abs_sub (-(d : ℝ) * (t.phi : ℝ)) (t.theta0 : ℝ)
            rw [abs_mul, abs_neg] at this; linarith
        _ ≤ |(d : ℝ)| * X + X + X := by nlinarith [abs_nonneg (d : ℝ)]
        _ = K * X := by dsimp [K]; ring
    exact ⟨le_trans hth0 hX_le_KX, hth1, le_trans hth2 hX_le_KX⟩
  · have hrem_nat : max t.theta0.natAbs t.theta1.natAbs ≤ t.chamberHeight 2 := le_max_right _ _
    have hth0 : |(t.theta0 : ℝ)| ≤ X := by
      rw [hnatAbs_r]; exact le_trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) hrem_nat)) hX
    have hth1 : |(t.theta1 : ℝ)| ≤ X := by
      rw [hnatAbs_r]; exact le_trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hrem_nat)) hX
    have hth2 : |(t.theta2 : ℝ)| ≤ K * X := by
      have heq : (t.theta2 : ℝ) = -(d : ℝ) * (t.phi : ℝ) - (t.theta0 : ℝ) - (t.theta1 : ℝ) := by
        linarith
      calc |(t.theta2 : ℝ)|
          ≤ |-(d : ℝ) * (t.phi : ℝ) - (t.theta0 : ℝ)| + |(t.theta1 : ℝ)| := by
            rw [heq]; exact abs_sub _ _
        _ ≤ |(d : ℝ)| * |(t.phi : ℝ)| + |(t.theta0 : ℝ)| + |(t.theta1 : ℝ)| := by
            have := abs_sub (-(d : ℝ) * (t.phi : ℝ)) (t.theta0 : ℝ)
            rw [abs_mul, abs_neg] at this; linarith
        _ ≤ |(d : ℝ)| * X + X + X := by nlinarith [abs_nonneg (d : ℝ)]
        _ = K * X := by dsimp [K]; ring
    exact ⟨le_trans hth0 hX_le_KX, le_trans hth1 hX_le_KX, hth2⟩

set_option maxHeartbeats 600000 in
/-- Eleven exact degree-1 and degree-2 Plücker inequalities in `log₂` dyadic exponents. -/
private lemma plucker_dyadic_log_bounds {d : ℤ} {k : Fin 3} {X b c0 : ℝ} (hX1 : 1 ≤ X)
    (hb : b = log2R X) (hc0 : c0 = log2R (8 * (|(d : ℝ)| + 2) ^ 4))
    {e : Fin 7 → ℕ} {t : RawTorsor}
    (ht : IsTorsorTuple d t) (hch : (t.chamberHeight k : ℝ) ≤ X) (he : inDyadicBox e t) :
    2 * (e 0 : ℝ) + (e 1 : ℝ) + (e 2 : ℝ) + (e 3 : ℝ) ≤ b + c0 ∧
    (e 0 : ℝ) + (e 1 : ℝ) + (e 2 : ℝ) + (e 3 : ℝ) + (e 4 : ℝ) + (e 5 : ℝ) + (e 6 : ℝ) ≤
      2 * b + c0 ∧
    (e 0 : ℝ) + 2 * (e 1 : ℝ) + (e 4 : ℝ) ≤ b + c0 ∧
    (e 0 : ℝ) + 2 * (e 2 : ℝ) + (e 5 : ℝ) ≤ b + c0 ∧
    (e 0 : ℝ) + 2 * (e 3 : ℝ) + (e 6 : ℝ) ≤ b + c0 ∧
    2 * (e 0 : ℝ) + 2 * (e 2 : ℝ) + 2 * (e 3 : ℝ) + (e 5 : ℝ) + (e 6 : ℝ) ≤ 2 * b + c0 ∧
    2 * (e 0 : ℝ) + 2 * (e 1 : ℝ) + 2 * (e 3 : ℝ) + (e 4 : ℝ) + (e 6 : ℝ) ≤ 2 * b + c0 ∧
    2 * (e 0 : ℝ) + 2 * (e 1 : ℝ) + 2 * (e 2 : ℝ) + (e 4 : ℝ) + (e 5 : ℝ) ≤ 2 * b + c0 ∧
    2 * (e 1 : ℝ) + 2 * (e 4 : ℝ) + (e 5 : ℝ) + (e 6 : ℝ) ≤ 2 * b + c0 ∧
    2 * (e 2 : ℝ) + (e 4 : ℝ) + 2 * (e 5 : ℝ) + (e 6 : ℝ) ≤ 2 * b + c0 ∧
    2 * (e 3 : ℝ) + (e 4 : ℝ) + (e 5 : ℝ) + 2 * (e 6 : ℝ) ≤ 2 * b + c0 ∧
    (∀ i : Fin 7, e i ≤ Nat.log 2 (Nat.floor (8 * (|(d : ℝ)| + 2) ^ 4 * X ^ 2)) + 1) := by
  obtain ⟨hphi_le, hpsi0_le, hpsi1_le, hpsi2_le, hth0_le, hth1_le, hth2_le⟩ :=
    all_plucker_le_of_chamberHeight ht hch
  set K : ℝ := |(d : ℝ)| + 2
  have hK_ge2 : 2 ≤ K := by dsimp [K]; linarith [abs_nonneg (d : ℝ)]
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  set C1 : ℝ := 8 * K ^ 4
  have hC1_pos : 0 < C1 := by dsimp [C1]; positivity
  have hK_le_C1 : K ≤ C1 := by
    dsimp [C1]; have : 1 ≤ K ^ 3 := one_le_pow₀ (by linarith); nlinarith only [hK_ge2, this]
  have h2K_le_C1 : 2 * K ≤ C1 := by
    dsimp [C1]; have : 1 ≤ K ^ 3 := one_le_pow₀ (by linarith); nlinarith only [hK_ge2, this]
  have hK3_le_C1 : K ^ 3 ≤ C1 := by
    have h1 : K ^ 3 * 1 ≤ K ^ 3 * (8 * K) :=
      mul_le_mul_of_nonneg_left (by linarith only [hK_ge2]) (by positivity)
    dsimp [C1]; calc K ^ 3 = K ^ 3 * 1 := by ring
      _ ≤ K ^ 3 * (8 * K) := h1
      _ = 8 * K ^ 4 := by ring
  have hK4_le_C1 : K ^ 4 ≤ C1 := by
    have h1 : 1 * K ^ 4 ≤ 8 * K ^ 4 :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    dsimp [C1]; linarith only [h1]
  rcases ht with ⟨hu0, hw0, hw1, hw2, hm0, hm1, hm2, hsq0, hsq1, hsq2, hlin0, hlin1, hlin2, _⟩
  rcases he with ⟨he0, _, he1, _, he2, _, he3, _, he4, _, he5, _, he6, _⟩
  generalize he0_eq : e 0 = n0 at he0 ⊢
  generalize he1_eq : e 1 = n1 at he1 ⊢
  generalize he2_eq : e 2 = n2 at he2 ⊢
  generalize he3_eq : e 3 = n3 at he3 ⊢
  generalize he4_eq : e 4 = n4 at he4 ⊢
  generalize he5_eq : e 5 = n5 at he5 ⊢
  generalize he6_eq : e 6 = n6 at he6 ⊢
  have hcast_ge : ∀ (n : ℕ) (z : ℤ), 2 ^ n ≤ z.natAbs → ((2 ^ n : ℕ) : ℝ) ≤ |(z : ℝ)| :=
    fun n z h => by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast h
  have h0 := hcast_ge n0 t.u0 he0
  have h1 := hcast_ge n1 t.w0 he1
  have h2 := hcast_ge n2 t.w1 he2
  have h3 := hcast_ge n3 t.w2 he3
  have h4 := hcast_ge n4 t.m0 he4
  have h5 := hcast_ge n5 t.m1 he5
  have h6 := hcast_ge n6 t.m2 he6
  have hlog_step1 : ∀ N : ℕ, ((2 ^ N : ℕ) : ℝ) ≤ C1 * X → (N : ℝ) ≤ b + c0 := fun N hle => by
    have := log2R_le_log2R (by positivity : (0 : ℝ) < (2 ^ N : ℕ)) hle
    rw [log2R_two_pow, log2R_mul hC1_pos hX_pos] at this
    rw [hb, hc0]; dsimp [C1, K] at this ⊢; linarith only [this]
  have hlog_step2 : ∀ N : ℕ, ((2 ^ N : ℕ) : ℝ) ≤ C1 * X ^ 2 → (N : ℝ) ≤ 2 * b + c0 :=
    fun N hle => by
      have := log2R_le_log2R (by positivity : (0 : ℝ) < (2 ^ N : ℕ)) hle
      rw [log2R_two_pow, log2R_mul hC1_pos (sq_pos_of_pos hX_pos), sq,
        log2R_mul hX_pos hX_pos] at this
      rw [hb, hc0]; dsimp [C1, K] at this ⊢; linarith only [this]
  have hsq0_r : (t.s0 : ℝ) ^ 2 - (d : ℝ) * (t.u0 : ℝ) ^ 2 * (t.w0 : ℝ) ^ 2 =
      (t.m1 : ℝ) * (t.m2 : ℝ) := by exact_mod_cast hsq0
  have hsq1_r : (t.s1 : ℝ) ^ 2 - (d : ℝ) * (t.u0 : ℝ) ^ 2 * (t.w1 : ℝ) ^ 2 =
      (t.m0 : ℝ) * (t.m2 : ℝ) := by exact_mod_cast hsq1
  have hsq2_r : (t.s2 : ℝ) ^ 2 - (d : ℝ) * (t.u0 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2 =
      (t.m0 : ℝ) * (t.m1 : ℝ) := by exact_mod_cast hsq2
  have hlin0_r : (t.w1 : ℝ) * t.s2 + (t.w2 : ℝ) * t.s1 = (t.m0 : ℝ) * t.w0 := by
    exact_mod_cast hlin0
  have hlin1_r : (t.w0 : ℝ) * t.s2 + (t.w2 : ℝ) * t.s0 = (t.m1 : ℝ) * t.w1 := by
    exact_mod_cast hlin1
  have hlin2_r : (t.w0 : ℝ) * t.s1 + (t.w1 : ℝ) * t.s0 = (t.m2 : ℝ) * t.w2 := by
    exact_mod_cast hlin2
  have hm_Phi : ((2 ^ (2 * n0 + n1 + n2 + n3) : ℕ) : ℝ) ≤ C1 * X := by
    calc ((2 ^ (2 * n0 + n1 + n2 + n3) : ℕ) : ℝ)
        = ((2 ^ n0 : ℕ) : ℝ) ^ 2 * ((2 ^ n1 : ℕ) : ℝ) * ((2 ^ n2 : ℕ) : ℝ) *
            ((2 ^ n3 : ℕ) : ℝ) := by simp only [pow_add, two_mul, Nat.cast_mul]; ring
      _ ≤ |(t.u0 : ℝ)| ^ 2 * |(t.w0 : ℝ)| * |(t.w1 : ℝ)| * |(t.w2 : ℝ)| := by gcongr
      _ = |(t.phi : ℝ)| := by
          unfold RawTorsor.phi; push_cast
          rw [abs_mul, abs_mul, abs_mul, abs_pow]
      _ ≤ K * X := hphi_le
      _ ≤ C1 * X := mul_le_mul_of_nonneg_right hK_le_C1 hX_pos.le
  have hprod_val : |(t.u0 : ℝ)| * |(t.w0 : ℝ)| * |(t.w1 : ℝ)| * |(t.w2 : ℝ)| *
      |(t.m0 : ℝ)| * |(t.m1 : ℝ)| * |(t.m2 : ℝ)| ≤ C1 * X ^ 2 := by
    have hid : (t.u0 : ℝ) * ((t.m0 : ℝ) * t.w0) * ((t.m1 : ℝ) * t.w1) * ((t.m2 : ℝ) * t.w2) =
        ((t.psi0 : ℝ) + t.psi1) * t.theta2 + ((t.psi0 : ℝ) + t.psi2) * t.theta1 +
          ((t.psi1 : ℝ) + t.psi2) * t.theta0 + 2 * (t.psi0 : ℝ) * t.theta0 := by
      rw [← hlin0_r, ← hlin1_r, ← hlin2_r]
      unfold RawTorsor.psi0 RawTorsor.psi1 RawTorsor.psi2
        RawTorsor.theta0 RawTorsor.theta1 RawTorsor.theta2
      push_cast; ring
    have habs_lhs : |(t.u0 : ℝ) * ((t.m0 : ℝ) * t.w0) * ((t.m1 : ℝ) * t.w1) * ((t.m2 : ℝ) * t.w2)| =
        |(t.u0 : ℝ)| * |(t.w0 : ℝ)| * |(t.w1 : ℝ)| * |(t.w2 : ℝ)| *
          |(t.m0 : ℝ)| * |(t.m1 : ℝ)| * |(t.m2 : ℝ)| := by
      have : (t.u0 : ℝ) * ((t.m0 : ℝ) * t.w0) * ((t.m1 : ℝ) * t.w1) * ((t.m2 : ℝ) * t.w2) =
          (t.u0 : ℝ) * t.w0 * t.w1 * t.w2 * t.m0 * t.m1 * t.m2 := by ring
      rw [this]; simp only [abs_mul]
    rw [← habs_lhs, hid]
    have htri : |((t.psi0 : ℝ) + t.psi1) * t.theta2 + ((t.psi0 : ℝ) + t.psi2) * t.theta1 +
          ((t.psi1 : ℝ) + t.psi2) * t.theta0 + 2 * (t.psi0 : ℝ) * t.theta0| ≤
        (|(t.psi0 : ℝ)| + |(t.psi1 : ℝ)|) * |(t.theta2 : ℝ)| +
          (|(t.psi0 : ℝ)| + |(t.psi2 : ℝ)|) * |(t.theta1 : ℝ)| +
          (|(t.psi1 : ℝ)| + |(t.psi2 : ℝ)|) * |(t.theta0 : ℝ)| +
          2 * |(t.psi0 : ℝ)| * |(t.theta0 : ℝ)| := by
      have h_a := abs_add_le
        (((t.psi0 : ℝ) + t.psi1) * t.theta2 + ((t.psi0 : ℝ) + t.psi2) * t.theta1 +
          ((t.psi1 : ℝ) + t.psi2) * t.theta0) (2 * (t.psi0 : ℝ) * t.theta0)
      have h_b := abs_add_le
        (((t.psi0 : ℝ) + t.psi1) * t.theta2 + ((t.psi0 : ℝ) + t.psi2) * t.theta1)
        (((t.psi1 : ℝ) + t.psi2) * t.theta0)
      have h_c := abs_add_le
        (((t.psi0 : ℝ) + t.psi1) * t.theta2) (((t.psi0 : ℝ) + t.psi2) * t.theta1)
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h_a h_b h_c
      have h12 := mul_le_mul_of_nonneg_right (abs_add_le (t.psi0 : ℝ) t.psi1)
        (abs_nonneg (t.theta2 : ℝ))
      have h13 := mul_le_mul_of_nonneg_right (abs_add_le (t.psi0 : ℝ) t.psi2)
        (abs_nonneg (t.theta1 : ℝ))
      have h23 := mul_le_mul_of_nonneg_right (abs_add_le (t.psi1 : ℝ) t.psi2)
        (abs_nonneg (t.theta0 : ℝ))
      linarith only [h_a, h_b, h_c, h12, h13, h23]
    have h8 : (|(t.psi0 : ℝ)| + |(t.psi1 : ℝ)|) * |(t.theta2 : ℝ)| +
          (|(t.psi0 : ℝ)| + |(t.psi2 : ℝ)|) * |(t.theta1 : ℝ)| +
          (|(t.psi1 : ℝ)| + |(t.psi2 : ℝ)|) * |(t.theta0 : ℝ)| +
          2 * |(t.psi0 : ℝ)| * |(t.theta0 : ℝ)| ≤ 8 * (K * X) * (K * X) := by
      have ht2 := mul_le_mul (add_le_add hpsi0_le hpsi1_le) hth2_le (abs_nonneg _) (by positivity)
      have ht1 := mul_le_mul (add_le_add hpsi0_le hpsi2_le) hth1_le (abs_nonneg _) (by positivity)
      have ht0 := mul_le_mul (add_le_add hpsi1_le hpsi2_le) hth0_le (abs_nonneg _) (by positivity)
      have ht00 := mul_le_mul hpsi0_le hth0_le (abs_nonneg _) (by positivity)
      linarith only [ht2, ht1, ht0, ht00]
    have hK2_le : 8 * (K * X) * (K * X) ≤ C1 * X ^ 2 := by
      have hK2_4 : K ^ 2 * 1 ≤ K ^ 2 * K ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hK_ge2]) (sq_nonneg K)
      have h1 : 8 * (K * X) * (K * X) = 8 * (K ^ 2 * 1) * X ^ 2 := by ring
      have h2 : C1 * X ^ 2 = 8 * (K ^ 2 * K ^ 2) * X ^ 2 := by dsimp [C1]; ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hK2_4 (by norm_num)) (sq_nonneg X)
    exact le_trans htri (le_trans h8 hK2_le)
  have hm_Prod : ((2 ^ (n0 + n1 + n2 + n3 + n4 + n5 + n6) : ℕ) : ℝ) ≤ C1 * X ^ 2 := by
    calc ((2 ^ (n0 + n1 + n2 + n3 + n4 + n5 + n6) : ℕ) : ℝ)
        = ((2 ^ n0 : ℕ) : ℝ) * ((2 ^ n1 : ℕ) : ℝ) * ((2 ^ n2 : ℕ) : ℝ) *
            ((2 ^ n3 : ℕ) : ℝ) * ((2 ^ n4 : ℕ) : ℝ) * ((2 ^ n5 : ℕ) : ℝ) *
            ((2 ^ n6 : ℕ) : ℝ) := by simp only [pow_add, Nat.cast_mul]
      _ ≤ |(t.u0 : ℝ)| * |(t.w0 : ℝ)| * |(t.w1 : ℝ)| * |(t.w2 : ℝ)| *
            |(t.m0 : ℝ)| * |(t.m1 : ℝ)| * |(t.m2 : ℝ)| := by gcongr
      _ ≤ C1 * X ^ 2 := hprod_val
  have hm_L0 : ((2 ^ (n0 + 2 * n1 + n4) : ℕ) : ℝ) ≤ C1 * X := by
    have hid : (t.u0 : ℝ) * (t.w0 : ℝ) * ((t.m0 : ℝ) * t.w0) = (t.psi1 : ℝ) + t.psi2 := by
      rw [← hlin0_r]; unfold RawTorsor.psi1 RawTorsor.psi2; push_cast; ring
    have hle : |(t.u0 : ℝ)| * |(t.w0 : ℝ)| ^ 2 * |(t.m0 : ℝ)| ≤ 2 * K * X := by
      calc |(t.u0 : ℝ)| * |(t.w0 : ℝ)| ^ 2 * |(t.m0 : ℝ)|
          = |(t.u0 : ℝ) * (t.w0 : ℝ) * ((t.m0 : ℝ) * t.w0)| := by
            have : (t.u0 : ℝ) * (t.w0 : ℝ) * ((t.m0 : ℝ) * t.w0) =
                (t.u0 : ℝ) * (t.w0 : ℝ) ^ 2 * (t.m0 : ℝ) := by ring
            rw [this, abs_mul, abs_mul, abs_pow]
        _ = |(t.psi1 : ℝ) + t.psi2| := by rw [hid]
        _ ≤ |(t.psi1 : ℝ)| + |(t.psi2 : ℝ)| := abs_add_le _ _
        _ ≤ 2 * K * X := by linarith only [hpsi0_le, hpsi1_le, hpsi2_le]
    calc ((2 ^ (n0 + 2 * n1 + n4) : ℕ) : ℝ)
        = ((2 ^ n0 : ℕ) : ℝ) * ((2 ^ n1 : ℕ) : ℝ) ^ 2 * ((2 ^ n4 : ℕ) : ℝ) := by
          simp only [pow_add, two_mul, Nat.cast_mul]; ring
      _ ≤ |(t.u0 : ℝ)| * |(t.w0 : ℝ)| ^ 2 * |(t.m0 : ℝ)| := by gcongr
      _ ≤ 2 * K * X := hle
      _ ≤ C1 * X := mul_le_mul_of_nonneg_right h2K_le_C1 hX_pos.le
  have hm_L1 : ((2 ^ (n0 + 2 * n2 + n5) : ℕ) : ℝ) ≤ C1 * X := by
    have hid : (t.u0 : ℝ) * (t.w1 : ℝ) * ((t.m1 : ℝ) * t.w1) = (t.psi0 : ℝ) + t.psi2 := by
      rw [← hlin1_r]; unfold RawTorsor.psi0 RawTorsor.psi2; push_cast; ring
    have hle : |(t.u0 : ℝ)| * |(t.w1 : ℝ)| ^ 2 * |(t.m1 : ℝ)| ≤ 2 * K * X := by
      calc |(t.u0 : ℝ)| * |(t.w1 : ℝ)| ^ 2 * |(t.m1 : ℝ)|
          = |(t.u0 : ℝ) * (t.w1 : ℝ) * ((t.m1 : ℝ) * t.w1)| := by
            have : (t.u0 : ℝ) * (t.w1 : ℝ) * ((t.m1 : ℝ) * t.w1) =
                (t.u0 : ℝ) * (t.w1 : ℝ) ^ 2 * (t.m1 : ℝ) := by ring
            rw [this, abs_mul, abs_mul, abs_pow]
        _ = |(t.psi0 : ℝ) + t.psi2| := by rw [hid]
        _ ≤ |(t.psi0 : ℝ)| + |(t.psi2 : ℝ)| := abs_add_le _ _
        _ ≤ 2 * K * X := by linarith only [hpsi0_le, hpsi1_le, hpsi2_le]
    calc ((2 ^ (n0 + 2 * n2 + n5) : ℕ) : ℝ)
        = ((2 ^ n0 : ℕ) : ℝ) * ((2 ^ n2 : ℕ) : ℝ) ^ 2 * ((2 ^ n5 : ℕ) : ℝ) := by
          simp only [pow_add, two_mul, Nat.cast_mul]; ring
      _ ≤ |(t.u0 : ℝ)| * |(t.w1 : ℝ)| ^ 2 * |(t.m1 : ℝ)| := by gcongr
      _ ≤ 2 * K * X := hle
      _ ≤ C1 * X := mul_le_mul_of_nonneg_right h2K_le_C1 hX_pos.le
  have hm_L2 : ((2 ^ (n0 + 2 * n3 + n6) : ℕ) : ℝ) ≤ C1 * X := by
    have hid : (t.u0 : ℝ) * (t.w2 : ℝ) * ((t.m2 : ℝ) * t.w2) = (t.psi0 : ℝ) + t.psi1 := by
      rw [← hlin2_r]; unfold RawTorsor.psi0 RawTorsor.psi1; push_cast; ring
    have hle : |(t.u0 : ℝ)| * |(t.w2 : ℝ)| ^ 2 * |(t.m2 : ℝ)| ≤ 2 * K * X := by
      calc |(t.u0 : ℝ)| * |(t.w2 : ℝ)| ^ 2 * |(t.m2 : ℝ)|
          = |(t.u0 : ℝ) * (t.w2 : ℝ) * ((t.m2 : ℝ) * t.w2)| := by
            have : (t.u0 : ℝ) * (t.w2 : ℝ) * ((t.m2 : ℝ) * t.w2) =
                (t.u0 : ℝ) * (t.w2 : ℝ) ^ 2 * (t.m2 : ℝ) := by ring
            rw [this, abs_mul, abs_mul, abs_pow]
        _ = |(t.psi0 : ℝ) + t.psi1| := by rw [hid]
        _ ≤ |(t.psi0 : ℝ)| + |(t.psi1 : ℝ)| := abs_add_le _ _
        _ ≤ 2 * K * X := by linarith only [hpsi0_le, hpsi1_le, hpsi2_le]
    calc ((2 ^ (n0 + 2 * n3 + n6) : ℕ) : ℝ)
        = ((2 ^ n0 : ℕ) : ℝ) * ((2 ^ n3 : ℕ) : ℝ) ^ 2 * ((2 ^ n6 : ℕ) : ℝ) := by
          simp only [pow_add, two_mul, Nat.cast_mul]; ring
      _ ≤ |(t.u0 : ℝ)| * |(t.w2 : ℝ)| ^ 2 * |(t.m2 : ℝ)| := by gcongr
      _ ≤ 2 * K * X := hle
      _ ≤ C1 * X := mul_le_mul_of_nonneg_right h2K_le_C1 hX_pos.le
  have hm_Q0 : ((2 ^ (2 * n0 + 2 * n2 + 2 * n3 + n5 + n6) : ℕ) : ℝ) ≤ C1 * X ^ 2 := by
    have hid : (t.u0 : ℝ) ^ 2 * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2 * ((t.m1 : ℝ) * t.m2) =
        (t.psi0 : ℝ) ^ 2 - (d : ℝ) * (t.phi : ℝ) ^ 2 := by
      rw [← hsq0_r]; unfold RawTorsor.psi0 RawTorsor.phi; push_cast; ring
    have hle : |(t.u0 : ℝ)| ^ 2 * |(t.w1 : ℝ)| ^ 2 * |(t.w2 : ℝ)| ^ 2 *
        |(t.m1 : ℝ)| * |(t.m2 : ℝ)| ≤ K ^ 3 * X ^ 2 := by
      calc |(t.u0 : ℝ)| ^ 2 * |(t.w1 : ℝ)| ^ 2 * |(t.w2 : ℝ)| ^ 2 *
            |(t.m1 : ℝ)| * |(t.m2 : ℝ)|
          = |(t.u0 : ℝ) ^ 2 * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2 * ((t.m1 : ℝ) * t.m2)| := by
            simp only [abs_mul, abs_pow]; ring
        _ = |(t.psi0 : ℝ) ^ 2 - (d : ℝ) * (t.phi : ℝ) ^ 2| := by rw [hid]
        _ ≤ |(t.psi0 : ℝ)| ^ 2 + |(d : ℝ)| * |(t.phi : ℝ)| ^ 2 := by
            have := abs_sub ((t.psi0 : ℝ) ^ 2) ((d : ℝ) * (t.phi : ℝ) ^ 2)
            rw [abs_pow, abs_mul, abs_pow] at this; exact this
        _ ≤ (K * X) ^ 2 + |(d : ℝ)| * (K * X) ^ 2 := by gcongr
        _ ≤ K ^ 3 * X ^ 2 := by
            have : 1 + |(d : ℝ)| ≤ K := by dsimp [K]; linarith only [abs_nonneg (d : ℝ)]
            have hKX2 : 0 ≤ (K * X) ^ 2 := sq_nonneg _
            have h1 : (K * X) ^ 2 + |(d : ℝ)| * (K * X) ^ 2 = (1 + |(d : ℝ)|) * (K ^ 2 * X ^ 2) := by ring
            rw [h1, show K ^ 3 * X ^ 2 = K * (K ^ 2 * X ^ 2) by ring]
            exact mul_le_mul_of_nonneg_right this (by positivity)
    calc ((2 ^ (2 * n0 + 2 * n2 + 2 * n3 + n5 + n6) : ℕ) : ℝ)
        = ((2 ^ n0 : ℕ) : ℝ) ^ 2 * ((2 ^ n2 : ℕ) : ℝ) ^ 2 * ((2 ^ n3 : ℕ) : ℝ) ^ 2 *
            ((2 ^ n5 : ℕ) : ℝ) * ((2 ^ n6 : ℕ) : ℝ) := by simp only [pow_add, two_mul, Nat.cast_mul]; ring
      _ ≤ |(t.u0 : ℝ)| ^ 2 * |(t.w1 : ℝ)| ^ 2 * |(t.w2 : ℝ)| ^ 2 *
            |(t.m1 : ℝ)| * |(t.m2 : ℝ)| := by gcongr
      _ ≤ K ^ 3 * X ^ 2 := hle
      _ ≤ C1 * X ^ 2 := mul_le_mul_of_nonneg_right hK3_le_C1 (sq_nonneg X)
  have hm_Q1 : ((2 ^ (2 * n0 + 2 * n1 + 2 * n3 + n4 + n6) : ℕ) : ℝ) ≤ C1 * X ^ 2 := by
    have hid : (t.u0 : ℝ) ^ 2 * (t.w0 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2 * ((t.m0 : ℝ) * t.m2) =
        (t.psi1 : ℝ) ^ 2 - (d : ℝ) * (t.phi : ℝ) ^ 2 := by
      rw [← hsq1_r]; unfold RawTorsor.psi1 RawTorsor.phi; push_cast; ring
    have hle : |(t.u0 : ℝ)| ^ 2 * |(t.w0 : ℝ)| ^ 2 * |(t.w2 : ℝ)| ^ 2 *
        |(t.m0 : ℝ)| * |(t.m2 : ℝ)| ≤ K ^ 3 * X ^ 2 := by
      calc |(t.u0 : ℝ)| ^ 2 * |(t.w0 : ℝ)| ^ 2 * |(t.w2 : ℝ)| ^ 2 *
            |(t.m0 : ℝ)| * |(t.m2 : ℝ)|
          = |(t.u0 : ℝ) ^ 2 * (t.w0 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2 * ((t.m0 : ℝ) * t.m2)| := by
            simp only [abs_mul, abs_pow]; ring
        _ = |(t.psi1 : ℝ) ^ 2 - (d : ℝ) * (t.phi : ℝ) ^ 2| := by rw [hid]
        _ ≤ |(t.psi1 : ℝ)| ^ 2 + |(d : ℝ)| * |(t.phi : ℝ)| ^ 2 := by
            have := abs_sub ((t.psi1 : ℝ) ^ 2) ((d : ℝ) * (t.phi : ℝ) ^ 2)
            rw [abs_pow, abs_mul, abs_pow] at this; exact this
        _ ≤ (K * X) ^ 2 + |(d : ℝ)| * (K * X) ^ 2 := by gcongr
        _ ≤ K ^ 3 * X ^ 2 := by
            have : 1 + |(d : ℝ)| ≤ K := by dsimp [K]; linarith only [abs_nonneg (d : ℝ)]
            have hKX2 : 0 ≤ (K * X) ^ 2 := sq_nonneg _
            have h1 : (K * X) ^ 2 + |(d : ℝ)| * (K * X) ^ 2 = (1 + |(d : ℝ)|) * (K ^ 2 * X ^ 2) := by ring
            rw [h1, show K ^ 3 * X ^ 2 = K * (K ^ 2 * X ^ 2) by ring]
            exact mul_le_mul_of_nonneg_right this (by positivity)
    calc ((2 ^ (2 * n0 + 2 * n1 + 2 * n3 + n4 + n6) : ℕ) : ℝ)
        = ((2 ^ n0 : ℕ) : ℝ) ^ 2 * ((2 ^ n1 : ℕ) : ℝ) ^ 2 * ((2 ^ n3 : ℕ) : ℝ) ^ 2 *
            ((2 ^ n4 : ℕ) : ℝ) * ((2 ^ n6 : ℕ) : ℝ) := by simp only [pow_add, two_mul, Nat.cast_mul]; ring
      _ ≤ |(t.u0 : ℝ)| ^ 2 * |(t.w0 : ℝ)| ^ 2 * |(t.w2 : ℝ)| ^ 2 *
            |(t.m0 : ℝ)| * |(t.m2 : ℝ)| := by gcongr
      _ ≤ K ^ 3 * X ^ 2 := hle
      _ ≤ C1 * X ^ 2 := mul_le_mul_of_nonneg_right hK3_le_C1 (sq_nonneg X)
  have hm_Q2 : ((2 ^ (2 * n0 + 2 * n1 + 2 * n2 + n4 + n5) : ℕ) : ℝ) ≤ C1 * X ^ 2 := by
    have hid : (t.u0 : ℝ) ^ 2 * (t.w0 : ℝ) ^ 2 * (t.w1 : ℝ) ^ 2 * ((t.m0 : ℝ) * t.m1) =
        (t.psi2 : ℝ) ^ 2 - (d : ℝ) * (t.phi : ℝ) ^ 2 := by
      rw [← hsq2_r]; unfold RawTorsor.psi2 RawTorsor.phi; push_cast; ring
    have hle : |(t.u0 : ℝ)| ^ 2 * |(t.w0 : ℝ)| ^ 2 * |(t.w1 : ℝ)| ^ 2 *
        |(t.m0 : ℝ)| * |(t.m1 : ℝ)| ≤ K ^ 3 * X ^ 2 := by
      calc |(t.u0 : ℝ)| ^ 2 * |(t.w0 : ℝ)| ^ 2 * |(t.w1 : ℝ)| ^ 2 *
            |(t.m0 : ℝ)| * |(t.m1 : ℝ)|
          = |(t.u0 : ℝ) ^ 2 * (t.w0 : ℝ) ^ 2 * (t.w1 : ℝ) ^ 2 * ((t.m0 : ℝ) * t.m1)| := by
            simp only [abs_mul, abs_pow]; ring
        _ = |(t.psi2 : ℝ) ^ 2 - (d : ℝ) * (t.phi : ℝ) ^ 2| := by rw [hid]
        _ ≤ |(t.psi2 : ℝ)| ^ 2 + |(d : ℝ)| * |(t.phi : ℝ)| ^ 2 := by
            have := abs_sub ((t.psi2 : ℝ) ^ 2) ((d : ℝ) * (t.phi : ℝ) ^ 2)
            rw [abs_pow, abs_mul, abs_pow] at this; exact this
        _ ≤ (K * X) ^ 2 + |(d : ℝ)| * (K * X) ^ 2 := by gcongr
        _ ≤ K ^ 3 * X ^ 2 := by
            have : 1 + |(d : ℝ)| ≤ K := by dsimp [K]; linarith only [abs_nonneg (d : ℝ)]
            have hKX2 : 0 ≤ (K * X) ^ 2 := sq_nonneg _
            have h1 : (K * X) ^ 2 + |(d : ℝ)| * (K * X) ^ 2 = (1 + |(d : ℝ)|) * (K ^ 2 * X ^ 2) := by ring
            rw [h1, show K ^ 3 * X ^ 2 = K * (K ^ 2 * X ^ 2) by ring]
            exact mul_le_mul_of_nonneg_right this (by positivity)
    calc ((2 ^ (2 * n0 + 2 * n1 + 2 * n2 + n4 + n5) : ℕ) : ℝ)
        = ((2 ^ n0 : ℕ) : ℝ) ^ 2 * ((2 ^ n1 : ℕ) : ℝ) ^ 2 * ((2 ^ n2 : ℕ) : ℝ) ^ 2 *
            ((2 ^ n4 : ℕ) : ℝ) * ((2 ^ n5 : ℕ) : ℝ) := by simp only [pow_add, two_mul, Nat.cast_mul]; ring
      _ ≤ |(t.u0 : ℝ)| ^ 2 * |(t.w0 : ℝ)| ^ 2 * |(t.w1 : ℝ)| ^ 2 *
            |(t.m0 : ℝ)| * |(t.m1 : ℝ)| := by gcongr
      _ ≤ K ^ 3 * X ^ 2 := hle
      _ ≤ C1 * X ^ 2 := mul_le_mul_of_nonneg_right hK3_le_C1 (sq_nonneg X)
  have hm_T0 : ((2 ^ (2 * n1 + 2 * n4 + n5 + n6) : ℕ) : ℝ) ≤ C1 * X ^ 2 := by
    have hid : (t.w0 : ℝ) ^ 2 * ((t.m0 : ℝ) * t.m2) * ((t.m0 : ℝ) * t.m1) =
        (t.theta0 : ℝ) ^ 2 - (d : ℝ) * (t.psi1 : ℝ) ^ 2 - (d : ℝ) * (t.psi2 : ℝ) ^ 2 +
          (d : ℝ) ^ 2 * (t.phi : ℝ) ^ 2 := by
      rw [← hsq1_r, ← hsq2_r]
      unfold RawTorsor.theta0 RawTorsor.psi1 RawTorsor.psi2 RawTorsor.phi; push_cast; ring
    have hle : |(t.w0 : ℝ)| ^ 2 * |(t.m0 : ℝ)| ^ 2 * |(t.m1 : ℝ)| * |(t.m2 : ℝ)| ≤
        K ^ 4 * X ^ 2 := by
      calc |(t.w0 : ℝ)| ^ 2 * |(t.m0 : ℝ)| ^ 2 * |(t.m1 : ℝ)| * |(t.m2 : ℝ)|
          = |(t.w0 : ℝ) ^ 2 * ((t.m0 : ℝ) * t.m2) * ((t.m0 : ℝ) * t.m1)| := by
            have : (t.w0 : ℝ) ^ 2 * ((t.m0 : ℝ) * t.m2) * ((t.m0 : ℝ) * t.m1) =
                (t.w0 : ℝ) ^ 2 * (t.m0 : ℝ) ^ 2 * t.m1 * t.m2 := by ring
            rw [this]; simp only [abs_mul, abs_pow]
        _ = |(t.theta0 : ℝ) ^ 2 - (d : ℝ) * (t.psi1 : ℝ) ^ 2 - (d : ℝ) * (t.psi2 : ℝ) ^ 2 +
              (d : ℝ) ^ 2 * (t.phi : ℝ) ^ 2| := by rw [hid]
        _ ≤ |(t.theta0 : ℝ)| ^ 2 + |(d : ℝ)| * |(t.psi1 : ℝ)| ^ 2 +
              |(d : ℝ)| * |(t.psi2 : ℝ)| ^ 2 + |(d : ℝ)| ^ 2 * |(t.phi : ℝ)| ^ 2 := by
            have h_a := abs_add_le
              ((t.theta0 : ℝ) ^ 2 - (d : ℝ) * (t.psi1 : ℝ) ^ 2 - (d : ℝ) * (t.psi2 : ℝ) ^ 2)
              ((d : ℝ) ^ 2 * (t.phi : ℝ) ^ 2)
            have h_b := abs_sub
              ((t.theta0 : ℝ) ^ 2 - (d : ℝ) * (t.psi1 : ℝ) ^ 2)
              ((d : ℝ) * (t.psi2 : ℝ) ^ 2)
            have h_c := abs_sub ((t.theta0 : ℝ) ^ 2) ((d : ℝ) * (t.psi1 : ℝ) ^ 2)
            simp only [abs_mul, abs_pow] at h_a h_b h_c; linarith only [h_a, h_b, h_c]
        _ ≤ (K * X) ^ 2 + |(d : ℝ)| * (K * X) ^ 2 + |(d : ℝ)| * (K * X) ^ 2 +
              |(d : ℝ)| ^ 2 * (K * X) ^ 2 := by gcongr
        _ ≤ K ^ 4 * X ^ 2 := by
            have : 1 + 2 * |(d : ℝ)| + |(d : ℝ)| ^ 2 ≤ K ^ 2 := by dsimp [K]; nlinarith only [abs_nonneg (d : ℝ)]
            have h1 : (K * X) ^ 2 + |(d : ℝ)| * (K * X) ^ 2 + |(d : ℝ)| * (K * X) ^ 2 + |(d : ℝ)| ^ 2 * (K * X) ^ 2 = (1 + 2 * |(d : ℝ)| + |(d : ℝ)| ^ 2) * (K ^ 2 * X ^ 2) := by ring
            rw [h1, show K ^ 4 * X ^ 2 = K ^ 2 * (K ^ 2 * X ^ 2) by ring]
            exact mul_le_mul_of_nonneg_right this (by positivity)
    calc ((2 ^ (2 * n1 + 2 * n4 + n5 + n6) : ℕ) : ℝ)
        = ((2 ^ n1 : ℕ) : ℝ) ^ 2 * ((2 ^ n4 : ℕ) : ℝ) ^ 2 *
            ((2 ^ n5 : ℕ) : ℝ) * ((2 ^ n6 : ℕ) : ℝ) := by simp only [pow_add, two_mul, Nat.cast_mul]; ring
      _ ≤ |(t.w0 : ℝ)| ^ 2 * |(t.m0 : ℝ)| ^ 2 * |(t.m1 : ℝ)| * |(t.m2 : ℝ)| := by gcongr
      _ ≤ K ^ 4 * X ^ 2 := hle
      _ ≤ C1 * X ^ 2 := mul_le_mul_of_nonneg_right hK4_le_C1 (sq_nonneg X)
  have hm_T1 : ((2 ^ (2 * n2 + n4 + 2 * n5 + n6) : ℕ) : ℝ) ≤ C1 * X ^ 2 := by
    have hid : (t.w1 : ℝ) ^ 2 * ((t.m1 : ℝ) * t.m2) * ((t.m0 : ℝ) * t.m1) =
        (t.theta1 : ℝ) ^ 2 - (d : ℝ) * (t.psi0 : ℝ) ^ 2 - (d : ℝ) * (t.psi2 : ℝ) ^ 2 +
          (d : ℝ) ^ 2 * (t.phi : ℝ) ^ 2 := by
      rw [← hsq0_r, ← hsq2_r]
      unfold RawTorsor.theta1 RawTorsor.psi0 RawTorsor.psi2 RawTorsor.phi; push_cast; ring
    have hle : |(t.w1 : ℝ)| ^ 2 * |(t.m0 : ℝ)| * |(t.m1 : ℝ)| ^ 2 * |(t.m2 : ℝ)| ≤
        K ^ 4 * X ^ 2 := by
      calc |(t.w1 : ℝ)| ^ 2 * |(t.m0 : ℝ)| * |(t.m1 : ℝ)| ^ 2 * |(t.m2 : ℝ)|
          = |(t.w1 : ℝ) ^ 2 * ((t.m1 : ℝ) * t.m2) * ((t.m0 : ℝ) * t.m1)| := by
            have : (t.w1 : ℝ) ^ 2 * ((t.m1 : ℝ) * t.m2) * ((t.m0 : ℝ) * t.m1) =
                (t.w1 : ℝ) ^ 2 * t.m0 * (t.m1 : ℝ) ^ 2 * t.m2 := by ring
            rw [this]; simp only [abs_mul, abs_pow]
        _ = |(t.theta1 : ℝ) ^ 2 - (d : ℝ) * (t.psi0 : ℝ) ^ 2 - (d : ℝ) * (t.psi2 : ℝ) ^ 2 +
              (d : ℝ) ^ 2 * (t.phi : ℝ) ^ 2| := by rw [hid]
        _ ≤ |(t.theta1 : ℝ)| ^ 2 + |(d : ℝ)| * |(t.psi0 : ℝ)| ^ 2 +
              |(d : ℝ)| * |(t.psi2 : ℝ)| ^ 2 + |(d : ℝ)| ^ 2 * |(t.phi : ℝ)| ^ 2 := by
            have h_a := abs_add_le
              ((t.theta1 : ℝ) ^ 2 - (d : ℝ) * (t.psi0 : ℝ) ^ 2 - (d : ℝ) * (t.psi2 : ℝ) ^ 2)
              ((d : ℝ) ^ 2 * (t.phi : ℝ) ^ 2)
            have h_b := abs_sub
              ((t.theta1 : ℝ) ^ 2 - (d : ℝ) * (t.psi0 : ℝ) ^ 2)
              ((d : ℝ) * (t.psi2 : ℝ) ^ 2)
            have h_c := abs_sub ((t.theta1 : ℝ) ^ 2) ((d : ℝ) * (t.psi0 : ℝ) ^ 2)
            simp only [abs_mul, abs_pow] at h_a h_b h_c; linarith only [h_a, h_b, h_c]
        _ ≤ (K * X) ^ 2 + |(d : ℝ)| * (K * X) ^ 2 + |(d : ℝ)| * (K * X) ^ 2 +
              |(d : ℝ)| ^ 2 * (K * X) ^ 2 := by gcongr
        _ ≤ K ^ 4 * X ^ 2 := by
            have : 1 + 2 * |(d : ℝ)| + |(d : ℝ)| ^ 2 ≤ K ^ 2 := by dsimp [K]; nlinarith only [abs_nonneg (d : ℝ)]
            have h1 : (K * X) ^ 2 + |(d : ℝ)| * (K * X) ^ 2 + |(d : ℝ)| * (K * X) ^ 2 + |(d : ℝ)| ^ 2 * (K * X) ^ 2 = (1 + 2 * |(d : ℝ)| + |(d : ℝ)| ^ 2) * (K ^ 2 * X ^ 2) := by ring
            rw [h1, show K ^ 4 * X ^ 2 = K ^ 2 * (K ^ 2 * X ^ 2) by ring]
            exact mul_le_mul_of_nonneg_right this (by positivity)
    calc ((2 ^ (2 * n2 + n4 + 2 * n5 + n6) : ℕ) : ℝ)
        = ((2 ^ n2 : ℕ) : ℝ) ^ 2 * ((2 ^ n4 : ℕ) : ℝ) *
            ((2 ^ n5 : ℕ) : ℝ) ^ 2 * ((2 ^ n6 : ℕ) : ℝ) := by simp only [pow_add, two_mul, Nat.cast_mul]; ring
      _ ≤ |(t.w1 : ℝ)| ^ 2 * |(t.m0 : ℝ)| * |(t.m1 : ℝ)| ^ 2 * |(t.m2 : ℝ)| := by gcongr
      _ ≤ K ^ 4 * X ^ 2 := hle
      _ ≤ C1 * X ^ 2 := mul_le_mul_of_nonneg_right hK4_le_C1 (sq_nonneg X)
  have hm_T2 : ((2 ^ (2 * n3 + n4 + n5 + 2 * n6) : ℕ) : ℝ) ≤ C1 * X ^ 2 := by
    have hid : (t.w2 : ℝ) ^ 2 * ((t.m1 : ℝ) * t.m2) * ((t.m0 : ℝ) * t.m2) =
        (t.theta2 : ℝ) ^ 2 - (d : ℝ) * (t.psi0 : ℝ) ^ 2 - (d : ℝ) * (t.psi1 : ℝ) ^ 2 +
          (d : ℝ) ^ 2 * (t.phi : ℝ) ^ 2 := by
      rw [← hsq0_r, ← hsq1_r]
      unfold RawTorsor.theta2 RawTorsor.psi0 RawTorsor.psi1 RawTorsor.phi; push_cast; ring
    have hle : |(t.w2 : ℝ)| ^ 2 * |(t.m0 : ℝ)| * |(t.m1 : ℝ)| * |(t.m2 : ℝ)| ^ 2 ≤
        K ^ 4 * X ^ 2 := by
      calc |(t.w2 : ℝ)| ^ 2 * |(t.m0 : ℝ)| * |(t.m1 : ℝ)| * |(t.m2 : ℝ)| ^ 2
          = |(t.w2 : ℝ) ^ 2 * ((t.m1 : ℝ) * t.m2) * ((t.m0 : ℝ) * t.m2)| := by
            have : (t.w2 : ℝ) ^ 2 * ((t.m1 : ℝ) * t.m2) * ((t.m0 : ℝ) * t.m2) =
                (t.w2 : ℝ) ^ 2 * t.m0 * t.m1 * (t.m2 : ℝ) ^ 2 := by ring
            rw [this]; simp only [abs_mul, abs_pow]
        _ = |(t.theta2 : ℝ) ^ 2 - (d : ℝ) * (t.psi0 : ℝ) ^ 2 - (d : ℝ) * (t.psi1 : ℝ) ^ 2 +
              (d : ℝ) ^ 2 * (t.phi : ℝ) ^ 2| := by rw [hid]
        _ ≤ |(t.theta2 : ℝ)| ^ 2 + |(d : ℝ)| * |(t.psi0 : ℝ)| ^ 2 +
              |(d : ℝ)| * |(t.psi1 : ℝ)| ^ 2 + |(d : ℝ)| ^ 2 * |(t.phi : ℝ)| ^ 2 := by
            have h_a := abs_add_le
              ((t.theta2 : ℝ) ^ 2 - (d : ℝ) * (t.psi0 : ℝ) ^ 2 - (d : ℝ) * (t.psi1 : ℝ) ^ 2)
              ((d : ℝ) ^ 2 * (t.phi : ℝ) ^ 2)
            have h_b := abs_sub
              ((t.theta2 : ℝ) ^ 2 - (d : ℝ) * (t.psi0 : ℝ) ^ 2)
              ((d : ℝ) * (t.psi1 : ℝ) ^ 2)
            have h_c := abs_sub ((t.theta2 : ℝ) ^ 2) ((d : ℝ) * (t.psi0 : ℝ) ^ 2)
            simp only [abs_mul, abs_pow] at h_a h_b h_c; linarith only [h_a, h_b, h_c]
        _ ≤ (K * X) ^ 2 + |(d : ℝ)| * (K * X) ^ 2 + |(d : ℝ)| * (K * X) ^ 2 +
              |(d : ℝ)| ^ 2 * (K * X) ^ 2 := by gcongr
        _ ≤ K ^ 4 * X ^ 2 := by
            have : 1 + 2 * |(d : ℝ)| + |(d : ℝ)| ^ 2 ≤ K ^ 2 := by dsimp [K]; nlinarith only [abs_nonneg (d : ℝ)]
            have h1 : (K * X) ^ 2 + |(d : ℝ)| * (K * X) ^ 2 + |(d : ℝ)| * (K * X) ^ 2 + |(d : ℝ)| ^ 2 * (K * X) ^ 2 = (1 + 2 * |(d : ℝ)| + |(d : ℝ)| ^ 2) * (K ^ 2 * X ^ 2) := by ring
            rw [h1, show K ^ 4 * X ^ 2 = K ^ 2 * (K ^ 2 * X ^ 2) by ring]
            exact mul_le_mul_of_nonneg_right this (by positivity)
    calc ((2 ^ (2 * n3 + n4 + n5 + 2 * n6) : ℕ) : ℝ)
        = ((2 ^ n3 : ℕ) : ℝ) ^ 2 * ((2 ^ n4 : ℕ) : ℝ) *
            ((2 ^ n5 : ℕ) : ℝ) * ((2 ^ n6 : ℕ) : ℝ) ^ 2 := by simp only [pow_add, two_mul, Nat.cast_mul]; ring
      _ ≤ |(t.w2 : ℝ)| ^ 2 * |(t.m0 : ℝ)| * |(t.m1 : ℝ)| * |(t.m2 : ℝ)| ^ 2 := by gcongr
      _ ≤ K ^ 4 * X ^ 2 := hle
      _ ≤ C1 * X ^ 2 := mul_le_mul_of_nonneg_right hK4_le_C1 (sq_nonneg X)
  have hcoord_max : ∀ i : Fin 7, e i ≤ Nat.log 2 (Nat.floor (C1 * X ^ 2)) + 1 := fun i => by
    have hei_le : e i ≤ n0 + n1 + n2 + n3 + n4 + n5 + n6 := by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          he0_eq, he1_eq, he2_eq, he3_eq, he4_eq, he5_eq, he6_eq] <;> omega
    have hpow_le : 2 ^ (e i) ≤ Nat.floor (C1 * X ^ 2) := by
      apply Nat.le_floor
      calc ((2 ^ (e i) : ℕ) : ℝ)
          ≤ ((2 ^ (n0 + n1 + n2 + n3 + n4 + n5 + n6) : ℕ) : ℝ) := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) hei_le
        _ ≤ C1 * X ^ 2 := hm_Prod
    exact le_trans (Nat.le_log_of_pow_le one_lt_two hpow_le) (Nat.le_succ _)
  have pPhi := hlog_step1 _ hm_Phi; push_cast at pPhi
  have pProd := hlog_step2 _ hm_Prod; push_cast at pProd
  have pL0 := hlog_step1 _ hm_L0; push_cast at pL0
  have pL1 := hlog_step1 _ hm_L1; push_cast at pL1
  have pL2 := hlog_step1 _ hm_L2; push_cast at pL2
  have pQ0 := hlog_step2 _ hm_Q0; push_cast at pQ0
  have pQ1 := hlog_step2 _ hm_Q1; push_cast at pQ1
  have pQ2 := hlog_step2 _ hm_Q2; push_cast at pQ2
  have pT0 := hlog_step2 _ hm_T0; push_cast at pT0
  have pT1 := hlog_step2 _ hm_T1; push_cast at pT1
  have pT2 := hlog_step2 _ hm_T2; push_cast at pT2
  exact ⟨pPhi, pProd, pL0, pL1, pL2, pQ0, pQ1, pQ2, pT0, pT1, pT2, hcoord_max⟩

/-- Universal single-pair `(0, 1, 2)` dyadic box counting bound with optional divisors
`go ∣ |t.m₀|` and `gm ∣ |t.m₂|`. -/
private lemma exists_card_dyadicBox_012_bound {d : ℤ} (hd_sq : ¬ IsSquare d) :
    ∃ C_pair : ℝ, 1 ≤ C_pair ∧
      ∀ (e : Fin 7 → ℕ) (go gm : ℕ) (S : Finset RawTorsor),
        1 ≤ go → 1 ≤ gm →
        (∀ t ∈ S, IsTorsorTuple d t ∧ inDyadicBox e t ∧
          go ∣ t.m0.natAbs ∧ gm ∣ t.m2.natAbs) →
        (#S : ℝ) ≤ C_pair * (nuMod d go : ℝ) * (nuMod d gm : ℝ) *
          (((2 ^ e 0 : ℕ) : ℝ) * ((2 ^ e 2 : ℕ) : ℝ) * ((2 ^ e 3 : ℕ) : ℝ) *
            ((2 ^ e 4 : ℕ) : ℝ) / (go : ℝ)) *
          max (((2 ^ e 6 : ℕ) : ℝ) / ((gm : ℝ) * ((2 ^ e 0 : ℕ) : ℝ) * ((2 ^ e 2 : ℕ) : ℝ))) 1 *
          max (((2 ^ e 1 : ℕ) : ℝ) / ((2 ^ e 2 : ℕ) : ℝ)) 1 ∧
        (#S : ℝ) ≤ C_pair * (nuMod d go : ℝ) * (nuMod d gm : ℝ) *
          (((2 ^ e 0 : ℕ) : ℝ) * ((2 ^ e 2 : ℕ) : ℝ) * ((2 ^ e 3 : ℕ) : ℝ) *
            ((2 ^ e 4 : ℕ) : ℝ) / (go : ℝ)) *
          max (Real.sqrt (((2 ^ e 6 : ℕ) : ℝ) / ((2 ^ e 4 : ℕ) : ℝ)) / (gm : ℝ))
            (max (((2 ^ e 0 : ℕ) : ℝ) * ((2 ^ e 2 : ℕ) : ℝ) / (((2 ^ e 4 : ℕ) : ℝ) * (gm : ℝ))) 1) *
          max (((2 ^ e 1 : ℕ) : ℝ) / ((2 ^ e 2 : ℕ) : ℝ)) 1 := by
  have hd : d ≠ 0 := fun h0 => hd_sq ⟨0, by rw [h0]; ring⟩
  obtain ⟨C_nu, hC_nu_pos, hsum_nu⟩ := sum_nuMod_le hd_sq
  set C_sub : ℝ := (((4 * d.natAbs) ^ (4 * d.natAbs) : ℕ) : ℝ)
  have hC_sub_ge1 : 1 ≤ C_sub := by
    dsimp [C_sub]; exact_mod_cast Nat.one_le_pow _ _ (by have := Int.natAbs_pos.mpr hd; omega)
  set C_K : ℝ := 512 * C_sub ^ 2 * (C_nu + 1) * (Real.sqrt |(d : ℝ)| + 1)
  have hCK_ge1 : 1 ≤ C_K := by
    dsimp [C_K]
    have h12 : 1 ≤ C_sub ^ 2 * (C_nu + 1) :=
      one_le_mul_of_one_le_of_one_le (by nlinarith) (by linarith)
    nlinarith [Real.sqrt_nonneg |(d : ℝ)|]
  refine ⟨C_K, hCK_ge1, ?_⟩
  intro e go gm S hgo hgm hS
  set U0 : ℝ := ((2 ^ e 0 : ℕ) : ℝ)
  set W0 : ℝ := ((2 ^ e 1 : ℕ) : ℝ)
  set W1 : ℝ := ((2 ^ e 2 : ℕ) : ℝ)
  set W2 : ℝ := ((2 ^ e 3 : ℕ) : ℝ)
  set M0 : ℝ := ((2 ^ e 4 : ℕ) : ℝ)
  set M2 : ℝ := ((2 ^ e 6 : ℕ) : ℝ)
  have hU0_pos : 0 < U0 := by dsimp [U0]; positivity
  have hW0_pos : 0 < W0 := by dsimp [W0]; positivity
  have hW1_pos : 0 < W1 := by dsimp [W1]; positivity
  have hW2_pos : 0 < W2 := by dsimp [W2]; positivity
  have hM0_pos : 0 < M0 := by dsimp [M0]; positivity
  have hM2_pos : 0 < M2 := by dsimp [M2]; positivity
  have hgo_pos : (0 : ℝ) < (go : ℝ) := by exact_mod_cast (by omega : 0 < go)
  have hgm_pos : (0 : ℝ) < (gm : ℝ) := by exact_mod_cast (by omega : 0 < gm)
  have hpos_box : ∀ {z : ℤ} {a b : ℕ}, 0 < z → a ≤ z.natAbs → z.natAbs < b →
      ((a : ℕ) : ℤ) ≤ z ∧ z < ((b : ℕ) : ℤ) := fun {z a b} hz ha hb => by
    have hz_eq : ((z.natAbs : ℕ) : ℤ) = z := Int.natAbs_of_nonneg hz.le
    rw [← hz_eq]
    exact ⟨Int.ofNat_le.mpr ha, Int.ofNat_lt.mpr hb⟩
  set FQ : ℝ := max (M2 / ((gm : ℝ) * U0 * W1)) 1
  set FI : ℝ := max (Real.sqrt (M2 / M0) / (gm : ℝ)) (max (U0 * W1 / (M0 * (gm : ℝ))) 1)
  set FR : ℝ := max (W0 / W1) 1
  have hFQ_nn : 0 ≤ FQ := le_trans zero_le_one (le_max_right _ _)
  have hFI_nn : 0 ≤ FI := le_trans zero_le_one (le_trans (le_max_right _ _) (le_max_right _ _))
  have hFR_nn : 0 ≤ FR := le_trans zero_le_one (le_max_right _ _)
  by_cases hSne : S.Nonempty
  · obtain ⟨t_wit, ht_wit⟩ := hSne
    obtain ⟨ht_w_tup, ht_w_box, hgo_w, _⟩ := hS t_wit ht_wit
    have hgo_lt_2M0 : go ≤ 2 ^ (e 4 + 1) :=
      le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr ht_w_tup.2.2.2.2.1) hgo_w)
        (le_of_lt ht_w_box.2.2.2.2.2.2.2.2.2.1)
    set Q_max : ℕ := 2 ^ (e 4 + 1) / go
    have hfiber_le : ∀ (u0 w1 w2 m0 : ℤ),
        (#(S.filter fun t => t.u0 = u0 ∧ t.w1 = w1 ∧ t.w2 = w2 ∧ t.m0 = m0) : ℝ) ≤
          64 * (Real.sqrt |(d : ℝ)| + 1) * (nuMod d (m0.natAbs * gm) : ℝ) *
            min FQ FI * FR := by
      intro u0 w1 w2 m0
      set Sm := S.filter fun t => t.u0 = u0 ∧ t.w1 = w1 ∧ t.w2 = w2 ∧ t.m0 = m0
      by_cases hSm_ne : Sm.Nonempty
      · obtain ⟨t0, ht0_Sm⟩ := hSm_ne
        have ht0_S := (Finset.mem_filter.mp ht0_Sm).1
        have ht0_eq := (Finset.mem_filter.mp ht0_Sm).2
        obtain ⟨ht0_tup, ht0_box, _⟩ := hS t0 ht0_S
        have hu0_pos : 0 < u0 := ht0_eq.1 ▸ ht0_tup.1
        have hw1_pos : 0 < w1 := ht0_eq.2.1 ▸ ht0_tup.2.2.1
        have hm0_ne : m0 ≠ 0 := ht0_eq.2.2.2 ▸ ht0_tup.2.2.2.2.1
        have hu0_lo : 2 ^ e 0 ≤ u0.natAbs := ht0_eq.1 ▸ ht0_box.1
        have hu0_hi : u0.natAbs < 2 ^ (e 0 + 1) := ht0_eq.1 ▸ ht0_box.2.1
        have hw1_lo : 2 ^ e 2 ≤ w1.natAbs := ht0_eq.2.1 ▸ ht0_box.2.2.2.2.1
        have hw1_hi : w1.natAbs < 2 ^ (e 2 + 1) := ht0_eq.2.1 ▸ ht0_box.2.2.2.2.2.1
        have hm0_lo : 2 ^ e 4 ≤ m0.natAbs := ht0_eq.2.2.2 ▸ ht0_box.2.2.2.2.2.2.2.2.1
        have hm0_hi : m0.natAbs < 2 ^ (e 4 + 1) := ht0_eq.2.2.2 ▸ ht0_box.2.2.2.2.2.2.2.2.2.1
        set Meff : ℕ := m0.natAbs * gm
        have hMeff_pos : 1 ≤ Meff := Nat.mul_pos (Int.natAbs_pos.mpr hm0_ne) hgm
        let : NeZero Meff := ⟨by omega⟩
        have hMeff_ge : M0 * (gm : ℝ) ≤ (Meff : ℝ) := by
          dsimp [Meff, M0]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm0_lo) hgm_pos.le
        set roots : Finset (ZMod Meff) :=
          Finset.univ.filter fun r : ZMod Meff => r ^ 2 = (d : ZMod Meff)
        have hroots_card : #roots = nuMod d Meff := by
          unfold nuMod; rw [dif_neg (by omega : Meff ≠ 0)]
        have hs1_fiber : ∀ s1 : ℤ,
            (#(Sm.filter fun t => t.s1 = s1) : ℝ) ≤ 2 * FR := fun s1 => by
          set Ss1 := Sm.filter fun t => t.s1 = s1
          by_cases hne1 : Ss1.Nonempty
          · obtain ⟨t1, ht1⟩ := hne1
            have ht1_S : t1 ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp ht1).1).1
            have ht1_eqs := (Finset.mem_filter.mp (Finset.mem_filter.mp ht1).1).2
            have ht1_tup := (hS t1 ht1_S).1
            have hcop_m0_w1 : Nat.Coprime m0.natAbs w1.natAbs := by
              have hc := ht1_tup.coprime_m0_w1w2
              rw [ht1_eqs.2.2.2, ht1_eqs.2.1, Int.natAbs_mul] at hc
              exact hc.coprime_dvd_right (Nat.dvd_mul_right _ _)
            have hw1_nat_pos : 1 ≤ w1.natAbs := Int.natAbs_pos.mpr hw1_pos.ne'
            let : NeZero w1.natAbs := ⟨by omega⟩
            let um0 : (ZMod w1.natAbs)ˣ := ZMod.unitOfCoprime m0.natAbs hcop_m0_w1
            let m0_z : (ZMod w1.natAbs)ˣ := if 0 ≤ m0 then um0 else -um0
            have hm0_z_coe : ((m0_z : ZMod w1.natAbs)) = (m0 : ZMod w1.natAbs) := by
              dsimp [m0_z]
              split_ifs with hm_nn
              · change ((m0.natAbs : ℕ) : ZMod w1.natAbs) = (m0 : ZMod w1.natAbs)
                have h_eq : ((m0.natAbs : ℕ) : ℤ) = m0 := Int.natAbs_of_nonneg hm_nn
                conv_rhs => rw [← h_eq]
                rw [Int.cast_natCast]
              · push_cast
                change -(((m0.natAbs : ℕ) : ZMod w1.natAbs)) = (m0 : ZMod w1.natAbs)
                have h_eq : -((m0.natAbs : ℕ) : ℤ) = m0 := by omega
                conv_rhs => rw [← h_eq]
                rw [Int.cast_neg, Int.cast_natCast]
            set r_w0 : ZMod w1.natAbs :=
              (↑(m0_z⁻¹) : ZMod w1.natAbs) * ((w2 * s1 : ℤ) : ZMod w1.natAbs)
            set Iw0 := (Finset.Icc ((2 ^ e 1 : ℕ) : ℤ) ((2 ^ (e 1 + 1) : ℕ) : ℤ)).filter
              fun w : ℤ => (w : ZMod w1.natAbs) = r_w0
            have hinj_w0 : #Ss1 ≤ #Iw0 := by
              refine Finset.card_le_card_of_injOn (fun t => t.w0) ?_ ?_
              · intro t ht
                have ht_Sm := (Finset.mem_filter.mp ht).1
                have ht_s1 : t.s1 = s1 := (Finset.mem_filter.mp ht).2
                have ht_S := (Finset.mem_filter.mp ht_Sm).1
                have ht_eq := (Finset.mem_filter.mp ht_Sm).2
                obtain ⟨ht_tup, ht_box, _⟩ := hS t ht_S
                have hw0_pos := ht_tup.2.1
                have hw0_lo := ht_box.2.2.1
                have hw0_hi := ht_box.2.2.2.1
                have ⟨hw0_ge, hw0_lt⟩ := hpos_box hw0_pos hw0_lo hw0_hi
                rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
                refine ⟨⟨hw0_ge, le_of_lt hw0_lt⟩, ?_⟩
                have hlin : w1 * t.s2 + w2 * s1 = m0 * t.w0 := by
                  have := ht_tup.2.2.2.2.2.2.2.2.2.2.1
                  rwa [ht_eq.2.1, ht_eq.2.2.1, ht_s1, ht_eq.2.2.2] at this
                have hmod : (m0 : ZMod w1.natAbs) * (t.w0 : ZMod w1.natAbs) =
                    ((w2 * s1 : ℤ) : ZMod w1.natAbs) := by
                  have hcast : (((w1 * t.s2 + w2 * s1 : ℤ) : ZMod w1.natAbs)) =
                      (((m0 * t.w0 : ℤ) : ZMod w1.natAbs)) := by rw [hlin]
                  have hw1_z : (w1 : ZMod w1.natAbs) = 0 := by
                    have : ((w1.natAbs : ℕ) : ℤ) = w1 := Int.natAbs_of_nonneg hw1_pos.le
                    rw [← this, Int.cast_natCast, ZMod.natCast_self]
                  push_cast at hcast ⊢
                  rw [hw1_z, zero_mul, zero_add] at hcast
                  exact hcast.symm
                rw [← hm0_z_coe] at hmod
                dsimp [r_w0]
                rw [← hmod, ← mul_assoc, Units.inv_mul, one_mul]
              · intro ta hta tb htb hw0_eq
                dsimp only at hw0_eq
                have hta_Sm := (Finset.mem_filter.mp hta).1
                have htb_Sm := (Finset.mem_filter.mp htb).1
                have hta_s1 : ta.s1 = s1 := (Finset.mem_filter.mp hta).2
                have htb_s1 : tb.s1 = s1 := (Finset.mem_filter.mp htb).2
                have hta_eq := (Finset.mem_filter.mp hta_Sm).2
                have htb_eq := (Finset.mem_filter.mp htb_Sm).2
                have hta_tup := (hS ta (Finset.mem_filter.mp hta_Sm).1).1
                have htb_tup := (hS tb (Finset.mem_filter.mp htb_Sm).1).1
                have hs2_eq : ta.s2 = tb.s2 := by
                  have hla := hta_tup.2.2.2.2.2.2.2.2.2.2.1
                  have hlb := htb_tup.2.2.2.2.2.2.2.2.2.2.1
                  rw [hta_eq.2.1, hta_eq.2.2.1, hta_s1, hta_eq.2.2.2] at hla
                  rw [htb_eq.2.1, htb_eq.2.2.1, htb_s1, htb_eq.2.2.2, ← hw0_eq] at hlb
                  have : w1 * ta.s2 = w1 * tb.s2 := by linarith
                  exact mul_left_cancel₀ hw1_pos.ne' this
                rw [← hta_tup.outer_and_inner.2.2, ← htb_tup.outer_and_inner.2.2,
                  hta_eq.1, htb_eq.1, hta_eq.2.1, htb_eq.2.1, hta_eq.2.2.1, htb_eq.2.2.1,
                  hta_eq.2.2.2, htb_eq.2.2.2, hta_s1, htb_s1, hs2_eq]
            have hap := card_ap_Icc_le hw1_nat_pos r_w0
              (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_succ (e 1))))
            have hdiff_w0 : ((((2 ^ (e 1 + 1) : ℕ) : ℤ) - ((2 ^ e 1 : ℕ) : ℤ) : ℤ) : ℝ) = W0 := by
              dsimp [W0]; rw [pow_succ]; push_cast; ring
            have hw1_ge : W1 ≤ (w1.natAbs : ℝ) := by dsimp [W1]; exact_mod_cast hw1_lo
            calc (#Ss1 : ℝ) ≤ (#Iw0 : ℝ) := by exact_mod_cast hinj_w0
              _ ≤ W0 / (w1.natAbs : ℝ) + 1 := by rwa [hdiff_w0] at hap
              _ ≤ W0 / W1 + 1 := by
                  linarith [div_le_div_of_nonneg_left hW0_pos.le hW1_pos hw1_ge]
              _ ≤ 2 * FR := by
                  dsimp [FR]
                  linarith [le_max_left (W0 / W1) 1, le_max_right (W0 / W1) 1]
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne1, Finset.card_empty, Nat.cast_zero]
            positivity
        have hcop_Meff : Nat.Coprime Meff (u0 * w1).natAbs := by
          have hs1_cop : Nat.Coprime t0.s1.natAbs (u0 * w1).natAbs := by
            have hc := ht0_tup.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            rwa [ht0_eq.1, ht0_eq.2.1] at hc
          have hMeff_dvd : Meff ∣ (t0.s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2).natAbs := by
            have hsq1 := ht0_tup.2.2.2.2.2.2.2.2.1
            rw [ht0_eq.1, ht0_eq.2.1, ht0_eq.2.2.2] at hsq1
            rw [hsq1, Int.natAbs_mul]
            exact Nat.mul_dvd_mul_left m0.natAbs (hS t0 ht0_S).2.2.2
          refine Nat.coprime_of_dvd' fun q hq hqM hquw => ?_
          have hq_diff : (q : ℤ) ∣ t0.s1 ^ 2 - d * (u0 * w1) ^ 2 := by
            have h1 : q ∣ (t0.s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2).natAbs := dvd_trans hqM hMeff_dvd
            have h2 : (q : ℤ) ∣ t0.s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2 := Int.ofNat_dvd_left.mpr h1
            convert h2 using 1; ring
          have hq_uw : (q : ℤ) ∣ u0 * w1 := Int.ofNat_dvd_left.mpr hquw
          have hq_s1sq : (q : ℤ) ∣ t0.s1 ^ 2 := by
            have : t0.s1 ^ 2 = (t0.s1 ^ 2 - d * (u0 * w1) ^ 2) + d * (u0 * w1) * (u0 * w1) := by
              ring
            rw [this]
            exact dvd_add hq_diff (dvd_mul_of_dvd_right hq_uw _)
          have hq_s1 : q ∣ t0.s1.natAbs :=
            hq.dvd_of_dvd_pow (by
              rw [← Int.natAbs_pow]
              exact Int.ofNat_dvd_left.mp hq_s1sq : q ∣ t0.s1.natAbs ^ 2)
          exact hs1_cop.gcd_eq_one ▸ Nat.dvd_gcd hq_s1 hquw
        let u_uw : (ZMod Meff)ˣ := ZMod.unitOfCoprime (u0 * w1).natAbs hcop_Meff.symm
        have huw_coe : ((u_uw : ZMod Meff)) = ((u0 * w1 : ℤ) : ZMod Meff) := by
          change (((u0 * w1).natAbs : ℕ) : ZMod Meff) = ((u0 * w1 : ℤ) : ZMod Meff)
          have h_eq : (((u0 * w1).natAbs : ℕ) : ℤ) = u0 * w1 :=
            Int.natAbs_of_nonneg (mul_pos hu0_pos hw1_pos).le
          conv_rhs => rw [← h_eq]
          rw [Int.cast_natCast]
        set S1_img : Finset ℤ := Sm.image (fun t => t.s1)
        set X_uw : ℝ := ((u0 * w1 : ℤ) : ℝ)
        have ⟨hu0_z_lo, hu0_z_hi⟩ := hpos_box hu0_pos hu0_lo hu0_hi
        have ⟨hw1_z_lo, hw1_z_hi⟩ := hpos_box hw1_pos hw1_lo hw1_hi
        have hX_uw_lo : U0 * W1 ≤ X_uw := by
          have h1 : U0 ≤ (u0 : ℝ) := by dsimp [U0]; exact_mod_cast hu0_z_lo
          have h2 : W1 ≤ (w1 : ℝ) := by dsimp [W1]; exact_mod_cast hw1_z_lo
          dsimp [X_uw]; rw [Int.cast_mul]; exact mul_le_mul h1 h2 hW1_pos.le (by positivity)
        have hX_uw_hi : X_uw ≤ 4 * U0 * W1 := by
          have h1 : (u0 : ℝ) ≤ 2 * U0 := by
            have hcast : (u0 : ℝ) ≤ ((2 ^ (e 0 + 1) : ℕ) : ℝ) := by exact_mod_cast hu0_z_hi.le
            have hpow : ((2 ^ (e 0 + 1) : ℕ) : ℝ) = 2 * U0 := by
              dsimp [U0]; rw [pow_succ, Nat.cast_mul]; push_cast; ring
            linarith
          have h2 : (w1 : ℝ) ≤ 2 * W1 := by
            have hcast : (w1 : ℝ) ≤ ((2 ^ (e 2 + 1) : ℕ) : ℝ) := by exact_mod_cast hw1_z_hi.le
            have hpow : ((2 ^ (e 2 + 1) : ℕ) : ℝ) = 2 * W1 := by
              dsimp [W1]; rw [pow_succ, Nat.cast_mul]; push_cast; ring
            linarith
          dsimp [X_uw]; rw [Int.cast_mul]
          calc (u0 : ℝ) * (w1 : ℝ) ≤ (2 * U0) * (2 * W1) :=
                mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = 4 * U0 * W1 := by ring
        have hX_uw_pos : 0 < X_uw := lt_of_lt_of_le (mul_pos hU0_pos hW1_pos) hX_uw_lo
        set Y_box : ℝ := 4 * M0 * M2
        have hY_pos : 0 < Y_box := by dsimp [Y_box]; positivity
        have hS1_quad : ∀ s1 ∈ S1_img,
            |(s1 : ℝ) ^ 2 - (d : ℝ) * X_uw ^ 2| ≤ Y_box ∧
            ((s1 : ZMod Meff) * (↑(u_uw⁻¹) : ZMod Meff)) ∈ roots := by
          intro s1 hs1
          obtain ⟨t, ht_Sm, rfl⟩ := Finset.mem_image.mp hs1
          have ht_S := (Finset.mem_filter.mp ht_Sm).1
          have ht_eq := (Finset.mem_filter.mp ht_Sm).2
          obtain ⟨ht_tup, ht_box, _, hgm_t⟩ := hS t ht_S
          have hsq1' : t.s1 ^ 2 - d * (u0 * w1) ^ 2 = m0 * t.m2 := by
            have := ht_tup.2.2.2.2.2.2.2.2.1
            rw [ht_eq.1, ht_eq.2.1, ht_eq.2.2.2] at this
            linarith
          refine ⟨?_, ?_⟩
          · have hcast_sq : (t.s1 : ℝ) ^ 2 - (d : ℝ) * X_uw ^ 2 = (m0 : ℝ) * (t.m2 : ℝ) := by
              dsimp [X_uw]; exact_mod_cast hsq1'
            rw [hcast_sq, abs_mul]
            have hm0_le : |(m0 : ℝ)| ≤ 2 * M0 := by
              rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
              have h1 : (m0.natAbs : ℝ) ≤ ((2 ^ (e 4 + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hm0_hi.le
              have h2 : ((2 ^ (e 4 + 1) : ℕ) : ℝ) = 2 * M0 := by
                dsimp [M0]; rw [pow_succ, Nat.cast_mul]; push_cast; ring
              linarith
            have hm2_le : |(t.m2 : ℝ)| ≤ 2 * M2 := by
              rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
              have h1 : (t.m2.natAbs : ℝ) ≤ ((2 ^ (e 6 + 1) : ℕ) : ℝ) :=
                Nat.cast_le.mpr ht_box.2.2.2.2.2.2.2.2.2.2.2.2.2.le
              have h2 : ((2 ^ (e 6 + 1) : ℕ) : ℝ) = 2 * M2 := by
                dsimp [M2]; rw [pow_succ, Nat.cast_mul]; push_cast; ring
              linarith
            dsimp [Y_box]
            calc |(m0 : ℝ)| * |(t.m2 : ℝ)| ≤ (2 * M0) * (2 * M2) :=
                  mul_le_mul hm0_le hm2_le (abs_nonneg _) (by positivity)
              _ = 4 * M0 * M2 := by ring
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have hdvd_M : ((Meff : ℕ) : ℤ) ∣ t.s1 ^ 2 - d * (u0 * w1) ^ 2 := by
              rw [hsq1']
              have h1 : Meff ∣ (m0 * t.m2).natAbs := by
                rw [Int.natAbs_mul]; exact Nat.mul_dvd_mul_left m0.natAbs hgm_t
              exact Int.ofNat_dvd_left.mpr h1
            have hz_eq : ((t.s1 : ZMod Meff)) ^ 2 =
                (d : ZMod Meff) * (((u0 * w1 : ℤ) : ZMod Meff)) ^ 2 := by
              have h0_z : (((t.s1 ^ 2 - d * (u0 * w1) ^ 2 : ℤ) : ZMod Meff)) = 0 :=
                (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_M
              push_cast at h0_z ⊢
              exact sub_eq_zero.mp h0_z
            rw [mul_pow, hz_eq, ← huw_coe, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
        have hS1_card : (#S1_img : ℝ) ≤
            32 * (Real.sqrt |(d : ℝ)| + 1) * (nuMod d Meff : ℝ) * min FQ FI := by
          have hpart : #S1_img ≤ ∑ r ∈ roots,
              #(S1_img.filter fun s1 : ℤ => (s1 : ZMod Meff) = r * (u_uw : ZMod Meff)) := by
            calc #S1_img
                = ∑ _s1 ∈ S1_img, 1 := by simp
              _ ≤ ∑ s1 ∈ S1_img, ∑ r ∈ roots,
                    if (s1 : ZMod Meff) = r * (u_uw : ZMod Meff) then 1 else 0 := by
                  refine Finset.sum_le_sum fun s1 hs1 => ?_
                  set r0 : ZMod Meff := (s1 : ZMod Meff) * (↑(u_uw⁻¹) : ZMod Meff)
                  have hr0_mem : r0 ∈ roots := (hS1_quad s1 hs1).2
                  have hr0_eq : (s1 : ZMod Meff) = r0 * (u_uw : ZMod Meff) := by
                    dsimp [r0]; rw [mul_assoc, Units.inv_mul, mul_one]
                  calc 1 = (if (s1 : ZMod Meff) = r0 * (u_uw : ZMod Meff) then 1 else 0) := by
                        rw [if_pos hr0_eq]
                    _ ≤ _ := Finset.single_le_sum
                          (f := fun r : ZMod Meff =>
                            if (s1 : ZMod Meff) = r * (u_uw : ZMod Meff) then 1 else 0)
                          (fun _ _ => Nat.zero_le _) hr0_mem
              _ = ∑ r ∈ roots, #(S1_img.filter fun s1 : ℤ =>
                    (s1 : ZMod Meff) = r * (u_uw : ZMod Meff)) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun r _ => ?_
                  rw [Finset.card_filter]
          have hper_root : ∀ r ∈ roots,
              (#(S1_img.filter fun s1 : ℤ => (s1 : ZMod Meff) = r * (u_uw : ZMod Meff)) : ℝ) ≤
                32 * (Real.sqrt |(d : ℝ)| + 1) * min FQ FI := by
            intro r _
            set Fr := S1_img.filter fun s1 : ℤ => (s1 : ZMod Meff) = r * (u_uw : ZMod Meff)
            have hFr_spec : ∀ s1 ∈ Fr,
                |(s1 : ℝ) ^ 2 - (d : ℝ) * X_uw ^ 2| ≤ Y_box ∧
                (s1 : ZMod Meff) = r * (u_uw : ZMod Meff) := fun s1 hs1 =>
              ⟨(hS1_quad s1 (Finset.mem_filter.mp hs1).1).1, (Finset.mem_filter.mp hs1).2⟩
            have htwo := card_quad_ap_two_le hd hMeff_pos (r * (u_uw : ZMod Meff))
              hX_uw_pos hY_pos Fr hFr_spec
            have hone := card_quad_ap_one_le hMeff_pos (r * (u_uw : ZMod Meff))
              hX_uw_pos hY_pos Fr hFr_spec
            have hQ_bound : (#Fr : ℝ) ≤ 32 * (Real.sqrt |(d : ℝ)| + 1) * FQ := by
              have hdenom : M0 * (gm : ℝ) * (U0 * W1) ≤ (Meff : ℝ) * X_uw :=
                mul_le_mul hMeff_ge hX_uw_lo (by positivity) (by positivity)
              have hdiv : 6 * Y_box / ((Meff : ℝ) * X_uw) ≤
                  24 * (M2 / ((gm : ℝ) * U0 * W1)) := by
                calc 6 * Y_box / ((Meff : ℝ) * X_uw)
                    ≤ 6 * Y_box / (M0 * (gm : ℝ) * (U0 * W1)) :=
                      div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom
                  _ = 24 * (M2 / ((gm : ℝ) * U0 * W1)) := by
                      dsimp [Y_box]
                      field_simp [hM0_pos.ne', hgm_pos.ne', hU0_pos.ne', hW1_pos.ne']
                      ring
              have hFQ1 : 1 ≤ FQ := le_max_right _ _
              have hFQ_l : M2 / ((gm : ℝ) * U0 * W1) ≤ FQ := le_max_left _ _
              have hd_nn : 0 ≤ Real.sqrt |(d : ℝ)| := Real.sqrt_nonneg _
              nlinarith
            have hI_bound : (#Fr : ℝ) ≤ 32 * (Real.sqrt |(d : ℝ)| + 1) * FI := by
              have hsqrt_Y : Real.sqrt Y_box = 2 * Real.sqrt (M0 * M2) := by
                dsimp [Y_box]
                rw [show (4 : ℝ) * M0 * M2 = 2 ^ 2 * (M0 * M2) by ring,
                  Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
              have hdiv_I : 2 * (Real.sqrt Y_box + Real.sqrt |(d : ℝ)| * X_uw) / (Meff : ℝ) ≤
                  4 * (Real.sqrt (M2 / M0) / (gm : ℝ)) +
                    8 * Real.sqrt |(d : ℝ)| * (U0 * W1 / (M0 * (gm : ℝ))) := by
                calc 2 * (Real.sqrt Y_box + Real.sqrt |(d : ℝ)| * X_uw) / (Meff : ℝ)
                    ≤ 2 * (2 * Real.sqrt (M0 * M2) + Real.sqrt |(d : ℝ)| * (4 * U0 * W1)) /
                        (M0 * (gm : ℝ)) := by
                      rw [hsqrt_Y]
                      refine div_le_div₀ (by positivity) ?_ (by positivity) hMeff_ge
                      nlinarith [Real.sqrt_nonneg |(d : ℝ)|]
                  _ = 4 * (Real.sqrt (M0 * M2) / M0) / (gm : ℝ) +
                        8 * Real.sqrt |(d : ℝ)| * (U0 * W1 / (M0 * (gm : ℝ))) := by
                      field_simp [hM0_pos.ne', hgm_pos.ne']; ring
                  _ = 4 * (Real.sqrt (M2 / M0) / (gm : ℝ)) +
                        8 * Real.sqrt |(d : ℝ)| * (U0 * W1 / (M0 * (gm : ℝ))) := by
                      have hsq_div : Real.sqrt (M0 * M2) / M0 = Real.sqrt (M2 / M0) := by
                        rw [Real.sqrt_mul hM0_pos.le, Real.sqrt_div' M2 hM0_pos.le,
                          mul_comm (Real.sqrt M0), mul_div_assoc]
                        have hsq_self : Real.sqrt M0 / M0 = 1 / Real.sqrt M0 := by
                          have h2 : 0 < Real.sqrt M0 := Real.sqrt_pos.mpr hM0_pos
                          nth_rw 2 [← Real.mul_self_sqrt hM0_pos.le]
                          field_simp [h2.ne']
                        rw [hsq_self]; ring
                      rw [hsq_div]; ring
              have hFI_1 : Real.sqrt (M2 / M0) / (gm : ℝ) ≤ FI := le_max_left _ _
              have hFI_2 : U0 * W1 / (M0 * (gm : ℝ)) ≤ FI :=
                le_trans (le_max_left _ _) (le_max_right _ _)
              have hFI_3 : 1 ≤ FI := le_trans (le_max_right _ _) (le_max_right _ _)
              have hd_nn : 0 ≤ Real.sqrt |(d : ℝ)| := Real.sqrt_nonneg _
              nlinarith
            rcases min_cases FQ FI with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin]
            · exact hQ_bound
            · exact hI_bound
          calc (#S1_img : ℝ)
              ≤ ∑ r ∈ roots,
                  (#(S1_img.filter fun s1 : ℤ => (s1 : ZMod Meff) = r * (u_uw : ZMod Meff)) : ℝ) := by
                exact_mod_cast hpart
            _ ≤ ∑ _r ∈ roots, 32 * (Real.sqrt |(d : ℝ)| + 1) * min FQ FI :=
                Finset.sum_le_sum hper_root
            _ = (nuMod d Meff : ℝ) * (32 * (Real.sqrt |(d : ℝ)| + 1) * min FQ FI) := by
                rw [Finset.sum_const, hroots_card, nsmul_eq_mul]
            _ = 32 * (Real.sqrt |(d : ℝ)| + 1) * (nuMod d Meff : ℝ) * min FQ FI := by ring
        have hSm_sum : #Sm = ∑ s1 ∈ S1_img, #(Sm.filter fun t => t.s1 = s1) := by
          dsimp [S1_img]; exact Finset.card_eq_sum_card_image (fun t => t.s1) Sm
        calc (#Sm : ℝ)
            = ∑ s1 ∈ S1_img, (#(Sm.filter fun t => t.s1 = s1) : ℝ) := by
              exact_mod_cast hSm_sum
          _ ≤ ∑ _s1 ∈ S1_img, 2 * FR := Finset.sum_le_sum fun s1 _ => hs1_fiber s1
          _ = (#S1_img : ℝ) * (2 * FR) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (32 * (Real.sqrt |(d : ℝ)| + 1) * (nuMod d Meff : ℝ) * min FQ FI) * (2 * FR) :=
              mul_le_mul_of_nonneg_right hS1_card (by positivity)
          _ = 64 * (Real.sqrt |(d : ℝ)| + 1) * (nuMod d Meff : ℝ) * min FQ FI * FR := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSm_ne, Finset.card_empty, Nat.cast_zero]
        have : 0 ≤ min FQ FI := le_min hFQ_nn hFI_nn
        positivity
    -- Sum `hfiber_le` over outer box `(I_u0 ×ˢ (I_w1 ×ˢ (I_w2 ×ˢ I_m0)))`
    set I_u0 := Finset.Ico ((2 ^ e 0 : ℕ) : ℤ) ((2 ^ (e 0 + 1) : ℕ) : ℤ)
    set I_w1 := Finset.Ico ((2 ^ e 2 : ℕ) : ℤ) ((2 ^ (e 2 + 1) : ℕ) : ℤ)
    set I_w2 := Finset.Ico ((2 ^ e 3 : ℕ) : ℤ) ((2 ^ (e 3 + 1) : ℕ) : ℤ)
    set I_q := Finset.Icc 1 Q_max
    set I_m0 : Finset ℤ :=
      (I_q.image fun q : ℕ => ((go * q : ℕ) : ℤ)) ∪
        (I_q.image fun q : ℕ => -((go * q : ℕ) : ℤ))
    set BoxOut := I_u0 ×ˢ (I_w1 ×ˢ (I_w2 ×ˢ I_m0))
    have hmap_in : ∀ t ∈ S, (t.u0, (t.w1, (t.w2, t.m0))) ∈ BoxOut := by
      intro t ht
      obtain ⟨ht_tup, ht_box, hgo_t, _⟩ := hS t ht
      rcases ht_tup with ⟨hu0, _, hw1, hw2, hm0, _⟩
      rcases ht_box with ⟨h0a, h0b, _, _, h2a, h2b, h3a, h3b, h4a, h4b, _⟩
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_product]
      refine ⟨Finset.mem_Ico.mpr (hpos_box hu0 h0a h0b),
        Finset.mem_Ico.mpr (hpos_box hw1 h2a h2b),
        Finset.mem_Ico.mpr (hpos_box hw2 h3a h3b), ?_⟩
      obtain ⟨q, hq_eq⟩ := hgo_t
      have hq_pos : 1 ≤ q := by
        have := Int.natAbs_pos.mpr hm0
        by_contra h0; have hqz : q = 0 := by omega
        rw [hqz, mul_zero] at hq_eq; omega
      have hq_le : q ≤ Q_max := by
        dsimp [Q_max]
        exact (Nat.le_div_iff_mul_le (by omega : 0 < go)).mpr (by rw [mul_comm, ← hq_eq]; omega)
      rw [Finset.mem_union]
      rcases le_or_gt 0 t.m0 with hm_nn | hm_neg
      · left; rw [Finset.mem_image]
        refine ⟨q, Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩, ?_⟩
        rw [← hq_eq]; exact Int.natAbs_of_nonneg hm_nn
      · right; rw [Finset.mem_image]
        refine ⟨q, Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩, ?_⟩
        have hneg_eq : -((go * q : ℕ) : ℤ) = t.m0 := by rw [← hq_eq]; omega
        exact hneg_eq
    have hS_part : #S ≤ ∑ p ∈ BoxOut,
        #(S.filter fun t => t.u0 = p.1 ∧ t.w1 = p.2.1 ∧ t.w2 = p.2.2.1 ∧ t.m0 = p.2.2.2) := by
      calc #S = ∑ _t ∈ S, 1 := by simp
        _ ≤ ∑ t ∈ S, ∑ p ∈ BoxOut,
              if t.u0 = p.1 ∧ t.w1 = p.2.1 ∧ t.w2 = p.2.2.1 ∧ t.m0 = p.2.2.2 then 1 else 0 := by
            refine Finset.sum_le_sum fun t ht => ?_
            have hp := hmap_in t ht
            calc 1 = (if t.u0 = t.u0 ∧ t.w1 = t.w1 ∧ t.w2 = t.w2 ∧ t.m0 = t.m0 then 1 else 0) := by
                  simp
              _ ≤ _ := Finset.single_le_sum
                    (f := fun p : ℤ × ℤ × ℤ × ℤ =>
                      if t.u0 = p.1 ∧ t.w1 = p.2.1 ∧ t.w2 = p.2.2.1 ∧ t.m0 = p.2.2.2 then 1 else 0)
                    (fun _ _ => Nat.zero_le _) hp
        _ = ∑ p ∈ BoxOut,
              #(S.filter fun t => t.u0 = p.1 ∧ t.w1 = p.2.1 ∧ t.w2 = p.2.2.1 ∧ t.m0 = p.2.2.2) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.card_filter]
    have hcard_Ico : ∀ n : ℕ, (#(Finset.Ico ((2 ^ n : ℕ) : ℤ) ((2 ^ (n + 1) : ℕ) : ℤ)) : ℝ) =
        ((2 ^ n : ℕ) : ℝ) := fun n => by
      rw [Int.card_Ico]
      have : ((2 ^ (n + 1) : ℕ) : ℤ) - ((2 ^ n : ℕ) : ℤ) = ((2 ^ n : ℕ) : ℤ) := by
        rw [pow_succ]; push_cast; ring
      rw [this, Int.toNat_natCast]
    have hsum_m0 : ∑ m0 ∈ I_m0, (nuMod d (m0.natAbs * gm) : ℝ) ≤
        8 * C_sub ^ 2 * (C_nu + 1) * (nuMod d go : ℝ) * (nuMod d gm : ℝ) * (M0 / (go : ℝ)) := by
      have hpos_m0 : ∀ m0 ∈ I_m0, m0 ≠ 0 := by
        intro m0 hm0
        rcases Finset.mem_union.mp hm0 with h1 | h2
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h1
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
          exact_mod_cast (Nat.mul_pos hgo hq1).ne'
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h2
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
          have : (0 : ℤ) < ((go * q : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hgo hq1
          omega
      have hsub_step : ∑ m0 ∈ I_m0, (nuMod d (m0.natAbs * gm) : ℝ) ≤
          C_sub * (nuMod d gm : ℝ) * ∑ m0 ∈ I_m0, (nuMod d m0.natAbs : ℝ) := by
        calc ∑ m0 ∈ I_m0, (nuMod d (m0.natAbs * gm) : ℝ)
            ≤ ∑ m0 ∈ I_m0, C_sub * (nuMod d gm : ℝ) * (nuMod d m0.natAbs : ℝ) := by
              refine Finset.sum_le_sum fun m0 hm0 => ?_
              have h1 := nuMod_mul_le hd (Int.natAbs_pos.mpr (hpos_m0 m0 hm0)) hgm
              dsimp [C_sub]
              have hcast : (nuMod d (m0.natAbs * gm) : ℝ) ≤
                  (((4 * d.natAbs) ^ (4 * d.natAbs) : ℕ) : ℝ) * (nuMod d m0.natAbs : ℝ) *
                    (nuMod d gm : ℝ) := by exact_mod_cast h1
              linarith
          _ = C_sub * (nuMod d gm : ℝ) * ∑ m0 ∈ I_m0, (nuMod d m0.natAbs : ℝ) := by
              rw [← Finset.mul_sum]
      have hunion_le : ∑ m0 ∈ I_m0, (nuMod d m0.natAbs : ℝ) ≤
          2 * ∑ q ∈ I_q, (nuMod d (go * q) : ℝ) := by
        have h1 : ∑ m0 ∈ I_m0, (nuMod d m0.natAbs : ℝ) ≤
            (∑ m0 ∈ I_q.image (fun q : ℕ => ((go * q : ℕ) : ℤ)), (nuMod d m0.natAbs : ℝ)) +
              (∑ m0 ∈ I_q.image (fun q : ℕ => -((go * q : ℕ) : ℤ)), (nuMod d m0.natAbs : ℝ)) := by
          let A1 : Finset ℤ := I_q.image (fun q : ℕ => ((go * q : ℕ) : ℤ))
          let A2 : Finset ℤ := I_q.image (fun q : ℕ => -((go * q : ℕ) : ℤ))
          have hI_eq : I_m0 = A1 ∪ A2 := rfl
          rw [hI_eq]
          have hui := Finset.sum_union_inter (s₁ := A1) (s₂ := A2)
            (f := fun m0 : ℤ => (nuMod d m0.natAbs : ℝ))
          have hnn : 0 ≤ ∑ m0 ∈ A1 ∩ A2, (nuMod d m0.natAbs : ℝ) :=
            Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          linarith only [hui, hnn]
        have hinj1 : Function.Injective (fun q : ℕ => ((go * q : ℕ) : ℤ)) := fun a b hab => by
          have : go * a = go * b := Int.ofNat.inj hab
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < go) this
        have hinj2 : Function.Injective (fun q : ℕ => -((go * q : ℕ) : ℤ)) :=
          neg_injective.comp hinj1
        rw [Finset.sum_image (fun a _ b _ h => hinj1 h),
          Finset.sum_image (fun a _ b _ h => hinj2 h)] at h1
        simp only [Int.natAbs_neg, Int.natAbs_natCast] at h1
        linarith
      have hq_sum : ∑ q ∈ I_q, (nuMod d (go * q) : ℝ) ≤
          C_sub * (nuMod d go : ℝ) * ((C_nu + 1) * (Q_max : ℝ)) := by
        calc ∑ q ∈ I_q, (nuMod d (go * q) : ℝ)
            ≤ ∑ q ∈ I_q, C_sub * (nuMod d go : ℝ) * (nuMod d q : ℝ) := by
              refine Finset.sum_le_sum fun q hq => ?_
              have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
              dsimp [C_sub]
              exact_mod_cast nuMod_mul_le hd hgo hq1
          _ = C_sub * (nuMod d go : ℝ) * ∑ q ∈ I_q, (nuMod d q : ℝ) := by
              rw [← Finset.mul_sum]
          _ ≤ C_sub * (nuMod d go : ℝ) * (C_nu * (Q_max : ℝ)) :=
              mul_le_mul_of_nonneg_left (hsum_nu Q_max) (by positivity)
          _ ≤ C_sub * (nuMod d go : ℝ) * ((C_nu + 1) * (Q_max : ℝ)) := by
              gcongr; linarith
      have hQ_le : (Q_max : ℝ) ≤ 2 * (M0 / (go : ℝ)) := by
        rw [show 2 * (M0 / (go : ℝ)) = (2 * M0) / (go : ℝ) by ring, le_div_iff₀ hgo_pos]
        have h1 : ((Q_max * go : ℕ) : ℝ) ≤ ((2 ^ (e 4 + 1) : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.div_mul_le_self (2 ^ (e 4 + 1)) go)
        have h2 : ((2 ^ (e 4 + 1) : ℕ) : ℝ) = 2 * M0 := by
          dsimp [M0]; rw [pow_succ, Nat.cast_mul]; push_cast; ring
        rw [Nat.cast_mul] at h1; linarith
      calc ∑ m0 ∈ I_m0, (nuMod d (m0.natAbs * gm) : ℝ)
          ≤ C_sub * (nuMod d gm : ℝ) * (2 * (C_sub * (nuMod d go : ℝ) * ((C_nu + 1) * (Q_max : ℝ)))) :=
            le_trans hsub_step (mul_le_mul_of_nonneg_left
              (le_trans hunion_le (mul_le_mul_of_nonneg_left hq_sum (by norm_num))) (by positivity))
        _ ≤ C_sub * (nuMod d gm : ℝ) *
              (2 * (C_sub * (nuMod d go : ℝ) * ((C_nu + 1) * (2 * (M0 / (go : ℝ)))))) := by
            gcongr
        _ ≤ 8 * C_sub ^ 2 * (C_nu + 1) * (nuMod d go : ℝ) * (nuMod d gm : ℝ) * (M0 / (go : ℝ)) := by
            have : 0 ≤ C_sub ^ 2 * (C_nu + 1) * (nuMod d go : ℝ) * (nuMod d gm : ℝ) * (M0 / (go : ℝ)) := by
              positivity
            linarith
    have htotal : (#S : ℝ) ≤ C_K * (nuMod d go : ℝ) * (nuMod d gm : ℝ) *
        (U0 * W1 * W2 * M0 / (go : ℝ)) * min FQ FI * FR := by
      have hbox_sum : ∑ p ∈ BoxOut,
          (64 * (Real.sqrt |(d : ℝ)| + 1) * (nuMod d (p.2.2.2.natAbs * gm) : ℝ) * min FQ FI * FR) =
          U0 * W1 * W2 * (64 * (Real.sqrt |(d : ℝ)| + 1) * min FQ FI * FR) *
            ∑ m0 ∈ I_m0, (nuMod d (m0.natAbs * gm) : ℝ) := by
        have hc0 : (#I_u0 : ℝ) = U0 := hcard_Ico (e 0)
        have hc2 : (#I_w1 : ℝ) = W1 := hcard_Ico (e 2)
        have hc3 : (#I_w2 : ℝ) = W2 := hcard_Ico (e 3)
        dsimp [BoxOut]
        simp only [Finset.sum_product, Finset.sum_const, nsmul_eq_mul]
        rw [hc0, hc2, hc3]
        have hsum_pull : ∑ x ∈ I_m0,
            64 * (Real.sqrt |(d : ℝ)| + 1) * (nuMod d (x.natAbs * gm) : ℝ) * min FQ FI * FR =
            (64 * (Real.sqrt |(d : ℝ)| + 1) * min FQ FI * FR) *
              ∑ m0 ∈ I_m0, (nuMod d (m0.natAbs * gm) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m0 _ => ?_; ring
        rw [hsum_pull]; ring
      calc (#S : ℝ)
          ≤ ∑ p ∈ BoxOut,
              (#(S.filter fun t => t.u0 = p.1 ∧ t.w1 = p.2.1 ∧ t.w2 = p.2.2.1 ∧ t.m0 = p.2.2.2) : ℝ) := by
            exact_mod_cast hS_part
        _ ≤ ∑ p ∈ BoxOut,
              (64 * (Real.sqrt |(d : ℝ)| + 1) * (nuMod d (p.2.2.2.natAbs * gm) : ℝ) * min FQ FI * FR) :=
            Finset.sum_le_sum fun p _ => hfiber_le p.1 p.2.1 p.2.2.1 p.2.2.2
        _ = U0 * W1 * W2 * (64 * (Real.sqrt |(d : ℝ)| + 1) * min FQ FI * FR) *
              ∑ m0 ∈ I_m0, (nuMod d (m0.natAbs * gm) : ℝ) := hbox_sum
        _ ≤ U0 * W1 * W2 * (64 * (Real.sqrt |(d : ℝ)| + 1) * min FQ FI * FR) *
              (8 * C_sub ^ 2 * (C_nu + 1) * (nuMod d go : ℝ) * (nuMod d gm : ℝ) * (M0 / (go : ℝ))) := by
            refine mul_le_mul_of_nonneg_left hsum_m0 ?_
            have : 0 ≤ min FQ FI := le_min hFQ_nn hFI_nn
            positivity
        _ = C_K * (nuMod d go : ℝ) * (nuMod d gm : ℝ) *
              (U0 * W1 * W2 * M0 / (go : ℝ)) * min FQ FI * FR := by
            dsimp [C_K]; ring
    refine ⟨?_, ?_⟩
    · exact le_trans htotal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_left FQ FI) (by positivity)) hFR_nn)
    · exact le_trans htotal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_right FQ FI) (by positivity)) hFR_nn)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty, Nat.cast_zero]
    exact ⟨by positivity, by positivity⟩


/-! ### `S₃` Weyl Symmetry Wrapper, Divisibility Decay, and Cusp/Polytope Truncation -/

private lemma nuMod_one_le_one (d : ℤ) : (nuMod d 1 : ℝ) ≤ 1 := by
  have h : nuMod d 1 ≤ 1 := by
    unfold nuMod; rw [dif_neg one_ne_zero]
    exact le_trans (Finset.card_le_univ _) (by simp)
  exact_mod_cast h

/-- Every torsor tuple has positive `Φ`, hence `1 ≤ chamberHeight k t`. -/
lemma torsor_chamberHeight_ge_one {d : ℤ} {t : RawTorsor} (ht : IsTorsorTuple d t) (k : Fin 3) :
    1 ≤ t.chamberHeight k := by
  rcases ht with ⟨hu0, hw0, hw1, hw2, _⟩
  have hphi_pos : 0 < t.phi := by unfold RawTorsor.phi; positivity
  have hphi1 : 1 ≤ t.phi.natAbs := Int.natAbs_pos.mpr hphi_pos.ne'
  fin_cases k <;> {
    unfold RawTorsor.chamberHeight
    exact le_trans hphi1 (le_trans (le_max_left _ _) (le_max_left _ _))
  }

/-- Base-2 logarithm conversion of a `(Q, I)` counting pair into LP hypothesis form. -/
private lemma log2R_pair_to_lp {y C_pair c go_v gm_v : ℝ} {go gm eu0 ew0 ew1 ew2 em0 em2 : ℕ}
    (hy : 0 < y) (hCp : 0 < C_pair) (hc : log2R C_pair ≤ c)
    (hgo : 1 ≤ go) (hgm : 1 ≤ gm)
    (hgo_v : go_v ≤ log2R (go : ℝ)) (hgm_v : gm_v ≤ log2R (gm : ℝ))
    (hQ : y ≤ C_pair *
      ((((2 ^ eu0 : ℕ) : ℝ) * ((2 ^ ew1 : ℕ) : ℝ) * ((2 ^ ew2 : ℕ) : ℝ) *
        ((2 ^ em0 : ℕ) : ℝ) / (go : ℝ))) *
      max (((2 ^ em2 : ℕ) : ℝ) / ((gm : ℝ) * ((2 ^ eu0 : ℕ) : ℝ) * ((2 ^ ew1 : ℕ) : ℝ))) 1 *
      max (((2 ^ ew0 : ℕ) : ℝ) / ((2 ^ ew1 : ℕ) : ℝ)) 1)
    (hI : y ≤ C_pair *
      ((((2 ^ eu0 : ℕ) : ℝ) * ((2 ^ ew1 : ℕ) : ℝ) * ((2 ^ ew2 : ℕ) : ℝ) *
        ((2 ^ em0 : ℕ) : ℝ) / (go : ℝ))) *
      max (Real.sqrt (((2 ^ em2 : ℕ) : ℝ) / ((2 ^ em0 : ℕ) : ℝ)) / (gm : ℝ))
        (max (((2 ^ eu0 : ℕ) : ℝ) * ((2 ^ ew1 : ℕ) : ℝ) / (((2 ^ em0 : ℕ) : ℝ) * (gm : ℝ))) 1) *
      max (((2 ^ ew0 : ℕ) : ℝ) / ((2 ^ ew1 : ℕ) : ℝ)) 1) :
    log2R y ≤ (eu0 : ℝ) + (ew1 : ℝ) + (ew2 : ℝ) + (em0 : ℝ) - go_v +
      max ((em2 : ℝ) - gm_v - (eu0 : ℝ) - (ew1 : ℝ)) 0 +
      max ((ew0 : ℝ) - (ew1 : ℝ)) 0 + c ∧
    log2R y ≤ (eu0 : ℝ) + (ew1 : ℝ) + (ew2 : ℝ) + (em0 : ℝ) - go_v +
      max ((1 / 2 : ℝ) * (em2 : ℝ) - (1 / 2 : ℝ) * (em0 : ℝ) - gm_v)
        (max ((eu0 : ℝ) + (ew1 : ℝ) - (em0 : ℝ) - gm_v) 0) +
      max ((ew0 : ℝ) - (ew1 : ℝ)) 0 + c := by
  have hgo_r : (0 : ℝ) < (go : ℝ) := by exact_mod_cast (by omega : 0 < go)
  have hgm_r : (0 : ℝ) < (gm : ℝ) := by exact_mod_cast (by omega : 0 < gm)
  have hp0 : (0 : ℝ) < ((2 ^ eu0 : ℕ) : ℝ) := by positivity
  have hpw0 : (0 : ℝ) < ((2 ^ ew0 : ℕ) : ℝ) := by positivity
  have hpw1 : (0 : ℝ) < ((2 ^ ew1 : ℕ) : ℝ) := by positivity
  have hpw2 : (0 : ℝ) < ((2 ^ ew2 : ℕ) : ℝ) := by positivity
  have hpm0 : (0 : ℝ) < ((2 ^ em0 : ℕ) : ℝ) := by positivity
  have hpm2 : (0 : ℝ) < ((2 ^ em2 : ℕ) : ℝ) := by positivity
  have hbase_pos : 0 < ((2 ^ eu0 : ℕ) : ℝ) * ((2 ^ ew1 : ℕ) : ℝ) * ((2 ^ ew2 : ℕ) : ℝ) *
      ((2 ^ em0 : ℕ) : ℝ) / (go : ℝ) := by positivity
  have hlog_base : log2R (((2 ^ eu0 : ℕ) : ℝ) * ((2 ^ ew1 : ℕ) : ℝ) * ((2 ^ ew2 : ℕ) : ℝ) *
      ((2 ^ em0 : ℕ) : ℝ) / (go : ℝ)) =
      (eu0 : ℝ) + (ew1 : ℝ) + (ew2 : ℝ) + (em0 : ℝ) - log2R (go : ℝ) := by
    rw [log2R_div (by positivity) hgo_r, log2R_mul (by positivity) hpm0,
      log2R_mul (by positivity) hpw2, log2R_mul hp0 hpw1,
      log2R_two_pow, log2R_two_pow, log2R_two_pow, log2R_two_pow]
  have hFR_pos : 0 < max (((2 ^ ew0 : ℕ) : ℝ) / ((2 ^ ew1 : ℕ) : ℝ)) 1 :=
    lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlog_FR : log2R (max (((2 ^ ew0 : ℕ) : ℝ) / ((2 ^ ew1 : ℕ) : ℝ)) 1) =
      max ((ew0 : ℝ) - (ew1 : ℝ)) 0 := by
    rw [log2R_max (by positivity) zero_lt_one, log2R_div hpw0 hpw1,
      log2R_two_pow, log2R_two_pow, log2R_one]
  constructor
  · have hFQ_pos : 0 < max (((2 ^ em2 : ℕ) : ℝ) /
        ((gm : ℝ) * ((2 ^ eu0 : ℕ) : ℝ) * ((2 ^ ew1 : ℕ) : ℝ))) 1 :=
      lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have h1 := log2R_le_log2R hy hQ
    rw [log2R_mul (by positivity) hFR_pos, log2R_mul (by positivity) hFQ_pos,
      log2R_mul hCp hbase_pos, hlog_base, hlog_FR,
      log2R_max (by positivity) zero_lt_one,
      log2R_div hpm2 (by positivity), log2R_mul (by positivity) hpw1,
      log2R_mul hgm_r hp0, log2R_two_pow, log2R_two_pow, log2R_two_pow, log2R_one] at h1
    have hmax_le : max ((em2 : ℝ) - (log2R (gm : ℝ) + (eu0 : ℝ) + (ew1 : ℝ))) 0 ≤
        max ((em2 : ℝ) - gm_v - (eu0 : ℝ) - (ew1 : ℝ)) 0 :=
      max_le_max_right 0 (by linarith only [hgm_v])
    linarith only [h1, hmax_le, hgo_v, hc]
  · have hFI_pos : 0 < max (Real.sqrt (((2 ^ em2 : ℕ) : ℝ) / ((2 ^ em0 : ℕ) : ℝ)) / (gm : ℝ))
        (max (((2 ^ eu0 : ℕ) : ℝ) * ((2 ^ ew1 : ℕ) : ℝ) / (((2 ^ em0 : ℕ) : ℝ) * (gm : ℝ))) 1) :=
      lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
    have h1 := log2R_le_log2R hy hI
    rw [log2R_mul (by positivity) hFR_pos, log2R_mul (by positivity) hFI_pos,
      log2R_mul hCp hbase_pos, hlog_base, hlog_FR,
      log2R_max (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_right _ _)),
      log2R_div (Real.sqrt_pos.mpr (by positivity)) hgm_r,
      log2R_sqrt (by positivity), log2R_div hpm2 hpm0,
      log2R_max (by positivity) zero_lt_one,
      log2R_div (by positivity) (by positivity), log2R_mul hp0 hpw1, log2R_mul hpm0 hgm_r,
      log2R_two_pow, log2R_two_pow, log2R_two_pow, log2R_two_pow, log2R_one] at h1
    have hmax_inner : max ((eu0 : ℝ) + (ew1 : ℝ) - ((em0 : ℝ) + log2R (gm : ℝ))) 0 ≤
        max ((eu0 : ℝ) + (ew1 : ℝ) - (em0 : ℝ) - gm_v) 0 :=
      max_le_max_right 0 (by linarith only [hgm_v])
    have hmax_outer : max ((1 / 2 : ℝ) * ((em2 : ℝ) - (em0 : ℝ)) - log2R (gm : ℝ))
        (max ((eu0 : ℝ) + (ew1 : ℝ) - ((em0 : ℝ) + log2R (gm : ℝ))) 0) ≤
        max ((1 / 2 : ℝ) * (em2 : ℝ) - (1 / 2 : ℝ) * (em0 : ℝ) - gm_v)
          (max ((eu0 : ℝ) + (ew1 : ℝ) - (em0 : ℝ) - gm_v) 0) :=
      max_le_max (by linarith only [hgm_v]) hmax_inner
    linarith only [h1, hmax_outer, hgo_v, hc]

set_option maxHeartbeats 600000 in
/-- Master single-box `S₃` LP decay theorem combining the 11 Plücker syzygies and all 6 Weyl-permuted
counting bounds into `g₀^(-1/6)` divisibility decay and 4-deviation spatial decay. -/
private lemma exists_card_dyadicBox_lp_decay {d : ℤ} (hd_sq : ¬ IsSquare d) :
    ∃ C_box : ℝ, 1 ≤ C_box ∧
      ∀ (k : Fin 3) (X : ℝ) (g0 : ℕ) (e : Fin 7 → ℕ) (S : Finset RawTorsor),
        1 ≤ X → 1 ≤ g0 →
        (∀ t ∈ S, IsTorsorTuple d t ∧ (t.chamberHeight k : ℝ) ≤ X ∧
          inDyadicBox e t ∧ g0 ∣ t.m0.natAbs) →
        (#S : ℝ) ≤ C_box * (nuMod d g0 : ℝ) * X / (g0 : ℝ) ^ (1 / 6 : ℝ) ∧
        (g0 = 1 →
          (#S : ℝ) ≤ C_box * X *
            (2 : ℝ) ^ (-(1 / 144 : ℝ) *
              (|3 * (e 0 : ℝ) + 2 * (e 2 : ℝ) + 2 * (e 3 : ℝ) - (e 4 : ℝ) - log2R X| +
               |3 * (e 1 : ℝ) + 2 * (e 4 : ℝ) - (e 2 : ℝ) - (e 3 : ℝ) - log2R X| +
               |3 * (e 5 : ℝ) + 4 * (e 2 : ℝ) - 2 * (e 3 : ℝ) + (e 4 : ℝ) - 2 * log2R X| +
               |3 * (e 6 : ℝ) + 4 * (e 3 : ℝ) - 2 * (e 2 : ℝ) + (e 4 : ℝ) - 2 * log2R X|))) := by
  obtain ⟨C_pair, hCp_ge1, hpair⟩ := exists_card_dyadicBox_012_bound hd_sq
  have hCp_pos : 0 < C_pair := lt_of_lt_of_le zero_lt_one hCp_ge1
  set c0 : ℝ := log2R (8 * (|(d : ℝ)| + 2) ^ 4)
  have hc0_nn : 0 ≤ c0 := by
    apply log2R_nonneg
    have : 2 ≤ |(d : ℝ)| + 2 := by linarith [abs_nonneg (d : ℝ)]
    have : 1 ≤ (|(d : ℝ)| + 2) ^ 4 := one_le_pow₀ (by linarith)
    linarith
  set c : ℝ := max c0 (log2R C_pair)
  have hc_nn : 0 ≤ c := le_trans hc0_nn (le_max_left _ _)
  have hc0_le : c0 ≤ c := le_max_left _ _
  have hCp_le : log2R C_pair ≤ c := le_max_right _ _
  set C_box : ℝ := (2 : ℝ) ^ (3 * c + 1)
  have hCbox_ge1 : 1 ≤ C_box := by
    dsimp [C_box]
    calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
      _ ≤ (2 : ℝ) ^ (3 * c + 1) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  refine ⟨C_box, hCbox_ge1, ?_⟩
  intro k X g0 e S hX1 hg0 hS
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  set b : ℝ := log2R X
  have hb_nn : 0 ≤ b := log2R_nonneg hX1
  by_cases hSne : S.Nonempty
  · obtain ⟨t0, ht0_S⟩ := hSne
    obtain ⟨ht0_tup, ht0_ch, ht0_box, ht0_dvd⟩ := hS t0 ht0_S
    obtain ⟨hPhi0, hProd0, hL0_0, hL1_0, hL2_0, hQ0_0, hQ1_0, hQ2_0, hT0_0, hT1_0, hT2_0, _⟩ :=
      plucker_dyadic_log_bounds hX1 (rfl : b = log2R X)
        (rfl : c0 = log2R (8 * (|(d : ℝ)| + 2) ^ 4)) ht0_tup ht0_ch ht0_box
    have hPhi  : 2 * (e 0 : ℝ) + (e 1 : ℝ) + (e 2 : ℝ) + (e 3 : ℝ) ≤ b + c := by
      linarith only [hPhi0, hc0_le]
    have hProd : (e 0 : ℝ) + (e 1 : ℝ) + (e 2 : ℝ) + (e 3 : ℝ) +
        (e 4 : ℝ) + (e 5 : ℝ) + (e 6 : ℝ) ≤ 2 * b + c := by linarith only [hProd0, hc0_le]
    have hL0 : (e 0 : ℝ) + 2 * (e 1 : ℝ) + (e 4 : ℝ) ≤ b + c := by linarith only [hL0_0, hc0_le]
    have hL1 : (e 0 : ℝ) + 2 * (e 2 : ℝ) + (e 5 : ℝ) ≤ b + c := by linarith only [hL1_0, hc0_le]
    have hL2 : (e 0 : ℝ) + 2 * (e 3 : ℝ) + (e 6 : ℝ) ≤ b + c := by linarith only [hL2_0, hc0_le]
    have hQ0 : 2 * (e 0 : ℝ) + 2 * (e 2 : ℝ) + 2 * (e 3 : ℝ) + (e 5 : ℝ) + (e 6 : ℝ) ≤
        2 * b + c := by linarith only [hQ0_0, hc0_le]
    have hQ1 : 2 * (e 0 : ℝ) + 2 * (e 1 : ℝ) + 2 * (e 3 : ℝ) + (e 4 : ℝ) + (e 6 : ℝ) ≤
        2 * b + c := by linarith only [hQ1_0, hc0_le]
    have hQ2 : 2 * (e 0 : ℝ) + 2 * (e 1 : ℝ) + 2 * (e 2 : ℝ) + (e 4 : ℝ) + (e 5 : ℝ) ≤
        2 * b + c := by linarith only [hQ2_0, hc0_le]
    have hT0 : 2 * (e 1 : ℝ) + 2 * (e 4 : ℝ) + (e 5 : ℝ) + (e 6 : ℝ) ≤ 2 * b + c := by
      linarith only [hT0_0, hc0_le]
    have hT1 : 2 * (e 2 : ℝ) + (e 4 : ℝ) + 2 * (e 5 : ℝ) + (e 6 : ℝ) ≤ 2 * b + c := by
      linarith only [hT1_0, hc0_le]
    have hT2 : 2 * (e 3 : ℝ) + (e 4 : ℝ) + (e 5 : ℝ) + 2 * (e 6 : ℝ) ≤ 2 * b + c := by
      linarith only [hT2_0, hc0_le]
    -- Apply `hpair` across all 6 `S₃` Weyl permutations
    have hp01 := hpair e g0 1 S hg0 le_rfl (fun t ht => by
      obtain ⟨h1, _, h3, h4⟩ := hS t ht; exact ⟨h1, h3, h4, one_dvd _⟩)
    let f02 : RawTorsor → RawTorsor := fun t => t.swap01.swap02.swap01
    have hinj02 : Function.Injective f02 :=
      Function.LeftInverse.injective (g := f02) (fun t => by cases t; rfl)
    have hp02 := hpair ![e 0, e 1, e 3, e 2, e 4, e 6, e 5] g0 1 (S.image f02) hg0 le_rfl
      (fun t' ht' => by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht'
        obtain ⟨h1, _, h3, h4⟩ := hS t ht
        rcases h3 with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩
        exact ⟨h1.swap01.swap02.swap01,
          ⟨b0, b1, b2, b3, b6, b7, b4, b5, b8, b9, b12, b13, b10, b11⟩, h4, one_dvd _⟩)
    rw [Finset.card_image_of_injective S hinj02] at hp02
    let f10 : RawTorsor → RawTorsor := fun t => t.swap01
    have hinj10 : Function.Injective f10 :=
      Function.LeftInverse.injective (g := f10) (fun t => by cases t; rfl)
    have hp10 := hpair ![e 0, e 2, e 1, e 3, e 5, e 4, e 6] 1 1 (S.image f10) le_rfl le_rfl
      (fun t' ht' => by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht'
        obtain ⟨h1, _, h3, _⟩ := hS t ht
        rcases h3 with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩
        exact ⟨h1.swap01,
          ⟨b0, b1, b4, b5, b2, b3, b6, b7, b10, b11, b8, b9, b12, b13⟩, one_dvd _, one_dvd _⟩)
    rw [Finset.card_image_of_injective S hinj10] at hp10
    let f12 : RawTorsor → RawTorsor := fun t => t.swap02.swap01
    let f20 : RawTorsor → RawTorsor := fun t => t.swap01.swap02
    have hinj12 : Function.Injective f12 :=
      Function.LeftInverse.injective (g := f20) (fun t => by cases t; rfl)
    have hinj20 : Function.Injective f20 :=
      Function.LeftInverse.injective (g := f12) (fun t => by cases t; rfl)
    have hp12 := hpair ![e 0, e 2, e 3, e 1, e 5, e 6, e 4] 1 g0 (S.image f12) le_rfl hg0
      (fun t' ht' => by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht'
        obtain ⟨h1, _, h3, h4⟩ := hS t ht
        rcases h3 with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩
        exact ⟨h1.swap02.swap01,
          ⟨b0, b1, b4, b5, b6, b7, b2, b3, b10, b11, b12, b13, b8, b9⟩, one_dvd _, h4⟩)
    rw [Finset.card_image_of_injective S hinj12] at hp12
    have hp20 := hpair ![e 0, e 3, e 1, e 2, e 6, e 4, e 5] 1 1 (S.image f20) le_rfl le_rfl
      (fun t' ht' => by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht'
        obtain ⟨h1, _, h3, _⟩ := hS t ht
        rcases h3 with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩
        exact ⟨h1.swap01.swap02,
          ⟨b0, b1, b6, b7, b2, b3, b4, b5, b12, b13, b8, b9, b10, b11⟩, one_dvd _, one_dvd _⟩)
    rw [Finset.card_image_of_injective S hinj20] at hp20
    let f21 : RawTorsor → RawTorsor := fun t => t.swap02
    have hinj21 : Function.Injective f21 :=
      Function.LeftInverse.injective (g := f21) (fun t => by cases t; rfl)
    have hp21 := hpair ![e 0, e 3, e 2, e 1, e 6, e 5, e 4] 1 g0 (S.image f21) le_rfl hg0
      (fun t' ht' => by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht'
        obtain ⟨h1, _, h3, h4⟩ := hS t ht
        rcases h3 with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩
        exact ⟨h1.swap02,
          ⟨b0, b1, b6, b7, b4, b5, b2, b3, b12, b13, b10, b11, b8, b9⟩, one_dvd _, h4⟩)
    rw [Finset.card_image_of_injective S hinj21] at hp21
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hp02 hp10 hp12 hp20 hp21
    -- Since `S` is nonempty, `1 ≤ #S` and `1 ≤ nuMod d g0`
    have hS_pos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨t0, ht0_S⟩)
    have hnu1 : (nuMod d 1 : ℝ) ≤ 1 := nuMod_one_le_one d
    have hnu_g0_pos : 1 ≤ nuMod d g0 := by
      by_contra h0
      have hnu_z : nuMod d g0 = 0 := by omega
      have := hp01.1
      rw [hnu_z, Nat.cast_zero, mul_zero] at this
      simp only [zero_mul] at this
      linarith only [hS_pos, this]
    have hnu_r_pos : (0 : ℝ) < (nuMod d g0 : ℝ) := by exact_mod_cast (by omega : 0 < nuMod d g0)
    have hnu_r_ge1 : (1 : ℝ) ≤ (nuMod d g0 : ℝ) := by exact_mod_cast hnu_g0_pos
    set y : ℝ := (#S : ℝ) / (nuMod d g0 : ℝ)
    have hy_pos : 0 < y := div_pos hS_pos hnu_r_pos
    have hnu1_le_g0 : (nuMod d 1 : ℝ) ≤ (nuMod d g0 : ℝ) := le_trans hnu1 hnu_r_ge1
    have hdiv_nu_g1 : ∀ B1 B2 B3 : ℝ, 0 ≤ B1 → 0 ≤ B2 → 0 ≤ B3 →
        (#S : ℝ) ≤ C_pair * (nuMod d g0 : ℝ) * (nuMod d 1 : ℝ) * B1 * B2 * B3 →
        y ≤ C_pair * B1 * B2 * B3 := fun B1 B2 B3 _ _ _ hle => by
      rw [div_le_iff₀ hnu_r_pos]
      calc (#S : ℝ) ≤ C_pair * (nuMod d g0 : ℝ) * (nuMod d 1 : ℝ) * B1 * B2 * B3 := hle
        _ ≤ C_pair * (nuMod d g0 : ℝ) * 1 * B1 * B2 * B3 := by gcongr
        _ = C_pair * B1 * B2 * B3 * (nuMod d g0 : ℝ) := by ring
    have hdiv_nu_1g : ∀ B1 B2 B3 : ℝ, 0 ≤ B1 → 0 ≤ B2 → 0 ≤ B3 →
        (#S : ℝ) ≤ C_pair * (nuMod d 1 : ℝ) * (nuMod d g0 : ℝ) * B1 * B2 * B3 →
        y ≤ C_pair * B1 * B2 * B3 := fun B1 B2 B3 _ _ _ hle => by
      rw [div_le_iff₀ hnu_r_pos]
      calc (#S : ℝ) ≤ C_pair * (nuMod d 1 : ℝ) * (nuMod d g0 : ℝ) * B1 * B2 * B3 := hle
        _ ≤ C_pair * 1 * (nuMod d g0 : ℝ) * B1 * B2 * B3 := by gcongr
        _ = C_pair * B1 * B2 * B3 * (nuMod d g0 : ℝ) := by ring
    have hdiv_nu_11 : ∀ B1 B2 B3 : ℝ, 0 ≤ B1 → 0 ≤ B2 → 0 ≤ B3 →
        (#S : ℝ) ≤ C_pair * (nuMod d 1 : ℝ) * (nuMod d 1 : ℝ) * B1 * B2 * B3 →
        y ≤ C_pair * B1 * B2 * B3 := fun B1 B2 B3 _ _ _ hle => by
      rw [div_le_iff₀ hnu_r_pos]
      calc (#S : ℝ) ≤ C_pair * (nuMod d 1 : ℝ) * (nuMod d 1 : ℝ) * B1 * B2 * B3 := hle
        _ ≤ C_pair * 1 * (nuMod d g0 : ℝ) * B1 * B2 * B3 := by gcongr
        _ = C_pair * B1 * B2 * B3 * (nuMod d g0 : ℝ) := by ring
    -- Build the 12 LP hypotheses parameterized by `gv ∈ [0, min (log2R g0) (e 4)]`
    have hlp_all : ∀ gv : ℝ, 0 ≤ gv → gv ≤ log2R (g0 : ℝ) → gv ≤ (e 4 : ℝ) →
        log2R y + (1 / 6 : ℝ) * gv ≤ b + 3 * c ∧
        (gv = 0 →
          log2R y + (1 / 144 : ℝ) *
            (|3 * (e 0 : ℝ) + 2 * (e 2 : ℝ) + 2 * (e 3 : ℝ) - (e 4 : ℝ) - b| +
             |3 * (e 1 : ℝ) + 2 * (e 4 : ℝ) - (e 2 : ℝ) - (e 3 : ℝ) - b| +
             |3 * (e 5 : ℝ) + 4 * (e 2 : ℝ) - 2 * (e 3 : ℝ) + (e 4 : ℝ) - 2 * b| +
             |3 * (e 6 : ℝ) + 4 * (e 3 : ℝ) - 2 * (e 2 : ℝ) + (e 4 : ℝ) - 2 * b|) ≤ b + 3 * c) := by
      intro gv hgv_nn hgv_log hgv_e4
      have hlog1 : (0 : ℝ) ≤ log2R ((1 : ℕ) : ℝ) := by push_cast; rw [log2R_one]
      have hg0_pos_r : (0 : ℝ) < (g0 : ℝ) := by exact_mod_cast (by omega : 0 < g0)
      obtain ⟨hQ01, hI01⟩ := log2R_pair_to_lp hy_pos hCp_pos hCp_le hg0 le_rfl hgv_log hlog1
        (hdiv_nu_g1 _ _ _ (by positivity) (by positivity) (by positivity) hp01.1)
        (hdiv_nu_g1 _ _ _ (by positivity) (le_trans zero_le_one (le_trans (le_max_right _ _) (le_max_right _ _))) (by positivity) hp01.2)
      obtain ⟨hQ02, hI02⟩ := log2R_pair_to_lp hy_pos hCp_pos hCp_le hg0 le_rfl hgv_log hlog1
        (hdiv_nu_g1 _ _ _ (by positivity) (by positivity) (by positivity) hp02.1)
        (hdiv_nu_g1 _ _ _ (by positivity) (le_trans zero_le_one (le_trans (le_max_right _ _) (le_max_right _ _))) (by positivity) hp02.2)
      obtain ⟨hQ10, hI10⟩ := log2R_pair_to_lp hy_pos hCp_pos hCp_le le_rfl le_rfl hlog1 hlog1
        (hdiv_nu_11 _ _ _ (by positivity) (by positivity) (by positivity) hp10.1)
        (hdiv_nu_11 _ _ _ (by positivity) (le_trans zero_le_one (le_trans (le_max_right _ _) (le_max_right _ _))) (by positivity) hp10.2)
      obtain ⟨hQ12, hI12⟩ := log2R_pair_to_lp hy_pos hCp_pos hCp_le le_rfl hg0 hlog1 hgv_log
        (hdiv_nu_1g _ _ _ (by positivity) (by positivity) (by positivity) hp12.1)
        (hdiv_nu_1g _ _ _ (by positivity) (le_trans zero_le_one (le_trans (le_max_right _ _) (le_max_right _ _))) (by positivity) hp12.2)
      obtain ⟨hQ20, hI20⟩ := log2R_pair_to_lp hy_pos hCp_pos hCp_le le_rfl le_rfl hlog1 hlog1
        (hdiv_nu_11 _ _ _ (by positivity) (by positivity) (by positivity) hp20.1)
        (hdiv_nu_11 _ _ _ (by positivity) (le_trans zero_le_one (le_trans (le_max_right _ _) (le_max_right _ _))) (by positivity) hp20.2)
      obtain ⟨hQ21, hI21⟩ := log2R_pair_to_lp hy_pos hCp_pos hCp_le le_rfl hg0 hlog1 hgv_log
        (hdiv_nu_1g _ _ _ (by positivity) (by positivity) (by positivity) hp21.1)
        (hdiv_nu_1g _ _ _ (by positivity) (le_trans zero_le_one (le_trans (le_max_right _ _) (le_max_right _ _))) (by positivity) hp21.2)
      simp only [sub_zero] at hQ01 hI01 hQ02 hI02 hQ10 hI10 hQ12 hI12 hQ20 hI20 hQ21 hI21
      have h0_nn : (0 : ℝ) ≤ (e 0 : ℝ) := Nat.cast_nonneg _
      have h1_nn : (0 : ℝ) ≤ (e 1 : ℝ) := Nat.cast_nonneg _
      have h2_nn : (0 : ℝ) ≤ (e 2 : ℝ) := Nat.cast_nonneg _
      have h3_nn : (0 : ℝ) ≤ (e 3 : ℝ) := Nat.cast_nonneg _
      have h4_nn : (0 : ℝ) ≤ (e 4 : ℝ) := Nat.cast_nonneg _
      have h5_nn : (0 : ℝ) ≤ (e 5 : ℝ) := Nat.cast_nonneg _
      have h6_nn : (0 : ℝ) ≤ (e 6 : ℝ) := Nat.cast_nonneg _
      have hpg0 := dyadic_lp_pg0 h0_nn h1_nn h2_nn h3_nn h4_nn h5_nn h6_nn hgv_nn hb_nn hc_nn
        hgv_e4 hPhi hProd hL0 hL1 hL2 hQ0 hQ1 hQ2 hT0 hT1 hT2
        hQ01 hQ02 hQ10 hQ12 hQ20 hQ21 hI01 hI02 hI10 hI12 hI20 hI21
      refine ⟨hpg0, fun hgv0 => ?_⟩
      set D1 : ℝ := 3 * (e 0 : ℝ) + 2 * (e 2 : ℝ) + 2 * (e 3 : ℝ) - (e 4 : ℝ) - b
      set D2 : ℝ := 3 * (e 1 : ℝ) + 2 * (e 4 : ℝ) - (e 2 : ℝ) - (e 3 : ℝ) - b
      set D3 : ℝ := 3 * (e 5 : ℝ) + 4 * (e 2 : ℝ) - 2 * (e 3 : ℝ) + (e 4 : ℝ) - 2 * b
      set D4 : ℝ := 3 * (e 6 : ℝ) + 4 * (e 3 : ℝ) - 2 * (e 2 : ℝ) + (e 4 : ℝ) - 2 * b
      have hpD1 := dyadic_lp_pD1 h0_nn h1_nn h2_nn h3_nn h4_nn h5_nn h6_nn hgv_nn hb_nn hc_nn
        hgv_e4 hPhi hProd hL0 hL1 hL2 hQ0 hQ1 hQ2 hT0 hT1 hT2
        hQ01 hQ02 hQ10 hQ12 hQ20 hQ21 hI01 hI02 hI10 hI12 hI20 hI21 hgv0
      have hmD1 := dyadic_lp_mD1 h0_nn h1_nn h2_nn h3_nn h4_nn h5_nn h6_nn hgv_nn hb_nn hc_nn
        hgv_e4 hPhi hProd hL0 hL1 hL2 hQ0 hQ1 hQ2 hT0 hT1 hT2
        hQ01 hQ02 hQ10 hQ12 hQ20 hQ21 hI01 hI02 hI10 hI12 hI20 hI21 hgv0
      have hpD2 := dyadic_lp_pD2 h0_nn h1_nn h2_nn h3_nn h4_nn h5_nn h6_nn hgv_nn hb_nn hc_nn
        hgv_e4 hPhi hProd hL0 hL1 hL2 hQ0 hQ1 hQ2 hT0 hT1 hT2
        hQ01 hQ02 hQ10 hQ12 hQ20 hQ21 hI01 hI02 hI10 hI12 hI20 hI21 hgv0
      have hmD2 := dyadic_lp_mD2 h0_nn h1_nn h2_nn h3_nn h4_nn h5_nn h6_nn hgv_nn hb_nn hc_nn
        hgv_e4 hPhi hProd hL0 hL1 hL2 hQ0 hQ1 hQ2 hT0 hT1 hT2
        hQ01 hQ02 hQ10 hQ12 hQ20 hQ21 hI01 hI02 hI10 hI12 hI20 hI21 hgv0
      have hpD3 := dyadic_lp_pD3 h0_nn h1_nn h2_nn h3_nn h4_nn h5_nn h6_nn hgv_nn hb_nn hc_nn
        hgv_e4 hPhi hProd hL0 hL1 hL2 hQ0 hQ1 hQ2 hT0 hT1 hT2
        hQ01 hQ02 hQ10 hQ12 hQ20 hQ21 hI01 hI02 hI10 hI12 hI20 hI21 hgv0
      have hmD3 := dyadic_lp_mD3 h0_nn h1_nn h2_nn h3_nn h4_nn h5_nn h6_nn hgv_nn hb_nn hc_nn
        hgv_e4 hPhi hProd hL0 hL1 hL2 hQ0 hQ1 hQ2 hT0 hT1 hT2
        hQ01 hQ02 hQ10 hQ12 hQ20 hQ21 hI01 hI02 hI10 hI12 hI20 hI21 hgv0
      -- `1 ↔ 2` symmetry gives `±D4` directly from `dyadic_lp_pD3` and `dyadic_lp_mD3`
      have hpD4 := dyadic_lp_pD3 h0_nn h1_nn h3_nn h2_nn h4_nn h6_nn h5_nn hgv_nn hb_nn hc_nn
        hgv_e4 (by linarith only [hPhi]) (by linarith only [hProd]) hL0 hL2 hL1
        (by linarith only [hQ0]) hQ2 hQ1 (by linarith only [hT0])
        (by linarith only [hT2]) (by linarith only [hT1])
        hQ02 hQ01 hQ20 hQ21 hQ10 hQ12 hI02 hI01 hI20 hI21 hI10 hI12 hgv0
      have hmD4 := dyadic_lp_mD3 h0_nn h1_nn h3_nn h2_nn h4_nn h6_nn h5_nn hgv_nn hb_nn hc_nn
        hgv_e4 (by linarith only [hPhi]) (by linarith only [hProd]) hL0 hL2 hL1
        (by linarith only [hQ0]) hQ2 hQ1 (by linarith only [hT0])
        (by linarith only [hT2]) (by linarith only [hT1])
        hQ02 hQ01 hQ20 hQ21 hQ10 hQ12 hI02 hI01 hI20 hI21 hI10 hI12 hgv0
      have habs1 : log2R y + (1 / 36 : ℝ) * |D1| ≤ b + 3 * c := by
        rcases abs_cases D1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
          (dsimp only [D1]; linarith only [hpD1, hmD1])
      have habs2 : log2R y + (1 / 36 : ℝ) * |D2| ≤ b + 3 * c := by
        rcases abs_cases D2 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
          (dsimp only [D2]; linarith only [hpD2, hmD2])
      have habs3 : log2R y + (1 / 36 : ℝ) * |D3| ≤ b + 3 * c := by
        rcases abs_cases D3 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
          (dsimp only [D3]; linarith only [hpD3, hmD3])
      have habs4 : log2R y + (1 / 36 : ℝ) * |D4| ≤ b + 3 * c := by
        rcases abs_cases D4 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
          (dsimp only [D4]; linarith only [hpD4, hmD4])
      linarith only [habs1, habs2, habs3, habs4]
    constructor
    · -- Part (a): `g0^(-1/6)` divisibility decay
      set gv : ℝ := min (log2R (g0 : ℝ)) (e 4 : ℝ)
      have hgv_nn : 0 ≤ gv := le_min (log2R_nonneg (by exact_mod_cast hg0)) (Nat.cast_nonneg _)
      have hpg0 := (hlp_all gv hgv_nn (min_le_left _ _) (min_le_right _ _)).1
      have hg0_le_2e4 : (g0 : ℝ) ≤ ((2 ^ (e 4 + 1) : ℕ) : ℝ) := by
        have h1 : g0 ≤ t0.m0.natAbs :=
          Nat.le_of_dvd (Int.natAbs_pos.mpr ht0_tup.2.2.2.2.1) ht0_dvd
        exact_mod_cast le_trans h1 ht0_box.2.2.2.2.2.2.2.2.2.1.le
      have hlog_g0_le : log2R (g0 : ℝ) - 1 ≤ gv := by
        have h1 := log2R_le_log2R (by exact_mod_cast (by omega : 0 < g0)) hg0_le_2e4
        rw [log2R_two_pow] at h1; push_cast at h1
        dsimp [gv]; exact le_min (by linarith) (by linarith only [h1])
      have hexp : log2R y ≤ (3 * c + 1) + b + (-(1 / 6 : ℝ) * log2R (g0 : ℝ)) := by
        linarith only [hpg0, hlog_g0_le]
      have hrpow := Real.rpow_le_rpow_of_exponent_le one_le_two hexp
      have hg0_pos : (0 : ℝ) < (g0 : ℝ) := by exact_mod_cast (by omega : 0 < g0)
      rw [two_rpow_log2R hy_pos, Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two,
        two_rpow_log2R hX_pos] at hrpow
      have hg0_rpow : (2 : ℝ) ^ (-(1 / 6 : ℝ) * log2R (g0 : ℝ)) =
          ((g0 : ℝ) ^ (1 / 6 : ℝ))⁻¹ := by
        rw [mul_comm, Real.rpow_mul zero_le_two, two_rpow_log2R hg0_pos, Real.rpow_neg hg0_pos.le]
      rw [hg0_rpow] at hrpow
      dsimp [y, C_box] at hrpow ⊢
      rw [div_le_iff₀ hnu_r_pos] at hrpow
      calc (#S : ℝ) ≤ (2 : ℝ) ^ (3 * c + 1) * X * ((g0 : ℝ) ^ (1 / 6 : ℝ))⁻¹ *
            (nuMod d g0 : ℝ) := hrpow
        _ = (2 : ℝ) ^ (3 * c + 1) * (nuMod d g0 : ℝ) * X / (g0 : ℝ) ^ (1 / 6 : ℝ) := by
            rw [div_eq_mul_inv]; ring
    · -- Part (b): 4-deviation spatial decay when `g0 = 1`
      intro hg0_eq
      set D1 : ℝ := 3 * (e 0 : ℝ) + 2 * (e 2 : ℝ) + 2 * (e 3 : ℝ) - (e 4 : ℝ) - log2R X
      set D2 : ℝ := 3 * (e 1 : ℝ) + 2 * (e 4 : ℝ) - (e 2 : ℝ) - (e 3 : ℝ) - log2R X
      set D3 : ℝ := 3 * (e 5 : ℝ) + 4 * (e 2 : ℝ) - 2 * (e 3 : ℝ) + (e 4 : ℝ) - 2 * log2R X
      set D4 : ℝ := 3 * (e 6 : ℝ) + 4 * (e 3 : ℝ) - 2 * (e 2 : ℝ) + (e 4 : ℝ) - 2 * log2R X
      have hsp := (hlp_all 0 le_rfl (log2R_nonneg (by exact_mod_cast hg0))
        (Nat.cast_nonneg _)).2 rfl
      have hexp : log2R y ≤ (3 * c + 1) + b +
          (-(1 / 144 : ℝ) * (|D1| + |D2| + |D3| + |D4|)) := by
        linarith only [hsp]
      have hrpow := Real.rpow_le_rpow_of_exponent_le one_le_two hexp
      rw [two_rpow_log2R hy_pos, Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two,
        two_rpow_log2R hX_pos] at hrpow
      dsimp [y, C_box] at hrpow ⊢
      rw [div_le_iff₀ hnu_r_pos] at hrpow
      have hnu_eq1 : (nuMod d g0 : ℝ) ≤ 1 := hg0_eq ▸ hnu1
      calc (#S : ℝ)
          ≤ (2 : ℝ) ^ (3 * c + 1) * X *
              (2 : ℝ) ^ (-(1 / 144 : ℝ) * (|D1| + |D2| + |D3| + |D4|)) *
              (nuMod d g0 : ℝ) := hrpow
        _ ≤ (2 : ℝ) ^ (3 * c + 1) * X *
              (2 : ℝ) ^ (-(1 / 144 : ℝ) * (|D1| + |D2| + |D3| + |D4|)) * 1 := by gcongr
        _ = (2 : ℝ) ^ (3 * c + 1) * X *
              (2 : ℝ) ^ (-(1 / 144 : ℝ) * (|D1| + |D2| + |D3| + |D4|)) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty, Nat.cast_zero]
    exact ⟨by positivity, fun _ => by positivity⟩

/-- Partition of any bounded torsor finset into 7D dyadic buckets `[0, E]^7`. -/
private lemma card_le_sum_dyadic_7 {E : ℕ} (S : Finset RawTorsor)
    (hS : ∀ t ∈ S, inDyadicBox (dyadicIndex t) t ∧ ∀ i : Fin 7, dyadicIndex t i ≤ E) :
    #S ≤ ∑ e2 ∈ Finset.Iic E, ∑ e3 ∈ Finset.Iic E, ∑ e4 ∈ Finset.Iic E,
      ∑ e0 ∈ Finset.Iic E, ∑ e1 ∈ Finset.Iic E, ∑ e5 ∈ Finset.Iic E, ∑ e6 ∈ Finset.Iic E,
        #(S.filter (inDyadicBox ![e0, e1, e2, e3, e4, e5, e6])) := by
  let I := Finset.Iic E
  let Box7 := I ×ˢ (I ×ˢ (I ×ˢ (I ×ˢ (I ×ˢ (I ×ˢ I)))))
  let idx7 : RawTorsor → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ := fun t =>
    (dyadicIndex t 2, (dyadicIndex t 3, (dyadicIndex t 4,
      (dyadicIndex t 0, (dyadicIndex t 1, (dyadicIndex t 5, dyadicIndex t 6))))))
  have hmk_eq : ∀ t : RawTorsor,
      ![dyadicIndex t 0, dyadicIndex t 1, dyadicIndex t 2, dyadicIndex t 3,
        dyadicIndex t 4, dyadicIndex t 5, dyadicIndex t 6] = dyadicIndex t := fun t => by
    funext i; fin_cases i <;> rfl
  calc #S = ∑ _t ∈ S, 1 := by simp
    _ ≤ ∑ t ∈ S, ∑ p ∈ Box7,
          if inDyadicBox ![p.2.2.2.1, p.2.2.2.2.1, p.1, p.2.1, p.2.2.1,
            p.2.2.2.2.2.1, p.2.2.2.2.2.2] t then 1 else 0 := by
        refine Finset.sum_le_sum fun t ht => ?_
        obtain ⟨hbox_t, hle_t⟩ := hS t ht
        have hp_mem : idx7 t ∈ Box7 := by
          dsimp [Box7, I, idx7]
          simp only [Finset.mem_product, Finset.mem_Iic]
          exact ⟨hle_t 2, hle_t 3, hle_t 4, hle_t 0, hle_t 1, hle_t 5, hle_t 6⟩
        have hbox_p : inDyadicBox ![(idx7 t).2.2.2.1, (idx7 t).2.2.2.2.1, (idx7 t).1,
            (idx7 t).2.1, (idx7 t).2.2.1, (idx7 t).2.2.2.2.2.1, (idx7 t).2.2.2.2.2.2] t := by
          dsimp [idx7]; rwa [hmk_eq t]
        calc 1 = (if inDyadicBox ![(idx7 t).2.2.2.1, (idx7 t).2.2.2.2.1, (idx7 t).1,
              (idx7 t).2.1, (idx7 t).2.2.1, (idx7 t).2.2.2.2.2.1, (idx7 t).2.2.2.2.2.2] t
              then 1 else 0) := by rw [if_pos hbox_p]
          _ ≤ _ := Finset.single_le_sum
              (f := fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
                if inDyadicBox ![p.2.2.2.1, p.2.2.2.2.1, p.1, p.2.1, p.2.2.1,
                  p.2.2.2.2.2.1, p.2.2.2.2.2.2] t then 1 else 0)
              (fun _ _ => Nat.zero_le _) hp_mem
    _ = ∑ p ∈ Box7, #(S.filter (inDyadicBox ![p.2.2.2.1, p.2.2.2.2.1, p.1, p.2.1,
          p.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2])) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.card_filter]
    _ = _ := by
        dsimp [Box7, I]
        simp only [Finset.sum_product]

/-- Upper bound `E_max + 1 ≤ C_E * (log X + 2)` on the dyadic coordinate ceiling. -/
private lemma dyadic_emax_add_one_le (d : ℤ) {X : ℝ} (hX1 : 1 ≤ X) :
    let C1 := 8 * (|(d : ℝ)| + 2) ^ 4
    let E := Nat.log 2 (Nat.floor (C1 * X ^ 2)) + 1
    ((E + 1 : ℕ) : ℝ) ≤ (log2R C1 + 2 / Real.log 2 + 2) * (Real.log X + 2) := by
  intro C1 E
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hC1_ge1 : 1 ≤ C1 := by
    dsimp [C1]
    have : 1 ≤ (|(d : ℝ)| + 2) ^ 4 := one_le_pow₀ (by linarith [abs_nonneg (d : ℝ)])
    linarith
  have hfl_pos : 1 ≤ Nat.floor (C1 * X ^ 2) :=
    Nat.le_floor (by exact_mod_cast one_le_mul_of_one_le_of_one_le hC1_ge1 (by nlinarith))
  have hpow_le : ((2 ^ Nat.log 2 (Nat.floor (C1 * X ^ 2)) : ℕ) : ℝ) ≤ C1 * X ^ 2 := by
    calc ((2 ^ Nat.log 2 (Nat.floor (C1 * X ^ 2)) : ℕ) : ℝ)
        ≤ (Nat.floor (C1 * X ^ 2) : ℝ) :=
          Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))
      _ ≤ C1 * X ^ 2 := Nat.floor_le (by positivity)
  have hlog := log2R_le_log2R (by positivity) hpow_le
  have hlogX2 : log2R (X ^ 2) = 2 * log2R X := by rw [sq, log2R_mul hX_pos hX_pos]; ring
  rw [log2R_two_pow, log2R_mul (lt_of_lt_of_le zero_lt_one hC1_ge1) (sq_pos_of_pos hX_pos),
    hlogX2] at hlog
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hlogC1_nn : 0 ≤ log2R C1 := log2R_nonneg hC1_ge1
  have h2log2_nn : 0 ≤ 2 / Real.log 2 := div_nonneg zero_le_two log_two_pos.le
  have hE_cast : ((E + 1 : ℕ) : ℝ) = (Nat.log 2 (Nat.floor (C1 * X ^ 2)) : ℝ) + 2 := by
    dsimp [E]; push_cast; ring
  have hlog2R_X : 2 * log2R X = (2 / Real.log 2) * Real.log X := by unfold log2R; ring
  rw [hE_cast]
  calc (Nat.log 2 (Nat.floor (C1 * X ^ 2)) : ℝ) + 2
      ≤ log2R C1 + (2 / Real.log 2) * Real.log X + 2 := by linarith only [hlog, hlog2R_X]
    _ ≤ (log2R C1 + 2 / Real.log 2 + 2) * (Real.log X + 2) := by
        nlinarith only [hlogX_nn, hlogC1_nn, h2log2_nn]

/-- **Theorem 1 (`g₀^(-1/6)` descent divisibility decay for fixed `d`)**:
For every fixed non-square integer `d`, there exists `C_div > 0` such that for all `k ∈ Fin 3`,
`X ≥ 1`, and `g₀ ≥ 1`, the number of integral descent tuples with `chamberHeight k t ≤ X` and
`g₀ ∣ |t.m₀|` is at most `C_div · ν_d(g₀) · X · (log X + 2)^7 / g₀^(1/6)`. -/
theorem card_torsor_div_le {d : ℤ} (hd_sq : ¬ IsSquare d) :
    ∃ C_div : ℝ, 0 < C_div ∧
      ∀ (k : Fin 3) (X : ℝ) (g0 : ℕ) (S : Finset RawTorsor),
        1 ≤ X → 1 ≤ g0 →
        (∀ t ∈ S, IsTorsorTuple d t ∧ (t.chamberHeight k : ℝ) ≤ X ∧ g0 ∣ t.m0.natAbs) →
        (#S : ℝ) ≤ C_div * (nuMod d g0 : ℝ) * X * (Real.log X + 2) ^ 7 /
          (g0 : ℝ) ^ (1 / 6 : ℝ) := by
  obtain ⟨C_box, hCbox_ge1, hbox⟩ := exists_card_dyadicBox_lp_decay hd_sq
  set C1 : ℝ := 8 * (|(d : ℝ)| + 2) ^ 4
  set C_E : ℝ := log2R C1 + 2 / Real.log 2 + 2
  have hCE_pos : 0 < C_E := by
    dsimp [C_E]
    have hC1_ge1 : 1 ≤ C1 := by
      dsimp [C1]
      have : 1 ≤ (|(d : ℝ)| + 2) ^ 4 := one_le_pow₀ (by linarith [abs_nonneg (d : ℝ)])
      linarith
    have := log2R_nonneg hC1_ge1
    have : 0 < 2 / Real.log 2 := div_pos zero_lt_two log_two_pos
    linarith
  refine ⟨C_box * C_E ^ 7, by positivity, ?_⟩
  intro k X g0 S hX1 hg0 hS
  set E : ℕ := Nat.log 2 (Nat.floor (C1 * X ^ 2)) + 1
  have hpart := card_le_sum_dyadic_7 (E := E) S (fun t ht => by
    obtain ⟨ht_tup, ht_ch, _⟩ := hS t ht
    have hdy := inDyadicBox_dyadicIndex ht_tup
    have hpl := plucker_dyadic_log_bounds hX1 rfl rfl ht_tup ht_ch hdy
    exact ⟨hdy, hpl.2.2.2.2.2.2.2.2.2.2.2⟩)
  have hper_box : ∀ e0 e1 e2 e3 e4 e5 e6 : ℕ,
      (#(S.filter (inDyadicBox ![e0, e1, e2, e3, e4, e5, e6])) : ℝ) ≤
        C_box * (nuMod d g0 : ℝ) * X / (g0 : ℝ) ^ (1 / 6 : ℝ) := fun e0 e1 e2 e3 e4 e5 e6 =>
    (hbox k X g0 ![e0, e1, e2, e3, e4, e5, e6] _ hX1 hg0 (fun t ht => by
      obtain ⟨ht_S, ht_b⟩ := Finset.mem_filter.mp ht
      obtain ⟨h1, h2, h3⟩ := hS t ht_S
      exact ⟨h1, h2, ht_b, h3⟩)).1
  have hcard_Iic : (#(Finset.Iic E) : ℝ) = ((E + 1 : ℕ) : ℝ) := by simp
  have hE_le : ((E + 1 : ℕ) : ℝ) ≤ C_E * (Real.log X + 2) := dyadic_emax_add_one_le d hX1
  set B0 : ℝ := C_box * (nuMod d g0 : ℝ) * X / (g0 : ℝ) ^ (1 / 6 : ℝ)
  have hB0_nn : 0 ≤ B0 := by
    dsimp [B0]; have : (0 : ℝ) < (g0 : ℝ) := by exact_mod_cast (by omega : 0 < g0)
    positivity
  calc (#S : ℝ)
      ≤ ∑ e2 ∈ Finset.Iic E, ∑ e3 ∈ Finset.Iic E, ∑ e4 ∈ Finset.Iic E,
          ∑ e0 ∈ Finset.Iic E, ∑ e1 ∈ Finset.Iic E, ∑ e5 ∈ Finset.Iic E, ∑ e6 ∈ Finset.Iic E,
            (#(S.filter (inDyadicBox ![e0, e1, e2, e3, e4, e5, e6])) : ℝ) := by
        exact_mod_cast hpart
    _ ≤ ∑ _e2 ∈ Finset.Iic E, ∑ _e3 ∈ Finset.Iic E, ∑ _e4 ∈ Finset.Iic E,
          ∑ _e0 ∈ Finset.Iic E, ∑ _e1 ∈ Finset.Iic E, ∑ _e5 ∈ Finset.Iic E,
            ∑ _e6 ∈ Finset.Iic E, B0 := by
        refine Finset.sum_le_sum fun e2 _ => Finset.sum_le_sum fun e3 _ =>
          Finset.sum_le_sum fun e4 _ => Finset.sum_le_sum fun e0 _ =>
            Finset.sum_le_sum fun e1 _ => Finset.sum_le_sum fun e5 _ =>
              Finset.sum_le_sum fun e6 _ => hper_box e0 e1 e2 e3 e4 e5 e6
    _ = ((E + 1 : ℕ) : ℝ) ^ 7 * B0 := by
        simp only [Finset.sum_const, nsmul_eq_mul, hcard_Iic]; ring
    _ ≤ (C_E * (Real.log X + 2)) ^ 7 * B0 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hE_le 7) hB0_nn
    _ = C_box * C_E ^ 7 * (nuMod d g0 : ℝ) * X * (Real.log X + 2) ^ 7 /
          (g0 : ℝ) ^ (1 / 6 : ℝ) := by
        dsimp [B0]; ring

/-- Elementary finite geometric series bound `∑_{k < N} q^k ≤ 1 / (1 - q)` for `0 ≤ q < 1`. -/
private lemma geom_range_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, q ^ k ≤ 1 / (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact div_nonneg zero_le_one h1q.le
  | succ n ih =>
    have hsub : ∑ k ∈ Finset.range (n + 1), q ^ k =
        1 + q * ∑ k ∈ Finset.range n, q ^ k := by
      have : Finset.range (n + 1) = insert 0 ((Finset.range n).image (· + 1)) := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro hm
          rcases Nat.eq_zero_or_pos m with rfl | hpos
          · exact Or.inl rfl
          · exact Or.inr ⟨m - 1, by omega, by omega⟩
        · rintro (rfl | ⟨k, hk, rfl⟩) <;> omega
      rw [this, Finset.sum_insert (by simp),
        Finset.sum_image (by intro a _ b _ h; dsimp only at h; omega)]
      simp only [pow_zero, pow_succ', Finset.mul_sum]
    rw [hsub]
    calc 1 + q * ∑ k ∈ Finset.range n, q ^ k
        ≤ 1 + q * (1 / (1 - q)) := by gcongr
      _ = 1 / (1 - q) := by field_simp [h1q.ne']; ring

/-- Universal 1D two-sided geometric series bound `∑_{n ≤ E} 2^(-η |n - γ|) ≤ 2 / (1 - 2^(-η))`. -/
private lemma sum_two_rpow_abs_sub_le {E : ℕ} {η : ℝ} (hη : 0 < η) (γ : ℝ) :
    ∑ n ∈ Finset.Iic E, (2 : ℝ) ^ (-η * |(n : ℝ) - γ|) ≤
      2 / (1 - (2 : ℝ) ^ (-η)) := by
  set q : ℝ := (2 : ℝ) ^ (-η)
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    dsimp [q]
    calc (2 : ℝ) ^ (-η) < (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      _ = 1 := Real.rpow_zero 2
  have h1q_pos : 0 < 1 - q := by linarith
  have hterm_le : ∀ (n k : ℕ), (k : ℝ) ≤ |(n : ℝ) - γ| →
      (2 : ℝ) ^ (-η * |(n : ℝ) - γ|) ≤ q ^ k := fun n k hk => by
    calc (2 : ℝ) ^ (-η * |(n : ℝ) - γ|)
        ≤ (2 : ℝ) ^ (-η * (k : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
      _ = q ^ k := by
          dsimp [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  rcases lt_or_ge γ 0 with hγ_neg | hγ_nn
  · have h1 : ∑ n ∈ Finset.Iic E, (2 : ℝ) ^ (-η * |(n : ℝ) - γ|) ≤
        ∑ n ∈ Finset.range (E + 1), q ^ n := by
      have hIic : Finset.Iic E = Finset.range (E + 1) := by ext n; simp [Nat.lt_succ_iff]
      rw [hIic]
      refine Finset.sum_le_sum fun n _ => hterm_le n n ?_
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [abs_of_pos (by linarith)]; linarith
    calc ∑ n ∈ Finset.Iic E, (2 : ℝ) ^ (-η * |(n : ℝ) - γ|)
        ≤ 1 / (1 - q) := le_trans h1 (geom_range_le hq0 hq1 (E + 1))
      _ ≤ 2 / (1 - q) := by
          rw [div_le_div_iff_of_pos_right h1q_pos]; norm_num
  · set n0 : ℕ := Nat.floor γ
    have hn0_le : (n0 : ℝ) ≤ γ := Nat.floor_le hγ_nn
    have hγ_lt : γ < (n0 : ℝ) + 1 := Nat.lt_floor_add_one γ
    set S_lo := (Finset.Iic E).filter (· ≤ n0)
    set S_hi := (Finset.Iic E).filter (fun n => ¬ n ≤ n0)
    have hsplit : ∑ n ∈ Finset.Iic E, (2 : ℝ) ^ (-η * |(n : ℝ) - γ|) =
        (∑ n ∈ S_lo, (2 : ℝ) ^ (-η * |(n : ℝ) - γ|)) +
          (∑ n ∈ S_hi, (2 : ℝ) ^ (-η * |(n : ℝ) - γ|)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hlo : ∑ n ∈ S_lo, (2 : ℝ) ^ (-η * |(n : ℝ) - γ|) ≤ 1 / (1 - q) := by
      calc ∑ n ∈ S_lo, (2 : ℝ) ^ (-η * |(n : ℝ) - γ|)
          ≤ ∑ n ∈ S_lo, q ^ (n0 - n) := by
            refine Finset.sum_le_sum fun n hn => hterm_le n (n0 - n) ?_
            have hn_le : n ≤ n0 := (Finset.mem_filter.mp hn).2
            have hn_r : (n : ℝ) ≤ (n0 : ℝ) := Nat.cast_le.mpr hn_le
            rw [Nat.cast_sub hn_le, abs_of_nonpos (by linarith)]; linarith
        _ = ∑ k ∈ S_lo.image (fun n => n0 - n), q ^ k := by
            symm; refine Finset.sum_image fun a ha b hb hab => ?_
            have ha_le : a ≤ n0 := (Finset.mem_filter.mp ha).2
            have hb_le : b ≤ n0 := (Finset.mem_filter.mp hb).2
            omega
        _ ≤ ∑ k ∈ Finset.range (n0 + 1), q ^ k := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => by positivity)
            obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hk
            rw [Finset.mem_range]; omega
        _ ≤ 1 / (1 - q) := geom_range_le hq0 hq1 (n0 + 1)
    have hhi : ∑ n ∈ S_hi, (2 : ℝ) ^ (-η * |(n : ℝ) - γ|) ≤ 1 / (1 - q) := by
      calc ∑ n ∈ S_hi, (2 : ℝ) ^ (-η * |(n : ℝ) - γ|)
          ≤ ∑ n ∈ S_hi, q ^ (n - (n0 + 1)) := by
            refine Finset.sum_le_sum fun n hn => hterm_le n (n - (n0 + 1)) ?_
            have hn_gt : n0 + 1 ≤ n := by have := (Finset.mem_filter.mp hn).2; omega
            have hn_r : (n0 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_gt
            rw [Nat.cast_sub hn_gt, Nat.cast_add, Nat.cast_one, abs_of_pos (by linarith)]
            linarith
        _ = ∑ k ∈ S_hi.image (fun n => n - (n0 + 1)), q ^ k := by
            symm; refine Finset.sum_image fun a ha b hb hab => ?_
            have ha_gt : n0 + 1 ≤ a := by have := (Finset.mem_filter.mp ha).2; omega
            have hb_gt : n0 + 1 ≤ b := by have := (Finset.mem_filter.mp hb).2; omega
            omega
        _ ≤ ∑ k ∈ Finset.range (E + 1), q ^ k := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => by positivity)
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
            have hn_E : n ≤ E := Finset.mem_Iic.mp (Finset.mem_filter.mp hn).1
            rw [Finset.mem_range]; omega
        _ ≤ 1 / (1 - q) := geom_range_le hq0 hq1 (E + 1)
    rw [hsplit]
    calc (∑ n ∈ S_lo, (2 : ℝ) ^ (-η * |(n : ℝ) - γ|)) +
          (∑ n ∈ S_hi, (2 : ℝ) ^ (-η * |(n : ℝ) - γ|))
        ≤ 1 / (1 - q) + 1 / (1 - q) := add_le_add hlo hhi
      _ = 2 / (1 - q) := by ring

/-- 1D shaved-facet summation bound over `{n ≤ E | n ≤ α + L}` (`L ≥ 0`), combining the `[α, α + L]`
plateau of length `≤ L + 1` with the `n < α` geometric tail. -/
private lemma sum_1d_shaved_tail {E : ℕ} (α L : ℝ) (hL : 0 ≤ L) :
    ∑ n ∈ (Finset.Iic E).filter (fun n : ℕ => (n : ℝ) ≤ α + L),
      (2 : ℝ) ^ (-(1 / 288 : ℝ) * max (α - (n : ℝ)) 0) ≤
      (L + 1) + 2 / (1 - (2 : ℝ) ^ (-(1 / 288 : ℝ))) := by
  set S_all := (Finset.Iic E).filter (fun n : ℕ => (n : ℝ) ≤ α + L)
  set S_mid := S_all.filter (fun n : ℕ => α ≤ (n : ℝ))
  set S_tail := S_all.filter (fun n : ℕ => ¬ α ≤ (n : ℝ))
  have hmid : ∑ n ∈ S_mid, (2 : ℝ) ^ (-(1 / 288 : ℝ) * max (α - (n : ℝ)) 0) ≤ L + 1 := by
    have h1 : ∑ n ∈ S_mid, (2 : ℝ) ^ (-(1 / 288 : ℝ) * max (α - (n : ℝ)) 0) ≤ (#S_mid : ℝ) := by
      calc ∑ n ∈ S_mid, (2 : ℝ) ^ (-(1 / 288 : ℝ) * max (α - (n : ℝ)) 0)
          ≤ ∑ _n ∈ S_mid, (1 : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hα_le : α ≤ (n : ℝ) := (Finset.mem_filter.mp hn).2
            rw [max_eq_right (by linarith), mul_zero, Real.rpow_zero]
        _ = (#S_mid : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    by_cases hne : S_mid.Nonempty
    · set m0 := S_mid.min' hne
      have hm0_mem : m0 ∈ S_mid := Finset.min'_mem S_mid hne
      have hm0_α : α ≤ (m0 : ℝ) := (Finset.mem_filter.mp hm0_mem).2
      have hsub : S_mid ⊆ Finset.Icc m0 (m0 + Nat.floor L) := fun n hn => by
        rw [Finset.mem_Icc]
        have hmin : m0 ≤ n := Finset.min'_le S_mid n hn
        have hn_hi : (n : ℝ) ≤ α + L := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
        have hdiff_r : ((n - m0 : ℕ) : ℝ) ≤ L := by
          rw [Nat.cast_sub hmin]; linarith
        exact ⟨hmin, by have := Nat.le_floor hdiff_r; omega⟩
      have hcard : (#S_mid : ℝ) ≤ L + 1 := by
        calc (#S_mid : ℝ) ≤ (#(Finset.Icc m0 (m0 + Nat.floor L)) : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
          _ = (Nat.floor L : ℝ) + 1 := by
              rw [Nat.card_Icc]
              have : m0 + Nat.floor L + 1 - m0 = Nat.floor L + 1 := by omega
              rw [this]; push_cast; ring
          _ ≤ L + 1 := by linarith [Nat.floor_le hL]
      exact le_trans h1 hcard
    · have hcard0 : (#S_mid : ℝ) = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      exact le_trans h1 (by linarith [hcard0, hL])
  have htail : ∑ n ∈ S_tail, (2 : ℝ) ^ (-(1 / 288 : ℝ) * max (α - (n : ℝ)) 0) ≤
      2 / (1 - (2 : ℝ) ^ (-(1 / 288 : ℝ))) := by
    calc ∑ n ∈ S_tail, (2 : ℝ) ^ (-(1 / 288 : ℝ) * max (α - (n : ℝ)) 0)
        = ∑ n ∈ S_tail, (2 : ℝ) ^ (-(1 / 288 : ℝ) * |(n : ℝ) - α|) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn_lt : (n : ℝ) < α := not_le.mp (Finset.mem_filter.mp hn).2
          rw [max_eq_left (by linarith), abs_of_neg (by linarith)]; ring_nf
      _ ≤ ∑ n ∈ Finset.Iic E, (2 : ℝ) ^ (-(1 / 288 : ℝ) * |(n : ℝ) - α|) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => by positivity)
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
      _ ≤ 2 / (1 - (2 : ℝ) ^ (-(1 / 288 : ℝ))) :=
          sum_two_rpow_abs_sub_le (by norm_num : (0 : ℝ) < 1 / 288) α
  rw [← Finset.sum_filter_add_sum_filter_not S_all (fun n : ℕ => α ≤ (n : ℝ))]
  exact add_le_add hmid htail

/-- Factored 4D inner sum bound over `(e₀, e₁, e₅, e₆) ∈ [0, E]^4`. -/
private lemma sum_inner_4d_le (E : ℕ) (β1 β2 β3 β4 : ℝ) :
    ∑ e0 ∈ Finset.Iic E, ∑ e1 ∈ Finset.Iic E, ∑ e5 ∈ Finset.Iic E, ∑ e6 ∈ Finset.Iic E,
      (2 : ℝ) ^ (-(1 / 288 : ℝ) *
        (|3 * (e0 : ℝ) + β1| + |3 * (e1 : ℝ) + β2| +
          |3 * (e5 : ℝ) + β3| + |3 * (e6 : ℝ) + β4|)) ≤
      (2 / (1 - (2 : ℝ) ^ (-(1 / 96 : ℝ)))) ^ 4 := by
  set C1d : ℝ := 2 / (1 - (2 : ℝ) ^ (-(1 / 96 : ℝ)))
  have h1d : ∀ β : ℝ, ∑ n ∈ Finset.Iic E, (2 : ℝ) ^ (-(1 / 288 : ℝ) * |3 * (n : ℝ) + β|) ≤ C1d :=
    fun β => by
      have heq : ∀ n : ℕ, -(1 / 288 : ℝ) * |3 * (n : ℝ) + β| =
          -(1 / 96 : ℝ) * |(n : ℝ) - (-β / 3)| := fun n => by
        have : 3 * (n : ℝ) + β = (3 : ℝ) * ((n : ℝ) - (-β / 3)) := by ring
        rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; ring
      simp_rw [heq]
      exact sum_two_rpow_abs_sub_le (by norm_num : (0 : ℝ) < 1 / 96) (-β / 3)
  have hC1d_nn : 0 ≤ C1d :=
    le_trans (Finset.sum_nonneg fun _ _ => by positivity) (h1d 0)
  have hfactor : ∀ e0 e1 e5 e6 : ℕ,
      (2 : ℝ) ^ (-(1 / 288 : ℝ) *
        (|3 * (e0 : ℝ) + β1| + |3 * (e1 : ℝ) + β2| +
          |3 * (e5 : ℝ) + β3| + |3 * (e6 : ℝ) + β4|)) =
      (2 : ℝ) ^ (-(1 / 288 : ℝ) * |3 * (e0 : ℝ) + β1|) *
        ((2 : ℝ) ^ (-(1 / 288 : ℝ) * |3 * (e1 : ℝ) + β2|) *
          ((2 : ℝ) ^ (-(1 / 288 : ℝ) * |3 * (e5 : ℝ) + β3|) *
            (2 : ℝ) ^ (-(1 / 288 : ℝ) * |3 * (e6 : ℝ) + β4|))) := fun e0 e1 e5 e6 => by
    rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
    congr 1; ring
  simp_rw [hfactor]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  calc (∑ e0 ∈ Finset.Iic E, (2 : ℝ) ^ (-(1 / 288 : ℝ) * |3 * (e0 : ℝ) + β1|)) *
        ((∑ e1 ∈ Finset.Iic E, (2 : ℝ) ^ (-(1 / 288 : ℝ) * |3 * (e1 : ℝ) + β2|)) *
          ((∑ e5 ∈ Finset.Iic E, (2 : ℝ) ^ (-(1 / 288 : ℝ) * |3 * (e5 : ℝ) + β3|)) *
            (∑ e6 ∈ Finset.Iic E, (2 : ℝ) ^ (-(1 / 288 : ℝ) * |3 * (e6 : ℝ) + β4|))))
      ≤ C1d * (C1d * (C1d * C1d)) := by
        refine mul_le_mul (h1d β1) (mul_le_mul (h1d β2)
          (mul_le_mul (h1d β3) (h1d β4) (Finset.sum_nonneg fun _ _ => by positivity) hC1d_nn)
          (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = C1d ^ 4 := by ring

/-- Explicit lower bounds `2 < e < log B` and `1 < log (log B)` for all `B ≥ 16`. -/
lemma log_bounds_of_ge_sixteen {B : ℝ} (hB16 : 16 ≤ B) :
    Real.exp 1 < Real.log B ∧ 2 < Real.log B ∧ 1 < Real.log (Real.log B) := by
  have hexp_lt : Real.exp 1 < Real.log 16 := by
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9, h16]
  have hlog_ge : Real.log 16 ≤ Real.log B := Real.log_le_log (by norm_num) hB16
  have hexp_B : Real.exp 1 < Real.log B := lt_of_lt_of_le hexp_lt hlog_ge
  have h2_B : 2 < Real.log B := by linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9, hexp_B,
    (show (2 : ℝ) < 4 * 0.6931471803 by norm_num),
    (show Real.log (16 : ℝ) = 4 * Real.log 2 by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num)]
  have hll_B : 1 < Real.log (Real.log B) := by
    have := Real.log_lt_log (Real.exp_pos 1) hexp_B
    rwa [Real.log_exp] at this
  exact ⟨hexp_B, h2_B, hll_B⟩

set_option maxHeartbeats 600000 in
/-- **Theorem 2 (Cusp, chamber-sliver, and polytope-boundary truncation)**:
For every non-square integer `d`, there exists `C_trunc > 0` such that for all `k ∈ Fin 3`
and `B ≥ 16`,
`#(chamberPoints d B k \ goodChamberPoints d B k) ≤ C_trunc · B · (log B)² · log (log B)`. -/
theorem card_chamberPoints_sub_goodChamberPoints_le {d : ℤ} (hd_sq : ¬ IsSquare d) :
    ∃ C_trunc : ℝ, 0 < C_trunc ∧
      ∀ (k : Fin 3) (B : ℝ), 16 ≤ B →
        (#(chamberPoints d B k \ goodChamberPoints d B k) : ℝ) ≤
          C_trunc * B * (Real.log B) ^ 2 * Real.log (Real.log B) := by
  obtain ⟨C_box, hCbox_ge1, hbox⟩ := exists_card_dyadicBox_lp_decay hd_sq
  set C1 : ℝ := 8 * (|(d : ℝ)| + 2) ^ 4
  set C_E : ℝ := log2R C1 + 2 / Real.log 2 + 2
  have hCE_pos : 0 < C_E := by
    dsimp [C_E]
    have hC1_ge1 : 1 ≤ C1 := by
      dsimp [C1]
      have : 1 ≤ (|(d : ℝ)| + 2) ^ 4 := one_le_pow₀ (by linarith [abs_nonneg (d : ℝ)])
      linarith
    have := log2R_nonneg hC1_ge1
    have : 0 < 2 / Real.log 2 := div_pos zero_lt_two log_two_pos
    linarith
  set C_in4 : ℝ := (2 / (1 - (2 : ℝ) ^ (-(1 / 96 : ℝ)))) ^ 4
  have hCin4_pos : 0 < C_in4 := by
    dsimp [C_in4]
    have : (2 : ℝ) ^ (-(1 / 96 : ℝ)) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
    rw [Real.rpow_zero] at this
    positivity
  set C_tail0 : ℝ := 2 / (1 - (2 : ℝ) ^ (-(1 / 288 : ℝ)))
  have hCtail0_pos : 0 < C_tail0 := by
    dsimp [C_tail0]
    have : (2 : ℝ) ^ (-(1 / 288 : ℝ)) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
    rw [Real.rpow_zero] at this
    positivity
  set C_L : ℝ := 60000 / Real.log 2 + 5 + C_tail0
  have hCL_pos : 0 < C_L := by
    dsimp [C_L]; have := div_pos (by norm_num : (0 : ℝ) < 60000) log_two_pos; positivity
  set C_bad : ℝ := 2 * C_box * (2 * C_E) ^ 7
  set C_shave : ℝ := 2 * C_box * C_in4 * (2 * C_E) ^ 2 * C_L
  refine ⟨C_bad + 3 * C_shave, by dsimp [C_bad, C_shave]; positivity, ?_⟩
  intro k B hB16
  obtain ⟨_, h2_lt_logB, h1_lt_llB⟩ := log_bounds_of_ge_sixteen hB16
  have hB1 : 1 ≤ B := by linarith
  have hB_pos : 0 < B := by linarith
  have hlogB_pos : 0 < Real.log B := by linarith
  have hllB_pos : 0 < Real.log (Real.log B) := by linarith
  set b : ℝ := log2R B
  set E : ℕ := Nat.log 2 (Nat.floor (C1 * B ^ 2)) + 1
  have hE_le : ((E + 1 : ℕ) : ℝ) ≤ 2 * C_E * Real.log B := by
    calc ((E + 1 : ℕ) : ℝ) ≤ C_E * (Real.log B + 2) := dyadic_emax_add_one_le d hB1
      _ ≤ C_E * (2 * Real.log B) := by gcongr; linarith
      _ = 2 * C_E * Real.log B := by ring
  have hcard_Iic : (#(Finset.Iic E) : ℝ) = ((E + 1 : ℕ) : ℝ) := by simp
  have hch_spec : ∀ t ∈ chamberPoints d B k,
      IsTorsorTuple d t ∧ InChamberOrder k t ∧ (t.chamberHeight k : ℝ) ≤ B ∧
      inDyadicBox (dyadicIndex t) t ∧ ∀ i : Fin 7, dyadicIndex t i ≤ E := fun t ht => by
    obtain ⟨ht_tup, ht_ord, ht_ch⟩ := mem_chamberPoints.mp ht
    have hdy := inDyadicBox_dyadicIndex ht_tup
    have hpl := plucker_dyadic_log_bounds hB1 rfl rfl ht_tup ht_ch hdy
    exact ⟨ht_tup, ht_ord, ht_ch, hdy, hpl.2.2.2.2.2.2.2.2.2.2.2⟩
  -- Decompose `chamberPoints \ goodChamberPoints` into `S_bad` and the three facet complements
  set S_bad := (chamberPoints d B k).filter fun t =>
    toCone3D B t.w1 t.w2 t.m0 t.u0 t.s1 t.s2 ∉
      Cone3DGood k d (decide (0 < t.m0)) (cuspW B) (sliverT2 B)
  set S_p1 := (chamberPoints d B k).filter fun t =>
    ¬ (shaveT3 B * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2 ≤ B * |(t.m0 : ℝ)|)
  set S_p2 := (chamberPoints d B k).filter fun t =>
    ¬ (shaveT3 B * (t.w1 : ℝ) ^ 2 * (t.m0 : ℝ) ^ 2 ≤ B * (t.w2 : ℝ))
  set S_p3 := (chamberPoints d B k).filter fun t =>
    ¬ (shaveT3 B * (t.w2 : ℝ) ^ 2 * (t.m0 : ℝ) ^ 2 ≤ B * (t.w1 : ℝ))
  have hcover : chamberPoints d B k \ goodChamberPoints d B k ⊆
      S_bad ∪ (S_p1 ∪ (S_p2 ∪ S_p3)) := fun t ht => by
    rw [Finset.mem_sdiff, goodChamberPoints, Finset.mem_filter] at ht
    obtain ⟨ht_ch, hnot_good⟩ := ht
    have ht_tup := (hch_spec t ht_ch).1
    have hout : IsOuterTriple t.w1 t.w2 t.m0 := ht_tup.outer_and_inner.1
    simp only [Finset.mem_union, S_bad, S_p1, S_p2, S_p3, Finset.mem_filter]
    by_cases hcone : toCone3D B t.w1 t.w2 t.m0 t.u0 t.s1 t.s2 ∈
        Cone3DGood k d (decide (0 < t.m0)) (cuspW B) (sliverT2 B)
    · right
      have hnot_poly : ¬ IsOuterPolytope B (shaveT3 B) t.w1 t.w2 t.m0 :=
        fun hp => hnot_good ⟨ht_ch, hp, hcone⟩
      unfold IsOuterPolytope at hnot_poly
      by_cases hf1 : shaveT3 B * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2 ≤ B * |(t.m0 : ℝ)|
      · right
        by_cases hf2 : shaveT3 B * (t.w1 : ℝ) ^ 2 * (t.m0 : ℝ) ^ 2 ≤ B * (t.w2 : ℝ)
        · right; exact ⟨ht_ch, fun hf3 => hnot_poly ⟨hout, hf1, hf2, hf3⟩⟩
        · left; exact ⟨ht_ch, hf2⟩
      · left; exact ⟨ht_ch, hf1⟩
    · left; exact ⟨ht_ch, hcone⟩
  -- Helper: cast bounds on a torsor tuple inside `inDyadicBox ![e0, e1, e2, e3, e4, e5, e6]`
  have hbox_real : ∀ {t : RawTorsor} {e0 e1 e2 e3 e4 e5 e6 : ℕ},
      IsTorsorTuple d t → inDyadicBox ![e0, e1, e2, e3, e4, e5, e6] t →
      ((2 ^ e0 : ℕ) : ℝ) ≤ (t.u0 : ℝ) ∧ (t.u0 : ℝ) ≤ 2 * ((2 ^ e0 : ℕ) : ℝ) ∧
      ((2 ^ e1 : ℕ) : ℝ) ≤ (t.w0 : ℝ) ∧ (t.w0 : ℝ) ≤ 2 * ((2 ^ e1 : ℕ) : ℝ) ∧
      ((2 ^ e2 : ℕ) : ℝ) ≤ (t.w1 : ℝ) ∧ (t.w1 : ℝ) ≤ 2 * ((2 ^ e2 : ℕ) : ℝ) ∧
      ((2 ^ e3 : ℕ) : ℝ) ≤ (t.w2 : ℝ) ∧ (t.w2 : ℝ) ≤ 2 * ((2 ^ e3 : ℕ) : ℝ) ∧
      ((2 ^ e4 : ℕ) : ℝ) ≤ |(t.m0 : ℝ)| ∧ |(t.m0 : ℝ)| ≤ 2 * ((2 ^ e4 : ℕ) : ℝ) ∧
      ((2 ^ e5 : ℕ) : ℝ) ≤ |(t.m1 : ℝ)| ∧
      ((2 ^ e6 : ℕ) : ℝ) ≤ |(t.m2 : ℝ)| := fun {t e0 e1 e2 e3 e4 e5 e6} ht hb => by
    rcases ht with ⟨hu0, hw0, hw1, hw2, _⟩
    rcases hb with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, _, b12, _⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b12
    have hpos_r : ∀ {z : ℤ} {n : ℕ}, 0 < z → 2 ^ n ≤ z.natAbs → z.natAbs < 2 ^ (n + 1) →
        ((2 ^ n : ℕ) : ℝ) ≤ (z : ℝ) ∧ (z : ℝ) ≤ 2 * ((2 ^ n : ℕ) : ℝ) :=
      fun {z n} hz hlo hhi => by
        have hzeq : (z : ℝ) = (z.natAbs : ℝ) := by
          rw [← Int.cast_natCast, Int.natAbs_of_nonneg hz.le]
        rw [hzeq]
        have h1 : ((2 ^ n : ℕ) : ℝ) ≤ (z.natAbs : ℝ) := Nat.cast_le.mpr hlo
        have h2 : (z.natAbs : ℝ) ≤ ((2 ^ (n + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hhi.le
        rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat] at h2
        exact ⟨h1, by linarith⟩
    have habs_r : ∀ {z : ℤ} {n : ℕ}, 2 ^ n ≤ z.natAbs →
        ((2 ^ n : ℕ) : ℝ) ≤ |(z : ℝ)| := fun {z n} hlo => by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]; exact Nat.cast_le.mpr hlo
    have habs_hi : ∀ {z : ℤ} {n : ℕ}, z.natAbs < 2 ^ (n + 1) →
        |(z : ℝ)| ≤ 2 * ((2 ^ n : ℕ) : ℝ) := fun {z n} hhi => by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      have h2 : (z.natAbs : ℝ) ≤ ((2 ^ (n + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hhi.le
      rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat] at h2; linarith
    exact ⟨(hpos_r hu0 b0 b1).1, (hpos_r hu0 b0 b1).2,
      (hpos_r hw0 b2 b3).1, (hpos_r hw0 b2 b3).2,
      (hpos_r hw1 b4 b5).1, (hpos_r hw1 b4 b5).2,
      (hpos_r hw2 b6 b7).1, (hpos_r hw2 b6 b7).2,
      habs_r b8, habs_hi b9, habs_r b10, habs_r b12⟩
  -- 1. Bound `#S_bad ≤ C_bad * B`
  have hS_bad_le : (#S_bad : ℝ) ≤ C_bad * B := by
    set W : ℝ := (Real.log B) ^ (400 : ℕ)
    have hW_pos : 0 < W := by dsimp [W]; positivity
    have hlogW : log2R W = 400 * log2R (Real.log B) := by
      dsimp [W]; unfold log2R; rw [Real.log_pow]; push_cast; ring
    have hlog2_logB_pos : 0 < log2R (Real.log B) :=
      div_pos (Real.log_pos (by linarith)) log_two_pos
    have hper_bad : ∀ e0 e1 e2 e3 e4 e5 e6 : ℕ,
        (#(S_bad.filter (inDyadicBox ![e0, e1, e2, e3, e4, e5, e6])) : ℝ) ≤
          2 * C_box * B / (Real.log B) ^ 7 := fun e0 e1 e2 e3 e4 e5 e6 => by
      set Sb := S_bad.filter (inDyadicBox ![e0, e1, e2, e3, e4, e5, e6])
      by_cases hne : Sb.Nonempty
      · obtain ⟨t, ht_Sb⟩ := hne
        obtain ⟨ht_bad, ht_box⟩ := Finset.mem_filter.mp ht_Sb
        obtain ⟨ht_ch, hnot_good⟩ := Finset.mem_filter.mp ht_bad
        obtain ⟨ht_tup, _, ht_hle, _⟩ := hch_spec t ht_ch
        obtain ⟨bu0, bu0', bw0, bw0', bw1, bw1', bw2, bw2', bm0, bm0', bm1, bm2⟩ :=
          hbox_real ht_tup ht_box
        rcases ht_tup with ⟨hu0, hw0, hw1, hw2, hm0, _, _, _, hsq1, hsq2, hlin0, _⟩
        have hcross0 := IsTorsorTuple.cross_eq0 (hch_spec t ht_ch).1
        set z := toCone3D B t.w1 t.w2 t.m0 t.u0 t.s1 t.s2
        set A := scaleA B t.w1 t.w2 t.m0
        have hA_pos : 0 < A := scaleA_pos hB_pos hw1 hw2 hm0
        have hw0_r : (0 : ℝ) < (t.w0 : ℝ) := Int.cast_pos.mpr hw0
        have hw1_r : (0 : ℝ) < (t.w1 : ℝ) := Int.cast_pos.mpr hw1
        have hw2_r : (0 : ℝ) < (t.w2 : ℝ) := Int.cast_pos.mpr hw2
        have hu0_r : (0 : ℝ) < (t.u0 : ℝ) := Int.cast_pos.mpr hu0
        have hm0_r : (0 : ℝ) < |(t.m0 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm0)
        have hA3 : A ^ 3 * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2 = B * |(t.m0 : ℝ)| := by
          rw [scaleA_cube hB_pos.le hw1 hw2]; field_simp [hw1_r.ne', hw2_r.ne']
        have hlin0_r : (t.w1 : ℝ) * t.s2 + (t.w2 : ℝ) * t.s1 = (t.m0 : ℝ) * t.w0 := by
          exact_mod_cast hlin0
        have hdiff : z.2.1 - z.2.2 = ((t.m0 : ℝ) * t.w0) / (A * (t.w1 : ℝ) * (t.w2 : ℝ)) := by
          change (t.s1 : ℝ) / (A * (t.w1 : ℝ)) - -(t.s2 : ℝ) / (A * (t.w2 : ℝ)) = _
          rw [← hlin0_r]; field_simp [hA_pos.ne', hw1_r.ne', hw2_r.ne']; ring
        have hz_in_cone : z ∈ Cone3D k d (decide (0 < t.m0)) := by
          refine ⟨div_pos hu0_r hA_pos, ?_, ?_⟩
          · by_cases hm_pos : 0 < t.m0
            · rw [decide_eq_true hm_pos, if_pos rfl]
              have : 0 < z.2.1 - z.2.2 := by
                rw [hdiff]; exact div_pos (mul_pos (Int.cast_pos.mpr hm_pos) hw0_r) (by positivity)
              linarith
            · rw [decide_eq_false hm_pos, if_neg Bool.false_ne_true]
              have hm_neg : (t.m0 : ℝ) < 0 := Int.cast_lt_zero.mpr (by omega)
              have : z.2.1 - z.2.2 < 0 := by
                rw [hdiff]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hm_neg hw0_r) (by positivity)
              linarith
          · rw [coneHeight3D_toCone3D_eq k hB_pos hu0 hw0 hw1 hw2 hm0 hlin0 hcross0]
            exact (div_le_one hB_pos).mpr ht_hle
        have hbad_mem : z ∈ Cone3DBad k d (decide (0 < t.m0)) W W := by
          have : ¬ (z ∈ Cone3D k d (decide (0 < t.m0)) ∧
              z ∉ Cone3DBad k d (decide (0 < t.m0)) W W) := hnot_good
          by_contra hnb; exact this ⟨hz_in_cone, hnb⟩
        set D1 := 3 * (e0 : ℝ) + 2 * (e2 : ℝ) + 2 * (e3 : ℝ) - (e4 : ℝ) - b
        set D2 := 3 * (e1 : ℝ) + 2 * (e4 : ℝ) - (e2 : ℝ) - (e3 : ℝ) - b
        set D3 := 3 * (e5 : ℝ) + 4 * (e2 : ℝ) - 2 * (e3 : ℝ) + (e4 : ℝ) - 2 * b
        set D4 := 3 * (e6 : ℝ) + 4 * (e3 : ℝ) - 2 * (e2 : ℝ) + (e4 : ℝ) - 2 * b
        have hD_sum : 1200 * log2R (Real.log B) - 7 ≤ |D1| + |D2| + |D3| + |D4| := by
          have hz0_cube : z.1 ^ 3 =
              (t.u0 : ℝ) ^ 3 * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2 / (B * |(t.m0 : ℝ)|) := by
            change ((t.u0 : ℝ) / A) ^ 3 = _
            apply eq_div_of_mul_eq (mul_pos hB_pos hm0_r).ne'
            rw [← hA3]; field_simp [hA_pos.ne']
          have hdiff_abs : |z.2.1 - z.2.2| =
              |(t.m0 : ℝ)| * (t.w0 : ℝ) / (A * (t.w1 : ℝ) * (t.w2 : ℝ)) := by
            rw [hdiff, abs_div, abs_mul, abs_of_pos hw0_r,
              abs_of_pos (by positivity : 0 < A * (t.w1 : ℝ) * (t.w2 : ℝ))]
          rcases hbad_mem.2 with hc1 | hc2 | hc3 | hc4 | hc5
          · have h1 : ((2 ^ (3 * e0 + 2 * e2 + 2 * e3) : ℕ) : ℝ) * W ^ 3 ≤
                2 * B * ((2 ^ e4 : ℕ) : ℝ) := by
              have hcube_le : z.1 ^ 3 ≤ (W⁻¹) ^ 3 :=
                pow_le_pow_left₀ (div_pos hu0_r hA_pos).le hc1.le 3
              rw [hz0_cube, inv_pow, div_le_iff₀ (mul_pos hB_pos hm0_r)] at hcube_le
              have hmul : (t.u0 : ℝ) ^ 3 * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2 * W ^ 3 ≤
                  B * |(t.m0 : ℝ)| := by
                calc (t.u0 : ℝ) ^ 3 * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2 * W ^ 3
                    ≤ ((W ^ 3)⁻¹ * (B * |(t.m0 : ℝ)|)) * W ^ 3 :=
                      mul_le_mul_of_nonneg_right hcube_le (by positivity)
                  _ = B * |(t.m0 : ℝ)| := by field_simp [hW_pos.ne']
              calc ((2 ^ (3 * e0 + 2 * e2 + 2 * e3) : ℕ) : ℝ) * W ^ 3
                  = ((2 ^ e0 : ℕ) : ℝ) ^ 3 * ((2 ^ e2 : ℕ) : ℝ) ^ 2 *
                      ((2 ^ e3 : ℕ) : ℝ) ^ 2 * W ^ 3 := by
                    rw [show 3 * e0 = e0 + e0 + e0 by omega]
                    simp only [pow_add, two_mul, Nat.cast_mul]; ring
                _ ≤ (t.u0 : ℝ) ^ 3 * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2 * W ^ 3 := by gcongr
                _ ≤ B * |(t.m0 : ℝ)| := hmul
                _ ≤ B * (2 * ((2 ^ e4 : ℕ) : ℝ)) := by gcongr
                _ = 2 * B * ((2 ^ e4 : ℕ) : ℝ) := by ring
            have hl := log2R_le_log2R (by positivity) h1
            rw [log2R_mul (by positivity) (pow_pos hW_pos 3), log2R_two_pow,
              show W ^ 3 = W * (W * W) by ring, log2R_mul hW_pos (mul_pos hW_pos hW_pos),
              log2R_mul hW_pos hW_pos, log2R_mul (by positivity) (by positivity),
              log2R_mul zero_lt_two hB_pos,
              show (2 : ℝ) = ((2 ^ 1 : ℕ) : ℝ) by norm_num, log2R_two_pow 1,
              log2R_two_pow e4] at hl
            push_cast at hl
            have hD1_neg : D1 ≤ 1 - 3 * log2R W := by dsimp [D1, b]; linarith only [hl]
            have : -D1 ≤ |D1| := neg_le_abs D1
            linarith [hlogW, abs_nonneg D2, abs_nonneg D3, abs_nonneg D4]
          · have h1 : W ^ 3 * B * ((2 ^ e4 : ℕ) : ℝ) ≤
                128 * ((2 ^ (3 * e0 + 2 * e2 + 2 * e3) : ℕ) : ℝ) := by
              have hcube_le : W ^ 3 ≤ z.1 ^ 3 := pow_le_pow_left₀ hW_pos.le hc2.le 3
              rw [hz0_cube, le_div_iff₀ (mul_pos hB_pos hm0_r)] at hcube_le
              calc W ^ 3 * B * ((2 ^ e4 : ℕ) : ℝ)
                  ≤ W ^ 3 * (B * |(t.m0 : ℝ)|) := by
                    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left bm0 hB_pos.le) (by positivity)
                _ ≤ (t.u0 : ℝ) ^ 3 * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2 := hcube_le
                _ ≤ (2 * ((2 ^ e0 : ℕ) : ℝ)) ^ 3 * (2 * ((2 ^ e2 : ℕ) : ℝ)) ^ 2 *
                      (2 * ((2 ^ e3 : ℕ) : ℝ)) ^ 2 := by gcongr
                _ = 128 * ((2 ^ (3 * e0 + 2 * e2 + 2 * e3) : ℕ) : ℝ) := by
                    rw [show 3 * e0 = e0 + e0 + e0 by omega]
                    simp only [pow_add, two_mul, Nat.cast_mul]; ring
            have hl := log2R_le_log2R (by positivity) h1
            rw [log2R_mul (by positivity) (by positivity),
              log2R_mul (pow_pos hW_pos 3) hB_pos,
              show W ^ 3 = W * (W * W) by ring, log2R_mul hW_pos (mul_pos hW_pos hW_pos),
              log2R_mul hW_pos hW_pos, log2R_two_pow e4,
              show (128 : ℝ) = ((2 ^ 7 : ℕ) : ℝ) by norm_num,
              log2R_mul (by positivity) (by positivity), log2R_two_pow 7, log2R_two_pow] at hl
            push_cast at hl
            have hD1_pos : 3 * log2R W - 7 ≤ D1 := by dsimp [D1, b]; linarith only [hl]
            have : D1 ≤ |D1| := le_abs_self D1
            linarith [hlogW, abs_nonneg D2, abs_nonneg D3, abs_nonneg D4]
          · have hdiff_cube : |z.2.1 - z.2.2| ^ 3 =
                (t.w0 : ℝ) ^ 3 * |(t.m0 : ℝ)| ^ 2 / (B * (t.w1 : ℝ) * (t.w2 : ℝ)) := by
              rw [hdiff_abs]
              apply eq_div_of_mul_eq (by positivity : B * (t.w1 : ℝ) * (t.w2 : ℝ) ≠ 0)
              have h1 : (|(t.m0 : ℝ)| * (t.w0 : ℝ) / (A * (t.w1 : ℝ) * (t.w2 : ℝ))) ^ 3 *
                  (B * (t.w1 : ℝ) * (t.w2 : ℝ)) =
                  (t.w0 : ℝ) ^ 3 * |(t.m0 : ℝ)| ^ 2 * (B * |(t.m0 : ℝ)|) /
                    (A ^ 3 * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2) := by
                field_simp [hA_pos.ne', hw1_r.ne', hw2_r.ne']
              rw [h1, hA3, mul_div_cancel_right₀ _ (mul_pos hB_pos hm0_r).ne']
            have h1 : ((2 ^ (3 * e1 + 2 * e4) : ℕ) : ℝ) * W ^ 3 ≤
                4 * B * ((2 ^ (e2 + e3) : ℕ) : ℝ) := by
              have hcube_le : |z.2.1 - z.2.2| ^ 3 ≤ (W⁻¹) ^ 3 :=
                pow_le_pow_left₀ (abs_nonneg _) hc3.le 3
              rw [hdiff_cube, inv_pow, div_le_iff₀ (by positivity)] at hcube_le
              have hmul : (t.w0 : ℝ) ^ 3 * |(t.m0 : ℝ)| ^ 2 * W ^ 3 ≤
                  B * (t.w1 : ℝ) * (t.w2 : ℝ) := by
                calc (t.w0 : ℝ) ^ 3 * |(t.m0 : ℝ)| ^ 2 * W ^ 3
                    ≤ ((W ^ 3)⁻¹ * (B * (t.w1 : ℝ) * (t.w2 : ℝ))) * W ^ 3 :=
                      mul_le_mul_of_nonneg_right hcube_le (by positivity)
                  _ = B * (t.w1 : ℝ) * (t.w2 : ℝ) := by field_simp [hW_pos.ne']
              calc ((2 ^ (3 * e1 + 2 * e4) : ℕ) : ℝ) * W ^ 3
                  = ((2 ^ e1 : ℕ) : ℝ) ^ 3 * ((2 ^ e4 : ℕ) : ℝ) ^ 2 * W ^ 3 := by
                    rw [show 3 * e1 = e1 + e1 + e1 by omega]
                    simp only [pow_add, two_mul, Nat.cast_mul]; ring
                _ ≤ (t.w0 : ℝ) ^ 3 * |(t.m0 : ℝ)| ^ 2 * W ^ 3 := by gcongr
                _ ≤ B * (t.w1 : ℝ) * (t.w2 : ℝ) := hmul
                _ ≤ B * (2 * ((2 ^ e2 : ℕ) : ℝ)) * (2 * ((2 ^ e3 : ℕ) : ℝ)) := by gcongr
                _ = 4 * B * ((2 ^ (e2 + e3) : ℕ) : ℝ) := by
                    simp only [pow_add, Nat.cast_mul]; ring
            have hl := log2R_le_log2R (by positivity) h1
            rw [log2R_mul (by positivity) (pow_pos hW_pos 3), log2R_two_pow,
              show W ^ 3 = W * (W * W) by ring, log2R_mul hW_pos (mul_pos hW_pos hW_pos),
              log2R_mul hW_pos hW_pos, log2R_mul (by positivity) (by positivity),
              show (4 : ℝ) = ((2 ^ 2 : ℕ) : ℝ) by norm_num,
              log2R_mul (by positivity) hB_pos, log2R_two_pow 2, log2R_two_pow] at hl
            push_cast at hl
            have hD2_neg : D2 ≤ 2 - 3 * log2R W := by dsimp [D2, b]; linarith only [hl]
            have : -D2 ≤ |D2| := neg_le_abs D2
            linarith [hlogW, abs_nonneg D1, abs_nonneg D3, abs_nonneg D4]
          · have hsq2_r : (t.s2 : ℝ) ^ 2 - (d : ℝ) * (t.u0 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2 =
                (t.m0 : ℝ) * t.m1 := by exact_mod_cast hsq2
            have hsliv1 : |z.2.1 - z.2.2| * |z.2.2 ^ 2 - (d : ℝ) * z.1 ^ 2| =
                (t.w0 : ℝ) * (t.w1 : ℝ) * |(t.m0 : ℝ)| * |(t.m1 : ℝ)| /
                  (B * (t.w2 : ℝ)) := by
              have hq2 : z.2.2 ^ 2 - (d : ℝ) * z.1 ^ 2 =
                  ((t.m0 : ℝ) * t.m1) / (A ^ 2 * (t.w2 : ℝ) ^ 2) := by
                change (-(t.s2 : ℝ) / (A * (t.w2 : ℝ))) ^ 2 - (d : ℝ) * ((t.u0 : ℝ) / A) ^ 2 = _
                rw [← hsq2_r]; field_simp [hA_pos.ne', hw2_r.ne']
              rw [hdiff_abs, hq2, abs_div, abs_mul,
                abs_of_pos (by positivity : 0 < A ^ 2 * (t.w2 : ℝ) ^ 2)]
              apply eq_div_of_mul_eq (mul_pos hB_pos hw2_r).ne'
              have h1 : |(t.m0 : ℝ)| * (t.w0 : ℝ) / (A * (t.w1 : ℝ) * (t.w2 : ℝ)) *
                  (|(t.m0 : ℝ)| * |(t.m1 : ℝ)| / (A ^ 2 * (t.w2 : ℝ) ^ 2)) *
                  (B * (t.w2 : ℝ)) =
                  (t.w0 : ℝ) * (t.w1 : ℝ) * |(t.m0 : ℝ)| * |(t.m1 : ℝ)| *
                    (B * |(t.m0 : ℝ)|) / (A ^ 3 * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2) := by
                field_simp [hA_pos.ne', hw1_r.ne', hw2_r.ne']
              rw [h1, hA3, mul_div_cancel_right₀ _ (mul_pos hB_pos hm0_r).ne']
            have h1 : ((2 ^ (e1 + e2 + e4 + e5) : ℕ) : ℝ) * W ≤
                2 * B * ((2 ^ e3 : ℕ) : ℝ) := by
              rw [hsliv1, div_le_iff₀ (mul_pos hB_pos hw2_r)] at hc4
              have hmul : (t.w0 : ℝ) * (t.w1 : ℝ) * |(t.m0 : ℝ)| * |(t.m1 : ℝ)| * W ≤
                  B * (t.w2 : ℝ) := by
                calc (t.w0 : ℝ) * (t.w1 : ℝ) * |(t.m0 : ℝ)| * |(t.m1 : ℝ)| * W
                    ≤ (W⁻¹ * (B * (t.w2 : ℝ))) * W :=
                      mul_le_mul_of_nonneg_right hc4 hW_pos.le
                  _ = B * (t.w2 : ℝ) := by field_simp [hW_pos.ne']
              calc ((2 ^ (e1 + e2 + e4 + e5) : ℕ) : ℝ) * W
                  = ((2 ^ e1 : ℕ) : ℝ) * ((2 ^ e2 : ℕ) : ℝ) *
                      ((2 ^ e4 : ℕ) : ℝ) * ((2 ^ e5 : ℕ) : ℝ) * W := by
                    simp only [pow_add, Nat.cast_mul]
                _ ≤ (t.w0 : ℝ) * (t.w1 : ℝ) * |(t.m0 : ℝ)| * |(t.m1 : ℝ)| * W := by gcongr
                _ ≤ B * (t.w2 : ℝ) := hmul
                _ ≤ B * (2 * ((2 ^ e3 : ℕ) : ℝ)) := by gcongr
                _ = 2 * B * ((2 ^ e3 : ℕ) : ℝ) := by ring
            have hl := log2R_le_log2R (by positivity) h1
            rw [log2R_mul (by positivity) hW_pos, log2R_two_pow,
              log2R_mul (by positivity) (by positivity), log2R_mul zero_lt_two hB_pos,
              show (2 : ℝ) = ((2 ^ 1 : ℕ) : ℝ) by norm_num, log2R_two_pow 1,
              log2R_two_pow e3] at hl
            push_cast at hl
            have hD23 : D2 + D3 ≤ 3 - 3 * log2R W := by dsimp [D2, D3, b]; linarith only [hl]
            linarith [hlogW, neg_le_abs D2, neg_le_abs D3, abs_nonneg D1, abs_nonneg D4]
          · have hsq1_r : (t.s1 : ℝ) ^ 2 - (d : ℝ) * (t.u0 : ℝ) ^ 2 * (t.w1 : ℝ) ^ 2 =
                (t.m0 : ℝ) * t.m2 := by exact_mod_cast hsq1
            have hsliv2 : |z.2.1 - z.2.2| * |z.2.1 ^ 2 - (d : ℝ) * z.1 ^ 2| =
                (t.w0 : ℝ) * (t.w2 : ℝ) * |(t.m0 : ℝ)| * |(t.m2 : ℝ)| /
                  (B * (t.w1 : ℝ)) := by
              have hq1 : z.2.1 ^ 2 - (d : ℝ) * z.1 ^ 2 =
                  ((t.m0 : ℝ) * t.m2) / (A ^ 2 * (t.w1 : ℝ) ^ 2) := by
                change ((t.s1 : ℝ) / (A * (t.w1 : ℝ))) ^ 2 - (d : ℝ) * ((t.u0 : ℝ) / A) ^ 2 = _
                rw [← hsq1_r]; field_simp [hA_pos.ne', hw1_r.ne']
              rw [hdiff_abs, hq1, abs_div, abs_mul,
                abs_of_pos (by positivity : 0 < A ^ 2 * (t.w1 : ℝ) ^ 2)]
              apply eq_div_of_mul_eq (mul_pos hB_pos hw1_r).ne'
              have h1 : |(t.m0 : ℝ)| * (t.w0 : ℝ) / (A * (t.w1 : ℝ) * (t.w2 : ℝ)) *
                  (|(t.m0 : ℝ)| * |(t.m2 : ℝ)| / (A ^ 2 * (t.w1 : ℝ) ^ 2)) *
                  (B * (t.w1 : ℝ)) =
                  (t.w0 : ℝ) * (t.w2 : ℝ) * |(t.m0 : ℝ)| * |(t.m2 : ℝ)| *
                    (B * |(t.m0 : ℝ)|) / (A ^ 3 * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2) := by
                field_simp [hA_pos.ne', hw1_r.ne', hw2_r.ne']
              rw [h1, hA3, mul_div_cancel_right₀ _ (mul_pos hB_pos hm0_r).ne']
            have h1 : ((2 ^ (e1 + e3 + e4 + e6) : ℕ) : ℝ) * W ≤
                2 * B * ((2 ^ e2 : ℕ) : ℝ) := by
              rw [hsliv2, div_le_iff₀ (mul_pos hB_pos hw1_r)] at hc5
              have hmul : (t.w0 : ℝ) * (t.w2 : ℝ) * |(t.m0 : ℝ)| * |(t.m2 : ℝ)| * W ≤
                  B * (t.w1 : ℝ) := by
                calc (t.w0 : ℝ) * (t.w2 : ℝ) * |(t.m0 : ℝ)| * |(t.m2 : ℝ)| * W
                    ≤ (W⁻¹ * (B * (t.w1 : ℝ))) * W :=
                      mul_le_mul_of_nonneg_right hc5 hW_pos.le
                  _ = B * (t.w1 : ℝ) := by field_simp [hW_pos.ne']
              calc ((2 ^ (e1 + e3 + e4 + e6) : ℕ) : ℝ) * W
                  = ((2 ^ e1 : ℕ) : ℝ) * ((2 ^ e3 : ℕ) : ℝ) *
                      ((2 ^ e4 : ℕ) : ℝ) * ((2 ^ e6 : ℕ) : ℝ) * W := by
                    simp only [pow_add, Nat.cast_mul]
                _ ≤ (t.w0 : ℝ) * (t.w2 : ℝ) * |(t.m0 : ℝ)| * |(t.m2 : ℝ)| * W := by gcongr
                _ ≤ B * (t.w1 : ℝ) := hmul
                _ ≤ B * (2 * ((2 ^ e2 : ℕ) : ℝ)) := by gcongr
                _ = 2 * B * ((2 ^ e2 : ℕ) : ℝ) := by ring
            have hl := log2R_le_log2R (by positivity) h1
            rw [log2R_mul (by positivity) hW_pos, log2R_two_pow,
              log2R_mul (by positivity) (by positivity), log2R_mul zero_lt_two hB_pos,
              show (2 : ℝ) = ((2 ^ 1 : ℕ) : ℝ) by norm_num, log2R_two_pow 1,
              log2R_two_pow e2] at hl
            push_cast at hl
            have hD24 : D2 + D4 ≤ 3 - 3 * log2R W := by dsimp [D2, D4, b]; linarith only [hl]
            linarith [hlogW, neg_le_abs D2, neg_le_abs D4, abs_nonneg D1, abs_nonneg D3]
        have hlp_b := (hbox k B 1 ![e0, e1, e2, e3, e4, e5, e6] Sb hB1 le_rfl (fun t' ht' => by
          obtain ⟨ht'_b, ht'_box⟩ := Finset.mem_filter.mp ht'
          obtain ⟨ht'_ch, _⟩ := Finset.mem_filter.mp ht'_b
          obtain ⟨h1, _, h3, _⟩ := hch_spec t' ht'_ch
          exact ⟨h1, h3, ht'_box, one_dvd _⟩)).2 rfl
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hlp_b
        have hexp_le : -(1 / 144 : ℝ) * (|D1| + |D2| + |D3| + |D4|) ≤
            1 + (-7 : ℝ) * log2R (Real.log B) := by
          linarith only [hD_sum, hlog2_logB_pos]
        have hrpow_le : (2 : ℝ) ^ (-(1 / 144 : ℝ) * (|D1| + |D2| + |D3| + |D4|)) ≤
            2 / (Real.log B) ^ 7 := by
          calc (2 : ℝ) ^ (-(1 / 144 : ℝ) * (|D1| + |D2| + |D3| + |D4|))
              ≤ (2 : ℝ) ^ (1 + (-7 : ℝ) * log2R (Real.log B)) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
            _ = 2 * ((2 : ℝ) ^ log2R (Real.log B)) ^ (-7 : ℝ) := by
                rw [Real.rpow_add zero_lt_two, Real.rpow_one, mul_comm (-7 : ℝ),
                  Real.rpow_mul zero_le_two]
            _ = 2 / (Real.log B) ^ 7 := by
                rw [two_rpow_log2R hlogB_pos, show (-7 : ℝ) = -((7 : ℕ) : ℝ) by norm_num,
                  Real.rpow_neg hlogB_pos.le, Real.rpow_natCast, div_eq_mul_inv]
        calc (#Sb : ℝ)
            ≤ C_box * B * (2 : ℝ) ^ (-(1 / 144 : ℝ) * (|D1| + |D2| + |D3| + |D4|)) := hlp_b
          _ ≤ C_box * B * (2 / (Real.log B) ^ 7) := by gcongr
          _ = 2 * C_box * B / (Real.log B) ^ 7 := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        positivity
    have hpart := card_le_sum_dyadic_7 (E := E) S_bad (fun t ht => by
      have ht_ch := (Finset.mem_filter.mp ht).1
      exact ⟨(hch_spec t ht_ch).2.2.2.1, (hch_spec t ht_ch).2.2.2.2⟩)
    calc (#S_bad : ℝ)
        ≤ ∑ e2 ∈ Finset.Iic E, ∑ e3 ∈ Finset.Iic E, ∑ e4 ∈ Finset.Iic E,
            ∑ e0 ∈ Finset.Iic E, ∑ e1 ∈ Finset.Iic E, ∑ e5 ∈ Finset.Iic E, ∑ e6 ∈ Finset.Iic E,
              (#(S_bad.filter (inDyadicBox ![e0, e1, e2, e3, e4, e5, e6])) : ℝ) := by
          exact_mod_cast hpart
      _ ≤ ∑ _e2 ∈ Finset.Iic E, ∑ _e3 ∈ Finset.Iic E, ∑ _e4 ∈ Finset.Iic E,
            ∑ _e0 ∈ Finset.Iic E, ∑ _e1 ∈ Finset.Iic E, ∑ _e5 ∈ Finset.Iic E,
              ∑ _e6 ∈ Finset.Iic E, (2 * C_box * B / (Real.log B) ^ 7) := by
          refine Finset.sum_le_sum fun e2 _ => Finset.sum_le_sum fun e3 _ =>
            Finset.sum_le_sum fun e4 _ => Finset.sum_le_sum fun e0 _ =>
              Finset.sum_le_sum fun e1 _ => Finset.sum_le_sum fun e5 _ =>
                Finset.sum_le_sum fun e6 _ => hper_bad e0 e1 e2 e3 e4 e5 e6
      _ = ((E + 1 : ℕ) : ℝ) ^ 7 * (2 * C_box * B / (Real.log B) ^ 7) := by
          simp only [Finset.sum_const, nsmul_eq_mul, hcard_Iic]; ring
      _ ≤ (2 * C_E * Real.log B) ^ 7 * (2 * C_box * B / (Real.log B) ^ 7) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hE_le 7) (by positivity)
      _ = C_bad * B := by
          dsimp [C_bad]; field_simp [hlogB_pos.ne']
  -- 2. Common shaved-facet bound for `S_p1`, `S_p2`, `S_p3`
  set L : ℝ := log2R (shaveT3 B) + 4
  have hL_eq : L = (60000 / Real.log 2) * Real.log (Real.log B) + 4 := by
    dsimp [L]; unfold shaveT3 log2R; rw [Real.log_pow]; push_cast; ring
  have hL_nn : 0 ≤ L := by
    rw [hL_eq]
    have := div_pos (by norm_num : (0 : ℝ) < 60000) log_two_pos
    positivity
  have hL_tail_le : (L + 1) + C_tail0 ≤ C_L * Real.log (Real.log B) := by
    rw [hL_eq]; dsimp [C_L]
    have : 1 * (5 + C_tail0) ≤ Real.log (Real.log B) * (5 + C_tail0) :=
      mul_le_mul_of_nonneg_right h1_lt_llB.le (by positivity)
    linarith
  -- Chamber ordering consequences on dyadic exponents
  have hord_exp : ∀ {t : RawTorsor} {e0 e1 e2 e3 e4 e5 e6 : ℕ},
      IsTorsorTuple d t → InChamberOrder k t →
      inDyadicBox ![e0, e1, e2, e3, e4, e5, e6] t →
      e2 + e4 ≤ e1 + e5 + 1 ∧ e3 + e4 ≤ e1 + e6 + 1 :=
    fun {t e0 e1 e2 e3 e4 e5 e6} ht hord hb => by
      have ⟨hp01, hp02⟩ : t.P0 ≤ t.P1 ∧ t.P0 ≤ t.P2 := by
        fin_cases k
        · exact hord
        · exact ⟨hord.1.le, hord.2⟩
        · exact ⟨hord.1.le, hord.2.le⟩
      rcases ht with ⟨_, _, hw1, hw2, _⟩
      rcases hb with ⟨_, _, _, b3, b4, _, b6, _, b8, _, _, b11, _, b13⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at b3 b4 b6 b8 b11 b13
      unfold RawTorsor.P0 RawTorsor.P1 at hp01
      unfold RawTorsor.P0 RawTorsor.P2 at hp02
      simp only [Int.natAbs_mul] at hp01 hp02
      have hw1_pos : 0 < t.w1.natAbs := Int.natAbs_pos.mpr hw1.ne'
      have hw2_pos : 0 < t.w2.natAbs := Int.natAbs_pos.mpr hw2.ne'
      have h1 : 2 ^ (e2 + e4) < 2 ^ (e1 + e5 + 2) := by
        have hmul1 : t.w1.natAbs * t.m0.natAbs ≤ t.w0.natAbs * t.m1.natAbs := by
          have : t.w1.natAbs * t.m0.natAbs * t.w2.natAbs ≤
              t.w0.natAbs * t.m1.natAbs * t.w2.natAbs := by linarith
          exact Nat.le_of_mul_le_mul_right this hw2_pos
        calc 2 ^ (e2 + e4) = 2 ^ e2 * 2 ^ e4 := pow_add 2 e2 e4
          _ ≤ t.w1.natAbs * t.m0.natAbs := Nat.mul_le_mul b4 b8
          _ ≤ t.w0.natAbs * t.m1.natAbs := hmul1
          _ < 2 ^ (e1 + 1) * 2 ^ (e5 + 1) := Nat.mul_lt_mul'' b3 b11
          _ = 2 ^ (e1 + e5 + 2) := by rw [← pow_add]; congr 1; omega
      have h2 : 2 ^ (e3 + e4) < 2 ^ (e1 + e6 + 2) := by
        have hmul2 : t.w2.natAbs * t.m0.natAbs ≤ t.w0.natAbs * t.m2.natAbs := by
          have : t.w2.natAbs * t.m0.natAbs * t.w1.natAbs ≤
              t.w0.natAbs * t.m2.natAbs * t.w1.natAbs := by linarith
          exact Nat.le_of_mul_le_mul_right this hw1_pos
        calc 2 ^ (e3 + e4) = 2 ^ e3 * 2 ^ e4 := pow_add 2 e3 e4
          _ ≤ t.w2.natAbs * t.m0.natAbs := Nat.mul_le_mul b6 b8
          _ ≤ t.w0.natAbs * t.m2.natAbs := hmul2
          _ < 2 ^ (e1 + 1) * 2 ^ (e6 + 1) := Nat.mul_lt_mul'' b3 b13
          _ = 2 ^ (e1 + e6 + 2) := by rw [← pow_add]; congr 1; omega
      have hl1 := (Nat.pow_lt_pow_iff_right one_lt_two).mp h1
      have hl2 := (Nat.pow_lt_pow_iff_right one_lt_two).mp h2
      omega
  -- Bound `#S_p1 ≤ C_shave * B * (log B)^2 * log(log B)`
  have hS_p1_le : (#S_p1 : ℝ) ≤ C_shave * B * (Real.log B) ^ 2 * Real.log (Real.log B) := by
    have hbox_p1 : ∀ e2 e3 e4 e0 e1 e5 e6 : ℕ,
        (#(S_p1.filter (inDyadicBox ![e0, e1, e2, e3, e4, e5, e6])) : ℝ) ≤
          (if (e4 : ℝ) ≤ (2 * (e2 : ℝ) + 2 * (e3 : ℝ) - b) + L then
            2 * C_box * B *
              (2 : ℝ) ^ (-(1 / 288 : ℝ) * max ((2 * (e2 : ℝ) + 2 * (e3 : ℝ) - b) - (e4 : ℝ)) 0)
          else 0) *
          (2 : ℝ) ^ (-(1 / 288 : ℝ) *
            (|3 * (e0 : ℝ) + (2 * (e2 : ℝ) + 2 * (e3 : ℝ) - (e4 : ℝ) - b)| +
              |3 * (e1 : ℝ) + (2 * (e4 : ℝ) - (e2 : ℝ) - (e3 : ℝ) - b)| +
              |3 * (e5 : ℝ) + (4 * (e2 : ℝ) - 2 * (e3 : ℝ) + (e4 : ℝ) - 2 * b)| +
              |3 * (e6 : ℝ) + (4 * (e3 : ℝ) - 2 * (e2 : ℝ) + (e4 : ℝ) - 2 * b)|)) :=
      fun e2 e3 e4 e0 e1 e5 e6 => by
        set Sp := S_p1.filter (inDyadicBox ![e0, e1, e2, e3, e4, e5, e6])
        by_cases hne : Sp.Nonempty
        · obtain ⟨t, ht_Sp⟩ := hne
          obtain ⟨ht_p, ht_box⟩ := Finset.mem_filter.mp ht_Sp
          obtain ⟨ht_ch, hnot_f1⟩ := Finset.mem_filter.mp ht_p
          obtain ⟨ht_tup, _, _, _⟩ := hch_spec t ht_ch
          obtain ⟨_, _, _, _, _, bw1', _, bw2', bm0, _, _, _⟩ := hbox_real ht_tup ht_box
          have hf1_lt : B * ((2 ^ e4 : ℕ) : ℝ) ≤
              shaveT3 B * 16 * ((2 ^ (2 * e2 + 2 * e3) : ℕ) : ℝ) := by
            have hlt : B * |(t.m0 : ℝ)| < shaveT3 B * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2 :=
              not_le.mp hnot_f1
            have hT3_pos : 0 < shaveT3 B := by unfold shaveT3; positivity
            calc B * ((2 ^ e4 : ℕ) : ℝ) ≤ B * |(t.m0 : ℝ)| := by gcongr
              _ ≤ shaveT3 B * (t.w1 : ℝ) ^ 2 * (t.w2 : ℝ) ^ 2 := hlt.le
              _ ≤ shaveT3 B * (2 * ((2 ^ e2 : ℕ) : ℝ)) ^ 2 * (2 * ((2 ^ e3 : ℕ) : ℝ)) ^ 2 := by
                  have hw1_nn : (0 : ℝ) ≤ (t.w1 : ℝ) := by exact_mod_cast ht_tup.2.2.1.le
                  have hw2_nn : (0 : ℝ) ≤ (t.w2 : ℝ) := by exact_mod_cast ht_tup.2.2.2.1.le
                  gcongr
              _ = shaveT3 B * 16 * ((2 ^ (2 * e2 + 2 * e3) : ℕ) : ℝ) := by
                  simp only [pow_add, two_mul, Nat.cast_mul]; ring
          have hl := log2R_le_log2R (by positivity) hf1_lt
          have hT3_pos : 0 < shaveT3 B := by unfold shaveT3; positivity
          rw [log2R_mul hB_pos (by positivity), log2R_two_pow,
            log2R_mul (by positivity) (by positivity), log2R_mul hT3_pos (by norm_num),
            show (16 : ℝ) = ((2 ^ 4 : ℕ) : ℝ) by norm_num, log2R_two_pow 4,
            log2R_two_pow] at hl
          push_cast at hl
          have he4_cond : (e4 : ℝ) ≤ (2 * (e2 : ℝ) + 2 * (e3 : ℝ) - b) + L := by
            dsimp [L, b]; linarith only [hl]
          rw [if_pos he4_cond]
          have hlp_b := (hbox k B 1 ![e0, e1, e2, e3, e4, e5, e6] Sp hB1 le_rfl (fun t' ht' => by
            obtain ⟨ht'_p, ht'_box⟩ := Finset.mem_filter.mp ht'
            have ht'_ch := (Finset.mem_filter.mp ht'_p).1
            exact ⟨(hch_spec t' ht'_ch).1, (hch_spec t' ht'_ch).2.2.1, ht'_box, one_dvd _⟩)).2 rfl
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hlp_b
          set S4 := |3 * (e0 : ℝ) + (2 * (e2 : ℝ) + 2 * (e3 : ℝ) - (e4 : ℝ) - b)| +
            |3 * (e1 : ℝ) + (2 * (e4 : ℝ) - (e2 : ℝ) - (e3 : ℝ) - b)| +
            |3 * (e5 : ℝ) + (4 * (e2 : ℝ) - 2 * (e3 : ℝ) + (e4 : ℝ) - 2 * b)| +
            |3 * (e6 : ℝ) + (4 * (e3 : ℝ) - 2 * (e2 : ℝ) + (e4 : ℝ) - 2 * b)|
          have hD1_ge : max ((2 * (e2 : ℝ) + 2 * (e3 : ℝ) - b) - (e4 : ℝ)) 0 ≤ S4 := by
            have h0_nn : (0 : ℝ) ≤ (e0 : ℝ) := Nat.cast_nonneg e0
            have h1 : (2 * (e2 : ℝ) + 2 * (e3 : ℝ) - b) - (e4 : ℝ) ≤
                |3 * (e0 : ℝ) + (2 * (e2 : ℝ) + 2 * (e3 : ℝ) - (e4 : ℝ) - b)| :=
              le_trans (by linarith only [h0_nn]) (le_abs_self _)
            have h2_nn := abs_nonneg (3 * (e1 : ℝ) + (2 * (e4 : ℝ) - (e2 : ℝ) - (e3 : ℝ) - b))
            have h3_nn := abs_nonneg (3 * (e5 : ℝ) + (4 * (e2 : ℝ) - 2 * (e3 : ℝ) + (e4 : ℝ) - 2 * b))
            have h4_nn := abs_nonneg (3 * (e6 : ℝ) + (4 * (e3 : ℝ) - 2 * (e2 : ℝ) + (e4 : ℝ) - 2 * b))
            have hS4_nn : 0 ≤ S4 := by positivity
            have h1_S4 : (2 * (e2 : ℝ) + 2 * (e3 : ℝ) - b) - (e4 : ℝ) ≤ S4 := by
              linarith only [h1, h2_nn, h3_nn, h4_nn]
            exact max_le h1_S4 hS4_nn
          have hsplit_exp : (2 : ℝ) ^ (-(1 / 144 : ℝ) * S4) ≤
              2 * (2 : ℝ) ^ (-(1 / 288 : ℝ) * max ((2 * (e2 : ℝ) + 2 * (e3 : ℝ) - b) - (e4 : ℝ)) 0) *
                (2 : ℝ) ^ (-(1 / 288 : ℝ) * S4) := by
            calc (2 : ℝ) ^ (-(1 / 144 : ℝ) * S4)
                ≤ (2 : ℝ) ^ (1 + (-(1 / 288 : ℝ) *
                    max ((2 * (e2 : ℝ) + 2 * (e3 : ℝ) - b) - (e4 : ℝ)) 0) +
                    (-(1 / 288 : ℝ) * S4)) :=
                  Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hD1_ge])
              _ = 2 * (2 : ℝ) ^ (-(1 / 288 : ℝ) *
                    max ((2 * (e2 : ℝ) + 2 * (e3 : ℝ) - b) - (e4 : ℝ)) 0) *
                    (2 : ℝ) ^ (-(1 / 288 : ℝ) * S4) := by
                  rw [Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two, Real.rpow_one]
          have hlp_b' : (#Sp : ℝ) ≤ C_box * B * (2 : ℝ) ^ (-(1 / 144 : ℝ) * S4) := by
            have hS4_eq : |3 * (e0 : ℝ) + 2 * (e2 : ℝ) + 2 * (e3 : ℝ) - (e4 : ℝ) - log2R B| +
                |3 * (e1 : ℝ) + 2 * (e4 : ℝ) - (e2 : ℝ) - (e3 : ℝ) - log2R B| +
                |3 * (e5 : ℝ) + 4 * (e2 : ℝ) - 2 * (e3 : ℝ) + (e4 : ℝ) - 2 * log2R B| +
                |3 * (e6 : ℝ) + 4 * (e3 : ℝ) - 2 * (e2 : ℝ) + (e4 : ℝ) - 2 * log2R B| = S4 := by
              have e_1 : 3 * (e0 : ℝ) + 2 * (e2 : ℝ) + 2 * (e3 : ℝ) - (e4 : ℝ) - log2R B =
                  3 * (e0 : ℝ) + (2 * (e2 : ℝ) + 2 * (e3 : ℝ) - (e4 : ℝ) - b) := by dsimp [b]; ring
              have e_2 : 3 * (e1 : ℝ) + 2 * (e4 : ℝ) - (e2 : ℝ) - (e3 : ℝ) - log2R B =
                  3 * (e1 : ℝ) + (2 * (e4 : ℝ) - (e2 : ℝ) - (e3 : ℝ) - b) := by dsimp [b]; ring
              have e_3 : 3 * (e5 : ℝ) + 4 * (e2 : ℝ) - 2 * (e3 : ℝ) + (e4 : ℝ) - 2 * log2R B =
                  3 * (e5 : ℝ) + (4 * (e2 : ℝ) - 2 * (e3 : ℝ) + (e4 : ℝ) - 2 * b) := by dsimp [b]; ring
              have e_4 : 3 * (e6 : ℝ) + 4 * (e3 : ℝ) - 2 * (e2 : ℝ) + (e4 : ℝ) - 2 * log2R B =
                  3 * (e6 : ℝ) + (4 * (e3 : ℝ) - 2 * (e2 : ℝ) + (e4 : ℝ) - 2 * b) := by dsimp [b]; ring
              dsimp [S4]; rw [e_1, e_2, e_3, e_4]
            rwa [hS4_eq] at hlp_b
          calc (#Sp : ℝ) ≤ C_box * B * (2 : ℝ) ^ (-(1 / 144 : ℝ) * S4) := hlp_b'
            _ ≤ C_box * B * (2 * (2 : ℝ) ^ (-(1 / 288 : ℝ) *
                  max ((2 * (e2 : ℝ) + 2 * (e3 : ℝ) - b) - (e4 : ℝ)) 0) *
                  (2 : ℝ) ^ (-(1 / 288 : ℝ) * S4)) := by gcongr
            _ = _ := by dsimp [S4]; ring
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
          split_ifs <;> positivity
    have hpart := card_le_sum_dyadic_7 (E := E) S_p1 (fun t ht => by
      have ht_ch := (Finset.mem_filter.mp ht).1
      exact ⟨(hch_spec t ht_ch).2.2.2.1, (hch_spec t ht_ch).2.2.2.2⟩)
    calc (#S_p1 : ℝ)
        ≤ ∑ e2 ∈ Finset.Iic E, ∑ e3 ∈ Finset.Iic E, ∑ e4 ∈ Finset.Iic E,
            ∑ e0 ∈ Finset.Iic E, ∑ e1 ∈ Finset.Iic E, ∑ e5 ∈ Finset.Iic E, ∑ e6 ∈ Finset.Iic E,
              (#(S_p1.filter (inDyadicBox ![e0, e1, e2, e3, e4, e5, e6])) : ℝ) := by
          exact_mod_cast hpart
      _ ≤ ∑ e2 ∈ Finset.Iic E, ∑ e3 ∈ Finset.Iic E, ∑ e4 ∈ Finset.Iic E,
            (if (e4 : ℝ) ≤ (2 * (e2 : ℝ) + 2 * (e3 : ℝ) - b) + L then
              2 * C_box * B *
                (2 : ℝ) ^ (-(1 / 288 : ℝ) * max ((2 * (e2 : ℝ) + 2 * (e3 : ℝ) - b) - (e4 : ℝ)) 0)
            else 0) * C_in4 := by
          refine Finset.sum_le_sum fun e2 _ => Finset.sum_le_sum fun e3 _ =>
            Finset.sum_le_sum fun e4 _ => ?_
          calc ∑ e0 ∈ Finset.Iic E, ∑ e1 ∈ Finset.Iic E, ∑ e5 ∈ Finset.Iic E, ∑ e6 ∈ Finset.Iic E,
                (#(S_p1.filter (inDyadicBox ![e0, e1, e2, e3, e4, e5, e6])) : ℝ)
              ≤ ∑ e0 ∈ Finset.Iic E, ∑ e1 ∈ Finset.Iic E, ∑ e5 ∈ Finset.Iic E, ∑ e6 ∈ Finset.Iic E,
                  (if (e4 : ℝ) ≤ (2 * (e2 : ℝ) + 2 * (e3 : ℝ) - b) + L then
                    2 * C_box * B * (2 : ℝ) ^ (-(1 / 288 : ℝ) *
                      max ((2 * (e2 : ℝ) + 2 * (e3 : ℝ) - b) - (e4 : ℝ)) 0)
                  else 0) *
                  (2 : ℝ) ^ (-(1 / 288 : ℝ) *
                    (|3 * (e0 : ℝ) + (2 * (e2 : ℝ) + 2 * (e3 : ℝ) - (e4 : ℝ) - b)| +
                      |3 * (e1 : ℝ) + (2 * (e4 : ℝ) - (e2 : ℝ) - (e3 : ℝ) - b)| +
                      |3 * (e5 : ℝ) + (4 * (e2 : ℝ) - 2 * (e3 : ℝ) + (e4 : ℝ) - 2 * b)| +
                      |3 * (e6 : ℝ) + (4 * (e3 : ℝ) - 2 * (e2 : ℝ) + (e4 : ℝ) - 2 * b)|)) :=
                Finset.sum_le_sum fun e0 _ => Finset.sum_le_sum fun e1 _ =>
                  Finset.sum_le_sum fun e5 _ => Finset.sum_le_sum fun e6 _ =>
                    hbox_p1 e2 e3 e4 e0 e1 e5 e6
            _ = (if (e4 : ℝ) ≤ (2 * (e2 : ℝ) + 2 * (e3 : ℝ) - b) + L then
                  2 * C_box * B * (2 : ℝ) ^ (-(1 / 288 : ℝ) *
                    max ((2 * (e2 : ℝ) + 2 * (e3 : ℝ) - b) - (e4 : ℝ)) 0)
                else 0) *
                (∑ e0 ∈ Finset.Iic E, ∑ e1 ∈ Finset.Iic E, ∑ e5 ∈ Finset.Iic E, ∑ e6 ∈ Finset.Iic E,
                  (2 : ℝ) ^ (-(1 / 288 : ℝ) *
                    (|3 * (e0 : ℝ) + (2 * (e2 : ℝ) + 2 * (e3 : ℝ) - (e4 : ℝ) - b)| +
                      |3 * (e1 : ℝ) + (2 * (e4 : ℝ) - (e2 : ℝ) - (e3 : ℝ) - b)| +
                      |3 * (e5 : ℝ) + (4 * (e2 : ℝ) - 2 * (e3 : ℝ) + (e4 : ℝ) - 2 * b)| +
                      |3 * (e6 : ℝ) + (4 * (e3 : ℝ) - 2 * (e2 : ℝ) + (e4 : ℝ) - 2 * b)|))) := by
                simp_rw [← Finset.mul_sum]
            _ ≤ _ := mul_le_mul_of_nonneg_left (sum_inner_4d_le E _ _ _ _)
                (by split_ifs <;> positivity)
      _ ≤ ∑ _e2 ∈ Finset.Iic E, ∑ _e3 ∈ Finset.Iic E,
            2 * C_box * B * C_in4 * (C_L * Real.log (Real.log B)) := by
          refine Finset.sum_le_sum fun e2 _ => Finset.sum_le_sum fun e3 _ => ?_
          have h1d := sum_1d_shaved_tail (E := E) (2 * (e2 : ℝ) + 2 * (e3 : ℝ) - b) L hL_nn
          have hrw : ∑ e4 ∈ Finset.Iic E,
              (if (e4 : ℝ) ≤ (2 * (e2 : ℝ) + 2 * (e3 : ℝ) - b) + L then
                2 * C_box * B * (2 : ℝ) ^ (-(1 / 288 : ℝ) *
                  max ((2 * (e2 : ℝ) + 2 * (e3 : ℝ) - b) - (e4 : ℝ)) 0)
              else 0) * C_in4 =
              2 * C_box * B * C_in4 *
                ∑ e4 ∈ (Finset.Iic E).filter
                  (fun n : ℕ => (n : ℝ) ≤ (2 * (e2 : ℝ) + 2 * (e3 : ℝ) - b) + L),
                  (2 : ℝ) ^ (-(1 / 288 : ℝ) *
                    max ((2 * (e2 : ℝ) + 2 * (e3 : ℝ) - b) - (e4 : ℝ)) 0) := by
            rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e4 _ => ?_
            split_ifs <;> ring
          rw [hrw]
          exact mul_le_mul_of_nonneg_left (le_trans h1d hL_tail_le) (by positivity)
      _ = ((E + 1 : ℕ) : ℝ) ^ 2 * (2 * C_box * B * C_in4 * (C_L * Real.log (Real.log B))) := by
          simp only [Finset.sum_const, nsmul_eq_mul, hcard_Iic]; ring
      _ ≤ (2 * C_E * Real.log B) ^ 2 *
            (2 * C_box * B * C_in4 * (C_L * Real.log (Real.log B))) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hE_le 2) (by positivity)
      _ = C_shave * B * (Real.log B) ^ 2 * Real.log (Real.log B) := by
          dsimp [C_shave]; ring
  -- Bound `#S_p2 ≤ C_shave * B * (log B)^2 * log(log B)`
  have hS_p2_le : (#S_p2 : ℝ) ≤ C_shave * B * (Real.log B) ^ 2 * Real.log (Real.log B) := by
    have hbox_p2 : ∀ e2 e3 e4 e0 e1 e5 e6 : ℕ,
        (#(S_p2.filter (inDyadicBox ![e0, e1, e2, e3, e4, e5, e6])) : ℝ) ≤
          (if (e3 : ℝ) ≤ (2 * (e2 : ℝ) + 2 * (e4 : ℝ) - b) + L then
            2 * C_box * B *
              (2 : ℝ) ^ (-(1 / 288 : ℝ) * max ((2 * (e2 : ℝ) + 2 * (e4 : ℝ) - b) - (e3 : ℝ)) 0)
          else 0) *
          (2 : ℝ) ^ (-(1 / 288 : ℝ) *
            (|3 * (e0 : ℝ) + (2 * (e2 : ℝ) + 2 * (e3 : ℝ) - (e4 : ℝ) - b)| +
              |3 * (e1 : ℝ) + (2 * (e4 : ℝ) - (e2 : ℝ) - (e3 : ℝ) - b)| +
              |3 * (e5 : ℝ) + (4 * (e2 : ℝ) - 2 * (e3 : ℝ) + (e4 : ℝ) - 2 * b)| +
              |3 * (e6 : ℝ) + (4 * (e3 : ℝ) - 2 * (e2 : ℝ) + (e4 : ℝ) - 2 * b)|)) :=
      fun e2 e3 e4 e0 e1 e5 e6 => by
        set Sp := S_p2.filter (inDyadicBox ![e0, e1, e2, e3, e4, e5, e6])
        by_cases hne : Sp.Nonempty
        · obtain ⟨t, ht_Sp⟩ := hne
          obtain ⟨ht_p, ht_box⟩ := Finset.mem_filter.mp ht_Sp
          obtain ⟨ht_ch, hnot_f2⟩ := Finset.mem_filter.mp ht_p
          obtain ⟨ht_tup, ht_ord, _, _⟩ := hch_spec t ht_ch
          obtain ⟨_, _, _, _, _, bw1', bw2, _, _, bm0', _, _⟩ := hbox_real ht_tup ht_box
          have hord1 : e2 + e4 ≤ e1 + e5 + 1 := (hord_exp ht_tup ht_ord ht_box).1
          have hf2_lt : B * ((2 ^ e3 : ℕ) : ℝ) ≤
              shaveT3 B * 16 * ((2 ^ (2 * e2 + 2 * e4) : ℕ) : ℝ) := by
            have hlt : B * (t.w2 : ℝ) < shaveT3 B * (t.w1 : ℝ) ^ 2 * (t.m0 : ℝ) ^ 2 :=
              not_le.mp hnot_f2
            have hT3_pos : 0 < shaveT3 B := by unfold shaveT3; positivity
            calc B * ((2 ^ e3 : ℕ) : ℝ) ≤ B * (t.w2 : ℝ) := by gcongr
              _ ≤ shaveT3 B * (t.w1 : ℝ) ^ 2 * (t.m0 : ℝ) ^ 2 := hlt.le
              _ = shaveT3 B * (t.w1 : ℝ) ^ 2 * |(t.m0 : ℝ)| ^ 2 := by rw [sq_abs]
              _ ≤ shaveT3 B * (2 * ((2 ^ e2 : ℕ) : ℝ)) ^ 2 * (2 * ((2 ^ e4 : ℕ) : ℝ)) ^ 2 := by
                  have hw1_nn : (0 : ℝ) ≤ (t.w1 : ℝ) := by exact_mod_cast ht_tup.2.2.1.le
                  gcongr
              _ = shaveT3 B * 16 * ((2 ^ (2 * e2 + 2 * e4) : ℕ) : ℝ) := by
                  simp only [pow_add, two_mul, Nat.cast_mul]; ring
          have hl := log2R_le_log2R (by positivity) hf2_lt
          have hT3_pos : 0 < shaveT3 B := by unfold shaveT3; positivity
          rw [log2R_mul hB_pos (by positivity), log2R_two_pow,
            log2R_mul (by positivity) (by positivity), log2R_mul hT3_pos (by norm_num),
            show (16 : ℝ) = ((2 ^ 4 : ℕ) : ℝ) by norm_num, log2R_two_pow 4,
            log2R_two_pow] at hl
          push_cast at hl
          have he3_cond : (e3 : ℝ) ≤ (2 * (e2 : ℝ) + 2 * (e4 : ℝ) - b) + L := by
            dsimp [L, b]; linarith only [hl]
          rw [if_pos he3_cond]
          have hlp_b := (hbox k B 1 ![e0, e1, e2, e3, e4, e5, e6] Sp hB1 le_rfl (fun t' ht' => by
            obtain ⟨ht'_p, ht'_box⟩ := Finset.mem_filter.mp ht'
            have ht'_ch := (Finset.mem_filter.mp ht'_p).1
            exact ⟨(hch_spec t' ht'_ch).1, (hch_spec t' ht'_ch).2.2.1, ht'_box, one_dvd _⟩)).2 rfl
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hlp_b
          set S4 := |3 * (e0 : ℝ) + (2 * (e2 : ℝ) + 2 * (e3 : ℝ) - (e4 : ℝ) - b)| +
            |3 * (e1 : ℝ) + (2 * (e4 : ℝ) - (e2 : ℝ) - (e3 : ℝ) - b)| +
            |3 * (e5 : ℝ) + (4 * (e2 : ℝ) - 2 * (e3 : ℝ) + (e4 : ℝ) - 2 * b)| +
            |3 * (e6 : ℝ) + (4 * (e3 : ℝ) - 2 * (e2 : ℝ) + (e4 : ℝ) - 2 * b)|
          have hord1_r : (e2 : ℝ) + (e4 : ℝ) ≤ (e1 : ℝ) + (e5 : ℝ) + 1 := by exact_mod_cast hord1
          have hF2_ge : max ((2 * (e2 : ℝ) + 2 * (e4 : ℝ) - b) - (e3 : ℝ)) 0 - 3 ≤ S4 := by
            have h23 : 3 * ((2 * (e2 : ℝ) + 2 * (e4 : ℝ) - b) - (e3 : ℝ)) - 3 ≤
                |3 * (e1 : ℝ) + (2 * (e4 : ℝ) - (e2 : ℝ) - (e3 : ℝ) - b)| +
                |3 * (e5 : ℝ) + (4 * (e2 : ℝ) - 2 * (e3 : ℝ) + (e4 : ℝ) - 2 * b)| := by
              have hle1 := le_abs_self (3 * (e1 : ℝ) + (2 * (e4 : ℝ) - (e2 : ℝ) - (e3 : ℝ) - b))
              have hle2 := le_abs_self (3 * (e5 : ℝ) + (4 * (e2 : ℝ) - 2 * (e3 : ℝ) + (e4 : ℝ) - 2 * b))
              linarith only [hord1_r, hle1, hle2]
            have h0_nn := abs_nonneg (3 * (e0 : ℝ) + (2 * (e2 : ℝ) + 2 * (e3 : ℝ) - (e4 : ℝ) - b))
            have h6_nn := abs_nonneg (3 * (e6 : ℝ) + (4 * (e3 : ℝ) - 2 * (e2 : ℝ) + (e4 : ℝ) - 2 * b))
            have hS4_nn : 0 ≤ S4 := by positivity
            rcases le_total 0 ((2 * (e2 : ℝ) + 2 * (e4 : ℝ) - b) - (e3 : ℝ)) with hnn | hneg
            · rw [max_eq_left hnn]; linarith only [h23, hnn, h0_nn, h6_nn]
            · rw [max_eq_right hneg]; linarith only [hS4_nn]
          have hsplit_exp : (2 : ℝ) ^ (-(1 / 144 : ℝ) * S4) ≤
              2 * (2 : ℝ) ^ (-(1 / 288 : ℝ) * max ((2 * (e2 : ℝ) + 2 * (e4 : ℝ) - b) - (e3 : ℝ)) 0) *
                (2 : ℝ) ^ (-(1 / 288 : ℝ) * S4) := by
            calc (2 : ℝ) ^ (-(1 / 144 : ℝ) * S4)
                ≤ (2 : ℝ) ^ (1 + (-(1 / 288 : ℝ) *
                    max ((2 * (e2 : ℝ) + 2 * (e4 : ℝ) - b) - (e3 : ℝ)) 0) +
                    (-(1 / 288 : ℝ) * S4)) :=
                  Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hF2_ge])
              _ = 2 * (2 : ℝ) ^ (-(1 / 288 : ℝ) *
                    max ((2 * (e2 : ℝ) + 2 * (e4 : ℝ) - b) - (e3 : ℝ)) 0) *
                    (2 : ℝ) ^ (-(1 / 288 : ℝ) * S4) := by
                  rw [Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two, Real.rpow_one]
          have hlp_b' : (#Sp : ℝ) ≤ C_box * B * (2 : ℝ) ^ (-(1 / 144 : ℝ) * S4) := by
            have hS4_eq : |3 * (e0 : ℝ) + 2 * (e2 : ℝ) + 2 * (e3 : ℝ) - (e4 : ℝ) - log2R B| +
                |3 * (e1 : ℝ) + 2 * (e4 : ℝ) - (e2 : ℝ) - (e3 : ℝ) - log2R B| +
                |3 * (e5 : ℝ) + 4 * (e2 : ℝ) - 2 * (e3 : ℝ) + (e4 : ℝ) - 2 * log2R B| +
                |3 * (e6 : ℝ) + 4 * (e3 : ℝ) - 2 * (e2 : ℝ) + (e4 : ℝ) - 2 * log2R B| = S4 := by
              have e_1 : 3 * (e0 : ℝ) + 2 * (e2 : ℝ) + 2 * (e3 : ℝ) - (e4 : ℝ) - log2R B =
                  3 * (e0 : ℝ) + (2 * (e2 : ℝ) + 2 * (e3 : ℝ) - (e4 : ℝ) - b) := by dsimp [b]; ring
              have e_2 : 3 * (e1 : ℝ) + 2 * (e4 : ℝ) - (e2 : ℝ) - (e3 : ℝ) - log2R B =
                  3 * (e1 : ℝ) + (2 * (e4 : ℝ) - (e2 : ℝ) - (e3 : ℝ) - b) := by dsimp [b]; ring
              have e_3 : 3 * (e5 : ℝ) + 4 * (e2 : ℝ) - 2 * (e3 : ℝ) + (e4 : ℝ) - 2 * log2R B =
                  3 * (e5 : ℝ) + (4 * (e2 : ℝ) - 2 * (e3 : ℝ) + (e4 : ℝ) - 2 * b) := by dsimp [b]; ring
              have e_4 : 3 * (e6 : ℝ) + 4 * (e3 : ℝ) - 2 * (e2 : ℝ) + (e4 : ℝ) - 2 * log2R B =
                  3 * (e6 : ℝ) + (4 * (e3 : ℝ) - 2 * (e2 : ℝ) + (e4 : ℝ) - 2 * b) := by dsimp [b]; ring
              dsimp [S4]; rw [e_1, e_2, e_3, e_4]
            rwa [hS4_eq] at hlp_b
          calc (#Sp : ℝ) ≤ C_box * B * (2 : ℝ) ^ (-(1 / 144 : ℝ) * S4) := hlp_b'
            _ ≤ C_box * B * (2 * (2 : ℝ) ^ (-(1 / 288 : ℝ) *
                  max ((2 * (e2 : ℝ) + 2 * (e4 : ℝ) - b) - (e3 : ℝ)) 0) *
                  (2 : ℝ) ^ (-(1 / 288 : ℝ) * S4)) := by gcongr
            _ = _ := by dsimp [S4]; ring
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
          split_ifs <;> positivity
    have hpart := card_le_sum_dyadic_7 (E := E) S_p2 (fun t ht => by
      have ht_ch := (Finset.mem_filter.mp ht).1
      exact ⟨(hch_spec t ht_ch).2.2.2.1, (hch_spec t ht_ch).2.2.2.2⟩)
    calc (#S_p2 : ℝ)
        ≤ ∑ e2 ∈ Finset.Iic E, ∑ e3 ∈ Finset.Iic E, ∑ e4 ∈ Finset.Iic E,
            ∑ e0 ∈ Finset.Iic E, ∑ e1 ∈ Finset.Iic E, ∑ e5 ∈ Finset.Iic E, ∑ e6 ∈ Finset.Iic E,
              (#(S_p2.filter (inDyadicBox ![e0, e1, e2, e3, e4, e5, e6])) : ℝ) := by
          exact_mod_cast hpart
      _ ≤ ∑ e2 ∈ Finset.Iic E, ∑ e3 ∈ Finset.Iic E, ∑ e4 ∈ Finset.Iic E,
            (if (e3 : ℝ) ≤ (2 * (e2 : ℝ) + 2 * (e4 : ℝ) - b) + L then
              2 * C_box * B *
                (2 : ℝ) ^ (-(1 / 288 : ℝ) * max ((2 * (e2 : ℝ) + 2 * (e4 : ℝ) - b) - (e3 : ℝ)) 0)
            else 0) * C_in4 := by
          refine Finset.sum_le_sum fun e2 _ => Finset.sum_le_sum fun e3 _ =>
            Finset.sum_le_sum fun e4 _ => ?_
          calc ∑ e0 ∈ Finset.Iic E, ∑ e1 ∈ Finset.Iic E, ∑ e5 ∈ Finset.Iic E, ∑ e6 ∈ Finset.Iic E,
                (#(S_p2.filter (inDyadicBox ![e0, e1, e2, e3, e4, e5, e6])) : ℝ)
              ≤ ∑ e0 ∈ Finset.Iic E, ∑ e1 ∈ Finset.Iic E, ∑ e5 ∈ Finset.Iic E, ∑ e6 ∈ Finset.Iic E,
                  (if (e3 : ℝ) ≤ (2 * (e2 : ℝ) + 2 * (e4 : ℝ) - b) + L then
                    2 * C_box * B * (2 : ℝ) ^ (-(1 / 288 : ℝ) *
                      max ((2 * (e2 : ℝ) + 2 * (e4 : ℝ) - b) - (e3 : ℝ)) 0)
                  else 0) *
                  (2 : ℝ) ^ (-(1 / 288 : ℝ) *
                    (|3 * (e0 : ℝ) + (2 * (e2 : ℝ) + 2 * (e3 : ℝ) - (e4 : ℝ) - b)| +
                      |3 * (e1 : ℝ) + (2 * (e4 : ℝ) - (e2 : ℝ) - (e3 : ℝ) - b)| +
                      |3 * (e5 : ℝ) + (4 * (e2 : ℝ) - 2 * (e3 : ℝ) + (e4 : ℝ) - 2 * b)| +
                      |3 * (e6 : ℝ) + (4 * (e3 : ℝ) - 2 * (e2 : ℝ) + (e4 : ℝ) - 2 * b)|)) :=
                Finset.sum_le_sum fun e0 _ => Finset.sum_le_sum fun e1 _ =>
                  Finset.sum_le_sum fun e5 _ => Finset.sum_le_sum fun e6 _ =>
                    hbox_p2 e2 e3 e4 e0 e1 e5 e6
            _ = (if (e3 : ℝ) ≤ (2 * (e2 : ℝ) + 2 * (e4 : ℝ) - b) + L then
                  2 * C_box * B * (2 : ℝ) ^ (-(1 / 288 : ℝ) *
                    max ((2 * (e2 : ℝ) + 2 * (e4 : ℝ) - b) - (e3 : ℝ)) 0)
                else 0) *
                (∑ e0 ∈ Finset.Iic E, ∑ e1 ∈ Finset.Iic E, ∑ e5 ∈ Finset.Iic E, ∑ e6 ∈ Finset.Iic E,
                  (2 : ℝ) ^ (-(1 / 288 : ℝ) *
                    (|3 * (e0 : ℝ) + (2 * (e2 : ℝ) + 2 * (e3 : ℝ) - (e4 : ℝ) - b)| +
                      |3 * (e1 : ℝ) + (2 * (e4 : ℝ) - (e2 : ℝ) - (e3 : ℝ) - b)| +
                      |3 * (e5 : ℝ) + (4 * (e2 : ℝ) - 2 * (e3 : ℝ) + (e4 : ℝ) - 2 * b)| +
                      |3 * (e6 : ℝ) + (4 * (e3 : ℝ) - 2 * (e2 : ℝ) + (e4 : ℝ) - 2 * b)|))) := by
                simp_rw [← Finset.mul_sum]
            _ ≤ _ := mul_le_mul_of_nonneg_left (sum_inner_4d_le E _ _ _ _)
                (by split_ifs <;> positivity)
      _ = ∑ e2 ∈ Finset.Iic E, ∑ e4 ∈ Finset.Iic E, ∑ e3 ∈ Finset.Iic E,
            (if (e3 : ℝ) ≤ (2 * (e2 : ℝ) + 2 * (e4 : ℝ) - b) + L then
              2 * C_box * B *
                (2 : ℝ) ^ (-(1 / 288 : ℝ) * max ((2 * (e2 : ℝ) + 2 * (e4 : ℝ) - b) - (e3 : ℝ)) 0)
            else 0) * C_in4 := by
          refine Finset.sum_congr rfl fun e2 _ => Finset.sum_comm
      _ ≤ ∑ _e2 ∈ Finset.Iic E, ∑ _e4 ∈ Finset.Iic E,
            2 * C_box * B * C_in4 * (C_L * Real.log (Real.log B)) := by
          refine Finset.sum_le_sum fun e2 _ => Finset.sum_le_sum fun e4 _ => ?_
          have h1d := sum_1d_shaved_tail (E := E) (2 * (e2 : ℝ) + 2 * (e4 : ℝ) - b) L hL_nn
          have hrw : ∑ e3 ∈ Finset.Iic E,
              (if (e3 : ℝ) ≤ (2 * (e2 : ℝ) + 2 * (e4 : ℝ) - b) + L then
                2 * C_box * B * (2 : ℝ) ^ (-(1 / 288 : ℝ) *
                  max ((2 * (e2 : ℝ) + 2 * (e4 : ℝ) - b) - (e3 : ℝ)) 0)
              else 0) * C_in4 =
              2 * C_box * B * C_in4 *
                ∑ e3 ∈ (Finset.Iic E).filter
                  (fun n : ℕ => (n : ℝ) ≤ (2 * (e2 : ℝ) + 2 * (e4 : ℝ) - b) + L),
                  (2 : ℝ) ^ (-(1 / 288 : ℝ) *
                    max ((2 * (e2 : ℝ) + 2 * (e4 : ℝ) - b) - (e3 : ℝ)) 0) := by
            rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e3 _ => ?_
            split_ifs <;> ring
          rw [hrw]
          exact mul_le_mul_of_nonneg_left (le_trans h1d hL_tail_le) (by positivity)
      _ = ((E + 1 : ℕ) : ℝ) ^ 2 * (2 * C_box * B * C_in4 * (C_L * Real.log (Real.log B))) := by
          simp only [Finset.sum_const, nsmul_eq_mul, hcard_Iic]; ring
      _ ≤ (2 * C_E * Real.log B) ^ 2 *
            (2 * C_box * B * C_in4 * (C_L * Real.log (Real.log B))) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hE_le 2) (by positivity)
      _ = C_shave * B * (Real.log B) ^ 2 * Real.log (Real.log B) := by
          dsimp [C_shave]; ring
  -- Bound `#S_p3 ≤ C_shave * B * (log B)^2 * log(log B)`
  have hS_p3_le : (#S_p3 : ℝ) ≤ C_shave * B * (Real.log B) ^ 2 * Real.log (Real.log B) := by
    have hbox_p3 : ∀ e2 e3 e4 e0 e1 e5 e6 : ℕ,
        (#(S_p3.filter (inDyadicBox ![e0, e1, e2, e3, e4, e5, e6])) : ℝ) ≤
          (if (e2 : ℝ) ≤ (2 * (e3 : ℝ) + 2 * (e4 : ℝ) - b) + L then
            2 * C_box * B *
              (2 : ℝ) ^ (-(1 / 288 : ℝ) * max ((2 * (e3 : ℝ) + 2 * (e4 : ℝ) - b) - (e2 : ℝ)) 0)
          else 0) *
          (2 : ℝ) ^ (-(1 / 288 : ℝ) *
            (|3 * (e0 : ℝ) + (2 * (e2 : ℝ) + 2 * (e3 : ℝ) - (e4 : ℝ) - b)| +
              |3 * (e1 : ℝ) + (2 * (e4 : ℝ) - (e2 : ℝ) - (e3 : ℝ) - b)| +
              |3 * (e5 : ℝ) + (4 * (e2 : ℝ) - 2 * (e3 : ℝ) + (e4 : ℝ) - 2 * b)| +
              |3 * (e6 : ℝ) + (4 * (e3 : ℝ) - 2 * (e2 : ℝ) + (e4 : ℝ) - 2 * b)|)) :=
      fun e2 e3 e4 e0 e1 e5 e6 => by
        set Sp := S_p3.filter (inDyadicBox ![e0, e1, e2, e3, e4, e5, e6])
        by_cases hne : Sp.Nonempty
        · obtain ⟨t, ht_Sp⟩ := hne
          obtain ⟨ht_p, ht_box⟩ := Finset.mem_filter.mp ht_Sp
          obtain ⟨ht_ch, hnot_f3⟩ := Finset.mem_filter.mp ht_p
          obtain ⟨ht_tup, ht_ord, _, _⟩ := hch_spec t ht_ch
          obtain ⟨_, _, _, _, bw1, _, _, bw2', _, bm0', _, _⟩ := hbox_real ht_tup ht_box
          have hord2 : e3 + e4 ≤ e1 + e6 + 1 := (hord_exp ht_tup ht_ord ht_box).2
          have hf3_lt : B * ((2 ^ e2 : ℕ) : ℝ) ≤
              shaveT3 B * 16 * ((2 ^ (2 * e3 + 2 * e4) : ℕ) : ℝ) := by
            have hlt : B * (t.w1 : ℝ) < shaveT3 B * (t.w2 : ℝ) ^ 2 * (t.m0 : ℝ) ^ 2 :=
              not_le.mp hnot_f3
            have hT3_pos : 0 < shaveT3 B := by unfold shaveT3; positivity
            calc B * ((2 ^ e2 : ℕ) : ℝ) ≤ B * (t.w1 : ℝ) := by gcongr
              _ ≤ shaveT3 B * (t.w2 : ℝ) ^ 2 * (t.m0 : ℝ) ^ 2 := hlt.le
              _ = shaveT3 B * (t.w2 : ℝ) ^ 2 * |(t.m0 : ℝ)| ^ 2 := by rw [sq_abs]
              _ ≤ shaveT3 B * (2 * ((2 ^ e3 : ℕ) : ℝ)) ^ 2 * (2 * ((2 ^ e4 : ℕ) : ℝ)) ^ 2 := by
                  have hw2_nn : (0 : ℝ) ≤ (t.w2 : ℝ) := by exact_mod_cast ht_tup.2.2.2.1.le
                  gcongr
              _ = shaveT3 B * 16 * ((2 ^ (2 * e3 + 2 * e4) : ℕ) : ℝ) := by
                  simp only [pow_add, two_mul, Nat.cast_mul]; ring
          have hl := log2R_le_log2R (by positivity) hf3_lt
          have hT3_pos : 0 < shaveT3 B := by unfold shaveT3; positivity
          rw [log2R_mul hB_pos (by positivity), log2R_two_pow,
            log2R_mul (by positivity) (by positivity), log2R_mul hT3_pos (by norm_num),
            show (16 : ℝ) = ((2 ^ 4 : ℕ) : ℝ) by norm_num, log2R_two_pow 4,
            log2R_two_pow] at hl
          push_cast at hl
          have he2_cond : (e2 : ℝ) ≤ (2 * (e3 : ℝ) + 2 * (e4 : ℝ) - b) + L := by
            dsimp [L, b]; linarith only [hl]
          rw [if_pos he2_cond]
          have hlp_b := (hbox k B 1 ![e0, e1, e2, e3, e4, e5, e6] Sp hB1 le_rfl (fun t' ht' => by
            obtain ⟨ht'_p, ht'_box⟩ := Finset.mem_filter.mp ht'
            have ht'_ch := (Finset.mem_filter.mp ht'_p).1
            exact ⟨(hch_spec t' ht'_ch).1, (hch_spec t' ht'_ch).2.2.1, ht'_box, one_dvd _⟩)).2 rfl
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hlp_b
          set S4 := |3 * (e0 : ℝ) + (2 * (e2 : ℝ) + 2 * (e3 : ℝ) - (e4 : ℝ) - b)| +
            |3 * (e1 : ℝ) + (2 * (e4 : ℝ) - (e2 : ℝ) - (e3 : ℝ) - b)| +
            |3 * (e5 : ℝ) + (4 * (e2 : ℝ) - 2 * (e3 : ℝ) + (e4 : ℝ) - 2 * b)| +
            |3 * (e6 : ℝ) + (4 * (e3 : ℝ) - 2 * (e2 : ℝ) + (e4 : ℝ) - 2 * b)|
          have hord2_r : (e3 : ℝ) + (e4 : ℝ) ≤ (e1 : ℝ) + (e6 : ℝ) + 1 := by exact_mod_cast hord2
          have hF3_ge : max ((2 * (e3 : ℝ) + 2 * (e4 : ℝ) - b) - (e2 : ℝ)) 0 - 3 ≤ S4 := by
            have h24 : 3 * ((2 * (e3 : ℝ) + 2 * (e4 : ℝ) - b) - (e2 : ℝ)) - 3 ≤
                |3 * (e1 : ℝ) + (2 * (e4 : ℝ) - (e2 : ℝ) - (e3 : ℝ) - b)| +
                |3 * (e6 : ℝ) + (4 * (e3 : ℝ) - 2 * (e2 : ℝ) + (e4 : ℝ) - 2 * b)| := by
              have hle1 := le_abs_self (3 * (e1 : ℝ) + (2 * (e4 : ℝ) - (e2 : ℝ) - (e3 : ℝ) - b))
              have hle2 := le_abs_self (3 * (e6 : ℝ) + (4 * (e3 : ℝ) - 2 * (e2 : ℝ) + (e4 : ℝ) - 2 * b))
              linarith only [hord2_r, hle1, hle2]
            have h0_nn := abs_nonneg (3 * (e0 : ℝ) + (2 * (e2 : ℝ) + 2 * (e3 : ℝ) - (e4 : ℝ) - b))
            have h5_nn := abs_nonneg (3 * (e5 : ℝ) + (4 * (e2 : ℝ) - 2 * (e3 : ℝ) + (e4 : ℝ) - 2 * b))
            have hS4_nn : 0 ≤ S4 := by positivity
            rcases le_total 0 ((2 * (e3 : ℝ) + 2 * (e4 : ℝ) - b) - (e2 : ℝ)) with hnn | hneg
            · rw [max_eq_left hnn]; linarith only [h24, hnn, h0_nn, h5_nn]
            · rw [max_eq_right hneg]; linarith only [hS4_nn]
          have hsplit_exp : (2 : ℝ) ^ (-(1 / 144 : ℝ) * S4) ≤
              2 * (2 : ℝ) ^ (-(1 / 288 : ℝ) * max ((2 * (e3 : ℝ) + 2 * (e4 : ℝ) - b) - (e2 : ℝ)) 0) *
                (2 : ℝ) ^ (-(1 / 288 : ℝ) * S4) := by
            calc (2 : ℝ) ^ (-(1 / 144 : ℝ) * S4)
                ≤ (2 : ℝ) ^ (1 + (-(1 / 288 : ℝ) *
                    max ((2 * (e3 : ℝ) + 2 * (e4 : ℝ) - b) - (e2 : ℝ)) 0) +
                    (-(1 / 288 : ℝ) * S4)) :=
                  Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hF3_ge])
              _ = 2 * (2 : ℝ) ^ (-(1 / 288 : ℝ) *
                    max ((2 * (e3 : ℝ) + 2 * (e4 : ℝ) - b) - (e2 : ℝ)) 0) *
                    (2 : ℝ) ^ (-(1 / 288 : ℝ) * S4) := by
                  rw [Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two, Real.rpow_one]
          have hlp_b' : (#Sp : ℝ) ≤ C_box * B * (2 : ℝ) ^ (-(1 / 144 : ℝ) * S4) := by
            have hS4_eq : |3 * (e0 : ℝ) + 2 * (e2 : ℝ) + 2 * (e3 : ℝ) - (e4 : ℝ) - log2R B| +
                |3 * (e1 : ℝ) + 2 * (e4 : ℝ) - (e2 : ℝ) - (e3 : ℝ) - log2R B| +
                |3 * (e5 : ℝ) + 4 * (e2 : ℝ) - 2 * (e3 : ℝ) + (e4 : ℝ) - 2 * log2R B| +
                |3 * (e6 : ℝ) + 4 * (e3 : ℝ) - 2 * (e2 : ℝ) + (e4 : ℝ) - 2 * log2R B| = S4 := by
              have e_1 : 3 * (e0 : ℝ) + 2 * (e2 : ℝ) + 2 * (e3 : ℝ) - (e4 : ℝ) - log2R B =
                  3 * (e0 : ℝ) + (2 * (e2 : ℝ) + 2 * (e3 : ℝ) - (e4 : ℝ) - b) := by dsimp [b]; ring
              have e_2 : 3 * (e1 : ℝ) + 2 * (e4 : ℝ) - (e2 : ℝ) - (e3 : ℝ) - log2R B =
                  3 * (e1 : ℝ) + (2 * (e4 : ℝ) - (e2 : ℝ) - (e3 : ℝ) - b) := by dsimp [b]; ring
              have e_3 : 3 * (e5 : ℝ) + 4 * (e2 : ℝ) - 2 * (e3 : ℝ) + (e4 : ℝ) - 2 * log2R B =
                  3 * (e5 : ℝ) + (4 * (e2 : ℝ) - 2 * (e3 : ℝ) + (e4 : ℝ) - 2 * b) := by dsimp [b]; ring
              have e_4 : 3 * (e6 : ℝ) + 4 * (e3 : ℝ) - 2 * (e2 : ℝ) + (e4 : ℝ) - 2 * log2R B =
                  3 * (e6 : ℝ) + (4 * (e3 : ℝ) - 2 * (e2 : ℝ) + (e4 : ℝ) - 2 * b) := by dsimp [b]; ring
              dsimp [S4]; rw [e_1, e_2, e_3, e_4]
            rwa [hS4_eq] at hlp_b
          calc (#Sp : ℝ) ≤ C_box * B * (2 : ℝ) ^ (-(1 / 144 : ℝ) * S4) := hlp_b'
            _ ≤ C_box * B * (2 * (2 : ℝ) ^ (-(1 / 288 : ℝ) *
                  max ((2 * (e3 : ℝ) + 2 * (e4 : ℝ) - b) - (e2 : ℝ)) 0) *
                  (2 : ℝ) ^ (-(1 / 288 : ℝ) * S4)) := by gcongr
            _ = _ := by dsimp [S4]; ring
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
          split_ifs <;> positivity
    have hpart := card_le_sum_dyadic_7 (E := E) S_p3 (fun t ht => by
      have ht_ch := (Finset.mem_filter.mp ht).1
      exact ⟨(hch_spec t ht_ch).2.2.2.1, (hch_spec t ht_ch).2.2.2.2⟩)
    calc (#S_p3 : ℝ)
        ≤ ∑ e2 ∈ Finset.Iic E, ∑ e3 ∈ Finset.Iic E, ∑ e4 ∈ Finset.Iic E,
            ∑ e0 ∈ Finset.Iic E, ∑ e1 ∈ Finset.Iic E, ∑ e5 ∈ Finset.Iic E, ∑ e6 ∈ Finset.Iic E,
              (#(S_p3.filter (inDyadicBox ![e0, e1, e2, e3, e4, e5, e6])) : ℝ) := by
          exact_mod_cast hpart
      _ ≤ ∑ e2 ∈ Finset.Iic E, ∑ e3 ∈ Finset.Iic E, ∑ e4 ∈ Finset.Iic E,
            (if (e2 : ℝ) ≤ (2 * (e3 : ℝ) + 2 * (e4 : ℝ) - b) + L then
              2 * C_box * B *
                (2 : ℝ) ^ (-(1 / 288 : ℝ) * max ((2 * (e3 : ℝ) + 2 * (e4 : ℝ) - b) - (e2 : ℝ)) 0)
            else 0) * C_in4 := by
          refine Finset.sum_le_sum fun e2 _ => Finset.sum_le_sum fun e3 _ =>
            Finset.sum_le_sum fun e4 _ => ?_
          calc ∑ e0 ∈ Finset.Iic E, ∑ e1 ∈ Finset.Iic E, ∑ e5 ∈ Finset.Iic E, ∑ e6 ∈ Finset.Iic E,
                (#(S_p3.filter (inDyadicBox ![e0, e1, e2, e3, e4, e5, e6])) : ℝ)
              ≤ ∑ e0 ∈ Finset.Iic E, ∑ e1 ∈ Finset.Iic E, ∑ e5 ∈ Finset.Iic E, ∑ e6 ∈ Finset.Iic E,
                  (if (e2 : ℝ) ≤ (2 * (e3 : ℝ) + 2 * (e4 : ℝ) - b) + L then
                    2 * C_box * B * (2 : ℝ) ^ (-(1 / 288 : ℝ) *
                      max ((2 * (e3 : ℝ) + 2 * (e4 : ℝ) - b) - (e2 : ℝ)) 0)
                  else 0) *
                  (2 : ℝ) ^ (-(1 / 288 : ℝ) *
                    (|3 * (e0 : ℝ) + (2 * (e2 : ℝ) + 2 * (e3 : ℝ) - (e4 : ℝ) - b)| +
                      |3 * (e1 : ℝ) + (2 * (e4 : ℝ) - (e2 : ℝ) - (e3 : ℝ) - b)| +
                      |3 * (e5 : ℝ) + (4 * (e2 : ℝ) - 2 * (e3 : ℝ) + (e4 : ℝ) - 2 * b)| +
                      |3 * (e6 : ℝ) + (4 * (e3 : ℝ) - 2 * (e2 : ℝ) + (e4 : ℝ) - 2 * b)|)) :=
                Finset.sum_le_sum fun e0 _ => Finset.sum_le_sum fun e1 _ =>
                  Finset.sum_le_sum fun e5 _ => Finset.sum_le_sum fun e6 _ =>
                    hbox_p3 e2 e3 e4 e0 e1 e5 e6
            _ = (if (e2 : ℝ) ≤ (2 * (e3 : ℝ) + 2 * (e4 : ℝ) - b) + L then
                  2 * C_box * B * (2 : ℝ) ^ (-(1 / 288 : ℝ) *
                    max ((2 * (e3 : ℝ) + 2 * (e4 : ℝ) - b) - (e2 : ℝ)) 0)
                else 0) *
                (∑ e0 ∈ Finset.Iic E, ∑ e1 ∈ Finset.Iic E, ∑ e5 ∈ Finset.Iic E, ∑ e6 ∈ Finset.Iic E,
                  (2 : ℝ) ^ (-(1 / 288 : ℝ) *
                    (|3 * (e0 : ℝ) + (2 * (e2 : ℝ) + 2 * (e3 : ℝ) - (e4 : ℝ) - b)| +
                      |3 * (e1 : ℝ) + (2 * (e4 : ℝ) - (e2 : ℝ) - (e3 : ℝ) - b)| +
                      |3 * (e5 : ℝ) + (4 * (e2 : ℝ) - 2 * (e3 : ℝ) + (e4 : ℝ) - 2 * b)| +
                      |3 * (e6 : ℝ) + (4 * (e3 : ℝ) - 2 * (e2 : ℝ) + (e4 : ℝ) - 2 * b)|))) := by
                simp_rw [← Finset.mul_sum]
            _ ≤ _ := mul_le_mul_of_nonneg_left (sum_inner_4d_le E _ _ _ _)
                (by split_ifs <;> positivity)
      _ = ∑ e3 ∈ Finset.Iic E, ∑ e4 ∈ Finset.Iic E, ∑ e2 ∈ Finset.Iic E,
            (if (e2 : ℝ) ≤ (2 * (e3 : ℝ) + 2 * (e4 : ℝ) - b) + L then
              2 * C_box * B *
                (2 : ℝ) ^ (-(1 / 288 : ℝ) * max ((2 * (e3 : ℝ) + 2 * (e4 : ℝ) - b) - (e2 : ℝ)) 0)
            else 0) * C_in4 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e3 _ => Finset.sum_comm
      _ ≤ ∑ _e3 ∈ Finset.Iic E, ∑ _e4 ∈ Finset.Iic E,
            2 * C_box * B * C_in4 * (C_L * Real.log (Real.log B)) := by
          refine Finset.sum_le_sum fun e3 _ => Finset.sum_le_sum fun e4 _ => ?_
          have h1d := sum_1d_shaved_tail (E := E) (2 * (e3 : ℝ) + 2 * (e4 : ℝ) - b) L hL_nn
          have hrw : ∑ e2 ∈ Finset.Iic E,
              (if (e2 : ℝ) ≤ (2 * (e3 : ℝ) + 2 * (e4 : ℝ) - b) + L then
                2 * C_box * B * (2 : ℝ) ^ (-(1 / 288 : ℝ) *
                  max ((2 * (e3 : ℝ) + 2 * (e4 : ℝ) - b) - (e2 : ℝ)) 0)
              else 0) * C_in4 =
              2 * C_box * B * C_in4 *
                ∑ e2 ∈ (Finset.Iic E).filter
                  (fun n : ℕ => (n : ℝ) ≤ (2 * (e3 : ℝ) + 2 * (e4 : ℝ) - b) + L),
                  (2 : ℝ) ^ (-(1 / 288 : ℝ) *
                    max ((2 * (e3 : ℝ) + 2 * (e4 : ℝ) - b) - (e2 : ℝ)) 0) := by
            rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e2 _ => ?_
            split_ifs <;> ring
          rw [hrw]
          exact mul_le_mul_of_nonneg_left (le_trans h1d hL_tail_le) (by positivity)
      _ = ((E + 1 : ℕ) : ℝ) ^ 2 * (2 * C_box * B * C_in4 * (C_L * Real.log (Real.log B))) := by
          simp only [Finset.sum_const, nsmul_eq_mul, hcard_Iic]; ring
      _ ≤ (2 * C_E * Real.log B) ^ 2 *
            (2 * C_box * B * C_in4 * (C_L * Real.log (Real.log B))) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hE_le 2) (by positivity)
      _ = C_shave * B * (Real.log B) ^ 2 * Real.log (Real.log B) := by
          dsimp [C_shave]; ring
  -- Combine all four pieces
  have hcard_union : #(chamberPoints d B k \ goodChamberPoints d B k) ≤
      #S_bad + #S_p1 + #S_p2 + #S_p3 := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le S_bad (S_p1 ∪ (S_p2 ∪ S_p3))
    have h3 := Finset.card_union_le S_p1 (S_p2 ∪ S_p3)
    have h4 := Finset.card_union_le S_p2 S_p3
    omega
  have hcard_r : (#(chamberPoints d B k \ goodChamberPoints d B k) : ℝ) ≤
      (#S_bad : ℝ) + (#S_p1 : ℝ) + (#S_p2 : ℝ) + (#S_p3 : ℝ) := by
    exact_mod_cast hcard_union
  have hB_scale : 1 ≤ (Real.log B) ^ 2 * Real.log (Real.log B) := by
    have : 1 ≤ (Real.log B) ^ 2 := by nlinarith
    exact one_le_mul_of_one_le_of_one_le this h1_lt_llB.le
  have hS_bad_full : (#S_bad : ℝ) ≤ C_bad * B * (Real.log B) ^ 2 * Real.log (Real.log B) := by
    have : C_bad * B * 1 ≤ C_bad * B * ((Real.log B) ^ 2 * Real.log (Real.log B)) :=
      mul_le_mul_of_nonneg_left hB_scale (by dsimp [C_bad]; positivity)
    linarith
  linarith only [hcard_r, hS_bad_full, hS_p1_le, hS_p2_le, hS_p3_le]

end QuinticDelPezzoManin
