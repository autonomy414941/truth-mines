module

public import TruthMines.Results.QuinticDelPezzoManin.Statement
public import TruthMines.Results.QuinticDelPezzoManin.Model

/-!
# `S₃`-Symmetric `ℤ`-Model Integral Descent Parametrization and Three-Chamber Weyl Partition

For any non-square integer `d : ℤ`, rational points on the open complement `U_d(ℚ)` of all ten
geometric `(-1)`-curves on the non-split `(1, 1, 2)` smooth quintic del Pezzo surface `S_d` are
parameterized directly over `ℤ`—without passing to the ring of integers, class group, or unit
group of `ℚ(√d)`—by an `S₃`-symmetric 10-coordinate integral gcd-descent tuple
`t = (u₀, w₀, w₁, w₂, m₀, m₁, m₂, s₀, s₁, s₂) ∈ ℤ¹⁰` with:
* positivity `0 < u₀, w₀, w₁, w₂` and non-vanishing `m₀, m₁, m₂ ≠ 0`;
* quadratic and linear descent equations for `{i, j, k} = {0, 1, 2}`:
  `s_i² - d u₀² w_i² = m_j m_k` and `w_j s_k + w_k s_j = m_i w_i`;
* pairwise coprimality `gcd(w_i, w_j) = 1` (`i ≠ j`) and `gcd(|s_i|, u₀ w_i) = 1` (`i = 0, 1, 2`).

Note on algebraic dimension and naming: Because `rk Pic(S_d ×_ℚ ℚ̄) = 5` whereas `ρ(S_d) = 4`, a
geometric universal torsor over `S_d` has dimension `2 + 5 = 7`. On the open nonvanishing locus,
the equations above reconstruct all ten coordinates from six independent parameters
`(w₁, w₂, m₀, u₀, s₁, s₂)` (`isTorsorTuple_extendInner`), forming an explicit 6-parameter
`ℤ`-descent parametrization tailored to the `ℚ`-Picard rank `ρ(S_d) = 4` (`2 + 4 = 6`), rather than
a 7-dimensional geometric universal torsor. Identifier names (`RawTorsor`, `IsTorsorTuple`,
`torsorPoints`) refer exclusively to this 6-parameter integral descent parametrization.

Under the inverse projection
`toSurface t = ((w₂ s₁, -w₁ s₂, u₀ w₁ w₂), (u₀ w₀, -s₀))`,
the six anticanonical Plücker sections `Φ = u₀² w₀ w₁ w₂`, `Ψ_i = u₀ w_j w_k s_i`, and
`Θ_i = w_i s_j s_k` satisfy the linear syzygy `Θ₀ + Θ₁ + Θ₂ = -d Φ` and express the biprojective
anticanonical height as `H(x, y) = max(Φ, |Ψ₀|, |Ψ₁|, |Ψ₂|, |Θ₁|, |Θ₂|)`.

Permuting the three `ℚ`-rational blow-down invariants `P_i = w_j w_k |m_i|` (`i = 0, 1, 2`) by the
`S₃` Weyl-group involutions `swap01` (`0 ↔ 1`) and `swap02` (`0 ↔ 2`) partitions `openPoints d B`
into three chambers `chamberPoints d B k` (`k ∈ Fin 3`), each normalized so that `P₀` is minimal
among `(P₀, P₁, P₂)` and every tuple is uniquely reconstructed from its outer exceptional triple
`(w₁, w₂, m₀)` and inner 3D congruence variables `(u₀, s₁, s₂)`.
-/

open Finset
open scoped Classical

@[expose] public section

noncomputable section

namespace QuinticDelPezzoManin

/-- Flat 10-integer record `(u₀, w₀, w₁, w₂, m₀, m₁, m₂, s₀, s₁, s₂)` for the 6-parameter
integral gcd-descent parametrization of `U_d(ℚ)`. -/
structure RawTorsor where
  u0 : ℤ
  w0 : ℤ
  w1 : ℤ
  w2 : ℤ
  m0 : ℤ
  m1 : ℤ
  m2 : ℤ
  s0 : ℤ
  s1 : ℤ
  s2 : ℤ
  deriving DecidableEq

/-- `S₃`-symmetric integral gcd-descent equations, positivity/non-vanishing, and coprimality
conditions over `ℤ` for `U_d(ℚ)`. -/
def IsTorsorTuple (d : ℤ) (t : RawTorsor) : Prop :=
  0 < t.u0 ∧ 0 < t.w0 ∧ 0 < t.w1 ∧ 0 < t.w2 ∧
  t.m0 ≠ 0 ∧ t.m1 ≠ 0 ∧ t.m2 ≠ 0 ∧
  t.s0 ^ 2 - d * t.u0 ^ 2 * t.w0 ^ 2 = t.m1 * t.m2 ∧
  t.s1 ^ 2 - d * t.u0 ^ 2 * t.w1 ^ 2 = t.m0 * t.m2 ∧
  t.s2 ^ 2 - d * t.u0 ^ 2 * t.w2 ^ 2 = t.m0 * t.m1 ∧
  t.w1 * t.s2 + t.w2 * t.s1 = t.m0 * t.w0 ∧
  t.w0 * t.s2 + t.w2 * t.s0 = t.m1 * t.w1 ∧
  t.w0 * t.s1 + t.w1 * t.s0 = t.m2 * t.w2 ∧
  Nat.Coprime t.w0.natAbs t.w1.natAbs ∧
  Nat.Coprime t.w0.natAbs t.w2.natAbs ∧
  Nat.Coprime t.w1.natAbs t.w2.natAbs ∧
  Nat.Coprime t.s0.natAbs (t.u0 * t.w0).natAbs ∧
  Nat.Coprime t.s1.natAbs (t.u0 * t.w1).natAbs ∧
  Nat.Coprime t.s2.natAbs (t.u0 * t.w2).natAbs

namespace RawTorsor

/-- Plücker anticanonical section `Φ = u₀² w₀ w₁ w₂`. -/
def phi (t : RawTorsor) : ℤ := t.u0 ^ 2 * t.w0 * t.w1 * t.w2

/-- Plücker anticanonical section `Ψ₀ = u₀ w₁ w₂ s₀`. -/
def psi0 (t : RawTorsor) : ℤ := t.u0 * t.w1 * t.w2 * t.s0

/-- Plücker anticanonical section `Ψ₁ = u₀ w₀ w₂ s₁`. -/
def psi1 (t : RawTorsor) : ℤ := t.u0 * t.w0 * t.w2 * t.s1

/-- Plücker anticanonical section `Ψ₂ = u₀ w₀ w₁ s₂`. -/
def psi2 (t : RawTorsor) : ℤ := t.u0 * t.w0 * t.w1 * t.s2

/-- Plücker anticanonical section `Θ₀ = w₀ s₁ s₂`. -/
def theta0 (t : RawTorsor) : ℤ := t.w0 * t.s1 * t.s2

/-- Plücker anticanonical section `Θ₁ = w₁ s₀ s₂`. -/
def theta1 (t : RawTorsor) : ℤ := t.w1 * t.s0 * t.s2

/-- Plücker anticanonical section `Θ₂ = w₂ s₀ s₁`. -/
def theta2 (t : RawTorsor) : ℤ := t.w2 * t.s0 * t.s1

/-- Blow-down chamber invariant `P₀ = w₁ w₂ |m₀|`. -/
def P0 (t : RawTorsor) : ℕ := (t.w1 * t.w2 * t.m0).natAbs

/-- Blow-down chamber invariant `P₁ = w₀ w₂ |m₁|`. -/
def P1 (t : RawTorsor) : ℕ := (t.w0 * t.w2 * t.m1).natAbs

/-- Blow-down chamber invariant `P₂ = w₀ w₁ |m₂|`. -/
def P2 (t : RawTorsor) : ℕ := (t.w0 * t.w1 * t.m2).natAbs

/-- Anticanonical height in chamber `k ∈ Fin 3` (omitting `|Θ_k|` among `(|Θ₀|, |Θ₁|, |Θ₂|)`). -/
def chamberHeight (k : Fin 3) (t : RawTorsor) : ℕ :=
  let base := max t.phi.natAbs (max t.psi0.natAbs (max t.psi1.natAbs t.psi2.natAbs))
  match k with
  | ⟨0, _⟩ => max base (max t.theta1.natAbs t.theta2.natAbs)
  | ⟨1, _⟩ => max base (max t.theta0.natAbs t.theta2.natAbs)
  | ⟨2, _⟩ => max base (max t.theta0.natAbs t.theta1.natAbs)

/-- Weyl involution `swap01` exchanging indices `0 ↔ 1` and fixing `2`. -/
def swap01 (t : RawTorsor) : RawTorsor :=
  { u0 := t.u0, w0 := t.w1, w1 := t.w0, w2 := t.w2,
    m0 := t.m1, m1 := t.m0, m2 := t.m2,
    s0 := t.s1, s1 := t.s0, s2 := t.s2 }

/-- Weyl involution `swap02` exchanging indices `0 ↔ 2` and fixing `1`. -/
def swap02 (t : RawTorsor) : RawTorsor :=
  { u0 := t.u0, w0 := t.w2, w1 := t.w1, w2 := t.w0,
    m0 := t.m2, m1 := t.m1, m2 := t.m0,
    s0 := t.s2, s1 := t.s1, s2 := t.s0 }

end RawTorsor

private lemma int_dvd_of_coprime_mul_left {a b c : ℤ}
    (hcop : Nat.Coprime a.natAbs b.natAbs) (hdvd : a ∣ b * c) : a ∣ c := by
  rw [← Int.natAbs_dvd_natAbs] at hdvd ⊢
  rw [Int.natAbs_mul] at hdvd
  exact hcop.dvd_of_dvd_mul_left hdvd

private lemma div_gcd_spec {a b : ℤ} (hb : b ≠ 0) :
    let g : ℤ := Nat.gcd a.natAbs b.natAbs
    0 < g ∧ g * (a / g) = a ∧ g * (b / g) = b ∧
      Nat.Coprime (a / g).natAbs (b / g).natAbs := by
  intro g
  generalize hgn : Nat.gcd a.natAbs b.natAbs = gn
  have hg_eq : g = (gn : ℤ) := by dsimp [g]; rw [hgn]
  have hg_nat_pos : 0 < gn := by
    rw [← hgn]; exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hb)
  have hg_pos : 0 < g := by rw [hg_eq]; exact Int.natCast_pos.mpr hg_nat_pos
  have hga : g ∣ a := by
    rw [hg_eq]; exact Int.ofNat_dvd_left.mpr (hgn ▸ Nat.gcd_dvd_left a.natAbs b.natAbs)
  have hgb : g ∣ b := by
    rw [hg_eq]; exact Int.ofNat_dvd_left.mpr (hgn ▸ Nat.gcd_dvd_right a.natAbs b.natAbs)
  have ha_eq : g * (a / g) = a := Int.mul_ediv_cancel' hga
  have hb_eq : g * (b / g) = b := Int.mul_ediv_cancel' hgb
  have hcop : Nat.Coprime (a / g).natAbs (b / g).natAbs := by
    have ha_abs : a.natAbs = gn * (a / g).natAbs := by
      have : a.natAbs = (g * (a / g)).natAbs := by rw [ha_eq]
      rw [this, Int.natAbs_mul, hg_eq, Int.natAbs_natCast, ← hg_eq]
    have hb_abs : b.natAbs = gn * (b / g).natAbs := by
      have : b.natAbs = (g * (b / g)).natAbs := by rw [hb_eq]
      rw [this, Int.natAbs_mul, hg_eq, Int.natAbs_natCast, ← hg_eq]
    have h1 : Nat.gcd (gn * (a / g).natAbs) (gn * (b / g).natAbs) = gn := by
      rw [← ha_abs, ← hb_abs, hgn]
    rw [Nat.gcd_mul_left] at h1
    have hmul1 : gn * Nat.gcd (a / g).natAbs (b / g).natAbs = gn * 1 := by simpa using h1
    exact Nat.eq_of_mul_eq_mul_left hg_nat_pos hmul1
  exact ⟨hg_pos, ha_eq, hb_eq, hcop⟩

/-- Key quadratic cross-term identity `s₁ s₂ + d u₀² w₁ w₂ = -m₀ s₀` derived from the torsor
equations. -/
theorem IsTorsorTuple.cross_eq0 {d : ℤ} {t : RawTorsor} (ht : IsTorsorTuple d t) :
    t.s1 * t.s2 + d * t.u0 ^ 2 * t.w1 * t.w2 = -t.m0 * t.s0 := by
  rcases ht with ⟨_, _, hw1, hw2, _, _, _, _, hsq1, hsq2, hlin0, hlin1, hlin2, _⟩
  have hkey : 2 * t.w1 * t.w2 * (t.s1 * t.s2 + d * t.u0 ^ 2 * t.w1 * t.w2 + t.m0 * t.s0) = 0 := by
    calc 2 * t.w1 * t.w2 * (t.s1 * t.s2 + d * t.u0 ^ 2 * t.w1 * t.w2 + t.m0 * t.s0)
        = (t.w1 * t.s2 + t.w2 * t.s1) ^ 2 - (t.m0 * t.w0) ^ 2
          - t.w1 ^ 2 * (t.s2 ^ 2 - d * t.u0 ^ 2 * t.w2 ^ 2 - t.m0 * t.m1)
          - t.w2 ^ 2 * (t.s1 ^ 2 - d * t.u0 ^ 2 * t.w1 ^ 2 - t.m0 * t.m2)
          - t.m0 * t.w1 * (t.m1 * t.w1 - (t.w0 * t.s2 + t.w2 * t.s0))
          - t.m0 * t.w2 * (t.m2 * t.w2 - (t.w0 * t.s1 + t.w1 * t.s0))
          - t.m0 * t.w0 * (t.w1 * t.s2 + t.w2 * t.s1 - t.m0 * t.w0) := by ring
      _ = 0 := by
        rw [hlin0, hsq2, hsq1, hlin1, hlin2]
        ring
  have h2w : 2 * t.w1 * t.w2 ≠ 0 := by nlinarith
  have hsum := (mul_eq_zero.mp hkey).resolve_left h2w
  linarith

/-- Linear Plücker syzygy `Θ₀ + Θ₁ + Θ₂ = -d Φ` on the integral descent parametrization. -/
theorem IsTorsorTuple.plucker_sum {d : ℤ} {t : RawTorsor} (ht : IsTorsorTuple d t) :
    t.theta0 + t.theta1 + t.theta2 = -d * t.phi := by
  have hcross := ht.cross_eq0
  have hlin0 := ht.2.2.2.2.2.2.2.2.2.2.1
  unfold RawTorsor.theta0 RawTorsor.theta1 RawTorsor.theta2 RawTorsor.phi
  calc t.w0 * t.s1 * t.s2 + t.w1 * t.s0 * t.s2 + t.w2 * t.s0 * t.s1
      = t.w0 * t.s1 * t.s2 + t.s0 * (t.w1 * t.s2 + t.w2 * t.s1) := by ring
    _ = t.w0 * t.s1 * t.s2 + t.s0 * (t.m0 * t.w0) := by rw [hlin0]
    _ = t.w0 * (t.s1 * t.s2 + t.m0 * t.s0) := by ring
    _ = t.w0 * (-d * t.u0 ^ 2 * t.w1 * t.w2) := by
      congr 1
      linarith
    _ = -d * (t.u0 ^ 2 * t.w0 * t.w1 * t.w2) := by ring

/-- Automatic coprimality `gcd(|m₀|, w₁ w₂) = 1` on any torsor tuple. -/
theorem IsTorsorTuple.coprime_m0_w1w2 {d : ℤ} {t : RawTorsor} (ht : IsTorsorTuple d t) :
    Nat.Coprime t.m0.natAbs (t.w1 * t.w2).natAbs := by
  rcases ht with ⟨_, _, _, _, _, _, _, _, _, _, hlin0, _, _, hw01, hw02, hw12, _, hs1, hs2⟩
  have hs1_w1 : Nat.Coprime t.s1.natAbs t.w1.natAbs := by
    rw [Int.natAbs_mul] at hs1
    exact hs1.coprime_dvd_right (Nat.dvd_mul_left _ _)
  have hs2_w2 : Nat.Coprime t.s2.natAbs t.w2.natAbs := by
    rw [Int.natAbs_mul] at hs2
    exact hs2.coprime_dvd_right (Nat.dvd_mul_left _ _)
  have hm0_w1 : Nat.Coprime t.m0.natAbs t.w1.natAbs := by
    refine Nat.coprime_of_dvd' fun p hp hpm0 hpw1 => ?_
    have hdiv_int : (p : ℤ) ∣ t.w2 * t.s1 := by
      have hp_m0 : (p : ℤ) ∣ t.m0 := Int.ofNat_dvd_left.mpr hpm0
      have hp_w1 : (p : ℤ) ∣ t.w1 := Int.ofNat_dvd_left.mpr hpw1
      have : t.w2 * t.s1 = t.m0 * t.w0 - t.w1 * t.s2 := by linarith
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_left hp_m0 _) (dvd_mul_of_dvd_left hp_w1 _)
    have hdiv_nat : p ∣ t.w2.natAbs * t.s1.natAbs := by
      rw [← Int.natAbs_mul]
      exact Int.ofNat_dvd_left.mp hdiv_int
    rcases hp.dvd_mul.mp hdiv_nat with hpw2 | hps1
    · exact hw12.gcd_eq_one ▸ Nat.dvd_gcd hpw1 hpw2
    · exact hs1_w1.symm.gcd_eq_one ▸ Nat.dvd_gcd hpw1 hps1
  have hm0_w2 : Nat.Coprime t.m0.natAbs t.w2.natAbs := by
    refine Nat.coprime_of_dvd' fun p hp hpm0 hpw2 => ?_
    have hdiv_int : (p : ℤ) ∣ t.w1 * t.s2 := by
      have hp_m0 : (p : ℤ) ∣ t.m0 := Int.ofNat_dvd_left.mpr hpm0
      have hp_w2 : (p : ℤ) ∣ t.w2 := Int.ofNat_dvd_left.mpr hpw2
      have : t.w1 * t.s2 = t.m0 * t.w0 - t.w2 * t.s1 := by linarith
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_left hp_m0 _) (dvd_mul_of_dvd_left hp_w2 _)
    have hdiv_nat : p ∣ t.w1.natAbs * t.s2.natAbs := by
      rw [← Int.natAbs_mul]
      exact Int.ofNat_dvd_left.mp hdiv_int
    rcases hp.dvd_mul.mp hdiv_nat with hpw1 | hps2
    · exact hw12.gcd_eq_one ▸ Nat.dvd_gcd hpw1 hpw2
    · exact hs2_w2.symm.gcd_eq_one ▸ Nat.dvd_gcd hpw2 hps2
  rw [Int.natAbs_mul]
  exact hm0_w1.mul_right hm0_w2

/-- `S₃`-invariance of `IsTorsorTuple` under `swap01`. -/
theorem IsTorsorTuple.swap01 {d : ℤ} {t : RawTorsor} (ht : IsTorsorTuple d t) :
    IsTorsorTuple d t.swap01 := by
  rcases ht with ⟨hu0, hw0, hw1, hw2, hm0, hm1, hm2,
    hsq0, hsq1, hsq2, hlin0, hlin1, hlin2, hw01, hw02, hw12, hs0, hs1, hs2⟩
  refine ⟨hu0, hw1, hw0, hw2, hm1, hm0, hm2, ?_, ?_, ?_, ?_, ?_, ?_,
    hw01.symm, hw12, hw02, hs1, hs0, hs2⟩
  · simpa [RawTorsor.swap01] using hsq1
  · simpa [RawTorsor.swap01] using hsq0
  · simpa [RawTorsor.swap01, mul_comm t.m0 t.m1] using hsq2
  · simpa [RawTorsor.swap01] using hlin1
  · simpa [RawTorsor.swap01] using hlin0
  · simpa [RawTorsor.swap01, add_comm (t.w1 * t.s0) (t.w0 * t.s1)] using hlin2

/-- `S₃`-invariance of `IsTorsorTuple` under `swap02`. -/
theorem IsTorsorTuple.swap02 {d : ℤ} {t : RawTorsor} (ht : IsTorsorTuple d t) :
    IsTorsorTuple d t.swap02 := by
  rcases ht with ⟨hu0, hw0, hw1, hw2, hm0, hm1, hm2,
    hsq0, hsq1, hsq2, hlin0, hlin1, hlin2, hw01, hw02, hw12, hs0, hs1, hs2⟩
  refine ⟨hu0, hw2, hw1, hw0, hm2, hm1, hm0, ?_, ?_, ?_, ?_, ?_, ?_,
    hw12.symm, hw02.symm, hw01.symm, hs2, hs1, hs0⟩
  · simpa [RawTorsor.swap02, mul_comm t.m1 t.m0] using hsq2
  · simpa [RawTorsor.swap02, mul_comm t.m2 t.m0] using hsq1
  · simpa [RawTorsor.swap02, mul_comm t.m2 t.m1] using hsq0
  · simpa [RawTorsor.swap02, add_comm (t.w1 * t.s0) (t.w0 * t.s1)] using hlin2
  · simpa [RawTorsor.swap02, add_comm (t.w2 * t.s0) (t.w0 * t.s2)] using hlin1
  · simpa [RawTorsor.swap02, add_comm (t.w2 * t.s1) (t.w1 * t.s2)] using hlin0

lemma RawTorsor.swap01_swap01 (t : RawTorsor) : t.swap01.swap01 = t := by
  cases t; rfl

lemma RawTorsor.swap02_swap02 (t : RawTorsor) : t.swap02.swap02 = t := by
  cases t; rfl

lemma RawTorsor.chamberHeight_swap01 (t : RawTorsor) :
    t.swap01.chamberHeight 1 = t.chamberHeight 0 := by
  unfold RawTorsor.chamberHeight RawTorsor.swap01
    RawTorsor.phi RawTorsor.psi0 RawTorsor.psi1 RawTorsor.psi2
    RawTorsor.theta0 RawTorsor.theta1 RawTorsor.theta2
  have hphi : (t.u0 ^ 2 * t.w1 * t.w0 * t.w2).natAbs = (t.u0 ^ 2 * t.w0 * t.w1 * t.w2).natAbs := by
    congr 1; ring
  have hpsi0 : (t.u0 * t.w0 * t.w2 * t.s1).natAbs = (t.u0 * t.w0 * t.w2 * t.s1).natAbs := rfl
  have hpsi1 : (t.u0 * t.w1 * t.w2 * t.s0).natAbs = (t.u0 * t.w1 * t.w2 * t.s0).natAbs := rfl
  have hpsi2 : (t.u0 * t.w1 * t.w0 * t.s2).natAbs = (t.u0 * t.w0 * t.w1 * t.s2).natAbs := by
    congr 1; ring
  have hth : (t.w2 * t.s1 * t.s0).natAbs = (t.w2 * t.s0 * t.s1).natAbs := by
    congr 1; ring
  simp only [hphi, hpsi2, hth]
  omega

lemma RawTorsor.chamberHeight_swap02 (t : RawTorsor) :
    t.swap02.chamberHeight 2 = t.chamberHeight 0 := by
  unfold RawTorsor.chamberHeight RawTorsor.swap02
    RawTorsor.phi RawTorsor.psi0 RawTorsor.psi1 RawTorsor.psi2
    RawTorsor.theta0 RawTorsor.theta1 RawTorsor.theta2
  have hphi : (t.u0 ^ 2 * t.w2 * t.w1 * t.w0).natAbs = (t.u0 ^ 2 * t.w0 * t.w1 * t.w2).natAbs := by
    congr 1; ring
  have hpsi0 : (t.u0 * t.w1 * t.w0 * t.s2).natAbs = (t.u0 * t.w0 * t.w1 * t.s2).natAbs := by
    congr 1; ring
  have hpsi1 : (t.u0 * t.w2 * t.w0 * t.s1).natAbs = (t.u0 * t.w0 * t.w2 * t.s1).natAbs := by
    congr 1; ring
  have hpsi2 : (t.u0 * t.w2 * t.w1 * t.s0).natAbs = (t.u0 * t.w1 * t.w2 * t.s0).natAbs := by
    congr 1; ring
  have hth0 : (t.w2 * t.s1 * t.s0).natAbs = (t.w2 * t.s0 * t.s1).natAbs := by
    congr 1; ring
  have hth1 : (t.w1 * t.s2 * t.s0).natAbs = (t.w1 * t.s0 * t.s2).natAbs := by
    congr 1; ring
  simp only [hphi, hpsi0, hpsi1, hpsi2, hth0, hth1]
  omega

/-! ### Forward and Inverse Torsor Maps Between `RawTorsor` and `S_d(ℚ)` -/

/-- Inverse torsor projection from `RawTorsor` to `ℤ³ × ℤ²`. -/
def toSurface (t : RawTorsor) : (ℤ × ℤ × ℤ) × (ℤ × ℤ) :=
  ((t.w2 * t.s1, -t.w1 * t.s2, t.u0 * t.w1 * t.w2), (t.u0 * t.w0, -t.s0))

/-- Explicit integral gcd-descent lift from `(x, y) ∈ ℤ³ × ℤ²` to `RawTorsor`. -/
def ofSurface (p : (ℤ × ℤ × ℤ) × (ℤ × ℤ)) : RawTorsor :=
  let x0 := p.1.1
  let x1 := p.1.2.1
  let x2 := p.1.2.2
  let y0 := p.2.1
  let y1 := p.2.2
  let w2 : ℤ := Nat.gcd x0.natAbs x2.natAbs
  let w1 : ℤ := Nat.gcd x1.natAbs x2.natAbs
  let u0 : ℤ := x2 / (w1 * w2)
  let s1 : ℤ := x0 / w2
  let s2 : ℤ := (-x1) / w1
  let w0 : ℤ := y0 / u0
  let s0 : ℤ := -y1
  let m0 : ℤ := (w1 * s2 + w2 * s1) / w0
  let m1 : ℤ := (w0 * s2 + w2 * s0) / w1
  let m2 : ℤ := (w0 * s1 + w1 * s0) / w2
  { u0 := u0, w0 := w0, w1 := w1, w2 := w2,
    m0 := m0, m1 := m1, m2 := m2,
    s0 := s0, s1 := s1, s2 := s2 }

private lemma nat_mul_max (a b c : ℕ) : a * max b c = max (a * b) (a * c) := by
  rcases le_total b c with h | h
  · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_left a h)]
  · rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_left a h)]

private lemma nat_max_mul (a b c : ℕ) : max a b * c = max (a * c) (b * c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_right c h)]
  · rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_right c h)]

lemma biprojHeight_toSurface {t : RawTorsor}
    (hu0 : 0 < t.u0) (hw0 : 0 < t.w0) (hw1 : 0 < t.w1) (hw2 : 0 < t.w2) :
    biprojHeight (toSurface t) = t.chamberHeight 0 := by
  unfold biprojHeight height3 height2 toSurface RawTorsor.chamberHeight
    RawTorsor.phi RawTorsor.psi0 RawTorsor.psi1 RawTorsor.psi2
    RawTorsor.theta1 RawTorsor.theta2
  have h1 : (-t.w1 * t.s2).natAbs = (t.w1 * t.s2).natAbs := by
    rw [neg_mul, Int.natAbs_neg]
  have h2 : (-t.s0).natAbs = t.s0.natAbs := Int.natAbs_neg _
  rw [h1, h2]
  simp only [nat_max_mul, nat_mul_max, ← Int.natAbs_mul]
  have e_phi : (t.u0 * t.w1 * t.w2 * (t.u0 * t.w0)).natAbs =
      (t.u0 ^ 2 * t.w0 * t.w1 * t.w2).natAbs := by congr 1; ring
  have e_psi1 : (t.w2 * t.s1 * (t.u0 * t.w0)).natAbs =
      (t.u0 * t.w0 * t.w2 * t.s1).natAbs := by congr 1; ring
  have e_psi2 : (t.w1 * t.s2 * (t.u0 * t.w0)).natAbs =
      (t.u0 * t.w0 * t.w1 * t.s2).natAbs := by congr 1; ring
  have e_th2 : (t.w2 * t.s1 * t.s0).natAbs = (t.w2 * t.s0 * t.s1).natAbs := by congr 1; ring
  have e_th1 : (t.w1 * t.s2 * t.s0).natAbs = (t.w1 * t.s0 * t.s2).natAbs := by congr 1; ring
  rw [e_phi, e_psi1, e_psi2, e_th2, e_th1]
  have _ := hu0; have _ := hw0; have _ := hw1; have _ := hw2
  omega

theorem toSurface_mem_openPoints {d : ℤ} {B : ℝ} (hd : ¬ IsSquare d)
    {t : RawTorsor} (ht : IsTorsorTuple d t) (hB : (t.chamberHeight 0 : ℝ) ≤ B) :
    toSurface t ∈ openPoints d B := by
  have hcross := ht.cross_eq0
  rcases ht with ⟨hu0, hw0, hw1, hw2, hm0, _, _,
    _, _, _, hlin0, _, _, _, _, hw12, hs0, hs1, hs2⟩
  rw [mem_openPoints]
  have hx_canon : IsCanon3 (toSurface t).1 := by
    refine ⟨?_, Or.inl (by dsimp [toSurface]; positivity)⟩
    unfold IsPrim3 toSurface
    refine Nat.coprime_of_dvd' fun p hp hp1 hp23 => ?_
    have hp2 : p ∣ (-t.w1 * t.s2).natAbs := (Nat.dvd_gcd_iff.mp hp23).1
    have hp3 : p ∣ (t.u0 * t.w1 * t.w2).natAbs := (Nat.dvd_gcd_iff.mp hp23).2
    rw [neg_mul, Int.natAbs_neg, Int.natAbs_mul] at hp2
    rw [Int.natAbs_mul] at hp1
    rw [Int.natAbs_mul, Int.natAbs_mul] at hp3
    rcases hp.dvd_mul.mp hp3 with hpuw1 | hpw2
    · rcases hp.dvd_mul.mp hpuw1 with hpu0 | hpw1
      · rcases hp.dvd_mul.mp hp1 with hpw2 | hps1
        · rcases hp.dvd_mul.mp hp2 with hpw1 | hps2
          · exact hw12.gcd_eq_one ▸ Nat.dvd_gcd hpw1 hpw2
          · have hps2_uw2 : p ∣ (t.u0 * t.w2).natAbs := by
              rw [Int.natAbs_mul]; exact dvd_mul_of_dvd_left hpu0 _
            exact hs2.gcd_eq_one ▸ Nat.dvd_gcd hps2 hps2_uw2
        · have hps1_uw1 : p ∣ (t.u0 * t.w1).natAbs := by
            rw [Int.natAbs_mul]; exact dvd_mul_of_dvd_left hpu0 _
          exact hs1.gcd_eq_one ▸ Nat.dvd_gcd hps1 hps1_uw1
      · rcases hp.dvd_mul.mp hp1 with hpw2 | hps1
        · exact hw12.gcd_eq_one ▸ Nat.dvd_gcd hpw1 hpw2
        · have hps1_uw1 : p ∣ (t.u0 * t.w1).natAbs := by
            rw [Int.natAbs_mul]; exact dvd_mul_of_dvd_right hpw1 _
          exact hs1.gcd_eq_one ▸ Nat.dvd_gcd hps1 hps1_uw1
    · rcases hp.dvd_mul.mp hp2 with hpw1 | hps2
      · exact hw12.gcd_eq_one ▸ Nat.dvd_gcd hpw1 hpw2
      · have hps2_uw2 : p ∣ (t.u0 * t.w2).natAbs := by
          rw [Int.natAbs_mul]; exact dvd_mul_of_dvd_right hpw2 _
        exact hs2.gcd_eq_one ▸ Nat.dvd_gcd hps2 hps2_uw2
  have hy_canon : IsCanon2 (toSurface t).2 := by
    refine ⟨?_, Or.inl (by dsimp [toSurface]; positivity)⟩
    unfold IsPrim2 toSurface
    rw [Int.natAbs_neg]
    exact hs0.symm
  have hsurf : OnSurface d (toSurface t).1 (toSurface t).2 := by
    unfold OnSurface Q0 Q1 toSurface
    calc t.u0 * t.w0 * (t.w2 * t.s1 * (-t.w1 * t.s2) - d * (t.u0 * t.w1 * t.w2) ^ 2) +
          (-t.s0) * (t.u0 * t.w1 * t.w2 * (t.w2 * t.s1 - (-t.w1 * t.s2)))
        = -t.u0 * t.w1 * t.w2 *
            (t.w0 * (t.s1 * t.s2 + d * t.u0 ^ 2 * t.w1 * t.w2) +
              t.s0 * (t.w1 * t.s2 + t.w2 * t.s1)) := by ring
      _ = -t.u0 * t.w1 * t.w2 * (t.w0 * (-t.m0 * t.s0) + t.s0 * (t.m0 * t.w0)) := by
        rw [hcross, hlin0]
      _ = 0 := by ring
  have hoff : OffExceptional d (toSurface t).1 (toSurface t).2 := by
    rw [offLines_iff_pos_coords hd hx_canon hy_canon hsurf]
    unfold toSurface
    refine ⟨by positivity, by positivity, ?_⟩
    intro heq
    have hsum0 : t.w1 * t.s2 + t.w2 * t.s1 = 0 := by linarith
    rw [hlin0] at hsum0
    have hw0_ne : t.w0 ≠ 0 := hw0.ne'
    exact hm0 ((mul_eq_zero.mp hsum0).resolve_right hw0_ne)
  refine ⟨hx_canon, hy_canon, hsurf, hoff, ?_⟩
  rw [biprojHeight_toSurface hu0 hw0 hw1 hw2]
  exact hB

theorem ofSurface_spec {d : ℤ} {B : ℝ} (hd : ¬ IsSquare d)
    {p : (ℤ × ℤ × ℤ) × (ℤ × ℤ)} (hp : p ∈ openPoints d B) :
    IsTorsorTuple d (ofSurface p) ∧
      ((ofSurface p).chamberHeight 0 : ℝ) ≤ B ∧
      toSurface (ofSurface p) = p := by
  rw [mem_openPoints] at hp
  rcases hp with ⟨hx, hy, hsurf, hoff, hB⟩
  rw [offLines_iff_pos_coords hd hx hy hsurf] at hoff
  rcases p with ⟨⟨x0, x1, x2⟩, ⟨y0, y1⟩⟩
  rcases hoff with ⟨hx2_pos, hy0_pos, hx01_ne⟩
  unfold ofSurface
  dsimp only
  set w2 : ℤ := (Nat.gcd x0.natAbs x2.natAbs : ℤ) with hw2_def
  set w1 : ℤ := (Nat.gcd x1.natAbs x2.natAbs : ℤ) with hw1_def
  obtain ⟨hw2_pos, hx0_eq, hx2_w2, hcop_s1_q2⟩ := div_gcd_spec (a := x0) (b := x2) hx2_pos.ne'
  obtain ⟨hw1_pos, hnx1_eq, hx2_w1, hcop_s2_q1⟩ := div_gcd_spec (a := -x1) (b := x2) hx2_pos.ne'
  change 0 < w2 at hw2_pos
  change w2 * (x0 / w2) = x0 at hx0_eq
  change w2 * (x2 / w2) = x2 at hx2_w2
  change Nat.Coprime (x0 / w2).natAbs (x2 / w2).natAbs at hcop_s1_q2
  have hw1_same : (Nat.gcd (-x1).natAbs x2.natAbs : ℤ) = w1 := by
    rw [Int.natAbs_neg]
  change 0 < (Nat.gcd (-x1).natAbs x2.natAbs : ℤ) at hw1_pos
  change (Nat.gcd (-x1).natAbs x2.natAbs : ℤ) * ((-x1) / (Nat.gcd (-x1).natAbs x2.natAbs : ℤ)) = -x1 at hnx1_eq
  change (Nat.gcd (-x1).natAbs x2.natAbs : ℤ) * (x2 / (Nat.gcd (-x1).natAbs x2.natAbs : ℤ)) = x2 at hx2_w1
  change Nat.Coprime ((-x1) / (Nat.gcd (-x1).natAbs x2.natAbs : ℤ)).natAbs
    (x2 / (Nat.gcd (-x1).natAbs x2.natAbs : ℤ)).natAbs at hcop_s2_q1
  rw [hw1_same] at hw1_pos hnx1_eq hx2_w1 hcop_s2_q1
  set s1 : ℤ := x0 / w2
  set s2 : ℤ := (-x1) / w1
  have hx1_eq : -w1 * s2 = x1 := by linarith
  have hw12 : Nat.Coprime w1.natAbs w2.natAbs := by
    have hw1_abs : w1.natAbs = Nat.gcd x1.natAbs x2.natAbs := Int.natAbs_natCast _
    have hw2_abs : w2.natAbs = Nat.gcd x0.natAbs x2.natAbs := Int.natAbs_natCast _
    rw [hw1_abs, hw2_abs]
    refine Nat.coprime_of_dvd' fun q _ hqw1 hqw2 => ?_
    have hq1 : q ∣ x1.natAbs := (Nat.dvd_gcd_iff.mp hqw1).1
    have hq2 : q ∣ x2.natAbs := (Nat.dvd_gcd_iff.mp hqw1).2
    have hq0 : q ∣ x0.natAbs := (Nat.dvd_gcd_iff.mp hqw2).1
    have hprim : Nat.gcd x0.natAbs (Nat.gcd x1.natAbs x2.natAbs) = 1 := hx.1
    exact hprim ▸ Nat.dvd_gcd hq0 (Nat.dvd_gcd hq1 hq2)
  have hw1w2_dvd_x2 : w1 * w2 ∣ x2 := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul]
    exact hw12.mul_dvd_of_dvd_of_dvd
      (Int.natAbs_dvd_natAbs.mpr ⟨x2 / w1, hx2_w1.symm⟩)
      (Int.natAbs_dvd_natAbs.mpr ⟨x2 / w2, hx2_w2.symm⟩)
  set u0 : ℤ := x2 / (w1 * w2)
  have hx2_eq : u0 * w1 * w2 = x2 := by
    have := Int.mul_ediv_cancel' hw1w2_dvd_x2
    linarith
  have hu0_pos : 0 < u0 := by
    have hw12_pos : 0 < w1 * w2 := mul_pos hw1_pos hw2_pos
    nlinarith
  have hq2_eq : x2 / w2 = u0 * w1 := by
    apply mul_left_cancel₀ hw2_pos.ne'
    calc w2 * (x2 / w2) = x2 := hx2_w2
      _ = u0 * w1 * w2 := hx2_eq.symm
      _ = w2 * (u0 * w1) := by ring
  have hq1_eq : x2 / w1 = u0 * w2 := by
    apply mul_left_cancel₀ hw1_pos.ne'
    calc w1 * (x2 / w1) = x2 := hx2_w1
      _ = u0 * w1 * w2 := hx2_eq.symm
      _ = w1 * (u0 * w2) := by ring
  rw [hq2_eq] at hcop_s1_q2
  rw [hq1_eq] at hcop_s2_q1
  have hcop_u0_s1 : Nat.Coprime u0.natAbs s1.natAbs := by
    have h := hcop_s1_q2.symm
    rw [Int.natAbs_mul] at h
    exact h.coprime_dvd_left (Nat.dvd_mul_right _ _)
  have hcop_u0_s2 : Nat.Coprime u0.natAbs s2.natAbs := by
    have h := hcop_s2_q1.symm
    rw [Int.natAbs_mul] at h
    exact h.coprime_dvd_left (Nat.dvd_mul_right _ _)
  have hsurf_red : y0 * (s1 * s2 + d * u0 ^ 2 * w1 * w2) =
      y1 * u0 * (w1 * s2 + w2 * s1) := by
    unfold OnSurface Q0 Q1 at hsurf
    dsimp only at hsurf
    rw [← hx0_eq, ← hx1_eq, ← hx2_eq] at hsurf
    have hprod : w1 * w2 *
        (y0 * (s1 * s2 + d * u0 ^ 2 * w1 * w2) - y1 * u0 * (w1 * s2 + w2 * s1)) = 0 := by
      linarith
    have hw12_ne : w1 * w2 ≠ 0 := (mul_pos hw1_pos hw2_pos).ne'
    have := (mul_eq_zero.mp hprod).resolve_left hw12_ne
    linarith
  have hu0_dvd_y0 : u0 ∣ y0 := by
    have hdvd_prod : u0 ∣ (s1 * s2) * y0 := by
      refine ⟨y1 * (w1 * s2 + w2 * s1) - d * u0 * w1 * w2 * y0, ?_⟩
      linarith
    have hcop_u0_s12 : Nat.Coprime u0.natAbs (s1 * s2).natAbs := by
      rw [Int.natAbs_mul]
      exact hcop_u0_s1.mul_right hcop_u0_s2
    exact int_dvd_of_coprime_mul_left hcop_u0_s12 hdvd_prod
  set w0 : ℤ := y0 / u0
  set s0 : ℤ := -y1
  have hy0_eq : u0 * w0 = y0 := Int.mul_ediv_cancel' hu0_dvd_y0
  have hw0_pos : 0 < w0 := by nlinarith
  have hs0_cop : Nat.Coprime s0.natAbs (u0 * w0).natAbs := by
    have hprim2 : Nat.gcd y0.natAbs y1.natAbs = 1 := hy.1
    rw [hy0_eq, Int.natAbs_neg]
    exact Nat.Coprime.symm hprim2
  have hcop_w0_s0 : Nat.Coprime w0.natAbs s0.natAbs := by
    have h := hs0_cop.symm
    rw [Int.natAbs_mul] at h
    exact h.coprime_dvd_left (Nat.dvd_mul_left _ _)
  have hsurf_w0 : w0 * (s1 * s2 + d * u0 ^ 2 * w1 * w2) = -s0 * (w1 * s2 + w2 * s1) := by
    apply mul_left_cancel₀ hu0_pos.ne'
    calc u0 * (w0 * (s1 * s2 + d * u0 ^ 2 * w1 * w2))
        = (u0 * w0) * (s1 * s2 + d * u0 ^ 2 * w1 * w2) := by ring
      _ = y0 * (s1 * s2 + d * u0 ^ 2 * w1 * w2) := by rw [hy0_eq]
      _ = y1 * u0 * (w1 * s2 + w2 * s1) := hsurf_red
      _ = u0 * (-s0 * (w1 * s2 + w2 * s1)) := by simp [s0]; ring
  have hw0_dvd_lin0 : w0 ∣ w1 * s2 + w2 * s1 := by
    have hdvd : w0 ∣ s0 * (-(w1 * s2 + w2 * s1)) :=
      ⟨s1 * s2 + d * u0 ^ 2 * w1 * w2, by linarith⟩
    have := int_dvd_of_coprime_mul_left hcop_w0_s0 hdvd
    exact dvd_neg.mp this
  set m0 : ℤ := (w1 * s2 + w2 * s1) / w0
  have hlin0 : w1 * s2 + w2 * s1 = m0 * w0 := by
    have := Int.mul_ediv_cancel' hw0_dvd_lin0
    linarith
  have hm0_ne : m0 ≠ 0 := by
    intro hm0_zero
    apply hx01_ne
    have : w2 * s1 - (-w1 * s2) = 0 := by
      calc w2 * s1 - (-w1 * s2) = w1 * s2 + w2 * s1 := by ring
        _ = m0 * w0 := hlin0
        _ = 0 := by simp [hm0_zero]
    linarith
  have hcross0 : s1 * s2 + d * u0 ^ 2 * w1 * w2 = -m0 * s0 := by
    apply mul_left_cancel₀ hw0_pos.ne'
    calc w0 * (s1 * s2 + d * u0 ^ 2 * w1 * w2)
        = -s0 * (w1 * s2 + w2 * s1) := hsurf_w0
      _ = -s0 * (m0 * w0) := by rw [hlin0]
      _ = w0 * (-m0 * s0) := by ring
  have hcop_w1_s1 : Nat.Coprime w1.natAbs s1.natAbs := by
    have h := hcop_s1_q2.symm
    rw [Int.natAbs_mul] at h
    exact h.coprime_dvd_left (Nat.dvd_mul_left _ _)
  have hcop_w2_s2 : Nat.Coprime w2.natAbs s2.natAbs := by
    have h := hcop_s2_q1.symm
    rw [Int.natAbs_mul] at h
    exact h.coprime_dvd_left (Nat.dvd_mul_left _ _)
  have hw1_dvd_lin1 : w1 ∣ w0 * s2 + w2 * s0 := by
    have hdvd : w1 ∣ s1 * (w0 * s2 + w2 * s0) := by
      refine ⟨-(d * u0 ^ 2 * w0 * w2 + s0 * s2), ?_⟩
      calc s1 * (w0 * s2 + w2 * s0)
          = w0 * (s1 * s2 + d * u0 ^ 2 * w1 * w2) - d * u0 ^ 2 * w0 * w1 * w2 +
              s0 * (w1 * s2 + w2 * s1) - w1 * s0 * s2 := by ring
        _ = w0 * (-m0 * s0) - d * u0 ^ 2 * w0 * w1 * w2 +
              s0 * (m0 * w0) - w1 * s0 * s2 := by rw [hcross0, hlin0]
        _ = w1 * (-(d * u0 ^ 2 * w0 * w2 + s0 * s2)) := by ring
    exact int_dvd_of_coprime_mul_left hcop_w1_s1 hdvd
  have hw2_dvd_lin2 : w2 ∣ w0 * s1 + w1 * s0 := by
    have hdvd : w2 ∣ s2 * (w0 * s1 + w1 * s0) := by
      refine ⟨-(d * u0 ^ 2 * w0 * w1 + s0 * s1), ?_⟩
      calc s2 * (w0 * s1 + w1 * s0)
          = w0 * (s1 * s2 + d * u0 ^ 2 * w1 * w2) - d * u0 ^ 2 * w0 * w1 * w2 +
              s0 * (w1 * s2 + w2 * s1) - w2 * s0 * s1 := by ring
        _ = w0 * (-m0 * s0) - d * u0 ^ 2 * w0 * w1 * w2 +
              s0 * (m0 * w0) - w2 * s0 * s1 := by rw [hcross0, hlin0]
        _ = w2 * (-(d * u0 ^ 2 * w0 * w1 + s0 * s1)) := by ring
    exact int_dvd_of_coprime_mul_left hcop_w2_s2 hdvd
  set m1 : ℤ := (w0 * s2 + w2 * s0) / w1
  set m2 : ℤ := (w0 * s1 + w1 * s0) / w2
  have hlin1 : w0 * s2 + w2 * s0 = m1 * w1 := by
    have := Int.mul_ediv_cancel' hw1_dvd_lin1; linarith
  have hlin2 : w0 * s1 + w1 * s0 = m2 * w2 := by
    have := Int.mul_ediv_cancel' hw2_dvd_lin2; linarith
  have hsq1 : s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2 = m0 * m2 := by
    have hprod : w0 * w2 * (s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2 - m0 * m2) = 0 := by
      calc w0 * w2 * (s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2 - m0 * m2)
          = w0 * w2 * s1 ^ 2 - d * u0 ^ 2 * w0 * w1 ^ 2 * w2 - (m0 * w0) * (m2 * w2) := by ring
        _ = w0 * w2 * s1 ^ 2 - d * u0 ^ 2 * w0 * w1 ^ 2 * w2 -
              (w1 * s2 + w2 * s1) * (w0 * s1 + w1 * s0) := by rw [← hlin0, ← hlin2]
        _ = -w1 * (w0 * (s1 * s2 + d * u0 ^ 2 * w1 * w2) +
              s0 * (w1 * s2 + w2 * s1)) := by ring
        _ = -w1 * (w0 * (-m0 * s0) + s0 * (m0 * w0)) := by rw [hcross0, hlin0]
        _ = 0 := by ring
    have hw02_ne : w0 * w2 ≠ 0 := (mul_pos hw0_pos hw2_pos).ne'
    have := (mul_eq_zero.mp hprod).resolve_left hw02_ne
    linarith
  have hsq2 : s2 ^ 2 - d * u0 ^ 2 * w2 ^ 2 = m0 * m1 := by
    have hprod : w0 * w1 * (s2 ^ 2 - d * u0 ^ 2 * w2 ^ 2 - m0 * m1) = 0 := by
      calc w0 * w1 * (s2 ^ 2 - d * u0 ^ 2 * w2 ^ 2 - m0 * m1)
          = w0 * w1 * s2 ^ 2 - d * u0 ^ 2 * w0 * w1 * w2 ^ 2 - (m0 * w0) * (m1 * w1) := by ring
        _ = w0 * w1 * s2 ^ 2 - d * u0 ^ 2 * w0 * w1 * w2 ^ 2 -
              (w1 * s2 + w2 * s1) * (w0 * s2 + w2 * s0) := by rw [← hlin0, ← hlin1]
        _ = -w2 * (w0 * (s1 * s2 + d * u0 ^ 2 * w1 * w2) +
              s0 * (w1 * s2 + w2 * s1)) := by ring
        _ = -w2 * (w0 * (-m0 * s0) + s0 * (m0 * w0)) := by rw [hcross0, hlin0]
        _ = 0 := by ring
    have hw01_ne : w0 * w1 ≠ 0 := (mul_pos hw0_pos hw1_pos).ne'
    have := (mul_eq_zero.mp hprod).resolve_left hw01_ne
    linarith
  have hsq0 : s0 ^ 2 - d * u0 ^ 2 * w0 ^ 2 = m1 * m2 := by
    have hprod : w1 * w2 * (s0 ^ 2 - d * u0 ^ 2 * w0 ^ 2 - m1 * m2) = 0 := by
      calc w1 * w2 * (s0 ^ 2 - d * u0 ^ 2 * w0 ^ 2 - m1 * m2)
          = w1 * w2 * s0 ^ 2 - d * u0 ^ 2 * w0 ^ 2 * w1 * w2 - (m1 * w1) * (m2 * w2) := by ring
        _ = w1 * w2 * s0 ^ 2 - d * u0 ^ 2 * w0 ^ 2 * w1 * w2 -
              (w0 * s2 + w2 * s0) * (w0 * s1 + w1 * s0) := by rw [← hlin1, ← hlin2]
        _ = -w0 * (w0 * (s1 * s2 + d * u0 ^ 2 * w1 * w2) +
              s0 * (w1 * s2 + w2 * s1)) := by ring
        _ = -w0 * (w0 * (-m0 * s0) + s0 * (m0 * w0)) := by rw [hcross0, hlin0]
        _ = 0 := by ring
    have hw12_ne : w1 * w2 ≠ 0 := (mul_pos hw1_pos hw2_pos).ne'
    have := (mul_eq_zero.mp hprod).resolve_left hw12_ne
    linarith
  have hm1_ne : m1 ≠ 0 := by
    intro hm1_zero
    have : s2 ^ 2 = d * (u0 * w2) ^ 2 := by rw [hm1_zero, mul_zero] at hsq2; linarith
    exact hd (isSquare_of_mul_sq_eq_sq (mul_pos hu0_pos hw2_pos).ne' this)
  have hm2_ne : m2 ≠ 0 := by
    intro hm2_zero
    have : s1 ^ 2 = d * (u0 * w1) ^ 2 := by rw [hm2_zero, mul_zero] at hsq1; linarith
    exact hd (isSquare_of_mul_sq_eq_sq (mul_pos hu0_pos hw1_pos).ne' this)
  have hw01 : Nat.Coprime w0.natAbs w1.natAbs := by
    refine Nat.coprime_of_dvd' fun q hq hqw0 hqw1 => ?_
    have hdiv_int : (q : ℤ) ∣ w2 * s1 := by
      have hq_w0 : (q : ℤ) ∣ w0 := Int.ofNat_dvd_left.mpr hqw0
      have hq_w1 : (q : ℤ) ∣ w1 := Int.ofNat_dvd_left.mpr hqw1
      have : w2 * s1 = m0 * w0 - w1 * s2 := by linarith
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right hq_w0 _) (dvd_mul_of_dvd_left hq_w1 _)
    have hdiv_nat : q ∣ w2.natAbs * s1.natAbs := by
      rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hdiv_int
    rcases hq.dvd_mul.mp hdiv_nat with hqw2 | hqs1
    · exact hw12.gcd_eq_one ▸ Nat.dvd_gcd hqw1 hqw2
    · exact hcop_w1_s1.gcd_eq_one ▸ Nat.dvd_gcd hqw1 hqs1
  have hw02 : Nat.Coprime w0.natAbs w2.natAbs := by
    refine Nat.coprime_of_dvd' fun q hq hqw0 hqw2 => ?_
    have hdiv_int : (q : ℤ) ∣ w1 * s2 := by
      have hq_w0 : (q : ℤ) ∣ w0 := Int.ofNat_dvd_left.mpr hqw0
      have hq_w2 : (q : ℤ) ∣ w2 := Int.ofNat_dvd_left.mpr hqw2
      have : w1 * s2 = m0 * w0 - w2 * s1 := by linarith
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right hq_w0 _) (dvd_mul_of_dvd_left hq_w2 _)
    have hdiv_nat : q ∣ w1.natAbs * s2.natAbs := by
      rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hdiv_int
    rcases hq.dvd_mul.mp hdiv_nat with hqw1 | hqs2
    · exact hw12.gcd_eq_one ▸ Nat.dvd_gcd hqw1 hqw2
    · exact hcop_w2_s2.gcd_eq_one ▸ Nat.dvd_gcd hqw2 hqs2
  let res : RawTorsor := RawTorsor.mk u0 w0 w1 w2 m0 m1 m2 s0 s1 s2
  have hret : toSurface res = ((x0, x1, x2), (y0, y1)) := by
    unfold toSurface
    dsimp only [res]
    rw [hx0_eq, hx1_eq, hx2_eq, hy0_eq]
    simp [s0]
  have ht : IsTorsorTuple d res :=
    ⟨hu0_pos, hw0_pos, hw1_pos, hw2_pos, hm0_ne, hm1_ne, hm2_ne,
      hsq0, hsq1, hsq2, hlin0, hlin1, hlin2,
      hw01, hw02, hw12, hs0_cop, hcop_s1_q2, hcop_s2_q1⟩
  refine ⟨ht, ?_, hret⟩
  have hb_eq := biprojHeight_toSurface (t := res) hu0_pos hw0_pos hw1_pos hw2_pos
  rw [hret] at hb_eq
  rw [← hb_eq]
  exact hB

theorem ofSurface_toSurface {d : ℤ} {t : RawTorsor} (ht : IsTorsorTuple d t) :
    ofSurface (toSurface t) = t := by
  rcases ht with ⟨hu0, hw0, hw1, hw2, _, _, _,
    _, _, _, hlin0, hlin1, hlin2, _, _, _, _, hs1, hs2⟩
  unfold ofSurface toSurface
  dsimp only
  have hgcd_w2 : (Nat.gcd (t.w2 * t.s1).natAbs (t.u0 * t.w1 * t.w2).natAbs : ℤ) = t.w2 := by
    have h1 : (t.w2 * t.s1).natAbs = t.w2.natAbs * t.s1.natAbs := Int.natAbs_mul _ _
    have h2 : (t.u0 * t.w1 * t.w2).natAbs = t.w2.natAbs * (t.u0 * t.w1).natAbs := by
      have : t.u0 * t.w1 * t.w2 = t.w2 * (t.u0 * t.w1) := by ring
      rw [this, Int.natAbs_mul]
    rw [h1, h2, Nat.gcd_mul_left, hs1.gcd_eq_one, mul_one, Int.natAbs_of_nonneg hw2.le]
  have hgcd_w1 : (Nat.gcd (-t.w1 * t.s2).natAbs (t.u0 * t.w1 * t.w2).natAbs : ℤ) = t.w1 := by
    have h1 : (-t.w1 * t.s2).natAbs = t.w1.natAbs * t.s2.natAbs := by
      rw [neg_mul, Int.natAbs_neg, Int.natAbs_mul]
    have h2 : (t.u0 * t.w1 * t.w2).natAbs = t.w1.natAbs * (t.u0 * t.w2).natAbs := by
      have : t.u0 * t.w1 * t.w2 = t.w1 * (t.u0 * t.w2) := by ring
      rw [this, Int.natAbs_mul]
    rw [h1, h2, Nat.gcd_mul_left, hs2.gcd_eq_one, mul_one, Int.natAbs_of_nonneg hw1.le]
  rw [hgcd_w2, hgcd_w1]
  have hu0_div : t.u0 * t.w1 * t.w2 / (t.w1 * t.w2) = t.u0 := by
    have : t.u0 * t.w1 * t.w2 = t.u0 * (t.w1 * t.w2) := by ring
    rw [this]
    exact Int.mul_ediv_cancel _ (mul_pos hw1 hw2).ne'
  have hs1_div : t.w2 * t.s1 / t.w2 = t.s1 := by
    rw [mul_comm]; exact Int.mul_ediv_cancel _ hw2.ne'
  have hs2_div : -(-t.w1 * t.s2) / t.w1 = t.s2 := by
    have : -(-t.w1 * t.s2) = t.s2 * t.w1 := by ring
    rw [this]; exact Int.mul_ediv_cancel _ hw1.ne'
  rw [hu0_div, hs1_div, hs2_div]
  have hw0_div : t.u0 * t.w0 / t.u0 = t.w0 := by
    rw [mul_comm]; exact Int.mul_ediv_cancel _ hu0.ne'
  have hs0_neg : - -t.s0 = t.s0 := neg_neg _
  rw [hw0_div, hs0_neg]
  have hm0_div : (t.w1 * t.s2 + t.w2 * t.s1) / t.w0 = t.m0 := by
    rw [hlin0]; exact Int.mul_ediv_cancel _ hw0.ne'
  have hm1_div : (t.w0 * t.s2 + t.w2 * t.s0) / t.w1 = t.m1 := by
    rw [hlin1]; exact Int.mul_ediv_cancel _ hw1.ne'
  have hm2_div : (t.w0 * t.s1 + t.w1 * t.s0) / t.w2 = t.m2 := by
    rw [hlin2]; exact Int.mul_ediv_cancel _ hw2.ne'
  rw [hm0_div, hm1_div, hm2_div]

/-! ### Finite Torsor Search Box, Bijection with `openPoints`, and Three-Chamber Partition -/

/-- Enclosing finite search set of `RawTorsor` records of any chamber height `≤ B`:
since `m₀, m₁, m₂` are uniquely determined by `(w₀, w₁, w₂, s₀, s₁, s₂)` via the three linear
equations, we image `[1, N]⁴ × [-N, N]³` for `N = ⌊max 0 B⌋₊`. -/
def torsorSearchBox (B : ℝ) : Finset RawTorsor :=
  let N : ℤ := Nat.floor (max 0 B)
  let Ip : Finset ℤ := Finset.Icc 1 N
  let Is : Finset ℤ := Finset.Icc (-N) N
  (((Ip ×ˢ (Ip ×ˢ (Ip ×ˢ Ip))) ×ˢ (Is ×ˢ (Is ×ˢ Is)))).image fun q =>
    let u0 := q.1.1
    let w0 := q.1.2.1
    let w1 := q.1.2.2.1
    let w2 := q.1.2.2.2
    let s0 := q.2.1
    let s1 := q.2.2.1
    let s2 := q.2.2.2
    { u0 := u0, w0 := w0, w1 := w1, w2 := w2,
      m0 := (w1 * s2 + w2 * s1) / w0,
      m1 := (w0 * s2 + w2 * s0) / w1,
      m2 := (w0 * s1 + w1 * s0) / w2,
      s0 := s0, s1 := s1, s2 := s2 }

lemma mem_torsorSearchBox {d : ℤ} {B : ℝ} {k : Fin 3} {t : RawTorsor}
    (ht : IsTorsorTuple d t) (hB : (t.chamberHeight k : ℝ) ≤ B) :
    t ∈ torsorSearchBox B := by
  rcases ht with ⟨hu0, hw0, hw1, hw2, _, _, _, _, _, _, hlin0, hlin1, hlin2, _⟩
  have hB_nn : 0 ≤ B := le_trans (Nat.cast_nonneg _) hB
  have hmaxB : max 0 B = B := max_eq_right hB_nn
  unfold torsorSearchBox
  dsimp only
  generalize hN_def : Nat.floor (max 0 B) = N
  have hH_le : t.chamberHeight k ≤ N := by
    rw [← hN_def, hmaxB]; exact Nat.le_floor hB
  have hbase_le : max t.phi.natAbs (max t.psi0.natAbs (max t.psi1.natAbs t.psi2.natAbs)) ≤ N := by
    fin_cases k <;>
    · unfold RawTorsor.chamberHeight at hH_le
      exact le_trans (le_max_left _ _) hH_le
  have hphi_le : t.phi.natAbs ≤ N := le_trans (le_max_left _ _) hbase_le
  have hpsi_le : max t.psi0.natAbs (max t.psi1.natAbs t.psi2.natAbs) ≤ N :=
    le_trans (le_max_right _ _) hbase_le
  have hpsi0_le : t.psi0.natAbs ≤ N := le_trans (le_max_left _ _) hpsi_le
  have hpsi12_le : max t.psi1.natAbs t.psi2.natAbs ≤ N := le_trans (le_max_right _ _) hpsi_le
  have hpsi1_le : t.psi1.natAbs ≤ N := le_trans (le_max_left _ _) hpsi12_le
  have hpsi2_le : t.psi2.natAbs ≤ N := le_trans (le_max_right _ _) hpsi12_le
  have hphi_int : t.u0 ^ 2 * t.w0 * t.w1 * t.w2 ≤ (N : ℤ) := by
    have hpos : 0 ≤ t.u0 ^ 2 * t.w0 * t.w1 * t.w2 := by positivity
    have h1 : (t.phi.natAbs : ℤ) ≤ (N : ℤ) := Int.ofNat_le.mpr hphi_le
    unfold RawTorsor.phi at h1
    rwa [Int.natAbs_of_nonneg hpos] at h1
  have hu0_1 : 1 ≤ t.u0 := by omega
  have hw0_1 : 1 ≤ t.w0 := by omega
  have hw1_1 : 1 ≤ t.w1 := by omega
  have hw2_1 : 1 ≤ t.w2 := by omega
  have hu2_ge : t.u0 ≤ t.u0 ^ 2 := by
    calc t.u0 = t.u0 * 1 := (mul_one _).symm
      _ ≤ t.u0 * t.u0 := Int.mul_le_mul_of_nonneg_left hu0_1 hu0.le
      _ = t.u0 ^ 2 := (sq _).symm
  have hu2_1 : 1 ≤ t.u0 ^ 2 := le_trans hu0_1 hu2_ge
  have hu0_N : t.u0 ≤ (N : ℤ) := by
    have h1 : 1 ≤ t.w0 * t.w1 * t.w2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hw0_1 hw1_1) hw2_1
    have h2 : t.u0 ^ 2 ≤ t.u0 ^ 2 * (t.w0 * t.w1 * t.w2) :=
      le_mul_of_one_le_right (by positivity) h1
    have h3 : t.u0 ^ 2 * (t.w0 * t.w1 * t.w2) = t.u0 ^ 2 * t.w0 * t.w1 * t.w2 := by ring
    linarith
  have hw0_N : t.w0 ≤ (N : ℤ) := by
    have h1 : 1 ≤ t.u0 ^ 2 * (t.w1 * t.w2) :=
      one_le_mul_of_one_le_of_one_le hu2_1 (one_le_mul_of_one_le_of_one_le hw1_1 hw2_1)
    have h2 : t.w0 ≤ t.w0 * (t.u0 ^ 2 * (t.w1 * t.w2)) :=
      le_mul_of_one_le_right hw0.le h1
    have h3 : t.w0 * (t.u0 ^ 2 * (t.w1 * t.w2)) = t.u0 ^ 2 * t.w0 * t.w1 * t.w2 := by ring
    linarith
  have hw1_N : t.w1 ≤ (N : ℤ) := by
    have h1 : 1 ≤ t.u0 ^ 2 * (t.w0 * t.w2) :=
      one_le_mul_of_one_le_of_one_le hu2_1 (one_le_mul_of_one_le_of_one_le hw0_1 hw2_1)
    have h2 : t.w1 ≤ t.w1 * (t.u0 ^ 2 * (t.w0 * t.w2)) :=
      le_mul_of_one_le_right hw1.le h1
    have h3 : t.w1 * (t.u0 ^ 2 * (t.w0 * t.w2)) = t.u0 ^ 2 * t.w0 * t.w1 * t.w2 := by ring
    linarith
  have hw2_N : t.w2 ≤ (N : ℤ) := by
    have h1 : 1 ≤ t.u0 ^ 2 * (t.w0 * t.w1) :=
      one_le_mul_of_one_le_of_one_le hu2_1 (one_le_mul_of_one_le_of_one_le hw0_1 hw1_1)
    have h2 : t.w2 ≤ t.w2 * (t.u0 ^ 2 * (t.w0 * t.w1)) :=
      le_mul_of_one_le_right hw2.le h1
    have h3 : t.w2 * (t.u0 ^ 2 * (t.w0 * t.w1)) = t.u0 ^ 2 * t.w0 * t.w1 * t.w2 := by ring
    linarith
  have hs0_N : t.s0.natAbs ≤ N := by
    unfold RawTorsor.psi0 at hpsi0_le
    rw [Int.natAbs_mul] at hpsi0_le
    have hpos : 0 < (t.u0 * t.w1 * t.w2).natAbs := Int.natAbs_pos.mpr (by positivity)
    exact le_trans (Nat.le_mul_of_pos_left _ hpos) hpsi0_le
  have hs1_N : t.s1.natAbs ≤ N := by
    unfold RawTorsor.psi1 at hpsi1_le
    rw [Int.natAbs_mul] at hpsi1_le
    have hpos : 0 < (t.u0 * t.w0 * t.w2).natAbs := Int.natAbs_pos.mpr (by positivity)
    exact le_trans (Nat.le_mul_of_pos_left _ hpos) hpsi1_le
  have hs2_N : t.s2.natAbs ≤ N := by
    unfold RawTorsor.psi2 at hpsi2_le
    rw [Int.natAbs_mul] at hpsi2_le
    have hpos : 0 < (t.u0 * t.w0 * t.w1).natAbs := Int.natAbs_pos.mpr (by positivity)
    exact le_trans (Nat.le_mul_of_pos_left _ hpos) hpsi2_le
  rw [mem_image]
  refine ⟨((t.u0, (t.w0, (t.w1, t.w2))), (t.s0, (t.s1, t.s2))), ?_, ?_⟩
  · simp only [mem_product, mem_Icc]
    refine ⟨⟨⟨by omega, hu0_N⟩, ⟨by omega, hw0_N⟩, ⟨by omega, hw1_N⟩, ⟨by omega, hw2_N⟩⟩,
      ⟨by omega, by omega, by omega⟩⟩
  · dsimp only
    have hm0_div : (t.w1 * t.s2 + t.w2 * t.s1) / t.w0 = t.m0 := by
      rw [hlin0]; exact Int.mul_ediv_cancel _ hw0.ne'
    have hm1_div : (t.w0 * t.s2 + t.w2 * t.s0) / t.w1 = t.m1 := by
      rw [hlin1]; exact Int.mul_ediv_cancel _ hw1.ne'
    have hm2_div : (t.w0 * t.s1 + t.w1 * t.s0) / t.w2 = t.m2 := by
      rw [hlin2]; exact Int.mul_ediv_cancel _ hw2.ne'
    rw [hm0_div, hm1_div, hm2_div]

/-- Integral descent tuples of anticanonical height `chamberHeight 0 t ≤ B`. -/
def torsorPoints (d : ℤ) (B : ℝ) : Finset RawTorsor :=
  (torsorSearchBox B).filter fun t =>
    IsTorsorTuple d t ∧ (t.chamberHeight 0 : ℝ) ≤ B

theorem mem_torsorPoints {d : ℤ} {B : ℝ} {t : RawTorsor} :
    t ∈ torsorPoints d B ↔ IsTorsorTuple d t ∧ (t.chamberHeight 0 : ℝ) ≤ B := by
  unfold torsorPoints
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_torsorSearchBox h.1 h.2, h⟩⟩

/-- Exact cardinality bijection between `openPoints d B` and `torsorPoints d B`. -/
theorem card_openPoints_eq_card_torsorPoints {d : ℤ} (hd : ¬ IsSquare d) (B : ℝ) :
    #(openPoints d B) = #(torsorPoints d B) := by
  refine Finset.card_bij (fun p _ => ofSurface p) ?_ ?_ ?_
  · intro p hp
    rw [mem_torsorPoints]
    obtain ⟨ht, hB, _⟩ := ofSurface_spec hd hp
    exact ⟨ht, hB⟩
  · intro p1 hp1 p2 hp2 heq
    obtain ⟨_, _, h1⟩ := ofSurface_spec hd hp1
    obtain ⟨_, _, h2⟩ := ofSurface_spec hd hp2
    rw [← h1, ← h2, heq]
  · intro t ht
    rw [mem_torsorPoints] at ht
    refine ⟨toSurface t, toSurface_mem_openPoints hd ht.1 ht.2, ofSurface_toSurface ht.1⟩

/-- Ordering predicate selecting the minimal blow-down invariant `P₀` in chamber `k ∈ Fin 3`
(with strict tie-breaking after `swap01` and `swap02`). -/
def InChamberOrder (k : Fin 3) (t : RawTorsor) : Prop :=
  match k with
  | ⟨0, _⟩ => t.P0 ≤ t.P1 ∧ t.P0 ≤ t.P2
  | ⟨1, _⟩ => t.P0 < t.P1 ∧ t.P0 ≤ t.P2
  | ⟨2, _⟩ => t.P0 < t.P1 ∧ t.P0 < t.P2

/-- Normalized integral descent tuples in Weyl chamber `k ∈ Fin 3`. -/
def chamberPoints (d : ℤ) (B : ℝ) (k : Fin 3) : Finset RawTorsor :=
  (torsorSearchBox B).filter fun t =>
    IsTorsorTuple d t ∧ InChamberOrder k t ∧ (t.chamberHeight k : ℝ) ≤ B

theorem mem_chamberPoints {d : ℤ} {B : ℝ} {k : Fin 3} {t : RawTorsor} :
    t ∈ chamberPoints d B k ↔
      IsTorsorTuple d t ∧ InChamberOrder k t ∧ (t.chamberHeight k : ℝ) ≤ B := by
  unfold chamberPoints
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_torsorSearchBox h.1 h.2.2, h⟩⟩

/-- Exact three-chamber Weyl partition of `openPoints d B`. -/
theorem card_openPoints_eq_sum_chambers {d : ℤ} (hd : ¬ IsSquare d) (B : ℝ) :
    #(openPoints d B) =
      #(chamberPoints d B 0) + #(chamberPoints d B 1) + #(chamberPoints d B 2) := by
  rw [card_openPoints_eq_card_torsorPoints hd B]
  set S := torsorPoints d B
  set S0 := S.filter fun t => t.P0 ≤ t.P1 ∧ t.P0 ≤ t.P2
  set S1 := S.filter fun t => t.P1 < t.P0 ∧ t.P1 ≤ t.P2
  set S2 := S.filter fun t => t.P2 < t.P0 ∧ t.P2 < t.P1
  have hpart1 : S = (S0 ∪ S1) ∪ S2 := by
    ext t
    simp only [S0, S1, S2, mem_union, mem_filter]
    constructor
    · intro ht
      by_cases h0 : t.P0 ≤ t.P1 ∧ t.P0 ≤ t.P2
      · exact Or.inl (Or.inl ⟨ht, h0⟩)
      · by_cases h1 : t.P1 < t.P0 ∧ t.P1 ≤ t.P2
        · exact Or.inl (Or.inr ⟨ht, h1⟩)
        · exact Or.inr ⟨ht, by omega⟩
    · rintro ((⟨ht, _⟩ | ⟨ht, _⟩) | ⟨ht, _⟩) <;> exact ht
  have hdisj01 : Disjoint S0 S1 := by
    rw [disjoint_left]
    intro t h0 h1
    simp only [S0, S1, mem_filter] at h0 h1
    omega
  have hdisj01_2 : Disjoint (S0 ∪ S1) S2 := by
    rw [disjoint_left]
    intro t h01 h2
    simp only [S0, S1, S2, mem_union, mem_filter] at h01 h2
    rcases h01 with h0 | h1 <;> omega
  have hcard_split : #S = #S0 + #S1 + #S2 := by
    rw [hpart1, card_union_of_disjoint hdisj01_2, card_union_of_disjoint hdisj01]
  rw [hcard_split]
  have h0_eq : S0 = chamberPoints d B 0 := by
    ext t
    simp only [S0, S, mem_filter, mem_torsorPoints, mem_chamberPoints, InChamberOrder]
    tauto
  have h1_eq : #S1 = #(chamberPoints d B 1) := by
    refine Finset.card_bij (fun t _ => t.swap01) ?_ ?_ ?_
    · intro t ht
      simp only [S1, S, mem_filter, mem_torsorPoints] at ht
      rcases ht with ⟨⟨ht_tup, hB⟩, h10, h12⟩
      rw [mem_chamberPoints]
      refine ⟨ht_tup.swap01, ?_, ?_⟩
      · unfold InChamberOrder RawTorsor.P0 RawTorsor.P1 RawTorsor.P2 RawTorsor.swap01 at *
        have hp2 : (t.w1 * t.w0 * t.m2).natAbs = (t.w0 * t.w1 * t.m2).natAbs := by congr 1; ring
        rw [hp2]
        exact ⟨h10, h12⟩
      · rw [t.chamberHeight_swap01]; exact hB
    · intro t1 _ t2 _ heq
      have := congr_arg RawTorsor.swap01 heq
      simpa [RawTorsor.swap01_swap01] using this
    · intro t ht
      rw [mem_chamberPoints] at ht
      rcases ht with ⟨ht_tup, hord, hB⟩
      refine ⟨t.swap01, ?_, t.swap01_swap01⟩
      simp only [S1, S, mem_filter, mem_torsorPoints]
      simp only [InChamberOrder, RawTorsor.P0, RawTorsor.P1, RawTorsor.P2] at hord
      have hp2 : (t.w1 * t.w0 * t.m2).natAbs = (t.w0 * t.w1 * t.m2).natAbs := by congr 1; ring
      have hswapH := t.swap01.chamberHeight_swap01
      rw [t.swap01_swap01] at hswapH
      refine ⟨⟨ht_tup.swap01, by rwa [← hswapH]⟩, ?_, ?_⟩
      · simpa [RawTorsor.P0, RawTorsor.P1, RawTorsor.swap01] using hord.1
      · simp only [RawTorsor.P1, RawTorsor.P2, RawTorsor.swap01]
        rw [hp2]; exact hord.2
  have h2_eq : #S2 = #(chamberPoints d B 2) := by
    refine Finset.card_bij (fun t _ => t.swap02) ?_ ?_ ?_
    · intro t ht
      simp only [S2, S, mem_filter, mem_torsorPoints] at ht
      rcases ht with ⟨⟨ht_tup, hB⟩, h20, h21⟩
      rw [mem_chamberPoints]
      refine ⟨ht_tup.swap02, ?_, ?_⟩
      · unfold InChamberOrder RawTorsor.P0 RawTorsor.P1 RawTorsor.P2 RawTorsor.swap02 at *
        have hp0 : (t.w1 * t.w0 * t.m2).natAbs = (t.w0 * t.w1 * t.m2).natAbs := by congr 1; ring
        have hp1 : (t.w2 * t.w0 * t.m1).natAbs = (t.w0 * t.w2 * t.m1).natAbs := by congr 1; ring
        have hp2 : (t.w2 * t.w1 * t.m0).natAbs = (t.w1 * t.w2 * t.m0).natAbs := by congr 1; ring
        rw [hp0, hp1, hp2]
        exact ⟨h21, h20⟩
      · rw [t.chamberHeight_swap02]; exact hB
    · intro t1 _ t2 _ heq
      have := congr_arg RawTorsor.swap02 heq
      simpa [RawTorsor.swap02_swap02] using this
    · intro t ht
      rw [mem_chamberPoints] at ht
      rcases ht with ⟨ht_tup, hord, hB⟩
      refine ⟨t.swap02, ?_, t.swap02_swap02⟩
      simp only [S2, S, mem_filter, mem_torsorPoints]
      simp only [InChamberOrder, RawTorsor.P0, RawTorsor.P1, RawTorsor.P2] at hord
      have hp0 : (t.w1 * t.w0 * t.m2).natAbs = (t.w0 * t.w1 * t.m2).natAbs := by congr 1; ring
      have hp1 : (t.w2 * t.w0 * t.m1).natAbs = (t.w0 * t.w2 * t.m1).natAbs := by congr 1; ring
      have hp2 : (t.w2 * t.w1 * t.m0).natAbs = (t.w1 * t.w2 * t.m0).natAbs := by congr 1; ring
      have hswapH := t.swap02.chamberHeight_swap02
      rw [t.swap02_swap02] at hswapH
      refine ⟨⟨ht_tup.swap02, by rwa [← hswapH]⟩, ?_, ?_⟩
      · simp only [RawTorsor.P0, RawTorsor.P2, RawTorsor.swap02]
        rw [hp2, hp0]; exact hord.2
      · simp only [RawTorsor.P1, RawTorsor.P2, RawTorsor.swap02]
        rw [hp2, hp1]; exact hord.1
  rw [h0_eq, h1_eq, h2_eq]

/-! ### Fiberwise Reconstruction from Outer `(w₁, w₂, m₀)` and Inner `(u₀, s₁, s₂)` -/

/-- Valid outer exceptional-divisor triples `(w₁, w₂, m₀)`. -/
def IsOuterTriple (w1 w2 m0 : ℤ) : Prop :=
  0 < w1 ∧ 0 < w2 ∧ m0 ≠ 0 ∧
  Nat.Coprime w1.natAbs w2.natAbs ∧
  Nat.Coprime m0.natAbs (w1 * w2).natAbs

/-- Valid inner 3D congruence triples `(u₀, s₁, s₂)` above a fixed outer triple `(w₁, w₂, m₀)`. -/
def IsInnerTriple (d w1 w2 m0 u0 s1 s2 : ℤ) : Prop :=
  0 < u0 ∧
  m0 ∣ (w1 * s2 + w2 * s1) ∧
  0 < (w1 * s2 + w2 * s1) / m0 ∧
  m0 ∣ (s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2) ∧
  Nat.Coprime s1.natAbs (u0 * w1).natAbs ∧
  Nat.Coprime s2.natAbs (u0 * w2).natAbs ∧
  Nat.Coprime ((-(s1 * s2 + d * u0 ^ 2 * w1 * w2)) / m0).natAbs
    ((w1 * s2 + w2 * s1) / m0).natAbs

/-- Unique torsor tuple reconstructed from `(w₁, w₂, m₀)` and `(u₀, s₁, s₂)`. -/
def extendInner (d w1 w2 m0 u0 s1 s2 : ℤ) : RawTorsor :=
  { u0 := u0
    w0 := (w1 * s2 + w2 * s1) / m0
    w1 := w1
    w2 := w2
    m0 := m0
    m1 := (s2 ^ 2 - d * u0 ^ 2 * w2 ^ 2) / m0
    m2 := (s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2) / m0
    s0 := (-(s1 * s2 + d * u0 ^ 2 * w1 * w2)) / m0
    s1 := s1
    s2 := s2 }

theorem IsTorsorTuple.outer_and_inner {d : ℤ} {t : RawTorsor} (ht : IsTorsorTuple d t) :
    IsOuterTriple t.w1 t.w2 t.m0 ∧
      IsInnerTriple d t.w1 t.w2 t.m0 t.u0 t.s1 t.s2 ∧
      extendInner d t.w1 t.w2 t.m0 t.u0 t.s1 t.s2 = t := by
  have hcross := ht.cross_eq0
  have hcop_m0 := ht.coprime_m0_w1w2
  rcases ht with ⟨hu0, hw0, hw1, hw2, hm0, _, _,
    _, hsq1, hsq2, hlin0, _, _, _, _, hw12, hs0, hs1, hs2⟩
  have hw0_div : (t.w1 * t.s2 + t.w2 * t.s1) / t.m0 = t.w0 := by
    rw [hlin0, mul_comm]; exact Int.mul_ediv_cancel _ hm0
  have hm2_div : (t.s1 ^ 2 - d * t.u0 ^ 2 * t.w1 ^ 2) / t.m0 = t.m2 := by
    rw [hsq1, mul_comm]; exact Int.mul_ediv_cancel _ hm0
  have hm1_div : (t.s2 ^ 2 - d * t.u0 ^ 2 * t.w2 ^ 2) / t.m0 = t.m1 := by
    rw [hsq2, mul_comm]; exact Int.mul_ediv_cancel _ hm0
  have hs0_div : (-(t.s1 * t.s2 + d * t.u0 ^ 2 * t.w1 * t.w2)) / t.m0 = t.s0 := by
    have : -(t.s1 * t.s2 + d * t.u0 ^ 2 * t.w1 * t.w2) = t.s0 * t.m0 := by linarith
    rw [this]; exact Int.mul_ediv_cancel _ hm0
  have hs0_w0 : Nat.Coprime t.s0.natAbs t.w0.natAbs := by
    rw [Int.natAbs_mul] at hs0
    exact hs0.coprime_dvd_right (Nat.dvd_mul_left _ _)
  refine ⟨⟨hw1, hw2, hm0, hw12, hcop_m0⟩,
    ⟨hu0, ⟨t.w0, hlin0⟩, ?_, ⟨t.m2, hsq1⟩, hs1, hs2, ?_⟩, ?_⟩
  · rwa [hw0_div]
  · rwa [hs0_div, hw0_div]
  · unfold extendInner
    rw [hw0_div, hm1_div, hm2_div, hs0_div]

theorem isTorsorTuple_extendInner {d w1 w2 m0 u0 s1 s2 : ℤ}
    (hd : ¬ IsSquare d)
    (hout : IsOuterTriple w1 w2 m0)
    (hin : IsInnerTriple d w1 w2 m0 u0 s1 s2) :
    IsTorsorTuple d (extendInner d w1 w2 m0 u0 s1 s2) := by
  rcases hout with ⟨hw1, hw2, hm0, hw12, hm0_w12⟩
  rcases hin with ⟨hu0, hdvd_lin0, hw0_pos, hdvd_sq1, hs1, hs2, hs0_w0⟩
  set w0 : ℤ := (w1 * s2 + w2 * s1) / m0
  set m2 : ℤ := (s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2) / m0
  have hlin0 : w1 * s2 + w2 * s1 = m0 * w0 := (Int.mul_ediv_cancel' hdvd_lin0).symm
  have hsq1 : s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2 = m0 * m2 := (Int.mul_ediv_cancel' hdvd_sq1).symm
  have hm0_w1 : Nat.Coprime m0.natAbs w1.natAbs := by
    rw [Int.natAbs_mul] at hm0_w12
    exact hm0_w12.coprime_dvd_right (Nat.dvd_mul_right _ _)
  have hm0_w2 : Nat.Coprime m0.natAbs w2.natAbs := by
    rw [Int.natAbs_mul] at hm0_w12
    exact hm0_w12.coprime_dvd_right (Nat.dvd_mul_left _ _)
  have hdvd_sq2 : m0 ∣ (s2 ^ 2 - d * u0 ^ 2 * w2 ^ 2) := by
    have hdvd_w1sq : m0 ∣ w1 ^ 2 * (s2 ^ 2 - d * u0 ^ 2 * w2 ^ 2) := by
      refine ⟨w0 * (m0 * w0 - 2 * w2 * s1) + w2 ^ 2 * m2, ?_⟩
      calc w1 ^ 2 * (s2 ^ 2 - d * u0 ^ 2 * w2 ^ 2)
          = (w1 * s2 + w2 * s1) * (w1 * s2 + w2 * s1 - 2 * w2 * s1) +
              w2 ^ 2 * (s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2) := by ring
        _ = (m0 * w0) * (m0 * w0 - 2 * w2 * s1) + w2 ^ 2 * (m0 * m2) := by rw [hlin0, hsq1]
        _ = m0 * (w0 * (m0 * w0 - 2 * w2 * s1) + w2 ^ 2 * m2) := by ring
    have hcop_sq : Nat.Coprime m0.natAbs (w1 ^ 2).natAbs := by
      rw [Int.natAbs_pow]; exact hm0_w1.pow_right 2
    exact int_dvd_of_coprime_mul_left hcop_sq hdvd_w1sq
  set m1 : ℤ := (s2 ^ 2 - d * u0 ^ 2 * w2 ^ 2) / m0
  have hsq2 : s2 ^ 2 - d * u0 ^ 2 * w2 ^ 2 = m0 * m1 := (Int.mul_ediv_cancel' hdvd_sq2).symm
  have hdvd_cross0 : m0 ∣ -(s1 * s2 + d * u0 ^ 2 * w1 * w2) := by
    have hdvd_w1 : m0 ∣ w1 * (-(s1 * s2 + d * u0 ^ 2 * w1 * w2)) := by
      refine ⟨w2 * m2 - w0 * s1, ?_⟩
      calc w1 * (-(s1 * s2 + d * u0 ^ 2 * w1 * w2))
          = w2 * (s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2) - s1 * (w1 * s2 + w2 * s1) := by ring
        _ = w2 * (m0 * m2) - s1 * (m0 * w0) := by rw [hsq1, hlin0]
        _ = m0 * (w2 * m2 - w0 * s1) := by ring
    exact int_dvd_of_coprime_mul_left hm0_w1 hdvd_w1
  set s0 : ℤ := (-(s1 * s2 + d * u0 ^ 2 * w1 * w2)) / m0
  have hcross0 : s1 * s2 + d * u0 ^ 2 * w1 * w2 = -m0 * s0 := by
    have := Int.mul_ediv_cancel' hdvd_cross0
    linarith
  have hlin2 : w0 * s1 + w1 * s0 = m2 * w2 := by
    apply mul_left_cancel₀ hm0
    calc m0 * (w0 * s1 + w1 * s0)
        = (m0 * w0) * s1 - w1 * (-m0 * s0) := by ring
      _ = (w1 * s2 + w2 * s1) * s1 - w1 * (s1 * s2 + d * u0 ^ 2 * w1 * w2) := by
        rw [← hlin0, ← hcross0]
      _ = w2 * (s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2) := by ring
      _ = w2 * (m0 * m2) := by rw [hsq1]
      _ = m0 * (m2 * w2) := by ring
  have hlin1 : w0 * s2 + w2 * s0 = m1 * w1 := by
    apply mul_left_cancel₀ hm0
    calc m0 * (w0 * s2 + w2 * s0)
        = (m0 * w0) * s2 - w2 * (-m0 * s0) := by ring
      _ = (w1 * s2 + w2 * s1) * s2 - w2 * (s1 * s2 + d * u0 ^ 2 * w1 * w2) := by
        rw [← hlin0, ← hcross0]
      _ = w1 * (s2 ^ 2 - d * u0 ^ 2 * w2 ^ 2) := by ring
      _ = w1 * (m0 * m1) := by rw [hsq2]
      _ = m0 * (m1 * w1) := by ring
  have hsq0 : s0 ^ 2 - d * u0 ^ 2 * w0 ^ 2 = m1 * m2 := by
    have hprod : w1 * w2 * (s0 ^ 2 - d * u0 ^ 2 * w0 ^ 2 - m1 * m2) = 0 := by
      calc w1 * w2 * (s0 ^ 2 - d * u0 ^ 2 * w0 ^ 2 - m1 * m2)
          = w1 * w2 * s0 ^ 2 - d * u0 ^ 2 * w0 ^ 2 * w1 * w2 - (m1 * w1) * (m2 * w2) := by ring
        _ = w1 * w2 * s0 ^ 2 - d * u0 ^ 2 * w0 ^ 2 * w1 * w2 -
              (w0 * s2 + w2 * s0) * (w0 * s1 + w1 * s0) := by rw [← hlin1, ← hlin2]
        _ = -w0 * (w0 * (s1 * s2 + d * u0 ^ 2 * w1 * w2) +
              s0 * (w1 * s2 + w2 * s1)) := by ring
        _ = -w0 * (w0 * (-m0 * s0) + s0 * (m0 * w0)) := by rw [hcross0, hlin0]
        _ = 0 := by ring
    have hw12_ne : w1 * w2 ≠ 0 := (mul_pos hw1 hw2).ne'
    have := (mul_eq_zero.mp hprod).resolve_left hw12_ne
    linarith
  have hm1_ne : m1 ≠ 0 := by
    intro hm1_zero
    have : s2 ^ 2 = d * (u0 * w2) ^ 2 := by rw [hm1_zero, mul_zero] at hsq2; linarith
    exact hd (isSquare_of_mul_sq_eq_sq (mul_pos hu0 hw2).ne' this)
  have hm2_ne : m2 ≠ 0 := by
    intro hm2_zero
    have : s1 ^ 2 = d * (u0 * w1) ^ 2 := by rw [hm2_zero, mul_zero] at hsq1; linarith
    exact hd (isSquare_of_mul_sq_eq_sq (mul_pos hu0 hw1).ne' this)
  have hcop_w1_s1 : Nat.Coprime w1.natAbs s1.natAbs := by
    have h := hs1.symm; rw [Int.natAbs_mul] at h
    exact h.coprime_dvd_left (Nat.dvd_mul_left _ _)
  have hcop_w2_s2 : Nat.Coprime w2.natAbs s2.natAbs := by
    have h := hs2.symm; rw [Int.natAbs_mul] at h
    exact h.coprime_dvd_left (Nat.dvd_mul_left _ _)
  have hw01 : Nat.Coprime w0.natAbs w1.natAbs := by
    refine Nat.coprime_of_dvd' fun q hq hqw0 hqw1 => ?_
    have hdiv_int : (q : ℤ) ∣ w2 * s1 := by
      have hq_w0 : (q : ℤ) ∣ w0 := Int.ofNat_dvd_left.mpr hqw0
      have hq_w1 : (q : ℤ) ∣ w1 := Int.ofNat_dvd_left.mpr hqw1
      have : w2 * s1 = m0 * w0 - w1 * s2 := by linarith
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right hq_w0 _) (dvd_mul_of_dvd_left hq_w1 _)
    have hdiv_nat : q ∣ w2.natAbs * s1.natAbs := by
      rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hdiv_int
    rcases hq.dvd_mul.mp hdiv_nat with hqw2 | hqs1
    · exact hw12.gcd_eq_one ▸ Nat.dvd_gcd hqw1 hqw2
    · exact hcop_w1_s1.gcd_eq_one ▸ Nat.dvd_gcd hqw1 hqs1
  have hw02 : Nat.Coprime w0.natAbs w2.natAbs := by
    refine Nat.coprime_of_dvd' fun q hq hqw0 hqw2 => ?_
    have hdiv_int : (q : ℤ) ∣ w1 * s2 := by
      have hq_w0 : (q : ℤ) ∣ w0 := Int.ofNat_dvd_left.mpr hqw0
      have hq_w2 : (q : ℤ) ∣ w2 := Int.ofNat_dvd_left.mpr hqw2
      have : w1 * s2 = m0 * w0 - w2 * s1 := by linarith
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right hq_w0 _) (dvd_mul_of_dvd_left hq_w2 _)
    have hdiv_nat : q ∣ w1.natAbs * s2.natAbs := by
      rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hdiv_int
    rcases hq.dvd_mul.mp hdiv_nat with hqw1 | hqs2
    · exact hw12.gcd_eq_one ▸ Nat.dvd_gcd hqw1 hqw2
    · exact hcop_w2_s2.gcd_eq_one ▸ Nat.dvd_gcd hqw2 hqs2
  have hs0_u0 : Nat.Coprime s0.natAbs u0.natAbs := by
    have hcop_u0_s1 : Nat.Coprime u0.natAbs s1.natAbs := by
      have h := hs1.symm; rw [Int.natAbs_mul] at h
      exact h.coprime_dvd_left (Nat.dvd_mul_right _ _)
    have hcop_u0_s2 : Nat.Coprime u0.natAbs s2.natAbs := by
      have h := hs2.symm; rw [Int.natAbs_mul] at h
      exact h.coprime_dvd_left (Nat.dvd_mul_right _ _)
    refine Nat.coprime_of_dvd' fun q hq hqs0 hqu0 => ?_
    have hdiv_int : (q : ℤ) ∣ s1 * s2 := by
      have hq_s0 : (q : ℤ) ∣ s0 := Int.ofNat_dvd_left.mpr hqs0
      have hq_u0 : (q : ℤ) ∣ u0 := Int.ofNat_dvd_left.mpr hqu0
      have : s1 * s2 = -m0 * s0 - d * u0 * (u0 * w1 * w2) := by linarith
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right hq_s0 _)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq_u0 _) _)
    have hdiv_nat : q ∣ s1.natAbs * s2.natAbs := by
      rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hdiv_int
    rcases hq.dvd_mul.mp hdiv_nat with hqs1 | hqs2
    · exact hcop_u0_s1.gcd_eq_one ▸ Nat.dvd_gcd hqu0 hqs1
    · exact hcop_u0_s2.gcd_eq_one ▸ Nat.dvd_gcd hqu0 hqs2
  have hs0 : Nat.Coprime s0.natAbs (u0 * w0).natAbs := by
    rw [Int.natAbs_mul]
    exact hs0_u0.mul_right hs0_w0
  unfold extendInner
  exact ⟨hu0, hw0_pos, hw1, hw2, hm0, hm1_ne, hm2_ne,
    hsq0, hsq1, hsq2, hlin0, hlin1, hlin2,
    hw01, hw02, hw12, hs0, hs1, hs2⟩

end QuinticDelPezzoManin
