module

public import TruthMines.OddRamifiedKugaSatake.Equations

/-!
# Lifting the bidegree-(2,2) relation through the branch polynomials

The two partial derivatives give a coordinate change on the double
covers. The norm identity below shows that the change preserves the
defining equations whenever the bidegree-(2,2) relation holds.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

variable {R : Type*} [CommRing R]

-- Coefficients of the quotient by the roof in the variable k, in the basis
-- (1,s) and separated into the terms constant and linear in u. These are
-- polynomial witnesses only. Both identities below are checked in the kernel.
private def quotient00 (a k x z : R) : R :=
  a ^ 5 * k * z + a ^ 4 * k ^ 2 + 8 * a ^ 4 * k * x * z + 3 * a ^ 4 * k * z ^ 2
    + a ^ 3 * k ^ 2 * z + 16 * a ^ 3 * k * x ^ 2 * z + 16 * a ^ 3 * k * x * z ^ 2
    - 2 * a ^ 3 * k * z ^ 3 + 2 * a ^ 3 * x ^ 2 * z ^ 3 - a ^ 3 * z ^ 5 + 5 * a ^ 2 * k ^ 3
    - 8 * a ^ 2 * k ^ 2 * x ^ 2 + 5 * a ^ 2 * k ^ 2 * z ^ 2 - 8 * a ^ 2 * k * x ^ 3 * z
    + 18 * a ^ 2 * k * x ^ 2 * z ^ 2 - 8 * a ^ 2 * k * x * z ^ 3 - 3 * a ^ 2 * k * z ^ 4
    + 4 * a ^ 2 * x ^ 5 * z - 2 * a ^ 2 * x ^ 2 * z ^ 4 - 4 * a ^ 2 * x * z ^ 5
    + a ^ 2 * z ^ 6 + 8 * a * k ^ 3 * x + 8 * a * k ^ 2 * x ^ 3 - 10 * a * k ^ 2 * x ^ 2 * z
    - 6 * a * k ^ 2 * z ^ 3 - 4 * a * k * x ^ 5 - 14 * a * k * x ^ 4 * z
    - 8 * a * k * x ^ 3 * z ^ 2 - 8 * a * k * x ^ 2 * z ^ 3 - 12 * a * k * x * z ^ 4
    - 2 * a * k * z ^ 5 - 4 * a * x ^ 6 * z + 4 * a * x ^ 5 * z ^ 2 - 2 * a * x ^ 4 * z ^ 3
    - 2 * a * x ^ 2 * z ^ 5 + 4 * a * x * z ^ 6 + 6 * k ^ 3 * x ^ 2 + 2 * k ^ 3 * z ^ 2
    + 10 * k ^ 2 * x ^ 4 - 6 * k ^ 2 * x ^ 2 * z ^ 2 - 4 * k ^ 2 * z ^ 4 + 4 * k * x ^ 6
    - 12 * k * x ^ 4 * z ^ 2 - 2 * k * x ^ 2 * z ^ 4 + 2 * k * z ^ 6 - 4 * x ^ 6 * z ^ 2
    + 2 * x ^ 4 * z ^ 4 + 2 * x ^ 2 * z ^ 6

private def quotient01 (a k x z : R) : R :=
  -2 * a ^ 5 * k * x - a ^ 5 * k * z + a ^ 4 * k ^ 2 - 6 * a ^ 4 * k * x ^ 2
    - 8 * a ^ 4 * k * x * z - 3 * a ^ 4 * k * z ^ 2 + 2 * a ^ 3 * k ^ 2 * x
    + a ^ 3 * k ^ 2 * z + 4 * a ^ 3 * k * x ^ 3 - 14 * a ^ 3 * k * x ^ 2 * z
    - 10 * a ^ 3 * k * x * z ^ 2 + 2 * a ^ 3 * k * z ^ 3 - 2 * a ^ 3 * x ^ 5
    + a ^ 3 * x ^ 3 * z ^ 2 + a ^ 3 * x * z ^ 4 + a ^ 3 * z ^ 5 + 3 * a ^ 2 * k ^ 3
    + 4 * a ^ 2 * k ^ 2 * x ^ 2 + 4 * a ^ 2 * k ^ 2 * x * z - 5 * a ^ 2 * k ^ 2 * z ^ 2
    + 6 * a ^ 2 * k * x ^ 4 + 10 * a ^ 2 * k * x ^ 3 * z - 3 * a ^ 2 * k * x ^ 2 * z ^ 2
    + 8 * a ^ 2 * k * x * z ^ 3 + 2 * a ^ 2 * k * z ^ 4 + 2 * a ^ 2 * x ^ 6
    - 4 * a ^ 2 * x ^ 5 * z - a ^ 2 * x ^ 4 * z ^ 2 + a ^ 2 * x ^ 2 * z ^ 4
    + 2 * a ^ 2 * x * z ^ 5 - a ^ 2 * z ^ 6 + 6 * a * k ^ 3 * x + 2 * a * k ^ 3 * z
    + a * k ^ 2 * x ^ 3 + 8 * a * k ^ 2 * x ^ 2 * z - 11 * a * k ^ 2 * x * z ^ 2
    + 12 * a * k * x ^ 4 * z + 2 * a * k * x ^ 3 * z ^ 2 + 4 * a * k * x ^ 2 * z ^ 3
    + 8 * a * k * x * z ^ 4 + 2 * a * k * z ^ 5 + 4 * a * x ^ 6 * z - 3 * a * x ^ 3 * z ^ 4
    - 3 * a * x * z ^ 6 + k ^ 3 * x ^ 2 + 2 * k ^ 3 * x * z - k ^ 3 * z ^ 2 + k ^ 2 * x ^ 4
    + 2 * k ^ 2 * x ^ 3 * z - 3 * k ^ 2 * x ^ 2 * z ^ 2 - 4 * k ^ 2 * x * z ^ 3
    + 2 * k ^ 2 * z ^ 4 - 2 * k * x ^ 4 * z ^ 2 - 4 * k * x ^ 3 * z ^ 3
    + 3 * k * x ^ 2 * z ^ 4 + 2 * k * x * z ^ 5 - k * z ^ 6 + x ^ 4 * z ^ 4
    + 2 * x ^ 3 * z ^ 5 - x ^ 2 * z ^ 6

private def quotient10 (a k x z : R) : R :=
  a ^ 7 * z + a ^ 6 * k + 8 * a ^ 6 * x * z + 3 * a ^ 6 * z ^ 2 + 2 * a ^ 5 * k * z
    + 16 * a ^ 5 * x ^ 2 * z + 16 * a ^ 5 * x * z ^ 2 - 2 * a ^ 5 * z ^ 3 + 6 * a ^ 4 * k ^ 2
    - 8 * a ^ 4 * k * x ^ 2 + 8 * a ^ 4 * k * x * z + 8 * a ^ 4 * k * z ^ 2
    - 8 * a ^ 4 * x ^ 3 * z + 24 * a ^ 4 * x ^ 2 * z ^ 2 - 8 * a ^ 4 * x * z ^ 3
    - 6 * a ^ 4 * z ^ 4 + 8 * a ^ 3 * k ^ 2 * x + 8 * a ^ 3 * k * x ^ 3
    + 8 * a ^ 3 * k * x ^ 2 * z + 16 * a ^ 3 * k * x * z ^ 2 - 8 * a ^ 3 * k * z ^ 3
    - 26 * a ^ 3 * x ^ 4 * z - 8 * a ^ 3 * x ^ 3 * z ^ 2 - 8 * a ^ 3 * x ^ 2 * z ^ 3
    - 24 * a ^ 3 * x * z ^ 4 + 2 * a ^ 3 * z ^ 5 + 4 * a ^ 2 * k ^ 3
    - 8 * a ^ 2 * k ^ 2 * x ^ 2 - 8 * a ^ 2 * k ^ 2 * x * z + 4 * a ^ 2 * k ^ 2 * z ^ 2
    + 22 * a ^ 2 * k * x ^ 4 + 8 * a ^ 2 * k * x ^ 2 * z ^ 2 - 16 * a ^ 2 * k * x * z ^ 3
    - 18 * a ^ 2 * k * z ^ 4 + 16 * a ^ 2 * x ^ 5 * z - 30 * a ^ 2 * x ^ 4 * z ^ 2
    - 16 * a ^ 2 * x ^ 2 * z ^ 4 + 8 * a ^ 2 * x * z ^ 5 + 2 * a ^ 2 * z ^ 6
    + 8 * a * k ^ 3 * x - 4 * a * k ^ 2 * x ^ 2 * z + 8 * a * k ^ 2 * x * z ^ 2
    - 4 * a * k ^ 2 * z ^ 3 - 16 * a * k * x ^ 5 - 4 * a * k * x ^ 4 * z
    - 24 * a * k * x * z ^ 4 + 4 * a * k * z ^ 5 + 16 * a * x ^ 5 * z ^ 2
    + 4 * a * x ^ 4 * z ^ 3 + 4 * a * x ^ 2 * z ^ 5 + 8 * a * x * z ^ 6 + 4 * k ^ 3 * x ^ 2
    + 4 * k ^ 3 * z ^ 2 + 4 * k ^ 2 * x ^ 4 - 4 * k ^ 2 * x ^ 2 * z ^ 2 - 8 * k ^ 2 * z ^ 4
    - 8 * k * x ^ 4 * z ^ 2 - 4 * k * x ^ 2 * z ^ 4 + 4 * k * z ^ 6 + 4 * x ^ 4 * z ^ 4
    + 4 * x ^ 2 * z ^ 6

private def quotient11 (a k x z : R) : R :=
  -2 * a ^ 7 * x - a ^ 7 * z + a ^ 6 * k - 6 * a ^ 6 * x ^ 2 - 8 * a ^ 6 * x * z
    - 3 * a ^ 6 * z ^ 2 + 4 * a ^ 5 * x ^ 3 - 14 * a ^ 5 * x ^ 2 * z - 10 * a ^ 5 * x * z ^ 2
    + 2 * a ^ 5 * z ^ 3 + 4 * a ^ 4 * k ^ 2 - 2 * a ^ 4 * k * x ^ 2 - 4 * a ^ 4 * k * x * z
    - 8 * a ^ 4 * k * z ^ 2 + 12 * a ^ 4 * x ^ 4 + 12 * a ^ 4 * x ^ 3 * z
    - 4 * a ^ 4 * x ^ 2 * z ^ 2 + 12 * a ^ 4 * x * z ^ 3 + 6 * a ^ 4 * z ^ 4
    + 10 * a ^ 3 * k ^ 2 * x + 4 * a ^ 3 * k ^ 2 * z + 4 * a ^ 3 * k * x ^ 3
    - 4 * a ^ 3 * k * x ^ 2 * z - 20 * a ^ 3 * k * x * z ^ 2 - 8 * a ^ 3 * x ^ 5
    + 22 * a ^ 3 * x ^ 4 * z + 6 * a ^ 3 * x ^ 3 * z ^ 2 + 8 * a ^ 3 * x ^ 2 * z ^ 3
    + 16 * a ^ 3 * x * z ^ 4 - 2 * a ^ 3 * z ^ 5 + 2 * a ^ 2 * k ^ 3
    + 2 * a ^ 2 * k ^ 2 * x ^ 2 + 4 * a ^ 2 * k ^ 2 * x * z - 8 * a ^ 2 * k ^ 2 * z ^ 2
    - 2 * a ^ 2 * k * x ^ 4 + 4 * a ^ 2 * k * x ^ 3 * z - 6 * a ^ 2 * k * x ^ 2 * z ^ 2
    + 8 * a ^ 2 * k * x * z ^ 3 + 14 * a ^ 2 * k * z ^ 4 - 16 * a ^ 2 * x ^ 5 * z
    - 4 * a ^ 2 * x ^ 4 * z ^ 2 - 16 * a ^ 2 * x ^ 3 * z ^ 3 + 4 * a ^ 2 * x ^ 2 * z ^ 4
    - 8 * a ^ 2 * x * z ^ 5 - 2 * a ^ 2 * z ^ 6 + 4 * a * k ^ 3 * x + 4 * a * k ^ 3 * z
    - 6 * a * k ^ 2 * x ^ 3 - 4 * a * k ^ 2 * x ^ 2 * z - 22 * a * k ^ 2 * x * z ^ 2
    - 4 * a * k ^ 2 * z ^ 3 - 4 * a * k * x ^ 4 * z + 4 * a * k * x ^ 3 * z ^ 2
    + 8 * a * k * x ^ 2 * z ^ 3 + 24 * a * k * x * z ^ 4 + 4 * a * x ^ 4 * z ^ 3
    + 2 * a * x ^ 3 * z ^ 4 - 4 * a * x ^ 2 * z ^ 5 - 6 * a * x * z ^ 6 + 2 * k ^ 3 * x ^ 2
    + 4 * k ^ 3 * x * z - 2 * k ^ 3 * z ^ 2 + 2 * k ^ 2 * x ^ 4 + 4 * k ^ 2 * x ^ 3 * z
    - 6 * k ^ 2 * x ^ 2 * z ^ 2 - 8 * k ^ 2 * x * z ^ 3 + 4 * k ^ 2 * z ^ 4
    - 4 * k * x ^ 4 * z ^ 2 - 8 * k * x ^ 3 * z ^ 3 + 6 * k * x ^ 2 * z ^ 4
    + 4 * k * x * z ^ 5 - 2 * k * z ^ 6 + 2 * x ^ 4 * z ^ 4 + 4 * x ^ 3 * z ^ 5
    - 2 * x ^ 2 * z ^ 6

private def front (a k x z : R) : R :=
  2 * x ^ 2 * z ^ 2 + 2 * a * x * z * (x + z) - 2 * k * (x ^ 2 - z ^ 2) +
    2 * a ^ 2 * x * z - 2 * a * k * (x - z) - 2 * k ^ 2

private def back (a k x z : R) : R :=
  -2 * a * x * z * (x + z) - a ^ 2 * (x ^ 2 + z ^ 2) - 2 * a * k * (x - z)

private def n₀ (a k x z : R) : R :=
  2 * (a * k + a * x * z + k * x + k * z + x ^ 3 + x ^ 2 * z)

private def n₁ (a k x z : R) : R :=
  -(a ^ 2 * x) - a ^ 2 * z + 2 * a * k - 2 * a * x ^ 2 - 2 * a * x * z +
    2 * k * x + 2 * x ^ 3

private def d₀ (a k x z : R) : R :=
  2 * (2 * z ^ 2 + 2 * a * z - 2 * k) * x + 2 * a * z ^ 2 +
    2 * a ^ 2 * z - 2 * a * k

private def d₁ (a k x z : R) : R :=
  2 * (-2 * a * z - a ^ 2) * x - 2 * a * z ^ 2 - 2 * a * k

private def f₀ (a k x : R) : R :=
  (x ^ 2 - a * x + k) * (4 * (x ^ 2 - k) ^ 2 + 4 * k * (2 * x + a) ^ 2)

private def f₁ (a k x : R) : R :=
  (x ^ 2 - a * x + k) * (2 * x + a) * (a * (2 * x + a) - 2 * (x ^ 2 - k))

private def h₀ (a k z : R) : R :=
  4 * a ^ 2 * (z ^ 2 - a * z - k) * ((z ^ 2 + k) ^ 2 - k * (2 * z + a) ^ 2)

private def h₁ (a k z : R) : R :=
  a * (z ^ 2 - a * z - k) * (2 * ((z ^ 2 + k) ^ 2 - k * (2 * z + a) ^ 2) +
    a * (2 * z + a) * (2 * (z ^ 2 + k) - a * (2 * z + a)))

private def nSq₀ (v w : R) : R := 2 * (v ^ 2 + 2 * w ^ 2) - 4 * v * w
private def nSq₁ (v w : R) : R := 4 * v * w - v ^ 2 - 2 * w ^ 2
private def dSq₀ (v w : R) : R := v ^ 2 + 2 * w ^ 2
private def dSq₁ (v w : R) : R := 2 * v * w

set_option maxHeartbeats 650000 in
private theorem expand00 (a k x z : R) :
    h₀ a k z * nSq₀ (n₀ a k x z) (n₁ a k x z) -
      a ^ 2 * f₀ a k x * dSq₀ (d₀ a k x z) (d₁ a k x z) =
    8 * a ^ 2 * (front a k x z * quotient00 a k x z +
      2 * back a k x z * quotient01 a k x z) := by
  unfold h₀ f₀ nSq₀ dSq₀ n₀ n₁ d₀ d₁ front back quotient00 quotient01
  ring

set_option maxHeartbeats 650000 in
private theorem expand01 (a k x z : R) :
    h₀ a k z * nSq₁ (n₀ a k x z) (n₁ a k x z) -
      a ^ 2 * f₀ a k x * dSq₁ (d₀ a k x z) (d₁ a k x z) =
    8 * a ^ 2 * (front a k x z * quotient01 a k x z +
      back a k x z * quotient00 a k x z) := by
  unfold h₀ f₀ nSq₁ dSq₁ n₀ n₁ d₀ d₁ front back quotient00 quotient01
  ring

set_option maxHeartbeats 650000 in
private theorem expand10 (a k x z : R) :
    h₁ a k z * nSq₀ (n₀ a k x z) (n₁ a k x z) -
      a ^ 2 * f₁ a k x * dSq₀ (d₀ a k x z) (d₁ a k x z) =
    2 * a * (front a k x z * quotient10 a k x z +
      2 * back a k x z * quotient11 a k x z) := by
  unfold h₁ f₁ nSq₀ dSq₀ n₀ n₁ d₀ d₁ front back quotient10 quotient11
  ring

set_option maxHeartbeats 650000 in
private theorem expand11 (a k x z : R) :
    h₁ a k z * nSq₁ (n₀ a k x z) (n₁ a k x z) -
      a ^ 2 * f₁ a k x * dSq₁ (d₀ a k x z) (d₁ a k x z) =
    2 * a * (front a k x z * quotient11 a k x z +
      back a k x z * quotient10 a k x z) := by
  unfold h₁ f₁ nSq₁ dSq₁ n₀ n₁ d₀ d₁ front back quotient10 quotient11
  ring

private theorem numerator_decomposition (s a k x z : R) (hs : s ^ 2 = 2) :
    numerator s a k x z = n₀ a k x z + s * n₁ a k x z := by
  unfold numerator leading middle n₀ n₁
  grind only

private theorem slope_decomposition (s a k x z : R) :
    slope s a (-k) z x = d₀ a k x z + s * d₁ a k x z := by
  unfold slope leading middle d₀ d₁
  ring

private theorem roof_decomposition (s a k x z : R) :
    roof s a k x z = front a k x z + s * back a k x z := by
  unfold roof front back
  ring

private theorem sextic_decomposition (a u k x : R) :
    sextic a u k x = f₀ a k x + u * f₁ a k x := by
  unfold sextic f₀ f₁
  ring

private theorem octic_decomposition (a u k z : R) :
    octic a u k z = h₀ a k z + u * h₁ a k z := by
  unfold octic h₀ h₁
  ring

private theorem nSq_decomposition (v w s : R) (hs : s ^ 2 = 2) :
    (2 - s) * (v + s * w) ^ 2 = nSq₀ v w + s * nSq₁ v w := by
  unfold nSq₀ nSq₁
  grind only

private theorem dSq_decomposition (v w s : R) (hs : s ^ 2 = 2) :
    (v + s * w) ^ 2 = dSq₀ v w + s * dSq₁ v w := by
  unfold dSq₀ dSq₁
  grind only

private theorem recombine (s a u f g h i n m d e p q α β γ δ : R) (hs : s ^ 2 = 2)
    (h₀ : h * n - a ^ 2 * f * d = 8 * a ^ 2 * (p * α + 2 * q * β))
    (h₁ : h * m - a ^ 2 * f * e = 8 * a ^ 2 * (p * β + q * α))
    (h₂ : i * n - a ^ 2 * g * d = 2 * a * (p * γ + 2 * q * δ))
    (h₃ : i * m - a ^ 2 * g * e = 2 * a * (p * δ + q * γ)) :
    (h + u * i) * (n + s * m) - a ^ 2 * (f + u * g) * (d + s * e) =
      (p + s * q) * (8 * a ^ 2 * (α + s * β) + 2 * a * u * (γ + s * δ)) := by
  linear_combination h₀ + s * h₁ + u * h₂ + u * s * h₃ -
    (8 * a ^ 2 * q * β + 2 * a * u * q * δ) * hs

theorem lift_square (s a k x z u : R) (hs : s ^ 2 = 2) (hp : roof s a k x z = 0) :
    (2 - s) * octic a u k z * numerator s a k x z ^ 2 =
      a ^ 2 * sextic a u k x * slope s a (-k) z x ^ 2 := by
  apply sub_eq_zero.mp
  rw [mul_comm (2 - s), mul_assoc, numerator_decomposition _ _ _ _ _ hs,
    nSq_decomposition _ _ _ hs, slope_decomposition, dSq_decomposition _ _ _ hs,
    sextic_decomposition, octic_decomposition]
  rw [recombine s a u _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs
    (expand00 a k x z) (expand01 a k x z) (expand10 a k x z) (expand11 a k x z),
    ← roof_decomposition, hp, zero_mul]

end TruthMines.OddRamifiedKugaSatake
