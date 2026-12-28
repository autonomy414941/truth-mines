module

public import TruthMines.Results.RadoBoundedness.SubsetSumRadical

/-!
# The only remaining Archimedean region

A fixed denominator bounds the ratio between the radical of all seven
subset sums and the fourth root of the aspect ratio of the coefficients.
The primes up to 41 already exclude the compact Archimedean region.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness.SubsetSumRadical
open UniqueFactorizationMonoid

private theorem cancel {Z S A C m : ℕ} (hz : 0<Z)
    (div : 2*m*Z^4 ≤ (3^11*5^5)*S^3)
    (cusp : A*S^12 ≤ 172^4*C*Z^16) :
    (2*m)^4*A ≤ (172*3^11*5^5)^4*C := by
  apply (Nat.mul_le_mul_right_iff (pow_pos hz 16)).mp
  calc
    _ = A*(2*m*Z^4)^4 := by ring
    _ ≤ A*((3^11*5^5)*S^3)^4 := by gcongr
    _ = (3^11*5^5)^4*(A*S^12) := by ring
    _ ≤ (3^11*5^5)^4*(172^4*C*Z^16) := Nat.mul_le_mul_left _ cusp
    _ = _ := by ring

/-- The fourth power of every squarefree divisor is bounded by a constant
times the ratio of the right-hand coefficient to the smaller positive one. -/
theorem squarefree_cusp {a b c : ℤ} (ha : 0<a) (hab : a≤b) (hc : 0<c)
    (hn : NonRadoThree a b (-c)) (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1)
    (hno : ¬AvoidsThree a b (-c) 11) {m : ℕ} (hm : Squarefree m)
    (hd : m ∣ (a.natAbs*b.natAbs*c.natAbs)*
      ((a+b).natAbs*(a-c).natAbs*(b-c).natAbs*(a+b-c).natAbs)) :
    (2*m)^4*a.natAbs ≤ (172*3^11*5^5)^4*c.natAbs := by
  let Z := a.natAbs*b.natAbs*c.natAbs
  let S := (a+b).natAbs*(a-c).natAbs*(b-c).natAbs*(a+b-c).natAbs
  have h₁ := Int.natAbs_pos.mpr hn.h₁
  have h₂ := Int.natAbs_pos.mpr hn.h₂
  have h₃ := Int.natAbs_pos.mpr hc.ne'
  have h₁₂ := Int.natAbs_pos.mpr hn.h₁₂
  have h₁₃ := Int.natAbs_pos.mpr hn.h₁₃
  have h₂₃ := Int.natAbs_pos.mpr hn.h₂₃
  have h₁₂₃ := Int.natAbs_pos.mpr hn.h₁₂₃
  simp only [←sub_eq_add_neg] at h₁₃ h₂₃ h₁₂₃
  have hz : 0<Z := by dsimp [Z]; positivity
  have hs : 0<S := by dsimp [S]; positivity
  have bound {k : ℕ} (hk : Squarefree k) (hdiv : k ∣ Z*S) : 2*k*Z^4 ≤ (3^11*5^5)*S^3 := by
    have H := terminal_divisor_budget hn (by simpa using hg) hno hk
      (by simpa only [Z,S,Int.natAbs_neg,←sub_eq_add_neg] using hdiv)
    simp only [Int.natAbs_neg,←sub_eq_add_neg] at H
    exact Nat.le_of_dvd (by positivity) H
  rcases compact_or_cusp_products ha hab hc hn hno with compact | ⟨cusp,_⟩
  · have forced := primorial_dvd hno
    simp only [Int.natAbs_neg,←sub_eq_add_neg] at forced
    have major := bound (squarefree_primorial 41) forced
    rw [show primorial 41=304250263527210 by decide] at major
    change S^3 ≤ 59*Z^4 at compact
    have := Nat.mul_le_mul_left (3^11*5^5) compact
    have := pow_pos hz 4
    omega
  · exact cancel hz (bound hm hd) cusp

end TruthMines.RadoBoundedness.SubsetSumRadical
