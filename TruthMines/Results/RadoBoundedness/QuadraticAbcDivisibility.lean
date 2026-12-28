module

public import TruthMines.Results.RadoBoundedness.SubsetSumRadical

/-!
# Common factors in three quadratic abc identities

For signed coefficients `a,b,c` put `t = -(a+b+c)`. The three partitions
of `a,b,c,t` into two pairs give three abc identities by subtracting the
two pair products. This module bounds the common factors lost when passing
to the primitive abc triples.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness.QuadraticAbc

/-- Product of the common factors of the opposite pair products. -/
def commonProduct (a b c t : ℕ) : ℕ :=
  (a*b).gcd (c*t) * (a*c).gcd (b*t) * (a*t).gcd (b*c)

private def orderSum (x y z t : ℕ) :=
  min (x+y) (z+t) + min (x+z) (y+t) + min (x+t) (y+z)

private theorem budget {x y z t e f g : ℕ} (hx : x=0 ∨ y=0 ∨ z=0)
    (ex : min x t ≤ g) (ey : min y t ≤ f) (ez : min z t ≤ e)
    (hxy : x≠0 → y≠0 → z=0 → x=y ∧ 8*x<3*e)
    (hxz : x≠0 → z≠0 → y=0 → x=z ∧ 8*x<3*f)
    (hyz : y≠0 → z≠0 → x=0 → y=z ∧ 8*y<3*g) :
    4*orderSum x y z t ≤ 3*(e+f+g)+5*t := by
  unfold orderSum
  by_cases X : x=0 <;> by_cases Y : y=0 <;> by_cases Z : z=0
  · simp [X,Y,Z]
  · simp [X,Y] at ez ⊢
    omega
  · simp [X,Z] at ey ⊢
    omega
  · obtain ⟨eq,h⟩ := hyz Y Z X
    simp [X,eq] at h ⊢
    omega
  · simp [Y,Z] at ex ⊢
    omega
  · obtain ⟨eq,h⟩ := hxz X Z Y
    simp [Y,eq] at h ⊢
    omega
  · obtain ⟨eq,h⟩ := hxy X Y Z
    simp [Z,eq] at h ⊢
    omega
  · tauto

private theorem other_pair {p : ℕ} (hp : p.Prime) {u v : ℤ}
    (hu : u≠0) (hv : v≠0) (huv : u+v≠0) : min (vp p v) (vp p (u+v)) ≤ vp p u := by
  have h := min_le_vp_add hp (neg_ne_zero.mpr hv) huv (show -v+(u+v)≠0 by omega)
  simpa only [vp_neg,show -v+(u+v)=u by ring] using h

/-- The fourth power of the product of the three pair-product gcds divides
the cube of the three pair sums times the fifth power of the total sum. -/
theorem commonProduct_dvd {a b c : ℤ} (hn : NonRadoThree a b c)
    (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1) (hno : ¬AvoidsThree a b c 11) :
    (commonProduct a.natAbs b.natAbs c.natAbs (a+b+c).natAbs)^4 ∣
      ((a+b).natAbs*(a+c).natAbs*(b+c).natAbs)^3 * (a+b+c).natAbs^5 := by
  have A := Int.natAbs_pos.mpr hn.h₁
  have B := Int.natAbs_pos.mpr hn.h₂
  have C := Int.natAbs_pos.mpr hn.h₃
  have E := Int.natAbs_pos.mpr hn.h₁₂
  have F := Int.natAbs_pos.mpr hn.h₁₃
  have G := Int.natAbs_pos.mpr hn.h₂₃
  have T := Int.natAbs_pos.mpr hn.h₁₂₃
  have ab := Nat.gcd_pos_of_pos_left b.natAbs A
  unfold commonProduct
  have g₁ := Nat.gcd_pos_of_pos_left (c.natAbs*(a+b+c).natAbs) (Nat.mul_pos A B)
  have g₂ := Nat.gcd_pos_of_pos_left (b.natAbs*(a+b+c).natAbs) (Nat.mul_pos A C)
  have g₃ := Nat.gcd_pos_of_pos_left (b.natAbs*c.natAbs) (Nat.mul_pos A T)
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  by_cases hp : p.Prime
  · have low := congrArg (fun n : ℕ => n.factorization p) hg
    simp (disch := positivity) [Nat.factorization_gcd,Finsupp.inf_apply] at low
    simp (disch := positivity) only [Nat.factorization_gcd,Nat.factorization_mul,
      Nat.factorization_pow,Finsupp.smul_apply,Finsupp.inf_apply,Finsupp.add_apply,smul_eq_mul]
    apply budget (by simpa [vp] using low)
    · simpa only [vp,add_comm,add_left_comm,add_assoc] using other_pair hp hn.h₂₃ hn.h₁
        (show b+c+a≠0 by have := hn.h₁₂₃; omega)
    · simpa only [vp,add_comm,add_left_comm,add_assoc] using other_pair hp hn.h₁₃ hn.h₂
        (show a+c+b≠0 by have := hn.h₁₂₃; omega)
    · exact other_pair hp hn.h₁₂ hn.h₃ hn.h₁₂₃
    · exact shared_valuation_bounds_of_not_avoids_11 hp hn hno
    · exact shared_valuation_bounds_of_not_avoids_11 hp (nonRadoThree_swap₂₃ hn)
        (fun H => hno (avoidsThree_swap₂₃ H))
    · exact shared_valuation_bounds_of_not_avoids_11 hp
        (nonRadoThree_swap₂₃ (nonRadoThree_swap₁₂ hn))
        (fun H => hno (avoidsThree_swap₁₂ (avoidsThree_swap₂₃ H)))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end TruthMines.RadoBoundedness.QuadraticAbc
