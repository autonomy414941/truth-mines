module

public import TruthMines.Results.SphericalPoints.CellError
public import TruthMines.Core.NumberTheory.Campana.EllipseSieve

/-!
# Möbius inversion for signed lattice vectors

Each nonzero vector contributes a finitely supported sum over common
divisors. Summing these individual series first avoids any restrictions on
which coordinate may vanish.
-/

@[expose] public section

open Finset ArithmeticFunction TruthMines.Core.NumberTheory.Campana
open scoped Classical

noncomputable section

namespace SphericalPoints.Region

variable (S : Region) {m : ℕ} (z : ZMod m × ZMod m) {X : ℝ}

def primitive (X : ℝ) :=
  (S.cell z X).filter fun u => IsCoprime u.1 u.2

def multiples (X : ℝ) (d : ℕ) :=
  (S.cell z X).filter fun u => (d:ℤ) ∣ u.1 ∧ (d:ℤ) ∣ u.2

lemma sieve (hX : 0 < X) :
    HasSum (fun d : ℕ => (moebius d : ℝ) * #(S.multiples z X d))
      (#(S.primitive z X) : ℝ) := by
  let g (u : ℤ × ℤ) (d : ℕ) :=
    if (d:ℤ) ∣ u.1 ∧ (d:ℤ) ∣ u.2 then (moebius d : ℝ) else 0
  have he (u) (hu : u ∈ S.cell z X) :
      HasSum (g u) (if IsCoprime u.1 u.2 then (1:ℝ) else 0) := by
    have hn : u.1.gcd u.2 ≠ 0 := by
      intro h
      have hh := ((S.mem_cell hX).mp hu).2
      obtain ⟨ha,hb⟩ := Int.gcd_eq_zero_iff.mp h
      apply S.zero_out
      change S.test (0,0)
      simpa [scaleDown,ha,hb] using hh
    have hsum : ∑ d ∈ (u.1.gcd u.2).divisors, g u d =
        if IsCoprime u.1 u.2 then (1:ℝ) else 0 := by
      simp only [Int.isCoprime_iff_gcd_eq_one,← mobius_indicator]
      exact sum_congr rfl fun d hd =>
        ite_eq_left (Int.dvd_gcd_iff.mp (Nat.mem_divisors.mp hd).1)
    rw [← hsum]
    exact hasSum_sum_of_ne_finset_zero fun d hd =>
      ite_eq_right (fun h => hd (Nat.mem_divisors.mpr ⟨Int.dvd_gcd_iff.mpr h,hn⟩))
  have hs := hasSum_sum he
  rw [primitive,← sum_boole]
  convert hs using 1
  funext d
  simp only [g,← sum_filter,sum_const,nsmul_eq_mul,multiples,mul_comm]

lemma unit_of_multiple {d : ℕ} (hz : IsCoprime z.1 z.2)
    (hu : (S.multiples z X d).Nonempty) : Nat.Coprime d m := by
  obtain ⟨u,hu⟩ := hu
  obtain ⟨hv,⟨a,ha⟩,⟨b,hb⟩⟩ := mem_filter.mp hu
  have he := (mem_filter.mp hv).2.1
  obtain ⟨x,y,hxy⟩ := hz
  rw [← he] at hxy
  simp only [liftVec,ha,hb,Int.cast_mul,Int.cast_natCast] at hxy
  apply (ZMod.isUnit_iff_coprime d m).mp
  exact isUnit_of_dvd_one ⟨x*a+y*b,hxy.symm.trans (by ring)⟩

end SphericalPoints.Region
