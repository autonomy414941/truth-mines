module

public import TruthMines.Results.RadoBoundedness.SharedCancellationWindow
public import TruthMines.Results.RadoBoundedness.AuxiliaryPrime83
public import TruthMines.Results.RadoBoundedness.AuxiliaryPrime89
public import TruthMines.Results.RadoBoundedness.AuxiliaryPrime97

/-!
# Eleven colours for seventh-power-free pair gcds

The auxiliary primes through 97 supply the squarefree divisor required by
the shared-prime height estimate. The first integer point in the remaining
valuation interval is the pair of orders `(7,19)`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness
namespace SharedCancellationHeight
open AuxiliaryDigitCertificate

/-- Every prime through 97 divides a nonempty subset sum in an obstruction. -/
theorem primorial_97_dvd {a b c : ℤ} (hno : ¬AvoidsThree a b c 11) :
    primorial 97 ∣ (a.natAbs*b.natAbs*c.natAbs)*
      ((a+b).natAbs*(a+c).natAbs*(b+c).natAbs*(a+b+c).natAbs) := by
  let N := (a.natAbs*b.natAbs*c.natAbs)*((a+b).natAbs*(a+c).natAbs*(b+c).natAbs*(a+b+c).natAbs)
  have dvd {p : ℕ} (H : ¬(p:ℤ) ∣ a*b*c*(a+b)*(a+c)*(b+c)*(a+b+c) → AvoidsThree a b c 11) : p ∣ N := by
    have h : (p:ℤ) ∣ a*b*c*(a+b)*(a+c)*(b+c)*(a+b+c) := Classical.byContradiction (fun h => hno (H h))
    simpa only [N,Int.natAbs_mul,Nat.mul_assoc] using Int.natCast_dvd.mp h
  rw [show primorial 97=(primorial 79)*((83*89)*97) by decide]
  exact (show Nat.Coprime (primorial 79) ((83*89)*97) by decide).mul_dvd_of_dvd_of_dvd
    (QuadraticAbc.primorial_79_dvd hno)
    ((show Nat.Coprime (83*89) 97 by decide).mul_dvd_of_dvd_of_dvd
      ((show Nat.Coprime 83 89 by decide).mul_dvd_of_dvd_of_dvd (dvd avoids_11_of_auxiliary_83)
        (dvd avoids_11_of_auxiliary_89)) (dvd avoids_11_of_auxiliary_97))

/-- A primitive ordered obstruction has a shared prime whose two coefficient
orders are equal and whose pair-sum order lies in `(8d/3,30d/11]`. -/
theorem exists_prime_in_narrow_band {a b c : ℤ} (ha : 0<a) (hab : a≤b) (hc : 0<c)
    (hn : NonRadoThree a b (-c)) (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1)
    (hno : ¬AvoidsThree a b (-c) 11) :
    ∃ p : ℕ, p.Prime ∧ (InNarrowBand p a b ∨ InNarrowBand p a (-c) ∨ InNarrowBand p b (-c)) := by
  apply ordered ha hab hc hn hg hno (squarefree_primorial 97) (by decide) (primorial_97_dvd hno)
  rw [show primorial 97=2305567963945518424753102147331756070 by decide]
  decide

private theorem band_comm {p : ℕ} {a b : ℤ} : InNarrowBand p a b ↔ InNarrowBand p b a := by
  unfold InNarrowBand
  rw [add_comm b a]
  omega

private theorem band_neg {p : ℕ} {a b : ℤ} : InNarrowBand p (-a) (-b) ↔ InNarrowBand p a b := by
  simp only [InNarrowBand,←neg_add,vp_neg]

private def condition (a b c : ℤ) : Prop :=
  (a.natAbs.gcd b.natAbs).gcd c.natAbs=1 ∧
    ∀ p : ℕ, p.Prime → ¬(InNarrowBand p a b ∨ InNarrowBand p a c ∨ InNarrowBand p b c)

theorem avoids_of_no_prime_in_band {a b c : ℤ} (hn : NonRadoThree a b c)
    (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1)
    (sep : ∀ p : ℕ, p.Prime → ¬(InNarrowBand p a b ∨ InNarrowBand p a c ∨ InNarrowBand p b c)) :
    AvoidsThree a b c 11 := by
  apply avoidsThree_of_ordered_condition (P := condition) _ _ _ _ hn ⟨hg,sep⟩
  · rintro x y z ⟨G,H⟩
    refine ⟨by simpa only [Nat.gcd_comm y.natAbs x.natAbs] using G,?_⟩
    intro p hp
    rw [band_comm (a := y) (b := x)]
    have := H p hp
    tauto
  · rintro x y z ⟨G,H⟩
    refine ⟨by simpa only [Nat.gcd_assoc,Nat.gcd_comm,Nat.gcd_left_comm] using G,?_⟩
    intro p hp
    rw [band_comm (a := z) (b := y)]
    have := H p hp
    tauto
  · intro x y z H
    simpa only [condition,Int.natAbs_neg,band_neg] using H
  · rintro x y z hx hxy hz hN ⟨G,H⟩
    by_contra hno
    obtain ⟨p,hp,bad⟩ := exists_prime_in_narrow_band hx hxy hz hN (by simpa using G) hno
    exact H p hp bad

end SharedCancellationHeight
open SharedCancellationHeight

/-- Eleven colours suffice unless two primitive coefficients have equal
positive prime orders and their signed sum has order in `(8d/3,30d/11]`. -/
theorem minColours_le_11_of_no_narrow_shared_cancellation (a : Fin 3 → ℤ) (hn : ¬RadoCondition a)
    (h : let g := ((a 0).natAbs.gcd (a 1).natAbs).gcd (a 2).natAbs
         ∀ p : ℕ, p.Prime → ∀ i j : Fin 3, i ≠ j →
           ¬InNarrowBand p (a i / (g:ℤ)) (a j / (g:ℤ))) : minColours a ≤ 11 := by
  apply minColours_le_of_avoids
  apply avoidsColoring_of_avoidsThree
  have hN := nonRadoThree_of_not_radoCondition hn
  obtain ⟨hg,E,F,G,hgcd⟩ := natAbs_ediv_gcd_coprime hN.h₁ (a₂ := a 1) (a₃ := a 2)
  let g := ((a 0).natAbs.gcd (a 1).natAbs).gcd (a 2).natAbs
  let b := fun i => a i / (g:ℤ)
  have hN' : NonRadoThree (b 0) (b 1) (b 2) := by
    apply nonRadoThree_of_scale (g := (g:ℤ))
    rwa [←E,←F,←G]
  have col := avoids_of_no_prime_in_band hN' hgcd (fun p hp =>
    not_or.mpr ⟨h p hp 0 1 (by decide),not_or.mpr ⟨h p hp 0 2 (by decide),h p hp 1 2 (by decide)⟩⟩)
  exact (congr (congr (congrArg (fun x y z => AvoidsThree x y z 11) E) F) G).mpr
    (avoidsThree_scale (Nat.cast_ne_zero.mpr hg.ne') col)

/-- When every pair gcd of normalized coefficients is seventh-power-free,
eleven colours suffice. Singleton prime powers have unrestricted order. -/
theorem minColours_le_11_of_seventh_power_free_pair_gcds (a : Fin 3 → ℤ) (hn : ¬RadoCondition a)
    (h : let g := ((a 0).natAbs.gcd (a 1).natAbs).gcd (a 2).natAbs
         ∀ p : ℕ, p.Prime → ∀ i j : Fin 3, i ≠ j →
           ¬p^7 ∣ (a i / (g:ℤ)).natAbs.gcd (a j / (g:ℤ)).natAbs) : minColours a ≤ 11 := by
  apply minColours_le_11_of_no_narrow_shared_cancellation a hn
  intro g p hp i j ne band
  obtain ⟨pos,eq,lo,hi⟩ := band
  have bound {d s : ℕ} (low : 8*d<3*s) (high : 11*s≤30*d) : 7≤d := by
    by_contra! small
    interval_cases d <;> omega
  have seven := bound lo hi
  have dvd (n : ℤ) (ord : 7 ≤ vp p n) : p^7 ∣ n.natAbs := by
    by_cases zero : n.natAbs=0
    · simp [zero]
    · exact (hp.pow_dvd_iff_le_factorization zero).mpr ord
  exact h p hp i j ne (Nat.dvd_gcd (dvd _ seven) (dvd _ (eq ▸ seven)))

end TruthMines.RadoBoundedness
