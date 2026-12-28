module

public import TruthMines.Results.RadoBoundedness.PadicColoring
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Data.Nat.Squarefree

/-!
# A radical divisibility for pairs of coefficients

The radical of the product of all coefficients and all pair sums contains
every prime occurring in any of the three reduced integer sums. The
eleven-colour criteria bound this single radical against the pair sums
and total sum, with the pairwise greatest common divisors retained.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness

open UniqueFactorizationMonoid

private theorem singleton_slopes {a b c : ℤ} {p : ℕ} (hp : p.Prime)
    (hn : NonRadoThree a b c) (hno : ¬ AvoidsThree a b c 11)
    (ha : vp p a = 0) (hb : vp p b = 0) (hc : 0 < vp p c) :
    5 * vp p c < 8 * vp p (a + b) ∧ 5 * vp p c < 8 * vp p (a + b + c) := by
  have hs : 5 * vp p c < 8 * vp p (a + b) := by
    by_contra! h
    exact hno (avoidsThree_of_one_pos_vp hp (by decide) hn.h₁ hn.h₂ hn.h₃ hn.h₁₂
      ha hb (by omega) h)
  have ht := min_le_vp_add hp hn.h₁₂ hn.h₃ hn.h₁₂₃
  omega

private theorem shared_slopes {a b c : ℤ} {p : ℕ} (hp : p.Prime)
    (hn : NonRadoThree a b c) (hno : ¬ AvoidsThree a b c 11)
    (ha : 0 < vp p a) (hb : 0 < vp p b) (hc : vp p c = 0) :
    vp p a = vp p b ∧ 8 * vp p a < 3 * vp p (a + b) := by
  have he : vp p a = vp p b := by
    rcases lt_trichotomy (vp p a) (vp p b) with h | h | h
    · exact (hno (avoidsThree_swap₁₃ (avoidsThree_swap₂₃ (avoidsThree_mono
        (by decide : 4 ≤ 11) (avoidsThree_of_distinct_vp hp hn.h₃ hn.h₁ hn.h₂
          hc ha h))))).elim
    · exact h
    · exact (hno (avoidsThree_swap₁₃ (avoidsThree_mono (by decide : 4 ≤ 11)
        (avoidsThree_of_distinct_vp hp hn.h₃ hn.h₂ hn.h₁ hc hb h)))).elim
  refine ⟨he, ?_⟩
  by_contra! h
  exact hno (avoidsThree_of_two_equal_vp hp (by decide) hn.h₁ hn.h₂ hn.h₃ hn.h₁₂ hc ha he h)

private def valuationBudget (p e : ℕ) (a b c : ℤ) : Prop :=
  12 * (min (vp p a) (vp p b) + min (vp p a) (vp p c) + min (vp p b) (vp p c)) +
    36 * e + 190 * (vp p a + vp p b + vp p c) ≤
    147 * (vp p (a+b) + vp p (a+c) + vp p (b+c)) + 157 * vp p (a+b+c)

private theorem budget_of_unit {a b c : ℤ} {p e : ℕ}
    (hp : p.Prime) (hn : NonRadoThree a b c) (hno : ¬ AvoidsThree a b c 11)
    (ha : vp p a = 0) (he : e ≤ 1)
    (hcover : e ≤ vp p a + vp p b + vp p c + vp p (a+b) + vp p (a+c) + vp p (b+c)) :
    valuationBudget p e a b c := by
  unfold valuationBudget
  by_cases hb : vp p b = 0
  · by_cases hc : vp p c = 0
    · omega
    · have h := singleton_slopes hp hn hno ha hb (show 0 < vp p c by omega)
      omega
  · by_cases hc : vp p c = 0
    · have h := singleton_slopes hp (nonRadoThree_swap₂₃ hn)
        (fun h => hno (avoidsThree_swap₂₃ h)) ha hc (show 0 < vp p b by omega)
      rw [show a+c+b = a+b+c by ring] at h
      omega
    · have h := shared_slopes hp (nonRadoThree_swap₂₃ (nonRadoThree_swap₁₂ hn))
        (fun h => hno (avoidsThree_swap₁₂ (avoidsThree_swap₂₃ h)))
        (show 0 < vp p b by omega) (show 0 < vp p c by omega) ha
      omega

/-- Write `U` for the product of the pair gcds, `Z` for the product of the
coefficient magnitudes, `D` for the product of the pair-sum magnitudes, and
`T` for the magnitude of the total sum. Then an eleven-colour obstruction
satisfies `U^12 rad(ZD)^36 Z^190 ∣ D^147 T^157`. -/
theorem abc_radical_dvd_of_not_avoids_11 {a b c : ℤ}
    (hn : NonRadoThree a b c)
    (hg : Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1)
    (hno : ¬ AvoidsThree a b c 11) :
    let Z := a.natAbs * b.natAbs * c.natAbs
    let D := (a+b).natAbs * (a+c).natAbs * (b+c).natAbs
    let U := a.natAbs.gcd b.natAbs * a.natAbs.gcd c.natAbs * b.natAbs.gcd c.natAbs
    U^12 * radical (Z * D)^36 * Z^190 ∣ D^147 * (a+b+c).natAbs^157 := by
  dsimp only
  have ha := Int.natAbs_pos.mpr hn.h₁
  have hb := Int.natAbs_pos.mpr hn.h₂
  have hc := Int.natAbs_pos.mpr hn.h₃
  have hab := Int.natAbs_pos.mpr hn.h₁₂
  have hac := Int.natAbs_pos.mpr hn.h₁₃
  have hbc := Int.natAbs_pos.mpr hn.h₂₃
  have ht := Int.natAbs_pos.mpr hn.h₁₂₃
  let N := (a.natAbs * b.natAbs * c.natAbs) * ((a+b).natAbs * (a+c).natAbs * (b+c).natAbs)
  have hN : 0 < N := by dsimp [N]; positivity
  have hrad : 0 < radical N := Nat.radical_pos _
  have hgab := Nat.gcd_pos_of_pos_left b.natAbs ha
  have hgac := Nat.gcd_pos_of_pos_left c.natAbs ha
  have hgbc := Nat.gcd_pos_of_pos_left c.natAbs hb
  apply (Nat.factorization_le_iff_dvd (by change _ * (radical N)^36 * _ ≠ 0; positivity)
    (by positivity)).mp
  intro p
  by_cases hp : p.Prime
  · let e := (radical N).factorization p
    have he : e ≤ 1 := (Nat.squarefree_iff_factorization_le_one hrad.ne').mp
      (squarefree_radical (a := N)) p
    have hdiv := (Nat.factorization_le_iff_dvd hrad.ne' hN.ne').mpr
      (radical_dvd_self (a := N)) p
    have hcover : e ≤ vp p a + vp p b + vp p c + vp p (a+b) + vp p (a+c) + vp p (b+c) := by
      simpa (disch := positivity) [e, N, vp, Nat.factorization_mul, Nat.add_assoc] using hdiv
    have hmin := congrArg (fun k : ℕ => k.factorization p) hg
    have hlow : vp p a = 0 ∨ vp p b = 0 ∨ vp p c = 0 := by
      simp (disch := positivity) [Nat.factorization_gcd, Finsupp.inf_apply] at hmin
      unfold vp
      omega
    have hbudget : valuationBudget p e a b c := by
      rcases hlow with h | h | h
      · exact budget_of_unit hp hn hno h he hcover
      · have h' := budget_of_unit hp (nonRadoThree_swap₁₂ hn)
          (fun hh => hno (avoidsThree_swap₁₂ hh)) h he
          (by simpa only [add_comm, add_left_comm, add_assoc] using hcover)
        simpa only [valuationBudget, min_comm, add_comm, add_left_comm, add_assoc] using h'
      · have h' := budget_of_unit hp (nonRadoThree_swap₁₂ (nonRadoThree_swap₂₃ hn))
          (fun hh => hno (avoidsThree_swap₂₃ (avoidsThree_swap₁₂ hh))) h he
          (by simpa only [add_comm, add_left_comm, add_assoc] using hcover)
        simpa only [valuationBudget, min_comm, add_comm, add_left_comm, add_assoc] using h'
    simpa (disch := positivity) [valuationBudget, vp, e, N, Nat.factorization_pow,
      Nat.factorization_mul, Nat.factorization_gcd, Finsupp.inf_apply, Nat.mul_add,
      Nat.add_assoc] using hbudget
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end TruthMines.RadoBoundedness
