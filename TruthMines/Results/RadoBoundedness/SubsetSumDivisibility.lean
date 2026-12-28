module

public import TruthMines.Results.RadoBoundedness.MainBound
public import TruthMines.Results.RadoBoundedness.SingletonCompensation
public import TruthMines.Results.RadoBoundedness.AuxiliaryUnitTiles
public import TruthMines.Results.RadoBoundedness.TerminalAngularLifts

/-!
# Prime divisors of the seven subset sums

Write `Z = |abc|` and `S = |(a+b)(a+c)(b+c)(a+b+c)|`. If a primitive
equation requires twelve colours, every prime at least seven in the support
of `ZS` contributes a factor to `S³/Z⁴`. Only singleton primes in
`{3,5}` can contribute a denominator.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness
namespace SubsetSumDivisibility

private def coeff (p : ℕ) (a b c : ℤ) := vp p a + vp p b + vp p c
private def sums (p : ℕ) (a b c : ℤ) := vp p (a+b) + vp p (a+c) + vp p (b+c) + vp p (a+b+c)

private def gain (p v : ℕ) := if p=2 then 2 else if 7≤p ∧ 0<v then 1 else 0
private def maxOrder (p : ℕ) (a b c : ℤ) := max (vp p a) (max (vp p b) (vp p c))
private def allowance (d : ℕ) := if d≤10 then 0 else if d≤18 then 2 else d/4
private def loss (p d : ℕ) := if p=3 ∨ p=5 then min (allowance d) (if p=3 then 10 else 4) else 0

private theorem singleton_loss {d e t : ℕ} (h : 5*d < 8*e) (ht : min d e ≤ t) :
    4*d ≤ 3*(e+t)+allowance d := by
  unfold allowance
  split_ifs with H K
  · interval_cases d <;> omega
  · interval_cases d <;> omega
  · omega

private def balance (p : ℕ) (a b c : ℤ) : Prop :=
  let z := coeff p a b c
  let s := sums p a b c
  (gain p (z+s) + 4*z ≤ 3*s + loss p (maxOrder p a b c)) ∧
    (if 0<z+s then 4 else 0) + 20*z ≤ 15*s + 2*vp p (a+b+c)

private theorem singleton {p : ℕ} (hp : p.Prime) {a b c : ℤ}
    (hn : NonRadoThree a b c) (hno : ¬AvoidsThree a b c 11)
    (ha : vp p a=0) (hb : vp p b=0) (hc : vp p c≠0) : balance p a b c := by
  have ht := min_le_vp_add hp hn.h₁₂ hn.h₃ hn.h₁₂₃
  have h5 : 5*vp p c < 8*vp p (a+b) := by
    by_contra! h
    exact hno (avoidsThree_of_one_pos_vp hp (by decide) hn.h₁ hn.h₂ hn.h₃ hn.h₁₂ ha hb (by omega) h)
  have ht5 : 5*vp p c < 8*vp p (a+b+c) := by omega
  have slack : 4 + 20*vp p c ≤ 15*vp p (a+b)+17*vp p (a+b+c) := by
    by_cases he : vp p (a+b) ≤ vp p (a+b+c)
    · omega
    · omega
  constructor
  swap
  · simp only [coeff,sums,ha,hb,Nat.zero_add]
    split <;> omega
  unfold coeff sums gain loss
  simp only [ha,hb,Nat.zero_add]
  by_cases P : p=2
  · subst p
    have H : 7*vp 2 c < 9*vp 2 (a+b) := by
      by_contra! h
      exact hno (avoidsThree_of_one_pos_two_adic (by decide : 4 ≤ 11) hn.h₁ hn.h₂ hn.h₃ hn.h₁₂
        ha hb (by omega) (by omega))
    norm_num only [ite_true, Nat.reduceEqDiff, or_self, ite_false, Nat.add_zero]
    omega
  by_cases Q : 7≤p
  · obtain ⟨D⟩ := SingletonTransversals.digitRules_of_prime_ge_seven hp Q
    have H : 2*vp p c < 3*vp p (a+b) := by
      by_contra! h
      exact hno (SingletonTransversals.avoids_of_digit_rules hp D hn.h₁ hn.h₂ hn.h₃ hn.h₁₂
        ha hb (by omega) h)
    simp [P,Q,show p≠3 by omega,show p≠5 by omega]
    split <;> omega
  · have small : p=3 ∨ p=5 := by interval_cases p <;> norm_num at * <;> omega
    have L := singleton_loss h5 (by rwa [min_comm] : min (vp p c) (vp p (a+b)) ≤ vp p (a+b+c))
    have bound (B : TerminalSection.Base) (eq : (p : ℤ)=B.p) :
        2*vp p c < 3*(vp p (a+b)+B.extra) := by
      by_contra! h
      exact hno (TerminalSection.avoids_of_terminal_digits B hp eq hn ha hb (by omega) h)
    rcases small with rfl | rfl
    · have U := bound .ternary rfl
      simp only [TerminalSection.Base.extra] at U
      simp [maxOrder,ha,hb]
      omega
    · have U := bound .quinary rfl
      simp only [TerminalSection.Base.extra] at U
      simp [maxOrder,ha,hb]
      omega

private theorem shares {p : ℕ} (hp : p.Prime) {a b c : ℤ}
    (hn : NonRadoThree a b c) (hno : ¬AvoidsThree a b c 11)
    (ha : vp p a≠0) (hb : vp p b≠0) (hc : vp p c=0) : balance p a b c := by
  obtain ⟨eq,H⟩ := shared_valuation_bounds_of_not_avoids_11 hp hn hno ha hb hc
  constructor
  swap
  · unfold coeff sums
    simp only [hc,Nat.add_zero]
    split <;> omega
  unfold coeff sums gain loss
  simp only [hc,Nat.add_zero]
  by_cases P : p=2
  · subst p
    have K : 9*vp 2 a < 2*vp 2 (a+b) := by
      by_contra! h
      exact hno (avoidsThree_of_two_equal_two_adic (by decide : 4 ≤ 11) hn.h₁ hn.h₂ hn.h₃
        hn.h₁₂ hc (by omega) eq (by omega))
    simp
    omega
  · simp only [P,ite_false]
    split <;> omega

private theorem units {p : ℕ} {a b c : ℤ} (hn : NonRadoThree a b c)
    (ha : vp p a=0) (hb : vp p b=0) (hc : vp p c=0) : balance p a b c := by
  constructor
  swap
  · simp only [coeff,sums,ha,hb,hc,Nat.zero_add,Nat.mul_zero]
    split <;> omega
  unfold coeff sums gain loss
  simp only [ha,hb,hc,Nat.zero_add,Nat.mul_zero,Nat.add_zero]
  by_cases P : p=2
  · subst p
    have := SingletonCompensation.even_sum hn.h₁ hn.h₂ hn.h₁₂ ha hb
    simp
    omega
  · simp only [P,ite_false]
    split <;> omega

private theorem unit_first {p : ℕ} (hp : p.Prime) {a b c : ℤ}
    (hn : NonRadoThree a b c) (hno : ¬AvoidsThree a b c 11) (ha : vp p a=0) :
    balance p a b c := by
  by_cases hb : vp p b=0 <;> by_cases hc : vp p c=0
  · exact units hn ha hb hc
  · exact singleton hp hn hno ha hb hc
  · have H := singleton hp (nonRadoThree_swap₂₃ hn) (fun h => hno (avoidsThree_swap₂₃ h)) ha hc hb
    simpa only [balance,coeff,sums,maxOrder,max_comm,max_left_comm,max_assoc,add_comm,add_assoc,add_left_comm] using H
  · have H := shares hp (nonRadoThree_swap₂₃ (nonRadoThree_swap₁₂ hn))
      (fun h => hno (avoidsThree_swap₁₂ (avoidsThree_swap₂₃ h))) hb hc ha
    simpa only [balance,coeff,sums,maxOrder,max_comm,max_left_comm,max_assoc,add_comm,add_assoc,add_left_comm] using H

private theorem primitive_balance {p : ℕ} (hp : p.Prime) {a b c : ℤ} (hn : NonRadoThree a b c)
    (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1) (hno : ¬ AvoidsThree a b c 11) :
    balance p a b c := by
  have ha := Int.natAbs_pos.mpr hn.h₁
  have hb := Int.natAbs_pos.mpr hn.h₂
  have hc := Int.natAbs_pos.mpr hn.h₃
  have hgab := Nat.gcd_pos_of_pos_left b.natAbs ha
  have hmin := congrArg (fun k : ℕ => k.factorization p) hg
  simp (disch := positivity) [Nat.factorization_gcd,Finsupp.inf_apply] at hmin
  have hlow : vp p a=0 ∨ vp p b=0 ∨ vp p c=0 := by unfold vp; omega
  rcases hlow with h | h | h
  · exact unit_first hp hn hno h
  · have H := unit_first hp (nonRadoThree_swap₁₂ hn) (fun hh => hno (avoidsThree_swap₁₂ hh)) h
    simpa only [balance,coeff,sums,maxOrder,max_comm,max_left_comm,max_assoc,add_comm,add_assoc,add_left_comm] using H
  · have H := unit_first hp (nonRadoThree_swap₁₂ (nonRadoThree_swap₂₃ hn))
      (fun hh => hno (avoidsThree_swap₂₃ (avoidsThree_swap₁₂ hh))) h
    simpa only [balance,coeff,sums,maxOrder,max_comm,max_left_comm,max_assoc,add_comm,add_assoc,add_left_comm] using H

/-- In a primitive eleven-colour obstruction, each prime at least seven dividing any
nonempty subset sum supplies an extra factor in the subset-sum product inequality. -/
theorem prime_divisor_surplus {p : ℕ} (hp : p.Prime) (hlarge : 7≤p) {a b c : ℤ}
    (hn : NonRadoThree a b c) (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1)
    (hno : ¬ AvoidsThree a b c 11)
    (hd : (p : ℤ) ∣ a*b*c*(a+b)*(a+c)*(b+c)*(a+b+c)) :
    4*(vp p a+vp p b+vp p c)+1 ≤ 3*(vp p (a+b)+vp p (a+c)+vp p (b+c)+vp p (a+b+c)) := by
  have h₁ := hn.h₁; have h₂ := hn.h₂; have h₃ := hn.h₃
  have h₁₂ := hn.h₁₂; have h₁₃ := hn.h₁₃; have h₂₃ := hn.h₂₃; have h₁₂₃ := hn.h₁₂₃
  have nz : a*b*c*(a+b)*(a+c)*(b+c)*(a+b+c) ≠ 0 := by
    simp [h₁,h₂,h₃,h₁₂,h₁₃,h₂₃,h₁₂₃]
  have div := (pow_dvd_iff_le_vp hp nz 1).mp (by simpa only [pow_one] using hd)
  simp (disch := simp [h₁,h₂,h₃,h₁₂,h₁₃,h₂₃,h₁₂₃]) only [vp_mul] at div
  have H := (primitive_balance hp hn hg hno).1
  unfold coeff sums gain loss at H
  simp [show p≠2 by omega,hlarge,show p≠3 by omega,show p≠5 by omega,
    show 0 < vp p a+vp p b+vp p c+(vp p (a+b)+vp p (a+c)+vp p (b+c)+vp p (a+b+c)) by omega] at H
  omega

/-- Valuation budget for a squarefree divisor of the seven subset sums, with
the total signed sum paying for the possible losses at 3 and 5. -/
theorem radical_exponent_budget {p e : ℕ} (hp : p.Prime) {a b c : ℤ} (hn : NonRadoThree a b c)
    (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1) (hno : ¬AvoidsThree a b c 11)
    (he : e≤1) (hs : e ≤ vp p a+vp p b+vp p c+
      (vp p (a+b)+vp p (a+c)+vp p (b+c)+vp p (a+b+c))) :
    (if p=2 then 5 else 0) + 5*e + 20*(vp p a+vp p b+vp p c) ≤
      15*(vp p (a+b)+vp p (a+c)+vp p (b+c)+vp p (a+b+c))+2*vp p (a+b+c)+
        (if p=3 ∨ p=5 then 1 else 0) := by
  obtain ⟨H,L⟩ := primitive_balance hp hn hg hno
  unfold coeff sums gain loss at H
  unfold coeff sums at L
  by_cases P : p=2
  · subst p
    norm_num at H ⊢
    omega
  by_cases Q : 7≤p
  · have R : ¬(p=3 ∨ p=5) := by omega
    simp only [P,Q,R,true_and,ite_false,Nat.add_zero] at H ⊢
    split at H <;> omega
  · have small : p=3 ∨ p=5 := by interval_cases p <;> norm_num at * <;> omega
    simp only [P,small,ite_false,ite_true,Nat.zero_add]
    split at L <;> omega

/-- A squarefree divisor costs at most one prime factor. The terminal digit
colourings bound the losses at three and five independently of all valuations. -/
theorem terminal_exponent_budget {p e : ℕ} (hp : p.Prime) {a b c : ℤ} (hn : NonRadoThree a b c)
    (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1) (hno : ¬AvoidsThree a b c 11)
    (he : e≤1) (hs : e ≤ vp p a+vp p b+vp p c+
      (vp p (a+b)+vp p (a+c)+vp p (b+c)+vp p (a+b+c))) :
    (if p=2 then 1 else 0) + e + 4*(vp p a+vp p b+vp p c) ≤
      3*(vp p (a+b)+vp p (a+c)+vp p (b+c)+vp p (a+b+c))+
        (if p=3 then 11 else if p=5 then 5 else 0) := by
  have H := (primitive_balance hp hn hg hno).1
  unfold coeff sums gain loss at H
  by_cases P : p=2
  · subst p
    norm_num at H ⊢
    omega
  by_cases Q : 7≤p
  · simp [P,Q,show p≠3 by omega,show p≠5 by omega] at H ⊢
    split at H <;> omega
  · have small : p=3 ∨ p=5 := by interval_cases p <;> norm_num at * <;> omega
    rcases small with rfl | rfl <;> simp at H ⊢ <;> omega

private abbrev selected (p : ℕ) := p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23
private def bonus (p : ℕ) := if p=2 then 2 else if selected p then 1 else 0
private def tax (p : ℕ) := if p=3 ∨ p=5 then 2 else 0

private theorem bounded_order {p k : ℕ} (hp : p.Prime) {x : ℤ} (hx : x ≠ 0)
    (h : x.natAbs ≤ 10^9) (hk : 10^9 < p^(k+1)) : vp p x ≤ k := by
  by_contra! H
  have hd := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx) (k := k+1)).mpr
    (show k+1 ≤ vp p x by omega)
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hx) hd
  omega

private theorem bounded_balance {p : ℕ} (hp : p.Prime) {a b c : ℤ} (hn : NonRadoThree a b c)
    (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1) (hno : ¬ AvoidsThree a b c 11)
    (ha : a.natAbs≤10^9) (hb : b.natAbs≤10^9) (hc : c.natAbs≤10^9) :
    bonus p + 4*coeff p a b c ≤ 3*sums p a b c + tax p := by
  by_cases Q : selected p
  · have div : (p : ℤ) ∣ a*b*c*(a+b)*(a+c)*(b+c)*(a+b+c) :=
      Classical.byContradiction (fun H => hno (avoidsThree_11_of_auxiliary_prime Q H))
    have hlarge : 7≤p := by rcases Q with H|H|H|H|H <;> omega
    have H := prime_divisor_surplus hp hlarge hn hg hno div
    simp only [bonus,Q,show p≠2 by omega,ite_true,ite_false,coeff,sums]
    omega
  have H := (primitive_balance hp hn hg hno).1
  change gain p _ + 4*coeff p a b c ≤ 3*sums p a b c + loss p (maxOrder p a b c) at H
  have low : bonus p ≤ gain p (coeff p a b c+sums p a b c) := by
    unfold bonus gain
    by_cases P : p=2 <;> simp [P,Q]
  have high : loss p (maxOrder p a b c) ≤ tax p := by
    have bound {k : ℕ} (hk : 10^9<p^(k+1)) : maxOrder p a b c ≤ k := by
      exact max_le (bounded_order hp hn.h₁ ha hk)
        (max_le (bounded_order hp hn.h₂ hb hk) (bounded_order hp hn.h₃ hc hk))
    by_cases P : p=3 ∨ p=5
    · have h18 : maxOrder p a b c ≤ 18 := bound (by rcases P with rfl|rfl <;> decide)
      simp only [loss,tax,P,ite_true]
      apply (min_le_left ..).trans
      unfold allowance
      split_ifs <;> omega
    · simp [loss,tax,P]
  omega

private theorem prime_val {q : ℕ} (hq : q.Prime) (p : ℕ) :
    q.factorization p = if p=q then 1 else 0 := by
  by_cases h : p=q
  · subst p; simp [hq.factorization]
  · simp [hq.factorization,Finsupp.single_eq_of_ne h,h]

private theorem factors (p : ℕ) :
    (4249388:ℕ).factorization p=bonus p ∧ (225:ℕ).factorization p=tax p := by
  rw [show (4249388:ℕ) = 2^2*11*13*17*19*23 by decide, show (225:ℕ) = 3^2*5^2 by decide]
  simp (disch := decide) only [Nat.factorization_mul,Nat.factorization_pow,Finsupp.add_apply,
    Finsupp.smul_apply,smul_eq_mul,prime_val (by decide : Nat.Prime 2),prime_val (by decide : Nat.Prime 3),
    prime_val (by decide : Nat.Prime 5),prime_val (by decide : Nat.Prime 11),prime_val (by decide : Nat.Prime 13),
    prime_val (by decide : Nat.Prime 17),prime_val (by decide : Nat.Prime 19),prime_val (by decide : Nat.Prime 23)]
  unfold bonus tax selected
  split_ifs <;> omega

/-- The five forced auxiliary primes and the dyadic factor survive in the rational
product `S³/Z⁴` up to the two small prime squares when all coefficients have height at most a billion. -/
theorem bounded_subset_sum_divisor {a b c : ℤ} (hn : NonRadoThree a b c)
    (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1) (hno : ¬AvoidsThree a b c 11)
    (ha : a.natAbs≤10^9) (hb : b.natAbs≤10^9) (hc : c.natAbs≤10^9) :
    4249388*(a.natAbs*b.natAbs*c.natAbs)^4 ∣
      225*((a+b).natAbs*(a+c).natAbs*(b+c).natAbs*(a+b+c).natAbs)^3 := by
  have h₁ := Int.natAbs_pos.mpr hn.h₁; have h₂ := Int.natAbs_pos.mpr hn.h₂
  have h₃ := Int.natAbs_pos.mpr hn.h₃; have h₁₂ := Int.natAbs_pos.mpr hn.h₁₂
  have h₁₃ := Int.natAbs_pos.mpr hn.h₁₃; have h₂₃ := Int.natAbs_pos.mpr hn.h₂₃
  have h₁₂₃ := Int.natAbs_pos.mpr hn.h₁₂₃
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  by_cases hp : p.Prime
  · have H := bounded_balance hp hn hg hno ha hb hc
    unfold coeff sums vp at H
    simp (disch := positivity) only [Nat.factorization_mul,Nat.factorization_pow,Finsupp.add_apply,
      Finsupp.smul_apply,smul_eq_mul,(factors p).1,(factors p).2]
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem ratio_impossible {Z S a c : ℕ} (hz : 0<Z)
    (ha : 7≤a) (hc : c≤10^9) (hd : 4249388*Z^4 ≤ 225*S^3)
    (halt : S^3 ≤ 59*Z^4 ∨ a*S^12 ≤ 172^4*c*Z^16) : False := by
  rcases halt with H|H
  · have hz4 : 0<Z^4 := pow_pos hz _
    omega
  · have hpow := Nat.pow_le_pow_left hd 4
    have L : 7*4249388^4*Z^16 ≤ 225^4*(a*S^12) := calc
      _ = 7*(4249388*Z^4)^4 := by ring
      _ ≤ a*(225*S^3)^4 := Nat.mul_le_mul ha hpow
      _ = _ := by ring
    have U : 225^4*(a*S^12) ≤ ((225*172)^4*10^9)*Z^16 := calc
      _ ≤ 225^4*(172^4*c*Z^16) := Nat.mul_le_mul_left _ H
      _ ≤ 225^4*(172^4*10^9*Z^16) := by gcongr
      _ = _ := by ring
    exact (by decide : ¬ 7*4249388^4 ≤ (225*172)^4*10^9)
      ((Nat.mul_le_mul_right_iff (pow_pos hz 16)).mp (L.trans U))

private def condition (M : ℕ) (a b c : ℤ) : Prop :=
  (a.natAbs.gcd b.natAbs).gcd c.natAbs=1 ∧ a.natAbs≤M ∧ b.natAbs≤M ∧ c.natAbs≤M

private theorem primitive_bounded {M : ℕ}
    (ordered : ∀ {x y z : ℤ}, 0 < x → x ≤ y → 0 < z → NonRadoThree x y (-z) →
      condition M x y (-z) → AvoidsThree x y (-z) 11) {a b c : ℤ} (hn : NonRadoThree a b c)
    (h : condition M a b c) : AvoidsThree a b c 11 := by
  apply avoidsThree_of_ordered_condition (P := condition M) _ _ _ _ hn h
  · rintro u v w ⟨g,x,y,z⟩
    exact ⟨by simpa only [Nat.gcd_comm v.natAbs u.natAbs] using g,y,x,z⟩
  · rintro _ _ _ ⟨g,x,y,z⟩
    exact ⟨by simpa only [Nat.gcd_assoc,Nat.gcd_comm,Nat.gcd_left_comm] using g,x,z,y⟩
  · intro x y z H
    simpa only [condition,Int.natAbs_neg] using H
  · exact @ordered

end SubsetSumDivisibility
open SubsetSumDivisibility in
/-- It suffices to construct the colouring for primitive, positive ordered equations
of the same coefficient height. -/
theorem minColours_le_11_of_ordered_height {M : ℕ}
    (ordered : ∀ {x y z : ℤ}, 0 < x → x ≤ y → 0 < z → NonRadoThree x y (-z) →
      (x.natAbs.gcd y.natAbs).gcd z.natAbs=1 →
      x.natAbs≤M → y.natAbs≤M → z.natAbs≤M → AvoidsThree x y (-z) 11)
    (a : Fin 3 → ℤ) (hn : ¬RadoCondition a)
    (h : ∀ i, (a i).natAbs ≤ M) : minColours a ≤ 11 := by
  apply minColours_le_of_avoids
  apply avoidsColoring_of_avoidsThree
  have hN := nonRadoThree_of_not_radoCondition hn
  obtain ⟨hg,H₀,H₁,H₂,gcd⟩ := natAbs_ediv_gcd_coprime hN.h₁
  let g := ((a 0).natAbs.gcd (a 1).natAbs).gcd (a 2).natAbs
  have normalize {x : ℤ} (eq : x=(g:ℤ)*(x/g)) (hx : x.natAbs ≤ M) :
      (x/g).natAbs ≤ M := by
    have E := congrArg Int.natAbs eq
    rw [Int.natAbs_mul,Int.natAbs_natCast] at E
    have G : 1≤g := hg
    calc
      _ = 1*(x/g).natAbs := (one_mul _).symm
      _ ≤ g*(x/g).natAbs := Nat.mul_le_mul_right _ G
      _ ≤ _ := E.ge.trans hx
  have hN' : NonRadoThree (a 0/g) (a 1/g) (a 2/g) := by
    apply nonRadoThree_of_scale (g := (g:ℤ))
    rwa [←H₀,←H₁,←H₂]
  have C := primitive_bounded (M := M) (fun hx hy hz hN ⟨g,x,y,z⟩ =>
    ordered hx hy hz hN (by simpa only [Int.natAbs_neg] using g) x y
      (by simpa only [Int.natAbs_neg] using z)) hN' ⟨gcd,normalize H₀ (h 0),normalize H₁ (h 1),normalize H₂ (h 2)⟩
  have hg0 : (g:ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg)
  exact (congr (congr (congrArg (fun x y z => AvoidsThree x y z 11) H₀) H₁) H₂).mpr
    (avoidsThree_scale hg0 C)

open SubsetSumDivisibility in
/-- Eleven colours suffice for every non-Rado triple of integer coefficients
with absolute values at most one billion. -/
theorem minColours_le_11_of_height_le_10_pow_9 (a : Fin 3 → ℤ) (hn : ¬RadoCondition a)
    (h : ∀ i, (a i).natAbs ≤ 10^9) : minColours a ≤ 11 := by
  apply minColours_le_11_of_ordered_height _ a hn h
  intro x y z hx hxy hz hN gc X Y Z
  by_contra hno
  have g : (x.natAbs.gcd y.natAbs).gcd (-z).natAbs=1 := by simpa only [Int.natAbs_neg] using gc
  have h7 : 7≤x := by
    by_contra! hh
    exact hno (avoidsThree_11_of_min_le_six hx hxy hz hN gc (by omega))
  have d := bounded_subset_sum_divisor hN g hno X Y (by simpa only [Int.natAbs_neg] using Z)
  simp only [Int.natAbs_neg,←sub_eq_add_neg] at d
  have h₁ := Int.natAbs_pos.mpr hN.h₁; have h₂ := Int.natAbs_pos.mpr hN.h₂
  have h₃ := Int.natAbs_pos.mpr (show z≠0 by omega)
  have h₁₂ := Int.natAbs_pos.mpr hN.h₁₂
  have h₁₃ := Int.natAbs_pos.mpr hN.h₁₃; have h₂₃ := Int.natAbs_pos.mpr hN.h₂₃
  have h₁₂₃ := Int.natAbs_pos.mpr hN.h₁₂₃
  simp only [←sub_eq_add_neg] at h₁₃ h₂₃ h₁₂₃
  have X7 : 7≤x.natAbs := by omega
  exact ratio_impossible (by positivity) X7 Z (Nat.le_of_dvd (by positivity) d)
    (compact_or_fourth_power_ratio hx hxy hz hN hno)

end TruthMines.RadoBoundedness
