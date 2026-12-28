module

public import TruthMines.Results.RadoBoundedness.PairGcdHeight

/-!
# Three shared primes with limited cancellation

In a primitive eleven-colour obstruction every pair of coefficients must
have its own prime where the order of the pair sum is at most three times
the common coefficient order. Otherwise the terminal divisor gains the
entire gcd of that pair, which exceeds the available archimedean surplus.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness
namespace ThreeSharedPrimes

/-- A shared prime whose pair sum has order in the range giving the circular
twelve-colour construction. -/
def Supported (a b : ℤ) : Prop := ∃ p : ℕ, p.Prime ∧ 0<vp p a ∧
  vp p a=vp p b ∧ 8*vp p a<3*vp p (a+b) ∧ vp p (a+b)≤3*vp p a

private theorem divisor {a b c : ℤ} (hn : NonRadoThree a b c)
    (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1) (hno : ¬AvoidsThree a b c 11)
    (absent : ¬ Supported a b) :
    primorial 79*(a.natAbs.gcd b.natAbs)*(a.natAbs*b.natAbs*c.natAbs)^4 ∣
      (3^11*5^5)*((a+b).natAbs*(a+c).natAbs*(b+c).natAbs*(a+b+c).natAbs)^3 := by
  have A := Int.natAbs_pos.mpr hn.h₁
  have B := Int.natAbs_pos.mpr hn.h₂
  have C := Int.natAbs_pos.mpr hn.h₃
  have E := Int.natAbs_pos.mpr hn.h₁₂
  have F := Int.natAbs_pos.mpr hn.h₁₃
  have G := Int.natAbs_pos.mpr hn.h₂₃
  have T := Int.natAbs_pos.mpr hn.h₁₂₃
  have ab := Nat.gcd_pos_of_pos_left b.natAbs A
  have hm := squarefree_primorial 79
  have mp := Nat.pos_of_ne_zero hm.ne_zero
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have low := congrArg (fun k : ℕ => k.factorization p) hg
  simp (disch := positivity) [Nat.factorization_gcd,Finsupp.inf_apply] at low
  have X : vp p a=0 ∨ vp p b=0 ∨ vp p c=0 := low
  have hs := (Nat.factorization_le_iff_dvd hm.ne_zero (by positivity)).mpr
    (QuadraticAbc.primorial_79_dvd hno) p
  simp (disch := positivity) only [Nat.factorization_mul,Finsupp.add_apply] at hs
  have hv := (Nat.squarefree_iff_factorization_le_one hm.ne_zero).mp hm p
  have prev := SubsetSumDivisibility.terminal_exponent_budget hp hn hg hno hv hs
  have val (q : ℕ) (hq : q.Prime) : q.factorization p = if p=q then 1 else 0 := by
    simp [hq.factorization,Finsupp.single_apply,eq_comm]
  simp (disch := positivity) only [Nat.factorization_gcd,Nat.factorization_mul,Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.inf_apply,Finsupp.smul_apply,smul_eq_mul,val 3 (by decide),val 5 (by decide)]
  change (primorial 79).factorization p+min (vp p a) (vp p b)+4*(vp p a+vp p b+vp p c) ≤
    _+3*(vp p (a+b)+vp p (a+c)+vp p (b+c)+vp p (a+b+c))
  by_cases zero : vp p a=0 ∨ vp p b=0
  · split_ifs at * <;> omega
  · obtain ⟨eq,H⟩ := shared_valuation_bounds_of_not_avoids_11 hp hn hno (by omega) (by omega) (by omega)
    have hi : 3*vp p a<vp p (a+b) := lt_of_not_ge (fun le => absent ⟨p,hp,by omega,eq,H,le⟩)
    omega

private theorem absorb {H a g : ℕ} (large : 10^126<H)
    (coef : H^11≤40^11*a^29) (pair : H^2≤73728*g^10) : H≤a*g^4 := by
  have pos : 0<H := by omega
  have small : H≤a^3 := by
    by_contra! bad
    have bound : H^4*H^29 ≤ 40^33*H^29 := calc
      _ = (H^11)^3 := by ring
      _ ≤ (40^11*a^29)^3 := Nat.pow_le_pow_left coef 3
      _ = 40^33*(a^3)^29 := by ring
      _ ≤ _ := by gcongr
    have := (Nat.mul_le_mul_right_iff (pow_pos pos 29)).mp bound
    exact (by decide : ¬(10^126:ℕ)^4≤40^33) ((Nat.pow_le_pow_left large.le 4).trans this)
  have shared : H≤g^6 := by
    by_contra! bad
    have bound : H*H^5 ≤ 73728^3*H^5 := calc
      _ = (H^2)^3 := by ring
      _ ≤ (73728*g^10)^3 := Nat.pow_le_pow_left pair 3
      _ = 73728^3*(g^6)^5 := by ring
      _ ≤ _ := by gcongr
    have := (Nat.mul_le_mul_right_iff (pow_pos pos 5)).mp bound
    omega
  apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
  calc
    H^3 = H*H^2 := by ring
    _ ≤ a^3*(g^6)^2 := Nat.mul_le_mul small (Nat.pow_le_pow_left shared 2)
    _ = _ := by ring

private theorem incompatible {a c Z S g : ℕ} (A : 0<a) (zpos : 0<Z) (gp : 0<g)
    (height : c≤a*g^4) (d : primorial 79*g*Z^4 ≤ (3^11*5^5)*S^3)
    (arch : S^3 ≤ 59*Z^4 ∨ a*S^12 ≤ 172^4*c*Z^16) : False := by
  let K : ℕ := 3^11*5^5
  change primorial 79*g*Z^4 ≤ K*S^3 at d
  have big : 172*K<primorial 79 := by decide
  rcases arch with easy|hard
  · have bound : primorial 79*g*Z^4 ≤ (K*59)*Z^4 := calc
      _ ≤ K*S^3 := d
      _ ≤ K*(59*Z^4) := Nat.mul_le_mul_left _ easy
      _ = _ := by ring
    have H := (Nat.le_mul_of_pos_right (primorial 79) gp).trans
      ((Nat.mul_le_mul_right_iff (pow_pos zpos 4)).mp bound)
    omega
  · let D := a*g^4*Z^16
    have pos : 0<D := by dsimp only [D]; positivity
    have bound : (primorial 79)^4*D ≤ (172*K)^4*D := calc
      _ = a*(primorial 79*g*Z^4)^4 := by dsimp only [D]; ring
      _ ≤ a*(K*S^3)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left d 4)
      _ = K^4*(a*S^12) := by ring
      _ ≤ K^4*(172^4*c*Z^16) := Nat.mul_le_mul_left _ hard
      _ ≤ K^4*(172^4*(a*g^4)*Z^16) := by gcongr
      _ = _ := by dsimp only [D]; ring
    exact (not_lt_of_ge ((Nat.mul_le_mul_right_iff pos).mp bound)) (Nat.pow_lt_pow_left big (by decide))

/-- Each of the three signed coefficient pairs must have a supporting prime. -/
theorem ordered {a b c : ℤ} (ha : 0<a) (hab : a≤b) (hc : 0<c)
    (hn : NonRadoThree a b (-c)) (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1)
    (hno : ¬AvoidsThree a b (-c) 11) : Supported a b ∧ Supported a (-c) ∧ Supported b (-c) := by
  let g := PairGcdHeight.pairMinimum a b c
  have posB := ha.trans_le hab
  have coef := coefficient_height_of_not_avoids_11 ha hab hc hn hg hno
  have H : (max b.natAbs c.natAbs)^11 ≤ 40^11*a.natAbs^29 := by
    zify
    rw [abs_of_pos posB,abs_of_pos hc,abs_of_pos ha]
    exact coef.trans (by gcongr; exact min_le_left ..)
  have height : c.natAbs≤a.natAbs*g^4 := (le_max_right ..).trans
    (absorb (QuadraticAbc.cusp_bounds ha hab hc hn hg hno).1 H (PairGcdHeight.height_le ha hab hc hn hg hno))
  have A := Int.natAbs_pos.mpr ha.ne'
  have B := Int.natAbs_pos.mpr posB.ne'
  have C := Int.natAbs_pos.mpr hc.ne'
  have E := Int.natAbs_pos.mpr hn.h₁₂
  have F := Int.natAbs_pos.mpr hn.h₁₃
  have G := Int.natAbs_pos.mpr hn.h₂₃
  have T := Int.natAbs_pos.mpr hn.h₁₂₃
  simp only [←sub_eq_add_neg] at F G T
  have arch := compact_or_fourth_power_ratio ha hab hc hn hno
  have no {k : ℕ} (hk : g≤k) (pos : 0<k)
      (d : primorial 79*k*(a.natAbs*b.natAbs*c.natAbs)^4 ∣
        (3^11*5^5)*((a+b).natAbs*(a-c).natAbs*(b-c).natAbs*(a+b-c).natAbs)^3) : False :=
    incompatible A (by positivity) pos (height.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 4)))
      (Nat.le_of_dvd (by positivity) d) arch
  constructor
  · by_contra absent
    apply no (min_le_left ..) (Nat.gcd_pos_of_pos_left _ A)
    simpa only [Int.natAbs_neg,←sub_eq_add_neg] using divisor hn (by simpa using hg) hno absent
  constructor
  · by_contra absent
    apply no ((min_le_right ..).trans (min_le_left ..)) (Nat.gcd_pos_of_pos_left _ A)
    have D := divisor (nonRadoThree_swap₂₃ hn)
      (by simpa only [Int.natAbs_neg,Nat.gcd_comm,Nat.gcd_assoc,Nat.gcd_left_comm] using hg)
      (fun h => hno (avoidsThree_swap₂₃ h)) absent
    simp only [sub_eq_add_neg]
    simpa only [Int.natAbs_neg,mul_comm,mul_assoc,mul_left_comm,add_comm,add_assoc,add_left_comm] using D
  · by_contra absent
    apply no ((min_le_right ..).trans (min_le_right ..)) (Nat.gcd_pos_of_pos_left _ B)
    have D := divisor (nonRadoThree_swap₂₃ (nonRadoThree_swap₁₂ hn))
      (by simpa only [Int.natAbs_neg,Nat.gcd_comm,Nat.gcd_assoc,Nat.gcd_left_comm] using hg)
      (fun h => hno (avoidsThree_swap₁₂ (avoidsThree_swap₂₃ h))) absent
    simp only [sub_eq_add_neg]
    simpa only [Int.natAbs_neg,mul_comm,mul_assoc,mul_left_comm,add_comm,add_assoc,add_left_comm] using D


private theorem supported_comm {a b : ℤ} : Supported a b ↔ Supported b a := by
  have symm {x y : ℤ} : Supported x y → Supported y x := by
    rintro ⟨p,hp,pos,eq,lo,hi⟩
    exact ⟨p,hp,eq ▸ pos,eq.symm,by rwa [add_comm y x,←eq],by rwa [add_comm y x,←eq]⟩
  exact ⟨symm,symm⟩

private theorem supported_neg {a b : ℤ} : Supported (-a) (-b) ↔ Supported a b := by
  simp only [Supported,←neg_add,vp_neg]

private def condition (a b c : ℤ) : Prop :=
  (a.natAbs.gcd b.natAbs).gcd c.natAbs=1 ∧ ¬(Supported a b ∧ Supported a c ∧ Supported b c)

/-- The three pair conditions hold simultaneously for arbitrary signed primitive coefficients. -/
theorem necessary {a b c : ℤ} (hn : NonRadoThree a b c)
    (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1) (hno : ¬AvoidsThree a b c 11) :
    Supported a b ∧ Supported a c ∧ Supported b c := by
  by_contra h
  apply hno
  apply avoidsThree_of_ordered_condition (P := condition) _ _ _ _ hn ⟨hg,h⟩
  · rintro x y z ⟨G,H⟩
    exact ⟨by simpa only [Nat.gcd_comm y.natAbs x.natAbs] using G,
      fun ⟨e,f,g⟩ => H ⟨supported_comm.mp e,g,f⟩⟩
  · rintro x y z ⟨G,H⟩
    exact ⟨by simpa only [Nat.gcd_assoc,Nat.gcd_comm,Nat.gcd_left_comm] using G,
      fun ⟨e,f,g⟩ => H ⟨f,e,supported_comm.mp g⟩⟩
  · intro x y z H
    simpa only [condition,Int.natAbs_neg,supported_neg] using H
  · rintro x y z hx hxy hz hN ⟨G,H⟩
    by_contra no
    exact H (ordered hx hxy hz hN (by simpa using G) no)

end ThreeSharedPrimes

/-- Eleven colours suffice whenever any one of the three primitive coefficient
pairs has no shared prime in the circular twelve-colour range. -/
theorem minColours_le_11_of_missing_shared_prime (a : Fin 3 → ℤ) (hn : ¬RadoCondition a)
    (h : let g := ((a 0).natAbs.gcd (a 1).natAbs).gcd (a 2).natAbs
         let b := fun i => a i / (g:ℤ)
         ¬(ThreeSharedPrimes.Supported (b 0) (b 1) ∧ ThreeSharedPrimes.Supported (b 0) (b 2) ∧
           ThreeSharedPrimes.Supported (b 1) (b 2))) : minColours a ≤ 11 := by
  apply minColours_le_of_avoids
  apply avoidsColoring_of_avoidsThree
  have hN := nonRadoThree_of_not_radoCondition hn
  obtain ⟨hg,E,F,G,hgcd⟩ := natAbs_ediv_gcd_coprime hN.h₁ (a₂ := a 1) (a₃ := a 2)
  let g := ((a 0).natAbs.gcd (a 1).natAbs).gcd (a 2).natAbs
  let b := fun i => a i / (g:ℤ)
  have hN' : NonRadoThree (b 0) (b 1) (b 2) := by
    apply nonRadoThree_of_scale (g := (g:ℤ))
    rwa [←E,←F,←G]
  have col : AvoidsThree (b 0) (b 1) (b 2) 11 := by
    by_contra no
    exact h (ThreeSharedPrimes.necessary hN' hgcd no)
  exact (congr (congr (congrArg (fun x y z => AvoidsThree x y z 11) E) F) G).mpr
    (avoidsThree_scale (Nat.cast_ne_zero.mpr hg.ne') col)

end TruthMines.RadoBoundedness
