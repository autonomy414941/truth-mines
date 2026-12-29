module

public import TruthMines.Results.RadoBoundedness.SharedCancellationHeight

/-!
# Shared-prime surplus outside a narrow interval

If the order of a shared pair sum exceeds thirty elevenths of the
common coefficient order, its surplus pays for five powers of the pair
gcd in the twenty-eighth power of the terminal divisor estimate.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness.SharedCancellationHeight

/-- Both coefficients have order `d>0` and their sum has order in
`(8d/3,30d/11]`. -/
def InNarrowBand (p : ℕ) (a b : ℤ) : Prop :=
  0 < vp p a ∧ vp p a=vp p b ∧
    8*vp p a<3*vp p (a+b) ∧ 11*vp p (a+b)≤30*vp p a

private theorem shared_gain {p : ℕ} (hp : p.Prime) {a b c : ℤ}
    (hn : NonRadoThree a b c) (hno : ¬AvoidsThree a b c 11) (sep : ¬InNarrowBand p a b)
    (ha : vp p a≠0) (hb : vp p b≠0) (hc : vp p c=0) :
    vp p a=vp p b ∧ 229*vp p a + 8 + (if p=2 then 48 else 0) ≤ 84*vp p (a+b) := by
  obtain ⟨eq,H⟩ := shared_valuation_bounds_of_not_avoids_11 hp hn hno ha hb hc
  refine ⟨eq,?_⟩
  have hi : 30*vp p a < 11*vp p (a+b) :=
    lt_of_not_ge (fun le => sep ⟨Nat.pos_of_ne_zero ha,eq,H,le⟩)
  by_cases two : p=2
  · subst p
    have S : 9*vp 2 a < 2*vp 2 (a+b) := by
      by_contra! bad
      exact hno (avoidsThree_of_two_equal_two_adic (by decide : 4≤11) hn.h₁ hn.h₂ hn.h₃ hn.h₁₂
        hc (Nat.pos_of_ne_zero ha) eq (by omega))
    simp
    omega
  · simp only [two,ite_false,Nat.add_zero]
    omega

private theorem budget {x y z e f g t v j k l n : ℕ} (hv : v≤1)
    (old : k+v+4*(x+y+z) ≤ 3*(e+f+g+t)+j)
    (fixed : l+8*v ≤ 28*(k+v)) (paid : n ≤ 28*j) (cost : l≤48*k+n)
    (low : x=0 ∨ y=0 ∨ z=0)
    (hxy : x≠0 → y≠0 → z=0 → x=y ∧ 229*x+8+48*k≤84*e)
    (hxz : x≠0 → z≠0 → y=0 → x=z ∧ 229*x+8+48*k≤84*f)
    (hyz : y≠0 → z≠0 → x=0 → y=z ∧ 229*y+8+48*k≤84*g) :
    l+8*v+5*(min x y+min x z+min y z)+112*(x+y+z) ≤ 28*j+84*(e+f+g+t) := by
  by_cases X : x=0 <;> by_cases Y : y=0 <;> by_cases Z : z=0
  · omega
  · omega
  · omega
  · obtain ⟨eq,H⟩ := hyz Y Z X
    omega
  · omega
  · obtain ⟨eq,H⟩ := hxz X Z Y
    omega
  · obtain ⟨eq,H⟩ := hxy X Y Z
    omega
  · omega

private theorem divisor {a b c : ℤ} (hn : NonRadoThree a b c)
    (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1) (hno : ¬AvoidsThree a b c 11)
    (sep : ∀ p : ℕ, p.Prime → ¬(InNarrowBand p a b ∨ InNarrowBand p a c ∨ InNarrowBand p b c))
    {m : ℕ} (hm : Squarefree m) (h30 : 30 ∣ m)
    (hd : m ∣ (a.natAbs*b.natAbs*c.natAbs)*
      ((a+b).natAbs*(a+c).natAbs*(b+c).natAbs*(a+b+c).natAbs)) :
    (2^48*3^20*5^20)*m^8*(pairProduct a.natAbs b.natAbs c.natAbs)^5*
      (a.natAbs*b.natAbs*c.natAbs)^112 ∣
      (3^11*5^5)^28*((a+b).natAbs*(a+c).natAbs*(b+c).natAbs*(a+b+c).natAbs)^84 := by
  have A := Int.natAbs_pos.mpr hn.h₁
  have B := Int.natAbs_pos.mpr hn.h₂
  have C := Int.natAbs_pos.mpr hn.h₃
  have E := Int.natAbs_pos.mpr hn.h₁₂
  have F := Int.natAbs_pos.mpr hn.h₁₃
  have G := Int.natAbs_pos.mpr hn.h₂₃
  have T := Int.natAbs_pos.mpr hn.h₁₂₃
  have ab := Nat.gcd_pos_of_pos_left b.natAbs A
  have ac := Nat.gcd_pos_of_pos_left c.natAbs A
  have bc := Nat.gcd_pos_of_pos_left c.natAbs B
  have mp := Nat.pos_of_ne_zero hm.ne_zero
  unfold pairProduct
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have low := congrArg (fun k : ℕ => k.factorization p) hg
  simp (disch := positivity) [Nat.factorization_gcd,Finsupp.inf_apply] at low
  have hs := (Nat.factorization_le_iff_dvd hm.ne_zero (by positivity)).mpr hd p
  simp (disch := positivity) only [Nat.factorization_mul,Finsupp.add_apply] at hs
  have hv := (Nat.squarefree_iff_factorization_le_one hm.ne_zero).mp hm p
  have prev := SubsetSumDivisibility.terminal_exponent_budget hp hn hg hno hv hs
  have val (q : ℕ) (hq : q.Prime) : q.factorization p = if p=q then 1 else 0 := by
    simp [hq.factorization,Finsupp.single_apply,eq_comm]
  simp (disch := positivity) only [Nat.factorization_gcd,Nat.factorization_mul,Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.inf_apply,Finsupp.smul_apply,smul_eq_mul,
    val 2 (by decide),val 3 (by decide),val 5 (by decide)]
  let j := 11*(if p=3 then 1 else 0)+5*(if p=5 then 1 else 0)
  let k := if p=2 then 1 else 0
  let n := 20*(if p=3 then 1 else 0)+20*(if p=5 then 1 else 0)
  let l := 48*k+20*(if p=3 then 1 else 0)+20*(if p=5 then 1 else 0)
  have old : k + m.factorization p + 4*(vp p a+vp p b+vp p c) ≤
      3*(vp p (a+b)+vp p (a+c)+vp p (b+c)+vp p (a+b+c))+j := by
    dsimp only [k,j]
    split_ifs at * <;> omega
  have one (h : p=2 ∨ p=3 ∨ p=5) : 1≤m.factorization p := by
    have D := (Nat.factorization_le_iff_dvd (by decide) hm.ne_zero).mpr h30 p
    suffices 1 ≤ (30:ℕ).factorization p from this.trans D
    apply (hp.pow_dvd_iff_le_factorization (by decide : (30:ℕ)≠0)).mp
    rcases h with rfl|rfl|rfl <;> decide
  have fixed : l+8*m.factorization p ≤ 28*(k+m.factorization p) := by
    dsimp only [l,k]
    split_ifs <;> omega
  have paid : n ≤ 28*j := by dsimp only [n,j]; omega
  have cost : l ≤ 48*k+n := by dsimp only [l,n]; omega
  have H := sep p hp
  apply budget hv old fixed paid cost low
  · intro x y z
    simpa only [k,apply_ite (fun t : ℕ => 48*t),Nat.mul_one,Nat.mul_zero] using
      shared_gain hp hn hno (fun t => H (Or.inl t)) x y z
  · intro x z y
    simpa only [k,apply_ite (fun t : ℕ => 48*t),Nat.mul_one,Nat.mul_zero] using
      shared_gain hp (nonRadoThree_swap₂₃ hn) (fun h => hno (avoidsThree_swap₂₃ h))
        (fun t => H (Or.inr (Or.inl t))) x z y
  · intro y z x
    simpa only [k,apply_ite (fun t : ℕ => 48*t),Nat.mul_one,Nat.mul_zero] using
      shared_gain hp (nonRadoThree_swap₂₃ (nonRadoThree_swap₁₂ hn))
        (fun h => hno (avoidsThree_swap₁₂ (avoidsThree_swap₂₃ h)))
        (fun t => H (Or.inr (Or.inr t))) y z x

private theorem incompatible {A C Z S U M : ℕ} (apos : 0<A) (zpos : 0<Z) (upos : 0<U)
    (large : 10^16*(172*(3^11*5^5))^28 < M)
    (height : C^7 ≤ 10^16*A^7*U^5)
    (power : M*U^5*Z^112 ≤ (3^11*5^5)^28*S^84)
    (arch : S^3 ≤ 59*Z^4 ∨ A*S^12 ≤ 172^4*C*Z^16) : False := by
  let K : ℕ := 3^11*5^5
  change M*U^5*Z^112 ≤ K^28*S^84 at power
  change 10^16*(172*K)^28 < M at large
  cases arch with
  | inl compact =>
    have h : M*U^5*Z^112 ≤ (K*59)^28*Z^112 := calc
      _ ≤ K^28*S^84 := power
      _ = K^28*(S^3)^28 := by ring
      _ ≤ K^28*(59*Z^4)^28 := by gcongr
      _ = _ := by ring
    have bound := (Nat.mul_le_mul_right_iff (pow_pos zpos 112)).mp h
    have small : (K*59)^28 < M := (show (K*59)^28 ≤ 10^16*(172*K)^28 by decide).trans_lt large
    exact (not_lt_of_ge ((Nat.le_mul_of_pos_right _ (pow_pos upos 5)).trans bound)) small
  | inr cusp =>
    let D := A^7*U^5*Z^112
    have pos : 0<D := by dsimp [D]; positivity
    have H : M*D ≤ (10^16*(172*K)^28)*D := calc
      _ = A^7*(M*U^5*Z^112) := by dsimp [D]; ring
      _ ≤ A^7*(K^28*S^84) := Nat.mul_le_mul_left _ power
      _ = K^28*(A*S^12)^7 := by ring
      _ ≤ K^28*(172^4*C*Z^16)^7 := by gcongr
      _ = (172*K)^28*Z^112*C^7 := by ring
      _ ≤ (172*K)^28*Z^112*(10^16*A^7*U^5) := Nat.mul_le_mul_left _ height
      _ = _ := by dsimp [D]; ring
    exact (not_lt_of_ge ((Nat.mul_le_mul_right_iff pos).mp H)) large

theorem ordered {a b c : ℤ} (ha : 0<a) (hab : a≤b) (hc : 0<c)
    (hn : NonRadoThree a b (-c)) (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1)
    (hno : ¬AvoidsThree a b (-c) 11) {m : ℕ} (hm : Squarefree m) (h30 : 30∣m)
    (hd : m ∣ (a.natAbs*b.natAbs*(-c).natAbs)*
      ((a+b).natAbs*(a+ -c).natAbs*(b+ -c).natAbs*(a+b+ -c).natAbs))
    (large : 10^16*(172*(3^11*5^5))^28 < (2^48*3^20*5^20)*m^8) :
    ∃ p : ℕ, p.Prime ∧ (InNarrowBand p a b ∨ InNarrowBand p a (-c) ∨ InNarrowBand p b (-c)) := by
  by_contra nope
  have sep (p : ℕ) (hp : p.Prime) : ¬(InNarrowBand p a b ∨ InNarrowBand p a (-c) ∨ InNarrowBand p b (-c)) :=
    fun bad => nope ⟨p,hp,bad⟩
  have A := Int.natAbs_pos.mpr hn.h₁
  have B := Int.natAbs_pos.mpr hn.h₂
  have C := Int.natAbs_pos.mpr hc.ne'
  have E := Int.natAbs_pos.mpr hn.h₁₂
  have F := Int.natAbs_pos.mpr hn.h₁₃
  have G := Int.natAbs_pos.mpr hn.h₂₃
  have T := Int.natAbs_pos.mpr hn.h₁₂₃
  simp only [←sub_eq_add_neg] at F G T
  have U := Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left b.natAbs A)
    (Nat.gcd_pos_of_pos_left c.natAbs A)) (Nat.gcd_pos_of_pos_left c.natAbs B)
  change 0<pairProduct a.natAbs b.natAbs c.natAbs at U
  have D := divisor hn (by simpa using hg) hno sep hm h30 hd
  simp only [Int.natAbs_neg,←sub_eq_add_neg] at D
  exact incompatible A (by positivity) U large (height ha hab hc hn hg hno)
    (Nat.le_of_dvd (by positivity) D) (compact_or_fourth_power_ratio ha hab hc hn hno)

end TruthMines.RadoBoundedness.SharedCancellationHeight
