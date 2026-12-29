module

public import TruthMines.Results.RadoBoundedness.PairGcdHeight

/-!
# A necessary interval for cancellation at a shared prime

At a prime dividing two primitive coefficients to order `d`, the order
`s` of their sum satisfies `8d < 3s` if eleven colours fail. If every
such prime also satisfied `11d < 4s`, their aggregate surplus would pay
for the product of all three pair gcds in the subset-sum divisibility.
The real height bound for these gcds rules this out.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness
namespace SharedCancellation

/-- A prime dividing the two coefficients to the same positive order, with
the order of their sum in the interval `(8d/3, 11d/4]`. -/
def InBand (p : ℕ) (a b : ℤ) : Prop :=
  0 < vp p a ∧ vp p a = vp p b ∧
    8*vp p a < 3*vp p (a+b) ∧ 4*vp p (a+b) ≤ 11*vp p a

private def pairProduct (a b c : ℕ) := a.gcd b * a.gcd c * b.gcd c

private theorem budget {x y z e f g t k j v : ℕ} (hv : v≤1)
    (old : v+4*(x+y+z) ≤ j+3*(e+f+g+t))
    (hx : x=0 ∨ y=0 ∨ z=0)
    (hxy : x≠0 → y≠0 → z=0 → x=y ∧ 11*x<4*e)
    (hxz : x≠0 → z≠0 → y=0 → x=z ∧ 11*x<4*f)
    (hyz : y≠0 → z≠0 → x=0 → y=z ∧ 11*y<4*g)
    (hk : k=min x y+min x z+min y z) :
    3*v+k+16*(x+y+z) ≤ 4*j+12*(e+f+g+t) := by
  subst k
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

private theorem strong {p : ℕ} (hp : p.Prime) {a b c : ℤ}
    (hn : NonRadoThree a b c) (hno : ¬AvoidsThree a b c 11) (sep : ¬InBand p a b)
    (ha : vp p a≠0) (hb : vp p b≠0) (hc : vp p c=0) :
    vp p a=vp p b ∧ 11*vp p a < 4*vp p (a+b) := by
  obtain ⟨eq,h⟩ := shared_valuation_bounds_of_not_avoids_11 hp hn hno ha hb hc
  exact ⟨eq,lt_of_not_ge (fun le => sep ⟨Nat.pos_of_ne_zero ha,eq,h,le⟩)⟩

private theorem divisor {a b c : ℤ} (hn : NonRadoThree a b c)
    (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1) (hno : ¬AvoidsThree a b c 11)
    (sep : ∀ p : ℕ, p.Prime → ¬(InBand p a b ∨ InBand p a c ∨ InBand p b c))
    {m : ℕ} (hm : Squarefree m)
    (hd : m ∣ (a.natAbs*b.natAbs*c.natAbs)*
      ((a+b).natAbs*(a+c).natAbs*(b+c).natAbs*(a+b+c).natAbs)) :
    m^3 * pairProduct a.natAbs b.natAbs c.natAbs * (a.natAbs*b.natAbs*c.natAbs)^16 ∣
      (3^11*5^5)^4 * ((a+b).natAbs*(a+c).natAbs*(b+c).natAbs*(a+b+c).natAbs)^12 := by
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
  let K : ℕ := 3^11*5^5
  have hK : 0<K := by decide
  have mp := Nat.pos_of_ne_zero hm.ne_zero
  have d := SubsetSumRadical.terminal_divisor_budget hn hg hno hm hd
  unfold pairProduct
  change m^3 * _ * _ ∣ K^4 * _
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  by_cases hp : p.Prime
  · have prev := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr d p
    change (_ : ℕ) ≤ (K * _).factorization p at prev
    have low := congrArg (fun n : ℕ => n.factorization p) hg
    simp (disch := positivity) [Nat.factorization_gcd,Finsupp.inf_apply] at low
    simp (disch := positivity) only [Nat.factorization_gcd,Nat.factorization_mul,
      Nat.factorization_pow,Finsupp.inf_apply,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at prev ⊢
    have H := sep p hp
    apply budget ((Nat.squarefree_iff_factorization_le_one hm.ne_zero).mp hm p)
      (by omega) low _ _ _ rfl
    · exact strong hp hn hno (fun h => H (Or.inl h))
    · exact strong hp (nonRadoThree_swap₂₃ hn) (fun h => hno (avoidsThree_swap₂₃ h))
        (fun h => H (Or.inr (Or.inl h)))
    · exact strong hp (nonRadoThree_swap₂₃ (nonRadoThree_swap₁₂ hn))
        (fun h => hno (avoidsThree_swap₁₂ (avoidsThree_swap₂₃ h))) (fun h => H (Or.inr (Or.inr h)))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- The two coprime pair gcds incident to the smallest coefficient both divide it. -/
theorem aspect_le_minimum {a b c : ℤ} (ha : 0<a) (hab : a≤b) (hc : 0<c)
    (hn : NonRadoThree a b (-c)) (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1)
    (hno : ¬AvoidsThree a b (-c) 11) :
    c.natAbs ≤ 272*a.natAbs*(PairGcdHeight.pairMinimum a b c)^3 := by
  let g := PairGcdHeight.pairMinimum a b c
  have sq := PairGcdHeight.height_le ha hab hc hn hg hno
  have cb : c.natAbs ≤ 272*g^5 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    calc
      _ ≤ (max b.natAbs c.natAbs)^2 := Nat.pow_le_pow_left (le_max_right ..) _
      _ ≤ 73728*g^10 := sq
      _ ≤ (272*g^5)^2 := by rw [mul_pow,←pow_mul]; exact Nat.mul_le_mul_right _ (by decide)
  have cop : (a.natAbs.gcd b.natAbs).Coprime (a.natAbs.gcd c.natAbs) := by
    apply Nat.dvd_one.mp
    rw [←hg]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..))
  have pos := Int.natAbs_pos.mpr ha.ne'
  have dvd := cop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..)
  have L : (a.natAbs.gcd b.natAbs)*(a.natAbs.gcd c.natAbs) ≤ a.natAbs := Nat.le_of_dvd pos dvd
  have s₁ : g ≤ a.natAbs.gcd b.natAbs := min_le_left ..
  have s₂ : g ≤ a.natAbs.gcd c.natAbs := (min_le_right ..).trans (min_le_left ..)
  have a₂ : g*g ≤ a.natAbs := (Nat.mul_le_mul s₁ s₂).trans L
  calc
    _ ≤ 272*g^5 := cb
    _ = 272*(g*g)*g^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a₂)

private theorem height_factor {a b c : ℤ} (ha : 0<a) (hab : a≤b) (hc : 0<c)
    (hn : NonRadoThree a b (-c)) (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1)
    (hno : ¬AvoidsThree a b (-c) 11) :
    c.natAbs ≤ 272*a.natAbs*pairProduct a.natAbs b.natAbs c.natAbs := by
  let g := PairGcdHeight.pairMinimum a b c
  have s₁ : g ≤ a.natAbs.gcd b.natAbs := min_le_left ..
  have s₂ : g ≤ a.natAbs.gcd c.natAbs := (min_le_right ..).trans (min_le_left ..)
  have s₃ : g ≤ b.natAbs.gcd c.natAbs := (min_le_right ..).trans (min_le_right ..)
  apply (aspect_le_minimum ha hab hc hn hg hno).trans
  apply Nat.mul_le_mul_left
  change g^3 ≤ _
  simpa only [pow_succ,pow_zero,one_mul,pairProduct] using Nat.mul_le_mul (Nat.mul_le_mul s₁ s₂) s₃

private theorem primorial_value : primorial 79 = 3217644767340672907899084554130 := by decide

/-- A divisor surplus exceeding the archimedean cost contradicts the height estimate. -/
theorem incompatible {M A C Z S U : ℕ} (apos : 0<A) (zpos : 0<Z) (upos : 0<U)
    (large : 272*172^4*(3^11*5^5)^4 < M)
    (height : C ≤ 272*A*U)
    (power : M*U*Z^16 ≤ (3^11*5^5)^4*S^12)
    (arch : S^3 ≤ 59*Z^4 ∨ A*S^12 ≤ 172^4*C*Z^16) : False := by
  let K : ℕ := 3^11*5^5
  change M*U*Z^16 ≤ K^4*S^12 at power
  change 272*172^4*K^4 < M at large
  cases arch with
  | inl compact =>
    have h : M*U*Z^16 ≤ K^4*59^4*Z^16 := calc
      _ ≤ K^4*S^12 := power
      _ = K^4*(S^3)^4 := by ring
      _ ≤ K^4*(59*Z^4)^4 := by gcongr
      _ = _ := by ring
    have bound := (Nat.mul_le_mul_right_iff (pow_pos zpos 16)).mp h
    have small : K^4*59^4 < M := (show K^4*59^4 ≤ 272*172^4*K^4 by decide).trans_lt large
    exact (not_lt_of_ge ((Nat.le_mul_of_pos_right _ upos).trans bound)) small
  | inr cusp =>
    let D := U*A*Z^16
    have dpos : 0<D := Nat.mul_pos (Nat.mul_pos upos apos) (pow_pos zpos 16)
    have h : M*D ≤ (272*172^4*K^4)*D := calc
      _ = A*(M*U*Z^16) := by dsimp [D]; ring
      _ ≤ A*(K^4*S^12) := Nat.mul_le_mul_left _ power
      _ = K^4*(A*S^12) := by ring
      _ ≤ K^4*(172^4*C*Z^16) := Nat.mul_le_mul_left _ cusp
      _ ≤ K^4*(172^4*(272*A*U)*Z^16) := by gcongr
      _ = _ := by dsimp [D]; ring
    exact (not_lt_of_ge ((Nat.mul_le_mul_right_iff dpos).mp h)) large

private theorem ordered {a b c : ℤ} (ha : 0<a) (hab : a≤b) (hc : 0<c)
    (hn : NonRadoThree a b (-c)) (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1)
    (hno : ¬AvoidsThree a b (-c) 11) {m : ℕ} (hm : Squarefree m)
    (hd : m ∣ (a.natAbs*b.natAbs*(-c).natAbs)*
      ((a+b).natAbs*(a+ -c).natAbs*(b+ -c).natAbs*(a+b+ -c).natAbs))
    (large : 272*172^4*(3^11*5^5)^4 < m^3) :
    ∃ p : ℕ, p.Prime ∧ (InBand p a b ∨ InBand p a (-c) ∨ InBand p b (-c)) := by
  by_contra nope
  have sep (p : ℕ) (hp : p.Prime) : ¬(InBand p a b ∨ InBand p a (-c) ∨ InBand p b (-c)) :=
    fun bad => nope ⟨p,hp,bad⟩
  let Z := a.natAbs*b.natAbs*c.natAbs
  let S := (a+b).natAbs*(a-c).natAbs*(b-c).natAbs*(a+b-c).natAbs
  let U := pairProduct a.natAbs b.natAbs c.natAbs
  let K : ℕ := 3^11*5^5
  have A := Int.natAbs_pos.mpr hn.h₁
  have B := Int.natAbs_pos.mpr hn.h₂
  have C := Int.natAbs_pos.mpr hc.ne'
  have E := Int.natAbs_pos.mpr hn.h₁₂
  have F := Int.natAbs_pos.mpr hn.h₁₃
  have G := Int.natAbs_pos.mpr hn.h₂₃
  have T := Int.natAbs_pos.mpr hn.h₁₂₃
  simp only [←sub_eq_add_neg] at F G T
  have zpos : 0<Z := by dsimp [Z]; positivity
  have spos : 0<S := by dsimp [S]; positivity
  have upos : 0<U := Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ A)
    (Nat.gcd_pos_of_pos_left _ A)) (Nat.gcd_pos_of_pos_left _ B)
  have hg' : (a.natAbs.gcd b.natAbs).gcd (-c).natAbs=1 := by simpa only [Int.natAbs_neg] using hg
  have div := divisor hn hg' hno sep hm hd
  simp only [Int.natAbs_neg,←sub_eq_add_neg] at div
  change m^3*U*Z^16 ∣ K^4*S^12 at div
  have hK : 0<K := by decide
  have power := Nat.le_of_dvd (Nat.mul_pos (pow_pos hK 4) (pow_pos spos 12)) div
  exact incompatible A zpos upos large (height_factor ha hab hc hn hg hno) power
    (compact_or_fourth_power_ratio ha hab hc hn hno)

/-- Some pair in every primitive ordered obstruction has a shared prime with
cancellation in the specified interval. -/
theorem exists_prime_in_band {a b c : ℤ} (ha : 0<a) (hab : a≤b) (hc : 0<c)
    (hn : NonRadoThree a b (-c)) (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1)
    (hno : ¬AvoidsThree a b (-c) 11) :
    ∃ p : ℕ, p.Prime ∧ (InBand p a b ∨ InBand p a (-c) ∨ InBand p b (-c)) := by
  apply ordered ha hab hc hn hg hno (squarefree_primorial 79)
    (QuadraticAbc.primorial_79_dvd hno)
  rw [primorial_value]
  decide

private theorem band_comm {p : ℕ} {a b : ℤ} : InBand p a b ↔ InBand p b a := by
  unfold InBand
  rw [add_comm b a]
  omega

private theorem band_neg {p : ℕ} {a b : ℤ} : InBand p (-a) (-b) ↔ InBand p a b := by
  simp only [InBand,←neg_add,vp_neg]

private def condition (a b c : ℤ) : Prop :=
  (a.natAbs.gcd b.natAbs).gcd c.natAbs=1 ∧
    ∀ p : ℕ, p.Prime → ¬(InBand p a b ∨ InBand p a c ∨ InBand p b c)

theorem avoids_of_no_prime_in_band {a b c : ℤ} (hn : NonRadoThree a b c)
    (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1)
    (sep : ∀ p : ℕ, p.Prime → ¬(InBand p a b ∨ InBand p a c ∨ InBand p b c)) :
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
    obtain ⟨p,hp,bad⟩ := exists_prime_in_band hx hxy hz hN (by simpa using G) hno
    exact H p hp bad

end SharedCancellation
open SharedCancellation

/-- Eleven colours suffice unless two primitive coefficients have equal
positive prime orders and their signed sum has order in `(8d/3,11d/4]`. -/
theorem minColours_le_11_of_no_shared_cancellation (a : Fin 3 → ℤ) (hn : ¬RadoCondition a)
    (h : let g := ((a 0).natAbs.gcd (a 1).natAbs).gcd (a 2).natAbs
         ∀ p : ℕ, p.Prime → ∀ i j : Fin 3, i ≠ j →
           ¬InBand p (a i / (g:ℤ)) (a j / (g:ℤ))) : minColours a ≤ 11 := by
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

/-- When every pair gcd of normalized coefficients is fourth-power-free,
eleven colours suffice. Singleton prime powers have unrestricted order. -/
theorem minColours_le_11_of_fourth_power_free_pair_gcds (a : Fin 3 → ℤ) (hn : ¬RadoCondition a)
    (h : let g := ((a 0).natAbs.gcd (a 1).natAbs).gcd (a 2).natAbs
         ∀ p : ℕ, p.Prime → ∀ i j : Fin 3, i ≠ j →
           ¬p^4 ∣ (a i / (g:ℤ)).natAbs.gcd (a j / (g:ℤ)).natAbs) : minColours a ≤ 11 := by
  apply minColours_le_11_of_no_shared_cancellation a hn
  intro g p hp i j ne band
  obtain ⟨pos,eq,lo,hi⟩ := band
  have four : 4 ≤ vp p (a i/(g:ℤ)) := by omega
  have dvd (n : ℤ) (ord : 4 ≤ vp p n) : p^4 ∣ n.natAbs := by
    by_cases zero : n.natAbs=0
    · simp [zero]
    · exact (hp.pow_dvd_iff_le_factorization zero).mpr ord
  exact h p hp i j ne (Nat.dvd_gcd (dvd _ four) (dvd _ (eq ▸ four)))

end TruthMines.RadoBoundedness
