module

public import TruthMines.Results.RadoBoundedness.SeventhPowerPairGcd
public import TruthMines.Results.RadoBoundedness.ThreeSharedPrimes
public import TruthMines.Results.RadoBoundedness.SharedCancellation

/-!
# A strict cancellation interval at each coefficient pair

A prime at either of the other two pairs contributes to the same subset-sum
divisor as the chosen pair gcd. These contributions remove the endpoint
where the pair sum has order exactly three times the coefficient order.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness
namespace StrictSharedPairs

/-- A shared prime with pair-sum order strictly between eight thirds and
three times the coefficient order. -/
def Supported (a b : ℤ) : Prop := ∃ p : ℕ, p.Prime ∧ 0<vp p a ∧
  vp p a=vp p b ∧ 8*vp p a<3*vp p (a+b) ∧ vp p (a+b)<3*vp p a

private def weight (p : ℕ) := if p ≤ 5 then 3 else 1
private def base (p : ℕ) := if p=2 then 2 else if p=3 ∨ p=5 then 1 else 0
private def cost (p : ℕ) := if p=3 then 11 else if p=5 then 5 else 0

private theorem weight_lower {p : ℕ} (hp : p.Prime) : 7 ≤ p^weight p := by
  have := hp.two_le
  by_cases h : p≤5
  · simp only [weight,h,ite_true]
    exact (by decide : 7≤2^3).trans (Nat.pow_le_pow_left this 3)
  · have : p≠6 := fun e => (by decide : ¬Nat.Prime 6) (e ▸ hp)
    simp [weight,h]; omega

private theorem shared {p : ℕ} (hp : p.Prime) {a b c : ℤ}
    (hn : NonRadoThree a b c) (hno : ¬AvoidsThree a b c 11)
    (ha : vp p a≠0) (hb : vp p b≠0) (hc : vp p c=0) :
    vp p a=vp p b ∧
    base p + weight p + 8*vp p a ≤ cost p + 3*vp p (a+b) ∧
    (¬Supported a b → base p + 9*vp p a ≤ cost p + 3*vp p (a+b)) := by
  obtain ⟨eq,H⟩ := shared_valuation_bounds_of_not_avoids_11 hp hn hno ha hb hc
  have strict (none : ¬Supported a b) : 3*vp p a ≤ vp p (a+b) :=
    le_of_not_gt (fun h => none ⟨p,hp,by omega,eq,H,h⟩)
  by_cases two : p=2
  · subst p
    have big : 9*vp 2 a < 2*vp 2 (a+b) := by
      by_contra! small
      exact hno (avoidsThree_of_two_equal_two_adic (by decide : 4≤11) hn.h₁ hn.h₂ hn.h₃ hn.h₁₂
        hc (by omega) eq (by omega))
    norm_num [base,weight,cost]
    exact ⟨eq,by omega,fun _ => by omega⟩
  have cases : p=3 ∨ p=5 ∨ 7≤p := by
    by_contra! small
    have bound : p≤6 := by omega
    interval_cases p <;> norm_num at *
  rcases cases with rfl|rfl|seven
  · norm_num [base,weight,cost]
    exact ⟨eq,by omega,fun h => by have := strict h; omega⟩
  · norm_num [base,weight,cost]
    exact ⟨eq,by omega,fun h => by have := strict h; omega⟩
  · simp only [base,weight,cost,two,show p≠3 by omega,show p≠5 by omega,
      show ¬p≤5 by omega,or_self,ite_false,Nat.zero_add]
    exact ⟨eq,by omega,fun h => by have := strict h; omega⟩

private theorem divisor {a b c : ℤ} (hn : NonRadoThree a b c)
    (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1) (hno : ¬AvoidsThree a b c 11)
    (none : ¬Supported a b) :
    ∃ n : ℕ, 2940 ≤ n ∧ n*(a.natAbs.gcd b.natAbs)*(a.natAbs*b.natAbs*c.natAbs)^4 ∣
      (3^11*5^5)*((a+b).natAbs*(a+c).natAbs*(b+c).natAbs*(a+b+c).natAbs)^3 := by
  obtain ⟨_,⟨q,hq,qa,qac,_,_⟩,⟨r,hr,rb,rbc,_,_⟩⟩ := ThreeSharedPrimes.necessary hn hg hno
  refine ⟨(2^2*3*5)*(q^weight q*r^weight r),
    Nat.mul_le_mul_left (2^2*3*5) (Nat.mul_le_mul (weight_lower hq) (weight_lower hr)),?_⟩
  have A := Int.natAbs_pos.mpr hn.h₁
  have B := Int.natAbs_pos.mpr hn.h₂
  have C := Int.natAbs_pos.mpr hn.h₃
  have E := Int.natAbs_pos.mpr hn.h₁₂
  have F := Int.natAbs_pos.mpr hn.h₁₃
  have G := Int.natAbs_pos.mpr hn.h₂₃
  have T := Int.natAbs_pos.mpr hn.h₁₂₃
  have ab := Nat.gcd_pos_of_pos_left b.natAbs A
  have qp := hq.pos
  have rp := hr.pos
  have d30 : 30 ∣ (a.natAbs*b.natAbs*c.natAbs)*((a+b).natAbs*(a+c).natAbs*(b+c).natAbs*(a+b+c).natAbs) :=
    (show 30 ∣ primorial 79 by decide).trans (QuadraticAbc.primorial_79_dvd hno)
  have old := SubsetSumRadical.terminal_divisor_budget hn hg hno (show Squarefree 30 from (show primorial 5=30 by decide) ▸ squarefree_primorial 5) d30
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have low := congrArg (fun k : ℕ => k.factorization p) hg
  simp (disch := positivity) [Nat.factorization_gcd,Finsupp.inf_apply] at low
  have X : vp p a=0 ∨ vp p b=0 ∨ vp p c=0 := low
  have prev := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr old p
  rw [show (30:ℕ)=2*3*5 by decide] at prev
  have val (s : ℕ) (hs : s.Prime) : s.factorization p = if p=s then 1 else 0 := by
    simp [hs.factorization,Finsupp.single_apply,eq_comm]
  simp (disch := positivity) only [Nat.factorization_gcd,Nat.factorization_mul,Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.inf_apply,Finsupp.smul_apply,smul_eq_mul,val 2 (by decide),
    val 3 (by decide),val 5 (by decide),val q hq,val r hr] at prev ⊢
  let z := vp p a+vp p b+vp p c
  let s := vp p (a+b)+vp p (a+c)+vp p (b+c)+vp p (a+b+c)
  have rhs : 11*(if p=3 then 1 else 0)+5*(if p=5 then 1 else 0)=cost p := by
    unfold cost; split_ifs <;> omega
  have lhs : 2*(if p=2 then 1 else 0)+(if p=3 then 1 else 0)+(if p=5 then 1 else 0)=base p := by
    unfold base; split_ifs <;> omega
  change _ + _ + min (vp p a) (vp p b) + 4*z ≤ _ + 3*s
  rw [lhs,rhs]
  have baseline : base p + 4*z ≤ cost p +3*s := by
    rw [←lhs,←rhs]
    dsimp only [s,z,vp]
    omega
  by_cases PQ : p=q
  · subst q
    have bc : vp p b=0 := by omega
    have PR : p≠r := by rintro rfl; omega
    have gain := shared hp (nonRadoThree_swap₂₃ hn) (fun h => hno (avoidsThree_swap₂₃ h))
      (by omega : vp p a≠0) (by omega : vp p c≠0) bc
    simp only [ite_true,PR,ite_false,mul_one,mul_zero,Nat.add_zero,bc,Nat.min_zero]
    dsimp only [s,z]
    omega
  by_cases PR : p=r
  · subst r
    have ac : vp p a=0 := by omega
    have gain := shared hp (nonRadoThree_swap₂₃ (nonRadoThree_swap₁₂ hn))
      (fun h => hno (avoidsThree_swap₁₂ (avoidsThree_swap₂₃ h)))
      (by omega : vp p b≠0) (by omega : vp p c≠0) ac
    simp only [PQ,ite_false,ite_true,mul_one,mul_zero,Nat.zero_add,ac,Nat.zero_min,Nat.add_zero]
    dsimp only [s,z]
    omega
  simp only [PQ,PR,ite_false,mul_zero,Nat.add_zero]
  by_cases zero : vp p a=0 ∨ vp p b=0
  · omega
  · obtain ⟨eq,_,h⟩ := shared hp hn hno (by omega) (by omega) (by omega)
    have gain := h none
    dsimp only [s,z]
    omega

private theorem ordered {a b c : ℤ} (ha : 0<a) (hab : a≤b) (hc : 0<c)
    (hn : NonRadoThree a b (-c)) (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1)
    (hno : ¬AvoidsThree a b (-c) 11) : Supported a b ∧ Supported a (-c) ∧ Supported b (-c) := by
  let g := PairGcdHeight.pairMinimum a b c
  let Z := a.natAbs*b.natAbs*c.natAbs
  let S := (a+b).natAbs*(a-c).natAbs*(b-c).natAbs*(a+b-c).natAbs
  let K : ℕ := 3^11*5^5
  have A := Int.natAbs_pos.mpr ha.ne'
  have B := Int.natAbs_pos.mpr (ha.trans_le hab).ne'
  have C := Int.natAbs_pos.mpr hc.ne'
  have E := Int.natAbs_pos.mpr hn.h₁₂
  have F := Int.natAbs_pos.mpr hn.h₁₃
  have G := Int.natAbs_pos.mpr hn.h₂₃
  have T := Int.natAbs_pos.mpr hn.h₁₂₃
  simp only [←sub_eq_add_neg] at F G T
  have zpos : 0<Z := by dsimp [Z]; positivity
  have spos : 0<S := by dsimp [S]; positivity
  have kpos : 0<K := by decide
  have gp : 0<g := lt_min (Nat.gcd_pos_of_pos_left _ A)
    (lt_min (Nat.gcd_pos_of_pos_left _ A) (Nat.gcd_pos_of_pos_left _ B))
  have large : 272*172^4*(3^11*5^5)^4 < 2*primorial 97*2940^3 := by decide
  have hd := SubsetSumRadical.terminal_divisor_budget hn (by simpa using hg) hno
    (squarefree_primorial 97) (SharedCancellationHeight.primorial_97_dvd hno)
  simp only [Int.natAbs_neg,←sub_eq_add_neg] at hd
  change 2*primorial 97*Z^4 ∣ K*S^3 at hd
  have main := Nat.le_of_dvd (Nat.mul_pos kpos (pow_pos spos 3)) hd
  have no {k : ℕ} (hk : g≤k)
      (div : ∃ n : ℕ, 2940≤n ∧ n*k*Z^4 ∣ K*S^3) : False := by
    obtain ⟨n,hn',d⟩ := div
    have single : 2940*g*Z^4 ≤ K*S^3 :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul hn' hk)).trans
        (Nat.le_of_dvd (Nat.mul_pos kpos (pow_pos spos 3)) d)
    apply SharedCancellation.incompatible A zpos (pow_pos gp 3) large
      (SharedCancellation.aspect_le_minimum ha hab hc hn hg hno) _
      (compact_or_fourth_power_ratio ha hab hc hn hno)
    calc
      _ = (2*primorial 97*Z^4)*(2940*g*Z^4)^3 := by ring
      _ ≤ (K*S^3)*(K*S^3)^3 := Nat.mul_le_mul main (Nat.pow_le_pow_left single 3)
      _ = _ := by dsimp only [K]; ring
  constructor
  · by_contra absent
    apply no (min_le_left ..)
    simpa only [Z,S,K,Int.natAbs_neg,←sub_eq_add_neg] using divisor hn (by simpa using hg) hno absent
  constructor
  · by_contra absent
    apply no ((min_le_right ..).trans (min_le_left ..))
    have D := divisor (nonRadoThree_swap₂₃ hn)
      (by simpa only [Int.natAbs_neg,Nat.gcd_comm,Nat.gcd_assoc,Nat.gcd_left_comm] using hg)
      (fun h => hno (avoidsThree_swap₂₃ h)) absent
    simp only [Z,S,K,sub_eq_add_neg]
    simpa only [Int.natAbs_neg,mul_comm,mul_assoc,mul_left_comm,add_comm,add_assoc,add_left_comm] using D
  · by_contra absent
    apply no ((min_le_right ..).trans (min_le_right ..))
    have D := divisor (nonRadoThree_swap₂₃ (nonRadoThree_swap₁₂ hn))
      (by simpa only [Int.natAbs_neg,Nat.gcd_comm,Nat.gcd_assoc,Nat.gcd_left_comm] using hg)
      (fun h => hno (avoidsThree_swap₁₂ (avoidsThree_swap₂₃ h))) absent
    simp only [Z,S,K,sub_eq_add_neg]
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


/-- Each pair in a primitive obstruction has a common prime fourth power. -/
theorem fourth_power_of_supported {a b : ℤ} (h : Supported a b) :
    ∃ p : ℕ, p.Prime ∧ p^4 ∣ a.natAbs.gcd b.natAbs := by
  obtain ⟨p,hp,pos,eq,lo,hi⟩ := h
  have four : 4 ≤ vp p a := by omega
  have dvd (n : ℤ) (ord : 4 ≤ vp p n) : p^4 ∣ n.natAbs := by
    by_cases zero : n.natAbs=0
    · simp [zero]
    · exact (hp.pow_dvd_iff_le_factorization zero).mpr ord
  exact ⟨p,hp,Nat.dvd_gcd (dvd _ four) (dvd _ (eq ▸ four))⟩

end StrictSharedPairs

/-- Eleven colours suffice if any single pair gcd of the primitive coefficients
is fourth-power-free. The other pair gcds have unrestricted prime exponents. -/
theorem minColours_le_11_of_one_fourth_power_free_pair (a : Fin 3 → ℤ) (hn : ¬RadoCondition a)
    (h : let g := ((a 0).natAbs.gcd (a 1).natAbs).gcd (a 2).natAbs
         let b := fun i => a i / (g:ℤ)
         let free := fun (x y : ℤ) => ∀ p : ℕ, p.Prime → ¬p^4 ∣ x.natAbs.gcd y.natAbs
         free (b 0) (b 1) ∨ free (b 0) (b 2) ∨ free (b 1) (b 2)) : minColours a ≤ 11 := by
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
    obtain ⟨s,t,u⟩ := StrictSharedPairs.necessary hN' hgcd no
    have bad {x y : ℤ} (H : StrictSharedPairs.Supported x y)
        (free : ∀ p : ℕ, p.Prime → ¬p^4 ∣ x.natAbs.gcd y.natAbs) : False := by
      obtain ⟨p,hp,d⟩ := StrictSharedPairs.fourth_power_of_supported H
      exact free p hp d
    rcases h with h|h|h
    · exact bad s h
    · exact bad t h
    · exact bad u h
  exact (congr (congr (congrArg (fun x y z => AvoidsThree x y z 11) E) F) G).mpr
    (avoidsThree_scale (Nat.cast_ne_zero.mpr hg.ne') col)

end TruthMines.RadoBoundedness
