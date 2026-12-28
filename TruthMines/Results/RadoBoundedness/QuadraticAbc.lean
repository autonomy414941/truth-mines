module

public import TruthMines.Results.RadoBoundedness.PrimitiveAbcPair
public import TruthMines.Results.RadoBoundedness.QuadraticAbcDivisibility
public import TruthMines.Results.RadoBoundedness.QuadraticAbcHeight

/-!
# Primitive abc triples from opposite pair products

The identity `ab+c(a+b+c)=(a+c)(b+c)` and its two permutations produce
three abc triples supported on the seven subset sums. At least one has
large reduced height and small radical simultaneously.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness.QuadraticAbc
open UniqueFactorizationMonoid

private def seven (a b c : ℤ) := a.natAbs*b.natAbs*c.natAbs*
  ((a+b).natAbs*(a+c).natAbs*(b+c).natAbs*(a+b+c).natAbs)

private def Witness (a b c t R : ℕ) := ∃ x y : ℕ, 0<x ∧ 0<y ∧ x.Coprime y ∧
  max (a*b) (c*t) ≤ (a*b).gcd (c*t)*(x+y) ∧ radical (x*y*(x+y))≤R

private theorem from_partition {a b c : ℤ} (hn : NonRadoThree a b c) :
    Witness a.natAbs b.natAbs c.natAbs (a+b+c).natAbs (radical (seven a b c)) := by
  have hs : a*b+c*(a+b+c)=(a+c)*(b+c) := by ring
  have hN : seven a b c≠0 := by
    simp [seven,hn.h₁,hn.h₂,hn.h₃,hn.h₁₂,hn.h₁₃,hn.h₂₃,hn.h₁₂₃]
  have div : (a*b).natAbs*(c*(a+b+c)).natAbs*(a*b+c*(a+b+c)).natAbs ∣ seven a b c :=
    ⟨(a+b).natAbs,by simp only [hs,Int.natAbs_mul,seven]; ring⟩
  simpa only [Witness,Int.natAbs_mul] using PrimitiveAbcPair.reduced_abc_with_height
    (mul_ne_zero hn.h₁ hn.h₂) (mul_ne_zero hn.h₃ hn.h₁₂₃)
    (hs ▸ mul_ne_zero hn.h₁₃ hn.h₂₃) hN div

private theorem choose_partition {a b c t R : ℕ}
    (h₁ : Witness a b c t R) (h₂ : Witness a c b t R) (h₃ : Witness b c a t R) :
    ∃ x y : ℕ, 0<x ∧ 0<y ∧ x.Coprime y ∧
      maxProduct a b c t ≤ commonProduct a b c t*(x+y)^3 ∧ radical (x*y*(x+y))≤R := by
  obtain ⟨x,y,hx,hy,hc,he,hr⟩ := h₁
  obtain ⟨u,v,hu,hv,hd,hf,hs⟩ := h₂
  obtain ⟨m,n,hm,hn,hk,hg,ht⟩ := h₃
  let K := max (x+y) (max (u+v) (m+n))
  have bound {U g k : ℕ} (H : U≤g*k) (L : k≤K) : U≤g*K := H.trans (Nat.mul_le_mul_left _ L)
  have e := bound he (le_max_left ..)
  have f := bound hf ((le_max_left ..).trans (le_max_right ..))
  have g := bound hg ((le_max_right ..).trans (le_max_right ..))
  rw [max_comm (b*c),Nat.gcd_comm (b*c)] at g
  have H : maxProduct a b c t ≤ commonProduct a b c t*K^3 := by
    calc
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul e f) g
      _ = _ := by unfold commonProduct; ring
  have choice : x+y=K ∨ u+v=K ∨ m+n=K := by dsimp [K]; omega
  rcases choice with eq | eq | eq
  · exact ⟨x,y,hx,hy,hc,eq.symm ▸ H,hr⟩
  · exact ⟨u,v,hu,hv,hd,eq.symm ▸ H,hs⟩
  · exact ⟨m,n,hm,hn,hk,eq.symm ▸ H,ht⟩

private theorem cancel {H D T N G K : ℕ} (hD : 0<D) (hT : 0<T)
    (arch : H^10*D^3*T^5 ≤ 4^15*N^4) (hN : N≤G*K^3) (hG : G^4 ∣ D^3*T^5) :
    H^10 ≤ 4^15*K^12 := by
  apply (Nat.mul_le_mul_right_iff (show 0<D^3*T^5 by positivity)).mp
  calc
    _ = H^10*D^3*T^5 := by ring
    _ ≤ 4^15*N^4 := arch
    _ ≤ 4^15*(G*K^3)^4 := by gcongr
    _ = (4^15*K^12)*G^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd (by positivity) hG)

/-- One coprime sum controls the coefficient height and has radical at most
that of the seven signed subset sums. -/
theorem exists_abc_with_radical {a b c : ℤ} (ha : 0<a) (hab : a≤b) (hc : 0<c)
    (hn : NonRadoThree a b (-c)) (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1)
    (hno : ¬AvoidsThree a b (-c) 11) :
    ∃ x y : ℕ, 0<x ∧ 0<y ∧ x.Coprime y ∧
      (max b.natAbs c.natAbs)^10 ≤ 4^15*(x+y)^12 ∧
      radical (x*y*(x+y)) ≤ radical ((a.natAbs*b.natAbs*c.natAbs)*
        ((a+b).natAbs*(a-c).natAbs*(b-c).natAbs*(a+b-c).natAbs)) := by
  have h₁ := from_partition hn
  have h₂ : Witness a.natAbs (-c).natAbs b.natAbs (a+b+-c).natAbs (radical (seven a b (-c))) := by
    simpa only [seven,add_comm,add_left_comm,add_assoc,mul_comm,mul_left_comm,mul_assoc]
      using from_partition (nonRadoThree_swap₂₃ hn)
  have h₃ : Witness b.natAbs (-c).natAbs a.natAbs (a+b+-c).natAbs (radical (seven a b (-c))) := by
    simpa only [seven,add_comm,add_left_comm,add_assoc,mul_comm,mul_left_comm,mul_assoc]
      using from_partition (nonRadoThree_swap₂₃ (nonRadoThree_swap₁₂ hn))
  obtain ⟨x,y,hx,hy,hc',hn',hr⟩ := choose_partition h₁ h₂ h₃
  have hd := commonProduct_dvd hn (by simpa using hg) hno
  simp only [Int.natAbs_neg,←sub_eq_add_neg] at hn' hd
  have hD : 0<(a+b).natAbs*(a-c).natAbs*(b-c).natAbs := by
    have h₁₂ := Int.natAbs_pos.mpr hn.h₁₂
    have h₁₃ := Int.natAbs_pos.mpr hn.h₁₃
    have h₂₃ := Int.natAbs_pos.mpr hn.h₂₃
    simp only [←sub_eq_add_neg] at h₁₃ h₂₃
    positivity
  have hT : 0<(a+b-c).natAbs := by simpa only [←sub_eq_add_neg] using Int.natAbs_pos.mpr hn.h₁₂₃
  refine ⟨x,y,hx,hy,hc',cancel hD hT (opposite_height ha hab hc hn hno) hn' hd,?_⟩
  simpa only [seven,Int.natAbs_neg,←sub_eq_add_neg] using hr

/-- An ordered eleven-colour obstruction produces a positive coprime sum
of height `K` controlling the tenth power of the coefficient height `H`.
The radical of this same sum has twentieth power bounded in terms of `H⁸`. -/
theorem exists_abc_of_ordered {a b c : ℤ} (ha : 0<a) (hab : a≤b) (hc : 0<c)
    (hn : NonRadoThree a b (-c)) (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1)
    (hno : ¬AvoidsThree a b (-c) 11) :
    ∃ x y : ℕ, 0<x ∧ 0<y ∧ x.Coprime y ∧
      (max b.natAbs c.natAbs)^10 ≤ 4^15*(x+y)^12 ∧
      (32*radical (x*y*(x+y))^5)^4 ≤ 15^4*172^20*2^8*(max b.natAbs c.natAbs)^8 := by
  obtain ⟨x,y,hx,hy,hxy,ht,hr⟩ := exists_abc_with_radical ha hab hc hn hg hno
  refine ⟨x,y,hx,hy,hxy,ht,?_⟩
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 5)) 4).trans
    (SubsetSumRadical.radical_height ha hab hc hn hg hno)

end TruthMines.RadoBoundedness.QuadraticAbc
