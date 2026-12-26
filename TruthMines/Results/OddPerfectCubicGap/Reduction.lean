module

public import TruthMines.Results.OddPerfectCubicGap.Polynomial
public import TruthMines.Results.OddPerfectCubicGap.Budget

/-!
# Realizing the family of rows

Only positive contributions are retained. The bound on a product of
cofactors goes in the right direction when zero contributions are dropped.
If every contribution is zero, the entire selected prime power comes from
the factor `q+1` and is already paid for by the budget.
-/

@[expose] public section

namespace TruthMines.Results.OddPerfectCubicGap
open Finset OddPerfectPrimeMultiplicity
variable {N q b : ℕ}

namespace Split
variable (X : Split N q)

def frame (hb : 10 ≤ b) (hw : X.S*X.W ≤ 2^b) : Frame where
  q := q
  r := X.r
  D := X.m+1
  S := X.S
  W := X.W
  b := b
  primeQ := X.primeQ
  primeR := X.primeR
  r3 := X.r3
  length := Nat.succ_le_succ X.m2
  oddD := X.odd_length
  hS := X.hS
  hW := X.hW
  b10 := hb
  budget := hw
  equation := X.eqn

/-- All other prime powers whose divisor sums are divisible by `r`. -/
def suppliers := {p ∈ X.others | 0 < X.a p}

def row (hb : 10 ≤ b) (hw : X.S*X.W ≤ 2^b) (p : X.suppliers) : Row (X.frame hb hw) := by
  obtain ⟨hp,ha⟩ := mem_filter.mp p.property
  obtain ⟨hne,hp'⟩ := mem_erase.mp (mem_erase.mp hp).2
  obtain ⟨hp₁,hp₂,hp₃⟩ := odd_prime_of_mem_primeFactors X.perfect.1 hp'
  exact {
    p := p.val
    n := N.factorization p.val
    a := X.a p
    k := X.k p
    prime := hp₁
    p3 := hp₃
    odd := hp₂
    n2 := (X.other_even hp' hne).2
    ha := ha
    haD := Nat.lt_succ_of_le (X.a_le hp)
    hk := X.hk _
    hkW := X.k_le hp
    reduced := Nat.not_dvd_ordCompl X.primeR (block_pos N _).ne'
    eqn := X.block_eq _
    receives := X.received hp
  }

theorem bits (hb : 10 ≤ b) (hw : X.S*X.W ≤ 2^b) (hv : X.r^X.v ≤ 2^b) :
    q ≤ 2^((256*b)^31) := by
  classical
  let f := X.row hb hw
  let T := X.suppliers.attach.image f
  have hf : Function.Injective f := by
    intro p t he
    exact Subtype.ext (congrArg Row.p he)
  have hin : Set.InjOn Row.p (T : Set (Row (X.frame hb hw))) := by
    intro P hP Q hQ he
    obtain ⟨p,-,rfl⟩ := mem_image.mp hP
    obtain ⟨t,-,rfl⟩ := mem_image.mp hQ
    exact congrArg f (Subtype.ext he)
  have hprod : ∏ P ∈ T, P.k ≤ X.W := by
    unfold T
    rw [prod_image hf.injOn]
    change ∏ p ∈ X.suppliers.attach, X.k p.val ≤ X.W
    rw [prod_attach]
    exact Nat.le_of_dvd X.hW (prod_dvd_prod_of_subset _ _ X.k (filter_subset _ _))
  have hsum : X.m = X.v + ∑ P ∈ T, P.a := by
    unfold T
    rw [sum_image hf.injOn]
    change X.m = X.v + ∑ p ∈ X.suppliers.attach, X.a p.val
    rw [sum_attach]
    unfold suppliers
    rw [sum_filter_of_ne (fun _ _ h => Nat.pos_of_ne_zero h)]
    exact X.supply
  have hvb : X.v ≤ b := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left X.primeR.two_le _).trans hv)
  apply prime_bits T hin hprod
  · change X.m+1 ≤ b+1 + ∑ P ∈ T, P.a
    omega
  · intro h
    rw [h,sum_empty,add_zero] at hsum
    have hm : 0 < X.v := by have := X.m2; omega
    change Nat.log 2 X.r ≤ b
    have hle := Nat.log_mono_right (b := 2) ((Nat.le_self_pow hm.ne' _).trans hv)
    rwa [Nat.log_pow (by decide)] at hle

end Split

theorem divisor_bits (hN : IsOddPerfect N) (hq : q ∈ N.primeFactors)
    (hb : 10 ≤ b) (hu : 2*(8*N/q^3) ≤ 2^b) :
    0 < 8*N/q^3 ∧ q ≤ 2^((256*b)^31) := by
  have hp := Nat.prime_of_mem_primeFactors hq
  have hpos := hp.factorization_pos_of_dvd (oddPerfect_ne_zero hN) (Nat.dvd_of_mem_primeFactors hq)
  by_cases hf : N.factorization q = 1
  · obtain ⟨X⟩ := exists_split hN hq hf
    have hd := (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr X.cubic_cost
    have hm := Nat.le_mul_of_pos_right X.S X.hW
    exact ⟨(Nat.mul_pos X.hS X.hW).trans_le hd, X.bits hb (by omega) (X.v_cost.trans (by omega))⟩
  have h₄ := higher_power hN hq (by omega)
  have hq' : q ≤ 8*N/q^3 := by
    rw [Nat.le_div_iff_mul_le (pow_pos hp.pos _),← pow_succ']
    change q^4 ≤ 8*N
    omega
  have hh : b ≤ (256*b)^31 := (show b ≤ 256*b by omega).trans
    (Nat.le_self_pow (by decide) _)
  exact ⟨hp.pos.trans_le hq', (show q ≤ 2^b by omega).trans (Nat.pow_le_pow_right (by decide) hh)⟩

end TruthMines.Results.OddPerfectCubicGap
