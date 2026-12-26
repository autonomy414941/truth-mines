module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

/-! Arithmetic for the deletion-component return budget. -/

@[expose] public section

namespace TruthMines.Results.EDSAbelianUnits.Budget

open scoped BigOperators

private theorem four_mul (d : ℕ) : 4*d ≤ 2^(d+1) := by
  induction d with
  | zero => decide
  | succ d ih =>
    by_cases hd : d = 0
    · subst d
      decide
    · rw [show d.succ+1=(d+1)+1 by omega, pow_succ]
      omega

private theorem base (d : ℕ) (hd : 0 < d) : (d-1)*(2*d)+4 ≤ 2^(d+1) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hz : d = 0
    · subst d
      decide
    · have hb := ih (Nat.pos_of_ne_zero hz)
      have ht := four_mul d
      have he : (d.succ-1)*(2*d.succ)+4 = (d-1)*(2*d)+4+4*d := by
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
        simp only [Nat.succ_sub_one,Nat.succ_eq_add_one]
        ring
      rw [he,show d.succ+1=(d+1)+1 by omega,pow_succ]
      omega

variable {I : Type*} [Fintype I] [Nonempty I]

/-- Each clique (cost one) has at least two points and each cycle
(cost two) has at least four. The first letter saves one return. -/
theorem factor_budget (d m : I → ℕ) (hd : ∀ i, d i = 1 ∨ d i = 2)
    (hm : ∀ i, 2^(d i) ≤ m i) :
    ((∑ i, d i)-1)*(∑ i, m i)+4 ≤ 2*(∏ i, m i) := by
  classical
  let D := ∑ i, d i
  let Df (m : I → ℕ) := ∑ i, (m i - 2^(d i))
  have hD : 0 < D := by
    obtain ⟨i⟩ := ‹Nonempty I›
    have hl : d i ≤ D := Finset.single_le_sum (fun i _ => Nat.zero_le (d i)) (Finset.mem_univ i)
    rcases hd i with he | he <;> omega
  have hPow (s : Finset I) : (∏ i ∈ s, 2^(d i)) = 2^(∑ i ∈ s, d i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, pow_add]
  have hSum : (∑ i, 2^(d i)) = 2*D := by
    rw [show D=∑ i,d i from rfl,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rcases hd i with he | he <;> simp [he]
  have main (k : ℕ) (m : I → ℕ) (hm : ∀ i, 2^(d i) ≤ m i) (hk : Df m = k) :
      (D-1)*(∑ i, m i)+4 ≤ 2*(∏ i, m i) := by
    induction k using Nat.strong_induction_on generalizing m with
    | h k ih =>
      by_cases hZero : k = 0
      · have hEq (i : I) : m i = 2^(d i) := by
          have hl : m i - 2^(d i) ≤ Df m :=
            Finset.single_le_sum (fun i _ => Nat.zero_le (m i - 2^(d i))) (Finset.mem_univ i)
          have hlower := hm i; omega
        simp only [hEq]
        rw [hSum,hPow Finset.univ, show (∑ i, d i)=D from rfl,
          show 2*2^D=2^(D+1) by rw [pow_succ']]
        exact base D hD
      · have ex : ∃ j, 2^(d j) < m j := by
          by_contra! h
          have h0 : Df m = 0 := Finset.sum_eq_zero (fun j _ => Nat.sub_eq_zero_of_le (h j))
          omega
        obtain ⟨j,hj⟩ := ex
        let m' (i : I) := if i = j then m j-1 else m i
        have hpj : 0 < 2^(d j) := Nat.two_pow_pos _
        have h₁ : m' j + 1 = m j := by
          simp only [m',ite_true]
          omega
        have h₀ (i : I) (hi : i ≠ j) : m' i = m i := by simp [m',hi]
        have hm' (i : I) : 2^(d i) ≤ m' i := by
          by_cases hi : i = j
          · subst i
            omega
          · exact (h₀ i hi).symm ▸ hm i
        let r : Finset I := Finset.univ.erase j
        have hsum (f : I → ℕ) : (∑ i ∈ r, f i) + f j = ∑ i, f i :=
          Finset.sum_erase_add _ _ (Finset.mem_univ j)
        have hprod (f : I → ℕ) : (∏ i ∈ r, f i) * f j = ∏ i, f i :=
          Finset.prod_erase_mul _ _ (Finset.mem_univ j)
        have replaceSum (F : I → ℕ → ℕ) :
            (∑ i ∈ r, F i (m' i)) = ∑ i ∈ r, F i (m i) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact congrArg (F i) (h₀ i (Finset.mem_erase.mp hi).1)
        have hDec : Df m' < k := by
          have hOld := hsum (fun i => m i-2^(d i))
          have hNew := hsum (fun i => m' i-2^(d i))
          rw [replaceSum (fun i a => a-2^(d i))] at hNew
          change _ = Df m at hOld
          change _ = Df m' at hNew
          omega
        have hi := ih (Df m') hDec m' hm' rfl
        let R := ∏ i ∈ r, m i
        have hProdNew : (∏ i ∈ r, m' i) = R := by
          apply Finset.prod_congr rfl
          intro i hi
          exact h₀ i (Finset.mem_erase.mp hi).1
        have hProdStep : 2*(∏ i, m' i)+2*R = 2*(∏ i, m i) := by
          rw [← hprod m', ← hprod m, hProdNew,
            show (∏ i ∈ r,m i)=R from rfl, ← h₁]
          ring
        have hSumStep : (∑ i, m' i)+1 = ∑ i, m i := by
          rw [← hsum m',← hsum m,replaceSum (fun _ a => a)]
          omega
        have hslope : D-1 ≤ 2*R := by
          let t := ∑ i ∈ r, d i
          have ht : t + d j = D := hsum d
          have hmin : 2^t ≤ R := by
            rw [← hPow r]
            exact Finset.prod_le_prod (fun i _ => hm i)
          have hsmall : D-1 ≤ t+1 := by rcases hd j with h | h <;> omega
          have hExp : t+1 ≤ 2^(t+1) := Nat.lt_two_pow_self.le
          rw [pow_succ'] at hExp
          exact hsmall.trans (hExp.trans (Nat.mul_le_mul_left 2 hmin))
        calc
          (D-1)*(∑ i, m i)+4 = ((D-1)*(∑ i,m' i)+4)+(D-1) := by
            rw [← hSumStep]; ring
          _ ≤ 2*(∏ i, m' i)+2*R := Nat.add_le_add hi hslope
          _ = 2*(∏ i, m i) := hProdStep
  exact main (Df m) m hm rfl

end TruthMines.Results.EDSAbelianUnits.Budget
