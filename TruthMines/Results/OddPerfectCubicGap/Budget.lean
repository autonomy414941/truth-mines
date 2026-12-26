module

public import TruthMines.Results.OddPerfectCubicGap.Accounting

/-!
# The cost of the two cofactors

A congruence at the entire power of `r` in `q+1` forces the first
cofactor `S` to be large enough to pay for that power. Consequently the
product `S W` fits into the slack in the cubic inequality.
-/

@[expose] public section

namespace TruthMines.Results.OddPerfectCubicGap.Split
open Finset
variable {N q : ℕ} (X : Split N q)

theorem v_le : X.v ≤ X.m := X.supply ▸ Nat.le_add_right _ _

theorem v_cost : X.r^X.v ≤ 2*X.S := by
  let A := (X.r-1)*X.S - 1
  have hr := X.r3
  have hs := Nat.le_mul_of_pos_right (X.r-1) X.hS
  have ha : A+1 = (X.r-1)*X.S := Nat.sub_add_cancel (by omega)
  have hc : X.r^X.v ∣ (X.r-1)*(block N X.r + X.S) := by
    rw [X.eqn,← Nat.mul_succ]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.ordProj_dvd (q+1) X.r) _) _
  have hid : (X.r-1)*(block N X.r + X.S) = X.r^(X.m+1)+A := by
    have hg : (X.r-1)*block N X.r + 1 = X.r^(X.m+1) := series_eq X.primeR.one_lt.le _
    rw [mul_add]
    omega
  rw [hid] at hc
  have hd : X.r^X.v ∣ A := (Nat.dvd_add_iff_right
    (pow_dvd_pow _ (X.v_le.trans (Nat.le_succ _)))).mpr hc
  obtain ⟨j,hj⟩ := hd
  have hm : X.r ≡ 1 [MOD X.r-1] := ((Nat.modEq_iff_dvd' (by omega)).mpr dvd_rfl).symm
  have hh : A+1 ≡ j+1 [MOD X.r-1] := by
    rw [hj]
    simpa only [one_pow,one_mul] using ((hm.pow X.v).mul_right j).add_right 1
  have hdj := (hh.dvd_iff dvd_rfl).mp (by rw [ha]; exact dvd_mul_right _ _)
  have hj' := Nat.le_of_dvd (Nat.succ_pos j) hdj
  have hj'' : X.r-1 ≤ 2*j := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < X.r-1 by omega)
  nlinarith only [Nat.mul_le_mul_left (X.r^X.v) hj'',hj,ha]

theorem cubic_cost : X.S*X.W*q^3 ≤ 8*N := by
  have h₁ : X.S*q ≤ 2*X.r^X.m := by
    rw [← X.eqn]
    exact (series_le X.primeR.two_le X.m).le
  have h₂ : X.W*q ≤ 4*X.U := by
    apply Nat.le_of_mul_le_mul_left _ X.hS
    calc
      _ ≤ (q+1)*X.S*X.W := by nlinarith only [Nat.zero_le (X.S*X.W)]
      _ = 2*X.r^X.v*X.U := X.balance.symm
      _ ≤ 2*(2*X.S)*X.U := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ X.v_cost)
      _ = _ := by ring
  calc
    _ = q*((X.S*q)*(X.W*q)) := by ring
    _ ≤ q*((2*X.r^X.m)*(4*X.U)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁ h₂)
    _ = 8*(q*(X.r^X.m*X.U)) := by ring
    _ = _ := congrArg (8*·) X.total.symm

theorem received {p : ℕ} (hp : p ∈ X.others) :
    p^N.factorization p ∣ X.W*(block N X.r+X.S) := by
  have hd : p^N.factorization p ∣ X.U := dvd_prod_of_mem _ hp
  have h : X.W*(block N X.r+X.S) = 2*X.r^X.v*X.U := by
    rw [X.eqn,X.balance]
    ring
  rw [h]
  exact dvd_mul_of_dvd_right hd _

theorem a_le {p : ℕ} (hp : p ∈ X.others) : X.a p ≤ X.m := by
  have hh : X.a p ≤ ∑ t ∈ X.others, X.a t := single_le_sum (f := X.a) (fun _ _ => Nat.zero_le _) hp
  rw [X.supply]
  exact hh.trans (Nat.le_add_left _ _)

theorem k_le {p : ℕ} (hp : p ∈ X.others) : X.k p ≤ X.W :=
  Nat.le_of_dvd X.hW (dvd_prod_of_mem _ hp)

end TruthMines.Results.OddPerfectCubicGap.Split
