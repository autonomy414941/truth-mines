module

public import TruthMines.Results.DavenportConstantHomocyclicBounds.PrimePowerGroupRingBarrier
public import TruthMines.Results.DavenportConstantHomocyclicBounds.ChineseRemainderGadgets

/-!
# Sharpened Non-Prime-Power Homocyclic Davenport Bounds and Complete Exponent Dichotomy

This module constructs explicit Chinese-remainder OR-propagation arrays and odd-double star-leaf
gadgets over `HomocyclicGroup n r = C_n^r`, establishing:

1. **Universal Sharpened Non-Prime-Power Bound (`admitsZeroSumFree_sharpened_coprime`)**:
   For all coprime `P, Q > 1` (`n = P * Q`), setting the sharpened rank threshold
   `sharpenedRankThreshold P Q = 9 * (2 * n + 1 - P - Q) - 1 < 9 * (2 * n + 1 - P - Q)`
   (strictly improving the `9 * (2 * n + 1 - P - Q)` threshold of Gao–Geroldinger–Wang–Zeng,
   `arXiv:2611.24775v5` Theorem 1.1, across every non-prime-power exponent `n`), every rank `r ≥ 1`
   satisfies
   `AdmitsZeroSumFreeOfLength (HomocyclicGroup (P * Q) r) (r * (P * Q - 1) + (r - 1) / (sharpenedRankThreshold P Q - 1))`,
   so `D(C_n^r) ≥ r * (n - 1) + 1 + ⌊(r - 1) / (R_n^* - 1)⌋` and `¬ VanEmdeBoasKruyswijkAt n r`
   for all `r ≥ R_n^*`.
2. **Complete Exponent Dichotomy (`completeExponentDichotomy_vanEmdeBoasKruyswijk`)**:
   Combining the sharpened composite construction with Olson's prime-power group-ring barrier
   (`PrimePowerGroupRingBarrier.lean`), for every integer `n ≥ 2`,
   `(∀ r ≥ 1, VanEmdeBoasKruyswijkAt n r) ↔ IsPrimePow n`,
   and in particular `¬ VanEmdeBoasKruyswijkConjecture`.
3. **Odd-Double Star-Leaf Linear Rank Bound (`admitsZeroSumFree_odd_double_star_leaf`)**:
   For every odd `k ≥ 3` (`n = 2 * k`, `n ≡ 2 (mod 4)`), the five-halves linear threshold
   `oddDoubleRankThreshold k = 5 * k` yields
   `AdmitsZeroSumFreeOfLength (HomocyclicGroup (2 * k) r) (r * (2 * k - 1) + (r - 1) / (5 * k - 1))`
   for all `r ≥ 1` (`D(C_{2k}^r) > r * (2k - 1) + 1` for all `r ≥ 5 * k`, e.g. `r ≥ 15` at `n = 6`,
   `r ≥ 25` at `n = 10`, `r ≥ 35` at `n = 14`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.DavenportConstantHomocyclicBounds

open scoped BigOperators

/-! ## Section A: CRT Idempotent Identities and Forbidden-Residue OR-Gate Algebra -/

theorem crtIdempotent_eq_step_add_one {P Q : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q) :
    (crtIdempotentNat P Q hcop : ZMod (P * Q)) =
      (crtStepNat P Q hcop : ZMod (P * Q)) + 1 := by
  have htwo := two_le_crtIdempotentNat hP hQ hcop
  have hnat : crtIdempotentNat P Q hcop = crtStepNat P Q hcop + 1 := by
    unfold crtStepNat; omega
  rw [hnat]
  push_cast
  rfl

theorem crtIdempotent_mul_sub_one_eq_zero {P Q : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q) :
    (crtIdempotentNat P Q hcop : ZMod (P * Q)) *
      ((crtIdempotentNat P Q hcop : ZMod (P * Q)) - 1) = 0 := by
  rcases dvd_crtStepNat_left hP hQ hcop with ⟨a, ha⟩
  have hdvdQ : Q ∣ crtIdempotentNat P Q hcop :=
    Nat.dvd_of_mod_eq_zero (crtIdempotentNat_mod_right hcop)
  rcases hdvdQ with ⟨b, hb⟩
  have he := crtIdempotent_eq_step_add_one hP hQ hcop
  have hsub : (crtIdempotentNat P Q hcop : ZMod (P * Q)) - 1 =
      (crtStepNat P Q hcop : ZMod (P * Q)) := by
    rw [he]; ring
  rw [hsub, ← Nat.cast_mul, hb, ha]
  have hmul : (Q * b) * (P * a) = (P * Q) * (a * b) := by ring
  rw [hmul, Nat.cast_mul, ZMod.natCast_self, zero_mul]

theorem crtIdempotent_sq {P Q : ℕ} (hP : 1 < P) (hQ : 1 < Q) (hcop : Nat.Coprime P Q) :
    (crtIdempotentNat P Q hcop : ZMod (P * Q)) *
      (crtIdempotentNat P Q hcop : ZMod (P * Q)) =
    (crtIdempotentNat P Q hcop : ZMod (P * Q)) := by
  have h := crtIdempotent_mul_sub_one_eq_zero hP hQ hcop
  linear_combination h

theorem crtIdempotent_mul_one_sub {P Q : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q) :
    (crtIdempotentNat P Q hcop : ZMod (P * Q)) *
      (1 - (crtIdempotentNat P Q hcop : ZMod (P * Q))) = 0 := by
  have h := crtIdempotent_mul_sub_one_eq_zero hP hQ hcop
  linear_combination -h

theorem one_sub_crtIdempotent_sq {P Q : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q) :
    (1 - (crtIdempotentNat P Q hcop : ZMod (P * Q))) *
      (1 - (crtIdempotentNat P Q hcop : ZMod (P * Q))) =
    1 - (crtIdempotentNat P Q hcop : ZMod (P * Q)) := by
  have h := crtIdempotent_mul_sub_one_eq_zero hP hQ hcop
  linear_combination h

/-- Universal split-rewiring identity: if `X k = (A k)_P + (A (σ k))_Q`, then CRT-rewiring `X`
by `π = σ⁻¹` recovers `A` identically. -/
theorem rewiredTerm_of_split {P Q s M : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q)
    (A : IndexedSeq (HomocyclicGroup (P * Q) s) M) (σ : Equiv.Perm (Fin M)) (k : Fin M) :
    rewiredTerm hcop
      (fun j => projFirst P Q hcop (A j) + projSecond P Q hcop (A (σ j)))
      σ.symm k = A k := by
  ext c
  simp only [rewiredTerm, projFirst, projSecond, Pi.add_apply, Equiv.apply_symm_apply]
  have hsq := crtIdempotent_sq hP hQ hcop
  have horth := crtIdempotent_mul_one_sub hP hQ hcop
  have hsq2 := one_sub_crtIdempotent_sq hP hQ hcop
  linear_combination
    (A k c) * hsq + (A (σ k) c) * horth + (A (σ.symm k) c) * horth + (A k c) * hsq2

theorem one_add_natCast_ne_zero_of_le_sub_two {n p : ℕ} (hn : 2 ≤ n) (hp : p ≤ n - 2) :
    (1 : ZMod n) + (p : ZMod n) ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  intro hEq
  have hcast : ((1 + p : ℕ) : ZMod n) = 0 := by push_cast; exact hEq
  have hdiv : n ∣ (1 + p) := (ZMod.natCast_eq_zero_iff (1 + p) n).mp hcast
  have hge : n ≤ 1 + p := Nat.le_of_dvd (by omega) hdiv
  omega

theorem ne_one_sub_idem_of_add_natCast_eq_neg_idem {n p : ℕ} (hn : 2 ≤ n) (hp : p ≤ n - 2)
    (e v : ZMod n) (hsum : v + (p : ZMod n) = -e) :
    v ≠ 1 - e := by
  intro hv
  rw [hv] at hsum
  have h1 : (1 : ZMod n) + (p : ZMod n) = 0 := by linear_combination hsum
  exact one_add_natCast_ne_zero_of_le_sub_two hn hp h1

theorem ne_idem_of_add_natCast_eq_idem_sub_one {n p : ℕ} (hn : 2 ≤ n) (hp : p ≤ n - 2)
    (e v : ZMod n) (hsum : v + (p : ZMod n) = e - 1) :
    v ≠ e := by
  intro hv
  rw [hv] at hsum
  have h1 : (1 : ZMod n) + (p : ZMod n) = 0 := by linear_combination hsum
  exact one_add_natCast_ne_zero_of_le_sub_two hn hp h1

theorem idem_ne_zero {P Q : ℕ} (hP : 1 < P) (hQ : 1 < Q) (hcop : Nat.Coprime P Q) :
    (crtIdempotentNat P Q hcop : ZMod (P * Q)) ≠ 0 := by
  have hn := six_le_mul_of_coprime hP hQ hcop
  have : NeZero (P * Q) := ⟨by omega⟩
  have h2 := two_le_crtIdempotentNat hP hQ hcop
  have hlt := crtIdempotentNat_lt hP hQ hcop
  intro h0
  have hdvd : (P * Q) ∣ crtIdempotentNat P Q hcop :=
    (ZMod.natCast_eq_zero_iff _ _).mp h0
  have hge := Nat.le_of_dvd (by omega) hdvd
  omega

theorem one_sub_idem_ne_zero {P Q : ℕ} (hP : 1 < P) (hQ : 1 < Q) (hcop : Nat.Coprime P Q) :
    (1 : ZMod (P * Q)) - (crtIdempotentNat P Q hcop : ZMod (P * Q)) ≠ 0 := by
  have hn := six_le_mul_of_coprime hP hQ hcop
  have : NeZero (P * Q) := ⟨by omega⟩
  have h1 := one_le_crtStepNat hP hQ hcop
  have hlt := crtStepNat_lt_pred hP hQ hcop
  have he := crtIdempotent_eq_step_add_one hP hQ hcop
  intro h0
  have hstep0 : (crtStepNat P Q hcop : ZMod (P * Q)) = 0 := by
    rw [he] at h0
    linear_combination -h0
  have hdvd : (P * Q) ∣ crtStepNat P Q hcop :=
    (ZMod.natCast_eq_zero_iff _ _).mp hstep0
  have hge := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Local OR-gate propagation step in the left (`P`) array (`Proposition 3.3`, equation `(3)`):
at any operation `t` where the gate coordinate vanishes (`c + x + |J| = 0`), the incoming row
and side edges hit target `-e` after adding at most `n - 2` pure units, and either `c = 1` or the
incoming row signal is `1 - e`, the outgoing signal written to the next row edge equals `1 - e`. -/
theorem leftArray_or_step {P Q : ℕ} (hP : 1 < P) (hQ : 1 < Q) (hcop : Nat.Coprime P Q)
    {c x y pRow pSide : ℕ} (hc : c ≤ 1) (hx : x ≤ 1) (hy : y ≤ 1)
    (hpRow : pRow ≤ P * Q - 2) (hpSide : pSide ≤ P * Q - 2)
    (J : Finset (Fin (P * Q - 1)))
    (inRow : ZMod (P * Q))
    (hgate : (c : ZMod (P * Q)) + (x : ZMod (P * Q)) + (J.card : ZMod (P * Q)) = 0)
    (hrow : inRow + (y : ZMod (P * Q)) * (crtIdempotentNat P Q hcop : ZMod (P * Q)) +
      (pRow : ZMod (P * Q)) = -(crtIdempotentNat P Q hcop : ZMod (P * Q)))
    (hside :
      let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
      let K : ℕ := crtStepNat P Q hcop
      let netPair : ZMod (P * Q) × ZMod (P * Q) :=
        (c + x) • (K • (-e, -(1 - e))) -
          (J.filter (fun u => u.val < K)).card • (-e, -(1 - e))
      (c : ZMod (P * Q)) * (1 - e) + ((x : ZMod (P * Q)) - (y : ZMod (P * Q))) * e +
        netPair.1 + (pSide : ZMod (P * Q)) = -e)
    (hact : c = 1 ∨ inRow = 1 - (crtIdempotentNat P Q hcop : ZMod (P * Q))) :
    let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
    let K : ℕ := crtStepNat P Q hcop
    let netPair : ZMod (P * Q) × ZMod (P * Q) :=
      (c + x) • (K • (-e, -(1 - e))) -
        (J.filter (fun u => u.val < K)).card • (-e, -(1 - e))
    (y : ZMod (P * Q)) * (1 - e) + netPair.2 = 1 - e := by
  let n : ℕ := P * Q
  let e : ZMod n := (crtIdempotentNat P Q hcop : ZMod n)
  let K : ℕ := crtStepNat P Q hcop
  have hn : 6 ≤ n := six_le_mul_of_coprime hP hQ hcop
  have hK_lt : K < n - 1 := crtStepNat_lt_pred hP hQ hcop
  let U : ZMod n × ZMod n := (-e, 0)
  let V : ZMod n × ZMod n := (0, 1 - e)
  have hUV : U - V = (-e, -(1 - e)) := by simp [U, V]
  have hU_tor : P • U = 0 := by
    have hdvdQ : Q ∣ crtIdempotentNat P Q hcop :=
      Nat.dvd_of_mod_eq_zero (crtIdempotentNat_mod_right hcop)
    rcases hdvdQ with ⟨t, ht⟩
    have hmul : (P : ZMod n) * e = 0 := by
      dsimp [e, n]
      rw [← Nat.cast_mul, ht, ← mul_assoc, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    ext <;> simp [U, Prod.smul_mk, nsmul_eq_mul, hmul]
  have hV_tor : Q • V = 0 := by
    rcases dvd_crtStepNat_left hP hQ hcop with ⟨t, ht⟩
    have he := crtIdempotent_eq_step_add_one hP hQ hcop
    have hmul : (Q : ZMod n) * (1 - e) = 0 := by
      dsimp [e, n]
      rw [he]
      have hsub : (1 : ZMod (P * Q)) - ((crtStepNat P Q hcop : ZMod (P * Q)) + 1) =
          -(crtStepNat P Q hcop : ZMod (P * Q)) := by ring
      have hqp : Q * (P * t) = (P * Q) * t := by ring
      rw [hsub, mul_neg, ← Nat.cast_mul, ht, hqp, Nat.cast_mul, ZMod.natCast_self,
        zero_mul, neg_zero]
    ext <;> simp [V, Prod.smul_mk, nsmul_eq_mul, hmul]
  have hv_row_ne : inRow + (y : ZMod n) * e ≠ 1 - e :=
    ne_one_sub_idem_of_add_natCast_eq_neg_idem (by omega) hpRow e _ hrow
  have hv_side_ne :=
    ne_one_sub_idem_of_add_natCast_eq_neg_idem (by omega) hpSide e _ hside
  interval_cases hc_val : c
  · -- `c = 0`, so `inRow = 1 - e` and `gate_balance_at_zero` gives `netPair = 0`.
    rcases hact with hc1 | hin
    · omega
    · simp only [Nat.cast_zero, zero_add] at hgate
      have hbal := gate_balance_at_zero hn hK_lt (U - V) hx J hgate
      have hnet0 : (0 + x) • (K • (-e, -(1 - e))) -
          (J.filter (fun u => u.val < K)).card • (-e, -(1 - e)) = 0 := by
        rw [← hUV, Nat.zero_add]
        rcases hbal with ⟨hx0, hJ0⟩ | ⟨_, h0⟩
        · rw [hx0, hJ0]; simp
        · exact h0
      change (y : ZMod n) * (1 - e) +
        ((0 + x) • (K • (-e, -(1 - e))) -
          (J.filter (fun u => u.val < K)).card • (-e, -(1 - e))).2 = 1 - e
      rw [hnet0, Prod.snd_zero, add_zero]
      interval_cases y
      · exfalso
        apply hv_row_ne
        rw [hin]
        simp [e]
      · simp
  · -- `c = 1`: apply `gate_balance_at_one`!
    simp only [Nat.cast_one] at hgate hv_side_ne
    have hbal := gate_balance_at_one hP hQ hcop hU_tor hV_tor hx J hgate
    change (y : ZMod n) * (1 - e) +
      ((1 + x) • (K • (-e, -(1 - e))) -
        (J.filter (fun u => u.val < K)).card • (-e, -(1 - e))).2 = 1 - e
    change (1 : ZMod n) * (1 - e) + ((x : ZMod n) - (y : ZMod n)) * e +
      ((1 + x) • (K • (-e, -(1 - e))) -
        (J.filter (fun u => u.val < K)).card • (-e, -(1 - e))).1 ≠ 1 - e at hv_side_ne
    rw [← hUV] at hv_side_ne ⊢
    rcases hbal with ⟨hx0, hnet0⟩ | ⟨hx1, hnetU | hnetV⟩
    · rw [hnet0] at hv_side_ne ⊢
      subst hx0
      interval_cases y
      · exfalso; apply hv_side_ne; simp
      · simp
    · rw [hnetU] at hv_side_ne ⊢
      subst hx1
      interval_cases y
      · exfalso; apply hv_side_ne; simp [U]; ring
      · simp [U]
    · rw [hnetV] at hv_side_ne ⊢
      subst hx1
      interval_cases y
      · simp [V]
      · exfalso; apply hv_side_ne; simp [V]

/-- Local OR-gate propagation step in the right (`Q`) array (`Proposition 3.3`, equation `(3)`):
at any operation `t` where `c + x + |J| = 0`, the incoming row and side edges hit target `e - 1`
after adding at most `n - 2` pure units, and either `c = 1` or the incoming row signal is `e`,
the outgoing signal written to the next row edge equals `e`. -/
theorem rightArray_or_step {P Q : ℕ} (hP : 1 < P) (hQ : 1 < Q) (hcop : Nat.Coprime P Q)
    {c x y pRow pSide : ℕ} (hc : c ≤ 1) (hx : x ≤ 1) (hy : y ≤ 1)
    (hpRow : pRow ≤ P * Q - 2) (hpSide : pSide ≤ P * Q - 2)
    (J : Finset (Fin (P * Q - 1)))
    (inRow : ZMod (P * Q))
    (hgate : (c : ZMod (P * Q)) + (x : ZMod (P * Q)) + (J.card : ZMod (P * Q)) = 0)
    (hrow : inRow + (y : ZMod (P * Q)) * (1 - (crtIdempotentNat P Q hcop : ZMod (P * Q))) +
      (pRow : ZMod (P * Q)) = (crtIdempotentNat P Q hcop : ZMod (P * Q)) - 1)
    (hside :
      let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
      let K : ℕ := crtStepNat P Q hcop
      let netPair : ZMod (P * Q) × ZMod (P * Q) :=
        (c + x) • (K • (1 - e, e)) -
          (J.filter (fun u => u.val < K)).card • (1 - e, e)
      (c : ZMod (P * Q)) * e + ((x : ZMod (P * Q)) - (y : ZMod (P * Q))) * (1 - e) +
        netPair.1 + (pSide : ZMod (P * Q)) = e - 1)
    (hact : c = 1 ∨ inRow = (crtIdempotentNat P Q hcop : ZMod (P * Q))) :
    let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
    let K : ℕ := crtStepNat P Q hcop
    let netPair : ZMod (P * Q) × ZMod (P * Q) :=
      (c + x) • (K • (1 - e, e)) -
        (J.filter (fun u => u.val < K)).card • (1 - e, e)
    (y : ZMod (P * Q)) * e + netPair.2 = e := by
  let n : ℕ := P * Q
  let e : ZMod n := (crtIdempotentNat P Q hcop : ZMod n)
  let K : ℕ := crtStepNat P Q hcop
  have hn : 6 ≤ n := six_le_mul_of_coprime hP hQ hcop
  have hK_lt : K < n - 1 := crtStepNat_lt_pred hP hQ hcop
  let U : ZMod n × ZMod n := (0, e)
  let V : ZMod n × ZMod n := (-(1 - e), 0)
  have hUV : U - V = (1 - e, e) := by simp [U, V]
  have hU_tor : P • U = 0 := by
    have hdvdQ : Q ∣ crtIdempotentNat P Q hcop :=
      Nat.dvd_of_mod_eq_zero (crtIdempotentNat_mod_right hcop)
    rcases hdvdQ with ⟨t, ht⟩
    have hmul : (P : ZMod n) * e = 0 := by
      dsimp [e, n]
      rw [← Nat.cast_mul, ht, ← mul_assoc, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    ext <;> simp [U, Prod.smul_mk, nsmul_eq_mul, hmul]
  have hV_tor : Q • V = 0 := by
    rcases dvd_crtStepNat_left hP hQ hcop with ⟨t, ht⟩
    have he := crtIdempotent_eq_step_add_one hP hQ hcop
    have hmul : (Q : ZMod n) * (1 - e) = 0 := by
      dsimp [e, n]
      rw [he]
      have hsub : (1 : ZMod (P * Q)) - ((crtStepNat P Q hcop : ZMod (P * Q)) + 1) =
          -(crtStepNat P Q hcop : ZMod (P * Q)) := by ring
      have hqp : Q * (P * t) = (P * Q) * t := by ring
      rw [hsub, mul_neg, ← Nat.cast_mul, ht, hqp, Nat.cast_mul, ZMod.natCast_self,
        zero_mul, neg_zero]
    have hmul2 : (Q : ZMod n) * (e - 1) = 0 := by linear_combination -hmul
    ext <;> simp [V, Prod.smul_mk, nsmul_eq_mul, hmul2]
  have hv_row_ne : inRow + (y : ZMod n) * (1 - e) ≠ e :=
    ne_idem_of_add_natCast_eq_idem_sub_one (by omega) hpRow e _ hrow
  have hv_side_ne :=
    ne_idem_of_add_natCast_eq_idem_sub_one (by omega) hpSide e _ hside
  interval_cases hc_val : c
  · rcases hact with hc1 | hin
    · omega
    · simp only [Nat.cast_zero, zero_add] at hgate
      have hbal := gate_balance_at_zero hn hK_lt (U - V) hx J hgate
      have hnet0 : (0 + x) • (K • (1 - e, e)) -
          (J.filter (fun u => u.val < K)).card • (1 - e, e) = 0 := by
        rw [← hUV, Nat.zero_add]
        rcases hbal with ⟨hx0, hJ0⟩ | ⟨_, h0⟩
        · rw [hx0, hJ0]; simp
        · exact h0
      change (y : ZMod n) * e +
        ((0 + x) • (K • (1 - e, e)) -
          (J.filter (fun u => u.val < K)).card • (1 - e, e)).2 = e
      rw [hnet0, Prod.snd_zero, add_zero]
      interval_cases y
      · exfalso
        apply hv_row_ne
        rw [hin]
        simp [e]
      · simp
  · simp only [Nat.cast_one] at hgate hv_side_ne
    have hbal := gate_balance_at_one hP hQ hcop hU_tor hV_tor hx J hgate
    change (y : ZMod n) * e +
      ((1 + x) • (K • (1 - e, e)) -
        (J.filter (fun u => u.val < K)).card • (1 - e, e)).2 = e
    change (1 : ZMod n) * e + ((x : ZMod n) - (y : ZMod n)) * (1 - e) +
      ((1 + x) • (K • (1 - e, e)) -
        (J.filter (fun u => u.val < K)).card • (1 - e, e)).1 ≠ e at hv_side_ne
    rw [← hUV] at hv_side_ne ⊢
    rcases hbal with ⟨hx0, hnet0⟩ | ⟨hx1, hnetU | hnetV⟩
    · rw [hnet0] at hv_side_ne ⊢
      subst hx0
      interval_cases y
      · exfalso; apply hv_side_ne; simp
      · simp
    · rw [hnetU] at hv_side_ne ⊢
      subst hx1
      interval_cases y
      · simp [U]
      · exfalso; apply hv_side_ne; simp [U]
    · rw [hnetV] at hv_side_ne ⊢
      subst hx1
      interval_cases y
      · exfalso; apply hv_side_ne; simp [V]
      · simp [V]

theorem mul_idem_ne_zero_of_pos_lt {P Q d : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q) (hd_pos : 1 ≤ d) (hd_lt : d < P) :
    (d : ZMod (P * Q)) * (crtIdempotentNat P Q hcop : ZMod (P * Q)) ≠ 0 := by
  have hn := six_le_mul_of_coprime hP hQ hcop
  have : NeZero (P * Q) := ⟨by omega⟩
  intro h0
  rw [← Nat.cast_mul] at h0
  have hdvdPQ : (P * Q) ∣ (d * crtIdempotentNat P Q hcop) :=
    (ZMod.natCast_eq_zero_iff _ _).mp h0
  have hdvdP : P ∣ (d * crtIdempotentNat P Q hcop) := dvd_trans (dvd_mul_right P Q) hdvdPQ
  rcases dvd_crtStepNat_left hP hQ hcop with ⟨a, ha⟩
  have h2 := two_le_crtIdempotentNat hP hQ hcop
  have he_eq : crtIdempotentNat P Q hcop = P * a + 1 := by
    unfold crtStepNat at ha; omega
  have hcop_e : Nat.Coprime P (crtIdempotentNat P Q hcop) := by
    rw [he_eq]
    simp
  have hPdvd : P ∣ d := hcop_e.dvd_of_dvd_mul_right hdvdP
  have hge := Nat.le_of_dvd (by omega) hPdvd
  omega

theorem mul_one_sub_idem_ne_zero_of_pos_lt {P Q d : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q) (hd_pos : 1 ≤ d) (hd_lt : d < Q) :
    (d : ZMod (P * Q)) * (1 - (crtIdempotentNat P Q hcop : ZMod (P * Q))) ≠ 0 := by
  have hn := six_le_mul_of_coprime hP hQ hcop
  have : NeZero (P * Q) := ⟨by omega⟩
  have he := crtIdempotent_eq_step_add_one hP hQ hcop
  intro h0
  have hstep : (d : ZMod (P * Q)) * (crtStepNat P Q hcop : ZMod (P * Q)) = 0 := by
    rw [he] at h0
    linear_combination -h0
  rw [← Nat.cast_mul] at hstep
  have hdvdPQ : (P * Q) ∣ (d * crtStepNat P Q hcop) :=
    (ZMod.natCast_eq_zero_iff _ _).mp hstep
  have hdvdQ : Q ∣ (d * crtStepNat P Q hcop) := dvd_trans (dvd_mul_left Q P) hdvdPQ
  rcases dvd_crtStepNat_succ_right hP hQ hcop with ⟨b, hb⟩
  have hcop_K : Nat.Coprime Q (crtStepNat P Q hcop) := by
    refine Nat.coprime_of_dvd' fun p hp hpQ hpK => ?_
    have hp1 : p ∣ 1 := by
      have hQb : p ∣ Q * b := dvd_trans hpQ (dvd_mul_right Q b)
      rw [← hb] at hQb
      exact (Nat.dvd_add_right hpK).mp hQb
    exact hp1
  have hQdvd : Q ∣ d := hcop_K.dvd_of_dvd_mul_right hdvdQ
  have hge := Nat.le_of_dvd (by omega) hQdvd
  omega

/-! ## Section B: Universal Sharpened OR-Propagation Array (`R_n^* = 9(2n + 1 - P - Q) - 1`) -/

/-- Structured coordinate set of the two-array OR-propagation ambient group of rank
`s = 3 * (dP + dQ) + 3` (`Proposition 3.3` specialized to `h_P = h_Q = 1`). -/
inductive ArrayCoord (dP dQ : ℕ) : Type
  | origLeft
  | origRight
  | rowEdgeLeft (t : Fin dP)
  | sideEdgeLeft (t : Fin dP)
  | gateLeft (t : Fin dP)
  | rowEdgeRight (t : Fin dQ)
  | sideEdgeRight (t : Fin dQ)
  | gateRight (t : Fin dQ)
  | centralEdge
  deriving DecidableEq

def arrayCoordSumEquiv (dP dQ : ℕ) :
    ArrayCoord dP dQ ≃
      ((Fin 1 ⊕ Fin 1) ⊕ ((Fin dP ⊕ Fin dP) ⊕ Fin dP)) ⊕
      (((Fin dQ ⊕ Fin dQ) ⊕ Fin dQ) ⊕ Fin 1) where
  toFun
    | .origLeft => .inl (.inl (.inl 0))
    | .origRight => .inl (.inl (.inr 0))
    | .rowEdgeLeft t => .inl (.inr (.inl (.inl t)))
    | .sideEdgeLeft t => .inl (.inr (.inl (.inr t)))
    | .gateLeft t => .inl (.inr (.inr t))
    | .rowEdgeRight t => .inr (.inl (.inl (.inl t)))
    | .sideEdgeRight t => .inr (.inl (.inl (.inr t)))
    | .gateRight t => .inr (.inl (.inr t))
    | .centralEdge => .inr (.inr 0)
  invFun
    | .inl (.inl (.inl _)) => .origLeft
    | .inl (.inl (.inr _)) => .origRight
    | .inl (.inr (.inl (.inl t))) => .rowEdgeLeft t
    | .inl (.inr (.inl (.inr t))) => .sideEdgeLeft t
    | .inl (.inr (.inr t)) => .gateLeft t
    | .inr (.inl (.inl (.inl t))) => .rowEdgeRight t
    | .inr (.inl (.inl (.inr t))) => .sideEdgeRight t
    | .inr (.inl (.inr t)) => .gateRight t
    | .inr (.inr _) => .centralEdge
  left_inv c := by cases c <;> rfl
  right_inv s := by
    rcases s with ((a | b) | ((t | t) | t)) | (((t | t) | t) | c)
    · fin_cases a; rfl
    · fin_cases b; rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · fin_cases c; rfl

instance instFintypeArrayCoord (dP dQ : ℕ) : Fintype (ArrayCoord dP dQ) :=
  Fintype.ofEquiv _ (arrayCoordSumEquiv dP dQ).symm

/-- Bijection between `ArrayCoord dP dQ` and `Fin (3 * (dP + dQ) + 3)`. -/
def arrayCoordFinEquiv (dP dQ : ℕ) :
    ArrayCoord dP dQ ≃ Fin (3 * (dP + dQ) + 3) :=
  let eOrig : Fin 1 ⊕ Fin 1 ≃ Fin (1 + 1) := finSumFinEquiv
  let eLP : (Fin dP ⊕ Fin dP) ⊕ Fin dP ≃ Fin ((dP + dP) + dP) :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  let eL : (Fin 1 ⊕ Fin 1) ⊕ ((Fin dP ⊕ Fin dP) ⊕ Fin dP) ≃
      Fin ((1 + 1) + ((dP + dP) + dP)) :=
    (Equiv.sumCongr eOrig eLP).trans finSumFinEquiv
  let eRQ : (Fin dQ ⊕ Fin dQ) ⊕ Fin dQ ≃ Fin ((dQ + dQ) + dQ) :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  let eR : ((Fin dQ ⊕ Fin dQ) ⊕ Fin dQ) ⊕ Fin 1 ≃ Fin (((dQ + dQ) + dQ) + 1) :=
    (Equiv.sumCongr eRQ (Equiv.refl _)).trans finSumFinEquiv
  (arrayCoordSumEquiv dP dQ).trans
    (((Equiv.sumCongr eL eR).trans finSumFinEquiv).trans (finCongr (by omega)))

/-- Structured index set of the `M = 3 * (dP + dQ) + 3` CRT-rewired terms, with `.sharedAdd`
placed at the exempt position `0`. -/
inductive ArraySpecIndex (dP dQ : ℕ) : Type
  | sharedAdd
  | endZeroLeft
  | endSuccLeft (t : Fin dP)
  | opXLeft (t : Fin dP)
  | opYLeft (t : Fin dP)
  | endZeroRight
  | endSuccRight (t : Fin dQ)
  | opXRight (t : Fin dQ)
  | opYRight (t : Fin dQ)
  deriving DecidableEq

/-- Non-exempt tail constructors of `ArraySpecIndex dP dQ`. -/
def arraySpecTailEquiv (dP dQ : ℕ) :
    ((Fin 1 ⊕ ((Fin dP ⊕ Fin dP) ⊕ Fin dP)) ⊕
      (Fin 1 ⊕ ((Fin dQ ⊕ Fin dQ) ⊕ Fin dQ))) ≃
    Fin (3 * (dP + dQ) + 2) :=
  let eLP : (Fin dP ⊕ Fin dP) ⊕ Fin dP ≃ Fin ((dP + dP) + dP) :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  let eL : Fin 1 ⊕ ((Fin dP ⊕ Fin dP) ⊕ Fin dP) ≃ Fin (1 + ((dP + dP) + dP)) :=
    (Equiv.sumCongr (Equiv.refl _) eLP).trans finSumFinEquiv
  let eRQ : (Fin dQ ⊕ Fin dQ) ⊕ Fin dQ ≃ Fin ((dQ + dQ) + dQ) :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  let eR : Fin 1 ⊕ ((Fin dQ ⊕ Fin dQ) ⊕ Fin dQ) ≃ Fin (1 + ((dQ + dQ) + dQ)) :=
    (Equiv.sumCongr (Equiv.refl _) eRQ).trans finSumFinEquiv
  ((Equiv.sumCongr eL eR).trans finSumFinEquiv).trans (finCongr (by omega))

/-- Bijection `ArraySpecIndex dP dQ ≃ Fin ((3 * (dP + dQ) + 1) + 2)` sending `.sharedAdd`
identically to the exempt index `0`. -/
def arraySpecFinEquiv (dP dQ : ℕ) :
    ArraySpecIndex dP dQ ≃ Fin ((3 * (dP + dQ) + 1) + 2) where
  toFun
    | .sharedAdd => 0
    | .endZeroLeft => Fin.succ (arraySpecTailEquiv dP dQ (.inl (.inl 0)))
    | .endSuccLeft t => Fin.succ (arraySpecTailEquiv dP dQ (.inl (.inr (.inl (.inl t)))))
    | .opXLeft t => Fin.succ (arraySpecTailEquiv dP dQ (.inl (.inr (.inl (.inr t)))))
    | .opYLeft t => Fin.succ (arraySpecTailEquiv dP dQ (.inl (.inr (.inr t))))
    | .endZeroRight => Fin.succ (arraySpecTailEquiv dP dQ (.inr (.inl 0)))
    | .endSuccRight t => Fin.succ (arraySpecTailEquiv dP dQ (.inr (.inr (.inl (.inl t)))))
    | .opXRight t => Fin.succ (arraySpecTailEquiv dP dQ (.inr (.inr (.inl (.inr t)))))
    | .opYRight t => Fin.succ (arraySpecTailEquiv dP dQ (.inr (.inr (.inr t))))
  invFun := Fin.cases .sharedAdd fun r =>
    match (arraySpecTailEquiv dP dQ).symm r with
    | .inl (.inl _) => .endZeroLeft
    | .inl (.inr (.inl (.inl t))) => .endSuccLeft t
    | .inl (.inr (.inl (.inr t))) => .opXLeft t
    | .inl (.inr (.inr t)) => .opYLeft t
    | .inr (.inl _) => .endZeroRight
    | .inr (.inr (.inl (.inl t))) => .endSuccRight t
    | .inr (.inr (.inl (.inr t))) => .opXRight t
    | .inr (.inr (.inr t)) => .opYRight t
  left_inv idx := by
    cases idx <;> simp
  right_inv k := by
    refine Fin.cases ?_ (fun r => ?_) k
    · rfl
    · simp only [Fin.cases_succ]
      generalize hs : (arraySpecTailEquiv dP dQ).symm r = s
      have hr : arraySpecTailEquiv dP dQ s = r := by
        rw [← hs, Equiv.apply_symm_apply]
      rcases s with (a | ((t | t) | t)) | (b | ((t | t) | t))
      · rw [Subsingleton.elim a 0] at hr; simp [hr]
      · simp [hr]
      · simp [hr]
      · simp [hr]
      · rw [Subsingleton.elim b 0] at hr; simp [hr]
      · simp [hr]
      · simp [hr]
      · simp [hr]

instance instFintypeArraySpecIndex (dP dQ : ℕ) : Fintype (ArraySpecIndex dP dQ) :=
  Fintype.ofEquiv _ (arraySpecFinEquiv dP dQ).symm

theorem sum_arraySpecIndex {M : Type*} [AddCommMonoid M] {dP dQ : ℕ}
    (f : ArraySpecIndex dP dQ → M) :
    (∑ idx : ArraySpecIndex dP dQ, f idx) =
      f .sharedAdd +
      f .endZeroLeft +
      (∑ t : Fin dP, f (.endSuccLeft t)) +
      (∑ t : Fin dP, f (.opXLeft t)) +
      (∑ t : Fin dP, f (.opYLeft t)) +
      f .endZeroRight +
      (∑ t : Fin dQ, f (.endSuccRight t)) +
      (∑ t : Fin dQ, f (.opXRight t)) +
      (∑ t : Fin dQ, f (.opYRight t)) := by
  rw [← Equiv.sum_comp (arraySpecFinEquiv dP dQ).symm, Fin.sum_univ_succ]
  change f .sharedAdd +
    (∑ r : Fin (3 * (dP + dQ) + 2), f ((arraySpecFinEquiv dP dQ).symm (Fin.succ r))) = _
  rw [← Equiv.sum_comp (arraySpecTailEquiv dP dQ)]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one]
  have h1 : f ((arraySpecFinEquiv dP dQ).symm
      (Fin.succ (arraySpecTailEquiv dP dQ (.inl (.inl 0))))) = f .endZeroLeft := by
    simp [arraySpecFinEquiv]
  have h2 : ∀ t : Fin dP, f ((arraySpecFinEquiv dP dQ).symm
      (Fin.succ (arraySpecTailEquiv dP dQ (.inl (.inr (.inl (.inl t))))))) =
      f (.endSuccLeft t) := fun t => by simp [arraySpecFinEquiv]
  have h3 : ∀ t : Fin dP, f ((arraySpecFinEquiv dP dQ).symm
      (Fin.succ (arraySpecTailEquiv dP dQ (.inl (.inr (.inl (.inr t))))))) =
      f (.opXLeft t) := fun t => by simp [arraySpecFinEquiv]
  have h4 : ∀ t : Fin dP, f ((arraySpecFinEquiv dP dQ).symm
      (Fin.succ (arraySpecTailEquiv dP dQ (.inl (.inr (.inr t)))))) =
      f (.opYLeft t) := fun t => by simp [arraySpecFinEquiv]
  have h5 : f ((arraySpecFinEquiv dP dQ).symm
      (Fin.succ (arraySpecTailEquiv dP dQ (.inr (.inl 0))))) = f .endZeroRight := by
    simp [arraySpecFinEquiv]
  have h6 : ∀ t : Fin dQ, f ((arraySpecFinEquiv dP dQ).symm
      (Fin.succ (arraySpecTailEquiv dP dQ (.inr (.inr (.inl (.inl t))))))) =
      f (.endSuccRight t) := fun t => by simp [arraySpecFinEquiv]
  have h7 : ∀ t : Fin dQ, f ((arraySpecFinEquiv dP dQ).symm
      (Fin.succ (arraySpecTailEquiv dP dQ (.inr (.inr (.inl (.inr t))))))) =
      f (.opXRight t) := fun t => by simp [arraySpecFinEquiv]
  have h8 : ∀ t : Fin dQ, f ((arraySpecFinEquiv dP dQ).symm
      (Fin.succ (arraySpecTailEquiv dP dQ (.inr (.inr (.inr t)))))) =
      f (.opYRight t) := fun t => by simp [arraySpecFinEquiv]
  simp_rw [h1, h2, h3, h4, h5, h6, h7, h8]
  abel

/-- Structured index set of the unspecified terms of `W` (shared identically by `W` and `W'`). -/
inductive ArrayUnspecIndex (P Q dP dQ : ℕ) : Type
  | origLeftCopy (u : Fin (P - 2))
  | origRightCopy (u : Fin (Q - 2))
  | rowEdgeLeftPure (t : Fin dP) (u : Fin (P * Q - 2))
  | sideEdgeLeftPure (t : Fin dP) (u : Fin (P * Q - 2))
  | gateLeftAux (t : Fin dP) (u : Fin (P * Q - 1))
  | rowEdgeRightPure (t : Fin dQ) (u : Fin (P * Q - 2))
  | sideEdgeRightPure (t : Fin dQ) (u : Fin (P * Q - 2))
  | gateRightAux (t : Fin dQ) (u : Fin (P * Q - 1))
  | centralEdgePure (u : Fin (P * Q - 2))
  deriving DecidableEq

def arrayUnspecSumEquiv (P Q dP dQ : ℕ) :
    ArrayUnspecIndex P Q dP dQ ≃
      ((Fin (P - 2) ⊕ Fin (Q - 2)) ⊕
        (((Fin dP × Fin (P * Q - 2)) ⊕ (Fin dP × Fin (P * Q - 2))) ⊕
          (Fin dP × Fin (P * Q - 1)))) ⊕
      ((((Fin dQ × Fin (P * Q - 2)) ⊕ (Fin dQ × Fin (P * Q - 2))) ⊕
          (Fin dQ × Fin (P * Q - 1))) ⊕
        Fin (P * Q - 2)) where
  toFun
    | .origLeftCopy u => .inl (.inl (.inl u))
    | .origRightCopy u => .inl (.inl (.inr u))
    | .rowEdgeLeftPure t u => .inl (.inr (.inl (.inl (t, u))))
    | .sideEdgeLeftPure t u => .inl (.inr (.inl (.inr (t, u))))
    | .gateLeftAux t u => .inl (.inr (.inr (t, u)))
    | .rowEdgeRightPure t u => .inr (.inl (.inl (.inl (t, u))))
    | .sideEdgeRightPure t u => .inr (.inl (.inl (.inr (t, u))))
    | .gateRightAux t u => .inr (.inl (.inr (t, u)))
    | .centralEdgePure u => .inr (.inr u)
  invFun
    | .inl (.inl (.inl u)) => .origLeftCopy u
    | .inl (.inl (.inr u)) => .origRightCopy u
    | .inl (.inr (.inl (.inl (t, u)))) => .rowEdgeLeftPure t u
    | .inl (.inr (.inl (.inr (t, u)))) => .sideEdgeLeftPure t u
    | .inl (.inr (.inr (t, u))) => .gateLeftAux t u
    | .inr (.inl (.inl (.inl (t, u)))) => .rowEdgeRightPure t u
    | .inr (.inl (.inl (.inr (t, u)))) => .sideEdgeRightPure t u
    | .inr (.inl (.inr (t, u))) => .gateRightAux t u
    | .inr (.inr u) => .centralEdgePure u
  left_inv x := by cases x <;> rfl
  right_inv s := by
    rcases s with ((u | u) | (((⟨t, u⟩ | ⟨t, u⟩) | ⟨t, u⟩))) |
      ((((⟨t, u⟩ | ⟨t, u⟩) | ⟨t, u⟩)) | u) <;> rfl

instance instFintypeArrayUnspecIndex (P Q dP dQ : ℕ) :
    Fintype (ArrayUnspecIndex P Q dP dQ) :=
  Fintype.ofEquiv _ (arrayUnspecSumEquiv P Q dP dQ).symm

/-- Total number of unspecified positions in the OR-propagation array. -/
def arrayUnspecLen (P Q dP dQ : ℕ) : ℕ :=
  ((P - 2) + (Q - 2)) +
  ((dP * (P * Q - 2) + dP * (P * Q - 2)) + dP * (P * Q - 1)) +
  (((dQ * (P * Q - 2) + dQ * (P * Q - 2)) + dQ * (P * Q - 1)) + (P * Q - 2))

def arrayUnspecFinEquiv (P Q dP dQ : ℕ) :
    ArrayUnspecIndex P Q dP dQ ≃ Fin (arrayUnspecLen P Q dP dQ) :=
  let eOrig : Fin (P - 2) ⊕ Fin (Q - 2) ≃ Fin ((P - 2) + (Q - 2)) := finSumFinEquiv
  let eL1 : (Fin dP × Fin (P * Q - 2)) ⊕ (Fin dP × Fin (P * Q - 2)) ≃
      Fin (dP * (P * Q - 2) + dP * (P * Q - 2)) :=
    (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
  let eLP : ((Fin dP × Fin (P * Q - 2)) ⊕ (Fin dP × Fin (P * Q - 2))) ⊕
      (Fin dP × Fin (P * Q - 1)) ≃
      Fin ((dP * (P * Q - 2) + dP * (P * Q - 2)) + dP * (P * Q - 1)) :=
    (Equiv.sumCongr eL1 finProdFinEquiv).trans finSumFinEquiv
  let eL := (Equiv.sumCongr eOrig eLP).trans finSumFinEquiv
  let eR1 : (Fin dQ × Fin (P * Q - 2)) ⊕ (Fin dQ × Fin (P * Q - 2)) ≃
      Fin (dQ * (P * Q - 2) + dQ * (P * Q - 2)) :=
    (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
  let eRQ : ((Fin dQ × Fin (P * Q - 2)) ⊕ (Fin dQ × Fin (P * Q - 2))) ⊕
      (Fin dQ × Fin (P * Q - 1)) ≃
      Fin ((dQ * (P * Q - 2) + dQ * (P * Q - 2)) + dQ * (P * Q - 1)) :=
    (Equiv.sumCongr eR1 finProdFinEquiv).trans finSumFinEquiv
  let eR := (Equiv.sumCongr eRQ (Equiv.refl _)).trans finSumFinEquiv
  (arrayUnspecSumEquiv P Q dP dQ).trans
    (((Equiv.sumCongr eL eR).trans finSumFinEquiv).trans
      (finCongr (by unfold arrayUnspecLen; omega)))

theorem sum_arrayUnspecIndex {M : Type*} [AddCommMonoid M] {P Q dP dQ : ℕ}
    (f : ArrayUnspecIndex P Q dP dQ → M) :
    (∑ idx : ArrayUnspecIndex P Q dP dQ, f idx) =
      (∑ u : Fin (P - 2), f (.origLeftCopy u)) +
      (∑ u : Fin (Q - 2), f (.origRightCopy u)) +
      (∑ t : Fin dP, ∑ u : Fin (P * Q - 2), f (.rowEdgeLeftPure t u)) +
      (∑ t : Fin dP, ∑ u : Fin (P * Q - 2), f (.sideEdgeLeftPure t u)) +
      (∑ t : Fin dP, ∑ u : Fin (P * Q - 1), f (.gateLeftAux t u)) +
      (∑ t : Fin dQ, ∑ u : Fin (P * Q - 2), f (.rowEdgeRightPure t u)) +
      (∑ t : Fin dQ, ∑ u : Fin (P * Q - 2), f (.sideEdgeRightPure t u)) +
      (∑ t : Fin dQ, ∑ u : Fin (P * Q - 1), f (.gateRightAux t u)) +
      (∑ u : Fin (P * Q - 2), f (.centralEdgePure u)) := by
  rw [← Equiv.sum_comp (arrayUnspecSumEquiv P Q dP dQ).symm]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, arrayUnspecSumEquiv,
    Equiv.coe_fn_symm_mk]
  abel

/-- Exact length identity `uLen + (3 * (dP + dQ) + 3) = (3 * (dP + dQ) + 3) * (P * Q - 1)` when
`dP = P * Q - P` and `dQ = P * Q - Q`. -/
theorem arrayUnspecLen_add_spec {P Q dP dQ : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q) (hdP : dP = P * Q - P) (hdQ : dQ = P * Q - Q) :
    arrayUnspecLen P Q dP dQ + ((3 * (dP + dQ) + 1) + 2) =
      (3 * (dP + dQ) + 3) * (P * Q - 1) := by
  have hn := six_le_mul_of_coprime hP hQ hcop
  have hP_le : P ≤ P * Q := Nat.le_mul_of_pos_right P (by omega)
  have hQ_le : Q ≤ P * Q := Nat.le_mul_of_pos_left Q (by omega)
  unfold arrayUnspecLen
  zify [hP_le, hQ_le, hdP, hdQ, (by omega : 2 ≤ P), (by omega : 2 ≤ Q),
    (by omega : 2 ≤ P * Q), (by omega : 1 ≤ P * Q)]
  ring

/-- Next row-one edge coordinate after operation `t` in the left (`P`) array. -/
def nextRowCoordLeft {dP₀ dQ₀ : ℕ} (t : Fin (dP₀ + 1)) :
    ArrayCoord (dP₀ + 1) (dQ₀ + 1) :=
  Fin.lastCases .centralEdge (fun t₀ => .rowEdgeLeft (Fin.succ t₀)) t

/-- Next row-one edge coordinate after operation `t` in the right (`Q`) array. -/
def nextRowCoordRight {dP₀ dQ₀ : ℕ} (t : Fin (dQ₀ + 1)) :
    ArrayCoord (dP₀ + 1) (dQ₀ + 1) :=
  Fin.lastCases .centralEdge (fun t₀ => .rowEdgeRight (Fin.succ t₀)) t

/-- Inner Lemma 3.1 difference `D_t^(P) = U_t^(P) - V_t^(P)` at operation `t` of the left array. -/
def leftOpDiff {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q) (t : Fin (dP₀ + 1)) :
    ArrayCoord (dP₀ + 1) (dQ₀ + 1) → ZMod (P * Q) :=
  let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
  Pi.single (.sideEdgeLeft t) (-e) + Pi.single (nextRowCoordLeft t) (-(1 - e))

/-- Inner Lemma 3.1 difference `D_t^(Q) = U_t^(Q) - V_t^(Q)` at operation `t` of the right array. -/
def rightOpDiff {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q) (t : Fin (dQ₀ + 1)) :
    ArrayCoord (dP₀ + 1) (dQ₀ + 1) → ZMod (P * Q) :=
  let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
  Pi.single (nextRowCoordRight t) e + Pi.single (.sideEdgeRight t) (1 - e)

/-- The `M = 3 * (dP + dQ) + 3` CRT-rewired terms `A` in `W'` (`Proposition 3.3`). -/
def arrayRewiredSpec {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q) :
    ArraySpecIndex (dP₀ + 1) (dQ₀ + 1) → (ArrayCoord (dP₀ + 1) (dQ₀ + 1) → ZMod (P * Q))
  | .sharedAdd =>
      let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
      Pi.single .origLeft (1 - e) + Pi.single .origRight e
  | .endZeroLeft =>
      let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
      Pi.single .origLeft e + Pi.single (.rowEdgeLeft 0) (1 - e)
  | .endSuccLeft t =>
      let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
      Pi.single .origLeft e + Pi.single (.sideEdgeLeft t) (1 - e) +
        Pi.single (.gateLeft t) 1 + crtStepNat P Q hcop • leftOpDiff hcop t
  | .opXLeft t =>
      let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
      Pi.single .origLeft (1 - e) + Pi.single (.sideEdgeLeft t) e +
        Pi.single (.gateLeft t) 1 + crtStepNat P Q hcop • leftOpDiff hcop t
  | .opYLeft t =>
      let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
      Pi.single (.rowEdgeLeft t) e + Pi.single (.sideEdgeLeft t) (-e) +
        Pi.single (nextRowCoordLeft t) (1 - e)
  | .endZeroRight =>
      let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
      Pi.single .origRight (1 - e) + Pi.single (.rowEdgeRight 0) e
  | .endSuccRight t =>
      let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
      Pi.single .origRight (1 - e) + Pi.single (.sideEdgeRight t) e +
        Pi.single (.gateRight t) 1 + crtStepNat P Q hcop • rightOpDiff hcop t
  | .opXRight t =>
      let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
      Pi.single .origRight e + Pi.single (.sideEdgeRight t) (1 - e) +
        Pi.single (.gateRight t) 1 + crtStepNat P Q hcop • rightOpDiff hcop t
  | .opYRight t =>
      let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
      Pi.single (.rowEdgeRight t) (1 - e) + Pi.single (.sideEdgeRight t) (-(1 - e)) +
        Pi.single (nextRowCoordRight t) e

/-- Component-pairing permutation `σ` forming the zero-sumfree sequence `W` from `A` via
`X k = (A k)_P + (A (σ k))_Q` (`Proposition 3.3`, items `(1)–(3)`). -/
def arrayPairingSigma (dP₀ dQ₀ : ℕ) :
    Equiv.Perm (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)) where
  toFun
    | .sharedAdd => .endZeroRight
    | .endZeroLeft => .sharedAdd
    | .endSuccLeft t => .opXLeft t
    | .opXLeft t => .endSuccLeft t
    | .opYLeft t => Fin.cases .endZeroLeft (fun t₀ => .opYLeft (Fin.castSucc t₀)) t
    | .endZeroRight => .opYRight 0
    | .endSuccRight t => .opXRight t
    | .opXRight t => .endSuccRight t
    | .opYRight t =>
        Fin.lastCases (.opYLeft (Fin.last dP₀)) (fun t₀ => .opYRight (Fin.succ t₀)) t
  invFun
    | .sharedAdd => .endZeroLeft
    | .endZeroLeft => .opYLeft 0
    | .endSuccLeft t => .opXLeft t
    | .opXLeft t => .endSuccLeft t
    | .opYLeft t =>
        Fin.lastCases (.opYRight (Fin.last dQ₀)) (fun t₀ => .opYLeft (Fin.succ t₀)) t
    | .endZeroRight => .sharedAdd
    | .endSuccRight t => .opXRight t
    | .opXRight t => .endSuccRight t
    | .opYRight t => Fin.cases .endZeroRight (fun t₀ => .opYRight (Fin.castSucc t₀)) t
  left_inv idx := by
    cases idx with
    | opYLeft t =>
        refine Fin.cases ?_ (fun t₀ => ?_) t <;> simp
    | opYRight t =>
        refine Fin.lastCases ?_ (fun t₀ => ?_) t <;> simp
    | _ => simp
  right_inv idx := by
    cases idx with
    | opYLeft t =>
        refine Fin.lastCases ?_ (fun t₀ => ?_) t <;> simp
    | opYRight t =>
        refine Fin.cases ?_ (fun t₀ => ?_) t <;> simp
    | _ => simp

/-- The `M` specified terms `X` of the zero-sumfree sequence `W`. -/
def arrayOrigSpec {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q)
    (k : ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)) :
    ArrayCoord (dP₀ + 1) (dQ₀ + 1) → ZMod (P * Q) :=
  projFirst P Q hcop (arrayRewiredSpec hcop k) +
    projSecond P Q hcop (arrayRewiredSpec hcop (arrayPairingSigma dP₀ dQ₀ k))

/-- The unspecified terms of `W` (shared identically with `W'`). -/
def arrayUnspecSeq {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q) :
    ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1) →
      (ArrayCoord (dP₀ + 1) (dQ₀ + 1) → ZMod (P * Q))
  | .origLeftCopy _ => Pi.single .origLeft 1
  | .origRightCopy _ => Pi.single .origRight 1
  | .rowEdgeLeftPure t _ => Pi.single (.rowEdgeLeft t) 1
  | .sideEdgeLeftPure t _ => Pi.single (.sideEdgeLeft t) 1
  | .gateLeftAux t u =>
      Pi.single (.gateLeft t) 1 +
        (if u.val < crtStepNat P Q hcop then -leftOpDiff hcop t else 0)
  | .rowEdgeRightPure t _ => Pi.single (.rowEdgeRight t) 1
  | .sideEdgeRightPure t _ => Pi.single (.sideEdgeRight t) 1
  | .gateRightAux t u =>
      Pi.single (.gateRight t) 1 +
        (if u.val < crtStepNat P Q hcop then -rightOpDiff hcop t else 0)
  | .centralEdgePure _ => Pi.single .centralEdge 1

/-- Omitted target `tStar` for the CRT-rewired array `W'`. -/
def arrayTarget {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q) :
    ArrayCoord (dP₀ + 1) (dQ₀ + 1) → ZMod (P * Q)
  | .origLeft => ((P - 1 : ℕ) : ZMod (P * Q))
  | .origRight => ((Q - 1 : ℕ) : ZMod (P * Q))
  | .rowEdgeLeft _ => -(crtIdempotentNat P Q hcop : ZMod (P * Q))
  | .sideEdgeLeft _ => -(crtIdempotentNat P Q hcop : ZMod (P * Q))
  | .gateLeft _ => 0
  | .rowEdgeRight _ => (crtIdempotentNat P Q hcop : ZMod (P * Q)) - 1
  | .sideEdgeRight _ => (crtIdempotentNat P Q hcop : ZMod (P * Q)) - 1
  | .gateRight _ => 0
  | .centralEdge => 0

theorem projFirst_add {ι : Type*} (P Q : ℕ) (hcop : Nat.Coprime P Q)
    (u v : ι → ZMod (P * Q)) :
    projFirst P Q hcop (u + v) = projFirst P Q hcop u + projFirst P Q hcop v := by
  ext c; simp [projFirst, mul_add]

theorem projSecond_add {ι : Type*} (P Q : ℕ) (hcop : Nat.Coprime P Q)
    (u v : ι → ZMod (P * Q)) :
    projSecond P Q hcop (u + v) = projSecond P Q hcop u + projSecond P Q hcop v := by
  ext c; simp [projSecond, mul_add]

theorem projFirst_single {ι : Type*} [DecidableEq ι] (P Q : ℕ) (hcop : Nat.Coprime P Q)
    (c₀ : ι) (val : ZMod (P * Q)) :
    projFirst P Q hcop (Pi.single c₀ val) =
      Pi.single c₀ ((crtIdempotentNat P Q hcop : ZMod (P * Q)) * val) := by
  ext c
  by_cases h : c = c₀
  · subst h; simp [projFirst]
  · simp [projFirst, Pi.single_eq_of_ne h]

theorem projSecond_single {ι : Type*} [DecidableEq ι] (P Q : ℕ) (hcop : Nat.Coprime P Q)
    (c₀ : ι) (val : ZMod (P * Q)) :
    projSecond P Q hcop (Pi.single c₀ val) =
      Pi.single c₀ ((1 - (crtIdempotentNat P Q hcop : ZMod (P * Q))) * val) := by
  ext c
  by_cases h : c = c₀
  · subst h; simp [projSecond]
  · simp [projSecond, Pi.single_eq_of_ne h]

/-- Closed-form vector description of `arrayOrigSpec` in `W` after recombining paired `P`- and
`Q`-components. -/
def arrayOrigClosed {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q) :
    ArraySpecIndex (dP₀ + 1) (dQ₀ + 1) → (ArrayCoord (dP₀ + 1) (dQ₀ + 1) → ZMod (P * Q))
  | .sharedAdd => Pi.single .origRight 1
  | .endZeroLeft => Pi.single .origLeft 1
  | .endSuccLeft t =>
      Pi.single .origLeft 1 + Pi.single (.gateLeft t) 1 +
        crtStepNat P Q hcop • leftOpDiff hcop t
  | .opXLeft t =>
      Pi.single (.sideEdgeLeft t) 1 + Pi.single (.gateLeft t) 1 +
        crtStepNat P Q hcop • leftOpDiff hcop t
  | .opYLeft t =>
      Pi.single (.rowEdgeLeft t) 1 +
        Pi.single (.sideEdgeLeft t) (-(crtIdempotentNat P Q hcop : ZMod (P * Q)))
  | .endZeroRight =>
      Pi.single (.rowEdgeRight 0) 1 +
        Pi.single (.sideEdgeRight 0) (-(1 - (crtIdempotentNat P Q hcop : ZMod (P * Q))))
  | .endSuccRight t =>
      Pi.single (.sideEdgeRight t) 1 + Pi.single (.gateRight t) 1 +
        crtStepNat P Q hcop • rightOpDiff hcop t
  | .opXRight t =>
      Pi.single (.origRight) 1 + Pi.single (.gateRight t) 1 +
        crtStepNat P Q hcop • rightOpDiff hcop t
  | .opYRight t =>
      Fin.lastCases (Pi.single .centralEdge 1)
        (fun t₀ =>
          Pi.single (.rowEdgeRight (Fin.succ t₀)) 1 +
            Pi.single (.sideEdgeRight (Fin.succ t₀))
              (-(1 - (crtIdempotentNat P Q hcop : ZMod (P * Q))))) t

private theorem projFirst_add_projSecond_pair {ι : Type*} [DecidableEq ι]
    (P Q : ℕ) (hP : 1 < P) (hQ : 1 < Q) (hcop : Nat.Coprime P Q)
    (a b c : ι) (v : ι → ZMod (P * Q)) :
    projFirst P Q hcop (Pi.single a (crtIdempotentNat P Q hcop : ZMod (P * Q)) +
        Pi.single b (1 - (crtIdempotentNat P Q hcop : ZMod (P * Q))) + v) +
      projSecond P Q hcop (Pi.single a (1 - (crtIdempotentNat P Q hcop : ZMod (P * Q))) +
        Pi.single c (crtIdempotentNat P Q hcop : ZMod (P * Q)) + v) =
      Pi.single a 1 + v := by
  have hsq := crtIdempotent_sq hP hQ hcop
  have horth := crtIdempotent_mul_one_sub hP hQ hcop
  have horth' : (1 - (crtIdempotentNat P Q hcop : ZMod (P * Q))) *
      (crtIdempotentNat P Q hcop : ZMod (P * Q)) = 0 := by linear_combination horth
  have hsq2 := one_sub_crtIdempotent_sq hP hQ hcop
  have hsum : (crtIdempotentNat P Q hcop : ZMod (P * Q)) +
      (1 - (crtIdempotentNat P Q hcop : ZMod (P * Q))) = 1 := add_sub_cancel _ _
  have hsplit := projFirst_add_projSecond P Q hcop v
  simp only [projFirst_add, projSecond_add, projFirst_single, projSecond_single,
    hsq, hsq2, horth, horth', Pi.single_zero, add_zero]
  rw [add_add_add_comm, ← Pi.single_add, hsum, hsplit]

theorem arrayOrigSpec_eq_closed {P Q dP₀ dQ₀ : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q) (k : ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)) :
    arrayOrigSpec hcop k = arrayOrigClosed hcop k := by
  have hsq := crtIdempotent_sq hP hQ hcop
  have horth := crtIdempotent_mul_one_sub hP hQ hcop
  have horth' : (1 - (crtIdempotentNat P Q hcop : ZMod (P * Q))) *
      (crtIdempotentNat P Q hcop : ZMod (P * Q)) = 0 := by linear_combination horth
  have hsq2 := one_sub_crtIdempotent_sq hP hQ hcop
  have hneg_sq : (crtIdempotentNat P Q hcop : ZMod (P * Q)) *
      (-(crtIdempotentNat P Q hcop : ZMod (P * Q))) =
      -(crtIdempotentNat P Q hcop : ZMod (P * Q)) := by linear_combination -hsq
  have hneg_orth : (crtIdempotentNat P Q hcop : ZMod (P * Q)) *
      (-(1 - (crtIdempotentNat P Q hcop : ZMod (P * Q)))) = 0 := by linear_combination -horth
  have hneg_orth' : (1 - (crtIdempotentNat P Q hcop : ZMod (P * Q))) *
      (-(crtIdempotentNat P Q hcop : ZMod (P * Q))) = 0 := by linear_combination -horth'
  have hneg_sq2 : (1 - (crtIdempotentNat P Q hcop : ZMod (P * Q))) *
      (-(1 - (crtIdempotentNat P Q hcop : ZMod (P * Q)))) =
      -(1 - (crtIdempotentNat P Q hcop : ZMod (P * Q))) := by linear_combination -hsq2
  have hsum : (crtIdempotentNat P Q hcop : ZMod (P * Q)) +
      (1 - (crtIdempotentNat P Q hcop : ZMod (P * Q))) = 1 := add_sub_cancel _ _
  cases k with
  | sharedAdd =>
      have h := projFirst_add_projSecond_pair P Q hP hQ hcop ArrayCoord.origRight
        ArrayCoord.origLeft (@ArrayCoord.rowEdgeRight (dP₀ + 1) (dQ₀ + 1) 0) 0
      rw [add_comm (Pi.single ArrayCoord.origRight _)] at h
      simpa [arrayOrigSpec, arrayOrigClosed, arrayPairingSigma, arrayRewiredSpec, add_zero] using h
  | endZeroLeft =>
      simpa [arrayOrigSpec, arrayOrigClosed, arrayPairingSigma, arrayRewiredSpec, add_zero] using
        projFirst_add_projSecond_pair P Q hP hQ hcop ArrayCoord.origLeft
          (ArrayCoord.rowEdgeLeft 0) ArrayCoord.origRight 0
  | endSuccLeft t =>
      have h := @projFirst_add_projSecond_pair (ArrayCoord (dP₀ + 1) (dQ₀ + 1)) _ P Q hP hQ hcop
        ArrayCoord.origLeft (ArrayCoord.sideEdgeLeft t) (ArrayCoord.sideEdgeLeft t)
        (Pi.single (ArrayCoord.gateLeft t) 1 + crtStepNat P Q hcop • leftOpDiff hcop t)
      simpa [arrayOrigSpec, arrayOrigClosed, arrayPairingSigma, arrayRewiredSpec, add_assoc] using h
  | opXLeft t =>
      have h := @projFirst_add_projSecond_pair (ArrayCoord (dP₀ + 1) (dQ₀ + 1)) _ P Q hP hQ hcop
        (ArrayCoord.sideEdgeLeft t) ArrayCoord.origLeft ArrayCoord.origLeft
        (Pi.single (ArrayCoord.gateLeft t) 1 + crtStepNat P Q hcop • leftOpDiff hcop t)
      rw [add_comm (Pi.single (ArrayCoord.sideEdgeLeft t) _),
        add_comm (Pi.single (ArrayCoord.sideEdgeLeft t) (1 - _))] at h
      simpa [arrayOrigSpec, arrayOrigClosed, arrayPairingSigma, arrayRewiredSpec, add_assoc] using h
  | opYLeft t =>
      refine Fin.cases ?_ (fun t₀ => ?_) t
      · simp only [arrayOrigSpec, arrayOrigClosed, arrayPairingSigma, Equiv.coe_fn_mk,
          Fin.cases_zero, arrayRewiredSpec, projFirst_add, projSecond_add, projFirst_single,
          projSecond_single, hsq, hsq2, horth, horth', hneg_sq, Pi.single_zero, zero_add, add_zero]
        rw [add_right_comm, ← Pi.single_add, hsum]
      · simp only [arrayOrigSpec, arrayOrigClosed, arrayPairingSigma, Equiv.coe_fn_mk,
          Fin.cases_succ, arrayRewiredSpec, nextRowCoordLeft, Fin.lastCases_castSucc,
          projFirst_add, projSecond_add, projFirst_single, projSecond_single,
          hsq, hsq2, horth, horth', hneg_sq, hneg_orth', Pi.single_zero, zero_add, add_zero]
        rw [add_right_comm, ← Pi.single_add, hsum]
  | endZeroRight =>
      simp only [arrayOrigSpec, arrayOrigClosed, arrayPairingSigma, Equiv.coe_fn_mk,
        arrayRewiredSpec, projFirst_add, projSecond_add, projFirst_single, projSecond_single,
        hsq, hsq2, horth, horth', hneg_sq2, Pi.single_zero, zero_add, add_zero]
      rw [← add_assoc, ← Pi.single_add, hsum]
  | endSuccRight t =>
      have h := @projFirst_add_projSecond_pair (ArrayCoord (dP₀ + 1) (dQ₀ + 1)) _ P Q hP hQ hcop
        (ArrayCoord.sideEdgeRight t) ArrayCoord.origRight ArrayCoord.origRight
        (Pi.single (ArrayCoord.gateRight t) 1 + crtStepNat P Q hcop • rightOpDiff hcop t)
      rw [add_comm (Pi.single (ArrayCoord.sideEdgeRight t) _),
        add_comm (Pi.single (ArrayCoord.sideEdgeRight t) (1 - _))] at h
      simpa [arrayOrigSpec, arrayOrigClosed, arrayPairingSigma, arrayRewiredSpec, add_assoc] using h
  | opXRight t =>
      have h := @projFirst_add_projSecond_pair (ArrayCoord (dP₀ + 1) (dQ₀ + 1)) _ P Q hP hQ hcop
        ArrayCoord.origRight (ArrayCoord.sideEdgeRight t) (ArrayCoord.sideEdgeRight t)
        (Pi.single (ArrayCoord.gateRight t) 1 + crtStepNat P Q hcop • rightOpDiff hcop t)
      simpa [arrayOrigSpec, arrayOrigClosed, arrayPairingSigma, arrayRewiredSpec, add_assoc] using h
  | opYRight t =>
      refine Fin.lastCases ?_ (fun t₀ => ?_) t
      · simp only [arrayOrigSpec, arrayOrigClosed, arrayPairingSigma, Equiv.coe_fn_mk,
          Fin.lastCases_last, arrayRewiredSpec, nextRowCoordRight, nextRowCoordLeft,
          projFirst_add, projSecond_add, projFirst_single, projSecond_single,
          hsq, hsq2, horth, horth', hneg_orth, hneg_orth', Pi.single_zero, zero_add, add_zero]
        rw [← Pi.single_add, hsum]
      · simp only [arrayOrigSpec, arrayOrigClosed, arrayPairingSigma, Equiv.coe_fn_mk,
          Fin.lastCases_castSucc, arrayRewiredSpec, nextRowCoordRight,
          projFirst_add, projSecond_add, projFirst_single, projSecond_single,
          hsq, hsq2, horth, horth', hneg_orth, hneg_sq2, Pi.single_zero, zero_add, add_zero]
        rw [← add_assoc, ← Pi.single_add, hsum]

private lemma eq_empty_of_card_le_of_cast_eq_zero {α : Type*} {n : ℕ} (hn : 2 ≤ n)
    {S : Finset α} (hcard : S.card ≤ n - 1) (hsum : (S.card : ZMod n) = 0) : S = ∅ := by
  have : NeZero n := ⟨by omega⟩
  have hdvd : n ∣ S.card := (ZMod.natCast_eq_zero_iff _ _).mp hsum
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · exact Finset.card_eq_zero.mp h0
  · exfalso; have := Nat.le_of_dvd hpos hdvd; omega

private lemma gate_pair_net_zero {P Q : ℕ} (hP : 1 < P) (hQ : 1 < Q) (hcop : Nat.Coprime P Q)
    {α : Type*} [AddCommGroup α] (v : α)
    {x : ℕ} (hx : x ≤ 1) (J : Finset (Fin (P * Q - 1)))
    (hgate : (x : ZMod (P * Q)) + (J.card : ZMod (P * Q)) = 0) :
    x • (crtStepNat P Q hcop • v) -
      (J.filter (fun u => u.val < crtStepNat P Q hcop)).card • v = 0 := by
  have hn : 6 ≤ P * Q := six_le_mul_of_coprime hP hQ hcop
  have hK_lt : crtStepNat P Q hcop < P * Q - 1 := crtStepNat_lt_pred hP hQ hcop
  have hbal := gate_balance_at_zero hn hK_lt v hx J hgate
  rcases hbal with ⟨hx0, hJ0⟩ | ⟨_, h0⟩
  · rw [hx0, hJ0]; simp
  · exact h0

theorem ne_centralEdge_of_nextRowCoordLeft {dP₀ dQ₀ : ℕ} (t : Fin (dP₀ + 1)) :
    (nextRowCoordLeft t : ArrayCoord (dP₀ + 1) (dQ₀ + 1)) ≠ .origLeft ∧
    (nextRowCoordLeft t : ArrayCoord (dP₀ + 1) (dQ₀ + 1)) ≠ .origRight ∧
    (∀ t', (nextRowCoordLeft t : ArrayCoord (dP₀ + 1) (dQ₀ + 1)) ≠ .sideEdgeLeft t') ∧
    (∀ t', (nextRowCoordLeft t : ArrayCoord (dP₀ + 1) (dQ₀ + 1)) ≠ .gateLeft t') ∧
    (∀ t', (nextRowCoordLeft t : ArrayCoord (dP₀ + 1) (dQ₀ + 1)) ≠ .rowEdgeRight t') ∧
    (∀ t', (nextRowCoordLeft t : ArrayCoord (dP₀ + 1) (dQ₀ + 1)) ≠ .sideEdgeRight t') ∧
    (∀ t', (nextRowCoordLeft t : ArrayCoord (dP₀ + 1) (dQ₀ + 1)) ≠ .gateRight t') := by
  refine Fin.lastCases ?_ (fun t₀ => ?_) t <;> simp [nextRowCoordLeft]

theorem ne_centralEdge_of_nextRowCoordRight {dP₀ dQ₀ : ℕ} (t : Fin (dQ₀ + 1)) :
    (nextRowCoordRight t : ArrayCoord (dP₀ + 1) (dQ₀ + 1)) ≠ .origLeft ∧
    (nextRowCoordRight t : ArrayCoord (dP₀ + 1) (dQ₀ + 1)) ≠ .origRight ∧
    (∀ t', (nextRowCoordRight t : ArrayCoord (dP₀ + 1) (dQ₀ + 1)) ≠ .rowEdgeLeft t') ∧
    (∀ t', (nextRowCoordRight t : ArrayCoord (dP₀ + 1) (dQ₀ + 1)) ≠ .sideEdgeLeft t') ∧
    (∀ t', (nextRowCoordRight t : ArrayCoord (dP₀ + 1) (dQ₀ + 1)) ≠ .gateLeft t') ∧
    (∀ t', (nextRowCoordRight t : ArrayCoord (dP₀ + 1) (dQ₀ + 1)) ≠ .sideEdgeRight t') ∧
    (∀ t', (nextRowCoordRight t : ArrayCoord (dP₀ + 1) (dQ₀ + 1)) ≠ .gateRight t') := by
  refine Fin.lastCases ?_ (fun t₀ => ?_) t <;> simp [nextRowCoordRight]

private lemma opYRight_closed_eval_eq_zero {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q)
    (t : Fin (dQ₀ + 1)) (c : ArrayCoord (dP₀ + 1) (dQ₀ + 1))
    (hc1 : c ≠ .centralEdge) (hc2 : ∀ t₀, c ≠ .rowEdgeRight (Fin.succ t₀))
    (hc3 : ∀ t₀, c ≠ .sideEdgeRight (Fin.succ t₀)) :
    arrayOrigClosed hcop (.opYRight t) c = 0 := by
  refine Fin.lastCases ?_ (fun t₀ => ?_) t
  · simp [arrayOrigClosed, hc1]
  · simp [arrayOrigClosed, hc2 t₀, hc3 t₀]

private lemma zero_of_natAdd_cast_eq_zero {n a b : ℕ} (hn : 2 ≤ n) (hab : a + b ≤ n - 1)
    (hcast : ((a + b : ℕ) : ZMod n) = 0) : a = 0 ∧ b = 0 := by
  have : NeZero n := ⟨by omega⟩
  have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  rcases Nat.eq_zero_or_pos (a + b) with h0 | hpos
  · omega
  · exfalso; have := Nat.le_of_dvd hpos hdvd; omega

theorem ite_eval {α β : Type*} (p : Prop) [Decidable p] (f g : α → β) (x : α) :
    (if p then f else g) x = if p then f x else g x := by
  split_ifs <;> rfl

theorem ite_add_zero {R : Type*} [AddZeroClass R] (p : Prop) [Decidable p] (a b : R) :
    (if p then a + b else 0) = (if p then a else 0) + (if p then b else 0) := by
  split_ifs <;> simp

theorem sum_ite_eq_one {α R : Type*} [Fintype α] [DecidableEq α] [AddCommMonoidWithOne R]
    (p : α → Prop) [DecidablePred p] (t : α) :
    (∑ t' : α, if p t' then (if t = t' then (1 : R) else 0) else 0) =
      if p t then 1 else 0 := by
  rw [Finset.sum_eq_single t]
  · simp
  · intro t' _ hne; simp [Ne.symm hne]
  · intro ht; exact absurd (Finset.mem_univ t) ht

theorem sum_sum_ite_eq_card {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [AddCommMonoidWithOne R] (p : α → β → Prop) [∀ a, DecidablePred (p a)] (t : α) :
    (∑ t' : α, ∑ u : β, if p t' u then (if t = t' then (1 : R) else 0) else 0) =
      ((Finset.univ.filter (fun u : β => p t u)).card : R) := by
  rw [Finset.sum_eq_single t]
  · simp [Finset.sum_boole]
  · intro t' _ hne
    exact Finset.sum_eq_zero fun u _ => by simp [Ne.symm hne]
  · intro ht; exact absurd (Finset.mem_univ t) ht

private lemma origFull_origLeft {P Q dP₀ dQ₀ : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q) (hdP : dP₀ + 1 = P * Q - P)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (hclosed : (∑ u ∈ S_u, arrayUnspecSeq hcop u) +
      (∑ k ∈ S_s, arrayOrigClosed hcop k) = 0) :
    (∀ j : Fin (P - 2), ArrayUnspecIndex.origLeftCopy j ∉ S_u) ∧
    ArraySpecIndex.endZeroLeft ∉ S_s ∧
    (∀ t : Fin (dP₀ + 1), ArraySpecIndex.endSuccLeft t ∉ S_s) := by
  have hn : 6 ≤ P * Q := six_le_mul_of_coprime hP hQ hcop
  have hc := congr_fun hclosed .origLeft
  simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_apply] at hc
  rw [← Finset.univ_inter S_u, ← Finset.sum_ite_mem, sum_arrayUnspecIndex] at hc
  rw [← Finset.univ_inter S_s, ← Finset.sum_ite_mem, sum_arraySpecIndex] at hc
  have hfin : ∀ t : Fin (dQ₀ + 1),
      (if ArraySpecIndex.opYRight t ∈ S_s then arrayOrigClosed hcop (.opYRight t) .origLeft else 0) = 0 :=
    fun t => by rw [opYRight_closed_eval_eq_zero (dP₀ := dP₀) hcop t .origLeft (by simp) (by simp) (by simp)]; simp
  simp only [hfin] at hc
  simp only [arrayUnspecSeq, arrayOrigClosed, leftOpDiff, rightOpDiff, ite_eval, Pi.add_apply,
    Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.zero_apply, neg_zero, nsmul_zero,
    reduceCtorEq,
    (fun t => (ne_centralEdge_of_nextRowCoordLeft (dP₀ := dP₀) (dQ₀ := dQ₀) t).1.symm),
    (fun t => (ne_centralEdge_of_nextRowCoordRight (dP₀ := dP₀) (dQ₀ := dQ₀) t).1.symm),
    ite_false, ite_true, add_zero, zero_add, ite_self, Finset.sum_const_zero] at hc
  let F_u := Finset.univ.filter (fun j : Fin (P - 2) => ArrayUnspecIndex.origLeftCopy j ∈ S_u)
  let F_s := Finset.univ.filter (fun t : Fin (dP₀ + 1) => ArraySpecIndex.endSuccLeft t ∈ S_s)
  let c₀ : ℕ := if ArraySpecIndex.endZeroLeft ∈ S_s then 1 else 0
  have hcast : ((F_u.card + (c₀ + F_s.card) : ℕ) : ZMod (P * Q)) = 0 := by
    push_cast; simpa [F_u, F_s, c₀, Finset.sum_boole] using hc
  have hcard : F_u.card + (c₀ + F_s.card) ≤ P * Q - 1 := by
    have h1 : F_u.card ≤ P - 2 := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
    have h2 : F_s.card ≤ dP₀ + 1 := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
    have h3 : c₀ ≤ 1 := by dsimp [c₀]; split_ifs <;> omega
    have hP_le : P ≤ P * Q := Nat.le_mul_of_pos_right P (by omega)
    omega
  have hzero := zero_of_natAdd_cast_eq_zero (by omega) hcard hcast
  refine ⟨fun j hj => ?_, fun h0 => ?_, fun t ht => ?_⟩
  · have hmem : j ∈ F_u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    have := Finset.card_pos.mpr ⟨j, hmem⟩; omega
  · have : c₀ = 1 := by dsimp [c₀]; simp [h0]
    omega
  · have hmem : t ∈ F_s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    have := Finset.card_pos.mpr ⟨t, hmem⟩; omega

private lemma origFull_origRight {P Q dP₀ dQ₀ : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q) (hdQ : dQ₀ + 1 = P * Q - Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (hclosed : (∑ u ∈ S_u, arrayUnspecSeq hcop u) +
      (∑ k ∈ S_s, arrayOrigClosed hcop k) = 0) :
    (∀ j : Fin (Q - 2), ArrayUnspecIndex.origRightCopy j ∉ S_u) ∧
    ArraySpecIndex.sharedAdd ∉ S_s ∧
    (∀ t : Fin (dQ₀ + 1), ArraySpecIndex.opXRight t ∉ S_s) := by
  have hn : 6 ≤ P * Q := six_le_mul_of_coprime hP hQ hcop
  have hc := congr_fun hclosed .origRight
  simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_apply] at hc
  rw [← Finset.univ_inter S_u, ← Finset.sum_ite_mem, sum_arrayUnspecIndex] at hc
  rw [← Finset.univ_inter S_s, ← Finset.sum_ite_mem, sum_arraySpecIndex] at hc
  have hfin : ∀ t : Fin (dQ₀ + 1),
      (if ArraySpecIndex.opYRight t ∈ S_s then arrayOrigClosed hcop (.opYRight t) .origRight else 0) = 0 :=
    fun t => by rw [opYRight_closed_eval_eq_zero (dP₀ := dP₀) hcop t .origRight (by simp) (by simp) (by simp)]; simp
  simp only [hfin] at hc
  simp only [arrayUnspecSeq, arrayOrigClosed, leftOpDiff, rightOpDiff, ite_eval, Pi.add_apply,
    Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.zero_apply, neg_zero, nsmul_zero,
    reduceCtorEq,
    (fun t => (ne_centralEdge_of_nextRowCoordLeft (dP₀ := dP₀) (dQ₀ := dQ₀) t).2.1.symm),
    (fun t => (ne_centralEdge_of_nextRowCoordRight (dP₀ := dP₀) (dQ₀ := dQ₀) t).2.1.symm),
    ite_false, ite_true, add_zero, zero_add, ite_self, Finset.sum_const_zero] at hc
  let F_u := Finset.univ.filter (fun j : Fin (Q - 2) => ArrayUnspecIndex.origRightCopy j ∈ S_u)
  let F_s := Finset.univ.filter (fun t : Fin (dQ₀ + 1) => ArraySpecIndex.opXRight t ∈ S_s)
  let c₀ : ℕ := if ArraySpecIndex.sharedAdd ∈ S_s then 1 else 0
  have hcast : ((F_u.card + (c₀ + F_s.card) : ℕ) : ZMod (P * Q)) = 0 := by
    push_cast; simpa [F_u, F_s, c₀, Finset.sum_boole] using hc
  have hcard : F_u.card + (c₀ + F_s.card) ≤ P * Q - 1 := by
    have h1 : F_u.card ≤ Q - 2 := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
    have h2 : F_s.card ≤ dQ₀ + 1 := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
    have h3 : c₀ ≤ 1 := by dsimp [c₀]; split_ifs <;> omega
    have hQ_le : Q ≤ P * Q := Nat.le_mul_of_pos_left Q (by omega)
    omega
  have hzero := zero_of_natAdd_cast_eq_zero (by omega) hcard hcast
  refine ⟨fun j hj => ?_, fun h0 => ?_, fun t ht => ?_⟩
  · have hmem : j ∈ F_u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    have := Finset.card_pos.mpr ⟨j, hmem⟩; omega
  · have : c₀ = 1 := by dsimp [c₀]; simp [h0]
    omega
  · have hmem : t ∈ F_s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    have := Finset.card_pos.mpr ⟨t, hmem⟩; omega

private lemma origFull_gateLeft {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (hclosed : (∑ u ∈ S_u, arrayUnspecSeq hcop u) +
      (∑ k ∈ S_s, arrayOrigClosed hcop k) = 0)
    (hES_out : ∀ t : Fin (dP₀ + 1), ArraySpecIndex.endSuccLeft t ∉ S_s)
    (t : Fin (dP₀ + 1)) :
    (if ArraySpecIndex.opXLeft t ∈ S_s then 1 else 0 : ZMod (P * Q)) +
      ((Finset.univ.filter (fun j : Fin (P * Q - 1) =>
        ArrayUnspecIndex.gateLeftAux t j ∈ S_u)).card : ZMod (P * Q)) = 0 := by
  have hc := congr_fun hclosed (.gateLeft t)
  simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_apply] at hc
  rw [← Finset.univ_inter S_u, ← Finset.sum_ite_mem, sum_arrayUnspecIndex] at hc
  rw [← Finset.univ_inter S_s, ← Finset.sum_ite_mem, sum_arraySpecIndex] at hc
  have hfin : ∀ t' : Fin (dQ₀ + 1),
      (if ArraySpecIndex.opYRight t' ∈ S_s then arrayOrigClosed hcop (.opYRight t') (.gateLeft t) else 0) = 0 :=
    fun t' => by rw [opYRight_closed_eval_eq_zero (dP₀ := dP₀) hcop t' (.gateLeft t) (by simp) (by simp) (by simp)]; simp
  simp only [hfin] at hc
  simp only [arrayUnspecSeq, arrayOrigClosed, leftOpDiff, rightOpDiff, ite_eval, Pi.add_apply,
    Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.zero_apply, neg_zero, nsmul_zero,
    reduceCtorEq, ArrayCoord.gateLeft.injEq,
    (fun t' => (ne_centralEdge_of_nextRowCoordLeft (dP₀ := dP₀) (dQ₀ := dQ₀) t').2.2.2.1 t |>.symm),
    (fun t' => (ne_centralEdge_of_nextRowCoordRight (dP₀ := dP₀) (dQ₀ := dQ₀) t').2.2.2.2.1 t |>.symm),
    hES_out, ite_false, add_zero, zero_add, ite_self, Finset.sum_const_zero] at hc
  rw [sum_sum_ite_eq_card, sum_ite_eq_one, add_comm] at hc
  exact hc

private lemma origFull_gateRight {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (hclosed : (∑ u ∈ S_u, arrayUnspecSeq hcop u) +
      (∑ k ∈ S_s, arrayOrigClosed hcop k) = 0)
    (hXR_out : ∀ t : Fin (dQ₀ + 1), ArraySpecIndex.opXRight t ∉ S_s)
    (t : Fin (dQ₀ + 1)) :
    (if ArraySpecIndex.endSuccRight t ∈ S_s then 1 else 0 : ZMod (P * Q)) +
      ((Finset.univ.filter (fun j : Fin (P * Q - 1) =>
        ArrayUnspecIndex.gateRightAux t j ∈ S_u)).card : ZMod (P * Q)) = 0 := by
  have hc := congr_fun hclosed (.gateRight t)
  simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_apply] at hc
  rw [← Finset.univ_inter S_u, ← Finset.sum_ite_mem, sum_arrayUnspecIndex] at hc
  rw [← Finset.univ_inter S_s, ← Finset.sum_ite_mem, sum_arraySpecIndex] at hc
  have hfin : ∀ t' : Fin (dQ₀ + 1),
      (if ArraySpecIndex.opYRight t' ∈ S_s then arrayOrigClosed hcop (.opYRight t') (.gateRight t) else 0) = 0 :=
    fun t' => by rw [opYRight_closed_eval_eq_zero (dP₀ := dP₀) hcop t' (.gateRight t) (by simp) (by simp) (by simp)]; simp
  simp only [hfin] at hc
  simp only [arrayUnspecSeq, arrayOrigClosed, leftOpDiff, rightOpDiff, ite_eval, Pi.add_apply,
    Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.zero_apply, neg_zero, nsmul_zero,
    reduceCtorEq, ArrayCoord.gateRight.injEq,
    (fun t' => (ne_centralEdge_of_nextRowCoordLeft (dP₀ := dP₀) (dQ₀ := dQ₀) t').2.2.2.2.2.2 t |>.symm),
    (fun t' => (ne_centralEdge_of_nextRowCoordRight (dP₀ := dP₀) (dQ₀ := dQ₀) t').2.2.2.2.2.2 t |>.symm),
    hXR_out, ite_false, add_zero, zero_add, ite_self, Finset.sum_const_zero] at hc
  rw [sum_sum_ite_eq_card, sum_ite_eq_one, add_comm] at hc
  exact hc

private lemma origFull_netL_coord {P Q dP₀ dQ₀ : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (h_gateLeft : ∀ t : Fin (dP₀ + 1),
      (if ArraySpecIndex.opXLeft t ∈ S_s then 1 else 0 : ZMod (P * Q)) +
        ((Finset.univ.filter (fun j : Fin (P * Q - 1) =>
          ArrayUnspecIndex.gateLeftAux t j ∈ S_u)).card : ZMod (P * Q)) = 0)
    (c : ArrayCoord (dP₀ + 1) (dQ₀ + 1)) :
    (∑ t' : Fin (dP₀ + 1), ∑ u : Fin (P * Q - 1),
      if ArrayUnspecIndex.gateLeftAux t' u ∈ S_u then
        (if u.val < crtStepNat P Q hcop then -leftOpDiff hcop t' c else 0)
      else 0) +
    (∑ t' : Fin (dP₀ + 1),
      if ArraySpecIndex.opXLeft t' ∈ S_s then
        (crtStepNat P Q hcop • leftOpDiff hcop t') c
      else 0) = 0 := by
  rw [add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun t' _ => ?_
  have hbal := gate_pair_net_zero hP hQ hcop (leftOpDiff (dQ₀ := dQ₀) hcop t')
    (x := if ArraySpecIndex.opXLeft t' ∈ S_s then 1 else 0) (by split_ifs <;> omega)
    (Finset.univ.filter (fun j : Fin (P * Q - 1) => ArrayUnspecIndex.gateLeftAux t' j ∈ S_u))
    (by simpa using h_gateLeft t')
  have h0 := congr_fun hbal c
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply] at h0
  have h1 : (if ArraySpecIndex.opXLeft t' ∈ S_s then
        (crtStepNat P Q hcop • leftOpDiff hcop t') c else 0) =
      ((if ArraySpecIndex.opXLeft t' ∈ S_s then 1 else 0 : ℕ) : ZMod (P * Q)) *
        ((crtStepNat P Q hcop : ZMod (P * Q)) * leftOpDiff hcop t' c) := by
    split_ifs <;> simp [nsmul_eq_mul]
  have h2 : (∑ u : Fin (P * Q - 1),
      if ArrayUnspecIndex.gateLeftAux t' u ∈ S_u then
        (if u.val < crtStepNat P Q hcop then -leftOpDiff hcop t' c else 0)
      else 0) =
      -(((((Finset.univ.filter (fun j : Fin (P * Q - 1) =>
          ArrayUnspecIndex.gateLeftAux t' j ∈ S_u)).filter
          (fun u => u.val < crtStepNat P Q hcop)).card : ℕ) : ZMod (P * Q)) *
        leftOpDiff hcop t' c) := by
    rw [Finset.filter_filter, Finset.card_filter, Nat.cast_sum, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h1 : ArrayUnspecIndex.gateLeftAux t' u ∈ S_u <;>
      by_cases h2 : u.val < crtStepNat P Q hcop <;> simp [h1, h2]
  rw [h1, h2]
  simpa [nsmul_eq_mul, sub_eq_add_neg] using h0

private lemma origFull_netR_coord {P Q dP₀ dQ₀ : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (h_gateRight : ∀ t : Fin (dQ₀ + 1),
      (if ArraySpecIndex.endSuccRight t ∈ S_s then 1 else 0 : ZMod (P * Q)) +
        ((Finset.univ.filter (fun j : Fin (P * Q - 1) =>
          ArrayUnspecIndex.gateRightAux t j ∈ S_u)).card : ZMod (P * Q)) = 0)
    (c : ArrayCoord (dP₀ + 1) (dQ₀ + 1)) :
    (∑ t' : Fin (dQ₀ + 1), ∑ u : Fin (P * Q - 1),
      if ArrayUnspecIndex.gateRightAux t' u ∈ S_u then
        (if u.val < crtStepNat P Q hcop then -rightOpDiff hcop t' c else 0)
      else 0) +
    (∑ t' : Fin (dQ₀ + 1),
      if ArraySpecIndex.endSuccRight t' ∈ S_s then
        (crtStepNat P Q hcop • rightOpDiff hcop t') c
      else 0) = 0 := by
  rw [add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun t' _ => ?_
  have hbal := gate_pair_net_zero hP hQ hcop (rightOpDiff (dP₀ := dP₀) hcop t')
    (x := if ArraySpecIndex.endSuccRight t' ∈ S_s then 1 else 0) (by split_ifs <;> omega)
    (Finset.univ.filter (fun j : Fin (P * Q - 1) => ArrayUnspecIndex.gateRightAux t' j ∈ S_u))
    (by simpa using h_gateRight t')
  have h0 := congr_fun hbal c
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply] at h0
  have h1 : (if ArraySpecIndex.endSuccRight t' ∈ S_s then
        (crtStepNat P Q hcop • rightOpDiff hcop t') c else 0) =
      ((if ArraySpecIndex.endSuccRight t' ∈ S_s then 1 else 0 : ℕ) : ZMod (P * Q)) *
        ((crtStepNat P Q hcop : ZMod (P * Q)) * rightOpDiff hcop t' c) := by
    split_ifs <;> simp [nsmul_eq_mul]
  have h2 : (∑ u : Fin (P * Q - 1),
      if ArrayUnspecIndex.gateRightAux t' u ∈ S_u then
        (if u.val < crtStepNat P Q hcop then -rightOpDiff hcop t' c else 0)
      else 0) =
      -(((((Finset.univ.filter (fun j : Fin (P * Q - 1) =>
          ArrayUnspecIndex.gateRightAux t' j ∈ S_u)).filter
          (fun u => u.val < crtStepNat P Q hcop)).card : ℕ) : ZMod (P * Q)) *
        rightOpDiff hcop t' c) := by
    rw [Finset.filter_filter, Finset.card_filter, Nat.cast_sum, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h1 : ArrayUnspecIndex.gateRightAux t' u ∈ S_u <;>
      by_cases h2 : u.val < crtStepNat P Q hcop <;> simp [h1, h2]
  rw [h1, h2]
  simpa [nsmul_eq_mul, sub_eq_add_neg] using h0

private lemma origFull_rowEdgeLeft {P Q dP₀ dQ₀ : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (hclosed : (∑ u ∈ S_u, arrayUnspecSeq hcop u) +
      (∑ k ∈ S_s, arrayOrigClosed hcop k) = 0)
    (hES_out : ∀ t : Fin (dP₀ + 1), ArraySpecIndex.endSuccLeft t ∉ S_s)
    (hXR_out : ∀ t : Fin (dQ₀ + 1), ArraySpecIndex.opXRight t ∉ S_s)
    (h_gateLeft : ∀ t : Fin (dP₀ + 1),
      (if ArraySpecIndex.opXLeft t ∈ S_s then 1 else 0 : ZMod (P * Q)) +
        ((Finset.univ.filter (fun j : Fin (P * Q - 1) =>
          ArrayUnspecIndex.gateLeftAux t j ∈ S_u)).card : ZMod (P * Q)) = 0)
    (h_gateRight : ∀ t : Fin (dQ₀ + 1),
      (if ArraySpecIndex.endSuccRight t ∈ S_s then 1 else 0 : ZMod (P * Q)) +
        ((Finset.univ.filter (fun j : Fin (P * Q - 1) =>
          ArrayUnspecIndex.gateRightAux t j ∈ S_u)).card : ZMod (P * Q)) = 0)
    (t : Fin (dP₀ + 1)) :
    (∀ j : Fin (P * Q - 2), ArrayUnspecIndex.rowEdgeLeftPure t j ∉ S_u) ∧
    ArraySpecIndex.opYLeft t ∉ S_s := by
  have hn : 6 ≤ P * Q := six_le_mul_of_coprime hP hQ hcop
  have hc := congr_fun hclosed (.rowEdgeLeft t)
  simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_apply] at hc
  rw [← Finset.univ_inter S_u, ← Finset.sum_ite_mem, sum_arrayUnspecIndex] at hc
  rw [← Finset.univ_inter S_s, ← Finset.sum_ite_mem, sum_arraySpecIndex] at hc
  have hfin : ∀ t' : Fin (dQ₀ + 1),
      (if ArraySpecIndex.opYRight t' ∈ S_s then
        arrayOrigClosed hcop (.opYRight t') (.rowEdgeLeft t) else 0) = 0 :=
    fun t' => by rw [opYRight_closed_eval_eq_zero (dP₀ := dP₀) hcop t' (.rowEdgeLeft t) (by simp) (by simp) (by simp)]; simp
  simp only [hfin] at hc
  simp only [arrayUnspecSeq, arrayOrigClosed, ite_eval, Pi.add_apply, Pi.neg_apply,
    Pi.single_apply, Pi.zero_apply, reduceCtorEq, ArrayCoord.rowEdgeLeft.injEq,
    hES_out, hXR_out, ite_false, add_zero, zero_add, ite_self, Finset.sum_const_zero] at hc
  have hL0 := origFull_netL_coord hP hQ hcop S_u S_s h_gateLeft (.rowEdgeLeft t)
  have hR0 := origFull_netR_coord hP hQ hcop S_u S_s h_gateRight (.rowEdgeLeft t)
  have hc2 :
      (∑ t' : Fin (dP₀ + 1), ∑ u : Fin (P * Q - 2),
        if ArrayUnspecIndex.rowEdgeLeftPure t' u ∈ S_u then
          (if t = t' then (1 : ZMod (P * Q)) else 0)
        else 0) +
      (∑ t' : Fin (dP₀ + 1),
        if ArraySpecIndex.opYLeft t' ∈ S_s then
          (if t = t' then (1 : ZMod (P * Q)) else 0)
        else 0) = 0 := by
    linear_combination hc - hL0 - hR0
  rw [sum_sum_ite_eq_card, sum_ite_eq_one] at hc2
  let F_u := Finset.univ.filter (fun j : Fin (P * Q - 2) =>
    ArrayUnspecIndex.rowEdgeLeftPure t j ∈ S_u)
  let c₀ : ℕ := if ArraySpecIndex.opYLeft t ∈ S_s then 1 else 0
  have hcast : ((F_u.card + c₀ : ℕ) : ZMod (P * Q)) = 0 := by
    push_cast; simpa [F_u, c₀] using hc2
  have hcard : F_u.card + c₀ ≤ P * Q - 1 := by
    have hF : F_u.card ≤ P * Q - 2 := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
    have hc0 : c₀ ≤ 1 := by dsimp [c₀]; split_ifs <;> omega
    omega
  have hzero := zero_of_natAdd_cast_eq_zero (by omega) hcard hcast
  refine ⟨fun j hj => ?_, fun hy => ?_⟩
  · have hmem : j ∈ F_u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    have := Finset.card_pos.mpr ⟨j, hmem⟩; omega
  · have : c₀ = 1 := by dsimp [c₀]; simp [hy]
    omega

private lemma origFull_sideEdgeLeft {P Q dP₀ dQ₀ : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (hclosed : (∑ u ∈ S_u, arrayUnspecSeq hcop u) +
      (∑ k ∈ S_s, arrayOrigClosed hcop k) = 0)
    (hES_out : ∀ t : Fin (dP₀ + 1), ArraySpecIndex.endSuccLeft t ∉ S_s)
    (hYL_out : ∀ t : Fin (dP₀ + 1), ArraySpecIndex.opYLeft t ∉ S_s)
    (hXR_out : ∀ t : Fin (dQ₀ + 1), ArraySpecIndex.opXRight t ∉ S_s)
    (h_gateLeft : ∀ t : Fin (dP₀ + 1),
      (if ArraySpecIndex.opXLeft t ∈ S_s then 1 else 0 : ZMod (P * Q)) +
        ((Finset.univ.filter (fun j : Fin (P * Q - 1) =>
          ArrayUnspecIndex.gateLeftAux t j ∈ S_u)).card : ZMod (P * Q)) = 0)
    (h_gateRight : ∀ t : Fin (dQ₀ + 1),
      (if ArraySpecIndex.endSuccRight t ∈ S_s then 1 else 0 : ZMod (P * Q)) +
        ((Finset.univ.filter (fun j : Fin (P * Q - 1) =>
          ArrayUnspecIndex.gateRightAux t j ∈ S_u)).card : ZMod (P * Q)) = 0)
    (t : Fin (dP₀ + 1)) :
    (∀ j : Fin (P * Q - 2), ArrayUnspecIndex.sideEdgeLeftPure t j ∉ S_u) ∧
    ArraySpecIndex.opXLeft t ∉ S_s := by
  have hn : 6 ≤ P * Q := six_le_mul_of_coprime hP hQ hcop
  have hc := congr_fun hclosed (.sideEdgeLeft t)
  simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_apply] at hc
  rw [← Finset.univ_inter S_u, ← Finset.sum_ite_mem, sum_arrayUnspecIndex] at hc
  rw [← Finset.univ_inter S_s, ← Finset.sum_ite_mem, sum_arraySpecIndex] at hc
  have hfin : ∀ t' : Fin (dQ₀ + 1),
      (if ArraySpecIndex.opYRight t' ∈ S_s then
        arrayOrigClosed hcop (.opYRight t') (.sideEdgeLeft t) else 0) = 0 :=
    fun t' => by rw [opYRight_closed_eval_eq_zero (dP₀ := dP₀) hcop t' (.sideEdgeLeft t) (by simp) (by simp) (by simp)]; simp
  simp only [hfin] at hc
  simp only [arrayUnspecSeq, arrayOrigClosed, ite_eval, Pi.add_apply, Pi.neg_apply,
    Pi.single_apply, Pi.zero_apply, reduceCtorEq, ArrayCoord.sideEdgeLeft.injEq,
    hES_out, hYL_out, hXR_out, ite_false, add_zero, zero_add, ite_self, Finset.sum_const_zero] at hc
  simp only [ite_add_zero, Finset.sum_add_distrib] at hc
  have hL0 := origFull_netL_coord hP hQ hcop S_u S_s h_gateLeft (.sideEdgeLeft t)
  have hR0 := origFull_netR_coord hP hQ hcop S_u S_s h_gateRight (.sideEdgeLeft t)
  have hc2 :
      (∑ t' : Fin (dP₀ + 1), ∑ u : Fin (P * Q - 2),
        if ArrayUnspecIndex.sideEdgeLeftPure t' u ∈ S_u then
          (if t = t' then (1 : ZMod (P * Q)) else 0)
        else 0) +
      (∑ t' : Fin (dP₀ + 1),
        if ArraySpecIndex.opXLeft t' ∈ S_s then
          (if t = t' then (1 : ZMod (P * Q)) else 0)
        else 0) = 0 := by
    linear_combination hc - hL0 - hR0
  rw [sum_sum_ite_eq_card, sum_ite_eq_one] at hc2
  let F_u := Finset.univ.filter (fun j : Fin (P * Q - 2) =>
    ArrayUnspecIndex.sideEdgeLeftPure t j ∈ S_u)
  let c₀ : ℕ := if ArraySpecIndex.opXLeft t ∈ S_s then 1 else 0
  have hcast : ((F_u.card + c₀ : ℕ) : ZMod (P * Q)) = 0 := by
    push_cast; simpa [F_u, c₀] using hc2
  have hcard : F_u.card + c₀ ≤ P * Q - 1 := by
    have hF : F_u.card ≤ P * Q - 2 := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
    have hc0 : c₀ ≤ 1 := by dsimp [c₀]; split_ifs <;> omega
    omega
  have hzero := zero_of_natAdd_cast_eq_zero (by omega) hcard hcast
  refine ⟨fun j hj => ?_, fun hx => ?_⟩
  · have hmem : j ∈ F_u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    have := Finset.card_pos.mpr ⟨j, hmem⟩; omega
  · have : c₀ = 1 := by dsimp [c₀]; simp [hx]
    omega

private lemma origFull_centralEdge {P Q dP₀ dQ₀ : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (hclosed : (∑ u ∈ S_u, arrayUnspecSeq hcop u) +
      (∑ k ∈ S_s, arrayOrigClosed hcop k) = 0)
    (hES_out : ∀ t : Fin (dP₀ + 1), ArraySpecIndex.endSuccLeft t ∉ S_s)
    (hXR_out : ∀ t : Fin (dQ₀ + 1), ArraySpecIndex.opXRight t ∉ S_s)
    (h_gateLeft : ∀ t : Fin (dP₀ + 1),
      (if ArraySpecIndex.opXLeft t ∈ S_s then 1 else 0 : ZMod (P * Q)) +
        ((Finset.univ.filter (fun j : Fin (P * Q - 1) =>
          ArrayUnspecIndex.gateLeftAux t j ∈ S_u)).card : ZMod (P * Q)) = 0)
    (h_gateRight : ∀ t : Fin (dQ₀ + 1),
      (if ArraySpecIndex.endSuccRight t ∈ S_s then 1 else 0 : ZMod (P * Q)) +
        ((Finset.univ.filter (fun j : Fin (P * Q - 1) =>
          ArrayUnspecIndex.gateRightAux t j ∈ S_u)).card : ZMod (P * Q)) = 0) :
    (∀ j : Fin (P * Q - 2), ArrayUnspecIndex.centralEdgePure j ∉ S_u) ∧
    ArraySpecIndex.opYRight (Fin.last dQ₀) ∉ S_s := by
  have hn : 6 ≤ P * Q := six_le_mul_of_coprime hP hQ hcop
  have hc := congr_fun hclosed .centralEdge
  simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_apply] at hc
  rw [← Finset.univ_inter S_u, ← Finset.sum_ite_mem, sum_arrayUnspecIndex] at hc
  rw [← Finset.univ_inter S_s, ← Finset.sum_ite_mem, sum_arraySpecIndex] at hc
  simp only [arrayUnspecSeq, arrayOrigClosed, ite_eval, Pi.add_apply, Pi.neg_apply,
    Pi.single_apply, Pi.zero_apply, reduceCtorEq, eq_self, ite_true,
    hES_out, hXR_out, ite_false, add_zero, zero_add, ite_self, Finset.sum_const_zero] at hc
  have hYR : (∑ t : Fin (dQ₀ + 1),
      if ArraySpecIndex.opYRight t ∈ S_s then
        Fin.lastCases (Pi.single (ArrayCoord.centralEdge : ArrayCoord (dP₀ + 1) (dQ₀ + 1)) (1 : ZMod (P * Q)))
          (fun t₀ => Pi.single (.rowEdgeRight t₀.succ) (1 : ZMod (P * Q)) +
            Pi.single (.sideEdgeRight t₀.succ) (-(1 - (crtIdempotentNat P Q hcop : ZMod (P * Q))))) t .centralEdge
      else 0) =
      if ArraySpecIndex.opYRight (Fin.last dQ₀) ∈ S_s then (1 : ZMod (P * Q)) else 0 := by
    rw [Finset.sum_eq_single (Fin.last dQ₀)]
    · simp
    · intro t _ hne
      revert hne
      refine Fin.lastCases (fun h => absurd rfl h) (fun t₀ _ => ?_) t
      simp
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hYR] at hc
  have hL0 := origFull_netL_coord hP hQ hcop S_u S_s h_gateLeft .centralEdge
  have hR0 := origFull_netR_coord hP hQ hcop S_u S_s h_gateRight .centralEdge
  have hC : (∑ u : Fin (P * Q - 2),
      if ArrayUnspecIndex.centralEdgePure u ∈ S_u then (1 : ZMod (P * Q)) else 0) =
      ((Finset.univ.filter (fun j : Fin (P * Q - 2) =>
        ArrayUnspecIndex.centralEdgePure j ∈ S_u)).card : ZMod (P * Q)) := by
    simp [Finset.sum_boole]
  rw [hC] at hc
  have hc2 :
      ((Finset.univ.filter (fun j : Fin (P * Q - 2) =>
        ArrayUnspecIndex.centralEdgePure j ∈ S_u)).card : ZMod (P * Q)) +
      (if ArraySpecIndex.opYRight (Fin.last dQ₀) ∈ S_s then (1 : ZMod (P * Q)) else 0) = 0 := by
    linear_combination hc - hL0 - hR0
  let F_u := Finset.univ.filter (fun j : Fin (P * Q - 2) =>
    ArrayUnspecIndex.centralEdgePure j ∈ S_u)
  let c₀ : ℕ := if ArraySpecIndex.opYRight (Fin.last dQ₀) ∈ S_s then 1 else 0
  have hcast : ((F_u.card + c₀ : ℕ) : ZMod (P * Q)) = 0 := by
    push_cast; simpa [F_u, c₀] using hc2
  have hcard : F_u.card + c₀ ≤ P * Q - 1 := by
    have hF : F_u.card ≤ P * Q - 2 := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
    have hc0 : c₀ ≤ 1 := by dsimp [c₀]; split_ifs <;> omega
    omega
  have hzero := zero_of_natAdd_cast_eq_zero (by omega) hcard hcast
  refine ⟨fun j hj => ?_, fun hy => ?_⟩
  · have hmem : j ∈ F_u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    have := Finset.card_pos.mpr ⟨j, hmem⟩; omega
  · have : c₀ = 1 := by dsimp [c₀]; simp [hy]
    omega

private lemma origFull_rowEdgeRight {P Q dP₀ dQ₀ : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (hclosed : (∑ u ∈ S_u, arrayUnspecSeq hcop u) +
      (∑ k ∈ S_s, arrayOrigClosed hcop k) = 0)
    (hES_out : ∀ t : Fin (dP₀ + 1), ArraySpecIndex.endSuccLeft t ∉ S_s)
    (hXR_out : ∀ t : Fin (dQ₀ + 1), ArraySpecIndex.opXRight t ∉ S_s)
    (h_gateLeft : ∀ t : Fin (dP₀ + 1),
      (if ArraySpecIndex.opXLeft t ∈ S_s then 1 else 0 : ZMod (P * Q)) +
        ((Finset.univ.filter (fun j : Fin (P * Q - 1) =>
          ArrayUnspecIndex.gateLeftAux t j ∈ S_u)).card : ZMod (P * Q)) = 0)
    (h_gateRight : ∀ t : Fin (dQ₀ + 1),
      (if ArraySpecIndex.endSuccRight t ∈ S_s then 1 else 0 : ZMod (P * Q)) +
        ((Finset.univ.filter (fun j : Fin (P * Q - 1) =>
          ArrayUnspecIndex.gateRightAux t j ∈ S_u)).card : ZMod (P * Q)) = 0)
    (t : Fin (dQ₀ + 1)) :
    (∀ j : Fin (P * Q - 2), ArrayUnspecIndex.rowEdgeRightPure t j ∉ S_u) ∧
    (t = 0 → ArraySpecIndex.endZeroRight ∉ S_s) ∧
    (∀ t₀ : Fin dQ₀, t = Fin.succ t₀ → ArraySpecIndex.opYRight t₀.castSucc ∉ S_s) := by
  have hn : 6 ≤ P * Q := six_le_mul_of_coprime hP hQ hcop
  have hc := congr_fun hclosed (.rowEdgeRight t)
  simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_apply] at hc
  rw [← Finset.univ_inter S_u, ← Finset.sum_ite_mem, sum_arrayUnspecIndex] at hc
  rw [← Finset.univ_inter S_s, ← Finset.sum_ite_mem, sum_arraySpecIndex] at hc
  simp only [arrayUnspecSeq, arrayOrigClosed, ite_eval, Pi.add_apply, Pi.neg_apply,
    Pi.single_apply, Pi.zero_apply, reduceCtorEq, ArrayCoord.rowEdgeRight.injEq,
    hES_out, hXR_out, ite_false, add_zero, zero_add, ite_self, Finset.sum_const_zero] at hc
  rw [sum_sum_ite_eq_card] at hc
  have hYR : (∑ t' : Fin (dQ₀ + 1),
      if ArraySpecIndex.opYRight t' ∈ S_s then
        Fin.lastCases (motive := fun _ => ArrayCoord (dP₀ + 1) (dQ₀ + 1) → ZMod (P * Q))
          (Pi.single ArrayCoord.centralEdge (1 : ZMod (P * Q)))
          (fun t₀ => Pi.single (.rowEdgeRight t₀.succ) (1 : ZMod (P * Q)) +
            Pi.single (.sideEdgeRight t₀.succ) (-(1 - (crtIdempotentNat P Q hcop : ZMod (P * Q))))) t' (.rowEdgeRight t)
      else (0 : ZMod (P * Q))) =
      Fin.cases (0 : ZMod (P * Q)) (fun t₀ => if ArraySpecIndex.opYRight t₀.castSucc ∈ S_s then (1 : ZMod (P * Q)) else 0) t := by
    refine Fin.cases ?_ (fun t₀ => ?_) t
    · refine Finset.sum_eq_zero fun t' _ => ?_
      refine Fin.lastCases ?_ (fun s₀ => ?_) t' <;> simp
    · rw [Finset.sum_eq_single t₀.castSucc]
      · simp
      · intro t' _ hne
        revert hne
        refine Fin.lastCases (fun _ => by simp) (fun s₀ hne => ?_) t'
        have : t₀ ≠ s₀ := fun h => hne (by subst h; rfl)
        simp [ArrayCoord.rowEdgeRight.injEq, Fin.succ_inj, this]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hYR] at hc
  have hL0 := origFull_netL_coord hP hQ hcop S_u S_s h_gateLeft (.rowEdgeRight t)
  have hR0 := origFull_netR_coord hP hQ hcop S_u S_s h_gateRight (.rowEdgeRight t)
  have hc2 :
      ((Finset.univ.filter (fun j : Fin (P * Q - 2) =>
        ArrayUnspecIndex.rowEdgeRightPure t j ∈ S_u)).card : ZMod (P * Q)) +
      ((if ArraySpecIndex.endZeroRight ∈ S_s then
        (if t = 0 then (1 : ZMod (P * Q)) else 0) else 0) +
      Fin.cases (0 : ZMod (P * Q)) (fun t₀ => if ArraySpecIndex.opYRight t₀.castSucc ∈ S_s then (1 : ZMod (P * Q)) else 0) t) = 0 := by
    linear_combination hc - hL0 - hR0
  revert hc2
  refine Fin.cases (fun hc2 => ?_) (fun t₀ hc2 => ?_) t
  · simp only [eq_self, ite_true, Fin.cases_zero, add_zero] at hc2
    let F_u := Finset.univ.filter (fun j : Fin (P * Q - 2) =>
      ArrayUnspecIndex.rowEdgeRightPure 0 j ∈ S_u)
    let c₀ : ℕ := if ArraySpecIndex.endZeroRight ∈ S_s then 1 else 0
    have hcast : ((F_u.card + c₀ : ℕ) : ZMod (P * Q)) = 0 := by
      push_cast; simpa [F_u, c₀] using hc2
    have hcard : F_u.card + c₀ ≤ P * Q - 1 := by
      have hF : F_u.card ≤ P * Q - 2 := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
      have hc0 : c₀ ≤ 1 := by dsimp [c₀]; split_ifs <;> omega
      omega
    have hzero := zero_of_natAdd_cast_eq_zero (by omega) hcard hcast
    refine ⟨fun j hj => ?_, fun _ he0 => ?_, fun s hs => (Fin.succ_ne_zero s hs.symm).elim⟩
    · have hmem : j ∈ F_u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      have := Finset.card_pos.mpr ⟨j, hmem⟩; omega
    · have : c₀ = 1 := by dsimp [c₀]; simp [he0]
      omega
  · simp only [Fin.succ_ne_zero, ite_false, ite_self, Fin.cases_succ, zero_add] at hc2
    let F_u := Finset.univ.filter (fun j : Fin (P * Q - 2) =>
      ArrayUnspecIndex.rowEdgeRightPure t₀.succ j ∈ S_u)
    let c₀ : ℕ := if ArraySpecIndex.opYRight t₀.castSucc ∈ S_s then 1 else 0
    have hcast : ((F_u.card + c₀ : ℕ) : ZMod (P * Q)) = 0 := by
      push_cast; simpa [F_u, c₀] using hc2
    have hcard : F_u.card + c₀ ≤ P * Q - 1 := by
      have hF : F_u.card ≤ P * Q - 2 := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
      have hc0 : c₀ ≤ 1 := by dsimp [c₀]; split_ifs <;> omega
      omega
    have hzero := zero_of_natAdd_cast_eq_zero (by omega) hcard hcast
    refine ⟨fun j hj => ?_, fun h0 => (Fin.succ_ne_zero t₀ h0).elim, fun s hs hy => ?_⟩
    · have hmem : j ∈ F_u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      have := Finset.card_pos.mpr ⟨j, hmem⟩; omega
    · have hs' : s = t₀ := Fin.succ_inj.mp hs.symm
      subst hs'
      have : c₀ = 1 := by dsimp [c₀]; simp [hy]
      omega

private lemma origFull_sideEdgeRight {P Q dP₀ dQ₀ : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (hclosed : (∑ u ∈ S_u, arrayUnspecSeq hcop u) +
      (∑ k ∈ S_s, arrayOrigClosed hcop k) = 0)
    (hES_out : ∀ t : Fin (dP₀ + 1), ArraySpecIndex.endSuccLeft t ∉ S_s)
    (hXR_out : ∀ t : Fin (dQ₀ + 1), ArraySpecIndex.opXRight t ∉ S_s)
    (hEZR_out : ArraySpecIndex.endZeroRight ∉ S_s)
    (hYR_out : ∀ t : Fin (dQ₀ + 1), ArraySpecIndex.opYRight t ∉ S_s)
    (h_gateLeft : ∀ t : Fin (dP₀ + 1),
      (if ArraySpecIndex.opXLeft t ∈ S_s then 1 else 0 : ZMod (P * Q)) +
        ((Finset.univ.filter (fun j : Fin (P * Q - 1) =>
          ArrayUnspecIndex.gateLeftAux t j ∈ S_u)).card : ZMod (P * Q)) = 0)
    (h_gateRight : ∀ t : Fin (dQ₀ + 1),
      (if ArraySpecIndex.endSuccRight t ∈ S_s then 1 else 0 : ZMod (P * Q)) +
        ((Finset.univ.filter (fun j : Fin (P * Q - 1) =>
          ArrayUnspecIndex.gateRightAux t j ∈ S_u)).card : ZMod (P * Q)) = 0)
    (t : Fin (dQ₀ + 1)) :
    (∀ j : Fin (P * Q - 2), ArrayUnspecIndex.sideEdgeRightPure t j ∉ S_u) ∧
    ArraySpecIndex.endSuccRight t ∉ S_s := by
  have hn : 6 ≤ P * Q := six_le_mul_of_coprime hP hQ hcop
  have hc := congr_fun hclosed (.sideEdgeRight t)
  simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_apply] at hc
  rw [← Finset.univ_inter S_u, ← Finset.sum_ite_mem, sum_arrayUnspecIndex] at hc
  rw [← Finset.univ_inter S_s, ← Finset.sum_ite_mem, sum_arraySpecIndex] at hc
  simp only [arrayUnspecSeq, arrayOrigClosed, ite_eval, Pi.add_apply, Pi.neg_apply,
    Pi.single_apply, Pi.zero_apply, reduceCtorEq, ArrayCoord.sideEdgeRight.injEq,
    hES_out, hXR_out, hEZR_out, hYR_out, ite_false, add_zero, zero_add, ite_self, Finset.sum_const_zero] at hc
  simp only [ite_add_zero, Finset.sum_add_distrib] at hc
  have hL0 := origFull_netL_coord hP hQ hcop S_u S_s h_gateLeft (.sideEdgeRight t)
  have hR0 := origFull_netR_coord hP hQ hcop S_u S_s h_gateRight (.sideEdgeRight t)
  have hc2 :
      (∑ t' : Fin (dQ₀ + 1), ∑ u : Fin (P * Q - 2),
        if ArrayUnspecIndex.sideEdgeRightPure t' u ∈ S_u then
          (if t = t' then (1 : ZMod (P * Q)) else 0)
        else 0) +
      (∑ t' : Fin (dQ₀ + 1),
        if ArraySpecIndex.endSuccRight t' ∈ S_s then
          (if t = t' then (1 : ZMod (P * Q)) else 0)
        else 0) = 0 := by
    linear_combination hc - hL0 - hR0
  rw [sum_sum_ite_eq_card, sum_ite_eq_one] at hc2
  let F_u := Finset.univ.filter (fun j : Fin (P * Q - 2) =>
    ArrayUnspecIndex.sideEdgeRightPure t j ∈ S_u)
  let c₀ : ℕ := if ArraySpecIndex.endSuccRight t ∈ S_s then 1 else 0
  have hcast : ((F_u.card + c₀ : ℕ) : ZMod (P * Q)) = 0 := by
    push_cast; simpa [F_u, c₀] using hc2
  have hcard : F_u.card + c₀ ≤ P * Q - 1 := by
    have hF : F_u.card ≤ P * Q - 2 := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
    have hc0 : c₀ ≤ 1 := by dsimp [c₀]; split_ifs <;> omega
    omega
  have hzero := zero_of_natAdd_cast_eq_zero (by omega) hcard hcast
  refine ⟨fun j hj => ?_, fun hx => ?_⟩
  · have hmem : j ∈ F_u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    have := Finset.card_pos.mpr ⟨j, hmem⟩; omega
  · have : c₀ = 1 := by dsimp [c₀]; simp [hx]
    omega

/-- Zero-sumfreeness of the original combined sequence `W = W_unspec ++ X` in `C_n^s`
(`Proposition 3.3`). -/
theorem arrayOrigFull_zeroSumFree {P Q dP₀ dQ₀ : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q) (hdP : dP₀ + 1 = P * Q - P) (hdQ : dQ₀ + 1 = P * Q - Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (hsum : (∑ u ∈ S_u, arrayUnspecSeq hcop u) + (∑ k ∈ S_s, arrayOrigSpec hcop k) = 0) :
    S_u = ∅ ∧ S_s = ∅ := by
  have hn : 6 ≤ P * Q := six_le_mul_of_coprime hP hQ hcop
  have hclosed : (∑ u ∈ S_u, arrayUnspecSeq hcop u) +
      (∑ k ∈ S_s, arrayOrigClosed hcop k) = 0 := by
    rwa [Finset.sum_congr rfl (fun k _ => arrayOrigSpec_eq_closed hP hQ hcop k)] at hsum
  have h_origLeft := origFull_origLeft hP hQ hcop hdP S_u S_s hclosed
  have h_origRight := origFull_origRight hP hQ hcop hdQ S_u S_s hclosed
  have h_gateLeft := origFull_gateLeft hcop S_u S_s hclosed h_origLeft.2.2
  have h_gateRight := origFull_gateRight hcop S_u S_s hclosed h_origRight.2.2
  have h_rowEdgeLeft := origFull_rowEdgeLeft hP hQ hcop S_u S_s hclosed h_origLeft.2.2
    h_origRight.2.2 h_gateLeft h_gateRight
  have h_sideEdgeLeft := origFull_sideEdgeLeft hP hQ hcop S_u S_s hclosed h_origLeft.2.2
    (fun t => (h_rowEdgeLeft t).2) h_origRight.2.2 h_gateLeft h_gateRight
  have h_centralEdge := origFull_centralEdge hP hQ hcop S_u S_s hclosed h_origLeft.2.2
    h_origRight.2.2 h_gateLeft h_gateRight
  have h_rowEdgeRight := origFull_rowEdgeRight hP hQ hcop S_u S_s hclosed h_origLeft.2.2
    h_origRight.2.2 h_gateLeft h_gateRight
  have h_endZeroRight : ArraySpecIndex.endZeroRight ∉ S_s :=
    (h_rowEdgeRight 0).2.1 rfl
  have h_opYRight : ∀ t : Fin (dQ₀ + 1), ArraySpecIndex.opYRight t ∉ S_s := fun t =>
    Fin.lastCases h_centralEdge.2 (fun t₀ => (h_rowEdgeRight t₀.succ).2.2 t₀ rfl) t
  have h_sideEdgeRight := origFull_sideEdgeRight hP hQ hcop S_u S_s hclosed h_origLeft.2.2
    h_origRight.2.2 h_endZeroRight h_opYRight h_gateLeft h_gateRight
  have h_gateLeftAux : ∀ (t : Fin (dP₀ + 1)) (j : Fin (P * Q - 1)),
      ArrayUnspecIndex.gateLeftAux t j ∉ S_u := by
    intro t j hj
    have hg := h_gateLeft t
    simp only [(h_sideEdgeLeft t).2, ite_false, zero_add] at hg
    have h0 := eq_empty_of_card_le_of_cast_eq_zero (by omega)
      ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)) hg
    have hmem : j ∈ Finset.univ.filter (fun j : Fin (P * Q - 1) =>
        ArrayUnspecIndex.gateLeftAux t j ∈ S_u) := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [h0] at hmem; exact Finset.notMem_empty j hmem
  have h_gateRightAux : ∀ (t : Fin (dQ₀ + 1)) (j : Fin (P * Q - 1)),
      ArrayUnspecIndex.gateRightAux t j ∉ S_u := by
    intro t j hj
    have hg := h_gateRight t
    simp only [(h_sideEdgeRight t).2, ite_false, zero_add] at hg
    have h0 := eq_empty_of_card_le_of_cast_eq_zero (by omega)
      ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)) hg
    have hmem : j ∈ Finset.univ.filter (fun j : Fin (P * Q - 1) =>
        ArrayUnspecIndex.gateRightAux t j ∈ S_u) := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [h0] at hmem; exact Finset.notMem_empty j hmem
  refine ⟨Finset.eq_empty_iff_forall_notMem.mpr ?_, Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
  · intro u hu
    cases u with
    | origLeftCopy j => exact h_origLeft.1 j hu
    | origRightCopy j => exact h_origRight.1 j hu
    | rowEdgeLeftPure t j => exact (h_rowEdgeLeft t).1 j hu
    | sideEdgeLeftPure t j => exact (h_sideEdgeLeft t).1 j hu
    | gateLeftAux t j => exact h_gateLeftAux t j hu
    | rowEdgeRightPure t j => exact (h_rowEdgeRight t).1 j hu
    | sideEdgeRightPure t j => exact (h_sideEdgeRight t).1 j hu
    | gateRightAux t j => exact h_gateRightAux t j hu
    | centralEdgePure j => exact h_centralEdge.1 j hu
  · intro k hk
    cases k with
    | sharedAdd => exact h_origRight.2.1 hk
    | endZeroLeft => exact h_origLeft.2.1 hk
    | endSuccLeft t => exact h_origLeft.2.2 t hk
    | opXLeft t => exact (h_sideEdgeLeft t).2 hk
    | opYLeft t => exact (h_rowEdgeLeft t).2 hk
    | endZeroRight => exact h_endZeroRight hk
    | endSuccRight t => exact (h_sideEdgeRight t).2 hk
    | opXRight t => exact h_origRight.2.2 t hk
    | opYRight t => exact h_opYRight t hk




private lemma mul_idem_cancel_one_sub {P Q : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q) (x : ZMod (P * Q)) :
    (x * (1 - (crtIdempotentNat P Q hcop : ZMod (P * Q)))) *
      (crtIdempotentNat P Q hcop : ZMod (P * Q)) = 0 := by
  have horth := crtIdempotent_mul_one_sub hP hQ hcop
  linear_combination x * horth

private lemma mul_one_sub_idem_cancel_idem {P Q : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q) (x : ZMod (P * Q)) :
    (x * (crtIdempotentNat P Q hcop : ZMod (P * Q))) *
      (1 - (crtIdempotentNat P Q hcop : ZMod (P * Q))) = 0 := by
  have horth := crtIdempotent_mul_one_sub hP hQ hcop
  linear_combination x * horth

private lemma rewired_triggerLeft {P Q dP₀ dQ₀ : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (cExtra : ℕ)
    (hsum : (∑ u ∈ S_u, arrayUnspecSeq hcop u) + (∑ k ∈ S_s, arrayRewiredSpec hcop k) +
      cExtra • arrayRewiredSpec hcop .sharedAdd = arrayTarget hcop) :
    ArraySpecIndex.endZeroLeft ∈ S_s ∨ ∃ t : Fin (dP₀ + 1), ArraySpecIndex.endSuccLeft t ∈ S_s := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hEZL, hESL⟩
  have hc := congr_fun hsum .origLeft
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, arrayTarget] at hc
  rw [← Finset.univ_inter S_u, ← Finset.sum_ite_mem, sum_arrayUnspecIndex] at hc
  rw [← Finset.univ_inter S_s, ← Finset.sum_ite_mem, sum_arraySpecIndex] at hc
  simp only [arrayUnspecSeq, arrayRewiredSpec, leftOpDiff, rightOpDiff, ite_eval,
    Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.zero_apply,
    neg_zero, nsmul_zero, reduceCtorEq, eq_self, ite_true, ite_false,
    (fun t => (ne_centralEdge_of_nextRowCoordLeft (dP₀ := dP₀) (dQ₀ := dQ₀) t).1.symm),
    (fun t => (ne_centralEdge_of_nextRowCoordRight (dP₀ := dP₀) (dQ₀ := dQ₀) t).1.symm),
    hEZL, hESL, add_zero, ite_self, Finset.sum_const_zero] at hc
  let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
  let F_u := Finset.univ.filter (fun j : Fin (P - 2) => ArrayUnspecIndex.origLeftCopy j ∈ S_u)
  have hFu : (∑ u : Fin (P - 2), if ArrayUnspecIndex.origLeftCopy u ∈ S_u then (1 : ZMod (P * Q)) else 0) =
      (F_u.card : ZMod (P * Q)) := by simp [F_u, Finset.sum_boole]
  rw [hFu] at hc
  have h1 : (if ArraySpecIndex.sharedAdd ∈ S_s then 1 - e else 0) * e = 0 := by
    have horth := crtIdempotent_mul_one_sub hP hQ hcop
    split_ifs <;> [linear_combination horth; simp]
  have h2 : (∑ t : Fin (dP₀ + 1), if ArraySpecIndex.opXLeft t ∈ S_s then 1 - e else 0) * e = 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun t _ => ?_
    have horth := crtIdempotent_mul_one_sub hP hQ hcop
    split_ifs <;> [linear_combination horth; simp]
  have h3 : (cExtra • (1 - e)) * e = 0 := by
    rw [nsmul_eq_mul]
    exact mul_idem_cancel_one_sub hP hQ hcop _
  have hmul := congrArg (· * e) hc
  change ((F_u.card : ZMod (P * Q)) +
      ((if ArraySpecIndex.sharedAdd ∈ S_s then 1 - e else 0) +
        ∑ t : Fin (dP₀ + 1), if ArraySpecIndex.opXLeft t ∈ S_s then 1 - e else 0) +
      cExtra • (1 - e)) * e = ((P - 1 : ℕ) : ZMod (P * Q)) * e at hmul
  rw [add_mul, add_mul, add_mul, h1, h2, h3, add_zero, add_zero, add_zero] at hmul
  have hcard_le : F_u.card ≤ P - 2 := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
  have hle : F_u.card ≤ P - 1 := by omega
  have hd_eq : (((P - 1) - F_u.card : ℕ) : ZMod (P * Q)) * e = 0 := by
    rw [Nat.cast_sub hle, sub_mul, hmul, sub_self]
  exact mul_idem_ne_zero_of_pos_lt hP hQ hcop (d := (P - 1) - F_u.card) (by omega) (by omega) hd_eq

private lemma rewired_triggerRight {P Q dP₀ dQ₀ : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (cExtra : ℕ)
    (hsum : (∑ u ∈ S_u, arrayUnspecSeq hcop u) + (∑ k ∈ S_s, arrayRewiredSpec hcop k) +
      cExtra • arrayRewiredSpec hcop .sharedAdd = arrayTarget hcop) :
    ArraySpecIndex.endZeroRight ∈ S_s ∨ ∃ t : Fin (dQ₀ + 1), ArraySpecIndex.endSuccRight t ∈ S_s := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hEZR, hESR⟩
  have hc := congr_fun hsum .origRight
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, arrayTarget] at hc
  rw [← Finset.univ_inter S_u, ← Finset.sum_ite_mem, sum_arrayUnspecIndex] at hc
  rw [← Finset.univ_inter S_s, ← Finset.sum_ite_mem, sum_arraySpecIndex] at hc
  simp only [arrayUnspecSeq, arrayRewiredSpec, leftOpDiff, rightOpDiff, ite_eval,
    Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.zero_apply,
    neg_zero, nsmul_zero, reduceCtorEq, eq_self, ite_true, ite_false,
    (fun t => (ne_centralEdge_of_nextRowCoordLeft (dP₀ := dP₀) (dQ₀ := dQ₀) t).2.1.symm),
    (fun t => (ne_centralEdge_of_nextRowCoordRight (dP₀ := dP₀) (dQ₀ := dQ₀) t).2.1.symm),
    hEZR, hESR, add_zero, zero_add, ite_self, Finset.sum_const_zero] at hc
  let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
  let F_u := Finset.univ.filter (fun j : Fin (Q - 2) => ArrayUnspecIndex.origRightCopy j ∈ S_u)
  have hFu : (∑ u : Fin (Q - 2), if ArrayUnspecIndex.origRightCopy u ∈ S_u then (1 : ZMod (P * Q)) else 0) =
      (F_u.card : ZMod (P * Q)) := by simp [F_u, Finset.sum_boole]
  rw [hFu] at hc
  have horth := crtIdempotent_mul_one_sub hP hQ hcop
  have h1 : (if ArraySpecIndex.sharedAdd ∈ S_s then e else 0) * (1 - e) = 0 := by
    split_ifs <;> [exact horth; simp]
  have h2 : (∑ t : Fin (dQ₀ + 1), if ArraySpecIndex.opXRight t ∈ S_s then e else 0) * (1 - e) = 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs <;> [exact horth; simp]
  have h3 : (cExtra • e) * (1 - e) = 0 := by
    rw [nsmul_eq_mul]
    exact mul_one_sub_idem_cancel_idem hP hQ hcop _
  have hmul := congrArg (· * (1 - e)) hc
  change ((F_u.card : ZMod (P * Q)) +
      ((if ArraySpecIndex.sharedAdd ∈ S_s then e else 0) +
        ∑ t : Fin (dQ₀ + 1), if ArraySpecIndex.opXRight t ∈ S_s then e else 0) +
      cExtra • e) * (1 - e) = ((Q - 1 : ℕ) : ZMod (P * Q)) * (1 - e) at hmul
  rw [add_mul, add_mul, add_mul, h1, h2, h3, add_zero, add_zero, add_zero] at hmul
  have hcard_le : F_u.card ≤ Q - 2 := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
  have hle : F_u.card ≤ Q - 1 := by omega
  have hd_eq : (((Q - 1) - F_u.card : ℕ) : ZMod (P * Q)) * (1 - e) = 0 := by
    rw [Nat.cast_sub hle, sub_mul, hmul, sub_self]
  exact mul_one_sub_idem_ne_zero_of_pos_lt hP hQ hcop (d := (Q - 1) - F_u.card) (by omega) (by omega) hd_eq

private def rewiredEndIndLeft {dP₀ dQ₀ : ℕ}
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1))) (t : Fin (dP₀ + 1)) : ℕ :=
  if ArraySpecIndex.endSuccLeft t ∈ S_s then 1 else 0

private def rewiredOpXIndLeft {dP₀ dQ₀ : ℕ}
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1))) (t : Fin (dP₀ + 1)) : ℕ :=
  if ArraySpecIndex.opXLeft t ∈ S_s then 1 else 0

private def rewiredOpYIndLeft {dP₀ dQ₀ : ℕ}
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1))) (t : Fin (dP₀ + 1)) : ℕ :=
  if ArraySpecIndex.opYLeft t ∈ S_s then 1 else 0

private def rewiredGateSetLeft {P Q dP₀ dQ₀ : ℕ}
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1))) (t : Fin (dP₀ + 1)) :
    Finset (Fin (P * Q - 1)) :=
  Finset.univ.filter (fun j : Fin (P * Q - 1) => ArrayUnspecIndex.gateLeftAux t j ∈ S_u)

private def rewiredNetPairLeft {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1))) (t : Fin (dP₀ + 1)) :
    ZMod (P * Q) × ZMod (P * Q) :=
  let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
  let K : ℕ := crtStepNat P Q hcop
  (rewiredEndIndLeft S_s t + rewiredOpXIndLeft S_s t) • (K • (-e, -(1 - e))) -
    ((rewiredGateSetLeft S_u t).filter (fun u => u.val < K)).card • (-e, -(1 - e))

private def rewiredOutRowLeft {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1))) (t : Fin (dP₀ + 1)) :
    ZMod (P * Q) :=
  let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
  (rewiredOpYIndLeft S_s t : ZMod (P * Q)) * (1 - e) + (rewiredNetPairLeft hcop S_u S_s t).2

private def rewiredInRowLeft {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1))) :
    Fin (dP₀ + 1) → ZMod (P * Q) :=
  let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
  Fin.cases (if ArraySpecIndex.endZeroLeft ∈ S_s then 1 - e else 0)
    (fun t₀ => rewiredOutRowLeft hcop S_u S_s t₀.castSucc)

private def rewiredEndIndRight {dP₀ dQ₀ : ℕ}
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1))) (t : Fin (dQ₀ + 1)) : ℕ :=
  if ArraySpecIndex.endSuccRight t ∈ S_s then 1 else 0

private def rewiredOpXIndRight {dP₀ dQ₀ : ℕ}
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1))) (t : Fin (dQ₀ + 1)) : ℕ :=
  if ArraySpecIndex.opXRight t ∈ S_s then 1 else 0

private def rewiredOpYIndRight {dP₀ dQ₀ : ℕ}
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1))) (t : Fin (dQ₀ + 1)) : ℕ :=
  if ArraySpecIndex.opYRight t ∈ S_s then 1 else 0

private def rewiredGateSetRight {P Q dP₀ dQ₀ : ℕ}
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1))) (t : Fin (dQ₀ + 1)) :
    Finset (Fin (P * Q - 1)) :=
  Finset.univ.filter (fun j : Fin (P * Q - 1) => ArrayUnspecIndex.gateRightAux t j ∈ S_u)

private def rewiredNetPairRight {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1))) (t : Fin (dQ₀ + 1)) :
    ZMod (P * Q) × ZMod (P * Q) :=
  let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
  let K : ℕ := crtStepNat P Q hcop
  (rewiredEndIndRight S_s t + rewiredOpXIndRight S_s t) • (K • (1 - e, e)) -
    ((rewiredGateSetRight S_u t).filter (fun u => u.val < K)).card • (1 - e, e)

private def rewiredOutRowRight {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1))) (t : Fin (dQ₀ + 1)) :
    ZMod (P * Q) :=
  let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
  (rewiredOpYIndRight S_s t : ZMod (P * Q)) * e + (rewiredNetPairRight hcop S_u S_s t).2

private def rewiredInRowRight {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1))) :
    Fin (dQ₀ + 1) → ZMod (P * Q) :=
  let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
  Fin.cases (if ArraySpecIndex.endZeroRight ∈ S_s then e else 0)
    (fun t₀ => rewiredOutRowRight hcop S_u S_s t₀.castSucc)

private def rewiredNetCoordLeft {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (t' : Fin (dP₀ + 1)) (c : ArrayCoord (dP₀ + 1) (dQ₀ + 1)) : ZMod (P * Q) :=
  (rewiredEndIndLeft S_s t' + rewiredOpXIndLeft S_s t') •
      (crtStepNat P Q hcop • leftOpDiff hcop t' c) -
    ((rewiredGateSetLeft S_u t').filter (fun u => u.val < crtStepNat P Q hcop)).card •
      leftOpDiff hcop t' c

private def rewiredNetCoordRight {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (t' : Fin (dQ₀ + 1)) (c : ArrayCoord (dP₀ + 1) (dQ₀ + 1)) : ZMod (P * Q) :=
  (rewiredEndIndRight S_s t' + rewiredOpXIndRight S_s t') •
      (crtStepNat P Q hcop • rightOpDiff hcop t' c) -
    ((rewiredGateSetRight S_u t').filter (fun u => u.val < crtStepNat P Q hcop)).card •
      rightOpDiff hcop t' c

private lemma rewired_netL_collapse {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (c : ArrayCoord (dP₀ + 1) (dQ₀ + 1)) :
    (∑ t' : Fin (dP₀ + 1), ∑ u : Fin (P * Q - 1),
      if ArrayUnspecIndex.gateLeftAux t' u ∈ S_u then
        (if u.val < crtStepNat P Q hcop then -leftOpDiff hcop t' c else 0)
      else 0) +
    (∑ t' : Fin (dP₀ + 1),
      if ArraySpecIndex.endSuccLeft t' ∈ S_s then
        (crtStepNat P Q hcop • leftOpDiff hcop t') c
      else 0) +
    (∑ t' : Fin (dP₀ + 1),
      if ArraySpecIndex.opXLeft t' ∈ S_s then
        (crtStepNat P Q hcop • leftOpDiff hcop t') c
      else 0) =
    ∑ t' : Fin (dP₀ + 1), rewiredNetCoordLeft hcop S_u S_s t' c := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t' _ => ?_
  have h1 : (if ArraySpecIndex.endSuccLeft t' ∈ S_s then
        (crtStepNat P Q hcop • leftOpDiff hcop t') c else 0) +
      (if ArraySpecIndex.opXLeft t' ∈ S_s then
        (crtStepNat P Q hcop • leftOpDiff hcop t') c else 0) =
      (rewiredEndIndLeft S_s t' + rewiredOpXIndLeft S_s t') •
        (crtStepNat P Q hcop • leftOpDiff hcop t' c) := by
    dsimp [rewiredEndIndLeft, rewiredOpXIndLeft]
    split_ifs <;> simp
    ring
  have h2 : (∑ u : Fin (P * Q - 1),
      if ArrayUnspecIndex.gateLeftAux t' u ∈ S_u then
        (if u.val < crtStepNat P Q hcop then -leftOpDiff hcop t' c else 0)
      else 0) =
      -(((rewiredGateSetLeft S_u t').filter
          (fun u => u.val < crtStepNat P Q hcop)).card •
        leftOpDiff hcop t' c) := by
    dsimp [rewiredGateSetLeft]
    rw [nsmul_eq_mul, Finset.filter_filter, Finset.card_filter, Nat.cast_sum,
      Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases ha : ArrayUnspecIndex.gateLeftAux t' u ∈ S_u <;>
      by_cases hb : u.val < crtStepNat P Q hcop <;> simp [ha, hb]
  dsimp [rewiredNetCoordLeft]
  linear_combination h1 + h2

private lemma rewired_netR_collapse {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (c : ArrayCoord (dP₀ + 1) (dQ₀ + 1)) :
    (∑ t' : Fin (dQ₀ + 1), ∑ u : Fin (P * Q - 1),
      if ArrayUnspecIndex.gateRightAux t' u ∈ S_u then
        (if u.val < crtStepNat P Q hcop then -rightOpDiff hcop t' c else 0)
      else 0) +
    (∑ t' : Fin (dQ₀ + 1),
      if ArraySpecIndex.endSuccRight t' ∈ S_s then
        (crtStepNat P Q hcop • rightOpDiff hcop t') c
      else 0) +
    (∑ t' : Fin (dQ₀ + 1),
      if ArraySpecIndex.opXRight t' ∈ S_s then
        (crtStepNat P Q hcop • rightOpDiff hcop t') c
      else 0) =
    ∑ t' : Fin (dQ₀ + 1), rewiredNetCoordRight hcop S_u S_s t' c := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t' _ => ?_
  have h1 : (if ArraySpecIndex.endSuccRight t' ∈ S_s then
        (crtStepNat P Q hcop • rightOpDiff hcop t') c else 0) +
      (if ArraySpecIndex.opXRight t' ∈ S_s then
        (crtStepNat P Q hcop • rightOpDiff hcop t') c else 0) =
      (rewiredEndIndRight S_s t' + rewiredOpXIndRight S_s t') •
        (crtStepNat P Q hcop • rightOpDiff hcop t' c) := by
    dsimp [rewiredEndIndRight, rewiredOpXIndRight]
    split_ifs <;> simp
    ring
  have h2 : (∑ u : Fin (P * Q - 1),
      if ArrayUnspecIndex.gateRightAux t' u ∈ S_u then
        (if u.val < crtStepNat P Q hcop then -rightOpDiff hcop t' c else 0)
      else 0) =
      -(((rewiredGateSetRight S_u t').filter
          (fun u => u.val < crtStepNat P Q hcop)).card •
        rightOpDiff hcop t' c) := by
    dsimp [rewiredGateSetRight]
    rw [nsmul_eq_mul, Finset.filter_filter, Finset.card_filter, Nat.cast_sum,
      Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases ha : ArrayUnspecIndex.gateRightAux t' u ∈ S_u <;>
      by_cases hb : u.val < crtStepNat P Q hcop <;> simp [ha, hb]
  dsimp [rewiredNetCoordRight]
  linear_combination h1 + h2

private lemma sum_ite_eq_val {α R : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid R]
    (p : α → Prop) [DecidablePred p] (v : R) (t : α) :
    (∑ t' : α, if p t' then (if t = t' then v else 0) else 0) =
      if p t then v else 0 := by
  rw [Finset.sum_eq_single t]
  · simp
  · intro t' _ hne; simp [Ne.symm hne]
  · intro ht; exact absurd (Finset.mem_univ t) ht

private lemma rewired_netL_zero_of_diff_zero {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (c : ArrayCoord (dP₀ + 1) (dQ₀ + 1))
    (h0 : ∀ t' : Fin (dP₀ + 1), leftOpDiff hcop t' c = 0) :
    (∑ t' : Fin (dP₀ + 1), rewiredNetCoordLeft hcop S_u S_s t' c) = 0 :=
  Finset.sum_eq_zero fun t' _ => by simp [rewiredNetCoordLeft, h0 t']

private lemma rewired_netR_zero_of_diff_zero {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (c : ArrayCoord (dP₀ + 1) (dQ₀ + 1))
    (h0 : ∀ t' : Fin (dQ₀ + 1), rightOpDiff hcop t' c = 0) :
    (∑ t' : Fin (dQ₀ + 1), rewiredNetCoordRight hcop S_u S_s t' c) = 0 :=
  Finset.sum_eq_zero fun t' _ => by simp [rewiredNetCoordRight, h0 t']

private lemma rewired_netL_at_sideEdgeLeft {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1))) (t : Fin (dP₀ + 1)) :
    (∑ t' : Fin (dP₀ + 1), rewiredNetCoordLeft hcop S_u S_s t' (.sideEdgeLeft t)) =
      (rewiredNetPairLeft hcop S_u S_s t).1 := by
  rw [Finset.sum_eq_single t]
  · have hne := (ne_centralEdge_of_nextRowCoordLeft (dP₀ := dP₀) (dQ₀ := dQ₀) t).2.2.1 t |>.symm
    simp [rewiredNetCoordLeft, rewiredNetPairLeft, leftOpDiff, hne]
  · intro t' _ hne
    have hne1 : t ≠ t' := Ne.symm hne
    have hne2 := (ne_centralEdge_of_nextRowCoordLeft (dP₀ := dP₀) (dQ₀ := dQ₀) t').2.2.1 t |>.symm
    simp [rewiredNetCoordLeft, leftOpDiff, ArrayCoord.sideEdgeLeft.injEq, hne1, hne2]
  · intro ht; exact absurd (Finset.mem_univ t) ht

private lemma rewired_netR_at_sideEdgeRight {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1))) (t : Fin (dQ₀ + 1)) :
    (∑ t' : Fin (dQ₀ + 1), rewiredNetCoordRight hcop S_u S_s t' (.sideEdgeRight t)) =
      (rewiredNetPairRight hcop S_u S_s t).1 := by
  rw [Finset.sum_eq_single t]
  · have hne := (ne_centralEdge_of_nextRowCoordRight (dP₀ := dP₀) (dQ₀ := dQ₀) t).2.2.2.2.2.1 t |>.symm
    simp [rewiredNetCoordRight, rewiredNetPairRight, rightOpDiff, hne]
  · intro t' _ hne
    have hne1 : t ≠ t' := Ne.symm hne
    have hne2 := (ne_centralEdge_of_nextRowCoordRight (dP₀ := dP₀) (dQ₀ := dQ₀) t').2.2.2.2.2.1 t |>.symm
    simp [rewiredNetCoordRight, rightOpDiff, ArrayCoord.sideEdgeRight.injEq, hne1, hne2]
  · intro ht; exact absurd (Finset.mem_univ t) ht

private lemma rewired_netL_at_rowEdgeLeft {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1))) (t : Fin (dP₀ + 1)) :
    (∑ t' : Fin (dP₀ + 1), rewiredNetCoordLeft hcop S_u S_s t' (.rowEdgeLeft t)) =
      Fin.cases (0 : ZMod (P * Q)) (fun t₀ => (rewiredNetPairLeft hcop S_u S_s t₀.castSucc).2) t := by
  refine Fin.cases ?_ (fun t₀ => ?_) t
  · refine rewired_netL_zero_of_diff_zero hcop S_u S_s _ fun t' => ?_
    refine Fin.lastCases ?_ (fun s₀ => ?_) t' <;>
      simp [leftOpDiff, nextRowCoordLeft]
  · rw [Fin.cases_succ, Finset.sum_eq_single t₀.castSucc]
    · simp [rewiredNetCoordLeft, rewiredNetPairLeft, leftOpDiff, nextRowCoordLeft]
    · intro t' _ hne
      revert hne
      refine Fin.lastCases (fun _ => ?_) (fun s₀ hne => ?_) t'
      · simp [rewiredNetCoordLeft, leftOpDiff, nextRowCoordLeft]
      · have : t₀ ≠ s₀ := fun h => hne (by subst h; rfl)
        simp [rewiredNetCoordLeft, leftOpDiff, nextRowCoordLeft,
          ArrayCoord.rowEdgeLeft.injEq, Fin.succ_inj, this]
    · intro ht; exact absurd (Finset.mem_univ _) ht

private lemma rewired_netR_at_rowEdgeRight {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1))) (t : Fin (dQ₀ + 1)) :
    (∑ t' : Fin (dQ₀ + 1), rewiredNetCoordRight hcop S_u S_s t' (.rowEdgeRight t)) =
      Fin.cases (0 : ZMod (P * Q)) (fun t₀ => (rewiredNetPairRight hcop S_u S_s t₀.castSucc).2) t := by
  refine Fin.cases ?_ (fun t₀ => ?_) t
  · refine rewired_netR_zero_of_diff_zero hcop S_u S_s _ fun t' => ?_
    refine Fin.lastCases ?_ (fun s₀ => ?_) t' <;>
      simp [rightOpDiff, nextRowCoordRight]
  · rw [Fin.cases_succ, Finset.sum_eq_single t₀.castSucc]
    · simp [rewiredNetCoordRight, rewiredNetPairRight, rightOpDiff, nextRowCoordRight]
    · intro t' _ hne
      revert hne
      refine Fin.lastCases (fun _ => ?_) (fun s₀ hne => ?_) t'
      · simp [rewiredNetCoordRight, rightOpDiff, nextRowCoordRight]
      · have : t₀ ≠ s₀ := fun h => hne (by subst h; rfl)
        simp [rewiredNetCoordRight, rightOpDiff, nextRowCoordRight,
          ArrayCoord.rowEdgeRight.injEq, Fin.succ_inj, this]
    · intro ht; exact absurd (Finset.mem_univ _) ht

private lemma rewired_netL_at_centralEdge {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1))) :
    (∑ t' : Fin (dP₀ + 1), rewiredNetCoordLeft hcop S_u S_s t' .centralEdge) =
      (rewiredNetPairLeft hcop S_u S_s (Fin.last dP₀)).2 := by
  rw [Finset.sum_eq_single (Fin.last dP₀)]
  · simp [rewiredNetCoordLeft, rewiredNetPairLeft, leftOpDiff, nextRowCoordLeft]
  · intro t' _ hne
    revert hne
    refine Fin.lastCases (fun h => absurd rfl h) (fun s₀ _ => ?_) t'
    simp [rewiredNetCoordLeft, leftOpDiff, nextRowCoordLeft]
  · intro ht; exact absurd (Finset.mem_univ _) ht

private lemma rewired_netR_at_centralEdge {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1))) :
    (∑ t' : Fin (dQ₀ + 1), rewiredNetCoordRight hcop S_u S_s t' .centralEdge) =
      (rewiredNetPairRight hcop S_u S_s (Fin.last dQ₀)).2 := by
  rw [Finset.sum_eq_single (Fin.last dQ₀)]
  · simp [rewiredNetCoordRight, rewiredNetPairRight, rightOpDiff, nextRowCoordRight]
  · intro t' _ hne
    revert hne
    refine Fin.lastCases (fun h => absurd rfl h) (fun s₀ _ => ?_) t'
    simp [rewiredNetCoordRight, rightOpDiff, nextRowCoordRight]
  · intro ht; exact absurd (Finset.mem_univ _) ht

private lemma rewired_gateLeft {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (cExtra : ℕ)
    (hsum : (∑ u ∈ S_u, arrayUnspecSeq hcop u) + (∑ k ∈ S_s, arrayRewiredSpec hcop k) +
      cExtra • arrayRewiredSpec hcop .sharedAdd = arrayTarget hcop)
    (t : Fin (dP₀ + 1)) :
    (rewiredEndIndLeft S_s t : ZMod (P * Q)) +
      (rewiredOpXIndLeft S_s t : ZMod (P * Q)) +
      ((rewiredGateSetLeft S_u t).card : ZMod (P * Q)) = 0 := by
  have hc := congr_fun hsum (.gateLeft t)
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, arrayTarget] at hc
  rw [← Finset.univ_inter S_u, ← Finset.sum_ite_mem, sum_arrayUnspecIndex] at hc
  rw [← Finset.univ_inter S_s, ← Finset.sum_ite_mem, sum_arraySpecIndex] at hc
  simp only [arrayUnspecSeq, arrayRewiredSpec, leftOpDiff, rightOpDiff, ite_eval,
    Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.zero_apply,
    neg_zero, nsmul_zero, reduceCtorEq, ArrayCoord.gateLeft.injEq,
    (fun t' => (ne_centralEdge_of_nextRowCoordLeft (dP₀ := dP₀) (dQ₀ := dQ₀) t').2.2.2.1 t |>.symm),
    (fun t' => (ne_centralEdge_of_nextRowCoordRight (dP₀ := dP₀) (dQ₀ := dQ₀) t').2.2.2.2.1 t |>.symm),
    ite_false, add_zero, zero_add, ite_self, Finset.sum_const_zero] at hc
  rw [sum_sum_ite_eq_card, sum_ite_eq_one, sum_ite_eq_one] at hc
  have hcast1 : ((rewiredEndIndLeft S_s t : ℕ) : ZMod (P * Q)) =
      if ArraySpecIndex.endSuccLeft t ∈ S_s then 1 else 0 := by
    dsimp [rewiredEndIndLeft]; split_ifs <;> simp
  have hcast2 : ((rewiredOpXIndLeft S_s t : ℕ) : ZMod (P * Q)) =
      if ArraySpecIndex.opXLeft t ∈ S_s then 1 else 0 := by
    dsimp [rewiredOpXIndLeft]; split_ifs <;> simp
  rw [hcast1, hcast2]
  dsimp [rewiredGateSetLeft]
  linear_combination hc

private lemma rewired_gateRight {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (cExtra : ℕ)
    (hsum : (∑ u ∈ S_u, arrayUnspecSeq hcop u) + (∑ k ∈ S_s, arrayRewiredSpec hcop k) +
      cExtra • arrayRewiredSpec hcop .sharedAdd = arrayTarget hcop)
    (t : Fin (dQ₀ + 1)) :
    (rewiredEndIndRight S_s t : ZMod (P * Q)) +
      (rewiredOpXIndRight S_s t : ZMod (P * Q)) +
      ((rewiredGateSetRight S_u t).card : ZMod (P * Q)) = 0 := by
  have hc := congr_fun hsum (.gateRight t)
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, arrayTarget] at hc
  rw [← Finset.univ_inter S_u, ← Finset.sum_ite_mem, sum_arrayUnspecIndex] at hc
  rw [← Finset.univ_inter S_s, ← Finset.sum_ite_mem, sum_arraySpecIndex] at hc
  simp only [arrayUnspecSeq, arrayRewiredSpec, leftOpDiff, rightOpDiff, ite_eval,
    Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.zero_apply,
    neg_zero, nsmul_zero, reduceCtorEq, ArrayCoord.gateRight.injEq,
    (fun t' => (ne_centralEdge_of_nextRowCoordLeft (dP₀ := dP₀) (dQ₀ := dQ₀) t').2.2.2.2.2.2 t |>.symm),
    (fun t' => (ne_centralEdge_of_nextRowCoordRight (dP₀ := dP₀) (dQ₀ := dQ₀) t').2.2.2.2.2.2 t |>.symm),
    ite_false, add_zero, zero_add, ite_self, Finset.sum_const_zero] at hc
  rw [sum_sum_ite_eq_card, sum_ite_eq_one, sum_ite_eq_one] at hc
  have hcast1 : ((rewiredEndIndRight S_s t : ℕ) : ZMod (P * Q)) =
      if ArraySpecIndex.endSuccRight t ∈ S_s then 1 else 0 := by
    dsimp [rewiredEndIndRight]; split_ifs <;> simp
  have hcast2 : ((rewiredOpXIndRight S_s t : ℕ) : ZMod (P * Q)) =
      if ArraySpecIndex.opXRight t ∈ S_s then 1 else 0 := by
    dsimp [rewiredOpXIndRight]; split_ifs <;> simp
  rw [hcast1, hcast2]
  dsimp [rewiredGateSetRight]
  linear_combination hc

private lemma rewired_sideEdgeLeft {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (cExtra : ℕ)
    (hsum : (∑ u ∈ S_u, arrayUnspecSeq hcop u) + (∑ k ∈ S_s, arrayRewiredSpec hcop k) +
      cExtra • arrayRewiredSpec hcop .sharedAdd = arrayTarget hcop)
    (t : Fin (dP₀ + 1)) :
    let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
    let pSide : ℕ := (Finset.univ.filter (fun j : Fin (P * Q - 2) =>
      ArrayUnspecIndex.sideEdgeLeftPure t j ∈ S_u)).card
    (rewiredEndIndLeft S_s t : ZMod (P * Q)) * (1 - e) +
      ((rewiredOpXIndLeft S_s t : ZMod (P * Q)) - (rewiredOpYIndLeft S_s t : ZMod (P * Q))) * e +
      (rewiredNetPairLeft hcop S_u S_s t).1 + (pSide : ZMod (P * Q)) = -e := by
  have hc := congr_fun hsum (.sideEdgeLeft t)
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, arrayTarget] at hc
  rw [← Finset.univ_inter S_u, ← Finset.sum_ite_mem, sum_arrayUnspecIndex] at hc
  rw [← Finset.univ_inter S_s, ← Finset.sum_ite_mem, sum_arraySpecIndex] at hc
  simp only [arrayUnspecSeq, arrayRewiredSpec, ite_eval, Pi.add_apply, Pi.neg_apply,
    Pi.single_apply, Pi.zero_apply, nsmul_zero, reduceCtorEq, ArrayCoord.sideEdgeLeft.injEq,
    (fun t' => (ne_centralEdge_of_nextRowCoordLeft (dP₀ := dP₀) (dQ₀ := dQ₀) t').2.2.1 t |>.symm),
    (fun t' => (ne_centralEdge_of_nextRowCoordRight (dP₀ := dP₀) (dQ₀ := dQ₀) t').2.2.2.1 t |>.symm),
    ite_false, add_zero, zero_add, ite_self, Finset.sum_const_zero] at hc
  simp only [ite_add_zero, Finset.sum_add_distrib] at hc
  rw [sum_sum_ite_eq_card, sum_ite_eq_val, sum_ite_eq_val, sum_ite_eq_val] at hc
  have hnetL := (rewired_netL_collapse hcop S_u S_s (.sideEdgeLeft t)).trans
    (rewired_netL_at_sideEdgeLeft hcop S_u S_s t)
  have hnetR := (rewired_netR_collapse hcop S_u S_s (.sideEdgeLeft t)).trans
    (rewired_netR_zero_of_diff_zero hcop S_u S_s _ fun t' => by
      have hne := (ne_centralEdge_of_nextRowCoordRight (dP₀ := dP₀) (dQ₀ := dQ₀) t').2.2.2.1 t |>.symm
      simp [rightOpDiff, hne])
  let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
  have hc1 : (if ArraySpecIndex.endSuccLeft t ∈ S_s then 1 - e else 0) =
      (rewiredEndIndLeft S_s t : ZMod (P * Q)) * (1 - e) := by
    dsimp [rewiredEndIndLeft]; split_ifs <;> simp
  have hx1 : (if ArraySpecIndex.opXLeft t ∈ S_s then e else 0) =
      (rewiredOpXIndLeft S_s t : ZMod (P * Q)) * e := by
    dsimp [rewiredOpXIndLeft]; split_ifs <;> simp
  have hy1 : (if ArraySpecIndex.opYLeft t ∈ S_s then -e else 0) =
      -(rewiredOpYIndLeft S_s t : ZMod (P * Q)) * e := by
    dsimp [rewiredOpYIndLeft]; split_ifs <;> simp
  change _ at hc1 hx1 hy1
  rw [hc1, hx1, hy1] at hc
  linear_combination hc - hnetL - hnetR

private lemma rewired_sideEdgeRight {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (cExtra : ℕ)
    (hsum : (∑ u ∈ S_u, arrayUnspecSeq hcop u) + (∑ k ∈ S_s, arrayRewiredSpec hcop k) +
      cExtra • arrayRewiredSpec hcop .sharedAdd = arrayTarget hcop)
    (t : Fin (dQ₀ + 1)) :
    let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
    let pSide : ℕ := (Finset.univ.filter (fun j : Fin (P * Q - 2) =>
      ArrayUnspecIndex.sideEdgeRightPure t j ∈ S_u)).card
    (rewiredEndIndRight S_s t : ZMod (P * Q)) * e +
      ((rewiredOpXIndRight S_s t : ZMod (P * Q)) - (rewiredOpYIndRight S_s t : ZMod (P * Q))) * (1 - e) +
      (rewiredNetPairRight hcop S_u S_s t).1 + (pSide : ZMod (P * Q)) = e - 1 := by
  have hc := congr_fun hsum (.sideEdgeRight t)
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, arrayTarget] at hc
  rw [← Finset.univ_inter S_u, ← Finset.sum_ite_mem, sum_arrayUnspecIndex] at hc
  rw [← Finset.univ_inter S_s, ← Finset.sum_ite_mem, sum_arraySpecIndex] at hc
  simp only [arrayUnspecSeq, arrayRewiredSpec, ite_eval, Pi.add_apply, Pi.neg_apply,
    Pi.single_apply, Pi.zero_apply, nsmul_zero, reduceCtorEq, ArrayCoord.sideEdgeRight.injEq,
    (fun t' => (ne_centralEdge_of_nextRowCoordLeft (dP₀ := dP₀) (dQ₀ := dQ₀) t').2.2.2.2.2.1 t |>.symm),
    (fun t' => (ne_centralEdge_of_nextRowCoordRight (dP₀ := dP₀) (dQ₀ := dQ₀) t').2.2.2.2.2.1 t |>.symm),
    ite_false, add_zero, zero_add, ite_self, Finset.sum_const_zero] at hc
  simp only [ite_add_zero, Finset.sum_add_distrib] at hc
  rw [sum_sum_ite_eq_card, sum_ite_eq_val, sum_ite_eq_val, sum_ite_eq_val] at hc
  have hnetL := (rewired_netL_collapse hcop S_u S_s (.sideEdgeRight t)).trans
    (rewired_netL_zero_of_diff_zero hcop S_u S_s _ fun t' => by
      have hne := (ne_centralEdge_of_nextRowCoordLeft (dP₀ := dP₀) (dQ₀ := dQ₀) t').2.2.2.2.2.1 t |>.symm
      simp [leftOpDiff, hne])
  have hnetR := (rewired_netR_collapse hcop S_u S_s (.sideEdgeRight t)).trans
    (rewired_netR_at_sideEdgeRight hcop S_u S_s t)
  let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
  have hc1 : (if ArraySpecIndex.endSuccRight t ∈ S_s then e else 0) =
      (rewiredEndIndRight S_s t : ZMod (P * Q)) * e := by
    dsimp [rewiredEndIndRight]; split_ifs <;> simp
  have hx1 : (if ArraySpecIndex.opXRight t ∈ S_s then 1 - e else 0) =
      (rewiredOpXIndRight S_s t : ZMod (P * Q)) * (1 - e) := by
    dsimp [rewiredOpXIndRight]; split_ifs <;> simp
  have hy1 : (if ArraySpecIndex.opYRight t ∈ S_s then -(1 - e) else 0) =
      -(rewiredOpYIndRight S_s t : ZMod (P * Q)) * (1 - e) := by
    dsimp [rewiredOpYIndRight]; split_ifs <;> simp
  change _ at hc1 hx1 hy1
  rw [hc1, hx1, hy1] at hc
  linear_combination hc - hnetL - hnetR

private lemma rewired_rowEdgeLeft {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (cExtra : ℕ)
    (hsum : (∑ u ∈ S_u, arrayUnspecSeq hcop u) + (∑ k ∈ S_s, arrayRewiredSpec hcop k) +
      cExtra • arrayRewiredSpec hcop .sharedAdd = arrayTarget hcop)
    (t : Fin (dP₀ + 1)) :
    let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
    let pRow : ℕ := (Finset.univ.filter (fun j : Fin (P * Q - 2) =>
      ArrayUnspecIndex.rowEdgeLeftPure t j ∈ S_u)).card
    rewiredInRowLeft hcop S_u S_s t +
      (rewiredOpYIndLeft S_s t : ZMod (P * Q)) * e +
      (pRow : ZMod (P * Q)) = -e := by
  have hc := congr_fun hsum (.rowEdgeLeft t)
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, arrayTarget] at hc
  rw [← Finset.univ_inter S_u, ← Finset.sum_ite_mem, sum_arrayUnspecIndex] at hc
  rw [← Finset.univ_inter S_s, ← Finset.sum_ite_mem, sum_arraySpecIndex] at hc
  simp only [arrayUnspecSeq, arrayRewiredSpec, ite_eval, Pi.add_apply, Pi.neg_apply,
    Pi.single_apply, Pi.zero_apply, nsmul_zero, reduceCtorEq, ArrayCoord.rowEdgeLeft.injEq,
    (fun t' => (ne_centralEdge_of_nextRowCoordRight (dP₀ := dP₀) (dQ₀ := dQ₀) t').2.2.1 t |>.symm),
    ite_false, add_zero, zero_add, ite_self, Finset.sum_const_zero] at hc
  simp only [ite_add_zero, Finset.sum_add_distrib] at hc
  rw [sum_sum_ite_eq_card, sum_ite_eq_val] at hc
  let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
  have hYnext : (∑ t' : Fin (dP₀ + 1),
      if ArraySpecIndex.opYLeft t' ∈ S_s then
        (if (ArrayCoord.rowEdgeLeft t : ArrayCoord (dP₀ + 1) (dQ₀ + 1)) = nextRowCoordLeft t' then 1 - e else 0)
      else 0) =
      Fin.cases (0 : ZMod (P * Q)) (fun t₀ => (rewiredOpYIndLeft S_s t₀.castSucc : ZMod (P * Q)) * (1 - e)) t := by
    refine Fin.cases ?_ (fun t₀ => ?_) t
    · refine Finset.sum_eq_zero fun t' _ => ?_
      refine Fin.lastCases (by simp [nextRowCoordLeft]) (fun s₀ => ?_) t'
      have hne0 : (0 : Fin (dP₀ + 1)) ≠ s₀.succ := (Fin.succ_ne_zero s₀).symm
      simp [nextRowCoordLeft, ArrayCoord.rowEdgeLeft.injEq, hne0]
    · rw [Fin.cases_succ, Finset.sum_eq_single t₀.castSucc]
      · simp only [nextRowCoordLeft, Fin.lastCases_castSucc, eq_self, ite_true]
        dsimp [rewiredOpYIndLeft]; split_ifs <;> simp
      · intro t' _ hne
        revert hne
        refine Fin.lastCases (fun _ => by simp [nextRowCoordLeft]) (fun s₀ hne => ?_) t'
        have : t₀ ≠ s₀ := fun h => hne (by subst h; rfl)
        simp [nextRowCoordLeft, ArrayCoord.rowEdgeLeft.injEq, Fin.succ_inj, this]
      · intro ht; exact absurd (Finset.mem_univ _) ht
  rw [hYnext] at hc
  have hnetL := (rewired_netL_collapse hcop S_u S_s (.rowEdgeLeft t)).trans
    (rewired_netL_at_rowEdgeLeft hcop S_u S_s t)
  have hnetR := (rewired_netR_collapse hcop S_u S_s (.rowEdgeLeft t)).trans
    (rewired_netR_zero_of_diff_zero hcop S_u S_s _ fun t' => by
      have hne := (ne_centralEdge_of_nextRowCoordRight (dP₀ := dP₀) (dQ₀ := dQ₀) t').2.2.1 t |>.symm
      simp [rightOpDiff, hne])
  have hy1 : (if ArraySpecIndex.opYLeft t ∈ S_s then e else 0) =
      (rewiredOpYIndLeft S_s t : ZMod (P * Q)) * e := by
    dsimp [rewiredOpYIndLeft]; split_ifs <;> simp
  change _ at hy1
  rw [hy1] at hc
  have hin : (if ArraySpecIndex.endZeroLeft ∈ S_s then if t = 0 then 1 - e else 0 else 0) +
      Fin.cases (0 : ZMod (P * Q)) (fun t₀ => (rewiredOpYIndLeft S_s t₀.castSucc : ZMod (P * Q)) * (1 - e)) t +
      Fin.cases (0 : ZMod (P * Q)) (fun t₀ => (rewiredNetPairLeft hcop S_u S_s t₀.castSucc).2) t =
      rewiredInRowLeft hcop S_u S_s t := by
    refine Fin.cases ?_ (fun t₀ => ?_) t
    · simp [rewiredInRowLeft, e]
    · simp [rewiredInRowLeft, rewiredOutRowLeft, Fin.succ_ne_zero, e]
  dsimp only [e] at hc hYnext hy1 hin
  linear_combination hc - hnetL - hnetR - hin

private lemma rewired_rowEdgeRight {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (cExtra : ℕ)
    (hsum : (∑ u ∈ S_u, arrayUnspecSeq hcop u) + (∑ k ∈ S_s, arrayRewiredSpec hcop k) +
      cExtra • arrayRewiredSpec hcop .sharedAdd = arrayTarget hcop)
    (t : Fin (dQ₀ + 1)) :
    let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
    let pRow : ℕ := (Finset.univ.filter (fun j : Fin (P * Q - 2) =>
      ArrayUnspecIndex.rowEdgeRightPure t j ∈ S_u)).card
    rewiredInRowRight hcop S_u S_s t +
      (rewiredOpYIndRight S_s t : ZMod (P * Q)) * (1 - e) +
      (pRow : ZMod (P * Q)) = e - 1 := by
  have hc := congr_fun hsum (.rowEdgeRight t)
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, arrayTarget] at hc
  rw [← Finset.univ_inter S_u, ← Finset.sum_ite_mem, sum_arrayUnspecIndex] at hc
  rw [← Finset.univ_inter S_s, ← Finset.sum_ite_mem, sum_arraySpecIndex] at hc
  simp only [arrayUnspecSeq, arrayRewiredSpec, ite_eval, Pi.add_apply, Pi.neg_apply,
    Pi.single_apply, Pi.zero_apply, nsmul_zero, reduceCtorEq, ArrayCoord.rowEdgeRight.injEq,
    (fun t' => (ne_centralEdge_of_nextRowCoordLeft (dP₀ := dP₀) (dQ₀ := dQ₀) t').2.2.2.2.1 t |>.symm),
    ite_false, add_zero, zero_add, ite_self, Finset.sum_const_zero] at hc
  simp only [ite_add_zero, Finset.sum_add_distrib] at hc
  rw [sum_sum_ite_eq_card, sum_ite_eq_val] at hc
  let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
  have hYnext : (∑ t' : Fin (dQ₀ + 1),
      if ArraySpecIndex.opYRight t' ∈ S_s then
        (if (ArrayCoord.rowEdgeRight t : ArrayCoord (dP₀ + 1) (dQ₀ + 1)) = nextRowCoordRight t' then e else 0)
      else 0) =
      Fin.cases (0 : ZMod (P * Q)) (fun t₀ => (rewiredOpYIndRight S_s t₀.castSucc : ZMod (P * Q)) * e) t := by
    refine Fin.cases ?_ (fun t₀ => ?_) t
    · refine Finset.sum_eq_zero fun t' _ => ?_
      refine Fin.lastCases (by simp [nextRowCoordRight]) (fun s₀ => ?_) t'
      have hne0 : (0 : Fin (dQ₀ + 1)) ≠ s₀.succ := (Fin.succ_ne_zero s₀).symm
      simp [nextRowCoordRight, ArrayCoord.rowEdgeRight.injEq, hne0]
    · rw [Fin.cases_succ, Finset.sum_eq_single t₀.castSucc]
      · simp only [nextRowCoordRight, Fin.lastCases_castSucc, eq_self, ite_true]
        dsimp [rewiredOpYIndRight]; split_ifs <;> simp
      · intro t' _ hne
        revert hne
        refine Fin.lastCases (fun _ => by simp [nextRowCoordRight]) (fun s₀ hne => ?_) t'
        have : t₀ ≠ s₀ := fun h => hne (by subst h; rfl)
        simp [nextRowCoordRight, ArrayCoord.rowEdgeRight.injEq, Fin.succ_inj, this]
      · intro ht; exact absurd (Finset.mem_univ _) ht
  rw [hYnext] at hc
  have hnetL := (rewired_netL_collapse hcop S_u S_s (.rowEdgeRight t)).trans
    (rewired_netL_zero_of_diff_zero hcop S_u S_s _ fun t' => by
      have hne := (ne_centralEdge_of_nextRowCoordLeft (dP₀ := dP₀) (dQ₀ := dQ₀) t').2.2.2.2.1 t |>.symm
      simp [leftOpDiff, hne])
  have hnetR := (rewired_netR_collapse hcop S_u S_s (.rowEdgeRight t)).trans
    (rewired_netR_at_rowEdgeRight hcop S_u S_s t)
  have hy1 : (if ArraySpecIndex.opYRight t ∈ S_s then 1 - e else 0) =
      (rewiredOpYIndRight S_s t : ZMod (P * Q)) * (1 - e) := by
    dsimp [rewiredOpYIndRight]; split_ifs <;> simp
  change _ at hy1
  rw [hy1] at hc
  have hin : (if ArraySpecIndex.endZeroRight ∈ S_s then if t = 0 then e else 0 else 0) +
      Fin.cases (0 : ZMod (P * Q)) (fun t₀ => (rewiredOpYIndRight S_s t₀.castSucc : ZMod (P * Q)) * e) t +
      Fin.cases (0 : ZMod (P * Q)) (fun t₀ => (rewiredNetPairRight hcop S_u S_s t₀.castSucc).2) t =
      rewiredInRowRight hcop S_u S_s t := by
    refine Fin.cases ?_ (fun t₀ => ?_) t
    · simp [rewiredInRowRight, e]
    · simp [rewiredInRowRight, rewiredOutRowRight, Fin.succ_ne_zero, e]
  dsimp only [e] at hc hYnext hy1 hin
  linear_combination hc - hnetL - hnetR - hin

private lemma rewired_centralEdge {P Q dP₀ dQ₀ : ℕ} (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (cExtra : ℕ)
    (hsum : (∑ u ∈ S_u, arrayUnspecSeq hcop u) + (∑ k ∈ S_s, arrayRewiredSpec hcop k) +
      cExtra • arrayRewiredSpec hcop .sharedAdd = arrayTarget hcop) :
    let pCentral : ℕ := (Finset.univ.filter (fun j : Fin (P * Q - 2) =>
      ArrayUnspecIndex.centralEdgePure j ∈ S_u)).card
    rewiredOutRowLeft hcop S_u S_s (Fin.last dP₀) +
      rewiredOutRowRight hcop S_u S_s (Fin.last dQ₀) +
      (pCentral : ZMod (P * Q)) = 0 := by
  have hc := congr_fun hsum .centralEdge
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, arrayTarget] at hc
  rw [← Finset.univ_inter S_u, ← Finset.sum_ite_mem, sum_arrayUnspecIndex] at hc
  rw [← Finset.univ_inter S_s, ← Finset.sum_ite_mem, sum_arraySpecIndex] at hc
  simp only [arrayUnspecSeq, arrayRewiredSpec, ite_eval, Pi.add_apply, Pi.neg_apply,
    Pi.single_apply, Pi.zero_apply, nsmul_zero, reduceCtorEq, eq_self, ite_true,
    ite_false, add_zero, zero_add, ite_self, Finset.sum_const_zero] at hc
  let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
  have hC : (∑ u : Fin (P * Q - 2), if ArrayUnspecIndex.centralEdgePure u ∈ S_u then (1 : ZMod (P * Q)) else 0) =
      ((Finset.univ.filter (fun j : Fin (P * Q - 2) =>
        ArrayUnspecIndex.centralEdgePure j ∈ S_u)).card : ZMod (P * Q)) := by
    simp [Finset.sum_boole]
  have hYL : (∑ t' : Fin (dP₀ + 1),
      if ArraySpecIndex.opYLeft t' ∈ S_s then
        (if (ArrayCoord.centralEdge : ArrayCoord (dP₀ + 1) (dQ₀ + 1)) = nextRowCoordLeft t' then 1 - e else 0)
      else 0) = (rewiredOpYIndLeft S_s (Fin.last dP₀) : ZMod (P * Q)) * (1 - e) := by
    rw [Finset.sum_eq_single (Fin.last dP₀)]
    · simp only [nextRowCoordLeft, Fin.lastCases_last, eq_self, ite_true]
      dsimp [rewiredOpYIndLeft]; split_ifs <;> simp
    · intro t' _ hne
      revert hne
      refine Fin.lastCases (fun h => absurd rfl h) (fun s₀ _ => ?_) t'
      simp [nextRowCoordLeft]
    · intro ht; exact absurd (Finset.mem_univ _) ht
  have hYR : (∑ t' : Fin (dQ₀ + 1),
      if ArraySpecIndex.opYRight t' ∈ S_s then
        (if (ArrayCoord.centralEdge : ArrayCoord (dP₀ + 1) (dQ₀ + 1)) = nextRowCoordRight t' then e else 0)
      else 0) = (rewiredOpYIndRight S_s (Fin.last dQ₀) : ZMod (P * Q)) * e := by
    rw [Finset.sum_eq_single (Fin.last dQ₀)]
    · simp only [nextRowCoordRight, Fin.lastCases_last, eq_self, ite_true]
      dsimp [rewiredOpYIndRight]; split_ifs <;> simp
    · intro t' _ hne
      revert hne
      refine Fin.lastCases (fun h => absurd rfl h) (fun s₀ _ => ?_) t'
      simp [nextRowCoordRight]
    · intro ht; exact absurd (Finset.mem_univ _) ht
  rw [hC, hYL, hYR] at hc
  have hnetL := (rewired_netL_collapse hcop S_u S_s .centralEdge).trans
    (rewired_netL_at_centralEdge hcop S_u S_s)
  have hnetR := (rewired_netR_collapse hcop S_u S_s .centralEdge).trans
    (rewired_netR_at_centralEdge hcop S_u S_s)
  dsimp [rewiredOutRowLeft, rewiredOutRowRight]
  linear_combination hc - hnetL - hnetR

private lemma rewired_left_or_at {P Q dP₀ dQ₀ : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (cExtra : ℕ)
    (hsum : (∑ u ∈ S_u, arrayUnspecSeq hcop u) + (∑ k ∈ S_s, arrayRewiredSpec hcop k) +
      cExtra • arrayRewiredSpec hcop .sharedAdd = arrayTarget hcop)
    (t : Fin (dP₀ + 1))
    (hact : rewiredEndIndLeft S_s t = 1 ∨
      rewiredInRowLeft hcop S_u S_s t = 1 - (crtIdempotentNat P Q hcop : ZMod (P * Q))) :
    rewiredOutRowLeft hcop S_u S_s t = 1 - (crtIdempotentNat P Q hcop : ZMod (P * Q)) := by
  have hc_le : rewiredEndIndLeft S_s t ≤ 1 := by dsimp [rewiredEndIndLeft]; split_ifs <;> omega
  have hx_le : rewiredOpXIndLeft S_s t ≤ 1 := by dsimp [rewiredOpXIndLeft]; split_ifs <;> omega
  have hy_le : rewiredOpYIndLeft S_s t ≤ 1 := by dsimp [rewiredOpYIndLeft]; split_ifs <;> omega
  have hpRow : (Finset.univ.filter (fun j : Fin (P * Q - 2) =>
      ArrayUnspecIndex.rowEdgeLeftPure t j ∈ S_u)).card ≤ P * Q - 2 :=
    (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
  have hpSide : (Finset.univ.filter (fun j : Fin (P * Q - 2) =>
      ArrayUnspecIndex.sideEdgeLeftPure t j ∈ S_u)).card ≤ P * Q - 2 :=
    (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
  exact leftArray_or_step hP hQ hcop hc_le hx_le hy_le hpRow hpSide
    (rewiredGateSetLeft S_u t) (rewiredInRowLeft hcop S_u S_s t)
    (rewired_gateLeft hcop S_u S_s cExtra hsum t)
    (rewired_rowEdgeLeft hcop S_u S_s cExtra hsum t)
    (rewired_sideEdgeLeft hcop S_u S_s cExtra hsum t)
    hact

private lemma rewired_right_or_at {P Q dP₀ dQ₀ : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (cExtra : ℕ)
    (hsum : (∑ u ∈ S_u, arrayUnspecSeq hcop u) + (∑ k ∈ S_s, arrayRewiredSpec hcop k) +
      cExtra • arrayRewiredSpec hcop .sharedAdd = arrayTarget hcop)
    (t : Fin (dQ₀ + 1))
    (hact : rewiredEndIndRight S_s t = 1 ∨
      rewiredInRowRight hcop S_u S_s t = (crtIdempotentNat P Q hcop : ZMod (P * Q))) :
    rewiredOutRowRight hcop S_u S_s t = (crtIdempotentNat P Q hcop : ZMod (P * Q)) := by
  have hc_le : rewiredEndIndRight S_s t ≤ 1 := by dsimp [rewiredEndIndRight]; split_ifs <;> omega
  have hx_le : rewiredOpXIndRight S_s t ≤ 1 := by dsimp [rewiredOpXIndRight]; split_ifs <;> omega
  have hy_le : rewiredOpYIndRight S_s t ≤ 1 := by dsimp [rewiredOpYIndRight]; split_ifs <;> omega
  have hpRow : (Finset.univ.filter (fun j : Fin (P * Q - 2) =>
      ArrayUnspecIndex.rowEdgeRightPure t j ∈ S_u)).card ≤ P * Q - 2 :=
    (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
  have hpSide : (Finset.univ.filter (fun j : Fin (P * Q - 2) =>
      ArrayUnspecIndex.sideEdgeRightPure t j ∈ S_u)).card ≤ P * Q - 2 :=
    (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
  exact rightArray_or_step hP hQ hcop hc_le hx_le hy_le hpRow hpSide
    (rewiredGateSetRight S_u t) (rewiredInRowRight hcop S_u S_s t)
    (rewired_gateRight hcop S_u S_s cExtra hsum t)
    (rewired_rowEdgeRight hcop S_u S_s cExtra hsum t)
    (rewired_sideEdgeRight hcop S_u S_s cExtra hsum t)
    hact

/-- Target omission of the CRT-rewired OR-propagation array `W'`, including when the multiplicity-exempt
shared addition term `.sharedAdd` appears with multiplicity two (`cExtra = 1`). -/
theorem arrayRewiredFull_omits_target {P Q dP₀ dQ₀ : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q)
    (S_u : Finset (ArrayUnspecIndex P Q (dP₀ + 1) (dQ₀ + 1)))
    (S_s : Finset (ArraySpecIndex (dP₀ + 1) (dQ₀ + 1)))
    (cExtra : ℕ)
    (hsum : (∑ u ∈ S_u, arrayUnspecSeq hcop u) + (∑ k ∈ S_s, arrayRewiredSpec hcop k) +
      cExtra • arrayRewiredSpec hcop .sharedAdd = arrayTarget hcop) :
    False := by
  have hn : 6 ≤ P * Q := six_le_mul_of_coprime hP hQ hcop
  let e : ZMod (P * Q) := (crtIdempotentNat P Q hcop : ZMod (P * Q))
  have houtL : rewiredOutRowLeft hcop S_u S_s (Fin.last dP₀) = 1 - e := by
    rcases rewired_triggerLeft hP hQ hcop S_u S_s cExtra hsum with hEZL | ⟨t_trig, ht_trig⟩
    · have hind : ∀ (i : ℕ) (hi : i < dP₀ + 1),
          rewiredOutRowLeft hcop S_u S_s ⟨i, hi⟩ = 1 - e := by
        intro i
        induction i with
        | zero =>
            intro hi
            have h0 : (⟨0, hi⟩ : Fin (dP₀ + 1)) = 0 := rfl
            rw [h0]
            refine rewired_left_or_at hP hQ hcop S_u S_s cExtra hsum 0 (Or.inr ?_)
            simp [rewiredInRowLeft, hEZL]
        | succ i ih =>
            intro hi
            have hsucc : (⟨i + 1, hi⟩ : Fin (dP₀ + 1)) = Fin.succ ⟨i, by omega⟩ := rfl
            rw [hsucc]
            refine rewired_left_or_at hP hQ hcop S_u S_s cExtra hsum _ (Or.inr ?_)
            simpa [rewiredInRowLeft] using ih (by omega)
      exact hind dP₀ (Nat.lt_succ_self dP₀)
    · have hind : ∀ (i : ℕ) (hi : i < dP₀ + 1), t_trig.val ≤ i →
          rewiredOutRowLeft hcop S_u S_s ⟨i, hi⟩ = 1 - e := by
        intro i
        induction i with
        | zero =>
            intro hi hle
            have ht0 : (⟨0, hi⟩ : Fin (dP₀ + 1)) = t_trig :=
              Fin.ext (Nat.eq_zero_of_le_zero hle).symm
            rw [ht0]
            refine rewired_left_or_at hP hQ hcop S_u S_s cExtra hsum t_trig (Or.inl ?_)
            simp [rewiredEndIndLeft, ht_trig]
        | succ i ih =>
            intro hi hle
            rcases Nat.eq_or_lt_of_le hle with heq | hlt
            · have hti : (⟨i + 1, hi⟩ : Fin (dP₀ + 1)) = t_trig := Fin.ext heq.symm
              rw [hti]
              refine rewired_left_or_at hP hQ hcop S_u S_s cExtra hsum t_trig (Or.inl ?_)
              simp [rewiredEndIndLeft, ht_trig]
            · have hsucc : (⟨i + 1, hi⟩ : Fin (dP₀ + 1)) = Fin.succ ⟨i, by omega⟩ := rfl
              rw [hsucc]
              refine rewired_left_or_at hP hQ hcop S_u S_s cExtra hsum _ (Or.inr ?_)
              simpa [rewiredInRowLeft] using ih (by omega) (by omega)
      exact hind dP₀ (Nat.lt_succ_self dP₀) (Nat.le_of_lt_succ t_trig.isLt)
  have houtR : rewiredOutRowRight hcop S_u S_s (Fin.last dQ₀) = e := by
    rcases rewired_triggerRight hP hQ hcop S_u S_s cExtra hsum with hEZR | ⟨t_trig, ht_trig⟩
    · have hind : ∀ (i : ℕ) (hi : i < dQ₀ + 1),
          rewiredOutRowRight hcop S_u S_s ⟨i, hi⟩ = e := by
        intro i
        induction i with
        | zero =>
            intro hi
            have h0 : (⟨0, hi⟩ : Fin (dQ₀ + 1)) = 0 := rfl
            rw [h0]
            refine rewired_right_or_at hP hQ hcop S_u S_s cExtra hsum 0 (Or.inr ?_)
            simp [rewiredInRowRight, hEZR]
        | succ i ih =>
            intro hi
            have hsucc : (⟨i + 1, hi⟩ : Fin (dQ₀ + 1)) = Fin.succ ⟨i, by omega⟩ := rfl
            rw [hsucc]
            refine rewired_right_or_at hP hQ hcop S_u S_s cExtra hsum _ (Or.inr ?_)
            simpa [rewiredInRowRight] using ih (by omega)
      exact hind dQ₀ (Nat.lt_succ_self dQ₀)
    · have hind : ∀ (i : ℕ) (hi : i < dQ₀ + 1), t_trig.val ≤ i →
          rewiredOutRowRight hcop S_u S_s ⟨i, hi⟩ = e := by
        intro i
        induction i with
        | zero =>
            intro hi hle
            have ht0 : (⟨0, hi⟩ : Fin (dQ₀ + 1)) = t_trig :=
              Fin.ext (Nat.eq_zero_of_le_zero hle).symm
            rw [ht0]
            refine rewired_right_or_at hP hQ hcop S_u S_s cExtra hsum t_trig (Or.inl ?_)
            simp [rewiredEndIndRight, ht_trig]
        | succ i ih =>
            intro hi hle
            rcases Nat.eq_or_lt_of_le hle with heq | hlt
            · have hti : (⟨i + 1, hi⟩ : Fin (dQ₀ + 1)) = t_trig := Fin.ext heq.symm
              rw [hti]
              refine rewired_right_or_at hP hQ hcop S_u S_s cExtra hsum t_trig (Or.inl ?_)
              simp [rewiredEndIndRight, ht_trig]
            · have hsucc : (⟨i + 1, hi⟩ : Fin (dQ₀ + 1)) = Fin.succ ⟨i, by omega⟩ := rfl
              rw [hsucc]
              refine rewired_right_or_at hP hQ hcop S_u S_s cExtra hsum _ (Or.inr ?_)
              simpa [rewiredInRowRight] using ih (by omega) (by omega)
      exact hind dQ₀ (Nat.lt_succ_self dQ₀) (Nat.le_of_lt_succ t_trig.isLt)
  have hcent := rewired_centralEdge hcop S_u S_s cExtra hsum
  dsimp only at hcent
  rw [houtL, houtR] at hcent
  let pCentral : ℕ := (Finset.univ.filter (fun j : Fin (P * Q - 2) =>
    ArrayUnspecIndex.centralEdgePure j ∈ S_u)).card
  have hp_le : pCentral ≤ P * Q - 2 :=
    (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
  have h1 : (1 : ZMod (P * Q)) + (pCentral : ZMod (P * Q)) = 0 := by
    linear_combination hcent
  exact one_add_natCast_ne_zero_of_le_sub_two (by omega) hp_le h1

theorem sharpenedRankThreshold_lt_prior (P Q : ℕ) (hP : 1 < P) (hQ : 1 < Q) :
    sharpenedRankThreshold P Q < 9 * (2 * (P * Q) + 1 - P - Q) := by
  have hP_le : P ≤ P * Q := Nat.le_mul_of_pos_right P (by omega)
  have hQ_le : Q ≤ P * Q := Nat.le_mul_of_pos_left Q (by omega)
  unfold sharpenedRankThreshold
  omega

/-- Existence of a basis-reserve gadget of step rank `sharpenedRankThreshold P Q - 1` for all
coprime `P, Q > 1`. -/
theorem exists_basisReserveGadget_sharpened_coprime {P Q : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q) :
    ∃ Pseq : IndexedSeq
      (HomocyclicGroup (P * Q) (sharpenedRankThreshold P Q - 1) × ZMod (P * Q))
      ((sharpenedRankThreshold P Q - 1) * (P * Q - 1) + 2),
      IsBasisReserveGadget Pseq := by
  have hn : 6 ≤ P * Q := six_le_mul_of_coprime hP hQ hcop
  have hP_lt : P < P * Q := by
    calc P = P * 1 := (mul_one P).symm
      _ < P * Q := Nat.mul_lt_mul_of_pos_left hQ (by omega)
  have hQ_lt : Q < P * Q := by
    calc Q = 1 * Q := (one_mul Q).symm
      _ < P * Q := Nat.mul_lt_mul_of_pos_right hP (by omega)
  let dP₀ : ℕ := P * Q - P - 1
  let dQ₀ : ℕ := P * Q - Q - 1
  have hdP : dP₀ + 1 = P * Q - P := by omega
  have hdQ : dQ₀ + 1 = P * Q - Q := by omega
  let s : ℕ := 3 * ((dP₀ + 1) + (dQ₀ + 1)) + 3
  let m : ℕ := 3 * ((dP₀ + 1) + (dQ₀ + 1)) + 1
  let uLen : ℕ := arrayUnspecLen P Q (dP₀ + 1) (dQ₀ + 1)
  have hlen : uLen + (m + 2) = s * (P * Q - 1) :=
    arrayUnspecLen_add_spec hP hQ hcop hdP hdQ
  let eC := arrayCoordFinEquiv (dP₀ + 1) (dQ₀ + 1)
  let eU := arrayUnspecFinEquiv P Q (dP₀ + 1) (dQ₀ + 1)
  let eS := arraySpecFinEquiv (dP₀ + 1) (dQ₀ + 1)
  let toHomo : (ArrayCoord (dP₀ + 1) (dQ₀ + 1) → ZMod (P * Q)) → HomocyclicGroup (P * Q) s :=
    fun v i => v (eC.symm i)
  have htoHomo_inj : Function.Injective toHomo := by
    intro u v huv
    ext c
    have h := congr_fun huv (eC c)
    simpa [toHomo] using h
  have htoHomo_add : ∀ u v, toHomo (u + v) = toHomo u + toHomo v := fun _ _ => rfl
  have htoHomo_zero : toHomo 0 = 0 := rfl
  have htoHomo_sum : ∀ {α : Type} (I : Finset α) (f : α → (ArrayCoord (dP₀ + 1) (dQ₀ + 1) → ZMod (P * Q))),
      toHomo (∑ a ∈ I, f a) = ∑ a ∈ I, toHomo (f a) := by
    intro α I f
    classical
    refine Finset.induction_on I htoHomo_zero fun a I' ha ih => ?_
    rw [Finset.sum_insert ha, htoHomo_add, ih, Finset.sum_insert ha]
  let Wunspec : IndexedSeq (HomocyclicGroup (P * Q) s) uLen :=
    fun i => toHomo (arrayUnspecSeq hcop (eU.symm i))
  let A : IndexedSeq (HomocyclicGroup (P * Q) s) (m + 2) :=
    fun j => toHomo (arrayRewiredSpec hcop (eS.symm j))
  let σ : Equiv.Perm (Fin (m + 2)) :=
    eS.symm.trans ((arrayPairingSigma dP₀ dQ₀).trans eS)
  let X : IndexedSeq (HomocyclicGroup (P * Q) s) (m + 2) :=
    fun j => projFirst P Q hcop (A j) + projSecond P Q hcop (A (σ j))
  have hX_eq : ∀ j : Fin (m + 2), X j = toHomo (arrayOrigSpec hcop (eS.symm j)) := by
    intro j
    ext idx
    have hσ : eS.symm (σ j) = arrayPairingSigma dP₀ dQ₀ (eS.symm j) := by
      simp [σ]
    simp [X, A, toHomo, arrayOrigSpec, projFirst, projSecond, hσ]
  let π : Equiv.Perm (Fin (m + 2)) := σ.symm
  have hrew_eq : ∀ j : Fin (m + 2), rewiredTerm hcop X π j = A j :=
    fun j => rewiredTerm_of_split hP hQ hcop A σ j
  have hrew_zero : rewiredTerm hcop X π 0 = toHomo (arrayRewiredSpec hcop .sharedAdd) := by
    rw [hrew_eq 0]
    have h0 : eS.symm 0 = .sharedAdd := rfl
    simp [A, h0]
  have hW : IsZeroSumFree (Fin.addCases Wunspec X) := by
    intro I hI hsum
    let IL : Finset (Fin uLen) := Finset.univ.filter (fun i => Fin.castAdd (m + 2) i ∈ I)
    let IR : Finset (Fin (m + 2)) := Finset.univ.filter (fun j => Fin.natAdd uLen j ∈ I)
    have hsplit := sum_fin_add_filter (Fin.addCases Wunspec X) I
    change subseqSum (Fin.addCases Wunspec X) I = _ at hsplit
    rw [hsum] at hsplit
    simp only [Fin.addCases_left, Fin.addCases_right] at hsplit
    let S_u := IL.map eU.symm.toEmbedding
    let S_s := IR.map eS.symm.toEmbedding
    have hcomb : (∑ u ∈ S_u, arrayUnspecSeq hcop u) + (∑ k ∈ S_s, arrayOrigSpec hcop k) = 0 := by
      apply htoHomo_inj
      rw [htoHomo_add, htoHomo_zero, htoHomo_sum, htoHomo_sum, Finset.sum_map, Finset.sum_map]
      have h1 : (∑ i ∈ IL, toHomo (arrayUnspecSeq hcop (eU.symm.toEmbedding i))) =
          ∑ i ∈ IL, Wunspec i := rfl
      have h2 : (∑ j ∈ IR, toHomo (arrayOrigSpec hcop (eS.symm.toEmbedding j))) =
          ∑ j ∈ IR, X j := Finset.sum_congr rfl fun j _ => (hX_eq j).symm
      rw [h1, h2]
      exact hsplit.symm
    have hempty := arrayOrigFull_zeroSumFree hP hQ hcop hdP hdQ S_u S_s hcomb
    rcases hI with ⟨x, hx⟩
    revert hx
    refine Fin.addCases (fun i hxi => ?_) (fun j hxj => ?_) x
    · have hmem : eU.symm i ∈ S_u :=
        Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩, rfl⟩
      rw [hempty.1] at hmem
      exact Finset.notMem_empty _ hmem
    · have hmem : eS.symm j ∈ S_s :=
        Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩, rfl⟩
      rw [hempty.2] at hmem
      exact Finset.notMem_empty _ hmem
  let tStar : HomocyclicGroup (P * Q) s := toHomo (arrayTarget hcop)
  have hOmit_aux : ∀ (J : Finset (Fin (uLen + (m + 2)))) (cExtra : ℕ),
      subseqSum (rewiredSeq hcop Wunspec X π) J +
        cExtra • rewiredTerm hcop X π 0 ≠ tStar := by
    intro J cExtra hEq
    let JL : Finset (Fin uLen) := Finset.univ.filter (fun i => Fin.castAdd (m + 2) i ∈ J)
    let JR : Finset (Fin (m + 2)) := Finset.univ.filter (fun j => Fin.natAdd uLen j ∈ J)
    have hsplit := sum_fin_add_filter (rewiredSeq hcop Wunspec X π) J
    change subseqSum (rewiredSeq hcop Wunspec X π) J = _ at hsplit
    simp only [rewiredSeq, Fin.addCases_left, Fin.addCases_right] at hsplit
    rw [hsplit, hrew_zero] at hEq
    let S_u := JL.map eU.symm.toEmbedding
    let S_s := JR.map eS.symm.toEmbedding
    have hcomb : (∑ u ∈ S_u, arrayUnspecSeq hcop u) + (∑ k ∈ S_s, arrayRewiredSpec hcop k) +
        cExtra • arrayRewiredSpec hcop .sharedAdd = arrayTarget hcop := by
      apply htoHomo_inj
      have htoHomo_nsmul : ∀ (k : ℕ) v, toHomo (k • v) = k • toHomo v := by
        intro k v; ext idx; simp [toHomo]
      rw [htoHomo_add, htoHomo_add, htoHomo_sum, htoHomo_sum, htoHomo_nsmul,
        Finset.sum_map, Finset.sum_map]
      have h1 : (∑ i ∈ JL, toHomo (arrayUnspecSeq hcop (eU.symm.toEmbedding i))) =
          ∑ i ∈ JL, Wunspec i := rfl
      have h2 : (∑ j ∈ JR, toHomo (arrayRewiredSpec hcop (eS.symm.toEmbedding j))) =
          ∑ j ∈ JR, rewiredTerm hcop X π j :=
        Finset.sum_congr rfl fun j _ => (hrew_eq j).symm
      rw [h1, h2]
      exact hEq
    exact arrayRewiredFull_omits_target hP hQ hcop S_u S_s cExtra hcomb
  have hOmit : ∀ J : Finset (Fin (uLen + (m + 2))),
      subseqSum (rewiredSeq hcop Wunspec X π) J ≠ tStar ∧
      subseqSum (rewiredSeq hcop Wunspec X π) J + rewiredTerm hcop X π 0 ≠ tStar := by
    intro J
    refine ⟨?_, ?_⟩
    · have h0 := hOmit_aux J 0
      simpa using h0
    · have h1 := hOmit_aux J 1
      simpa using h1
  have hex := exists_basisReserveGadget_multiplicityExemptRewiring
      hP hQ hcop Wunspec X hlen hW π tStar hOmit
  have hrk : s + 2 * m + 2 = sharpenedRankThreshold P Q - 1 := by
    unfold sharpenedRankThreshold
    omega
  rwa [hrk] at hex

/-- **Sharpened Composite Homocyclic Davenport Bound**:
For all coprime `P, Q > 1` and every rank `r ≥ 1`, `HomocyclicGroup (P * Q) r` admits a
zero-sumfree sequence of length `r * (P * Q - 1) + (r - 1) / (sharpenedRankThreshold P Q - 1)`. -/
theorem admitsZeroSumFree_sharpened_coprime {P Q r : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q) (hr : 1 ≤ r) :
    AdmitsZeroSumFreeOfLength (HomocyclicGroup (P * Q) r)
      (r * (P * Q - 1) + (r - 1) / (sharpenedRankThreshold P Q - 1)) := by
  have hn : 6 ≤ P * Q := six_le_mul_of_coprime hP hQ hcop
  have hP_le : P ≤ P * Q := Nat.le_mul_of_pos_right P (by omega)
  have hQ_le : Q ≤ P * Q := Nat.le_mul_of_pos_left Q (by omega)
  have hm : 1 ≤ sharpenedRankThreshold P Q - 1 := by
    unfold sharpenedRankThreshold; omega
  rcases exists_basisReserveGadget_sharpened_coprime hP hQ hcop with ⟨Pseq, hPseq⟩
  exact admitsZeroSumFree_of_basisReserveGadget (by omega) hm hPseq hr

/-- For all coprime `P, Q > 1` and every rank `r ≥ sharpenedRankThreshold P Q`, the
van Emde Boas–Kruyswijk equality `D(C_{P*Q}^r) = r * (P * Q - 1) + 1` fails. -/
theorem not_vanEmdeBoasKruyswijkAt_of_ge_sharpenedRankThreshold {P Q r : ℕ}
    (hP : 1 < P) (hQ : 1 < Q) (hcop : Nat.Coprime P Q)
    (hr : sharpenedRankThreshold P Q ≤ r) :
    ¬ VanEmdeBoasKruyswijkAt (P * Q) r := by
  have hn : 6 ≤ P * Q := six_le_mul_of_coprime hP hQ hcop
  have hP_le : P ≤ P * Q := Nat.le_mul_of_pos_right P (by omega)
  have hQ_le : Q ≤ P * Q := Nat.le_mul_of_pos_left Q (by omega)
  have hthresh : 2 ≤ sharpenedRankThreshold P Q := by
    unfold sharpenedRankThreshold; omega
  have hr1 : 1 ≤ r := by omega
  have hdiv : 1 ≤ (r - 1) / (sharpenedRankThreshold P Q - 1) :=
    Nat.div_pos (by omega) (by omega)
  have hadm := admitsZeroSumFree_mono
    (a := homocyclicClassicalBound (P * Q) r)
    (by unfold homocyclicClassicalBound; omega)
    (admitsZeroSumFree_sharpened_coprime hP hQ hcop hr1)
  intro hvebk
  rcases hadm with ⟨S, hS⟩
  exact hvebk.2 S hS

/-- **Complete Exponent Dichotomy for the van Emde Boas–Kruyswijk Conjecture**:
For every integer `n ≥ 2`, the equality `D(C_n^r) = r * (n - 1) + 1` holds across all positive
ranks `r ≥ 1` if and only if `n` is a prime power (`IsPrimePow n`). -/
theorem completeExponentDichotomy_vanEmdeBoasKruyswijk {n : ℕ} (hn : 2 ≤ n) :
    (∀ r : ℕ, 1 ≤ r → VanEmdeBoasKruyswijkAt n r) ↔ IsPrimePow n := by
  constructor
  · intro hall
    by_contra hnot
    rcases exists_coprime_factors_of_not_isPrimePow hn hnot with ⟨P, Q, hP, hQ, hcop, hPQ⟩
    subst hPQ
    have hn6 : 6 ≤ P * Q := six_le_mul_of_coprime hP hQ hcop
    have hP_le : P ≤ P * Q := Nat.le_mul_of_pos_right P (by omega)
    have hQ_le : Q ≤ P * Q := Nat.le_mul_of_pos_left Q (by omega)
    have hr_pos : 1 ≤ sharpenedRankThreshold P Q := by
      unfold sharpenedRankThreshold; omega
    exact not_vanEmdeBoasKruyswijkAt_of_ge_sharpenedRankThreshold hP hQ hcop (le_refl _)
      (hall (sharpenedRankThreshold P Q) hr_pos)
  · intro hpp r _
    exact vanEmdeBoasKruyswijkAt_isPrimePow hpp r

/-- **Global Refutation of the 1969 van Emde Boas–Kruyswijk Homocyclic Conjecture**. -/
theorem not_vanEmdeBoasKruyswijkConjecture : ¬ VanEmdeBoasKruyswijkConjecture := by
  intro hconj
  have hnot := not_vanEmdeBoasKruyswijkAt_of_ge_sharpenedRankThreshold
    (P := 2) (Q := 3) (r := sharpenedRankThreshold 2 3)
    (by decide) (by decide) (by decide) (le_refl _)
  exact hnot (hconj 6 (sharpenedRankThreshold 2 3) (by decide) (by decide))



/-! ## Section C: Odd-Double Star-Leaf Linear Rank Bound (`R_{2k} = 5k` for odd `k ≥ 3`) -/

/-- Structured index set of the `(4 * (2 * k - 1) - 1)`-element four-coordinate block `W` over
`(Fin 3 → ZMod (2 * k)) × ZMod (2 * k)`. -/
inductive StarBlockIndex (k : ℕ) : Type
  | allRowTerm
  | pureF (u : Fin (2 * k - 3))
  | rowPure (i : Fin 3) (u : Fin (k - 1))
  | rowShift (i : Fin 3) (u : Fin k)
  deriving DecidableEq

def starBlockSumEquiv (k : ℕ) :
    StarBlockIndex k ≃
      (Fin 1 ⊕ Fin (2 * k - 3)) ⊕ ((Fin 3 × Fin (k - 1)) ⊕ (Fin 3 × Fin k)) where
  toFun
    | .allRowTerm => .inl (.inl 0)
    | .pureF u => .inl (.inr u)
    | .rowPure i u => .inr (.inl (i, u))
    | .rowShift i u => .inr (.inr (i, u))
  invFun
    | .inl (.inl _) => .allRowTerm
    | .inl (.inr u) => .pureF u
    | .inr (.inl (i, u)) => .rowPure i u
    | .inr (.inr (i, u)) => .rowShift i u
  left_inv x := by cases x <;> rfl
  right_inv s := by
    rcases s with (a | u) | (⟨i, u⟩ | ⟨i, u⟩)
    · fin_cases a; rfl
    · rfl
    · rfl
    · rfl

instance instFintypeStarBlockIndex (k : ℕ) : Fintype (StarBlockIndex k) :=
  Fintype.ofEquiv _ (starBlockSumEquiv k).symm

def starBlockFinEquiv {k : ℕ} (hk : 3 ≤ k) :
    StarBlockIndex k ≃ Fin (4 * (2 * k - 1) - 1) :=
  let eL : Fin 1 ⊕ Fin (2 * k - 3) ≃ Fin (1 + (2 * k - 3)) := finSumFinEquiv
  let eR : (Fin 3 × Fin (k - 1)) ⊕ (Fin 3 × Fin k) ≃ Fin (3 * (k - 1) + 3 * k) :=
    (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
  (starBlockSumEquiv k).trans
    (((Equiv.sumCongr eL eR).trans finSumFinEquiv).trans (finCongr (by omega)))

theorem sum_starBlockIndex {M : Type*} [AddCommMonoid M] {k : ℕ}
    (f : StarBlockIndex k → M) :
    (∑ idx : StarBlockIndex k, f idx) =
      f .allRowTerm +
      (∑ u : Fin (2 * k - 3), f (.pureF u)) +
      (∑ i : Fin 3, ∑ u : Fin (k - 1), f (.rowPure i u)) +
      (∑ i : Fin 3, ∑ u : Fin k, f (.rowShift i u)) := by
  rw [← Equiv.sum_comp (starBlockSumEquiv k).symm]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_one,
    starBlockSumEquiv, Equiv.coe_fn_symm_mk]
  abel

/-- The `(4 * (2 * k - 1) - 1)`-element block sequence `W` over
`(Fin 3 → ZMod (2 * k)) × ZMod (2 * k)`. -/
def starBlockSeq (k : ℕ) :
    StarBlockIndex k → (Fin 3 → ZMod (2 * k)) × ZMod (2 * k)
  | .allRowTerm => (fun _ => 1, 1 - 3 * (k : ZMod (2 * k)))
  | .pureF _ => (0, 1)
  | .rowPure i _ => (Pi.single i 1, 0)
  | .rowShift i _ => (Pi.single i 1, 1)

private lemma natCast_eq_zero_of_lt_two_mul {k m : ℕ} (hk : 1 ≤ k) (hm : m < 2 * k)
    (h0 : (m : ZMod (2 * k)) = 0) : m = 0 := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have hdvd : (2 * k) ∣ m := (ZMod.natCast_eq_zero_iff m (2 * k)).mp h0
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · rfl
  · exfalso; have := Nat.le_of_dvd hpos hdvd; omega

private lemma sum_mem_eq_sum_ite {α : Type} [Fintype α] [DecidableEq α]
    {M : Type} [AddCommMonoid M] (S : Finset α) (g : α → M) :
    (∑ idx ∈ S, g idx) = ∑ idx : α, if idx ∈ S then g idx else 0 := by
  simp [Finset.sum_ite_mem]

private lemma starBlock_eval_sums {k : ℕ} (S : Finset (StarBlockIndex k)) :
    let z : ℕ := if StarBlockIndex.allRowTerm ∈ S then 1 else 0
    let p : ℕ := (Finset.univ.filter (fun u : Fin (2 * k - 3) => StarBlockIndex.pureF u ∈ S)).card
    let a : Fin 3 → ℕ := fun i =>
      (Finset.univ.filter (fun u : Fin (k - 1) => StarBlockIndex.rowPure i u ∈ S)).card
    let b : Fin 3 → ℕ := fun i =>
      (Finset.univ.filter (fun u : Fin k => StarBlockIndex.rowShift i u ∈ S)).card
    (∀ i : Fin 3, (∑ idx ∈ S, starBlockSeq k idx).1 i =
      ((z + (a i + b i) : ℕ) : ZMod (2 * k))) ∧
    (∑ idx ∈ S, starBlockSeq k idx).2 =
      (z : ZMod (2 * k)) * (1 - 3 * (k : ZMod (2 * k))) +
      ((b 0 + b 1 + b 2 + p : ℕ) : ZMod (2 * k)) := by
  have hfst : ∀ (T : Finset (StarBlockIndex k)),
      (∑ idx ∈ T, starBlockSeq k idx).1 = ∑ idx ∈ T, (starBlockSeq k idx).1 := by
    intro T; refine Finset.induction_on T (by simp) fun x T' hx ih => by simp [Finset.sum_insert hx, ih]
  have hsnd : ∀ (T : Finset (StarBlockIndex k)),
      (∑ idx ∈ T, starBlockSeq k idx).2 = ∑ idx ∈ T, (starBlockSeq k idx).2 := by
    intro T; refine Finset.induction_on T (by simp) fun x T' hx ih => by simp [Finset.sum_insert hx, ih]
  refine ⟨fun i => ?_, ?_⟩
  · rw [hfst, Finset.sum_apply, sum_mem_eq_sum_ite S (fun idx => (starBlockSeq k idx).1 i),
      sum_starBlockIndex]
    simp only [starBlockSeq, Pi.zero_apply, Pi.single_apply, ite_self,
      Finset.sum_const_zero, add_zero]
    have h1 : (∑ j : Fin 3, ∑ u : Fin (k - 1),
        if StarBlockIndex.rowPure j u ∈ S then (if i = j then (1 : ZMod (2 * k)) else 0) else 0) =
        ((Finset.univ.filter (fun u : Fin (k - 1) => StarBlockIndex.rowPure i u ∈ S)).card : ZMod (2 * k)) :=
      sum_sum_ite_eq_card _ i
    have h2 : (∑ j : Fin 3, ∑ u : Fin k,
        if StarBlockIndex.rowShift j u ∈ S then (if i = j then (1 : ZMod (2 * k)) else 0) else 0) =
        ((Finset.univ.filter (fun u : Fin k => StarBlockIndex.rowShift i u ∈ S)).card : ZMod (2 * k)) :=
      sum_sum_ite_eq_card _ i
    rw [h1, h2]
    push_cast
    split_ifs <;> simp [add_assoc]
  · rw [hsnd, sum_mem_eq_sum_ite S (fun idx => (starBlockSeq k idx).2), sum_starBlockIndex]
    simp only [starBlockSeq, ite_self, Finset.sum_const_zero, add_zero]
    have hp : (∑ u : Fin (2 * k - 3), if StarBlockIndex.pureF u ∈ S then (1 : ZMod (2 * k)) else 0) =
        ((Finset.univ.filter (fun u : Fin (2 * k - 3) => StarBlockIndex.pureF u ∈ S)).card : ZMod (2 * k)) := by
      simp [Finset.sum_boole]
    have hb : ∀ j : Fin 3, (∑ u : Fin k, if StarBlockIndex.rowShift j u ∈ S then (1 : ZMod (2 * k)) else 0) =
        ((Finset.univ.filter (fun u : Fin k => StarBlockIndex.rowShift j u ∈ S)).card : ZMod (2 * k)) :=
      fun j => by simp [Finset.sum_boole]
    rw [hp, Fin.sum_univ_three]
    rw [hb 0, hb 1, hb 2]
    push_cast
    split_ifs <;> ring

theorem starBlock_zeroSumFree {k : ℕ} (hk : 3 ≤ k) (S : Finset (StarBlockIndex k))
    (hsum : (∑ idx ∈ S, starBlockSeq k idx) = 0) : S = ∅ := by
  have heval := starBlock_eval_sums S
  let z : ℕ := if StarBlockIndex.allRowTerm ∈ S then 1 else 0
  let p : ℕ := (Finset.univ.filter (fun u : Fin (2 * k - 3) => StarBlockIndex.pureF u ∈ S)).card
  let a : Fin 3 → ℕ := fun i =>
    (Finset.univ.filter (fun u : Fin (k - 1) => StarBlockIndex.rowPure i u ∈ S)).card
  let b : Fin 3 → ℕ := fun i =>
    (Finset.univ.filter (fun u : Fin k => StarBlockIndex.rowShift i u ∈ S)).card
  have hp_le : p ≤ 2 * k - 3 := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
  have ha_le : ∀ i, a i ≤ k - 1 := fun i => (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
  have hb_le : ∀ i, b i ≤ k := fun i => (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
  have h1 : ∀ i : Fin 3, ((z + (a i + b i) : ℕ) : ZMod (2 * k)) = 0 := by
    intro i; have h := heval.1 i; rw [hsum] at h; exact h.symm
  have h2 : (z : ZMod (2 * k)) * (1 - 3 * (k : ZMod (2 * k))) +
      ((b 0 + b 1 + b 2 + p : ℕ) : ZMod (2 * k)) = 0 := by
    have h := heval.2; rw [hsum] at h; exact h.symm
  by_cases hz : StarBlockIndex.allRowTerm ∈ S
  · exfalso
    have hz1 : z = 1 := by simp [z, hz]
    have hab : ∀ i : Fin 3, b i = k := by
      intro i
      have hi := h1 i
      rw [hz1] at hi
      have hle_a := ha_le i
      have hle_b := hb_le i
      have : NeZero (2 * k) := ⟨by omega⟩
      have hdvd : (2 * k) ∣ (1 + (a i + b i)) := (ZMod.natCast_eq_zero_iff _ _).mp hi
      have hge : 2 * k ≤ 1 + (a i + b i) := Nat.le_of_dvd (by omega) hdvd
      omega
    rw [hz1, hab 0, hab 1, hab 2] at h2
    have h2' : ((1 + p : ℕ) : ZMod (2 * k)) = 0 := by
      push_cast at h2 ⊢
      linear_combination h2
    have h0 := natCast_eq_zero_of_lt_two_mul (by omega) (m := 1 + p) (by omega) h2'
    omega
  · have hz0 : z = 0 := by simp [z, hz]
    have hab0 : ∀ i : Fin 3, a i = 0 ∧ b i = 0 := by
      intro i
      have hi := h1 i
      rw [hz0, Nat.zero_add] at hi
      have hle_a := ha_le i
      have hle_b := hb_le i
      have h0 := natCast_eq_zero_of_lt_two_mul (by omega) (m := a i + b i) (by omega) hi
      omega
    rw [hz0, (hab0 0).2, (hab0 1).2, (hab0 2).2] at h2
    have hp0_cast : (p : ZMod (2 * k)) = 0 := by simpa using h2
    have hp0 : p = 0 := natCast_eq_zero_of_lt_two_mul (by omega) (by omega) hp0_cast
    refine Finset.eq_empty_iff_forall_notMem.mpr fun idx hidx => ?_
    cases idx with
    | allRowTerm => exact hz hidx
    | pureF u =>
        have hmem : u ∈ Finset.univ.filter (fun u : Fin (2 * k - 3) => StarBlockIndex.pureF u ∈ S) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, hidx⟩
        have := Finset.card_pos.mpr ⟨u, hmem⟩
        omega
    | rowPure i u =>
        have hmem : u ∈ Finset.univ.filter (fun u : Fin (k - 1) => StarBlockIndex.rowPure i u ∈ S) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, hidx⟩
        have hpos : 0 < a i := Finset.card_pos.mpr ⟨u, hmem⟩
        have := (hab0 i).1
        omega
    | rowShift i u =>
        have hmem : u ∈ Finset.univ.filter (fun u : Fin k => StarBlockIndex.rowShift i u ∈ S) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, hidx⟩
        have hpos : 0 < b i := Finset.card_pos.mpr ⟨u, hmem⟩
        have := (hab0 i).2
        omega

private lemma exists_third_fin_three (i j : Fin 3) (hij : i ≠ j) :
    ∃ l : Fin 3, l ≠ i ∧ l ≠ j ∧ ∀ b : Fin 3 → ℕ, b 0 + b 1 + b 2 = b i + b j + b l := by
  have h0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have h1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨2, by decide, by decide, fun b => by simp only [h0, h1]⟩
  · exact ⟨1, by decide, by decide, fun b => by simp only [h0, h2]; omega⟩
  · exact ⟨2, by decide, by decide, fun b => by simp only [h1, h0]; omega⟩
  · exact absurd rfl hij
  · exact ⟨0, by decide, by decide, fun b => by simp only [h1, h2]; omega⟩
  · exact ⟨1, by decide, by decide, fun b => by simp only [h2, h0]; omega⟩
  · exact ⟨0, by decide, by decide, fun b => by simp only [h2, h1]; omega⟩
  · exact absurd rfl hij

private lemma two_mul_cast_eq_zero (k : ℕ) :
    (2 : ZMod (2 * k)) * (k : ZMod (2 * k)) = 0 := by
  have h : ((2 * k : ℕ) : ZMod (2 * k)) = 0 := ZMod.natCast_self (2 * k)
  push_cast at h
  exact h

theorem starBlock_omits_pairDiff {k : ℕ} (hk : 3 ≤ k) {i j : Fin 3} (hij : i ≠ j)
    (S : Finset (StarBlockIndex k)) :
    (∑ idx ∈ S, starBlockSeq k idx) ≠
      (Pi.single i 1 - Pi.single j 1, ((k - 1 : ℕ) : ZMod (2 * k))) := by
  intro hsum
  have : NeZero (2 * k) := ⟨by omega⟩
  rcases exists_third_fin_three i j hij with ⟨l, hli, hlj, hperm⟩
  have heval := starBlock_eval_sums S
  let z : ℕ := if StarBlockIndex.allRowTerm ∈ S then 1 else 0
  let p : ℕ := (Finset.univ.filter (fun u : Fin (2 * k - 3) => StarBlockIndex.pureF u ∈ S)).card
  let a : Fin 3 → ℕ := fun r =>
    (Finset.univ.filter (fun u : Fin (k - 1) => StarBlockIndex.rowPure r u ∈ S)).card
  let b : Fin 3 → ℕ := fun r =>
    (Finset.univ.filter (fun u : Fin k => StarBlockIndex.rowShift r u ∈ S)).card
  have hp_le : p ≤ 2 * k - 3 := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
  have ha_le : ∀ r, a r ≤ k - 1 := fun r => (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
  have hb_le : ∀ r, b r ≤ k := fun r => (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
  have hi_eq : ((z + (a i + b i) : ℕ) : ZMod (2 * k)) = 1 := by
    have h := heval.1 i; rw [hsum] at h; rw [← h]; simp [hij]
  have hj_eq : ((z + (a j + b j) : ℕ) : ZMod (2 * k)) = -1 := by
    have h := heval.1 j; rw [hsum] at h; rw [← h]; simp [hij.symm]
  have hl_eq : ((z + (a l + b l) : ℕ) : ZMod (2 * k)) = 0 := by
    have h := heval.1 l; rw [hsum] at h; rw [← h]; simp [hli, hlj]
  have h2 : (z : ZMod (2 * k)) * (1 - 3 * (k : ZMod (2 * k))) +
      ((b i + b j + b l + p : ℕ) : ZMod (2 * k)) = ((k - 1 : ℕ) : ZMod (2 * k)) := by
    have h := heval.2; rw [hsum, hperm b] at h; exact h.symm
  have h2k := two_mul_cast_eq_zero k
  have hk1_cast : ((k - 1 : ℕ) : ZMod (2 * k)) = (k : ZMod (2 * k)) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  by_cases hz : StarBlockIndex.allRowTerm ∈ S
  · have hz1 : z = 1 := by simp [z, hz]
    have hbi : b i = 0 := by
      have h : ((a i + b i : ℕ) : ZMod (2 * k)) = 0 := by
        rw [hz1] at hi_eq; push_cast at hi_eq ⊢; linear_combination hi_eq
      have := ha_le i; have := hb_le i
      have h0 := natCast_eq_zero_of_lt_two_mul (by omega) (by omega) h
      omega
    have hbj : k - 1 ≤ b j := by
      have h : ((a j + b j + 2 : ℕ) : ZMod (2 * k)) = 0 := by
        rw [hz1] at hj_eq; push_cast at hj_eq ⊢; linear_combination hj_eq
      have := ha_le j; have := hb_le j
      have hdvd : (2 * k) ∣ (a j + b j + 2) := (ZMod.natCast_eq_zero_iff _ _).mp h
      have hge : 2 * k ≤ a j + b j + 2 := Nat.le_of_dvd (by omega) hdvd
      omega
    have hbl : b l = k := by
      rw [hz1] at hl_eq
      have := ha_le l; have := hb_le l
      have hdvd : (2 * k) ∣ (1 + (a l + b l)) := (ZMod.natCast_eq_zero_iff _ _).mp hl_eq
      have hge : 2 * k ≤ 1 + (a l + b l) := Nat.le_of_dvd (by omega) hdvd
      omega
    have hbj_le := hb_le j
    rw [hz1, hbi, hbl, hk1_cast] at h2
    let d : ℕ := b j + 2 + p - k
    have hd_cast : (d : ZMod (2 * k)) = 0 := by
      dsimp [d]
      rw [Nat.cast_sub (by omega : k ≤ b j + 2 + p)]
      push_cast at h2 ⊢
      linear_combination h2 + h2k
    have hd0 := natCast_eq_zero_of_lt_two_mul (by omega) (m := d) (by omega) hd_cast
    omega
  · have hz0 : z = 0 := by simp [z, hz]
    have hbi : b i ≤ 1 := by
      have h : a i + b i ≤ 1 := by
        by_cases h0 : a i + b i = 0
        · omega
        · have hsub : (((a i + b i) - 1 : ℕ) : ZMod (2 * k)) = 0 := by
            rw [Nat.cast_sub (by omega : 1 ≤ a i + b i), Nat.cast_one]
            rw [hz0, Nat.zero_add] at hi_eq
            linear_combination hi_eq
          have := ha_le i; have := hb_le i
          have := natCast_eq_zero_of_lt_two_mul (by omega) (m := (a i + b i) - 1) (by omega) hsub
          omega
      omega
    have hbj : b j = k := by
      have h : ((a j + b j + 1 : ℕ) : ZMod (2 * k)) = 0 := by
        rw [hz0, Nat.zero_add] at hj_eq; push_cast at hj_eq ⊢; linear_combination hj_eq
      have := ha_le j; have := hb_le j
      have hdvd : (2 * k) ∣ (a j + b j + 1) := (ZMod.natCast_eq_zero_iff _ _).mp h
      have hge : 2 * k ≤ a j + b j + 1 := Nat.le_of_dvd (by omega) hdvd
      omega
    have hbl : b l = 0 := by
      rw [hz0, Nat.zero_add] at hl_eq
      have := ha_le l; have := hb_le l
      have h0 := natCast_eq_zero_of_lt_two_mul (by omega) (by omega) hl_eq
      omega
    rw [hz0, hbj, hbl, hk1_cast] at h2
    let d : ℕ := b i + 1 + p
    have hd_cast : (d : ZMod (2 * k)) = 0 := by
      dsimp [d]
      push_cast at h2 ⊢
      linear_combination h2
    have hd0 := natCast_eq_zero_of_lt_two_mul (by omega) (m := d) (by omega) hd_cast
    omega

/-- Distinguished block vectors `c, a, d` for odd `k = 2 * (m₀ + 1) + 1`, satisfying
`-(c + a) = H_{0,1}`, `-(c + d) = H_{1,2}`, `-(a + d) = H_{0,2}`. -/
def starBlockCenterVec (m₀ : ℕ) :
    (Fin 3 → ZMod (2 * (2 * (m₀ + 1) + 1))) × ZMod (2 * (2 * (m₀ + 1) + 1)) :=
  (0, -((m₀ + 1 : ℕ) : ZMod (2 * (2 * (m₀ + 1) + 1))))

def starBlockLeafAVec (m₀ : ℕ) :
    (Fin 3 → ZMod (2 * (2 * (m₀ + 1) + 1))) × ZMod (2 * (2 * (m₀ + 1) + 1)) :=
  (Pi.single 1 1 - Pi.single 0 1, -((m₀ + 1 : ℕ) : ZMod (2 * (2 * (m₀ + 1) + 1))))

def starBlockLeafDVec (m₀ : ℕ) :
    (Fin 3 → ZMod (2 * (2 * (m₀ + 1) + 1))) × ZMod (2 * (2 * (m₀ + 1) + 1)) :=
  (Pi.single 2 1 - Pi.single 1 1, -((m₀ + 1 : ℕ) : ZMod (2 * (2 * (m₀ + 1) + 1))))

theorem starBlock_selection_ne_two (m₀ : ℕ)
    (S : Finset (StarBlockIndex (2 * (m₀ + 1) + 1)))
    {x ba bd : ℕ} (hx : x ≤ 1) (hba : ba ≤ 1) (hbd : bd ≤ 1)
    (hsum : (∑ idx ∈ S, starBlockSeq (2 * (m₀ + 1) + 1) idx) +
      (x • starBlockCenterVec m₀ + ba • starBlockLeafAVec m₀ + bd • starBlockLeafDVec m₀) = 0) :
    x + (ba + bd) ≠ 2 := by
  let k : ℕ := 2 * (m₀ + 1) + 1
  have hk : 3 ≤ k := by dsimp [k]; omega
  have hs2 : ((k - 1 : ℕ) : ZMod (2 * k)) = 2 * ((m₀ + 1 : ℕ) : ZMod (2 * k)) := by
    have hnat : k - 1 = 2 * (m₀ + 1) := rfl
    rw [hnat, Nat.cast_mul, Nat.cast_ofNat]
  intro htwo
  have hEq : (∑ idx ∈ S, starBlockSeq k idx) =
      -(x • starBlockCenterVec m₀ + ba • starBlockLeafAVec m₀ + bd • starBlockLeafDVec m₀) :=
    eq_neg_of_add_eq_zero_left hsum
  interval_cases x <;> interval_cases ba <;> interval_cases bd
  · omega
  · omega
  · omega
  · apply starBlock_omits_pairDiff hk (i := 0) (j := 2) (by decide) S
    rw [hEq]
    refine Prod.ext (funext fun r => ?_) ?_
    · dsimp only [starBlockCenterVec, starBlockLeafAVec, starBlockLeafDVec]
      simp only [zero_smul, one_smul, zero_add, Prod.fst_neg, Prod.fst_add,
        Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      ring
    · dsimp only [starBlockCenterVec, starBlockLeafAVec, starBlockLeafDVec]
      simp only [zero_smul, one_smul, zero_add, Prod.snd_neg, Prod.snd_add, hs2]
      ring
  · omega
  · apply starBlock_omits_pairDiff hk (i := 1) (j := 2) (by decide) S
    rw [hEq]
    refine Prod.ext (funext fun r => ?_) ?_
    · dsimp only [starBlockCenterVec, starBlockLeafAVec, starBlockLeafDVec]
      simp only [zero_smul, one_smul, add_zero, Prod.fst_neg, Prod.fst_add,
        zero_add, Pi.sub_apply, Pi.neg_apply]
      ring
    · dsimp only [starBlockCenterVec, starBlockLeafAVec, starBlockLeafDVec]
      simp only [zero_smul, one_smul, add_zero, Prod.snd_neg, Prod.snd_add, hs2]
      ring
  · apply starBlock_omits_pairDiff hk (i := 0) (j := 1) (by decide) S
    rw [hEq]
    refine Prod.ext (funext fun r => ?_) ?_
    · dsimp only [starBlockCenterVec, starBlockLeafAVec, starBlockLeafDVec]
      simp only [zero_smul, one_smul, add_zero, Prod.fst_neg, Prod.fst_add,
        zero_add, Pi.sub_apply, Pi.neg_apply]
      ring
    · dsimp only [starBlockCenterVec, starBlockLeafAVec, starBlockLeafDVec]
      simp only [zero_smul, one_smul, add_zero, Prod.snd_neg, Prod.snd_add, hs2]
      ring
  · omega


/-- Odd factor `k = 2 * (m₀ + 1) + 1 ≥ 3` of the even exponent `n = 2 * k`. -/
abbrev oddDoubleK (m₀ : ℕ) : ℕ :=
  2 * (m₀ + 1) + 1

/-- Even exponent `n = 2 * k = 4 * m₀ + 6` (`n ≡ 2 (mod 4)`, `n ≥ 6`). -/
abbrev oddDoubleN (m₀ : ℕ) : ℕ :=
  2 * oddDoubleK m₀

/-- Count `q = 2 * m₀ + 1` of non-reserved star coordinates (`q + 1 = k - 1`, `(q + 1) + 1 = k`). -/
abbrev oddDoubleQ (m₀ : ℕ) : ℕ :=
  2 * m₀ + 1

/-- Star-leaf parameter `v = m₀ + 2 ∈ ZMod (2 * k)`, satisfying `k + 2 * v = 2 * k + 1 ≡ 1`. -/
def starParamV (m₀ : ℕ) : ZMod (oddDoubleN m₀) :=
  ((m₀ + 2 : ℕ) : ZMod (oddDoubleN m₀))

/-- Structured ambient group `C_n × (C_n^4)^k × C_n^{k-1}` of total rank `5 * k` for the Star-Leaf
construction at `n = 2 * k`, `k = 2 * (m₀ + 1) + 1`. -/
abbrev StarAmbient (m₀ : ℕ) : Type :=
  ZMod (oddDoubleN m₀) ×
    (Fin ((oddDoubleQ m₀ + 1) + 1) →
      (Fin 3 → ZMod (oddDoubleN m₀)) × ZMod (oddDoubleN m₀)) ×
    (Fin (oddDoubleQ m₀ + 1) → ZMod (oddDoubleN m₀))

/-- Full index set of the `(5 * k) * (2 * k - 1) + 1`-element zero-sumfree Star-Leaf sequence
over `StarAmbient m₀`. -/
inductive StarFullIndex (m₀ : ℕ) : Type
  | blockTerm (b : Fin ((oddDoubleQ m₀ + 1) + 1)) (idx : StarBlockIndex (oddDoubleK m₀))
  | centerTerm
  | starLeafA (j : Fin (oddDoubleQ m₀ + 1))
  | starLeafD (j : Fin (oddDoubleQ m₀ + 1))
  | starLeafV (j : Fin (oddDoubleQ m₀ + 1)) (t : Fin 2)
  | lastLeafA
  | lastLeafD
  | starPure (j : Fin (oddDoubleQ m₀ + 1)) (r : Fin (oddDoubleN m₀ - 2))
  deriving DecidableEq

def starFullSumEquiv (m₀ : ℕ) :
    StarFullIndex m₀ ≃
      ((Fin ((oddDoubleQ m₀ + 1) + 1) × StarBlockIndex (oddDoubleK m₀)) ⊕ Fin 1) ⊕
      (((Fin (oddDoubleQ m₀ + 1) ⊕ Fin (oddDoubleQ m₀ + 1)) ⊕
          (Fin (oddDoubleQ m₀ + 1) × Fin 2)) ⊕
        ((Fin 1 ⊕ Fin 1) ⊕ (Fin (oddDoubleQ m₀ + 1) × Fin (oddDoubleN m₀ - 2)))) where
  toFun
    | .blockTerm b idx => .inl (.inl (b, idx))
    | .centerTerm => .inl (.inr 0)
    | .starLeafA j => .inr (.inl (.inl (.inl j)))
    | .starLeafD j => .inr (.inl (.inl (.inr j)))
    | .starLeafV j t => .inr (.inl (.inr (j, t)))
    | .lastLeafA => .inr (.inr (.inl (.inl 0)))
    | .lastLeafD => .inr (.inr (.inl (.inr 0)))
    | .starPure j r => .inr (.inr (.inr (j, r)))
  invFun
    | .inl (.inl (b, idx)) => .blockTerm b idx
    | .inl (.inr _) => .centerTerm
    | .inr (.inl (.inl (.inl j))) => .starLeafA j
    | .inr (.inl (.inl (.inr j))) => .starLeafD j
    | .inr (.inl (.inr (j, t))) => .starLeafV j t
    | .inr (.inr (.inl (.inl _))) => .lastLeafA
    | .inr (.inr (.inl (.inr _))) => .lastLeafD
    | .inr (.inr (.inr (j, r))) => .starPure j r
  left_inv x := by cases x <;> rfl
  right_inv s := by
    rcases s with (⟨b, idx⟩ | a) | (((j | j) | ⟨j, t⟩) | ((a | a) | ⟨j, r⟩))
    · rfl
    · fin_cases a; rfl
    · rfl
    · rfl
    · rfl
    · fin_cases a; rfl
    · fin_cases a; rfl
    · rfl

instance instFintypeStarFullIndex (m₀ : ℕ) : Fintype (StarFullIndex m₀) :=
  Fintype.ofEquiv _ (starFullSumEquiv m₀).symm

theorem sum_starFullIndex {M : Type*} [AddCommMonoid M] {m₀ : ℕ}
    (f : StarFullIndex m₀ → M) :
    (∑ x : StarFullIndex m₀, f x) =
      (∑ b : Fin ((oddDoubleQ m₀ + 1) + 1), ∑ idx : StarBlockIndex (oddDoubleK m₀),
        f (.blockTerm b idx)) +
      f .centerTerm +
      (∑ j : Fin (oddDoubleQ m₀ + 1), f (.starLeafA j)) +
      (∑ j : Fin (oddDoubleQ m₀ + 1), f (.starLeafD j)) +
      (∑ j : Fin (oddDoubleQ m₀ + 1), ∑ t : Fin 2, f (.starLeafV j t)) +
      f .lastLeafA +
      f .lastLeafD +
      (∑ j : Fin (oddDoubleQ m₀ + 1), ∑ r : Fin (oddDoubleN m₀ - 2), f (.starPure j r)) := by
  rw [← Equiv.sum_comp (starFullSumEquiv m₀).symm]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_one,
    starFullSumEquiv, Equiv.coe_fn_symm_mk]
  abel

/-- The full Star-Leaf sequence over `StarAmbient m₀`. -/
def starFullSeq (m₀ : ℕ) : StarFullIndex m₀ → StarAmbient m₀
  | .blockTerm b idx =>
      (0, Pi.single b (starBlockSeq (oddDoubleK m₀) idx), 0)
  | .centerTerm =>
      (1, fun _ => starBlockCenterVec m₀, fun _ => 1 - starParamV m₀)
  | .starLeafA j =>
      (1, Pi.single j.castSucc (starBlockLeafAVec m₀),
        Pi.single j (oddDoubleK m₀ : ZMod (oddDoubleN m₀)))
  | .starLeafD j =>
      (1, Pi.single j.castSucc (starBlockLeafDVec m₀),
        Pi.single j (oddDoubleK m₀ : ZMod (oddDoubleN m₀)))
  | .starLeafV j _ =>
      (1, 0, Pi.single j (starParamV m₀))
  | .lastLeafA =>
      (1, Pi.single (Fin.last (oddDoubleQ m₀ + 1)) (starBlockLeafAVec m₀), 0)
  | .lastLeafD =>
      (1, Pi.single (Fin.last (oddDoubleQ m₀ + 1)) (starBlockLeafDVec m₀), 0)
  | .starPure j _ =>
      (0, 0, Pi.single j 1)

private lemma sum_pi_single_eval {α : Type*} [Fintype α] [DecidableEq α]
    {M : Type*} [AddCommMonoid M] (p : α → Prop) [DecidablePred p]
    (g : α → M) (a₀ : α) :
    (∑ a : α, if p a then (Pi.single a (g a) : α → M) a₀ else 0) =
      if p a₀ then g a₀ else 0 := by
  have h : ∀ a : α, (if p a then (Pi.single a (g a) : α → M) a₀ else (0 : M)) =
      if a = a₀ then (if p a then g a else 0) else 0 := by
    intro a
    by_cases hpa : p a <;> by_cases ha : a = a₀
    · subst ha; simp [hpa]
    · simp [hpa, ha]
    · subst ha; simp [hpa]
    · simp [hpa]
  simp_rw [h]
  simp

private lemma sum_castSucc_pi_single_eval {r : ℕ}
    {M : Type*} [AddCommMonoid M] (p : Fin r → Prop) [DecidablePred p]
    (v : M) (j : Fin r) :
    (∑ j' : Fin r, if p j' then (Pi.single j'.castSucc v : Fin (r + 1) → M) j.castSucc else 0) =
      if p j then v else 0 := by
  have h : ∀ j' : Fin r,
      (if p j' then (Pi.single j'.castSucc v : Fin (r + 1) → M) j.castSucc else (0 : M)) =
        if j' = j then (if p j' then v else 0) else 0 := by
    intro j'
    by_cases hpj : p j' <;> by_cases hj : j' = j
    · subst hj; simp [hpj]
    · simp [hpj, hj]
    · subst hj; simp [hpj]
    · simp [hpj]
  simp_rw [h]
  simp

private lemma sum_double_pi_single_eval {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    {M : Type*} [AddCommMonoid M] (p : α → β → Prop) [∀ a, DecidablePred (p a)]
    (g : α → β → M) (a₀ : α) :
    (∑ a : α, ∑ b : β, if p a b then (Pi.single a (g a b) : α → M) a₀ else 0) =
      ∑ b ∈ Finset.univ.filter (p a₀), g a₀ b := by
  have h : ∀ a : α,
      (∑ b : β, if p a b then (Pi.single a (g a b) : α → M) a₀ else (0 : M)) =
        if a = a₀ then (∑ b : β, if p a b then g a b else 0) else 0 := by
    intro a
    by_cases ha : a = a₀
    · subst ha; simp
    · have hzero : ∀ b : β,
          (if p a b then (Pi.single a (g a b) : α → M) a₀ else (0 : M)) = 0 := by
        intro b
        by_cases hp : p a b
        · simp [hp, Pi.single_eq_of_ne (Ne.symm ha)]
        · simp [hp]
      simp_rw [hzero]
      simp [ha]
  simp_rw [h]
  simp [Finset.sum_filter]

private lemma starFull_eval_sums {m₀ : ℕ} (S : Finset (StarFullIndex m₀)) :
    let x : ℕ := if StarFullIndex.centerTerm ∈ S then 1 else 0
    let ba : Fin (oddDoubleQ m₀ + 1) → ℕ :=
      fun j => if StarFullIndex.starLeafA j ∈ S then 1 else 0
    let bd : Fin (oddDoubleQ m₀ + 1) → ℕ :=
      fun j => if StarFullIndex.starLeafD j ∈ S then 1 else 0
    let cv : Fin (oddDoubleQ m₀ + 1) → ℕ := fun j =>
      (Finset.univ.filter (fun t : Fin 2 => StarFullIndex.starLeafV j t ∈ S)).card
    let baLast : ℕ := if StarFullIndex.lastLeafA ∈ S then 1 else 0
    let bdLast : ℕ := if StarFullIndex.lastLeafD ∈ S then 1 else 0
    let p : Fin (oddDoubleQ m₀ + 1) → ℕ := fun j =>
      (Finset.univ.filter (fun r : Fin (oddDoubleN m₀ - 2) => StarFullIndex.starPure j r ∈ S)).card
    let Sb : Fin ((oddDoubleQ m₀ + 1) + 1) → Finset (StarBlockIndex (oddDoubleK m₀)) :=
      fun b => Finset.univ.filter (fun idx => StarFullIndex.blockTerm b idx ∈ S)
    ((∑ idx ∈ S, starFullSeq m₀ idx).1 =
      ((x + (∑ j : Fin (oddDoubleQ m₀ + 1), ((ba j + bd j) + cv j)) + (baLast + bdLast) : ℕ) :
        ZMod (oddDoubleN m₀))) ∧
    (∀ j : Fin (oddDoubleQ m₀ + 1),
      (∑ idx ∈ S, starFullSeq m₀ idx).2.1 j.castSucc =
        (∑ idx ∈ Sb j.castSucc, starBlockSeq (oddDoubleK m₀) idx) +
          (x • starBlockCenterVec m₀ + ba j • starBlockLeafAVec m₀ +
            bd j • starBlockLeafDVec m₀)) ∧
    ((∑ idx ∈ S, starFullSeq m₀ idx).2.1 (Fin.last (oddDoubleQ m₀ + 1)) =
      (∑ idx ∈ Sb (Fin.last (oddDoubleQ m₀ + 1)), starBlockSeq (oddDoubleK m₀) idx) +
        (x • starBlockCenterVec m₀ + baLast • starBlockLeafAVec m₀ +
          bdLast • starBlockLeafDVec m₀)) ∧
    (∀ j : Fin (oddDoubleQ m₀ + 1),
      (∑ idx ∈ S, starFullSeq m₀ idx).2.2 j =
        (x : ZMod (oddDoubleN m₀)) * (1 - starParamV m₀) +
        ((ba j + bd j : ℕ) : ZMod (oddDoubleN m₀)) *
          (oddDoubleK m₀ : ZMod (oddDoubleN m₀)) +
        (cv j : ZMod (oddDoubleN m₀)) * starParamV m₀ +
        (p j : ZMod (oddDoubleN m₀))) := by
  have h1 : ∀ (T : Finset (StarFullIndex m₀)),
      (∑ idx ∈ T, starFullSeq m₀ idx).1 = ∑ idx ∈ T, (starFullSeq m₀ idx).1 :=
    fun T => Finset.induction_on T (by simp) fun y T' hy ih => by simp [Finset.sum_insert hy, ih]
  have h21 : ∀ (T : Finset (StarFullIndex m₀)),
      (∑ idx ∈ T, starFullSeq m₀ idx).2.1 = ∑ idx ∈ T, (starFullSeq m₀ idx).2.1 :=
    fun T => Finset.induction_on T (by simp) fun y T' hy ih => by simp [Finset.sum_insert hy, ih]
  have h22 : ∀ (T : Finset (StarFullIndex m₀)),
      (∑ idx ∈ T, starFullSeq m₀ idx).2.2 = ∑ idx ∈ T, (starFullSeq m₀ idx).2.2 :=
    fun T => Finset.induction_on T (by simp) fun y T' hy ih => by simp [Finset.sum_insert hy, ih]
  have hite_cast : ∀ (cond : Prop) [Decidable cond],
      (if cond then (1 : ZMod (oddDoubleN m₀)) else 0) =
        (((if cond then (1 : ℕ) else 0) : ℕ) : ZMod (oddDoubleN m₀)) := by
    intro cond _; split_ifs <;> simp
  have hite_smul : ∀ (cond : Prop) [Decidable cond]
      (v : (Fin 3 → ZMod (oddDoubleN m₀)) × ZMod (oddDoubleN m₀)),
      (if cond then v else 0) = (if cond then (1 : ℕ) else 0) • v := by
    intro cond _ v; split_ifs <;> simp
  refine ⟨?_, fun j => ?_, ?_, fun j => ?_⟩
  · rw [h1, sum_mem_eq_sum_ite S (fun idx => (starFullSeq m₀ idx).1), sum_starFullIndex]
    simp only [starFullSeq, ite_self, Finset.sum_const_zero, zero_add, add_zero]
    have hA : (∑ j : Fin (oddDoubleQ m₀ + 1),
        if StarFullIndex.starLeafA j ∈ S then (1 : ZMod (oddDoubleN m₀)) else 0) =
        ∑ j : Fin (oddDoubleQ m₀ + 1),
          (((if StarFullIndex.starLeafA j ∈ S then (1 : ℕ) else 0) : ℕ) : ZMod (oddDoubleN m₀)) :=
      Finset.sum_congr rfl fun j _ => hite_cast _
    have hD : (∑ j : Fin (oddDoubleQ m₀ + 1),
        if StarFullIndex.starLeafD j ∈ S then (1 : ZMod (oddDoubleN m₀)) else 0) =
        ∑ j : Fin (oddDoubleQ m₀ + 1),
          (((if StarFullIndex.starLeafD j ∈ S then (1 : ℕ) else 0) : ℕ) : ZMod (oddDoubleN m₀)) :=
      Finset.sum_congr rfl fun j _ => hite_cast _
    have hV : (∑ j : Fin (oddDoubleQ m₀ + 1), ∑ t : Fin 2,
        if StarFullIndex.starLeafV j t ∈ S then (1 : ZMod (oddDoubleN m₀)) else 0) =
        ∑ j : Fin (oddDoubleQ m₀ + 1),
          (((Finset.univ.filter (fun t : Fin 2 => StarFullIndex.starLeafV j t ∈ S)).card : ℕ) :
            ZMod (oddDoubleN m₀)) :=
      Finset.sum_congr rfl fun j _ => by simp [Finset.sum_boole]
    rw [hA, hD, hV, hite_cast (StarFullIndex.centerTerm ∈ S),
      hite_cast (StarFullIndex.lastLeafA ∈ S), hite_cast (StarFullIndex.lastLeafD ∈ S)]
    push_cast
    simp only [Finset.sum_add_distrib]
    abel
  · rw [h21, Finset.sum_apply,
      sum_mem_eq_sum_ite S (fun idx => (starFullSeq m₀ idx).2.1 j.castSucc), sum_starFullIndex]
    simp only [starFullSeq, Pi.zero_apply, ite_self, Finset.sum_const_zero, add_zero]
    have hblk := sum_double_pi_single_eval
      (fun b idx => StarFullIndex.blockTerm b idx ∈ S)
      (fun _ idx => starBlockSeq (oddDoubleK m₀) idx) j.castSucc
    have hA := sum_castSucc_pi_single_eval
      (fun j' => StarFullIndex.starLeafA j' ∈ S) (starBlockLeafAVec m₀) j
    have hD := sum_castSucc_pi_single_eval
      (fun j' => StarFullIndex.starLeafD j' ∈ S) (starBlockLeafDVec m₀) j
    have hne : j.castSucc ≠ Fin.last (oddDoubleQ m₀ + 1) := Fin.castSucc_ne_last j
    rw [hblk, hA, hD, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne]
    simp only [ite_self, add_zero]
    rw [hite_smul (StarFullIndex.centerTerm ∈ S),
      hite_smul (StarFullIndex.starLeafA j ∈ S),
      hite_smul (StarFullIndex.starLeafD j ∈ S)]
    simp only [add_assoc]
  · rw [h21, Finset.sum_apply,
      sum_mem_eq_sum_ite S (fun idx => (starFullSeq m₀ idx).2.1 (Fin.last (oddDoubleQ m₀ + 1))),
      sum_starFullIndex]
    simp only [starFullSeq, Pi.zero_apply, ite_self, Finset.sum_const_zero, add_zero,
      Pi.single_eq_same]
    have hblk := sum_double_pi_single_eval
      (fun b idx => StarFullIndex.blockTerm b idx ∈ S)
      (fun _ idx => starBlockSeq (oddDoubleK m₀) idx) (Fin.last (oddDoubleQ m₀ + 1))
    have hA0 : (∑ j' : Fin (oddDoubleQ m₀ + 1),
        if StarFullIndex.starLeafA j' ∈ S then
          (Pi.single j'.castSucc (starBlockLeafAVec m₀) :
            Fin ((oddDoubleQ m₀ + 1) + 1) → _) (Fin.last (oddDoubleQ m₀ + 1))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun j' _ => ?_
      rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last j').symm, ite_self]
    have hD0 : (∑ j' : Fin (oddDoubleQ m₀ + 1),
        if StarFullIndex.starLeafD j' ∈ S then
          (Pi.single j'.castSucc (starBlockLeafDVec m₀) :
            Fin ((oddDoubleQ m₀ + 1) + 1) → _) (Fin.last (oddDoubleQ m₀ + 1))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun j' _ => ?_
      rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last j').symm, ite_self]
    rw [hblk, hA0, hD0]
    simp only [add_zero]
    rw [hite_smul (StarFullIndex.centerTerm ∈ S),
      hite_smul (StarFullIndex.lastLeafA ∈ S),
      hite_smul (StarFullIndex.lastLeafD ∈ S)]
    simp only [add_assoc]
  · rw [h22, Finset.sum_apply,
      sum_mem_eq_sum_ite S (fun idx => (starFullSeq m₀ idx).2.2 j), sum_starFullIndex]
    simp only [starFullSeq, Pi.zero_apply, ite_self, Finset.sum_const_zero, zero_add,
      add_zero]
    have hA := sum_pi_single_eval
      (fun j' => StarFullIndex.starLeafA j' ∈ S)
      (fun _ => (oddDoubleK m₀ : ZMod (oddDoubleN m₀))) j
    have hD := sum_pi_single_eval
      (fun j' => StarFullIndex.starLeafD j' ∈ S)
      (fun _ => (oddDoubleK m₀ : ZMod (oddDoubleN m₀))) j
    have hV := sum_double_pi_single_eval
      (fun j' t => StarFullIndex.starLeafV j' t ∈ S)
      (fun _ _ => starParamV m₀) j
    have hP := sum_double_pi_single_eval
      (fun j' r => StarFullIndex.starPure j' r ∈ S)
      (fun _ _ => (1 : ZMod (oddDoubleN m₀))) j
    rw [hA, hD, hV, hP]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    push_cast
    split_ifs <;> ring

theorem starFull_zeroSumFree (m₀ : ℕ) (S : Finset (StarFullIndex m₀))
    (hsum : (∑ idx ∈ S, starFullSeq m₀ idx) = 0) : S = ∅ := by
  have heval := starFull_eval_sums S
  let x : ℕ := if StarFullIndex.centerTerm ∈ S then 1 else 0
  let ba : Fin (oddDoubleQ m₀ + 1) → ℕ :=
    fun j => if StarFullIndex.starLeafA j ∈ S then 1 else 0
  let bd : Fin (oddDoubleQ m₀ + 1) → ℕ :=
    fun j => if StarFullIndex.starLeafD j ∈ S then 1 else 0
  let cv : Fin (oddDoubleQ m₀ + 1) → ℕ := fun j =>
    (Finset.univ.filter (fun t : Fin 2 => StarFullIndex.starLeafV j t ∈ S)).card
  let baLast : ℕ := if StarFullIndex.lastLeafA ∈ S then 1 else 0
  let bdLast : ℕ := if StarFullIndex.lastLeafD ∈ S then 1 else 0
  let p : Fin (oddDoubleQ m₀ + 1) → ℕ := fun j =>
    (Finset.univ.filter (fun r : Fin (oddDoubleN m₀ - 2) => StarFullIndex.starPure j r ∈ S)).card
  let Sb : Fin ((oddDoubleQ m₀ + 1) + 1) → Finset (StarBlockIndex (oddDoubleK m₀)) :=
    fun b => Finset.univ.filter (fun idx => StarFullIndex.blockTerm b idx ∈ S)
  have hx_le : x ≤ 1 := by dsimp [x]; split_ifs <;> omega
  have hba_le : ∀ j, ba j ≤ 1 := fun j => by dsimp [ba]; split_ifs <;> omega
  have hbd_le : ∀ j, bd j ≤ 1 := fun j => by dsimp [bd]; split_ifs <;> omega
  have hcv_le : ∀ j, cv j ≤ 2 :=
    fun j => (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin 2)
  have hbaL_le : baLast ≤ 1 := by dsimp [baLast]; split_ifs <;> omega
  have hbdL_le : bdLast ≤ 1 := by dsimp [bdLast]; split_ifs <;> omega
  have hp_le : ∀ j, p j ≤ 2 * oddDoubleK m₀ - 2 :=
    fun j => (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
  have hk3 : 3 ≤ oddDoubleK m₀ := by dsimp [oddDoubleK]; omega
  have hu_eq : ((x + (∑ j : Fin (oddDoubleQ m₀ + 1), ((ba j + bd j) + cv j)) +
      (baLast + bdLast) : ℕ) : ZMod (oddDoubleN m₀)) = 0 := by
    have h := heval.1; rw [hsum] at h; exact h.symm
  have hblk_j : ∀ j : Fin (oddDoubleQ m₀ + 1),
      (∑ idx ∈ Sb j.castSucc, starBlockSeq (oddDoubleK m₀) idx) +
        (x • starBlockCenterVec m₀ + ba j • starBlockLeafAVec m₀ +
          bd j • starBlockLeafDVec m₀) = 0 := by
    intro j; have h := heval.2.1 j; rw [hsum] at h; exact h.symm
  have hblk_last :
      (∑ idx ∈ Sb (Fin.last (oddDoubleQ m₀ + 1)), starBlockSeq (oddDoubleK m₀) idx) +
        (x • starBlockCenterVec m₀ + baLast • starBlockLeafAVec m₀ +
          bdLast • starBlockLeafDVec m₀) = 0 := by
    have h := heval.2.2.1; rw [hsum] at h; exact h.symm
  have hF_eq : ∀ j : Fin (oddDoubleQ m₀ + 1),
      (x : ZMod (oddDoubleN m₀)) * (1 - starParamV m₀) +
        ((ba j + bd j : ℕ) : ZMod (oddDoubleN m₀)) *
          (oddDoubleK m₀ : ZMod (oddDoubleN m₀)) +
        (cv j : ZMod (oddDoubleN m₀)) * starParamV m₀ +
        (p j : ZMod (oddDoubleN m₀)) = 0 := by
    intro j; have h := heval.2.2.2 j; rw [hsum] at h; exact h.symm
  have hsel_j : ∀ j : Fin (oddDoubleQ m₀ + 1), x + (ba j + bd j) ≠ 2 :=
    fun j => starBlock_selection_ne_two m₀ (Sb j.castSucc) hx_le (hba_le j) (hbd_le j) (hblk_j j)
  have hsel_last : x + (baLast + bdLast) ≠ 2 :=
    starBlock_selection_ne_two m₀ (Sb (Fin.last (oddDoubleQ m₀ + 1)))
      hx_le hbaL_le hbdL_le hblk_last
  by_cases hcenter : StarFullIndex.centerTerm ∈ S
  · exfalso
    have hx1 : x = 1 := by simp [x, hcenter]
    have hdvd_last : 2 ∣ (baLast + bdLast) := by
      have := hsel_last; omega
    have hdvd_j : ∀ j : Fin (oddDoubleQ m₀ + 1), 2 ∣ ((ba j + bd j) + cv j) := by
      intro j
      have hB_or : ba j + bd j = 0 ∨ ba j + bd j = 2 := by
        have := hba_le j; have := hbd_le j; have := hsel_j j; omega
      have hBk0 : ((ba j + bd j : ℕ) : ZMod (oddDoubleN m₀)) *
          (oddDoubleK m₀ : ZMod (oddDoubleN m₀)) = 0 := by
        rcases hB_or with h0 | h2
        · rw [h0]; simp
        · rw [h2]; simpa using two_mul_cast_eq_zero (oddDoubleK m₀)
      have hcv_ne1 : cv j ≠ 1 := by
        intro hcv1
        have hFj := hF_eq j
        rw [hx1, hBk0, hcv1] at hFj
        have h1p : ((1 + p j : ℕ) : ZMod (2 * oddDoubleK m₀)) = 0 := by
          change ((1 + p j : ℕ) : ZMod (oddDoubleN m₀)) = 0
          push_cast at hFj ⊢
          linear_combination hFj
        have hpj := hp_le j
        have h0 := natCast_eq_zero_of_lt_two_mul (by omega) (m := 1 + p j) (by omega) h1p
        omega
      have := hcv_le j
      rcases hB_or with h0 | h2 <;> omega
    have hdvd_sum : 2 ∣ (∑ j : Fin (oddDoubleQ m₀ + 1), ((ba j + bd j) + cv j)) :=
      Finset.dvd_sum fun j _ => hdvd_j j
    have : NeZero (oddDoubleN m₀) := ⟨by dsimp [oddDoubleN]; omega⟩
    have hdvd_u : oddDoubleN m₀ ∣
        (x + (∑ j : Fin (oddDoubleQ m₀ + 1), ((ba j + bd j) + cv j)) + (baLast + bdLast)) :=
      (ZMod.natCast_eq_zero_iff _ _).mp hu_eq
    have hdvd_u2 : 2 ∣
        (x + (∑ j : Fin (oddDoubleQ m₀ + 1), ((ba j + bd j) + cv j)) + (baLast + bdLast)) :=
      dvd_trans ⟨oddDoubleK m₀, rfl⟩ hdvd_u
    rw [hx1] at hdvd_u2
    rcases hdvd_sum with ⟨t1, ht1⟩
    rcases hdvd_last with ⟨t2, ht2⟩
    rcases hdvd_u2 with ⟨t3, ht3⟩
    omega
  · have hx0 : x = 0 := by simp [x, hcenter]
    have hBL_le : baLast + bdLast ≤ 1 := by
      have := hbaL_le; have := hbdL_le; have := hsel_last; omega
    have hBC_le : ∀ j : Fin (oddDoubleQ m₀ + 1), (ba j + bd j) + cv j ≤ 2 := by
      intro j
      have hB_le1 : ba j + bd j ≤ 1 := by
        have := hba_le j; have := hbd_le j; have := hsel_j j; omega
      have hcv_le2 := hcv_le j
      by_contra hgt
      have hB1 : ba j + bd j = 1 := by omega
      have hC2 : cv j = 2 := by omega
      have hFj := hF_eq j
      rw [hx0, hB1, hC2] at hFj
      have hnat_id : oddDoubleK m₀ + 2 * (m₀ + 2) + p j =
          oddDoubleN m₀ + (1 + p j) := by
        dsimp [oddDoubleN, oddDoubleK]; omega
      have h1p : ((1 + p j : ℕ) : ZMod (2 * oddDoubleK m₀)) = 0 := by
        change ((1 + p j : ℕ) : ZMod (oddDoubleN m₀)) = 0
        have hcast : ((oddDoubleK m₀ + 2 * (m₀ + 2) + p j : ℕ) : ZMod (oddDoubleN m₀)) = 0 := by
          unfold starParamV at hFj
          push_cast at hFj ⊢
          linear_combination hFj
        rw [hnat_id, Nat.cast_add, ZMod.natCast_self, zero_add] at hcast
        exact hcast
      have hpj := hp_le j
      have h0 := natCast_eq_zero_of_lt_two_mul (by omega) (m := 1 + p j) (by omega) h1p
      omega
    have hsum_le : (∑ j : Fin (oddDoubleQ m₀ + 1), ((ba j + bd j) + cv j)) ≤
        (oddDoubleQ m₀ + 1) * 2 := by
      calc (∑ j : Fin (oddDoubleQ m₀ + 1), ((ba j + bd j) + cv j))
          ≤ ∑ _ : Fin (oddDoubleQ m₀ + 1), 2 := Finset.sum_le_sum fun j _ => hBC_le j
        _ = (oddDoubleQ m₀ + 1) * 2 := by simp
    have hu_lt : x + (∑ j : Fin (oddDoubleQ m₀ + 1), ((ba j + bd j) + cv j)) +
        (baLast + bdLast) < 2 * oddDoubleK m₀ := by
      dsimp [oddDoubleQ, oddDoubleK] at hsum_le ⊢
      omega
    have hu0 : x + (∑ j : Fin (oddDoubleQ m₀ + 1), ((ba j + bd j) + cv j)) +
        (baLast + bdLast) = 0 :=
      natCast_eq_zero_of_lt_two_mul (by omega) hu_lt hu_eq
    have hbaL0 : baLast = 0 := by omega
    have hbdL0 : bdLast = 0 := by omega
    have hsum0 : (∑ j : Fin (oddDoubleQ m₀ + 1), ((ba j + bd j) + cv j)) = 0 := by omega
    have hBC0 : ∀ j : Fin (oddDoubleQ m₀ + 1), ba j = 0 ∧ bd j = 0 ∧ cv j = 0 := by
      intro j
      have hj0 : (ba j + bd j) + cv j = 0 :=
        (Finset.sum_eq_zero_iff.mp hsum0) j (Finset.mem_univ j)
      exact ⟨by omega, by omega, by omega⟩
    have hp0 : ∀ j : Fin (oddDoubleQ m₀ + 1), p j = 0 := by
      intro j
      have hFj := hF_eq j
      rw [hx0, (hBC0 j).1, (hBC0 j).2.1, (hBC0 j).2.2] at hFj
      have hp_cast : ((p j : ℕ) : ZMod (2 * oddDoubleK m₀)) = 0 := by simpa using hFj
      have hpj := hp_le j
      exact natCast_eq_zero_of_lt_two_mul (by omega) (by omega) hp_cast
    have hSb_empty : ∀ b : Fin ((oddDoubleQ m₀ + 1) + 1), Sb b = ∅ := by
      intro b
      refine Fin.lastCases ?_ (fun j => ?_) b
      · apply starBlock_zeroSumFree hk3
        have h := hblk_last
        rw [hx0, hbaL0, hbdL0] at h
        simpa using h
      · apply starBlock_zeroSumFree hk3
        have h := hblk_j j
        rw [hx0, (hBC0 j).1, (hBC0 j).2.1] at h
        simpa using h
    refine Finset.eq_empty_iff_forall_notMem.mpr fun idx hidx => ?_
    cases idx with
    | blockTerm b sub =>
        have hmem : sub ∈ Sb b := Finset.mem_filter.mpr ⟨Finset.mem_univ sub, hidx⟩
        rw [hSb_empty b] at hmem
        exact Finset.notMem_empty sub hmem
    | centerTerm => exact hcenter hidx
    | starLeafA j =>
        have h1 : ba j = 1 := by simp [ba, hidx]
        have := (hBC0 j).1; omega
    | starLeafD j =>
        have h1 : bd j = 1 := by simp [bd, hidx]
        have := (hBC0 j).2.1; omega
    | starLeafV j t =>
        have hmem : t ∈ Finset.univ.filter (fun t : Fin 2 => StarFullIndex.starLeafV j t ∈ S) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ t, hidx⟩
        have hpos : 0 < cv j := Finset.card_pos.mpr ⟨t, hmem⟩
        have := (hBC0 j).2.2; omega
    | lastLeafA =>
        have h1 : baLast = 1 := by simp [baLast, hidx]
        omega
    | lastLeafD =>
        have h1 : bdLast = 1 := by simp [bdLast, hidx]
        omega
    | starPure j r =>
        have hmem : r ∈ Finset.univ.filter
            (fun r : Fin (oddDoubleN m₀ - 2) => StarFullIndex.starPure j r ∈ S) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ r, hidx⟩
        have hpos : 0 < p j := Finset.card_pos.mpr ⟨r, hmem⟩
        have := hp0 j; omega

/-- Core index set of the `(5 * k - 1) * (2 * k - 1) + 2`-element basis-reserve gadget obtained
by factoring out the `2 * k - 2` pure reserve copies of star coordinate `0`. -/
inductive StarCoreIndex (m₀ : ℕ) : Type
  | blockTerm (b : Fin ((oddDoubleQ m₀ + 1) + 1)) (idx : StarBlockIndex (oddDoubleK m₀))
  | centerTerm
  | starLeafA (j : Fin (oddDoubleQ m₀ + 1))
  | starLeafD (j : Fin (oddDoubleQ m₀ + 1))
  | starLeafV (j : Fin (oddDoubleQ m₀ + 1)) (t : Fin 2)
  | lastLeafA
  | lastLeafD
  | starPurePos (j : Fin (oddDoubleQ m₀)) (r : Fin (oddDoubleN m₀ - 2))
  deriving DecidableEq

def starCoreSumEquiv (m₀ : ℕ) :
    StarCoreIndex m₀ ≃
      ((Fin ((oddDoubleQ m₀ + 1) + 1) × StarBlockIndex (oddDoubleK m₀)) ⊕ Fin 1) ⊕
      (((Fin (oddDoubleQ m₀ + 1) ⊕ Fin (oddDoubleQ m₀ + 1)) ⊕
          (Fin (oddDoubleQ m₀ + 1) × Fin 2)) ⊕
        ((Fin 1 ⊕ Fin 1) ⊕ (Fin (oddDoubleQ m₀) × Fin (oddDoubleN m₀ - 2)))) where
  toFun
    | .blockTerm b idx => .inl (.inl (b, idx))
    | .centerTerm => .inl (.inr 0)
    | .starLeafA j => .inr (.inl (.inl (.inl j)))
    | .starLeafD j => .inr (.inl (.inl (.inr j)))
    | .starLeafV j t => .inr (.inl (.inr (j, t)))
    | .lastLeafA => .inr (.inr (.inl (.inl 0)))
    | .lastLeafD => .inr (.inr (.inl (.inr 0)))
    | .starPurePos j r => .inr (.inr (.inr (j, r)))
  invFun
    | .inl (.inl (b, idx)) => .blockTerm b idx
    | .inl (.inr _) => .centerTerm
    | .inr (.inl (.inl (.inl j))) => .starLeafA j
    | .inr (.inl (.inl (.inr j))) => .starLeafD j
    | .inr (.inl (.inr (j, t))) => .starLeafV j t
    | .inr (.inr (.inl (.inl _))) => .lastLeafA
    | .inr (.inr (.inl (.inr _))) => .lastLeafD
    | .inr (.inr (.inr (j, r))) => .starPurePos j r
  left_inv x := by cases x <;> rfl
  right_inv s := by
    rcases s with (⟨b, idx⟩ | a) | (((j | j) | ⟨j, t⟩) | ((a | a) | ⟨j, r⟩))
    · rfl
    · fin_cases a; rfl
    · rfl
    · rfl
    · rfl
    · fin_cases a; rfl
    · fin_cases a; rfl
    · rfl

lemma starCore_card_eq (m₀ : ℕ) :
    (((oddDoubleQ m₀ + 1) + 1) * (4 * (2 * oddDoubleK m₀ - 1) - 1) + 1) +
      (((oddDoubleQ m₀ + 1) + (oddDoubleQ m₀ + 1) + (oddDoubleQ m₀ + 1) * 2) +
        ((1 + 1) + oddDoubleQ m₀ * (oddDoubleN m₀ - 2))) =
    (5 * oddDoubleK m₀ - 1) * (oddDoubleN m₀ - 1) + 2 := by
  have h1 : (oddDoubleQ m₀ + 1) + 1 = 2 * m₀ + 3 := rfl
  have h2 : 4 * (2 * oddDoubleK m₀ - 1) - 1 = 16 * m₀ + 19 := by dsimp [oddDoubleK]; omega
  have h3 : oddDoubleQ m₀ + 1 = 2 * m₀ + 2 := rfl
  have h4 : oddDoubleN m₀ - 2 = 4 * m₀ + 4 := by dsimp [oddDoubleN, oddDoubleK]; omega
  have h5 : 5 * oddDoubleK m₀ - 1 = 10 * m₀ + 14 := by dsimp [oddDoubleK]; omega
  have h6 : oddDoubleN m₀ - 1 = 4 * m₀ + 5 := by dsimp [oddDoubleN, oddDoubleK]; omega
  have h7 : oddDoubleQ m₀ = 2 * m₀ + 1 := rfl
  rw [h1, h2, h3, h4, h5, h6, h7]
  ring

def starCoreFinEquiv (m₀ : ℕ) :
    StarCoreIndex m₀ ≃ Fin ((5 * oddDoubleK m₀ - 1) * (oddDoubleN m₀ - 1) + 2) :=
  let hk : 3 ≤ oddDoubleK m₀ := by dsimp [oddDoubleK]; omega
  let eBlk := ((Equiv.prodCongr (Equiv.refl _) (starBlockFinEquiv hk)).trans finProdFinEquiv)
  let eL := (Equiv.sumCongr eBlk (Equiv.refl (Fin 1))).trans finSumFinEquiv
  let eR1 := (Equiv.sumCongr finSumFinEquiv finProdFinEquiv).trans finSumFinEquiv
  let eR2 := (Equiv.sumCongr finSumFinEquiv finProdFinEquiv).trans finSumFinEquiv
  let eR := (Equiv.sumCongr eR1 eR2).trans finSumFinEquiv
  (starCoreSumEquiv m₀).trans (((Equiv.sumCongr eL eR).trans finSumFinEquiv).trans
    (finCongr (starCore_card_eq m₀)))

def starFullSplitEquiv (m₀ : ℕ) :
    StarCoreIndex m₀ ⊕ Fin (oddDoubleN m₀ - 2) ≃ StarFullIndex m₀ where
  toFun
    | .inl (.blockTerm b idx) => .blockTerm b idx
    | .inl .centerTerm => .centerTerm
    | .inl (.starLeafA j) => .starLeafA j
    | .inl (.starLeafD j) => .starLeafD j
    | .inl (.starLeafV j t) => .starLeafV j t
    | .inl .lastLeafA => .lastLeafA
    | .inl .lastLeafD => .lastLeafD
    | .inl (.starPurePos j r) => .starPure j.succ r
    | .inr r => .starPure 0 r
  invFun
    | .blockTerm b idx => .inl (.blockTerm b idx)
    | .centerTerm => .inl .centerTerm
    | .starLeafA j => .inl (.starLeafA j)
    | .starLeafD j => .inl (.starLeafD j)
    | .starLeafV j t => .inl (.starLeafV j t)
    | .lastLeafA => .inl .lastLeafA
    | .lastLeafD => .inl .lastLeafD
    | .starPure j r => Fin.cases (.inr r) (fun j' => .inl (.starPurePos j' r)) j
  left_inv x := by
    rcases x with c | r
    · cases c <;> simp
    · simp
  right_inv y := by
    cases y with
    | starPure j r =>
        refine Fin.cases ?_ (fun j' => ?_) j <;> simp
    | _ => rfl

/-- Non-reserved coordinate index set of `StarAmbient m₀` (cardinality `5 * k - 1`). -/
abbrev StarRestCoord (m₀ : ℕ) : Type :=
  Fin 1 ⊕ ((Fin ((oddDoubleQ m₀ + 1) + 1) × (Fin 3 ⊕ Fin 1)) ⊕ Fin (oddDoubleQ m₀))

def starRestCoordEquiv (m₀ : ℕ) :
    StarRestCoord m₀ ≃ Fin (5 * oddDoubleK m₀ - 1) :=
  let eMid := (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv).trans finProdFinEquiv
  let eR := (Equiv.sumCongr eMid (Equiv.refl _)).trans finSumFinEquiv
  ((Equiv.sumCongr (Equiv.refl (Fin 1)) eR).trans finSumFinEquiv).trans
    (finCongr (by dsimp [oddDoubleQ, oddDoubleK]; omega))

def starAmbientEquiv (m₀ : ℕ) :
    StarAmbient m₀ ≃+
      HomocyclicGroup (oddDoubleN m₀) (5 * oddDoubleK m₀ - 1) × ZMod (oddDoubleN m₀) where
  toFun x :=
    (fun idx =>
      match (starRestCoordEquiv m₀).symm idx with
      | .inl _ => x.1
      | .inr (.inl (b, .inl i)) => (x.2.1 b).1 i
      | .inr (.inl (b, .inr _)) => (x.2.1 b).2
      | .inr (.inr j) => x.2.2 j.succ,
     x.2.2 0)
  invFun y :=
    (y.1 (starRestCoordEquiv m₀ (.inl 0)),
     (fun b =>
        (fun i => y.1 (starRestCoordEquiv m₀ (.inr (.inl (b, .inl i)))),
         y.1 (starRestCoordEquiv m₀ (.inr (.inl (b, .inr 0))))),
      fun j => Fin.cases y.2 (fun j' => y.1 (starRestCoordEquiv m₀ (.inr (.inr j')))) j))
  left_inv := by
    rintro ⟨u, P, F⟩
    refine Prod.ext (by simp) (Prod.ext ?_ ?_)
    · funext b
      exact Prod.ext (funext fun i => by simp) (by simp)
    · funext j
      refine Fin.cases ?_ (fun j' => ?_) j <;> simp
  right_inv := by
    rintro ⟨rest, f0⟩
    refine Prod.ext ?_ (by simp)
    funext idx
    have hidx : idx = starRestCoordEquiv m₀ ((starRestCoordEquiv m₀).symm idx) :=
      ((starRestCoordEquiv m₀).apply_symm_apply idx).symm
    generalize hc : (starRestCoordEquiv m₀).symm idx = c at hidx
    subst hidx
    simp only [Equiv.symm_apply_apply]
    rcases c with a | (⟨b, i | a⟩ | j)
    · fin_cases a; rfl
    · rfl
    · fin_cases a; rfl
    · simp
  map_add' := by
    rintro ⟨u1, P1, F1⟩ ⟨u2, P2, F2⟩
    refine Prod.ext ?_ rfl
    funext idx
    dsimp only [Prod.fst_add, Pi.add_apply]
    generalize (starRestCoordEquiv m₀).symm idx = c
    rcases c with _ | (⟨b, i | _⟩ | j) <;> rfl

/-- Existence of a basis-reserve gadget of step rank `5 * k - 1` at exponent `2 * k` for every odd
`k = 2 * (m₀ + 1) + 1 ≥ 3`. -/
theorem exists_basisReserveGadget_odd_double (m₀ : ℕ) :
    ∃ Pseq : IndexedSeq
        (HomocyclicGroup (oddDoubleN m₀) (5 * oddDoubleK m₀ - 1) × ZMod (oddDoubleN m₀))
        ((5 * oddDoubleK m₀ - 1) * (oddDoubleN m₀ - 1) + 2),
      IsBasisReserveGadget Pseq := by
  let eIdx : Fin (((5 * oddDoubleK m₀ - 1) * (oddDoubleN m₀ - 1) + 2) + (oddDoubleN m₀ - 2)) ≃
      StarFullIndex m₀ :=
    finSumFinEquiv.symm.trans
      ((Equiv.sumCongr (starCoreFinEquiv m₀).symm (Equiv.refl _)).trans (starFullSplitEquiv m₀))
  let Pseq : IndexedSeq
      (HomocyclicGroup (oddDoubleN m₀) (5 * oddDoubleK m₀ - 1) × ZMod (oddDoubleN m₀))
      ((5 * oddDoubleK m₀ - 1) * (oddDoubleN m₀ - 1) + 2) :=
    fun t => starAmbientEquiv m₀ (starFullSeq m₀ (starFullSplitEquiv m₀ (.inl ((starCoreFinEquiv m₀).symm t))))
  refine ⟨Pseq, ?_⟩
  intro I hI hsum
  let Sfull : IndexedSeq
      (HomocyclicGroup (oddDoubleN m₀) (5 * oddDoubleK m₀ - 1) × ZMod (oddDoubleN m₀))
      (((5 * oddDoubleK m₀ - 1) * (oddDoubleN m₀ - 1) + 2) + (oddDoubleN m₀ - 2)) :=
    Fin.addCases Pseq
      (fun _ : Fin (oddDoubleN m₀ - 2) =>
        ((0 : HomocyclicGroup (oddDoubleN m₀) (5 * oddDoubleK m₀ - 1)),
         (1 : ZMod (oddDoubleN m₀))))
  have hSfull_eq : ∀ t, Sfull t = starAmbientEquiv m₀ (starFullSeq m₀ (eIdx t)) := by
    intro t
    refine Fin.addCases
      (motive := fun t => Sfull t = starAmbientEquiv m₀ (starFullSeq m₀ (eIdx t)))
      (fun tL => ?_) (fun tR => ?_) t
    · simp [Sfull, Pseq, eIdx, finSumFinEquiv_symm_apply_castAdd]
    · simp only [Sfull, Fin.addCases_right, eIdx, Equiv.trans_apply,
        finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
        starFullSplitEquiv, Equiv.coe_fn_mk, starFullSeq]
      refine Prod.ext ?_ ?_
      · symm
        funext idx
        simp only [Pi.zero_apply, starAmbientEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk]
        generalize (starRestCoordEquiv m₀).symm idx = c
        rcases c with _ | (⟨b, i | _⟩ | j)
        · rfl
        · rfl
        · rfl
        · exact Pi.single_eq_of_ne (M := fun _ => ZMod (oddDoubleN m₀)) (Fin.succ_ne_zero j) 1
      · simp [starAmbientEquiv]
  let J : Finset (StarFullIndex m₀) := I.map eIdx.toEmbedding
  have hJ_sum : (∑ idx ∈ J, starFullSeq m₀ idx) = 0 := by
    apply (starAmbientEquiv m₀).injective
    rw [map_zero, map_sum, Finset.sum_map]
    have hcongr : (∑ t ∈ I, starAmbientEquiv m₀ (starFullSeq m₀ (eIdx.toEmbedding t))) =
        ∑ t ∈ I, Sfull t :=
      Finset.sum_congr rfl fun t _ => (hSfull_eq t).symm
    rw [hcongr]
    exact hsum
  have hJ_empty : J = ∅ := starFull_zeroSumFree m₀ J hJ_sum
  rcases hI with ⟨t0, ht0⟩
  have hmem : eIdx.toEmbedding t0 ∈ J := Finset.mem_map_of_mem _ ht0
  rw [hJ_empty] at hmem
  exact Finset.notMem_empty _ hmem

/-- **Odd-Double Star-Leaf Linear Davenport Bound**:
For every odd integer `k ≥ 3` (`n = 2 * k ≡ 2 (mod 4)`) and every rank `r ≥ 1`,
`HomocyclicGroup (2 * k) r` admits a zero-sumfree sequence of length
`r * (2 * k - 1) + (r - 1) / (5 * k - 1)`. -/
theorem admitsZeroSumFree_odd_double_star_leaf {k r : ℕ} (hk : 3 ≤ k) (hodd : Odd k)
    (hr : 1 ≤ r) :
    AdmitsZeroSumFreeOfLength (HomocyclicGroup (2 * k) r)
      (r * (2 * k - 1) + (r - 1) / (oddDoubleRankThreshold k - 1)) := by
  rcases hodd with ⟨m, rfl⟩
  let m₀ : ℕ := m - 1
  have hk_eq : 2 * m + 1 = oddDoubleK m₀ := by dsimp [oddDoubleK, m₀]; omega
  rw [hk_eq]
  change AdmitsZeroSumFreeOfLength (HomocyclicGroup (oddDoubleN m₀) r)
    (r * (oddDoubleN m₀ - 1) + (r - 1) / (5 * oddDoubleK m₀ - 1))
  rcases exists_basisReserveGadget_odd_double m₀ with ⟨Pseq, hPseq⟩
  exact admitsZeroSumFree_of_basisReserveGadget
    (by dsimp [oddDoubleN, oddDoubleK]; omega)
    (by dsimp [oddDoubleK]; omega)
    hPseq hr

/-- For every odd integer `k ≥ 3` (`n = 2 * k`) and every rank `r ≥ 5 * k`, the
van Emde Boas–Kruyswijk equality `D(C_{2k}^r) = r * (2 * k - 1) + 1` fails. -/
theorem not_vanEmdeBoasKruyswijkAt_odd_double {k r : ℕ} (hk : 3 ≤ k) (hodd : Odd k)
    (hr : oddDoubleRankThreshold k ≤ r) :
    ¬ VanEmdeBoasKruyswijkAt (2 * k) r := by
  have hr1 : 1 ≤ r := by unfold oddDoubleRankThreshold at hr; omega
  have hdiv : 1 ≤ (r - 1) / (oddDoubleRankThreshold k - 1) := by
    unfold oddDoubleRankThreshold at hr ⊢
    exact Nat.div_pos (by omega) (by omega)
  have hadm := admitsZeroSumFree_mono
    (a := homocyclicClassicalBound (2 * k) r)
    (by unfold homocyclicClassicalBound; omega)
    (admitsZeroSumFree_odd_double_star_leaf hk hodd hr1)
  intro hvebk
  rcases hadm with ⟨S, hS⟩
  exact hvebk.2 S hS


theorem vanEmdeBoasKruyswijkHomocyclicConjecture_disproved_aux :
    Claim.vanEmdeBoasKruyswijkHomocyclicConjecture_disproved :=
  not_vanEmdeBoasKruyswijkConjecture

theorem vanEmdeBoasKruyswijkPrimePowerDichotomy_aux :
    Claim.vanEmdeBoasKruyswijkPrimePowerDichotomy :=
  fun _ hn => completeExponentDichotomy_vanEmdeBoasKruyswijk hn

theorem sharpenedCompositeHomocyclicDavenportBound_aux :
    Claim.sharpenedCompositeHomocyclicDavenportBound :=
  ⟨fun P Q hP hQ _ => sharpenedRankThreshold_lt_prior P Q hP hQ,
   fun _ _ _ hP hQ hcop hr => admitsZeroSumFree_sharpened_coprime hP hQ hcop hr⟩

theorem oddDoubleStarLeafLinearDavenportBound_aux :
    Claim.oddDoubleStarLeafLinearDavenportBound :=
  fun _ _ hk hodd hr => admitsZeroSumFree_odd_double_star_leaf hk hodd hr

end TruthMines.Results.DavenportConstantHomocyclicBounds
