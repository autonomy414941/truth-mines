module

public import TruthMines.Results.OddPerfectCubicGap.Roots

/-!
# Grouping suppliers by the order of their roots

For each fixed length, the sum of all the contributions is at most a
constant times their maximum. For large lengths even *two* suppliers on
the same dyadic scale would generate too many different small roots.
-/

@[expose] public section

namespace TruthMines.Results.OddPerfectCubicGap
open Finset
variable {F : Frame}

private theorem products_injective {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Function.Injective (fun ij : ℕ × ℕ => p^ij.1 * q^ij.2) := by
  rintro ⟨i,j⟩ ⟨u,v⟩ he
  change p^i * q^j = p^u * q^v at he
  have ha := congrArg Nat.factorization he
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)] at ha
  simp only [Nat.factorization_pow] at ha
  have hpq := (Nat.prime_dvd_prime_iff_eq hp hq).not.mpr hne
  have hqp := (Nat.prime_dvd_prime_iff_eq hq hp).not.mpr hne.symm
  apply Prod.ext
  · simpa [hp.factorization_self,Nat.factorization_eq_zero_of_not_dvd hpq] using
      DFunLike.congr_fun ha p
  · simpa [hq.factorization_self,Nat.factorization_eq_zero_of_not_dvd hqp] using
      DFunLike.congr_fun ha q

namespace Row

private theorem small_power (P : Row F) {n h K : ℕ} (hk : P.k = 1) (hn : P.n = n)
    (hu : P.a ≤ K*h) : P.p^n < F.r^(K*h) := by
  have := P.lower
  rw [hk,one_mul,hn] at this
  exact this.trans_le (Nat.pow_le_pow_right F.primeR.pos hu)

private theorem separate_orders (P Q : Row F) {n h K : ℕ} (hn : (2*K+1)^2 ≤ n)
    (hP : P.k = 1) (hQ : Q.k = 1) (hp : P.n = n) (hq : Q.n = n)
    (ha : h ≤ P.a) (hb : h ≤ Q.a) (hPK : P.a ≤ K*h) (hd : Q.a ≤ K*h) :
    P.p = Q.p := by
  have hh : 0 < h := Nat.pos_of_mul_pos_left (P.ha.trans_le hPK)
  have hdiv := P.pure_dvd hP
  rw [hp] at hdiv
  by_contra hne
  let c := 2*K+1
  have hc : 0 < c := Nat.succ_pos _
  have hn' : 0 < n := (pow_pos hc 2).trans_le hn
  let I := range (n/c+1)
  have hc' := F.root_count (Nat.succ_pos n) hdiv hh (I ×ˢ I) _
    (products_injective P.prime Q.prime hne).injOn
  have hsize : ∀ ij ∈ I ×ˢ I, (P.p^ij.1 * Q.p^ij.2) < F.r^h := by
    rintro ⟨i,j⟩ hij
    simp only [I,mem_product,mem_range] at hij
    have hu : K*(i+j) < n := by
      have hl : i+j ≤ 2*(n/c) := by omega
      have hk : c ≤ n/c := (Nat.le_div_iff_mul_le hc).mpr (by rw [← sq]; exact hn)
      have hd := Nat.mul_div_le n c
      change (2*K+1)*(n/c) ≤ n at hd
      nlinarith only [Nat.mul_le_mul_left K hl,hd,hk,hc]
    apply (Nat.pow_lt_pow_iff_left (by omega : n ≠ 0)).mp
    calc
      _ = (P.p^n)^i * (Q.p^n)^j := by
        simp only [mul_pow,← pow_mul]
        rw [mul_comm i,mul_comm j]
      _ ≤ (F.r^(K*h))^i * (F.r^(K*h))^j := Nat.mul_le_mul
        (Nat.pow_le_pow_left (P.small_power hP hp hPK).le i)
        (Nat.pow_le_pow_left (Q.small_power hQ hq hd).le j)
      _ < _ := by
        rw [← pow_add,← pow_mul,← pow_mul,show K*h*(i+j) = h*(K*(i+j)) by ring]
        exact Nat.pow_lt_pow_right F.r2 (Nat.mul_lt_mul_of_pos_left hu hh)
  have hroot : ∀ ij ∈ I ×ˢ I, (P.p^ij.1 * Q.p^ij.2)^(n+1) ≡ 1 [MOD F.r^h] := by
    rintro ⟨i,j⟩ -
    have hx := P.root hP ha
    have hy := Q.root hQ hb
    rw [hp] at hx
    rw [hq] at hy
    simpa only [mul_pow,← pow_mul,mul_comm (n+1),one_pow,one_mul] using
      (hx.pow i).mul (hy.pow j)
  have hcard := hc' hsize hroot
  simp only [I,card_product,card_range] at hcard
  have h₁ : c ≤ n/c := (Nat.le_div_iff_mul_le hc).mpr (by rw [← sq]; exact hn)
  have h₂ : n+1 ≤ c*(n/c+1) := Nat.lt_mul_div_succ n hc
  exact (not_lt_of_ge (hcard.trans h₂)) (Nat.mul_lt_mul_of_pos_right
    (Nat.lt_succ_of_le h₁) (Nat.succ_pos _))

end Row

private theorem single_scale {n C h K : ℕ} (T : Finset (Row F)) (hin : Set.InjOn Row.p (T : Set (Row F)))
    (hk : ∀ P ∈ T, P.k = 1) (hn : ∀ P ∈ T, P.n = n)
    (hh : 0 < h) (ha : ∀ P ∈ T, h ≤ P.a) (hb : ∀ P ∈ T, P.a ≤ K*h)
    (hc : 1 ≤ C) (hcase : (2*K+1)^2 ≤ n ∨ (K = 2 ∧ n+1 ≤ C)) : T.card ≤ C := by
  rcases hcase with hbig | ⟨rfl,hsmall⟩
  · apply le_trans _ hc
    rw [card_le_one]
    intro P hP Q hQ
    exact hin hP hQ (P.separate_orders Q hbig (hk P hP) (hk Q hQ) (hn P hP) (hn Q hQ)
      (ha P hP) (ha Q hQ) (hb P hP) (hb Q hQ))
  rcases T.eq_empty_or_nonempty with hT | ⟨Q,hQ⟩
  · simp [hT]
  have hd := Q.pure_dvd (hk Q hQ)
  rw [hn Q hQ] at hd
  refine le_trans (F.root_count (Nat.succ_pos n) hd hh T Row.p hin ?_ ?_) hsmall
  · intro P hP
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul,mul_comm h]
    exact (Nat.pow_le_pow_right P.prime.pos P.n2).trans_lt
      (P.small_power (hk P hP) rfl (hb P hP))
  · intro P hP
    rw [← hn P hP]
    exact P.root (hk P hP) (ha P hP)

/-- Sum over geometric scales with ratio `K`. We will use ratio two for
arbitrary lengths and ratio sixteen for the very long lengths. -/
theorem one_length {n C M K : ℕ} (T : Finset (Row F)) (hin : Set.InjOn Row.p (T : Set (Row F)))
    (hk : ∀ P ∈ T, P.k = 1) (hn : ∀ P ∈ T, P.n = n) (ha : ∀ P ∈ T, P.a ≤ M)
    (hK : 1 < K) (hc : 1 ≤ C) (hcase : (2*K+1)^2 ≤ n ∨ (K = 2 ∧ n+1 ≤ C)) :
    (K-1)*(∑ P ∈ T, P.a) ≤ K*C*M := by
  classical
  induction M using Nat.strong_induction_on generalizing T with
  | h M ih =>
    by_cases hM : M = 0
    · have hT : T = ∅ := by
        apply eq_empty_of_forall_notMem
        intro P hP
        have := ha P hP
        have := P.ha
        omega
      simp [hT]
    let s := {P ∈ T | P.a ≤ M/K}
    let t := {P ∈ T | ¬P.a ≤ M/K}
    have hs : s ⊆ T := filter_subset _ _
    have ht : t ⊆ T := filter_subset _ _
    have h₁ := ih (M/K) (Nat.div_lt_self (by omega) hK) s
      (hin.mono hs) (fun P hP => hk _ (hs hP)) (fun P hP => hn _ (hs hP))
      (fun P hP => (mem_filter.mp hP).2)
    have h₂ : t.card ≤ C := by
      apply single_scale t (hin.mono ht) (fun P hP => hk _ (ht hP))
        (fun P hP => hn _ (ht hP)) (Nat.succ_pos (M/K)) _ _ hc hcase
      · intro P hP
        exact Nat.lt_of_not_ge (mem_filter.mp hP).2
      · intro P hP
        exact (ha _ (ht hP)).trans (Nat.lt_mul_div_succ _ (by omega)).le
    have h₃ : ∑ P ∈ t, P.a ≤ C*M :=
      (sum_le_card_nsmul t Row.a M (fun P hP => ha _ (ht hP))).trans (Nat.mul_le_mul_right _ h₂)
    rw [← sum_filter_add_sum_filter_not T (fun P => P.a ≤ M/K)]
    rw [mul_add]
    refine (add_le_add h₁ (Nat.mul_le_mul_left (K-1) h₃)).trans ?_
    have h₄ : K*(M/K) ≤ M := Nat.mul_div_le _ _
    have h₅ : K-1+1 = K := by omega
    nlinarith only [Nat.mul_le_mul_left C h₄,congrArg (fun x => x*C*M) h₅]

theorem count_primes {m w : ℕ} (hm : 0 < m) (T : Finset ℕ)
    (ht : ∀ l ∈ T, l.Prime ∧ l ∣ m ∧ 2^w ≤ l) : 2^(w*T.card) ≤ m := by
  have hs : T ⊆ m.primeFactors := by
    intro l hl
    obtain ⟨hp,hd,-⟩ := ht l hl
    exact Nat.mem_primeFactors.mpr ⟨hp,hd,hm.ne'⟩
  have hd := (prod_dvd_prod_of_subset _ _ (fun l => l) hs).trans (Nat.prod_primeFactors_dvd m)
  rw [pow_mul,← prod_const]
  exact (prod_le_prod (fun l hl => (ht l hl).2.2)).trans (Nat.le_of_dvd hm hd)

/-- Sum over lengths. Each distinct length charges at least `w` bits
to the factorization of a common multiple. We allow a common multiplier `z` so that
the small- and large-base estimates both use integer arithmetic. -/
theorem sum_pure {C w z M K m u : ℕ} (T : Finset (Row F)) (hin : Set.InjOn Row.p (T : Set (Row F)))
    (hk : ∀ P ∈ T, P.k = 1) (hlen : ∀ P ∈ T, 2^w ≤ P.n+1)
    (hK : 1 < K) (hc : 1 ≤ C)
    (hcase : ∀ P ∈ T, (2*K+1)^2 ≤ P.n ∨ (K = 2 ∧ P.n+1 ≤ C))
    (hm : 0 < m) (hm' : m ≤ 2^u) (hd : ∀ P ∈ T, P.n+1 ∣ m)
    (ha : ∀ P ∈ T, z*P.a ≤ M) :
    w*(z*(K-1)*∑ P ∈ T, P.a) ≤ u*(K*C*M) := by
  let L : Row F → ℕ := fun P => P.n+1
  let G := T.image L
  have hdiv : ∀ l ∈ G, l.Prime ∧ l ∣ m ∧ 2^w ≤ l := by
    intro l hl
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hl
    exact ⟨P.pure_prime (hk P hP),hd P hP,hlen P hP⟩
  have hcount : w*G.card ≤ u := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((count_primes hm G hdiv).trans hm')
  have hsum : ∀ l ∈ G, z*(K-1)*(∑ P ∈ T with L P = l, P.a) ≤ K*C*M := by
    intro l hl
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hl
    let s := {P ∈ T | L P = L Q}
    have hs : s ⊆ T := filter_subset _ _
    have hne : s.Nonempty := ⟨Q,mem_filter.mpr ⟨hQ,rfl⟩⟩
    obtain ⟨P,hP,hmax⟩ := exists_max_image s Row.a hne
    have hn : ∀ X ∈ s, X.n = Q.n := fun X hX => Nat.add_right_cancel (mem_filter.mp hX).2
    have h := one_length s (hin.mono hs) (fun X hX => hk _ (hs hX)) hn hmax hK hc (hcase Q hQ)
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left z h).trans (by
      rw [mul_left_comm z]
      exact Nat.mul_le_mul_left _ (ha _ (hs hP)))
  have hG : ∀ P ∈ T, L P ∈ G := fun _ h => mem_image_of_mem L h
  rw [← sum_fiberwise_of_maps_to hG Row.a,mul_sum]
  have h := sum_le_card_nsmul G (fun l => z*(K-1)*∑ P ∈ T with L P = l, P.a) (K*C*M) hsum
  refine (Nat.mul_le_mul_left w h).trans ?_
  rw [smul_eq_mul,← mul_assoc]
  exact Nat.mul_le_mul_right _ hcount

end TruthMines.Results.OddPerfectCubicGap
