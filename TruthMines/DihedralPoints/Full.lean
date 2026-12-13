import TruthMines.SquarefulTriples.Squareful

/-!
# Canonical coefficients of full numbers

A positive k-full integer factors as a k-th power times a coefficient
whose nonzero prime exponents lie strictly between k and 2k.
-/

namespace DihedralPoints

/-- Each prime dividing the number occurs to exponent at least k. -/
def Full (k n : ℕ) : Prop := ∀ p : ℕ, Nat.Prime p → p ∣ n → p^k ∣ n

def Residual (k n : ℕ) : Prop :=
  ∀ p : ℕ, n.factorization p = 0 ∨ k < n.factorization p ∧ n.factorization p < 2*k

variable {k n a x p : ℕ}

lemma residual_one (k : ℕ) : Residual k 1 := fun p => Or.inl (by simp)

lemma Residual.dvd (h : Residual k a) (ha : 0 < a) (hp : p.Prime) (hd : p ∣ a) :
    p^(k+1) ∣ a := by
  rw [hp.pow_dvd_iff_le_factorization ha.ne']
  have := (hp.dvd_iff_one_le_factorization ha.ne').mp hd
  specialize h p
  omega

lemma Residual.full (h : Residual k a) (ha : 0 < a) (x : ℕ) : Full k (a*x^k) := by
  intro p hp hd
  rcases hp.dvd_mul.mp hd with hl|hr
  · exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega : k ≤ k+1)).trans
      (h.dvd ha hp hl)) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hr) _) _

lemma Full.remove (h : Full k n) (hp : p.Prime) (hd : p ∣ n)
    (he : n.factorization p = k ∨ 2*k ≤ n.factorization p) (hn : 0 < n) :
    Full k (n / p^k) := by
  have hh := h p hp hd
  have hm := Nat.mul_div_cancel' hh
  intro q hq hq'
  by_cases e : q = p
  · subst q
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos k)).mp
    rw [hm,← pow_add,hp.pow_dvd_iff_le_factorization hn.ne']
    have hy : p^(k+1) ∣ n := by
      rw [pow_succ,← hm]
      exact mul_dvd_mul_left _ hq'
    have hh' := (hp.pow_dvd_iff_le_factorization hn.ne').mp hy
    omega
  · have hc := ((Nat.coprime_primes hq hp).mpr e).pow_left k |>.pow_right k
    exact hc.dvd_of_dvd_mul_left (by rw [hm]; exact h q hq (hq'.trans (Nat.div_dvd_of_dvd hh)))

theorem Full.factor (hk : 0 < k) (hn : 0 < n) (h : Full k n) :
    ∃ (a x : ℕ), 0 < a ∧ 0 < x ∧ Residual k a ∧ a*x^k = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hr : Residual k n
    · exact ⟨n,1,hn,one_pos,hr,by simp⟩
    unfold Residual at hr
    push Not at hr
    obtain ⟨p,hp,he⟩ := hr
    have hpr : p.Prime := by
      by_contra ht
      exact hp (Nat.factorization_eq_zero_of_not_prime _ ht)
    have hd := (hpr.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
    have hu := h p hpr hd
    have hl := (hpr.pow_dvd_iff_le_factorization hn.ne').mp hu
    have hq := h.remove hpr hd (by omega) hn
    have ht := Nat.div_lt_self hn (one_lt_pow₀ hpr.one_lt hk.ne')
    have hv := Nat.pos_of_mul_pos_left (show 0 < p^k * (n/p^k) by
      rwa [Nat.mul_div_cancel' hu])
    obtain ⟨a,x,ha,hx,hb,hm⟩ := ih _ ht hv hq
    refine ⟨a,p*x,ha,Nat.mul_pos hpr.pos hx,hb,?_⟩
    rw [mul_pow,mul_left_comm,hm,Nat.mul_div_cancel' hu]

end DihedralPoints
