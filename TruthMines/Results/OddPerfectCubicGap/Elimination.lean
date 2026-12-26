module

public import TruthMines.Results.OddPerfectCubicGap.Heights

/-!
# Comparing the two orders of approximation

The long power and the shorter power can be eliminated at the prime and at its
full multiplicity. In the first comparison we must rule out an exact identity
of powers. In the second one parity already does this.
-/

@[expose] public section

namespace TruthMines.Results.OddPerfectCubicGap

private theorem weighted_pow {m w x y : ℤ}
    (h : w*x ≡ w*y [ZMOD m]) (n : ℕ) :
    w*x^n ≡ w*y^n [ZMOD m] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc]
    refine (ih.mul_right x).trans ?_
    simpa only [mul_right_comm w y (y^n), mul_right_comm w x (y^n)] using
      h.mul_right (y^n)

private theorem compare_residues {r a D W A m u j x y c : ℕ} {C : ℤ}
    (hW : 0 < W) (hLong : m ∣ W*(r^D+A))
    (hC : C * (r : ℤ)^a ≡ 1 [ZMOD (m : ℤ)]) (hc : |C| = c)
    (he : u*D + y = j*a + x) (hne : r^x ≠ A^u * c^j * r^y) :
    m ≤ W*(r^x + A^u*c^j*r^y) := by
  have hw : (W : ℤ)*(r : ℤ)^D ≡ (W : ℤ)*(-(A : ℤ)) [ZMOD (m : ℤ)] := by
    have hh := Int.natCast_dvd_natCast.mpr hLong
    push_cast at hh
    symm
    rw [Int.modEq_iff_dvd, mul_neg,sub_neg_eq_add,← mul_add]
    exact hh
  have hh : (W : ℤ)*(r : ℤ)^x ≡
      (W : ℤ)*((-(A : ℤ))^u * C^j * (r : ℤ)^y) [ZMOD (m : ℤ)] := by
    have hs := (hC.pow j).symm.mul_left ((W : ℤ)*(r : ℤ)^x)
    rw [one_pow,mul_one,mul_pow,← pow_mul,mul_comm a j] at hs
    have hl := (weighted_pow hw u).mul_right (C^j * (r : ℤ)^y)
    rw [← pow_mul,mul_comm D u] at hl
    have hpow : (r : ℤ)^(u*D) * (r : ℤ)^y =
        (r : ℤ)^(j*a) * (r : ℤ)^x := by rw [← pow_add, he, pow_add]
    refine hs.trans ?_
    convert hl using 1
    · linear_combination -(W : ℤ)*C^j*hpow
    · ring
  have heq : |(-(A : ℤ))^u * C^j * (r : ℤ)^y| = ((A^u*c^j*r^y : ℕ) : ℤ) := by
    simp only [abs_mul, abs_pow, abs_neg, hc, abs_of_nonneg (Int.natCast_nonneg _),
      Nat.cast_mul, Nat.cast_pow]
  have hne' : (r : ℤ)^x ≠ (-(A : ℤ))^u * C^j * (r : ℤ)^y := by
    intro he'
    apply hne
    have ht := congrArg (fun z : ℤ => |z|) he'
    rw [heq, abs_of_nonneg (by positivity)] at ht
    exact_mod_cast ht
  have hd := Int.modEq_iff_dvd.mp hh.symm
  rw [← mul_sub] at hd
  have hb := abs_ge_modulus hd (mul_ne_zero (by positivity) (sub_ne_zero.mpr hne'))
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg W)] at hb
  have hs := hb.trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (Int.natCast_nonneg W))
  rw [heq,abs_of_nonneg (by positivity)] at hs
  exact_mod_cast hs

private theorem length_prime {x D : ℕ} (hx : 1 < x) (hD : 2 ≤ D)
    (h : (series x D).Prime) : D.Prime := by
  refine Nat.prime_def_lt'.mpr ⟨hD, ?_⟩
  intro d hd hlt hdvd
  obtain ⟨l,hl⟩ := hdvd
  have hl' : 1 < l := by
    by_contra! hle
    exact hlt.not_ge (hl.le.trans (by simpa using Nat.mul_le_mul_left d hle))
  have aux {z e : ℕ} (hz : 1 ≤ z) (he : 1 < e) : 1 < series z e := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
    exact (Nat.one_le_pow _ _ hz).trans_lt (series_large _ (by omega))
  rw [hl,series_mul hx] at h
  have hm := Nat.dvd_prime h |>.mp (dvd_mul_right (series x d) (series (x^d) l))
  rcases hm with he | he
  · exact (aux hx.le hd).ne' he
  · exact (lt_mul_of_one_lt_right (series_pos _ (by omega : 0 < d))
      (aux (Nat.one_le_pow _ _ hx.le) hl')).ne he

namespace Frame
variable (F : Frame)

/-- If `A` is an `r`-power, reduction modulo `S` forces the cofactor to be one. -/
theorem power_case {x : ℕ} (h : F.A ∣ F.r^x) : F.A = 1 ∧ F.D.Prime := by
  obtain ⟨v,-,hv⟩ := (Nat.dvd_prime_pow F.primeR).mp h
  have hmod : F.r^F.D ≡ 1 [MOD F.S] := by
    rw [← series_eq F.r2.le, F.equation]
    simpa only [mul_left_comm (F.r-1) F.S] using
      (Nat.ModEq.modulus_mul_add (m := F.S) (a := (F.r-1)*F.q) (b := 1))
  have h₁ : F.A^F.D ≡ 1 [MOD F.S] := by
    rw [hv,← pow_mul,mul_comm v F.D,pow_mul]
    simpa using hmod.pow v
  have h₂ : (F.A : ℤ) ≡ -1 [ZMOD (F.S : ℤ)] := by
    symm
    rw [Int.modEq_iff_dvd,sub_neg_eq_add]
    exact_mod_cast (show F.S ∣ F.A+1 by rw [F.A_eq]; exact dvd_mul_right _ _)
  have he := (h₂.pow F.D).symm.trans (by
    simpa only [Nat.cast_pow,Nat.cast_one] using Int.natCast_modEq_iff.mpr h₁ :
      (F.A : ℤ)^F.D ≡ 1 [ZMOD (F.S : ℤ)])
  rw [F.oddD.neg_pow,one_pow,Int.modEq_iff_dvd] at he
  have htwo : F.S ∣ 2 := by norm_num at he; exact_mod_cast he
  have hs : F.S = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp htwo with ht | ht
    · exact ht
    have hr : F.r ≡ 1 [MOD 2] := Nat.odd_iff.mp F.oddR
    have hc := series_mod_one hr F.D
    rw [F.equation,ht] at hc
    exact False.elim ((Nat.not_even_iff_odd.mpr F.oddD)
      (even_iff_two_dvd.mpr ((hc.dvd_iff (dvd_refl _)).mp (dvd_mul_right _ _))))
  constructor
  · have hh := F.A_eq
    rw [hs,one_mul] at hh
    by_cases h0 : v = 0
    · simp [hv,h0]
    · have hge : F.r ≤ F.A := hv.symm ▸ Nat.le_self_pow h0 _
      omega
  · apply length_prime F.r2 (by have := F.length; omega)
    simpa [F.equation,hs] using F.primeQ

end Frame
namespace Row
variable {F : Frame} (P : Row F)

/-- Eliminate `r` at the full prime power. Parity excludes cancellation. -/
theorem full_comparison {u j x y : ℕ} (hj : 0 < j) (he : u*F.D + y = j*P.a + x) :
    P.p^P.n ≤ F.W*(F.r^x + F.A^u*(P.k*P.p)^j*F.r^y) := by
  have hc : |(P.k : ℤ)*(1-P.p)| = ((P.k*(P.p-1) : ℕ) : ℤ) := by
    rw [P.lift_abs]
    have := P.p2
    zify [this.le]
  have hC := P.short_lifted
  have hne : F.r^x ≠ F.A^u*(P.k*(P.p-1))^j*F.r^y := by
    intro heq
    have hh : Even (P.p-1) := by
      obtain ⟨l,hl⟩ := P.odd
      exact ⟨l,by omega⟩
    have hpp := ((hh.mul_left P.k).pow_of_ne_zero hj.ne').mul_left (F.A^u)
    apply Nat.not_even_iff_odd.mpr (F.oddR.pow (n := x))
    rw [heq]
    exact hpp.mul_right _
  have aux := compare_residues F.hW P.long (C := (P.k : ℤ)*(1-P.p))
    (by push_cast; exact hC) hc he hne
  exact aux.trans (by gcongr; exact Nat.sub_le _ _)

/-- Eliminate `r` at the prime. A short relation cannot be an identity,
even in the case of a unit cofactor. -/
theorem prime_comparison {u j x y : ℕ} (hu : 0 < u) (hshort : u < P.a)
    (hj : 0 < j) (he : u*F.D + y = j*P.a + x) :
    P.p ≤ F.W*(F.r^x + F.A^u*P.k^j*F.r^y) := by
  have hc := Int.natCast_modEq_iff.mpr P.short
  push_cast at hc
  apply compare_residues F.hW (P.pdvd.trans P.long) hc
    (abs_of_nonneg (Int.natCast_nonneg _)) he
  intro heq
  have hd : F.A ∣ F.r^x := by
    rw [heq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ hu.ne') _) _
  obtain ⟨hA,hD⟩ := F.power_case hd
  have hd' : P.k ∣ F.r^x := by
    rw [heq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ hj.ne') _) _
  obtain ⟨v,-,hv⟩ := (Nat.dvd_prime_pow F.primeR).mp hd'
  have h0 : v = 0 := by
    by_contra hn
    exact P.reduced (hv.symm ▸ dvd_pow_self _ hn)
  rw [hA, hv, h0, pow_zero,one_pow,one_pow,one_mul,one_mul] at heq
  have hxy := Nat.pow_right_injective F.r2 heq
  have hdvd : F.D ∣ j*P.a := by rw [show j*P.a = u*F.D by omega]; exact dvd_mul_left _ _
  have hlt : j < F.D := by
    apply Nat.lt_of_mul_lt_mul_right (a := P.a)
    have hmul := Nat.mul_lt_mul_of_pos_right hshort F.hD
    nlinarith
  rcases hD.dvd_mul.mp hdvd with hjd | had
  · exact hlt.not_ge (Nat.le_of_dvd hj hjd)
  · exact P.haD.not_ge (Nat.le_of_dvd P.ha had)

end Row
end TruthMines.Results.OddPerfectCubicGap
