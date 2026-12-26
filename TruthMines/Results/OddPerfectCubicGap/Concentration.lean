module

public import TruthMines.Results.OddPerfectCubicGap.Elimination

/-!
# An individual contribution and a pure contribution

A row contributing at least a fraction `1/H` of the length forces a polynomial
bound on that length. For large bases a row with unit cofactor has a second,
sharper bound involving its own length.
-/

@[expose] public section

namespace TruthMines.Results.OddPerfectCubicGap.Row
variable {F : Frame} (P : Row F)

private theorem comparison_size {L H u j x y c : ℕ}
    (hL : 0 < L) (hH : 0 < H) (hu : u ≤ L) (hj : j ≤ L*H)
    (hc : 1 ≤ c) :
    F.W*(F.r^x + F.A^u*(P.k*c)^j*F.r^y) ≤
      F.r^(max x y + 5*F.b*L*H) * c^(L*H) := by
  have hr := F.primeR.pos
  have hb : 2^F.b ≤ F.r^F.b := Nat.pow_le_pow_left F.r2 _
  have hA : F.A^u ≤ F.r^((F.b+1)*L) := by
    rw [pow_mul,pow_succ]
    exact (Nat.pow_le_pow_left
      (F.A_le.trans (Nat.mul_le_mul_right _ hb)) _).trans (Nat.pow_le_pow_right (by positivity) hu)
  have hk : (P.k*c)^j ≤ F.r^(F.b*(L*H)) * c^(L*H) := by
    rw [pow_mul, ← mul_pow]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (P.hkW.trans (F.W_le.trans hb))) _).trans
      (Nat.pow_le_pow_right (by positivity) hj)
  have h₁ : F.r^x ≤
      F.r^((F.b+1)*L) * (F.r^(F.b*(L*H)) * c^(L*H)) * F.r^(max x y) :=
    (Nat.pow_le_pow_right hr (le_max_left _ _)).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h₂ : F.A^u*(P.k*c)^j*F.r^y ≤
      F.r^((F.b+1)*L) * (F.r^(F.b*(L*H)) * c^(L*H)) * F.r^(max x y) :=
    Nat.mul_le_mul (Nat.mul_le_mul hA hk) (Nat.pow_le_pow_right hr (le_max_right _ _))
  have hbL : F.b*L ≤ F.b*L*H := Nat.le_mul_of_pos_right _ hH
  have hLb : L ≤ F.b*L := Nat.le_mul_of_pos_left _ F.hb
  have hbl : F.b ≤ F.b*L := Nat.le_mul_of_pos_right _ hL
  calc
    _ ≤ F.r^F.b * (F.r * (F.r^((F.b+1)*L) *
        (F.r^(F.b*(L*H)) * c^(L*H)) * F.r^(max x y))) := by
      apply Nat.mul_le_mul (F.W_le.trans hb)
      apply le_trans (add_le_add h₁ h₂)
      rw [← two_mul]
      exact Nat.mul_le_mul_right _ F.r2
    _ = F.r^(max x y + (F.b+1)*L + F.b*(L*H) + F.b + 1) * c^(L*H) := by
      simp only [pow_add]
      ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_right hr
      have := F.hb
      nlinarith only [hbL,hLb,hbl,this]

/-- At the higher precision a concentrated row must have a short length. -/
private theorem short_length {H : ℕ} (h : F.D ≤ H*P.a) (hH : 0 < H)
    (ha : 128*F.b*H < P.a) : P.n < 16*H := by
  obtain ⟨u,j,x,y,-,hu,hj,hj',he,hx,hy⟩ :=
    close_exponents P.ha P.haD.le (by decide : 0 < 4) h
  have hh := (P.full_comparison hj he).trans
    (P.comparison_size (by decide) hH hu hj' P.p2.le)
  let z := max x y + 5*F.b*4*H
  have hz : 2*(z+1) ≤ P.a := by
    have hp := Nat.mul_pos F.hb hH
    unfold z
    rw [show 5*F.b*4*H = 20*(F.b*H) by ring]
    simp only [mul_assoc] at *
    omega
  have hlow : F.r^P.a < F.r^(z+1) * P.p^(4*H) := by
    refine P.upper'.trans_le ?_
    have h' := Nat.mul_le_mul F.r2 hh
    rw [pow_succ]
    exact h'.trans_eq (by unfold z; ring)
  have hsmall : F.r^P.a < P.p^(8*H) := by
    apply Nat.lt_of_mul_lt_mul_left (a := F.r^P.a)
    calc
      _ = (F.r^P.a)^2 := (sq _).symm
      _ < (F.r^(z+1) * P.p^(4*H))^2 :=
        (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr hlow
      _ = F.r^(2*(z+1)) * P.p^(8*H) := by
        rw [mul_pow,← pow_mul,← pow_mul,mul_comm (z+1),show 4*H*2 = 8*H by ring]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right F.primeR.pos hz)
  have hb : F.b ≤ P.a := by
    have := Nat.le_mul_of_pos_right F.b hH
    nlinarith
  have hk : P.k ≤ F.r^P.a := P.hkW.trans (F.W_le.trans
    ((Nat.pow_le_pow_left F.r2 _).trans (Nat.pow_le_pow_right F.primeR.pos hb)))
  apply (Nat.pow_lt_pow_iff_right P.p2).mp
  calc
    _ < _ := P.lower
    _ ≤ F.r^P.a * F.r^P.a := Nat.mul_le_mul_right _ hk
    _ < P.p^(8*H) * P.p^(8*H) :=
      Nat.mul_lt_mul_of_lt_of_le hsmall hsmall.le (pow_pos P.prime.pos _)
    _ = _ := by rw [← pow_add]; ring_nf

/-- A single supplier accounting for at least `D/H` copies forces a bound
independent of both primes. -/
theorem concentration {H : ℕ} (hH : 0 < H) (h : F.D ≤ H*P.a) :
    F.D ≤ 8192*F.b*H^4 := by
  have hp := Nat.mul_pos F.hb hH
  have hH' : 128*F.b*H ≤ 8192*F.b*H^3 := by
    have := Nat.pow_le_pow_right hH (by decide : 1 ≤ 3)
    rw [pow_one] at this
    nlinarith [Nat.mul_le_mul_left F.b this]
  suffices hh : P.a ≤ 8192*F.b*H^3 by
    exact h.trans ((Nat.mul_le_mul_left H hh).trans_eq (by ring))
  by_cases ha : P.a ≤ 128*F.b*H
  · exact ha.trans hH'
  have hn := P.short_length h hH (by omega)
  obtain ⟨u,j,x,y,hu,hu',hj,hj',he,hx,hy⟩ :=
    close_exponents P.ha P.haD.le (by positivity : 0 < 32*H) h
  have hua : u < P.a := by
    have := Nat.le_mul_of_pos_left H F.hb
    nlinarith
  have hh := P.prime_comparison hu hua hj he
  have ht := P.comparison_size (x := x) (y := y) (c := 1) (by positivity) hH hu' hj' le_rfl
  simp only [mul_one, one_pow] at ht
  have hpow := P.upper'.trans_le (Nat.mul_le_mul F.r2 (Nat.pow_le_pow_left (hh.trans ht) P.n))
  rw [← pow_mul,← pow_succ'] at hpow
  have he' := (Nat.pow_lt_pow_iff_right F.r2).mp hpow
  have hmax : 32*H*max x y ≤ P.a := by
    rcases le_total x y with hxy | hxy
    · rwa [max_eq_right hxy]
    · rwa [max_eq_left hxy]
  have hlen := Nat.mul_le_mul_left (max x y + 5*F.b*(32*H)*H) hn.le
  have hpos : 0 < F.b*H^3 := Nat.mul_pos F.hb (pow_pos hH _)
  nlinarith only [he',hmax,hlen,hpos]

/-- For a unit cofactor, a single Euclidean division suffices when the
base is large. The remainder term can then be absorbed. -/
theorem large_base (hk : P.k = 1) (he : ¬P.p ∣ F.W*(F.D+F.S))
    (hr : (4*F.W*F.S)^9 ≤ F.r) : 4*P.a*P.n ≤ 9*F.D := by
  have ha : 2 ≤ P.a := by
    by_contra! h
    have := P.ha
    have h₀ := P.short
    rw [hk,one_mul,show P.a = 1 by omega,pow_one] at h₀
    exact he (Nat.modEq_zero_iff_dvd.mp
      ((((series_mod_one h₀ F.D).add_right F.S).mul_left F.W).symm.trans
        (Nat.modEq_zero_iff_dvd.mpr (P.pdvd.trans P.receives))))
  let j := F.D/P.a
  let t := F.D%P.a
  have hj : 0 < j := Nat.div_pos P.haD.le P.ha
  have hd : 1*F.D + 0 = j*P.a + t := by
    rw [one_mul,add_zero]
    exact (Nat.div_add_mod' _ _).symm
  have hh := P.full_comparison hj hd
  rw [hk,one_mul,pow_one,pow_zero,mul_one] at hh
  have h₁ : 4*F.W*F.r^t ≤ F.r^P.a := calc
    _ ≤ F.r*F.r^t := Nat.mul_le_mul_right _
      ((Nat.le_mul_of_pos_right _ F.hS).trans
        ((Nat.le_self_pow (by decide : 9 ≠ 0) _).trans hr))
    _ ≤ _ := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right F.primeR.pos (Nat.mod_lt _ P.ha)
  have h₂ : F.r^P.a ≤ 4*F.W*F.S * F.r * P.p^j := by
    have hA : F.A ≤ F.S * F.r := by have := F.linear_eq; omega
    have h' := Nat.mul_le_mul_right (P.p^j) (Nat.mul_le_mul_left F.W hA)
    nlinarith only [h',h₁,hh,P.upper']
  have hs : F.r^(9*P.a) ≤ F.r^10 * P.p^(9*j) := by
    rw [mul_comm 9 P.a,pow_mul,mul_comm 9 j,pow_mul]
    refine (Nat.pow_le_pow_left h₂ _).trans ?_
    rw [mul_pow,mul_pow,show F.r^10 = F.r*F.r^9 by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)
  have hl := P.lower
  rw [hk,one_mul] at hl
  have he' : 9*P.a*P.n ≤ 10*P.n + P.a*(9*j) := by
    apply (Nat.pow_le_pow_iff_right F.r2).mp
    rw [pow_add,pow_mul _ (9*P.a),pow_mul _ 10,pow_mul _ P.a]
    refine (Nat.pow_le_pow_left hs _).trans ?_
    rw [mul_pow,← pow_mul P.p,mul_comm (9*j),pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl.le _)
  have hj' : j*P.a ≤ F.D := Nat.div_mul_le_self _ _
  nlinarith only [he',hj',Nat.mul_le_mul_right P.n ha]

end TruthMines.Results.OddPerfectCubicGap.Row
