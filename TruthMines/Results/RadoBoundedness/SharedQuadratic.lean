module

public import TruthMines.Results.RadoBoundedness.SharedCancellationHeight

/-!
# A quadratic residue forced by a nine-colour obstruction

For primitive signed coefficients let `U` be the product of their three pair gcds.
When nine colours fail, `-(ab+bc+ca)/U²` is integral and is a nonzero square
modulo every prime dividing a coefficient or a two-coefficient sum.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness.SharedQuadratic

open SharedCancellationHeight

private def quad (a b c : ℤ) := a*b+b*c+c*a

private def localSquare (p d : ℕ) (q : ℤ) : Prop :=
  ∃ t k : ℤ, ¬(p : ℤ) ∣ t ∧ -q = (p : ℤ)^(2*d)*(t^2+p*k)

private theorem extract_unit {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ≠ 0) :
    ∃ t : ℤ, a = (p : ℤ)^(vp p a)*t ∧ ¬(p : ℤ) ∣ t := by
  obtain ⟨t, ht⟩ := pow_vp_dvd hp ha
  rw [Nat.cast_pow] at ht
  refine ⟨t, ht, ?_⟩
  rintro ⟨s,hs⟩
  apply not_pow_vp_succ_dvd hp ha
  rw [Nat.cast_pow, pow_succ]
  exact ⟨s, by linear_combination ht + (p : ℤ)^(vp p a)*hs⟩

private theorem pair {p : ℕ} (hp : p.Prime) {a b c : ℤ} (hn : NonRadoThree a b c)
    (hno : ¬AvoidsThree a b c 9)
    (h : (vp p a = 0 ∧ vp p b = 0 ∧ vp p c ≠ 0) ∨
         (vp p a ≠ 0 ∧ vp p b ≠ 0 ∧ vp p c = 0)) :
    let d := min (vp p a) (vp p b) + min (vp p a) (vp p c) + min (vp p b) (vp p c)
    localSquare p d (quad a b c) := by
  obtain ⟨e, hd, hs⟩ : ∃ e, e = vp p a ∧
      min (vp p a) (vp p b) + min (vp p a) (vp p c) + min (vp p b) (vp p c) = e ∧
      2*e < vp p (a+b) := by
    rcases h with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
    · refine ⟨0, ha.symm, by simp [ha,hb], ?_⟩
      by_contra! low
      exact hno (avoidsThree_of_one_pos_vp hp (by decide) hn.h₁ hn.h₂ hn.h₃ hn.h₁₂
        ha hb (Nat.pos_of_ne_zero hc) (by omega))
    · have eq : vp p a = vp p b := by
        rcases lt_trichotomy (vp p a) (vp p b) with lt | eq | gt
        · exact (hno (avoidsThree_swap₁₃ (avoidsThree_swap₂₃ (avoidsThree_mono
            (by decide : 4 ≤ 9) (avoidsThree_of_distinct_vp hp hn.h₃ hn.h₁ hn.h₂
              hc (by omega) lt))))).elim
        · exact eq
        · exact (hno (avoidsThree_swap₁₃ (avoidsThree_mono (by decide : 4 ≤ 9)
            (avoidsThree_of_distinct_vp hp hn.h₃ hn.h₂ hn.h₁ hc (by omega) gt)))).elim
      refine ⟨_, rfl, by simp [eq,hc], ?_⟩
      by_contra! low
      exact hno (avoidsThree_of_two_equal_vp hp (by decide) hn.h₁ hn.h₂ hn.h₃ hn.h₁₂
        hc (Nat.pos_of_ne_zero ha) eq (by omega))
  rw [show min (vp p a) (vp p b) + min (vp p a) (vp p c) + min (vp p b) (vp p c) = e
    from hs.1]
  obtain ⟨t, ht, unit⟩ := extract_unit hp hn.h₁
  rw [←hd] at ht
  have divsum := (pow_dvd_iff_le_vp hp hn.h₁₂ (2*e+1)).mpr hs.2
  rw [Nat.cast_pow, pow_succ] at divsum
  obtain ⟨w, hw⟩ := divsum
  refine ⟨t, -w*(a+c), unit, ?_⟩
  calc
    -quad a b c = a^2-(a+b)*(a+c) := by unfold quad; ring
    _ = ((p : ℤ)^e*t)^2-((p : ℤ)^(2*e)*p*w)*(a+c) := by rw [←ht,←hw]
    _ = _ := by ring

private theorem at_coefficient_prime {p : ℕ} (hp : p.Prime) {a b c : ℤ} (hn : NonRadoThree a b c)
    (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs = 1) (hno : ¬AvoidsThree a b c 9)
    (hdiv : p ∣ a.natAbs*b.natAbs*c.natAbs) :
    localSquare p ((pairProduct a.natAbs b.natAbs c.natAbs).factorization p) (quad a b c) := by
  have A := Int.natAbs_pos.mpr hn.h₁
  have B := Int.natAbs_pos.mpr hn.h₂
  have C := Int.natAbs_pos.mpr hn.h₃
  have ab := Nat.gcd_pos_of_pos_left b.natAbs A
  have ac := Nat.gcd_pos_of_pos_left c.natAbs A
  have bc := Nat.gcd_pos_of_pos_left c.natAbs B
  have low := congrArg (fun n : ℕ => n.factorization p) hg
  simp (disch := positivity) [Nat.factorization_gcd,Finsupp.inf_apply] at low
  have primitive : vp p a=0 ∨ vp p b=0 ∨ vp p c=0 := low
  have pos := (hp.pow_dvd_iff_le_factorization (show a.natAbs*b.natAbs*c.natAbs≠0 by positivity)).mp
    (show p^1 ∣ _ by simpa using hdiv)
  simp (disch := positivity) only [Nat.factorization_mul,Finsupp.add_apply] at pos
  change 1 ≤ vp p a + vp p b + vp p c at pos
  simp (disch := positivity) only [pairProduct,Nat.factorization_mul,Nat.factorization_gcd,
    Finsupp.add_apply,Finsupp.inf_apply]
  change localSquare p (min (vp p a) (vp p b) + min (vp p a) (vp p c) + min (vp p b) (vp p c)) _
  by_cases ha : vp p a = 0 <;> by_cases hb : vp p b = 0 <;> by_cases hc : vp p c = 0
  · omega
  · exact pair hp hn hno (Or.inl ⟨ha,hb,hc⟩)
  · simpa only [min_comm, min_left_comm, min_assoc, add_comm, add_left_comm, add_assoc,
      quad, mul_comm, mul_left_comm, mul_assoc] using
      pair hp (nonRadoThree_swap₂₃ hn) (fun h => hno (avoidsThree_swap₂₃ h)) (Or.inl ⟨ha,hc,hb⟩)
  · simpa only [min_comm, min_left_comm, min_assoc, add_comm, add_left_comm, add_assoc,
      quad, mul_comm, mul_left_comm, mul_assoc] using
      pair hp (nonRadoThree_swap₂₃ (nonRadoThree_swap₁₂ hn))
        (fun h => hno (avoidsThree_swap₁₂ (avoidsThree_swap₂₃ h))) (Or.inr ⟨hb,hc,ha⟩)
  · simpa only [min_comm, min_left_comm, min_assoc, add_comm, add_left_comm, add_assoc,
      quad, mul_comm, mul_left_comm, mul_assoc] using
      pair hp (nonRadoThree_swap₂₃ (nonRadoThree_swap₁₂ hn))
        (fun h => hno (avoidsThree_swap₁₂ (avoidsThree_swap₂₃ h))) (Or.inl ⟨hb,hc,ha⟩)
  · simpa only [min_comm, min_left_comm, min_assoc, add_comm, add_left_comm, add_assoc,
      quad, mul_comm, mul_left_comm, mul_assoc] using
      pair hp (nonRadoThree_swap₂₃ hn) (fun h => hno (avoidsThree_swap₂₃ h)) (Or.inr ⟨ha,hc,hb⟩)
  · exact pair hp hn hno (Or.inr ⟨ha,hb,hc⟩)
  · omega

private theorem support {p a b c : ℕ} (hp : p.Prime) (h : p ∣ pairProduct a b c) :
    p ∣ a*b*c := by
  rcases hp.dvd_mul.mp h with h | h
  · rcases hp.dvd_mul.mp h with h | h
    all_goals exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (h.trans (Nat.gcd_dvd_left ..)) _) _
  · exact dvd_mul_of_dvd_right (h.trans (Nat.gcd_dvd_right ..)) _

private theorem residue {p U : ℕ} (hp : p.Prime) (hU : U ≠ 0) {q D : ℤ}
    (hd : -q = (U : ℤ)^2*D) (h : localSquare p (U.factorization p) q) :
    (D : ZMod p) ≠ 0 ∧ IsSquare (D : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,k,ht,H⟩ := h
  obtain ⟨v,hv,uv⟩ := extract_unit hp (Int.natCast_ne_zero.mpr hU)
  rw [vp_natCast] at hv
  let d := U.factorization p
  have clear : v^2*D = t^2+p*k := by
    apply (mul_right_inj' (pow_ne_zero (2*d) (Int.natCast_ne_zero.mpr hp.ne_zero))).mp
    calc
      (p : ℤ)^(2*d)*(v^2*D) = ((p : ℤ)^d*v)^2*D := by ring
      _ = -q := by rw [←hv,hd]
      _ = _ := H
  have modEq := congrArg (fun x : ℤ => (x : ZMod p)) clear
  push_cast at modEq
  simp only [ZMod.natCast_self,zero_mul,add_zero] at modEq
  have tv : (t : ZMod p) ≠ 0 := fun h => ht ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h)
  have vv : (v : ZMod p) ≠ 0 := fun h => uv ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h)
  refine ⟨?_, (t : ZMod p)/v, ?_⟩
  · intro zero
    rw [zero,mul_zero] at modEq
    exact (pow_ne_zero 2 tv) modEq.symm
  · field_simp
    linear_combination modEq

private theorem at_pair_sum {p : ℕ} {a b c : ℤ} (h : (p : ℤ) ∣ a+b)
    (unit : ¬(p : ℤ) ∣ a) : localSquare p 0 (quad a b c) := by
  obtain ⟨w,hw⟩ := h
  refine ⟨a, -w*(a+c), unit, ?_⟩
  simp only [mul_zero, pow_zero, one_mul]
  unfold quad
  linear_combination -(a+c)*hw

/-- In a primitive nine-colour obstruction the negative quadratic symmetric sum
is `U² D`, where `U` is the product of the three pair gcds. At every prime
dividing a coefficient or a pair sum, `D` reduces to a nonzero square. -/
theorem exists_square_residue_of_not_avoids_nine {a b c : ℤ} (hn : NonRadoThree a b c)
    (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs = 1) (hno : ¬AvoidsThree a b c 9) :
    ∃ D : ℤ, -(a*b+b*c+c*a) = ((pairProduct a.natAbs b.natAbs c.natAbs : ℕ) : ℤ)^2*D ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a*b*c*((a+b)*(b+c)*(c+a)) →
        (D : ZMod p) ≠ 0 ∧ IsSquare (D : ZMod p) := by
  let U := pairProduct a.natAbs b.natAbs c.natAbs
  have A := Int.natAbs_pos.mpr hn.h₁
  have B := Int.natAbs_pos.mpr hn.h₂
  have upos : 0 < U := Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ A)
    (Nat.gcd_pos_of_pos_left _ A)) (Nat.gcd_pos_of_pos_left _ B)
  let q := quad a b c
  have dvd : ((U^2 : ℕ) : ℤ) ∣ -q := by
    by_cases hq : -q = 0
    · simp [hq]
    rw [Int.natCast_dvd]
    apply (Nat.factorization_le_iff_dvd (by positivity) (Int.natAbs_ne_zero.mpr hq)).mp
    intro p
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    by_cases prime : p.Prime
    swap
    · simp [Nat.factorization_eq_zero_of_not_prime _ prime]
    by_cases h : p ∣ U
    swap
    · simp [Nat.factorization_eq_zero_of_not_dvd h]
    obtain ⟨t,k,_,eq⟩ := at_coefficient_prime prime hn hg hno (support prime h)
    apply (pow_dvd_iff_le_vp prime hq _).mp
    rw [Nat.cast_pow]
    exact ⟨_,eq⟩
  rw [Nat.cast_pow] at dvd
  obtain ⟨D,hd⟩ := dvd
  refine ⟨D,hd,?_⟩
  intro p hp h
  apply residue hp upos.ne' hd
  by_cases hZ : p ∣ a.natAbs*b.natAbs*c.natAbs
  · exact at_coefficient_prime hp hn hg hno hZ
  have hu : ¬p ∣ U := fun H => hZ (support hp H)
  rw [Nat.factorization_eq_zero_of_not_dvd hu]
  have prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have nz : ¬(p : ℤ) ∣ a*b*c := by simpa only [Int.natCast_dvd,Int.natAbs_mul] using hZ
  have sums := (prime.dvd_mul.mp h).resolve_left nz
  rcases prime.dvd_mul.mp sums with h | h
  · rcases prime.dvd_mul.mp h with h | h
    · exact at_pair_sum h (fun d => nz (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _))
    · have ub : ¬(p : ℤ) ∣ b := fun d => nz (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _)
      simpa only [q,quad,add_comm,add_left_comm,add_assoc] using at_pair_sum (c := a) h ub
  · have uc : ¬(p : ℤ) ∣ c := fun d => nz (dvd_mul_of_dvd_right d _)
    simpa only [q,quad,add_comm,add_left_comm,add_assoc] using at_pair_sum (c := b) h uc

end TruthMines.RadoBoundedness.SharedQuadratic
