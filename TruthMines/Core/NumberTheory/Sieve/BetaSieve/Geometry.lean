module

public import TruthMines.Core.NumberTheory.Sieve.BetaSieve.Weights

/-!
# Size and first-failure geometry of beta weights

The previous tested prefix controls a skipped parity. Repeated application
of this inequality bounds every first-failure prime from below; this is
the geometric decay of the residual logarithmic level used in the
fundamental lemma.
-/
@[expose] public section

namespace TruthMines.Core.NumberTheory.Sieve.BetaSieve

open Finset
open scoped Classical

private theorem upperPrefix_leastPrime (S:Finset ℕ) : upperPrefix S (leastPrime S)=S :=
  filter_eq_self.mpr fun _ hp=>leastPrime_le hp

private theorem leastPrime_upperPrefix {S:Finset ℕ} {p:ℕ} (hp:p∈S) :
    leastPrime (upperPrefix S p)=p := by
  have hp' : p∈upperPrefix S p := mem_filter.mpr ⟨hp,le_rfl⟩
  exact le_antisymm (leastPrime_le hp') (mem_filter.mp (leastPrime_mem ⟨p,hp'⟩)).2

private theorem upperPrefix_erase_least {S:Finset ℕ} {p:ℕ}
    (hp:p∈S.erase (leastPrime S)) :
    upperPrefix (S.erase (leastPrime S)) p=upperPrefix S p := by
  have hlt : leastPrime S < p :=
    lt_of_le_of_ne (leastPrime_le (mem_erase.mp hp).2) (Ne.symm (mem_erase.mp hp).1)
  ext q
  simp only [upperPrefix,mem_filter,mem_erase]
  constructor
  · rintro ⟨⟨_,hq⟩,hqp⟩
    exact ⟨hq,hqp⟩
  · rintro ⟨hq,hqp⟩
    exact ⟨⟨(hlt.trans_le hqp).ne',hq⟩,hqp⟩

private theorem prime_power_factor_ge_one {p β:ℕ} (hp:2≤p) :
    (1:ℝ)≤(p:ℝ)^β :=
  one_le_pow₀ (by exact_mod_cast (show 1≤p by omega))

private theorem prime_power_factor_ge_self {p β:ℕ} (hp:2≤p) (hβ:1≤β) :
    (p:ℝ)≤(p:ℝ)^β := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hβ
  rw [pow_add,pow_one]
  exact le_mul_of_one_le_right (by positivity) (prime_power_factor_ge_one hp)

private theorem test_product_bound {S:Finset ℕ} {D:ℝ} {β parity:ℕ}
    (hne:S.Nonempty) (hpar:S.card%2=parity) (h:¬betaBad D β parity S) :
    (∏ p∈S,(p:ℝ))*(leastPrime S:ℝ)^β≤D := by
  exact le_of_not_gt fun hgt=>h ⟨hne,hpar,hgt⟩

private theorem surviving_product_le (S:Finset ℕ) (D z:ℝ) (β parity:ℕ)
    (hz:2≤z) (hDz:z≤D) (hβ:1≤β) (hpar:parity≤1)
    (hp:∀ p∈S,2≤p ∧ (p:ℝ)<z)
    (hs:survives (betaBad D β parity) ∅ S) :
    (∏ p∈S,(p:ℝ))≤D := by
  classical
  by_cases hne:S.Nonempty
  · let m := leastPrime S
    have hm:m∈S := leastPrime_mem hne
    by_cases htest:S.card%2=parity
    · have h := test_product_bound hne htest (by simpa [m,upperPrefix_leastPrime] using hs m hm)
      exact (le_mul_of_one_le_right (by positivity) (prime_power_factor_ge_one (hp m hm).1)).trans h
    · let T := S.erase m
      by_cases ht:T.Nonempty
      · let q := leastPrime T
        have hq:q∈T := leastPrime_mem ht
        have hqS:q∈S := mem_of_mem_erase hq
        have hmq:m<q := lt_of_le_of_ne (leastPrime_le hqS) (Ne.symm (mem_erase.mp hq).1)
        have hprefix : upperPrefix S q=T := by
          rw [← upperPrefix_erase_least (show q∈S.erase (leastPrime S) from hq)]
          exact upperPrefix_leastPrime T
        have hpT:T.card%2=parity := by
          have hc : T.card+1=S.card := card_erase_add_one hm
          omega
        have hbound := test_product_bound ht hpT (by simpa only [empty_union,hprefix] using hs q hqS)
        rw [← mul_prod_erase S (fun p : ℕ => (p:ℝ)) hm]
        change (m:ℝ)*(∏ p∈T,(p:ℝ))≤D
        have hle : (m:ℝ)≤(q:ℝ)^β :=
          (by exact_mod_cast hmq.le : (m:ℝ)≤(q:ℝ)).trans (prime_power_factor_ge_self (hp q hqS).1 hβ)
        have hmul := mul_le_mul_of_nonneg_left hle (show 0≤∏ p∈T,(p:ℝ) by positivity)
        rw [mul_comm (∏ p∈T,(p:ℝ)) (m:ℝ)] at hmul
        exact hmul.trans hbound
      · have he : T=∅ := not_nonempty_iff_eq_empty.mp ht
        rw [← mul_prod_erase S (fun p : ℕ => (p:ℝ)) hm]
        change (m:ℝ)*(∏ p∈T,(p:ℝ))≤D
        rw [he,prod_empty,mul_one]
        exact (hp m hm).2.le.trans hDz
  · rw [not_nonempty_iff_eq_empty.mp hne,prod_empty]
    linarith

/-- The actual native Möbius beta weight vanishes outside the sieve level
and the divisors of the prime product. -/
theorem betaWeight_support (P:Finset ℕ) (D z:ℝ) (β parity d:ℕ)
    (hz:2≤z) (hDz:z≤D) (hβ:1≤β) (hpar:parity≤1)
    (hP:∀ p∈P,p.Prime ∧ (p:ℝ)<z) (hw:betaWeight P D β parity d≠0) :
    d∣∏ p∈P,p ∧ (d:ℝ)≤D := by
  classical
  have hcond : d∣∏ p∈P,p ∧ survives (betaBad D β parity) ∅ d.primeFactors := by
    by_contra h
    exact hw (by simp [betaWeight,h])
  have hPP : ∀ p∈P,p.Prime := fun p hp=>(hP p hp).1
  have hprod0 : (∏ p∈P,p)≠0 := (prod_pos fun p hp=>(hPP p hp).pos).ne'
  have hsq : Squarefree d :=
    (prime_product_squarefree P hPP).squarefree_of_dvd hcond.1
  have hsub : d.primeFactors⊆P := by
    have h := Nat.primeFactors_mono hcond.1 hprod0
    rw [Nat.primeFactors_prod hPP] at h
    exact h
  refine ⟨hcond.1,?_⟩
  have h := surviving_product_le d.primeFactors D z β parity hz hDz hβ hpar
    (fun p hp=> ⟨(hPP p (hsub hp)).two_le,(hP p (hsub hp)).2⟩) hcond.2
  rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hsq] at h
  exact h

/-- The primes strictly preceding p in decreasing order. -/
private def above (S:Finset ℕ) (p:ℕ) : Finset ℕ := S.filter fun q=>p<q

private theorem upperPrefix_eq_insert_above {S:Finset ℕ} {p:ℕ} (hp:p∈S) :
    upperPrefix S p=insert p (above S p) := by
  ext q
  simp only [upperPrefix,above,mem_filter,mem_insert]
  constructor
  · rintro ⟨hq,hpq⟩
    rcases eq_or_lt_of_le hpq with h|h
    · exact Or.inl h.symm
    · exact Or.inr ⟨hq,h⟩
  · rintro (rfl|⟨hq,h⟩)
    · exact ⟨hp,le_rfl⟩
    · exact ⟨hq,h.le⟩

private theorem above_eq_prefix {S:Finset ℕ} {p:ℕ} (hne:(above S p).Nonempty) :
    above S p=upperPrefix S (leastPrime (above S p)) := by
  have hmin := (mem_filter.mp (leastPrime_mem hne)).2
  ext q
  change q∈S.filter (fun q=>p<q) ↔ q∈S.filter (fun q=>leastPrime (above S p)≤q)
  simp only [mem_filter]
  constructor
  · rintro ⟨hq,hpq⟩
    exact ⟨hq,leastPrime_le (mem_filter.mpr ⟨hq,hpq⟩)⟩
  · rintro ⟨hq,hq'⟩
    exact ⟨hq,hmin.trans_le hq'⟩

private theorem proper_prefix_least_lt {S:Finset ℕ} {p:ℕ} (hne:S.Nonempty)
    (hp:leastPrime S<p) : upperPrefix S p≠S := by
  intro h
  have hm:leastPrime S∈upperPrefix S p := h.symm ▸ leastPrime_mem hne
  exact (not_le.mpr hp) (mem_filter.mp hm).2

private theorem prod_above_pow_le {S:Finset ℕ} {D z:ℝ} {β parity p:ℕ}
    (hD:z^β≤D) (hpar:parity≤1)
    (hS:∀ q∈S,2≤q ∧ (q:ℝ)<z)
    (hc:critical (betaBad D β parity) ∅ S) (hp:p∈S)
    (hmin:leastPrime S<p) :
    (∏ q∈above S p,(q:ℝ))*(p:ℝ)^β≤D := by
  classical
  let A:=above S p
  let U:=upperPrefix S p
  have hA : p∉A := by simp [A,above]
  have hU : U=insert p A := upperPrefix_eq_insert_above hp
  by_cases htest:U.card%2=parity
  · have hbound := test_product_bound (show U.Nonempty from ⟨p,mem_filter.mpr ⟨hp,le_rfl⟩⟩)
      htest (by simpa only [empty_union] using hc.2.2 p hp (proper_prefix_least_lt hc.1 hmin))
    have hleast : leastPrime U=p := leastPrime_upperPrefix hp
    rw [hleast,hU,prod_insert hA] at hbound
    change (∏ q∈A,(q:ℝ))*(p:ℝ)^β≤D
    have hle : (∏ q∈A,(q:ℝ))≤(p:ℝ)*∏ q∈A,(q:ℝ) :=
      le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1≤p from (Nat.le_of_lt (Nat.lt_of_lt_of_le (by decide) (hS p hp).1))))
    exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans hbound
  · by_cases hne:A.Nonempty
    · let q:=leastPrime A
      have hq:q∈A := leastPrime_mem hne
      have hqS:q∈S := (mem_filter.mp hq).1
      have hpq:p<q := (mem_filter.mp hq).2
      have hAq:A=upperPrefix S q := above_eq_prefix hne
      have hcnt:U.card=A.card+1 := by rw [hU,card_insert_of_notMem hA]
      have hparA:A.card%2=parity := by omega
      have hpass : ¬ betaBad D β parity A := by
        rw [hAq]
        exact (by simpa only [empty_union] using hc.2.2 q hqS (proper_prefix_least_lt hc.1 (hmin.trans hpq)) : ¬ betaBad D β parity (upperPrefix S q))
      have hbound := test_product_bound hne hparA hpass
      change (∏ t∈A,(t:ℝ))*(p:ℝ)^β≤D
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast hpq.le) _) (by positivity)).trans hbound
    · have hAempty : A=∅ := not_nonempty_iff_eq_empty.mp hne
      change (∏ q∈A,(q:ℝ))*(p:ℝ)^β≤D
      rw [hAempty,prod_empty,one_mul]
      exact (pow_le_pow_left₀ (by positivity) (hS p hp).2.le _).trans hD


/-- The fraction of the logarithmic level remaining after a tested or
skipped proper prefix step. -/
noncomputable def betaRatio (β:ℕ) : ℝ := 1-1/(β:ℝ)

theorem betaRatio_pos {β:ℕ} (hβ:2≤β) : 0<betaRatio β := by
  have hb : (1:ℝ)<β := by exact_mod_cast (show 1<β by omega)
  unfold betaRatio
  have hd : 1/(β:ℝ)<1 := (div_lt_iff₀ (by positivity : 0<(β:ℝ))).mpr (by simpa using hb)
  linarith

theorem betaRatio_lt_one {β:ℕ} (hβ:2≤β) : betaRatio β<1 := by
  unfold betaRatio
  have h : 0<1/(β:ℝ) := by positivity
  linarith

private theorem log_prod_above_bound {S:Finset ℕ} {D z:ℝ} {β parity p:ℕ}
    (hD:z^β≤D) (hpar:parity≤1)
    (hS:∀ q∈S,2≤q ∧ (q:ℝ)<z)
    (hc:critical (betaBad D β parity) ∅ S) (hp:p∈S)
    (hmin:leastPrime S<p) :
    (∑ q∈above S p,Real.log q)+(β:ℝ)*Real.log p≤Real.log D := by
  have hpos : ∀ q∈above S p,0<(q:ℝ) := fun q hq=>by
    exact_mod_cast (show 0<q from (by have := (hS q (mem_filter.mp hq).1).1; omega))
  have hp0 : 0<(p:ℝ) := by exact_mod_cast (show 0<p by have := (hS p hp).1; omega)
  have h := Real.log_le_log (mul_pos (prod_pos hpos) (pow_pos hp0 _))
    (prod_above_pow_le hD hpar hS hc hp hmin)
  rw [Real.log_mul (prod_pos hpos).ne' (pow_pos hp0 _).ne',
    Real.log_prod (fun q hq=>(hpos q hq).ne'),Real.log_pow] at h
  exact h

private theorem residual_log_bound {S:Finset ℕ} {D z:ℝ} {β parity:ℕ}
    (hD:z^β≤D) (hpar:parity≤1) (hβ:2≤β)
    (hS:∀ q∈S,2≤q ∧ (q:ℝ)<z) (hc:critical (betaBad D β parity) ∅ S)
    (T:Finset ℕ) (hT:T⊆S.erase (leastPrime S))
    (hclosed:∀ p∈T, above S p⊆T) :
    betaRatio β^T.card*Real.log D≤Real.log D-∑ q∈T,Real.log q := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hne:T.Nonempty
    · let p:=leastPrime T
      let U:=T.erase p
      have hp:p∈T := leastPrime_mem hne
      have hp' := mem_erase.mp (hT hp)
      have hlt : leastPrime S<p := lt_of_le_of_ne (leastPrime_le hp'.2) hp'.1.symm
      have hU : U⊂T := erase_ssubset hp
      have hsub : U⊆S.erase (leastPrime S) := hU.1.trans hT
      have hcl : ∀ q∈U,above S q⊆U := by
        intro q hq r hr
        have hqT : q∈T := mem_of_mem_erase hq
        have hrT : r∈T := hclosed q hqT hr
        have hqr : q<r := (mem_filter.mp hr).2
        exact mem_erase.mpr ⟨((leastPrime_le hqT).trans_lt hqr).ne',hrT⟩
      have hprev := ih U hU hsub hcl
      have habove : above S p=U := by
        apply le_antisymm
        · intro q hq
          exact mem_erase.mpr ⟨(mem_filter.mp hq).2.ne',hclosed p hp hq⟩
        · intro q hq
          have hqT := mem_erase.mp hq
          exact mem_filter.mpr ⟨(mem_erase.mp (hT hqT.2)).2,
            lt_of_le_of_ne (leastPrime_le hqT.2) hqT.1.symm⟩
      have hstep := log_prod_above_bound hD hpar hS hc hp'.2 hlt
      rw [habove] at hstep
      have hb0 : 0<(β:ℝ) := by positivity
      have hα : 0≤betaRatio β := (betaRatio_pos hβ).le
      have hstep' : betaRatio β*(Real.log D-∑ q∈U,Real.log q)≤
          Real.log D-(Real.log p+∑ q∈U,Real.log q) := by
        unfold betaRatio
        -- Multiply by the positive beta; the inequality is precisely hstep.
        have he : (1-1/(β:ℝ))*(Real.log D-∑ q∈U,Real.log q)*β =
            ((β:ℝ)-1)*(Real.log D-∑ q∈U,Real.log q) := by
          field_simp
        apply (le_of_mul_le_mul_right ?_ hb0)
        rw [he]
        nlinarith [hstep]
      have hcU:U.card+1=T.card := card_erase_add_one hp
      rw [← hcU,pow_succ,← add_sum_erase T _ hp]
      change betaRatio β^U.card*betaRatio β*Real.log D≤
        Real.log D-(Real.log p+∑ q∈U,Real.log q)
      calc
        _ = betaRatio β*(betaRatio β^U.card*Real.log D) := by ring
        _ ≤ betaRatio β*(Real.log D-∑ q∈U,Real.log q) :=
          mul_le_mul_of_nonneg_left hprev hα
        _ ≤ _ := hstep'
    · rw [not_nonempty_iff_eq_empty.mp hne,card_empty,pow_zero,one_mul,sum_empty,sub_zero]

/-- At a first failure of length r, the least prime is strictly larger than
z raised to the r-th power of the residual ratio. The length also exceeds
s-beta. Both statements apply to either parity. -/
theorem critical_geometry {S:Finset ℕ} {z s:ℝ} {β parity:ℕ}
    (hz:2≤z) (hs:(β:ℝ)≤s) (hβ:2≤β) (hpar:parity≤1)
    (hS:∀ q∈S,2≤q ∧ (q:ℝ)<z)
    (hc:critical (betaBad (z^s) β parity) ∅ S) :
    betaRatio β^S.card*Real.log z<Real.log (leastPrime S) ∧
      s<(S.card:ℝ)+β := by
  classical
  have hz0:0<z := by linarith
  have hlz:0<Real.log z := Real.log_pos (by linarith)
  have hD0 : 0<z^s := Real.rpow_pos_of_pos hz0 _
  have hD : z^β≤z^s := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hs
  let m:=leastPrime S
  let T:=S.erase m
  have hm:m∈S := leastPrime_mem hc.1
  have hm0:0<(m:ℝ) := by exact_mod_cast (show 0<m by have := (hS m hm).1; omega)
  have hT : T⊆S.erase (leastPrime S) := Subset.rfl
  have hcl : ∀ p∈T,above S p⊆T := by
    intro p hp q hq
    have hlt:m<p := lt_of_le_of_ne (leastPrime_le (mem_erase.mp hp).2) (mem_erase.mp hp).1.symm
    exact mem_erase.mpr ⟨(hlt.trans (mem_filter.mp hq).2).ne',(mem_filter.mp hq).1⟩
  have hres := residual_log_bound hD hpar hβ hS hc T hT hcl
  have hbad : betaBad (z^s) β parity S := by simpa using hc.2.1
  have hfail := Real.log_lt_log hD0 hbad.2.2
  have hpos : ∀ q∈S,0<(q:ℝ) := fun q hq=>by
    exact_mod_cast (show 0<q by have := (hS q hq).1; omega)
  rw [Real.log_mul (prod_pos hpos).ne' (pow_pos hm0 _).ne',
    Real.log_prod (fun q hq=>(hpos q hq).ne'),Real.log_pow,
    Real.log_rpow hz0] at hfail
  rw [Real.log_rpow hz0] at hres
  have hcT:T.card+1=S.card := card_erase_add_one hm
  have hα : 0<betaRatio β := betaRatio_pos hβ
  have hb0:0<(β:ℝ) := by positivity
  have hsum : ∑ q∈S,Real.log q ≤ (S.card:ℝ)*Real.log z := by
    calc
      _ ≤ ∑ _q∈S,Real.log z := sum_le_sum fun q hq=>Real.log_le_log (hpos q hq) (hS q hq).2.le
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  refine ⟨?_,?_⟩
  · rw [← add_sum_erase S _ hm] at hfail
    have h1 : betaRatio β^T.card*((β:ℝ)*Real.log z)≤
        betaRatio β^T.card*(s*Real.log z) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hlz.le) (by positivity)
    have h2 : betaRatio β^T.card*((β:ℝ)*Real.log z) <
        ((β:ℝ)+1)*Real.log m := by
      have h := h1.trans hres
      change betaRatio β^T.card*((β:ℝ)*Real.log z)≤s*Real.log z-∑ q∈T,Real.log q at h
      linarith
    rw [← hcT,pow_succ]
    have hαb:betaRatio β*((β:ℝ)+1)≤β := by
      unfold betaRatio
      apply (le_of_mul_le_mul_right ?_ hb0)
      field_simp
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left hαb
      (show 0≤betaRatio β^T.card*Real.log z by positivity)
    apply lt_of_mul_lt_mul_right _ (show 0≤(β:ℝ)+1 by positivity)
    calc
      _ = (betaRatio β^T.card*Real.log z)*(betaRatio β*((β:ℝ)+1)) := by ring
      _ ≤ _ := h3
      _ < _ := by linarith only [h2]
  · have hlogle:Real.log m≤Real.log z := Real.log_le_log hm0 (hS m hm).2.le
    have hmul := mul_le_mul_of_nonneg_left hlogle (show 0≤(β:ℝ) by positivity)
    have h : s*Real.log z<((S.card:ℝ)+β)*Real.log z := by
      linarith [hfail,hsum,hmul]
    exact lt_of_mul_lt_mul_right h hlz.le

end TruthMines.Core.NumberTheory.Sieve.BetaSieve
