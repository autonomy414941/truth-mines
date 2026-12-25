module

public import TruthMines.Core.NumberTheory.Sieve.BetaSieve.Error

/-!
# Rosser–Iwaniec fundamental lemma

The two native Möbius weights are independent of the local densities and
of the constant in the sieve dimension condition. The exponential
relative error holds also for small s, by sifting a smaller set for the
upper bound and taking the identically zero lower weight.

References: T. Tao, 254A Notes 4, Lemma 17, equations (20)–(25);
H. Iwaniec and E. Kowalski, Analytic Number Theory, Lemma 6.3.
-/
@[expose] public section

namespace TruthMines.Core.NumberTheory.Sieve.BetaSieve

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

/-- Reduced cutoff used when the original logarithmic level is small. -/
noncomputable def reducedCutoff (z s:ℝ) (β:ℕ) : ℝ :=
  max 2 (z^(s/(β:ℝ)))

/-- Upper Rosser–Iwaniec weight at every real level s≥1. -/
noncomputable def upperWeight (P:Finset ℕ) (z s:ℝ) (β:ℕ) (d:ℕ) : ℝ :=
  if (β:ℝ)≤s then betaWeight P (z^s) β 1 d
  else let w:=reducedCutoff z s β
       betaWeight (P.filter (fun p:ℕ=>(p:ℝ)<w)) (w^β) β 1 d

/-- Lower Rosser–Iwaniec weight at every real level s≥1. -/
noncomputable def lowerWeight (P:Finset ℕ) (z s:ℝ) (β:ℕ) (d:ℕ) : ℝ :=
  if (β:ℝ)≤s then betaWeight P (z^s) β 0 d else 0

/-- Uniform constant for both the unrestricted and reduced-cutoff branches
of the fundamental lemma. -/
noncomputable def fundamentalErrorConstant (K κ:ℝ) (β:ℕ) : ℝ :=
  betaErrorConstant K β +
    (1+(1+betaErrorConstant (K*(β:ℝ)^κ) β)*(K*(β:ℝ)^κ))*Real.exp β

private theorem reducedCutoff_bounds {z s:ℝ} {β:ℕ} (hz:2≤z) (hs:1≤s)
    (hβ:2≤β) (hsβ:s<(β:ℝ)) :
    let w:=reducedCutoff z s β
    2≤w ∧ w≤z ∧ Real.log z/Real.log w≤(β:ℝ) := by
  let w:=reducedCutoff z s β
  have hz0:0<z := by linarith
  have hb0:0<(β:ℝ) := by positivity
  have hsmall:s/(β:ℝ)≤1 := (div_le_iff₀ hb0).mpr (by linarith)
  have hw1:2≤w := le_max_left _ _
  refine ⟨hw1,max_le hz (by simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤z) hsmall),?_⟩
  have hlw:0<Real.log w := Real.log_pos (by linarith)
  apply (div_le_iff₀ hlw).mpr
  have hlog:=Real.log_le_log (Real.rpow_pos_of_pos hz0 (s/β))
    (show z^(s/(β:ℝ))≤w from le_max_right _ _)
  rw [Real.log_rpow hz0] at hlog
  have hmul:=mul_le_mul_of_nonneg_left hlog hb0.le
  rw [← mul_assoc, mul_div_cancel₀ _ hb0.ne'] at hmul
  have hlogz:0≤Real.log z := (Real.log_pos (by linarith)).le
  calc
    Real.log z = 1*Real.log z := by ring
    _ ≤ s*Real.log z := mul_le_mul_of_nonneg_right hs hlogz
    _ ≤ _ := hmul

private theorem product_filter_cutoff (P:Finset ℕ) (g:ℕ→ℝ) (w t:ℝ)
    (ht:t≤w) :
    sieveProduct (P.filter (fun p:ℕ=>(p:ℝ)<w)) g t=sieveProduct P g t := by
  unfold sieveProduct
  rw [filter_filter]
  refine prod_congr ?_ fun _ _=>rfl
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨h,_,htp⟩
    exact ⟨h,htp⟩
  · rintro ⟨h,htp⟩
    exact ⟨h,htp.trans_le ht,htp⟩

private theorem reduced_dimension {P:Finset ℕ} {g:ℕ→ℝ} {z w K κ:ℝ}
    (hw:2≤w) (hwz:w≤z) (hκ:0≤κ) (hK:1≤K)
    (hg:∀ p∈P,0≤g p ∧ g p<1) (hdim:HasSieveDimension P g z K κ)
    {β:ℕ} (hβ:2≤β) (hrat:Real.log z/Real.log w≤(β:ℝ)) :
    let Q:=P.filter (fun p:ℕ=>(p:ℝ)<w)
    let K':=K*(β:ℝ)^κ
    HasSieveDimension Q g w K' κ ∧ sieveProduct P g w≤K'*sieveProduct P g z := by
  let Q:=P.filter (fun p:ℕ=>(p:ℝ)<w)
  let K':=K*(β:ℝ)^κ
  have hV:0<sieveProduct P g z := sieveProduct_pos P g z fun p hp=>(hg p hp).2
  have hVw:0<sieveProduct P g w := sieveProduct_pos P g w fun p hp=>(hg p hp).2
  have hKL:0≤K := by linarith
  have hlw:0<Real.log w := Real.log_pos (by linarith)
  have hlz:0<Real.log z := Real.log_pos (by linarith)
  have hB:=Real.rpow_le_rpow (by positivity) hrat hκ
  have hVu : sieveProduct P g w≤K'*sieveProduct P g z :=
    (hdim w hw hwz).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hB hKL) hV.le)
  refine ⟨?_,hVu⟩
  intro t ht htw
  have hlt:0<Real.log t := Real.log_pos (by linarith)
  rw [product_filter_cutoff P g w t htw,product_filter_cutoff P g w w le_rfl]
  have he : Real.log z/Real.log t=(Real.log z/Real.log w)*(Real.log w/Real.log t) := by
    field_simp
  have h1 : (Real.log z/Real.log t)^κ≤(β:ℝ)^κ*(Real.log w/Real.log t)^κ := by
    rw [he,Real.mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_right hB (by positivity)
  have h2 : K*(Real.log z/Real.log t)^κ*sieveProduct P g z ≤
      K'*(Real.log w/Real.log t)^κ*sieveProduct P g z := by
    have h:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hKL) hV.le
    simpa only [K',mul_assoc] using h
  exact (hdim t ht (htw.trans hwz)).trans (h2.trans (mul_le_mul_of_nonneg_left
    (sieveProduct_antitone P g hg hwz) (by unfold K'; positivity)))

private theorem reduced_K_ge_one {K κ:ℝ} {β:ℕ} (hK:1≤K) (hκ:0≤κ) (hβ:2≤β) :
    1≤K*(β:ℝ)^κ := by
  have hb:1≤(β:ℝ) := by exact_mod_cast (show 1≤β by omega)
  exact hK.trans (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hb hκ))

private theorem sum_divisors_projected (m n:ℕ) (hm:m≠0) (f:ℕ→ℝ)
    (hf:∀ d,¬d∣n→f d=0) :
    (∑ d∈m.divisors,f d)=∑ d∈(m.gcd n).divisors,f d := by
  classical
  rw [← Nat.divisors_filter_dvd_of_dvd hm (Nat.gcd_dvd_left _ _),sum_filter]
  refine sum_congr rfl fun d hd=>?_
  by_cases hdn:d∣n
  · simp only [Nat.dvd_gcd_iff,(Nat.mem_divisors.mp hd).1,hdn,and_self,ite_true]
  · simp [Nat.dvd_gcd_iff,hdn,hf d hdn]

private theorem betaWeight_dvd_zero (P:Finset ℕ) (D:ℝ) (β parity d:ℕ)
    (h:¬d∣∏ p∈P,p) : betaWeight P D β parity d=0 := by
  simp [betaWeight,h]

private theorem betaMean_eq (P:Finset ℕ) (z:ℝ) (hP:∀ p∈P,p.Prime ∧ (p:ℝ)<z) (D:ℝ)
    (β parity:ℕ) (g:ArithmeticFunction ℝ) (hg:g.IsMultiplicative) :
    (∑ d∈(∏ p∈P,p).divisors,betaWeight P D β parity d*g d)=
      sieveProduct P g z-(-1:ℝ)^parity*betaError P D β parity g := by
  rw [betaWeight_main_eq P (fun p hp=>(hP p hp).1) D β parity g hg]
  unfold sieveProduct
  rw [filter_eq_self.mpr fun p hp=>(hP p hp).2]

private theorem betaMean_error (P:Finset ℕ) (z s K κ:ℝ) (β parity:ℕ)
    (hz:2≤z) (hs:(β:ℝ)≤s) (hK:1≤K) (hκ:0≤κ) (hβ:2≤β) (hpar:parity≤1)
    (hsmall:(Real.exp 2+1)*betaExponent κ β≤1)
    (hP:∀ p∈P,p.Prime ∧ (p:ℝ)<z) (g:ArithmeticFunction ℝ) (hgm:g.IsMultiplicative)
    (hg:∀ p∈P,0≤g p ∧ g p<1) (hdim:HasSieveDimension P g z K κ) :
    |(∑ d∈(∏ p∈P,p).divisors,betaWeight P (z^s) β parity d*g d)-sieveProduct P g z|≤
      betaErrorConstant K β*Real.exp (-s)*sieveProduct P g z := by
  rw [betaMean_eq P z hP (z^s) β parity g hgm]
  have he := betaError_nonneg P (z^s) β parity g (fun p hp=>⟨(hg p hp).1,(hg p hp).2.le⟩)
  have h := betaError_le hz hs hK hκ hβ hpar hsmall hg
    (fun p hp=>⟨(hP p hp).1.two_le,(hP p hp).2⟩) hdim
  rw [sub_sub_cancel_left,abs_neg,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg he]
  exact h

private theorem upper_small_mean_eq (P:Finset ℕ) (z s:ℝ) (β:ℕ) (g:ℕ→ℝ)
    (hsβ:¬(β:ℝ)≤s) (hP:∀ p∈P,p.Prime) :
    let w:=reducedCutoff z s β
    let Q:=P.filter (fun p:ℕ=>(p:ℝ)<w)
    (∑ d∈(∏ p∈P,p).divisors,upperWeight P z s β d*g d)=
      ∑ d∈(∏ p∈Q,p).divisors,betaWeight Q (w^β) β 1 d*g d := by
  let w:=reducedCutoff z s β
  let Q:=P.filter (fun p:ℕ=>(p:ℝ)<w)
  have hd:(∏ p∈Q,p)∣∏ p∈P,p := prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
  have hP0 : (∏ p∈P,p)≠0 := (prod_pos fun p hp=>(hP p hp).pos).ne'
  simp only [upperWeight,hsβ,ite_false]
  change (∑ d∈(∏ p∈P,p).divisors,betaWeight Q (w^β) β 1 d*g d)=_
  rw [sum_divisors_projected _ (∏ p∈Q,p) hP0 _
    (fun d h=>by rw [betaWeight_dvd_zero Q _ _ _ _ h,zero_mul]),Nat.gcd_eq_right hd]

private theorem pow_reducedCutoff_eq {z s:ℝ} {β:ℕ} (hz:2≤z) (hβ:2≤β)
    (hw:2≤z^(s/(β:ℝ))) : (reducedCutoff z s β)^β=z^s := by
  have hb0:0<(β:ℝ) := by positivity
  unfold reducedCutoff
  rw [max_eq_right hw,← Real.rpow_natCast,← Real.rpow_mul (by linarith : 0≤z),
    div_mul_cancel₀ _ hb0.ne']

/-- Both weights are genuine signed Möbius coefficients, and have support
only on actual squarefree divisors at level z^s. -/
theorem fundamentalWeights_support (P:Finset ℕ) (z s:ℝ) (β:ℕ)
    (hz:2≤z) (hs:1≤s) (hβ:2≤β)
    (hP:∀ p∈P,p.Prime ∧ (p:ℝ)<z) (d:ℕ) :
    ((upperWeight P z s β d=0) ∨
      (d∣∏ p∈P,p) ∧ (d:ℝ)≤z^s ∧ upperWeight P z s β d=(μ d:ℝ)) ∧
    ((lowerWeight P z s β d=0) ∨
      (d∣∏ p∈P,p) ∧ (d:ℝ)≤z^s ∧ lowerWeight P z s β d=(μ d:ℝ)) := by
  classical
  have hD:z≤z^s := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤z) hs
  by_cases hsβ:(β:ℝ)≤s
  · simp only [upperWeight,lowerWeight,hsβ,ite_true]
    constructor
    · rcases betaWeight_zero_or_moebius P (z^s) β 1 d with h|h
      · exact Or.inl h
      · by_cases he:betaWeight P (z^s) β 1 d=0
        · exact Or.inl he
        · have hb:=betaWeight_support P (z^s) z β 1 d hz hD (by omega) le_rfl hP he
          exact Or.inr ⟨hb.1,hb.2,h⟩
    · rcases betaWeight_zero_or_moebius P (z^s) β 0 d with h|h
      · exact Or.inl h
      · by_cases he:betaWeight P (z^s) β 0 d=0
        · exact Or.inl he
        · have hb:=betaWeight_support P (z^s) z β 0 d hz hD (by omega) (by decide) hP he
          exact Or.inr ⟨hb.1,hb.2,h⟩
  · let w:=reducedCutoff z s β
    let Q:=P.filter (fun p:ℕ=>(p:ℝ)<w)
    simp only [upperWeight,lowerWeight,hsβ,ite_false,true_or,and_true]
    change betaWeight Q (w^β) β 1 d=0 ∨
      (d∣∏ p∈P,p) ∧ (d:ℝ)≤z^s ∧ betaWeight Q (w^β) β 1 d=(μ d:ℝ)
    by_cases he:betaWeight Q (w^β) β 1 d=0
    · exact Or.inl he
    · have hw:=reducedCutoff_bounds hz hs hβ (lt_of_not_ge hsβ)
      have hQ:∀ p∈Q,p.Prime ∧ (p:ℝ)<w :=
        fun p hp=>⟨(hP p (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
      have hww:w≤w^β := by
        have hw1:1≤w := by linarith [hw.1]
        obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le (show 1≤β by omega)
        rw [pow_add,pow_one]
        exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ hw1)
      have hbd:=betaWeight_support Q (w^β) w β 1 d hw.1 hww (by omega) le_rfl hQ he
      have hμ:betaWeight Q (w^β) β 1 d=(μ d:ℝ) :=
        (betaWeight_zero_or_moebius Q (w^β) β 1 d).resolve_left he
      refine Or.inr ⟨hbd.1.trans (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)),?_,hμ⟩
      by_cases hw':2≤z^(s/(β:ℝ))
      · exact hbd.2.trans_eq (pow_reducedCutoff_eq hz hβ hw')
      · have hw2:w=2 := max_eq_left (le_of_not_ge hw')
        have hQempty:Q=∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro p hp
          have hp2:2≤(p:ℝ) := by exact_mod_cast (hQ p hp).1.two_le
          have hlt: (p:ℝ)<w := (hQ p hp).2
          linarith
        rw [hQempty,prod_empty,Nat.dvd_one] at hbd
        rw [hbd.1,Nat.cast_one]
        linarith

/-- The signed weights give simultaneous pointwise lower and upper bounds
for the unsifted-divisor indicator, independent of the local densities. -/
theorem fundamentalWeights_sandwich (P:Finset ℕ) (hP:∀ p∈P,p.Prime)
    (z s:ℝ) (β n:ℕ) (hn:n∣∏ p∈P,p) :
    (∑ d∈n.divisors,lowerWeight P z s β d)≤(if n=1 then 1 else 0:ℝ) ∧
      (if n=1 then 1 else 0:ℝ)≤∑ d∈n.divisors,upperWeight P z s β d := by
  classical
  by_cases hsβ:(β:ℝ)≤s
  · simpa only [upperWeight,lowerWeight,hsβ,ite_true] using
      betaWeight_divisor_sandwich P hP (z^s) β n hn
  · simp only [upperWeight,lowerWeight,hsβ,ite_false,sum_const_zero]
    let w:=reducedCutoff z s β
    let Q:=P.filter (fun p:ℕ=>(p:ℝ)<w)
    have hQ:∀ p∈Q,p.Prime := fun p hp=>hP p (mem_filter.mp hp).1
    have hn0:n≠0 := (prime_product_squarefree P hP).squarefree_of_dvd hn |>.ne_zero
    constructor
    · split_ifs <;> norm_num
    · change (if n=1 then 1 else 0:ℝ)≤∑ d∈n.divisors,betaWeight Q (w^β) β 1 d
      rw [sum_divisors_projected n (∏ p∈Q,p) hn0 _
        (betaWeight_dvd_zero Q (w^β) β 1)]
      have h:= (betaWeight_divisor_sandwich Q hQ (w^β) β (n.gcd (∏ p∈Q,p))
        (Nat.gcd_dvd_right _ _)).2
      refine le_trans ?_ h
      by_cases hn1:n=1
      · simp [hn1]
      · simp only [hn1,ite_false]
        split_ifs <;> norm_num

theorem fundamentalErrorConstant_pos {K κ:ℝ} {β:ℕ}
    (hK:1≤K) (hκ:0≤κ) (hβ:2≤β) :
    0<fundamentalErrorConstant K κ β := by
  have hK':1≤K*(β:ℝ)^κ := reduced_K_ge_one hK hκ hβ
  have hK0:0<K*(β:ℝ)^κ := by linarith
  have h1:=betaErrorConstant_pos hK β
  have h2:=betaErrorConstant_pos hK' β
  unfold fundamentalErrorConstant
  positivity

/-- Both actual Möbius means approximate the Euler product exponentially
in s, with the standard endpoint dimension hypothesis. -/
theorem fundamentalWeights_mean (P:Finset ℕ) (z s K κ:ℝ) (β:ℕ)
    (hz:2≤z) (hs:1≤s) (hK:1≤K) (hκ:0≤κ) (hβ:2≤β)
    (hsmall:(Real.exp 2+1)*betaExponent κ β≤1)
    (hP:∀ p∈P,p.Prime ∧ (p:ℝ)<z) (g:ArithmeticFunction ℝ) (hgm:g.IsMultiplicative)
    (hg:∀ p∈P,0≤g p ∧ g p<1) (hdim:HasSieveDimension P g z K κ) :
    |(∑ d∈(∏ p∈P,p).divisors,upperWeight P z s β d*g d)-sieveProduct P g z|≤
      fundamentalErrorConstant K κ β*Real.exp (-s)*sieveProduct P g z ∧
    |(∑ d∈(∏ p∈P,p).divisors,lowerWeight P z s β d*g d)-sieveProduct P g z|≤
      fundamentalErrorConstant K κ β*Real.exp (-s)*sieveProduct P g z := by
  classical
  let K':=K*(β:ℝ)^κ
  let B:=betaErrorConstant K' β
  let C:=fundamentalErrorConstant K κ β
  let V:=sieveProduct P g z
  have hK':1≤K' := reduced_K_ge_one hK hκ hβ
  have hK'0:0<K' := by linarith
  have hB:0<B := betaErrorConstant_pos hK' β
  have hV:0<V := sieveProduct_pos P g z fun p hp=>(hg p hp).2
  have hCbig:betaErrorConstant K β≤C := by
    change betaErrorConstant K β≤betaErrorConstant K β+
      (1+(1+B)*K')*Real.exp β
    exact le_add_of_nonneg_right (by positivity)
  have hCsmall:(1+(1+B)*K')*Real.exp β≤C := by
    change (1+(1+B)*K')*Real.exp β≤betaErrorConstant K β+
      (1+(1+B)*K')*Real.exp β
    exact le_add_of_nonneg_left (betaErrorConstant_pos hK β).le
  by_cases hsβ:(β:ℝ)≤s
  · simp only [upperWeight,lowerWeight,hsβ,ite_true]
    have hC := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCbig (Real.exp_pos (-s)).le) hV.le
    exact ⟨(betaMean_error P z s K κ β 1 hz hsβ hK hκ hβ le_rfl hsmall hP g hgm hg hdim).trans hC,
      (betaMean_error P z s K κ β 0 hz hsβ hK hκ hβ (by decide) hsmall hP g hgm hg hdim).trans hC⟩
  · let w:=reducedCutoff z s β
    let Q:=P.filter (fun p:ℕ=>(p:ℝ)<w)
    let Vw:=sieveProduct P g w
    have hw:=reducedCutoff_bounds hz hs hβ (lt_of_not_ge hsβ)
    have hQ:∀ p∈Q,p.Prime ∧ (p:ℝ)<w :=
      fun p hp=>⟨(hP p (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
    have hgQ:∀ p∈Q,0≤g p ∧ g p<1 := fun p hp=>hg p (mem_filter.mp hp).1
    have hred := reduced_dimension hw.1 hw.2.1 hκ hK hg hdim hβ hw.2.2
    have hVw : 0<Vw := sieveProduct_pos P g w fun p hp=>(hg p hp).2
    have hVwz : Vw≤K'*V := hred.2
    have hVzw : V≤Vw := sieveProduct_antitone P g hg hw.2.1
    have he := betaMean_error Q w (β:ℝ) K' κ β 1 hw.1 le_rfl hK' hκ hβ le_rfl
      hsmall hQ g hgm hgQ hred.1
    rw [product_filter_cutoff P g w w le_rfl] at he
    have hExp : 1≤Real.exp ((β:ℝ)-s) := Real.one_le_exp_iff.mpr (by linarith [lt_of_not_ge hsβ])
    have hC : (1+(1+B)*K')≤C*Real.exp (-s) := by
      calc
        _ ≤ (1+(1+B)*K')*Real.exp ((β:ℝ)-s) := le_mul_of_one_le_right (by positivity) hExp
        _ = ((1+(1+B)*K')*Real.exp β)*Real.exp (-s) := by rw [sub_eq_add_neg,Real.exp_add,mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right hCsmall (Real.exp_pos _).le
    have hCB : (1+B)*K'≤C*Real.exp (-s) := (le_add_of_nonneg_left (by norm_num : 0≤(1:ℝ))).trans hC
    have hC1 : 1≤C*Real.exp (-s) := (le_add_of_nonneg_right (by positivity)).trans hC
    have hExpβ:Real.exp (-(β:ℝ))≤1 := Real.exp_le_one_iff.mpr (by linarith : -(β:ℝ)≤0)
    rw [upper_small_mean_eq P z s β g hsβ (fun p hp=>(hP p hp).1)]
    simp only [lowerWeight,hsβ,ite_false,zero_mul,sum_const_zero,zero_sub,abs_neg]
    refine ⟨?_,?_⟩
    · let M:=∑ d∈(∏ p∈Q,p).divisors,betaWeight Q (w^β) β 1 d*g d
      have hM : |M-Vw|≤B*Real.exp (-(β:ℝ))*Vw := by
        -- The natural and real powers coincide at the integral beta.
        simpa only [Real.rpow_natCast] using he
      calc
        |M-V| = |(M-Vw)+(Vw-V)| := by ring_nf
        _ ≤ |M-Vw|+|Vw-V| := abs_add_le _ _
        _ ≤ B*Real.exp (-(β:ℝ))*Vw+Vw := by
          rw [abs_of_nonneg (sub_nonneg.mpr hVzw)]
          exact add_le_add hM (by linarith)
        _ ≤ B*Vw+Vw := add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hB.le hExpβ) hVw.le) le_rfl
        _ = (1+B)*Vw := by ring
        _ ≤ (1+B)*(K'*V) := mul_le_mul_of_nonneg_left hVwz (by positivity)
        _ = ((1+B)*K')*V := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCB hV.le
    · change |V|≤C*Real.exp (-s)*V
      rw [abs_of_pos hV]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hC1 hV.le

/-- Rosser–Iwaniec fundamental lemma in its standard uniform order of
quantifiers: a beta depending only on dimension, upper/lower weights
depending only on beta and the level and prime set, and an error constant
depending only on the dimension and endpoint bound. In particular the
weights may be used simultaneously for different multiplicative densities. -/
theorem rosserIwaniec_fundamental_lemma (κ:ℝ) (hκ:0≤κ) :
    ∃ β:ℕ, 2≤β ∧ (∀ K:ℝ,1≤K→0<fundamentalErrorConstant K κ β) ∧
      ∀ (P:Finset ℕ) (z s:ℝ), 2≤z → 1≤s →
        (∀ p∈P,p.Prime ∧ (p:ℝ)<z) →
        (∀ d:ℕ,
          ((upperWeight P z s β d=0) ∨
            (d∣∏ p∈P,p) ∧ (d:ℝ)≤z^s ∧ upperWeight P z s β d=(μ d:ℝ)) ∧
          ((lowerWeight P z s β d=0) ∨
            (d∣∏ p∈P,p) ∧ (d:ℝ)≤z^s ∧ lowerWeight P z s β d=(μ d:ℝ))) ∧
        (∀ n:ℕ,n∣∏ p∈P,p →
          (∑ d∈n.divisors,lowerWeight P z s β d)≤(if n=1 then 1 else 0:ℝ) ∧
          (if n=1 then 1 else 0:ℝ)≤∑ d∈n.divisors,upperWeight P z s β d) ∧
        (∀ (K:ℝ),1≤K→∀ (g:ArithmeticFunction ℝ),g.IsMultiplicative →
          (∀ p∈P,0≤g p ∧ g p<1) → HasSieveDimension P g z K κ →
          |(∑ d∈(∏ p∈P,p).divisors,upperWeight P z s β d*g d)-sieveProduct P g z|≤
            fundamentalErrorConstant K κ β*Real.exp (-s)*sieveProduct P g z ∧
          |(∑ d∈(∏ p∈P,p).divisors,lowerWeight P z s β d*g d)-sieveProduct P g z|≤
            fundamentalErrorConstant K κ β*Real.exp (-s)*sieveProduct P g z) := by
  obtain ⟨β,hβ,hsmall⟩:=exists_betaExponent_small hκ
  refine ⟨β,hβ,fun K hK=>fundamentalErrorConstant_pos hK hκ hβ,?_⟩
  intro P z s hz hs hP
  exact ⟨fundamentalWeights_support P z s β hz hs hβ hP,
    fun n hn=>fundamentalWeights_sandwich P (fun p hp=>(hP p hp).1) z s β n hn,
    fun K hK g hgm hg hdim=>fundamentalWeights_mean P z s K κ β hz hs hK hκ hβ hsmall hP g hgm hg hdim⟩

end TruthMines.Core.NumberTheory.Sieve.BetaSieve
