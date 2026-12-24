module

public import TruthMines.Core.NumberTheory.Sieve.BetaSieve.Geometry
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Quantitative fundamental-lemma error estimates

The symmetric products of first-failure primes are bounded by the
factorial-weighted powers of their total mass. Combining the Euler-product
dimension hypothesis and the geometric restriction on the least prime
then gives an exponentially summable error in the number of primes.
-/
@[expose] public section

namespace TruthMines.Core.NumberTheory.Sieve.BetaSieve

open Finset
open scoped Classical

/-- The standard Euler-product dimension condition, with uniform constant K
at the sieving endpoint. -/
def HasSieveDimension (P:Finset ℕ) (g:ℕ→ℝ) (z K κ:ℝ) : Prop :=
  ∀ w:ℝ, 2≤w → w≤z →
    sieveProduct P g w≤K*(Real.log z/Real.log w)^κ*sieveProduct P g z

theorem sieveProduct_pos (P:Finset ℕ) (g:ℕ→ℝ) (t:ℝ)
    (hg:∀ p∈P,g p<1) : 0<sieveProduct P g t :=
  prod_pos fun p hp=>sub_pos.mpr (hg p (mem_filter.mp hp).1)

theorem sieveProduct_antitone (P:Finset ℕ) (g:ℕ→ℝ)
    (hg:∀ p∈P,0≤g p ∧ g p<1) : Antitone (sieveProduct P g) := by
  intro x y hxy
  unfold sieveProduct
  refine prod_le_prod_of_subset_of_le_one₀ ?_ ?_ ?_
  · intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.trans_le hxy⟩
  · intro p hp
    linarith [(hg p (mem_filter.mp hp).1).2]
  · intro p hp _
    linarith [(hg p (mem_filter.mp hp).1).1]

private theorem prime_mass_le_log_ratio (P:Finset ℕ) (g:ℕ→ℝ) (w z:ℝ)
    (hP:∀ p∈P,(p:ℝ)<z) (hg:∀ p∈P,0≤g p ∧ g p<1) :
    ∑ p∈P.filter (fun p:ℕ=>w≤(p:ℝ)),g p≤
      Real.log (sieveProduct P g w)-Real.log (sieveProduct P g z) := by
  classical
  let A:=P.filter (fun p:ℕ=>w≤(p:ℝ))
  let B:=P.filter (fun p:ℕ=>(p:ℝ)<w)
  have hfilter:P.filter (fun p:ℕ=>(p:ℝ)<z)=P := filter_eq_self.mpr hP
  have hAB:A∪B=P := by
    ext p
    simp only [A,B,mem_union,mem_filter]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩)<;>exact h
    · intro h
      rcases le_or_gt w (p:ℝ) with hp|hp
      · exact Or.inl ⟨h,hp⟩
      · exact Or.inr ⟨h,hp⟩
  have hd:Disjoint A B := disjoint_left.mpr fun p hp hq=>
    (not_lt.mpr (mem_filter.mp hp).2) (mem_filter.mp hq).2
  have hpos:∀ p∈P,0<1-g p := fun p hp=>sub_pos.mpr (hg p hp).2
  have hsum : ∑ p∈A,g p≤ -∑ p∈A,Real.log (1-g p) := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun p hp=>?_
    have h := Real.log_le_sub_one_of_pos (hpos p (mem_filter.mp hp).1)
    linarith
  unfold sieveProduct
  rw [hfilter,Real.log_prod (fun p hp=>(hpos p hp).ne'),
    Real.log_prod (fun p hp=>(hpos p (mem_filter.mp hp).1).ne')]
  have he : (∑ p∈P,Real.log (1-g p))=(∑ p∈A,Real.log (1-g p))+(∑ p∈B,Real.log (1-g p)) := by
    rw [← hAB,sum_union hd]
  rw [he]
  change (∑ p∈A,g p)≤(∑ p∈B,Real.log (1-g p))-
    ((∑ p∈A,Real.log (1-g p))+(∑ p∈B,Real.log (1-g p)))
  linarith

private theorem first_two_binomial_terms {x y:ℝ} (hx:0≤x) (hy:0≤y) (n:ℕ) :
    x^(n+1)+(n+1:ℕ)*(x^n*y)≤(x+y)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n.succ+1=n+1+1 by omega,pow_succ (x+y) (n+1)]
    have h1 := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
    have h2 : 0≤(n+1:ℕ)*x^n*y^2 := by positivity
    push_cast at *
    simp only [pow_succ x (n+1),pow_succ x n] at *
    nlinarith only [h1,h2]

private theorem factorial_symmetric_sum_le (P:Finset ℕ) (g:ℕ→ℝ)
    (hg:∀ p∈P,0≤g p) (r:ℕ) :
    (r.factorial:ℝ)*(∑ S∈P.powersetCard r,∏ p∈S,g p)≤
      (∑ p∈P,g p)^r := by
  classical
  induction P using Finset.induction_on generalizing r with
  | empty =>
    cases r with
    | zero => simp
    | succ r =>
      rw [powersetCard_eq_empty.mpr (by simp),sum_empty,mul_zero]
      positivity
  | @insert p P hp ih =>
    cases r with
    | zero => simp
    | succ r =>
      have hgP:∀ q∈P,0≤g q:=fun q hq=>hg q (mem_insert_of_mem hq)
      have hgp:0≤g p:=hg p (mem_insert_self _ _)
      have h1:=ih hgP (r+1)
      have h2:=ih hgP r
      have hd : Disjoint (P.powersetCard (r+1)) ((P.powersetCard r).image (insert p)) := by
        refine disjoint_left.mpr fun S hS hS'=>?_
        obtain ⟨T,hT,rfl⟩:=mem_image.mp hS'
        exact hp ((mem_powersetCard.mp hS).1 (mem_insert_self _ _))
      rw [powersetCard_succ_insert hp, sum_union hd, sum_image]
      · have himage :
          (∑ S∈P.powersetCard r,∏ q∈insert p S,g q) =
            g p*(∑ S∈P.powersetCard r,∏ q∈S,g q) := by
          rw [mul_sum]
          refine sum_congr rfl fun S hS=>prod_insert
            (fun h=>hp ((mem_powersetCard.mp hS).1 h))
        rw [himage,sum_insert hp, mul_add,Nat.factorial_succ,Nat.cast_mul]
        have h3 := mul_le_mul_of_nonneg_left h2 (show 0≤(r.succ:ℝ)*g p by positivity)
        have h4 := first_two_binomial_terms (sum_nonneg hgP) hgp r
        rw [Nat.factorial_succ,Nat.cast_mul] at h1
        rw [add_comm (g p) (∑ q∈P,g q)]
        push_cast at *
        nlinarith only [h1,h3,h4]
      · intro S hS T hT he
        have h := congrArg (fun U:Finset ℕ=>U.erase p) he
        rwa [erase_insert (fun h=>hp ((mem_powersetCard.mp hS).1 h)),
          erase_insert (fun h=>hp ((mem_powersetCard.mp hT).1 h))] at h


/-- The small positive exponent in the dimension bound after r steps. -/
noncomputable def betaExponent (κ:ℝ) (β:ℕ) : ℝ := -κ*Real.log (betaRatio β)

theorem betaExponent_nonneg {κ:ℝ} {β:ℕ} (hκ:0≤κ) (hβ:2≤β) :
    0≤betaExponent κ β := by
  have h:=Real.log_nonpos (betaRatio_pos hβ).le (betaRatio_lt_one hβ).le
  unfold betaExponent
  nlinarith

private theorem cutoff_bounds {z:ℝ} {β r:ℕ} (hz:2≤z) (hβ:2≤β) :
    let w:=max 2 (z^(betaRatio β^r))
    2≤w ∧ w≤z ∧ betaRatio β^r*Real.log z≤Real.log w := by
  dsimp
  have hz0:0<z := by linarith
  have hα:0<betaRatio β := betaRatio_pos hβ
  have he:betaRatio β^r≤1 := pow_le_one₀ hα.le (betaRatio_lt_one hβ).le
  refine ⟨le_max_left _ _,max_le hz ?_,?_⟩
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤z) he
  · rw [← Real.log_rpow hz0]
    exact Real.log_le_log (Real.rpow_pos_of_pos hz0 _) (le_max_right _ _)

private theorem dimension_at_cutoff {P:Finset ℕ} {g:ℕ→ℝ} {z K κ:ℝ}
    {β r:ℕ} (hz:2≤z) (hK:1≤K) (hκ:0≤κ) (hβ:2≤β)
    (hg:∀ p∈P,0≤g p ∧ g p<1) (hP:∀ p∈P,(p:ℝ)<z)
    (hdim:HasSieveDimension P g z K κ) :
    let w:=max 2 (z^(betaRatio β^r))
    sieveProduct P g w≤K*Real.exp (betaExponent κ β*r)*sieveProduct P g z ∧
      (∑ p∈P.filter (fun p:ℕ=>w≤(p:ℝ)),g p)≤Real.log K+betaExponent κ β*r := by
  let w:=max 2 (z^(betaRatio β^r))
  let a:=betaExponent κ β
  have hw : 2≤w ∧ w≤z ∧ betaRatio β^r*Real.log z≤Real.log w :=
    cutoff_bounds hz hβ
  have hα : 0<betaRatio β := betaRatio_pos hβ
  have hlw : 0<Real.log w := Real.log_pos (by linarith [hw.1])
  have hlz : 0<Real.log z := Real.log_pos (by linarith)
  have hrat : Real.log z/Real.log w≤(betaRatio β^r)⁻¹ := by
    apply (div_le_iff₀ hlw).mpr
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ (pow_pos hα _)).mpr (by simpa only [mul_comm] using hw.2.2)
  have hpower : (Real.log z/Real.log w)^κ≤Real.exp (a*r) := by
    calc
      _ ≤ ((betaRatio β^r)⁻¹)^κ :=
        Real.rpow_le_rpow (by positivity) hrat hκ
      _ = _ := by
        rw [Real.rpow_def_of_pos (by positivity),Real.log_inv,Real.log_pow]
        unfold a betaExponent
        congr 1
        ring
  have hv : sieveProduct P g w≤K*Real.exp (a*r)*sieveProduct P g z :=
    (hdim w hw.1 hw.2.1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpower (by linarith))
        (sieveProduct_pos P g z fun p hp=>(hg p hp).2).le)
  refine ⟨hv,?_⟩
  have hlog := Real.log_le_log (sieveProduct_pos P g w fun p hp=>(hg p hp).2) hv
  rw [Real.log_mul (by positivity : K*Real.exp (a*r)≠0)
    (sieveProduct_pos P g z fun p hp=>(hg p hp).2).ne',
    Real.log_mul (by positivity : K≠0) (Real.exp_pos _).ne',Real.log_exp] at hlog
  have hmass:=prime_mass_le_log_ratio P g w z hP hg
  change (∑ p∈P.filter (fun p:ℕ=>w≤(p:ℝ)),g p)≤Real.log K+a*r
  linarith

private theorem exponential_factorial_bound {a K:ℝ} (ha:0≤a) (hK:1≤K)
    (hsmall:(Real.exp 2+1)*a≤1) (r:ℕ) :
    Real.exp (a*r)*(a*r+Real.log K)^r/(r.factorial:ℝ)≤
      Real.exp (Real.exp 2*Real.log K)*Real.exp (-(r:ℝ)) := by
  let c:=Real.exp 2
  let b:=a*r+Real.log K
  have hb:0≤b := add_nonneg (by positivity) (Real.log_nonneg hK)
  have hc:0<c := Real.exp_pos _
  have hf:0<(r.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos r
  have ht:=Real.pow_div_factorial_le_exp (c*b) (mul_nonneg hc.le hb) r
  rw [mul_pow,show c=Real.exp 2 from rfl,← Real.exp_nat_mul] at ht
  change Real.exp ((r:ℝ)*2)*b^r/(r.factorial:ℝ)≤Real.exp (c*b) at ht
  have he : Real.exp (a*r)*b^r/(r.factorial:ℝ)≤Real.exp (c*b+a*r-2*r) := by
    have hmul:=mul_le_mul_of_nonneg_left ht (show 0≤Real.exp (a*r-2*r) by positivity)
    convert hmul using 1
    · rw [← mul_div_assoc,← mul_assoc,← Real.exp_add]
      congr 1
      ring_nf
    · rw [← Real.exp_add]
      congr 1
      ring
  have hsmall' : (c+1)*a≤1 := hsmall
  have hbound : c*b+a*r-2*r≤c*Real.log K-r := by
    have hmul:=mul_le_mul_of_nonneg_right hsmall' (show 0≤(r:ℝ) by positivity)
    unfold b
    nlinarith only [hmul]
  exact he.trans (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by simpa only [sub_eq_add_neg] using hbound))

private theorem error_fixed_length {P:Finset ℕ} {g:ℕ→ℝ} {z s K κ:ℝ}
    {β parity r:ℕ} (hz:2≤z) (hs:(β:ℝ)≤s) (hK:1≤K) (hκ:0≤κ)
    (hβ:2≤β) (hpar:parity≤1) (hsmall:(Real.exp 2+1)*betaExponent κ β≤1)
    (hg:∀ p∈P,0≤g p ∧ g p<1) (hP:∀ p∈P,2≤p ∧ (p:ℝ)<z)
    (hdim:HasSieveDimension P g z K κ) :
    let T:=(P.powerset.filter (critical (betaBad (z^s) β parity) ∅)).filter (fun S=>S.card=r)
    (∑ S∈T,(∏ p∈S,g p)*sieveProduct P g (leastPrime S))≤
      K*Real.exp (Real.exp 2*Real.log K)*sieveProduct P g z*Real.exp (-(r:ℝ)) := by
  let T:=(P.powerset.filter (critical (betaBad (z^s) β parity) ∅)).filter (fun S=>S.card=r)
  let w:=max 2 (z^(betaRatio β^r))
  let Q:=P.filter (fun p:ℕ=>w≤(p:ℝ))
  let a:=betaExponent κ β
  have ha:0≤a := betaExponent_nonneg hκ hβ
  have hd := dimension_at_cutoff (r:=r) hz hK hκ hβ hg (fun p hp=>(hP p hp).2) hdim
  have hdimV : sieveProduct P g w≤K*Real.exp (a*r)*sieveProduct P g z := hd.1
  have hdimS : ∑ p∈Q,g p≤Real.log K+a*r := hd.2
  have hz0 : 0<z := by linarith
  have hV0 : 0<sieveProduct P g z := sieveProduct_pos P g z fun p hp=>(hg p hp).2
  have hQg:∀ p∈Q,0≤g p := fun p hp=>(hg p (mem_filter.mp hp).1).1
  have hmem (S:Finset ℕ) (hS:S∈T) : S⊆P ∧ S.card=r ∧ w≤(leastPrime S:ℝ) := by
    have hs1:=mem_filter.mp hS
    have hs2:=mem_filter.mp hs1.1
    have hsub:=mem_powerset.mp hs2.1
    have hcrit:=hs2.2
    have hgeom:=critical_geometry hz hs hβ hpar (fun p hp=>hP p (hsub hp)) hcrit
    have hm:=hP _ (hsub (leastPrime_mem hcrit.1))
    refine ⟨hsub,hs1.2,max_le (by exact_mod_cast hm.1) ?_⟩
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hz0 _) (by exact_mod_cast (show 0<leastPrime S by omega))).mp
    rw [Real.log_rpow hz0,← hs1.2]
    exact hgeom.1.le
  have hsub : T⊆Q.powersetCard r := by
    intro S hS
    obtain ⟨hSP,hr,hwS⟩:=hmem S hS
    refine mem_powersetCard.mpr ⟨?_,hr⟩
    intro p hp
    exact mem_filter.mpr ⟨hSP hp,hwS.trans (by exact_mod_cast leastPrime_le hp)⟩
  have hsum : ∑ S∈Q.powersetCard r,∏ p∈S,g p ≤
      (a*r+Real.log K)^r/(r.factorial:ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos r : 0<(r.factorial:ℝ))).mpr
    rw [mul_comm]
    exact (factorial_symmetric_sum_le Q g hQg r).trans
      (pow_le_pow_left₀ (sum_nonneg hQg) (by linarith only [hdimS]) _)
  have h1 : (∑ S∈T,(∏ p∈S,g p)*sieveProduct P g (leastPrime S))≤
      (K*Real.exp (a*r)*sieveProduct P g z)*(∑ S∈Q.powersetCard r,∏ p∈S,g p) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ S∈T,(K*Real.exp (a*r)*sieveProduct P g z)*(∏ p∈S,g p) := by
        refine sum_le_sum fun S hS=>?_
        obtain ⟨hSP,_,hwS⟩:=hmem S hS
        rw [mul_comm (∏ p∈S,g p)]
        exact mul_le_mul_of_nonneg_right
          ((sieveProduct_antitone P g hg hwS).trans hdimV)
          (prod_nonneg fun p hp=>(hg p (hSP hp)).1)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub
        (fun S hS _=>mul_nonneg (by positivity)
          (prod_nonneg fun p hp=>hQg p ((mem_powersetCard.mp hS).1 hp)))
  have h2 := mul_le_mul_of_nonneg_left hsum
    (show 0≤K*Real.exp (a*r)*sieveProduct P g z by positivity)
  have h3 := mul_le_mul_of_nonneg_left (exponential_factorial_bound ha hK hsmall r)
    (show 0≤K*sieveProduct P g z by positivity)
  exact h1.trans (h2.trans (by convert h3 using 1 <;> ring))

/-- A sufficiently large integral beta depends only on the sieve dimension. -/
theorem exists_betaExponent_small {κ:ℝ} (hκ:0≤κ) :
    ∃ β:ℕ, 2≤β ∧ (Real.exp 2+1)*betaExponent κ β≤1 := by
  obtain ⟨n,hn⟩:=exists_nat_gt ((Real.exp 2+1)*κ)
  let β:=n+2
  have hβ : 2≤β := by omega
  have hb : (1:ℝ)<β := by exact_mod_cast (show 1<β by omega)
  have hb0 : 0<(β:ℝ) := by positivity
  have hratio : (betaRatio β)⁻¹=1+1/((β:ℝ)-1) := by
    unfold betaRatio
    field_simp
    ring
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr (betaRatio_pos hβ))
  rw [Real.log_inv,hratio] at hl
  have hlog : -Real.log (betaRatio β)≤1/((β:ℝ)-1) := by linarith
  refine ⟨β,hβ,?_⟩
  have hmul := mul_le_mul_of_nonneg_left hlog (show 0≤(Real.exp 2+1)*κ by positivity)
  have hb1 : 0<(β:ℝ)-1 := by linarith
  have hn' : (Real.exp 2+1)*κ≤(β:ℝ)-1 := by
    unfold β
    push_cast
    linarith
  unfold betaExponent
  calc
    _ = (Real.exp 2+1)*κ*(-Real.log (betaRatio β)) := by ring
    _ ≤ (Real.exp 2+1)*κ*(1/((β:ℝ)-1)) := hmul
    _ = ((Real.exp 2+1)*κ)/((β:ℝ)-1) := by ring
    _ ≤ 1 := (div_le_iff₀ hb1).mpr (by simpa using hn')

private theorem finite_exp_tail (R:Finset ℕ) (m:ℕ) (hm:∀ r∈R,m≤r) :
    ∑ r∈R,Real.exp (-(r:ℝ))≤Real.exp (-(m:ℝ))*(1-Real.exp (-1))⁻¹ := by
  let U:=R.image (fun r=>r-m)
  have hsum: (∑ r∈R,Real.exp (-(r:ℝ)))=
      Real.exp (-(m:ℝ))*(∑ n∈U,(Real.exp (-1))^n) := by
    rw [mul_sum,sum_image]
    · refine sum_congr rfl fun r hr=>?_
      rw [← Real.exp_nat_mul,← Real.exp_add,Nat.cast_sub (hm r hr)]
      congr 1
      ring
    · intro r hr q hq he
      have hrm:=hm r hr
      have hqm:=hm q hq
      change r-m=q-m at he
      omega
  rw [hsum]
  exact mul_le_mul_of_nonneg_left
    (sum_le_hasSum U (fun n _=>pow_nonneg (Real.exp_pos _).le n)
      (hasSum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))))
    (Real.exp_pos _).le

/-- An explicit uniform error constant for the large-s beta sieve. -/
noncomputable def betaErrorConstant (K:ℝ) (β:ℕ) : ℝ :=
  K*Real.exp (Real.exp 2*Real.log K)*Real.exp β*(1-Real.exp (-1))⁻¹

theorem betaErrorConstant_pos {K:ℝ} (hK:1≤K) (β:ℕ) : 0<betaErrorConstant K β := by
  have h : 0<1-Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  unfold betaErrorConstant
  positivity

/-- Exponentially small first-failure error for every finite sieving set,
with the endpoint dimension condition and a uniform constant. -/
theorem betaError_le {P:Finset ℕ} {g:ℕ→ℝ} {z s K κ:ℝ}
    {β parity:ℕ} (hz:2≤z) (hs:(β:ℝ)≤s) (hK:1≤K) (hκ:0≤κ)
    (hβ:2≤β) (hpar:parity≤1) (hsmall:(Real.exp 2+1)*betaExponent κ β≤1)
    (hg:∀ p∈P,0≤g p ∧ g p<1) (hP:∀ p∈P,2≤p ∧ (p:ℝ)<z)
    (hdim:HasSieveDimension P g z K κ) :
    betaError P (z^s) β parity g≤
      betaErrorConstant K β*Real.exp (-s)*sieveProduct P g z := by
  classical
  let T:=P.powerset.filter (critical (betaBad (z^s) β parity) ∅)
  let R:=T.image Finset.card
  let f (S:Finset ℕ):ℝ:=(∏ p∈S,g p)*sieveProduct P g (leastPrime S)
  let M:=K*Real.exp (Real.exp 2*Real.log K)*sieveProduct P g z
  let m:=Nat.ceil (s-β)
  have hM:0≤M := by
    have hV := sieveProduct_pos P g z fun p hp=>(hg p hp).2
    have hK0:0≤K := by linarith
    unfold M
    positivity
  have hm:∀ r∈R,m≤r := by
    intro r hr
    obtain ⟨S,hS,rfl⟩:=mem_image.mp hr
    have hSP:=mem_powerset.mp (mem_filter.mp hS).1
    have hgeom:=critical_geometry hz hs hβ hpar (fun p hp=>hP p (hSP hp)) (mem_filter.mp hS).2
    exact Nat.ceil_le.mpr (by linarith [hgeom.2])
  have hsum : betaError P (z^s) β parity g≤M*(∑ r∈R,Real.exp (-(r:ℝ))) := by
    change (∑ S∈T,f S)≤_
    rw [← sum_fiberwise_of_maps_to (fun S hS=>mem_image_of_mem Finset.card hS) f,mul_sum]
    exact sum_le_sum fun r _=>error_fixed_length (r:=r) hz hs hK hκ hβ hpar hsmall hg hP hdim
  have hceil : s-(β:ℝ)≤(m:ℝ) := Nat.le_ceil _
  have hExp : Real.exp (-(m:ℝ))≤Real.exp ((β:ℝ)-s) :=
    Real.exp_le_exp.mpr (by linarith)
  have hden : 0<(1-Real.exp (-1))⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
  calc
    _ ≤ _ := hsum
    _ ≤ M*(Real.exp (-(m:ℝ))*(1-Real.exp (-1))⁻¹) :=
      mul_le_mul_of_nonneg_left (finite_exp_tail R m hm) hM
    _ ≤ M*(Real.exp ((β:ℝ)-s)*(1-Real.exp (-1))⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hExp hden.le) hM
    _ = _ := by rw [sub_eq_add_neg,Real.exp_add]; unfold M betaErrorConstant; ring

end TruthMines.Core.NumberTheory.Sieve.BetaSieve
