/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.RelativeSpectrumResponse
public import TruthMines.Results.YangMills4DMassGap.ClusterDiameterBudget
import Mathlib.Tactic

/-! # Differentiated macroscopic cluster expansion

Cluster labels carry their genuine nonempty block-site supports
and their specified size (including total tree length when that
is the chosen size). Their log-partition representation, common
short rooted matching, and weighted derivative envelope are
the explicit macroscopic hypotheses. No microscopic activity
estimate is used as a substitute for them.

The short rooted weights cancel exactly. Finite sums of the
remaining rooted weights have the uniformly bounded derivatives;
passing their actual convergent sums to the limit proves the
response bound without an unproved exchange of derivatives and
infinite sums.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Finset MeasureTheory
open scoped Topology
namespace TruthMines.Results.YangMills4DMassGap.InterpolatedResponse

/-- Actual chosen macroscopic cluster expansion data on a finite
block-site space. Labels can enumerate ordered clusters, or an
equivalent genuinely convergent grouping of those clusters. -/
structure BlockClusterPath (X J:Type*) [DecidableEq X] where
  sites : J→Finset X
  sites_nonempty : ∀ j,(sites j).Nonempty
  size : J→ℝ
  size_nonneg : ∀ j,0≤size j
  weight : J→ℝ→ℝ
  rate : J→ℝ→ℝ
  weight_hasDerivAt : ∀ j t,t∈Icc (0:ℝ) 1→HasDerivAt (weight j) (rate j t) t
  weight_abs_summable : ∀ t,t∈Icc (0:ℝ) 1→Summable (fun j=>|weight j t|)

namespace BlockClusterPath
variable {X J:Type*}[DecidableEq X]

def total (A:BlockClusterPath X J)(t:ℝ):ℝ:=∑' j,A.weight j t

def rootQuotient (A:BlockClusterPath X J)(j:J)(t:ℝ):ℝ:=
  A.weight j t/(A.sites j).card

def rootWeight (A:BlockClusterPath X J)(x:X)(j:J)(t:ℝ):ℝ:=
  if x∈A.sites j then A.rootQuotient j t else 0

def highWeight (A:BlockClusterPath X J)(x:X)(q:ℝ)(j:J)(t:ℝ):ℝ:=
  if q≤A.size j then A.rootWeight x j t else 0

def lowWeight (A:BlockClusterPath X J)(x:X)(q:ℝ)(j:J)(t:ℝ):ℝ:=
  if A.size j<q then A.rootWeight x j t else 0

def low (A:BlockClusterPath X J)(x:X)(q t:ℝ):ℝ:=∑' j,A.lowWeight x q j t

def high (A:BlockClusterPath X J)(x:X)(q t:ℝ):ℝ:=∑' j,A.highWeight x q j t

def highRate (A:BlockClusterPath X J)(x:X)(q:ℝ)(j:J)(t:ℝ):ℝ:=
  if q≤A.size j ∧ x∈A.sites j then A.rate j t/(A.sites j).card else 0

def weightedSiteRate (A:BlockClusterPath X J)(x:X)(a:ℝ)(j:J)(t:ℝ):ℝ:=
  if x∈A.sites j then |A.rate j t| * Real.exp (a*A.size j) else 0

def DifferentiatedSiteBound (A:BlockClusterPath X J)(a D:ℝ):Prop:=
  ∀ x t,t∈Icc (0:ℝ) 1→Summable (fun j=>A.weightedSiteRate x a j t)∧
    (∑' j,A.weightedSiteRate x a j t)≤D

private theorem rootQuotient_abs_le (A:BlockClusterPath X J)(j:J)(t:ℝ):
    |A.rootQuotient j t|≤|A.weight j t|:=by
  unfold rootQuotient
  rw [abs_div,abs_of_nonneg (show (0:ℝ)≤(A.sites j).card by positivity)]
  exact div_le_self (abs_nonneg _) (by exact_mod_cast card_pos.mpr (A.sites_nonempty j))

private theorem rootWeight_abs_le (A:BlockClusterPath X J)(x:X)(j:J)(t:ℝ):
    |A.rootWeight x j t|≤|A.weight j t|:=by
  unfold rootWeight
  split
  · exact A.rootQuotient_abs_le j t
  · simp

private theorem rootWeight_summable (A:BlockClusterPath X J)(x:X){t:ℝ}(ht:t∈Icc (0:ℝ) 1):
    Summable (fun j=>A.rootWeight x j t):=
  Summable.of_norm_bounded (A.weight_abs_summable t ht) (fun j=>by
    simpa only [Real.norm_eq_abs] using A.rootWeight_abs_le x j t)

private theorem lowWeight_summable (A:BlockClusterPath X J)(x:X)(q:ℝ){t:ℝ}(ht:t∈Icc (0:ℝ) 1):
    Summable (fun j=>A.lowWeight x q j t):=
  Summable.of_norm_bounded (A.weight_abs_summable t ht) (fun j=>by
    rw [Real.norm_eq_abs,lowWeight]
    split
    · exact A.rootWeight_abs_le x j t
    · simp)

private theorem highWeight_summable (A:BlockClusterPath X J)(x:X)(q:ℝ){t:ℝ}(ht:t∈Icc (0:ℝ) 1):
    Summable (fun j=>A.highWeight x q j t):=
  Summable.of_norm_bounded (A.weight_abs_summable t ht) (fun j=>by
    rw [Real.norm_eq_abs,highWeight]
    split
    · exact A.rootWeight_abs_le x j t
    · simp)

private theorem weightedSiteRate_nonneg (A:BlockClusterPath X J)(x:X)(a:ℝ)(j:J)(t:ℝ):
    0≤A.weightedSiteRate x a j t:=by unfold weightedSiteRate;split <;> positivity

private theorem highRate_abs_le (A:BlockClusterPath X J)(x:X){a:ℝ}(ha:0≤a)(q:ℝ)(j:J)(t:ℝ):
    |A.highRate x q j t|≤Real.exp (-a*q)*A.weightedSiteRate x a j t:=by
  unfold highRate weightedSiteRate
  split
  · rename_i h
    rw [ite_eq_left h.2,abs_div,abs_of_nonneg (show (0:ℝ)≤(A.sites j).card by positivity)]
    have hcard:(1:ℝ)≤(A.sites j).card:=by exact_mod_cast card_pos.mpr (A.sites_nonempty j)
    have he:1≤Real.exp (-a*q)*Real.exp (a*A.size j):=by
      rw [←Real.exp_add]
      exact Real.one_le_exp_iff.mpr (by linarith [mul_le_mul_of_nonneg_left h.1 ha])
    calc
      _≤|A.rate j t|:=div_le_self (abs_nonneg _) hcard
      _≤(Real.exp (-a*q)*Real.exp (a*A.size j))*|A.rate j t|:=by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right he (abs_nonneg (A.rate j t))
      _=_:=by ring
  · split <;> simp only [abs_zero] <;> positivity

private theorem highWeight_hasDerivAt (A:BlockClusterPath X J)(x:X)(q:ℝ)(j:J)
    {t:ℝ}(ht:t∈Icc (0:ℝ) 1):
    HasDerivAt (A.highWeight x q j) (A.highRate x q j t) t:=by
  change HasDerivAt (fun v=>A.highWeight x q j v) (A.highRate x q j t) t
  by_cases hq:q≤A.size j <;> by_cases hx:x∈A.sites j
  · have h:HasDerivAt (fun t=>A.weight j t/(A.sites j).card)
        (A.rate j t/(A.sites j).card) t:=(A.weight_hasDerivAt j t ht).div_const _
    simpa only [highWeight,highRate,rootWeight,rootQuotient,ite_eq_left hq,ite_eq_left hx,ite_eq_left (And.intro hq hx)] using h
  · simpa [highWeight,highRate,rootWeight,hq,hx] using (hasDerivAt_const t (0:ℝ))
  · simpa [highWeight,highRate,rootWeight,hq,hx] using (hasDerivAt_const t (0:ℝ))
  · simpa [highWeight,highRate,rootWeight,hq,hx] using (hasDerivAt_const t (0:ℝ))

/-- The high-order rooted contribution has a Lipschitz bound obtained
from finite sums and the differentiated weighted cluster envelope. -/
theorem high_difference (A:BlockClusterPath X J){a D:ℝ}(ha:0≤a)(_hD:0≤D)
    (hbound:A.DifferentiatedSiteBound a D)(x:X)(q:ℝ){s t:ℝ}
    (hs:s∈Icc (0:ℝ) 1)(ht:t∈Icc (0:ℝ) 1):
    |A.high x q t-A.high x q s|≤D*Real.exp (-a*q)*|t-s|:=by
  classical
  let F:=fun (u:Finset J) (v:ℝ)=>∑ j∈u,A.highWeight x q j v
  have hfin(u:Finset J):|F u t-F u s|≤D*Real.exp (-a*q)*|t-s|:=by
    have hder(v:ℝ)(hv:v∈Icc (0:ℝ) 1):HasDerivAt (F u) (∑ j∈u,A.highRate x q j v) v:=
      HasDerivAt.fun_sum (fun j _=>A.highWeight_hasDerivAt x q j hv)
    have hNorm(v:ℝ)(hv:v∈Icc (0:ℝ) 1):‖∑ j∈u,A.highRate x q j v‖≤D*Real.exp (-a*q):=by
      obtain ⟨hSum,hRate⟩:=hbound x v hv
      calc
        _≤∑ j∈u,‖A.highRate x q j v‖:=norm_sum_le _ _
        _≤∑ j∈u,Real.exp (-a*q)*A.weightedSiteRate x a j v:=
          sum_le_sum (fun j _=>by simpa only [Real.norm_eq_abs] using A.highRate_abs_le x ha q j v)
        _≤∑' j,Real.exp (-a*q)*A.weightedSiteRate x a j v:=
          (hSum.mul_left _).sum_le_tsum u (fun j _=>mul_nonneg (Real.exp_pos _).le (A.weightedSiteRate_nonneg x a j v))
        _≤_:=by
          rw [tsum_mul_left,mul_comm D]
          exact mul_le_mul_of_nonneg_left hRate (Real.exp_pos _).le
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun v hv=>(hder v hv).hasDerivWithinAt) hNorm hs ht
  have Ht:Tendsto (fun u:Finset J=>F u t) atTop (𝓝 (A.high x q t)):=
    (A.highWeight_summable x q ht).hasSum
  have Hs:Tendsto (fun u:Finset J=>F u s) atTop (𝓝 (A.high x q s)):=
    (A.highWeight_summable x q hs).hasSum
  have H: Tendsto (fun u:Finset J=>F u t-F u s) atTop
      (𝓝 (A.high x q t-A.high x q s)):=Ht.sub Hs
  exact le_of_tendsto H.abs (Eventually.of_forall hfin)

variable [Fintype X]

private theorem rootWeight_sum (A:BlockClusterPath X J)(j:J)(t:ℝ):
    ∑ x:X,A.rootWeight x j t=A.weight j t:=by
  classical
  simp only [rootWeight,←sum_filter]
  have hf:(univ:Finset X).filter (fun x=>x∈A.sites j)=A.sites j:=by ext x;simp
  rw [hf,sum_const,nsmul_eq_mul,rootQuotient]
  have hc:((A.sites j).card:ℝ)≠0:=by exact_mod_cast card_ne_zero.mpr (A.sites_nonempty j)
  field_simp

/-- Distributed rooting counts each genuine finite support exactly
once, and the low/high split is exhaustive. -/
theorem total_split (A:BlockClusterPath X J)(q:ℝ){t:ℝ}(ht:t∈Icc (0:ℝ) 1):
    A.total t=∑ x:X,(A.low x q t+A.high x q t):=by
  classical
  unfold total low high
  simp_rw [←(A.lowWeight_summable _ q ht).tsum_add (A.highWeight_summable _ q ht)]
  have H(j:J)(x:X):A.lowWeight x q j t+A.highWeight x q j t=A.rootWeight x j t:=by
    unfold lowWeight highWeight
    by_cases h:A.size j<q <;> simp [h,not_lt.mp,not_le.mpr]
  simp_rw [H]
  rw [←Summable.tsum_finsetSum (fun x _=>A.rootWeight_summable x ht)]
  simp_rw [A.rootWeight_sum]

end BlockClusterPath

variable {X J X' J':Type*}[DecidableEq X][DecidableEq X']

def ShortBlockRoot (A:BlockClusterPath X J)(x:X)(q:ℝ):Type _:=
  {j:J // x∈A.sites j ∧ A.size j<q}

/-- A literal rooted-cluster matching supplied by common unambiguous
lifts into the infinite block lattice. Both normalized weights and
normalized derivatives agree, not merely their sums. -/
def CommonBlockMatching (A:BlockClusterPath X J)(A':BlockClusterPath X' J')(q:ℝ):Prop:=
  ∀ x x',∃ e:ShortBlockRoot A x q≃ShortBlockRoot A' x' q,
    ∀ j t,t∈Icc (0:ℝ) 1→
      A.rootQuotient j.1 t=A'.rootQuotient (e j).1 t ∧
      A.rate j.1 t/(A.sites j.1).card=A'.rate (e j).1 t/(A'.sites (e j).1).card

private theorem low_eq_rooted (A:BlockClusterPath X J)(x:X)(q t:ℝ):
    A.low x q t=∑' j:ShortBlockRoot A x q,A.rootQuotient j.1 t:=by
  let S:Set J:={j | x∈A.sites j ∧ A.size j<q}
  unfold BlockClusterPath.low
  calc
    _=∑' j,S.indicator (fun j=>A.rootQuotient j t) j:=by
      apply tsum_congr
      intro j
      by_cases hx:x∈A.sites j <;> by_cases hq:A.size j<q <;>
        simp [BlockClusterPath.lowWeight,BlockClusterPath.rootWeight,S,Set.indicator,hx,hq]
    _=_:=(_root_.tsum_subtype S (fun j=>A.rootQuotient j t)).symm

theorem commonBlock_low_eq
    (A:BlockClusterPath X J)(A':BlockClusterPath X' J')(q:ℝ)
    (hmatch:CommonBlockMatching A A' q)(x:X)(x':X'){t:ℝ}(ht:t∈Icc (0:ℝ) 1):
    A.low x q t=A'.low x' q t:=by
  obtain ⟨e,he⟩:=hmatch x x'
  rw [low_eq_rooted,low_eq_rooted,←e.tsum_eq (fun j=>A'.rootQuotient j.1 t)]
  apply tsum_congr
  intro j
  exact (he j t ht).1

variable [Fintype X][Fintype X'][Nonempty X][Nonempty X']

private theorem blockDefect_eq_high
    (A:BlockClusterPath X J)(A':BlockClusterPath X' J')
    (q:ℝ)(hmatch:CommonBlockMatching A A' q)(hvol:Fintype.card X'=2*Fintype.card X)
    (Zs Zd c:ℝ→ℝ)
    (hs:∀t∈Icc (0:ℝ) 1,Real.log (Zs t)=c t*Fintype.card X+A.total t)
    (hd:∀t∈Icc (0:ℝ) 1,Real.log (Zd t)=c t*Fintype.card X'+A'.total t)
    {t:ℝ}(ht:t∈Icc (0:ℝ) 1):
    2*Real.log (Zs t)-Real.log (Zd t)=2*(∑ x:X,A.high x q t)-∑ x:X',A'.high x q t:=by
  classical
  let x₀:X:=Classical.choice ‹Nonempty X›
  let x₁:X':=Classical.choice ‹Nonempty X'›
  let l:=A.low x₀ q t
  have hL(x:X):A.low x q t=l:=
    (commonBlock_low_eq A A' q hmatch x x₁ ht).trans
      (commonBlock_low_eq A A' q hmatch x₀ x₁ ht).symm
  have hL'(x:X'):A'.low x q t=l:=(commonBlock_low_eq A A' q hmatch x₀ x ht).symm
  rw [hs t ht,hd t ht,A.total_split q ht,A'.total_split q ht]
  simp only [hL,hL',sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,hvol]
  push_cast
  ring

/-- True macroscopic block-cluster response: after exact common
short-cluster cancellation, the response only pays for the actual
block-site volume times the exponential tail. -/
theorem macroscopic_cluster_partition_difference
    (A:BlockClusterPath X J)(A':BlockClusterPath X' J')
    {a D:ℝ}(ha:0≤a)(hD:0≤D)(q:ℝ)
    (hS:A.DifferentiatedSiteBound a D)(hDbl:A'.DifferentiatedSiteBound a D)
    (hmatch:CommonBlockMatching A A' q)(hvol:Fintype.card X'=2*Fintype.card X)
    (Zs Zd c:ℝ→ℝ)
    (hs:∀t∈Icc (0:ℝ) 1,Real.log (Zs t)=c t*Fintype.card X+A.total t)
    (hd:∀t∈Icc (0:ℝ) 1,Real.log (Zd t)=c t*Fintype.card X'+A'.total t)
    {s t:ℝ}(hs':s∈Icc (0:ℝ) 1)(ht':t∈Icc (0:ℝ) 1):
    |(2*Real.log (Zs t)-Real.log (Zd t))-(2*Real.log (Zs s)-Real.log (Zd s))|≤
      (4*(Fintype.card X:ℝ)*D*Real.exp (-a*q))*|t-s|:=by
  classical
  rw [blockDefect_eq_high A A' q hmatch hvol Zs Zd c hs hd ht',
    blockDefect_eq_high A A' q hmatch hvol Zs Zd c hs hd hs']
  have hsum (A₀:BlockClusterPath X J)(h₀:A₀.DifferentiatedSiteBound a D):
      |(∑ x:X,A₀.high x q t)-(∑ x:X,A₀.high x q s)|≤
        (Fintype.card X:ℝ)*(D*Real.exp (-a*q)*|t-s|):=by
    rw [←sum_sub_distrib]
    calc
      _≤∑ x:X,|A₀.high x q t-A₀.high x q s|:=by
        simpa only [Real.norm_eq_abs] using norm_sum_le univ (fun x:X=>A₀.high x q t-A₀.high x q s)
      _≤∑ _x:X,D*Real.exp (-a*q)*|t-s|:=sum_le_sum
        (fun x _=>A₀.high_difference ha hD h₀ x q hs' ht')
      _=_:=by simp [nsmul_eq_mul]
  have hsum':(Fintype.card X':ℝ)=2*(Fintype.card X:ℝ):=by exact_mod_cast hvol
  have hsumD:|(∑ x:X',A'.high x q t)-(∑ x:X',A'.high x q s)|≤
      (Fintype.card X':ℝ)*(D*Real.exp (-a*q)*|t-s|):=by
    rw [←sum_sub_distrib]
    calc
      _≤∑ x:X',|A'.high x q t-A'.high x q s|:=by
        simpa only [Real.norm_eq_abs] using norm_sum_le univ (fun x:X'=>A'.high x q t-A'.high x q s)
      _≤∑ _x:X',D*Real.exp (-a*q)*|t-s|:=sum_le_sum
        (fun x _=>A'.high_difference ha hD hDbl x q hs' ht')
      _=_:=by simp [nsmul_eq_mul]
  calc
    _=|2*((∑ x:X,A.high x q t)-(∑ x:X,A.high x q s))-
       ((∑ x:X',A'.high x q t)-(∑ x:X',A'.high x q s))|:=by congr 1;ring
    _≤|2*((∑ x:X,A.high x q t)-(∑ x:X,A.high x q s))|+
       |(∑ x:X',A'.high x q t)-(∑ x:X',A'.high x q s)|:=by
      simpa only [sub_zero,zero_sub,abs_neg] using
        abs_sub_le (2*((∑ x:X,A.high x q t)-(∑ x:X,A.high x q s))) (0:ℝ)
          ((∑ x:X',A'.high x q t)-(∑ x:X',A'.high x q s))
    _≤2*((Fintype.card X:ℝ)*(D*Real.exp (-a*q)*|t-s|))+
       (Fintype.card X':ℝ)*(D*Real.exp (-a*q)*|t-s|):=by
      rw [abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hsum A hS) (by norm_num)) hsumD
    _=_:=by rw [hsum'];ring

/-- The actual derivative bound under the explicit two macroscopic
log-partition identities and common-lift/weighted derivative hypotheses. -/
theorem macroscopic_cluster_partition_response
    (A:BlockClusterPath X J)(A':BlockClusterPath X' J')
    {a D:ℝ}(ha:0≤a)(hD:0≤D)(q:ℝ)
    (hS:A.DifferentiatedSiteBound a D)(hDbl:A'.DifferentiatedSiteBound a D)
    (hmatch:CommonBlockMatching A A' q)(hvol:Fintype.card X'=2*Fintype.card X)
    (Zs Zd c:ℝ→ℝ)
    (hs:∀t∈Icc (0:ℝ) 1,Real.log (Zs t)=c t*Fintype.card X+A.total t)
    (hd:∀t∈Icc (0:ℝ) 1,Real.log (Zd t)=c t*Fintype.card X'+A'.total t)
    {t d:ℝ}(ht:t∈Icc (0:ℝ) 1)
    (hderiv:HasDerivAt (fun t=>2*Real.log (Zs t)-Real.log (Zd t)) d t):
    |d|≤4*(Fintype.card X:ℝ)*D*Real.exp (-a*q):=by
  apply abs_derivative_le_of_interval_difference ht hderiv
  intro x hx y hy
  exact macroscopic_cluster_partition_difference A A' ha hD q hS hDbl hmatch hvol Zs Zd c hs hd hx hy

end TruthMines.Results.YangMills4DMassGap.InterpolatedResponse
