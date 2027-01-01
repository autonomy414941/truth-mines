/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic

/-! # Genuine tail-supremum selection without assuming attainment

Failure of uniform decay of a bounded nonnegative family produces
actual indices and times near a positive tail supremum. Every
translated bounded window is eventually bounded above by this same
supremum plus an explicitly vanishing tolerance.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace TruthMines.Results.KerrDeSitterUniqueness

/-- The original family and its actual time values are selected from
the tail sets, not from an assumed limit profile or maximizer. -/
theorem exists_positive_tail_supremum_sequence {ι Θ:Type*}
    (u:ι→ℝ→Θ→ℝ){B ε:ℝ}(hε:0<ε)
    (hbound:∀i t θ,0≤t→0≤u i t θ∧u i t θ≤B)
    (hfail:∀T:ℝ,∃i:ι,∃t≥T,∃θ:Θ,ε<u i t θ):
    ∃L:ℝ,0<L∧L≤B∧
      ∃i:ℕ→ι,∃t:ℕ→ℝ,∃θ:ℕ→Θ,
      (∀n:ℕ,(n:ℝ)+2≤t n)∧Tendsto t atTop atTop∧
      Tendsto (fun n=>u (i n) (t n) (θ n)) atTop (𝓝 L)∧
      (∀n:ℕ,L-1/((n:ℝ)+1)<u (i n) (t n) (θ n))∧
      (∀n:ℕ,∀ (s:ℝ),|s|≤(n:ℝ)+2→∀x:Θ,
        u (i n) (t n+s) x≤L+1/((n:ℝ)+1)):=by
  classical
  let A(n:ℕ):Set ℝ:={v|∃i:ι,∃t≥(n:ℝ),∃θ:Θ,v=u i t θ}
  have hne(n:ℕ):(A n).Nonempty:=by
    obtain ⟨i,t,ht,θ,_⟩:=hfail (n:ℝ)
    exact ⟨u i t θ,i,t,ht,θ,rfl⟩
  have hba(n:ℕ):BddAbove (A n):=by
    refine ⟨B,?_⟩
    rintro v ⟨i,t,ht,θ,rfl⟩
    exact (hbound i t θ ((Nat.cast_nonneg n).trans ht)).2
  let S(n:ℕ):ℝ:=sSup (A n)
  have hSlo(n:ℕ):ε≤S n:=by
    obtain ⟨i,t,ht,θ,he⟩:=hfail (n:ℝ)
    exact he.le.trans (le_csSup (hba n) ⟨i,t,ht,θ,rfl⟩)
  have hShi(n:ℕ):S n≤B:=csSup_le (hne n) (fun v hv=>by
    obtain ⟨i,t,ht,θ,rfl⟩:=hv
    exact (hbound i t θ ((Nat.cast_nonneg n).trans ht)).2)
  have hSne:(range S).Nonempty:=⟨S 0,0,rfl⟩
  have hSbb:BddBelow (range S):=⟨ε,by rintro _ ⟨n,rfl⟩;exact hSlo n⟩
  let L:=sInf (range S)
  have hL:0<L:=hε.trans_le (le_csInf hSne (by rintro _ ⟨n,rfl⟩;exact hSlo n))
  have hLS(n:ℕ):L≤S n:=csInf_le hSbb (mem_range_self n)
  have hLB:L≤B:=(hLS 0).trans (hShi 0)
  let η(n:ℕ):ℝ:=1/((n:ℝ)+1)
  have hη(n:ℕ):0<η n:=by dsimp [η];positivity
  have hcut(n:ℕ):∃k:ℕ,S k<L+η n:=by
    obtain ⟨_,⟨k,rfl⟩,hk⟩:=exists_lt_of_csInf_lt hSne (lt_add_of_pos_right L (hη n))
    exact ⟨k,hk⟩
  choose k hk using hcut
  have hpick(n:ℕ):∃i:ι,∃t≥((k n+n+2:ℕ):ℝ),∃θ:Θ,L-η n<u i t θ:=by
    have H:L-η n<S (k n+n+2):=(sub_lt_self L (hη n)).trans_le (hLS _)
    obtain ⟨v,hv,hv'⟩:=exists_lt_of_lt_csSup (hne (k n+n+2)) H
    obtain ⟨i,t,ht,θ,rfl⟩:=hv
    exact ⟨i,t,ht,θ,hv'⟩
  choose i t ht θ hlow using hpick
  have htN(n:ℕ):(n:ℝ)+2≤t n:=by
    have H:=ht n
    push_cast at H
    linarith [Nat.cast_nonneg (α:=ℝ) (k n)]
  have hlocal(n:ℕ)(s:ℝ)(hs:|s|≤(n:ℝ)+2)(x:Θ):
      u (i n) (t n+s) x≤L+η n:=by
    have H:=ht n
    push_cast at H
    have htK:(k n:ℝ)≤t n+s:=by linarith [(abs_le.mp hs).1]
    have hm:u (i n) (t n+s) x∈A (k n):=⟨i n,t n+s,htK,x,rfl⟩
    exact (le_csSup (hba _) hm).trans (hk n).le
  have htime:Tendsto t atTop atTop:=by
    apply tendsto_atTop.2
    intro b
    obtain ⟨n,hn⟩:=exists_nat_ge b
    filter_upwards [eventually_ge_atTop n] with m hm
    have hnm : (n:ℝ)≤(m:ℝ) := by exact_mod_cast hm
    linarith [htN m]
  have heta:Tendsto η atTop (𝓝 0):=by
    simpa only [η,one_div,Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=1))))
  have hcenter:Tendsto (fun n=>u (i n) (t n) (θ n)) atTop (𝓝 L):=by
    have h0:Tendsto (fun n=>L-η n) atTop (𝓝 L):=by simpa using tendsto_const_nhds.sub heta
    have h1:Tendsto (fun n=>L+η n) atTop (𝓝 L):=by simpa using tendsto_const_nhds.add heta
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 h1
      (Eventually.of_forall fun n=>(hlow n).le)
      (Eventually.of_forall fun n=>by simpa using hlocal n 0 (by simpa [abs_zero] using (show 0≤(n:ℝ)+2 by positivity)) (θ n))
  exact ⟨L,hL,hLB,i,t,θ,htN,htime,hcenter,hlow,hlocal⟩

end TruthMines.Results.KerrDeSitterUniqueness
end
