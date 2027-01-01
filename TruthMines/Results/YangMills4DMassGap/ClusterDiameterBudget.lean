/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.CommonLatticeWindingBound
import Mathlib.Tactic

/-! # General exponential cluster-norm continuation budget

This is the conditional cluster-norm estimate of the finite RG
continuation theorem. The size function denotes the specified diameter
on actual ordered cluster supports in a compatible covering description.
The common short matching is an equivalence of actual rooted clusters
with matching rooted contributions, not equality of a scalar pressure.
It is separate from the stronger concrete universal-template theorem
which computes the matching using the sum of the template diameters. -/

@[expose] public noncomputable section
open Finset
open TruthMines.Core.Probability.StatMech
open TruthMines.Results.YangMills4DMassGap.MandatoryCover
namespace TruthMines.Results.YangMills4DMassGap.CommonLocalGas

variable {X P X' P':Type*}
  [DecidableEq X][Fintype X][DecidableEq P][Fintype P]
  [DecidableEq X'][Fintype X'][DecidableEq P'][Fintype P']

abbrev OrderedGasCluster (X P:Type*) := Σ n,Fin n→X⊕P

def sizedLow (s:P→Finset X)(z:P→ℂ)(size:OrderedGasCluster X P→ℝ)(x:X)(r:ℝ):ℂ :=
  ∑' c,if size c<r then RootWeight s z x c else 0

def sizedHigh (s:P→Finset X)(z:P→ℂ)(size:OrderedGasCluster X P→ℝ)(x:X)(r:ℝ):ℂ :=
  ∑' c,if r≤size c then RootWeight s z x c else 0

def SmallSizedRooted (s:P→Finset X) (size:OrderedGasCluster X P→ℝ) (x:X)(r:ℝ):Type _ :=
  {c:OrderedGasCluster X P // x∈clusterSites s c ∧ size c<r ∧
    (incompatibilityGraph (gasGraph s) c.2).Connected}

/-- Actual per-site exponentially weighted absolute cluster norm,
with the chosen diameter of the actual cluster. -/
def SizedClusterNorm (s:P→Finset X)(z:P→ℂ)(size:OrderedGasCluster X P→ℝ)(mu B:ℝ):Prop :=
  ∀ x:X, let w:=fun c:{c:OrderedGasCluster X P // x∈clusterSites s c}=>
      ‖clusterWeight s z c.1‖*Real.exp (mu*size c.1)
    Summable w ∧ (∑' c,w c)≤B

def CommonSizedMatching
    (s:P→Finset X)(z:P→ℂ)(size:OrderedGasCluster X P→ℝ)
    (s':P'→Finset X')(z':P'→ℂ)(size':OrderedGasCluster X' P'→ℝ)(r:ℝ):Prop :=
  ∀ x x',∃ e:SmallSizedRooted s size x r≃SmallSizedRooted s' size' x' r,
    ∀ c,rootQuotient s z c.1=rootQuotient s' z' (e c).1

omit [DecidableEq P] [Fintype P] in
theorem gasLog_sized_split (s:P→Finset X)(z:P→ℂ)(size:OrderedGasCluster X P→ℝ)
    (hne:∀ p,(s p).Nonempty)(hs:Summable (fun c=>‖clusterWeight s z c‖))(r:ℝ):
    gasLog s z=∑ x:X,(sizedLow s z size x r+sizedHigh s z size x r):=by
  have hr(x:X):Summable (RootWeight s z x):=
    Summable.of_norm_bounded hs (rootWeight_norm_le s z x)
  have hl(x:X):Summable (fun c=>if size c<r then RootWeight s z x c else 0):=
    Summable.of_norm_bounded hs (fun c=>by split <;> simp [rootWeight_norm_le])
  have hh(x:X):Summable (fun c=>if r≤size c then RootWeight s z x c else 0):=
    Summable.of_norm_bounded hs (fun c=>by split <;> simp [rootWeight_norm_le])
  unfold gasLog sizedLow sizedHigh
  simp_rw [←(hl _).tsum_add (hh _),show (∀ c:OrderedGasCluster X P,∀ x:X,
      (if size c<r then RootWeight s z x c else 0)+
      (if r≤size c then RootWeight s z x c else 0)=RootWeight s z x c) from by
    intro c x;by_cases h:size c<r <;> simp [h,not_lt.mp,not_le.mpr]]
  rw [←Summable.tsum_finsetSum (fun x _=>hr x)]
  simp_rw [rootWeight_sum s z hne]

omit [Fintype X] [DecidableEq P] [Fintype P] in
theorem sizedHigh_norm_le (s:P→Finset X)(z:P→ℂ)(size:OrderedGasCluster X P→ℝ)
    {mu B:ℝ}(hmu:0≤mu)(hN:SizedClusterNorm s z size mu B)(x:X)(r:ℝ):
    ‖sizedHigh s z size x r‖≤B*Real.exp (-mu*r):=by
  let R:Type _ := {c:OrderedGasCluster X P // x∈clusterSites s c}
  let w:=fun c:R=>‖clusterWeight s z c.1‖*Real.exp (mu*size c.1)
  obtain ⟨hw,hsum⟩:=hN x
  let v:=fun c:R=>if r≤size c.1 then rootQuotient s z c.1 else 0
  have hv(c:R):‖v c‖≤Real.exp (-mu*r)*w c:=by
    unfold v
    split
    · rename_i h
      have he:1≤Real.exp (-mu*r)*Real.exp (mu*size c.1):=by
        rw [←Real.exp_add]
        exact Real.one_le_exp_iff.mpr (by linarith [mul_le_mul_of_nonneg_left h hmu])
      exact (rootQuotient_norm_le s z c.1 ⟨x,c.2⟩).trans (by
        dsimp [w]
        have H:=mul_le_mul_of_nonneg_right he (norm_nonneg (clusterWeight s z c.1))
        convert H using 1 <;> ring)
    · simp only [norm_zero]
      dsimp [w];positivity
  have hM:Summable (fun c:R=>Real.exp (-mu*r)*w c):=hw.mul_left _
  have hn:Summable (fun c:R=>‖v c‖):=Summable.of_norm_bounded hM (fun c=>by simpa using hv c)
  have hEq:sizedHigh s z size x r=∑' c:R,v c:=by
    let S:Set (OrderedGasCluster X P):={c | x∈clusterSites s c}
    let f:=fun c:OrderedGasCluster X P=>if r≤size c then rootQuotient s z c else 0
    unfold sizedHigh
    calc
      _=∑' c,S.indicator f c:=by
        apply tsum_congr;intro c
        by_cases h:x∈clusterSites s c <;> by_cases hr:r≤size c <;>
          simp [RootWeight,f,S,Set.indicator,h,hr]
      _=_:=(_root_.tsum_subtype S f).symm
  rw [hEq]
  calc
    _≤∑' c:R,‖v c‖:=norm_tsum_le_tsum_norm hn
    _≤∑' c:R,Real.exp (-mu*r)*w c:=hn.tsum_le_tsum hv hM
    _=Real.exp (-mu*r)*(∑' c:R,w c):=tsum_mul_left
    _≤_:=by
      have hsum' : (∑' c:R,w c)≤B:=hsum
      exact (mul_le_mul_of_nonneg_left hsum' (Real.exp_pos (-mu*r)).le).trans_eq (mul_comm _ _)

omit [Fintype X] [DecidableEq P] [Fintype P] in
theorem sizedLow_eq_short (s:P→Finset X)(z:P→ℂ)(size:OrderedGasCluster X P→ℝ)
    (x:X)(r:ℝ):
    sizedLow s z size x r=∑' c:SmallSizedRooted s size x r,rootQuotient s z c.1:=by
  classical
  let S:Set (OrderedGasCluster X P):={c|x∈clusterSites s c ∧ size c<r ∧
    (incompatibilityGraph (gasGraph s) c.2).Connected}
  unfold sizedLow
  calc
    _=∑' c,S.indicator (rootQuotient s z) c:=by
      apply tsum_congr;intro c
      by_cases hx:x∈clusterSites s c
      · by_cases hm:size c<r
        · by_cases hconn:(incompatibilityGraph (gasGraph s) c.2).Connected
          · simp [hx,hm,hconn,RootWeight,Set.indicator,S]
          · have hz:clusterWeight s z c=0:=by
              by_contra h;exact hconn (connected_of_polymerClusterWeight_ne_zero h)
            simp [hx,hm,hconn,RootWeight,Set.indicator,S,rootQuotient,hz]
        · simp [hm,Set.indicator,S]
      · simp [hx,RootWeight,Set.indicator,S]
    _=_:=(_root_.tsum_subtype S (rootQuotient s z)).symm

omit [Fintype X] [DecidableEq P] [Fintype P] [Fintype X'] [DecidableEq P'] [Fintype P'] in
theorem commonSized_low_eq
    (s:P→Finset X)(z:P→ℂ)(size:OrderedGasCluster X P→ℝ)
    (s':P'→Finset X')(z':P'→ℂ)(size':OrderedGasCluster X' P'→ℝ)(r:ℝ)
    (h:CommonSizedMatching s z size s' z' size' r)(x:X)(x':X'):
    sizedLow s z size x r=sizedLow s' z' size' x' r:=by
  obtain ⟨e,he⟩:=h x x'
  rw [sizedLow_eq_short,sizedLow_eq_short,←e.tsum_eq (fun c=>rootQuotient s' z' c.1)]
  apply tsum_congr
  exact he

omit [DecidableEq P] [Fintype P] [DecidableEq P'] [Fintype P'] in
theorem commonSized_log_bound
    (s:P→Finset X)(z:P→ℂ)(size:OrderedGasCluster X P→ℝ)
    (s':P'→Finset X')(z':P'→ℂ)(size':OrderedGasCluster X' P'→ℝ)(r:ℝ)
    (hne:∀ p,(s p).Nonempty)(hne':∀ p,(s' p).Nonempty)
    (hs:Summable (fun c=>‖clusterWeight s z c‖))
    (hs':Summable (fun c=>‖clusterWeight s' z' c‖))
    [Nonempty X][Nonempty X']{mu B:ℝ}(hmu:0≤mu)
    (hN:SizedClusterNorm s z size mu B)(hN':SizedClusterNorm s' z' size' mu B)
    (hmatch:CommonSizedMatching s z size s' z' size' r)
    (hvol:Fintype.card X'=2*Fintype.card X):
    ‖2*gasLog s z-gasLog s' z'‖≤4*(Fintype.card X:ℝ)*B*Real.exp (-mu*r):=by
  let x₀:X:=Classical.choice ‹Nonempty X›
  let x₁:X':=Classical.choice ‹Nonempty X'›
  let low:=sizedLow s z size x₀ r
  have hL(x:X):sizedLow s z size x r=low:=
    (commonSized_low_eq s z size s' z' size' r hmatch x x₁).trans
      (commonSized_low_eq s z size s' z' size' r hmatch x₀ x₁).symm
  have hL'(x:X'):sizedLow s' z' size' x r=low:=
    (commonSized_low_eq s z size s' z' size' r hmatch x₀ x).symm
  rw [gasLog_sized_split s z size hne hs r,gasLog_sized_split s' z' size' hne' hs' r]
  simp only [hL,hL',Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hvol]
  push_cast
  have he:2*((Fintype.card X:ℂ)*low+∑ x:X,sizedHigh s z size x r)-
      (2*(Fintype.card X:ℂ)*low+∑ x:X',sizedHigh s' z' size' x r)=
      2*(∑ x:X,sizedHigh s z size x r)-(∑ x:X',sizedHigh s' z' size' x r):=by ring
  rw [he]
  have hi:‖∑ x:X,sizedHigh s z size x r‖≤(Fintype.card X:ℝ)*(B*Real.exp (-mu*r)):=by
    exact (norm_sum_le _ _).trans ((sum_le_sum fun x _=>sizedHigh_norm_le s z size hmu hN x r).trans (by simp))
  have hi':‖∑ x:X',sizedHigh s' z' size' x r‖≤(Fintype.card X':ℝ)*(B*Real.exp (-mu*r)):=by
    exact (norm_sum_le _ _).trans ((sum_le_sum fun x _=>sizedHigh_norm_le s' z' size' hmu hN' x r).trans (by simp))
  have H:=norm_sub_le (2*(∑ x:X,sizedHigh s z size x r)) (∑ x:X',sizedHigh s' z' size' x r)
  rw [norm_mul,show ‖(2:ℂ)‖=2 by norm_num] at H
  have hV:(Fintype.card X':ℝ)=2*(Fintype.card X:ℝ):=by exact_mod_cast hvol
  rw [hV] at hi'
  linarith only [H,hi,hi']

omit [DecidableEq P] [Fintype P] [DecidableEq P'] [Fintype P'] in
/-- The exact cluster-norm final-scale error term of the source.
The convergent expansion and genuine short lift under the chosen
diameter are premises. The universal-template theorem is a separate
way to supply a particular stronger cutoff and norm. -/
theorem commonSized_real_bound
    (s:P→Finset X)(z:P→ℂ)(size:OrderedGasCluster X P→ℝ)
    (s':P'→Finset X')(z':P'→ℂ)(size':OrderedGasCluster X' P'→ℝ)
    (ell:ℕ)(hne:∀ p,(s p).Nonempty)(hne':∀ p,(s' p).Nonempty)
    (hs:Summable (fun c=>‖clusterWeight s z c‖))
    (hs':Summable (fun c=>‖clusterWeight s' z' c‖))
    [Nonempty X][Nonempty X']{mu B Zs Zd:ℝ}(hmu:0≤mu)
    (hN:SizedClusterNorm s z size mu B)(hN':SizedClusterNorm s' z' size' mu B)
    (hmatch:CommonSizedMatching s z size s' z' size' (ell/2:ℝ))
    (hv:Fintype.card X=8*ell^4)(hv':Fintype.card X'=16*ell^4)
    (hZs:0<Zs)(hZd:0<Zd)(hExp:Complex.exp (gasLog s z)=Zs)(hExp':Complex.exp (gasLog s' z')=Zd):
    |2*Real.log Zs-Real.log Zd|≤32*(ell:ℝ)^4*B*Real.exp (-mu*((ell:ℝ)/2)):=by
  have hvol:Fintype.card X'=2*Fintype.card X:=by rw [hv,hv'];omega
  have H:=commonSized_log_bound s z size s' z' size' ((ell:ℝ)/2) hne hne' hs hs' hmu hN hN' hmatch hvol
  have h1:=congrArg norm hExp
  have h2:=congrArg norm hExp'
  rw [Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg hZs.le] at h1
  rw [Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg hZd.le] at h2
  rw [←h1,←h2,Real.log_exp,Real.log_exp]
  have hR:2*(gasLog s z).re-(gasLog s' z').re=(2*gasLog s z-gasLog s' z').re:=by simp [Complex.mul_re]
  rw [hR]
  refine (Complex.abs_re_le_norm _).trans (H.trans ?_)
  rw [hv];push_cast;ring_nf
  exact le_rfl

end TruthMines.Results.YangMills4DMassGap.CommonLocalGas
end

@[expose] public noncomputable section
open Finset
open TruthMines.Core.Probability.StatMech
open TruthMines.Results.YangMills4DMassGap.CommonLocalGas
namespace TruthMines.Results.YangMills4DMassGap.TwoSeam

variable {P P':Type*}[DecidableEq P][Fintype P][DecidableEq P'][Fintype P']

omit [DecidableEq P] [Fintype P] [DecidableEq P'] [Fintype P'] in
theorem finite_rg_diameter_budget
    (Zs Zd:ℕ→ℝ)(L ratio:ℕ→ℕ)(c es ed:ℕ→ℝ)(J:ℕ)
    [NeZero (L J)]
    (s:P→Finset (ShortCoarseSites (L J)))(z:P→ℂ)
    (size:OrderedGasCluster (ShortCoarseSites (L J)) P→ℝ)
    (s':P'→Finset (DoubleCoarseSites (L J)))(z':P'→ℂ)
    (size':OrderedGasCluster (DoubleCoarseSites (L J)) P'→ℝ)
    {mu B:ℝ}(hmu:0≤mu)
    (hcompat:∀ j<J,L j=ratio j*L (j+1))
    (hZs:∀ j≤J,0<Zs j)(hZd:∀ j≤J,0<Zd j)
    (hs:∀ j<J,Zs j=Real.exp (c j*shortVolume (L j))*Zs (j+1)*Real.exp (es j))
    (hd:∀ j<J,Zd j=Real.exp (c j*doubleVolume (L j))*Zd (j+1)*Real.exp (ed j))
    (hne:∀ p,(s p).Nonempty)(hne':∀ p,(s' p).Nonempty)
    (hSum:Summable (fun q=>‖clusterWeight s z q‖))
    (hSum':Summable (fun q=>‖clusterWeight s' z' q‖))
    (hNorm:SizedClusterNorm s z size mu B)(hNorm':SizedClusterNorm s' z' size' mu B)
    (hmatch:CommonSizedMatching s z size s' z' size' ((L J:ℝ)/2))
    (hExp:Complex.exp (gasLog s z)=Zs J)(hExp':Complex.exp (gasLog s' z')=Zd J):
    L 0=(∏ j∈range J,ratio j)*L J ∧
    rgDefect Zs Zd 0=rgDefect Zs Zd J+∑ j∈range J,rgError es ed j ∧
    |rgDefect Zs Zd 0|≤32*(L J:ℝ)^4*B*Real.exp (-mu*((L J:ℝ)/2))+
      ∑ j∈range J,|rgError es ed j|:=by
  have H:=commonSized_real_bound s z size s' z' size' (L J) hne hne' hSum hSum' hmu
    hNorm hNorm' hmatch (card_shortCoarseSites (L J)) (card_doubleCoarseSites (L J))
    (hZs J le_rfl) (hZd J le_rfl) hExp hExp'
  exact ⟨rg_length_product L ratio J hcompat,
    finite_rg_identity Zs Zd L c es ed J hZs hZd hs hd,
    finite_rg_budget Zs Zd L c es ed J hZs hZd hs hd H⟩

end TruthMines.Results.YangMills4DMassGap.TwoSeam
end
