/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.CommonLocalGasRooted
import Mathlib.Tactic

/-! # Common local gas: literal rooted overlap matching

The local consistency assumption is a matching of actual rooted
connected polymer configurations below the injectivity threshold.
The matching preserves occurrences (including repetitions),
the overlap graph, each activity, and the actual site support
incidence under a bijection carrying the root. It is not an
assumption of equal pressure coefficients. Distinct unrelated
gases need not satisfy it. -/

@[expose] public noncomputable section
open Finset
open TruthMines.Core.Probability.StatMech
open TruthMines.Results.YangMills4DMassGap.MandatoryCover
namespace TruthMines.Results.YangMills4DMassGap.CommonLocalGas

variable {X P X' P':Type*}
  [DecidableEq X] [Fintype X] [DecidableEq P] [Fintype P]
  [DecidableEq X'] [Fintype X'] [DecidableEq P'] [Fintype P']

def ShortRooted (support:P→Finset X)(order:P→ℕ)(x:X)(m:ℕ):Type _:=
  {c:Σ n,Fin n→X⊕P // x∈clusterSites support c ∧ clusterOrder order c<m ∧
    (incompatibilityGraph (gasGraph support) c.2).Connected}

/-- A rooted local lift of the actual occurrences and all their
sites. The graph equality is literal native graph equality. -/
structure RootedLift (s:P→Finset X)(z:P→ℂ)(o:P→ℕ)(x:X)
    (s':P'→Finset X')(z':P'→ℂ)(o':P'→ℕ)(x':X')(m:ℕ)
    (c:ShortRooted s o x m)(d:ShortRooted s' o' x' m) where
  slots : Fin c.1.1 ≃ Fin d.1.1
  sites : {v:X // v∈clusterSites s c.1} ≃ {v:X' // v∈clusterSites s' d.1}
  root : sites ⟨x,c.2.1⟩=⟨x',d.2.1⟩
  incidence : ∀ (i:Fin c.1.1)(v:{v:X // v∈clusterSites s c.1}),
    v.1∈objectSupport s (c.1.2 i) ↔ (sites v).1∈objectSupport s' (d.1.2 (slots i))
  overlap : (incompatibilityGraph (gasGraph s') d.1.2).comap slots =
    incompatibilityGraph (gasGraph s) c.1.2
  activity : ∀ i,probeWeight z (c.1.2 i)=probeWeight z' (d.1.2 (slots i))
  order : ∀ i,probeOrder o (c.1.2 i)=probeOrder o' (d.1.2 (slots i))

/-- Local matching between two periodic images of a common
translation-covariant gas. All and only the short rooted
configurations are paired. No assertion about long winding
configurations is included. -/
def CommonRootedMatching (s:P→Finset X)(z:P→ℂ)(o:P→ℕ)
    (s':P'→Finset X')(z':P'→ℂ)(o':P'→ℕ)(m:ℕ):Prop:=
  ∀ x x',∃ e:ShortRooted s o x m≃ShortRooted s' o' x' m,
    ∀ c,Nonempty (RootedLift s z o x s' z' o' x' m c (e c))

omit [Fintype X] [DecidableEq P] [Fintype P] [Fintype X'] [DecidableEq P'] [Fintype P'] in
theorem RootedLift.clusterWeight_eq {s:P→Finset X}{z:P→ℂ}{o:P→ℕ}{x:X}
    {s':P'→Finset X'}{z':P'→ℂ}{o':P'→ℕ}{x':X'}{m:ℕ}
    {c:ShortRooted s o x m}{d:ShortRooted s' o' x' m}
    (L:RootedLift s z o x s' z' o' x' m c d):
    clusterWeight s z c.1=clusterWeight s' z' d.1:=by
  have hn:c.1.1=d.1.1:=by simpa using Fintype.card_congr L.slots
  have hu:ursell (incompatibilityGraph (gasGraph s) c.1.2)=
      ursell (incompatibilityGraph (gasGraph s') d.1.2):=by
    rw [←L.overlap,ursell_congr]
  have hp:(∏ i:Fin c.1.1,probeWeight z (c.1.2 i))=
      ∏ j:Fin d.1.1,probeWeight z' (d.1.2 j):=
    Fintype.prod_equiv L.slots _ _ L.activity
  simp only [clusterWeight,polymerClusterWeight,hn,hu,hp]

omit [Fintype X] [DecidableEq P] [Fintype P] [Fintype X'] [DecidableEq P'] [Fintype P'] in
theorem RootedLift.rootQuotient_eq {s:P→Finset X}{z:P→ℂ}{o:P→ℕ}{x:X}
    {s':P'→Finset X'}{z':P'→ℂ}{o':P'→ℕ}{x':X'}{m:ℕ}
    {c:ShortRooted s o x m}{d:ShortRooted s' o' x' m}
    (L:RootedLift s z o x s' z' o' x' m c d):
    rootQuotient s z c.1=rootQuotient s' z' d.1:=by
  have hc:(clusterSites s c.1).card=(clusterSites s' d.1).card:=by
    simpa using Fintype.card_congr L.sites
  simp only [rootQuotient,L.clusterWeight_eq,hc]

omit [Fintype X] [DecidableEq P] [Fintype P] in
theorem rootedLow_eq_short (s:P→Finset X)(z:P→ℂ)(o:P→ℕ)(x:X)(m:ℕ):
    rootedLow s z o x m=∑' c:ShortRooted s o x m,rootQuotient s z c.1:=by
  classical
  let S:Set (Σ n,Fin n→X⊕P):={c | x∈clusterSites s c ∧ clusterOrder o c<m ∧
    (incompatibilityGraph (gasGraph s) c.2).Connected}
  unfold rootedLow
  calc
    _=∑' c,S.indicator (rootQuotient s z) c:=by
      apply tsum_congr
      intro c
      by_cases hx:x∈clusterSites s c
      · by_cases hm:clusterOrder o c<m
        · by_cases hconn:(incompatibilityGraph (gasGraph s) c.2).Connected
          · simp [hx,hm,hconn,RootWeight,Set.indicator,S]
          · have hz:clusterWeight s z c=0:=by
              by_contra h
              exact hconn (connected_of_polymerClusterWeight_ne_zero h)
            simp [hx,hm,hconn,RootWeight,Set.indicator,S,rootQuotient,hz]
        · simp [hm,Set.indicator,S]
      · simp [hx,RootWeight,Set.indicator,S]
    _=_:=(_root_.tsum_subtype S (rootQuotient s z)).symm

omit [Fintype X] [DecidableEq P] [Fintype P] [Fintype X'] [DecidableEq P'] [Fintype P'] in
/-- Equality of the short rooted pressure contribution follows
from actual local overlap matching and activity equality. -/
theorem commonRooted_low_eq (s:P→Finset X)(z:P→ℂ)(o:P→ℕ)
    (s':P'→Finset X')(z':P'→ℂ)(o':P'→ℕ)(m:ℕ)
    (h:CommonRootedMatching s z o s' z' o' m)(x:X)(x':X'):
    rootedLow s z o x m=rootedLow s' z' o' x' m:=by
  obtain ⟨e,he⟩:=h x x'
  rw [rootedLow_eq_short,rootedLow_eq_short,←e.tsum_eq (fun d=>rootQuotient s' z' d.1)]
  apply tsum_congr
  intro c
  exact (he c).some.rootQuotient_eq

theorem commonRooted_log_difference_bound (s:P→Finset X)(z:P→ℂ)(o:P→ℕ)
    (s':P'→Finset X')(z':P'→ℂ)(o':P'→ℕ)
    (hs:∀ p,(s p).Nonempty)(hs':∀ p,(s' p).Nonempty)
    [Nonempty X] [Nonempty X']
    {q:ℝ}(hq:1<q)(hM:SiteActivityBound s z o q)(hM':SiteActivityBound s' z' o' q)
    (m:ℕ)(hmatch:CommonRootedMatching s z o s' z' o' m)
    (hvolume:Fintype.card X'=2*Fintype.card X):
    ‖2*gasLog s z-gasLog s' z'‖≤4*(Fintype.card X:ℝ)*(q^m)⁻¹:=by
  let x₀:X:=Classical.choice ‹Nonempty X›
  let x₁:X':=Classical.choice ‹Nonempty X'›
  let low:=rootedLow s z o x₀ m
  have hsL(x:X):rootedLow s z o x m=low:=
    (commonRooted_low_eq s z o s' z' o' m hmatch x x₁).trans
      (commonRooted_low_eq s z o s' z' o' m hmatch x₀ x₁).symm
  have hdL(x:X'):rootedLow s' z' o' x m=low:=
    (commonRooted_low_eq s z o s' z' o' m hmatch x₀ x).symm
  rw [gasLog_rooted_split s z o hs hq hM m,gasLog_rooted_split s' z' o' hs' hq hM' m]
  simp only [hsL,hdL,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hvolume]
  push_cast
  have hh:2*((Fintype.card X:ℂ)*low+∑ x:X,rootedHigh s z o x m)-
      (2*(Fintype.card X:ℂ)*low+∑ x:X',rootedHigh s' z' o' x m)=
      2*(∑ x:X,rootedHigh s z o x m)-(∑ x:X',rootedHigh s' z' o' x m):=by ring
  rw [hh]
  have h₁:‖∑ x:X,rootedHigh s z o x m‖≤(Fintype.card X:ℝ)*(q^m)⁻¹:=by
    refine (norm_sum_le _ _).trans ?_
    calc
      _≤∑ _x:X,(q^m)⁻¹:=sum_le_sum fun x _=>rootedHigh_norm_le s z o hs hq hM x m
      _=_:=by simp [nsmul_eq_mul]
  have h₂:‖∑ x:X',rootedHigh s' z' o' x m‖≤(Fintype.card X':ℝ)*(q^m)⁻¹:=by
    refine (norm_sum_le _ _).trans ?_
    calc
      _≤∑ _x:X',(q^m)⁻¹:=sum_le_sum fun x _=>rootedHigh_norm_le s' z' o' hs' hq hM' x m
      _=_:=by simp [nsmul_eq_mul]
  have hvol:(Fintype.card X':ℝ)=2*(Fintype.card X:ℝ):=by exact_mod_cast hvolume
  have H:=norm_sub_le (2*(∑ x:X,rootedHigh s z o x m)) (∑ x:X',rootedHigh s' z' o' x m)
  rw [norm_mul,show ‖(2:ℂ)‖=2 by norm_num] at H
  rw [hvol] at h₂
  linarith only [H,h₁,h₂]

end TruthMines.Results.YangMills4DMassGap.CommonLocalGas
end
