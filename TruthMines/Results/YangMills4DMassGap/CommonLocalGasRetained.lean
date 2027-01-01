/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.CommonLocalGasCrossover
public import TruthMines.Results.YangMills4DMassGap.TwoBoxRetainedBridge
import Mathlib.Tactic

/-! # Exact additional-blocking hypothesis on the two coarse tori

The site spaces are the actual periodic short and double boxes,
not arbitrary finite sets of the right cardinality. The
conditional representation records actual polymer weights and
the common rooted local matching, plus the two literal retained
partition identities with a common extensive factor. The
existence of such representations after an additional RG step
is not asserted. -/

@[expose] public noncomputable section
open Filter
open scoped Topology
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Results.YangMills4DMassGap.ContinuumBridge
namespace TruthMines.Results.YangMills4DMassGap.CommonLocalGas

abbrev ShortCoarseSites (ell:ℕ):=Site4D (Fin.cons ell (twoBoxStage ell 0))
abbrev DoubleCoarseSites (ell:ℕ):=Site4D (Fin.cons (2*ell) (twoBoxStage ell 0))

theorem card_shortCoarseSites (ell:ℕ)[NeZero ell]:
    Fintype.card (ShortCoarseSites ell)=8*ell^4:=by
  simp [ShortCoarseSites,Site4D,Fintype.card_pi,ZMod.card,Fin.prod_univ_succ,twoBoxStage]
  ring

theorem card_doubleCoarseSites (ell:ℕ)[NeZero ell]:
    Fintype.card (DoubleCoarseSites ell)=16*ell^4:=by
  simp [DoubleCoarseSites,Site4D,Fintype.card_pi,ZMod.card,Fin.prod_univ_succ,twoBoxStage]
  ring

/-- The explicit data whose existence a further exact RG
continuation must establish. The partition identities are
literal native hard-core partition sums. -/
structure CoarseLocalPair (ell:ℕ)[NeZero ell](r q ZhatS ZhatD:ℝ) where
  ShortLabel : Type
  DoubleLabel : Type
  [finiteShort : Fintype ShortLabel]
  [finiteDouble : Fintype DoubleLabel]
  [decShort : DecidableEq ShortLabel]
  [decDouble : DecidableEq DoubleLabel]
  shortSupport : ShortLabel→Finset (ShortCoarseSites ell)
  doubleSupport : DoubleLabel→Finset (DoubleCoarseSites ell)
  shortActivity : ShortLabel→ℂ
  doubleActivity : DoubleLabel→ℂ
  shortOrder : ShortLabel→ℕ
  doubleOrder : DoubleLabel→ℕ
  shortNonempty : ∀ p,(shortSupport p).Nonempty
  doubleNonempty : ∀ p,(doubleSupport p).Nonempty
  shortPositiveOrder : ∀ p,0<shortOrder p
  doublePositiveOrder : ∀ p,0<doubleOrder p
  shortBound : SiteActivityBound shortSupport shortActivity shortOrder q
  doubleBound : SiteActivityBound doubleSupport doubleActivity doubleOrder q
  commonMatching : CommonRootedMatching shortSupport shortActivity shortOrder
    doubleSupport doubleActivity doubleOrder (windingCutoff ell r)
  freeDensity : ℝ
  shortZ : ℝ
  doubleZ : ℝ
  shortZ_pos : 0<shortZ
  doubleZ_pos : 0<doubleZ
  shortGas : gasPartition shortSupport shortActivity=shortZ
  doubleGas : gasPartition doubleSupport doubleActivity=doubleZ
  shortRetained : ZhatS=Real.exp (freeDensity*(8*(ell:ℝ)^4))*shortZ
  doubleRetained : ZhatD=Real.exp (freeDensity*(16*(ell:ℝ)^4))*doubleZ

attribute [instance] CoarseLocalPair.finiteShort CoarseLocalPair.finiteDouble
  CoarseLocalPair.decShort CoarseLocalPair.decDouble

theorem CoarseLocalPair.retained_bound {ell:ℕ}[NeZero ell]{r q ZhatS ZhatD:ℝ}
    (C:CoarseLocalPair ell r q ZhatS ZhatD)(hq:1<q):
    |2*Real.log ZhatS-Real.log ZhatD|≤windingTailBound ell r q:=by
  have H:=commonLocalGas_crossover C.shortSupport C.shortActivity C.shortOrder
    C.doubleSupport C.doubleActivity C.doubleOrder C.shortNonempty C.doubleNonempty
    hq ell C.shortBound C.doubleBound C.commonMatching (card_shortCoarseSites ell)
    (card_doubleCoarseSites ell) C.shortZ_pos C.doubleZ_pos C.shortGas C.doubleGas
  have hsLog:Real.log ZhatS=C.freeDensity*(8*(ell:ℝ)^4)+Real.log C.shortZ:=
    (congrArg Real.log C.shortRetained).trans (by rw [Real.log_mul (Real.exp_pos _).ne' C.shortZ_pos.ne',Real.log_exp])
  have hdLog:Real.log ZhatD=C.freeDensity*(16*(ell:ℝ)^4)+Real.log C.doubleZ:=
    (congrArg Real.log C.doubleRetained).trans (by rw [Real.log_mul (Real.exp_pos _).ne' C.doubleZ_pos.ne',Real.log_exp])
  rw [hsLog,hdLog]
  have he:2*(C.freeDensity*(8*(ell:ℝ)^4)+Real.log C.shortZ)-
      (C.freeDensity*(16*(ell:ℝ)^4)+Real.log C.doubleZ)=
      2*Real.log C.shortZ-Real.log C.doubleZ:=by ring
  rwa [he]

/-- Source Theorem 11: the common threshold follows uniformly
from the actual common-local-gas representations at the
available scales. This does not assert those representations
for the Yang--Mills trajectory. -/
theorem retained_commonEntry_of_coarseLocalPairs (ell:ℕ→ℕ)[∀ p,NeZero (ell p)]
    (hEll:Tendsto ell atTop atTop){r q:ℝ}(hr:0<r)(hq:1<q)
    (Zs Zd:ℕ→ℕ→ℝ)
    (h:∀ N p,Nonempty (CoarseLocalPair (ell p) r q (Zs N p) (Zd N p))):
    ∃ p,∀ N,2*Real.log (Zs N p)-Real.log (Zd N p)≤(23/1000:ℝ):=by
  apply commonLocalGas_entry_of_bounds (A:=fun N p=>2*Real.log (Zs N p)-Real.log (Zd N p))
    ell hEll hr hq
  intro N p
  exact (h N p).some.retained_bound hq

end TruthMines.Results.YangMills4DMassGap.CommonLocalGas
end
