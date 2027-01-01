/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.CommonLatticeMatching
public import TruthMines.Results.YangMills4DMassGap.FiniteRGContinuation
import Mathlib.Tactic

/-! # Exact short-order cancellation and a finite continuation budget

A common translation-invariant lattice template family is projected
to both actual tori. Its short rooted clusters are now matched by
the universal-cover construction, so the native weighted KP theorem
gives the remaining total-diameter tail. The weighted activity
condition and the actual partition representations remain explicit. -/

@[expose] public noncomputable section
open Finset
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.Probability.StatMech
open TruthMines.Results.YangMills4DMassGap.ContinuumBridge
namespace TruthMines.Results.YangMills4DMassGap.CommonLocalGas

variable {A:Type*}[Fintype A][DecidableEq A]

omit [Fintype A] [DecidableEq A] in
theorem universalQuotient_rootedLow_eq (F:CommonLatticeFamily A)(L L':Fin 4→ℕ)
    [∀ i,NeZero (L i)][∀ i,NeZero (L' i)]{m:ℕ}(hL:∀ i,m≤L i)(hL':∀ i,m≤L' i)
    (x:Site4D L)(x':Site4D L'):
    rootedLow (quotientSupport F L) (quotientActivity F L) (quotientOrder F L) x m=
      rootedLow (quotientSupport F L') (quotientActivity F L') (quotientOrder F L') x' m:=
  commonRooted_low_eq _ _ _ _ _ _ _ (universalQuotient_commonMatching F L L' hL hL') x x'

theorem shortCoarse_minLength (ell:ℕ)(i:Fin 4):ell≤(Fin.cons ell (twoBoxStage ell 0):Fin 4→ℕ) i:=by
  refine Fin.cases ?_ (fun j=>?_) i
  · simp
  · simp [twoBoxStage];omega

theorem doubleCoarse_minLength (ell:ℕ)(i:Fin 4):ell≤(Fin.cons (2*ell) (twoBoxStage ell 0):Fin 4→ℕ) i:=by
  refine Fin.cases ?_ (fun j=>?_) i <;> simp [twoBoxStage] <;> omega

def universalWindingTail (ell:ℕ)(q:ℝ):ℝ:=32*(ell:ℝ)^4*(q^ell)⁻¹

theorem universalQuotient_coarse_bound (F:CommonLatticeFamily A)(ell:ℕ)[NeZero ell]
    {q:ℝ}(hq:1<q)
    (hS:SiteActivityBound (quotientSupport F (Fin.cons ell (twoBoxStage ell 0)))
      (quotientActivity F (Fin.cons ell (twoBoxStage ell 0)))
      (quotientOrder F (Fin.cons ell (twoBoxStage ell 0))) q)
    (hD:SiteActivityBound (quotientSupport F (Fin.cons (2*ell) (twoBoxStage ell 0)))
      (quotientActivity F (Fin.cons (2*ell) (twoBoxStage ell 0)))
      (quotientOrder F (Fin.cons (2*ell) (twoBoxStage ell 0))) q)
    {Zs Zd:ℝ}(hZs:0<Zs)(hZd:0<Zd)
    (hs:gasPartition (quotientSupport F (Fin.cons ell (twoBoxStage ell 0)))
      (quotientActivity F (Fin.cons ell (twoBoxStage ell 0)))=Zs)
    (hd:gasPartition (quotientSupport F (Fin.cons (2*ell) (twoBoxStage ell 0)))
      (quotientActivity F (Fin.cons (2*ell) (twoBoxStage ell 0)))=Zd):
    |2*Real.log Zs-Real.log Zd|≤universalWindingTail ell q:=by
  let Ls : Fin 4→ℕ := Fin.cons ell (twoBoxStage ell 0)
  let Ld : Fin 4→ℕ := Fin.cons (2*ell) (twoBoxStage ell 0)
  have hnS:∀ p,(quotientSupport F Ls p).Nonempty:=fun p=>(F.nonempty p.2).image _
  have hnD:∀ p,(quotientSupport F Ld p).Nonempty:=fun p=>(F.nonempty p.2).image _
  have hmatch:=universalQuotient_commonMatching F Ls Ld (shortCoarse_minLength ell) (doubleCoarse_minLength ell)
  have hv:Fintype.card (Site4D Ls)=8*ell^4:=card_shortCoarseSites ell
  have hv':Fintype.card (Site4D Ld)=16*ell^4:=card_doubleCoarseSites ell
  have hvol:Fintype.card (Site4D Ld)=2*Fintype.card (Site4D Ls):=by rw [hv,hv'];omega
  have H:=commonRooted_log_difference_bound _ _ _ _ _ _ hnS hnD hq hS hD ell hmatch hvol
  rw [real_log_partition_eq _ _ _ hnS hq hS hZs hs,
    real_log_partition_eq _ _ _ hnD hq hD hZd hd]
  have hR:2*(gasLog (quotientSupport F Ls) (quotientActivity F Ls)).re-
      (gasLog (quotientSupport F Ld) (quotientActivity F Ld)).re=
      (2*gasLog (quotientSupport F Ls) (quotientActivity F Ls)-
        gasLog (quotientSupport F Ld) (quotientActivity F Ld)).re:=by simp [Complex.mul_re]
  rw [hR]
  refine (Complex.abs_re_le_norm _).trans (H.trans ?_)
  rw [hv];push_cast
  unfold universalWindingTail
  ring_nf
  exact le_rfl

/-- The stronger total-diameter weighted result, in the exponential
form used by finite continuation. It also applies to diameter-zero
physical singleton templates at arbitrarily large order. -/
theorem universalWindingTail_exp (ell:ℕ)(mu:ℝ):
    universalWindingTail ell (Real.exp mu)=32*(ell:ℝ)^4*Real.exp (-mu*(ell:ℝ)):=by
  unfold universalWindingTail
  rw [←Real.exp_nat_mul,←Real.exp_neg]
  simp only [neg_mul, mul_comm (ell:ℝ) mu]

end TruthMines.Results.YangMills4DMassGap.CommonLocalGas

namespace TruthMines.Results.YangMills4DMassGap.TwoSeam

open TruthMines.Results.YangMills4DMassGap.CommonLocalGas

variable {A:Type*}[Fintype A][DecidableEq A]

theorem finite_rg_universal_quotient_budget
    (Zs Zd:ℕ→ℝ)(L ratio:ℕ→ℕ)(c es ed:ℕ→ℝ)(J:ℕ)
    [NeZero (L J)] (F:CommonLatticeFamily A){mu:ℝ}(hmu:0<mu)
    (hcompat:∀ j<J,L j=ratio j*L (j+1))
    (hZs:∀ j≤J,0<Zs j)(hZd:∀ j≤J,0<Zd j)
    (hs:∀ j<J,Zs j=Real.exp (c j*shortVolume (L j))*Zs (j+1)*Real.exp (es j))
    (hd:∀ j<J,Zd j=Real.exp (c j*doubleVolume (L j))*Zd (j+1)*Real.exp (ed j))
    (hS:SiteActivityBound (quotientSupport F (Fin.cons (L J) (twoBoxStage (L J) 0)))
      (quotientActivity F (Fin.cons (L J) (twoBoxStage (L J) 0)))
      (quotientOrder F (Fin.cons (L J) (twoBoxStage (L J) 0))) (Real.exp mu))
    (hD:SiteActivityBound (quotientSupport F (Fin.cons (2*L J) (twoBoxStage (L J) 0)))
      (quotientActivity F (Fin.cons (2*L J) (twoBoxStage (L J) 0)))
      (quotientOrder F (Fin.cons (2*L J) (twoBoxStage (L J) 0))) (Real.exp mu))
    (hPartS:gasPartition (quotientSupport F (Fin.cons (L J) (twoBoxStage (L J) 0)))
      (quotientActivity F (Fin.cons (L J) (twoBoxStage (L J) 0)))=Zs J)
    (hPartD:gasPartition (quotientSupport F (Fin.cons (2*L J) (twoBoxStage (L J) 0)))
      (quotientActivity F (Fin.cons (2*L J) (twoBoxStage (L J) 0)))=Zd J):
    L 0=(∏ j∈range J,ratio j)*L J ∧
    rgDefect Zs Zd 0=rgDefect Zs Zd J+∑ j∈range J,rgError es ed j ∧
    |rgDefect Zs Zd 0|≤32*(L J:ℝ)^4*Real.exp (-mu*(L J:ℝ))+
      ∑ j∈range J,|rgError es ed j|:=by
  have H:=universalQuotient_coarse_bound F (L J) (Real.one_lt_exp_iff.mpr hmu) hS hD
    (hZs J le_rfl) (hZd J le_rfl) hPartS hPartD
  rw [universalWindingTail_exp] at H
  exact ⟨rg_length_product L ratio J hcompat,finite_rg_identity Zs Zd L c es ed J hZs hZd hs hd,
    finite_rg_budget Zs Zd L c es ed J hZs hZd hs hd H⟩

end TruthMines.Results.YangMills4DMassGap.TwoSeam
end
