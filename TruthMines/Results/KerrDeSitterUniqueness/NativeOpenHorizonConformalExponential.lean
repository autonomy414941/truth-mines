/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenHorizonSubcritical
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHorizonConformalExponential
import Mathlib.Tactic

/-! # Actual reflected horizon conformal integrability

The fixed-spin energy estimate and both true horizon area bounds give
a common away-axis reflected disk on which the actual exponential of
the conformal factor has a uniform moment of order strictly above one.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory
open scoped ContDiff Topology Laplacian ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem nativeOpenHorizon_sigma (S : Space) (T : GlobalTwist S) (right : Bool)
    (c : ℝ) (z : E₂) :
    nativeOpenHorizonQ S T right c z-nativeOpenHorizonP S T right c z=
      nativeOpenHorizonPull S right c S.a z := by
  change (actualTargetBackground S T).q _-(actualTargetBackground S T).p _=_
  rw [show (actualTargetBackground S T).q=fun p=>S.a p+Real.log (S.V p) from
    nativeRegularFields_conformalLogField S T, nativeOpenHorizon_target_p_eq]
  unfold nativeOpenHorizonPull
  dsimp only
  ring

/-- The actual conformal factor in fixed nonzero angular momentum
and bounded horizon area families has a uniform Lp moment above the
critical exponent on an open-horizon disk away from the polar axes.
The actual bounded local physical width suffices; there is no upper
bound on the original modulus. -/
theorem nativeOpenHorizon_conformal_exponential_uniform_local {Λ J A δ : ℝ}
    (hΛ : 0<Λ) (hJ : J≠0) (hδ : 0<δ) (hδ' : δ<Real.pi/2)
    (S : ℕ→Space) (T : ∀n,GlobalTwist (S n)) (right : ℕ→Bool) (c : ℕ→ℝ)
    (hΛS : ∀n,(S n).Λ=Λ) (hJT : ∀n,(T n).J=J)
    (hLeft : ∀n,(S n).horizonAreaLeft≤A) (hRight : ∀n,(S n).horizonAreaRight≤A)
    (hc : ∀n,c n∈Icc δ (Real.pi-δ)) :
    ∃ r>0,∃ t>2,∃ C≥0,∀ᶠ n in atTop,
      MemLp (fun z=>Real.exp (2*nativeOpenHorizonPull (S n) (right n) (c n) (S n).a z))
        (ENNReal.ofReal (t/2)) (volume.restrict (ball 0 r)) ∧
      IntegrableOn (fun z=>Real.exp (t*nativeOpenHorizonPull (S n) (right n) (c n) (S n).a z))
        (ball 0 r) volume ∧
      (∫ z in ball (0:E₂) r,Real.exp (t*nativeOpenHorizonPull (S n) (right n) (c n) (S n).a z))≤C := by
  obtain ⟨R,hR,M,hM,H⟩:=nativeOpenHorizon_disk_bounds_local hΛ hJ hδ hδ'
  let p:=fun n=>nativeOpenHorizonP (S n) (T n) (right n) (c n)
  let q:=fun n=>nativeOpenHorizonQ (S n) (T n) (right n) (c n)
  have W(n:ℕ):=H (S n) (T n) (right n) (c n) (hΛS n) (hJT n) (hc n)
  have hRδ:R<δ:=by
    obtain ⟨_,_,_,_,_,_,_,_,_,h⟩:=W 0
    linarith
  have hq : ∀ᶠ n in atTop,ContDiffOn ℝ ∞ (q n) (ball 0 (4*R)) ∧
      (∀ z∈ball (0:E₂) (3*R),Δ (q n) z≤0) ∧
      (∫ z in ball (0:E₂) (3*R),|q n z|)≤M ∧
      IntegrableOn (fun t:ℝ=>Real.exp (q n (t•stdBasis 1))) (Ioo (-R) R) ∧
      (∫ t in Ioo (-R) R,Real.exp (q n (t•stdBasis 1)))≤A/(2*Real.pi):=
    Eventually.of_forall fun n=>by
      obtain ⟨_,hs,hl,_,_,_,_,hmq,_,_⟩:=W n
      exact ⟨hs,hl,hmq,nativeOpenHorizon_trace (S n) (T n) (right n) (c n)
        hR hδ hRδ (hc n) (hLeft n) (hRight n)⟩
  have hp : ∀ᶠ n in atTop,ContDiffOn ℝ ∞ (p n) (ball 0 (4*R)) ∧
      IntegrableOn (fun z=>|p n z|) (ball 0 (3*R)) volume ∧
      (∫ z in ball (0:E₂) (3*R),|p n z|)≤M ∧
      IntegrableOn (gradSq (p n)) (ball 0 (3*R)) volume ∧
      (∫ z in ball (0:E₂) (3*R),gradSq (p n) z)≤M :=
    Eventually.of_forall fun n=>by
      obtain ⟨hs,_,_,hip,_,hig,hmp,_,hmg,_⟩:=W n
      exact ⟨hs,hip,hmp,hig,hmg⟩
  obtain ⟨r,hr,t,ht,C,hC,HB⟩:=
    horizon_conformal_exponential_uniform p q hR hM (stdBasis 1) (norm_stdBasis 1) hq hp
  refine ⟨r,hr.1,t,ht,C,hC,?_⟩
  filter_upwards [HB] with n hn
  simpa only [p,q,nativeOpenHorizon_sigma] using hn

theorem nativeOpenHorizon_conformal_exponential_uniform {Λ J L A δ : ℝ}
    (hΛ : 0<Λ) (hJ : J≠0) (hL : 0<L) (hδ : 0<δ) (hδ' : δ<Real.pi/2)
    (S : ℕ→Space) (T : ∀n,GlobalTwist (S n)) (right : ℕ→Bool) (c : ℕ→ℝ)
    (hΛS : ∀n,(S n).Λ=Λ) (hJT : ∀n,(T n).J=J)
    (hwidth : ∀n,(S n).μ*Real.pi≤L)
    (hLeft : ∀n,(S n).horizonAreaLeft≤A) (hRight : ∀n,(S n).horizonAreaRight≤A)
    (hc : ∀n,c n∈Icc δ (Real.pi-δ)) :
    ∃ r>0,∃ t>2,∃ C≥0,∀ᶠ n in atTop,
      MemLp (fun z=>Real.exp (2*nativeOpenHorizonPull (S n) (right n) (c n) (S n).a z))
        (ENNReal.ofReal (t/2)) (volume.restrict (ball 0 r)) ∧
      IntegrableOn (fun z=>Real.exp (t*nativeOpenHorizonPull (S n) (right n) (c n) (S n).a z))
        (ball 0 r) volume ∧
      (∫ z in ball (0:E₂) r,Real.exp (t*nativeOpenHorizonPull (S n) (right n) (c n) (S n).a z))≤C := by
  have _hL:=hL
  have _hwidth:=hwidth
  exact nativeOpenHorizon_conformal_exponential_uniform_local hΛ hJ hδ hδ'
    S T right c hΛS hJT hLeft hRight hc

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
