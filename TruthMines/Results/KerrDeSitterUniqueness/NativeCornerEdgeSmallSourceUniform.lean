/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEdgeAllOrdersActual
import Mathlib.Tactic

/-! # Uniform arbitrary small source mass for actual matched edges -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The established actual trace ceiling gives arbitrarily small local
source mass along each escaping sequence, without a measure limit. -/
theorem nativeCornerMatchedEdge_small_source_mass_actual_sequence {Λ r0 δ B d Mmax ε:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(hε:0<ε)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(left north upper:Bool)
    (time:ℕ→ℝ)(htime:Tendsto time atTop atTop)
    (hpar:∀ᶠ n in atTop,(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax):
    ∃r∈Ioo (0:ℝ) (Real.pi/64),∀ᶠ n in atTop,
      let q:=nativeCornerMatchedEdgeQ (S n) (T n) left north upper r0 B (time n)
      IntegrableOn (fun z=>-Δ q z) (ball 0 r)∧
      (∀z∈ball 0 r,0≤-Δ q z)∧
      (∫z in ball 0 r,-Δ q z)≤ε:=by
  obtain ⟨a,ha,haR,D,hD,H⟩:=nativeCornerMatchedEdge_trace_sup_actual_sequence
    hΛ hr hry hrδ hδ hδπ hB hd hMmax S T left north upper time htime hpar
  exact nativeCornerMatchedEdge_small_source_mass_from_trace_sup
    hΛ hr hry hrδ hδ hδπ hB hd hMmax ha haR hD hε S T left north upper time htime hpar H

private structure EdgeSourceInput (Λ r0 δ B d Mmax:ℝ) where
  S : Space
  T : GlobalTwist S
  t : ℝ
  lambdaEq : S.Λ=Λ
  radiusLe : r0≤S.μ*Real.pi/2
  collar : ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B
  normalization : nativePolarNormalization S T r0 δ B d≤Mmax

/-- A fixed-bound version of the sequential shrinking-disk argument.
Unlike a general local moment estimate the prescribed bound never grows. -/
private theorem uniform_small_source_of_sequence {ι:Type*}
    (time:ι→ℝ)(F:ι→Plane→ℝ){R ε:ℝ}(hR:0<R)
    (hseq:∀v:ℕ→ι,Tendsto (time∘v) atTop atTop→
      ∃r∈Ioo (0:ℝ) R,∀ᶠ n in atTop,
        IntegrableOn (F (v n)) (ball 0 r)∧
        (∀z∈ball 0 r,0≤F (v n) z)∧(∫z in ball 0 r,F (v n) z)≤ε):
    ∃tmin≥2,∃r∈Ioo (0:ℝ) R,∀i:ι,tmin≤time i→
      IntegrableOn (F i) (ball 0 r)∧
      (∀z∈ball 0 r,0≤F i z)∧(∫z in ball 0 r,F i z)≤ε:=by
  classical
  let good (r:ℝ)(i:ι):Prop:=
    IntegrableOn (F i) (ball 0 r)∧
    (∀z∈ball 0 r,0≤F i z)∧(∫z in ball 0 r,F i z)≤ε
  change ∃tmin≥2,∃r∈Ioo (0:ℝ) R,∀i:ι,tmin≤time i→good r i
  by_contra H
  let rad (n:ℕ):ℝ:=min (R/2) (1/((n:ℝ)+1))
  have hrad(n:ℕ):rad n∈Ioo (0:ℝ) R:=
    ⟨lt_min (by positivity) (by positivity),(min_le_left _ _).trans_lt (by linarith)⟩
  have hbad(n:ℕ):∃i:ι,(n:ℝ)+2≤time i∧¬good (rad n) i:=by
    by_contra hn
    apply H
    refine ⟨(n:ℝ)+2,by linarith [Nat.cast_nonneg (α:=ℝ) n],rad n,hrad n,?_⟩
    intro i hi
    by_contra hg
    exact hn ⟨i,hi,hg⟩
  choose v hv using hbad
  have htime:Tendsto (time∘v) atTop atTop:=by
    refine tendsto_atTop.2 ?_
    intro b
    have Hn:Tendsto (fun n:ℕ=>(n:ℝ)+2) atTop atTop:=
      tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
    filter_upwards [tendsto_atTop.1 Hn b] with n hn
    exact hn.trans (hv n).1
  obtain ⟨r,hr,hs⟩:=hseq v htime
  have Hnat:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hsmall:∀ᶠ n:ℕ in atTop,rad n≤r:=by
    filter_upwards [tendsto_atTop.1 Hnat (1/r)] with n hn
    have hm:1≤(n:ℝ)*r:=(div_le_iff₀ hr.1).mp hn
    have hn':0<(n:ℝ)+1:=by positivity
    apply (min_le_right _ _).trans
    apply (div_le_iff₀ hn').mpr
    linarith only [hm,hr.1]
  have hfalse:∀ᶠ n:ℕ in atTop,False:=by
    filter_upwards [hs,hsmall] with n hn hnrad
    obtain ⟨hI,h0,hM⟩:=hn
    have hsub:ball (0:Plane) (rad n)⊆ball 0 r:=ball_subset_ball hnrad
    have hnon:0≤ᵐ[volume.restrict (ball (0:Plane) r)] F (v n):=
      (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall h0)
    exact (hv n).2 ⟨hI.mono_set hsub,fun z hz=>h0 z (hsub hz),
      (setIntegral_mono_set hI hnon hsub.eventuallySubset).trans hM⟩
  exact hfalse.exists.choose_spec

/-- Uniform small source mass on an actual matched-edge disk in the
fixed class. The radius and late-time threshold depend on the prescribed
epsilon and class parameters, not the actual solution or time. -/
theorem nativeCornerMatchedEdge_small_source_mass_uniform {Λ r0 δ B d Mmax ε:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(hε:0<ε)
    (left north upper:Bool):
    ∃tmin≥2,∃r∈Ioo (0:ℝ) (Real.pi/64),
      ∀(S:Space)(T:GlobalTwist S)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)→
      nativePolarNormalization S T r0 δ B d≤Mmax→
      let q:=nativeCornerMatchedEdgeQ S T left north upper r0 B t
      IntegrableOn (fun z=>-Δ q z) (ball 0 r)∧
      (∀z∈ball 0 r,0≤-Δ q z)∧
      (∫z in ball 0 r,-Δ q z)≤ε:=by
  let I:=EdgeSourceInput Λ r0 δ B d Mmax
  let time (i:I):ℝ:=i.t
  let F(i:I)(z:E₂):ℝ:=-Δ (nativeCornerMatchedEdgeQ i.S i.T left north upper r0 B i.t) z
  have hseq:∀v:ℕ→I,Tendsto (time∘v) atTop atTop→
      ∃r∈Ioo (0:ℝ) (Real.pi/64),∀ᶠ n in atTop,
        IntegrableOn (F (v n)) (ball 0 r)∧
        (∀z∈ball 0 r,0≤F (v n) z)∧(∫z in ball 0 r,F (v n) z)≤ε:=by
    intro v hv
    exact nativeCornerMatchedEdge_small_source_mass_actual_sequence hΛ hr hry hrδ hδ hδπ hB hd hMmax hε
      (fun n=>(v n).S) (fun n=>(v n).T) left north upper (fun n=>(v n).t) hv
      (Eventually.of_forall fun n=>⟨(v n).lambdaEq,(v n).radiusLe,(v n).collar,(v n).normalization⟩)
  obtain ⟨tmin,htmin,r,hr',H⟩:=uniform_small_source_of_sequence time F (R:=Real.pi/64) (by positivity) hseq
  refine ⟨tmin,htmin,r,hr',?_⟩
  intro S T t ht hS hrx hb hM
  exact H (⟨S,T,t,hS,hrx,hb,hM⟩:I) ht

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
