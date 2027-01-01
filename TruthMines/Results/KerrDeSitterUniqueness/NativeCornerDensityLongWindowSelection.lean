/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerDensityMoment
import Mathlib.Tactic

/-! # Selection from genuine long positive density windows

If arbitrary long actual windows stay above a fixed positive density
moment, choose their midpoints at late times. The already verified
uniform ceiling permits a convergent subsequence of their center
moments. Reindexing preserves the expanding positive windows.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Under the explicit failure of a uniform positive-window exclusion,
actual admissible solutions have selected center times escaping to
infinity, with center density moments converging to a strictly
positive value and expanding centered windows uniformly above dstar.
No limiting PDE or uniform decay is asserted. -/
theorem nativeCornerDensityMoment_long_positive_window_sequence
    {Λ r0 δ B d Mmax dstar:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hdstar:0<dstar)(left north:Bool)(Tstar:ℝ)
    (hfail:∀L:ℝ,0<L→∃(S:Space)(T:GlobalTwist S)(a:ℝ),Tstar≤a∧
      S.Λ=Λ∧r0≤S.μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)∧
      nativePolarNormalization S T r0 δ B d≤Mmax∧
      ∀t∈Icc a (a+2*L),dstar≤nativeCornerDensityMoment S T left north r0 t) :
    ∃C≥0,∃Dstar∈Icc dstar C,0<Dstar∧
      ∃(S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ),
      (∀n,(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
        (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
        nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)∧
      (∀n:ℕ,Tstar+(n:ℝ)+2≤t n)∧Tendsto t atTop atTop∧
      Tendsto (fun n=>nativeCornerDensityMoment (S n) (T n) left north r0 (t n)) atTop (𝓝 Dstar)∧
      (∀n:ℕ,∀s∈Icc (-(n:ℝ)-2) ((n:ℝ)+2),
        dstar≤nativeCornerDensityMoment (S n) (T n) left north r0 (t n+s))∧
      (∀R:ℝ,0≤R→∀ᶠ n in atTop,∀s∈Icc (-R) R,
        dstar≤nativeCornerDensityMoment (S n) (T n) left north r0 (t n+s)) := by
  classical
  obtain ⟨tmin,_,c,_,C,_,C',hC',hupper⟩:=
    nativeCornerDensityMoment_uniform_compare hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  let L(n:ℕ):ℝ := (n:ℝ)+2+max 0 (tmin-Tstar)
  have hL(n:ℕ):0<L n:=by dsimp [L];positivity
  have hpick(n:ℕ):∃(S:Space)(T:GlobalTwist S)(a:ℝ),Tstar≤a∧
      S.Λ=Λ∧r0≤S.μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)∧
      nativePolarNormalization S T r0 δ B d≤Mmax∧
      ∀v∈Icc a (a+2*L n),dstar≤nativeCornerDensityMoment S T left north r0 v :=
    hfail (L n) (hL n)
  choose S T a ha hS hrx hb hM hlow using hpick
  let t(n:ℕ):ℝ := a n+L n
  have hT(n:ℕ):Tstar+(n:ℝ)+2≤t n:=by
    dsimp [t,L]
    linarith [ha n,le_max_left 0 (tmin-Tstar)]
  have hlate(n:ℕ):tmin≤t n:=by
    dsimp [t,L]
    linarith [ha n,le_max_right 0 (tmin-Tstar),Nat.cast_nonneg (α:=ℝ) n]
  have hwindow(n:ℕ)(s:ℝ)(hs:s∈Icc (-(n:ℝ)-2) ((n:ℝ)+2)):
      dstar≤nativeCornerDensityMoment (S n) (T n) left north r0 (t n+s) := by
    apply hlow n
    constructor <;> dsimp [t,L] <;>
      linarith [hs.1,hs.2,le_max_left 0 (tmin-Tstar)]
  let A(n:ℕ):ℝ:=nativeCornerDensityMoment (S n) (T n) left north r0 (t n)
  have hbox(n:ℕ):A n∈Icc dstar C':=by
    constructor
    · have H:=hwindow n 0 ⟨by linarith [Nat.cast_nonneg (α:=ℝ) n],by positivity⟩
      simpa [A] using H
    · exact (hupper (S n) (T n) (t n) (hlate n) (hS n) (hrx n) (hb n) (hM n)).2.2
  obtain ⟨Dstar,hDstar,ψ,hψ,hlim⟩:=isCompact_Icc.tendsto_subseq (x:=A) hbox
  have hN(n:ℕ):(n:ℝ)≤(ψ n:ℝ):=by exact_mod_cast hψ.id_le n
  have htime:Tendsto (fun n=>t (ψ n)) atTop atTop:=by
    apply tendsto_atTop.2
    intro x
    obtain ⟨k,hk⟩:=exists_nat_ge (x-Tstar)
    filter_upwards [eventually_ge_atTop k] with n hn
    have hkn:(k:ℝ)≤(n:ℝ):=by exact_mod_cast hn
    linarith [hT (ψ n),hN n]
  refine ⟨C',hC',Dstar,hDstar,hdstar.trans_le hDstar.1,fun n=>S (ψ n),fun n=>T (ψ n),fun n=>t (ψ n),
    fun n=>⟨hS (ψ n),hrx (ψ n),hb (ψ n),hM (ψ n)⟩,
    fun n=>by linarith [hT (ψ n),hN n],htime,hlim,?_,?_⟩
  · intro n s hs
    exact hwindow (ψ n) s ⟨by linarith [hs.1,hN n],by linarith [hs.2,hN n]⟩
  · intro R _
    obtain ⟨k,hk⟩:=exists_nat_ge R
    filter_upwards [eventually_ge_atTop k] with n hn s hs
    have hkn:(k:ℝ)≤(n:ℝ):=by exact_mod_cast hn
    exact hwindow (ψ n) s ⟨by linarith [hs.1,hN n],by linarith [hs.2,hN n]⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
