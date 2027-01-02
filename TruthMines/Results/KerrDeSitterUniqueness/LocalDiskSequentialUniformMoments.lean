/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGreenIdentity
import Mathlib.Tactic

/-! # From sequential local moment estimates to a uniform late-time disk

Negating the desired uniform assertion gives a sequence of arbitrarily
late indices with failures at shrinking disks and growing bounds.
Restricting an eventual fixed-disk estimate along that sequence
contradicts the failure. This is an actual ordinary-integral statement
for nonnegative functions, not a compactness or measure-limit theorem.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory Function
open scoped Topology

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

/-- If every time-divergent sequence has an eventual pair of local
moment bounds on a disk of some fixed positive radius, the entire
late-time class has such bounds on a common positive disk. Both
functions are nonnegative so the bounds restrict to smaller disks. -/
theorem exists_uniform_local_moments_of_sequence {ι:Type*}
    (time:ι→ℝ)(F G:ι→Plane→ℝ){R:ℝ}(hR:0<R)
    (hF:∀i z,0≤F i z)(hG:∀i z,0≤G i z)
    (hseq:∀u:ℕ→ι,Tendsto (time∘u) atTop atTop→
      ∃r∈Ioo (0:ℝ) R,∃C≥0,∀ᶠ n in atTop,
        IntegrableOn (F (u n)) (ball 0 r)∧
        (∫ z in ball (0:Plane) r,F (u n) z)≤C∧
        IntegrableOn (G (u n)) (ball 0 r)∧
        (∫ z in ball (0:Plane) r,G (u n) z)≤C):
    ∃tmin≥2,∃r∈Ioo (0:ℝ) R,∃C≥0,∀i:ι,tmin≤time i→
      IntegrableOn (F i) (ball 0 r)∧
      (∫ z in ball (0:Plane) r,F i z)≤C∧
      IntegrableOn (G i) (ball 0 r)∧
      (∫ z in ball (0:Plane) r,G i z)≤C:=by
  classical
  let good (r C:ℝ)(i:ι):Prop:=
    IntegrableOn (F i) (ball 0 r)∧
      (∫ z in ball (0:Plane) r,F i z)≤C∧
      IntegrableOn (G i) (ball 0 r)∧
      (∫ z in ball (0:Plane) r,G i z)≤C
  change ∃tmin≥2,∃r∈Ioo (0:ℝ) R,∃C≥0,∀i:ι,tmin≤time i→good r C i
  by_contra H
  let rad (n:ℕ):ℝ:=min (R/2) (1/((n:ℝ)+1))
  have hrad(n:ℕ):rad n∈Ioo (0:ℝ) R:=
    ⟨lt_min (by positivity) (by positivity),
      (min_le_left _ _).trans_lt (by linarith)⟩
  have hbad(n:ℕ):∃i:ι,(n:ℝ)+2≤time i∧¬good (rad n) (n:ℝ) i:=by
    by_contra hn
    apply H
    refine ⟨(n:ℝ)+2,by linarith [Nat.cast_nonneg (α:=ℝ) n],rad n,hrad n,n,by positivity,?_⟩
    intro i hi
    by_contra hg
    exact hn ⟨i,hi,hg⟩
  choose u hu using hbad
  have htime:Tendsto (time∘u) atTop atTop:=by
    refine tendsto_atTop.2 ?_
    intro b
    have Hn:Tendsto (fun n:ℕ=>(n:ℝ)+2) atTop atTop:=
      tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
    filter_upwards [tendsto_atTop.1 Hn b] with n hn
    exact hn.trans (hu n).1
  obtain ⟨r,hr,C,hC,hs⟩:=hseq u htime
  have Hnat:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hsmall:∀ᶠ n:ℕ in atTop,rad n≤r:=by
    filter_upwards [tendsto_atTop.1 Hnat (1/r)] with n hn
    have hm:1≤(n:ℝ)*r:=(div_le_iff₀ hr.1).mp hn
    have hn':0<(n:ℝ)+1:=by positivity
    apply (min_le_right _ _).trans
    apply (div_le_iff₀ hn').mpr
    linarith only [hm,hr.1]
  have hlarge:∀ᶠ n:ℕ in atTop,C≤(n:ℝ):=tendsto_atTop.1 Hnat C
  have hfalse:∀ᶠ n:ℕ in atTop,False:=by
    filter_upwards [hs,hsmall,hlarge] with n hn hnrad hnC
    obtain ⟨hFI,hFM,hGI,hGM⟩:=hn
    have hsub:ball (0:Plane) (rad n)⊆ball 0 r:=ball_subset_ball hnrad
    apply (hu n).2
    exact ⟨hFI.mono_set hsub,
      ((setIntegral_mono_set hFI (Eventually.of_forall (hF (u n))) hsub.eventuallySubset).trans hFM).trans hnC,
      hGI.mono_set hsub,
      ((setIntegral_mono_set hGI (Eventually.of_forall (hG (u n))) hsub.eventuallySubset).trans hGM).trans hnC⟩
  exact hfalse.exists.choose_spec

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
