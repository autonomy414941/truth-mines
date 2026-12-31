/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePolarGeodesicGraph
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # Uniqueness of the actual polar graph

In the integral momentum equation set Z=H(X,y)U, so that
`(yZ)'=y G(X,Z,y)`, and `X'=A(X,Z,y)`. The right sides are
ordinary smooth functions near (x₀,0,0). The two corresponding
Volterra equations are a contraction on a sufficiently small interval.
-/

@[expose] public noncomputable section

open Set Filter Metric
open scoped ContDiff Topology NNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative

namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

local notation "Plane" => ℝ × ℝ
local notation "Triple" => ℝ × ℝ × ℝ

private def polarNormalizedState (H : Plane → ℝ) (z : Triple) : Triple :=
  (z.1,z.2.1/H (z.1,z.2.2),z.2.2)

private def polarNormalizedRHS (H : Plane → ℝ) (z : Triple) : Plane :=
  (graphSlope 1 (polarNormalizedState H z),graphSource 1 H (polarNormalizedState H z))

private theorem polarNormalizedRHS_smooth {H : Plane → ℝ} (hh : ContDiff ℝ ∞ H)
    {x₀ : ℝ} (h0 : 0 < H (x₀,0)) :
    ContDiffAt ℝ 1 (polarNormalizedRHS H) (x₀,0,0) := by
  let p : Triple := (x₀,0,0)
  let h := fun z : Triple => H (z.1,z.2.2)
  let k := fun z : Triple => z.2.1 / h z
  have hs : ContDiff ℝ ∞ h := hh.comp (contDiff_fst.prodMk contDiff_snd.snd)
  have hk : ContDiffAt ℝ 1 k p :=
    contDiff_snd.fst.contDiffAt.div ((hs.of_le (by simp)).contDiffAt) h0.ne'
  have k0 : k p = 0 := by simp [k,p]
  have sr : ContDiffAt ℝ 1 (fun z => Real.sqrt (1-(k z)^2)) p :=
    (contDiffAt_const.sub (hk.pow 2)).sqrt (by simp [k0])
  have sn : Real.sqrt (1-(k p)^2) ≠ 0 := by simp [k0]
  have Hd : ContDiff ℝ ∞ (orbitD 0 H) :=
    (hh.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have Hds : ContDiff ℝ ∞ (fun z : Triple => orbitD 0 H (z.1,z.2.2)) :=
    Hd.comp (contDiff_fst.prodMk contDiff_snd.snd)
  have A := hk.div sr sn
  have G := ((Hds.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).contDiffAt (x:=p)).div sr sn
  have e : polarNormalizedRHS H = (fun z:Triple =>
      (k z / Real.sqrt (1-(k z)^2),orbitD 0 H (z.1,z.2.2)/Real.sqrt (1-(k z)^2))) := by
    funext z
    simp [polarNormalizedRHS,polarNormalizedState,graphSlope,graphSource,k,h]
  rw [e]
  exact A.prodMk G

private theorem polar_mvt_abs {f g : ℝ → ℝ} {t M : ℝ}
    (ht : 0 < t) (h0 : f 0 = 0) (hc : ContinuousOn f (Icc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt f (g s) s)
    (hb : ∀ s ∈ Ioo 0 t, |g s| ≤ M) : |f t| ≤ M*t := by
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope f ht hc
    (fun z hz=>(hd z hz).differentiableAt.differentiableWithinAt)
  rw [(hd s hs).deriv,h0,sub_zero,sub_zero] at he
  have B := hb s hs
  rw [he,abs_div,abs_of_pos ht] at B
  exact (div_le_iff₀ ht).mp B

/-- Two genuine smooth axis graphs with the same prescribed axis point
are identical near that point. This proves the uniqueness asserted
by the integral contraction (7.8), without assuming distance minimality. -/
theorem polarAxisGraph_local_unique {H : Plane → ℝ} (hH : ContDiff ℝ ∞ H)
    {x₀ r : ℝ} (hr : 0 < r) (hp : 0 < H (x₀,0))
    {X₁ U₁ X₂ U₂ : ℝ → ℝ}
    (hX₁ : ContDiffOn ℝ ∞ X₁ (Ioo (-r) r)) (hU₁ : ContDiffOn ℝ ∞ U₁ (Ioo (-r) r))
    (hX₂ : ContDiffOn ℝ ∞ X₂ (Ioo (-r) r)) (hU₂ : ContDiffOn ℝ ∞ U₂ (Ioo (-r) r))
    (hx₁ : X₁ 0 = x₀) (hx₂ : X₂ 0 = x₀) (hu₁ : U₁ 0 = 0) (hu₂ : U₂ 0 = 0)
    (dx₁ : ∀ s ∈ Ioo 0 r, HasDerivAt X₁ (graphSlope 1 (axisGraphJet X₁ U₁ s)) s)
    (dx₂ : ∀ s ∈ Ioo 0 r, HasDerivAt X₂ (graphSlope 1 (axisGraphJet X₂ U₂ s)) s)
    (pm₁ : ∀ s ∈ Ioo 0 r, HasDerivAt (graphMomentum H X₁ U₁)
      (s*graphSource 1 H (axisGraphJet X₁ U₁ s)) s)
    (pm₂ : ∀ s ∈ Ioo 0 r, HasDerivAt (graphMomentum H X₂ U₂)
      (s*graphSource 1 H (axisGraphJet X₂ U₂ s)) s) :
    ∃ ε > 0, ε < r ∧ EqOn X₁ X₂ (Icc 0 ε) ∧ EqOn U₁ U₂ (Icc 0 ε) := by
  let Z₁ := fun s => H (X₁ s,s)*U₁ s
  let Z₂ := fun s => H (X₂ s,s)*U₂ s
  let S₁ := fun s : ℝ => (X₁ s,Z₁ s,s)
  let S₂ := fun s : ℝ => (X₂ s,Z₂ s,s)
  let p : Triple := (x₀,0,0)
  let F := polarNormalizedRHS H
  have Z₁0 : Z₁ 0 = 0 := by simp [Z₁,hu₁]
  have Z₂0 : Z₂ 0 = 0 := by simp [Z₂,hu₂]
  have S₁0 : S₁ 0 = p := by simp [S₁,p,hx₁,Z₁0]
  have S₂0 : S₂ 0 = p := by simp [S₂,p,hx₂,Z₂0]
  let I := Ioo (-r) r
  have hi : (0:ℝ)∈I := ⟨neg_lt_zero.mpr hr,hr⟩
  have Hc₁ : ContinuousOn (fun s => H (X₁ s,s)) I :=
    hH.continuous.comp_continuousOn (hX₁.continuousOn.prodMk continuousOn_id)
  have Hc₂ : ContinuousOn (fun s => H (X₂ s,s)) I :=
    hH.continuous.comp_continuousOn (hX₂.continuousOn.prodMk continuousOn_id)
  have Zc₁ : ContinuousOn Z₁ I := Hc₁.mul hU₁.continuousOn
  have Zc₂ : ContinuousOn Z₂ I := Hc₂.mul hU₂.continuousOn
  have Sc₁ : ContinuousOn S₁ I := hX₁.continuousOn.prodMk (Zc₁.prodMk continuousOn_id)
  have Sc₂ : ContinuousOn S₂ I := hX₂.continuousOn.prodMk (Zc₂.prodMk continuousOn_id)
  obtain ⟨K,N,hN,hLip⟩ := (polarNormalizedRHS_smooth hH hp).exists_lipschitzOnWith
  have e₁ : ∀ᶠ s in 𝓝 (0:ℝ), S₁ s ∈ N := by
    have t := (Sc₁ 0 hi).continuousAt (isOpen_Ioo.mem_nhds hi)
    exact t.tendsto.eventually (show N∈𝓝 (S₁ 0) by rw [S₁0]; exact hN)
  have e₂ : ∀ᶠ s in 𝓝 (0:ℝ), S₂ s ∈ N := by
    have t := (Sc₂ 0 hi).continuousAt (isOpen_Ioo.mem_nhds hi)
    exact t.tendsto.eventually (show N∈𝓝 (S₂ 0) by rw [S₂0]; exact hN)
  have e₃ : ∀ᶠ s in 𝓝 (0:ℝ), 0 < H (X₁ s,s) := by
    have t := (Hc₁ 0 hi).continuousAt (isOpen_Ioo.mem_nhds hi)
    exact t.tendsto.eventually (eventually_gt_nhds (by simpa [hx₁] using hp))
  have e₄ : ∀ᶠ s in 𝓝 (0:ℝ), 0 < H (X₂ s,s) := by
    have t := (Hc₂ 0 hi).continuousAt (isOpen_Ioo.mem_nhds hi)
    exact t.tendsto.eventually (eventually_gt_nhds (by simpa [hx₂] using hp))
  obtain ⟨q,hq,hnear⟩ := Metric.mem_nhds_iff.mp (e₁.and (e₂.and (e₃.and e₄)))
  let ε := min r (min q (1/((K:ℝ)+1)))/2
  have k0 : (0:ℝ)≤K := K.coe_nonneg
  have d0 : 0 < (K:ℝ)+1 := by positivity
  have u0 : 0 < min r (min q (1/((K:ℝ)+1))) := lt_min hr (lt_min hq (one_div_pos.mpr d0))
  have hε : 0 < ε := half_pos u0
  have hεr : ε < r := (half_lt_self u0).trans_le (min_le_left _ _)
  have hεq : ε < q := (half_lt_self u0).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hεk : ε < 1/((K:ℝ)+1) := (half_lt_self u0).trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  have hsmall : (K:ℝ)*ε < 1 := by
    have hf := (lt_div_iff₀ d0).mp hεk
    linarith
  let J := Icc (0:ℝ) ε
  have sub : J ⊆ I := fun s hs=>⟨(neg_lt_zero.mpr hr).trans_le hs.1,hs.2.trans_lt hεr⟩
  have near (s : ℝ)(hs : s ∈ J) : S₁ s∈N ∧ S₂ s∈N ∧
      0<H (X₁ s,s) ∧ 0<H (X₂ s,s) := by
    apply hnear
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
    exact hs.2.trans_lt hεq
  have nstate₁ (s : ℝ)(hs : s∈J) :
      polarNormalizedState H (S₁ s) = axisGraphJet X₁ U₁ s := by
    have H0 := (near s hs).2.2.1.ne'
    simp [polarNormalizedState,S₁,Z₁,axisGraphJet,H0]
  have nstate₂ (s : ℝ)(hs : s∈J) :
      polarNormalizedState H (S₂ s) = axisGraphJet X₂ U₂ s := by
    have H0 := (near s hs).2.2.2.ne'
    simp [polarNormalizedState,S₂,Z₂,axisGraphJet,H0]
  let Df := fun s => dist (S₁ s) (S₂ s)
  have Dc : ContinuousOn Df J :=
    continuous_dist.comp_continuousOn ((Sc₁.mono sub).prodMk (Sc₂.mono sub))
  have Jn : J.Nonempty := ⟨0,⟨le_rfl,hε.le⟩⟩
  obtain ⟨s₀,hs₀,hmax⟩ := isCompact_Icc.exists_isMaxOn Jn Dc
  let D := Df s₀
  have D0 : 0 ≤ D := dist_nonneg
  have hD (s : ℝ)(hs : s∈J) : Df s ≤ D := hmax hs
  have rate (s : ℝ)(hs : s∈J) :
      |(F (S₁ s)).1-(F (S₂ s)).1| ≤ (K:ℝ)*D ∧
      |(F (S₁ s)).2-(F (S₂ s)).2| ≤ (K:ℝ)*D := by
    have L := hLip.dist_le_mul (S₁ s) (near s hs).1 (S₂ s) (near s hs).2.1
    have L' := L.trans (mul_le_mul_of_nonneg_left (hD s hs) k0)
    rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq] at L'
    exact L'
  have Xdiff (t : ℝ)(ht : t∈J) :
      |X₁ t-X₂ t| ≤ (K:ℝ)*D*t := by
    rcases eq_or_lt_of_le ht.1 with hz|hz
    · rw [←hz,hx₁,hx₂,sub_self,abs_zero,mul_zero]
    have sub' : Icc 0 t ⊆ J := fun s hs=>⟨hs.1,hs.2.trans ht.2⟩
    have Ddiff (s : ℝ)(hs : s∈Ioo 0 t) :
        HasDerivAt (fun z=>X₁ z-X₂ z) ((F (S₁ s)).1-(F (S₂ s)).1) s := by
      have sj := sub' (Ioo_subset_Icc_self hs)
      have si : s∈Ioo 0 r := ⟨hs.1,sj.2.trans_lt hεr⟩
      simp only [F,polarNormalizedRHS,nstate₁ s sj,nstate₂ s sj]
      exact (dx₁ s si).sub (dx₂ s si)
    exact polar_mvt_abs hz (by simp [hx₁,hx₂])
      ((hX₁.continuousOn.sub hX₂.continuousOn).mono (sub'.trans sub)) Ddiff
      (fun s hs=>(rate s (sub' (Ioo_subset_Icc_self hs))).1)
  have Zdiff (t : ℝ)(ht : t∈J) :
      |Z₁ t-Z₂ t| ≤ (K:ℝ)*D*t := by
    rcases eq_or_lt_of_le ht.1 with hz|hz
    · rw [←hz,Z₁0,Z₂0,sub_self,abs_zero,mul_zero]
    have sub' : Icc 0 t ⊆ J := fun s hs=>⟨hs.1,hs.2.trans ht.2⟩
    let P := fun s => s*Z₁ s-s*Z₂ s
    have Hdiff (s : ℝ)(hs : s∈Ioo 0 t) :
        HasDerivAt P (s*((F (S₁ s)).2-(F (S₂ s)).2)) s := by
      have sj := sub' (Ioo_subset_Icc_self hs)
      have si : s∈Ioo 0 r := ⟨hs.1,sj.2.trans_lt hεr⟩
      have DD := (pm₁ s si).sub (pm₂ s si)
      change HasDerivAt (fun z=>graphMomentum H X₁ U₁ z-graphMomentum H X₂ U₂ z) _ s at DD
      have eq : (fun z=>graphMomentum H X₁ U₁ z-graphMomentum H X₂ U₂ z) = P := by
        funext z; simp [graphMomentum,P,Z₁,Z₂,mul_assoc]
      rw [eq] at DD
      simp only [F,polarNormalizedRHS,nstate₁ s sj,nstate₂ s sj,mul_sub]
      exact DD
    have Pbound : |P t| ≤ (t*((K:ℝ)*D))*t :=
      polar_mvt_abs hz (by simp [P])
        (((continuousOn_id.mul Zc₁).sub (continuousOn_id.mul Zc₂)).mono (sub'.trans sub))
        Hdiff (fun s hs => by
          rw [abs_mul,abs_of_pos hs.1]
          exact (mul_le_mul_of_nonneg_left (rate s (sub' (Ioo_subset_Icc_self hs))).2 hs.1.le).trans
            (mul_le_mul_of_nonneg_right hs.2.le (mul_nonneg k0 D0)))
    change |t*Z₁ t-t*Z₂ t| ≤ _ at Pbound
    rw [←mul_sub,abs_mul,abs_of_pos hz] at Pbound
    apply (le_of_mul_le_mul_left ?_ hz)
    nlinarith only [Pbound]
  have distBound (t : ℝ)(ht : t∈J) : Df t ≤ (K:ℝ)*D*t := by
    simp only [Df,S₁,S₂,Prod.dist_eq,dist_self,max_le_iff,Real.dist_eq]
    exact ⟨Xdiff t ht,Zdiff t ht,mul_nonneg (mul_nonneg k0 D0) ht.1⟩
  have Dle := (distBound s₀ hs₀).trans
    (mul_le_mul_of_nonneg_left hs₀.2 (mul_nonneg k0 D0))
  have Dz : D = 0 := by
    by_contra hn
    have dp := lt_of_le_of_ne D0 (Ne.symm hn)
    have ht := mul_lt_mul_of_pos_right hsmall dp
    nlinarith only [Dle,ht]
  refine ⟨ε,hε,hεr,?_,?_⟩
  · intro s hs
    have hs' : |X₁ s-X₂ s| ≤ 0 := by simpa [Dz] using Xdiff s hs
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hs' (abs_nonneg _)))
  · intro s hs
    have Hx : X₁ s = X₂ s := by
      have hs' : |X₁ s-X₂ s| ≤ 0 := by simpa [Dz] using Xdiff s hs
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hs' (abs_nonneg _)))
    have Hz : Z₁ s = Z₂ s := by
      have hs' : |Z₁ s-Z₂ s| ≤ 0 := by simpa [Dz] using Zdiff s hs
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hs' (abs_nonneg _)))
    change H (X₁ s,s)*U₁ s = H (X₂ s,s)*U₂ s at Hz
    rw [Hx] at Hz
    exact mul_left_cancel₀ (near s hs).2.2.2.ne' Hz

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
