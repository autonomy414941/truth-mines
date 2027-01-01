/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveWindowC1Limit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0EdgeHolder
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonHolder
import Mathlib.Tactic

/-! # Uniform signed edge derivative modulus of a positive-window limit

The actual first-density normalization at the shifted time differs
from the central normalization by a positive density ratio. On
positive windows this ratio is bounded independently of the time
centre. Thus the original normalized signed edge derivative
modulus passes to the very same limit on fixed-radius disks at
both edges. No improved regularity is asserted.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem d0density_shift_scale (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 t s:ℝ)
    (hD:0<nativeCornerDensityMoment S T left north r0 t)
    (hDs:0<nativeCornerDensityMoment S T left north r0 (t+s)):
    nativeCornerD0NormalizedDensity S T left north r0 t=
      fun z=>nativeCornerDensityMoment S T left north r0 (t+s)/
        nativeCornerDensityMoment S T left north r0 t*
        nativeCornerD0NormalizedDensity S T left north r0 (t+s) (z-microscopicEuclidean (s,0)):=by
  funext z
  let a:=microscopicEuclidean (s,0)
  have E:cornerShiftEquiv t z=cornerShiftEquiv (t+s) (z-a):=by
    rw [cornerShiftEquiv_apply,cornerShiftEquiv_apply]
    apply Prod.ext
    · change t+z 0=(t+s)+(z 0-s)
      ring
    · change z 1=z 1-0
      ring
  unfold nativeCornerD0NormalizedDensity cornerNormalizedPull
  rw [E]
  field_simp [hD.ne',hDs.ne'];rfl

private theorem positive_limit_one_edge_holder
    {Λ r0 δ B d Mmax dstar:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hdstar:0<dstar)(left north upper:Bool)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hwin:∀R:ℝ,0≤R→∀ᶠ n in atTop,∀s∈Icc (-R) R,
      dstar≤nativeCornerDensityMoment (S n) (T n) left north r0 (t n+s))
    (v:E₂→ℝ)
    (hlim:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip (-(Real.pi/2)) Real.pi→
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)))
        (fderiv ℝ v) atTop K):
    ∃r>0,r≤Real.pi/8∧∃H:ℝ≥0,∀s:ℝ,
      let c:=microscopicEuclidean (s,cornerNormalOffset upper)
      closedBall c r⊆nativeCornerStrip (-(Real.pi/2)) Real.pi∧
        HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ v) (closedBall c r):=by
  obtain ⟨t₀,_,r₀,hr₀,_,_,H,HH⟩:=nativeCornerD0Normalized_edge_C1_Holder_uniform
    hΛ hr hry hrδ hδ hδπ hB hd hMmax (L:=0) le_rfl left north upper
  obtain ⟨t₁,_,_,_,_,_,M,hM,HM⟩:=nativeCornerDensityMoment_uniform_compare
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  let r:=min r₀ (Real.pi/8)
  have hr':0<r:=lt_min hr₀ (by positivity)
  have hrπ:r≤Real.pi/8:=min_le_right _ _
  let K:=M/dstar
  have hK:0≤K:=div_nonneg hM hdstar.le
  let H':ℝ≥0:=⟨K*(H:ℝ),mul_nonneg hK H.coe_nonneg⟩
  refine ⟨r,hr',hrπ,H',?_⟩
  intro s
  let c:=microscopicEuclidean (s,cornerNormalOffset upper)
  let c₀:=microscopicEuclidean (0,cornerNormalOffset upper)
  let a:=microscopicEuclidean (s,0)
  let D:=fun n u=>nativeCornerDensityMoment (S n) (T n) left north r0 u
  let q:=fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)
  have hsub:closedBall c r⊆nativeCornerStrip (-(Real.pi/2)) Real.pi:=by
    intro z hz
    have Hc:|(z-c) 1|≤‖z-c‖:=microscopic_coordinate_abs_le (z-c) 1
    have Hn:‖z-c‖≤r:=by rw [←dist_eq_norm];exact mem_closedBall.mp hz
    have J:|z 1-cornerNormalOffset upper|≤r:=Hc.trans Hn
    change -(Real.pi/2)<z 1∧z 1<Real.pi
    have hJ:=abs_le.mp J
    cases upper <;> dsimp [cornerNormalOffset] at hJ <;>
      constructor <;> linarith [hJ.1,hJ.2,hrπ,Real.pi_pos]
  refine ⟨hsub,?_⟩
  have hc₀:c-a=c₀:=by
    ext i
    fin_cases i <;> simp [c,c₀,a,microscopicEuclidean]
  have hdist(z w:E₂):dist (z-a) (w-a)=dist z w:=by
    rw [dist_eq_norm,dist_eq_norm]
    congr 1
    abel
  have hball(z:E₂)(hz:z∈closedBall c r):z-a∈closedBall c₀ r₀:=by
    rw [mem_closedBall,←hc₀,hdist]
    exact (mem_closedBall.mp hz).trans (min_le_left _ _)
  have hH:∀ᶠ n in atTop,HolderOnWith H' (1/3:ℝ≥0) (fun z=>fderiv ℝ (q n) z) (closedBall c r):=by
    filter_upwards [hclass,hwin |s| (abs_nonneg s),ht.eventually_ge_atTop (max t₀ t₁-s)] with n hn hw htn
    let u:=t n+s
    have hu₀:t₀≤u:=by dsimp [u];linarith [le_max_left t₀ t₁]
    have hu₁:t₁≤u:=by dsimp [u];linarith [le_max_right t₀ t₁]
    have hDlo:dstar≤D n (t n):=by simpa [D] using hw 0 ⟨by linarith [abs_nonneg s],abs_nonneg s⟩
    have hDulo:dstar≤D n u:=hw s ⟨neg_abs_le s,le_abs_self s⟩
    have hD:0<D n (t n):=hdstar.trans_le hDlo
    have hDu:0<D n u:=hdstar.trans_le hDulo
    have hDhi:D n u≤M:=(HM (S n) (T n) u hu₁ hn.1 hn.2.1 hn.2.2.1 hn.2.2.2).2.2
    let β:=D n u/D n (t n)
    have hβ:0<β:=div_pos hDu hD
    have hβK:β≤K:=by
      exact (div_le_div_of_nonneg_right hDhi hD.le).trans (div_le_div_of_nonneg_left hM hdstar hDlo)
    let qu:=nativeCornerD0NormalizedDensity (S n) (T n) left north r0 u
    have eq:q n=fun z=>β*qu (z-a):=d0density_shift_scale (S n) (T n) left north r0 (t n) s hD hDu
    have hd(z:E₂):fderiv ℝ (q n) z=β•fderiv ℝ qu (z-a):=by
      rw [eq]
      have J:HasFDerivAt (fun x=>qu (x-a)) (fderiv ℝ qu (z-a)) z:=
        (hasFDerivAt_comp_sub a).2
          (((nativeCornerD0NormalizedDensity_smooth (S n) (T n) left north r0 u).differentiable (by simp) (z-a)).hasFDerivAt)
      exact (J.const_mul β).fderiv
    have hhold:= (HH (S n) (T n) u hu₀ hn.1 hn.2.1 hn.2.2.1 hn.2.2.2 0 (by simp)).2
    apply holderOnWith_of_real_bound
    intro x hx y hy
    have J:=hhold.dist_le (hball x hx) (hball y hy)
    change dist (fderiv ℝ qu (x-a)) (fderiv ℝ qu (y-a))≤(H:ℝ)*(dist (x-a) (y-a))^(1/3:ℝ) at J
    rw [hdist,dist_eq_norm] at J
    change dist (fderiv ℝ (q n) x) (fderiv ℝ (q n) y)≤(K*(H:ℝ))*(dist x y)^(1/3:ℝ)
    rw [dist_eq_norm,hd,hd,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hβ]
    exact (mul_le_mul hβK J (norm_nonneg _) hK).trans_eq (by ring)
  exact cornerHolderOnWith_of_eventually_uniform_limit hH (hlim _ (isCompact_closedBall _ _) hsub)

/-- A fixed radius and one derivative Hölder constant work at every
time on both true signed edges of the positive-window limit. -/
theorem nativeCornerD0Normalized_positive_limit_uniform_edge_holder
    {Λ r0 δ B d Mmax dstar:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hdstar:0<dstar)(left north:Bool)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hwin:∀R:ℝ,0≤R→∀ᶠ n in atTop,∀s∈Icc (-R) R,
      dstar≤nativeCornerDensityMoment (S n) (T n) left north r0 (t n+s))
    (v:E₂→ℝ)
    (hlim:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip (-(Real.pi/2)) Real.pi→
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)))
        (fderiv ℝ v) atTop K):
    ∃r>0,r≤Real.pi/8∧∃H:ℝ≥0,∀s:ℝ,∀upper:Bool,
      let c:=microscopicEuclidean (s,cornerNormalOffset upper)
      closedBall c r⊆nativeCornerStrip (-(Real.pi/2)) Real.pi∧
        HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ v) (closedBall c r):=by
  obtain ⟨r₀,hr₀,hr₀π,H₀,G₀⟩:=positive_limit_one_edge_holder hΛ hr hry hrδ hδ hδπ hB hd hMmax
    hdstar left north false S T t ht hclass hwin v hlim
  obtain ⟨r₁,hr₁,_,H₁,G₁⟩:=positive_limit_one_edge_holder hΛ hr hry hrδ hδ hδπ hB hd hMmax
    hdstar left north true S T t ht hclass hwin v hlim
  let r:=min r₀ r₁
  refine ⟨r,lt_min hr₀ hr₁,(min_le_left _ _).trans hr₀π,H₀+H₁,?_⟩
  intro s upper
  cases upper
  · have hs:closedBall (microscopicEuclidean (s,cornerNormalOffset false)) r⊆
        closedBall (microscopicEuclidean (s,cornerNormalOffset false)) r₀:=
      closedBall_subset_closedBall (min_le_left r₀ r₁)
    refine ⟨hs.trans (G₀ s).1,?_⟩
    apply holderOnWith_of_real_bound
    intro x hx y hy
    exact ((G₀ s).2.dist_le (hs hx) (hs hy)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (le_add_of_nonneg_right (show 0≤H₁ from zero_le _))) (Real.rpow_nonneg (dist_nonneg) _))
  · have hs:closedBall (microscopicEuclidean (s,cornerNormalOffset true)) r⊆
        closedBall (microscopicEuclidean (s,cornerNormalOffset true)) r₁:=
      closedBall_subset_closedBall (min_le_right r₀ r₁)
    refine ⟨hs.trans (G₁ s).1,?_⟩
    apply holderOnWith_of_real_bound
    intro x hx y hy
    exact ((G₁ s).2.dist_le (hs hx) (hs hy)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (le_add_of_nonneg_left (show 0≤H₀ from zero_le _))) (Real.rpow_nonneg (dist_nonneg) _))

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
