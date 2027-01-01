/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBlowupEnergyIntegrable
public import TruthMines.Results.KerrDeSitterUniqueness.NativeBlowupEquations
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicQPeriodizationGeometry
import Mathlib.Tactic

/-! # First physical interior blow-up sequence

The negative uniform upper bound in §5.1 gives actual centers in a
fixed interior band. The normalized physical radius of every fixed
rescaled disk eventually fits in that band. This chapter does not
assume the existence or regularity of any blow-up limit.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- Actual physical Euclidean point associated to a normalized orbit point. -/
def physicalPointOfOrbit (S : Space) (p : OrbitPlane) : E₂ :=
  microscopicEuclidean (S.μ*p.1,p.2)

theorem physicalTargetPoint_ofOrbit (S : Space) (p : OrbitPlane) :
    physicalTargetPoint S (physicalPointOfOrbit S p)=p := by
  rw [physicalPointOfOrbit,physicalTargetPoint,microscopicEuclidean_plane]
  simp [horizonOrbit,mul_div_cancel_left₀ _ S.μ_pos.ne']

/-- The closed normalized interior rectangle has a common physical ball
neighborhood when the conformal width is bounded below. -/
theorem nativeInterior_ball_band (S : Space) {μ₀ δ b : ℝ}
    (hμ₀ : 0<μ₀) (hμ : μ₀≤S.μ) (hδ : 0<δ)
    (hb : 2*b≤μ₀*δ/2) (hb' : 2*b≤δ/2)
    {p : OrbitPlane} (hp : p∈Icc δ (Real.pi-δ) ×ˢ Icc δ (Real.pi-δ)) :
    ball (physicalPointOfOrbit S p) (2*b)⊆interiorDomain2 S ∧
    ball (physicalPointOfOrbit S p) (2*b)⊆
      physicalTargetPoint S ⁻¹' (Icc 0 Real.pi ×ˢ Icc (δ/2) (Real.pi-δ/2)) := by
  have hc : euclideanPlane (physicalPointOfOrbit S p)=(S.μ*p.1,p.2) :=
    microscopicEuclidean_plane _
  have hc0 : physicalPointOfOrbit S p 0=S.μ*p.1 := congrArg Prod.fst hc
  have hc1 : physicalPointOfOrbit S p 1=p.2 := by
    simpa only [euclideanPlane_apply] using congrArg (fun q : OrbitPlane=>q.2) hc
  have hm : μ₀*δ≤S.μ*δ := mul_le_mul_of_nonneg_right hμ hδ.le
  have hz (z : E₂) (hz : z∈ball (physicalPointOfOrbit S p) (2*b)) :
      0<z 0 ∧ z 0<S.μ*Real.pi ∧ δ/2≤z 1 ∧ z 1≤Real.pi-δ/2 := by
    have hr : ‖z-physicalPointOfOrbit S p‖<2*b := mem_ball.mp hz
    have h0 := (microscopic_coordinate_abs_le (z-physicalPointOfOrbit S p) 0).trans_lt hr
    have h1 := (microscopic_coordinate_abs_le (z-physicalPointOfOrbit S p) 1).trans_lt hr
    change |z 0-physicalPointOfOrbit S p 0|<2*b at h0
    change |z 1-physicalPointOfOrbit S p 1|<2*b at h1
    rw [hc0,abs_lt] at h0
    rw [hc1,abs_lt] at h1
    have hl := mul_le_mul_of_nonneg_left hp.1.1 S.μ_pos.le
    have hu := mul_le_mul_of_nonneg_left hp.1.2 S.μ_pos.le
    have hpos : 0<μ₀*δ := mul_pos hμ₀ hδ
    refine ⟨?_,?_,?_,?_⟩
    · linarith
    · nlinarith [h0.2,hu]
    · linarith [hp.2.1,h1.1]
    · linarith [hp.2.2,h1.2]
  refine ⟨?_,?_⟩
  · intro z h
    obtain ⟨hx,hx',hy,hy'⟩ := hz z h
    change euclideanPlane z∈Ioo 0 (S.μ*Real.pi) ×ˢ Ioo 0 Real.pi
    rw [euclideanPlane_apply]
    exact ⟨⟨hx,hx'⟩,⟨by linarith,by linarith⟩⟩
  · intro z h
    obtain ⟨hx,hx',hy,hy'⟩ := hz z h
    change physicalTargetPoint S z∈Icc 0 Real.pi ×ˢ Icc (δ/2) (Real.pi-δ/2)
    change (z 0/S.μ,z 1)∈Icc 0 Real.pi ×ˢ Icc (δ/2) (Real.pi-δ/2)
    refine ⟨⟨(div_pos hx S.μ_pos).le,?_⟩,⟨hy,hy'⟩⟩
    exact (div_le_iff₀ S.μ_pos).2 (by linarith only [hx'])

/-- The literal first rescaling data, with no surrogate fields. -/
structure NativeSigmaBlowup (Λ J L c d : ℝ) where
  space : ℕ→Space
  twist : (n : ℕ)→GlobalTwist (space n)
  center : ℕ→E₂
  scale : ℕ→ℝ
  fixedLambda : ∀n,(space n).Λ=Λ
  fixedSpin : ∀n,(twist n).J=J
  centerInterior : ∀n,center n∈interiorDomain2 (space n)
  scalePos : ∀n,0<scale n
  scaleEq : ∀n,scale n=Real.exp (-physicalTargetScalar (space n) (space n).a (center n))
  windows : ∀R>0,∀ᶠ n in atTop,
    ball (center n) (scale n*R)⊆interiorDomain2 (space n) ∧
    ball (center n) (scale n*R)⊆
      physicalTargetPoint (space n) ⁻¹' (Icc 0 Real.pi ×ˢ Icc c d)
  windowWidth : ∀R>0,∀ᶠ n in atTop,∃ a b:ℝ,
    0≤a ∧ a≤b ∧ b≤Real.pi ∧ (space n).μ*(b-a)≤L ∧
    ball (center n) (scale n*R)⊆physicalTargetPoint (space n) ⁻¹' (Icc a b ×ˢ Icc c d)
  sigmaBound : ∀R>0,∀ᶠ n in atTop,∀z∈ball (0:E₂) R,
    blowupSigma (space n) (twist n) (center n) (scale n) z≤Real.log 2

namespace NativeSigmaBlowup

abbrev ρ {Λ J L c d : ℝ} (B : NativeSigmaBlowup Λ J L c d) (n : ℕ) :=
  blowupRho (B.space n) (B.twist n) (B.center n) (B.scale n)

abbrev p {Λ J L c d : ℝ} (B : NativeSigmaBlowup Λ J L c d) (n : ℕ) :=
  blowupP (B.space n) (B.twist n) (B.center n) (B.scale n)

abbrev q {Λ J L c d : ℝ} (B : NativeSigmaBlowup Λ J L c d) (n : ℕ) :=
  blowupQ (B.space n) (B.twist n) (B.center n) (B.scale n)

abbrev Y {Λ J L c d : ℝ} (B : NativeSigmaBlowup Λ J L c d) (n : ℕ) :=
  blowupY (B.space n) (B.twist n) (B.center n) (B.scale n)

abbrev σ {Λ J L c d : ℝ} (B : NativeSigmaBlowup Λ J L c d) (n : ℕ) :=
  blowupSigma (B.space n) (B.twist n) (B.center n) (B.scale n)

def potential {Λ J L c d : ℝ} (B : NativeSigmaBlowup Λ J L c d) (n : ℕ) (z : E₂) :=
  Λ*Real.exp (2*B.σ n z)

theorem center_values {Λ J L c d : ℝ} (B : NativeSigmaBlowup Λ J L c d) (n : ℕ) :
    B.ρ n 0=1 ∧ B.p n 0=0 ∧ B.Y n 0=0 ∧ B.σ n 0=0 := by
  have H := blowupFields_center (S:=B.space n) (T:=B.twist n)
    (r:=B.scale n) (B.centerInterior n)
  exact ⟨H.1,H.2.1,H.2.2.1,H.2.2.2 (B.scaleEq n)⟩

end NativeSigmaBlowup

/-- Arbitrarily large actual conformal factors in a fixed physical
interior band supply a genuine first rescaling sequence. -/
theorem exists_nativeSigmaBlowup_of_window {Λ J L c d b : ℝ} (hb : 0<b)
    (hbad : ∀C : ℝ,∃ (S : Space) (T : GlobalTwist S) (x : E₂) (a b' : ℝ),
      S.Λ=Λ ∧ T.J=J ∧ 0≤a ∧ a≤b' ∧ b'≤Real.pi ∧ S.μ*(b'-a)≤L ∧
      ball x (2*b)⊆interiorDomain2 S ∧
      ball x (2*b)⊆physicalTargetPoint S ⁻¹' (Icc a b' ×ˢ Icc c d) ∧
      C<physicalTargetScalar S S.a x) :
    Nonempty (NativeSigmaBlowup Λ J L c d) := by
  choose S T x a b' hΛ hJ ha hab hb' hL hInt hBand hx using fun n : ℕ =>
    hbad (Real.log (4*((n:ℝ)+1)/b))
  have hlarge (n : ℕ) : 2*((n:ℝ)+1)<Real.exp (physicalTargetScalar (S n) (S n).a (x n))*b := by
    have ha : 0<4*((n:ℝ)+1)/b := by positivity
    have H := Real.exp_lt_exp.mpr (hx n)
    rw [Real.exp_log ha] at H
    have H' := (div_lt_iff₀ hb).1 H
    linarith
  have hsub (n : ℕ) : ball (x n) b⊆interiorDomain2 (S n) :=
    fun z hz => hInt n (ball_subset_ball (by linarith) hz)
  choose y hy r hr hre hrle hs0 hρ0 hB using fun n =>
    nativeSigma_doubling (S n) (T n) hb (show 0<(n:ℝ)+1 by positivity)
      (hsub n) (hlarge n)
  have hsmall (n : ℕ) : r n*((n:ℝ)+1)<b := by
    have H := hrle n
    rw [Real.exp_neg] at H
    have H' := mul_le_mul_of_nonneg_right H (show 0≤(n:ℝ)+1 by positivity)
    have hE := Real.exp_pos (physicalTargetScalar (S n) (S n).a (x n))
    have hh : (Real.exp (physicalTargetScalar (S n) (S n).a (x n)))⁻¹*((n:ℝ)+1)<b := by
      rw [inv_mul_eq_div]
      exact (div_lt_iff₀ hE).2 (by linarith [hlarge n])
    exact H'.trans_lt hh
  have hgeometry : ∀R>0,∀ᶠ n in atTop,
      ball (y n) (r n*R)⊆interiorDomain2 (S n) ∧
      ball (y n) (r n*R)⊆physicalTargetPoint (S n) ⁻¹' (Icc (a n) (b' n) ×ˢ Icc c d) := by
    intro R hR
    obtain ⟨N,hN⟩ := exists_nat_ge R
    filter_upwards [eventually_ge_atTop N] with n hn
    have hh : R≤(n:ℝ)+1 := by
      have hle : (N:ℝ)≤(n:ℝ) := by exact_mod_cast hn
      linarith
    have hsr : r n*R<b := (mul_le_mul_of_nonneg_left hh (hr n).le).trans_lt (hsmall n)
    have hcontain : ball (y n) (r n*R)⊆ball (x n) (2*b) := by
      intro z hz
      have hzy := mem_ball.mp hz
      have hyx := mem_ball.mp (hy n)
      exact mem_ball.mpr ((dist_triangle z (y n) (x n)).trans_lt (by linarith))
    exact ⟨hcontain.trans (hInt n),hcontain.trans (hBand n)⟩
  refine ⟨{
    space := S, twist := T, center := y, scale := r,
    fixedLambda := hΛ, fixedSpin := hJ,
    centerInterior := fun n => hsub n (hy n), scalePos := hr, scaleEq := hre,
    windows := ?_, windowWidth := ?_, sigmaBound := ?_ }⟩
  · intro R hR
    filter_upwards [hgeometry R hR] with n hn
    refine ⟨hn.1,?_⟩
    intro z hz
    have H:=hn.2 hz
    exact ⟨⟨(ha n).trans H.1.1,H.1.2.trans (hb' n)⟩,H.2⟩
  · intro R hR
    filter_upwards [hgeometry R hR] with n hn
    exact ⟨a n,b' n,ha n,hab n,hb' n,hL n,hn.2⟩
  · intro R hR
    obtain ⟨N,hN⟩ := exists_nat_ge R
    filter_upwards [eventually_ge_atTop N] with n hn
    have hh : R≤(n:ℝ)+1 := by
      have hle : (N:ℝ)≤(n:ℝ) := by exact_mod_cast hn
      linarith
    intro z hz
    exact (hB n z (ball_subset_ball hh hz)).2

theorem exists_nativeSigmaBlowup {Λ J L c d b : ℝ} (hb : 0<b)
    (hbad : ∀C : ℝ,∃ (S : Space) (T : GlobalTwist S) (x : E₂),
      S.Λ=Λ ∧ T.J=J ∧ S.μ*Real.pi≤L ∧
      ball x (2*b)⊆interiorDomain2 S ∧
      ball x (2*b)⊆physicalTargetPoint S ⁻¹' (Icc 0 Real.pi ×ˢ Icc c d) ∧
      C<physicalTargetScalar S S.a x) :
    Nonempty (NativeSigmaBlowup Λ J L c d) := by
  apply exists_nativeSigmaBlowup_of_window hb
  intro C
  obtain ⟨S,T,x,hΛ,hJ,hL,hInt,hBand,hC⟩:=hbad C
  exact ⟨S,T,x,0,Real.pi,hΛ,hJ,le_rfl,Real.pi_pos.le,le_rfl,
    by simpa only [sub_zero] using hL,hInt,hBand,hC⟩

/-- The actual closed normalized interior strip has the same consequence. -/
theorem exists_nativeSigmaBlowup_of_normalized {Λ J μ₀ L δ : ℝ}
    (hμ₀ : 0<μ₀) (hδ : 0<δ)
    (hbad : ∀C : ℝ,∃ (S : Space) (T : GlobalTwist S) (p : OrbitPlane),
      S.Λ=Λ ∧ T.J=J ∧ μ₀≤S.μ ∧ S.μ*Real.pi≤L ∧
      p∈Icc δ (Real.pi-δ) ×ˢ Icc δ (Real.pi-δ) ∧ C<S.a p) :
    Nonempty (NativeSigmaBlowup Λ J L (δ/2) (Real.pi-δ/2)) := by
  let b := min (μ₀*δ/4) (δ/4)
  have hb : 0<b := lt_min (by positivity) (by positivity)
  apply exists_nativeSigmaBlowup hb
  intro C
  obtain ⟨S,T,p,hΛ,hJ,hμ,hL,hp,hC⟩ := hbad C
  have h := nativeInterior_ball_band S hμ₀ hμ hδ
    (b:=b) (by have H := min_le_left (μ₀*δ/4) (δ/4); dsimp [b]; linarith)
    (by have H := min_le_right (μ₀*δ/4) (δ/4); dsimp [b]; linarith) hp
  refine ⟨S,T,physicalPointOfOrbit S p,hΛ,hJ,hL,h.1,h.2,?_⟩
  unfold physicalTargetScalar
  rwa [physicalTargetPoint_ofOrbit]

/-- A fixed physical disk away from the horizon and axis sides lies
in a genuine normalized interval of physical length exactly four
times its half-radius, independently of the total modulus. -/
theorem nativeInterior_physical_window (S : Space) {δ b : ℝ}
    (hδ : 0<δ) (hb : 0<b) (hsmall : 2*b≤δ/2) {x:E₂}
    (hx:x 0∈Icc δ (S.μ*Real.pi-δ)) (hy:x 1∈Icc δ (Real.pi-δ)) :
    ∃ a u:ℝ,0≤a ∧ a≤u ∧ u≤Real.pi ∧ S.μ*(u-a)≤4*b ∧
      ball x (2*b)⊆interiorDomain2 S ∧
      ball x (2*b)⊆physicalTargetPoint S ⁻¹' (Icc a u ×ˢ Icc (δ/2) (Real.pi-δ/2)) := by
  let a:ℝ:=(x 0-2*b)/S.μ
  let u:ℝ:=(x 0+2*b)/S.μ
  have ha:0≤a:=div_nonneg (by linarith [hx.1]) S.μ_pos.le
  have hau:a≤u:=(div_le_div_iff_of_pos_right S.μ_pos).2 (by linarith)
  have hu:u≤Real.pi:=(div_le_iff₀ S.μ_pos).2 (by linarith [hx.2])
  have hw:S.μ*(u-a)=4*b:=by
    dsimp [u,a]
    field_simp [S.μ_pos.ne']
    <;> ring
  have coord(z:E₂)(hz:z∈ball x (2*b)):
      |z 0-x 0|<2*b ∧ |z 1-x 1|<2*b := by
    have hn:‖z-x‖<2*b:=mem_ball.mp hz
    exact ⟨(microscopic_coordinate_abs_le (z-x) 0).trans_lt hn,
      (microscopic_coordinate_abs_le (z-x) 1).trans_lt hn⟩
  refine ⟨a,u,ha,hau,hu,hw.le,?_,?_⟩
  · intro z hz
    obtain ⟨h0,h1⟩:=coord z hz
    rw [abs_lt] at h0 h1
    change euclideanPlane z∈Ioo 0 (S.μ*Real.pi) ×ˢ Ioo 0 Real.pi
    rw [euclideanPlane_apply]
    exact ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,
      ⟨by linarith [hy.1],by linarith [hy.2]⟩⟩
  · intro z hz
    obtain ⟨h0,h1⟩:=coord z hz
    rw [abs_lt] at h0 h1
    change (z 0/S.μ,z 1)∈Icc a u ×ˢ Icc (δ/2) (Real.pi-δ/2)
    exact ⟨⟨(div_le_div_iff_of_pos_right S.μ_pos).2 (by linarith),
      (div_le_div_iff_of_pos_right S.μ_pos).2 (by linarith)⟩,
      ⟨by linarith [hy.1],by linarith [hy.2]⟩⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
