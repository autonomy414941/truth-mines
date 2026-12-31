/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AxisFactorization
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AxisTransverseInverse
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.SignedAxisGraph
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AxisInitialRegularity
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # Euclidean arclength geodesics in the polar collar

For the genuine conformal length weight `w(x,y)=y H(x,y)`, use the
Euclidean unit-speed geodesic equation, not the minimizing-distance hypothesis.
The derivative of `y * y'` gives a uniform bound on all collar excursions.
-/

@[expose] public noncomputable section

open Set Filter
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative

namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

local notation "Plane" => ℝ × ℝ

/-- The actual polar length weight. -/
def polarGeodesicWeight (H : Plane → ℝ) (q : Plane) : ℝ := q.2 * H q

/-- The coordinate gradient of the logarithmic conformal factor on the interior. -/
def polarGeodesicGradient (H : Plane → ℝ) (q : Plane) : Plane :=
  (orbitD 0 H q / H q, 1 / q.2 + orbitD 1 H q / H q)

private theorem polar_hasDerivAt_fst {f : ℝ → Plane} {v : Plane} {t : ℝ}
    (h : HasDerivAt f v t) : HasDerivAt (fun s => (f s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

private theorem polar_hasDerivAt_snd {f : ℝ → Plane} {v : Plane} {t : ℝ}
    (h : HasDerivAt f v t) : HasDerivAt (fun s => (f s).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

private theorem orbitD_directional_pair {f : Plane → ℝ} (q v : Plane) :
    directional v f q = v.1 * orbitD 0 f q + v.2 * orbitD 1 f q := by
  have hv : v = v.1 • planarBasis 0 + v.2 • planarBasis 1 := by
    ext <;> simp [planarBasis]
  change fderiv ℝ f q v = _
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  rfl

/-- The stated gradient agrees with the true derivative of log(w). -/
theorem polarGeodesicGradient_eq_log {H : Plane → ℝ} (q : Plane)
    (hs : DifferentiableAt ℝ H q) (hy : 0 < q.2) (hH : 0 < H q) :
    polarGeodesicGradient H q =
      (orbitD 0 (fun p => Real.log (polarGeodesicWeight H p)) q,
       orbitD 1 (fun p => Real.log (polarGeodesicWeight H p)) q) := by
  have hw : DifferentiableAt ℝ (polarGeodesicWeight H) q :=
    differentiableAt_snd.mul hs
  have hp : 0 < polarGeodesicWeight H q := mul_pos hy hH
  have hk (i : OrbitSlot) : orbitD i (fun p => Real.log (polarGeodesicWeight H p)) q =
      (polarGeodesicWeight H q)⁻¹ * orbitD i (polarGeodesicWeight H) q :=
    dir_chain (v := planarBasis i) hw (Real.hasDerivAt_log hp.ne')
  have hd (i : OrbitSlot) : orbitD i (polarGeodesicWeight H) q =
      (planarBasis i).2 * H q + q.2 * orbitD i H q := by
    change directional (planarBasis i) (fun p => p.2 * H p) q = _
    rw [directional_mul_real _ differentiableAt_snd hs]
    have he : directional (planarBasis i) Prod.snd q = (planarBasis i).2 := by
      change (fderiv ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ) q) (planarBasis i) = _
      rw [ContinuousLinearMap.fderiv]
      rfl
    rw [he]
    rfl
  apply Prod.ext
  · change orbitD 0 H q / H q = orbitD 0 (fun p => Real.log (polarGeodesicWeight H p)) q
    rw [hk 0, hd 0]
    change orbitD 0 H q / H q = (q.2 * H q)⁻¹ * (0 * H q + q.2 * orbitD 0 H q)
    field_simp [hy.ne',hH.ne']
    ring
  · change 1/q.2 + orbitD 1 H q / H q = orbitD 1 (fun p => Real.log (polarGeodesicWeight H p)) q
    rw [hk 1, hd 1]
    change 1/q.2 + orbitD 1 H q / H q =
      (q.2 * H q)⁻¹ * (1 * H q + q.2 * orbitD 1 H q)
    field_simp [hy.ne',hH.ne']

/-- The Euclidean arclength equation of a geodesic for `w²(dx²+dy²)`.
The conformal acceleration is the projection of grad(log w) onto the
orthogonal complement of the unit tangent. This definition does not require
the geodesic to minimize length, even locally. -/
structure PolarUnitGeodesicOn (H : Plane → ℝ) (γ : ℝ → Plane) (J : Set ℝ) : Prop where
  smooth : ∀ t ∈ J, ContDiffAt ℝ ∞ γ t
  unit : ∀ t ∈ J, (deriv γ t).1^2 + (deriv γ t).2^2 = 1
  acceleration : ∀ t ∈ J,
    HasDerivAt (deriv γ) (polarGeodesicGradient H (γ t) -
      ((deriv γ t).1 * (polarGeodesicGradient H (γ t)).1 +
       (deriv γ t).2 * (polarGeodesicGradient H (γ t)).2) • deriv γ t) t

private theorem polar_dx_bound {H : Plane → ℝ} {γ : ℝ → Plane} {J : Set ℝ}
    (geo : PolarUnitGeodesicOn H γ J) {t : ℝ} (ht : t ∈ J) : |(deriv γ t).1| ≤ 1 := by
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs]
  nlinarith [geo.unit t ht, sq_nonneg (deriv γ t).2]

private theorem polar_dy_bound {H : Plane → ℝ} {γ : ℝ → Plane} {J : Set ℝ}
    (geo : PolarUnitGeodesicOn H γ J) {t : ℝ} (ht : t ∈ J) : |(deriv γ t).2| ≤ 1 := by
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs]
  nlinarith [geo.unit t ht, sq_nonneg (deriv γ t).1]

/-- The first identity of (7.6) in actual Euclidean speed. -/
theorem polarGeodesic_yacceleration {H : Plane → ℝ} {γ : ℝ → Plane} {J : Set ℝ}
    (geo : PolarUnitGeodesicOn H γ J) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun t => (deriv γ t).2)
      ((1-(deriv γ t).2^2)*(polarGeodesicGradient H (γ t)).2 -
        (deriv γ t).1*(deriv γ t).2*(polarGeodesicGradient H (γ t)).1) t := by
  have D := polar_hasDerivAt_snd (geo.acceleration t ht)
  convert D using 1
  simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
  ring

/-- The actual tangential weighted momentum identity (7.6). -/
theorem polarGeodesic_momentum {H : Plane → ℝ} {γ : ℝ → Plane} {J : Set ℝ}
    (hH : ContDiff ℝ ∞ H) (geo : PolarUnitGeodesicOn H γ J) {t : ℝ} (ht : t ∈ J)
    (hy : 0 < (γ t).2) (hp : 0 < H (γ t)) :
    HasDerivAt (fun t => polarGeodesicWeight H (γ t) * (deriv γ t).1)
      ((γ t).2 * orbitD 0 H (γ t)) t := by
  have dg := ((geo.smooth t ht).differentiableAt (by simp)).hasDerivAt
  have dh : HasDerivAt (fun t => H (γ t))
      ((deriv γ t).1 * orbitD 0 H (γ t) + (deriv γ t).2 * orbitD 1 H (γ t)) t := by
    have T := (hH.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t dg
    change HasDerivAt _ (directional (deriv γ t) H (γ t)) t at T
    rw [orbitD_directional_pair] at T
    exact T
  have T := ((polar_hasDerivAt_snd dg).mul dh).mul (polar_hasDerivAt_fst (geo.acceleration t ht))
  unfold polarGeodesicWeight
  convert T using 1
  simp only [polarGeodesicGradient, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, Pi.mul_apply]
  field_simp [hy.ne', hp.ne']
  ring

/-- Uniform collar constants for the smooth positive factor, including
the evenness estimate `|H_y/H| ≤ B y`. The rectangle can be any fixed
compact horizontal substrip. -/
structure PolarCollarBounds (H : Plane → ℝ) (a b η c C B : ℝ) : Prop where
  eta_pos : 0 < η
  eta_small : η ≤ 1
  small : η * B ≤ 1/4
  c_pos : 0 < c
  B_nonneg : 0 ≤ B
  lower : ∀ p ∈ Icc a b ×ˢ Icc 0 η, c ≤ H p
  upper : ∀ p ∈ Icc a b ×ˢ Icc 0 η, H p ≤ C
  dx : ∀ p ∈ Icc a b ×ˢ Icc 0 η, |orbitD 0 H p / H p| ≤ B
  dy : ∀ p ∈ Icc a b ×ˢ Icc 0 η, |orbitD 1 H p / H p| ≤ B * p.2
  source : ∀ p ∈ Icc a b ×ˢ Icc 0 η, |orbitD 0 H p| ≤ B

private theorem polar_even_axis_derivative {H : Plane → ℝ} (hH : ContDiff ℝ ∞ H)
    (hev : ∀ x y : ℝ, H (x,-y) = H (x,y)) (x : ℝ) :
    orbitD 1 H (x,0) = 0 := by
  have h (y : ℝ) : HasDerivAt (fun z : ℝ => H (x,z)) (orbitD 1 H (x,y)) y := by
    have dp : HasDerivAt (fun z : ℝ => (x,z)) (planarBasis 1) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    exact (hH.differentiable (by simp) (x,y)).hasFDerivAt.comp_hasDerivAt y dp
  have E : HasDerivAt (fun z : ℝ => H (x,-z)) (-orbitD 1 H (x,0)) 0 := by
    have hn : HasDerivAt (fun z : ℝ => -z) (-1) 0 := (hasDerivAt_id (0:ℝ)).neg
    have T : HasDerivAt (fun z : ℝ => H (x,-z)) (orbitD 1 H (x,0)*(-1)) 0 :=
      (h 0).comp_of_eq 0 hn (by simp)
    convert T using 1
    ring
  have eq : (fun z : ℝ => H (x,-z)) = fun z => H (x,z) := funext (hev x)
  rw [eq] at E
  linarith [E.unique (h 0)]

/-- Positive smooth even collar factors have uniform constants, obtained
by actual extrema on the compact rectangle and smooth transverse division. -/
theorem exists_polarCollarBounds {H : Plane → ℝ} (hH : ContDiff ℝ ∞ H)
    (hev : ∀ x y : ℝ, H (x,-y) = H (x,y)) {a b R : ℝ} (hab : a ≤ b) (hR : 0 < R)
    (hp : ∀ p ∈ Icc a b ×ˢ Icc 0 R, 0 < H p) :
    ∃ η c C B, η ≤ R ∧ PolarCollarBounds H a b η c C B := by
  let K := Icc a b ×ˢ Icc 0 R
  have hc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hn : K.Nonempty := ⟨(a,0),⟨⟨le_rfl,hab⟩,⟨le_rfl,hR.le⟩⟩⟩
  have hder (i : OrbitSlot) : ContDiff ℝ ∞ (orbitD i H) :=
    (hH.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  obtain ⟨G,hGs,hG,_⟩ := smooth_transverse_division (hder 1)
    (polar_even_axis_derivative hH hev)
  let Bf := fun p : Plane =>
    |orbitD 0 H p/H p| + |G p/H p| + |orbitD 0 H p|
  have hBf : ContinuousOn Bf K :=
    (((hder 0).continuous.continuousOn.div hH.continuous.continuousOn
      (fun p hp' => (hp p hp').ne')).abs.add
      ((hGs.continuous.continuousOn.div hH.continuous.continuousOn
        (fun p hp' => (hp p hp').ne')).abs)).add (hder 0).continuous.continuousOn.abs
  obtain ⟨p,hp',hmin⟩ := hc.exists_isMinOn hn hH.continuous.continuousOn
  obtain ⟨q,hq,hmax⟩ := hc.exists_isMaxOn hn hH.continuous.continuousOn
  obtain ⟨r,_,hmaxB⟩ := hc.exists_isMaxOn hn hBf
  let B := Bf r
  have hB : 0 ≤ B := by dsimp [B,Bf]; positivity
  let η := min R (1/(4*(B+1)))
  have hD : 0 < 4*(B+1) := by positivity
  have hη : 0 < η := lt_min hR (one_div_pos.mpr hD)
  have hηR : η ≤ R := min_le_left _ _
  have hη' : η ≤ 1/(4*(B+1)) := min_le_right _ _
  have ht := (le_div_iff₀ hD).mp hη'
  have hηB : η * B ≤ 1/4 := by nlinarith
  have hη1 : η ≤ 1 := by nlinarith
  refine ⟨η,H p,H q,B,hηR,hη,hη1,hηB,hp p hp',hB,?_,?_,?_,?_,?_⟩
  all_goals intro z hz
  all_goals have hzK : z ∈ K := ⟨hz.1,⟨hz.2.1,hz.2.2.trans hηR⟩⟩
  · exact hmin hzK
  · exact hmax hzK
  · have hb := hmaxB hzK
    change Bf z ≤ B at hb
    dsimp [Bf] at hb
    linarith [abs_nonneg (G z/H z),abs_nonneg (orbitD 0 H z)]
  · have hb := hmaxB hzK
    change Bf z ≤ B at hb
    dsimp [Bf] at hb
    have hh : |G z/H z| ≤ B := by
      linarith [abs_nonneg (orbitD 0 H z/H z),abs_nonneg (orbitD 0 H z)]
    rw [hG z,mul_div_assoc,abs_mul,abs_of_nonneg hz.2.1]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hh hz.2.1
  · have hb := hmaxB hzK
    change Bf z ≤ B at hb
    dsimp [Bf] at hb
    linarith [abs_nonneg (orbitD 0 H z/H z),abs_nonneg (G z/H z)]

private theorem polar_collar_error {H : Plane → ℝ} {a b η c C B : ℝ}
    (h : PolarCollarBounds H a b η c C B) {p : Plane}
    (hp : p ∈ Icc a b ×ˢ Ioo 0 η) :
    |p.2*(polarGeodesicGradient H p).1| ≤ 1/4 ∧
    |p.2*(orbitD 1 H p/H p)| ≤ 1/4 := by
  have hp' : p ∈ Icc a b ×ˢ Icc 0 η := ⟨hp.1,Ioo_subset_Icc_self hp.2⟩
  have yy : 0 ≤ p.2 := hp.2.1.le
  have yB : p.2 * B ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right hp.2.2.le h.B_nonneg).trans h.small
  have y1 : p.2 ≤ 1 := hp.2.2.le.trans h.eta_small
  have yB0 : 0 ≤ p.2 * B := mul_nonneg yy h.B_nonneg
  constructor
  · rw [polarGeodesicGradient,abs_mul,abs_of_nonneg yy]
    exact (mul_le_mul_of_nonneg_left (h.dx p hp') yy).trans yB
  · rw [abs_mul,abs_of_nonneg yy]
    refine (mul_le_mul_of_nonneg_left (h.dy p hp') yy).trans ?_
    calc
      p.2 * (B * p.2) = p.2 * (p.2 * B) := by ring
      _ ≤ 1 * (p.2 * B) := mul_le_mul_of_nonneg_right y1 yB0
      _ ≤ 1/4 := by simpa using yB

/-- In the polar collar `(y*y')' ≥ 1/2` for every tangent, not just
at points with small transverse speed. This follows directly from (7.6). -/
theorem polarGeodesic_radial_product_rate {H : Plane → ℝ} {a b η c C B : ℝ}
    (h : PolarCollarBounds H a b η c C B) {γ : ℝ → Plane} {J : Set ℝ}
    (geo : PolarUnitGeodesicOn H γ J) {t : ℝ} (ht : t ∈ J)
    (hp : γ t ∈ Icc a b ×ˢ Ioo 0 η) :
    ∃ d : ℝ, 1/2 ≤ d ∧ HasDerivAt (fun s => (γ s).2*(deriv γ s).2) d t := by
  let y := (γ t).2
  let u := (deriv γ t).1
  let v := (deriv γ t).2
  let qx := (polarGeodesicGradient H (γ t)).1
  let hy := orbitD 1 H (γ t)/H (γ t)
  have y0 : 0 < y := hp.2.1
  have hu : |u| ≤ 1 := polar_dx_bound geo ht
  have hv : |v| ≤ 1 := polar_dy_bound geo ht
  have vv : 0 ≤ 1-v^2 := by
    have hsq := (sq_le_sq₀ (abs_nonneg v) zero_le_one).2 hv
    rw [sq_abs] at hsq
    linarith
  have vv1 : 1-v^2 ≤ 1 := by nlinarith
  have uv : |u*v| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hu (abs_nonneg v)).trans (by simpa using hv)
  have err := polar_collar_error h hp
  change |y*qx| ≤ 1/4 ∧ |y*hy| ≤ 1/4 at err
  have e1 : |(1-v^2)*(y*hy)| ≤ 1/4 := by
    rw [abs_mul,abs_of_nonneg vv]
    exact (mul_le_mul_of_nonneg_left err.2 vv).trans (by linarith)
  have e2 : |(u*v)*(y*qx)| ≤ 1/4 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left err.1 (abs_nonneg _)).trans (by linarith)
  let d := 1+(1-v^2)*(y*hy)-(u*v)*(y*qx)
  have hd : 1/2 ≤ d := by
    dsimp [d]
    linarith [neg_le_of_abs_le e1,le_of_abs_le e2]
  refine ⟨d,hd,?_⟩
  have D := (polar_hasDerivAt_snd ((geo.smooth t ht).differentiableAt (by simp)).hasDerivAt).mul
    (polarGeodesic_yacceleration geo ht)
  convert D using 1
  change d = v*v + y*((1-v^2)*(1/y+hy)-u*v*qx)
  dsimp [d]
  field_simp [y0.ne']
  ring

/-- The paper's small-transverse-speed acceleration estimate, with
an explicit uniform constant. -/
theorem polarGeodesic_yacceleration_lower {H : Plane → ℝ} {a b η c C B : ℝ}
    (h : PolarCollarBounds H a b η c C B) {γ : ℝ → Plane} {J : Set ℝ}
    (geo : PolarUnitGeodesicOn H γ J) {t : ℝ} (ht : t ∈ J)
    (hp : γ t ∈ Icc a b ×ˢ Ioo 0 η)
    (hsmall : |(deriv γ t).2| ≤ 1/2) :
    ∃ d : ℝ, 1/(4*(γ t).2) ≤ d ∧ HasDerivAt (fun s => (deriv γ s).2) d t := by
  obtain ⟨rate,hr,hder⟩ := polarGeodesic_radial_product_rate h geo ht hp
  let y := (γ t).2
  let v := (deriv γ t).2
  let d := (1-v^2)*(polarGeodesicGradient H (γ t)).2 -
      (deriv γ t).1*v*(polarGeodesicGradient H (γ t)).1
  have dder : HasDerivAt (fun s => (deriv γ s).2) d t := polarGeodesic_yacceleration geo ht
  have hproduct := (polar_hasDerivAt_snd ((geo.smooth t ht).differentiableAt (by simp)).hasDerivAt).mul dder
  have he := hder.unique hproduct
  change rate = v*v + y*d at he
  have vv : v^2 ≤ (1/2:ℝ)^2 := by
    have e := (sq_le_sq₀ (abs_nonneg v) (by norm_num : 0 ≤ (1/2:ℝ))).2 hsmall
    simpa only [sq_abs] using e
  have yd : 0 < y := hp.2.1
  refine ⟨d,?_,dder⟩
  change 1/(4*y) ≤ d
  apply (div_le_iff₀ (mul_pos (by norm_num : 0 < (4:ℝ)) yd)).2
  nlinarith only [he,hr,vv]

/-- Difference estimate for the genuine radial product on any open
interval contained in the collar. -/
theorem polarGeodesic_radial_product_difference {H : Plane → ℝ} {a b η c C B l r : ℝ}
    (h : PolarCollarBounds H a b η c C B) {γ : ℝ → Plane}
    (geo : PolarUnitGeodesicOn H γ (Ioo l r))
    (hin : ∀ t ∈ Ioo l r, γ t ∈ Icc a b ×ˢ Ioo 0 η)
    {s t : ℝ} (hs : s ∈ Ioo l r) (ht : t ∈ Ioo l r) (hst : s ≤ t) :
    (t-s)/2 ≤ (γ t).2*(deriv γ t).2 - (γ s).2*(deriv γ s).2 := by
  let k := fun t => (γ t).2*(deriv γ t).2 - t/2
  have d(z : ℝ)(hz : z ∈ Ioo l r) : ∃ D ≥ 0, HasDerivAt k D z := by
    obtain ⟨D,Db,Dd⟩ := polarGeodesic_radial_product_rate h geo hz (hin z hz)
    refine ⟨D-1/2,sub_nonneg.mpr Db,?_⟩
    exact Dd.sub ((hasDerivAt_id z).div_const 2)
  have hm : MonotoneOn k (Ioo l r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo l r)
    · intro z hz
      obtain ⟨_,_,hd⟩ := d z hz
      exact hd.continuousAt.continuousWithinAt
    · intro z hz
      obtain ⟨_,_,hd⟩ := d z (interior_subset hz)
      exact hd.differentiableAt.differentiableWithinAt
    · intro z hz
      obtain ⟨D,Db,Dd⟩ := d z (interior_subset hz)
      rw [Dd.deriv]
      exact Db
  have hk := hm hs ht hst
  dsimp [k] at hk
  linarith

/-- The whole connected excursion has Euclidean arclength at most 4η,
and its horizontal displacement is at most that arclength. -/
theorem polarGeodesic_excursion {H : Plane → ℝ} {a b η c C B l r : ℝ}
    (h : PolarCollarBounds H a b η c C B) {γ : ℝ → Plane}
    (geo : PolarUnitGeodesicOn H γ (Ioo l r))
    (hin : ∀ t ∈ Ioo l r, γ t ∈ Icc a b ×ˢ Ioo 0 η)
    {s t : ℝ} (hs : s ∈ Ioo l r) (ht : t ∈ Ioo l r) (hst : s ≤ t) :
    t - s ≤ 4*η ∧ |(γ t).1-(γ s).1| ≤ t-s := by
  have D := polarGeodesic_radial_product_difference h geo hin hs ht hst
  have bound (z : ℝ) (hz : z ∈ Ioo l r) : |(γ z).2*(deriv γ z).2| ≤ η := by
    rw [abs_mul,abs_of_nonneg (hin z hz).2.1.le]
    exact (mul_le_mul_of_nonneg_left (polar_dy_bound geo hz) (hin z hz).2.1.le).trans
      (by simpa using (hin z hz).2.2.le)
  constructor
  · linarith [le_of_abs_le (bound t ht),neg_le_of_abs_le (bound s hs)]
  · have e := Convex.norm_image_sub_le_of_norm_deriv_le (s:=Ioo l r)
      (f:=fun z=>(γ z).1) (C:=1)
      (fun z hz=>((geo.smooth z hz).differentiableAt (by simp)).fst)
      (fun z hz=>by
        rw [(polar_hasDerivAt_fst ((geo.smooth z hz).differentiableAt (by simp)).hasDerivAt).deriv,
          Real.norm_eq_abs]
        exact polar_dx_bound geo hz) (convex_Ioo l r) hs ht
    simpa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst)] using e

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
