module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.HilbertTaylor
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.ActualCenter
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Real-centred physical charts and exact reflected angular packet domain. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Filter Set MeasureTheory Complex
open scoped Topology BigOperators InnerProductSpace Interval NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.PhysicalCharts
open Filter Set Complex
open scoped Topology
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

def realCenteredDisc {d : ℕ} (c r : Fin d → ℝ) : Set (Fin d → ℂ) :=
  {z | ∀ i, ‖z i-(c i:ℂ)‖ < r i}

theorem realCenteredDisc_open {d : ℕ} (c r : Fin d → ℝ) : IsOpen (realCenteredDisc c r) := by
  change IsOpen {z : Fin d → ℂ | ∀ i, ‖z i-(c i:ℂ)‖ < r i}
  rw [show {z : Fin d → ℂ | ∀ i, ‖z i-(c i:ℂ)‖ < r i} =
      ⋂ i, {z : Fin d → ℂ | ‖z i-(c i:ℂ)‖ < r i} from by ext z; simp]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt ((continuous_apply i).sub continuous_const).norm continuous_const

private theorem vertical_dist_real {d : ℕ} (z : Fin d → ℂ) (i : Fin d) (c : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖physicalVertical z ((t:ℂ)*I) i-(c:ℂ)‖ ≤ ‖z i-(c:ℂ)‖ := by
  have hRe : (physicalVertical z ((t:ℂ)*I) i).re = (z i).re := by
    simp [physicalVertical,rayCutoff,realVectorCutoff,Complex.mul_re,Complex.mul_im]
  have hIm : (physicalVertical z ((t:ℂ)*I) i).im = t*(z i).im := by
    simp [physicalVertical,rayCutoff,realVectorCutoff,Complex.mul_re,Complex.mul_im]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_re,Complex.sub_im,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,hRe,hIm]
  have ht2 : t^2 ≤ 1 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  nlinarith [mul_le_mul_of_nonneg_right ht2 (sq_nonneg (z i).im)]

theorem realCenteredDisc_vertical {d : ℕ} {c r : Fin d → ℝ} {z : Fin d → ℂ}
    (hz : z ∈ realCenteredDisc c r) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    physicalVertical z ((t:ℂ)*I) ∈ realCenteredDisc c r :=
  fun i => (vertical_dist_real z i (c i) ht).trans_lt (hz i)

/-- Two independently sized rescalings of genuine doubled Gram charts
glue on their full intersection by agreement with the original state,
even if neither centre belongs to the other chart. -/
theorem realCenteredDisc_unique {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] {c r e s : Fin d → ℝ}
    {F G : (Fin d → ℂ) → H}
    (hF : DifferentiableOn ℂ F (realCenteredDisc c r))
    (hG : DifferentiableOn ℂ G (realCenteredDisc e s))
    (hEq : ∀ x : Fin d → ℝ, realVectorCutoff x ∈ realCenteredDisc c r ∩ realCenteredDisc e s →
      F (realVectorCutoff x) = G (realVectorCutoff x)) :
    EqOn F G (realCenteredDisc c r ∩ realCenteredDisc e s) := by
  intro z hz
  exact eq_of_real_along_physical_vertical ((realCenteredDisc_open _ _).inter (realCenteredDisc_open _ _))
    (hF.mono inter_subset_left) (hG.mono inter_subset_right) hEq
    (fun t ht => ⟨realCenteredDisc_vertical hz.1 ht,realCenteredDisc_vertical hz.2 ht⟩)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.PhysicalCharts
noncomputable section
open Set
open scoped Topology BigOperators InnerProductSpace
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets

private def coordinateScale {d : ℕ} (r : Fin d → ℝ) :
    (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun i => (r i : ℂ) • ContinuousLinearMap.proj i

private theorem coordinateScale_apply {d : ℕ} (r : Fin d → ℝ) (z : Fin d → ℂ) (i : Fin d) :
    coordinateScale r z i = (r i:ℂ)*z i := rfl

private def physicalScale {d : ℕ} (c r : Fin d → ℝ) (z : Fin d → ℂ) : Fin d → ℂ :=
  realVectorCutoff c + coordinateScale r z

private def physicalUnscale {d : ℕ} (c r : Fin d → ℝ) (z : Fin d → ℂ) : Fin d → ℂ :=
  coordinateScale (fun i => (r i)⁻¹) (z-realVectorCutoff c)

@[simp] private theorem physicalScale_apply {d : ℕ} (c r : Fin d → ℝ) (z : Fin d → ℂ) (i : Fin d) :
    physicalScale c r z i = (c i:ℂ)+(r i:ℂ)*z i := rfl

@[simp] private theorem physicalUnscale_apply {d : ℕ} (c r : Fin d → ℝ) (z : Fin d → ℂ) (i : Fin d) :
    physicalUnscale c r z i = (z i-(c i:ℂ))/(r i:ℂ) := by
  change (((r i)⁻¹:ℝ):ℂ)*(z i-(c i:ℂ)) = _
  rw [Complex.ofReal_inv,div_eq_mul_inv,mul_comm]

private theorem scale_analytic {d : ℕ} (c r : Fin d → ℝ) (z : Fin d → ℂ) :
    AnalyticAt ℂ (physicalScale c r) z :=
  analyticAt_const.add ((coordinateScale r).analyticAt z)

private theorem unscale_analytic {d : ℕ} (c r : Fin d → ℝ) (z : Fin d → ℂ) :
    AnalyticAt ℂ (physicalUnscale c r) z :=
  ((coordinateScale (fun i => (r i)⁻¹)).analyticAt _).comp
    ((ContinuousLinearMap.id ℂ (Fin d → ℂ)).analyticAt z |>.sub analyticAt_const)

private theorem scale_append {m n : ℕ} (c r : Fin m → ℝ) (e s : Fin n → ℝ)
    (z : Fin m → ℂ) (w : Fin n → ℂ) :
    physicalScale (Fin.append c e) (Fin.append r s) (Fin.append z w) =
      Fin.append (physicalScale c r z) (physicalScale e s w) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
    simp only [physicalScale_apply,Fin.append_left,Fin.append_right]

private theorem scale_real {d : ℕ} (c r x : Fin d → ℝ) :
    physicalScale c r (realVectorCutoff x) = realVectorCutoff (fun i => c i+r i*x i) := by
  funext i
  simp only [physicalScale_apply,realVectorCutoff,Complex.ofReal_add,Complex.ofReal_mul]

private theorem unscale_real {d : ℕ} (c r x : Fin d → ℝ) :
    physicalUnscale c r (realVectorCutoff x) =
      realVectorCutoff (fun i => (x i-c i)/r i) := by
  funext i
  simp only [physicalUnscale_apply,realVectorCutoff,Complex.ofReal_sub,Complex.ofReal_div]

private theorem unscale_norm_iff {d : ℕ} (c r : Fin d → ℝ) (hr : ∀ i, 0 < r i) (z : Fin d → ℂ) :
    ‖physicalUnscale c r z‖ < 1 ↔ z ∈ TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.PhysicalCharts.realCenteredDisc c r := by
  rw [pi_norm_lt_iff (by norm_num : (0:ℝ)<1)]
  change (∀ i, ‖physicalUnscale c r z i‖ < 1) ↔ (∀ i, ‖z i-(c i:ℂ)‖ < r i)
  apply forall_congr'
  intro i
  rw [physicalUnscale_apply,norm_div,Complex.norm_real,Real.norm_of_nonneg (hr i).le,
    div_lt_iff₀ (hr i),one_mul]

private theorem scale_disk {d : ℕ} (c r : Fin d → ℝ) (hr : ∀ i, 0 < r i)
    {z : Fin d → ℂ} (hz : ‖z‖ < 1) :
    physicalScale c r z ∈ TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.PhysicalCharts.realCenteredDisc c r := by
  intro i
  rw [physicalScale_apply,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hr i).le]
  exact mul_lt_of_lt_one_right (hr i) ((norm_le_pi_norm z i).trans_lt hz)

private theorem scale_closed_disk {d : ℕ} (c r : Fin d → ℝ) (hr : ∀ i, 0 < r i)
    {z : Fin d → ℂ} (hz : z ∈ polyBox 0 (fun _ => 1)) :
    physicalScale c r z ∈ polyBox (realVectorCutoff c) r := by
  intro i
  rw [physicalScale_apply,realVectorCutoff,add_sub_cancel_left,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (hr i).le]
  exact mul_le_of_le_one_right (hr i).le (by simpa only [Pi.zero_apply,sub_zero] using hz i)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The same actual real OS state extends holomorphically to a physical
product of real-centred discs with independent positive coordinate radii. -/
theorem same_OS_state_on_physical_polydisc {d : ℕ} (v : (Fin d → ℝ) → H)
    {U : Set (Fin (d+d) → ℂ)} (hU : IsOpen U)
    {K : (Fin (d+d) → ℂ) → ℂ} (hA : AnalyticOnNhd ℂ K U)
    (c r : Fin d → ℝ) (hr : ∀ i, 0 < r i)
    (hBox : polyBox (realVectorCutoff (Fin.append c c)) (Fin.append r r) ⊆ U)
    {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ q ∈ polyBox (realVectorCutoff (Fin.append c c)) (Fin.append r r), ‖K q‖ ≤ M)
    (hGram : ∀ x y : Fin d → ℝ,
      realVectorCutoff x ∈ TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.PhysicalCharts.realCenteredDisc c r →
      realVectorCutoff y ∈ TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.PhysicalCharts.realCenteredDisc c r →
      K (realPair d (x,y)) = inner ℂ (v x) (v y)) :
    ∃ W : (Fin d → ℂ) → H, DifferentiableOn ℂ W (TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.PhysicalCharts.realCenteredDisc c r) ∧
      ∀ x : Fin d → ℝ, realVectorCutoff x ∈ TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.PhysicalCharts.realCenteredDisc c r →
        W (realVectorCutoff x) = v x := by
  let S := physicalScale (Fin.append c c) (Fin.append r r)
  let T := S ⁻¹' U
  let V (x : Fin d → ℝ) := v (fun i => c i+r i*x i)
  have hT : IsOpen T :=
    hU.preimage (continuous_iff_continuousAt.mpr fun z => (scale_analytic _ _ z).continuousAt)
  have hA' : AnalyticOnNhd ℂ (K ∘ S) T := fun z hz => (hA (S z) hz).comp (scale_analytic _ _ z)
  have hR : ∀ i : Fin (d+d), 0 < Fin.append r r i := fun i =>
    Fin.addCases (fun j => by simpa only [Fin.append_left] using hr j)
      (fun j => by simpa only [Fin.append_right] using hr j) i
  have hScale q (hq : q ∈ polyBox 0 (fun _ => 1)) :
      S q ∈ polyBox (realVectorCutoff (Fin.append c c)) (Fin.append r r) :=
    scale_closed_disk _ _ hR hq
  have hB : polyBox 0 (fun _ => 1) ⊆ T := fun q hq => hBox (hScale q hq)
  have hBound' : ∀ q ∈ polyBox 0 (fun _ => 1), ‖(K ∘ S) q‖ ≤ M := fun q hq => hBound _ (hScale q hq)
  have hG' (x y : Fin d → ℝ) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
      (K ∘ S) (realPair d (x,y)) = inner ℂ (V x) (V y) := by
    have hX := scale_disk c r hr (realCoord_norm_lt hx)
    have hY := scale_disk c r hr (realCoord_norm_lt hy)
    rw [scale_real] at hX hY
    simp only [Function.comp_apply,S,realPair_append,scale_append,scale_real]
    simpa only [realPair_append,V] using hGram _ _ hX hY
  obtain ⟨W,hW,hReal⟩ :=
    actual_real_state_polydisc_continuation V hT hA' hB hM hBound' hG'
  let L := physicalUnscale c r
  refine ⟨W ∘ L,?_,?_⟩
  · intro z hz
    have hz' := (unscale_norm_iff c r hr z).2 hz
    exact ((hW _ hz').differentiableAt ((isOpen_lt continuous_norm continuous_const).mem_nhds hz')).comp z
      (unscale_analytic c r z).differentiableAt |>.differentiableWithinAt
  · intro x hx
    have hx' := (unscale_norm_iff c r hr (realVectorCutoff x)).2 hx
    change ‖physicalUnscale c r (realVectorCutoff x)‖ < 1 at hx'
    rw [unscale_real] at hx'
    have hxn (y : Fin d → ℝ) (hy : ‖realVectorCutoff y‖ < 1) : ‖y‖ < 1 := by
      apply (pi_norm_lt_iff (by norm_num : (0:ℝ)<1)).2
      intro i
      simpa only [realVectorCutoff,Complex.norm_real] using
        (norm_le_pi_norm (realVectorCutoff y) i).trans_lt hy
    simp only [Function.comp_apply,L,unscale_real,hReal _ (hxn _ hx'),V]
    congr 1
    funext i
    field_simp [(hr i).ne'] <;> ring

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets


noncomputable section
open Complex
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.Sector

private theorem squared_distance_real (w : ℂ) (c : ℝ) :
    ‖w-(c:ℂ)‖^2 = (w.re-c)^2+w.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,sub_zero]
  ring

/-- A point strictly in a right-half-plane sector has a genuine closed
disc, centered at a positive real point, containing it in its interior
and staying in the same sector. This is the doubled Gram chart choice
for the OS strong Hilbert Taylor construction. -/
theorem real_centered_closed_disk_in_sector {z : ℂ} {T : ℝ}
    (hT : 0 < T) (ha : 0 < z.re) (hθ : |z.im| < T*z.re) :
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ r < c ∧ ‖z-(c:ℂ)‖ < r ∧
      ∀ w : ℂ, ‖w-(c:ℂ)‖ ≤ r → 0 < w.re ∧ |w.im| < T*w.re := by
  let a := z.re
  let b := z.im
  let c := (a^2+b^2)/a
  let s := Real.sqrt (1+T^2)
  let cap := c*T/s
  have hc : 0<c := div_pos (by dsimp [a,b]; positivity) ha
  have hs : 0<s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s^2=1+T^2 := Real.sq_sqrt (by positivity)
  have hcA : c*a=a^2+b^2 := div_mul_cancel₀ _ ha.ne'
  have hb2 : b^2 < (T*a)^2 := by
    simpa only [b,a,sq_abs] using pow_lt_pow_left₀ hθ (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
  have hca : c-a<T^2*a := by
    have hh : (c-a)*a < (T^2*a)*a := by nlinarith only [hcA,hb2]
    exact lt_of_mul_lt_mul_right hh ha.le
  have hd : ‖z-(c:ℂ)‖^2=(c-a)*c := by
    rw [squared_distance_real]
    change (a-c)^2+b^2=_
    nlinarith only [hcA]
  have hB : (‖z-(c:ℂ)‖*s)^2 < (c*T)^2 := by
    rw [mul_pow,hd,hs2]
    have ht := mul_lt_mul_of_pos_left hca hc
    nlinarith only [ht]
  have hpos : 0≤‖z-(c:ℂ)‖*s := mul_nonneg (norm_nonneg _) hs.le
  have hB' : ‖z-(c:ℂ)‖*s < c*T := by
    by_contra! hy
    exact (not_le_of_gt hB) (pow_le_pow_left₀ (mul_nonneg hc.le hT.le) hy _)
  have hU : ‖z-(c:ℂ)‖ < cap := (lt_div_iff₀ hs).2 hB'
  have hsT : T<s := by
    by_contra! h
    have ht := pow_le_pow_left₀ hs.le h 2
    linarith only [hs2,ht]
  have hcap : cap<c := (div_lt_iff₀ hs).2 (mul_lt_mul_of_pos_left hsT hc)
  obtain ⟨r,hr1,hr2⟩ := exists_between hU
  have hr : 0<r := (norm_nonneg _).trans_lt hr1
  refine ⟨c,r,hc,hr,hr2.trans hcap,hr1,?_⟩
  intro w hw
  let X := w.re-c
  let Y := |w.im|
  have hW : X^2+Y^2 = ‖w-(c:ℂ)‖^2 := by
    rw [squared_distance_real]
    exact congrArg ((X^2)+·) (sq_abs w.im)
  have hG : (Y-T*X)^2 ≤ (1+T^2)*(X^2+Y^2) := by
    nlinarith only [sq_nonneg (X+T*Y)]
  have hRs : r*s<c*T := (lt_div_iff₀ hs).1 hr2
  have hrs : (1+T^2)*r^2 < (c*T)^2 := by
    have h := pow_lt_pow_left₀ hRs (mul_nonneg hr.le hs.le) (by decide : (2:ℕ) ≠ 0)
    rwa [mul_pow,hs2,mul_comm (r^2)] at h
  have hW2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
  have hJ : (Y-T*X)^2 < (c*T)^2 := hG.trans_lt <|
    (mul_le_mul_of_nonneg_left (hW.trans_le hW2) (by positivity)).trans_lt hrs
  have hY : Y-T*X < c*T := by
    by_contra! hj
    exact (not_le_of_gt hJ) (pow_le_pow_left₀ (mul_nonneg hc.le hT.le) hj _)
  have hE : |w.im| < T*w.re := by dsimp [Y,X] at hY; linarith only [hY]
  exact ⟨pos_of_mul_pos_right ((abs_nonneg _).trans_lt hE) hT.le,hE⟩

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.Sector


noncomputable section
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.PhysicalCharts
open Set Filter
open scoped Topology

def physicalSlope {d : ℕ} (z : Fin d → ℂ) : Fin d → ℝ :=
  fun i => (z i).im/(z i).re

abbrev closedRealCenteredDisc {d : ℕ} (c r : Fin d → ℝ) : Set (Fin d → ℂ) :=
  TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets.polyBox (realVectorCutoff c) r

/-- At every genuine diagonal point of a coordinate-solid open
physical cut, one can use the same positive real centres and radii on
both packets while retaining all independent doubled directions. -/
theorem solid_double_chart_real_discs {d : ℕ} {B : Set (Fin (d+d) → ℝ)} (hB : IsOpen B)
    (hsolid : ∀ b ∈ B, ∀ a : Fin (d+d) → ℝ, (∀ i, |a i| ≤ |b i|) → a ∈ B)
    {z : Fin d → ℂ} (hz : ∀ i, 0 < (z i).re)
    (hZZ : Fin.append (physicalSlope z) (physicalSlope z) ∈ B) :
    ∃ c r : Fin d → ℝ, (∀ i, 0 < r i) ∧ z ∈ realCenteredDisc c r ∧
      ∀ q ∈ closedRealCenteredDisc c r, ∀ w ∈ closedRealCenteredDisc c r,
        (∀ i, 0 < (q i).re) ∧ (∀ i, 0 < (w i).re) ∧
          Fin.append (physicalSlope q) (physicalSlope w) ∈ B := by
  let u (i : Fin d) := |physicalSlope z i|
  have hAbs : Fin.append u u ∈ B := by
    apply hsolid _ hZZ
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp only [Fin.append_left,Fin.append_right,u,abs_abs,le_rfl]
  obtain ⟨ε,hε,hεB⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds hAbs)
  let R (i : Fin d) := u i + ε/2
  have hR (i : Fin d) : 0 < R i := by dsimp [R,u]; linarith [abs_nonneg (physicalSlope z i)]
  have hRB : Fin.append R R ∈ B := by
    apply hεB
    rw [Metric.mem_ball,dist_eq_norm]
    have hNorm : ‖Fin.append R R - Fin.append u u‖ ≤ ε/2 := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
        simp only [Pi.sub_apply,Fin.append_left,Fin.append_right,R,add_sub_cancel_left,
          Real.norm_of_nonneg (by positivity : 0 ≤ ε/2),le_rfl]
    exact hNorm.trans_lt (by linarith)
  have hSlope (i : Fin d) : |(z i).im| < R i*(z i).re := by
    apply (div_lt_iff₀ (hz i)).1
    have h := show u i < R i from by dsimp [R]; linarith
    simpa only [u,physicalSlope,abs_div,abs_of_pos (hz i)] using h
  choose c r hc hr hRC hIn hDisk using (fun i =>
    TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.Sector.real_centered_closed_disk_in_sector (hR i) (hz i) (hSlope i))
  refine ⟨c,r,hr,hIn,fun q hq w hw => ?_⟩
  have hq' i := hDisk i (q i) (hq i)
  have hw' i := hDisk i (w i) (hw i)
  refine ⟨fun i => (hq' i).1,fun i => (hw' i).1,?_⟩
  apply hsolid _ hRB
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.append_left,physicalSlope,abs_div,abs_of_pos (hq' i).1,abs_of_pos (hR i)]
    exact ((div_lt_iff₀ (hq' i).1).2 (hq' i).2).le
  · simp only [Fin.append_right,physicalSlope,abs_div,abs_of_pos (hw' i).1,abs_of_pos (hR i)]
    exact ((div_lt_iff₀ (hw' i).1).2 (hw' i).2).le

/-- Gluing the genuine real-centred disks produces one vector-valued
holomorphic function on their union. The pointwise real agreement is
part of the result, not a change of the underlying scalar kernel. -/
theorem glue_actual_real_state_charts {d : ℕ} {I H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] (c r : I → Fin d → ℝ) (v : (Fin d → ℝ) → H)
    (hChart : ∀ i : I, ∃ W : (Fin d → ℂ) → H, DifferentiableOn ℂ W (realCenteredDisc (c i) (r i)) ∧
      ∀ x : Fin d → ℝ, realVectorCutoff x ∈ realCenteredDisc (c i) (r i) → W (realVectorCutoff x) = v x) :
    ∃ F : (Fin d → ℂ) → H,
      DifferentiableOn ℂ F (⋃ i, realCenteredDisc (c i) (r i)) ∧
      ∀ x : Fin d → ℝ, realVectorCutoff x ∈ ⋃ i, realCenteredDisc (c i) (r i) →
        F (realVectorCutoff x) = v x := by
  classical
  let D (i : I) := realCenteredDisc (c i) (r i)
  let W (i : I) := (hChart i).choose
  let F (z : Fin d → ℂ) := if h : ∃ i, z ∈ D i then W h.choose z else 0
  have hWD (i : I) : DifferentiableOn ℂ (W i) (D i) := (hChart i).choose_spec.1
  have hWR (i : I) (x : Fin d → ℝ) (hx : realVectorCutoff x ∈ D i) : W i (realVectorCutoff x) = v x :=
    (hChart i).choose_spec.2 x hx
  have hEq (i : I) : EqOn F (W i) (D i) := by
    intro z hz
    let h : ∃ j, z ∈ D j := ⟨i,hz⟩
    change (if h' : ∃ j, z ∈ D j then W h'.choose z else 0) = W i z
    rw [dif_pos h]
    refine realCenteredDisc_unique (hWD h.choose) (hWD i) (fun x hmem => ?_) ⟨h.choose_spec,hz⟩
    exact (hWR h.choose x hmem.1).trans (hWR i x hmem.2).symm
  refine ⟨F,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    apply DifferentiableAt.differentiableWithinAt
    apply ((hWD i z hi).differentiableAt ((realCenteredDisc_open _ _).mem_nhds hi)).congr_of_eventuallyEq
    filter_upwards [(realCenteredDisc_open _ _).mem_nhds hi] with q hq
    exact hEq i hq
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact (hEq i hi).trans (hWR i x hi)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.PhysicalCharts


noncomputable section
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets
open Set Filter
open scoped Topology InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.PhysicalCharts

def solidDiagonalPhysicalDomain {d : ℕ} (B : Set (Fin (d+d) → ℝ)) : Set (Fin d → ℂ) :=
  {z | z ∈ positiveProductTube d ∧ Fin.append (physicalSlope z) (physicalSlope z) ∈ B}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The actual P_N state, throughout the genuine angular diagonal cut.
No smallness or multiplication assumption is imposed on the radii.
The real state and the same Hilbert space remain fixed. -/
theorem same_OS_state_on_solid_physical_cut {d : ℕ} (v : (Fin d → ℝ) → H)
    {B : Set (Fin (d+d) → ℝ)} (hB : IsOpen B)
    (hSolid : ∀ b ∈ B, ∀ a : Fin (d+d) → ℝ, (∀ i, |a i| ≤ |b i|) → a ∈ B)
    {U : Set (Fin (d+d) → ℂ)} (hU : IsOpen U)
    {K : (Fin (d+d) → ℂ) → ℂ} (hK : AnalyticOnNhd ℂ K U)
    (hIn : ∀ z w : Fin d → ℂ, (∀ i, 0 < (z i).re) → (∀ i, 0 < (w i).re) →
      Fin.append (physicalSlope z) (physicalSlope w) ∈ B → Fin.append z w ∈ U)
    (hGram : ∀ x y : Fin d → ℝ,
      realVectorCutoff x ∈ solidDiagonalPhysicalDomain B →
      realVectorCutoff y ∈ solidDiagonalPhysicalDomain B →
      realPair d (x,y) ∈ U →
      K (realPair d (x,y)) = inner ℂ (v x) (v y)) :
    ∃ W : (Fin d → ℂ) → H, DifferentiableOn ℂ W (solidDiagonalPhysicalDomain B) ∧
      ∀ x : Fin d → ℝ, realVectorCutoff x ∈ solidDiagonalPhysicalDomain B →
        W (realVectorCutoff x) = v x := by
  classical
  let D := solidDiagonalPhysicalDomain B
  let J := {p : (Fin d → ℝ) × (Fin d → ℝ) //
    (∀ i, 0 < p.2 i) ∧ (∀ q ∈ closedRealCenteredDisc p.1 p.2, ∀ w ∈ closedRealCenteredDisc p.1 p.2,
      q ∈ D ∧ w ∈ D ∧ Fin.append q w ∈ U)}
  let c (j : J) := j.val.1
  let r (j : J) := j.val.2
  have hCover : D = ⋃ j : J, realCenteredDisc (c j) (r j) := by
    ext z
    constructor
    · intro hz
      obtain ⟨c₀,r₀,hr₀,hInZ,hClosed⟩ := solid_double_chart_real_discs hB hSolid hz.1 hz.2
      let j : J := ⟨(c₀,r₀),hr₀,fun q hq w hw => by
        obtain ⟨hqRe,hwRe,hqw⟩ := hClosed q hq w hw
        exact ⟨⟨hqRe,(hClosed q hq q hq).2.2⟩,⟨hwRe,(hClosed w hw w hw).2.2⟩,hIn q w hqRe hwRe hqw⟩⟩
      exact mem_iUnion.mpr ⟨j,hInZ⟩
    · intro hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      have hclose : z ∈ closedRealCenteredDisc (c j) (r j) := fun i => (hj i).le
      exact (j.property.2 z hclose z hclose).1
  have hBoxes (j : J) :
      polyBox (realVectorCutoff (Fin.append (c j) (c j))) (Fin.append (r j) (r j)) ⊆ U := by
    intro q hq
    let l (i : Fin d) := q (Fin.castAdd d i)
    let r₀ (i : Fin d) := q (Fin.natAdd d i)
    have hl : l ∈ closedRealCenteredDisc (c j) (r j) := fun i => by
      simpa only [l,realVectorCutoff,Fin.append_left] using hq (Fin.castAdd d i)
    have hr₀ : r₀ ∈ closedRealCenteredDisc (c j) (r j) := fun i => by
      simpa only [r₀,realVectorCutoff,Fin.append_right] using hq (Fin.natAdd d i)
    have he : Fin.append l r₀ = q := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        simp only [l,r₀,Fin.append_left,Fin.append_right]
    exact he ▸ (j.property.2 l hl r₀ hr₀).2.2
  have hLocal (j : J) :
      ∃ W : (Fin d → ℂ) → H, DifferentiableOn ℂ W (realCenteredDisc (c j) (r j)) ∧
        ∀ x : Fin d → ℝ, realVectorCutoff x ∈ realCenteredDisc (c j) (r j) →
          W (realVectorCutoff x) = v x := by
    obtain ⟨M,hM⟩ := (polyBox_compact _ _).exists_bound_of_continuousOn (hK.continuousOn.mono (hBoxes j))
    obtain ⟨W,hW,hWreal⟩ :=
      same_OS_state_on_physical_polydisc v hU hK (c j) (r j) j.property.1 (hBoxes j)
        (le_max_left 0 M) (fun y hy => (hM y hy).trans (le_max_right 0 M))
        (fun x y hx hy => by
          have hxc : realVectorCutoff x ∈ closedRealCenteredDisc (c j) (r j) := fun i => (hx i).le
          have hyc : realVectorCutoff y ∈ closedRealCenteredDisc (c j) (r j) := fun i => (hy i).le
          obtain ⟨hxD,hyD,hxy⟩ := j.property.2 _ hxc _ hyc
          exact hGram x y hxD hyD (by rw [realPair_append]; exact hxy))
    exact ⟨W,hW,hWreal⟩
  obtain ⟨W,hW,hWR⟩ := glue_actual_real_state_charts c r v hLocal
  rw [← hCover] at hW hWR
  exact ⟨W,hW,hWR⟩

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets


noncomputable section
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets
open Set Filter
open Complex TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.PhysicalCharts
open scoped Topology InnerProductSpace

/-- Absolute order in the reflected packet: the left internal gaps
are reversed, the genuine central gap is inserted, and the right
internal order is retained. Conjugation is on the analytic left state,
not on this complex-affine coordinate map. -/
def insertPhysicalPacketCut {𝕜 : Type*} {m n : ℕ} (center : 𝕜) (q : Fin (m+n) → 𝕜) :
    Fin (m+(n+1)) → 𝕜 :=
  Fin.append (fun i : Fin m => q (Fin.castAdd n i.rev))
    (Fin.cons center (fun i : Fin n => q (Fin.natAdd m i)))

private theorem packetCut_map {α β : Type*} {m n : ℕ} (f : α → β) (center : α) (q : Fin (m+n) → α) :
    (fun i => f (insertPhysicalPacketCut (m := m) (n := n) center q i)) =
      insertPhysicalPacketCut (m := m) (n := n) (f center) (fun i => f (q i)) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [insertPhysicalPacketCut,Fin.append_left]
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp only [insertPhysicalPacketCut,Fin.append_right,Fin.cons_zero]
    · simp only [insertPhysicalPacketCut,Fin.append_right,Fin.cons_succ]

private theorem packetCut_prop {α : Type*} {m n : ℕ} (P : α → Prop)
    (center : α) (q : Fin (m+n) → α) (hcenter : P center) (hq : ∀ i, P (q i)) :
    ∀ i, P (insertPhysicalPacketCut (m := m) (n := n) center q i) := by
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [insertPhysicalPacketCut,Fin.append_left] using hq (Fin.castAdd n i.rev)
  · refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [insertPhysicalPacketCut,Fin.append_right,Fin.cons_zero] using hcenter
    · simpa only [insertPhysicalPacketCut,Fin.append_right,Fin.cons_succ] using hq (Fin.natAdd m i)

private def physicalCutLinear (m n : ℕ) : (Fin (m+n) → ℂ) →L[ℂ] (Fin (m+(n+1)) → ℂ) :=
  ContinuousLinearMap.pi fun i => Fin.addCases
    (fun j : Fin m => ContinuousLinearMap.proj (Fin.castAdd n j.rev))
    (Fin.cases 0 (fun j : Fin n => ContinuousLinearMap.proj (Fin.natAdd m j))) i

private theorem physicalPacket_affine {m n : ℕ} (a : ℂ) (q : Fin (m+n) → ℂ) :
    insertPhysicalPacketCut (m := m) (n := n) a q = physicalCutLinear m n q + insertPhysicalPacketCut (m := m) (n := n) a 0 := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [insertPhysicalPacketCut,physicalCutLinear,ContinuousLinearMap.pi_apply,Fin.addCases_left,
      ContinuousLinearMap.proj_apply,Pi.add_apply,Fin.append_left,Pi.zero_apply,add_zero]
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp only [insertPhysicalPacketCut,physicalCutLinear,ContinuousLinearMap.pi_apply,Fin.addCases_right,
        Fin.cases_zero,ContinuousLinearMap.zero_apply,Pi.add_apply,Fin.append_right,Fin.cons_zero,zero_add]
    · simp only [insertPhysicalPacketCut,physicalCutLinear,ContinuousLinearMap.pi_apply,Fin.addCases_right,
        Fin.cases_succ,ContinuousLinearMap.proj_apply,Pi.add_apply,Fin.append_right,Fin.cons_succ,Pi.zero_apply,add_zero]

theorem physicalPacket_analytic {m n : ℕ} (a : ℂ) (q : Fin (m+n) → ℂ) :
    AnalyticAt ℂ (insertPhysicalPacketCut (m := m) (n := n) a) q := by
  have he : (insertPhysicalPacketCut (m := m) (n := n) a) =
      fun z => physicalCutLinear m n z + insertPhysicalPacketCut (m := m) (n := n) a 0 := funext (physicalPacket_affine a)
  rw [he]
  exact ((physicalCutLinear m n).analyticAt q).add analyticAt_const

theorem insertPhysicalPacketCut_append {𝕜 : Type*} {m n : ℕ} (c : 𝕜)
    (z : Fin m → 𝕜) (w : Fin n → 𝕜) :
    insertPhysicalPacketCut (m:=m) (n:=n) c (Fin.append z w) =
      Fin.append (fun i : Fin m => z i.rev) (Fin.cons c w) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [insertPhysicalPacketCut,Fin.append_left]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp only [insertPhysicalPacketCut,Fin.append_right,Fin.cons_zero]
    · simp only [insertPhysicalPacketCut,Fin.append_right,Fin.cons_succ]

theorem insertPhysicalPacketCut_reflected {m n : ℕ} (c : ℂ)
    (z : Fin m → ℂ) (w : Fin n → ℂ) :
    insertPhysicalPacketCut (m:=m) (n:=n) c (Fin.append (fun i => star (z i)) w) =
      independentCutTime z c w := by
  rw [insertPhysicalPacketCut_append]
  rfl

def physicalSlopeCutBase {d : ℕ} (A : Set (Fin (d+(d+1)) → ℝ)) : Set (Fin (d+d) → ℝ) :=
  {q | insertPhysicalPacketCut (m:=d) (n:=d) 0 (fun i => Real.arctan (q i)) ∈ A}

private theorem physicalSlopeCutBase_open {d : ℕ} {A : Set (Fin (d+(d+1)) → ℝ)} (hA : IsOpen A) :
    IsOpen (physicalSlopeCutBase A) :=
  hA.preimage <| continuous_pi fun j => Fin.addCases
    (fun i : Fin d => (by simpa only [insertPhysicalPacketCut,Fin.append_left,Function.comp_def] using
      (Real.continuous_arctan.comp (continuous_apply (Fin.castAdd d i.rev))) :
        Continuous fun q : Fin (d+d) → ℝ => insertPhysicalPacketCut (m:=d) (n:=d) 0 (fun k => Real.arctan (q k)) (Fin.castAdd (d+1) i)))
    (fun i : Fin (d+1) => Fin.cases
      (by simpa only [insertPhysicalPacketCut,Fin.append_right,Fin.cons_zero] using
        (continuous_const : Continuous fun _ : Fin (d+d) → ℝ => (0:ℝ)))
      (fun j : Fin d => by simpa only [insertPhysicalPacketCut,Fin.append_right,Fin.cons_succ,Function.comp_def] using
        (Real.continuous_arctan.comp (continuous_apply (Fin.natAdd d j)))) i) j

private theorem slopeCut_solid {d : ℕ} {A : Set (Fin (d+(d+1)) → ℝ)}
    (hA : ∀ b ∈ A, ∀ a : Fin (d+(d+1)) → ℝ, (∀ i, |a i| ≤ |b i|) → a ∈ A) :
    ∀ b ∈ physicalSlopeCutBase A, ∀ a : Fin (d+d) → ℝ,
      (∀ i, |a i| ≤ |b i|) → a ∈ physicalSlopeCutBase A := by
  intro b hb a ha
  apply hA _ hb
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [insertPhysicalPacketCut,Fin.append_left,abs_arctan_eq] using
      Real.arctan_mono (ha (Fin.castAdd d i.rev))
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp only [insertPhysicalPacketCut,Fin.append_right,Fin.cons_zero,le_rfl]
    · simpa only [insertPhysicalPacketCut,Fin.append_right,Fin.cons_succ,abs_arctan_eq] using
        Real.arctan_mono (ha (Fin.natAdd d i))

private theorem packet_domain_iff {d : ℕ} {A : Set (Fin (d+(d+1)) → ℝ)} {a : ℝ} (ha : 0<a)
    {z w : Fin d → ℂ} (hz : ∀ i,0<(z i).re) (hw : ∀ i,0<(w i).re) :
    insertPhysicalPacketCut (m:=d) (n:=d) (a:ℂ) (Fin.append z w) ∈ rightArgumentDomain A ↔
      Fin.append (physicalSlope z) (physicalSlope w) ∈ physicalSlopeCutBase A := by
  have hpos : ∀ i,0<(Fin.append z w i).re := fun j =>
    Fin.addCases (fun i => by simpa only [Fin.append_left] using hz i)
      (fun i => by simpa only [Fin.append_right] using hw i) j
  have hArg : (fun i => (Fin.append z w i).arg) =
      fun i => Real.arctan (Fin.append (physicalSlope z) (physicalSlope w) i) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [Fin.append_left,physicalSlope] using (arctan_slope (hz i)).symm
    · simpa only [Fin.append_right,physicalSlope] using (arctan_slope (hw i)).symm
  change (_ ∧ (fun i => (insertPhysicalPacketCut (m:=d) (n:=d) (a:ℂ) (Fin.append z w) i).arg) ∈ A) ↔ _
  rw [packetCut_map,Complex.arg_ofReal_of_nonneg ha.le,hArg]
  exact and_iff_right (packetCut_prop (m:=d) (n:=d) (fun v : ℂ => 0<v.re) _ _
    (by simpa only [Complex.ofReal_re] using ha) hpos)

private theorem slope_abs_star {d : ℕ} (z : Fin d → ℂ) (i : Fin d) :
    |physicalSlope (fun j => star (z j)) i| = |physicalSlope z i| := by
  change |((starRingEnd ℂ) (z i)).im / ((starRingEnd ℂ) (z i)).re| = |(z i).im / (z i).re|
  simp only [Complex.conj_im,Complex.conj_re,neg_div,abs_neg]

def packetStateAngleDomain {d : ℕ} (A : Set (Fin (d+(d+1)) → ℝ)) (a : ℝ) :
    Set (Fin d → ℂ) :=
  {z | z ∈ positiveProductTube d ∧
    insertPhysicalPacketCut (m:=d) (n:=d) (a:ℂ) (Fin.append (fun i => star (z i)) z) ∈ rightArgumentDomain A}

private theorem packetStateAngleDomain_eq {d : ℕ} {A : Set (Fin (d+(d+1)) → ℝ)}
    (hSolid : ∀ b ∈ A, ∀ a : Fin (d+(d+1)) → ℝ, (∀ i, |a i| ≤ |b i|) → a ∈ A)
    {a : ℝ} (ha : 0<a) :
    packetStateAngleDomain A a = solidDiagonalPhysicalDomain (physicalSlopeCutBase A) := by
  ext z
  constructor
  · intro hz
    have hL (i : Fin d) : 0 < (star (z i)).re := by
      change 0 < ((starRingEnd ℂ) (z i)).re
      have h : 0<(z i).re := hz.1 i
      simpa only [Complex.conj_re] using h
    have hB := (packet_domain_iff ha hL hz.1).1 hz.2
    refine ⟨hz.1,slopeCut_solid hSolid _ hB _ ?_⟩
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left,slope_abs_star,le_rfl]
    · simp only [Fin.append_right,le_rfl]
  · intro hz
    have hL (i : Fin d) : 0 < (star (z i)).re := by
      change 0 < ((starRingEnd ℂ) (z i)).re
      have h : 0<(z i).re := hz.1 i
      simpa only [Complex.conj_re] using h
    refine ⟨hz.1,(packet_domain_iff ha hL hz.1).2 (slopeCut_solid hSolid _ hz.2 _ ?_)⟩
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left,slope_abs_star,le_rfl]
    · simp only [Fin.append_right,le_rfl]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Exact OS II diagonal-state step on the angular domain of the true
reversed reflected physical packet, with the exact middle gap. -/
theorem same_OS_state_on_actual_packet_angle_cut {d : ℕ} (v : (Fin d → ℝ) → H)
    {A : Set (Fin (d+(d+1)) → ℝ)} (hA : IsOpen A)
    (hSolid : ∀ b ∈ A, ∀ a : Fin (d+(d+1)) → ℝ, (∀ i, |a i| ≤ |b i|) → a ∈ A)
    {a : ℝ} (ha : 0<a) {K : (Fin (d+(d+1)) → ℂ) → ℂ}
    (hK : AnalyticOnNhd ℂ K (rightArgumentDomain A))
    (hGram : ∀ x y : Fin d → ℝ,
      realVectorCutoff x ∈ packetStateAngleDomain A a →
      realVectorCutoff y ∈ packetStateAngleDomain A a →
      insertPhysicalPacketCut (m:=d) (n:=d) (a:ℂ) (realPair d (x,y)) ∈ rightArgumentDomain A →
      K (insertPhysicalPacketCut (m:=d) (n:=d) (a:ℂ) (realPair d (x,y))) = inner ℂ (v x) (v y)) :
    ∃ W : (Fin d → ℂ) → H, DifferentiableOn ℂ W (packetStateAngleDomain A a) ∧
      ∀ x : Fin d → ℝ, realVectorCutoff x ∈ packetStateAngleDomain A a →
        W (realVectorCutoff x) = v x := by
  let R := insertPhysicalPacketCut (m:=d) (n:=d) (a:ℂ)
  let U := R ⁻¹' rightArgumentDomain A
  have hU : IsOpen U := (rightArgumentDomain_open hA).preimage
    (continuous_iff_continuousAt.mpr fun q => (physicalPacket_analytic (m:=d) (n:=d) (a:ℂ) q).continuousAt)
  have hKa : AnalyticOnNhd ℂ (K ∘ R) U := fun q hq => (hK (R q) hq).comp (physicalPacket_analytic (m:=d) (n:=d) _ _)
  have hD := packetStateAngleDomain_eq hSolid ha
  have hR (z w : Fin d → ℂ) (hz : ∀ i,0<(z i).re) (hw : ∀ i,0<(w i).re)
      (hb : Fin.append (physicalSlope z) (physicalSlope w) ∈ physicalSlopeCutBase A) :
      Fin.append z w ∈ U := (packet_domain_iff ha hz hw).2 hb
  rw [hD] at hGram ⊢
  exact same_OS_state_on_solid_physical_cut v (physicalSlopeCutBase_open hA) (slopeCut_solid hSolid)
    hU hKa hR hGram

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets
