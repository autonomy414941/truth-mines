/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCompactnessUnitWindowODE
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCompactnessUnitWindowCoercivity
import Mathlib.Tactic

/-! # Fixed-charge energy on every physical radial window

The true normalized moment and its second derivative inherit the
existing even periodic reflections. Rescaling the radial clock
gives the physical scalar coercivity on the whole reflected line.
The energy inequality itself is used only on the original
physical interval. No compactness of polar collars is asserted.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
open Set Filter MeasureTheory Function
open scoped ContDiff Topology Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.SmoothAxisDivision
namespace TruthMines.Results.KerrDeSitterUniqueness

private theorem windowProfile_reflected (S : Space) :
    IsReflectedEven2D (compactnessWindowProfile S) := by
  intro x y
  have v := regularLogV_reflected S x y
  have w := S.a_reflected x y
  exact ⟨by simp [compactnessWindowProfile,v.1,w.1],
    by simp [compactnessWindowProfile,v.2.1,w.2.1],
    by simp [compactnessWindowProfile,v.2.2.1,w.2.2.1],
    by simp [compactnessWindowProfile,v.2.2.2,w.2.2.2]⟩

private theorem weightedSlice_periodic {f : OrbitPlane→ℝ}
    (h : Periodic f (2*Real.pi,0)) : Periodic (compactnessWeightedSlice f) (2*Real.pi) := by
  intro x
  unfold compactnessWeightedSlice
  apply intervalIntegral.integral_congr
  intro y _
  have H := h (x,y)
  change f (x+2*Real.pi,y+0)=f (x,y) at H
  simp only [add_zero] at H
  simp [H]

private theorem weightedSlice_even {f : OrbitPlane→ℝ} (h : ∀ x y,f (-x,y)=f (x,y))
    (x : ℝ) :
    compactnessWeightedSlice f (-x)=compactnessWeightedSlice f x := by
  unfold compactnessWeightedSlice
  simp_rw [h x]

/-- The genuine second normalized moment is even in the radial
coordinate, with the same period as the original native profile. -/
theorem compactnessWindow_second_symmetry (S : Space) :
    let g := compactnessWindowProfile S
    Periodic (compactnessWeightedSlice (orbD 0 (orbD 0 g))) (2*Real.pi) ∧
      ∀ x : ℝ,compactnessWeightedSlice (orbD 0 (orbD 0 g)) (-x)=
        compactnessWeightedSlice (orbD 0 (orbD 0 g)) x := by
  let g := compactnessWindowProfile S
  have gs : ContDiff ℝ ∞ g := compactnessWindowProfile_smooth S
  have gr := windowProfile_reflected S
  have gp : Periodic g (2*Real.pi,0) := reflected_periodicX gr
  have g1s := orbD_smooth gs 0
  have g1p := orbD_periodicX gs gp 0
  have g2p := orbD_periodicX g1s g1p 0
  have g1e (x y : ℝ) : orbD 0 g (-x,y)=(-1:ℝ)*orbD 0 g (x,y) := by
    simpa using orbD_signX gs 1 (fun a b=>by simpa using (gr a b).1) 0 x y
  have g2e (x y : ℝ) : orbD 0 (orbD 0 g) (-x,y)=orbD 0 (orbD 0 g) (x,y) := by
    simpa using orbD_signX g1s (-1) g1e 0 x y
  exact ⟨weightedSlice_periodic g2p,weightedSlice_even g2e⟩

/-- The genuine differential coercivity with the physical conformal
clock, extended using the two even reflections. -/
theorem compactnessWindow_reflected_coercivity (S : Space) (T : GlobalTwist S)
    (hJ : T.J≠0) (x : ℝ) :
    S.μ⁻¹^2*compactnessWeightedSlice (orbD 0 (orbD 0 (compactnessWindowProfile S))) x≤
      compactnessWindowConstant S.Λ T.J-
        (1/32)*|compactnessWeightedSlice (compactnessWindowProfile S) x| := by
  let g := compactnessWindowProfile S
  let W := compactnessWeightedSlice g
  let W2 := compactnessWeightedSlice (orbD 0 (orbD 0 g))
  let F (t : ℝ) := S.μ⁻¹^2*W2 t+(1/32)*|W t|
  have gr := windowProfile_reflected S
  have hW : Periodic W (2*Real.pi) := weightedSlice_periodic (reflected_periodicX gr)
  have hWe (x : ℝ) : W (-x)=W x := weightedSlice_even (fun a b=>(gr a b).1) x
  obtain ⟨hW2,hW2e⟩ := compactnessWindow_second_symmetry S
  have hF : Periodic F (2*Real.pi) := fun t=>by
    change S.μ⁻¹^2*W2 (t+2*Real.pi)+(1/32)*|W (t+2*Real.pi)|=F t
    rw [show W2 (t+2*Real.pi)=W2 t from hW2 t,hW t]
  have hFe (x : ℝ) : F (-x)=F x := by
    change S.μ⁻¹^2*W2 (-x)+(1/32)*|W (-x)|=F x
    rw [show W2 (-x)=W2 x from hW2e x,hWe x]
  have hFr (x : ℝ) : F (2*Real.pi-x)=F x := by
    rw [show 2*Real.pi-x=-x+2*Real.pi by ring,hF (-x),hFe x]
  obtain ⟨z,hz,hzx⟩ := reflected_fold hFe hFr x
  have H := compactnessWindow_slice_coercive S T hJ z hz
  have h : F z≤compactnessWindowConstant S.Λ T.J := by
    change S.μ⁻¹^2*W2 z+(1/32)*|W z|≤_
    linarith only [H.1,H.2]
  rw [hzx] at h
  change S.μ⁻¹^2*W2 x≤_-(1/32)*|W x|
  unfold F at h
  linarith only [h]

private theorem physicalWindow_rectIntegral (S : Space) (T : GlobalTwist S)
    {a b : ℝ} (hab : a≤b) :
    (∫ p in Icc a b ×ˢ Icc (0:ℝ) Real.pi,
      Real.sin p.2*(compactnessEnergy S T p+|S.a p|+|regularLogV S p|))=
      ∫ x in a..b,compactnessWindowEnergy S T x := by
  let f (p : OrbitPlane) := Real.sin p.2*(compactnessEnergy S T p+|S.a p|+|regularLogV S p|)
  have fc : Continuous f := (Real.continuous_sin.comp continuous_snd).mul
    (((compactnessEnergy_smooth S T).continuous.add S.a_smooth.continuous.abs).add
      (regularLogV_smooth S).continuous.abs)
  have I : IntegrableOn f (Icc a b ×ˢ Icc (0:ℝ) Real.pi) volume :=
    fc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  change (∫ p in Icc a b ×ˢ Icc (0:ℝ) Real.pi,f p)=_
  rw [Measure.volume_eq_prod ℝ ℝ] at I ⊢
  rw [setIntegral_prod _ I,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_congr
  intro x _
  rw [compactnessWindowEnergy,compactnessWeightedSlice_set]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y _
  change Real.sin y*(compactnessEnergy S T (x,y)+|S.a (x,y)|+|regularLogV S (x,y)|)=
    Real.sin y*(compactnessEnergy S T (x,y)+(|S.a (x,y)|+|regularLogV S (x,y)|))
  ring

/-- For fixed positive cosmological constant and nonzero signed
Komar charge, the actual energy and both logarithms have uniformly
bounded weighted mass on every physical radial interval. The
constant is independent of the modulus and of the interval's place
in the rectangle. -/
theorem compactness_weighted_unit_window {Λ J : ℝ} (_hΛ : 0<Λ) (hJ : J≠0) :
    ∃ C>0,∀ (S : Space) (T : GlobalTwist S),S.Λ=Λ→T.J=J→
      ∀ a b:ℝ,0≤a→a≤b→b≤Real.pi→
        S.μ*(∫ p in Icc a b ×ˢ Icc (0:ℝ) Real.pi,
          Real.sin p.2*(compactnessEnergy S T p+|S.a p|+|regularLogV S p|))≤
          C*(1+S.μ*(b-a)) := by
  obtain ⟨C,hC,HC⟩ := UnitWindowODE.periodic_coercive_interval_energy
    (compactnessWindowConstant_pos Λ J) (show (1/32:ℝ)>0 by norm_num)
  refine ⟨C,hC,?_⟩
  intro S T hΛ' hJ' a b ha hab hb
  have hj : T.J≠0 := by rwa [hJ']
  let g := compactnessWindowProfile S
  let W := compactnessWeightedSlice g
  let W1 := compactnessWeightedSlice (orbD 0 g)
  let W2 := compactnessWeightedSlice (orbD 0 (orbD 0 g))
  let f (s : ℝ) := W (S.μ⁻¹*s)
  let d (s : ℝ) := S.μ⁻¹*W1 (S.μ⁻¹*s)
  let dd (s : ℝ) := S.μ⁻¹^2*W2 (S.μ⁻¹*s)
  let E (s : ℝ) := compactnessWindowEnergy S T (S.μ⁻¹*s)
  have hμ := S.μ_pos
  have hiμ : 0<S.μ⁻¹ := inv_pos.mpr hμ
  have gs : ContDiff ℝ ∞ g := compactnessWindowProfile_smooth S
  have hW : Periodic W (2*Real.pi) := weightedSlice_periodic (reflected_periodicX (windowProfile_reflected S))
  have hfP : Periodic f (2*Real.pi*S.μ) := by
    intro s
    change W (S.μ⁻¹*(s+2*Real.pi*S.μ))=W (S.μ⁻¹*s)
    rw [show S.μ⁻¹*(s+2*Real.pi*S.μ)=S.μ⁻¹*s+2*Real.pi by field_simp [hμ.ne']; ring]
    exact hW _
  have hf (s : ℝ) : HasDerivAt f (d s) s := by
    have H := (compactnessWeightedSlice_hasDerivAt gs (S.μ⁻¹*s)).comp s
      ((hasDerivAt_id s).const_mul S.μ⁻¹)
    change HasDerivAt f (W1 (S.μ⁻¹*s)*(S.μ⁻¹*1)) s at H
    simpa [d,mul_comm] using H
  have hd (s : ℝ) : HasDerivAt d (dd s) s := by
    have H := ((compactnessWeightedSlice_hasDerivAt (orbD_smooth gs 0) (S.μ⁻¹*s)).comp s
      ((hasDerivAt_id s).const_mul S.μ⁻¹)).const_mul S.μ⁻¹
    change HasDerivAt d (S.μ⁻¹*(W2 (S.μ⁻¹*s)*(S.μ⁻¹*1))) s at H
    convert H using 1
    ring
  have hdd : Continuous dd :=
    continuous_const.mul ((compactnessWeightedSlice_continuous (orbD_smooth (orbD_smooth gs 0) 0).continuous).comp
      (continuous_const.mul continuous_id))
  have hE : Continuous E :=
    (compactnessWindowEnergy_continuous S T).comp (continuous_const.mul continuous_id)
  have hco (s : ℝ) : dd s≤compactnessWindowConstant Λ J-(1/32)*|f s| := by
    have H := compactnessWindow_reflected_coercivity S T hj (S.μ⁻¹*s)
    simpa only [hΛ',hJ'] using H
  have hbound (s : ℝ) (hs : s∈Icc (S.μ*a) (S.μ*b)) :
      dd s≤compactnessWindowConstant Λ J-(1/32)*E s := by
    have hs0 : 0≤S.μ⁻¹*s := mul_nonneg hiμ.le
      ((mul_nonneg hμ.le ha).trans hs.1)
    have hsπ : S.μ⁻¹*s≤Real.pi := by
      have H := mul_le_mul_of_nonneg_left hs.2 hiμ.le
      rw [show S.μ⁻¹*(S.μ*b)=b by field_simp [hμ.ne']] at H
      exact H.trans hb
    have H := (compactnessWindow_slice_coercive S T hj (S.μ⁻¹*s) ⟨hs0,hsπ⟩).1
    simpa only [hΛ',hJ'] using H
  have H := HC f d dd E (by positivity : 0<2*Real.pi*S.μ) hfP hf hd hdd hco hE
    (S.μ*a) (S.μ*b) (mul_le_mul_of_nonneg_left hab hμ.le) hbound
  have eq := intervalIntegral.integral_comp_mul_left (f:=compactnessWindowEnergy S T)
    (a:=S.μ*a) (b:=S.μ*b) (c:=S.μ⁻¹) hiμ.ne'
  rw [inv_inv,show S.μ⁻¹*(S.μ*a)=a by field_simp [hμ.ne'],
    show S.μ⁻¹*(S.μ*b)=b by field_simp [hμ.ne'],smul_eq_mul] at eq
  change (∫ s in S.μ*a..S.μ*b,E s)=_ at eq
  rw [eq,show S.μ*b-S.μ*a=S.μ*(b-a) by ring] at H
  rw [physicalWindow_rectIntegral S T hab]
  exact H

end TruthMines.Results.KerrDeSitterUniqueness
end
