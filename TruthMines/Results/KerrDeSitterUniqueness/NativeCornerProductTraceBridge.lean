/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerScalarLimit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeStripCommonTrace
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerScalarLimit

/-! # Actual chart transport for the product trace identification

Strong scalar and common-gradient limits on a physical packed rectangle,
and the vanishing squared defect of a second smooth representative,
give the corresponding actual product-rectangle hypotheses. The
boundary convergence in measure is supplied separately.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Function
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem cornerProduct_trace_constant_of_local_limits
    (u Q : ℕ→E₂→ℝ) (v : E₂→ℝ) (g : E₂→E₂)
    (hu : ∀n,ContDiff ℝ ∞ (u n)) (hQ : ∀n,ContDiff ℝ ∞ (Q n))
    {a b l ell edge : ℝ} (hab : a<b) (hell : 0<ell) (he : edge∈Icc 0 ell)
    (c : ℕ→ℝ)
    (hv : IntegrableOn v (cornerPackedRect a b l (l+ell)))
    (hV : Tendsto (fun n=>∫z in cornerPackedRect a b l (l+ell),|u n z-v z|) atTop (𝓝 0))
    (hGi : ∀ᶠ n in atTop,IntegrableOn (fun z=>‖planarGradient (u n) z-g z‖)
      (cornerPackedRect a b l (l+ell)))
    (hGL : Tendsto (fun n=>∫z in cornerPackedRect a b l (l+ell),
      ‖planarGradient (u n) z-g z‖) atTop (𝓝 0))
    (hD : Tendsto (fun n=>∫z in cornerPackedRect a b l (l+ell),
      ‖planarGradient (Q n) z-planarGradient (u n) z‖^2) atTop (𝓝 0))
    (htrace : TendstoInMeasure (volume.restrict (Icc a b))
      (fun n x=>Q n (cornerProductChart l (x,edge))-c n) atTop (fun _=>0)) :
    ∃ C:ℝ,Tendsto (fun n=>∫x in Icc a b,|u n (cornerProductChart l (x,edge))-C|)
      atTop (𝓝 0) := by
  let K := cornerPackedRect a b l (l+ell)
  let R := NativeStrip.rect a b ell
  let F := cornerProductChart l
  let s (n : ℕ) := u n∘F
  let w (n : ℕ) := Q n∘F
  let V (n : ℕ) (z : E₂) := |u n z-v z|
  let G (n : ℕ) (z : E₂) := ‖planarGradient (u n) z-g z‖
  let D (n : ℕ) (z : E₂) := ‖planarGradient (Q n) z-planarGradient (u n) z‖^2
  have hK : IsCompact K := cornerPackedRect_compact a b l (l+ell)
  have hR : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hs (n : ℕ) : ContDiff ℝ ∞ (s n) := (hu n).comp (cornerProductChart_smooth l)
  have hw (n : ℕ) : ContDiff ℝ ∞ (w n) := (hQ n).comp (cornerProductChart_smooth l)
  have hVI (n : ℕ) : IntegrableOn (V n) K :=
    (((hu n).continuous.continuousOn.integrableOn_compact hK).sub hv).abs
  have hval : ∀eps>(0:ℝ),∃N:ℕ,∀n m,N≤n→N≤m→(∫p in R,|s n p-s m p|)<eps := by
    intro eps heps
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hV.eventually (Iio_mem_nhds (half_pos heps)))
    refine ⟨N,?_⟩
    intro n m hn hm
    have hi : IntegrableOn (fun z=>|u n z-u m z|) K :=
      ((hu n).continuous.sub (hu m).continuous).abs.continuousOn.integrableOn_compact hK
    have H : (∫z in K,|u n z-u m z|)≤(∫z in K,V n z)+(∫z in K,V m z) := by
      have H := setIntegral_mono_on hi ((hVI n).add (hVI m)) hK.measurableSet
        (fun z _=>by
          change |u n z-u m z|≤|u n z-v z|+|u m z-v z|
          have H := abs_sub (u n z-v z) (u m z-v z)
          rw [sub_sub_sub_cancel_right] at H
          exact H)
      change (∫z in K,|u n z-u m z|)≤∫z in K,V n z+V m z at H
      rw [integral_add (hVI n) (hVI m)] at H
      exact H
    calc
      (∫p in R,|s n p-s m p|)=(∫z in K,|u n z-u m z|) :=
        (cornerPackedRect_integral (fun z=>|u n z-u m z|) a b l ell).symm
      _≤_ := H
      _<eps := by
        have Hn : (∫z in K,V n z)<eps/2 := hN n hn
        have Hm : (∫z in K,V m z)<eps/2 := hN m hm
        linarith
  have hder : ∀eps>(0:ℝ),∃N:ℕ,∀n m,N≤n→N≤m→
      (∫p in R,|orbD 1 (s n) p-orbD 1 (s m) p|)<eps := by
    intro eps heps
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hGi.and (hGL.eventually (Iio_mem_nhds (half_pos heps))))
    refine ⟨N,?_⟩
    intro n m hn hm
    obtain ⟨hnI,hnL⟩ := hN n hn
    obtain ⟨hmI,hmL⟩ := hN m hm
    have hnI' : IntegrableOn (G n∘F) R := (cornerPackedRect_integrableOn _ _ _ _ _).mp hnI
    have hmI' : IntegrableOn (G m∘F) R := (cornerPackedRect_integrableOn _ _ _ _ _).mp hmI
    have hi : IntegrableOn (fun p=>|orbD 1 (s n) p-orbD 1 (s m) p|) R :=
      ((orbD_smooth (hs n) 1).continuous.sub (orbD_smooth (hs m) 1).continuous).abs.continuousOn.integrableOn_compact hR
    have hB (p : OrbitPlane) : |orbD 1 (s n) p-orbD 1 (s m) p|≤G n (F p)+G m (F p) := by
      apply (product_derivative_difference_le ((hu n).differentiable (by simp))
        ((hu m).differentiable (by simp)) l p 1).trans
      simpa only [G,dist_eq_norm,norm_sub_rev (g (F p)) (planarGradient (u m) (F p))] using
        dist_triangle (planarGradient (u n) (F p)) (g (F p)) (planarGradient (u m) (F p))
    calc
      (∫p in R,|orbD 1 (s n) p-orbD 1 (s m) p|)≤∫p in R,G n (F p)+G m (F p) :=
        setIntegral_mono_on hi (hnI'.add hmI') hR.measurableSet (fun p _=>hB p)
      _=(∫p in R,G n (F p))+(∫p in R,G m (F p)) := integral_add hnI' hmI'
      _=(∫z in K,G n z)+(∫z in K,G m z) :=
        congrArg₂ (·+·) (cornerPackedRect_integral (G n) a b l ell).symm
          (cornerPackedRect_integral (G m) a b l ell).symm
      _<eps := by
        change (∫z in K,G n z)<eps/2 at hnL
        change (∫z in K,G m z)<eps/2 at hmL
        linarith
  have hD' (i : Fin 2) : Tendsto (fun n=>∫p in R,(orbD i (w n-s n) p)^2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _=>integral_nonneg (fun _=>sq_nonneg _)) (fun n=>?_) hD
    have hT : IntegrableOn (fun p=> (orbD i (w n-s n) p)^2) R :=
      ((orbD_smooth ((hw n).sub (hs n)) i).continuous.pow 2).continuousOn.integrableOn_compact hR
    have hDI : IntegrableOn (D n) K :=
      (((planarGradient_smooth (hQ n)).continuous.sub
        (planarGradient_smooth (hu n)).continuous).norm.pow 2).continuousOn.integrableOn_compact hK
    have hDR : IntegrableOn (D n∘F) R := (cornerPackedRect_integrableOn _ _ _ _ _).mp hDI
    have H (p : OrbitPlane) : (orbD i (w n-s n) p)^2≤D n (F p) := by
      change (orbD i (fun x=>w n x-s n x) p)^2≤_
      rw [orbD_sub (hw n) (hs n),cornerProductChart_orbD l ((hQ n).differentiable (by simp) _) i,
        cornerProductChart_orbD l ((hu n).differentiable (by simp) _) i]
      have H : |partialDeriv i (Q n) (F p)-partialDeriv i (u n) (F p)|≤
          ‖planarGradient (Q n) (F p)-planarGradient (u n) (F p)‖ := by
        simpa [planarGradient] using microscopic_coordinate_abs_le
          (planarGradient (Q n) (F p)-planarGradient (u n) (F p)) i
      simpa only [sq_abs,D] using pow_le_pow_left₀ (abs_nonneg _) H 2
    calc
      (∫p in R,(orbD i (w n-s n) p)^2)≤∫p in R,D n (F p) :=
        setIntegral_mono_on hT hDR hR.measurableSet (fun p _=>H p)
      _=∫z in K,D n z := (cornerPackedRect_integral (D n) a b l ell).symm
  exact NativeStrip.trace_strong_constant_of_vanishing_defect s w hs hw hab hell he c
    hval hder (hD' 0) (hD' 1) htrace

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
