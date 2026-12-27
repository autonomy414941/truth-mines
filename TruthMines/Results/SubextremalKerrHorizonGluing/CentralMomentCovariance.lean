module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralForceIntegral

/-!
# Covariance and regularity of the integrated moments
-/

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s n : ℕ}

namespace WindowPack

variable (pack : WindowPack X s n)

lemma windowPoint_cont (o : ℝ) (p : Pt2) : Continuous (fun t=>windowPoint o t p) :=
  (timePoint_cont p).comp (continuous_const.add continuous_id)

lemma windowPoint_mem {lo hi o : ℝ} {p : Pt2} (hp : normSq2 p<4)
    (hl : lo<o-1/4) (hr : o+1/4<hi)
    {t : ℝ} (ht : t∈uIcc (-(1/4):ℝ) (1/4)) : windowPoint o t p∈cylH4 lo hi := by
  rw [uIcc_of_le (by norm_num : -(1/4:ℝ)≤1/4)] at ht
  exact ⟨by simp only [windowPoint,mkVec4_one,mem_Ioo]; exact ⟨by linarith [ht.1],by linarith [ht.2]⟩,
    by simpa [windowPoint,normSq2] using hp⟩

lemma moment_integrable {a : X→ℝ} {C : Bool→Data X} {lo hi : ℝ} (c : Bool) (x : X)
    (h : (pack.centralBase a C c x).Chart (cylH4 lo hi))
    (ht : ∀ z∈cylH4 lo hi,(pack.centralBase a C c x).tr 1 z=1)
    (i : Fin 4) (j : Fin n) {p : Pt2} (hp : normSq2 p<4)
    (hl : lo<(pack.W j).center-1/4) (hr : (pack.W j).center+1/4<hi) :
    IntervalIntegrable (fun t=>pack.instantForce a C c x i (windowPoint (pack.W j).center t p)) volume (-(1/4):ℝ) (1/4) := by
  have hD : Continuous density := Real.continuous_exp.comp (coordCLM4 1).continuous
  exact ((h.force_continuous ht (fun z _=>pack.metricField_pos c x z) i hD.continuousOn).comp
    (windowPoint_cont _ _).continuousOn (fun _ h=>windowPoint_mem hp hl hr h)).intervalIntegrable

theorem moment_stereo {a : X→ℝ} {C : Bool→Data X} {lo hi : ℝ} (c : Bool) (x : X)
    (ha : (pack.centralBase a C c x).Chart (cylH4 lo hi))
    (hb : (pack.centralBase a C (!c) x).Chart (cylH4 lo hi))
    (hta : ∀ z∈cylH4 lo hi,(pack.centralBase a C c x).tr 1 z=1)
    (htb : ∀ z∈cylH4 lo hi,(pack.centralBase a C (!c) x).tr 1 z=1)
    (hC : ∀ p,normSq2 p≠0→C (!c) x (stereoTransition2 p)=C c x p)
    (j : Fin n) {p : Pt2} (hp : normSq2 p<4) (hq : 1/4<normSq2 p)
    (hl : lo<(pack.W j).center-1/4) (hr : (pack.W j).center+1/4<hi) :
    pack.windowMoment a C c x j 2 p=
      stereoJac2D11 p*pack.windowMoment a C (!c) x j 2 (stereoTransition2 p)+
      stereoJac2D12 p*pack.windowMoment a C (!c) x j 3 (stereoTransition2 p) ∧
    pack.windowMoment a C c x j 3 p=
      stereoJac2D12 p*pack.windowMoment a C (!c) x j 2 (stereoTransition2 p)-
      stereoJac2D11 p*pack.windowMoment a C (!c) x j 3 (stereoTransition2 p) := by
  let o := (pack.W j).center
  let q := stereoTransition2 p
  have hq' : normSq2 q<4 := by
    unfold q
    rw [normSq2_stereoTransition2 (by linarith : normSq2 p≠0),div_lt_iff₀ (by linarith : 0<normSq2 p)]
    linarith
  have he (t : ℝ) (ht : t∈uIcc (-(1/4):ℝ) (1/4)) :
      pack.instantForce a C c x 2 (windowPoint o t p)=
        stereoJac2D11 p*pack.instantForce a C (!c) x 2 (windowPoint o t q)+
        stereoJac2D12 p*pack.instantForce a C (!c) x 3 (windowPoint o t q) ∧
      pack.instantForce a C c x 3 (windowPoint o t p)=
        stereoJac2D12 p*pack.instantForce a C (!c) x 2 (windowPoint o t q)-
        stereoJac2D11 p*pack.instantForce a C (!c) x 3 (windowPoint o t q) := by
    have hz : windowPoint o t p∈annulusCylH4 lo hi (1/4) :=
      ⟨windowPoint_mem hp hl hr ht,by simpa [windowPoint,normSq2] using hq⟩
    have hh := pack.force_stereo c x ha hb hta htb hC hz
    have hq'' : stereoTransition4 (windowPoint o t p)=windowPoint o t q := by
      simp [windowPoint,stereoTransition4,stereoTransition2,q,normSq2]
    rw [hq''] at hh
    simpa [windowPoint,angle] using hh
  have ix := pack.moment_integrable (!c) x hb htb 2 j hq' hl hr
  have iy := pack.moment_integrable (!c) x hb htb 3 j hq' hl hr
  unfold windowMoment
  constructor
  · rw [intervalIntegral.integral_congr (fun t ht=>(he t ht).1),
      intervalIntegral.integral_add (ix.const_mul _) (iy.const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  · rw [intervalIntegral.integral_congr (fun t ht=>(he t ht).2),
      intervalIntegral.integral_sub (ix.const_mul _) (iy.const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

theorem moment_quiet {a : X→ℝ} {C : Bool→Data X} {lo hi : ℝ} (x : X) (j : Fin n)
    (hB : (pack.centralBase a C (!(pack.W j).source) x).Chart (cylH4 lo hi))
    (hlog : ∀ w∈cylH4 lo hi,(pack.centralBase a C (!(pack.W j).source) x).logD 1 w=
      pack.expense (!(pack.W j).source) x w)
    {p : Pt2} (hp : normSq2 p<1/4)
    (hl : lo<(pack.W j).center-1/4) (hr : (pack.W j).center+1/4<hi) :
    pack.windowMoment a C (!(pack.W j).source) x j 2 p=0 ∧
      pack.windowMoment a C (!(pack.W j).source) x j 3 p=0 := by
  have he (t : ℝ) (ht : t∈uIcc (-(1/4):ℝ) (1/4)) :=
    pack.quiet_other_force x j hB hlog (windowPoint_mem (by linarith : normSq2 p<4) hl hr ht)
      (by
        rw [uIcc_of_le (by norm_num : -(1/4:ℝ)≤1/4)] at ht
        simpa [windowPoint] using abs_le.mpr ht)
      (by simpa [windowPoint,angle] using hp)
  unfold windowMoment
  constructor
  · rw [← intervalIntegral.integral_zero,intervalIntegral.integral_congr (fun t ht=>(he t ht).1)]
  · rw [← intervalIntegral.integral_zero,intervalIntegral.integral_congr (fun t ht=>(he t ht).2)]

end WindowPack

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
