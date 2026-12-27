module

public import TruthMines.Results.SubextremalKerrHorizonGluing.StrictTailExpansion
public import TruthMines.Results.SubextremalKerrHorizonGluing.WindowEnergy
public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrPulseSeed

/-!
# Two small true angular windows with nowhere-zero longitudinal shear somewhere

The two windows cover the sphere, not merely the equator or one
coordinate chart. The ordinary-trace-zero variation at the central
cut of each window remains nonzero after determinant normalization
against the positive Kerr angular metric.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics

open TruthMines.BlackHoleUniqueness

lemma normalizingDerivative_nonzero {D l m n : Vec4→ℝ} {z : Vec4}
    {u v w : ℝ} (hl : PD 1 z l u) (hm : PD 1 z m v) (hn : PD 1 z n w)
    (hD : PD 1 z D 0) (hd : 0<l z*n z-(m z)^2) (hbase : D z=l z*n z-(m z)^2)
    (htrace : 0<l z+n z) (ht : u+w=0) (hv : u≠0 ∨ v≠0 ∨ w≠0) :
    let A (i : Fin 3) (z : Vec4) := normalizeAngular (D z) (l z) (m z) (n z) i
    pderiv4 1 (A 0) z≠0 ∨ pderiv4 1 (A 1) z≠0 ∨ pderiv4 1 (A 2) z≠0 := by
  let K (w : Vec4) := conformalFactor (D w) (l w) (m w) (n w)
  have hd' : l z*n z-m z*m z≠0 := by simpa [pow_two] using hd.ne'
  have hq := hD.div ((hl.mul hn).sub (hm.mul hm)) hd'
  have hqpos : 0<D z/(l z*n z-(m z)^2) := by rw [hbase,div_self hd.ne']; norm_num
  have hK : DifferentiableAt ℝ K z :=
    by
      have hp : D z/(l z*n z-m z*m z)≠0 := by simpa [pow_two] using hqpos.ne'
      simpa [K,conformalFactor,pow_two] using hq.diff.sqrt hp
  have hK₀ : K z=1 := by unfold K conformalFactor; rw [hbase,div_self hd.ne',Real.sqrt_one]
  have h₁ := (PD.of_diff 1 hK).mul hl
  have h₂ := (PD.of_diff 1 hK).mul hm
  have h₃ := (PD.of_diff 1 hK).mul hn
  dsimp
  by_contra! he
  obtain ⟨a,b,c⟩ := he
  change pderiv4 1 (fun z=>K z*l z) z=0 at a
  change pderiv4 1 (fun z=>K z*m z) z=0 at b
  change pderiv4 1 (fun z=>K z*n z) z=0 at c
  rw [h₁.eq,hK₀,one_mul] at a
  rw [h₂.eq,hK₀,one_mul] at b
  rw [h₃.eq,hK₀,one_mul] at c
  have hzero : pderiv4 1 K z*(l z+n z)=0 := by linear_combination a+c-ht
  have hk := (mul_eq_zero.mp hzero).resolve_right htrace.ne'
  rw [hk,zero_mul,zero_add] at a b c
  exact hv.elim (fun h=>h a) (fun h=>h.elim (fun h=>h b) (fun h=>h c))

namespace Polarization

open Superposition Collar Rotation Correction Pulse

def sacrificialWave : Waveform where
  val t:=t*Waveform.seed t
  smooth:=contDiff_id.mul Waveform.seed.smooth
  off t ht:=by rw [Waveform.seed.off _ ht,mul_zero]

lemma sacrificialWave_zero : sacrificialWave 0=0 := by simp [sacrificialWave]

lemma sacrificialWave_diff_zero : sacrificialWave.diff 0=1 := by
  have h := (hasDerivAt_id' (0:ℝ)).mul
    (Waveform.seed.smooth.differentiable (by simp) 0).hasDerivAt
  have hs : Waveform.seed 0=1 := by
    change bumpHalf01 (8*0+1/2)=1
    rw [mul_zero,zero_add,bumpHalf01_half]
  change deriv (fun t=>t*Waveform.seed t) 0=1
  have he : (fun t=>t*Waveform.seed t)=((fun t:ℝ=>t)*Waveform.seed.val) := rfl
  rw [he,h.deriv,hs]
  ring

def sacCenter (c : Bool) : ℝ := if c then 19 else 18

theorem exists_sacrificial_windows (s : ℕ) :
    ∃ W : Bool→SphereWindow ℝ s,
      (∀ c,(W c).source=c ∧ (W c).center=sacCenter c ∧
        (W c).f=sacrificialWave ∧ (W c).g=sacrificialWave ∧ (W c).EvenAmplitudes ∧
        (W c).A 0=0 ∧ (W c).B 0=0) ∧
      ∀ ε : ℝ,∀ c p,normSq2 p<4→
        (W c).amplitude c ε p=ε*psiStereo2 p ∧ (W c).quadrature c ε p=0 := by
  have h (c : Bool) :
      ∃ U : H s,
        (∀ p,normSq2 p<4→eval (by omega) c p U=psiStereo2 p) ∧
        (∀ p,normSq2 p<1/4→eval (by omega) (!c) p U=0) ∧
        (∀ d p,eval (by omega) d (halfTurn2 p) U=eval (by omega) d p U) := by
    have hA : CutRep c s (fun (_:ℝ) p=>psiStereo2 p) := by
      simpa using (CutRep.const (X:=ℝ) (b:=c) (s:=s) 1).coeff contDiff_psiStereo2
    obtain ⟨U,_,hU,hq,he⟩ := hA.compactEven
      (fun _ p hp=>psiStereo2_eq_zero_of_ge (by linarith))
      (Eventually.of_forall fun _ _ _=>psiStereo2_halfTurn2 _)
    exact ⟨U 0,hU.self_of_nhds,hq 0,fun d p=>he d 0 p⟩
  choose U hU hq hu using h
  let W (c : Bool) : SphereWindow ℝ s :=
    ⟨c,plus,sacCenter c,sacrificialWave,sacrificialWave,
      fun x=>x•U c,fun _=>0,contDiff_id.smul contDiff_const,contDiff_const,
      fun x p hp=>by rw [map_smul,hq c p hp,smul_zero],
      fun _ _ _=>map_zero _⟩
  refine ⟨W,fun c=>⟨rfl,rfl,rfl,rfl,?_,zero_smul _ _,rfl⟩,fun ε c p hp=>?_⟩
  · intro d x p
    change eval _ d (halfTurn2 p) (x•U c)=eval _ d p (x•U c) ∧
      eval _ d (halfTurn2 p) (0:H s)=eval _ d p (0:H s)
    simp only [map_smul,map_zero,hu]
    exact ⟨trivial,trivial⟩
  · change eval _ c p (ε•U c)=ε*psiStereo2 p ∧ eval _ c p (0:H s)=0
    rw [map_smul,hU c p hp,map_zero,smul_eq_mul]
    exact ⟨rfl,rfl⟩

def sacrificialPack {s : ℕ} (W : Bool→SphereWindow ℝ s)
    (h : ∀ c,(W c).center=sacCenter c) : WindowPack ℝ s 2 where
  W i:=W (i=1)
  separated i j hij:=by
    fin_cases i <;> fin_cases j <;> norm_num [h,sacCenter] at *

lemma sacWindow_center {s : ℕ} (W : SphereWindow ℝ s) {c : Bool} {ε : ℝ} {z : Vec4}
    (hf : W.f=sacrificialWave) (hg : W.g=sacrificialWave) (hz : z 1=W.center) :
    W.rho c ε z=0 ∧ W.rhoV c ε z=W.amplitude c ε (angle z)+W.quadrature c ε (angle z) := by
  simp [SphereWindow.rho,SphereWindow.rhoV,hf,hg,hz,sacrificialWave_zero,sacrificialWave_diff_zero]

lemma sacWindow_coverage {s : ℕ} (W : Bool→SphereWindow ℝ s)
    (hsrc : ∀ c,(W c).source=c) {ε : ℝ} (he : 0<ε)
    (hamp : ∀ c p,normSq2 p<4→(W c).amplitude c ε p=ε*psiStereo2 p ∧
      (W c).quadrature c ε p=0)
    (c : Bool) (p : Pt2) (hp : normSq2 p<4) :
    ∃ d : Bool,0<(W d).amplitude c ε p+(W d).quadrature c ε p ∧
      (c=(W d).source ∨ 1/16<normSq2 p) := by
  by_cases hn : normSq2 p<2
  · obtain ⟨ha,hb⟩ := hamp c p hp
    exact ⟨c,by rw [ha,hb,add_zero]; exact mul_pos he (psiStereo2_pos_of_lt hn),Or.inl (hsrc c).symm⟩
  · have hp₀ : 0<normSq2 p := by linarith
    have hτ : normSq2 (stereoTransition2 p)<2 := by
      rw [normSq2_stereoTransition2 hp₀.ne',div_lt_iff₀ hp₀]
      linarith
    obtain ⟨ha,hb⟩ := hamp (!c) (stereoTransition2 p) (by linarith)
    rw [SphereWindow.amplitude_stereo _ c ε hp₀.ne'] at ha
    rw [SphereWindow.quadrature_stereo _ c ε hp₀.ne'] at hb
    exact ⟨!c,by rw [ha,hb,add_zero]; exact mul_pos he (psiStereo2_pos_of_lt hτ),Or.inr (by linarith)⟩

end Polarization

end TruthMines.SubextremalKerrHorizonGluing.Optics
