module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralControlMoments

/-!
# Intrinsic differential of the scalar window potential

Subtracting the exact scalar potential from the moment is a
covector operation. It removes all the optical-only reservoir
contributions once their total potential is constant.
-/

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

def covectorPull (p : Pt2) (u : Pt2) : Pt2 :=
  (stereoJac2D11 p*u.1+stereoJac2D12 p*u.2,
    stereoJac2D12 p*u.1-stereoJac2D11 p*u.2)

def dScalar (f : Pt2→ℝ) (p : Pt2) : Pt2 := (pderivX f p,pderivY f p)

lemma covectorPull_add (p u v : Pt2) : covectorPull p (u+v)=covectorPull p u+covectorPull p v := by
  ext <;> simp [covectorPull] <;> ring

lemma covectorPull_sub (p u v : Pt2) : covectorPull p (u-v)=covectorPull p u-covectorPull p v := by
  ext <;> simp [covectorPull] <;> ring

lemma covectorPull_smul (p u : Pt2) (a : ℝ) : covectorPull p (a•u)=a•covectorPull p u := by
  ext <;> simp [covectorPull] <;> ring

lemma covectorPull_zero (p : Pt2) : covectorPull p 0=0 := by simp [covectorPull]

lemma covectorPull_sum {ι : Type} (p : Pt2) (T : Finset ι) (F : ι→Pt2) :
    covectorPull p (∑ i∈T,F i)=∑ i∈T,covectorPull p (F i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [covectorPull_zero]
  | @insert i T hi ih => simp [Finset.sum_insert hi,covectorPull_add,ih]

lemma dScalar_add {f g : Pt2→ℝ} {p : Pt2} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dScalar (fun q=>f q+g q) p=dScalar f p+dScalar g p := by
  ext <;> simp [dScalar,pderivX_add hf hg,pderivY_add hf hg]

lemma dScalar_germ {f g : Pt2→ℝ} {p : Pt2} (h : f=ᶠ[𝓝 p] g) : dScalar f p=dScalar g p := by
  simp only [dScalar,pderivX,pderivY,h.fderiv_eq (𝕜:=ℝ)]

lemma dScalar_pull {f g : Pt2→ℝ} {p : Pt2} (hp : normSq2 p≠0)
    (hf : DifferentiableAt ℝ g (stereoTransition2 p))
    (he : ∀ q,normSq2 q≠0→f q=g (stereoTransition2 q)) :
    dScalar f p=covectorPull p (dScalar g (stereoTransition2 p)) := by
  have hn : {q : Pt2|normSq2 q≠0}∈𝓝 p :=
    (isOpen_ne_fun Disk.norm_smooth.continuous continuous_const).mem_nhds hp
  have hev : f=ᶠ[𝓝 p] (g ∘ stereoTransition2) := by
    filter_upwards [hn] with q hq using he q hq
  rw [dScalar_germ hev]
  have h := hf.hasFDerivAt.comp p (hasFDerivAt_stereoTransition2 hp)
  let D := fderiv ℝ g (stereoTransition2 p)
  have hx : stereoTransition2CLM p (1,0)=stereoJac2D11 p•(1,0)+stereoJac2D12 p•(0,1) := by
    ext <;> simp [stereoTransition2CLM,mat2CLM,stereoJac2D11,stereoJac2D12]
  have hy : stereoTransition2CLM p (0,1)=stereoJac2D12 p•(1,0)+(-stereoJac2D11 p)•(0,1) := by
    ext <;> simp [stereoTransition2CLM,mat2CLM,stereoJac2D11,stereoJac2D12] <;> ring
  unfold dScalar pderivX pderivY covectorPull
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply,hx,hy,map_add,map_smul,smul_eq_mul,neg_mul]
  ext <;> simp <;> ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s n : ℕ}

namespace SphereWindow

variable (W : SphereWindow X s)

lemma potential_C2 (c : Bool) (x : X) : ContDiff ℝ 2 (W.potentialAt c x) :=
  (((contDiff_const.mul ((W.amplitude_C2 c x).pow 2)).div_const (2:ℝ)).add
    ((contDiff_const.mul ((W.quadrature_C2 c x).pow 2)).div_const (2:ℝ)))

lemma potential_covector (c : Bool) (x : X) {p : Pt2} (hp : normSq2 p≠0) :
    dScalar (W.potentialAt c x) p=covectorPull p (dScalar (W.potentialAt (!c) x) (stereoTransition2 p)) :=
  dScalar_pull hp ((W.potential_C2 (!c) x).differentiable (by norm_num) _) (fun q hq=>(W.potential_stereo c x hq).symm)

end SphereWindow

namespace WindowPack

variable (pack : WindowPack X s n)

def momentPair (a : X→ℝ) (C : Bool→Data X) (c : Bool) (x : X) (j : Fin n) (p : Pt2) : Pt2 :=
  (pack.windowMoment a C c x j 2 p,pack.windowMoment a C c x j 3 p)

def nonGradient (a : X→ℝ) (C : Bool→Data X) (c : Bool) (x : X) (j : Fin n) (p : Pt2) : Pt2 :=
  pack.momentPair a C c x j p-dScalar ((pack.W j).potentialAt c x) p

theorem nonGradient_stereo {a : X→ℝ} {C : Bool→Data X} {lo hi : ℝ} (c : Bool) (x : X)
    (ha : (pack.centralBase a C c x).Chart (cylH4 lo hi))
    (hb : (pack.centralBase a C (!c) x).Chart (cylH4 lo hi))
    (hta : ∀ z∈cylH4 lo hi,(pack.centralBase a C c x).tr 1 z=1)
    (htb : ∀ z∈cylH4 lo hi,(pack.centralBase a C (!c) x).tr 1 z=1)
    (hC : ∀ p,normSq2 p≠0→C (!c) x (stereoTransition2 p)=C c x p)
    (j : Fin n) {p : Pt2} (hp : normSq2 p<4) (hq : 1/4<normSq2 p)
    (hl : lo<(pack.W j).center-1/4) (hr : (pack.W j).center+1/4<hi) :
    pack.nonGradient a C c x j p=covectorPull p (pack.nonGradient a C (!c) x j (stereoTransition2 p)) := by
  have he := pack.moment_stereo c x ha hb hta htb hC j hp hq hl hr
  have hm : pack.momentPair a C c x j p=covectorPull p (pack.momentPair a C (!c) x j (stereoTransition2 p)) :=
    Prod.ext he.1 he.2
  rw [nonGradient,hm,(pack.W j).potential_covector c x (by linarith : normSq2 p≠0),← covectorPull_sub,nonGradient]

end WindowPack

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
