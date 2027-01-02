/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.RawCircularRicci
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # Static diagonal circular curvature

The positive diagonal circular metric is the actual four-coordinate
block lift. Its two-dimensional horizontal and two cyclic Ricci
components are computed from the genuine coordinate curvature.
All statements are local on an open orbit set. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter Matrix
open scoped ContDiff Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.CircularAllBlock
namespace TruthMines.Results.KerrDeSitterUniqueness.StaticCircular

def staticBase (σ : OrbitPlane → ℝ) (z : OrbitPlane) : OrbitMatrix :=
  Ernst.CircularNative.sym2 (Real.exp (2*σ z)) 0 (Real.exp (2*σ z))

def staticCyclic (u : OrbitSlot → OrbitPlane → ℝ) (z : OrbitPlane) : OrbitMatrix :=
  Ernst.CircularNative.sym2 (Real.exp (2*u 0 z)) 0 (Real.exp (2*u 1 z))

def delta (i j : OrbitSlot) : ℝ := if i=j then 1 else 0

private theorem diag_symbol (v : OrbitSlot → ℝ) (i j : OrbitSlot) :
    Ernst.CircularNative.sym2 (v 0) 0 (v 1) i j = delta i j*v i := by
  fin_cases i <;> fin_cases j <;> simp [Ernst.CircularNative.sym2,delta]

private theorem diag_inv (v : OrbitSlot → ℝ) (hv : ∀ i,v i ≠ 0) :
    (Ernst.CircularNative.sym2 (v 0) 0 (v 1))⁻¹ = Ernst.CircularNative.sym2 (v 0)⁻¹ 0 (v 1)⁻¹ := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ernst.CircularNative.sym2,Matrix.mul_apply,Fin.sum_univ_two,hv]

private theorem diag_det_unit (v : OrbitSlot → ℝ) (hv : ∀ i,v i ≠ 0) :
    IsUnit (Ernst.CircularNative.sym2 (v 0) 0 (v 1)).det := by
  simp [Matrix.det_fin_two,Ernst.CircularNative.sym2,hv]

private theorem D_smooth {f : OrbitPlane → ℝ} {z : OrbitPlane}
    (hf : ContDiffAt ℝ ∞ f z) (i : OrbitSlot) :
    ContDiffAt ℝ ∞ (orbD i f) z :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

private theorem D_exp_two {f : OrbitPlane → ℝ} {z : OrbitPlane}
    (hf : DifferentiableAt ℝ f z) (i : OrbitSlot) :
    orbD i (fun x=>Real.exp (2*f x)) z = 2*Real.exp (2*f z)*orbD i f z := by
  unfold orbD
  rw [((hf.hasFDerivAt.const_mul 2).exp).fderiv]
  simp
  ring

private theorem D_sub {f g : OrbitPlane → ℝ} {z : OrbitPlane}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (i : OrbitSlot) :
    orbD i (fun x=>f x-g x) z = orbD i f z-orbD i g z := by
  unfold orbD
  change fderiv ℝ (f-g) z (planarBasis i)=_
  rw [(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv]
  rfl

private theorem D_mul {f g : OrbitPlane → ℝ} {z : OrbitPlane}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (i : OrbitSlot) :
    orbD i (fun x=>f x*g x) z = orbD i f z*g z+f z*orbD i g z := by
  unfold orbD
  change fderiv ℝ (f*g) z (planarBasis i)=_
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp [mul_comm,add_comm]

private theorem D_neg {f : OrbitPlane → ℝ} {z : OrbitPlane}
    (hf : DifferentiableAt ℝ f z) (i : OrbitSlot) :
    orbD i (fun x=> -f x) z = -orbD i f z := by
  unfold orbD
  change fderiv ℝ (-f) z (planarBasis i)=_
  rw [hf.hasFDerivAt.neg.fderiv]
  rfl

private theorem static_first (v : OrbitSlot → OrbitPlane → ℝ) {z : OrbitPlane}
    (hv : ∀ i,DifferentiableAt ℝ (v i) z) (b i j : OrbitSlot) :
    firstBlock (staticCyclic v) z b i j =
      delta i j*(2*Real.exp (2*v i z)*orbD b (v i) z) := by
  fin_cases i <;> fin_cases j
  · change orbD b (fun x=>Real.exp (2*v 0 x)) z=delta 0 0*_
    simpa [delta] using D_exp_two (hv 0) b
  · change orbD b (fun _=>0) z=delta 0 1*_
    simp [delta,orbD]
  · change orbD b (fun _=>0) z=delta 1 0*_
    simp [delta,orbD]
  · change orbD b (fun x=>Real.exp (2*v 1 x)) z=delta 1 1*_
    simpa [delta] using D_exp_two (hv 1) b

private theorem static_regular {σ : OrbitPlane → ℝ} {u : OrbitSlot → OrbitPlane → ℝ}
    {U : Set OrbitPlane} (hU : IsOpen U) (hσ : ContDiffOn ℝ ∞ σ U)
    (hu : ∀ i,ContDiffOn ℝ ∞ (u i) U) :
    RegularBlocks (staticBase σ) (staticCyclic u) U := by
  refine ⟨hU,?_,?_,?_,?_⟩
  · intro z _
    exact diag_det_unit (fun _=>Real.exp (2*σ z)) (fun _=>(Real.exp_pos _).ne')
  · intro z _
    exact diag_det_unit (fun i=>Real.exp (2*u i z)) (fun _=>(Real.exp_pos _).ne')
  · intro z hz i j
    have hs := (hσ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    fin_cases i <;> fin_cases j <;>
      first | exact (hs.const_mul 2).exp | exact differentiableAt_const _
  · intro z hz i j
    have hs (i : OrbitSlot) := ((hu i).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    fin_cases i <;> fin_cases j <;>
      first | exact ((hs 0).const_mul 2).exp | exact ((hs 1).const_mul 2).exp | exact differentiableAt_const _

/-- The ordinary conformal horizontal connection and diagonal warped
fiber connection in actual block order. -/
def staticGamma (s : OrbitSlot → ℝ) (d : OrbitSlot → OrbitSlot → ℝ)
    (E : OrbitSlot → ℝ) : CircularSlot → CircularSlot → CircularSlot → ℝ
  | .inl a, .inl i, .inl j => delta a j*s i+delta a i*s j-delta i j*s a
  | .inl a, .inr i, .inr j => if i=j then -(E i*d i a) else 0
  | .inr a, .inl i, .inr j => if a=j then d a i else 0
  | .inr a, .inr i, .inl j => if a=i then d a j else 0
  | _,_,_ => 0

def warpRatio (σ : OrbitPlane → ℝ) (u : OrbitSlot → OrbitPlane → ℝ)
    (i : OrbitSlot) (z : OrbitPlane) : ℝ :=
  Real.exp (2*(u i z-σ z))

private theorem static_gamma_eq {σ : OrbitPlane → ℝ} {u : OrbitSlot → OrbitPlane → ℝ}
    {z : OrbitPlane} (hσ : DifferentiableAt ℝ σ z)
    (hu : ∀ i,DifferentiableAt ℝ (u i) z) (a i j : CircularSlot) :
    orbitChristoffel (staticBase σ) (staticCyclic u) z a i j =
      staticGamma (fun b=>orbD b σ z) (fun k b=>orbD b (u k) z)
        (fun k=>warpRatio σ u k z) a i j := by
  have hQ : staticBase σ = staticCyclic (fun _=>σ) := rfl
  rw [hQ]
  unfold orbitChristoffel orbitBlockChristoffel
  rw [show (staticCyclic (fun _ : OrbitSlot=>σ) z)⁻¹ =
      Ernst.CircularNative.sym2 (Real.exp (2*σ z))⁻¹ 0 (Real.exp (2*σ z))⁻¹ from
      diag_inv (fun _ : OrbitSlot=>Real.exp (2*σ z)) (fun _=>(Real.exp_pos _).ne'),
    show (staticCyclic u z)⁻¹ =
      Ernst.CircularNative.sym2 (Real.exp (2*u 0 z))⁻¹ 0 (Real.exp (2*u 1 z))⁻¹ from
      diag_inv (fun i : OrbitSlot=>Real.exp (2*u i z)) (fun _=>(Real.exp_pos _).ne')]
  cases a <;> cases i <;> cases j <;>
    rename_i a i j <;>
    fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [blockSymbol,staticGamma,static_first,hσ,hu,delta,Ernst.CircularNative.sym2,
      Fin.sum_univ_two,warpRatio,mul_sub,Real.exp_sub] <;>
    field_simp [(Real.exp_pos (2*σ z)).ne',(Real.exp_pos (2*u 0 z)).ne',
      (Real.exp_pos (2*u 1 z)).ne'] <;> ring

private theorem gamma_smooth {σ : OrbitPlane → ℝ} {u : OrbitSlot → OrbitPlane → ℝ}
    {z : OrbitPlane} (hσ : ContDiffAt ℝ ∞ σ z)
    (hu : ∀ i,ContDiffAt ℝ ∞ (u i) z) (a i j : CircularSlot) :
    ContDiffAt ℝ ∞ (fun x=>staticGamma (fun b=>orbD b σ x)
        (fun k b=>orbD b (u k) x) (fun k=>warpRatio σ u k x) a i j) z := by
  have hs (b : OrbitSlot) := D_smooth hσ b
  have hd (k b : OrbitSlot) := D_smooth (hu k) b
  have hE (k : OrbitSlot) : ContDiffAt ℝ ∞ (warpRatio σ u k) z :=
    ((contDiffAt_const.mul ((hu k).sub hσ))).exp
  cases a <;> cases i <;> cases j <;> simp only [staticGamma]
  · exact ((contDiffAt_const.mul (hs _)).add (contDiffAt_const.mul (hs _))).sub (contDiffAt_const.mul (hs _))
  all_goals try split_ifs
  all_goals first
    | exact contDiffAt_const
    | exact hd _ _
    | exact ((hE _).mul (hd _ _)).neg

private theorem D_ratio {σ : OrbitPlane → ℝ} {u : OrbitSlot → OrbitPlane → ℝ}
    {z : OrbitPlane} (hσ : DifferentiableAt ℝ σ z)
    (hu : ∀ i,DifferentiableAt ℝ (u i) z) (i b : OrbitSlot) :
    orbD b (warpRatio σ u i) z =
      2*warpRatio σ u i z*(orbD b (u i) z-orbD b σ z) := by
  unfold warpRatio
  have h : DifferentiableAt ℝ (fun x=>u i x-σ x) z := (hu i).sub hσ
  rw [D_exp_two h,D_sub (hu i) hσ]

def staticGammaRate (S : OrbitSlot → ℝ) (D : OrbitSlot → OrbitSlot → ℝ)
    (E : OrbitSlot → ℝ) (s' : OrbitSlot → ℝ)
    (d' : OrbitSlot → OrbitSlot → ℝ) (b : OrbitSlot) :
    CircularSlot → CircularSlot → CircularSlot → ℝ
  | .inl a,.inl i,.inl j => delta a j*s' i+delta a i*s' j-delta i j*s' a
  | .inl a,.inr i,.inr j => if i=j then -(E i*d' i a+2*E i*(D i b-S b)*D i a) else 0
  | .inr a,.inl i,.inr j => if a=j then d' a i else 0
  | .inr a,.inr i,.inl j => if a=i then d' a j else 0
  | _,_,_ => 0

private theorem gamma_rate {σ : OrbitPlane → ℝ} {u : OrbitSlot → OrbitPlane → ℝ}
    {z : OrbitPlane} (hσ : ContDiffAt ℝ ∞ σ z)
    (hu : ∀ i,ContDiffAt ℝ ∞ (u i) z) (b : OrbitSlot) (a i j : CircularSlot) :
    orbD b (fun x=>staticGamma (fun l=>orbD l σ x)
        (fun k l=>orbD l (u k) x) (fun k=>warpRatio σ u k x) a i j) z =
      staticGammaRate (fun l=>orbD l σ z) (fun k l=>orbD l (u k) z)
        (fun k=>warpRatio σ u k z) (fun l=>orbD b (orbD l σ) z)
        (fun k l=>orbD b (orbD l (u k)) z) b a i j := by
  have hs (l : OrbitSlot) := (D_smooth hσ l).differentiableAt (by simp)
  have hd (k l : OrbitSlot) := (D_smooth (hu k) l).differentiableAt (by simp)
  have hE (k : OrbitSlot) : DifferentiableAt ℝ (warpRatio σ u k) z :=
    ((contDiffAt_const.mul ((hu k).sub hσ)).exp).differentiableAt (by simp)
  have hs0 := hσ.differentiableAt (by simp)
  have hu0 (k : OrbitSlot) := (hu k).differentiableAt (by simp)
  have hm (k l : OrbitSlot) : DifferentiableAt ℝ
      (fun x=>warpRatio σ u k x*orbD l (u k) x) z := (hE k).mul (hd k l)
  have hc : orbD b (fun _ : OrbitPlane=>0) z=0 := by simp [orbD]
  cases a <;> cases i <;> cases j <;> simp only [staticGamma,staticGammaRate]
  · rename_i a i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [delta]
    all_goals exact D_neg (hs _) b
  all_goals try split_ifs
  all_goals first
    | rfl
    | exact hc
    | rw [D_neg (hm _ _),D_mul (hE _) (hd _ _),D_ratio hs0 hu0]
      ring


def staticFlatLap (f : OrbitPlane → ℝ) (z : OrbitPlane) : ℝ :=
  ∑ i : OrbitSlot,orbD i (orbD i f) z

private theorem D_second_comm {f : OrbitPlane → ℝ} {z : OrbitPlane}
    (hf : ContDiffAt ℝ ∞ f z) (i j : OrbitSlot) :
    orbD i (orbD j f) z = orbD j (orbD i f) z := by
  have h : ContDiffAt ℝ 2 f z := hf.of_le (by simp)
  have D (b c : OrbitSlot) : orbD b (orbD c f) z =
      fderiv ℝ (fderiv ℝ f) z (planarBasis b) (planarBasis c) := by
    have he : orbD c f = (ContinuousLinearMap.apply ℝ ℝ (planarBasis c)) ∘ fderiv ℝ f := rfl
    change fderiv ℝ (orbD c f) z (planarBasis b) = _
    rw [he,((ContinuousLinearMap.apply ℝ ℝ (planarBasis c)).hasFDerivAt.comp z
      ((h.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).fderiv]
    rfl
  rw [D,D]
  exact (h.isSymmSndFDerivAt (n:=2) (by norm_num)).eq _ _

def staticRicciSlot (σ : OrbitPlane → ℝ) (u : OrbitSlot → OrbitPlane → ℝ)
    (z : OrbitPlane) : CircularSlot → CircularSlot → ℝ
  | .inl i,.inl j => -delta i j*staticFlatLap σ z -
      ∑ k : OrbitSlot, (orbD j (orbD i (u k)) z -
          orbD i σ z*orbD j (u k) z - orbD j σ z*orbD i (u k) z +
          delta i j*(∑ b : OrbitSlot,orbD b σ z*orbD b (u k) z) +
          orbD i (u k) z*orbD j (u k) z)
  | .inr i,.inr j => if i=j then -warpRatio σ u i z*
      (staticFlatLap (u i) z + ∑ b : OrbitSlot,
        orbD b (u i) z*(orbD b (u 0) z+orbD b (u 1) z)) else 0
  | _,_ => 0

private theorem static_ricci_algebra
    (s : OrbitSlot→ℝ) (d : OrbitSlot→OrbitSlot→ℝ) (E : OrbitSlot→ℝ)
    (ss : OrbitSlot→OrbitSlot→ℝ) (dd : OrbitSlot→OrbitSlot→OrbitSlot→ℝ)
    (hs : ss 0 1=ss 1 0) (i j : CircularSlot) :
    let g := staticGamma s d E
    let R : CircularSlot→CircularSlot→CircularSlot→CircularSlot→ℝ :=
      fun k a b c=>match k with
        | .inl l=>staticGammaRate s d E (ss l) (fun k' =>dd k' l) l a b c
        | .inr _=>0
    (∑ a : CircularSlot, (R a a j i-R j a a i+
      ∑ b : CircularSlot,(g a a b*g b j i-g a j b*g b a i))) =
      match i,j with
      | .inl i,.inl j => -delta i j*(∑ b : OrbitSlot,ss b b) -
          ∑ k : OrbitSlot,(dd k j i-s i*d k j-s j*d k i+
            delta i j*(∑ b : OrbitSlot,s b*d k b)+d k i*d k j)
      | .inr i,.inr j => if i=j then -E i*((∑ b : OrbitSlot,dd i b b) +
            ∑ b : OrbitSlot,d i b*(d 0 b+d 1 b)) else 0
      | _,_ => 0 := by
  dsimp only
  cases i <;> cases j <;> rename_i i j <;>
    fin_cases i <;> fin_cases j <;>
    simp [Fintype.sum_sum_type,Fin.sum_univ_two,staticGamma,staticGammaRate,delta,hs] <;> ring

/-- Actual coordinate Ricci tensor of the diagonal positive circular
metric, including the horizontal trace-free and both cyclic slots. -/
theorem staticCircular_ricci {σ : OrbitPlane→ℝ} {u : OrbitSlot→OrbitPlane→ℝ}
    {U : Set OrbitPlane} (hU : IsOpen U) (hσ : ContDiffOn ℝ ∞ σ U)
    (hu : ∀ k,ContDiffOn ℝ ∞ (u k) U) (x : Vec4) (hx : orbitProj x∈U)
    (i j : CircularSlot) :
    ricci4 (blockLift (staticBase σ) (staticCyclic u)) x (slotIndex i) (slotIndex j) =
      staticRicciSlot σ u (orbitProj x) i j := by
  let z := orbitProj x
  have hs : ContDiffAt ℝ ∞ σ z := hσ.contDiffAt (hU.mem_nhds hx)
  have hd (k : OrbitSlot) : ContDiffAt ℝ ∞ (u k) z :=
    (hu k).contDiffAt (hU.mem_nhds hx)
  let g := fun y=>staticGamma (fun b=>orbD b σ y) (fun k b=>orbD b (u k) y)
    (fun k=>warpRatio σ u k y)
  have Eg (a b c : CircularSlot) :
    (fun y=>orbitChristoffel (staticBase σ) (staticCyclic u) y a b c) =ᶠ[𝓝 z]
      fun y=>g y a b c := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact static_gamma_eq ((hσ.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
      (fun k=>((hu k).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)) a b c
  have hC (a b c : CircularSlot) : DifferentiableAt ℝ
      (fun y=>orbitChristoffel (staticBase σ) (staticCyclic u) y a b c) z :=
    ((gamma_smooth hs hd a b c).differentiableAt (by simp)).congr_of_eventuallyEq (Eg a b c)
  have Gr (k a b c : CircularSlot) :
      slotD k (fun y=>orbitChristoffel (staticBase σ) (staticCyclic u) y a b c) z =
      match k with
      | .inl l=>staticGammaRate (fun b=>orbD b σ z) (fun k b=>orbD b (u k) z)
          (fun k=>warpRatio σ u k z) (fun b=>orbD l (orbD b σ) z)
          (fun k b=>orbD l (orbD b (u k)) z) l a b c
      | .inr _=>0 := by
    cases k with
    | inl l =>
      change orbD l (fun y=>orbitChristoffel (staticBase σ) (staticCyclic u) y a b c) z = _
      unfold orbD
      rw [(Eg a b c).fderiv_eq]
      exact gamma_rate hs hd l a b c
    | inr l => rfl
  rw [orbit_ricci _ _ (static_regular hU hσ hu) x hx hC]
  change (∑ a : CircularSlot, (slotD a (fun y=>orbitChristoffel (staticBase σ) (staticCyclic u) y a j i) z-
    slotD j (fun y=>orbitChristoffel (staticBase σ) (staticCyclic u) y a a i) z+
    ∑ b : CircularSlot,
      (orbitChristoffel (staticBase σ) (staticCyclic u) z a a b*
        orbitChristoffel (staticBase σ) (staticCyclic u) z b j i-
        orbitChristoffel (staticBase σ) (staticCyclic u) z a j b*
        orbitChristoffel (staticBase σ) (staticCyclic u) z b a i))) =
      staticRicciSlot σ u z i j
  have Gval (a b c : CircularSlot) :
      orbitChristoffel (staticBase σ) (staticCyclic u) z a b c=g z a b c :=
    (Eg a b c).self_of_nhds
  simp only [Gr,Gval]
  exact static_ricci_algebra (fun b=>orbD b σ z) (fun k b=>orbD b (u k) z)
    (fun k=>warpRatio σ u k z) (fun b c=>orbD b (orbD c σ) z)
    (fun k b c=>orbD b (orbD c (u k)) z) (D_second_comm hs 0 1) i j

end TruthMines.Results.KerrDeSitterUniqueness.StaticCircular
