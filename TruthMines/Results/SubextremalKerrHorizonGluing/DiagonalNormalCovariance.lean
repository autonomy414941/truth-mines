module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ConstantMetricScale
public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrMassHomothety

/-!
# Ricci and its first transverse derivative under diagonal gauges

The actual four-dimensional tensor pullback transforms Ricci.
For a change of null coordinates affine in the transverse
coordinate, its first transverse derivative has the additional
normal scale factor. This is the covariance needed for the
affine neck and the later physical mass restoration.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Matrix Finset
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

theorem ricci_diagonal_pullback {Φ : Vec4→Vec4} {g h : Sym2Field4} {U V : Set Vec4}
    (hU : IsOpen U) (hV : IsOpen V) (hmap : MapsTo Φ U V)
    (hΦ : ContDiffOn ℝ 3 Φ U)
    (hg : ∀ i j,ContDiffOn ℝ 2 (fun z=>g z i j) V)
    (hsym : ∀ z∈V,(g z).IsSymm)
    (hG : ∀ z∈V,IsUnit (g z).det)
    (hP : EqOn h (pullbackSym2_4 Φ g) U)
    (d : Vec4→Fin 4→ℝ)
    (hD : ∀ z∈U,jacobianMat4 Φ z=Matrix.diagonal (d z))
    (hJ : ∀ z∈U,IsUnit (jacobianMat4 Φ z).det)
    {z : Vec4} (hz : z∈U) (i j : Fin 4) :
    ricci4 h z i j=d z i*d z j*ricci4 g (Φ z) i j := by
  rw [ricci4_congr_open hU hP hz,ricci4_pullback_on hU hV hmap hΦ hg hsym hz (hJ z hz) (hG _ (hmap hz)),
    hD z hz]
  simp [Matrix.diagonal,Matrix.diagonal_apply,ite_mul, mul_ite, Finset.sum_ite_eq',Finset.sum_ite_eq]
  ring

theorem normal_ricci_diagonal_pullback {Φ : Vec4→Vec4} {g h : Sym2Field4} {U V : Set Vec4}
    (hU : IsOpen U) (hV : IsOpen V) (hmap : MapsTo Φ U V)
    (hΦ : ContDiffOn ℝ 3 Φ U)
    (hg : ∀ i j,ContDiffOn ℝ 3 (fun z=>g z i j) V)
    (hh : ∀ i j,ContDiffOn ℝ 3 (fun z=>h z i j) U)
    (hsym : ∀ z∈V,(g z).IsSymm)
    (hG : ∀ z∈V,IsUnit (g z).det) (hH : ∀ z∈U,IsUnit (h z).det)
    (hP : EqOn h (pullbackSym2_4 Φ g) U)
    (d : Vec4→Fin 4→ℝ) (c : ℝ)
    (hD : ∀ z∈U,jacobianMat4 Φ z=Matrix.diagonal (d z))
    (hJ : ∀ z∈U,IsUnit (jacobianMat4 Φ z).det)
    {z : Vec4} (hz : z∈U)
    (hline : ∀ t : ℝ,Φ (z+t•basisVec4 0)=Φ z+(c*t)•basisVec4 0)
    (hdline : ∀ t : ℝ,d (z+t•basisVec4 0)=d z)
    (i j : Fin 4) :
    pderiv4 0 (fun w=>ricci4 h w i j) z=
      c*d z i*d z j*pderiv4 0 (fun w=>ricci4 g w i j) (Φ z) := by
  have hgd := (contDiffOn_ricci4_nat 1 hV hg (fun w hw=>(isUnit_iff_ne_zero.mp (hG w hw))) i j).contDiffAt
    (hV.mem_nhds (hmap hz))
  have hhd := (contDiffOn_ricci4_nat 1 hU hh (fun w hw=>(isUnit_iff_ne_zero.mp (hH w hw))) i j).contDiffAt
    (hU.mem_nhds hz)
  have ho : DifferentiableAt ℝ (fun w=>ricci4 g w i j) (Φ z) := hgd.differentiableAt (by norm_num)
  have hn : DifferentiableAt ℝ (fun w=>ricci4 h w i j) z := hhd.differentiableAt (by norm_num)
  have hP' (w : Vec4) (hw : w∈U) : ricci4 h w i j=d w i*d w j*ricci4 g (Φ w) i j :=
    ricci_diagonal_pullback hU hV hmap hΦ (fun i j=>(hg i j).of_le (by norm_num)) hsym hG hP d hD hJ hw i j
  have hlineCont : ContinuousAt (fun t : ℝ=>z+t•basisVec4 0) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have he : (fun t=>ricci4 h (z+t•basisVec4 0) i j)=ᶠ[𝓝 (0:ℝ)]
      (fun t=>d z i*d z j*ricci4 g (Φ z+(c*t)•basisVec4 0) i j) := by
    have hnear : ∀ᶠ t : ℝ in 𝓝 0,z+t•basisVec4 0∈U :=
      hlineCont.eventually (by simpa using hU.mem_nhds hz)
    filter_upwards [hnear] with t ht
    rw [hP' _ ht,hline,hdline]
  have hder := (pderiv4_hasDerivAt (f:=fun w=>ricci4 g w i j) ho 0)
  have hc : HasDerivAt (fun t : ℝ=>c*t) c 0 := by simpa using (hasDerivAt_id' (0:ℝ)).const_mul c
  have hder₀ : HasDerivAt (fun t=>ricci4 g (Φ z+t•basisVec4 0) i j)
      (pderiv4 0 (fun w=>ricci4 g w i j) (Φ z)) (c*0) := by simpa using hder
  have hder' := (hder₀.comp 0 hc).const_mul (d z i*d z j)
  apply pderiv4_eq_of_hasDerivAt hn
  apply (hder'.congr_of_eventuallyEq (by simpa [Function.comp_def] using he)).congr_deriv
  ring

end TruthMines.SubextremalKerrHorizonGluing
