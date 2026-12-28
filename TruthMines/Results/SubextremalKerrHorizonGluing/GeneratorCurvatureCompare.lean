module

public import TruthMines.Results.SubextremalKerrHorizonGluing.DiagonalNormalCovariance
public import TruthMines.Results.SubextremalKerrHorizonGluing.GeneratorReparameterization

/-!
# Local curvature comparison under actual generator reparametrisation

The ambient open domains are restricted only to where both metrics
are nonsingular. Ricci and its first normal derivative then inherit
the diagonal weights of the generator reparametrisation.
-/

@[expose] public section
noncomputable section

open Set Matrix
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing
open TruthMines.BlackHoleUniqueness

theorem generator_jet_curvature_compare {A B : DoubleNullJetData4} {lo hi l h : ℝ}
    {R : Set Vec4} {f df : ℝ→ℝ}
    (ho : IsOpen R) (hf : ContDiffOn ℝ 3 (generatorChange f) R)
    (hDer : ∀ w∈R,HasDerivAt f (df (w 1)) (w 1))
    (hDp : ∀ w∈R,0<df (w 1))
    (hA : JetDataContDiffOn4 3 lo hi A) (hB : JetDataContDiffOn4 3 l h B)
    (hΩA : ∀ w∈cylH4 lo hi,0<A.Ω₀ w) (hΩB : ∀ w∈cylH4 l h,0<B.Ω₀ w)
    (hP : EqOn (jetDoubleNullMetric4 A) (pullbackSym2_4 (generatorChange f) (jetDoubleNullMetric4 B)) R)
    {z : Vec4} (hz : z∈R) (hzA : z∈jetDoubleNullDomain4 lo hi A)
    (hzB : generatorChange f z∈jetDoubleNullDomain4 l h B) (i j : Fin 4) :
    let g := jetDoubleNullMetric4 B
    let K := jetDoubleNullMetric4 A
    let d : Fin 4→ℝ := ![1,df (z 1),1,1]
    ricci4 K z i j=d i*d j*ricci4 g (generatorChange f z) i j ∧
      pderiv4 0 (fun w=>ricci4 K w i j) z=
        d i*d j*pderiv4 0 (fun w=>ricci4 g w i j) (generatorChange f z) := by
  let Φ := generatorChange f
  let V := jetDoubleNullDomain4 l h B
  let U := (R∩Φ⁻¹' V)∩jetDoubleNullDomain4 lo hi A
  let d (w : Vec4) : Fin 4→ℝ := ![1,df (w 1),1,1]
  let g := jetDoubleNullMetric4 B
  let K := jetDoubleNullMetric4 A
  have hV := isOpen_jetDoubleNullDomain4 hB
  have hU : IsOpen U :=
    (hf.continuousOn.isOpen_inter_preimage ho hV).inter (isOpen_jetDoubleNullDomain4 hA)
  have hzU : z∈U := ⟨⟨hz,hzB⟩,hzA⟩
  have hMap : MapsTo Φ U V := fun _ hw=>hw.1.2
  have hΦ : ContDiffOn ℝ 3 Φ U := hf.mono (fun w hw=>hw.1.1)
  have hg (a b : Fin 4) : ContDiffOn ℝ 3 (fun w=>g w a b) V :=
    (contDiffOn_jetDoubleNullMetric4 hB a b).mono fun _ hw=>hw.1
  have hK (a b : Fin 4) : ContDiffOn ℝ 3 (fun w=>K w a b) U :=
    (contDiffOn_jetDoubleNullMetric4 hA a b).mono fun _ hw=>hw.2.1
  have hG (w : Vec4) (hw : w∈V) : IsUnit (g w).det :=
    isUnit_iff_ne_zero.mpr (det_jetDoubleNullMetric4_ne_zero hΩB hw)
  have hKdet (w : Vec4) (hw : w∈U) : IsUnit (K w).det :=
    isUnit_iff_ne_zero.mpr (det_jetDoubleNullMetric4_ne_zero hΩA hw.2)
  have hP' : EqOn K (pullbackSym2_4 Φ g) U := hP.mono (fun _ hw=>hw.1.1)
  have hD (w : Vec4) (hw : w∈U) : jacobianMat4 Φ w=Matrix.diagonal (d w) := by
    have hh := hDer w hw.1.1
    rw [jacobian_generatorChange hh.differentiableAt,hh.deriv]
    ext a b; fin_cases a <;> fin_cases b <;> simp [d,Matrix.diagonal]
  have hDet (w : Vec4) (hw : w∈U) : IsUnit (jacobianMat4 Φ w).det := by
    have hh := hDer w hw.1.1
    rw [det_generatorChange hh.differentiableAt,hh.deriv]
    exact isUnit_iff_ne_zero.mpr (hDp w hw.1.1).ne'
  have hSym (w : Vec4) (_ : w∈V) : (g w).IsSymm := isSymm_doubleNullMetric4 _ _ _ _ _ _ _
  have hline (t : ℝ) : Φ (z+t•basisVec4 0)=Φ z+(1*t)•basisVec4 0 := by
    ext a; fin_cases a <;> simp [Φ,basisVec4_apply]
  have hdline (t : ℝ) : d (z+t•basisVec4 0)=d z := by simp [d,basisVec4_apply]
  refine ⟨ricci_diagonal_pullback hU hV hMap hΦ (fun a b=>(hg a b).of_le (by norm_num))
    hSym hG hP' d hD hDet hzU i j,?_⟩
  have he := normal_ricci_diagonal_pullback hU hV hMap hΦ hg hK hSym hG hKdet hP' d 1
    hD hDet hzU hline hdline i j
  simpa only [one_mul] using he

end TruthMines.SubextremalKerrHorizonGluing
