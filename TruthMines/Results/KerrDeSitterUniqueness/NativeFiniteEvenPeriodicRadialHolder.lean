/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.FejerPolynomials
public import TruthMines.Core.Analysis.HolderSpaces.CompactSupportJets
public import TruthMines.Core.Analysis.HolderSpaces.RadialBounded
public import TruthMines.Core.Analysis.HolderSpaces.UniformJetLimit
import Mathlib.Tactic

/-! # Finite-order Hölder radial lifting through the axis

The analytic radial estimates are applied only to actual cosine
polynomials and their differences. Their Fejér approximations converge
in the uniform topology of every genuine jet. Consequently the radial
jets are Cauchy in the same topology, and the resulting actual radial
lift has a bounded big Hölder norm. No convergence in the big Hölder
norm, or analyticity of the finite-order data, is assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped NNReal ContDiff Topology BoundedContinuousFunction
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity.Schauder

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

variable {X:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [Nontrivial X]

omit [FiniteDimensional ℝ X] [Nontrivial X] in
private theorem cosinePolynomial_radial_analytic {f:ℝ×ℝ→ℝ}(hf:IsCosinePolynomial f):
    ContDiff ℝ ω (radialExtend f:X×ℝ→ℝ):=by
  apply hf.induction
  · intro a b
    change ContDiff ℝ ω (fun z:X×ℝ=>Real.cos ‖z.1‖^a*Real.cos z.2^b)
    exact ((contDiff_cos_norm.comp contDiff_fst).pow a).mul ((Real.contDiff_cos.comp contDiff_snd).pow b)
  · exact contDiff_const
  · intro f g hf hg
    exact hf.add hg
  · intro c f hf
    exact hf.const_smul c

/-- The actual radial lift of every finite-order even periodic Hölder
function is bounded Hölder of the same order and exponent. The
constant depends only on the order, exponent and radial space. -/
theorem exists_finiteEvenPeriodic_radial_bound (m:ℕ)(α:ℝ≥0)(hα:0<α)(hα₁:α≤1):
    ∃ C≥0,∀u:EvenPeriodic2 m α,
      ∃v:BoundedHolder (X×ℝ) ℝ m α,
        (v:X×ℝ→ℝ)=radialExtend (u:ℝ×ℝ→ℝ)∧‖v‖≤C*‖u‖:=by
  obtain ⟨C,hC,hLift⟩:=exists_radialBoundedHolder_bound (X:=X) (P:=ℝ) m α hα hα₁
  refine ⟨4*C,by positivity,?_⟩
  intro u
  let p:=fun n=>fejerPolynomial hα hα₁ n u
  have hp(n:ℕ):IsCosinePolynomial (p n:ℝ×ℝ→ℝ):=
    fejerPolynomial_mem hα hα₁ n u
  have hpω(n:ℕ):ContDiff ℝ ω (p n:ℝ×ℝ→ℝ):=(hp n).contDiff
  have hpR(n:ℕ):ContDiff ℝ ω (radialExtend (p n:ℝ×ℝ→ℝ):X×ℝ→ℝ):=
    cosinePolynomial_radial_analytic (hp n)
  have he(n:ℕ):∀z:ℝ×ℝ,p n (-z.1,z.2)=p n z:=fun z=>(p n).even_x z.1 z.2
  have hEach(n:ℕ):∃v:BoundedHolder (X×ℝ) ℝ m α,
      (v:X×ℝ→ℝ)=radialExtend (p n:ℝ×ℝ→ℝ)∧‖v‖≤C*‖p n‖:=
    hLift (p n).val (hpω n) ((hpR n).of_le (by simp)) (he n)
  choose v hv hnorm using hEach
  let D:ℝ≥0:=(4*C*‖u‖).toNNReal
  have hD:(D:ℝ)=4*C*‖u‖:=Real.coe_toNNReal _ (by positivity)
  have hbound(n:ℕ):‖v n‖≤(D:ℝ):=by
    rw [hD]
    exact (hnorm n).trans ((mul_le_mul_of_nonneg_left
      (fejerPolynomial_norm hα hα₁ n u) hC).trans_eq (by ring))
  have hCauchy(j:Fin (m+1)):CauchySeq (fun n=>(v n).val.1 j):=by
    have hP:CauchySeq (fun n=>(p n).val.val.1 j):=
      (fejerPolynomial_uniform_jets hα hα₁ u j).cauchySeq
    obtain ⟨K,hK,hTop⟩:=exists_radial_top_bound (X:=X) (P:=ℝ) j.val
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let δ:=ε/(K+1)
    have hδ:0<δ:=by dsimp [δ];positivity
    obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp hP δ hδ
    refine ⟨N,?_⟩
    intro a ha b hb
    let f:ℝ×ℝ→ℝ:=(p a:ℝ×ℝ→ℝ)-(p b:ℝ×ℝ→ℝ)
    have hf:ContDiff ℝ ω f:=(hpω a).sub (hpω b)
    have hR:(radialExtend f:X×ℝ→ℝ)=
        radialExtend (p a:ℝ×ℝ→ℝ)-radialExtend (p b:ℝ×ℝ→ℝ):=rfl
    have hfR:ContDiff ℝ ω (radialExtend f:X×ℝ→ℝ):=by
      rw [hR]
      exact (hpR a).sub (hpR b)
    have hEven(z:ℝ×ℝ):f (-z.1,z.2)=f z:=by
      change p a (-z.1,z.2)-p b (-z.1,z.2)=_
      rw [he a z,he b z]
      rfl
    have hj(z:ℝ×ℝ):‖iteratedFDeriv ℝ j.val f z‖≤δ:=by
      change ‖iteratedFDeriv ℝ j.val ((p a:ℝ×ℝ→ℝ)-(p b:ℝ×ℝ→ℝ)) z‖≤δ
      rw [iteratedFDeriv_sub_apply ((hpω a).of_le (show (j.val:ℕ∞ω)≤ω by simp)).contDiffAt
        ((hpω b).of_le (show (j.val:ℕ∞ω)≤ω by simp)).contDiffAt]
      change ‖iteratedFDeriv ℝ j.val ((p a).val:ℝ×ℝ→ℝ) z-
        iteratedFDeriv ℝ j.val ((p b).val:ℝ×ℝ→ℝ) z‖≤δ
      rw [(p a).val.iteratedFDeriv_eq_jet j,(p b).val.iteratedFDeriv_eq_jet j]
      exact (by
        have hdist:=BoundedContinuousFunction.dist_coe_le_dist
          (f:=(p a).val.val.1 j) (g:=(p b).val.val.1 j) z
        rw [dist_eq_norm] at hdist
        exact hdist.trans (hN a ha b hb).le)
    have H:=hTop hf (hfR.of_le (by simp)) hEven hδ.le hj
    have hJet:dist ((v a).val.1 j) ((v b).val.1 j)≤K*δ:=by
      apply (BoundedContinuousFunction.dist_le (mul_nonneg hK hδ.le)).mpr
      intro z
      rw [dist_eq_norm,←(v a).iteratedFDeriv_eq_jet,←(v b).iteratedFDeriv_eq_jet,hv a,hv b]
      have Hz:=H z
      rw [hR,iteratedFDeriv_sub_apply
        ((hpR a).of_le (show (j.val:ℕ∞ω)≤ω by simp)).contDiffAt
        ((hpR b).of_le (show (j.val:ℕ∞ω)≤ω by simp)).contDiffAt] at Hz
      exact Hz
    refine hJet.trans_lt ?_
    dsimp [δ]
    calc
      K*(ε/(K+1))<(K+1)*(ε/(K+1)):=
        mul_lt_mul_of_pos_right (by linarith) hδ
      _=ε:=by field_simp [show K+1≠0 by positivity]
  obtain ⟨w,hw,hlim⟩:=exists_of_cauchyJets v D hbound hCauchy
  refine ⟨w,funext fun z=>?_,by simpa only [hD] using hw⟩
  apply tendsto_nhds_unique (BoundedHolder.tendsto_eval_from_zeroJet (hlim 0) z)
  have H:=BoundedHolder.tendsto_eval_from_zeroJet (fejerPolynomial_uniform_jets hα hα₁ u 0) (‖z.1‖,z.2)
  exact H.congr' (Eventually.of_forall fun n=>(congrFun (hv n) z).symm)

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
