/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteEvenPeriodicRadialHolder
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.DoubleRadialBound
import Mathlib.Tactic

/-! # Quantitative finite-order double radial lifting

The two actual one-radius top-jet estimates compose through the
product swap isometries on cosine polynomials. Fejér approximation
requires uniform convergence of finite jets, not convergence in
the big Hölder norm. The resulting double radial lift therefore
has the same finite derivative order and Hölder exponent.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped NNReal ContDiff Topology BoundedContinuousFunction
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity.Schauder

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private def doubleSwapIso (E F:Type*)[NormedAddCommGroup E][NormedSpace ℝ E]
    [NormedAddCommGroup F][NormedSpace ℝ F]:E×F≃ₗᵢ[ℝ]F×E where
  toLinearEquiv:=LinearEquiv.prodComm ℝ E F
  norm_map':=by intro z;simp [Prod.norm_def,max_comm]

variable {X Y:Type*}[NormedAddCommGroup X][InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X][Nontrivial X]
  [NormedAddCommGroup Y][InnerProductSpace ℝ Y][FiniteDimensional ℝ Y][Nontrivial Y]

private theorem exists_doubleRadial_top_bound (n:ℕ):
    ∃K≥0,∀{f:ℝ×ℝ→ℝ},IsCosinePolynomial f→∀{B:ℝ},0≤B→
      (∀z,‖iteratedFDeriv ℝ n f z‖≤B)→
      ∀z:X×Y,‖iteratedFDeriv ℝ n (doubleRadial f:X×Y→ℝ) z‖≤K*B:=by
  obtain ⟨A,hA,hX⟩:=exists_radial_top_bound (X:=X) (P:=Y) n
  obtain ⟨D,hD,hY⟩:=exists_radial_top_bound (X:=Y) (P:=ℝ) n
  refine ⟨A*D,by positivity,?_⟩
  intro f hf B hB htop
  let s:ℝ×ℝ→ℝ:=f∘doubleSwapIso ℝ ℝ
  let t:ℝ×Y→ℝ:=fun z=>f (z.1,‖z.2‖)
  have hs:ContDiff ℝ ω s:=hf.contDiff.comp (contDiff_snd.prodMk contDiff_fst)
  have ht:ContDiff ℝ ω t:=hf.singleRadial_contDiff
  have hSR:(radialExtend s:Y×ℝ→ℝ)=t∘doubleSwapIso Y ℝ:=rfl
  have hSRa:ContDiff ℝ ω (radialExtend s:Y×ℝ→ℝ):=by
    rw [hSR]
    exact ht.comp (contDiff_snd.prodMk contDiff_fst)
  have hse(z:ℝ×ℝ):s (-z.1,z.2)=s z:=hf.period_even.2.2.2 z.2 z.1
  have hSt(z:ℝ×ℝ):‖iteratedFDeriv ℝ n s z‖≤B:=by
    unfold s
    rw [(doubleSwapIso ℝ ℝ).norm_iteratedFDeriv_comp_right f z n]
    exact htop _
  have hYR:=hY hs (hSRa.of_le (by simp)) hse hB hSt
  have htR:(radialExtend t:X×Y→ℝ)=doubleRadial f:=rfl
  have htRa:ContDiff ℝ ω (radialExtend t:X×Y→ℝ):=by
    rw [htR]
    exact hf.doubleRadial_contDiff
  have hte(z:ℝ×Y):t (-z.1,z.2)=t z:=hf.period_even.2.2.1 z.1 ‖z.2‖
  have htEq:t=(radialExtend s:Y×ℝ→ℝ)∘doubleSwapIso ℝ Y:=rfl
  have htTop(z:ℝ×Y):‖iteratedFDeriv ℝ n t z‖≤D*B:=by
    rw [htEq,(doubleSwapIso ℝ Y).norm_iteratedFDeriv_comp_right (radialExtend s) z n]
    exact hYR _
  have H:=hX ht (htRa.of_le (by simp)) hte (mul_nonneg hD hB) htTop
  intro z
  rw [←htR]
  exact (H z).trans_eq (by ring)

/-- The actual double radial lift of a finite-order even periodic
bounded Hölder function, with uniform norm at the same order and
exponent. The two radial axes are included. -/
theorem exists_finiteEvenPeriodic_doubleRadial_bound (m:ℕ)(α:ℝ≥0)(hα:0<α)(hα₁:α≤1):
    ∃C≥0,∀u:EvenPeriodic2 m α,∃v:BoundedHolder (X×Y) ℝ m α,
      (v:X×Y→ℝ)=doubleRadial (u:ℝ×ℝ→ℝ)∧‖v‖≤C*‖u‖:=by
  obtain ⟨C,hC,hLift⟩:=exists_doubleRadial_bound (X:=X) (Y:=Y) m α hα hα₁
  refine ⟨4*C,by positivity,?_⟩
  intro u
  let p:=fun n=>fejerPolynomial hα hα₁ n u
  have hp(n:ℕ):IsCosinePolynomial (p n:ℝ×ℝ→ℝ):=fejerPolynomial_mem hα hα₁ n u
  have hpω(n:ℕ):ContDiff ℝ ω (p n:ℝ×ℝ→ℝ):=(hp n).contDiff
  have hpR(n:ℕ):ContDiff ℝ ω (doubleRadial (p n:ℝ×ℝ→ℝ):X×Y→ℝ):=(hp n).doubleRadial_contDiff
  have hEach(n:ℕ):∃v:BoundedHolder (X×Y) ℝ m α,
      (v:X×Y→ℝ)=doubleRadial (p n:ℝ×ℝ→ℝ)∧‖v‖≤C*‖p n‖:=
    hLift (p n).val (hp n)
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
    obtain ⟨K,hK,hTop⟩:=exists_doubleRadial_top_bound (X:=X) (Y:=Y) j.val
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let δ:=ε/(K+1)
    have hδ:0<δ:=by dsimp [δ];positivity
    obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp hP δ hδ
    refine ⟨N,?_⟩
    intro a ha b hb
    let f:ℝ×ℝ→ℝ:=(p a:ℝ×ℝ→ℝ)-(p b:ℝ×ℝ→ℝ)
    have hf:IsCosinePolynomial f:=cosinePolynomialSpace.sub_mem (hp a) (hp b)
    have hR:(doubleRadial f:X×Y→ℝ)=
        doubleRadial (p a:ℝ×ℝ→ℝ)-doubleRadial (p b:ℝ×ℝ→ℝ):=rfl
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
    have H:=hTop hf hδ.le hj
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
  have H:=BoundedHolder.tendsto_eval_from_zeroJet (fejerPolynomial_uniform_jets hα hα₁ u 0) (‖z.1‖,‖z.2‖)
  exact H.congr' (Eventually.of_forall fun n=>(congrFun (hv n) z).symm)

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
