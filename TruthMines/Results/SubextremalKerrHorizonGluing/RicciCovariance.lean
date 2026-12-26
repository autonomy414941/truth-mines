module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LinearizedRicci

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Metric Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing
open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! ### 4C-2a. Directional Derivative of `ricci4`, Pullback Covariance of `linRicci4`, and Planar/Killing Synthesis -/

/-- Componentwise addition of `DoubleNullJetData4`. -/
def addJetData4 (J₁ J₂ : DoubleNullJetData4) : DoubleNullJetData4 where
  Ω₀   z := J₁.Ω₀ z + J₂.Ω₀ z
  g22  z := J₁.g22 z + J₂.g22 z
  g23  z := J₁.g23 z + J₂.g23 z
  g33  z := J₁.g33 z + J₂.g33 z
  b12  z := J₁.b12 z + J₂.b12 z
  b13  z := J₁.b13 z + J₂.b13 z
  k22  z := J₁.k22 z + J₂.k22 z
  k23  z := J₁.k23 z + J₂.k23 z
  k33  z := J₁.k33 z + J₂.k33 z
  w1   z := J₁.w1 z + J₂.w1 z
  b22  z := J₁.b22 z + J₂.b22 z
  b23  z := J₁.b23 z + J₂.b23 z
  h22  z := J₁.h22 z + J₂.h22 z
  h23  z := J₁.h23 z + J₂.h23 z
  h33  z := J₁.h33 z + J₂.h33 z
  w2   z := J₁.w2 z + J₂.w2 z
  b32  z := J₁.b32 z + J₂.b32 z
  b33  z := J₁.b33 z + J₂.b33 z
  tau3 z := J₁.tau3 z + J₂.tau3 z

/-- Componentwise scalar multiplication of `DoubleNullJetData4`. -/
def smulJetData4 (c : ℝ) (J : DoubleNullJetData4) : DoubleNullJetData4 where
  Ω₀   z := c * J.Ω₀ z
  g22  z := c * J.g22 z
  g23  z := c * J.g23 z
  g33  z := c * J.g33 z
  b12  z := c * J.b12 z
  b13  z := c * J.b13 z
  k22  z := c * J.k22 z
  k23  z := c * J.k23 z
  k33  z := c * J.k33 z
  w1   z := c * J.w1 z
  b22  z := c * J.b22 z
  b23  z := c * J.b23 z
  h22  z := c * J.h22 z
  h23  z := c * J.h23 z
  h33  z := c * J.h33 z
  w2   z := c * J.w2 z
  b32  z := c * J.b32 z
  b33  z := c * J.b33 z
  tau3 z := c * J.tau3 z

lemma isSymm_linJetMetric4 (J₀ δJ : DoubleNullJetData4) (z : Vec4) :
    (linJetMetric4 J₀ δJ z).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma hasDerivAt_jetDoubleNullMetric4 (J₀ δJ : DoubleNullJetData4) (z : Vec4) (μ ν : Fin 4) :
    HasDerivAt (fun t : ℝ => jetDoubleNullMetric4 (addJetData4 J₀ (smulJetData4 t δJ)) z μ ν)
      (linJetMetric4 J₀ δJ z μ ν) 0 := by
  let p := projH4 z
  let u := z 0
  let w0 := u * J₀.w1 p + (1 / 2 : ℝ) * u ^ 2 * J₀.w2 p
  let dw := u * δJ.w1 p + (1 / 2 : ℝ) * u ^ 2 * δJ.w2 p
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (w0 + id t * dw))
      (Real.exp w0 * dw) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => w0 + id t * dw) dw 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const dw).const_add w0 |>.congr_deriv (by ring)
    exact (hlin.exp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
      |>.congr_deriv (by simp [w0, dw])
  have hΩ : HasDerivAt
      (fun t : ℝ => jetOmega4 (addJetData4 J₀ (smulJetData4 t δJ)) z)
      (δJ.Ω₀ p * Real.exp w0 + J₀.Ω₀ p * Real.exp w0 * dw) 0 := by
    have hfn : (fun t : ℝ => jetOmega4 (addJetData4 J₀ (smulJetData4 t δJ)) z) =
        fun t : ℝ => (J₀.Ω₀ p + id t * δJ.Ω₀ p) * Real.exp (w0 + id t * dw) := by
      ext t; dsimp [jetOmega4, addJetData4, smulJetData4, p, u, w0, dw, id]; ring_nf
    rw [hfn]
    have h1 : HasDerivAt (fun t : ℝ => J₀.Ω₀ p + id t * δJ.Ω₀ p) (δJ.Ω₀ p) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (δJ.Ω₀ p)).const_add (J₀.Ω₀ p)).congr_deriv (by ring)
    exact (h1.mul hexp).congr_deriv (by simp [id]; ring)
  have hdom : HasDerivAt
      (fun t : ℝ => -2 * (jetOmega4 (addJetData4 J₀ (smulJetData4 t δJ)) z) ^ 2)
      (-4 * (J₀.Ω₀ p * Real.exp w0) *
        (δJ.Ω₀ p * Real.exp w0 + J₀.Ω₀ p * Real.exp w0 * dw)) 0 := by
    have h0 : jetOmega4 (addJetData4 J₀ (smulJetData4 0 δJ)) z = J₀.Ω₀ p * Real.exp w0 := by
      dsimp [jetOmega4, addJetData4, smulJetData4, p, u, w0]; ring_nf
    exact ((hΩ.pow 2).const_mul (-2 : ℝ)).congr_deriv (by rw [h0]; ring)
  have hb2 : HasDerivAt (fun t : ℝ => jetBeta2 (addJetData4 J₀ (smulJetData4 t δJ)) z)
      (jetBeta2 δJ z) 0 := by
    have hfn : (fun t : ℝ => jetBeta2 (addJetData4 J₀ (smulJetData4 t δJ)) z) =
        fun t : ℝ => jetBeta2 J₀ z + id t * jetBeta2 δJ z := by
      ext t; dsimp [jetBeta2, addJetData4, smulJetData4, id]; ring
    rw [hfn]
    exact (((hasDerivAt_id (0 : ℝ)).mul_const (jetBeta2 δJ z)).const_add _).congr_deriv (by ring)
  have hb3 : HasDerivAt (fun t : ℝ => jetBeta3 (addJetData4 J₀ (smulJetData4 t δJ)) z)
      (jetBeta3 δJ z) 0 := by
    have hfn : (fun t : ℝ => jetBeta3 (addJetData4 J₀ (smulJetData4 t δJ)) z) =
        fun t : ℝ => jetBeta3 J₀ z + id t * jetBeta3 δJ z := by
      ext t; dsimp [jetBeta3, addJetData4, smulJetData4, id]; ring
    rw [hfn]
    exact (((hasDerivAt_id (0 : ℝ)).mul_const (jetBeta3 δJ z)).const_add _).congr_deriv (by ring)
  let dg22 := δJ.g22 p + u * δJ.k22 p + (1 / 2 : ℝ) * u ^ 2 * δJ.h22 p +
    (1 / 12 : ℝ) * u ^ 3 * (δJ.tau3 p * J₀.g22 p + J₀.tau3 p * δJ.g22 p)
  let dg23 := δJ.g23 p + u * δJ.k23 p + (1 / 2 : ℝ) * u ^ 2 * δJ.h23 p +
    (1 / 12 : ℝ) * u ^ 3 * (δJ.tau3 p * J₀.g23 p + J₀.tau3 p * δJ.g23 p)
  let dg33 := δJ.g33 p + u * δJ.k33 p + (1 / 2 : ℝ) * u ^ 2 * δJ.h33 p +
    (1 / 12 : ℝ) * u ^ 3 * (δJ.tau3 p * J₀.g33 p + J₀.tau3 p * δJ.g33 p)
  have hg22 : HasDerivAt (fun t : ℝ => jetGamma22 (addJetData4 J₀ (smulJetData4 t δJ)) z) dg22 0 := by
    have hfn : (fun t : ℝ => jetGamma22 (addJetData4 J₀ (smulJetData4 t δJ)) z) =
        fun t : ℝ => jetGamma22 J₀ z + id t * dg22 +
          (id t) ^ 2 * ((1 / 12 : ℝ) * u ^ 3 * δJ.tau3 p * δJ.g22 p) := by
      ext t; dsimp [jetGamma22, addJetData4, smulJetData4, p, u, dg22, id]; ring
    rw [hfn]
    exact ((((hasDerivAt_id (0 : ℝ)).mul_const dg22).const_add (jetGamma22 J₀ z)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const _)).congr_deriv (by simp [id])
  have hg23 : HasDerivAt (fun t : ℝ => jetGamma23 (addJetData4 J₀ (smulJetData4 t δJ)) z) dg23 0 := by
    have hfn : (fun t : ℝ => jetGamma23 (addJetData4 J₀ (smulJetData4 t δJ)) z) =
        fun t : ℝ => jetGamma23 J₀ z + id t * dg23 +
          (id t) ^ 2 * ((1 / 12 : ℝ) * u ^ 3 * δJ.tau3 p * δJ.g23 p) := by
      ext t; dsimp [jetGamma23, addJetData4, smulJetData4, p, u, dg23, id]; ring
    rw [hfn]
    exact ((((hasDerivAt_id (0 : ℝ)).mul_const dg23).const_add (jetGamma23 J₀ z)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const _)).congr_deriv (by simp [id])
  have hg33 : HasDerivAt (fun t : ℝ => jetGamma33 (addJetData4 J₀ (smulJetData4 t δJ)) z) dg33 0 := by
    have hfn : (fun t : ℝ => jetGamma33 (addJetData4 J₀ (smulJetData4 t δJ)) z) =
        fun t : ℝ => jetGamma33 J₀ z + id t * dg33 +
          (id t) ^ 2 * ((1 / 12 : ℝ) * u ^ 3 * δJ.tau3 p * δJ.g33 p) := by
      ext t; dsimp [jetGamma33, addJetData4, smulJetData4, p, u, dg33, id]; ring
    rw [hfn]
    exact ((((hasDerivAt_id (0 : ℝ)).mul_const dg33).const_add (jetGamma23 J₀ z) |> fun _ =>
      (((hasDerivAt_id (0 : ℝ)).mul_const dg33).const_add (jetGamma33 J₀ z))).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const _)).congr_deriv (by simp [id])
  have hb2_0 : jetBeta2 (addJetData4 J₀ (smulJetData4 (0 : ℝ) δJ)) z = jetBeta2 J₀ z := by
    dsimp [jetBeta2, addJetData4, smulJetData4]; ring
  have hb3_0 : jetBeta3 (addJetData4 J₀ (smulJetData4 (0 : ℝ) δJ)) z = jetBeta3 J₀ z := by
    dsimp [jetBeta3, addJetData4, smulJetData4]; ring
  have hg22_0 : jetGamma22 (addJetData4 J₀ (smulJetData4 (0 : ℝ) δJ)) z = jetGamma22 J₀ z := by
    dsimp [jetGamma22, addJetData4, smulJetData4]; ring
  have hg23_0 : jetGamma23 (addJetData4 J₀ (smulJetData4 (0 : ℝ) δJ)) z = jetGamma23 J₀ z := by
    dsimp [jetGamma23, addJetData4, smulJetData4]; ring
  have hg33_0 : jetGamma33 (addJetData4 J₀ (smulJetData4 (0 : ℝ) δJ)) z = jetGamma33 J₀ z := by
    dsimp [jetGamma33, addJetData4, smulJetData4]; ring
  have hds2 : HasDerivAt
      (fun t : ℝ => -(jetGamma22 (addJetData4 J₀ (smulJetData4 t δJ)) z *
          jetBeta2 (addJetData4 J₀ (smulJetData4 t δJ)) z +
        jetGamma23 (addJetData4 J₀ (smulJetData4 t δJ)) z *
          jetBeta3 (addJetData4 J₀ (smulJetData4 t δJ)) z))
      (-(dg22 * jetBeta2 J₀ z + jetGamma22 J₀ z * jetBeta2 δJ z +
         dg23 * jetBeta3 J₀ z + jetGamma23 J₀ z * jetBeta3 δJ z)) 0 :=
    ((hg22.mul hb2).add (hg23.mul hb3)).neg.congr_deriv (by
      rw [hb2_0, hb3_0, hg22_0, hg23_0]; ring)
  have hds3 : HasDerivAt
      (fun t : ℝ => -(jetGamma23 (addJetData4 J₀ (smulJetData4 t δJ)) z *
          jetBeta2 (addJetData4 J₀ (smulJetData4 t δJ)) z +
        jetGamma33 (addJetData4 J₀ (smulJetData4 t δJ)) z *
          jetBeta3 (addJetData4 J₀ (smulJetData4 t δJ)) z))
      (-(dg23 * jetBeta2 J₀ z + jetGamma23 J₀ z * jetBeta2 δJ z +
         dg33 * jetBeta3 J₀ z + jetGamma33 J₀ z * jetBeta3 δJ z)) 0 :=
    ((hg23.mul hb2).add (hg33.mul hb3)).neg.congr_deriv (by
      rw [hb2_0, hb3_0, hg23_0, hg33_0]; ring)
  have hdg11 : HasDerivAt
      (fun t : ℝ => jetGamma22 (addJetData4 J₀ (smulJetData4 t δJ)) z *
          (jetBeta2 (addJetData4 J₀ (smulJetData4 t δJ)) z) ^ 2 +
        2 * jetGamma23 (addJetData4 J₀ (smulJetData4 t δJ)) z *
          jetBeta2 (addJetData4 J₀ (smulJetData4 t δJ)) z *
          jetBeta3 (addJetData4 J₀ (smulJetData4 t δJ)) z +
        jetGamma33 (addJetData4 J₀ (smulJetData4 t δJ)) z *
          (jetBeta3 (addJetData4 J₀ (smulJetData4 t δJ)) z) ^ 2)
      (dg22 * (jetBeta2 J₀ z) ^ 2 + 2 * jetGamma22 J₀ z * jetBeta2 J₀ z * jetBeta2 δJ z +
       2 * dg23 * jetBeta2 J₀ z * jetBeta3 J₀ z +
       2 * jetGamma23 J₀ z * jetBeta2 δJ z * jetBeta3 J₀ z +
       2 * jetGamma23 J₀ z * jetBeta2 J₀ z * jetBeta3 δJ z +
       dg33 * (jetBeta3 J₀ z) ^ 2 + 2 * jetGamma33 J₀ z * jetBeta3 J₀ z * jetBeta3 δJ z) 0 :=
    (((hg22.mul (hb2.pow 2)).add
      (((hg23.const_mul 2).mul hb2).mul hb3)).add
      (hg33.mul (hb3.pow 2))).congr_deriv (by
        simp only [Pi.pow_apply, Pi.mul_apply]
        rw [hb2_0, hb3_0, hg22_0, hg23_0, hg33_0]; ring)
  dsimp [p, u, w0, dw, dg22, dg23, dg33] at hdom hdg11 hds2 hds3 hg22 hg23 hg33
  fin_cases μ <;> fin_cases ν <;>
    simp only [jetDoubleNullMetric4, doubleNullMetric4, linJetMetric4,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  all_goals
    first
    | exact hasDerivAt_const 0 0
    | exact hdom
    | exact hdg11
    | exact hds2
    | exact hds3
    | exact hg22
    | exact hg23
    | exact hg33

lemma pullback_stereoTransition4_linJetMetric4_eq (J_S δJ_S : DoubleNullJetData4)
    {z : Vec4} (hz : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0) :
    pullbackSym2_4 stereoTransition4 (linJetMetric4 J_S δJ_S) z =
      linJetMetric4 (stereoPullbackJetData4 J_S) (stereoPullbackJetData4 δJ_S) z := by
  have haff : ∀ t : ℝ,
      stereoPullbackJetData4 (addJetData4 J_S (smulJetData4 t δJ_S)) =
      addJetData4 (stereoPullbackJetData4 J_S) (smulJetData4 t (stereoPullbackJetData4 δJ_S)) := by
    intro t
    cases J_S; cases δJ_S
    dsimp only [stereoPullbackJetData4, addJetData4, smulJetData4]
    congr 1 <;> (ext w; dsimp [stereoPullSym22, stereoPullSym23, stereoPullSym33,
      stereoPullVec2, stereoPullVec3]; ring)
  ext a b
  have hlhs : HasDerivAt
      (fun t : ℝ => pullbackSym2_4 stereoTransition4
        (jetDoubleNullMetric4 (addJetData4 J_S (smulJetData4 t δJ_S))) z a b)
      (pullbackSym2_4 stereoTransition4 (linJetMetric4 J_S δJ_S) z a b) 0 := by
    have hfn : (fun t : ℝ => pullbackSym2_4 stereoTransition4
        (jetDoubleNullMetric4 (addJetData4 J_S (smulJetData4 t δJ_S))) z a b) =
        fun t : ℝ => ∑ μ : Fin 4, ∑ ν : Fin 4,
          jetDoubleNullMetric4 (addJetData4 J_S (smulJetData4 t δJ_S))
            (stereoTransition4 z) μ ν *
            (jacobianMat4 stereoTransition4 z μ a * jacobianMat4 stereoTransition4 z ν b) := by
      ext t; rw [pullbackSym2_4_apply]; refine Finset.sum_congr rfl fun μ _ =>
        Finset.sum_congr rfl fun ν _ => by unfold jacobianMat4; ring
    rw [hfn]
    refine (HasDerivAt.fun_sum fun μ _ => HasDerivAt.fun_sum fun ν _ =>
      (hasDerivAt_jetDoubleNullMetric4 J_S δJ_S (stereoTransition4 z) μ ν).mul_const _).congr_deriv ?_
    rw [pullbackSym2_4_apply]; refine Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun ν _ => by unfold jacobianMat4; ring
  have hrhs : HasDerivAt
      (fun t : ℝ => jetDoubleNullMetric4
        (addJetData4 (stereoPullbackJetData4 J_S)
          (smulJetData4 t (stereoPullbackJetData4 δJ_S))) z a b)
      (linJetMetric4 (stereoPullbackJetData4 J_S) (stereoPullbackJetData4 δJ_S) z a b) 0 :=
    hasDerivAt_jetDoubleNullMetric4 _ _ z a b
  have heq : (fun t : ℝ => pullbackSym2_4 stereoTransition4
        (jetDoubleNullMetric4 (addJetData4 J_S (smulJetData4 t δJ_S))) z a b) =
      (fun t : ℝ => jetDoubleNullMetric4
        (addJetData4 (stereoPullbackJetData4 J_S)
          (smulJetData4 t (stereoPullbackJetData4 δJ_S))) z a b) := by
    ext t
    rw [pullback_stereoTransition4_jetDoubleNullMetric4_eq _ hz, haff t]
  rw [heq] at hlhs
  exact hlhs.unique hrhs

lemma pullback_halfTurnPolar4_linJetMetric4_eq (J δJ : DoubleNullJetData4) (z : Vec4) :
    pullbackSym2_4 halfTurnPolar4 (linJetMetric4 J δJ) z =
      linJetMetric4 (halfTurnJetData4 J) (halfTurnJetData4 δJ) z := by
  have haff : ∀ t : ℝ,
      halfTurnJetData4 (addJetData4 J (smulJetData4 t δJ)) =
      addJetData4 (halfTurnJetData4 J) (smulJetData4 t (halfTurnJetData4 δJ)) := by
    intro t
    cases J; cases δJ
    dsimp only [halfTurnJetData4, addJetData4, smulJetData4]
    congr 1 <;> (ext w; ring)
  ext a b
  have hlhs : HasDerivAt
      (fun t : ℝ => pullbackSym2_4 halfTurnPolar4
        (jetDoubleNullMetric4 (addJetData4 J (smulJetData4 t δJ))) z a b)
      (pullbackSym2_4 halfTurnPolar4 (linJetMetric4 J δJ) z a b) 0 := by
    have hfn : (fun t : ℝ => pullbackSym2_4 halfTurnPolar4
        (jetDoubleNullMetric4 (addJetData4 J (smulJetData4 t δJ))) z a b) =
        fun t : ℝ => ∑ μ : Fin 4, ∑ ν : Fin 4,
          jetDoubleNullMetric4 (addJetData4 J (smulJetData4 t δJ))
            (halfTurnPolar4 z) μ ν *
            (jacobianMat4 halfTurnPolar4 z μ a * jacobianMat4 halfTurnPolar4 z ν b) := by
      ext t; rw [pullbackSym2_4_apply]; refine Finset.sum_congr rfl fun μ _ =>
        Finset.sum_congr rfl fun ν _ => by unfold jacobianMat4; ring
    rw [hfn]
    refine (HasDerivAt.fun_sum fun μ _ => HasDerivAt.fun_sum fun ν _ =>
      (hasDerivAt_jetDoubleNullMetric4 J δJ (halfTurnPolar4 z) μ ν).mul_const _).congr_deriv ?_
    rw [pullbackSym2_4_apply]; refine Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun ν _ => by unfold jacobianMat4; ring
  have hrhs := hasDerivAt_jetDoubleNullMetric4 (halfTurnJetData4 J) (halfTurnJetData4 δJ) z a b
  have heq : (fun t : ℝ => pullbackSym2_4 halfTurnPolar4
        (jetDoubleNullMetric4 (addJetData4 J (smulJetData4 t δJ))) z a b) =
      (fun t : ℝ => jetDoubleNullMetric4
        (addJetData4 (halfTurnJetData4 J) (smulJetData4 t (halfTurnJetData4 δJ))) z a b) := by
    ext t
    rw [pullback_halfTurnPolar4_jetDoubleNullMetric4_eq, haff t]
  rw [heq] at hlhs
  exact hlhs.unique hrhs

/-- Schwarz commutation between `d/dt|_{t=0}` and `pderiv4 μ` for any `C^2` function on an open
subset `W ⊆ ℝ × Vec4`. -/
lemma hasDerivAt_pderiv4_comm {W : Set (ℝ × Vec4)} (hW : IsOpen W)
    {F : ℝ × Vec4 → ℝ} (hF : ContDiffOn ℝ 2 F W)
    {f₁ : Vec4 → ℝ} {x : Vec4} (hx : ((0 : ℝ), x) ∈ W)
    (hf₁ : ∀ᶠ z in 𝓝 x, HasDerivAt (fun t : ℝ => F (t, z)) (f₁ z) 0) (μ : Fin 4) :
    DifferentiableAt ℝ f₁ x ∧
    HasDerivAt (fun t : ℝ => pderiv4 μ (fun z => F (t, z)) x) (pderiv4 μ f₁ x) 0 := by
  let dt : ℝ × Vec4 := (1, 0)
  let dμ : ℝ × Vec4 := (0, basisVec4 μ)
  let ev_t : ((ℝ × Vec4) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ dt
  let ev_μ : ((ℝ × Vec4) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ dμ
  have hca : ContDiffAt ℝ 2 F (0, x) := hF.contDiffAt (hW.mem_nhds hx)
  have hdf : DifferentiableAt ℝ (fderiv ℝ F) (0, x) :=
    (hca.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt one_ne_zero
  have hsym := (hca.isSymmSndFDerivAt (by simp)).eq dt dμ
  have h0z_nhds : ∀ᶠ z in 𝓝 x, ((0 : ℝ), z) ∈ W :=
    ((continuous_const.prodMk continuous_id).continuousAt (x := x)).preimage_mem_nhds
      (hW.mem_nhds hx)
  have hf₁_ev : f₁ =ᶠ[𝓝 x] fun z => ev_t (fderiv ℝ F (0, z)) := by
    filter_upwards [hf₁, h0z_nhds] with z hz hmem
    have hdF : DifferentiableAt ℝ F (0, z) :=
      (hF.contDiffAt (hW.mem_nhds hmem)).differentiableAt (by decide)
    have hline : HasDerivAt (fun t : ℝ => (t, z)) dt 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 z)
    have hcomp : HasDerivAt (fun t : ℝ => F (t, z)) (fderiv ℝ F (0, z) dt) 0 :=
      hdF.hasFDerivAt.comp_hasDerivAt 0 hline
    exact hz.unique hcomp
  have hemb_x : HasFDerivAt (fun z : Vec4 => ((0 : ℝ), z))
      ((0 : Vec4 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec4)) x :=
    (hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x)
  have hf₁_fderiv : HasFDerivAt (fun z : Vec4 => ev_t (fderiv ℝ F (0, z)))
      (ev_t.comp ((fderiv ℝ (fderiv ℝ F) (0, x)).comp
        ((0 : Vec4 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec4)))) x :=
    ev_t.hasFDerivAt.comp x (hdf.hasFDerivAt.comp x hemb_x)
  have hdf₁ : DifferentiableAt ℝ f₁ x :=
    hf₁_fderiv.differentiableAt.congr_of_eventuallyEq hf₁_ev
  have hp_f₁ : pderiv4 μ f₁ x = fderiv ℝ (fderiv ℝ F) (0, x) dμ dt := by
    rw [pderiv4_eq_of_eventuallyEq hf₁_ev μ]
    unfold pderiv4
    rw [hf₁_fderiv.fderiv]
    rfl
  have htx_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), (t, x) ∈ W :=
    ((continuous_id.prodMk continuous_const).continuousAt (x := (0 : ℝ))).preimage_mem_nhds
      (hW.mem_nhds hx)
  have hp_ev : (fun t : ℝ => pderiv4 μ (fun z => F (t, z)) x) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => ev_μ (fderiv ℝ F (t, x)) := by
    filter_upwards [htx_nhds] with t hmem
    have hdF : DifferentiableAt ℝ F (t, x) :=
      (hF.contDiffAt (hW.mem_nhds hmem)).differentiableAt (by decide)
    have hemb_t : HasFDerivAt (fun z : Vec4 => (t, z))
        ((0 : Vec4 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec4)) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have hc : HasFDerivAt (fun z : Vec4 => F (t, z))
        ((fderiv ℝ F (t, x)).comp
          ((0 : Vec4 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec4))) x :=
      hdF.hasFDerivAt.comp x hemb_t
    change fderiv ℝ (fun z => F (t, z)) x (basisVec4 μ) = fderiv ℝ F (t, x) dμ
    rw [hc.fderiv]; rfl
  have hline_t : HasDerivAt (fun t : ℝ => (t, x)) dt 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 x)
  have ht_comp := (ev_μ.hasFDerivAt.comp (0, x) hdf.hasFDerivAt).comp_hasDerivAt 0 hline_t
  rw [hp_f₁, ← hsym]
  exact ⟨hdf₁, ht_comp.congr_of_eventuallyEq hp_ev⟩

lemma contDiffOn_prod_pderiv4 {n : ℕ} (μ : Fin 4) {W : Set (ℝ × Vec4)} (hW : IsOpen W)
    {F : ℝ × Vec4 → ℝ}
    (hF : ContDiffOn ℝ (((n + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) F W) :
    ContDiffOn ℝ ((n : ℕ∞) : WithTop ℕ∞)
      (fun q : ℝ × Vec4 => pderiv4 μ (fun z => F (q.1, z)) q.2) W := by
  let dir : ℝ × Vec4 := (0, basisVec4 μ)
  have heq : EqOn (fun q : ℝ × Vec4 => pderiv4 μ (fun z => F (q.1, z)) q.2)
      (⇑(ContinuousLinearMap.apply ℝ ℝ dir) ∘ fderiv ℝ F) W := by
    rintro ⟨t, z⟩ htz
    have hd : DifferentiableAt ℝ F (t, z) :=
      (hF.contDiffAt (hW.mem_nhds htz)).differentiableAt (by norm_cast)
    have hemb : HasFDerivAt (fun w : Vec4 => (t, w))
        ((0 : Vec4 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec4)) z :=
      (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
    have hcomp := hd.hasFDerivAt.comp z hemb
    change fderiv ℝ (F ∘ Prod.mk t) z (basisVec4 μ) = fderiv ℝ F (t, z) dir
    rw [hcomp.fderiv]; rfl
  refine ContDiffOn.congr ?_ heq
  intro q hq
  have hca := hF.contDiffAt (hW.mem_nhds hq)
  have hdf : ContDiffAt ℝ ((n : ℕ∞) : WithTop ℕ∞) (fderiv ℝ F) q :=
    hca.fderiv_right (m := (n : ℕ)) (by norm_cast)
  exact (((ContinuousLinearMap.apply ℝ ℝ dir).contDiff
    (n := ((n : ℕ∞) : WithTop ℕ∞))).contDiffAt.comp q hdf).contDiffWithinAt

/-- Directional derivative of `ricci4` and `pderiv4 α (ricci4)` along `t ↦ g₀ + t • g₁` at `t = 0`. -/
theorem hasDerivAt_ricci4_and_pderiv4 {U : Set Vec4} (hU : IsOpen U)
    {g₀ g₁ : Sym2Field4}
    (hg₀ : ∀ a b : Fin 4, ContDiffOn ℝ 4 (fun z => g₀ z a b) U)
    (hg₁ : ∀ a b : Fin 4, ContDiffOn ℝ 4 (fun z => g₁ z a b) U)
    (hdet₀ : ∀ z ∈ U, (g₀ z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (μ ν : Fin 4) :
    HasDerivAt (fun t : ℝ => ricci4 (fun z => g₀ z + t • g₁ z) x μ ν)
      (linRicci4 g₀ g₁ x μ ν) 0 ∧
    (∀ α : Fin 4,
      HasDerivAt
        (fun t : ℝ => pderiv4 α (fun z => ricci4 (fun w => g₀ w + t • g₁ w) z μ ν) x)
        (pderiv4 α (fun z => linRicci4 g₀ g₁ z μ ν) x) 0) := by
  let gt : ℝ → Sym2Field4 := fun t z => g₀ z + t • g₁ z
  let V : Set (ℝ × Vec4) := Set.univ ×ˢ U
  have hV_open : IsOpen V := isOpen_univ.prod hU
  have hgt_V : ∀ a b : Fin 4, ContDiffOn ℝ 4 (fun q : ℝ × Vec4 => gt q.1 q.2 a b) V :=
    fun a b =>
      ((hg₀ a b).comp contDiff_snd.contDiffOn fun _ hq => hq.2).add
        (contDiff_fst.contDiffOn.mul ((hg₁ a b).comp contDiff_snd.contDiffOn fun _ hq => hq.2))
  have hdet_cd_fn : ∀ (W : Set (ℝ × Vec4)) (n : WithTop ℕ∞) (M : ℝ × Vec4 → Matrix (Fin 4) (Fin 4) ℝ),
      (∀ a b : Fin 4, ContDiffOn ℝ n (fun q => M q a b) W) →
      ContDiffOn ℝ n (fun q => (M q).det) W := by
    intro W n M hM
    have hfn : (fun q => (M q).det) =
        fun q => ∑ σ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign σ : ℝ) * (M q (σ 0) 0 * M q (σ 1) 1 * M q (σ 2) 2 * M q (σ 3) 3) := by
      ext q; rw [Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp [Fin.prod_univ_four, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
    rw [hfn]
    exact ContDiffOn.sum fun σ _ =>
      contDiffOn_const.mul ((((hM (σ 0) 0).mul (hM (σ 1) 1)).mul (hM (σ 2) 2)).mul (hM (σ 3) 3))
  let W : Set (ℝ × Vec4) := {q ∈ V | (gt q.1 q.2).det ≠ 0}
  have hW_open : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    rintro q ⟨hqV, hqdet⟩
    have hcont := (hdet_cd_fn V 4 (fun r => gt r.1 r.2) hgt_V).continuousOn.continuousAt
      (hV_open.mem_nhds hqV)
    exact Filter.inter_mem (hV_open.mem_nhds hqV)
      (hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hqdet))
  have h0_mem_W : ∀ z ∈ U, ((0 : ℝ), z) ∈ W := fun z hz =>
    ⟨⟨ trivial, hz ⟩, by simpa [gt] using hdet₀ z hz⟩
  have hgt_W : ∀ a b : Fin 4, ContDiffOn ℝ 4 (fun q : ℝ × Vec4 => gt q.1 q.2 a b) W :=
    fun a b => (hgt_V a b).mono fun _ hq => hq.1
  have hinv_W : ∀ i j : Fin 4, ContDiffOn ℝ 4 (fun q : ℝ × Vec4 => (gt q.1 q.2)⁻¹ i j) W := by
    intro i j
    have heq : (fun q : ℝ × Vec4 => (gt q.1 q.2)⁻¹ i j) =
        fun q => ((gt q.1 q.2).det)⁻¹ * ((gt q.1 q.2).updateRow j (Pi.single i 1)).det := by
      ext q; simp [Matrix.inv_def, Matrix.adjugate_apply]
    rw [heq]
    have hd1 := hdet_cd_fn W 4 (fun q => gt q.1 q.2) hgt_W
    have hd2 : ContDiffOn ℝ 4
        (fun q : ℝ × Vec4 => ((gt q.1 q.2).updateRow j (Pi.single i 1)).det) W := by
      refine hdet_cd_fn W 4 _ fun a b => ?_
      by_cases ha : a = j
      · subst ha; simp only [Matrix.updateRow_self]; exact contDiffOn_const
      · simp only [Matrix.updateRow_ne ha]; exact hgt_W a b
    exact (hd1.inv fun _ hq => hq.2).mul hd2
  have h4 : (4 : WithTop ℕ∞) = (((3 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := rfl
  have h3 : (3 : WithTop ℕ∞) = (((2 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := rfl
  have h3_cast : (((3 : ℕ) : ℕ∞) : WithTop ℕ∞) = (3 : WithTop ℕ∞) := rfl
  have h2_cast : (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) = (2 : WithTop ℕ∞) := rfl
  have hB_W : ∀ ρ a b : Fin 4,
      ContDiffOn ℝ 3 (fun q : ℝ × Vec4 => christoffelB4 (gt q.1) q.2 ρ a b) W := by
    intro ρ a b
    unfold christoffelB4
    exact h3_cast ▸
      (((contDiffOn_prod_pderiv4 (n := 3) a hW_open (h4 ▸ hgt_W b ρ)).add
        (contDiffOn_prod_pderiv4 (n := 3) b hW_open (h4 ▸ hgt_W a ρ))).sub
        (contDiffOn_prod_pderiv4 (n := 3) ρ hW_open (h4 ▸ hgt_W a b)))
  have hGam_W : ∀ σ a b : Fin 4,
      ContDiffOn ℝ 3 (fun q : ℝ × Vec4 => christoffel4 (gt q.1) q.2 σ a b) W := by
    intro σ a b
    unfold christoffel4
    exact contDiffOn_const.mul (ContDiffOn.sum fun ρ _ =>
      (((hinv_W σ ρ).of_le (by norm_num)).mul (hB_W ρ a b)))
  have hRiem_W : ∀ σ ρ a b : Fin 4,
      ContDiffOn ℝ 2 (fun q : ℝ × Vec4 => riemann4 (gt q.1) q.2 σ ρ a b) W := by
    intro σ ρ a b
    unfold riemann4
    exact (h2_cast ▸ ((contDiffOn_prod_pderiv4 (n := 2) a hW_open (h3 ▸ hGam_W σ b ρ)).sub
        (contDiffOn_prod_pderiv4 (n := 2) b hW_open (h3 ▸ hGam_W σ a ρ)))).add
        (ContDiffOn.sum fun lam _ =>
          (((hGam_W σ a lam).of_le (by norm_num)).mul ((hGam_W lam b ρ).of_le (by norm_num))).sub
            (((hGam_W σ b lam).of_le (by norm_num)).mul ((hGam_W lam a ρ).of_le (by norm_num))))
  have hRic_W : ∀ a b : Fin 4,
      ContDiffOn ℝ 2 (fun q : ℝ × Vec4 => ricci4 (gt q.1) q.2 a b) W := by
    intro a b
    unfold ricci4
    exact ContDiffOn.sum fun σ _ => hRiem_W σ a σ b
  have hd_inv : ∀ z ∈ U, ∀ σ ρ : Fin 4,
      HasDerivAt (fun t : ℝ => (gt t z)⁻¹ σ ρ) (linInv4 g₀ g₁ z σ ρ) 0 := by
    intro z hz σ ρ
    have hd_entry : ∀ k j : Fin 4, DifferentiableAt ℝ (fun t : ℝ => (gt t z)⁻¹ k j) 0 := by
      intro k j
      have hc : ContDiffAt ℝ 4 (fun q : ℝ × Vec4 => (gt q.1 q.2)⁻¹ k j) (0, z) :=
        (hinv_W k j).contDiffAt (hW_open.mem_nhds (h0_mem_W z hz))
      exact (hc.differentiableAt (by decide)).comp (0 : ℝ)
        ((differentiableAt_id : DifferentiableAt ℝ id (0 : ℝ)).prodMk (differentiableAt_const z))
    have hmul_id : ∀ i : Fin 4,
        HasDerivAt (fun t : ℝ => ∑ k : Fin 4, gt t z i k * (gt t z)⁻¹ k ρ) 0 0 := by
      intro i
      have htz : ∀ᶠ t in 𝓝 (0 : ℝ), (t, z) ∈ W :=
        ((continuous_id.prodMk continuous_const).continuousAt (x := (0 : ℝ))).preimage_mem_nhds
          (hW_open.mem_nhds (h0_mem_W z hz))
      have hev : (fun t : ℝ => ∑ k : Fin 4, gt t z i k * (gt t z)⁻¹ k ρ) =ᶠ[𝓝 (0 : ℝ)]
          fun _ => ((1 : Matrix (Fin 4) (Fin 4) ℝ) i ρ) := by
        filter_upwards [htz] with t ht
        have hm := Matrix.mul_nonsing_inv (gt t z) (isUnit_iff_ne_zero.mpr ht.2)
        simpa [Matrix.mul_apply] using congr_fun (congr_fun hm i) ρ
      exact (hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin 4) (Fin 4) ℝ) i ρ)).congr_of_eventuallyEq
        hev
    have hlin_gt : ∀ i k : Fin 4, HasDerivAt (fun t : ℝ => gt t z i k) (g₁ z i k) 0 := by
      intro i k
      have hfn : (fun t : ℝ => gt t z i k) = fun t : ℝ => g₀ z i k + id t * g₁ z i k := by
        ext t; simp [gt, id]
      rw [hfn]
      exact (((hasDerivAt_id (0 : ℝ)).mul_const (g₁ z i k)).const_add _).congr_deriv (by ring)
    have hprod_deriv : ∀ i : Fin 4,
        (∑ k : Fin 4, g₁ z i k * (g₀ z)⁻¹ k ρ) +
          (∑ k : Fin 4, g₀ z i k * deriv (fun t : ℝ => (gt t z)⁻¹ k ρ) 0) = 0 := by
      intro i
      have hd_sum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) =>
        (hlin_gt i k).mul (hd_entry k ρ).hasDerivAt
      have heq0 := hd_sum.unique (hmul_id i)
      have hg0 : gt 0 z = g₀ z := by ext a b; simp [gt]
      simp only [hg0, Finset.sum_add_distrib] at heq0
      exact heq0
    have hinv_l := Matrix.nonsing_inv_mul (g₀ z) (isUnit_iff_ne_zero.mpr (hdet₀ z hz))
    have hderiv_val : deriv (fun t : ℝ => (gt t z)⁻¹ σ ρ) 0 = linInv4 g₀ g₁ z σ ρ := by
      calc deriv (fun t : ℝ => (gt t z)⁻¹ σ ρ) 0
          = ∑ k : Fin 4, (if σ = k then (1 : ℝ) else 0) *
              deriv (fun t : ℝ => (gt t z)⁻¹ k ρ) 0 := by simp
        _ = ∑ k : Fin 4, (∑ i : Fin 4, (g₀ z)⁻¹ σ i * g₀ z i k) *
              deriv (fun t : ℝ => (gt t z)⁻¹ k ρ) 0 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have h := congr_fun (congr_fun hinv_l σ) k
            rw [show (∑ i : Fin 4, (g₀ z)⁻¹ σ i * g₀ z i k) = (if σ = k then 1 else 0) by
              simpa [Matrix.mul_apply, Matrix.one_apply] using h]
        _ = ∑ i : Fin 4, (g₀ z)⁻¹ σ i *
              (∑ k : Fin 4, g₀ z i k * deriv (fun t : ℝ => (gt t z)⁻¹ k ρ) 0) := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
        _ = -∑ i : Fin 4, (g₀ z)⁻¹ σ i * (∑ k : Fin 4, g₁ z i k * (g₀ z)⁻¹ k ρ) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hi := hprod_deriv i
            have hneg : ∑ k : Fin 4, g₀ z i k * deriv (fun t : ℝ => (gt t z)⁻¹ k ρ) 0 =
                -∑ k : Fin 4, g₁ z i k * (g₀ z)⁻¹ k ρ := by linarith
            rw [hneg]; ring
        _ = linInv4 g₀ g₁ z σ ρ := by
            dsimp [linInv4]
            simp only [Matrix.neg_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
            congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    rw [← hderiv_val]
    exact (hd_entry σ ρ).hasDerivAt
  have hd_B : ∀ z ∈ U, ∀ ρ a b : Fin 4,
      HasDerivAt (fun t : ℝ => christoffelB4 (gt t) z ρ a b) (christoffelB4 g₁ z ρ a b) 0 := by
    intro z hz ρ a b
    have hd0 : ∀ p q : Fin 4, DifferentiableAt ℝ (fun w => g₀ w p q) z :=
      fun p q => ((hg₀ p q).contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide)
    have hd1 : ∀ p q : Fin 4, DifferentiableAt ℝ (fun w => g₁ w p q) z :=
      fun p q => ((hg₁ p q).contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide)
    have hfn : (fun t : ℝ => christoffelB4 (gt t) z ρ a b) =
        fun t : ℝ => christoffelB4 g₀ z ρ a b + id t * christoffelB4 g₁ z ρ a b := by
      ext t
      unfold christoffelB4
      have hp_lin : ∀ (μ p q : Fin 4),
          pderiv4 μ (fun w => gt t w p q) z =
            pderiv4 μ (fun w => g₀ w p q) z + t * pderiv4 μ (fun w => g₁ w p q) z := fun μ p q => by
        change pderiv4 μ (fun w => g₀ w p q + t * g₁ w p q) z = _
        rw [pderiv4_add (hd0 p q) ((hd1 p q).const_mul t) μ,
            pderiv4_const_mul (hd1 p q) t μ]
      rw [hp_lin a b ρ, hp_lin b a ρ, hp_lin ρ a b]
      dsimp [id]; ring
    rw [hfn]
    exact (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _).congr_deriv (by ring)
  have hd_Gam : ∀ z ∈ U, ∀ σ a b : Fin 4,
      HasDerivAt (fun t : ℝ => christoffel4 (gt t) z σ a b)
        (linChristoffel4 g₀ g₁ z σ a b) 0 := by
    intro z hz σ a b
    unfold christoffel4 linChristoffel4
    have hg0 : gt 0 z = g₀ z := by ext i j; simp [gt]
    have hB0 : ∀ ρ : Fin 4, christoffelB4 (gt 0) z ρ a b = christoffelB4 g₀ z ρ a b := by
      intro ρ; congr 1; ext w i j; simp [gt]
    refine ((HasDerivAt.fun_sum fun ρ (_ : ρ ∈ Finset.univ) =>
      (hd_inv z hz σ ρ).mul (hd_B z hz ρ a b)).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [hg0, hB0 ρ]; ring
  have hd_Riem : ∀ z ∈ U, ∀ σ ρ a b : Fin 4,
      HasDerivAt (fun t : ℝ => riemann4 (gt t) z σ ρ a b)
        (linRiemann4 g₀ g₁ z σ ρ a b) 0 := by
    intro z hz σ ρ a b
    have hp1 := (hasDerivAt_pderiv4_comm hW_open
      ((hGam_W σ b ρ).of_le (by norm_num)) (h0_mem_W z hz)
      (by filter_upwards [hU.mem_nhds hz] with w hw using hd_Gam w hw σ b ρ) a).2
    have hp2 := (hasDerivAt_pderiv4_comm hW_open
      ((hGam_W σ a ρ).of_le (by norm_num)) (h0_mem_W z hz)
      (by filter_upwards [hU.mem_nhds hz] with w hw using hd_Gam w hw σ a ρ) b).2
    have hGam0 : ∀ s₁ s₂ s₃ : Fin 4,
        christoffel4 (gt 0) z s₁ s₂ s₃ = christoffel4 g₀ z s₁ s₂ s₃ := by
      intro s₁ s₂ s₃; congr 1; ext w i j; simp [gt]
    unfold riemann4 linRiemann4
    refine ((hp1.sub hp2).add (HasDerivAt.fun_sum fun lam (_ : lam ∈ Finset.univ) =>
      (((hd_Gam z hz σ a lam).mul (hd_Gam z hz lam b ρ)).sub
       ((hd_Gam z hz σ b lam).mul (hd_Gam z hz lam a ρ))))).congr_deriv ?_
    simp only [hGam0]
    congr 1; refine Finset.sum_congr rfl fun lam _ => by ring
  have hd_Ric : ∀ z ∈ U,
      HasDerivAt (fun t : ℝ => ricci4 (gt t) z μ ν) (linRicci4 g₀ g₁ z μ ν) 0 :=
    fun z hz => HasDerivAt.fun_sum fun σ _ => hd_Riem z hz σ μ σ ν
  refine ⟨hd_Ric x hx, fun α => ?_⟩
  exact (hasDerivAt_pderiv4_comm hW_open (hRic_W μ ν) (h0_mem_W x hx)
    (by filter_upwards [hU.mem_nhds hx] with z hz using hd_Ric z hz) α).2

/-- Exact diffeomorphism pullback covariance of `linRicci4` and `pderiv4 0 (linRicci4)` along any
`u`-shift-invariant `C^4` diffeomorphism `Φ : U' → U`. -/
theorem linRicci4_and_pderiv4_zero_pullback_on
    {Φ : Vec4 → Vec4} {g₀ g₁ g₀' g₁' : Sym2Field4} {U' U : Set Vec4}
    (hU' : IsOpen U') (hU : IsOpen U) (hmaps : MapsTo Φ U' U)
    (hΦ_cd : ContDiffOn ℝ 4 Φ U')
    (hJ_unit : ∀ y ∈ U', IsUnit (jacobianMat4 Φ y).det)
    (hΦ_shift0 : ∀ y : Vec4, ∀ s : ℝ, Φ (y + s • basisVec4 0) = Φ y + s • basisVec4 0)
    (hJ_shift0 : ∀ y ∈ U', ∀ s : ℝ, y + s • basisVec4 0 ∈ U' →
      jacobianMat4 Φ (y + s • basisVec4 0) = jacobianMat4 Φ y)
    (hg₀_cd : ∀ p q : Fin 4, ContDiffOn ℝ 4 (fun z => g₀ z p q) U)
    (hg₁_cd : ∀ p q : Fin 4, ContDiffOn ℝ 4 (fun z => g₁ z p q) U)
    (hg₀'_cd : ∀ p q : Fin 4, ContDiffOn ℝ 4 (fun y => g₀' y p q) U')
    (hg₁'_cd : ∀ p q : Fin 4, ContDiffOn ℝ 4 (fun y => g₁' y p q) U')
    (hg₀_symm : ∀ z ∈ U, (g₀ z).IsSymm)
    (hg₁_symm : ∀ z ∈ U, (g₁ z).IsSymm)
    (hg₀_det : ∀ z ∈ U, (g₀ z).det ≠ 0)
    (hg₀'_det : ∀ y ∈ U', (g₀' y).det ≠ 0)
    (hpb₀ : ∀ y ∈ U', g₀' y = pullbackSym2_4 Φ g₀ y)
    (hpb₁ : ∀ y ∈ U', g₁' y = pullbackSym2_4 Φ g₁ y)
    {y : Vec4} (hy : y ∈ U') (a b : Fin 4) :
    linRicci4 g₀' g₁' y a b =
      (∑ p : Fin 4, ∑ q : Fin 4,
        linRicci4 g₀ g₁ (Φ y) p q * jacobianMat4 Φ y p a * jacobianMat4 Φ y q b) ∧
    pderiv4 0 (fun w => linRicci4 g₀' g₁' w a b) y =
      (∑ p : Fin 4, ∑ q : Fin 4,
        pderiv4 0 (fun z => linRicci4 g₀ g₁ z p q) (Φ y) *
          jacobianMat4 Φ y p a * jacobianMat4 Φ y q b) := by
  have hpoint : ∀ w ∈ U', ∀ μ ν : Fin 4,
      linRicci4 g₀' g₁' w μ ν =
        ∑ p : Fin 4, ∑ q : Fin 4,
          linRicci4 g₀ g₁ (Φ w) p q * jacobianMat4 Φ w p μ * jacobianMat4 Φ w q ν := by
    intro w hw μ ν
    let gt : ℝ → Sym2Field4 := fun t z => g₀ z + t • g₁ z
    let gt' : ℝ → Sym2Field4 := fun t u => g₀' u + t • g₁' u
    have hdet_cont : ContinuousAt (fun t : ℝ => (gt t (Φ w)).det) 0 := by
      have hfn : (fun t : ℝ => (gt t (Φ w)).det) =
          fun t : ℝ => ∑ σ : Equiv.Perm (Fin 4),
            (Equiv.Perm.sign σ : ℝ) *
              (gt t (Φ w) (σ 0) 0 * gt t (Φ w) (σ 1) 1 *
               gt t (Φ w) (σ 2) 2 * gt t (Φ w) (σ 3) 3) := by
        ext t; rw [Matrix.det_apply']
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp [Fin.prod_univ_four, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
      rw [hfn]
      have he : ∀ i j : Fin 4, Continuous (fun t : ℝ => gt t (Φ w) i j) := fun i j =>
        continuous_const.add (continuous_id.mul continuous_const)
      exact (continuous_finsetSum Finset.univ fun σ _ =>
        continuous_const.mul
          ((((he (σ 0) 0).mul (he (σ 1) 1)).mul (he (σ 2) 2)).mul (he (σ 3) 3))).continuousAt
    have hdet_ev : ∀ᶠ t in 𝓝 (0 : ℝ), (gt t (Φ w)).det ≠ 0 :=
      hdet_cont.preimage_mem_nhds (isOpen_ne.mem_nhds (by simpa [gt] using hg₀_det (Φ w) (hmaps hw)))
    have hev_eq : (fun t : ℝ => ricci4 (gt' t) w μ ν) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => ∑ p : Fin 4, ∑ q : Fin 4,
          ricci4 (gt t) (Φ w) p q * (jacobianMat4 Φ w p μ * jacobianMat4 Φ w q ν) := by
      filter_upwards [hdet_ev] with t ht
      have hpb_t : ∀ u ∈ U', gt' t u = pullbackSym2_4 Φ (gt t) u := by
        intro u hu
        ext i j
        change g₀' u i j + t * g₁' u i j = pullbackSym2_4 Φ (gt t) u i j
        rw [hpb₀ u hu, hpb₁ u hu, pullbackSym2_4_apply, pullbackSym2_4_apply, pullbackSym2_4_apply]
        simp only [gt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [(ricci4_and_pderiv4_eq_on_open hU' hpb_t).1 w hw μ ν]
      have hgt_cd2 : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun z => gt t z p q) U :=
        fun p q => ((hg₀_cd p q).of_le (by norm_num)).add
          (contDiffOn_const.mul ((hg₁_cd p q).of_le (by norm_num)))
      have hgt_symm : ∀ z ∈ U, (gt t z).IsSymm := fun z hz => by
        ext i j
        change g₀ z j i + t * g₁ z j i = g₀ z i j + t * g₁ z i j
        rw [(hg₀_symm z hz).apply i j, (hg₁_symm z hz).apply i j]
      rw [ricci4_pullback_on hU' hU hmaps (hΦ_cd.of_le (by norm_num)) hgt_cd2 hgt_symm hw
        (hJ_unit w hw) (isUnit_iff_ne_zero.mpr ht) μ ν]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    have hd_lhs := (hasDerivAt_ricci4_and_pderiv4 hU' hg₀'_cd hg₁'_cd hg₀'_det hw μ ν).1
    have hd_rhs : HasDerivAt
        (fun t : ℝ => ∑ p : Fin 4, ∑ q : Fin 4,
          ricci4 (gt t) (Φ w) p q * (jacobianMat4 Φ w p μ * jacobianMat4 Φ w q ν))
        (∑ p : Fin 4, ∑ q : Fin 4,
          linRicci4 g₀ g₁ (Φ w) p q * jacobianMat4 Φ w p μ * jacobianMat4 Φ w q ν) 0 := by
      refine (HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ =>
        ((hasDerivAt_ricci4_and_pderiv4 hU hg₀_cd hg₁_cd hg₀_det (hmaps hw) p q).1).mul_const
          _).congr_deriv ?_
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    exact hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hev_eq)
  refine ⟨hpoint y hy a b, ?_⟩
  have hdiff_lin : ∀ {V : Set Vec4}, IsOpen V →
      ∀ {h₀ h₁ : Sym2Field4},
        (∀ i j : Fin 4, ContDiffOn ℝ 4 (fun z => h₀ z i j) V) →
        (∀ i j : Fin 4, ContDiffOn ℝ 4 (fun z => h₁ z i j) V) →
        (∀ z ∈ V, (h₀ z).det ≠ 0) →
        ∀ z ∈ V, ∀ p q : Fin 4, DifferentiableAt ℝ (fun w => linRicci4 h₀ h₁ w p q) z := by
    intro V hV h₀ h₁ hh₀ hh₁ hdet z hz p q
    have hdet_cd : ∀ M : Vec4 → Matrix (Fin 4) (Fin 4) ℝ,
        (∀ i j : Fin 4, ContDiffOn ℝ 4 (fun w => M w i j) V) →
        ContDiffOn ℝ 4 (fun w => (M w).det) V := by
      intro M hM
      have hfn : (fun w => (M w).det) =
          fun w => ∑ σ : Equiv.Perm (Fin 4),
            (Equiv.Perm.sign σ : ℝ) * (M w (σ 0) 0 * M w (σ 1) 1 * M w (σ 2) 2 * M w (σ 3) 3) := by
        ext w; rw [Matrix.det_apply']
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp [Fin.prod_univ_four, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
      rw [hfn]
      exact ContDiffOn.sum fun σ _ =>
        contDiffOn_const.mul ((((hM (σ 0) 0).mul (hM (σ 1) 1)).mul (hM (σ 2) 2)).mul (hM (σ 3) 3))
    have hinv : ∀ i j : Fin 4, ContDiffOn ℝ 4 (fun w => (h₀ w)⁻¹ i j) V := by
      intro i j
      have heq : (fun w => (h₀ w)⁻¹ i j) =
          fun w => ((h₀ w).det)⁻¹ * ((h₀ w).updateRow j (Pi.single i 1)).det := by
        ext w; simp [Matrix.inv_def, Matrix.adjugate_apply]
      rw [heq]
      refine ((hdet_cd h₀ hh₀).inv hdet).mul (hdet_cd _ fun r s => ?_)
      by_cases hr : r = j
      · subst hr; simp only [Matrix.updateRow_self]; exact contDiffOn_const
      · simp only [Matrix.updateRow_ne hr]; exact hh₀ r s
    have h4 : (4 : WithTop ℕ∞) = (((3 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := rfl
    have h3 : (3 : WithTop ℕ∞) = (((2 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := rfl
    have hB₀ : ∀ ρ r s : Fin 4, ContDiffOn ℝ 3 (fun w => christoffelB4 h₀ w ρ r s) V :=
      fun ρ r s =>
        ((contDiffOn_pderiv4_of_open 3 r hV (h4 ▸ hh₀ s ρ)).add
          (contDiffOn_pderiv4_of_open 3 s hV (h4 ▸ hh₀ r ρ))).sub
          (contDiffOn_pderiv4_of_open 3 ρ hV (h4 ▸ hh₀ r s))
    have hB₁ : ∀ ρ r s : Fin 4, ContDiffOn ℝ 3 (fun w => christoffelB4 h₁ w ρ r s) V :=
      fun ρ r s =>
        ((contDiffOn_pderiv4_of_open 3 r hV (h4 ▸ hh₁ s ρ)).add
          (contDiffOn_pderiv4_of_open 3 s hV (h4 ▸ hh₁ r ρ))).sub
          (contDiffOn_pderiv4_of_open 3 ρ hV (h4 ▸ hh₁ r s))
    have hGam₀ : ∀ σ r s : Fin 4, ContDiffOn ℝ 3 (fun w => christoffel4 h₀ w σ r s) V :=
      fun σ r s =>
        contDiffOn_const.mul (ContDiffOn.sum fun ρ _ =>
          (((hinv σ ρ).of_le (by norm_num)).mul (hB₀ ρ r s)))
    have hlinInv : ∀ σ ρ : Fin 4, ContDiffOn ℝ 3 (fun w => linInv4 h₀ h₁ w σ ρ) V := by
      intro σ ρ
      have hexp : (fun w => linInv4 h₀ h₁ w σ ρ) =
          fun w => -∑ k : Fin 4, (∑ i : Fin 4, (h₀ w)⁻¹ σ i * h₁ w i k) * (h₀ w)⁻¹ k ρ := by
        ext w; simp [linInv4, Matrix.mul_apply]
      rw [hexp]
      exact ((ContDiffOn.sum fun k _ =>
        (ContDiffOn.sum fun i _ => (hinv σ i).mul (hh₁ i k)).mul (hinv k ρ)).neg).of_le
        (by norm_num)
    have hlinGam : ∀ σ r s : Fin 4, ContDiffOn ℝ 3 (fun w => linChristoffel4 h₀ h₁ w σ r s) V :=
      fun σ r s =>
        contDiffOn_const.mul (ContDiffOn.sum fun ρ _ =>
          ((((hinv σ ρ).of_le (by norm_num)).mul (hB₁ ρ r s)).add
            ((hlinInv σ ρ).mul (hB₀ ρ r s))))
    have hlinRic : ContDiffOn ℝ 2 (fun w => linRicci4 h₀ h₁ w p q) V := by
      unfold linRicci4 linRiemann4
      exact ContDiffOn.sum fun σ _ =>
        ((contDiffOn_pderiv4_of_open 2 σ hV (h3 ▸ hlinGam σ q p)).sub
          (contDiffOn_pderiv4_of_open 2 q hV (h3 ▸ hlinGam σ σ p))).add
          (ContDiffOn.sum fun lam _ =>
            ((((((hlinGam σ σ lam).of_le (by norm_num)).mul ((hGam₀ lam q p).of_le (by norm_num))).add
              (((hGam₀ σ σ lam).of_le (by norm_num)).mul ((hlinGam lam q p).of_le (by norm_num)))).sub
              (((hlinGam σ q lam).of_le (by norm_num)).mul ((hGam₀ lam σ p).of_le (by norm_num)))).sub
              (((hGam₀ σ q lam).of_le (by norm_num)).mul ((hlinGam lam σ p).of_le (by norm_num)))))
    exact (hlinRic.contDiffAt (hV.mem_nhds hz)).differentiableAt (by decide)
  have hd_y := hdiff_lin hU' hg₀'_cd hg₁'_cd hg₀'_det y hy a b
  have hline_cont : ContinuousAt (fun s : ℝ => y + s • basisVec4 0) 0 :=
    (hasDerivAt_shift_basisVec4 y 0 0).continuousAt
  have hmem0 : y + (0 : ℝ) • basisVec4 0 ∈ U' := by simpa using hy
  have hev_line : (fun s : ℝ => linRicci4 g₀' g₁' (y + s • basisVec4 0) a b) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ => ∑ p : Fin 4, ∑ q : Fin 4,
        linRicci4 g₀ g₁ (Φ y + s • basisVec4 0) p q *
          (jacobianMat4 Φ y p a * jacobianMat4 Φ y q b) := by
    filter_upwards [hline_cont.preimage_mem_nhds (hU'.mem_nhds hmem0)] with s hs
    rw [hpoint _ hs a b, hΦ_shift0 y s, hJ_shift0 y hy s hs]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hsum_deriv : HasDerivAt
      (fun s : ℝ => ∑ p : Fin 4, ∑ q : Fin 4,
        linRicci4 g₀ g₁ (Φ y + s • basisVec4 0) p q *
          (jacobianMat4 Φ y p a * jacobianMat4 Φ y q b))
      (∑ p : Fin 4, ∑ q : Fin 4,
        pderiv4 0 (fun z => linRicci4 g₀ g₁ z p q) (Φ y) *
          jacobianMat4 Φ y p a * jacobianMat4 Φ y q b) 0 := by
    have hpq : ∀ p q : Fin 4,
        HasDerivAt
          (fun s : ℝ => linRicci4 g₀ g₁ (Φ y + s • basisVec4 0) p q *
            (jacobianMat4 Φ y p a * jacobianMat4 Φ y q b))
          (pderiv4 0 (fun z => linRicci4 g₀ g₁ z p q) (Φ y) *
            (jacobianMat4 Φ y p a * jacobianMat4 Φ y q b)) 0 := by
      intro p q
      have hd_pq := hdiff_lin hU hg₀_cd hg₁_cd hg₀_det (Φ y) (hmaps hy) p q
      have hfd_at : HasFDerivAt (fun z => linRicci4 g₀ g₁ z p q)
          (fderiv ℝ (fun z => linRicci4 g₀ g₁ z p q) (Φ y)) (Φ y + (0 : ℝ) • basisVec4 0) := by
        simpa using hd_pq.hasFDerivAt
      have hc0 := hfd_at.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (Φ y) 0 0)
      have hc : HasDerivAt (fun s : ℝ => linRicci4 g₀ g₁ (Φ y + s • basisVec4 0) p q)
          (pderiv4 0 (fun z => linRicci4 g₀ g₁ z p q) (Φ y)) 0 := hc0
      exact hc.mul_const (jacobianMat4 Φ y p a * jacobianMat4 Φ y q b)
    exact (HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ => hpq p q).congr_deriv
      (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring)
  exact pderiv4_eq_of_hasDerivAt hd_y (hsum_deriv.congr_of_eventuallyEq hev_line)

private lemma doubleNullCubicCollarJet4_r_irrel {r₁ r₂ : ℕ} {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS₁ hS₂ : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    {w1_init : Vec4 → ℝ}
    (hw1₁ : ContDiffOn ℝ (((r₁ + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi))
    (hw1₂ : ContDiffOn ℝ (((r₂ + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi))
    (w2_init : Vec4 → ℝ) :
    doubleNullCubicCollarJet4 hS₁ hw1₁ w2_init = doubleNullCubicCollarJet4 hS₂ hw1₂ w2_init := by
  have hSeq : hS₁ = hS₂ := Subsingleton.elim _ _
  subst hSeq
  unfold doubleNullCubicCollarJet4 collarW2 collarQ3
  rfl

private lemma unitKerrCubicCollarJet_compat (b : ℝ) (hb : |b| < 1)
    {w1_init : Bool → Vec4 → ℝ}
    (hw1_cd : ∀ c : Bool,
      ContDiffOn ℝ (((20 + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) (w1_init c) (cylH4 0 2))
    (hw1_ht : ∀ (c : Bool), ∀ w ∈ cylH4 0 2, w 0 = 0 → w 1 = 1 →
      w1_init c (halfTurnPolar4 w) = w1_init c w)
    (hw1_st : ∀ w ∈ annulusCylH4 0 2 (1 / 4 : ℝ), w 0 = 0 → w 1 = 1 →
      w1_init true w = w1_init false (stereoTransition4 w)) :
    let J_out := fun c => doubleNullCubicCollarJet4 (r := 20)
      (horizonOutgoingSliceData4 (by norm_num : (1 : ℝ) ∈ Ioo (0 : ℝ) 2) zero_lt_one
        (le_of_lt (abs_unitKerrSpin_lt_one hb)) c)
      (hw1_cd c) (fun _ => 0)
    (∀ c : Bool,
      JetDataProjInvOn4 (cylH4 0 2) (J_out c) ∧
      JetDataEqOn4 (cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ))
        (J_out c) (halfTurnJetData4 (J_out c))) ∧
    JetDataEqOn4 (annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ))
      (J_out true) (stereoPullbackJetData4 (J_out false)) := by
  intro J_out
  have hv₁_mem : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by norm_num
  have hδ : (0 : ℝ) < 1 / 2 := by norm_num
  have hlo : (0 : ℝ) ≤ 1 - 1 / 2 := by norm_num
  have hhi : (1 : ℝ) + 1 / 2 ≤ 2 := by norm_num
  have ha_le : |unitKerrSpin b| ≤ 1 := le_of_lt (abs_unitKerrSpin_lt_one hb)
  have hsub_half : cylH4 ((1 : ℝ) - 1 / 2) (1 + 1 / 2) ⊆ cylH4 0 2 := fun w hw =>
    ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, hw.2⟩
  have hspec := horizonCollarEnd_spec (k := 20) (by omega)
    (v_lo := 0) (v_hi := 2) (v_lo' := 0) (v_hi' := 2) (v₃ := 1) (δ := 1 / 2)
    hδ hlo hhi hlo hhi zero_lt_one ha_le
    (w1_init := w1_init) (w2_init := fun _ _ => 0)
    hw1_cd (fun _ => contDiffOn_const)
    hw1_ht (fun _ _ _ _ _ => rfl)
    hw1_st (fun _ _ _ _ => rfl)
  dsimp only at hspec
  let hS := fun c => horizonOutgoingSliceData4 hv₁_mem zero_lt_one ha_le c
  obtain ⟨hcd, hht, hst, _, _⟩ := hspec
  let I_H : Bool → VacuumJetInitialData4 := fun c =>
    { Ω₀ := (J_out c).Ω₀, g22 := (J_out c).g22, g23 := (J_out c).g23, g33 := (J_out c).g33,
      b12_init := (J_out c).b12, b13_init := (J_out c).b13,
      k22_init := (J_out c).k22, k23_init := (J_out c).k23, k33_init := (J_out c).k33,
      w1_init := (J_out c).w1, h22_init := (J_out c).h22, h23_init := (J_out c).h23,
      w2_init := (J_out c).w2 }
  have hI_cd : ∀ c : Bool, VacuumJetInitialContDiffOn4 20 0 2 (I_H c) := fun c => by
    have hJe : JetDataContDiffOn4 20 0 2 (J_out c) := (hcd c).2.1.of_le (by omega)
    exact ⟨hJe.hΩ₀, hJe.hg22, hJe.hg23, hJe.hg33, hJe.hb12, hJe.hb13,
      hJe.hk22, hJe.hk23, hJe.hk33, hJe.hw1, hJe.hh22, hJe.hh23, hJe.hw2⟩
  have hΩ0_pos : ∀ (c : Bool), ∀ w ∈ cylH4 0 2, 0 < (I_H c).Ω₀ w := fun _ w _ =>
    collarOmega0_pos 1 (kerrSurfaceGravity 1 (unitKerrSpin b)) (projH4 w)
  have hg220_pos : ∀ (c : Bool), ∀ w ∈ cylH4 0 2, 0 < (I_H c).g22 w := fun c w hw =>
    (hS c).g22_pos (projH4 w) (projH4_mem_cylH4.mpr hw)
  have hdet0_pos : ∀ (c : Bool), ∀ w ∈ cylH4 0 2,
      0 < (I_H c).g22 w * (I_H c).g33 w - ((I_H c).g23 w) ^ 2 := fun c w hw =>
    (hS c).det0_pos (projH4 w) (projH4_mem_cylH4.mpr hw)
  have hRay : ∀ (c : Bool), ∀ w ∈ cylH4 0 2, w 0 = 0 →
      ricci4 (jetDoubleNullMetric4 (solveVacuumStage0 (I_H c))) w 1 1 = 0 := by
    intro c w hw hw0
    have hJe_2 : JetDataContDiffOn4 2 0 2 (J_out c) := (hcd c).2.1.of_le (by omega)
    have hst0_eq : solveVacuumStage0 (I_H c) = (J_out c).toStage0 := by
      dsimp [solveVacuumStage0, stage0JetData4, I_H, J_out, doubleNullCubicCollarJet4,
        DoubleNullJetData4.toStage0]
      congr <;> ext z <;> try simp [collarG22, collarG23, collarG33, projH4_idem]
    have hw1_3 : ContDiffOn ℝ (((3 + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) (w1_init c) (cylH4 0 2) :=
      (hw1_cd c).of_le (by norm_cast)
    rw [hst0_eq, ricci4_toStage0_one_one_eq hJe_2 (hΩ0_pos c) (hg220_pos c) (hdet0_pos c) hw hw0]
    change ricci4 (jetDoubleNullMetric4
        (doubleNullCubicCollarJet4 (r := 20) (hS c) (hw1_cd c) (fun _ => 0))) w 1 1 = 0
    rw [doubleNullCubicCollarJet4_r_irrel (hS c) (hS c) (hw1_cd c) hw1_3 (fun _ => 0)]
    exact doubleNullCubicCollarJet4_ricci_zero_on_H (hS c)
      hw1_3 (w2_init := fun _ => 0) contDiffOn_const hw hw0 1 1
  have hvac_ex : ∃ J_vac : Bool → DoubleNullJetData4,
      (∀ c : Bool, JetDataContDiffOn4 3 0 2 (J_vac c)) ∧
      (∀ (c : Bool), ∀ w ∈ cylH4 0 2, 0 < (J_vac c).Ω₀ w) ∧
      (∀ (c : Bool), ∀ w ∈ cylH4 0 2, 0 < (J_vac c).g22 w) ∧
      (∀ (c : Bool), ∀ w ∈ cylH4 0 2,
        0 < (J_vac c).g22 w * (J_vac c).g33 w - ((J_vac c).g23 w) ^ 2) ∧
      (∀ c : Bool, JetDataProjInvOn4 (cylH4 0 2) (J_vac c)) ∧
      (∀ (c : Bool), ∀ z ∈ cylH4 0 2, z 0 = 0 →
        ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 (J_vac c)) z μ ν = 0) ∧
      (∀ (c : Bool), ∀ z ∈ cylH4 0 2, z 0 = 0 →
        ∀ μ ν : Fin 4, pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 (J_vac c)) u μ ν) z = 0) ∧
      (∀ (c : Bool), ∀ w ∈ cylH4 0 2,
        (J_vac c).Ω₀ w = (J_out c).Ω₀ w ∧ (J_vac c).g22 w = (J_out c).g22 w ∧
        (J_vac c).g23 w = (J_out c).g23 w ∧ (J_vac c).g33 w = (J_out c).g33 w) ∧
      (∀ (c : Bool), ∀ w ∈ cylH4 0 2, w 0 = 0 → w 1 = 1 →
        (J_vac c).b12 w = (J_out c).b12 w ∧ (J_vac c).b13 w = (J_out c).b13 w ∧
        (J_vac c).k22 w = (J_out c).k22 w ∧ (J_vac c).k23 w = (J_out c).k23 w ∧
        (J_vac c).k33 w = (J_out c).k33 w ∧ (J_vac c).w1 w = (J_out c).w1 w ∧
        (J_vac c).h22 w = (J_out c).h22 w ∧ (J_vac c).h23 w = (J_out c).h23 w ∧
        (J_vac c).w2 w = (J_out c).w2 w) := by
    refine ⟨fun c => solveDoubleNullVacuumJet hv₁_mem (I_H c) (hI_cd c)
      (hΩ0_pos c) (hg220_pos c) (hdet0_pos c), ?_⟩
    have hs := fun c => solveDoubleNullVacuumJet_spec (r := 3) (by omega) hv₁_mem
      (I_H c) (hI_cd c) (hΩ0_pos c) (hg220_pos c) (hdet0_pos c) (hRay c)
    refine ⟨fun c => (hs c).1,
      fun c w hw => by rw [((hs c).2.1 w).1]; exact hΩ0_pos c _ (projH4_mem_cylH4.mpr hw),
      fun c w hw => by rw [((hs c).2.1 w).2.1]; exact hg220_pos c _ (projH4_mem_cylH4.mpr hw),
      fun c w hw => by
        obtain ⟨_, e2, e3, e4⟩ := (hs c).2.1 w
        rw [e2, e3, e4]; exact hdet0_pos c _ (projH4_mem_cylH4.mpr hw),
      fun c w _ => by
        obtain ⟨e1, e2, e3, e4⟩ := (hs c).2.1 w
        obtain ⟨e1', e2', e3', e4'⟩ := (hs c).2.1 (projH4 w)
        rw [projH4_idem] at e1' e2' e3' e4'
        obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15⟩ :=
          (hs c).2.2.1 w
        exact ⟨e1'.trans e1.symm, e2'.trans e2.symm, e3'.trans e3.symm, e4'.trans e4.symm,
          f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15⟩,
      fun c => (hs c).2.2.2.2.1,
      fun c z hz hz0 μ ν => by
        have hc := (hs c).2.2.2.2.2 z hz hz0 0 μ ν
        unfold covDerivRicci4 at hc
        simp only [(hs c).2.2.2.2.1 z hz hz0, mul_zero, Finset.sum_const_zero, sub_zero] at hc
        exact hc,
      fun c w hw => by
        obtain ⟨e1, e2, e3, e4⟩ := (hs c).2.1 w
        obtain ⟨p1, p2, p3, p4, _⟩ := (hcd c).2.2 w hw
        exact ⟨e1.trans p1, e2.trans p2, e3.trans p3, e4.trans p4⟩,
      fun c w hw hw0 hw1 => (hs c).2.2.2.1 w hw hw0 hw1⟩
  rcases hvac_ex with ⟨J_vac, hJ_3, hΩ_v, hg22_v, hdet_v, hproj_v, hRic_v, hdRic_v,
    hst0_agree, hinit_agree⟩
  have heq6 : ∀ c : Bool,
      JetDataEqOnStage6_4 (cylH4 ((1 : ℝ) - 1 / 2) (1 + 1 / 2)) (J_vac c) (J_out c) :=
    fun c =>
      (doubleNullCubicCollar_twoJet_match (k := 20) (by omega)
        hδ hlo hhi hlo hhi (hS c)
        (hw1_cd c) (w2_init := fun _ => 0) contDiffOn_const
        (hJ_3 c) (hΩ_v c) (hg22_v c) (hdet_v c) (hproj_v c)
        (hRic_v c)
        (fun w hw hw0 => ⟨hdRic_v c w hw hw0 2 2, hdRic_v c w hw hw0 2 3, hdRic_v c w hw hw0 0 1⟩)
        (fun w hw => hst0_agree c w (hsub_half hw))
        (fun w hw hw0 hw1 => cut_trace_of_equal (hinit_agree c w (hsub_half hw) hw0 hw1))).2.1
  have hproj_out : ∀ c : Bool, JetDataProjInvOn4 (cylH4 0 2) (J_out c) := fun c => (hcd c).2.2
  have hb32_out : ∀ c : Bool, (J_out c).b32 = fun _ => 0 := fun _ => rfl
  have hb33_out : ∀ c : Bool, (J_out c).b33 = fun _ => 0 := fun _ => rfl
  have htau3_out : ∀ c : Bool, (J_out c).tau3 = fun _ => 0 := fun _ => rfl
  clear I_H hI_cd hΩ0_pos hg220_pos hdet0_pos hRay hcd
  have hht_vac : ∀ c : Bool, JetDataEqOn4 (cylH4 0 2) (halfTurnJetData4 (J_vac c)) (J_vac c) :=
    fun c =>
      (halfTurnPolar4_invariant_of_vacuum_jet hv₁_mem (hJ_3 c) (hΩ_v c) (hg22_v c) (hdet_v c)
        (hproj_v c)
        (fun w hw => by
          have hw' := halfTurnPolar4_mem_cylH4.mpr hw
          obtain ⟨a1, a2, a3, a4⟩ := hst0_agree c w hw
          obtain ⟨b1, b2, b3, b4⟩ := hst0_agree c (halfTurnPolar4 w) hw'
          obtain ⟨c1, c2, c3, c4⟩ := (hht c).1 w hw
          exact ⟨b1.trans (c1.trans a1.symm), b2.trans (c2.trans a2.symm),
            b3.trans (c3.trans a3.symm), b4.trans (c4.trans a4.symm)⟩)
        (fun w hw hw0 hw1 => by
          have hw' := halfTurnPolar4_mem_cylH4.mpr hw
          have hw'0 : (halfTurnPolar4 w) 0 = 0 := by simp [halfTurnPolar4, hw0]
          have hw'1 : (halfTurnPolar4 w) 1 = 1 := by simp [halfTurnPolar4, hw1]
          obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := hinit_agree c w hw hw0 hw1
          obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8, j9⟩ :=
            hinit_agree c (halfTurnPolar4 w) hw' hw'0 hw'1
          obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := (hht c).2 w hw hw0 hw1
          exact ⟨by linarith only [i1, j1, t1], by linarith only [i2, j2, t2],
            j3.trans (t3.trans i3.symm), j4.trans (t4.trans i4.symm), j5.trans (t5.trans i5.symm),
            j6.trans (t6.trans i6.symm), j7.trans (t7.trans i7.symm), j8.trans (t8.trans i8.symm),
            j9.trans (t9.trans i9.symm)⟩)
        (hRic_v c) (hdRic_v c)).1
  have hst_vac : JetDataEqOn4 (annulusCylH4 0 2 (1 / 4 : ℝ))
      (J_vac true) (stereoPullbackJetData4 (J_vac false)) :=
    (stereoTransition4_compat_of_vacuum_jets hv₁_mem (hJ_3 true) (hJ_3 false)
      (hΩ_v true) (hg22_v true) (hdet_v true) (hΩ_v false) (hg22_v false) (hdet_v false)
      (hproj_v true) (hproj_v false)
      (fun w hw => by
        have hw_c := hw.1
        have hSw_c := (stereoTransition4_mem_cylH4_of_annulus hw).1
        obtain ⟨a1, a2, a3, a4⟩ := hst0_agree true w hw_c
        obtain ⟨b1, b2, b3, b4⟩ := hst0_agree false (stereoTransition4 w) hSw_c
        obtain ⟨c1, c2, c3, c4⟩ := hst.1 w hw
        dsimp [stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33]
          at c1 c2 c3 c4 ⊢
        exact ⟨a1.trans (c1.trans b1.symm),
          a2.trans (c2.trans (by rw [← b2, ← b3, ← b4])),
          a3.trans (c3.trans (by rw [← b2, ← b3, ← b4])),
          a4.trans (c4.trans (by rw [← b2, ← b3, ← b4]))⟩)
      (fun w hw hw0 hw1 => by
        have hw_c := hw.1
        have hSw_c := (stereoTransition4_mem_cylH4_of_annulus hw).1
        have hSw_δ : stereoTransition4 w ∈ cylH4 ((1 : ℝ) - 1 / 2) (1 + 1 / 2) :=
          ⟨⟨by simp [stereoTransition4, hw1], by simp [stereoTransition4, hw1]⟩, hSw_c.2⟩
        obtain ⟨iN1, iN2, iN3, iN4, iN5, iN6, iN7, iN8, iN9⟩ := hinit_agree true w hw_c hw0 hw1
        obtain ⟨iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, iS9⟩ :=
          hinit_agree false (stereoTransition4 w) hSw_c
            (by simp [stereoTransition4, hw0]) (by simp [stereoTransition4, hw1])
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, e15, _⟩ :=
          heq6 false (stereoTransition4 w) hSw_δ
        obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := hst.2 w hw hw0 hw1
        dsimp [stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33,
          stereoPullVec2, stereoPullVec3] at s1 s2 s3 s4 s5 s6 s7 s8 s9 ⊢
        exact ⟨iN1.trans (s1.trans (by rw [← iS1, ← iS2])),
          iN2.trans (s2.trans (by rw [← iS1, ← iS2])),
          iN3.trans (s3.trans (by rw [← iS3, ← iS4, ← iS5])),
          iN4.trans (s4.trans (by rw [← iS3, ← iS4, ← iS5])),
          iN5.trans (s5.trans (by rw [← iS3, ← iS4, ← iS5])),
          iN6.trans (s6.trans iS6.symm),
          iN7.trans (s7.trans (by rw [← iS7, ← iS8, ← e15])),
          iN8.trans (s8.trans (by rw [← iS7, ← iS8, ← e15])),
          iN9.trans (s9.trans iS9.symm)⟩)
      (hRic_v true) (hRic_v false) (hdRic_v true) (hdRic_v false)).1
  have hdom_eq : cylH4 ((1 : ℝ) - 1 / 2) (1 + 1 / 2) = cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) := by
    norm_num
  refine ⟨fun c => ⟨hproj_out c, ?_⟩, ?_⟩
  · intro z hz
    have hz' : z ∈ cylH4 ((1 : ℝ) - 1 / 2) (1 + 1 / 2) := by rwa [hdom_eq]
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ :=
      heq6 c z hz'
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ :=
      heq6 c (halfTurnPolar4 z) (halfTurnPolar4_mem_cylH4.mpr hz')
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, _, _, _⟩ :=
      hht_vac c z (hsub_half hz')
    dsimp [halfTurnJetData4] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 ⊢
    exact ⟨a1.symm.trans (c1.symm.trans b1),
      a2.symm.trans (c2.symm.trans b2),
      a3.symm.trans (c3.symm.trans b3),
      a4.symm.trans (c4.symm.trans b4),
      by linarith only [a5, b5, c5],
      by linarith only [a6, b6, c6],
      a7.symm.trans (c7.symm.trans b7),
      a8.symm.trans (c8.symm.trans b8),
      a9.symm.trans (c9.symm.trans b9),
      a10.symm.trans (c10.symm.trans b10),
      by linarith only [a11, b11, c11],
      by linarith only [a12, b12, c12],
      a13.symm.trans (c13.symm.trans b13),
      a14.symm.trans (c14.symm.trans b14),
      a15.symm.trans (c15.symm.trans b15),
      a16.symm.trans (c16.symm.trans b16),
      by simp [hb32_out c], by simp [hb33_out c], by simp [htau3_out c]⟩
  · intro z hz
    have hz_ann : z ∈ annulusCylH4 ((1 : ℝ) - 1 / 2) (1 + 1 / 2) (1 / 4 : ℝ) :=
      ⟨by rw [hdom_eq]; exact hz.1, hz.2⟩
    have hsz_cyl := (stereoTransition4_mem_cylH4_of_annulus hz_ann).1
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ :=
      heq6 true z hz_ann.1
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ :=
      heq6 false (stereoTransition4 z) hsz_cyl
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, _, _, _⟩ :=
      hst_vac z ⟨hsub_half hz_ann.1, hz.2⟩
    dsimp [stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33,
      stereoPullVec2, stereoPullVec3] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 ⊢
    exact ⟨a1.symm.trans (c1.trans b1),
      a2.symm.trans (c2.trans (by rw [b2, b3, b4])),
      a3.symm.trans (c3.trans (by rw [b2, b3, b4])),
      a4.symm.trans (c4.trans (by rw [b2, b3, b4])),
      a5.symm.trans (c5.trans (by rw [b5, b6])),
      a6.symm.trans (c6.trans (by rw [b5, b6])),
      a7.symm.trans (c7.trans (by rw [b7, b8, b9])),
      a8.symm.trans (c8.trans (by rw [b7, b8, b9])),
      a9.symm.trans (c9.trans (by rw [b7, b8, b9])),
      a10.symm.trans (c10.trans b10),
      a11.symm.trans (c11.trans (by rw [b11, b12])),
      a12.symm.trans (c12.trans (by rw [b11, b12])),
      a13.symm.trans (c13.trans (by rw [b13, b14, b15])),
      a14.symm.trans (c14.trans (by rw [b13, b14, b15])),
      a15.symm.trans (c15.trans (by rw [b13, b14, b15])),
      a16.symm.trans (c16.trans b16),
      by simp [hb32_out false, hb33_out false, hb32_out true],
      by simp [hb32_out false, hb33_out false, hb33_out true],
      by simp [htau3_out false, htau3_out true]⟩

private lemma jetDataEqOn4_toStage2_halfTurn {W : Set Vec4} {J : DoubleNullJetData4}
    (h : JetDataEqOn4 W J (halfTurnJetData4 J)) :
    JetDataEqOn4 W J.toStage2 (halfTurnJetData4 J.toStage2) := by
  intro z hz
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, _⟩ := h z hz
  exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9,
    rfl, by simp [DoubleNullJetData4.toStage2, halfTurnJetData4],
    by simp [DoubleNullJetData4.toStage2, halfTurnJetData4], rfl, rfl, rfl, rfl,
    by simp [DoubleNullJetData4.toStage2, halfTurnJetData4],
    by simp [DoubleNullJetData4.toStage2, halfTurnJetData4], rfl⟩

lemma jetDataEqOn4_toStage2_stereoPullback {W : Set Vec4} {J_N J_S : DoubleNullJetData4}
    (h : JetDataEqOn4 W J_N (stereoPullbackJetData4 J_S)) :
    JetDataEqOn4 W J_N.toStage2 (stereoPullbackJetData4 J_S.toStage2) := by
  intro z hz
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, _⟩ := h z hz
  exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9,
    rfl, by simp [DoubleNullJetData4.toStage2, stereoPullbackJetData4, stereoPullVec2],
    by simp [DoubleNullJetData4.toStage2, stereoPullbackJetData4, stereoPullVec3],
    by simp [DoubleNullJetData4.toStage2, stereoPullbackJetData4, stereoPullSym22],
    by simp [DoubleNullJetData4.toStage2, stereoPullbackJetData4, stereoPullSym23],
    by simp [DoubleNullJetData4.toStage2, stereoPullbackJetData4, stereoPullSym33],
    rfl, by simp [DoubleNullJetData4.toStage2, stereoPullbackJetData4, stereoPullVec2],
    by simp [DoubleNullJetData4.toStage2, stereoPullbackJetData4, stereoPullVec3], rfl⟩

/-- Exact `halfTurnPolar4` invariance and `stereoTransition4` North-South compatibility of
`unitKerrVacJet b hb c` across `cylH4 (1 / 2) (3 / 2)`. -/
theorem unitKerrVacJet_compat (b : ℝ) (hb : |b| < 1) :
    (∀ c : Bool,
      JetDataProjInvOn4 (cylH4 0 2) (unitKerrVacJet b hb c) ∧
      JetDataEqOn4 (cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ))
        (unitKerrVacJet b hb c) (halfTurnJetData4 (unitKerrVacJet b hb c))) ∧
    JetDataEqOn4 (annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ))
      (unitKerrVacJet b hb true) (stereoPullbackJetData4 (unitKerrVacJet b hb false)) := by
  obtain ⟨h0_ht, h0_st⟩ := unitKerrCubicCollarJet_compat b hb
    (w1_init := fun _ _ => 0) (fun _ => contDiffOn_const)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  dsimp only at h0_ht h0_st
  have h0_eq : ∀ c : Bool,
      doubleNullCubicCollarJet4 (r := 20)
        (horizonOutgoingSliceData4 (by norm_num : (1 : ℝ) ∈ Ioo (0 : ℝ) 2) zero_lt_one
          (le_of_lt (abs_unitKerrSpin_lt_one hb)) c)
        (w1_init := fun _ => 0) contDiffOn_const (fun _ => 0) = unitKerrZeroWJet b hb c :=
    fun c => doubleNullCubicCollarJet4_r_irrel _ _ _ _ _
  simp_rw [h0_eq] at h0_ht h0_st
  -- Deduce `halfTurn` invariance and `stereoTransition` compatibility of `unitKerrStatW1Init` at `v = 1`:
  have hw1_ht : ∀ (c : Bool), ∀ w ∈ cylH4 0 2, w 0 = 0 → w 1 = 1 →
      unitKerrStatW1Init b hb c (halfTurnPolar4 w) = unitKerrStatW1Init b hb c w := by
    intro c w hw hw0 hw1
    let Wc := cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)
    have hWc_open : IsOpen Wc := isOpen_cylH4 _ _
    have hw_Wc : w ∈ Wc := ⟨⟨by rw [hw1]; norm_num, by rw [hw1]; norm_num⟩, hw.2⟩
    let J₀c := (unitKerrZeroWJet b hb c).toStage2
    obtain ⟨hU_open, hH_mem, hM_cd, hM_det⟩ := contDiffOn_unitKerrZeroWJet_toStage2 b hb c
    let U' := Wc ∩ jetDoubleNullDomain4 0 2 J₀c
    have hU'_open : IsOpen U' := hWc_open.inter hU_open
    have hw_U' : w ∈ U' := ⟨hw_Wc, hH_mem w hw hw0⟩
    have hpb : ∀ y ∈ U',
        jetDoubleNullMetric4 J₀c y =
          pullbackSym2_4 halfTurnPolar4 (jetDoubleNullMetric4 J₀c) y := by
      intro y hy
      rw [pullback_halfTurnPolar4_jetDoubleNullMetric4_eq]
      exact jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 (W := Wc)
        (fun z hz => by simpa [Wc, cylH4, projH4_eq_mkVec4] using hz)
        (jetDataEqOn4_toStage2_halfTurn (h0_ht c).2) y hy.1
    let U'' := {y ∈ U' | halfTurnPolar4 y ∈ jetDoubleNullDomain4 0 2 J₀c}
    have hht_cd3 : ContDiff ℝ 3 halfTurnPolar4 := contDiff_halfTurnPolar4
    have h2_le_sm : (2 : WithTop ℕ∞) ≤ smoothOrder := WithTop.coe_le_coe.mpr le_top
    have hU''_open : IsOpen U'' :=
      hU'_open.inter (hU_open.preimage hht_cd3.continuous)
    have hw_U'' : w ∈ U'' :=
      ⟨hw_U', hH_mem (halfTurnPolar4 w) (halfTurnPolar4_mem_cylH4.mpr hw)
        (by simp [halfTurnPolar4, hw0])⟩
    have hric_eq : ricci4 (jetDoubleNullMetric4 J₀c) w 0 1 =
        ricci4 (jetDoubleNullMetric4 J₀c) (halfTurnPolar4 w) 0 1 := by
      have hp1 := (ricci4_and_pderiv4_eq_on_open hU''_open
        (fun y hy => hpb y hy.1)).1 w hw_U'' 0 1
      rw [hp1, ricci4_pullback_on hU''_open hU_open (fun _ hy => hy.2)
        hht_cd3.contDiffOn
        (fun p q => ((hM_cd p q).of_le h2_le_sm).mono fun _ hz => hz.1)
        (fun z hz => (isLorentzian_jetDoubleNullMetric4
          (fun _ _ => collarOmega0_pos _ _ _) z hz).isSymm)
        hw_U''
        (by rw [det_jacobianMat4_halfTurnPolar4]; exact isUnit_one)
        (isUnit_iff_ne_zero.mpr (hM_det _ hw_U''.2)) 0 1]
      rw [jacobianMat4_halfTurnPolar4 w]
      simp [Fin.sum_univ_four]; rfl
    unfold unitKerrStatW1Init
    have his_w : collarInitSlice4 1 w = w := collarInitSlice4_eq_self hw0 hw1
    have his_hw : collarInitSlice4 1 (halfTurnPolar4 w) = halfTurnPolar4 w :=
      collarInitSlice4_eq_self (by simp [halfTurnPolar4, hw0]) (by simp [halfTurnPolar4, hw1])
    rw [his_w, his_hw, hric_eq]
  have hw1_st : ∀ w ∈ annulusCylH4 0 2 (1 / 4 : ℝ), w 0 = 0 → w 1 = 1 →
      unitKerrStatW1Init b hb true w = unitKerrStatW1Init b hb false (stereoTransition4 w) := by
    intro w hw hw0 hw1
    let Wa := annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ)
    have hWa_open : IsOpen Wa := isOpen_annulusCylH4 _ _ _
    have hw_Wa : w ∈ Wa := ⟨⟨⟨by rw [hw1]; norm_num, by rw [hw1]; norm_num⟩, hw.1.2⟩, hw.2⟩
    let J₀N := (unitKerrZeroWJet b hb true).toStage2
    let J₀S := (unitKerrZeroWJet b hb false).toStage2
    obtain ⟨hUN_open, hHN_mem, hMN_cd, hMN_det⟩ := contDiffOn_unitKerrZeroWJet_toStage2 b hb true
    obtain ⟨hUS_open, hHS_mem, hMS_cd, hMS_det⟩ := contDiffOn_unitKerrZeroWJet_toStage2 b hb false
    have hρ_ne : ∀ y ∈ Wa, (y 2) ^ 2 + (y 3) ^ 2 ≠ 0 := fun y hy => ne_of_gt (by linarith [hy.2])
    let U' := {y ∈ Wa ∩ jetDoubleNullDomain4 0 2 J₀N |
      stereoTransition4 y ∈ jetDoubleNullDomain4 0 2 J₀S}
    have hU'_open : IsOpen U' := by
      rw [isOpen_iff_mem_nhds]
      rintro y ⟨⟨hyWa, hyN⟩, hyS⟩
      have hst_cont : ContinuousAt stereoTransition4 y :=
        (contDiffOn_stereoTransition4 (r := (1 : WithTop ℕ∞)).continuousOn).continuousAt
          ((isOpen_ne_fun (((coordCLM4 2).continuous.pow 2).add ((coordCLM4 3).continuous.pow 2))
            continuous_const).mem_nhds (hρ_ne y hyWa))
      exact Filter.inter_mem
        (Filter.inter_mem (hWa_open.mem_nhds hyWa) (hUN_open.mem_nhds hyN))
        (hst_cont.preimage_mem_nhds (hUS_open.mem_nhds hyS))
    have hsw_cyl : stereoTransition4 w ∈ cylH4 0 2 :=
      (stereoTransition4_mem_cylH4_of_annulus hw).1
    have hw_U' : w ∈ U' :=
      ⟨⟨hw_Wa, hHN_mem w hw.1 hw0⟩,
       hHS_mem (stereoTransition4 w) hsw_cyl (by simp [stereoTransition4, hw0])⟩
    have hpb : ∀ y ∈ U',
        jetDoubleNullMetric4 J₀N y =
          pullbackSym2_4 stereoTransition4 (jetDoubleNullMetric4 J₀S) y := by
      intro y hy
      rw [pullback_stereoTransition4_jetDoubleNullMetric4_eq _ (hρ_ne y hy.1.1)]
      exact jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 (W := Wa)
        (fun z hz => ⟨by simpa [cylH4, projH4_eq_mkVec4] using hz.1,
          by simpa [projH4_eq_mkVec4] using hz.2⟩)
        (jetDataEqOn4_toStage2_stereoPullback h0_st) y hy.1.1
    have h2_le_sm : (2 : WithTop ℕ∞) ≤ smoothOrder := WithTop.coe_le_coe.mpr le_top
    have hric_eq : ricci4 (jetDoubleNullMetric4 J₀N) w 0 1 =
        ricci4 (jetDoubleNullMetric4 J₀S) (stereoTransition4 w) 0 1 := by
      have hp1 := (ricci4_and_pderiv4_eq_on_open hU'_open hpb).1 w hw_U' 0 1
      rw [hp1, ricci4_pullback_on hU'_open hUS_open (fun _ hy => hy.2)
        ((contDiffOn_stereoTransition4 (r := (3 : WithTop ℕ∞))).mono
          fun y (hy : y ∈ U') => hρ_ne y hy.1.1)
        (fun p q => ((hMS_cd p q).of_le h2_le_sm).mono fun _ hz => hz.1)
        (fun z hz => (isLorentzian_jetDoubleNullMetric4
          (fun _ _ => collarOmega0_pos _ _ _) z hz).isSymm)
        hw_U'
        (isUnit_iff_ne_zero.mpr (by
          rw [det_jacobianMat4_stereoTransition4 (hρ_ne w hw_Wa)]
          exact div_ne_zero (by norm_num) (pow_ne_zero 2 (hρ_ne w hw_Wa))))
        (isUnit_iff_ne_zero.mpr (hMS_det _ hw_U'.2)) 0 1]
      rw [jacobianMat4_stereoTransition4 (hρ_ne w hw_Wa)]
      simp [Fin.sum_univ_four]; rfl
    unfold unitKerrStatW1Init
    have his_w : collarInitSlice4 1 w = w := collarInitSlice4_eq_self hw0 hw1
    have his_sw : collarInitSlice4 1 (stereoTransition4 w) = stereoTransition4 w :=
      collarInitSlice4_eq_self (by simp [stereoTransition4, hw0])
        (by simp [stereoTransition4, hw1])
    rw [his_w, his_sw, hric_eq]
  have hw1_cd20 : ∀ c : Bool,
      ContDiffOn ℝ (((20 + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) (unitKerrStatW1Init b hb c) (cylH4 0 2) :=
    fun c => (contDiffOn_unitKerrStatW1Init b hb c).of_le (WithTop.coe_le_coe.mpr le_top)
  have hres := unitKerrCubicCollarJet_compat b hb hw1_cd20 hw1_ht hw1_st
  dsimp only at hres
  have h_eq : ∀ c : Bool,
      doubleNullCubicCollarJet4 (r := 20)
        (horizonOutgoingSliceData4 (by norm_num : (1 : ℝ) ∈ Ioo (0 : ℝ) 2) zero_lt_one
          (le_of_lt (abs_unitKerrSpin_lt_one hb)) c)
        (hw1_cd20 c) (fun _ => 0) = unitKerrVacJet b hb c :=
    fun c => doubleNullCubicCollarJet4_r_irrel _ _ _ _ _
  simp_rw [h_eq] at hres
  exact hres

/-- 9-scalar `Sym2Killing` synthesis `F(L_a, L_d)` from planar covariant symmetric 2-tensor
components `(F22, F23, F33)` in stereographic chart `c`. -/
def killingChartOfPlanar (c : Bool) (F22 F23 F33 : Pt2 → ℝ) (a d : Fin 3) (p : Pt2) : ℝ :=
  killVecX c a p * killVecX c d p * F22 p +
    (killVecX c a p * killVecY c d p + killVecY c a p * killVecX c d p) * F23 p +
    killVecY c a p * killVecY c d p * F33 p

/-- Planar `(2, 2)` component extraction from a 9-scalar `Sym2Killing` chart family `T`. -/
def planar22OfKilling (c : Bool) (T : Fin 3 → Fin 3 → Pt2 → ℝ) (p : Pt2) : ℝ :=
  (16 / (1 + normSq2 p) ^ 4) *
    ∑ a : Fin 3, ∑ d : Fin 3, killVecX c a p * killVecX c d p * T a d p

/-- Planar `(2, 3)` component extraction from a 9-scalar `Sym2Killing` chart family `T`. -/
def planar23OfKilling (c : Bool) (T : Fin 3 → Fin 3 → Pt2 → ℝ) (p : Pt2) : ℝ :=
  (16 / (1 + normSq2 p) ^ 4) *
    ∑ a : Fin 3, ∑ d : Fin 3,
      (1 / 2 : ℝ) * (killVecX c a p * killVecY c d p + killVecY c a p * killVecX c d p) * T a d p

/-- Planar `(3, 3)` component extraction from a 9-scalar `Sym2Killing` chart family `T`. -/
def planar33OfKilling (c : Bool) (T : Fin 3 → Fin 3 → Pt2 → ℝ) (p : Pt2) : ℝ :=
  (16 / (1 + normSq2 p) ^ 4) *
    ∑ a : Fin 3, ∑ d : Fin 3, killVecY c a p * killVecY c d p * T a d p

lemma planarOfKilling_killingChartOfPlanar (c : Bool) (F22 F23 F33 : Pt2 → ℝ) (p : Pt2) :
    planar22OfKilling c (killingChartOfPlanar c F22 F23 F33) p = F22 p ∧
    planar23OfKilling c (killingChartOfPlanar c F22 F23 F33) p = F23 p ∧
    planar33OfKilling c (killingChartOfPlanar c F22 F23 F33) p = F33 p := by
  obtain ⟨hXX, hXY, hYY⟩ := sum_killVec_orthog c p
  have h1p : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  unfold planar22OfKilling planar23OfKilling planar33OfKilling killingChartOfPlanar
  simp only [Fin.sum_univ_three] at hXX hXY hYY ⊢
  refine ⟨?_, ?_, ?_⟩
  · have h :
        killVecX c 0 p * killVecX c 0 p * (killVecX c 0 p * killVecX c 0 p * F22 p + (killVecX c 0 p * killVecY c 0 p + killVecY c 0 p * killVecX c 0 p) * F23 p + killVecY c 0 p * killVecY c 0 p * F33 p) +
        killVecX c 0 p * killVecX c 1 p * (killVecX c 0 p * killVecX c 1 p * F22 p + (killVecX c 0 p * killVecY c 1 p + killVecY c 0 p * killVecX c 1 p) * F23 p + killVecY c 0 p * killVecY c 1 p * F33 p) +
        killVecX c 0 p * killVecX c 2 p * (killVecX c 0 p * killVecX c 2 p * F22 p + (killVecX c 0 p * killVecY c 2 p + killVecY c 0 p * killVecX c 2 p) * F23 p + killVecY c 0 p * killVecY c 2 p * F33 p) +
        (killVecX c 1 p * killVecX c 0 p * (killVecX c 1 p * killVecX c 0 p * F22 p + (killVecX c 1 p * killVecY c 0 p + killVecY c 1 p * killVecX c 0 p) * F23 p + killVecY c 1 p * killVecY c 0 p * F33 p) +
         killVecX c 1 p * killVecX c 1 p * (killVecX c 1 p * killVecX c 1 p * F22 p + (killVecX c 1 p * killVecY c 1 p + killVecY c 1 p * killVecX c 1 p) * F23 p + killVecY c 1 p * killVecY c 1 p * F33 p) +
         killVecX c 1 p * killVecX c 2 p * (killVecX c 1 p * killVecX c 2 p * F22 p + (killVecX c 1 p * killVecY c 2 p + killVecY c 1 p * killVecX c 2 p) * F23 p + killVecY c 1 p * killVecY c 2 p * F33 p)) +
        (killVecX c 2 p * killVecX c 0 p * (killVecX c 2 p * killVecX c 0 p * F22 p + (killVecX c 2 p * killVecY c 0 p + killVecY c 2 p * killVecX c 0 p) * F23 p + killVecY c 2 p * killVecY c 0 p * F33 p) +
         killVecX c 2 p * killVecX c 1 p * (killVecX c 2 p * killVecX c 1 p * F22 p + (killVecX c 2 p * killVecY c 1 p + killVecY c 2 p * killVecX c 1 p) * F23 p + killVecY c 2 p * killVecY c 1 p * F33 p) +
         killVecX c 2 p * killVecX c 2 p * (killVecX c 2 p * killVecX c 2 p * F22 p + (killVecX c 2 p * killVecY c 2 p + killVecY c 2 p * killVecX c 2 p) * F23 p + killVecY c 2 p * killVecY c 2 p * F33 p)) =
        ((killVecX c 0 p) ^ 2 + (killVecX c 1 p) ^ 2 + (killVecX c 2 p) ^ 2) ^ 2 * F22 p +
        2 * ((killVecX c 0 p) ^ 2 + (killVecX c 1 p) ^ 2 + (killVecX c 2 p) ^ 2) *
          (killVecX c 0 p * killVecY c 0 p + killVecX c 1 p * killVecY c 1 p + killVecX c 2 p * killVecY c 2 p) * F23 p +
        (killVecX c 0 p * killVecY c 0 p + killVecX c 1 p * killVecY c 1 p + killVecX c 2 p * killVecY c 2 p) ^ 2 * F33 p := by ring
    rw [h, hXX, hXY]; field_simp [h1p]; ring
  · have h :
        1 / 2 * (killVecX c 0 p * killVecY c 0 p + killVecY c 0 p * killVecX c 0 p) * (killVecX c 0 p * killVecX c 0 p * F22 p + (killVecX c 0 p * killVecY c 0 p + killVecY c 0 p * killVecX c 0 p) * F23 p + killVecY c 0 p * killVecY c 0 p * F33 p) +
        1 / 2 * (killVecX c 0 p * killVecY c 1 p + killVecY c 0 p * killVecX c 1 p) * (killVecX c 0 p * killVecX c 1 p * F22 p + (killVecX c 0 p * killVecY c 1 p + killVecY c 0 p * killVecX c 1 p) * F23 p + killVecY c 0 p * killVecY c 1 p * F33 p) +
        1 / 2 * (killVecX c 0 p * killVecY c 2 p + killVecY c 0 p * killVecX c 2 p) * (killVecX c 0 p * killVecX c 2 p * F22 p + (killVecX c 0 p * killVecY c 2 p + killVecY c 0 p * killVecX c 2 p) * F23 p + killVecY c 0 p * killVecY c 2 p * F33 p) +
        (1 / 2 * (killVecX c 1 p * killVecY c 0 p + killVecY c 1 p * killVecX c 0 p) * (killVecX c 1 p * killVecX c 0 p * F22 p + (killVecX c 1 p * killVecY c 0 p + killVecY c 1 p * killVecX c 0 p) * F23 p + killVecY c 1 p * killVecY c 0 p * F33 p) +
         1 / 2 * (killVecX c 1 p * killVecY c 1 p + killVecY c 1 p * killVecX c 1 p) * (killVecX c 1 p * killVecX c 1 p * F22 p + (killVecX c 1 p * killVecY c 1 p + killVecY c 1 p * killVecX c 1 p) * F23 p + killVecY c 1 p * killVecY c 1 p * F33 p) +
         1 / 2 * (killVecX c 1 p * killVecY c 2 p + killVecY c 1 p * killVecX c 2 p) * (killVecX c 1 p * killVecX c 2 p * F22 p + (killVecX c 1 p * killVecY c 2 p + killVecY c 1 p * killVecX c 2 p) * F23 p + killVecY c 1 p * killVecY c 2 p * F33 p)) +
        (1 / 2 * (killVecX c 2 p * killVecY c 0 p + killVecY c 2 p * killVecX c 0 p) * (killVecX c 2 p * killVecX c 0 p * F22 p + (killVecX c 2 p * killVecY c 0 p + killVecY c 2 p * killVecX c 0 p) * F23 p + killVecY c 2 p * killVecY c 0 p * F33 p) +
         1 / 2 * (killVecX c 2 p * killVecY c 1 p + killVecY c 2 p * killVecX c 1 p) * (killVecX c 2 p * killVecX c 1 p * F22 p + (killVecX c 2 p * killVecY c 1 p + killVecY c 2 p * killVecX c 1 p) * F23 p + killVecY c 2 p * killVecY c 1 p * F33 p) +
         1 / 2 * (killVecX c 2 p * killVecY c 2 p + killVecY c 2 p * killVecX c 2 p) * (killVecX c 2 p * killVecX c 2 p * F22 p + (killVecX c 2 p * killVecY c 2 p + killVecY c 2 p * killVecX c 2 p) * F23 p + killVecY c 2 p * killVecY c 2 p * F33 p)) =
        ((killVecX c 0 p) ^ 2 + (killVecX c 1 p) ^ 2 + (killVecX c 2 p) ^ 2) *
          (killVecX c 0 p * killVecY c 0 p + killVecX c 1 p * killVecY c 1 p + killVecX c 2 p * killVecY c 2 p) * F22 p +
        (((killVecX c 0 p) ^ 2 + (killVecX c 1 p) ^ 2 + (killVecX c 2 p) ^ 2) *
          ((killVecY c 0 p) ^ 2 + (killVecY c 1 p) ^ 2 + (killVecY c 2 p) ^ 2) +
         (killVecX c 0 p * killVecY c 0 p + killVecX c 1 p * killVecY c 1 p + killVecX c 2 p * killVecY c 2 p) ^ 2) * F23 p +
        ((killVecY c 0 p) ^ 2 + (killVecY c 1 p) ^ 2 + (killVecY c 2 p) ^ 2) *
          (killVecX c 0 p * killVecY c 0 p + killVecX c 1 p * killVecY c 1 p + killVecX c 2 p * killVecY c 2 p) * F33 p := by ring
    rw [h, hXX, hXY, hYY]; field_simp [h1p]; ring
  · have h :
        killVecY c 0 p * killVecY c 0 p * (killVecX c 0 p * killVecX c 0 p * F22 p + (killVecX c 0 p * killVecY c 0 p + killVecY c 0 p * killVecX c 0 p) * F23 p + killVecY c 0 p * killVecY c 0 p * F33 p) +
        killVecY c 0 p * killVecY c 1 p * (killVecX c 0 p * killVecX c 1 p * F22 p + (killVecX c 0 p * killVecY c 1 p + killVecY c 0 p * killVecX c 1 p) * F23 p + killVecY c 0 p * killVecY c 1 p * F33 p) +
        killVecY c 0 p * killVecY c 2 p * (killVecX c 0 p * killVecX c 2 p * F22 p + (killVecX c 0 p * killVecY c 2 p + killVecY c 0 p * killVecX c 2 p) * F23 p + killVecY c 0 p * killVecY c 2 p * F33 p) +
        (killVecY c 1 p * killVecY c 0 p * (killVecX c 1 p * killVecX c 0 p * F22 p + (killVecX c 1 p * killVecY c 0 p + killVecY c 1 p * killVecX c 0 p) * F23 p + killVecY c 1 p * killVecY c 0 p * F33 p) +
         killVecY c 1 p * killVecY c 1 p * (killVecX c 1 p * killVecX c 1 p * F22 p + (killVecX c 1 p * killVecY c 1 p + killVecY c 1 p * killVecX c 1 p) * F23 p + killVecY c 1 p * killVecY c 1 p * F33 p) +
         killVecY c 1 p * killVecY c 2 p * (killVecX c 1 p * killVecX c 2 p * F22 p + (killVecX c 1 p * killVecY c 2 p + killVecY c 1 p * killVecX c 2 p) * F23 p + killVecY c 1 p * killVecY c 2 p * F33 p)) +
        (killVecY c 2 p * killVecY c 0 p * (killVecX c 2 p * killVecX c 0 p * F22 p + (killVecX c 2 p * killVecY c 0 p + killVecY c 2 p * killVecX c 0 p) * F23 p + killVecY c 2 p * killVecY c 0 p * F33 p) +
         killVecY c 2 p * killVecY c 1 p * (killVecX c 2 p * killVecX c 1 p * F22 p + (killVecX c 2 p * killVecY c 1 p + killVecY c 2 p * killVecX c 1 p) * F23 p + killVecY c 2 p * killVecY c 1 p * F33 p) +
         killVecY c 2 p * killVecY c 2 p * (killVecX c 2 p * killVecX c 2 p * F22 p + (killVecX c 2 p * killVecY c 2 p + killVecY c 2 p * killVecX c 2 p) * F23 p + killVecY c 2 p * killVecY c 2 p * F33 p)) =
        (killVecX c 0 p * killVecY c 0 p + killVecX c 1 p * killVecY c 1 p + killVecX c 2 p * killVecY c 2 p) ^ 2 * F22 p +
        2 * ((killVecY c 0 p) ^ 2 + (killVecY c 1 p) ^ 2 + (killVecY c 2 p) ^ 2) *
          (killVecX c 0 p * killVecY c 0 p + killVecX c 1 p * killVecY c 1 p + killVecX c 2 p * killVecY c 2 p) * F23 p +
        ((killVecY c 0 p) ^ 2 + (killVecY c 1 p) ^ 2 + (killVecY c 2 p) ^ 2) ^ 2 * F33 p := by ring
    rw [h, hXY, hYY]; field_simp [h1p]; ring

lemma kerrHorTrace_killingChartOfPlanar (b : ℝ) (c : Bool) (F22 F23 F33 : Pt2 → ℝ) (p : Pt2) :
    (∑ a : Fin 3, ∑ d : Fin 3,
      kerrHorTraceCoeffChart b a d c p * killingChartOfPlanar c F22 F23 F33 a d p) =
    unitKerrHorInv22 b p * F22 p + 2 * unitKerrHorInv23 b p * F23 p +
      unitKerrHorInv33 b p * F33 p := by
  obtain ⟨h1, h2, h3⟩ := planarOfKilling_killingChartOfPlanar c F22 F23 F33 p
  have hexp : (∑ a : Fin 3, ∑ d : Fin 3,
      kerrHorTraceCoeffChart b a d c p * killingChartOfPlanar c F22 F23 F33 a d p) =
      unitKerrHorInv22 b p * planar22OfKilling c (killingChartOfPlanar c F22 F23 F33) p +
      2 * unitKerrHorInv23 b p * planar23OfKilling c (killingChartOfPlanar c F22 F23 F33) p +
      unitKerrHorInv33 b p * planar33OfKilling c (killingChartOfPlanar c F22 F23 F33) p := by
    unfold kerrHorTraceCoeffChart planar22OfKilling planar23OfKilling planar33OfKilling
    simp only [Fin.sum_univ_three]; ring
  rw [hexp, h1, h2, h3]

lemma planarOfKilling_stereoTransition2 (T : Sym2KillingL) {p : Pt2} (hp : normSq2 p ≠ 0) :
    let T_c := fun (c : Bool) (a d : Fin 3) => (T a d).chart c
    let p' := stereoTransition2 p
    let j11 := stereoJac2D11 p
    let j12 := stereoJac2D12 p
    j11 ^ 2 * planar22OfKilling false (T_c false) p' +
      2 * j11 * j12 * planar23OfKilling false (T_c false) p' +
      j12 ^ 2 * planar33OfKilling false (T_c false) p' =
      planar22OfKilling true (T_c true) p ∧
    j11 * j12 * planar22OfKilling false (T_c false) p' +
      (j12 ^ 2 - j11 ^ 2) * planar23OfKilling false (T_c false) p' -
      j11 * j12 * planar33OfKilling false (T_c false) p' =
      planar23OfKilling true (T_c true) p ∧
    j12 ^ 2 * planar22OfKilling false (T_c false) p' -
      2 * j11 * j12 * planar23OfKilling false (T_c false) p' +
      j11 ^ 2 * planar33OfKilling false (T_c false) p' =
      planar33OfKilling true (T_c true) p := by
  intro T_c p' j11 j12
  obtain ⟨horth, hconf2⟩ := stereoJac2D_orthog hp
  have h1p : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have h1p' : 1 + normSq2 p' ≠ 0 := one_add_normSq2_ne_zero p'
  have hconf4 : (16 / (1 + normSq2 p') ^ 4) * (j11 ^ 2 + j12 ^ 2) ^ 2 =
      16 / (1 + normSq2 p) ^ 4 := by
    rw [horth]
    have hsq := congrArg (fun x => x ^ 2) hconf2
    calc (16 / (1 + normSq2 p') ^ 4) * (1 / (normSq2 p) ^ 2) ^ 2
        = ((4 / (1 + normSq2 p') ^ 2) * (1 / (normSq2 p) ^ 2)) ^ 2 := by field_simp [h1p', hp]; ring
      _ = (4 / (1 + normSq2 p) ^ 2) ^ 2 := hsq
      _ = 16 / (1 + normSq2 p) ^ 4 := by field_simp [h1p]; ring
  have hk : ∀ a : Fin 3,
      killVecX false a p' = j11 * killVecX true a p + j12 * killVecY true a p ∧
      killVecY false a p' = j12 * killVecX true a p - j11 * killVecY true a p :=
    fun a => killVec_stereoTransition2 a hp
  have htr : ∀ a d : Fin 3, T_c false a d p' = T_c true a d p :=
    fun a d => (T a d).transition p hp
  unfold planar22OfKilling planar23OfKilling planar33OfKilling
  simp_rw [htr, (hk _).1, (hk _).2]
  refine ⟨?_, ?_, ?_⟩
  · calc j11 ^ 2 * ((16 / (1 + normSq2 p') ^ 4) * ∑ a : Fin 3, ∑ d : Fin 3,
            (j11 * killVecX true a p + j12 * killVecY true a p) *
              (j11 * killVecX true d p + j12 * killVecY true d p) * T_c true a d p) +
          2 * j11 * j12 * ((16 / (1 + normSq2 p') ^ 4) * ∑ a : Fin 3, ∑ d : Fin 3,
            (1 / 2 : ℝ) * ((j11 * killVecX true a p + j12 * killVecY true a p) *
              (j12 * killVecX true d p - j11 * killVecY true d p) +
              (j12 * killVecX true a p - j11 * killVecY true a p) *
              (j11 * killVecX true d p + j12 * killVecY true d p)) * T_c true a d p) +
          j12 ^ 2 * ((16 / (1 + normSq2 p') ^ 4) * ∑ a : Fin 3, ∑ d : Fin 3,
            (j12 * killVecX true a p - j11 * killVecY true a p) *
              (j12 * killVecX true d p - j11 * killVecY true d p) * T_c true a d p)
        = ((16 / (1 + normSq2 p') ^ 4) * (j11 ^ 2 + j12 ^ 2) ^ 2) *
            ∑ a : Fin 3, ∑ d : Fin 3, killVecX true a p * killVecX true d p * T_c true a d p := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by ring
      _ = _ := by rw [hconf4]
  · calc j11 * j12 * ((16 / (1 + normSq2 p') ^ 4) * ∑ a : Fin 3, ∑ d : Fin 3,
            (j11 * killVecX true a p + j12 * killVecY true a p) *
              (j11 * killVecX true d p + j12 * killVecY true d p) * T_c true a d p) +
          (j12 ^ 2 - j11 ^ 2) * ((16 / (1 + normSq2 p') ^ 4) * ∑ a : Fin 3, ∑ d : Fin 3,
            (1 / 2 : ℝ) * ((j11 * killVecX true a p + j12 * killVecY true a p) *
              (j12 * killVecX true d p - j11 * killVecY true d p) +
              (j12 * killVecX true a p - j11 * killVecY true a p) *
              (j11 * killVecX true d p + j12 * killVecY true d p)) * T_c true a d p) -
          j11 * j12 * ((16 / (1 + normSq2 p') ^ 4) * ∑ a : Fin 3, ∑ d : Fin 3,
            (j12 * killVecX true a p - j11 * killVecY true a p) *
              (j12 * killVecX true d p - j11 * killVecY true d p) * T_c true a d p)
        = ((16 / (1 + normSq2 p') ^ 4) * (j11 ^ 2 + j12 ^ 2) ^ 2) *
            ∑ a : Fin 3, ∑ d : Fin 3,
              (1 / 2 : ℝ) * (killVecX true a p * killVecY true d p +
                killVecY true a p * killVecX true d p) * T_c true a d p := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by ring
      _ = _ := by rw [hconf4]
  · calc j12 ^ 2 * ((16 / (1 + normSq2 p') ^ 4) * ∑ a : Fin 3, ∑ d : Fin 3,
            (j11 * killVecX true a p + j12 * killVecY true a p) *
              (j11 * killVecX true d p + j12 * killVecY true d p) * T_c true a d p) -
          2 * j11 * j12 * ((16 / (1 + normSq2 p') ^ 4) * ∑ a : Fin 3, ∑ d : Fin 3,
            (1 / 2 : ℝ) * ((j11 * killVecX true a p + j12 * killVecY true a p) *
              (j12 * killVecX true d p - j11 * killVecY true d p) +
              (j12 * killVecX true a p - j11 * killVecY true a p) *
              (j11 * killVecX true d p + j12 * killVecY true d p)) * T_c true a d p) +
          j11 ^ 2 * ((16 / (1 + normSq2 p') ^ 4) * ∑ a : Fin 3, ∑ d : Fin 3,
            (j12 * killVecX true a p - j11 * killVecY true a p) *
              (j12 * killVecX true d p - j11 * killVecY true d p) * T_c true a d p)
        = ((16 / (1 + normSq2 p') ^ 4) * (j11 ^ 2 + j12 ^ 2) ^ 2) *
            ∑ a : Fin 3, ∑ d : Fin 3, killVecY true a p * killVecY true d p * T_c true a d p := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by ring
      _ = _ := by rw [hconf4]

lemma killingChartOfPlanar_stereoTransition2
    (F22 F23 F33 : Bool → Pt2 → ℝ) (a d : Fin 3) {p : Pt2} (hp : normSq2 p ≠ 0)
    (h22 : F22 true p =
      (stereoJac2D11 p) ^ 2 * F22 false (stereoTransition2 p) +
        2 * stereoJac2D11 p * stereoJac2D12 p * F23 false (stereoTransition2 p) +
        (stereoJac2D12 p) ^ 2 * F33 false (stereoTransition2 p))
    (h23 : F23 true p =
      stereoJac2D11 p * stereoJac2D12 p * F22 false (stereoTransition2 p) +
        ((stereoJac2D12 p) ^ 2 - (stereoJac2D11 p) ^ 2) * F23 false (stereoTransition2 p) -
        stereoJac2D11 p * stereoJac2D12 p * F33 false (stereoTransition2 p))
    (h33 : F33 true p =
      (stereoJac2D12 p) ^ 2 * F22 false (stereoTransition2 p) -
        2 * stereoJac2D11 p * stereoJac2D12 p * F23 false (stereoTransition2 p) +
        (stereoJac2D11 p) ^ 2 * F33 false (stereoTransition2 p)) :
    killingChartOfPlanar false (F22 false) (F23 false) (F33 false) a d (stereoTransition2 p) =
      killingChartOfPlanar true (F22 true) (F23 true) (F33 true) a d p := by
  unfold killingChartOfPlanar
  rw [(killVec_stereoTransition2 a hp).1, (killVec_stereoTransition2 a hp).2,
      (killVec_stereoTransition2 d hp).1, (killVec_stereoTransition2 d hp).2,
      h22, h23, h33]
  ring

lemma planarOfKilling_halfTurn2 (c : Bool) (T : Sym2KillingL)
    (hT : ∀ a d : Fin 3, SmoothSphereFn.halfTurnLinear (T a d) =
      (killHalfTurnSign a * killHalfTurnSign d) • T a d) (p : Pt2) :
    let T_c := fun a d => (T a d).chart c
    planar22OfKilling c T_c (halfTurn2 p) = planar22OfKilling c T_c p ∧
    planar23OfKilling c T_c (halfTurn2 p) = planar23OfKilling c T_c p ∧
    planar33OfKilling c T_c (halfTurn2 p) = planar33OfKilling c T_c p := by
  intro T_c
  have hn : normSq2 (halfTurn2 p) = normSq2 p := by
    unfold halfTurn2 normSq2; dsimp; ring
  have hTp : ∀ a d : Fin 3, T_c a d (halfTurn2 p) =
      (killHalfTurnSign a * killHalfTurnSign d) * T_c a d p := fun a d => by
    have h := congrFun (congrArg (fun f => f.chart c) (hT a d)) p
    simpa [T_c] using h
  have hsign2 : ∀ j : Fin 3, (killHalfTurnSign j) ^ 2 = 1 := fun j => by
    fin_cases j <;> simp [killHalfTurnSign]
  unfold planar22OfKilling planar23OfKilling planar33OfKilling
  rw [hn]
  simp_rw [hTp, (killVec_halfTurn2 c _ p).1, (killVec_halfTurn2 c _ p).2]
  refine ⟨?_, ?_, ?_⟩ <;>
    (congr 1; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_)
  · linear_combination (killHalfTurnSign d ^ 2 * killVecX c a p * killVecX c d p * T_c a d p) * hsign2 a +
      (killVecX c a p * killVecX c d p * T_c a d p) * hsign2 d
  · linear_combination
      ((1 / 2 : ℝ) * killHalfTurnSign d ^ 2 *
        (killVecX c a p * killVecY c d p + killVecY c a p * killVecX c d p) * T_c a d p) * hsign2 a +
      ((1 / 2 : ℝ) * (killVecX c a p * killVecY c d p + killVecY c a p * killVecX c d p) * T_c a d p) * hsign2 d
  · linear_combination (killHalfTurnSign d ^ 2 * killVecY c a p * killVecY c d p * T_c a d p) * hsign2 a +
      (killVecY c a p * killVecY c d p * T_c a d p) * hsign2 d

lemma killingChartOfPlanar_halfTurn2 (c : Bool) (F22 F23 F33 : Pt2 → ℝ) (a d : Fin 3) (p : Pt2)
    (h22 : F22 (halfTurn2 p) = F22 p) (h23 : F23 (halfTurn2 p) = F23 p)
    (h33 : F33 (halfTurn2 p) = F33 p) :
    killingChartOfPlanar c F22 F23 F33 a d (halfTurn2 p) =
      (killHalfTurnSign a * killHalfTurnSign d) * killingChartOfPlanar c F22 F23 F33 a d p := by
  unfold killingChartOfPlanar
  rw [(killVec_halfTurn2 c a p).1, (killVec_halfTurn2 c a p).2,
      (killVec_halfTurn2 c d p).1, (killVec_halfTurn2 c d p).2, h22, h23, h33]
  ring

end TruthMines.SubextremalKerrHorizonGluing
