module

public import TruthMines.Results.InverseGaloisOverQ.AutSigmaBeta2

/-!
# Base Weyl Automorphism `sigmaL2448 : L2448 →ₐ[ℚ] L2448` (`L2`)
-/

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

@[expose] public section

namespace TruthMines.Results.InverseGaloisOverQ

open Polynomial

lemma cert_L2 :
    (forcePoly2DS mtOk18 fun mt =>
     forceInt dZk18 fun d =>
     forcePoly2DS (dzkSigmaPoly2D c6Ok18) fun p6 =>
     forcePoly2DS (dzkSigmaPoly2D c4Ok18) fun p4 =>
     forcePoly2DS (dzkSigmaPoly2D c2Ok18) fun p2 =>
     forcePoly2DS (dzkSigmaPoly2D c0Ok18) fun p0 =>
     forcePoly2DS (poly3DScaleZ d cSb8Ok18) fun s0 =>
     forcePoly2DS (poly3DAdd s0 (ok18Kron2DShiftMt mt 8 p6 cSb6Ok18)) fun s1 =>
     forcePoly2DS (poly3DAdd s1 (ok18Kron2DShiftMt mt 8 p4 cSb4Ok18)) fun s2 =>
     forcePoly2DS (poly3DAdd s2 (ok18Kron2DShiftMt mt 8 p2 cSb2Ok18)) fun s3 =>
     forcePoly2DS (poly3DAdd s3 (ok18Kron2DShiftMt mt 8 p0 dlOk18)) fun s4 =>
     poly3DAllZeroFast (l2448RedFused s4)) = true := by
  decide +kernel

noncomputable def sigBetaL : L2448 :=
  evalL2448 cSbetaOk18 * (evalL2448 dlOk18)⁻¹

lemma evalL2448_cSb2 : evalL2448 cSb2Ok18 = sigBetaL ^ 2 * evalL2448 dlOk18 := by
  set D := evalL2448 dlOk18
  have hD : D ≠ 0 := evalL2448_dlOk18_ne_zero
  have hs1 : evalL2448 cSbetaOk18 = sigBetaL * D := (inv_mul_cancel_right₀ hD _).symm
  have h := cert2D_mul_dl_of_subCheckV8 (by decide) (by decide) (by decide) cert_sb2
  apply mul_right_cancel₀ hD
  calc evalL2448 cSb2Ok18 * D = evalL2448 cSbetaOk18 * evalL2448 cSbetaOk18 := h.symm
    _ = (sigBetaL * D) * (sigBetaL * D) := by rw [hs1]
    _ = (sigBetaL ^ 2 * D) * D := by ring

lemma evalL2448_cSb4 : evalL2448 cSb4Ok18 = sigBetaL ^ 4 * evalL2448 dlOk18 := by
  set D := evalL2448 dlOk18
  have hD : D ≠ 0 := evalL2448_dlOk18_ne_zero
  have h := cert2D_mul_dl_of_subCheckV8 (by decide) (by decide) (by decide) cert_sb4
  apply mul_right_cancel₀ hD
  calc evalL2448 cSb4Ok18 * D = evalL2448 cSb2Ok18 * evalL2448 cSb2Ok18 := h.symm
    _ = (sigBetaL ^ 2 * D) * (sigBetaL ^ 2 * D) := by rw [evalL2448_cSb2]
    _ = (sigBetaL ^ 4 * D) * D := by ring

lemma evalL2448_cSb6 : evalL2448 cSb6Ok18 = sigBetaL ^ 6 * evalL2448 dlOk18 := by
  set D := evalL2448 dlOk18
  have hD : D ≠ 0 := evalL2448_dlOk18_ne_zero
  have h := cert2D_mul_dl_of_subCheckV8 (by decide) (by decide) (by decide) cert_sb6
  apply mul_right_cancel₀ hD
  calc evalL2448 cSb6Ok18 * D = evalL2448 cSb4Ok18 * evalL2448 cSb2Ok18 := h.symm
    _ = (sigBetaL ^ 4 * D) * (sigBetaL ^ 2 * D) := by rw [evalL2448_cSb4, evalL2448_cSb2]
    _ = (sigBetaL ^ 6 * D) * D := by ring

lemma evalL2448_cSb8 : evalL2448 cSb8Ok18 = sigBetaL ^ 8 * evalL2448 dlOk18 := by
  set D := evalL2448 dlOk18
  have hD : D ≠ 0 := evalL2448_dlOk18_ne_zero
  have h := cert2D_mul_dl_of_subCheckV8 (by decide) (by decide) (by decide) cert_sb8
  apply mul_right_cancel₀ hD
  calc evalL2448 cSb8Ok18 * D = evalL2448 cSb4Ok18 * evalL2448 cSb4Ok18 := h.symm
    _ = (sigBetaL ^ 4 * D) * (sigBetaL ^ 4 * D) := by rw [evalL2448_cSb4]
    _ = (sigBetaL ^ 8 * D) * D := by ring

lemma evalL2448_kron8_dzkSigma (v : List ℤ) {B : List (List (List ℤ))}
    (hv : valid2D 18 1 (dzkSigmaPoly2D v) = true) (hB : valid2D 17 8 B = true) :
    evalL2448 (ok18Kron2DFast 8 (dzkSigmaPoly2D v) B) =
      (dZk18 : L2448) * sigmaK18 (evalOk18 v) * evalL2448 B := by
  rw [evalL2448_ok18Kron2DFast (dzkSigmaPoly2D v) B hv hB
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    evalL2448_dzkSigmaPoly2D]

theorem eval_h8_sigBetaL : h8.eval₂ sigmaK18Hom sigBetaL = 0 := by
  have hcert := cert_L2
  simp only [forcePoly2DS_eq, forceInt_eq, ok18Kron2DShiftMt_eq] at hcert
  have hz := evalL2448_zero_of_l2448RedFused hcert
  simp only [evalL2448_poly3DAdd, evalL2448_poly3DScaleZ] at hz
  rw [evalL2448_kron8_dzkSigma c6Ok18 (by decide) (by decide),
      evalL2448_kron8_dzkSigma c4Ok18 (by decide) (by decide),
      evalL2448_kron8_dzkSigma c2Ok18 (by decide) (by decide),
      evalL2448_kron8_dzkSigma c0Ok18 (by decide) (by decide),
      evalL2448_cSb8, evalL2448_cSb6, evalL2448_cSb4, evalL2448_cSb2] at hz
  rw [Polynomial.eval₂_eq_eval_map, h8_map_ringHom sigmaK18Hom, eval_toPoly]
  simp only [listEval, listEvalMap, id_eq]
  change sigmaK18 (evalOk18 c0Ok18) +
    sigBetaL * (0 + sigBetaL * (sigmaK18 (evalOk18 c2Ok18) +
    sigBetaL * (0 + sigBetaL * (sigmaK18 (evalOk18 c4Ok18) +
    sigBetaL * (0 + sigBetaL * (sigmaK18 (evalOk18 c6Ok18) +
    sigBetaL * (0 + sigBetaL * (1 + sigBetaL * 0)))))))) = 0
  have hd_ne : (dZk18 : L2448) ≠ 0 := Int.cast_ne_zero.mpr (by decide)
  apply mul_right_cancel₀ evalL2448_dlOk18_ne_zero
  apply mul_right_cancel₀ hd_ne
  linear_combination hz

noncomputable def sigmaE144Hom : E144 →+* L2448 :=
  AdjoinRoot.lift sigmaK18Hom sigBetaL eval_h8_sigBetaL

noncomputable def sigmaE144 : E144 →ₐ[ℚ] L2448 :=
  ratAlgHomOfRingHom sigmaE144Hom

@[simp] lemma sigmaE144_betaE : sigmaE144 betaE = sigBetaL :=
  AdjoinRoot.lift_root eval_h8_sigBetaL

lemma sigmaE144_algebraMap_K18 (x : K18) :
    sigmaE144 (algebraMap K18 E144 x) = sigmaK18 x :=
  AdjoinRoot.lift_of eval_h8_sigBetaL

lemma eval_g17E_sigma_aL : g17E.eval₂ sigmaE144Hom aL = 0 := by
  have hmul := congrArg (fun P : K18[X] => (P.map sigmaK18Hom).eval aL) X_sub_C_a18_mul_g17
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hmul
  have hs_a : sigmaK18Hom a18 = bL := sigmaK18_a18
  have hcomp : sigmaK18Hom.comp (algebraMap ℚ K18) = algebraMap ℚ L2448 :=
    RingHom.ext (ringHom_map_algebraMap_rat sigmaK18Hom)
  have haL_f18 : aeval aL f18 = 0 := by
    have hmap : aeval aL f18 = algebraMap K18 L2448 (aeval a18 f18) := by
      simpa [aL] using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ K18 L2448) a18 f18)
    rw [hmap, aeval_a18_f18, map_zero]
  rw [hs_a, Polynomial.map_map, hcomp, Polynomial.eval_map_algebraMap, haL_f18] at hmul
  have hg : (g17.map sigmaK18Hom).eval aL = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr bL_ne_aL.symm)
  rw [Polynomial.eval₂_eq_eval_map]
  change ((g17.map (algebraMap K18 E144)).map sigmaE144Hom).eval aL = 0
  rw [Polynomial.map_map]
  have hcomp2 : sigmaE144Hom.comp (algebraMap K18 E144) = sigmaK18Hom :=
    RingHom.ext sigmaE144_algebraMap_K18
  rw [hcomp2]
  exact hg

noncomputable def sigmaL2448Hom : L2448 →+* L2448 :=
  AdjoinRoot.lift sigmaE144Hom aL eval_g17E_sigma_aL

noncomputable def sigmaL2448 : L2448 →ₐ[ℚ] L2448 :=
  ratAlgHomOfRingHom sigmaL2448Hom

@[simp] lemma sigmaL2448_bL : sigmaL2448 bL = aL :=
  AdjoinRoot.lift_root eval_g17E_sigma_aL

lemma sigmaL2448_algebraMap_E144 (x : E144) :
    sigmaL2448 (algebraMap E144 L2448 x) = sigmaE144 x :=
  AdjoinRoot.lift_of eval_g17E_sigma_aL

lemma sigmaL2448_aL : sigmaL2448 aL = bL := by
  unfold aL
  rw [IsScalarTower.algebraMap_apply K18 E144 L2448, sigmaL2448_algebraMap_E144,
    sigmaE144_algebraMap_K18, sigmaK18_a18]

lemma sigmaL2448_betaL : sigmaL2448 betaL = sigBetaL := by
  unfold betaL
  rw [sigmaL2448_algebraMap_E144, sigmaE144_betaE]


end TruthMines.Results.InverseGaloisOverQ
