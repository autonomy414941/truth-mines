module

public import TruthMines.Results.InverseGaloisOverQ.AutTau3

/-!
# Unipotent Steinberg Generator `autTau : M4896 ≃ₐ[ℚ] M4896` (`L1`)
-/

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

@[expose] public section

namespace TruthMines.Results.InverseGaloisOverQ

open Polynomial

lemma cert_H0 :
    cert2DAddCheckPacked 15 cH1Ok18 cTb4Ok18 cA0TauOk18 dlOk18 = true := by
  decide +kernel

noncomputable def tauBL : L2448 :=
  evalL2448 cTaubOk18 * (evalL2448 dlOk18)⁻¹

theorem aeval_tauBL_f18 : aeval tauBL f18 = 0 := by
  set D : L2448 := evalL2448 dlOk18
  have hD : D ≠ 0 := evalL2448_dlOk18_ne_zero
  have ht1 : evalL2448 cTaubOk18 = tauBL * D :=
    (inv_mul_cancel_right₀ hD (evalL2448 cTaubOk18)).symm
  have h_tb2 := cert2D_mul_dl_of_subCheckPacked (by decide) (by decide) (by decide) cert_tb2
  have ht2 : evalL2448 cTb2Ok18 = tauBL ^ 2 * D := by
    apply mul_right_cancel₀ hD
    calc evalL2448 cTb2Ok18 * D = evalL2448 cTaubOk18 * evalL2448 cTaubOk18 := h_tb2.symm
      _ = (tauBL * D) * (tauBL * D) := by rw [ht1]
      _ = (tauBL ^ 2 * D) * D := by ring
  have h_tb3 := cert2D_mul_dl_of_subCheckPacked (by decide) (by decide) (by decide) cert_tb3
  have ht3 : evalL2448 cTb3Ok18 = tauBL ^ 3 * D := by
    apply mul_right_cancel₀ hD
    calc evalL2448 cTb3Ok18 * D = evalL2448 cTb2Ok18 * evalL2448 cTaubOk18 := h_tb3.symm
      _ = (tauBL ^ 2 * D) * (tauBL * D) := by rw [ht2, ht1]
      _ = (tauBL ^ 3 * D) * D := by ring
  have h_tb4 := cert2D_mul_dl_of_subCheckPacked (by decide) (by decide) (by decide) cert_tb4
  have ht4 : evalL2448 cTb4Ok18 = tauBL ^ 4 * D := by
    apply mul_right_cancel₀ hD
    calc evalL2448 cTb4Ok18 * D = evalL2448 cTb2Ok18 * evalL2448 cTb2Ok18 := h_tb4.symm
      _ = (tauBL ^ 2 * D) * (tauBL ^ 2 * D) := by rw [ht2]
      _ = (tauBL ^ 4 * D) * D := by ring
  have h_H3 := cert2D_mul_dl_of_subCheckPacked (by decide) (by decide) (by decide) cert_H3
  rw [evalL2448_poly3DSub] at h_H3
  have h_H2 := cert2D_mul_dl_of_subCheckPacked (by decide) (by decide) (by decide) cert_H2
  rw [evalL2448_poly3DSub] at h_H2
  have h_H1 := cert2D_mul_dl_of_subCheckPacked (by decide) (by decide) (by decide) cert_H1
  rw [evalL2448_poly3DSub] at h_H1
  have h_H0 := cert2D_add_zero_of_addCheckPacked (by decide) (by decide) (by decide) (by decide) cert_H0
  have hA4 : evalL2448 cA4TauOk18 =
      ((f18IntTail.getD 16 0 : ℤ) : L2448) * D + ((f18IntTail.getD 17 0 : ℤ) : L2448) * (tauBL * D) + tauBL ^ 2 * D := by
    unfold cA4TauOk18
    simp only [evalL2448_poly3DAdd, evalL2448_poly3DScaleZ, ht1, ht2]
    rfl
  have hA3 : evalL2448 cA3TauOk18 =
      ((f18IntTail.getD 12 0 : ℤ) : L2448) * D + ((f18IntTail.getD 13 0 : ℤ) : L2448) * (tauBL * D) +
        ((f18IntTail.getD 14 0 : ℤ) : L2448) * (tauBL ^ 2 * D) + ((f18IntTail.getD 15 0 : ℤ) : L2448) * (tauBL ^ 3 * D) := by
    unfold cA3TauOk18; rw [evalL2448_lin4Poly3D, ht1, ht2, ht3]; rfl
  have hA2 : evalL2448 cA2TauOk18 =
      ((f18IntTail.getD 8 0 : ℤ) : L2448) * D + ((f18IntTail.getD 9 0 : ℤ) : L2448) * (tauBL * D) +
        ((f18IntTail.getD 10 0 : ℤ) : L2448) * (tauBL ^ 2 * D) + ((f18IntTail.getD 11 0 : ℤ) : L2448) * (tauBL ^ 3 * D) := by
    unfold cA2TauOk18; rw [evalL2448_lin4Poly3D, ht1, ht2, ht3]; rfl
  have hA1 : evalL2448 cA1TauOk18 =
      ((f18IntTail.getD 4 0 : ℤ) : L2448) * D + ((f18IntTail.getD 5 0 : ℤ) : L2448) * (tauBL * D) +
        ((f18IntTail.getD 6 0 : ℤ) : L2448) * (tauBL ^ 2 * D) + ((f18IntTail.getD 7 0 : ℤ) : L2448) * (tauBL ^ 3 * D) := by
    unfold cA1TauOk18; rw [evalL2448_lin4Poly3D, ht1, ht2, ht3]; rfl
  have hA0 : evalL2448 cA0TauOk18 =
      ((f18IntTail.getD 0 0 : ℤ) : L2448) * D + ((f18IntTail.getD 1 0 : ℤ) : L2448) * (tauBL * D) +
        ((f18IntTail.getD 2 0 : ℤ) : L2448) * (tauBL ^ 2 * D) + ((f18IntTail.getD 3 0 : ℤ) : L2448) * (tauBL ^ 3 * D) := by
    unfold cA0TauOk18; rw [evalL2448_lin4Poly3D, ht1, ht2, ht3]; rfl
  rw [ht4, hA4, hA3] at h_H3
  rw [ht4, hA2] at h_H2
  rw [ht4, hA1] at h_H1
  rw [ht4, hA0] at h_H0
  have hev : aeval tauBL f18 = evalIntPoly (Int.cast : ℤ → L2448) (f18IntTail ++ [1]) tauBL := by
    rw [evalIntPoly_eq_aeval, List.map_append]; rfl
  rw [hev]
  have hf18 : f18IntTail ++ [1] =
      [ f18IntTail.getD 0 0, f18IntTail.getD 1 0, f18IntTail.getD 2 0, f18IntTail.getD 3 0,
        f18IntTail.getD 4 0, f18IntTail.getD 5 0, f18IntTail.getD 6 0, f18IntTail.getD 7 0,
        f18IntTail.getD 8 0, f18IntTail.getD 9 0, f18IntTail.getD 10 0, f18IntTail.getD 11 0,
        f18IntTail.getD 12 0, f18IntTail.getD 13 0, f18IntTail.getD 14 0, f18IntTail.getD 15 0,
        f18IntTail.getD 16 0, f18IntTail.getD 17 0, 1 ] := rfl
  rw [hf18]
  dsimp only [evalIntPoly]
  apply mul_right_cancel₀ (pow_ne_zero 2 hD)
  linear_combination (1 : L2448) * h_H0 + tauBL ^ 4 * h_H1 + tauBL ^ 8 * h_H2 + tauBL ^ 12 * h_H3

lemma tauBL_ne_aL : tauBL ≠ aL := by
  intro heq
  have hmul : evalL2448 cTaubOk18 = aL * evalL2448 dlOk18 := by
    calc evalL2448 cTaubOk18 = tauBL * evalL2448 dlOk18 :=
          (inv_mul_cancel_right₀ evalL2448_dlOk18_ne_zero _).symm
      _ = aL * evalL2448 dlOk18 := by rw [heq]
  let invD : val171713_L2448.A :=
    val171713_L2448.invOfMapNeZero (dZk18 : val171713_L2448.A) dZk18_ne_zero_valL2448
  let aVal : val171713_L2448.A := liftE144ToL2448_val171713 a18_val171713_E144
  let btVal : val171713_L2448.A := liftE144ToL2448_val171713 beta_val171713
  let tbVal : val171713_L2448.A := eval2DOkInRing invD aVal btVal b_val171713 cTaubOk18
  let dlVal : val171713_L2448.A := eval2DOkInRing invD aVal btVal b_val171713 dlOk18
  have h1 : val171713_L2448.A.subtype invD = (dZk18 : L2448)⁻¹ := by
    change (invD : L2448) = (dZk18 : L2448)⁻¹
    dsimp only [invD]; rw [val171713_L2448.coe_invOfMapNeZero]; simp
  have h2 : val171713_L2448.A.subtype aVal = aL := by
    change (aVal : L2448) = aL
    dsimp only [aVal]; rw [coe_liftE144ToL2448_val171713, coe_a18_val171713_E144]
    exact (IsScalarTower.algebraMap_apply K18 E144 L2448 a18).symm
  have h3 : val171713_L2448.A.subtype btVal = betaL := by
    change (btVal : L2448) = betaL
    dsimp only [btVal]; rw [coe_liftE144ToL2448_val171713, coe_beta_val171713]; rfl
  have h4 : val171713_L2448.A.subtype b_val171713 = bL := coe_b_val171713
  have hcoe_tb : (tbVal : L2448) = evalL2448 cTaubOk18 := by
    change val171713_L2448.A.subtype tbVal = _
    dsimp only [tbVal]; rw [map_eval2DOkInRing, evalL2448_eq_eval2DOkInRing, h1, h2, h3, h4]
  have hcoe_dl : (dlVal : L2448) = evalL2448 dlOk18 := by
    change val171713_L2448.A.subtype dlVal = _
    dsimp only [dlVal]; rw [map_eval2DOkInRing, evalL2448_eq_eval2DOkInRing, h1, h2, h3, h4]
  have hsub : tbVal = aVal * dlVal := Subtype.ext (by
    change (tbVal : L2448) = (aVal : L2448) * (dlVal : L2448)
    have h2' : (aVal : L2448) = aL := h2
    rw [hcoe_tb, h2', hcoe_dl]; exact hmul)
  have hφ := congrArg val171713_L2448.φ hsub
  rw [map_mul] at hφ
  dsimp only [tbVal, dlVal] at hφ
  rw [map_eval2DOkInRing, map_eval2DOkInRing] at hφ
  have hφ1 : val171713_L2448.φ invD = (115906 : ZMod 171713) := by
    dsimp only [invD]; rw [val171713_L2448.φ_invOfMapNeZero, map_intCast]
    exact inv_eq_of_mul_eq_one_right hinv171713
  have hφ2 : val171713_L2448.φ aVal = 16407 := by
    dsimp only [aVal]; rw [φ_liftE144ToL2448_val171713, φ_a18_val171713_E144]
  have hφ3 : val171713_L2448.φ btVal = 28137 := by
    dsimp only [btVal]; rw [φ_liftE144ToL2448_val171713, φ_beta_val171713]
  rw [hφ1, hφ2, hφ3, φ_b_val171713] at hφ
  revert hφ
  decide

lemma eval_g17E_tauBL : g17E.eval₂ (algebraMap E144 L2448) tauBL = 0 := by
  have hmul := congrArg (fun P : K18[X] => (P.map (algebraMap K18 L2448)).eval tauBL) X_sub_C_a18_mul_g17
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hmul
  have hf0 : (f18.map (algebraMap ℚ L2448)).eval tauBL = 0 := by
    rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
    exact aeval_tauBL_f18
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℚ K18 L2448, hf0] at hmul
  have hg : (g17.map (algebraMap K18 L2448)).eval tauBL = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr tauBL_ne_aL)
  rw [Polynomial.eval₂_eq_eval_map]
  change ((g17.map (algebraMap K18 E144)).map (algebraMap E144 L2448)).eval tauBL = 0
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq K18 E144 L2448]
  exact hg

noncomputable def tauL2448Hom : L2448 →+* L2448 :=
  AdjoinRoot.lift (algebraMap E144 L2448) tauBL eval_g17E_tauBL

noncomputable def tauL2448 : L2448 →ₐ[ℚ] L2448 :=
  ratAlgHomOfRingHom tauL2448Hom

@[simp] lemma tauL2448_bL : tauL2448 bL = tauBL :=
  AdjoinRoot.lift_root eval_g17E_tauBL

lemma tauL2448_algebraMap_E144 (x : E144) :
    tauL2448 (algebraMap E144 L2448 x) = algebraMap E144 L2448 x :=
  AdjoinRoot.lift_of eval_g17E_tauBL

lemma eval_kummer_tau :
    ((X : L2448[X]) ^ 2 - C gammaL).eval₂ ((algebraMap L2448 M4896).comp tauL2448Hom) yM = 0 := by
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, RingHom.comp_apply]
  have hγ : tauL2448Hom gammaL = gammaL := tauL2448_algebraMap_E144 gammaE
  have hy2 : yM ^ 2 = algebraMap L2448 M4896 gammaL := by
    rw [yM_sq]; exact (IsScalarTower.algebraMap_apply E144 L2448 M4896 gammaE).symm
  rw [hγ, hy2, sub_self]

noncomputable def tauM4896RingHom : M4896 →+* M4896 :=
  AdjoinRoot.lift ((algebraMap L2448 M4896).comp tauL2448Hom) yM eval_kummer_tau

/-- Unipotent Steinberg generator `τ : M4896 ≃ₐ[ℚ] M4896`. -/
noncomputable def autTau : M4896 ≃ₐ[ℚ] M4896 :=
  algEquivOfRingHomM tauM4896RingHom

theorem autTau_a18M : autTau a18M = a18M := by
  unfold autTau a18M
  rw [algEquivOfRingHomM_apply, IsScalarTower.algebraMap_apply K18 L2448 M4896]
  have h1 : tauM4896RingHom (algebraMap L2448 M4896 (algebraMap K18 L2448 a18)) =
      algebraMap L2448 M4896 (tauL2448 (algebraMap K18 L2448 a18)) :=
    AdjoinRoot.lift_of eval_kummer_tau
  rw [h1, IsScalarTower.algebraMap_apply K18 E144 L2448, tauL2448_algebraMap_E144]

theorem autTau_betaM : autTau betaM = betaM := by
  unfold autTau betaM
  rw [algEquivOfRingHomM_apply, IsScalarTower.algebraMap_apply E144 L2448 M4896]
  have h1 : tauM4896RingHom (algebraMap L2448 M4896 (algebraMap E144 L2448 betaE)) =
      algebraMap L2448 M4896 (tauL2448 (algebraMap E144 L2448 betaE)) :=
    AdjoinRoot.lift_of eval_kummer_tau
  rw [h1, tauL2448_algebraMap_E144]

theorem autTau_bM : autTau bM = algebraMap L2448 M4896 tauBL := by
  unfold autTau bM
  rw [algEquivOfRingHomM_apply]
  have h1 : tauM4896RingHom (algebraMap L2448 M4896 bL) = algebraMap L2448 M4896 (tauL2448 bL) :=
    AdjoinRoot.lift_of eval_kummer_tau
  rw [h1, tauL2448_bL]

theorem autTau_yM : autTau yM = yM :=
  AdjoinRoot.lift_root eval_kummer_tau


end TruthMines.Results.InverseGaloisOverQ
