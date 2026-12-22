module

public import TruthMines.Core.NumberTheory.Automorphic.WeilConverse.Nebentypus

/-! # Fricke conjugation on Γ₀(N) and on the two nebentypus characters -/

@[expose] public section
noncomputable section
open Complex UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold
namespace TruthMines.Core.NumberTheory.Automorphic.WeilConverse
open HeckeConverse

/-- Fricke conjugation on the actual integral congruence subgroup.
No real nonintegral representative is substituted for the modular law. -/
theorem fricke_conjugate {N : ℕ} [NeZero N] (γ : SL(2,ℤ)) (hγ : γ ∈ Gamma0 N) :
    ∃ δ : SL(2,ℤ), δ ∈ Gamma0 N ∧ δ 1 1 = γ 0 0 ∧
      fricke N * (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) =
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) δ) * fricke N := by
  let a := γ 0 0
  let b := γ 0 1
  let c := γ 1 0
  let d := γ 1 1
  have hc : (N : ℤ) ∣ c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  obtain ⟨t,ht⟩ := hc
  have H : a*d-b*c=1 := by have e := γ.property; rw [Matrix.det_fin_two] at e; exact e
  let δ : SL(2,ℤ) := ⟨!![d,-t;-(N : ℤ)*b,a], by
    simp [Matrix.det_fin_two_of]; rw [ht] at H; linear_combination H⟩
  have Hδ : δ ∈ Gamma0 N := by
    rw [Gamma0_mem]; change ((-(N : ℤ)*b : ℤ) : ZMod N) = 0; simp
  refine ⟨δ,Hδ,rfl,?_⟩
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hs := Real.sqrt_pos.mpr hN
  have h₂ := Real.sq_sqrt hN.le
  have hrt : (c : ℝ) = (N : ℝ)*(t : ℝ) := by exact_mod_cast ht
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, real_entries, real_entries]
  change (!![0,-(Real.sqrt N)⁻¹;Real.sqrt N,0] : Matrix (Fin 2) (Fin 2) ℝ) *
      !![(a : ℝ),(b : ℝ);(c : ℝ),(d : ℝ)] =
      !![(d : ℝ),((-t : ℤ) : ℝ);((-(N : ℤ)*b : ℤ) : ℝ),(a : ℝ)] * _
  rw [hrt]
  change _ = _ * (!![0,-(Real.sqrt N)⁻¹;Real.sqrt N,0] : Matrix (Fin 2) (Fin 2) ℝ)
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hs.ne']
  all_goals try rw [h₂]
  all_goals ring

/-- The Fricke mate of a Γ₀(N) form with character χ has inverse character. -/
theorem nebentypus_of_fricke {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (k : ℤ)
    {f g : ℍ → ℂ} (h : HasNebentypus χ k f) (hW : f ∣[k] (fricke N).toGL = g) :
    HasNebentypus χ⁻¹ k g := by
  intro γ hγ
  obtain ⟨δ,hδ,he,hmat⟩ := fricke_conjugate γ hγ
  have ed := γ.property
  rw [Matrix.det_fin_two] at ed
  have ee := congrArg (Int.castRingHom (ZMod N)) ed
  have ev : (γ 0 0 : ZMod N) * (γ 1 1 : ZMod N) = 1 := by
    change (((γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 : ℤ)) : ZMod N) = ((1 : ℤ) : ZMod N) at ee
    push_cast at ee
    simpa only [Gamma0_mem.mp hγ,mul_zero,sub_zero] using ee
  have eχ : χ (δ 1 1 : ZMod N) = χ⁻¹ (γ 1 1 : ZMod N) := by
    rw [he, MulChar.inv_apply_eq_inv']
    have e := congrArg χ ev
    rw [map_mul,map_one] at e
    have hn : χ (γ 1 1 : ZMod N) ≠ 0 := by intro he; simp [he] at e
    rw [← one_div, eq_div_iff hn]; exact e
  have H := congrArg (fun X : SL(2,ℝ) => f ∣[k] X.toGL) hmat
  have hδ' : f ∣[k] (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) δ).toGL =
      χ (δ 1 1 : ZMod N) • f := h δ hδ
  change g ∣[k] (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).toGL = _
  have hdet : (fricke N).toGL.det.val = 1 := (fricke N).property
  simpa only [map_mul, SlashAction.slash_mul, hW, hδ', ModularForm.smul_slash, UpperHalfPlane.σ,
    hdet, zero_lt_one, ite_true,
    ContinuousAlgEquiv.refl_apply, eχ] using H

end TruthMines.Core.NumberTheory.Automorphic.WeilConverse
