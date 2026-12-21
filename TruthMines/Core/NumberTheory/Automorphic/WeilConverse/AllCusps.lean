module

public import Mathlib.NumberTheory.ModularForms.NormTrace
public import TruthMines.Core.NumberTheory.Automorphic.WeilConverse.FrickeCharacter
public import TruthMines.Core.NumberTheory.Automorphic.WeilConverse.RemovableCusp
public import TruthMines.Core.NumberTheory.Automorphic.WeilConverse.StripBound

/-! # Periods and growth at every cusp, including the Fricke mate -/

@[expose] public section
noncomputable section
open Complex UpperHalfPlane Filter Function Set CongruenceSubgroup Matrix.SpecialLinearGroup ConjAct
open scoped MatrixGroups ModularForm Topology Pointwise Manifold Real
namespace TruthMines.Core.NumberTheory.Automorphic.WeilConverse
open HeckeConverse

/-- The genuine Γ₁(N) slash-invariant function underlying a nebentypus law. -/
def invariant_of_nebentypus {N : ℕ} {χ : DirichletCharacter ℂ N} {k : ℤ} {f : ℍ → ℂ}
    (h : HasNebentypus χ k f) : SlashInvariantForm (Gamma1 N) k where
  toFun := f
  slash_action_eq' g hg := by
    obtain ⟨γ,hγ,rfl⟩ := hg
    obtain ⟨_,hd,hc⟩ := (Gamma1_mem N γ).mp hγ
    have H := h γ (Gamma0_mem.mpr hc)
    change f ∣[k] γ = f
    simpa only [hd,map_one,one_smul] using H

/-- At every integral cusp a slash-invariant function for an arithmetic subgroup
has a strictly positive period; use Mathlib's actual conjugate and cusp width. -/
theorem translated_period {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    {k : ℤ} (F : SlashInvariantForm Γ k) (γ : SL(2,ℤ)) :
    ∃ h : ℝ, 0 < h ∧ Periodic (((F : ℍ → ℂ) ∣[k] γ) ∘ UpperHalfPlane.ofComplex) (h : ℂ) := by
  let Δ := toConjAct (γ : GL (Fin 2) ℝ)⁻¹ • Γ
  have : Δ.IsArithmetic := by
    simpa [Δ,(show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl),map_inv,map_mapGL]
      using! Subgroup.IsArithmetic.conj Γ (mapGL ℚ γ)⁻¹
  refine ⟨Δ.strictWidthInfty, Δ.strictWidthInfty_pos, ?_⟩
  exact SlashInvariantFormClass.periodic_comp_ofComplex (SlashInvariantForm.translate F (γ : GL (Fin 2) ℝ))
    Δ.strictWidthInfty_mem_strictPeriods

private theorem uniform_slash_height (A : SL(2,ℝ)) (hc : A.toGL 1 0 ≠ 0)
    {k : ℕ} {s : ℝ} (hs : 0 < s) {a : ℕ → ℂ} (ha0 : a 0=0) (ha : PolynomialGrowth a)
    (habs : LSeriesSummable a (s : ℂ)) {h : ℝ} (hh : 0 < h)
    (hp : Periodic (((fourier a) ∣[(k : ℤ)] A.toGL) ∘ UpperHalfPlane.ofComplex) (h : ℂ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℍ, 1 ≤ z.im →
      ‖((fourier a) ∣[(k : ℤ)] A.toGL) z‖ ≤ K*z.im^(s-k) := by
  obtain ⟨C,hC,hf⟩ := fourier_height_bound ha0 ha hs habs
  obtain ⟨K,hK,hb⟩ := slash_height_strip A hc k hs hC hf h hh.le
  refine ⟨K,hK,fun z hz => ?_⟩
  obtain ⟨w,hw,hy,hval⟩ := reduce_to_period_strip hh hp z
  simpa only [hval,hy] using hb w hw (hy ▸ hz)

/-- Polynomial coefficient growth is enough for holomorphy at an arbitrary
periodic cusp. No absolute convergence to the left of k is used here. -/
theorem bounded_periodic_slash {a : ℕ → ℂ} (ha0 : a 0=0) (ha : PolynomialGrowth a)
    (k : ℕ) (A : SL(2,ℝ)) {h : ℝ} (hh : 0 < h)
    (hp : Periodic ((fourier a ∣[(k : ℤ)] A.toGL) ∘ UpperHalfPlane.ofComplex) (h : ℂ)) :
    IsBoundedAtImInfty (fourier a ∣[(k : ℤ)] A.toGL) := by
  by_cases hc : A.toGL 1 0 = 0
  · exact ((fourier_zeroAt ha ha0).slash (k : ℤ) hc).isBoundedAtImInfty
  obtain ⟨D,hD⟩ := exists_abs_line ha
  obtain ⟨s,hs⟩ := exists_gt (max D 0)
  have hs0 : 0 < s := (le_max_right ..).trans_lt hs
  have habs : LSeriesSummable a (s : ℂ) := hD _ (by simpa only [Complex.ofReal_re] using (le_max_left ..).trans_lt hs)
  obtain ⟨K,hK,hm⟩ := uniform_slash_height A hc hs0 ha0 ha habs hh hp
  exact bounded_of_periodic_polynomial ((mdiff_fourier ha).slash _ _) hh hp hK hm

/-- If the absolute-convergence exponent is strictly below k, each periodic
slash tends to zero. A may be the product of the Fricke matrix with an integral
cusp representative, so this uses only the first series for both conclusions. -/
theorem zero_periodic_slash {a : ℕ → ℂ} (ha0 : a 0=0) (ha : PolynomialGrowth a)
    (k : ℕ) {s : ℝ} (hs : 0 < s) (hsk : s < k) (habs : LSeriesSummable a (s : ℂ))
    (A : SL(2,ℝ)) {h : ℝ} (hh : 0 < h)
    (hp : Periodic ((fourier a ∣[(k : ℤ)] A.toGL) ∘ UpperHalfPlane.ofComplex) (h : ℂ)) :
    IsZeroAtImInfty (fourier a ∣[(k : ℤ)] A.toGL) := by
  by_cases hc : A.toGL 1 0 = 0
  · exact (fourier_zeroAt ha ha0).slash (k : ℤ) hc
  obtain ⟨K,hK,hm⟩ := uniform_slash_height A hc hs ha0 ha habs hh hp
  have ht : Tendsto (fun y : ℝ => K*y^(s-(k:ℝ))) atTop (𝓝 0) := by
    simpa [neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr hsk)).const_mul K
  refine isZeroAtImInfty_iff.mpr fun ε hε => ?_
  obtain ⟨D,hD⟩ := eventually_atTop.mp (ht.eventually (ge_mem_nhds hε))
  refine ⟨max D 1,fun z hz => ?_⟩
  exact (hm z ((le_max_right ..).trans hz)).trans (hD _ ((le_max_left ..).trans hz))

end TruthMines.Core.NumberTheory.Automorphic.WeilConverse
