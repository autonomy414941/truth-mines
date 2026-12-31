/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Analyticity.JetCalculus

/-! # The native shifted-Laplacian estimate for compact tests -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter
open scoped NNReal ContDiff Laplacian
namespace TruthMines.Core.Analysis.EllipticRegularity.Analyticity
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity.Schauder

variable {d:ℕ} {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
local notation "X" => EuclideanSpace ℝ (Fin d)

theorem halfHolder_pos : 0<halfHolder := by norm_num [halfHolder]
theorem halfHolder_lt_one : halfHolder<1 := by norm_num [halfHolder]

omit [CompleteSpace F] in
theorem HBound.jetZero {f:X→F} {C:ℝ} (h:HBound f C) :
    HBound (iteratedFDeriv ℝ 0 f) C := by
  refine ⟨h.1,fun x=>by simpa only [norm_iteratedFDeriv_zero] using h.2.1 x,fun x y=>?_⟩
  simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,←map_sub,LinearIsometryEquiv.norm_map]
  exact h.2.2 x y

/-- A single constant bounds all the derivatives through order two of
a compactly supported smooth test by the actual shifted Laplacian. -/
theorem compact_shifted_laplace_HBound :
    ∃ S≥1,∀ {w:X→F} {R:ℝ}, ContDiff ℝ ∞ w → HasCompactSupport w →
      HBound (fun x=>w x-(Δ w) x) R →
      ∀ j≤2,HBound (iteratedFDeriv ℝ j w) (S*R) := by
  let S := max 1 (schauderBound X 1 halfHolder)
  have hS : 1≤S := le_max_left _ _
  have hS' : schauderBound X 1 halfHolder≤S := le_max_right _ _
  refine ⟨2*S,by linarith,?_⟩
  intro w R hw hcomp hr j hj
  obtain ⟨C,hC,hCJ⟩ := compactJet_HBound hcomp hw 2
  let W : BoundedHolder X F 2 halfHolder := BoundedHolder.ofBound w
    (hw.of_le (by simp)) ⟨C,by linarith⟩ (fun i hi x=>(hCJ i hi).2.1 x)
    (hCJ 2 le_rfl).holderWith
  have hW : (W:X→F)=w := BoundedHolder.coe_ofBound _ _ _ _ _
  let L := shiftedLaplaceCLM (E:=X) (F:=F) (m:=0) 1 halfHolder_lt_one.le
  have hL : (L W:X→F)=fun x=>w x-(Δ w) x := by
    funext x
    rw [show L=shiftedLaplaceCLM 1 halfHolder_lt_one.le by rfl,
      shiftedLaplaceCLM_apply, hW]
    simp
  have hR : ‖L W‖≤R := by
    apply ((L W).norm_le_iff ⟨R,hr.1⟩).2
    rw [hL]
    exact ⟨fun i hi x=>by
      have : i=0 := by omega
      subst i
      rw [norm_iteratedFDeriv_zero]
      change ‖w x-(Δ w) x‖≤R
      exact hr.2.1 x,
      hr.jetZero.holderWith⟩
  have hnorm : ‖W‖≤S*R := by
    rw [← heatResolvent_shiftedLaplace (by norm_num : (0:ℝ)<1) halfHolder_pos halfHolder_lt_one W]
    exact (norm_heatResolventCLM_le (by norm_num : (0:ℝ)<1) halfHolder_pos halfHolder_lt_one (L W)).trans
      (mul_le_mul hS' hR (norm_nonneg _) (by linarith))
  have hWJ := (W.norm_le_iff ‖W‖₊).1 le_rfl
  have hWh := W.iteratedFDeriv_holderWith_lower hj halfHolder_lt_one.le
  have hH : HBound (iteratedFDeriv ℝ j (W:X→F)) (2*‖W‖) :=
    HBound.ofHolder (by positivity) (fun x=>(hWJ.1 j hj x).trans (by
      simp only [coe_nnnorm]; linarith [norm_nonneg W])) (by exact hWh)
  rw [hW] at hH
  exact hH.mono (by nlinarith [mul_nonneg (by linarith : 0≤S) hr.1])

end TruthMines.Core.Analysis.EllipticRegularity.Analyticity
