module

public import TruthMines.MixedRamification.PlanePolarization
public import TruthMines.MixedRamification.Period
public import TruthMines.MixedRamification.IntegralRiemann

/-!
# Polarization on both sides of the ramification boundary

Start with the exact rational diagonalization of the first form at
scale one. The rational comparison in both directions gives
polarizability at all RM periods of the common partner and of the
two ramified systems, including every positive integral scale.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open KS
open scoped TensorProduct

namespace Family

theorem source_basis : Nonempty (SignatureBasis (form ℚ source)) := by
  obtain ⟨e⟩ := source_normal ℚ
  let b := (Pi.basisFun ℚ (Fin 6)).map e.toLinearEquiv
  have hb (i : Fin 6) : form ℚ source (b i) =
      (![1,1,-2,-6,-60,-1] : Fin 6 → ℚ) i := by
    change form ℚ source (e (Pi.basisFun ℚ (Fin 6) i)) = _
    rw [e.map_app,normal,form_diagonal]
    fin_cases i <;> norm_num [Pi.basisFun_apply,Pi.single_apply,Fin.sum_univ_succ]
  refine ⟨⟨b,hb 0,hb 1,?_,?_⟩⟩
  · intro i hi hj
    rw [hb]
    fin_cases i <;> norm_num at *
  · intro i j h
    let c := Pi.basisFun ℚ (Fin 6)
    rw [QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar]
    change form ℚ source (e (c i) + e (c j)) - form ℚ source (e (c i)) -
      form ℚ source (e (c j)) = 0
    rw [← map_add,e.map_app,e.map_app,e.map_app,normal,form_diagonal,form_diagonal,
      form_diagonal,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro k _
    by_cases he : k = i
    · subst k
      simp [c,h]
    · simp [c,Pi.single_apply,he]

def AllPolarized (q : QuadraticForm ℚ Six) : Prop :=
  ∀ (x y : ℝ ⊗[ℚ] Six) (s : ℝ), s^2 = (5 : ℝ) →
    sqrtFive.baseChange ℝ x = s • x → sqrtFive.baseChange ℝ y = s • y →
    UnitPlane q x y → Polarizable (rotation q x y)

theorem polarized_of_comparison {q r : QuadraticForm ℚ Six} {C : Module.End ℚ Six}
    {v w : Six} (h : Compares q r sqrtFive C 5 v w) (hr : AllPolarized r) : AllPolarized q := by
  obtain ⟨i,_,_,_,_,_,hi⟩ := h
  intro x y s hs hx hy hp
  obtain ⟨z,_,hu,he,_⟩ := hi x y s (by push_cast;exact hs) hx hy hp
  have hh := hr (z • x) (z • y) s hs (by rw [map_smul,hx,smul_comm z s])
    (by rw [map_smul,hy,smul_comm z s]) hu
  exact hh.transfer i.symm (PreservesComplex.symm (j := i) he)

theorem polarized_partner : AllPolarized (form ℚ partner) := by
  have e := factors_source.backward (by decide : (0 : ℤ) < 1)
  have g := factors_source.forward 1
  have ha : form ℚ ((1 : ℤ) • source) auxiliary ≠ 0 := by
    rw [one_smul,auxiliary_source];norm_num
  have hw : form ℚ partner auxiliary ≠ 0 := by rw [auxiliary_partner];norm_num
  have hinv := factors_source.inverse (by decide : (0 : ℤ) < 1)
  refine polarized_of_comparison (e.compares g (fun x => (hinv x).2)
    (fun x => (hinv x).1) ?_ hw ha) ?_
  · refine ⟨_,_,reverse_expansion 1 4 1,fun s hs => ?_⟩
    norm_num at hs ⊢
    nlinarith
  · rw [one_smul]
    obtain ⟨b⟩ := source_basis
    exact fun _ _ _ _ _ _ h => b.polarizable h

theorem all_polarized {m : ℤ} (hm : 0 < m) :
    AllPolarized (form ℚ (m • source)) ∧ AllPolarized (form ℚ (m • twist)) ∧
      AllPolarized (form ℚ partner) :=
  ⟨polarized_of_comparison (mixed_ks hm).1 polarized_partner,
    polarized_of_comparison (mixed_ks hm).2 polarized_partner,polarized_partner⟩

end Family

end

end TruthMines.MixedRamification
