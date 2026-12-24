module

public import TruthMines.ElevenTwist.TraceForms
public import TruthMines.MixedRamification.PlanePolarization
public import TruthMines.ElevenTwist.Reversal

/-!
# Inverse real multiplication scalings on the two rational forms
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification TruthMines.MixedRamification.KS
open scoped TensorProduct
open Matrix
open scoped Matrix



def D := action root

def up : Sq 6 := (4 : ℤ) • 1 + (1 : ℤ) • root
def down : Sq 6 := (4 : ℤ) • 1 + (-1 : ℤ) • root

def C : Module.End ℚ Six := (11 : ℚ)⁻¹ • action down
def B : Module.End ℚ Six := action up

private theorem five (z : Six) : D (D z) = (5 : ℚ) • z := by
  have e : root * root = (5 : ℤ) • (1 : Sq 6) := by
    apply Entries.ext
    rw [Entries.product_eval]
    decide +kernel
  rw [D,← action_mul,e,action,mulVecLin_apply,scalar_z,TruthMines.MixedRamification.scalar,map_one,smul_mulVec,one_mulVec]
  norm_cast

private theorem acts {A : Sq 6} (e : rootᵀ * A * root = (5 : ℤ) • A) :
    RM (form ℚ A) D 5 := by
  refine ⟨by norm_num,fun x => ?_,fun x => ?_⟩
  · rw [five]
  · rw [D,form_transformed,e,form_scale,Int.cast_ofNat]

theorem trace_twists : Twists (form ℚ initial) (form ℚ target) D C B 5 := by
  have h : RM (form ℚ initial) D 5 := by
    apply acts
    apply Entries.ext
    rw [Entries.product_eval,Entries.product_eval]
    decide +kernel
  have k : RM (form ℚ target) D 5 := by
    apply acts
    apply Entries.ext
    rw [Entries.product_eval,Entries.product_eval]
    decide +kernel
  have hc (z : Six) : C z = (4/11 : ℚ) • z + (-1/11 : ℚ) • D z := by
    rw [C,LinearMap.smul_apply,down,action_expansion,D,smul_add,smul_smul,smul_smul]
    norm_num
  have hb (z : Six) : B z = (4 : ℚ) • z + (1 : ℚ) • D z := by
    rw [B,up,action_expansion,D]
    norm_num
  refine ⟨⟨h,k,⟨_,_,hc⟩,?_⟩,⟨k,h,⟨_,_,hb⟩,?_⟩,?_,?_,⟨_,_,hc,?_⟩,⟨_,_,hb,?_⟩⟩
  · have l : downᵀ * target = (11 : ℤ) • initial := by
      apply Entries.ext
      rw [Entries.product_eval]
      decide +kernel
    have r : target * down = (11 : ℤ) • initial := by
      apply Entries.ext
      rw [Entries.product_eval]
      decide +kernel
    intro z
    rw [C,LinearMap.smul_apply,← QuadraticMap.polarBilin_apply_apply,map_smul,
      LinearMap.smul_apply,QuadraticMap.polarBilin_apply_apply,matrix_polar l r,smul_eq_mul]
    push_cast
    ring
  · have l : upᵀ * initial = (1 : ℤ) • target := by
      apply Entries.ext
      rw [Entries.product_eval]
      decide +kernel
    have r : initial * up = (1 : ℤ) • target := by
      apply Entries.ext
      rw [Entries.product_eval]
      decide +kernel
    intro z
    rw [B,matrix_polar l r,Int.cast_one,mul_one]
  · intro z
    rw [hb,hc,map_add,map_smul,map_smul,five]
    module
  · intro z
    rw [hc,hb,map_add,map_smul,map_smul,five]
    module
  · intro t ht
    norm_num at ht ⊢
    nlinarith
  · intro t ht
    norm_num at ht ⊢
    nlinarith

theorem initial_basis : Nonempty (SignatureBasis (form ℚ initial)) := by
  obtain ⟨e⟩ := diagonalize ℚ
  let b := (Pi.basisFun ℚ (Fin 6)).map e.toLinearEquiv
  have hb (i : Fin 6) : form ℚ initial (b i) =
      (![1,1,-2,-418,-55,-1] : Fin 6 → ℚ) i := by
    change form ℚ initial (e (Pi.basisFun ℚ (Fin 6) i)) = _
    rw [e.map_app,normal,form_diagonal]
    fin_cases i <;> norm_num [Pi.basisFun_apply,Pi.single_apply,Fin.sum_univ_succ]
  refine ⟨⟨b,hb 0,hb 1,?_,?_⟩⟩
  · intro i hi hj
    rw [hb]
    fin_cases i <;> norm_num at *
  · intro i j h
    let c := Pi.basisFun ℚ (Fin 6)
    rw [QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar]
    change form ℚ initial (e (c i) + e (c j)) - form ℚ initial (e (c i)) -
      form ℚ initial (e (c j)) = 0
    rw [← map_add,e.map_app,e.map_app,e.map_app,normal,form_diagonal,form_diagonal,
      form_diagonal,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro k _
    by_cases he : k = i
    · subst k
      simp [c,h]
    · simp [c,Pi.single_apply,he]

end

end TruthMines.ElevenTwist
