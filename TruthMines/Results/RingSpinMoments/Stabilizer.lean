module

public import TruthMines.Results.RingSpinMoments.Series
import Mathlib.Tactic.Ring

/-! Linear tests for preservation of the limiting spinor line. -/
@[expose] public noncomputable section
open Matrix
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


/-- The algebra preserving the span of v. -/
def stab (v : Vec) : Subalgebra ℂ Mat where
  carrier := {M | ∃ a : ℂ, M *ᵥ v = a • v}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro M N ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b, by rw [add_mulVec,ha,hb,add_smul]⟩
  mul_mem' := by
    rintro M N ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨b*a, by rw [← mulVec_mulVec,hb,mulVec_smul,ha,mul_smul]⟩
  algebraMap_mem' c := ⟨c, by rw [Algebra.algebraMap_eq_smul_one,smul_mulVec,one_mulVec]⟩

def wedge (v : Vec) (i j : Axis) : Mat →ₗ[ℂ] ℂ where
  toFun M := (M *ᵥ v) i * v j - (M *ᵥ v) j * v i
  map_add' M N := by simp only [add_mulVec,Pi.add_apply]; ring
  map_smul' a M := by
    simp only [smul_mulVec,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

lemma stab_iff {v : Vec} {M : Mat} : M ∈ stab v ↔ ∀ i j, wedge v i j M = 0 := by
  constructor
  · rintro ⟨a,ha⟩ i j
    change (M *ᵥ v) i * v j - (M *ᵥ v) j * v i = 0
    simp only [ha,Pi.smul_apply,smul_eq_mul]
    ring
  · intro h
    by_cases hv : v = 0
    · exact ⟨0, by simp [hv]⟩
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
    change v j ≠ 0 at hj
    refine ⟨(M *ᵥ v) j / v j, ?_⟩
    funext i
    apply mul_right_cancel₀ hj
    have he : (M *ᵥ v) i * v j - (M *ᵥ v) j * v i = 0 := h i j
    rw [sub_eq_zero.mp he, Pi.smul_apply, smul_eq_mul, mul_right_comm, div_mul_cancel₀ _ hj]

lemma stab_of_smul {v : Vec} {M : Mat} {a : ℂ} (ha : a ≠ 0)
    (h : a • M ∈ stab v) : M ∈ stab v := by
  simpa [inv_smul_smul₀ ha] using (stab v).smul_mem h a⁻¹

end Kelvin

end TruthMines.Results.RingSpinMoments
