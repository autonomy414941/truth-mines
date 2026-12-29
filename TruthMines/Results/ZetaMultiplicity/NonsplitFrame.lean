module

public import TruthMines.Results.ZetaMultiplicity.ProjectiveSums
public import TruthMines.Results.ZetaMultiplicity.ProjectiveTorus
import all TruthMines.Results.ZetaMultiplicity.SplitTorus

/-!
# A reflection in the split torus

When −1 is a square, there is a projective involution in the split
torus which inverts the nonsplit torus. All reflections in the
resulting dihedral group have determinant-one lifts of trace zero.
-/

@[expose] public noncomputable section

open Matrix Subgroup
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type} [Field F] {i : Fˣ} {d : F}

def spin (i : Fˣ) := project F (upper i 0)

theorem spin_mem (i : Fˣ) : spin i ∈ squareTorus F := mem_squareTorus.mpr ⟨i,rfl⟩

theorem spin_square (hi : (i : F)^2 = -1) : spin i * spin i = 1 := by
  have he : i*i = -1 := Units.ext (by rw [Units.val_mul, ← sq, hi]; rfl)
  rw [spin, ← map_mul, upper_mul, mul_zero, zero_mul, add_zero, he, upper_neg_one,
    project_neg, map_one]

theorem spin_trace (hi : (i : F)^2 = -1) : (upper i 0).val.trace = 0 := by
  simp [trace_fin_two, upper, inv_i hi]

theorem spin_ne (hi : (i : F)^2 = -1) (h₂ : (2:F) ≠ 0) : spin i ≠ 1 :=
  project_trace_zero h₂ (spin_trace hi)

theorem spin_card (hi : (i : F)^2 = -1) (h₂ : (2:F) ≠ 0) :
    Nat.card (zpowers (spin i)) = 2 := by
  rw [Nat.card_zpowers]
  exact orderOf_eq_prime (by rw [sq,spin_square hi]) (spin_ne hi h₂)

theorem spin_inverts (hi : (i : F)^2 = -1) (g : PGL(2,F))
    (hg : g ∈ (normTorus d).map (project F)) : spin i * g = g⁻¹ * spin i := by
  obtain ⟨z,⟨hz,_⟩,rfl⟩ := hg
  rw [spin, ← map_inv, ← map_mul, ← map_mul]
  apply congrArg
  apply Subtype.ext
  change (upper i 0).val * z.val = z.val.adjugate * (upper i 0).val
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [adjugate_fin_two,upper,
      Matrix.mul_apply,Fin.sum_univ_two,hz,inv_i hi,mul_comm]

theorem spin_conjugate (hi : (i : F)^2 = -1) (h₂ : (2:F) ≠ 0) (g : PGL(2,F))
    (hg : g ∈ (normTorus d).map (project F)) : IsConj (g * spin i) (spin i) := by
  obtain ⟨z,⟨hz,_⟩,rfl⟩ := hg
  have he : (z * upper i 0).val.trace = 0 := by
    change (z.val * (upper i 0).val).trace = 0
    simp [trace_fin_two,upper,Matrix.mul_apply,Fin.sum_univ_two,hz,inv_i hi]
  rw [spin, ← map_mul]
  exact project_conj (project_trace_zero h₂ he) (spin_ne hi h₂) (he.trans (spin_trace hi).symm)

theorem spin_outside (hi : (i : F)^2 = -1) (h₂ : (2:F) ≠ 0) :
    spin i ∉ (normTorus d).map (project F) := by
  intro h
  have he := spin_conjugate hi h₂ _ h
  rw [spin_square hi] at he
  exact spin_ne hi h₂ (isConj_one_left.mp he.symm)

end TruthMines.ZetaMultiplicity.Odd
