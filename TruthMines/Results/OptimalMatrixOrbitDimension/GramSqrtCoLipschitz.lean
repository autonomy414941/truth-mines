module

public import TruthMines.Results.OptimalMatrixOrbitDimension.OptimalAlignment

/-! # Removing padded rows without improving the optimal trace fit -/

@[expose] public section

open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.Frobenius
namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {𝕜 : Type*} [RCLike 𝕜] {ι ν : Type*} [Fintype ι] [Fintype ν]
    [DecidableEq ι] [DecidableEq ν]

private def pad (A : Matrix ι ν 𝕜) : Matrix (ι ⊕ ν) ν 𝕜 := fromRows A 0
private noncomputable def rootPad (A : Matrix ι ν 𝕜) : Matrix (ι ⊕ ν) ν 𝕜 := fromRows 0 (gramRoot A)

private theorem pad_fit (A : Matrix ι ν 𝕜) :
    ∃ V : Matrix.unitaryGroup (ι ⊕ ν) 𝕜, (V:Matrix _ _ 𝕜)*pad A=rootPad A := by
  apply equal_gram_alignment
  simp [pad,rootPad,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows,
    (gramRoot_psd A).1.eq,gramRoot_square]

private def unitary_extension (U : Matrix.unitaryGroup ι 𝕜) : Matrix.unitaryGroup (ι ⊕ ν) 𝕜 :=
  ⟨fromBlocks (U:Matrix ι ι 𝕜) 0 0 1, by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    simp [star_eq_conjTranspose,fromBlocks_conjTranspose,fromBlocks_multiply,
      show (U:Matrix ι ι 𝕜)ᴴ * U=1 from Unitary.star_mul_self_of_mem U.2,fromBlocks_one]⟩

private theorem fit_padding (A B : Matrix ι ν 𝕜) (U : Matrix.unitaryGroup ι 𝕜)
    (hp : ((U:Matrix ι ι 𝕜)*(B*Aᴴ)).PosSemidef) :
    (((unitary_extension (ν:=ν) U):Matrix _ _ 𝕜)*(pad B*(pad A)ᴴ)).PosSemidef := by
  change Matrix.PosSemidef ((fromBlocks (U:Matrix ι ι 𝕜) 0 0 (1:Matrix ν ν 𝕜)) *
    (fromRows B (0:Matrix ν ν 𝕜)*(fromRows A (0:Matrix ν ν 𝕜))ᴴ))
  simpa only [conjTranspose_fromRows_eq_fromCols_conjTranspose,fromRows_mul_fromCols,
    conjTranspose_zero,Matrix.mul_zero,Matrix.zero_mul,fromBlocks_multiply,add_zero,zero_add,Matrix.one_mul]
    using (psd_block_sum (ι:=ι) (ν:=ν) hp (Matrix.PosSemidef.zero : (0:Matrix ν ν 𝕜).PosSemidef))

private theorem pad_frob (A B : Matrix ι ν 𝕜) (U : Matrix.unitaryGroup ι 𝕜) :
    ‖pad A-((unitary_extension (ν:=ν) U):Matrix _ _ 𝕜)*pad B‖=‖A-(U:Matrix ι ι 𝕜)*B‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖fromRows A 0-fromBlocks (U:Matrix ι ι 𝕜) 0 0 1 * fromRows B 0‖^2=_
  simp [fromBlocks_mul_fromRows,frobenius_entry_sq,Fintype.sum_sum_type]

omit [DecidableEq ι] in
private theorem root_pad_frob (A B : Matrix ι ν 𝕜) :
    ‖rootPad A-rootPad B‖=‖gramRoot A-gramRoot B‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [rootPad,frobenius_entry_sq,Fintype.sum_sum_type]

/-- The minimizing fit is in the original row dimension, even if the Gram
roots have more rows and even at deficient rank. -/
theorem exists_fit_le_root (A B : Matrix ι ν 𝕜) :
    ∃ U : Matrix.unitaryGroup ι 𝕜, ‖A-(U:Matrix ι ι 𝕜)*B‖≤‖gramRoot A-gramRoot B‖ := by
  obtain ⟨U,hU⟩ := exists_polar_fit (B*Aᴴ)
  obtain ⟨V,hV⟩ := pad_fit A
  obtain ⟨W,hW⟩ := pad_fit B
  let T : Matrix.unitaryGroup (ι ⊕ ν) 𝕜 := star V*W
  have he : (V:Matrix (ι ⊕ ν) (ι ⊕ ν) 𝕜)*(T:Matrix (ι ⊕ ν) (ι ⊕ ν) 𝕜)=(W:Matrix (ι ⊕ ν) (ι ⊕ ν) 𝕜) := by
    change (V:Matrix (ι ⊕ ν) (ι ⊕ ν) 𝕜)*((star (V:Matrix (ι ⊕ ν) (ι ⊕ ν) 𝕜))*(W:Matrix (ι ⊕ ν) (ι ⊕ ν) 𝕜))=_
    rw [←Matrix.mul_assoc,Unitary.mul_star_self_of_mem V.2,Matrix.one_mul]
  refine ⟨U,?_⟩
  rw [←pad_frob A B U,←root_pad_frob]
  refine (optimal_fit _ T (fit_padding A B U hU)).trans (le_of_eq ?_)
  rw [←left_unitary_frobenius V,Matrix.mul_sub,hV,←Matrix.mul_assoc,he,hW]

theorem gramRoot_lower {r n : ℕ} (A B : Rect 𝕜 r n) : orbitDistance A B≤‖gramRoot A-gramRoot B‖ := by
  obtain ⟨U,hU⟩ := exists_fit_le_root A B
  have hb : BddBelow (Set.range (fun V : Matrix.unitaryGroup (Fin r) 𝕜 =>
      ‖A-(V:Matrix _ _ 𝕜)*B‖)) := ⟨0,by rintro _ ⟨_,rfl⟩; positivity⟩
  exact (ciInf_le hb U).trans hU

end TruthMines.Results.OptimalMatrixOrbitDimension
