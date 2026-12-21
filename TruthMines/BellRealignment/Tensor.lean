import TruthMines.BellRealignment.Quantum

/-!
# Tensor powers with the copies grouped by party
-/
noncomputable section
namespace TruthMines.BellRealignment
open Finset Matrix
open scoped BigOperators ComplexOrder Kronecker

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

abbrev Words (A : Type) (n : ℕ) := Fin n → A

def tensor (U : Matrix A B ℂ) (n : ℕ) : Matrix (Words A n) (Words B n) ℂ :=
  .of fun x y => ∏ i, U (x i) (y i)

def weave (A B : Type) (n : ℕ) : (Words A n × Words B n) ≃ Words (A × B) n :=
  (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => A) (fun _ => B)).symm

/-- The state on n copies, with one word index per party. -/
def copies (ρ : Bipartite A B) (n : ℕ) : Bipartite (Words A n) (Words B n) :=
  (tensor ρ n).submatrix (weave A B n) (weave A B n)

omit [Fintype A] [Fintype B] in
theorem copies_apply (ρ : Bipartite A B) (n : ℕ)
    (x x' : Words A n) (y y' : Words B n) :
    copies ρ n (x,y) (x',y') = ∏ i, ρ (x i,y i) (x' i,y' i) := rfl

omit [Fintype A] [Fintype C] in
theorem tensor_mul (U : Matrix A B ℂ) (V : Matrix B C ℂ) (n : ℕ) :
    tensor (U * V) n = tensor U n * tensor V n := by
  ext x y
  simp only [tensor, of_apply, mul_apply]
  rw [Fintype.prod_sum (κ := fun _ => B)]
  simp only [prod_mul_distrib]

omit [Fintype A] [Fintype B] in
theorem tensor_star (U : Matrix A B ℂ) (n : ℕ) : tensor Uᴴ n = (tensor U n)ᴴ := by
  ext x y
  simp [tensor]

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
theorem tensor_kronecker (U : Matrix A B ℂ) (V : Matrix C D ℂ) (n : ℕ) :
    tensor U n ⊗ₖ tensor V n =
      (tensor (U ⊗ₖ V) n).submatrix (weave A C n) (weave B D n) := by
  ext ⟨x,y⟩ ⟨z,w⟩
  simp [tensor, weave, prod_mul_distrib]

omit [Fintype C] [Fintype D] in
theorem transform_copies (ρ : Bipartite A B) (U : Matrix C A ℂ) (V : Matrix D B ℂ) (n : ℕ) :
    transform (copies ρ n) (tensor U n) (tensor V n) = copies (transform ρ U V) n := by
  unfold transform copies
  rw [tensor_kronecker, conjTranspose_submatrix, submatrix_mul_equiv,
    submatrix_mul_equiv, tensor_mul, tensor_mul, tensor_star]

theorem copies_trace (ρ : Bipartite A B) (n : ℕ) : (copies ρ n).trace = ρ.trace ^ n := by
  have ht : (tensor ρ n).trace = ρ.trace ^ n := by
    calc
      _ = ∏ _i : Fin n, ρ.trace := by
        unfold trace
        rw [Fintype.prod_sum (κ := fun _ => A × B) (fun _ i => ρ.diag i)]
        rfl
      _ = _ := by simp
  exact ((weave A B n).sum_comp (tensor ρ n).diag).trans ht

private def splitWord (A : Type) (n : ℕ) : Words A (n+1) ≃ A × Words A n :=
  (Fin.consEquiv (fun _ : Fin (n+1) => A)).symm

omit [Fintype A] [Fintype B] in
private theorem tensor_succ (U : Matrix A B ℂ) (n : ℕ) :
    tensor U (n+1) = (U ⊗ₖ tensor U n).submatrix (splitWord A n) (splitWord B n) := by
  ext x y
  rw [tensor, of_apply, Fin.prod_univ_succ]
  rfl

omit [Fintype A] [Fintype B] in
private theorem tensor_zero (U : Matrix A B ℂ) :
    tensor U 0 = .of (fun _ _ => (1:ℂ)) := by ext; simp [tensor]

private theorem tensor_psd {M : Matrix A A ℂ} (h : M.PosSemidef) (n : ℕ) :
    (tensor M n).PosSemidef := by
  induction n with
  | zero =>
    rw [tensor_zero]
    simpa [vecMulVec, Pi.star_def] using
      posSemidef_vecMulVec_self_star (fun _ : Words A 0 => (1:ℂ))
  | succ n ih =>
    rw [tensor_succ]
    exact (h.kronecker ih).submatrix _

theorem State.copies_state {ρ : Bipartite A B} (hρ : State ρ) (n : ℕ) : State (copies ρ n) :=
  ⟨(tensor_psd hρ.1 n).submatrix _, by rw [copies_trace, hρ.2, one_pow]⟩

variable [DecidableEq A] [DecidableEq B]

omit [Fintype A] [Fintype B] in
theorem LocalMap.relabel {U : Matrix C A ℂ} (h : LocalMap U) (r : D ≃ C) (c : B ≃ A) :
    LocalMap (U.submatrix r c) := by
  unfold LocalMap
  rw [conjTranspose_submatrix, submatrix_mul_equiv, ← submatrix_one_equiv c]
  exact Matrix.PosSemidef.submatrix h c

theorem LocalMap.kron {U : Matrix C A ℂ} {V : Matrix D B ℂ} (hu : LocalMap U) (hv : LocalMap V) :
    LocalMap (U ⊗ₖ V) := by
  unfold LocalMap
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← one_kronecker_one]
  have h := (Matrix.PosSemidef.kronecker hu (Matrix.PosSemidef.one (n := B))).add
    ((posSemidef_conjTranspose_mul_self U).kronecker hv)
  convert h using 1
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, kronecker_apply]
  ring

theorem LocalMap.power {U : Matrix C A ℂ} (h : LocalMap U) (n : ℕ) :
    LocalMap (tensor U n) := by
  induction n with
  | zero =>
    have he : (tensor U 0)ᴴ * tensor U 0 = 1 := by
      ext i j
      simp [tensor, Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim i j]
    unfold LocalMap
    rw [he, sub_self]
    exact PosSemidef.zero
  | succ n ih =>
    rw [tensor_succ]
    exact (h.kron ih).relabel _ _

omit [DecidableEq A] in
theorem contraction_iff (W : Witness A B) : Contraction W ↔ LocalMap (Matrix.of W) := by
  rw [LocalMap, posSemidef_iff_dotProduct_mulVec,
    and_iff_right (isHermitian_one.sub (isHermitian_conjTranspose_mul_self _))]
  refine forall_congr' fun v => ?_
  rw [sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec, dotProduct_mulVec,
    ← star_mulVec, inner_sq, inner_sq, ← Complex.ofReal_sub]
  simp only [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im, and_true, sub_nonneg]
  rfl

def witnessPower (W : Witness A B) (n : ℕ) : Witness (Words A n) (Words B n) :=
  (tensor (Matrix.of W) n).submatrix (weave A A n) (weave B B n)

omit [DecidableEq A] in
theorem Contraction.power {W : Witness A B} (h : Contraction W) (n : ℕ) :
    Contraction (witnessPower W n) := by
  apply (contraction_iff _).mpr
  exact (((contraction_iff W).mp h).power n).relabel (weave A A n) (weave B B n)

omit [DecidableEq A] [DecidableEq B] in
theorem score_power (ρ : Bipartite A B) (W : Witness A B) (n : ℕ) :
    score (copies ρ n) (witnessPower W n) = score ρ W ^ n := by
  have hi (x : Words A n × Words A n) :
      ∑ y, witnessPower W n x y * realign (copies ρ n) x y =
      ∏ i, ∑ j, W (weave A A n x i) j * realign ρ (weave A A n x i) j := by
    rw [Fintype.prod_sum (κ := fun _ => B × B)]
    refine Fintype.sum_equiv (weave B B n) _ _ fun y => ?_
    rw [prod_mul_distrib]
    rfl
  calc
    _ = ∏ _i : Fin n, score ρ W := by
      unfold score
      rw [Fintype.prod_sum (κ := fun _ => A × A)]
      exact Fintype.sum_equiv (weave A A n) _ _ hi
    _ = _ := by simp

end TruthMines.BellRealignment
