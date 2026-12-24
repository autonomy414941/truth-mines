module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.SkewForm
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Generators

/-!
# Six rational orthogonal directions of signature (2,4)
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS

open Module
open scoped TensorProduct

variable {X Y V : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
variable [AddCommGroup V] [Module ℚ V] {q : QuadraticForm ℚ V}

structure SignatureBasis (q : QuadraticForm ℚ V) where
  b : Basis (Fin 6) ℚ V
  one : q (b 0) = 1
  two : q (b 1) = 1
  others : ∀ i, i ≠ 0 → i ≠ 1 → q (b i) < 0
  orthogonal : ∀ i j, i ≠ j → q.polarBilin (b i) (b j) = 0

namespace SignatureBasis

variable (B : SignatureBasis q)

def realBasis := B.b.baseChange ℝ

theorem realBasis_value (i : Fin 6) :
    q.baseChange ℝ (B.realBasis i) = (q (B.b i) : ℝ) := by
  rw [realBasis,Basis.baseChange_apply,QuadraticForm.baseChange_tmul]
  simp [Rat.smul_def]

theorem realBasis_orthogonal {i j : Fin 6} (h : i ≠ j) :
    (q.baseChange ℝ).polarBilin (B.realBasis i) (B.realBasis j) = 0 := by
  rw [realBasis,Basis.baseChange_apply,Basis.baseChange_apply,QuadraticForm.polarBilin_baseChange,
    LinearMap.BilinForm.baseChange_tmul,B.orthogonal i j h,zero_smul]

theorem value_ne (i : Fin 6) : q (B.b i) ≠ 0 := by
  by_cases h : i = 0
  · rw [h,B.one]; exact one_ne_zero
  by_cases e : i = 1
  · rw [e,B.two]; exact one_ne_zero
  exact (B.others i h e).ne

abbrev gamma := genOp q (B.b 0)

theorem square : Sign.Square (q.baseChange ℝ) B.gamma := genOp_sq B.one

abbrev basisOp (i : Fin 6) := B.gamma (B.realBasis i)

theorem rat (i : Fin 6) : RatEnd (B.basisOp i) := by
  rw [basisOp,realBasis,Basis.baseChange_apply]
  exact genOp_rat _ _ _

theorem anti {i j : Fin 6} (h : i ≠ j) (u) :
    B.basisOp i (B.basisOp j u) = -(B.basisOp j (B.basisOp i u)) :=
  B.square.anti (B.realBasis_orthogonal h) u

theorem square_basis (i : Fin 6) (u) :
    B.basisOp i (B.basisOp i u) = (q (B.b i) : ℝ) • u := by
  rw [basisOp,B.square,realBasis_value]

theorem metric [FiniteDimensional ℚ V] :
    ∃ g : Pairing (H q), MetricForm g ∧
      AdjointSign g (B.basisOp 0) 1 ∧ AdjointSign g (B.basisOp 1) 1 ∧
        ∀ i, i ≠ 0 → i ≠ 1 → AdjointSign g (B.basisOp i) (-1) := by
  have := finite_even q
  obtain ⟨g,hg,hc⟩ := metric_conformal B.basisOp (fun i => q (B.b i)) B.rat
    B.value_ne B.square_basis (fun _ _ h => B.anti h)
  have hn (i) : (q (B.b i) : ℝ) ≠ 0 := by exact_mod_cast B.value_ne i
  refine ⟨g,hg,adjoint_of_conformal (hc 0) (hn 0) ?_ (B.square_basis 0),
    adjoint_of_conformal (hc 1) (hn 1) ?_ (B.square_basis 1),fun i hi hj =>
    adjoint_of_conformal (hc i) (hn i) ?_ (B.square_basis i)⟩
  · rw [B.one,Rat.cast_one,abs_one,mul_one]
  · rw [B.two,Rat.cast_one,abs_one,mul_one]
  · rw [abs_of_neg (by exact_mod_cast B.others i hi hj),mul_neg_one]

end SignatureBasis

end KS

end

end TruthMines.MixedRamification
