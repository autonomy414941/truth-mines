module

public import TruthMines.Results.BellRealignment.Classical
public import Mathlib.Analysis.Matrix.Order

/-!
# Binary measurements and local maps

A yes effect and its complement are both required to be positive semidefinite.
A trace-decreasing map can be absorbed into such a measurement, with every
failure counted as a no. All scores use the original state without conditioning.
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.BellRealignment
open Finset Matrix
open scoped BigOperators ComplexConjugate ComplexOrder Kronecker

variable {A B C D X Y : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

theorem table_complex {ρ : Bipartite A B} (hρ : ρ.PosSemidef)
    {E : X → Matrix A A ℂ} {F : Y → Matrix B B ℂ} {x : X} {y : Y}
    (hE : (E x).PosSemidef) (hF : (F y).PosSemidef) :
    (table ρ E F x y : ℂ) = (ρ * (E x ⊗ₖ F y)).trace := by
  apply Complex.conj_eq_iff_re.mp
  rw [starRingEnd_apply, ← trace_conjTranspose, conjTranspose_mul,
    (hE.kronecker hF).isHermitian.eq, hρ.isHermitian.eq, trace_mul_comm]

def pull (U : Matrix C A ℂ) (E : Matrix C C ℂ) : Matrix A A ℂ := Uᴴ * E * U

theorem pull_effect [DecidableEq A] [DecidableEq C] {U : Matrix C A ℂ} {E : Matrix C C ℂ}
    (hu : LocalMap U) (he : IsEffect E) : IsEffect (pull U E) := by
  refine ⟨he.1.conjTranspose_mul_mul_same U, ?_⟩
  have h := Matrix.PosSemidef.add hu (he.2.conjTranspose_mul_mul_same U)
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, sub_add_sub_cancel] at h
  exact h

theorem table_pull (ρ : Bipartite A B) (U : Matrix C A ℂ) (V : Matrix D B ℂ)
    (E : X → Matrix C C ℂ) (F : Y → Matrix D D ℂ) :
    table ρ (fun x => pull U (E x)) (fun y => pull V (F y)) =
    table (transform ρ U V) E F := by
  funext x y
  unfold table pull transform
  rw [mul_kronecker_mul, mul_kronecker_mul, ← conjTranspose_kronecker,
    ← Matrix.mul_assoc, trace_mul_comm _ (U ⊗ₖ V)]
  simp only [Matrix.mul_assoc]

def vector (q : Question A) (i : A) : ℂ :=
  bit (q.2.2 i) + phase q.1 * (bit (q.2.1 i) : ℂ)

def raw (q : Question A) := vecMulVec (vector q) (star (vector q))

def weight (A : Type) [Fintype A] : ℝ := (4 * (Fintype.card A : ℝ))⁻¹

def probe (q : Question A) := (weight A : ℂ) • raw q

private lemma vector_len (q : Question A) :
    ∑ i, ‖vector q i‖ ^ 2 ≤ 4 * (Fintype.card A : ℝ) := by
  calc
    _ ≤ ∑ _ : A, (2:ℝ)^2 := by
      refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      refine (norm_add_le ..).trans ?_
      norm_num [norm_mul, Real.norm_eq_abs]
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

private lemma raw_bound (q : Question A) (x : A → ℂ) :
    ‖star (vector q) ⬝ᵥ x‖ ^ 2 ≤ (4 * Fintype.card A : ℝ) * ∑ i, ‖x i‖ ^ 2 := by
  have h : ‖star (vector q) ⬝ᵥ x‖ ≤ ∑ i, ‖vector q i‖ * ‖x i‖ := by
    refine (norm_sum_le ..).trans ?_
    simp
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul_of_nonneg_right (vector_len q) (sum_nonneg fun _ _ => sq_nonneg _))

lemma inner_sq (x : A → ℂ) :
    star x ⬝ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]

theorem probe_psd (q : Question A) : (probe q).PosSemidef := by
  apply (posSemidef_vecMulVec_self_star _).smul
  simp [Complex.nonneg_iff, weight]

theorem probe_effect [DecidableEq A] [Nonempty A] (q : Question A) : IsEffect (probe q) := by
  refine ⟨probe_psd q, posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_one.sub (probe_psd q).isHermitian, fun x => ?_⟩⟩
  rw [sub_mulVec, one_mulVec, dotProduct_sub, sub_nonneg, inner_sq]
  unfold probe raw
  rw [smul_mulVec, vecMulVec_mulVec, dotProduct_smul, dotProduct_smul,
    star_dotProduct x (vector q)]
  change (weight A : ℂ) * (conj (star (vector q) ⬝ᵥ x) * (star (vector q) ⬝ᵥ x)) ≤ _
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
  rw [← sub_nonneg, ← Complex.ofReal_sub]
  simp only [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im, and_true, sub_nonneg]
  unfold weight
  exact (inv_mul_le_iff₀ (by positivity)).mpr (raw_bound q x)

end TruthMines.Results.BellRealignment
