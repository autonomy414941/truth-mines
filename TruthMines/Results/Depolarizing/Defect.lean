module

public import TruthMines.Results.Depolarizing.Channel
public import TruthMines.Results.Depolarizing.Positive

@[expose] public section

/-!
# The symmetrized Schwarz defect

The two positive coefficient matrices act on opposite orders of the
operator product. The Pauli commutation sign converts between these
orders, giving the identity for the actual channel.
-/
noncomputable section

namespace TruthMines.Results.Depolarizing

open Set MeasureTheory
open scoped ComplexConjugate BigOperators
open Matrix
open scoped ComplexOrder Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e B s : ℝ} {m : ℕ}

private theorem dep_pair_scaled (hb : B*(1-4*e/3) = 1) (P Q : Word ι) (x y : ℂ) :
    dep ι e (x • pauli P * (y • pauli Q)ᴴ) =
      (noise B P Q:ℂ) • (dep ι e (x • pauli P) * (dep ι e (y • pauli Q))ᴴ) := by
  simp only [Matrix.conjTranspose_smul, pauli_star, Matrix.smul_mul, Matrix.mul_smul, map_smul,
    dep_product hb, dep_pauli hb, Complex.star_def, map_mul, Complex.conj_ofReal, smul_smul]
  congr 1
  ring

private theorem scaled_swap (P Q : Word ι) (x y : ℂ) :
    (y • pauli Q)ᴴ * (x • pauli P) =
      (sign P Q:ℂ) • (x • pauli P * (y • pauli Q)ᴴ) := by
  simp only [Matrix.conjTranspose_smul, pauli_star, Matrix.smul_mul, Matrix.mul_smul]
  rw [pauli_swap P Q]
  simp only [smul_smul]
  congr 1
  ring

private theorem dep_swap (hb : B*(1-4*e/3) = 1) (P Q : Word ι) (x y : ℂ) :
    (dep ι e (y • pauli Q))ᴴ * dep ι e (x • pauli P) =
      (sign P Q:ℂ) • (dep ι e (x • pauli P) * (dep ι e (y • pauli Q))ᴴ) := by
  simp only [map_smul, dep_pauli hb, smul_smul]
  exact scaled_swap P Q _ _

private theorem scalar_split (m : ℕ) (s B : ℝ) (P Q : Word ι) :
    ((1:ℂ)+sign P Q)*noise B P Q - 2 =
      combine (directCoeff m s B) P Q + sign P Q * combine (reverseCoeff m s B) P Q := by
  simp only [combine_apply]
  exact_mod_cast split_kernel m s B P Q

private theorem one_pair (hb : B*(1-4*e/3) = 1) (m : ℕ) (s : ℝ)
    (P Q : Word ι) (x y : ℂ) :
    let U := x • pauli P
    let V := y • pauli Q
    let X := dep ι e U
    let Y := dep ι e V
    dep ι e (U * Vᴴ) + dep ι e (Vᴴ * U) - (2:ℂ) • (X * Yᴴ) =
      combine (directCoeff m s B) P Q • (X * Yᴴ) +
      combine (reverseCoeff m s B) P Q • (Yᴴ * X) := by
  dsimp only
  rw [scaled_swap P Q, map_smul, dep_pair_scaled hb, dep_swap hb]
  rw [smul_smul, ← add_smul, ← sub_smul, smul_smul, ← add_smul]
  congr 1
  rw [mul_comm (combine (reverseCoeff m s B) P Q), ← scalar_split]
  ring

/-- Twice the symmetrized Schwarz defect in the orientation with `ZZ†`
on the left of the unsymmetrized product. -/
def defect (e : ℝ) (Z : Block ι) : Block ι :=
  dep ι e (Z * Zᴴ + Zᴴ * Z) - (2:ℂ) • (dep ι e Z * (dep ι e Z)ᴴ)

private theorem sum_forms {α β : Type*} [Fintype α] [Fintype β]
    (T : Matrix β β ℂ →ₗ[ℂ] Matrix β β ℂ) (U : α → Matrix β β ℂ)
    (H K : Matrix α α ℂ)
    (h : ∀ i j, T (U i * (U j)ᴴ) + T ((U j)ᴴ * U i) - (2:ℂ) • (T (U i) * (T (U j))ᴴ)
      = H i j • (T (U i) * (T (U j))ᴴ) + K i j • ((T (U j))ᴴ * T (U i))) :
    T ((∑ i, U i) * (∑ i, U i)ᴴ + (∑ i, U i)ᴴ * (∑ i, U i)) -
      (2:ℂ) • (T (∑ i, U i) * (T (∑ i, U i))ᴴ) =
    form H (fun i => (T (U i))ᴴ) + form Kᵀ (fun i => T (U i)) := by
  have he : (∑ i, U i)ᴴ * (∑ i, U i) = ∑ i, ∑ j, (U j)ᴴ * U i := by
    rw [Matrix.conjTranspose_sum, Matrix.mul_sum]
    simp only [Matrix.sum_mul]
  have hr : form Kᵀ (fun i => T (U i)) =
      ∑ i, ∑ j, K i j • ((T (U j))ᴴ * T (U i)) := by
    rw [form, Finset.sum_comm]
    simp only [Matrix.transpose_apply]
  rw [hr, he]
  simp only [Matrix.conjTranspose_sum, map_sum, Matrix.sum_mul]
  simp only [form, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_sum, map_add, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j

theorem defect_decomposition (hb : B*(1-4*e/3) = 1) (m : ℕ) (s : ℝ)
    (c : Word ι → ℂ) :
    let X := fun P => dep ι e (c P • pauli P)
    defect e (∑ P, c P • pauli P) =
      form (combine (directCoeff m s B)) (fun P => (X P)ᴴ) +
      form (combine (reverseCoeff m s B))ᵀ X := by
  exact sum_forms (dep ι e) (fun P => c P • pauli P)
    (combine (directCoeff m s B)) (combine (reverseCoeff m s B))
    (fun P Q => one_pair hb m s P Q (c P) (c Q))

theorem defect_psd (h : Window m s B) (hb : B*(1-4*e/3) = 1)
    (hn : Fintype.card ι ≤ 2^m) (Z : Block ι) : (defect e Z).PosSemidef := by
  obtain ⟨c,rfl⟩ := pauli_span Z
  rw [defect_decomposition hb m s]
  exact (form_psd (combine_psd fun f => (coeff_nonneg h hn f).1) _).add
    (form_psd (combine_psd fun f => (coeff_nonneg h hn f).2).transpose _)

end TruthMines.Results.Depolarizing
