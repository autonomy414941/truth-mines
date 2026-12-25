module

public import TruthMines.Results.Depolarizing.Statement
public import TruthMines.Results.Depolarizing.Coefficients

@[expose] public section

/-!
# Scalar kernel decomposition

The commutation sign is a product of local signs. Multiplying the
perturbed kernel by this sign and conjugating reflects the first choice
of perturbation to the second. Averaging removes conjugation.
-/
noncomputable section

namespace TruthMines.Results.Depolarizing

open Set MeasureTheory
open scoped ComplexConjugate BigOperators

def localSign (a b : Letter) : ℝ :=
  if a = 0 ∨ b = 0 then 1 else if a = b then 1 else -1

def factor (B : ℝ) (a b : Letter) : ℝ :=
  if a = 0 ∨ b = 0 then 1 else if a = b then B^2 else B

def kernel (j : Fin 3) (a b : Letter) : ℝ :=
  if j = 0 then 1 else if a = 0 ∨ b = 0 then 0
  else if j = 1 then 1 else if a = b then 1 else -1/2

theorem expand_one (B : ℝ) (a b : Letter) :
    factor B a b = ∑ j : Fin 3, baseCoeff B j * kernel j a b := by
  by_cases h : a = 0 ∨ b = 0
  · simp [baseCoeff, factor, kernel, h]
  have hb : b ≠ 0 := fun h0 => h (.inr h0)
  by_cases h' : a = b <;>
    simp only [Fin.sum_univ_three, baseCoeff, factor, kernel, h, h', p, q] <;>
    norm_num [hb] <;> ring

def pert (g : Fin 3 → ℝ) (s x : ℝ) (a b : Letter) : ℂ :=
  ∑ j : Fin 3, atom g s x j * (kernel j a b : ℂ)

theorem reflect_one (B s x : ℝ) (a b : Letter) :
    (localSign a b : ℂ) * pert (rightCoeff B) s x a b =
    conj (pert (leftCoeff B) s x a b) := by
  by_cases h : a = 0 ∨ b = 0
  · simp [pert, Fin.sum_univ_three, localSign, kernel, h, atom]
  have hb : b ≠ 0 := fun h0 => h (.inr h0)
  by_cases h' : a = b <;>
    simp only [pert, Fin.sum_univ_three, leftCoeff, rightCoeff, localSign, kernel, h, h',
      atom, gap] <;> norm_num [hb, map_ofNat] <;> ring

variable {ι : Type*} [Fintype ι]

def sign (P Q : Word ι) := ∏ i, localSign (P i) (Q i)
def noise (B : ℝ) (P Q : Word ι) := ∏ i, factor B (P i) (Q i)
def tensorKernel (f : ι → Fin 3) (P Q : Word ι) := ∏ i, kernel (f i) (P i) (Q i)

theorem zero_kernel (P Q : Word ι) : tensorKernel 0 P Q = 1 := by
  simp [tensorKernel, kernel]

theorem expand_noise [DecidableEq ι] (B : ℝ) (P Q : Word ι) :
    noise B P Q = ∑ f : ι → Fin 3, ordinary B f * tensorKernel f P Q := by
  simp_rw [noise, expand_one]
  rw [Fintype.prod_sum (κ := fun _ => Fin 3)]
  simp only [ordinary, tensorKernel, Finset.prod_mul_distrib]

private theorem pert_tensor [DecidableEq ι] (g : Fin 3 → ℝ) (s x : ℝ) (P Q : Word ι) :
    (∏ i, pert g s x (P i) (Q i)) =
    ∑ f : ι → Fin 3, (tensorKernel f P Q : ℂ) * ∏ i, atom g s x (f i) := by
  unfold pert
  rw [Fintype.prod_sum (κ := fun _ => Fin 3)]
  simp only [tensorKernel, Finset.prod_mul_distrib, Complex.ofReal_prod, mul_comm]

private theorem pert_avg [DecidableEq ι] (g : Fin 3 → ℝ) (m : ℕ) (s : ℝ) (P Q : Word ι) :
    avg m (fun x => ∏ i, pert g s x (P i) (Q i)) =
      ∑ f : ι → Fin 3, moment m s g f * tensorKernel f P Q := by
  simp_rw [pert_tensor]
  rw [avg_finset m Finset.univ
    (fun f : ι → Fin 3 => fun x => (tensorKernel f P Q:ℂ) * ∏ i, atom g s x (f i))]
  · simp only [avg_real_mul, moment, mul_comm]
  · intro f _
    exact continuous_const.mul (continuous_finsetProd _ (fun i _ => atom_cont ..))

theorem reflect [DecidableEq ι] (B s : ℝ) (m : ℕ) (P Q : Word ι) :
    sign P Q * (∑ f : ι → Fin 3, moment m s (rightCoeff B) f * tensorKernel f P Q) =
    ∑ f : ι → Fin 3, moment m s (leftCoeff B) f * tensorKernel f P Q := by
  rw [← pert_avg, ← pert_avg, ← avg_real_mul]
  simp only [sign, Complex.ofReal_prod, ← Finset.prod_mul_distrib, reflect_one,
    ← map_prod, avg, Complex.conj_re]

theorem split_kernel [DecidableEq ι] (m : ℕ) (s B : ℝ) (P Q : Word ι) :
    (1+sign P Q)*noise B P Q - 2 =
      (∑ f : ι → Fin 3, directCoeff m s B f * tensorKernel f P Q) +
      sign P Q * (∑ f : ι → Fin 3, reverseCoeff m s B f * tensorKernel f P Q) := by
  classical
  unfold directCoeff reverseCoeff
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_kernel, mul_one]
  rw [← expand_noise, mul_sub (sign P Q), reflect]
  ring

end TruthMines.Results.Depolarizing
