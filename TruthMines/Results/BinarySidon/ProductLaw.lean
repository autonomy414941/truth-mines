module

public import TruthMines.Results.BinarySidon.Tensor
public import TruthMines.Core.InformationTheory.FiniteProductInformation

/-!
# Information variance of an independent Bernoulli word
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BinarySidon

open Finset Function Real
open TruthMines.Core.InformationTheory
open scoped Classical

variable {p : ℝ} {n : ℕ}

def law (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

def prob (p : ℝ) {n : ℕ} (x : Word n) : ℝ := product (law p) x

theorem law_pos (hp : p ∈ Set.Ioo (0:ℝ) 1) (b : Bool) : 0 < law p b := by
  unfold law
  split
  · exact hp.1
  · exact sub_pos.mpr hp.2

theorem prob_pos (hp : p ∈ Set.Ioo (0:ℝ) 1) (x : Word n) : 0 < prob p x :=
  by unfold prob product; exact prod_pos fun _ _ ↦ law_pos hp _

theorem prob_shuffle (p : ℝ) (σ : Reorder n) (x : Word n) :
    prob p (shuffle σ x) = prob p x :=
  Equiv.prod_comp σ (fun i ↦ law p (x i))

theorem prob_total (p : ℝ) (n : ℕ) : ∑ x : Word n, prob p x = 1 := by
  have he : ∑ b, law p b = 1 := by simp [law]
  simpa only [prob, product, he, prod_const_one] using
    (Fintype.prod_sum (fun (_ : Fin n) (b : Bool) ↦ law p b)).symm

/-- A Bernoulli bit as the existing finite probability law. -/
def bitLaw (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : Law Bool where
  w := law p
  nonneg b := by cases b <;> simp [law, hp.1, sub_nonneg.mpr hp.2]
  total := by simp [law]

/-- The native iid probability law on the binary word. -/
def wordLaw (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) : Law (Word n) :=
  (bitLaw p hp).iid n

private theorem bitLaw_entropy (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (bitLaw p hp).entropy = binEntropy p := by
  simp [Law.entropy, Law.mean, bitLaw, law, binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    negMulLog_def]
  ring

/-- Centered log probability of a word, with the same sign as the finite law information fluctuation. -/
def centered (p : ℝ) {n : ℕ} (x : Word n) : ℝ := log (prob p x) + n * binEntropy p

/-- Single-letter centered log probability. -/
def noise (p : ℝ) (b : Bool) : ℝ := log (law p b) + binEntropy p

/-- Single-letter information variance of the Bernoulli weights. -/
def variance (p : ℝ) : ℝ := ∑ b, law p b * noise p b ^ 2

/-- Exact variance growth, specialized from the shared iid information
variance theorem for arbitrary finite probability laws. -/
theorem centered_square (hp : p ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    ∑ x : Word n, prob p x * centered p x ^ 2 = n * variance p := by
  let P := bitLaw p ⟨hp.1.le, hp.2.le⟩
  have hp' (b : Bool) : 0 < P.w b := law_pos hp b
  have hP : P.entropy = binEntropy p := bitLaw_entropy p _
  have hN : (P.iid n).entropy = n * binEntropy p := by
    rw [Law.iid_entropy hp', hP]
  have hv := Law.iid_variance hp' n
  simp only [Law.variance, Law.mean, Law.fluct, hN, hP] at hv
  exact hv

end TruthMines.Results.BinarySidon
