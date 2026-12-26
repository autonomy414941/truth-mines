module

public import TruthMines.Results.TripleGap.Kernel

/-!
# Weighted collision sums and fourth moments
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TripleGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory.SubsetSum

variable {A : Type} [Fintype A] {a b : ℕ}

def Q (f : A → Word a) (g : A → Word b) :=
  ∑ u ∈ hits 2 f, value g u

def signal (f : A → Word a) (g : A → Word b) (p : Probe a b) :=
  ∑ x, wave f g p x

theorem formula (f : A → Word a) (g : A → Word b) (h : Quad A → ℝ) :
    size a b * ∑ u ∈ hits 2 f, h u * value g u =
      ∑ p, (∑ u, (h u : ℂ) * packet (wave f g p) u).re := by
  rw [← Complex.re_sum, sum_comm]
  simp_rw [← mul_sum, packet_sum, mul_ite, mul_zero,
    mul_left_comm (h _ : ℂ) (size a b : ℂ), ← Complex.ofReal_mul]
  rw [← sum_filter, ← Complex.ofReal_sum, Complex.ofReal_re, ← mul_sum]
  rfl

theorem packet_prod (w : A → ℂ) (h : A → ℝ) :
    ∑ u : Quad A, ((∏ i, h (u i) : ℝ) : ℂ) * packet w u =
    (‖∑ x, (h x:ℂ)*w x‖ : ℂ)^4 := by
  let e (i : I) (x : A) := (h x:ℂ) * phase i.1 (w x)
  have he (i : I) : ∑ x, e i x = phase i.1 (∑ x, (h x:ℂ)*w x) := by
    unfold e phase
    split <;> simp
  simp only [packet, Complex.ofReal_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum e]
  simp_rw [he]
  exact prod_phase 2 _

theorem marked_sum (f : A → Word a) (g : A → Word b) (h : A → ℝ) :
    size a b * ∑ u ∈ hits 2 f, (∏ i, h (u i)) * value g u =
      ∑ p, ‖∑ x, (h x:ℂ)*wave f g p x‖^4 := by
  rw [formula f g (fun u ↦ ∏ i, h (u i))]
  simp only [packet_prod, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem fourth (f : A → Word a) (g : A → Word b) :
    size a b * Q f g = ∑ p, ‖signal f g p‖^4 := by
  simpa [signal, Q] using marked_sum f g (fun _ ↦ 1)

end TruthMines.Results.TripleGap
