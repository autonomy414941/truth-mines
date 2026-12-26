module

public import TruthMines.Results.TripleGap.Angle

/-!
# The suffix weights as products of real phase averages
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TripleGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory.SubsetSum

open scoped ComplexConjugate

abbrev I := Slots 2
abbrev Quad (A : Type) := Tuple 2 A
abbrev Probe (a b : ℕ) := Points 2 a × Word b

variable {A : Type} {a b : ℕ}

def spinChar (v : Word b) (t : Word b) : ℂ :=
  ∏ k, rotor (t k) ^ (v k).toNat

def wave (f : A → Word a) (g : A → Word b) (p : Probe a b) (x : A) :=
  char (f x) p.1 * spinChar (g x) p.2

theorem norm_wave (f : A → Word a) (g : A → Word b) (p : Probe a b) (x : A) :
    ‖wave f g p x‖ = 1 := by
  simp [wave, norm_char, spinChar, norm_prod, norm_pow, rotor_norm]

def value (g : A → Word b) (u : Quad A) :=
  ∏ k, K (row g u true k) (row g u false k)

theorem value_nonneg (g : A → Word b) (u : Quad A) : 0 ≤ value g u :=
  prod_nonneg (fun _ _ ↦ K_nonneg _ _)

def size (a b : ℕ) : ℝ := volume 2 a * 2^b

theorem size_pos (a b : ℕ) : 0 < size a b := mul_pos (volume_pos _ _) (by positivity)

theorem size_eq (a b : ℕ) : (Fintype.card (Probe a b) : ℝ) = size a b := by
  rw [Fintype.card_prod,Nat.cast_mul,card_points]
  simp [Word, size]

def packet (w : A → ℂ) (u : Quad A) := ∏ i, phase i.1 (w (u i))

theorem split_packet (f : A → Word a) (g : A → Word b) (p : Probe a b) (u : Quad A) :
    packet (wave f g p) u = term f p.1 u *
      ∏ k, rotor (p.2 k)^row g u true k * conj (rotor (p.2 k)^row g u false k) := by
  have he (d : Bool) (x y : ℂ) : phase d (x*y) = phase d x * phase d y := by
    cases d <;> simp [phase]
  simp only [packet, wave, he, prod_mul_distrib]
  unfold term factor
  congr 1
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  simp only [phase, ite_true, Bool.false_eq_true, ite_false, ← map_prod, spinChar]
  rw [prod_comm, prod_comm (s := (univ : Finset (Fin 2))) (t := (univ : Finset (Fin b))),
    map_prod, ← prod_mul_distrib]
  simp only [row, Finset.prod_pow_eq_pow_sum]
  rw [map_prod, prod_mul_distrib]

theorem packet_sum (f : A → Word a) (g : A → Word b) (u : Quad A) :
    ∑ p, packet (wave f g p) u =
      if Match f u then (size a b : ℂ) * value g u else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [split_packet, ← mul_sum, ← sum_mul]
  rw [term_sum, ← Fintype.prod_sum (fun k (d : Bool) ↦
    rotor d ^ row g u true k * conj (rotor d ^ row g u false k))]
  have e (k : Fin b) := rotate_kernel (row_le g u true k) (row_le g u false k)
  simp_rw [e, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  unfold size value
  push_cast
  split <;> ring

end TruthMines.Results.TripleGap
