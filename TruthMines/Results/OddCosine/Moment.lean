module

public import TruthMines.Results.OddCosine.Binomial

/-!
# Weighted prefix-suffix collision sums and exact `(2s)`-th moments
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.OddCosine

open Finset Function Real
open scoped Classical ComplexConjugate

open TruthMines.Core.InformationTheory.SubsetSum

abbrev Probe (s a b : ℕ) := Points s a × (Fin b → Mode s)

def probeWeight (s : ℕ) {a b : ℕ} (p : Probe s a b) : ℝ :=
  ∏ k : Fin b, prob s (p.2 k)

theorem probeWeight_nonneg {s a b : ℕ} (hs : 1 ≤ s) (p : Probe s a b) :
    0 ≤ probeWeight s p :=
  prod_nonneg (fun _ _ ↦ prob_nonneg hs _)

theorem probeWeight_sum (s a b : ℕ) :
    ∑ p : Probe s a b, probeWeight s p = volume s a := by
  rw [Fintype.sum_prod_type]
  simp only [probeWeight]
  have hprod : (∑ t : Fin b → Mode s, ∏ k : Fin b, prob s (t k)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin b) (m : Mode s) ↦ prob s m)]
    simp [prob_sum]
  simp_rw [hprod]
  rw [sum_const, card_univ, nsmul_eq_mul, card_points, mul_one]

def spinChar (s : ℕ) {b : ℕ} (v : Word b) (t : Fin b → Mode s) : ℂ :=
  ∏ k : Fin b, rotor s (t k) ^ (v k).toNat

def wave (s : ℕ) {A : Type} {a b : ℕ} (f : A → Word a) (g : A → Word b)
    (p : Probe s a b) (x : A) : ℂ :=
  char (f x) p.1 * spinChar s (g x) p.2

theorem norm_wave (s : ℕ) {A : Type} {a b : ℕ} (f : A → Word a) (g : A → Word b)
    (p : Probe s a b) (x : A) :
    ‖wave s f g p x‖ = 1 := by
  simp [wave, norm_char, spinChar, norm_prod, norm_pow, rotor_norm]

def value (s : ℕ) {A : Type} {b : ℕ} (g : A → Word b) (u : Tuple s A) : ℝ :=
  ∏ k : Fin b, K s (row g u true k) (row g u false k)

theorem value_nonneg {s : ℕ} {A : Type} {b : ℕ} (hs : 1 ≤ s)
    (g : A → Word b) (u : Tuple s A) :
    0 ≤ value s g u :=
  prod_nonneg (fun _ _ ↦ K_nonneg hs _ _)

def packet {s : ℕ} {A : Type} (w : A → ℂ) (u : Tuple s A) : ℂ :=
  ∏ i : Slots s, phase i.1 (w (u i))

theorem split_packet (s : ℕ) {A : Type} {a b : ℕ}
    (f : A → Word a) (g : A → Word b) (p : Probe s a b) (u : Tuple s A) :
    packet (wave s f g p) u = term f p.1 u *
      ∏ k : Fin b, rotor s (p.2 k) ^ row g u true k *
        conj (rotor s (p.2 k) ^ row g u false k) := by
  have he (d : Bool) (x y : ℂ) : phase d (x * y) = phase d x * phase d y := by
    cases d <;> simp [phase]
  simp only [packet, wave, he, prod_mul_distrib]
  unfold term factor
  congr 1
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  simp only [phase, ite_true, Bool.false_eq_true, ite_false, ← map_prod, spinChar]
  rw [prod_comm, prod_comm (s := (univ : Finset (Fin s))) (t := (univ : Finset (Fin b))),
    map_prod, ← prod_mul_distrib]
  simp only [row, Finset.prod_pow_eq_pow_sum]
  rw [map_prod, prod_mul_distrib]

theorem packet_sum (s : ℕ) {A : Type} {a b : ℕ}
    (f : A → Word a) (g : A → Word b) (u : Tuple s A) :
    ∑ p : Probe s a b, (probeWeight s p : ℂ) * packet (wave s f g p) u =
      if Match f u then (volume s a : ℂ) * (value s g u : ℂ) else 0 := by
  rw [Fintype.sum_prod_type]
  have hterm (t1 : Points s a) (t2 : Fin b → Mode s) :
      (probeWeight s (t1, t2) : ℂ) * packet (wave s f g (t1, t2)) u =
        term f t1 u * ∏ k : Fin b, (prob s (t2 k) : ℂ) *
          (rotor s (t2 k) ^ row g u true k * conj (rotor s (t2 k) ^ row g u false k)) := by
    rw [split_packet, probeWeight, Complex.ofReal_prod, ← mul_assoc, mul_comm _ (term f t1 u),
      mul_assoc, ← prod_mul_distrib]
  simp_rw [hterm, ← mul_sum, ← sum_mul]
  rw [term_sum, ← Fintype.prod_sum (fun (k : Fin b) (m : Mode s) ↦
    (prob s m : ℂ) * (rotor s m ^ row g u true k * conj (rotor s m ^ row g u false k)))]
  have he (k : Fin b) := rotate_kernel (row_le g u true k) (row_le g u false k)
  simp_rw [he]
  unfold value
  rw [Complex.ofReal_prod]
  split <;> ring

def Q (s : ℕ) {A : Type} [Fintype A] {a b : ℕ} (f : A → Word a) (g : A → Word b) : ℝ :=
  ∑ u ∈ hits s f, value s g u

def signal (s : ℕ) {A : Type} [Fintype A] {a b : ℕ}
    (f : A → Word a) (g : A → Word b) (p : Probe s a b) : ℂ :=
  ∑ x : A, wave s f g p x

theorem formula (s : ℕ) {A : Type} [Fintype A] {a b : ℕ}
    (f : A → Word a) (g : A → Word b) (h : Tuple s A → ℝ) :
    volume s a * ∑ u ∈ hits s f, h u * value s g u =
      ∑ p : Probe s a b, probeWeight s p *
        (∑ u : Tuple s A, (h u : ℂ) * packet (wave s f g p) u).re := by
  have hlhs :
      volume s a * ∑ u ∈ hits s f, h u * value s g u =
        (∑ u : Tuple s A, (h u : ℂ) *
          ∑ p : Probe s a b, (probeWeight s p : ℂ) * packet (wave s f g p) u).re := by
    simp_rw [packet_sum, mul_ite, mul_zero]
    rw [← sum_filter]
    have hcast :
        (∑ u ∈ hits s f, (h u : ℂ) * ((volume s a : ℂ) * (value s g u : ℂ))) =
          (((volume s a * ∑ u ∈ hits s f, h u * value s g u) : ℝ) : ℂ) := by
      push_cast
      rw [mul_sum]
      apply sum_congr rfl
      intro u _
      ring
    change _ = (∑ u ∈ hits s f, (h u : ℂ) * ((volume s a : ℂ) * (value s g u : ℂ))).re
    rw [hcast, Complex.ofReal_re]
  rw [hlhs]
  simp_rw [mul_sum, ← mul_assoc, mul_comm (h _ : ℂ) (probeWeight s _ : ℂ), mul_assoc]
  rw [sum_comm, Complex.re_sum]
  apply sum_congr rfl
  intro p _
  rw [← mul_sum, Complex.re_ofReal_mul]

theorem packet_prod (s : ℕ) {A : Type} [Fintype A] (w : A → ℂ) (h : A → ℝ) :
    ∑ u : Tuple s A, ((∏ i : Slots s, h (u i) : ℝ) : ℂ) * packet w u =
      (‖∑ x : A, (h x : ℂ) * w x‖ : ℂ) ^ (2 * s) := by
  let e (i : Slots s) (x : A) : ℂ := (h x : ℂ) * phase i.1 (w x)
  have he (i : Slots s) : ∑ x : A, e i x = phase i.1 (∑ x : A, (h x : ℂ) * w x) := by
    unfold e phase
    split <;> simp
  simp only [packet, Complex.ofReal_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum e]
  simp_rw [he]
  exact prod_phase s _

theorem marked_sum (s : ℕ) {A : Type} [Fintype A] {a b : ℕ}
    (f : A → Word a) (g : A → Word b) (h : A → ℝ) :
    volume s a * ∑ u ∈ hits s f, (∏ i : Slots s, h (u i)) * value s g u =
      ∑ p : Probe s a b, probeWeight s p * ‖∑ x : A, (h x : ℂ) * wave s f g p x‖ ^ (2 * s) := by
  rw [formula s f g (fun u ↦ ∏ i : Slots s, h (u i))]
  simp only [packet_prod, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem moment_Q (s : ℕ) {A : Type} [Fintype A] {a b : ℕ}
    (f : A → Word a) (g : A → Word b) :
    volume s a * Q s f g =
      ∑ p : Probe s a b, probeWeight s p * ‖signal s f g p‖ ^ (2 * s) := by
  simpa [signal, Q] using marked_sum s f g (fun _ ↦ 1)

end TruthMines.Results.OddCosine
