module

public import TruthMines.Results.VandermondeSums.Kernel

/-!
# Weighted prefix-suffix moments, bit-flip lower bound, and repeated-slot absorption
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.VandermondeSums

open Finset Function Real
open scoped Classical ComplexConjugate

open TruthMines.Core.InformationTheory.SubsetSum

abbrev VProbe (s m a b : ℕ) := Points s a × (Fin b → Grid (s + m))

def vProbeWeight (s m : ℕ) {a b : ℕ} (p : VProbe s m a b) : ℝ :=
  ∏ k : Fin b, vProb s m (p.2 k)

theorem vProbeWeight_nonneg (s m : ℕ) {a b : ℕ} (p : VProbe s m a b) :
    0 ≤ vProbeWeight s m p :=
  prod_nonneg (fun _ _ ↦ vProb_nonneg s m _)

theorem vProbeWeight_sum (s m a b : ℕ) :
    ∑ p : VProbe s m a b, vProbeWeight s m p = volume s a := by
  rw [Fintype.sum_prod_type]
  simp only [vProbeWeight]
  have hprod : (∑ τ : Fin b → Grid (s + m), ∏ k : Fin b, vProb s m (τ k)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin b) (j : Grid (s + m)) ↦ vProb s m j)]
    simp [vProb_sum]
  simp_rw [hprod]
  rw [sum_const, card_univ, nsmul_eq_mul, card_points, mul_one]

def vSpinChar (s m : ℕ) {b : ℕ} (v : Word b) (τ : Fin b → Grid (s + m)) : ℂ :=
  ∏ k : Fin b, ζ (τ k) ^ (v k).toNat

def vWave (s m : ℕ) {A : Type} {a b : ℕ} (f : A → Word a) (g : A → Word b)
    (p : VProbe s m a b) (x : A) : ℂ :=
  char (f x) p.1 * vSpinChar s m (g x) p.2

theorem norm_vWave (s m : ℕ) {A : Type} {a b : ℕ} (f : A → Word a) (g : A → Word b)
    (p : VProbe s m a b) (x : A) :
    ‖vWave s m f g p x‖ = 1 := by
  simp [vWave, norm_char, vSpinChar, norm_prod, norm_pow, norm_ζ]

def vValue (s m : ℕ) {A : Type} {b : ℕ} (g : A → Word b) (u : Tuple s A) : ℝ :=
  ∏ k : Fin b, binomKernel s m (delta g u k).val

theorem vValue_nonneg (s m : ℕ) {A : Type} {b : ℕ} (g : A → Word b) (u : Tuple s A) :
    0 ≤ vValue s m g u :=
  prod_nonneg (fun _ _ ↦ binomKernel_nonneg s m _)

def vPacket {s : ℕ} {A : Type} (w : A → ℂ) (u : Tuple s A) : ℂ :=
  ∏ i : Slots s, phase i.1 (w (u i))

private theorem split_vPacket (s m : ℕ) {A : Type} {a b : ℕ}
    (f : A → Word a) (g : A → Word b) (p : VProbe s m a b) (u : Tuple s A) :
    vPacket (vWave s m f g p) u = term f p.1 u *
      ∏ k : Fin b, ζ (p.2 k) ^ row g u true k *
        conj (ζ (p.2 k) ^ row g u false k) := by
  have he (d : Bool) (x y : ℂ) : phase d (x * y) = phase d x * phase d y := by
    cases d <;> simp [phase]
  simp only [vPacket, vWave, he, prod_mul_distrib]
  unfold term factor
  congr 1
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  simp only [phase, ite_true, Bool.false_eq_true, ite_false, ← map_prod, vSpinChar]
  rw [prod_comm, prod_comm (s := (univ : Finset (Fin s))) (t := (univ : Finset (Fin b))),
    map_prod, ← prod_mul_distrib]
  simp only [row, Finset.prod_pow_eq_pow_sum]
  rw [map_prod, prod_mul_distrib]

private theorem vPacket_sum (s m : ℕ) {A : Type} {a b : ℕ}
    (f : A → Word a) (g : A → Word b) (u : Tuple s A) :
    ∑ p : VProbe s m a b, (vProbeWeight s m p : ℂ) * vPacket (vWave s m f g p) u =
      if Match f u then (volume s a : ℂ) * (vValue s m g u : ℂ) else 0 := by
  rw [Fintype.sum_prod_type]
  have hterm (t : Points s a) (τ : Fin b → Grid (s + m)) :
      (vProbeWeight s m (t, τ) : ℂ) * vPacket (vWave s m f g (t, τ)) u =
        term f t u * ∏ k : Fin b, (vProb s m (τ k) : ℂ) *
          (ζ (τ k) ^ row g u true k * conj (ζ (τ k) ^ row g u false k)) := by
    rw [split_vPacket, vProbeWeight, Complex.ofReal_prod, ← mul_assoc,
      mul_comm _ (term f t u), mul_assoc, ← prod_mul_distrib]
  simp_rw [hterm, ← mul_sum, ← sum_mul]
  rw [term_sum, ← Fintype.prod_sum (fun (k : Fin b) (j : Grid (s + m)) ↦
    (vProb s m j : ℂ) * (ζ j ^ row g u true k * conj (ζ j ^ row g u false k)))]
  have he (k : Fin b) := fourier_kernel (m := m) (row_le g u true k) (row_le g u false k)
  simp_rw [he]
  unfold vValue delta
  rw [Complex.ofReal_prod]
  split <;> ring

def VQ (s m : ℕ) {A : Type} [Fintype A] {a b : ℕ} (f : A → Word a) (g : A → Word b) : ℝ :=
  ∑ u ∈ hits s f, vValue s m g u

def vSignal (s m : ℕ) {A : Type} [Fintype A] {a b : ℕ}
    (f : A → Word a) (g : A → Word b) (p : VProbe s m a b) : ℂ :=
  ∑ x : A, vWave s m f g p x

theorem vFormula (s m : ℕ) {A : Type} [Fintype A] {a b : ℕ}
    (f : A → Word a) (g : A → Word b) (h : Tuple s A → ℝ) :
    volume s a * ∑ u ∈ hits s f, h u * vValue s m g u =
      ∑ p : VProbe s m a b, vProbeWeight s m p *
        (∑ u : Tuple s A, (h u : ℂ) * vPacket (vWave s m f g p) u).re := by
  have hlhs :
      volume s a * ∑ u ∈ hits s f, h u * vValue s m g u =
        (∑ u : Tuple s A, (h u : ℂ) *
          ∑ p : VProbe s m a b, (vProbeWeight s m p : ℂ) * vPacket (vWave s m f g p) u).re := by
    simp_rw [vPacket_sum, mul_ite, mul_zero]
    rw [← sum_filter]
    have hcast :
        (∑ u ∈ hits s f, (h u : ℂ) * ((volume s a : ℂ) * (vValue s m g u : ℂ))) =
          (((volume s a * ∑ u ∈ hits s f, h u * vValue s m g u) : ℝ) : ℂ) := by
      push_cast
      rw [mul_sum]
      apply sum_congr rfl
      intro u _
      ring
    change _ = (∑ u ∈ hits s f, (h u : ℂ) * ((volume s a : ℂ) * (vValue s m g u : ℂ))).re
    rw [hcast, Complex.ofReal_re]
  rw [hlhs]
  simp_rw [mul_sum, ← mul_assoc, mul_comm (h _ : ℂ) (vProbeWeight s m _ : ℂ), mul_assoc]
  rw [sum_comm, Complex.re_sum]
  apply sum_congr rfl
  intro p _
  rw [← mul_sum, Complex.re_ofReal_mul]

theorem VQ_fourier (s m : ℕ) {A : Type} [Fintype A] {a b : ℕ}
    (f : A → Word a) (g : A → Word b) :
    volume s a * VQ s m f g =
      ∑ p : VProbe s m a b, vProbeWeight s m p * ‖vSignal s m f g p‖ ^ (2 * s) := by
  have hprod (p : VProbe s m a b) :
      ∑ u : Tuple s A, ((1 : ℝ) : ℂ) * vPacket (vWave s m f g p) u =
        (‖vSignal s m f g p‖ : ℂ) ^ (2 * s) := by
    simp only [Complex.ofReal_one, one_mul, vPacket]
    rw [← Fintype.prod_sum (fun (i : Slots s) (x : A) ↦ phase i.1 (vWave s m f g p x))]
    have hs (i : Slots s) :
        (∑ x : A, phase i.1 (vWave s m f g p x)) = phase i.1 (vSignal s m f g p) := by
      unfold phase vSignal
      split <;> simp
    simp_rw [hs]
    exact prod_phase s _
  have h1 : VQ s m f g = ∑ u ∈ hits s f, (1 : ℝ) * vValue s m g u := by
    simp [VQ]
  rw [h1, vFormula]
  simp only [hprod, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem vValue_flip (s m : ℕ) {A : Type} {b : ℕ} (μ : Word b) (g : A → Word b) (u : Tuple s A) :
    vValue s m (Core.InformationTheory.SubsetSum.flip μ g) u = vValue s m g u := by
  unfold vValue
  apply prod_congr rfl
  intro k _
  cases hμ : μ k
  · have hrow (d : Bool) : row (Core.InformationTheory.SubsetSum.flip μ g) u d k = row g u d k := by
      simp [row, Core.InformationTheory.SubsetSum.flip, hμ]
    simp [delta, hrow]
  · have hrow (d : Bool) : row (Core.InformationTheory.SubsetSum.flip μ g) u d k + row g u d k = s := by
      unfold row
      rw [← sum_add_distrib]
      refine (sum_congr rfl (g := fun _ ↦ 1) ?_).trans (by simp)
      intro j _
      simp only [Core.InformationTheory.SubsetSum.flip, hμ, ite_true]
      cases g (u (d, j)) k <;> decide
    have ht := hrow true
    have hf := hrow false
    have hval : (delta (Core.InformationTheory.SubsetSum.flip μ g) u k).val = 2 * s - (delta g u k).val := by
      simp only [delta]
      omega
    rw [hval, binomKernel_flip (by have := (delta g u k).isLt; omega)]

theorem VQ_flip (s m : ℕ) {A : Type} [Fintype A] {a b : ℕ}
    (m₁ : Word a) (m₂ : Word b) (f : A → Word a) (g : A → Word b) :
    VQ s m (Core.InformationTheory.SubsetSum.flip m₁ f) (Core.InformationTheory.SubsetSum.flip m₂ g) = VQ s m f g := by
  have hhits : hits s (Core.InformationTheory.SubsetSum.flip m₁ f) = hits s f := by
    ext u
    simp [flip_match]
  simp only [VQ, hhits, vValue_flip]

private theorem flip_grid_sum {n q : ℕ} (w : Word n) (τ : Fin n → Grid q) :
    (∑ μ : Word n, ∏ k : Fin n,
        ζ (τ k) ^ (if μ k then !(w k) else w k).toNat) =
      ∏ k : Fin n, (ζ (τ k) + 1) := by
  rw [← Fintype.prod_sum (fun (k : Fin n) (d : Bool) ↦
    ζ (τ k) ^ (if d then !(w k) else w k).toNat)]
  apply prod_congr rfl
  intro k _
  rw [Fintype.sum_bool]
  cases w k <;> simp [add_comm]

private theorem flip_vSignal (s m : ℕ) {A : Type} [Fintype A] {a b : ℕ}
    (f : A → Word a) (g : A → Word b) (p : VProbe s m a b) :
    ∑ μ : Word a × Word b, vSignal s m (Core.InformationTheory.SubsetSum.flip μ.1 f) (Core.InformationTheory.SubsetSum.flip μ.2 g) p =
      (Fintype.card A : ℂ) * (∏ i : Fin a, (ζ (p.1 i) + 1)) *
        (∏ k : Fin b, (ζ (p.2 k) + 1)) := by
  unfold vSignal vWave
  rw [sum_comm]
  have hx (x : A) :
      (∑ μ : Word a × Word b,
          char (Core.InformationTheory.SubsetSum.flip μ.1 f x) p.1 * vSpinChar s m (Core.InformationTheory.SubsetSum.flip μ.2 g x) p.2) =
        (∏ i : Fin a, (ζ (p.1 i) + 1)) * (∏ k : Fin b, (ζ (p.2 k) + 1)) := by
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum]
    rw [← sum_mul]
    unfold char vSpinChar Core.InformationTheory.SubsetSum.flip
    rw [flip_grid_sum (f x) p.1, flip_grid_sum (g x) p.2]
  simp_rw [hx]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]

private theorem uniform_vMoment (s m : ℕ) {A : Type} [Fintype A] {a b : ℕ}
    (f : A → Word a) (g : A → Word b) :
    ∑ p : VProbe s m a b, vProbeWeight s m p *
        ‖∑ μ : Word a × Word b, vSignal s m (Core.InformationTheory.SubsetSum.flip μ.1 f) (Core.InformationTheory.SubsetSum.flip μ.2 g) p‖ ^ (2 * s) =
      (Fintype.card A : ℝ) ^ (2 * s) * volume s a * ((2 * s).choose s : ℝ) ^ a *
        ((2 : ℝ) ^ (2 * s) * base m / base (s + m)) ^ b := by
  simp only [flip_vSignal, norm_mul, Complex.norm_natCast, norm_prod, mul_pow]
  rw [Fintype.sum_prod_type]
  have hsplit (t : Points s a) (τ : Fin b → Grid (s + m)) :
      vProbeWeight s m (t, τ) *
          (((Fintype.card A : ℝ) ^ (2 * s) * (∏ i, ‖ζ (t i) + 1‖) ^ (2 * s)) *
            (∏ k, ‖ζ (τ k) + 1‖) ^ (2 * s)) =
        ((Fintype.card A : ℝ) ^ (2 * s) * ∏ i : Fin a, ‖ζ (t i) + 1‖ ^ (2 * s)) *
          (∏ k : Fin b, vProb s m (τ k) * ‖ζ (τ k) + 1‖ ^ (2 * s)) := by
    unfold vProbeWeight
    dsimp
    rw [← prod_pow, ← prod_pow, mul_left_comm (∏ k, vProb s m (τ k)), ← prod_mul_distrib]
  simp_rw [hsplit, ← mul_sum]
  rw [← sum_mul, ← mul_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin a) (j : Grid s) ↦ ‖ζ j + 1‖ ^ (2 * s)),
    ← Fintype.prod_sum (fun (_ : Fin b) (j : Grid (s + m)) ↦
      vProb s m j * ‖ζ j + 1‖ ^ (2 * s))]
  simp only [central, vandermonde_moment, prod_const, card_univ, Fintype.card_fin,
    mul_pow, volume]
  ring

/-- Universal bit-flip Jensen lower bound on `VQ s m f g`. -/
theorem VQ_lower (s m : ℕ) {A : Type} [Fintype A] {a b : ℕ}
    (f : A → Word a) (g : A → Word b) :
    (Fintype.card A : ℝ) ^ (2 * s) * base m ^ b ≤
      base s ^ a * base (s + m) ^ b * VQ s m f g := by
  let N : ℝ := Fintype.card (Word a × Word b)
  have hN : N = (2 : ℝ) ^ (a + b) := by
    simp [N, Word, pow_add]
  have hNpos : 0 < N := by rw [hN]; positivity
  have hcs : 0 < ((2 * s).choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hbsm : 0 < base (s + m) := base_pos (s + m)
  have hj := sum_le_sum (s := (univ : Finset (VProbe s m a b))) (fun p _ ↦
    mul_le_mul_of_nonneg_left
      (moment_jensen (fun μ : Word a × Word b ↦
        vSignal s m (Core.InformationTheory.SubsetSum.flip μ.1 f) (Core.InformationTheory.SubsetSum.flip μ.2 g) p) (2 * s))
      (vProbeWeight_nonneg s m p))
  have hlhs :
      (∑ p : VProbe s m a b, vProbeWeight s m p *
          (N * ‖∑ μ : Word a × Word b,
            vSignal s m (Core.InformationTheory.SubsetSum.flip μ.1 f) (Core.InformationTheory.SubsetSum.flip μ.2 g) p‖ ^ (2 * s))) =
        N * ((Fintype.card A : ℝ) ^ (2 * s) * volume s a * ((2 * s).choose s : ℝ) ^ a *
          ((2 : ℝ) ^ (2 * s) * base m / base (s + m)) ^ b) := by
    simp_rw [← mul_assoc, mul_comm _ N, mul_assoc]
    rw [← mul_sum, uniform_vMoment]
    ring
  have hrhs :
      (∑ p : VProbe s m a b, vProbeWeight s m p *
          (N ^ (2 * s) * ∑ μ : Word a × Word b,
            ‖vSignal s m (Core.InformationTheory.SubsetSum.flip μ.1 f) (Core.InformationTheory.SubsetSum.flip μ.2 g) p‖ ^ (2 * s))) =
        N * (N ^ (2 * s) * (volume s a * VQ s m f g)) := by
    have hterm (p : VProbe s m a b) :
        vProbeWeight s m p *
            (N ^ (2 * s) * ∑ μ : Word a × Word b,
              ‖vSignal s m (Core.InformationTheory.SubsetSum.flip μ.1 f) (Core.InformationTheory.SubsetSum.flip μ.2 g) p‖ ^ (2 * s)) =
          N ^ (2 * s) * ∑ μ : Word a × Word b,
            vProbeWeight s m p *
              ‖vSignal s m (Core.InformationTheory.SubsetSum.flip μ.1 f) (Core.InformationTheory.SubsetSum.flip μ.2 g) p‖ ^ (2 * s) := by
      rw [← mul_assoc, mul_comm (vProbeWeight s m p), mul_assoc, mul_sum]
    simp_rw [hterm]
    rw [← mul_sum, sum_comm]
    simp_rw [← VQ_fourier, VQ_flip]
    rw [sum_const, card_univ, nsmul_eq_mul]
    dsimp [N]
    ring
  rw [hlhs, hrhs] at hj
  have hh := le_of_mul_le_mul_left hj hNpos
  have hNpow : N ^ (2 * s) = ((2 : ℝ) ^ (2 * s)) ^ a * ((2 : ℝ) ^ (2 * s)) ^ b := by
    rw [hN]
    ring
  rw [hNpow] at hh
  have h2pos : 0 < ((2 : ℝ) ^ (2 * s)) ^ a * ((2 : ℝ) ^ (2 * s)) ^ b := by positivity
  apply le_of_mul_le_mul_left _ h2pos
  apply le_of_mul_le_mul_left _ (volume_pos s a)
  have hbase_s : base s ^ a * ((2 * s).choose s : ℝ) ^ a = ((2 : ℝ) ^ (2 * s)) ^ a := by
    unfold base
    rw [div_pow, div_mul_cancel₀ _ (pow_pos hcs a).ne']
  have hfrac_b : ((2 : ℝ) ^ (2 * s) * base m / base (s + m)) ^ b * base (s + m) ^ b =
      ((2 : ℝ) ^ (2 * s)) ^ b * base m ^ b := by
    rw [div_pow, div_mul_cancel₀ _ (pow_pos hbsm b).ne', mul_pow]
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (pow_nonneg (base_pos s).le a))
    (pow_nonneg hbsm.le b)
  calc
    volume s a * ((((2 : ℝ) ^ (2 * s)) ^ a * ((2 : ℝ) ^ (2 * s)) ^ b) *
        ((Fintype.card A : ℝ) ^ (2 * s) * base m ^ b))
      = base s ^ a * ((Fintype.card A : ℝ) ^ (2 * s) * volume s a * ((2 * s).choose s : ℝ) ^ a *
          ((2 : ℝ) ^ (2 * s) * base m / base (s + m)) ^ b) * base (s + m) ^ b := by
        calc
          _ = volume s a * (Fintype.card A : ℝ) ^ (2 * s) *
              (((2 : ℝ) ^ (2 * s)) ^ a) *
              (((2 : ℝ) ^ (2 * s)) ^ b * base m ^ b) := by ring
          _ = volume s a * (Fintype.card A : ℝ) ^ (2 * s) *
              (base s ^ a * ((2 * s).choose s : ℝ) ^ a) *
              (((2 : ℝ) ^ (2 * s) * base m / base (s + m)) ^ b * base (s + m) ^ b) := by
              rw [hbase_s, hfrac_b]
          _ = _ := by ring
    _ ≤ base s ^ a * ((((2 : ℝ) ^ (2 * s)) ^ a * ((2 : ℝ) ^ (2 * s)) ^ b) *
          (volume s a * VQ s m f g)) * base (s + m) ^ b := hmul
    _ = volume s a * ((((2 : ℝ) ^ (2 * s)) ^ a * ((2 : ℝ) ^ (2 * s)) ^ b) *
          (base s ^ a * base (s + m) ^ b * VQ s m f g)) := by ring

private theorem VQ_fixed_collision (s m : ℕ) {A : Type} [Fintype A] {a b : ℕ}
    (f : A → Word a) (g : A → Word b) (i j : Slots s) (x : A) :
    volume s a * ∑ u ∈ hits s f, same i j x u * vValue s m g u ≤
      ∑ p : VProbe s m a b, vProbeWeight s m p * ‖vSignal s m f g p‖ ^ (2 * s - 2) := by
  by_cases hij : i = j
  · subst j
    have h0 : (∑ u ∈ hits s f, same i i x u * vValue s m g u) = 0 :=
      sum_eq_zero (fun u _ ↦ by simp [same])
    rw [h0, mul_zero]
    exact sum_nonneg (fun p _ ↦ mul_nonneg (vProbeWeight_nonneg s m p) (by positivity))
  · let w (y : A) : ℝ := if y = x then 1 else 0
    have hsame (u : Tuple s A) : same i j x u = w (u i) * w (u j) := by
      unfold same w
      split_ifs <;> norm_num <;> tauto
    simp_rw [hsame]
    rw [vFormula]
    apply sum_le_sum
    intro p _
    apply mul_le_mul_of_nonneg_left _ (vProbeWeight_nonneg s m p)
    have hfp := factor_pair hij (vWave s m f g p) w
    change (∑ u : Tuple s A,
      ((w (u i) * w (u j) : ℝ) : ℂ) * (∏ k : Slots s, phase k.1 (vWave s m f g p (u k)))).re ≤ _
    rw [hfp]
    have hw (l : Slots s) :
        (∑ y : A, (w y : ℂ) * phase l.1 (vWave s m f g p y)) =
          phase l.1 (vWave s m f g p x) := by
      rw [sum_eq_single x]
      · simp [w]
      · intro y _ hne
        simp [w, hne]
      · simp
    rw [hw i, hw j]
    refine (Complex.re_le_norm _).trans_eq ?_
    simp only [norm_mul, norm_phase, norm_vWave, one_mul, remaining_norm hij, vSignal]

/-- Repeated-slot absorption bound on `bad s f`, free of any growing suffix factor. -/
theorem VQ_bad {s m : ℕ} (hs : 1 ≤ s) {A : Type} [Fintype A] {a b : ℕ}
    (f : A → Word a) (g : A → Word b) {d : ℝ} (hd : 0 ≤ d) :
    d * ∑ u ∈ bad s f, vValue s m g u ≤
      VQ s m f g + (d * ((2 * s : ℕ) : ℝ) ^ 2 * Fintype.card A) ^ s := by
  let k : ℝ := d * ((2 * s : ℕ) : ℝ) ^ 2 * Fintype.card A
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hwb := weighted_bad s f (vValue s m g) (vValue_nonneg s m g)
    (volume_pos s a).le (VQ_fixed_collision s m f g)
  apply le_of_mul_le_mul_left _ (volume_pos s a)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hwb hd).trans ?_
  have habs := sum_le_sum (s := (univ : Finset (VProbe s m a b))) (fun p _ ↦
    mul_le_mul_of_nonneg_left
      (absorb_power (x := ‖vSignal s m f g p‖) hs hk)
      (vProbeWeight_nonneg s m p))
  have hlhs :
      d * (((2 * s : ℕ) : ℝ) ^ 2 * (Fintype.card A : ℝ) *
        ∑ p : VProbe s m a b, vProbeWeight s m p * ‖vSignal s m f g p‖ ^ (2 * s - 2)) =
        ∑ p : VProbe s m a b,
          vProbeWeight s m p * (k * ‖vSignal s m f g p‖ ^ (2 * s - 2)) := by
    dsimp [k]
    rw [← mul_assoc, ← mul_assoc, mul_sum]
    apply sum_congr rfl
    intro p _
    ring
  rw [hlhs]
  refine habs.trans_eq ?_
  simp_rw [mul_add]
  rw [sum_add_distrib, ← VQ_fourier, ← sum_mul, vProbeWeight_sum]

end TruthMines.Results.VandermondeSums
