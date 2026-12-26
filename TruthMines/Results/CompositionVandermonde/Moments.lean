module

public import TruthMines.Results.CompositionVandermonde.Kernel
public import TruthMines.Results.Composition.Translation

/-!
# Weighted compositional Fourier moments, translation lower bound, and repeated-slot absorption
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.CompositionVandermonde

open Finset Function Real
open scoped Classical ComplexConjugate

open TruthMines.Core.InformationTheory.SubsetSum TruthMines.Results.Composition

abbrev CProbe (q s m a b : ℕ) := Points s (a * q) × (Fin b → QGrid q (s + m))

def cProbeWeight (q s m : ℕ) {a b : ℕ} (p : CProbe q s m a b) : ℝ :=
  ∏ k : Fin b, qProb q s m (p.2 k)

theorem cProbeWeight_nonneg (q s m : ℕ) {a b : ℕ} (p : CProbe q s m a b) :
    0 ≤ cProbeWeight q s m p :=
  prod_nonneg (fun _ _ ↦ qProb_nonneg q s m _)

theorem cProbeWeight_sum {q : ℕ} (hq : 2 ≤ q) (s m a b : ℕ) :
    ∑ p : CProbe q s m a b, cProbeWeight q s m p = volume s (a * q) := by
  rw [Fintype.sum_prod_type]
  simp only [cProbeWeight]
  have hprod : (∑ τ : Fin b → QGrid q (s + m), ∏ k : Fin b, qProb q s m (τ k)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin b) (γ : QGrid q (s + m)) ↦ qProb q s m γ)]
    simp [qProb_sum hq]
  simp_rw [hprod]
  rw [sum_const, card_univ, nsmul_eq_mul, card_points, mul_one]

def cSpinChar (q s m : ℕ) {b : ℕ} (v : Column q b) (τ : Fin b → QGrid q (s + m)) : ℂ :=
  ∏ k : Fin b, ζ (τ k (v k))

def cWave (q s m : ℕ) {A : Type} {a b : ℕ} (f : A → Column q a) (g : A → Column q b)
    (p : CProbe q s m a b) (x : A) : ℂ :=
  char (expand f x) p.1 * cSpinChar q s m (g x) p.2

theorem norm_cWave (q s m : ℕ) {A : Type} {a b : ℕ} (f : A → Column q a) (g : A → Column q b)
    (p : CProbe q s m a b) (x : A) :
    ‖cWave q s m f g p x‖ = 1 := by
  simp [cWave, norm_char, cSpinChar, norm_prod, norm_ζ]

def cValue (q s m : ℕ) {A : Type} {b : ℕ} (g : A → Column q b) (u : Tuple s A) : ℝ :=
  ∏ k : Fin b, qKernel q s m (fun c ↦ (delta (expand g) u (finProdFinEquiv (k, c))).val)

theorem cValue_nonneg (q s m : ℕ) {A : Type} {b : ℕ} (g : A → Column q b) (u : Tuple s A) :
    0 ≤ cValue q s m g u :=
  prod_nonneg (fun _ _ ↦ qKernel_nonneg q s m _)

def cPacket {s : ℕ} {A : Type} (w : A → ℂ) (u : Tuple s A) : ℂ :=
  ∏ i : Slots s, phase i.1 (w (u i))

private theorem prod_zeta_row {q s m b : ℕ} {A : Type}
    (g : A → Column q b) (τ : Fin b → QGrid q (s + m)) (u : Tuple s A) (d : Bool) (k : Fin b) :
    ∏ l : Fin s, ζ (τ k (g (u (d, l)) k)) =
      ∏ c : Fin q, ζ (τ k c) ^ row (expand g) u d (finProdFinEquiv (k, c)) := by
  have hrow (c : Fin q) :
      row (expand g) u d (finProdFinEquiv (k, c)) =
        ∑ l : Fin s, if g (u (d, l)) k = c then 1 else 0 := by
    unfold row
    simp only [expand_entry]
  simp_rw [hrow, ← Finset.prod_pow_eq_pow_sum]
  rw [prod_comm]
  apply prod_congr rfl
  intro l _
  rw [prod_eq_single (g (u (d, l)) k)]
  · simp
  · intro c _ hne
    simp [hne.symm]
  · simp

private theorem split_cPacket (q s m : ℕ) {A : Type} {a b : ℕ}
    (f : A → Column q a) (g : A → Column q b) (p : CProbe q s m a b) (u : Tuple s A) :
    cPacket (cWave q s m f g p) u = term (expand f) p.1 u *
      ∏ k : Fin b, ∏ c : Fin q,
        ζ (p.2 k c) ^ row (expand g) u true (finProdFinEquiv (k, c)) *
          conj (ζ (p.2 k c) ^ row (expand g) u false (finProdFinEquiv (k, c))) := by
  have he (d : Bool) (x y : ℂ) : phase d (x * y) = phase d x * phase d y := by
    cases d <;> simp [phase]
  simp only [cPacket, cWave, he, prod_mul_distrib]
  unfold term factor
  congr 1
  have hside (d : Bool) :
      ∏ l : Fin s, cSpinChar q s m (g (u (d, l))) p.2 =
        ∏ k : Fin b, ∏ c : Fin q,
          ζ (p.2 k c) ^ row (expand g) u d (finProdFinEquiv (k, c)) := by
    simp only [cSpinChar]
    rw [prod_comm]
    exact prod_congr rfl (fun k _ ↦ prod_zeta_row g p.2 u d k)
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  simp only [phase, ite_true, Bool.false_eq_true, ite_false, ← map_prod]
  rw [hside true, hside false, map_prod, ← prod_mul_distrib]

private theorem cPacket_sum {q : ℕ} (hq : 2 ≤ q) (s m : ℕ) {A : Type} {a b : ℕ}
    (f : A → Column q a) (g : A → Column q b) (u : Tuple s A) :
    ∑ p : CProbe q s m a b, (cProbeWeight q s m p : ℂ) * cPacket (cWave q s m f g p) u =
      if Match (expand f) u then (volume s (a * q) : ℂ) * (cValue q s m g u : ℂ) else 0 := by
  rw [Fintype.sum_prod_type]
  have hterm (t : Points s (a * q)) (τ : Fin b → QGrid q (s + m)) :
      (cProbeWeight q s m (t, τ) : ℂ) * cPacket (cWave q s m f g (t, τ)) u =
        term (expand f) t u * ∏ k : Fin b, (qProb q s m (τ k) : ℂ) *
          (∏ c : Fin q,
            ζ (τ k c) ^ row (expand g) u true (finProdFinEquiv (k, c)) *
              conj (ζ (τ k c) ^ row (expand g) u false (finProdFinEquiv (k, c)))) := by
    rw [split_cPacket, cProbeWeight, Complex.ofReal_prod, ← mul_assoc,
      mul_comm _ (term (expand f) t u), mul_assoc, ← prod_mul_distrib]
  simp_rw [hterm, ← mul_sum, ← sum_mul]
  rw [term_sum, ← Fintype.prod_sum (fun (k : Fin b) (γ : QGrid q (s + m)) ↦
    (qProb q s m γ : ℂ) *
      (∏ c : Fin q,
        ζ (γ c) ^ row (expand g) u true (finProdFinEquiv (k, c)) *
          conj (ζ (γ c) ^ row (expand g) u false (finProdFinEquiv (k, c)))))]
  have he (k : Fin b) := q_fourier_kernel (s := s) (m := m) hq
    (fun c ↦ row_le (expand g) u true (finProdFinEquiv (k, c)))
    (fun c ↦ row_le (expand g) u false (finProdFinEquiv (k, c)))
  simp_rw [he]
  unfold cValue delta
  rw [Complex.ofReal_prod]
  split <;> ring

def CQ (q s m : ℕ) {A : Type} [Fintype A] {a b : ℕ}
    (f : A → Column q a) (g : A → Column q b) : ℝ :=
  ∑ u ∈ hits s (expand f), cValue q s m g u

def cSignal (q s m : ℕ) {A : Type} [Fintype A] {a b : ℕ}
    (f : A → Column q a) (g : A → Column q b) (p : CProbe q s m a b) : ℂ :=
  ∑ x : A, cWave q s m f g p x

theorem cFormula {q : ℕ} (hq : 2 ≤ q) (s m : ℕ) {A : Type} [Fintype A] {a b : ℕ}
    (f : A → Column q a) (g : A → Column q b) (h : Tuple s A → ℝ) :
    volume s (a * q) * ∑ u ∈ hits s (expand f), h u * cValue q s m g u =
      ∑ p : CProbe q s m a b, cProbeWeight q s m p *
        (∑ u : Tuple s A, (h u : ℂ) * cPacket (cWave q s m f g p) u).re := by
  have hlhs :
      volume s (a * q) * ∑ u ∈ hits s (expand f), h u * cValue q s m g u =
        (∑ u : Tuple s A, (h u : ℂ) *
          ∑ p : CProbe q s m a b,
            (cProbeWeight q s m p : ℂ) * cPacket (cWave q s m f g p) u).re := by
    simp_rw [cPacket_sum hq, mul_ite, mul_zero]
    rw [← sum_filter]
    have hcast :
        (∑ u ∈ hits s (expand f),
            (h u : ℂ) * ((volume s (a * q) : ℂ) * (cValue q s m g u : ℂ))) =
          (((volume s (a * q) *
            ∑ u ∈ hits s (expand f), h u * cValue q s m g u) : ℝ) : ℂ) := by
      push_cast
      rw [mul_sum]
      apply sum_congr rfl
      intro u _
      ring
    change _ = (∑ u ∈ hits s (expand f),
      (h u : ℂ) * ((volume s (a * q) : ℂ) * (cValue q s m g u : ℂ))).re
    rw [hcast, Complex.ofReal_re]
  rw [hlhs]
  simp_rw [mul_sum, ← mul_assoc, mul_comm (h _ : ℂ) (cProbeWeight q s m _ : ℂ), mul_assoc]
  rw [sum_comm, Complex.re_sum]
  apply sum_congr rfl
  intro p _
  rw [← mul_sum, Complex.re_ofReal_mul]

theorem CQ_fourier {q : ℕ} (hq : 2 ≤ q) (s m : ℕ) {A : Type} [Fintype A] {a b : ℕ}
    (f : A → Column q a) (g : A → Column q b) :
    volume s (a * q) * CQ q s m f g =
      ∑ p : CProbe q s m a b, cProbeWeight q s m p * ‖cSignal q s m f g p‖ ^ (2 * s) := by
  have hprod (p : CProbe q s m a b) :
      ∑ u : Tuple s A, ((1 : ℝ) : ℂ) * cPacket (cWave q s m f g p) u =
        (‖cSignal q s m f g p‖ : ℂ) ^ (2 * s) := by
    simp only [Complex.ofReal_one, one_mul, cPacket]
    rw [← Fintype.prod_sum (fun (i : Slots s) (x : A) ↦ phase i.1 (cWave q s m f g p x))]
    have hs (i : Slots s) :
        (∑ x : A, phase i.1 (cWave q s m f g p x)) = phase i.1 (cSignal q s m f g p) := by
      unfold phase cSignal
      split <;> simp
    simp_rw [hs]
    exact prod_phase s _
  have h1 : CQ q s m f g = ∑ u ∈ hits s (expand f), (1 : ℝ) * cValue q s m g u := by
    simp [CQ]
  rw [h1, cFormula hq]
  simp only [hprod, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem cValue_shift {q : ℕ} [NeZero q] (s m : ℕ) {A : Type} {b : ℕ}
    (μ : Column q b) (g : A → Column q b) (u : Tuple s A) :
    cValue q s m (fun x ↦ g x + μ) u = cValue q s m g u := by
  unfold cValue
  apply prod_congr rfl
  intro k _
  have hrow (d : Bool) (c : Fin q) :
      row (expand (fun x ↦ g x + μ)) u d (finProdFinEquiv (k, c)) =
        row (expand g) u d (finProdFinEquiv (k, c - μ k)) := by
    unfold row
    simp only [expand_entry, Pi.add_apply]
    apply sum_congr rfl
    intro j _
    by_cases h : g (u (d, j)) k = c - μ k
    · rw [ite_eq_left (by rw [h, sub_add_cancel]), ite_eq_left h]
    · rw [ite_eq_right (fun hc ↦ h (by rw [← hc, add_sub_cancel_right])), ite_eq_right h]
  have hdel : (fun c : Fin q ↦
      (delta (expand (fun x ↦ g x + μ)) u (finProdFinEquiv (k, c))).val) =
      (fun c : Fin q ↦
        (delta (expand g) u (finProdFinEquiv (k, c - μ k))).val) := by
    funext c
    simp only [delta, hrow]
  rw [hdel, qKernel_shift s m (μ k) (fun d ↦ (delta (expand g) u (finProdFinEquiv (k, d))).val)]

theorem CQ_shift {q : ℕ} [NeZero q] (s m : ℕ) {A : Type} [Fintype A] {a b : ℕ}
    (m₁ : Column q a) (m₂ : Column q b) (f : A → Column q a) (g : A → Column q b) :
    CQ q s m (fun x ↦ f x + m₁) (fun x ↦ g x + m₂) = CQ q s m f g := by
  have hhits : hits s (expand (fun x ↦ f x + m₁)) = hits s (expand f) := by
    ext u
    simp only [mem_hits, match_iff, Pi.add_apply, balanced_add]
  simp only [CQ, hhits, cValue_shift]

private theorem shift_cSignal {q : ℕ} [NeZero q] (s m : ℕ) {A : Type} [Fintype A] {a b : ℕ}
    (f : A → Column q a) (g : A → Column q b) (p : CProbe q s m a b) :
    ∑ μ : Column q a × Column q b,
        cSignal q s m (fun x ↦ f x + μ.1) (fun x ↦ g x + μ.2) p =
      (Fintype.card A : ℂ) * amp (expand (id : Column q a → Column q a)) p.1 *
        (∏ k : Fin b, qSum (p.2 k)) := by
  unfold cSignal cWave
  rw [sum_comm]
  have hx (x : A) :
      (∑ μ : Column q a × Column q b,
          char (expand (fun y ↦ f y + μ.1) x) p.1 *
            cSpinChar q s m ((fun y ↦ g y + μ.2) x) p.2) =
        amp (expand (id : Column q a → Column q a)) p.1 *
          (∏ k : Fin b, qSum (p.2 k)) := by
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum]
    rw [← sum_mul]
    have h1 : (∑ m₁ : Column q a, char (expand (fun y ↦ f y + m₁) x) p.1) =
        amp (expand (id : Column q a → Column q a)) p.1 :=
      Equiv.sum_comp (Equiv.addLeft (f x)) (fun m₁ ↦ char (expand id m₁) p.1)
    have h2 : (∑ m₂ : Column q b, cSpinChar q s m (g x + m₂) p.2) =
        ∏ k : Fin b, qSum (p.2 k) := by
      unfold cSpinChar
      simp only [Pi.add_apply]
      rw [← Fintype.prod_sum (fun (k : Fin b) (d : Fin q) ↦ ζ (p.2 k (g x k + d)))]
      apply prod_congr rfl
      intro k _
      exact Equiv.sum_comp (Equiv.addLeft (g x k)) (fun c ↦ ζ (p.2 k c))
    rw [h1, h2]
  simp_rw [hx]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]

private theorem uniform_cMoment {q : ℕ} (hq : 2 ≤ q) (s m : ℕ)
    {A : Type} [Fintype A] {a b : ℕ} (f : A → Column q a) (g : A → Column q b) :
    let _ : NeZero q := ⟨by omega⟩
    ∑ p : CProbe q s m a b, cProbeWeight q s m p *
        ‖∑ μ : Column q a × Column q b,
          cSignal q s m (fun x ↦ f x + μ.1) (fun x ↦ g x + μ.2) p‖ ^ (2 * s) =
      (Fintype.card A : ℝ) ^ (2 * s) * volume s (a * q) * ((ties q s).card : ℝ) ^ a *
        ((q : ℝ) ^ (2 * s) * inverseChance q m / inverseChance q (s + m)) ^ b := by
  let _ : NeZero q := ⟨by omega⟩
  simp only [shift_cSignal, norm_mul, Complex.norm_natCast, norm_prod, mul_pow]
  rw [Fintype.sum_prod_type]
  have hsplit (t : Points s (a * q)) (τ : Fin b → QGrid q (s + m)) :
      cProbeWeight q s m (t, τ) *
          (((Fintype.card A : ℝ) ^ (2 * s) *
              ‖amp (expand (id : Column q a → Column q a)) t‖ ^ (2 * s)) *
            (∏ k : Fin b, ‖qSum (τ k)‖) ^ (2 * s)) =
        ((Fintype.card A : ℝ) ^ (2 * s) *
            ‖amp (expand (id : Column q a → Column q a)) t‖ ^ (2 * s)) *
          (∏ k : Fin b, qProb q s m (τ k) * ‖qSum (τ k)‖ ^ (2 * s)) := by
    unfold cProbeWeight
    dsimp
    rw [← prod_pow, mul_left_comm (∏ k, qProb q s m (τ k)), ← prod_mul_distrib]
  simp_rw [hsplit, ← mul_sum]
  rw [← sum_mul, ← mul_sum, ← fourier s (expand (id : Column q a → Column q a)),
    uniform_energy, ← Fintype.prod_sum (fun (_ : Fin b) (γ : QGrid q (s + m)) ↦
      qProb q s m γ * ‖qSum γ‖ ^ (2 * s))]
  simp only [q_vandermonde_moment hq, prod_const, card_univ, Fintype.card_fin]
  ring

/-- Universal translation Jensen lower bound on `CQ q s m f g`. -/
theorem CQ_lower {q : ℕ} (hq : 2 ≤ q) (s m : ℕ) {A : Type} [Fintype A] {a b : ℕ}
    (f : A → Column q a) (g : A → Column q b) :
    (Fintype.card A : ℝ) ^ (2 * s) * inverseChance q m ^ b ≤
      inverseChance q s ^ a * inverseChance q (s + m) ^ b * CQ q s m f g := by
  let _ : NeZero q := ⟨by omega⟩
  let N : ℝ := Fintype.card (Column q a × Column q b)
  have hN : N = (q : ℝ) ^ (a + b) := by
    simp [N, Column, pow_add]
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hNpos : 0 < N := by rw [hN]; exact pow_pos hq_pos (a + b)
  have hts : 0 < ((ties q s).card : ℝ) := ties_pos hq s
  have hIs : 0 < inverseChance q s := div_pos (pow_pos hq_pos _) hts
  have hIsm : 0 < inverseChance q (s + m) :=
    div_pos (pow_pos hq_pos _) (ties_pos hq (s + m))
  have hj := sum_le_sum (s := (univ : Finset (CProbe q s m a b))) (fun p _ ↦
    mul_le_mul_of_nonneg_left
      (moment_jensen (fun μ : Column q a × Column q b ↦
        cSignal q s m (fun x ↦ f x + μ.1) (fun x ↦ g x + μ.2) p) (2 * s))
      (cProbeWeight_nonneg q s m p))
  have hlhs :
      (∑ p : CProbe q s m a b, cProbeWeight q s m p *
          (N * ‖∑ μ : Column q a × Column q b,
            cSignal q s m (fun x ↦ f x + μ.1) (fun x ↦ g x + μ.2) p‖ ^ (2 * s))) =
        N * ((Fintype.card A : ℝ) ^ (2 * s) * volume s (a * q) * ((ties q s).card : ℝ) ^ a *
          ((q : ℝ) ^ (2 * s) * inverseChance q m / inverseChance q (s + m)) ^ b) := by
    simp_rw [← mul_assoc, mul_comm _ N, mul_assoc]
    rw [← mul_sum, uniform_cMoment hq]
    ring
  have hrhs :
      (∑ p : CProbe q s m a b, cProbeWeight q s m p *
          (N ^ (2 * s) * ∑ μ : Column q a × Column q b,
            ‖cSignal q s m (fun x ↦ f x + μ.1) (fun x ↦ g x + μ.2) p‖ ^ (2 * s))) =
        N * (N ^ (2 * s) * (volume s (a * q) * CQ q s m f g)) := by
    have hterm (p : CProbe q s m a b) :
        cProbeWeight q s m p *
            (N ^ (2 * s) * ∑ μ : Column q a × Column q b,
              ‖cSignal q s m (fun x ↦ f x + μ.1) (fun x ↦ g x + μ.2) p‖ ^ (2 * s)) =
          N ^ (2 * s) * ∑ μ : Column q a × Column q b,
            cProbeWeight q s m p *
              ‖cSignal q s m (fun x ↦ f x + μ.1) (fun x ↦ g x + μ.2) p‖ ^ (2 * s) := by
      rw [← mul_assoc, mul_comm (cProbeWeight q s m p), mul_assoc, mul_sum]
    simp_rw [hterm]
    rw [← mul_sum, sum_comm]
    simp_rw [← CQ_fourier hq, CQ_shift]
    rw [sum_const, card_univ, nsmul_eq_mul]
    dsimp [N]
    ring
  rw [hlhs, hrhs] at hj
  have hh := le_of_mul_le_mul_left hj hNpos
  have hNpow : N ^ (2 * s) = ((q : ℝ) ^ (2 * s)) ^ a * ((q : ℝ) ^ (2 * s)) ^ b := by
    rw [hN]
    ring
  rw [hNpow] at hh
  have hq2pos : 0 < ((q : ℝ) ^ (2 * s)) ^ a * ((q : ℝ) ^ (2 * s)) ^ b :=
    mul_pos (pow_pos (pow_pos hq_pos _) a) (pow_pos (pow_pos hq_pos _) b)
  apply le_of_mul_le_mul_left _ hq2pos
  apply le_of_mul_le_mul_left _ (volume_pos s (a * q))
  have hbase_s : inverseChance q s ^ a * ((ties q s).card : ℝ) ^ a =
      ((q : ℝ) ^ (2 * s)) ^ a := by
    unfold inverseChance
    rw [div_pow, div_mul_cancel₀ _ (pow_pos hts a).ne']
  have hfrac_b : ((q : ℝ) ^ (2 * s) * inverseChance q m / inverseChance q (s + m)) ^ b *
      inverseChance q (s + m) ^ b =
      ((q : ℝ) ^ (2 * s)) ^ b * inverseChance q m ^ b := by
    rw [div_pow, div_mul_cancel₀ _ (pow_pos hIsm b).ne', mul_pow]
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (pow_nonneg hIs.le a))
    (pow_nonneg hIsm.le b)
  calc
    volume s (a * q) * ((((q : ℝ) ^ (2 * s)) ^ a * ((q : ℝ) ^ (2 * s)) ^ b) *
        ((Fintype.card A : ℝ) ^ (2 * s) * inverseChance q m ^ b))
      = inverseChance q s ^ a *
          ((Fintype.card A : ℝ) ^ (2 * s) * volume s (a * q) * ((ties q s).card : ℝ) ^ a *
            ((q : ℝ) ^ (2 * s) * inverseChance q m / inverseChance q (s + m)) ^ b) *
          inverseChance q (s + m) ^ b := by
        calc
          _ = volume s (a * q) * (Fintype.card A : ℝ) ^ (2 * s) *
              (((q : ℝ) ^ (2 * s)) ^ a) *
              (((q : ℝ) ^ (2 * s)) ^ b * inverseChance q m ^ b) := by ring
          _ = volume s (a * q) * (Fintype.card A : ℝ) ^ (2 * s) *
              (inverseChance q s ^ a * ((ties q s).card : ℝ) ^ a) *
              (((q : ℝ) ^ (2 * s) * inverseChance q m / inverseChance q (s + m)) ^ b *
                inverseChance q (s + m) ^ b) := by
              rw [hbase_s, hfrac_b]
          _ = _ := by ring
    _ ≤ inverseChance q s ^ a *
          ((((q : ℝ) ^ (2 * s)) ^ a * ((q : ℝ) ^ (2 * s)) ^ b) *
            (volume s (a * q) * CQ q s m f g)) *
          inverseChance q (s + m) ^ b := hmul
    _ = volume s (a * q) * ((((q : ℝ) ^ (2 * s)) ^ a * ((q : ℝ) ^ (2 * s)) ^ b) *
          (inverseChance q s ^ a * inverseChance q (s + m) ^ b * CQ q s m f g)) := by ring

private theorem CQ_fixed_collision {q : ℕ} (hq : 2 ≤ q) (s m : ℕ)
    {A : Type} [Fintype A] {a b : ℕ}
    (f : A → Column q a) (g : A → Column q b) (i j : Slots s) (x : A) :
    volume s (a * q) * ∑ u ∈ hits s (expand f), same i j x u * cValue q s m g u ≤
      ∑ p : CProbe q s m a b, cProbeWeight q s m p * ‖cSignal q s m f g p‖ ^ (2 * s - 2) := by
  by_cases hij : i = j
  · subst j
    have h0 : (∑ u ∈ hits s (expand f), same i i x u * cValue q s m g u) = 0 :=
      sum_eq_zero (fun u _ ↦ by simp [same])
    rw [h0, mul_zero]
    exact sum_nonneg (fun p _ ↦ mul_nonneg (cProbeWeight_nonneg q s m p) (by positivity))
  · let w (y : A) : ℝ := if y = x then 1 else 0
    have hsame (u : Tuple s A) : same i j x u = w (u i) * w (u j) := by
      unfold same w
      split_ifs <;> norm_num <;> tauto
    simp_rw [hsame]
    rw [cFormula hq]
    apply sum_le_sum
    intro p _
    apply mul_le_mul_of_nonneg_left _ (cProbeWeight_nonneg q s m p)
    have hfp := factor_pair hij (cWave q s m f g p) w
    change (∑ u : Tuple s A,
      ((w (u i) * w (u j) : ℝ) : ℂ) * (∏ k : Slots s, phase k.1 (cWave q s m f g p (u k)))).re ≤ _
    rw [hfp]
    have hw (l : Slots s) :
        (∑ y : A, (w y : ℂ) * phase l.1 (cWave q s m f g p y)) =
          phase l.1 (cWave q s m f g p x) := by
      rw [sum_eq_single x]
      · simp [w]
      · intro y _ hne
        simp [w, hne]
      · simp
    rw [hw i, hw j]
    refine (Complex.re_le_norm _).trans_eq ?_
    simp only [norm_mul, norm_phase, norm_cWave, one_mul, remaining_norm hij, cSignal]

/-- Repeated-slot absorption bound on `bad s (expand f)` with constant coefficient. -/
theorem CQ_bad {q s m : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s) {A : Type} [Fintype A] {a b : ℕ}
    (f : A → Column q a) (g : A → Column q b) {d : ℝ} (hd : 0 ≤ d) :
    d * ∑ u ∈ bad s (expand f), cValue q s m g u ≤
      CQ q s m f g + (d * ((2 * s : ℕ) : ℝ) ^ 2 * Fintype.card A) ^ s := by
  let k : ℝ := d * ((2 * s : ℕ) : ℝ) ^ 2 * Fintype.card A
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hwb := weighted_bad s (expand f) (cValue q s m g) (cValue_nonneg q s m g)
    (volume_pos s (a * q)).le (CQ_fixed_collision hq s m f g)
  apply le_of_mul_le_mul_left _ (volume_pos s (a * q))
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hwb hd).trans ?_
  have habs := sum_le_sum (s := (univ : Finset (CProbe q s m a b))) (fun p _ ↦
    mul_le_mul_of_nonneg_left
      (absorb_power (x := ‖cSignal q s m f g p‖) hs hk)
      (cProbeWeight_nonneg q s m p))
  have hlhs :
      d * (((2 * s : ℕ) : ℝ) ^ 2 * (Fintype.card A : ℝ) *
        ∑ p : CProbe q s m a b,
          cProbeWeight q s m p * ‖cSignal q s m f g p‖ ^ (2 * s - 2)) =
        ∑ p : CProbe q s m a b,
          cProbeWeight q s m p * (k * ‖cSignal q s m f g p‖ ^ (2 * s - 2)) := by
    dsimp [k]
    rw [← mul_assoc, ← mul_assoc, mul_sum]
    apply sum_congr rfl
    intro p _
    ring
  rw [hlhs]
  refine habs.trans_eq ?_
  simp_rw [mul_add]
  rw [sum_add_distrib, ← CQ_fourier hq, ← sum_mul, cProbeWeight_sum hq]

end TruthMines.Results.CompositionVandermonde
