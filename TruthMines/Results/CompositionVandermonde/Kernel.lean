module

public import TruthMines.Results.Composition.Histograms

/-!
# Multi-band multinomial Vandermonde kernels on a `q`-ary discrete phase grid

For an alphabet size `q ≥ 2`, half-order `s`, and half-width `m`, weighting
`Fin q → Grid (s + m)` by `‖∑_{c : Fin q} ζ (τ c)‖ ^ (2m)` yields a nonnegative
discrete probability measure `qProb q s m` whose Fourier transform at histogram
pair `(a, b)` (`a c, b c ≤ s`) is a compactly supported positive-definite
multinomial convolution kernel `qKernel q s m`, and whose `(2s)`-th translation
moment evaluates in closed form to `q^(2s) * inverseChance q m / inverseChance q (s + m)`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.CompositionVandermonde

open Finset Function Real
open scoped Classical ComplexConjugate

open TruthMines.Core.InformationTheory.SubsetSum TruthMines.Results.Composition

abbrev QGrid (q N : ℕ) := Fin q → Grid N

def qSum {q N : ℕ} (τ : QGrid q N) : ℂ :=
  ∑ c : Fin q, ζ (τ c)

/-- Nonnegative multinomial phase weights of order `m` on `Fin q → Grid (s + m)`. -/
def qProb (q s m : ℕ) (τ : QGrid q (s + m)) : ℝ :=
  ‖qSum τ‖ ^ (2 * m) /
    ((((2 * (s + m) + 1 : ℕ) : ℝ) ^ q) * ((ties q m).card : ℝ))

theorem qProb_nonneg (q s m : ℕ) (τ : QGrid q (s + m)) : 0 ≤ qProb q s m τ := by
  unfold qProb
  positivity

/-- Shifted multinomial difference kernel on `n c = a c + s - b c`, centered at `fun _ ↦ s`. -/
def qMatches (q s m : ℕ) (n : Fin q → ℕ) : Finset (Tuple m (Fin q)) :=
  univ.filter (fun v : Tuple m (Fin q) ↦
    ∀ c : Fin q, n c + tally (half v true) c = s + tally (half v false) c)

def qKernel (q s m : ℕ) (n : Fin q → ℕ) : ℝ :=
  ((qMatches q s m n).card : ℝ) / ((ties q m).card : ℝ)

theorem qKernel_nonneg (q s m : ℕ) (n : Fin q → ℕ) : 0 ≤ qKernel q s m n := by
  unfold qKernel
  positivity

theorem qMatches_center (q s m : ℕ) :
    qMatches q s m (fun _ ↦ s) = ties q m := by
  ext v
  simp only [qMatches, ties, mem_filter, mem_univ, true_and, balanced]
  constructor
  · intro h
    funext c
    exact Nat.add_left_cancel (h c)
  · intro h c
    rw [congrFun h c]

theorem qKernel_center {q : ℕ} (hq : 2 ≤ q) (s m : ℕ) :
    qKernel q s m (fun _ ↦ s) = 1 := by
  unfold qKernel
  rw [qMatches_center, div_self (ties_pos hq m).ne']

theorem qKernel_shift {q : ℕ} [NeZero q] (s m : ℕ) (d : Fin q) (n : Fin q → ℕ) :
    qKernel q s m (fun c ↦ n (c - d)) = qKernel q s m n := by
  unfold qKernel
  congr 2
  let e : Tuple m (Fin q) ≃ Tuple m (Fin q) :=
    { toFun := fun v j ↦ v j - d
      invFun := fun v j ↦ v j + d
      left_inv := fun v ↦ by funext j; exact sub_add_cancel (v j) d
      right_inv := fun v ↦ by funext j; exact add_sub_cancel_right (v j) d }
  rw [← card_map e.toEmbedding]
  congr 1
  ext v
  simp only [mem_map_equiv, qMatches, mem_filter, mem_univ, true_and]
  have htally (b : Bool) (c : Fin q) :
      tally (half (e.symm v) b) c = tally (half v b) (c - d) := by
    unfold tally half
    apply sum_congr rfl
    intro j _
    change (if v (b, j) + d = c then 1 else 0) = if v (b, j) = c - d then 1 else 0
    by_cases h : v (b, j) = c - d
    · rw [ite_eq_left (by rw [h, sub_add_cancel]), ite_eq_left h]
    · rw [ite_eq_right (fun hc ↦ h (by rw [← hc, add_sub_cancel_right])), ite_eq_right h]
  constructor
  · intro h c
    have hc := h (c + d)
    simpa [htally, add_sub_cancel_right] using hc
  · intro h c
    simpa [htally] using h (c - d)

private theorem tally_le {q m : ℕ} (w : Fin m → Fin q) (c : Fin q) : tally w c ≤ m :=
  (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ c)).trans_eq (tally_sum w)

private theorem prod_zeta_tally {q N k : ℕ} (τ : QGrid q N) (w : Fin k → Fin q) :
    ∏ l : Fin k, ζ (τ (w l)) = ∏ c : Fin q, ζ (τ c) ^ tally w c := by
  unfold tally
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [prod_comm]
  apply prod_congr rfl
  intro l _
  rw [prod_eq_single (w l)]
  · simp
  · intro c _ hne
    simp [hne.symm]
  · simp

private theorem qSum_pow_moment {q N k : ℕ} (τ : QGrid q N) :
    (‖qSum τ‖ : ℂ) ^ (2 * k) =
      ∑ v : Tuple k (Fin q),
        ∏ c : Fin q, ζ (τ c) ^ tally (half v true) c *
          conj (ζ (τ c) ^ tally (half v false) c) := by
  rw [← prod_phase k (qSum τ)]
  have hphase (j : Slots k) :
      phase j.1 (qSum τ) = ∑ c : Fin q, phase j.1 (ζ (τ c)) := by
    unfold phase qSum
    split <;> simp
  simp_rw [hphase]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro v _
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  simp only [phase, ite_true, Bool.false_eq_true, ite_false, ← map_prod]
  change (∏ l : Fin k, ζ (τ (half v true l))) *
    conj (∏ l : Fin k, ζ (τ (half v false l))) = _
  rw [prod_zeta_tally, prod_zeta_tally, map_prod, ← prod_mul_distrib]

/-- Unnormalized Fourier transform of `‖qSum τ‖^(2m)` on `Fin q → Grid (s + m)`. -/
private theorem q_fourier_raw {q s m : ℕ} {a b_vec : Fin q → ℕ}
    (ha : ∀ c, a c ≤ s) (hb : ∀ c, b_vec c ≤ s) :
    ∑ τ : QGrid q (s + m),
        (‖qSum τ‖ : ℂ) ^ (2 * m) *
          (∏ c : Fin q, ζ (τ c) ^ a c * conj (ζ (τ c) ^ b_vec c)) =
      (((2 * (s + m) + 1 : ℕ) : ℂ) ^ q) *
        ((qMatches q s m (fun c ↦ a c + s - b_vec c)).card : ℂ) := by
  have hterm (τ : QGrid q (s + m)) :
      (‖qSum τ‖ : ℂ) ^ (2 * m) *
          (∏ c : Fin q, ζ (τ c) ^ a c * conj (ζ (τ c) ^ b_vec c)) =
        ∑ v : Tuple m (Fin q),
          ∏ c : Fin q, ζ (τ c) ^ (a c + tally (half v true) c) *
            conj (ζ (τ c) ^ (b_vec c + tally (half v false) c)) := by
    rw [qSum_pow_moment, sum_mul]
    apply sum_congr rfl
    intro v _
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro c _
    rw [pow_add, pow_add, map_mul]
    ring
  simp_rw [hterm]
  rw [sum_comm]
  have hv (v : Tuple m (Fin q)) :
      (∑ τ : QGrid q (s + m),
          ∏ c : Fin q, ζ (τ c) ^ (a c + tally (half v true) c) *
            conj (ζ (τ c) ^ (b_vec c + tally (half v false) c))) =
        if v ∈ qMatches q s m (fun c ↦ a c + s - b_vec c) then
          (((2 * (s + m) + 1 : ℕ) : ℂ) ^ q)
        else 0 := by
    rw [← Fintype.prod_sum (fun (c : Fin q) (j : Grid (s + m)) ↦
      ζ j ^ (a c + tally (half v true) c) *
        conj (ζ j ^ (b_vec c + tally (half v false) c)))]
    have horth (c : Fin q) :
        (∑ j : Grid (s + m),
            ζ j ^ (a c + tally (half v true) c) *
              conj (ζ j ^ (b_vec c + tally (half v false) c))) =
          if a c + tally (half v true) c = b_vec c + tally (half v false) c then
            ((2 * (s + m) + 1 : ℕ) : ℂ)
          else 0 := by
      have ht1 := tally_le (half v true) c
      have ht2 := tally_le (half v false) c
      have hac := ha c
      have hbc := hb c
      exact orthogonal (s := s + m) (by omega) (by omega)
    simp_rw [horth]
    have hiff : v ∈ qMatches q s m (fun c ↦ a c + s - b_vec c) ↔
        ∀ c : Fin q, a c + tally (half v true) c = b_vec c + tally (half v false) c := by
      simp only [qMatches, mem_filter, mem_univ, true_and]
      apply forall_congr'
      intro c
      have hbc := hb c
      omega
    by_cases hm : v ∈ qMatches q s m (fun c ↦ a c + s - b_vec c)
    · rw [ite_eq_left hm]
      have hall := hiff.mp hm
      simp [hall]
    · rw [ite_eq_right hm]
      have hnot : ¬ ∀ c : Fin q,
          a c + tally (half v true) c = b_vec c + tally (half v false) c :=
        fun hall ↦ hm (hiff.mpr hall)
      push Not at hnot
      obtain ⟨c, hc⟩ := hnot
      exact prod_eq_zero (mem_univ c) (ite_eq_right hc)
  simp_rw [hv]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_comm]

/-- Discrete Fourier transform of `qProb q s m` at histogram pair `(a, b_vec)` (`a c, b_vec c ≤ s`). -/
theorem q_fourier_kernel {q s m : ℕ} (hq : 2 ≤ q) {a b_vec : Fin q → ℕ}
    (ha : ∀ c, a c ≤ s) (hb : ∀ c, b_vec c ≤ s) :
    ∑ τ : QGrid q (s + m),
        (qProb q s m τ : ℂ) *
          (∏ c : Fin q, ζ (τ c) ^ a c * conj (ζ (τ c) ^ b_vec c)) =
      (qKernel q s m (fun c ↦ a c + s - b_vec c) : ℂ) := by
  have hgrid : (((2 * (s + m) + 1 : ℕ) : ℂ) ^ q) ≠ 0 :=
    pow_ne_zero q (Nat.cast_ne_zero.mpr (by omega))
  have hties : (((ties q m).card : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (ties_pos hq m).ne'
  have hrew (τ : QGrid q (s + m)) :
      (qProb q s m τ : ℂ) *
          (∏ c : Fin q, ζ (τ c) ^ a c * conj (ζ (τ c) ^ b_vec c)) =
        ((‖qSum τ‖ : ℂ) ^ (2 * m) *
          (∏ c : Fin q, ζ (τ c) ^ a c * conj (ζ (τ c) ^ b_vec c))) *
          ((((2 * (s + m) + 1 : ℕ) : ℂ) ^ q) * ((ties q m).card : ℂ))⁻¹ := by
    unfold qProb
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast, Complex.ofReal_natCast, div_mul_eq_mul_div, div_eq_mul_inv]
  simp_rw [hrew]
  rw [← sum_mul, q_fourier_raw ha hb, ← div_eq_mul_inv,
    mul_div_mul_left _ _ hgrid]
  unfold qKernel
  rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]

theorem qProb_sum {q : ℕ} (hq : 2 ≤ q) (s m : ℕ) :
    ∑ τ : QGrid q (s + m), qProb q s m τ = 1 := by
  apply Complex.ofReal_injective
  have h := q_fourier_kernel (s := s) (m := m) hq
    (a := fun _ ↦ 0) (b_vec := fun _ ↦ 0) (fun _ ↦ Nat.zero_le s) (fun _ ↦ Nat.zero_le s)
  simpa [qKernel_center hq] using h

/-- Exact central `(2k)`-th moment of `qSum` on `Fin q → Grid k`. -/
theorem q_central (q k : ℕ) :
    ∑ τ : QGrid q k, ‖qSum τ‖ ^ (2 * k) =
      (((2 * k + 1 : ℕ) : ℝ) ^ q) * ((ties q k).card : ℝ) := by
  apply Complex.ofReal_injective
  have h := q_fourier_raw (q := q) (s := 0) (m := k)
    (a := fun _ ↦ 0) (b_vec := fun _ ↦ 0) (fun _ ↦ le_refl 0) (fun _ ↦ le_refl 0)
  have hk0 : 0 + k = k := Nat.zero_add k
  rw [hk0] at h
  simp only [pow_zero, map_one, mul_one, prod_const_one,
    Nat.sub_zero, qMatches_center] at h
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_natCast]
  simpa [Complex.ofReal_pow] using h

/-- Any injective family of difference vectors sums to at most `inverseChance q m`
under `qKernel q s m`. -/
theorem sum_qKernel_le {α : Type*} [Fintype α] {q : ℕ} (hq : 2 ≤ q) (s m : ℕ)
    (ι : α → (Fin q → ℕ)) (hι : Injective ι) :
    ∑ z : α, qKernel q s m (ι z) ≤ inverseChance q m := by
  have hties : (0 : ℝ) < (ties q m).card := ties_pos hq m
  have hrew : ∑ z : α, qKernel q s m (ι z) =
      (∑ z : α, ((qMatches q s m (ι z)).card : ℝ)) / ((ties q m).card : ℝ) := by
    unfold qKernel
    simp only [div_eq_mul_inv, ← sum_mul]
  rw [hrew, inverseChance]
  apply div_le_div_of_nonneg_right _ hties.le
  have hcard (z : α) : ((qMatches q s m (ι z)).card : ℝ) =
      ∑ v : Tuple m (Fin q), if v ∈ qMatches q s m (ι z) then (1 : ℝ) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  simp_rw [hcard]
  rw [sum_comm]
  have hv (v : Tuple m (Fin q)) :
      (∑ z : α, if v ∈ qMatches q s m (ι z) then (1 : ℝ) else 0) ≤ 1 := by
    by_cases hex : ∃ z : α, v ∈ qMatches q s m (ι z)
    · rcases hex with ⟨z₀, hz₀⟩
      rw [sum_eq_single z₀]
      · simp [hz₀]
      · intro z _ hne
        rw [ite_eq_right]
        intro hz
        apply hne
        apply hι
        funext c
        simp only [qMatches, mem_filter, mem_univ, true_and] at hz₀ hz
        have h1 := hz₀ c
        have h2 := hz c
        omega
      · simp
    · push Not at hex
      rw [sum_eq_zero (fun z _ ↦ ite_eq_right (hex z))]
      norm_num
  refine (sum_le_sum (fun v _ ↦ hv v)).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
  simp [Tuple]

/-- Exact `(2s)`-th translation moment of `qProb q s m` via `q_central (s + m)`. -/
theorem q_vandermonde_moment {q : ℕ} (hq : 2 ≤ q) (s m : ℕ) :
    ∑ τ : QGrid q (s + m), qProb q s m τ * ‖qSum τ‖ ^ (2 * s) =
      (q : ℝ) ^ (2 * s) * inverseChance q m / inverseChance q (s + m) := by
  have hgrid : (((2 * (s + m) + 1 : ℕ) : ℝ) ^ q) ≠ 0 :=
    pow_ne_zero q (Nat.cast_ne_zero.mpr (by omega))
  have htm : (((ties q m).card : ℕ) : ℝ) ≠ 0 := (ties_pos hq m).ne'
  have htsm : (((ties q (s + m)).card : ℕ) : ℝ) ≠ 0 := (ties_pos hq (s + m)).ne'
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm (τ : QGrid q (s + m)) :
      qProb q s m τ * ‖qSum τ‖ ^ (2 * s) =
        ‖qSum τ‖ ^ (2 * (s + m)) *
          ((((2 * (s + m) + 1 : ℕ) : ℝ) ^ q) * ((ties q m).card : ℝ))⁻¹ := by
    unfold qProb
    rw [div_mul_eq_mul_div, div_eq_mul_inv, ← pow_add,
      show 2 * m + 2 * s = 2 * (s + m) by omega]
  simp_rw [hterm]
  rw [← sum_mul, ← div_eq_mul_inv, q_central q (s + m), mul_div_mul_left _ _ hgrid]
  unfold inverseChance
  rw [show 2 * (s + m) = 2 * s + 2 * m by omega, pow_add (q : ℝ) (2 * s) (2 * m)]
  field_simp [htm, htsm, hq0]

end TruthMines.Results.CompositionVandermonde
