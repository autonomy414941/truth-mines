module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.LinearCombination

/-!
# Fourier moment framework for binary subset-sum designs

Shared root-of-unity phase grid, signed-tuple collision energy, bit-flip
Jensen lower bound, two-slot Fourier factorization, and repeated-slot
absorption used across binary and compositional subset-sum design bounds.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.InformationTheory.SubsetSum

open Finset Function Real
open scoped Classical ComplexConjugate

/-! ### Phase grid and central moment -/

section Roots

abbrev Grid (s : ℕ) := Fin (2*s+1)

def root (s : ℕ) : ℂ := Complex.exp (2 * π * Complex.I / (2*s+1:ℕ))

def ζ {s : ℕ} (j : Grid s) : ℂ := root s ^ j.val

variable {s : ℕ}

private theorem primitive (s : ℕ) : IsPrimitiveRoot (root s) (2*s+1) :=
  Complex.isPrimitiveRoot_exp _ (by omega)

theorem norm_ζ (j : Grid s) : ‖ζ j‖ = 1 := by
  rw [ζ, norm_pow, (primitive s).norm'_eq_one (by omega), one_pow]

theorem conj_pair (z : ℂ) : z * conj z = (‖z‖ : ℂ)^2 := by
  rw [Complex.mul_conj, ← Complex.sq_norm, Complex.ofReal_pow]

theorem ζ_conj (j : Grid s) : ζ j * conj (ζ j) = 1 := by
  rw [conj_pair, norm_ζ]
  norm_num

theorem orthogonal {i k : ℕ} (hi : i ≤ 2*s) (hk : k ≤ 2*s) :
    ∑ j : Grid s, ζ j ^ i * conj (ζ j ^ k) = if i = k then ((2*s+1:ℕ):ℂ) else 0 := by
  split
  · subst k
    simp only [conj_pair, norm_pow, norm_ζ, one_pow, Complex.ofReal_one]
    simp [Grid]
  · rename_i h
    let x := root s ^ i * conj (root s ^ k)
    have hx : x ≠ 1 := by
      intro he
      apply h
      apply (primitive s).pow_inj (by omega : i < 2*s+1) (by omega : k < 2*s+1)
      have hn : ‖root s ^ k‖ = 1 := by rw [norm_pow, (primitive s).norm'_eq_one (by omega), one_pow]
      calc
        _ = root s ^ i * (root s ^ k * conj (root s ^ k)) := by rw [conj_pair, hn]; simp
        _ = x * root s ^ k := by unfold x; ring
        _ = _ := by rw [he, one_mul]
    have hn : x ^ (2*s+1) = 1 := by
      unfold x
      rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul,
        Nat.mul_comm i, Nat.mul_comm k, pow_mul, pow_mul, (primitive s).pow_eq_one]
      simp
    have e (j : Grid s) : ζ j ^ i * conj (ζ j ^ k) = x ^ j.val := by
      unfold ζ x
      rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
        Nat.mul_comm j.val i, Nat.mul_comm j.val k]
    simp_rw [e]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ x^j)]
    apply (mul_eq_zero.mp ((geom_sum_mul x (2*s+1)).trans
      (by rw [hn, sub_self]))).resolve_right (sub_ne_zero.mpr hx)

theorem central (s : ℕ) :
    ∑ j : Grid s, ‖ζ j + 1‖ ^ (2*s) =
    (2*s+1:ℕ) * ((2*s).choose s : ℝ) := by
  have he (j : Grid s) : (‖ζ j + 1‖ : ℂ) ^ (2*s) =
      ∑ i ∈ range (2*s+1), (ζ j ^ i * conj (ζ j ^ s)) * ((2*s).choose i : ℂ) := by
    have hh : (‖ζ j + 1‖ : ℂ)^2 = (ζ j + 1)^2 * conj (ζ j) := by
      rw [← conj_pair, map_add, map_one, sq (ζ j + 1), mul_assoc]
      congr 1
      rw [add_mul, ζ_conj, one_mul, add_comm 1]
    rw [pow_mul, hh, mul_pow, ← pow_mul, add_pow, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [one_pow, mul_one, map_pow]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast]
  simp_rw [Complex.ofReal_pow, he]
  rw [sum_comm]
  rw [sum_eq_single_of_mem s (mem_range.mpr (by omega))]
  · rw [← sum_mul, orthogonal (by omega) (by omega), ite_eq_left rfl]
  · intro i hi hne
    rw [← sum_mul, orthogonal (Nat.le_of_lt_succ (mem_range.mp hi)) (by omega), ite_eq_right hne, zero_mul]

end Roots

/-! ### Signed tuples, prefix collisions, and subset-sum designs -/

section Model

abbrev Slots (s : ℕ) := Bool × Fin s
abbrev Word (n : ℕ) := Fin n → Bool
abbrev Tuple (s : ℕ) (A : Type) := Slots s → A

variable {A : Type} {s a b : ℕ}

/-- Distinct 2s-element subsets of messages must have different integer sums.
An injective tuple lists such a subset in an arbitrary order. -/
def Design (s : ℕ) (f : A → Word a) : Prop :=
  ∀ u v : Tuple s A, Injective u → Injective v →
    (∀ i, ∑ j, (f (u j) i).toNat = ∑ j, (f (v j) i).toNat) → Set.range u = Set.range v

def row (f : A → Word a) (u : Tuple s A) (d : Bool) (i : Fin a) : ℕ :=
  ∑ j : Fin s, (f (u (d,j)) i).toNat

theorem row_le (f : A → Word a) (u : Tuple s A) (d : Bool) (i : Fin a) :
    row f u d i ≤ s := by
  refine le_trans (sum_le_sum (g := fun _ ↦ 1) (fun j _ ↦ ?_)) (by simp)
  cases f (u (d,j)) i <;> decide

def Match (f : A → Word a) (u : Tuple s A) : Prop :=
  ∀ i, row f u true i = row f u false i

def delta (g : A → Word b) (u : Tuple s A) (i : Fin b) : Grid s :=
  ⟨row g u true i + s - row g u false i, by have := row_le g u true i; omega⟩

theorem delta_val (g : A → Word b) (u : Tuple s A) (i : Fin b) :
    ((delta g u i).val : ℝ) - s = (row g u true i : ℝ) - row g u false i := by
  rw [delta, Nat.cast_sub (by have := row_le g u false i; omega), Nat.cast_add]
  ring

theorem delta_eq (g : A → Word b) {u v : Tuple s A} (h : delta g u = delta g v) (i : Fin b) :
    row g u true i + row g v false i = row g v true i + row g u false i := by
  have he := congrArg Fin.val (congrFun h i)
  simp only [delta] at he
  have := row_le g u false i
  have := row_le g v false i
  omega

variable [Fintype A]

def hits (s : ℕ) (f : A → Word a) : Finset (Tuple s A) :=
  univ.filter (Match f)

def energy (s : ℕ) (f : A → Word a) : ℝ := (hits s f).card

@[simp] theorem mem_hits {f : A → Word a} {u : Tuple s A} : u ∈ hits s f ↔ Match f u := by
  simp [hits]

@[simp] theorem card_slots (s : ℕ) : Fintype.card (Slots s) = 2*s := by
  simp [Slots]

abbrev Points (s a : ℕ) := Fin a → Grid s

def volume (s a : ℕ) : ℝ := (2*s+1:ℕ)^a

theorem volume_pos (s a : ℕ) : 0 < volume s a := by unfold volume; positivity

theorem card_points (s a : ℕ) : (Fintype.card (Points s a) : ℝ) = volume s a := by
  simp [Points, Grid, volume]

end Model

/-! ### Fourier formula for prefix collisions -/

section Fourier

variable {A : Type} {s a : ℕ}

def char (w : Word a) (t : Points s a) : ℂ :=
  ∏ i, ζ (t i) ^ (w i).toNat

theorem norm_char (w : Word a) (t : Points s a) : ‖char w t‖ = 1 := by
  simp [char, norm_prod, norm_pow, norm_ζ]

def phase (d : Bool) (z : ℂ) : ℂ := if d then z else conj z

theorem norm_phase (d : Bool) (z : ℂ) : ‖phase d z‖ = ‖z‖ := by
  cases d <;> simp [phase]

def factor (f : A → Word a) (t : Points s a) (i : Slots s) (x : A) :=
  phase i.1 (char (f x) t)

def term (f : A → Word a) (t : Points s a) (u : Tuple s A) :=
  ∏ i, factor f t i (u i)

private theorem term_eq (f : A → Word a) (t : Points s a) (u : Tuple s A) :
    term f t u = ∏ i, ζ (t i) ^ row f u true i * conj (ζ (t i) ^ row f u false i) := by
  rw [term, Fintype.prod_prod_type, Fintype.prod_bool]
  simp only [factor, phase, ite_true, Bool.false_eq_true, ite_false, ← map_prod, char]
  rw [prod_comm, prod_comm (s := (univ : Finset (Fin s))) (t := (univ : Finset (Fin a))),
    map_prod, ← prod_mul_distrib]
  simp only [row, Finset.prod_pow_eq_pow_sum]

theorem term_sum (f : A → Word a) (u : Tuple s A) :
    ∑ t : Points s a, term f t u = if Match f u then (volume s a : ℂ) else 0 := by
  simp_rw [term_eq]
  rw [← Fintype.prod_sum (fun i (j : Grid s) ↦
    ζ j ^ row f u true i * conj (ζ j ^ row f u false i))]
  have e (i : Fin a) := orthogonal (s := s)
    ((row_le f u true i).trans (by omega)) ((row_le f u false i).trans (by omega))
  simp_rw [e]
  split
  · rename_i h
    simp [h _, volume]
  · rename_i h
    unfold Match at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

variable [Fintype A]

def amp (f : A → Word a) (t : Points s a) := ∑ x, char (f x) t

private theorem sum_factor (f : A → Word a) (t : Points s a) (i : Slots s) :
    ∑ x, factor f t i x = phase i.1 (amp f t) := by
  unfold factor phase amp
  split <;> simp

theorem prod_phase (s : ℕ) (z : ℂ) : ∏ i : Slots s, phase i.1 z = (‖z‖ : ℂ)^(2*s) := by
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  simp only [prod_const, card_univ, Fintype.card_fin, phase, ite_true, Bool.false_eq_true, ite_false]
  rw [← mul_pow, conj_pair, pow_mul]

private theorem term_sum_all (f : A → Word a) (t : Points s a) :
    ∑ u, term f t u = (‖amp f t‖ : ℂ)^(2*s) := by
  unfold term
  rw [← Fintype.prod_sum (factor f t)]
  simp_rw [sum_factor]
  exact prod_phase _ _

theorem weighted (f : A → Word a) (r : Tuple s A → ℝ) :
    volume s a * ∑ u ∈ hits s f, r u =
    ∑ t : Points s a, (∑ u, (r u : ℂ) * term f t u).re := by
  rw [← Complex.re_sum, sum_comm]
  simp_rw [← mul_sum, term_sum, mul_ite, mul_zero]
  rw [← sum_filter, ← sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  rfl

theorem fourier (s : ℕ) (f : A → Word a) :
    volume s a * energy s f = ∑ t : Points s a, ‖amp f t‖^(2*s) := by
  have he := weighted f (fun _ : Tuple s A ↦ 1)
  simpa [term_sum_all, energy, ← Complex.ofReal_pow] using he

end Fourier

/-! ### Bit-flip symmetrization and Jensen lower bound -/

section Flips

variable {A : Type} {s a : ℕ}

def flip (m : Word a) (f : A → Word a) (x : A) (i : Fin a) : Bool :=
  if m i then !(f x i) else f x i

theorem flip_match (m : Word a) (f : A → Word a) (u : Tuple s A) :
    Match (flip m f) u ↔ Match f u := by
  apply forall_congr'
  intro i
  cases h : m i
  · simp [row, flip, h]
  · have he (d : Bool) : row (flip m f) u d i + row f u d i = s := by
      unfold row
      rw [← sum_add_distrib]
      refine (sum_congr rfl (g := fun _ ↦ 1) ?_).trans (by simp)
      intro j _
      simp only [flip, h, ite_true]
      cases f (u (d,j)) i <;> decide
    have := he true
    have := he false
    omega

variable [Fintype A]

private theorem flip_energy (s : ℕ) (m : Word a) (f : A → Word a) :
    energy s (flip m f) = energy s f := by simp [energy, hits, flip_match]

private theorem flip_amp (f : A → Word a) (t : Points s a) :
    ∑ m : Word a, amp (flip m f) t =
    (Fintype.card A : ℂ) * ∏ i, (ζ (t i) + 1) := by
  unfold amp char flip
  rw [sum_comm]
  suffices ∀ x : A, (∑ m : Word a, ∏ i, ζ (t i) ^
      (if m i then !(f x i) else f x i).toNat) = ∏ i, (ζ (t i)+1) by simp_rw [this]; simp
  intro x
  rw [← Fintype.prod_sum (fun i (b : Bool) ↦
    ζ (t i) ^ (if b then !(f x i) else f x i).toNat)]
  apply prod_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  cases f x i <;> simp [add_comm]

theorem moment_jensen {B : Type} [Fintype B] [Nonempty B] (z : B → ℂ) (k : ℕ) :
    (Fintype.card B : ℝ) * ‖∑ x, z x‖ ^ k ≤
      (Fintype.card B : ℝ)^k * ∑ x, ‖z x‖^k := by
  let N := (Fintype.card B : ℝ)
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have he : ∑ _x : B, N⁻¹ = 1 := by rw [sum_const,card_univ,nsmul_eq_mul]; exact mul_inv_cancel₀ hn.ne'
  have hj := (convexOn_pow (𝕜 := ℝ) k).map_sum_le (p := fun x ↦ ‖z x‖)
    (fun _ _ ↦ (inv_pos.mpr hn).le) he (fun x _ ↦ norm_nonneg _)
  simp only [smul_eq_mul, ← mul_sum, mul_pow, inv_pow] at hj
  have hl := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ z) k
  have hh := mul_le_mul_of_nonneg_left hj (mul_pos hn (pow_pos hn k)).le
  rw [show N*N^k*((N^k)⁻¹*(∑ x, ‖z x‖)^k) = N*(∑ x, ‖z x‖)^k by field_simp,
    show N*N^k*(N⁻¹*∑ x, ‖z x‖^k) = N^k * ∑ x, ‖z x‖^k by field_simp] at hh
  exact (mul_le_mul_of_nonneg_left hl hn.le).trans hh

end Flips

section Lower

variable {A : Type} [Fintype A] {a : ℕ}

def base (s : ℕ) : ℝ := 2^(2*s) / ((2*s).choose s : ℝ)

theorem base_pos (s : ℕ) : 0 < base s :=
  div_pos (by positivity) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))

theorem base_gt {s : ℕ} (hs : 2 ≤ s) : 1 < base s := by
  apply (one_lt_div (Nat.cast_pos.mpr (Nat.choose_pos (by omega)) :
    0 < ((2*s).choose s : ℝ))).mpr
  exact_mod_cast Nat.choose_lt_two_pow (2*s) s (by omega)

private theorem uniform_moment (s : ℕ) (f : A → Word a) :
    ∑ t : Points s a, ‖∑ m : Word a, amp (flip m f) t‖ ^ (2*s) =
    (Fintype.card A : ℝ)^(2*s) * (volume s a * ((2*s).choose s : ℝ)^a) := by
  simp only [flip_amp, norm_mul, Complex.norm_natCast, norm_prod, mul_pow, ← prod_pow, ← mul_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin a) (j : Grid s) ↦ ‖ζ j + 1‖^(2*s))]
  simp only [central, prod_const, card_univ, Fintype.card_fin, mul_pow, volume]

theorem lower (s : ℕ) (f : A → Word a) :
    (Fintype.card A : ℝ)^(2*s) ≤ base s ^ a * energy s f := by
  let N := (Fintype.card (Word a) : ℝ)
  have hn : N = 2^a := by simp [N, Word]
  have hp : 0 < N := by rw [hn]; positivity
  have hc : 0 < ((2*s).choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hj := sum_le_sum (s := (univ : Finset (Points s a))) (fun t _ ↦
    moment_jensen (fun m : Word a ↦ amp (flip m f) t) (2*s))
  rw [← mul_sum, ← mul_sum, uniform_moment, sum_comm] at hj
  simp_rw [← fourier, flip_energy] at hj
  rw [sum_const,card_univ,nsmul_eq_mul] at hj
  have he : N * ((Fintype.card A : ℝ)^(2*s) * (volume s a * ((2*s).choose s : ℝ)^a)) ≤
      N * (N^(2*s) * (volume s a * energy s f)) :=
    hj.trans_eq (mul_left_comm _ _ _)
  have hh := le_of_mul_le_mul_left he hp
  rw [hn, ← pow_mul, Nat.mul_comm a, pow_mul (2:ℝ) (2*s) a] at hh
  apply le_of_mul_le_mul_left _ (volume_pos s a)
  unfold base
  rw [div_pow, div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ (pow_pos hc a)]
  linarith

end Lower

/-! ### Two-slot Fourier factorization and repeated-slot absorption -/

section TwoSlots

variable {A : Type} [Fintype A] {a s : ℕ} {i j : Slots s}

def rest (i j : Slots s) := (univ.erase i).erase j

theorem split_prod {R : Type} [CommMonoid R] (h : i ≠ j) (p : Slots s → R) :
    ∏ k, p k = p i * p j * ∏ k ∈ rest i j, p k := by
  rw [mul_assoc, rest, mul_prod_erase _ p (mem_erase.mpr ⟨h.symm, mem_univ j⟩),
    mul_prod_erase _ p (mem_univ i)]

private theorem rest_card (h : i ≠ j) : (rest i j).card = 2*s-2 := by
  rw [rest, card_erase_of_mem (mem_erase.mpr ⟨h.symm, mem_univ j⟩),
    card_erase_of_mem (mem_univ i), card_univ, card_slots]
  omega

def remaining (i j : Slots s) (z : ℂ) := ∏ k ∈ rest i j, phase k.1 z

theorem remaining_norm (h : i ≠ j) (z : ℂ) :
    ‖remaining i j z‖ = ‖z‖^(2*s-2) := by
  simp only [remaining, norm_prod, norm_phase, prod_const, rest_card h]

theorem factor_pair (h : i ≠ j) (z : A → ℂ) (w : A → ℝ) :
    ∑ u : Tuple s A, ((w (u i) * w (u j) : ℝ) : ℂ) * (∏ k, phase k.1 (z (u k))) =
    (∑ x, (w x : ℂ) * phase i.1 (z x)) * (∑ x, (w x : ℂ) * phase j.1 (z x)) *
      remaining i j (∑ x, z x) := by
  let p (k : Slots s) (x : A) :=
    if k = i ∨ k = j then (w x : ℂ) * phase k.1 (z x) else phase k.1 (z x)
  have he (k : Slots s) (hk : k ∈ rest i j) (x : A) : p k x = phase k.1 (z x) := by
    simp only [rest, mem_erase] at hk
    simp [p, hk.1, hk.2.1]
  have hv (u : Tuple s A) : ((w (u i) * w (u j) : ℝ) : ℂ) * (∏ k, phase k.1 (z (u k))) =
      ∏ k, p k (u k) := by
    rw [split_prod h, split_prod h (fun k ↦ p k (u k)),
      prod_congr (s₁ := rest i j) rfl (fun k hk ↦ he k hk (u k))]
    simp only [p, Complex.ofReal_mul, true_or, or_true, ite_true]
    ring
  simp_rw [hv]
  rw [← Fintype.prod_sum p, split_prod h]
  have hr : ∏ k ∈ rest i j, ∑ x, p k x = remaining i j (∑ x, z x) := by
    apply prod_congr rfl
    intro k hk
    simp_rw [he k hk]
    unfold phase
    split <;> simp
  rw [hr]
  simp [p]

private theorem two_slots (h : i ≠ j) (f : A → Word a) (t : Points s a) (w : A → ℝ) :
    ∑ u, ((w (u i) * w (u j) : ℝ) : ℂ) * term f t u =
    (∑ x, (w x : ℂ) * factor f t i x) * (∑ x, (w x : ℂ) * factor f t j x) *
      remaining i j (amp f t) :=
  factor_pair h (fun x ↦ char (f x) t) w

def marked (f : A → Word a) (w : A → ℝ) (t : Points s a) :=
  ∑ x, (w x : ℂ) * char (f x) t

private theorem marked_phase (f : A → Word a) (w : A → ℝ) (t : Points s a) (i : Slots s) :
    ∑ x, (w x : ℂ) * factor f t i x = phase i.1 (marked f w t) := by
  unfold factor phase marked
  split <;> simp

theorem pair_formula (h : i ≠ j) (f : A → Word a) (w : A → ℝ) :
    volume s a * ∑ u ∈ hits s f, w (u i) * w (u j) =
    ∑ t : Points s a, (phase i.1 (marked f w t) * phase j.1 (marked f w t) *
      remaining i j (amp f t)).re := by
  rw [weighted f (fun u ↦ w (u i) * w (u j))]
  simp_rw [two_slots h, marked_phase]

end TwoSlots

section Repeated

variable {A : Type} [Fintype A] {a s : ℕ} {i j : Slots s}

def same (i j : Slots s) (x : A) (u : Tuple s A) : ℝ :=
  if i ≠ j ∧ u i = x ∧ u j = x then 1 else 0

private def prev (s : ℕ) (f : A → Word a) := ∑ t : Points s a, ‖amp f t‖^(2*s-2)

private theorem prev_nonneg (s : ℕ) (f : A → Word a) : 0 ≤ prev s f :=
  sum_nonneg (fun _ _ ↦ by positivity)

private theorem fixed_collision (f : A → Word a) (i j : Slots s) (x : A) :
    volume s a * ∑ u ∈ hits s f, same i j x u ≤ prev s f := by
  by_cases h : i = j
  · simpa [same, h] using prev_nonneg s f
  let w (y : A) : ℝ := if y = x then 1 else 0
  have he (u : Tuple s A) : same i j x u = w (u i)*w (u j) := by
    unfold same w
    split_ifs <;> norm_num <;> tauto
  have hn (t : Points s a) : marked f w t = char (f x) t := by
    rw [marked, sum_eq_single x]
    · simp [w]
    · intro y _ hne
      simp [w, hne]
    · simp
  simp_rw [he, pair_formula h, hn]
  exact sum_le_sum (fun t _ ↦ (Complex.re_le_norm _).trans_eq (by
    simp only [norm_mul, norm_phase, norm_char, remaining_norm h, one_mul]))

def bad (s : ℕ) (f : A → Word a) := (hits s f).filter (fun u ↦ ¬Injective u)

theorem weighted_bad (s : ℕ) (f : A → Word a) (w : Tuple s A → ℝ)
    (hw : ∀ u, 0 ≤ w u) {v P : ℝ} (hv : 0 ≤ v)
    (h : ∀ i j x, v * ∑ u ∈ hits s f, same i j x u * w u ≤ P) :
    v * ∑ u ∈ bad s f, w u ≤ ((2*s:ℕ):ℝ)^2 * Fintype.card A * P := by
  have hh (u : Tuple s A) :
      (if ¬Injective u then (1:ℝ) else 0) ≤ ∑ i, ∑ j, ∑ x, same i j x u := by
    have hn (i j : Slots s) (x : A) : 0 ≤ same i j x u := by unfold same; split <;> simp
    split
    · rename_i h
      unfold Injective at h
      push Not at h
      obtain ⟨i,j,e,hij⟩ := h
      refine le_trans ?_ (single_le_sum (f := fun i ↦ ∑ j, ∑ x, same i j x u)
        (fun i _ ↦ sum_nonneg (fun j _ ↦ sum_nonneg (fun x _ ↦ hn i j x))) (mem_univ i))
      refine le_trans ?_ (single_le_sum (f := fun j ↦ ∑ x, same i j x u)
        (fun j _ ↦ sum_nonneg (fun x _ ↦ hn i j x)) (mem_univ j))
      refine le_trans ?_ (single_le_sum (f := fun x ↦ same i j x u)
        (fun x _ ↦ hn i j x) (mem_univ (u j)))
      simp [same, hij, e]
    · exact sum_nonneg (fun i _ ↦ sum_nonneg (fun j _ ↦ sum_nonneg (fun x _ ↦ hn i j x)))
  have hm (u : Tuple s A) := mul_le_mul_of_nonneg_right (hh u) (hw u)
  simp only [ite_mul, one_mul, zero_mul, sum_mul] at hm
  have he := mul_le_mul_of_nonneg_left (sum_le_sum (s := hits s f) (fun u _ ↦ hm u)) hv
  rw [← sum_filter, sum_comm] at he
  refine he.trans ?_
  have hi (i j : Slots s) :
      v * ∑ u ∈ hits s f, ∑ x, same i j x u * w u ≤ Fintype.card A * P := by
    rw [sum_comm, mul_sum]
    exact (sum_le_sum (fun x _ ↦ h i j x)).trans_eq (by simp)
  have hj (i : Slots s) : v * ∑ u ∈ hits s f, ∑ j, ∑ x, same i j x u * w u ≤
      ((2*s:ℕ):ℝ) * (Fintype.card A * P) := by
    rw [sum_comm, mul_sum]
    exact (sum_le_sum (fun j _ ↦ hi i j)).trans_eq (by simp)
  rw [mul_sum]
  exact (sum_le_sum (fun i _ ↦ hj i)).trans_eq (by rw [sum_const,card_univ,card_slots,nsmul_eq_mul]; ring)

private theorem bad_bound (s : ℕ) (f : A → Word a) :
    volume s a * ((bad s f).card : ℝ) ≤
      ((2*s:ℕ):ℝ)^2 * Fintype.card A * prev s f := by
  simpa using weighted_bad s f (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (volume_pos s a).le (P := prev s f) (by simpa using fixed_collision (s := s) f)

end Repeated

section Absorb

variable {A : Type} [Fintype A] {a s : ℕ}

theorem absorb_power (hs : 1 ≤ s) {d x : ℝ} (hd : 0 ≤ d) :
    d * x^(2*s-2) ≤ x^(2*s) + d^s := by
  have he : x^(2*s-2) = (x^2)^(s-1) := by rw [← pow_mul, Nat.mul_sub, mul_one]
  rw [he, pow_mul]
  rcases le_total d (x^2) with h|h
  · have hh := mul_le_mul_of_nonneg_right h (pow_nonneg (sq_nonneg x) (s-1))
    rw [← pow_succ', Nat.sub_add_cancel hs] at hh
    exact hh.trans (le_add_of_nonneg_right (pow_nonneg hd _))
  · have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg x) h (s-1)) hd
    rw [← pow_succ', Nat.sub_add_cancel hs] at hh
    exact hh.trans (le_add_of_nonneg_left (pow_nonneg (sq_nonneg _) _))

theorem absorb_bad (hs : 1 ≤ s) (f : A → Word a) {d : ℝ} (hd : 0 ≤ d) :
    d * (bad s f).card ≤
      energy s f + (d * ((2*s:ℕ):ℝ)^2 * Fintype.card A)^s := by
  let k := d * ((2*s:ℕ):ℝ)^2 * Fintype.card A
  have hk : 0 ≤ k := by unfold k; positivity
  apply le_of_mul_le_mul_left _ (volume_pos s a)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (bad_bound s f) hd).trans ?_
  have hi := sum_le_sum (s := (univ : Finset (Points s a))) (fun t _ ↦
    absorb_power (x := ‖amp f t‖) hs hk)
  rw [← mul_sum, sum_add_distrib, ← fourier, sum_const, card_univ, nsmul_eq_mul, card_points] at hi
  rw [prev]
  unfold k at hi
  linarith

end Absorb

end TruthMines.Core.InformationTheory.SubsetSum
