module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.LFunction
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TruthMines.SprungChromaticConjectures.ReciprocalQueueAndInterpolant

/-!
# Co-Final Primitive Cyclotomic Nonvanishing on Mathlib `CuspForm (Gamma0 N) 2`

Establishes co-final primitive cyclotomic nonvanishing and uniform Fricke-reciprocity multipliers
directly on Mathlib's weight-2 cusp form space `CuspForm (Gamma0 N) 2` at `p ∈ {2, 3}` (`p ∤ N`,
`0 sorry`):

1. **`SplitSymbol`**: Stationary-phase oscillation bound `‖mean p (stdAddChar (a*u + b*u⁻¹))‖ ≤ 1/t`
   on `ZMod m` (`m = p^(10 + d + 64 k)`) and asymmetric two-radius Mellin tail bounds proving
   nontrivial fiber variation across all sufficiently high cyclotomic layers (`high_layers`).
2. **`FrickeInterpolation`**: Canonical LTE unit charts (`Chart 2 2 5`, `Chart 3 1 4`), finite
   Fourier inversion (`recover`, `fibre_const`, `lift_const`), simultaneous Fricke sign shifts
   (`simultaneous`, `multiplier`), and co-final parity-stratified primitive nonvanishing
   (`frequent`).
3. **`FrickeForms`**: Termwise differentiation of the cusp-form vertical Fourier expansion on
   `(0, ∞)`, `Γ₀(N)` + Fricke `W_N` hyperbolic geometry on `ℍ` (`derived`, `from_vertical`), and
   co-final cyclotomic primitive nonvanishing (`primitive_nonvanishing`).
-/

@[expose] public section

noncomputable section

namespace TruthMines.SprungChromaticConjectures

open Finset AddChar ZMod
namespace SplitSymbol
variable {m p c q t d k : ℕ} [NeZero m]
lemma char_norm (a : ZMod m) : ‖stdAddChar a‖ = 1 := Circle.norm_coe _

lemma char_sum (a : ZMod m) : ∑ y : ZMod m, stdAddChar (a * y) =
    if a = 0 then (m : ℂ) else 0 := by
  split_ifs with h
  · simp [h, map_zero_eq_one, ZMod.card]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar m h)

lemma stationary (F D : ZMod m → ZMod m) (q : ZMod m)
    (h : ∀ x y, F (x + q * y) = F x + D x * y) :
    ∑ x, stdAddChar (F x) = ∑ x : ZMod m with D x = 0, stdAddChar (F x) := by
  apply mul_left_cancel₀ (show (m : ℂ) ≠ 0 by exact_mod_cast (NeZero.ne m))
  calc
    _ = ∑ y : ZMod m, ∑ x : ZMod m, stdAddChar (F (x + q * y)) := by
      have hsum (y : ZMod m) : ∑ x, stdAddChar (F (x + q * y)) = ∑ x, stdAddChar (F x) :=
        Fintype.sum_equiv (Equiv.addRight (q * y)) _ _ (fun _ => rfl)
      simp only [hsum, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm, sum_filter, Finset.mul_sum]
      refine sum_congr rfl fun x _ => ?_
      simp only [h, map_add_eq_mul, ← Finset.mul_sum, char_sum]
      split <;> simp [mul_comm]

structure Level (p t m : ℕ) [NeZero m] where
  q : ℕ
  spec : p = 2 ∨ p = 3
  qpos : 0 < q
  tpos : 0 < t
  fm : m = p^5 * q * t
  qp : (q : ZMod m)^2 = 0
  nilp : IsNilpotent (p : ZMod m)

def rep (p : ℕ) (x : ZMod m) := 1 + (p : ZMod m)^2 * x

omit [NeZero m] in
lemma unipotent (hn : IsNilpotent (p : ZMod m)) (x : ZMod m) :
    IsUnit (1 + (p : ZMod m)*x) := by
  obtain ⟨i, hi⟩ := hn
  exact IsNilpotent.isUnit_one_add ⟨i, by rw [mul_pow, hi, zero_mul]⟩

lemma rep_unit (l : Level p t m) (x : ZMod m) : IsUnit (rep p x) := by
  rw [rep, sq, mul_assoc]
  exact unipotent l.nilp _

lemma rep_sum (l : Level p t m) {x y z : ZMod m}
    (h : z * (rep p x + rep p y) = 0) : z * p = 0 := by
  have h' : z * (2 + (p : ZMod m)^2 * (x + y)) = 0 := by
    unfold rep at h
    linear_combination h
  have hn := l.nilp
  rcases l.spec with hp | hp
  · apply (unipotent hn (x+y)).mul_right_cancel
    rw [zero_mul, mul_assoc, show (p : ZMod m)*(1+p*(x+y)) =
      2+(p : ZMod m)^2*(x+y) by rw [hp]; push_cast; ring]
    exact h'
  · have hu := (unipotent hn (-1 - p*(x+y))).neg
    rw [show -(1 + (p : ZMod m) * (-1 - p*(x+y))) =
      2+(p : ZMod m)^2*(x+y) by rw [hp]; push_cast; ring] at hu
    have hz : z = 0 := hu.mul_right_cancel (by rwa [zero_mul])
    rw [hz, zero_mul]

omit [NeZero m] in
lemma inv_displace {u h : ZMod m} (hu : IsUnit u) (hh : h ^ 2 = 0) :
    (u+h)⁻¹ = u⁻¹ - h * u⁻¹^2 := by
  have he : (u+h) * (u⁻¹ - h * u⁻¹^2) = 1 := by
    linear_combination (1 - h*u⁻¹) * (ZMod.mul_inv_of_unit u hu) - u⁻¹^2 * hh
  have h' : IsUnit (u+h) := ⟨⟨u+h, _, he, (mul_comm _ _).trans he⟩, rfl⟩
  exact h'.mul_left_cancel ((ZMod.mul_inv_of_unit _ h').trans he.symm)

def wave (p : ℕ) (a b x : ZMod m) := a * rep p x + b * (rep p x)⁻¹

def slope (l : Level p t m) (a b x : ZMod m) :=
  (p : ZMod m)^2 * l.q * (a - b * (rep p x)⁻¹^2)

lemma wave_step (l : Level p t m) (a b x y : ZMod m) :
    wave p a b (x + (l.q : ZMod m) * y) = wave p a b x + slope l a b x * y := by
  have hr : rep p (x + (l.q : ZMod m) * y) = rep p x + (p : ZMod m)^2 * (l.q : ZMod m) * y := by
    unfold rep
    ring
  unfold wave slope
  rw [hr, inv_displace (rep_unit l x) (by rw [mul_pow, mul_pow, l.qp]; ring)]
  ring

lemma slope_zero (l : Level p t m) {a b x : ZMod m} (hx : slope l a b x = 0) :
    (p : ZMod m)^2 * l.q * (a * rep p x ^ 2 - b) = 0 := by
  unfold slope at hx
  have hu : (rep p x)⁻¹ ^ 2 * rep p x ^ 2 = 1 := by
    rw [← mul_pow, ZMod.inv_mul_of_unit _ (rep_unit l x), one_pow]
  linear_combination rep p x ^ 2 * hx + ((p : ZMod m)^2 * l.q * b) * hu

lemma collide (l : Level p t m) {a b x y : ZMod m} (ha : IsUnit a)
    (hx : slope l a b x = 0) (hy : slope l a b y = 0) :
    (p : ZMod m)^5 * l.q * (x - y) = 0 := by
  have h : (p : ZMod m)^4 * l.q * (x-y) * (rep p x + rep p y) = 0 := by
    apply ha.mul_left_cancel
    have h1 := slope_zero l hx
    have h2 := slope_zero l hy
    unfold rep at *
    linear_combination h1 - h2
  convert rep_sum l h using 1
  ring

lemma support_bound (l : Level p t m) {a : ZMod m} (ha : IsUnit a) (b : ZMod m) :
    #{x : ZMod m | slope l a b x = 0} ≤ p^5 * l.q := by
  let s := univ.filter fun x : ZMod m => slope l a b x = 0
  change #s ≤ _
  by_cases h : s.Nonempty
  · obtain ⟨y, hy⟩ := h
    have hp : 0 < p := by rcases l.spec with h | h <;> omega
    have hq := l.qpos
    have hx (x : ZMod m) (hxs : x ∈ s) : t * ((x-y).val / t) = (x-y).val := by
      apply Nat.mul_div_cancel'
      apply Nat.dvd_of_mul_dvd_mul_left (show 0 < p^5 * l.q by positivity)
      rw [← l.fm, ← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact collide l ha (mem_filter.mp hxs).2 (mem_filter.mp hy).2
    rw [← card_range (p^5 * l.q)]
    apply card_le_card_of_injOn fun x : ZMod m => (x-y).val / t
    · intro x _
      rw [mem_coe, mem_range, Nat.div_lt_iff_lt_mul l.tpos, ← l.fm]
      exact (x-y).val_lt
    · intro x hxs z hzs he
      apply sub_left_inj.mp
      apply ZMod.val_injective m
      rw [← hx x hxs, ← hx z hzs]
      exact congrArg (fun z : ℕ => t * z) he
  · simp [not_nonempty_iff_eq_empty.mp h]

def mean (p : ℕ) (f : ZMod m → ℂ) :=
  (∑ x : ZMod m, f (rep p x)) / m

lemma mean_norm {f : ZMod m → ℂ} (p : ℕ) (h : ∀ x, ‖f x‖ ≤ 1) : ‖mean p f‖ ≤ 1 := by
  have hm := NeZero.pos m
  rw [mean, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity), one_mul]
  refine (norm_sum_le _ _).trans ?_
  simpa [ZMod.card] using sum_le_sum (s := univ) (fun x _ => h (rep p x))

lemma oscillation (l : Level p t m) {a : ZMod m} (ha : IsUnit a) (b : ZMod m) :
    ‖mean p (fun u => stdAddChar (a * u + b * u⁻¹))‖ ≤ 1 / t := by
  have ht := l.tpos
  have hm := NeZero.pos m
  have he : (m : ℝ) = (p : ℝ)^5 * l.q * t := by exact_mod_cast l.fm
  rw [mean, norm_div, Complex.norm_natCast, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, he]
  change ‖∑ x : ZMod m, stdAddChar (wave p a b x)‖ * t ≤ _
  rw [stationary _ (slope l a b) (l.q : ZMod m) (wave_step l a b)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  simp only [char_norm, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast support_bound l ha b

lemma first_vanish {a : ZMod m} (h : a * (p : ZMod m)^2 ≠ 0) :
    mean p (fun u : ZMod m => stdAddChar (a * u)) = 0 := by
  have e (x : ZMod m) : a * rep p x = a + a * (p : ZMod m)^2 * x := by
    rw [rep, mul_add, mul_one, mul_assoc]
  simp only [mean, e, map_add_eq_mul, ← Finset.mul_sum, char_sum, ite_eq_right h, mul_zero, zero_div]

variable {r s C : ℝ} {T M : ℕ} {a : ℕ → ℂ}

structure Coeff (a : ℕ → ℂ) (C : ℝ) : Prop where
  pos : 0 < C
  normed : a 0 = 1
  grow : ∀ n : ℕ, ‖a n‖ ^ 8 * ((n : ℝ)+1)^3 ≤ C^8

lemma Coeff.low (h : Coeff a C) (n : ℕ) : ‖a n‖ ≤ C := by
  have hp := h.pos
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hp.le (show 8 ≠ 0 by decide)]
  exact le_trans (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (by simp))) (h.grow n)

lemma Coeff.high (h : Coeff a C) {i j n : ℕ} (hT : 1 ≤ T) (hn : T^i ≤ n)
    (hij : j*8 ≤ i*3) : ‖a n‖ ≤ C / (T : ℝ)^j := by
  have ht : 1 ≤ (T : ℝ) := by exact_mod_cast hT
  have hp := h.pos
  rw [le_div_iff₀ (by positivity), ← pow_le_pow_iff_left₀ (by positivity)
    hp.le (show 8 ≠ 0 by decide), mul_pow, ← pow_mul]
  apply le_trans _ (h.grow n)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (pow_le_pow_right₀ ht hij)
  rw [pow_mul]
  have hh : (T : ℝ)^i ≤ n := by exact_mod_cast hn
  gcongr
  linarith

lemma finite_geom (hr : 0 ≤ r) (hr' : r < 1) (S : Finset ℕ) :
    ∑ n ∈ S, r^n ≤ (1-r)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hr hr']
  exact (summable_geometric_of_lt_one hr hr').sum_le_tsum _ fun _ _ => by positivity

lemma sparse_geom (hr : 0 ≤ r) (hr' : r < 1) {j : ℕ} (hj : j ≤ M)
    (hM : 0 < M) (S : Finset ℕ) (hs : ∀ n ∈ S, M ∣ n+j ∧ 0 < n+j) :
    ∑ n ∈ S, r^n ≤ (1-r^M)⁻¹ := by
  let f (n : ℕ) := (n+j)/M - 1
  have h (n : ℕ) (hn : n ∈ S) : M * f n + M = n+j := by
    have hm := hs n hn
    have hp := Nat.div_pos (Nat.le_of_dvd hm.2 hm.1) hM
    rw [show M * f n + M = M * (f n + 1) by ring]
    unfold f
    rw [Nat.sub_add_cancel hp, Nat.mul_div_cancel' hm.1]
  have hi : Set.InjOn f ↑S := by
    intro n hn k hk e
    have h1 := h n hn
    have h2 := h k hk
    rw [e] at h1
    omega
  have hl := finite_geom (pow_nonneg hr M) (pow_lt_one₀ hr hr' (by omega)) (S.image f)
  rw [sum_image hi] at hl
  apply le_trans _ hl
  refine sum_le_sum fun n hn => ?_
  rw [← pow_mul]
  apply pow_le_pow_of_le_one hr hr'.le
  have hn' := h n hn
  omega

lemma direct_bound (h : Coeff a C) (ht : 1 ≤ T) (hm : T^64+2 ≤ M)
    (hr : 0 ≤ r) (hr' : r < 1) {j : ℕ} (hj : j ≤ 2)
    {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ ‖a n‖ * r^n)
    (hz : ∀ n, ¬ M ∣ n+j → f n = 0) (S : Finset ℕ) (hs : 0 ∉ S) :
    ‖∑ n ∈ S, f n‖ ≤ C / (T : ℝ)^24 * (1-r^M)⁻¹ := by
  let A := S.filter (fun n => M ∣ n+j)
  have hA : ∀ n ∈ A, M ∣ n+j ∧ 0 < n+j := by
    intro n hn
    obtain ⟨h1,h2⟩ := mem_filter.mp hn
    have h3 : n ≠ 0 := fun e => hs (e ▸ h1)
    exact ⟨h2, by omega⟩
  have e : ∑ n ∈ A, f n = ∑ n ∈ S, f n :=
    sum_subset (filter_subset _ _) fun n hn hna => hz n fun hd => hna (mem_filter.mpr ⟨hn, hd⟩)
  have hC := h.pos
  rw [← e]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sparse_geom hr hr' (by omega : j ≤ M) (by omega) A hA) (by positivity))
  rw [Finset.mul_sum]
  refine sum_le_sum fun n hn => (hf n).trans ?_
  have hn' := Nat.le_of_dvd (hA n hn).2 (hA n hn).1
  exact mul_le_mul_of_nonneg_right (h.high (i := 64) ht (by omega) (by decide)) (by positivity)

lemma dual_bound (h : Coeff a C) (ht : 1 ≤ T)
    (hs : 0 ≤ s) (hs' : s < 1) {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ ≤ ‖a n‖ * s^n * (1/(T : ℝ)^32)) (S : Finset ℕ) :
    ‖∑ n ∈ S, f n‖ ≤ ((T : ℝ)^30*C + (C / (T : ℝ)^11) * (1-s)⁻¹) * (1 / (T : ℝ)^32) := by
  have hC := h.pos
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun n (_ : n ∈ S) => hf n)).trans
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← sum_filter_add_sum_filter_not S (fun n => n < T^30)]
  apply add_le_add
  · apply (sum_le_sum (g := fun _ => C) (fun n _ =>
      (mul_le_of_le_one_right (norm_nonneg (a n)) (pow_le_one₀ hs hs'.le)).trans
        (h.low n))).trans
    rw [sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ h.pos.le
    have hc : #(S.filter fun n => n < T^30) ≤ T^30 := by
      apply le_trans _ (card_range (T^30)).le
      apply card_le_card
      exact fun n hn => mem_range.mpr (mem_filter.mp hn).2
    exact_mod_cast hc
  · apply le_trans _ (mul_le_mul_of_nonneg_left (finite_geom hs hs' (S.filter fun n => ¬ n < T^30)) (by positivity))
    rw [Finset.mul_sum]
    refine sum_le_sum fun n hn => ?_
    have hn' : T^30 ≤ n := le_of_not_gt (mem_filter.mp hn).2
    exact mul_le_mul_of_nonneg_right (h.high ht hn' (by decide)) (by positivity)

def expansion (a : ℕ → ℂ) (r : ℝ) (u : ZMod m) : ℂ :=
  ∑' n : ℕ, a n * (r : ℂ)^(n+1) * stdAddChar (((n : ZMod m)+1)*u)

def test (p : ℕ) (f : ZMod m → ℂ) := mean p (fun u => stdAddChar (-u) * f u)

def freq (p : ℕ) (a : ℕ → ℂ) (r : ℝ) (U : ZMod m → ZMod m) (n : ℕ) :=
  a n * (r : ℂ)^(n+1) * mean p
    (fun u : ZMod m => stdAddChar (-u+((n : ZMod m)+1)*U u))

lemma adjusted (hr : 0 ≤ r) (hr' : r < 1) (a : ℕ → ℂ) (n : ℕ) :
    ‖a n * (r : ℂ)^(n+1)‖ ≤ ‖a n‖ * r^n := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hr hr'.le (Nat.le_succ _)) (norm_nonneg _)

lemma test_expansion (h : Coeff a C) (hr : 0 ≤ r) (hr' : r < 1)
    (U : ZMod m → ZMod m) (p : ℕ) :
    HasSum (freq p a r U) (test p (fun u => expansion a r (U u))) := by
  let f := fun (x : ZMod m) (n : ℕ) => stdAddChar (-rep p x) *
      (a n * (r : ℂ)^(n+1) * stdAddChar (((n : ZMod m)+1)*U (rep p x)))
  have h1 (x : ZMod m) (_ : x ∈ (univ : Finset (ZMod m))) :
      HasSum (f x) (stdAddChar (-rep p x) * expansion a r (U (rep p x))) := by
    apply HasSum.mul_left
    apply Summable.hasSum
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hr hr').mul_left C)
    intro n
    simp only [norm_mul _ (stdAddChar _), char_norm, mul_one]
    exact (adjusted hr hr' a n).trans
      (mul_le_mul_of_nonneg_right (h.low n) (by positivity))
  have h2 := (hasSum_sum h1).div_const (m : ℂ)
  have he : freq p a r U = fun n => (∑ x, f x n) / (m : ℂ) := by
    funext n
    simp only [freq, mean, f, map_add_eq_mul, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  exact h2

lemma freq_size (hr : 0 ≤ r) (hr' : r < 1) (p : ℕ) (a : ℕ → ℂ)
    (U : ZMod m → ZMod m) (n : ℕ) :
    ‖freq p a r U n‖ ≤ ‖a n‖ * r^n := by
  rw [freq, norm_mul]
  apply le_trans _ (adjusted hr hr' a n)
  exact mul_le_of_le_one_right (norm_nonneg _) (mean_norm _ fun _ => (char_norm _).le)

lemma dual_freq (l : Level p (T^32) m) (hs : 0 ≤ s) (hs' : s < 1) (a : ℕ → ℂ)
    (B : ZMod m) (n : ℕ) :
    ‖freq p a s (fun u => B*u⁻¹) n‖ ≤ ‖a n‖ * s^n * (1/(T : ℝ)^32) := by
  rw [freq, norm_mul]
  apply mul_le_mul (adjusted hs hs' _ _) _ (norm_nonneg _) (by positivity)
  have h1 := oscillation l (isUnit_one.neg) (((n : ZMod m)+1)*B)
  simpa only [neg_one_mul, mul_assoc, Nat.cast_pow] using h1

def turn (b : Bool) (x : ZMod m) := if b then -x else x

def addIndex (b : Bool) := if b then 2 else 0

lemma miss {n : ℕ} (b : Bool) (hp : 0 < p) (hm : m = p^2*M)
    (hn : ¬ M ∣ n + addIndex b) :
    freq p a r (turn b : ZMod m → ZMod m) n = 0 := by
  have h0 : (↑(n + addIndex b) : ZMod m) * (p : ZMod m)^2 ≠ 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, ne_eq, ZMod.natCast_eq_zero_iff, hm, mul_comm (n + _),
      Nat.mul_dvd_mul_iff_left (by positivity)]
    exact hn
  unfold freq
  cases b
  · have he (u : ZMod m) : -u + (↑n+1)*turn false u = ↑(n+addIndex false)*u := by
      simp [turn, addIndex]
      ring
    simp only [he, first_vanish h0, mul_zero]
  · have he (u : ZMod m) : -u + (↑n+1)*turn true u = -↑(n+addIndex true)*u := by
      simp [turn, addIndex]
      ring
    rw [← neg_ne_zero] at h0
    rw [← neg_mul] at h0
    simp only [he, first_vanish h0, mul_zero]

lemma head_term (h : Coeff a C) (b : Bool) (hp : 0 < p) (hm : m = p^2*M)
    (hM : 2 < M) :
    freq p a r (turn b : ZMod m → ZMod m) 0 = if b then 0 else (r : ℂ) := by
  cases b
  · have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
    simp [freq, turn, mean, h.normed, map_zero_eq_one, ZMod.card, hm']
  · apply miss true hp hm
    simp only [addIndex, ite_true, zero_add]
    exact fun h' => hM.not_ge (Nat.le_of_dvd (by decide) h')

def directError (C : ℝ) (T M : ℕ) (r : ℝ) :=
  C / (T : ℝ)^24 * (1-r^M)⁻¹
def dualError (C : ℝ) (T : ℕ) (s : ℝ) :=
  ((T : ℝ)^30*C + (C / (T : ℝ)^11) * (1-s)⁻¹) * (1 / (T : ℝ)^32)

lemma head_estimate (h : Coeff a C) (ht : 1 ≤ T) (hp : 0 < p) (hm : m = p^2*M)
    (hM : T^64+2 ≤ M) (hr : 0 ≤ r) (hr' : r < 1) (b : Bool) :
    ‖test p (fun u : ZMod m => expansion a r (turn b u)) -
      (if b then 0 else (r : ℂ))‖ ≤ directError C T M r := by
  have H := test_expansion h hr hr' (turn b : ZMod m → ZMod m) p
  have h1 : 0 < T^64 := by positivity
  have H0 := head_term (r := r) h b hp hm (by omega)
  have Hl := H.tendsto_sum_nat.sub_const (if b then 0 else (r : ℂ))
  apply le_of_tendsto Hl.norm
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hm' : 0 ∈ range n := mem_range.mpr hn
  change ‖∑ i ∈ range n, freq p a r (turn b : ZMod m → ZMod m) i - _‖ ≤ _
  rw [← H0, ← sum_erase_eq_sub hm']
  exact direct_bound h ht hM hr hr' (j := addIndex b)
    (by cases b <;> decide) (freq_size hr hr' _ _ _) (fun _ => miss b hp hm)
    _ (notMem_erase _ _)

lemma dual_estimate (l : Level p (T^32) m) (h : Coeff a C) (ht : 1 ≤ T)
    (hs : 0 ≤ s) (hs' : s < 1) (B : ZMod m) :
    ‖test p (fun u => expansion a s (B*u⁻¹))‖ ≤ dualError C T s := by
  have H := test_expansion h hs hs' (fun u : ZMod m => B*u⁻¹) p
  exact le_of_tendsto H.tendsto_sum_nat.norm
    (Filter.Eventually.of_forall fun _ => dual_bound h ht hs hs' (dual_freq l hs hs' a B) _)

def symbol (a : ℕ → ℂ) (r s : ℝ) (w : ℂ) (B u : ZMod m) :=
  expansion a r u + w * expansion a s (B*u⁻¹)

lemma test_add (p : ℕ) (f g : ZMod m → ℂ) (w : ℂ) :
    test p (fun u => f u + w * g u) = test p f + w * test p g := by
  simp only [test, mean, ← mul_div_assoc, ← add_div, Finset.mul_sum, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

lemma turned (l : Level p t m) (b : Bool) (w : ℂ) (B : ZMod m)
    :
    test p (fun u => symbol a r s w B (turn b u)) =
      test p (fun u : ZMod m => expansion a r (turn b u)) +
      w * test p (fun u => expansion a s (turn b B * u⁻¹)) := by
  rw [← test_add]
  unfold test mean
  congr 1
  apply sum_congr rfl
  intro x _
  have he : B * (turn b (rep p x))⁻¹ = turn b B * (rep p x)⁻¹ := by
    cases b
    · rfl
    simp only [turn, ite_true]
    have he' : (-rep p x)⁻¹ = -(rep p x)⁻¹ := by
      apply (rep_unit l x).neg.mul_left_cancel
      rw [ZMod.mul_inv_of_unit _ (rep_unit l x).neg, neg_mul_neg,
        ZMod.mul_inv_of_unit _ (rep_unit l x)]
    rw [he', mul_neg, neg_mul]
  simp only [symbol, he]

lemma side_estimate (l : Level p (T^32) m) (ha : Coeff a C)
    (ht : 1 ≤ T) (hm : m = p^2*M) (hM : T^64+2 ≤ M)
    (hr : 0 ≤ r) (hr' : r < 1) (hs : 0 ≤ s) (hs' : s < 1)
    {w : ℂ} (hw : ‖w‖ ≤ 1) (B : ZMod m) (b : Bool) :
    ‖test p (fun u => symbol a r s w B (turn b u)) -
      (if b then 0 else (r : ℂ))‖ ≤ directError C T M r + dualError C T s := by
  have hp : 0 < p := by rcases l.spec with h | h <;> omega
  rw [turned l b w B, add_sub_right_comm]
  apply (norm_add_le _ _).trans
  refine add_le_add (head_estimate ha ht hp hm hM hr hr' b) ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans
    (dual_estimate l ha ht hs hs' _)

theorem split_estimate (l : Level p (T^32) m) (ha : Coeff a C)
    (ht : 1 ≤ T) (hm : m = p^2*M) (hM : T^64+2 ≤ M)
    (hr : 0 ≤ r) (hr' : r < 1) (hs : 0 ≤ s) (hs' : s < 1)
    {w e : ℂ} (hw : ‖w‖ ≤ 1) (he : ‖e‖ ≤ 1) (B : ZMod m) :
    ‖test p (fun u => symbol a r s w B u + e * symbol a r s w B (-u)) - (r : ℂ)‖ ≤
      2 * (directError C T M r + dualError C T s) := by
  rw [test_add, add_sub_right_comm, two_mul]
  have h1 := side_estimate l ha ht hm hM hr hr' hs hs' hw B false
  have h2 := side_estimate l ha ht hm hM hr hr' hs hs' hw B true
  simp only [turn, Bool.false_eq_true, ite_false, ite_true, sub_zero] at h1 h2
  apply (norm_add_le _ _).trans
  refine add_le_add h1 ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) he).trans h2

def firstRadius (M T : ℕ) := Real.exp (-(1 / ((M : ℝ)*T^22)))
def otherRadius (b : ℝ) (T : ℕ) := Real.exp (-(b / (T : ℝ)^42))

variable {b : ℝ}

lemma exp_savings {x : ℝ} (hx : 0 < x) : (1-Real.exp (-x))⁻¹ ≤ 1+1/x := by
  have hp := Real.exp_pos x
  have he : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [inv_le_iff_one_le_mul₀ (by linarith), Real.exp_neg]
  field_simp
  linarith [Real.add_one_le_exp x]

lemma first_large (hM : 0 < M) (ht : 1 ≤ T) :
    Real.exp (-1) ≤ firstRadius M T := by
  have h1 : 1 ≤ (T : ℝ) := by exact_mod_cast ht
  have h2 : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  rw [firstRadius, Real.exp_le_exp, neg_le_neg_iff]
  exact div_le_self (by norm_num) (one_le_mul_of_one_le_of_one_le h2 (one_le_pow₀ h1))

lemma first_small (hM : 0 < M) (ht : 1 ≤ T) : firstRadius M T < 1 := by
  rw [firstRadius, Real.exp_lt_one_iff, neg_lt_zero]
  positivity

lemma other_small (hb : 0 < b) (ht : 1 ≤ T) : otherRadius b T < 1 := by
  rw [otherRadius, Real.exp_lt_one_iff, neg_lt_zero]
  positivity

lemma upper_direct (hC : 0 < C) (ht : 1 ≤ T) (hM : 0 < M) :
    directError C T M (firstRadius M T) ≤ 2*C/(T : ℝ)^2 := by
  have ht' : 1 ≤ (T : ℝ) := by exact_mod_cast ht
  have hh : (firstRadius M T)^M = Real.exp (-(1/(T : ℝ)^22)) := by
    unfold firstRadius
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  rw [directError, hh]
  calc
    _ ≤ C/(T : ℝ)^24 * (1+1/(1/(T : ℝ)^22)) :=
      mul_le_mul_of_nonneg_left (exp_savings (by positivity)) (by positivity)
    _ ≤ C/(T : ℝ)^24 * (2*(T : ℝ)^22) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [one_div_one_div]
      linarith [one_le_pow₀ (n := 22) ht']
    _ = _ := by field_simp

lemma upper_dual (hC : 0 < C) (ht : 1 ≤ T) (hb : 0 < b) :
    dualError C T (otherRadius b T) ≤
      C/(T : ℝ)^2 + C*(1+1/b)/T := by
  have ht' : 1 ≤ (T : ℝ) := by exact_mod_cast ht
  have he : (1-otherRadius b T)⁻¹ ≤ (T : ℝ)^42*(1+1/b) := by
    apply (exp_savings (by positivity : 0 < b/(T : ℝ)^42)).trans
    rw [div_div_eq_mul_div]
    have hp := one_le_pow₀ (n := 42) ht'
    field_simp
    nlinarith
  unfold dualError
  calc
    _ ≤ ((T : ℝ)^30*C+C/(T : ℝ)^11*((T : ℝ)^42*(1+1/b))) * (1/(T : ℝ)^32) := by
      gcongr
    _ = _ := by field_simp

lemma upper_both (hC : 0 < C) (ht : 1 ≤ T) (hM : 0 < M) (hb : 0 < b) :
    directError C T M (firstRadius M T) + dualError C T (otherRadius b T) ≤
      C*(4+1/b)/(T : ℝ) := by
  apply (add_le_add (upper_direct hC ht hM) (upper_dual hC ht hb)).trans
  have ht' : 1 ≤ (T : ℝ) := by exact_mod_cast ht
  calc
    _ = 3*C/(T : ℝ)^2 + C*(1+1/b)/T := by ring
    _ ≤ 3*C/(T : ℝ) + C*(1+1/b)/T := by
      apply add_le_add_left
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    _ = _ := by ring

def projected (a : ℕ → ℂ) (r s : ℝ) (w e : ℂ) (B u : ZMod m) :=
  symbol a r s w B u + e * symbol a r s w B (-u)

theorem split_nonzero (l : Level p (T^32) m) (ha : Coeff a C)
    (ht : 1 ≤ T) (hm : m = p^2*M) (hM : T^64+2 ≤ M)
    (hb : 0 < b) (hcut : 2*C*(4+1/b) < Real.exp (-1)*(T : ℝ))
    {w e : ℂ} (hw : ‖w‖ ≤ 1) (he : ‖e‖ ≤ 1) (B : ZMod m) :
    test p (projected a (firstRadius M T) (otherRadius b T) w e B) ≠ 0 := by
  have hp : 0 < M := by omega
  have hr := (Real.exp_pos (-1)).trans_le (first_large hp ht)
  have hs : 0 < otherRadius b T := Real.exp_pos _
  have hh := split_estimate l ha ht hm hM hr.le (first_small hp ht) hs.le
    (other_small hb ht) hw he B
  intro hh0
  unfold projected at hh0
  rw [hh0, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at hh
  have high := (first_large hp ht).trans (hh.trans
    (mul_le_mul_of_nonneg_left (upper_both ha.pos ht hp hb) (by norm_num)))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at high
  linarith

lemma distinct_on_fibre (f : ZMod m → ℂ) (hn : test p f ≠ 0)
    (w : ZMod m) (hw : (p : ZMod m)^2 * w ≠ 0) :
    ∃ x : ZMod m, f (rep p (x+w)) ≠ f (rep p x) := by
  by_contra! h
  let D := -((p : ZMod m)^2 * w)
  let F (x : ZMod m) := stdAddChar (-rep p x) * f (rep p x)
  have hm : stdAddChar D * test p f = 1 * test p f := by
    rw [one_mul]
    unfold test mean
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.addRight w) _ F ?_
    intro x
    change _ = stdAddChar (-rep p (x+w)) * f (rep p (x+w))
    have hx : -rep p (x+w) = D + -rep p x := by unfold D rep; ring
    rw [h, hx, map_add_eq_mul, mul_assoc]
  have he := mul_right_cancel₀ hn hm
  have hd : D = 0 := injective_stdAddChar (he.trans (map_zero_eq_one _).symm)
  exact hw (neg_eq_zero.mp hd)

def scale (p j k : ℕ) := p^(10 + j + 64*k)
def width (p j k : ℕ) := p^(8 + j + 64*k)

lemma stdLevel (hp : p = 2 ∨ p = 3) (hm : m = scale p d k) :
    Nonempty (Level p ((p^k)^32) m) := by
  have h : 0 < p := by omega
  let q := p^(5 + d + 32*k)
  refine ⟨⟨q, hp, by unfold q; positivity, by positivity, ?_, ?_, ?_⟩⟩
  · unfold q
    rw [hm, scale, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    ring
  · rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    unfold q
    rw [hm, scale, ← pow_mul]
    exact pow_dvd_pow p (by omega)
  · refine ⟨10+d+64*k, ?_⟩
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, hm, scale]

omit [NeZero m] in
lemma dimensions (hp : p = 2 ∨ p = 3) (hm : m = scale p d k) :
    1 ≤ p^k ∧ m = p^2 * width p d k ∧ (p^k)^64+2 ≤ width p d k := by
  have h : 2 ≤ p := by omega
  have ht : 0 < (p^k)^64 := by positivity
  refine ⟨Nat.pow_pos (by omega), ?_, ?_⟩
  · rw [hm, scale, width, ← pow_add]
    congr 1
    omega
  · have hh : 3 ≤ p^(8+d) := by
      calc
        3 ≤ 2^8 := by decide
        _ ≤ p^8 := by gcongr
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    rw [width, pow_add, mul_comm 64 k, pow_mul]
    nlinarith

lemma cutoff (hp : p = 2 ∨ p = 3) (C b : ℝ) :
    ∃ K : ℕ, ∀ k ≥ K, 2*C*(4+1/b) < Real.exp (-1)*((p^k : ℕ) : ℝ) := by
  have h : 1 < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (2*C*(4+1/b)/Real.exp (-1)) h
  refine ⟨K, fun k hk => ?_⟩
  rw [Nat.cast_pow, mul_comm (Real.exp _), ← div_lt_iff₀ (Real.exp_pos _)]
  exact hK.trans_le (pow_le_pow_right₀ h.le hk)

theorem high_layers (hp : p = 2 ∨ p = 3) (ha : Coeff a C) (hb : 0 < b) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ d m : ℕ, ∀ [NeZero m], m = scale p d k →
    ∀ w e : ℂ, ‖w‖ ≤ 1 → ‖e‖ ≤ 1 → ∀ B : ZMod m,
    ∃ u : ZMod m, IsUnit u ∧
      projected a (firstRadius (width p d k) (p^k)) (otherRadius b (p^k)) w e B
        (u + ↑(m/p)) ≠
      projected a (firstRadius (width p d k) (p^k)) (otherRadius b (p^k)) w e B u := by
  obtain ⟨K,hK⟩ := cutoff hp C b
  refine ⟨K, ?_⟩
  intro k hk d m i hm w e hw he B
  obtain ⟨l⟩ := stdLevel hp hm
  obtain ⟨ht,h1,h2⟩ := dimensions hp hm
  have hn := split_nonzero l ha ht h1 h2 hb (hK k hk) hw he B
  have h : 1 < p := by omega
  let D := p^(7+d+64*k)
  have hd : 0 < D := by unfold D; positivity
  have hf : m = p * (p^2 * D) := by
    rw [hm, scale]
    unfold D
    rw [← pow_add, ← pow_succ']
    congr 1
    omega
  have hv : m / p = p^2 * D := by rw [hf, Nat.mul_div_cancel_left _ (by omega)]
  have hd0 : (p : ZMod m)^2 * ↑D ≠ 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, ne_eq, ZMod.natCast_eq_zero_iff]
    have hl : p^2*D < m := by
      rw [hf]
      exact lt_mul_of_one_lt_left (by positivity) h
    exact fun h' => hl.not_ge (Nat.le_of_dvd (by positivity) h')
  obtain ⟨x,hx⟩ := distinct_on_fibre _ hn ↑D hd0
  refine ⟨rep p x, rep_unit l x, ?_⟩
  rwa [show rep p x + ↑(m / p) = rep p (x + ↑D) by rw [hv]; push_cast; unfold rep; ring]

end SplitSymbol

open Finset ZMod PowerSeries
open scoped PowerSeries.WithPiTopology
namespace FrickeInterpolation
open SplitSymbol SignedReciprocity
variable {m p n c : ℕ}

def Small (p c : ℕ) : Prop := (p = 2 ∧ c = 2) ∨ (p = 3 ∧ c = 1)

lemma Small.bounds (h : Small p c) : (p = 2 ∨ p = 3) ∧ 0 < c ∧ c ≤ 2 := by
  unfold Small at h
  omega

lemma binomial (h : Small p c) (n : ℕ) :
    ∃ r : ℕ, (1+p^c)^(p^n) = 1 + p^(c+n)*(1+p*r) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨r,hr⟩ := ih
    rw [pow_succ p, pow_mul, hr]
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · refine ⟨r+2^n*(1+2*r)^2, ?_⟩
      rw [pow_add, pow_add, pow_succ 2 n]
      ring
    · refine ⟨r+3^n*(1+3*r)^2+(3^n)^2*(1+3*r)^3, ?_⟩
      rw [pow_add, pow_add, pow_succ 3 n]
      ring

def Chart (p c g : ℕ) : Prop :=
  ∀ n : ℕ, IsPrimitiveRoot (g : ZMod (p^(c+n))) (p^n)

variable [Fact p.Prime] {g : ℕ}

lemma canonical (h : Small p c) : Chart p c (1+p^c) := by
  intro n
  have hp := Fact.out (p := p.Prime)
  have h1 : (↑(1+p^c) : ZMod (p^(c+n)))^(p^n) = 1 := by
    rw [← Nat.cast_pow, (binomial h n).choose_spec]
    simp
  apply IsPrimitiveRoot.iff_orderOf.mpr
  obtain ⟨k,hk,e⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one h1)
  by_cases he : k = n
  · rwa [he] at e
  have h0 := orderOf_dvd_iff_pow_eq_one.mp
    (show orderOf (↑(1+p^c) : ZMod (p^(c+n))) ∣ p^k by rw [e])
  obtain ⟨r,hr⟩ := binomial h k
  rw [← Nat.cast_pow, hr, Nat.cast_add, Nat.cast_one, add_eq_left,
    ZMod.natCast_eq_zero_iff] at h0
  have h2 := dvd_trans (pow_dvd_pow p (show c+k+1 ≤ c+n by omega)) h0
  rw [pow_succ, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)] at h2
  have h3 := (Nat.dvd_add_left (dvd_mul_right p r)).mp h2
  exact False.elim (hp.not_dvd_one h3)

def coord (g c : ℕ) {p n : ℕ} [Fact p.Prime] (x : ZMod (p^n)) :
    ZMod (p^(c+n)) := (g : ZMod (p^(c+n))) ^ x.val

lemma Chart.pow (H : Chart p c g) (n k : ℕ) :
    coord g c (k : ZMod (p^n)) = (g : ZMod (p^(c+n))) ^ k := by
  rw [coord, ZMod.val_natCast, ← pow_eq_pow_mod k (H n).pow_eq_one]

lemma Chart.mul (H : Chart p c g) (x y : ZMod (p^n)) :
    coord g c (x+y) = coord g c x * coord g c y := by
  have e : x + y = ((↑(x.val+y.val)) : ZMod (p^n)) := by simp
  rw [e, H.pow, pow_add (g : ZMod (p^(c+n)))]
  rfl

lemma Chart.unit (H : Chart p c g) (x : ZMod (p^n)) : IsUnit (coord g c x) :=
  ((H n).isUnit (pow_ne_zero n (Fact.out : p.Prime).ne_zero)).pow _

lemma Chart.inj (H : Chart p c g) (n : ℕ) :
    Function.Injective (coord g c : ZMod (p^n) → ZMod (p^(c+n))) := by
  intro x y e
  exact ZMod.val_injective _ ((H n).pow_inj x.val_lt y.val_lt e)

def reduce (p c : ℕ) {n k : ℕ} (h : k ≤ n) :
    ZMod (p^(c+n)) →+* ZMod (p^(c+k)) :=
  ZMod.castHom (pow_dvd_pow p (Nat.add_le_add_left h c)) _

lemma Chart.lower (H : Chart p c g) {j : ℕ} (h : j ≤ n) (x : ZMod (p^n)) :
    reduce p c h (coord g c x) = coord g c (x.val : ZMod (p^j)) := by
  rw [H.pow, coord, map_pow, map_natCast]

lemma Chart.base (H : Chart p c g) (x : ZMod (p^n)) :
    reduce p c (Nat.zero_le n) (coord g c x) = 1 := by
  rw [H.lower, H.pow]
  have h := (H 0).pow_eq_one
  rw [pow_zero, pow_one] at h
  rw [h, one_pow]

lemma Chart.disjoint (H : Chart p c g) (hp : Small p c) (x y : ZMod (p^n)) :
    coord g c x ≠ -coord g c y := by
  intro he
  have e := congrArg (reduce p c (Nat.zero_le n)) he
  rw [H.base, map_neg, H.base, eq_neg_iff_add_eq_zero, one_add_one_eq_two] at e
  have h0 : p^(c+0) ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using e)
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num at h0

lemma Chart.cover (H : Chart p c g) (hp : Small p c) (u : ZMod (p^(c+n))) (hu : IsUnit u) :
    ∃ x : ZMod (p^n), u = coord g c x ∨ u = -coord g c x := by
  let f : Bool × ZMod (p^n) → (ZMod (p^(c+n)))ˣ :=
    fun z => if z.1 then -(H.unit z.2).unit else (H.unit z.2).unit
  have hi : Function.Injective f := by
    rintro ⟨b,x⟩ ⟨e,y⟩ h
    have he := congrArg Units.val h
    cases b <;> cases e <;> simp [f] at he
    · rw [H.inj _ he]
    · exact (H.disjoint hp _ _ he).elim
    · exact (H.disjoint hp _ _ he.symm).elim
    · rw [H.inj _ he]
  have hc : Fintype.card (Bool × ZMod (p^n)) = Fintype.card (ZMod (p^(c+n)))ˣ := by
    rw [Fintype.card_prod, Fintype.card_bool, ZMod.card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow (Fact.out : p.Prime) (by have := hp.bounds; omega)]
    rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [show 2+n-1 = n+1 by omega, pow_succ 2]
      ring
    · rw [show 1+n-1 = n by omega]
      norm_num
      ring
  obtain ⟨⟨b,x⟩,he⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,hc⟩).2 hu.unit
  have h1 := congrArg Units.val he
  exact ⟨x, by cases b <;> simp [f] at h1 <;> simp [← h1]⟩

def dft {m : ℕ} [NeZero m] (f : ZMod m → ℂ) (v : ZMod m) :=
  ∑ x, f x * stdAddChar (x*v)

lemma recover {m : ℕ} [NeZero m] (f : ZMod m → ℂ) (x : ZMod m) :
    ∑ y, dft f y * stdAddChar (-(x*y)) = f x * m := by
  unfold dft
  simp only [Finset.sum_mul, mul_assoc, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg,
    ← sub_mul]
  rw [sum_comm]
  simp only [← Finset.mul_sum, char_sum, sub_eq_zero, mul_ite, mul_zero]
  simp

lemma lower_eq {x y : ZMod (p^(n+1))}
    (h : (x.val : ZMod (p^n)) = y.val) {z : ZMod (p^(n+1))} (hz : ¬ IsUnit z) :
    x*z = y*z := by
  have hp := Fact.out (p := p.Prime)
  have h1 : p ∣ z.val := by
    by_contra h'
    apply hz
    rw [← ZMod.natCast_zmod_val z, ZMod.isUnit_iff_coprime]
    exact hp.coprime_pow_of_not_dvd h'
  obtain ⟨q,hq⟩ := h1
  have h2 : z = ↑p * (q : ZMod (p^(n+1))) := by
    rw [← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]
  have h3 : x * (p : ZMod (p^(n+1))) = y * (p : ZMod (p^(n+1))) := by
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, ← Nat.cast_mul, ← Nat.cast_mul,
      ZMod.natCast_eq_natCast_iff]
    rw [ZMod.natCast_eq_natCast_iff] at h
    simpa only [← pow_succ] using h.mul_right' p
  rw [h2, ← mul_assoc, ← mul_assoc, h3]

lemma fibre_const (f : ZMod (p^(n+1)) → ℂ) (h : ∀ z, IsUnit z → dft f z = 0)
    {x y : ZMod (p^(n+1))} (hxy : (x.val : ZMod (p^n)) = y.val) : f x = f y := by
  have h0 : (↑(p^(n+1) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero (n+1) (Fact.out : p.Prime).ne_zero)
  apply mul_right_cancel₀ h0
  rw [← recover, ← recover]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : IsUnit z
  · simp [h z hz]
  rw [lower_eq hxy hz]

lemma lift_const (H : Chart p c g) (hp : Small p c)
    (F : ZMod (p^(c+(n+1))) → ℂ) (e : ℂ) (he : ∀ x, IsUnit x → F (-x) = e * F x)
    (hv : ∀ v, IsUnit v → dft (fun x => F (coord g c x)) v = 0)
    (x y : ZMod (p^(c+(n+1)))) (hx : IsUnit x) (hy : IsUnit y)
    (heq : reduce p c (Nat.le_succ n) x = reduce p c (Nat.le_succ n) y) : F x = F y := by
  have hf {i j : ZMod (p^(n+1))} (h : reduce p c (Nat.le_succ n) (coord g c i) =
      reduce p c (Nat.le_succ n) (coord g c j)) : F (coord g c i) = F (coord g c j) := by
    rw [H.lower, H.lower] at h
    exact fibre_const _ hv (H.inj _ h)
  obtain ⟨i,hi|hi⟩ := H.cover hp x hx <;> obtain ⟨j,hj|hj⟩ := H.cover hp y hy <;>
    rw [hi,hj] at heq ⊢
  · exact hf heq
  · rw [map_neg, H.lower, H.lower] at heq
    exact (H.disjoint hp _ _ heq).elim
  · rw [map_neg, H.lower, H.lower] at heq
    exact (H.disjoint hp _ _ heq.symm).elim
  · rw [map_neg, map_neg, neg_inj] at heq
    rw [he _ (H.unit _), he _ (H.unit _), hf heq]

lemma root_char {m : ℕ} [NeZero m] (v : ZMod m) (hv : IsUnit v) :
    IsPrimitiveRoot (stdAddChar v) m := by
  have e (l : ℕ) : stdAddChar v ^ l = 1 ↔ m ∣ l := by
    rw [← AddChar.map_nsmul_eq_pow, ← (stdAddChar (N := m)).map_zero_eq_one,
      injective_stdAddChar.eq_iff, nsmul_eq_mul, ← mul_zero v, mul_comm v,
      hv.mul_left_inj, ZMod.natCast_eq_zero_iff]
  exact (IsPrimitiveRoot.iff_def _ _).mpr ⟨(e _).mpr (dvd_refl _), fun l => (e l).mp⟩

variable {a : ℕ → ℂ} {L κ : ℝ} {w e : ℂ}

def middle (κ : ℝ) (m : ℕ) := Real.exp (-(κ/m))

def raw (a : ℕ → ℂ) (κ : ℝ) (w : ℂ) [NeZero m] (B u : ZMod m) :=
  symbol a (middle κ m) (middle κ m) w B u

def parity (a : ℕ → ℂ) (κ : ℝ) (w e : ℂ) [NeZero m] (B u : ZMod m) :=
  raw a κ w B u + e * raw a κ w B (-u)

def Split (a : ℕ → ℂ) (κ : ℝ) (w : ℂ) [NeZero m] (B : ZMod m) : Prop :=
  ∀ u : ZMod m, IsUnit u → ∀ x y : ℝ, 0 < x → 0 < y → x*y = (κ/m)^2 →
    raw a κ w B u = symbol a (Real.exp (-x)) (Real.exp (-y)) w B u

def Sign (w : ℂ) : Prop := w = 1 ∨ w = -1

lemma Sign.one (h : Sign w) : ‖w‖ ≤ 1 := by
  rcases h with rfl | rfl <;> simp

lemma Sign.sq (h : Sign w) : w*w = 1 := by
  rcases h with rfl | rfl <;> simp

lemma parity_flip (he : Sign e) [NeZero m] (B u : ZMod m) :
    parity a κ w e B (-u) = e * parity a κ w e B u := by
  simp only [parity, neg_neg, mul_add, ← mul_assoc, he.sq, one_mul, add_comm]

lemma norm_inv [NeZero m] {u : ZMod m} (hu : IsUnit u) : IsUnit u⁻¹ :=
  ⟨⟨u⁻¹,u,ZMod.inv_mul_of_unit _ hu,ZMod.mul_inv_of_unit _ hu⟩,rfl⟩

lemma raw_symm (hw : Sign w) [NeZero m] {B u : ZMod m} (hB : IsUnit B) (hu : IsUnit u) :
    raw a κ w B (B * u⁻¹) = w * raw a κ w B u := by
  have h : B * (B*u⁻¹)⁻¹ = u := by
    apply (hB.mul (norm_inv hu)).mul_left_cancel
    calc
      _ = B * ((B*u⁻¹)*(B*u⁻¹)⁻¹) := by ring
      _ = B := by rw [ZMod.mul_inv_of_unit _ (hB.mul (norm_inv hu)), mul_one]
      _ = _ := by rw [mul_assoc, ZMod.inv_mul_of_unit _ hu, mul_one]
  simp only [raw, symbol, h, mul_add, ← mul_assoc, hw.sq, one_mul, add_comm]

lemma parity_symm (hw : Sign w) [NeZero m] {B u : ZMod m} (hB : IsUnit B)
    (hu : IsUnit u) :
    parity a κ w e B (B*u⁻¹) = w * parity a κ w e B u := by
  have h : -(B*u⁻¹) = B*(-u)⁻¹ := by
    rw [ZMod.inv_eq_of_mul_eq_one m (-u) (-u⁻¹) (by rw [neg_mul_neg,
      ZMod.mul_inv_of_unit _ hu]), mul_neg]
  rw [parity, parity, h, raw_symm hw hB hu, raw_symm hw hB hu.neg]
  ring

def depth (p j : ℕ) (κ : ℝ) := κ^2 / (p : ℝ)^(12+j)

omit [Fact p.Prime] in
lemma scales (hp : 0 < p) (j k : ℕ) :
    (1/((width p j k : ℝ)*((p^k : ℕ) : ℝ)^22)) *
    (depth p j κ/((p^k : ℕ) : ℝ)^42) = (κ/(scale p j k : ℝ))^2 := by
  unfold width depth scale
  push_cast
  rw [pow_add (p : ℝ) (8+j), pow_add (p : ℝ) (10+j), pow_add (p : ℝ) 8,
    pow_add (p : ℝ) 10, pow_add (p : ℝ) 12, mul_comm 64 k, pow_mul]
  field_simp

lemma changeby (hp : 0 < c) (u : ZMod (p^(c+(n+1)))) (hu : IsUnit u) :
    let v := u + (↑((p^(c+(n+1)))/p) : ZMod (p^(c+(n+1))))
    IsUnit v ∧ reduce p c (Nat.le_succ n) u = reduce p c (Nat.le_succ n) v := by
  let δ : ZMod (p^(c+(n+1))) := ↑((p^(c+(n+1)))/p)
  have he : δ = ↑(p^(c+n)) := by
    unfold δ
    rw [← Nat.add_assoc, pow_succ p (c+n), Nat.mul_div_cancel _ (Fact.out : p.Prime).pos]
  have hd : δ^2 = 0 := by
    rw [he, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff, ← pow_mul]
    exact pow_dvd_pow p (by omega)
  have hs : IsNilpotent (u⁻¹ * δ) := ⟨2, by rw [mul_pow, hd, mul_zero]⟩
  change IsUnit (u+δ) ∧ _ = reduce p c (Nat.le_succ n) (u+δ)
  constructor
  · have h := hu.mul hs.isUnit_one_add
    rwa [mul_add, mul_one, ← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul] at h
  · rw [he, map_add, map_natCast, ZMod.natCast_self, add_zero]

omit [Fact p.Prime] in
lemma use_split {d k : ℕ} [NeZero m] (hp : 0 < p) (hk : 0 < κ)
    (hm : m = scale p d k) {B : ZMod m} (h : Split a κ w B) (u : ZMod m)
    (hu : IsUnit u) :
    parity a κ w e B u =
      projected a (firstRadius (width p d k) (p^k)) (otherRadius (depth p d κ) (p^k))
        w e B u := by
  have hs := scales (κ := κ) hp d k
  rw [← hm] at hs
  have h1 : 0 < 1/((width p d k : ℝ)*((p^k : ℕ) : ℝ)^22) := by
    unfold width
    positivity
  have h2 : 0 < depth p d κ/((p^k : ℕ) : ℝ)^42 := by unfold depth; positivity
  unfold parity projected firstRadius otherRadius
  rw [h _ hu _ _ h1 h2 hs, h _ hu.neg _ _ h1 h2 hs]

def values (a : ℕ → ℂ) (κ : ℝ) (w e : ℂ) (g : ℕ)
    (B : ZMod (p^(c+n))) (x : ZMod (p^n)) :=
  parity a κ w e B (coord g c x)

theorem frequent (hp : Small p c) (H : Chart p c g) (ha : Coeff a L)
    (hk : 0 < κ) (hw : Sign w) (he : Sign e) (j : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, n = 9+j+64*k →
      ∀ B : ZMod (p^(c+(n+1))), Split a κ w B →
      ∃ v : ZMod (p^(n+1)), IsUnit v ∧ dft (values a κ w e g B) v ≠ 0 := by
  have hpp := (Fact.out : p.Prime).pos
  have hb : 0 < depth p (c+j) κ := by unfold depth; positivity
  obtain ⟨K,hK⟩ := high_layers hp.bounds.1 ha hb
  refine ⟨K, ?_⟩
  intro k h n hn B hB
  have hm : p^(c+(n+1)) = scale p (c+j) k := by unfold scale; congr 1; omega
  obtain ⟨u,hu,heq⟩ := hK k h (c+j) _ hm w e hw.one he.one B
  obtain ⟨hv,hr⟩ := changeby hp.bounds.2.1 u hu
  by_contra! hc
  have h0 := lift_const H hp (parity a κ w e B) e (fun x _ => parity_flip he B x)
    hc u _ hu hv hr
  rw [use_split hpp hk hm hB _ hu, use_split hpp hk hm hB _ hv] at h0
  exact heq h0.symm

variable {N : ℕ}

def fricke (N m : ℕ) : ZMod m := (-(N : ZMod m))⁻¹

lemma fr_unit (hN : ¬ p ∣ N) (k : ℕ) : IsUnit (-(N : ZMod (p^k))) :=
  ((ZMod.isUnit_iff_coprime N _).mpr
    ((Fact.out : p.Prime).coprime_pow_of_not_dvd hN)).neg

lemma fr_lower (hN : ¬ p ∣ N) {k : ℕ} (h : k ≤ n) :
    reduce p c h (fricke N (p^(c+n))) = fricke N (p^(c+k)) := by
  have he := congrArg (reduce p c h) (ZMod.mul_inv_of_unit _ (fr_unit hN (c+n)))
  rw [map_mul, map_neg, map_natCast, map_one] at he
  exact (ZMod.inv_eq_of_mul_eq_one _ _ _ he).symm

lemma Sign.mul (h : Sign w) (he : Sign e) : Sign (w*e) := by
  rcases h with rfl|rfl <;> rcases he with rfl|rfl <;> simp [Sign]

lemma Chart.sub (H : Chart p c g) (t x : ZMod (p^n)) :
    coord g c (t-x) = coord g c t * (coord g c x)⁻¹ := by
  apply (H.unit x).mul_right_cancel
  rw [← H.mul, sub_add_cancel, mul_assoc, ZMod.inv_mul_of_unit _ (H.unit x), mul_one]

lemma reflect_plus (H : Chart p c g) (hw : Sign w)
    (t x : ZMod (p^n)) {B : ZMod (p^(c+n))} (hb : B = coord g c t) :
    values a κ w e g B (t-x) = w * values a κ w e g B x := by
  rw [hb, values, H.sub]
  exact parity_symm hw (H.unit _) (H.unit _)

lemma reflect_minus (H : Chart p c g) (hw : Sign w) (he : Sign e)
    (t x : ZMod (p^n)) {B : ZMod (p^(c+n))} (hb : B = -coord g c t) :
    values a κ w e g B (t-x) = w*e * values a κ w e g B x := by
  have hu := H.unit x
  have hv := parity_symm (a := a) (κ := κ) (e := e) hw (H.unit t).neg hu
  rw [neg_mul, parity_flip he] at hv
  rw [hb, values, H.sub, values]
  calc
    _ = e * (e * parity a κ w e (-coord g c t) (coord g c t * (coord g c x)⁻¹)) := by
      rw [← mul_assoc, he.sq, one_mul]
    _ = _ := by rw [hv]; ring

def baseValues (a : ℕ → ℂ) (κ : ℝ) (w e : ℂ) (N g c : ℕ) (x : ZMod (p^n)) :=
  values a κ w e g (fricke N (p^(c+n))) x

lemma simultaneous (hp : Small p c) (H : Chart p c g) (hN : ¬ p ∣ N)
    (hw : Sign w) (he : Sign e) (M : ℕ) :
    ∃ k : ℕ, ∃ μ : ℂ, Sign μ ∧ ∀ n ≤ M, ∀ x : ZMod (p^n),
      baseValues a κ w e N g c ((k : ZMod (p^n))-x) = μ * baseValues a κ w e N g c x := by
  obtain ⟨z,hz|hz⟩ := H.cover hp (fricke N (p^(c+M))) (norm_inv (fr_unit hN _))
  · refine ⟨z.val, w, hw, ?_⟩
    intro n hn x
    apply reflect_plus H hw
    rw [← fr_lower hN hn, hz, H.lower]
  · refine ⟨z.val, w*e, hw.mul he, ?_⟩
    intro n hn x
    apply reflect_minus H hw he
    rw [← fr_lower hN hn, hz, map_neg, H.lower]

lemma dft_symm {m : ℕ} [NeZero m] {k : ℕ} {μ : ℂ} {F : ZMod m → ℂ}
    (hf : ∀ x : ZMod m, F ((k : ZMod m)-x) = μ * F x) (v : ZMod m) :
    dft F v = μ * stdAddChar v^k * dft F (-v) := by
  have he (x : ZMod m) : ((k : ZMod m)-x) * v = k • v + x*(-v) := by
    rw [nsmul_eq_mul, sub_mul, mul_neg, sub_eq_add_neg]
  have ht (x : ZMod m) :
      F ((k : ZMod m)-x) * stdAddChar (((k : ZMod m)-x)*v) =
      (μ*stdAddChar v^k) * (F x * stdAddChar (x*(-v))) := by
    rw [hf, he, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, mul_mul_mul_comm]
  unfold dft
  rw [Finset.mul_sum]
  symm
  exact Fintype.sum_equiv (Equiv.subLeft (k : ZMod m))
    (fun x => (μ*stdAddChar v^k) * (F x * stdAddChar (x*(-v))))
    (fun x => F x * stdAddChar (x*v)) (fun x => (ht x).symm)

variable {P : ℕ → ℤ_[p]⟦X⟧}
  {ι : ℂ →+* ℂ_[p]} {D : ℕ → ℂ_[p]}

lemma multiplier (hμ : Sign w) (ι : ℂ →+* ℂ_[p]) (k : ℕ) :
    ∃ U : ℤ_[p]⟦X⟧, ∀ z : ℂ_[p], ‖z-1‖ < 1 → value z U = ι w * z^k := by
  rcases hμ with rfl | rfl
  · refine ⟨(1+X)^k, fun z hz => ?_⟩
    change evaluate z hz _ = _
    rw [map_pow, eval_x, map_one, one_mul]
  · refine ⟨-((1+X)^k), fun z hz => ?_⟩
    change evaluate z hz _ = _
    rw [map_neg, map_pow, eval_x, map_neg, map_one, neg_one_mul]

def splitLevels (p c : ℕ) [Fact p.Prime] (a : ℕ → ℂ)
    (κ : ℝ) (w : ℂ) (N : ℕ) : Prop :=
  ∀ n : ℕ, Split a κ w (fricke N (p^(c+n)))

variable {A : ℤ_[p]} {W : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧}

def output (p : ℕ) [Fact p.Prime] (A : ℤ_[p])
    (W : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧) (n : ℕ) := (H p A W n).1

lemma output_walk (n : ℕ) :
    output p A W n = (walk p A (-W) n).2 := by
  simp only [output, H_eq, walk_neg, Prod.snd_neg]

end FrickeInterpolation

open ZMod SplitSymbol FrickeInterpolation
namespace FrickeForms
variable {m : ℕ} [NeZero m] {a : ℕ → ℂ} {C x y κ : ℝ} {w e : ℂ}

def term (a : ℕ → ℂ) (u : ZMod m) (n : ℕ) (x : ℝ) :=
  a n * (Real.exp (-x) : ℂ)^(n+1) * stdAddChar (((n : ZMod m)+1)*u)

def mode (a : ℕ → ℂ) (u : ZMod m) (n : ℕ) (x : ℝ) :=
  ((n : ℂ)+1) * term a u n x

def vertical (a : ℕ → ℂ) (u : ZMod m) (x : ℝ) := ∑' n, mode a u n x

lemma term_deriv (a : ℕ → ℂ) (u : ZMod m) (n : ℕ) (x : ℝ) :
    HasDerivAt (term a u n) (-mode a u n x) x := by
  have hd := ((((hasDerivAt_id' x).neg.exp.ofReal_comp.pow (n+1)).const_mul
    (a n)).mul_const (stdAddChar (((n : ZMod m)+1)*u)))
  convert hd using 1
  · rfl
  simp [mode, term, pow_succ]
  ring

lemma term_norm (a : ℕ → ℂ) (u : ZMod m) (n : ℕ) (x : ℝ) :
    ‖term a u n x‖ = ‖a n‖ * Real.exp (-x)^(n+1) := by
  simp only [term, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, char_norm, mul_one]

lemma summable_terms (ha : Coeff a C) (hx : 0 < x) (u : ZMod m) :
    Summable (fun n => term a u n x) := by
  have hr := (Real.exp_pos (-x)).le
  have hr' : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hr hr').mul_left C)
  intro n
  rw [term_norm]
  exact mul_le_mul (ha.low n) (pow_le_pow_of_le_one hr hr'.le (Nat.le_succ n))
    (by positivity) ha.pos.le

lemma series_deriv (ha : Coeff a C) (hx : 0 < x) (u : ZMod m) :
    HasDerivAt (fun y => expansion a (Real.exp (-y)) u) (-vertical a u x) x := by
  let r := Real.exp (-(x/2))
  have hr : 0 < r := Real.exp_pos _
  have ht : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr.le, Real.exp_lt_one_iff]
    linarith
  have hs : Summable (fun n : ℕ => C * ((↑(n+1 : ℕ) : ℝ) * r^(n+1))) := by
    have hm := summable_pow_mul_geometric_of_norm_lt_one 1 ht
    simp only [pow_one] at hm
    exact ((summable_nat_add_iff 1).2 hm).mul_left C
  have he : x ∈ Set.Ioi (x/2) := by exact Set.mem_Ioi.mpr (by linarith)
  rw [vertical, ← tsum_neg]
  apply hasDerivAt_tsum_of_isPreconnected (g := term a u)
    (g' := fun n y => -mode a u n y) hs isOpen_Ioi isPreconnected_Ioi
    (fun n y _ => term_deriv _ _ _ _) _ he (summable_terms ha hx u) he
  intro n y hy
  have hy' := Set.mem_Ioi.mp hy
  have h1 : Real.exp (-y) ≤ r := Real.exp_le_exp.mpr (by linarith)
  have h2 : ‖(n : ℂ)+1‖ = (↑(n+1 : ℕ) : ℝ) := by
    simpa using Complex.norm_natCast (n+1)
  rw [norm_neg, mode, norm_mul, term_norm, h2, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (ha.low n)
    (pow_le_pow_left₀ (Real.exp_pos _).le h1 _) (by positivity) ha.pos.le) (by positivity)

def VerticalEquation (a : ℕ → ℂ) (κ : ℝ) (w : ℂ) (B : ZMod m) : Prop :=
  ∀ u : ZMod m, IsUnit u → ∀ x : ℝ, 0 < x →
    vertical a u x = w * (↑((κ/m)^2/x^2) : ℂ) * vertical a (B*u⁻¹) ((κ/m)^2/x)

lemma from_vertical (ha : Coeff a C) (hk : 0 < κ)
    {B : ZMod m} (h : VerticalEquation a κ w B) : Split a κ w B := by
  intro u hu x y hx hy hxy
  let b := κ/m
  have hm := NeZero.pos m
  have hb : 0 < b := by unfold b; positivity
  let F (z : ℝ) := symbol a (Real.exp (-z)) (Real.exp (-(b^2/z))) w B u
  have hd (z : ℝ) (hz : z ∈ Set.Ioi (0:ℝ)) : HasDerivAt F 0 z := by
    have hz' := Set.mem_Ioi.mp hz
    have hv : 0 < b^2/z := by positivity
    have h1 := series_deriv ha hz' u
    have h2 := series_deriv ha hv (B*u⁻¹)
    have h3 : HasDerivAt (fun z : ℝ => b^2/z) (-(b^2/z^2)) z := by
      convert (hasDerivAt_const z (b^2)).div (hasDerivAt_id' z) (ne_of_gt hz') using 1
      simp [div_eq_mul_inv]
    have h4 := h1.add ((h2.scomp z h3).const_mul w)
    rw [h u hu z hz', Complex.real_smul] at h4
    have h0 : -(w * (↑((κ/m)^2/z^2) : ℂ) * vertical a (B*u⁻¹) ((κ/m)^2/z)) +
        w * (↑(-(b^2/z^2)) * -vertical a (B*u⁻¹) (b^2/z)) = 0 := by
      rw [Complex.ofReal_neg]
      unfold b
      ring
    rw [h0] at h4
    exact h4
  have e : F b = F x := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv) (Set.mem_Ioi.mpr hb) (Set.mem_Ioi.mpr hx)
  have h1 : b^2/b = b := by field_simp
  have h2 : b^2/x = y := by rw [div_eq_iff hx.ne']; exact (mul_comm y x).trans hxy |>.symm
  unfold F at e
  rw [h1,h2] at e
  exact e

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups
open scoped UpperHalfPlane
open Real

variable {N : ℕ} [NeZero N]

abbrev S2 (N : ℕ) := CuspForm (Gamma0 N) 2

lemma gamma_period (N : ℕ) :
    (1:ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  have hT : ModularGroup.T ∈ Gamma0 N := by
    rw [Gamma0_mem]
    simp [ModularGroup.T]
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem hT]
  exact AddSubgroup.mem_zmultiples _

def coeffs (f : S2 N) (n : ℕ) :=
  PowerSeries.coeff (n+1) (qExpansion 1 f) / ((n : ℂ)+1)

lemma fourier (f : S2 N) (z : ℍ) :
    HasSum (fun n : ℕ => ((n : ℂ)+1) * coeffs f n *
      Function.Periodic.qParam 1 (z : ℂ) ^ (n+1)) (f z) := by
  have ht := ModularForm.hasSum_qExpansion f one_pos (gamma_period N) z
  have h0 : PowerSeries.coeff 0 (qExpansion 1 f) = 0 := by
    rw [qExpansion_coeff_zero one_pos
      (ModularFormClass.analyticAt_cuspFunction_zero _ one_pos (gamma_period N))
      (SlashInvariantFormClass.periodic_comp_ofComplex _ (gamma_period N))]
    exact (CuspFormClass.zero_at_infty f).valueAtInfty_eq_zero
  let g := fun n : ℕ => PowerSeries.coeff n (qExpansion 1 f) *
      Function.Periodic.qParam 1 (z : ℂ) ^ n
  have ht' : HasSum (fun n => g (n+1)) (f z) := by
    rw [hasSum_nat_add_iff]
    simpa [g,h0] using ht
  apply ht'.congr_fun
  intro n
  have h1 : (n : ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  unfold coeffs g
  rw [mul_div_cancel₀ _ h1]

def spot (u : ZMod m) (x : ℝ) (hx : 0 < x) : ℍ :=
  ⟨(u.val : ℂ)/m + Complex.I * (x/(2*π)),
    by
      have hh : 0 < x/(2*π) := by positivity
      rw [show ((x : ℂ)/(2*π)) = ((x/(2*π) : ℝ) : ℂ) by push_cast; rfl,
        show (u.val : ℂ)/m = ((u.val/(m : ℝ) : ℝ) : ℂ) by push_cast; rfl]
      simpa only [Complex.add_im, Complex.I_mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_add] using hh⟩

lemma spot_q (u : ZMod m) (hx : 0 < x) :
    Function.Periodic.qParam 1 (spot u x hx : ℂ) =
      Real.exp (-x) * stdAddChar u := by
  have h : stdAddChar u = Complex.exp (2*π*Complex.I*u.val/m) := by
    simpa using (ZMod.stdAddChar_coe (N := m) (u.val : ℤ))
  rw [h, Complex.ofReal_exp, ← Complex.exp_add, Function.Periodic.qParam]
  congr 1
  rw [spot, UpperHalfPlane.coe_mk, Complex.ofReal_one, div_one, Complex.ofReal_neg]
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have ht : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  linear_combination x * m * Complex.I_sq

lemma vertical_eq (f : S2 N) (u : ZMod m) (hx : 0 < x) :
    vertical (coeffs f) u x = f (spot u x hx) := by
  apply HasSum.tsum_eq
  apply (fourier f (spot u x hx)).congr_fun
  intro n
  have he : ((n : ZMod m)+1)*u = (n+1 : ℕ) • u := by
    rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [mode, term, spot_q, he, AddChar.map_nsmul_eq_pow, mul_pow]
  ring

def W (N : ℕ) [NeZero N] (z : ℍ) : ℍ :=
  ⟨-1 / ((N : ℂ) * z), by
    have hn := NeZero.pos N
    have h1 := z.im_pos
    have h2 := z.ne_zero
    rw [neg_div, one_div, Complex.neg_im, Complex.inv_im]
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    have h3 : (N : ℂ)*z ≠ 0 := mul_ne_zero (by exact_mod_cast (NeZero.ne N)) h2
    have h4 := Complex.normSq_pos.mpr h3
    rw [neg_div, neg_neg]
    exact div_pos (mul_pos (by exact_mod_cast hn) h1) h4⟩

def Fricke (f : S2 N) (w : ℂ) : Prop :=
  ∀ z : ℍ, f (W N z) = -w * (N : ℂ) * (z : ℂ)^2 * f z

def change (N m u v d : ℕ) (h : m * d = 1 + N*u*v) : SL(2,ℤ) :=
  ⟨!![(d : ℤ),u;↑N*↑v,m], by
    simp [Matrix.det_fin_two]
    have h1 : (m : ℤ)*d = 1 + (N : ℤ)*u*v := by exact_mod_cast h
    linear_combination h1⟩

omit [NeZero m] [NeZero N] in
lemma change_mem {u v d : ℕ} (h : m*d = 1+N*u*v) :
    change N m u v d h ∈ Gamma0 N := by
  rw [Gamma0_mem]
  simp [change]

omit [NeZero m] [NeZero N] in
lemma action (f : S2 N) {u v d : ℕ} (h : m*d = 1+N*u*v) (z : ℍ) :
    f (change N m u v d h • z) = ((N : ℂ)*v*(z : ℂ)+m)^2 * f z := by
  have ht := SlashInvariantForm.slash_action_eqn_SL'' f (change_mem h) z
  have hden : denom (change N m u v d h) z =
      (((↑N*↑v : ℤ) : ℝ) : ℂ) * (z : ℂ) + (((m : ℤ) : ℝ) : ℂ) := by rfl
  rw [hden] at ht
  simpa using ht

omit [NeZero m] [NeZero N] in
lemma frac {u v d : ℕ} (h : m*d = 1+N*u*v) (z : ℍ) :
    ((change N m u v d h • z : ℍ) : ℂ) =
      ((d : ℂ)*z+u)/((N : ℂ)*v*(z : ℂ)+m) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [change]

lemma geometry {N m t u v x y z r d P : ℂ}
    (hN : N ≠ 0) (hm : m ≠ 0) (ht : t ≠ 0) (hx : x ≠ 0)
    (hz : z ≠ 0) (hr : r = -1/(N*z))
    (hd : m*d = 1+N*u*v) (he : N*m^2*x*y = t^2)
    (hs : z = v/m + Complex.I*(y/t)) :
    (d*r+u)/(N*v*r+m) = u/m+Complex.I*(x/t) ∧
    (N*v*r+m)^2 * (-w*N*z^2*P) = w*(y/x)*P := by
  let D := N*v*r+m
  have h1 : N*r*z = -1 := by rw [hr]; field_simp
  have h2 : D*z = m*Complex.I*(y/t) := by
    unfold D
    have hsub : m*z-v=m*Complex.I*(y/t) := by rw [hs, mul_add, mul_div_cancel₀ _ hm]; ring
    linear_combination v*h1 + hsub
  have h3 : N*m*(D*z)*(Complex.I*(x/t)) = -1 := by
    rw [h2]
    field_simp
    linear_combination N*m^2*x*y*Complex.I_sq - he
  have h4 : D ≠ 0 := by
    intro h
    rw [h] at h3
    norm_num at h3
  constructor
  · apply (div_eq_iff h4).mpr
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hN hm) hz)
    rw [add_mul (u/m) _, add_mul (u/m*D) _ (N*m*z)]
    rw [show (u/m*D)*(N*m*z) = u*N*(m*z-v) by
      unfold D
      field_simp
      linear_combination u*v*h1]
    linear_combination m*d*h1 - hd - h3
  · have h5 : -(N*(D*z)^2) = y/x := by
      rw [h2]
      field_simp
      linear_combination -N*m^2*x*y^2*Complex.I_sq + y*he
    change D^2 * _ = _
    rw [← h5]
    ring

def kappa (N : ℕ) : ℝ := 2*π / Real.sqrt N

lemma kappa_pos (N : ℕ) [NeZero N] : 0 < kappa N := by
  have h := NeZero.pos N
  unfold kappa
  positivity

lemma normalise (hx : 0 < x) :
    (N : ℝ)*m^2*x*((kappa N/m)^2/x) = (2*π)^2 := by
  have hn := NeZero.pos N
  have hm := NeZero.pos m
  unfold kappa
  field_simp
  rw [Real.sq_sqrt (by positivity)]

omit [NeZero N] in
lemma lift_matrix {u v : ZMod m} (h : -(N : ZMod m) * u * v = 1) :
    ∃ d : ℕ, m * d = 1 + N*u.val*v.val := by
  have he : m ∣ 1 + N*u.val*v.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    linear_combination -h
  obtain ⟨d,hd⟩ := he
  exact ⟨d,hd.symm⟩

lemma derived (f : S2 N) (hf : Fricke f w) (hN : IsUnit (-(N : ZMod m))) :
    VerticalEquation (coeffs f) (kappa N) w (fricke N m) := by
  intro u hu x hx
  let v := fricke N m * u⁻¹
  have hv : -(N : ZMod m) * u * v = 1 := by
    unfold v fricke
    rw [mul_mul_mul_comm, ZMod.mul_inv_of_unit _ hN, ZMod.mul_inv_of_unit _ hu, one_mul]
  obtain ⟨d,hd⟩ := lift_matrix hv
  have hm := NeZero.pos m
  have hk := kappa_pos N
  let y := (kappa N/m)^2/x
  have hy : 0 < y := by unfold y; positivity
  let z := spot v y hy
  have hxy : (N : ℂ)*(m : ℂ)^2*x*y = (2*(π : ℂ))^2 := by
    exact_mod_cast normalise (m := m) (N := N) hx
  have hcoef : (m : ℂ)*d = 1+(N : ℂ)*u.val*v.val := by exact_mod_cast hd
  have hZ : (z : ℂ) = (v.val : ℂ)/m + Complex.I*((y : ℂ)/(2*π)) := rfl
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have ht : 2*(π : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  obtain ⟨h1,h2⟩ := geometry (w := w) (r := (W N z : ℂ)) (P := f z)
    hn hm' ht hx' z.ne_zero rfl hcoef hxy hZ
  have ha : change N m u.val v.val d hd • W N z = spot u x hx := by
    apply UpperHalfPlane.ext
    rw [frac]
    exact h1
  rw [vertical_eq f u hx, vertical_eq f _ hy, ← ha, action, hf]
  have hratio : (↑((kappa N/m)^2/x^2) : ℂ) = (y : ℂ)/x := by
    rw [← Complex.ofReal_div]
    congr 1
    unfold y
    field_simp
  rw [hratio]
  exact h2

variable {p c g : ℕ} [Fact p.Prime]

theorem split_cusp {f : S2 N} (hf : Fricke f w) (ha : Coeff (coeffs f) C)
    (hN : ¬ p ∣ N) (c : ℕ) :
    splitLevels p c (coeffs f) (kappa N) w N :=
  fun _ => from_vertical ha (kappa_pos N) (derived f hf (fr_unit hN _))

open SignedReciprocity
open scoped PowerSeries.WithPiTopology

theorem primitive_nonvanishing (hp : Small p c) (hg : Chart p c g)
    {f : S2 N} (hf : Fricke f w) (ha : Coeff (coeffs f) C)
    (hw : Sign w) (he : Sign e) (hN : ¬ p ∣ N) (j : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, n = 9+j+64*k →
      ∃ v : ZMod (p^(n+1)), IsUnit v ∧
        dft (baseValues (coeffs f) (kappa N) w e N g c) v ≠ 0 := by
  obtain ⟨K,hK⟩ := frequent hp hg ha (kappa_pos N) hw he j
  exact ⟨K, fun k hk n hn => hK k hk n hn _ (split_cusp hf ha hN c _)⟩

end FrickeForms

end TruthMines.SprungChromaticConjectures
end
