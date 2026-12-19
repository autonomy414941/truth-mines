module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import TruthMines.Core.NumberTheory.Sieve.DivisorHarmonicBounds

/-!
# Complete and incomplete Kloosterman sums via quadratic-extension fourth moments

Self-contained pure Lean 4 bounds for complete and incomplete Kloosterman sums across
arbitrary positive integer moduli `q ≥ 1`:
* Periodic additive characters `eMod q` and `eZMod` with exact orthogonality and chord
  bounds (`4 * min h (q - h) / q ≤ ‖eMod q h - 1‖`);
* Complete Kloosterman sums `kloosterman q u v` over `(ZMod q)ˣ` with Chinese-remainder
  twisted multiplicativity across coprime moduli;
* Exact prime-power Ramanujan bound `‖kloosterman q 0 v‖ ≤ Nat.gcd v.natAbs q`;
* Prime-power Hensel stationary-phase linearization for `q = p^k` (`k ≥ 2`), proving
  `‖kloosterman (p^k) u v‖ ≤ 4 * (p^k)^(3/4) * gcd(|u|, |v|, p^k)^(1/4)`;
* Mordell–Katz quadratic-extension (`𝔽_{p²}`) fourth-moment proof for odd primes `p`:
  combining the exact quadratic trace-norm pairing `S₁(a)² + S₂(a) = 2 p` with the
  `𝔽_{p²}` fourth-moment identity `∑_{b ∈ 𝔽_{p²}} ‖S_{𝔽_{p²}}(b)‖⁴ ≤ 2 p⁶` yields
  `‖kloosterman p u v‖ ≤ 4 * p^(3/4) * gcd(|u|, |v|, p)^(1/4)` without auxiliary
  polynomials or algebraic geometry imports;
* Global composite bound `norm_kloosterman_le` and Pólya–Vinogradov incomplete Kloosterman
  completion bound `norm_incompleteKloosterman_le`.
-/

open Finset Real
open scoped BigOperators Classical ArithmeticFunction.omega

@[expose] public noncomputable section

namespace RankOneWonderfulCampana

/-! ## Additive characters modulo `q` and geometric chord inequalities -/

/-- Additive character `x ↦ exp(2 π i x / q)` for `q : ℕ` and `x : ℤ`. -/
def eMod (q : ℕ) (x : ℤ) : ℂ :=
  Complex.exp ((2 * Real.pi * (x : ℝ) / (q : ℝ) : ℝ) * Complex.I)

@[simp] lemma eMod_zero (q : ℕ) : eMod q 0 = 1 := by
  simp [eMod]

lemma norm_eMod (q : ℕ) (x : ℤ) : ‖eMod q x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma eMod_add (q : ℕ) (x y : ℤ) : eMod q (x + y) = eMod q x * eMod q y := by
  unfold eMod
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma star_eMod (q : ℕ) (x : ℤ) : star (eMod q x) = eMod q (-x) := by
  change (starRingEnd ℂ) (eMod q x) = eMod q (-x)
  unfold eMod
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Int.cast_neg]
  push_cast
  ring

lemma eMod_add_mul (q : ℕ) [NeZero q] (x k : ℤ) : eMod q (x + k * q) = eMod q x := by
  rw [eMod_add]
  suffices h : eMod q (k * q) = 1 by rw [h, mul_one]
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  unfold eMod
  rw [Complex.exp_eq_one_iff]
  refine ⟨k, ?_⟩
  push_cast
  field_simp [hq]

lemma eMod_eq_of_emod_eq (q : ℕ) [NeZero q] {x y : ℤ} (h : x % q = y % q) :
    eMod q x = eMod q y := by
  have hx : x = x % q + (x / q) * q := by
    linarith [Int.emod_add_mul_ediv x q]
  have hy : y = y % q + (y / q) * q := by
    linarith [Int.emod_add_mul_ediv y q]
  conv_lhs => rw [hx]
  conv_rhs => rw [hy]
  rw [eMod_add_mul, eMod_add_mul, h]

lemma eMod_mul_scale (q d : ℕ) (hd : 0 < d) (x : ℤ) :
    eMod (q * d) (d * x) = eMod q x := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  unfold eMod
  congr 1
  congr 1
  have hreal : 2 * Real.pi * ((d * x : ℤ) : ℝ) / ((q * d : ℕ) : ℝ) =
      2 * Real.pi * (x : ℝ) / (q : ℝ) := by
    push_cast
    field_simp [hd']
  exact congrArg (Complex.ofReal) hreal

/-- Well-defined additive character on `ZMod q` (`[NeZero q]`). -/
def eZMod {q : ℕ} [NeZero q] (z : ZMod q) : ℂ :=
  eMod q (z.val : ℤ)

@[simp] lemma eZMod_zero {q : ℕ} [NeZero q] : eZMod (0 : ZMod q) = 1 := by
  simp [eZMod]

lemma norm_eZMod {q : ℕ} [NeZero q] (z : ZMod q) : ‖eZMod z‖ = 1 :=
  norm_eMod q _

lemma eZMod_intCast {q : ℕ} [NeZero q] (x : ℤ) : eZMod (x : ZMod q) = eMod q x := by
  unfold eZMod
  apply eMod_eq_of_emod_eq
  rw [ZMod.val_intCast]
  exact Int.emod_emod _ _

lemma eZMod_natCast {q : ℕ} [NeZero q] (n : ℕ) : eZMod (n : ZMod q) = eMod q n := by
  simpa using eZMod_intCast (q := q) (n : ℤ)

lemma eZMod_add {q : ℕ} [NeZero q] (z₁ z₂ : ZMod q) :
    eZMod (z₁ + z₂) = eZMod z₁ * eZMod z₂ := by
  have h1 : (z₁ + z₂ : ZMod q) = (((z₁.val : ℤ) + (z₂.val : ℤ) : ℤ) : ZMod q) := by
    push_cast
    simp
  rw [h1, eZMod_intCast, eMod_add]
  rfl

lemma eZMod_neg {q : ℕ} [NeZero q] (z : ZMod q) :
    eZMod (-z) = star (eZMod z) := by
  have h1 : (-z : ZMod q) = ((-(z.val : ℤ) : ℤ) : ZMod q) := by
    push_cast
    simp
  rw [h1, eZMod_intCast, ← star_eMod]
  rfl

lemma eZMod_ne_one_of_ne_zero {q : ℕ} [NeZero q] {z : ZMod q} (hz : z ≠ 0) :
    eZMod z ≠ 1 := by
  intro he
  unfold eZMod eMod at he
  rw [Complex.exp_eq_one_iff] at he
  obtain ⟨n, hn⟩ := he
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hreal : (2 * Real.pi * (z.val : ℝ) / (q : ℝ)) = (n : ℝ) * (2 * Real.pi) := by
    have hmul : ((2 * Real.pi * (z.val : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I =
        (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      simpa [mul_assoc] using hn
    exact_mod_cast mul_right_cancel₀ hI hmul
  have hz_eq : (z.val : ℝ) = (n : ℝ) * (q : ℝ) := by
    have h1 : (2 * Real.pi) * ((z.val : ℝ) / (q : ℝ)) = (2 * Real.pi) * (n : ℝ) := by
      calc (2 * Real.pi) * ((z.val : ℝ) / (q : ℝ))
          = 2 * Real.pi * (z.val : ℝ) / (q : ℝ) := by ring
        _ = (n : ℝ) * (2 * Real.pi) := hreal
        _ = (2 * Real.pi) * (n : ℝ) := by ring
    have h2 := mul_left_cancel₀ hpi h1
    exact (div_eq_iff hq.ne').mp h2
  have hv_pos : 0 < z.val := Nat.pos_of_ne_zero fun h0 => hz ((ZMod.val_eq_zero z).mp h0)
  have hv_lt : z.val < q := ZMod.val_lt z
  have hn_pos : (0 : ℝ) < n := by
    by_contra hle
    push Not at hle
    have : (n : ℝ) * (q : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hq.le
    have : (0 : ℝ) < z.val := Nat.cast_pos.mpr hv_pos
    linarith
  have hn1 : (1 : ℝ) ≤ n := by
    have : (0 : ℤ) < n := by exact_mod_cast hn_pos
    exact_mod_cast Int.add_one_le_iff.mpr this
  have hge : (q : ℝ) ≤ z.val := by
    calc
      (q : ℝ) = 1 * (q : ℝ) := (one_mul _).symm
      _ ≤ (n : ℝ) * (q : ℝ) := mul_le_mul_of_nonneg_right hn1 hq.le
      _ = z.val := hz_eq.symm
  exact (not_le.mpr hv_lt) (by exact_mod_cast hge)

/-- Exact character orthogonality over `ZMod q`. -/
lemma sum_eZMod_mul {q : ℕ} [NeZero q] (a : ZMod q) :
    ∑ z : ZMod q, eZMod (a * z) = if a = 0 then (q : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [ZMod.card]
  · rw [ite_eq_right ha]
    let S : ℂ := ∑ z : ZMod q, eZMod (a * z)
    have hshift : eZMod a * S = S := by
      dsimp [S]
      rw [mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft (1 : ZMod q)) _ _ fun z => ?_
      rw [← eZMod_add]
      congr 1
      change a + a * z = a * (1 + z)
      ring
    have hzero : (eZMod a - 1) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (eZMod_ne_one_of_ne_zero ha))

/-- Exact norm identity `‖exp(i θ) - 1‖ = 2 |sin(θ / 2)|`. -/
private lemma norm_exp_mul_I_sub_one (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have hsplit : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : ((θ / 2 : ℝ) : ℂ) * Complex.I + ((θ / 2 : ℝ) : ℂ) * Complex.I =
        (θ : ℂ) * Complex.I := by push_cast; ring
    have h2 : ((θ / 2 : ℝ) : ℂ) * Complex.I + ((-(θ / 2) : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast; ring
    rw [h1, h2, Complex.exp_zero]
  have hsin : Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I) =
      (2 : ℂ) * Complex.I * (Real.sin (θ / 2) : ℂ) := by

    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    simp [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hsplit, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hsin,
    norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

/-- Jordan chord lower bound `4 * min h (q - h) / q ≤ ‖eMod q h - 1‖` for `1 ≤ h < q`. -/
lemma norm_eMod_sub_one_ge {q h : ℕ} (hh1 : 1 ≤ h) (hh2 : h < q) :
    (4 : ℝ) * ((min h (q - h) : ℕ) : ℝ) / (q : ℝ) ≤ ‖eMod q h - 1‖ := by
  have hq_pos : 0 < q := by omega
  have : NeZero q := ⟨hq_pos.ne'⟩
  have hq_real : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  rcases le_total h (q - h) with hle | hge
  · rw [min_eq_left hle]
    unfold eMod
    rw [norm_exp_mul_I_sub_one]
    push_cast
    have hθ_nonneg : 0 ≤ (2 * Real.pi * (h : ℝ) / (q : ℝ)) / 2 := by positivity
    have hθ_le : (2 * Real.pi * (h : ℝ) / (q : ℝ)) / 2 ≤ Real.pi / 2 := by
      have h2h : (2 : ℝ) * (h : ℝ) ≤ (q : ℝ) := by
        have : 2 * h ≤ q := by omega
        exact_mod_cast this
      rw [show (2 * Real.pi * (h : ℝ) / (q : ℝ)) / 2 = Real.pi * (h : ℝ) / (q : ℝ) by ring]
      rw [div_le_div_iff₀ hq_real (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.pi_pos]
    have hsin := Real.mul_le_sin hθ_nonneg hθ_le
    have hsin_nonneg : 0 ≤ Real.sin ((2 * Real.pi * (h : ℝ) / (q : ℝ)) / 2) :=
      le_trans (by positivity) hsin
    rw [abs_of_nonneg hsin_nonneg]
    calc
      (4 : ℝ) * (h : ℝ) / (q : ℝ) =
          2 * (2 / Real.pi * ((2 * Real.pi * (h : ℝ) / (q : ℝ)) / 2)) := by
        field_simp [Real.pi_ne_zero, hq_real.ne']; ring
      _ ≤ 2 * Real.sin ((2 * Real.pi * (h : ℝ) / (q : ℝ)) / 2) := by gcongr
  · rw [min_eq_right hge]
    let h' : ℕ := q - h
    have hh'1 : 1 ≤ h' := by omega
    have hh'2 : h' ≤ q - h' := by omega
    have hrel : eMod q (h : ℤ) = star (eMod q (h' : ℤ)) := by
      rw [star_eMod]
      have : (h : ℤ) = -(h' : ℤ) + 1 * (q : ℤ) := by dsimp [h']; omega
      rw [this, eMod_add_mul]
    have hnorm_eq : ‖eMod q (h : ℤ) - 1‖ = ‖eMod q (h' : ℤ) - 1‖ := by
      conv_lhs => rw [hrel, ← star_one ℂ, ← star_sub, norm_star]
    rw [hnorm_eq]
    unfold eMod
    rw [norm_exp_mul_I_sub_one]
    push_cast
    have hθ_nonneg : 0 ≤ (2 * Real.pi * (h' : ℝ) / (q : ℝ)) / 2 := by positivity
    have hθ_le : (2 * Real.pi * (h' : ℝ) / (q : ℝ)) / 2 ≤ Real.pi / 2 := by
      have h2h : (2 : ℝ) * (h' : ℝ) ≤ (q : ℝ) := by
        have : 2 * h' ≤ q := by omega
        exact_mod_cast this
      rw [show (2 * Real.pi * (h' : ℝ) / (q : ℝ)) / 2 = Real.pi * (h' : ℝ) / (q : ℝ) by ring]
      rw [div_le_div_iff₀ hq_real (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.pi_pos]
    have hsin := Real.mul_le_sin hθ_nonneg hθ_le
    have hsin_nonneg : 0 ≤ Real.sin ((2 * Real.pi * (h' : ℝ) / (q : ℝ)) / 2) :=
      le_trans (by positivity) hsin
    rw [abs_of_nonneg hsin_nonneg]
    calc
      (4 : ℝ) * (h' : ℝ) / (q : ℝ) =
          2 * (2 / Real.pi * ((2 * Real.pi * (h' : ℝ) / (q : ℝ)) / 2)) := by
        field_simp [Real.pi_ne_zero, hq_real.ne']; ring
      _ ≤ 2 * Real.sin ((2 * Real.pi * (h' : ℝ) / (q : ℝ)) / 2) := by gcongr

/-- Upper chord Lipschitz bound `‖eMod q (h * x) - eMod q (h * y)‖ ≤ 2 π min(h, q-h) |x - y| / q`. -/
lemma norm_eMod_mul_sub_le {q h : ℕ} [NeZero q] (hh : h ≤ q) (x y : ℤ) :
    ‖eMod q ((h : ℤ) * x) - eMod q ((h : ℤ) * y)‖ ≤
      2 * Real.pi * ((min h (q - h) : ℕ) : ℝ) * |(x : ℝ) - (y : ℝ)| / (q : ℝ) := by
  have hfact : eMod q ((h : ℤ) * x) - eMod q ((h : ℤ) * y) =
      eMod q ((h : ℤ) * y) * (eMod q ((h : ℤ) * (x - y)) - 1) := by
    rw [mul_sub, mul_one, ← eMod_add]
    congr 2
    ring
  rw [hfact, norm_mul, norm_eMod, one_mul]
  rcases le_total h (q - h) with hle | hge
  · rw [min_eq_left hle]
    unfold eMod
    rw [norm_exp_mul_I_sub_one]
    push_cast
    calc
      2 * |Real.sin ((2 * Real.pi * ((h : ℝ) * ((x : ℝ) - (y : ℝ))) / (q : ℝ)) / 2)|
          ≤ 2 * |(2 * Real.pi * ((h : ℝ) * ((x : ℝ) - (y : ℝ))) / (q : ℝ)) / 2| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
      _ = |2 * Real.pi * (h : ℝ) * ((x : ℝ) - (y : ℝ)) / (q : ℝ)| := by
          rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul]
          congr 1
          ring
      _ = 2 * Real.pi * (h : ℝ) * |(x : ℝ) - (y : ℝ)| / (q : ℝ) := by
          have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
          have hc0 : 0 ≤ 2 * Real.pi * (h : ℝ) := by positivity
          rw [abs_div, abs_of_nonneg hq0, abs_mul, abs_of_nonneg hc0]
  · rw [min_eq_right hge]
    let h' : ℕ := q - h
    have heq : eMod q ((h : ℤ) * (x - y)) = eMod q (-(h' : ℤ) * (x - y)) := by
      have : (h : ℤ) * (x - y) = -(h' : ℤ) * (x - y) + (x - y) * (q : ℤ) := by
        dsimp [h']
        have hsub : (h : ℤ) + (q - h : ℕ) = (q : ℤ) := by omega
        linear_combination (x - y) * hsub
      rw [this, eMod_add_mul]
    rw [heq]
    unfold eMod
    rw [norm_exp_mul_I_sub_one]
    push_cast
    calc
      2 * |Real.sin ((2 * Real.pi * (-(h' : ℝ) * ((x : ℝ) - (y : ℝ))) / (q : ℝ)) / 2)|
          ≤ 2 * |(2 * Real.pi * (-(h' : ℝ) * ((x : ℝ) - (y : ℝ))) / (q : ℝ)) / 2| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
      _ = |-(2 * Real.pi * (h' : ℝ) * ((x : ℝ) - (y : ℝ)) / (q : ℝ))| := by
          rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul]
          congr 1
          ring
      _ = 2 * Real.pi * (h' : ℝ) * |(x : ℝ) - (y : ℝ)| / (q : ℝ) := by
          rw [abs_neg]
          have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
          have hc0 : 0 ≤ 2 * Real.pi * (h' : ℝ) := by positivity
          rw [abs_div, abs_of_nonneg hq0, abs_mul, abs_of_nonneg hc0]

/-- Geometric progression formula and bound for `∑ d ∈ Icc A B, eMod q (h * d)`. -/
lemma geom_sum_eMod_Icc {q : ℕ} (h : ℤ) {A B : ℤ} (hAB : A ≤ B + 1)
    (hne : eMod q h ≠ 1) :
    ∑ d ∈ Finset.Icc A B, eMod q (h * d) =
      (eMod q (h * (B + 1)) - eMod q (h * A)) / (eMod q h - 1) := by
  have hden : eMod q h - 1 ≠ 0 := sub_ne_zero.mpr hne
  rw [eq_div_iff hden]
  let n : ℕ := (B + 1 - A).toNat
  have hB_eq : B + 1 = A + (n : ℤ) := by dsimp [n]; omega
  have hsum_eq : ∑ d ∈ Finset.Icc A B, eMod q (h * d) =
      ∑ i ∈ Finset.range n, eMod q (h * (A + i)) := by
    refine sum_bij (fun d _ => (d - A).toNat) ?_ ?_ ?_ ?_
    · intro d hd
      rw [mem_Icc] at hd
      rw [mem_range]
      dsimp [n]
      omega
    · intro d₁ hd₁ d₂ hd₂ he
      rw [mem_Icc] at hd₁ hd₂
      omega
    · intro i hi
      rw [mem_range] at hi
      refine ⟨A + i, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro d hd
      rw [mem_Icc] at hd
      have : A + ((d - A).toNat : ℤ) = d := by omega
      rw [this]
  rw [hsum_eq, hB_eq]
  induction n with
  | zero =>
    simp
  | succ m ih =>
    rw [sum_range_succ, add_mul, ih]
    have hstep : eMod q (h * (A + (m : ℤ))) * (eMod q h - 1) =
        eMod q (h * (A + ((m + 1 : ℕ) : ℤ))) - eMod q (h * (A + (m : ℤ))) := by
      rw [mul_sub, mul_one, ← eMod_add]
      congr 2
      push_cast
      ring
    linear_combination hstep

lemma norm_geom_sum_eMod_Icc_le {q h : ℕ} (hh1 : 1 ≤ h) (hh2 : h < q) (A B : ℤ) :
    ‖∑ d ∈ Finset.Icc A B, eMod q ((h : ℤ) * d)‖ ≤
      (q : ℝ) / (2 * ((min h (q - h) : ℕ) : ℝ)) := by
  have hq_pos : 0 < q := by omega
  have : NeZero q := ⟨hq_pos.ne'⟩
  by_cases hAB : A ≤ B
  · have hhz : (h : ZMod q) ≠ 0 := by
      intro hz
      have hdvd : q ∣ h := (ZMod.natCast_eq_zero_iff h q).mp hz
      exact (not_le.mpr hh2) (Nat.le_of_dvd hh1 hdvd)
    have hne : eMod q (h : ℤ) ≠ 1 := by
      rw [← eZMod_natCast]
      exact eZMod_ne_one_of_ne_zero hhz
    rw [geom_sum_eMod_Icc (h : ℤ) (by omega : A ≤ B + 1) hne, norm_div]
    have hnum : ‖eMod q ((h : ℤ) * (B + 1)) - eMod q ((h : ℤ) * A)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_eMod, norm_eMod]
      norm_num
    have hden := norm_eMod_sub_one_ge hh1 hh2
    have hmin_pos : (0 : ℝ) < ((min h (q - h) : ℕ) : ℝ) := by
      have : 0 < min h (q - h) := lt_min (by omega) (by omega)
      exact_mod_cast this
    have hden_pos : (0 : ℝ) < (4 : ℝ) * ((min h (q - h) : ℕ) : ℝ) / (q : ℝ) := by positivity
    calc
      ‖eMod q ((h : ℤ) * (B + 1)) - eMod q ((h : ℤ) * A)‖ / ‖eMod q (h : ℤ) - 1‖
          ≤ 2 / ((4 : ℝ) * ((min h (q - h) : ℕ) : ℝ) / (q : ℝ)) :=
        div_le_div₀ (by norm_num) hnum hden_pos hden
      _ = (q : ℝ) / (2 * ((min h (q - h) : ℕ) : ℝ)) := by
        field_simp [hmin_pos.ne', (Nat.cast_pos.mpr hq_pos : (0 : ℝ) < q).ne']
        ring
  · have hemp : Finset.Icc A B = ∅ := Finset.Icc_eq_empty hAB
    rw [hemp, sum_empty, norm_zero]
    positivity

lemma norm_geom_sum_eMod_neg_Icc_le {q h : ℕ} (hh1 : 1 ≤ h) (hh2 : h < q) (A B : ℤ) :
    ‖∑ d ∈ Finset.Icc A B, eMod q (-(h : ℤ) * d)‖ ≤
      (q : ℝ) / (2 * ((min h (q - h) : ℕ) : ℝ)) := by
  have heq : ∑ d ∈ Finset.Icc A B, eMod q (-(h : ℤ) * d) =
      star (∑ d ∈ Finset.Icc A B, eMod q ((h : ℤ) * d)) := by
    rw [star_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [star_eMod]
    congr 1
    ring
  rw [heq, norm_star]
  exact norm_geom_sum_eMod_Icc_le hh1 hh2 A B

/-! ## Complete Kloosterman sums, CRT twisted multiplicativity, and Ramanujan sums -/

/-- Complete Kloosterman sum `S(u, v; q) = ∑_{x ∈ (ℤ/qℤ)ˣ} e_q(u x + v x⁻¹)`. -/
def kloosterman (q : ℕ) [NeZero q] (u v : ℤ) : ℂ :=
  ∑ x : (ZMod q)ˣ, eZMod ((u : ZMod q) * (x : ZMod q) + (v : ZMod q) * (↑(x⁻¹) : ZMod q))

lemma kloosterman_one (u v : ℤ) : kloosterman 1 u v = 1 := by
  unfold kloosterman
  have h0 : ∀ z : ZMod 1, z = 0 := fun z => Subsingleton.elim z 0
  simp [h0]

lemma kloosterman_comm (q : ℕ) [NeZero q] (u v : ℤ) :
    kloosterman q u v = kloosterman q v u := by
  unfold kloosterman
  refine Fintype.sum_equiv (Equiv.inv ((ZMod q)ˣ)) _ _ fun x => ?_
  simp [add_comm]

lemma kloosterman_congr (q : ℕ) [NeZero q] {u₁ u₂ v₁ v₂ : ℤ}
    (hu : (u₁ : ZMod q) = (u₂ : ZMod q)) (hv : (v₁ : ZMod q) = (v₂ : ZMod q)) :
    kloosterman q u₁ v₁ = kloosterman q u₂ v₂ := by
  unfold kloosterman
  simp [hu, hv]

/-- Chinese-remainder twisted multiplicativity of `kloosterman`. -/
lemma kloosterman_mul_coprime {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (hcop : Nat.Coprime q₁ q₂)
    (u v : ℤ) :
    ∃ a₁ a₂ : ℤ, Int.gcd a₂ q₁ = 1 ∧ Int.gcd a₁ q₂ = 1 ∧
      kloosterman (q₁ * q₂) u v =
        kloosterman q₁ (a₂ * u) (a₂ * v) * kloosterman q₂ (a₁ * u) (a₁ * v) := by
  have hbez := Nat.gcd_eq_gcd_ab q₂ q₁
  rw [hcop.symm.gcd_eq_one] at hbez
  let a₂ : ℤ := Nat.gcdA q₂ q₁
  let a₁ : ℤ := Nat.gcdB q₂ q₁
  have hid : (q₂ : ℤ) * a₂ + (q₁ : ℤ) * a₁ = 1 := by
    dsimp [a₂, a₁]
    exact_mod_cast hbez.symm
  have hcop2 : Int.gcd a₂ q₁ = 1 := by
    have hd : (Int.gcd a₂ q₁ : ℤ) ∣ 1 := by
      rw [← hid]
      exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left a₂ (q₁ : ℤ)) _)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right a₂ (q₁ : ℤ)) _)
    exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hd)
  have hcop1 : Int.gcd a₁ q₂ = 1 := by
    have hd : (Int.gcd a₁ q₂ : ℤ) ∣ 1 := by
      rw [← hid]
      exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_right a₁ (q₂ : ℤ)) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_left a₁ (q₂ : ℤ)) _)
    exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hd)
  refine ⟨a₁, a₂, hcop2, hcop1, ?_⟩
  let crtRing : ZMod (q₁ * q₂) ≃+* ZMod q₁ × ZMod q₂ := ZMod.chineseRemainder hcop
  let crtUnits : (ZMod (q₁ * q₂))ˣ ≃* (ZMod q₁)ˣ × (ZMod q₂)ˣ :=
    (Units.mapEquiv crtRing.toMulEquiv).trans MulEquiv.prodUnits
  have he_split (W : ℤ) :
      eMod (q₁ * q₂) W = eMod q₁ (a₂ * W) * eMod q₂ (a₁ * W) := by
    have hq1 : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q₁)
    have hq2 : (q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q₂)
    have hid_real : (q₂ : ℝ) * (a₂ : ℝ) + (q₁ : ℝ) * (a₁ : ℝ) = 1 := by exact_mod_cast hid
    unfold eMod
    rw [← Complex.exp_add]
    congr 1
    have hmul : 2 * Real.pi * (W : ℝ) / ((q₁ * q₂ : ℕ) : ℝ) =
        2 * Real.pi * ((a₂ * W : ℤ) : ℝ) / (q₁ : ℝ) +
          2 * Real.pi * ((a₁ * W : ℤ) : ℝ) / (q₂ : ℝ) := by
      push_cast
      rw [div_add_div _ _ hq1 hq2, div_eq_div_iff (mul_ne_zero hq1 hq2) (mul_ne_zero hq1 hq2)]
      linear_combination 2 * Real.pi * (W : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) * hid_real.symm
    have hmul_c := congrArg (fun r : ℝ => (r : ℂ) * Complex.I) hmul
    simpa [add_mul] using hmul_c
  have heZ_split (z : ZMod (q₁ * q₂)) :
      eZMod z = eZMod ((a₂ : ZMod q₁) * (crtRing z).1) *
        eZMod ((a₁ : ZMod q₂) * (crtRing z).2) := by
    have hz_cast : z = ((z.val : ℤ) : ZMod (q₁ * q₂)) := by simp
    have h1 : (crtRing z).1 = ((z.val : ℤ) : ZMod q₁) := by
      conv_lhs => rw [hz_cast]
      rw [map_intCast]
      rfl
    have h2 : (crtRing z).2 = ((z.val : ℤ) : ZMod q₂) := by
      conv_lhs => rw [hz_cast]
      rw [map_intCast]
      rfl
    rw [h1, h2, ← Int.cast_mul, ← Int.cast_mul, eZMod_intCast, eZMod_intCast]
    exact he_split (z.val : ℤ)
  unfold kloosterman
  have hrhs_prod :
      (∑ x : (ZMod q₁)ˣ, eZMod (((a₂ * u : ℤ) : ZMod q₁) * (x : ZMod q₁) +
          ((a₂ * v : ℤ) : ZMod q₁) * (↑(x⁻¹) : ZMod q₁))) *
        (∑ y : (ZMod q₂)ˣ, eZMod (((a₁ * u : ℤ) : ZMod q₂) * (y : ZMod q₂) +
          ((a₁ * v : ℤ) : ZMod q₂) * (↑(y⁻¹) : ZMod q₂))) =
      ∑ p : (ZMod q₁)ˣ × (ZMod q₂)ˣ,
        (eZMod (((a₂ * u : ℤ) : ZMod q₁) * (p.1 : ZMod q₁) +
          ((a₂ * v : ℤ) : ZMod q₁) * (↑(p.1⁻¹) : ZMod q₁)) *
        eZMod (((a₁ * u : ℤ) : ZMod q₂) * (p.2 : ZMod q₂) +
          ((a₁ * v : ℤ) : ZMod q₂) * (↑(p.2⁻¹) : ZMod q₂))) := by
    rw [Fintype.sum_prod_type, sum_mul_sum]
  rw [hrhs_prod]
  refine Fintype.sum_equiv crtUnits.toEquiv _ _ fun x => ?_
  rw [heZ_split]
  have hc1 : (crtRing ((u : ZMod (q₁ * q₂)) * (x : ZMod (q₁ * q₂)) +
      (v : ZMod (q₁ * q₂)) * (↑(x⁻¹) : ZMod (q₁ * q₂)))).1 =
      (u : ZMod q₁) * ((crtUnits x).1 : ZMod q₁) +
        (v : ZMod q₁) * (↑((crtUnits x).1⁻¹) : ZMod q₁) := by
    have hx1 : (crtRing (x : ZMod (q₁ * q₂))).1 = ((crtUnits x).1 : ZMod q₁) := rfl
    have hxi1 : (crtRing (↑(x⁻¹) : ZMod (q₁ * q₂))).1 = (↑((crtUnits x).1⁻¹) : ZMod q₁) := by
      have hm := crtUnits.map_inv x
      exact congrArg Units.val (congrArg Prod.fst hm)
    simp [map_add, map_mul, hx1, hxi1]
  have hc2 : (crtRing ((u : ZMod (q₁ * q₂)) * (x : ZMod (q₁ * q₂)) +
      (v : ZMod (q₁ * q₂)) * (↑(x⁻¹) : ZMod (q₁ * q₂)))).2 =
      (u : ZMod q₂) * ((crtUnits x).2 : ZMod q₂) +
        (v : ZMod q₂) * (↑((crtUnits x).2⁻¹) : ZMod q₂) := by
    have hx2 : (crtRing (x : ZMod (q₁ * q₂))).2 = ((crtUnits x).2 : ZMod q₂) := rfl
    have hxi2 : (crtRing (↑(x⁻¹) : ZMod (q₁ * q₂))).2 = (↑((crtUnits x).2⁻¹) : ZMod q₂) := by
      have hm := crtUnits.map_inv x
      exact congrArg Units.val (congrArg Prod.snd hm)
    simp [map_add, map_mul, hx2, hxi2]
  rw [hc1, hc2]
  change eZMod ((a₂ : ZMod q₁) * ((u : ZMod q₁) * ((crtUnits x).1 : ZMod q₁) +
        (v : ZMod q₁) * (↑((crtUnits x).1⁻¹) : ZMod q₁))) *
      eZMod ((a₁ : ZMod q₂) * ((u : ZMod q₂) * ((crtUnits x).2 : ZMod q₂) +
        (v : ZMod q₂) * (↑((crtUnits x).2⁻¹) : ZMod q₂))) =
    eZMod (((a₂ * u : ℤ) : ZMod q₁) * ((crtUnits x).1 : ZMod q₁) +
        ((a₂ * v : ℤ) : ZMod q₁) * (↑((crtUnits x).1⁻¹) : ZMod q₁)) *
      eZMod (((a₁ * u : ℤ) : ZMod q₂) * ((crtUnits x).2 : ZMod q₂) +
        ((a₁ * v : ℤ) : ZMod q₂) * (↑((crtUnits x).2⁻¹) : ZMod q₂))
  congr 2 <;> push_cast <;> ring

private lemma gcd_mul_coprime_int (a u : ℤ) (q : ℕ) (hcop : Int.gcd a q = 1) :
    Nat.gcd (a * u).natAbs q = Nat.gcd u.natAbs q := by
  have hca : Nat.Coprime a.natAbs q := by simpa [Int.gcd] using hcop
  rw [Int.natAbs_mul]
  exact hca.gcd_mul_left_cancel u.natAbs

private lemma gcd3_mul_coprime_int (a u v : ℤ) (q : ℕ) (hcop : Int.gcd a q = 1) :
    Nat.gcd (Nat.gcd (a * u).natAbs (a * v).natAbs) q =
      Nat.gcd (Nat.gcd u.natAbs v.natAbs) q := by
  have hca : Nat.Coprime a.natAbs q := by simpa [Int.gcd] using hcop
  rw [Int.natAbs_mul, Int.natAbs_mul, Nat.gcd_mul_left]
  exact hca.gcd_mul_left_cancel (Nat.gcd u.natAbs v.natAbs)

/-- Sum over `(ZMod q)ˣ` rewritten as a filtered sum over `z : ZMod q` with `IsUnit z`. -/
private lemma sum_units_eq_sum_isUnit {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ x : (ZMod q)ˣ, f (x : ZMod q) =
      ∑ z ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit, f z := by
  symm
  refine sum_bij (fun z hz => IsUnit.unit (mem_filter.mp hz).2) ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro z₁ hz₁ z₂ hz₂ h
    have := congrArg (Units.val : (ZMod q)ˣ → ZMod q) h
    simpa using this
  · intro u _
    exact ⟨(u : ZMod q), mem_filter.mpr ⟨mem_univ _, u.isUnit⟩, by ext; simp⟩
  · intro z hz
    simp

/-- Exact Ramanujan sum bound `‖kloosterman q 0 v‖ ≤ gcd(|v|, q)`. -/
lemma norm_kloosterman_zero_left_le (q : ℕ) [NeZero q] (v : ℤ) :
    ‖kloosterman q 0 v‖ ≤ (Nat.gcd v.natAbs q : ℝ) := by
  -- Prove for all `q ≥ 1` by prime-power coprime induction!
  revert v
  refine Nat.recOnPosPrimePosCoprime
    (motive := fun n => ∀ [NeZero n] (v : ℤ), ‖kloosterman n 0 v‖ ≤ (Nat.gcd v.natAbs n : ℝ))
    ?_ ?_ ?_ ?_ q
  · -- Prime power `p^k` (`k ≥ 1`)
    intro p k hp hk _ v
    rw [kloosterman_comm]
    unfold kloosterman
    simp only [Int.cast_zero, zero_mul, add_zero]
    rw [sum_units_eq_sum_isUnit (fun z => eZMod ((v : ZMod (p ^ k)) * z))]
    have hunit_iff (z : ZMod (p ^ k)) : IsUnit z ↔ ¬ (p ∣ z.val) := by
      have hcast : ((z.val : ℕ) : ZMod (p ^ k)) = z := ZMod.natCast_zmod_val z
      conv_lhs => rw [← hcast]
      rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff hk,
        Nat.coprime_comm, hp.coprime_iff_not_dvd]
    -- Partition `ZMod (p^k)` into units and multiples of `p` (`z.val = p * y`, `0 ≤ y < p^{k-1}`).
    have hsplit : ∑ z : ZMod (p ^ k), eZMod ((v : ZMod (p ^ k)) * z) =
        (∑ z ∈ (Finset.univ : Finset (ZMod (p ^ k))).filter IsUnit,
          eZMod ((v : ZMod (p ^ k)) * z)) +
        ∑ z ∈ (Finset.univ : Finset (ZMod (p ^ k))).filter (fun z => ¬ IsUnit z),
          eZMod ((v : ZMod (p ^ k)) * z) :=
      (sum_filter_add_sum_filter_not _ IsUnit _).symm
    have : NeZero (p ^ (k - 1)) := ⟨(pow_pos hp.pos _).ne'⟩
    have hnonunit :
        ∑ z ∈ (Finset.univ : Finset (ZMod (p ^ k))).filter (fun z => ¬ IsUnit z),
          eZMod ((v : ZMod (p ^ k)) * z) =
        ∑ y : ZMod (p ^ (k - 1)), eZMod ((v : ZMod (p ^ (k - 1))) * y) := by
      symm
      refine sum_bij (fun y _ => ((p * y.val : ℕ) : ZMod (p ^ k))) ?_ ?_ ?_ ?_
      · intro y _
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        rw [hunit_iff, not_not]
        have hlt : p * y.val < p ^ k := by
          have : p ^ k = p * p ^ (k - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
          rw [this]
          exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt y) hp.pos
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        exact dvd_mul_right p y.val
      · intro y₁ _ y₂ _ he
        have hlt₁ : p * y₁.val < p ^ k := by
          have : p ^ k = p * p ^ (k - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
          rw [this]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt y₁) hp.pos
        have hlt₂ : p * y₂.val < p ^ k := by
          have : p ^ k = p * p ^ (k - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
          rw [this]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt y₂) hp.pos
        have hv := congrArg ZMod.val he
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt₁,
          Nat.mod_eq_of_lt hlt₂] at hv
        exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hp.pos hv)
      · intro z hz
        obtain ⟨_, hnu⟩ := mem_filter.mp hz
        rw [hunit_iff, not_not] at hnu
        obtain ⟨m, hm⟩ := hnu
        have hmlt : m < p ^ (k - 1) := by
          have hpk : p ^ k = p * p ^ (k - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
          have hzv := ZMod.val_lt z
          rw [hm, hpk] at hzv
          exact (Nat.mul_lt_mul_left hp.pos).mp hzv
        refine ⟨(m : ZMod (p ^ (k - 1))), mem_univ _, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmlt, ← hm, ZMod.natCast_zmod_val]
      · intro y _
        have hpk : p ^ k = p ^ (k - 1) * p := by
          conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
        have h1 : (v : ZMod (p ^ (k - 1))) * y = ((v * (y.val : ℤ) : ℤ) : ZMod (p ^ (k - 1))) := by
          push_cast; simp
        have h2 : (v : ZMod (p ^ k)) * ((p * y.val : ℕ) : ZMod (p ^ k)) =
            (((p : ℤ) * (v * (y.val : ℤ)) : ℤ) : ZMod (p ^ k)) := by
          push_cast; ring
        rw [h1, h2, eZMod_intCast, eZMod_intCast]
        conv_rhs => rw [hpk]
        exact (eMod_mul_scale (p ^ (k - 1)) p hp.pos (v * (y.val : ℤ))).symm
    have hfull := sum_eZMod_mul (v : ZMod (p ^ k))
    have hsub := sum_eZMod_mul (v : ZMod (p ^ (k - 1)))
    have heq : ∑ z ∈ (Finset.univ : Finset (ZMod (p ^ k))).filter IsUnit,
          eZMod ((v : ZMod (p ^ k)) * z) =
        (if (v : ZMod (p ^ k)) = 0 then ((p ^ k : ℕ) : ℂ) else 0) -
          (if (v : ZMod (p ^ (k - 1))) = 0 then ((p ^ (k - 1) : ℕ) : ℂ) else 0) := by
      rw [hfull, hnonunit, hsub] at hsplit
      linear_combination -hsplit
    rw [heq]
    by_cases hd1 : (v : ZMod (p ^ k)) = 0
    · have hdvd1 : p ^ k ∣ v.natAbs := by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd v (p ^ k)).mp hd1
        exact Int.natCast_dvd.mp this
      have hdvd2 : (v : ZMod (p ^ (k - 1))) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact Int.natCast_dvd.mpr ((pow_dvd_pow p (Nat.sub_le k 1)).trans hdvd1)
      rw [ite_eq_left hd1, ite_eq_left hdvd2]
      have hle : p ^ (k - 1) ≤ p ^ k := Nat.pow_le_pow_right hp.pos (Nat.sub_le k 1)
      have hgcd : Nat.gcd v.natAbs (p ^ k) = p ^ k := Nat.gcd_eq_right hdvd1
      rw [hgcd, ← Nat.cast_sub hle, Complex.norm_natCast]
      exact_mod_cast Nat.sub_le (p ^ k) (p ^ (k - 1))
    · rw [ite_eq_right hd1, zero_sub, norm_neg]
      by_cases hd2 : (v : ZMod (p ^ (k - 1))) = 0
      · rw [ite_eq_left hd2, Complex.norm_natCast]
        have hdvd2 : p ^ (k - 1) ∣ v.natAbs :=
          Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd v (p ^ (k - 1))).mp hd2)
        have hle_gcd : p ^ (k - 1) ≤ Nat.gcd v.natAbs (p ^ k) :=
          Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (pow_pos hp.pos k))
            (Nat.dvd_gcd hdvd2 (pow_dvd_pow p (Nat.sub_le k 1)))
        exact_mod_cast hle_gcd
      · rw [ite_eq_right hd2, norm_zero]
        positivity
  · -- `q = 0`: impossible under `[NeZero 0]`
    intro h0 _
    exact False.elim (h0.out rfl)
  · -- `q = 1`
    intro _ v
    rw [kloosterman_one]
    simp
  · -- Coprime `q₁ * q₂`
    intro q₁ q₂ hq1 hq2 hcop ih1 ih2 _ v
    have : NeZero q₁ := ⟨by omega⟩
    have : NeZero q₂ := ⟨by omega⟩
    obtain ⟨a₁, a₂, hcop2, hcop1, hmul⟩ := kloosterman_mul_coprime hcop 0 v
    rw [mul_zero, mul_zero] at hmul
    rw [hmul, norm_mul]
    calc
      ‖kloosterman q₁ 0 (a₂ * v)‖ * ‖kloosterman q₂ 0 (a₁ * v)‖
          ≤ (Nat.gcd (a₂ * v).natAbs q₁ : ℝ) * (Nat.gcd (a₁ * v).natAbs q₂ : ℝ) :=
        mul_le_mul (ih1 (a₂ * v)) (ih2 (a₁ * v)) (norm_nonneg _) (by positivity)
      _ = (Nat.gcd v.natAbs q₁ : ℝ) * (Nat.gcd v.natAbs q₂ : ℝ) := by
        rw [gcd_mul_coprime_int a₂ v q₁ hcop2, gcd_mul_coprime_int a₁ v q₂ hcop1]
      _ = (Nat.gcd v.natAbs (q₁ * q₂) : ℝ) := by
        rw [← Nat.cast_mul, hcop.gcd_mul]

/-! ## Prime-power Kloosterman sums (`k ≥ 2`) via Hensel stationary phase -/

/-- Square roots of `1` in `ZMod (p ^ m)` have cardinality at most `4` for every prime `p`
and `m ≥ 1` (`≤ 2` for odd `p`, `≤ 4` for `p = 2`). -/
private lemma card_sq_eq_one_prime_pow {p m : ℕ} (hp : p.Prime) [NeZero (p ^ m)] (hm : 1 ≤ m) :
    #((Finset.univ : Finset (ZMod (p ^ m))).filter fun z => z ^ 2 = 1) ≤ 4 := by
  by_cases hp2 : p = 2
  · subst hp2
    rcases lt_trichotomy m 2 with hm1 | rfl | hm3
    · have : m = 1 := by omega
      subst this
      refine (card_le_univ _).trans ?_
      simp
    · refine (card_le_univ _).trans ?_
      simp
    · -- `p = 2, m ≥ 3`: any `z` with `z^2 = 1` lies in `{1, -1, 1 + 2^{m-1}, -1 + 2^{m-1}}`.
      let h : ZMod (2 ^ m) := ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m))
      let S4 : Finset (ZMod (2 ^ m)) := {1, -1, 1 + h, -1 + h}
      refine (card_le_card (t := S4) fun z hz => ?_).trans ?_
      · have hz2 : z ^ 2 = 1 := (mem_filter.mp hz).2
        have hdvd_z : ((2 ^ m : ℕ) : ℤ) ∣ ((z.val : ℤ) - 1) * ((z.val : ℤ) + 1) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [ZMod.natCast_zmod_val]
          linear_combination hz2
        -- `z.val` is odd since `8 ∣ 2^m`.
        have hodd : z.val % 2 = 1 := by
          by_contra heven
          have h0 : z.val % 2 = 0 := by omega
          obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero h0
          have h8 : (8 : ℤ) ∣ ((z.val : ℤ) - 1) * ((z.val : ℤ) + 1) := by
            refine dvd_trans ?_ hdvd_z
            have : 3 ≤ m := hm3
            exact_mod_cast Nat.pow_dvd_pow 2 this
          rw [hr] at h8
          have heq8 : (((2 * r : ℕ) : ℤ) - 1) * (((2 * r : ℕ) : ℤ) + 1) =
              2 * (2 * (r : ℤ) ^ 2) - 1 := by push_cast; ring
          rw [heq8] at h8
          obtain ⟨c, hc⟩ := h8
          omega
        let a : ℕ := (z.val - 1) / 2
        have hzval : z.val = 2 * a + 1 := by dsimp [a]; omega
        have hprod : ((z.val : ℤ) - 1) * ((z.val : ℤ) + 1) = 4 * ((a : ℤ) * ((a : ℤ) + 1)) := by
          rw [hzval]; push_cast; ring
        rw [hprod] at hdvd_z
        have hm_split : ((2 ^ m : ℕ) : ℤ) = 4 * ((2 ^ (m - 2) : ℕ) : ℤ) := by
          have : 2 ^ m = 2 ^ 2 * 2 ^ (m - 2) := by
            rw [← pow_add]; congr 1; omega
          exact_mod_cast this
        rw [hm_split] at hdvd_z
        have hdvd_a : 2 ^ (m - 2) ∣ a * (a + 1) := by
          have h4 := mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0) |>.mp hdvd_z
          exact_mod_cast h4
        have hcop_a : Nat.Coprime a (a + 1) := by simp
        have hcases : 2 ^ (m - 2) ∣ a ∨ 2 ^ (m - 2) ∣ (a + 1) := by
          -- A prime power `2^(m-2)` dividing a product of coprime numbers divides one factor!
          by_cases ha2 : 2 ∣ a
          · left
            have hcop2 : Nat.Coprime (2 ^ (m - 2)) (a + 1) := by
              refine Nat.Coprime.pow_left (m - 2) (Nat.prime_two.coprime_iff_not_dvd.mpr ?_)
              intro hd
              have : 2 ∣ 1 := by
                have := Nat.dvd_sub hd ha2
                simp at this
              omega
            exact hcop2.dvd_of_dvd_mul_right hdvd_a
          · right
            have hcop1 : Nat.Coprime (2 ^ (m - 2)) a :=
              Nat.Coprime.pow_left (m - 2) (Nat.prime_two.coprime_iff_not_dvd.mpr ha2)
            exact hcop1.dvd_of_dvd_mul_left hdvd_a
        simp only [S4, mem_insert, mem_singleton]
        rcases hcases with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hstep : z.val = 2 ^ (m - 1) * q + 1 := by
            rw [hzval, hq]
            have : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := by
              conv_rhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
            calc 2 * (2 ^ (m - 2) * q) + 1 = (2 * 2 ^ (m - 2)) * q + 1 := by ring
              _ = 2 ^ (m - 1) * q + 1 := by rw [this]
          have hq_le : q < 2 := by
            have hlt := ZMod.val_lt z
            rw [hstep, show 2 ^ m = 2 ^ (m - 1) * 2 by
              conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ]] at hlt
            have hp_pos : 0 < 2 ^ (m - 1) := by positivity
            by_contra hge
            have h2 : 2 ≤ q := by omega
            have := Nat.mul_le_mul_left (2 ^ (m - 1)) h2
            omega
          have hz_cast : z = (z.val : ZMod (2 ^ m)) := (ZMod.natCast_zmod_val z).symm
          interval_cases q
          · left
            rw [hz_cast, hstep]; simp
          · right; right; left
            rw [hz_cast, hstep]; dsimp [h]; push_cast; ring
        · have hstep : z.val + 1 = 2 ^ (m - 1) * q := by
            have : z.val + 1 = 2 * (a + 1) := by omega
            rw [this, hq]
            have : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := by
              conv_rhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
            calc 2 * (2 ^ (m - 2) * q) = (2 * 2 ^ (m - 2)) * q := by ring
              _ = 2 ^ (m - 1) * q := by rw [this]
          have hq_pos : 1 ≤ q := by
            by_contra h0
            have : q = 0 := by omega
            rw [this, mul_zero] at hstep; omega
          have hq_le : q ≤ 2 := by
            have hlt := ZMod.val_lt z
            have : 2 ^ (m - 1) * q ≤ 2 ^ m := by omega
            rw [show 2 ^ m = 2 ^ (m - 1) * 2 by
              conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ]] at this
            exact Nat.le_of_mul_le_mul_left this (by positivity : 0 < 2 ^ (m - 1))
          have hz_plus : z + 1 = ((z.val + 1 : ℕ) : ZMod (2 ^ m)) := by
            push_cast; rw [ZMod.natCast_zmod_val]
          interval_cases q
          · right; right; right
            rw [hstep, mul_one] at hz_plus
            dsimp [h]; linear_combination hz_plus
          · right; left
            have h2m : 2 ^ (m - 1) * 2 = 2 ^ m := by
              conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ]
            rw [hstep, h2m, ZMod.natCast_self] at hz_plus
            linear_combination hz_plus
      · refine (card_insert_le _ _).trans (Nat.add_le_add_right
          ((card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) _)) _)
  · -- Odd prime `p ≠ 2`: `R₁ ⊆ {1, -1}` has size at most `2 ≤ 4`.
    let S2 : Finset (ZMod (p ^ m)) := {1, -1}
    refine (card_le_card (t := S2) fun z hz => ?_).trans ?_
    · have hz2 : z ^ 2 = 1 := (mem_filter.mp hz).2
      have hdvd_z : ((p ^ m : ℕ) : ℤ) ∣ ((z.val : ℤ) - 1) * ((z.val : ℤ) + 1) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val]
        linear_combination hz2
      rw [mem_insert, mem_singleton]
      by_cases hp_minus : (p : ℤ) ∣ ((z.val : ℤ) - 1)
      · left
        have hnot_plus : ¬ ((p : ℤ) ∣ ((z.val : ℤ) + 1)) := by
          intro hp_plus
          have h2 : (p : ℤ) ∣ 2 := by
            have := dvd_sub hp_plus hp_minus
            simpa [sub_sub_sub_cancel_left] using this
          have h2' : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
          have := Nat.le_of_dvd (by decide) h2'
          have := hp.two_le
          omega
        have hcop_plus : Nat.Coprime (p ^ m) ((z.val : ℤ) + 1).natAbs := by
          refine Nat.Coprime.pow_left m (hp.coprime_iff_not_dvd.mpr ?_)
          intro hd
          exact hnot_plus (Int.natCast_dvd.mpr hd)
        have hdvd_nat : p ^ m ∣ ((z.val : ℤ) - 1).natAbs * ((z.val : ℤ) + 1).natAbs := by
          rw [← Int.natAbs_mul]
          exact Int.natCast_dvd.mp hdvd_z
        have hd1 : ((p ^ m : ℕ) : ℤ) ∣ ((z.val : ℤ) - 1) :=
          Int.natCast_dvd.mpr (hcop_plus.dvd_of_dvd_mul_right hdvd_nat)
        have hz0 : (((z.val : ℤ) - 1 : ℤ) : ZMod (p ^ m)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd1
        push_cast at hz0
        rw [ZMod.natCast_zmod_val] at hz0
        linear_combination hz0
      · right
        have hcop_minus : Nat.Coprime (p ^ m) ((z.val : ℤ) - 1).natAbs := by
          refine Nat.Coprime.pow_left m (hp.coprime_iff_not_dvd.mpr ?_)
          intro hd
          exact hp_minus (Int.natCast_dvd.mpr hd)
        have hdvd_nat : p ^ m ∣ ((z.val : ℤ) - 1).natAbs * ((z.val : ℤ) + 1).natAbs := by
          rw [← Int.natAbs_mul]
          exact Int.natCast_dvd.mp hdvd_z
        have hd2 : ((p ^ m : ℕ) : ℤ) ∣ ((z.val : ℤ) + 1) :=
          Int.natCast_dvd.mpr (hcop_minus.dvd_of_dvd_mul_left hdvd_nat)
        have hz0 : (((z.val : ℤ) + 1 : ℤ) : ZMod (p ^ m)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd2
        push_cast at hz0
        rw [ZMod.natCast_zmod_val] at hz0
        linear_combination hz0
    · exact (card_insert_le _ _).trans (by norm_num)

/-- At most `4` units `y ∈ (ZMod (p ^ m))ˣ` satisfy `y² = w` for any `w : ZMod (p ^ m)`. -/
private lemma card_units_sq_eq_le_four {p m : ℕ} (hp : p.Prime) [NeZero (p ^ m)] (hm : 1 ≤ m)
    (w : ZMod (p ^ m)) :
    #((Finset.univ : Finset ((ZMod (p ^ m))ˣ)).filter fun (y : (ZMod (p ^ m))ˣ) =>
      (y : ZMod (p ^ m)) ^ 2 = w) ≤ 4 := by
  let S := (Finset.univ : Finset ((ZMod (p ^ m))ˣ)).filter fun (y : (ZMod (p ^ m))ˣ) =>
    (y : ZMod (p ^ m)) ^ 2 = w
  change #S ≤ 4
  rcases S.eq_empty_or_nonempty with hemp | ⟨y₀, hy₀⟩
  · rw [hemp]; simp
  · have hy₀_eq : (y₀ : ZMod (p ^ m)) ^ 2 = w := (mem_filter.mp hy₀).2
    let R₁ := (Finset.univ : Finset (ZMod (p ^ m))).filter fun z => z ^ 2 = 1
    refine (card_le_card_of_injOn (s := S) (t := R₁) (fun y : (ZMod (p ^ m))ˣ =>
      ((y * y₀⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)))
      ?_ ?_).trans (card_sq_eq_one_prime_pow hp hm)
    · intro y hy
      rw [mem_coe] at hy
      have hy_eq : (y : ZMod (p ^ m)) ^ 2 = w := (mem_filter.mp hy).2
      dsimp
      rw [mem_coe, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [mul_pow, hy_eq, ← hy₀_eq, ← mul_pow, Units.mul_inv, one_pow]
    · intro y₁ _ y₂ _ he
      have hu : y₁ * y₀⁻¹ = y₂ * y₀⁻¹ := Units.ext he
      have hmul := congrArg (· * y₀) hu
      simpa [mul_assoc] using hmul

/-- Primitive (`gcd(|u|, |v|, p) = 1`) prime-power Kloosterman bound for `k ≥ 2`. -/
private lemma norm_kloosterman_prime_pow_coprime_le {p k : ℕ} (hp : p.Prime) [NeZero (p ^ k)]
    (hk : 2 ≤ k) {u v : ℤ} (hprim : ¬ (p ∣ u.natAbs ∧ p ∣ v.natAbs)) :
    ‖kloosterman (p ^ k) u v‖ ≤ 4 * ((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
  -- WLOG `¬ (p ∣ u.natAbs)` by `kloosterman_comm`!
  suffices hwlog : ∀ u' v' : ℤ, ¬ (p ∣ u'.natAbs) →
      ‖kloosterman (p ^ k) u' v'‖ ≤ 4 * ((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) by
    by_cases hpu : p ∣ u.natAbs
    · have hpv : ¬ (p ∣ v.natAbs) := fun hpv => hprim ⟨hpu, hpv⟩
      rw [kloosterman_comm]
      exact hwlog v u hpv
    · exact hwlog u v hpu
  intro u' v' hpu
  let m : ℕ := k / 2
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hkm_ge : m ≤ k - m := by dsimp [m]; omega
  have h2km : k ≤ 2 * (k - m) := by dsimp [m]; omega
  have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
  have : NeZero (p ^ (k - m)) := ⟨(pow_pos hp.pos (k - m)).ne'⟩
  -- Parametrize `x ∈ (ZMod (p^k))ˣ` by `(y, t) ∈ (ZMod (p^(k-m)))ˣ × ZMod (p^m)` via
  -- `raw(y, t) = y.val.val * (1 + p^(k-m) * t.val)`.
  let raw : (ZMod (p ^ (k - m)))ˣ × ZMod (p ^ m) → ℕ :=
    fun yt => (yt.1 : ZMod (p ^ (k - m))).val * (1 + p ^ (k - m) * yt.2.val)
  have hraw_cop (yt : (ZMod (p ^ (k - m)))ˣ × ZMod (p ^ m)) :
      Nat.Coprime (raw yt) (p ^ k) := by
    refine Nat.Coprime.pow_right k (Nat.Coprime.mul_left ?_ ?_)
    · have hcop_km : Nat.Coprime (yt.1 : ZMod (p ^ (k - m))).val (p ^ (k - m)) := by
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
        exact yt.1.isUnit
      exact (Nat.coprime_pow_right_iff (by omega : 0 < k - m) _ _).mp hcop_km
    · rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd
      have hd2 : p ∣ p ^ (k - m) * yt.2.val :=
        dvd_mul_of_dvd_left (dvd_pow_self p (by omega : k - m ≠ 0)) _
      have : p ∣ 1 := by simpa using Nat.dvd_sub hd hd2
      exact hp.not_dvd_one this
  let φ_map : (ZMod (p ^ (k - m)))ˣ × ZMod (p ^ m) → (ZMod (p ^ k))ˣ :=
    fun yt => ZMod.unitOfCoprime (raw yt) (hraw_cop yt)
  have hφ_inj : Function.Injective φ_map := by
    intro yt₁ yt₂ he
    have hval_eq : ((raw yt₁ : ℕ) : ZMod (p ^ k)) = ((raw yt₂ : ℕ) : ZMod (p ^ k)) := by
      simpa [φ_map] using congrArg (Units.val : (ZMod (p ^ k))ˣ → ZMod (p ^ k)) he
    have hdvd_k : ((p ^ k : ℕ) : ℤ) ∣ ((raw yt₁ : ℤ) - (raw yt₂ : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr hval_eq
    have hdvd_km : ((p ^ (k - m) : ℕ) : ℤ) ∣ ((raw yt₁ : ℤ) - (raw yt₂ : ℤ)) :=
      dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (Nat.sub_le k m)) hdvd_k
    have hy_mod : (((yt₁.1 : ZMod (p ^ (k - m))).val : ℕ) : ZMod (p ^ (k - m))) =
        (((yt₂.1 : ZMod (p ^ (k - m))).val : ℕ) : ZMod (p ^ (k - m))) := by
      have hz0 : (((raw yt₁ : ℤ) - (raw yt₂ : ℤ) : ℤ) : ZMod (p ^ (k - m))) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_km
      have hz1 : ((raw yt₁ : ℕ) : ZMod (p ^ (k - m))) - ((raw yt₂ : ℕ) : ZMod (p ^ (k - m))) = 0 := by
        simpa using hz0
      dsimp [raw] at hz1
      push_cast at hz1
      have hp0 : ((p : ZMod (p ^ (k - m)))) ^ (k - m) = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [hp0] at hz1
      simpa using sub_eq_zero.mp hz1
    have hy_eq : yt₁.1 = yt₂.1 := by
      apply Units.ext
      simpa [ZMod.natCast_zmod_val] using hy_mod
    rcases yt₁ with ⟨y₁, t₁⟩
    rcases yt₂ with ⟨y₂, t₂⟩
    dsimp at hy_eq
    subst hy_eq
    have hdiff : ((raw (y₁, t₁) : ℤ) - (raw (y₁, t₂) : ℤ)) =
        ((p ^ (k - m) : ℕ) : ℤ) * (((y₁ : ZMod (p ^ (k - m))).val : ℤ) *
          ((t₁.val : ℤ) - (t₂.val : ℤ))) := by
      change ((((y₁ : ZMod (p ^ (k - m))).val * (1 + p ^ (k - m) * t₁.val) : ℕ) : ℤ) -
          (((y₁ : ZMod (p ^ (k - m))).val * (1 + p ^ (k - m) * t₂.val) : ℕ) : ℤ)) = _
      push_cast; ring
    rw [hdiff] at hdvd_k
    have hpk_split : ((p ^ k : ℕ) : ℤ) = ((p ^ (k - m) : ℕ) : ℤ) * ((p ^ m : ℕ) : ℤ) := by
      have : p ^ k = p ^ (k - m) * p ^ m := by rw [← pow_add]; congr 1; omega
      exact_mod_cast this
    rw [hpk_split] at hdvd_k
    have hdvd_m : ((p ^ m : ℕ) : ℤ) ∣
        ((y₁ : ZMod (p ^ (k - m))).val : ℤ) * ((t₁.val : ℤ) - (t₂.val : ℤ)) :=
      (mul_dvd_mul_iff_left (by exact_mod_cast (pow_pos hp.pos (k - m)).ne' : ((p ^ (k - m) : ℕ) : ℤ) ≠ 0)).mp hdvd_k
    have hcop_y_pm : Nat.Coprime (p ^ m) (y₁ : ZMod (p ^ (k - m))).val := by
      have hcop_km : Nat.Coprime (y₁ : ZMod (p ^ (k - m))).val (p ^ (k - m)) := by
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
        exact y₁.isUnit
      exact Nat.Coprime.pow_left m
        ((Nat.coprime_pow_right_iff (by omega : 0 < k - m) _ _).mp hcop_km).symm
    have hdvd_t_nat : p ^ m ∣ ((t₁.val : ℤ) - (t₂.val : ℤ)).natAbs := by
      refine hcop_y_pm.dvd_of_dvd_mul_left ?_
      have := Int.natCast_dvd.mp hdvd_m
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
    have ht_zero : (((t₁.val : ℤ) - (t₂.val : ℤ) : ℤ) : ZMod (p ^ m)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hdvd_t_nat)
    push_cast at ht_zero
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at ht_zero
    exact Prod.ext rfl (sub_eq_zero.mp ht_zero)
  have hcard_eq : Fintype.card ((ZMod (p ^ (k - m)))ˣ × ZMod (p ^ m)) =
      Fintype.card ((ZMod (p ^ k))ˣ) := by
    rw [Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient, ZMod.card,
      Nat.totient_prime_pow hp (by omega : 0 < k - m), Nat.totient_prime_pow hp (by omega : 0 < k)]
    have h1 : p ^ (k - m - 1) * (p - 1) * p ^ m = (p ^ (k - m - 1) * p ^ m) * (p - 1) := by ring
    rw [h1, ← pow_add, show k - m - 1 + m = k - 1 by omega]
  have hφ_bij : Function.Bijective φ_map :=
    (Fintype.bijective_iff_injective_and_card φ_map).mpr ⟨hφ_inj, hcard_eq⟩
  let φ_equiv : (ZMod (p ^ (k - m)))ˣ × ZMod (p ^ m) ≃ (ZMod (p ^ k))ˣ :=
    Equiv.ofBijective φ_map hφ_bij
  -- Rewrite `kloosterman (p^k) u' v'` via `φ_equiv`.
  unfold kloosterman
  rw [← Fintype.sum_equiv φ_equiv _
    (fun x => eZMod ((u' : ZMod (p ^ k)) * (x : ZMod (p ^ k)) +
      (v' : ZMod (p ^ k)) * (↑(x⁻¹) : ZMod (p ^ k)))) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  -- Lift each `y : (ZMod (p^(k-m)))ˣ` to `yLift y : (ZMod (p^k))ˣ`.
  let yLift (y : (ZMod (p ^ (k - m)))ˣ) : (ZMod (p ^ k))ˣ :=
    φ_map (y, 0)
  have h_inv_formula (y : (ZMod (p ^ (k - m)))ˣ) (t : ZMod (p ^ m)) :
      (↑((φ_equiv (y, t))⁻¹) : ZMod (p ^ k)) =
        (↑((yLift y)⁻¹) : ZMod (p ^ k)) *
          (1 - ((p ^ (k - m) : ℕ) : ZMod (p ^ k)) * (t.val : ZMod (p ^ k))) := by
    have hmul_one : ((φ_equiv (y, t) : ZMod (p ^ k))) *
        ((↑((yLift y)⁻¹) : ZMod (p ^ k)) *
          (1 - ((p ^ (k - m) : ℕ) : ZMod (p ^ k)) * (t.val : ZMod (p ^ k)))) = 1 := by
      have hφ_coe : (φ_equiv (y, t) : ZMod (p ^ k)) =
          (yLift y : ZMod (p ^ k)) *
            (1 + ((p ^ (k - m) : ℕ) : ZMod (p ^ k)) * (t.val : ZMod (p ^ k))) := by
        change ((raw (y, t) : ℕ) : ZMod (p ^ k)) =
          ((raw (y, 0) : ℕ) : ZMod (p ^ k)) * _
        dsimp [raw]
        push_cast
        simp
      rw [hφ_coe]
      have hy_cancel : (yLift y : ZMod (p ^ k)) * (↑((yLift y)⁻¹) : ZMod (p ^ k)) = 1 := by
        exact_mod_cast Units.mul_inv (yLift y)
      have hsq_zero : (((p ^ (k - m) : ℕ) : ZMod (p ^ k))) ^ 2 = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
        rw [← pow_mul, mul_comm]
        exact Nat.pow_dvd_pow p h2km
      calc
        (yLift y : ZMod (p ^ k)) *
            (1 + ((p ^ (k - m) : ℕ) : ZMod (p ^ k)) * (t.val : ZMod (p ^ k))) *
          ((↑((yLift y)⁻¹) : ZMod (p ^ k)) *
            (1 - ((p ^ (k - m) : ℕ) : ZMod (p ^ k)) * (t.val : ZMod (p ^ k))))
            = ((yLift y : ZMod (p ^ k)) * (↑((yLift y)⁻¹) : ZMod (p ^ k))) *
                (1 - (((p ^ (k - m) : ℕ) : ZMod (p ^ k))) ^ 2 * (t.val : ZMod (p ^ k)) ^ 2) := by
              ring
        _ = 1 := by rw [hy_cancel, hsq_zero]; ring
    calc
      (↑((φ_equiv (y, t))⁻¹) : ZMod (p ^ k))
          = (↑((φ_equiv (y, t))⁻¹) : ZMod (p ^ k)) * 1 := (mul_one _).symm
      _ = (↑((φ_equiv (y, t))⁻¹) : ZMod (p ^ k)) *
            (((φ_equiv (y, t) : ZMod (p ^ k))) *
              ((↑((yLift y)⁻¹) : ZMod (p ^ k)) *
                (1 - ((p ^ (k - m) : ℕ) : ZMod (p ^ k)) * (t.val : ZMod (p ^ k))))) := by
            rw [hmul_one]
      _ = ((↑((φ_equiv (y, t))⁻¹) : ZMod (p ^ k)) * (φ_equiv (y, t) : ZMod (p ^ k))) *
            ((↑((yLift y)⁻¹) : ZMod (p ^ k)) *
              (1 - ((p ^ (k - m) : ℕ) : ZMod (p ^ k)) * (t.val : ZMod (p ^ k)))) := by
            ring
      _ = _ := by
            have hc : (↑((φ_equiv (y, t))⁻¹) : ZMod (p ^ k)) * (φ_equiv (y, t) : ZMod (p ^ k)) = 1 := by
              exact_mod_cast Units.inv_mul (φ_equiv (y, t))
            rw [hc, one_mul]
  -- Evaluate the inner sum over `t : ZMod (p^m)` for each `y`.
  have h_inner (y : (ZMod (p ^ (k - m)))ˣ) :
      ‖∑ t : ZMod (p ^ m),
        eZMod ((u' : ZMod (p ^ k)) * (φ_equiv (y, t) : ZMod (p ^ k)) +
          (v' : ZMod (p ^ k)) * (↑((φ_equiv (y, t))⁻¹) : ZMod (p ^ k)))‖ =
      if (u' : ZMod (p ^ m)) * ((y : ZMod (p ^ (k - m))).val : ZMod (p ^ m)) ^ 2 =
          (v' : ZMod (p ^ m)) then (p ^ m : ℝ) else 0 := by
    let yk : ZMod (p ^ k) := (yLift y : ZMod (p ^ k))
    let yki : ZMod (p ^ k) := (↑((yLift y)⁻¹) : ZMod (p ^ k))
    let δ_int : ℤ := u' * ((y : ZMod (p ^ (k - m))).val : ℤ) - v' * (yki.val : ℤ)
    have hterm (t : ZMod (p ^ m)) :
        eZMod ((u' : ZMod (p ^ k)) * (φ_equiv (y, t) : ZMod (p ^ k)) +
          (v' : ZMod (p ^ k)) * (↑((φ_equiv (y, t))⁻¹) : ZMod (p ^ k))) =
        eZMod ((u' : ZMod (p ^ k)) * yk + (v' : ZMod (p ^ k)) * yki) *
          eZMod ((δ_int : ZMod (p ^ m)) * t) := by
      rw [h_inv_formula]
      have hφ_coe : (φ_equiv (y, t) : ZMod (p ^ k)) =
          yk * (1 + ((p ^ (k - m) : ℕ) : ZMod (p ^ k)) * (t.val : ZMod (p ^ k))) := by
        change ((raw (y, t) : ℕ) : ZMod (p ^ k)) = ((raw (y, 0) : ℕ) : ZMod (p ^ k)) * _
        dsimp [raw]; push_cast; simp
      rw [hφ_coe]
      have hlin : (u' : ZMod (p ^ k)) *
            (yk * (1 + ((p ^ (k - m) : ℕ) : ZMod (p ^ k)) * (t.val : ZMod (p ^ k)))) +
          (v' : ZMod (p ^ k)) *
            (yki * (1 - ((p ^ (k - m) : ℕ) : ZMod (p ^ k)) * (t.val : ZMod (p ^ k)))) =
          ((u' : ZMod (p ^ k)) * yk + (v' : ZMod (p ^ k)) * yki) +
            ((p ^ (k - m) : ℕ) : ZMod (p ^ k)) *
              ((u' : ZMod (p ^ k)) * yk - (v' : ZMod (p ^ k)) * yki) * (t.val : ZMod (p ^ k)) := by
        ring
      rw [hlin, eZMod_add]
      congr 1
      have hyk_eq : yk = (((y : ZMod (p ^ (k - m))).val : ℤ) : ZMod (p ^ k)) := by
        change ((raw (y, 0) : ℕ) : ZMod (p ^ k)) = _
        dsimp [raw]; simp
      have hyki_eq : yki = ((yki.val : ℤ) : ZMod (p ^ k)) := by simp
      have hcast_k : ((p ^ (k - m) : ℕ) : ZMod (p ^ k)) *
            ((u' : ZMod (p ^ k)) * yk - (v' : ZMod (p ^ k)) * yki) * (t.val : ZMod (p ^ k)) =
          ((((p ^ (k - m) : ℕ) : ℤ) * (δ_int * (t.val : ℤ)) : ℤ) : ZMod (p ^ k)) := by
        conv_lhs => rw [hyk_eq, hyki_eq]
        dsimp [δ_int]; push_cast; ring
      have hcast_m : (δ_int : ZMod (p ^ m)) * t =
          ((δ_int * (t.val : ℤ) : ℤ) : ZMod (p ^ m)) := by
        push_cast; simp
      rw [hcast_k, hcast_m, eZMod_intCast, eZMod_intCast]
      have hpk_eq : p ^ k = p ^ m * p ^ (k - m) := by rw [← pow_add]; congr 1; omega
      conv_lhs => rw [hpk_eq]
      exact eMod_mul_scale (p ^ m) (p ^ (k - m)) (pow_pos hp.pos _) (δ_int * (t.val : ℤ))
    simp_rw [hterm, ← mul_sum, norm_mul, norm_eZMod, one_mul, sum_eZMod_mul]
    -- Show `(δ_int : ZMod (p^m)) = 0 ↔ u' * y^2 = v' (mod p^m)`.
    have hy_inv_m : (((y : ZMod (p ^ (k - m))).val : ZMod (p ^ m))) *
        ((yki.val : ZMod (p ^ m))) = 1 := by
      have h1 : yk * yki = 1 := by exact_mod_cast Units.mul_inv (yLift y)
      have hdvd : ((p ^ k : ℕ) : ℤ) ∣
          (((y : ZMod (p ^ (k - m))).val : ℤ) * (yki.val : ℤ) - 1) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hyk_eq : yk = (((y : ZMod (p ^ (k - m))).val : ℕ) : ZMod (p ^ k)) := by
          change ((raw (y, 0) : ℕ) : ZMod (p ^ k)) = _; dsimp [raw]; simp
        push_cast
        rw [← hyk_eq, ZMod.natCast_zmod_val, h1, sub_self]
      have hz0 : (((((y : ZMod (p ^ (k - m))).val : ℤ) * (yki.val : ℤ) - 1 : ℤ)) : ZMod (p ^ m)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
          (dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (by omega : m ≤ k)) hdvd)
      push_cast at hz0
      exact sub_eq_zero.mp hz0
    have hiff : (δ_int : ZMod (p ^ m)) = 0 ↔
        (u' : ZMod (p ^ m)) * ((y : ZMod (p ^ (k - m))).val : ZMod (p ^ m)) ^ 2 =
          (v' : ZMod (p ^ m)) := by
      have hδ_cast : (δ_int : ZMod (p ^ m)) =
          (u' : ZMod (p ^ m)) * ((y : ZMod (p ^ (k - m))).val : ZMod (p ^ m)) -
            (v' : ZMod (p ^ m)) * (yki.val : ZMod (p ^ m)) := by
        dsimp [δ_int]; push_cast; rfl
      rw [hδ_cast]
      constructor
      · intro h0
        have hmul := congrArg (· * ((y : ZMod (p ^ (k - m))).val : ZMod (p ^ m))) (sub_eq_zero.mp h0)
        calc
          (u' : ZMod (p ^ m)) * ((y : ZMod (p ^ (k - m))).val : ZMod (p ^ m)) ^ 2
              = ((u' : ZMod (p ^ m)) * ((y : ZMod (p ^ (k - m))).val : ZMod (p ^ m))) *
                  ((y : ZMod (p ^ (k - m))).val : ZMod (p ^ m)) := by ring
          _ = ((v' : ZMod (p ^ m)) * (yki.val : ZMod (p ^ m))) *
                ((y : ZMod (p ^ (k - m))).val : ZMod (p ^ m)) := hmul
          _ = (v' : ZMod (p ^ m)) *
                (((y : ZMod (p ^ (k - m))).val : ZMod (p ^ m)) * (yki.val : ZMod (p ^ m))) := by ring
          _ = (v' : ZMod (p ^ m)) := by rw [hy_inv_m, mul_one]
      · intro heq
        have hmul := congrArg (· * (yki.val : ZMod (p ^ m))) heq
        have hlhs : (u' : ZMod (p ^ m)) * ((y : ZMod (p ^ (k - m))).val : ZMod (p ^ m)) ^ 2 *
            (yki.val : ZMod (p ^ m)) =
            (u' : ZMod (p ^ m)) * ((y : ZMod (p ^ (k - m))).val : ZMod (p ^ m)) *
              (((y : ZMod (p ^ (k - m))).val : ZMod (p ^ m)) * (yki.val : ZMod (p ^ m))) := by ring
        rw [hlhs, hy_inv_m, mul_one] at hmul
        exact sub_eq_zero.mpr hmul
    by_cases hc : (δ_int : ZMod (p ^ m)) = 0
    · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
      have : (((p ^ m : ℕ) : ℂ)) = ((p ^ m : ℕ) : ℂ) := rfl
      rw [show (↑(p ^ m) : ℂ) = ((p ^ m : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
      push_cast; rfl
    · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc), norm_zero]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [h_inner]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  -- Count `y ∈ (ZMod (p^(k-m)))ˣ` whose reduction mod `p^m` satisfies `u' * y_m^2 = v'`.
  have hu_unit : IsUnit (u' : ZMod (p ^ m)) := by
    have hcop_u : Nat.Coprime u'.natAbs (p ^ m) :=
      Nat.Coprime.pow_right m ((hp.coprime_iff_not_dvd.mpr hpu).symm)
    have hunit_nat : IsUnit ((u'.natAbs : ℕ) : ZMod (p ^ m)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr hcop_u
    have hunit_int : IsUnit ((u'.natAbs : ℤ) : ZMod (p ^ m)) := by simpa using hunit_nat
    rcases Int.natAbs_eq u' with he | he
    · rwa [he]
    · rw [he, Int.cast_neg]; exact hunit_int.neg
  let uUnit : (ZMod (p ^ m))ˣ := hu_unit.unit
  let wTarget : ZMod (p ^ m) := (↑(uUnit⁻¹) : ZMod (p ^ m)) * (v' : ZMod (p ^ m))
  let redUnit (y : (ZMod (p ^ (k - m)))ˣ) : (ZMod (p ^ m))ˣ :=
    ZMod.unitOfCoprime (y : ZMod (p ^ (k - m))).val <| by
      have hcop_km : Nat.Coprime (y : ZMod (p ^ (k - m))).val (p ^ (k - m)) := by
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
        exact y.isUnit
      exact Nat.Coprime.pow_right m
        ((Nat.coprime_pow_right_iff (by omega : 0 < k - m) _ _).mp hcop_km)
  let Good := (Finset.univ : Finset ((ZMod (p ^ (k - m)))ˣ)).filter
    fun (y : (ZMod (p ^ (k - m)))ˣ) =>
      (u' : ZMod (p ^ m)) * ((y : ZMod (p ^ (k - m))).val : ZMod (p ^ m)) ^ 2 = (v' : ZMod (p ^ m))
  let Base := (Finset.univ : Finset ((ZMod (p ^ m))ˣ)).filter fun (z : (ZMod (p ^ m))ˣ) =>
    (z : ZMod (p ^ m)) ^ 2 = wTarget
  have hGood_card : #Good ≤ 4 * p ^ (k - 2 * m) := by
    have himg_sub : Good.image redUnit ⊆ Base := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      have heq := (mem_filter.mp hy).2
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have hred_coe : (redUnit y : ZMod (p ^ m)) = ((y : ZMod (p ^ (k - m))).val : ZMod (p ^ m)) := by
        simp [redUnit]
      rw [hred_coe]
      dsimp [wTarget]
      have hu_coe : (uUnit : ZMod (p ^ m)) = (u' : ZMod (p ^ m)) := IsUnit.unit_spec hu_unit
      rw [← heq, ← hu_coe, ← mul_assoc]
      have hcancel : (↑(uUnit⁻¹) : ZMod (p ^ m)) * (uUnit : ZMod (p ^ m)) = 1 := by
        exact_mod_cast Units.inv_mul uUnit
      rw [hcancel, one_mul]
    have hfib_le (z : (ZMod (p ^ m))ˣ) (_ : z ∈ Good.image redUnit) :
        #(Good.filter fun y => redUnit y = z) ≤ p ^ (k - 2 * m) := by
      -- Every `y` with `redUnit y = z` has `y.val = z.val + p^m * j` with `j < p^(k - 2*m)`.
      refine (card_le_card_of_injOn (t := Finset.range (p ^ (k - 2 * m)))
        (fun (y : (ZMod (p ^ (k - m)))ˣ) => (y : ZMod (p ^ (k - m))).val / p ^ m) ?_ ?_).trans
        (le_of_eq (card_range _))
      · intro y _
        dsimp
        rw [mem_coe, mem_range]
        have hlt := ZMod.val_lt (y : ZMod (p ^ (k - m)))
        have hpow : p ^ (k - m) = p ^ m * p ^ (k - 2 * m) := by
          rw [← pow_add]; congr 1; omega
        exact Nat.div_lt_of_lt_mul (hlt.trans_eq hpow)
      · intro y₁ hy₁ y₂ hy₂ hdiv
        rw [mem_coe] at hy₁ hy₂
        dsimp at hdiv
        have hr1 : redUnit y₁ = z := (mem_filter.mp hy₁).2
        have hr2 : redUnit y₂ = z := (mem_filter.mp hy₂).2
        have hmod1 : (y₁ : ZMod (p ^ (k - m))).val % p ^ m = (z : ZMod (p ^ m)).val := by
          have := congrArg (fun u : (ZMod (p ^ m))ˣ => (u : ZMod (p ^ m)).val) hr1
          simp only [redUnit, ZMod.coe_unitOfCoprime, ZMod.val_natCast] at this
          exact this
        have hmod2 : (y₂ : ZMod (p ^ (k - m))).val % p ^ m = (z : ZMod (p ^ m)).val := by
          have := congrArg (fun u : (ZMod (p ^ m))ˣ => (u : ZMod (p ^ m)).val) hr2
          simp only [redUnit, ZMod.coe_unitOfCoprime, ZMod.val_natCast] at this
          exact this
        apply Units.ext
        apply ZMod.val_injective
        rw [← Nat.mod_add_div (y₁ : ZMod (p ^ (k - m))).val (p ^ m),
          ← Nat.mod_add_div (y₂ : ZMod (p ^ (k - m))).val (p ^ m),
          hmod1, hmod2, hdiv]
    calc
      #Good ≤ p ^ (k - 2 * m) * #(Good.image redUnit) :=
        card_le_mul_card_image Good (p ^ (k - 2 * m)) hfib_le
      _ = #(Good.image redUnit) * p ^ (k - 2 * m) := Nat.mul_comm _ _
      _ ≤ #Base * p ^ (k - 2 * m) := Nat.mul_le_mul_right _ (card_le_card himg_sub)
      _ ≤ 4 * p ^ (k - 2 * m) := Nat.mul_le_mul_right _ (card_units_sq_eq_le_four hp hm1 wTarget)
  calc
    (#Good : ℝ) * (p : ℝ) ^ m
        ≤ ((4 * p ^ (k - 2 * m) : ℕ) : ℝ) * ((p ^ m : ℕ) : ℝ) := by
          push_cast
          gcongr
          exact_mod_cast hGood_card
    _ = 4 * ((p ^ (k - m) : ℕ) : ℝ) := by
          have : p ^ (k - 2 * m) * p ^ m = p ^ (k - m) := by rw [← pow_add]; congr 1; omega
          rw [← this]; push_cast; ring
    _ ≤ 4 * ((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
          gcongr
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
          have hexp : ((k - m : ℕ) : ℝ) ≤ (3 / 4 : ℝ) * (k : ℝ) := by
            have hnat : 4 * (k - m) ≤ 3 * k := by dsimp [m]; omega
            have hreal : (4 : ℝ) * ((k - m : ℕ) : ℝ) ≤ (3 : ℝ) * (k : ℝ) := by exact_mod_cast hnat
            linarith
          calc
            ((p ^ (k - m) : ℕ) : ℝ) = (p : ℝ) ^ ((k - m : ℕ) : ℝ) := by
              rw [Nat.cast_pow, Real.rpow_natCast]
            _ ≤ (p : ℝ) ^ ((3 / 4 : ℝ) * (k : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hp1 hexp
            _ = ((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
              rw [mul_comm, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast, Nat.cast_pow]

/-! ## Prime Kloosterman sums (`k = 1`) via `𝔽_{p²}` quadratic-extension fourth moments -/

section QuadraticExtension

/-- Quadratic extension `𝔽_{p²} = 𝔽_p[√g]` represented on `ZMod p × ZMod p`. -/
structure Fp2 (p : ℕ) (g : ZMod p) where
  re : ZMod p
  im : ZMod p
  deriving DecidableEq

namespace Fp2

variable {p : ℕ} {g : ZMod p}

@[ext]
lemma ext {x y : Fp2 p g} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; congr

/-- Equivalence with `ZMod p × ZMod p` for `Fintype`. -/
def equivProd (p : ℕ) (g : ZMod p) : Fp2 p g ≃ ZMod p × ZMod p where
  toFun x := (x.re, x.im)
  invFun z := ⟨z.1, z.2⟩
  left_inv x := by cases x; rfl
  right_inv z := by cases z; rfl

instance [NeZero p] : Fintype (Fp2 p g) :=
  Fintype.ofEquiv (ZMod p × ZMod p) (equivProd p g).symm

lemma card_fp2 [NeZero p] : Fintype.card (Fp2 p g) = p ^ 2 := by
  rw [Fintype.card_congr (equivProd p g), Fintype.card_prod, ZMod.card, sq]

instance : Zero (Fp2 p g) := ⟨⟨0, 0⟩⟩
instance : One (Fp2 p g) := ⟨⟨1, 0⟩⟩
instance : Add (Fp2 p g) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg (Fp2 p g) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub (Fp2 p g) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul (Fp2 p g) := ⟨fun x y => ⟨x.re * y.re + g * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

@[simp] lemma zero_re : (0 : Fp2 p g).re = 0 := rfl
@[simp] lemma zero_im : (0 : Fp2 p g).im = 0 := rfl
@[simp] lemma one_re : (1 : Fp2 p g).re = 1 := rfl
@[simp] lemma one_im : (1 : Fp2 p g).im = 0 := rfl
@[simp] lemma add_re (x y : Fp2 p g) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : Fp2 p g) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : Fp2 p g) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : Fp2 p g) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : Fp2 p g) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : Fp2 p g) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : Fp2 p g) : (x * y).re = x.re * y.re + g * x.im * y.im := rfl
@[simp] lemma mul_im (x y : Fp2 p g) : (x * y).im = x.re * y.im + x.im * y.re := rfl

instance : CommRing (Fp2 p g) where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp <;> ring
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  mul := (· * ·)
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

/-- Norm `x₀² - g x₁² : ZMod p` of `x ∈ Fp2 p g`. -/
def norm (x : Fp2 p g) : ZMod p := x.re ^ 2 - g * x.im ^ 2

/-- Trace `2 x₀ : ZMod p` of `x ∈ Fp2 p g`. -/
def trace (x : Fp2 p g) : ZMod p := 2 * x.re

lemma trace_add (x y : Fp2 p g) : trace (x + y) = trace x + trace y := by
  simp only [trace, add_re]; ring

lemma trace_neg (x : Fp2 p g) : trace (-x) = -trace x := by
  simp only [trace, neg_re]; ring

/-- Multiplicative inverse on `Fp2 p g` when `g` is a non-square in `ZMod p`. -/
def inv [Fact p.Prime] (x : Fp2 p g) : Fp2 p g :=
  ⟨(norm x)⁻¹ * x.re, -(norm x)⁻¹ * x.im⟩

lemma norm_eq_zero_iff [Fact p.Prime] (hg : ∀ z : ZMod p, z ^ 2 ≠ g) (x : Fp2 p g) :
    norm x = 0 ↔ x = 0 := by
  constructor
  · intro hn
    by_cases him : x.im = 0
    · have hre2 : x.re ^ 2 = 0 := by simpa [norm, him] using hn
      exact ext (sq_eq_zero_iff.mp hre2) him
    · exfalso
      have hsq : (x.re * x.im⁻¹) ^ 2 = g := by
        have h1 : x.re ^ 2 = g * x.im ^ 2 := sub_eq_zero.mp hn
        rw [mul_pow, h1, mul_assoc, ← mul_pow, mul_inv_cancel₀ him, one_pow, mul_one]
      exact hg (x.re * x.im⁻¹) hsq
  · rintro rfl
    simp [norm]

lemma mul_inv_self_fp2 [Fact p.Prime] (hg : ∀ z : ZMod p, z ^ 2 ≠ g) {x : Fp2 p g}
    (hx : x ≠ 0) : x * inv x = 1 := by
  have hn : norm x ≠ 0 := mt (norm_eq_zero_iff hg x).mp hx
  ext
  · simp only [mul_re, inv, one_re]
    have h1 : x.re * ((norm x)⁻¹ * x.re) + g * x.im * (-(norm x)⁻¹ * x.im) =
        (norm x)⁻¹ * norm x := by
      unfold norm; ring
    rw [h1, inv_mul_cancel₀ hn]
  · simp only [mul_im, inv, one_im]
    ring

lemma inv_zero_fp2 [Fact p.Prime] : inv (0 : Fp2 p g) = 0 := by
  ext <;> simp [inv, norm]

/-- `Fp2 p g` is a field whenever `p` is prime and `g` is a quadratic nonresidue mod `p`. -/
@[instance_reducible]
def fieldOfNonSquare [Fact p.Prime] (hg : ∀ z : ZMod p, z ^ 2 ≠ g) : Field (Fp2 p g) where
  __ := (inferInstance : CommRing (Fp2 p g))
  inv := inv
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Fp2.re h)⟩
  mul_inv_cancel _ hx := mul_inv_self_fp2 hg hx
  inv_zero := inv_zero_fp2
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

instance [Fact p.Prime] [Fact (∀ z : ZMod p, z ^ 2 ≠ g)] : Field (Fp2 p g) :=
  fieldOfNonSquare Fact.out

/-- Orthogonality of `y ↦ eZMod (trace (y * Δ))` over `Fp2 p g` for odd prime `p`. -/
lemma sum_eZMod_trace_mul [Fact p.Prime] (hp2 : p ≠ 2) (hg : ∀ z : ZMod p, z ^ 2 ≠ g)
    (Δ : Fp2 p g) :
    ∑ y : Fp2 p g, eZMod (trace (y * Δ)) = if Δ = 0 then ((p ^ 2 : ℕ) : ℂ) else 0 := by
  by_cases hΔ : Δ = 0
  · subst hΔ
    simp [trace, card_fp2]
  · rw [ite_eq_right hΔ]
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h20
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
      have := Nat.le_of_dvd (by decide) hdvd
      have := (Fact.out : p.Prime).two_le
      omega
    -- Pick `y₀ = inv Δ`: then `trace (y₀ * Δ) = trace 1 = 2 ≠ 0`!
    let y₀ : Fp2 p g := inv Δ
    have htr_ne : trace (y₀ * Δ) ≠ 0 := by
      have hm : y₀ * Δ = 1 := by
        dsimp [y₀]; rw [mul_comm]; exact mul_inv_self_fp2 hg hΔ
      rw [hm]
      simpa [trace] using h2_ne
    let S : ℂ := ∑ y : Fp2 p g, eZMod (trace (y * Δ))
    have hshift : eZMod (trace (y₀ * Δ)) * S = S := by
      dsimp [S]
      rw [mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft y₀) _ _ fun y => ?_
      rw [← eZMod_add, ← trace_add, ← add_mul]
      rfl
    have hzero : (eZMod (trace (y₀ * Δ)) - 1) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left
      (sub_ne_zero.mpr (eZMod_ne_one_of_ne_zero htr_ne))

end Fp2

/-- Every odd prime `p` admits a quadratic nonresidue `g : ZMod p`. -/
private lemma exists_nonSquare_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ g : ZMod p, ∀ z : ZMod p, z ^ 2 ≠ g := by
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h20
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    have := Nat.le_of_dvd (by decide) hdvd
    have := (Fact.out : p.Prime).two_le
    omega
  let sqMap : ZMod p → ZMod p := fun z => z ^ 2
  have hnot_inj : ¬ Function.Injective sqMap := by
    intro hinj
    have h1 : sqMap 1 = sqMap (-1) := by simp [sqMap]
    have he := hinj h1
    have h2 : (2 : ZMod p) = 0 := by linear_combination he
    exact h2_ne h2
  have hnot_surj : ¬ Function.Surjective sqMap :=
    mt (Finite.injective_iff_surjective.mpr) hnot_inj
  unfold Function.Surjective at hnot_surj
  push Not at hnot_surj
  exact hnot_surj

/-- For odd prime `p`, nonresidue `g`, and every `Δ : ZMod p`,
`#{u : u² = Δ} + #{v : g v² = Δ} = 2`. -/
private lemma card_sq_add_card_nonSquare_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {g : ZMod p} (hg : ∀ z : ZMod p, z ^ 2 ≠ g) (Δ : ZMod p) :
    #((Finset.univ : Finset (ZMod p)).filter fun u => u ^ 2 = Δ) +
      #((Finset.univ : Finset (ZMod p)).filter fun v => g * v ^ 2 = Δ) = 2 := by
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h20
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    have := Nat.le_of_dvd (by decide) hdvd
    have := (Fact.out : p.Prime).two_le
    omega
  have hg_ne : g ≠ 0 := fun h0 => hg 0 (by simp [h0])
  by_cases hΔ0 : Δ = 0
  · subst hΔ0
    have hA : ((Finset.univ : Finset (ZMod p)).filter fun u => u ^ 2 = 0) = {0} := by
      ext u; simp
    have hB : ((Finset.univ : Finset (ZMod p)).filter fun v => g * v ^ 2 = 0) = {0} := by
      ext v; simp [mul_eq_zero, hg_ne]
    rw [hA, hB, card_singleton]
  · -- Partition `U := univ.erase 0` into nonzero squares `Sq` and `g * Sq`.
    let U : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).erase 0
    let Sq : Finset (ZMod p) := U.image (fun u => u ^ 2)
    let gSq : Finset (ZMod p) := U.image (fun v => g * v ^ 2)
    have hpair_sq {x₀ : ZMod p} (hx₀ : x₀ ≠ 0) :
        ((Finset.univ : Finset (ZMod p)).filter fun u => u ^ 2 = x₀ ^ 2) = {x₀, -x₀} := by
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      exact sq_eq_sq_iff_eq_or_eq_neg
    have hne_neg {x₀ : ZMod p} (hx₀ : x₀ ≠ 0) : x₀ ≠ -x₀ := by
      intro he
      have : (2 : ZMod p) * x₀ = 0 := by linear_combination he
      exact hx₀ ((mul_eq_zero.mp this).resolve_left h2_ne)
    by_cases hsq : Δ ∈ Sq
    · obtain ⟨u₀, hu₀U, rfl⟩ := mem_image.mp hsq
      have hu₀ : u₀ ≠ 0 := (mem_erase.mp hu₀U).1
      have hA : #((Finset.univ : Finset (ZMod p)).filter fun u => u ^ 2 = u₀ ^ 2) = 2 := by
        rw [hpair_sq hu₀, card_pair (hne_neg hu₀)]
      have hB : ((Finset.univ : Finset (ZMod p)).filter fun v => g * v ^ 2 = u₀ ^ 2) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro v hv
        have heq := (mem_filter.mp hv).2
        have hv0 : v ≠ 0 := by
          intro h0; rw [h0, zero_pow (by decide), mul_zero] at heq; exact hΔ0 heq.symm
        have : (u₀ * v⁻¹) ^ 2 = g := by
          rw [mul_pow, ← heq, mul_assoc, ← mul_pow, mul_inv_cancel₀ hv0, one_pow, mul_one]
        exact hg (u₀ * v⁻¹) this
      rw [hA, hB, card_empty]
    · -- Show `Sq` and `gSq` each have size `(p - 1) / 2` and are disjoint in `U`, so `Δ ∈ gSq`!
      have h2_Sq : 2 * #Sq = #U := by
        symm
        refine (card_eq_sum_card_fiberwise (f := fun u : ZMod p => u ^ 2) (t := Sq)
          (fun _ hu => mem_image_of_mem _ hu)).trans ?_
        have hfib (y : ZMod p) (hy : y ∈ Sq) :
            #(U.filter fun u => u ^ 2 = y) = 2 := by
          obtain ⟨u₀, hu₀U, rfl⟩ := mem_image.mp hy
          have hu₀ : u₀ ≠ 0 := (mem_erase.mp hu₀U).1
          have heq_f : (U.filter fun u => u ^ 2 = u₀ ^ 2) =
              ((Finset.univ : Finset (ZMod p)).filter fun u => u ^ 2 = u₀ ^ 2) := by
            ext u
            simp only [U, mem_filter, mem_erase, mem_univ, true_and, and_true]
            exact ⟨fun h => h.2, fun h => ⟨fun h0 => hu₀ (sq_eq_zero_iff.mp (by simpa [h0] using h.symm)), h⟩⟩
          rw [heq_f, hpair_sq hu₀, card_pair (hne_neg hu₀)]
        rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]
      have hcard_gSq : #gSq = #Sq := by
        dsimp [gSq, Sq]
        have : U.image (fun v => g * v ^ 2) = (U.image (fun u => u ^ 2)).image (fun y => g * y) := by
          rw [image_image]; rfl
        rw [this]
        exact card_image_of_injective _ (mul_right_injective₀ hg_ne)
      have hsub_U : Sq ∪ gSq ⊆ U := union_subset
        (fun y hy => by
          obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
          exact mem_erase.mpr ⟨pow_ne_zero 2 (mem_erase.mp hu).1, mem_univ _⟩)
        (fun y hy => by
          obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
          exact mem_erase.mpr ⟨mul_ne_zero hg_ne (pow_ne_zero 2 (mem_erase.mp hv).1), mem_univ _⟩)
      have hdisj : Disjoint Sq gSq := by
        rw [disjoint_left]
        intro y hy1 hy2
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hy1
        obtain ⟨v, hv, heq⟩ := mem_image.mp hy2
        have hv0 : v ≠ 0 := (mem_erase.mp hv).1
        have : (u * v⁻¹) ^ 2 = g := by
          rw [mul_pow, ← heq, mul_assoc, ← mul_pow, mul_inv_cancel₀ hv0, one_pow, mul_one]
        exact hg (u * v⁻¹) this
      have hunion_eq : Sq ∪ gSq = U := by
        apply eq_of_subset_of_card_le hsub_U
        rw [card_union_of_disjoint hdisj, hcard_gSq, ← two_mul, h2_Sq]
      have hΔU : Δ ∈ U := mem_erase.mpr ⟨hΔ0, mem_univ _⟩
      rw [← hunion_eq, mem_union] at hΔU
      have hgsq : Δ ∈ gSq := hΔU.resolve_left hsq
      obtain ⟨v₀, hv₀U, rfl⟩ := mem_image.mp hgsq
      have hv₀ : v₀ ≠ 0 := (mem_erase.mp hv₀U).1
      have hA : ((Finset.univ : Finset (ZMod p)).filter fun u => u ^ 2 = g * v₀ ^ 2) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro u hu
        have heq := (mem_filter.mp hu).2
        have hu0 : u ≠ 0 := fun h0 => hΔ0 (by simpa [h0] using heq.symm)
        exact hsq (mem_image.mpr ⟨u, mem_erase.mpr ⟨hu0, mem_univ _⟩, heq⟩)
      have hB_eq : ((Finset.univ : Finset (ZMod p)).filter fun v => g * v ^ 2 = g * v₀ ^ 2) =
          ((Finset.univ : Finset (ZMod p)).filter fun v => v ^ 2 = v₀ ^ 2) := by
        ext v
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨mul_left_cancel₀ hg_ne, fun h => by rw [h]⟩
      rw [hA, card_empty, zero_add, hB_eq, hpair_sq hv₀, card_pair (hne_neg hv₀)]

/-- For any field `K` with `Fintype K`, at most `(q - 1)(3 q - 5)` four-tuples in `(Kˣ)⁴`
satisfy `x₁ + x₂ = x₃ + x₄` and `x₁⁻¹ + x₂⁻¹ = x₃⁻¹ + x₄⁻¹` (`q = Fintype.card K`). -/
private lemma card_four_units_sum_and_inv_sum_le {K : Type*} [Field K] [Fintype K] [DecidableEq K] :
    #((Finset.univ : Finset (Kˣ × Kˣ × Kˣ × Kˣ)).filter fun (t : Kˣ × Kˣ × Kˣ × Kˣ) =>
        (t.1 : K) + (t.2.1 : K) = (t.2.2.1 : K) + (t.2.2.2 : K) ∧
          (↑(t.1⁻¹) : K) + (↑(t.2.1⁻¹) : K) = (↑(t.2.2.1⁻¹) : K) + (↑(t.2.2.2⁻¹) : K)) ≤
      (Fintype.card K - 1) * (3 * Fintype.card K - 5) := by
  let q := Fintype.card K
  have hcard_u : Fintype.card (Kˣ) = q - 1 := Fintype.card_units (α := K)
  let All4 : Finset (Kˣ × Kˣ × Kˣ × Kˣ) :=
    (Finset.univ : Finset (Kˣ × Kˣ × Kˣ × Kˣ)).filter fun (t : Kˣ × Kˣ × Kˣ × Kˣ) =>
      (t.1 : K) + (t.2.1 : K) = (t.2.2.1 : K) + (t.2.2.2 : K) ∧
        (↑(t.1⁻¹) : K) + (↑(t.2.1⁻¹) : K) = (↑(t.2.2.1⁻¹) : K) + (↑(t.2.2.2⁻¹) : K)
  let ZeroSum := All4.filter fun (t : Kˣ × Kˣ × Kˣ × Kˣ) => (t.1 : K) + (t.2.1 : K) = 0
  let NonZeroSum := All4.filter fun (t : Kˣ × Kˣ × Kˣ × Kˣ) => ¬ ((t.1 : K) + (t.2.1 : K) = 0)
  have hsplit : #All4 = #ZeroSum + #NonZeroSum :=
    (card_filter_add_card_filter_not (s := All4)
      (fun (t : Kˣ × Kˣ × Kˣ × Kˣ) => (t.1 : K) + (t.2.1 : K) = 0)).symm
  -- Case 1 (`x₁ + x₂ = 0`): `(x₁, x₃)` uniquely determines `(x₂ = -x₁, x₄ = -x₃)`.
  have hZero_le : #ZeroSum ≤ (q - 1) ^ 2 := by
    refine (card_le_card_of_injOn (t := (Finset.univ : Finset (Kˣ × Kˣ)))
      (fun t => (t.1, t.2.2.1)) (fun _ _ => mem_univ _) ?_).trans ?_
    · rintro ⟨x₁, x₂, x₃, x₄⟩ ht ⟨y₁, y₂, y₃, y₄⟩ hu he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have ht1 := (mem_filter.mp ht).2
      have ht0 := ((mem_filter.mp (mem_filter.mp ht).1).2).1
      have hu1 := (mem_filter.mp hu).2
      have hu0 := ((mem_filter.mp (mem_filter.mp hu).1).2).1
      dsimp at ht1 ht0 hu1 hu0
      have hx2 : x₂ = y₂ := Units.ext (by linear_combination ht1 - hu1)
      have hx4 : x₄ = y₄ := Units.ext (by linear_combination -ht0 + ht1 + hu0 - hu1)
      rw [hx2, hx4]
    · rw [card_univ, Fintype.card_prod, hcard_u, sq]
  -- Case 2 (`x₁ + x₂ ≠ 0`): `(x₁, x₂)` satisfies `x₂ ≠ -x₁` (`(q - 1)(q - 2)` pairs),
  -- and `(x₃, x₄) ∈ {(x₁, x₂), (x₂, x₁)}` (`≤ 2` fibers per pair).
  let PairsNZ : Finset (Kˣ × Kˣ) :=
    (Finset.univ : Finset (Kˣ × Kˣ)).filter fun p => (p.1 : K) + (p.2 : K) ≠ 0
  have hPairsNZ_card : #PairsNZ = (q - 1) * (q - 2) := by
    let PairsZ : Finset (Kˣ × Kˣ) :=
      (Finset.univ : Finset (Kˣ × Kˣ)).filter fun p => ¬ ((p.1 : K) + (p.2 : K) ≠ 0)
    have hsum_p : #PairsNZ + #PairsZ = (q - 1) * (q - 1) := by
      have := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Kˣ × Kˣ)))
        (fun p : Kˣ × Kˣ => (p.1 : K) + (p.2 : K) ≠ 0)
      rw [this, card_univ, Fintype.card_prod, hcard_u]
    have hZ_card : #PairsZ = q - 1 := by
      rw [← hcard_u, ← card_univ]
      symm
      refine card_bij (s := (Finset.univ : Finset (Kˣ))) (t := PairsZ) (fun x _ => (x, -x)) ?_ ?_ ?_
      · intro x _
        simp [PairsZ]
      · intro x₁ _ x₂ _ h
        exact (Prod.mk.inj h).1
      · rintro ⟨x₁, x₂⟩ hp
        have h0 : (x₁ : K) + (x₂ : K) = 0 := not_not.mp (mem_filter.mp hp).2
        have hx2 : x₂ = -x₁ := Units.ext (by push_cast; linear_combination h0)
        exact ⟨x₁, mem_univ _, by simp [hx2]⟩
    have hq2 : 2 ≤ q := Fintype.one_lt_card
    have hq1 : 1 ≤ q := by omega
    zify [hq1, hq2] at hsum_p hZ_card ⊢
    nlinarith
  have hNonZero_le : #NonZeroSum ≤ 2 * ((q - 1) * (q - 2)) := by
    let proj12 : Kˣ × Kˣ × Kˣ × Kˣ → Kˣ × Kˣ := fun t => (t.1, t.2.1)
    have himg : NonZeroSum.image proj12 ⊆ PairsNZ := by
      intro p hp
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩
    have hfib (pr : Kˣ × Kˣ) (_ : pr ∈ NonZeroSum.image proj12) :
        #(NonZeroSum.filter fun t => proj12 t = pr) ≤ 2 := by
      rcases pr with ⟨p₁, p₂⟩
      let cand : Finset (Kˣ × Kˣ × Kˣ × Kˣ) :=
        {(p₁, p₂, p₁, p₂), (p₁, p₂, p₂, p₁)}
      refine (card_le_card (t := cand) fun t ht => ?_).trans (card_le_two)
      obtain ⟨htNZ, hp_eq⟩ := mem_filter.mp ht
      obtain ⟨htAll, hs_ne⟩ := mem_filter.mp htNZ
      obtain ⟨_, hsum, hinv⟩ := mem_filter.mp htAll
      rcases t with ⟨x₁, x₂, x₃, x₄⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_eq
      dsimp at hs_ne hsum hinv
      have hx1 : (x₁ : K) ≠ 0 := x₁.ne_zero
      have hx2 : (x₂ : K) ≠ 0 := x₂.ne_zero
      have hx3 : (x₃ : K) ≠ 0 := x₃.ne_zero
      have hx4 : (x₄ : K) ≠ 0 := x₄.ne_zero
      have hprod_eq : (x₁ : K) * (x₂ : K) = (x₃ : K) * (x₄ : K) := by
        have hi1 : (↑(x₁⁻¹) : K) + (↑(x₂⁻¹) : K) = ((x₁ : K) + (x₂ : K)) / ((x₁ : K) * (x₂ : K)) := by
          have e1 : (↑(x₁⁻¹) : K) = (x₁ : K)⁻¹ := Units.val_inv_eq_inv_val x₁
          have e2 : (↑(x₂⁻¹) : K) = (x₂ : K)⁻¹ := Units.val_inv_eq_inv_val x₂
          rw [e1, e2]; field_simp [hx1, hx2]; ring
        have hi2 : (↑(x₃⁻¹) : K) + (↑(x₄⁻¹) : K) = ((x₃ : K) + (x₄ : K)) / ((x₃ : K) * (x₄ : K)) := by
          have e3 : (↑(x₃⁻¹) : K) = (x₃ : K)⁻¹ := Units.val_inv_eq_inv_val x₃
          have e4 : (↑(x₄⁻¹) : K) = (x₄ : K)⁻¹ := Units.val_inv_eq_inv_val x₄
          rw [e3, e4]; field_simp [hx3, hx4]; ring
        rw [hi1, hi2, ← hsum] at hinv
        have hclear : ((x₁ : K) + (x₂ : K)) * ((x₃ : K) * (x₄ : K)) =
            ((x₁ : K) + (x₂ : K)) * ((x₁ : K) * (x₂ : K)) := by
          exact (div_eq_div_iff (mul_ne_zero hx1 hx2) (mul_ne_zero hx3 hx4)).mp hinv
        exact (mul_left_cancel₀ hs_ne hclear).symm
      have hquad : ((x₃ : K) - (x₁ : K)) * ((x₃ : K) - (x₂ : K)) = 0 := by
        have h4 : (x₄ : K) = (x₁ : K) + (x₂ : K) - (x₃ : K) := by linear_combination -hsum
        rw [h4] at hprod_eq
        linear_combination hprod_eq
      simp only [cand, mem_insert, mem_singleton]
      rcases mul_eq_zero.mp hquad with h31 | h32
      · left
        have he3 : x₃ = x₁ := Units.ext (sub_eq_zero.mp h31)
        subst he3
        have he4 : x₄ = x₂ := Units.ext (by linear_combination -hsum)
        subst he4; rfl
      · right
        have he3 : x₃ = x₂ := Units.ext (sub_eq_zero.mp h32)
        subst he3
        have he4 : x₄ = x₁ := Units.ext (by linear_combination -hsum)
        subst he4; rfl
    calc
      #NonZeroSum ≤ 2 * #(NonZeroSum.image proj12) :=
        card_le_mul_card_image NonZeroSum 2 hfib
      _ ≤ 2 * #PairsNZ := Nat.mul_le_mul_left 2 (card_le_card himg)
      _ = 2 * ((q - 1) * (q - 2)) := by rw [hPairsNZ_card]
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  calc
    #All4 = #ZeroSum + #NonZeroSum := hsplit
    _ ≤ (q - 1) ^ 2 + 2 * ((q - 1) * (q - 2)) := Nat.add_le_add hZero_le hNonZero_le
    _ = (q - 1) * (3 * q - 5) := by
      zify [(by omega : 1 ≤ q), hq2, (by omega : 5 ≤ 3 * q)]
      ring

/-- Prime Kloosterman bound `‖kloosterman p u v‖ ≤ 4 * p^(3/4) * gcd(|u|, |v|, p)^(1/4)`. -/
private lemma norm_kloosterman_prime_le {p : ℕ} (hp : p.Prime) [NeZero p] (u v : ℤ) :
    ‖kloosterman p u v‖ ≤
      4 * (p : ℝ) ^ (3 / 4 : ℝ) *
        (Nat.gcd (Nat.gcd u.natAbs v.natAbs) p : ℝ) ^ (1 / 4 : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hgcd_pos : (1 : ℝ) ≤ (Nat.gcd (Nat.gcd u.natAbs v.natAbs) p : ℝ) ^ (1 / 4 : ℝ) := by
    refine Real.one_le_rpow ?_ (by norm_num)
    exact_mod_cast Nat.gcd_pos_of_pos_right _ hp.pos
  by_cases hp2 : p = 2
  · -- `p = 2`: trivial bound `‖kloosterman 2 u v‖ ≤ 1 ≤ 4 * 2^(3/4) * gcd^(1/4)`.
    subst hp2
    have htriv : ‖kloosterman 2 u v‖ ≤ 1 := by
      unfold kloosterman
      refine (norm_sum_le _ _).trans ?_
      have hcard2 : Fintype.card ((ZMod 2)ˣ) = 1 := by
        rw [ZMod.card_units_eq_totient]; rfl
      simp only [norm_eZMod, sum_const, card_univ, hcard2, one_smul, le_refl]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    nlinarith
  -- Odd prime `p ≥ 3`.
  by_cases hu0 : (u : ZMod p) = 0
  · have he0 : kloosterman p u v = kloosterman p 0 v :=
      kloosterman_congr p (by simpa using hu0) rfl
    rw [he0]
    by_cases hv0 : (v : ZMod p) = 0
    · have hdu : p ∣ u.natAbs :=
        Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp hu0)
      have hdv : p ∣ v.natAbs :=
        Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp hv0)
      have hgcd_p : Nat.gcd (Nat.gcd u.natAbs v.natAbs) p = p :=
        Nat.gcd_eq_right (Nat.dvd_gcd hdu hdv)
      rw [hgcd_p]
      have h1 : ‖kloosterman p 0 v‖ ≤ (p : ℝ) :=
        (norm_kloosterman_zero_left_le p v).trans (by exact_mod_cast Nat.gcd_le_right _ hp.pos)
      have hp_rpow : (p : ℝ) ^ (3 / 4 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) = (p : ℝ) := by
        rw [← Real.rpow_add (Nat.cast_pos.mpr hp.pos)]
        norm_num
      have hp_real_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      nlinarith [norm_nonneg (kloosterman p 0 v)]
    · have hndv : ¬ (p ∣ v.natAbs) := by
        intro hd
        exact hv0 ((ZMod.intCast_zmod_eq_zero_iff_dvd v p).mpr (Int.natCast_dvd.mpr hd))
      have hgcd1 : Nat.gcd v.natAbs p = 1 := (hp.coprime_iff_not_dvd.mpr hndv).symm
      have h1 : ‖kloosterman p 0 v‖ ≤ 1 := by
        simpa [hgcd1] using norm_kloosterman_zero_left_le p v
      have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ (3 / 4 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast hp.pos) (by norm_num)
      nlinarith
  by_cases hv0 : (v : ZMod p) = 0
  · rw [kloosterman_comm]
    have he0 : kloosterman p v u = kloosterman p 0 u :=
      kloosterman_congr p (by simpa using hv0) rfl
    rw [he0]
    have hndu : ¬ (p ∣ u.natAbs) := by
      intro hd
      exact hu0 ((ZMod.intCast_zmod_eq_zero_iff_dvd u p).mpr (Int.natCast_dvd.mpr hd))
    have hgcd1 : Nat.gcd u.natAbs p = 1 := (hp.coprime_iff_not_dvd.mpr hndu).symm
    have h1 : ‖kloosterman p 0 u‖ ≤ 1 := by
      simpa [hgcd1] using norm_kloosterman_zero_left_le p u
    have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ (3 / 4 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hp.pos) (by norm_num)
    nlinarith
  -- Main case: `p` odd prime, `(u : ZMod p) ≠ 0`, `(v : ZMod p) ≠ 0`.
  -- Rescale `x ↦ u⁻¹ * y` in `(ZMod p)ˣ` so `kloosterman p u v = S₁(a)` with `a = u * v ≠ 0`.
  let uU : (ZMod p)ˣ := Units.mk0 (u : ZMod p) hu0
  let a : ZMod p := (u : ZMod p) * (v : ZMod p)
  have ha0 : a ≠ 0 := mul_ne_zero hu0 hv0
  let S₁ : ℂ := ∑ y : (ZMod p)ˣ, eZMod ((y : ZMod p) + a * (↑(y⁻¹) : ZMod p))
  have hS₁_eq : kloosterman p u v = S₁ := by
    unfold kloosterman S₁
    refine Fintype.sum_equiv (Equiv.mulLeft uU) _ _ fun x => ?_
    congr 1
    have h1 : (u : ZMod p) * (x : ZMod p) = ((uU * x : (ZMod p)ˣ) : ZMod p) := rfl
    have h2 : (v : ZMod p) * (↑(x⁻¹) : ZMod p) =
        a * (↑((uU * x)⁻¹) : ZMod p) := by
      have hi : (↑((uU * x)⁻¹) : ZMod p) = ((u : ZMod p))⁻¹ * (↑(x⁻¹) : ZMod p) := by
        rw [mul_inv_rev, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
        dsimp [uU]
        ring
      rw [hi]
      dsimp [a]
      calc
        (v : ZMod p) * (↑(x⁻¹) : ZMod p)
            = ((u : ZMod p) * (u : ZMod p)⁻¹) * (v : ZMod p) * (↑(x⁻¹) : ZMod p) := by
              rw [mul_inv_cancel₀ hu0, one_mul]
        _ = (u : ZMod p) * (v : ZMod p) * ((u : ZMod p)⁻¹ * (↑(x⁻¹) : ZMod p)) := by ring
    rw [h1, h2]
    rfl
  -- Step A: `S₁` is real (`star S₁ = S₁`), so `S₁ = (S₁.re : ℂ)` and `‖S₁‖ = |S₁.re|`.
  have hS₁_real : star S₁ = S₁ := by
    change (starRingEnd ℂ) S₁ = S₁
    dsimp [S₁]
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.neg ((ZMod p)ˣ)) _ _ fun y => ?_
    change star (eZMod ((y : ZMod p) + a * (↑(y⁻¹) : ZMod p))) =
      eZMod (((-y : (ZMod p)ˣ) : ZMod p) + a * (↑((-y)⁻¹) : ZMod p))
    rw [← eZMod_neg]
    congr 1
    have hni : (↑((-y)⁻¹) : ZMod p) = -(↑(y⁻¹) : ZMod p) := by
      have hmul : (-y) * (-(y⁻¹)) = 1 := by simp
      have : (-y)⁻¹ = -(y⁻¹) := inv_eq_of_mul_eq_one_right hmul
      rw [this, Units.val_neg]
    rw [Units.val_neg, hni]
    ring
  have hS₁_im : S₁.im = 0 := by
    have := congrArg Complex.im hS₁_real
    change (starRingEnd ℂ S₁).im = S₁.im at this
    rw [Complex.conj_im] at this
    linarith
  have hS₁_coe : S₁ = (S₁.re : ℂ) := Complex.ext rfl (by simp [hS₁_im])
  -- Step B: Quadratic extension `Fp2 p g` and identity `S₁ ^ 2 + S₂ = 2 * p`.
  obtain ⟨g, hg⟩ := exists_nonSquare_zmod hp2
  have : Fact (∀ z : ZMod p, z ^ 2 ≠ g) := ⟨hg⟩
  let S_K (u₂ b₂ : Fp2 p g) : ℂ :=
    ∑ z : (Fp2 p g)ˣ, eZMod (Fp2.trace (u₂ * (z : Fp2 p g) + b₂ * (↑(z⁻¹) : Fp2 p g)))
  let a₂ : Fp2 p g := ⟨a, 0⟩
  let S₂ : ℂ := S_K 1 a₂
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h20
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    have := Nat.le_of_dvd (by decide) hdvd
    have := hp.two_le
    omega
  have hDavenport : S₁ ^ 2 + S₂ = 2 * (p : ℂ) := by
    -- Express `S₁ ^ 2` and `S₂` as fibered sums over `(s, w) ∈ ZMod p × (univ.erase 0)`.
    let Wset : Finset (ZMod p × ZMod p) :=
      (Finset.univ : Finset (ZMod p)) ×ˢ ((Finset.univ : Finset (ZMod p)).erase 0)
    let term (sw : ZMod p × ZMod p) : ℂ := eZMod (sw.1 + a * sw.1 * sw.2⁻¹)
    have hS1_sq : S₁ ^ 2 =
        ∑ sw ∈ Wset,
          (#((Finset.univ : Finset (ZMod p)).filter fun u =>
              u ^ 2 = (2⁻¹ * sw.1) ^ 2 - sw.2) : ℂ) * term sw := by
      dsimp [S₁]
      have hsq_prod :
          (∑ y : (ZMod p)ˣ, eZMod ((y : ZMod p) + a * (↑(y⁻¹) : ZMod p))) ^ 2 =
            ∑ xy : (ZMod p)ˣ × (ZMod p)ˣ,
              (eZMod ((xy.1 : ZMod p) + a * (↑(xy.1⁻¹) : ZMod p)) *
                eZMod ((xy.2 : ZMod p) + a * (↑(xy.2⁻¹) : ZMod p))) := by
        rw [Fintype.sum_prod_type, sq, sum_mul_sum]
      rw [hsq_prod]
      let key1 : (ZMod p)ˣ × (ZMod p)ˣ → ZMod p × ZMod p :=
        fun xy => ((xy.1 : ZMod p) + (xy.2 : ZMod p), (xy.1 : ZMod p) * (xy.2 : ZMod p))
      have hterm1 (xy : (ZMod p)ˣ × (ZMod p)ˣ) :
          eZMod ((xy.1 : ZMod p) + a * (↑(xy.1⁻¹) : ZMod p)) *
            eZMod ((xy.2 : ZMod p) + a * (↑(xy.2⁻¹) : ZMod p)) = term (key1 xy) := by
        rw [← eZMod_add]
        dsimp [term, key1]
        congr 1
        have hx : (xy.1 : ZMod p) ≠ 0 := xy.1.ne_zero
        have hy : (xy.2 : ZMod p) ≠ 0 := xy.2.ne_zero
        rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
        field_simp [hx, hy]
        ring
      simp_rw [hterm1]
      have hmaps1 : ∀ xy ∈ (Finset.univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ)), key1 xy ∈ Wset := by
        intro xy _
        exact mem_product.mpr ⟨mem_univ _,
          mem_erase.mpr ⟨mul_ne_zero xy.1.ne_zero xy.2.ne_zero, mem_univ _⟩⟩
      rw [← sum_fiberwise_of_maps_to hmaps1]
      refine sum_congr rfl fun sw hsw => ?_
      rw [sum_congr rfl fun xy hxy => by rw [(mem_filter.mp hxy).2], sum_const, nsmul_eq_mul]
      congr 2
      have hw0 : sw.2 ≠ 0 := (mem_erase.mp (mem_product.mp hsw).2).1
      -- Biject `{xy : x + y = s ∧ x * y = w}` with `{u : u^2 = (2⁻¹ s)^2 - w}` via `u = x - 2⁻¹ s`!
      refine card_bij (fun xy _ => (xy.1 : ZMod p) - 2⁻¹ * sw.1) ?_ ?_ ?_
      · intro xy hxy
        obtain ⟨_, heq⟩ := mem_filter.mp hxy
        obtain ⟨hs, hw⟩ := Prod.mk.inj heq
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        have hy_eq : (xy.2 : ZMod p) = sw.1 - (xy.1 : ZMod p) := by linear_combination hs
        have h21 : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ h2_ne
        calc
          ((xy.1 : ZMod p) - 2⁻¹ * sw.1) ^ 2
              = (2⁻¹ * sw.1) ^ 2 - (xy.1 : ZMod p) * (sw.1 - (xy.1 : ZMod p)) +
                  (xy.1 : ZMod p) * sw.1 * (1 - (2 : ZMod p) * 2⁻¹) := by ring
          _ = (2⁻¹ * sw.1) ^ 2 - sw.2 := by rw [← hy_eq, hw, h21]; ring
      · intro xy₁ hxy₁ xy₂ hxy₂ hu
        have hs1 := (Prod.mk.inj (mem_filter.mp hxy₁).2).1
        have hs2 := (Prod.mk.inj (mem_filter.mp hxy₂).2).1
        have hx : xy₁.1 = xy₂.1 := Units.ext (by linear_combination hu)
        have hy : xy₁.2 = xy₂.2 := Units.ext (by
          have hx' : (xy₁.1 : ZMod p) = (xy₂.1 : ZMod p) := congrArg Units.val hx
          linear_combination hs1 - hs2 - hx')
        exact Prod.ext hx hy
      · intro u hu
        have hu_sq : u ^ 2 = (2⁻¹ * sw.1) ^ 2 - sw.2 := (mem_filter.mp hu).2
        let x₀ : ZMod p := 2⁻¹ * sw.1 + u
        let y₀ : ZMod p := 2⁻¹ * sw.1 - u
        have hxy_prod : x₀ * y₀ = sw.2 := by
          dsimp [x₀, y₀]
          linear_combination -hu_sq
        have hx₀ : x₀ ≠ 0 := left_ne_zero_of_mul (by rwa [hxy_prod])
        have hy₀ : y₀ ≠ 0 := right_ne_zero_of_mul (by rwa [hxy_prod])
        have hxy_sum : x₀ + y₀ = sw.1 := by
          dsimp [x₀, y₀]
          have h21 : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ h2_ne
          calc (2⁻¹ * sw.1 + u) + (2⁻¹ * sw.1 - u) = ((2 : ZMod p) * 2⁻¹) * sw.1 := by ring
            _ = sw.1 := by rw [h21, one_mul]
        refine ⟨(Units.mk0 x₀ hx₀, Units.mk0 y₀ hy₀), ?_, by dsimp [x₀]; ring⟩
        refine mem_filter.mpr ⟨mem_univ _, Prod.ext hxy_sum hxy_prod⟩
    have hS2_eq : S₂ =
        ∑ sw ∈ Wset,
          (#((Finset.univ : Finset (ZMod p)).filter fun v =>
              g * v ^ 2 = (2⁻¹ * sw.1) ^ 2 - sw.2) : ℂ) * term sw := by
      dsimp [S₂, S_K]
      let key2 : (Fp2 p g)ˣ → ZMod p × ZMod p :=
        fun z => (2 * (z : Fp2 p g).re, Fp2.norm (z : Fp2 p g))
      have hterm2 (z : (Fp2 p g)ˣ) :
          eZMod (Fp2.trace ((1 : Fp2 p g) * (z : Fp2 p g) + a₂ * (↑(z⁻¹) : Fp2 p g))) = term (key2 z) := by
        dsimp [term, key2, a₂]
        congr 1
        rw [one_mul, Units.val_inv_eq_inv_val]
        change Fp2.trace ((z : Fp2 p g) + ⟨a, 0⟩ * Fp2.inv (z : Fp2 p g)) = _
        simp only [Fp2.trace, Fp2.add_re, Fp2.mul_re, Fp2.inv, zero_mul, mul_zero, add_zero]
        ring
      simp_rw [hterm2]
      have hmaps2 : ∀ z ∈ (Finset.univ : Finset ((Fp2 p g)ˣ)), key2 z ∈ Wset := by
        intro z _
        exact mem_product.mpr ⟨mem_univ _,
          mem_erase.mpr ⟨mt (Fp2.norm_eq_zero_iff hg _).mp z.ne_zero, mem_univ _⟩⟩
      rw [← sum_fiberwise_of_maps_to hmaps2]
      refine sum_congr rfl fun sw hsw => ?_
      rw [sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2], sum_const, nsmul_eq_mul]
      congr 2
      have hw0 : sw.2 ≠ 0 := (mem_erase.mp (mem_product.mp hsw).2).1
      -- Biject `{z ∈ (Fp2 p g)ˣ : 2 z.re = s ∧ norm z = w}` with `{v : g v^2 = (2⁻¹ s)^2 - w}` via `z.im`!
      refine card_bij (fun z _ => (z : Fp2 p g).im) ?_ ?_ ?_
      · intro z hz
        obtain ⟨_, heq⟩ := mem_filter.mp hz
        obtain ⟨hs, hw⟩ := Prod.mk.inj heq
        dsimp [key2, Fp2.norm] at hs hw
        have hre : (z : Fp2 p g).re = 2⁻¹ * sw.1 := by
          apply mul_left_cancel₀ h2_ne
          rw [hs, ← mul_assoc, mul_inv_cancel₀ h2_ne, one_mul]
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        rw [hre] at hw
        linear_combination -hw
      · intro z₁ hz₁ z₂ hz₂ him
        have hs1 := (Prod.mk.inj (mem_filter.mp hz₁).2).1
        have hs2 := (Prod.mk.inj (mem_filter.mp hz₂).2).1
        have hre : (z₁ : Fp2 p g).re = (z₂ : Fp2 p g).re := mul_left_cancel₀ h2_ne (hs1.trans hs2.symm)
        exact Units.ext (Fp2.ext hre him)
      · intro v hv
        have hv_sq : g * v ^ 2 = (2⁻¹ * sw.1) ^ 2 - sw.2 := (mem_filter.mp hv).2
        let z₀ : Fp2 p g := ⟨2⁻¹ * sw.1, v⟩
        have hnorm : Fp2.norm z₀ = sw.2 := by
          dsimp [z₀, Fp2.norm]; linear_combination -hv_sq
        have hz₀ : z₀ ≠ 0 := fun h0 => hw0 (by simpa [h0, Fp2.norm] using hnorm.symm)
        have htr : 2 * z₀.re = sw.1 := by
          dsimp [z₀]; rw [← mul_assoc, mul_inv_cancel₀ h2_ne, one_mul]
        refine ⟨Units.mk0 z₀ hz₀, ?_, rfl⟩
        exact mem_filter.mpr ⟨mem_univ _, Prod.ext htr hnorm⟩
    rw [hS1_sq, hS2_eq, ← sum_add_distrib]
    have hsum_two (sw : ZMod p × ZMod p) (_ : sw ∈ Wset) :
        (#((Finset.univ : Finset (ZMod p)).filter fun u => u ^ 2 = (2⁻¹ * sw.1) ^ 2 - sw.2) : ℂ) *
            term sw +
          (#((Finset.univ : Finset (ZMod p)).filter fun v =>
              g * v ^ 2 = (2⁻¹ * sw.1) ^ 2 - sw.2) : ℂ) * term sw =
          2 * term sw := by
      rw [← add_mul, ← Nat.cast_add,
        card_sq_add_card_nonSquare_sq hp2 hg ((2⁻¹ * sw.1) ^ 2 - sw.2)]
      norm_num
    rw [sum_congr rfl hsum_two, ← mul_sum]
    congr 1
    dsimp [Wset, term]
    rw [sum_product_right]
    have hinner_s (w : ZMod p) (hw : w ∈ (Finset.univ : Finset (ZMod p)).erase 0) :
        ∑ s : ZMod p, eZMod (s + a * s * w⁻¹) = if w = -a then (p : ℂ) else 0 := by
      have hw0 : w ≠ 0 := (mem_erase.mp hw).1
      have hlin (s : ZMod p) : s + a * s * w⁻¹ = (1 + a * w⁻¹) * s := by ring
      simp_rw [hlin, sum_eZMod_mul]
      have hiff_w : 1 + a * w⁻¹ = 0 ↔ w = -a := by
        constructor
        · intro h0
          have := congrArg (· * w) h0
          rw [add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hw0, mul_one] at this
          linear_combination this
        · rintro rfl
          have hna : -a ≠ 0 := neg_ne_zero.mpr ha0
          field_simp [hna]
          ring
      by_cases hc : w = -a
      · rw [ite_eq_left (hiff_w.mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (mt hiff_w.mp hc), ite_eq_right hc]
    rw [sum_congr rfl hinner_s]
    have hmem_na : -a ∈ (Finset.univ : Finset (ZMod p)).erase 0 :=
      mem_erase.mpr ⟨neg_ne_zero.mpr ha0, mem_univ _⟩
    rw [sum_ite_eq' _ (-a) (fun _ => (p : ℂ)), ite_eq_left hmem_na]
  -- Step C: Fourth moment `‖S₂‖ ^ 4 ≤ ∑_{b ∈ K2} ‖S_K 1 b‖ ^ 4 ≤ 2 * p ^ 6`.
  have hFourth : ‖S₂‖ ^ 4 ≤ 2 * (p : ℝ) ^ 6 := by
    let q₂ : ℕ := p ^ 2
    have hq₂_card : Fintype.card (Fp2 p g) = q₂ := Fp2.card_fp2
    -- Note `(q₂ - 1) * ∑_{b : Fp2 p g} ‖S_K 1 b‖^4 = ∑_{u : (Fp2 p g)ˣ} ∑_{b : Fp2 p g} ‖S_K u b‖^4`
    have hscale (u₂ : (Fp2 p g)ˣ) (b₂ : Fp2 p g) :
        S_K (u₂ : Fp2 p g) b₂ = S_K 1 ((u₂ : Fp2 p g) * b₂) := by
      dsimp [S_K]
      refine Fintype.sum_equiv (Equiv.mulLeft u₂) _ _ fun z => ?_
      congr 2
      change (u₂ : Fp2 p g) * (z : Fp2 p g) + b₂ * (↑(z⁻¹) : Fp2 p g) =
        (1 : Fp2 p g) * ((u₂ * z : (Fp2 p g)ˣ) : Fp2 p g) +
          ((u₂ : Fp2 p g) * b₂) * (↑((u₂ * z)⁻¹) : Fp2 p g)
      have h1 : (u₂ : Fp2 p g) * (z : Fp2 p g) = (1 : Fp2 p g) * ((u₂ * z : (Fp2 p g)ˣ) : Fp2 p g) := by
        rw [one_mul]; rfl
      have h2 : b₂ * (↑(z⁻¹) : Fp2 p g) = ((u₂ : Fp2 p g) * b₂) * (↑((u₂ * z)⁻¹) : Fp2 p g) := by
        have hi : (↑((u₂ * z)⁻¹) : Fp2 p g) = (↑(z⁻¹) : Fp2 p g) * (↑(u₂⁻¹) : Fp2 p g) := by
          rw [mul_inv_rev, Units.val_mul]
        rw [hi]
        have hu_cancel : (u₂ : Fp2 p g) * (↑(u₂⁻¹) : Fp2 p g) = 1 := by
          exact_mod_cast Units.mul_inv u₂
        calc
          b₂ * (↑(z⁻¹) : Fp2 p g) = ((u₂ : Fp2 p g) * (↑(u₂⁻¹) : Fp2 p g)) * b₂ * (↑(z⁻¹) : Fp2 p g) := by
            rw [hu_cancel, one_mul]
          _ = ((u₂ : Fp2 p g) * b₂) * ((↑(z⁻¹) : Fp2 p g) * (↑(u₂⁻¹) : Fp2 p g)) := by ring
      rw [h1, h2]
    have hsum_scale (u₂ : (Fp2 p g)ˣ) :
        ∑ b₂ : Fp2 p g, ‖S_K (u₂ : Fp2 p g) b₂‖ ^ 4 = ∑ b₂ : Fp2 p g, ‖S_K 1 b₂‖ ^ 4 := by
      simp_rw [hscale u₂]
      let mulU : Fp2 p g ≃ Fp2 p g :=
        { toFun := fun b => (u₂ : Fp2 p g) * b
          invFun := fun b => (↑(u₂⁻¹) : Fp2 p g) * b
          left_inv := fun b => by
            dsimp
            rw [← mul_assoc]
            have hc : (↑(u₂⁻¹) : Fp2 p g) * (u₂ : Fp2 p g) = 1 := by exact_mod_cast Units.inv_mul u₂
            rw [hc, one_mul]
          right_inv := fun b => by
            dsimp
            rw [← mul_assoc]
            have hc : (u₂ : Fp2 p g) * (↑(u₂⁻¹) : Fp2 p g) = 1 := by exact_mod_cast Units.mul_inv u₂
            rw [hc, one_mul] }
      exact Fintype.sum_equiv mulU _ _ fun _ => rfl
    have hsplit_u :
        ((q₂ - 1 : ℕ) : ℝ) * ∑ b₂ : Fp2 p g, ‖S_K 1 b₂‖ ^ 4 + ((q₂ - 1 : ℕ) : ℝ) ^ 4 ≤
          ∑ u₂ : Fp2 p g, ∑ b₂ : Fp2 p g, ‖S_K u₂ b₂‖ ^ 4 := by
      have hu_part : ∑ u₂ : Fp2 p g, ∑ b₂ : Fp2 p g, ‖S_K u₂ b₂‖ ^ 4 =
          (∑ b₂ : Fp2 p g, ‖S_K 0 b₂‖ ^ 4) +
            ∑ u₂ ∈ (Finset.univ : Finset (Fp2 p g)).erase 0, ∑ b₂ : Fp2 p g, ‖S_K u₂ b₂‖ ^ 4 :=
        (add_sum_erase _ _ (mem_univ 0)).symm
      have hu_units : ∑ u₂ ∈ (Finset.univ : Finset (Fp2 p g)).erase 0, ∑ b₂ : Fp2 p g, ‖S_K u₂ b₂‖ ^ 4 =
          ∑ u₂ : (Fp2 p g)ˣ, ∑ b₂ : Fp2 p g, ‖S_K (u₂ : Fp2 p g) b₂‖ ^ 4 := by
        symm
        refine sum_bij (fun u₂ _ => (u₂ : Fp2 p g)) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro u₂ _; exact mem_erase.mpr ⟨u₂.ne_zero, mem_univ _⟩
        · intro u₁ _ u₂ _ h; exact Units.ext h
        · intro u₂ hu₂; exact ⟨Units.mk0 u₂ (mem_erase.mp hu₂).1, mem_univ _, rfl⟩
      rw [hu_part, hu_units]
      simp_rw [hsum_scale, sum_const, card_univ, Fintype.card_units, hq₂_card, nsmul_eq_mul]
      have h00_le : ((q₂ - 1 : ℕ) : ℝ) ^ 4 ≤ ∑ b₂ : Fp2 p g, ‖S_K 0 b₂‖ ^ 4 := by
        have hsingle : ‖S_K 0 0‖ ^ 4 ≤ ∑ b₂ : Fp2 p g, ‖S_K 0 b₂‖ ^ 4 :=
          single_le_sum (f := fun b₂ : Fp2 p g => ‖S_K 0 b₂‖ ^ 4)
            (fun _ _ => by positivity) (mem_univ (0 : Fp2 p g))
        have hval00 : ‖S_K 0 0‖ = ((q₂ - 1 : ℕ) : ℝ) := by
          dsimp [S_K]
          simp [Fp2.trace, Fintype.card_units, hq₂_card]
        rwa [hval00] at hsingle
      linarith
    -- Evaluate `∑ u₂ : Fp2 p g, ∑ b₂ : Fp2 p g, ‖S_K u₂ b₂‖ ^ 4` via complex fourth-moment orthogonality!
    have hnorm4_eq (z : ℂ) : (‖z‖ ^ 4 : ℝ) = ((z * z * star z * star z).re) := by
      have h1 : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        change z * (starRingEnd ℂ) z = _
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h2 : z * z * star z * star z = (z * star z) * (z * star z) := by ring
      rw [h2, h1, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    have htotal_moment :
        ∑ u₂ : Fp2 p g, ∑ b₂ : Fp2 p g, ‖S_K u₂ b₂‖ ^ 4 ≤
          (q₂ : ℝ) ^ 2 * ((q₂ - 1 : ℕ) : ℝ) * ((3 * q₂ - 5 : ℕ) : ℝ) := by
      let Four := (Fp2 p g)ˣ × (Fp2 p g)ˣ × (Fp2 p g)ˣ × (Fp2 p g)ˣ
      let Sol := (Finset.univ : Finset Four).filter fun (t : Four) =>
        (t.1 : Fp2 p g) + (t.2.1 : Fp2 p g) = (t.2.2.1 : Fp2 p g) + (t.2.2.2 : Fp2 p g) ∧
          (↑(t.1⁻¹) : Fp2 p g) + (↑(t.2.1⁻¹) : Fp2 p g) = (↑(t.2.2.1⁻¹) : Fp2 p g) + (↑(t.2.2.2⁻¹) : Fp2 p g)
      have hcomplex_id :
          (∑ u₂ : Fp2 p g, ∑ b₂ : Fp2 p g, (S_K u₂ b₂ * S_K u₂ b₂ * star (S_K u₂ b₂) * star (S_K u₂ b₂))) =
            ((q₂ : ℂ) ^ 2) * (#Sol : ℂ) := by
        have hexpand (u₂ b₂ : Fp2 p g) :
            S_K u₂ b₂ * S_K u₂ b₂ * star (S_K u₂ b₂) * star (S_K u₂ b₂) =
              ∑ t : Four,
                eZMod (Fp2.trace (u₂ * ((t.1 : Fp2 p g) + (t.2.1 : Fp2 p g) - (t.2.2.1 : Fp2 p g) - (t.2.2.2 : Fp2 p g)))) *
                eZMod (Fp2.trace (b₂ * ((↑(t.1⁻¹) : Fp2 p g) + (↑(t.2.1⁻¹) : Fp2 p g) -
                  (↑(t.2.2.1⁻¹) : Fp2 p g) - (↑(t.2.2.2⁻¹) : Fp2 p g)))) := by
          change S_K u₂ b₂ * S_K u₂ b₂ * (starRingEnd ℂ) (S_K u₂ b₂) * (starRingEnd ℂ) (S_K u₂ b₂) = _
          dsimp [S_K, Four]
          rw [map_sum]
          have h4prod :
              ((∑ z : (Fp2 p g)ˣ, eZMod (Fp2.trace (u₂ * (z : Fp2 p g) + b₂ * (↑(z⁻¹) : Fp2 p g)))) *
                (∑ z : (Fp2 p g)ˣ, eZMod (Fp2.trace (u₂ * (z : Fp2 p g) + b₂ * (↑(z⁻¹) : Fp2 p g))))) *
                (∑ z : (Fp2 p g)ˣ, (starRingEnd ℂ) (eZMod (Fp2.trace (u₂ * (z : Fp2 p g) + b₂ * (↑(z⁻¹) : Fp2 p g))))) *
                (∑ z : (Fp2 p g)ˣ, (starRingEnd ℂ) (eZMod (Fp2.trace (u₂ * (z : Fp2 p g) + b₂ * (↑(z⁻¹) : Fp2 p g))))) =
              ∑ x : (((Fp2 p g)ˣ × (Fp2 p g)ˣ) × (Fp2 p g)ˣ) × (Fp2 p g)ˣ,
                (eZMod (Fp2.trace (u₂ * (x.1.1.1 : Fp2 p g) + b₂ * (↑(x.1.1.1⁻¹) : Fp2 p g))) *
                  eZMod (Fp2.trace (u₂ * (x.1.1.2 : Fp2 p g) + b₂ * (↑(x.1.1.2⁻¹) : Fp2 p g))) *
                  (starRingEnd ℂ) (eZMod (Fp2.trace (u₂ * (x.1.2 : Fp2 p g) + b₂ * (↑(x.1.2⁻¹) : Fp2 p g)))) *
                  (starRingEnd ℂ) (eZMod (Fp2.trace (u₂ * (x.2 : Fp2 p g) + b₂ * (↑(x.2⁻¹) : Fp2 p g))))) := by
            let F (z : (Fp2 p g)ˣ) : ℂ :=
              eZMod (Fp2.trace (u₂ * (z : Fp2 p g) + b₂ * (↑(z⁻¹) : Fp2 p g)))
            let G (z : (Fp2 p g)ˣ) : ℂ := (starRingEnd ℂ) (F z)
            change (((∑ z, F z) * (∑ z, F z)) * (∑ z, G z)) * (∑ z, G z) =
              ∑ x : (((Fp2 p g)ˣ × (Fp2 p g)ˣ) × (Fp2 p g)ˣ) × (Fp2 p g)ˣ,
                F x.1.1.1 * F x.1.1.2 * G x.1.2 * G x.2
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
            have h12 : (∑ z, F z) * (∑ z, F z) = ∑ z₁, ∑ z₂, F z₁ * F z₂ := by
              rw [sum_mul]; refine sum_congr rfl fun _ _ => mul_sum _ _ _
            rw [h12]
            simp_rw [sum_mul]
            refine sum_congr rfl fun z₁ _ => sum_congr rfl fun z₂ _ => ?_
            have h3 : (F z₁ * F z₂) * (∑ z, G z) = ∑ z₃, F z₁ * F z₂ * G z₃ := mul_sum _ _ _
            rw [h3, sum_mul]
            refine sum_congr rfl fun z₃ _ => mul_sum _ _ _
          rw [h4prod]
          -- Reassociate `(((Fp2 p g)ˣ × (Fp2 p g)ˣ) × (Fp2 p g)ˣ) × (Fp2 p g)ˣ` to `(Fp2 p g)ˣ × (Fp2 p g)ˣ × (Fp2 p g)ˣ × (Fp2 p g)ˣ`.
          let assocEq : (((Fp2 p g)ˣ × (Fp2 p g)ˣ) × (Fp2 p g)ˣ) × (Fp2 p g)ˣ ≃ Four :=
            { toFun := fun x => (x.1.1.1, x.1.1.2, x.1.2, x.2)
              invFun := fun y => (((y.1, y.2.1), y.2.2.1), y.2.2.2)
              left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
              right_inv := fun ⟨_, _, _, _⟩ => rfl }
          refine Fintype.sum_equiv assocEq _ _ fun x => ?_
          rcases x with ⟨⟨⟨z₁, z₂⟩, z₃⟩, z₄⟩
          dsimp [assocEq]
          change eZMod _ * eZMod _ * star (eZMod _) * star (eZMod _) = _
          rw [← eZMod_neg, ← eZMod_neg, ← eZMod_add, ← eZMod_add, ← eZMod_add, ← eZMod_add,
            ← Fp2.trace_neg, ← Fp2.trace_neg, ← Fp2.trace_add, ← Fp2.trace_add,
            ← Fp2.trace_add, ← Fp2.trace_add]
          congr 2
          ring
        simp_rw [hexpand]
        simp_rw [sum_comm (s := (Finset.univ : Finset (Fp2 p g))) (t := (Finset.univ : Finset Four))]
        have hterm_t (t : Four) :
            ∑ u₂ : Fp2 p g, ∑ b₂ : Fp2 p g,
              (eZMod (Fp2.trace (u₂ * ((t.1 : Fp2 p g) + (t.2.1 : Fp2 p g) - (t.2.2.1 : Fp2 p g) - (t.2.2.2 : Fp2 p g)))) *
                eZMod (Fp2.trace (b₂ * ((↑(t.1⁻¹) : Fp2 p g) + (↑(t.2.1⁻¹) : Fp2 p g) -
                  (↑(t.2.2.1⁻¹) : Fp2 p g) - (↑(t.2.2.2⁻¹) : Fp2 p g))))) =
              if (t.1 : Fp2 p g) + (t.2.1 : Fp2 p g) = (t.2.2.1 : Fp2 p g) + (t.2.2.2 : Fp2 p g) ∧
                (↑(t.1⁻¹) : Fp2 p g) + (↑(t.2.1⁻¹) : Fp2 p g) = (↑(t.2.2.1⁻¹) : Fp2 p g) + (↑(t.2.2.2⁻¹) : Fp2 p g)
              then (q₂ : ℂ) ^ 2 else 0 := by
          simp_rw [← mul_sum, ← sum_mul]
          rw [Fp2.sum_eZMod_trace_mul hp2 hg, Fp2.sum_eZMod_trace_mul hp2 hg]
          have h1 : (t.1 : Fp2 p g) + (t.2.1 : Fp2 p g) - (t.2.2.1 : Fp2 p g) - (t.2.2.2 : Fp2 p g) = 0 ↔
              (t.1 : Fp2 p g) + (t.2.1 : Fp2 p g) = (t.2.2.1 : Fp2 p g) + (t.2.2.2 : Fp2 p g) := by
            constructor <;> intro h <;> linear_combination h
          have h2 : (↑(t.1⁻¹) : Fp2 p g) + (↑(t.2.1⁻¹) : Fp2 p g) -
                (↑(t.2.2.1⁻¹) : Fp2 p g) - (↑(t.2.2.2⁻¹) : Fp2 p g) = 0 ↔
              (↑(t.1⁻¹) : Fp2 p g) + (↑(t.2.1⁻¹) : Fp2 p g) = (↑(t.2.2.1⁻¹) : Fp2 p g) + (↑(t.2.2.2⁻¹) : Fp2 p g) := by
            constructor <;> intro h <;> linear_combination h
          by_cases hc1 : (t.1 : Fp2 p g) + (t.2.1 : Fp2 p g) = (t.2.2.1 : Fp2 p g) + (t.2.2.2 : Fp2 p g)
          · rw [ite_eq_left (h1.mpr hc1)]
            by_cases hc2 : (↑(t.1⁻¹) : Fp2 p g) + (↑(t.2.1⁻¹) : Fp2 p g) =
                (↑(t.2.2.1⁻¹) : Fp2 p g) + (↑(t.2.2.2⁻¹) : Fp2 p g)
            · rw [ite_eq_left (h2.mpr hc2), ite_eq_left ⟨hc1, hc2⟩]
              dsimp [q₂]; ring
            · have hnot : ¬ ((t.1 : Fp2 p g) + (t.2.1 : Fp2 p g) = (t.2.2.1 : Fp2 p g) + (t.2.2.2 : Fp2 p g) ∧
                  (↑(t.1⁻¹) : Fp2 p g) + (↑(t.2.1⁻¹) : Fp2 p g) = (↑(t.2.2.1⁻¹) : Fp2 p g) + (↑(t.2.2.2⁻¹) : Fp2 p g)) :=
                fun h => hc2 h.2
              rw [ite_eq_right (mt h2.mp hc2), ite_eq_right hnot, mul_zero]
          · have hnot : ¬ ((t.1 : Fp2 p g) + (t.2.1 : Fp2 p g) = (t.2.2.1 : Fp2 p g) + (t.2.2.2 : Fp2 p g) ∧
                (↑(t.1⁻¹) : Fp2 p g) + (↑(t.2.1⁻¹) : Fp2 p g) = (↑(t.2.2.1⁻¹) : Fp2 p g) + (↑(t.2.2.2⁻¹) : Fp2 p g)) :=
              fun h => hc1 h.1
            rw [ite_eq_right (mt h1.mp hc1), ite_eq_right hnot, zero_mul]
        simp_rw [hterm_t]
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      have hre_id : ∑ u₂ : Fp2 p g, ∑ b₂ : Fp2 p g, ‖S_K u₂ b₂‖ ^ 4 =
          (q₂ : ℝ) ^ 2 * (#Sol : ℝ) := by
        simp_rw [hnorm4_eq]
        have hre := congrArg Complex.re hcomplex_id
        have hrhs : (((q₂ : ℂ) ^ 2) * (#Sol : ℂ)).re = (q₂ : ℝ) ^ 2 * (#Sol : ℝ) := by
          norm_cast
        rw [Complex.re_sum] at hre
        simp_rw [Complex.re_sum] at hre
        rwa [hrhs] at hre
      rw [hre_id]
      have hSol_le : #Sol ≤ (q₂ - 1) * (3 * q₂ - 5) := by
        rw [← hq₂_card]
        exact card_four_units_sum_and_inv_sum_le
      calc
        (q₂ : ℝ) ^ 2 * (#Sol : ℝ) ≤
            (q₂ : ℝ) ^ 2 * (((q₂ - 1) * (3 * q₂ - 5) : ℕ) : ℝ) := by
          gcongr
        _ = (q₂ : ℝ) ^ 2 * ((q₂ - 1 : ℕ) : ℝ) * ((3 * q₂ - 5 : ℕ) : ℝ) := by
          push_cast; ring
    have hq₂_ge : 9 ≤ q₂ := by
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      dsimp [q₂]; nlinarith
    have hq1_pos : (0 : ℝ) < ((q₂ - 1 : ℕ) : ℝ) := by
      have : 0 < q₂ - 1 := by omega
      exact_mod_cast this
    have hsum_b_le : ∑ b₂ : Fp2 p g, ‖S_K 1 b₂‖ ^ 4 ≤ 2 * (q₂ : ℝ) ^ 3 := by
      apply le_of_mul_le_mul_left _ hq1_pos
      have hpoly : (q₂ : ℝ) ^ 2 * ((q₂ - 1 : ℕ) : ℝ) * ((3 * q₂ - 5 : ℕ) : ℝ) -
          ((q₂ - 1 : ℕ) : ℝ) ^ 4 ≤ ((q₂ - 1 : ℕ) : ℝ) * (2 * (q₂ : ℝ) ^ 3) := by
        rw [Nat.cast_sub (by omega : 1 ≤ q₂), Nat.cast_sub (by omega : 5 ≤ 3 * q₂)]
        push_cast
        have hq9 : (9 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₂_ge
        nlinarith
      linarith
    have hsingle_a : ‖S₂‖ ^ 4 ≤ ∑ b₂ : Fp2 p g, ‖S_K 1 b₂‖ ^ 4 :=
      single_le_sum (f := fun b₂ : Fp2 p g => ‖S_K 1 b₂‖ ^ 4)
        (fun _ _ => by positivity) (mem_univ a₂)
    calc
      ‖S₂‖ ^ 4 ≤ 2 * (q₂ : ℝ) ^ 3 := hsingle_a.trans hsum_b_le
      _ = 2 * (p : ℝ) ^ 6 := by dsimp [q₂]; push_cast; ring
  -- Step D: Deduce `‖S₁‖ ≤ 4 * p^(3/4)` from `S₁^2 + S₂ = 2 p` and `‖S₂‖^4 ≤ 2 p^6`.
  have hS₂_eq : S₂ = (((2 * (p : ℝ) - S₁.re ^ 2) : ℝ) : ℂ) := by
    rw [hS₁_coe] at hDavenport
    push_cast
    linear_combination hDavenport
  have hdiff4 : (S₁.re ^ 2 - 2 * (p : ℝ)) ^ 4 ≤ 2 * (p : ℝ) ^ 6 := by
    have hn : ‖S₂‖ = |2 * (p : ℝ) - S₁.re ^ 2| := by
      rw [hS₂_eq, Complex.norm_real, Real.norm_eq_abs]
    have hsq : |2 * (p : ℝ) - S₁.re ^ 2| ^ 4 = (S₁.re ^ 2 - 2 * (p : ℝ)) ^ 4 := by
      have : |2 * (p : ℝ) - S₁.re ^ 2| ^ 2 = (S₁.re ^ 2 - 2 * (p : ℝ)) ^ 2 := by
        rw [sq_abs]; ring
      calc |2 * (p : ℝ) - S₁.re ^ 2| ^ 4 = (|2 * (p : ℝ) - S₁.re ^ 2| ^ 2) ^ 2 := by ring
        _ = ((S₁.re ^ 2 - 2 * (p : ℝ)) ^ 2) ^ 2 := by rw [this]
        _ = (S₁.re ^ 2 - 2 * (p : ℝ)) ^ 4 := by ring
    rwa [← hsq, ← hn]
  have hp3_real : (3 : ℝ) ≤ (p : ℝ) := by
    have : 3 ≤ p := by have := hp.two_le; omega
    exact_mod_cast this
  have hS1_pow8 : (S₁.re ^ 2) ^ 4 ≤ (4 * (p : ℝ) ^ (3 / 2 : ℝ)) ^ 4 := by
    by_cases hsmall : S₁.re ^ 2 ≤ 2 * (p : ℝ)
    · have h2p_le : 2 * (p : ℝ) ≤ 4 * (p : ℝ) ^ (3 / 2 : ℝ) := by
        have hself : (p : ℝ) ≤ (p : ℝ) ^ (3 / 2 : ℝ) :=
          Real.self_le_rpow_of_one_le (by linarith) (by norm_num)
        linarith
      exact pow_le_pow_left₀ (sq_nonneg _) (hsmall.trans h2p_le) 4
    · push Not at hsmall
      -- For `S₁.re ^ 2 > 2 p` and `p ≥ 3`, if `S₁.re ^ 2 > 4 p^(3/2)`, then
      -- `S₁.re ^ 2 - 2 p > 2 p^(3/2)`, so `(S₁.re ^ 2 - 2 p)^4 > 16 p^6 > 2 p^6`!
      by_contra hbig
      push Not at hbig
      have hgt : 4 * (p : ℝ) ^ (3 / 2 : ℝ) < S₁.re ^ 2 := by
        by_contra hle
        push Not at hle
        exact not_le.mpr hbig (pow_le_pow_left₀ (sq_nonneg _) hle 4)
      have h2p_le : 2 * (p : ℝ) ≤ 2 * (p : ℝ) ^ (3 / 2 : ℝ) := by
        have hself : (p : ℝ) ≤ (p : ℝ) ^ (3 / 2 : ℝ) :=
          Real.self_le_rpow_of_one_le (by linarith) (by norm_num)
        linarith
      have hgap : 2 * (p : ℝ) ^ (3 / 2 : ℝ) < S₁.re ^ 2 - 2 * (p : ℝ) := by linarith
      have hp6_eq : ((p : ℝ) ^ (3 / 2 : ℝ)) ^ 4 = (p : ℝ) ^ 6 := by
        rw [← Real.rpow_natCast ((p : ℝ) ^ (3 / 2 : ℝ)) 4,
          ← Real.rpow_mul (by positivity : 0 ≤ (p : ℝ))]
        norm_num
      have h16 : 16 * (p : ℝ) ^ 6 < (S₁.re ^ 2 - 2 * (p : ℝ)) ^ 4 := by
        calc
          16 * (p : ℝ) ^ 6 = (2 * (p : ℝ) ^ (3 / 2 : ℝ)) ^ 4 := by
            rw [mul_pow, hp6_eq]; norm_num
          _ < (S₁.re ^ 2 - 2 * (p : ℝ)) ^ 4 :=
            pow_lt_pow_left₀ hgap (by positivity) (by decide)
      have hp6_pos : 0 < (p : ℝ) ^ 6 := by positivity
      linarith
  have hS1_sq_le : S₁.re ^ 2 ≤ 4 * (p : ℝ) ^ (3 / 2 : ℝ) := by
    by_contra hgt
    push Not at hgt
    exact not_lt.mpr hS1_pow8 (pow_lt_pow_left₀ hgt (by positivity) (by decide))
  have hS1_abs : |S₁.re| ≤ 2 * (p : ℝ) ^ (3 / 4 : ℝ) := by
    have hrhs_sq : (2 * (p : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = 4 * (p : ℝ) ^ (3 / 2 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (3 / 4 : ℝ)) 2,
        ← Real.rpow_mul (by positivity : 0 ≤ (p : ℝ))]
      norm_num
    rw [← sq_abs, ← hrhs_sq] at hS1_sq_le
    exact le_of_sq_le_sq hS1_sq_le (by positivity)
  rw [hS₁_eq, hS₁_coe, Complex.norm_real, Real.norm_eq_abs]
  have hp_pos : 0 ≤ (p : ℝ) ^ (3 / 4 : ℝ) := by positivity
  nlinarith

end QuadraticExtension

/-! ## General prime-power, composite, and incomplete Kloosterman bounds -/

/-- Prime-power Kloosterman bound for all `k ≥ 1` and all `u, v : ℤ`, extracting common
prime powers `p^r = gcd(|u|, |v|, p^k)`. -/
private lemma norm_kloosterman_prime_pow_le {p k : ℕ} (hp : p.Prime) [NeZero p] (hk : 1 ≤ k)
    (u v : ℤ) :
    ‖kloosterman (p ^ k) u v‖ ≤
      4 * ((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
        (Nat.gcd (Nat.gcd u.natAbs v.natAbs) (p ^ k) : ℝ) ^ (1 / 4 : ℝ) := by
  induction k, hk using Nat.le_induction generalizing u v with
  | base =>
    simpa using norm_kloosterman_prime_le hp u v
  | succ m hm ih =>
    by_cases hboth : p ∣ u.natAbs ∧ p ∣ v.natAbs
    · obtain ⟨hpu, hpv⟩ := hboth
      obtain ⟨u₁, hu₁⟩ := (Int.natCast_dvd.mpr hpu : (p : ℤ) ∣ u)
      obtain ⟨v₁, hv₁⟩ := (Int.natCast_dvd.mpr hpv : (p : ℤ) ∣ v)
      -- Show `kloosterman (p^(m+1)) (p * u₁) (p * v₁) = p * kloosterman (p^m) u₁ v₁`.
      have hpull : kloosterman (p ^ (m + 1)) u v = (p : ℂ) * kloosterman (p ^ m) u₁ v₁ := by
        subst hu₁ hv₁
        unfold kloosterman
        let red : (ZMod (p ^ (m + 1)))ˣ → (ZMod (p ^ m))ˣ := fun x =>
          ZMod.unitOfCoprime (x : ZMod (p ^ (m + 1))).val <| by
            have hcop : Nat.Coprime (x : ZMod (p ^ (m + 1))).val (p ^ (m + 1)) := by
              rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact x.isUnit
            exact Nat.Coprime.pow_right m
              ((Nat.coprime_pow_right_iff (by omega : 0 < m + 1) _ _).mp hcop)
        have hterm_red (x : (ZMod (p ^ (m + 1)))ˣ) :
            eZMod ((((p : ℤ) * u₁ : ℤ) : ZMod (p ^ (m + 1))) * (x : ZMod (p ^ (m + 1))) +
              (((p : ℤ) * v₁ : ℤ) : ZMod (p ^ (m + 1))) * (↑(x⁻¹) : ZMod (p ^ (m + 1)))) =
            eZMod ((u₁ : ZMod (p ^ m)) * (red x : ZMod (p ^ m)) +
              (v₁ : ZMod (p ^ m)) * (↑((red x)⁻¹) : ZMod (p ^ m))) := by
          -- Both sides equal `eMod (p^m) (u₁ * x.val + v₁ * (x⁻¹).val)`!
          have hinv_red : (↑((red x)⁻¹) : ZMod (p ^ m)) =
              (((↑(x⁻¹) : ZMod (p ^ (m + 1))).val : ℕ) : ZMod (p ^ m)) := by
            have hmul1 : (red x : ZMod (p ^ m)) *
                (((↑(x⁻¹) : ZMod (p ^ (m + 1))).val : ℕ) : ZMod (p ^ m)) = 1 := by
              have hred_coe : (red x : ZMod (p ^ m)) =
                  (((x : ZMod (p ^ (m + 1))).val : ℕ) : ZMod (p ^ m)) := by simp [red]
              rw [hred_coe]
              have hdvd : ((p ^ (m + 1) : ℕ) : ℤ) ∣
                  (((x : ZMod (p ^ (m + 1))).val * (↑(x⁻¹) : ZMod (p ^ (m + 1))).val : ℕ) : ℤ) - 1 := by
                rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
                push_cast
                rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
                have hx1 : (x : ZMod (p ^ (m + 1))) * (↑(x⁻¹) : ZMod (p ^ (m + 1))) = 1 := by
                  exact_mod_cast Units.mul_inv x
                rw [hx1, sub_self]
              have hz0 : (((((x : ZMod (p ^ (m + 1))).val * (↑(x⁻¹) : ZMod (p ^ (m + 1))).val : ℕ) : ℤ) - 1 : ℤ) : ZMod (p ^ m)) = 0 :=
                (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
                  (dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (Nat.le_succ m)) hdvd)
              push_cast at hz0
              exact sub_eq_zero.mp hz0
            calc
              (↑((red x)⁻¹) : ZMod (p ^ m))
                  = (↑((red x)⁻¹) : ZMod (p ^ m)) *
                      ((red x : ZMod (p ^ m)) *
                        (((↑(x⁻¹) : ZMod (p ^ (m + 1))).val : ℕ) : ZMod (p ^ m))) := by
                    rw [hmul1, mul_one]
              _ = ((↑((red x)⁻¹) : ZMod (p ^ m)) * (red x : ZMod (p ^ m))) *
                    (((↑(x⁻¹) : ZMod (p ^ (m + 1))).val : ℕ) : ZMod (p ^ m)) := by ring
              _ = _ := by
                    have hc : (↑((red x)⁻¹) : ZMod (p ^ m)) * (red x : ZMod (p ^ m)) = 1 := by
                      exact_mod_cast Units.inv_mul (red x)
                    rw [hc, one_mul]
          let W_int : ℤ :=
            u₁ * ((x : ZMod (p ^ (m + 1))).val : ℤ) + v₁ * ((↑(x⁻¹) : ZMod (p ^ (m + 1))).val : ℤ)
          have hlhs : ((((p : ℤ) * u₁ : ℤ) : ZMod (p ^ (m + 1))) * (x : ZMod (p ^ (m + 1))) +
              (((p : ℤ) * v₁ : ℤ) : ZMod (p ^ (m + 1))) * (↑(x⁻¹) : ZMod (p ^ (m + 1)))) =
              (((p : ℤ) * W_int : ℤ) : ZMod (p ^ (m + 1))) := by
            dsimp [W_int]; push_cast
            rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            ring
          have hrhs : ((u₁ : ZMod (p ^ m)) * (red x : ZMod (p ^ m)) +
              (v₁ : ZMod (p ^ m)) * (↑((red x)⁻¹) : ZMod (p ^ m))) =
              (W_int : ZMod (p ^ m)) := by
            rw [hinv_red]
            have hred_coe : (red x : ZMod (p ^ m)) =
                (((x : ZMod (p ^ (m + 1))).val : ℕ) : ZMod (p ^ m)) := by simp [red]
            rw [hred_coe]; dsimp [W_int]; push_cast; ring
          rw [hlhs, hrhs, eZMod_intCast, eZMod_intCast, pow_succ]
          exact eMod_mul_scale (p ^ m) p hp.pos W_int
        simp_rw [hterm_red]
        rw [← sum_fiberwise_of_maps_to (g := red) (t := Finset.univ) (fun _ _ => mem_univ _),
          mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2], sum_const, nsmul_eq_mul]
        congr 1
        -- Exact fiber size `#(univ.filter fun x => red x = y) = p`!
        have hfib_p : #((Finset.univ : Finset ((ZMod (p ^ (m + 1)))ˣ)).filter fun x => red x = y) = p := by
          conv_rhs => rw [← card_range p]
          symm
          refine card_bij (s := Finset.range p)
            (fun j _ => ZMod.unitOfCoprime ((y : ZMod (p ^ m)).val + p ^ m * j) ?_)
            ?_ ?_ ?_
          · have hcop_m : Nat.Coprime (y : ZMod (p ^ m)).val (p ^ m) := by
              rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact y.isUnit
            have hcop_p : Nat.Coprime (y : ZMod (p ^ m)).val p :=
              (Nat.coprime_pow_right_iff hm _ _).mp hcop_m
            refine Nat.Coprime.pow_right (m + 1) (hp.coprime_iff_not_dvd.mpr ?_).symm
            intro hd
            have hd2 : p ∣ p ^ m * j := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) j
            exact (hp.coprime_iff_not_dvd.mp hcop_p.symm) (by simpa using Nat.dvd_sub hd hd2)
          · intro j hj
            rw [mem_range] at hj
            rw [mem_filter]
            refine ⟨mem_univ _, Units.ext ?_⟩
            have hlt : (y : ZMod (p ^ m)).val + p ^ m * j < p ^ (m + 1) := by
              have hy_lt := ZMod.val_lt (y : ZMod (p ^ m))
              have : p ^ (m + 1) = p ^ m * p := pow_succ p m
              nlinarith
            change (((((y : ZMod (p ^ m)).val + p ^ m * j : ℕ) : ZMod (p ^ (m + 1))).val : ℕ) :
              ZMod (p ^ m)) = (y : ZMod (p ^ m))
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_mul,
              ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
          · intro j₁ hj₁ j₂ hj₂ he
            rw [mem_range] at hj₁ hj₂
            have hlt₁ : (y : ZMod (p ^ m)).val + p ^ m * j₁ < p ^ (m + 1) := by
              have := ZMod.val_lt (y : ZMod (p ^ m)); rw [pow_succ]; nlinarith
            have hlt₂ : (y : ZMod (p ^ m)).val + p ^ m * j₂ < p ^ (m + 1) := by
              have := ZMod.val_lt (y : ZMod (p ^ m)); rw [pow_succ]; nlinarith
            have hv := congrArg (fun u : (ZMod (p ^ (m + 1)))ˣ => (u : ZMod (p ^ (m + 1))).val) he
            simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hlt₁,
              Nat.mod_eq_of_lt hlt₂] at hv
            exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos m) (by omega)
          · intro x hx
            have hry : red x = y := (mem_filter.mp hx).2
            have hmod : (x : ZMod (p ^ (m + 1))).val % p ^ m = (y : ZMod (p ^ m)).val := by
              have := congrArg (fun u : (ZMod (p ^ m))ˣ => (u : ZMod (p ^ m)).val) hry
              simp only [red, ZMod.coe_unitOfCoprime, ZMod.val_natCast] at this
              exact this
            let j := (x : ZMod (p ^ (m + 1))).val / p ^ m
            have hj_lt : j < p := by
              dsimp [j]
              apply Nat.div_lt_of_lt_mul
              rw [← pow_succ]
              exact ZMod.val_lt (x : ZMod (p ^ (m + 1)))
            refine ⟨j, mem_range.mpr hj_lt, Units.ext ?_⟩
            dsimp [j]
            rw [← hmod, Nat.mod_add_div, ZMod.natCast_zmod_val]
        exact_mod_cast hfib_p
      rw [hpull, norm_mul, Complex.norm_natCast]
      have hgcd_scale : Nat.gcd (Nat.gcd u.natAbs v.natAbs) (p ^ (m + 1)) =
          p * Nat.gcd (Nat.gcd u₁.natAbs v₁.natAbs) (p ^ m) := by
        rw [hu₁, hv₁, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
          ← Nat.gcd_mul_left, pow_succ', ← Nat.gcd_mul_left]
      rw [hgcd_scale]
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      calc
        (p : ℝ) * ‖kloosterman (p ^ m) u₁ v₁‖
            ≤ (p : ℝ) * (4 * ((p ^ m : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
                (Nat.gcd (Nat.gcd u₁.natAbs v₁.natAbs) (p ^ m) : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (ih u₁ v₁) hp_pos.le
        _ = 4 * (((p : ℝ) ^ (3 / 4 : ℝ) * ((p ^ m : ℕ) : ℝ) ^ (3 / 4 : ℝ))) *
              (((p : ℝ) ^ (1 / 4 : ℝ) *
                (Nat.gcd (Nat.gcd u₁.natAbs v₁.natAbs) (p ^ m) : ℝ) ^ (1 / 4 : ℝ))) := by
          have hp_split : (p : ℝ) = (p : ℝ) ^ (3 / 4 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_add hp_pos]; norm_num
          conv_lhs => rw [hp_split]
          ring
        _ = 4 * ((p ^ (m + 1) : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
              ((p * Nat.gcd (Nat.gcd u₁.natAbs v₁.natAbs) (p ^ m) : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.mul_rpow hp_pos.le (by positivity), ← Real.mul_rpow hp_pos.le (by positivity),
            pow_succ']
          push_cast
          rfl
    · -- Primitive case `¬ (p ∣ u.natAbs ∧ p ∣ v.natAbs)` at `k = m + 1 ≥ 2`.
      have h1 : (1 : ℝ) ≤ (Nat.gcd (Nat.gcd u.natAbs v.natAbs) (p ^ (m + 1)) : ℝ) ^ (1 / 4 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast Nat.gcd_pos_of_pos_right _ (pow_pos hp.pos _))
          (by norm_num)
      have hprim_bound := norm_kloosterman_prime_pow_coprime_le hp (by omega : 2 ≤ m + 1) hboth
      exact hprim_bound.trans (le_mul_of_one_le_right (by positivity) h1)

/-- Global complete Kloosterman sum bound across all positive moduli `q ≥ 1`:
`‖kloosterman q u v‖ ≤ 4^{ω(q)} * q^{3/4} * gcd(|u|, |v|, q)^{1/4}`. -/
theorem norm_kloosterman_le (q : ℕ) [NeZero q] (u v : ℤ) :
    ‖kloosterman q u v‖ ≤
      (4 : ℝ) ^ (ω q) * (q : ℝ) ^ (3 / 4 : ℝ) *
        (Nat.gcd (Nat.gcd u.natAbs v.natAbs) q : ℝ) ^ (1 / 4 : ℝ) := by
  revert u v
  refine Nat.recOnPosPrimePosCoprime
    (motive := fun n => ∀ [NeZero n] (u v : ℤ),
      ‖kloosterman n u v‖ ≤
        (4 : ℝ) ^ (ω n) * (n : ℝ) ^ (3 / 4 : ℝ) *
          (Nat.gcd (Nat.gcd u.natAbs v.natAbs) n : ℝ) ^ (1 / 4 : ℝ))
    ?_ ?_ ?_ ?_ q
  · intro p k hp hk _ u v
    have : NeZero p := ⟨hp.ne_zero⟩
    have hω : ω (p ^ k) = 1 := ArithmeticFunction.cardDistinctFactors_apply_prime_pow hp hk.ne'
    rw [hω, pow_one]
    exact norm_kloosterman_prime_pow_le hp hk u v
  · intro h0 _ _
    exact False.elim (h0.out rfl)
  · intro _ u v
    rw [kloosterman_one]
    simp
  · intro q₁ q₂ hq1 hq2 hcop ih1 ih2 _ u v
    have : NeZero q₁ := ⟨by omega⟩
    have : NeZero q₂ := ⟨by omega⟩
    obtain ⟨a₁, a₂, hcop2, hcop1, hmul⟩ := kloosterman_mul_coprime hcop u v
    rw [hmul, norm_mul]
    have hω_add : ω (q₁ * q₂) = ω q₁ + ω q₂ :=
      ArithmeticFunction.cardDistinctFactors_mul hcop
    have hgcd_mul : Nat.gcd (Nat.gcd u.natAbs v.natAbs) (q₁ * q₂) =
        Nat.gcd (Nat.gcd u.natAbs v.natAbs) q₁ * Nat.gcd (Nat.gcd u.natAbs v.natAbs) q₂ :=
      hcop.gcd_mul (Nat.gcd u.natAbs v.natAbs)
    calc
      ‖kloosterman q₁ (a₂ * u) (a₂ * v)‖ * ‖kloosterman q₂ (a₁ * u) (a₁ * v)‖
          ≤ ((4 : ℝ) ^ (ω q₁) * (q₁ : ℝ) ^ (3 / 4 : ℝ) *
              (Nat.gcd (Nat.gcd (a₂ * u).natAbs (a₂ * v).natAbs) q₁ : ℝ) ^ (1 / 4 : ℝ)) *
            ((4 : ℝ) ^ (ω q₂) * (q₂ : ℝ) ^ (3 / 4 : ℝ) *
              (Nat.gcd (Nat.gcd (a₁ * u).natAbs (a₁ * v).natAbs) q₂ : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul (ih1 _ _) (ih2 _ _) (norm_nonneg _) (by positivity)
      _ = ((4 : ℝ) ^ (ω q₁) * (4 : ℝ) ^ (ω q₂)) *
            ((q₁ : ℝ) ^ (3 / 4 : ℝ) * (q₂ : ℝ) ^ (3 / 4 : ℝ)) *
            ((Nat.gcd (Nat.gcd u.natAbs v.natAbs) q₁ : ℝ) ^ (1 / 4 : ℝ) *
              (Nat.gcd (Nat.gcd u.natAbs v.natAbs) q₂ : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [gcd3_mul_coprime_int a₂ u v q₁ hcop2, gcd3_mul_coprime_int a₁ u v q₂ hcop1]
        ring
      _ = (4 : ℝ) ^ (ω (q₁ * q₂)) * ((q₁ * q₂ : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
            (Nat.gcd (Nat.gcd u.natAbs v.natAbs) (q₁ * q₂) : ℝ) ^ (1 / 4 : ℝ) := by
        rw [hω_add, pow_add, ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), hgcd_mul]
        push_cast
        rfl

/-- Incomplete Kloosterman sum `∑_{1 ≤ u ≤ X, gcd(u, q) = 1} e_q(w * u⁻¹)` for `q ≥ 1`. -/
def incompleteKloosterman (q : ℕ) [NeZero q] (w : ℤ) (X : ℕ) : ℂ :=
  ∑ u ∈ (Finset.Icc 1 X).filter (fun u => Nat.Coprime u q),
    eZMod ((w : ZMod q) * ((u : ZMod q))⁻¹)

/-- Pólya–Vinogradov completion bound for `incompleteKloosterman q w X`:
`‖incompleteKloosterman q w X‖ ≤ (X / q) * gcd(|w|, q) + 4^{ω(q)} * τ(q) * (1 + log q) * q^{3/4}`. -/
theorem norm_incompleteKloosterman_le (q : ℕ) [NeZero q] (w : ℤ) (X : ℕ) :
    ‖incompleteKloosterman q w X‖ ≤
      ((X : ℝ) / (q : ℝ)) * (Nat.gcd w.natAbs q : ℝ) +
        (4 : ℝ) ^ (ω q) * (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) *
          (q : ℝ) ^ (3 / 4 : ℝ) := by
  have hq_pos : 0 < q := NeZero.pos q
  have hq1_real : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
  have hlog_nonneg : 0 ≤ 1 + Real.log (q : ℝ) := by
    linarith [Real.log_nonneg hq1_real]
  by_cases hq_eq1 : q = 1
  · subst hq_eq1
    unfold incompleteKloosterman
    have h0 : ∀ z : ZMod 1, z = 0 := fun z => Subsingleton.elim z 0
    have hfilt : (Finset.Icc 1 X).filter (fun u => Nat.Coprime u 1) = Finset.Icc 1 X := by
      ext u; simp
    simp only [h0, eZMod_zero, hfilt, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_one, Complex.norm_natCast, Nat.gcd_one_right, Nat.cast_one, div_one]
    have : 0 ≤ (4 : ℝ) ^ (ω 1) * ((1 : ℕ).divisors.card : ℝ) * (1 + Real.log 1) *
        (1 : ℝ) ^ (3 / 4 : ℝ) := by positivity
    linarith
  -- Now `q ≥ 2`. Split `Icc 1 X` into `m = X / q` full periods of length `q` and `[m*q + 1, X]` of length `r₀ = X % q < q`.
  have hq2 : 2 ≤ q := by omega
  let m : ℕ := X / q
  let r₀ : ℕ := X % q
  have hX_split : X = m * q + r₀ := (Nat.div_add_mod' X q).symm
  let f (u : ℕ) : ℂ := if Nat.Coprime u q then eZMod ((w : ZMod q) * ((u : ZMod q))⁻¹) else 0
  have hf_per (u j : ℕ) : f (u + j * q) = f u := by
    dsimp [f]
    have hcop_iff : Nat.Coprime (u + j * q) q ↔ Nat.Coprime u q := by
      rw [Nat.coprime_add_mul_right_left]
    have hcast_eq : ((u + j * q : ℕ) : ZMod q) = (u : ZMod q) := by
      push_cast; simp
    by_cases hc : Nat.Coprime u q
    · rw [ite_eq_left (hcop_iff.mpr hc), ite_eq_left hc, hcast_eq]
    · rw [ite_eq_right (mt hcop_iff.mp hc), ite_eq_right hc]
  have hinc_eq : incompleteKloosterman q w X = ∑ u ∈ Finset.Icc 1 X, f u := by
    unfold incompleteKloosterman
    rw [sum_filter]
  -- Evaluate one full period `∑ u ∈ Icc 1 q, f u = kloosterman q 0 w`.
  have hfull_period' : ∑ u ∈ Finset.Icc 1 q, f u = kloosterman q 0 w := by
    have h0_eq : ∑ u ∈ Finset.Icc 1 q, f u = ∑ u ∈ Finset.range q, f u := by
      have h1 : ∑ u ∈ Finset.Icc 1 q, f u = (∑ u ∈ Finset.Icc 1 (q - 1), f u) + f q := by
        have hq_sub : q - 1 + 1 = q := by omega
        conv_lhs => rw [← hq_sub, Finset.sum_Icc_succ_top (by omega : 1 ≤ q - 1 + 1)]
        rw [hq_sub]
      have h2 : ∑ u ∈ Finset.range q, f u = f 0 + ∑ u ∈ Finset.Icc 1 (q - 1), f u := by
        have hrange_eq : Finset.range q = insert 0 (Finset.Icc 1 (q - 1)) := by
          ext u; simp only [mem_range, mem_insert, mem_Icc]; omega
        rw [hrange_eq, Finset.sum_insert (by simp)]
      have hf0 : f q = f 0 := by simpa using hf_per 0 1
      rw [h1, h2, hf0, add_comm]
    rw [h0_eq]
    dsimp [f]
    rw [← sum_filter]
    unfold kloosterman
    simp only [Int.cast_zero, zero_mul, zero_add]
    refine sum_bij (fun u hu => ZMod.unitOfCoprime u (mem_filter.mp hu).2) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro u₁ hu₁ u₂ hu₂ he
      have hlt₁ := mem_range.mp (mem_filter.mp hu₁).1
      have hlt₂ := mem_range.mp (mem_filter.mp hu₂).1
      have hv := congrArg (fun x : (ZMod q)ˣ => (x : ZMod q).val) he
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] using hv
    · intro x _
      have hcop : Nat.Coprime (x : ZMod q).val q := by
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact x.isUnit
      refine ⟨(x : ZMod q).val, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), hcop⟩, ?_⟩
      apply Units.ext
      simp
    · intro u hu
      congr 2
  -- Split `∑ u ∈ Icc 1 (m * q + r₀), f u = m * kloosterman q 0 w + ∑ u ∈ Icc 1 r₀, f u` by induction on `m`.
  have h_decomp : ∀ m₀ : ℕ,
      ∑ u ∈ Finset.Icc 1 (m₀ * q + r₀), f u =
        (m₀ : ℂ) * kloosterman q 0 w + ∑ u ∈ Finset.Icc 1 r₀, f u := by
    intro m₀
    induction m₀ with
    | zero => simp
    | succ k ih =>
      have hsplit_k : Finset.Icc 1 ((k + 1) * q + r₀) =
          Finset.Icc 1 (k * q + r₀) ∪ Finset.Icc (k * q + r₀ + 1) ((k + 1) * q + r₀) := by
        ext u; simp only [mem_union, mem_Icc]
        have : k * q + r₀ ≤ (k + 1) * q + r₀ := by nlinarith
        omega
      have hdisj_k : Disjoint (Finset.Icc 1 (k * q + r₀))
          (Finset.Icc (k * q + r₀ + 1) ((k + 1) * q + r₀)) := by
        rw [disjoint_left]; intro u h1 h2; rw [mem_Icc] at h1 h2; omega
      rw [hsplit_k, sum_union hdisj_k, ih]
      have hshift_block : ∑ u ∈ Finset.Icc (k * q + r₀ + 1) ((k + 1) * q + r₀), f u =
          kloosterman q 0 w := by
        -- Shift by `u = v + k * q` (`v ∈ Icc (r₀ + 1) (q + r₀)`), which has the same mod-`q` sum as `Icc 1 q`!
        have hs1 : ∑ u ∈ Finset.Icc (k * q + r₀ + 1) ((k + 1) * q + r₀), f u =
            ∑ v ∈ Finset.Icc (r₀ + 1) (q + r₀), f v := by
          refine sum_bij (fun u _ => u - k * q) ?_ ?_ ?_ ?_
          · intro u hu; rw [mem_Icc] at hu ⊢
            have : (k + 1) * q = k * q + q := Nat.succ_mul k q
            constructor <;> omega
          · intro u₁ hu₁ u₂ hu₂ he; rw [mem_Icc] at hu₁ hu₂; omega
          · intro v hv; rw [mem_Icc] at hv
            refine ⟨v + k * q, mem_Icc.mpr ⟨by omega, by nlinarith⟩, by omega⟩
          · intro u hu; rw [mem_Icc] at hu
            have : u = (u - k * q) + k * q := by omega
            conv_lhs => rw [this, hf_per]
        rw [hs1, ← hfull_period']
        -- Split `Icc (r₀ + 1) (q + r₀) = Icc (r₀ + 1) q ∪ Icc (q + 1) (q + r₀)` and shift the second half by `-q`!
        have hr_le : r₀ ≤ q := (Nat.mod_lt X hq_pos).le
        have h_a : Finset.Icc 1 q = Finset.Icc 1 r₀ ∪ Finset.Icc (r₀ + 1) q := by
          ext v; simp only [mem_union, mem_Icc]; omega
        have hd_a : Disjoint (Finset.Icc 1 r₀) (Finset.Icc (r₀ + 1) q) := by
          rw [disjoint_left]; intro v h1 h2; rw [mem_Icc] at h1 h2; omega
        have h_b : Finset.Icc (r₀ + 1) (q + r₀) =
            Finset.Icc (r₀ + 1) q ∪ Finset.Icc (q + 1) (q + r₀) := by
          ext v; simp only [mem_union, mem_Icc]; omega
        have hd_b : Disjoint (Finset.Icc (r₀ + 1) q) (Finset.Icc (q + 1) (q + r₀)) := by
          rw [disjoint_left]; intro v h1 h2; rw [mem_Icc] at h1 h2; omega
        rw [h_a, sum_union hd_a, h_b, sum_union hd_b, add_comm (∑ x ∈ Finset.Icc 1 r₀, f x)]
        congr 1
        refine sum_bij (fun v _ => v - q) ?_ ?_ ?_ ?_
        · intro v hv; rw [mem_Icc] at hv ⊢; omega
        · intro v₁ hv₁ v₂ hv₂ he; rw [mem_Icc] at hv₁ hv₂; omega
        · intro v hv; rw [mem_Icc] at hv
          exact ⟨v + q, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro v hv; rw [mem_Icc] at hv
          have : v = (v - q) + 1 * q := by omega
          conv_lhs => rw [this, hf_per]
      rw [hshift_block]
      push_cast
      ring
  -- Complete the remainder sum `∑ u ∈ Icc 1 r₀, f u` (`0 ≤ r₀ < q`) by finite Fourier inversion on `ZMod q`.
  have hr₀_lt : r₀ < q := Nat.mod_lt X hq_pos
  have hrem_fourier :
      ∑ u ∈ Finset.Icc 1 r₀, f u =
        ((r₀ : ℂ) / (q : ℂ)) * kloosterman q 0 w +
          (1 / (q : ℂ)) * ∑ k ∈ Finset.Icc 1 (q - 1),
            (∑ y ∈ Finset.Icc (1 : ℤ) (r₀ : ℤ), eMod q (-(k : ℤ) * y)) *
              kloosterman q (k : ℤ) w := by
    have hq_c : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    -- Rewrite `∑ u ∈ Icc 1 r₀, f u` as a sum over `x : (ZMod q)ˣ` with indicator `1 ≤ (x : ZMod q).val ≤ r₀`.
    have hlhs_units : ∑ u ∈ Finset.Icc 1 r₀, f u =
        ∑ x : (ZMod q)ˣ,
          (if 1 ≤ (x : ZMod q).val ∧ (x : ZMod q).val ≤ r₀ then (1 : ℂ) else 0) *
            eZMod ((w : ZMod q) * (↑(x⁻¹) : ZMod q)) := by
      dsimp [f]
      simp_rw [ite_mul, one_mul, zero_mul, ← sum_filter]
      refine sum_bij (fun u hu => ZMod.unitOfCoprime u (mem_filter.mp hu).2) ?_ ?_ ?_ ?_
      · intro u hu
        obtain ⟨hIcc, hcop⟩ := mem_filter.mp hu
        rw [mem_Icc] at hIcc
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hlt : u < q := lt_of_le_of_lt hIcc.2 hr₀_lt
        simp [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, hIcc.1, hIcc.2]
      · intro u₁ hu₁ u₂ hu₂ he
        have hlt₁ : u₁ < q := lt_of_le_of_lt (mem_Icc.mp (mem_filter.mp hu₁).1).2 hr₀_lt
        have hlt₂ : u₂ < q := lt_of_le_of_lt (mem_Icc.mp (mem_filter.mp hu₂).1).2 hr₀_lt
        have hv := congrArg (fun x : (ZMod q)ˣ => (x : ZMod q).val) he
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] using hv
      · intro x hx
        obtain ⟨_, hv1, hv2⟩ := mem_filter.mp hx
        have hcop : Nat.Coprime (x : ZMod q).val q := by
          rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact x.isUnit
        refine ⟨(x : ZMod q).val, mem_filter.mpr ⟨mem_Icc.mpr ⟨hv1, hv2⟩, hcop⟩, ?_⟩
        apply Units.ext; simp
      · intro u hu
        congr 2
    -- For every `z : ZMod q`, `(1 / q) * ∑ k ∈ range q, ∑ y ∈ Icc 1 r₀, eZMod (k * (z - y))` equals the indicator!
    have hind (z : ZMod q) :
        (if 1 ≤ z.val ∧ z.val ≤ r₀ then (1 : ℂ) else 0) =
          (1 / (q : ℂ)) * ∑ k ∈ Finset.range q,
            (∑ y ∈ Finset.Icc (1 : ℤ) (r₀ : ℤ), eMod q (-(k : ℤ) * y)) *
              eZMod ((k : ZMod q) * z) := by
      have hswap : ∑ k ∈ Finset.range q,
            (∑ y ∈ Finset.Icc (1 : ℤ) (r₀ : ℤ), eMod q (-(k : ℤ) * y)) * eZMod ((k : ZMod q) * z) =
          ∑ y ∈ Finset.Icc (1 : ℤ) (r₀ : ℤ),
            ∑ k : ZMod q, eZMod ((z - (y : ZMod q)) * k) := by
        simp_rw [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        -- Biject `k ∈ range q` with `k : ZMod q`.
        refine sum_bij (fun k _ => (k : ZMod q)) (fun _ _ => mem_univ _) ?_ ?_ ?_
        · intro k₁ hk₁ k₂ hk₂ he
          have hv := congrArg ZMod.val he
          rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hk₁),
            Nat.mod_eq_of_lt (mem_range.mp hk₂)] at hv
        · intro kz _
          exact ⟨kz.val, mem_range.mpr (ZMod.val_lt kz), ZMod.natCast_zmod_val kz⟩
        · intro k _
          rw [← eZMod_intCast, ← eZMod_add]
          congr 1
          push_cast
          ring
      rw [hswap]
      simp_rw [sum_eZMod_mul]
      -- Note `z - (y : ZMod q) = 0 ↔ y = z.val` for `y ∈ Icc 1 r₀` (since `1 ≤ y ≤ r₀ < q`).
      by_cases hz_in : 1 ≤ z.val ∧ z.val ≤ r₀
      · rw [ite_eq_left hz_in]
        have hy_mem : (z.val : ℤ) ∈ Finset.Icc (1 : ℤ) (r₀ : ℤ) :=
          mem_Icc.mpr ⟨by exact_mod_cast hz_in.1, by exact_mod_cast hz_in.2⟩
        rw [sum_eq_single (z.val : ℤ)]
        · have hz_self : z - ((z.val : ℤ) : ZMod q) = 0 := by simp
          rw [ite_eq_left hz_self, one_div_mul_cancel hq_c]
        · intro y hy hne
          rw [ite_eq_right]
          intro hsub
          have hy_eq : (y : ZMod q) = z := (sub_eq_zero.mp hsub).symm
          rw [mem_Icc] at hy
          have hynat : y = (y.toNat : ℤ) := by omega
          have hlt : y.toNat < q := by omega
          have hval : (y : ZMod q).val = y.toNat := by
            conv_lhs => rw [hynat]
            rw [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          rw [hy_eq] at hval
          apply hne
          omega
        · intro hnot; exact False.elim (hnot hy_mem)
      · rw [ite_eq_right hz_in]
        have hzero_all : ∀ y ∈ Finset.Icc (1 : ℤ) (r₀ : ℤ),
            (if z - (y : ZMod q) = 0 then (q : ℂ) else 0) = 0 := by
          intro y hy
          rw [ite_eq_right]
          intro hsub
          have hy_eq : (y : ZMod q) = z := (sub_eq_zero.mp hsub).symm
          rw [mem_Icc] at hy
          have hynat : y = (y.toNat : ℤ) := by omega
          have hlt : y.toNat < q := by omega
          have hval : z.val = y.toNat := by
            rw [← hy_eq]
            conv_lhs => rw [hynat]
            rw [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          exact hz_in ⟨by omega, by omega⟩
        rw [sum_eq_zero hzero_all, mul_zero]
    rw [hlhs_units]
    simp_rw [hind]
    simp_rw [mul_assoc, ← mul_sum, sum_mul]
    rw [sum_comm]
    -- Split `k ∈ range q` into `k = 0` and `k ∈ Icc 1 (q - 1)`.
    have hrange_split : Finset.range q = insert 0 (Finset.Icc 1 (q - 1)) := by
      ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hrange_split, sum_insert (by simp), mul_add]
    congr 1
    · -- `k = 0` mode:
      simp only [Nat.cast_zero, CharP.cast_eq_zero, neg_zero, zero_mul, eMod_zero, eZMod_zero,
        one_mul, mul_one, sum_const, Int.card_Icc]
      have hcard_r₀ : ((r₀ : ℤ) + 1 - 1).toNat = r₀ := by omega
      rw [hcard_r₀]
      unfold kloosterman
      simp only [Int.cast_zero, zero_mul, zero_add, nsmul_eq_mul, ← mul_sum]
      ring
    · -- `1 ≤ k ≤ q - 1` modes:
      congr 1
      refine sum_congr rfl fun k _ => ?_
      unfold kloosterman
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_assoc, ← eZMod_add]
      push_cast
      rfl
  conv_lhs => rw [hinc_eq, hX_split, h_decomp m, hrem_fourier, ← add_assoc]
  have hcombine0 : (m : ℂ) * kloosterman q 0 w + ((r₀ : ℂ) / (q : ℂ)) * kloosterman q 0 w =
      ((X : ℂ) / (q : ℂ)) * kloosterman q 0 w := by
    have hq_c : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    have hXc : (X : ℂ) = (m : ℂ) * (q : ℂ) + (r₀ : ℂ) := by exact_mod_cast hX_split
    rw [hXc]
    field_simp [hq_c]
  conv_lhs => rw [hcombine0]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- Zero-frequency + full-period Ramanujan bound:
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_kloosterman_zero_left_le q w) (by positivity)
  · -- Nonzero frequencies `1 ≤ k ≤ q - 1`:
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hsum_k :
        ‖∑ k ∈ Finset.Icc 1 (q - 1),
          (∑ y ∈ Finset.Icc (1 : ℤ) (r₀ : ℤ), eMod q (-(k : ℤ) * y)) *
            kloosterman q (k : ℤ) w‖ ≤
          (q : ℝ) * ((4 : ℝ) ^ (ω q) * (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) *
            (q : ℝ) ^ (3 / 4 : ℝ)) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm_le (k : ℕ) (hk : k ∈ Finset.Icc 1 (q - 1)) :
          ‖(∑ y ∈ Finset.Icc (1 : ℤ) (r₀ : ℤ), eMod q (-(k : ℤ) * y)) *
              kloosterman q (k : ℤ) w‖ ≤
            ((q : ℝ) * (4 : ℝ) ^ (ω q) * (q : ℝ) ^ (3 / 4 : ℝ)) *
              ((Nat.gcd k q : ℝ) ^ (1 / 4 : ℝ) / (2 * ((min k (q - k) : ℕ) : ℝ))) := by
        rw [mem_Icc] at hk
        rw [norm_mul]
        have hg := norm_geom_sum_eMod_neg_Icc_le hk.1 (by omega : k < q) 1 (r₀ : ℤ)
        have hkloos := norm_kloosterman_le q (k : ℤ) w
        have hgcd_le : (Nat.gcd (Nat.gcd (k : ℤ).natAbs w.natAbs) q : ℝ) ^ (1 / 4 : ℝ) ≤
            (Nat.gcd k q : ℝ) ^ (1 / 4 : ℝ) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
          rw [Int.natAbs_natCast]
          exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_right k hq_pos)
            (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
              (Nat.gcd_dvd_right _ _))
        have hkloos' : ‖kloosterman q (k : ℤ) w‖ ≤
            (4 : ℝ) ^ (ω q) * (q : ℝ) ^ (3 / 4 : ℝ) * (Nat.gcd k q : ℝ) ^ (1 / 4 : ℝ) :=
          hkloos.trans (mul_le_mul_of_nonneg_left hgcd_le (by positivity))
        calc
          ‖∑ y ∈ Finset.Icc (1 : ℤ) (r₀ : ℤ), eMod q (-(k : ℤ) * y)‖ * ‖kloosterman q (k : ℤ) w‖
              ≤ ((q : ℝ) / (2 * ((min k (q - k) : ℕ) : ℝ))) *
                  ((4 : ℝ) ^ (ω q) * (q : ℝ) ^ (3 / 4 : ℝ) * (Nat.gcd k q : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul hg hkloos' (norm_nonneg _) (by positivity)
          _ = ((q : ℝ) * (4 : ℝ) ^ (ω q) * (q : ℝ) ^ (3 / 4 : ℝ)) *
                ((Nat.gcd k q : ℝ) ^ (1 / 4 : ℝ) / (2 * ((min k (q - k) : ℕ) : ℝ))) := by ring
      refine (sum_le_sum hterm_le).trans ?_
      rw [← mul_sum]
      suffices hhar : ∑ k ∈ Finset.Icc 1 (q - 1),
            ((Nat.gcd k q : ℝ) ^ (1 / 4 : ℝ) / (2 * ((min k (q - k) : ℕ) : ℝ))) ≤
          (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) by
        calc
          ((q : ℝ) * (4 : ℝ) ^ (ω q) * (q : ℝ) ^ (3 / 4 : ℝ)) *
              (∑ k ∈ Finset.Icc 1 (q - 1),
                ((Nat.gcd k q : ℝ) ^ (1 / 4 : ℝ) / (2 * ((min k (q - k) : ℕ) : ℝ))))
              ≤ ((q : ℝ) * (4 : ℝ) ^ (ω q) * (q : ℝ) ^ (3 / 4 : ℝ)) *
                  ((q.divisors.card : ℝ) * (1 + Real.log (q : ℝ))) :=
            mul_le_mul_of_nonneg_left hhar (by positivity)
          _ = (q : ℝ) * ((4 : ℝ) ^ (ω q) * (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) *
                (q : ℝ) ^ (3 / 4 : ℝ)) := by ring
      -- Bound `1 / (2 * min k (q - k)) ≤ 1 / (2 * k) + 1 / (2 * (q - k))` and reflect `k ↔ q - k`!
      have hmin_split (k : ℕ) (hk : k ∈ Finset.Icc 1 (q - 1)) :
          (Nat.gcd k q : ℝ) ^ (1 / 4 : ℝ) / (2 * ((min k (q - k) : ℕ) : ℝ)) ≤
            (1 / 2 : ℝ) * ((Nat.gcd k q : ℝ) ^ (1 / 4 : ℝ) / (k : ℝ)) +
              (1 / 2 : ℝ) * ((Nat.gcd (q - k) q : ℝ) ^ (1 / 4 : ℝ) / ((q - k : ℕ) : ℝ)) := by
        rw [mem_Icc] at hk
        have hgcd_sym : Nat.gcd (q - k) q = Nat.gcd k q := by
          apply Nat.dvd_antisymm
          · exact Nat.dvd_gcd
              (by
                have h1 := Nat.dvd_sub (Nat.gcd_dvd_right (q - k) q) (Nat.gcd_dvd_left (q - k) q)
                rwa [Nat.sub_sub_self (by omega : k ≤ q)] at h1)
              (Nat.gcd_dvd_right _ _)
          · exact Nat.dvd_gcd
              (Nat.dvd_sub (Nat.gcd_dvd_right k q) (Nat.gcd_dvd_left k q))
              (Nat.gcd_dvd_right _ _)
        rw [hgcd_sym]
        rcases le_total k (q - k) with hle | hge
        · rw [min_eq_left hle]
          have h1 : (Nat.gcd k q : ℝ) ^ (1 / 4 : ℝ) / (2 * (k : ℝ)) =
              (1 / 2 : ℝ) * ((Nat.gcd k q : ℝ) ^ (1 / 4 : ℝ) / (k : ℝ)) := by ring
          rw [h1]
          exact le_add_of_nonneg_right (by positivity)
        · rw [min_eq_right hge]
          have h2 : (Nat.gcd k q : ℝ) ^ (1 / 4 : ℝ) / (2 * ((q - k : ℕ) : ℝ)) =
              (1 / 2 : ℝ) * ((Nat.gcd k q : ℝ) ^ (1 / 4 : ℝ) / ((q - k : ℕ) : ℝ)) := by ring
          rw [h2]
          exact le_add_of_nonneg_left (by positivity)
      refine (sum_le_sum hmin_split).trans ?_
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      have hrefl : ∑ k ∈ Finset.Icc 1 (q - 1),
            ((Nat.gcd (q - k) q : ℝ) ^ (1 / 4 : ℝ) / ((q - k : ℕ) : ℝ)) =
          ∑ k ∈ Finset.Icc 1 (q - 1), ((Nat.gcd k q : ℝ) ^ (1 / 4 : ℝ) / (k : ℝ)) := by
        refine sum_bij (fun k _ => q - k) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro k hk; rw [mem_Icc] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ he; rw [mem_Icc] at hk₁ hk₂; omega
        · intro k hk; rw [mem_Icc] at hk
          exact ⟨q - k, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      rw [hrefl]
      have hhalf : (1 / 2 : ℝ) * (∑ k ∈ Finset.Icc 1 (q - 1),
            ((Nat.gcd k q : ℝ) ^ (1 / 4 : ℝ) / (k : ℝ))) +
          (1 / 2 : ℝ) * (∑ k ∈ Finset.Icc 1 (q - 1),
            ((Nat.gcd k q : ℝ) ^ (1 / 4 : ℝ) / (k : ℝ))) =
          ∑ k ∈ Finset.Icc 1 (q - 1), ((Nat.gcd k q : ℝ) ^ (1 / 4 : ℝ) / (k : ℝ)) := by ring
      rw [hhalf]
      -- Group `k ∈ Icc 1 (q - 1)` fiberwise by `d = Nat.gcd k q ∈ q.divisors`!
      have hmaps_d : ∀ k ∈ Finset.Icc 1 (q - 1), Nat.gcd k q ∈ q.divisors := by
        intro k _
        exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k q, hq_pos.ne'⟩
      rw [← sum_fiberwise_of_maps_to hmaps_d]
      have hfib_d (d : ℕ) (hd : d ∈ q.divisors) :
          ∑ k ∈ (Finset.Icc 1 (q - 1)).filter (fun k => Nat.gcd k q = d),
            ((Nat.gcd k q : ℝ) ^ (1 / 4 : ℝ) / (k : ℝ)) ≤
            1 + Real.log (q : ℝ) := by
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
        -- Every `k` in the fiber has `k = d * j` with `j ∈ Icc 1 q`, and `d^(1/4) / (d * j) ≤ 1 / j`!
        calc
          ∑ k ∈ (Finset.Icc 1 (q - 1)).filter (fun k => Nat.gcd k q = d),
              ((Nat.gcd k q : ℝ) ^ (1 / 4 : ℝ) / (k : ℝ))
              ≤ ∑ k ∈ (Finset.Icc 1 (q - 1)).filter (fun k => Nat.gcd k q = d),
                  ((d : ℝ) / (k : ℝ)) := by
                refine sum_le_sum fun k hk => ?_
                rw [(mem_filter.mp hk).2]
                gcongr
                exact Real.rpow_le_self_of_one_le hd1 (by norm_num)
          _ ≤ ∑ j ∈ Finset.Icc 1 q, (j : ℝ)⁻¹ := by
                -- Inject `k ↦ k / d` into `Icc 1 q`!
                have hinj_sum :
                    ∑ k ∈ (Finset.Icc 1 (q - 1)).filter (fun k => Nat.gcd k q = d),
                      ((d : ℝ) / (k : ℝ)) =
                    ∑ j ∈ ((Finset.Icc 1 (q - 1)).filter (fun k => Nat.gcd k q = d)).image
                      (· / d), (j : ℝ)⁻¹ := by
                  rw [sum_image]
                  · refine sum_congr rfl fun k hk => ?_
                    have hdvd : d ∣ k := by
                      rw [← (mem_filter.mp hk).2]; exact Nat.gcd_dvd_left k q
                    obtain ⟨j, rfl⟩ := hdvd
                    rw [Nat.mul_div_cancel_left j hd_pos, Nat.cast_mul]
                    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
                    field_simp [hd_ne]
                  · intro k₁ hk₁ k₂ hk₂ he
                    have hd₁ : d ∣ k₁ := by
                      rw [← (mem_filter.mp hk₁).2]; exact Nat.gcd_dvd_left k₁ q
                    have hd₂ : d ∣ k₂ := by
                      rw [← (mem_filter.mp hk₂).2]; exact Nat.gcd_dvd_left k₂ q
                    dsimp at he
                    rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, he]
                rw [hinj_sum]
                refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
                intro j hj
                obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
                obtain ⟨hkIcc, hgcd_k⟩ := mem_filter.mp hk
                rw [mem_Icc] at hkIcc ⊢
                have hdvd : d ∣ k := by rw [← hgcd_k]; exact Nat.gcd_dvd_left k q
                have hk_ge : d ≤ k := Nat.le_of_dvd hkIcc.1 hdvd
                exact ⟨Nat.div_pos hk_ge hd_pos, (Nat.div_le_self k d).trans (by omega)⟩
          _ ≤ 1 + Real.log (q : ℝ) :=
                TruthMines.Core.NumberTheory.Sieve.sum_inv_le_log q hq_pos
      calc
        ∑ d ∈ q.divisors,
            ∑ k ∈ (Finset.Icc 1 (q - 1)).filter (fun k => Nat.gcd k q = d),
              ((Nat.gcd k q : ℝ) ^ (1 / 4 : ℝ) / (k : ℝ))
            ≤ ∑ _d ∈ q.divisors, (1 + Real.log (q : ℝ)) := sum_le_sum hfib_d
        _ = (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) := by
            rw [sum_const, nsmul_eq_mul]
    have hq_real_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    calc
      1 / (q : ℝ) * ‖∑ k ∈ Finset.Icc 1 (q - 1),
          (∑ y ∈ Finset.Icc (1 : ℤ) (r₀ : ℤ), eMod q (-(k : ℤ) * y)) *
            kloosterman q (k : ℤ) w‖
          ≤ 1 / (q : ℝ) * ((q : ℝ) * ((4 : ℝ) ^ (ω q) * (q.divisors.card : ℝ) *
              (1 + Real.log (q : ℝ)) * (q : ℝ) ^ (3 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_k (by positivity)
      _ = (4 : ℝ) ^ (ω q) * (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) *
            (q : ℝ) ^ (3 / 4 : ℝ) := by
        rw [one_div, inv_mul_cancel_left₀ hq_real_pos.ne']

end RankOneWonderfulCampana
