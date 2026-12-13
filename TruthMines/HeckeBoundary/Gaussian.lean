module

public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.NumberTheory.PrimesCongruentOne
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# A finite alphabet obstruction at conjugate Gaussian primes

At a split prime write the Gaussian generator as `a + b I`. The two
weight-one angular factors have quotient `(a + b I) / (a - b I)`.
Any common scalar depending on the rational prime cancels. In particular
this quotient is independent of a norm twist.
-/

@[expose] public noncomputable section

open scoped ComplexConjugate

namespace TruthMines.HeckeBoundary

/-- A Gaussian prime above a rational prime. -/
structure Point where
  p : ℕ
  prime : p.Prime
  a : ℤ
  b : ℤ
  eq : a^2 + b^2 = (p : ℤ)

namespace Point

def z (x : Point) : ℂ := ⟨x.a, x.b⟩

def ratio (x : Point) : ℂ := x.z / conj x.z

theorem norm_sq (x : Point) : ‖x.z‖^2 = x.p := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  change (x.a : ℝ) * x.a + x.b * x.b = x.p
  simpa only [sq] using (show (x.a:ℝ)^2 + (x.b:ℝ)^2 = x.p by exact_mod_cast x.eq)

theorem nz (x : Point) : x.z ≠ 0 := by
  have h : (0 : ℝ) < x.p := Nat.cast_pos.mpr x.prime.pos
  intro e
  rw [← norm_sq,e,norm_zero] at h
  norm_num at h

theorem cnz (x : Point) : conj x.z ≠ 0 := (map_ne_zero _).mpr x.nz

theorem norm_ratio (x : Point) : ‖x.ratio‖ = 1 := by
  rw [ratio, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr x.nz)]

theorem cancel (x : Point) {u : ℂ} (hu : u ≠ 0) :
    u * x.z / (u * conj x.z) = x.ratio := mul_div_mul_left _ _ hu

def det (x y : Point) : ℤ := x.a * y.b - x.b * y.a

theorem det_ne {x y : Point} (h : x.p ≠ y.p) : x.det y ≠ 0 := by
  intro he
  have hs : (x.p:ℤ) * y.p = (x.a * y.a + x.b * y.b)^2 := by
    rw [← x.eq, ← y.eq]
    unfold det at he
    linear_combination (x.a * y.b - x.b * y.a) * he
  let n := (x.a * y.a + x.b * y.b).natAbs
  have hn : x.p * y.p = n ^ 2 := by
    simpa [n, Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hs
  have d : x.p ∣ n := x.prime.dvd_of_dvd_pow (n := 2) (hn ▸ dvd_mul_right _ _)
  obtain ⟨k,hk⟩ := d
  rw [hk] at hn
  have e : y.p = x.p * k^2 := Nat.eq_of_mul_eq_mul_left x.prime.pos (by
    rw [hn]; ring)
  exact h ((Nat.prime_dvd_prime_iff_eq x.prime y.prime).mp ⟨_,e⟩)

theorem distance (x y : Point) :
    ‖x.ratio - y.ratio‖ * (‖x.z‖ * ‖y.z‖) = 2 * |(x.det y : ℝ)| := by
  have e : (x.ratio - y.ratio) * (conj x.z * conj y.z) =
      (⟨0, -2 * (x.det y : ℝ)⟩ : ℂ) := by
    rw [ratio, ratio, div_sub_div _ _ x.cnz y.cnz, div_mul_cancel₀ _ (mul_ne_zero x.cnz y.cnz)]
    apply Complex.ext <;> simp [det, z]; ring
  have h := congrArg norm e
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj] at h
  refine h.trans ?_
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [← sq, Real.sqrt_sq_eq_abs]

theorem separated {x y : Point} (h : x.p ≠ y.p) {X : ℝ}
    (hx : (x.p:ℝ) ≤ X) (hy : (y.p:ℝ) ≤ X) : 2 ≤ X * ‖x.ratio - y.ratio‖ := by
  have ha : (1:ℝ) ≤ |(x.det y : ℝ)| := by exact_mod_cast Int.one_le_abs (det_ne h)
  have he : ‖x.z‖ * ‖y.z‖ ≤ X := by
    nlinarith [sq_nonneg (‖x.z‖ - ‖y.z‖), x.norm_sq, y.norm_sq]
  rw [mul_comm X]
  exact (show 2 ≤ ‖x.ratio - y.ratio‖ * (‖x.z‖ * ‖y.z‖) by rw [distance]; linarith).trans
    (mul_le_mul_of_nonneg_left he (norm_nonneg _))

theorem ratio_ne {x y : Point} (h : x.p ≠ y.p) : x.ratio ≠ y.ratio := by
  intro e
  have a := separated h (le_max_left (x.p:ℝ) y.p) (le_max_right _ _)
  rw [e, sub_self, norm_zero, mul_zero] at a
  norm_num at a

end Point

abbrev SplitPrime := {p : ℕ // p.Prime ∧ p ≡ 1 [MOD 4]}

theorem point_exists (p : SplitPrime) : ∃ x : Point, x.p = p.val := by
  have : Fact p.val.Prime := ⟨p.property.1⟩
  have h : p.val % 4 = 1 := p.property.2
  obtain ⟨a,b,e⟩ := Nat.Prime.sq_add_sq (show p.val % 4 ≠ 3 by omega)
  exact ⟨⟨_,p.property.1,a,b,by exact_mod_cast e⟩, rfl⟩

/-- Any choice of signs and units is allowed, and the factorization
may depend on both primes above `p` through any fixed finite tag. -/
theorem no_finite_table {G : Type} [Finite G] (x : SplitPrime → Point)
    (hx : ∀ p, (x p).p = p.val) (g : SplitPrime → G) (f : G → ℂ) :
    ¬ ∀ p, (x p).ratio = f (g p) := by
  intro h
  have e : Function.Injective g := by
    intro p q hpq
    by_contra hn
    have d : (x p).p ≠ (x q).p := by
      rw [hx,hx]
      exact fun he => hn (Subtype.ext he)
    exact Point.ratio_ne d (by rw [h,h,hpq])
  have : Infinite SplitPrime := (Nat.infinite_setOfPred_prime_modEq_one (k := 4) (by decide)).to_subtype
  exact Infinite.not_finite (Finite.of_injective _ e)

end TruthMines.HeckeBoundary
