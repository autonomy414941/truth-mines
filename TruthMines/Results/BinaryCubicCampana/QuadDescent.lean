module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TruthMines.Results.BinaryCubicCampana.CubicAlgebra

/-!
# Anisotropic Minkowski square-class descent in `ℚ[T]/(g(T))`

For a separable binary cubic form `F` with `0 < F.c3` and monic associate `g = F.cubicSpec`, every
primitive pair `p = (x', y')` with `0 < F.eval p`, `Campana.Full 2 (F.eval p).natAbs`, and
`resRoot (F.eval p).natAbs = d` represents a `(K_g)^×`-square-class admitting an integral
multiplier `α : Vec3 ℤ` with `0 < g.norm3 α` and height linear in `d` (`α.maxAbs ≤ C_mult * d`):
1. `natSqfree` / `natSqroot` extract canonical squarefree and square parts of positive integers,
   bounding factor squarefree parts across nearly coprime factorizations `a * b = D * u²`.
2. `minkowski_linear_forms` proves Minkowski's linear forms theorem on `ℤⁿ ⊂ ℝⁿ` from
   `MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure`.
3. `QuadSpec.exists_bounded_multiplier` handles separable quadratic factors `T² + b₁ T + b₀`
   (both split `(1 + 1)` via Lagrange idempotents and irreducible `2D` via anisotropic Minkowski).
4. `BinaryCubic.exists_bounded_multiplier` glues `(1 + 2)` reducible cubics via orthogonal
   polynomial idempotents and handles irreducible `3D` cubics via Bézout congruence sublattices
   and real/complex-conjugate `3D` Minkowski boxes.
-/

@[expose] public section

open Finset Matrix MeasureTheory Polynomial
open scoped Classical

noncomputable section

namespace BinaryCubicCampana

/-! ## Canonical squarefree-part / square-root decomposition on `ℕ` -/

/-- Squarefree core `∏_{p ∣ n} p^{v_p(n) mod 2}` of `n : ℕ` (`natSqfree 0 = 1`). -/
def natSqfree (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2)

/-- Largest square-divisor base `∏_{p ∣ n} p^{⌊v_p(n)/2⌋}` of `n : ℕ` (`natSqroot 0 = 1`). -/
def natSqroot (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)

lemma natSqfree_pos (n : ℕ) : 0 < natSqfree n :=
  prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

lemma natSqroot_pos (n : ℕ) : 0 < natSqroot n :=
  prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

private lemma factorization_prod_primeFactors (n : ℕ) (f : ℕ → ℕ) (p : ℕ) :
    (∏ q ∈ n.primeFactors, q ^ f q).factorization p =
      if p ∈ n.primeFactors then f p else 0 := by
  split_ifs with hp
  · have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [← Finset.mul_prod_erase _ _ hp,
      Nat.factorization_mul (pow_ne_zero _ hpr.ne_zero)
        (prod_pos fun _ hq => pow_pos (Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2).pos _).ne',
      Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, hpr.factorization_self,
      smul_eq_mul, mul_one]
    suffices hz : (∏ q ∈ n.primeFactors.erase p, q ^ f q).factorization p = 0 by omega
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    obtain ⟨q, hq, hpd⟩ := hpr.prime.exists_mem_finset_dvd hd
    have hqp := (Nat.dvd_prime (Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2)).mp
      (hpr.prime.dvd_of_dvd_pow hpd)
    exact (mem_erase.mp hq).1 (hqp.resolve_left hpr.ne_one).symm
  · by_cases hpr : p.Prime
    · apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      obtain ⟨q, hq, hpd⟩ := hpr.prime.exists_mem_finset_dvd hd
      have hqp := (Nat.dvd_prime (Nat.prime_of_mem_primeFactors hq)).mp
        (hpr.prime.dvd_of_dvd_pow hpd)
      exact hp ((hqp.resolve_left hpr.ne_one) ▸ hq)
    · exact Nat.factorization_eq_zero_of_not_prime _ hpr

lemma factorization_natSqfree {n : ℕ} (hn : n ≠ 0) (p : ℕ) :
    (natSqfree n).factorization p = n.factorization p % 2 := by
  unfold natSqfree
  rw [factorization_prod_primeFactors]
  split_ifs with hp
  · rfl
  · have h0 : n.factorization p = 0 := by
      by_cases hpr : p.Prime
      · by_contra hne
        exact hp (Nat.mem_primeFactors.mpr
          ⟨hpr, (hpr.dvd_iff_one_le_factorization hn).mpr (by omega), hn⟩)
      · exact Nat.factorization_eq_zero_of_not_prime _ hpr
    omega

lemma factorization_natSqroot {n : ℕ} (hn : n ≠ 0) (p : ℕ) :
    (natSqroot n).factorization p = n.factorization p / 2 := by
  unfold natSqroot
  rw [factorization_prod_primeFactors]
  split_ifs with hp
  · rfl
  · have h0 : n.factorization p = 0 := by
      by_cases hpr : p.Prime
      · by_contra hne
        exact hp (Nat.mem_primeFactors.mpr
          ⟨hpr, (hpr.dvd_iff_one_le_factorization hn).mpr (by omega), hn⟩)
      · exact Nat.factorization_eq_zero_of_not_prime _ hpr
    omega

lemma natSqfree_mul_sq {n : ℕ} (hn : 0 < n) :
    natSqfree n * (natSqroot n) ^ 2 = n := by
  apply Nat.eq_of_factorization_eq
    (mul_ne_zero (natSqfree_pos n).ne' (pow_ne_zero 2 (natSqroot_pos n).ne')) hn.ne'
  intro p
  rw [Nat.factorization_mul (natSqfree_pos n).ne' (pow_ne_zero 2 (natSqroot_pos n).ne'),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    factorization_natSqfree hn.ne', factorization_natSqroot hn.ne']
  omega

lemma natSqfree_dvd {n : ℕ} (hn : 0 < n) : natSqfree n ∣ n :=
  ⟨(natSqroot n) ^ 2, (natSqfree_mul_sq hn).symm⟩

lemma natSqfree_le {n : ℕ} (hn : 0 < n) : natSqfree n ≤ n :=
  Nat.le_of_dvd hn (natSqfree_dvd hn)

lemma natSqfree_mul_sq_right {a u : ℕ} (ha : 0 < a) (hu : 0 < u) :
    natSqfree (a * u ^ 2) = natSqfree a := by
  have hau : a * u ^ 2 ≠ 0 := mul_ne_zero ha.ne' (pow_ne_zero 2 hu.ne')
  apply Nat.eq_of_factorization_eq (natSqfree_pos _).ne' (natSqfree_pos _).ne'
  intro p
  rw [factorization_natSqfree hau, factorization_natSqfree ha.ne',
    Nat.factorization_mul ha.ne' (pow_ne_zero 2 hu.ne'), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  omega

lemma natSqfree_factor_bound {a b D u : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hD : 0 < D) (hu : 0 < u) (hab : a * b = D * u ^ 2) :
    natSqfree a ≤ D * (Nat.gcd a b) ^ 2 ∧ natSqfree b ≤ D * (Nat.gcd a b) ^ 2 := by
  let sa := natSqfree a
  let sb := natSqfree b
  have hsa : 0 < sa := natSqfree_pos a
  have hsb : 0 < sb := natSqfree_pos b
  have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hsg_pos : 0 < Nat.gcd sa sb := Nat.gcd_pos_of_pos_left sb hsa
  have hprod_eq : sa * sb = natSqfree (a * b) * (Nat.gcd sa sb) ^ 2 := by
    apply Nat.eq_of_factorization_eq (mul_ne_zero hsa.ne' hsb.ne')
      (mul_ne_zero (natSqfree_pos _).ne' (pow_ne_zero 2 hsg_pos.ne'))
    intro p
    rw [Nat.factorization_mul hsa.ne' hsb.ne',
      Nat.factorization_mul (natSqfree_pos _).ne' (pow_ne_zero 2 hsg_pos.ne'),
      Nat.factorization_pow, Nat.factorization_gcd hsa.ne' hsb.ne',
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.inf_apply, smul_eq_mul,
      factorization_natSqfree ha.ne', factorization_natSqfree hb.ne',
      factorization_natSqfree (mul_ne_zero ha.ne' hb.ne'),
      Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply]
    omega
  have hab_sqf : natSqfree (a * b) ≤ D := by
    rw [hab, natSqfree_mul_sq_right hD hu]
    exact natSqfree_le hD
  have hgcd_le : Nat.gcd sa sb ≤ Nat.gcd a b :=
    Nat.le_of_dvd hg_pos (Nat.dvd_gcd
      ((Nat.gcd_dvd_left sa sb).trans (natSqfree_dvd ha))
      ((Nat.gcd_dvd_right sa sb).trans (natSqfree_dvd hb)))
  have hprod_le : sa * sb ≤ D * (Nat.gcd a b) ^ 2 := by
    rw [hprod_eq]
    exact Nat.mul_le_mul hab_sqf (Nat.pow_le_pow_left hgcd_le 2)
  exact ⟨(le_mul_of_one_le_right (Nat.zero_le _) hsb).trans hprod_le,
    (le_mul_of_one_le_left (Nat.zero_le _) hsa).trans hprod_le⟩

/-! ## Minkowski's linear forms theorem on `ℤⁿ` -/

/-- Minkowski's linear forms theorem: if `A ∈ GL_n(ℝ)` and `∏ i, r i > |det A|` with `r i > 0`,
there exists a nonzero integer vector `c : Fin n → ℤ` with `|(A c)_i| < r_i` for every `i`. -/
lemma minkowski_linear_forms {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (hdet : A.det ≠ 0) (hr : ∀ i, 0 < r i) (hvol : |A.det| < ∏ i, r i) :
    ∃ c : Fin n → ℤ, c ≠ 0 ∧ ∀ i, |(A.mulVec fun j => (c j : ℝ)) i| < r i := by
  let b := Pi.basisFun ℝ (Fin n)
  let L := (Submodule.span ℤ (Set.range ⇑b)).toAddSubgroup
  have hspan : ∀ x ∈ L, ∃ c : Fin n → ℤ, ∀ i, x i = (c i : ℝ) := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      refine ⟨fun j => if j = i then 1 else 0, fun j => ?_⟩
      simp [b, Pi.basisFun_apply, Pi.single_apply]
    · exact ⟨0, fun i => by simp⟩
    · rintro u v _ _ ⟨cu, hcu⟩ ⟨cv, hcv⟩
      exact ⟨cu + cv, fun i => by simp [hcu i, hcv i]⟩
    · rintro a u _ ⟨cu, hcu⟩
      exact ⟨fun i => a * cu i, fun i => by simp [hcu i, zsmul_eq_mul]⟩
  have : Countable ↥L := by
    refine Function.Injective.countable (f := fun x : ↥L => (hspan x.1 x.2).choose) ?_
    intro x y hxy
    have hxy_i : ∀ i, (hspan x.1 x.2).choose i = (hspan y.1 y.2).choose i := congrFun hxy
    apply Subtype.ext; ext i
    rw [(hspan x.1 x.2).choose_spec i, (hspan y.1 y.2).choose_spec i, hxy_i i]
  let f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' A
  have hf_det : LinearMap.det f = A.det := LinearMap.det_toLin' A
  have hf_ne : LinearMap.det f ≠ 0 := by rwa [hf_det]
  let box : Set (Fin n → ℝ) := Set.univ.pi fun i => Set.Ioo (-r i) (r i)
  let s : Set (Fin n → ℝ) := f ⁻¹' box
  have hfund := ZSpan.isAddFundamentalDomain' b volume
  have hvol_F : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have hmat : Matrix.of ⇑b = (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      simp [b, Matrix.of_apply, Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [hmat, Matrix.det_one, abs_one, ENNReal.ofReal_one]
  have hsymm : ∀ x ∈ s, -x ∈ s := by
    intro x hx i _
    have hxi : (f x) i ∈ Set.Ioo (-r i) (r i) := hx i (Set.mem_univ i)
    have hneg : (f (-x)) i = -(f x) i := by rw [map_neg, Pi.neg_apply]
    change (f (-x)) i ∈ Set.Ioo (-r i) (r i)
    rw [hneg]
    exact ⟨by linarith [hxi.2], by linarith [hxi.1]⟩
  have hconv : Convex ℝ s :=
    (convex_pi fun i _ => convex_Ioo (-r i) (r i)).linear_preimage f
  have hvol_s :
      volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin n → ℝ) < volume s := by
    rw [hvol_F, one_mul, Module.finrank_fin_fun]
    dsimp [s]
    rw [Measure.addHaar_preimage_linearMap volume hf_ne box, hf_det]
    dsimp [box]
    rw [Real.volume_pi_Ioo]
    have hprod : (∏ i : Fin n, ENNReal.ofReal (r i - -r i)) =
        ENNReal.ofReal ((2 : ℝ) ^ n * ∏ i : Fin n, r i) := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by linarith [hr i])]
      congr 1
      calc (∏ i : Fin n, (r i - -r i))
        _ = ∏ i : Fin n, ((2 : ℝ) * r i) := prod_congr rfl fun i _ => by ring
        _ = (2 : ℝ) ^ n * ∏ i : Fin n, r i := by
            rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    rw [hprod, ← ENNReal.ofReal_mul (abs_nonneg _)]
    have h2 : ((2 : ENNReal) ^ n) = ENNReal.ofReal ((2 : ℝ) ^ n) := by
      rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    rw [h2]
    have habs_pos : 0 < |A.det| := abs_pos.mpr hdet
    have hr_prod_pos : 0 < ∏ i : Fin n, r i := prod_pos fun i _ => hr i
    have hrhs_pos : 0 < |(A.det)⁻¹| * ((2 : ℝ) ^ n * ∏ i : Fin n, r i) := by
      rw [abs_inv]; positivity
    refine (ENNReal.ofReal_lt_ofReal_iff hrhs_pos).mpr ?_
    rw [abs_inv, inv_mul_eq_div, lt_div_iff₀ habs_pos]
    nlinarith [pow_pos (zero_lt_two' ℝ) n]
  obtain ⟨⟨x, hxL⟩, hx_ne, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hfund hsymm hconv hvol_s
  obtain ⟨c, hc⟩ := hspan x hxL
  refine ⟨c, ?_, fun i => ?_⟩
  · intro hc0
    apply hx_ne; apply Subtype.ext; ext j
    change x j = 0
    rw [hc j, hc0]; simp
  · have hxi : (f x) i ∈ Set.Ioo (-r i) (r i) := hxs i (Set.mem_univ i)
    have hfx : f x = A.mulVec fun j => (c j : ℝ) := by
      have hxeq : x = fun j => (c j : ℝ) := funext hc
      rw [hxeq]; rfl
    rw [hfx] at hxi
    exact abs_lt.mpr hxi

/-! ## Signed squarefree decomposition on `ℤ \ {0}` -/

/-- Signed squarefree core of `n : ℤ` (`n = signedSqfree n * (natSqroot n.natAbs)²`). -/
def signedSqfree (n : ℤ) : ℤ :=
  if 0 < n then (natSqfree n.natAbs : ℤ) else -(natSqfree n.natAbs : ℤ)

lemma natAbs_signedSqfree (n : ℤ) : (signedSqfree n).natAbs = natSqfree n.natAbs := by
  unfold signedSqfree
  split_ifs <;> simp

lemma signedSqfree_mul_sq {n : ℤ} (hn : n ≠ 0) :
    signedSqfree n * (natSqroot n.natAbs : ℤ) ^ 2 = n := by
  have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  have h1 : (natSqfree n.natAbs : ℤ) * (natSqroot n.natAbs : ℤ) ^ 2 = (n.natAbs : ℤ) := by
    exact_mod_cast natSqfree_mul_sq hpos
  unfold signedSqfree
  split_ifs with hgt
  · rw [h1, Int.natAbs_of_nonneg hgt.le]
  · have hlt : n < 0 := lt_of_le_of_ne (not_lt.mp hgt) hn
    have hcast : (n.natAbs : ℤ) = -n := by omega
    linarith

lemma mul_signedSqfree_pos {n : ℤ} (hn : n ≠ 0) : 0 < n * signedSqfree n := by
  have hsf : 0 < (natSqfree n.natAbs : ℤ) := Nat.cast_pos.mpr (natSqfree_pos n.natAbs)
  unfold signedSqfree
  split_ifs with hgt
  · exact mul_pos hgt hsf
  · have hlt : n < 0 := lt_of_le_of_ne (not_lt.mp hgt) hn
    have : n * -(natSqfree n.natAbs : ℤ) = (-n) * (natSqfree n.natAbs : ℤ) := by ring
    rw [this]
    exact mul_pos (neg_pos.mpr hlt) hsf

/-! ## Integral quadratic order `ℤ[T]/(T² + b₁ T + b₀)` in an étale `ℚ`-algebra (`QuadSpec`) -/

/-- Monic quadratic polynomial specification `T² + b₁ T + b₀ ∈ ℤ[T]`. -/
structure QuadSpec where
  b1 : ℤ
  b0 : ℤ

namespace QuadSpec

def discr2 (h : QuadSpec) : ℤ := h.b1 ^ 2 - 4 * h.b0

def eval2 {R : Type*} [CommRing R] (h : QuadSpec) (t : R) : R :=
  t ^ 2 + (h.b1 : R) * t + (h.b0 : R)

def mul2 {R : Type*} [CommRing R] (h : QuadSpec) (u v : R × R) : R × R :=
  (u.1 * v.1 - (h.b0 : R) * u.2 * v.2,
   u.1 * v.2 + u.2 * v.1 - (h.b1 : R) * u.2 * v.2)

def conj2 {R : Type*} [CommRing R] (h : QuadSpec) (u : R × R) : R × R :=
  (u.1 - (h.b1 : R) * u.2, -u.2)

def norm2 {R : Type*} [CommRing R] (h : QuadSpec) (u : R × R) : R :=
  u.1 ^ 2 - (h.b1 : R) * u.1 * u.2 + (h.b0 : R) * u.2 ^ 2

def eval2C (u : ℤ × ℤ) (s : ℂ) : ℂ :=
  (u.1 : ℂ) + (u.2 : ℂ) * s

lemma norm2_mul2 {R : Type*} [CommRing R] (h : QuadSpec) (u v : R × R) :
    h.norm2 (h.mul2 u v) = h.norm2 u * h.norm2 v := by
  dsimp [norm2, mul2]; ring

lemma eval2C_mul2 (h : QuadSpec) {s : ℂ}
    (hs : s ^ 2 + (h.b1 : ℂ) * s + (h.b0 : ℂ) = 0) (u v : ℤ × ℤ) :
    eval2C (h.mul2 u v) s = eval2C u s * eval2C v s := by
  dsimp [eval2C, mul2]
  push_cast
  linear_combination -(u.2 : ℂ) * (v.2 : ℂ) * hs

lemma norm2_ne_zero_of_no_int_root {h : QuadSpec} (hirr : ∀ r : ℤ, h.eval2 r ≠ 0)
    {w : ℤ × ℤ} (hw : w ≠ (0, 0)) : h.norm2 w ≠ 0 := by
  intro hn0
  by_cases hw2 : w.2 = 0
  · have hw1 : w.1 = 0 := sq_eq_zero_iff.mp (by simpa [norm2, hw2] using hn0)
    exact hw (Prod.ext hw1 hw2)
  · let q : ℚ := -(w.1 : ℚ) / (w.2 : ℚ)
    have hq_ne : (w.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hw2
    have hq_ev : (q : ℂ) ^ 2 + (h.b1 : ℂ) * (q : ℂ) + (h.b0 : ℂ) = 0 := by
      have hrat : q ^ 2 + (h.b1 : ℚ) * q + (h.b0 : ℚ) = 0 := by
        dsimp [q]
        have hnQ : (w.1 : ℚ) ^ 2 - (h.b1 : ℚ) * (w.1 : ℚ) * (w.2 : ℚ) +
            (h.b0 : ℚ) * (w.2 : ℚ) ^ 2 = 0 := by exact_mod_cast hn0
        field_simp [hq_ne]
        linarith
      exact_mod_cast hrat
    have hint : IsIntegral ℤ (q : ℂ) := by
      apply CubicSpec.isIntegral_root_of_cubic ⟨h.b1, h.b0, 0⟩
      dsimp
      push_cast
      linear_combination (q : ℂ) * hq_ev
    obtain ⟨r, hr⟩ := CubicSpec.rat_isInteger_of_isIntegral hint
    have hrC : ((r : ℚ) : ℂ) = (q : ℂ) := by exact_mod_cast hr
    rw [← hrC] at hq_ev
    have hrZ : h.eval2 r = 0 := by
      have hC : ((h.eval2 r : ℤ) : ℂ) = 0 := by
        dsimp [eval2]; push_cast; simpa using hq_ev
      exact Int.cast_eq_zero.mp hC
    exact hirr r hrZ

private lemma quad_sublattice_dvd (h : QuadSpec) (u : ℕ) (x y r0 c0 c1 : ℤ)
    (hA : ((u : ℤ) ^ 2) ∣ (x - y * r0)) (hB : ((u : ℤ) ^ 2) ∣ h.eval2 r0) :
    let w : ℤ × ℤ := ((u : ℤ) * c0 - r0 * c1, c1)
    (((u : ℤ) ^ 2) ∣ (h.mul2 (x, -y) (h.mul2 (h.conj2 w) (h.conj2 w))).1) ∧
    (((u : ℤ) ^ 2) ∣ (h.mul2 (x, -y) (h.mul2 (h.conj2 w) (h.conj2 w))).2) := by
  intro w
  have hx_2 : (x : ZMod (u ^ 2)) = (y : ZMod (u ^ 2)) * (r0 : ZMod (u ^ 2)) := by
    have hz : (((x - y * r0) : ℤ) : ZMod (u ^ 2)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using hA)
    push_cast at hz; linear_combination hz
  have hb0_2 : (h.b0 : ZMod (u ^ 2)) =
      -(r0 : ZMod (u ^ 2)) ^ 2 - (h.b1 : ZMod (u ^ 2)) * (r0 : ZMod (u ^ 2)) := by
    have hz : ((h.eval2 r0 : ℤ) : ZMod (u ^ 2)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using hB)
    dsimp [eval2] at hz; push_cast at hz; linear_combination hz
  have hu_2 : (u : ZMod (u ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow]; exact ZMod.natCast_self (u ^ 2)
  refine ⟨?_, ?_⟩
  · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    dsimp [w, mul2, conj2]; push_cast; rw [hx_2, hb0_2]
    ring_nf; simp only [hu_2]; ring
  · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    dsimp [w, mul2, conj2]; push_cast; rw [hx_2, hb0_2]
    ring_nf; simp only [hu_2]; ring

private lemma exists_bounded_multiplier_split {h : QuadSpec} (hsep : h.discr2 ≠ 0)
    (r2 : ℤ) (hr2 : h.eval2 r2 = 0) :
    ∃ C_h : ℕ, 1 ≤ C_h ∧ ∀ {x y : ℤ} {D_H u_H : ℕ},
      IsCoprime x y → 0 < D_H → 0 < u_H →
        (h.norm2 (x, -y)).natAbs = D_H * u_H ^ 2 →
          ∃ (β z : ℤ × ℤ) (k : ℤ),
            k ≠ 0 ∧ 0 < h.norm2 (x, -y) * h.norm2 β ∧
            max β.1.natAbs β.2.natAbs ≤ C_h * D_H ∧
            (k ^ 2 * x, k ^ 2 * (-y)) = h.mul2 β (h.mul2 z z) := by
  let r3 : ℤ := -h.b1 - r2
  have hb1 : h.b1 = -(r2 + r3) := by dsimp [r3]; ring
  have hb0 : h.b0 = r2 * r3 := by
    dsimp [eval2] at hr2; dsimp [r3]; linarith
  let Δ2 : ℤ := r2 - r3
  have hΔ2_sq : Δ2 ^ 2 = h.discr2 := by
    dsimp [Δ2, discr2]; rw [hb1, hb0]; ring
  have hΔ2_ne : Δ2 ≠ 0 := fun h0 => hsep (by rw [← hΔ2_sq, h0, zero_pow (by decide)])
  let C_h : ℕ := 1 + 2 * Δ2.natAbs ^ 3 * (1 + r2.natAbs + r3.natAbs)
  refine ⟨C_h, by dsimp [C_h]; omega, ?_⟩
  intro x y D_H u_H hcop hDH huH hnorm_abs
  let L2 : ℤ := x - r2 * y
  let L3 : ℤ := x - r3 * y
  have hfac : h.norm2 (x, -y) = L2 * L3 := by
    dsimp [norm2, L2, L3]; rw [hb1, hb0]; ring
  have hH_ne : h.norm2 (x, -y) ≠ 0 :=
    Int.natAbs_ne_zero.mp (by rw [hnorm_abs]; exact (mul_pos hDH (pow_pos huH 2)).ne')
  have hL2_ne : L2 ≠ 0 := left_ne_zero_of_mul (hfac ▸ hH_ne)
  have hL3_ne : L3 ≠ 0 := right_ne_zero_of_mul (hfac ▸ hH_ne)
  have hL_prod : L2.natAbs * L3.natAbs = D_H * u_H ^ 2 := by
    rw [← Int.natAbs_mul, ← hfac, hnorm_abs]
  have hgcd_le : Nat.gcd L2.natAbs L3.natAbs ≤ Δ2.natAbs := by
    let g23 : ℕ := Int.gcd L2 L3
    have hg_dvd2 : (g23 : ℤ) ∣ L2 := Int.gcd_dvd_left L2 L3
    have hg_dvd3 : (g23 : ℤ) ∣ L3 := Int.gcd_dvd_right L2 L3
    have hd_y : (g23 : ℤ) ∣ Δ2 * y := by
      have : Δ2 * y = L3 - L2 := by dsimp [Δ2, L2, L3]; ring
      rw [this]; exact dvd_sub hg_dvd3 hg_dvd2
    have hd_x : (g23 : ℤ) ∣ Δ2 * x := by
      have : Δ2 * x = r2 * L3 - r3 * L2 := by dsimp [Δ2, L2, L3]; ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hg_dvd3 _) (dvd_mul_of_dvd_right hg_dvd2 _)
    obtain ⟨a, b, hab⟩ := hcop
    have hd_Δ : (g23 : ℤ) ∣ Δ2 := by
      have : Δ2 = a * (Δ2 * x) + b * (Δ2 * y) := by linear_combination -Δ2 * hab
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_right hd_x _) (dvd_mul_of_dvd_right hd_y _)
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hΔ2_ne) (Int.natAbs_dvd_natAbs.mpr hd_Δ)
  obtain ⟨hD2_le, hD3_le⟩ :=
    natSqfree_factor_bound (Int.natAbs_pos.mpr hL2_ne) (Int.natAbs_pos.mpr hL3_ne) hDH huH hL_prod
  have hD2_bound : natSqfree L2.natAbs ≤ D_H * Δ2.natAbs ^ 2 :=
    hD2_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hgcd_le 2))
  have hD3_bound : natSqfree L3.natAbs ≤ D_H * Δ2.natAbs ^ 2 :=
    hD3_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hgcd_le 2))
  let α2 : ℤ := signedSqfree L2
  let u2 : ℕ := natSqroot L2.natAbs
  let α3 : ℤ := signedSqfree L3
  let u3 : ℕ := natSqroot L3.natAbs
  have hL2_eq : α2 * (u2 : ℤ) ^ 2 = L2 := signedSqfree_mul_sq hL2_ne
  have hL3_eq : α3 * (u3 : ℤ) ^ 2 = L3 := signedSqfree_mul_sq hL3_ne
  let β : ℤ × ℤ := (Δ2 * (α3 * r2 - α2 * r3), Δ2 * (α2 - α3))
  let z : ℤ × ℤ := (-(u2 : ℤ) * r3 + (u3 : ℤ) * r2, (u2 : ℤ) - (u3 : ℤ))
  let k : ℤ := Δ2 ^ 2
  refine ⟨β, z, k, pow_ne_zero 2 hΔ2_ne, ?_, ?_, ?_⟩
  · have hnorm_β : h.norm2 β = Δ2 ^ 4 * α2 * α3 := by
      dsimp [β, norm2, Δ2]; rw [hb1, hb0]; ring
    rw [hfac, hnorm_β]
    have hpos2 : 0 < L2 * α2 := mul_signedSqfree_pos hL2_ne
    have hpos3 : 0 < L3 * α3 := mul_signedSqfree_pos hL3_ne
    have hΔ4 : 0 < Δ2 ^ 4 := by
      have : Δ2 ^ 4 = (Δ2 ^ 2) ^ 2 := by ring
      rw [this]; exact sq_pos_of_ne_zero (pow_ne_zero 2 hΔ2_ne)
    have hrew : (L2 * L3) * (Δ2 ^ 4 * α2 * α3) = Δ2 ^ 4 * ((L2 * α2) * (L3 * α3)) := by ring
    rw [hrew]
    exact mul_pos hΔ4 (mul_pos hpos2 hpos3)
  · have hα2_le : α2.natAbs ≤ D_H * Δ2.natAbs ^ 2 := by
      rw [natAbs_signedSqfree]; exact hD2_bound
    have hα3_le : α3.natAbs ≤ D_H * Δ2.natAbs ^ 2 := by
      rw [natAbs_signedSqfree]; exact hD3_bound
    have hb1_le : β.1.natAbs ≤ C_h * D_H := by
      dsimp [β]
      rw [Int.natAbs_mul]
      have h1 := Int.natAbs_add_le (α3 * r2) (-(α2 * r3))
      rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_mul, ← sub_eq_add_neg] at h1
      calc Δ2.natAbs * (α3 * r2 - α2 * r3).natAbs
        _ ≤ Δ2.natAbs * (α3.natAbs * r2.natAbs + α2.natAbs * r3.natAbs) :=
            Nat.mul_le_mul_left _ h1
        _ ≤ Δ2.natAbs * ((D_H * Δ2.natAbs ^ 2) * r2.natAbs +
              (D_H * Δ2.natAbs ^ 2) * r3.natAbs) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ hα3_le)
              (Nat.mul_le_mul_right _ hα2_le))
        _ = (Δ2.natAbs ^ 3 * (r2.natAbs + r3.natAbs)) * D_H := by ring
        _ ≤ C_h * D_H := Nat.mul_le_mul_right _ (by
            dsimp [C_h]
            have : Δ2.natAbs ^ 3 * (r2.natAbs + r3.natAbs) ≤
                2 * Δ2.natAbs ^ 3 * (1 + r2.natAbs + r3.natAbs) := by
              calc Δ2.natAbs ^ 3 * (r2.natAbs + r3.natAbs)
                _ ≤ (2 * Δ2.natAbs ^ 3) * (1 + r2.natAbs + r3.natAbs) :=
                    Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide)) (by omega)
                _ = 2 * Δ2.natAbs ^ 3 * (1 + r2.natAbs + r3.natAbs) := by ring
            omega)
    have hb2_le : β.2.natAbs ≤ C_h * D_H := by
      dsimp [β]
      rw [Int.natAbs_mul]
      have h1 := Int.natAbs_add_le α2 (-α3)
      rw [Int.natAbs_neg, ← sub_eq_add_neg] at h1
      calc Δ2.natAbs * (α2 - α3).natAbs
        _ ≤ Δ2.natAbs * (α2.natAbs + α3.natAbs) := Nat.mul_le_mul_left _ h1
        _ ≤ Δ2.natAbs * (D_H * Δ2.natAbs ^ 2 + D_H * Δ2.natAbs ^ 2) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add hα2_le hα3_le)
        _ = (2 * Δ2.natAbs ^ 3) * D_H := by ring
        _ ≤ C_h * D_H := Nat.mul_le_mul_right _ (by
            dsimp [C_h]
            have : 2 * Δ2.natAbs ^ 3 ≤ 2 * Δ2.natAbs ^ 3 * (1 + r2.natAbs + r3.natAbs) :=
              Nat.le_mul_of_pos_right _ (by omega)
            omega)
    exact max_le hb1_le hb2_le
  · refine Prod.ext ?_ ?_
    · dsimp [β, z, k, mul2, Δ2]; rw [hb1, hb0]
      linear_combination (r2 - r3) ^ 3 * r3 * hL2_eq - (r2 - r3) ^ 3 * r2 * hL3_eq
    · dsimp [β, z, k, mul2, Δ2]; rw [hb1, hb0]
      linear_combination -(r2 - r3) ^ 3 * hL2_eq + (r2 - r3) ^ 3 * hL3_eq

private lemma quad_minkowski_step {h : QuadSpec} (hsep : h.discr2 ≠ 0)
    (x y r0 : ℤ) (D_H u_H : ℕ) (hDH : 0 < D_H) (huH : 0 < u_H)
    (hnorm_abs : (h.norm2 (x, -y)).natAbs = D_H * u_H ^ 2) :
    let sd : ℝ := Real.sqrt |(h.discr2 : ℝ)|
    let S2 : ℝ := 1 + sd
    ∃ (c0 c1 : ℤ) (s1 s2 : ℂ),
      (c0 ≠ 0 ∨ c1 ≠ 0) ∧ s1 - s2 ≠ 0 ∧ ‖s1 - s2‖ = sd ∧
      ‖s1‖ ≤ |(h.b1 : ℝ)| + sd ∧ ‖s2‖ ≤ |(h.b1 : ℝ)| + sd ∧
      s1 ^ 2 + (h.b1 : ℂ) * s1 + (h.b0 : ℂ) = 0 ∧
      s2 ^ 2 + (h.b1 : ℂ) * s2 + (h.b0 : ℂ) = 0 ∧
      s1 + s2 = -(h.b1 : ℂ) ∧
      ‖eval2C (x, -y) s1‖ * ‖eval2C ((u_H : ℤ) * c0 - r0 * c1, c1) s2‖ ^ 2 ≤
        2 * S2 ^ 2 * (D_H : ℝ) * ((u_H : ℝ) ^ 2) ∧
      ‖eval2C (x, -y) s2‖ * ‖eval2C ((u_H : ℤ) * c0 - r0 * c1, c1) s1‖ ^ 2 ≤
        2 * S2 ^ 2 * (D_H : ℝ) * ((u_H : ℝ) ^ 2) := by
  intro sd S2
  let H_val : ℤ := h.norm2 (x, -y)
  have hdisc_pos : 0 < |(h.discr2 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hsep)
  have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hdisc_pos
  have hsd_sq : sd ^ 2 = |(h.discr2 : ℝ)| := Real.sq_sqrt hdisc_pos.le
  have hS2_ge1 : 1 ≤ S2 := by dsimp [S2]; linarith
  rcases lt_trichotomy h.discr2 0 with hlt | h0 | hgt
  · have habs_d : |(h.discr2 : ℝ)| = -(h.discr2 : ℝ) :=
      abs_of_neg (Int.cast_lt_zero.mpr hlt)
    let a : ℝ := -(h.b1 : ℝ) / 2
    let b : ℝ := sd / 2
    have hb_pos : 0 < b := by dsimp [b]; positivity
    let s1 : ℂ := (a : ℂ) + Complex.I * (b : ℂ)
    let s2 : ℂ := (a : ℂ) - Complex.I * (b : ℂ)
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hsd_C : ((sd : ℂ)) ^ 2 = -((h.b1 : ℂ) ^ 2 - 4 * (h.b0 : ℂ)) := by
      have hr : sd ^ 2 = -((h.b1 : ℝ) ^ 2 - 4 * (h.b0 : ℝ)) := by
        rw [hsd_sq, habs_d]; dsimp [discr2]; push_cast; ring
      exact_mod_cast hr
    have hs1_ev : s1 ^ 2 + (h.b1 : ℂ) * s1 + (h.b0 : ℂ) = 0 := by
      dsimp [s1, a, b]; push_cast
      linear_combination ((sd : ℂ) ^ 2 / 4) * hI2 - (1 / 4 : ℂ) * hsd_C
    have hs2_ev : s2 ^ 2 + (h.b1 : ℂ) * s2 + (h.b0 : ℂ) = 0 := by
      dsimp [s2, a, b]; push_cast
      linear_combination ((sd : ℂ) ^ 2 / 4) * hI2 - (1 / 4 : ℂ) * hsd_C
    have hdiff_s : s1 - s2 = Complex.I * (sd : ℂ) := by
      dsimp [s1, s2, b]; push_cast; ring
    have hnorm_diff : ‖s1 - s2‖ = sd := by
      rw [hdiff_s, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hsd_pos.le]
    have hs1_norm : ‖s1‖ ≤ |(h.b1 : ℝ)| + sd := by
      have h1 := norm_add_le (a : ℂ) (Complex.I * (b : ℂ))
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg hb_pos.le] at h1
      have ha_le : |a| ≤ |(h.b1 : ℝ)| := by
        dsimp [a]; rw [abs_div, abs_neg, abs_of_pos (zero_lt_two' ℝ)]
        linarith [abs_nonneg (h.b1 : ℝ)]
      dsimp [s1, b] at h1 ⊢; linarith
    have hs2_norm : ‖s2‖ ≤ |(h.b1 : ℝ)| + sd := by
      have h1 := norm_sub_le (a : ℂ) (Complex.I * (b : ℂ))
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg hb_pos.le] at h1
      have ha_le : |a| ≤ |(h.b1 : ℝ)| := by
        dsimp [a]; rw [abs_div, abs_neg, abs_of_pos (zero_lt_two' ℝ)]
        linarith [abs_nonneg (h.b1 : ℝ)]
      dsimp [s2, b] at h1 ⊢; linarith
    let δ : ℝ := ‖eval2C (x, -y) s1‖
    have hnorm_s12 : ∀ u : ℤ × ℤ, ‖eval2C u s1‖ ^ 2 =
        ((u.1 : ℝ) + (u.2 : ℝ) * a) ^ 2 + ((u.2 : ℝ) * b) ^ 2 ∧
        ‖eval2C u s2‖ = ‖eval2C u s1‖ := fun u => by
      have he1 : eval2C u s1 = (((u.1 : ℝ) + (u.2 : ℝ) * a : ℝ) : ℂ) +
          (((u.2 : ℝ) * b : ℝ) : ℂ) * Complex.I := by
        dsimp [eval2C, s1]; push_cast; ring
      have he2 : eval2C u s2 = (starRingEnd ℂ) (eval2C u s1) := by
        rw [he1]; dsimp [s2, eval2C]
        simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast; ring
      refine ⟨?_, by rw [he2, RCLike.norm_conj]⟩
      rw [he1, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have hδ_sq : δ ^ 2 = (D_H : ℝ) * (u_H : ℝ) ^ 2 := by
      have h1 := (hnorm_s12 (x, -y)).1
      have h2 : ((x : ℝ) + ((-y : ℤ) : ℝ) * a) ^ 2 + (((-y : ℤ) : ℝ) * b) ^ 2 =
          (H_val : ℝ) := by
        dsimp [a, b, H_val, norm2]
        push_cast
        have hsd_r : sd ^ 2 = -((h.b1 : ℝ) ^ 2 - 4 * (h.b0 : ℝ)) := by
          rw [hsd_sq, habs_d]; dsimp [discr2]; push_cast; ring
        linear_combination ((y : ℝ) ^ 2 / 4) * hsd_r
      have hH_nn : 0 ≤ H_val := by
        exact_mod_cast (by linarith [sq_nonneg δ, h1, h2] : (0 : ℝ) ≤ (H_val : ℝ))
      have hH_abs : (H_val : ℝ) = (H_val.natAbs : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hH_nn]
      dsimp [δ]; rw [h1, h2, hH_abs, hnorm_abs]; push_cast; ring
    have hδ_pos : 0 < δ := by
      have hpos_rhs : 0 < (D_H : ℝ) * (u_H : ℝ) ^ 2 := by positivity
      nlinarith [norm_nonneg (eval2C (x, -y) s1)]
    let A2 : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![ (u_H : ℝ), -(r0 : ℝ) + a ], ![ 0, b ]]
    have hdet_A2 : A2.det = (u_H : ℝ) * b := by
      rw [Matrix.det_fin_two]; dsimp [A2]; ring
    have hdet_ne : A2.det ≠ 0 := by rw [hdet_A2]; positivity
    let r_vec : Fin 2 → ℝ := ![S2 * Real.sqrt δ, S2 * Real.sqrt δ]
    have hr_pos : ∀ i, 0 < r_vec i := fun i => by
      fin_cases i <;> (dsimp [r_vec]; positivity)
    have hvol : |A2.det| < ∏ i : Fin 2, r_vec i := by
      rw [Fin.prod_univ_two, hdet_A2, abs_of_pos (by positivity)]
      dsimp [r_vec]
      have hsq_δ : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ_pos.le
      have hδ_eq : δ = Real.sqrt (D_H : ℝ) * (u_H : ℝ) := by
        have : δ = Real.sqrt (δ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        rw [this, hδ_sq, Real.sqrt_mul (Nat.cast_nonneg _),
          Real.sqrt_sq (Nat.cast_nonneg _)]
      have hDH1 : (1 : ℝ) ≤ Real.sqrt (D_H : ℝ) :=
        Real.one_le_sqrt.mpr (by exact_mod_cast hDH)
      have hS2_gt : b < S2 ^ 2 := by
        dsimp [b, S2]; nlinarith [hsd_pos]
      calc (u_H : ℝ) * b
        _ < (u_H : ℝ) * S2 ^ 2 := mul_lt_mul_of_pos_left hS2_gt (Nat.cast_pos.mpr huH)
        _ ≤ (u_H : ℝ) * (S2 ^ 2 * Real.sqrt (D_H : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hDH1)
              (Nat.cast_nonneg _)
        _ = (S2 * Real.sqrt δ) * (S2 * Real.sqrt δ) := by nlinarith [hδ_eq, hsq_δ]
    obtain ⟨c, hc_ne, hc_box⟩ := minkowski_linear_forms A2 r_vec hdet_ne hr_pos hvol
    have hc01 : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hc_ne (funext fun i => by fin_cases i <;> [exact h0.1; exact h0.2])
    refine ⟨c 0, c 1, s1, s2, hc01, ?_, hnorm_diff, hs1_norm, hs2_norm, hs1_ev, hs2_ev,
      by dsimp [s1, s2, a]; push_cast; ring, ?_, ?_⟩
    · intro h0; rw [h0, norm_zero] at hnorm_diff; linarith
    · let w : ℤ × ℤ := ((u_H : ℤ) * c 0 - r0 * c 1, c 1)
      have hb0 := hc_box 0
      have hb1 := hc_box 1
      dsimp [r_vec] at hb0 hb1
      have hmv0 : (A2.mulVec fun j => (c j : ℝ)) 0 = (w.1 : ℝ) + (w.2 : ℝ) * a := by
        simp [A2, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      have hmv1 : (A2.mulVec fun j => (c j : ℝ)) 1 = (w.2 : ℝ) * b := by
        simp [A2, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [hmv0] at hb0; rw [hmv1] at hb1
      have hnw : ‖eval2C w s2‖ ^ 2 ≤ 2 * S2 ^ 2 * δ := by
        rw [(hnorm_s12 w).2, (hnorm_s12 w).1]
        have hr_p : 0 < S2 * Real.sqrt δ := by positivity
        have hs0 : ((w.1 : ℝ) + (w.2 : ℝ) * a) ^ 2 ≤ (S2 * Real.sqrt δ) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hr_p]; exact hb0.le)
        have hs1' : ((w.2 : ℝ) * b) ^ 2 ≤ (S2 * Real.sqrt δ) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hr_p]; exact hb1.le)
        have hsq_r : (S2 * Real.sqrt δ) ^ 2 = S2 ^ 2 * δ := by
          rw [mul_pow, Real.sq_sqrt hδ_pos.le]
        linarith
      calc ‖eval2C (x, -y) s1‖ * ‖eval2C w s2‖ ^ 2
        _ ≤ δ * (2 * S2 ^ 2 * δ) := mul_le_mul_of_nonneg_left hnw (norm_nonneg _)
        _ = 2 * S2 ^ 2 * δ ^ 2 := by ring
        _ = 2 * S2 ^ 2 * (D_H : ℝ) * (u_H : ℝ) ^ 2 := by rw [hδ_sq]; ring
    · let w : ℤ × ℤ := ((u_H : ℤ) * c 0 - r0 * c 1, c 1)
      have hb0 := hc_box 0
      have hb1 := hc_box 1
      dsimp [r_vec] at hb0 hb1
      have hmv0 : (A2.mulVec fun j => (c j : ℝ)) 0 = (w.1 : ℝ) + (w.2 : ℝ) * a := by
        simp [A2, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      have hmv1 : (A2.mulVec fun j => (c j : ℝ)) 1 = (w.2 : ℝ) * b := by
        simp [A2, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [hmv0] at hb0; rw [hmv1] at hb1
      have hnw : ‖eval2C w s1‖ ^ 2 ≤ 2 * S2 ^ 2 * δ := by
        rw [(hnorm_s12 w).1]
        have hr_p : 0 < S2 * Real.sqrt δ := by positivity
        have hs0 : ((w.1 : ℝ) + (w.2 : ℝ) * a) ^ 2 ≤ (S2 * Real.sqrt δ) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hr_p]; exact hb0.le)
        have hs1' : ((w.2 : ℝ) * b) ^ 2 ≤ (S2 * Real.sqrt δ) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hr_p]; exact hb1.le)
        have hsq_r : (S2 * Real.sqrt δ) ^ 2 = S2 ^ 2 * δ := by
          rw [mul_pow, Real.sq_sqrt hδ_pos.le]
        linarith
      rw [(hnorm_s12 (x, -y)).2]
      calc δ * ‖eval2C w s1‖ ^ 2
        _ ≤ δ * (2 * S2 ^ 2 * δ) := mul_le_mul_of_nonneg_left hnw hδ_pos.le
        _ = 2 * S2 ^ 2 * δ ^ 2 := by ring
        _ = 2 * S2 ^ 2 * (D_H : ℝ) * (u_H : ℝ) ^ 2 := by rw [hδ_sq]; ring
  · exact (hsep h0).elim
  · have habs_d : |(h.discr2 : ℝ)| = (h.discr2 : ℝ) :=
      abs_of_pos (Int.cast_pos.mpr hgt)
    let r1 : ℝ := (-(h.b1 : ℝ) + sd) / 2
    let r2 : ℝ := (-(h.b1 : ℝ) - sd) / 2
    let s1 : ℂ := (r1 : ℂ)
    let s2 : ℂ := (r2 : ℂ)
    have hsd_r : sd ^ 2 = (h.b1 : ℝ) ^ 2 - 4 * (h.b0 : ℝ) := by
      rw [hsd_sq, habs_d]; dsimp [discr2]; push_cast; ring
    have hsd_C : ((sd : ℂ)) ^ 2 = (h.b1 : ℂ) ^ 2 - 4 * (h.b0 : ℂ) := by
      exact_mod_cast hsd_r
    have hs1_ev : s1 ^ 2 + (h.b1 : ℂ) * s1 + (h.b0 : ℂ) = 0 := by
      dsimp [s1, r1]; push_cast; linear_combination (1 / 4 : ℂ) * hsd_C
    have hs2_ev : s2 ^ 2 + (h.b1 : ℂ) * s2 + (h.b0 : ℂ) = 0 := by
      dsimp [s2, r2]; push_cast; linear_combination (1 / 4 : ℂ) * hsd_C
    have hdiff_s : s1 - s2 = (sd : ℂ) := by
      dsimp [s1, s2, r1, r2]; push_cast; ring
    have hnorm_diff : ‖s1 - s2‖ = sd := by
      rw [hdiff_s, Complex.norm_real, Real.norm_of_nonneg hsd_pos.le]
    have hs1_norm : ‖s1‖ ≤ |(h.b1 : ℝ)| + sd := by
      dsimp [s1, r1]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (zero_lt_two' ℝ)]
      linarith [abs_add_le (-(h.b1 : ℝ)) sd, abs_neg (h.b1 : ℝ), abs_of_pos hsd_pos,
        abs_nonneg (h.b1 : ℝ)]
    have hs2_norm : ‖s2‖ ≤ |(h.b1 : ℝ)| + sd := by
      dsimp [s2, r2]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (zero_lt_two' ℝ)]
      linarith [abs_sub (-(h.b1 : ℝ)) sd, abs_neg (h.b1 : ℝ), abs_of_pos hsd_pos,
        abs_nonneg (h.b1 : ℝ)]
    have hev_real : ∀ (u : ℤ × ℤ) (r : ℝ), ‖eval2C u (r : ℂ)‖ = |(u.1 : ℝ) + (u.2 : ℝ) * r| :=
      fun u r => by
        have : eval2C u (r : ℂ) = (((u.1 : ℝ) + (u.2 : ℝ) * r : ℝ) : ℂ) := by
          dsimp [eval2C]; push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs]
    let δ1 : ℝ := |(x : ℝ) - (y : ℝ) * r1|
    let δ2 : ℝ := |(x : ℝ) - (y : ℝ) * r2|
    have hδ_prod : δ1 * δ2 = (D_H : ℝ) * (u_H : ℝ) ^ 2 := by
      have hfac_r : ((x : ℝ) - (y : ℝ) * r1) * ((x : ℝ) - (y : ℝ) * r2) = (H_val : ℝ) := by
        dsimp [r1, r2, H_val, norm2]; push_cast
        linear_combination -((y : ℝ) ^ 2 / 4) * hsd_r
      calc δ1 * δ2
        _ = |((x : ℝ) - (y : ℝ) * r1) * ((x : ℝ) - (y : ℝ) * r2)| := (abs_mul _ _).symm
        _ = |(H_val : ℝ)| := by rw [hfac_r]
        _ = (H_val.natAbs : ℝ) := by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        _ = (D_H : ℝ) * (u_H : ℝ) ^ 2 := by rw [hnorm_abs]; push_cast; ring
    have hδ1_pos : 0 < δ1 := by
      by_contra hle
      have h0 : δ1 = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
      rw [h0, zero_mul] at hδ_prod
      have : (0 : ℝ) < (D_H : ℝ) * (u_H : ℝ) ^ 2 := by positivity
      linarith
    have hδ2_pos : 0 < δ2 := by
      by_contra hle
      have h0 : δ2 = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
      rw [h0, mul_zero] at hδ_prod
      have : (0 : ℝ) < (D_H : ℝ) * (u_H : ℝ) ^ 2 := by positivity
      linarith
    let A2 : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![ (u_H : ℝ), -(r0 : ℝ) + r1 ], ![ (u_H : ℝ), -(r0 : ℝ) + r2 ]]
    have hdet_A2 : A2.det = -(u_H : ℝ) * sd := by
      rw [Matrix.det_fin_two]; dsimp [A2, r1, r2]; ring
    have hdet_ne : A2.det ≠ 0 := by
      rw [hdet_A2]; exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr huH.ne')) hsd_pos.ne'
    let r_vec : Fin 2 → ℝ := ![S2 * Real.sqrt δ1, S2 * Real.sqrt δ2]
    have hr_pos : ∀ i, 0 < r_vec i := fun i => by
      fin_cases i <;> (dsimp [r_vec]; positivity)
    have hvol : |A2.det| < ∏ i : Fin 2, r_vec i := by
      rw [Fin.prod_univ_two, hdet_A2, abs_mul, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hsd_pos]
      dsimp [r_vec]
      have hsqrt_prod : Real.sqrt δ1 * Real.sqrt δ2 = Real.sqrt (D_H : ℝ) * (u_H : ℝ) := by
        rw [← Real.sqrt_mul hδ1_pos.le, hδ_prod,
          Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
      have hDH1 : (1 : ℝ) ≤ Real.sqrt (D_H : ℝ) :=
        Real.one_le_sqrt.mpr (by exact_mod_cast hDH)
      have hS2_gt : sd < S2 ^ 2 := by dsimp [S2]; nlinarith [hsd_pos]
      calc (u_H : ℝ) * sd
        _ < (u_H : ℝ) * S2 ^ 2 := mul_lt_mul_of_pos_left hS2_gt (Nat.cast_pos.mpr huH)
        _ ≤ (u_H : ℝ) * (S2 ^ 2 * Real.sqrt (D_H : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hDH1)
              (Nat.cast_nonneg _)
        _ = (S2 * Real.sqrt δ1) * (S2 * Real.sqrt δ2) := by nlinarith [hsqrt_prod]
    obtain ⟨c, hc_ne, hc_box⟩ := minkowski_linear_forms A2 r_vec hdet_ne hr_pos hvol
    have hc01 : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hc_ne (funext fun i => by fin_cases i <;> [exact h0.1; exact h0.2])
    refine ⟨c 0, c 1, s1, s2, hc01, ?_, hnorm_diff, hs1_norm, hs2_norm, hs1_ev, hs2_ev,
      by dsimp [s1, s2, r1, r2]; push_cast; ring, ?_, ?_⟩
    · intro h0; rw [h0, norm_zero] at hnorm_diff; linarith
    · let w : ℤ × ℤ := ((u_H : ℤ) * c 0 - r0 * c 1, c 1)
      have hb1 := hc_box 1
      dsimp [r_vec] at hb1
      have hmv1 : (A2.mulVec fun j => (c j : ℝ)) 1 = (w.1 : ℝ) + (w.2 : ℝ) * r2 := by
        simp [A2, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [hmv1] at hb1
      have hw2_le : ‖eval2C w s2‖ ^ 2 ≤ S2 ^ 2 * δ2 := by
        rw [hev_real w r2]
        have hr_p : 0 < S2 * Real.sqrt δ2 := by positivity
        have h1 : |(w.1 : ℝ) + (w.2 : ℝ) * r2| ^ 2 ≤ (S2 * Real.sqrt δ2) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hr_p]; exact hb1.le)
        rwa [mul_pow, Real.sq_sqrt hδ2_pos.le] at h1
      have hx1 : ‖eval2C (x, -y) s1‖ = δ1 := by
        rw [hev_real (x, -y) r1]; dsimp [δ1]; push_cast; ring_nf
      rw [hx1]
      calc δ1 * ‖eval2C w s2‖ ^ 2
        _ ≤ δ1 * (S2 ^ 2 * δ2) := mul_le_mul_of_nonneg_left hw2_le hδ1_pos.le
        _ = S2 ^ 2 * (δ1 * δ2) := by ring
        _ = S2 ^ 2 * (D_H : ℝ) * (u_H : ℝ) ^ 2 := by rw [hδ_prod]; ring
        _ ≤ 2 * S2 ^ 2 * (D_H : ℝ) * (u_H : ℝ) ^ 2 := by
            nlinarith [show (0 : ℝ) ≤ S2 ^ 2 * (D_H : ℝ) * (u_H : ℝ) ^ 2 by positivity]
    · let w : ℤ × ℤ := ((u_H : ℤ) * c 0 - r0 * c 1, c 1)
      have hb0 := hc_box 0
      dsimp [r_vec] at hb0
      have hmv0 : (A2.mulVec fun j => (c j : ℝ)) 0 = (w.1 : ℝ) + (w.2 : ℝ) * r1 := by
        simp [A2, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [hmv0] at hb0
      have hw1_le : ‖eval2C w s1‖ ^ 2 ≤ S2 ^ 2 * δ1 := by
        rw [hev_real w r1]
        have hr_p : 0 < S2 * Real.sqrt δ1 := by positivity
        have h1 : |(w.1 : ℝ) + (w.2 : ℝ) * r1| ^ 2 ≤ (S2 * Real.sqrt δ1) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hr_p]; exact hb0.le)
        rwa [mul_pow, Real.sq_sqrt hδ1_pos.le] at h1
      have hx2 : ‖eval2C (x, -y) s2‖ = δ2 := by
        rw [hev_real (x, -y) r2]; dsimp [δ2]; push_cast; ring_nf
      rw [hx2]
      calc δ2 * ‖eval2C w s1‖ ^ 2
        _ ≤ δ2 * (S2 ^ 2 * δ1) := mul_le_mul_of_nonneg_left hw1_le hδ2_pos.le
        _ = S2 ^ 2 * (δ1 * δ2) := by ring
        _ = S2 ^ 2 * (D_H : ℝ) * (u_H : ℝ) ^ 2 := by rw [hδ_prod]; ring
        _ ≤ 2 * S2 ^ 2 * (D_H : ℝ) * (u_H : ℝ) ^ 2 := by
            nlinarith [show (0 : ℝ) ≤ S2 ^ 2 * (D_H : ℝ) * (u_H : ℝ) ^ 2 by positivity]

private lemma exists_bounded_multiplier_irred {h : QuadSpec} (hsep : h.discr2 ≠ 0)
    (hroot : ∀ r2 : ℤ, h.eval2 r2 ≠ 0) :
    ∃ C_h : ℕ, 1 ≤ C_h ∧ ∀ {x y : ℤ} {D_H u_H : ℕ},
      IsCoprime x y → 0 < D_H → 0 < u_H →
        (h.norm2 (x, -y)).natAbs = D_H * u_H ^ 2 →
          ∃ (β z : ℤ × ℤ) (k : ℤ),
            k ≠ 0 ∧ 0 < h.norm2 (x, -y) * h.norm2 β ∧
            max β.1.natAbs β.2.natAbs ≤ C_h * D_H ∧
            (k ^ 2 * x, k ^ 2 * (-y)) = h.mul2 β (h.mul2 z z) := by
  let sd : ℝ := Real.sqrt |(h.discr2 : ℝ)|
  have hdisc_pos : 0 < |(h.discr2 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hsep)
  have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hdisc_pos
  let S2 : ℝ := 1 + sd
  let C_real : ℝ := 4 * (1 + |(h.b1 : ℝ)| + sd) * S2 ^ 2 / sd
  let C_h : ℕ := 1 + ⌈C_real⌉₊
  refine ⟨C_h, by dsimp [C_h]; omega, ?_⟩
  intro x y D_H u_H hcop hDH huH hnorm_abs
  let H_val : ℤ := h.norm2 (x, -y)
  have hH_ne : H_val ≠ 0 :=
    Int.natAbs_ne_zero.mp (by rw [hnorm_abs]; exact (mul_pos hDH (pow_pos huH 2)).ne')
  have huH_dvd : ((u_H : ℤ) ^ 2) ∣ H_val := by
    have hd1 : u_H ^ 2 ∣ H_val.natAbs := ⟨D_H, by rw [hnorm_abs, mul_comm]⟩
    exact (Int.natCast_dvd.mpr hd1).elim fun q hq => ⟨q, by simpa using hq⟩
  have hcop_Hy : IsCoprime H_val y := by
    obtain ⟨a, b, hab⟩ := hcop.pow_left (m := 2)
    refine ⟨a, b - a * (h.b1 * x + h.b0 * y), ?_⟩
    dsimp [H_val, norm2]
    linear_combination hab
  have hcop_yu : IsCoprime y ((u_H : ℤ) ^ 2) := by
    obtain ⟨q, hq⟩ := huH_dvd
    obtain ⟨a, b, hab⟩ := hcop_Hy
    exact ⟨b, a * q, by rw [hq] at hab; linear_combination hab⟩
  obtain ⟨y_inv, k_bez, hbez⟩ := hcop_yu
  let r0 : ℤ := x * y_inv
  have hA_dvd : ((u_H : ℤ) ^ 2) ∣ (x - y * r0) :=
    ⟨x * k_bez, by dsimp [r0]; linear_combination -x * hbez⟩
  have hB_dvd : ((u_H : ℤ) ^ 2) ∣ h.eval2 r0 := by
    have hy2_ev : ((u_H : ℤ) ^ 2) ∣ y ^ 2 * h.eval2 r0 := by
      have hdiff : y ^ 2 * h.eval2 r0 - H_val =
          -(x - y * r0) * (y * r0 + x + h.b1 * y) := by
        dsimp [eval2, H_val, norm2]; ring
      have hd_diff : ((u_H : ℤ) ^ 2) ∣ (y ^ 2 * h.eval2 r0 - H_val) := by
        rw [hdiff]
        exact dvd_mul_of_dvd_left (dvd_neg.mpr hA_dvd) _
      have : y ^ 2 * h.eval2 r0 = (y ^ 2 * h.eval2 r0 - H_val) + H_val := by ring
      rw [this]; exact dvd_add hd_diff huH_dvd
    obtain ⟨q1, hq1⟩ := hy2_ev
    refine ⟨y_inv ^ 2 * q1 + (2 * k_bez * y_inv * y + k_bez ^ 2 * (u_H : ℤ) ^ 2) * h.eval2 r0, ?_⟩
    have h1 : (y_inv * y + k_bez * (u_H : ℤ) ^ 2) ^ 2 * h.eval2 r0 = h.eval2 r0 := by
      rw [hbez, one_pow, one_mul]
    linear_combination -h1 + y_inv ^ 2 * hq1
  obtain ⟨c0, c1, s1, s2, hc01, hdiff_ne, hnorm_diff, hs1_norm, hs2_norm,
    hs1_ev, hs2_ev, hsum_s, hprod1, hprod2⟩ :=
    h.quad_minkowski_step hsep x y r0 D_H u_H hDH huH hnorm_abs
  let w : ℤ × ℤ := ((u_H : ℤ) * c0 - r0 * c1, c1)
  have hw_ne : w ≠ (0, 0) := by
    intro hw0
    have h2 : c1 = 0 := congrArg Prod.snd hw0
    have h1 : (u_H : ℤ) * c0 - r0 * c1 = 0 := congrArg Prod.fst hw0
    rw [h2, mul_zero, sub_zero] at h1
    have hc0 : c0 = 0 := (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr huH.ne')
    exact hc01.elim (fun h => h hc0) (fun h => h h2)
  have hnw_ne : h.norm2 w ≠ 0 := h.norm2_ne_zero_of_no_int_root hroot hw_ne
  obtain ⟨⟨β1, hβ1⟩, ⟨β2, hβ2⟩⟩ := h.quad_sublattice_dvd u_H x y r0 c0 c1 hA_dvd hB_dvd
  let β : ℤ × ℤ := (β1, β2)
  let z : ℤ × ℤ := ((u_H : ℤ) * w.1, (u_H : ℤ) * w.2)
  let k : ℤ := h.norm2 w
  have hβ_scale : ((u_H : ℤ) ^ 2 * β.1, (u_H : ℤ) ^ 2 * β.2) =
      h.mul2 (x, -y) (h.mul2 (h.conj2 w) (h.conj2 w)) :=
    Prod.ext hβ1.symm hβ2.symm
  refine ⟨β, z, k, hnw_ne, ?_, ?_, ?_⟩
  · have hnorm_scale : ((u_H : ℤ) ^ 2) ^ 2 * h.norm2 β = H_val * (h.norm2 w) ^ 2 := by
      have h1 : h.norm2 ((u_H : ℤ) ^ 2 * β.1, (u_H : ℤ) ^ 2 * β.2) =
          ((u_H : ℤ) ^ 2) ^ 2 * h.norm2 β := by
        dsimp [norm2]; ring
      have h2 : h.norm2 (h.mul2 (x, -y) (h.mul2 (h.conj2 w) (h.conj2 w))) =
          H_val * (h.norm2 w) ^ 2 := by
        rw [h.norm2_mul2, h.norm2_mul2]
        have hc_n : h.norm2 (h.conj2 w) = h.norm2 w := by dsimp [norm2, conj2]; ring
        rw [hc_n]; dsimp [H_val]; ring
      rw [← h1, hβ_scale, h2]
    have hu4_pos : 0 < ((u_H : ℤ) ^ 2) ^ 2 :=
      pow_pos (pow_pos (Nat.cast_pos.mpr huH) 2) 2
    have hmul_eq : ((u_H : ℤ) ^ 2) ^ 2 * (H_val * h.norm2 β) =
        H_val ^ 2 * (h.norm2 w) ^ 2 := by
      linear_combination H_val * hnorm_scale
    have hrhs_pos : 0 < H_val ^ 2 * (h.norm2 w) ^ 2 :=
      mul_pos (sq_pos_of_ne_zero hH_ne) (sq_pos_of_ne_zero hnw_ne)
    exact pos_of_mul_pos_right (hmul_eq ▸ hrhs_pos) hu4_pos.le
  · have hconj_s1 : eval2C (h.conj2 w) s1 = eval2C w s2 := by
      dsimp [eval2C, conj2]; push_cast
      linear_combination -(w.2 : ℂ) * hsum_s
    have hconj_s2 : eval2C (h.conj2 w) s2 = eval2C w s1 := by
      dsimp [eval2C, conj2]; push_cast
      linear_combination -(w.2 : ℂ) * hsum_s
    have hu2_pos : 0 < ((u_H : ℝ) ^ 2) := pow_pos (Nat.cast_pos.mpr huH) 2
    have hβ_s1 : ‖eval2C β s1‖ ≤ 2 * S2 ^ 2 * (D_H : ℝ) := by
      have hev : ((u_H : ℂ) ^ 2) * eval2C β s1 =
          eval2C (x, -y) s1 * (eval2C w s2) ^ 2 := by
        have hl : ((u_H : ℂ) ^ 2) * eval2C β s1 =
            eval2C ((u_H : ℤ) ^ 2 * β.1, (u_H : ℤ) ^ 2 * β.2) s1 := by
          dsimp [eval2C]; push_cast; ring
        rw [hl, hβ_scale, h.eval2C_mul2 hs1_ev, h.eval2C_mul2 hs1_ev, hconj_s1, sq]
      have hn := congrArg norm hev
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast] at hn
      exact le_of_mul_le_mul_left (by linarith [hprod1]) hu2_pos
    have hβ_s2 : ‖eval2C β s2‖ ≤ 2 * S2 ^ 2 * (D_H : ℝ) := by
      have hev : ((u_H : ℂ) ^ 2) * eval2C β s2 =
          eval2C (x, -y) s2 * (eval2C w s1) ^ 2 := by
        have hl : ((u_H : ℂ) ^ 2) * eval2C β s2 =
            eval2C ((u_H : ℤ) ^ 2 * β.1, (u_H : ℤ) ^ 2 * β.2) s2 := by
          dsimp [eval2C]; push_cast; ring
        rw [hl, hβ_scale, h.eval2C_mul2 hs2_ev, h.eval2C_mul2 hs2_ev, hconj_s2, sq]
      have hn := congrArg norm hev
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast] at hn
      exact le_of_mul_le_mul_left (by linarith [hprod2]) hu2_pos
    have hnorm_int : ∀ n : ℤ, (n.natAbs : ℝ) = ‖(n : ℂ)‖ := fun n => by
      rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have hβ2_real : (β.2.natAbs : ℝ) ≤ (C_h : ℝ) * (D_H : ℝ) := by
      rw [hnorm_int]
      have hid : (β.2 : ℂ) = (eval2C β s1 - eval2C β s2) / (s1 - s2) := by
        dsimp [eval2C]; field_simp [hdiff_ne]; ring
      rw [hid, norm_div, hnorm_diff]
      have hnum : ‖eval2C β s1 - eval2C β s2‖ ≤ 4 * S2 ^ 2 * (D_H : ℝ) := by
        linarith [norm_sub_le (eval2C β s1) (eval2C β s2)]
      calc ‖eval2C β s1 - eval2C β s2‖ / sd
        _ ≤ (4 * S2 ^ 2 * (D_H : ℝ)) / sd := div_le_div_of_nonneg_right hnum hsd_pos.le
        _ ≤ C_real * (D_H : ℝ) := by
            dsimp [C_real]
            rw [div_mul_eq_mul_div]
            refine div_le_div_of_nonneg_right ?_ hsd_pos.le
            have : 1 ≤ 1 + |(h.b1 : ℝ)| + sd := by linarith [abs_nonneg (h.b1 : ℝ)]
            nlinarith [show (0 : ℝ) ≤ 4 * S2 ^ 2 * (D_H : ℝ) by positivity]
        _ ≤ (C_h : ℝ) * (D_H : ℝ) :=
            mul_le_mul_of_nonneg_right
              ((Nat.le_ceil C_real).trans (by dsimp [C_h]; push_cast; linarith))
              (Nat.cast_nonneg _)
    have hβ1_real : (β.1.natAbs : ℝ) ≤ (C_h : ℝ) * (D_H : ℝ) := by
      rw [hnorm_int]
      have hid : (β.1 : ℂ) = (s1 * eval2C β s2 - s2 * eval2C β s1) / (s1 - s2) := by
        dsimp [eval2C]; field_simp [hdiff_ne]; ring
      rw [hid, norm_div, hnorm_diff]
      have hnum : ‖s1 * eval2C β s2 - s2 * eval2C β s1‖ ≤
          4 * (1 + |(h.b1 : ℝ)| + sd) * S2 ^ 2 * (D_H : ℝ) := by
        have htri := norm_sub_le (s1 * eval2C β s2) (s2 * eval2C β s1)
        rw [norm_mul, norm_mul] at htri
        have hm1 : ‖s1‖ * ‖eval2C β s2‖ ≤ (|(h.b1 : ℝ)| + sd) * (2 * S2 ^ 2 * (D_H : ℝ)) :=
          mul_le_mul hs1_norm hβ_s2 (norm_nonneg _) (by positivity)
        have hm2 : ‖s2‖ * ‖eval2C β s1‖ ≤ (|(h.b1 : ℝ)| + sd) * (2 * S2 ^ 2 * (D_H : ℝ)) :=
          mul_le_mul hs2_norm hβ_s1 (norm_nonneg _) (by positivity)
        nlinarith [show (0 : ℝ) ≤ S2 ^ 2 * (D_H : ℝ) by positivity]
      calc ‖s1 * eval2C β s2 - s2 * eval2C β s1‖ / sd
        _ ≤ (4 * (1 + |(h.b1 : ℝ)| + sd) * S2 ^ 2 * (D_H : ℝ)) / sd :=
            div_le_div_of_nonneg_right hnum hsd_pos.le
        _ = C_real * (D_H : ℝ) := by dsimp [C_real]; ring
        _ ≤ (C_h : ℝ) * (D_H : ℝ) :=
            mul_le_mul_of_nonneg_right
              ((Nat.le_ceil C_real).trans (by dsimp [C_h]; push_cast; linarith))
              (Nat.cast_nonneg _)
    rw [← Nat.cast_mul] at hβ1_real hβ2_real
    exact max_le (Nat.cast_le.mp hβ1_real) (Nat.cast_le.mp hβ2_real)
  · have hscale_z : h.mul2 β (h.mul2 z z) =
        h.mul2 ((u_H : ℤ) ^ 2 * β.1, (u_H : ℤ) ^ 2 * β.2) (h.mul2 w w) := by
      ext <;> (dsimp [z, mul2]; ring)
    rw [hscale_z, hβ_scale]
    ext <;> (dsimp [k, mul2, conj2, norm2]; ring)

/-- Bounded square-class multiplier in the integral quadratic order `ℤ[T]/(T² + b₁ T + b₀)` of an étale `ℚ`-algebra (`disc ≠ 0`). -/
lemma exists_bounded_multiplier {h : QuadSpec} (hsep : h.discr2 ≠ 0) :
    ∃ C_h : ℕ, 1 ≤ C_h ∧ ∀ {x y : ℤ} {D_H u_H : ℕ},
      IsCoprime x y → 0 < D_H → 0 < u_H →
        (h.norm2 (x, -y)).natAbs = D_H * u_H ^ 2 →
          ∃ (β z : ℤ × ℤ) (k : ℤ),
            k ≠ 0 ∧ 0 < h.norm2 (x, -y) * h.norm2 β ∧
            max β.1.natAbs β.2.natAbs ≤ C_h * D_H ∧
            (k ^ 2 * x, k ^ 2 * (-y)) = h.mul2 β (h.mul2 z z) := by
  by_cases hroot : ∃ r2 : ℤ, h.eval2 r2 = 0
  · obtain ⟨r2, hr2⟩ := hroot
    exact h.exists_bounded_multiplier_split hsep r2 hr2
  · push Not at hroot
    exact h.exists_bounded_multiplier_irred hsep hroot

end QuadSpec


end BinaryCubicCampana
