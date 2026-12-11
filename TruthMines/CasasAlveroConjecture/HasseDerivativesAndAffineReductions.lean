import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Ring

/-!
# Hasse-Schmidt Derivatives, Affine Reductions, and Positive-Characteristic Counterexamples

Foundational pure-kernel definitions and invariances for Eduardo Casas-Alvero's Conjecture
(*J. Algebra* 240 (2001), 326-337):
- `IsCasasAlveroPolynomial f`: every Hasse-Schmidt derivative `Polynomial.hasseDeriv k f`
  (`1 ≤ k < f.natDegree`) shares a nontrivial common factor (`¬ IsCoprime`) with `f`;
- `IsTrivialPowerPolynomial f`: `f = C c * (X - C r) ^ f.natDegree` with `c ≠ 0`;
- exact commutation of `hasseDeriv k` with Taylor shifts (`taylor r`), monomial dilations
  (`comp (C u * X)`), scalar multiplication, and field extensions;
- characteristic-zero top-derivative affine shift reduction placing a shared root at `0`;
- Graf von Bothmer, Labs, Schicho, and van de Woestijne's positive-characteristic counterexample
  family `X ^ (p ^ e + 1) - X ^ (p ^ e)` in degree `p ^ e + 1` over every field of prime
  characteristic `p`, demonstrating that `CharZero` is strictly necessary even for Hasse-Schmidt
  derivatives.
-/

set_option autoImplicit false

namespace TruthMines.CasasAlveroConjecture

open Polynomial

/-- A polynomial `f ∈ R[X]` satisfies the Casas-Alvero condition if `f` fails to be coprime
to its `k`-th Hasse-Schmidt derivative `hasseDeriv k f` for every `1 ≤ k < f.natDegree`. -/
def IsCasasAlveroPolynomial {R : Type*} [CommRing R] (f : R[X]) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k < f.natDegree → ¬ IsCoprime f (hasseDeriv k f)

/-- A nonzero polynomial `f ∈ R[X]` is a trivial pure-power polynomial if
`f = C c * (X - C r) ^ f.natDegree` for some `c ≠ 0` and root `r ∈ R`. -/
def IsTrivialPowerPolynomial {R : Type*} [CommRing R] (f : R[X]) : Prop :=
  ∃ c r : R, c ≠ 0 ∧ f = C c * (X - C r) ^ f.natDegree

/-- Hasse-Schmidt derivatives commute with Taylor translation `f ↦ f(X + r)` over any
commutative ring. -/
theorem hasseDeriv_taylor {R : Type*} [CommRing R] (k : ℕ) (r : R) (f : R[X]) :
    hasseDeriv k (taylor r f) = taylor r (hasseDeriv k f) := by
  ext n
  rw [taylor_coeff, hasseDeriv_coeff, taylor_coeff]
  have hcomp := congrArg (fun L : R[X] →ₗ[R] R[X] => (L f).eval r)
    (hasseDeriv_comp (R := R) n k)
  simpa [LinearMap.comp_apply, Nat.choose_symm_add, eval_smul, nsmul_eq_mul] using hcomp.symm

/-- Hasse-Schmidt derivatives intertwine homogeneous scaling `X ↦ u * X` by `u ^ k`. -/
theorem hasseDeriv_comp_C_mul_X {R : Type*} [CommRing R] (k : ℕ) (u : R) (f : R[X]) :
    hasseDeriv k (f.comp (C u * X)) = C (u ^ k) * (hasseDeriv k f).comp (C u * X) := by
  refine Polynomial.induction_on' f ?_ ?_
  · intro p q hp hq
    simp only [add_comp, map_add, hp, hq, mul_add]
  · intro m a
    rw [monomial_comp, hasseDeriv_monomial, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
      C_mul_X_pow_eq_monomial, hasseDeriv_monomial, monomial_comp, mul_pow, ← C_pow,
      ← C_mul_X_pow_eq_monomial]
    by_cases hkm : k ≤ m
    · have hpow : u ^ m = u ^ k * u ^ (m - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkm]
      rw [hpow]
      simp only [C_mul]
      ring
    · have hlt : m < k := Nat.lt_of_not_ge hkm
      simp [Nat.choose_eq_zero_of_lt hlt]

/-- Explicit `k`-th Hasse-Schmidt derivative of `X ^ n`. -/
theorem hasseDeriv_X_pow {R : Type*} [CommRing R] (k n : ℕ) :
    hasseDeriv k ((X : R[X]) ^ n) = C ((n.choose k : ℕ) : R) * X ^ (n - k) := by
  rw [← monomial_one_right_eq_X_pow, hasseDeriv_monomial, mul_one, C_mul_X_pow_eq_monomial]

/-- Explicit `k`-th Hasse-Schmidt derivative of `(X - C r) ^ n`. -/
theorem hasseDeriv_X_sub_C_pow {R : Type*} [CommRing R] (k n : ℕ) (r : R) :
    hasseDeriv k ((X - C r) ^ n) = C ((n.choose k : ℕ) : R) * (X - C r) ^ (n - k) := by
  have hshift : (X - C r) ^ n = taylor (-r) ((X : R[X]) ^ n) := by
    simp [taylor_apply, sub_eq_add_neg]
  rw [hshift, hasseDeriv_taylor, hasseDeriv_X_pow, taylor_apply]
  simp [sub_eq_add_neg]

/-- A nonzero constant polynomial `C c` over a field is coprime on the left to every polynomial. -/
private theorem isCoprime_C_left {K : Type*} [Field K] {c : K} (hc : c ≠ 0) (q : K[X]) :
    IsCoprime (C c) q :=
  ⟨C c⁻¹, 0, by simp [← C_mul, inv_mul_cancel₀ hc]⟩

/-- A nonzero constant polynomial `C c` over a field is coprime on the right to every polynomial. -/
private theorem isCoprime_C_right {K : Type*} [Field K] {c : K} (hc : c ≠ 0) (p : K[X]) :
    IsCoprime p (C c) :=
  ⟨0, C c⁻¹, by simp [← C_mul, inv_mul_cancel₀ hc]⟩

/-- Two polynomials over a field sharing a common root are not coprime. -/
theorem not_isCoprime_of_common_root {K : Type*} [Field K] {f g : K[X]} {r : K}
    (hf : f.eval r = 0) (hg : g.eval r = 0) : ¬ IsCoprime f g := by
  rintro ⟨a, b, hab⟩
  have hev := congrArg (eval r) hab
  simp [hf, hg] at hev

/-- Over an algebraically closed field, two polynomials fail to be coprime if and only if
they share a root. -/
theorem not_isCoprime_iff_exists_common_root_of_isAlgClosed {L : Type*} [Field L]
    [IsAlgClosed L] {f g : L[X]} :
    ¬ IsCoprime f g ↔ ∃ r : L, f.eval r = 0 ∧ g.eval r = 0 := by
  constructor
  · intro hnot
    by_cases hf : f = 0
    · subst hf
      by_cases hg : g = 0
      · subst hg
        exact ⟨0, by simp, by simp⟩
      · by_cases hdeg : g.natDegree = 0
        · exfalso
          apply hnot
          rw [eq_C_of_natDegree_eq_zero hdeg] at hg ⊢
          have hc : g.coeff 0 ≠ 0 := by
            intro h0
            exact hg (by simp [h0])
          exact isCoprime_C_right hc 0
        · obtain ⟨r, hr⟩ := IsAlgClosed.exists_root g (by
            rw [degree_eq_natDegree hg]
            exact_mod_cast Nat.ne_of_gt (Nat.pos_of_ne_zero hdeg))
          exact ⟨r, by simp, hr⟩
    · by_contra hno
      apply hnot
      refine EuclideanDomain.isCoprime_of_dvd (by
        rintro ⟨rfl, rfl⟩
        exact hf rfl) ?_
      intro z hzu hz_ne hzf hzg
      have hdeg : 0 < z.natDegree := Nat.pos_of_ne_zero fun h0 => by
        have hc0 : z.coeff 0 ≠ 0 := fun hc =>
          hz_ne (by rw [eq_C_of_natDegree_eq_zero h0, hc, C_0])
        rw [mem_nonunits_iff] at hzu
        exact hzu (by
          rw [eq_C_of_natDegree_eq_zero h0]
          exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root z (by
        rw [degree_eq_natDegree hz_ne]
        exact_mod_cast Nat.ne_of_gt hdeg)
      rcases hzf with ⟨qf, rfl⟩
      rcases hzg with ⟨qg, rfl⟩
      exact hno ⟨r, by simp [IsRoot.def.mp hr], by simp [IsRoot.def.mp hr]⟩
  · rintro ⟨r, hf, hg⟩
    exact not_isCoprime_of_common_root hf hg

/-- Field-extension invariance of the Casas-Alvero property. -/
theorem isCasasAlveroPolynomial_map_iff {K L : Type*} [Field K] [Field L]
    (φ : K →+* L) (f : K[X]) :
    IsCasasAlveroPolynomial (f.map φ) ↔ IsCasasAlveroPolynomial f := by
  unfold IsCasasAlveroPolynomial
  simp [natDegree_map, hasseDeriv_map, isCoprime_map]

/-- Taylor-shift invariance of the Casas-Alvero property over a field. -/
theorem isCasasAlveroPolynomial_taylor_iff {K : Type*} [Field K] (f : K[X]) (r : K) :
    IsCasasAlveroPolynomial (taylor r f) ↔ IsCasasAlveroPolynomial f := by
  have hcop : ∀ p q : K[X], IsCoprime (taylor r p) (taylor r q) ↔ IsCoprime p q := by
    intro p q
    constructor
    · intro h
      have h' := h.map (taylorAlgHom (-r)).toRingHom
      simpa [coe_taylorAlgHom, taylor_taylor] using h'
    · intro h
      exact h.map (taylorAlgHom r).toRingHom
  unfold IsCasasAlveroPolynomial
  simp [natDegree_taylor, hasseDeriv_taylor, hcop]

/-- Nonzero dilation `X ↦ u * X` preserves the Casas-Alvero property over a field. -/
theorem isCasasAlveroPolynomial_comp_C_mul_X_iff {K : Type*} [Field K] (f : K[X]) {u : K}
    (hu : u ≠ 0) :
    IsCasasAlveroPolynomial (f.comp (C u * X)) ↔ IsCasasAlveroPolynomial f := by
  let scaleHom (v : K) : K[X] →+* K[X] := eval₂RingHom C (C v * X)
  have hscale_apply : ∀ (v : K) (p : K[X]), scaleHom v p = p.comp (C v * X) :=
    fun _ _ => rfl
  have hscale_inv : ∀ p : K[X], (p.comp (C u * X)).comp (C u⁻¹ * X) = p := by
    intro p
    rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hu,
      C_1, one_mul, comp_X]
  have hdeg : (f.comp (C u * X)).natDegree = f.natDegree := by
    have h1 : (f.comp (C u * X)).natDegree ≤ f.natDegree :=
      (natDegree_comp_le (p := f) (q := C u * X)).trans_eq
        (by rw [natDegree_C_mul_X _ hu, mul_one])
    have h2 : f.natDegree ≤ (f.comp (C u * X)).natDegree := by
      have key := (natDegree_comp_le (p := f.comp (C u * X)) (q := C u⁻¹ * X)).trans_eq
        (by rw [natDegree_C_mul_X _ (inv_ne_zero hu), mul_one])
      rwa [hscale_inv f] at key
    exact le_antisymm h1 h2
  have hcop : ∀ k : ℕ,
      IsCoprime (f.comp (C u * X)) (hasseDeriv k (f.comp (C u * X))) ↔
        IsCoprime f (hasseDeriv k f) := by
    intro k
    rw [hasseDeriv_comp_C_mul_X, IsCoprime.mul_right_iff]
    constructor
    · intro h
      have hm : IsCoprime (scaleHom u⁻¹ (f.comp (C u * X)))
          (scaleHom u⁻¹ ((hasseDeriv k f).comp (C u * X))) := h.2.map (scaleHom u⁻¹)
      rw [hscale_apply, hscale_apply, hscale_inv, hscale_inv] at hm
      exact hm
    · intro h
      have hm : IsCoprime (scaleHom u f) (scaleHom u (hasseDeriv k f)) := h.map (scaleHom u)
      exact ⟨isCoprime_C_right (pow_ne_zero k hu) _, hm⟩
  unfold IsCasasAlveroPolynomial
  simp [hdeg, hcop]

/-- Nonzero scalar multiplication `f ↦ C c * f` preserves the Casas-Alvero property over a field. -/
theorem isCasasAlveroPolynomial_C_mul_iff {K : Type*} [Field K] (f : K[X]) {c : K}
    (hc : c ≠ 0) :
    IsCasasAlveroPolynomial (C c * f) ↔ IsCasasAlveroPolynomial f := by
  have hdeg : (C c * f).natDegree = f.natDegree := natDegree_C_mul hc
  have hderiv : ∀ k : ℕ, hasseDeriv k (C c * f) = C c * hasseDeriv k f := by
    intro k
    have hsmul : C c * f = c • f := by rw [smul_eq_C_mul]
    rw [hsmul, LinearMap.map_smul, smul_eq_C_mul]
  have hcop : ∀ k : ℕ, IsCoprime (C c * f) (C c * hasseDeriv k f) ↔
      IsCoprime f (hasseDeriv k f) := by
    intro k
    rw [IsCoprime.mul_left_iff, IsCoprime.mul_right_iff, IsCoprime.mul_right_iff]
    constructor
    · intro h
      exact h.2.2
    · intro h
      exact ⟨⟨isCoprime_C_left hc _, isCoprime_C_left hc _⟩,
        isCoprime_C_right hc _, h⟩
  unfold IsCasasAlveroPolynomial
  simp [hdeg, hderiv, hcop]

/-- Every trivial pure-power polynomial `C c * (X - C r) ^ d` (`c ≠ 0`) over a field satisfies
the Casas-Alvero condition. -/
theorem isCasasAlveroPolynomial_of_isTrivialPowerPolynomial {K : Type*} [Field K] {f : K[X]}
    (hf : IsTrivialPowerPolynomial f) : IsCasasAlveroPolynomial f := by
  rcases hf with ⟨c, r, hc, hfeq⟩
  set d := f.natDegree
  change f = C c * (X - C r) ^ d at hfeq
  rw [hfeq, isCasasAlveroPolynomial_C_mul_iff _ hc]
  intro k hk1 hkd
  have hdegpow : ((X - C r) ^ d).natDegree = d := by
    simp [natDegree_pow]
  rw [hdegpow] at hkd
  have hpos_d : 1 ≤ d := le_trans hk1 (Nat.le_of_lt hkd)
  have hpos_sub : 1 ≤ d - k := Nat.le_sub_of_add_le (by omega)
  refine not_isCoprime_of_common_root (r := r) ?_ ?_
  · simp [zero_pow (Nat.ne_of_gt hpos_d)]
  · rw [hasseDeriv_X_sub_C_pow]
    simp [zero_pow (Nat.ne_of_gt hpos_sub)]

/-- Characteristic-zero top-derivative root reduction: if `f ∈ K[X]` is monic of degree `d ≥ 1`
and satisfies `IsCasasAlveroPolynomial f`, then `f` has a root `r ∈ K` (when `d ≥ 2`, the unique
root of the linear top Hasse derivative `hasseDeriv (d - 1) f`) such that `taylor r f` is monic
of degree `d`, vanishes at `0`, and satisfies `IsCasasAlveroPolynomial (taylor r f)`. -/
theorem monic_shift_to_zero_root_of_casasAlvero {K : Type*} [Field K] [CharZero K] {f : K[X]}
    (hmon : f.Monic) (hd : 1 ≤ f.natDegree) (hca : IsCasasAlveroPolynomial f) :
    ∃ r : K, f.eval r = 0 ∧ (taylor r f).Monic ∧ (taylor r f).natDegree = f.natDegree ∧
      (taylor r f).coeff 0 = 0 ∧ IsCasasAlveroPolynomial (taylor r f) := by
  by_cases hd1 : f.natDegree = 1
  · set a0 : K := f.coeff 0
    have hlin : f = X + C a0 := by
      have heq := eq_X_add_C_of_natDegree_le_one (p := f) (by omega)
      have hlead : f.coeff 1 = 1 := by simpa [Monic, leadingCoeff, hd1] using hmon
      rw [hlead, C_1, one_mul] at heq
      exact heq
    refine ⟨-a0, ?_, ?_, natDegree_taylor f (-a0), ?_,
      (isCasasAlveroPolynomial_taylor_iff f (-a0)).mpr hca⟩
    · rw [hlin]; simp
    · simpa [Monic, leadingCoeff_taylor] using hmon
    · rw [taylor_coeff_zero, hlin]; simp
  · have hd2 : 2 ≤ f.natDegree := by omega
    set d := f.natDegree with hd_def
    have hnotcop := hca (d - 1) (by omega) (by omega)
    set g := hasseDeriv (d - 1) f
    have hg_deg_le : g.natDegree ≤ 1 := by
      change (hasseDeriv (d - 1) f).natDegree ≤ 1
      refine (natDegree_hasseDeriv_le f (d - 1)).trans ?_
      rw [← hd_def]
      omega
    have hg_coeff1 : g.coeff 1 = (d : K) := by
      have hc := hasseDeriv_coeff (R := K) (d - 1) f 1
      have hadd : 1 + (d - 1) = d := by omega
      have hch : d.choose (d - 1) = d := by
        obtain ⟨m, hm⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
        rw [hm, Nat.add_sub_cancel]
        exact Nat.choose_succ_self_right m
      rw [hadd, hch] at hc
      have hlead : f.coeff d = 1 := by
        rw [hd_def]
        exact hmon.coeff_natDegree
      simpa [g, hlead] using hc
    have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    set g0 : K := g.coeff 0
    have hg_lin : g = C (d : K) * X + C g0 := by
      have heq := eq_X_add_C_of_natDegree_le_one (p := g) hg_deg_le
      rw [hg_coeff1] at heq
      exact heq
    set r : K := -g0 / (d : K)
    have hfactor : g = C (d : K) * (X - C r) := by
      rw [hg_lin]
      have hr : (d : K) * (-r) = g0 := by
        dsimp [r]
        field_simp [hd_ne]
      calc
        C (d : K) * X + C g0
            = C (d : K) * X + C ((d : K) * (-r)) := by rw [hr]
        _ = C (d : K) * X + C (d : K) * C (-r) := by rw [C_mul]
        _ = C (d : K) * (X - C r) := by rw [C_neg]; ring
    have hroot : f.eval r = 0 := by
      by_contra hfr
      apply hnotcop
      rw [hfactor]
      refine IsCoprime.mul_right (isCoprime_C_right hd_ne f) ?_
      have hcop_rev : IsCoprime (X - C r) f :=
        (Irreducible.coprime_iff_not_dvd (irreducible_X_sub_C r)).mpr
          (mt dvd_iff_isRoot.mp hfr)
      rcases hcop_rev with ⟨a, b, hab⟩
      exact ⟨b, a, by rw [add_comm]; exact hab⟩
    refine ⟨r, hroot, ?_, natDegree_taylor f r, ?_,
      (isCasasAlveroPolynomial_taylor_iff f r).mpr hca⟩
    · simpa [Monic, leadingCoeff_taylor] using hmon
    · simpa [taylor_coeff_zero] using hroot

/-- Casas-Alvero holds trivially in degree one over every field. -/
theorem casasAlvero_degree_one {K : Type*} [Field K] {f : K[X]}
    (hmon : f.Monic) (hd : f.natDegree = 1) :
    ∃ r : K, f = (X - C r) ^ f.natDegree := by
  set a0 : K := f.coeff 0
  refine ⟨-a0, ?_⟩
  rw [hd, pow_one]
  have heq := eq_X_add_C_of_natDegree_le_one (p := f) (by omega)
  have hlead : f.coeff 1 = 1 := by simpa [Monic, leadingCoeff, hd] using hmon
  rw [hlead, C_1, one_mul] at heq
  change f = X + C a0 at heq
  rw [heq]
  simp [sub_eq_add_neg]

/-- Casas-Alvero holds unconditionally in degree two over every characteristic-zero field. -/
theorem casasAlvero_degree_two {K : Type*} [Field K] [CharZero K] {f : K[X]}
    (hmon : f.Monic) (hd : f.natDegree = 2) (hca : IsCasasAlveroPolynomial f) :
    ∃ r : K, f = (X - C r) ^ f.natDegree := by
  obtain ⟨r, _, hmon_t, hdeg_t, hc0, hca_t⟩ :=
    monic_shift_to_zero_root_of_casasAlvero hmon (by omega) hca
  set g := taylor r f
  have hgd : g.natDegree = 2 := by omega
  set b : K := g.coeff 1
  have hg_form : g = X ^ 2 + C b * X := by
    ext n
    rcases n with _ | _ | _ | n
    · simp [hc0]
    · simp [b]
    · have hlead : g.coeff 2 = 1 := by simpa [Monic, leadingCoeff, hgd] using hmon_t
      simp [hlead]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      have hzero : (X ^ 2 + C b * X : K[X]).natDegree ≤ 2 := by
        compute_degree!
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  have hb_zero : b = 0 := by
    by_contra hc1
    have hnotcop : ¬ IsCoprime g (hasseDeriv 1 g) := hca_t 1 (by decide) (by omega)
    apply hnotcop
    have hg_fac : g = X * (X + C b) := by
      rw [hg_form]; ring
    have hderiv : hasseDeriv 1 g = C (2 : K) * X + C b := by
      calc
        hasseDeriv 1 g = hasseDeriv 1 (X ^ 2 + C b * X) := by rw [hg_form]
        _ = hasseDeriv 1 (X ^ 2) + C b * hasseDeriv 1 (X ^ 1) := by
            have hsmul : C b * X = b • (X ^ 1 : K[X]) := by
              simp [smul_eq_C_mul]
            rw [map_add, hsmul, LinearMap.map_smul, smul_eq_C_mul]
        _ = C (2 : K) * X + C b := by
            rw [hasseDeriv_X_pow, hasseDeriv_X_pow]
            simp
    have hcop1 : IsCoprime X (C (2 : K) * X + C b) := by
      refine ⟨-C (2 * b⁻¹), C b⁻¹, ?_⟩
      calc
        -C (2 * b⁻¹) * X + C b⁻¹ * (C (2 : K) * X + C b)
            = C (-(2 * b⁻¹) + b⁻¹ * 2) * X + C (b⁻¹ * b) := by
              simp only [C_add, C_neg, C_mul]; ring
        _ = 1 := by
              rw [show -(2 * b⁻¹) + b⁻¹ * 2 = 0 by ring, inv_mul_cancel₀ hc1]
              simp
    have hcop2 : IsCoprime (X + C b) (C (2 : K) * X + C b) := by
      refine ⟨C (2 * b⁻¹), -C b⁻¹, ?_⟩
      calc
        C (2 * b⁻¹) * (X + C b) + (-C b⁻¹) * (C (2 : K) * X + C b)
            = C (2 * b⁻¹ - b⁻¹ * 2) * X + C (2 * (b⁻¹ * b) - b⁻¹ * b) := by
              simp only [C_sub, C_mul]; ring
        _ = 1 := by
              rw [show 2 * b⁻¹ - b⁻¹ * 2 = 0 by ring, inv_mul_cancel₀ hc1,
                show (2 : K) * 1 - 1 = 1 by ring]
              simp
    rw [hderiv, hg_fac]
    exact IsCoprime.mul_left hcop1 hcop2
  have hg_sq : g = X ^ 2 := by
    rw [hg_form, hb_zero]; simp
  refine ⟨r, ?_⟩
  rw [hd]
  have hf_rec : f = taylor (-r) g := by
    simp [g, taylor_taylor]
  rw [hf_rec, hg_sq, taylor_X_pow]
  simp [sub_eq_add_neg]

/-- **Positive-characteristic counterexample obstruction**
(Graf von Bothmer, Labs, Schicho, and van de Woestijne, *J. Algebra* 316 (2007), Section 1):
over every field `F` of prime characteristic `p > 0` and every exponent `e ≥ 1`, the monic
polynomial `f(X) = X ^ (p ^ e + 1) - X ^ (p ^ e)` of degree `p ^ e + 1` satisfies the full
Hasse-Schmidt Casas-Alvero condition `IsCasasAlveroPolynomial f`, yet has distinct roots `0` and
`1` and hence is not a trivial pure power `C c * (X - C r) ^ (p ^ e + 1)`. -/
theorem positive_characteristic_counterexample {F : Type*} [Field F] (p : ℕ)
    [hp : Fact (Nat.Prime p)] [CharP F p] (e : ℕ) (he : 1 ≤ e) :
    ∃ f : F[X], f.Monic ∧ f.natDegree = p ^ e + 1 ∧
      IsCasasAlveroPolynomial f ∧ ¬ IsTrivialPowerPolynomial f := by
  set q := p ^ e
  have hq_ge : 2 ≤ q := by
    calc
      2 = 2 ^ 1 := by ring
      _ ≤ p ^ 1 := Nat.pow_le_pow_left hp.out.two_le 1
      _ ≤ p ^ e := Nat.pow_le_pow_right (Nat.Prime.pos hp.out) he
  set f : F[X] := X ^ (q + 1) - X ^ q
  have hf_deg : f.natDegree = q + 1 := by
    dsimp [f]
    rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt (by simp),
      natDegree_X_pow]
  have hf_mon : f.Monic := by
    dsimp [f]
    exact Monic.sub_of_left (monic_X_pow (q + 1)) (by
      rw [degree_X_pow, degree_X_pow]
      exact_mod_cast Nat.lt_succ_self q)
  refine ⟨f, hf_mon, hf_deg, ?_, ?_⟩
  · intro k hk1 hkd
    rw [hf_deg] at hkd
    have hk_le : k ≤ q := by omega
    have hderiv : hasseDeriv k f =
        C (((q + 1).choose k : ℕ) : F) * X ^ (q + 1 - k) -
          C ((q.choose k : ℕ) : F) * X ^ (q - k) := by
      dsimp [f]
      rw [map_sub, hasseDeriv_X_pow, hasseDeriv_X_pow]
    by_cases hkq : k < q
    · refine not_isCoprime_of_common_root (r := 0) ?_ ?_
      · dsimp [f]
        simp [zero_pow (by omega : q + 1 ≠ 0), zero_pow (by omega : q ≠ 0)]
      · rw [hderiv]
        simp [zero_pow (by omega : q + 1 - k ≠ 0), zero_pow (by omega : q - k ≠ 0)]
    · have hk_eq : k = q := by omega
      subst hk_eq
      refine not_isCoprime_of_common_root (r := 1) ?_ ?_
      · dsimp [f]; simp
      · rw [hderiv]
        have hq_dvd : p ∣ q := dvd_pow_self p (by omega : e ≠ 0)
        have hq_cast : ((q : ℕ) : F) = 0 := (CharP.cast_eq_zero_iff F p q).mpr hq_dvd
        simp [Nat.choose_self, hq_cast]
  · rintro ⟨c, r, hc, hfeq⟩
    rw [hf_deg] at hfeq
    have hev0 : f.eval 0 = 0 := by
      dsimp [f]
      simp [zero_pow (by omega : q + 1 ≠ 0), zero_pow (by omega : q ≠ 0)]
    have hev1 : f.eval 1 = 0 := by
      dsimp [f]; simp
    rw [hfeq] at hev0 hev1
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, zero_sub, mul_eq_zero, hc,
      false_or, pow_eq_zero_iff (by omega : q + 1 ≠ 0), neg_eq_zero, sub_eq_zero] at hev0 hev1
    subst hev0
    exact one_ne_zero hev1

end TruthMines.CasasAlveroConjecture
