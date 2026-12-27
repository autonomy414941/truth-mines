module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import TruthMines.Results.IntrinsicQCurveStrongBsd.Statement

/-!
# Verified Algebraic, `j`-Invariant, Torsion, Non-Isomorphism, and Conjugate `2`-Isogeny Foundations for `W_{56} / ℚ(√2)`

Unconditionally proves in Lean 4 (standard kernel axioms only):
1. `finrank_realQuadTwoField`: `[ℚ(√2) : ℚ] = 2` and the `{1, √2}` `ℚ`-basis decomposition;
2. `level56QCurve_Δ_factorization`, `level56QCurve_j_eq`, `level56QCurveTwist_j_not_rat`, and
   `level56QCurveTwist_j_not_integral`: exact `(I₂, I₁)` prime-element discriminant factorization
   `Δ(W_{56}) = 2¹² · ((3 + √2)(1 - √2))² · ((3 - √2)(1 + √2))` over `ℤ[√2]`,
   `49 · j(W_{56}) = 302912 + 210688√2`, `j(W_{56}^{(d)}) = j(W_{56}) ∉ ℚ`, and
   `j(W_{56}^{(d)}) ∉ 𝓞_{ℚ(√2)}` for every `d ≠ 0` (establishing geometric non-CM over `ℂ` and
   non-descent to `ℚ`);
3. `level56QCurveTwist_not_isomorphic`: pairwise `ℚ(√2)`-non-isomorphism of `W_{56}^{(d_q)}` across
   all distinct odd primes `q₁ ≠ q₂`;
4. `admissibleLevel56Primes_infinite` and `mem_admissibleLevel56Primes_explicit`: infinitude of the
   mod-`56` admissible prime set `S_{56}` via Dirichlet's theorem and verification of the explicit
   realizations `q ∈ {3, 5, 13, 19, 59, 61, 83, 101}`;
5. `conjIsogenyChange_twoIsogenyCodomain_twist`, `mordellWeilRegulator_level56Twist_conj_kummer`,
   `finite_pointSha_level56Twist_iff_conj`, and `exists_two_pow_card_pointSha_level56Twist_conj`:
   exact Galois-conjugate Vélu `2`-isogeny isomorphism `C_{√2} • Cod(W_{56}^{(d)}) = σ(W_{56}^{(d)})`,
   Cassels regulator–torsion–Kummer transport, and all-place Galois-cohomological `pointSha`
   comparisons between `W_{56}^{(d)}` and `σ(W_{56}^{(d)})`;
6. `card_twoTorsion_level56QCurveTwist`, `card_twoTorsion_level56QCurveConjTwist`,
   `six_dvd_card_torsion_level56QCurve`, and `six_dvd_card_torsion_level56QCurveConj`: exact
   `2`-torsion order `#W_{56}^{(d)}(K)[2] = #σ(W_{56}^{(d)})(K)[2] = 2` for all `d ≠ 0`, and
   explicit order-`6` torsion generators `P₆ = (2 - 4√2, 4 - 8√2)` and `σ(P₆) = (2 + 4√2, 4 + 8√2)`
   on `(W_{56}(K), σ(W_{56})(K))`;
7. `strongBSD_strongBSDAtPrime`, `weakBSD_of_strongBSDAtPrime`, and
   `strongBSDAtPrime_variableChange_iff`: unconditional `Core.BSD.StrongBSD → StrongBSDAtPrime · p`,
   `StrongBSDAtPrime · p → Core.BSD.WeakBSD`, and Weierstrass coordinate-change invariance of
   `StrongBSDAtPrime`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Results.IntrinsicQCurveStrongBsd

open Polynomial WeierstrassCurve IntermediateField NumberField
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.BSD
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open scoped Classical

/-- The untwisted (`d = 1`) level-`56` intrinsic non-CM degree-`2` `ℚ`-curve over `K = ℚ(√2)` in
`twoIsogenyCurve` normal form: `W_{56} : y² = x³ + 4√2 x² + (4 - 8√2) x`
(LMFDB `2.2.8.1-49.1-a4`, `#W_{56}(K)_tors = 6`, `Tam(W_{56, min}/K) = 2`). -/
def level56QCurve : WeierstrassCurve realQuadTwoField :=
  twoIsogenyCurve realQuadTwoField (4 * sqrtTwo) (4 - 8 * sqrtTwo)

/-- The `Gal(K/ℚ)`-conjugate base curve `σ(W_{56}) : y² = x³ - 4√2 x² + (4 + 8√2) x`. -/
def level56QCurveConj : WeierstrassCurve realQuadTwoField :=
  twoIsogenyCurve realQuadTwoField (-(4 * sqrtTwo)) (4 + 8 * sqrtTwo)

theorem sqrtTwo_ne_zero : (sqrtTwo : realQuadTwoField) ≠ 0 := by
  intro h
  have hsq : (sqrtTwo : realQuadTwoField) ^ 2 = 0 := by rw [h, sq, zero_mul]
  rw [sqrtTwo_sq] at hsq
  norm_num at hsq

/-- The canonical coordinate scaling `C_{√2} = ⟨√2, 0, 0, 0⟩` identifying the Vélu `2`-isogeny
codomain of `W_{56}^{(d)}` with its `Gal(K/ℚ)`-conjugate `σ(W_{56}^{(d)})`. -/
def conjIsogenyChange : VariableChange realQuadTwoField :=
  ⟨Units.mk0 sqrtTwo sqrtTwo_ne_zero, 0, 0, 0⟩

instance instIsEllipticLevel56QCurve : level56QCurve.IsElliptic :=
  twoIsogenyCurve_isElliptic (two_ne_zero : (2 : realQuadTwoField) ≠ 0)
    level56QCurve_b_ne_zero level56QCurve_disc_factor_ne_zero

instance instIsEllipticLevel56QCurveConj : level56QCurveConj.IsElliptic :=
  twoIsogenyCurve_isElliptic (two_ne_zero : (2 : realQuadTwoField) ≠ 0)
    level56QCurveConj_b_ne_zero level56QCurveConj_disc_factor_ne_zero

/-! ## Section 1: Degree `[ℚ(√2) : ℚ] = 2` and `{1, √2}` Coordinate Representation -/

theorem minpoly_sqrtTwoC :
    minpoly ℚ sqrtTwoC = Polynomial.X ^ 2 - Polynomial.C (2 : ℚ) := by
  have hmon : (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)).Monic :=
    Polynomial.monic_X_pow_sub_C (2 : ℚ) (by omega)
  have haeval : Polynomial.aeval sqrtTwoC (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)) = 0 := by
    simp [sqrtTwoC_sq]
  have hdvd : minpoly ℚ sqrtTwoC ∣ Polynomial.X ^ 2 - Polynomial.C (2 : ℚ) :=
    minpoly.dvd ℚ sqrtTwoC haeval
  have hdeg_P : (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)).natDegree = 2 :=
    Polynomial.natDegree_X_pow_sub_C
  have hdeg_le : (minpoly ℚ sqrtTwoC).natDegree ≤ 2 := by
    rw [← hdeg_P]
    exact Polynomial.natDegree_le_of_dvd hdvd hmon.ne_zero
  have hdeg_ge : 2 ≤ (minpoly ℚ sqrtTwoC).natDegree := by
    by_contra hlt
    have hpos : 0 < (minpoly ℚ sqrtTwoC).natDegree :=
      minpoly.natDegree_pos isIntegral_sqrtTwoC
    have hdeg1 : (minpoly ℚ sqrtTwoC).natDegree = 1 := by omega
    have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hdeg1)
    have hc1 : (minpoly ℚ sqrtTwoC).coeff 1 = 1 := by
      rw [← hdeg1]; exact minpoly.monic isIntegral_sqrtTwoC
    have hroot := minpoly.aeval ℚ sqrtTwoC
    rw [hlin, hc1] at hroot
    simp only [map_add, map_one, Polynomial.aeval_X, Polynomial.aeval_C, one_mul] at hroot
    have hrat : ((-(minpoly ℚ sqrtTwoC).coeff 0 : ℚ) : realQuadTwoField) = sqrtTwo := by
      apply Subtype.ext
      change (algebraMap ℚ ℂ (-(minpoly ℚ sqrtTwoC).coeff 0)) = sqrtTwoC
      rw [map_neg]
      linear_combination -hroot
    exact sqrtTwo_irrational _ hrat
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic isIntegral_sqrtTwoC) hmon hdvd (by omega)).symm

/-- `[ℚ(√2) : ℚ] = 2`. -/
theorem finrank_realQuadTwoField : Module.finrank ℚ realQuadTwoField = 2 := by
  rw [realQuadTwoField, IntermediateField.adjoin.finrank isIntegral_sqrtTwoC,
    minpoly_sqrtTwoC, Polynomial.natDegree_X_pow_sub_C]

/-- Every element `x ∈ ℚ(√2)` decomposes as `a + b · √2` with `a, b ∈ ℚ`. -/
theorem exists_rat_add_mul_sqrtTwo (x : realQuadTwoField) :
    ∃ a b : ℚ, x = (a : realQuadTwoField) + (b : realQuadTwoField) * sqrtTwo := by
  let pb : PowerBasis ℚ realQuadTwoField := IntermediateField.adjoin.powerBasis isIntegral_sqrtTwoC
  have hdim : pb.dim = 2 := by
    change (minpoly ℚ sqrtTwoC).natDegree = 2
    rw [minpoly_sqrtTwoC, Polynomial.natDegree_X_pow_sub_C]
  have hrepr := pb.basis.sum_repr x
  let f0 : Fin pb.dim := ⟨0, by omega⟩
  let f1 : Fin pb.dim := ⟨1, by omega⟩
  refine ⟨pb.basis.repr x f0, pb.basis.repr x f1, ?_⟩
  conv_lhs => rw [← hrepr]
  have huniv : (Finset.univ : Finset (Fin pb.dim)) = {f0, f1} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases i with ⟨val, hlt⟩
    have : val = 0 ∨ val = 1 := by omega
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [huniv, Finset.sum_pair (by intro h; injection h with h0; omega)]
  have hb0 : pb.basis f0 = 1 := by
    change (IntermediateField.adjoin.powerBasis isIntegral_sqrtTwoC).basis f0 = 1
    rw [PowerBasis.coe_basis]; simp [f0]
  have hb1 : pb.basis f1 = sqrtTwo := by
    change (IntermediateField.adjoin.powerBasis isIntegral_sqrtTwoC).basis f1 = sqrtTwo
    rw [PowerBasis.coe_basis]; simp [f1, sqrtTwo]
  have hsmul : ∀ (q : ℚ) (y : realQuadTwoField), q • y = (q : realQuadTwoField) * y :=
    fun q y ↦ by rw [Algebra.smul_def]; rfl
  rw [hb0, hb1, hsmul, hsmul, mul_one]

lemma rat_linear_independent_sqrtTwo {a b : ℚ}
    (h : (a : realQuadTwoField) + (b : realQuadTwoField) * sqrtTwo = 0) :
    a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp only [Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at h
    exact ⟨h, rfl⟩
  · exfalso
    apply sqrtTwo_irrational (-a / b)
    have hbK : (b : realQuadTwoField) ≠ 0 := Rat.cast_ne_zero.mpr hb
    apply mul_left_cancel₀ hbK
    have hcast : (b : realQuadTwoField) * ((-a / b : ℚ) : realQuadTwoField) = -(a : realQuadTwoField) := by
      push_cast; field_simp [hbK]
    rw [hcast]
    linear_combination -h

/-! ## Section 2: `c₄, c₆, Δ, j` Invariants, Non-Rationality, and Non-Integrality (Non-CM) -/

theorem level56QCurve_c₄_eq :
    level56QCurve.c₄ = (320 : realQuadTwoField) + 384 * sqrtTwo := by
  have h : level56QCurve.c₄ = 256 * sqrtTwo ^ 2 - 192 + 384 * sqrtTwo := by
    unfold level56QCurve twoIsogenyCurve WeierstrassCurve.c₄ WeierstrassCurve.b₂
      WeierstrassCurve.b₄
    dsimp; ring
  rw [h, sqrtTwo_sq]; ring

theorem level56QCurve_c₆_eq :
    level56QCurve.c₆ = (-18432 : realQuadTwoField) - 3584 * sqrtTwo := by
  have h : level56QCurve.c₆ =
      (-4096 * sqrtTwo - 9216) * sqrtTwo ^ 2 + 4608 * sqrtTwo := by
    unfold level56QCurve twoIsogenyCurve WeierstrassCurve.c₆ WeierstrassCurve.b₂
      WeierstrassCurve.b₄ WeierstrassCurve.b₆
    dsimp; ring
  rw [h, sqrtTwo_sq]; ring

theorem level56QCurve_Δ_eq :
    level56QCurve.Δ = (-28672 : realQuadTwoField) + 57344 * sqrtTwo := by
  rw [level56QCurve, twoIsogenyCurve_delta, level56QCurve_disc_factor_eq]
  have h : (16 : realQuadTwoField) * (4 - 8 * sqrtTwo) ^ 2 * (16 + 32 * sqrtTwo) =
      4096 - 8192 * sqrtTwo - 16384 * sqrtTwo ^ 2 + 32768 * sqrtTwo ^ 2 * sqrtTwo := by
    ring
  rw [h, sqrtTwo_sq]; ring

theorem norm_three_add_sqrtTwo :
    (3 + sqrtTwo : realQuadTwoField) * (3 - sqrtTwo) = 7 := by
  calc
    (3 + sqrtTwo : realQuadTwoField) * (3 - sqrtTwo) = 9 - sqrtTwo ^ 2 := by ring
    _ = 7 := by rw [sqrtTwo_sq]; norm_num

theorem norm_one_add_sqrtTwo :
    (1 + sqrtTwo : realQuadTwoField) * (1 - sqrtTwo) = -1 := by
  calc
    (1 + sqrtTwo : realQuadTwoField) * (1 - sqrtTwo) = 1 - sqrtTwo ^ 2 := by ring
    _ = -1 := by rw [sqrtTwo_sq]; norm_num

/-- Exact `(I₂, I₁)` prime-element discriminant factorization over `ℤ[√2]`:
`Δ(W_{56}) = 2¹² · ((3 + √2)(1 - √2))² · ((3 - √2)(1 + √2))`, where `(3 + √2)(3 - √2) = 7` splits
`7` in `ℤ[√2]` and `1 ± √2 ∈ ℤ[√2]ˣ` (`(1 + √2)(1 - √2) = -1`). After scaling by `u = 2` (`u¹² = 2¹²`)
to the global minimal model `W_{56, min}`, `ord_{(3+√2)}(Δ_min) = 2` (Kodaira `I₂`, `c_v = 2`) and
`ord_{(3-√2)}(Δ_min) = 1` (Kodaira `I₁`, `c_v = 1`). -/
theorem level56QCurve_Δ_factorization :
    level56QCurve.Δ =
      (2 : realQuadTwoField) ^ 12 *
        ((3 + sqrtTwo) * (1 - sqrtTwo)) ^ 2 *
        ((3 - sqrtTwo) * (1 + sqrtTwo)) := by
  rw [level56QCurve_Δ_eq]
  have h1 : (3 + sqrtTwo : realQuadTwoField) * (1 - sqrtTwo) = 1 - 2 * sqrtTwo := by
    calc
      (3 + sqrtTwo : realQuadTwoField) * (1 - sqrtTwo) = 3 - 2 * sqrtTwo - sqrtTwo ^ 2 := by ring
      _ = 1 - 2 * sqrtTwo := by rw [sqrtTwo_sq]; ring
  have h2 : (3 - sqrtTwo : realQuadTwoField) * (1 + sqrtTwo) = 1 + 2 * sqrtTwo := by
    calc
      (3 - sqrtTwo : realQuadTwoField) * (1 + sqrtTwo) = 3 + 2 * sqrtTwo - sqrtTwo ^ 2 := by ring
      _ = 1 + 2 * sqrtTwo := by rw [sqrtTwo_sq]; ring
  rw [h1, h2]
  have h3 : (2 : realQuadTwoField) ^ 12 * (1 - 2 * sqrtTwo) ^ 2 * (1 + 2 * sqrtTwo) =
      4096 * (1 - 2 * sqrtTwo - 4 * sqrtTwo ^ 2 + 8 * sqrtTwo ^ 2 * sqrtTwo) := by
    ring
  rw [h3, sqrtTwo_sq]; ring

theorem level56QCurve_c₄_ne_zero : level56QCurve.c₄ ≠ 0 := by
  rw [level56QCurve_c₄_eq]
  intro h
  have h0 := rat_linear_independent_sqrtTwo (a := 320) (b := 384) (by exact_mod_cast h)
  norm_num at h0

theorem level56QCurve_c₆_ne_zero : level56QCurve.c₆ ≠ 0 := by
  rw [level56QCurve_c₆_eq]
  intro h
  have h0 := rat_linear_independent_sqrtTwo (a := -18432) (b := -3584) (by
    push_cast; linear_combination h)
  norm_num at h0

theorem level56QCurve_Δ_ne_zero : level56QCurve.Δ ≠ 0 :=
  instIsEllipticLevel56QCurve.isUnit.ne_zero

/-- Exact `j`-invariant evaluation `49 · j(W_{56}) = 302912 + 210688√2`. -/
theorem level56QCurve_j_eq :
    (49 : realQuadTwoField) * level56QCurve.j = 302912 + 210688 * sqrtTwo := by
  unfold WeierstrassCurve.j
  rw [Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', ← div_eq_inv_mul,
    mul_div_assoc', div_eq_iff level56QCurve_Δ_ne_zero, level56QCurve_c₄_eq, level56QCurve_Δ_eq]
  have h1 : (49 : realQuadTwoField) * (320 + 384 * sqrtTwo) ^ 3 =
      49 * (32768000 + 117964800 * sqrtTwo +
        141557760 * sqrtTwo ^ 2 + 56623104 * sqrtTwo ^ 2 * sqrtTwo) := by ring
  have h2 : (302912 + 210688 * sqrtTwo) * (-28672 + 57344 * sqrtTwo) =
      -8685092864 + 11329339392 * sqrtTwo + 12081692672 * sqrtTwo ^ 2 := by ring
  rw [h1, h2, sqrtTwo_sq]; ring

theorem level56QCurveTwist_c₄_eq (d : ℤ) :
    (level56QCurveTwist d).c₄ = (d : realQuadTwoField) ^ 2 * level56QCurve.c₄ := by
  unfold level56QCurveTwist level56QCurve twoIsogenyCurve WeierstrassCurve.c₄
    WeierstrassCurve.b₂ WeierstrassCurve.b₄
  dsimp; ring

theorem level56QCurveTwist_c₆_eq (d : ℤ) :
    (level56QCurveTwist d).c₆ = (d : realQuadTwoField) ^ 3 * level56QCurve.c₆ := by
  unfold level56QCurveTwist level56QCurve twoIsogenyCurve WeierstrassCurve.c₆
    WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆
  dsimp; ring

theorem level56QCurveTwist_Δ_eq (d : ℤ) :
    (level56QCurveTwist d).Δ = (d : realQuadTwoField) ^ 6 * level56QCurve.Δ := by
  unfold level56QCurveTwist level56QCurve
  rw [twoIsogenyCurve_delta, twoIsogenyCurve_delta]
  ring

theorem level56QCurveTwist_j_eq {d : ℤ} (hd : d ≠ 0) :
    letI : (level56QCurveTwist d).IsElliptic := isElliptic_level56QCurveTwist hd
    (level56QCurveTwist d).j = level56QCurve.j := by
  let _ : (level56QCurveTwist d).IsElliptic := isElliptic_level56QCurveTwist hd
  have hdK : (d : realQuadTwoField) ≠ 0 := Int.cast_ne_zero.mpr hd
  unfold WeierstrassCurve.j
  rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ',
    WeierstrassCurve.coe_Δ', level56QCurveTwist_c₄_eq, level56QCurveTwist_Δ_eq]
  have hΔ : level56QCurve.Δ ≠ 0 := level56QCurve_Δ_ne_zero
  field_simp [hdK, hΔ]

/-- `j(W_{56}) ∉ ℚ` (proving `W_{56}` cannot descend to `ℚ` over `ℂ`). -/
theorem level56QCurve_j_not_rat : ¬ ∃ q : ℚ, (q : realQuadTwoField) = level56QCurve.j := by
  rintro ⟨q, hq⟩
  have h49 := level56QCurve_j_eq
  rw [← hq] at h49
  have hlin : ((49 * q - 302912 : ℚ) : realQuadTwoField) +
      ((-210688 : ℚ) : realQuadTwoField) * sqrtTwo = 0 := by
    push_cast; linear_combination h49
  have h0 := rat_linear_independent_sqrtTwo hlin
  norm_num at h0

theorem level56QCurveTwist_j_not_rat {d : ℤ} (hd : d ≠ 0) :
    letI : (level56QCurveTwist d).IsElliptic := isElliptic_level56QCurveTwist hd
    ¬ ∃ q : ℚ, (q : realQuadTwoField) = (level56QCurveTwist d).j := by
  let _ : (level56QCurveTwist d).IsElliptic := isElliptic_level56QCurveTwist hd
  rw [level56QCurveTwist_j_eq hd]
  exact level56QCurve_j_not_rat

/-- `j(W_{56}) ∉ 𝓞_{ℚ(√2)}` (proving `W_{56}` has non-integral `j`-invariant and hence no
complex multiplication over `ℂ`). -/
theorem level56QCurve_j_not_integral :
    ¬ ∃ r : 𝓞 realQuadTwoField,
      algebraMap (𝓞 realQuadTwoField) realQuadTwoField r = level56QCurve.j := by
  rintro ⟨r, hr⟩
  have hj_int : IsIntegral ℤ level56QCurve.j := hr ▸ r.2
  have hj_rat : IsIntegral ℚ level56QCurve.j := IsIntegral.tower_top hj_int
  let P : Polynomial ℚ :=
    Polynomial.X ^ 2 - Polynomial.C (605824 / 49 : ℚ) * Polynomial.X +
      Polynomial.C (2976813056 / 2401 : ℚ)
  have hP_deg : P.natDegree = 2 := by
    unfold P; compute_degree!
  have hP_monic : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg]
    unfold P
    simp [Polynomial.coeff_X_pow]
  have hP_eval : Polynomial.aeval level56QCurve.j P = 0 := by
    have hj : level56QCurve.j =
        ((302912 / 49 : ℚ) : realQuadTwoField) + ((210688 / 49 : ℚ) : realQuadTwoField) * sqrtTwo := by
      apply mul_left_cancel₀ (show (49 : realQuadTwoField) ≠ 0 by norm_num)
      rw [level56QCurve_j_eq]
      push_cast; ring
    unfold P
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
    change level56QCurve.j ^ 2 - ((605824 / 49 : ℚ) : realQuadTwoField) * level56QCurve.j +
      ((2976813056 / 2401 : ℚ) : realQuadTwoField) = 0
    rw [hj]
    have hstep :
        (((302912 / 49 : ℚ) : realQuadTwoField) +
            ((210688 / 49 : ℚ) : realQuadTwoField) * sqrtTwo) ^ 2 -
          ((605824 / 49 : ℚ) : realQuadTwoField) *
            (((302912 / 49 : ℚ) : realQuadTwoField) +
              ((210688 / 49 : ℚ) : realQuadTwoField) * sqrtTwo) +
          ((2976813056 / 2401 : ℚ) : realQuadTwoField) =
        (-88778866688 / 2401 : realQuadTwoField) +
          (44389433344 / 2401 : realQuadTwoField) * sqrtTwo ^ 2 := by
      push_cast; ring
    rw [hstep, sqrtTwo_sq]; norm_num
  have hdvd : minpoly ℚ level56QCurve.j ∣ P := minpoly.dvd ℚ level56QCurve.j hP_eval
  have hdeg_le : (minpoly ℚ level56QCurve.j).natDegree ≤ 2 := by
    rw [← hP_deg]
    exact Polynomial.natDegree_le_of_dvd hdvd hP_monic.ne_zero
  have hdeg_ge : 2 ≤ (minpoly ℚ level56QCurve.j).natDegree := by
    by_contra hlt
    have hpos : 0 < (minpoly ℚ level56QCurve.j).natDegree := minpoly.natDegree_pos hj_rat
    have hdeg1 : (minpoly ℚ level56QCurve.j).natDegree = 1 := by omega
    have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hdeg1)
    have hc1 : (minpoly ℚ level56QCurve.j).coeff 1 = 1 := by
      rw [← hdeg1]; exact minpoly.monic hj_rat
    have hroot := minpoly.aeval ℚ level56QCurve.j
    rw [hlin, hc1] at hroot
    simp only [map_add, map_one, aeval_X, aeval_C, one_mul] at hroot
    have hcast : ((minpoly ℚ level56QCurve.j).coeff 0 : realQuadTwoField) + level56QCurve.j = 0 := by
      change level56QCurve.j + ((minpoly ℚ level56QCurve.j).coeff 0 : realQuadTwoField) = 0 at hroot
      linear_combination hroot
    exact level56QCurve_j_not_rat ⟨-(minpoly ℚ level56QCurve.j).coeff 0, by
      push_cast; linear_combination -hcast⟩
  have hmin_eq : minpoly ℚ level56QCurve.j = P :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic hj_rat) hP_monic hdvd (by omega)).symm
  have hgauss : minpoly ℚ level56QCurve.j = (minpoly ℤ level56QCurve.j).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hj_int
  have hcoeff1 : P.coeff 1 = ((minpoly ℤ level56QCurve.j).coeff 1 : ℚ) := by
    have := congrArg (fun q : Polynomial ℚ ↦ q.coeff 1) (hmin_eq.symm.trans hgauss)
    simpa [Polynomial.coeff_map] using this
  have hP1 : P.coeff 1 = (-605824 / 49 : ℚ) := by
    unfold P
    simp [Polynomial.coeff_X_pow]
    ring
  rw [hP1] at hcoeff1
  have hint : (49 : ℤ) * (minpoly ℤ level56QCurve.j).coeff 1 = -605824 := by
    have hq : (49 : ℚ) * ((minpoly ℤ level56QCurve.j).coeff 1 : ℚ) = -605824 := by
      rw [← hcoeff1]; norm_num
    exact_mod_cast hq
  omega

theorem level56QCurveTwist_j_not_integral {d : ℤ} (hd : d ≠ 0) :
    letI : (level56QCurveTwist d).IsElliptic := isElliptic_level56QCurveTwist hd
    ¬ ∃ r : 𝓞 realQuadTwoField,
      algebraMap (𝓞 realQuadTwoField) realQuadTwoField r = (level56QCurveTwist d).j := by
  let _ : (level56QCurveTwist d).IsElliptic := isElliptic_level56QCurveTwist hd
  rw [level56QCurveTwist_j_eq hd]
  exact level56QCurve_j_not_integral

/-! ## Section 3: Pairwise `ℚ(√2)`-Non-Isomorphism and Mod-`56` Prime Infinitude -/

private lemma natAbs_signedPrimeDisc (q : ℕ) : (signedPrimeDisc q).natAbs = q := by
  unfold signedPrimeDisc
  split_ifs <;> simp

private lemma not_rat_sq_mul_eq_prime_prod {c : ℕ} (hc : c = 1 ∨ c = 2)
    {q₁ q₂ : ℕ} (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂)
    (ho₁ : q₁ ≠ 2) (hne : q₁ ≠ q₂) (r : ℚ)
    (hr : (c : ℚ) * r ^ 2 = ((signedPrimeDisc q₁ * signedPrimeDisc q₂ : ℤ) : ℚ)) :
    False := by
  have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hdiv : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
  rw [hdiv, div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero 2 hden0)] at hr
  have hint : (c : ℤ) * r.num ^ 2 =
      (signedPrimeDisc q₁ * signedPrimeDisc q₂) * (r.den : ℤ) ^ 2 := by
    exact_mod_cast hr
  have hnat : c * r.num.natAbs ^ 2 = q₁ * q₂ * r.den ^ 2 := by
    have habs := congrArg Int.natAbs hint
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
      natAbs_signedPrimeDisc] at habs
    exact habs
  have hnot_c : ¬ q₁ ∣ c := by
    rcases hc with rfl | rfl
    · exact hq₁.not_dvd_one
    · intro hd; exact ho₁ ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hq₁.ne_one)
  have hdvd_lhs : q₁ ∣ c * r.num.natAbs ^ 2 := by
    rw [hnat]; exact ⟨q₂ * r.den ^ 2, by ring⟩
  have hdvd_num : q₁ ∣ r.num.natAbs :=
    hq₁.dvd_of_dvd_pow ((hq₁.dvd_mul.mp hdvd_lhs).resolve_left hnot_c)
  rcases hdvd_num with ⟨k, hk⟩
  have hcancel : q₁ * (c * k ^ 2) = q₂ * r.den ^ 2 := by
    apply Nat.mul_left_cancel hq₁.pos
    calc
      q₁ * (q₁ * (c * k ^ 2)) = c * (q₁ * k) ^ 2 := by ring
      _ = q₁ * q₂ * r.den ^ 2 := by rw [← hk, hnat]
      _ = q₁ * (q₂ * r.den ^ 2) := by ring
  have hnot_q₂ : ¬ q₁ ∣ q₂ := by
    intro hd; exact hne ((Nat.dvd_prime hq₂).mp hd |>.resolve_left hq₁.ne_one)
  have hdvd_rhs : q₁ ∣ q₂ * r.den ^ 2 := ⟨c * k ^ 2, hcancel.symm⟩
  have hdvd_den : q₁ ∣ r.den :=
    hq₁.dvd_of_dvd_pow ((hq₁.dvd_mul.mp hdvd_rhs).resolve_left hnot_q₂)
  have hdvd_gcd : q₁ ∣ r.num.natAbs.gcd r.den := Nat.dvd_gcd ⟨k, hk⟩ hdvd_den
  rw [r.reduced] at hdvd_gcd
  exact hq₁.not_dvd_one hdvd_gcd

/-- For distinct odd primes `q₁ ≠ q₂`, `W_{56}^{(d_{q₁})}` and `W_{56}^{(d_{q₂})}` are not
isomorphic over `K = ℚ(√2)`. -/
theorem level56QCurveTwist_not_isomorphic {q₁ q₂ : ℕ}
    (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂) (ho₁ : q₁ ≠ 2) (hne : q₁ ≠ q₂) :
    ¬ ∃ C : VariableChange realQuadTwoField,
      C • level56QCurveTwist (signedPrimeDisc q₁) =
        level56QCurveTwist (signedPrimeDisc q₂) := by
  rintro ⟨C, hC⟩
  let d₁ := signedPrimeDisc q₁
  let d₂ := signedPrimeDisc q₂
  have hd₂ : d₂ ≠ 0 := signedPrimeDisc_ne_zero hq₂.ne_zero
  have hd₂K : (d₂ : realQuadTwoField) ≠ 0 := Int.cast_ne_zero.mpr hd₂
  have hc₄ := congrArg WeierstrassCurve.c₄ hC
  have hc₆ := congrArg WeierstrassCurve.c₆ hC
  rw [WeierstrassCurve.variableChange_c₄, level56QCurveTwist_c₄_eq, level56QCurveTwist_c₄_eq] at hc₄
  rw [WeierstrassCurve.variableChange_c₆, level56QCurveTwist_c₆_eq, level56QCurveTwist_c₆_eq] at hc₆
  let uinv : realQuadTwoField := ↑C.u⁻¹
  have hu4 : uinv ^ 4 * (d₁ : realQuadTwoField) ^ 2 = (d₂ : realQuadTwoField) ^ 2 :=
    mul_right_cancel₀ level56QCurve_c₄_ne_zero (by linear_combination hc₄)
  have hu6 : uinv ^ 6 * (d₁ : realQuadTwoField) ^ 3 = (d₂ : realQuadTwoField) ^ 3 :=
    mul_right_cancel₀ level56QCurve_c₆_ne_zero (by linear_combination hc₆)
  have hsqK : (uinv * (d₁ : realQuadTwoField)) ^ 2 = ((d₁ * d₂ : ℤ) : realQuadTwoField) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hd₂K)
    have hstep : (uinv * (d₁ : realQuadTwoField)) ^ 2 * (d₂ : realQuadTwoField) ^ 2 =
        (uinv ^ 6 * (d₁ : realQuadTwoField) ^ 3) * (d₁ : realQuadTwoField) := by
      rw [← hu4]; ring
    rw [hstep, hu6]
    push_cast; ring
  obtain ⟨a, b, hab⟩ := exists_rat_add_mul_sqrtTwo (uinv * (d₁ : realQuadTwoField))
  rw [hab] at hsqK
  have hlin : ((a ^ 2 + 2 * b ^ 2 - ((d₁ * d₂ : ℤ) : ℚ) : ℚ) : realQuadTwoField) +
      ((2 * a * b : ℚ) : realQuadTwoField) * sqrtTwo = 0 := by
    have hexp : ((a : realQuadTwoField) + (b : realQuadTwoField) * sqrtTwo) ^ 2 =
        (a : realQuadTwoField) ^ 2 + (b : realQuadTwoField) ^ 2 * sqrtTwo ^ 2 +
          2 * (a : realQuadTwoField) * (b : realQuadTwoField) * sqrtTwo := by ring
    rw [hexp, sqrtTwo_sq] at hsqK
    push_cast at hsqK ⊢
    linear_combination hsqK
  obtain ⟨hre, him⟩ := rat_linear_independent_sqrtTwo hlin
  have hab0 : a = 0 ∨ b = 0 := mul_eq_zero.mp (by linarith)
  rcases hab0 with rfl | rfl
  · exact not_rat_sq_mul_eq_prime_prod (c := 2) (Or.inr rfl) hq₁ hq₂ ho₁ hne b (by
      push_cast at hre ⊢; linarith)
  · exact not_rat_sq_mul_eq_prime_prod (c := 1) (Or.inl rfl) hq₁ hq₂ ho₁ hne a (by
      push_cast at hre ⊢; linarith)

/-- Infinitude of `admissibleLevel56Primes` (`S_{56}`) via Dirichlet's theorem on primes
`q ≡ 3 (mod 56)`. -/
theorem admissibleLevel56Primes_infinite : admissibleLevel56Primes.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨q, hgt, hprime, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (n := n) (q := 56) (a := 3) (by norm_num) (by decide)
  have h56 : q % 56 = 3 := hmod
  refine ⟨q, ⟨hprime, Or.inl (by omega), Or.inl (by omega)⟩, hgt⟩

theorem mem_admissibleLevel56Primes_explicit :
    ∀ q ∈ ({3, 5, 13, 19, 59, 61, 83, 101} : Set ℕ), q ∈ admissibleLevel56Primes := by
  intro q hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by decide, by decide, by decide⟩

/-! ## Section 4: Galois-Conjugate Vélu `2`-Isogeny and Cohomological `pointSha` Transport -/

/-- For every `d ∈ ℤ`, the coordinate scaling `C_{√2} = ⟨√2, 0, 0, 0⟩` maps the Vélu `2`-isogeny
codomain of `W_{56}^{(d)}` identically onto its `Gal(K/ℚ)`-conjugate `σ(W_{56}^{(d)})`. -/
theorem conjIsogenyChange_twoIsogenyCodomain_twist (d : ℤ) :
    conjIsogenyChange •
      twoIsogenyCodomain realQuadTwoField
        ((d : realQuadTwoField) * (4 * sqrtTwo))
        ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) =
      level56QCurveConjTwist d := by
  have hu : (↑conjIsogenyChange.u⁻¹ : realQuadTwoField) = sqrtTwo⁻¹ := by
    simp [conjIsogenyChange, Units.val_inv_eq_inv_val]
  have hs2 : (sqrtTwo⁻¹ : realQuadTwoField) ^ 2 = (2⁻¹ : realQuadTwoField) := by
    rw [inv_pow, sqrtTwo_sq]
  have hs4 : (sqrtTwo⁻¹ : realQuadTwoField) ^ 4 = (4⁻¹ : realQuadTwoField) := by
    have : (sqrtTwo⁻¹ : realQuadTwoField) ^ 4 = ((sqrtTwo⁻¹ : realQuadTwoField) ^ 2) ^ 2 := by ring
    rw [this, hs2]; norm_num
  ext
  · simp [WeierstrassCurve.variableChange_a₁, conjIsogenyChange, twoIsogenyCodomain,
      twoIsogenyCurve, level56QCurveConjTwist]
  · rw [WeierstrassCurve.variableChange_a₂, hu]
    simp only [conjIsogenyChange, twoIsogenyCodomain, twoIsogenyCurve, level56QCurveConjTwist]
    rw [hs2]; ring_nf
  · simp [WeierstrassCurve.variableChange_a₃, conjIsogenyChange, twoIsogenyCodomain,
      twoIsogenyCurve, level56QCurveConjTwist]
  · rw [WeierstrassCurve.variableChange_a₄, hu]
    simp only [conjIsogenyChange, twoIsogenyCodomain, twoIsogenyCurve, level56QCurveConjTwist]
    have hnum : ((d : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
        4 * ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) =
        4 * ((d : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo)) := by
      calc
        ((d : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
            4 * ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo))
          = (d : realQuadTwoField) ^ 2 * (16 * sqrtTwo ^ 2 - 16 + 32 * sqrtTwo) := by ring
        _ = 4 * ((d : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo)) := by rw [sqrtTwo_sq]; ring
    rw [hnum, hs4]; field_simp; ring_nf
  · simp [WeierstrassCurve.variableChange_a₆, conjIsogenyChange, twoIsogenyCodomain,
      twoIsogenyCurve, level56QCurveConjTwist]

/-- Untwisted `d = 1` specialization: `C_{√2} • twoIsogenyCodomain(W_{56}) = σ(W_{56})`. -/
theorem conjIsogenyChange_twoIsogenyCodomain_level56 :
    conjIsogenyChange •
      twoIsogenyCodomain realQuadTwoField (4 * sqrtTwo) (4 - 8 * sqrtTwo) =
      level56QCurveConj := by
  simpa [level56QCurveConjTwist, level56QCurveConj] using
    conjIsogenyChange_twoIsogenyCodomain_twist 1

/-- All-place `pointSha` finiteness equivalence between `W_{56}^{(d)}` and `σ(W_{56}^{(d)})`. -/
theorem finite_pointSha_level56Twist_iff_conj {d : ℤ} (hd : d ≠ 0) :
    Finite (pointSha realQuadTwoField (level56QCurveTwist d)) ↔
      Finite (pointSha realQuadTwoField (level56QCurveConjTwist d)) := by
  have hdK : (d : realQuadTwoField) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hb : (d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hdK) level56QCurve_b_ne_zero
  have hdisc : ((d : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
      4 * ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) ≠ 0 := by
    have hEq : ((d : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
        4 * ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) =
        (d : realQuadTwoField) ^ 2 * ((4 * sqrtTwo) ^ 2 - 4 * (4 - 8 * sqrtTwo)) := by ring
    rw [hEq]
    exact mul_ne_zero (pow_ne_zero 2 hdK) level56QCurve_disc_factor_ne_zero
  let Cod := twoIsogenyCodomain realQuadTwoField
    ((d : realQuadTwoField) * (4 * sqrtTwo))
    ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo))
  have h1 : Finite (pointSha realQuadTwoField (level56QCurveTwist d)) ↔
      Finite (pointSha realQuadTwoField Cod) :=
    finite_pointSha_twoIsogeny_iff realQuadTwoField hb hdisc
  have h2 : Finite (pointSha realQuadTwoField (conjIsogenyChange • Cod)) ↔
      Finite (pointSha realQuadTwoField Cod) :=
    Equiv.finite_iff (pointShaEquiv_variableChange realQuadTwoField Cod conjIsogenyChange).toEquiv
  rw [conjIsogenyChange_twoIsogenyCodomain_twist d] at h2
  exact h1.trans h2.symm

/-- `2`-power Tate–Shafarevich cardinality comparison between `W_{56}^{(d)}` and `σ(W_{56}^{(d)})`. -/
theorem exists_two_pow_card_pointSha_level56Twist_conj {d : ℤ} (hd : d ≠ 0)
    (hfin : Finite (pointSha realQuadTwoField (level56QCurveTwist d))) :
    ∃ u v : ℕ,
      2 ^ u * Nat.card (pointSha realQuadTwoField (level56QCurveConjTwist d)) =
        2 ^ v * Nat.card (pointSha realQuadTwoField (level56QCurveTwist d)) := by
  have hdK : (d : realQuadTwoField) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hb : (d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hdK) level56QCurve_b_ne_zero
  have hdisc : ((d : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
      4 * ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) ≠ 0 := by
    have hEq : ((d : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
        4 * ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) =
        (d : realQuadTwoField) ^ 2 * ((4 * sqrtTwo) ^ 2 - 4 * (4 - 8 * sqrtTwo)) := by ring
    rw [hEq]
    exact mul_ne_zero (pow_ne_zero 2 hdK) level56QCurve_disc_factor_ne_zero
  let Cod := twoIsogenyCodomain realQuadTwoField
    ((d : realQuadTwoField) * (4 * sqrtTwo))
    ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo))
  obtain ⟨u, v, huv⟩ := exists_two_pow_card_pointSha_twoIsogeny realQuadTwoField hb hdisc hfin
  have hcard : Nat.card (pointSha realQuadTwoField (level56QCurveConjTwist d)) =
      Nat.card (pointSha realQuadTwoField Cod) := by
    rw [← conjIsogenyChange_twoIsogenyCodomain_twist d]
    exact Nat.card_congr
      (pointShaEquiv_variableChange realQuadTwoField Cod conjIsogenyChange).toEquiv
  refine ⟨u, v, ?_⟩
  rw [hcard]
  exact huv

/-- Mordell–Weil rank equality between `W_{56}^{(d)}` and `σ(W_{56}^{(d)})` over `ℚ(√2)`. -/
theorem finrank_level56Twist_eq_conj {d : ℤ} (hd : d ≠ 0) :
    Module.finrank ℤ (level56QCurveConjTwist d).toAffine.Point =
      Module.finrank ℤ (level56QCurveTwist d).toAffine.Point := by
  have hdK : (d : realQuadTwoField) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hb : (d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hdK) level56QCurve_b_ne_zero
  have hdisc : ((d : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
      4 * ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) ≠ 0 := by
    have hEq : ((d : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
        4 * ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) =
        (d : realQuadTwoField) ^ 2 * ((4 * sqrtTwo) ^ 2 - 4 * (4 - 8 * sqrtTwo)) := by ring
    rw [hEq]
    exact mul_ne_zero (pow_ne_zero 2 hdK) level56QCurve_disc_factor_ne_zero
  let Cod := twoIsogenyCodomain realQuadTwoField
    ((d : realQuadTwoField) * (4 * sqrtTwo))
    ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo))
  rw [← conjIsogenyChange_twoIsogenyCodomain_twist d,
    finrank_point_variableChange Cod conjIsogenyChange]
  exact finrank_twoIsogenyCodomain_eq hb hdisc

/-- Odd-primary Tate–Shafarevich isomorphism `Ш(W_{56}^{(d)}/K)[p^∞] ≃+ Ш(σ(W_{56}^{(d)})/K)[p^∞]`
for every odd `p` (in particular every odd prime `p`). -/
def pointPrimarySha_level56Twist_odd_equiv_conj {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : Odd p) :
    pointPrimarySha realQuadTwoField (level56QCurveTwist d) p ≃+
      pointPrimarySha realQuadTwoField (level56QCurveConjTwist d) p := by
  have hdK : (d : realQuadTwoField) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hb : (d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hdK) level56QCurve_b_ne_zero
  have hdisc : ((d : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
      4 * ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) ≠ 0 := by
    have hEq : ((d : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
        4 * ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) =
        (d : realQuadTwoField) ^ 2 * ((4 * sqrtTwo) ^ 2 - 4 * (4 - 8 * sqrtTwo)) := by ring
    rw [hEq]
    exact mul_ne_zero (pow_ne_zero 2 hdK) level56QCurve_disc_factor_ne_zero
  let Cod := twoIsogenyCodomain realQuadTwoField
    ((d : realQuadTwoField) * (4 * sqrtTwo))
    ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo))
  let e1 := pointShaPrimary_twoIsogeny_odd_equiv realQuadTwoField hb hdisc hp
  let evc : pointSha realQuadTwoField Cod ≃+ pointSha realQuadTwoField (level56QCurveConjTwist d) :=
    (pointShaEquiv_variableChange realQuadTwoField Cod conjIsogenyChange).symm.trans
      (by rw [conjIsogenyChange_twoIsogenyCodomain_twist d])
  let e2 : pointPrimarySha realQuadTwoField Cod p ≃+
      pointPrimarySha realQuadTwoField (level56QCurveConjTwist d) p :=
    { toFun := fun x ↦ ⟨evc x.1, by
        rcases (AddCommGroup.mem_primaryComponent.mp x.2) with ⟨k, hk⟩
        exact AddCommGroup.mem_primaryComponent.mpr ⟨k, by rw [← map_nsmul, hk, map_zero]⟩⟩
      invFun := fun y ↦ ⟨evc.symm y.1, by
        rcases (AddCommGroup.mem_primaryComponent.mp y.2) with ⟨k, hk⟩
        exact AddCommGroup.mem_primaryComponent.mpr ⟨k, by rw [← map_nsmul, hk, map_zero]⟩⟩
      left_inv := fun x ↦ Subtype.ext (evc.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (evc.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (evc.map_add x.1 y.1) }
  exact e1.trans e2

private lemma mordellWeilRegulator_congr {U V : WeierstrassCurve realQuadTwoField}
    [hU : U.IsElliptic] [hV : V.IsElliptic] (h : U = V) :
    mordellWeilRegulator U = mordellWeilRegulator V := by
  subst h
  obtain rfl : hU = hV := Subsingleton.elim hU hV
  rfl

private lemma card_torsion_congr {U V : WeierstrassCurve realQuadTwoField} (h : U = V) :
    Nat.card (AddCommGroup.torsion U.toAffine.Point) =
      Nat.card (AddCommGroup.torsion V.toAffine.Point) := by
  subst h; rfl

lemma level56Twist_b_ne_zero {d : ℤ} (hd : d ≠ 0) :
    (d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo) ≠ 0 :=
  mul_ne_zero (pow_ne_zero 2 (Int.cast_ne_zero.mpr hd)) level56QCurve_b_ne_zero

lemma level56Twist_disc_ne_zero {d : ℤ} (hd : d ≠ 0) :
    ((d : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
      4 * ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) ≠ 0 := by
  have hEq : ((d : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
      4 * ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) =
      (d : realQuadTwoField) ^ 2 * ((4 * sqrtTwo) ^ 2 - 4 * (4 - 8 * sqrtTwo)) := by ring
  rw [hEq]
  exact mul_ne_zero (pow_ne_zero 2 (Int.cast_ne_zero.mpr hd)) level56QCurve_disc_factor_ne_zero

/-- Cassels' global regulator–torsion–Kummer transport law directly between `W_{56}^{(d)}` and its
`Gal(K/ℚ)`-conjugate `σ(W_{56}^{(d)})` over `K = ℚ(√2)`. -/
theorem mordellWeilRegulator_level56Twist_conj_kummer {d : ℤ} (hd : d ≠ 0) :
    let _ : (level56QCurveTwist d).IsElliptic := isElliptic_level56QCurveTwist hd
    let _ : (level56QCurveConjTwist d).IsElliptic := isElliptic_level56QCurveConjTwist hd
    (Nat.card (Set.range
        (twoIsogenyKummerHom (two_ne_zero : (2 : realQuadTwoField) ≠ 0)
          (level56Twist_b_ne_zero hd) (level56Twist_disc_ne_zero hd))) : ℝ) *
      ((Nat.card (AddCommGroup.torsion (level56QCurveTwist d).toAffine.Point) : ℝ) ^ 2) *
      mordellWeilRegulator (level56QCurveConjTwist d) =
    (Nat.card (Set.range
        (dualTwoIsogenyKummerHom (two_ne_zero : (2 : realQuadTwoField) ≠ 0)
          (level56Twist_b_ne_zero hd) (level56Twist_disc_ne_zero hd))) : ℝ) *
      ((Nat.card (AddCommGroup.torsion (level56QCurveConjTwist d).toAffine.Point) : ℝ) ^ 2) *
      mordellWeilRegulator (level56QCurveTwist d) := by
  let _ : (level56QCurveTwist d).IsElliptic := isElliptic_level56QCurveTwist hd
  let _ : (level56QCurveConjTwist d).IsElliptic := isElliptic_level56QCurveConjTwist hd
  let hb := level56Twist_b_ne_zero hd
  let hdisc := level56Twist_disc_ne_zero hd
  let Cod := twoIsogenyCodomain realQuadTwoField
    ((d : realQuadTwoField) * (4 * sqrtTwo))
    ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo))
  let _ : Cod.IsElliptic :=
    twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : realQuadTwoField) ≠ 0) hb hdisc
  have hreg : mordellWeilRegulator (level56QCurveConjTwist d) = mordellWeilRegulator Cod := by
    rw [← mordellWeilRegulator_congr (conjIsogenyChange_twoIsogenyCodomain_twist d),
      mordellWeilRegulator_variableChange Cod conjIsogenyChange]
  have htors : Nat.card (AddCommGroup.torsion (level56QCurveConjTwist d).toAffine.Point) =
      Nat.card (AddCommGroup.torsion Cod.toAffine.Point) := by
    rw [← card_torsion_congr (conjIsogenyChange_twoIsogenyCodomain_twist d),
      card_torsion_variableChange Cod conjIsogenyChange]
  dsimp only
  rw [hreg, htors]
  exact mordellWeilRegulator_twoIsogeny_kummer hb hdisc

/-! ## Section 5: Exact `2`-Torsion Cardinality Across All Twists and Explicit Order-`6` Torsion on `(W_{56}, σ(W_{56}))` -/

theorem not_isSquare_one_add_two_sqrtTwo :
    ¬ IsSquare ((1 : realQuadTwoField) + 2 * sqrtTwo) := by
  rintro ⟨x, hx⟩
  obtain ⟨a, b, rfl⟩ := exists_rat_add_mul_sqrtTwo x
  have hlin : ((a ^ 2 + 2 * b ^ 2 - 1 : ℚ) : realQuadTwoField) +
      ((2 * a * b - 2 : ℚ) : realQuadTwoField) * sqrtTwo = 0 := by
    have hexp : ((a : realQuadTwoField) + (b : realQuadTwoField) * sqrtTwo) *
        ((a : realQuadTwoField) + (b : realQuadTwoField) * sqrtTwo) =
        (a : realQuadTwoField) ^ 2 + (b : realQuadTwoField) ^ 2 * sqrtTwo ^ 2 +
          2 * (a : realQuadTwoField) * (b : realQuadTwoField) * sqrtTwo := by ring
    rw [hexp, sqrtTwo_sq] at hx
    push_cast
    linear_combination -hx
  obtain ⟨hre, him⟩ := rat_linear_independent_sqrtTwo hlin
  have hab : a * b = 1 := by linarith
  have hsq : (a ^ 2 - 2 * b ^ 2) ^ 2 + 8 * (a * b) ^ 2 = (a ^ 2 + 2 * b ^ 2) ^ 2 := by ring
  have hnn : (0 : ℚ) ≤ (a ^ 2 - 2 * b ^ 2) ^ 2 := sq_nonneg _
  nlinarith

theorem not_isSquare_one_sub_two_sqrtTwo :
    ¬ IsSquare ((1 : realQuadTwoField) - 2 * sqrtTwo) := by
  rintro ⟨x, hx⟩
  obtain ⟨a, b, rfl⟩ := exists_rat_add_mul_sqrtTwo x
  have hlin : ((a ^ 2 + 2 * b ^ 2 - 1 : ℚ) : realQuadTwoField) +
      ((2 * a * b + 2 : ℚ) : realQuadTwoField) * sqrtTwo = 0 := by
    have hexp : ((a : realQuadTwoField) + (b : realQuadTwoField) * sqrtTwo) *
        ((a : realQuadTwoField) + (b : realQuadTwoField) * sqrtTwo) =
        (a : realQuadTwoField) ^ 2 + (b : realQuadTwoField) ^ 2 * sqrtTwo ^ 2 +
          2 * (a : realQuadTwoField) * (b : realQuadTwoField) * sqrtTwo := by ring
    rw [hexp, sqrtTwo_sq] at hx
    push_cast
    linear_combination -hx
  obtain ⟨hre, him⟩ := rat_linear_independent_sqrtTwo hlin
  have hab : a * b = -1 := by linarith
  have hsq : (a ^ 2 - 2 * b ^ 2) ^ 2 + 8 * (a * b) ^ 2 = (a ^ 2 + 2 * b ^ 2) ^ 2 := by ring
  have hnn : (0 : ℚ) ≤ (a ^ 2 - 2 * b ^ 2) ^ 2 := sq_nonneg _
  nlinarith

/-- Whenever `a² - 4b` is not a square in `F` (`char F ≠ 2`, `b ≠ 0`), `(0, 0)` is the unique
nontrivial `F`-rational `2`-torsion point on `twoIsogenyCurve F a b`, so `#E_{a, b}(F)[2] = 2`. -/
theorem card_twoTorsion_twoIsogenyCurve_of_not_isSquare {F : Type*} [Field F] [DecidableEq F]
    {a b : F} (h2 : (2 : F) ≠ 0) (hb : b ≠ 0) (hnsq : ¬ IsSquare (a ^ 2 - 4 * b)) :
    Nat.card (nsmulAddMonoidHom (α := (twoIsogenyCurve F a b).toAffine.Point) 2).ker = 2 := by
  have hdisc : a ^ 2 - 4 * b ≠ 0 := by
    intro h0; exact hnsq ⟨0, by rw [h0, mul_zero]⟩
  have hker_eq : (nsmulAddMonoidHom (α := (twoIsogenyCurve F a b).toAffine.Point) 2).ker =
      (twoIsogenyHom h2 hb hdisc).ker := by
    ext P
    rw [AddMonoidHom.mem_ker, mem_ker_twoIsogenyHom_iff h2 hb hdisc P]
    change (2 : ℕ) • P = 0 ↔ P = 0 ∨ P = twoIsogenyOrigin h2 hb hdisc
    constructor
    · intro h2P
      rcases P with _ | ⟨x, y, hns⟩
      · exact Or.inl rfl
      · rw [two_nsmul] at h2P
        have hneg : (WeierstrassCurve.Affine.Point.some x y hns :
            (twoIsogenyCurve F a b).toAffine.Point) =
            -WeierstrassCurve.Affine.Point.some x y hns :=
          eq_neg_of_add_eq_zero_left h2P
        rw [WeierstrassCurve.Affine.Point.neg_some] at hneg
        simp only [twoIsogenyCurve_negY, WeierstrassCurve.Affine.Point.some.injEq,
          true_and] at hneg
        have hy : y = 0 := mul_left_cancel₀ h2 (by linear_combination hneg)
        have heq := (twoIsogenyCurve_nonsingular_iff h2 hb hdisc x y).mp hns
        rw [hy, zero_pow (by decide : 2 ≠ 0)] at heq
        have hfac : x * (x ^ 2 + a * x + b) = 0 := by linear_combination -heq
        rcases mul_eq_zero.mp hfac with hx0 | hquad
        · exact Or.inr (twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc hns hx0)
        · exfalso
          apply hnsq
          refine ⟨2 * x + a, ?_⟩
          linear_combination -4 * hquad
    · rintro (rfl | rfl)
      · simp
      · rw [two_nsmul, twoIsogenyOrigin_add_self h2 hb hdisc]
  rw [hker_eq]
  exact card_ker_twoIsogenyHom h2 hb hdisc

/-- Exact `2`-torsion cardinality `#W_{56}^{(d)}(K)[2] = 2` for every nonzero twist `d ≠ 0`. -/
theorem card_twoTorsion_level56QCurveTwist {d : ℤ} (hd : d ≠ 0) :
    Nat.card (nsmulAddMonoidHom (α := (level56QCurveTwist d).toAffine.Point) 2).ker = 2 := by
  unfold level56QCurveTwist
  have hdK : (d : realQuadTwoField) ≠ 0 := Int.cast_ne_zero.mpr hd
  apply card_twoTorsion_twoIsogenyCurve_of_not_isSquare
    (two_ne_zero : (2 : realQuadTwoField) ≠ 0)
    (mul_ne_zero (pow_ne_zero 2 hdK) level56QCurve_b_ne_zero)
  rintro ⟨z, hz⟩
  apply not_isSquare_one_add_two_sqrtTwo
  have hdisc : ((d : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
      4 * ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) =
      (4 * (d : realQuadTwoField)) ^ 2 * (1 + 2 * sqrtTwo) := by
    calc
      ((d : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
          4 * ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo))
        = (d : realQuadTwoField) ^ 2 * (16 * sqrtTwo ^ 2 - 16 + 32 * sqrtTwo) := by ring
      _ = (4 * (d : realQuadTwoField)) ^ 2 * (1 + 2 * sqrtTwo) := by rw [sqrtTwo_sq]; ring
  rw [hdisc] at hz
  have h4d : (4 * (d : realQuadTwoField)) ≠ 0 := mul_ne_zero (by norm_num) hdK
  refine ⟨z / (4 * (d : realQuadTwoField)), ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero h4d h4d)]
  linear_combination hz

/-- Exact `2`-torsion cardinality `#σ(W_{56}^{(d)})(K)[2] = 2` for every nonzero twist `d ≠ 0`. -/
theorem card_twoTorsion_level56QCurveConjTwist {d : ℤ} (hd : d ≠ 0) :
    Nat.card (nsmulAddMonoidHom (α := (level56QCurveConjTwist d).toAffine.Point) 2).ker = 2 := by
  unfold level56QCurveConjTwist
  have hdK : (d : realQuadTwoField) ≠ 0 := Int.cast_ne_zero.mpr hd
  apply card_twoTorsion_twoIsogenyCurve_of_not_isSquare
    (two_ne_zero : (2 : realQuadTwoField) ≠ 0)
    (mul_ne_zero (pow_ne_zero 2 hdK) level56QCurveConj_b_ne_zero)
  rintro ⟨z, hz⟩
  apply not_isSquare_one_sub_two_sqrtTwo
  have hdisc : (-((d : realQuadTwoField) * (4 * sqrtTwo))) ^ 2 -
      4 * ((d : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo)) =
      (4 * (d : realQuadTwoField)) ^ 2 * (1 - 2 * sqrtTwo) := by
    calc
      (-((d : realQuadTwoField) * (4 * sqrtTwo))) ^ 2 -
          4 * ((d : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo))
        = (d : realQuadTwoField) ^ 2 * (16 * sqrtTwo ^ 2 - 16 - 32 * sqrtTwo) := by ring
      _ = (4 * (d : realQuadTwoField)) ^ 2 * (1 - 2 * sqrtTwo) := by rw [sqrtTwo_sq]; ring
  rw [hdisc] at hz
  have h4d : (4 * (d : realQuadTwoField)) ≠ 0 := mul_ne_zero (by norm_num) hdK
  refine ⟨z / (4 * (d : realQuadTwoField)), ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero h4d h4d)]
  linear_combination hz

/-- Distinguished order-`6` torsion generator `P₆ = (2 - 4√2, 4 - 8√2)` on `W_{56}(ℚ(√2))`. -/
def level56PointSix : level56QCurve.toAffine.Point :=
  WeierstrassCurve.Affine.Point.some (2 - 4 * sqrtTwo) (4 - 8 * sqrtTwo) <| by
    unfold level56QCurve
    rw [twoIsogenyCurve_nonsingular_iff (two_ne_zero : (2 : realQuadTwoField) ≠ 0)
      level56QCurve_b_ne_zero level56QCurve_disc_factor_ne_zero]
    have h1 : (4 - 8 * sqrtTwo : realQuadTwoField) ^ 2 =
        16 - 64 * sqrtTwo + 64 * sqrtTwo ^ 2 := by ring
    have h2 : (2 - 4 * sqrtTwo : realQuadTwoField) ^ 3 +
        (4 * sqrtTwo) * (2 - 4 * sqrtTwo) ^ 2 + (4 - 8 * sqrtTwo) * (2 - 4 * sqrtTwo) =
        16 - 64 * sqrtTwo + 64 * sqrtTwo ^ 2 := by ring
    rw [h1, h2]

/-- Order-`3` torsion point `2 • P₆ = (2, 4)` on `W_{56}(ℚ(√2))`. -/
def level56PointThree : level56QCurve.toAffine.Point :=
  WeierstrassCurve.Affine.Point.some 2 4 <| by
    unfold level56QCurve
    rw [twoIsogenyCurve_nonsingular_iff (two_ne_zero : (2 : realQuadTwoField) ≠ 0)
      level56QCurve_b_ne_zero level56QCurve_disc_factor_ne_zero]
    ring

theorem two_nsmul_level56PointSix :
    (2 : ℕ) • level56PointSix = level56PointThree := by
  rw [two_nsmul]
  dsimp [level56PointSix, level56PointThree]
  have hy_ne : (4 - 8 * sqrtTwo : realQuadTwoField) ≠
      level56QCurve.toAffine.negY (2 - 4 * sqrtTwo) (4 - 8 * sqrtTwo) := by
    unfold level56QCurve
    rw [twoIsogenyCurve_negY]
    intro h
    exact level56QCurve_b_ne_zero (mul_left_cancel₀ (two_ne_zero : (2 : realQuadTwoField) ≠ 0)
      (by linear_combination h))
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  have hslope : level56QCurve.toAffine.slope (2 - 4 * sqrtTwo) (2 - 4 * sqrtTwo)
      (4 - 8 * sqrtTwo) (4 - 8 * sqrtTwo) = 2 - sqrtTwo := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne]
    dsimp [level56QCurve, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY, twoIsogenyCurve]
    have hden : (4 - 8 * sqrtTwo : realQuadTwoField) - (- (4 - 8 * sqrtTwo) - 0 * (2 - 4 * sqrtTwo) - 0) =
        2 * (4 - 8 * sqrtTwo) := by ring
    rw [hden]
    have hden_ne : (2 * (4 - 8 * sqrtTwo) : realQuadTwoField) ≠ 0 :=
      mul_ne_zero (by norm_num) level56QCurve_b_ne_zero
    rw [div_eq_iff hden_ne]
    have hnum : 3 * (2 - 4 * sqrtTwo) ^ 2 + 2 * (4 * sqrtTwo) * (2 - 4 * sqrtTwo) +
        (4 - 8 * sqrtTwo) - 0 * (4 - 8 * sqrtTwo) =
        16 - 40 * sqrtTwo + 16 * sqrtTwo ^ 2 := by ring
    have hrhs : (2 - sqrtTwo) * (2 * (4 - 8 * sqrtTwo)) =
        16 - 40 * sqrtTwo + 16 * sqrtTwo ^ 2 := by ring
    rw [hnum, hrhs]
  rw [hslope]
  have hx3 : level56QCurve.toAffine.addX (2 - 4 * sqrtTwo) (2 - 4 * sqrtTwo) (2 - sqrtTwo) = 2 := by
    dsimp [level56QCurve, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX, twoIsogenyCurve]
    have h : (2 - sqrtTwo : realQuadTwoField) ^ 2 + 0 * (2 - sqrtTwo) - 4 * sqrtTwo -
        (2 - 4 * sqrtTwo) - (2 - 4 * sqrtTwo) = sqrtTwo ^ 2 := by ring
    rw [h, sqrtTwo_sq]
  refine ⟨hx3, ?_⟩
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hx3]
  dsimp [level56QCurve, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY, twoIsogenyCurve]
  have h : -((2 - sqrtTwo : realQuadTwoField) * (2 - (2 - 4 * sqrtTwo)) + (4 - 8 * sqrtTwo)) -
      0 * 2 - 0 = 4 * sqrtTwo ^ 2 - 4 := by ring
  rw [h, sqrtTwo_sq]; norm_num

/-- Order-`2` point `(0, 0)` typed directly on `level56QCurve`. -/
def level56PointTwo : level56QCurve.toAffine.Point :=
  WeierstrassCurve.Affine.Point.some 0 0 <| by
    unfold level56QCurve
    rw [twoIsogenyCurve_nonsingular_iff (two_ne_zero : (2 : realQuadTwoField) ≠ 0)
      level56QCurve_b_ne_zero level56QCurve_disc_factor_ne_zero]
    ring

theorem two_nsmul_level56PointTwo : (2 : ℕ) • level56PointTwo = 0 := by
  rw [two_nsmul]
  dsimp [level56PointTwo]
  exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by
    dsimp [level56QCurve, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY, twoIsogenyCurve]
    ring)

theorem three_nsmul_level56PointSix :
    (3 : ℕ) • level56PointSix = level56PointTwo := by
  have hsplit : (3 : ℕ) • level56PointSix = (2 : ℕ) • level56PointSix + level56PointSix := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul]
  rw [hsplit, two_nsmul_level56PointSix]
  dsimp [level56PointThree, level56PointSix, level56PointTwo]
  have hx_ne : (2 : realQuadTwoField) ≠ 2 - 4 * sqrtTwo := by
    intro h
    apply sqrtTwo_ne_zero
    apply mul_left_cancel₀ (show (4 : realQuadTwoField) ≠ 0 by norm_num)
    linear_combination h
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx_ne]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  have hslope : level56QCurve.toAffine.slope 2 (2 - 4 * sqrtTwo) 4 (4 - 8 * sqrtTwo) = 2 := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne]
    have hsub : (2 : realQuadTwoField) - (2 - 4 * sqrtTwo) = 4 * sqrtTwo := by ring
    have hden_ne : (4 * sqrtTwo : realQuadTwoField) ≠ 0 :=
      mul_ne_zero (by norm_num) sqrtTwo_ne_zero
    rw [hsub, div_eq_iff hden_ne]; ring
  rw [hslope]
  constructor
  · dsimp [level56QCurve, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX, twoIsogenyCurve]
    ring
  · dsimp [level56QCurve, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, twoIsogenyCurve]
    ring

theorem six_nsmul_level56PointSix : (6 : ℕ) • level56PointSix = 0 := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, mul_nsmul', three_nsmul_level56PointSix,
    two_nsmul_level56PointTwo]

theorem addOrderOf_level56PointSix : addOrderOf level56PointSix = 6 := by
  refine addOrderOf_eq_of_nsmul_and_div_prime_nsmul (by decide : 0 < 6)
    six_nsmul_level56PointSix ?_
  intro p hp hdvd
  have hp23 : p = 2 ∨ p = 3 := by
    have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ p := hp.two_le
    interval_cases p
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; exact (by decide : ¬ Nat.Prime 4) hp
    · exfalso; exact (by decide : ¬ (5 ∣ 6)) hdvd
    · exfalso; exact (by decide : ¬ Nat.Prime 6) hp
  rcases hp23 with rfl | rfl
  · change (3 : ℕ) • level56PointSix ≠ 0
    rw [three_nsmul_level56PointSix]
    dsimp [level56PointTwo]; rintro ⟨⟩
  · change (2 : ℕ) • level56PointSix ≠ 0
    rw [two_nsmul_level56PointSix]
    dsimp [level56PointThree]; rintro ⟨⟩

/-- Explicit divisibility `6 ∣ #W_{56}(ℚ(√2))_tors` certified by `P₆ = (2 - 4√2, 4 - 8√2)`. -/
theorem six_dvd_card_torsion_level56QCurve :
    6 ∣ Nat.card (AddCommGroup.torsion level56QCurve.toAffine.Point) := by
  have hmem : level56PointSix ∈ AddCommGroup.torsion level56QCurve.toAffine.Point :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨6, by decide, six_nsmul_level56PointSix⟩
  let t : AddCommGroup.torsion level56QCurve.toAffine.Point := ⟨level56PointSix, hmem⟩
  have hord : addOrderOf t = 6 := by
    refine addOrderOf_eq_of_nsmul_and_div_prime_nsmul (by decide : 0 < 6)
      (Subtype.ext six_nsmul_level56PointSix) ?_
    intro p hp hdvd h0
    have hval0 : (6 / p) • level56PointSix = 0 := congrArg Subtype.val h0
    have h6 : addOrderOf level56PointSix ∣ 6 / p := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hval0
    rw [addOrderOf_level56PointSix] at h6
    have hlt : 6 / p < 6 := Nat.div_lt_self (by decide) hp.one_lt
    have hpos : 0 < 6 / p := Nat.div_pos (Nat.le_of_dvd (by decide) hdvd) hp.pos
    exact Nat.not_dvd_of_pos_of_lt hpos hlt h6
  rw [← hord]
  exact addOrderOf_dvd_natCard t

/-- Distinguished order-`6` torsion generator `σ(P₆) = (2 + 4√2, 4 + 8√2)` on `σ(W_{56})(ℚ(√2))`. -/
def level56ConjPointSix : level56QCurveConj.toAffine.Point :=
  WeierstrassCurve.Affine.Point.some (2 + 4 * sqrtTwo) (4 + 8 * sqrtTwo) <| by
    unfold level56QCurveConj
    rw [twoIsogenyCurve_nonsingular_iff (two_ne_zero : (2 : realQuadTwoField) ≠ 0)
      level56QCurveConj_b_ne_zero level56QCurveConj_disc_factor_ne_zero]
    have h1 : (4 + 8 * sqrtTwo : realQuadTwoField) ^ 2 =
        16 + 64 * sqrtTwo + 64 * sqrtTwo ^ 2 := by ring
    have h2 : (2 + 4 * sqrtTwo : realQuadTwoField) ^ 3 +
        (-(4 * sqrtTwo)) * (2 + 4 * sqrtTwo) ^ 2 + (4 + 8 * sqrtTwo) * (2 + 4 * sqrtTwo) =
        16 + 64 * sqrtTwo + 64 * sqrtTwo ^ 2 := by ring
    rw [h1, h2]

/-- Order-`3` torsion point `2 • σ(P₆) = (2, 4)` on `σ(W_{56})(ℚ(√2))`. -/
def level56ConjPointThree : level56QCurveConj.toAffine.Point :=
  WeierstrassCurve.Affine.Point.some 2 4 <| by
    unfold level56QCurveConj
    rw [twoIsogenyCurve_nonsingular_iff (two_ne_zero : (2 : realQuadTwoField) ≠ 0)
      level56QCurveConj_b_ne_zero level56QCurveConj_disc_factor_ne_zero]
    ring

theorem two_nsmul_level56ConjPointSix :
    (2 : ℕ) • level56ConjPointSix = level56ConjPointThree := by
  rw [two_nsmul]
  dsimp [level56ConjPointSix, level56ConjPointThree]
  have hy_ne : (4 + 8 * sqrtTwo : realQuadTwoField) ≠
      level56QCurveConj.toAffine.negY (2 + 4 * sqrtTwo) (4 + 8 * sqrtTwo) := by
    unfold level56QCurveConj
    rw [twoIsogenyCurve_negY]
    intro h
    exact level56QCurveConj_b_ne_zero (mul_left_cancel₀ (two_ne_zero : (2 : realQuadTwoField) ≠ 0)
      (by linear_combination h))
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  have hslope : level56QCurveConj.toAffine.slope (2 + 4 * sqrtTwo) (2 + 4 * sqrtTwo)
      (4 + 8 * sqrtTwo) (4 + 8 * sqrtTwo) = 2 + sqrtTwo := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne]
    dsimp [level56QCurveConj, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY,
      twoIsogenyCurve]
    have hden : (4 + 8 * sqrtTwo : realQuadTwoField) -
        (- (4 + 8 * sqrtTwo) - 0 * (2 + 4 * sqrtTwo) - 0) =
        2 * (4 + 8 * sqrtTwo) := by ring
    rw [hden]
    have hden_ne : (2 * (4 + 8 * sqrtTwo) : realQuadTwoField) ≠ 0 :=
      mul_ne_zero (by norm_num) level56QCurveConj_b_ne_zero
    rw [div_eq_iff hden_ne]
    have hnum : 3 * (2 + 4 * sqrtTwo) ^ 2 + 2 * (-(4 * sqrtTwo)) * (2 + 4 * sqrtTwo) +
        (4 + 8 * sqrtTwo) - 0 * (4 + 8 * sqrtTwo) =
        16 + 40 * sqrtTwo + 16 * sqrtTwo ^ 2 := by ring
    have hrhs : (2 + sqrtTwo) * (2 * (4 + 8 * sqrtTwo)) =
        16 + 40 * sqrtTwo + 16 * sqrtTwo ^ 2 := by ring
    rw [hnum, hrhs]
  rw [hslope]
  have hx3 : level56QCurveConj.toAffine.addX (2 + 4 * sqrtTwo) (2 + 4 * sqrtTwo) (2 + sqrtTwo) = 2 := by
    dsimp [level56QCurveConj, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
      twoIsogenyCurve]
    have h : (2 + sqrtTwo : realQuadTwoField) ^ 2 + 0 * (2 + sqrtTwo) - (-(4 * sqrtTwo)) -
        (2 + 4 * sqrtTwo) - (2 + 4 * sqrtTwo) = sqrtTwo ^ 2 := by ring
    rw [h, sqrtTwo_sq]
  refine ⟨hx3, ?_⟩
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hx3]
  dsimp [level56QCurveConj, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY,
    twoIsogenyCurve]
  have h : -((2 + sqrtTwo : realQuadTwoField) * (2 - (2 + 4 * sqrtTwo)) + (4 + 8 * sqrtTwo)) -
      0 * 2 - 0 = 4 * sqrtTwo ^ 2 - 4 := by ring
  rw [h, sqrtTwo_sq]; norm_num

/-- Order-`2` point `(0, 0)` typed directly on `level56QCurveConj`. -/
def level56ConjPointTwo : level56QCurveConj.toAffine.Point :=
  WeierstrassCurve.Affine.Point.some 0 0 <| by
    unfold level56QCurveConj
    rw [twoIsogenyCurve_nonsingular_iff (two_ne_zero : (2 : realQuadTwoField) ≠ 0)
      level56QCurveConj_b_ne_zero level56QCurveConj_disc_factor_ne_zero]
    ring

theorem two_nsmul_level56ConjPointTwo : (2 : ℕ) • level56ConjPointTwo = 0 := by
  rw [two_nsmul]
  dsimp [level56ConjPointTwo]
  exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by
    dsimp [level56QCurveConj, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY,
      twoIsogenyCurve]
    ring)

theorem three_nsmul_level56ConjPointSix :
    (3 : ℕ) • level56ConjPointSix = level56ConjPointTwo := by
  have hsplit : (3 : ℕ) • level56ConjPointSix =
      (2 : ℕ) • level56ConjPointSix + level56ConjPointSix := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul]
  rw [hsplit, two_nsmul_level56ConjPointSix]
  dsimp [level56ConjPointThree, level56ConjPointSix, level56ConjPointTwo]
  have hx_ne : (2 : realQuadTwoField) ≠ 2 + 4 * sqrtTwo := by
    intro h
    apply sqrtTwo_ne_zero
    apply mul_left_cancel₀ (show (4 : realQuadTwoField) ≠ 0 by norm_num)
    linear_combination -h
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx_ne]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  have hslope : level56QCurveConj.toAffine.slope 2 (2 + 4 * sqrtTwo) 4 (4 + 8 * sqrtTwo) = 2 := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne]
    have hsub : (2 : realQuadTwoField) - (2 + 4 * sqrtTwo) = -(4 * sqrtTwo) := by ring
    have hden_ne : (-(4 * sqrtTwo) : realQuadTwoField) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (by norm_num) sqrtTwo_ne_zero)
    rw [hsub, div_eq_iff hden_ne]; ring
  rw [hslope]
  constructor
  · dsimp [level56QCurveConj, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
      twoIsogenyCurve]
    ring
  · dsimp [level56QCurveConj, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, twoIsogenyCurve]
    ring

theorem six_nsmul_level56ConjPointSix : (6 : ℕ) • level56ConjPointSix = 0 := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, mul_nsmul', three_nsmul_level56ConjPointSix,
    two_nsmul_level56ConjPointTwo]

theorem addOrderOf_level56ConjPointSix : addOrderOf level56ConjPointSix = 6 := by
  refine addOrderOf_eq_of_nsmul_and_div_prime_nsmul (by decide : 0 < 6)
    six_nsmul_level56ConjPointSix ?_
  intro p hp hdvd
  have hp23 : p = 2 ∨ p = 3 := by
    have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ p := hp.two_le
    interval_cases p
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; exact (by decide : ¬ Nat.Prime 4) hp
    · exfalso; exact (by decide : ¬ (5 ∣ 6)) hdvd
    · exfalso; exact (by decide : ¬ Nat.Prime 6) hp
  rcases hp23 with rfl | rfl
  · change (3 : ℕ) • level56ConjPointSix ≠ 0
    rw [three_nsmul_level56ConjPointSix]
    dsimp [level56ConjPointTwo]; rintro ⟨⟩
  · change (2 : ℕ) • level56ConjPointSix ≠ 0
    rw [two_nsmul_level56ConjPointSix]
    dsimp [level56ConjPointThree]; rintro ⟨⟩

/-- Explicit divisibility `6 ∣ #σ(W_{56})(ℚ(√2))_tors` certified by `σ(P₆) = (2 + 4√2, 4 + 8√2)`. -/
theorem six_dvd_card_torsion_level56QCurveConj :
    6 ∣ Nat.card (AddCommGroup.torsion level56QCurveConj.toAffine.Point) := by
  have hmem : level56ConjPointSix ∈ AddCommGroup.torsion level56QCurveConj.toAffine.Point :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨6, by decide, six_nsmul_level56ConjPointSix⟩
  let t : AddCommGroup.torsion level56QCurveConj.toAffine.Point := ⟨level56ConjPointSix, hmem⟩
  have hord : addOrderOf t = 6 := by
    refine addOrderOf_eq_of_nsmul_and_div_prime_nsmul (by decide : 0 < 6)
      (Subtype.ext six_nsmul_level56ConjPointSix) ?_
    intro p hp hdvd h0
    have hval0 : (6 / p) • level56ConjPointSix = 0 := congrArg Subtype.val h0
    have h6 : addOrderOf level56ConjPointSix ∣ 6 / p :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr hval0
    rw [addOrderOf_level56ConjPointSix] at h6
    have hlt : 6 / p < 6 := Nat.div_lt_self (by decide) hp.one_lt
    have hpos : 0 < 6 / p := Nat.div_pos (Nat.le_of_dvd (by decide) hdvd) hp.pos
    exact Nat.not_dvd_of_pos_of_lt hpos hlt h6
  rw [← hord]
  exact addOrderOf_dvd_natCard t

/-! ## Section 6: Normalization Bridges Between `StrongBSD`, `StrongBSDAtPrime`, and `WeakBSD` -/

theorem weakBSD_of_strongBSDAtPrime {F : IntermediateField ℚ ℂ} [NumberField F]
    {W : WeierstrassCurve F} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (h : StrongBSDAtPrime F W p) : WeakBSD F W := by
  rcases h with ⟨_, L, _, hL, hord, _, _, _⟩
  exact ⟨L, hL, hord⟩

theorem padicValRat_card_primaryComponent (A : Type*) [AddCommGroup A] [Finite A]
    (p : ℕ) [hp : Fact p.Prime] :
    padicValRat p (Nat.card A : ℚ) =
      padicValRat p (Nat.card (AddCommGroup.primaryComponent A p) : ℚ) := by
  let P := AddCommGroup.primaryComponent A p
  have hmul : Nat.card P * P.index = Nat.card A := AddSubgroup.card_mul_index P
  have hnot_dvd : ¬ (p ∣ P.index) := by
    intro hdvd
    let _ : Fintype (A ⧸ P) := Fintype.ofFinite (A ⧸ P)
    have hdvd' : p ∣ Fintype.card (A ⧸ P) := by
      rwa [← Nat.card_eq_fintype_card]
    obtain ⟨q, hq⟩ := exists_prime_addOrderOf_dvd_card p hdvd'
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective P q
    have hpq : p • QuotientAddGroup.mk' P a = 0 := by
      rw [← hq, addOrderOf_nsmul_eq_zero]
    rw [← map_nsmul] at hpq
    have hpa : p • a ∈ P := (QuotientAddGroup.eq_zero_iff (p • a)).mp hpq
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp hpa
    have haP : a ∈ P := AddCommGroup.mem_primaryComponent.mpr ⟨k + 1, by
      rw [pow_succ, mul_comm, mul_nsmul, hk]⟩
    have hq0 : QuotientAddGroup.mk' P a = 0 := (QuotientAddGroup.eq_zero_iff a).mpr haP
    rw [hq0, addOrderOf_zero] at hq
    exact hp.out.ne_one hq.symm
  have hP_ne : (Nat.card P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hI_ne : (P.index : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by
    change Nat.card (A ⧸ P) ≠ 0
    exact Nat.card_pos.ne')
  rw [← hmul, Nat.cast_mul, padicValRat.mul hP_ne hI_ne]
  have hI_val : padicValRat p (P.index : ℚ) = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hnot_dvd, Nat.cast_zero]
  rw [hI_val, add_zero]

/-- **Normalization Compatibility (`Core.BSD.StrongBSD → StrongBSDAtPrime`)**:
`Core.BSD.StrongBSD F W` unconditionally implies `StrongBSDAtPrime F W p` for every prime `p`. -/
theorem strongBSD_strongBSDAtPrime {F : IntermediateField ℚ ℂ} [NumberField F]
    {W : WeierstrassCurve F} [W.IsElliptic] (h : StrongBSD F W)
    (p : ℕ) [Fact p.Prime] : StrongBSDAtPrime F W p := by
  rcases h with ⟨hfin, L, hL, hord, hlead⟩
  have _ : Finite (pointSha F W) := hfin
  refine ⟨inferInstance, L, (Nat.card (pointSha F W) : ℚ), hL, hord,
    Nat.cast_pos.mpr Nat.card_pos, ?_, ?_⟩
  · rw [hlead, bsdLeadingTerm_eq_of_decEq]
    push_cast
    ring
  · exact padicValRat_card_primaryComponent (pointSha F W) p

/-- Weierstrass coordinate-change invariance of `StrongBSDAtPrime F W p`. -/
theorem strongBSDAtPrime_variableChange_iff (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] (C : VariableChange F)
    (p : ℕ) [Fact p.Prime] :
    StrongBSDAtPrime F (C • W) p ↔ StrongBSDAtPrime F W p := by
  let evc := pointShaEquiv_variableChange F W C
  let ep : pointPrimarySha F (C • W) p ≃+ pointPrimarySha F W p :=
    { toFun := fun x ↦ ⟨evc x.1, by
        rcases (AddCommGroup.mem_primaryComponent.mp x.2) with ⟨k, hk⟩
        exact AddCommGroup.mem_primaryComponent.mpr ⟨k, by rw [← map_nsmul, hk, map_zero]⟩⟩
      invFun := fun y ↦ ⟨evc.symm y.1, by
        rcases (AddCommGroup.mem_primaryComponent.mp y.2) with ⟨k, hk⟩
        exact AddCommGroup.mem_primaryComponent.mpr ⟨k, by rw [← map_nsmul, hk, map_zero]⟩⟩
      left_inv := fun x ↦ Subtype.ext (evc.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (evc.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (evc.map_add x.1 y.1) }
  unfold StrongBSDAtPrime
  rw [Equiv.finite_iff ep.toEquiv, Nat.card_congr ep.toEquiv]
  simp only [hasMeromorphicHasseWeilL_variableChange_iff W C,
    finrank_point_variableChange W C,
    adelicTamagawaVolume_variableChange W C,
    mordellWeilRegulator_variableChange W C,
    card_torsion_variableChange W C]

end TruthMines.Results.IntrinsicQCurveStrongBsd
end
