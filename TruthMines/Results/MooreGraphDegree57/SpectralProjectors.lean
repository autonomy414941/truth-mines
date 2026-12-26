module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import TruthMines.Results.MooreGraphDegree57.Automorphisms

/-!
# Adjacency Projectors, Hoffman–Singleton Classification, and Spectral Trace Bounds

Unconditional matrix-algebraic and cyclotomic trace theorems for diameter-2 Moore graphs
(`IsMooreGraph G d` and `IsMooreGraph G 57`):

1. **Idempotent Matrix Trace & Cyclotomic Rational-Class Trace Constancy**:
   - `idempotent_matrix_trace_eq_nat`: every idempotent matrix over a field has trace equal
     to a natural number (`finrank` of its range).
   - `trace_pow_coprime_of_pow_eq_one`: if `U : Matrix V V ℚ` satisfies `U ^ m = 1` (`0 < m`)
     and `Nat.Coprime t m`, then `(U ^ t).trace = U.trace`.
2. **Moore Adjacency Algebra & Hoffman–Singleton Degree Classification (`d ∈ {2, 3, 7, 57}`)**:
   - `IsMooreGraph.adjMatrix_sq_add_adjMatrix`: `A ^ 2 + A = (d - 1) • 1 + J`.
   - `IsMooreGraph.degree_mem`: every diameter-2 Moore graph has degree `d ∈ {2, 3, 7, 57}`.
3. **Degree-57 PSD Displacement Bound, Subgroup Trace Integrality, and Power Constancy**:
   - `IsMooreGraph.a1_le_500`: for any `g : G ≃g G` on `IsMooreGraph G 57`, `a1 G g ≤ 500`.
   - `IsMooreGraph.subgroup_neg8_trace_eq_nat`: for any finite group `H` acting via
     `ψ : H →* (G ≃g G)`, `∑ h : H, (7 * a0 (ψ h) - a1 G (ψ h) + 50) = 15 * |H| * m` (`m : ℕ`).
   - `IsMooreGraph.a0_a1_pow_coprime`: if `g ^ m = 1` (`0 < m`) and `Nat.Coprime t m`, then
     `a0 (g ^ t) = a0 g` and `a1 G (g ^ t) = a1 G g`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MooreGraphDegree57

open scoped BigOperators Matrix
open SimpleGraph

/-! ### 1. Idempotent matrix trace and cyclotomic trace invariance -/

/-- Every idempotent square matrix over a field has trace equal to a natural number. -/
theorem idempotent_matrix_trace_eq_nat {K : Type*} [Field K]
    {V : Type*} [Fintype V] [DecidableEq V]
    (E : Matrix V V K) (hE : E * E = E) :
    ∃ n : ℕ, E.trace = (n : K) := by
  have he : IsIdempotentElem (Matrix.toLin' E) := by
    change (Matrix.toLin' E).comp (Matrix.toLin' E) = Matrix.toLin' E
    rw [← Matrix.toLin'_mul, hE]
  have hproj : LinearMap.IsProj (LinearMap.range (Matrix.toLin' E)) (Matrix.toLin' E) := by
    refine ⟨fun x => LinearMap.mem_range_self _ x, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact LinearMap.congr_fun he x
  refine ⟨Module.finrank K (LinearMap.range (Matrix.toLin' E)), ?_⟩
  rw [← Matrix.trace_toLin'_eq E, LinearMap.IsProj.trace hproj]

private lemma geom_sum_primitive_root_div {K : Type*} [Field K]
    {ζ : K} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (d : ℤ) :
    (∑ j ∈ Finset.range m, (ζ ^ d) ^ j) = if (m : ℤ) ∣ d then (m : K) else 0 := by
  split_ifs with hd
  · rcases hd with ⟨q, rfl⟩
    have h1 : ζ ^ ((m : ℤ) * q) = 1 := by
      rw [zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    simp [h1]
  · have hne : ζ ^ d ≠ 1 := by
      intro h1
      exact hd ((hζ.zpow_eq_one_iff_dvd d).mp h1)
    have hpow : (ζ ^ d) ^ m = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    have hsum := geom_sum_mul (ζ ^ d) m
    rw [hpow, sub_self] at hsum
    exact (mul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr hne)

/-- If a rational matrix `U` satisfies `U ^ m = 1` (`0 < m`), its trace is invariant under
raising `U` to any exponent `t` coprime to `m`. -/
theorem trace_pow_coprime_of_pow_eq_one
    {V : Type*} [Fintype V] [DecidableEq V]
    (U : Matrix V V ℚ) {m t : ℕ} (hm : 0 < m) (hUm : U ^ m = 1) (htm : Nat.Coprime t m) :
    (U ^ t).trace = U.trace := by
  have : NeZero m := ⟨hm.ne'⟩
  have : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ)) m :=
    IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)
  set ζ : CyclotomicField m ℚ := IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
  have hmL : (m : CyclotomicField m ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let U_L : Matrix V V (CyclotomicField m ℚ) := U.map (algebraMap ℚ (CyclotomicField m ℚ))
  have hUL_pow : ∀ k : ℕ, U_L ^ k = (U ^ k).map (algebraMap ℚ (CyclotomicField m ℚ)) := fun k =>
    (Matrix.map_pow U (algebraMap ℚ (CyclotomicField m ℚ)) k).symm
  have hUL_m : U_L ^ m = 1 := by
    rw [hUL_pow, hUm, Matrix.map_one _ (map_zero _) (map_one _)]
  have hUL_mod : ∀ a : ℕ, U_L ^ (a % m) = U_L ^ a := by
    intro a
    conv_rhs => rw [← Nat.div_add_mod a m]
    rw [pow_add, pow_mul, hUL_m, one_pow, one_mul]
  let Q : ℕ → Matrix V V (CyclotomicField m ℚ) := fun j =>
    (m : CyclotomicField m ℚ)⁻¹ • ∑ r ∈ Finset.range m, (ζ ^ (-(j * r : ℤ))) • (U_L ^ r)
  have hQ_idem : ∀ j : ℕ, Q j * Q j = Q j := by
    intro j
    dsimp only [Q]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sum_mul]
    simp_rw [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add, ← zpow_add₀ hζ0]
    have hstep :
        (∑ x ∈ Finset.range m, ∑ y ∈ Finset.range m,
          (ζ ^ (-(↑j * ↑x : ℤ) + -(↑j * ↑y : ℤ))) • (U_L ^ (x + y))) =
        (m : CyclotomicField m ℚ) • ∑ r ∈ Finset.range m, (ζ ^ (-(↑j * ↑r : ℤ))) • (U_L ^ r) := by
      have hshift : ∀ x ∈ Finset.range m,
          (∑ y ∈ Finset.range m, (ζ ^ (-(↑j * ↑x : ℤ) + -(↑j * ↑y : ℤ))) • (U_L ^ (x + y))) =
          ∑ r ∈ Finset.range m, (ζ ^ (-(↑j * ↑r : ℤ))) • (U_L ^ r) := by
        intro x hx
        refine Finset.sum_bij (fun y _ => (x + y) % m)
          (fun y _ => Finset.mem_range.mpr (Nat.mod_lt _ hm)) ?_ ?_ ?_
        · intro y₁ hy₁ y₂ hy₂ hmod
          rw [Finset.mem_range] at hy₁ hy₂
          have h1 : ((x + y₁ : ℕ) : ZMod m) = ((x + y₂ : ℕ) : ZMod m) := by
            rw [← ZMod.natCast_mod (x + y₁) m, ← ZMod.natCast_mod (x + y₂) m, hmod]
          simp only [Nat.cast_add] at h1
          have h2 := add_left_cancel h1
          rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hy₁, Nat.mod_eq_of_lt hy₂] at h2
          exact h2
        · intro r hr
          rw [Finset.mem_range] at hx hr
          by_cases hxr : x ≤ r
          · refine ⟨r - x, Finset.mem_range.mpr (by omega), ?_⟩
            rw [Nat.add_sub_of_le hxr, Nat.mod_eq_of_lt hr]
          · refine ⟨r + m - x, Finset.mem_range.mpr (by omega), ?_⟩
            have hsum_eq : x + (r + m - x) = r + m := by omega
            rw [hsum_eq, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        · intro y _
          have hzeta_mod : ζ ^ (-(↑j * ↑x : ℤ) + -(↑j * ↑y : ℤ)) =
              ζ ^ (-(↑j * ↑((x + y) % m) : ℤ)) := by
            have hdiv : ((x : ℤ) + (y : ℤ)) - (((x + y) % m : ℕ) : ℤ) =
                (m : ℤ) * (((x + y) / m : ℕ) : ℤ) := by
              have := Nat.div_add_mod (x + y) m
              omega
            have hdvd : (-(↑j * ↑x : ℤ) + -(↑j * ↑y : ℤ)) =
                -(↑j * ↑((x + y) % m) : ℤ) + (m : ℤ) * (-(j : ℤ) * (((x + y) / m : ℕ) : ℤ)) := by
              linear_combination -(j : ℤ) * hdiv
            rw [hdvd, zpow_add₀ hζ0, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow, mul_one]
          rw [hzeta_mod, hUL_mod (x + y)]
      rw [Finset.sum_congr rfl hshift, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul (CyclotomicField m ℚ)]
    rw [hstep, smul_smul, mul_assoc, inv_mul_cancel₀ hmL, mul_one]
  have hU_fourier : ∀ k : ℕ, U_L ^ k = ∑ j ∈ Finset.range m, ((ζ ^ (k : ℤ)) ^ j) • Q j := by
    intro k
    have hterm : ∀ j : ℕ, ((ζ ^ (k : ℤ)) ^ j) • Q j =
        (m : CyclotomicField m ℚ)⁻¹ •
          ∑ r ∈ Finset.range m, (ζ ^ ((k : ℤ) * ↑j + -(↑j * ↑r : ℤ))) • (U_L ^ r) := by
      intro j
      dsimp only [Q]
      rw [smul_comm, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [smul_smul, ← zpow_natCast (ζ ^ (k : ℤ)), ← zpow_mul, ← zpow_add₀ hζ0]
    simp_rw [hterm, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ r ∈ Finset.range m,
        (∑ x ∈ Finset.range m, (ζ ^ ((k : ℤ) * ↑x + -(↑x * ↑r : ℤ))) • (U_L ^ r)) =
        if r = k % m then (m : CyclotomicField m ℚ) • (U_L ^ r) else 0 := by
      intro r hr
      rw [Finset.mem_range] at hr
      have hexp : ∀ x : ℕ, ζ ^ ((k : ℤ) * ↑x + -(↑x * ↑r : ℤ)) = (ζ ^ ((k : ℤ) - r)) ^ x := by
        intro x
        rw [← zpow_natCast, ← zpow_mul]
        congr 1
        ring
      simp_rw [hexp]
      rw [← Finset.sum_smul, geom_sum_primitive_root_div hζ ((k : ℤ) - r)]
      by_cases hdiv : (m : ℤ) ∣ ((k : ℤ) - r)
      · have hrk : r = k % m := by
          have hkmod : (m : ℤ) ∣ ((k : ℤ) - (k % m : ℕ)) := by
            refine ⟨((k / m : ℕ) : ℤ), ?_⟩
            have := Nat.div_add_mod k m
            omega
          have hdiff : (m : ℤ) ∣ (((k % m : ℕ) : ℤ) - (r : ℤ)) := by
            simpa using dvd_sub hdiv hkmod
          have hlt := Nat.mod_lt k hm
          rcases hdiff with ⟨q, hq⟩
          have hbnd : -(m : ℤ) < (m : ℤ) * q ∧ (m : ℤ) * q < (m : ℤ) := by omega
          have hq0 : q = 0 := by nlinarith
          subst hq0
          omega
        simp only [hdiv, ↓reduceIte]
        simp only [hrk, ↓reduceIte]
      · have hrk : r ≠ k % m := by
          intro heq
          apply hdiv
          subst heq
          refine ⟨((k / m : ℕ) : ℤ), ?_⟩
          have := Nat.div_add_mod k m
          omega
        simp only [hdiv, hrk, ↓reduceIte, zero_smul]
    rw [Finset.sum_congr rfl hinner]
    simp only [Finset.sum_ite_eq', Finset.mem_range.mpr (Nat.mod_lt k hm), ↓reduceIte,
      smul_smul, inv_mul_cancel₀ hmL, one_smul, hUL_mod k]
  choose n hn using fun j => idempotent_matrix_trace_eq_nat (Q j) (hQ_idem j)
  have htr : ∀ k : ℕ, algebraMap ℚ (CyclotomicField m ℚ) (U ^ k).trace =
      ∑ j ∈ Finset.range m, (n j : CyclotomicField m ℚ) * (ζ ^ k) ^ j := by
    intro k
    have hmap : algebraMap ℚ (CyclotomicField m ℚ) (U ^ k).trace = (U_L ^ k).trace := by
      rw [hUL_pow]
      simp [Matrix.trace]
    rw [hmap, hU_fourier k, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.trace_smul, hn j, zpow_natCast, smul_eq_mul, mul_comm]
  have hirr : Irreducible (Polynomial.cyclotomic m ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hm
  have hζt : IsPrimitiveRoot (ζ ^ t) m := hζ.pow_of_coprime t htm
  let σ : Gal((CyclotomicField m ℚ)/ℚ) := IsCyclotomicExtension.fromZetaAut hζt hirr
  have hσζ : σ ζ = ζ ^ t := IsCyclotomicExtension.fromZetaAut_spec hζt hirr
  have h1 := congrArg σ (htr 1)
  rw [AlgEquiv.commutes] at h1
  simp only [pow_one, map_sum, map_mul, map_natCast, map_pow, hσζ] at h1
  rw [← htr t] at h1
  exact (algebraMap ℚ (CyclotomicField m ℚ)).injective h1.symm

/-! ### 2. Moore adjacency algebra and Hoffman–Singleton degree classification -/

/-- All-ones matrix indexed by `V` with entries in `R`. -/
def onesMatrix (V R : Type*) [One R] : Matrix V V R :=
  Matrix.of fun _ _ => 1

private lemma degree_mem_of_sq_eq {d m : ℕ} (hd3 : 3 ≤ d)
    (hsqZ : (2 * (m : ℤ) - (d : ℤ) ^ 2) ^ 2 * (4 * (d : ℤ) - 3) =
      ((d : ℤ) * ((d : ℤ) - 2)) ^ 2) :
    d = 3 ∨ d = 7 ∨ d = 57 := by
  have hd2 : 2 ≤ d := by omega
  set a : ℕ := (2 * (m : ℤ) - (d : ℤ) ^ 2).natAbs
  set b : ℕ := d * (d - 2)
  have ha_sq : ((a : ℤ) ^ 2) = (2 * (m : ℤ) - (d : ℤ) ^ 2) ^ 2 := Int.natAbs_sq _
  have hb_cast : (b : ℤ) = (d : ℤ) * ((d : ℤ) - 2) := by
    dsimp only [b]
    rw [Nat.cast_mul, Nat.cast_sub hd2]
    norm_num
  have hsqN : a ^ 2 * (4 * d - 3) = b ^ 2 := by
    apply Int.ofNat.inj
    change (((a ^ 2 * (4 * d - 3) : ℕ) : ℤ) = ((b ^ 2 : ℕ) : ℤ))
    have h4Z : ((4 * d - 3 : ℕ) : ℤ) = 4 * (d : ℤ) - 3 := by omega
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, h4Z, ha_sq, hb_cast, hsqZ]
  have hb_pos : 0 < b := Nat.mul_pos (by omega) (by omega)
  let g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hb_pos
  let a' := a / g
  obtain ⟨b', hb'_def⟩ : ∃ b' : ℕ, b / g = b' := ⟨b / g, rfl⟩
  have ha_eq : a = g * a' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have hb_eq : b = g * b' := by rw [← hb'_def]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have hcop : Nat.Coprime a' b' := by rw [← hb'_def]; exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hsq_red : a' ^ 2 * (4 * d - 3) = b' ^ 2 := by
    have hmul : g ^ 2 * (a' ^ 2 * (4 * d - 3)) = g ^ 2 * b' ^ 2 := by
      calc g ^ 2 * (a' ^ 2 * (4 * d - 3))
          = (g * a') ^ 2 * (4 * d - 3) := by ring
        _ = a ^ 2 * (4 * d - 3) := by rw [← ha_eq]
        _ = b ^ 2 := hsqN
        _ = (g * b') ^ 2 := by rw [hb_eq]
        _ = g ^ 2 * b' ^ 2 := by ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 2) hmul
  have ha'2_dvd : a' ^ 2 ∣ b' ^ 2 := ⟨4 * d - 3, hsq_red.symm⟩
  have ha'2_one : a' ^ 2 = 1 := Nat.eq_one_of_dvd_coprimes (hcop.pow 2 2) (dvd_refl _) ha'2_dvd
  have hb'_sq : 4 * d - 3 = b' ^ 2 := by
    rw [ha'2_one, one_mul] at hsq_red
    exact hsq_red
  have hb'_dvd_b : b' ∣ b := ⟨g, by rw [hb_eq, mul_comm]⟩
  have hb'_dvd_Z : (b' : ℤ) ∣ 15 := by
    have hdvd1 : (b' : ℤ) ∣ (d : ℤ) * ((d : ℤ) - 2) := by
      rw [← hb_cast]
      exact Int.ofNat_dvd.mpr hb'_dvd_b
    have hdvd16 : (b' : ℤ) ∣ 16 * ((d : ℤ) * ((d : ℤ) - 2)) := dvd_mul_of_dvd_right hdvd1 16
    have hb'Z : 4 * (d : ℤ) - 3 = (b' : ℤ) ^ 2 := by
      have h1 : ((4 * d - 3 : ℕ) : ℤ) = ((b' ^ 2 : ℕ) : ℤ) := congrArg Nat.cast hb'_sq
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_pow] at h1
      simpa using h1
    have hid : (b' : ℤ) * ((b' : ℤ) ^ 3 - 2 * (b' : ℤ)) - 16 * ((d : ℤ) * ((d : ℤ) - 2)) = 15 := by
      linear_combination -((b' : ℤ) ^ 2 + 4 * (d : ℤ) - 5) * hb'Z
    rw [← hid]
    exact dvd_sub (dvd_mul_right (b' : ℤ) _) hdvd16
  have hb'_dvd15 : b' ∣ 15 := Int.ofNat_dvd.mp hb'_dvd_Z
  have hb'2_ge9 : 9 ≤ b' ^ 2 := by omega
  have hb'_ge3 : 3 ≤ b' := by nlinarith
  have hb'_le15 : b' ≤ 15 := Nat.le_of_dvd (by norm_num) hb'_dvd15
  have hb'_cases : b' = 3 ∨ b' = 5 ∨ b' = 15 := by
    rcases hb'_dvd15 with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by nlinarith
    have hq_le : q ≤ 5 := by nlinarith
    have hq_cases : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases hq_cases with rfl | rfl | rfl | rfl | rfl <;> omega
  rcases hb'_cases with hb' | hb' | hb' <;>
  · rw [hb'] at hb'_sq
    omega

section AdjacencyAlgebra

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
@[simp]
lemma onesMatrix_apply (R : Type*) [One R] (u v : V) :
    onesMatrix V R u v = 1 := rfl

omit [DecidableEq V] in
lemma trace_onesMatrix (R : Type*) [AddCommMonoidWithOne R] :
    (onesMatrix V R).trace = (Fintype.card V : R) := by
  simp [Matrix.trace, onesMatrix]

omit [DecidableEq V] in
lemma trace_adjMatrix (R : Type*) [AddCommMonoidWithOne R] :
    (G.adjMatrix R).trace = 0 := by
  simp [Matrix.trace, SimpleGraph.adjMatrix_apply]

/-- Adjacency quadratic equation `A^2 + A = (d - 1) I + J` for a diameter-2 Moore graph. -/
theorem IsMooreGraph.adjMatrix_sq_add_adjMatrix {d : ℕ} (hG : IsMooreGraph G d)
    (R : Type*) [CommRing R] :
    G.adjMatrix R * G.adjMatrix R + G.adjMatrix R =
      ((d : R) - 1) • (1 : Matrix V V R) + onesMatrix V R := by
  ext u v
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
    onesMatrix_apply, SimpleGraph.adjMatrix_apply, smul_eq_mul]
  have hpair : ∀ w : V,
      (if G.Adj u w then (1 : R) else 0) * (if G.Adj w v then (1 : R) else 0) =
      if G.Adj u w ∧ G.Adj v w then 1 else 0 := by
    intro w
    by_cases huw : G.Adj u w <;> by_cases hvw : G.Adj v w
    · have hwv : G.Adj w v := G.adj_symm hvw
      simp [huw, hvw, hwv]
    · have hwv : ¬ G.Adj w v := fun h => hvw (G.adj_symm h)
      simp [huw, hvw, hwv]
    · simp [huw, hvw]
    · simp [huw, hvw]
  simp_rw [hpair, Finset.sum_boole]
  by_cases huv : u = v
  · subst huv
    have hfilt : (Finset.univ.filter fun w : V => G.Adj u w ∧ G.Adj u w) = G.neighborFinset u := by
      ext w
      simp [SimpleGraph.mem_neighborFinset]
    rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree, hG.regular u]
    simp
  · by_cases hadj : G.Adj u v
    · have hemp : (Finset.univ.filter fun w : V => G.Adj u w ∧ G.Adj v w) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w _ ⟨huw, hvw⟩
        exact hG.triangle_free huw (G.adj_symm hvw) hadj
      rw [hemp]
      simp [huv, hadj]
    · obtain ⟨w₀, hw₀, hunique⟩ := hG.unique_common huv hadj
      have hsing : (Finset.univ.filter fun w : V => G.Adj u w ∧ G.Adj v w) = {w₀} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hw => hunique w hw, fun h => h ▸ hw₀⟩
      rw [hsing]
      simp [huv, hadj]

omit [DecidableEq V] in
theorem IsMooreGraph.adjMatrix_mul_onesMatrix {d : ℕ} (hG : IsMooreGraph G d)
    (R : Type*) [CommRing R] :
    G.adjMatrix R * onesMatrix V R = (d : R) • onesMatrix V R := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.smul_apply, onesMatrix_apply, SimpleGraph.adjMatrix_apply,
    mul_one, smul_eq_mul, Finset.sum_boole]
  have hfilt : (Finset.univ.filter fun w : V => G.Adj u w) = G.neighborFinset u := by
    ext w; simp [SimpleGraph.mem_neighborFinset]
  rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree, hG.regular u]

omit [DecidableEq V] in
theorem IsMooreGraph.onesMatrix_mul_adjMatrix {d : ℕ} (hG : IsMooreGraph G d)
    (R : Type*) [CommRing R] :
    onesMatrix V R * G.adjMatrix R = (d : R) • onesMatrix V R := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.smul_apply, onesMatrix_apply, SimpleGraph.adjMatrix_apply,
    one_mul, smul_eq_mul, Finset.sum_boole]
  have hfilt : (Finset.univ.filter fun w : V => G.Adj w v) = G.neighborFinset v := by
    ext w; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
  rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree, hG.regular v, mul_one]

theorem IsMooreGraph.onesMatrix_mul_onesMatrix {d : ℕ} (hG : IsMooreGraph G d)
    (R : Type*) [CommRing R] :
    onesMatrix V R * onesMatrix V R = ((d * d + 1 : ℕ) : R) • onesMatrix V R := by
  ext u v
  simp [Matrix.mul_apply, onesMatrix_apply, hG.card_vertices]

/-- **Hoffman–Singleton Degree Classification**: every diameter-2 Moore graph (`d ≥ 2`)
has degree `d ∈ {2, 3, 7, 57}`. -/
theorem IsMooreGraph.degree_mem {d : ℕ} (hG : IsMooreGraph G d) :
    d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 57 := by
  have hd2 : 2 ≤ d := hG.two_le_deg
  by_cases hd_eq2 : d = 2
  · exact Or.inl hd_eq2
  have hd3 : 3 ≤ d := by omega
  let p : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C ((4 * d - 3 : ℕ) : ℚ)
  have hp_map_deg : (p.map (algebraMap ℚ p.SplittingField)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ p.SplittingField).injective]
    intro hdeg0
    have hc : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_degree_le_zero (le_of_eq hdeg0)
    have h0 := congrArg (Polynomial.eval 0) hc
    have h1 := congrArg (Polynomial.eval 1) hc
    simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at h0 h1
    linarith
  obtain ⟨s, hs⟩ := Polynomial.Splits.exists_eval_eq_zero
    (Polynomial.SplittingField.splits p) hp_map_deg
  rw [Polynomial.eval_map] at hs
  simp only [p, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_natCast, map_natCast] at hs
  have hs_sq : s ^ 2 = ((4 * d - 3 : ℕ) : p.SplittingField) := sub_eq_zero.mp hs
  have h4d3_pos : 0 < 4 * d - 3 := by omega
  have hs_ne : s ≠ 0 := by
    intro hs0
    rw [hs0, zero_pow (by norm_num)] at hs_sq
    exact (Nat.cast_ne_zero.mpr h4d3_pos.ne') hs_sq.symm
  let A : Matrix V V p.SplittingField := G.adjMatrix p.SplittingField
  let J : Matrix V V p.SplittingField := onesMatrix V p.SplittingField
  let nV : p.SplittingField := ((d * d + 1 : ℕ) : p.SplittingField)
  have hnV_ne : nV ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let P0 : Matrix V V p.SplittingField := nV⁻¹ • J
  have hP0_idem : P0 * P0 = P0 := by
    dsimp only [P0, J]
    rw [Matrix.smul_mul, Matrix.mul_smul, hG.onesMatrix_mul_onesMatrix p.SplittingField, smul_smul, smul_smul]
    have h1 : nV⁻¹ * nV⁻¹ * nV = nV⁻¹ := by rw [mul_assoc, inv_mul_cancel₀ hnV_ne, mul_one]
    exact congrArg (· • onesMatrix V p.SplittingField) h1
  have hAP0 : A * P0 = (d : p.SplittingField) • P0 := by
    dsimp only [A, P0, J]
    rw [Matrix.mul_smul, hG.adjMatrix_mul_onesMatrix p.SplittingField, smul_comm]
  have hP0A : P0 * A = (d : p.SplittingField) • P0 := by
    dsimp only [A, P0, J]
    rw [Matrix.smul_mul, hG.onesMatrix_mul_adjMatrix p.SplittingField, smul_comm]
  have hJ_eq : J = nV • P0 := by
    dsimp only [P0]
    rw [smul_smul, mul_inv_cancel₀ hnV_ne, one_smul]
  let Q0 : Matrix V V p.SplittingField := (1 : Matrix V V p.SplittingField) - P0
  have hQ0_idem : Q0 * Q0 = Q0 := by
    dsimp only [Q0]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP0_idem]
    abel
  have hP0Q0 : P0 * Q0 = 0 := by
    dsimp only [Q0]
    rw [Matrix.mul_sub, Matrix.mul_one, hP0_idem, sub_self]
  let B : Matrix V V p.SplittingField := A - (d : p.SplittingField) • P0
  have hBQ0 : B * Q0 = B := by
    dsimp only [B, Q0]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hAP0, Matrix.smul_mul, hP0_idem, sub_self,
      sub_zero]
  have hQ0B : Q0 * B = B := by
    dsimp only [B, Q0]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, hP0A, Matrix.mul_smul, hP0_idem, sub_self,
      sub_zero]
  have hB_quad : B * B + B = ((d : p.SplittingField) - 1) • Q0 := by
    have hAQ0 : A * Q0 = B := by
      dsimp only [Q0, B]
      rw [Matrix.mul_sub, Matrix.mul_one, hAP0]
    have hBB : B * B = (A * A) * Q0 := by
      calc B * B = B * (A * Q0) := by rw [hAQ0]
        _ = (B * A) * Q0 := by rw [Matrix.mul_assoc]
        _ = ((Q0 * A) * A) * Q0 := by
          have : Q0 * A = B := by
            dsimp only [Q0, B]
            rw [Matrix.sub_mul, Matrix.one_mul, hP0A]
          rw [this, Matrix.mul_assoc]
        _ = Q0 * ((A * A) * Q0) := by simp only [Matrix.mul_assoc]
        _ = (A * A) * Q0 := by
          dsimp only [Q0]
          rw [Matrix.sub_mul, Matrix.one_mul]
          have hP0AA : P0 * ((A * A) * (1 - P0)) = 0 := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP0A, Matrix.smul_mul, hP0A,
              Matrix.smul_mul, Matrix.smul_mul, show P0 * (1 - P0) = P0 * Q0 from rfl, hP0Q0,
              smul_zero, smul_zero]
          rw [hP0AA, sub_zero]
    rw [hBB, ← hAQ0, ← Matrix.add_mul, hG.adjMatrix_sq_add_adjMatrix p.SplittingField, Matrix.add_mul,
      Matrix.smul_mul, Matrix.one_mul, show onesMatrix V p.SplittingField = J from rfl, hJ_eq, Matrix.smul_mul,
      hP0Q0, smul_zero, add_zero]
  let S : Matrix V V p.SplittingField := (2 : p.SplittingField) • B + Q0
  have hSQ0 : S * Q0 = S := by
    dsimp only [S]
    rw [Matrix.add_mul, Matrix.smul_mul, hBQ0, hQ0_idem]
  have hQ0S : Q0 * S = S := by
    dsimp only [S]
    rw [Matrix.mul_add, Matrix.mul_smul, hQ0B, hQ0_idem]
  have hS_sq : S * S = (s ^ 2) • Q0 := by
    have h4 : ((4 * d - 3 : ℕ) : p.SplittingField) = 4 * ((d : p.SplittingField) - 1) + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul]
      norm_num
      ring
    rw [hs_sq, h4]
    calc S * S
        = ((2 : p.SplittingField) • B + Q0) * ((2 : p.SplittingField) • B + Q0) := rfl
      _ = (4 : p.SplittingField) • (B * B + B) + Q0 := by
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_smul, hBQ0, hQ0B, hQ0_idem, smul_smul]
        ext u v
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      _ = (4 * ((d : p.SplittingField) - 1) + 1) • Q0 := by
        rw [hB_quad, smul_smul, add_smul, one_smul]
  let E_plus : Matrix V V p.SplittingField := (2 : p.SplittingField)⁻¹ • (Q0 + s⁻¹ • S)
  have hE_idem : E_plus * E_plus = E_plus := by
    dsimp only [E_plus]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hQ0_idem, hQ0S, hSQ0,
      hS_sq, smul_smul, smul_smul]
    have hsinv : s⁻¹ * s⁻¹ * s ^ 2 = 1 := by field_simp [hs_ne]
    rw [hsinv, one_smul]
    ext u v
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  obtain ⟨m, hm_tr⟩ := idempotent_matrix_trace_eq_nat E_plus hE_idem
  have htrP0 : P0.trace = 1 := by
    dsimp only [P0, J]
    rw [Matrix.trace_smul, trace_onesMatrix, hG.card_vertices, smul_eq_mul, inv_mul_cancel₀ hnV_ne]
  have htrQ0 : Q0.trace = (d : p.SplittingField) ^ 2 := by
    dsimp only [Q0]
    rw [Matrix.trace_sub, Matrix.trace_one, hG.card_vertices, htrP0]
    push_cast
    ring
  have htrB : B.trace = -(d : p.SplittingField) := by
    dsimp only [B, A]
    rw [Matrix.trace_sub, trace_adjMatrix, Matrix.trace_smul, htrP0, smul_eq_mul, mul_one, zero_sub]
  have htrS : S.trace = (d : p.SplittingField) * ((d : p.SplittingField) - 2) := by
    dsimp only [S]
    rw [Matrix.trace_add, Matrix.trace_smul, htrB, htrQ0, smul_eq_mul]
    ring
  have htrE : E_plus.trace = (2 : p.SplittingField)⁻¹ * ((d : p.SplittingField) ^ 2 + s⁻¹ * ((d : p.SplittingField) * ((d : p.SplittingField) - 2))) := by
    dsimp only [E_plus]
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, htrQ0, htrS, smul_eq_mul,
      smul_eq_mul]
  rw [htrE] at hm_tr
  have hlinK : (2 * (m : p.SplittingField) - (d : p.SplittingField) ^ 2) * s = (d : p.SplittingField) * ((d : p.SplittingField) - 2) := by
    have h2 : (2 : p.SplittingField) ≠ 0 := two_ne_zero
    have h2inv : (2 : p.SplittingField) * (2 : p.SplittingField)⁻¹ = 1 := mul_inv_cancel₀ h2
    have h2m : (d : p.SplittingField) ^ 2 + s⁻¹ * ((d : p.SplittingField) * ((d : p.SplittingField) - 2)) = 2 * (m : p.SplittingField) := by
      have hmul2 := congrArg (fun z => (2 : p.SplittingField) * z) hm_tr
      rw [← mul_assoc, h2inv, one_mul] at hmul2
      exact hmul2
    have hmul : s⁻¹ * ((d : p.SplittingField) * ((d : p.SplittingField) - 2)) * s = (d : p.SplittingField) * ((d : p.SplittingField) - 2) := by
      field_simp [hs_ne]
    linear_combination (-s) * h2m + hmul
  have hsqK : ((((2 * (m : ℤ) - (d : ℤ) ^ 2) ^ 2 * (4 * (d : ℤ) - 3) : ℤ)) : p.SplittingField) =
      ((((d : ℤ) * ((d : ℤ) - 2)) ^ 2 : ℤ) : p.SplittingField) := by
    have hsq : (2 * (m : p.SplittingField) - (d : p.SplittingField) ^ 2) ^ 2 * s ^ 2 = ((d : p.SplittingField) * ((d : p.SplittingField) - 2)) ^ 2 := by
      rw [← mul_pow, hlinK]
    rw [hs_sq] at hsq
    have h4cast : ((4 * d - 3 : ℕ) : p.SplittingField) = 4 * (d : p.SplittingField) - 3 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul]
      norm_num
    rw [h4cast] at hsq
    push_cast
    exact hsq
  exact Or.inr (degree_mem_of_sq_eq hd3 (Int.cast_injective hsqK))

end AdjacencyAlgebra

/-! ### 3. Degree-57 automorphism matrices, `a1 ≤ 500`, subgroup traces, and power constancy -/

section Degree57Projectors

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Rational permutation matrix of a graph automorphism `g : G ≃g G`. -/
def autMatrix (g : G ≃g G) : Matrix V V ℚ :=
  Matrix.of fun u v => if g v = u then 1 else 0

omit [Fintype V] [DecidableRel G.Adj] in
@[simp]
lemma autMatrix_apply (g : G ≃g G) (u v : V) :
    autMatrix g u v = if g v = u then 1 else 0 := rfl

omit [Fintype V] [DecidableRel G.Adj] in
lemma autMatrix_one : autMatrix (1 : G ≃g G) = (1 : Matrix V V ℚ) := by
  ext u v
  simp [autMatrix, Matrix.one_apply, eq_comm]

omit [DecidableRel G.Adj] in
lemma autMatrix_mul (g h : G ≃g G) :
    autMatrix (g * h) = autMatrix g * autMatrix h := by
  ext u w
  simp only [autMatrix_apply, Matrix.mul_apply, RelIso.mul_apply]
  have hsum : (∑ v : V, (if g v = u then (1 : ℚ) else 0) * (if h w = v then 1 else 0)) =
      if g (h w) = u then 1 else 0 := by
    rw [Finset.sum_eq_single (h w)]
    · simp
    · intro v _ hne
      simp [hne.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  exact hsum.symm

omit [DecidableRel G.Adj] in
lemma autMatrix_pow (g : G ≃g G) : ∀ k : ℕ, autMatrix (g ^ k) = (autMatrix g) ^ k
  | 0 => by rw [pow_zero, pow_zero, autMatrix_one]
  | k + 1 => by rw [pow_succ, pow_succ, autMatrix_mul, autMatrix_pow g k]

lemma autMatrix_comm_adjMatrix (g : G ≃g G) :
    autMatrix g * G.adjMatrix ℚ = G.adjMatrix ℚ * autMatrix g := by
  ext u w
  simp only [Matrix.mul_apply, autMatrix_apply, SimpleGraph.adjMatrix_apply]
  have hL : (∑ v : V, (if g v = u then (1 : ℚ) else 0) * (if G.Adj v w then 1 else 0)) =
      if G.Adj (g.symm u) w then 1 else 0 := by
    rw [Finset.sum_eq_single (g.symm u)]
    · simp
    · intro v _ hne
      have : g v ≠ u := fun h => hne (by rw [← h]; simp)
      simp [this]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have hR : (∑ v : V, (if G.Adj u v then (1 : ℚ) else 0) * (if g w = v then 1 else 0)) =
      if G.Adj u (g w) then 1 else 0 := by
    rw [Finset.sum_eq_single (g w)]
    · simp
    · intro v _ hne
      simp [hne.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hL, hR]
  have hiff : G.Adj (g.symm u) w ↔ G.Adj u (g w) := by
    conv_rhs => rw [← g.apply_symm_apply u]
    exact g.map_rel_iff.symm
  by_cases h : G.Adj (g.symm u) w
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

omit [DecidableRel G.Adj] in
lemma autMatrix_mul_onesMatrix (g : G ≃g G) :
    autMatrix g * onesMatrix V ℚ = onesMatrix V ℚ := by
  ext u w
  simp only [Matrix.mul_apply, autMatrix_apply, onesMatrix_apply, mul_one]
  rw [Finset.sum_eq_single (g.symm u)]
  · simp
  · intro v _ hne
    have : g v ≠ u := fun h => hne (by rw [← h]; simp)
    simp [this]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

omit [DecidableRel G.Adj] in
lemma onesMatrix_mul_autMatrix (g : G ≃g G) :
    onesMatrix V ℚ * autMatrix g = onesMatrix V ℚ := by
  ext u w
  simp only [Matrix.mul_apply, autMatrix_apply, onesMatrix_apply, one_mul]
  rw [Finset.sum_eq_single (g w)]
  · simp
  · intro v _ hne
    simp [hne.symm]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

omit [DecidableRel G.Adj] in
lemma trace_autMatrix (g : G ≃g G) :
    (autMatrix g).trace = (a0 g : ℚ) := by
  simp [Matrix.trace, autMatrix, a0, fixSet, Finset.sum_boole]

lemma trace_autMatrix_mul_adjMatrix (g : G ≃g G) :
    (autMatrix g * G.adjMatrix ℚ).trace = (a1 G g : ℚ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, autMatrix_apply,
    SimpleGraph.adjMatrix_apply]
  have hrow : ∀ u : V,
      (∑ v : V, (if g v = u then (1 : ℚ) else 0) * (if G.Adj v u then 1 else 0)) =
      if G.Adj (g.symm u) u then 1 else 0 := by
    intro u
    rw [Finset.sum_eq_single (g.symm u)]
    · simp
    · intro v _ hne
      have : g v ≠ u := fun h => hne (by rw [← h]; simp)
      simp [this]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  simp_rw [hrow]
  have heq : (∑ u : V, if G.Adj (g.symm u) u then (1 : ℚ) else 0) =
      ∑ w : V, if G.Adj w (g w) then (1 : ℚ) else 0 := by
    refine Fintype.sum_equiv g.toEquiv.symm _ _ fun u => ?_
    change (if G.Adj (g.symm u) u then (1 : ℚ) else 0) =
      if G.Adj (g.symm u) (g (g.symm u)) then 1 else 0
    simp
  rw [heq]
  simp [a1, dispSet, Finset.sum_boole]

/-- Scaled `+7`-eigenspace projector `N_7 = 400 I + 50 A - J` (`N_7^2 = 750 N_7`). -/
def pos7ScaledProjector (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℚ :=
  (400 : ℚ) • (1 : Matrix V V ℚ) + (50 : ℚ) • G.adjMatrix ℚ - onesMatrix V ℚ

/-- Exact idempotent `-8`-eigenspace projector `E_{-8} = (1 / 975) * (455 I - 65 A + J)`. -/
def neg8Projector (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℚ :=
  (975 : ℚ)⁻¹ • ((455 : ℚ) • (1 : Matrix V V ℚ) - (65 : ℚ) • G.adjMatrix ℚ + onesMatrix V ℚ)

theorem IsMooreGraph.pos7ScaledProjector_sq (hG : IsMooreGraph G 57) :
    pos7ScaledProjector G * pos7ScaledProjector G = (750 : ℚ) • pos7ScaledProjector G := by
  have hA2 : G.adjMatrix ℚ * G.adjMatrix ℚ =
      (56 : ℚ) • (1 : Matrix V V ℚ) + onesMatrix V ℚ - G.adjMatrix ℚ := by
    have := hG.adjMatrix_sq_add_adjMatrix ℚ
    norm_num at this
    exact eq_sub_of_add_eq this
  have hAJ := hG.adjMatrix_mul_onesMatrix ℚ
  have hJA := hG.onesMatrix_mul_adjMatrix ℚ
  have hJJ := hG.onesMatrix_mul_onesMatrix ℚ
  norm_num at hAJ hJA hJJ
  dsimp only [pos7ScaledProjector]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hA2, hAJ, hJA, hJJ, smul_smul, smul_sub,
    smul_add]
  ext u v
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

omit [Fintype V] in
theorem pos7ScaledProjector_symm (u v : V) :
    pos7ScaledProjector G u v = pos7ScaledProjector G v u := by
  simp only [pos7ScaledProjector, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, SimpleGraph.adjMatrix_apply, onesMatrix_apply, eq_comm, G.adj_comm]

theorem IsMooreGraph.neg8Projector_idem (hG : IsMooreGraph G 57) :
    neg8Projector G * neg8Projector G = neg8Projector G := by
  have hA2 : G.adjMatrix ℚ * G.adjMatrix ℚ =
      (56 : ℚ) • (1 : Matrix V V ℚ) + onesMatrix V ℚ - G.adjMatrix ℚ := by
    have := hG.adjMatrix_sq_add_adjMatrix ℚ
    norm_num at this
    exact eq_sub_of_add_eq this
  have hAJ := hG.adjMatrix_mul_onesMatrix ℚ
  have hJA := hG.onesMatrix_mul_adjMatrix ℚ
  have hJJ := hG.onesMatrix_mul_onesMatrix ℚ
  norm_num at hAJ hJA hJJ
  dsimp only [neg8Projector]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub,
    Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hA2, hAJ, hJA, hJJ, smul_smul, smul_sub,
    smul_add]
  ext u v
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem autMatrix_comm_neg8Projector (g : G ≃g G) :
    autMatrix g * neg8Projector G = neg8Projector G * autMatrix g := by
  dsimp only [neg8Projector]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, autMatrix_comm_adjMatrix, autMatrix_mul_onesMatrix,
    onesMatrix_mul_autMatrix]

theorem IsMooreGraph.trace_autMatrix_mul_neg8Projector (hG : IsMooreGraph G 57) (g : G ≃g G) :
    (autMatrix g * neg8Projector G).trace =
      (7 * (a0 g : ℚ) - (a1 G g : ℚ) + 50) / 15 := by
  dsimp only [neg8Projector]
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_one, autMatrix_mul_onesMatrix, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, trace_autMatrix,
    trace_autMatrix_mul_adjMatrix, trace_onesMatrix, hG.card_vertices_57]
  simp only [smul_eq_mul, Nat.cast_ofNat]
  ring

/-- **Unconditional PSD Displacement Bound (`a_1(g) ≤ 500`)**: for every automorphism `g`
of a degree-57 Moore graph `G`, `a1 G g ≤ 500`. -/
theorem IsMooreGraph.a1_le_500 (hG : IsMooreGraph G 57) (g : G ≃g G) :
    a1 G g ≤ 500 := by
  let S : Finset V := dispSet G g 1
  have hdegS : ∀ u ∈ S, ((S.filter fun v => G.Adj u v).card : ℕ) ≤ 2 := by
    intro u hu
    have hu_adj : G.Adj u (g u) := by
      have := (Finset.mem_filter.mp hu).2
      simpa using this
    have hsub : (S.filter fun v => G.Adj u v) ⊆ ({g u, g.symm u} : Finset V) := by
      intro v hv
      rw [Finset.mem_filter] at hv
      rcases hv with ⟨hvS, huv⟩
      have hv_adj : G.Adj v (g v) := by
        have := (Finset.mem_filter.mp hvS).2
        simpa using this
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hne1, hne2⟩
      have hugv : u ≠ g v := by
        intro heq
        apply hne2
        rw [heq]
        simp
      have hgugv : G.Adj (g v) (g u) := G.adj_symm (g.map_rel_iff.mpr huv)
      exact hG.no_four_cycle hugv hne1 huv (G.adj_symm hv_adj) hu_adj hgugv
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  let x : V → ℚ := fun u => if u ∈ S then 1 else 0
  let y : V → ℚ := fun w => ∑ u : V, pos7ScaledProjector G w u * x u
  have hy_nonneg : (0 : ℚ) ≤ ∑ w : V, (y w) ^ 2 :=
    Finset.sum_nonneg fun w _ => sq_nonneg (y w)
  have hy_quad : (∑ w : V, (y w) ^ 2) =
      (750 : ℚ) * ∑ u : V, ∑ v : V, pos7ScaledProjector G u v * x u * x v := by
    have h1 : ∀ w : V, (y w) ^ 2 =
        ∑ u : V, ∑ v : V, pos7ScaledProjector G u w * pos7ScaledProjector G w v * x u * x v := by
      intro w
      dsimp only [y]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [pos7ScaledProjector_symm (G := G) w u]
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hswap : (∑ u : V, ∑ w : V, ∑ v : V,
        pos7ScaledProjector G u w * pos7ScaledProjector G w v * x u * x v) =
        ∑ u : V, ∑ v : V,
          (∑ w : V, pos7ScaledProjector G u w * pos7ScaledProjector G w v) * x u * x v := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp_rw [← Finset.sum_mul]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hmul : (∑ w : V, pos7ScaledProjector G u w * pos7ScaledProjector G w v) =
        (pos7ScaledProjector G * pos7ScaledProjector G) u v := by
      rw [Matrix.mul_apply]
    rw [hmul, hG.pos7ScaledProjector_sq, Matrix.smul_apply, smul_eq_mul]
    ring
  have hquad_nonneg : (0 : ℚ) ≤ ∑ u : V, ∑ v : V, pos7ScaledProjector G u v * x u * x v := by
    nlinarith [hy_nonneg, hy_quad]
  have hsumI : (∑ u : V, ∑ v : V, (1 : Matrix V V ℚ) u v * x u * x v) = (S.card : ℚ) := by
    have hrow : ∀ u : V, (∑ v : V, (1 : Matrix V V ℚ) u v * x u * x v) = x u := by
      intro u
      rw [Finset.sum_eq_single u]
      · by_cases hu : u ∈ S <;> simp [x, hu]
      · intro v _ hne
        simp [hne.symm]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    simp_rw [hrow]
    simp [x]
  have hsumJ : (∑ u : V, ∑ v : V, onesMatrix V ℚ u v * x u * x v) = (S.card : ℚ) ^ 2 := by
    have h1 : (∑ u : V, x u) = (S.card : ℚ) := by simp [x]
    calc (∑ u : V, ∑ v : V, onesMatrix V ℚ u v * x u * x v)
        = (∑ u : V, x u) * (∑ v : V, x v) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp
      _ = (S.card : ℚ) ^ 2 := by rw [h1, sq]
  have hsumA_le : (∑ u : V, ∑ v : V, G.adjMatrix ℚ u v * x u * x v) ≤ 2 * (S.card : ℚ) := by
    have hrow : ∀ u : V, (∑ v : V, G.adjMatrix ℚ u v * x u * x v) =
        if u ∈ S then ((S.filter fun v => G.Adj u v).card : ℚ) else 0 := by
      intro u
      by_cases hu : u ∈ S
      · have hterm : ∀ v : V, G.adjMatrix ℚ u v * x u * x v =
            if v ∈ S ∧ G.Adj u v then (1 : ℚ) else 0 := by
          intro v
          by_cases hv : v ∈ S <;> by_cases hadj : G.Adj u v <;>
            simp [x, hu, hv, hadj, SimpleGraph.adjMatrix_apply]
        simp_rw [hterm, Finset.sum_boole, ← Finset.filter_filter]
        have hS_eq : (Finset.univ.filter fun v : V => v ∈ S) = S := by
          ext v; simp
        rw [hS_eq]
        simp only [hu, ↓reduceIte]
      · have h0 : ∀ v : V, G.adjMatrix ℚ u v * x u * x v = 0 := fun v => by simp [x, hu]
        rw [Finset.sum_eq_zero fun v _ => h0 v]
        simp only [hu, ↓reduceIte]
    simp_rw [hrow, ← Finset.sum_filter]
    have hS_eq : (Finset.univ.filter fun u : V => u ∈ S) = S := by ext u; simp
    rw [hS_eq]
    calc (∑ u ∈ S, ((S.filter fun v => G.Adj u v).card : ℚ))
        ≤ ∑ _u ∈ S, (2 : ℚ) := Finset.sum_le_sum fun u hu => by exact_mod_cast hdegS u hu
      _ = 2 * (S.card : ℚ) := by simp [mul_comm]
  have hexpand : (∑ u : V, ∑ v : V, pos7ScaledProjector G u v * x u * x v) =
      400 * (∑ u : V, ∑ v : V, (1 : Matrix V V ℚ) u v * x u * x v) +
      50 * (∑ u : V, ∑ v : V, G.adjMatrix ℚ u v * x u * x v) -
      (∑ u : V, ∑ v : V, onesMatrix V ℚ u v * x u * x v) := by
    simp_rw [pos7ScaledProjector, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    have hlin : ∀ u v : V,
        (400 * (1 : Matrix V V ℚ) u v + 50 * G.adjMatrix ℚ u v - onesMatrix V ℚ u v) * x u * x v =
        400 * ((1 : Matrix V V ℚ) u v * x u * x v) +
          50 * (G.adjMatrix ℚ u v * x u * x v) -
          (onesMatrix V ℚ u v * x u * x v) := fun _ _ => by ring
    simp_rw [hlin, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexpand, hsumI, hsumJ] at hquad_nonneg
  have hpoly : (0 : ℚ) ≤ 500 * (S.card : ℚ) - (S.card : ℚ) ^ 2 := by
    linarith [hquad_nonneg, hsumA_le]
  have hleQ : (S.card : ℚ) ≤ 500 := by
    by_contra hgt
    push Not at hgt
    have hpos : (0 : ℚ) < (S.card : ℚ) := by linarith
    nlinarith
  exact_mod_cast hleQ

/-- **Subgroup `-8`-Eigenspace Idempotent Trace Integrality**: for any finite group `H` acting
on `IsMooreGraph G 57` via `ψ : H →* (G ≃g G)`, the `-8`-character sum equals `15 * |H| * m`
for a natural number `m` (the multiplicity of the trivial `H`-representation in `V_{-8}`). -/
theorem IsMooreGraph.subgroup_neg8_trace_eq_nat (hG : IsMooreGraph G 57)
    {H : Type*} [Group H] [Fintype H] (ψ : H →* (G ≃g G)) :
    ∃ m : ℕ, (∑ h : H, (7 * (a0 (ψ h) : ℤ) - (a1 G (ψ h) : ℤ) + 50)) =
      15 * (Fintype.card H : ℤ) * (m : ℤ) := by
  have hH_pos : 0 < Fintype.card H := Fintype.card_pos
  have hHQ : (Fintype.card H : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hH_pos.ne'
  let P_H : Matrix V V ℚ :=
    (Fintype.card H : ℚ)⁻¹ • ∑ h : H, autMatrix (ψ h) * neg8Projector G
  have hP_idem : P_H * P_H = P_H := by
    dsimp only [P_H]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sum_mul]
    have hterm : ∀ h₁ h₂ : H,
        (autMatrix (ψ h₁) * neg8Projector G) * (autMatrix (ψ h₂) * neg8Projector G) =
          autMatrix (ψ (h₁ * h₂)) * neg8Projector G := by
      intro h₁ h₂
      calc (autMatrix (ψ h₁) * neg8Projector G) * (autMatrix (ψ h₂) * neg8Projector G)
          = autMatrix (ψ h₁) * (neg8Projector G * autMatrix (ψ h₂)) * neg8Projector G := by
            simp only [Matrix.mul_assoc]
        _ = autMatrix (ψ h₁) * (autMatrix (ψ h₂) * neg8Projector G) * neg8Projector G := by
          rw [← autMatrix_comm_neg8Projector]
        _ = (autMatrix (ψ h₁) * autMatrix (ψ h₂)) * (neg8Projector G * neg8Projector G) := by
          simp only [Matrix.mul_assoc]
        _ = autMatrix (ψ (h₁ * h₂)) * neg8Projector G := by
          rw [← autMatrix_mul, ← ψ.map_mul, hG.neg8Projector_idem]
    simp_rw [Matrix.mul_sum, hterm]
    have hshift : ∀ h₁ : H, (∑ h₂ : H, autMatrix (ψ (h₁ * h₂)) * neg8Projector G) =
        ∑ r : H, autMatrix (ψ r) * neg8Projector G := fun h₁ =>
      Fintype.sum_equiv (Equiv.mulLeft h₁) _ _ fun _ => rfl
    simp_rw [hshift, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    have hinv : (Fintype.card H : ℚ)⁻¹ * (Fintype.card H : ℚ)⁻¹ * (Fintype.card H : ℚ) =
        (Fintype.card H : ℚ)⁻¹ := by field_simp [hHQ]
    rw [hinv]
  obtain ⟨m, hm⟩ := idempotent_matrix_trace_eq_nat P_H hP_idem
  refine ⟨m, ?_⟩
  dsimp only [P_H] at hm
  rw [Matrix.trace_smul, Matrix.trace_sum] at hm
  simp_rw [hG.trace_autMatrix_mul_neg8Projector] at hm
  simp only [smul_eq_mul] at hm
  have hclear : (∑ x : H, (7 * (a0 (ψ x) : ℚ) - (a1 G (ψ x) : ℚ) + 50)) =
      15 * (Fintype.card H : ℚ) * (m : ℚ) := by
    have hdiv : (∑ x : H, (7 * (a0 (ψ x) : ℚ) - (a1 G (ψ x) : ℚ) + 50) / 15) =
        (∑ x : H, (7 * (a0 (ψ x) : ℚ) - (a1 G (ψ x) : ℚ) + 50)) / 15 := by
      rw [Finset.sum_div]
    rw [hdiv] at hm
    have := congrArg (fun z => 15 * (Fintype.card H : ℚ) * z) hm
    field_simp [hHQ] at this
    linarith
  exact_mod_cast hclear

/-- **Rational-Class Constancy of `a_0` and `a_1`**: if `g : G ≃g G` on `IsMooreGraph G 57`
satisfies `g ^ m = 1` (`0 < m`) and `Nat.Coprime t m`, then `a0 (g ^ t) = a0 g` and
`a1 G (g ^ t) = a1 G g`. -/
theorem IsMooreGraph.a0_a1_pow_coprime (hG : IsMooreGraph G 57) (g : G ≃g G)
    {m t : ℕ} (hm : 0 < m) (hgm : g ^ m = 1) (htm : Nat.Coprime t m) :
    a0 (g ^ t) = a0 g ∧ a1 G (g ^ t) = a1 G g := by
  have hpow_fix : ∀ (f : G ≃g G) (v : V), f v = v → ∀ k : ℕ, (f ^ k) v = v := by
    intro f v hv k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', RelIso.mul_apply, ih, hv]
  have ha0 : a0 (g ^ t) = a0 g := by
    dsimp only [a0]
    congr 1
    ext v
    simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun hv => hpow_fix g v hv t⟩
    intro hgt
    by_cases hm1 : m = 1
    · subst hm1
      rw [pow_one] at hgm
      simp [hgm]
    · have hbez : ∃ s u : ℕ, t * s = m * u + 1 := by
        have hmod : (t * (ZMod.inv m t).val) % m = 1 % m := by
          have h1 : ((t : ZMod m) * ZMod.inv m t) = 1 := ZMod.coe_mul_inv_eq_one t htm
          have h2 := congrArg ZMod.val h1
          have : Fact (1 < m) := ⟨by omega⟩
          rw [ZMod.val_mul, ZMod.val_one] at h2
          have hm_mod : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
          rw [hm_mod]
          simpa [ZMod.val_natCast] using h2
        refine ⟨(ZMod.inv m t).val, (t * (ZMod.inv m t).val) / m, ?_⟩
        have hdiv := Nat.div_add_mod (t * (ZMod.inv m t).val) m
        have hm_mod : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
        omega
      rcases hbez with ⟨s, u, hsu⟩
      have h1 : ((g ^ t) ^ s) v = v := hpow_fix (g ^ t) v hgt s
      rw [← pow_mul, hsu, pow_add, pow_mul, hgm, one_pow, pow_one, one_mul] at h1
      exact h1
  refine ⟨ha0, ?_⟩
  by_cases ht0 : t = 0
  · subst ht0
    have hm1 : m = 1 := (Nat.coprime_zero_left m).mp htm
    subst hm1
    rw [pow_one] at hgm
    simp [hgm]
  · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
    let U : Matrix V V ℚ := autMatrix g * neg8Projector G + (1 - neg8Projector G)
    have hE_idem : neg8Projector G * neg8Projector G = neg8Projector G := hG.neg8Projector_idem
    have hE1 : neg8Projector G * (1 - neg8Projector G) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, hE_idem, sub_self]
    have h1E : (1 - neg8Projector G) * neg8Projector G = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, hE_idem, sub_self]
    have h1E_idem : (1 - neg8Projector G) * (1 - neg8Projector G) = 1 - neg8Projector G := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hE_idem]
      abel
    have hU_pow : ∀ k : ℕ, 0 < k →
        U ^ k = autMatrix (g ^ k) * neg8Projector G + (1 - neg8Projector G) := by
      intro k hk
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      induction k' with
      | zero => simp [U]
      | succ k' ih =>
        rw [pow_succ, ih (Nat.succ_pos k')]
        dsimp only [U]
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
        have h1 : (autMatrix (g ^ (k' + 1)) * neg8Projector G) *
            (autMatrix g * neg8Projector G) =
            autMatrix (g ^ (k' + 1 + 1)) * neg8Projector G := by
          calc (autMatrix (g ^ (k' + 1)) * neg8Projector G) * (autMatrix g * neg8Projector G)
              = autMatrix (g ^ (k' + 1)) * (neg8Projector G * autMatrix g) * neg8Projector G := by
                simp only [Matrix.mul_assoc]
            _ = autMatrix (g ^ (k' + 1)) * (autMatrix g * neg8Projector G) * neg8Projector G := by
              rw [← autMatrix_comm_neg8Projector]
            _ = (autMatrix (g ^ (k' + 1)) * autMatrix g) *
                (neg8Projector G * neg8Projector G) := by
              simp only [Matrix.mul_assoc]
            _ = autMatrix (g ^ (k' + 1 + 1)) * neg8Projector G := by
              rw [← autMatrix_mul, ← pow_succ, hE_idem]
        have h2 : (autMatrix (g ^ (k' + 1)) * neg8Projector G) * (1 - neg8Projector G) = 0 := by
          rw [Matrix.mul_assoc, hE1, Matrix.mul_zero]
        have h3 : (1 - neg8Projector G) * (autMatrix g * neg8Projector G) = 0 := by
          rw [autMatrix_comm_neg8Projector, ← Matrix.mul_assoc, h1E, Matrix.zero_mul]
        rw [h1, h2, h3, h1E_idem, add_zero, zero_add]
    have hUm : U ^ m = 1 := by
      rw [hU_pow m hm, hgm, autMatrix_one, Matrix.one_mul, add_sub_cancel]
    have htr_eq := trace_pow_coprime_of_pow_eq_one U hm hUm htm
    rw [hU_pow t ht_pos] at htr_eq
    dsimp only [U] at htr_eq
    rw [Matrix.trace_add, Matrix.trace_add] at htr_eq
    have htrE : (autMatrix (g ^ t) * neg8Projector G).trace =
        (autMatrix g * neg8Projector G).trace := by
      linarith
    rw [hG.trace_autMatrix_mul_neg8Projector, hG.trace_autMatrix_mul_neg8Projector, ha0] at htrE
    have ha1Q : (a1 G (g ^ t) : ℚ) = (a1 G g : ℚ) := by linarith
    exact_mod_cast ha1Q

end Degree57Projectors

end TruthMines.Results.MooreGraphDegree57
