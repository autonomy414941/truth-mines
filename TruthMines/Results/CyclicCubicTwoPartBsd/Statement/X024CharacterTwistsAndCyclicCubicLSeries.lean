module


public import TruthMines.Results.CyclicCubicTwoPartBsd.Statement.X024ModularFormAndPeriod
public import TruthMines.Results.CyclicCubicTwoPartBsd.Statement.Defs
public import TruthMines.Results.CyclicCubicTwoPartBsd.Statement.CyclicCubicStructureAndClassOne
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.HasseWeilLSeries
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import TruthMines.Core.NumberTheory.Arith.Place.Below
public import TruthMines.Core.NumberTheory.Arith.Place.LocalGlobal
public import TruthMines.Core.NumberTheory.Arith.Place.QBot
public import Mathlib.NumberTheory.ModularForms.NormTrace
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Character Twists of `f₂₄`, Sign-Free Vandermonde Cubic Trace, and `CyclicCubicField p` Artin `L`-Factorizations

Constructs the `Γ₁(24 r²)` additive-shift and Dirichlet-character-twisted weight-`2` cusp forms attached
to `x024CuspForm ∈ S₂(Γ₀(24))`, evaluates the prime quadratic, prime cubic, and composite sextic Gauss
sums (including `gaussSum (quadTwistChar q) ZMod.stdAddChar = √q` for `q ∈ {5, 29, 53, 101}`), proves
the characteristic-odd sign-free Vandermonde cubic extension trace identity `a_E = a_F³ - 3 ℓ a_F`, and
establishes the complete `ArithmeticFunction` Euler-product / Dirichlet-convolution and `LSeries`
factorizations for `x024Twist q`, `x024Curve.baseChange (CyclicCubicField p)`, and
`(x024Twist q).baseChange (CyclicCubicField p)` together with their entire Hasse–Weil `L`-continuations
and central `s = 1` real-part period-sum formulas.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex Filter Function MeasureTheory Set Polynomial WeierstrassCurve NumberField
open UpperHalfPlane hiding I
open scoped Real Topology MatrixGroups CongruenceSubgroup ModularForm Pointwise

namespace TruthMines.CyclicCubicTwoPartBsd

/-! ## Section 1: `Γ₁(24 r²)` Additive-Shift Cusp Forms `shiftX024CuspForm` and Shifted Periods `phiCusp` -/

section ShiftCuspFormsAndPeriods

instance instHasDetOneGamma1GL (N : ℕ) : Subgroup.HasDetOne (gamma1GL N) where
  det_eq {g} hg := by
    rcases hg with ⟨γ, _, rfl⟩
    simp

/-- Upper-triangular shift matrix `!![1, b / r; 0, 1] ∈ GL₂(ℝ)` with determinant `1`. -/
def shiftGL (b : ℤ) (r : ℕ) : GL (Fin 2) ℝ where
  val := !![(1 : ℝ), (b : ℝ) / (r : ℝ); (0 : ℝ), (1 : ℝ)]
  inv := !![(1 : ℝ), -((b : ℝ) / (r : ℝ)); (0 : ℝ), (1 : ℝ)]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem shiftGL_inv (b : ℤ) (r : ℕ) : (shiftGL b r)⁻¹ = shiftGL (-b) r := by
  ext i j
  change (shiftGL b r).inv i j = (shiftGL (-b) r).val i j
  fin_cases i <;> fin_cases j <;> simp [shiftGL, neg_div]

/-- Level compatibility `Γ₁(24 r²) ≤ (shiftGL b r)⁻¹ • Γ₀(24)` inside `GL₂(ℝ)` for `0 < r`. -/
theorem gamma1GL_le_conj_shiftGL (b : ℤ) {r : ℕ} (hr : 0 < r) :
    gamma1GL (24 * r ^ 2) ≤ ConjAct.toConjAct (shiftGL b r)⁻¹ • gamma0GL 24 := by
  rintro g ⟨γ, hγ, rfl⟩
  rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, ConjAct.toConjAct_smul]
  have hγ' : γ ∈ CongruenceSubgroup.Gamma1 (24 * r ^ 2) := hγ
  rw [CongruenceSubgroup.Gamma1_mem] at hγ'
  rcases hγ' with ⟨hA1, hD1, hC0⟩
  let A : ℤ := γ 0 0
  let B : ℤ := γ 0 1
  let C : ℤ := γ 1 0
  let D : ℤ := γ 1 1
  have hC_dvd : ((24 * r ^ 2 : ℕ) : ℤ) ∣ C := by
    rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  obtain ⟨k, hk⟩ := hC_dvd
  have hDA_zmod : ((D - A : ℤ) : ZMod (24 * r ^ 2)) = 0 := by
    push_cast
    rw [hD1, hA1, sub_self]
  have hDA_dvd_full : ((24 * r ^ 2 : ℕ) : ℤ) ∣ (D - A) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hDA_zmod
  have hr_dvd_full : (r : ℤ) ∣ ((24 * r ^ 2 : ℕ) : ℤ) :=
    ⟨24 * (r : ℤ), by push_cast; ring⟩
  obtain ⟨m, hm⟩ := dvd_trans hr_dvd_full hDA_dvd_full
  have hdetγ : A * D - B * C = 1 := by
    have hd := γ.prop
    rw [Matrix.det_fin_two] at hd
    exact hd
  let M' : Matrix (Fin 2) (Fin 2) ℤ :=
    !![A + 24 * b * (r : ℤ) * k, B + b * m - 24 * b ^ 2 * k;
       C, D - 24 * b * (r : ℤ) * k]
  have hdet' : M'.det = 1 := by
    dsimp [M']
    rw [Matrix.det_fin_two]
    have hC_eq : C = 24 * (r : ℤ) ^ 2 * k := by push_cast at hk; linarith
    have hD_eq : D = A + (r : ℤ) * m := by linarith
    calc (A + 24 * b * (r : ℤ) * k) * (D - 24 * b * (r : ℤ) * k) -
          (B + b * m - 24 * b ^ 2 * k) * C
        = (A * D - B * C) + 24 * b * (r : ℤ) * k * (D - A - (r : ℤ) * m) -
            b * k * (24 * b * (C - 24 * (r : ℤ) ^ 2 * k)) := by
              rw [hC_eq, hD_eq]; ring
      _ = 1 := by
          rw [hdetγ]
          have h1 : D - A - (r : ℤ) * m = 0 := by linarith
          have h2 : C - 24 * (r : ℤ) ^ 2 * k = 0 := by linarith
          rw [h1, h2]; ring
  let γ' : SL(2, ℤ) := ⟨M', hdet'⟩
  have hγ'_mem : γ' ∈ CongruenceSubgroup.Gamma0 24 := by
    rw [CongruenceSubgroup.Gamma0_mem]
    change (C : ZMod 24) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨(r : ℤ) ^ 2 * k, ?_⟩
    push_cast at hk ⊢
    linarith
  refine ⟨γ', hγ'_mem, ?_⟩
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hC_real : (C : ℝ) = 24 * (r : ℝ) ^ 2 * (k : ℝ) := by
    have : C = 24 * (r : ℤ) ^ 2 * k := by push_cast at hk; linarith
    exact_mod_cast this
  have hDA_real : (D : ℝ) - (A : ℝ) = (r : ℝ) * (m : ℝ) := by
    exact_mod_cast hm
  have hmapGL : ∀ (g₀ : SL(2, ℤ)) (i₀ j₀ : Fin 2),
      (Matrix.SpecialLinearGroup.mapGL ℝ g₀).val i₀ j₀ = (g₀ i₀ j₀ : ℝ) :=
    fun _ _ _ ↦ rfl
  ext i j
  change (Matrix.SpecialLinearGroup.mapGL ℝ γ').val i j =
    (shiftGL b r * Matrix.SpecialLinearGroup.mapGL ℝ γ * (shiftGL b r)⁻¹).val i j
  rw [shiftGL_inv, hmapGL]
  fin_cases i <;> fin_cases j
  · change ((A + 24 * b * (r : ℤ) * k : ℤ) : ℝ) = _
    simp only [Units.val_mul, shiftGL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hmapGL]
    change ((A + 24 * b * (r : ℤ) * k : ℤ) : ℝ) =
      ((1 : ℝ) * (A : ℝ) + ((b : ℝ) / (r : ℝ)) * (C : ℝ)) * 1 +
      ((1 : ℝ) * (B : ℝ) + ((b : ℝ) / (r : ℝ)) * (D : ℝ)) * 0
    push_cast
    rw [hC_real]
    field_simp [hr_ne]
    ring
  · change ((B + b * m - 24 * b ^ 2 * k : ℤ) : ℝ) = _
    simp only [Units.val_mul, shiftGL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hmapGL]
    change ((B + b * m - 24 * b ^ 2 * k : ℤ) : ℝ) =
      ((1 : ℝ) * (A : ℝ) + ((b : ℝ) / (r : ℝ)) * (C : ℝ)) * (((-b : ℤ) : ℝ) / (r : ℝ)) +
      ((1 : ℝ) * (B : ℝ) + ((b : ℝ) / (r : ℝ)) * (D : ℝ)) * 1
    push_cast
    rw [hC_real]
    field_simp [hr_ne]
    linear_combination -(b : ℝ) * hDA_real
  · change (C : ℝ) = _
    simp only [Units.val_mul, shiftGL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hmapGL]
    change (C : ℝ) = ((0 : ℝ) * (A : ℝ) + (1 : ℝ) * (C : ℝ)) * 1 +
      ((0 : ℝ) * (B : ℝ) + (1 : ℝ) * (D : ℝ)) * 0
    ring
  · change ((D - 24 * b * (r : ℤ) * k : ℤ) : ℝ) = _
    simp only [Units.val_mul, shiftGL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hmapGL]
    change ((D - 24 * b * (r : ℤ) * k : ℤ) : ℝ) =
      ((0 : ℝ) * (A : ℝ) + (1 : ℝ) * (C : ℝ)) * (((-b : ℤ) : ℝ) / (r : ℝ)) +
      ((0 : ℝ) * (B : ℝ) + (1 : ℝ) * (D : ℝ)) * 1
    push_cast
    rw [hC_real]
    field_simp [hr_ne]
    ring

/-- The additive-shift cusp form `τ ↦ x024CuspForm (τ + b / r)` in `S₂(Γ₁(24 r²))`. -/
def shiftX024CuspForm (b : ℤ) (r : ℕ) (hr : 0 < r) :
    CuspForm (gamma1GL (24 * r ^ 2)) 2 :=
  CuspForm.restrict (gamma1GL_le_conj_shiftGL b hr) (CuspForm.translate x024CuspForm (shiftGL b r))

end ShiftCuspFormsAndPeriods

/-! ## Section 2: Prime Quadratic, Prime Cubic, and Composite Sextic Gauss Sums and Twisted Cusp Forms -/

section CharacterTwistsAndGaussSums

/-- Complex-valued quadratic Legendre character `χ_q : MulChar (ZMod q) ℂ`. -/
def quadTwistChar (q : ℕ) [Fact q.Prime] : MulChar (ZMod q) ℂ :=
  (quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)

/-! ### Alternating Taylor Bounds on `Real.cos` and `+√q` Gauss-Sum Evaluation for `q ∈ {5, 29, 53, 101}` -/

/-! ### Prime-Conductor Cubic Character `cubicTwistChar p : MulChar (ZMod p) ℂ` (`p % 3 = 1`) -/

/-- Canonical primitive cube root of unity `ω = exp(2πi / 3) ∈ ℂ`. -/
def cubicOmega : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)

theorem cubicOmega_cubed : cubicOmega ^ 3 = 1 := by
  unfold cubicOmega
  rw [← Complex.exp_nat_mul]
  have harg : ((3 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / 3) =
      2 * (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_two_pi_mul_I]

theorem cubicOmega_pow_mod_three (k : ℕ) :
    cubicOmega ^ k = cubicOmega ^ (k % 3) := by
  conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, cubicOmega_cubed, one_pow, one_mul]

/-- Unique discrete logarithm `dlog_g(u) ∈ {0, 1, 2}` modulo `3` with respect to
`zmodPrimitiveRoot p` on `(ZMod p)ˣ` (`p % 3 = 1`), characterized by
`u ∈ cubicCosetFinset p i`. -/
def cubicCosetIndex (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) (u : (ZMod p)ˣ) : Fin 3 :=
  (existsUnique_mem_cubicCosetFinset p hp3 u).choose

theorem mem_cubicCosetFinset_cubicCosetIndex (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    (u : (ZMod p)ˣ) :
    u ∈ cubicCosetFinset p (cubicCosetIndex p hp3 u) :=
  (existsUnique_mem_cubicCosetFinset p hp3 u).choose_spec.1

theorem cubicCosetIndex_eq_iff (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    (u : (ZMod p)ˣ) (i : Fin 3) :
    cubicCosetIndex p hp3 u = i ↔ u ∈ cubicCosetFinset p i := by
  refine ⟨fun h ↦ h ▸ mem_cubicCosetFinset_cubicCosetIndex p hp3 u, fun hi ↦ ?_⟩
  exact ((existsUnique_mem_cubicCosetFinset p hp3 u).choose_spec.2 i hi).symm

theorem cubicCosetIndex_one (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    cubicCosetIndex p hp3 1 = 0 := by
  rw [cubicCosetIndex_eq_iff, mem_cubicCosetFinset_iff]
  simp

theorem cubicCosetIndex_mul (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    (u v : (ZMod p)ˣ) :
    cubicCosetIndex p hp3 (u * v) =
      cubicCosetIndex p hp3 u + cubicCosetIndex p hp3 v := by
  rw [cubicCosetIndex_eq_iff]
  have hu := mem_cubicCosetFinset_cubicCosetIndex p hp3 u
  have hv := mem_cubicCosetFinset_cubicCosetIndex p hp3 v
  have hfin : (cubicCosetIndex p hp3 u + cubicCosetIndex p hp3 v : Fin 3) =
      ⟨(((cubicCosetIndex p hp3 v : ℕ) + (cubicCosetIndex p hp3 u : ℕ)) % 3),
        Nat.mod_lt _ (by decide)⟩ := by
    ext
    simp [Fin.val_add, Nat.add_comm]
  rw [hfin]
  exact (mul_mem_cubicCosetFinset_iff p hu v).mpr hv

/-- Canonical order-`3` Dirichlet character `χ_p : MulChar (ZMod p) ℂ` (`p` prime, `p % 3 = 1`)
cutting out `CyclicCubicField p ⊂ CyclotomicField p ℚ`. -/
def cubicTwistChar (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    MulChar (ZMod p) ℂ :=
  MulChar.ofUnitHom
    { toFun := fun u ↦
        ⟨cubicOmega ^ (cubicCosetIndex p hp3 u).val,
         cubicOmega ^ (3 - (cubicCosetIndex p hp3 u).val),
         by rw [← pow_add, Nat.add_sub_of_le (Fin.is_lt _).le, cubicOmega_cubed],
         by rw [← pow_add, Nat.sub_add_cancel (Fin.is_lt _).le, cubicOmega_cubed]⟩
      map_one' := by
        ext; dsimp; rw [cubicCosetIndex_one]; simp
      map_mul' := fun u v ↦ by
        ext; dsimp
        rw [cubicCosetIndex_mul, ← pow_add, Fin.val_add_eq_ite]
        split_ifs with hlt
        · rw [cubicOmega_pow_mod_three ((cubicCosetIndex p hp3 u).val + (cubicCosetIndex p hp3 v).val),
            cubicOmega_pow_mod_three ((cubicCosetIndex p hp3 u).val + (cubicCosetIndex p hp3 v).val - 3)]
          congr 1
          omega
        · rfl }

/-! ### Prime-Character and Composite-Sextic Twisted Cusp Forms of `x024CuspForm` -/

/-- For a prime `r` and nontrivial `χ : MulChar (ZMod r) ℂ`, the normalized Birch twisted cusp form
`f_{24, χ} = τ(χ⁻¹)⁻¹ ∑_{b ∈ ℤ/rℤ} χ⁻¹(b) f₂₄(z + b/r) ∈ S₂(Γ₁(24 r²))`. -/
def primeTwistCuspForm (r : ℕ) [hr : Fact r.Prime] (χ : MulChar (ZMod r) ℂ) :
    CuspForm (gamma1GL (24 * r ^ 2)) 2 :=
  (gaussSum χ⁻¹ ZMod.stdAddChar)⁻¹ •
    ∑ b : ZMod r, (χ⁻¹ b) • shiftX024CuspForm (b.val : ℤ) r hr.out.pos

/-- Composite sextic-twist cusp form `f_{24, χ · χ_q} ∈ S₂(Γ₁(24 (p q)²))` for `p ≠ q` primes and
`χ : MulChar (ZMod p) ℂ` (`χ ∈ {cubicTwistChar p, (cubicTwistChar p)⁻¹}`). -/
def sexticTwistCuspForm (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (χ : MulChar (ZMod p) ℂ) :
    CuspForm (gamma1GL (24 * (p * q) ^ 2)) 2 :=
  ((gaussSum χ⁻¹ ZMod.stdAddChar * gaussSum (quadTwistChar q) ZMod.stdAddChar)⁻¹) •
    ∑ a : ZMod p, ∑ b : ZMod q,
      (χ⁻¹ a * quadTwistChar q b) •
        shiftX024CuspForm ((a.val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ)) (p * q)
          (Nat.mul_pos hp.out.pos hq.out.pos)

end CharacterTwistsAndGaussSums

/-! ## Section 3: Sign-Free Finite-Field Vandermonde Cubic Trace Formula (`a_E = a_F³ - 3 ℓ a_F`) -/

section VandermondeCubicExtensionTrace

end VandermondeCubicExtensionTrace

/-! ## Section 4: `CyclicCubicField p` Prime Splitting, Euler-Product Artin Factorizations, and Entire Hasse–Weil `L`-Continuations -/

section CyclicCubicPrimeSplittingAndArtinLFactorization

open IsDedekindDomain TruthMines.Core.NumberTheory.Arith

/-! ### 4.1 Entire Hasse–Weil `L`-Continuation of `x024Twist q` Over `ℚ` (`q` Prime, `q % 24 = 5`) -/

/-- Entire weight-`2` `Γ₁(24 q²)` modular `L`-continuation attached to `x024Twist q` over `ℚ`. -/
def x024TwistEntireL (q : ℕ) [hq : Fact q.Prime] : ℂ → ℂ :=
  letI : NeZero (24 * q ^ 2) := ⟨by have := hq.out.pos; positivity⟩
  modularHasseWeilLGamma1 (24 * q ^ 2) (primeTwistCuspForm q (quadTwistChar q))

/-! ### 4.2 Prime-Splitting Trichotomy in `CyclicCubicField p` (`p` Prime, `p % 3 = 1`) -/

/-! ### 4.3 Number-Field `WeierstrassCurve.LFunction` Multiplicativity & Prime-Power Extraction -/

export TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
  (numberField_LFunction_isMultiplicative
   numberField_LFunction_one
   numberField_LFunction_mul_of_coprime
   numberField_LFunction_prime_pow_eq_prod_pPlaces)


/-! ### 4.4 Unified `PowerSeries ℂ` Local Artin Factorization Over `CyclicCubicField p` -/

/-! ### 4.5 Global `LFunction` & `LSeries` Artin Factorizations, Entire Continuation, and `s = 1` Period-Sum Formulas -/

/-- Entire Hasse–Weil `L`-continuation attached to `x024Curve.baseChange (CyclicCubicField p)`. -/
def x024CyclicCubicEntireL (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) : ℂ → ℂ :=
  letI : NeZero (24 * p ^ 2) := ⟨by have := hp.out.pos; positivity⟩
  fun s ↦
    modularHasseWeilL 24 x024CuspForm s *
      modularHasseWeilLGamma1 (24 * p ^ 2) (primeTwistCuspForm p (cubicTwistChar p hp3)) s *
      modularHasseWeilLGamma1 (24 * p ^ 2) (primeTwistCuspForm p (cubicTwistChar p hp3)⁻¹) s

/-- Entire Hasse–Weil `L`-continuation attached to `(x024Twist q).baseChange (CyclicCubicField p)`. -/
def x024TwistCyclicCubicEntireL (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp3 : p % 3 = 1) : ℂ → ℂ :=
  letI : NeZero (24 * (p * q) ^ 2) := ⟨by
    have := hp.out.pos; have := hq.out.pos; positivity⟩
  fun s ↦
    x024TwistEntireL q s *
      modularHasseWeilLGamma1 (24 * (p * q) ^ 2)
        (sexticTwistCuspForm p q (cubicTwistChar p hp3)) s *
      modularHasseWeilLGamma1 (24 * (p * q) ^ 2)
        (sexticTwistCuspForm p q (cubicTwistChar p hp3)⁻¹) s

end CyclicCubicPrimeSplittingAndArtinLFactorization

end TruthMines.CyclicCubicTwoPartBsd

end
