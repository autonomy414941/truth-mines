/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryGap.ChiralKato

/-!
# Parameter-Free `7/9` Chiral Local Lattice Kato Inequality and Sharp `4/5` / `7/9` Witnesses on `ℤ⁴`

Formalizes the parameter-free chiral local lattice Kato theory and exact zero-remainder chiral
product rules for 4D `SU(2)` lattice Yang–Mills fields (`Theorem LB.113`):
1. Exact zero-remainder chiral opposite-end discrete product rule
   `chiral_opposite_end_product_rule` for self-dual (`ε = +1`) and anti-self-dual (`ε = -1`)
   2-forms, edge Cauchy–Schwarz local Kato quotient bound `edge_local_kato_quotient_le`, and exact
   fourth-order discrete edge discrepancy identity `sq_sub_sub_local_kato_quotient_eq`;
2. 16-corner hypercubic sign frames `Sign4 := Fin 2 × Fin 2 × Fin 2 × Fin 2`, plaquette-locality
   predicate `IsPlaquetteSignField4` (`plaquetteSignFieldOfAxes`, `isPlaquetteSignField4_iff`),
   commuting 1-bit sign involutions `flipSign4`, and the chiral local Kato test tensor
   `chiralLocalTest`;
3. Exact polynomial `(1/3, 2/3)` projection split `chiralLocalTest_proj_normSq_eq` across
   `projDisc24` and `projKer24` for both `chiralPlus` and `chiralMinus` on **every** 16-corner
   field `V : Sign4 → Fin 6 → Fin 3 → ℝ` (proved without brute-force 16-corner expansion via
   self-adjointness of commuting 1-bit sign-averaging operators);
4. Three-square Parseval–Cauchy unprojected norm bound `chiralLocalTest_unproj_le_seven_sixths`
   (`∑_σ ‖T_±(p, q)‖² ≤ (7 / 6) (‖p‖² + ‖q‖²) ∑_σ ‖u_±‖²`), combining with (3) to yield the
   parameter-free **`7 / 9` single-chiral local lattice Kato theorem**
   `chiral_local_kato_seven_ninths` (`‖A_±‖² + ‖B_±‖² ≤ (7 / 6) (√(2/3) √(D - R/3) + √R / 3)²`,
   reducing to `(7 / 9) D` at `R = 0`);
5. Explicit plaquette-local attaining witnesses `chiral_local_kato_sharp_witness_seven_ninths`
   (`7 / 6` unprojected and `7 / 9` projected) and `unsplit_local_kato_lower_witness_four_fifths`
   (`4 / 5` projected for unsplit 2-forms).
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open scoped BigOperators

/-! ### 1. Exact Chiral Opposite-End Product Rule and Edge Quotient Identities -/

/-- **Exact Chiral Opposite-End Discrete Product Rule (`Theorem LB.113(1)`)**:
For each chirality `ε ∈ ℝ` (`ε = +1` for self-dual and `ε = -1` for anti-self-dual), let
`a, b, c : S → ι → ℝ` be longitudinal arrays before, on, and after link `(x, y)` and
`d, e : S → ι → ℝ` be the Hodge-identified transverse arrays at `x` and `y`. Then the chiral
squared-norm difference factors **identically with zero quadratic remainder**. -/
theorem chiral_opposite_end_product_rule {S ι : Type*} (F : Finset S) (I : Finset ι) (ε : ℝ)
    (a b c d e : S → ι → ℝ) :
    (∑ s ∈ F, (((∑ i ∈ I, (b s i + ε * e s i) ^ 2) + (∑ i ∈ I, (c s i + ε * e s i) ^ 2)) / 4)) -
      (∑ s ∈ F, (((∑ i ∈ I, (a s i + ε * d s i) ^ 2) + (∑ i ∈ I, (b s i + ε * d s i) ^ 2)) / 4)) =
    (∑ s ∈ F,
      (((∑ i ∈ I, (a s i + ε * d s i) * (b s i - a s i)) +
        (∑ i ∈ I, (b s i + ε * d s i) * (b s i - a s i))) / 4 +
       (∑ i ∈ I, ε * (b s i + ε * d s i) * (e s i - d s i)) / 2)) +
    (∑ s ∈ F,
      (((∑ i ∈ I, (b s i + ε * e s i) * (c s i - b s i)) +
        (∑ i ∈ I, (c s i + ε * e s i) * (c s i - b s i))) / 4 +
       (∑ i ∈ I, ε * (b s i + ε * e s i) * (e s i - d s i)) / 2)) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : (∑ i ∈ I, (b s i + ε * d s i) ^ 2) - (∑ i ∈ I, (a s i + ε * d s i) ^ 2) =
      (∑ i ∈ I, (a s i + ε * d s i) * (b s i - a s i)) +
        (∑ i ∈ I, (b s i + ε * d s i) * (b s i - a s i)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : (∑ i ∈ I, (c s i + ε * e s i) ^ 2) - (∑ i ∈ I, (b s i + ε * e s i) ^ 2) =
      (∑ i ∈ I, (b s i + ε * e s i) * (c s i - b s i)) +
        (∑ i ∈ I, (c s i + ε * e s i) * (c s i - b s i)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : (∑ i ∈ I, (b s i + ε * e s i) ^ 2) - (∑ i ∈ I, (b s i + ε * d s i) ^ 2) =
      (∑ i ∈ I, ε * (b s i + ε * d s i) * (e s i - d s i)) +
        (∑ i ∈ I, ε * (b s i + ε * e s i) * (e s i - d s i)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- Edge Cauchy–Schwarz bound converting `h_y² - h_x² = h_x u_x + h_y v_y` into the local Kato
edge quotient `(h_y² - h_x²)² / (2 (h_y² + h_x²)) ≤ (u_x² + v_y²) / 2` (valid even when
`h_x = h_y = 0`). -/
theorem edge_local_kato_quotient_le (hx hy ux vy : ℝ)
    (hprod : hy ^ 2 - hx ^ 2 = hx * ux + hy * vy) :
    (hy ^ 2 - hx ^ 2) ^ 2 / (2 * (hy ^ 2 + hx ^ 2)) ≤ (ux ^ 2 + vy ^ 2) / 2 := by
  by_cases hzero : hy ^ 2 + hx ^ 2 = 0
  · have h0 : 2 * (hy ^ 2 + hx ^ 2) = 0 := by rw [hzero, mul_zero]
    rw [h0, div_zero]
    positivity
  · have hpos : 0 < 2 * (hy ^ 2 + hx ^ 2) := by
      have hnn : 0 ≤ hy ^ 2 + hx ^ 2 := by positivity
      have hgt : 0 < hy ^ 2 + hx ^ 2 := lt_of_le_of_ne hnn (Ne.symm hzero)
      linarith
    rw [div_le_iff₀ hpos, hprod]
    have hsos : (ux ^ 2 + vy ^ 2) / 2 * (2 * (hy ^ 2 + hx ^ 2)) - (hx * ux + hy * vy) ^ 2 =
        (hx * vy - hy * ux) ^ 2 := by ring
    linarith [sq_nonneg (hx * vy - hy * ux)]

/-- **Exact Fourth-Order Discrete Edge Discrepancy Identity**:
For any `a, b ∈ ℝ` with `b² + a² ≠ 0`,
`(b - a)² - (b² - a²)² / (2 (b² + a²)) = (b - a)⁴ / (2 (b² + a²))`. -/
theorem sq_sub_sub_local_kato_quotient_eq (a b : ℝ) (hab : b ^ 2 + a ^ 2 ≠ 0) :
    (b - a) ^ 2 - (b ^ 2 - a ^ 2) ^ 2 / (2 * (b ^ 2 + a ^ 2)) =
      (b - a) ^ 4 / (2 * (b ^ 2 + a ^ 2)) := by
  have h2 : 2 * (b ^ 2 + a ^ 2) ≠ 0 := mul_ne_zero two_ne_zero hab
  field_simp [h2]
  ring

/-! ### 2. 16-Corner Sign Frames, Commuting Bit Involutions, and Plaquette Locality -/

/-- The 16 local hypercubic corner sign frames `σ ∈ {0, 1}⁴` at a site of `ℤ⁴`. -/
abbrev Sign4 : Type := Fin 2 × Fin 2 × Fin 2 × Fin 2

/-- Real sign `+1` (`0`) or `-1` (`1`) associated to a `Fin 2` bit. -/
def signBitReal : Fin 2 → ℝ
  | 0 => 1
  | 1 => -1

/-- Flip a single `Fin 2` bit (`0 ↔ 1`). -/
def flipBit : Fin 2 → Fin 2
  | 0 => 1
  | 1 => 0

@[simp] theorem flipBit_involutive (b : Fin 2) : flipBit (flipBit b) = b := by
  fin_cases b <;> rfl

@[simp] theorem signBitReal_flipBit (b : Fin 2) : signBitReal (flipBit b) = -signBitReal b := by
  fin_cases b <;> norm_num [flipBit, signBitReal]

theorem signBitReal_eq_one_or_neg_one (b : Fin 2) : signBitReal b = 1 ∨ signBitReal b = -1 := by
  fin_cases b <;> simp [signBitReal]

/-- Extract bit `μ : Fin 4` from `σ : Sign4`. -/
def signAt (σ : Sign4) : Fin 4 → Fin 2
  | 0 => σ.1
  | 1 => σ.2.1
  | 2 => σ.2.2.1
  | 3 => σ.2.2.2

/-- Flip coordinate sign `μ : Fin 4` in `σ : Sign4`. -/
def flipSign4 (σ : Sign4) : Fin 4 → Sign4
  | 0 => (flipBit σ.1, σ.2.1, σ.2.2.1, σ.2.2.2)
  | 1 => (σ.1, flipBit σ.2.1, σ.2.2.1, σ.2.2.2)
  | 2 => (σ.1, σ.2.1, flipBit σ.2.2.1, σ.2.2.2)
  | 3 => (σ.1, σ.2.1, σ.2.2.1, flipBit σ.2.2.2)

@[simp] theorem flipSign4_involutive (σ : Sign4) (μ : Fin 4) :
    flipSign4 (flipSign4 σ μ) μ = σ := by
  rcases σ with ⟨s0, s1, s2, s3⟩
  fin_cases μ <;> simp [flipSign4]

theorem flipSign4_comm (σ : Sign4) (μ ν : Fin 4) :
    flipSign4 (flipSign4 σ μ) ν = flipSign4 (flipSign4 σ ν) μ := by
  rcases σ with ⟨s0, s1, s2, s3⟩
  fin_cases μ <;> fin_cases ν <;> rfl

theorem signAt_flipSign4_self (σ : Sign4) (μ : Fin 4) :
    signAt (flipSign4 σ μ) μ = flipBit (signAt σ μ) := by
  rcases σ with ⟨s0, s1, s2, s3⟩
  fin_cases μ <;> rfl

private theorem sum_flipSign4 (μ : Fin 4) (F : Sign4 → ℝ) :
    (∑ σ : Sign4, F (flipSign4 σ μ)) = ∑ σ : Sign4, F σ := by
  fin_cases μ <;>
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, flipSign4, flipBit]
    ring

private theorem sum_eq_half_sum_add_flip (μ : Fin 4) (F : Sign4 → ℝ) :
    (∑ σ : Sign4, F σ) = (∑ σ : Sign4, (F σ + F (flipSign4 σ μ))) / 2 := by
  rw [Finset.sum_add_distrib, sum_flipSign4 μ F]
  ring

private theorem sum_signAvg_mul_comm (μ ν : Fin 4) (a b : Sign4 → ℝ) :
    (∑ σ : Sign4, ((a σ + a (flipSign4 σ μ)) / 2) * ((b σ + b (flipSign4 σ ν)) / 2)) =
      ∑ σ : Sign4, ((b σ + b (flipSign4 σ μ)) / 2) * ((a σ + a (flipSign4 σ ν)) / 2) := by
  have expand : ∀ f g : Sign4 → ℝ,
      (∑ σ : Sign4, ((f σ + f (flipSign4 σ μ)) / 2) * ((g σ + g (flipSign4 σ ν)) / 2)) =
        ((∑ σ : Sign4, f σ * g σ) +
         (∑ σ : Sign4, f (flipSign4 σ μ) * g σ) +
         (∑ σ : Sign4, f σ * g (flipSign4 σ ν)) +
         (∑ σ : Sign4, f (flipSign4 σ μ) * g (flipSign4 σ ν))) / 4 := by
    intro f g
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [expand a b, expand b a]
  have h1 : (∑ σ : Sign4, a σ * b σ) = ∑ σ : Sign4, b σ * a σ :=
    Finset.sum_congr rfl fun σ _ => mul_comm _ _
  have h2 : (∑ σ : Sign4, a (flipSign4 σ μ) * b σ) = ∑ σ : Sign4, b (flipSign4 σ μ) * a σ := by
    have h := sum_flipSign4 μ (fun σ => a (flipSign4 σ μ) * b σ)
    simp only [flipSign4_involutive] at h
    rw [← h]
    exact Finset.sum_congr rfl fun σ _ => mul_comm _ _
  have h3 : (∑ σ : Sign4, a σ * b (flipSign4 σ ν)) = ∑ σ : Sign4, b σ * a (flipSign4 σ ν) := by
    have h := sum_flipSign4 ν (fun σ => a σ * b (flipSign4 σ ν))
    simp only [flipSign4_involutive] at h
    rw [← h]
    exact Finset.sum_congr rfl fun σ _ => mul_comm _ _
  have h4 : (∑ σ : Sign4, a (flipSign4 σ μ) * b (flipSign4 σ ν)) =
      ∑ σ : Sign4, b (flipSign4 σ μ) * a (flipSign4 σ ν) := by
    have ha := sum_flipSign4 μ (fun σ => a (flipSign4 σ μ) * b (flipSign4 σ ν))
    simp only [flipSign4_involutive] at ha
    have hb := sum_flipSign4 ν (fun σ => a σ * b (flipSign4 (flipSign4 σ ν) μ))
    simp only [flipSign4_involutive] at hb
    have hcomm : (∑ σ : Sign4, a σ * b (flipSign4 (flipSign4 σ μ) ν)) =
        ∑ σ : Sign4, a σ * b (flipSign4 (flipSign4 σ ν) μ) :=
      Finset.sum_congr rfl fun σ _ => by rw [flipSign4_comm]
    rw [← ha, hcomm, ← hb]
    exact Finset.sum_congr rfl fun σ _ => mul_comm _ _
  linarith

/-- Membership of axis `μ : Fin 4` in oriented plane `pl : Fin 6`
(`0:(0,1), 1:(0,2), 2:(0,3), 3:(2,3), 4:(3,1), 5:(1,2)`). -/
def isLongitudinalPlane : Fin 4 → Fin 6 → Bool
  | 0, 0 | 0, 1 | 0, 2 => true
  | 1, 0 | 1, 4 | 1, 5 => true
  | 2, 1 | 2, 3 | 2, 5 => true
  | 3, 2 | 3, 3 | 3, 4 => true
  | _, _ => false

/-- The 3 transverse planes missing direction `μ : Fin 4`, indexed directly by `Fin 3`. -/
def transversePlaneIdx : Fin 4 → Fin 3 → Fin 6
  | 0, 0 => 3 | 0, 1 => 4 | 0, 2 => 5
  | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 3
  | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 4
  | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 5

/-- Canonical 16-corner 2-form field built from six two-axis plaquette functions
`f₀(σ₀,σ₁), f₁(σ₀,σ₂), f₂(σ₀,σ₃), f₃(σ₂,σ₃), f₄(σ₃,σ₁), f₅(σ₁,σ₂)`. -/
def plaquetteSignFieldOfAxes
    (f0 f1 f2 f3 f4 f5 : Fin 2 → Fin 2 → Fin 3 → ℝ)
    (σ : Sign4) (pl : Fin 6) (c : Fin 3) : ℝ :=
  match pl with
  | 0 => f0 σ.1 σ.2.1 c
  | 1 => f1 σ.1 σ.2.2.1 c
  | 2 => f2 σ.1 σ.2.2.2 c
  | 3 => f3 σ.2.2.1 σ.2.2.2 c
  | 4 => f4 σ.2.2.2 σ.2.1 c
  | 5 => f5 σ.2.1 σ.2.2.1 c

/-- Plaquette sign-locality condition: each oriented plane `pl : Fin 6` depends only on the two
coordinate signs spanning `pl`. -/
def IsPlaquetteSignField4 (V : Sign4 → Fin 6 → Fin 3 → ℝ) : Prop :=
  ∃ f0 f1 f2 f3 f4 f5 : Fin 2 → Fin 2 → Fin 3 → ℝ,
    V = plaquetteSignFieldOfAxes f0 f1 f2 f3 f4 f5

theorem isPlaquetteSignField4_of_axes
    (f0 f1 f2 f3 f4 f5 : Fin 2 → Fin 2 → Fin 3 → ℝ) :
    IsPlaquetteSignField4 (plaquetteSignFieldOfAxes f0 f1 f2 f3 f4 f5) :=
  ⟨f0, f1, f2, f3, f4, f5, rfl⟩

/-- Equivalence between `IsPlaquetteSignField4` and transverse-sign invariance on each plane. -/
theorem isPlaquetteSignField4_iff (V : Sign4 → Fin 6 → Fin 3 → ℝ) :
    IsPlaquetteSignField4 V ↔
      ((∀ s0 s1 s2 s3 c, V (s0, s1, s2, s3) 0 c = V (s0, s1, 0, 0) 0 c) ∧
       (∀ s0 s1 s2 s3 c, V (s0, s1, s2, s3) 1 c = V (s0, 0, s2, 0) 1 c) ∧
       (∀ s0 s1 s2 s3 c, V (s0, s1, s2, s3) 2 c = V (s0, 0, 0, s3) 2 c) ∧
       (∀ s0 s1 s2 s3 c, V (s0, s1, s2, s3) 3 c = V (0, 0, s2, s3) 3 c) ∧
       (∀ s0 s1 s2 s3 c, V (s0, s1, s2, s3) 4 c = V (0, s1, 0, s3) 4 c) ∧
       (∀ s0 s1 s2 s3 c, V (s0, s1, s2, s3) 5 c = V (0, s1, s2, 0) 5 c)) := by
  constructor
  · rintro ⟨f0, f1, f2, f3, f4, f5, rfl⟩
    exact ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
           fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    refine ⟨fun s0 s1 c => V (s0, s1, 0, 0) 0 c,
            fun s0 s2 c => V (s0, 0, s2, 0) 1 c,
            fun s0 s3 c => V (s0, 0, 0, s3) 2 c,
            fun s2 s3 c => V (0, 0, s2, s3) 3 c,
            fun s3 s1 c => V (0, s1, 0, s3) 4 c,
            fun s1 s2 c => V (0, s1, s2, 0) 5 c, ?_⟩
    funext ⟨s0, s1, s2, s3⟩ pl c
    fin_cases pl
    · exact h0 s0 s1 s2 s3 c
    · exact h1 s0 s1 s2 s3 c
    · exact h2 s0 s1 s2 s3 c
    · exact h3 s0 s1 s2 s3 c
    · exact h4 s0 s1 s2 s3 c
    · exact h5 s0 s1 s2 s3 c

/-- The local Kato 24-slot test tensor `T(u; p, q)^σ` at sign frame `σ : Sign4` (`115126Z`),
defined by pattern matching on `isLongitudinalPlane μ pl` for immediate kernel reduction. -/
noncomputable def chiralLocalTest (u : Sign4 → Fin 6 → Fin 3 → ℝ) (p q : Fin 4 → ℝ)
    (σ : Sign4) (μ : Fin 4) (pl : Fin 6) (c : Fin 3) : ℝ :=
  match isLongitudinalPlane μ pl with
  | true => p μ * ((u σ pl c + u (flipSign4 σ μ) pl c) / 2)
  | false => (p μ + signBitReal (signAt σ μ) * q μ) * u σ pl c

/-- General `ε`-chiral projection `(V + ε ⋆V) / 2` (`ε = +1` gives `chiralPlus`, `ε = -1` gives
`chiralMinus`). -/
noncomputable def chiralEps (ε : ℝ) (V : Sign4 → Fin 6 → Fin 3 → ℝ)
    (σ : Sign4) (pl : Fin 6) (c : Fin 3) : ℝ :=
  (V σ pl c + ε * V σ (hodgeDualIdx pl) c) / 2

theorem chiralEps_one (V : Sign4 → Fin 6 → Fin 3 → ℝ) :
    chiralEps 1 V = fun σ => chiralPlus (V σ) := by
  funext σ pl c
  simp [chiralEps, chiralPlus]

theorem chiralEps_neg_one (V : Sign4 → Fin 6 → Fin 3 → ℝ) :
    chiralEps (-1) V = fun σ => chiralMinus (V σ) := by
  funext σ pl c
  simp [chiralEps, chiralMinus, sub_eq_add_neg]

/-! ### 3. Exact `(1/3, 2/3)` Polynomial Projection Identity for Chiral Local Kato Tests -/

private theorem pointwise_chiralLocalTest_res_sub_norm
    (V : Sign4 → Fin 6 → Fin 3 → ℝ) (c : Fin 3) (ε : ℝ) (hε : ε ^ 2 = 1)
    (p q : Fin 4 → ℝ) (σ : Sign4) :
    let u := chiralEps ε V
    let a0 : Sign4 → ℝ := fun τ => u τ 0 c
    let a1 : Sign4 → ℝ := fun τ => u τ 1 c
    let a2 : Sign4 → ℝ := fun τ => u τ 2 c
    let b : Fin 4 → (Sign4 → ℝ) → ℝ := fun μ f => (f σ + f (flipSign4 σ μ)) / 2
    ((∑ ν : Fin 4, divRow24 (chiralLocalTest u p q σ) ν c ^ 2) +
     (∑ t : Fin 4, biaRow24 (chiralLocalTest u p q σ) t c ^ 2)) -
      (∑ μ : Fin 4, ∑ pl : Fin 6, chiralLocalTest u p q σ μ pl c ^ 2) =
    2 * p 1 * p 2 * (b 1 a0 * b 2 a1 - b 1 a1 * b 2 a0) +
    2 * p 1 * p 3 * (b 1 a0 * b 3 a2 - b 1 a2 * b 3 a0) +
    2 * p 2 * p 3 * (b 2 a1 * b 3 a2 - b 2 a2 * b 3 a1) +
    2 * ε * p 0 * p 1 * (b 0 a1 * b 1 a2 - b 0 a2 * b 1 a1) -
    2 * ε * p 0 * p 2 * (b 0 a0 * b 2 a2 - b 0 a2 * b 2 a0) +
    2 * ε * p 0 * p 3 * (b 0 a0 * b 3 a1 - b 0 a1 * b 3 a0) := by
  intro u a0 a1 a2 b
  rcases sq_eq_one_iff.mp hε with rfl | rfl <;>
  · dsimp only [u, a0, a1, a2, b]
    simp only [Fin.sum_univ_four, Fin.sum_univ_six, divRow24, biaRow24, chiralLocalTest,
      isLongitudinalPlane, chiralEps, hodgeDualIdx]
    ring

private theorem singleColor_residual_eq_normSq
    (V : Sign4 → Fin 6 → Fin 3 → ℝ) (c : Fin 3) (ε : ℝ) (hε : ε ^ 2 = 1) (p q : Fin 4 → ℝ) :
    (∑ σ : Sign4,
      ((∑ ν : Fin 4, divRow24 (chiralLocalTest (chiralEps ε V) p q σ) ν c ^ 2) +
       (∑ t : Fin 4, biaRow24 (chiralLocalTest (chiralEps ε V) p q σ) t c ^ 2))) =
    (∑ σ : Sign4, ∑ μ : Fin 4, ∑ pl : Fin 6,
      chiralLocalTest (chiralEps ε V) p q σ μ pl c ^ 2) := by
  let u := chiralEps ε V
  let a0 : Sign4 → ℝ := fun τ => u τ 0 c
  let a1 : Sign4 → ℝ := fun τ => u τ 1 c
  let a2 : Sign4 → ℝ := fun τ => u τ 2 c
  have hdiff :
      (∑ σ : Sign4,
        (((∑ ν : Fin 4, divRow24 (chiralLocalTest u p q σ) ν c ^ 2) +
          (∑ t : Fin 4, biaRow24 (chiralLocalTest u p q σ) t c ^ 2)) -
         (∑ μ : Fin 4, ∑ pl : Fin 6, chiralLocalTest u p q σ μ pl c ^ 2))) = 0 := by
    have hpt : ∀ σ ∈ (Finset.univ : Finset Sign4),
        (((∑ ν : Fin 4, divRow24 (chiralLocalTest u p q σ) ν c ^ 2) +
          (∑ t : Fin 4, biaRow24 (chiralLocalTest u p q σ) t c ^ 2)) -
         (∑ μ : Fin 4, ∑ pl : Fin 6, chiralLocalTest u p q σ μ pl c ^ 2)) =
        2 * p 1 * p 2 * (((a0 σ + a0 (flipSign4 σ 1)) / 2) * ((a1 σ + a1 (flipSign4 σ 2)) / 2) -
                         ((a1 σ + a1 (flipSign4 σ 1)) / 2) * ((a0 σ + a0 (flipSign4 σ 2)) / 2)) +
        2 * p 1 * p 3 * (((a0 σ + a0 (flipSign4 σ 1)) / 2) * ((a2 σ + a2 (flipSign4 σ 3)) / 2) -
                         ((a2 σ + a2 (flipSign4 σ 1)) / 2) * ((a0 σ + a0 (flipSign4 σ 3)) / 2)) +
        2 * p 2 * p 3 * (((a1 σ + a1 (flipSign4 σ 2)) / 2) * ((a2 σ + a2 (flipSign4 σ 3)) / 2) -
                         ((a2 σ + a2 (flipSign4 σ 2)) / 2) * ((a1 σ + a1 (flipSign4 σ 3)) / 2)) +
        2 * ε * p 0 * p 1 * (((a1 σ + a1 (flipSign4 σ 0)) / 2) * ((a2 σ + a2 (flipSign4 σ 1)) / 2) -
                             ((a2 σ + a2 (flipSign4 σ 0)) / 2) * ((a1 σ + a1 (flipSign4 σ 1)) / 2)) -
        2 * ε * p 0 * p 2 * (((a0 σ + a0 (flipSign4 σ 0)) / 2) * ((a2 σ + a2 (flipSign4 σ 2)) / 2) -
                             ((a2 σ + a2 (flipSign4 σ 0)) / 2) * ((a0 σ + a0 (flipSign4 σ 2)) / 2)) +
        2 * ε * p 0 * p 3 * (((a0 σ + a0 (flipSign4 σ 0)) / 2) * ((a1 σ + a1 (flipSign4 σ 3)) / 2) -
                             ((a1 σ + a1 (flipSign4 σ 0)) / 2) * ((a0 σ + a0 (flipSign4 σ 3)) / 2)) :=
      fun σ _ => pointwise_chiralLocalTest_res_sub_norm V c ε hε p q σ
    rw [Finset.sum_congr rfl hpt]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_signAvg_mul_comm 1 2 a0 a1,
        sum_signAvg_mul_comm 1 3 a0 a2,
        sum_signAvg_mul_comm 2 3 a1 a2,
        sum_signAvg_mul_comm 0 1 a1 a2,
        sum_signAvg_mul_comm 0 2 a0 a2,
        sum_signAvg_mul_comm 0 3 a0 a1]
    ring
  rw [Finset.sum_sub_distrib] at hdiff
  linarith

/-- **Exact Chiral Local Kato Residual Identity (`Theorem LB.113(2)`)**:
For **every** 16-corner field `V : Sign4 → Fin 6 → Fin 3 → ℝ`, every chirality `ε` with `ε² = 1`,
and all test covectors `p, q : Fin 4 → ℝ`,
`∑_σ residualSq24 (chiralLocalTest (chiralEps ε V) p q σ) = ∑_σ normSq24 (chiralLocalTest (chiralEps ε V) p q σ)`. -/
theorem chiralLocalTest_residual_eq_normSq (V : Sign4 → Fin 6 → Fin 3 → ℝ)
    (ε : ℝ) (hε : ε ^ 2 = 1) (p q : Fin 4 → ℝ) :
    (∑ σ : Sign4, residualSq24 (chiralLocalTest (chiralEps ε V) p q σ)) =
      (∑ σ : Sign4, normSq24 (chiralLocalTest (chiralEps ε V) p q σ)) := by
  have hL : (∑ σ : Sign4, residualSq24 (chiralLocalTest (chiralEps ε V) p q σ)) =
      ∑ c : Fin 3, ∑ σ : Sign4,
        ((∑ ν : Fin 4, divRow24 (chiralLocalTest (chiralEps ε V) p q σ) ν c ^ 2) +
         (∑ t : Fin 4, biaRow24 (chiralLocalTest (chiralEps ε V) p q σ) t c ^ 2)) := by
    simp only [residualSq24, Fin.sum_univ_three, Fin.sum_univ_four, Finset.sum_add_distrib]
    ring
  have hR : (∑ σ : Sign4, normSq24 (chiralLocalTest (chiralEps ε V) p q σ)) =
      ∑ c : Fin 3, ∑ σ : Sign4, ∑ μ : Fin 4, ∑ pl : Fin 6,
        chiralLocalTest (chiralEps ε V) p q σ μ pl c ^ 2 := by
    simp only [normSq24, Fin.sum_univ_three, Fin.sum_univ_four, Fin.sum_univ_six,
      Finset.sum_add_distrib]
    ring
  rw [hL, hR]
  exact Finset.sum_congr rfl fun c _ => singleColor_residual_eq_normSq V c ε hε p q

/-- **Exact `(1/3, 2/3)` Projection Split for Chiral Local Kato Tests (`Theorem LB.113(2)`)**:
For **every** 16-corner field `V` and chirality `ε² = 1`, `projDisc24` captures identically `1 / 3`
and `projKer24` captures identically `2 / 3` of the sign-summed squared norm of
`chiralLocalTest (chiralEps ε V) p q`. -/
theorem chiralLocalTest_proj_normSq_eq (V : Sign4 → Fin 6 → Fin 3 → ℝ)
    (ε : ℝ) (hε : ε ^ 2 = 1) (p q : Fin 4 → ℝ) :
    (∑ σ : Sign4, normSq24 (projDisc24 (chiralLocalTest (chiralEps ε V) p q σ))) =
      (∑ σ : Sign4, normSq24 (chiralLocalTest (chiralEps ε V) p q σ)) / 3 ∧
    (∑ σ : Sign4, normSq24 (projKer24 (chiralLocalTest (chiralEps ε V) p q σ))) =
      (2 / 3) * (∑ σ : Sign4, normSq24 (chiralLocalTest (chiralEps ε V) p q σ)) := by
  have hres := chiralLocalTest_residual_eq_normSq V ε hε p q
  have hd : (∑ σ : Sign4, normSq24 (projDisc24 (chiralLocalTest (chiralEps ε V) p q σ))) =
      (∑ σ : Sign4, residualSq24 (chiralLocalTest (chiralEps ε V) p q σ)) / 3 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun σ _ => (deriv24_orthog_decomp _).1
  have hk : (∑ σ : Sign4, normSq24 (projKer24 (chiralLocalTest (chiralEps ε V) p q σ))) =
      (∑ σ : Sign4, normSq24 (chiralLocalTest (chiralEps ε V) p q σ)) -
        (∑ σ : Sign4, residualSq24 (chiralLocalTest (chiralEps ε V) p q σ)) / 3 := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ => (deriv24_orthog_decomp _).2
  rw [hres] at hd hk
  exact ⟨hd, by linarith⟩

/-! ### 4. Three-Square `7 / 6` Unprojected Bound and `7 / 9` Chiral Local Lattice Kato Theorem -/

/-- Even part of `u` under flipping `σ_μ`. -/
noncomputable def signEvenPart (u : Sign4 → Fin 6 → Fin 3 → ℝ) (μ : Fin 4)
    (σ : Sign4) (pl : Fin 6) (c : Fin 3) : ℝ :=
  (u σ pl c + u (flipSign4 σ μ) pl c) / 2

/-- Signed odd part of `u` under flipping `σ_μ`. -/
noncomputable def signOddPart (u : Sign4 → Fin 6 → Fin 3 → ℝ) (μ : Fin 4)
    (σ : Sign4) (pl : Fin 6) (c : Fin 3) : ℝ :=
  signBitReal (signAt σ μ) * ((u σ pl c - u (flipSign4 σ μ) pl c) / 2)

private theorem chiralEps_three (ε : ℝ) (hε : ε ^ 2 = 1) (V : Sign4 → Fin 6 → Fin 3 → ℝ)
    (σ : Sign4) (c : Fin 3) : chiralEps ε V σ 3 c = ε * chiralEps ε V σ 0 c := by
  rcases sq_eq_one_iff.mp hε with rfl | rfl <;>
  · simp only [chiralEps, hodgeDualIdx]; ring

private theorem chiralEps_four (ε : ℝ) (hε : ε ^ 2 = 1) (V : Sign4 → Fin 6 → Fin 3 → ℝ)
    (σ : Sign4) (c : Fin 3) : chiralEps ε V σ 4 c = ε * chiralEps ε V σ 1 c := by
  rcases sq_eq_one_iff.mp hε with rfl | rfl <;>
  · simp only [chiralEps, hodgeDualIdx]; ring

private theorem chiralEps_five (ε : ℝ) (hε : ε ^ 2 = 1) (V : Sign4 → Fin 6 → Fin 3 → ℝ)
    (σ : Sign4) (c : Fin 3) : chiralEps ε V σ 5 c = ε * chiralEps ε V σ 2 c := by
  rcases sq_eq_one_iff.mp hε with rfl | rfl <;>
  · simp only [chiralEps, hodgeDualIdx]; ring

private theorem pair_dir_parseval_ab
    (V : Sign4 → Fin 6 → Fin 3 → ℝ) (c : Fin 3) (ε : ℝ) (hε : ε ^ 2 = 1)
    (μ : Fin 4) (σ τ : Sign4)
    (hστ : flipSign4 σ μ = τ) (hτσ : flipSign4 τ μ = σ)
    (hsgn : signAt τ μ = flipBit (signAt σ μ)) :
    let u := chiralEps ε V
    ((∑ j : Fin 3, signEvenPart u μ σ (transversePlaneIdx μ j) c ^ 2) +
     (∑ j : Fin 3, signEvenPart u μ τ (transversePlaneIdx μ j) c ^ 2)) +
    ((∑ j : Fin 3, signOddPart u μ σ (transversePlaneIdx μ j) c ^ 2) +
     (∑ j : Fin 3, signOddPart u μ τ (transversePlaneIdx μ j) c ^ 2)) =
    ((∑ pl : Fin 6, u σ pl c ^ 2) + (∑ pl : Fin 6, u τ pl c ^ 2)) / 2 := by
  intro u
  have hμ : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> simp
  rcases signBitReal_eq_one_or_neg_one (signAt σ μ) with hs | hs <;>
  · rcases sq_eq_one_iff.mp hε with rfl | rfl <;>
    · rcases hμ with rfl | rfl | rfl | rfl <;>
      · dsimp only [u]
        simp only [Fin.sum_univ_six, Fin.sum_univ_three, signEvenPart, signOddPart,
          transversePlaneIdx, hστ, hτσ, hsgn, signBitReal_flipBit, hs,
          chiralEps_three _ hε, chiralEps_four _ hε, chiralEps_five _ hε]
        ring

private theorem pair_dir_parseval_test
    (V : Sign4 → Fin 6 → Fin 3 → ℝ) (c : Fin 3) (ε : ℝ) (hε : ε ^ 2 = 1)
    (μ : Fin 4) (p q : Fin 4 → ℝ) (σ τ : Sign4)
    (hστ : flipSign4 σ μ = τ) (hτσ : flipSign4 τ μ = σ)
    (hsgn : signAt τ μ = flipBit (signAt σ μ)) :
    let u := chiralEps ε V
    let ut := (∑ pl : Fin 6, u σ pl c ^ 2) + (∑ pl : Fin 6, u τ pl c ^ 2)
    let al := (∑ j : Fin 3, signEvenPart u μ σ (transversePlaneIdx μ j) c ^ 2) +
              (∑ j : Fin 3, signEvenPart u μ τ (transversePlaneIdx μ j) c ^ 2)
    let ga := (∑ j : Fin 3,
                signEvenPart u μ σ (transversePlaneIdx μ j) c *
                  signOddPart u μ σ (transversePlaneIdx μ j) c) +
              (∑ j : Fin 3,
                signEvenPart u μ τ (transversePlaneIdx μ j) c *
                  signOddPart u μ τ (transversePlaneIdx μ j) c)
    ((∑ pl : Fin 6, chiralLocalTest u p q σ μ pl c ^ 2) +
     (∑ pl : Fin 6, chiralLocalTest u p q τ μ pl c ^ 2)) =
    ut * (p μ ^ 2 / 2 + q μ ^ 2 / 2) + al * p μ ^ 2 + ga * (4 * p μ * q μ) := by
  intro u ut al ga
  have hμ : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> simp
  rcases signBitReal_eq_one_or_neg_one (signAt σ μ) with hs | hs <;>
  · rcases sq_eq_one_iff.mp hε with rfl | rfl <;>
    · rcases hμ with rfl | rfl | rfl | rfl <;>
      · dsimp only [ut, al, ga, u]
        simp only [Fin.sum_univ_six, Fin.sum_univ_three, chiralLocalTest, signEvenPart,
          signOddPart, isLongitudinalPlane, transversePlaneIdx,
          hστ, hτσ, hsgn, signBitReal_flipBit, hs,
          chiralEps_three _ hε, chiralEps_four _ hε, chiralEps_five _ hε]
        ring

private theorem singleColor_dir_parseval
    (V : Sign4 → Fin 6 → Fin 3 → ℝ) (c : Fin 3) (ε : ℝ) (hε : ε ^ 2 = 1)
    (μ : Fin 4) (p q : Fin 4 → ℝ) :
    let u := chiralEps ε V
    let Ut : ℝ := ∑ σ : Sign4, ∑ pl : Fin 6, u σ pl c ^ 2
    let α : ℝ := ∑ σ : Sign4, ∑ j : Fin 3, signEvenPart u μ σ (transversePlaneIdx μ j) c ^ 2
    let β : ℝ := ∑ σ : Sign4, ∑ j : Fin 3, signOddPart u μ σ (transversePlaneIdx μ j) c ^ 2
    let γ : ℝ := ∑ σ : Sign4, ∑ j : Fin 3,
      signEvenPart u μ σ (transversePlaneIdx μ j) c * signOddPart u μ σ (transversePlaneIdx μ j) c
    (α + β = Ut / 2) ∧
    ((∑ σ : Sign4, ∑ pl : Fin 6, chiralLocalTest u p q σ μ pl c ^ 2) =
      (Ut / 2 + α) * p μ ^ 2 + (Ut / 2) * q μ ^ 2 + 4 * γ * p μ * q μ) := by
  intro u Ut α β γ
  let U2 : Sign4 → ℝ := fun σ =>
    (∑ pl : Fin 6, u σ pl c ^ 2) + (∑ pl : Fin 6, u (flipSign4 σ μ) pl c ^ 2)
  let A2 : Sign4 → ℝ := fun σ =>
    (∑ j : Fin 3, signEvenPart u μ σ (transversePlaneIdx μ j) c ^ 2) +
    (∑ j : Fin 3, signEvenPart u μ (flipSign4 σ μ) (transversePlaneIdx μ j) c ^ 2)
  let B2 : Sign4 → ℝ := fun σ =>
    (∑ j : Fin 3, signOddPart u μ σ (transversePlaneIdx μ j) c ^ 2) +
    (∑ j : Fin 3, signOddPart u μ (flipSign4 σ μ) (transversePlaneIdx μ j) c ^ 2)
  let G2 : Sign4 → ℝ := fun σ =>
    (∑ j : Fin 3, signEvenPart u μ σ (transversePlaneIdx μ j) c *
      signOddPart u μ σ (transversePlaneIdx μ j) c) +
    (∑ j : Fin 3, signEvenPart u μ (flipSign4 σ μ) (transversePlaneIdx μ j) c *
      signOddPart u μ (flipSign4 σ μ) (transversePlaneIdx μ j) c)
  let L2 : Sign4 → ℝ := fun σ =>
    (∑ pl : Fin 6, chiralLocalTest u p q σ μ pl c ^ 2) +
    (∑ pl : Fin 6, chiralLocalTest u p q (flipSign4 σ μ) μ pl c ^ 2)
  have hUt : Ut = (∑ σ : Sign4, U2 σ) / 2 := sum_eq_half_sum_add_flip μ _
  have hα : α = (∑ σ : Sign4, A2 σ) / 2 := sum_eq_half_sum_add_flip μ _
  have hβ : β = (∑ σ : Sign4, B2 σ) / 2 := sum_eq_half_sum_add_flip μ _
  have hγ : γ = (∑ σ : Sign4, G2 σ) / 2 := sum_eq_half_sum_add_flip μ _
  have hL : (∑ σ : Sign4, ∑ pl : Fin 6, chiralLocalTest u p q σ μ pl c ^ 2) =
      (∑ σ : Sign4, L2 σ) / 2 := sum_eq_half_sum_add_flip μ _
  have hpt1 : ∀ σ ∈ (Finset.univ : Finset Sign4), A2 σ + B2 σ = U2 σ / 2 :=
    fun σ _ => pair_dir_parseval_ab V c ε hε μ σ (flipSign4 σ μ) rfl
      (flipSign4_involutive σ μ) (signAt_flipSign4_self σ μ)
  have hpt2 : ∀ σ ∈ (Finset.univ : Finset Sign4),
      L2 σ = U2 σ * (p μ ^ 2 / 2 + q μ ^ 2 / 2) + A2 σ * p μ ^ 2 + G2 σ * (4 * p μ * q μ) :=
    fun σ _ => pair_dir_parseval_test V c ε hε μ p q σ (flipSign4 σ μ) rfl
      (flipSign4_involutive σ μ) (signAt_flipSign4_self σ μ)
  constructor
  · rw [hα, hβ, hUt]
    have hs := Finset.sum_congr rfl hpt1
    rw [Finset.sum_add_distrib, ← Finset.sum_div] at hs
    linarith
  · rw [hL, hUt, hα, hγ, Finset.sum_congr rfl hpt2]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
    ring

private theorem seven_sixths_sos_step (Utot α β γ pm qm : ℝ)
    (hUpos : 0 < (2 / 3) * Utot) (hαβ : α + β = Utot / 2) (hcs : γ ^ 2 ≤ α * β) :
    (Utot / 2 + α) * pm ^ 2 + (Utot / 2) * qm ^ 2 + 4 * γ * pm * qm ≤
      (7 / 6) * (pm ^ 2 + qm ^ 2) * Utot := by
  have hsos : ((2 / 3) * Utot) *
      ((7 / 6) * (pm ^ 2 + qm ^ 2) * Utot -
        ((Utot / 2 + α) * pm ^ 2 + (Utot / 2) * qm ^ 2 + 4 * γ * pm * qm)) =
      ((2 / 3) * Utot * qm - 2 * γ * pm) ^ 2 +
        ((2 * α - (2 / 3) * Utot) * pm) ^ 2 +
        4 * (α * (Utot / 2 - α) - γ ^ 2) * pm ^ 2 := by ring
  have hbe : Utot / 2 - α = β := by linarith
  rw [hbe] at hsos
  have hrem_nn : 0 ≤ ((2 / 3) * Utot * qm - 2 * γ * pm) ^ 2 +
      ((2 * α - (2 / 3) * Utot) * pm) ^ 2 + 4 * (α * β - γ ^ 2) * pm ^ 2 := by
    have h1 : 0 ≤ α * β - γ ^ 2 := by linarith
    have h2 : 0 ≤ 4 * (α * β - γ ^ 2) * pm ^ 2 := by positivity
    nlinarith [sq_nonneg ((2 / 3) * Utot * qm - 2 * γ * pm),
      sq_nonneg ((2 * α - (2 / 3) * Utot) * pm)]
  have hmul_nn : 0 ≤ ((2 / 3) * Utot) *
      ((7 / 6) * (pm ^ 2 + qm ^ 2) * Utot -
        ((Utot / 2 + α) * pm ^ 2 + (Utot / 2) * qm ^ 2 + 4 * γ * pm * qm)) := by
    rw [hsos]; exact hrem_nn
  have hdiff_nn := nonneg_of_mul_nonneg_right hmul_nn hUpos
  linarith

/-- **Sharp `7 / 6` Unprojected Norm Bound for Chiral Local Kato Tests (`Theorem LB.113(2)`)**:
For every 16-corner field `V`, chirality `ε² = 1`, and test covectors `p, q : Fin 4 → ℝ`,
`∑_σ ‖chiralLocalTest (chiralEps ε V) p q σ‖² ≤ (7 / 6) (∑_μ (p_μ² + q_μ²)) (∑_{σ,pl,c} u²)`. -/
theorem chiralLocalTest_unproj_le_seven_sixths (V : Sign4 → Fin 6 → Fin 3 → ℝ)
    (ε : ℝ) (hε : ε ^ 2 = 1) (p q : Fin 4 → ℝ) :
    let u := chiralEps ε V
    (∑ σ : Sign4, normSq24 (chiralLocalTest u p q σ)) ≤
      (7 / 6) * (∑ μ : Fin 4, (p μ ^ 2 + q μ ^ 2)) *
        (∑ σ : Sign4, ∑ pl : Fin 6, ∑ c : Fin 3, u σ pl c ^ 2) := by
  intro u
  let Utot : ℝ := ∑ σ : Sign4, ∑ pl : Fin 6, ∑ c : Fin 3, u σ pl c ^ 2
  have hUtot_nn : 0 ≤ Utot :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      sq_nonneg _
  have hswap : (∑ σ : Sign4, normSq24 (chiralLocalTest u p q σ)) =
      ∑ μ : Fin 4, ∑ σ : Sign4, ∑ pl : Fin 6, ∑ c : Fin 3, chiralLocalTest u p q σ μ pl c ^ 2 := by
    unfold normSq24
    exact Finset.sum_comm
  rw [hswap]
  have hrhs : (7 / 6) * (∑ μ : Fin 4, (p μ ^ 2 + q μ ^ 2)) * Utot =
      ∑ μ : Fin 4, (7 / 6) * (p μ ^ 2 + q μ ^ 2) * Utot := by
    simp only [Fin.sum_univ_four]
    ring
  change (∑ μ : Fin 4, _) ≤ (7 / 6) * (∑ μ : Fin 4, (p μ ^ 2 + q μ ^ 2)) * Utot
  rw [hrhs]
  refine Finset.sum_le_sum fun μ _ => ?_
  by_cases hU0 : Utot = 0
  · have hall0 : ∀ σ : Sign4, ∀ pl : Fin 6, ∀ c : Fin 3, u σ pl c = 0 := by
      have h1 : ∀ σ ∈ (Finset.univ : Finset Sign4),
          (∑ pl : Fin 6, ∑ c : Fin 3, u σ pl c ^ 2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun σ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hU0
      intro σ pl c
      have h2 : ∀ pl' ∈ (Finset.univ : Finset (Fin 6)), (∑ c' : Fin 3, u σ pl' c' ^ 2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _).mp (h1 σ (Finset.mem_univ _))
      have h3 : ∀ c' ∈ (Finset.univ : Finset (Fin 3)), u σ pl c' ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp (h2 pl (Finset.mem_univ _))
      exact sq_eq_zero_iff.mp (h3 c (Finset.mem_univ _))
    have hL0 : (∑ σ : Sign4, ∑ pl : Fin 6, ∑ c : Fin 3, chiralLocalTest u p q σ μ pl c ^ 2) = 0 := by
      have hterm0 : ∀ σ : Sign4, ∀ pl : Fin 6, ∀ c : Fin 3, chiralLocalTest u p q σ μ pl c = 0 := by
        intro σ pl c
        unfold chiralLocalTest
        cases isLongitudinalPlane μ pl <;> simp [hall0]
      simp [hterm0]
    rw [hL0, hU0]
    linarith
  · have hUpos : 0 < (2 / 3) * Utot := by
      have hgt : 0 < Utot := lt_of_le_of_ne hUtot_nn (Ne.symm hU0)
      linarith
    let idx := (Finset.univ : Finset (Fin 3 × Sign4 × Fin 3))
    let α : ℝ := ∑ k ∈ idx, signEvenPart u μ k.2.1 (transversePlaneIdx μ k.2.2) k.1 ^ 2
    let β : ℝ := ∑ k ∈ idx, signOddPart u μ k.2.1 (transversePlaneIdx μ k.2.2) k.1 ^ 2
    let γ : ℝ := ∑ k ∈ idx,
      signEvenPart u μ k.2.1 (transversePlaneIdx μ k.2.2) k.1 *
        signOddPart u μ k.2.1 (transversePlaneIdx μ k.2.2) k.1
    have hcs : γ ^ 2 ≤ α * β :=
      Finset.sum_mul_sq_le_sq_mul_sq idx
        (fun k => signEvenPart u μ k.2.1 (transversePlaneIdx μ k.2.2) k.1)
        (fun k => signOddPart u μ k.2.1 (transversePlaneIdx μ k.2.2) k.1)
    rcases singleColor_dir_parseval V 0 ε hε μ p q with ⟨hp0, hd0⟩
    rcases singleColor_dir_parseval V 1 ε hε μ p q with ⟨hp1, hd1⟩
    rcases singleColor_dir_parseval V 2 ε hε μ p q with ⟨hp2, hd2⟩
    have hprod_expand : ∀ G : Fin 3 → Sign4 → Fin 3 → ℝ,
        (∑ k ∈ idx, G k.1 k.2.1 k.2.2) =
          (∑ σ : Sign4, ∑ j : Fin 3, G 0 σ j) +
          (∑ σ : Sign4, ∑ j : Fin 3, G 1 σ j) +
          (∑ σ : Sign4, ∑ j : Fin 3, G 2 σ j) := by
      intro G
      dsimp only [idx]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ c ∈ (Finset.univ : Finset (Fin 3)),
          (∑ x : Sign4 × Fin 3, G c x.1 x.2) = ∑ σ : Sign4, ∑ j : Fin 3, G c σ j :=
        fun c _ => Fintype.sum_prod_type _
      rw [Finset.sum_congr rfl hinner, Fin.sum_univ_three]
    have hα_exp : α = (∑ σ : Sign4, ∑ j : Fin 3, signEvenPart u μ σ (transversePlaneIdx μ j) 0 ^ 2) +
        (∑ σ : Sign4, ∑ j : Fin 3, signEvenPart u μ σ (transversePlaneIdx μ j) 1 ^ 2) +
        (∑ σ : Sign4, ∑ j : Fin 3, signEvenPart u μ σ (transversePlaneIdx μ j) 2 ^ 2) :=
      hprod_expand (fun c σ j => signEvenPart u μ σ (transversePlaneIdx μ j) c ^ 2)
    have hβ_exp : β = (∑ σ : Sign4, ∑ j : Fin 3, signOddPart u μ σ (transversePlaneIdx μ j) 0 ^ 2) +
        (∑ σ : Sign4, ∑ j : Fin 3, signOddPart u μ σ (transversePlaneIdx μ j) 1 ^ 2) +
        (∑ σ : Sign4, ∑ j : Fin 3, signOddPart u μ σ (transversePlaneIdx μ j) 2 ^ 2) :=
      hprod_expand (fun c σ j => signOddPart u μ σ (transversePlaneIdx μ j) c ^ 2)
    have hγ_exp : γ =
        (∑ σ : Sign4, ∑ j : Fin 3,
          signEvenPart u μ σ (transversePlaneIdx μ j) 0 *
            signOddPart u μ σ (transversePlaneIdx μ j) 0) +
        (∑ σ : Sign4, ∑ j : Fin 3,
          signEvenPart u μ σ (transversePlaneIdx μ j) 1 *
            signOddPart u μ σ (transversePlaneIdx μ j) 1) +
        (∑ σ : Sign4, ∑ j : Fin 3,
          signEvenPart u μ σ (transversePlaneIdx μ j) 2 *
            signOddPart u μ σ (transversePlaneIdx μ j) 2) :=
      hprod_expand (fun c σ j =>
        signEvenPart u μ σ (transversePlaneIdx μ j) c *
          signOddPart u μ σ (transversePlaneIdx μ j) c)
    have hU_exp : Utot = (∑ σ : Sign4, ∑ pl : Fin 6, u σ pl 0 ^ 2) +
        (∑ σ : Sign4, ∑ pl : Fin 6, u σ pl 1 ^ 2) +
        (∑ σ : Sign4, ∑ pl : Fin 6, u σ pl 2 ^ 2) := by
      dsimp [Utot]
      simp only [Fin.sum_univ_three, Finset.sum_add_distrib]
    have hL_exp : (∑ σ : Sign4, ∑ pl : Fin 6, ∑ c : Fin 3, chiralLocalTest u p q σ μ pl c ^ 2) =
        (∑ σ : Sign4, ∑ pl : Fin 6, chiralLocalTest u p q σ μ pl 0 ^ 2) +
        (∑ σ : Sign4, ∑ pl : Fin 6, chiralLocalTest u p q σ μ pl 1 ^ 2) +
        (∑ σ : Sign4, ∑ pl : Fin 6, chiralLocalTest u p q σ μ pl 2 ^ 2) := by
      simp only [Fin.sum_univ_three, Finset.sum_add_distrib]
    have hαβ : α + β = Utot / 2 := by
      rw [hα_exp, hβ_exp, hU_exp]
      dsimp only [u]
      linarith
    have hdir : (∑ σ : Sign4, ∑ pl : Fin 6, ∑ c : Fin 3, chiralLocalTest u p q σ μ pl c ^ 2) =
        (Utot / 2 + α) * p μ ^ 2 + (Utot / 2) * q μ ^ 2 + 4 * γ * p μ * q μ := by
      rw [hL_exp, hα_exp, hγ_exp, hU_exp]
      dsimp only [u]
      rw [hd0, hd1, hd2]
      ring
    rw [hdir]
    exact seven_sixths_sos_step Utot α β γ (p μ) (q μ) hUpos hαβ hcs

private theorem sum16_inner24_split (Y X : Sign4 → Fin 4 → Fin 6 → Fin 3 → ℝ) :
    (∑ σ : Sign4, ∑ μ : Fin 4, ∑ pl : Fin 6, ∑ c : Fin 3, Y σ μ pl c * X σ μ pl c) =
      (∑ σ : Sign4, ∑ μ : Fin 4, ∑ pl : Fin 6, ∑ c : Fin 3,
        projKer24 (Y σ) μ pl c * projKer24 (X σ) μ pl c) +
      (∑ σ : Sign4, ∑ μ : Fin 4, ∑ pl : Fin 6, ∑ c : Fin 3,
        projDisc24 (Y σ) μ pl c * projDisc24 (X σ) μ pl c) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [projKer24, projDisc24, divRow24, biaRow24,
    Fin.sum_univ_four, Fin.sum_univ_six, Fin.sum_univ_three]
  ring

private theorem sum16_inner24_sq_le (Y X : Sign4 → Fin 4 → Fin 6 → Fin 3 → ℝ) :
    (∑ σ : Sign4, ∑ μ : Fin 4, ∑ pl : Fin 6, ∑ c : Fin 3, Y σ μ pl c * X σ μ pl c) ^ 2 ≤
      (∑ σ : Sign4, normSq24 (Y σ)) * (∑ σ : Sign4, normSq24 (X σ)) := by
  let idx := (Finset.univ : Finset (Sign4 × Fin 4 × Fin 6 × Fin 3))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq idx
    (fun k => Y k.1 k.2.1 k.2.2.1 k.2.2.2)
    (fun k => X k.1 k.2.1 k.2.2.1 k.2.2.2)
  have hY : (∑ k ∈ idx, Y k.1 k.2.1 k.2.2.1 k.2.2.2 ^ 2) = ∑ σ : Sign4, normSq24 (Y σ) := by
    dsimp [idx, normSq24]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun μ _ => Fintype.sum_prod_type _
  have hX : (∑ k ∈ idx, X k.1 k.2.1 k.2.2.1 k.2.2.2 ^ 2) = ∑ σ : Sign4, normSq24 (X σ) := by
    dsimp [idx, normSq24]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun μ _ => Fintype.sum_prod_type _
  have hFG : (∑ k ∈ idx, Y k.1 k.2.1 k.2.2.1 k.2.2.2 * X k.1 k.2.1 k.2.2.1 k.2.2.2) =
      ∑ σ : Sign4, ∑ μ : Fin 4, ∑ pl : Fin 6, ∑ c : Fin 3, Y σ μ pl c * X σ μ pl c := by
    dsimp [idx]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun μ _ => Fintype.sum_prod_type _
  rwa [hY, hX, hFG] at hcs

/-- Longitudinal-symmetric chiral `A_μ` pairing `(1/16) ∑_σ ⟨u_L_avg ⊕ u_T, X_μ⟩`. -/
noncomputable def chiralVecA (u : Sign4 → Fin 6 → Fin 3 → ℝ)
    (X : Sign4 → Fin 4 → Fin 6 → Fin 3 → ℝ) (μ : Fin 4) : ℝ :=
  (1 / 16) * ∑ σ : Sign4, ∑ pl : Fin 6, ∑ c : Fin 3,
    (match isLongitudinalPlane μ pl with
     | true => (u σ pl c + u (flipSign4 σ μ) pl c) / 2
     | false => u σ pl c) * X σ μ pl c

/-- Transverse-signed chiral `B_μ` pairing `(1/16) ∑_{σ, pl ∉ L_μ} sign(σ_μ) ⟨u_pl, X_{μ,pl}⟩`. -/
noncomputable def chiralVecB (u : Sign4 → Fin 6 → Fin 3 → ℝ)
    (X : Sign4 → Fin 4 → Fin 6 → Fin 3 → ℝ) (μ : Fin 4) : ℝ :=
  (1 / 16) * ∑ σ : Sign4, ∑ pl : Fin 6, ∑ c : Fin 3,
    (match isLongitudinalPlane μ pl with
     | true => 0
     | false => signBitReal (signAt σ μ) * u σ pl c) * X σ μ pl c

/-- **Parameter-Free `7 / 9` Single-Chiral Local Lattice Kato Theorem (`Theorem LB.113(2)`)**:
Let `V` be any 16-corner field at a site of `ℤ⁴` with normalized `ε`-chiral norm
`(1 / 16) ∑_σ ‖chiralEps ε V σ‖² ≤ 1` (`ε² = 1`), and let `X` be any 16-corner 24-slot derivative
tensor with `D := (1 / 16) ∑_σ normSq24 (X σ)` and `R := (1 / 16) ∑_σ residualSq24 (X σ)`. Then
`‖A_ε‖² + ‖B_ε‖² ≤ (7 / 6) * (√(2 / 3) * √(D - R / 3) + √R / 3)²`
(in particular `‖A_ε‖² + ‖B_ε‖² ≤ (7 / 9) D` when `R = 0`). -/
theorem chiral_local_kato_seven_ninths (V : Sign4 → Fin 6 → Fin 3 → ℝ)
    (ε : ℝ) (hε : ε ^ 2 = 1)
    (hu_norm : (1 / 16 : ℝ) *
      (∑ σ : Sign4, ∑ pl : Fin 6, ∑ c : Fin 3, chiralEps ε V σ pl c ^ 2) ≤ 1)
    (X : Sign4 → Fin 4 → Fin 6 → Fin 3 → ℝ) :
    let u := chiralEps ε V
    let D := (1 / 16 : ℝ) * ∑ σ : Sign4, normSq24 (X σ)
    let R := (1 / 16 : ℝ) * ∑ σ : Sign4, residualSq24 (X σ)
    (∑ μ : Fin 4, (chiralVecA u X μ ^ 2 + chiralVecB u X μ ^ 2)) ≤
      (7 / 6) * (Real.sqrt (2 / 3) * Real.sqrt (D - R / 3) + Real.sqrt R / 3) ^ 2 := by
  intro u D R
  let A := chiralVecA u X
  let B := chiralVecB u X
  let S := ∑ μ : Fin 4, (A μ ^ 2 + B μ ^ 2)
  let K := Real.sqrt (2 / 3) * Real.sqrt (D - R / 3) + Real.sqrt R / 3
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun μ _ => by positivity
  by_cases hS0 : S = 0
  · change S ≤ (7 / 6) * K ^ 2
    rw [hS0]
    positivity
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    let T := chiralLocalTest u A B
    have hpair : (1 / 16 : ℝ) *
        (∑ σ : Sign4, ∑ μ : Fin 4, ∑ pl : Fin 6, ∑ c : Fin 3, T σ μ pl c * X σ μ pl c) = S := by
      have hμ : ∀ μ : Fin 4,
          A μ ^ 2 + B μ ^ 2 =
            (1 / 16 : ℝ) * ∑ σ : Sign4, ∑ pl : Fin 6, ∑ c : Fin 3, T σ μ pl c * X σ μ pl c := by
        intro μ
        have hlin : ∀ σ : Sign4, ∀ pl : Fin 6, ∀ c : Fin 3,
            T σ μ pl c * X σ μ pl c =
              A μ * ((match isLongitudinalPlane μ pl with
                | true => (u σ pl c + u (flipSign4 σ μ) pl c) / 2
                | false => u σ pl c) * X σ μ pl c) +
              B μ * ((match isLongitudinalPlane μ pl with
                | true => 0
                | false => signBitReal (signAt σ μ) * u σ pl c) * X σ μ pl c) := by
          intro σ pl c
          dsimp only [T, chiralLocalTest]
          cases isLongitudinalPlane μ pl <;> ring
        simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum]
        dsimp only [A, B, chiralVecA, chiralVecB]
        ring
      have hsum_μ : S = ∑ μ : Fin 4,
          (1 / 16 : ℝ) * ∑ σ : Sign4, ∑ pl : Fin 6, ∑ c : Fin 3, T σ μ pl c * X σ μ pl c :=
        Finset.sum_congr rfl fun μ _ => hμ μ
      rw [hsum_μ, ← Finset.mul_sum, Finset.sum_comm]
    have hT_un : (∑ σ : Sign4, normSq24 (T σ)) ≤ 16 * ((7 / 6) * S) := by
      have h76 := chiralLocalTest_unproj_le_seven_sixths V ε hε A B
      have hU16 : (∑ σ : Sign4, ∑ pl : Fin 6, ∑ c : Fin 3, u σ pl c ^ 2) ≤ 16 := by
        dsimp [u]; linarith
      have hAB_nn : 0 ≤ (7 / 6 : ℝ) * S := by positivity
      calc (∑ σ : Sign4, normSq24 (T σ))
          ≤ (7 / 6) * S * (∑ σ : Sign4, ∑ pl : Fin 6, ∑ c : Fin 3, u σ pl c ^ 2) := h76
        _ ≤ (7 / 6) * S * 16 := mul_le_mul_of_nonneg_left hU16 hAB_nn
        _ = 16 * ((7 / 6) * S) := by ring
    rcases chiralLocalTest_proj_normSq_eq V ε hε A B with ⟨hT_disc, hT_ker⟩
    have hX_disc : (∑ σ : Sign4, normSq24 (projDisc24 (X σ))) = 16 * (R / 3) := by
      dsimp [R]
      have hd : (∑ σ : Sign4, normSq24 (projDisc24 (X σ))) =
          (∑ σ : Sign4, residualSq24 (X σ)) / 3 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun σ _ => (deriv24_orthog_decomp _).1
      rw [hd]; ring
    have hX_ker : (∑ σ : Sign4, normSq24 (projKer24 (X σ))) = 16 * (D - R / 3) := by
      dsimp [D, R]
      have hk : (∑ σ : Sign4, normSq24 (projKer24 (X σ))) =
          (∑ σ : Sign4, normSq24 (X σ)) - (∑ σ : Sign4, residualSq24 (X σ)) / 3 := by
        rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun σ _ => (deriv24_orthog_decomp _).2
      rw [hk]; ring
    have hDR_nn : 0 ≤ D - R / 3 := by
      have hk_nn : 0 ≤ ∑ σ : Sign4, normSq24 (projKer24 (X σ)) :=
        Finset.sum_nonneg fun σ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            sq_nonneg _
      linarith
    have hR_nn : 0 ≤ R := by
      dsimp [R]
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun σ _ => ?_)
      unfold residualSq24
      positivity
    rw [sum16_inner24_split T X] at hpair
    let Ik := ∑ σ : Sign4, ∑ μ : Fin 4, ∑ pl : Fin 6, ∑ c : Fin 3,
      projKer24 (T σ) μ pl c * projKer24 (X σ) μ pl c
    let Id := ∑ σ : Sign4, ∑ μ : Fin 4, ∑ pl : Fin 6, ∑ c : Fin 3,
      projDisc24 (T σ) μ pl c * projDisc24 (X σ) μ pl c
    have hIk_sq := sum16_inner24_sq_le (fun σ => projKer24 (T σ)) (fun σ => projKer24 (X σ))
    have hId_sq := sum16_inner24_sq_le (fun σ => projDisc24 (T σ)) (fun σ => projDisc24 (X σ))
    rw [hT_ker, hX_ker] at hIk_sq
    rw [hT_disc, hX_disc] at hId_sq
    have hIk_le : Ik ≤ 16 * (Real.sqrt ((7 / 6) * S) *
        (Real.sqrt (2 / 3) * Real.sqrt (D - R / 3))) := by
      have h1 : Ik ^ 2 ≤ ((2 / 3) * (16 * ((7 / 6) * S))) * (16 * (D - R / 3)) := by
        refine le_trans hIk_sq (mul_le_mul_of_nonneg_right ?_ (by linarith))
        linarith
      have h2 : (16 * (Real.sqrt ((7 / 6) * S) *
          (Real.sqrt (2 / 3) * Real.sqrt (D - R / 3)))) ^ 2 =
          ((2 / 3) * (16 * ((7 / 6) * S))) * (16 * (D - R / 3)) := by
        have hs1 : (Real.sqrt ((7 / 6) * S)) ^ 2 = (7 / 6) * S := Real.sq_sqrt (by positivity)
        have hs2 : (Real.sqrt (2 / 3)) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
        have hs3 : (Real.sqrt (D - R / 3)) ^ 2 = D - R / 3 := Real.sq_sqrt hDR_nn
        rw [mul_pow, mul_pow, mul_pow, hs1, hs2, hs3]
        ring
      rw [← h2] at h1
      exact le_of_sq_le_sq h1 (by positivity)
    have hId_le : Id ≤ 16 * (Real.sqrt ((7 / 6) * S) * (Real.sqrt R / 3)) := by
      have h1 : Id ^ 2 ≤ ((16 * ((7 / 6) * S)) / 3) * (16 * (R / 3)) := by
        refine le_trans hId_sq (mul_le_mul_of_nonneg_right ?_ (by positivity))
        linarith
      have h2 : (16 * (Real.sqrt ((7 / 6) * S) * (Real.sqrt R / 3))) ^ 2 =
          ((16 * ((7 / 6) * S)) / 3) * (16 * (R / 3)) := by
        have hs1 : (Real.sqrt ((7 / 6) * S)) ^ 2 = (7 / 6) * S := Real.sq_sqrt (by positivity)
        have hs2 : (Real.sqrt R) ^ 2 = R := Real.sq_sqrt hR_nn
        rw [mul_pow, mul_pow, div_pow, hs1, hs2]
        ring
      rw [← h2] at h1
      exact le_of_sq_le_sq h1 (by positivity)
    have hS_bound : S ≤ Real.sqrt ((7 / 6) * S) * K := by
      change (1 / 16 : ℝ) * (Ik + Id) = S at hpair
      dsimp only [K]
      linarith
    have hS_sq : S * S ≤ ((7 / 6) * S) * K ^ 2 := by
      have hmul := mul_self_le_mul_self hS_nn hS_bound
      have hs1 : Real.sqrt ((7 / 6) * S) * Real.sqrt ((7 / 6) * S) = (7 / 6) * S :=
        Real.mul_self_sqrt (by positivity)
      have hrhs_eq : (Real.sqrt ((7 / 6) * S) * K) * (Real.sqrt ((7 / 6) * S) * K) =
          ((7 / 6) * S) * K ^ 2 := by
        calc (Real.sqrt ((7 / 6) * S) * K) * (Real.sqrt ((7 / 6) * S) * K)
            = (Real.sqrt ((7 / 6) * S) * Real.sqrt ((7 / 6) * S)) * K ^ 2 := by ring
          _ = ((7 / 6) * S) * K ^ 2 := by rw [hs1]
      rwa [hrhs_eq] at hmul
    have hcancel : S * S ≤ S * ((7 / 6) * K ^ 2) := by linarith
    exact le_of_mul_le_mul_left hcancel hS_pos

/-! ### 5. Exact Plaquette-Local Sharpness Witnesses for `7 / 9` and `4 / 5` -/

private noncomputable def witness79_f0 (s0 _ : Fin 2) : Fin 3 → ℝ
  | 0 => Real.sqrt 2 + 2 * signBitReal s0
  | _ => 0

private noncomputable def witness79_f3 (_ _ : Fin 2) : Fin 3 → ℝ
  | 0 => Real.sqrt 2
  | _ => 0

private def witness_zero (_ _ : Fin 2) (_ : Fin 3) : ℝ := 0

private noncomputable def witness79_p : Fin 4 → ℝ
  | 0 => Real.sqrt 2
  | _ => 0

private def witness79_q : Fin 4 → ℝ
  | 0 => 1
  | _ => 0

/-- **Exact Sharpness Witness for `7 / 6` (Unprojected) and `7 / 9` (Projected) (`Theorem LB.113(2)`)**:
Explicit plaquette-local 16-corner field `V` and nonzero covectors `(p, q)` attaining `(7 / 6)`
unprojected and `(7 / 9)` projected norm ratios. -/
theorem chiral_local_kato_sharp_witness_seven_ninths :
    ∃ (V : Sign4 → Fin 6 → Fin 3 → ℝ) (p q : Fin 4 → ℝ),
      IsPlaquetteSignField4 V ∧
      (0 < (∑ μ : Fin 4, (p μ ^ 2 + q μ ^ 2)) *
        (∑ σ : Sign4, ∑ pl : Fin 6, ∑ c : Fin 3, chiralEps 1 V σ pl c ^ 2)) ∧
      (∑ σ : Sign4, normSq24 (chiralLocalTest (chiralEps 1 V) p q σ)) =
        (7 / 6) * (∑ μ : Fin 4, (p μ ^ 2 + q μ ^ 2)) *
          (∑ σ : Sign4, ∑ pl : Fin 6, ∑ c : Fin 3, chiralEps 1 V σ pl c ^ 2) ∧
      (∑ σ : Sign4, normSq24 (projKer24 (chiralLocalTest (chiralEps 1 V) p q σ))) =
        (7 / 9) * (∑ μ : Fin 4, (p μ ^ 2 + q μ ^ 2)) *
          (∑ σ : Sign4, ∑ pl : Fin 6, ∑ c : Fin 3, chiralEps 1 V σ pl c ^ 2) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_4 : Real.sqrt 2 ^ 4 = 4 := by
    calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hs2]; norm_num
  let V := plaquetteSignFieldOfAxes witness79_f0 witness_zero witness_zero
    witness79_f3 witness_zero witness_zero
  have hV : IsPlaquetteSignField4 V := isPlaquetteSignField4_of_axes _ _ _ _ _ _
  have hD : (∑ μ : Fin 4, (witness79_p μ ^ 2 + witness79_q μ ^ 2)) *
      (∑ σ : Sign4, ∑ pl : Fin 6, ∑ c : Fin 3, chiralEps 1 V σ pl c ^ 2) = 288 := by
    dsimp only [V]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_six,
      Fin.sum_univ_three, chiralEps, hodgeDualIdx, plaquetteSignFieldOfAxes,
      witness79_f0, witness79_f3, witness_zero, witness79_p, witness79_q, signBitReal]
    ring_nf
    try rw [hs2_4]
    try rw [hs2]
    norm_num
  have hU : (∑ σ : Sign4, normSq24 (chiralLocalTest (chiralEps 1 V) witness79_p witness79_q σ)) =
      336 := by
    dsimp only [V]
    simp only [normSq24, chiralLocalTest, isLongitudinalPlane, flipSign4, flipBit,
      signAt, signBitReal, chiralEps, hodgeDualIdx, plaquetteSignFieldOfAxes,
      witness79_f0, witness79_f3, witness_zero, witness79_p, witness79_q,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_six,
      Fin.sum_univ_three]
    ring_nf
    try rw [hs2_4]
    try rw [hs2]
    norm_num
  rcases chiralLocalTest_proj_normSq_eq V 1 (by norm_num) witness79_p witness79_q with ⟨_, hker⟩
  refine ⟨V, witness79_p, witness79_q, hV, ?_, ?_, ?_⟩
  · linarith
  · rw [mul_assoc, hD, hU]; norm_num
  · rw [hker, mul_assoc, hD, hU]; norm_num

private noncomputable def witness45_f0 (_ _ : Fin 2) : Fin 3 → ℝ
  | 0 => Real.sqrt 3
  | _ => 0

private def witness45_f4 (s3 _ : Fin 2) : Fin 3 → ℝ
  | 0 => -signBitReal s3
  | _ => 0

private def witness45_f5 (_ s2 : Fin 2) : Fin 3 → ℝ
  | 0 => -signBitReal s2
  | _ => 0

private noncomputable def witness45_p : Fin 4 → ℝ
  | 0 => Real.sqrt 3
  | _ => 0

private def witness45_q : Fin 4 → ℝ
  | 2 => 1
  | 3 => -1
  | _ => 0

/-- **Unsplit Local Kato `4 / 5` Lower Witness (`115206Z` / `Theorem LB.113(2)`)**:
Explicit plaquette-local 16-corner field `V` and nonzero covectors `(p, q)` attaining
`∑_σ ‖projKer24 (chiralLocalTest V p q σ)‖² = (4 / 5) (‖p‖² + ‖q‖²) ∑_σ ‖V‖²`
(strictly larger than the `7 / 9` single-chiral maximum). -/
theorem unsplit_local_kato_lower_witness_four_fifths :
    ∃ (V : Sign4 → Fin 6 → Fin 3 → ℝ) (p q : Fin 4 → ℝ),
      IsPlaquetteSignField4 V ∧
      (0 < (∑ μ : Fin 4, (p μ ^ 2 + q μ ^ 2)) *
        (∑ σ : Sign4, ∑ pl : Fin 6, ∑ c : Fin 3, V σ pl c ^ 2)) ∧
      (∑ σ : Sign4, normSq24 (projKer24 (chiralLocalTest V p q σ))) =
        (4 / 5) * (∑ μ : Fin 4, (p μ ^ 2 + q μ ^ 2)) *
          (∑ σ : Sign4, ∑ pl : Fin 6, ∑ c : Fin 3, V σ pl c ^ 2) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_4 : Real.sqrt 3 ^ 4 = 9 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hs3]; norm_num
  let V := plaquetteSignFieldOfAxes witness45_f0 witness_zero witness_zero
    witness_zero witness45_f4 witness45_f5
  have hV : IsPlaquetteSignField4 V := isPlaquetteSignField4_of_axes _ _ _ _ _ _
  have hD : (∑ μ : Fin 4, (witness45_p μ ^ 2 + witness45_q μ ^ 2)) *
      (∑ σ : Sign4, ∑ pl : Fin 6, ∑ c : Fin 3, V σ pl c ^ 2) = 400 := by
    dsimp only [V]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_six,
      Fin.sum_univ_three, plaquetteSignFieldOfAxes, witness45_f0, witness45_f4, witness45_f5,
      witness_zero, witness45_p, witness45_q, signBitReal]
    ring_nf
    try rw [hs3_4]
    try rw [hs3]
    norm_num
  have hk : (∑ σ : Sign4, normSq24 (projKer24 (chiralLocalTest V witness45_p witness45_q σ))) =
      (∑ σ : Sign4, normSq24 (chiralLocalTest V witness45_p witness45_q σ)) -
        (∑ σ : Sign4, residualSq24 (chiralLocalTest V witness45_p witness45_q σ)) / 3 := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ => (deriv24_orthog_decomp _).2
  have hK : (∑ σ : Sign4, normSq24 (projKer24 (chiralLocalTest V witness45_p witness45_q σ))) =
      320 := by
    rw [hk]
    dsimp only [V]
    simp only [normSq24, residualSq24, divRow24, biaRow24, chiralLocalTest,
      isLongitudinalPlane, flipSign4, flipBit, signAt, signBitReal, plaquetteSignFieldOfAxes,
      witness45_f0, witness45_f4, witness45_f5, witness_zero, witness45_p, witness45_q,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_six,
      Fin.sum_univ_three]
    ring_nf
    try rw [hs3_4]
    try rw [hs3]
    norm_num
  refine ⟨V, witness45_p, witness45_q, hV, ?_, ?_⟩
  · linarith
  · rw [mul_assoc, hD, hK]; norm_num

end TruthMines.Results.YangMills4DStationaryGap
