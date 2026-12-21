-- SPDX-License-Identifier: MIT
import TruthMines.Core.NumberTheory.AdelicPlaceCharges
import TruthMines.Core.NumberTheory.SurfaceSieve.ProjectiveTangent
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Campana orbifold points on projective space with a smooth plane cubic boundary

Let `F ∈ ℤ[X₀, X₁, X₂]` be a homogeneous cubic form whose projective zero locus
`D_F = {F = 0} ⊂ ℙ²` is smooth over `ℚ̄` (`SmoothCubic F`). For an integer weight `m ≥ 2`,
we count projective points `[x₀ : x₁ : x₂] ∈ ℙ²(ℚ)` represented by primitive integer triples
`(x₀, x₁, x₂) ∈ ℤ³` (`IsPrimitiveP2 x`) of naive projective height
`max(|x₀|, |x₁|, |x₂|) ≤ B` (`SmallP2 B x`) for which `F(x₀, x₁, x₂)` is `m`-full
(`IsMFull m (eval x F)`), outside the finite union of `ℚ`-rational flex tangent lines of
`D_F` (`OffFlexLines F x`).

No coefficient-primitivity assumption is imposed on `F` in the arithmetic counting theorems.
When `F` is primitive (content `gcd(coeffs(F)) = 1`, so no prime divides every coefficient of
`F`), `{F = 0} ⊂ ℙ²_ℤ` is the flat Zariski-closure integral model `𝓓_F` of `D_F ⊂ ℙ²_ℚ` with
no vertical components over `Spec ℤ` (Pieropan–Smeets–Tanimoto–Várilly-Alvarado, *Proc. London
Math. Soc.* **123**(1) (2021), §3.2, Definition 3.4); for primitive `x ∈ ℤ³`, `v_p(F(x))` is
then the exact local intersection multiplicity `n_p(𝓓_F, [x])`, so `IsMFull m (eval x F)` is
literally the Campana `ℤ`-point condition on `(ℙ²_ℤ, (1 - 1/m) 𝓓_F)`.

This module sets up the coordinate model, permutations across the three standard affine charts
`xᵢ ≠ 0`, `v`-adic unit-sphere and `m`-full valuation lemmas, nonvanishing of `F` on arbitrary
rational lines in `ℙ²`, and the `O_{F, ε}(B^{1 + ε})` bound `cubic_zero_locus_bound` on the
boundary curve `{F = 0}` itself.
-/

open Real Finset Filter MvPolynomial NumberField
  TruthMines.Core.NumberTheory.AdelicPlaceCharges
  TruthMines.Core.NumberTheory.SurfaceSieve
  TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian
  TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Arith.Gauge
open scoped Classical
noncomputable section

namespace TruthMines.PlaneCubicCampana

abbrev CubicForm := MvPolynomial (Fin 3) ℤ
abbrev PointP2 := Fin 3 → ℤ
abbrev Perm3 := Equiv.Perm (Fin 3)

/-- Embedding of the three projective coordinates `(0, 1, 3)` into `SurfaceSieve.Point`
(`Fin 4 → ℤ`), reserving slot `2` for the cubic value `F(x₀, x₁, x₂)`. -/
def baseIdx : Fin 3 → Fin 4 := ![0, 1, 3]

lemma baseIdx_injective : Function.Injective baseIdx := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [baseIdx] at h ⊢

lemma baseIdx_ne_two (i : Fin 3) : baseIdx i ≠ 2 := by
  fin_cases i <;> decide

/-- Extract the three homogeneous coordinates `(z 0, z 1, z 3)` from `z : Point`. -/
def baseVec (z : Point) : PointP2 := fun i => z (baseIdx i)

/-- Embed `x : PointP2` into `SurfaceSieve.Point` as `![x 0, x 1, eval x F, x 2]`. -/
def toSievePoint (F : CubicForm) (x : PointP2) : Point :=
  ![x 0, x 1, eval x F, x 2]

/-- Affine coordinates `(x₀ / x₂, x₁ / x₂, 1)` over a field `R`. -/
def baseFrame (z : Point) (R : Type) [Field R] : Fin 3 → R :=
  fun i => (z (baseIdx i) : R) / (z 3 : R)

/-- Zeroing slot `2` preserves the three projective coordinates and affine projections. -/
def zeroTwo (z : Point) : Point :=
  fun j => if j = 2 then 0 else z j

/-- Evaluation of an integer polynomial in `3` variables over any commutative ring `R`. -/
def cValue {R : Type} [CommRing R] (G : CubicForm) (u : Fin 3 → R) : R :=
  eval u (MvPolynomial.map (Int.castRingHom R) G)

/-- Lift a `3`-variable form into `Fin 4` along the projective slots `(0, 1, 3)`. -/
def liftCubic (G : CubicForm) : Form :=
  rename baseIdx G

/-- Non-singularity of the projective plane cubic `{F = 0} ⊂ ℙ²` over `ℚ̄`. -/
def SmoothCubic (F : CubicForm) : Prop :=
  ProjectiveSmooth F

/-- An integer `n` is `m`-full (`m`-powerful) if every prime `p` dividing `n` satisfies
`p^m ∣ n` (with `n = 0` included, corresponding to boundary points on `{F = 0}`). -/
def IsMFull (m : ℕ) (n : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p : ℤ) ∣ n → ((p : ℤ) ^ m) ∣ n

/-- Primitive homogeneous integer coordinates in `ℤ³`: `gcd(|x₀|, |x₁|, |x₂|) = 1`. -/
def IsPrimitiveP2 (x : PointP2) : Prop :=
  (univ : Finset (Fin 3)).gcd (fun i => (x i).natAbs) = 1

/-- Naive projective height bound `max(|x₀|, |x₁|, |x₂|) ≤ B` on primitive coordinates. -/
def SmallP2 (B : ℕ) (x : PointP2) : Prop :=
  ∀ i : Fin 3, (x i).natAbs ≤ B

/-- Pairwise distinctness in `ℙ²(ℚ)` under `ℚˣ`-scaling. -/
def ProjectiveSeparatedP2 (s : Finset PointP2) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s,
    (∃ c : ℚ, c ≠ 0 ∧ ∀ i : Fin 3, (x i : ℚ) = c * (y i : ℚ)) → x = y

/-- A nonzero integer dual vector `a ∈ ℤ³ \ {0}` defines a `ℚ`-rational flex tangent line
`{∑ aᵢ xᵢ = 0} ⊂ ℙ²` of `{F = 0}` if the restriction of `F` to `{∑ aᵢ xᵢ = 0}` is a
rational scalar multiple `c · ℓ(x)³` of the cube of a `ℚ`-rational linear form `ℓ`. -/
def IsFlexLine (F : CubicForm) (a : Fin 3 → ℤ) : Prop :=
  a ≠ 0 ∧ ∃ (c : ℚ) (l : Fin 3 → ℚ),
    ∀ x : Fin 3 → ℚ, (∑ i : Fin 3, (a i : ℚ) * x i = 0) →
      cValue F x = c * (∑ i : Fin 3, l i * x i) ^ 3

/-- Exclusion of the finite union (at most `9` lines) of `ℚ`-rational flex tangent lines
of `{F = 0}`, which removes all accumulating rational lines of `(ℙ², (1 - 1/m) D_F)`. -/
def OffFlexLines (F : CubicForm) (x : PointP2) : Prop :=
  ∀ a : Fin 3 → ℤ, IsFlexLine F a → ∑ i : Fin 3, a i * x i ≠ 0

/-- Open affine chart `z 3 = x₂ ≠ 0` away from `{F = 0}` and away from `ℚ`-rational flex
tangent lines, packaged on `SurfaceSieve.Point` (`z 2 = F(x₀, x₁, x₂)`). -/
structure ChartCampana (F : CubicForm) (m B : ℕ) (z : Point) : Prop where
  prim : IsPrimitiveP2 (baseVec z)
  small : SmallP2 B (baseVec z)
  last : z 3 ≠ 0
  f_eq : z 2 = eval (baseVec z) F
  f_ne : z 2 ≠ 0
  mfull : IsMFull m (z 2)
  off : OffFlexLines F (baseVec z)

/-! ## Basic properties of `toSievePoint`, `zeroTwo`, `liftCubic`, and local valuations -/

@[simp] lemma baseVec_toSievePoint (F : CubicForm) (x : PointP2) :
    baseVec (toSievePoint F x) = x := by
  ext i
  fin_cases i <;> rfl

@[simp] lemma toSievePoint_two (F : CubicForm) (x : PointP2) :
    toSievePoint F x 2 = eval x F := rfl

@[simp] lemma toSievePoint_three (F : CubicForm) (x : PointP2) :
    toSievePoint F x 3 = x 2 := rfl

lemma toSievePoint_injective (F : CubicForm) : Function.Injective (toSievePoint F) := by
  intro x y h
  rw [← baseVec_toSievePoint F x, ← baseVec_toSievePoint F y, h]

@[simp] lemma zeroTwo_base (z : Point) (i : Fin 3) :
    zeroTwo z (baseIdx i) = z (baseIdx i) := by
  simp [zeroTwo, baseIdx_ne_two i]

lemma zeroTwo_small {B : ℕ} {z : Point} (h : SmallP2 B (baseVec z)) : Small B (zeroTwo z) := by
  intro j
  fin_cases j
  · exact h 0
  · exact h 1
  · simp [zeroTwo]
  · exact h 2

lemma zeroTwo_proj (z : Point) : proj (zeroTwo z) = proj z := by
  ext i
  fin_cases i <;> simp [proj, frame, zeroTwo]

lemma zeroTwo_planeImage (z : Point) (R : Type) [Field R] :
    planeImage (zeroTwo z) R = planeImage z R := by
  ext i
  fin_cases i <;> simp [planeImage, frame, ax, zeroTwo]

lemma zeroTwo_frame_eq_of_planeImage {x y : Point} {R : Type} [Field R]
    (hx : (x 3 : R) ≠ 0) (hy : (y 3 : R) ≠ 0)
    (he : planeImage x R = planeImage y R) :
    frame (zeroTwo x) R = frame (zeroTwo y) R := by
  ext j
  fin_cases j
  · simpa [planeImage, ax, frame, zeroTwo] using congrFun he 0
  · simpa [planeImage, ax, frame, zeroTwo] using congrFun he 1
  · simp [frame, zeroTwo]
  · simp [frame, zeroTwo, div_self hx, div_self hy]

lemma part_zeroTwo_cone (n : ℕ) (s : Finset Power) (v : Power → ℤ) (i : Fin 2) (z : Point) :
    part (cone n s v) (ax i) (zeroTwo z) = part (cone n s v) (ax i) z := by
  have hterm (m : Power) :
      eval (zeroTwo z) (pderiv (ax i) (coneTerm n m)) =
        eval z (pderiv (ax i) (coneTerm n m)) := by
    fin_cases i <;> simp [ax, coneTerm, pderiv_X, zeroTwo]
  simp [part, cone, map_sum, map_mul, hterm]

lemma eval_liftCubic (G : CubicForm) (z : Point) :
    eval z (liftCubic G) = eval (baseVec z) G := by
  rw [liftCubic, eval_rename]
  rfl

lemma eval_zeroTwo_liftCubic (G : CubicForm) (z : Point) :
    eval (zeroTwo z) (liftCubic G) = eval (baseVec z) G := by
  rw [eval_liftCubic]
  exact congrArg (fun u => eval u G) (funext (zeroTwo_base z))

lemma value_liftCubic {R : Type} [Field R] (G : CubicForm) (u : Vec R) :
    value (liftCubic G) u = cValue G (fun i => u (baseIdx i)) := by
  rw [value, liftCubic, map_rename, eval_rename, cValue]
  rfl

lemma pderiv_liftCubic_base (G : CubicForm) (j : Fin 3) :
    pderiv (baseIdx j) (liftCubic G) = liftCubic (pderiv j G) :=
  pderiv_rename baseIdx_injective j G

lemma pderiv_liftCubic_two (G : CubicForm) :
    pderiv 2 (liftCubic G) = 0 := by
  unfold liftCubic
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, rename_X, pderiv_mul, hp, zero_mul, zero_add]
    have hne : (2 : Fin 4) ≠ baseIdx j := (baseIdx_ne_two j).symm
    simp [pderiv_X, hne]

lemma part_liftCubic_base (G : CubicForm) (j : Fin 3) (z : Point) :
    part (liftCubic G) (baseIdx j) z = eval (baseVec z) (pderiv j G) := by
  rw [part, pderiv_liftCubic_base, eval_liftCubic]

lemma part_zeroTwo_liftCubic_base (G : CubicForm) (j : Fin 3) (z : Point) :
    part (liftCubic G) (baseIdx j) (zeroTwo z) = eval (baseVec z) (pderiv j G) := by
  rw [part_liftCubic_base]
  exact congrArg (fun u => eval u (pderiv j G)) (funext (zeroTwo_base z))

lemma IsPrimitiveP2.exists_ne_zero {x : PointP2} (hx : IsPrimitiveP2 x) :
    ∃ i : Fin 3, x i ≠ 0 := by
  by_contra! hzero
  have hgcd : (univ : Finset (Fin 3)).gcd (fun i => (x i).natAbs) = 0 :=
    Finset.gcd_eq_zero_iff.mpr fun i _ => by simp [hzero i]
  rw [hx] at hgcd
  exact one_ne_zero hgcd

lemma IsPrimitiveP2.unit_exists {x : PointP2} (hx : IsPrimitiveP2 x) (w : FinPlace ℚ) :
    ∃ r : Fin 3, w.abv (x r) = 1 := by
  by_contra! hnot
  let p : ℕ := w.resPrime.val
  have hp : p.Prime := w.resPrime.property
  have hdvd_all : ∀ r : Fin 3, p ∣ (x r).natAbs := by
    intro r
    rw [← Int.natCast_dvd]
    by_contra hnd
    have hcop : IsCoprime (p : ℤ) (x r) :=
      (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hnd
    exact hnot r (unit_coprime w hcop w.abv_resPrime_lt_one.ne)
  have hdvd_one : p ∣ 1 := by
    rw [← hx]
    exact Finset.dvd_gcd fun r _ => hdvd_all r
  exact hp.not_dvd_one hdvd_one

lemma IsMFull.step_mul_le {m : ℕ} {n : ℤ} (hm : IsMFull m n) (hn : n ≠ 0)
    (w : FinPlace ℚ) (hlt : w.abv (n : ℚ) < 1) :
    (m : ℝ) * step w.place ≤ -log (w.abv (n : ℚ)) := by
  let p : ℕ := w.resPrime.val
  have hp : p.Prime := w.resPrime.property
  have hdvd : (p : ℤ) ∣ n := by
    by_contra hnd
    have hcop : IsCoprime (p : ℤ) n :=
      (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hnd
    exact hlt.ne (unit_coprime w hcop w.abv_resPrime_lt_one.ne)
  have hpm : ((p : ℤ) ^ m) ∣ n := hm p hp hdvd
  have hord := ord_dvd w hn hpm
  have hstep := step_le_ord w hp.pos w.abv_resPrime_lt_one.ne
  have hpow_ord : ord w.place (((p : ℤ) ^ m : ℤ) : ℚ) = (m : ℝ) * ord w.place (p : ℚ) := by
    unfold ord
    push_cast
    rw [map_pow, log_pow]
    ring
  rw [hpow_ord] at hord
  exact (mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg m)).trans hord

/-! ## Homogeneity, Euler identity, coefficient growth, and coordinate permutations -/

lemma cValue_scale {R : Type} [CommRing R] {G : CubicForm} {n : ℕ}
    (h : G.IsHomogeneous n) (u : Fin 3 → R) (t : R) :
    cValue G (fun i => t * u i) = t ^ n * cValue G u :=
  scale_eval (h.map _) u t

lemma baseFrame_eq (z : Point) (R : Type) [Field R] :
    baseFrame z R = fun i => (z 3 : R)⁻¹ * (z (baseIdx i) : R) := by
  ext i
  rw [baseFrame, div_eq_mul_inv, mul_comm]

lemma baseFrame_rat (z : Point) (hz : z 3 ≠ 0) :
    baseFrame z ℚ = ![proj z 0, proj z 1, 1] := by
  have hz' : (z 3 : ℚ) ≠ 0 := by exact_mod_cast hz
  ext i
  fin_cases i <;> simp [baseFrame, baseIdx, proj, frame, div_self hz']

lemma cValue_baseFrame {G : CubicForm} {n : ℕ} (h : G.IsHomogeneous n)
    (z : Point) (R : Type) [Field R] :
    cValue G (baseFrame z R) = ((z 3 : R)⁻¹) ^ n * (eval (baseVec z) G : R) := by
  rw [baseFrame_eq, cValue_scale h]
  congr 1
  unfold cValue baseVec
  exact (map_eval (Int.castRingHom R) (fun i => z (baseIdx i)) G).symm

lemma euler_cubic_val {R : Type} [CommRing R] {F : CubicForm}
    (h : F.IsHomogeneous 3) (u : Fin 3 → R) :
    ∑ j : Fin 3, u j * cValue (pderiv j F) u = 3 * cValue F u := by
  have he := congrArg (fun P => cValue P u) h.sum_X_mul_pderiv
  simpa [cValue, map_sum, map_mul, map_X, eval_X, map_nsmul, nsmul_eq_mul] using he

/-- Coefficient envelope `1 + ∑ |F_m|` bounding `|F(x₀, x₁, x₂)|`. -/
def cubicSumCoeff (F : CubicForm) : ℕ :=
  1 + ∑ m ∈ F.support, (F.coeff m).natAbs

lemma cubicSumCoeff_pos (F : CubicForm) : 1 ≤ cubicSumCoeff F := by
  unfold cubicSumCoeff
  omega

lemma eval_cubic_natAbs_le {F : CubicForm} (h : F.IsHomogeneous 3)
    {M : ℕ} {x : PointP2} (hb : SmallP2 M x) :
    (eval x F).natAbs ≤ cubicSumCoeff F * M ^ 3 := by
  conv_lhs => rw [F.as_sum, map_sum]
  refine (Int.natAbs_sum_le _ _).trans ?_
  have hterm (m : Fin 3 →₀ ℕ) (hm : m ∈ F.support) :
      (eval x ((monomial m) (F.coeff m))).natAbs ≤ (F.coeff m).natAbs * M ^ 3 := by
    rw [eval_monomial, Int.natAbs_mul]
    refine Nat.mul_le_mul_left _ ?_
    have hdeg : m 0 + m 1 + m 2 = 3 := by
      have hd := h.degree_eq_sum_deg_support hm
      rw [sum_subset (subset_univ m.support) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
        Fin.sum_univ_three] at hd
      exact hd.symm
    rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three,
      Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_pow]
    calc
      (x 0).natAbs ^ m 0 * (x 1).natAbs ^ m 1 * (x 2).natAbs ^ m 2
          ≤ M ^ m 0 * M ^ m 1 * M ^ m 2 := by
            gcongr
            · exact hb 0
            · exact hb 1
            · exact hb 2
      _ = M ^ 3 := by rw [← pow_add, ← pow_add, hdeg]
  calc
    ∑ m ∈ F.support, (eval x ((monomial m) (F.coeff m))).natAbs
        ≤ ∑ m ∈ F.support, (F.coeff m).natAbs * M ^ 3 := sum_le_sum hterm
    _ = (∑ m ∈ F.support, (F.coeff m).natAbs) * M ^ 3 := (sum_mul _ _ _).symm
    _ ≤ cubicSumCoeff F * M ^ 3 := by
        refine Nat.mul_le_mul_right _ ?_
        unfold cubicSumCoeff
        omega

/-- Permute the three projective coordinates `(x₀, x₁, x₂)` along `e : Perm3`. -/
def permuteP2 (e : Perm3) (x : PointP2) : PointP2 :=
  fun i => x (e.symm i)

lemma permuteP2_injective (e : Perm3) : Function.Injective (permuteP2 e) := by
  intro x y h
  ext j
  simpa [permuteP2] using congrFun h (e j)

lemma eval_rename_permuteP2 (F : CubicForm) (e : Perm3) (x : PointP2) :
    eval (permuteP2 e x) (rename e F) = eval x F := by
  rw [eval_rename]
  have hcomp : permuteP2 e x ∘ e = x := by
    ext i
    simp [permuteP2]
  rw [hcomp]

lemma cValue_rename {R : Type} [CommRing R] (G : CubicForm) (e : Perm3) (u : Fin 3 → R) :
    cValue (rename e G) u = cValue G (u ∘ e) := by
  rw [cValue, map_rename, eval_rename, cValue]

lemma IsPrimitiveP2.perm {x : PointP2} (hx : IsPrimitiveP2 x) (e : Perm3) :
    IsPrimitiveP2 (permuteP2 e x) := by
  unfold IsPrimitiveP2 at hx
  unfold IsPrimitiveP2 permuteP2
  rw [← hx]
  refine Nat.dvd_antisymm
    (Finset.dvd_gcd fun j _ => ?_)
    (Finset.dvd_gcd fun i _ => Finset.gcd_dvd (mem_univ (e.symm i)))
  have hmem := Finset.gcd_dvd (f := fun i : Fin 3 => (x (e.symm i)).natAbs) (mem_univ (e j))
  simpa using hmem

lemma SmallP2.perm {B : ℕ} {x : PointP2} (hb : SmallP2 B x) (e : Perm3) :
    SmallP2 B (permuteP2 e x) :=
  fun i => hb (e.symm i)

lemma SmoothCubic.perm {F : CubicForm} (hs : SmoothCubic F) (e : Perm3) :
    SmoothCubic (rename e F) :=
  ProjectiveSmooth.perm hs e

lemma OffFlexLines.perm {F : CubicForm} {x : PointP2}
    (ho : OffFlexLines F x) (e : Perm3) :
    OffFlexLines (rename e F) (permuteP2 e x) := by
  intro b ⟨hb_ne, c, l', hl'⟩
  let a : Fin 3 → ℤ := fun j => b (e j)
  have ha_ne : a ≠ 0 := by
    intro ha0
    apply hb_ne
    ext i
    have := congrFun ha0 (e.symm i)
    simpa [a] using this
  let l : Fin 3 → ℚ := fun j => l' (e j)
  have hflex : IsFlexLine F a := by
    refine ⟨ha_ne, c, l, fun u hu => ?_⟩
    let u' : Fin 3 → ℚ := fun i => u (e.symm i)
    have hu' : ∑ i : Fin 3, (b i : ℚ) * u' i = 0 := by
      have hsum := Equiv.sum_comp e.symm (fun j : Fin 3 => (a j : ℚ) * u j)
      simpa [a, u'] using hsum.trans hu
    have hval := hl' u' hu'
    rw [cValue_rename] at hval
    have hcomp : u' ∘ e = u := by ext j; simp [u']
    have hlsum : ∑ i : Fin 3, l' i * u' i = ∑ j : Fin 3, l j * u j := by
      simpa [l, u'] using Equiv.sum_comp e.symm (fun j : Fin 3 => l j * u j)
    rw [hcomp, hlsum] at hval
    exact hval
  have hne := ho a hflex
  have hsum_eq : ∑ i : Fin 3, b i * permuteP2 e x i = ∑ j : Fin 3, a j * x j := by
    simpa [a, permuteP2] using Equiv.sum_comp e.symm (fun j : Fin 3 => a j * x j)
  rwa [hsum_eq]

lemma ProjectiveSeparatedP2.perm {s : Finset PointP2} (hs : ProjectiveSeparatedP2 s) (e : Perm3) :
    ProjectiveSeparatedP2 (s.image (permuteP2 e)) := by
  intro u hu v hv ⟨c, hc0, hscale⟩
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
  refine congrArg (permuteP2 e) (hs x hx y hy ⟨c, hc0, fun j => ?_⟩)
  simpa [permuteP2] using hscale (e j)

lemma ProjectiveSeparatedP2.injOn_proj (F : CubicForm) {s : Finset PointP2}
    (hs : ProjectiveSeparatedP2 s) (h2 : ∀ x ∈ s, x 2 ≠ 0) :
    Set.InjOn proj (s.image (toSievePoint F)) := by
  intro z₁ hz₁ z₂ hz₂ hp
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz₁
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hz₂
  have hx2 : (x 2 : ℚ) ≠ 0 := by exact_mod_cast h2 x hx
  have hy2 : (y 2 : ℚ) ≠ 0 := by exact_mod_cast h2 y hy
  refine congrArg (toSievePoint F)
    (hs x hx y hy ⟨(x 2 : ℚ) / (y 2 : ℚ), div_ne_zero hx2 hy2, fun i => ?_⟩)
  fin_cases i
  · have h0 : frame (toSievePoint F x) ℚ 0 = frame (toSievePoint F y) ℚ 0 := congrFun hp 0
    simp only [frame, toSievePoint_three] at h0
    dsimp only [toSievePoint, Matrix.cons_val_zero] at h0
    rw [div_eq_div_iff hx2 hy2] at h0
    change (x 0 : ℚ) = (x 2 : ℚ) / (y 2 : ℚ) * (y 0 : ℚ)
    field_simp
    linarith
  · have h1 : frame (toSievePoint F x) ℚ 1 = frame (toSievePoint F y) ℚ 1 := congrFun hp 1
    simp only [frame, toSievePoint_three] at h1
    dsimp only [toSievePoint, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    rw [div_eq_div_iff hx2 hy2] at h1
    change (x 1 : ℚ) = (x 2 : ℚ) / (y 2 : ℚ) * (y 1 : ℚ)
    field_simp
    linarith
  · change (x 2 : ℚ) = (x 2 : ℚ) / (y 2 : ℚ) * (y 2 : ℚ)
    exact (div_mul_cancel₀ _ hy2).symm

lemma exists_chartCampana {F : CubicForm} {m B : ℕ} {x : PointP2}
    (hp : IsPrimitiveP2 x) (hb : SmallP2 B x) (hf : eval x F ≠ 0)
    (hm : IsMFull m (eval x F)) (ho : OffFlexLines F x) :
    ∃ e : Perm3, ChartCampana (rename e F) m B (toSievePoint (rename e F) (permuteP2 e x)) := by
  obtain ⟨i, hi⟩ := hp.exists_ne_zero
  let e : Perm3 := Equiv.swap i 2
  have he2 : e.symm 2 = i := by simp [e]
  refine ⟨e, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [baseVec_toSievePoint]; exact hp.perm e
  · rw [baseVec_toSievePoint]; exact hb.perm e
  · rw [toSievePoint_three]; change x (e.symm 2) ≠ 0; rwa [he2]
  · rw [toSievePoint_two, baseVec_toSievePoint]
  · rw [toSievePoint_two, eval_rename_permuteP2]; exact hf
  · rw [toSievePoint_two, eval_rename_permuteP2]; exact hm
  · rw [baseVec_toSievePoint]; exact ho.perm e

/-! ## Smooth plane cubics contain no lines, and `O_{F, ε}(B^{1 + ε})` on `{F = 0}` -/

lemma smoothCubic_binary_ne_zero {F : CubicForm} (h : F.IsHomogeneous 3) (hs : SmoothCubic F)
    {e₁ e₂ : Fin 3 → ℚ} {i₀ j₀ : Fin 3} (hδ : e₁ i₀ * e₂ j₀ - e₁ j₀ * e₂ i₀ ≠ 0) :
    ∃ t : ℚ, cValue F (fun r => e₁ r + t * e₂ r) ≠ 0 := by
  by_contra! hall0
  have hij_ne : i₀ ≠ j₀ := by
    intro heq
    subst heq
    apply hδ
    ring
  obtain ⟨k₀, hk_i, hk_j⟩ : ∃ k₀ : Fin 3, k₀ ≠ i₀ ∧ k₀ ≠ j₀ := by
    fin_cases i₀ <;> fin_cases j₀
    · exact (hij_ne rfl).elim
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact (hij_ne rfl).elim
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact (hij_ne rfl).elim
  have hcover3 : ∀ r : Fin 3, r = i₀ ∨ r = j₀ ∨ r = k₀ := by
    intro r
    fin_cases i₀ <;> fin_cases j₀ <;> fin_cases k₀ <;> fin_cases r <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
        exfalso; first | exact hij_ne rfl | exact hk_i rfl | exact hk_j rfl
  let u4 : Vec ℚ := ![e₁ 0, e₁ 1, 0, e₁ 2]
  let v4 : Vec ℚ := ![e₂ 0, e₂ 1, 0, e₂ 2]
  have hu4_base (r : Fin 3) : u4 (baseIdx r) = e₁ r := by fin_cases r <;> rfl
  have hv4_base (r : Fin 3) : v4 (baseIdx r) = e₂ r := by fin_cases r <;> rfl
  have hzeroQ : restrictLine u4 v4 (liftCubic F) = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_zero, line_value, value_liftCubic]
    have hvec : (fun r : Fin 3 => along u4 v4 t (baseIdx r)) = (fun r => e₁ r + t * e₂ r) := by
      ext r; simp [along, hu4_base, hv4_base]
    rw [hvec]
    exact hall0 t
  let K := AlgebraicClosure ℚ
  let φ : ℚ →+* K := algebraMap ℚ K
  let uK : Vec K := φ ∘ u4
  let vK : Vec K := φ ∘ v4
  have hzeroK : restrictLine uK vK (liftCubic F) = 0 := by
    rw [← map_line u4 v4 φ (liftCubic F), hzeroQ, Polynomial.map_zero]
  have hval0 (t : K) : value (liftCubic F) (along uK vK t) = 0 := by
    rw [← line_value, hzeroK, Polynomial.eval_zero]
  let L (r : Fin 3) : Polynomial K := restrictLine uK vK (liftCubic (pderiv r F))
  have hderiv : Polynomial.derivative (restrictLine uK vK (liftCubic F)) =
      L 0 * Polynomial.C (φ (e₂ 0)) + L 1 * Polynomial.C (φ (e₂ 1)) +
        L 2 * Polynomial.C (φ (e₂ 2)) := by
    rw [line_derivative, Fin.sum_univ_four,
      show pderiv 0 (liftCubic F) = liftCubic (pderiv 0 F) from pderiv_liftCubic_base F 0,
      show pderiv 1 (liftCubic F) = liftCubic (pderiv 1 F) from pderiv_liftCubic_base F 1,
      pderiv_liftCubic_two,
      show pderiv 3 (liftCubic F) = liftCubic (pderiv 2 F) from pderiv_liftCubic_base F 2]
    have hvK0 : vK 0 = φ (e₂ 0) := rfl
    have hvK1 : vK 1 = φ (e₂ 1) := rfl
    have hvK2 : vK 2 = 0 := by simp [vK, v4]
    have hvK3 : vK 3 = φ (e₂ 2) := rfl
    rw [hvK0, hvK1, hvK2, hvK3]
    simp only [L, map_zero, mul_zero, add_zero]
  rw [hzeroK, Polynomial.derivative_zero] at hderiv
  have hrel2 : Polynomial.C (φ (e₂ 0)) * L 0 + Polynomial.C (φ (e₂ 1)) * L 1 +
      Polynomial.C (φ (e₂ 2)) * L 2 = 0 := by
    linear_combination -hderiv
  have heuler_poly (t : K) :
      φ (e₁ 0) * (L 0).eval t + φ (e₁ 1) * (L 1).eval t + φ (e₁ 2) * (L 2).eval t = 0 := by
    have he := euler_cubic_val h (fun r => along uK vK t (baseIdx r))
    have hfz : cValue F (fun r => along uK vK t (baseIdx r)) = 0 := by
      rw [← value_liftCubic]
      exact hval0 t
    rw [hfz, mul_zero, Fin.sum_univ_three] at he
    have hL (r : Fin 3) : (L r).eval t =
        cValue (pderiv r F) (fun s => along uK vK t (baseIdx s)) := by
      rw [← value_liftCubic, ← line_value]
    rw [← hL 0, ← hL 1, ← hL 2] at he
    have hv_t := congrArg (Polynomial.eval t) hrel2
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_zero] at hv_t
    have halong (r : Fin 3) : along uK vK t (baseIdx r) = φ (e₁ r) + t * φ (e₂ r) := by
      simp [along, uK, vK, hu4_base, hv4_base]
    rw [halong 0, halong 1, halong 2] at he
    linear_combination he - t * hv_t
  have hrel1 : Polynomial.C (φ (e₁ 0)) * L 0 + Polynomial.C (φ (e₁ 1)) * L 1 +
      Polynomial.C (φ (e₁ 2)) * L 2 = 0 := by
    apply Polynomial.funext
    intro t
    simpa using heuler_poly t
  have hδK : φ (e₁ i₀) * φ (e₂ j₀) - φ (e₁ j₀) * φ (e₂ i₀) ≠ 0 := by
    rw [← map_mul, ← map_mul, ← map_sub]
    exact (map_ne_zero_iff φ φ.injective).mpr hδ
  have solve3 (g : Fin 3 → K)
      (h1 : φ (e₁ 0) * g 0 + φ (e₁ 1) * g 1 + φ (e₁ 2) * g 2 = 0)
      (h2 : φ (e₂ 0) * g 0 + φ (e₂ 1) * g 1 + φ (e₂ 2) * g 2 = 0)
      (hk : g k₀ = 0) : ∀ r : Fin 3, g r = 0 := by
    have hsum1 : φ (e₁ i₀) * g i₀ + φ (e₁ j₀) * g j₀ = 0 := by
      have hsum : ∑ r : Fin 3, φ (e₁ r) * g r = 0 := by
        rw [Fin.sum_univ_three]; exact h1
      rw [← add_sum_erase _ _ (mem_univ i₀),
        ← add_sum_erase _ _ (mem_erase.mpr ⟨hij_ne.symm, mem_univ j₀⟩)] at hsum
      have hrest : ∑ r ∈ (univ.erase i₀).erase j₀, φ (e₁ r) * g r = 0 := by
        refine sum_eq_zero fun r hr => ?_
        have hr_ne_j : r ≠ j₀ := (mem_erase.mp hr).1
        have hr_ne_i : r ≠ i₀ := (mem_erase.mp (mem_erase.mp hr).2).1
        rcases hcover3 r with rfl | rfl | rfl
        · exact (hr_ne_i rfl).elim
        · exact (hr_ne_j rfl).elim
        · rw [hk, mul_zero]
      rw [hrest, add_zero] at hsum
      exact hsum
    have hsum2 : φ (e₂ i₀) * g i₀ + φ (e₂ j₀) * g j₀ = 0 := by
      have hsum : ∑ r : Fin 3, φ (e₂ r) * g r = 0 := by
        rw [Fin.sum_univ_three]; exact h2
      rw [← add_sum_erase _ _ (mem_univ i₀),
        ← add_sum_erase _ _ (mem_erase.mpr ⟨hij_ne.symm, mem_univ j₀⟩)] at hsum
      have hrest : ∑ r ∈ (univ.erase i₀).erase j₀, φ (e₂ r) * g r = 0 := by
        refine sum_eq_zero fun r hr => ?_
        have hr_ne_j : r ≠ j₀ := (mem_erase.mp hr).1
        have hr_ne_i : r ≠ i₀ := (mem_erase.mp (mem_erase.mp hr).2).1
        rcases hcover3 r with rfl | rfl | rfl
        · exact (hr_ne_i rfl).elim
        · exact (hr_ne_j rfl).elim
        · rw [hk, mul_zero]
      rw [hrest, add_zero] at hsum
      exact hsum
    have hgi : g i₀ = 0 := by
      apply mul_left_cancel₀ hδK
      linear_combination φ (e₂ j₀) * hsum1 - φ (e₁ j₀) * hsum2
    have hgj : g j₀ = 0 := by
      apply mul_left_cancel₀ hδK
      linear_combination -φ (e₂ i₀) * hsum1 + φ (e₁ i₀) * hsum2
    intro r
    rcases hcover3 r with rfl | rfl | rfl
    · exact hgi
    · exact hgj
    · exact hk
  by_cases hdeg : 0 < (L k₀).natDegree
  · have hdeg' : 0 < (L k₀).degree := Polynomial.natDegree_pos_iff_degree_pos.mp hdeg
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (L k₀) hdeg'.ne'
    rw [Polynomial.IsRoot] at hα
    let z : Fin 3 → K := fun r => along uK vK α (baseIdx r)
    have hL (r : Fin 3) : (L r).eval α = cValue (pderiv r F) z := by
      rw [← value_liftCubic, ← line_value]
    have he1_α := congrArg (Polynomial.eval α) hrel1
    have he2_α := congrArg (Polynomial.eval α) hrel2
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_zero, hL 0, hL 1, hL 2] at he1_α he2_α
    rw [hL k₀] at hα
    have hg0 := solve3 (fun r => cValue (pderiv r F) z) he1_α he2_α hα
    have hz0 : z = 0 := hs z hg0
    have hzi : φ (e₁ i₀) + α * φ (e₂ i₀) = 0 := by
      simpa [z, along, uK, vK, hu4_base, hv4_base] using congrFun hz0 i₀
    have hzj : φ (e₁ j₀) + α * φ (e₂ j₀) = 0 := by
      simpa [z, along, uK, vK, hu4_base, hv4_base] using congrFun hz0 j₀
    apply hδK
    linear_combination φ (e₂ j₀) * hzi - φ (e₂ i₀) * hzj
  · have hdeg0 : (L k₀).natDegree = 0 := by omega
    have htop (r : Fin 3) : (L r).coeff 2 = cValue (pderiv r F) (φ ∘ e₂) := by
      have hh2 : (liftCubic (pderiv r F)).IsHomogeneous 2 :=
        (h.pderiv (i := r)).rename_isHomogeneous
      rw [restrictLine_top_coeff hh2, value_liftCubic]
      congr 1; ext s; simp [vK, hv4_base]
    have hLk2 : (L k₀).coeff 2 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hc1 := congrArg (fun Q => Q.coeff 2) hrel1
    have hc2 := congrArg (fun Q => Q.coeff 2) hrel2
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_zero,
      htop 0, htop 1, htop 2] at hc1 hc2
    rw [htop k₀] at hLk2
    have hg0 := solve3 (fun r => cValue (pderiv r F) (φ ∘ e₂)) hc1 hc2 hLk2
    have he2_0 : φ ∘ e₂ = 0 := hs (φ ∘ e₂) hg0
    have h2i : φ (e₂ i₀) = 0 := congrFun he2_0 i₀
    have h2j : φ (e₂ j₀) = 0 := congrFun he2_0 j₀
    apply hδK
    rw [h2i, h2j]
    ring

lemma smoothCubic_no_line {F : CubicForm} (h : F.IsHomogeneous 3) (hs : SmoothCubic F)
    {u v : Vec ℚ} (hu3 : u 3 = 1) (_hv2 : v 2 = 0) (hv3 : v 3 = 0)
    (hvnz : v 0 ≠ 0 ∨ v 1 ≠ 0) :
    restrictLine u v (liftCubic F) ≠ 0 := by
  intro hzero
  let e₁ : Fin 3 → ℚ := fun r => u (baseIdx r)
  let e₂ : Fin 3 → ℚ := fun r => v (baseIdx r)
  have hex : ∃ t : ℚ, cValue F (fun r => e₁ r + t * e₂ r) ≠ 0 := by
    rcases hvnz with h0 | h1
    · refine smoothCubic_binary_ne_zero h hs (i₀ := 2) (j₀ := 0) ?_
      simp [e₁, e₂, baseIdx, hu3, hv3, h0]
    · refine smoothCubic_binary_ne_zero h hs (i₀ := 2) (j₀ := 1) ?_
      simp [e₁, e₂, baseIdx, hu3, hv3, h1]
  obtain ⟨t, ht⟩ := hex
  apply ht
  have hev := congrArg (Polynomial.eval t) hzero
  rw [Polynomial.eval_zero, line_value, value_liftCubic] at hev
  simpa [along, e₁, e₂] using hev

private lemma cubic_collinear_card {F : CubicForm} (h : F.IsHomogeneous 3)
    (hs : SmoothCubic F) {s : Finset Point}
    (hpts : ∀ z ∈ s, z 3 ≠ 0 ∧ eval (baseVec z) F = 0)
    (hin : Set.InjOn proj s)
    (hmin : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, minor (zeroTwo x) (zeroTwo y) (zeroTwo z) 0 1 = 0) :
    #s ≤ 3 := by
  by_cases hc : #s ≤ 1
  · omega
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (lt_of_not_ge hc)
  let ux := frame (zeroTwo x) ℚ
  let uy := frame (zeroTwo y) ℚ
  let v : Vec ℚ := uy - ux
  have hproj_ne : proj x ≠ proj y := fun e => hxy (hin hx hy e)
  have hvnz : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! hh
    apply hproj_ne
    ext j
    fin_cases j
    · have h0 : uy 0 = ux 0 := sub_eq_zero.mp hh.1
      simpa [proj, ux, uy, frame, zeroTwo] using h0.symm
    · have h1 : uy 1 = ux 1 := sub_eq_zero.mp hh.2
      simpa [proj, ux, uy, frame, zeroTwo] using h1.symm
  have hux3 : ux 3 = 1 := frame_last (zeroTwo x) ℚ (by exact_mod_cast (hpts x hx).1)
  have huy3 : uy 3 = 1 := frame_last (zeroTwo y) ℚ (by exact_mod_cast (hpts y hy).1)
  have hv2 : v 2 = 0 := by simp [v, ux, uy, frame, zeroTwo]
  have hv3 : v 3 = 0 := by simp [v, hux3, huy3]
  have hne_poly : restrictLine ux v (liftCubic F) ≠ 0 :=
    smoothCubic_no_line h hs hux3 hv2 hv3 hvnz
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin 2, v (ax j0) ≠ 0 := by
    rcases hvnz with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  let t (z : Point) : ℚ := (frame (zeroTwo z) ℚ (ax j0) - ux (ax j0)) / v (ax j0)
  have ht (z : Point) (hz : z ∈ s) : frame (zeroTwo z) ℚ = along ux v (t z) := by
    have hp_par := parallel (x := zeroTwo x) (y := zeroTwo y) (z := zeroTwo z)
      (hpts x hx).1 (hpts y hy).1 (hpts z hz).1 (hmin x hx y hy z hz)
    ext k
    fin_cases k
    · unfold t
      rw [along, ← sub_eq_iff_eq_add', div_mul_eq_mul_div, eq_div_iff hj0]
      change (frame (zeroTwo z) ℚ 0 - ux 0) * v (ax j0) =
        (frame (zeroTwo z) ℚ (ax j0) - ux (ax j0)) * (uy 0 - ux 0)
      fin_cases j0
      · rfl
      · change (frame (zeroTwo z) ℚ 0 - frame (zeroTwo x) ℚ 0) *
            (frame (zeroTwo y) ℚ 1 - frame (zeroTwo x) ℚ 1) =
          (frame (zeroTwo z) ℚ 1 - frame (zeroTwo x) ℚ 1) *
            (frame (zeroTwo y) ℚ 0 - frame (zeroTwo x) ℚ 0)
        linarith
    · unfold t
      rw [along, ← sub_eq_iff_eq_add', div_mul_eq_mul_div, eq_div_iff hj0]
      change (frame (zeroTwo z) ℚ 1 - ux 1) * v (ax j0) =
        (frame (zeroTwo z) ℚ (ax j0) - ux (ax j0)) * (uy 1 - ux 1)
      fin_cases j0
      · change (frame (zeroTwo z) ℚ 1 - frame (zeroTwo x) ℚ 1) *
            (frame (zeroTwo y) ℚ 0 - frame (zeroTwo x) ℚ 0) =
          (frame (zeroTwo z) ℚ 0 - frame (zeroTwo x) ℚ 0) *
            (frame (zeroTwo y) ℚ 1 - frame (zeroTwo x) ℚ 1)
        linarith
      · rfl
    · simp [along, ux, v, hv2, frame, zeroTwo]
    · have hz3 : frame (zeroTwo z) ℚ 3 = 1 :=
        frame_last (zeroTwo z) ℚ (by exact_mod_cast (hpts z hz).1)
      simp [along, hux3, hv3, hz3]
  have hit : Set.InjOn t s := by
    intro a ha b hb hab
    apply hin ha hb
    rw [← zeroTwo_proj a, ← zeroTwo_proj b]
    have hfr : frame (zeroTwo a) ℚ = frame (zeroTwo b) ℚ := by
      rw [ht a ha, ht b hb, hab]
    unfold proj
    rw [hfr]
  rw [← card_image_of_injOn hit]
  have hH3 : (liftCubic F).IsHomogeneous 3 := h.rename_isHomogeneous
  have hdeg : (restrictLine ux v (liftCubic F)).natDegree ≤ 3 :=
    (line_degree (liftCubic F) ux v).trans hH3.totalDegree_le
  refine (Polynomial.card_le_degree_of_subset_roots fun r hr => ?_).trans hdeg
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hr
  rw [Polynomial.mem_roots hne_poly, Polynomial.IsRoot, line_value, ← ht z hz]
  rw [value, cast_scale hH3, eval_zeroTwo_liftCubic,
    (hpts z hz).2, Int.cast_zero, mul_zero]

private lemma slice_liftCubic_deg {R : Type} [Field R] {F : CubicForm}
    (h : F.IsHomogeneous 3) :
    (slice (0 : R) (liftCubic F)).totalDegree ≤ 3 := by
  rw [liftCubic, F.as_sum, map_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  have hdeg : m 0 + m 1 + m 2 = 3 := by
    have hd := h.degree_eq_sum_deg_support hm
    rw [sum_subset (subset_univ m.support) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
      Fin.sum_univ_three] at hd
    exact hd.symm
  rw [rename_monomial]
  simp only [slice, eval₂Hom_monomial, RingHom.comp_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  rw [Finsupp.prod_mapDomain_index (by simp) (fun _ a b => pow_add _ a b),
    Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  have h0 : (![X 0, X 1, C (0 : R), 1] : Fin 4 → MvPolynomial (Fin 2) R) (baseIdx 0) = X 0 := rfl
  have h1 : (![X 0, X 1, C (0 : R), 1] : Fin 4 → MvPolynomial (Fin 2) R) (baseIdx 1) = X 1 := rfl
  have h2 : (![X 0, X 1, C (0 : R), 1] : Fin 4 → MvPolynomial (Fin 2) R) (baseIdx 2) = 1 := rfl
  rw [h0, h1, h2, one_pow, mul_one]
  refine (totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add (totalDegree_pow _ _) (totalDegree_pow _ _)).trans ?_
  rw [totalDegree_X, totalDegree_X, mul_one, mul_one]
  omega

private lemma cubic_zero_few {F : CubicForm} (h : F.IsHomogeneous 3) (hs : SmoothCubic F)
    (K : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ s : Finset Point, Set.InjOn proj s →
      (∀ z ∈ s, SmallP2 (X ^ K) (baseVec z) ∧ z 3 ≠ 0 ∧ eval (baseVec z) F = 0) →
        #s < 3 * X ^ (K + 3) := by
  let H := liftCubic F
  have hH : H.IsHomogeneous 3 := h.rename_isHomogeneous
  let kCost : ℕ := max (K + cost K (pderiv 0 H)) (K + cost K (pderiv 1 H))
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (kCost + 1),
    prime_supply (K + 1), eventually_ge_atTop (18 * (kCost + 1) + 1)]
      with X hX hk hh hbig s hin hpts
  obtain ⟨t, ht, hq, hcov⟩ := cover (K := K) (k := kCost) hX hk hh
  let s_dir (i : Fin 2) := s.filter fun z => part H (ax i) (zeroTwo z) ≠ 0
  have hcover_dir : s ⊆ s_dir 0 ∪ s_dir 1 := by
    intro z hz
    by_contra hnot
    simp only [mem_union, s_dir, mem_filter, hz, true_and, not_or, Classical.not_not] at hnot
    have hp0 : eval (baseVec z) (pderiv 0 F) = 0 := by
      simpa [H, ax] using (part_zeroTwo_liftCubic_base F 0 z).symm.trans hnot.1
    have hp1 : eval (baseVec z) (pderiv 1 F) = 0 := by
      simpa [H, ax] using (part_zeroTwo_liftCubic_base F 1 z).symm.trans hnot.2
    have heu := euler_cubic_val h (Int.castRingHom ℚ ∘ baseVec z)
    have hF0 : cValue F (Int.castRingHom ℚ ∘ baseVec z) = 0 := by
      rw [cValue, ← map_eval, (hpts z hz).2.2, map_zero]
    have hq0 : cValue (pderiv 0 F) (Int.castRingHom ℚ ∘ baseVec z) = 0 := by
      rw [cValue, ← map_eval, hp0, map_zero]
    have hq1 : cValue (pderiv 1 F) (Int.castRingHom ℚ ∘ baseVec z) = 0 := by
      rw [cValue, ← map_eval, hp1, map_zero]
    rw [Fin.sum_univ_three, hq0, hq1, hF0, mul_zero, mul_zero, add_zero, zero_add, mul_zero] at heu
    have hz3q : (Int.castRingHom ℚ ∘ baseVec z) 2 ≠ 0 := by
      change (z 3 : ℚ) ≠ 0
      exact_mod_cast (hpts z hz).2.1
    have hq2 := (mul_eq_zero.mp heu).resolve_left hz3q
    have hp2 : eval (baseVec z) (pderiv 2 F) = 0 := by
      rw [cValue, ← map_eval] at hq2
      exact Int.cast_injective (α := ℚ) (by simpa using hq2)
    let ιK := Int.castRingHom (AlgebraicClosure ℚ)
    have hall : ιK ∘ baseVec z = 0 := hs _ fun j => by
      rw [polyValue, ← map_eval]
      fin_cases j <;> simp [hp0, hp1, hp2]
    have hbv2 : baseVec z 2 = 0 :=
      Int.cast_injective (α := AlgebraicClosure ℚ) (by simpa using congrFun hall 2)
    exact (hpts z hz).2.1 hbv2
  have bound_dir (i : Fin 2) : #(s_dir i) ≤ (kCost + 1) * (9 * X ^ (K + 2)) := by
    let f (q : ℕ) := (s_dir i).filter fun z =>
      ¬ (q : ℤ) ∣ z 3 * part H (ax i) (zeroTwo z)
    have hsub : s_dir i ⊆ t.biUnion f := by
      intro z hz
      obtain ⟨hzs, hpart⟩ := mem_filter.mp hz
      have hsm : Small (X ^ K) (zeroTwo z) := zeroTwo_small (hpts z hzs).1
      have hcost_i : K + cost K (pderiv (ax i) H) ≤ kCost := by
        fin_cases i
        · exact le_max_left _ _
        · exact le_max_right _ _
      have habs : (z 3 * part H (ax i) (zeroTwo z)).natAbs ≤ X ^ kCost := by
        rw [Int.natAbs_mul]
        refine (Nat.mul_le_mul (hsm 3) (eval_bound hX hsm (pderiv (ax i) H))).trans ?_
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by omega) hcost_i
      obtain ⟨q, hqt, hnd⟩ := hcov _ (mul_ne_zero (hpts z hzs).2.1 hpart) habs
      exact mem_biUnion.mpr ⟨q, hqt, mem_filter.mpr ⟨hz, hnd⟩⟩
    rw [← ht]
    refine (card_le_card hsub).trans (card_biUnion_le_card_mul t f _ fun q hqt => ?_)
    obtain ⟨hp, hql, hqr⟩ := hq q hqt
    let _ : Fact q.Prime := ⟨hp⟩
    refine le_trans ?_ (Nat.mul_le_mul_left 9 hqr)
    by_cases hfe : f q = ∅
    · simp [hfe]
    obtain ⟨x0, hx0⟩ := nonempty_iff_ne_empty.mpr hfe
    let P : MvPolynomial (Fin 2) (ZMod q) := slice (0 : ZMod q) H
    have hmod_x (z : Point) (hz : z ∈ f q) :
        (z 3 : ZMod q) ≠ 0 ∧ (part H (ax i) (zeroTwo z) : ZMod q) ≠ 0 := by
      have hnd := (mem_filter.mp hz).2
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul] at hnd
      exact ⟨left_ne_zero_of_mul hnd, right_ne_zero_of_mul hnd⟩
    have hP_ne : P ≠ 0 := by
      intro hPz
      obtain ⟨hx03, hx0p⟩ := hmod_x x0 hx0
      have hdv := derivative_value (zeroTwo x0) H hH hx03 i
      have hfr2 : frame (zeroTwo x0) (ZMod q) 2 = 0 := by simp [frame, zeroTwo]
      rw [hfr2, show slice (0 : ZMod q) H = P from rfl, hPz, map_zero, map_zero, mul_zero] at hdv
      exact hx0p hdv
    have himg : #((f q).image fun z => planeImage z (ZMod q)) ≤ 3 * q := by
      refine le_trans ?_ ((field_zeros hP_ne).trans
        (Nat.mul_le_mul_right q (slice_liftCubic_deg h)))
      refine card_le_card fun b hb => ?_
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
      have hys : y ∈ s := (mem_filter.mp (mem_filter.mp hy).1).1
      obtain ⟨hy3, _⟩ := hmod_x y hy
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [← zeroTwo_planeImage y (ZMod q)]
      have hfr2 : frame (zeroTwo y) (ZMod q) 2 = 0 := by simp [frame, zeroTwo]
      have hsv := slice_value (zeroTwo y) H hy3
      rw [hfr2, cast_scale hH, eval_zeroTwo_liftCubic, (hpts y hys).2.2,
        Int.cast_zero, mul_zero] at hsv
      exact hsv
    rw [show 9 * q = 3 * (3 * q) by ring]
    refine le_trans ?_ (Nat.mul_le_mul_left 3 himg)
    apply card_le_mul_card_image
    intro b _
    let C_b := (f q).filter fun z => planeImage z (ZMod q) = b
    have hsub_s : C_b ⊆ s := fun z hz =>
      (mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).1
    refine cubic_collinear_card h hs
      (fun z hz => ⟨(hpts z (hsub_s hz)).2.1, (hpts z (hsub_s hz)).2.2⟩)
      (hin.mono hsub_s) fun x hx y hy z hz => ?_
    obtain ⟨hx3, hxp⟩ := hmod_x x (mem_filter.mp hx).1
    obtain ⟨hy3, _⟩ := hmod_x y (mem_filter.mp hy).1
    obtain ⟨hz3, _⟩ := hmod_x z (mem_filter.mp hz).1
    have hbx := (mem_filter.mp hx).2
    have hby := (mem_filter.mp hy).2
    have hbz := (mem_filter.mp hz).2
    obtain ⟨v, hv⟩ := difference (x := zeroTwo x) (y := zeroTwo y) hx3 hy3
      (zeroTwo_frame_eq_of_planeImage hx3 hy3 (hbx.trans hby.symm))
    obtain ⟨u, hu⟩ := difference (x := zeroTwo x) (y := zeroTwo z) hx3 hz3
      (zeroTwo_frame_eq_of_planeImage hx3 hz3 (hbx.trans hbz.symm))
    have hq_ne : (q : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hv3 : v 3 = 0 := (mul_eq_zero.mp ((hv 3).symm.trans
      (sub_eq_zero.mpr (mul_comm _ _)))).resolve_left hq_ne
    have hu3 : u 3 = 0 := (mul_eq_zero.mp ((hu 3).symm.trans
      (sub_eq_zero.mpr (mul_comm _ _)))).resolve_left hq_ne
    have hjv := jet_mod (x := zeroTwo x) (y := zeroTwo y) hH
      (by dsimp [H]; rw [eval_zeroTwo_liftCubic, (hpts x (hsub_s hx)).2.2])
      (by dsimp [H]; rw [eval_zeroTwo_liftCubic, (hpts y (hsub_s hy)).2.2]) hy3 hv
    have hju := jet_mod (x := zeroTwo x) (y := zeroTwo z) hH
      (by dsimp [H]; rw [eval_zeroTwo_liftCubic, (hpts x (hsub_s hx)).2.2])
      (by dsimp [H]; rw [eval_zeroTwo_liftCubic, (hpts z (hsub_s hz)).2.2]) hz3 hu
    have hp2_0 : part H 2 (zeroTwo x) = 0 := by simp [part, H, pderiv_liftCubic_two]
    simp only [jet, Fin.sum_univ_four, hv3, hu3, hp2_0, mul_zero, zero_mul, add_zero,
      Int.cast_add, Int.cast_mul] at hjv hju
    have hdet_mod : (q : ℤ) ∣ v 0 * u 1 - u 0 * v 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_mul]
      fin_cases i
      · apply mul_left_cancel₀ hxp
        change (part H 0 (zeroTwo x) : ZMod q) * ((v 0 : ZMod q) * (u 1 : ZMod q) -
          (u 0 : ZMod q) * (v 1 : ZMod q)) = _
        linear_combination (u 1 : ZMod q) * hjv - (v 1 : ZMod q) * hju
      · apply mul_left_cancel₀ hxp
        change (part H 1 (zeroTwo x) : ZMod q) * ((v 0 : ZMod q) * (u 1 : ZMod q) -
          (u 0 : ZMod q) * (v 1 : ZMod q)) = _
        linear_combination (v 0 : ZMod q) * hju - (u 0 : ZMod q) * hjv
    exact minor_zero (x := zeroTwo x) (y := zeroTwo y) (z := zeroTwo z)
      hql hx3 (zeroTwo_small (hpts x (hsub_s hx)).1)
      (zeroTwo_small (hpts y (hsub_s hy)).1) (zeroTwo_small (hpts z (hsub_s hz)).1)
      hv hu hdet_mod
  calc
    #s ≤ #(s_dir 0 ∪ s_dir 1) := card_le_card hcover_dir
    _ ≤ #(s_dir 0) + #(s_dir 1) := card_union_le _ _
    _ ≤ (kCost + 1) * (9 * X ^ (K + 2)) + (kCost + 1) * (9 * X ^ (K + 2)) :=
        Nat.add_le_add (bound_dir 0) (bound_dir 1)
    _ = 18 * (kCost + 1) * X ^ (K + 2) := by ring
    _ < X * X ^ (K + 2) := by
        refine Nat.mul_lt_mul_of_pos_right (by omega) ?_
        positivity
    _ = 1 * X ^ (K + 3) := by rw [one_mul, pow_succ' X (K + 2)]
    _ ≤ 3 * X ^ (K + 3) := Nat.mul_le_mul_right (X ^ (K + 3)) (by decide)

theorem cubic_zero_locus_bound {F : CubicForm} (h : F.IsHomogeneous 3)
    (hs : SmoothCubic F) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset PointP2, ProjectiveSeparatedP2 s →
      (∀ x ∈ s, IsPrimitiveP2 x ∧ SmallP2 B x ∧ eval x F = 0) →
        (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε) := by
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (3 / ε)
  have hK_pos : 0 < K := by
    have : (0 : ℝ) < K := (by positivity : (0 : ℝ) < 3 / ε).trans hK_gt
    exact_mod_cast this
  have hK_exp : ((K + 3 : ℕ) : ℝ) ≤ (1 + ε) * K := by
    have he := (div_lt_iff₀ hε).mp hK_gt
    push_cast
    linarith
  have chart_b (G : CubicForm) (hG : G.IsHomogeneous 3) (hsG : SmoothCubic G) :
      ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset Point, Set.InjOn proj s →
        (∀ z ∈ s, SmallP2 B (baseVec z) ∧ z 3 ≠ 0 ∧ eval (baseVec z) G = 0) →
          (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε) := by
    obtain ⟨X₀, h₀⟩ := eventually_atTop.1 (cubic_zero_few hG hsG K)
    refine ⟨3 * ((X₀ : ℝ) + 2) ^ (K + 3), by positivity, ?_⟩
    intro B hB s hin hpts
    let R := (B : ℝ) ^ ((K : ℝ)⁻¹)
    have hb : (1 : ℝ) ≤ B := by exact_mod_cast hB
    have hr : 1 ≤ R := one_le_rpow hb (by positivity)
    let X := X₀ + ⌈R⌉₊
    have hb' : B ≤ X ^ K := by
      have hX : R ≤ (X : ℝ) := (Nat.le_ceil R).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
      have hu := pow_le_pow_left₀ (by linarith : 0 ≤ R) hX K
      rw [show R ^ K = B from rpow_inv_natCast_pow (Nat.cast_nonneg _) hK_pos.ne',
        ← Nat.cast_pow] at hu
      exact_mod_cast hu
    have hX : (X : ℝ) ≤ ((X₀ : ℝ) + 2) * R := by
      unfold X
      rw [Nat.cast_add]
      linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ R),
        mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) X₀)]
    have hh : (#s : ℝ) ≤ 3 * (X : ℝ) ^ (K + 3) := by
      have hnat : #s ≤ 3 * X ^ (K + 3) :=
        (h₀ X (Nat.le_add_right _ _) s hin fun z hz =>
          ⟨fun i => ((hpts z hz).1 i).trans hb', (hpts z hz).2.1, (hpts z hz).2.2⟩).le
      exact_mod_cast hnat
    refine hh.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hX _)
      (by norm_num : (0 : ℝ) ≤ 3)).trans ?_)
    rw [mul_pow, ← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold R
    rw [← rpow_mul_natCast (Nat.cast_nonneg _)]
    exact rpow_le_rpow_of_exponent_le hb
      ((inv_mul_le_iff₀ (by positivity : (0 : ℝ) < K)).mpr (by rwa [mul_comm (K : ℝ)]))
  choose C hC hc using fun e : Perm3 => chart_b (rename e F) h.rename_isHomogeneous (hs.perm e)
  refine ⟨∑ e : Perm3, C e, sum_pos (fun e _ => hC e) univ_nonempty, ?_⟩
  intro B hB s hsep hpts
  let t (e : Perm3) := s.filter fun x => (permuteP2 e x) 2 ≠ 0
  have hcov : s ⊆ univ.biUnion t := by
    intro x hx
    obtain ⟨hprim, _, _⟩ := hpts x hx
    obtain ⟨i, hi⟩ := hprim.exists_ne_zero
    let e : Perm3 := Equiv.swap i 2
    refine mem_biUnion.mpr ⟨e, mem_univ _, mem_filter.mpr ⟨hx, ?_⟩⟩
    change x (e.symm 2) ≠ 0
    simpa [e] using hi
  refine (Nat.cast_le.mpr ((card_le_card hcov).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum, sum_mul]
  refine sum_le_sum fun e _ => ?_
  let imP2 := (t e).image (permuteP2 e)
  have hsep_im : ProjectiveSeparatedP2 imP2 :=
    (show ProjectiveSeparatedP2 (t e) from fun x hx y hy =>
      hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1).perm e
  have h2_im : ∀ u ∈ imP2, u 2 ≠ 0 := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    exact (mem_filter.mp hx).2
  let im4 := imP2.image (toSievePoint (rename e F))
  have hin_im4 : Set.InjOn proj im4 := hsep_im.injOn_proj (rename e F) h2_im
  have hbound := hc e B hB im4 hin_im4 fun z hz => by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨hxs, hx2⟩ := mem_filter.mp hx
    obtain ⟨_, hsm, hF0⟩ := hpts x hxs
    rw [baseVec_toSievePoint, toSievePoint_three, eval_rename_permuteP2]
    exact ⟨hsm.perm e, hx2, hF0⟩
  rwa [card_image_of_injective _ (toSievePoint_injective _),
    card_image_of_injective _ (permuteP2_injective e)] at hbound

end TruthMines.PlaneCubicCampana

end
