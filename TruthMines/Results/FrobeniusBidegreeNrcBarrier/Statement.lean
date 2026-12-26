module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring

/-!
# Statements for the Frobenius-Bidegree Determinant Identity and Odd-Characteristic NRC Barrier

Core definitions for the squarefree exterior algebra `SqFree`, Frobenius socle and top coefficient
`cauchyCoeff` / `cauchyCoeffFull`, Frobenius-bidegree matrix `frobeniusBidegreeMatrix`, projective
distinctness `ProjDistinct`, and Chowdhury's lifted incidence matrix `chowdhuryMatrix`, together
with all headline claims.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped Matrix

namespace TruthMines.Results.FrobeniusBidegreeNrcBarrier

section SqFreeDefs

variable {m : ℕ} {R : Type*} [CommRing R]

/-- Elements of `R[X₁, ..., Xₘ] / (Xᵢ²)` represented by their squarefree coefficients. -/
abbrev SqFree (m : ℕ) (R : Type*) := Finset (Fin m) → R

/-- The multiplicative identity `1 = X_∅` in `SqFree m R`. -/
def sqOne : SqFree m R :=
  fun S => if S = ∅ then 1 else 0

/-- Multiplication by the linear form `L = ∑ i, L i * Xᵢ` in `R[X₁, ..., Xₘ] / (Xᵢ²)`. -/
def mulLin (L : Fin m → R) (f : SqFree m R) : SqFree m R :=
  fun S => ∑ i ∈ S, L i * f (S.erase i)

theorem mulLin_map_add (L : Fin m → R) (f g : SqFree m R) :
    mulLin L (f + g) = mulLin L f + mulLin L g := by
  ext S
  simp [mulLin, mul_add, Finset.sum_add_distrib]

theorem mulLin_map_smul (L : Fin m → R) (a : R) (f : SqFree m R) :
    mulLin L (a • f) = a • mulLin L f := by
  ext S
  simp only [mulLin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem mulLin_comm (L₁ L₂ : Fin m → R) (f : SqFree m R) :
    mulLin L₁ (mulLin L₂ f) = mulLin L₂ (mulLin L₁ f) := by
  ext S
  simp only [mulLin, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp ⊢
    exact ⟨hp.2.2, hp.2.1.symm, hp.1⟩
  · intro p₁ _ p₂ _ h
    have h1 : p₁.2 = p₂.2 := congrArg Sigma.fst h
    have h2 : p₁.1 = p₂.1 := by simpa using congrArg Sigma.snd h
    exact Sigma.ext h2 (heq_of_eq h1)
  · intro p hp
    refine ⟨⟨p.2, p.1⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp ⊢
    exact ⟨hp.2.2, hp.2.1.symm, hp.1⟩
  · intro p _
    rw [Finset.erase_right_comm]
    ring

/-- Linear-map wrapper for `mulLin L`. -/
def mulLinLM (L : Fin m → R) : SqFree m R →ₗ[R] SqFree m R where
  toFun := mulLin L
  map_add' := mulLin_map_add L
  map_smul' := mulLin_map_smul L

theorem mulLinLM_comm (L₁ L₂ : Fin m → R) :
    Commute (mulLinLM L₁) (mulLinLM L₂) :=
  LinearMap.ext fun f => mulLin_comm L₁ L₂ f

/-- Partial product `∏ b ∈ s, (mulLinLM (L b)) ^ (p - 1)`. -/
def frobeniusSocleOpOn (p e : ℕ) (L : Fin (e + 1) → Fin m → R)
    (s : Finset (Fin (e + 1))) : SqFree m R →ₗ[R] SqFree m R :=
  s.noncommProd
    (fun b => (mulLinLM (L b)) ^ (p - 1))
    (fun b₁ _ b₂ _ _ => ((mulLinLM_comm (L b₁) (L b₂)).pow_left (p - 1)).pow_right (p - 1))

/-- Product of commuting linear operators `(mulLinLM (L b)) ^ (p - 1)` for `b : Fin (e + 1)`. -/
def frobeniusSocleOp (p e : ℕ) (L : Fin (e + 1) → Fin m → R) :
    SqFree m R →ₗ[R] SqFree m R :=
  frobeniusSocleOpOn p e L Finset.univ

/-- The Frobenius socle `Σ = ∏_{b=0}^e L_b^{p-1}` in `SqFree m R`. -/
def frobeniusSocle (p e : ℕ) (L : Fin (e + 1) → Fin m → R) : SqFree m R :=
  frobeniusSocleOp p e L sqOne

/-- Evaluation of `frobeniusSocle` at the homogeneous degree-`e` monomials `x_i^b y_i^(e - b)`. -/
def cauchyCoeff (p e : ℕ) (x y : Fin m → R) (E : Finset (Fin m)) : R :=
  frobeniusSocle p e (fun b i => x i ^ (b : ℕ) * y i ^ (e - (b : ℕ))) E

/-- For `m = (p - 1) * (e + 1)`, the full-set coefficient `c(x, y)` on `Finset.univ`. -/
def cauchyCoeffFull (p e : ℕ) (x y : Fin ((p - 1) * (e + 1)) → R) : R :=
  cauchyCoeff p e x y Finset.univ

end SqFreeDefs

section MatrixAndBarrierDefs

/-- Bidegree exponent `a + p * b` for column index `j`, where `a = j % (p - 1)`, `b = j / (p - 1)`. -/
def biDegExp (p j : ℕ) : ℕ :=
  j % (p - 1) + p * (j / (p - 1))

/-- Homogeneous Frobenius-bidegree matrix `x_i^(biDegExp p j) * y_i^((p - 2 + p*e) - biDegExp p j)`. -/
def frobeniusBidegreeMatrix {R : Type*} [CommRing R] (p e : ℕ)
    (x y : Fin ((p - 1) * (e + 1)) → R) :
    Matrix (Fin ((p - 1) * (e + 1))) (Fin ((p - 1) * (e + 1))) R :=
  Matrix.of fun i j =>
    x i ^ biDegExp p j.val * y i ^ (((p - 2) + p * e) - biDegExp p j.val)

section ProjDefs
variable {F : Type*} [Field F]
/-- Pairwise distinctness of homogeneous projective points `(x i : y i)` on a subset `D`. -/
def ProjDistinct {m : ℕ} (x y : Fin m → F) (D : Finset (Fin m)) : Prop :=
  ∀ i ∈ D, ∀ j ∈ D, i ≠ j → x j * y i - x i * y j ≠ 0
end ProjDefs

section NrcDefs
variable {R : Type*} [CommRing R]
/-- Homogeneous NRC column vector `v_i(r) = x_i^(b - r) * y_i^r` in `R^(b + 1)`. -/
def nrcVector {m : ℕ} (b : ℕ) (x y : Fin m → R) (i : Fin m) (r : Fin (b + 1)) : R :=
  x i ^ (b - r.val) * y i ^ r.val

/-- `(b + 1) × (b + 1)` matrix with columns `v_{a_0}, ..., v_{a_b}`. -/
def nrcMatrix {m : ℕ} (b : ℕ) (x y : Fin m → R) (a : Fin (b + 1) → Fin m) :
    Matrix (Fin (b + 1)) (Fin (b + 1)) R :=
  Matrix.of fun r j => nrcVector b x y (a j) r
end NrcDefs

section ChowdhuryDefs
variable {F : Type*} [Field F]
/-- Row index of Chowdhury's matrix `M_G^{↑e}`: a `b`-subset `C` of `Fin m` (`b = k - 1`). -/
abbrev ChowdhuryRow (m b : ℕ) := {C : Finset (Fin m) // C.card = b}

/-- Column index of Chowdhury's matrix `M_G^{↑e}`: a disjoint pair `(U, S)` with `|U| = e`
and `|S| = b - 1`. -/
abbrev ChowdhuryCol (m b e : ℕ) :=
  {p : Finset (Fin m) × Finset (Fin m) // p.1.card = e ∧ p.2.card = b - 1 ∧ Disjoint p.1 p.2}

/-- Chowdhury's raw lifted incidence matrix `M_G^{↑e}` on the NRC arc `{(x_i : y_i)}_{i < m}`. -/
noncomputable def chowdhuryMatrix {m : ℕ} (b e : ℕ) (x y : Fin m → F) :
    Matrix (ChowdhuryRow m b) (ChowdhuryCol m b e) F :=
  Matrix.of fun row col =>
    let C := row.1
    let U := col.1.1
    let S := col.1.2
    if S ⊆ C ∧ Disjoint U C then
      ∏ u ∈ U, (nrcMatrix b x y (Fin.cons u (C.orderEmbOfFin row.2))).det
    else 0
end ChowdhuryDefs

end MatrixAndBarrierDefs

universe u

/-- Universal homogeneous Frobenius-bidegree determinant identity over any commutative ring `R`
of odd prime characteristic `p`. -/
def Claim.frobenius_bidegree_determinant_identity : Prop :=
  ∀ {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (_hp2 : p ≠ 2) (e : ℕ)
    (x y : Fin ((p - 1) * (e + 1)) → R),
    (frobeniusBidegreeMatrix p e x y).det =
      (-1 : R) ^ (e + 1) *
        (∏ i : Fin ((p - 1) * (e + 1)), ∏ j ∈ Finset.Ioi i, (x j * y i - x i * y j)) *
        cauchyCoeffFull p e x y

/-- Complete characteristic-3 elimination of Chowdhury's weight-one subarc criterion `W(G)`
across every open dimension `k ≥ 3^(h - 1) + 3` over every field `𝔽_{3^h}` (`h ≥ 2`). -/
def Claim.frobenius_bidegree_char_three_all_open_barrier : Prop :=
  ∀ {F : Type u} [Field F] [Fintype F] [CharP F 3] {m : ℕ} (h k e : ℕ)
    (_hq : Fintype.card F = 3 ^ h) (_hh : 2 ≤ h) (_hk : 3 ^ (h - 1) + 3 ≤ k)
    (_hm : m = 2 * k - 3 + e) (x y : Fin m → F) (_hPD : ProjDistinct x y Finset.univ)
    (C₀ : ChowdhuryRow m (k - 1)),
    ¬ ∃ α : ChowdhuryCol m (k - 1) e → F,
      chowdhuryMatrix (k - 1) e x y *ᵥ α = Pi.single C₀ 1

/-- General-field Frobenius-bidegree root bound: `|D| ≥ (p - 1)(e + 1) + e` guarantees a
nonzero `(p - 1)(e + 1)`-subset `cauchyCoeff`. -/
def Claim.exists_nonzero_cauchyCoeff_of_card_ge_general : Prop :=
  ∀ {F : Type u} [Field F] {m : ℕ} (p e : ℕ) [Fact p.Prime] [CharP F p] (_hp2 : p ≠ 2)
    (x y : Fin m → F) (D : Finset (Fin m)) (_hD : ProjDistinct x y D)
    (_hcard : (p - 1) * (e + 1) + e ≤ D.card),
    ∃ E ⊆ D, E.card = (p - 1) * (e + 1) ∧ cauchyCoeff p e x y E ≠ 0

/-- Finite-field Frobenius-twist root bound: over `|F| = p^h` (`h ≥ 2`) with `e < p^(h - 1)`,
`|D| ≥ (p - 2) * p^(h - 1) + e + 1` guarantees a nonzero `cauchyCoeff`. -/
def Claim.exists_nonzero_cauchyCoeff_of_card_ge_frobeniusTwist : Prop :=
  ∀ {F : Type u} [Field F] {m : ℕ} [Fintype F] (p h e : ℕ) [Fact p.Prime] [CharP F p]
    (_hp2 : p ≠ 2) (_hq : Fintype.card F = p ^ h) (_hh : 2 ≤ h) (_he : e < p ^ (h - 1))
    (x y : Fin m → F) (D : Finset (Fin m)) (_hD : ProjDistinct x y D)
    (_hcard : (p - 2) * p ^ (h - 1) + e + 1 ≤ D.card),
    ∃ E ⊆ D, E.card = (p - 1) * (e + 1) ∧ cauchyCoeff p e x y E ≠ 0

/-- Degenerate-regime vanishing: for `e ≥ p^(h - 1)` over `|F| = p^h`, every `(p - 1)(e + 1)`-subset
of projectively distinct points has `cauchyCoeff = 0`. -/
def Claim.cauchyCoeff_eq_zero_of_ge_q_div_p : Prop :=
  ∀ {F : Type u} [Field F] {m : ℕ} [Fintype F] (p h e : ℕ) [Fact p.Prime] [CharP F p]
    (_hp2 : p ≠ 2) (_hq : Fintype.card F = p ^ h) (_hh : 1 ≤ h) (_he : p ^ (h - 1) ≤ e)
    (x y : Fin m → F) (E : Finset (Fin m))
    (_hEcard : E.card = (p - 1) * (e + 1)) (_hE : ProjDistinct x y E),
    cauchyCoeff p e x y E = 0

/-- Sharp `p ≥ 5` trace-product rank drop: `r * p^(h - 1) + 1` projectively distinct points in
`PG(1, F)` on which every `(p - 1)(e + 1)`-subset has `cauchyCoeff = 0`. -/
def Claim.exists_trace_product_zero_locus : Prop :=
  ∀ {F : Type u} [Field F] [Fintype F] (p h r e : ℕ) [Fact p.Prime] [CharP F p]
    (_hq : Fintype.card F = p ^ h) (_hp5 : 5 ≤ p) (_hh3 : 3 ≤ h)
    (_hr1 : 1 ≤ r) (_hrp : r ≤ p - 2) (_hre : r * p ^ (h - 2) ≤ e),
    ∃ x y : Fin (r * p ^ (h - 1) + 1) → F,
      ProjDistinct x y Finset.univ ∧
      ∀ E : Finset (Fin (r * p ^ (h - 1) + 1)),
        E.card = (p - 1) * (e + 1) → cauchyCoeff p e x y E = 0

/-- Trace-product rank drop instantiated on `𝔽_125`. -/
def Claim.trace_product_zero_locus_F125 : Prop :=
  ∀ {F : Type u} [Field F] [Fintype F] [CharP F 5] (_hq : Fintype.card F = 5 ^ 3),
    ∃ x y : Fin 76 → F,
      ProjDistinct x y Finset.univ ∧
      ∀ E : Finset (Fin 76), E.card = 64 → cauchyCoeff 5 15 x y E = 0

/-- Trace-product rank drop instantiated on `𝔽_343`. -/
def Claim.trace_product_zero_locus_F343 : Prop :=
  ∀ {F : Type u} [Field F] [Fintype F] [CharP F 7] (_hq : Fintype.card F = 7 ^ 3),
    ∃ x y : Fin 197 → F,
      ProjDistinct x y Finset.univ ∧
      ∀ E : Finset (Fin 197), E.card = 180 → cauchyCoeff 7 29 x y E = 0

/-- General-field Chowdhury weight-one barrier. -/
def Claim.no_unit_in_colSpace_general : Prop :=
  ∀ {F : Type u} [Field F] {m : ℕ} (p b e : ℕ) [Fact p.Prime] [CharP F p] (_hp2 : p ≠ 2)
    (_hb : 1 ≤ b) (_hm : (p - 1) * (e + 1) + e ≤ m - b)
    (x y : Fin m → F) (_hPD : ProjDistinct x y Finset.univ) (C₀ : ChowdhuryRow m b),
    ¬ ∃ α : ChowdhuryCol m b e → F,
      chowdhuryMatrix b e x y *ᵥ α = Pi.single C₀ 1

/-- Finite-field Frobenius-twist Chowdhury weight-one barrier. -/
def Claim.no_unit_in_colSpace_frobeniusTwist : Prop :=
  ∀ {F : Type u} [Field F] {m : ℕ} [Fintype F] (p h b e : ℕ) [Fact p.Prime] [CharP F p]
    (_hp2 : p ≠ 2) (_hq : Fintype.card F = p ^ h) (_hh : 2 ≤ h) (_hb : 1 ≤ b)
    (_he : e < p ^ (h - 1)) (_hm : (p - 2) * p ^ (h - 1) + e + 1 ≤ m - b)
    (x y : Fin m → F) (_hPD : ProjDistinct x y Finset.univ) (C₀ : ChowdhuryRow m b),
    ¬ ∃ α : ChowdhuryCol m b e → F,
      chowdhuryMatrix b e x y *ᵥ α = Pi.single C₀ 1

end TruthMines.Results.FrobeniusBidegreeNrcBarrier
