module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Statements for Andrews–Curtis Automorphism Invariance and Benchmark/Census Collapses

Core definitions of balanced presentations, elementary Andrews–Curtis moves (`ACStep`, `ACEquiv`,
`ACTrivial`), free-group automorphism actions (`applyHom`, `applyAut`), the Miller–Schupp,
Solitar–Burns–Macedońska, hybrid-tower, Akbulut–Kirby, twisted Baumslag–Solitar, Table-3, and
length-14 census presentation families, and all 57 headline claims exported by
`TruthMines.Results.AndrewsCurtisConjecture.Solution`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.AndrewsCurtisConjecture

/-- A balanced presentation of rank `r`: an `r`-tuple of relators in `F_r`. -/
abbrev BalancedPresentation (r : ℕ) : Type :=
  Fin r → FreeGroup (Fin r)

/-- The trivial balanced presentation `⟨x_1, …, x_r ∣ x_1, …, x_r⟩`. -/
def trivialPresentation (r : ℕ) : BalancedPresentation r :=
  fun i => FreeGroup.of i

/-- A signed generator `x_k^{±1}` in `F_r`. -/
def signedGen {r : ℕ} (k : Fin r) (sgn : Bool) : FreeGroup (Fin r) :=
  if sgn then FreeGroup.of k else (FreeGroup.of k)⁻¹

/-- Replace the `i`-th relator of `P` with `w`. -/
def updateRelator {r : ℕ} (P : BalancedPresentation r) (i : Fin r) (w : FreeGroup (Fin r)) :
    BalancedPresentation r :=
  Function.update P i w

/-- Elementary Andrews–Curtis moves (AC1 inversion, AC2 right multiplication, AC3 generator
conjugation) on balanced presentations of rank `r`. -/
inductive ACStep {r : ℕ} : BalancedPresentation r → BalancedPresentation r → Prop
  | invert (P : BalancedPresentation r) (i : Fin r) :
      ACStep P (updateRelator P i (P i)⁻¹)
  | mulRight (P : BalancedPresentation r) (i j : Fin r) (hij : i ≠ j) :
      ACStep P (updateRelator P i (P i * P j))
  | conjGen (P : BalancedPresentation r) (i k : Fin r) (sgn : Bool) :
      ACStep P (updateRelator P i (signedGen k sgn * P i * (signedGen k sgn)⁻¹))

/-- Andrews–Curtis equivalence: the reflexive-transitive closure of `ACStep`. -/
inductive ACEquiv {r : ℕ} : BalancedPresentation r → BalancedPresentation r → Prop
  | refl (P : BalancedPresentation r) : ACEquiv P P
  | step {P Q R : BalancedPresentation r} : ACStep P Q → ACEquiv Q R → ACEquiv P R

/-- A balanced presentation is AC-trivial if it is AC-equivalent to the trivial presentation. -/
def ACTrivial {r : ℕ} (P : BalancedPresentation r) : Prop :=
  ACEquiv P (trivialPresentation r)

/-- Apply a free-group endomorphism relator-wise to a balanced presentation. -/
def applyHom {r : ℕ} (φ : FreeGroup (Fin r) →* FreeGroup (Fin r))
    (P : BalancedPresentation r) : BalancedPresentation r :=
  fun i => φ (P i)

/-- Apply a free-group automorphism relator-wise to a balanced presentation. -/
def applyAut {r : ℕ} (φ : MulAut (FreeGroup (Fin r)))
    (P : BalancedPresentation r) : BalancedPresentation r :=
  fun i => φ (P i)

/-- First generator `x` of `F₂`. -/
def genX : FreeGroup (Fin 2) := FreeGroup.of 0

/-- Second generator `y` of `F₂`. -/
def genY : FreeGroup (Fin 2) := FreeGroup.of 1

/-- Baumslag–Solitar relator `x⁻¹ y^n x y^{-(n+1)}` in `F₂`. -/
def baumslagSolitarRelator (n : ℤ) : FreeGroup (Fin 2) :=
  genX⁻¹ * genY ^ n * genX * (genY ^ (n + 1))⁻¹

/-- Swapped Baumslag–Solitar relator `y⁻¹ x^m y x^{-(m+1)}` in `F₂`. -/
def baumslagSolitarRelatorY (m : ℤ) : FreeGroup (Fin 2) :=
  genY⁻¹ * genX ^ m * genY * (genX ^ (m + 1))⁻¹

/-- Miller–Schupp presentation `MS(n, w) = ⟨x, y ∣ x⁻¹ y^n x y^{-(n+1)}, x⁻¹ w⟩`. -/
def millerSchupp (n : ℤ) (w : FreeGroup (Fin 2)) : BalancedPresentation 2 :=
  ![baumslagSolitarRelator n, genX⁻¹ * w]

/-- Solitar–Burns–Macedońska two-parameter tower `SBM(m, n)`. -/
def solitarBurnsMacedonska (m n : ℤ) : BalancedPresentation 2 :=
  ![baumslagSolitarRelator n, baumslagSolitarRelatorY m]

/-- Miller–Schupp benchmark family `P₁(n)`. -/
def millerSchuppP1 (n : ℤ) : BalancedPresentation 2 :=
  millerSchupp n (genX⁻¹ ^ 2 * genY⁻¹ * genX ^ 2 * genY)

/-- Miller–Schupp benchmark family `P₆(n)`. -/
def millerSchuppP6 (n : ℤ) : BalancedPresentation 2 :=
  millerSchupp n (genY * genX ^ 2 * genY⁻¹ * genX⁻¹ ^ 2)

/-- Twisted Baumslag–Solitar relator `x^{a+c} y x^{-a} y` in `F₂`. -/
def twistedBSRelator (a c : ℤ) : FreeGroup (Fin 2) :=
  genX ^ (a + c) * genY * (genX ^ a)⁻¹ * genY

/-- Two-parameter hybrid tower `H(a, n) = ⟨x, y ∣ x⁻¹ y^n x y^{-(n+1)}, x^{a+1} y x^{-a} y⟩`. -/
def hybridTower (a n : ℤ) : BalancedPresentation 2 :=
  ![baumslagSolitarRelator n, twistedBSRelator a 1]

/-- Two-parameter Miller–Schupp family `P₂(a, n)`. -/
def millerSchuppGenP2 (a n : ℤ) : BalancedPresentation 2 :=
  millerSchupp n ((genX ^ a)⁻¹ * genY⁻¹ * genX ^ a * genY⁻¹)

/-- Two-parameter Miller–Schupp family `P₅(a, n)`. -/
def millerSchuppGenP5 (a n : ℤ) : BalancedPresentation 2 :=
  millerSchupp n (genY * genX ^ a * genY * (genX ^ a)⁻¹)

/-- Miller–Schupp benchmark family `P₂(n)`. -/
def millerSchuppP2 (n : ℤ) : BalancedPresentation 2 :=
  millerSchupp n (genX⁻¹ ^ 2 * genY⁻¹ * genX ^ 2 * genY⁻¹)

/-- Miller–Schupp benchmark family `P₅(n)`. -/
def millerSchuppP5 (n : ℤ) : BalancedPresentation 2 :=
  millerSchupp n (genY * genX ^ 2 * genY * genX⁻¹ ^ 2)

/-- Akbulut–Kirby family `AK(n) = ⟨x, y ∣ x^n y^{-(n+1)}, x y x y⁻¹ x⁻¹ y⁻¹⟩`. -/
def akbulutKirby (n : ℤ) : BalancedPresentation 2 :=
  ![genX ^ n * (genY ^ (n + 1))⁻¹, genX * genY * genX * genY⁻¹ * genX⁻¹ * genY⁻¹]

/-- Table-3 minimal representative for benchmark class `22_2`. -/
def table3Rep_22_2 : BalancedPresentation 2 :=
  ![genY⁻¹ ^ 3 * genX * genY ^ 2 * genX⁻¹, genY⁻¹ * genX⁻¹ ^ 7 * genY * genX ^ 6]

/-- Table-3 minimal representative for benchmark class `22_3`. -/
def table3Rep_22_3 : BalancedPresentation 2 :=
  ![genY⁻¹ ^ 3 * genX * genY ^ 2 * genX⁻¹, genY⁻¹ * genX⁻¹ ^ 6 * genY * genX ^ 7]

/-- Table-3 minimal representative for benchmark class `24_2`. -/
def table3Rep_24_2 : BalancedPresentation 2 :=
  ![genY⁻¹ ^ 3 * genX⁻¹ * genY ^ 2 * genX, genY⁻¹ * genX⁻¹ ^ 7 * genY * genX ^ 8]

/-- Table-3 minimal representative for benchmark class `24_3`. -/
def table3Rep_24_3 : BalancedPresentation 2 :=
  ![genY⁻¹ * genX⁻¹ ^ 2 * genY * genX ^ 3, genY⁻¹ ^ 8 * genX⁻¹ * genY ^ 7 * genX]

/-- Swapped twisted Baumslag–Solitar relator `y^{b+d} x y^{-b} x`. -/
def twistedBSRelatorY (b d : ℤ) : FreeGroup (Fin 2) :=
  genY ^ (b + d) * genX * (genY ^ b)⁻¹ * genX

/-- Four-parameter twisted Baumslag–Solitar tower `TBS(a, b, c, d)`. -/
def twistedBSTower (a b c d : ℤ) : BalancedPresentation 2 :=
  ![twistedBSRelator a c, twistedBSRelatorY b d]

/-- Length-14 census class `X1` representative. -/
def length14CensusX1 : BalancedPresentation 2 :=
  ![genX ^ 4 * genY ^ 3, genX * genY * genX * genY ^ 2 * genX * genY⁻¹]

/-- Length-14 census block representative `X1_block2`. -/
def length14CensusX1Block2 : BalancedPresentation 2 :=
  ![genX ^ 2 * genY * genX * genY⁻¹ * genX⁻¹ * genY⁻¹,
    genX * genY * genX⁻¹ * genY * genX * genY⁻¹ ^ 2]

/-- Length-14 census block representative `X1_block3`. -/
def length14CensusX1Block3 : BalancedPresentation 2 :=
  ![genX ^ 2 * genY * genX⁻¹ * genY⁻¹ * genX⁻¹ * genY,
    genX * genY * genX⁻¹ * genY * genX * genY⁻¹ ^ 2]

/-- Length-14 census block representative `X1_block4`. -/
def length14CensusX1Block4 : BalancedPresentation 2 :=
  ![genX ^ 2 * genY * genX⁻¹ * genY, genX * genY ^ 5 * genX * genY⁻¹ ^ 2]

/-- Length-14 census block representative `X3_block2`. -/
def length14CensusX3Block2 : BalancedPresentation 2 :=
  ![genX ^ 2 * genY ^ 2 * genX⁻¹ ^ 2 * genY⁻¹,
    genX * genY * genX * genY * genX⁻¹ * genY⁻¹ ^ 2]

/-- Length-14 census block representative `X4_block2`. -/
def length14CensusX4Block2 : BalancedPresentation 2 :=
  ![genX ^ 2 * genY * genX ^ 2 * genY⁻¹ ^ 2,
    genX * genY ^ 2 * genX * genY⁻¹ * genX⁻¹ * genY⁻¹]

def Claim.acTrivial_solitarBurnsMacedonska_zero_right : Prop :=
  ∀ m : ℤ, ACTrivial (solitarBurnsMacedonska m 0)

def Claim.acTrivial_solitarBurnsMacedonska_neg_one_right : Prop :=
  ∀ m : ℤ, ACTrivial (solitarBurnsMacedonska m (-1))

def Claim.millerSchuppP1_acEquiv_solitarBurnsMacedonska : Prop :=
  ∀ n : ℤ, ACEquiv (millerSchuppP1 n) (solitarBurnsMacedonska 2 n)

def Claim.millerSchuppP1_acEquiv_millerSchuppP6 : Prop :=
  ∀ n : ℤ, ACEquiv (millerSchuppP1 n) (millerSchuppP6 n)

def Claim.acEquiv_autF2_solitarBurnsMacedonska_diag : Prop :=
  ∀ (n : ℤ) (φ : MulAut (FreeGroup (Fin 2))), ACEquiv (applyAut φ (solitarBurnsMacedonska n n)) (solitarBurnsMacedonska n n)

def Claim.acEquiv_autF2_solitarBurnsMacedonska_antidiag : Prop :=
  ∀ (n : ℤ) (φ : MulAut (FreeGroup (Fin 2))), ACEquiv (applyAut φ (solitarBurnsMacedonska n (-(n + 1)))) (solitarBurnsMacedonska n (-(n + 1)))

def Claim.acEquiv_autF2_solitarBurnsMacedonska_two : Prop :=
  ∀ (n : ℤ) (φ : MulAut (FreeGroup (Fin 2))), ACEquiv (applyAut φ (solitarBurnsMacedonska 2 n)) (solitarBurnsMacedonska 2 n)

def Claim.acEquiv_autF2_millerSchuppP1 : Prop :=
  ∀ (n : ℤ) (φ : MulAut (FreeGroup (Fin 2))), ACEquiv (applyAut φ (millerSchuppP1 n)) (millerSchuppP1 n)

def Claim.acEquiv_autF2_hybridTower : Prop :=
  ∀ (a n : ℤ) (φ : MulAut (FreeGroup (Fin 2))), ACEquiv (applyAut φ (hybridTower a n)) (hybridTower a n)

def Claim.acEquiv_hybridTower_reflect_left : Prop :=
  ∀ a n : ℤ, ACEquiv (hybridTower (-a - 1) n) (hybridTower a n)

def Claim.acEquiv_hybridTower_reflect_right : Prop :=
  ∀ a n : ℤ, ACEquiv (hybridTower a (-n - 1)) (hybridTower a n)

def Claim.millerSchuppGenP2_acEquiv_hybridTower : Prop :=
  ∀ a n : ℤ, ACEquiv (millerSchuppGenP2 a n) (hybridTower a n)

def Claim.acEquiv_autF2_millerSchuppGenP2 : Prop :=
  ∀ (a n : ℤ) (φ : MulAut (FreeGroup (Fin 2))), ACEquiv (applyAut φ (millerSchuppGenP2 a n)) (millerSchuppGenP2 a n)

def Claim.millerSchuppGenP2_acEquiv_millerSchuppGenP5 : Prop :=
  ∀ a n : ℤ, ACEquiv (millerSchuppGenP2 a n) (millerSchuppGenP5 a n)

def Claim.millerSchuppP2_acEquiv_millerSchuppP5 : Prop :=
  ∀ n : ℤ, ACEquiv (millerSchuppP2 n) (millerSchuppP5 n)

def Claim.acEquiv_autF2_millerSchuppP2 : Prop :=
  ∀ (n : ℤ) (φ : MulAut (FreeGroup (Fin 2))), ACEquiv (applyAut φ (millerSchuppP2 n)) (millerSchuppP2 n)

def Claim.acEquiv_autF2_millerSchuppP5 : Prop :=
  ∀ (n : ℤ) (φ : MulAut (FreeGroup (Fin 2))), ACEquiv (applyAut φ (millerSchuppP5 n)) (millerSchuppP5 n)

def Claim.collapse_18_3_to_18_1 : Prop :=
  ACEquiv (millerSchuppP2 4) (millerSchuppP5 4)

def Claim.collapse_20_3_to_20_1 : Prop :=
  ACEquiv (millerSchuppP2 5) (millerSchuppP5 5)

def Claim.collapse_22_4_to_22_1 : Prop :=
  ACEquiv (millerSchuppP2 6) (millerSchuppP5 6)

def Claim.collapse_24_4_to_24_1 : Prop :=
  ACEquiv (millerSchuppP2 7) (millerSchuppP5 7)

def Claim.akbulutKirby_acEquiv_hybridTower_one : Prop :=
  ∀ n : ℤ, ACEquiv (akbulutKirby n) (hybridTower 1 n)

def Claim.acEquiv_autF2_akbulutKirby : Prop :=
  ∀ (n : ℤ) (φ : MulAut (FreeGroup (Fin 2))), ACEquiv (applyAut φ (akbulutKirby n)) (akbulutKirby n)

def Claim.acEquiv_akbulutKirby_reflect : Prop :=
  ∀ n : ℤ, ACEquiv (akbulutKirby (-n - 1)) (akbulutKirby n)

def Claim.collapse_15_14_to_15_12 : Prop :=
  ACEquiv (millerSchupp 7 (genY * genX * genY * genY * genX⁻¹ * genY⁻¹ * genY⁻¹)) (millerSchupp 7 (genY * genX * genY * genY * genX⁻¹ * genY⁻¹))

def Claim.collapse_15_12_to_21_34 : Prop :=
  ACEquiv (millerSchupp 7 (genY * genX * genY * genY * genX⁻¹ * genY⁻¹)) (millerSchupp 7 (genY * genX * genY * genY * genX⁻¹))

def Claim.collapse_15_13_to_15_15 : Prop :=
  ACEquiv (millerSchupp 7 (genY * genX⁻¹ * genY⁻¹ * genX * genY⁻¹ * genY⁻¹)) (millerSchupp 7 (genY * genY * genX⁻¹ * genY⁻¹ * genX * genY⁻¹ * genY⁻¹))

def Claim.collapse_21_37_to_15_13 : Prop :=
  ACEquiv (millerSchupp 7 (genX⁻¹ * genY⁻¹ * genX * genY⁻¹ * genY⁻¹)) (millerSchupp 7 (genY * genX⁻¹ * genY⁻¹ * genX * genY⁻¹ * genY⁻¹))

def Claim.collapse_16_6_to_16_10 : Prop :=
  ACEquiv (millerSchupp 6 (genY * genY * genX * genY * genX⁻¹ * genY)) (millerSchupp 6 (genY * genY * genX * genY * genX⁻¹ * genY * genY))

def Claim.collapse_17_1_to_20_9 : Prop :=
  ACEquiv (millerSchupp 6 (genY⁻¹ * genX * genY⁻¹ * genX⁻¹ * genY⁻¹)) (millerSchupp 6 (genX⁻¹ * genY⁻¹ * genX * genY⁻¹))

def Claim.collapse_17_1_to_20_8 : Prop :=
  ACEquiv (millerSchupp 6 (genY * genX * genY * genX⁻¹ * genY⁻¹)) (millerSchupp 6 (genY * genX * genY * genX⁻¹))

def Claim.collapse_20_9_to_17_35 : Prop :=
  ACEquiv (millerSchupp 6 (genX⁻¹ * genY⁻¹ * genX * genY⁻¹)) (millerSchupp 6 (genY * genX⁻¹ * genY⁻¹ * genX * genY⁻¹))

def Claim.collapse_17_41_to_19_37 : Prop :=
  ACEquiv (millerSchupp 7 (genY * genX * genY⁻¹ * genY⁻¹ * genX⁻¹ * genY⁻¹)) (millerSchupp 7 (genY * genX * genY⁻¹ * genY⁻¹ * genX⁻¹))

def Claim.collapse_19_38_to_17_42 : Prop :=
  ACEquiv (millerSchupp 7 (genX⁻¹ * genY⁻¹ * genX * genY * genY)) (millerSchupp 7 (genY * genX⁻¹ * genY⁻¹ * genX * genY * genY))

def Claim.collapse_20_12_to_19_38 : Prop :=
  ACEquiv (millerSchupp 7 (genY⁻¹ * genX * genY * genY * genX⁻¹ * genY⁻¹)) (millerSchupp 7 (genX⁻¹ * genY⁻¹ * genX * genY * genY))

def Claim.collapse_21_36_to_18_6 : Prop :=
  ACEquiv (millerSchupp 7 (genY * genX⁻¹ * genY⁻¹ * genX * genY⁻¹)) (millerSchupp 7 (genY * genY * genX⁻¹ * genY⁻¹ * genX * genY⁻¹))

def Claim.collapse_18_7_to_21_1 : Prop :=
  ACEquiv (millerSchupp 7 (genY * genX * genY * genX⁻¹ * genY⁻¹ * genY⁻¹)) (millerSchupp 7 (genY * genX * genY * genX⁻¹ * genY⁻¹))

def Claim.collapse_18_7_to_23_24 : Prop :=
  ACEquiv (millerSchupp 7 (genY⁻¹ * genX * genY⁻¹ * genX⁻¹ * genY⁻¹ * genY⁻¹)) (millerSchupp 7 (genY⁻¹ * genX * genY⁻¹ * genX⁻¹ * genY⁻¹))

def Claim.collapse_21_1_to_22_13 : Prop :=
  ACEquiv (millerSchupp 7 (genY * genX * genY * genX⁻¹ * genY⁻¹)) (millerSchupp 7 (genY * genX * genY * genX⁻¹))

def Claim.collapse_22_14_to_21_36 : Prop :=
  ACEquiv (millerSchupp 7 (genX⁻¹ * genY⁻¹ * genX * genY⁻¹)) (millerSchupp 7 (genY * genX⁻¹ * genY⁻¹ * genX * genY⁻¹))

def Claim.collapse_22_13_to_23_21 : Prop :=
  ACEquiv (millerSchupp 7 (genY * genX * genY * genX⁻¹)) (millerSchupp 7 (genY * genX * genY * genX⁻¹ * genY))

def Claim.collapse_23_24_to_22_14 : Prop :=
  ACEquiv (millerSchupp 7 (genY⁻¹ * genX * genY⁻¹ * genX⁻¹ * genY⁻¹)) (millerSchupp 7 (genX⁻¹ * genY⁻¹ * genX * genY⁻¹))

def Claim.collapse_19_43_to_23_22 : Prop :=
  ACEquiv (millerSchupp 7 (genY * genY * genX * genY * genX⁻¹ * genY⁻¹ * genY⁻¹)) (millerSchupp 7 (genY * genY * genX * genY * genX⁻¹ * genY⁻¹))

def Claim.collapse_23_23_to_19_48 : Prop :=
  ACEquiv (millerSchupp 7 (genY * genX⁻¹ * genY⁻¹ * genY⁻¹ * genX * genY⁻¹)) (millerSchupp 7 (genY * genY * genX⁻¹ * genY⁻¹ * genY⁻¹ * genX * genY⁻¹))

def Claim.collapse_22_3_to_22_2 : Prop :=
  ACEquiv (millerSchuppP1 6) (millerSchuppP6 6)

def Claim.collapse_24_3_to_24_2 : Prop :=
  ACEquiv (millerSchuppP1 7) (millerSchuppP6 7)

def Claim.collapse_table3_22_3_to_22_2 : Prop :=
  ACEquiv table3Rep_22_3 table3Rep_22_2

def Claim.collapse_table3_24_3_to_24_2 : Prop :=
  ACEquiv table3Rep_24_3 table3Rep_24_2

def Claim.acEquiv_autF2_solitarBurnsMacedonska_right_two : Prop :=
  ∀ (n : ℤ) (φ : MulAut (FreeGroup (Fin 2))), ACEquiv (applyAut φ (solitarBurnsMacedonska n 2)) (solitarBurnsMacedonska n 2)

def Claim.acEquiv_autF2_length14CensusX1 : Prop :=
  ∀ φ : MulAut (FreeGroup (Fin 2)), ACEquiv (applyAut φ length14CensusX1) length14CensusX1

def Claim.collapse_X1_block2_autF2 : Prop :=
  ∀ φ : MulAut (FreeGroup (Fin 2)), ACEquiv (applyAut φ length14CensusX1Block2) length14CensusX1

def Claim.collapse_X1_block3_autF2 : Prop :=
  ∀ φ : MulAut (FreeGroup (Fin 2)), ACEquiv (applyAut φ length14CensusX1Block3) length14CensusX1

def Claim.collapse_X1_block4_autF2 : Prop :=
  ∀ φ : MulAut (FreeGroup (Fin 2)), ACEquiv (applyAut φ length14CensusX1Block4) length14CensusX1

def Claim.acEquiv_twistedBSTower_two_one_length14CensusX1 : Prop :=
  ACEquiv (twistedBSTower 2 1 3 1) length14CensusX1

def Claim.acEquiv_autF2_twistedBSTower_two_one : Prop :=
  ∀ φ : MulAut (FreeGroup (Fin 2)), ACEquiv (applyAut φ (twistedBSTower 2 1 3 1)) (twistedBSTower 2 1 3 1)

def Claim.collapse_X4_nonMS_block_autF2 : Prop :=
  ∀ φ : MulAut (FreeGroup (Fin 2)), ACEquiv (applyAut φ length14CensusX4Block2) (solitarBurnsMacedonska 2 2)

def Claim.collapse_X3_nonMS_block_autF2 : Prop :=
  ∀ φ : MulAut (FreeGroup (Fin 2)), ACEquiv (applyAut φ length14CensusX3Block2) (millerSchuppP2 2)

end TruthMines.Results.AndrewsCurtisConjecture

end
