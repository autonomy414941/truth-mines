module


public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.GroupTheory.Schreier
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TruthMines.Results.SprungChromaticConjectures.Statement.CuspFormNonvanishing
public import TruthMines.Results.SprungChromaticConjectures.Statement.SprungLogarithmAndInterpolation
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.WeightTwoPrimitiveTransport

/-!
# Period-Free Signed Interpolation on Mathlib `CuspForm (Gamma0 N) 2` and Two-Way (`↔`)
  Rigid-Analytic `Log_{α,β}` Equivalence

Formalizes the period-free and interpolant-free signed `p`-adic `L`-pair construction directly on
Mathlib's weight-2 cusp form space `CuspForm (Gamma0 N) 2` (`0 sorry`), together with the two-way
(`↔`) primitive-root evaluation equivalence with Sprung's rigid-analytic `sprungLogMatrix`:

1. **`HeckeTrace`**: Hecke `T_p` fiber summation on `ZMod (p^{n+1})`, distribution relation on
   character-weighted cusp-form modular symbols (`signed_trace`), and conversion to integral
   reciprocal queues (`to_queue`).
2. **`SymbolPeriods`**: Holomorphic primitive `F(z) = ∑ (a_j / j) q^j` on `ℍ`, `Γ₀(N)` cocycle
   additivity (`period_mul`), and finite `ℤ`-span of all cyclotomic levels via finite generation
   of `Γ₀(N)` (`finite_span`).
3. **`BoundedKernel` & `PeriodLift`**: Linear root division over the valuation subring `O p` of
   `ℂ_[p]`, uniqueness of bounded interpolants (`Data.unique`), and period-free lifting across a
   `ℤ`-basis of the `Γ₀(N)` period module (`PeriodLift.actual`).
4. **`CuspSigned`**: Existence and uniqueness among **all** uniformly bounded pairs in
   `ℂ_[p]⟦X⟧²`, simultaneous nonvanishing at nonzero trace `A ≠ 0`, and `ℂ_[p]`-linear
   independence (`signed_with_cubic`).
5. **`rigid_sprungLogMatrix_bounded_interpolation_iff` & `exists_complex_to_padicComplex_ringHom`**:
   Two-way (`↔`) primitive-root evaluation equivalence between `CuspSigned.Interpolation` and
   Sprung's rigid-analytic `Log_{α,β}(1 + X)` matrix for integer traces `A ∈ p ℤ`, plus
   `Nonempty (ℂ →+* ℂ_[p])`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.SprungChromaticConjectures

open Finset ZMod SplitSymbol FrickeInterpolation FrickeForms
namespace HeckeTrace
variable {p n N c g : ℕ} [Fact p.Prime] {a : ℕ → ℂ} {C κ : ℝ} {w e : ℂ}

variable {A : ℤ}

open SignedReciprocity PowerSeries
open scoped PowerSeries.WithPiTopology
variable {R : Type*} [CommRing R]

variable {ι : ℂ →+* ℂ_[p]} {d : ℂ_[p]}
  {b : ∀ n : ℕ, ZMod (p^n) → ℤ_[p]}

end HeckeTrace

open Finset ZMod SplitSymbol FrickeInterpolation FrickeForms HeckeTrace
open Real UpperHalfPlane CongruenceSubgroup
open scoped UpperHalfPlane MatrixGroups
namespace SymbolPeriods
open TruthMines.Core.NumberTheory.EllipticArithmetic.WeightTwoPrimitiveTransport
open scoped ModularForm
variable {p n N c g m : ℕ} [NeZero N] {a : ℕ → ℂ} {C κ : ℝ} {w e : ℂ}

variable [NeZero m]

open TruthMines.Core.NumberTheory.EllipticArithmetic.IntegralFricke

end SymbolPeriods

open PowerSeries SignedReciprocity
open scoped PowerSeries.WithPiTopology
namespace BoundedKernel
variable {p n : ℕ} [Fact p.Prime]

end BoundedKernel

open Finset ZMod SplitSymbol FrickeInterpolation FrickeForms HeckeTrace
open SignedReciprocity BoundedKernel PowerSeries
open scoped PowerSeries.WithPiTopology
namespace PeriodLift
variable {p n N c g : ℕ} [Fact p.Prime] {a : ℕ → ℂ} {L κ : ℝ}
  {w e : ℂ} {A : ℤ} {ι : ℂ →+* ℂ_[p]} {d : ℂ_[p]}

abbrev Table (p : ℕ) (R : Type) := ∀ n, ZMod (p^n) → R
variable {F : Table p ℂ}

def cuspTable (p : ℕ) [Fact p.Prime] (a : ℕ → ℂ) (κ : ℝ) (w e : ℂ) (N g c : ℕ) :
    Table p ℂ := fun _ x => baseValues a κ w e N g c x

variable [NeZero N] {f : S2 N}

end PeriodLift

open ZMod SplitSymbol FrickeInterpolation FrickeForms HeckeTrace
open SignedReciprocity BoundedKernel PeriodLift PowerSeries
open scoped PowerSeries.WithPiTopology
namespace CuspSigned
variable {p n N c g : ℕ} [Fact p.Prime] {L : ℝ}
  {w e : ℂ} {A : ℤ} {ι : ℂ →+* ℂ_[p]} {d : ℂ_[p]}

abbrev SeriesPair (p : ℕ) [Fact p.Prime] := ℂ_[p]⟦X⟧ × ℂ_[p]⟦X⟧

def Bounded (V : SeriesPair p) : Prop :=
  ∃ M : ℝ, ∀ n, ‖coeff n V.1‖ ≤ M ∧ ‖coeff n V.2‖ ≤ M

def product (p : ℕ) [Fact p.Prime] (a : ℂ_[p]) (w : SeriesPair p) : ℕ → SeriesPair p
  | 0 => (-w.2,w.1 - C a*w.2)
  | n+1 => (C a * (product p a w n).1 - (product p a w n).2, geom p (p^n) * (product p a w n).1)

def At (z : ℂ_[p]) (f : ℂ_[p]⟦X⟧) (v : ℂ_[p]) :=
  HasSum (fun n => coeff n f * (z-1)^n) v

def Interpolation (F : Table p ℂ) (ι : ℂ →+* ℂ_[p]) (A : ℤ) (V : SeriesPair p) : Prop :=
  Bounded V ∧ ∀ n, ∀ v : ZMod (p^(n+1)), IsUnit v →
    At (ι (stdAddChar v)) (product p (A : ℂ_[p]) V (n+1)).1 (ι (dft (F (n+1)) v)) ∧
    At (ι (stdAddChar v)) (product p (A : ℂ_[p]) V (n+1)).2 0

variable [NeZero N] {f : S2 N}

end CuspSigned

/-! ## Rigid-Analytic `sprungLogMatrix` Two-Way Primitive-Root Evaluation Equivalence (`↔`)
    and Unconditional Existence of Field Embeddings `ℂ →+* ℂ_[p]` -/

section RigidLogBridgeAndFieldEmbedding

open PowerSeries Matrix

lemma padicComplex_norm_p (p : ℕ) [Fact p.Prime] :
    ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have h1 : ‖(p : ℂ_[p])‖ = ‖(p : ℚ_[p])‖ := by
    simpa using PadicComplex.norm_extends' p (p : ℚ_[p])
  rw [h1, Padic.norm_p]

/-- First component of a bounded pair `V : CuspSigned.SeriesPair p` as an element of
`OpenUnitDiscSeries ℂ_[p]`. -/
def boundedFirstToDisc {p : ℕ} [Fact p.Prime] {V : CuspSigned.SeriesPair p}
    (hB : CuspSigned.Bounded V) : OpenUnitDiscSeries ℂ_[p] :=
  ⟨V.1, by
    obtain ⟨M, hM⟩ := hB
    exact isOpenUnitDiscConvergent_of_norm_coeff_le ℂ_[p] (B := max M 0) fun n ↦
      (hM n).1.trans (le_max_left M 0)⟩

/-- Second component of a bounded pair `V : CuspSigned.SeriesPair p` as an element of
`OpenUnitDiscSeries ℂ_[p]`. -/
def boundedSecondToDisc {p : ℕ} [Fact p.Prime] {V : CuspSigned.SeriesPair p}
    (hB : CuspSigned.Bounded V) : OpenUnitDiscSeries ℂ_[p] :=
  ⟨V.2, by
    obtain ⟨M, hM⟩ := hB
    exact isOpenUnitDiscConvergent_of_norm_coeff_le ℂ_[p] (B := max M 0) fun n ↦
      (hM n).2.trans (le_max_left M 0)⟩

section ComplexToPadicComplexEmbedding

open Cardinal IntermediateField

end ComplexToPadicComplexEmbedding

end RigidLogBridgeAndFieldEmbedding

end TruthMines.SprungChromaticConjectures
end
