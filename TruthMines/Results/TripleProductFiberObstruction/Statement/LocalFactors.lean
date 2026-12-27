/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SelfDualConverseSharpness.Statement.AdmissiblePairs
public import TruthMines.Results.TripleProductFiberObstruction.Statement.Spectrum

/-!
# Character twists of an actual tame induction over ℚ₁₉

Use the Tate factors of SelfDualConverseSharpness, with self-dual Haar
measure for a level-one additive character. Over the unramified quadratic
extension use a residue character of order five, trivial on 19. A choice of
unit of order five fixes the common inertia generator of the Weil model.

The unramified twist of the induction pulls back under the norm. Since the
norm of 19 is 19² its value at 19 in the extension is z². The formula for
an induced character is the Langlands induction constant times the Tate
gamma factor with the trace character. All base quasi-characters and all
complex arguments are included.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open TruthMines.Results.SelfDualConverseSharpness
open TruthMines.Core.NumberTheory.Arith.Local

scoped instance prime19 : Fact (Nat.Prime 19) := ⟨by decide⟩

abbrev Extension := IntermediateField ℚ_[19] (Qpbar 19)

abbrev ground : Extension := ⊥

def uniformizer19 (E : Extension) : Eˣ :=
  Units.mk0 (19 : E) (by norm_num)

structure InducingData where
  E : Extension
  [finite : FiniteDimensional ℚ_[19] E]
  degree : Module.finrank ℚ_[19] E = 2
  unram : E ≤ unram 19
  θ : SmoothChar E
  on_prime : θ.toHom (uniformizer19 E) = 1
  on_principal : ∀ u : Eˣ, u ∈ proPUnits E → θ.toHom u = 1
  order : ∀ t : Eˣ, θ.toHom t ^ 5 = 1
  unit : Eˣ
  unit_fifth : unit ^ 5 = 1
  primitive : IsPrimitiveRoot (θ.toHom unit : ℂ) 5
  ψ : AddChar ground ℂ
  level : IsLevelOneChar ground ψ

attribute [instance] InducingData.finite

def InducingData.root (D : InducingData) : Fifth :=
  ⟨_,D.primitive⟩

/-- Unramified twist on the multiplicative group of a local field. -/
def unramChar (E : Extension) [FiniteDimensional ℚ_[19] E] (z : Circle) : SmoothChar E where
  toHom := {
    toFun := fun t => (Circle.toUnits z) ^ ordInt E t
    map_one' := by
      rw [(ordInt_eq_zero_iff E 1).mpr (by simp), zpow_zero]
    map_mul' := by
      intro a b
      have h : ordInt E (a*b) = ordInt E a + ordInt E b := by
        apply zpow_unifNorm_inj E
        rw [zpow_add₀ (unifNorm_ne_zero E), ← norm_eq_unifNorm_zpow,
          ← norm_eq_unifNorm_zpow, ← norm_eq_unifNorm_zpow, Units.val_mul, norm_mul]
      rw [h, zpow_add] }
  smooth' := by
    refine ⟨1,le_rfl,fun u hu => ?_⟩
    have hn := norm_one_of_norm_sub_one_lt ((mem_idealPow_one_iff E).mp hu)
    change (Circle.toUnits z) ^ ordInt E u = 1
    rw [(ordInt_eq_zero_iff E u).mpr hn,zpow_zero]

abbrev BaseChar := SmoothChar ground

/-- Apply the base quasi-character by the field norm. The unit part
of the inducing character is inverted on the contragredient sheet. -/
def twisted (D : InducingData) (dual : Bool) (χ : BaseChar) : SmoothChar D.E :=
  (if dual then D.θ⁻¹ else D.θ) *
    χ.normPullback (show ground ≤ D.E from bot_le)

/-- The inducing character of the twisted plane or its twisted dual. -/
def inducingLine (D : InducingData) (b : Bool) (χ : BaseChar) (z : Circle) : SmoothChar D.E :=
  twisted D b χ * (unramChar ground (if b then z⁻¹ else z)).normPullback
    (show ground ≤ D.E from bot_le)

/-- Local constant of a single induced plane, in either orientation. -/
def planeGamma (D : InducingData) (dual : Bool) (χ : BaseChar) (s : ℂ) (z : Circle) : ℂ :=
  let h : ground ≤ D.E := bot_le
  tameLanglandsLambda h D.ψ * tateGamma D.E (traceAddChar h D.ψ) s
    (inducingLine D dual χ z)

/-- Character twist of the whole GL₄ input. -/
def gamma (D : InducingData) (z : Twists) (dual : Bool) (χ : BaseChar) (s : ℂ) : ℂ :=
  planeGamma D dual χ s (z 0) * planeGamma D dual χ s (z 1)

/-- The two principal-series lines and the Mellin variable as in
Getz–Gu–Hsu, arXiv:2608.09446v2, Corollary 9.3. -/
def hankelMultiplier (D : InducingData) (z : Twists) (ν₁ ν₂ ξ : BaseChar) : ℂ :=
  gamma D z true ν₁⁻¹ (1/2) * gamma D z true ν₂⁻¹ (1/2) * gamma D z false ξ⁻¹ (1/2)

end TruthMines.Results.TripleProductFiberObstruction
