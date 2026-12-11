import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.Computability.Ackermann
import Mathlib.Computability.Partrec
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Topology.Sets.Closeds
import Mathlib.Topology.Sober

/-!
# Structural Clause Collapses of `EffectiveFaltingsCosets` and `VojtaConjecture`

This module formalizes the verbatim definitions and target `Statement` propositions of two of
Levent Alpöge's forty-one public Lean 4 statement files (released December 7, 2026) —
`EffectiveFaltingsCosets.lean` and `VojtaConjecture.lean` — and proves unconditional
non-weakening structural reductions and top-level clause collapses for both:

1. **Monotonicity, Cut-Out Elimination, and Exact 3-to-2 Collapse of
   `EffectiveFaltingsCosets.Statement`**:
   - Proves projective nonvanishing and unit-scaling invariance of `AbelianVariety.Charts.Coordinates`
     (`coordinates_ne_zero`, `coordinates_smul_unit`).
   - Proves monotonicity of `Bounded`, `Exceptional`, `AlgOfSize`, `SizedSubgroup`, `OffCosetsWith`,
     `CosetsUniform`, and `CosetListWith` using nonnegativity of `coeffHeight`, `boundaryCount`, and
     `1 + Real.log |(discr F : ℝ)|`.
   - `offCutCosetsWith_implies_offCosetsWith` proves `OffCutCosetsWith a B e → OffCosetsWith a B`
     (in particular `CutOutInWeight → AckermannBounds.1`), and `explicitWith_implies_ackermannBounds`
     proves `∀ V : ℕ → ℕ, ExplicitWith V → AckermannBounds`, yielding the exact non-weakening
     3-to-2 top-level equivalence
     `effectiveFaltingsCosetsStatement_iff_two_clauses :
       EffectiveFaltingsCosets.Statement ↔ ExplicitWith vojtaConst ∧ CutOutInWeight`.

2. **Universal Explicit-to-Qualitative Deduction and Exact 2-to-1 Collapse of
   `VojtaConjecture.Statement`**:
   - Proves `vojtaData_exceptional_mono` (`e₁ ≤ e₂ → Δ.exceptional e₁ ⊆ Δ.exceptional e₂`) and
     `supports_subset_exceptional` (`K.support ∪ D.support ∪ A.support ⊆ Δ.exceptional e`).
   - `vojtaExplicitWith_implies_vojtaBothDegrees` proves for arbitrary growth schedules
     `(G : ℕ → ℕ)` and `(T : ℕ → ℕ → ℕ)` that `VojtaExplicitWith G T` unconditionally implies the
     two-regime qualitative clause `VojtaBothDegrees` (constructing proper Zariski-closed
     exceptional loci `Z : Closeds V.X` with `Z ≠ ⊤` at both bounded relative degree `r` and all
     degrees).
   - Specializing to `(fiveExponentials, threeFold)` yields the exact non-weakening 2-to-1 collapse
     `vojtaConjectureStatement_iff_vojtaExplicit :
       VojtaConjecture.Statement ↔ VojtaConjecture.Arithmetic.TowerBounds.vojtaExplicit`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace TruthMines.FaltingsCosetsAndBombieriLang

/-! ## 1. Verbatim Primary-Source Definitions: `EffectiveFaltingsCosets.lean` -/

namespace EffectiveFaltingsCosets

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height
    Module Matrix

abbrev Algebraic := AlgebraicClosure ℚ

abbrev Ground := IntermediateField ℚ Algebraic

structure AbelianVariety (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

variable {K : Ground} {R S : Type} [CommRing R] [CommRing S] {m : ℕ}

noncomputable abbrev specMap (i : R →+* S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom i)

open Classical in
noncomputable def value {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

namespace AbelianVariety

abbrev Point {F : Type} [Field F] (A : AbelianVariety F) (i : F →+* R) : Type :=
  Over.mk (specMap i) ⟶ A.X

variable (A : AbelianVariety K)

structure Charts (m : ℕ) where
  domain : Fin m → A.X.left.Opens
  ratio : ∀ j, Fin m → Γ(A.X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  ratio_self : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = A.X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ A.X.left) i j k,
    ⊤ ≤ P ⁻¹ᵁ domain i → ⊤ ≤ P ⁻¹ᵁ domain j →
      value P _ (ratio j k) = value P _ (ratio j i) * value P _ (ratio i k)
  generate : ∀ j s, ∃ p : MvPolynomial (Fin m) K,
    ∀ (R : Type) [CommRing R] (e : K →+* R) (P : A.Point e),
      ⊤ ≤ P.left ⁻¹ᵁ domain j → value P.left (domain j) s = p.eval₂ e fun i =>
        value P.left _ (ratio j i)

def Charts.Coordinates {A : AbelianVariety K} (c : A.Charts m)
    (P : A.Point (algebraMap K Algebraic))
    (y : Fin m → Algebraic) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ IsUnit (y j) ∧ ∀ i, y i = y j * value P.left _ (c.ratio j i)

end AbelianVariety

end AbelianSetting

namespace Arithmetic.VojtaInequality.EffectiveForm

open MvPolynomial

def jump (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b

def Bounded (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

def Exceptional (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Bounded e H ∧ aeval t H = 0

def AlgOfSize (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  Exceptional g fun o : Option τ => o.elim x y

end Arithmetic.VojtaInequality.EffectiveForm

noncomputable section

namespace Arithmetic.AmpleCotangent

open NumberField Height Module MvPolynomial

variable {F : Type} [Field F] {r : ℕ} {ι : Type}

def Tangent (ρ : ι → MvPolynomial (Fin (r + 1)) F) {L : Type} [Field L] [Algebra F L]
    (x y : Fin (r + 1) → L) : Prop :=
  x ≠ 0 ∧ ∀ i, aeval x (ρ i) = 0 ∧ ∑ l, y l * aeval x (pderiv l (ρ i)) = 0

end Arithmetic.AmpleCotangent

end

noncomputable section

namespace Corollaries.GeneratedCotangent

open NumberField Height Module MvPolynomial

def specialise {k : Type} [CommRing k] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) : MvPolynomial (Fin (r + 1)) k :=
  aeval (fun o : Option (Fin (r + 1)) => o.elim (C θ) X) q

end Corollaries.GeneratedCotangent

end

noncomputable section

namespace Corollaries.LogCotangent

open NumberField Height Module MvPolynomial IsDedekindDomain Arithmetic.AmpleCotangent

variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type}

def Homogeneous {L : Type} [Field L] (ρ : ι → MvPolynomial (Fin (r + 1)) L) : Prop :=
  ∀ i, ∃ e, (ρ i).IsHomogeneous e

def Interior (Λ : Fin (r + 1) → Finset (Fin (r + 1))) {L : Type} [Field L]
    (x : Fin (r + 1) → L) : Prop :=
  ∃ o, Λ o = ∅ ∧ x o ≠ 0

def logValue (M : ℕ) (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k)
    (Λ : Finset (Fin (r + 1))) (b : Fin (r + 1))
    {L : Type} [Field L] [Algebra k L] (x y : Fin (r + 1) → L) : L :=
  (∑ l, aeval x (c l) * (if l ∈ Λ then x b / x l else 1) * y l) / x b ^ (M + 1)

structure LogForms (ρ : ι → MvPolynomial (Fin (r + 1)) k) where
  M : ℕ
  g : ℕ
  c : Fin g → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k
  Λ : Fin (r + 1) → Finset (Fin (r + 1))
  homogeneous : ∀ a b l, (c a b l).IsHomogeneous M
  unit : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L),
    (∀ i, aeval x (ρ i) = 0) → Interior Λ x → ∀ b, x b ≠ 0 → ∀ l ∈ Λ b, x l ≠ 0
  radial : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L),
    (∀ i, aeval x (ρ i) = 0) → Interior Λ x → ∀ a b, x b ≠ 0 → logValue M (c a b) (Λ b) b x x = 0
  glue : ∀ (L : Type) [Field L] [Algebra k L] (x y : Fin (r + 1) → L),
    Tangent ρ x y → Interior Λ x → ∀ a b b', x b ≠ 0 → x b' ≠ 0 →
      logValue M (c a b) (Λ b) b x y = logValue M (c a b') (Λ b') b' x y

namespace LogForms

variable {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : LogForms ρ)

def InChart (o : Fin (r + 1)) {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) : Prop :=
  ω.Λ o = ∅ ∧ x o = 1 ∧ ∀ i, aeval x (ρ i) = 0

def value (a : Fin ω.g) (o : Fin (r + 1)) {L : Type} [Field L] [Algebra k L]
    (x : Fin (r + 1) → L) (D : L → L) : L :=
  ∑ l, aeval x (ω.c a o l) * D (x l)

def Spanning : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (o : Fin (r + 1)) (x : Fin (r + 1) → L), ω.InChart o x →
    ∀ D : Derivation k L L, (∀ a, ω.value a o x D = 0) → ∀ l, D (x l) = 0

def Closed : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (o : Fin (r + 1)) (x : Fin (r + 1) → L), ω.InChart o x →
    ∀ a (D D' : Derivation k L L),
      D (ω.value a o x D') - D' (ω.value a o x D) = ω.value a o x (⁅D, D'⁆ : Derivation k L L)

def boundaryCount {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : ∀ o, ω.Λ o = ∅ → ∃ j, v.valuation F (z o) < v.valuation F (z j)),
      Real.log (Ideal.absNorm v.asIdeal)

def Point (L : Type) [Field L] [Algebra k L] : Type :=
  {P : Projectivization L (Fin (r + 1) → L) // (∀ i, aeval P.rep (ρ i) = 0) ∧ Interior ω.Λ P.rep}

def Point.Has {ω : LogForms ρ} {L : Type} [Field L] [Algebra k L] (P : ω.Point L)
    (x : Fin (r + 1) → L) : Prop :=
  ∃ h : x ≠ 0, Projectivization.mk L x h = P.1

def Point.On {ω : LogForms ρ} {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L]
    (P : ω.Point L) (σ : ι' → MvPolynomial (Fin (r + 1)) E) : Prop :=
  ∀ i, aeval P.1.rep (σ i) = 0

structure GroupLaw where
  group : ∀ (L : Type) [Field L] [Algebra k L], AddCommGroup (ω.Point L)
  n : ℕ
  law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k
  complete : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.Point L) x y, P.Has x → Q.Has y →
    ∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0
  sound : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.Point L) x y, P.Has x → Q.Has y → ∀ j l,
    aeval (Sum.elim x y) (law j l) ≠ 0 →
      ((group L).sub P Q).Has fun l => aeval (Sum.elim x y) (law j l)
  invariant : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.Point L) x y z o o' o'',
    P.Has x → Q.Has y → ((group L).sub P Q).Has z →
      ω.InChart o x → ω.InChart o' y → ω.InChart o'' z →
        ∀ a (D : Derivation k L L), ω.value a o'' z D = ω.value a o x D - ω.value a o' y D

def GroupLaw.Point {ω : LogForms ρ} (_ : ω.GroupLaw) (L : Type) [Field L] [Algebra k L] : Type :=
  ω.Point L

instance {ω : LogForms ρ} (G : ω.GroupLaw) (L : Type) [Field L] [Algebra k L] :
    AddCommGroup (G.Point L) :=
  G.group L

end LogForms

def Sized (g : ℕ) (θ : k) (p : MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∃ q, Arithmetic.VojtaInequality.EffectiveForm.Bounded g q ∧
    GeneratedCotangent.specialise θ q = p

def DataOfSize (g : ℕ) [NumberField k] (θ : k) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) (ω : LogForms ρ) : Prop :=
  IntermediateField.adjoin ℚ {θ} = ⊤ ∧
  (∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧
    Arithmetic.VojtaInequality.EffectiveForm.Bounded g μ ∧ aeval (fun _ => θ) μ = 0) ∧
  Fintype.card ι ≤ g ∧ r + 1 ≤ g ∧ ω.M ≤ g ∧ ω.g ≤ g ∧
  (∀ i, Sized g θ (ρ i)) ∧ ∀ a b l, Sized g θ (ω.c a b l)

end Corollaries.LogCotangent

end

noncomputable section

namespace Corollaries.LogCotangent

open NumberField Height Module MvPolynomial GeneratedCotangent

namespace LogForms

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  (ω : LogForms ρ) {K : Type} [Field K] [Algebra k K]

def IsGenericPoint (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) : Prop :=
  ω.InChart o ξ ∧ IntermediateField.adjoin k (Set.range ξ) = ⊤ ∧
    ∀ (L : Type) [Field L] [Algebra k L] (P : ω.Point L)
      (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ),
        q.IsHomogeneous m → aeval ξ q = 0 → aeval P.1.rep q = 0

end LogForms

end Corollaries.LogCotangent

end

noncomputable section

namespace Corollaries.LogCotangent

open Module MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {ω : LogForms ρ} {K L : Type} [Field K] [Field L] [Algebra k K] [Algebra k L]

namespace LogForms

def Point.Specialises (E : Type) [Field E] [Algebra E K] [Algebra E L]
    (P : ω.Point K) (p : ω.Point L) : Prop :=
  ∀ (q : MvPolynomial (Fin (r + 1)) E) (e : ℕ),
    q.IsHomogeneous e → aeval P.1.rep q = 0 → aeval p.1.rep q = 0

end LogForms

end Corollaries.LogCotangent

end

noncomputable section

namespace Corollaries.LogCotangent

open NumberField Height Module MvPolynomial

def LogForms.GroupLaw.SizedSubgroup {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ} (G : ω.GroupLaw) (g : ℕ)
    {E : Type} [Field E] [Algebra k E] (H : AddSubgroup (G.Point E)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra E L) (_ : IsScalarTower k E L)
    (δ : G.Point L) (o : Fin (r + 1)) (b : Fin (r + 1) → L) (T : Finset (Fin (r + 1))),
      δ.Has b ∧ b o = 1 ∧ AlgebraicIndependent E (fun t : T => b t) ∧
      (∀ l, Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize g (fun t : T => b t) (b l)) ∧
      ∀ p : G.Point E, p ∈ H ↔ δ.Specialises E p

def LogForms.GroupLaw.LawsOfSize {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ}
    (G : ω.GroupLaw) (g : ℕ) (θ : k) : Prop :=
  ∀ j l, ∃ q, Arithmetic.VojtaInequality.EffectiveForm.Bounded g q ∧
    aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = G.law j l

def CosetListWith (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ → ∀ (ω : LogForms ρ) (G : ω.GroupLaw),
      ω.Spanning → ω.Closed → DataOfSize g θ ρ ω → G.LawsOfSize g θ →
      ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K),
        ω.IsGenericPoint o ζ →
        ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous σ → (∀ i, Sized g θ (σ i)) →
          ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E]
            [Algebra F E] [IsScalarTower k F E] [IsAlgClosure F E]
            (z : Fin (r + 1) → F) (P : G.Point E),
            P.Has (fun l => algebraMap F E (z l)) → P.On σ →
            ∃ (H : AddSubgroup (G.Point E)) (Q : G.Point E) (F' : IntermediateField F E)
              (_ : NumberField F') (y : Fin (r + 1) → F'),
              G.SizedSubgroup (A g) H ∧ Q.Has (fun l => (y l : E)) ∧ P - Q ∈ H ∧
              (∀ b ∈ H, (Q + b).On σ) ∧ finrank F F' ≤ A g ∧
              logHeight y ≤ A g * ω.boundaryCount z +
                B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def coeffHeight {F τ : Type} [Field F] [NumberField F] (p : MvPolynomial τ F) : ℝ :=
  ∑ α ∈ p.support, logHeight₁ (p.coeff α)

def CosetsUniform (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) F), Homogeneous ρ → ∀ (ω : LogForms ρ) (G : ω.GroupLaw),
      ω.Spanning → ω.Closed → ∀ σ : ι' → MvPolynomial (Fin (r + 1)) F, Homogeneous σ →
        Fintype.card ι + Fintype.card ι' + r + ω.M + ω.g ≤ g →
        (∀ i, (ρ i).totalDegree ≤ g) → (∀ i, (σ i).totalDegree ≤ g) →
        ∀ (E : Type) [Field E] [Algebra F E] [IsAlgClosure F E]
          (z : Fin (r + 1) → F) (P : G.Point E),
          P.Has (fun l => algebraMap F E (z l)) → P.On σ →
          (∃ H : AddSubgroup (G.Point E), Infinite H ∧ ∀ b ∈ H, (P + b).On σ) ∨
            logHeight z ≤ A g * (ω.boundaryCount z + ∑ i, coeffHeight (ρ i) +
              ∑ i, coeffHeight (σ i) + ∑ a, ∑ b, ∑ l, coeffHeight (ω.c a b l)) +
              B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end Corollaries.LogCotangent

end

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial
  Corollaries.LogCotangent

def AbelianVariety.Charts.IsLawOn {F : Ground} {A : AbelianVariety F} {r n : ℕ}
    (c : A.Charts (r + 1)) (X : Set A.X.left)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F) : Prop :=
  ∀ (P Q : A.Point (algebraMap F Algebraic)) x y,
    Set.range P.left ⊆ X → Set.range Q.left ⊆ X → c.Coordinates P x → c.Coordinates Q y →
      (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
        ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 →
          c.Coordinates (P * Q⁻¹) fun l => aeval (Sum.elim x y) (law j l)

def OffCosetsWith (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Ground) [NumberField F] (A : AbelianVariety F) (r : ℕ)
    (c : A.Charts (r + 1)) (X : Set A.X.left) (m n : ℕ)
    (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F),
    Homogeneous σ →
    (∀ y : Fin (r + 1) → Algebraic, y ≠ 0 →
      ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.Coordinates P y ∧ Set.range P.left ⊆ X)) →
    c.IsLawOn X law → m + n + r ≤ g →
    (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∀ (P : A.Point (algebraMap F Algebraic)) (z : Fin (r + 1) → F),
      c.Coordinates P (fun l => z l) → Set.range P.left ⊆ X →
      (∃ H : Subgroup (A.Point (algebraMap F Algebraic)),
        Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
        logHeight z ≤ a g * (∑ i, coeffHeight (σ i) + ∑ j, ∑ l, coeffHeight (law j l)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def AdditionLawsExist : Prop :=
  ∀ (F : Ground) [NumberField F] (A : AbelianVariety F) (r : ℕ)
    (c : A.Charts (r + 1)) (X : Set A.X.left), IsClosed X →
      ∃ (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
        (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F),
        Homogeneous σ ∧
        (∀ y : Fin (r + 1) → Algebraic, y ≠ 0 →
          ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.Coordinates P y ∧ Set.range P.left ⊆ X)) ∧
        c.IsLawOn X law

end AbelianSetting

namespace Arithmetic.ConstantTuple

def constantSizeC (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ (k + 4)

end Arithmetic.ConstantTuple

namespace Arithmetic.BoundConstants.ConstantFamily

def comparisonConstant (b n k : ℕ) : ℕ :=
  let E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
  let Ab := 4 * n * (5 + (b + 2) * E + 2 * b)
  let H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2)
  let Y := 7 * n * H * b * E ^ 3 * Ab ^ 2
  100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) + 100

def comparisonConstantDiagonal (k : ℕ) : ℕ := comparisonConstant (k ^ 2) k k

end Arithmetic.BoundConstants.ConstantFamily

namespace Arithmetic.BoundConstants

def auxiliaryConstant (m : ℕ) : ℕ := 2 ^ 2 ^ (100000 * m + 100000)

def constantM (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))

def constantC (F : ℕ → ℕ) (k : ℕ) : ℕ :=
  (F (ConstantTuple.constantSizeC k) + 1) * ConstantTuple.constantSizeC k

def constantH (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2

def derivativeConstant (D P : ℕ → ℕ) : ℕ → ℕ := constantH (constantC (constantM D P))

def constantZero : ℕ → ℕ :=
  derivativeConstant ConstantFamily.comparisonConstantDiagonal auxiliaryConstant

end Arithmetic.BoundConstants

namespace Arithmetic

def primitiveElementConstant (d : ℕ) : ℕ := 16 * (d + 1) ^ 3

def normFormConstant (d : ℕ) : ℕ := 16 * (d + 2) ^ 5

def cRel (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5

def blockSize (k : ℕ) : ℕ :=
  32 * (k + 1) ^ 2 * (cRel k k + normFormConstant k + primitiveElementConstant k)

end Arithmetic

namespace Arithmetic.VojtaInequality.EffectiveForm

def baseBound (B blockSize : ℕ → ℕ) (k : ℕ) : ℕ :=
  (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (B (blockSize j) + 1) * (blockSize j + 1)

def vojtaBound (B blockSize : ℕ → ℕ) : ℕ → ℕ := jump^[7] (baseBound B blockSize)

end Arithmetic.VojtaInequality.EffectiveForm

namespace Arithmetic.VojtaEffective

open Arithmetic Arithmetic.VojtaInequality Arithmetic.VojtaInequality.EffectiveForm

def vojtaConst : ℕ → ℕ := vojtaBound BoundConstants.constantZero blockSize

end Arithmetic.VojtaEffective

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial
  Corollaries.LogCotangent

def AbelianVariety.Charts.IsCutOut {F : Ground} {A : AbelianVariety F} {r : ℕ}
    (c : A.Charts (r + 1)) (e : ℕ) (S : Set (A.Point (algebraMap F Algebraic))) : Prop :=
  ∃ (κ : Type) (τ : κ → MvPolynomial (Fin (r + 1)) Algebraic),
    Homogeneous τ ∧ (∀ i, (τ i).totalDegree ≤ e) ∧
    ∀ y : Fin (r + 1) → Algebraic, y ≠ 0 →
      ((∀ i, eval y (τ i) = 0) ↔ ∃ b ∈ S, c.Coordinates b y)

def OffCutCosetsWith (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (e : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Ground) [NumberField F] (A : AbelianVariety F) (r : ℕ)
    (c : A.Charts (r + 1)) (X : Set A.X.left) (m n : ℕ)
    (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F),
    Homogeneous σ →
    (∀ y : Fin (r + 1) → Algebraic, y ≠ 0 →
      ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.Coordinates P y ∧ Set.range P.left ⊆ X)) →
    c.IsLawOn X law → m + n + r ≤ g →
    (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∀ (P : A.Point (algebraMap F Algebraic)) (z : Fin (r + 1) → F),
      c.Coordinates P (fun l => z l) → Set.range P.left ⊆ X →
      (∃ H : Subgroup (A.Point (algebraMap F Algebraic)),
        Infinite H ∧ c.IsCutOut (e g) H ∧ c.IsCutOut (e g) ((P * ·) '' H) ∧
        ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
        logHeight z ≤ a g * (∑ i, coeffHeight (σ i) + ∑ j, ∑ l, coeffHeight (law j l)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end AbelianSetting

def ExplicitWith (V : ℕ → ℕ) : Prop :=
  (∀ j : ℕ, Computable (Arithmetic.VojtaInequality.EffectiveForm.jump^[j] V)) ∧
  (∀ j b : ℕ, Arithmetic.VojtaInequality.EffectiveForm.jump^[j] V b ≤ ack (12 + j) (b + 5)) ∧
  AbelianSetting.AdditionLawsExist ∧
  (AbelianSetting.OffCosetsWith (Arithmetic.VojtaInequality.EffectiveForm.jump^[5] V)
    fun g d => Arithmetic.VojtaInequality.EffectiveForm.jump^[5] V (g + d)) ∧
  (Corollaries.LogCotangent.CosetsUniform (Arithmetic.VojtaInequality.EffectiveForm.jump^[4] V)
    fun g d => Arithmetic.VojtaInequality.EffectiveForm.jump^[4] V (g + d)) ∧
  Corollaries.LogCotangent.CosetListWith (Arithmetic.VojtaInequality.EffectiveForm.jump^[6] V)
    fun g d => Arithmetic.VojtaInequality.EffectiveForm.jump^[6] V (g + d)

def AckermannBounds : Prop :=
  (AbelianSetting.OffCosetsWith (fun g => ack 17 (g + 5)) fun g d => ack 17 (g + d + 5)) ∧
  Corollaries.LogCotangent.CosetListWith (fun g => ack 18 (g + 5)) fun g d => ack 18 (g + d + 5)

def CutOutInWeight : Prop :=
  AbelianSetting.OffCutCosetsWith (fun g => ack 17 (g + 5)) (fun g d => ack 17 (g + d + 5))
    fun g => (g + 2) ^ (2 * (g + 2) ^ 2)

def Statement : Prop :=
  ExplicitWith Arithmetic.VojtaEffective.vojtaConst ∧ AckermannBounds ∧ CutOutInWeight

end EffectiveFaltingsCosets

/-! ## 2. Projective Chart Laws, Monotonicity, and 3-to-2 Collapse of `EffectiveFaltingsCosets` -/

section EffectiveFaltingsCosetsReductions

open EffectiveFaltingsCosets
open EffectiveFaltingsCosets.AbelianSetting
open EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm
open EffectiveFaltingsCosets.Corollaries.LogCotangent

/-- Every chart coordinate tuple `y` representing a point `P` (`c.Coordinates P y`) is nonzero. -/
theorem coordinates_ne_zero {K : Ground} {m : ℕ} {A : AbelianVariety K} (c : A.Charts m)
    {P : A.Point (algebraMap K Algebraic)} {y : Fin m → Algebraic}
    (hy : c.Coordinates P y) : y ≠ 0 := by
  rcases hy with ⟨j, _, hUnit, _⟩
  intro h0
  have hZero : y j = 0 := congrFun h0 j
  exact hUnit.ne_zero hZero

/-- `c.Coordinates P y` is invariant under projective scaling by any unit `u ∈ Algebraic`. -/
theorem coordinates_smul_unit {K : Ground} {m : ℕ} {A : AbelianVariety K} (c : A.Charts m)
    {P : A.Point (algebraMap K Algebraic)} {y : Fin m → Algebraic}
    (hy : c.Coordinates P y) {u : Algebraic} (hu : IsUnit u) :
    c.Coordinates P (u • y) := by
  rcases hy with ⟨j, hDom, hUnit, hEq⟩
  refine ⟨j, hDom, hu.mul hUnit, fun i => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hEq i, mul_assoc]

/-- Monotonicity of `Bounded g P` in the size parameter `g`. -/
theorem bounded_mono {g₁ g₂ : ℕ} (hg : g₁ ≤ g₂) {σ : Type} {P : MvPolynomial σ ℤ}
    (h : Bounded g₁ P) : Bounded g₂ P :=
  ⟨le_trans h.1 hg, le_trans h.2 (Nat.pow_le_pow_right (n := 2) (by omega) hg)⟩

/-- Monotonicity of `Exceptional e t` in `e`. -/
theorem exceptional_mono {e₁ e₂ : ℕ} (he : e₁ ≤ e₂) {σ F : Type} [CommRing F] {t : σ → F}
    (h : Exceptional e₁ t) : Exceptional e₂ t := by
  rcases h with ⟨H, hNe, hB, hEval⟩
  exact ⟨H, hNe, bounded_mono he hB, hEval⟩

/-- Monotonicity of `AlgOfSize g y x` in `g`. -/
theorem algOfSize_mono {g₁ g₂ : ℕ} (hg : g₁ ≤ g₂) {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : AlgOfSize g₁ y x) : AlgOfSize g₂ y x :=
  exceptional_mono hg h

/-- Monotonicity of `LogForms.GroupLaw.SizedSubgroup` in the size parameter `g`. -/
theorem sizedSubgroup_mono {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ} (G : ω.GroupLaw)
    {g₁ g₂ : ℕ} (hg : g₁ ≤ g₂) {E : Type} [Field E] [Algebra k E]
    {H : AddSubgroup (G.Point E)} (h : G.SizedSubgroup g₁ H) :
    G.SizedSubgroup g₂ H := by
  rcases h with ⟨L, iF, iAk, iAE, iST, δ, o, b, T, hHas, hbo, hInd, hAlg, hSpec⟩
  exact ⟨L, iF, iAk, iAE, iST, δ, o, b, T, hHas, hbo, hInd,
    fun l => algOfSize_mono hg (hAlg l), hSpec⟩

private lemma log_natCast_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ))

/-- Every polynomial coefficient height `coeffHeight p` is nonnegative. -/
theorem coeffHeight_nonneg {F τ : Type} [Field F] [NumberField F] (p : MvPolynomial τ F) :
    0 ≤ coeffHeight p :=
  Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _

/-- Every logarithmic boundary count `ω.boundaryCount z` is nonnegative. -/
theorem boundaryCount_nonneg {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : LogForms ρ)
    {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) :
    0 ≤ ω.boundaryCount z := by
  dsimp [LogForms.boundaryCount]
  refine finsum_nonneg fun v => ?_
  refine finsum_nonneg fun _ => ?_
  exact log_natCast_nonneg _

/-- Every number field `F` satisfies `1 ≤ 1 + Real.log |(discr F : ℝ)|`. -/
theorem one_le_one_add_log_abs_discr (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log |(NumberField.discr F : ℝ)| := by
  have h1 : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
  have hcast : ((|NumberField.discr F| : ℤ) : ℝ) = |(NumberField.discr F : ℝ)| := Int.cast_abs
  have hLog : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    rw [← hcast]
    exact Real.log_nonneg (by exact_mod_cast h1)
  linarith

/-- Monotonicity of `OffCosetsWith a B` in the growth schedules `(a, B)`. -/
theorem offCosetsWith_mono {a₁ a₂ : ℕ → ℕ} {B₁ B₂ : ℕ → ℕ → ℕ}
    (ha : ∀ g, a₁ g ≤ a₂ g) (hB : ∀ g d, B₁ g d ≤ B₂ g d)
    (h : OffCosetsWith a₁ B₁) : OffCosetsWith a₂ B₂ := by
  intro g F _ A r c X m n σ law hHom hIFF hLaw hmnr hDegσ hDegLaw P z hCoord hRange
  rcases h g F A r c X m n σ law hHom hIFF hLaw hmnr hDegσ hDegLaw P z hCoord hRange with
    hCoset | hBound
  · exact Or.inl hCoset
  · right
    have hSumNonneg :
        0 ≤ ∑ i, coeffHeight (σ i) + ∑ j, ∑ l, coeffHeight (law j l) :=
      add_nonneg (Finset.sum_nonneg fun _ _ => coeffHeight_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => coeffHeight_nonneg _)
    have hDiscNonneg : 0 ≤ 1 + Real.log |(NumberField.discr F : ℝ)| :=
      le_trans zero_le_one (one_le_one_add_log_abs_discr F)
    have haR : (a₁ g : ℝ) ≤ (a₂ g : ℝ) := by exact_mod_cast ha g
    have hBR : (B₁ g (Module.finrank ℚ F) : ℝ) ≤ (B₂ g (Module.finrank ℚ F) : ℝ) := by
      exact_mod_cast hB g (Module.finrank ℚ F)
    refine hBound.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right haR hSumNonneg
    · exact mul_le_mul_of_nonneg_right hBR hDiscNonneg

/-- Monotonicity of `CosetListWith A B` in the growth schedules `(A, B)`. -/
theorem cosetListWith_mono {A₁ A₂ : ℕ → ℕ} {B₁ B₂ : ℕ → ℕ → ℕ}
    (hA : ∀ g, A₁ g ≤ A₂ g) (hB : ∀ g d, B₁ g d ≤ B₂ g d)
    (h : CosetListWith A₁ B₁) : CosetListWith A₂ B₂ := by
  intro g k _ _ θ r ι ι' _ ρ hHomρ ω G hSpan hClosed hData hLaws K _ _ o ζ hGen σ hHomσ hSizedσ
    F E _ _ _ _ _ _ _ _ z P hHas hOn
  obtain ⟨H, Q, F', iNF', y, hSizedH, hQHas, hPQ, hCosetOn, hRank, hHeight⟩ :=
    h g k θ r ι ι' ρ hHomρ ω G hSpan hClosed hData hLaws K o ζ hGen σ hHomσ hSizedσ
      F E z P hHas hOn
  refine ⟨H, Q, F', iNF', y, sizedSubgroup_mono G (hA g) hSizedH, hQHas, hPQ, hCosetOn,
    le_trans hRank (hA g), hHeight.trans (add_le_add ?_ ?_)⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA g) (boundaryCount_nonneg ω z)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB g (Module.finrank ℚ F))
      (le_trans zero_le_one (one_le_one_add_log_abs_discr F))

/-- `OffCutCosetsWith a B e` unconditionally implies `OffCosetsWith a B` by forgetting the
degree-`e g` polynomial cut-out witnesses on `H` and `P * H`. -/
theorem offCutCosetsWith_implies_offCosetsWith {a : ℕ → ℕ} {B : ℕ → ℕ → ℕ} {e : ℕ → ℕ}
    (hCut : OffCutCosetsWith a B e) : OffCosetsWith a B := by
  intro g F _ A r c X m n σ law hHom hIFF hLaw hmnr hDegσ hDegLaw P z hCoord hRange
  rcases hCut g F A r c X m n σ law hHom hIFF hLaw hmnr hDegσ hDegLaw P z hCoord hRange with
    ⟨H, hInf, _, _, hSub⟩ | hBound
  · exact Or.inl ⟨H, hInf, hSub⟩
  · exact Or.inr hBound

/-- `CutOutInWeight` unconditionally implies the first clause of `AckermannBounds`. -/
theorem cutOutInWeight_implies_ackermannOffCosets (h : CutOutInWeight) :
    OffCosetsWith (fun g => ack 17 (g + 5)) (fun g d => ack 17 (g + d + 5)) :=
  offCutCosetsWith_implies_offCosetsWith h

/-- For **every** base schedule `V : ℕ → ℕ`, `ExplicitWith V` unconditionally implies
`AckermannBounds`. -/
theorem explicitWith_implies_ackermannBounds (V : ℕ → ℕ) (hExp : ExplicitWith V) :
    AckermannBounds := by
  rcases hExp with ⟨_, hAck, _, hOff, _, hList⟩
  refine ⟨?_, ?_⟩
  · refine offCosetsWith_mono (fun g => ?_) (fun g d => ?_) hOff
    · simpa using hAck 5 g
    · simpa [Nat.add_assoc] using hAck 5 (g + d)
  · refine cosetListWith_mono (fun g => ?_) (fun g d => ?_) hList
    · simpa using hAck 6 g
    · simpa [Nat.add_assoc] using hAck 6 (g + d)

/-- Exact non-weakening 3-to-2 collapse of `EffectiveFaltingsCosets.Statement`:
`AckermannBounds` is completely implied by `ExplicitWith vojtaConst`. -/
theorem effectiveFaltingsCosetsStatement_iff_two_clauses :
    EffectiveFaltingsCosets.Statement ↔
      ExplicitWith EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst ∧
      CutOutInWeight := by
  constructor
  · rintro ⟨hExp, _, hCut⟩
    exact ⟨hExp, hCut⟩
  · rintro ⟨hExp, hCut⟩
    exact ⟨hExp, explicitWith_implies_ackermannBounds _ hExp, hCut⟩

end EffectiveFaltingsCosetsReductions

/-! ## 3. Verbatim Primary-Source Definitions: `VojtaConjecture.lean` -/

namespace VojtaConjecture

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

namespace Arithmetic.VojtaInequality.EffectiveForm

open MvPolynomial

def Bounded (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

def Exceptional (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Bounded e H ∧ aeval t H = 0

def AlgOfSize (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  Exceptional g fun o : Option τ => o.elim x y

noncomputable abbrev generatedField {ι K : Type} [Field K] [CharZero K] (w : ι → K) :
    IntermediateField ℚ K :=
  IntermediateField.adjoin ℚ (Set.range w)

end Arithmetic.VojtaInequality.EffectiveForm

section

universe u

namespace Arithmetic.VojtaInequality.SchemeSetting

open AlgebraicGeometry

def IsRegularAt {X : Scheme.{u}} [IsIntegral X] (x : X) (y : X.functionField) : Prop :=
  y ∈ Set.range (algebraMap (X.presheaf.stalk x) X.functionField)

end Arithmetic.VojtaInequality.SchemeSetting

end

noncomputable section

namespace Arithmetic.CompleteVarieties

open AlgebraicGeometry CategoryTheory NumberField Module IsLocalRing Filter
  Arithmetic.VojtaInequality.SchemeSetting

abbrev Place (F : Type) [Field F] [NumberField F] : Type := InfinitePlace F ⊕ FinitePlace F

namespace Place

variable {F : Type} [Field F] [NumberField F]

def norm : Place F → F → ℝ
  | .inl v, x => v x ^ v.mult
  | .inr v, x => v x

def logNorm : Place F → ℝ
  | .inl _ => 0
  | .inr v => Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)

def bound (w : Place F) (N : ℕ+) : ℝ := max (w.norm ((N : ℕ) : F)) (w.norm ((N : ℕ) : F))⁻¹

def LiesOver {k : Type} [Field k] [NumberField k] [Algebra k F] (w : Place F) (v : Place k) :
    Prop :=
  ∀ c : k, w.norm (algebraMap k F c) < 1 ↔ v.norm c < 1

end Place

def IsPartOfParameters {R : Type} [CommRing R] [IsLocalRing R] {r : ℕ} (z : Fin r → R) : Prop :=
  (∀ i, z i ∈ maximalIdeal R) ∧
    ∀ c : Fin r → R, ∑ i, c i * z i ∈ maximalIdeal R ^ 2 → ∀ i, c i ∈ maximalIdeal R

def HasNormalCrossings {A : Type} [CommRing A] [IsLocalRing A] (h : A) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R) (_ : Algebra A R),
    Module.Flat A R ∧ Algebra.FormallySmooth A R ∧
      (maximalIdeal A).map (algebraMap A R) = maximalIdeal R ∧
      ∃ (r : ℕ) (z : Fin r → AdicCompletion (maximalIdeal R) R),
        IsPartOfParameters z ∧ Associated (algebraMap R _ (algebraMap A R h)) (∏ i, z i)

structure Variety (k : Type) [Field k] : Type 1 where
  X : Scheme.{0}
  toBase : X ⟶ Spec (CommRingCat.of k)
  [isIntegral : IsIntegral X]
  [isProper : IsProper toBase]
  dim : ℕ
  [smooth : SmoothOfRelativeDimension dim toBase]
  [algebra : Algebra k X.functionField]
  algebraMap_eq : algebraMap k X.functionField =
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ toBase.appTop ≫
      X.presheaf.germ ⊤ (genericPoint X) trivial).hom

attribute [instance] Variety.isIntegral Variety.isProper Variety.smooth Variety.algebra

namespace Variety

variable {k : Type} [Field k] (V : Variety k)

abbrev K : Type := V.X.functionField

structure Point (F : Type) [Field F] [Algebra k F] where
  pt : V.X
  eval : V.X.presheaf.stalk pt →+* F
  isLocalHom : IsLocalHom eval
  eval_const : ∀ c a, algebraMap _ V.K a = algebraMap k V.K c → eval a = algebraMap k F c

variable {V}

def Point.value {F : Type} [Field F] [Algebra k F] (P : V.Point F) : V.K → F :=
  Function.extend (algebraMap (V.X.presheaf.stalk P.pt) V.K) P.eval 0

def IsUnitAt (x : V.X) (f : V.K) : Prop := f ≠ 0 ∧ IsRegularAt x f ∧ IsRegularAt x f⁻¹

def IsCoordinates (U : V.X.affineOpens) {s : ℕ} (t : Fin s → V.K) : Prop :=
  ∀ f, (∀ x ∈ U.1, IsRegularAt x f) ↔ f ∈ Algebra.adjoin k (Set.range t)

def wedge (z : Fin V.dim → V.K) : ⋀[V.K]^V.dim Ω[V.K⁄k] :=
  exteriorPower.ιMulti V.K V.dim fun i => KaehlerDifferential.D k V.K (z i)

def IsRegularFormAt (x : V.X) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ∃ (T : ℕ) (c : Fin T → V.K) (z : Fin T → Fin V.dim → V.K), (∀ a, IsRegularAt x (c a)) ∧
    (∀ a i, IsRegularAt x (z a i)) ∧ ω = ∑ a, c a • wedge (z a)

variable (V) in
structure Divisor where
  eqn : V.X → V.K
  locally : ∀ x, ∃ U : V.X.Opens, x ∈ U ∧ ∀ y ∈ U, IsUnitAt y (eqn x / eqn y)

namespace Divisor

variable (D : V.Divisor)

def IsEquationOn (U : V.X.affineOpens) (f : V.K) : Prop := ∀ x ∈ U.1, IsUnitAt x (f / D.eqn x)

def support : Set V.X := {x | ¬ IsUnitAt x (D.eqn x)}

def IsSection (m : ℕ) (f : V.K) : Prop := ∀ x, IsRegularAt x (f * D.eqn x ^ m)

def IsBig : Prop :=
  ∃ c > (0 : ℝ), ∃ᶠ m : ℕ in atTop,
    c * m ^ V.dim ≤ finrank k (Submodule.span k {f | D.IsSection m f})

def IsDivisorOf (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ω ≠ 0 ∧ ∀ x f, IsRegularFormAt x (f • ω) ↔ IsRegularAt x (f * D.eqn x)

def IsCanonical : Prop := ∃ ω, D.IsDivisorOf ω

def IsNormalCrossings : Prop := ∀ x : V.X, IsClosed ({x} : Set V.X) →
  ∃ h : V.X.presheaf.stalk x, algebraMap _ V.K h = D.eqn x ∧ HasNormalCrossings h

end Divisor

variable (V) in
def LocalHeight : Type 1 :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.Point F → Place F → ℝ

def Divisor.IsWeilFunction (D : V.Divisor) (l : V.LocalHeight) : Prop :=
  ∀ x : V.X, ∃ (U : V.X.affineOpens) (f : V.K) (s : ℕ) (t : Fin s → V.K),
    x ∈ U.1 ∧ D.IsEquationOn U f ∧ IsCoordinates U t ∧
    ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F]
      (P : V.Point F) (w : Place F),
      P.pt ∈ U.1 → P.pt ∉ D.support → (∀ j, w.norm (P.value (t j)) ≤ w.bound N) →
        |l F P w + Real.log (w.norm (P.value f))| ≤ Real.log (w.bound N')

namespace LocalHeight

variable (l : V.LocalHeight) {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.Point F)

def height : ℝ := (∑ᶠ w, l F P w) / finrank k F

variable [NumberField k] (S : Finset (Place k))

def truncatedCount : ℝ :=
  (∑ᶠ (w : Place F) (_ : ∀ v ∈ S, ¬ w.LiesOver v), min (l F P w) w.logNorm) / finrank k F

end LocalHeight

end Variety

def factorial (g : ℕ) : ℕ+ := ⟨g.factorial, g.factorial_pos⟩

namespace Variety

open Arithmetic.VojtaInequality.EffectiveForm

variable {k : Type} [Field k] [NumberField k] (V : Variety k)

instance : CharZero V.K := charZero_of_injective_algebraMap (algebraMap k V.K).injective

structure Atlas (q s : ℕ) where
  U : Fin (q + 1) → V.X.affineOpens
  t : Fin (q + 1) → Fin s → V.K
  base : Fin V.dim → Fin s
  covers : ∀ x, ∃ i, x ∈ (U i).1
  coordinates : ∀ i, IsCoordinates (U i) (t i)
  ne_zero : ∀ i j, t i j ≠ 0
  generates : generatedField (t 0) = ⊤
  independent : AlgebraicIndependent ℚ (t 0 ∘ base)

variable {V} {q s : ℕ}

def Atlas.τ (𝒜 : V.Atlas q s) : Fin V.dim → V.K := 𝒜.t 0 ∘ 𝒜.base

def Atlas.Size (𝒜 : V.Atlas q s) (g : ℕ) : Prop := q + s ≤ g ∧ ∀ i j, AlgOfSize g 𝒜.τ (𝒜.t i j)

def Atlas.IsEquation (𝒜 : V.Atlas q s) (g : ℕ) (D : V.Divisor) (i : Fin (q + 1)) (f : V.K) :
    Prop :=
  D.IsEquationOn (𝒜.U i) f ∧ AlgOfSize g 𝒜.τ f

def Divisor.IsBigBy (A : V.Divisor) (m : ℕ) (σ : Fin (V.dim + 1) → V.K) : Prop :=
  0 < m ∧ σ 0 ≠ 0 ∧ (∀ l, A.IsSection m (σ l)) ∧
    AlgebraicIndependent k fun l : Fin V.dim => σ l.succ / σ 0

end Variety

end Arithmetic.CompleteVarieties

namespace Arithmetic.VojtaInequality.SharpForm

def fiveExponentials (b : ℕ) : ℕ := AbcStatement.tower 5 (10 ^ 16 * (b + 1) ^ 5)

def threeFold (b j : ℕ) : ℕ := AbcStatement.tower 3 ((j + 2) ^ 2 ^ (2 * 10 ^ 15 * (b + 1) ^ 5))

end Arithmetic.VojtaInequality.SharpForm

namespace Arithmetic.TowerBounds

open NumberField Module TopologicalSpace Arithmetic.VojtaInequality.EffectiveForm
  Arithmetic.CompleteVarieties Variety

def HasModulus {k : Type} [Field k] [NumberField k] {V : Variety k} {q s : ℕ}
    (𝒜 : V.Atlas q s) (D : V.Divisor) (f : Fin (q + 1) → V.K) (l : V.LocalHeight)
    (M N : ℕ+) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F]
    (P : V.Point F) (w : Place F) (i : Fin (q + 1)),
    P.pt ∈ (𝒜.U i).1 → P.pt ∉ D.support → (∀ j, w.norm (P.value (𝒜.t i j)) ≤ w.bound M) →
      |l F P w + Real.log (w.norm (P.value (f i)))| ≤ Real.log (w.bound N)

section

variable {k : Type} [Field k] [NumberField k] {V : Variety k}

structure Data (K D A : V.Divisor) (g : ℕ) where
  q : ℕ
  s : ℕ
  atlas : V.Atlas q s
  φ : V.K
  κ : Fin (q + 1) → V.K
  h : Fin (q + 1) → V.K
  a : Fin (q + 1) → V.K
  m : ℕ
  σ : Fin (V.dim + 1) → V.K
  nonempty : ∀ i, ∃ x, x ∈ (atlas.U i).1
  size : atlas.Size g
  form : K.IsDivisorOf (φ • wedge atlas.τ) ∧ AlgOfSize g atlas.τ φ
  equations : ∀ i, atlas.IsEquation g K i (κ i) ∧ atlas.IsEquation g D i (h i) ∧
    atlas.IsEquation g A i (a i)
  sections : A.IsBigBy m σ ∧ m ≤ g ∧ ∀ l, AlgOfSize g atlas.τ (σ l)

variable {K D A : V.Divisor} {g : ℕ}

def Data.exceptional (Δ : Data K D A g) (e : ℕ) : Set V.X :=
  K.support ∪ D.support ∪ A.support ∪
    ({x | ∃ i, x ∉ (Δ.atlas.U i).1} ∪ {x | ¬ IsUnitAt x (Δ.σ 0)} ∪
      {x | ∃ H : MvPolynomial (Fin V.dim) ℤ,
        H ≠ 0 ∧ Bounded e H ∧ ¬ IsUnitAt x (MvPolynomial.aeval Δ.atlas.τ H)})

def Data.IsModulus (Δ : Data K D A g) (e : ℕ) (ε : ℝ) (lK lD lA : V.LocalHeight) (N : ℕ+) :
    Prop :=
  HasModulus Δ.atlas K Δ.κ lK (factorial e) N ∧
    HasModulus Δ.atlas D Δ.h lD (factorial e) N ∧
    HasModulus Δ.atlas A Δ.a lA (factorial e) N ∧
    (1 < ε → ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F),
      P.pt ∉ Δ.exceptional e → -Real.log (N : ℕ) ≤ lA.height P / finrank ℚ k)

def Inequality (lK lD lA : V.LocalHeight) (S : Finset (Place k)) (ε : ℝ)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (err : ℝ) : Prop :=
  lK.height P / finrank ℚ k + lD.height P / finrank ℚ k ≤
    lD.truncatedCount P S / finrank ℚ k + ε * (lA.height P / finrank ℚ k) + err

def weilTerm (S : Finset (Place k)) (ε : ℝ) (N : ℕ+) : ℝ :=
  (8 + ε) * Real.log (N : ℕ) + 2 * (Real.log 2 + ∑ v ∈ S, v.logNorm)

end

def logRoot (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def VojtaExplicitWith (G : ℕ → ℕ) (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (K D A : V.Divisor),
    K.IsCanonical → D.IsNormalCrossings → A.IsBig →
    (∃ g, Nonempty (Data K D A g)) ∧ ∀ (g : ℕ) (Δ : Data K D A g),
      (∀ e, IsClosed (Δ.exceptional e) ∧ Δ.exceptional e ≠ Set.univ) ∧
      ∀ ε > (0 : ℝ), ∀ lK lD lA : V.LocalHeight,
        (K.IsWeilFunction lK → D.IsWeilFunction lD → A.IsWeilFunction lA →
          ∃ N, Δ.IsModulus (G g) ε lK lD lA N) ∧
        ∀ N, Δ.IsModulus (G g) ε lK lD lA N →
          ∀ (S : Finset (Place k)) (F : Type) [Field F] [NumberField F] [Algebra k F]
            (P : V.Point F) (B : ℕ),
            P.pt ∉ Δ.exceptional (max (G g) B) →
            (∀ r, finrank k F ≤ r → B = T (g + r * finrank ℚ k) ⌊ε⁻¹⌋₊ →
              Inequality lK lD lA S ε P (logRoot F + (B + weilTerm S ε N))) ∧
            (B = T g ⌊ε⁻¹⌋₊ → Inequality lK lD lA S ε P
              (2 ^ B * (B + weilTerm S ε N) * Real.log (2 * finrank ℚ F) ^ B * (1 + logRoot F)))

def VojtaBothDegrees : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (K D A : V.Divisor),
    K.IsCanonical → D.IsNormalCrossings → A.IsBig → ∀ ε > (0 : ℝ),
      (∀ r : ℕ, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ K.support ∪ D.support ∪ A.support ⊆ Z ∧
        ∀ (S : Finset (Place k)) (lK lD lA : V.LocalHeight),
          K.IsWeilFunction lK → D.IsWeilFunction lD → A.IsWeilFunction lA → ∃ C : ℝ,
            ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r →
              ∀ P : V.Point F, P.pt ∉ Z → Inequality lK lD lA S ε P (logRoot F + C)) ∧
      ∃ (Z : Closeds V.X) (B : ℕ), Z ≠ ⊤ ∧ K.support ∪ D.support ∪ A.support ⊆ Z ∧
        ∀ (S : Finset (Place k)) (lK lD lA : V.LocalHeight),
          K.IsWeilFunction lK → D.IsWeilFunction lD → A.IsWeilFunction lA → ∃ C : ℝ,
            ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F), P.pt ∉ Z →
              Inequality lK lD lA S ε P (C * Real.log (2 * finrank ℚ F) ^ B * (1 + logRoot F))

open Arithmetic.VojtaInequality.SharpForm in
def vojtaExplicit : Prop := VojtaExplicitWith fiveExponentials threeFold

def vojtaBothDegrees : Prop := VojtaBothDegrees

end Arithmetic.TowerBounds

end

def Statement : Prop :=
  Arithmetic.TowerBounds.vojtaExplicit ∧
  Arithmetic.TowerBounds.vojtaBothDegrees

end VojtaConjecture

/-! ## 4. Exceptional-Locus Inclusion and Exact 2-to-1 Collapse of `VojtaConjecture` -/

section VojtaConjectureReductions

open VojtaConjecture
open VojtaConjecture.Arithmetic.CompleteVarieties
open VojtaConjecture.Arithmetic.TowerBounds
open TopologicalSpace

/-- Monotonicity of `Data.exceptional` in the polynomial bound `e`. -/
theorem vojtaData_exceptional_mono {k : Type} [Field k] [NumberField k] {V : Variety k}
    {K D A : V.Divisor} {g e₁ e₂ : ℕ} (Δ : Data K D A g) (he : e₁ ≤ e₂) :
    Δ.exceptional e₁ ⊆ Δ.exceptional e₂ := by
  intro x hx
  rcases hx with hSupp | hRest
  · exact Or.inl hSupp
  · right
    rcases hRest with hLeft | ⟨H, hNe, hB, hNotUnit⟩
    · exact Or.inl hLeft
    · exact Or.inr ⟨H, hNe,
        ⟨le_trans hB.1 he, le_trans hB.2 (Nat.pow_le_pow_right (n := 2) (by omega) he)⟩,
        hNotUnit⟩

/-- The union of divisor supports `K.support ∪ D.support ∪ A.support` is contained in
`Δ.exceptional e` for every `e : ℕ`. -/
theorem supports_subset_exceptional {k : Type} [Field k] [NumberField k] {V : Variety k}
    {K D A : V.Divisor} {g : ℕ} (Δ : Data K D A g) (e : ℕ) :
    K.support ∪ D.support ∪ A.support ⊆ Δ.exceptional e :=
  fun _ hx => Or.inl hx

/-- For **arbitrary** schedules `G : ℕ → ℕ` and `T : ℕ → ℕ → ℕ`, `VojtaExplicitWith G T`
unconditionally implies `VojtaBothDegrees`. -/
theorem vojtaExplicitWith_implies_vojtaBothDegrees (G : ℕ → ℕ) (T : ℕ → ℕ → ℕ)
    (hExp : VojtaExplicitWith G T) : VojtaBothDegrees := by
  intro k _ _ V K D A hK hD hA ε hε
  obtain ⟨⟨g, ⟨Δ⟩⟩, hForData⟩ := hExp k V K D A hK hD hA
  obtain ⟨hClosedNe, hForEps⟩ := hForData g Δ
  refine ⟨?_, ?_⟩
  · intro r
    let B : ℕ := T (g + r * Module.finrank ℚ k) ⌊ε⁻¹⌋₊
    let e : ℕ := max (G g) B
    let Z : Closeds V.X := ⟨Δ.exceptional e, (hClosedNe e).1⟩
    have hZne : Z ≠ ⊤ := by
      intro hTop
      exact (hClosedNe e).2 (congrArg SetLike.coe hTop)
    refine ⟨Z, hZne, supports_subset_exceptional Δ e, ?_⟩
    intro S lK lD lA hlK hlD hlA
    obtain ⟨N, hMod⟩ := (hForEps ε hε lK lD lA).1 hlK hlD hlA
    refine ⟨(B : ℝ) + weilTerm S ε N, ?_⟩
    intro F _ _ _ hr P hNotMem
    exact ((hForEps ε hε lK lD lA).2 N hMod S F P B hNotMem).1 r hr rfl
  · let B : ℕ := T g ⌊ε⁻¹⌋₊
    let e : ℕ := max (G g) B
    let Z : Closeds V.X := ⟨Δ.exceptional e, (hClosedNe e).1⟩
    have hZne : Z ≠ ⊤ := by
      intro hTop
      exact (hClosedNe e).2 (congrArg SetLike.coe hTop)
    refine ⟨Z, B, hZne, supports_subset_exceptional Δ e, ?_⟩
    intro S lK lD lA hlK hlD hlA
    obtain ⟨N, hMod⟩ := (hForEps ε hε lK lD lA).1 hlK hlD hlA
    refine ⟨(2 : ℝ) ^ B * ((B : ℝ) + weilTerm S ε N), ?_⟩
    intro F _ _ _ P hNotMem
    have hIneq := ((hForEps ε hε lK lD lA).2 N hMod S F P B hNotMem).2 rfl
    simpa [mul_assoc] using hIneq

/-- `vojtaExplicit` unconditionally implies `vojtaBothDegrees`. -/
theorem vojtaExplicit_implies_vojtaBothDegrees (h : vojtaExplicit) : vojtaBothDegrees :=
  vojtaExplicitWith_implies_vojtaBothDegrees _ _ h

/-- Exact non-weakening 2-to-1 collapse of `VojtaConjecture.Statement` to `vojtaExplicit`. -/
theorem vojtaConjectureStatement_iff_vojtaExplicit :
    VojtaConjecture.Statement ↔ VojtaConjecture.Arithmetic.TowerBounds.vojtaExplicit :=
  ⟨fun h => h.1, fun h => ⟨h, vojtaExplicit_implies_vojtaBothDegrees h⟩⟩

end VojtaConjectureReductions

end TruthMines.FaltingsCosetsAndBombieriLang
