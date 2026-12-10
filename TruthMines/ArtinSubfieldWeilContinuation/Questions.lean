import TruthMines.Frontier
import TruthMines.ArtinSubfieldWeilContinuation.SubfieldNonvanishingAndWeilTwists
import TruthMines.ArtinSubfieldWeilContinuation.PerfectGroupPartnerDisjointnessBarrier
import TruthMines.ArtinSubfieldWeilContinuation.PermutationDoubleCosetEulerFactor
import TruthMines.ArtinSubfieldWeilContinuation.DedekindZetaArtinReduction

/-!
# Named Questions and Verified Theorems for Artin–Dedekind Reductions and Partner Barriers

Registers the four settled reductions and structural barriers proved in this module family:
1. `UnconditionalArtinImpliesDedekindConjecture`: unconditional proof of
   `ArtinConjecture → DedekindConjectureStatement` (`ArtinHolomorphy.Statement → DedekindConjecture.Statement`)
   directly on Mathlib's `NumberField.dedekindZeta` via ramified double-coset permutation Euler
   factors and Maschke semisimplicity.
2. `IcosahedralAbelianPartnerDisjointnessBarrier`: Goursat direct-product decoupling
   `Gal(L E / ℚ) ≃* A₅ × Gal(E / ℚ)` and `E`-product-formula re-symmetrization obstructing
   CM/cyclotomic partner-residue base-change functionals on icosahedral extensions at `ord ζ_L = 4`.
3. `IcosahedralMinimalSubfieldNonvanishingReduction`: sufficiency and sharpness (within the `A₅`
   monomial cone inequalities) of quintic–sextic subfield non-vanishing for Artin non-negativity
   and `3 ∣ ord ζ_L`.
4. `FixedEmbeddingWeilTraceSignIsolation`: representation-by-representation sign isolation of
   Hermitian Weil trace projections in a fixed complex embedding.

Also registers the genuine open conjectures `ArtinHolomorphyConjecture`,
`DedekindZetaQuotientConjecture`, and `DedekindZetaCompositumConjecture`, together with the
unformalized classical theorem `AramataBrauerGaloisDedekindQuotient`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.ArtinSubfieldWeilContinuation

/-! ## Settled reductions and structural barriers -/

/-- **Unconditional Artin-to-Dedekind holomorphy reduction (`ArtinConjecture → DedekindQuotient ∧ DedekindCompositum`)**:
on Mathlib's `NumberField.dedekindZeta` and `LSeries`, Artin's holomorphy conjecture implies both
the general quotient form and the compositum–intersection form of Dedekind's conjecture with zero
auxiliary hypotheses (including all ramified primes). -/
@[open_question, search_keys "Artin conjecture implies Dedekind conjecture" "ramified coset permutation Euler factor" "artinConjecture_implies_dedekindConjecture"]
def UnconditionalArtinImpliesDedekindConjecture : Prop :=
  ArtinConjecture → DedekindConjectureStatement

theorem unconditionalArtinImpliesDedekindConjecture_proved :
    UnconditionalArtinImpliesDedekindConjecture :=
  artinConjecture_implies_dedekindConjecture

/-- **Icosahedral abelian partner-residue disjointness and product-formula re-symmetrization barrier**:
because `alternatingGroup (Fin 5)` is perfect, every abelian extension `E/ℚ` decouples any joint
extension into a direct product `alternatingGroup (Fin 5) × Γ`; over `E ⊃ ℚ(√5)`, summing any
embedding-asymmetric weight `κ : Γ → ℝ` across all `σ ∈ Γ` in the `E`-product formula collapses the
conjugate `3`-dimensional contribution to `((∑_τ κ τ) * (|Γ| / 2)) * (c_a + c_b)`, leaving the
`ord ζ_L = 4` dipole `![0, -1, 1, 1, 0]` completely undetected. -/
@[open_question, search_keys "Goursat perfect group abelian disjointness" "CM partner residue barrier A5" "icosahedral_partner_base_change_blind_at_order_four"]
def IcosahedralAbelianPartnerDisjointnessBarrier : Prop :=
  (∀ (G A : Type) [Group G] [CommGroup A] (φ : alternatingGroup (Fin 5) →* A)
    (p₁ : G →* alternatingGroup (Fin 5)) (p₂ : G →* A),
    Function.Injective (fun g : G => (p₁ g, p₂ g)) →
    Function.Surjective p₁ → Function.Surjective p₂ →
    φ = 1 ∧ Nonempty (G ≃* alternatingGroup (Fin 5) × A)) ∧
  (∀ (Γ : Type) [Group Γ] [Fintype Γ] (ε₅ : Γ →* ℤˣ) (γ₀ : Γ),
    ε₅ γ₀ = -1 → ∀ (κ : Γ → ℝ),
    ∃ n : Fin 5 → ℤ,
      n 0 + 3 * n 1 + 3 * n 2 + 4 * n 3 + 5 * n 4 = 4 ∧
      n 1 = -1 ∧
      (∑ σ : Γ, ∑ τ : Γ, κ τ * (if ε₅ (σ * τ) = 1 then (n 1 : ℝ) else (n 2 : ℝ))) = 0)

theorem icosahedralAbelianPartnerDisjointnessBarrier_proved :
    IcosahedralAbelianPartnerDisjointnessBarrier :=
  ⟨fun _ _ _ _ φ p₁ p₂ hinj hsurj₁ hsurj₂ =>
    ⟨MonoidHom.ext (alternatingGroup_fin5_hom_comm_eq_one φ),
     ⟨icosahedral_abelian_joint_mulEquiv p₁ p₂ hsurj₁ hsurj₂ hinj⟩⟩,
   fun _ _ _ ε₅ γ₀ hγ₀ κ => by
    refine ⟨![0, -1, 1, 1, 0], by decide, rfl, ?_⟩
    simpa using abelian_partner_product_formula_resymmetrizes_conjugate_characters
      ε₅ γ₀ hγ₀ κ (-1 : ℝ) (1 : ℝ)⟩

/-- **Minimal quintic–sextic subfield non-vanishing reduction within the `A₅` monomial cone**:
for any integer order vector `n : Fin 5 → ℤ` satisfying the `17` subgroup monomial inequalities of
`A₅`, `n 0 + n 3 = 0` and `n 0 + n 4 = 0` force `∀ i, 0 ≤ n i` and `3 ∣ icosahedralZetaOrder n`,
and neither linear non-vanishing condition can be omitted within the `A₅` monomial cone. -/
@[open_question, search_keys "Booker A5 monomial cone" "minimal subfield nonvanishing A5" "icosahedral_quintic_sextic_nonvanishing_holomorphy"]
def IcosahedralMinimalSubfieldNonvanishingReduction : Prop :=
  (∀ n : Fin 5 → ℤ,
    IsIcosahedralMonomialNonneg n → n 0 + n 3 = 0 → n 0 + n 4 = 0 →
    (∀ i : Fin 5, 0 ≤ n i) ∧ 3 ∣ icosahedralZetaOrder n) ∧
  (∃ n₁ : Fin 5 → ℤ,
    icosahedralZetaOrder n₁ = 4 ∧ n₁ 0 + n₁ 4 = 0 ∧ n₁ 0 + n₁ 3 = 1 ∧
    IsIcosahedralMonomialNonneg n₁ ∧ IsIcosahedralRationalOrbitNonneg n₁ ∧ n₁ 1 = -1) ∧
  (∃ n₂ : Fin 5 → ℤ,
    icosahedralZetaOrder n₂ = 5 ∧ n₂ 0 + n₂ 3 = 0 ∧ n₂ 0 + n₂ 4 = 1 ∧
    IsIcosahedralMonomialNonneg n₂ ∧ IsIcosahedralRationalOrbitNonneg n₂ ∧ n₂ 1 = -1)

theorem icosahedralMinimalSubfieldNonvanishingReduction_proved :
    IcosahedralMinimalSubfieldNonvanishingReduction :=
  ⟨fun n hmon hq hs =>
    ⟨(icosahedral_quintic_sextic_nonvanishing_holomorphy n hmon hq hs).1,
     (icosahedral_quintic_sextic_nonvanishing_holomorphy n hmon hq hs).2.2⟩,
   icosahedral_quintic_sextic_pair_minimal.1,
   icosahedral_quintic_sextic_pair_minimal.2⟩

/-- **Fixed-embedding Weil Hermitian projection sign equivalence**: projecting a `G`-twist sum
`∑_i w_i χ_i(g)` against `star (χ_r g)` in a fixed complex embedding isolates `0 ≤ w_r` for a single
irreducible character `χ_r` without Galois-orbit averaging. -/
@[open_question, search_keys "Weil explicit formula Hermitian projection" "fixed embedding character sign isolation" "weil_projected_kernel_sign_iff"]
def FixedEmbeddingWeilTraceSignIsolation : Prop :=
  ∀ (G ι : Type) [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (χ : ι → G → ℂ),
    (∀ i j : ι,
      (∑ g : G, χ i g * starRingEnd ℂ (χ j g)) = if i = j then (Fintype.card G : ℂ) else 0) →
    ∀ (w : ι → ℝ) (r : ι),
      0 ≤ (∑ g : G, (∑ i : ι, (w i : ℂ) * χ i g) * starRingEnd ℂ (χ r g)).re ↔ 0 ≤ w r

theorem fixedEmbeddingWeilTraceSignIsolation_proved :
    FixedEmbeddingWeilTraceSignIsolation :=
  fun _ _ _ _ _ _ χ hortho w r => weil_projected_kernel_sign_iff χ hortho w r

/-! ## Open conjectures and unformalized analytic targets -/

/-- **Artin's holomorphy conjecture for nontrivial irreducible Galois representations**
(Artin 1923; exact Lean formulation from Alpöge's `ArtinHolomorphy.lean`). -/
@[open_question, search_keys "Artin holomorphy conjecture" "Artin L-function entire" "ArtinConjecture"]
def ArtinHolomorphyConjecture : Prop :=
  ArtinConjecture

/-- **Dedekind's quotient conjecture (`ζ_K(s) / ζ_k(s)` entire for arbitrary finite extensions `K/k`)**
(Dedekind; exact Lean formulation from Alpöge's `DedekindConjecture.lean`). -/
@[open_question, search_keys "Dedekind zeta quotient conjecture" "dedekindZeta divisible" "DedekindQuotient"]
def DedekindZetaQuotientConjecture : Prop :=
  DedekindQuotient

/-- **Dedekind's compositum–intersection conjecture (`(ζ_{KM} ζ_{K ∩ M}) / (ζ_K ζ_M)` entire)**
(exact Lean formulation from Alpöge's `DedekindConjecture.lean`). -/
@[open_question, search_keys "Dedekind compositum conjecture" "dedekindZeta compositum intersection" "DedekindCompositum"]
def DedekindZetaCompositumConjecture : Prop :=
  DedekindCompositum

/-- **Aramata–Brauer Galois Dedekind-zeta quotient holomorphy on `NumberField.dedekindZeta`**:
for every Galois extension `L/K` of number fields (`[IsGalois K L]`), does there exist an entire
function `g : ℂ → ℂ` such that `g s * NumberField.dedekindZeta K s = NumberField.dedekindZeta L s`
for all `1 < s.re`? Unlike general `DedekindQuotient`, the Galois case is a classical theorem of
Aramata (1933) and Brauer (1947), awaiting Brauer induction and Hecke `L`-function continuation in
Mathlib. -/
@[open_question, search_keys "Aramata Brauer theorem" "Galois Dedekind zeta quotient" "NumberField.dedekindZeta"]
def AramataBrauerGaloisDedekindQuotient : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s * NumberField.dedekindZeta K s = NumberField.dedekindZeta L s

end TruthMines.ArtinSubfieldWeilContinuation
