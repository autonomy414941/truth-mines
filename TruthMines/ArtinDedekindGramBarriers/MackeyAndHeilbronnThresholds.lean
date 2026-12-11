import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic

/-!
# Mackey Compositum Multiplicity, Heilbronn Virtual Characters, and Critical-Line Reductions

This module establishes the unconditional algebraic and character-theoretic reduction backbone for
Section 12 of the 41-statements detective note (`ExtendedRiemannHypothesis.lean`,
`DedekindConjecture.lean`, and `ArtinHolomorphy.lean`):

1. **Exact Alpöge statements and tower/reflexivity closure**: `ExtendedRiemannHypothesisStatement`,
   `DedekindQuotient`, `DedekindCompositum`, and `DedekindConjectureStatement`, together with
   unconditional tower multiplicativity of entire Dedekind-zeta quotients.
2. **Mackey compositum multiplicity inequality and exact quotient excess**
   (`compositum_invariants_finrank_add_eq`, `compositum_invariants_finrank_le`,
   `compositum_invariants_finrank_eq_iff`): for any finite-dimensional representation `ρ` of a
   group `G` over a field `F` and any subgroups `H₁, H₂ ≤ G`,
   `V^{H₁ ⊔ H₂} = V^{H₁} ⊓ V^{H₂}` and `V^{H₁} ⊔ V^{H₂} ≤ V^{H₁ ⊓ H₂}`, yielding
   `finrank V^{H₁} + finrank V^{H₂} ≤ finrank V^{H₁ ⊓ H₂} + finrank V^{H₁ ⊔ H₂}`
   with exact deficit `finrank (V^{H₁ ⊓ H₂} ⧸ (V^{H₁} + V^{H₂}))`, and zero multiplicity on the
   trivial representation.
3. **Regular-character decomposition, virtual-character lattice order functionals, Heilbronn virtual
   character bounds, and the Stark simple-zero character-order inequality**
   (`regularChar_eq_sum_degree_mul_irrep`, `divisible_classFun_addMonoidHom_int_eq_zero`,
   `irrep_linearIndependent_int`, `existsUnique_virtualCharacterOrd`,
   `ord_regularVirtualChar_eq_heilbronnZetaOrder`, `exists_virtualCharacterOrd_simple_zero`,
   `heilbronn_norm_le_zetaOrder`, `aramata_brauer_quotient_order_nonneg`,
   `heilbronn_sq_sum_le_zetaOrder_sq`, `heilbronn_all_zero_of_zetaOrder_eq_zero`,
   `stark_simple_zero_holomorphy`):
   - Whereas every `ℤ`-valued additive homomorphism `(G → ℂ) →+ ℤ` on the divisible ambient space
     `G → ℂ` vanishes identically (`divisible_classFun_addMonoidHom_int_eq_zero`), the integral
     virtual-character lattice `virtualCharacterLattice sys = Span_ℤ {χ_i : i ∈ ι}` is free of rank
     `|ι|`: every integer order assignment `n : ι → ℤ` extends uniquely to an additive order
     functional `ord : virtualCharacterLattice sys →+ ℤ` (`existsUnique_virtualCharacterOrd`),
     admitting positive regular-character orders whenever `Nonempty ι` and realizing the order-`1`
     simple-zero functional whenever `sys` contains the trivial character
     (`exists_virtualCharacterOrd_simple_zero`).
   - Under Burnside degree-square completeness `∑ i, (d i)^2 = |G|`, the regular character belongs
     to `virtualCharacterLattice sys` (`regularVirtualChar sys hburnside`) and decomposes as
     `∑ i, d i • irrepVirtualChar sys i`, so every `ord : virtualCharacterLattice sys →+ ℤ` maps
     `ord (regularVirtualChar sys hburnside)` to
     `heilbronnZetaOrder sys (fun i => ord (irrepVirtualChar sys i)) = ∑ i, d i * ord (χ i)`.
   - For any integer vector `n : ι → ℤ` satisfying `IsCyclicHeckeNonneg sys n`:
     * `‖Θ g‖ ≤ ∑ i, d i * n i` for every `g : G`,
     * `∑ i, (n i)^2 ≤ (∑ i, d i * n i)^2` (Heilbronn's `L²` character-order inequality),
     * `∑ i, d i * n i = 0 → ∀ i, n i = 0`, and
     * `∑ i, d i * n i = 1 → (∀ i, 0 ≤ n i) ∧ (∃ i₀, n i₀ = 1 ∧ d i₀ = 1 ∧ ∀ j ≠ i₀, n j = 0)`.
   (Applied externally to `n_i = ord_{s = s₀} L(s, χ_i)` at `s₀ ≠ 1` using classical meromorphic
   continuation, the regular-representation Artin factorization `ζ_L(s) = ∏_i L(s, χ_i)^{d_i}`, and
   Brauer–Hecke holomorphy on cyclic subgroups, these algebraic theorems yield ERH critical-line
   pole confinement and Stark's simple-zero holomorphy theorem.)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.ArtinDedekindGramBarriers

open NumberField

section AlpogeStatements

/-- Alpöge's exact `ExtendedRiemannHypothesis.Statement`. -/
def ExtendedRiemannHypothesisStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)

/-- Alpöge's exact `DedekindConjecture.Quotient`. -/
def DedekindQuotient : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s * dedekindZeta k s = dedekindZeta K s

/-- Alpöge's exact `DedekindConjecture.Compositum`. -/
def DedekindCompositum : Prop :=
  ∀ (K M : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField M]
    [NumberField ↥(K ⊔ M)] [NumberField ↥(K ⊓ M)],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re →
        g s * (dedekindZeta K s * dedekindZeta M s) =
          dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s

/-- Alpöge's exact `DedekindConjecture.Statement`. -/
def DedekindConjectureStatement : Prop := DedekindQuotient ∧ DedekindCompositum

/-- Entire Dedekind-zeta quotients compose along any field tower `k → M → K`. -/
theorem dedekindQuotient_tower {k M K : Type} [Field k] [NumberField k]
    [Field M] [NumberField M] [Field K] [NumberField K]
    (hMk : ∃ g₁ : ℂ → ℂ, Differentiable ℂ g₁ ∧
      ∀ s : ℂ, 1 < s.re → g₁ s * dedekindZeta k s = dedekindZeta M s)
    (hKM : ∃ g₂ : ℂ → ℂ, Differentiable ℂ g₂ ∧
      ∀ s : ℂ, 1 < s.re → g₂ s * dedekindZeta M s = dedekindZeta K s) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s * dedekindZeta k s = dedekindZeta K s := by
  rcases hMk with ⟨g₁, hg₁, heq₁⟩
  rcases hKM with ⟨g₂, hg₂, heq₂⟩
  refine ⟨fun s => g₂ s * g₁ s, hg₂.mul hg₁, fun s hs => ?_⟩
  rw [mul_assoc, heq₁ s hs, heq₂ s hs]

end AlpogeStatements

section MackeyCompositumMultiplicity

noncomputable section

/-- Submodule of `H`-invariant vectors `V^H` for a subgroup `H ≤ G`. -/
def subgroupInvariants {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (ρ : Representation F G V) (H : Subgroup G) : Submodule F V :=
  Representation.invariants (ρ.comp H.subtype)

lemma mem_subgroupInvariants_iff {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (ρ : Representation F G V) (H : Subgroup G) (v : V) :
    v ∈ subgroupInvariants ρ H ↔ ∀ g ∈ H, ρ g v = v :=
  ⟨fun hv g hg => hv ⟨g, hg⟩, fun hv ⟨g, hg⟩ => hv g hg⟩

/-- Antitonicity of invariant subspaces: `H₁ ≤ H₂ → V^{H₂} ≤ V^{H₁}`. -/
lemma subgroupInvariants_antitone {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (ρ : Representation F G V) {H₁ H₂ : Subgroup G} (h : H₁ ≤ H₂) :
    subgroupInvariants ρ H₂ ≤ subgroupInvariants ρ H₁ := by
  intro v hv
  rw [mem_subgroupInvariants_iff] at hv ⊢
  exact fun g hg => hv g (h hg)

/-- `V^{⟨H₁, H₂⟩} = V^{H₁} ∩ V^{H₂}`: a vector is fixed by the join subgroup `H₁ ⊔ H₂` if and only
if it is fixed by both `H₁` and `H₂`. -/
theorem subgroupInvariants_sup_eq_inf {F G V : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] (ρ : Representation F G V) (H₁ H₂ : Subgroup G) :
    subgroupInvariants ρ (H₁ ⊔ H₂) = subgroupInvariants ρ H₁ ⊓ subgroupInvariants ρ H₂ := by
  apply le_antisymm
  · exact le_inf (subgroupInvariants_antitone ρ le_sup_left)
      (subgroupInvariants_antitone ρ le_sup_right)
  · intro v hv
    rcases Submodule.mem_inf.mp hv with ⟨hv₁, hv₂⟩
    rw [mem_subgroupInvariants_iff] at hv₁ hv₂ ⊢
    let S : Subgroup G :=
      { carrier := {g : G | ρ g v = v}
        one_mem' := by simp
        mul_mem' := by
          intro a b ha hb
          change ρ (a * b) v = v
          rw [map_mul, Module.End.mul_apply, hb, ha]
        inv_mem' := by
          intro a ha
          change ρ a⁻¹ v = v
          have h1 : ρ a⁻¹ (ρ a v) = ρ a⁻¹ v := congrArg (ρ a⁻¹) ha
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
            Module.End.one_apply] at h1
          exact h1.symm }
    have hH₁S : H₁ ≤ S := fun g hg => hv₁ g hg
    have hH₂S : H₂ ≤ S := fun g hg => hv₂ g hg
    exact fun g hg => (sup_le hH₁S hH₂S) hg

/-- `V^{H₁} + V^{H₂} ≤ V^{H₁ ∩ H₂}` for any subgroups `H₁, H₂ ≤ G`. -/
theorem sup_subgroupInvariants_le_inf {F G V : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] (ρ : Representation F G V) (H₁ H₂ : Subgroup G) :
    subgroupInvariants ρ H₁ ⊔ subgroupInvariants ρ H₂ ≤ subgroupInvariants ρ (H₁ ⊓ H₂) :=
  sup_le (subgroupInvariants_antitone ρ inf_le_left) (subgroupInvariants_antitone ρ inf_le_right)

/-- **Exact Mackey compositum dimension identity** (sharpening Detective Note §12, p. 15):
`dim V^{H₁ ∩ H₂} + dim V^{⟨H₁, H₂⟩} = (dim V^{H₁} + dim V^{H₂}) + dim (V^{H₁ ∩ H₂} / (V^{H₁} + V^{H₂}))`. -/
theorem compositum_invariants_finrank_add_eq {F G V : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation F G V) (H₁ H₂ : Subgroup G) :
    Module.finrank F (subgroupInvariants ρ (H₁ ⊓ H₂)) +
      Module.finrank F (subgroupInvariants ρ (H₁ ⊔ H₂)) =
    (Module.finrank F (subgroupInvariants ρ H₁) + Module.finrank F (subgroupInvariants ρ H₂)) +
      Module.finrank F
        (↥(subgroupInvariants ρ (H₁ ⊓ H₂)) ⧸
          (subgroupInvariants ρ H₁ ⊔ subgroupInvariants ρ H₂).comap
            (subgroupInvariants ρ (H₁ ⊓ H₂)).subtype) := by
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq
    (subgroupInvariants ρ H₁) (subgroupInvariants ρ H₂)
  rw [← subgroupInvariants_sup_eq_inf ρ H₁ H₂] at hmod
  let W_sup := subgroupInvariants ρ H₁ ⊔ subgroupInvariants ρ H₂
  let W_inf := subgroupInvariants ρ (H₁ ⊓ H₂)
  have hle : W_sup ≤ W_inf := sup_subgroupInvariants_le_inf ρ H₁ H₂
  let W_sub : Submodule F ↥W_inf := W_sup.comap W_inf.subtype
  have hquot := Submodule.finrank_quotient_add_finrank W_sub
  have hsub_eq : Module.finrank F ↥W_sub = Module.finrank F ↥W_sup := by
    let e : ↥W_sub ≃ₗ[F] ↥W_sup :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    exact e.finrank_eq
  rw [hsub_eq] at hquot
  dsimp only [W_inf, W_sup, W_sub] at hquot
  omega

/-- **Detective Note §12 compositum multiplicity non-negativity**: in the Artin factorization of
`ζ_{K M} ζ_{K ∩ M} / (ζ_K ζ_M)`, every representation `V` of `Gal(L / ℚ)` occurs with non-negative
multiplicity `dim V^{H₁ ∩ H₂} + dim V^{⟨H₁, H₂⟩} - dim V^{H₁} - dim V^{H₂} ≥ 0`. -/
theorem compositum_invariants_finrank_le {F G V : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation F G V) (H₁ H₂ : Subgroup G) :
    Module.finrank F (subgroupInvariants ρ H₁) + Module.finrank F (subgroupInvariants ρ H₂) ≤
      Module.finrank F (subgroupInvariants ρ (H₁ ⊓ H₂)) +
        Module.finrank F (subgroupInvariants ρ (H₁ ⊔ H₂)) := by
  have h := compositum_invariants_finrank_add_eq ρ H₁ H₂
  omega

/-- Equality `dim V^{H₁} + dim V^{H₂} = dim V^{H₁ ∩ H₂} + dim V^{⟨H₁, H₂⟩}` holds if and only if
`V^{H₁} + V^{H₂} = V^{H₁ ∩ H₂}`. -/
theorem compositum_invariants_finrank_eq_iff {F G V : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation F G V) (H₁ H₂ : Subgroup G) :
    Module.finrank F (subgroupInvariants ρ H₁) + Module.finrank F (subgroupInvariants ρ H₂) =
      Module.finrank F (subgroupInvariants ρ (H₁ ⊓ H₂)) +
        Module.finrank F (subgroupInvariants ρ (H₁ ⊔ H₂)) ↔
      subgroupInvariants ρ H₁ ⊔ subgroupInvariants ρ H₂ = subgroupInvariants ρ (H₁ ⊓ H₂) := by
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq
    (subgroupInvariants ρ H₁) (subgroupInvariants ρ H₂)
  rw [← subgroupInvariants_sup_eq_inf ρ H₁ H₂] at hmod
  have hle : subgroupInvariants ρ H₁ ⊔ subgroupInvariants ρ H₂ ≤
      subgroupInvariants ρ (H₁ ⊓ H₂) := sup_subgroupInvariants_le_inf ρ H₁ H₂
  constructor
  · intro heq
    have hfr : Module.finrank F ↥(subgroupInvariants ρ H₁ ⊔ subgroupInvariants ρ H₂) =
        Module.finrank F ↥(subgroupInvariants ρ (H₁ ⊓ H₂)) := by omega
    exact Submodule.eq_of_le_of_finrank_eq hle hfr
  · intro hsub
    rw [hsub] at hmod
    omega

/-- On any trivial representation, both the `Quotient` multiplicity `dim V^H - dim V^{H'}` and the
`Compositum` multiplicity `dim V^{H₁ ∩ H₂} + dim V^{⟨H₁, H₂⟩} - dim V^{H₁} - dim V^{H₂}` vanish,
matching the cancellation of the `s = 1` pole of Dedekind zeta functions. -/
theorem trivial_representation_compositum_and_quotient_cancel {F G V : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H H' H₁ H₂ : Subgroup G) :
    Module.finrank F (subgroupInvariants (1 : Representation F G V) H) =
      Module.finrank F (subgroupInvariants (1 : Representation F G V) H') ∧
    Module.finrank F (subgroupInvariants (1 : Representation F G V) (H₁ ⊓ H₂)) +
      Module.finrank F (subgroupInvariants (1 : Representation F G V) (H₁ ⊔ H₂)) =
      Module.finrank F (subgroupInvariants (1 : Representation F G V) H₁) +
        Module.finrank F (subgroupInvariants (1 : Representation F G V) H₂) := by
  have htop : ∀ K : Subgroup G, subgroupInvariants (1 : Representation F G V) K = ⊤ := by
    intro K; ext x; simp [subgroupInvariants]
  rw [htop H, htop H', htop (H₁ ⊓ H₂), htop (H₁ ⊔ H₂), htop H₁, htop H₂]
  exact ⟨rfl, rfl⟩

end

end MackeyCompositumMultiplicity

section HeilbronnVirtualCharacterBounds

/-- An orthonormal character basis on a finite group `G` (modeling `Irr(G)`), recording the
positive integer degrees `d i = χ i 1` and row/column orthonormality under the group inner product. -/
structure OrthonormalCharacterSystem (G ι : Type*) [Group G] [Fintype G] [Fintype ι]
    [DecidableEq ι] where
  χ : ι → G → ℂ
  d : ι → ℕ
  hd_pos : ∀ i : ι, 1 ≤ d i
  hχ_one : ∀ i : ι, χ i 1 = (d i : ℂ)
  hortho : ∀ i j : ι,
    (∑ g : G, χ i g * starRingEnd ℂ (χ j g)) = if i = j then (Fintype.card G : ℂ) else 0

/-- The Heilbronn virtual character `Θ(g) = ∑_{i ∈ ι} n_i χ_i(g)` attached to an integer order
assignment `n : ι → ℤ` (modeling `n_i = ord_{s = s₀} L(s, χ_i)` at `s₀ ≠ 1`). -/
def heilbronnClassFun {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (sys : OrthonormalCharacterSystem G ι) (n : ι → ℤ) (g : G) : ℂ :=
  ∑ i : ι, (n i : ℂ) * sys.χ i g

/-- Total Dedekind-zeta order `ord_{s = s₀} ζ_L(s) = ∑_i d_i n_i = Θ(1)`. -/
def heilbronnZetaOrder {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (sys : OrthonormalCharacterSystem G ι) (n : ι → ℤ) : ℤ :=
  ∑ i : ι, (sys.d i : ℤ) * n i

lemma heilbronnClassFun_one {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (sys : OrthonormalCharacterSystem G ι) (n : ι → ℤ) :
    heilbronnClassFun sys n 1 = (heilbronnZetaOrder sys n : ℂ) := by
  unfold heilbronnClassFun heilbronnZetaOrder
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sys.hχ_one i, mul_comm]

/-- Brauer / class-field-theory cyclic Hecke non-negativity at `s₀ ≠ 1`: on every cyclic subgroup
`⟨g⟩ ≤ G`, `Θ|_{⟨g⟩}` expands as a non-negative integer combination of unitary 1-dimensional
characters `⟨g⟩ →* Circle`. -/
def IsCyclicHeckeNonneg {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (sys : OrthonormalCharacterSystem G ι) (n : ι → ℤ) : Prop :=
  ∀ g : G, ∃ (k : ℕ) (m : Fin k → ℕ) (ψ : Fin k → Subgroup.zpowers g →* Circle),
    ∀ x : Subgroup.zpowers g,
      heilbronnClassFun sys n x.1 = ∑ j : Fin k, (m j : ℂ) * (ψ j x : ℂ)

/-- Under cyclic Hecke non-negativity, `ord_{s = s₀} ζ_L(s) ≥ 0` and `‖Θ(g)‖ ≤ ord_{s = s₀} ζ_L(s)`
for every `g ∈ G`. -/
theorem heilbronn_norm_le_zetaOrder {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
    [DecidableEq ι] (sys : OrthonormalCharacterSystem G ι) (n : ι → ℤ)
    (hcyc : IsCyclicHeckeNonneg sys n) :
    0 ≤ heilbronnZetaOrder sys n ∧
      ∀ g : G, ‖heilbronnClassFun sys n g‖ ≤ (heilbronnZetaOrder sys n : ℝ) := by
  have hpoint : ∀ g : G,
      0 ≤ heilbronnZetaOrder sys n ∧
      ‖heilbronnClassFun sys n g‖ ≤ (heilbronnZetaOrder sys n : ℝ) := by
    intro g
    rcases hcyc g with ⟨k, m, ψ, hψ⟩
    have h1 := hψ 1
    simp only [Subgroup.coe_one, map_one, Circle.coe_one, mul_one,
      heilbronnClassFun_one] at h1
    have hzeta_eq : heilbronnZetaOrder sys n = (∑ j : Fin k, (m j : ℤ)) := by
      exact_mod_cast h1
    have hzeta_nonneg : 0 ≤ heilbronnZetaOrder sys n := by
      rw [hzeta_eq]
      exact Finset.sum_nonneg fun j _ => Nat.cast_nonneg (m j)
    have hg := hψ ⟨g, Subgroup.mem_zpowers g⟩
    have hnorm : ‖heilbronnClassFun sys n g‖ ≤ ∑ j : Fin k, (m j : ℝ) := by
      rw [hg]
      calc ‖∑ j : Fin k, (m j : ℂ) * (ψ j ⟨g, Subgroup.mem_zpowers g⟩ : ℂ)‖
          ≤ ∑ j : Fin k, ‖(m j : ℂ) * (ψ j ⟨g, Subgroup.mem_zpowers g⟩ : ℂ)‖ :=
            norm_sum_le _ _
        _ = ∑ j : Fin k, (m j : ℝ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_natCast]
    refine ⟨hzeta_nonneg, ?_⟩
    have hcast : (heilbronnZetaOrder sys n : ℝ) = ∑ j : Fin k, (m j : ℝ) := by
      rw [hzeta_eq]; push_cast; rfl
    linarith
  exact ⟨(hpoint 1).1, fun g => (hpoint g).2⟩

/-- **Aramata–Brauer Dedekind-quotient order non-negativity**: for any subgroup `H ≤ G`, the
average of `Re Θ` over `H` is bounded above by `Θ(1)`, so `ord ζ_L - ord ζ_{L^H} ≥ 0`. -/
theorem aramata_brauer_quotient_order_nonneg {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
    [DecidableEq ι] (sys : OrthonormalCharacterSystem G ι) (n : ι → ℤ)
    (hcyc : IsCyclicHeckeNonneg sys n) (S : Finset G) :
    ∑ g ∈ S, (heilbronnClassFun sys n g).re ≤ (S.card : ℝ) * (heilbronnZetaOrder sys n : ℝ) := by
  have hbd := (heilbronn_norm_le_zetaOrder sys n hcyc).2
  calc ∑ g ∈ S, (heilbronnClassFun sys n g).re
      ≤ ∑ g ∈ S, ‖heilbronnClassFun sys n g‖ :=
        Finset.sum_le_sum fun g _ => Complex.re_le_norm _
    _ ≤ ∑ _g ∈ S, (heilbronnZetaOrder sys n : ℝ) :=
        Finset.sum_le_sum fun g _ => hbd g
    _ = (S.card : ℝ) * (heilbronnZetaOrder sys n : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **Heilbronn's `L²` inequality** (Heilbronn 1973, Stark 1974): for every finite group `G` and
every cyclic-Hecke-nonnegative virtual character `Θ = ∑_i n_i χ_i`,
`∑_i n_i^2 ≤ (∑_i d_i n_i)^2`. -/
theorem heilbronn_sq_sum_le_zetaOrder_sq {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
    [DecidableEq ι] (sys : OrthonormalCharacterSystem G ι) (n : ι → ℤ)
    (hcyc : IsCyclicHeckeNonneg sys n) :
    (∑ i : ι, (n i) ^ 2) ≤ (heilbronnZetaOrder sys n) ^ 2 := by
  have hbd := heilbronn_norm_le_zetaOrder sys n hcyc
  -- Compute `∑ g : G, Θ g * star (Θ g)` in `ℂ`
  have hparseval :
      (∑ g : G, heilbronnClassFun sys n g * starRingEnd ℂ (heilbronnClassFun sys n g)) =
        (Fintype.card G : ℂ) * (∑ i : ι, ((n i : ℂ) ^ 2)) := by
    unfold heilbronnClassFun
    simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap :
        (∑ i : ι, ∑ g : G, ∑ j : ι,
            ((n i : ℂ) * sys.χ i g) * (starRingEnd ℂ ((n j : ℂ) * sys.χ j g))) =
          ∑ i : ι, ∑ j : ι, ((n i : ℂ) * (n j : ℂ)) *
            (∑ g : G, sys.χ i g * starRingEnd ℂ (sys.χ j g)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hn_conj : (starRingEnd ℂ) (n j : ℂ) = (n j : ℂ) := map_intCast (starRingEnd ℂ) (n j)
      rw [map_mul, hn_conj]
      ring
    rw [hswap]
    simp_rw [sys.hortho]
    have hdiag :
        (∑ i : ι, ∑ j : ι, ((n i : ℂ) * (n j : ℂ)) *
            (if i = j then (Fintype.card G : ℂ) else 0)) =
          ∑ i : ι, ((n i : ℂ) ^ 2) * (Fintype.card G : ℂ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [sq]
    rw [hdiag]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  -- Take real parts and compare with `‖Θ g‖^2 ≤ (heilbronnZetaOrder)^2`
  have hre :
      (Fintype.card G : ℝ) * (∑ i : ι, ((n i : ℝ) ^ 2)) =
        ∑ g : G, ‖heilbronnClassFun sys n g‖ ^ 2 := by
    have h1 := congrArg Complex.re hparseval
    have hlhs :
        (∑ g : G, heilbronnClassFun sys n g * starRingEnd ℂ (heilbronnClassFun sys n g)).re =
          ∑ g : G, ‖heilbronnClassFun sys n g‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hrhs :
        ((Fintype.card G : ℂ) * (∑ i : ι, ((n i : ℂ) ^ 2))).re =
          (Fintype.card G : ℝ) * (∑ i : ι, ((n i : ℝ) ^ 2)) := by
      have hcast :
          (Fintype.card G : ℂ) * (∑ i : ι, ((n i : ℂ) ^ 2)) =
            (((Fintype.card G : ℝ) * (∑ i : ι, ((n i : ℝ) ^ 2)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    linarith
  have hub :
      (∑ g : G, ‖heilbronnClassFun sys n g‖ ^ 2) ≤
        (Fintype.card G : ℝ) * ((heilbronnZetaOrder sys n : ℝ) ^ 2) := by
    calc ∑ g : G, ‖heilbronnClassFun sys n g‖ ^ 2
        ≤ ∑ _g : G, ((heilbronnZetaOrder sys n : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun g _ => ?_
          nlinarith [hbd.2 g, norm_nonneg (heilbronnClassFun sys n g)]
      _ = (Fintype.card G : ℝ) * ((heilbronnZetaOrder sys n : ℝ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hineq_real : (∑ i : ι, ((n i : ℝ) ^ 2)) ≤ ((heilbronnZetaOrder sys n : ℝ) ^ 2) := by
    nlinarith
  exact_mod_cast hineq_real

/-- Character `g ↦ if g = 1 then |G| else 0` of the regular representation `ℂ[G]`. -/
def regularChar (G : Type*) [Group G] [Fintype G] [DecidableEq G] (g : G) : ℂ :=
  if g = 1 then (Fintype.card G : ℂ) else 0

/-- **Regular-representation character decomposition**: in any `OrthonormalCharacterSystem G ι`
satisfying Burnside degree-square completeness `∑ i : ι, (sys.d i) ^ 2 = Fintype.card G`, the
regular character `regularChar G` equals `∑ i : ι, (sys.d i : ℂ) * sys.χ i` pointwise on `G`. -/
theorem regularChar_eq_sum_degree_mul_irrep {G ι : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Fintype ι] [DecidableEq ι] (sys : OrthonormalCharacterSystem G ι)
    (hburnside : (∑ i : ι, (sys.d i) ^ 2) = Fintype.card G) (g : G) :
    regularChar G g = ∑ i : ι, (sys.d i : ℂ) * sys.χ i g := by
  let Δ : G → ℂ := fun x => regularChar G x - ∑ i : ι, (sys.d i : ℂ) * sys.χ i x
  suffices hzero : Δ g = 0 by
    exact sub_eq_zero.mp hzero
  have hsum_reg_sq :
      (∑ x : G, regularChar G x * starRingEnd ℂ (regularChar G x)) =
        ((Fintype.card G : ℂ) ^ 2) := by
    rw [Finset.sum_eq_single (1 : G)]
    · simp [regularChar, sq]
    · intro x _ hx; simp [regularChar, hx]
    · intro habs; exact (habs (Finset.mem_univ 1)).elim
  have hsum_cross₁ :
      (∑ x : G, regularChar G x * starRingEnd ℂ (∑ i : ι, (sys.d i : ℂ) * sys.χ i x)) =
        ((Fintype.card G : ℂ) ^ 2) := by
    rw [Finset.sum_eq_single (1 : G)]
    · simp only [regularChar, ↓reduceIte, map_sum, map_mul, map_natCast, sys.hχ_one]
      have hd : (∑ i : ι, (sys.d i : ℂ) * (sys.d i : ℂ)) = (Fintype.card G : ℂ) := by
        rw [← hburnside]; push_cast
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hd, sq]
    · intro x _ hx; simp [regularChar, hx]
    · intro habs; exact (habs (Finset.mem_univ 1)).elim
  have hsum_cross₂ :
      (∑ x : G, (∑ i : ι, (sys.d i : ℂ) * sys.χ i x) * starRingEnd ℂ (regularChar G x)) =
        ((Fintype.card G : ℂ) ^ 2) := by
    rw [Finset.sum_eq_single (1 : G)]
    · simp only [regularChar, ↓reduceIte, map_natCast, sys.hχ_one]
      have hd : (∑ i : ι, (sys.d i : ℂ) * (sys.d i : ℂ)) = (Fintype.card G : ℂ) := by
        rw [← hburnside]; push_cast
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hd, sq]
    · intro x _ hx; simp [regularChar, hx]
    · intro habs; exact (habs (Finset.mem_univ 1)).elim
  have hsum_irrep_sq :
      (∑ x : G, (∑ i : ι, (sys.d i : ℂ) * sys.χ i x) *
          starRingEnd ℂ (∑ j : ι, (sys.d j : ℂ) * sys.χ j x)) =
        ((Fintype.card G : ℂ) ^ 2) := by
    simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap :
        (∑ i : ι, ∑ x : G, ∑ j : ι,
            ((sys.d i : ℂ) * sys.χ i x) * starRingEnd ℂ ((sys.d j : ℂ) * sys.χ j x)) =
          ∑ i : ι, ∑ j : ι, ((sys.d i : ℂ) * (sys.d j : ℂ)) *
            (∑ x : G, sys.χ i x * starRingEnd ℂ (sys.χ j x)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul, map_natCast]
      ring
    rw [hswap]
    simp_rw [sys.hortho]
    have hdiag :
        (∑ i : ι, ∑ j : ι, ((sys.d i : ℂ) * (sys.d j : ℂ)) *
            (if i = j then (Fintype.card G : ℂ) else 0)) =
          (Fintype.card G : ℂ) * (∑ i : ι, ((sys.d i : ℂ) ^ 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [sq, mul_comm]
    rw [hdiag]
    have hd : (∑ i : ι, ((sys.d i : ℂ) ^ 2)) = (Fintype.card G : ℂ) := by
      exact_mod_cast hburnside
    rw [hd, sq]
  have hΔ_zero_c : (∑ x : G, Δ x * starRingEnd ℂ (Δ x)) = 0 := by
    have hexp :
        (∑ x : G, Δ x * starRingEnd ℂ (Δ x)) =
          (∑ x : G, regularChar G x * starRingEnd ℂ (regularChar G x)) -
          (∑ x : G, regularChar G x * starRingEnd ℂ (∑ i : ι, (sys.d i : ℂ) * sys.χ i x)) -
          (∑ x : G, (∑ i : ι, (sys.d i : ℂ) * sys.χ i x) * starRingEnd ℂ (regularChar G x)) +
          (∑ x : G, (∑ i : ι, (sys.d i : ℂ) * sys.χ i x) *
            starRingEnd ℂ (∑ j : ι, (sys.d j : ℂ) * sys.χ j x)) := by
      simp only [Δ, map_sub]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hexp, hsum_reg_sq, hsum_cross₁, hsum_cross₂, hsum_irrep_sq]
    ring
  have hΔ_norm : (∑ x : G, ‖Δ x‖ ^ 2) = 0 := by
    have hre := congrArg Complex.re hΔ_zero_c
    rw [Complex.zero_re, Complex.re_sum] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hle : ‖Δ g‖ ^ 2 ≤ ∑ x : G, ‖Δ x‖ ^ 2 :=
    Finset.single_le_sum (fun x _ => sq_nonneg ‖Δ x‖) (Finset.mem_univ g)
  have hsq0 : ‖Δ g‖ ^ 2 = 0 := le_antisymm (hle.trans (le_of_eq hΔ_norm)) (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- **Divisible ambient-domain collapse**: because the full complex function space `G → ℂ` is
divisible over `ℚ`, every `ℤ`-valued additive homomorphism `ord : (G → ℂ) →+ ℤ` vanishes
identically. Thus non-trivial Artin/Dedekind order functionals must be formulated on the integral
virtual-character lattice `virtualCharacterLattice sys` generated by `sys.χ` rather than on all of
`G → ℂ`. -/
theorem divisible_classFun_addMonoidHom_int_eq_zero {G : Type*}
    (ord : (G → ℂ) →+ ℤ) (f : G → ℂ) :
    ord f = 0 := by
  let m : ℕ := (ord f).natAbs + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm_pos)
  let h : G → ℂ := fun g => f g / (m : ℂ)
  have hdiv : f = m • h := by
    funext g
    rw [Pi.smul_apply, nsmul_eq_mul]
    exact (mul_div_cancel₀ (f g) hm_ne).symm
  have hmap : ord f = (m : ℤ) * ord h := by
    rw [hdiv, map_nsmul, nsmul_eq_mul]
  have habs := congrArg Int.natAbs hmap
  rw [Int.natAbs_mul, Int.natAbs_natCast] at habs
  by_cases hq : ord h = 0
  · rw [hmap, hq, mul_zero]
  · have hq_pos : 1 ≤ (ord h).natAbs :=
      Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hq)
    have hge : m ≤ m * (ord h).natAbs :=
      Nat.le_mul_of_pos_right m hq_pos
    dsimp [m] at habs hge
    omega

/-- The integral virtual-character lattice `R(sys) = Span_ℤ {χ_i : i ∈ ι} ≤ (G → ℂ)` generated by
the irreducible characters `sys.χ i`. -/
def virtualCharacterLattice {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (sys : OrthonormalCharacterSystem G ι) : Submodule ℤ (G → ℂ) :=
  Submodule.span ℤ (Set.range sys.χ)

/-- The `i`-th irreducible character `sys.χ i` as a generator of `virtualCharacterLattice sys`. -/
def irrepVirtualChar {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (sys : OrthonormalCharacterSystem G ι) (i : ι) : virtualCharacterLattice sys :=
  ⟨sys.χ i, Submodule.subset_span ⟨i, rfl⟩⟩

/-- Character orthonormality implies `ℤ`-linear independence of `sys.χ`. -/
theorem irrep_linearIndependent_int {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (sys : OrthonormalCharacterSystem G ι) :
    LinearIndependent ℤ sys.χ := by
  rw [Fintype.linearIndependent_iff]
  intro m hm i
  have hpair : (∑ g : G, (∑ j : ι, m j • sys.χ j) g * starRingEnd ℂ (sys.χ i g)) = 0 := by
    rw [hm]; simp
  have hexp :
      (∑ g : G, (∑ j : ι, m j • sys.χ j) g * starRingEnd ℂ (sys.χ i g)) =
        (m i : ℂ) * (Fintype.card G : ℂ) := by
    simp_rw [Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hrow :
        (∑ j : ι, ∑ g : G, ((m j : ℂ) * sys.χ j g) * starRingEnd ℂ (sys.χ i g)) =
          ∑ j : ι, (m j : ℂ) * (∑ g : G, sys.χ j g * starRingEnd ℂ (sys.χ i g)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => mul_assoc _ _ _
    rw [hrow]
    simp_rw [sys.hortho]
    simp
  rw [hexp] at hpair
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  have hmi0 : (m i : ℂ) = 0 := (mul_eq_zero.mp hpair).resolve_right hcard_ne
  exact_mod_cast hmi0

/-- Canonical `ℤ`-basis of `virtualCharacterLattice sys` given by `sys.χ`. -/
noncomputable def virtualCharacterBasis {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
    [DecidableEq ι] (sys : OrthonormalCharacterSystem G ι) :
    Module.Basis ι ℤ (virtualCharacterLattice sys) :=
  Module.Basis.span (irrep_linearIndependent_int sys)

lemma virtualCharacterBasis_apply {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (sys : OrthonormalCharacterSystem G ι) (i : ι) :
    virtualCharacterBasis sys i = irrepVirtualChar sys i := by
  ext g
  change ((Module.Basis.span (irrep_linearIndependent_int sys) i :
    virtualCharacterLattice sys) : G → ℂ) g = sys.χ i g
  rw [Module.Basis.coe_span_apply]

/-- The additive order functional `virtualCharacterLattice sys →+ ℤ` attached to an arbitrary
integer order assignment `n : ι → ℤ` on the irreducible characters. -/
noncomputable def virtualCharacterOrd {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
    [DecidableEq ι] (sys : OrthonormalCharacterSystem G ι) (n : ι → ℤ) :
    virtualCharacterLattice sys →+ ℤ where
  toFun v := ∑ i : ι, (virtualCharacterBasis sys).repr v i * n i
  map_zero' := by simp
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]

@[simp]
theorem virtualCharacterOrd_irrep {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (sys : OrthonormalCharacterSystem G ι) (n : ι → ℤ) (i : ι) :
    virtualCharacterOrd sys n (irrepVirtualChar sys i) = n i := by
  change (∑ j : ι, (virtualCharacterBasis sys).repr (irrepVirtualChar sys i) j * n j) = n i
  rw [← virtualCharacterBasis_apply sys i, Module.Basis.repr_self]
  simp [Finsupp.single_apply]

theorem virtualCharacterOrd_eq_of_irrep_eq {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
    [DecidableEq ι] (sys : OrthonormalCharacterSystem G ι)
    (ord₁ ord₂ : virtualCharacterLattice sys →+ ℤ)
    (h : ∀ i : ι, ord₁ (irrepVirtualChar sys i) = ord₂ (irrepVirtualChar sys i)) :
    ord₁ = ord₂ := by
  ext v
  have hv : v = ∑ i : ι, ((virtualCharacterBasis sys).repr v i) • irrepVirtualChar sys i := by
    have hsum := (virtualCharacterBasis sys).sum_repr v
    simp_rw [virtualCharacterBasis_apply] at hsum
    exact hsum.symm
  rw [hv, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul, h i]

/-- **Universal property of `virtualCharacterLattice sys`**: every integer order assignment
`n : ι → ℤ` (in particular, every nonzero order assignment) is realized by a unique additive
functional `ord : virtualCharacterLattice sys →+ ℤ` satisfying
`∀ i : ι, ord (irrepVirtualChar sys i) = n i`. -/
theorem existsUnique_virtualCharacterOrd {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
    [DecidableEq ι] (sys : OrthonormalCharacterSystem G ι) (n : ι → ℤ) :
    ∃! ord : virtualCharacterLattice sys →+ ℤ,
      ∀ i : ι, ord (irrepVirtualChar sys i) = n i := by
  refine ⟨virtualCharacterOrd sys n, virtualCharacterOrd_irrep sys n, ?_⟩
  intro ord hord
  exact virtualCharacterOrd_eq_of_irrep_eq sys ord (virtualCharacterOrd sys n) fun i =>
    (hord i).trans (virtualCharacterOrd_irrep sys n i).symm

/-- Under Burnside degree-square completeness `∑_i d_i^2 = |G|`, `regularChar G` belongs to
`virtualCharacterLattice sys`. -/
theorem regularChar_mem_virtualCharacterLattice {G ι : Type*} [Group G] [Fintype G]
    [DecidableEq G] [Fintype ι] [DecidableEq ι] (sys : OrthonormalCharacterSystem G ι)
    (hburnside : (∑ i : ι, (sys.d i) ^ 2) = Fintype.card G) :
    regularChar G ∈ virtualCharacterLattice sys := by
  have hfun : regularChar G = ∑ i : ι, (sys.d i : ℤ) • sys.χ i := by
    funext g
    rw [regularChar_eq_sum_degree_mul_irrep sys hburnside g, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [zsmul_eq_mul]
  rw [hfun]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ (sys.d i : ℤ) (Submodule.subset_span ⟨i, rfl⟩)

/-- The regular character `regularChar G` as an element of `virtualCharacterLattice sys` under
Burnside degree-square completeness. -/
def regularVirtualChar {G ι : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Fintype ι] [DecidableEq ι] (sys : OrthonormalCharacterSystem G ι)
    (hburnside : (∑ i : ι, (sys.d i) ^ 2) = Fintype.card G) :
    virtualCharacterLattice sys :=
  ⟨regularChar G, regularChar_mem_virtualCharacterLattice sys hburnside⟩

theorem regularVirtualChar_eq_sum_degree_smul_irrep {G ι : Type*} [Group G] [Fintype G]
    [DecidableEq G] [Fintype ι] [DecidableEq ι] (sys : OrthonormalCharacterSystem G ι)
    (hburnside : (∑ i : ι, (sys.d i) ^ 2) = Fintype.card G) :
    regularVirtualChar sys hburnside =
      ∑ i : ι, sys.d i • irrepVirtualChar sys i := by
  ext g
  change regularChar G g =
    ((∑ i : ι, sys.d i • irrepVirtualChar sys i : virtualCharacterLattice sys) : G → ℂ) g
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
    regularChar_eq_sum_degree_mul_irrep sys hburnside g]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = (sys.d i • sys.χ i) g
  simp [nsmul_eq_mul]

/-- **Virtual-character lattice order-functional bridge
(`ord (regularVirtualChar) = heilbronnZetaOrder`)**: for any additive order functional
`ord : virtualCharacterLattice sys →+ ℤ` on the integral lattice generated by `sys.χ` (modeling
`χ ↦ ord_{s = s₀} L(s, χ)` under Artin direct-sum additivity), Burnside degree-square completeness
identifies `ord (regularVirtualChar sys hburnside)` (modeling `ord_{s = s₀} ζ_L(s)` via
`ζ_L(s) = L(s, reg_{L/K})`) with `heilbronnZetaOrder sys (fun i => ord (irrepVirtualChar sys i))`. -/
theorem ord_regularVirtualChar_eq_heilbronnZetaOrder {G ι : Type*} [Group G] [Fintype G]
    [DecidableEq G] [Fintype ι] [DecidableEq ι] (sys : OrthonormalCharacterSystem G ι)
    (hburnside : (∑ i : ι, (sys.d i) ^ 2) = Fintype.card G)
    (ord : virtualCharacterLattice sys →+ ℤ) :
    ord (regularVirtualChar sys hburnside) =
      heilbronnZetaOrder sys (fun i => ord (irrepVirtualChar sys i)) := by
  rw [regularVirtualChar_eq_sum_degree_smul_irrep sys hburnside, map_sum]
  unfold heilbronnZetaOrder
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_nsmul, nsmul_eq_mul]

/-- **Non-vacuity on any Burnside-complete character system**: because `Fintype.card G ≥ 1`,
Burnside completeness `∑_i d_i^2 = |G|` guarantees an irreducible character `i₀ ∈ ι`, yielding an
additive order functional `ord : virtualCharacterLattice sys →+ ℤ` with strictly positive
regular-character order `0 < ord (regularVirtualChar sys hburnside)` and
`ord (irrepVirtualChar sys i₀) = 1`. -/
theorem exists_virtualCharacterOrd_regular_pos {G ι : Type*} [Group G] [Fintype G]
    [DecidableEq G] [Fintype ι] [DecidableEq ι] (sys : OrthonormalCharacterSystem G ι)
    (hburnside : (∑ i : ι, (sys.d i) ^ 2) = Fintype.card G) :
    ∃ (ord : virtualCharacterLattice sys →+ ℤ) (i₀ : ι),
      ord (irrepVirtualChar sys i₀) = 1 ∧
      0 < ord (regularVirtualChar sys hburnside) := by
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hcard0 : Fintype.card G = 0 := by
      rw [← hburnside, hemp, Finset.sum_empty]
    exact Nat.ne_of_gt Fintype.card_pos hcard0
  rcases hne with ⟨i₀, _⟩
  let n : ι → ℤ := fun i => if i = i₀ then 1 else 0
  refine ⟨virtualCharacterOrd sys n, i₀, ?_, ?_⟩
  · simp [n]
  · rw [ord_regularVirtualChar_eq_heilbronnZetaOrder sys hburnside]
    simp_rw [virtualCharacterOrd_irrep]
    unfold heilbronnZetaOrder
    rw [Finset.sum_eq_single i₀]
    · simp only [n, ↓reduceIte, mul_one]
      exact_mod_cast sys.hd_pos i₀
    · intro j _ hj; simp [n, hj]
    · intro habs; exact (habs (Finset.mem_univ i₀)).elim

/-- **Non-vacuous realization of the simple-zero (`ord = 1`) case**: whenever `sys` contains the
trivial character `i₀ : ι` (`∀ g : G, sys.χ i₀ g = 1`), there exists an additive order functional
`ord : virtualCharacterLattice sys →+ ℤ` such that
`IsCyclicHeckeNonneg sys (fun i => ord (irrepVirtualChar sys i))`,
`ord (regularVirtualChar sys hburnside) = 1`, and `ord (irrepVirtualChar sys i₀) = 1`. -/
theorem exists_virtualCharacterOrd_simple_zero {G ι : Type*} [Group G] [Fintype G]
    [DecidableEq G] [Fintype ι] [DecidableEq ι] (sys : OrthonormalCharacterSystem G ι)
    (hburnside : (∑ i : ι, (sys.d i) ^ 2) = Fintype.card G)
    (i₀ : ι) (htriv : ∀ g : G, sys.χ i₀ g = 1) :
    ∃ ord : virtualCharacterLattice sys →+ ℤ,
      IsCyclicHeckeNonneg sys (fun i => ord (irrepVirtualChar sys i)) ∧
      ord (regularVirtualChar sys hburnside) = 1 ∧
      ord (irrepVirtualChar sys i₀) = 1 := by
  let n : ι → ℤ := fun i => if i = i₀ then 1 else 0
  refine ⟨virtualCharacterOrd sys n, ?_, ?_, ?_⟩
  · intro g
    refine ⟨1, fun _ => 1, fun _ => 1, ?_⟩
    intro x
    simp_rw [virtualCharacterOrd_irrep]
    unfold heilbronnClassFun
    rw [Finset.sum_eq_single i₀]
    · simp [n, htriv x.1]
    · intro j _ hj; simp [n, hj]
    · intro habs; exact (habs (Finset.mem_univ i₀)).elim
  · rw [ord_regularVirtualChar_eq_heilbronnZetaOrder sys hburnside]
    simp_rw [virtualCharacterOrd_irrep]
    have hd1 : sys.d i₀ = 1 := by
      have h1 := sys.hχ_one i₀
      rw [htriv 1] at h1
      exact_mod_cast h1.symm
    unfold heilbronnZetaOrder
    rw [Finset.sum_eq_single i₀]
    · simp [n, hd1]
    · intro j _ hj; simp [n, hj]
    · intro habs; exact (habs (Finset.mem_univ i₀)).elim
  · simp [n]

/-- **Zero-weighted-sum vanishing for cyclic-Hecke-nonnegative integer vectors**: if `n : ι → ℤ`
satisfies `IsCyclicHeckeNonneg sys n` and `heilbronnZetaOrder sys n = 0`, then `n i = 0` for every
`i ∈ ι`. (Applied externally to `n_i = ord_{s = s₀} L(s, χ_i)` at `s₀ ≠ 1` via Brauer–Hecke cyclic
holomorphy and `ζ_L = ∏_i L(s, χ_i)^{d_i}`, this confines poles and zeros of Artin `L`-functions to
zeros of `ζ_L`.) -/
theorem heilbronn_all_zero_of_zetaOrder_eq_zero {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
    [DecidableEq ι] (sys : OrthonormalCharacterSystem G ι) (n : ι → ℤ)
    (hcyc : IsCyclicHeckeNonneg sys n) (hzero : heilbronnZetaOrder sys n = 0) :
    ∀ i : ι, n i = 0 := by
  have hsq := heilbronn_sq_sum_le_zetaOrder_sq sys n hcyc
  rw [hzero] at hsq
  intro i
  have hi_le : (n i) ^ 2 ≤ ∑ j : ι, (n j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (n j)) (Finset.mem_univ i)
  have hi0 : (n i) ^ 2 ≤ 0 := le_trans hi_le (by simpa using hsq)
  have heq0 : (n i) ^ 2 = 0 := le_antisymm hi0 (sq_nonneg (n i))
  exact sq_eq_zero_iff.mp heq0

/-- **Stark's simple-zero character-order inequality and 1D-carrier rigidity** (the algebraic core
of Stark 1974): for any integer vector `n : ι → ℤ` satisfying `IsCyclicHeckeNonneg sys n` with
weighted sum `heilbronnZetaOrder sys n = 1`, every entry satisfies `0 ≤ n i`, and there exists a
unique carrier `i₀ ∈ ι` with `n i₀ = 1`, which moreover satisfies `sys.d i₀ = 1` (while `n j = 0`
for all `j ≠ i₀`). (Applied externally to `n_i = ord_{s = s₀} L(s, χ_i)` at a simple zero `s₀ ≠ 1`
of `ζ_L` via Brauer–Hecke cyclic holomorphy, this yields holomorphy of all Artin `L`-functions at
`s₀` and non-vanishing of all higher-dimensional ones.) -/
theorem stark_simple_zero_holomorphy {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
    [DecidableEq ι] (sys : OrthonormalCharacterSystem G ι) (n : ι → ℤ)
    (hcyc : IsCyclicHeckeNonneg sys n) (hone : heilbronnZetaOrder sys n = 1) :
    (∀ i : ι, 0 ≤ n i) ∧
      (∃ i₀ : ι, n i₀ = 1 ∧ sys.d i₀ = 1 ∧ ∀ j : ι, j ≠ i₀ → n j = 0) := by
  have hsq := heilbronn_sq_sum_le_zetaOrder_sq sys n hcyc
  rw [hone] at hsq
  have hex_ne : ∃ i₀ : ι, n i₀ ≠ 0 := by
    by_contra hall
    simp only [not_exists, Decidable.not_not] at hall
    have hsum0 : heilbronnZetaOrder sys n = 0 := by
      unfold heilbronnZetaOrder
      simp [hall]
    omega
  rcases hex_ne with ⟨i₀, hi₀_ne⟩
  have hi₀_sq_ge : 1 ≤ (n i₀) ^ 2 := by
    rcases lt_or_gt_of_ne hi₀_ne with hlt | hgt <;> nlinarith
  have hother_zero : ∀ j : ι, j ≠ i₀ → n j = 0 := by
    intro j hj
    have hpair : (n i₀) ^ 2 + (n j) ^ 2 ≤ ∑ k : ι, (n k) ^ 2 := by
      have hsub : ({i₀, j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
      have hcard := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => sq_nonneg (n k))
      rwa [Finset.sum_pair hj.symm] at hcard
    have hj_sq : (n j) ^ 2 ≤ 0 := by linarith
    exact sq_eq_zero_iff.mp (le_antisymm hj_sq (sq_nonneg (n j)))
  have hzeta_eval : heilbronnZetaOrder sys n = (sys.d i₀ : ℤ) * n i₀ := by
    unfold heilbronnZetaOrder
    rw [Finset.sum_eq_single i₀]
    · intro j _ hj; rw [hother_zero j hj, mul_zero]
    · intro habs; exact (habs (Finset.mem_univ i₀)).elim
  rw [hone] at hzeta_eval
  have hd_ge : (1 : ℤ) ≤ (sys.d i₀ : ℤ) := Nat.cast_le.mpr (sys.hd_pos i₀)
  have hni₀_eq : n i₀ = 1 := by nlinarith
  have hdi₀_eq : sys.d i₀ = 1 := by
    rw [hni₀_eq, mul_one] at hzeta_eval
    exact_mod_cast hzeta_eval.symm
  refine ⟨fun j => ?_, ⟨i₀, hni₀_eq, hdi₀_eq, hother_zero⟩⟩
  by_cases hj : j = i₀
  · subst hj; omega
  · rw [hother_zero j hj]

end HeilbronnVirtualCharacterBounds

end TruthMines.ArtinDedekindGramBarriers
