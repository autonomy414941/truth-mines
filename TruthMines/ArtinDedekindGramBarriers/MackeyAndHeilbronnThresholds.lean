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
3. **Heilbronn virtual character bounds, ERH critical-line pole confinement, and Stark's simple-zero
   theorem** (`heilbronn_norm_le_zetaOrder`, `aramata_brauer_quotient_order_nonneg`,
   `heilbronn_sq_sum_le_zetaOrder_sq`, `heilbronn_all_zero_of_zetaOrder_eq_zero`,
   `stark_simple_zero_holomorphy`): for any orthonormal system of irreducible characters of a
   finite group `G` and any integer order vector `n : ι → ℤ` whose restriction to every cyclic
   subgroup `<g>` decomposes into a non-negative integer combination of unitary 1D characters
   (the Brauer/Hecke holomorphy input at `s₀ ≠ 1`),
   - `‖Θ g‖ ≤ ∑ i, d i * n i` for every `g : G`,
   - `∑ i, (n i)^2 ≤ (∑ i, d i * n i)^2` (Heilbronn's `L²` inequality),
   - `∑ i, d i * n i = 0 → ∀ i, n i = 0` (confining all poles and zeros of Artin `L`-functions in
     the critical strip to zeros of `ζ_L` on `Re s = 1/2` under ERH), and
   - `∑ i, d i * n i = 1 → (∀ i, 0 ≤ n i) ∧ (∃! i₀, n i₀ = 1) ∧ (∀ i, n i = 1 → d i = 1)`
     (Stark's simple-zero holomorphy theorem and 1-dimensional carrier rigidity).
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

/-- **ERH critical-line pole confinement**: at any point `s₀ ≠ 1` where `ord_{s = s₀} ζ_L(s) = 0`
(under ERH, every point in `0 < Re s < 1` off `Re s = 1/2`), every irreducible Artin `L`-function
has `n_i = 0` (neither zero nor pole). -/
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

/-- **Stark's simple-zero holomorphy and 1D-carrier theorem** (Stark 1974): if `ζ_L` has a simple
zero at `s₀ ≠ 1` (`heilbronnZetaOrder = 1`), then no irreducible Artin `L`-function has a pole at
`s₀` (`∀ i, 0 ≤ n i`), a unique irreducible character `i₀` vanishes at `s₀` (`n i₀ = 1`), and that
unique carrier is 1-dimensional (`d i₀ = 1`), so all higher-dimensional Artin `L`-functions are
analytic and non-vanishing at `s₀`. -/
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
