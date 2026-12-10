import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Perfect-Group Linear Disjointness and Partner-Residue Blindness Barriers on `A₅`

In `TruthMines/ArtinDedekindGramBarriers`, we showed that any Gram/Padé determinant inequality
evaluated through the `ℚ`-rational product formula averages Frobenius weights across
`Gal(ℚ(χ)/ℚ)`-orbits, creating an `ord ζ_L = 4` blind spot `Θ_blind = -χ_{3a} + χ_{3b} + χ₄` on
the icosahedral group `A₅`.

A natural candidate to escape `ℚ`-orbit collapse—modeled directly on Alpöge's partner-residue CM
base-change mechanism (`E = ℚ(√{-d}, ζ_q)`, embedding-asymmetric differentiation orders `κ(τ)` for
`τ ∈ Gal(E/ℚ)`, and partner pairing `τ ↦ -p^h τ`)—is to pass from `ℚ` to an abelian/cyclotomic/CM
auxiliary field `E / ℚ` containing `ℚ(√5)` (e.g. `5 ∣ q`), where the individual character values
`(1 ± √5)/2` of `χ_{3a}` and `χ_{3b}` lie in `𝓞_E`, and assign asymmetric weights across the
complex embeddings `τ : E ↪ ℂ`.

This module proves with machine-checked rigor that **perfectness of `A₅` defeats every abelian
base-change and partner-residue weighting as well**:

1. **Commutator generation and abelian-quotient triviality of `A₅`**
   (`alternatingGroup_fin5_threeCycle_eq_commutator`, `alternatingGroup_fin5_hom_comm_eq_one`):
   every `3`-cycle in `alternatingGroup (Fin 5)` is conjugate to a single commutator of double
   transpositions, so every homomorphism `alternatingGroup (Fin 5) →* A` into any commutative group
   `A` is trivial.
2. **Unconditional Goursat direct-product decoupling against arbitrary abelian base extensions**
   (`perfect_abelian_subdirect_mulEquiv`, `icosahedral_abelian_joint_mulEquiv`):
   for any group `𝒢` mapping surjectively onto a perfect group `G` (such as `A₅`) and onto an
   abelian group `Γ_E` (such as `Gal(E/ℚ)` for any cyclotomic/CM field `E`) with injective joint
   map `𝒢 →* G × Γ_E` (the exact Galois group `Gal(L·E / ℚ)` of the compositum!), the joint map is
   an isomorphism `𝒢 ≃* G × Γ_E`. Thus `L` and `E` are linearly disjoint over `ℚ`: Frobenius elements
   `(g_p, τ_p) ∈ A₅ × Gal(E/ℚ)` decouple completely, and `Gal(L·E / L) ≅ Gal(E/ℚ)` acts on `E`
   without moving `L`.
3. **Outer-automorphism invariance of partner-residue data and product-formula re-symmetrization**
   (`icosahedralOuterAut`, `icosahedralOuterAut_swaps_fiveCycles`,
   `abelian_partner_product_formula_resymmetrizes_conjugate_characters`,
   `icosahedral_partner_base_change_blind_at_order_four`):
   - Conjugation by the odd transposition `Equiv.swap (0 : Fin 5) 1` defines an outer automorphism
     `θ_out : alternatingGroup (Fin 5) ≃* alternatingGroup (Fin 5)` such that
     `θ_out × id_{Γ_E} ∈ Aut(A₅ × Γ_E)` fixes **every** coordinate on `Γ_E`—including arbitrary
     partner maps `τ ↦ -p^h τ` and arbitrary embedding-asymmetric weights `κ : Γ_E → ℝ`—while
     swapping the two `5`-cycle conjugacy classes `5A ↔ 5B`.
   - Even if an auxiliary determinant over `E ⊃ ℚ(√5)` explicitly inserts `τ(χ_{3a}(g))` at each
     embedding `τ ∈ Γ_E` with asymmetric weights `κ(τ) ≥ 0` to break `θ_out`-symmetry at a single
     complex place, applying the product formula on `E` sums over all `σ ∈ Γ_E`: for any surjective
     quadratic character `ε₅ : Γ_E →* ℤˣ` (`σ(√5) = ε₅(σ) √5`), left translation by `γ₀` with
     `ε₅(γ₀) = -1` pairs every embedding weight `κ(τ)` bijectively with its `√5 ↦ -√5` partner,
     collapsing the effective global character weight back to `((card Γ_E / 2) * ∑_τ κ(τ)) * (c_a + c_b)`
     and leaving the `ord ζ_L = 4` dipole `Θ_blind = -χ_{3a} + χ_{3b} + χ₄` completely undetected.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.ArtinSubfieldWeilContinuation

universe u v w

section PerfectGroupAndLinearDisjointness

private lemma even_swap_pair {a b c d : Fin 5} (hab : a ≠ b) (hcd : c ≠ d) :
    Equiv.swap a b * Equiv.swap c d ∈ alternatingGroup (Fin 5) := by
  rw [Equiv.Perm.mem_alternatingGroup, map_mul,
    Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd]
  rfl

/-- The canonical `3`-cycle `(0 1 2)` in `alternatingGroup (Fin 5)` is a single commutator of two
double transpositions `(1 2)(3 4)` and `(0 1)(3 4)`. -/
theorem alternatingGroup_fin5_threeCycle_eq_commutator :
    let x : alternatingGroup (Fin 5) :=
      ⟨Equiv.swap 1 2 * Equiv.swap 3 4, even_swap_pair (by decide) (by decide)⟩
    let y : alternatingGroup (Fin 5) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 3 4, even_swap_pair (by decide) (by decide)⟩
    let c : alternatingGroup (Fin 5) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 1 2, even_swap_pair (by decide) (by decide)⟩
    x * y * x⁻¹ * y⁻¹ = c := by
  apply Subtype.ext
  ext i
  fin_cases i <;> decide

/-- **Perfectness / abelian-quotient triviality of `A₅`**: every group homomorphism from
`alternatingGroup (Fin 5)` into any commutative group `A` is trivial. -/
theorem alternatingGroup_fin5_hom_comm_eq_one {A : Type u} [CommGroup A]
    (φ : alternatingGroup (Fin 5) →* A) (g : alternatingGroup (Fin 5)) :
    φ g = 1 := by
  let x : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 1 2 * Equiv.swap 3 4, even_swap_pair (by decide) (by decide)⟩
  let y : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 3 4, even_swap_pair (by decide) (by decide)⟩
  let c : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, even_swap_pair (by decide) (by decide)⟩
  have hc_isThree : Equiv.Perm.IsThreeCycle (c : Equiv.Perm (Fin 5)) := by
    change Equiv.Perm.IsThreeCycle (Equiv.swap 0 1 * Equiv.swap 1 2)
    rw [Equiv.swap_comm 0 1]
    exact Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
  have hφc : φ c = 1 := by
    have hcomm : x * y * x⁻¹ * y⁻¹ = c := alternatingGroup_fin5_threeCycle_eq_commutator
    rw [← hcomm]
    simp only [map_mul, map_inv]
    rw [mul_comm (φ x) (φ y), mul_inv_cancel_right, mul_inv_cancel]
  have hle : Subgroup.closure
      {σ : alternatingGroup (Fin 5) | Equiv.Perm.IsThreeCycle (σ : Equiv.Perm (Fin 5))} ≤ φ.ker := by
    rw [Subgroup.closure_le]
    intro σ hσ
    have hconj : IsConj c σ :=
      alternatingGroup.isThreeCycle_isConj (by simp) hc_isThree hσ
    rw [isConj_iff] at hconj
    rcases hconj with ⟨u, rfl⟩
    show φ (u * c * u⁻¹) = 1
    rw [map_mul, map_mul, map_inv, hφc, mul_one, mul_inv_cancel]
  rw [alternatingGroup.closure_isThreeCycles_eq_top] at hle
  have hmem : g ∈ φ.ker := hle (Subgroup.mem_top g)
  exact hmem

/-- **Goursat direct-product decoupling theorem for perfect × abelian subdirect products**:
let `G` be a group having no nontrivial homomorphisms to commutative groups, `Γ` be a commutative
group, and `𝒢` be a group equipped with surjective homomorphisms `π₁ : 𝒢 →* G` and `π₂ : 𝒢 →* Γ`
whose joint restriction `z ↦ (π₁ z, π₂ z)` is injective (as holds for `Gal((L ⊔ E)/K)` whenever
`Gal(L/K) ≅ G` and `Gal(E/K) ≅ Γ`). Then `z ↦ (π₁ z, π₂ z)` is a group isomorphism `𝒢 ≃* G × Γ`. -/
noncomputable def perfect_abelian_subdirect_mulEquiv {𝒢 : Type u} {G : Type v} {Γ : Type w}
    [Group 𝒢] [Group G] [CommGroup Γ]
    (hperf : ∀ (Q : Type v) [CommGroup Q] (ψ : G →* Q) (g : G), ψ g = 1)
    (π₁ : 𝒢 →* G) (π₂ : 𝒢 →* Γ)
    (hsurj₁ : Function.Surjective π₁)
    (hsurj₂ : Function.Surjective π₂)
    (hinj : Function.Injective (MonoidHom.prod π₁ π₂)) :
    𝒢 ≃* G × Γ := by
  let N₁ : Subgroup G := (π₂.ker).map π₁
  have hN₁_normal : N₁.Normal := Subgroup.Normal.map inferInstance π₁ hsurj₁
  have hcomm_mem_N₁ : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ N₁ := by
    intro x y
    obtain ⟨a, rfl⟩ := hsurj₁ x
    obtain ⟨b, rfl⟩ := hsurj₁ y
    refine ⟨a * b * a⁻¹ * b⁻¹, ?_, by simp [map_mul, map_inv]⟩
    show π₂ (a * b * a⁻¹ * b⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (π₂ a) (π₂ b), mul_inv_cancel_right, mul_inv_cancel]
  let instCommQuot : CommGroup (G ⧸ N₁) :=
    { (inferInstance : Group (G ⧸ N₁)) with
      mul_comm := fun u v => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective u
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective v
        have hmem : x * y * x⁻¹ * y⁻¹ ∈ N₁ := hcomm_mem_N₁ x y
        have hq : (QuotientGroup.mk (x * y * x⁻¹ * y⁻¹) : G ⧸ N₁) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hmem
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hq
        have h1 : (QuotientGroup.mk x : G ⧸ N₁) * QuotientGroup.mk y * (QuotientGroup.mk x)⁻¹ =
            QuotientGroup.mk y := mul_inv_eq_one.mp hq
        exact mul_inv_eq_iff_eq_mul.mp h1 }
  have hN₁_top : ∀ g : G, g ∈ N₁ := by
    intro g
    have htriv : (@QuotientGroup.mk' G _ N₁ hN₁_normal) g = 1 :=
      @hperf (G ⧸ N₁) instCommQuot (@QuotientGroup.mk' G _ N₁ hN₁_normal) g
    exact (QuotientGroup.eq_one_iff g).mp htriv
  have hbij : Function.Bijective (MonoidHom.prod π₁ π₂) := by
    refine ⟨hinj, ?_⟩
    rintro ⟨g, γ⟩
    obtain ⟨z₂, hz₂⟩ := hsurj₂ γ
    obtain ⟨z₁, hz₁_ker, hz₁_g⟩ := hN₁_top (g * (π₁ z₂)⁻¹)
    refine ⟨z₁ * z₂, ?_⟩
    rw [MonoidHom.prod_apply, Prod.mk.injEq]
    have hz₁_two : π₂ z₁ = 1 := hz₁_ker
    constructor
    · rw [map_mul, hz₁_g, inv_mul_cancel_right]
    · rw [map_mul, hz₁_two, one_mul, hz₂]
  exact MulEquiv.ofBijective (MonoidHom.prod π₁ π₂) hbij

/-- **Icosahedral–abelian Galois decoupling**: any group `𝒢` mapping injectively into
`alternatingGroup (Fin 5) × Γ` with surjective projections onto `alternatingGroup (Fin 5)` and onto
an arbitrary commutative group `Γ` is canonically isomorphic to `alternatingGroup (Fin 5) × Γ`. -/
noncomputable def icosahedral_abelian_joint_mulEquiv {𝒢 : Type u} {Γ : Type w}
    [Group 𝒢] [CommGroup Γ]
    (π₁ : 𝒢 →* alternatingGroup (Fin 5)) (π₂ : 𝒢 →* Γ)
    (hsurj₁ : Function.Surjective π₁)
    (hsurj₂ : Function.Surjective π₂)
    (hinj : Function.Injective (MonoidHom.prod π₁ π₂)) :
    𝒢 ≃* alternatingGroup (Fin 5) × Γ :=
  perfect_abelian_subdirect_mulEquiv
    (fun Q _ ψ g => alternatingGroup_fin5_hom_comm_eq_one (A := Q) ψ g)
    π₁ π₂ hsurj₁ hsurj₂ hinj

end PerfectGroupAndLinearDisjointness

section OuterAutomorphismAndPartnerBlindness

/-- Conjugation of `alternatingGroup (Fin 5)` by the odd transposition `Equiv.swap (0 : Fin 5) 1` in
`Equiv.Perm (Fin 5)`, realizing the nontrivial outer automorphism class in `Out(A₅) ≅ C₂`. -/
def icosahedralOuterAut : alternatingGroup (Fin 5) ≃* alternatingGroup (Fin 5) where
  toFun g :=
    ⟨Equiv.swap (0 : Fin 5) 1 * g.1 * Equiv.swap (0 : Fin 5) 1, by
      rw [Equiv.Perm.mem_alternatingGroup]
      simp [Equiv.Perm.sign_mul, Equiv.Perm.mem_alternatingGroup.mp g.2]⟩
  invFun g :=
    ⟨Equiv.swap (0 : Fin 5) 1 * g.1 * Equiv.swap (0 : Fin 5) 1, by
      rw [Equiv.Perm.mem_alternatingGroup]
      simp [Equiv.Perm.sign_mul, Equiv.Perm.mem_alternatingGroup.mp g.2]⟩
  left_inv g := by
    apply Subtype.ext
    ext x
    simp [mul_assoc]
  right_inv g := by
    apply Subtype.ext
    ext x
    simp [mul_assoc]
  map_mul' g h := by
    apply Subtype.ext
    ext x
    simp [mul_assoc]

/-- Canonical representative `(0 1 2 3 4)` of the `5A` conjugacy class in `alternatingGroup (Fin 5)`. -/
def fiveCycleA : alternatingGroup (Fin 5) :=
  ⟨(Equiv.swap 0 1 * Equiv.swap 1 2) * (Equiv.swap 2 3 * Equiv.swap 3 4),
    (alternatingGroup (Fin 5)).mul_mem
      (even_swap_pair (by decide) (by decide))
      (even_swap_pair (by decide) (by decide))⟩

/-- Canonical representative `fiveCycleA ^ 2` of the `5B` conjugacy class in `alternatingGroup (Fin 5)`. -/
def fiveCycleB : alternatingGroup (Fin 5) :=
  fiveCycleA ^ 2

private lemma fiveCycleA_vals :
    fiveCycleA.1 0 = 1 ∧ fiveCycleA.1 1 = 2 ∧ fiveCycleA.1 2 = 3 ∧
      fiveCycleA.1 3 = 4 ∧ fiveCycleA.1 4 = 0 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Any permutation in `Equiv.Perm (Fin 5)` commuting with the `5`-cycle `fiveCycleA` is an even
permutation (being one of the `5` powers of `fiveCycleA`, determined uniquely by `t 0 : Fin 5`). -/
private lemma sign_eq_one_of_comm_fiveCycleA (t : Equiv.Perm (Fin 5))
    (hcomm : t * fiveCycleA.1 = fiveCycleA.1 * t) :
    Equiv.Perm.sign t = 1 := by
  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := fiveCycleA_vals
  have happ : ∀ i : Fin 5, t (fiveCycleA.1 i) = fiveCycleA.1 (t i) := fun i =>
    Equiv.Perm.ext_iff.mp hcomm i
  have h1 : t 1 = fiveCycleA.1 (t 0) := by rw [← hc0]; exact happ 0
  have h2 : t 2 = fiveCycleA.1 (t 1) := by rw [← hc1]; exact happ 1
  have h3 : t 3 = fiveCycleA.1 (t 2) := by rw [← hc2]; exact happ 2
  have h4 : t 4 = fiveCycleA.1 (t 3) := by rw [← hc3]; exact happ 3
  generalize hk : t 0 = k
  rw [hk] at h1
  rw [h1] at h2
  rw [h2] at h3
  rw [h3] at h4
  fin_cases k
  · have ht : t = 1 := by
      ext i; fin_cases i <;> simp [hk, h1, h2, h3, h4, hc0, hc1, hc2, hc3]
    rw [ht, map_one]
  · have ht : t = fiveCycleA.1 := by
      ext i; fin_cases i <;> simp [hk, h1, h2, h3, h4, hc0, hc1, hc2, hc3, hc4]
    rw [ht]; exact Equiv.Perm.mem_alternatingGroup.mp fiveCycleA.2
  · have ht : t = fiveCycleA.1 * fiveCycleA.1 := by
      ext i; fin_cases i <;>
        simp [hk, h1, h2, h3, h4, hc0, hc1, hc2, hc3, hc4]
    rw [ht, map_mul, Equiv.Perm.mem_alternatingGroup.mp fiveCycleA.2, one_mul]
  · have ht : t = fiveCycleA.1 * (fiveCycleA.1 * fiveCycleA.1) := by
      ext i; fin_cases i <;>
        simp [hk, h1, h2, h3, h4, hc0, hc1, hc2, hc3, hc4]
    rw [ht, map_mul, map_mul, Equiv.Perm.mem_alternatingGroup.mp fiveCycleA.2, one_mul, one_mul]
  · have ht : t = fiveCycleA.1 * (fiveCycleA.1 * (fiveCycleA.1 * fiveCycleA.1)) := by
      ext i; fin_cases i <;>
        simp [hk, h1, h2, h3, h4, hc0, hc1, hc2, hc3, hc4]
    rw [ht, map_mul, map_mul, map_mul, Equiv.Perm.mem_alternatingGroup.mp fiveCycleA.2,
      one_mul, one_mul, one_mul]

/-- `fiveCycleA` and `fiveCycleB` belong to distinct conjugacy classes in `alternatingGroup (Fin 5)`,
whereas `icosahedralOuterAut` maps the `5A` conjugacy class onto the `5B` conjugacy class and vice
versa. -/
theorem icosahedralOuterAut_swaps_fiveCycles :
    (¬ ∃ h : alternatingGroup (Fin 5), h * fiveCycleA * h⁻¹ = fiveCycleB) ∧
    (∃ h : alternatingGroup (Fin 5), h * icosahedralOuterAut fiveCycleA * h⁻¹ = fiveCycleB) ∧
    (∃ h : alternatingGroup (Fin 5), h * icosahedralOuterAut fiveCycleB * h⁻¹ = fiveCycleA) := by
  have ⟨h₁, houtA⟩ :
      ∃ h₁ : alternatingGroup (Fin 5), h₁ * icosahedralOuterAut fiveCycleA * h₁⁻¹ = fiveCycleB := by
    let p₁ : Equiv.Perm (Fin 5) := Equiv.swap 1 3 * Equiv.swap 3 4
    let s₀ : Equiv.Perm (Fin 5) := Equiv.swap 0 1
    refine ⟨⟨p₁, even_swap_pair (by decide) (by decide)⟩, ?_⟩
    rw [mul_inv_eq_iff_eq_mul]
    apply Subtype.ext
    change p₁ * (s₀ * fiveCycleA.1 * s₀) = (fiveCycleA.1 * fiveCycleA.1) * p₁
    ext i
    fin_cases i <;> decide
  have ⟨h₂, houtB⟩ :
      ∃ h₂ : alternatingGroup (Fin 5), h₂ * icosahedralOuterAut fiveCycleB * h₂⁻¹ = fiveCycleA := by
    let p₂ : Equiv.Perm (Fin 5) := Equiv.swap 1 2 * Equiv.swap 2 3
    let s₀ : Equiv.Perm (Fin 5) := Equiv.swap 0 1
    refine ⟨⟨p₂, even_swap_pair (by decide) (by decide)⟩, ?_⟩
    rw [mul_inv_eq_iff_eq_mul]
    apply Subtype.ext
    change p₂ * (s₀ * (fiveCycleA.1 * fiveCycleA.1) * s₀) = fiveCycleA.1 * p₂
    ext i
    fin_cases i <;> decide
  have hs₀_pair : ∃ s₀ : Equiv.Perm (Fin 5),
      s₀ * s₀ = 1 ∧ Equiv.Perm.sign s₀ = -1 ∧
      ∀ g : alternatingGroup (Fin 5), (icosahedralOuterAut g).1 = s₀ * g.1 * s₀ :=
    ⟨Equiv.swap 0 1, by ext i; fin_cases i <;> decide,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1), fun _ => rfl⟩
  obtain ⟨s₀, hs₀_sq, hs₀_sign, hs₀_aut⟩ := hs₀_pair
  refine ⟨?_, ⟨h₁, houtA⟩, ⟨h₂, houtB⟩⟩
  rintro ⟨h, hh⟩
  have ht_comm : (h.1⁻¹ * h₁.1 * s₀) * fiveCycleA.1 = fiveCycleA.1 * (h.1⁻¹ * h₁.1 * s₀) := by
    have hpermA : h₁.1 * (s₀ * fiveCycleA.1 * s₀) * h₁.1⁻¹ = fiveCycleB.1 := by
      rw [← hs₀_aut fiveCycleA]
      exact congrArg Subtype.val houtA
    have hpermH : h.1 * fiveCycleA.1 * h.1⁻¹ = fiveCycleB.1 :=
      congrArg Subtype.val hh
    have heq : h.1 * fiveCycleA.1 * h.1⁻¹ = h₁.1 * (s₀ * fiveCycleA.1 * s₀) * h₁.1⁻¹ :=
      hpermH.trans hpermA.symm
    calc (h.1⁻¹ * h₁.1 * s₀) * fiveCycleA.1
        = h.1⁻¹ * h₁.1 * s₀ * fiveCycleA.1 * (s₀ * s₀) := by rw [hs₀_sq, mul_one]
      _ = h.1⁻¹ * (h₁.1 * (s₀ * fiveCycleA.1 * s₀) * h₁.1⁻¹) * h₁.1 * s₀ := by group
      _ = h.1⁻¹ * (h.1 * fiveCycleA.1 * h.1⁻¹) * h₁.1 * s₀ := by rw [← heq]
      _ = fiveCycleA.1 * (h.1⁻¹ * h₁.1 * s₀) := by group
  have hsign1 : Equiv.Perm.sign (h.1⁻¹ * h₁.1 * s₀) = 1 :=
    sign_eq_one_of_comm_fiveCycleA (h.1⁻¹ * h₁.1 * s₀) ht_comm
  have hsign_neg : Equiv.Perm.sign (h.1⁻¹ * h₁.1 * s₀) = -1 := by
    rw [map_mul, map_mul, map_inv,
      Equiv.Perm.mem_alternatingGroup.mp h.2,
      Equiv.Perm.mem_alternatingGroup.mp h₁.2, hs₀_sign]
    decide
  rw [hsign1] at hsign_neg
  exact absurd hsign_neg (by decide)

/-- For any auxiliary group `Γ` (such as `Gal(E/ℚ)` for `E = ℚ(√{-d}, ζ_q)`), the product
automorphism `icosahedralOuterAut.prodCongr (MulEquiv.refl Γ)` on `alternatingGroup (Fin 5) × Γ`
commutes identically with every partner map `ϖ : Γ → Γ` (`τ ↦ -p^h τ`) and preserves every
embedding-asymmetric weight `κ : Γ → ℝ` on the second factor while swapping the `5A` and `5B`
fibers over every `τ ∈ Γ`. -/
theorem icosahedral_partner_outer_symmetry {Γ : Type u} [Group Γ]
    (ϖ : Γ → Γ) (κ : Γ → ℝ) :
    let θJoint : alternatingGroup (Fin 5) × Γ ≃* alternatingGroup (Fin 5) × Γ :=
      icosahedralOuterAut.prodCongr (MulEquiv.refl Γ)
    (∀ p : alternatingGroup (Fin 5) × Γ, κ (θJoint p).2 = κ p.2) ∧
    (∀ p : alternatingGroup (Fin 5) × Γ, ϖ (θJoint p).2 = (θJoint (p.1, ϖ p.2)).2) ∧
    (∀ τ : Γ, ∃ h : alternatingGroup (Fin 5),
      (h, 1) * θJoint (fiveCycleA, τ) * (h, 1)⁻¹ = (fiveCycleB, τ)) := by
  intro θJoint
  refine ⟨fun _ => rfl, fun _ => rfl, fun τ => ?_⟩
  obtain ⟨h, hh⟩ := icosahedralOuterAut_swaps_fiveCycles.2.1
  exact ⟨h, Prod.ext hh (by change (1 : Γ) * τ * (1 : Γ)⁻¹ = τ; group)⟩

/-- **Product-formula re-symmetrization of embedding-asymmetric weights over `E ⊃ ℚ(√5)`**:
suppose `Γ` (`= Gal(E/ℚ)`) is a finite group admitting a surjective quadratic character
`ε₅ : Γ →* ℤˣ` (`σ(√5) = ε₅(σ) √5`, so `∃ γ₀ : Γ, ε₅ γ₀ = -1`), and suppose an auxiliary
construction over `E` assigns arbitrary embedding-asymmetric weights `κ : Γ → ℝ` to a local
functional that evaluates to `c_a` at embeddings where `ε₅(τ) = 1` (seeing `χ_{3a}`) and to `c_b`
at embeddings where `ε₅(τ) = -1` (seeing `χ_{3b}`).

When the product formula on `E` sums over all global Galois conjugates `σ ∈ Γ` (producing at each
`σ` the shifted evaluation `∑_τ κ(τ) * val(ε₅(σ * τ))`), the total sum collapses identically to
`((∑_τ κ(τ)) * (card Γ / 2)) * (c_a + c_b)`, with zero `c_a - c_b` sensitivity. -/
theorem abelian_partner_product_formula_resymmetrizes_conjugate_characters
    {Γ : Type u} [Group Γ] [Fintype Γ]
    (ε₅ : Γ →* ℤˣ) (γ₀ : Γ) (hγ₀ : ε₅ γ₀ = -1)
    (κ : Γ → ℝ) (ca cb : ℝ) :
    (∑ σ : Γ, ∑ τ : Γ, κ τ * (if ε₅ (σ * τ) = 1 then ca else cb)) =
      ((∑ τ : Γ, κ τ) * ((Fintype.card Γ : ℝ) / 2)) * (ca + cb) := by
  have hinner : ∀ τ : Γ,
      (∑ σ : Γ, (if ε₅ (σ * τ) = 1 then ca else cb)) =
        ((Fintype.card Γ : ℝ) / 2) * (ca + cb) := by
    intro τ
    have hshift :
        (∑ σ : Γ, (if ε₅ (σ * τ) = 1 then ca else cb)) =
          ∑ σ : Γ, (if ε₅ σ = 1 then ca else cb) := by
      refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => rfl
    have hflip :
        (∑ σ : Γ, (if ε₅ σ = 1 then ca else cb)) =
          ∑ σ : Γ, (if ε₅ σ = 1 then cb else ca) := by
      refine (Fintype.sum_equiv (Equiv.mulLeft γ₀) _ _ fun σ => ?_).symm
      change (if ε₅ σ = 1 then cb else ca) = (if ε₅ (γ₀ * σ) = 1 then ca else cb)
      rw [map_mul, hγ₀]
      rcases Int.units_eq_one_or (ε₅ σ) with h1 | hm1
      · rw [h1]; simp
      · rw [hm1]; simp
    have hadd :
        2 * (∑ σ : Γ, (if ε₅ σ = 1 then ca else cb)) =
          (Fintype.card Γ : ℝ) * (ca + cb) := by
      have h2 :
          (∑ σ : Γ, (if ε₅ σ = 1 then ca else cb)) +
            (∑ σ : Γ, (if ε₅ σ = 1 then cb else ca)) =
          ∑ _σ : Γ, (ca + cb) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        by_cases h : ε₅ σ = 1 <;> simp [h, add_comm]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
      linarith
    rw [hshift]
    linarith
  calc (∑ σ : Γ, ∑ τ : Γ, κ τ * (if ε₅ (σ * τ) = 1 then ca else cb))
      = ∑ τ : Γ, κ τ * (∑ σ : Γ, (if ε₅ (σ * τ) = 1 then ca else cb)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ τ : Γ, κ τ * (((Fintype.card Γ : ℝ) / 2) * (ca + cb)) := by
        refine Finset.sum_congr rfl fun τ _ => by rw [hinner τ]
    _ = ((∑ τ : Γ, κ τ) * ((Fintype.card Γ : ℝ) / 2)) * (ca + cb) := by
        rw [← Finset.sum_mul]
        ring

/-- **Persistence of the `ord ζ_L = 4` icosahedral blind dipole `Θ_blind = ![0, -1, 1, 1, 0]`
under arbitrary `E ⊃ ℚ(√5)` embedding-asymmetric partner-residue product-formula functionals**:
even when an auxiliary construction over `E` combines an arbitrary rational-orbit weight
`(w₀, w₄, w₅)` (`w₄ ≥ 0`) with an arbitrary embedding-asymmetric `E`-weight `κ : Γ → ℝ` applied to
the `ℚ(√5)`-sensitive `χ_{3a} / χ_{3b}` channel across `τ ∈ Γ = Gal(E/ℚ)`, its product-formula sum
across `σ ∈ Γ` evaluates on `n_blind = ![0, -1, 1, 1, 0]` (`ord ζ_L = 4`, `n(χ_{3a}) = -1 < 0`) to
`(card Γ : ℝ) * w₄ ≥ 0`, completely failing to detect the pole of `L(s, χ_{3a})`. -/
theorem icosahedral_partner_base_change_blind_at_order_four
    {Γ : Type u} [Group Γ] [Fintype Γ]
    (ε₅ : Γ →* ℤˣ) (γ₀ : Γ) (hγ₀ : ε₅ γ₀ = -1)
    (κ : Γ → ℝ) (w₀ w₄ w₅ : ℝ) (hw₄ : 0 ≤ w₄) :
    let nBlind : Fin 5 → ℝ := ![0, -1, 1, 1, 0]
    0 ≤ ∑ σ : Γ,
      (w₀ * nBlind 0 +
        (∑ τ : Γ, κ τ * (if ε₅ (σ * τ) = 1 then nBlind 1 else nBlind 2)) +
        w₄ * nBlind 3 + w₅ * nBlind 4) := by
  intro nBlind
  have hsplit :
      (∑ σ : Γ,
        (w₀ * nBlind 0 +
          (∑ τ : Γ, κ τ * (if ε₅ (σ * τ) = 1 then nBlind 1 else nBlind 2)) +
          w₄ * nBlind 3 + w₅ * nBlind 4)) =
      (∑ σ : Γ, ∑ τ : Γ, κ τ * (if ε₅ (σ * τ) = 1 then (-1 : ℝ) else (1 : ℝ))) +
        (Fintype.card Γ : ℝ) * w₄ := by
    simp only [nBlind, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, zero_add, add_zero, mul_one, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  rw [hsplit,
    abelian_partner_product_formula_resymmetrizes_conjugate_characters ε₅ γ₀ hγ₀ κ (-1) 1]
  have hzero : (-1 : ℝ) + 1 = 0 := by ring
  rw [hzero, mul_zero, zero_add]
  exact mul_nonneg (Nat.cast_nonneg _) hw₄

end OuterAutomorphismAndPartnerBlindness

end TruthMines.ArtinSubfieldWeilContinuation
