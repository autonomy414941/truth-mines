module

public import TruthMines.Results.SzpiroAndEffectiveShafarevich.LinearDiscriminantUniformAbc
public import TruthMines.Results.HyperellipticEffectiveShafarevich.OddDegreeWeierstrassAndGoodReduction
public import TruthMines.Core.Algebra.Polynomial.RootDiscriminant
public import TruthMines.Core.NumberTheory.NumberFieldHeightsAndSUnits.AbcRadical
public import TruthMines.Core.NumberTheory.NumberFieldHeightsAndSUnits.NaturalCast

/-!
# Three-Root Splitting Subextensions & Polynomial Bounds on Projective Root Invariants

This module establishes the shared field-theoretic and Diophantine engine underlying both the
class-number-free polynomial Győry–von Känel monic polynomial translation theorem and the
general-genus Effective Hyperelliptic Shafarevich theorem:

1. **Splitting-Field Factorial Degree Bound (`finrank_le_factorial_of_isSplittingField`)**:
   Every splitting field `G` of a nonzero polynomial `f ∈ K[X]` of degree `n` satisfies
   `Module.finrank K G ≤ n!`.
2. **Three-Root Subextension Unramifiedness & Serre Discriminant Bound
   (`three_root_ratio_polynomial_height_bound`)**:
   Given any monic separable polynomial `f ∈ K[X]` of degree `n ≥ 3` (`[K : ℚ] ≤ d_max`) admitting
   local smooth affine models outside `S` (at primes of residue characteristic `> n(n-1)(n-2)`) and
   outside `S_rad` (`S ⊆ S_rad`), every triple of distinct roots `α₁, α₂, α₃` in a splitting field
   `G` generates an intermediate number field `L = K(α₁, α₂, α₃) ⊆ G` of relative degree
   `1 ≤ [L : K] ≤ m_n := n(n - 1)(n - 2)` that is unramified outside `S` at all primes of `𝓞 L`
   with `heightOneCharPrime 𝔓 > [L : K]`. Combining `TruthMines.Core.NumberTheory.natAbs_discr_le_of_unramified_outside`
   with `linear_discriminant_uniform_abc_eps_subexponential (m_n * d_max)` bounds every 3-root
   ratio `h_G((α₁ - α₃) / (α₂ - α₃))` polynomially by
   `C₁(n, d_max, ε) * |discr K|^{m_n + ε} * N_S^{m_n - 1 + ε/2} * exp((ε/2) * [K : ℚ] * r_K(S_rad \ S))`.
3. **Projective Root-Invariant Polynomial Height Bound
   (`depressed_projective_invariants_height_bound`)**:
   For any depressed monic separable polynomial `f₁(X) = Xⁿ + ∑_{k=2}ⁿ c_k X^{n-k} ∈ K[X]`
   (`n ≥ 3`, `f₁.coeff (n - 1) = 0`), defines the scale-invariant `K`-rational projective root
   invariants `projectiveRootInvariant f₁ k := c_k^{n(n-1)} / f₁.discr^k` and proves
   `∑_{k=2}ⁿ h_K(projectiveRootInvariant f₁ k) ≤ C(n, d_max, ε) * |discr K|^{m_n + ε} * N_S^{m_n - 1 + ε}`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Classical Finset BigOperators NumberField nonZeroDivisors Polynomial
open NumberField Polynomial
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential
open TruthMines.Core
open TruthMines.Core.NumberTheory
open TruthMines.SzpiroAndEffectiveShafarevich

open TruthMines.Core.Algebra.Polynomial (multiset_map_prod_eq_finset_prod prod_root_diffs_eq_sign_mul_discr)

open TruthMines.Core.NumberTheory (logarithmicRadical logarithmicRadical_le_siegelLogConductor)
open TruthMines.Core.NumberTheory (absoluteLogHeight_natCast_le)

namespace TruthMines.HyperellipticEffectiveShafarevich

universe u

private lemma splits_finset_prod_X_sub_C {L ι : Type*} [Field L]
    (s : Finset ι) (f : ι → L) :
    (∏ i ∈ s, (X - C (f i) : L[X])).Splits := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.prod_empty]
    exact Polynomial.Splits.C 1
  | cons a t _ ih =>
    rw [Finset.prod_cons]
    exact Polynomial.Splits.mul (Polynomial.Splits.X_sub_C (f a)) ih

private lemma isIntegral_of_injective_algebraMap {F G : Type*} [Field F] [Field G] [Algebra F G]
    {z : F} (hz : IsIntegral ℤ (algebraMap F G z)) :
    IsIntegral ℤ z := by
  rcases hz with ⟨p, hp_mon, hp_ev⟩
  refine ⟨p, hp_mon, (algebraMap F G).injective ?_⟩
  rw [map_zero, Polynomial.eval₂_eq_eval_map, ← Polynomial.eval_map_apply, Polynomial.map_map,
    show (algebraMap F G).comp (algebraMap ℤ F) = algebraMap ℤ G from RingHom.ext_int _ _,
    ← Polynomial.eval₂_eq_eval_map]
  exact hp_ev

private lemma isIntegral_finset_prod {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (T : Finset ι) (g : ι → A) (hg : ∀ i ∈ T, IsIntegral R (g i)) :
    IsIntegral R (∏ i ∈ T, g i) := by
  induction T using Finset.cons_induction with
  | empty => rw [Finset.prod_empty]; exact isIntegral_one
  | cons a U _ ih =>
    rw [Finset.prod_cons]
    exact (hg a (Finset.mem_cons_self a U)).mul
      (ih fun b hb => hg b (Finset.mem_cons_of_mem hb))

private lemma adjoin_simple_affine_eq_top
    {F₀ G : Type*} [Field F₀] [Field G] [Algebra F₀ G] [FiniteDimensional F₀ G]
    (x : G) {a₀ b₀ : F₀} (ha₀ : a₀ ≠ 0) :
    let F₁ := IntermediateField.adjoin F₀ ({x} : Set G)
    let x₁ : F₁ := ⟨x, IntermediateField.mem_adjoin_simple_self F₀ x⟩
    let t : F₁ := (algebraMap F₀ F₁ a₀)⁻¹ * (x₁ - algebraMap F₀ F₁ b₀)
    Algebra.adjoin F₀ ({t} : Set F₁) = ⊤ := by
  intro F₁ x₁ t
  have hadj_x₁ : Algebra.adjoin F₀ ({x₁} : Set F₁) = ⊤ := by
    have hsub : Algebra.adjoin F₀ ({x} : Set G) ≤
        (Algebra.adjoin F₀ ({x₁} : Set F₁)).map F₁.val := by
      rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
      exact ⟨x₁, Algebra.subset_adjoin (Set.mem_singleton x₁), rfl⟩
    have hF₁_alg : F₁.toSubalgebra = Algebra.adjoin F₀ ({x} : Set G) :=
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic x)
    rw [eq_top_iff]
    intro z _
    have hz_mem : (z : G) ∈ Algebra.adjoin F₀ ({x} : Set G) := by
      rw [← hF₁_alg]
      exact z.2
    rcases hsub hz_mem with ⟨y, hy, hyz⟩
    have hy_eq : y = z := Subtype.ext hyz
    rwa [← hy_eq]
  rw [eq_top_iff, ← hadj_x₁, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
  have hx₁_eq : x₁ = algebraMap F₀ F₁ a₀ * t + algebraMap F₀ F₁ b₀ := by
    dsimp only [t]
    have hne : algebraMap F₀ F₁ a₀ ≠ 0 := (map_ne_zero (algebraMap F₀ F₁)).mpr ha₀
    field_simp [hne]; ring
  rw [hx₁_eq]
  exact Subalgebra.add_mem _
    (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Algebra.subset_adjoin (Set.mem_singleton t)))
    (Subalgebra.algebraMap_mem _ _)

set_option linter.style.haveILetI false in
private lemma adjoin_insert_step
    {K G : Type*} [Field K] [Field G] [Algebra K G] [FiniteDimensional K G]
    (S₀ : Set G) (z : G) :
    let F₀ : IntermediateField K G := IntermediateField.adjoin K S₀
    let F₁ : IntermediateField K G := IntermediateField.adjoin K (insert z S₀)
    have hle : F₀ ≤ F₁ := IntermediateField.adjoin_le_iff.mpr fun _ hx =>
      IntermediateField.subset_adjoin K (insert z S₀) (Set.mem_insert_of_mem z hx)
    letI : Algebra F₀ F₁ := (IntermediateField.inclusion hle).toAlgebra
    let z₁ : F₁ := ⟨z, IntermediateField.subset_adjoin K (insert z S₀) (Set.mem_insert z S₀)⟩
    IntermediateField.adjoin F₀ ({z₁} : Set F₁) = ⊤ ∧
      Module.finrank F₀ F₁ = (minpoly F₀ z₁).natDegree ∧
      ∀ {a₀ b₀ : F₀}, a₀ ≠ 0 →
        Algebra.adjoin F₀ ({(algebraMap F₀ F₁ a₀)⁻¹ * (z₁ - algebraMap F₀ F₁ b₀)} : Set F₁) = ⊤ := by
  intro F₀ F₁ hle z₁
  letI : Algebra F₀ F₁ := (IntermediateField.inclusion hle).toAlgebra
  letI : IsScalarTower K F₀ F₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower F₀ F₁ G := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : FiniteDimensional F₀ F₁ := FiniteDimensional.left F₀ F₁ G
  have htop : IntermediateField.adjoin F₀ ({z₁} : Set F₁) = ⊤ := by
    let M : IntermediateField F₀ F₁ := IntermediateField.adjoin F₀ ({z₁} : Set F₁)
    let M_G : IntermediateField K G := (M.restrictScalars K).map F₁.val
    have hF₁_le : F₁ ≤ M_G := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hxS
      · exact ⟨z₁, IntermediateField.mem_adjoin_simple_self F₀ z₁, rfl⟩
      · let x₀ : F₀ := ⟨x, IntermediateField.subset_adjoin K S₀ hxS⟩
        exact ⟨algebraMap F₀ F₁ x₀, M.algebraMap_mem x₀, rfl⟩
    rw [eq_top_iff]
    intro y _
    rcases hF₁_le y.2 with ⟨w, hw, hwy⟩
    have hwy' : w = y := Subtype.ext hwy
    rwa [← hwy']
  have hfin : Module.finrank F₀ F₁ = (minpoly F₀ z₁).natDegree := by
    have h1 : Module.finrank F₀ (⊤ : IntermediateField F₀ F₁) = Module.finrank F₀ F₁ :=
      LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
    rw [← h1, ← htop, IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral z₁)]
  refine ⟨htop, hfin, fun {a₀ b₀} ha₀ => ?_⟩
  let t : F₁ := (algebraMap F₀ F₁ a₀)⁻¹ * (z₁ - algebraMap F₀ F₁ b₀)
  change Algebra.adjoin F₀ ({t} : Set F₁) = ⊤
  have ht_mem : t ∈ Algebra.adjoin F₀ ({t} : Set F₁) :=
    Algebra.subset_adjoin (Set.mem_singleton t)
  have hadj_z₁ : Algebra.adjoin F₀ ({z₁} : Set F₁) = ⊤ := by
    have h1 := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (R := F₀) z₁)
    rw [htop] at h1
    exact h1.symm
  rw [eq_top_iff, ← hadj_z₁, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
  have hz₁_eq : z₁ = algebraMap F₀ F₁ a₀ * t + algebraMap F₀ F₁ b₀ := by
    dsimp only [t]
    have hne : algebraMap F₀ F₁ a₀ ≠ 0 := (map_ne_zero (algebraMap F₀ F₁)).mpr ha₀
    field_simp [hne]; ring
  rw [hz₁_eq]
  exact Subalgebra.add_mem _
    (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ht_mem)
    (Subalgebra.algebraMap_mem _ _)

/-! ## Section 1: Splitting-Field Factorial Degree Bound -/

set_option linter.style.haveILetI false in
/-- Every splitting field `G` of a nonzero polynomial `f : F[X]` satisfies
`Module.finrank F G ≤ f.natDegree.factorial`. -/
theorem finrank_le_factorial_of_isSplittingField :
    ∀ (n : ℕ) {F G : Type u} [Field F] [Field G] [Algebra F G]
      (f : F[X]),
      f ≠ 0 →
      f.natDegree = n →
      [Polynomial.IsSplittingField F G f] →
      Module.finrank F G ≤ n.factorial
  | 0, F, G, _, _, _, f, hf0, hdeg0, hISF => by
      letI := hISF
      have _ : FiniteDimensional F G := Polynomial.IsSplittingField.finiteDimensional G f
      have hroot_empty : (f.rootSet G : Set G) = ∅ := by
        ext x
        simp only [Polynomial.mem_rootSet, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ haev
        have hmap_deg : (f.map (algebraMap F G)).natDegree = 0 := by
          rw [f.natDegree_map_eq_of_injective (algebraMap F G).injective, hdeg0]
        obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hmap_deg
        have hc0 : c ≠ 0 := by
          intro h0
          have hne : f.map (algebraMap F G) ≠ 0 := Polynomial.map_ne_zero hf0
          apply hne
          rw [← hc, h0, Polynomial.C_0]
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← hc, Polynomial.eval_C] at haev
        exact hc0 haev
      have hadj : Algebra.adjoin F (f.rootSet G : Set G) = ⊤ :=
        Polynomial.IsSplittingField.adjoin_rootSet G f
      rw [hroot_empty, Algebra.adjoin_empty F G] at hadj
      have hfin1 : Module.finrank F G = 1 := by
        have hsurj : Function.Surjective (Algebra.linearMap F G) := by
          intro x
          have hx : x ∈ (⊤ : Subalgebra F G) := Algebra.mem_top
          rw [← hadj, Algebra.mem_bot] at hx
          exact hx
        have heq := LinearEquiv.finrank_eq
          (LinearEquiv.ofBijective (Algebra.linearMap F G) ⟨(algebraMap F G).injective, hsurj⟩)
        exact heq.symm.trans (Module.finrank_self F)
      rw [hfin1, Nat.factorial_zero]
  | n + 1, F, G, _, _, _, f, hf0, hdeg, hISF => by
      letI := hISF
      have _ : FiniteDimensional F G := Polynomial.IsSplittingField.finiteDimensional G f
      let φ := algebraMap F G
      have hsp : (f.map φ).Splits := Polynomial.IsSplittingField.splits G f
      have hdeg_map : (f.map φ).natDegree = n + 1 := by
        rw [f.natDegree_map_eq_of_injective φ.injective, hdeg]
      have hdeg_ne0 : (f.map φ).degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hf0), hdeg_map]
        exact_mod_cast Nat.succ_ne_zero n
      obtain ⟨α, hα_eval⟩ := hsp.exists_eval_eq_zero hdeg_ne0
      have hα_aeval : Polynomial.aeval α f = 0 := by
        rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
      let E : IntermediateField F G := IntermediateField.adjoin F ({α} : Set G)
      letI : FiniteDimensional F E :=
        IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral α)
      letI : FiniteDimensional E G := FiniteDimensional.right F E G
      have hdeg_E : Module.finrank F E ≤ n + 1 := by
        have hint : IsIntegral F α := Algebra.IsIntegral.isIntegral α
        rw [IntermediateField.adjoin.finrank hint]
        exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd F α hα_aeval) hf0).trans hdeg.le
      let α_E : E := ⟨α, IntermediateField.mem_adjoin_simple_self F α⟩
      let f_E : E[X] := f.map (algebraMap F E)
      have hfE0 : f_E ≠ 0 := Polynomial.map_ne_zero hf0
      have hdeg_fE : f_E.natDegree = n + 1 := by
        dsimp only [f_E]
        rw [f.natDegree_map_eq_of_injective (algebraMap F E).injective, hdeg]
      have hroot_E : f_E.IsRoot α_E := by
        change f_E.eval α_E = 0
        apply (algebraMap E G).injective
        rw [map_zero]
        have hmap_fE : f_E.map (algebraMap E G) = f.map φ := by
          dsimp only [f_E, φ]
          rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq F E G]
        have hev_map : algebraMap E G (f_E.eval α_E) = (f_E.map (algebraMap E G)).eval α := by
          simpa using (Polynomial.eval_map_apply (algebraMap E G) α_E (p := f_E)).symm
        rw [hev_map, hmap_fE]
        exact hα_eval
      obtain ⟨q, hq_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot_E
      have hlin_ne : (X - C α_E : E[X]) ≠ 0 := (Polynomial.monic_X_sub_C α_E).ne_zero
      have hq0 : q ≠ 0 := fun h0 => hfE0 (by rw [hq_eq, h0, mul_zero])
      have hdeg_q : q.natDegree = n := by
        have h1 := congrArg Polynomial.natDegree hq_eq
        rw [hdeg_fE, Polynomial.natDegree_mul hlin_ne hq0, Polynomial.natDegree_X_sub_C] at h1
        omega
      have hfG_eq : f.map φ = (X - C α) * q.map (algebraMap E G) := by
        have hmap_fE : f_E.map (algebraMap E G) = f.map φ := by
          dsimp only [f_E, φ]
          rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq F E G]
        rw [← hmap_fE, hq_eq, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
          Polynomial.map_C]
        rfl
      have hq_sp : (q.map (algebraMap E G)).Splits := by
        rw [hfG_eq] at hsp
        exact ((Polynomial.splits_mul (Polynomial.monic_X_sub_C α).ne_zero
          (Polynomial.map_ne_zero hq0)).mp hsp).2
      have hq_adj : Algebra.adjoin E (q.rootSet G : Set G) = ⊤ := by
        let S_alg : Subalgebra E G := Algebra.adjoin E (q.rootSet G : Set G)
        let S_F : Subalgebra F G :=
          { carrier := (S_alg : Set G)
            mul_mem' := S_alg.mul_mem
            one_mem' := S_alg.one_mem
            add_mem' := S_alg.add_mem
            zero_mem' := S_alg.zero_mem
            algebraMap_mem' := fun c => by
              rw [IsScalarTower.algebraMap_apply F E G c]
              exact S_alg.algebraMap_mem (algebraMap F E c) }
        have htop_F : (⊤ : Subalgebra F G) ≤ S_F := by
          rw [← Polynomial.IsSplittingField.adjoin_rootSet G f, Algebra.adjoin_le_iff]
          intro x hx
          have hx_ev : (f.map φ).eval x = 0 := by
            have ha := (Polynomial.mem_rootSet.mp hx).2
            rwa [Polynomial.aeval_def, ← Polynomial.eval_map] at ha
          rw [hfG_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hx_ev
          rcases hx_ev with rfl | hqx
          · change algebraMap E G α_E ∈ S_alg
            exact S_alg.algebraMap_mem α_E
          · refine Algebra.subset_adjoin ?_
            rw [Polynomial.mem_rootSet]
            refine ⟨hq0, ?_⟩
            rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
        rw [eq_top_iff]
        intro z _
        exact htop_F Algebra.mem_top
      letI : Polynomial.IsSplittingField E G q :=
        { splits' := hq_sp
          adjoin_rootSet' := hq_adj }
      have hdeg_EG : Module.finrank E G ≤ n.factorial :=
        finrank_le_factorial_of_isSplittingField n q hq0 hdeg_q
      rw [← Module.finrank_mul_finrank F E G, Nat.factorial_succ]
      exact Nat.mul_le_mul hdeg_E hdeg_EG

/-! ## Section 2: Local-to-Global Prime-to-`v` Clearing & 3-Root Subextension Discriminant Bound -/

private lemma aeval_derivative_mem_differentIdeal_of_monic_root
    (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (τ : 𝓞 E) (hadj : Algebra.adjoin F ({algebraMap (𝓞 E) E τ} : Set E) = ⊤)
    (P : (𝓞 F)[X]) (hP_monic : P.Monic) (hP_eval : Polynomial.aeval τ P = 0) :
    Polynomial.aeval τ (Polynomial.derivative P) ∈ differentIdeal (𝓞 F) (𝓞 E) := by
  let _ : Algebra (𝓞 F) E := ((algebraMap F E).comp (algebraMap (𝓞 F) F)).toAlgebra
  have _ : IsScalarTower (𝓞 F) F E := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower (𝓞 F) (𝓞 E) E :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : Algebra.IsSeparable F E := Algebra.IsSeparable.of_integral F E
  have hτ_int : IsIntegral (𝓞 F) τ := ⟨P, hP_monic, by simpa [Polynomial.aeval_def] using hP_eval⟩
  obtain ⟨G_div, hPG⟩ := minpoly.isIntegrallyClosed_dvd hτ_int hP_eval
  have hderiv :
      Polynomial.derivative P =
        Polynomial.derivative (minpoly (𝓞 F) τ) * G_div +
          minpoly (𝓞 F) τ * Polynomial.derivative G_div := by
    rw [hPG, Polynomial.derivative_mul]
  have heval_d :
      Polynomial.aeval τ (Polynomial.derivative P) =
        Polynomial.aeval τ (Polynomial.derivative (minpoly (𝓞 F) τ)) *
          Polynomial.aeval τ G_div := by
    rw [hderiv, map_add, map_mul, map_mul, minpoly.aeval (𝓞 F) τ, zero_mul, add_zero]
  rw [heval_d]
  exact Ideal.mul_mem_right _ _ (aeval_derivative_mem_differentIdeal (𝓞 F) F E τ hadj)

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra in
private lemma differentIdeal_tower_eq
    (K E L : Type*) [Field K] [NumberField K]
    [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]
    [IsScalarTower (𝓞 K) (𝓞 E) (𝓞 L)] :
    differentIdeal (𝓞 K) (𝓞 L) =
      differentIdeal (𝓞 E) (𝓞 L) *
        (differentIdeal (𝓞 K) (𝓞 E)).map (algebraMap (𝓞 E) (𝓞 L)) :=
  differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 K) (𝓞 E) (𝓞 L)

/-- Every `x : K` with `v x ≤ 1` admits `a s : 𝓞 K` with `v (s : K) = 1`
(`s ∉ v.maximalIdeal.asIdeal`) and `(s : K) * x = (a : K)`. -/
lemma exists_ringOfIntegers_mul_eq_of_finitePlace_le_one {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {x : K} (hx_v : v x ≤ 1) :
    ∃ a s : 𝓞 K, s ∉ v.maximalIdeal.asIdeal ∧ v (s : K) = 1 ∧
      (algebraMap (𝓞 K) K s) * x = algebraMap (𝓞 K) K a := by
  by_cases hx0 : x = 0
  · subst hx0
    refine ⟨0, 1, ?_, map_one v, by simp⟩
    intro h1
    exact v.maximalIdeal.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  · have hord_v : 0 ≤ ordPlace v x := (finitePlace_le_one_iff_ordPlace_nonneg v hx0).mp hx_v
    let T : Finset (FinitePlace K) := (sUnitSupport x hx0).erase v
    let e_exp : FinitePlace K → ℤ := fun u => max (0 : ℤ) (-ordPlace u x)
    let 𝔇 : (FractionalIdeal (𝓞 K)⁰ K)ˣ := ∏ u ∈ T, (primeUnitIdeal u) ^ (e_exp u)
    have hnot_le : ¬ (𝔇.1 ≤ (primeUnitIdeal v).1) := by
      intro hle
      have hcnt := FractionalIdeal.count_mono K v.maximalIdeal 𝔇.ne_zero hle
      have h1 : FractionalIdeal.count K v.maximalIdeal (primeUnitIdeal v).1 = 1 := by
        have hp : (primeUnitIdeal v) = ∏ u ∈ ({v} : Finset (FinitePlace K)),
            (primeUnitIdeal u) ^ (1 : ℤ) := by simp
        rw [hp, count_prod_primeUnitIdeal_zpow]
        simp
      have h0 : FractionalIdeal.count K v.maximalIdeal 𝔇.1 = 0 := by
        dsimp only [𝔇]
        rw [count_prod_primeUnitIdeal_zpow]
        have hvT : v ∉ T := Finset.notMem_erase v _
        simp [hvT]
      omega
    obtain ⟨s_K, hs_mem, hs_not_pv⟩ := Set.not_subset.mp hnot_le
    have hs_ne : s_K ≠ 0 := fun h0 => hs_not_pv (h0 ▸ (primeUnitIdeal v).1.zero_mem)
    have hord_s : ∀ u : FinitePlace K, (if u ∈ T then e_exp u else 0) ≤ ordPlace u s_K := by
      intro u
      have hle_sp : FractionalIdeal.spanSingleton (𝓞 K)⁰ s_K ≤ 𝔇.1 :=
        FractionalIdeal.spanSingleton_le_iff_mem.mpr hs_mem
      have hcnt := FractionalIdeal.count_mono K u.maximalIdeal
        (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hs_ne) hle_sp
      dsimp only [𝔇] at hcnt
      rwa [count_prod_primeUnitIdeal_zpow] at hcnt
    have hs_fin : ∀ u : FinitePlace K, u s_K ≤ 1 := by
      intro u
      rw [finitePlace_le_one_iff_ordPlace_nonneg u hs_ne]
      have hu := hord_s u
      by_cases hmem : u ∈ T
      · simp only [hmem, ↓reduceIte] at hu
        have hnn : 0 ≤ e_exp u := le_max_left _ _
        omega
      · simpa [hmem] using hu
    obtain ⟨s, hs_eq⟩ := exists_ringOfIntegers_of_forall_finitePlace_le_one hs_fin
    have hs_notMem : s ∉ v.maximalIdeal.asIdeal := by
      intro hs_mem_p
      have hmem_coe : s_K ∈ (v.maximalIdeal.asIdeal : FractionalIdeal (𝓞 K)⁰ K) :=
        (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mpr ⟨s, hs_mem_p, hs_eq⟩
      rw [← primeUnitIdeal_coe] at hmem_coe
      exact hs_not_pv hmem_coe
    have hvs1 : v (s : K) = 1 := by
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap, ← FinitePlace.norm_embedding_eq]
      exact (FinitePlace.norm_eq_one_iff_notMem K v.maximalIdeal s).mpr hs_notMem
    have hord_sv : ordPlace v s_K = 0 := by
      have hs_coe : (s : K) = s_K := by
        simpa [NumberField.RingOfIntegers.coe_eq_algebraMap] using hs_eq
      exact (finitePlace_eq_one_iff_ordPlace_eq_zero v hs_ne).mp (hs_coe ▸ hvs1)
    have hsx_fin : ∀ u : FinitePlace K, u ((s : K) * x) ≤ 1 := by
      intro u
      have hs_coe : (s : K) = s_K := by
        simpa [NumberField.RingOfIntegers.coe_eq_algebraMap] using hs_eq
      rw [hs_coe]
      have hsx_ne : s_K * x ≠ 0 := mul_ne_zero hs_ne hx0
      rw [finitePlace_le_one_iff_ordPlace_nonneg u hsx_ne, ordPlace_mul u hs_ne hx0]
      have hu_s := hord_s u
      by_cases huv : u = v
      · subst huv
        omega
      · by_cases hu_supp : u ∈ sUnitSupport x hx0
        · have huT : u ∈ T := Finset.mem_erase.mpr ⟨huv, hu_supp⟩
          simp only [huT, ↓reduceIte, e_exp] at hu_s
          have hge_neg : -ordPlace u x ≤ max (0 : ℤ) (-ordPlace u x) := le_max_right _ _
          omega
        · have h0 : ordPlace u x = 0 := ordPlace_eq_zero_of_notMem_sUnitSupport hx0 hu_supp
          have hnn : 0 ≤ ordPlace u s_K :=
            (finitePlace_le_one_iff_ordPlace_nonneg u hs_ne).mp (hs_fin u)
          omega
    obtain ⟨a, ha⟩ := exists_ringOfIntegers_of_forall_finitePlace_le_one hsx_fin
    refine ⟨a, s, hs_notMem, hvs1, ?_⟩
    simpa [NumberField.RingOfIntegers.coe_eq_algebraMap] using ha.symm

set_option linter.style.haveILetI false in
/-- Given a monic separable `f_v : K[X]` of degree `n ≥ 1` with `v`-integral coefficients and
`v`-unit discriminant, clears prime-to-`v` denominators via `X ↦ s⁻¹ X` (`s ∈ 𝓞 K \ 𝔭_v`) to
produce an explicit monic `P_Z : (𝓞 K)[X]` of degree `n` and `D_int : 𝓞 K` (`D_int ∉ 𝔭_v`) with
`P_Z.map (algebraMap (𝓞 K) K) = affineScalePoly f_v ((s : K)⁻¹) 0` and
`algebraMap (𝓞 K) K D_int = (P_Z.map (algebraMap (𝓞 K) K)).discr`. -/
lemma exists_global_ringOfIntegers_monic_lift_at_place {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {f_v : K[X]} (hmon : f_v.Monic) (hsep : f_v.Separable)
    (hdeg1 : 1 ≤ f_v.natDegree)
    (hcoeff : ∀ i : ℕ, v (f_v.coeff i) ≤ 1) (hdiscr : v f_v.discr = 1) :
    ∃ (s : 𝓞 K) (P_Z : (𝓞 K)[X]) (D_int : 𝓞 K),
      s ∉ v.maximalIdeal.asIdeal ∧
      (algebraMap (𝓞 K) K s) ≠ 0 ∧
      P_Z.Monic ∧
      P_Z.natDegree = f_v.natDegree ∧
      D_int ∉ v.maximalIdeal.asIdeal ∧
      P_Z.map (algebraMap (𝓞 K) K) =
        affineScalePoly f_v ((algebraMap (𝓞 K) K s)⁻¹) 0 ∧
      algebraMap (𝓞 K) K D_int = (P_Z.map (algebraMap (𝓞 K) K)).discr := by
  let n := f_v.natDegree
  have hchoose :
      ∀ i : ℕ, ∃ s_i : 𝓞 K, s_i ∉ v.maximalIdeal.asIdeal ∧ v (s_i : K) = 1 ∧
        ∃ a_i : 𝓞 K, (algebraMap (𝓞 K) K s_i) * f_v.coeff i = algebraMap (𝓞 K) K a_i := by
    intro i
    obtain ⟨a_i, s_i, hs_not, hvs, heq⟩ :=
      exists_ringOfIntegers_mul_eq_of_finitePlace_le_one v (hcoeff i)
    exact ⟨s_i, hs_not, hvs, a_i, heq⟩
  let s_coeff : ℕ → 𝓞 K := fun i => Classical.choose (hchoose i)
  have hs_coeff_spec :
      ∀ i : ℕ, s_coeff i ∉ v.maximalIdeal.asIdeal ∧ v (s_coeff i : K) = 1 ∧
        ∃ a_i : 𝓞 K, (algebraMap (𝓞 K) K (s_coeff i)) * f_v.coeff i = algebraMap (𝓞 K) K a_i :=
    fun i => Classical.choose_spec (hchoose i)
  let s : 𝓞 K := ∏ i ∈ Finset.range n, s_coeff i
  have hs_notMem : s ∉ v.maximalIdeal.asIdeal := by
    dsimp only [s]
    intro hmem
    have hfin : ∀ T : Finset ℕ, (∏ i ∈ T, s_coeff i) ∈ v.maximalIdeal.asIdeal →
        ∃ i ∈ T, s_coeff i ∈ v.maximalIdeal.asIdeal := by
      intro T
      induction T using Finset.cons_induction with
      | empty =>
        intro h1
        exact False.elim (v.maximalIdeal.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1))
      | cons j U hj ih =>
        intro hmul
        rw [Finset.prod_cons] at hmul
        rcases v.maximalIdeal.isPrime.mem_or_mem hmul with h1 | h2
        · exact ⟨j, Finset.mem_cons_self j U, h1⟩
        · obtain ⟨k, hkU, hk⟩ := ih h2
          exact ⟨k, Finset.mem_cons_of_mem hkU, hk⟩
    obtain ⟨i, _, hi⟩ := hfin (Finset.range n) hmem
    exact (hs_coeff_spec i).1 hi
  have hs_ne : algebraMap (𝓞 K) K s ≠ 0 := by
    intro h0
    apply hs_notMem
    have hs0 : s = 0 := (IsFractionRing.injective (𝓞 K) K) (by simpa using h0)
    rw [hs0]
    exact v.maximalIdeal.asIdeal.zero_mem
  have hvs1 : v (algebraMap (𝓞 K) K s) = 1 := by
    rw [← NumberField.RingOfIntegers.coe_eq_algebraMap, ← FinitePlace.norm_embedding_eq]
    exact (FinitePlace.norm_eq_one_iff_notMem K v.maximalIdeal s).mpr hs_notMem
  let g_v : K[X] := affineScalePoly f_v ((algebraMap (𝓞 K) K s)⁻¹) 0
  have hgv_mon : g_v.Monic := affineScalePoly_monic hmon (inv_ne_zero hs_ne) 0
  have hgv_deg : g_v.natDegree = n := affineScalePoly_natDegree f_v (inv_ne_zero hs_ne) 0
  -- Every coefficient `g_v.coeff i` lies in `𝓞 K`
  have hcomp_poly : ∀ (P : K[X]) (c : K) (j : ℕ),
      (P.comp (C c * X)).coeff j = P.coeff j * c ^ j := by
    intro P c j
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, add_mul]
    | monomial m a =>
      rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
      by_cases hmj : m = j
      · subst hmj; simp
      · simp [hmj, Ne.symm hmj]
  have hgv_coeff_eq :
      ∀ i ≤ n, g_v.coeff i = (algebraMap (𝓞 K) K s) ^ (n - i) * f_v.coeff i := by
    intro i hi
    dsimp only [g_v, affineScalePoly]
    rw [Polynomial.C_0, add_zero, Polynomial.coeff_C_mul,
      hcomp_poly f_v ((algebraMap (𝓞 K) K s)⁻¹) i, inv_inv]
    change (algebraMap (𝓞 K) K s) ^ n * (f_v.coeff i * ((algebraMap (𝓞 K) K s)⁻¹) ^ i) =
      (algebraMap (𝓞 K) K s) ^ (n - i) * f_v.coeff i
    have hsplit : (algebraMap (𝓞 K) K s) ^ n =
        (algebraMap (𝓞 K) K s) ^ (n - i) * (algebraMap (𝓞 K) K s) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi]
    rw [hsplit, mul_comm (f_v.coeff i), mul_assoc ((algebraMap (𝓞 K) K s) ^ (n - i)),
      ← mul_assoc ((algebraMap (𝓞 K) K s) ^ i), ← mul_pow, mul_inv_cancel₀ hs_ne, one_pow,
      one_mul]
  have hgv_int : ∀ i < n, ∃ c_i : 𝓞 K, algebraMap (𝓞 K) K c_i = g_v.coeff i := by
    intro i hi
    rw [hgv_coeff_eq i hi.le]
    have hmem_range : i ∈ Finset.range n := Finset.mem_range.mpr hi
    have hs_fact : s = s_coeff i * ∏ j ∈ (Finset.range n).erase i, s_coeff j :=
      (Finset.mul_prod_erase (Finset.range n) s_coeff hmem_range).symm
    obtain ⟨a_i, ha_i⟩ := (hs_coeff_spec i).2.2
    have hpos : 1 ≤ n - i := by omega
    let r_i : 𝓞 K := ∏ j ∈ (Finset.range n).erase i, s_coeff j
    refine ⟨s ^ (n - i - 1) * r_i * a_i, ?_⟩
    have hpow : (algebraMap (𝓞 K) K s) ^ (n - i) =
        (algebraMap (𝓞 K) K s) ^ (n - i - 1) * algebraMap (𝓞 K) K s := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    have hs_map : algebraMap (𝓞 K) K s =
        algebraMap (𝓞 K) K (s_coeff i) * algebraMap (𝓞 K) K r_i := by
      conv_lhs => rw [hs_fact, map_mul]
    rw [map_mul, map_mul, map_pow, ← ha_i, hpow]
    linear_combination (-(algebraMap (𝓞 K) K s) ^ (n - i - 1) * f_v.coeff i) * hs_map
  let c_int : ℕ → 𝓞 K := fun i =>
    if hi : i < n then Classical.choose (hgv_int i hi) else 0
  let P_Z : (𝓞 K)[X] := X ^ n + ∑ i ∈ Finset.range n, C (c_int i) * X ^ i
  have hPZ_deg_sum_lt :
      (∑ i ∈ Finset.range n, C (c_int i) * (X : (𝓞 K)[X]) ^ i).degree <
        ((X : (𝓞 K)[X]) ^ n).degree := by
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le (Finset.range n) _).trans_lt ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i hi =>
      (Polynomial.degree_C_mul_X_pow_le i (c_int i)).trans_lt
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
  have hPZ_mon : P_Z.Monic := (Polynomial.monic_X_pow n).add_of_left hPZ_deg_sum_lt
  have hPZ_deg : P_Z.natDegree = n := by
    dsimp only [P_Z]
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hPZ_deg_sum_lt,
      Polynomial.natDegree_X_pow]
  have hPZ_map : P_Z.map (algebraMap (𝓞 K) K) = g_v := by
    ext i
    rw [Polynomial.coeff_map]
    dsimp only [P_Z]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
    by_cases hin : i < n
    · have hne : i ≠ n := ne_of_lt hin
      simp only [hne, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single i]
      · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte, c_int, hin]
        exact Classical.choose_spec (hgv_int i hin)
      · intro j _ hji
        simp [hji.symm]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr hin))
    · by_cases hieq : i = n
      · subst hieq
        simp only [↓reduceIte, map_add, map_one]
        have hsum0 : (∑ j ∈ Finset.range n, (C (c_int j) * (X : (𝓞 K)[X]) ^ j).coeff n) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjn : j ≠ n := ne_of_lt (Finset.mem_range.mp hj)
          simp [hjn.symm]
        rw [hsum0, map_zero, add_zero]
        have hlc : g_v.coeff n = 1 := by
          have := hgv_mon.leadingCoeff
          rwa [Polynomial.leadingCoeff, hgv_deg] at this
        exact hlc.symm
      · have hgt : n < i := by omega
        simp only [hieq, ↓reduceIte, zero_add]
        have hsum0 : (∑ j ∈ Finset.range n, (C (c_int j) * (X : (𝓞 K)[X]) ^ j).coeff i) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hji : j ≠ i := ne_of_lt ((Finset.mem_range.mp hj).trans hgt)
          simp [hji.symm]
        rw [hsum0, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (hgv_deg.trans_lt hgt)]
  -- `g_v.discr` is integral over `ℤ` (as a signed product of differences of roots of monic `P_Z`)
  have hgv_sep : g_v.Separable := affineScalePoly_separable hmon hsep (inv_ne_zero hs_ne) 0
  have hdiscr_int_Z : IsIntegral ℤ g_v.discr := by
    let G₀ := g_v.SplittingField
    letI : CharZero G₀ := charZero_of_injective_ringHom (algebraMap K G₀).injective
    letI : IsScalarTower ℚ K G₀ := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    letI : FiniteDimensional ℚ G₀ := Module.Finite.trans K G₀
    letI : NumberField G₀ := {}
    letI : IsScalarTower ℤ (𝓞 K) G₀ := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
    have hsp₀ : (g_v.map (algebraMap K G₀)).Splits := Polynomial.SplittingField.splits g_v
    have hprod₀ := prod_root_diffs_eq_sign_mul_discr hgv_mon hgv_sep (by rw [hgv_deg]; exact hdeg1) hsp₀
    dsimp only at hprod₀
    have hPZ_G₀ : P_Z.map (algebraMap (𝓞 K) G₀) = g_v.map (algebraMap K G₀) := by
      have h1 : (P_Z.map (algebraMap (𝓞 K) K)).map (algebraMap K G₀) =
          g_v.map (algebraMap K G₀) :=
        congrArg (Polynomial.map (algebraMap K G₀)) hPZ_map
      rw [Polynomial.map_map] at h1
      exact h1
    have hroot_int : ∀ α ∈ (g_v.map (algebraMap K G₀)).roots.toFinset, IsIntegral ℤ α := by
      intro α hα
      have hev : (g_v.map (algebraMap K G₀)).eval α = 0 :=
        (Polynomial.mem_roots (hgv_mon.map _).ne_zero).mp (Multiset.mem_toFinset.mp hα)
      refine isIntegral_trans _ ⟨P_Z, hPZ_mon, ?_⟩
      rwa [← Polynomial.eval_map, hPZ_G₀]
    have hsign_sq :
        ((-1 : G₀) ^ (g_v.natDegree * (g_v.natDegree - 1) / 2)) *
          ((-1 : G₀) ^ (g_v.natDegree * (g_v.natDegree - 1) / 2)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hmap_eq :
        algebraMap K G₀ g_v.discr =
          (-1 : G₀) ^ (g_v.natDegree * (g_v.natDegree - 1) / 2) *
            ∏ α ∈ (g_v.map (algebraMap K G₀)).roots.toFinset,
              ∏ β ∈ (g_v.map (algebraMap K G₀)).roots.toFinset.erase α, (α - β) := by
      calc
        algebraMap K G₀ g_v.discr
          = (-1 : G₀) ^ (g_v.natDegree * (g_v.natDegree - 1) / 2) *
              ((-1 : G₀) ^ (g_v.natDegree * (g_v.natDegree - 1) / 2) *
                algebraMap K G₀ g_v.discr) := by
              rw [← mul_assoc, hsign_sq, one_mul]
        _ = (-1 : G₀) ^ (g_v.natDegree * (g_v.natDegree - 1) / 2) *
              ∏ α ∈ (g_v.map (algebraMap K G₀)).roots.toFinset,
                ∏ β ∈ (g_v.map (algebraMap K G₀)).roots.toFinset.erase α, (α - β) := by
              rw [← hprod₀]
    refine isIntegral_of_injective_algebraMap (G := G₀) ?_
    rw [hmap_eq]
    refine IsIntegral.mul
      (NumberField.RingOfIntegers.isIntegral_coe ((-1 : 𝓞 G₀) ^ _)) ?_
    exact isIntegral_finset_prod _ _ fun α hα =>
      isIntegral_finset_prod _ _ fun β hβ =>
        (hroot_int α hα).sub (hroot_int β (Finset.mem_of_mem_erase hβ))
  let D_int : 𝓞 K := ⟨g_v.discr, hdiscr_int_Z⟩
  have hD_map : algebraMap (𝓞 K) K D_int = g_v.discr := rfl
  have hv_gv_discr : v g_v.discr = 1 := by
    dsimp only [g_v]
    rw [affineScalePoly_discr hmon hsep hdeg1 (inv_ne_zero hs_ne) 0, inv_inv,
      map_mul, map_pow, hvs1, one_pow, one_mul, hdiscr]
  have hD_notMem : D_int ∉ v.maximalIdeal.asIdeal := by
    rw [← FinitePlace.norm_eq_one_iff_notMem K v.maximalIdeal D_int,
      FinitePlace.norm_embedding_eq, hD_map]
    exact hv_gv_discr
  exact ⟨s, P_Z, D_int, hs_notMem, hs_ne, hPZ_mon, hPZ_deg, hD_notMem, hPZ_map,
    by rw [hPZ_map, hD_map]⟩

set_option linter.style.haveILetI false in
set_option maxHeartbeats 800000 in
/-- **Three-Root Subextension Unramifiedness, Serre Discriminant & Ratio Height Theorem**:
Let `K` be a number field (`[K : ℚ] ≤ d_max`), `f : K[X]` a monic separable polynomial of degree
`n = f.natDegree ≥ 3`, `G` an extension number field over which `f` splits, `S ⊆ S_rad` finite
sets of finite places of `K`, and suppose:
1. (`hlocal_unram`): For every `v ∉ S` with `v (2 : K) = 1`, there exist `a_v ≠ 0` and `b_v : K`
   such that `f_v = affineScalePoly f a_v b_v` satisfies `(∀ i, v (f_v.coeff i) ≤ 1)` and
   `v f_v.discr = 1`;
2. (`hlocal_rad`): For every `v ∉ S_rad`, there exist `a_v ≠ 0` and `b_v : K` such that
   `f_v = affineScalePoly f a_v b_v` satisfies `(∀ i, v (f_v.coeff i) ≤ 1)` and `v f_v.discr = 1`.

Then for every `ε₁ > 0`, with `m_n := n * (n - 1) * (n - 2)` and `C_abc > 0` from
`linear_discriminant_uniform_abc_eps_subexponential (m_n * d_max) hε₁ hε₁`, every triple of
pairwise distinct roots `α₁, α₂, α₃ ∈ (f.map (algebraMap K G)).roots.toFinset` satisfies:
`absoluteLogHeight ((α₁ - α₃) / (α₂ - α₃)) ≤ 2 * C_abc * ((m_n : ℝ) ^ (m_n * (m_n * d_max) ^ 2)) ^ (1 + ε₁) * |(NumberField.discr K : ℝ)| ^ ((m_n : ℝ) * (1 + ε₁)) * (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (((m_n - 1 : ℕ) : ℝ) * (1 + ε₁)) * Real.exp (ε₁ * (Module.finrank ℚ K : ℝ) * siegelLogConductor S_rad)`. -/
theorem three_root_ratio_height_le_of_local_models
    {d_max : ℕ} {ε₁ : ℝ} {C_abc : ℝ} (hC_abc_pos : 0 < C_abc)
    (hε₁ : 0 < ε₁)
    {K G : Type u} [Field K] [NumberField K] [Field G] [NumberField G] [Algebra K G]
    (hdeg_K : Module.finrank ℚ K ≤ d_max)
    {f : K[X]} (hmon : f.Monic) (hsep : f.Separable) (hdeg3 : 3 ≤ f.natDegree)
    (hsp : (f.map (algebraMap K G)).Splits)
    (habc :
      ∀ (L : Type u) [Field L] [NumberField L],
        Module.finrank ℚ L ≤ (f.natDegree * (f.natDegree - 1) * (f.natDegree - 2)) * d_max →
        ∀ x : L, x ≠ 0 → x ≠ 1 →
          (Module.finrank ℚ L : ℝ) * absoluteLogHeight x ≤
            C_abc * |(NumberField.discr L : ℝ)| ^ (1 + ε₁) *
              Real.exp (ε₁ * logarithmicRadical x))
    (S S_rad : Finset (FinitePlace K))
    (hlocal_unram :
      ∀ v : FinitePlace K, v ∉ S → v (2 : K) = 1 →
        ∃ (a_v b_v : K), a_v ≠ 0 ∧
          (∀ i : ℕ, v ((affineScalePoly f a_v b_v).coeff i) ≤ 1) ∧
          v (affineScalePoly f a_v b_v).discr = 1)
    (hlocal_rad :
      ∀ v : FinitePlace K, v ∉ S_rad →
        ∃ (a_v b_v : K), a_v ≠ 0 ∧
          (∀ i : ℕ, v ((affineScalePoly f a_v b_v).coeff i) ≤ 1) ∧
          v (affineScalePoly f a_v b_v).discr = 1)
    {α₁ α₂ α₃ : G}
    (hα₁ : α₁ ∈ (f.map (algebraMap K G)).roots.toFinset)
    (hα₂ : α₂ ∈ (f.map (algebraMap K G)).roots.toFinset)
    (hα₃ : α₃ ∈ (f.map (algebraMap K G)).roots.toFinset)
    (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) :
    let m_n : ℕ := f.natDegree * (f.natDegree - 1) * (f.natDegree - 2)
    absoluteLogHeight ((α₁ - α₃) / (α₂ - α₃)) ≤
      2 * C_abc *
        (((m_n : ℝ) ^ (m_n * (m_n * d_max) ^ 2)) ^ (1 + ε₁)) *
        |(NumberField.discr K : ℝ)| ^ ((m_n : ℝ) * (1 + ε₁)) *
        (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
          (((m_n - 1 : ℕ) : ℝ) * (1 + ε₁)) *
        Real.exp (ε₁ * (Module.finrank ℚ K : ℝ) * siegelLogConductor S_rad) := by
  intro m_n
  let n : ℕ := f.natDegree
  let φ_KG := algebraMap K G
  have hm_n_ge6 : 6 ≤ m_n := by
    dsimp only [m_n]
    calc
      6 = 3 * 2 * 1 := rfl
      _ ≤ f.natDegree * (f.natDegree - 1) * (f.natDegree - 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul hdeg3 (by omega)) (by omega)
  -- 1. Build the 3-step intermediate field tower `K ⊆ E₁ = K(α₁) ⊆ E₂ = E₁(α₂) ⊆ L = E₂(α₃) ⊆ G`
  letI : IsScalarTower ℚ K G := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  letI : FiniteDimensional K G := FiniteDimensional.right ℚ K G
  let S₁ : Set G := ({α₁} : Set G)
  let S₂ : Set G := insert α₂ S₁
  let S₃ : Set G := insert α₃ S₂
  let E₁ : IntermediateField K G := IntermediateField.adjoin K S₁
  let E₂ : IntermediateField K G := IntermediateField.adjoin K S₂
  let L : IntermediateField K G := IntermediateField.adjoin K S₃
  letI : NumberField E₁ := NumberField.of_intermediateField E₁
  letI : NumberField E₂ := NumberField.of_intermediateField E₂
  letI : NumberField L := NumberField.of_intermediateField L
  have hle12 : E₁ ≤ E₂ :=
    IntermediateField.adjoin_le_iff.mpr fun x hx =>
      IntermediateField.subset_adjoin K (insert α₂ S₁) (Set.mem_insert_of_mem α₂ hx)
  have hle23 : E₂ ≤ L :=
    IntermediateField.adjoin_le_iff.mpr fun x hx =>
      IntermediateField.subset_adjoin K (insert α₃ S₂) (Set.mem_insert_of_mem α₃ hx)
  have hle13 : E₁ ≤ L := hle12.trans hle23
  letI : Algebra E₁ E₂ := (IntermediateField.inclusion hle12).toAlgebra
  letI : Algebra E₂ L := (IntermediateField.inclusion hle23).toAlgebra
  letI : Algebra E₁ L := (IntermediateField.inclusion hle13).toAlgebra
  letI : IsScalarTower K E₁ E₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower K E₂ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower K E₁ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower E₁ E₂ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower E₁ E₂ G := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower E₂ L G := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower E₁ L G := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  letI : FiniteDimensional K E₁ := FiniteDimensional.left K E₁ G
  letI : FiniteDimensional E₁ E₂ := FiniteDimensional.left E₁ E₂ G
  letI : FiniteDimensional E₂ L := FiniteDimensional.left E₂ L G
  letI : FiniteDimensional K E₂ := FiniteDimensional.left K E₂ G
  letI : FiniteDimensional K L := FiniteDimensional.left K L G
  let α₁_E₁ : E₁ := ⟨α₁, IntermediateField.mem_adjoin_simple_self K α₁⟩
  let α₂_E₂ : E₂ := ⟨α₂, IntermediateField.subset_adjoin K (insert α₂ S₁) (Set.mem_insert α₂ S₁)⟩
  let α₃_L : L := ⟨α₃, IntermediateField.subset_adjoin K (insert α₃ S₂) (Set.mem_insert α₃ S₂)⟩
  obtain ⟨_, hfin_E₂_step, hadj_step₂⟩ := adjoin_insert_step (K := K) S₁ α₂
  obtain ⟨_, hfin_L_step, hadj_step₃⟩ := adjoin_insert_step (K := K) S₂ α₃
  -- Degree bounds: `[E₁ : K] ≤ n`, `[E₂ : E₁] ≤ n - 1`, `[L : E₂] ≤ n - 2`, so `[L : K] ≤ m_n`
  have hf_ne : f ≠ 0 := hmon.ne_zero
  have hfG_ne : f.map φ_KG ≠ 0 := Polynomial.map_ne_zero hf_ne
  have hα₁_ev : (f.map φ_KG).eval α₁ = 0 :=
    (Polynomial.mem_roots hfG_ne).mp (Multiset.mem_toFinset.mp hα₁)
  have hα₂_ev : (f.map φ_KG).eval α₂ = 0 :=
    (Polynomial.mem_roots hfG_ne).mp (Multiset.mem_toFinset.mp hα₂)
  have hα₃_ev : (f.map φ_KG).eval α₃ = 0 :=
    (Polynomial.mem_roots hfG_ne).mp (Multiset.mem_toFinset.mp hα₃)
  have hdeg_E₁ : Module.finrank K E₁ ≤ n := by
    have haev : Polynomial.aeval α₁ f = 0 := by
      rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α₁)]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K α₁ haev) hf_ne
  let f_E₁ : E₁[X] := f.map (algebraMap K E₁)
  have hfE₁_root : f_E₁.IsRoot α₁_E₁ := by
    change f_E₁.eval α₁_E₁ = 0
    apply (algebraMap E₁ G).injective
    rw [map_zero]
    have hev : algebraMap E₁ G (f_E₁.eval α₁_E₁) = (f_E₁.map (algebraMap E₁ G)).eval α₁ := by
      simpa using (Polynomial.eval_map_apply (algebraMap E₁ G) α₁_E₁ (p := f_E₁)).symm
    have hmap : f_E₁.map (algebraMap E₁ G) = f.map φ_KG := by
      dsimp only [f_E₁, φ_KG]
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq K E₁ G]
    rw [hev, hmap]
    exact hα₁_ev
  obtain ⟨q₁, hq₁_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hfE₁_root
  have hq₁_ne : q₁ ≠ 0 := by
    intro h0
    apply Polynomial.map_ne_zero hf_ne (f := algebraMap K E₁)
    change f_E₁ = 0
    rw [hq₁_eq, h0, mul_zero]
  have hq₁_deg : q₁.natDegree = n - 1 := by
    have h1 := congrArg Polynomial.natDegree hq₁_eq
    have hfE₁_deg : f_E₁.natDegree = n := f.natDegree_map_eq_of_injective (algebraMap K E₁).injective
    rw [hfE₁_deg, Polynomial.natDegree_mul (Polynomial.monic_X_sub_C α₁_E₁).ne_zero hq₁_ne,
      Polynomial.natDegree_X_sub_C] at h1
    omega
  have hq₁_α₂ : Polynomial.aeval α₂ q₁ = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    have hfG_fact : f.map φ_KG = (X - C α₁) * q₁.map (algebraMap E₁ G) := by
      have hmap : f_E₁.map (algebraMap E₁ G) = f.map φ_KG := by
        dsimp only [f_E₁, φ_KG]
        rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq K E₁ G]
      rw [← hmap, hq₁_eq, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C]
      rfl
    have hev2 := hα₂_ev
    rw [hfG_fact, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      mul_eq_zero, sub_eq_zero] at hev2
    exact hev2.resolve_left h12.symm
  let q₁_E₂ : E₂[X] := q₁.map (algebraMap E₁ E₂)
  have hq₁E₂_root : q₁_E₂.IsRoot α₂_E₂ := by
    change q₁_E₂.eval α₂_E₂ = 0
    apply (algebraMap E₂ G).injective
    rw [map_zero]
    have hev : algebraMap E₂ G (q₁_E₂.eval α₂_E₂) = (q₁_E₂.map (algebraMap E₂ G)).eval α₂ := by
      simpa using (Polynomial.eval_map_apply (algebraMap E₂ G) α₂_E₂ (p := q₁_E₂)).symm
    have hmap : q₁_E₂.map (algebraMap E₂ G) = q₁.map (algebraMap E₁ G) := by
      dsimp only [q₁_E₂]
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq E₁ E₂ G]
    rw [hev, hmap, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hq₁_α₂
  have hdeg_E₂ : Module.finrank E₁ E₂ ≤ n - 1 := by
    have haev₂ : Polynomial.aeval α₂_E₂ q₁ = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact hq₁E₂_root
    rw [hfin_E₂_step]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd E₁ α₂_E₂ haev₂) hq₁_ne).trans hq₁_deg.le
  obtain ⟨q₂, hq₂_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hq₁E₂_root
  have hq₂_ne : q₂ ≠ 0 := by
    intro h0
    apply Polynomial.map_ne_zero hq₁_ne (f := algebraMap E₁ E₂)
    change q₁_E₂ = 0
    rw [hq₂_eq, h0, mul_zero]
  have hq₂_deg : q₂.natDegree = n - 2 := by
    have h1 := congrArg Polynomial.natDegree hq₂_eq
    have hq₁E₂_deg : q₁_E₂.natDegree = n - 1 := by
      rw [q₁.natDegree_map_eq_of_injective (algebraMap E₁ E₂).injective, hq₁_deg]
    rw [hq₁E₂_deg, Polynomial.natDegree_mul (Polynomial.monic_X_sub_C α₂_E₂).ne_zero hq₂_ne,
      Polynomial.natDegree_X_sub_C] at h1
    omega
  have hq₂_α₃ : Polynomial.aeval α₃ q₂ = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    have hfG_fact :
        f.map φ_KG = (X - C α₁) * ((X - C α₂) * q₂.map (algebraMap E₂ G)) := by
      have hmap1 : f_E₁.map (algebraMap E₁ G) = f.map φ_KG := by
        dsimp only [f_E₁, φ_KG]
        rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq K E₁ G]
      have hmap2 : q₁_E₂.map (algebraMap E₂ G) = q₁.map (algebraMap E₁ G) := by
        dsimp only [q₁_E₂]
        rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq E₁ E₂ G]
      rw [← hmap1, hq₁_eq, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, ← hmap2, hq₂_eq, Polynomial.map_mul, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.map_C]
      rfl
    have hev3 := hα₃_ev
    rw [hfG_fact, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hev3
    rcases hev3 with h | h | h
    · exact (h13 h.symm).elim
    · exact (h23 h.symm).elim
    · exact h
  have hdeg_L_E₂ : Module.finrank E₂ L ≤ n - 2 := by
    have haev₃ : Polynomial.aeval α₃_L q₂ = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      apply (algebraMap L G).injective
      rw [map_zero]
      have hev :
          algebraMap L G ((q₂.map (algebraMap E₂ L)).eval α₃_L) =
            ((q₂.map (algebraMap E₂ L)).map (algebraMap L G)).eval α₃ := by
        simpa using (Polynomial.eval_map_apply (algebraMap L G) α₃_L
          (p := q₂.map (algebraMap E₂ L))).symm
      rw [hev, Polynomial.map_map, ← IsScalarTower.algebraMap_eq E₂ L G,
        Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hq₂_α₃
    rw [hfin_L_step]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd E₂ α₃_L haev₃) hq₂_ne).trans hq₂_deg.le
  have hm_ge1 : 1 ≤ Module.finrank K L := Module.finrank_pos
  have hm_le_mn : Module.finrank K L ≤ m_n := by
    have hmul : Module.finrank K L =
        Module.finrank K E₁ * Module.finrank E₁ E₂ * Module.finrank E₂ L := by
      rw [← Module.finrank_mul_finrank K E₂ L, ← Module.finrank_mul_finrank K E₁ E₂]
    rw [hmul]
    exact Nat.mul_le_mul (Nat.mul_le_mul hdeg_E₁ hdeg_E₂) hdeg_L_E₂
  have hdeg_L_rat : Module.finrank ℚ L ≤ m_n * d_max := by
    rw [← Module.finrank_mul_finrank ℚ K L, mul_comm]
    exact Nat.mul_le_mul hm_le_mn hdeg_K
  -- 2. Define the 3-root ratio `u_L ∈ L \ {0, 1}` mapping to `u_G = (α₁ - α₃) / (α₂ - α₃)`
  let α₁_L : L := algebraMap E₂ L (algebraMap E₁ E₂ α₁_E₁)
  let α₂_L : L := algebraMap E₂ L α₂_E₂
  have hα₁_L_G : algebraMap L G α₁_L = α₁ := rfl
  have hα₂_L_G : algebraMap L G α₂_L = α₂ := rfl
  have hα₃_L_G : algebraMap L G α₃_L = α₃ := rfl
  let u_L : L := (α₁_L - α₃_L) / (α₂_L - α₃_L)
  have hu_LG : algebraMap L G u_L = (α₁ - α₃) / (α₂ - α₃) := by
    dsimp only [u_L]
    rw [map_div₀, map_sub, map_sub, hα₁_L_G, hα₂_L_G, hα₃_L_G]
  have h13_L : α₁_L - α₃_L ≠ 0 := by
    intro h0
    apply h13
    have := congrArg (algebraMap L G) (sub_eq_zero.mp h0)
    simpa [hα₁_L_G, hα₃_L_G] using this
  have h23_L : α₂_L - α₃_L ≠ 0 := by
    intro h0
    apply h23
    have := congrArg (algebraMap L G) (sub_eq_zero.mp h0)
    simpa [hα₂_L_G, hα₃_L_G] using this
  have h12_L : α₁_L - α₂_L ≠ 0 := by
    intro h0
    apply h12
    have := congrArg (algebraMap L G) (sub_eq_zero.mp h0)
    simpa [hα₁_L_G, hα₂_L_G] using this
  have huL_0 : u_L ≠ 0 := div_ne_zero h13_L h23_L
  have h1_sub_uL : 1 - u_L = (α₂_L - α₁_L) / (α₂_L - α₃_L) := by
    dsimp only [u_L]; field_simp [h23_L]; ring
  have huL_1 : u_L ≠ 1 := by
    intro h1
    have h0 : 1 - u_L = 0 := by rw [h1, sub_self]
    rw [h1_sub_uL] at h0
    exact h12_L (sub_eq_zero.mpr (sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right h23_L)).symm)
  -- 3. Bound `logarithmicRadical u_L ≤ [K : ℚ] * siegelLogConductor S_rad`
  have hrad_uL :
      logarithmicRadical u_L ≤
        (Module.finrank ℚ K : ℝ) * siegelLogConductor S_rad := by
    let S_L : Finset (FinitePlace L) := liftFinitePlaceSet L S_rad
    have hunit_outside :
        ∀ v_L : FinitePlace L, v_L ∉ S_L → v_L u_L = 1 ∧ v_L (1 - u_L) = 1 := by
      intro v_L hvL
      let v : FinitePlace K := restrictFinitePlace K v_L
      have hv_not : v ∉ S_rad := fun h => hvL ((mem_liftFinitePlaceSet_iff S_rad v_L).mpr h)
      obtain ⟨a_v, b_v, ha_v, hfv_coeff, hfv_discr⟩ := hlocal_rad v hv_not
      obtain ⟨s, P_Z, D_int, _, hs_ne, hPZ_mon, hPZ_deg, hD_notMem, hPZ_map, hD_map⟩ :=
        exists_global_ringOfIntegers_monic_lift_at_place v
          (affineScalePoly_monic hmon ha_v b_v)
          (affineScalePoly_separable hmon hsep ha_v b_v)
          (by rw [affineScalePoly_natDegree f ha_v b_v]; omega)
          hfv_coeff hfv_discr
      -- `P_Z.map (algebraMap (𝓞 K) K) = affineScalePoly f (a_v * s⁻¹) b_v`
      let a' : K := a_v * (algebraMap (𝓞 K) K s)⁻¹
      have ha'_ne : a' ≠ 0 := mul_ne_zero ha_v (inv_ne_zero hs_ne)
      have hPZ_K : P_Z.map (algebraMap (𝓞 K) K) = affineScalePoly f a' b_v := by
        rw [hPZ_map, affineScalePoly_comp_mul f (inv_ne_zero hs_ne) ha_v 0 b_v, mul_zero,
          zero_add]
      -- Roots of `P_Z` in `G` are `t(α) = a'⁻¹ * (α - b_v)` for `α ∈ R`
      let R : Finset G := (f.map φ_KG).roots.toFinset
      let g_sc : G → G := fun α => (φ_KG a')⁻¹ * (α - φ_KG b_v)
      have hg_inj : Function.Injective g_sc := by
        intro x y hxy
        have hne : (φ_KG a')⁻¹ ≠ 0 := inv_ne_zero ((map_ne_zero φ_KG).mpr ha'_ne)
        exact sub_left_injective (mul_left_cancel₀ hne hxy)
      have hPZG_prod :
          (P_Z.map (algebraMap (𝓞 K) K)).map φ_KG =
            ∏ α ∈ R, (X - C (g_sc α)) := by
        rw [hPZ_K]
        simpa [g_sc, map_inv₀] using affineScalePoly_map_eq_prod_roots hmon hsep hsp ha'_ne b_v
      -- Every `g_sc α` (`α ∈ R`) is integral over `𝓞 K`, hence lies in `𝓞 G`
      have hg_int_Z : ∀ α ∈ R, IsIntegral ℤ (g_sc α) := by
        intro α hα
        letI : IsScalarTower ℤ (𝓞 K) G :=
          IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
        have hcomp_map : P_Z.map (algebraMap (𝓞 K) G) =
            (P_Z.map (algebraMap (𝓞 K) K)).map φ_KG := by
          rw [Polynomial.map_map]; rfl
        have hev0 : (P_Z.map (algebraMap (𝓞 K) G)).eval (g_sc α) = 0 := by
          rw [hcomp_map, hPZG_prod]
          change Polynomial.evalRingHom (g_sc α) (∏ x ∈ R, (X - C (g_sc x) : G[X])) = 0
          rw [map_prod, Finset.prod_eq_zero_iff]
          exact ⟨α, hα, by change (X - C (g_sc α) : G[X]).eval (g_sc α) = 0; simp⟩
        have hint_OK : IsIntegral (𝓞 K) (g_sc α) :=
          ⟨P_Z, hPZ_mon, by rwa [← Polynomial.eval_map]⟩
        exact isIntegral_trans _ hint_OK
      -- And `∏_{α₁' ≠ α₂'} (g_sc α₁' - g_sc α₂') = (-1)^{...} * algebraMap (𝓞 K) G D_int`
      have hPZ_K_mon : (P_Z.map (algebraMap (𝓞 K) K)).Monic := by
        rw [hPZ_K]; exact affineScalePoly_monic hmon ha'_ne b_v
      have hPZ_K_sep : (P_Z.map (algebraMap (𝓞 K) K)).Separable := by
        rw [hPZ_K]; exact affineScalePoly_separable hmon hsep ha'_ne b_v
      have hPZ_K_deg : (P_Z.map (algebraMap (𝓞 K) K)).natDegree = n := by
        rw [hPZ_K]; exact affineScalePoly_natDegree f ha'_ne b_v
      have hPZ_G_sp : ((P_Z.map (algebraMap (𝓞 K) K)).map φ_KG).Splits := by
        rw [hPZG_prod]; exact splits_finset_prod_X_sub_C R g_sc
      have hPZ_roots :
          ((P_Z.map (algebraMap (𝓞 K) K)).map φ_KG).roots.toFinset = R.image g_sc := by
        ext β
        rw [Multiset.mem_toFinset,
          Polynomial.mem_roots (hPZ_K_mon.map φ_KG).ne_zero, Polynomial.IsRoot, hPZG_prod]
        have hev : (∏ α ∈ R, (X - C (g_sc α) : G[X])).eval β = ∏ α ∈ R, (β - g_sc α) := by
          change Polynomial.evalRingHom β (∏ α ∈ R, (X - C (g_sc α) : G[X])) = _
          rw [map_prod]
          refine Finset.prod_congr rfl fun α _ => by
            change (X - C (g_sc α) : G[X]).eval β = _; simp
        rw [hev, Finset.prod_eq_zero_iff]
        simp only [sub_eq_zero, Finset.mem_image]
        exact ⟨fun ⟨α, hα, hβα⟩ => ⟨α, hα, hβα.symm⟩, fun ⟨α, hα, hβα⟩ => ⟨α, hα, hβα.symm⟩⟩
      have hprod_D := prod_root_diffs_eq_sign_mul_discr
        hPZ_K_mon hPZ_K_sep (by rw [hPZ_K_deg]; omega) hPZ_G_sp
      dsimp only at hprod_D
      rw [hPZ_K_deg, hPZ_roots, ← hD_map] at hprod_D
      -- Thus for any distinct `x, y ∈ R` with `g_sc x - g_sc y` lying in `L` (as `δ_xy : 𝓞 L`),
      -- `δ_xy ∣ algebraMap (𝓞 K) (𝓞 L) D_int` in `𝓞 L`!
      let t₁_L : L := (algebraMap K L a')⁻¹ * (α₁_L - algebraMap K L b_v)
      let t₂_L : L := (algebraMap K L a')⁻¹ * (α₂_L - algebraMap K L b_v)
      let t₃_L : L := (algebraMap K L a')⁻¹ * (α₃_L - algebraMap K L b_v)
      have ht₁_G : algebraMap L G t₁_L = g_sc α₁ := by
        dsimp only [t₁_L, g_sc, φ_KG]
        rw [map_mul, map_inv₀, map_sub, ← IsScalarTower.algebraMap_apply K L G,
          ← IsScalarTower.algebraMap_apply K L G, hα₁_L_G]
      have ht₂_G : algebraMap L G t₂_L = g_sc α₂ := by
        dsimp only [t₂_L, g_sc, φ_KG]
        rw [map_mul, map_inv₀, map_sub, ← IsScalarTower.algebraMap_apply K L G,
          ← IsScalarTower.algebraMap_apply K L G, hα₂_L_G]
      have ht₃_G : algebraMap L G t₃_L = g_sc α₃ := by
        dsimp only [t₃_L, g_sc, φ_KG]
        rw [map_mul, map_inv₀, map_sub, ← IsScalarTower.algebraMap_apply K L G,
          ← IsScalarTower.algebraMap_apply K L G, hα₃_L_G]
      have hint_L_of_G : ∀ z : L, IsIntegral ℤ (algebraMap L G z) → IsIntegral ℤ z :=
        fun _ hz => isIntegral_of_injective_algebraMap (G := G) hz
      -- Show any `τ_a - τ_b` (`a ≠ b` in `{1, 2, 3}`) divides `algebraMap (𝓞 K) (𝓞 L) D_int` in `𝓞 L`,
      -- hence has `v_L (t_a - t_b) = 1`!
      have hvL_diff_eq1 :
          ∀ {x_L y_L : L} {x_G y_G : G},
            x_G ∈ R → y_G ∈ R → x_G ≠ y_G →
            algebraMap L G x_L = g_sc x_G →
            algebraMap L G y_L = g_sc y_G →
            v_L (x_L - y_L) = 1 := by
        intro x_L y_L x_G y_G hxR hyR hxy_ne hx_map hy_map
        let τx_L : 𝓞 L := ⟨x_L, hint_L_of_G x_L (hx_map.symm ▸ hg_int_Z x_G hxR)⟩
        let τy_L : 𝓞 L := ⟨y_L, hint_L_of_G y_L (hy_map.symm ▸ hg_int_Z y_G hyR)⟩
        -- Factor `(g_sc x_G - g_sc y_G)` out of `∏ β₁ ∈ R.image g_sc, ∏ β₂ ∈ ..., (β₁ - β₂)` in `𝓞 G`
        have hdiv_OG :
            ∃ Q_rem : 𝓞 G,
              (algebraMap (𝓞 G) G ⟨g_sc x_G, hg_int_Z x_G hxR⟩ -
                  algebraMap (𝓞 G) G ⟨g_sc y_G, hg_int_Z y_G hyR⟩) *
                algebraMap (𝓞 G) G Q_rem =
              (-1 : G) ^ (n * (n - 1) / 2) * φ_KG (algebraMap (𝓞 K) K D_int) := by
          have hx_im : g_sc x_G ∈ R.image g_sc := Finset.mem_image_of_mem _ hxR
          have hy_er : g_sc y_G ∈ (R.image g_sc).erase (g_sc x_G) :=
            Finset.mem_erase.mpr ⟨fun h => hxy_ne (hg_inj h).symm, Finset.mem_image_of_mem _ hyR⟩
          have hmem_im : ∀ β ∈ R.image g_sc, IsIntegral ℤ β := by
            intro β hβ
            rcases Finset.mem_image.mp hβ with ⟨z, hz, rfl⟩
            exact hg_int_Z z hz
          let rem_val : G :=
            (∏ β₂ ∈ ((R.image g_sc).erase (g_sc x_G)).erase (g_sc y_G), (g_sc x_G - β₂)) *
              ∏ β₁ ∈ (R.image g_sc).erase (g_sc x_G),
                ∏ β₂ ∈ (R.image g_sc).erase β₁, (β₁ - β₂)
          have hint_rem : IsIntegral ℤ rem_val := by
            refine IsIntegral.mul ?_ ?_
            · exact isIntegral_finset_prod _ _ fun β₂ hβ₂ =>
                (hg_int_Z x_G hxR).sub
                  (hmem_im β₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hβ₂)))
            · exact isIntegral_finset_prod _ _ fun β₁ hβ₁ =>
                isIntegral_finset_prod _ _ fun β₂ hβ₂ =>
                  (hmem_im β₁ (Finset.mem_of_mem_erase hβ₁)).sub
                    (hmem_im β₂ (Finset.mem_of_mem_erase hβ₂))
          refine ⟨⟨rem_val, hint_rem⟩, ?_⟩
          change (g_sc x_G - g_sc y_G) * rem_val =
            (-1 : G) ^ (n * (n - 1) / 2) * φ_KG (algebraMap (𝓞 K) K D_int)
          rw [← hprod_D]
          conv_rhs => rw [← Finset.mul_prod_erase (R.image g_sc) _ hx_im]
          conv_rhs =>
            arg 1
            rw [← Finset.mul_prod_erase ((R.image g_sc).erase (g_sc x_G)) _ hy_er]
          dsimp only [rem_val]
          ring
        obtain ⟨Q_rem, hQ_rem⟩ := hdiv_OG
        have hQ_rem' :
            (g_sc x_G - g_sc y_G) * algebraMap (𝓞 G) G Q_rem =
              (-1 : G) ^ (n * (n - 1) / 2) * algebraMap K G (algebraMap (𝓞 K) K D_int) :=
          hQ_rem
        have hdiff_ne_L : x_L - y_L ≠ 0 := by
          intro h0
          apply hxy_ne
          apply hg_inj
          rw [← hx_map, ← hy_map, sub_eq_zero.mp h0]
        let q_L : L :=
          ((-1 : L) ^ (n * (n - 1) / 2) * algebraMap K L (algebraMap (𝓞 K) K D_int)) /
            (x_L - y_L)
        have hqL_map : algebraMap L G q_L = algebraMap (𝓞 G) G Q_rem := by
          dsimp only [q_L]
          rw [map_div₀, map_mul, map_pow, map_neg, map_one,
            ← IsScalarTower.algebraMap_apply K L G, map_sub, hx_map, hy_map]
          have hne_G : g_sc x_G - g_sc y_G ≠ 0 :=
            sub_ne_zero.mpr fun h => hxy_ne (hg_inj h)
          rw [div_eq_iff hne_G, ← hQ_rem']
          ring
        have hqL_int : IsIntegral ℤ q_L :=
          hint_L_of_G q_L (hqL_map.symm ▸ NumberField.RingOfIntegers.isIntegral_coe Q_rem)
        let Q_L : 𝓞 L := ⟨q_L, hqL_int⟩
        have hmul_L :
            (x_L - y_L) * (Q_L : L) =
              (-1 : L) ^ (n * (n - 1) / 2) * algebraMap K L (algebraMap (𝓞 K) K D_int) := by
          change (x_L - y_L) * q_L = _
          dsimp only [q_L]
          exact mul_div_cancel₀ _ hdiff_ne_L
        have hvL_le1_1 : v_L (x_L - y_L) ≤ 1 := by
          have hcoe : x_L - y_L = (((τx_L - τy_L : 𝓞 L) : L)) := rfl
          rw [hcoe, NumberField.RingOfIntegers.coe_eq_algebraMap, ← FinitePlace.norm_embedding_eq]
          exact FinitePlace.norm_le_one L v_L.maximalIdeal (τx_L - τy_L)
        have hvL_le1_2 : v_L (Q_L : L) ≤ 1 := by
          rw [NumberField.RingOfIntegers.coe_eq_algebraMap, ← FinitePlace.norm_embedding_eq]
          exact FinitePlace.norm_le_one L v_L.maximalIdeal Q_L
        have hvL_D1 : v_L (algebraMap K L (algebraMap (𝓞 K) K D_int)) = 1 := by
          have hvD : v (algebraMap (𝓞 K) K D_int) = 1 := by
            rw [← FinitePlace.norm_embedding_eq]
            exact (FinitePlace.norm_eq_one_iff_notMem K v.maximalIdeal D_int).mpr hD_notMem
          exact (finitePlace_algebraMap_eq_one_iff v_L (algebraMap (𝓞 K) K D_int)).mpr hvD
        have hprod1 : v_L (x_L - y_L) * v_L (Q_L : L) = 1 := by
          rw [← map_mul, hmul_L, map_mul, map_pow, map_neg_eq_map, map_one, one_pow, one_mul,
            hvL_D1]
        have hpos2 : 0 < v_L (Q_L : L) := FinitePlace.pos_iff.mpr fun h0 => by
          rw [h0, map_zero, mul_zero] at hprod1; norm_num at hprod1
        nlinarith
      have ht_ratio1 : u_L = (t₁_L - t₃_L) / (t₂_L - t₃_L) := by
        dsimp only [u_L, t₁_L, t₂_L, t₃_L]
        have hne : (algebraMap K L a')⁻¹ ≠ 0 :=
          inv_ne_zero ((map_ne_zero (algebraMap K L)).mpr ha'_ne)
        rw [← mul_sub, ← mul_sub, mul_div_mul_left _ _ hne]
        congr 1 <;> ring
      have ht_ratio2 : 1 - u_L = (t₂_L - t₁_L) / (t₂_L - t₃_L) := by
        rw [h1_sub_uL]
        dsimp only [t₁_L, t₂_L, t₃_L]
        have hne : (algebraMap K L a')⁻¹ ≠ 0 :=
          inv_ne_zero ((map_ne_zero (algebraMap K L)).mpr ha'_ne)
        rw [← mul_sub, ← mul_sub, mul_div_mul_left _ _ hne]
        congr 1 <;> ring
      have hv13 := hvL_diff_eq1 hα₁ hα₃ h13 ht₁_G ht₃_G
      have hv23 := hvL_diff_eq1 hα₂ hα₃ h23 ht₂_G ht₃_G
      have hv21 := hvL_diff_eq1 hα₂ hα₁ h12.symm ht₂_G ht₁_G
      refine ⟨?_, ?_⟩
      · rw [ht_ratio1, map_div₀, hv13, hv23, div_one]
      · rw [ht_ratio2, map_div₀, hv21, hv23, div_one]
    have hux : IsSUnit S_L u_L := ⟨huL_0, fun v_L hv_L => (hunit_outside v_L hv_L).1⟩
    have hu1x : IsSUnit S_L (1 - u_L) :=
      ⟨sub_ne_zero.mpr huL_1.symm, fun v_L hv_L => (hunit_outside v_L hv_L).2⟩
    exact (logarithmicRadical_le_siegelLogConductor huL_0 huL_1 hux hu1x).trans
      (siegelLogConductor_liftFinitePlaceSet_le L S_rad)
  -- 4. Prove unramifiedness of `L / K` outside `S` at all primes `𝔓` with `char(𝔓) > [L : K]`
  let S_spec : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
    S.image FinitePlace.equivHeightOneSpectrum
  have hunram :
      ∀ 𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
        𝔓.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 L) →
        Module.finrank K L < TruthMines.Core.NumberTheory.heightOneCharPrime 𝔓 →
        ∃ v_sp ∈ S_spec,
          v_sp.asIdeal = Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) 𝔓.asIdeal := by
    intro 𝔓 hdvd hlt_p
    by_cases hm1 : Module.finrank K L = 1
    · exfalso
      have hadj1 : Algebra.adjoin K ({algebraMap (𝓞 L) L (1 : 𝓞 L)} : Set L) = ⊤ := by
        apply Subalgebra.toSubmodule_injective
        apply Submodule.eq_top_of_finrank_eq
        rw [hm1]
        have hbot : Algebra.adjoin K ({algebraMap (𝓞 L) L (1 : 𝓞 L)} : Set L) = ⊥ := by
          rw [eq_bot_iff, Algebra.adjoin_le_iff]
          intro x hx
          rw [Set.mem_singleton_iff.mp hx, map_one]
          exact Subalgebra.one_mem ⊥
        rw [hbot]
        exact (LinearEquiv.finrank_eq (Algebra.botEquiv K L).toLinearEquiv).trans
          (Module.finrank_self K)
      let P1 : (𝓞 K)[X] := X - 1
      have h1_mem := aeval_derivative_mem_differentIdeal_of_monic_root K L (1 : 𝓞 L)
        hadj1 P1 (Polynomial.monic_X_sub_C 1) (by simp [P1])
      have hderiv1 : Polynomial.derivative P1 = 1 := by simp [P1]
      rw [hderiv1, map_one] at h1_mem
      exact 𝔓.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr ((Ideal.dvd_iff_le.mp hdvd) h1_mem))
    · have hm_ge2 : 2 ≤ Module.finrank K L := by omega
      have hp_gt2 : 2 < TruthMines.Core.NumberTheory.heightOneCharPrime 𝔓 := lt_of_le_of_lt hm_ge2 hlt_p
      obtain ⟨hp_prime, hp_mem_𝔓, _⟩ := TruthMines.Core.NumberTheory.heightOneCharPrime_spec 𝔓
      let v_sp : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
        ⟨Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) 𝔓.asIdeal,
          Ideal.comap_isPrime (algebraMap (𝓞 K) (𝓞 L)) 𝔓.asIdeal,
          Ideal.under_ne_bot (𝓞 K) 𝔓.ne_bot⟩
      let v : FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm v_sp
      have hv_sp_eq : FinitePlace.equivHeightOneSpectrum v = v_sp :=
        FinitePlace.equivHeightOneSpectrum.apply_symm_apply v_sp
      refine ⟨v_sp, ?_, rfl⟩
      rw [← hv_sp_eq]
      refine Finset.mem_image_of_mem _ ?_
      by_contra hv_notS
      have h2_notMem : (2 : 𝓞 K) ∉ v_sp.asIdeal := by
        intro h2_in
        have hp_in : ((TruthMines.Core.NumberTheory.heightOneCharPrime 𝔓 : ℕ) : 𝓞 K) ∈ v_sp.asIdeal := by
          change algebraMap (𝓞 K) (𝓞 L) _ ∈ 𝔓.asIdeal
          simpa using hp_mem_𝔓
        have hq2 := TruthMines.Core.NumberTheory.heightOneCharPrime_eq_of_mem v_sp Nat.prime_two h2_in
        have hqp := TruthMines.Core.NumberTheory.heightOneCharPrime_eq_of_mem v_sp hp_prime hp_in
        omega
      have hv2 : v (2 : K) = 1 := by
        have hcoe : (2 : K) = algebraMap (𝓞 K) K (2 : 𝓞 K) := by norm_cast
        have hvm : v.maximalIdeal = v_sp := hv_sp_eq
        rw [hcoe, ← FinitePlace.norm_embedding_eq, hvm]
        exact (FinitePlace.norm_eq_one_iff_notMem K v_sp (2 : 𝓞 K)).mpr h2_notMem
      obtain ⟨a_v, b_v, ha_v, hfv_coeff, hfv_discr⟩ := hlocal_unram v hv_notS hv2
      obtain ⟨s, P_Z, D_int, _, hs_ne, hPZ_mon, hPZ_deg, hD_notMem_v, hPZ_map, hD_map⟩ :=
        exists_global_ringOfIntegers_monic_lift_at_place v
          (affineScalePoly_monic hmon ha_v b_v)
          (affineScalePoly_separable hmon hsep ha_v b_v)
          (by rw [affineScalePoly_natDegree f ha_v b_v]; omega)
          hfv_coeff hfv_discr
      have hD_notMem : D_int ∉ v_sp.asIdeal := by
        have hvm : v.maximalIdeal = v_sp := hv_sp_eq
        rwa [← hvm]
      let a' : K := a_v * (algebraMap (𝓞 K) K s)⁻¹
      have ha'_ne : a' ≠ 0 := mul_ne_zero ha_v (inv_ne_zero hs_ne)
      have hPZ_K : P_Z.map (algebraMap (𝓞 K) K) = affineScalePoly f a' b_v := by
        rw [hPZ_map, affineScalePoly_comp_mul f (inv_ne_zero hs_ne) ha_v 0 b_v, mul_zero,
          zero_add]
      let R : Finset G := (f.map φ_KG).roots.toFinset
      let g_sc : G → G := fun α => (φ_KG a')⁻¹ * (α - φ_KG b_v)
      have hg_inj : Function.Injective g_sc := by
        intro x y hxy
        have hne : (φ_KG a')⁻¹ ≠ 0 := inv_ne_zero ((map_ne_zero φ_KG).mpr ha'_ne)
        exact sub_left_injective (mul_left_cancel₀ hne hxy)
      have hPZG_prod :
          (P_Z.map (algebraMap (𝓞 K) K)).map φ_KG =
            ∏ α ∈ R, (X - C (g_sc α)) := by
        rw [hPZ_K]
        simpa [g_sc, map_inv₀] using affineScalePoly_map_eq_prod_roots hmon hsep hsp ha'_ne b_v
      have hg_int_Z : ∀ α ∈ R, IsIntegral ℤ (g_sc α) := by
        intro α hα
        have _ : IsScalarTower ℤ (𝓞 K) G :=
          IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
        have hcomp_map : P_Z.map (algebraMap (𝓞 K) G) =
            (P_Z.map (algebraMap (𝓞 K) K)).map φ_KG := by
          rw [Polynomial.map_map]; rfl
        have hev0 : (P_Z.map (algebraMap (𝓞 K) G)).eval (g_sc α) = 0 := by
          rw [hcomp_map, hPZG_prod]
          change Polynomial.evalRingHom (g_sc α) (∏ x ∈ R, (X - C (g_sc x) : G[X])) = 0
          rw [map_prod, Finset.prod_eq_zero_iff]
          exact ⟨α, hα, by change (X - C (g_sc α) : G[X]).eval (g_sc α) = 0; simp⟩
        exact isIntegral_trans _ ⟨P_Z, hPZ_mon, by rwa [← Polynomial.eval_map]⟩
      -- Construct `τ₁ ∈ 𝓞 E₁`, `τ₂ ∈ 𝓞 E₂`, `τ₃ ∈ 𝓞 L`
      let t₁_E₁ : E₁ := (algebraMap K E₁ a')⁻¹ * (α₁_E₁ - algebraMap K E₁ b_v)
      let t₂_E₂ : E₂ := (algebraMap K E₂ a')⁻¹ * (α₂_E₂ - algebraMap K E₂ b_v)
      let t₃_L : L := (algebraMap K L a')⁻¹ * (α₃_L - algebraMap K L b_v)
      have ht₁_G : algebraMap E₁ G t₁_E₁ = g_sc α₁ := by
        dsimp only [t₁_E₁, g_sc, φ_KG]
        rw [map_mul, map_inv₀, map_sub, ← IsScalarTower.algebraMap_apply K E₁ G,
          ← IsScalarTower.algebraMap_apply K E₁ G]
        rfl
      have ht₂_G : algebraMap E₂ G t₂_E₂ = g_sc α₂ := by
        dsimp only [t₂_E₂, g_sc, φ_KG]
        rw [map_mul, map_inv₀, map_sub, ← IsScalarTower.algebraMap_apply K E₂ G,
          ← IsScalarTower.algebraMap_apply K E₂ G]
        rfl
      have ht₃_G : algebraMap L G t₃_L = g_sc α₃ := by
        dsimp only [t₃_L, g_sc, φ_KG]
        rw [map_mul, map_inv₀, map_sub, ← IsScalarTower.algebraMap_apply K L G,
          ← IsScalarTower.algebraMap_apply K L G]
        rfl
      let τ₁_E₁ : 𝓞 E₁ :=
        ⟨t₁_E₁, isIntegral_of_injective_algebraMap (G := G) (ht₁_G.symm ▸ hg_int_Z α₁ hα₁)⟩
      let τ₂_E₂ : 𝓞 E₂ :=
        ⟨t₂_E₂, isIntegral_of_injective_algebraMap (G := G) (ht₂_G.symm ▸ hg_int_Z α₂ hα₂)⟩
      let τ₃_L : 𝓞 L :=
        ⟨t₃_L, isIntegral_of_injective_algebraMap (G := G) (ht₃_G.symm ▸ hg_int_Z α₃ hα₃)⟩
      -- Generator identities `adjoin K {t₁_E₁} = ⊤`, `adjoin E₁ {t₂_E₂} = ⊤`, `adjoin E₂ {t₃_L} = ⊤`
      have hadj₁ : Algebra.adjoin K ({algebraMap (𝓞 E₁) E₁ τ₁_E₁} : Set E₁) = ⊤ :=
        adjoin_simple_affine_eq_top (F₀ := K) α₁ ha'_ne
      have hadj₂ : Algebra.adjoin E₁ ({algebraMap (𝓞 E₂) E₂ τ₂_E₂} : Set E₂) = ⊤ := by
        have ha'_E₁ : algebraMap K E₁ a' ≠ 0 := (_root_.map_ne_zero (algebraMap K E₁)).mpr ha'_ne
        have heq_t₂ :
            t₂_E₂ =
              (algebraMap E₁ E₂ (algebraMap K E₁ a'))⁻¹ *
                (α₂_E₂ - algebraMap E₁ E₂ (algebraMap K E₁ b_v)) := by
          dsimp only [t₂_E₂]
          simp only [IsScalarTower.algebraMap_apply K E₁ E₂]
        change Algebra.adjoin E₁ ({t₂_E₂} : Set E₂) = ⊤
        rw [heq_t₂]
        exact hadj_step₂ ha'_E₁
      have hadj₃ : Algebra.adjoin E₂ ({algebraMap (𝓞 L) L τ₃_L} : Set L) = ⊤ := by
        have ha'_E₂ : algebraMap K E₂ a' ≠ 0 := (_root_.map_ne_zero (algebraMap K E₂)).mpr ha'_ne
        have heq_t₃ :
            t₃_L =
              (algebraMap E₂ L (algebraMap K E₂ a'))⁻¹ *
                (α₃_L - algebraMap E₂ L (algebraMap K E₂ b_v)) := by
          dsimp only [t₃_L]
          simp only [IsScalarTower.algebraMap_apply K E₂ L]
        change Algebra.adjoin E₂ ({t₃_L} : Set L) = ⊤
        rw [heq_t₃]
        exact hadj_step₃ ha'_E₂
      -- Evaluate `P_Z` at `τ₁_E₁`, factor `P_Z = (X - C τ₁) * Q₁` in `(𝓞 E₁)[X]`, and
      -- `Q₁ = (X - C τ₂) * Q₂` in `(𝓞 E₂)[X]`
      have hPZ_eval_G : ∀ α ∈ R, (P_Z.map (algebraMap (𝓞 K) G)).eval (g_sc α) = 0 := by
        intro α hα
        have hcomp_map : P_Z.map (algebraMap (𝓞 K) G) =
            (P_Z.map (algebraMap (𝓞 K) K)).map φ_KG := by
          rw [Polynomial.map_map]; rfl
        rw [hcomp_map, hPZG_prod]
        change Polynomial.evalRingHom (g_sc α) (∏ x ∈ R, (X - C (g_sc x) : G[X])) = 0
        rw [map_prod, Finset.prod_eq_zero_iff]
        exact ⟨α, hα, by change (X - C (g_sc α) : G[X]).eval (g_sc α) = 0; simp⟩
      -- Ring hom embeddings `𝓞 E₁ →+* G`, `𝓞 E₂ →+* G`, `𝓞 L →+* G`
      let ψ₁ : 𝓞 E₁ →+* G := (algebraMap E₁ G).comp (algebraMap (𝓞 E₁) E₁)
      let ψ₂ : 𝓞 E₂ →+* G := (algebraMap E₂ G).comp (algebraMap (𝓞 E₂) E₂)
      let ψ₃ : 𝓞 L →+* G := (algebraMap L G).comp (algebraMap (𝓞 L) L)
      have hψ₁_inj : Function.Injective ψ₁ :=
        (algebraMap E₁ G).injective.comp (IsFractionRing.injective (𝓞 E₁) E₁)
      have hψ₂_inj : Function.Injective ψ₂ :=
        (algebraMap E₂ G).injective.comp (IsFractionRing.injective (𝓞 E₂) E₂)
      have hψ₃_inj : Function.Injective ψ₃ :=
        (algebraMap L G).injective.comp (IsFractionRing.injective (𝓞 L) L)
      have hψ₁_K : ψ₁.comp (algebraMap (𝓞 K) (𝓞 E₁)) = algebraMap (𝓞 K) G := by
        ext x
        exact IsScalarTower.algebraMap_apply K E₁ G ((x : 𝓞 K) : K)
      have hψ₂_E₁ : ψ₂.comp (algebraMap (𝓞 E₁) (𝓞 E₂)) = ψ₁ := by
        ext x
        exact IsScalarTower.algebraMap_apply E₁ E₂ G ((x : 𝓞 E₁) : E₁)
      have hψ₃_E₂ : ψ₃.comp (algebraMap (𝓞 E₂) (𝓞 L)) = ψ₂ := by
        ext x
        exact IsScalarTower.algebraMap_apply E₂ L G ((x : 𝓞 E₂) : E₂)
      have hψ₃_E₁ : ψ₃.comp (algebraMap (𝓞 E₁) (𝓞 L)) = ψ₁ := by
        ext x
        exact IsScalarTower.algebraMap_apply E₁ L G ((x : 𝓞 E₁) : E₁)
      have hψ₃_K : ψ₃.comp (algebraMap (𝓞 K) (𝓞 L)) = algebraMap (𝓞 K) G := by
        ext x
        exact IsScalarTower.algebraMap_apply K L G ((x : 𝓞 K) : K)
      have hψ₁_τ₁ : ψ₁ τ₁_E₁ = g_sc α₁ := ht₁_G
      have hψ₂_τ₂ : ψ₂ τ₂_E₂ = g_sc α₂ := ht₂_G
      have hψ₃_τ₃ : ψ₃ τ₃_L = g_sc α₃ := ht₃_G
      have hψ₁_aeval :
          ∀ P : (𝓞 K)[X], ψ₁ (Polynomial.aeval τ₁_E₁ P) =
            (P.map (algebraMap (𝓞 K) G)).eval (g_sc α₁) := by
        intro P
        rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hψ₁_K, hψ₁_τ₁, Polynomial.eval_map]
      have hτ₁_eval : Polynomial.aeval τ₁_E₁ P_Z = 0 := by
        apply hψ₁_inj
        rw [map_zero, hψ₁_aeval]
        exact hPZ_eval_G α₁ hα₁
      have hdiff₁_mem :
          Polynomial.aeval τ₁_E₁ (Polynomial.derivative P_Z) ∈ differentIdeal (𝓞 K) (𝓞 E₁) :=
        aeval_derivative_mem_differentIdeal_of_monic_root K E₁ τ₁_E₁ hadj₁ P_Z hPZ_mon hτ₁_eval
      -- Factor `P_Z.map (algebraMap (𝓞 K) (𝓞 E₁)) = (X - C τ₁_E₁) * Q₁` in `(𝓞 E₁)[X]`
      let P_OE₁ : (𝓞 E₁)[X] := P_Z.map (algebraMap (𝓞 K) (𝓞 E₁))
      have hP_OE₁_mon : P_OE₁.Monic := hPZ_mon.map _
      have hP_OE₁_root : P_OE₁.IsRoot τ₁_E₁ := by
        change P_OE₁.eval τ₁_E₁ = 0
        rw [Polynomial.eval_map, ← Polynomial.aeval_def]
        exact hτ₁_eval
      obtain ⟨Q₁, hQ₁_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hP_OE₁_root
      have hQ₁_mon : Q₁.Monic := by
        have hlc := congrArg Polynomial.leadingCoeff hQ₁_eq
        rw [hP_OE₁_mon.leadingCoeff, Polynomial.leadingCoeff_mul,
          (Polynomial.monic_X_sub_C τ₁_E₁).leadingCoeff, one_mul] at hlc
        exact hlc.symm
      have hP_OE₁_G : P_OE₁.map ψ₁ = P_Z.map (algebraMap (𝓞 K) G) := by
        dsimp only [P_OE₁]
        rw [Polynomial.map_map, hψ₁_K]
      have hQ₁_G_fact :
          P_Z.map (algebraMap (𝓞 K) G) = (X - C (g_sc α₁)) * Q₁.map ψ₁ := by
        rw [← hP_OE₁_G, hQ₁_eq, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
          Polynomial.map_C, hψ₁_τ₁]
      have hψ₂_aeval :
          ∀ P : (𝓞 E₁)[X], ψ₂ (Polynomial.aeval τ₂_E₂ P) =
            (P.map ψ₁).eval (g_sc α₂) := by
        intro P
        rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hψ₂_E₁, hψ₂_τ₂, Polynomial.eval_map]
      have hQ₁_eval_α₂ : (Q₁.map ψ₁).eval (g_sc α₂) = 0 := by
        have hev := hPZ_eval_G α₂ hα₂
        rw [hQ₁_G_fact, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hev
        exact hev.resolve_left fun h => h12 (hg_inj h.symm)
      have hτ₂_eval : Polynomial.aeval τ₂_E₂ Q₁ = 0 := by
        apply hψ₂_inj
        rw [map_zero, hψ₂_aeval]
        exact hQ₁_eval_α₂
      have hdiff₂_mem :
          Polynomial.aeval τ₂_E₂ (Polynomial.derivative Q₁) ∈ differentIdeal (𝓞 E₁) (𝓞 E₂) :=
        aeval_derivative_mem_differentIdeal_of_monic_root E₁ E₂ τ₂_E₂ hadj₂ Q₁ hQ₁_mon hτ₂_eval
      -- Factor `Q₁.map (algebraMap (𝓞 E₁) (𝓞 E₂)) = (X - C τ₂_E₂) * Q₂` in `(𝓞 E₂)[X]`
      let Q₁_OE₂ : (𝓞 E₂)[X] := Q₁.map (algebraMap (𝓞 E₁) (𝓞 E₂))
      have hQ₁_OE₂_mon : Q₁_OE₂.Monic := hQ₁_mon.map _
      have hQ₁_OE₂_root : Q₁_OE₂.IsRoot τ₂_E₂ := by
        change Q₁_OE₂.eval τ₂_E₂ = 0
        rw [Polynomial.eval_map, ← Polynomial.aeval_def]
        exact hτ₂_eval
      obtain ⟨Q₂, hQ₂_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hQ₁_OE₂_root
      have hQ₂_mon : Q₂.Monic := by
        have hlc := congrArg Polynomial.leadingCoeff hQ₂_eq
        rw [hQ₁_OE₂_mon.leadingCoeff, Polynomial.leadingCoeff_mul,
          (Polynomial.monic_X_sub_C τ₂_E₂).leadingCoeff, one_mul] at hlc
        exact hlc.symm
      have hQ₁_OE₂_G : Q₁_OE₂.map ψ₂ = Q₁.map ψ₁ := by
        dsimp only [Q₁_OE₂]
        rw [Polynomial.map_map, hψ₂_E₁]
      have hQ₂_G_fact :
          Q₁.map ψ₁ = (X - C (g_sc α₂)) * Q₂.map ψ₂ := by
        rw [← hQ₁_OE₂_G, hQ₂_eq, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
          Polynomial.map_C, hψ₂_τ₂]
      have hψ₃_aeval :
          ∀ P : (𝓞 E₂)[X], ψ₃ (Polynomial.aeval τ₃_L P) =
            (P.map ψ₂).eval (g_sc α₃) := by
        intro P
        rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hψ₃_E₂, hψ₃_τ₃, Polynomial.eval_map]
      have hQ₂_eval_α₃ : (Q₂.map ψ₂).eval (g_sc α₃) = 0 := by
        have hev := hPZ_eval_G α₃ hα₃
        rw [hQ₁_G_fact, hQ₂_G_fact, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hev
        rcases hev with h | h | h
        · exact (h13 (hg_inj h.symm)).elim
        · exact (h23 (hg_inj h.symm)).elim
        · exact h
      have hτ₃_eval : Polynomial.aeval τ₃_L Q₂ = 0 := by
        apply hψ₃_inj
        rw [map_zero, hψ₃_aeval]
        exact hQ₂_eval_α₃
      have hdiff₃_mem :
          Polynomial.aeval τ₃_L (Polynomial.derivative Q₂) ∈ differentIdeal (𝓞 E₂) (𝓞 L) :=
        aeval_derivative_mem_differentIdeal_of_monic_root E₂ L τ₃_L hadj₃ Q₂ hQ₂_mon hτ₃_eval
      -- Combine in `differentIdeal (𝓞 K) (𝓞 L)` via the 2-step tower
      have hst_KE₁E₂ : IsScalarTower (𝓞 K) (𝓞 E₁) (𝓞 E₂) :=
        IsScalarTower.of_algebraMap_eq fun x => by
          apply IsFractionRing.injective (𝓞 E₂) E₂
          exact IsScalarTower.algebraMap_apply K E₁ E₂ ((x : 𝓞 K) : K)
      have hst_KE₂L : IsScalarTower (𝓞 K) (𝓞 E₂) (𝓞 L) :=
        IsScalarTower.of_algebraMap_eq fun x => by
          apply IsFractionRing.injective (𝓞 L) L
          exact IsScalarTower.algebraMap_apply K E₂ L ((x : 𝓞 K) : K)
      have hst_E₁E₂L : IsScalarTower (𝓞 E₁) (𝓞 E₂) (𝓞 L) :=
        IsScalarTower.of_algebraMap_eq fun x => by
          apply IsFractionRing.injective (𝓞 L) L
          exact IsScalarTower.algebraMap_apply E₁ E₂ L ((x : 𝓞 E₁) : E₁)
      let d₁ : 𝓞 L :=
        algebraMap (𝓞 E₁) (𝓞 L) (Polynomial.aeval τ₁_E₁ (Polynomial.derivative P_Z))
      let d₂ : 𝓞 L :=
        algebraMap (𝓞 E₂) (𝓞 L) (Polynomial.aeval τ₂_E₂ (Polynomial.derivative Q₁))
      let d₃ : 𝓞 L := Polynomial.aeval τ₃_L (Polynomial.derivative Q₂)
      have hd_prod_mem : d₃ * (d₂ * d₁) ∈ differentIdeal (𝓞 K) (𝓞 L) := by
        have hd₁_E₂ :
            algebraMap (𝓞 E₁) (𝓞 E₂) (Polynomial.aeval τ₁_E₁ (Polynomial.derivative P_Z)) ∈
              (differentIdeal (𝓞 K) (𝓞 E₁)).map (algebraMap (𝓞 E₁) (𝓞 E₂)) :=
          Ideal.mem_map_of_mem _ hdiff₁_mem
        have hd₂₁_E₂ :
            Polynomial.aeval τ₂_E₂ (Polynomial.derivative Q₁) *
                algebraMap (𝓞 E₁) (𝓞 E₂) (Polynomial.aeval τ₁_E₁ (Polynomial.derivative P_Z)) ∈
              differentIdeal (𝓞 K) (𝓞 E₂) := by
          rw [differentIdeal_tower_eq K E₁ E₂]
          exact Ideal.mul_mem_mul hdiff₂_mem hd₁_E₂
        have hd₂₁_L :
            d₂ * d₁ ∈ (differentIdeal (𝓞 K) (𝓞 E₂)).map (algebraMap (𝓞 E₂) (𝓞 L)) := by
          have heq :
              algebraMap (𝓞 E₂) (𝓞 L)
                (Polynomial.aeval τ₂_E₂ (Polynomial.derivative Q₁) *
                  algebraMap (𝓞 E₁) (𝓞 E₂)
                    (Polynomial.aeval τ₁_E₁ (Polynomial.derivative P_Z))) =
                d₂ * d₁ := by
            rw [map_mul]
            dsimp only [d₁, d₂]
            rw [← IsScalarTower.algebraMap_apply (𝓞 E₁) (𝓞 E₂) (𝓞 L)]
          rw [← heq]
          exact Ideal.mem_map_of_mem _ hd₂₁_E₂
        rw [differentIdeal_tower_eq K E₂ L]
        exact Ideal.mul_mem_mul hdiff₃_mem hd₂₁_L
      -- Relate `ψ₃ d₁, ψ₃ d₂, ψ₃ d₃` to `(P_Z.map (algebraMap (𝓞 K) G)).derivative.eval (g_sc α_j)`
      have hderiv_rel₁ :
          (P_Z.map (algebraMap (𝓞 K) G)).derivative.eval (g_sc α₁) = ψ₃ d₁ := by
        dsimp only [d₁]
        have h1 : ψ₃ (algebraMap (𝓞 E₁) (𝓞 L) (Polynomial.aeval τ₁_E₁ P_Z.derivative)) =
            ψ₁ (Polynomial.aeval τ₁_E₁ P_Z.derivative) := by
          rw [← RingHom.comp_apply, hψ₃_E₁]
        rw [h1, hψ₁_aeval, ← Polynomial.derivative_map]
      have hderiv_rel₂ :
          (P_Z.map (algebraMap (𝓞 K) G)).derivative.eval (g_sc α₂) =
            (g_sc α₂ - g_sc α₁) * ψ₃ d₂ := by
        dsimp only [d₂]
        have h1 : ψ₃ (algebraMap (𝓞 E₂) (𝓞 L) (Polynomial.aeval τ₂_E₂ Q₁.derivative)) =
            ψ₂ (Polynomial.aeval τ₂_E₂ Q₁.derivative) := by
          rw [← RingHom.comp_apply, hψ₃_E₂]
        rw [h1, hψ₂_aeval, ← Polynomial.derivative_map, hQ₁_G_fact, Polynomial.derivative_mul,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
          one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, hQ₁_eval_α₂, zero_add]
      have hderiv_rel₃ :
          (P_Z.map (algebraMap (𝓞 K) G)).derivative.eval (g_sc α₃) =
            (g_sc α₃ - g_sc α₁) * ((g_sc α₃ - g_sc α₂) * ψ₃ d₃) := by
        dsimp only [d₃]
        rw [hψ₃_aeval, ← Polynomial.derivative_map, hQ₁_G_fact, hQ₂_G_fact]
        simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, hQ₂_eval_α₃]
        ring
      -- Each `(P_Z.map (algebraMap (𝓞 K) G)).derivative.eval (g_sc α_j)` divides `D_int` in `𝓞 G`
      have hPZ_K_mon : (P_Z.map (algebraMap (𝓞 K) K)).Monic := by
        rw [hPZ_K]; exact affineScalePoly_monic hmon ha'_ne b_v
      have hPZ_K_sep : (P_Z.map (algebraMap (𝓞 K) K)).Separable := by
        rw [hPZ_K]; exact affineScalePoly_separable hmon hsep ha'_ne b_v
      have hPZ_K_deg : (P_Z.map (algebraMap (𝓞 K) K)).natDegree = n := by
        rw [hPZ_K]; exact affineScalePoly_natDegree f ha'_ne b_v
      have hPZ_G_sp : ((P_Z.map (algebraMap (𝓞 K) K)).map φ_KG).Splits := by
        rw [hPZG_prod]; exact splits_finset_prod_X_sub_C R g_sc
      have hPZ_roots :
          ((P_Z.map (algebraMap (𝓞 K) K)).map φ_KG).roots.toFinset = R.image g_sc := by
        ext β
        rw [Multiset.mem_toFinset,
          Polynomial.mem_roots (hPZ_K_mon.map φ_KG).ne_zero, Polynomial.IsRoot, hPZG_prod]
        have hev : (∏ α ∈ R, (X - C (g_sc α) : G[X])).eval β = ∏ α ∈ R, (β - g_sc α) := by
          change Polynomial.evalRingHom β (∏ α ∈ R, (X - C (g_sc α) : G[X])) = _
          rw [map_prod]
          refine Finset.prod_congr rfl fun α _ => by
            change (X - C (g_sc α) : G[X]).eval β = _; simp
        rw [hev, Finset.prod_eq_zero_iff]
        simp only [sub_eq_zero, Finset.mem_image]
        exact ⟨fun ⟨α, hα, hβα⟩ => ⟨α, hα, hβα.symm⟩, fun ⟨α, hα, hβα⟩ => ⟨α, hα, hβα.symm⟩⟩
      have hprod_D := prod_root_diffs_eq_sign_mul_discr
        hPZ_K_mon hPZ_K_sep (by rw [hPZ_K_deg]; omega) hPZ_G_sp
      dsimp only at hprod_D
      rw [hPZ_K_deg, hPZ_roots, ← hD_map] at hprod_D
      have hderiv_eval_eq_prod :
          ∀ α ∈ R,
            (P_Z.map (algebraMap (𝓞 K) G)).derivative.eval (g_sc α) =
              ∏ β ∈ (R.image g_sc).erase (g_sc α), (g_sc α - β) := by
        intro α hα
        have hcomp_map : P_Z.map (algebraMap (𝓞 K) G) =
            (P_Z.map (algebraMap (𝓞 K) K)).map φ_KG := by
          rw [Polynomial.map_map]; rfl
        rw [hcomp_map]
        have hnodup_G : (((P_Z.map (algebraMap (𝓞 K) K)).map φ_KG).roots).Nodup :=
          Polynomial.nodup_roots hPZ_K_sep.map
        have hmem_roots : g_sc α ∈ ((P_Z.map (algebraMap (𝓞 K) K)).map φ_KG).roots := by
          rw [← Multiset.mem_toFinset, hPZ_roots]
          exact Finset.mem_image_of_mem _ hα
        rw [hPZ_G_sp.eval_root_derivative (hPZ_K_mon.map φ_KG) hmem_roots]
        have her_eq :
            (((P_Z.map (algebraMap (𝓞 K) K)).map φ_KG).roots.erase (g_sc α)).toFinset =
              (R.image g_sc).erase (g_sc α) := by
          ext x
          rw [Multiset.mem_toFinset, hnodup_G.mem_erase_iff, ← Multiset.mem_toFinset, hPZ_roots,
            Finset.mem_erase]
        rw [multiset_map_prod_eq_finset_prod (hnodup_G.erase _), her_eq]
      have hderiv_dvd_D_in_OG :
          ∀ α ∈ R,
            ∃ w_α : G, IsIntegral ℤ w_α ∧
              ((P_Z.map (algebraMap (𝓞 K) G)).derivative.eval (g_sc α)) * w_α =
                algebraMap (𝓞 K) G D_int := by
        intro α hα
        have hmem_im : ∀ β ∈ R.image g_sc, IsIntegral ℤ β := by
          intro β hβ
          rcases Finset.mem_image.mp hβ with ⟨z, hz, rfl⟩
          exact hg_int_Z z hz
        let w_α : G :=
          (-1 : G) ^ (n * (n - 1) / 2) *
            ∏ β₁ ∈ (R.image g_sc).erase (g_sc α),
              ∏ β₂ ∈ (R.image g_sc).erase β₁, (β₁ - β₂)
        have hw_int : IsIntegral ℤ w_α := by
          dsimp only [w_α]
          refine IsIntegral.mul
            (NumberField.RingOfIntegers.isIntegral_coe ((-1 : 𝓞 G) ^ (n * (n - 1) / 2))) ?_
          exact isIntegral_finset_prod _ _ fun β₁ hβ₁ =>
            isIntegral_finset_prod _ _ fun β₂ hβ₂ =>
              (hmem_im β₁ (Finset.mem_of_mem_erase hβ₁)).sub
                (hmem_im β₂ (Finset.mem_of_mem_erase hβ₂))
        refine ⟨w_α, hw_int, ?_⟩
        rw [hderiv_eval_eq_prod α hα]
        dsimp only [w_α]
        have hmul_prod :
            (∏ β ∈ (R.image g_sc).erase (g_sc α), (g_sc α - β)) *
              (∏ β₁ ∈ (R.image g_sc).erase (g_sc α),
                ∏ β₂ ∈ (R.image g_sc).erase β₁, (β₁ - β₂)) =
              ∏ β₁ ∈ R.image g_sc, ∏ β₂ ∈ (R.image g_sc).erase β₁, (β₁ - β₂) :=
          Finset.mul_prod_erase (R.image g_sc)
            (fun β₁ => ∏ β₂ ∈ (R.image g_sc).erase β₁, (β₁ - β₂))
            (Finset.mem_image_of_mem _ hα)
        have hsign_sq :
            ((-1 : G) ^ (n * (n - 1) / 2)) * ((-1 : G) ^ (n * (n - 1) / 2)) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        have hD_alg : φ_KG (algebraMap (𝓞 K) K D_int) = algebraMap (𝓞 K) G D_int := rfl
        calc
          (∏ β ∈ (R.image g_sc).erase (g_sc α), (g_sc α - β)) *
              ((-1 : G) ^ (n * (n - 1) / 2) *
                ∏ β₁ ∈ (R.image g_sc).erase (g_sc α),
                  ∏ β₂ ∈ (R.image g_sc).erase β₁, (β₁ - β₂))
            = (-1 : G) ^ (n * (n - 1) / 2) *
                ((∏ β ∈ (R.image g_sc).erase (g_sc α), (g_sc α - β)) *
                  ∏ β₁ ∈ (R.image g_sc).erase (g_sc α),
                    ∏ β₂ ∈ (R.image g_sc).erase β₁, (β₁ - β₂)) := by ring
          _ = (-1 : G) ^ (n * (n - 1) / 2) *
                ((-1 : G) ^ (n * (n - 1) / 2) * algebraMap (𝓞 K) G D_int) := by
              rw [hmul_prod, hprod_D, hD_alg]
          _ = algebraMap (𝓞 K) G D_int := by
              rw [← mul_assoc, hsign_sq, one_mul]
      obtain ⟨w₁, hw₁_int, hw₁_eq⟩ := hderiv_dvd_D_in_OG α₁ hα₁
      obtain ⟨w₂, hw₂_int, hw₂_eq⟩ := hderiv_dvd_D_in_OG α₂ hα₂
      obtain ⟨w₃, hw₃_int, hw₃_eq⟩ := hderiv_dvd_D_in_OG α₃ hα₃
      rw [hderiv_rel₁] at hw₁_eq
      rw [hderiv_rel₂] at hw₂_eq
      rw [hderiv_rel₃] at hw₃_eq
      -- Hence `ψ₃ (d₃ * (d₂ * d₁)) * W_tot = (algebraMap (𝓞 K) G D_int) ^ 3` with `W_tot` integral
      let W_tot : G :=
        w₁ * ((g_sc α₂ - g_sc α₁) * w₂) *
          ((g_sc α₃ - g_sc α₁) * (g_sc α₃ - g_sc α₂) * w₃)
      have hW_tot_int : IsIntegral ℤ W_tot := by
        dsimp only [W_tot]
        exact IsIntegral.mul
          (IsIntegral.mul hw₁_int (IsIntegral.mul ((hg_int_Z α₂ hα₂).sub (hg_int_Z α₁ hα₁)) hw₂_int))
          (IsIntegral.mul
            (IsIntegral.mul ((hg_int_Z α₃ hα₃).sub (hg_int_Z α₁ hα₁))
              ((hg_int_Z α₃ hα₃).sub (hg_int_Z α₂ hα₂)))
            hw₃_int)
      have hprod_D3_G :
          ψ₃ (d₃ * (d₂ * d₁)) * W_tot = (algebraMap (𝓞 K) G D_int) ^ 3 := by
        dsimp only [W_tot]
        rw [map_mul, map_mul]
        calc
          (ψ₃ d₃ * (ψ₃ d₂ * ψ₃ d₁)) *
              (w₁ * ((g_sc α₂ - g_sc α₁) * w₂) *
                ((g_sc α₃ - g_sc α₁) * (g_sc α₃ - g_sc α₂) * w₃))
            = (ψ₃ d₁ * w₁) * (((g_sc α₂ - g_sc α₁) * ψ₃ d₂) * w₂) *
                (((g_sc α₃ - g_sc α₁) * ((g_sc α₃ - g_sc α₂) * ψ₃ d₃)) * w₃) := by ring
          _ = (algebraMap (𝓞 K) G D_int) ^ 3 := by
              rw [hw₁_eq, hw₂_eq, hw₃_eq]; ring
      have hD_G_ne : algebraMap (𝓞 K) G D_int ≠ 0 := by
        intro h0
        apply hD_notMem
        have hD0 : D_int = 0 :=
          (IsFractionRing.injective (𝓞 K) K)
            (φ_KG.injective (by simpa using h0))
        rw [hD0]
        exact v_sp.asIdeal.zero_mem
      have hd_prod_L_ne : algebraMap (𝓞 L) L (d₃ * (d₂ * d₁)) ≠ 0 := by
        intro h0
        have hψ0 : ψ₃ (d₃ * (d₂ * d₁)) = 0 := by
          change algebraMap L G (algebraMap (𝓞 L) L (d₃ * (d₂ * d₁))) = 0
          rw [h0, map_zero]
        rw [hψ0, zero_mul] at hprod_D3_G
        exact pow_ne_zero 3 hD_G_ne hprod_D3_G.symm
      let y_L : L :=
        ((algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) D_int)) ^ 3) /
          (algebraMap (𝓞 L) L (d₃ * (d₂ * d₁)))
      have hyL_G : algebraMap L G y_L = W_tot := by
        dsimp only [y_L]
        rw [map_div₀, map_pow]
        have h1 : algebraMap L G (algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) D_int)) =
            algebraMap (𝓞 K) G D_int := by
          change ψ₃ (algebraMap (𝓞 K) (𝓞 L) D_int) = _
          rw [← RingHom.comp_apply, hψ₃_K]
        have h2 : algebraMap L G (algebraMap (𝓞 L) L (d₃ * (d₂ * d₁))) =
            ψ₃ (d₃ * (d₂ * d₁)) := rfl
        rw [h1, h2]
        have hψ_ne : ψ₃ (d₃ * (d₂ * d₁)) ≠ 0 :=
          (map_ne_zero (algebraMap L G)).mpr hd_prod_L_ne
        rw [div_eq_iff hψ_ne, mul_comm]
        exact hprod_D3_G.symm
      have hyL_int : IsIntegral ℤ y_L :=
        isIntegral_of_injective_algebraMap (G := G) (hyL_G.symm ▸ hW_tot_int)
      let Y_OL : 𝓞 L := ⟨y_L, hyL_int⟩
      have hD3_OL :
          (algebraMap (𝓞 K) (𝓞 L) D_int) ^ 3 = (d₃ * (d₂ * d₁)) * Y_OL := by
        apply IsFractionRing.injective (𝓞 L) L
        rw [map_pow, map_mul]
        change (algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) D_int)) ^ 3 =
          algebraMap (𝓞 L) L (d₃ * (d₂ * d₁)) * y_L
        dsimp only [y_L]
        exact (mul_div_cancel₀ _ hd_prod_L_ne).symm
      have hD3_in_𝔓 : (algebraMap (𝓞 K) (𝓞 L) D_int) ^ 3 ∈ 𝔓.asIdeal := by
        rw [hD3_OL]
        exact Ideal.mul_mem_right _ _ ((Ideal.dvd_iff_le.mp hdvd) hd_prod_mem)
      have hD_in_𝔓 : algebraMap (𝓞 K) (𝓞 L) D_int ∈ 𝔓.asIdeal :=
        𝔓.isPrime.mem_of_pow_mem 3 hD3_in_𝔓
      exact hD_notMem hD_in_𝔓
  -- 5. Apply Serre's `natAbs_discr_le_of_unramified_outside` to `L / K`
  have hserre := TruthMines.Core.NumberTheory.natAbs_discr_le_of_unramified_outside S_spec hunram
  have hdiscrL_le :
      |(NumberField.discr L : ℝ)| ≤
        (m_n : ℝ) ^ (m_n * (m_n * d_max) ^ 2) *
          |(NumberField.discr K : ℝ)| ^ m_n *
          (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (m_n - 1) := by
    have hcast :
        ((NumberField.discr L).natAbs : ℝ) ≤
          (Module.finrank K L : ℝ) ^ (Module.finrank K L * (Module.finrank ℚ L) ^ 2) *
            ((NumberField.discr K).natAbs : ℝ) ^ (Module.finrank K L) *
            (∏ v_sp ∈ S_spec, (Ideal.absNorm v_sp.asIdeal : ℝ)) ^ (Module.finrank K L - 1) := by
      dsimp only at hserre
      exact hserre
    have habs_eq : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := fun z => by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have hprod_spec :
        (∏ v_sp ∈ S_spec, (Ideal.absNorm v_sp.asIdeal : ℝ)) =
          ∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      dsimp only [S_spec]
      rw [Finset.prod_image fun x _ y _ h => FinitePlace.equivHeightOneSpectrum.injective h]
      rfl
    rw [habs_eq, habs_eq, hprod_spec] at hcast
    have hDK_ge1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
      rw [← Int.cast_abs]; exact_mod_cast h1
    have hNS_ge1 : (1 : ℝ) ≤ ∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      have hnat : 1 ≤ ∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal :=
        Finset.one_le_prod fun v _ =>
          (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
      have hc : ((1 : ℕ) : ℝ) ≤ ((∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      simpa [Nat.cast_prod] using hc
    have h1 :
        (Module.finrank K L : ℝ) ^ (Module.finrank K L * (Module.finrank ℚ L) ^ 2) ≤
          (m_n : ℝ) ^ (m_n * (m_n * d_max) ^ 2) := by
      have hbase_le : (Module.finrank K L : ℝ) ≤ (m_n : ℝ) := by exact_mod_cast hm_le_mn
      have hexp_le :
          Module.finrank K L * (Module.finrank ℚ L) ^ 2 ≤ m_n * (m_n * d_max) ^ 2 :=
        Nat.mul_le_mul hm_le_mn (Nat.pow_le_pow_left hdeg_L_rat 2)
      calc
        (Module.finrank K L : ℝ) ^ (Module.finrank K L * (Module.finrank ℚ L) ^ 2)
          ≤ (m_n : ℝ) ^ (Module.finrank K L * (Module.finrank ℚ L) ^ 2) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hbase_le _
        _ ≤ (m_n : ℝ) ^ (m_n * (m_n * d_max) ^ 2) :=
            pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ m_n by omega)) hexp_le
    have h2 : |(NumberField.discr K : ℝ)| ^ (Module.finrank K L) ≤
        |(NumberField.discr K : ℝ)| ^ m_n :=
      pow_le_pow_right₀ hDK_ge1 hm_le_mn
    have h3 :
        (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (Module.finrank K L - 1) ≤
          (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (m_n - 1) :=
      pow_le_pow_right₀ hNS_ge1 (Nat.sub_le_sub_right hm_le_mn 1)
    exact hcast.trans
      (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity)
        (by positivity))
  -- 6. Apply `habc` in `L` and push forward to `G` via `absoluteLogHeight_baseChange_le`
  have habc_uL := habc L hdeg_L_rat u_L huL_0 huL_1
  have hrpow_discr :
      |(NumberField.discr L : ℝ)| ^ (1 + ε₁) ≤
        (((m_n : ℝ) ^ (m_n * (m_n * d_max) ^ 2)) ^ (1 + ε₁)) *
          |(NumberField.discr K : ℝ)| ^ ((m_n : ℝ) * (1 + ε₁)) *
          (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
            (((m_n - 1 : ℕ) : ℝ) * (1 + ε₁)) := by
    have hDK_nn : 0 ≤ |(NumberField.discr K : ℝ)| := abs_nonneg _
    have hNS_nn : 0 ≤ ∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
    have hr := Real.rpow_le_rpow (abs_nonneg _) hdiscrL_le (by linarith : 0 ≤ 1 + ε₁)
    rw [Real.mul_rpow (mul_nonneg (by positivity) (pow_nonneg hDK_nn _)) (pow_nonneg hNS_nn _),
      Real.mul_rpow (by positivity) (pow_nonneg hDK_nn _),
      ← Real.rpow_natCast |(NumberField.discr K : ℝ)| m_n,
      ← Real.rpow_natCast _ (m_n - 1),
      ← Real.rpow_mul hDK_nn, ← Real.rpow_mul hNS_nn] at hr
    exact hr
  have hexp_rad :
      Real.exp (ε₁ * logarithmicRadical u_L) ≤
        Real.exp (ε₁ * (Module.finrank ℚ K : ℝ) * siegelLogConductor S_rad) := by
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_left hrad_uL hε₁.le
    linarith
  have hup_G :
      absoluteLogHeight ((α₁ - α₃) / (α₂ - α₃)) ≤
        2 * ((Module.finrank ℚ L : ℝ) * absoluteLogHeight u_L) := by
    rw [← hu_LG]
    have h := absoluteLogHeight_baseChange_le (L := G) u_L
    linarith
  calc
    absoluteLogHeight ((α₁ - α₃) / (α₂ - α₃))
      ≤ 2 * ((Module.finrank ℚ L : ℝ) * absoluteLogHeight u_L) := hup_G
    _ ≤ 2 * (C_abc * |(NumberField.discr L : ℝ)| ^ (1 + ε₁) *
          Real.exp (ε₁ * logarithmicRadical u_L)) :=
        mul_le_mul_of_nonneg_left habc_uL zero_le_two
    _ ≤ 2 * (C_abc *
          ((((m_n : ℝ) ^ (m_n * (m_n * d_max) ^ 2)) ^ (1 + ε₁)) *
            |(NumberField.discr K : ℝ)| ^ ((m_n : ℝ) * (1 + ε₁)) *
            (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
              (((m_n - 1 : ℕ) : ℝ) * (1 + ε₁))) *
          Real.exp (ε₁ * (Module.finrank ℚ K : ℝ) * siegelLogConductor S_rad)) := by
        have hinner := mul_le_mul
          (mul_le_mul_of_nonneg_left hrpow_discr hC_abc_pos.le)
          hexp_rad (Real.exp_pos _).le
          (mul_nonneg hC_abc_pos.le (by positivity))
        exact mul_le_mul_of_nonneg_left hinner zero_le_two
    _ = 2 * C_abc *
          (((m_n : ℝ) ^ (m_n * (m_n * d_max) ^ 2)) ^ (1 + ε₁)) *
          |(NumberField.discr K : ℝ)| ^ ((m_n : ℝ) * (1 + ε₁)) *
          (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
            (((m_n - 1 : ℕ) : ℝ) * (1 + ε₁)) *
          Real.exp (ε₁ * (Module.finrank ℚ K : ℝ) * siegelLogConductor S_rad) := by ring

/-! ## Section 3: Projective Root Invariants & Polynomial Height Bound -/

/-- Scale-invariant `K`-rational projective root invariant
`𝒥_k(f₁) := (f₁.coeff (n - k))^{n(n - 1)} / f₁.discr^k` of a depressed monic separable polynomial
`f₁ : K[X]` of degree `n = f₁.natDegree`. -/
noncomputable def projectiveRootInvariant {K : Type*} [Field K] (f₁ : K[X]) (k : ℕ) : K :=
  (f₁.coeff (f₁.natDegree - k)) ^ (f₁.natDegree * (f₁.natDegree - 1)) / (f₁.discr ^ k)

private lemma prod_X_sub_C_monic_deg_subleading {G ι : Type*} [Field G]
    (T : Finset ι) (g : ι → G) :
    (∏ x ∈ T, (X - C (g x) : G[X])).Monic ∧
      (∏ x ∈ T, (X - C (g x) : G[X])).natDegree = T.card ∧
      (1 ≤ T.card →
        (∏ x ∈ T, (X - C (g x) : G[X])).coeff (T.card - 1) = -∑ x ∈ T, g x) := by
  induction T using Finset.cons_induction with
  | empty =>
    refine ⟨?_, ?_, fun h => by simp at h⟩
    · rw [Finset.prod_empty]; exact Polynomial.monic_one
    · rw [Finset.prod_empty, Finset.card_empty, Polynomial.natDegree_one]
  | cons a U ha ih =>
    obtain ⟨hmonU, hdegU, hsubU⟩ := ih
    have hmon : (∏ x ∈ Finset.cons a U ha, (X - C (g x) : G[X])).Monic := by
      rw [Finset.prod_cons]
      exact (Polynomial.monic_X_sub_C (g a)).mul hmonU
    have hdeg :
        (∏ x ∈ Finset.cons a U ha, (X - C (g x) : G[X])).natDegree =
          (Finset.cons a U ha).card := by
      rw [Finset.prod_cons, Finset.card_cons,
        Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero hmonU.ne_zero,
        Polynomial.natDegree_X_sub_C, hdegU, Nat.add_comm]
    refine ⟨hmon, hdeg, fun _ => ?_⟩
    rw [Finset.prod_cons, Finset.sum_cons, Finset.card_cons, Nat.add_sub_cancel]
    by_cases hU0 : U.card = 0
    · have hU_emp : U = ∅ := Finset.card_eq_zero.mp hU0
      subst hU_emp
      simp
    · have hU1 : 1 ≤ U.card := Nat.pos_of_ne_zero hU0
      set P_U := ∏ x ∈ U, (X - C (g x) : G[X])
      have hlc_U : P_U.coeff U.card = 1 := by
        have := hmonU.leadingCoeff
        rwa [Polynomial.leadingCoeff, hdegU] at this
      have hX_coeff : (X * P_U).coeff U.card = P_U.coeff (U.card - 1) := by
        have hpos : U.card = (U.card - 1) + 1 := (Nat.sub_add_cancel hU1).symm
        conv_lhs => rw [hpos, mul_comm X P_U, Polynomial.coeff_mul_X]
      rw [sub_mul, Polynomial.coeff_sub, hX_coeff, Polynomial.coeff_C_mul, hlc_U, mul_one,
        hsubU hU1]
      ring

private lemma coeff_prod_X_sub_C_height_le {G ι : Type*} [Field G] [NumberField G]
    (T : Finset ι) (g : ι → G) {B : ℝ} (hB_nn : 0 ≤ B)
    (hg : ∀ x ∈ T, absoluteLogHeight (g x) ≤ B) :
    ∀ i : ℕ,
      absoluteLogHeight ((∏ x ∈ T, (X - C (g x) : G[X])).coeff i) ≤
        ((3 : ℝ) ^ T.card - 1) * (Real.log 2 + B) := by
  induction T using Finset.cons_induction with
  | empty =>
    intro i
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, sub_self, zero_mul, Polynomial.coeff_one]
    split_ifs
    · rw [absoluteLogHeight_one]
    · rw [absoluteLogHeight_zero]
  | cons a U ha ih =>
    intro i
    rw [Finset.prod_cons, Finset.card_cons]
    set P_U := ∏ x ∈ U, (X - C (g x) : G[X])
    have ihU : ∀ j : ℕ, absoluteLogHeight (P_U.coeff j) ≤ ((3 : ℝ) ^ U.card - 1) * (Real.log 2 + B) :=
      ih fun x hx => hg x (Finset.mem_cons_of_mem hx)
    have hX_le :
        absoluteLogHeight ((X * P_U).coeff i) ≤ ((3 : ℝ) ^ U.card - 1) * (Real.log 2 + B) := by
      cases i with
      | zero =>
        rw [mul_comm, Polynomial.coeff_mul_X_zero, absoluteLogHeight_zero]
        have hpow_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ U.card := one_le_pow₀ (by norm_num)
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        nlinarith
      | succ k =>
        rw [mul_comm, Polynomial.coeff_mul_X]
        exact ihU k
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hsub_h := absoluteLogHeight_sub_le ((X * P_U).coeff i) (g a * P_U.coeff i)
    have hmul_h := absoluteLogHeight_mul_le (g a) (P_U.coeff i)
    have hga_h : absoluteLogHeight (g a) ≤ B := hg a (Finset.mem_cons_self a U)
    have hPU_i := ihU i
    have hpow_succ : (3 : ℝ) ^ (U.card + 1) = 3 * (3 : ℝ) ^ U.card := pow_succ' 3 U.card
    have hpow_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ U.card := one_le_pow₀ (by norm_num)
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith

set_option linter.style.haveILetI false in
set_option maxHeartbeats 800000 in
/-- **Polynomial Height Bound on Projective Root Invariants (`∑_{k=2}ⁿ h_K(𝒥_k)`)**:
For every degree `n ≥ 3`, degree bound `d_max : ℕ`, extra conductor slack `C_extra ≥ 0`, and
`ε > 0`, there exists an explicit constant `C_inv > 0` (depending only on `n, d_max, C_extra, ε`)
such that for every number field `K` (`[K : ℚ] ≤ d_max`), every depressed monic separable
polynomial `f₁ : K[X]` (`f₁.Monic`, `f₁.Separable`, `f₁.natDegree = n`, `f₁.coeff (n - 1) = 0`),
and every `S S_rad : Finset (FinitePlace K)` with `siegelLogConductor S_rad ≤ siegelLogConductor S + C_extra`
satisfying `hlocal_unram` (outside `S` for `v (2 : K) = 1`) and `hlocal_rad` (outside `S_rad`),
`∑ k ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ k) ≤ C_inv * |discr K|^{m_n + ε} * (∏ v ∈ S, N(v))^{m_n - 1 + ε}`
with `m_n := n * (n - 1) * (n - 2)`. -/
theorem depressed_projective_invariants_height_bound
    (n : ℕ) (hn3 : 3 ≤ n) (d_max : ℕ) {C_extra : ℝ} (hC_extra : 0 ≤ C_extra)
    {ε : ℝ} (hε : 0 < ε) :
    let m_n : ℕ := n * (n - 1) * (n - 2)
    ∃ C_inv : ℝ, 0 < C_inv ∧
      ∀ {K : Type u} [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ (f₁ : K[X]),
          f₁.Monic →
          f₁.Separable →
          f₁.natDegree = n →
          f₁.coeff (n - 1) = 0 →
          ∀ (S S_rad : Finset (FinitePlace K)),
            siegelLogConductor S_rad ≤ siegelLogConductor S + C_extra →
            (∀ v : FinitePlace K, v ∉ S → v (2 : K) = 1 →
              ∃ (a_v b_v : K), a_v ≠ 0 ∧
                (∀ i : ℕ, v ((affineScalePoly f₁ a_v b_v).coeff i) ≤ 1) ∧
                v (affineScalePoly f₁ a_v b_v).discr = 1) →
            (∀ v : FinitePlace K, v ∉ S_rad →
              ∃ (a_v b_v : K), a_v ≠ 0 ∧
                (∀ i : ℕ, v ((affineScalePoly f₁ a_v b_v).coeff i) ≤ 1) ∧
                v (affineScalePoly f₁ a_v b_v).discr = 1) →
            (∑ k ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ k)) ≤
              C_inv * |(NumberField.discr K : ℝ)| ^ ((m_n : ℝ) + ε) *
                (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                  (((m_n - 1 : ℕ) : ℝ) + ε) := by
  intro m_n
  have hm_n_ge6 : 6 ≤ m_n := by
    dsimp only [m_n]
    calc
      6 = 3 * 2 * 1 := rfl
      _ ≤ n * (n - 1) * (n - 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul hn3 (by omega)) (by omega)
  have hm_n_rpos : (0 : ℝ) < (m_n : ℝ) := by exact_mod_cast (show 0 < m_n by omega)
  let ε₁ : ℝ := ε / (2 * (m_n : ℝ))
  have hε₁ : 0 < ε₁ := div_pos hε (by positivity)
  obtain ⟨C_abc, hC_abc_pos, habc⟩ :=
    linear_discriminant_uniform_abc_eps_subexponential.{u} (m_n * d_max) hε₁ hε₁
  let P_rat : ℝ :=
    2 * C_abc * (((m_n : ℝ) ^ (m_n * (m_n * d_max) ^ 2)) ^ (1 + ε₁)) *
      Real.exp (ε₁ * (d_max : ℝ) * C_extra)
  have hP_rat_pos : 0 < P_rat := by
    dsimp only [P_rat]
    exact mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _))
      (Real.exp_pos _)
  let N_pairs : ℕ := n * (n - 1)
  let K_poly : ℝ :=
    2 * ((d_max * n.factorial : ℕ) : ℝ) *
      ((N_pairs : ℝ) * ((3 : ℝ) ^ n - 1) * (Real.log 2 + 2 * Real.log (n : ℝ) + 1) + 1)
  let K_slope : ℝ :=
    2 * ((d_max * n.factorial : ℕ) : ℝ) *
      ((N_pairs : ℝ) * ((3 : ℝ) ^ n - 1) * (2 * (n : ℝ)) + 2 * (n : ℝ) * (N_pairs : ℝ))
  let C_inv : ℝ := (n : ℝ) * (K_poly + K_slope * P_rat) + 1
  have hC_inv_pos : 0 < C_inv := by
    dsimp only [C_inv, K_poly, K_slope]
    have hpow3 : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hlog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hKpoly_nn : 0 ≤ K_poly := by
      dsimp only [K_poly]
      exact mul_nonneg (by positivity)
        (add_nonneg
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hpow3)) (by linarith))
          zero_le_one)
    have hKslope_nn : 0 ≤ K_slope := by
      dsimp only [K_slope]
      exact mul_nonneg (by positivity)
        (add_nonneg
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hpow3)) (by positivity))
          (by positivity))
    nlinarith [mul_nonneg hKslope_nn hP_rat_pos.le]
  refine ⟨C_inv, hC_inv_pos, ?_⟩
  intro K _ _ hdeg_K f₁ hmon hsep hdeg_n hcoeff_sub S S_rad hcond_rad hlocal_unram hlocal_rad
  let G := f₁.SplittingField
  letI : CharZero G := charZero_of_injective_ringHom (algebraMap K G).injective
  letI : IsScalarTower ℚ K G := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  letI : FiniteDimensional ℚ G := Module.Finite.trans K G
  letI : NumberField G := {}
  let φ_KG := algebraMap K G
  have hsp : (f₁.map φ_KG).Splits := Polynomial.SplittingField.splits f₁
  have hdeg_GK : Module.finrank K G ≤ n.factorial :=
    finrank_le_factorial_of_isSplittingField n f₁ hmon.ne_zero hdeg_n
  have hdeg_G_rat : Module.finrank ℚ G ≤ d_max * n.factorial := by
    rw [← Module.finrank_mul_finrank ℚ K G]
    exact Nat.mul_le_mul hdeg_K hdeg_GK
  let D_K : ℝ := |(NumberField.discr K : ℝ)|
  have hDK_ge1 : (1 : ℝ) ≤ D_K := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    dsimp only [D_K]; rw [← Int.cast_abs]; exact_mod_cast h1
  have hDK_pos : 0 < D_K := zero_lt_one.trans_le hDK_ge1
  let N_S : ℝ := ∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have hv_ge1 : ∀ v : FinitePlace K, (1 : ℝ) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    fun v => by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
  have hNS_ge1 : (1 : ℝ) ≤ N_S := by
    have hnat : 1 ≤ ∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal :=
      Finset.one_le_prod fun v _ =>
        (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
    have hc : ((1 : ℕ) : ℝ) ≤ ((∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [N_S, Nat.cast_prod] using hc
  have hNS_pos : 0 < N_S := zero_lt_one.trans_le hNS_ge1
  let M_main : ℝ := D_K ^ ((m_n : ℝ) + ε) * N_S ^ (((m_n - 1 : ℕ) : ℝ) + ε)
  have hM_main_ge1 : 1 ≤ M_main :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hDK_ge1 (by positivity))
      (Real.one_le_rpow hNS_ge1 (by positivity))
  -- 1. Bound every 3-root ratio in `G` by `B_ratio := P_rat * M_main`
  let R : Finset G := (f₁.map φ_KG).roots.toFinset
  have hnodup : (f₁.map φ_KG).roots.Nodup := Polynomial.nodup_roots hsep.map
  have hdeg_map : (f₁.map φ_KG).natDegree = n := by
    rw [f₁.natDegree_map_eq_of_injective φ_KG.injective, hdeg_n]
  have hcard_R : R.card = n := by
    dsimp only [R]
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots, hdeg_map]
  let B_ratio : ℝ := P_rat * M_main
  have hBratio_nn : 0 ≤ B_ratio := mul_nonneg hP_rat_pos.le (zero_le_one.trans hM_main_ge1)
  have h3ratio :
      ∀ {a b c : G}, a ∈ R → b ∈ R → c ∈ R → a ≠ b → a ≠ c → b ≠ c →
        absoluteLogHeight ((a - c) / (b - c)) ≤ B_ratio := by
    intro a b c ha hb hc hab hac hbc
    have habc' :
        ∀ (L : Type u) [Field L] [NumberField L],
          Module.finrank ℚ L ≤
            (f₁.natDegree * (f₁.natDegree - 1) * (f₁.natDegree - 2)) * d_max →
          ∀ x : L, ∀ hx0 : x ≠ 0, ∀ hx1 : x ≠ 1,
            (Module.finrank ℚ L : ℝ) * absoluteLogHeight x ≤
              C_abc * |(NumberField.discr L : ℝ)| ^ (1 + ε₁) *
                Real.exp (ε₁ * logarithmicRadical x) := by
      rw [hdeg_n]
      exact fun L _ _ hL x hx0 hx1 => habc L hL x hx0 hx1
    have hraw := three_root_ratio_height_le_of_local_models
      hC_abc_pos hε₁ hdeg_K hmon hsep (by rw [hdeg_n]; exact hn3) hsp habc'
      S S_rad hlocal_unram hlocal_rad ha hb hc hab hac hbc
    dsimp only at hraw
    rw [hdeg_n] at hraw
    have hnK_cond :
        (Module.finrank ℚ K : ℝ) * siegelLogConductor S_rad ≤
          Real.log N_S + (d_max : ℝ) * C_extra := by
      have hnK_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
      have hnK_le : (Module.finrank ℚ K : ℝ) ≤ (d_max : ℝ) := by exact_mod_cast hdeg_K
      have hS_eq :
          (Module.finrank ℚ K : ℝ) * siegelLogConductor S = Real.log N_S := by
        unfold siegelLogConductor
        rw [mul_div_cancel₀ _ hnK_pos.ne']
        dsimp only [N_S]
        exact (Real.log_prod fun v _ => (zero_lt_one.trans_le (hv_ge1 v)).ne').symm
      calc
        (Module.finrank ℚ K : ℝ) * siegelLogConductor S_rad
          ≤ (Module.finrank ℚ K : ℝ) * (siegelLogConductor S + C_extra) :=
            mul_le_mul_of_nonneg_left hcond_rad hnK_pos.le
        _ = (Module.finrank ℚ K : ℝ) * siegelLogConductor S +
              (Module.finrank ℚ K : ℝ) * C_extra := by ring
        _ ≤ Real.log N_S + (d_max : ℝ) * C_extra := by
            rw [hS_eq]
            exact add_le_add_right (mul_le_mul_of_nonneg_right hnK_le hC_extra) (Real.log N_S)
    have hexp_le :
        Real.exp (ε₁ * (Module.finrank ℚ K : ℝ) * siegelLogConductor S_rad) ≤
          Real.exp (ε₁ * (d_max : ℝ) * C_extra) * N_S ^ ε₁ := by
      have h1 :
          ε₁ * (Module.finrank ℚ K : ℝ) * siegelLogConductor S_rad ≤
            ε₁ * (d_max : ℝ) * C_extra + ε₁ * Real.log N_S := by
        nlinarith [hnK_cond, hε₁]
      calc
        Real.exp (ε₁ * (Module.finrank ℚ K : ℝ) * siegelLogConductor S_rad)
          ≤ Real.exp (ε₁ * (d_max : ℝ) * C_extra + ε₁ * Real.log N_S) :=
            Real.exp_le_exp.mpr h1
        _ = Real.exp (ε₁ * (d_max : ℝ) * C_extra) * N_S ^ ε₁ := by
            rw [Real.exp_add, Real.rpow_def_of_pos hNS_pos, mul_comm (Real.log N_S)]
    have hexp_DK : (m_n : ℝ) * (1 + ε₁) ≤ (m_n : ℝ) + ε := by
      dsimp only [ε₁]
      have : (m_n : ℝ) * (1 + ε / (2 * (m_n : ℝ))) = (m_n : ℝ) + ε / 2 := by
        field_simp [hm_n_rpos.ne']
      linarith
    have hexp_NS : (((m_n - 1 : ℕ) : ℝ) * (1 + ε₁)) + ε₁ ≤ ((m_n - 1 : ℕ) : ℝ) + ε := by
      have hsub_eq : ((m_n - 1 : ℕ) : ℝ) + 1 = (m_n : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (show 1 ≤ m_n by omega)
      dsimp only [ε₁]
      have hlin :
          (((m_n - 1 : ℕ) : ℝ) * (1 + ε / (2 * (m_n : ℝ)))) + ε / (2 * (m_n : ℝ)) =
            ((m_n - 1 : ℕ) : ℝ) + (((m_n - 1 : ℕ) : ℝ) + 1) * (ε / (2 * (m_n : ℝ))) := by ring
      rw [hlin, hsub_eq]
      have hr2 : (m_n : ℝ) * (ε / (2 * (m_n : ℝ))) = ε / 2 := by
        field_simp [hm_n_rpos.ne']
      linarith
    calc
      absoluteLogHeight ((a - c) / (b - c))
        ≤ 2 * C_abc * (((m_n : ℝ) ^ (m_n * (m_n * d_max) ^ 2)) ^ (1 + ε₁)) *
            D_K ^ ((m_n : ℝ) * (1 + ε₁)) *
            N_S ^ (((m_n - 1 : ℕ) : ℝ) * (1 + ε₁)) *
            (Real.exp (ε₁ * (d_max : ℝ) * C_extra) * N_S ^ ε₁) :=
          hraw.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
      _ = P_rat * (D_K ^ ((m_n : ℝ) * (1 + ε₁)) *
            (N_S ^ (((m_n - 1 : ℕ) : ℝ) * (1 + ε₁)) * N_S ^ ε₁)) := by
          dsimp only [P_rat]; ring
      _ = P_rat * (D_K ^ ((m_n : ℝ) * (1 + ε₁)) *
            N_S ^ ((((m_n - 1 : ℕ) : ℝ) * (1 + ε₁)) + ε₁)) := by
          rw [← Real.rpow_add hNS_pos]
      _ ≤ P_rat * M_main :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul
              (Real.rpow_le_rpow_of_exponent_le hDK_ge1 hexp_DK)
              (Real.rpow_le_rpow_of_exponent_le hNS_ge1 hexp_NS)
              (Real.rpow_nonneg hNS_pos.le _)
              (Real.rpow_nonneg hDK_pos.le _))
            hP_rat_pos.le
  -- Note `h3ratio_left : h_G((a - c) / (a - b)) ≤ B_ratio` via `((a - c)/(a - b)) = ((c - a)/(b - a))`
  have h3ratio_left :
      ∀ {a b c : G}, a ∈ R → b ∈ R → c ∈ R → a ≠ b → a ≠ c → b ≠ c →
        absoluteLogHeight ((a - c) / (a - b)) ≤ B_ratio := by
    intro a b c ha hb hc hab hac hbc
    have heq : (a - c) / (a - b) = (c - a) / (b - a) := by
      rw [div_eq_div_iff (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hab.symm)]
      ring
    rw [heq]
    exact h3ratio hc hb ha hbc.symm hac.symm hab.symm
  -- 2. Pick a base pair `α₁ ≠ α₂` in `R` and bound all 4-root ratios `(x - y) / (α₁ - α₂)` by `2 * B_ratio`
  have hcard3 : 3 ≤ R.card := by omega
  obtain ⟨T₃, hT₃_sub, hT₃_card⟩ := Finset.le_card_iff_exists_subset_card.mp hcard3
  obtain ⟨α₁, α₂, α₃, h12, _, _, hT₃_eq⟩ := Finset.card_eq_three.mp hT₃_card
  have hα₁_R : α₁ ∈ R := hT₃_sub (by rw [hT₃_eq]; simp)
  have hα₂_R : α₂ ∈ R := hT₃_sub (by rw [hT₃_eq]; simp)
  let δ₁₂ : G := α₁ - α₂
  have hδ₁₂_ne : δ₁₂ ≠ 0 := sub_ne_zero.mpr h12
  have hpair_ratio :
      ∀ x ∈ R, ∀ y ∈ R, x ≠ y →
        absoluteLogHeight ((x - y) / δ₁₂) ≤ 2 * B_ratio := by
    intro x hx y hy hxy
    dsimp only [δ₁₂]
    by_cases hx1 : x = α₁
    · by_cases hy2 : y = α₂
      · rw [hx1, hy2, div_self hδ₁₂_ne, absoluteLogHeight_one]
        linarith
      · rw [hx1]
        have hxy' : α₁ ≠ y := hx1 ▸ hxy
        have := h3ratio_left hα₁_R hα₂_R hy h12 hxy' (Ne.symm hy2)
        linarith
    · by_cases hx2 : x = α₂
      · by_cases hy1 : y = α₁
        · rw [hx2, hy1]
          have hneg : (α₂ - α₁) / (α₁ - α₂) = -1 := by
            rw [div_eq_iff hδ₁₂_ne]; ring
          rw [hneg, absoluteLogHeight_neg, absoluteLogHeight_one]
          linarith
        · rw [hx2]
          have hxy' : α₂ ≠ y := hx2 ▸ hxy
          have hneg : (α₂ - y) / (α₁ - α₂) = -((α₂ - y) / (α₂ - α₁)) := by
            rw [div_eq_iff hδ₁₂_ne]
            have hba : -((α₂ - y) / (α₂ - α₁)) * (α₁ - α₂) =
                ((α₂ - y) / (α₂ - α₁)) * (α₂ - α₁) := by ring
            rw [hba, div_mul_cancel₀ _ (sub_ne_zero.mpr h12.symm)]
          rw [hneg, absoluteLogHeight_neg]
          have := h3ratio_left hα₂_R hα₁_R hy h12.symm hxy' (Ne.symm hy1)
          linarith
      · by_cases hy1 : y = α₁
        · rw [hy1]
          have hneg : (x - α₁) / (α₁ - α₂) = -((α₁ - x) / (α₁ - α₂)) := by
            rw [div_eq_iff hδ₁₂_ne, neg_mul, div_mul_cancel₀ _ hδ₁₂_ne]; ring
          rw [hneg, absoluteLogHeight_neg]
          have := h3ratio_left hα₁_R hα₂_R hx h12 (Ne.symm hx1) (Ne.symm hx2)
          linarith
        · have hx1_ne : x - α₁ ≠ 0 := sub_ne_zero.mpr hx1
          have hsplit :
              (x - y) / (α₁ - α₂) = ((x - y) / (x - α₁)) * (-((α₁ - x) / (α₁ - α₂))) := by
            rw [mul_neg, div_mul_div_comm, ← neg_div,
              div_eq_div_iff hδ₁₂_ne (mul_ne_zero hx1_ne hδ₁₂_ne)]
            ring
          rw [hsplit]
          have hm_le := absoluteLogHeight_mul_le ((x - y) / (x - α₁)) (-((α₁ - x) / (α₁ - α₂)))
          rw [absoluteLogHeight_neg] at hm_le
          have hr1 := h3ratio_left hx hα₁_R hy hx1 hxy (Ne.symm hy1)
          have hr2 := h3ratio_left hα₁_R hα₂_R hx h12 (Ne.symm hx1) (Ne.symm hx2)
          linarith
  -- 3. Sum of roots `∑ β ∈ R, β = 0` from `f₁.coeff (n - 1) = 0`, hence `h_G(δ₁₂⁻¹ * β)` bounded
  have hf₁G_prod : f₁.map φ_KG = ∏ β ∈ R, (X - C β) := by
    have h1 := hsp.eq_prod_roots_of_monic (hmon.map φ_KG)
    rw [multiset_map_prod_eq_finset_prod hnodup] at h1
    exact h1
  have hsum_roots_zero : ∑ β ∈ R, β = 0 := by
    obtain ⟨_, _, hsub_coeff⟩ := prod_X_sub_C_monic_deg_subleading R (fun β : G => β)
    have h1 := hsub_coeff (by omega)
    rw [hcard_R, ← hf₁G_prod, Polynomial.coeff_map, hcoeff_sub, map_zero] at h1
    exact neg_eq_zero.mp h1.symm
  let B_root : ℝ := 2 * Real.log (n : ℝ) + 2 * (n : ℝ) * B_ratio
  have hBroot_nn : 0 ≤ B_root := by
    dsimp only [B_root]
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    nlinarith
  have hnorm_root_le : ∀ β ∈ R, absoluteLogHeight (δ₁₂⁻¹ * β) ≤ B_root := by
    intro β hβ
    have hn_ne : (n : G) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hβ_eq : δ₁₂⁻¹ * β = (∑ γ ∈ R, ((β - γ) / δ₁₂)) / (n : G) := by
      have hsum_eq : (∑ γ ∈ R, ((β - γ) / δ₁₂)) = (n : G) * (δ₁₂⁻¹ * β) := by
        have hpt : ∀ γ ∈ R, (β - γ) / δ₁₂ = δ₁₂⁻¹ * β - δ₁₂⁻¹ * γ := fun _ _ => by
          rw [div_eq_mul_inv]; ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, hcard_R,
          nsmul_eq_mul, ← Finset.mul_sum, hsum_roots_zero, mul_zero, sub_zero]
      rw [hsum_eq, mul_div_cancel_left₀ _ hn_ne]
    rw [hβ_eq]
    have hd := absoluteLogHeight_div_le (∑ γ ∈ R, ((β - γ) / δ₁₂)) (n : G)
    have hs := absoluteLogHeight_finset_sum_le R (fun γ => (β - γ) / δ₁₂)
    rw [hcard_R] at hs
    have hterm_le : ∀ γ ∈ R, absoluteLogHeight ((β - γ) / δ₁₂) ≤ 2 * B_ratio := by
      intro γ hγ
      by_cases hβγ : β = γ
      · subst hβγ; rw [sub_self, zero_div, absoluteLogHeight_zero]; linarith
      · exact hpair_ratio β hβ γ hγ hβγ
    have hsum_le : (∑ γ ∈ R, absoluteLogHeight ((β - γ) / δ₁₂)) ≤ (n : ℝ) * (2 * B_ratio) := by
      have h1 := Finset.sum_le_sum hterm_le
      rw [Finset.sum_const, hcard_R, nsmul_eq_mul] at h1
      exact h1
    have hn_h := absoluteLogHeight_natCast_le (K := G) n
    dsimp only [B_root]
    linarith
  -- 4. Express `φ_KG (projectiveRootInvariant f₁ k)` in terms of `f_norm := affineScalePoly (f₁.map φ_KG) δ₁₂ 0`
  let f_norm : G[X] := affineScalePoly (f₁.map φ_KG) δ₁₂ 0
  have hfnorm_prod : f_norm = ∏ β ∈ R, (X - C (δ₁₂⁻¹ * β)) := by
    have h1 := affineScalePoly_map_eq_prod_roots (F := G) (L := G) (hmon.map φ_KG) hsep.map
      (by simpa using hsp) hδ₁₂_ne 0
    simpa [f_norm, R] using h1
  have hfnorm_coeff_h :
      ∀ i : ℕ,
        absoluteLogHeight (f_norm.coeff i) ≤
          ((3 : ℝ) ^ n - 1) * (Real.log 2 + B_root) := by
    intro i
    rw [hfnorm_prod, ← hcard_R]
    exact coeff_prod_X_sub_C_height_le R (fun β => δ₁₂⁻¹ * β) hBroot_nn hnorm_root_le i
  have hcomp_poly_G : ∀ (P : G[X]) (j : ℕ),
      (P.comp (C δ₁₂ * X)).coeff j = P.coeff j * δ₁₂ ^ j := by
    intro P j
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, add_mul]
    | monomial m c =>
      rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
      by_cases hmj : m = j
      · subst hmj; simp
      · simp [hmj, Ne.symm hmj]
  have hfnorm_coeff_eq :
      ∀ k : ℕ, k ≤ n →
        f_norm.coeff (n - k) = (δ₁₂⁻¹) ^ k * φ_KG (f₁.coeff (n - k)) := by
    intro k hk
    dsimp only [f_norm, affineScalePoly]
    rw [hdeg_map, Polynomial.C_0, add_zero, Polynomial.coeff_C_mul,
      hcomp_poly_G (f₁.map φ_KG) (n - k), Polynomial.coeff_map]
    have hsplit : (δ₁₂⁻¹) ^ n = (δ₁₂⁻¹) ^ k * (δ₁₂⁻¹) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    rw [hsplit, mul_comm (φ_KG _), mul_assoc ((δ₁₂⁻¹) ^ k), ← mul_assoc ((δ₁₂⁻¹) ^ (n - k)),
      ← mul_pow, inv_mul_cancel₀ hδ₁₂_ne, one_pow, one_mul]
  -- Discriminant decomposition `(-1)^{...} * φ_KG f₁.discr = δ₁₂ ^ N_pairs * prodRat`
  let prodRat : G := ∏ x ∈ R, ∏ y ∈ R.erase x, (δ₁₂ / (x - y))
  have hdiscr_mul_prodRat :
      ((-1 : G) ^ (n * (n - 1) / 2) * φ_KG f₁.discr) * prodRat = δ₁₂ ^ N_pairs := by
    have hprod_d := prod_root_diffs_eq_sign_mul_discr hmon hsep (by rw [hdeg_n]; omega) hsp
    dsimp only at hprod_d
    rw [hdeg_n] at hprod_d
    rw [← hprod_d]
    dsimp only [prodRat]
    rw [← Finset.prod_mul_distrib]
    have hinner :
        ∀ x ∈ R,
          (∏ y ∈ R.erase x, (x - y)) * (∏ y ∈ R.erase x, (δ₁₂ / (x - y))) =
            δ₁₂ ^ (n - 1) := by
      intro x hx
      rw [← Finset.prod_mul_distrib]
      have h1 : ∀ y ∈ R.erase x, (x - y) * (δ₁₂ / (x - y)) = δ₁₂ := fun y hy =>
        mul_div_cancel₀ _ (sub_ne_zero.mpr (Finset.mem_erase.mp hy).1.symm)
      rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_erase_of_mem hx, hcard_R]
    rw [Finset.prod_congr rfl hinner, Finset.prod_const, hcard_R, ← pow_mul, Nat.mul_comm (n - 1) n]
  have hprodRat_height :
      absoluteLogHeight prodRat ≤ (N_pairs : ℝ) * (2 * B_ratio) := by
    dsimp only [prodRat]
    have houter := absoluteLogHeight_finset_prod_le R
      (fun x => ∏ y ∈ R.erase x, (δ₁₂ / (x - y)))
    have hper_x :
        ∀ x ∈ R,
          absoluteLogHeight (∏ y ∈ R.erase x, (δ₁₂ / (x - y))) ≤
            ((n - 1 : ℕ) : ℝ) * (2 * B_ratio) := by
      intro x hx
      have hi := (absoluteLogHeight_finset_prod_le (R.erase x) (fun y => δ₁₂ / (x - y))).trans
        (Finset.sum_le_sum (g := fun _ => 2 * B_ratio) fun y hy => by
          have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
          rw [← absoluteLogHeight_inv (δ₁₂ / (x - y)), inv_div]
          exact hpair_ratio x hx y (Finset.mem_of_mem_erase hy) hxy)
      rw [Finset.sum_const, Finset.card_erase_of_mem hx, hcard_R, nsmul_eq_mul] at hi
      exact hi
    have hsum := houter.trans (Finset.sum_le_sum hper_x)
    rw [Finset.sum_const, hcard_R, nsmul_eq_mul] at hsum
    have hrw : (n : ℝ) * (((n - 1 : ℕ) : ℝ) * (2 * B_ratio)) = (N_pairs : ℝ) * (2 * B_ratio) := by
      dsimp only [N_pairs]; push_cast; ring
    rwa [hrw] at hsum
  -- 5. Bound `absoluteLogHeight (projectiveRootInvariant f₁ k)` for each `k ∈ Icc 2 n`
  have hJk_le :
      ∀ k ∈ Finset.Icc 2 n,
        absoluteLogHeight (projectiveRootInvariant f₁ k) ≤
          (K_poly + K_slope * P_rat) * M_main := by
    intro k hk
    have hk_le_n : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hdiscr_ne : f₁.discr ≠ 0 := by
      intro h0
      rw [h0, map_zero, mul_zero, zero_mul] at hdiscr_mul_prodRat
      exact pow_ne_zero N_pairs hδ₁₂_ne hdiscr_mul_prodRat.symm
    have hJk_G :
        φ_KG (projectiveRootInvariant f₁ k) =
          (((-1 : G) ^ (n * (n - 1) / 2)) ^ k) *
            ((f_norm.coeff (n - k)) ^ N_pairs * prodRat ^ k) := by
      unfold projectiveRootInvariant
      rw [hdeg_n, map_div₀, map_pow, map_pow, hfnorm_coeff_eq k hk_le_n, mul_pow]
      have hdiscrG_ne : φ_KG f₁.discr ≠ 0 := (map_ne_zero φ_KG).mpr hdiscr_ne
      have hsign_sq :
          ((-1 : G) ^ (n * (n - 1) / 2)) * ((-1 : G) ^ (n * (n - 1) / 2)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hprodRat_eq :
          ((-1 : G) ^ (n * (n - 1) / 2)) ^ k * prodRat ^ k =
            (δ₁₂ ^ N_pairs) ^ k / (φ_KG f₁.discr) ^ k := by
        rw [eq_div_iff (pow_ne_zero k hdiscrG_ne)]
        have h1 :
            (((-1 : G) ^ (n * (n - 1) / 2)) ^ k * prodRat ^ k) * (φ_KG f₁.discr) ^ k =
              (((-1 : G) ^ (n * (n - 1) / 2) * φ_KG f₁.discr) * prodRat) ^ k := by ring
        rw [h1, hdiscr_mul_prodRat]
      have hcancel_δ :
          ((δ₁₂⁻¹) ^ k) ^ N_pairs * (δ₁₂ ^ N_pairs) ^ k = 1 := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm N_pairs k, ← mul_pow,
          inv_mul_cancel₀ hδ₁₂_ne, one_pow]
      calc
        φ_KG (f₁.coeff (n - k)) ^ N_pairs / φ_KG f₁.discr ^ k
          = φ_KG (f₁.coeff (n - k)) ^ N_pairs * (((δ₁₂⁻¹) ^ k) ^ N_pairs * (δ₁₂ ^ N_pairs) ^ k) /
              φ_KG f₁.discr ^ k := by rw [hcancel_δ, mul_one]
        _ = ((δ₁₂⁻¹) ^ k) ^ N_pairs * φ_KG (f₁.coeff (n - k)) ^ N_pairs *
              ((δ₁₂ ^ N_pairs) ^ k / φ_KG f₁.discr ^ k) := by ring
        _ = ((-1 : G) ^ (n * (n - 1) / 2)) ^ k *
              ((((δ₁₂⁻¹) ^ k) ^ N_pairs * φ_KG (f₁.coeff (n - k)) ^ N_pairs) * prodRat ^ k) := by
              rw [← hprodRat_eq]; ring
    have hJk_hG :
        absoluteLogHeight (φ_KG (projectiveRootInvariant f₁ k)) ≤
          (N_pairs : ℝ) * (((3 : ℝ) ^ n - 1) * (Real.log 2 + B_root)) +
            (n : ℝ) * ((N_pairs : ℝ) * (2 * B_ratio)) := by
      rw [hJk_G]
      have h1 := absoluteLogHeight_mul_le
        (((-1 : G) ^ (n * (n - 1) / 2)) ^ k)
        ((f_norm.coeff (n - k)) ^ N_pairs * prodRat ^ k)
      rw [absoluteLogHeight_pow, absoluteLogHeight_pow, absoluteLogHeight_neg,
        absoluteLogHeight_one, mul_zero, mul_zero, zero_add] at h1
      have h2 := absoluteLogHeight_mul_le ((f_norm.coeff (n - k)) ^ N_pairs) (prodRat ^ k)
      rw [absoluteLogHeight_pow, absoluteLogHeight_pow] at h2
      have h3 := mul_le_mul_of_nonneg_left (hfnorm_coeff_h (n - k)) (Nat.cast_nonneg N_pairs)
      have hk_cast_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le_n
      have hprodRat_nn : 0 ≤ (N_pairs : ℝ) * (2 * B_ratio) := by positivity
      have h4 : (k : ℝ) * absoluteLogHeight prodRat ≤ (n : ℝ) * ((N_pairs : ℝ) * (2 * B_ratio)) :=
        (mul_le_mul_of_nonneg_left hprodRat_height (Nat.cast_nonneg k)).trans
          (mul_le_mul_of_nonneg_right hk_cast_le hprodRat_nn)
      linarith
    have hdesc := absoluteLogHeight_le_baseChange (L := G) (projectiveRootInvariant f₁ k)
    have hnG_le : (Module.finrank ℚ G : ℝ) ≤ ((d_max * n.factorial : ℕ) : ℝ) := by
      exact_mod_cast hdeg_G_rat
    have hstep1 :
        absoluteLogHeight (projectiveRootInvariant f₁ k) ≤
          2 * ((d_max * n.factorial : ℕ) : ℝ) *
            ((N_pairs : ℝ) * (((3 : ℝ) ^ n - 1) * (Real.log 2 + B_root)) +
              (n : ℝ) * ((N_pairs : ℝ) * (2 * B_ratio))) := by
      have ha :
          2 * (Module.finrank ℚ G : ℝ) *
              absoluteLogHeight (φ_KG (projectiveRootInvariant f₁ k)) ≤
            2 * ((d_max * n.factorial : ℕ) : ℝ) *
              absoluteLogHeight (φ_KG (projectiveRootInvariant f₁ k)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnG_le zero_le_two)
          (absoluteLogHeight_nonneg _)
      exact (hdesc.trans ha).trans (mul_le_mul_of_nonneg_left hJk_hG (by positivity))
    -- Regroup into `K_poly + K_slope * B_ratio ≤ (K_poly + K_slope * P_rat) * M_main`
    have hregroup :
        2 * ((d_max * n.factorial : ℕ) : ℝ) *
            ((N_pairs : ℝ) * (((3 : ℝ) ^ n - 1) * (Real.log 2 + B_root)) +
              (n : ℝ) * ((N_pairs : ℝ) * (2 * B_ratio))) ≤
          K_poly + K_slope * B_ratio := by
      have hpow3 : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hdiff_eq :
          (K_poly + K_slope * B_ratio) -
            (2 * ((d_max * n.factorial : ℕ) : ℝ) *
              ((N_pairs : ℝ) * (((3 : ℝ) ^ n - 1) * (Real.log 2 + B_root)) +
                (n : ℝ) * ((N_pairs : ℝ) * (2 * B_ratio)))) =
            2 * ((d_max * n.factorial : ℕ) : ℝ) *
              ((N_pairs : ℝ) * ((3 : ℝ) ^ n - 1) + 1) := by
        dsimp only [K_poly, K_slope, B_root]; ring
      have hdiff_nn :
          0 ≤ 2 * ((d_max * n.factorial : ℕ) : ℝ) *
              ((N_pairs : ℝ) * ((3 : ℝ) ^ n - 1) + 1) :=
        mul_nonneg (by positivity)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hpow3)) zero_le_one)
      linarith
    have hM_absorb : K_poly ≤ K_poly * M_main := by
      have hpow3 : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hlog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
      have hlogn : 0 ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
      have hKp_nn : 0 ≤ K_poly := by
        dsimp only [K_poly]
        exact mul_nonneg (by positivity)
          (add_nonneg
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hpow3)) (by linarith))
            zero_le_one)
      exact le_mul_of_one_le_right hKp_nn hM_main_ge1
    dsimp only [B_ratio] at hregroup
    linarith [hstep1, hregroup, hM_absorb]
  -- Sum over `k ∈ Finset.Icc 2 n` (`card ≤ n`)
  have hsum_Jk := Finset.sum_le_sum hJk_le
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_Jk
  have hcard_le : ((Finset.Icc 2 n).card : ℝ) ≤ (n : ℝ) := by
    rw [Nat.card_Icc]
    exact_mod_cast (show n + 1 - 2 ≤ n by omega)
  have hval_nn : 0 ≤ (K_poly + K_slope * P_rat) * M_main := by
    have hpow3 : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hlog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    have hlogn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hKp_nn : 0 ≤ K_poly := by
      dsimp only [K_poly]
      exact mul_nonneg (by positivity)
        (add_nonneg
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hpow3)) (by linarith))
          zero_le_one)
    have hKs_nn : 0 ≤ K_slope := by
      dsimp only [K_slope]
      exact mul_nonneg (by positivity)
        (add_nonneg
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hpow3)) (by positivity))
          (by positivity))
    exact mul_nonneg (add_nonneg hKp_nn (mul_nonneg hKs_nn hP_rat_pos.le))
      (zero_le_one.trans hM_main_ge1)
  have htot :
      (∑ k ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ k)) ≤
        (n : ℝ) * ((K_poly + K_slope * P_rat) * M_main) :=
    hsum_Jk.trans (mul_le_mul_of_nonneg_right hcard_le hval_nn)
  have hC_eq :
      C_inv * M_main =
        C_inv * |(NumberField.discr K : ℝ)| ^ ((m_n : ℝ) + ε) *
          (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (((m_n - 1 : ℕ) : ℝ) + ε) := by
    dsimp only [M_main, D_K, N_S]; ring
  rw [← hC_eq]
  dsimp only [C_inv]
  nlinarith [htot, hM_main_ge1]

end TruthMines.HyperellipticEffectiveShafarevich
