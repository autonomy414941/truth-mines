import TruthMines.HalperinToralRank.ExteriorCDGA
import TruthMines.HalperinToralRank.ParsevalDeficit

/-!
# Compatible Integral Multigradings of `HalperinCDGA s m` and Euler–Poincaré Obstructions

Formalizes compatible integral `ℤ^r`-multigradings `IsCDGAMultigrading` on the minimal Sullivan
exterior CDGA `(HalperinCDGA s m, cdgaDiff s m)` and proves:

1. **Non-vacuity (`naturalCDGAGrading_isCDGAMultigrading`)**: the natural Lie weight induces an
   explicit compatible `ℤ¹`-multigrading on `(HalperinCDGA s m, cdgaDiff s m)`.
2. **Graded Euler–Poincaré cohomology Betti lower bound
   (`cdgaEulerPoly_norm_le_finrank_cohomology`)**: for every compatible `ℤ^r`-multigrading `G_C`,
   `laurentL1Norm (cdgaEulerPoly G_C hG.1) ≤ Module.finrank ℚ (HalperinCohomology s m)`.
3. **Augmentation-filtration indecomposables transfer (`cdgaMultigrading_induces_lieMultigrading`)**:
   every compatible `ℤ^r`-multigrading `G_C` of `(HalperinCDGA s m, cdgaDiff s m)` induces a dual
   internal Lie `ℤ^r`-multigrading `G_L` on `HalperinLie s m` with identical multivariable Laurent
   Euler polynomial `cdgaEulerPoly G_C hG.1 = eulerPoly G_L hGL.1`.
4. **Finite `(5, 15)` strict deficit and infinite-family `(h², 4 h³ - h²)` exponential deficit on
   `HalperinCDGA`**: `cdgaMultigrading_deficit_five_fifteen` and
   `infinite_family_cdgaMultigrading_exponential_deficit`.
-/

set_option autoImplicit false

open scoped BigOperators DirectSum

namespace TruthMines.HalperinToralRank

/-! ## Section 1: Compatible Integral CDGA Multigradings and Cohomology -/

/-- A `ℤ^r`-multigrading `G_C` of `HalperinCDGA s m` compatible with cohomological degree,
exterior multiplication, and the Chevalley–Eilenberg differential `cdgaDiff s m`. -/
def IsCDGAMultigrading {s m r : ℕ}
    (G_C : (Fin r → ℤ) → Submodule ℚ (HalperinCDGA s m)) : Prop :=
  DirectSum.IsInternal G_C ∧
  (∀ (k : ℕ) (α : Fin r → ℤ) {x : HalperinCDGA s m},
    x ∈ G_C α → projCohomDeg s m k x ∈ G_C α) ∧
  (∀ (α β : Fin r → ℤ) {x y : HalperinCDGA s m},
    x ∈ G_C α → y ∈ G_C β → cdgaMul x y ∈ G_C (α + β)) ∧
  (∀ (α : Fin r → ℤ) {x : HalperinCDGA s m},
    x ∈ G_C α → cdgaDiff s m x ∈ G_C α)

/-- Natural weight `∑_{i ∈ S} genWeight i` of an exterior monomial `e_S`. -/
noncomputable def monomWeight (s m : ℕ) (S : Finset (GenIdx s m)) : ℕ :=
  ∑ i ∈ S, genWeight s m i

/-- Natural `ℤ¹`-grading on `HalperinCDGA s m` induced by `monomWeight`. -/
noncomputable def naturalCDGAGrading (s m : ℕ) (α : Fin 1 → ℤ) :
    Submodule ℚ (HalperinCDGA s m) where
  carrier := { f | ∀ S : Finset (GenIdx s m), (monomWeight s m S : ℤ) ≠ α 0 → f S = 0 }
  add_mem' {f g} hf hg S hS := by simp [hf S hS, hg S hS]
  zero_mem' _ _ := rfl
  smul_mem' r {f} hf S hS := by simp [hf S hS]

theorem naturalCDGAGrading_isCDGAMultigrading (s m : ℕ) :
    IsCDGAMultigrading (naturalCDGAGrading s m) := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · -- Injectivity of `DirectSum.coeAddMonoidHom`
    intro d₁ d₂ hEq
    have h0 : DirectSum.coeAddMonoidHom (naturalCDGAGrading s m) (d₁ - d₂) = 0 := by
      rw [map_sub, hEq, sub_self]
    suffices hsub : d₁ - d₂ = 0 from sub_eq_zero.mp hsub
    let d := d₁ - d₂
    change d = 0
    apply DFinsupp.ext
    intro α
    apply Subtype.ext
    ext S
    change (d α).1 S = 0
    by_cases hS : (monomWeight s m S : ℤ) = α 0
    · have hsum0 : (∑ β ∈ d.support, (d β).1) S = 0 := by
        have hd_eq : d = ∑ β ∈ d.support,
            DirectSum.of (fun γ => ↥(naturalCDGAGrading s m γ)) β (d β) := by
          apply DFinsupp.ext
          intro γ
          rw [directSum_finset_sum_apply]
          by_cases hγ : γ ∈ d.support
          · rw [Finset.sum_eq_single γ]
            · simp
            · intro β _ hβγ; exact DirectSum.of_eq_of_ne _ _ _ hβγ.symm
            · intro hnot; exact absurd hγ hnot
          · rw [DFinsupp.notMem_support_iff.mp hγ]
            symm
            apply Finset.sum_eq_zero
            intro β hβ
            exact DirectSum.of_eq_of_ne _ _ _ (fun h => hγ (h ▸ hβ))
        have hcoe : DirectSum.coeAddMonoidHom (naturalCDGAGrading s m) d =
            ∑ β ∈ d.support, (d β).1 := by
          conv_lhs => rw [hd_eq]
          rw [map_sum]
          refine Finset.sum_congr rfl fun β _ => DirectSum.coeAddMonoidHom_of _ _ _
        rw [← hcoe, h0]; rfl
      rw [Finset.sum_apply] at hsum0
      by_cases hmem : α ∈ d.support
      · rw [Finset.sum_eq_single α] at hsum0
        · exact hsum0
        · intro β _ hβα
          have hne : (monomWeight s m S : ℤ) ≠ β 0 := by
            intro hβ
            apply hβα
            ext idx; fin_cases idx; simp [← hS, ← hβ]
          exact (d β).2 S hne
        · intro hnot; exact absurd hmem hnot
      · have hd0 : d α = 0 := DFinsupp.notMem_support_iff.mp hmem
        rw [hd0]; rfl
    · exact (d α).2 S hS
  · -- Surjectivity of `DirectSum.coeLinearMap`
    intro f
    refine ⟨∑ S : Finset (GenIdx s m),
      DirectSum.of (fun α => ↥(naturalCDGAGrading s m α))
        (fun _ => (monomWeight s m S : ℤ))
        ⟨f S • cdgaMonomial s m S, fun T hT => by
          have hne : T ≠ S := fun h => hT (h ▸ rfl)
          simp [cdgaMonomial, Pi.single_eq_of_ne hne]⟩, ?_⟩
    rw [map_sum]
    conv_rhs => rw [cdga_decomp f]
    refine Finset.sum_congr rfl fun S _ => DirectSum.coeLinearMap_of _ _ _
  · -- Compatibility with `projCohomDeg`
    intro k α x hx S hS
    unfold projCohomDeg
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hk : monomCohomDeg s m S = k
    · simp [hk, hx S hS]
    · simp [hk]
  · -- Compatibility with `cdgaMul`
    intro α β x y hx hy U hU
    unfold cdgaMul
    apply Finset.sum_eq_zero
    intro S hS
    have hsub : S ⊆ U := Finset.mem_powerset.mp hS
    have hd : Disjoint S (U \ S) := Finset.disjoint_sdiff
    have hun : S ∪ (U \ S) = U := Finset.union_sdiff_of_subset hsub
    have hw : monomWeight s m S + monomWeight s m (U \ S) = monomWeight s m U := by
      unfold monomWeight
      rw [← Finset.sum_union hd, hun]
    by_cases hSα : (monomWeight s m S : ℤ) = α 0
    · have hUβ : (monomWeight s m (U \ S) : ℤ) ≠ β 0 := by
        intro hβ
        apply hU
        simp only [Pi.add_apply]
        omega
      rw [hy (U \ S) hUβ]; ring
    · rw [hx S hSα]; ring
  · -- Compatibility with `cdgaDiff`
    intro α x hx
    have hx_sum : x = ∑ A ∈ (Finset.univ : Finset (Finset (GenIdx s m))).filter
        (fun A => (monomWeight s m A : ℤ) = α 0), x A • cdgaMonomial s m A := by
      ext U
      simp only [Finset.sum_apply, Pi.smul_apply, cdgaMonomial, smul_eq_mul]
      by_cases hU : (monomWeight s m U : ℤ) = α 0
      · rw [Finset.sum_eq_single U]
        · simp
        · intro A _ hAU; rw [Pi.single_eq_of_ne (Ne.symm hAU), mul_zero]
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hU⟩) hnot
      · rw [hx U hU]; symm; apply Finset.sum_eq_zero
        intro A hA
        have hAU : U ≠ A := fun h => hU (h ▸ (Finset.mem_filter.mp hA).2)
        rw [Pi.single_eq_of_ne hAU, mul_zero]
    rw [hx_sum, map_sum]
    refine Submodule.sum_mem _ fun A hA => ?_
    rw [map_smul, cdgaDiff_apply]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => ?_)
    rw [cdgaContract_monomial]
    by_cases hkA : k ∈ A
    · simp only [hkA, ↓reduceIte, cdgaMul_smul_right]
      refine Submodule.smul_mem _ _ ?_
      unfold genQuadDiff
      rw [cdgaMul_smul_left, cdgaMul_sum_left]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => ?_)
      rw [cdgaMul_sum_left]
      refine Submodule.sum_mem _ fun b _ => ?_
      rw [cdgaMul_smul_left]
      by_cases hc : structConst s m a b k = 0
      · rw [hc, zero_smul]; exact Submodule.zero_mem _
      · refine Submodule.smul_mem _ _ ?_
        have hbw := lieStdBasis_bracket_weight hc
        have hAw : (monomWeight s m A : ℤ) = α 0 := (Finset.mem_filter.mp hA).2
        have hsplit : monomWeight s m A = genWeight s m k + monomWeight s m (A.erase k) := by
          unfold monomWeight
          conv_lhs => rw [← Finset.insert_erase hkA]
          rw [Finset.sum_insert (Finset.notMem_erase k A)]
        intro U hU
        by_cases hab : Disjoint ({a} : Finset (GenIdx s m)) {b}
        · rw [cdgaMul_monomial]
          simp only [hab, ↓reduceIte, cdgaMul_smul_left, Pi.smul_apply, smul_eq_mul]
          by_cases hAE : Disjoint ({a} ∪ {b}) (A.erase k)
          · rw [cdgaMul_monomial]
            simp only [hAE, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
            have hwU : monomWeight s m (({a} ∪ {b}) ∪ A.erase k) = monomWeight s m A := by
              unfold monomWeight at hsplit ⊢
              rw [Finset.sum_union hAE, Finset.sum_union hab, Finset.sum_singleton,
                Finset.sum_singleton, hbw, hsplit]
            have hne : U ≠ ({a} ∪ {b}) ∪ A.erase k := by
              intro hEq; subst hEq; apply hU; rw [hwU]; exact hAw
            rw [cdgaMonomial, Pi.single_eq_of_ne hne, mul_zero, mul_zero]
          · rw [cdgaMul_monomial, ite_eq_right_iff.mpr (fun h => absurd h hAE)]
            simp
        · rw [cdgaMul_monomial, ite_eq_right_iff.mpr (fun h => absurd h hab), cdgaMul_zero_left]
          rfl
    · simp [hkA, cdgaMul_zero_right]

/-- Multivariable Laurent Euler–Poincaré series of a compatible CDGA multigrading `G_C`:
`∑_α (∑_{k=0}^N (-1)^k dim_ℚ (G_C α ∩ C^k)) x^α ∈ AddMonoidAlgebra ℤ (Fin r → ℤ)`. -/
noncomputable def cdgaEulerPoly {s m r : ℕ}
    (G_C : (Fin r → ℤ) → Submodule ℚ (HalperinCDGA s m))
    (hInt : DirectSum.IsInternal G_C) : AddMonoidAlgebra ℤ (Fin r → ℤ) :=
  ∑ α ∈ gradingSupport G_C hInt,
    AddMonoidAlgebra.single α
      (∑ k ∈ Finset.range (formalDim s m + 1),
        (-1 : ℤ) ^ k * (Module.finrank ℚ ↥(G_C α ⊓ cdgaDegSubmodule s m k) : ℤ))

/-- Total cocycle space `Z(C, d) = ker (cdgaDiff s m)`. -/
noncomputable def cdgaCocycles (s m : ℕ) : Submodule ℚ (HalperinCDGA s m) :=
  LinearMap.ker (cdgaDiff s m)

/-- Total coboundary space `B(C, d) = range (cdgaDiff s m)`. -/
noncomputable def cdgaCoboundaries (s m : ℕ) : Submodule ℚ (HalperinCDGA s m) :=
  LinearMap.range (cdgaDiff s m)

theorem cdgaCoboundaries_le_cocycles (s m : ℕ) :
    cdgaCoboundaries s m ≤ cdgaCocycles s m := by
  rintro _ ⟨x, rfl⟩
  rw [cdgaCocycles, LinearMap.mem_ker]
  have h0 := LinearMap.congr_fun (cdgaDiff_comp_cdgaDiff s m) x
  simpa using h0

/-- Total rational cohomology vector space `H*(HalperinCDGA s m, cdgaDiff s m) = ker d / im d`. -/
abbrev HalperinCohomology (s m : ℕ) : Type :=
  ↥(cdgaCocycles s m) ⧸ (cdgaCoboundaries s m).comap (cdgaCocycles s m).subtype

theorem finrank_halperinCohomology_add_coboundaries (s m : ℕ) :
    Module.finrank ℚ (HalperinCohomology s m) + Module.finrank ℚ ↥(cdgaCoboundaries s m) =
      Module.finrank ℚ ↥(cdgaCocycles s m) := by
  let B' : Submodule ℚ ↥(cdgaCocycles s m) :=
    (cdgaCoboundaries s m).comap (cdgaCocycles s m).subtype
  have h1 : Module.finrank ℚ (↥(cdgaCocycles s m) ⧸ B') + Module.finrank ℚ ↥B' =
      Module.finrank ℚ ↥(cdgaCocycles s m) :=
    Submodule.finrank_quotient_add_finrank B'
  have heq : ↥B' ≃ₗ[ℚ] ↥(cdgaCoboundaries s m) :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, cdgaCoboundaries_le_cocycles s m y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rwa [LinearEquiv.finrank_eq heq] at h1


/-! ## Section 2: Multigrading Projections and the Graded Euler–Poincaré Betti Bound -/

/-- Projection `multiProj G hInt α : M →ₗ[ℚ] M` onto the `α`-component of an internal direct sum `G`. -/
noncomputable def multiProj {M : Type*} [AddCommGroup M] [Module ℚ M]
    {ι : Type*} [DecidableEq ι] (G : ι → Submodule ℚ M) (hInt : DirectSum.IsInternal G)
    (α : ι) : M →ₗ[ℚ] M :=
  let e : (⨁ β : ι, ↥(G β)) ≃ₗ[ℚ] M :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap G)
      (show Function.Bijective (DirectSum.coeLinearMap G) from hInt)
  (G α).subtype.comp ((DirectSum.component ℚ ι (fun β => ↥(G β)) α).comp e.symm.toLinearMap)

theorem multiProj_mem {M : Type*} [AddCommGroup M] [Module ℚ M]
    {ι : Type*} [DecidableEq ι] (G : ι → Submodule ℚ M) (hInt : DirectSum.IsInternal G)
    (α : ι) (x : M) : multiProj G hInt α x ∈ G α :=
  Subtype.prop _

theorem multiProj_of_mem_same {M : Type*} [AddCommGroup M] [Module ℚ M]
    {ι : Type*} [DecidableEq ι] (G : ι → Submodule ℚ M) (hInt : DirectSum.IsInternal G)
    {α : ι} {x : M} (hx : x ∈ G α) : multiProj G hInt α x = x := by
  let e : (⨁ β : ι, ↥(G β)) ≃ₗ[ℚ] M :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap G)
      (show Function.Bijective (DirectSum.coeLinearMap G) from hInt)
  have hof : e.symm x = DirectSum.of (fun β => ↥(G β)) α ⟨x, hx⟩ := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (DirectSum.coeLinearMap_of G α ⟨x, hx⟩).symm
  unfold multiProj
  change ((e.symm x) α : M) = x
  rw [hof, DirectSum.of_eq_same]

theorem multiProj_of_mem_ne {M : Type*} [AddCommGroup M] [Module ℚ M]
    {ι : Type*} [DecidableEq ι] (G : ι → Submodule ℚ M) (hInt : DirectSum.IsInternal G)
    {α β : ι} (hne : β ≠ α) {x : M} (hx : x ∈ G β) : multiProj G hInt α x = 0 := by
  let e : (⨁ γ : ι, ↥(G γ)) ≃ₗ[ℚ] M :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap G)
      (show Function.Bijective (DirectSum.coeLinearMap G) from hInt)
  have hof : e.symm x = DirectSum.of (fun γ => ↥(G γ)) β ⟨x, hx⟩ := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (DirectSum.coeLinearMap_of G β ⟨x, hx⟩).symm
  unfold multiProj
  change ((e.symm x) α : M) = 0
  rw [hof, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hne)]
  rfl

theorem sum_multiProj_gradingSupport {M : Type*} [AddCommGroup M] [Module ℚ M]
    [FiniteDimensional ℚ M] {ι : Type*} [DecidableEq ι]
    (G : ι → Submodule ℚ M) (hInt : DirectSum.IsInternal G) (x : M) :
    ∑ α ∈ gradingSupport G hInt, multiProj G hInt α x = x := by
  classical
  let e : (⨁ γ : ι, ↥(G γ)) ≃ₗ[ℚ] M :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap G)
      (show Function.Bijective (DirectSum.coeLinearMap G) from hInt)
  let d := e.symm x
  have hsupp : d.support ⊆ gradingSupport G hInt := by
    intro α hα
    rw [mem_gradingSupport_iff]
    intro hbot
    have h0 : (d α : M) = 0 := (Submodule.mem_bot ℚ).mp (hbot ▸ (d α).2)
    exact (DFinsupp.mem_support_toFun d α).mp hα (Subtype.ext h0)
  have hd_eq : d = ∑ α ∈ d.support, DirectSum.of (fun β => ↥(G β)) α (d α) := by
    apply DFinsupp.ext
    intro γ
    rw [directSum_finset_sum_apply]
    by_cases hγ : γ ∈ d.support
    · rw [Finset.sum_eq_single γ]
      · simp
      · intro β _ hβγ; exact DirectSum.of_eq_of_ne _ _ _ hβγ.symm
      · intro hnot; exact absurd hγ hnot
    · rw [DFinsupp.notMem_support_iff.mp hγ]
      symm
      apply Finset.sum_eq_zero
      intro β hβ
      exact DirectSum.of_eq_of_ne _ _ _ (fun h => hγ (h ▸ hβ))
  have hx_eq : x = ∑ α ∈ d.support, ((d α : ↥(G α)) : M) := by
    calc x = e d := (e.apply_symm_apply x).symm
      _ = DirectSum.coeLinearMap G (∑ α ∈ d.support, DirectSum.of (fun β => ↥(G β)) α (d α)) := by
            change DirectSum.coeLinearMap G d = _; rw [← hd_eq]
      _ = ∑ α ∈ d.support, ((d α : ↥(G α)) : M) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun α _ => DirectSum.coeLinearMap_of G α (d α)
  unfold multiProj
  change (∑ α ∈ gradingSupport G hInt, ((d α : ↥(G α)) : M)) = x
  rw [← Finset.sum_subset hsupp]
  · exact hx_eq.symm
  · intro α _ hnot
    have hd0 : d α = 0 := DFinsupp.notMem_support_iff.mp hnot
    rw [hd0]; rfl

theorem multiProj_comm_of_mapsTo {M : Type*} [AddCommGroup M] [Module ℚ M]
    [FiniteDimensional ℚ M] {ι : Type*} [DecidableEq ι]
    (G : ι → Submodule ℚ M) (hInt : DirectSum.IsInternal G)
    (T : M →ₗ[ℚ] M) (hT : ∀ β : ι, ∀ y ∈ G β, T y ∈ G β) (α : ι) (x : M) :
    multiProj G hInt α (T x) = T (multiProj G hInt α x) := by
  conv_lhs => rw [← sum_multiProj_gradingSupport G hInt x]
  rw [map_sum, map_sum]
  by_cases hmem : α ∈ gradingSupport G hInt
  · rw [Finset.sum_eq_single α]
    · exact multiProj_of_mem_same G hInt (hT α _ (multiProj_mem G hInt α x))
    · intro β _ hβα
      exact multiProj_of_mem_ne G hInt hβα (hT β _ (multiProj_mem G hInt β x))
    · intro hnot; exact absurd hmem hnot
  · have hbot : G α = ⊥ := by
      by_contra hne; exact hmem ((mem_gradingSupport_iff G hInt α).mpr hne)
    have h1 : multiProj G hInt α x = 0 :=
      (Submodule.mem_bot ℚ).mp (hbot ▸ multiProj_mem G hInt α x)
    rw [h1, map_zero]
    apply Finset.sum_eq_zero
    intro β _
    exact (Submodule.mem_bot ℚ).mp (hbot ▸ multiProj_mem G hInt α _)

theorem finrank_eq_sum_gradingSupport_inf {M : Type*} [AddCommGroup M] [Module ℚ M]
    [FiniteDimensional ℚ M] {ι : Type*} [DecidableEq ι]
    (G : ι → Submodule ℚ M) (hInt : DirectSum.IsInternal G)
    (W : Submodule ℚ M) (hW : ∀ α : ι, ∀ w ∈ W, multiProj G hInt α w ∈ W) :
    Module.finrank ℚ ↥W =
      ∑ α ∈ gradingSupport G hInt, Module.finrank ℚ ↥(G α ⊓ W) := by
  let S := gradingSupport G hInt
  let eW : (∀ α : ↥S, ↥(G α.1 ⊓ W)) ≃ₗ[ℚ] ↥W :=
    { toFun := fun f => ⟨∑ α : ↥S, (f α).1, Submodule.sum_mem W fun α _ => (f α).2.2⟩
      invFun := fun w α =>
        ⟨multiProj G hInt α.1 w.1, ⟨multiProj_mem G hInt α.1 w.1, hW α.1 w.1 w.2⟩⟩
      left_inv := fun f => by
        ext α
        change multiProj G hInt α.1 (∑ β : ↥S, (f β).1) = (f α).1
        rw [map_sum, Finset.sum_eq_single α]
        · exact multiProj_of_mem_same G hInt (f α).2.1
        · intro β _ hβα
          have hne : β.1 ≠ α.1 := fun h => hβα (Subtype.ext h)
          exact multiProj_of_mem_ne G hInt hne (f β).2.1
        · intro hnot; exact absurd (Finset.mem_univ α) hnot
      right_inv := fun w => by
        apply Subtype.ext
        change (∑ α : ↥S, multiProj G hInt α.1 w.1) = w.1
        rw [Finset.sum_coe_sort S (fun α => multiProj G hInt α w.1)]
        exact sum_multiProj_gradingSupport G hInt w.1
      map_add' := fun f g => by
        apply Subtype.ext
        change (∑ α : ↥S, ((f α).1 + (g α).1)) = (∑ α : ↥S, (f α).1) + (∑ α : ↥S, (g α).1)
        exact Finset.sum_add_distrib
      map_smul' := fun r f => by
        apply Subtype.ext
        change (∑ α : ↥S, r • (f α).1) = r • (∑ α : ↥S, (f α).1)
        exact (Finset.smul_sum).symm }
  rw [← LinearEquiv.finrank_eq eW, Module.finrank_pi_fintype]
  exact Finset.sum_coe_sort S (fun α => Module.finrank ℚ ↥(G α ⊓ W))

theorem monomCohomDeg_le_formalDim (s m : ℕ) (S : Finset (GenIdx s m)) :
    monomCohomDeg s m S ≤ formalDim s m := by
  rw [← monomCohomDeg_univ_eq_formalDim]
  unfold monomCohomDeg
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)

theorem sum_projCohomDeg_eq_self (s m : ℕ) (x : HalperinCDGA s m) :
    ∑ k ∈ Finset.range (formalDim s m + 1), projCohomDeg s m k x = x := by
  ext S
  rw [Finset.sum_apply]
  have hmem : monomCohomDeg s m S ∈ Finset.range (formalDim s m + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (monomCohomDeg_le_formalDim s m S))
  rw [Finset.sum_eq_single (monomCohomDeg s m S)]
  · simp [projCohomDeg]
  · intro k _ hk
    have hne : monomCohomDeg s m S ≠ k := Ne.symm hk
    simp [projCohomDeg, hne]
  · intro hnot; exact absurd hmem hnot

theorem projCohomDeg_zero_cdgaDiff (s m : ℕ) (x : HalperinCDGA s m) :
    projCohomDeg s m 0 (cdgaDiff s m x) = 0 := by
  conv_lhs => rw [← sum_projCohomDeg_eq_self s m x]
  rw [map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro k _
  have hmem : cdgaDiff s m (projCohomDeg s m k x) ∈ cdgaDegSubmodule s m (k + 1) :=
    cdgaDiff_mem_deg (projCohomDeg_mem s m k x)
  ext S
  unfold projCohomDeg
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  by_cases h0 : monomCohomDeg s m S = 0
  · simp only [h0, ↓reduceIte]
    exact hmem S (by omega)
  · simp [h0]

theorem projCohomDeg_succ_cdgaDiff (s m k : ℕ) (x : HalperinCDGA s m) :
    projCohomDeg s m (k + 1) (cdgaDiff s m x) = cdgaDiff s m (projCohomDeg s m k x) := by
  conv_lhs => rw [← sum_projCohomDeg_eq_self s m x]
  rw [map_sum, map_sum]
  by_cases hk : k ∈ Finset.range (formalDim s m + 1)
  · rw [Finset.sum_eq_single k]
    · exact projCohomDeg_eq_self_of_mem (cdgaDiff_mem_deg (projCohomDeg_mem s m k x))
    · intro j _ hjk
      have hmem : cdgaDiff s m (projCohomDeg s m j x) ∈ cdgaDegSubmodule s m (j + 1) :=
        cdgaDiff_mem_deg (projCohomDeg_mem s m j x)
      ext S
      unfold projCohomDeg
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      by_cases hS : monomCohomDeg s m S = k + 1
      · simp only [hS, ↓reduceIte]
        exact hmem S (by omega)
      · simp [hS]
    · intro hnot; exact absurd hk hnot
  · have hk_gt : formalDim s m < k := by
      rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hk
      exact hk
    have hpk0 : projCohomDeg s m k x = 0 := by
      ext S
      have hle := monomCohomDeg_le_formalDim s m S
      have hne : monomCohomDeg s m S ≠ k := by omega
      simp [projCohomDeg, hne]
    rw [hpk0, map_zero]
    apply Finset.sum_eq_zero
    intro j _
    ext S
    have hle := monomCohomDeg_le_formalDim s m S
    have hne : monomCohomDeg s m S ≠ k + 1 := by omega
    simp [projCohomDeg, hne]

theorem finrank_eq_sum_cohomDeg_inf (s m : ℕ) (U : Submodule ℚ (HalperinCDGA s m))
    (hU : ∀ k : ℕ, ∀ u ∈ U, projCohomDeg s m k u ∈ U) :
    Module.finrank ℚ ↥U =
      ∑ k ∈ Finset.range (formalDim s m + 1), Module.finrank ℚ ↥(U ⊓ cdgaDegSubmodule s m k) := by
  let R := Finset.range (formalDim s m + 1)
  let eU : (∀ k : ↥R, ↥(U ⊓ cdgaDegSubmodule s m k.1)) ≃ₗ[ℚ] ↥U :=
    { toFun := fun f => ⟨∑ k : ↥R, (f k).1, Submodule.sum_mem U fun k _ => (f k).2.1⟩
      invFun := fun u k =>
        ⟨projCohomDeg s m k.1 u.1, ⟨hU k.1 u.1 u.2, projCohomDeg_mem s m k.1 u.1⟩⟩
      left_inv := fun f => by
        ext k S
        change projCohomDeg s m k.1 (∑ j : ↥R, (f j).1) S = (f k).1 S
        rw [map_sum, Finset.sum_apply, Finset.sum_eq_single k]
        · rw [projCohomDeg_eq_self_of_mem (f k).2.2]
        · intro j _ hjk
          have hne : j.1 ≠ k.1 := fun h => hjk (Subtype.ext h)
          unfold projCohomDeg
          simp only [LinearMap.coe_mk, AddHom.coe_mk]
          by_cases hS : monomCohomDeg s m S = k.1
          · simp only [hS, ↓reduceIte]
            exact (f j).2.2 S (by omega)
          · simp [hS]
        · intro hnot; exact absurd (Finset.mem_univ k) hnot
      right_inv := fun u => by
        apply Subtype.ext
        change (∑ k : ↥R, projCohomDeg s m k.1 u.1) = u.1
        rw [Finset.sum_coe_sort R (fun k => projCohomDeg s m k u.1)]
        exact sum_projCohomDeg_eq_self s m u.1
      map_add' := fun f g => by
        apply Subtype.ext
        change (∑ k : ↥R, ((f k).1 + (g k).1)) = (∑ k : ↥R, (f k).1) + (∑ k : ↥R, (g k).1)
        exact Finset.sum_add_distrib
      map_smul' := fun r f => by
        apply Subtype.ext
        change (∑ k : ↥R, r • (f k).1) = r • (∑ k : ↥R, (f k).1)
        exact (Finset.smul_sum).symm }
  rw [← LinearEquiv.finrank_eq eU, Module.finrank_pi_fintype]
  exact Finset.sum_coe_sort R (fun k => Module.finrank ℚ ↥(U ⊓ cdgaDegSubmodule s m k))

/-- **Graded Euler–Poincaré Cohomology Betti Lower Bound**:
For every compatible `ℤ^r`-multigrading `G_C` of `(HalperinCDGA s m, cdgaDiff s m)`,
`laurentL1Norm (cdgaEulerPoly G_C hG.1) ≤ Module.finrank ℚ (HalperinCohomology s m)`. -/
theorem cdgaEulerPoly_norm_le_finrank_cohomology {s m r : ℕ}
    (G_C : (Fin r → ℤ) → Submodule ℚ (HalperinCDGA s m))
    (hG : IsCDGAMultigrading G_C) :
    laurentL1Norm (cdgaEulerPoly G_C hG.1) ≤ Module.finrank ℚ (HalperinCohomology s m) := by
  classical
  let S := gradingSupport G_C hG.1
  let N := formalDim s m
  let chi : (Fin r → ℤ) → ℤ := fun α =>
    ∑ k ∈ Finset.range (N + 1),
      (-1 : ℤ) ^ k * (Module.finrank ℚ ↥(G_C α ⊓ cdgaDegSubmodule s m k) : ℤ)
  -- Bound `laurentL1Norm (cdgaEulerPoly G_C hG.1)` by `∑ α ∈ S, (chi α).natAbs`
  have hnorm_le : laurentL1Norm (cdgaEulerPoly G_C hG.1) ≤ ∑ α ∈ S, (chi α).natAbs := by
    let coeffAddHom : AddMonoidAlgebra ℤ (Fin r → ℤ) →+ ((Fin r → ℤ) →₀ ℤ) :=
      { toFun := AddMonoidAlgebra.coeff, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hcoeff_fs : (cdgaEulerPoly G_C hG.1).coeff =
        ∑ β ∈ S, Finsupp.single β (chi β) := by
      change coeffAddHom (∑ β ∈ S, AddMonoidAlgebra.single β (chi β)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun β _ => AddMonoidAlgebra.coeff_single _ _
    have hcoeff : ∀ α : Fin r → ℤ,
        (cdgaEulerPoly G_C hG.1).coeff α = if α ∈ S then chi α else 0 := by
      intro α
      rw [hcoeff_fs, Finsupp.finsetSum_apply]
      by_cases hα : α ∈ S
      · rw [Finset.sum_eq_single α]
        · simp [hα]
        · intro β _ hβα; exact Finsupp.single_eq_of_ne (Ne.symm hβα)
        · intro hnot; exact absurd hα hnot
      · simp only [hα, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro β hβ
        exact Finsupp.single_eq_of_ne (fun h => hα (h ▸ hβ))
    have hsupp_sub : (cdgaEulerPoly G_C hG.1).coeff.support ⊆ S := by
      intro α hα
      have hnz : (cdgaEulerPoly G_C hG.1).coeff α ≠ 0 := Finsupp.mem_support_iff.mp hα
      rw [hcoeff α] at hnz
      by_contra hnot
      simp [hnot] at hnz
    unfold laurentL1Norm
    rw [Finset.sum_subset hsupp_sub]
    · apply Finset.sum_le_sum
      intro α hα
      rw [hcoeff α, ite_eq_left_iff.mpr (fun h => absurd hα h)]
    · intro α _ hnot
      rw [Finsupp.notMem_support_iff.mp hnot]
      rfl
  -- For each `α`, prove `(chi α).natAbs + finrank (G_C α ⊓ B) ≤ finrank (G_C α ⊓ Z)`
  have hchi_le : ∀ α : Fin r → ℤ,
      (chi α).natAbs + Module.finrank ℚ ↥(G_C α ⊓ cdgaCoboundaries s m) ≤
        Module.finrank ℚ ↥(G_C α ⊓ cdgaCocycles s m) := by
    intro α
    let Ck : ℕ → Submodule ℚ (HalperinCDGA s m) := fun k => G_C α ⊓ cdgaDegSubmodule s m k
    let Zk : ℕ → Submodule ℚ (HalperinCDGA s m) := fun k =>
      (G_C α ⊓ cdgaCocycles s m) ⊓ cdgaDegSubmodule s m k
    let Bk : ℕ → Submodule ℚ (HalperinCDGA s m) := fun k =>
      (G_C α ⊓ cdgaCoboundaries s m) ⊓ cdgaDegSubmodule s m k
    -- Rank-nullity on `d|_{Ck k} : Ck k → Bk (k + 1)`
    have hrn : ∀ k : ℕ,
        Module.finrank ℚ ↥(Ck k) = Module.finrank ℚ ↥(Bk (k + 1)) + Module.finrank ℚ ↥(Zk k) := by
      intro k
      let d_res : ↥(Ck k) →ₗ[ℚ] ↥(Bk (k + 1)) :=
        { toFun := fun x =>
            ⟨cdgaDiff s m x.1,
              ⟨⟨hG.2.2.2 α x.2.1, ⟨x.1, rfl⟩⟩, cdgaDiff_mem_deg x.2.2⟩⟩
          map_add' := fun x y => by apply Subtype.ext; exact map_add (cdgaDiff s m) x.1 y.1
          map_smul' := fun c x => by apply Subtype.ext; exact map_smul (cdgaDiff s m) c x.1 }
      have hsurj : LinearMap.range d_res = ⊤ := by
        rw [eq_top_iff]
        rintro ⟨y, ⟨hyα, ⟨z, rfl⟩⟩, hydeg⟩ _
        let z' : HalperinCDGA s m := projCohomDeg s m k (multiProj G_C hG.1 α z)
        have hz'mem : z' ∈ Ck k :=
          ⟨hG.2.1 k α (multiProj_mem G_C hG.1 α z), projCohomDeg_mem s m k _⟩
        refine ⟨⟨z', hz'mem⟩, Subtype.ext ?_⟩
        change cdgaDiff s m z' = cdgaDiff s m z
        dsimp [z']
        rw [← projCohomDeg_succ_cdgaDiff, ← multiProj_comm_of_mapsTo G_C hG.1 (cdgaDiff s m)
          (fun β _ hw => hG.2.2.2 β hw) α z, multiProj_of_mem_same G_C hG.1 hyα,
          projCohomDeg_eq_self_of_mem hydeg]
      have hker_eq : ↥(LinearMap.ker d_res) ≃ₗ[ℚ] ↥(Zk k) :=
        { toFun := fun x =>
            ⟨x.1.1, ⟨⟨x.1.2.1, by
              have hk0 := congrArg Subtype.val x.2
              exact hk0⟩, x.1.2.2⟩⟩
          invFun := fun y =>
            ⟨⟨y.1, ⟨y.2.1.1, y.2.2⟩⟩, Subtype.ext y.2.1.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hfin := LinearMap.finrank_range_add_finrank_ker d_res
      rw [hsurj, finrank_top, LinearEquiv.finrank_eq hker_eq] at hfin
      exact hfin.symm
    have hB0 : Module.finrank ℚ ↥(Bk 0) = 0 := by
      have hbot : Bk 0 = ⊥ := by
        rw [eq_bot_iff]
        rintro y ⟨⟨_, ⟨z, rfl⟩⟩, hy0⟩
        have h1 := projCohomDeg_eq_self_of_mem hy0
        rw [projCohomDeg_zero_cdgaDiff] at h1
        exact h1.symm
      rw [hbot, finrank_bot]
    have hBN1 : Module.finrank ℚ ↥(Bk (N + 1)) = 0 := by
      have hbot : Bk (N + 1) = ⊥ := by
        rw [eq_bot_iff]
        rintro y ⟨_, hydeg⟩
        ext S
        have hle := monomCohomDeg_le_formalDim s m S
        exact hydeg S (by dsimp [N]; omega)
      rw [hbot, finrank_bot]
    have hBZ_le : ∀ k : ℕ, Module.finrank ℚ ↥(Bk k) ≤ Module.finrank ℚ ↥(Zk k) := by
      intro k
      refine Submodule.finrank_mono fun y hy => ⟨⟨hy.1.1, cdgaCoboundaries_le_cocycles s m hy.1.2⟩, hy.2⟩
    -- Telescope `chi α`
    have htele : ∀ m_top : ℕ,
        (∑ k ∈ Finset.range m_top,
          (-1 : ℤ) ^ k * (Module.finrank ℚ ↥(Ck k) : ℤ)) =
        (∑ k ∈ Finset.range m_top,
          (-1 : ℤ) ^ k * ((Module.finrank ℚ ↥(Zk k) : ℤ) - (Module.finrank ℚ ↥(Bk k) : ℤ))) -
        (-1 : ℤ) ^ m_top * (Module.finrank ℚ ↥(Bk m_top) : ℤ) +
        (Module.finrank ℚ ↥(Bk 0) : ℤ) := by
      intro m_top
      induction m_top with
      | zero => simp
      | succ t ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, hrn t]
          push_cast
          rw [pow_succ (-1 : ℤ) t]
          ring
    have hchi_eq : chi α =
        ∑ k ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ k * ((Module.finrank ℚ ↥(Zk k) : ℤ) - (Module.finrank ℚ ↥(Bk k) : ℤ)) := by
      dsimp [chi]
      rw [htele (N + 1), hB0, hBN1]
      simp
    -- Triangle inequality on `|chi α|`
    have habs_le : (chi α).natAbs ≤
        ∑ k ∈ Finset.range (N + 1), (Module.finrank ℚ ↥(Zk k) - Module.finrank ℚ ↥(Bk k)) := by
      suffices hint : |(chi α : ℤ)| ≤
          ((∑ k ∈ Finset.range (N + 1),
            (Module.finrank ℚ ↥(Zk k) - Module.finrank ℚ ↥(Bk k)) : ℕ) : ℤ) by
        have h1 : ((chi α).natAbs : ℤ) = |chi α| := Int.natCast_natAbs (chi α)
        rw [← h1] at hint
        exact Int.ofNat_le.mp hint
      rw [hchi_eq]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      push_cast
      refine Finset.sum_le_sum fun k _ => ?_
      have hle_k := hBZ_le k
      rw [abs_mul, abs_pow, show |(-1 : ℤ)| = 1 by decide, one_pow, one_mul]
      have hsub_nn : (0 : ℤ) ≤ (Module.finrank ℚ ↥(Zk k) : ℤ) - (Module.finrank ℚ ↥(Bk k) : ℤ) := by
        omega
      rw [abs_of_nonneg hsub_nn, Nat.cast_sub hle_k]
    -- Sum `finrank Zk` and `finrank Bk` back to `G_C α ⊓ Z` and `G_C α ⊓ B`
    have hZ_inv : ∀ k : ℕ, ∀ u ∈ G_C α ⊓ cdgaCocycles s m,
        projCohomDeg s m k u ∈ G_C α ⊓ cdgaCocycles s m := by
      intro k u hu
      refine ⟨hG.2.1 k α hu.1, ?_⟩
      change cdgaDiff s m (projCohomDeg s m k u) = 0
      rw [← projCohomDeg_succ_cdgaDiff, show cdgaDiff s m u = 0 from hu.2, map_zero]
    have hB_inv : ∀ k : ℕ, ∀ u ∈ G_C α ⊓ cdgaCoboundaries s m,
        projCohomDeg s m k u ∈ G_C α ⊓ cdgaCoboundaries s m := by
      rintro k _ ⟨huα, ⟨z, rfl⟩⟩
      refine ⟨hG.2.1 k α huα, ?_⟩
      rcases k with _ | k'
      · rw [projCohomDeg_zero_cdgaDiff]; exact Submodule.zero_mem _
      · rw [projCohomDeg_succ_cdgaDiff]; exact ⟨_, rfl⟩
    have hsumZ := finrank_eq_sum_cohomDeg_inf s m (G_C α ⊓ cdgaCocycles s m) hZ_inv
    have hsumB := finrank_eq_sum_cohomDeg_inf s m (G_C α ⊓ cdgaCoboundaries s m) hB_inv
    have hsum_split :
        (∑ k ∈ Finset.range (N + 1), (Module.finrank ℚ ↥(Zk k) - Module.finrank ℚ ↥(Bk k))) +
          (∑ k ∈ Finset.range (N + 1), Module.finrank ℚ ↥(Bk k)) =
          ∑ k ∈ Finset.range (N + 1), Module.finrank ℚ ↥(Zk k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => Nat.sub_add_cancel (hBZ_le k)
    change (chi α).natAbs + Module.finrank ℚ ↥(G_C α ⊓ cdgaCoboundaries s m) ≤
      Module.finrank ℚ ↥(G_C α ⊓ cdgaCocycles s m)
    rw [hsumZ, hsumB]
    dsimp [Zk, Bk, N] at habs_le hsum_split
    omega
  -- Sum over `α ∈ S`
  have hZ_multi : ∀ α : Fin r → ℤ, ∀ w ∈ cdgaCocycles s m,
      multiProj G_C hG.1 α w ∈ cdgaCocycles s m := by
    intro α w hw
    change cdgaDiff s m (multiProj G_C hG.1 α w) = 0
    rw [← multiProj_comm_of_mapsTo G_C hG.1 (cdgaDiff s m) (fun β _ y => hG.2.2.2 β y) α w,
      show cdgaDiff s m w = 0 from hw, map_zero]
  have hB_multi : ∀ α : Fin r → ℤ, ∀ w ∈ cdgaCoboundaries s m,
      multiProj G_C hG.1 α w ∈ cdgaCoboundaries s m := by
    rintro α _ ⟨z, rfl⟩
    rw [multiProj_comm_of_mapsTo G_C hG.1 (cdgaDiff s m) (fun β _ y => hG.2.2.2 β y) α z]
    exact ⟨_, rfl⟩
  have htotZ := finrank_eq_sum_gradingSupport_inf G_C hG.1 (cdgaCocycles s m) hZ_multi
  have htotB := finrank_eq_sum_gradingSupport_inf G_C hG.1 (cdgaCoboundaries s m) hB_multi
  have hsum_all :
      (∑ α ∈ S, (chi α).natAbs) + Module.finrank ℚ ↥(cdgaCoboundaries s m) ≤
        Module.finrank ℚ ↥(cdgaCocycles s m) := by
    rw [htotZ, htotB]
    dsimp [S]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun α _ => hchi_le α
  have hcohom := finrank_halperinCohomology_add_coboundaries s m
  omega


/-! ## Section 3: Augmentation-Filtration Indecomposables, Dual Basis, and Exterior Contractions -/

theorem monomCohomDeg_eq_two_mul_weight_add_card (s m : ℕ) (S : Finset (GenIdx s m)) :
    monomCohomDeg s m S = 2 * monomWeight s m S + S.card := by
  unfold monomCohomDeg monomWeight
  have h1 : (∑ i ∈ S, genCohomDeg s m i) = ∑ i ∈ S, (2 * genWeight s m i + 1) := rfl
  rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]

theorem card_eq_one_iff_monomCohomDeg_mem (s m : ℕ) (S : Finset (GenIdx s m)) :
    S.card = 1 ↔
      monomCohomDeg s m S = 3 ∨ monomCohomDeg s m S = 5 ∨ monomCohomDeg s m S = 7 := by
  constructor
  · intro h1
    rcases Finset.card_eq_one.mp h1 with ⟨i, rfl⟩
    rw [monomCohomDeg_singleton]
    unfold genCohomDeg genWeight
    cases genIdxEquivRaw s m i with
    | inl _ => exact Or.inl rfl
    | inr r =>
        cases r with
        | inl _ => exact Or.inr (Or.inl rfl)
        | inr _ => exact Or.inr (Or.inr rfl)
  · intro hdeg
    by_cases h0 : S.card = 0
    · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
      subst hSe
      have hm0 : monomCohomDeg s m ∅ = 0 := by simp [monomCohomDeg]
      omega
    · by_cases h1 : S.card = 1
      · exact h1
      · by_cases h2 : S.card = 2
        · have hev := monomCohomDeg_eq_two_mul_weight_add_card s m S
          omega
        · have hge3 : 3 ≤ S.card := by omega
          have hge9 : 9 ≤ monomCohomDeg s m S := by
            have hle : ∑ _i ∈ S, 3 ≤ ∑ i ∈ S, genCohomDeg s m i :=
              Finset.sum_le_sum fun i _ => genCohomDeg_ge_three s m i
            rw [Finset.sum_const, smul_eq_mul] at hle
            unfold monomCohomDeg
            omega
          omega

/-- Subspace of pure exterior 1-forms `span_ℚ { e_{i} | i : GenIdx s m }`, which coincides with
`C^3 ⊕ C^5 ⊕ C^7` because generator degrees lie in `{3, 5, 7}` (`2`-forms have even degree `≥ 6`
and `k`-forms for `k ≥ 3` have degree `≥ 9`). -/
def wordOneSubmodule (s m : ℕ) : Submodule ℚ (HalperinCDGA s m) where
  carrier := { f | ∀ S : Finset (GenIdx s m), S.card ≠ 1 → f S = 0 }
  add_mem' {f g} hf hg S hS := by simp [hf S hS, hg S hS]
  zero_mem' _ _ := rfl
  smul_mem' r {f} hf S hS := by simp [hf S hS]

theorem wordOneSubmodule_le_wordFiltration_one (s m : ℕ) :
    wordOneSubmodule s m ≤ wordFiltration s m 1 := by
  intro f hf S hS
  exact hf S (by omega)

theorem cdgaDegSubmodule_le_wordOneSubmodule (s m : ℕ) {k : ℕ}
    (hk : k = 3 ∨ k = 5 ∨ k = 7) :
    cdgaDegSubmodule s m k ≤ wordOneSubmodule s m := by
  intro f hf S hS
  have hnot := mt (card_eq_one_iff_monomCohomDeg_mem s m S).mpr hS
  refine hf S ?_
  rcases hk with rfl | rfl | rfl <;> omega

theorem sum_projCohomDeg_three_five_seven_of_mem {s m : ℕ} {x : HalperinCDGA s m}
    (hx : x ∈ wordOneSubmodule s m) :
    projCohomDeg s m 3 x + projCohomDeg s m 5 x + projCohomDeg s m 7 x = x := by
  ext S
  simp only [Pi.add_apply, projCohomDeg, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h1 : S.card = 1
  · rcases (card_eq_one_iff_monomCohomDeg_mem s m S).mp h1 with h3 | h5 | h7
    · simp [h3]
    · simp [h5]
    · simp [h7]
  · have hnot := mt (card_eq_one_iff_monomCohomDeg_mem s m S).mpr h1
    have hn3 : monomCohomDeg s m S ≠ 3 := fun h => hnot (Or.inl h)
    have hn5 : monomCohomDeg s m S ≠ 5 := fun h => hnot (Or.inr (Or.inl h))
    have hn7 : monomCohomDeg s m S ≠ 7 := fun h => hnot (Or.inr (Or.inr h))
    simp [hn3, hn5, hn7, hx S h1]

theorem wordOne_eq_sum_singleton {s m : ℕ} {x : HalperinCDGA s m}
    (hx : x ∈ wordOneSubmodule s m) :
    x = ∑ i : GenIdx s m, x {i} • cdgaMonomial s m {i} := by
  ext S
  simp only [Finset.sum_apply, Pi.smul_apply, cdgaMonomial, smul_eq_mul]
  by_cases h1 : S.card = 1
  · rcases Finset.card_eq_one.mp h1 with ⟨i, rfl⟩
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : ({i} : Finset (GenIdx s m)) ≠ {j} :=
        fun h => hji (Finset.singleton_injective h).symm
      rw [Pi.single_eq_of_ne hne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  · rw [hx S h1]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hne : S ≠ {i} := fun h => h1 (by rw [h, Finset.card_singleton])
    rw [Pi.single_eq_of_ne hne, mul_zero]

/-- Canonical `ℚ`-linear equivalence between pure 1-forms `wordOneSubmodule s m` and `GenIdx s m → ℚ`. -/
def wordOneEquivPi (s m : ℕ) : ↥(wordOneSubmodule s m) ≃ₗ[ℚ] (GenIdx s m → ℚ) where
  toFun x i := x.1 {i}
  invFun f :=
    ⟨∑ i : GenIdx s m, f i • cdgaMonomial s m {i}, fun S hS => by
      simp only [Finset.sum_apply, Pi.smul_apply, cdgaMonomial, smul_eq_mul]
      apply Finset.sum_eq_zero
      intro i _
      have hne : S ≠ {i} := fun h => hS (by rw [h, Finset.card_singleton])
      rw [Pi.single_eq_of_ne hne, mul_zero]⟩
  left_inv x := Subtype.ext (wordOne_eq_sum_singleton x.2).symm
  right_inv f := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, cdgaMonomial, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : ({i} : Finset (GenIdx s m)) ≠ {j} :=
        fun h => hji (Finset.singleton_injective h).symm
      rw [Pi.single_eq_of_ne hne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Extraction of a doubly homogeneous `(G_C, cdgaDegSubmodule)`-basis of `wordOneSubmodule s m`
indexed by `Fin (dimLie s m)`. -/
theorem exists_homogeneous_wordOne_basis {s m r : ℕ}
    (G_C : (Fin r → ℤ) → Submodule ℚ (HalperinCDGA s m))
    (hG : IsCDGAMultigrading G_C) :
    ∃ (qHat : Fin (dimLie s m) → HalperinCDGA s m)
      (β : Fin (dimLie s m) → (Fin r → ℤ))
      (deg : Fin (dimLie s m) → ℕ)
      (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ)),
      (∀ a, Odd (deg a)) ∧
      (∀ a, qHat a ∈ G_C (β a)) ∧
      (∀ a, qHat a ∈ cdgaDegSubmodule s m (deg a)) ∧
      (∀ a, qHat a ∈ wordOneSubmodule s m) ∧
      (∀ a i, ψBasis a i = qHat a {i}) := by
  classical
  let S_G := gradingSupport G_C hG.1
  let D357 : Finset ℕ := {3, 5, 7}
  let Idx1 := ↥(S_G ×ˢ D357)
  have hmem357 : ∀ p : Idx1, p.1.2 = 3 ∨ p.1.2 = 5 ∨ p.1.2 = 7 := by
    intro p
    have hp2 : p.1.2 ∈ D357 := (Finset.mem_product.mp p.2).2
    simpa [D357] using hp2
  let Sub : Idx1 → Submodule ℚ (HalperinCDGA s m) :=
    fun p => G_C p.1.1 ⊓ cdgaDegSubmodule s m p.1.2
  have hSub_le : ∀ p : Idx1, Sub p ≤ wordOneSubmodule s m := fun p =>
    le_trans inf_le_right (cdgaDegSubmodule_le_wordOneSubmodule s m (hmem357 p))
  -- Direct-sum decomposition of `wordOneSubmodule s m` over `Idx1`
  let e1 : (∀ p : Idx1, ↥(Sub p)) ≃ₗ[ℚ] ↥(wordOneSubmodule s m) :=
    { toFun := fun f =>
        ⟨∑ p : Idx1, (f p).1, Submodule.sum_mem _ fun p _ => hSub_le p (f p).2⟩
      invFun := fun x p =>
        ⟨projCohomDeg s m p.1.2 (multiProj G_C hG.1 p.1.1 x.1),
          ⟨hG.2.1 p.1.2 p.1.1 (multiProj_mem G_C hG.1 p.1.1 x.1),
           projCohomDeg_mem s m p.1.2 _⟩⟩
      left_inv := fun f => by
        ext p S
        change projCohomDeg s m p.1.2 (multiProj G_C hG.1 p.1.1 (∑ q : Idx1, (f q).1)) S =
          (f p).1 S
        rw [map_sum, map_sum, Finset.sum_apply, Finset.sum_eq_single p]
        · rw [multiProj_of_mem_same G_C hG.1 (f p).2.1, projCohomDeg_eq_self_of_mem (f p).2.2]
        · intro q _ hqp
          by_cases hα : q.1.1 = p.1.1
          · have hk : q.1.2 ≠ p.1.2 := by
              intro hk2
              apply hqp
              apply Subtype.ext
              exact Prod.ext hα hk2
            have hfq : (f q).1 ∈ G_C p.1.1 := hα ▸ (f q).2.1
            rw [multiProj_of_mem_same G_C hG.1 hfq]
            unfold projCohomDeg
            simp only [LinearMap.coe_mk, AddHom.coe_mk]
            by_cases hS : monomCohomDeg s m S = p.1.2
            · simp only [hS, ↓reduceIte]
              exact (f q).2.2 S (by omega)
            · simp [hS]
          · rw [multiProj_of_mem_ne G_C hG.1 hα (f q).2.1, map_zero, Pi.zero_apply]
        · intro hnot; exact absurd (Finset.mem_univ p) hnot
      right_inv := fun x => by
        apply Subtype.ext
        change (∑ p : Idx1, projCohomDeg s m p.1.2 (multiProj G_C hG.1 p.1.1 x.1)) = x.1
        rw [Finset.sum_coe_sort (S_G ×ˢ D357)
          (fun pair => projCohomDeg s m pair.2 (multiProj G_C hG.1 pair.1 x.1)),
          Finset.sum_product]
        have hD : ∀ y : HalperinCDGA s m,
            (∑ k ∈ D357, projCohomDeg s m k y) =
              projCohomDeg s m 3 y + projCohomDeg s m 5 y + projCohomDeg s m 7 y := by
          intro y
          dsimp [D357]
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
            add_assoc]
        simp_rw [hD]
        have hsum_proj :
            (∑ α ∈ S_G,
              (projCohomDeg s m 3 (multiProj G_C hG.1 α x.1) +
               projCohomDeg s m 5 (multiProj G_C hG.1 α x.1) +
               projCohomDeg s m 7 (multiProj G_C hG.1 α x.1))) =
            projCohomDeg s m 3 (∑ α ∈ S_G, multiProj G_C hG.1 α x.1) +
            projCohomDeg s m 5 (∑ α ∈ S_G, multiProj G_C hG.1 α x.1) +
            projCohomDeg s m 7 (∑ α ∈ S_G, multiProj G_C hG.1 α x.1) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, map_sum, map_sum, map_sum]
        rw [hsum_proj, sum_multiProj_gradingSupport G_C hG.1 x.1]
        exact sum_projCohomDeg_three_five_seven_of_mem x.2
      map_add' := fun f g => by
        apply Subtype.ext
        change (∑ p : Idx1, ((f p).1 + (g p).1)) = (∑ p : Idx1, (f p).1) + (∑ p : Idx1, (g p).1)
        exact Finset.sum_add_distrib
      map_smul' := fun c f => by
        apply Subtype.ext
        change (∑ p : Idx1, c • (f p).1) = c • (∑ p : Idx1, (f p).1)
        exact (Finset.smul_sum).symm }
  -- Basis on each summand `↥(Sub p)` assembled over the sigma index `BType`
  let BType := Σ p : Idx1, Fin (Module.finrank ℚ ↥(Sub p))
  let bSub : ∀ p : Idx1, Module.Basis (Fin (Module.finrank ℚ ↥(Sub p))) ℚ ↥(Sub p) :=
    fun p => Module.finBasis ℚ ↥(Sub p)
  let eSigma : (BType → ℚ) ≃ₗ[ℚ] (∀ p : Idx1, ↥(Sub p)) :=
    { toFun := fun c p => ∑ j : Fin (Module.finrank ℚ ↥(Sub p)), c ⟨p, j⟩ • bSub p j
      invFun := fun f ⟨p, j⟩ => (bSub p).repr (f p) j
      left_inv := fun c => by
        ext ⟨p, j⟩
        simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
          Finsupp.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hjj'; rw [Finsupp.single_eq_of_ne (Ne.symm hjj'), mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
      right_inv := fun f => by
        funext p
        exact (bSub p).sum_repr (f p)
      map_add' := fun c₁ c₂ => by
        ext p
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        ext p
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  let eAll : (BType → ℚ) ≃ₗ[ℚ] (GenIdx s m → ℚ) :=
    eSigma.trans (e1.trans (wordOneEquivPi s m))
  have hcardB : Fintype.card BType = dimLie s m := by
    have hfr := LinearEquiv.finrank_eq eAll
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin] at hfr
    exact hfr
  let eqv : Fin (dimLie s m) ≃ BType := (Fintype.equivFinOfCardEq hcardB).symm
  let eFin : (Fin (dimLie s m) → ℚ) ≃ₗ[ℚ] (GenIdx s m → ℚ) :=
    (LinearEquiv.funCongrLeft ℚ ℚ eqv.symm).trans eAll
  let ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ) :=
    Module.Basis.ofRepr (eFin.symm.trans (Finsupp.linearEquivFunOnFinite ℚ ℚ _).symm)
  let qHat : Fin (dimLie s m) → HalperinCDGA s m :=
    fun a => (bSub (eqv a).1 (eqv a).2).1
  let β : Fin (dimLie s m) → (Fin r → ℤ) := fun a => (eqv a).1.1.1
  let deg : Fin (dimLie s m) → ℕ := fun a => (eqv a).1.1.2
  refine ⟨qHat, β, deg, ψBasis, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    rcases hmem357 (eqv a).1 with h3 | h5 | h7
    · change Odd (eqv a).1.1.2; rw [h3]; exact ⟨1, rfl⟩
    · change Odd (eqv a).1.1.2; rw [h5]; exact ⟨2, rfl⟩
    · change Odd (eqv a).1.1.2; rw [h7]; exact ⟨3, rfl⟩
  · intro a; exact (bSub (eqv a).1 (eqv a).2).2.1
  · intro a; exact (bSub (eqv a).1 (eqv a).2).2.2
  · intro a; exact hSub_le (eqv a).1 (bSub (eqv a).1 (eqv a).2).2
  · intro a i
    have hψ_eq : ψBasis a = eFin (Pi.single a 1) := by
      apply eFin.symm.injective
      rw [LinearEquiv.symm_apply_apply]
      ext b
      change (ψBasis.repr (ψBasis a)) b = (Pi.single (M := fun _ => ℚ) a (1 : ℚ)) b
      rw [Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
      by_cases hab : a = b
      · subst hab; simp
      · have hba : b ≠ a := Ne.symm hab; simp [hab, hba]
    rw [hψ_eq]
    let bt : BType := eqv a
    have hfun : (LinearEquiv.funCongrLeft ℚ ℚ eqv.symm) (Pi.single a 1) = Pi.single bt 1 := by
      ext y
      change (Pi.single (M := fun _ => ℚ) a (1 : ℚ)) (eqv.symm y) =
        (Pi.single (M := fun _ => ℚ) bt (1 : ℚ)) y
      by_cases hy : y = bt
      · subst hy; simp [bt]
      · have hne : eqv.symm y ≠ a := fun h => hy ((Equiv.symm_apply_eq eqv).mp h)
        simp [hy, hne]
    change (wordOneEquivPi s m (e1 (eSigma ((LinearEquiv.funCongrLeft ℚ ℚ eqv.symm)
      (Pi.single a 1))))) i = qHat a {i}
    rw [hfun]
    have heSigma : eSigma (Pi.single bt 1) =
        fun p => if h : p = bt.1 then h ▸ (bSub bt.1 bt.2) else 0 := by
      funext p
      apply Subtype.ext
      change (∑ j : Fin (Module.finrank ℚ ↥(Sub p)),
        (Pi.single (M := fun _ => ℚ) bt (1 : ℚ)) ⟨p, j⟩ • bSub p j : ↥(Sub p)).1 = _
      by_cases hp : p = bt.1
      · subst hp
        simp only [↓reduceDIte]
        rw [Finset.sum_eq_single bt.2]
        · have h1 : (Pi.single (M := fun _ => ℚ) bt (1 : ℚ)) ⟨bt.1, bt.2⟩ = 1 := by
            have hbt : (⟨bt.1, bt.2⟩ : BType) = bt := Sigma.eta bt
            rw [hbt, Pi.single_eq_same]
          rw [h1, one_smul]
        · intro j _ hjb
          have hne : (⟨bt.1, j⟩ : BType) ≠ bt := by
            intro h
            have hbt : (⟨bt.1, j⟩ : BType) = ⟨bt.1, bt.2⟩ := h.trans (Sigma.eta bt).symm
            exact hjb (eq_of_heq (Sigma.mk.inj_iff.mp hbt).2)
          rw [Pi.single_eq_of_ne hne, zero_smul]
        · intro hnot; exact absurd (Finset.mem_univ bt.2) hnot
      · simp only [hp, ↓reduceDIte, ZeroMemClass.coe_zero]
        have hzero : (∑ j : Fin (Module.finrank ℚ ↥(Sub p)),
            (Pi.single (M := fun _ => ℚ) bt (1 : ℚ)) ⟨p, j⟩ • bSub p j) = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          have hne : (⟨p, j⟩ : BType) ≠ bt := fun h => hp (congrArg Sigma.fst h)
          rw [Pi.single_eq_of_ne hne, zero_smul]
        rw [hzero, ZeroMemClass.coe_zero]
    rw [heSigma]
    change (∑ p : Idx1, (if h : p = bt.1 then (h ▸ bSub bt.1 bt.2 : ↥(Sub p)) else 0).1) {i} =
      qHat a {i}
    rw [Finset.sum_eq_single bt.1]
    · simp [qHat, bt]
    · intro p _ hpb; simp [hpb]
    · intro hnot; exact absurd (Finset.mem_univ bt.1) hnot

/-- Dual covectors `vDual ψBasis a : GenIdx s m → ℚ` biorthogonal to `ψBasis`. -/
noncomputable def vDual {s m : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    (a : Fin (dimLie s m)) : GenIdx s m → ℚ :=
  fun j => ψBasis.repr (Pi.single j 1) a

theorem sum_psi_mul_vDual {s m : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    (a b : Fin (dimLie s m)) :
    ∑ j : GenIdx s m, ψBasis b j * vDual ψBasis a j = if b = a then 1 else 0 := by
  have hdecomp : ψBasis b = ∑ j : GenIdx s m, ψBasis b j • Pi.single j (1 : ℚ) := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; rw [Pi.single_eq_of_ne (Ne.symm hjk), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ k) hnot
  have hrepr : ψBasis.repr (ψBasis b) a = if b = a then 1 else 0 := by
    rw [Module.Basis.repr_self, Finsupp.single_apply]
  rw [← hrepr]
  conv_rhs => rw [hdecomp]
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  rfl

theorem pi_eq_sum_vDual {s m : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    (f : GenIdx s m → ℚ) :
    f = ∑ c : Fin (dimLie s m), (∑ k : GenIdx s m, ψBasis c k * f k) • vDual ψBasis c := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hcol : ∀ k : GenIdx s m,
      (∑ c : Fin (dimLie s m), vDual ψBasis c j * ψBasis c k) =
        (Pi.single (M := fun _ => ℚ) j (1 : ℚ)) k := by
    intro k
    have hsr := congrFun (ψBasis.sum_repr (Pi.single j (1 : ℚ))) k
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vDual] using hsr
  calc f j = ∑ k : GenIdx s m, f k * (Pi.single (M := fun _ => ℚ) j (1 : ℚ)) k := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; rw [Pi.single_eq_of_ne hkj, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
    _ = ∑ k : GenIdx s m, f k * (∑ c : Fin (dimLie s m), vDual ψBasis c j * ψBasis c k) := by
        refine Finset.sum_congr rfl fun k _ => by rw [hcol k]
    _ = ∑ c : Fin (dimLie s m), (∑ k : GenIdx s m, ψBasis c k * f k) * vDual ψBasis c j := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => by ring

theorem linearIndependent_vDual {s m : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ)) :
    LinearIndependent ℚ (vDual ψBasis) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc b
  have h0 : ∑ j : GenIdx s m, ψBasis b j * (∑ a : Fin (dimLie s m), c a • vDual ψBasis a) j = 0 := by
    rw [hc]; simp
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at h0
  rw [Finset.sum_comm] at h0
  have h1 : (∑ a : Fin (dimLie s m), ∑ j : GenIdx s m, ψBasis b j * (c a * vDual ψBasis a j)) =
      c b := by
    have hrew : ∀ a : Fin (dimLie s m),
        (∑ j : GenIdx s m, ψBasis b j * (c a * vDual ψBasis a j)) =
          c a * (∑ j : GenIdx s m, ψBasis b j * vDual ψBasis a j) := by
      intro a; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hrew, sum_psi_mul_vDual]
    rw [Finset.sum_eq_single b]
    · simp
    · intro a _ hab; simp [Ne.symm hab]
    · intro hnot; exact absurd (Finset.mem_univ b) hnot
  linarith

/-- Interior contraction operator `ι_a = ∑_j (vDual a j) • cdgaContract j` along `vDual a`. -/
noncomputable def dualContract {s m : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    (a : Fin (dimLie s m)) : HalperinCDGA s m →ₗ[ℚ] HalperinCDGA s m :=
  ∑ j : GenIdx s m, vDual ψBasis a j • cdgaContract s m j

theorem dualContract_one {s m : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    (a : Fin (dimLie s m)) :
    dualContract ψBasis a (cdgaMonomial s m ∅) = 0 := by
  unfold dualContract
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, cdgaContract_monomial]
  simp

theorem dualContract_qHat {s m : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    {qHat : Fin (dimLie s m) → HalperinCDGA s m}
    (hW1 : ∀ b, qHat b ∈ wordOneSubmodule s m)
    (hψ : ∀ b i, ψBasis b i = qHat b {i})
    (a b : Fin (dimLie s m)) :
    dualContract ψBasis a (qHat b) =
      (if b = a then (1 : ℚ) else 0) • cdgaMonomial s m ∅ := by
  conv_lhs => rw [wordOne_eq_sum_singleton (hW1 b)]
  unfold dualContract
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, cdgaContract_monomial]
  have hsingle : ∀ (j k : GenIdx s m),
      (if j ∈ ({k} : Finset (GenIdx s m)) then
        koszulSign {j} (({k} : Finset (GenIdx s m)).erase j) •
          cdgaMonomial s m (({k} : Finset (GenIdx s m)).erase j)
       else 0) = if j = k then cdgaMonomial s m ∅ else 0 := by
    intro j k
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [Finset.mem_singleton, hjk]
  simp_rw [hsingle]
  have hinner : ∀ k : GenIdx s m,
      qHat b {k} •
        (∑ j : GenIdx s m, vDual ψBasis a j • (if j = k then cdgaMonomial s m ∅ else 0)) =
      (ψBasis b k * vDual ψBasis a k) • cdgaMonomial s m ∅ := by
    intro k
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, smul_smul, hψ b k]
    · intro j _ hjk; simp [hjk]
    · intro hnot; exact absurd (Finset.mem_univ k) hnot
  simp_rw [hinner, ← Finset.sum_smul, sum_psi_mul_vDual]

theorem dualContract_mul_qHat {s m : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    {qHat : Fin (dimLie s m) → HalperinCDGA s m}
    {deg : Fin (dimLie s m) → ℕ}
    (hOdd : ∀ b, Odd (deg b))
    (hDeg : ∀ b, qHat b ∈ cdgaDegSubmodule s m (deg b))
    (hW1 : ∀ b, qHat b ∈ wordOneSubmodule s m)
    (hψ : ∀ b i, ψBasis b i = qHat b {i})
    (a b : Fin (dimLie s m)) (y : HalperinCDGA s m) :
    dualContract ψBasis a (cdgaMul (qHat b) y) =
      (if b = a then (1 : ℚ) else 0) • y - cdgaMul (qHat b) (dualContract ψBasis a y) := by
  have hneg : (-1 : ℚ) ^ deg b = -1 := by
    rcases hOdd b with ⟨t, ht⟩
    rw [ht, pow_add, pow_mul]
    norm_num
  have hstep : dualContract ψBasis a (cdgaMul (qHat b) y) =
      cdgaMul (dualContract ψBasis a (qHat b)) y -
        cdgaMul (qHat b) (dualContract ψBasis a y) := by
    unfold dualContract
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, cdgaMul_sum_left, cdgaMul_sum_right,
      cdgaMul_smul_left, cdgaMul_smul_right, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cdgaContract_mul j (hDeg b) y, hneg, neg_one_smul, smul_add, smul_neg, sub_eq_add_neg]
  rw [hstep, dualContract_qHat ψBasis hW1 hψ a b, cdgaMul_smul_left, cdgaMul_one_left]

/-- In any compatible CDGA multigrading `G_C`, the multiplicative identity `cdgaMonomial s m ∅`
has weight `0 ∈ Fin r → ℤ`. -/
theorem cdgaMonomial_empty_mem_zero {s m r : ℕ}
    (G_C : (Fin r → ℤ) → Submodule ℚ (HalperinCDGA s m))
    (hG : IsCDGAMultigrading G_C) :
    cdgaMonomial s m ∅ ∈ G_C 0 := by
  classical
  let oneC : HalperinCDGA s m := cdgaMonomial s m ∅
  let S_G := gradingSupport G_C hG.1
  let e : (Fin r → ℤ) → HalperinCDGA s m :=
    fun α => projCohomDeg s m 0 (multiProj G_C hG.1 α oneC)
  have he_deg0 : ∀ α, e α ∈ cdgaDegSubmodule s m 0 :=
    fun α => projCohomDeg_mem s m 0 _
  have he_GC : ∀ α, e α ∈ G_C α :=
    fun α => hG.2.1 0 α (multiProj_mem G_C hG.1 α oneC)
  have he_span : ∀ α, e α = (e α ∅) • oneC := by
    intro α
    have hmem : e α ∈ Submodule.span ℚ {oneC} := by
      rw [← (cdgaDeg_simply_connected s m).1]
      exact he_deg0 α
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have hc_eq : c = e α ∅ := by
      have h0 := congrFun hc ∅
      simpa [oneC, cdgaMonomial] using h0
    rw [← hc_eq, hc]
  have hsum_e : ∑ α ∈ S_G, e α = oneC := by
    dsimp [e]
    rw [← map_sum, sum_multiProj_gradingSupport G_C hG.1 oneC]
    exact projCohomDeg_eq_self_of_mem (by simpa [oneC] using cdgaMonomial_mem_deg s m ∅)
  have hex_α : ∃ α₀ ∈ S_G, e α₀ ∅ ≠ 0 := by
    by_contra hno
    have h1 : (∑ α ∈ S_G, e α) ∅ = 0 := by
      rw [Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro α hα
      exact by_contra fun hne => hno ⟨α, hα, hne⟩
    rw [hsum_e] at h1
    have h2 : oneC ∅ = 1 := by simp [oneC, cdgaMonomial]
    linarith
  rcases hex_α with ⟨α₀, _, hα₀_nz⟩
  have hone_mem : oneC ∈ G_C α₀ := by
    have hsmul : (e α₀ ∅)⁻¹ • e α₀ = oneC := by
      conv_lhs => arg 2; rw [he_span α₀]
      rw [smul_smul, inv_mul_cancel₀ hα₀_nz, one_smul]
    rw [← hsmul]
    exact Submodule.smul_mem _ _ (he_GC α₀)
  have hone_sq : oneC ∈ G_C (α₀ + α₀) := by
    have hmul : cdgaMul oneC oneC = oneC := cdgaMul_one_left oneC
    rw [← hmul]
    exact hG.2.2.1 α₀ α₀ hone_mem hone_mem
  have hα₀_eq : α₀ = 0 := by
    by_contra hne0
    have hne_add : α₀ + α₀ ≠ α₀ := by
      intro hadd
      apply hne0
      ext i
      have hi := congrFun hadd i
      simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
      omega
    have hm1 : multiProj G_C hG.1 α₀ oneC = oneC := multiProj_of_mem_same G_C hG.1 hone_mem
    have hm2 : multiProj G_C hG.1 α₀ oneC = 0 :=
      multiProj_of_mem_ne G_C hG.1 hne_add hone_sq
    have h10 : oneC ∅ = 0 := by
      have := congrFun (hm1.symm.trans hm2) ∅
      simpa using this
    have h11 : oneC ∅ = 1 := by simp [oneC, cdgaMonomial]
    linarith
  rwa [hα₀_eq] at hone_mem

/-- Ordered exterior product `qHat a₁ ∧ ⋯ ∧ qHat aₖ` along a list `L : List (Fin (dimLie s m))`. -/
def listProd {s m : ℕ} (qHat : Fin (dimLie s m) → HalperinCDGA s m) :
    List (Fin (dimLie s m)) → HalperinCDGA s m
  | [] => cdgaMonomial s m ∅
  | b :: bs => cdgaMul (qHat b) (listProd qHat bs)

/-- Ordered iterated contraction `ι_{aₖ} ∘ ⋯ ∘ ι_{a₁}` along a list `L : List (Fin (dimLie s m))`. -/
noncomputable def listContract {s m : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ)) :
    List (Fin (dimLie s m)) → (HalperinCDGA s m →ₗ[ℚ] HalperinCDGA s m)
  | [] => LinearMap.id
  | a :: as => (listContract ψBasis as).comp (dualContract ψBasis a)

theorem cdgaMul_wordOne_apply_empty {s m : ℕ} {u : HalperinCDGA s m}
    (hu : u ∈ wordOneSubmodule s m) (y : HalperinCDGA s m) :
    cdgaMul u y ∅ = 0 := by
  unfold cdgaMul
  have hu0 : u ∅ = 0 := hu ∅ (by simp)
  simp [hu0]

theorem dualContract_listProd_of_notMem {s m : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    {qHat : Fin (dimLie s m) → HalperinCDGA s m}
    {deg : Fin (dimLie s m) → ℕ}
    (hOdd : ∀ b, Odd (deg b))
    (hDeg : ∀ b, qHat b ∈ cdgaDegSubmodule s m (deg b))
    (hW1 : ∀ b, qHat b ∈ wordOneSubmodule s m)
    (hψ : ∀ b i, ψBasis b i = qHat b {i})
    {a : Fin (dimLie s m)} {L : List (Fin (dimLie s m))} (ha : a ∉ L) :
    dualContract ψBasis a (listProd qHat L) = 0 := by
  induction L with
  | nil => exact dualContract_one ψBasis a
  | cons b bs ih =>
      have hba : b ≠ a := fun h => ha (h ▸ List.mem_cons_self)
      have habs : a ∉ bs := fun h => ha (List.mem_cons_of_mem b h)
      unfold listProd
      rw [dualContract_mul_qHat ψBasis hOdd hDeg hW1 hψ a b]
      simp [hba, ih habs, cdgaMul_zero_right]

theorem listContract_mul_qHat_of_notMem {s m : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    {qHat : Fin (dimLie s m) → HalperinCDGA s m}
    {deg : Fin (dimLie s m) → ℕ}
    (hOdd : ∀ b, Odd (deg b))
    (hDeg : ∀ b, qHat b ∈ cdgaDegSubmodule s m (deg b))
    (hW1 : ∀ b, qHat b ∈ wordOneSubmodule s m)
    (hψ : ∀ b i, ψBasis b i = qHat b {i})
    {b : Fin (dimLie s m)} {L : List (Fin (dimLie s m))} (hb : b ∉ L)
    (z : HalperinCDGA s m) :
    listContract ψBasis L (cdgaMul (qHat b) z) =
      ((-1 : ℚ) ^ L.length) • cdgaMul (qHat b) (listContract ψBasis L z) := by
  induction L generalizing z with
  | nil => simp [listContract]
  | cons a as ih =>
      have hba : b ≠ a := fun h => hb (h ▸ List.mem_cons_self)
      have hbas : b ∉ as := fun h => hb (List.mem_cons_of_mem a h)
      unfold listContract
      simp only [LinearMap.comp_apply]
      rw [dualContract_mul_qHat ψBasis hOdd hDeg hW1 hψ a b z]
      simp only [hba, ↓reduceIte, zero_smul, zero_sub, map_neg,
        ih hbas (dualContract ψBasis a z), List.length_cons, pow_succ, mul_neg, mul_one,
        neg_smul]

theorem listContract_listProd_empty {s m : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    {qHat : Fin (dimLie s m) → HalperinCDGA s m}
    {deg : Fin (dimLie s m) → ℕ}
    (hOdd : ∀ b, Odd (deg b))
    (hDeg : ∀ b, qHat b ∈ cdgaDegSubmodule s m (deg b))
    (hW1 : ∀ b, qHat b ∈ wordOneSubmodule s m)
    (hψ : ∀ b i, ψBasis b i = qHat b {i})
    {L₁ L₂ : List (Fin (dimLie s m))}
    (h₁ : L₁.Pairwise (· < ·)) (h₂ : L₂.Pairwise (· < ·)) :
    listContract ψBasis L₁ (listProd qHat L₂) ∅ = if L₁ = L₂ then 1 else 0 := by
  induction L₁ generalizing L₂ with
  | nil =>
      cases L₂ with
      | nil => simp [listContract, listProd, cdgaMonomial]
      | cons b bs =>
          simp only [listContract, LinearMap.id_apply, listProd, reduceCtorEq, ↓reduceIte]
          exact cdgaMul_wordOne_apply_empty (hW1 b) (listProd qHat bs)
  | cons a as ih =>
      rw [List.pairwise_cons] at h₁
      cases L₂ with
      | nil =>
          simp [listContract, listProd, dualContract_one]
      | cons b bs =>
          rw [List.pairwise_cons] at h₂
          rcases lt_trichotomy a b with hab | rfl | hba
          · -- `a < b`, so `a ∉ b :: bs`
            have ha_not : a ∉ b :: bs := by
              intro hmem
              rcases List.mem_cons.mp hmem with rfl | hbs
              · exact lt_irrefl a hab
              · exact lt_irrefl a (lt_trans hab (h₂.1 a hbs))
            have hne : a :: as ≠ b :: bs := fun h => lt_irrefl a (List.cons.inj h |>.1 ▸ hab)
            unfold listContract
            simp only [LinearMap.comp_apply,
              dualContract_listProd_of_notMem ψBasis hOdd hDeg hW1 hψ ha_not, map_zero,
              Pi.zero_apply, hne, ↓reduceIte]
          · -- `a = b`, so `a ∉ bs`
            have ha_not : a ∉ bs := fun hbs => lt_irrefl a (h₂.1 a hbs)
            have hhead : dualContract ψBasis a (listProd qHat (a :: bs)) = listProd qHat bs := by
              change dualContract ψBasis a (cdgaMul (qHat a) (listProd qHat bs)) =
                listProd qHat bs
              rw [dualContract_mul_qHat ψBasis hOdd hDeg hW1 hψ a a (listProd qHat bs),
                dualContract_listProd_of_notMem ψBasis hOdd hDeg hW1 hψ ha_not]
              simp [cdgaMul_zero_right]
            unfold listContract
            simp only [LinearMap.comp_apply, hhead, ih h₁.2 h₂.2, List.cons.injEq, true_and]
          · -- `b < a`, so `b ∉ a :: as`
            have hb_not : b ∉ a :: as := by
              intro hmem
              rcases List.mem_cons.mp hmem with rfl | has
              · exact lt_irrefl b hba
              · exact lt_irrefl b (lt_trans hba (h₁.1 b has))
            have hne : a :: as ≠ b :: bs := fun h => lt_irrefl b (List.cons.inj h |>.1 ▸ hba)
            unfold listProd
            rw [listContract_mul_qHat_of_notMem ψBasis hOdd hDeg hW1 hψ hb_not]
            simp only [Pi.smul_apply, smul_eq_mul,
              cdgaMul_wordOne_apply_empty (hW1 b), mul_zero, hne, ↓reduceIte]

theorem pairwise_lt_eq_of_mem_iff {M : ℕ} {L₁ L₂ : List (Fin M)}
    (h₁ : L₁.Pairwise (· < ·)) (h₂ : L₂.Pairwise (· < ·))
    (hmem : ∀ x : Fin M, x ∈ L₁ ↔ x ∈ L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
      cases L₂ with
      | nil => rfl
      | cons b bs =>
          exfalso
          exact List.not_mem_nil ((hmem b).mpr List.mem_cons_self)
  | cons a as ih =>
      cases L₂ with
      | nil =>
          exfalso
          exact List.not_mem_nil ((hmem a).mp List.mem_cons_self)
      | cons b bs =>
          rw [List.pairwise_cons] at h₁ h₂
          have hab : a = b := by
            have ha : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
            have hb : b ∈ a :: as := (hmem b).mpr List.mem_cons_self
            rcases List.mem_cons.mp ha with rfl | habs
            · rfl
            · rcases List.mem_cons.mp hb with rfl | hbas
              · rfl
              · exact absurd (lt_trans (h₁.1 b hbas) (h₂.1 a habs)) (lt_irrefl a)
          subst hab
          congr 1
          refine ih h₁.2 h₂.2 fun x => ?_
          by_cases hxa : x = a
          · subst hxa
            exact ⟨fun h => absurd (h₁.1 x h) (lt_irrefl x),
                   fun h => absurd (h₂.1 x h) (lt_irrefl x)⟩
          · constructor
            · intro hx
              exact (List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx))).resolve_left hxa
            · intro hx
              exact (List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx))).resolve_left hxa

/-- Canonical strictly increasing list of elements of `S : Finset (Fin M)`. -/
def sortedList {M : ℕ} (S : Finset (Fin M)) : List (Fin M) :=
  (List.finRange M).filter (fun x => decide (x ∈ S))

theorem sortedList_pairwise_lt {M : ℕ} (S : Finset (Fin M)) :
    (sortedList S).Pairwise (· < ·) :=
  List.Pairwise.filter _ (List.pairwise_lt_finRange M)

theorem mem_sortedList_iff {M : ℕ} (S : Finset (Fin M)) (x : Fin M) :
    x ∈ sortedList S ↔ x ∈ S := by
  simp [sortedList, List.mem_finRange]

theorem sortedList_inj {M : ℕ} {S₁ S₂ : Finset (Fin M)} :
    sortedList S₁ = sortedList S₂ ↔ S₁ = S₂ := by
  constructor
  · intro h
    ext x
    rw [← mem_sortedList_iff S₁, ← mem_sortedList_iff S₂, h]
  · intro h; subst h; rfl

theorem sortedList_toFinset {M : ℕ} (S : Finset (Fin M)) :
    (sortedList S).toFinset = S := by
  ext x
  simp [mem_sortedList_iff]

theorem sortedList_pair {M : ℕ} {a b : Fin M} (hab : a < b) :
    sortedList ({a, b} : Finset (Fin M)) = [a, b] := by
  refine pairwise_lt_eq_of_mem_iff (sortedList_pairwise_lt _) ?_ fun x => ?_
  · simp [hab]
  · simp [mem_sortedList_iff]

/-- Sorted exterior basis monomial `hatProd qHat S` (`S : Finset (Fin (dimLie s m))`). -/
def hatProd {s m : ℕ} (qHat : Fin (dimLie s m) → HalperinCDGA s m)
    (S : Finset (Fin (dimLie s m))) : HalperinCDGA s m :=
  listProd qHat (sortedList S)

/-- Sorted iterated contraction `hatContract ψBasis S` (`S : Finset (Fin (dimLie s m))`). -/
noncomputable def hatContract {s m : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    (S : Finset (Fin (dimLie s m))) : HalperinCDGA s m →ₗ[ℚ] HalperinCDGA s m :=
  listContract ψBasis (sortedList S)

theorem hatContract_hatProd_empty {s m : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    {qHat : Fin (dimLie s m) → HalperinCDGA s m}
    {deg : Fin (dimLie s m) → ℕ}
    (hOdd : ∀ b, Odd (deg b))
    (hDeg : ∀ b, qHat b ∈ cdgaDegSubmodule s m (deg b))
    (hW1 : ∀ b, qHat b ∈ wordOneSubmodule s m)
    (hψ : ∀ b i, ψBasis b i = qHat b {i})
    (S₁ S₂ : Finset (Fin (dimLie s m))) :
    hatContract ψBasis S₁ (hatProd qHat S₂) ∅ = if S₁ = S₂ then 1 else 0 := by
  unfold hatContract hatProd
  rw [listContract_listProd_empty ψBasis hOdd hDeg hW1 hψ
    (sortedList_pairwise_lt S₁) (sortedList_pairwise_lt S₂)]
  by_cases h : S₁ = S₂
  · subst h; simp
  · have hne : sortedList S₁ ≠ sortedList S₂ := mt sortedList_inj.mp h
    simp [h, hne]

theorem hatProd_mem_GC {s m r : ℕ}
    {G_C : (Fin r → ℤ) → Submodule ℚ (HalperinCDGA s m)}
    (hG : IsCDGAMultigrading G_C)
    {qHat : Fin (dimLie s m) → HalperinCDGA s m}
    {β : Fin (dimLie s m) → (Fin r → ℤ)}
    (hGC : ∀ a, qHat a ∈ G_C (β a))
    (S : Finset (Fin (dimLie s m))) :
    hatProd qHat S ∈ G_C (∑ a ∈ S, β a) := by
  have hlist : ∀ L : List (Fin (dimLie s m)),
      listProd qHat L ∈ G_C (L.map β).sum := by
    intro L
    induction L with
    | nil =>
        simpa [listProd] using cdgaMonomial_empty_mem_zero G_C hG
    | cons a as ih =>
        simpa [listProd] using hG.2.2.1 (β a) (as.map β).sum (hGC a) ih
  have hsum : ((sortedList S).map β).sum = ∑ a ∈ S, β a := by
    have hnd : (sortedList S).Nodup := (sortedList_pairwise_lt S).nodup
    rw [← List.sum_toFinset β hnd, sortedList_toFinset]
  rw [← hsum]
  exact hlist (sortedList S)

theorem hatProd_mem_deg {s m : ℕ}
    {qHat : Fin (dimLie s m) → HalperinCDGA s m}
    {deg : Fin (dimLie s m) → ℕ}
    (hDeg : ∀ a, qHat a ∈ cdgaDegSubmodule s m (deg a))
    (S : Finset (Fin (dimLie s m))) :
    hatProd qHat S ∈ cdgaDegSubmodule s m (∑ a ∈ S, deg a) := by
  have hlist : ∀ L : List (Fin (dimLie s m)),
      listProd qHat L ∈ cdgaDegSubmodule s m (L.map deg).sum := by
    intro L
    induction L with
    | nil =>
        simpa [listProd] using cdgaMonomial_mem_deg s m ∅
    | cons a as ih =>
        simpa [listProd] using cdgaMul_mem_deg (hDeg a) ih
  have hsum : ((sortedList S).map deg).sum = ∑ a ∈ S, deg a := by
    have hnd : (sortedList S).Nodup := (sortedList_pairwise_lt S).nodup
    rw [← List.sum_toFinset deg hnd, sortedList_toFinset]
  rw [← hsum]
  exact hlist (sortedList S)

theorem linearIndependent_hatProd {s m : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    {qHat : Fin (dimLie s m) → HalperinCDGA s m}
    {deg : Fin (dimLie s m) → ℕ}
    (hOdd : ∀ b, Odd (deg b))
    (hDeg : ∀ b, qHat b ∈ cdgaDegSubmodule s m (deg b))
    (hW1 : ∀ b, qHat b ∈ wordOneSubmodule s m)
    (hψ : ∀ b i, ψBasis b i = qHat b {i}) :
    LinearIndependent ℚ (hatProd qHat) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc S₁
  have h0 : hatContract ψBasis S₁ (∑ S₂ : Finset (Fin (dimLie s m)), c S₂ • hatProd qHat S₂) ∅ =
      0 := by
    rw [hc, map_zero, Pi.zero_apply]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    hatContract_hatProd_empty ψBasis hOdd hDeg hW1 hψ] at h0
  rw [Finset.sum_eq_single S₁] at h0
  · simpa using h0
  · intro S₂ _ hS₂; simp [Ne.symm hS₂]
  · intro hnot; exact absurd (Finset.mem_univ S₁) hnot

/-- Full exterior basis `hatBasis` of `HalperinCDGA s m` formed by sorted products `hatProd qHat S`. -/
noncomputable def hatBasis {s m : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    {qHat : Fin (dimLie s m) → HalperinCDGA s m}
    {deg : Fin (dimLie s m) → ℕ}
    (hOdd : ∀ b, Odd (deg b))
    (hDeg : ∀ b, qHat b ∈ cdgaDegSubmodule s m (deg b))
    (hW1 : ∀ b, qHat b ∈ wordOneSubmodule s m)
    (hψ : ∀ b i, ψBasis b i = qHat b {i}) :
    Module.Basis (Finset (Fin (dimLie s m))) ℚ (HalperinCDGA s m) :=
  let hli := linearIndependent_hatProd ψBasis hOdd hDeg hW1 hψ
  have htop : Submodule.span ℚ (Set.range (hatProd qHat)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, finrank_halperinCDGA, Fintype.card_finset, Fintype.card_fin]
  Module.Basis.mk hli (le_of_eq htop.symm)

@[simp] theorem hatBasis_apply {s m : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    {qHat : Fin (dimLie s m) → HalperinCDGA s m}
    {deg : Fin (dimLie s m) → ℕ}
    (hOdd : ∀ b, Odd (deg b))
    (hDeg : ∀ b, qHat b ∈ cdgaDegSubmodule s m (deg b))
    (hW1 : ∀ b, qHat b ∈ wordOneSubmodule s m)
    (hψ : ∀ b i, ψBasis b i = qHat b {i})
    (S : Finset (Fin (dimLie s m))) :
    hatBasis ψBasis hOdd hDeg hW1 hψ S = hatProd qHat S := by
  unfold hatBasis
  exact Module.Basis.mk_apply _ _ S

theorem hatBasis_repr_apply {s m : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    {qHat : Fin (dimLie s m) → HalperinCDGA s m}
    {deg : Fin (dimLie s m) → ℕ}
    (hOdd : ∀ b, Odd (deg b))
    (hDeg : ∀ b, qHat b ∈ cdgaDegSubmodule s m (deg b))
    (hW1 : ∀ b, qHat b ∈ wordOneSubmodule s m)
    (hψ : ∀ b i, ψBasis b i = qHat b {i})
    (x : HalperinCDGA s m) (S : Finset (Fin (dimLie s m))) :
    (hatBasis ψBasis hOdd hDeg hW1 hψ).repr x S = hatContract ψBasis S x ∅ := by
  let B := hatBasis ψBasis hOdd hDeg hW1 hψ
  conv_rhs => rw [← B.sum_repr x]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B, hatBasis_apply,
    hatContract_hatProd_empty ψBasis hOdd hDeg hW1 hψ]
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hTS; simp [Ne.symm hTS]
  · intro hnot; exact absurd (Finset.mem_univ S) hnot


/-! ## Section 4: Dual Lie Multigrading Transfer and CDGA Deficit Obstructions -/

theorem hatBasis_repr_eq_zero_of_weight_ne {s m r : ℕ}
    {G_C : (Fin r → ℤ) → Submodule ℚ (HalperinCDGA s m)}
    (hG : IsCDGAMultigrading G_C)
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    {qHat : Fin (dimLie s m) → HalperinCDGA s m}
    {β : Fin (dimLie s m) → (Fin r → ℤ)}
    {deg : Fin (dimLie s m) → ℕ}
    (hOdd : ∀ b, Odd (deg b))
    (hGC : ∀ b, qHat b ∈ G_C (β b))
    (hDeg : ∀ b, qHat b ∈ cdgaDegSubmodule s m (deg b))
    (hW1 : ∀ b, qHat b ∈ wordOneSubmodule s m)
    (hψ : ∀ b i, ψBasis b i = qHat b {i})
    {α : Fin r → ℤ} {x : HalperinCDGA s m} (hx : x ∈ G_C α)
    {S : Finset (Fin (dimLie s m))} (hS : (∑ a ∈ S, β a) ≠ α) :
    (hatBasis ψBasis hOdd hDeg hW1 hψ).repr x S = 0 := by
  let B := hatBasis ψBasis hOdd hDeg hW1 hψ
  have hx_eq : x = multiProj G_C hG.1 α (∑ T : Finset (Fin (dimLie s m)), B.repr x T • B T) := by
    rw [B.sum_repr x, multiProj_of_mem_same G_C hG.1 hx]
  have hproj : ∀ T : Finset (Fin (dimLie s m)),
      multiProj G_C hG.1 α (B T) = if (∑ a ∈ T, β a) = α then B T else 0 := by
    intro T
    have hmem : B T ∈ G_C (∑ a ∈ T, β a) := by
      change hatBasis ψBasis hOdd hDeg hW1 hψ T ∈ _
      rw [hatBasis_apply]
      exact hatProd_mem_GC hG hGC T
    by_cases hT : (∑ a ∈ T, β a) = α
    · rw [ite_eq_left_iff.mpr (fun h => absurd hT h)]
      exact multiProj_of_mem_same G_C hG.1 (hT ▸ hmem)
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hT)]
      exact multiProj_of_mem_ne G_C hG.1 hT hmem
  have hrepr := congrArg (fun y => B.repr y S) hx_eq
  rw [map_sum, map_sum] at hrepr
  simp_rw [map_smul, hproj] at hrepr
  rw [Finsupp.finsetSum_apply] at hrepr
  rw [Finset.sum_eq_single S] at hrepr
  · simp [hS] at hrepr
    exact hrepr
  · intro T _ hTS
    by_cases hT : (∑ a ∈ T, β a) = α
    · simp [hT, Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hTS)]
    · simp [hT]
  · intro hnot; exact absurd (Finset.mem_univ S) hnot

theorem hatBasis_repr_eq_zero_of_deg_ne {s m : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    {qHat : Fin (dimLie s m) → HalperinCDGA s m}
    {deg : Fin (dimLie s m) → ℕ}
    (hOdd : ∀ b, Odd (deg b))
    (hDeg : ∀ b, qHat b ∈ cdgaDegSubmodule s m (deg b))
    (hW1 : ∀ b, qHat b ∈ wordOneSubmodule s m)
    (hψ : ∀ b i, ψBasis b i = qHat b {i})
    {k : ℕ} {x : HalperinCDGA s m} (hx : x ∈ cdgaDegSubmodule s m k)
    {S : Finset (Fin (dimLie s m))} (hS : (∑ a ∈ S, deg a) ≠ k) :
    (hatBasis ψBasis hOdd hDeg hW1 hψ).repr x S = 0 := by
  let B := hatBasis ψBasis hOdd hDeg hW1 hψ
  have hx_eq : x = projCohomDeg s m k (∑ T : Finset (Fin (dimLie s m)), B.repr x T • B T) := by
    rw [B.sum_repr x, projCohomDeg_eq_self_of_mem hx]
  have hproj : ∀ T : Finset (Fin (dimLie s m)),
      projCohomDeg s m k (B T) = if (∑ a ∈ T, deg a) = k then B T else 0 := by
    intro T
    have hmem : B T ∈ cdgaDegSubmodule s m (∑ a ∈ T, deg a) := by
      change hatBasis ψBasis hOdd hDeg hW1 hψ T ∈ _
      rw [hatBasis_apply]
      exact hatProd_mem_deg hDeg T
    by_cases hT : (∑ a ∈ T, deg a) = k
    · rw [ite_eq_left_iff.mpr (fun h => absurd hT h)]
      exact projCohomDeg_eq_self_of_mem (hT ▸ hmem)
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hT)]
      ext U
      unfold projCohomDeg
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      by_cases hU : monomCohomDeg s m U = k
      · simp only [hU, ↓reduceIte]
        exact hmem U (by omega)
      · simp [hU]
  have hrepr := congrArg (fun y => B.repr y S) hx_eq
  rw [map_sum, map_sum] at hrepr
  simp_rw [map_smul, hproj] at hrepr
  rw [Finsupp.finsetSum_apply] at hrepr
  rw [Finset.sum_eq_single S] at hrepr
  · simp [hS] at hrepr
    exact hrepr
  · intro T _ hTS
    by_cases hT : (∑ a ∈ T, deg a) = k
    · simp [hT, Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hTS)]
    · simp [hT]
  · intro hnot; exact absurd (Finset.mem_univ S) hnot

theorem finrank_GC_inf_deg_eq_card {s m r : ℕ}
    {G_C : (Fin r → ℤ) → Submodule ℚ (HalperinCDGA s m)}
    (hG : IsCDGAMultigrading G_C)
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    {qHat : Fin (dimLie s m) → HalperinCDGA s m}
    {β : Fin (dimLie s m) → (Fin r → ℤ)}
    {deg : Fin (dimLie s m) → ℕ}
    (hOdd : ∀ b, Odd (deg b))
    (hGC : ∀ b, qHat b ∈ G_C (β b))
    (hDeg : ∀ b, qHat b ∈ cdgaDegSubmodule s m (deg b))
    (hW1 : ∀ b, qHat b ∈ wordOneSubmodule s m)
    (hψ : ∀ b i, ψBasis b i = qHat b {i})
    (α : Fin r → ℤ) (k : ℕ) :
    Module.finrank ℚ ↥(G_C α ⊓ cdgaDegSubmodule s m k) =
      ((Finset.univ : Finset (Finset (Fin (dimLie s m)))).filter
        (fun S => (∑ a ∈ S, β a) = α ∧ (∑ a ∈ S, deg a) = k)).card := by
  classical
  let B := hatBasis ψBasis hOdd hDeg hW1 hψ
  let FS := (Finset.univ : Finset (Finset (Fin (dimLie s m)))).filter
    (fun S => (∑ a ∈ S, β a) = α ∧ (∑ a ∈ S, deg a) = k)
  have hmem_FS : ∀ S : ↥FS, B S.1 ∈ G_C α ⊓ cdgaDegSubmodule s m k := by
    intro S
    rcases (Finset.mem_filter.mp S.2).2 with ⟨hw, hd⟩
    change hatBasis ψBasis hOdd hDeg hW1 hψ S.1 ∈ _
    rw [hatBasis_apply]
    exact ⟨hw ▸ hatProd_mem_GC hG hGC S.1, hd ▸ hatProd_mem_deg hDeg S.1⟩
  let eGC : (↥FS → ℚ) ≃ₗ[ℚ] ↥(G_C α ⊓ cdgaDegSubmodule s m k) :=
    { toFun := fun c => ⟨∑ S : ↥FS, c S • B S.1, Submodule.sum_mem _ fun S _ =>
        Submodule.smul_mem _ _ (hmem_FS S)⟩
      invFun := fun y S => B.repr y.1 S.1
      left_inv := fun c => by
        ext S
        simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
          Finsupp.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single S]
        · simp
        · intro T _ hTS
          have hne : T.1 ≠ S.1 := fun h => hTS (Subtype.ext h)
          rw [Finsupp.single_eq_of_ne (Ne.symm hne), mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ S) hnot
      right_inv := fun y => by
        apply Subtype.ext
        apply B.repr.injective
        ext S
        change (B.repr (∑ T : ↥FS, B.repr y.1 T.1 • B T.1)) S = B.repr y.1 S
        rw [map_sum, Finsupp.finsetSum_apply]
        by_cases hS : S ∈ FS
        · rw [Finset.sum_eq_single (⟨S, hS⟩ : ↥FS)]
          · simp [Module.Basis.repr_self]
          · intro T _ hTS
            have hne : T.1 ≠ S := fun h => hTS (Subtype.ext h)
            simp [Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hne)]
          · intro hnot; exact absurd (Finset.mem_univ (⟨S, hS⟩ : ↥FS)) hnot
        · have hzero : B.repr y.1 S = 0 := by
            rw [Finset.mem_filter] at hS
            by_cases hw : (∑ a ∈ S, β a) = α
            · have hd : (∑ a ∈ S, deg a) ≠ k := fun h => hS ⟨Finset.mem_univ S, hw, h⟩
              exact hatBasis_repr_eq_zero_of_deg_ne ψBasis hOdd hDeg hW1 hψ y.2.2 hd
            · exact hatBasis_repr_eq_zero_of_weight_ne hG ψBasis hOdd hGC hDeg hW1 hψ y.2.1 hw
          rw [hzero]
          apply Finset.sum_eq_zero
          intro T _
          have hne : T.1 ≠ S := fun h => hS (h ▸ T.2)
          simp [Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hne)]
      map_add' := fun c₁ c₂ => by
        apply Subtype.ext
        change (∑ S : ↥FS, (c₁ S + c₂ S) • B S.1) =
          (∑ S : ↥FS, c₁ S • B S.1) + (∑ S : ↥FS, c₂ S • B S.1)
        simp only [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        apply Subtype.ext
        change (∑ S : ↥FS, (r * c S) • B S.1) = r • (∑ S : ↥FS, c S • B S.1)
        simp only [mul_smul, Finset.smul_sum] }
  rw [← LinearEquiv.finrank_eq eGC, Module.finrank_pi, Fintype.card_coe]

theorem prod_one_sub_single_eq_sum {M r : ℕ} (β : Fin M → (Fin r → ℤ)) :
    ∏ a : Fin M, (1 - AddMonoidAlgebra.single (β a) (1 : ℤ)) =
      ∑ S : Finset (Fin M), AddMonoidAlgebra.single (∑ a ∈ S, β a) ((-1 : ℤ) ^ S.card) := by
  classical
  have hsub : ∀ α : Fin r → ℤ,
      (1 : AddMonoidAlgebra ℤ (Fin r → ℤ)) - AddMonoidAlgebra.single α (1 : ℤ) =
        1 + AddMonoidAlgebra.single α (-1 : ℤ) := by
    intro α
    have hneg : AddMonoidAlgebra.single α (-1 : ℤ) = -AddMonoidAlgebra.single α (1 : ℤ) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← AddMonoidAlgebra.single_add]
      simp
    rw [sub_eq_add_neg, hneg]
  suffices hA : ∀ A : Finset (Fin M),
      ∏ a ∈ A, (1 - AddMonoidAlgebra.single (β a) (1 : ℤ)) =
        ∑ S ∈ A.powerset, AddMonoidAlgebra.single (∑ a ∈ S, β a) ((-1 : ℤ) ^ S.card) by
    simpa [Finset.powerset_univ] using hA Finset.univ
  intro A
  refine Finset.induction_on A ?_ ?_
  · simp [AddMonoidAlgebra.one_def]
  · intro a A ha ih
    rw [Finset.prod_insert ha, ih, hsub (β a), add_mul, one_mul, Finset.mul_sum,
      Finset.powerset_insert]
    have hdisj : Disjoint A.powerset (A.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨S, _, rfl⟩
      exact ha ((Finset.mem_powerset.mp hT1) (Finset.mem_insert_self a S))
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · congr 1
      refine Finset.sum_congr rfl fun S hS => ?_
      have haS : a ∉ S := fun h => ha ((Finset.mem_powerset.mp hS) h)
      rw [AddMonoidAlgebra.single_mul_single, Finset.sum_insert haS,
        Finset.card_insert_of_notMem haS, pow_succ']
    · intro S₁ hS₁ S₂ hS₂ hEq
      have ha1 : a ∉ S₁ := fun h => ha ((Finset.mem_powerset.mp hS₁) h)
      have ha2 : a ∉ S₂ := fun h => ha ((Finset.mem_powerset.mp hS₂) h)
      have her := congrArg (fun T => T.erase a) hEq
      simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using her

theorem cdgaEulerPoly_eq_prod {s m r : ℕ}
    {G_C : (Fin r → ℤ) → Submodule ℚ (HalperinCDGA s m)}
    (hG : IsCDGAMultigrading G_C)
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    {qHat : Fin (dimLie s m) → HalperinCDGA s m}
    {β : Fin (dimLie s m) → (Fin r → ℤ)}
    {deg : Fin (dimLie s m) → ℕ}
    (hOdd : ∀ b, Odd (deg b))
    (hGC : ∀ b, qHat b ∈ G_C (β b))
    (hDeg : ∀ b, qHat b ∈ cdgaDegSubmodule s m (deg b))
    (hW1 : ∀ b, qHat b ∈ wordOneSubmodule s m)
    (hψ : ∀ b i, ψBasis b i = qHat b {i}) :
    cdgaEulerPoly G_C hG.1 =
      ∏ a : Fin (dimLie s m), (1 - AddMonoidAlgebra.single (β a) (1 : ℤ)) := by
  classical
  let B := hatBasis ψBasis hOdd hDeg hW1 hψ
  have hB_ne : ∀ S : Finset (Fin (dimLie s m)), hatProd qHat S ≠ 0 := by
    intro S h0
    have h1 : B.repr (B S) S = 0 := by
      have hBS : B S = 0 := by change hatBasis ψBasis hOdd hDeg hW1 hψ S = 0; rw [hatBasis_apply, h0]
      rw [hBS, map_zero, Finsupp.zero_apply]
    rw [Module.Basis.repr_self, Finsupp.single_eq_same] at h1
    norm_num at h1
  have hdeg_mem : ∀ S : Finset (Fin (dimLie s m)),
      (∑ a ∈ S, deg a) ∈ Finset.range (formalDim s m + 1) := by
    intro S
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_contra hgt
    apply hB_ne S
    ext U
    have hle := monomCohomDeg_le_formalDim s m U
    exact hatProd_mem_deg hDeg S U (by omega)
  have hw_mem : ∀ S : Finset (Fin (dimLie s m)),
      (∑ a ∈ S, β a) ∈ gradingSupport G_C hG.1 := by
    intro S
    rw [mem_gradingSupport_iff]
    intro hbot
    exact hB_ne S ((Submodule.mem_bot ℚ).mp (hbot ▸ hatProd_mem_GC hG hGC S))
  have hsign : ∀ S : Finset (Fin (dimLie s m)),
      (-1 : ℤ) ^ (∑ a ∈ S, deg a) = (-1 : ℤ) ^ S.card := by
    intro S
    refine Finset.induction_on S (by simp) fun a T ha ih => ?_
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, pow_add, ih, pow_succ']
    congr 1
    rcases hOdd a with ⟨t, ht⟩
    rw [ht, pow_add, pow_mul]
    norm_num
  have hchi : ∀ α : Fin r → ℤ,
      (∑ k ∈ Finset.range (formalDim s m + 1),
        (-1 : ℤ) ^ k * (Module.finrank ℚ ↥(G_C α ⊓ cdgaDegSubmodule s m k) : ℤ)) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin (dimLie s m)))).filter
          (fun S => (∑ a ∈ S, β a) = α),
        (-1 : ℤ) ^ S.card := by
    intro α
    let Fα := (Finset.univ : Finset (Finset (Fin (dimLie s m)))).filter
      (fun S => (∑ a ∈ S, β a) = α)
    have hcard_eq : ∀ k : ℕ,
        ((Finset.univ : Finset (Finset (Fin (dimLie s m)))).filter
          (fun S => (∑ a ∈ S, β a) = α ∧ (∑ a ∈ S, deg a) = k)) =
        Fα.filter (fun S => (∑ a ∈ S, deg a) = k) := by
      intro k; ext S; simp [Fα]
    simp_rw [finrank_GC_inf_deg_eq_card hG ψBasis hOdd hGC hDeg hW1 hψ α, hcard_eq]
    have hterm : ∀ k ∈ Finset.range (formalDim s m + 1),
        (-1 : ℤ) ^ k * (((Fα.filter (fun S => (∑ a ∈ S, deg a) = k)).card : ℕ) : ℤ) =
          ∑ S ∈ Fα.filter (fun S => (∑ a ∈ S, deg a) = k), (-1 : ℤ) ^ S.card := by
      intro k _
      calc (-1 : ℤ) ^ k * (((Fα.filter (fun S => (∑ a ∈ S, deg a) = k)).card : ℕ) : ℤ)
          = ∑ _S ∈ Fα.filter (fun S => (∑ a ∈ S, deg a) = k), (-1 : ℤ) ^ k := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ = ∑ S ∈ Fα.filter (fun S => (∑ a ∈ S, deg a) = k), (-1 : ℤ) ^ S.card := by
              refine Finset.sum_congr rfl fun S hS => ?_
              rw [← (Finset.mem_filter.mp hS).2, hsign S]
    rw [Finset.sum_congr rfl hterm]
    exact Finset.sum_fiberwise_of_maps_to (fun S _ => hdeg_mem S) (fun S => (-1 : ℤ) ^ S.card)
  rw [prod_one_sub_single_eq_sum]
  unfold cdgaEulerPoly
  simp_rw [hchi]
  have hsingle_sum : ∀ α ∈ gradingSupport G_C hG.1,
      AddMonoidAlgebra.single α
        (∑ S ∈ (Finset.univ : Finset (Finset (Fin (dimLie s m)))).filter
            (fun S => (∑ a ∈ S, β a) = α),
          (-1 : ℤ) ^ S.card) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin (dimLie s m)))).filter
          (fun S => (∑ a ∈ S, β a) = α),
        AddMonoidAlgebra.single (∑ a ∈ S, β a) ((-1 : ℤ) ^ S.card) := by
    intro α _
    let sh : ℤ →+ AddMonoidAlgebra ℤ (Fin r → ℤ) := AddMonoidAlgebra.singleAddHom α
    change sh _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    change AddMonoidAlgebra.single α _ = _
    rw [(Finset.mem_filter.mp hS).2]
  rw [Finset.sum_congr rfl hsingle_sum]
  exact Finset.sum_fiberwise_of_maps_to (fun S _ => hw_mem S)
    (fun S => AddMonoidAlgebra.single (∑ a ∈ S, β a) ((-1 : ℤ) ^ S.card))

/-- Dual basis `vBasis` of `GenIdx s m → ℚ` formed by `vDual ψBasis`. -/
noncomputable def vBasis {s m : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ)) :
    Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ) :=
  Module.Basis.mk (linearIndependent_vDual ψBasis) fun f _ => by
    rw [pi_eq_sum_vDual ψBasis f]
    exact Submodule.sum_mem _ fun c _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

@[simp] theorem vBasis_apply {s m : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    (a : Fin (dimLie s m)) :
    vBasis ψBasis a = vDual ψBasis a := by
  unfold vBasis
  exact Module.Basis.mk_apply _ _ a

theorem vBasis_repr_apply {s m : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    (f : GenIdx s m → ℚ) (c : Fin (dimLie s m)) :
    (vBasis ψBasis).repr f c = ∑ k : GenIdx s m, ψBasis c k * f k := by
  conv_lhs => rw [pi_eq_sum_vDual ψBasis f]
  simp_rw [← vBasis_apply ψBasis]
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single c]
  · simp
  · intro d _ hdc; rw [Finsupp.single_eq_of_ne (Ne.symm hdc), mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ c) hnot

/-- Dual basis `wBasis` of `HalperinLie s m` transporting `vBasis` across `(lieEquivPi s m).symm`. -/
noncomputable def wBasis {s m : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ)) :
    Module.Basis (Fin (dimLie s m)) ℚ (HalperinLie s m) :=
  (vBasis ψBasis).map (lieEquivPi s m).symm

theorem lieEquivPi_wBasis {s m : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    (a : Fin (dimLie s m)) :
    lieEquivPi s m (wBasis ψBasis a) = vDual ψBasis a := by
  unfold wBasis
  simp

theorem wBasis_repr_apply {s m : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    (x : HalperinLie s m) (c : Fin (dimLie s m)) :
    (wBasis ψBasis).repr x c = ∑ k : GenIdx s m, ψBasis c k * lieEquivPi s m x k := by
  unfold wBasis
  change (vBasis ψBasis).repr (lieEquivPi s m x) c = _
  exact vBasis_repr_apply ψBasis (lieEquivPi s m x) c

/-- Induced weight subspaces `dualLieGrading ψBasis β α = span_ℚ { wBasis a | β a = α }` on
`HalperinLie s m`. -/
noncomputable def dualLieGrading {s m r : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    (β : Fin (dimLie s m) → (Fin r → ℤ))
    (α : Fin r → ℤ) : Submodule ℚ (HalperinLie s m) :=
  Submodule.span ℚ
    ((wBasis ψBasis) ''
      ((Finset.univ : Finset (Fin (dimLie s m))).filter (fun a => β a = α) :
        Set (Fin (dimLie s m))))

theorem wBasis_repr_eq_zero_of_mem_dualLieGrading {s m r : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    (β : Fin (dimLie s m) → (Fin r → ℤ))
    {α : Fin r → ℤ} {x : HalperinLie s m} (hx : x ∈ dualLieGrading ψBasis β α)
    {a : Fin (dimLie s m)} (ha : β a ≠ α) :
    (wBasis ψBasis).repr x a = 0 := by
  let φ : HalperinLie s m →ₗ[ℚ] ℚ :=
    (Finsupp.lapply a).comp (wBasis ψBasis).repr.toLinearMap
  change x ∈ LinearMap.ker φ
  refine Submodule.span_le.mpr ?_ hx
  rintro _ ⟨b, hb, rfl⟩
  have hbα : β b = α := (Finset.mem_filter.mp hb).2
  have hba : b ≠ a := fun h => ha (h ▸ hbα)
  change (wBasis ψBasis).repr (wBasis ψBasis b) a = 0
  rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hba)]

theorem dualLieGrading_isInternal {s m r : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    (β : Fin (dimLie s m) → (Fin r → ℤ)) :
    DirectSum.IsInternal (dualLieGrading ψBasis β) := by
  classical
  let W := wBasis ψBasis
  let G_L := dualLieGrading ψBasis β
  refine ⟨?_, ?_⟩
  · -- Injectivity
    intro d₁ d₂ hEq
    have h0 : DirectSum.coeAddMonoidHom G_L (d₁ - d₂) = 0 := by
      rw [map_sub, hEq, sub_self]
    suffices hsub : d₁ - d₂ = 0 from sub_eq_zero.mp hsub
    let d := d₁ - d₂
    have hd_eq : d = ∑ γ ∈ d.support, DirectSum.of (fun δ => ↥(G_L δ)) γ (d γ) := by
      apply DFinsupp.ext
      intro δ
      rw [directSum_finset_sum_apply]
      by_cases hδ : δ ∈ d.support
      · rw [Finset.sum_eq_single δ]
        · simp
        · intro γ _ hγδ; exact DirectSum.of_eq_of_ne _ _ _ hγδ.symm
        · intro hnot; exact absurd hδ hnot
      · rw [DFinsupp.notMem_support_iff.mp hδ]
        symm
        apply Finset.sum_eq_zero
        intro γ hγ
        exact DirectSum.of_eq_of_ne _ _ _ (fun h => hδ (h ▸ hγ))
    have hsum0 : ∑ γ ∈ d.support, (d γ).1 = 0 := by
      have hcoe : DirectSum.coeAddMonoidHom G_L d = ∑ γ ∈ d.support, (d γ).1 := by
        conv_lhs => rw [hd_eq]
        rw [map_sum]
        refine Finset.sum_congr rfl fun γ _ => DirectSum.coeAddMonoidHom_of _ _ _
      rw [← hcoe, h0]
    change d = 0
    apply DFinsupp.ext
    intro α
    rw [DFinsupp.zero_apply]
    apply Subtype.ext
    apply W.repr.injective
    ext a
    simp only [ZeroMemClass.coe_zero, map_zero, Finsupp.zero_apply]
    by_cases ha : β a = α
    · have hrepr0 : W.repr (∑ γ ∈ d.support, (d γ).1) a = 0 := by
        rw [hsum0, map_zero, Finsupp.zero_apply]
      rw [map_sum, Finsupp.finsetSum_apply] at hrepr0
      by_cases hmem : α ∈ d.support
      · rw [Finset.sum_eq_single α] at hrepr0
        · exact hrepr0
        · intro γ _ hγα
          exact wBasis_repr_eq_zero_of_mem_dualLieGrading ψBasis β (d γ).2 (ha.symm ▸ hγα.symm)
        · intro hnot; exact absurd hmem hnot
      · have hd0 : d α = 0 := DFinsupp.notMem_support_iff.mp hmem
        rw [hd0]; simp
    · exact wBasis_repr_eq_zero_of_mem_dualLieGrading ψBasis β (d α).2 ha
  · -- Surjectivity
    intro x
    refine ⟨∑ a : Fin (dimLie s m),
      DirectSum.of (fun α => ↥(G_L α)) (β a)
        ⟨W.repr x a • W a, Submodule.smul_mem _ _
          (Submodule.subset_span ⟨a, Finset.mem_coe.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩), rfl⟩)⟩, ?_⟩
    rw [map_sum]
    conv_rhs => rw [← W.sum_repr x]
    refine Finset.sum_congr rfl fun a _ => DirectSum.coeAddMonoidHom_of _ _ _

theorem finrank_dualLieGrading {s m r : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    (β : Fin (dimLie s m) → (Fin r → ℤ))
    (α : Fin r → ℤ) :
    Module.finrank ℚ ↥(dualLieGrading ψBasis β α) =
      ((Finset.univ : Finset (Fin (dimLie s m))).filter (fun a => β a = α)).card := by
  classical
  let W := wBasis ψBasis
  let Fα := (Finset.univ : Finset (Fin (dimLie s m))).filter (fun a => β a = α)
  let eGL : (↥Fα → ℚ) ≃ₗ[ℚ] ↥(dualLieGrading ψBasis β α) :=
    { toFun := fun c =>
        ⟨∑ a : ↥Fα, c a • W a.1, Submodule.sum_mem _ fun a _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨a.1, Finset.mem_coe.mpr a.2, rfl⟩)⟩
      invFun := fun y a => W.repr y.1 a.1
      left_inv := fun c => by
        ext a
        simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
          Finsupp.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba
          have hne : b.1 ≠ a.1 := fun h => hba (Subtype.ext h)
          rw [Finsupp.single_eq_of_ne (Ne.symm hne), mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ a) hnot
      right_inv := fun y => by
        apply Subtype.ext
        apply W.repr.injective
        ext a
        change (W.repr (∑ b : ↥Fα, W.repr y.1 b.1 • W b.1)) a = W.repr y.1 a
        rw [map_sum, Finsupp.finsetSum_apply]
        by_cases ha : β a = α
        · have hmem : a ∈ Fα := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
          rw [Finset.sum_eq_single (⟨a, hmem⟩ : ↥Fα)]
          · simp [Module.Basis.repr_self]
          · intro b _ hba
            have hne : b.1 ≠ a := fun h => hba (Subtype.ext h)
            simp [Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hne)]
          · intro hnot; exact absurd (Finset.mem_univ (⟨a, hmem⟩ : ↥Fα)) hnot
        · rw [wBasis_repr_eq_zero_of_mem_dualLieGrading ψBasis β y.2 ha]
          apply Finset.sum_eq_zero
          intro b _
          have hne : b.1 ≠ a := fun h => ha (h ▸ (Finset.mem_filter.mp b.2).2)
          simp [Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hne)]
      map_add' := fun c₁ c₂ => by
        apply Subtype.ext
        change (∑ a : ↥Fα, (c₁ a + c₂ a) • W a.1) =
          (∑ a : ↥Fα, c₁ a • W a.1) + (∑ a : ↥Fα, c₂ a • W a.1)
        simp only [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        apply Subtype.ext
        change (∑ a : ↥Fα, (r * c a) • W a.1) = r • (∑ a : ↥Fα, c a • W a.1)
        simp only [mul_smul, Finset.smul_sum] }
  rw [← LinearEquiv.finrank_eq eGL, Module.finrank_pi, Fintype.card_coe]

theorem eulerPoly_dualLieGrading_eq_prod {s m r : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    (β : Fin (dimLie s m) → (Fin r → ℤ)) :
    eulerPoly (dualLieGrading ψBasis β) (dualLieGrading_isInternal ψBasis β) =
      ∏ a : Fin (dimLie s m), (1 - AddMonoidAlgebra.single (β a) (1 : ℤ)) := by
  classical
  let hInt := dualLieGrading_isInternal ψBasis β
  have hsupp : gradingSupport (dualLieGrading ψBasis β) hInt =
      (Finset.univ : Finset (Fin (dimLie s m))).image β := by
    ext α
    rw [mem_gradingSupport_iff, Finset.mem_image]
    constructor
    · intro hne
      by_contra hno
      apply hne
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      apply (wBasis ψBasis).repr.injective
      ext a
      rw [map_zero, Finsupp.zero_apply]
      exact wBasis_repr_eq_zero_of_mem_dualLieGrading ψBasis β hx
        (fun h => hno ⟨a, Finset.mem_univ a, h⟩)
    · rintro ⟨a, _, rfl⟩
      intro hbot
      have hmem : wBasis ψBasis a ∈ dualLieGrading ψBasis β (β a) :=
        Submodule.subset_span ⟨a, Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩), rfl⟩
      have h0 : wBasis ψBasis a = 0 := (Submodule.mem_bot ℚ).mp (hbot ▸ hmem)
      have h1 : (wBasis ψBasis).repr (wBasis ψBasis a) a = 0 := by
        rw [h0, map_zero, Finsupp.zero_apply]
      rw [Module.Basis.repr_self, Finsupp.single_eq_same] at h1
      norm_num at h1
  unfold eulerPoly
  rw [hsupp]
  simp_rw [finrank_dualLieGrading ψBasis β]
  have hpow : ∀ α ∈ (Finset.univ : Finset (Fin (dimLie s m))).image β,
      (1 - AddMonoidAlgebra.single α (1 : ℤ)) ^
          ((Finset.univ : Finset (Fin (dimLie s m))).filter (fun a => β a = α)).card =
        ∏ a ∈ (Finset.univ : Finset (Fin (dimLie s m))).filter (fun a => β a = α),
          (1 - AddMonoidAlgebra.single (β a) (1 : ℤ)) := by
    intro α _
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.mp ha).2]
  rw [Finset.prod_congr rfl hpow]
  exact Finset.prod_fiberwise_of_maps_to
    (fun a ha => Finset.mem_image_of_mem β ha)
    (fun a => 1 - AddMonoidAlgebra.single (β a) (1 : ℤ))

theorem contract_two_genQuadDiff_empty (s m : ℕ) (i j k : GenIdx s m) :
    cdgaContract s m j (cdgaContract s m i (genQuadDiff s m k)) ∅ =
      -structConst s m i j k := by
  have hsingle_op : ∀ (r t : GenIdx s m),
      cdgaContract s m r (cdgaMonomial s m {t}) =
        if r = t then cdgaMonomial s m ∅ else 0 := by
    intro r t
    rw [cdgaContract_monomial]
    by_cases hrt : r = t
    · subst hrt; simp
    · simp [Finset.mem_singleton, hrt]
  have hsingle_empty : ∀ (r t : GenIdx s m),
      cdgaContract s m r (cdgaMonomial s m {t}) ∅ = if r = t then 1 else 0 := by
    intro r t
    rw [hsingle_op]
    by_cases hrt : r = t <;> simp [hrt, cdgaMonomial]
  have hpair : ∀ (p q : GenIdx s m),
      cdgaContract s m j
        (cdgaContract s m i (cdgaMul (cdgaMonomial s m {p}) (cdgaMonomial s m {q}))) ∅ =
      (if i = p then if j = q then (1 : ℚ) else 0 else 0) -
      (if i = q then if j = p then (1 : ℚ) else 0 else 0) := by
    intro p q
    rw [cdgaContract_mul_monomial, Finset.card_singleton, pow_one, neg_one_smul,
      map_add, map_neg, Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg, hsingle_op i p,
      hsingle_op i q]
    congr 1
    · by_cases hip : i = p
      · simp [hip, cdgaMul_one_left, hsingle_empty]
      · simp [hip, cdgaMul_zero_left]
    · by_cases hiq : i = q
      · simp [hiq, cdgaMul_one_right, hsingle_empty]
      · simp [hiq, cdgaMul_zero_right]
  unfold genQuadDiff
  simp only [map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hpair, mul_sub,
    Finset.sum_sub_distrib]
  have h1 : (∑ p : GenIdx s m, ∑ q : GenIdx s m,
      structConst s m p q k * (if i = p then if j = q then (1 : ℚ) else 0 else 0)) =
      structConst s m i j k := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro q _ hqj; simp [Ne.symm hqj]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    · intro p _ hpi; simp [Ne.symm hpi]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have h2 : (∑ p : GenIdx s m, ∑ q : GenIdx s m,
      structConst s m p q k * (if i = q then if j = p then (1 : ℚ) else 0 else 0)) =
      structConst s m j i k := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro q _ hqi; simp [Ne.symm hqi]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    · intro p _ hpj
      apply Finset.sum_eq_zero
      intro q _
      by_cases hiq : i = q
      · simp [hiq, Ne.symm hpj]
      · simp [hiq]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  rw [h1, h2, structConst_swap s m i j k]
  ring

theorem dualContract_two_cdgaDiff_qHat_empty {s m : ℕ}
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    {qHat : Fin (dimLie s m) → HalperinCDGA s m}
    (hW1 : ∀ b, qHat b ∈ wordOneSubmodule s m)
    (hψ : ∀ b i, ψBasis b i = qHat b {i})
    (a b c : Fin (dimLie s m)) :
    dualContract ψBasis b (dualContract ψBasis a (cdgaDiff s m (qHat c))) ∅ =
      -∑ k : GenIdx s m, ψBasis c k * lieEquivPi s m ⁅wBasis ψBasis a, wBasis ψBasis b⁆ k := by
  have hw_expand : ∀ d : Fin (dimLie s m),
      wBasis ψBasis d = ∑ i : GenIdx s m, vDual ψBasis d i • lieStdBasis s m i := by
    intro d
    conv_lhs => rw [← (lieStdBasis s m).sum_repr (wBasis ψBasis d)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hr : (lieStdBasis s m).repr (wBasis ψBasis d) i =
        lieEquivPi s m (wBasis ψBasis d) i := rfl
    rw [hr, lieEquivPi_wBasis]
  have hbracket_k : ∀ k : GenIdx s m,
      lieEquivPi s m ⁅wBasis ψBasis a, wBasis ψBasis b⁆ k =
        ∑ i : GenIdx s m, ∑ j : GenIdx s m,
          vDual ψBasis a i * vDual ψBasis b j * structConst s m i j k := by
    intro k
    change (lieStdBasis s m).repr ⁅wBasis ψBasis a, wBasis ψBasis b⁆ k = _
    conv_lhs => rw [hw_expand a]
    simp only [sum_lie, smul_lie, map_sum, map_smul, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [hw_expand b]
    simp only [lie_sum, lie_smul, map_sum, map_smul, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold structConst
    ring
  have hdiff_c : cdgaDiff s m (qHat c) =
      ∑ k : GenIdx s m, ψBasis c k • genQuadDiff s m k := by
    conv_lhs => rw [wordOne_eq_sum_singleton (hW1 c)]
    simp only [map_sum, map_smul, cdgaDiff_singleton, hψ c]
  rw [hdiff_c]
  unfold dualContract
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, contract_two_genQuadDiff_empty]
  simp_rw [hbracket_k, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring

theorem dualLieGrading_isLieMultigrading {s m r : ℕ}
    {G_C : (Fin r → ℤ) → Submodule ℚ (HalperinCDGA s m)}
    (hG : IsCDGAMultigrading G_C)
    (ψBasis : Module.Basis (Fin (dimLie s m)) ℚ (GenIdx s m → ℚ))
    {qHat : Fin (dimLie s m) → HalperinCDGA s m}
    {β : Fin (dimLie s m) → (Fin r → ℤ)}
    {deg : Fin (dimLie s m) → ℕ}
    (hOdd : ∀ b, Odd (deg b))
    (hGC : ∀ b, qHat b ∈ G_C (β b))
    (hDeg : ∀ b, qHat b ∈ cdgaDegSubmodule s m (deg b))
    (hW1 : ∀ b, qHat b ∈ wordOneSubmodule s m)
    (hψ : ∀ b i, ψBasis b i = qHat b {i}) :
    IsLieMultigrading (dualLieGrading ψBasis β) := by
  classical
  refine ⟨dualLieGrading_isInternal ψBasis β, ?_⟩
  let W := wBasis ψBasis
  let B := hatBasis ψBasis hOdd hDeg hW1 hψ
  -- Step 1: vanishes on `(a, b, c)` whenever `a < b` and `β a + β b ≠ β c`
  have hlt_zero : ∀ {a b c : Fin (dimLie s m)},
      a < b → β a + β b ≠ β c → W.repr ⁅W a, W b⁆ c = 0 := by
    intro a b c hab hne
    have hω_mem : cdgaDiff s m (qHat c) ∈ G_C (β c) := hG.2.2.2 (β c) (hGC c)
    have hw_pair : (∑ d ∈ ({a, b} : Finset (Fin (dimLie s m))), β d) ≠ β c := by
      have hne_ab : a ≠ b := ne_of_lt hab
      rwa [Finset.sum_pair hne_ab]
    have hrepr0 : B.repr (cdgaDiff s m (qHat c)) {a, b} = 0 :=
      hatBasis_repr_eq_zero_of_weight_ne hG ψBasis hOdd hGC hDeg hW1 hψ hω_mem hw_pair
    rw [hatBasis_repr_apply ψBasis hOdd hDeg hW1 hψ] at hrepr0
    have hsort : hatContract ψBasis {a, b} (cdgaDiff s m (qHat c)) =
        dualContract ψBasis b (dualContract ψBasis a (cdgaDiff s m (qHat c))) := by
      unfold hatContract
      rw [sortedList_pair hab]
      rfl
    rw [hsort, dualContract_two_cdgaDiff_qHat_empty ψBasis hW1 hψ a b c] at hrepr0
    rw [wBasis_repr_apply]
    linarith
  -- Step 2: vanishes on all `(a, b, c)` whenever `β a + β b ≠ β c`
  have hall_zero : ∀ (a b c : Fin (dimLie s m)),
      β a + β b ≠ β c → W.repr ⁅W a, W b⁆ c = 0 := by
    intro a b c hne
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact hlt_zero hab hne
    · simp
    · have hne' : β b + β a ≠ β c := by rwa [add_comm]
      have h0 := hlt_zero hba hne'
      rw [← lie_skew (W a) (W b), map_neg, Finsupp.neg_apply, h0, neg_zero]
  -- Step 3: bracket of basis vectors `⁅W a, W b⁆ ∈ dualLieGrading (β a + β b)`
  have hbasis_lie : ∀ (a b : Fin (dimLie s m)),
      ⁅W a, W b⁆ ∈ dualLieGrading ψBasis β (β a + β b) := by
    intro a b
    rw [← W.sum_repr ⁅W a, W b⁆]
    refine Submodule.sum_mem _ fun c _ => ?_
    by_cases hc : β a + β b = β c
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, ?_, rfl⟩)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc.symm⟩)
    · rw [hall_zero a b c hc, zero_smul]
      exact Submodule.zero_mem _
  -- Step 4: extend to arbitrary homogeneous elements in `dualLieGrading α` and `dualLieGrading γ`
  intro α γ x hx y hy
  have hx_sum : x = ∑ a ∈ (Finset.univ : Finset (Fin (dimLie s m))).filter (fun a => β a = α),
      W.repr x a • W a := by
    conv_lhs => rw [← W.sum_repr x]
    rw [← Finset.sum_subset (Finset.filter_subset (fun a => β a = α) Finset.univ)]
    intro a _ hnot
    have hne : β a ≠ α := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
    rw [wBasis_repr_eq_zero_of_mem_dualLieGrading ψBasis β hx hne, zero_smul]
  have hy_sum : y = ∑ b ∈ (Finset.univ : Finset (Fin (dimLie s m))).filter (fun b => β b = γ),
      W.repr y b • W b := by
    conv_lhs => rw [← W.sum_repr y]
    rw [← Finset.sum_subset (Finset.filter_subset (fun b => β b = γ) Finset.univ)]
    intro b _ hnot
    have hne : β b ≠ γ := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
    rw [wBasis_repr_eq_zero_of_mem_dualLieGrading ψBasis β hy hne, zero_smul]
  rw [hx_sum, hy_sum, sum_lie]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [lie_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [smul_lie, lie_smul]
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
  have hα : β a = α := (Finset.mem_filter.mp ha).2
  have hγ : β b = γ := (Finset.mem_filter.mp hb).2
  rw [← hα, ← hγ]
  exact hbasis_lie a b

/-- **Augmentation-Filtration Indecomposables Multigrading Transfer**:
Every compatible `ℤ^r`-multigrading `G_C` of the minimal Sullivan exterior CDGA
`(HalperinCDGA s m, cdgaDiff s m)` induces a dual internal Lie `ℤ^r`-multigrading `G_L` on
`HalperinLie s m` with identical multivariable Laurent Euler polynomial. -/
theorem cdgaMultigrading_induces_lieMultigrading {s m r : ℕ}
    (G_C : (Fin r → ℤ) → Submodule ℚ (HalperinCDGA s m))
    (hG : IsCDGAMultigrading G_C) :
    ∃ (G_L : (Fin r → ℤ) → Submodule ℚ (HalperinLie s m))
      (hGL : IsLieMultigrading G_L),
      cdgaEulerPoly G_C hG.1 = eulerPoly G_L hGL.1 := by
  rcases exists_homogeneous_wordOne_basis G_C hG with
    ⟨qHat, β, deg, ψBasis, hOdd, hGC, hDeg, hW1, hψ⟩
  refine ⟨dualLieGrading ψBasis β,
    dualLieGrading_isLieMultigrading hG ψBasis hOdd hGC hDeg hW1 hψ, ?_⟩
  rw [cdgaEulerPoly_eq_prod hG ψBasis hOdd hGC hDeg hW1 hψ,
    eulerPoly_dualLieGrading_eq_prod ψBasis β]

/-- **All-Multigrading Euler `ℓ₁` Dichotomy on `HalperinCDGA s m`**:
For `2 ≤ s` and `2 * s + 3 ≤ m`, every compatible `ℤ^r`-multigrading `G_C` of
`(HalperinCDGA s m, cdgaDiff s m)` satisfies
`laurentL1Norm (cdgaEulerPoly G_C hG.1) = 0 ∨ laurentL1Norm (cdgaEulerPoly G_C hG.1) = polyL1Norm (univariateEulerPoly s m)`. -/
theorem cdgaEulerPoly_norm_of_cdgaMultigrading {s m r : ℕ}
    (hs : 2 ≤ s) (hm : 2 * s + 3 ≤ m)
    (G_C : (Fin r → ℤ) → Submodule ℚ (HalperinCDGA s m))
    (hG : IsCDGAMultigrading G_C) :
    (laurentL1Norm (cdgaEulerPoly G_C hG.1) = 0 ∨
      laurentL1Norm (cdgaEulerPoly G_C hG.1) = polyL1Norm (univariateEulerPoly s m)) ∧
    laurentL1Norm (cdgaEulerPoly G_C hG.1) ≤ polyL1Norm (univariateEulerPoly s m) := by
  rcases cdgaMultigrading_induces_lieMultigrading G_C hG with ⟨G_L, hGL, hEq⟩
  rw [hEq]
  have hlie := eulerPoly_norm_of_lieMultigrading hs hm G_L hGL
  exact ⟨hlie.1, hlie.2.2⟩

/-- **Finite `(5, 15)` All-Multigrading Strict Deficit on `HalperinCDGA 5 15`**:
For *every* `r : ℕ` and *every* compatible `ℤ^r`-multigrading `G_C` of `(HalperinCDGA 5 15, cdgaDiff 5 15)`,
`laurentL1Norm (cdgaEulerPoly G_C hG.1) < 2 ^ dim_ℚ Z(HalperinLie 5 15)`. -/
theorem cdgaMultigrading_deficit_five_fifteen {r : ℕ}
    (G_C : (Fin r → ℤ) → Submodule ℚ (HalperinCDGA 5 15))
    (hG : IsCDGAMultigrading G_C) :
    laurentL1Norm (cdgaEulerPoly G_C hG.1) <
      2 ^ Module.finrank ℚ (LieAlgebra.center ℚ (HalperinLie 5 15)) := by
  rcases cdgaMultigrading_induces_lieMultigrading G_C hG with ⟨G_L, hGL, hEq⟩
  rw [hEq]
  exact lieMultigrading_deficit_five_fifteen G_L hGL

/-- **Infinite-Family `(h², 4 h³ - h²)` All-Multigrading Exponential Deficit on `HalperinCDGA` (`h ≥ 3`)**:
For every `h ≥ 3`, every `r : ℕ`, and every compatible `ℤ^r`-multigrading `G_C` of
`HalperinCDGA (h ^ 2) (4 * h ^ 3 - h ^ 2)`,
`(laurentL1Norm (cdgaEulerPoly G_C hG.1) : ℝ) ≤ exp (-(1 / 800) * z) * 2 ^ z`
where `z = dim_ℚ Z(HalperinLie (h ^ 2) (4 * h ^ 3 - h ^ 2))`. -/
theorem infinite_family_cdgaMultigrading_exponential_deficit {h r : ℕ} (hh : 3 ≤ h)
    (G_C : (Fin r → ℤ) → Submodule ℚ (HalperinCDGA (h ^ 2) (4 * h ^ 3 - h ^ 2)))
    (hG : IsCDGAMultigrading G_C) :
    let z := Module.finrank ℚ
      (LieAlgebra.center ℚ (HalperinLie (h ^ 2) (4 * h ^ 3 - h ^ 2)))
    (laurentL1Norm (cdgaEulerPoly G_C hG.1) : ℝ) ≤
      Real.exp (-(1 / 800 : ℝ) * (z : ℝ)) * (2 : ℝ) ^ z := by
  intro z
  rcases cdgaMultigrading_induces_lieMultigrading G_C hG with ⟨G_L, hGL, hEq⟩
  rw [hEq]
  exact infinite_family_lieMultigrading_exponential_deficit hh G_L hGL

end TruthMines.HalperinToralRank
