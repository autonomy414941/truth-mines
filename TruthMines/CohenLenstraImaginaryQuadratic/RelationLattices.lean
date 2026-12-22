module

public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TruthMines.CohenLenstraImaginaryQuadratic.RadicandDensity

/-!
# Pontryagin duality, homomorphism moments, units, and relation-lattice parametrization

This module establishes the algebraic and ideal-theoretic bridge from imaginary quadratic surjection
moments `imagQuadSurjMoment H X` to injective class-group embeddings, unconstrained homomorphism
moments, and principal-ideal relation-lattice counting across all finite abelian `p`-groups `H`:

1. **Pontryagin duality (`surjCount_eq_injCount` & `card_hom_comm`)**: for every pair of finite
   commutative groups `C` and `H`, `|Hom(C, H)| = |Hom(H, C)|` and `|Surj(C, H)| = |Inj(H, C)|`.
2. **Homomorphism-moment equivalence (`surjectionMomentsConjecture_iff_homMoments`)**: across all
   finite abelian `p`-groups `H`, `imagQuadSurjMoment H X → 1` holds for all `H` if and only if
   the average of `|Hom(H, Cl(𝓞_{ℚ(√d)}))|` converges to `|Subgroup H|` for all `H` (in particular,
   to `2` when `H = C_p`).
3. **Unit group of `𝓞 (ℚ(√d))` (`imagQuadUnit_eq_one_or_neg_one`, `card_imagQuadUnits_eq_two`)**:
   for every negative squarefree `d ∉ {-1, -3}` (equivalently `4 < imagQuadAbsDiscr d`),
   `(𝓞 (ℚ(√d)))ˣ = {1, -1}` has cardinality `2`.
4. **All-`H` principal-ideal relation-lattice parametrization**: for every presentation of a finite
   commutative group `H` by `N` generators and `N` basis relations `R : Fin N → Fin N → ℤ` and every
   negative squarefree `d ∉ {-1, -3}`, `2 ^ N * imagQuadClassHomCount H d` (resp.
   `2 ^ N * imagQuadClassSurjCount H d`) equals the exact count of `(c, α)` (resp. injective
   `(c, α)`) satisfying the `N` principal-ideal relations `∏_i σ(c_i)^{R_{j,i}} = (α_j)`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.CohenLenstraImaginaryQuadratic

open Filter Topology
open scoped nonZeroDivisors

/-! ### Section 1: Pontryagin duality for homomorphisms and surjections vs. injections -/

/-- Number of injective group homomorphisms `H →* C`. -/
noncomputable def injCount (H C : Type*) [Group H] [Group C] : ℕ :=
  Nat.card {f : H →* C // Function.Injective f}

/-- Equivalence of injective homomorphism types induced by group isomorphisms. -/
def injEquivOfMulEquiv {H₁ H₂ C₁ C₂ : Type*} [Group H₁] [Group H₂] [Group C₁] [Group C₂]
    (eH : H₁ ≃* H₂) (eC : C₁ ≃* C₂) :
    {f : H₁ →* C₁ // Function.Injective f} ≃ {g : H₂ →* C₂ // Function.Injective g} where
  toFun f :=
    ⟨eC.toMonoidHom.comp (f.1.comp eH.symm.toMonoidHom),
      eC.injective.comp (f.2.comp eH.symm.injective)⟩
  invFun g :=
    ⟨eC.symm.toMonoidHom.comp (g.1.comp eH.toMonoidHom),
      eC.symm.injective.comp (g.2.comp eH.injective)⟩
  left_inv f := Subtype.ext (MonoidHom.ext fun _ => by simp)
  right_inv g := Subtype.ext (MonoidHom.ext fun _ => by simp)

/-- `injCount` is invariant under group isomorphisms in both arguments. -/
theorem injCount_congr {H₁ H₂ C₁ C₂ : Type*} [Group H₁] [Group H₂] [Group C₁] [Group C₂]
    (eH : H₁ ≃* H₂) (eC : C₁ ≃* C₂) :
    injCount H₁ C₁ = injCount H₂ C₂ :=
  Nat.card_congr (injEquivOfMulEquiv eH eC)

/-- Contravariant character-transpose map `(C →* H) →* ((H →* ℂˣ) →* (C →* ℂˣ))`. -/
def charTransposeHom (C H : Type*) [CommGroup C] [CommGroup H] :
    (C →* H) →* ((H →* ℂˣ) →* (C →* ℂˣ)) where
  toFun f :=
    { toFun := fun ψ => ψ.comp f
      map_one' := MonoidHom.ext fun _ => rfl
      map_mul' := fun _ _ => MonoidHom.ext fun _ => rfl }
  map_one' := MonoidHom.ext fun ψ => MonoidHom.ext fun _ => map_one ψ
  map_mul' f₁ f₂ := MonoidHom.ext fun ψ => MonoidHom.ext fun c => map_mul ψ (f₁ c) (f₂ c)

@[simp] theorem charTransposeHom_apply {C H : Type*} [CommGroup C] [CommGroup H]
    (f : C →* H) (ψ : H →* ℂˣ) (c : C) :
    charTransposeHom C H f ψ c = ψ (f c) := rfl

/-- Double-duality isomorphism `(C →* H) ≃* ((H →* ℂˣ) →* (C →* ℂˣ))` for finite commutative
groups `C` and `H`. -/
noncomputable def charTransposeMulEquiv (C H : Type*)
    [CommGroup C] [Finite C] [CommGroup H] [Finite H] :
    (C →* H) ≃* ((H →* ℂˣ) →* (C →* ℂˣ)) := by
  let eH : ((H →* ℂˣ) →* ℂˣ) ≃* H := CommGroup.monoidHomMonoidHomEquiv H ℂ
  refine
    { toFun := charTransposeHom C H
      invFun := fun g =>
        { toFun := fun c =>
            eH
              { toFun := fun ψ => g ψ c
                map_one' := by
                  change (g 1) c = 1
                  rw [map_one]
                  rfl
                map_mul' := fun ψ₁ ψ₂ => by
                  change (g (ψ₁ * ψ₂)) c = (g ψ₁) c * (g ψ₂) c
                  rw [map_mul]
                  rfl }
          map_one' := by
            have h1 :
                ({ toFun := fun ψ : H →* ℂˣ => g ψ 1
                   map_one' := by change (g 1) 1 = 1; rw [map_one]
                   map_mul' := fun ψ₁ ψ₂ => by
                     change (g (ψ₁ * ψ₂)) 1 = (g ψ₁) 1 * (g ψ₂) 1; rw [map_mul]; rfl } :
                  (H →* ℂˣ) →* ℂˣ) = 1 :=
              MonoidHom.ext fun ψ => map_one (g ψ)
            rw [h1, map_one]
          map_mul' := fun c₁ c₂ => by
            rw [← map_mul eH]
            congr 1
            refine MonoidHom.ext fun ψ => ?_
            exact map_mul (g ψ) c₁ c₂ }
      left_inv := fun f => by
        ext c
        apply (CommGroup.forall_apply_eq_apply_iff H (M := ℂ)).mp
        intro ψ
        exact CommGroup.apply_monoidHomMonoidHomEquiv ℂ ψ _
      right_inv := fun g => by
        refine MonoidHom.ext fun ψ => MonoidHom.ext fun c => ?_
        exact CommGroup.apply_monoidHomMonoidHomEquiv ℂ ψ _
      map_mul' := (charTransposeHom C H).map_mul' }

/-- Under Pontryagin duality, `charTransposeHom C H f` is injective if and only if `f` is
surjective. -/
theorem injective_charTransposeHom_iff_surjective {C H : Type*}
    [CommGroup C] [Finite C] [CommGroup H] [Finite H] (f : C →* H) :
    Function.Injective (charTransposeHom C H f) ↔ Function.Surjective f := by
  constructor
  · intro hinj y
    by_contra hy
    have hq_ne : (QuotientGroup.mk' f.range y : H ⧸ f.range) ≠ 1 := by
      intro h1
      exact hy ((QuotientGroup.eq_one_iff y).mp h1)
    obtain ⟨χ, hχ⟩ :=
      CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (H ⧸ f.range) ℂ hq_ne
    let ψ : H →* ℂˣ := χ.comp (QuotientGroup.mk' f.range)
    have hcomp : charTransposeHom C H f ψ = charTransposeHom C H f 1 := by
      refine MonoidHom.ext fun c => ?_
      change χ (QuotientGroup.mk' f.range (f c)) = 1
      have hmk : QuotientGroup.mk' f.range (f c) = 1 :=
        (QuotientGroup.eq_one_iff (f c)).mpr ⟨c, rfl⟩
      rw [hmk, map_one]
    have hψ1 : ψ = 1 := hinj hcomp
    exact hχ (congrArg (fun η : H →* ℂˣ => η y) hψ1)
  · intro hsurj ψ₁ ψ₂ hEq
    refine MonoidHom.ext fun y => ?_
    obtain ⟨c, rfl⟩ := hsurj y
    exact DFunLike.congr_fun hEq c

/-- Symmetry of finite abelian homomorphism counts: `|Hom(C, H)| = |Hom(H, C)|`. -/
theorem card_hom_comm (C H : Type*) [CommGroup C] [Finite C] [CommGroup H] [Finite H] :
    Nat.card (C →* H) = Nat.card (H →* C) := by
  obtain ⟨eC⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity C ℂ
  obtain ⟨eH⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity H ℂ
  rw [Nat.card_congr (charTransposeMulEquiv C H).toEquiv]
  refine Nat.card_congr
    { toFun := fun g => eC.toMonoidHom.comp (g.comp eH.symm.toMonoidHom)
      invFun := fun h => eC.symm.toMonoidHom.comp (h.comp eH.toMonoidHom)
      left_inv := fun g => MonoidHom.ext fun _ => by simp
      right_inv := fun h => MonoidHom.ext fun _ => by simp }

/-- Pontryagin duality between surjection counts and injection counts on finite commutative groups:
`surjCount C H = injCount H C`. -/
theorem surjCount_eq_injCount (C H : Type*) [CommGroup C] [Finite C] [CommGroup H] [Finite H] :
    surjCount C H = injCount H C := by
  obtain ⟨eC⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity C ℂ
  obtain ⟨eH⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity H ℂ
  have h1 : surjCount C H = injCount (H →* ℂˣ) (C →* ℂˣ) :=
    Nat.card_congr
      { toFun := fun f =>
          ⟨charTransposeMulEquiv C H f.1,
            show Function.Injective (charTransposeHom C H f.1) from
              (injective_charTransposeHom_iff_surjective f.1).mpr f.2⟩
        invFun := fun g =>
          ⟨(charTransposeMulEquiv C H).symm g.1,
            (injective_charTransposeHom_iff_surjective
              ((charTransposeMulEquiv C H).symm g.1)).mp
              (by
                show Function.Injective (charTransposeMulEquiv C H
                  ((charTransposeMulEquiv C H).symm g.1))
                rw [(charTransposeMulEquiv C H).apply_symm_apply]
                exact g.2)⟩
        left_inv := fun f => Subtype.ext ((charTransposeMulEquiv C H).symm_apply_apply f.1)
        right_inv := fun g => Subtype.ext ((charTransposeMulEquiv C H).apply_symm_apply g.1) }
  exact h1.trans (injCount_congr eH eC)

/-- Number of injective group homomorphisms `H →* Cl(𝓞_{ℚ(√d)})` for `d < 0` (and `0` for
`d ≥ 0`). -/
noncomputable def imagQuadClassInjCount (H : Type) [CommGroup H] (d : ℤ) : ℕ :=
  if hd : d < 0 then
    let _ := imagQuadField_fact hd
    let _ := imagQuadField_numberField hd
    injCount H (ClassGroup (NumberField.RingOfIntegers (ImagQuadField d)))
  else 0

/-- For every finite commutative group `H` and integer `d`,
`|Surj(Cl(𝓞_{ℚ(√d)}), H)| = |Inj(H, Cl(𝓞_{ℚ(√d)}))|`. -/
theorem imagQuadClassSurjCount_eq_injCount (H : Type) [CommGroup H] [Finite H] (d : ℤ) :
    imagQuadClassSurjCount H d = imagQuadClassInjCount H d := by
  by_cases hd : d < 0
  · unfold imagQuadClassSurjCount imagQuadClassInjCount
    rw [dite_eq_left hd, dite_eq_left hd]
    let _ := imagQuadField_fact hd
    let _ := imagQuadField_numberField hd
    exact surjCount_eq_injCount _ H
  · unfold imagQuadClassSurjCount imagQuadClassInjCount
    rw [dite_eq_right hd, dite_eq_right hd]

/-! ### Section 2: Equivalence between unconstrained homomorphism moments and surjection moments -/

open scoped Classical

/-- Number of group homomorphisms `H →* Cl(𝓞_{ℚ(√d)})` for `d < 0` (and `0` for `d ≥ 0`).
When `H = Multiplicative (ZMod p)`, this equals `|Cl(𝓞_{ℚ(√d)})[p]|`. -/
noncomputable def imagQuadClassHomCount (H : Type) [CommGroup H] (d : ℤ) : ℕ :=
  if hd : d < 0 then
    let _ := imagQuadField_fact hd
    let _ := imagQuadField_numberField hd
    Nat.card (H →* ClassGroup (NumberField.RingOfIntegers (ImagQuadField d)))
  else 0

/-- Empirical average of `|Hom(H, Cl(𝓞_{ℚ(√d)}))|` across `d ∈ imagQuadRadicands X`. -/
noncomputable def imagQuadHomMoment (H : Type) [CommGroup H] (X : ℕ) : ℝ :=
  (∑ d ∈ imagQuadRadicands X, (imagQuadClassHomCount H d : ℝ)) /
    ((imagQuadRadicands X).card : ℝ)

/-- Subgroup-lattice decomposition of `imagQuadClassHomCount H d`: for every finite commutative
group `H` and every integer `d`, `|Hom(H, Cl(K_d))| = ∑_{L ≤ H} |Surj(Cl(K_d), L)|`. -/
theorem imagQuadClassHomCount_eq_sum_subgroup_surjCount
    (H : Type) [CommGroup H] [Fintype H] (d : ℤ) :
    imagQuadClassHomCount H d = ∑ L : Subgroup H, imagQuadClassSurjCount L d := by
  by_cases hd : d < 0
  · unfold imagQuadClassHomCount imagQuadClassSurjCount
    simp only [hd, ↓reduceDIte]
    let _ := imagQuadField_fact hd
    let _ := imagQuadField_numberField hd
    rw [card_hom_comm H (ClassGroup (NumberField.RingOfIntegers (ImagQuadField d)))]
    exact card_hom_eq_sum_subgroup_surjCount _ H
  · unfold imagQuadClassHomCount imagQuadClassSurjCount
    simp [hd]

/-- At each cutoff `X ≥ 3`, the empirical homomorphism moment decomposes over subgroups of `H` as
`imagQuadHomMoment H X = ∑_{L ≤ H} imagQuadSurjMoment L X`. -/
theorem imagQuadHomMoment_eq_sum_subgroup_surjMoment
    (H : Type) [CommGroup H] [Fintype H] (X : ℕ) :
    imagQuadHomMoment H X = ∑ L : Subgroup H, imagQuadSurjMoment L X := by
  unfold imagQuadHomMoment imagQuadSurjMoment
  rw [← Finset.sum_div]
  congr 1
  simp_rw [imagQuadClassHomCount_eq_sum_subgroup_surjCount H, Nat.cast_sum]
  exact Finset.sum_comm

/-- **Cohen–Lenstra Homomorphism Moments Conjecture** for imaginary quadratic fields: for every odd
prime `p` and every finite abelian `p`-group `H`, the empirical average of
`|Hom(H, Cl(𝓞_{ℚ(√d)}))|` over `d ∈ imagQuadRadicands X` converges to `|Subgroup H|`. -/
def HomMomentsConjecture : Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ 2 →
    ∀ (H : Type) [CommGroup H] [Fintype H], IsPGroup p H →
      Tendsto (imagQuadHomMoment H) atTop (𝓝 (Fintype.card (Subgroup H) : ℝ))

/-- Upper-triangular equivalence between surjection moments and unconstrained homomorphism moments
for a fixed prime `p`. -/
theorem forall_surjMoment_iff_forall_homMoment (p : ℕ) :
    (∀ (H : Type) [CommGroup H] [Fintype H], IsPGroup p H →
      Tendsto (imagQuadSurjMoment H) atTop (𝓝 (1 : ℝ))) ↔
    (∀ (H : Type) [CommGroup H] [Fintype H], IsPGroup p H →
      Tendsto (imagQuadHomMoment H) atTop (𝓝 (Fintype.card (Subgroup H) : ℝ))) := by
  constructor
  · intro hsurj H _ _ hH
    have hsum :
        Tendsto (fun X : ℕ => ∑ L : Subgroup H, imagQuadSurjMoment L X) atTop
          (𝓝 (∑ _L : Subgroup H, (1 : ℝ))) :=
      tendsto_finsetSum Finset.univ fun L _ => hsurj L (hH.to_subgroup L)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
    exact hsum.congr fun X => (imagQuadHomMoment_eq_sum_subgroup_surjMoment H X).symm
  · intro hhom
    have hind : ∀ (n : ℕ) (H : Type) [CommGroup H] [Fintype H],
        Fintype.card H = n → IsPGroup p H →
        Tendsto (imagQuadSurjMoment H) atTop (𝓝 (1 : ℝ)) := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro H _ _ hcard hH
        have htop_eq : ∀ X : ℕ, imagQuadSurjMoment (⊤ : Subgroup H) X = imagQuadSurjMoment H X := by
          intro X
          unfold imagQuadSurjMoment imagQuadClassSurjCount
          congr 1
          refine Finset.sum_congr rfl fun d _ => ?_
          by_cases hd : d < 0
          · simp only [hd, ↓reduceDIte]
            let _ := imagQuadField_fact hd
            let _ := imagQuadField_numberField hd
            exact congrArg Nat.cast
              (surjCount_congr (MulEquiv.refl _) Subgroup.topEquiv)
          · simp [hd]
        let propSub : Finset (Subgroup H) := Finset.univ.erase ⊤
        have hprop_tendsto :
            Tendsto (fun X : ℕ => ∑ L ∈ propSub, imagQuadSurjMoment L X) atTop
              (𝓝 (∑ _L ∈ propSub, (1 : ℝ))) := by
          refine tendsto_finsetSum propSub fun L hL => ?_
          have hne_top : L ≠ ⊤ := (Finset.mem_erase.mp hL).1
          have hlt : Fintype.card L < n := by
            rw [← hcard]
            have hex : ∃ x : H, x ∉ L := by
              by_contra hall
              apply hne_top
              ext x
              simp only [Subgroup.mem_top, iff_true]
              by_contra hx
              exact hall ⟨x, hx⟩
            obtain ⟨x₀, hx₀⟩ := hex
            rw [Fintype.card_subtype]
            have hss : Finset.univ.filter (fun x : H => x ∈ L) ⊂ (Finset.univ : Finset H) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.subset_univ _, fun hEq => hx₀ ?_⟩
              have hmem : x₀ ∈ Finset.univ.filter (fun x : H => x ∈ L) := by
                rw [hEq]; exact Finset.mem_univ x₀
              exact (Finset.mem_filter.mp hmem).2
            simpa using Finset.card_lt_card hss
          exact ih (Fintype.card L) hlt L rfl (hH.to_subgroup L)
        have hcard_prop : (propSub.card : ℝ) + 1 = (Fintype.card (Subgroup H) : ℝ) := by
          have h1 : propSub.card + 1 = (Finset.univ : Finset (Subgroup H)).card :=
            Finset.card_erase_add_one (Finset.mem_univ (⊤ : Subgroup H))
          rw [Finset.card_univ] at h1
          exact_mod_cast h1
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hprop_tendsto
        have hsub := (hhom H hH).sub hprop_tendsto
        have hlim : (Fintype.card (Subgroup H) : ℝ) - (propSub.card : ℝ) = 1 := by
          linarith
        rw [hlim] at hsub
        refine hsub.congr fun X => ?_
        rw [imagQuadHomMoment_eq_sum_subgroup_surjMoment H X,
          ← Finset.add_sum_erase Finset.univ (fun L : Subgroup H => imagQuadSurjMoment L X)
            (Finset.mem_univ ⊤),
          htop_eq X]
        dsimp [propSub]
        ring
    intro H _ _ hH
    exact hind (Fintype.card H) H rfl hH

/-- Equivalence between `SurjectionMomentsConjecture` and `HomMomentsConjecture`. -/
theorem surjectionMomentsConjecture_iff_homMoments :
    SurjectionMomentsConjecture ↔ HomMomentsConjecture :=
  forall_congr' fun p => imp_congr_right fun _ => imp_congr_right fun _ =>
    forall_surjMoment_iff_forall_homMoment p

/-! ### Section 3: Explicit unit group `(𝓞 (ℚ(√d)))ˣ = {1, -1}` for `|disc(ℚ(√d))| > 4` -/

/-- For negative squarefree `d < 0`, `4 < imagQuadAbsDiscr d` holds if and only if
`d ≠ -1 ∧ d ≠ -3`. -/
theorem four_lt_imagQuadAbsDiscr_iff {d : ℤ} (hd : d < 0) (hsf : Squarefree d) :
    4 < imagQuadAbsDiscr d ↔ d ≠ -1 ∧ d ≠ -3 := by
  rw [imagQuadAbsDiscr_eq hd hsf]
  by_cases hd5 : d ≤ -5
  · have h5 : 5 ≤ d.natAbs := by omega
    constructor
    · intro _; omega
    · intro _; split_ifs <;> omega
  · have hcases : d = -1 ∨ d = -2 ∨ d = -3 ∨ d = -4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exfalso
      have h2 : ¬ IsUnit (2 : ℤ) := by
        rw [Int.isUnit_iff]; omega
      exact h2 (hsf 2 ⟨-1, by ring⟩)

/-- Quadratic norm `x.re ^ 2 - d * x.im ^ 2` on `ImagQuadField d` as a `MonoidHom` into `ℚ`. -/
def imagQuadNormQ (d : ℤ) : ImagQuadField d →* ℚ where
  toFun x := x.re ^ 2 - (d : ℚ) * x.im ^ 2
  map_one' := by
    change (1 : ℚ) ^ 2 - (d : ℚ) * (0 : ℚ) ^ 2 = 1
    ring
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    ring

/-- Multiplied by `4`, the quadratic norm of any `z ∈ 𝓞 (ImagQuadField d)` expressed in the
integral basis `![1, ω_d]` equals `(2 c₀ + c₁)^2 - d c₁^2` if `d ≡ 1 (mod 4)` and
`4 (c₀^2 - d c₁^2)` otherwise. -/
private theorem four_mul_imagQuadNormQ_intBasis {d : ℤ} (hd : d < 0) :
    letI := imagQuadField_fact hd
    letI := imagQuadField_numberField hd
    ∀ (b : Module.Basis (Fin 2) ℤ (NumberField.RingOfIntegers (ImagQuadField d)))
      (_hb0 : b 0 = 1)
      (_hb1 : ((b 1 : NumberField.RingOfIntegers (ImagQuadField d)) : ImagQuadField d) =
        imagQuadGenVal d)
      (c₀ c₁ : ℤ),
      (4 : ℚ) * imagQuadNormQ d (((c₀ • b 0 + c₁ • b 1 :
        NumberField.RingOfIntegers (ImagQuadField d)) : ImagQuadField d)) =
        if d % 4 = 1 then (((2 * c₀ + c₁) ^ 2 - d * c₁ ^ 2 : ℤ) : ℚ)
        else ((4 * (c₀ ^ 2 - d * c₁ ^ 2) : ℤ) : ℚ) := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  intro b hb0 hb1 c₀ c₁
  have hval :
      (((c₀ • b 0 + c₁ • b 1 : NumberField.RingOfIntegers (ImagQuadField d)) :
        ImagQuadField d)) =
        (c₀ : ImagQuadField d) * 1 + (c₁ : ImagQuadField d) * imagQuadGenVal d := by
    rw [← hb1, zsmul_eq_mul, zsmul_eq_mul, hb0]
    push_cast
    rfl
  rw [hval]
  unfold imagQuadNormQ imagQuadGenVal
  split_ifs with hd1
  · simp only [MonoidHom.coe_mk, OneHom.coe_mk, mul_one,
      QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      imagQuad_intCast_re, imagQuad_intCast_im]
    push_cast
    ring
  · simp only [MonoidHom.coe_mk, OneHom.coe_mk, mul_one,
      QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      imagQuad_intCast_re, imagQuad_intCast_im]
    push_cast
    ring

/-- Every algebraic integer in `𝓞 (ImagQuadField d)` (`d < 0` squarefree) has nonnegative integer
norm `N(z) ∈ ℤ_{\ge 0}`. -/
private theorem exists_nat_imagQuadNormQ {d : ℤ} (hd : d < 0) (hsf : Squarefree d) :
    letI := imagQuadField_fact hd
    letI := imagQuadField_numberField hd
    ∀ z : NumberField.RingOfIntegers (ImagQuadField d),
      ∃ n : ℕ, imagQuadNormQ d (z : ImagQuadField d) = (n : ℚ) := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  obtain ⟨b, hb0, hb1⟩ := exists_imagQuadIntBasis hd hsf
  intro z
  have hrepr : z = (b.repr z 0) • b 0 + (b.repr z 1) • b 1 := by
    have h := (b.sum_repr z).symm
    rw [Fin.sum_univ_two] at h
    exact h
  let c₀ : ℤ := b.repr z 0
  let c₁ : ℤ := b.repr z 1
  have h4 := four_mul_imagQuadNormQ_intBasis hd b hb0 hb1 c₀ c₁
  rw [← hrepr] at h4
  by_cases hd1 : d % 4 = 1
  · simp only [hd1, ↓reduceIte] at h4
    let m : ℤ := (1 - d) / 4
    have hm : 4 * m = 1 - d := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (by omega))
    let k : ℤ := c₀ ^ 2 + c₀ * c₁ + m * c₁ ^ 2
    have h4k : (2 * c₀ + c₁) ^ 2 - d * c₁ ^ 2 = 4 * k := by
      dsimp [k]; linear_combination -c₁ ^ 2 * hm
    have hk_nn : 0 ≤ k := by
      have h4_nn : 0 ≤ (2 * c₀ + c₁) ^ 2 - d * c₁ ^ 2 := by nlinarith
      omega
    refine ⟨k.toNat, ?_⟩
    have hkQ : ((k.toNat : ℕ) : ℚ) = (k : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hk_nn
    rw [hkQ]
    rw [h4k] at h4
    push_cast at h4
    linarith
  · simp only [hd1, ↓reduceIte] at h4
    let k : ℤ := c₀ ^ 2 - d * c₁ ^ 2
    have hk_nn : 0 ≤ k := by dsimp [k]; nlinarith
    refine ⟨k.toNat, ?_⟩
    have hkQ : ((k.toNat : ℕ) : ℚ) = (k : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hk_nn
    rw [hkQ]
    have h4' : (4 : ℚ) * imagQuadNormQ d (z : ImagQuadField d) = 4 * (k : ℚ) := by
      dsimp [k]
      push_cast at h4 ⊢
      linarith
    linarith

/-- For negative squarefree `d ∉ {-1, -3}`, the only units of `𝓞 (ℚ(√d))` are `1` and `-1`. -/
theorem imagQuadUnit_eq_one_or_neg_one {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    (hd1 : d ≠ -1) (hd3 : d ≠ -3) :
    letI := imagQuadField_fact hd
    letI := imagQuadField_numberField hd
    ∀ u : (NumberField.RingOfIntegers (ImagQuadField d))ˣ, u = 1 ∨ u = -1 := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  obtain ⟨b, hb0, hb1⟩ := exists_imagQuadIntBasis hd hsf
  intro u
  obtain ⟨nu, hnu⟩ := exists_nat_imagQuadNormQ hd hsf u.1
  obtain ⟨nv, hnv⟩ := exists_nat_imagQuadNormQ hd hsf (u⁻¹).1
  have hmul1 : nu * nv = 1 := by
    have hQ : ((nu * nv : ℕ) : ℚ) = 1 := by
      push_cast
      rw [← hnu, ← hnv, ← map_mul]
      have huu : ((u.1 : ImagQuadField d) * ((u⁻¹).1 : ImagQuadField d)) = 1 := by simp
      rw [huu, map_one]
    exact_mod_cast hQ
  have hnu1 : nu = 1 := Nat.eq_one_of_mul_eq_one_right hmul1
  rw [hnu1, Nat.cast_one] at hnu
  have hrepr : u.1 = (b.repr u.1 0) • b 0 + (b.repr u.1 1) • b 1 := by
    have h := (b.sum_repr u.1).symm
    rw [Fin.sum_univ_two] at h
    exact h
  let c₀ : ℤ := b.repr u.1 0
  let c₁ : ℤ := b.repr u.1 1
  have h4 := four_mul_imagQuadNormQ_intBasis hd b hb0 hb1 c₀ c₁
  rw [← hrepr, hnu, mul_one] at h4
  have hc1_zero_and_c0 : c₁ = 0 ∧ (c₀ = 1 ∨ c₀ = -1) := by
    by_cases hmod : d % 4 = 1
    · simp only [hmod, ↓reduceIte] at h4
      have hZ : (2 * c₀ + c₁) ^ 2 - d * c₁ ^ 2 = 4 := by exact_mod_cast h4.symm
      have hd7 : d ≤ -7 := by omega
      have hc1 : c₁ = 0 := by
        by_contra hne
        have hsq1 : 1 ≤ c₁ ^ 2 := by
          have : c₁ ≤ -1 ∨ 1 ≤ c₁ := by omega
          rcases this with h | h <;> nlinarith
        have : 7 ≤ (2 * c₀ + c₁) ^ 2 - d * c₁ ^ 2 := by nlinarith
        omega
      rw [hc1] at hZ
      have hc0_sq : c₀ ^ 2 = 1 := by nlinarith
      exact ⟨hc1, sq_eq_one_iff.mp hc0_sq⟩
    · simp only [hmod, ↓reduceIte] at h4
      have hZ : 4 * (c₀ ^ 2 - d * c₁ ^ 2) = 4 := by exact_mod_cast h4.symm
      have hZ1 : c₀ ^ 2 - d * c₁ ^ 2 = 1 := by omega
      have hd2 : d ≤ -2 := by omega
      have hc1 : c₁ = 0 := by
        by_contra hne
        have hsq1 : 1 ≤ c₁ ^ 2 := by
          have : c₁ ≤ -1 ∨ 1 ≤ c₁ := by omega
          rcases this with h | h <;> nlinarith
        have : 2 ≤ c₀ ^ 2 - d * c₁ ^ 2 := by nlinarith
        omega
      rw [hc1] at hZ1
      have hc0_sq : c₀ ^ 2 = 1 := by linarith
      exact ⟨hc1, sq_eq_one_iff.mp hc0_sq⟩
  rcases hc1_zero_and_c0 with ⟨hc1, hc0 | hc0⟩
  · left
    apply Units.ext
    change u.1 = 1
    rw [hrepr]
    change c₀ • b 0 + c₁ • b 1 = 1
    rw [hc0, hc1, hb0, one_smul, zero_smul, add_zero]
  · right
    apply Units.ext
    change u.1 = -1
    rw [hrepr]
    change c₀ • b 0 + c₁ • b 1 = -1
    rw [hc0, hc1, hb0, neg_one_smul, zero_smul, add_zero]

/-- For negative squarefree `d ∉ {-1, -3}`, `|(𝓞 (ℚ(√d)))ˣ| = 2`. -/
theorem card_imagQuadUnits_eq_two {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    (hd1 : d ≠ -1) (hd3 : d ≠ -3) :
    let _ := imagQuadField_fact hd
    let _ := imagQuadField_numberField hd
    Nat.card (NumberField.RingOfIntegers (ImagQuadField d))ˣ = 2 := by
  dsimp only
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  let R := NumberField.RingOfIntegers (ImagQuadField d)
  have hne : (1 : Rˣ) ≠ (-1 : Rˣ) := by
    intro hEq
    have hval : (1 : ImagQuadField d) = (-1 : ImagQuadField d) :=
      congrArg (fun z : R => (z : ImagQuadField d)) (congrArg Units.val hEq)
    have hre : (1 : ℚ) = (-1 : ℚ) := congrArg QuadraticAlgebra.re hval
    norm_num at hre
  have hev : Bool ≃ Rˣ :=
    Equiv.ofBijective (fun b : Bool => if b then (-1 : Rˣ) else (1 : Rˣ))
      ⟨fun b₁ b₂ hEq => by
        cases b₁ <;> cases b₂
        · rfl
        · exact (hne hEq).elim
        · exact (hne hEq.symm).elim
        · rfl,
       fun u => by
        rcases imagQuadUnit_eq_one_or_neg_one hd hsf hd1 hd3 u with rfl | rfl
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩⟩
  rw [← Nat.card_congr hev, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- For negative squarefree `d ∉ {-1, -3}`, two nonzero elements `a, b ∈ (ℚ(√d))ˣ` generate the
same principal fractional `𝓞 (ℚ(√d))`-ideal if and only if `a = b` or `a = -b`. -/
theorem toPrincipalIdeal_imagQuad_eq_iff {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    (hd1 : d ≠ -1) (hd3 : d ≠ -3) :
    letI := imagQuadField_fact hd
    letI := imagQuadField_numberField hd
    ∀ a b : (ImagQuadField d)ˣ,
      toPrincipalIdeal (NumberField.RingOfIntegers (ImagQuadField d))
          (ImagQuadField d) a =
        toPrincipalIdeal (NumberField.RingOfIntegers (ImagQuadField d))
          (ImagQuadField d) b ↔
      a = b ∨ a = -b := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  let R := NumberField.RingOfIntegers (ImagQuadField d)
  let K := ImagQuadField d
  intro a b
  constructor
  · intro hEq
    have hdiv : toPrincipalIdeal R K (a * b⁻¹) = 1 := by
      rw [map_mul, map_inv, hEq, mul_inv_cancel]
    have hspan :
        FractionalIdeal.spanSingleton R⁰ ((a * b⁻¹ : Kˣ) : K) = (1 : FractionalIdeal R⁰ K) := by
      have hval := congrArg Units.val hdiv
      rwa [coe_toPrincipalIdeal, Units.val_one] at hval
    have hspan_inv :
        FractionalIdeal.spanSingleton R⁰ (((b * a⁻¹ : Kˣ) : K)) = (1 : FractionalIdeal R⁰ K) := by
      have hdiv2 : toPrincipalIdeal R K (b * a⁻¹) = 1 := by
        rw [map_mul, map_inv, hEq, mul_inv_cancel]
      have hval := congrArg Units.val hdiv2
      rwa [coe_toPrincipalIdeal, Units.val_one] at hval
    have hmem1 : ((a * b⁻¹ : Kˣ) : K) ∈ (1 : FractionalIdeal R⁰ K) := by
      rw [← hspan]
      exact FractionalIdeal.mem_spanSingleton_self R⁰ _
    have hmem2 : ((b * a⁻¹ : Kˣ) : K) ∈ (1 : FractionalIdeal R⁰ K) := by
      rw [← hspan_inv]
      exact FractionalIdeal.mem_spanSingleton_self R⁰ _
    obtain ⟨r₁, hr₁⟩ := (FractionalIdeal.mem_one_iff R⁰).mp hmem1
    obtain ⟨r₂, hr₂⟩ := (FractionalIdeal.mem_one_iff R⁰).mp hmem2
    have hprod : r₁ * r₂ = 1 := by
      apply (FaithfulSMul.algebraMap_injective R K)
      rw [map_mul, map_one, hr₁, hr₂, ← Units.val_mul]
      have hmulU : (a * b⁻¹ : Kˣ) * (b * a⁻¹ : Kˣ) = 1 := by group
      rw [hmulU, Units.val_one]
    let u : Rˣ := ⟨r₁, r₂, hprod, mul_comm r₂ r₁ ▸ hprod⟩
    rcases imagQuadUnit_eq_one_or_neg_one hd hsf hd1 hd3 u with hu | hu
    · left
      have hr1_eq : r₁ = 1 := congrArg Units.val hu
      have hab : ((a * b⁻¹ : Kˣ) : K) = 1 := by rw [← hr₁, hr1_eq, map_one]
      have habU : a * b⁻¹ = 1 := Units.ext hab
      exact mul_inv_eq_one.mp habU
    · right
      have hr1_eq : r₁ = -1 := congrArg Units.val hu
      have hab : ((a * b⁻¹ : Kˣ) : K) = -1 := by rw [← hr₁, hr1_eq, map_neg, map_one]
      have habU : a * b⁻¹ = -1 := Units.ext hab
      calc
        a = (a * b⁻¹) * b := by simp
        _ = (-1) * b := by rw [habU]
        _ = -b := by simp
  · rintro (rfl | rfl)
    · rfl
    · apply Units.ext
      rw [coe_toPrincipalIdeal, coe_toPrincipalIdeal, Units.val_neg]
      ext x
      simp only [FractionalIdeal.mem_spanSingleton]
      constructor
      · rintro ⟨r, rfl⟩
        exact ⟨-r, by simp [Algebra.smul_def]⟩
      · rintro ⟨r, rfl⟩
        exact ⟨-r, by simp [Algebra.smul_def]⟩

/-! ### Section 4: All-`H` principal-ideal relation-lattice parametrization and degree-`3` bases -/

/-- A square `N × N` integer relation-lattice presentation of a commutative group `H`: `N`
generators `gen : Fin N → H` and an `N × N` relation matrix `rel : Fin N → Fin N → ℤ` such that
evaluating homomorphisms `f : H →* C` on `gen` identifies `H →* C` with `N`-tuples in `C`
satisfying `∏ i, (c i) ^ (rel j i) = 1` for every row `j : Fin N`. -/
structure GroupRelationPresentation (N : ℕ) (H : Type) [CommGroup H] where
  gen : Fin N → H
  rel : Fin N → Fin N → ℤ
  gen_closure : Subgroup.closure (Set.range gen) = ⊤
  homEquiv : ∀ (C : Type) [CommGroup C],
    (H →* C) ≃ {c : Fin N → C // ∀ j : Fin N, ∏ i : Fin N, (c i) ^ (rel j i) = 1}
  homEquiv_apply : ∀ {C : Type} [CommGroup C] (f : H →* C) (i : Fin N),
    (homEquiv C f).1 i = f (gen i)

/-- Principal-ideal relation-generator data attached to a `GroupRelationPresentation N H` and a
cross-section `σ : ClassGroup R → (FractionalIdeal R⁰ K)ˣ` of `ClassGroup.mk K`: pairs `(c, α)` of
class-group tuples `c : Fin N → ClassGroup R` and relation generators `α : Fin N → Kˣ` satisfying
`∏ i, (σ (c i)) ^ (P.rel j i) = toPrincipalIdeal R K (α j)` for all `j : Fin N`. -/
def RelationGeneratorData {N : ℕ} {H : Type} [CommGroup H]
    (P : GroupRelationPresentation N H) {d : ℤ} (hd : d < 0)
    (σ : letI := imagQuadField_fact hd
         letI := imagQuadField_numberField hd
         ClassGroup (NumberField.RingOfIntegers (ImagQuadField d)) →
           (FractionalIdeal (NumberField.RingOfIntegers (ImagQuadField d))⁰ (ImagQuadField d))ˣ) :
    Type :=
  letI := imagQuadField_fact hd
  letI := imagQuadField_numberField hd
  {p : (Fin N → ClassGroup (NumberField.RingOfIntegers (ImagQuadField d))) ×
        (Fin N → (ImagQuadField d)ˣ) //
    ∀ j : Fin N,
      ∏ i : Fin N, (σ (p.1 i)) ^ (P.rel j i) =
        toPrincipalIdeal (NumberField.RingOfIntegers (ImagQuadField d))
          (ImagQuadField d) (p.2 j)}

/-- Injective principal-ideal relation-generator data: relation data `(c, α)` whose induced
homomorphism `H →* ClassGroup (𝓞 (ℚ(√d)))` is injective. -/
def InjRelationGeneratorData {N : ℕ} {H : Type} [CommGroup H]
    (P : GroupRelationPresentation N H) {d : ℤ} (hd : d < 0)
    (σ : letI := imagQuadField_fact hd
         letI := imagQuadField_numberField hd
         ClassGroup (NumberField.RingOfIntegers (ImagQuadField d)) →
           (FractionalIdeal (NumberField.RingOfIntegers (ImagQuadField d))⁰ (ImagQuadField d))ˣ)
    (hσ : letI := imagQuadField_fact hd
          letI := imagQuadField_numberField hd
          ∀ c, ClassGroup.mk (ImagQuadField d) (σ c) = c) :
    Type :=
  letI := imagQuadField_fact hd
  letI := imagQuadField_numberField hd
  {x : RelationGeneratorData P hd σ //
    Function.Injective
      ((P.homEquiv (ClassGroup (NumberField.RingOfIntegers (ImagQuadField d)))).symm
        ⟨x.1.1, fun j => by
          have hmk := congrArg (ClassGroup.mk (ImagQuadField d)) (x.2 j)
          rw [map_prod] at hmk
          have hprod : ∏ i : Fin N, ClassGroup.mk (ImagQuadField d) ((σ (x.1.1 i)) ^ (P.rel j i)) =
              ∏ i : Fin N, (x.1.1 i) ^ (P.rel j i) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [map_zpow, hσ]
          rw [hprod] at hmk
          have hrhs : ClassGroup.mk (ImagQuadField d)
              (toPrincipalIdeal
                (NumberField.RingOfIntegers (ImagQuadField d)) (ImagQuadField d) (x.1.2 j)) = 1 :=
            ClassGroup.mk_eq_one_iff.mpr
              (by
                rw [coe_toPrincipalIdeal]
                exact ⟨⟨(x.1.2 j : ImagQuadField d), by simp⟩⟩)
          exact hmk.trans hrhs⟩)}

/-- Helper: in characteristic zero, `a ≠ -a` for every unit `a : Kˣ`. -/
private theorem unit_ne_neg_self {K : Type*} [Field K] [CharZero K] (a : Kˣ) : a ≠ -a := by
  intro hEq
  have hval : (a : K) = -(a : K) := congrArg Units.val hEq
  have h2 : (2 : K) * (a : K) = 0 := by linear_combination hval
  rcases mul_eq_zero.mp h2 with h20 | ha0
  · norm_num at h20
  · exact a.ne_zero ha0

/-- All-`H` relation-lattice parametrization for unconstrained homomorphisms: for every
`GroupRelationPresentation N H`, every negative squarefree `d ∉ {-1, -3}`, and every ideal
cross-section `σ` of `ClassGroup (𝓞 (ℚ(√d)))`,
`Nat.card (RelationGeneratorData P hd σ) = 2 ^ N * imagQuadClassHomCount H d`. -/
theorem card_relationGeneratorData_eq {N : ℕ} {H : Type} [CommGroup H] [Finite H]
    (P : GroupRelationPresentation N H) {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    (hd1 : d ≠ -1) (hd3 : d ≠ -3)
    (σ : letI := imagQuadField_fact hd
         letI := imagQuadField_numberField hd
         ClassGroup (NumberField.RingOfIntegers (ImagQuadField d)) →
           (FractionalIdeal (NumberField.RingOfIntegers (ImagQuadField d))⁰ (ImagQuadField d))ˣ)
    (hσ : letI := imagQuadField_fact hd
          letI := imagQuadField_numberField hd
          ∀ c, ClassGroup.mk (ImagQuadField d) (σ c) = c) :
    Nat.card (RelationGeneratorData P hd σ) = 2 ^ N * imagQuadClassHomCount H d := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  let R := NumberField.RingOfIntegers (ImagQuadField d)
  let K := ImagQuadField d
  let ValidC := {c : Fin N → ClassGroup R // ∀ j : Fin N, ∏ i : Fin N, (c i) ^ (P.rel j i) = 1}
  have hprin : ∀ (c : ValidC) (j : Fin N),
      ∃ α₀ : Kˣ, ∏ i : Fin N, (σ (c.1 i)) ^ (P.rel j i) =
        toPrincipalIdeal R K α₀ := by
    intro c j
    have hmk1 : ClassGroup.mk K (∏ i : Fin N, (σ (c.1 i)) ^ (P.rel j i)) = 1 := by
      rw [map_prod]
      have hprod : ∏ i : Fin N, ClassGroup.mk K ((σ (c.1 i)) ^ (P.rel j i)) =
          ∏ i : Fin N, (c.1 i) ^ (P.rel j i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [map_zpow, hσ]
      rw [hprod]
      exact c.2 j
    have hisPrin := ClassGroup.mk_eq_one_iff.mp hmk1
    rw [FractionalIdeal.isPrincipal_iff] at hisPrin
    obtain ⟨x, hx⟩ := hisPrin
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hx
      exact (∏ i : Fin N, (σ (c.1 i)) ^ (P.rel j i)).ne_zero hx
    exact ⟨Units.mk0 x hx0,
      Units.ext (by rw [coe_toPrincipalIdeal, Units.val_mk0, hx])⟩
  let baseGen (c : ValidC) (j : Fin N) : Kˣ := (hprin c j).choose
  have hbaseGen (c : ValidC) (j : Fin N) :
      ∏ i : Fin N, (σ (c.1 i)) ^ (P.rel j i) =
        toPrincipalIdeal R K (baseGen c j) :=
    (hprin c j).choose_spec
  let e : ((Fin N → Bool) × ValidC) ≃ RelationGeneratorData P hd σ :=
    { toFun := fun ⟨ε, c⟩ =>
        ⟨(c.1, fun j => if ε j then -(baseGen c j) else baseGen c j), fun j => by
          dsimp only
          rw [hbaseGen c j]
          refine (toPrincipalIdeal_imagQuad_eq_iff hd hsf hd1 hd3 _ _).mpr ?_
          cases ε j
          · left; simp
          · right; simp⟩
      invFun := fun ⟨⟨c, α⟩, hrel⟩ =>
        let vc : ValidC := ⟨c, fun j => by
          have hmk := congrArg (ClassGroup.mk K) (hrel j)
          rw [map_prod] at hmk
          have hprod : ∏ i : Fin N, ClassGroup.mk K ((σ (c i)) ^ (P.rel j i)) =
              ∏ i : Fin N, (c i) ^ (P.rel j i) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [map_zpow, hσ]
          rw [hprod] at hmk
          have hrhs : ClassGroup.mk K (toPrincipalIdeal R K (α j)) = 1 :=
            ClassGroup.mk_eq_one_iff.mpr
              (by rw [coe_toPrincipalIdeal]; exact ⟨⟨(α j : K), by simp⟩⟩)
          exact hmk.trans hrhs⟩
        (fun j => decide (α j = -(baseGen vc j)), vc)
      left_inv := fun ⟨ε, c⟩ => by
        apply Prod.ext
        · funext j
          have hne : baseGen c j ≠ -(baseGen c j) := unit_ne_neg_self (baseGen c j)
          cases hε : ε j
          · simp [hε, hne]
          · simp [hε]
        · rfl
      right_inv := fun ⟨⟨c, α⟩, hrel⟩ => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · funext j
          let vc : ValidC := ⟨c, fun j₀ => by
            have hmk := congrArg (ClassGroup.mk K) (hrel j₀)
            rw [map_prod] at hmk
            have hprod : ∏ i : Fin N, ClassGroup.mk K ((σ (c i)) ^ (P.rel j₀ i)) =
                ∏ i : Fin N, (c i) ^ (P.rel j₀ i) := by
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [map_zpow, hσ]
            rw [hprod] at hmk
            have hrhs : ClassGroup.mk K (toPrincipalIdeal R K (α j₀)) = 1 :=
              ClassGroup.mk_eq_one_iff.mpr
                (by rw [coe_toPrincipalIdeal]; exact ⟨⟨(α j₀ : K), by simp⟩⟩)
            exact hmk.trans hrhs⟩
          change (if decide (α j = -baseGen vc j) = true then -baseGen vc j else baseGen vc j) = α j
          simp only [decide_eq_true_eq]
          have heq_prin : toPrincipalIdeal R K (α j) =
              toPrincipalIdeal R K (baseGen vc j) :=
            (hrel j).symm.trans (hbaseGen vc j)
          rcases (toPrincipalIdeal_imagQuad_eq_iff hd hsf hd1 hd3 _ _).mp heq_prin with h1 | h2
          · have hne : baseGen vc j ≠ -(baseGen vc j) := unit_ne_neg_self (baseGen vc j)
            rw [ite_eq_right (by rw [h1]; exact hne), h1]
          · rw [ite_eq_left h2, h2] }
  unfold imagQuadClassHomCount
  rw [dite_eq_left hd, ← Nat.card_congr e, Nat.card_prod]
  have hbool : Nat.card (Fin N → Bool) = 2 ^ N := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hbool]
  congr 1
  exact Nat.card_congr (P.homEquiv (ClassGroup R)).symm

/-- All-`H` relation-lattice parametrization for surjection counts: for every
`GroupRelationPresentation N H`, every negative squarefree `d ∉ {-1, -3}`, and every ideal
cross-section `σ` of `ClassGroup (𝓞 (ℚ(√d)))`,
`Nat.card (InjRelationGeneratorData P hd σ hσ) = 2 ^ N * imagQuadClassSurjCount H d`. -/
theorem card_injRelationGeneratorData_eq {N : ℕ} {H : Type} [CommGroup H] [Finite H]
    (P : GroupRelationPresentation N H) {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    (hd1 : d ≠ -1) (hd3 : d ≠ -3)
    (σ : letI := imagQuadField_fact hd
         letI := imagQuadField_numberField hd
         ClassGroup (NumberField.RingOfIntegers (ImagQuadField d)) →
           (FractionalIdeal (NumberField.RingOfIntegers (ImagQuadField d))⁰ (ImagQuadField d))ˣ)
    (hσ : letI := imagQuadField_fact hd
          letI := imagQuadField_numberField hd
          ∀ c, ClassGroup.mk (ImagQuadField d) (σ c) = c) :
    Nat.card (InjRelationGeneratorData P hd σ hσ) = 2 ^ N * imagQuadClassSurjCount H d := by
  rw [imagQuadClassSurjCount_eq_injCount H d]
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  let R := NumberField.RingOfIntegers (ImagQuadField d)
  let K := ImagQuadField d
  let InjC := {c : {c : Fin N → ClassGroup R // ∀ j : Fin N, ∏ i : Fin N, (c i) ^ (P.rel j i) = 1} //
    Function.Injective ((P.homEquiv (ClassGroup R)).symm c)}
  have hvalid : ∀ (c : Fin N → ClassGroup R) (α : Fin N → Kˣ),
      (∀ j : Fin N, ∏ i : Fin N, (σ (c i)) ^ (P.rel j i) = toPrincipalIdeal R K (α j)) →
      ∀ j : Fin N, ∏ i : Fin N, (c i) ^ (P.rel j i) = 1 := by
    intro c α hrel j
    have hmk := congrArg (ClassGroup.mk K) (hrel j)
    rw [map_prod] at hmk
    have hprod : ∏ i : Fin N, ClassGroup.mk K ((σ (c i)) ^ (P.rel j i)) =
        ∏ i : Fin N, (c i) ^ (P.rel j i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_zpow, hσ]
    rw [hprod] at hmk
    have hrhs : ClassGroup.mk K (toPrincipalIdeal R K (α j)) = 1 :=
      ClassGroup.mk_eq_one_iff.mpr
        (by rw [coe_toPrincipalIdeal]; exact ⟨⟨(α j : K), by simp⟩⟩)
    exact hmk.trans hrhs
  have hprin : ∀ (c : InjC) (j : Fin N),
      ∃ α₀ : Kˣ, ∏ i : Fin N, (σ (c.1.1 i)) ^ (P.rel j i) =
        toPrincipalIdeal R K α₀ := by
    intro c j
    have hmk1 : ClassGroup.mk K (∏ i : Fin N, (σ (c.1.1 i)) ^ (P.rel j i)) = 1 := by
      rw [map_prod]
      have hprod : ∏ i : Fin N, ClassGroup.mk K ((σ (c.1.1 i)) ^ (P.rel j i)) =
          ∏ i : Fin N, (c.1.1 i) ^ (P.rel j i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [map_zpow, hσ]
      rw [hprod]
      exact c.1.2 j
    have hisPrin := ClassGroup.mk_eq_one_iff.mp hmk1
    rw [FractionalIdeal.isPrincipal_iff] at hisPrin
    obtain ⟨x, hx⟩ := hisPrin
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hx
      exact (∏ i : Fin N, (σ (c.1.1 i)) ^ (P.rel j i)).ne_zero hx
    exact ⟨Units.mk0 x hx0,
      Units.ext (by rw [coe_toPrincipalIdeal, Units.val_mk0, hx])⟩
  let baseGen (c : InjC) (j : Fin N) : Kˣ := (hprin c j).choose
  have hbaseGen (c : InjC) (j : Fin N) :
      ∏ i : Fin N, (σ (c.1.1 i)) ^ (P.rel j i) =
        toPrincipalIdeal R K (baseGen c j) :=
    (hprin c j).choose_spec
  let e : ((Fin N → Bool) × InjC) ≃ InjRelationGeneratorData P hd σ hσ :=
    { toFun := fun ⟨ε, c⟩ =>
        ⟨⟨(c.1.1, fun j => if ε j then -(baseGen c j) else baseGen c j), fun j => by
          dsimp only
          rw [hbaseGen c j]
          refine (toPrincipalIdeal_imagQuad_eq_iff hd hsf hd1 hd3 _ _).mpr ?_
          cases ε j
          · left; simp
          · right; simp⟩, c.2⟩
      invFun := fun ⟨⟨⟨c, α⟩, hrel⟩, hinj⟩ =>
        let vc : InjC := ⟨⟨c, hvalid c α hrel⟩, hinj⟩
        (fun j => decide (α j = -(baseGen vc j)), vc)
      left_inv := fun ⟨ε, c⟩ => by
        apply Prod.ext
        · funext j
          have hne : baseGen c j ≠ -(baseGen c j) := unit_ne_neg_self (baseGen c j)
          cases hε : ε j
          · simp [hε, hne]
          · simp [hε]
        · rfl
      right_inv := fun ⟨⟨⟨c, α⟩, hrel⟩, hinj⟩ => by
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · funext j
          let vc : InjC := ⟨⟨c, hvalid c α hrel⟩, hinj⟩
          change (if decide (α j = -baseGen vc j) = true then -baseGen vc j else baseGen vc j) = α j
          simp only [decide_eq_true_eq]
          have heq_prin : toPrincipalIdeal R K (α j) =
              toPrincipalIdeal R K (baseGen vc j) :=
            (hrel j).symm.trans (hbaseGen vc j)
          rcases (toPrincipalIdeal_imagQuad_eq_iff hd hsf hd1 hd3 _ _).mp heq_prin with h1 | h2
          · have hne : baseGen vc j ≠ -(baseGen vc j) := unit_ne_neg_self (baseGen vc j)
            rw [ite_eq_right (by rw [h1]; exact hne), h1]
          · rw [ite_eq_left h2, h2] }
  unfold imagQuadClassInjCount injCount
  rw [dite_eq_left hd, ← Nat.card_congr e, Nat.card_prod]
  have hbool : Nat.card (Fin N → Bool) = 2 ^ N := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hbool]
  congr 1
  refine Nat.card_congr
    { toFun := fun c => ⟨(P.homEquiv (ClassGroup R)).symm c.1, c.2⟩
      invFun := fun f =>
        ⟨P.homEquiv (ClassGroup R) f.1, by
          rw [(P.homEquiv (ClassGroup R)).symm_apply_apply]
          exact f.2⟩
      left_inv := fun c => Subtype.ext ((P.homEquiv (ClassGroup R)).apply_symm_apply c.1)
      right_inv := fun f => Subtype.ext ((P.homEquiv (ClassGroup R)).symm_apply_apply f.1) }

/-! ### Section 5: Degree-`3` (Bhargava-cube) presentations for all odd cyclic and product groups -/

private theorem sum_fin_two_spikes {K : ℕ} {a b : Fin K} (hab : a ≠ b) (va vb : ℕ) :
    (∑ i : Fin K, if i = a then va else if i = b then vb else 0) = va + vb := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
  simp only [↓reduceIte]
  congr 1
  have hb_mem : b ∈ (Finset.univ : Finset (Fin K)).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase _ _ hb_mem]
  simp only [hab.symm, ↓reduceIte]
  have hzero : ∀ x ∈ ((Finset.univ : Finset (Fin K)).erase a).erase b,
      (if x = a then va else if x = b then vb else 0) = 0 := by
    intro x hx
    have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    simp [hxa, hxb]
  rw [Finset.sum_eq_zero hzero, add_zero]

private theorem sum_fin_three_spikes {K : ℕ} {a b c : Fin K}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (va vb vc : ℕ) :
    (∑ i : Fin K, if i = a then va else if i = b then vb else if i = c then vc else 0) =
      va + vb + vc := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
  simp only [↓reduceIte]
  have hb_mem : b ∈ (Finset.univ : Finset (Fin K)).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase _ _ hb_mem]
  simp only [hab.symm, ↓reduceIte]
  have hc_mem : c ∈ ((Finset.univ : Finset (Fin K)).erase a).erase b :=
    Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩
  rw [← Finset.add_sum_erase _ _ hc_mem]
  simp only [hac.symm, hbc.symm, ↓reduceIte]
  have hzero : ∀ x ∈ (((Finset.univ : Finset (Fin K)).erase a).erase b).erase c,
      (if x = a then va else if x = b then vb else if x = c then vc else 0) = 0 := by
    intro x hx
    have hxc : x ≠ c := (Finset.mem_erase.mp hx).1
    have hxb : x ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hxa : x ≠ a :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2).1
    simp [hxa, hxb, hxc]
  rw [Finset.sum_eq_zero hzero, add_zero, add_assoc]

private theorem prod_fin_two_spikes {K : ℕ} {C : Type*} [CommGroup C] (x : Fin K → C)
    {a b : Fin K} (hab : a ≠ b) (ea eb : ℤ) :
    (∏ i : Fin K, (x i) ^ (if i = a then ea else if i = b then eb else 0)) =
      (x a) ^ ea * (x b) ^ eb := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  simp only [↓reduceIte]
  congr 1
  have hb_mem : b ∈ (Finset.univ : Finset (Fin K)).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.mul_prod_erase _ _ hb_mem]
  simp only [hab.symm, ↓reduceIte]
  have hone : ∀ y ∈ ((Finset.univ : Finset (Fin K)).erase a).erase b,
      (x y) ^ (if y = a then ea else if y = b then eb else (0 : ℤ)) = 1 := by
    intro y hy
    have hyb : y ≠ b := (Finset.mem_erase.mp hy).1
    have hya : y ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
    simp [hya, hyb]
  rw [Finset.prod_eq_one hone, mul_one]

private theorem prod_fin_three_spikes {K : ℕ} {C : Type*} [CommGroup C] (x : Fin K → C)
    {a b c : Fin K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ea eb ec : ℤ) :
    (∏ i : Fin K, (x i) ^ (if i = a then ea else if i = b then eb else if i = c then ec else 0)) =
      (x a) ^ ea * (x b) ^ eb * (x c) ^ ec := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  simp only [↓reduceIte]
  have hb_mem : b ∈ (Finset.univ : Finset (Fin K)).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.mul_prod_erase _ _ hb_mem]
  simp only [hab.symm, ↓reduceIte]
  have hc_mem : c ∈ ((Finset.univ : Finset (Fin K)).erase a).erase b :=
    Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩
  rw [← Finset.mul_prod_erase _ _ hc_mem]
  simp only [hac.symm, hbc.symm, ↓reduceIte]
  have hone : ∀ y ∈ (((Finset.univ : Finset (Fin K)).erase a).erase b).erase c,
      (x y) ^ (if y = a then ea else if y = b then eb else if y = c then ec else (0 : ℤ)) = 1 := by
    intro y hy
    have hyc : y ≠ c := (Finset.mem_erase.mp hy).1
    have hyb : y ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
    have hya : y ≠ a :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2).1
    simp [hya, hyb, hyc]
  rw [Finset.prod_eq_one hone, mul_one, mul_assoc]

/-- Pagano's degree-`3` `K × K` relation matrix for the odd cyclic group `ℤ / (2 K + 1) ℤ`
(`K ≥ 1`), with generators `g_i = i + 1 (mod 2 K + 1)` (`0 ≤ i < K`) and basis relations
`2 g_0 - g_1 = 0`, `g_0 + g_j - g_{j+1} = 0` (`1 ≤ j ≤ K - 2`), and `g_0 + 2 g_{K-1} = 0`
(or `3 g_0 = 0` when `K = 1`). -/
def oddCyclicDegThreeRel {K : ℕ} (hK : 1 ≤ K) (j i : Fin K) : ℤ :=
  if h2 : 2 ≤ K then
    if j.1 = 0 then
      if i = ⟨0, hK⟩ then 2 else if i = ⟨1, h2⟩ then -1 else 0
    else if hj : j.1 + 1 < K then
      if i = ⟨0, hK⟩ then 1 else if i = j then 1 else if i = ⟨j.1 + 1, hj⟩ then -1 else 0
    else
      if i = ⟨0, hK⟩ then 1 else if i = ⟨K - 1, by omega⟩ then 2 else 0
  else 3

/-- Every row of `oddCyclicDegThreeRel hK` has `ℓ₁`-norm equal to `3` (a Bhargava-cube degree-`3`
relation). -/
theorem oddCyclicDegThreeRel_l1_eq_three {K : ℕ} (hK : 1 ≤ K) (j : Fin K) :
    (∑ i : Fin K, (oddCyclicDegThreeRel hK j i).natAbs) = 3 := by
  unfold oddCyclicDegThreeRel
  by_cases h2 : 2 ≤ K
  · simp only [h2, ↓reduceDIte]
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ↓reduceIte]
      have hconv : ∀ i : Fin K,
          (if i = ⟨0, hK⟩ then (2 : ℤ) else if i = ⟨1, h2⟩ then -1 else 0).natAbs =
            if i = ⟨0, hK⟩ then 2 else if i = ⟨1, h2⟩ then 1 else 0 := by
        intro i; split_ifs <;> rfl
      simp_rw [hconv]
      have h01 : (⟨0, hK⟩ : Fin K) ≠ ⟨1, h2⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      exact sum_fin_two_spikes h01 2 1
    · simp only [hj0, ↓reduceIte]
      by_cases hj : j.1 + 1 < K
      · simp only [hj, ↓reduceDIte]
        have hconv : ∀ i : Fin K,
            (if i = ⟨0, hK⟩ then (1 : ℤ) else if i = j then 1
              else if i = ⟨j.1 + 1, hj⟩ then -1 else 0).natAbs =
              if i = ⟨0, hK⟩ then 1 else if i = j then 1
                else if i = ⟨j.1 + 1, hj⟩ then 1 else 0 := by
          intro i; split_ifs <;> rfl
        simp_rw [hconv]
        have h0j : (⟨0, hK⟩ : Fin K) ≠ j := fun h => hj0 (congrArg Fin.val h).symm
        have h0j1 : (⟨0, hK⟩ : Fin K) ≠ ⟨j.1 + 1, hj⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hjj1 : j ≠ ⟨j.1 + 1, hj⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        exact sum_fin_three_spikes h0j h0j1 hjj1 1 1 1
      · simp only [hj, ↓reduceDIte]
        have hconv : ∀ i : Fin K,
            (if i = ⟨0, hK⟩ then (1 : ℤ) else if i = ⟨K - 1, by omega⟩ then 2 else 0).natAbs =
              if i = ⟨0, hK⟩ then 1 else if i = ⟨K - 1, by omega⟩ then 2 else 0 := by
          intro i; split_ifs <;> rfl
        simp_rw [hconv]
        have h0last : (⟨0, hK⟩ : Fin K) ≠ ⟨K - 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        exact sum_fin_two_spikes h0last 1 2
  · have hK1 : K = 1 := by omega
    subst hK1
    simp

theorem oddCyclicDegThreeRel_iff {K : ℕ} (hK : 1 ≤ K) {C : Type*} [CommGroup C]
    (c : Fin K → C) :
    (∀ j : Fin K, ∏ i : Fin K, (c i) ^ (oddCyclicDegThreeRel hK j i) = 1) ↔
      (∀ i : Fin K, c i = (c ⟨0, hK⟩) ^ (i.1 + 1)) ∧ (c ⟨0, hK⟩) ^ (2 * K + 1) = 1 := by
  by_cases h2 : 2 ≤ K
  · constructor
    · intro hrel
      have h01 : (⟨0, hK⟩ : Fin K) ≠ ⟨1, h2⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hc1 : c ⟨1, h2⟩ = (c ⟨0, hK⟩) ^ 2 := by
        have h := hrel ⟨0, hK⟩
        unfold oddCyclicDegThreeRel at h
        simp only [h2, ↓reduceDIte, ↓reduceIte] at h
        rw [prod_fin_two_spikes c h01 2 (-1)] at h
        have h' : (c ⟨0, hK⟩) ^ 2 * (c ⟨1, h2⟩)⁻¹ = 1 := by simpa [sq] using h
        exact (mul_inv_eq_one.mp h').symm
      have hind : ∀ (n : ℕ) (hn : n < K), c ⟨n, hn⟩ = (c ⟨0, hK⟩) ^ (n + 1) := by
        intro n
        induction n with
        | zero =>
          intro hn
          have hfin : (⟨0, hn⟩ : Fin K) = ⟨0, hK⟩ := rfl
          rw [hfin, zero_add, pow_one]
        | succ m ih =>
          intro hm
          by_cases hm0 : m = 0
          · subst hm0
            exact hc1
          · have h := hrel ⟨m, by omega⟩
            unfold oddCyclicDegThreeRel at h
            have hlt : (⟨m, by omega⟩ : Fin K).1 + 1 < K := hm
            simp only [h2, ↓reduceDIte, hm0, ↓reduceIte, hlt] at h
            have h0m : (⟨0, hK⟩ : Fin K) ≠ ⟨m, by omega⟩ := by
              intro heq; exact hm0 (congrArg Fin.val heq).symm
            have h0m1 : (⟨0, hK⟩ : Fin K) ≠ ⟨m + 1, hm⟩ := by
              intro heq; have := congrArg Fin.val heq; dsimp at this; omega
            have hmm1 : (⟨m, by omega⟩ : Fin K) ≠ ⟨m + 1, hm⟩ := by
              intro heq; have := congrArg Fin.val heq; dsimp at this; omega
            rw [prod_fin_three_spikes c h0m h0m1 hmm1 1 1 (-1)] at h
            have h' : (c ⟨0, hK⟩ * c ⟨m, by omega⟩) * (c ⟨m + 1, hm⟩)⁻¹ = 1 := by
              simpa using h
            have heq_step : c ⟨m + 1, hm⟩ = c ⟨0, hK⟩ * c ⟨m, by omega⟩ :=
              (mul_inv_eq_one.mp h').symm
            rw [heq_step, ih (by omega), ← pow_succ']
      refine ⟨fun i => hind i.1 i.2, ?_⟩
      have hlast := hrel ⟨K - 1, by omega⟩
      unfold oddCyclicDegThreeRel at hlast
      have hne0 : (⟨K - 1, by omega⟩ : Fin K).1 ≠ 0 := by dsimp; omega
      have hnot_lt : ¬ ((⟨K - 1, by omega⟩ : Fin K).1 + 1 < K) := by dsimp; omega
      simp only [h2, ↓reduceDIte, hne0, ↓reduceIte, hnot_lt] at hlast
      have h0last : (⟨0, hK⟩ : Fin K) ≠ ⟨K - 1, by omega⟩ := by
        intro heq; exact hne0 (congrArg Fin.val heq).symm
      rw [prod_fin_two_spikes c h0last 1 2] at hlast
      have hck : c ⟨K - 1, by omega⟩ = (c ⟨0, hK⟩) ^ K := by
        have h1 := hind (K - 1) (by omega)
        have hk : K - 1 + 1 = K := by omega
        rwa [hk] at h1
      have hlast' : c ⟨0, hK⟩ * (c ⟨K - 1, by omega⟩) ^ 2 = 1 := by simpa [sq] using hlast
      rw [hck, ← pow_mul, ← pow_succ'] at hlast'
      have hexp : K * 2 + 1 = 2 * K + 1 := by omega
      rwa [hexp] at hlast'
    · rintro ⟨hc, hpow⟩ j
      unfold oddCyclicDegThreeRel
      simp only [h2, ↓reduceDIte]
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceIte]
        have h01 : (⟨0, hK⟩ : Fin K) ≠ ⟨1, h2⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [prod_fin_two_spikes c h01 2 (-1), hc ⟨1, h2⟩]
        dsimp
        simp [sq]
      · simp only [hj0, ↓reduceIte]
        by_cases hj : j.1 + 1 < K
        · simp only [hj, ↓reduceDIte]
          have h0j : (⟨0, hK⟩ : Fin K) ≠ j := fun h => hj0 (congrArg Fin.val h).symm
          have h0j1 : (⟨0, hK⟩ : Fin K) ≠ ⟨j.1 + 1, hj⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hjj1 : j ≠ ⟨j.1 + 1, hj⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [prod_fin_three_spikes c h0j h0j1 hjj1 1 1 (-1), hc j, hc ⟨j.1 + 1, hj⟩]
          dsimp
          rw [zpow_one, zpow_one, zpow_neg_one, pow_succ' (c ⟨0, hK⟩) (j.1 + 1), mul_inv_cancel]
        · simp only [hj, ↓reduceDIte]
          have h0last : (⟨0, hK⟩ : Fin K) ≠ ⟨K - 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [prod_fin_two_spikes c h0last 1 2, hc ⟨K - 1, by omega⟩]
          dsimp
          have hk : K - 1 + 1 = K := by omega
          rw [hk, zpow_one]
          have h2pow : ((c ⟨0, hK⟩) ^ K) ^ (2 : ℤ) = (c ⟨0, hK⟩) ^ (2 * K) := by
            rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, ← pow_mul, mul_comm]
          rw [h2pow, ← pow_succ', hpow]
  · have hK1 : K = 1 := by omega
    subst hK1
    constructor
    · intro hrel
      have h0 := hrel ⟨0, by omega⟩
      unfold oddCyclicDegThreeRel at h0
      have hn2 : ¬ (2 ≤ 1) := by omega
      simp only [hn2, ↓reduceDIte, Fin.prod_univ_one] at h0
      refine ⟨fun i => ?_, by simpa using h0⟩
      fin_cases i
      simp
    · rintro ⟨_, hpow⟩ j
      fin_cases j
      unfold oddCyclicDegThreeRel
      have hn2 : ¬ (2 ≤ 1) := by omega
      simp only [hn2, ↓reduceDIte, Fin.prod_univ_one]
      simpa using hpow

/-- Explicit degree-`3` `GroupRelationPresentation` of `Multiplicative (ZMod (2 * K + 1))` for
every `K ≥ 1`. Every basis relation row has `ℓ₁`-norm equal to `3` (`oddCyclicDegThreeRel_l1_eq_three`). -/
def oddCyclicDegThreePresentation {K : ℕ} (hK : 1 ≤ K) :
    GroupRelationPresentation K (Multiplicative (ZMod (2 * K + 1))) where
  gen i := Multiplicative.ofAdd ((i.1 + 1 : ℕ) : ZMod (2 * K + 1))
  rel := oddCyclicDegThreeRel hK
  gen_closure := by
    have _ : NeZero (2 * K + 1) := ⟨by omega⟩
    rw [eq_top_iff]
    intro x _
    have hx : x = (Multiplicative.ofAdd (1 : ZMod (2 * K + 1))) ^ (Multiplicative.toAdd x).val := by
      rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
    rw [hx]
    refine Subgroup.pow_mem _ (Subgroup.subset_closure ?_) _
    exact ⟨⟨0, hK⟩, by simp⟩
  homEquiv C _ :=
    have _ : NeZero (2 * K + 1) := ⟨by omega⟩
    { toFun := fun f =>
        ⟨fun i => f (Multiplicative.ofAdd ((i.1 + 1 : ℕ) : ZMod (2 * K + 1))), by
          refine (oddCyclicDegThreeRel_iff hK _).mpr ⟨fun i => ?_, ?_⟩
          · dsimp
            rw [← map_pow, ← ofAdd_nsmul]
            simp
          · dsimp
            rw [← map_pow, ← ofAdd_nsmul]
            simp⟩
      invFun := fun ⟨c, hc⟩ =>
        let hpair := (oddCyclicDegThreeRel_iff hK c).mp hc
        { toFun := fun x => (c ⟨0, hK⟩) ^ (Multiplicative.toAdd x).val
          map_one' := by
            change (c ⟨0, hK⟩) ^ (0 : ZMod (2 * K + 1)).val = 1
            simp
          map_mul' := fun x y => by
            change (c ⟨0, hK⟩) ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
              (c ⟨0, hK⟩) ^ (Multiplicative.toAdd x).val *
                (c ⟨0, hK⟩) ^ (Multiplicative.toAdd y).val
            rw [← pow_add, ZMod.val_add]
            have hdiv := Nat.div_add_mod
              ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) (2 * K + 1)
            conv_rhs => rw [← hdiv]
            rw [pow_add, pow_mul, hpair.2, one_pow, one_mul] }
      left_inv := fun f => MonoidHom.ext fun x => by
        dsimp only
        change f (Multiplicative.ofAdd (1 : ZMod (2 * K + 1))) ^ (Multiplicative.toAdd x).val = f x
        rw [← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
      right_inv := fun ⟨c, hc⟩ => by
        apply Subtype.ext
        funext i
        have hpair := (oddCyclicDegThreeRel_iff hK c).mp hc
        have hlt : i.1 + 1 < 2 * K + 1 := by omega
        have hval : (((i.1 + 1 : ℕ) : ZMod (2 * K + 1))).val = i.1 + 1 :=
          ZMod.val_natCast_of_lt hlt
        change (c ⟨0, hK⟩) ^ (((i.1 + 1 : ℕ) : ZMod (2 * K + 1))).val = c i
        rw [hval, ← hpair.1 i] }
  homEquiv_apply _ _ := rfl

/-- Block-diagonal direct-product presentation of `H₁ × H₂`, preserving row `ℓ₁`-degrees. -/
def GroupRelationPresentation.prod {N₁ N₂ : ℕ} {H₁ H₂ : Type}
    [CommGroup H₁] [CommGroup H₂]
    (P₁ : GroupRelationPresentation N₁ H₁) (P₂ : GroupRelationPresentation N₂ H₂) :
    GroupRelationPresentation (N₁ + N₂) (H₁ × H₂) where
  gen := Fin.append (fun i => (P₁.gen i, 1)) (fun i => (1, P₂.gen i))
  rel j i :=
    (Fin.addCases
      (fun j₁ : Fin N₁ => Fin.addCases (fun i₁ : Fin N₁ => P₁.rel j₁ i₁) (fun _ : Fin N₂ => 0) i)
      (fun j₂ : Fin N₂ => Fin.addCases (fun _ : Fin N₁ => 0) (fun i₂ : Fin N₂ => P₂.rel j₂ i₂) i)
      j)
  gen_closure := by
    rw [eq_top_iff]
    rintro ⟨x₁, x₂⟩ _
    have hmul : (x₁, x₂) = (x₁, (1 : H₂)) * ((1 : H₁), x₂) := by simp
    rw [hmul]
    refine Subgroup.mul_mem _ ?_ ?_
    · have hle₁ : Subgroup.closure (Set.range P₁.gen) ≤
          (Subgroup.closure (Set.range
            (Fin.append (fun i => (P₁.gen i, (1 : H₂))) (fun i => ((1 : H₁), P₂.gen i))))).comap
            (MonoidHom.inl H₁ H₂) := by
        rw [Subgroup.closure_le]
        rintro _ ⟨i₁, rfl⟩
        exact Subgroup.subset_closure ⟨Fin.castAdd N₂ i₁, by simp [Fin.append_left]⟩
      have hx₁ : x₁ ∈ Subgroup.closure (Set.range P₁.gen) := by
        rw [P₁.gen_closure]; exact Subgroup.mem_top x₁
      exact hle₁ hx₁
    · have hle₂ : Subgroup.closure (Set.range P₂.gen) ≤
          (Subgroup.closure (Set.range
            (Fin.append (fun i => (P₁.gen i, (1 : H₂))) (fun i => ((1 : H₁), P₂.gen i))))).comap
            (MonoidHom.inr H₁ H₂) := by
        rw [Subgroup.closure_le]
        rintro _ ⟨i₂, rfl⟩
        exact Subgroup.subset_closure ⟨Fin.natAdd N₁ i₂, by simp [Fin.append_right]⟩
      have hx₂ : x₂ ∈ Subgroup.closure (Set.range P₂.gen) := by
        rw [P₂.gen_closure]; exact Subgroup.mem_top x₂
      exact hle₂ hx₂
  homEquiv C _ :=
    let eProd : ((H₁ × H₂) →* C) ≃ ((H₁ →* C) × (H₂ →* C)) :=
      { toFun := fun f => (f.comp (MonoidHom.inl H₁ H₂), f.comp (MonoidHom.inr H₁ H₂))
        invFun := fun ⟨f₁, f₂⟩ => f₁.coprod f₂
        left_inv := fun f => MonoidHom.ext fun ⟨x₁, x₂⟩ => by
          change f (x₁, 1) * f (1, x₂) = f (x₁, x₂)
          rw [← map_mul]; simp
        right_inv := fun ⟨f₁, f₂⟩ => Prod.ext
          (MonoidHom.ext fun x₁ => by change f₁ x₁ * f₂ 1 = f₁ x₁; simp)
          (MonoidHom.ext fun x₂ => by change f₁ 1 * f₂ x₂ = f₂ x₂; simp) }
    eProd.trans
      (((P₁.homEquiv C).prodCongr (P₂.homEquiv C)).trans
        { toFun := fun ⟨c₁, c₂⟩ =>
            ⟨Fin.append c₁.1 c₂.1, fun j => by
              refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
              · simp only [Fin.addCases_left, Fin.addCases_right, Fin.prod_univ_add,
                  Fin.append_left, Fin.append_right, zpow_zero, Finset.prod_const_one, mul_one]
                exact c₁.2 j₁
              · simp only [Fin.addCases_left, Fin.addCases_right, Fin.prod_univ_add,
                  Fin.append_left, Fin.append_right, zpow_zero, Finset.prod_const_one, one_mul]
                exact c₂.2 j₂⟩
          invFun := fun ⟨c, hc⟩ =>
            (⟨fun i₁ => c (Fin.castAdd N₂ i₁), fun j₁ => by
              have h := hc (Fin.castAdd N₂ j₁)
              simpa [Fin.addCases_left, Fin.prod_univ_add] using h⟩,
             ⟨fun i₂ => c (Fin.natAdd N₁ i₂), fun j₂ => by
              have h := hc (Fin.natAdd N₁ j₂)
              simpa [Fin.addCases_right, Fin.prod_univ_add] using h⟩)
          left_inv := fun ⟨c₁, c₂⟩ => by
            apply Prod.ext <;> apply Subtype.ext <;> funext i
            · exact Fin.append_left c₁.1 c₂.1 i
            · exact Fin.append_right c₁.1 c₂.1 i
          right_inv := fun ⟨c, _⟩ => by
            apply Subtype.ext
            funext i
            refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
            · exact Fin.append_left _ _ i₁
            · exact Fin.append_right _ _ i₂ })
  homEquiv_apply {C} _ f i := by
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_fn_mk,
        Fin.append_left]
      exact P₁.homEquiv_apply (f.comp (MonoidHom.inl H₁ H₂)) i₁
    · simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_fn_mk,
        Fin.append_right]
      exact P₂.homEquiv_apply (f.comp (MonoidHom.inr H₁ H₂)) i₂

/-- Taking the block-diagonal product of two presentations preserves uniform row `ℓ₁`-degree `D`. -/
theorem GroupRelationPresentation.prod_l1_eq {N₁ N₂ D : ℕ} {H₁ H₂ : Type}
    [CommGroup H₁] [CommGroup H₂]
    (P₁ : GroupRelationPresentation N₁ H₁) (P₂ : GroupRelationPresentation N₂ H₂)
    (h₁ : ∀ j₁ : Fin N₁, (∑ i₁ : Fin N₁, (P₁.rel j₁ i₁).natAbs) = D)
    (h₂ : ∀ j₂ : Fin N₂, (∑ i₂ : Fin N₂, (P₂.rel j₂ i₂).natAbs) = D)
    (j : Fin (N₁ + N₂)) :
    (∑ i : Fin (N₁ + N₂), ((P₁.prod P₂).rel j i).natAbs) = D := by
  refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
  · simp only [GroupRelationPresentation.prod, Fin.addCases_left, Fin.addCases_right,
      Fin.sum_univ_add, Int.natAbs_zero, Finset.sum_const_zero, add_zero]
    exact h₁ j₁
  · simp only [GroupRelationPresentation.prod, Fin.addCases_left, Fin.addCases_right,
      Fin.sum_univ_add, Int.natAbs_zero, Finset.sum_const_zero, zero_add]
    exact h₂ j₂

end TruthMines.CohenLenstraImaginaryQuadratic
