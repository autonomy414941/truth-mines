module

public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TruthMines.Core.NumberTheory.ClassGroups.RadicandDensity

/-!
# Pontryagin duality, homomorphism moments, units, and relation-lattice parametrization

This module establishes the algebraic and ideal-theoretic bridge from imaginary quadratic surjection
moments `imagQuadSurjMoment H X` to injective class-group embeddings, unconstrained homomorphism
moments, and principal-ideal relation-lattice counting:

1. **Pontryagin duality (`surjCount_eq_injCount` & `card_hom_comm`)**: for every pair of finite
   commutative groups `C` and `H`, `|Hom(C, H)| = |Hom(H, C)|` and `|Surj(C, H)| = |Inj(H, C)|`.
2. **Subgroup-lattice decomposition (`imagQuadClassHomCount_eq_sum_subgroup_surjCount` &
   `imagQuadHomMoment_eq_sum_subgroup_surjMoment`)**: for every finite commutative group `H`,
   `|Hom(H, Cl(𝓞_{ℚ(√d)}))| = ∑_{L ≤ H} |Surj(Cl(𝓞_{ℚ(√d)}), L)|`.
3. **Explicit unit group (`imagQuadUnit_eq_one_or_neg_one`)**: for every negative squarefree
   `d ∉ {-1, -3}`, `(𝓞 (ℚ(√d)))ˣ = {1, -1}` (`|𝓞ˣ| = 2`), so two fractional-ideal generators in
   `(ℚ(√d))ˣ` generate the same principal fractional ideal if and only if they differ by `±1`.
4. **Principal-ideal relation-lattice parametrization (`card_relationGeneratorData_eq`)**: for every
   `N × N` relation presentation `P` of a finite commutative group `H` and every negative squarefree
   `d ∉ {-1, -3}`, `Nat.card (RelationGeneratorData P hd σ) = 2 ^ N * imagQuadClassHomCount H d`.
5. **Cyclic cubic presentation (`cyclicThreePresentation`)**: explicit `1 × 1` presentation of
   `Multiplicative (ZMod 3)` by the single relation `g ^ 3 = 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.ClassGroups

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

/-! ### Section 2: Unconstrained homomorphism counts and subgroup-lattice decomposition -/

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
theorem exists_nat_imagQuadNormQ {d : ℤ} (hd : d < 0) (hsf : Squarefree d) :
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

/-! ### Section 4: Principal-ideal relation-lattice parametrization -/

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

/-! ### Section 5: Cyclic cubic presentation `g ^ 3 = 1` -/

/-- Explicit `1 × 1` presentation of `Multiplicative (ZMod 3)` by the single relation `g ^ 3 = 1`. -/
def cyclicThreePresentation : GroupRelationPresentation 1 (Multiplicative (ZMod 3)) where
  gen _ := Multiplicative.ofAdd (1 : ZMod 3)
  rel _ _ := 3
  gen_closure := by
    rw [eq_top_iff]
    intro x _
    have hx : x = (Multiplicative.ofAdd (1 : ZMod 3)) ^ (Multiplicative.toAdd x).val := by
      rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
    rw [hx]
    refine Subgroup.pow_mem _ (Subgroup.subset_closure ?_) _
    exact ⟨0, rfl⟩
  homEquiv C _ :=
    { toFun := fun f =>
        ⟨fun _ => f (Multiplicative.ofAdd (1 : ZMod 3)), fun _ => by
          rw [Fin.prod_univ_one]
          change f (Multiplicative.ofAdd (1 : ZMod 3)) ^ (3 : ℤ) = 1
          rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, ← map_pow, ← ofAdd_nsmul,
            nsmul_one, ZMod.natCast_self]
          exact map_one f⟩
      invFun := fun ⟨c, hc⟩ =>
        have hc3 : (c 0) ^ 3 = 1 := by
          have h0 := hc 0
          rw [Fin.prod_univ_one] at h0
          change (c 0) ^ (3 : ℤ) = 1 at h0
          rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast] at h0
          exact h0
        { toFun := fun x => (c 0) ^ (Multiplicative.toAdd x).val
          map_one' := by
            change (c 0) ^ (0 : ZMod 3).val = 1
            simp
          map_mul' := fun x y => by
            change (c 0) ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
              (c 0) ^ (Multiplicative.toAdd x).val * (c 0) ^ (Multiplicative.toAdd y).val
            rw [← pow_add, ZMod.val_add]
            have hdiv := Nat.div_add_mod
              ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) 3
            conv_rhs => rw [← hdiv]
            rw [pow_add, pow_mul, hc3, one_pow, one_mul] }
      left_inv := fun f => MonoidHom.ext fun x => by
        dsimp only
        change f (Multiplicative.ofAdd (1 : ZMod 3)) ^ (Multiplicative.toAdd x).val = f x
        rw [← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
      right_inv := fun ⟨c, hc⟩ => by
        dsimp only
        apply Subtype.ext
        funext i
        fin_cases i
        change (c 0) ^ (1 : ZMod 3).val = c 0
        have h1 : (1 : ZMod 3).val = 1 := rfl
        rw [h1, pow_one] }
  homEquiv_apply _ _ := rfl

end TruthMines.Core.NumberTheory.ClassGroups
