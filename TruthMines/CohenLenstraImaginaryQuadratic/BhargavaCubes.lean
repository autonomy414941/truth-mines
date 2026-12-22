module

public import TruthMines.CohenLenstraImaginaryQuadratic.GaussReducedForms

/-!
# Bhargava `2 × 2 × 2` cubes, Hessian cubic parametrization (`H = C₃`), and linked relation cubes

For every negative squarefree integer `d < 0`, let `Δ = imagQuadDiscr d` be the fundamental
discriminant of `ℚ(√d)`. This module constructs the exact Bhargava `2 × 2 × 2` integer-cube
parametrization of degree-`3` principal-ideal relations `I₁ * I₂ * I₃ = (β)` in `𝓞 (ℚ(√d))`,
without localization or non-maximality exceptions:

1. **Automatic primitivity and conjugate-ideal norm factorization**:
   Every integer triple `(a, b, c)` with `b ^ 2 - 4 * a * c = imagQuadDiscr d` satisfies
   `∃ ua ub uc : ℤ, ua * a + ub * b + uc * c = 1` (`quadFormTriple_isCoprime`), and
   `quadFormRawIdeal hd hsf a b * quadFormRawIdeal hd hsf a (-b) = Ideal.span {(a : 𝓞 (ℚ(√d)))}`
   (`quadFormRawIdeal_mul_neg_eq_span`).
2. **Bhargava `2 × 2 × 2` integer cubes (`BhargavaCube`)**:
   Every `2 × 2 × 2` integer cube `A : Fin 2 → Fin 2 → Fin 2 → ℤ` has three slice binary quadratic
   forms `bhargavaSlice₁ A`, `bhargavaSlice₂ A`, `bhargavaSlice₃ A` sharing the same discriminant
   `bhargavaCubeDiscr A` and satisfying the universal norm syzygy
   `(bhargavaCubeTrace A) ^ 2 - bhargavaCubeDiscr A * (-A 0 0 0) ^ 2 = 4 * a₁ * a₂ * a₃`.
   For any three positive-definite triples `(a₁, b₁, c₁), (a₂, b₂, c₂), (a₃, b₃, c₃)` of
   discriminant `imagQuadDiscr d`, integer `2 × 2 × 2` cubes with those three slices are in exact
   bijection (`bhargavaCubeEquivTripleGen`) with generators `β ∈ 𝓞 (ℚ(√d))` satisfying
   `I(a₁, b₁) * I(a₂, b₂) * I(a₃, b₃) = Ideal.span {β}`.
3. **Symmetric Hessian parametrization for `H = C₃` (Davenport–Heilbronn check)**:
   When all three slices coincide with a `GaussReducedForm d`, the cube is automatically symmetric
   (`bhargavaCube_symmetric_of_eq_slices`) and reduces to an integer quadruple `(p, q₁, r₁, s) ∈ ℤ⁴`
   whose Hessian `(q₁^2 - p r₁, q₁ r₁ - p s, r₁^2 - q₁ s)` is Gauss reduced
   (`HessianReducedCubicTuple d`). For `d ∉ {-1, -3}`, `HessianReducedCubicTuple d` has cardinality
   `2 * imagQuadClassHomCount (Multiplicative (ZMod 3)) d`, separating into `2` trivial-class tuples
   (`p = 0 ↔ a = 1`) and `PosHessianReducedCubicTuple d` (`p > 0`), which has exact cardinality
   `imagQuadClassSurjCount (Multiplicative (ZMod 3)) d` and automatic cusp cutoff
   `imagQuadAbsDiscr d ≤ 4 * a ^ 3`, `3 * p ^ 2 ≤ 4 * a`, `27 * p ^ 4 ≤ 16 * imagQuadAbsDiscr d`.
4. **Linked Bhargava cubes for `H = C₅` and all odd cyclic degree-`3` presentations**:
   Combines `oddCyclicDegThreePresentation` (`RelationLattices.lean`) with
   `quadFormRawIdeal_mul_neg_eq_span` and `bhargavaCubeEquivTripleGen` to parameterize
   `RelationGeneratorData` for `Multiplicative (ZMod (2 * K + 1))` (`K ≥ 1`, including `H = C₅` at
   `K = 2`) by `K` linked `2 × 2 × 2` Bhargava cubes over `GaussReducedForm d`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.CohenLenstraImaginaryQuadratic

open scoped Classical nonZeroDivisors

/-! ### Section 1: Automatic primitivity, Galois conjugation on `𝓞(ℚ(√d))`, and `I * Ī = (a)` -/

/-- Every integer triple `(a, b, c)` of fundamental discriminant `b ^ 2 - 4 * a * c = imagQuadDiscr d`
(`d < 0` squarefree) is primitive: `∃ ua ub uc : ℤ, ua * a + ub * b + uc * c = 1`. -/
theorem quadFormTriple_isCoprime {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    {a b c : ℤ} (hdisc : b ^ 2 - 4 * a * c = imagQuadDiscr d) :
    ∃ ua ub uc : ℤ, ua * a + ub * b + uc * c = 1 := by
  let g₁ : ℕ := Int.gcd a b
  let g : ℕ := Int.gcd (g₁ : ℤ) c
  have hg_ne_zero : g ≠ 0 := by
    intro hg0
    have hgc : (g₁ : ℤ) = 0 ∧ c = 0 := Int.gcd_eq_zero_iff.mp hg0
    have hg10 : g₁ = 0 := by exact_mod_cast hgc.1
    have hab : a = 0 ∧ b = 0 := Int.gcd_eq_zero_iff.mp hg10
    rw [hab.1, hab.2, hgc.2] at hdisc
    have hΔ : imagQuadDiscr d < 0 := by
      rw [imagQuadDiscr_eq_neg_absDiscr hd hsf]
      have := three_le_imagQuadAbsDiscr hd hsf
      omega
    omega
  have hg1 : g = 1 := by
    by_contra hg_ne1
    let p : ℕ := g.minFac
    have hp : Nat.Prime p := Nat.minFac_prime hg_ne1
    have hp_dvd_g : (p : ℤ) ∣ (g : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd g)
    have hp_dvd_g1 : (p : ℤ) ∣ (g₁ : ℤ) := dvd_trans hp_dvd_g (Int.gcd_dvd_left (g₁ : ℤ) c)
    obtain ⟨a', ha'⟩ : (p : ℤ) ∣ a := dvd_trans hp_dvd_g1 (Int.gcd_dvd_left a b)
    obtain ⟨b', hb'⟩ : (p : ℤ) ∣ b := dvd_trans hp_dvd_g1 (Int.gcd_dvd_right a b)
    obtain ⟨c', hc'⟩ : (p : ℤ) ∣ c := dvd_trans hp_dvd_g (Int.gcd_dvd_right (g₁ : ℤ) c)
    have hp_not_unit : ¬ IsUnit (p : ℤ) := by
      rw [Int.isUnit_iff]
      have := hp.two_le
      omega
    have hdisc_p : (p : ℤ) ^ 2 * (b' ^ 2 - 4 * a' * c') = imagQuadDiscr d := by
      rw [← hdisc, ha', hb', hc']; ring
    unfold imagQuadDiscr at hdisc_p
    split_ifs at hdisc_p with hd1
    · exact hp_not_unit (hsf (p : ℤ) ⟨b' ^ 2 - 4 * a' * c', by linarith⟩)
    · by_cases hp2 : p = 2
      · rw [hp2] at hdisc_p
        norm_num at hdisc_p
        have hd_eq : d = b' ^ 2 - 4 * a' * c' := by linarith
        have hb2 : b' % 2 = 0 ∨ b' % 2 = 1 := by omega
        rcases hb2 with hbe | hbo
        · obtain ⟨b'', rfl⟩ := Int.dvd_of_emod_eq_zero hbe
          have h2_unit : IsUnit (2 : ℤ) := hsf 2 ⟨b'' ^ 2 - a' * c', by linarith⟩
          rw [Int.isUnit_iff] at h2_unit
          omega
        · have hk : b' = 2 * (b' / 2) + 1 := by omega
          have hb_sq : b' ^ 2 = 4 * ((b' / 2) ^ 2 + (b' / 2)) + 1 := by
            linear_combination (b' + 2 * (b' / 2) + 1) * hk
          have hd_mod : d = 4 * ((b' / 2) ^ 2 + (b' / 2) - a' * c') + 1 := by linarith
          omega
      · have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
        have hpZ_odd : (p : ℤ) = 2 * ((p : ℤ) / 2) + 1 := by omega
        let k : ℤ := ((p : ℤ) / 2) ^ 2 + ((p : ℤ) / 2)
        have hp_sq : (p : ℤ) ^ 2 = 4 * k + 1 := by
          dsimp [k]; linear_combination ((p : ℤ) + 2 * ((p : ℤ) / 2) + 1) * hpZ_odd
        let M : ℤ := b' ^ 2 - 4 * a' * c'
        have hM4 : (4 * k + 1) * M = 4 * d := by
          dsimp [M]; rw [← hp_sq]; exact hdisc_p
        have hM_eq : M = 4 * (d - k * M) := by linarith
        have hd_div : d = (p : ℤ) * (p : ℤ) * (d - k * M) := by
          have h4d : 4 * d = 4 * ((4 * k + 1) * (d - k * M)) := by
            linear_combination -hM4 + (4 * k + 1) * hM_eq
          have h1 : d = (4 * k + 1) * (d - k * M) := by linarith
          have hp2_mul : (p : ℤ) * (p : ℤ) = 4 * k + 1 := by linear_combination hp_sq
          rw [hp2_mul]
          exact h1
        exact hp_not_unit (hsf (p : ℤ) ⟨d - k * M, hd_div⟩)
  have hbez1 : (g₁ : ℤ) = a * Int.gcdA a b + b * Int.gcdB a b := Int.gcd_eq_gcd_ab a b
  have hbez2 : (g : ℤ) = (g₁ : ℤ) * Int.gcdA (g₁ : ℤ) c + c * Int.gcdB (g₁ : ℤ) c :=
    Int.gcd_eq_gcd_ab (g₁ : ℤ) c
  rw [hg1, Nat.cast_one] at hbez2
  exact ⟨Int.gcdA a b * Int.gcdA (g₁ : ℤ) c, Int.gcdB a b * Int.gcdA (g₁ : ℤ) c,
    Int.gcdB (g₁ : ℤ) c, by linear_combination -hbez2 - Int.gcdA (g₁ : ℤ) c * hbez1⟩

/-- Galois conjugation `z ↦ z̄` restricted to the ring of integers `𝓞 (ℚ(√d))` as a ring
endomorphism. -/
noncomputable def imagQuadConjInt {d : ℤ} (hd : d < 0) :
    letI := imagQuadField_fact hd
    NumberField.RingOfIntegers (ImagQuadField d) →+*
      NumberField.RingOfIntegers (ImagQuadField d) :=
  letI := imagQuadField_fact hd
  { toFun := fun z =>
      ⟨imagQuadConj d (z : ImagQuadField d), by
        have hz : IsIntegral ℤ (z : ImagQuadField d) :=
          (NumberField.RingOfIntegers.isIntegral_coe z)
        exact hz.map (imagQuadConj d)⟩
    map_one' := Subtype.ext (map_one (imagQuadConj d))
    map_mul' := fun x y => Subtype.ext (map_mul (imagQuadConj d) _ _)
    map_zero' := Subtype.ext (map_zero (imagQuadConj d))
    map_add' := fun x y => Subtype.ext (map_add (imagQuadConj d) _ _) }

theorem coe_imagQuadConjInt {d : ℤ} (hd : d < 0) :
    letI := imagQuadField_fact hd
    ∀ z : NumberField.RingOfIntegers (ImagQuadField d),
      ((imagQuadConjInt hd z : NumberField.RingOfIntegers (ImagQuadField d)) : ImagQuadField d) =
        imagQuadConj d (z : ImagQuadField d) :=
  fun _ => rfl

theorem imagQuadConjInt_involutive {d : ℤ} (hd : d < 0) :
    letI := imagQuadField_fact hd
    Function.Involutive (imagQuadConjInt hd) := by
  let _ := imagQuadField_fact hd
  intro z
  apply Subtype.ext
  change imagQuadConj d (imagQuadConj d (z : ImagQuadField d)) = (z : ImagQuadField d)
  ext
  · rfl
  · simp

theorem imagQuadConjInt_mul_self_coe {d : ℤ} (hd : d < 0) :
    letI := imagQuadField_fact hd
    ∀ z : NumberField.RingOfIntegers (ImagQuadField d),
      ((z * imagQuadConjInt hd z : NumberField.RingOfIntegers (ImagQuadField d)) :
        ImagQuadField d) =
        algebraMap ℚ (ImagQuadField d) (imagQuadNormQ d (z : ImagQuadField d)) := by
  let _ := imagQuadField_fact hd
  intro z
  change (z : ImagQuadField d) * imagQuadConj d (z : ImagQuadField d) = _
  unfold imagQuadNormQ
  ext
  · simp only [MonoidHom.coe_mk, OneHom.coe_mk, QuadraticAlgebra.re_mul,
      imagQuadConj_re, imagQuadConj_im, imagQuad_algebraMap_re]
    ring
  · simp only [QuadraticAlgebra.im_mul, imagQuadConj_re, imagQuadConj_im,
      imagQuad_algebraMap_im]
    ring

theorem imagQuadConjInt_gaussThetaInt {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    {a b c : ℤ} (hdisc : b ^ 2 - 4 * a * c = imagQuadDiscr d) :
    letI := imagQuadField_fact hd
    imagQuadConjInt hd (gaussThetaInt hd hsf b) = -gaussThetaInt hd hsf (-b) := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  have hdisc_neg : (-b) ^ 2 - 4 * a * c = imagQuadDiscr d := by linear_combination hdisc
  apply IsFractionRing.injective (NumberField.RingOfIntegers (ImagQuadField d)) (ImagQuadField d)
  simp only [map_neg]
  change imagQuadConj d ((gaussThetaInt hd hsf b : _) : ImagQuadField d) =
    -((gaussThetaInt hd hsf (-b) : _) : ImagQuadField d)
  rw [coe_gaussThetaInt hd hsf hdisc, coe_gaussThetaInt hd hsf hdisc_neg]
  unfold gaussThetaVal
  split_ifs <;> (ext <;> simp [Int.cast_neg, neg_div])

/-- Conjugate-ideal norm factorization: for every triple `(a, b, c)` of fundamental discriminant
`b ^ 2 - 4 * a * c = imagQuadDiscr d` (`d < 0` squarefree),
`quadFormRawIdeal hd hsf a b * quadFormRawIdeal hd hsf a (-b) = Ideal.span {(a : 𝓞 (ℚ(√d)))}`. -/
theorem quadFormRawIdeal_mul_neg_eq_span {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    {a b c : ℤ} (hdisc : b ^ 2 - 4 * a * c = imagQuadDiscr d) :
    letI := imagQuadField_fact hd
    quadFormRawIdeal hd hsf a b * quadFormRawIdeal hd hsf a (-b) =
      Ideal.span {(a : NumberField.RingOfIntegers (ImagQuadField d))} := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  let R := NumberField.RingOfIntegers (ImagQuadField d)
  have hdisc_neg : (-b) ^ 2 - 4 * a * c = imagQuadDiscr d := by linear_combination hdisc
  let θ_pos : R := gaussThetaInt hd hsf b
  let θ_neg : R := gaussThetaInt hd hsf (-b)
  have hprod : θ_pos * (-θ_neg) = (a : R) * (c : R) := by
    apply IsFractionRing.injective R (ImagQuadField d)
    simp only [map_mul, map_neg]
    change (θ_pos : ImagQuadField d) * -(θ_neg : ImagQuadField d) =
      (a : ImagQuadField d) * (c : ImagQuadField d)
    rw [coe_gaussThetaInt hd hsf hdisc, coe_gaussThetaInt hd hsf hdisc_neg,
      gaussThetaVal_mul_neg_neg hdisc]
    push_cast
    ring
  have hsub : θ_pos - θ_neg = (b : R) := by
    apply IsFractionRing.injective R (ImagQuadField d)
    simp only [map_sub]
    change (θ_pos : ImagQuadField d) - (θ_neg : ImagQuadField d) = (b : ImagQuadField d)
    rw [coe_gaussThetaInt hd hsf hdisc, coe_gaussThetaInt hd hsf hdisc_neg]
    unfold gaussThetaVal
    split_ifs
    · ext
      · simp only [QuadraticAlgebra.re_sub, imagQuad_intCast_re, Int.cast_neg]; ring
      · simp only [QuadraticAlgebra.im_sub, imagQuad_intCast_im, Int.cast_neg]; ring
    · ext
      · simp only [QuadraticAlgebra.re_sub, imagQuad_intCast_re, Int.cast_neg]; ring
      · simp only [QuadraticAlgebra.im_sub, imagQuad_intCast_im, Int.cast_neg]; ring
  apply le_antisymm
  · rw [Ideal.mul_le]
    intro u hu v hv
    obtain ⟨x₁, y₁, rfl⟩ := (mem_quadFormRawIdeal_iff hd hsf hdisc u).mp hu
    obtain ⟨x₂, y₂, rfl⟩ := (mem_quadFormRawIdeal_iff hd hsf hdisc_neg v).mp hv
    rw [Ideal.mem_span_singleton]
    refine ⟨(x₁ : R) * (x₂ : R) * (a : R) + (x₁ : R) * (y₂ : R) * θ_neg +
      (y₁ : R) * (x₂ : R) * θ_pos - (y₁ : R) * (y₂ : R) * (c : R), ?_⟩
    simp only [zsmul_eq_mul]
    calc
      ((x₁ : R) * (a : R) + (y₁ : R) * θ_pos) * ((x₂ : R) * (a : R) + (y₂ : R) * θ_neg)
        = (a : R) * ((x₁ : R) * (x₂ : R) * (a : R) + (x₁ : R) * (y₂ : R) * θ_neg +
            (y₁ : R) * (x₂ : R) * θ_pos) - (y₁ : R) * (y₂ : R) * (θ_pos * (-θ_neg)) := by ring
      _ = (a : R) * ((x₁ : R) * (x₂ : R) * (a : R) + (x₁ : R) * (y₂ : R) * θ_neg +
            (y₁ : R) * (x₂ : R) * θ_pos) - (y₁ : R) * (y₂ : R) * ((a : R) * (c : R)) := by
            rw [hprod]
      _ = (a : R) * ((x₁ : R) * (x₂ : R) * (a : R) + (x₁ : R) * (y₂ : R) * θ_neg +
            (y₁ : R) * (x₂ : R) * θ_pos - (y₁ : R) * (y₂ : R) * (c : R)) := by ring
  · rw [Ideal.span_singleton_le_iff_mem]
    obtain ⟨ua, ub, uc, hbez⟩ := quadFormTriple_isCoprime hd hsf hdisc
    have ha_pos : (a : R) ∈ quadFormRawIdeal hd hsf a b :=
      Ideal.subset_span (Set.mem_insert _ _)
    have ha_neg : (a : R) ∈ quadFormRawIdeal hd hsf a (-b) :=
      Ideal.subset_span (Set.mem_insert _ _)
    have hθ_pos : θ_pos ∈ quadFormRawIdeal hd hsf a b :=
      Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have hθ_neg : -θ_neg ∈ quadFormRawIdeal hd hsf a (-b) :=
      (quadFormRawIdeal hd hsf a (-b)).neg_mem (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    have h_aa : (a : R) * (a : R) ∈ quadFormRawIdeal hd hsf a b * quadFormRawIdeal hd hsf a (-b) :=
      Ideal.mul_mem_mul ha_pos ha_neg
    have h_ac : (a : R) * (c : R) ∈ quadFormRawIdeal hd hsf a b * quadFormRawIdeal hd hsf a (-b) := by
      rw [← hprod]; exact Ideal.mul_mem_mul hθ_pos hθ_neg
    have h_ab : (a : R) * (b : R) ∈ quadFormRawIdeal hd hsf a b * quadFormRawIdeal hd hsf a (-b) := by
      have heq : (a : R) * (b : R) = θ_pos * (a : R) + (a : R) * (-θ_neg) := by
        rw [← hsub]; ring
      rw [heq]
      exact Ideal.add_mem _ (Ideal.mul_mem_mul hθ_pos ha_neg) (Ideal.mul_mem_mul ha_pos hθ_neg)
    have hlin : (a : R) =
        (ua : R) * ((a : R) * (a : R)) + (ub : R) * ((a : R) * (b : R)) +
          (uc : R) * ((a : R) * (c : R)) := by
      calc (a : R) = (a : R) * ((1 : ℤ) : R) := by simp
        _ = (a : R) * ((ua * a + ub * b + uc * c : ℤ) : R) := by rw [hbez]
        _ = (ua : R) * ((a : R) * (a : R)) + (ub : R) * ((a : R) * (b : R)) +
              (uc : R) * ((a : R) * (c : R)) := by
              dsimp only [R]; push_cast; ring
    rw [hlin]
    exact Ideal.add_mem _
      (Ideal.add_mem _ (Ideal.mul_mem_left _ _ h_aa) (Ideal.mul_mem_left _ _ h_ab))
      (Ideal.mul_mem_left _ _ h_ac)

/-- Galois conjugation maps `quadFormRawIdeal hd hsf a b` onto `quadFormRawIdeal hd hsf a (-b)`. -/
theorem map_imagQuadConjInt_quadFormRawIdeal {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    {a b c : ℤ} (hdisc : b ^ 2 - 4 * a * c = imagQuadDiscr d) :
    letI := imagQuadField_fact hd
    Ideal.map (imagQuadConjInt hd) (quadFormRawIdeal hd hsf a b) =
      quadFormRawIdeal hd hsf a (-b) := by
  let _ := imagQuadField_fact hd
  let R := NumberField.RingOfIntegers (ImagQuadField d)
  rw [quadFormRawIdeal, Ideal.map_span]
  have himg : (imagQuadConjInt hd) ''
      {(a : R), gaussThetaInt hd hsf b} = {(a : R), -gaussThetaInt hd hsf (-b)} := by
    ext z
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, rfl | rfl, rfl⟩
      · left; exact map_intCast (imagQuadConjInt hd) a
      · right; exact imagQuadConjInt_gaussThetaInt hd hsf hdisc
    · rintro (rfl | rfl)
      · exact ⟨(a : R), Or.inl rfl, map_intCast (imagQuadConjInt hd) a⟩
      · exact ⟨gaussThetaInt hd hsf b, Or.inr rfl, imagQuadConjInt_gaussThetaInt hd hsf hdisc⟩
  rw [himg]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · exact (quadFormRawIdeal hd hsf a (-b)).neg_mem
        (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  · rw [quadFormRawIdeal, Ideal.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · simpa using (Ideal.span {(a : R), -gaussThetaInt hd hsf (-b)}).neg_mem
        (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

/-- Whenever three positive-definite ideals `I(a_k, b_k)` (`0 < a_k`, `b_k^2 - 4 a_k c_k = Δ`)
satisfy `I₁ * I₂ * I₃ = Ideal.span {β}`, `β * z̄ = a₁ * a₂ * a₃` in `𝓞 (ℚ(√d))`,
`imagQuadNormQ d (β : ℚ(√d)) = a₁ * a₂ * a₃`, and `β ≠ 0`. -/
theorem norm_eq_of_triple_mul_eq_span {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℤ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (h₁ : b₁ ^ 2 - 4 * a₁ * c₁ = imagQuadDiscr d)
    (h₂ : b₂ ^ 2 - 4 * a₂ * c₂ = imagQuadDiscr d)
    (h₃ : b₃ ^ 2 - 4 * a₃ * c₃ = imagQuadDiscr d) :
    letI := imagQuadField_fact hd
    ∀ (β : NumberField.RingOfIntegers (ImagQuadField d)),
      quadFormRawIdeal hd hsf a₁ b₁ * quadFormRawIdeal hd hsf a₂ b₂ *
          quadFormRawIdeal hd hsf a₃ b₃ = Ideal.span {β} →
        β * imagQuadConjInt hd β =
            ((a₁ * a₂ * a₃ : ℤ) : NumberField.RingOfIntegers (ImagQuadField d)) ∧
          imagQuadNormQ d (β : ImagQuadField d) = ((a₁ * a₂ * a₃ : ℤ) : ℚ) ∧
          β ≠ 0 := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  let R := NumberField.RingOfIntegers (ImagQuadField d)
  intro β hspan
  have hconj_span :
      quadFormRawIdeal hd hsf a₁ (-b₁) * quadFormRawIdeal hd hsf a₂ (-b₂) *
        quadFormRawIdeal hd hsf a₃ (-b₃) = Ideal.span {imagQuadConjInt hd β} := by
    rw [← map_imagQuadConjInt_quadFormRawIdeal hd hsf h₁,
      ← map_imagQuadConjInt_quadFormRawIdeal hd hsf h₂,
      ← map_imagQuadConjInt_quadFormRawIdeal hd hsf h₃,
      ← Ideal.map_mul, ← Ideal.map_mul, hspan, Ideal.map_span, Set.image_singleton]
  have hprod_span :
      Ideal.span {((a₁ * a₂ * a₃ : ℤ) : R)} = Ideal.span {β * imagQuadConjInt hd β} := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← hspan, ← hconj_span]
    calc
      Ideal.span {((a₁ * a₂ * a₃ : ℤ) : R)}
        = Ideal.span {(a₁ : R)} * Ideal.span {(a₂ : R)} * Ideal.span {(a₃ : R)} := by
            rw [Ideal.span_singleton_mul_span_singleton,
              Ideal.span_singleton_mul_span_singleton, Int.cast_mul, Int.cast_mul]
      _ = (quadFormRawIdeal hd hsf a₁ b₁ * quadFormRawIdeal hd hsf a₁ (-b₁)) *
            (quadFormRawIdeal hd hsf a₂ b₂ * quadFormRawIdeal hd hsf a₂ (-b₂)) *
            (quadFormRawIdeal hd hsf a₃ b₃ * quadFormRawIdeal hd hsf a₃ (-b₃)) := by
            rw [quadFormRawIdeal_mul_neg_eq_span hd hsf h₁,
              quadFormRawIdeal_mul_neg_eq_span hd hsf h₂,
              quadFormRawIdeal_mul_neg_eq_span hd hsf h₃]
      _ = (quadFormRawIdeal hd hsf a₁ b₁ * quadFormRawIdeal hd hsf a₂ b₂ *
            quadFormRawIdeal hd hsf a₃ b₃) *
            (quadFormRawIdeal hd hsf a₁ (-b₁) * quadFormRawIdeal hd hsf a₂ (-b₂) *
              quadFormRawIdeal hd hsf a₃ (-b₃)) := by ring
  obtain ⟨nβ, hnβ⟩ := exists_nat_imagQuadNormQ hd hsf β
  have hβ_prod : β * imagQuadConjInt hd β = ((nβ : ℤ) : R) := by
    apply IsFractionRing.injective R (ImagQuadField d)
    change ((β * imagQuadConjInt hd β : R) : ImagQuadField d) = ((nβ : ℤ) : ImagQuadField d)
    rw [imagQuadConjInt_mul_self_coe hd β, hnβ]
    ext <;> simp
  rw [hβ_prod] at hprod_span
  have hdvd1 : ((a₁ * a₂ * a₃ : ℤ) : R) ∣ ((nβ : ℤ) : R) :=
    Ideal.mem_span_singleton.mp (by rw [hprod_span]; exact Ideal.subset_span rfl)
  have hdvd2 : ((nβ : ℤ) : R) ∣ ((a₁ * a₂ * a₃ : ℤ) : R) :=
    Ideal.mem_span_singleton.mp (by rw [← hprod_span]; exact Ideal.subset_span rfl)
  have hnorm_int : ∀ m : ℤ, imagQuadNormQ d ((m : R) : ImagQuadField d) = (m : ℚ) ^ 2 := by
    intro m
    unfold imagQuadNormQ
    change (((m : ImagQuadField d)).re ^ 2 - (d : ℚ) * ((m : ImagQuadField d)).im ^ 2) = _
    simp
  have hnat_dvd1 : (a₁ * a₂ * a₃).natAbs ^ 2 ∣ nβ ^ 2 := by
    obtain ⟨r, hr⟩ := hdvd1
    obtain ⟨nr, hnr⟩ := exists_nat_imagQuadNormQ hd hsf r
    have h1 := congrArg (fun w : R => imagQuadNormQ d (w : ImagQuadField d)) hr
    change imagQuadNormQ d (((nβ : ℤ) : R) : ImagQuadField d) =
      imagQuadNormQ d ((((a₁ * a₂ * a₃ : ℤ) : R) : ImagQuadField d) * (r : ImagQuadField d)) at h1
    rw [map_mul, hnorm_int, hnorm_int, hnr] at h1
    have hZ : (nβ : ℤ) ^ 2 = (a₁ * a₂ * a₃) ^ 2 * (nr : ℤ) := by exact_mod_cast h1
    refine ⟨nr, ?_⟩
    have : (((nβ ^ 2 : ℕ) : ℤ)) = ((((a₁ * a₂ * a₃).natAbs ^ 2 * nr : ℕ) : ℤ)) := by
      push_cast; rw [sq_abs]; exact hZ
    exact_mod_cast this
  have hnat_dvd2 : nβ ^ 2 ∣ (a₁ * a₂ * a₃).natAbs ^ 2 := by
    obtain ⟨r, hr⟩ := hdvd2
    obtain ⟨nr, hnr⟩ := exists_nat_imagQuadNormQ hd hsf r
    have h1 := congrArg (fun w : R => imagQuadNormQ d (w : ImagQuadField d)) hr
    change imagQuadNormQ d ((((a₁ * a₂ * a₃ : ℤ) : R) : ImagQuadField d)) =
      imagQuadNormQ d ((((nβ : ℤ) : R) : ImagQuadField d) * (r : ImagQuadField d)) at h1
    rw [map_mul, hnorm_int, hnorm_int, hnr] at h1
    have hZ : (a₁ * a₂ * a₃) ^ 2 = (nβ : ℤ) ^ 2 * (nr : ℤ) := by exact_mod_cast h1
    refine ⟨nr, ?_⟩
    have : ((((a₁ * a₂ * a₃).natAbs ^ 2 : ℕ) : ℤ)) = (((nβ ^ 2 * nr : ℕ) : ℤ)) := by
      push_cast; rw [sq_abs]; exact hZ
    exact_mod_cast this
  have hsq_eq : (a₁ * a₂ * a₃).natAbs ^ 2 = nβ ^ 2 := Nat.dvd_antisymm hnat_dvd1 hnat_dvd2
  have hpos_prod : 0 < a₁ * a₂ * a₃ := mul_pos (mul_pos ha₁ ha₂) ha₃
  have hnβ_eq : (nβ : ℤ) = a₁ * a₂ * a₃ := by
    have hZ_sq : (a₁ * a₂ * a₃) ^ 2 = (nβ : ℤ) ^ 2 := by
      have : ((((a₁ * a₂ * a₃).natAbs ^ 2 : ℕ) : ℤ)) = (((nβ ^ 2 : ℕ) : ℤ)) :=
        congrArg Nat.cast hsq_eq
      push_cast at this
      rwa [sq_abs] at this
    nlinarith
  refine ⟨by rw [hβ_prod, hnβ_eq], by rw [hnβ, ← hnβ_eq]; simp, ?_⟩
  rintro rfl
  rw [zero_mul] at hβ_prod
  have hre : ((nβ : ℤ) : ℚ) = 0 := congrArg QuadraticAlgebra.re (congrArg Subtype.val hβ_prod.symm)
  have : (nβ : ℤ) = 0 := by exact_mod_cast hre
  omega

/-! ### Section 2: `2 × 2 × 2` integer Bhargava cubes and exact ideal-triple parametrization -/

/-- A `2 × 2 × 2` integer Bhargava cube `A : Fin 2 → Fin 2 → Fin 2 → ℤ`. -/
abbrev BhargavaCube : Type := Fin 2 → Fin 2 → Fin 2 → ℤ

/-- Swap indices `1 ↔ 2` of a `2 × 2 × 2` Bhargava cube. -/
def bhargavaSwap₁₂ (A : BhargavaCube) : BhargavaCube :=
  fun i j k => A j i k

/-- Swap indices `1 ↔ 3` of a `2 × 2 × 2` Bhargava cube. -/
def bhargavaSwap₁₃ (A : BhargavaCube) : BhargavaCube :=
  fun i j k => A k j i

/-- Signed conjugate cube `(-1)^(i + j + k + 1) A_{i, j, k}` negating middle quadratic coefficients
`b_m ↦ -b_m` while preserving `a_m` and `c_m`. -/
def bhargavaConjCube (A : BhargavaCube) : BhargavaCube :=
  fun i j k => (-1 : ℤ) ^ (i.1 + j.1 + k.1 + 1) * A i j k

/-- First Bhargava slice binary quadratic form `(a₁, b₁, c₁) = -det(x M₀ + y M₁)` along index `1`. -/
def bhargavaSlice₁ (A : BhargavaCube) : ℤ × ℤ × ℤ :=
  (-(A 0 0 0 * A 0 1 1 - A 0 0 1 * A 0 1 0),
   -(A 0 0 0 * A 1 1 1 + A 1 0 0 * A 0 1 1 - A 0 0 1 * A 1 1 0 - A 1 0 1 * A 0 1 0),
   -(A 1 0 0 * A 1 1 1 - A 1 0 1 * A 1 1 0))

/-- Second Bhargava slice binary quadratic form `(a₂, b₂, c₂)` along index `2`. -/
def bhargavaSlice₂ (A : BhargavaCube) : ℤ × ℤ × ℤ :=
  bhargavaSlice₁ (bhargavaSwap₁₂ A)

/-- Third Bhargava slice binary quadratic form `(a₃, b₃, c₃)` along index `3`. -/
def bhargavaSlice₃ (A : BhargavaCube) : ℤ × ℤ × ℤ :=
  bhargavaSlice₁ (bhargavaSwap₁₃ A)

/-- Hyperdeterminant (common slice discriminant `b₁^2 - 4 a₁ c₁`) of a `2 × 2 × 2` Bhargava cube. -/
def bhargavaCubeDiscr (A : BhargavaCube) : ℤ :=
  (bhargavaSlice₁ A).2.1 ^ 2 - 4 * (bhargavaSlice₁ A).1 * (bhargavaSlice₁ A).2.2

/-- All three slice binary quadratic forms of a `2 × 2 × 2` Bhargava cube have equal discriminant. -/
theorem discr_bhargavaSlice₂_eq (A : BhargavaCube) :
    (bhargavaSlice₂ A).2.1 ^ 2 - 4 * (bhargavaSlice₂ A).1 * (bhargavaSlice₂ A).2.2 =
      bhargavaCubeDiscr A := by
  unfold bhargavaSlice₂ bhargavaCubeDiscr bhargavaSlice₁ bhargavaSwap₁₂
  ring

theorem discr_bhargavaSlice₃_eq (A : BhargavaCube) :
    (bhargavaSlice₃ A).2.1 ^ 2 - 4 * (bhargavaSlice₃ A).1 * (bhargavaSlice₃ A).2.2 =
      bhargavaCubeDiscr A := by
  unfold bhargavaSlice₃ bhargavaCubeDiscr bhargavaSlice₁ bhargavaSwap₁₃
  ring

/-- Canonical trace invariant `U(A) = 2 a₁(A) A_{1,0,0} - A_{0,0,0} b₁(A)` of a `2 × 2 × 2` cube. -/
def bhargavaCubeTrace (A : BhargavaCube) : ℤ :=
  2 * (bhargavaSlice₁ A).1 * A 1 0 0 - A 0 0 0 * (bhargavaSlice₁ A).2.1

theorem bhargavaCubeTrace_swap₁₂ (A : BhargavaCube) :
    bhargavaCubeTrace (bhargavaSwap₁₂ A) = bhargavaCubeTrace A := by
  unfold bhargavaCubeTrace bhargavaSlice₁ bhargavaSwap₁₂
  ring

theorem bhargavaCubeTrace_swap₁₃ (A : BhargavaCube) :
    bhargavaCubeTrace (bhargavaSwap₁₃ A) = bhargavaCubeTrace A := by
  unfold bhargavaCubeTrace bhargavaSlice₁ bhargavaSwap₁₃
  ring

/-- Universal norm syzygy of a `2 × 2 × 2` Bhargava cube:
`U(A)^2 - Δ(A) (-A_{0,0,0})^2 = 4 a₁(A) a₂(A) a₃(A)`. -/
theorem bhargavaCubeTrace_sq_sub_discr (A : BhargavaCube) :
    (bhargavaCubeTrace A) ^ 2 - bhargavaCubeDiscr A * (-A 0 0 0) ^ 2 =
      4 * (bhargavaSlice₁ A).1 * (bhargavaSlice₂ A).1 * (bhargavaSlice₃ A).1 := by
  unfold bhargavaCubeTrace bhargavaCubeDiscr bhargavaSlice₂ bhargavaSlice₃ bhargavaSlice₁
    bhargavaSwap₁₂ bhargavaSwap₁₃
  ring

theorem bhargavaSlice₁_conjCube (A : BhargavaCube) :
    bhargavaSlice₁ (bhargavaConjCube A) =
      ((bhargavaSlice₁ A).1, -(bhargavaSlice₁ A).2.1, (bhargavaSlice₁ A).2.2) := by
  unfold bhargavaSlice₁ bhargavaConjCube
  simp only [Fin.val_zero, Fin.val_one]
  ext <;> dsimp <;> ring

theorem bhargavaSlice₂_conjCube (A : BhargavaCube) :
    bhargavaSlice₂ (bhargavaConjCube A) =
      ((bhargavaSlice₂ A).1, -(bhargavaSlice₂ A).2.1, (bhargavaSlice₂ A).2.2) := by
  have hcomm : bhargavaSwap₁₂ (bhargavaConjCube A) = bhargavaConjCube (bhargavaSwap₁₂ A) := by
    funext i j k
    unfold bhargavaSwap₁₂ bhargavaConjCube
    rw [show j.1 + i.1 + k.1 + 1 = i.1 + j.1 + k.1 + 1 by omega]
  unfold bhargavaSlice₂
  rw [hcomm, bhargavaSlice₁_conjCube]

theorem bhargavaSlice₃_conjCube (A : BhargavaCube) :
    bhargavaSlice₃ (bhargavaConjCube A) =
      ((bhargavaSlice₃ A).1, -(bhargavaSlice₃ A).2.1, (bhargavaSlice₃ A).2.2) := by
  have hcomm : bhargavaSwap₁₃ (bhargavaConjCube A) = bhargavaConjCube (bhargavaSwap₁₃ A) := by
    funext i j k
    unfold bhargavaSwap₁₃ bhargavaConjCube
    rw [show k.1 + j.1 + i.1 + 1 = i.1 + j.1 + k.1 + 1 by omega]
  unfold bhargavaSlice₃
  rw [hcomm, bhargavaSlice₁_conjCube]

/-- Universal polynomial constant term `u_{i,j,k}(A)` such that
`β(A) * (u_{i,j,k}(A) + A_{i,j,k} θ_d(b₁)) = e_{1,i} * e_{2,j} * e_{3,k}`. -/
def bhargavaQuotConst (A : BhargavaCube) (i j k : Fin 2) : ℤ :=
  if i = 0 then
    if j = 0 then
      if k = 0 then
        A 0 0 0 ^ 2 * A 1 1 1 - A 0 0 0 * A 0 0 1 * A 1 1 0 -
          A 0 0 0 * A 0 1 0 * A 1 0 1 + A 0 0 1 * A 0 1 0 * A 1 0 0
      else
        A 0 0 0 * A 0 0 1 * A 1 1 1 - A 0 0 0 * A 0 1 1 * A 1 0 1 -
          A 0 0 1 ^ 2 * A 1 1 0 + A 0 0 1 * A 0 1 1 * A 1 0 0
    else
      if k = 0 then
        A 0 0 0 * A 0 1 0 * A 1 1 1 - A 0 0 0 * A 0 1 1 * A 1 1 0 -
          A 0 1 0 ^ 2 * A 1 0 1 + A 0 1 0 * A 0 1 1 * A 1 0 0
      else
        A 0 0 1 * A 0 1 0 * A 1 1 1 - A 0 0 1 * A 0 1 1 * A 1 1 0 -
          A 0 1 0 * A 0 1 1 * A 1 0 1 + A 0 1 1 ^ 2 * A 1 0 0
  else
    A 0 j k * (A 1 0 0 * A 1 1 1 - A 1 0 1 * A 1 1 0)

/-- Principal-ideal generator `β(A) = (a₁(A) A_{1,0,0}) · 1 - A_{0,0,0} · θ_d(b₁(A)) ∈ 𝓞(ℚ(√d))`
attached to a `2 × 2 × 2` Bhargava cube `A`. -/
noncomputable def bhargavaCubeGen {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    (A : BhargavaCube) :
    letI := imagQuadField_fact hd
    NumberField.RingOfIntegers (ImagQuadField d) :=
  letI := imagQuadField_fact hd
  (((bhargavaSlice₁ A).1 * A 1 0 0 : ℤ) : NumberField.RingOfIntegers (ImagQuadField d)) -
    (A 0 0 0 : NumberField.RingOfIntegers (ImagQuadField d)) *
      gaussThetaInt hd hsf (bhargavaSlice₁ A).2.1

private def imagQuadEta (d : ℤ) : ℚ :=
  if d % 4 = 1 then 1 / 2 else 1

private theorem imagQuadEta_ne_zero (d : ℤ) : imagQuadEta d ≠ 0 := by
  unfold imagQuadEta; split_ifs <;> norm_num

private theorem four_mul_d_mul_imagQuadEta_sq (d : ℤ) :
    4 * (d : ℚ) * (imagQuadEta d) ^ 2 = (imagQuadDiscr d : ℚ) := by
  unfold imagQuadEta imagQuadDiscr
  split_ifs <;> push_cast <;> ring

private theorem gaussThetaVal_eq_eta (d b : ℤ) :
    gaussThetaVal d b = ⟨(b : ℚ) / 2, imagQuadEta d⟩ := by
  unfold gaussThetaVal imagQuadEta
  split_ifs <;> rfl

/-- Universal ideal-generator factorization for `BhargavaCube`: when `bhargavaCubeDiscr A = Δ`,
`bhargavaCubeGen hd hsf A * (u_{i,j,k}(A) + A_{i,j,k} θ_d(b₁)) = e_{1,i} * e_{2,j} * e_{3,k}`
for all `i, j, k : Fin 2`. -/
private theorem bhargavaCubeGen_mul_quot {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    (A : BhargavaCube) (hΔ : bhargavaCubeDiscr A = imagQuadDiscr d)
    (i j k : Fin 2) :
    letI := imagQuadField_fact hd
    let e := fun (s : ℤ × ℤ × ℤ) (idx : Fin 2) =>
      if idx = 0 then (s.1 : NumberField.RingOfIntegers (ImagQuadField d))
      else gaussThetaInt hd hsf s.2.1
    bhargavaCubeGen hd hsf A *
        ((bhargavaQuotConst A i j k : NumberField.RingOfIntegers (ImagQuadField d)) +
          (A i j k : NumberField.RingOfIntegers (ImagQuadField d)) *
            gaussThetaInt hd hsf (bhargavaSlice₁ A).2.1) =
      e (bhargavaSlice₁ A) i * e (bhargavaSlice₂ A) j * e (bhargavaSlice₃ A) k := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  have hdisc₁ : (bhargavaSlice₁ A).2.1 ^ 2 - 4 * (bhargavaSlice₁ A).1 * (bhargavaSlice₁ A).2.2 =
      imagQuadDiscr d := hΔ
  have hdisc₂ : (bhargavaSlice₂ A).2.1 ^ 2 - 4 * (bhargavaSlice₂ A).1 * (bhargavaSlice₂ A).2.2 =
      imagQuadDiscr d := (discr_bhargavaSlice₂_eq A).trans hΔ
  have hdisc₃ : (bhargavaSlice₃ A).2.1 ^ 2 - 4 * (bhargavaSlice₃ A).1 * (bhargavaSlice₃ A).2.2 =
      imagQuadDiscr d := (discr_bhargavaSlice₃_eq A).trans hΔ
  have hη : (d : ℚ) * (imagQuadEta d) ^ 2 = (bhargavaCubeDiscr A : ℚ) / 4 := by
    have h4 := four_mul_d_mul_imagQuadEta_sq d
    rw [← hΔ] at h4
    linarith
  have hη_ne : imagQuadEta d ≠ 0 := imagQuadEta_ne_zero d
  have h_elim : ∀ u v : ℚ, (d : ℚ) * u * v =
      ((bhargavaCubeDiscr A : ℚ) / 4) * (u / imagQuadEta d) * (v / imagQuadEta d) := by
    intro u v
    rw [← hη]
    field_simp [hη_ne]
  dsimp only
  apply IsFractionRing.injective (NumberField.RingOfIntegers (ImagQuadField d)) (ImagQuadField d)
  have halg_θ : ∀ {s : ℤ × ℤ × ℤ},
      s.2.1 ^ 2 - 4 * s.1 * s.2.2 = imagQuadDiscr d →
        algebraMap (NumberField.RingOfIntegers (ImagQuadField d)) (ImagQuadField d)
          (gaussThetaInt hd hsf s.2.1) = ⟨(s.2.1 : ℚ) / 2, imagQuadEta d⟩ :=
    fun hs => (coe_gaussThetaInt hd hsf hs).trans (gaussThetaVal_eq_eta d _)
  have halg_z : ∀ m : ℤ,
      algebraMap (NumberField.RingOfIntegers (ImagQuadField d)) (ImagQuadField d)
        (m : NumberField.RingOfIntegers (ImagQuadField d)) = (m : ImagQuadField d) :=
    fun _ => rfl
  unfold bhargavaCubeGen
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte,
      (show (1 : Fin 2) ≠ 0 by decide),
      map_mul, map_add, map_sub, halg_z,
      halg_θ hdisc₁, halg_θ hdisc₂, halg_θ hdisc₃]
    ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
        imagQuad_intCast_re, imagQuad_intCast_im, h_elim]
      field_simp [hη_ne]
      simp only [bhargavaQuotConst, bhargavaCubeDiscr, bhargavaSlice₂, bhargavaSlice₃,
        bhargavaSlice₁, bhargavaSwap₁₂, bhargavaSwap₁₃, Fin.isValue, ↓reduceIte,
        (show (1 : Fin 2) ≠ 0 by decide)]
      push_cast
      ring
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
        imagQuad_intCast_re, imagQuad_intCast_im, h_elim]
      field_simp [hη_ne]
      simp only [bhargavaQuotConst, bhargavaCubeDiscr, bhargavaSlice₂, bhargavaSlice₃,
        bhargavaSlice₁, bhargavaSwap₁₂, bhargavaSwap₁₃, Fin.isValue, ↓reduceIte,
        (show (1 : Fin 2) ≠ 0 by decide)]
      push_cast
      ring

/-- Forward ideal-triple inclusion: for any `2 × 2 × 2` Bhargava cube `A` with
`bhargavaCubeDiscr A = imagQuadDiscr d`,
`I(a₁, b₁) * I(a₂, b₂) * I(a₃, b₃) ≤ Ideal.span {bhargavaCubeGen hd hsf A}`. -/
private theorem triple_mul_le_span_bhargavaCubeGen {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    (A : BhargavaCube) (hΔ : bhargavaCubeDiscr A = imagQuadDiscr d) :
    letI := imagQuadField_fact hd
    quadFormRawIdeal hd hsf (bhargavaSlice₁ A).1 (bhargavaSlice₁ A).2.1 *
        quadFormRawIdeal hd hsf (bhargavaSlice₂ A).1 (bhargavaSlice₂ A).2.1 *
        quadFormRawIdeal hd hsf (bhargavaSlice₃ A).1 (bhargavaSlice₃ A).2.1 ≤
      Ideal.span {bhargavaCubeGen hd hsf A} := by
  let _ := imagQuadField_fact hd
  let R := NumberField.RingOfIntegers (ImagQuadField d)
  have hdisc₁ : (bhargavaSlice₁ A).2.1 ^ 2 - 4 * (bhargavaSlice₁ A).1 * (bhargavaSlice₁ A).2.2 =
      imagQuadDiscr d := hΔ
  have hdisc₂ : (bhargavaSlice₂ A).2.1 ^ 2 - 4 * (bhargavaSlice₂ A).1 * (bhargavaSlice₂ A).2.2 =
      imagQuadDiscr d := (discr_bhargavaSlice₂_eq A).trans hΔ
  have hdisc₃ : (bhargavaSlice₃ A).2.1 ^ 2 - 4 * (bhargavaSlice₃ A).1 * (bhargavaSlice₃ A).2.2 =
      imagQuadDiscr d := (discr_bhargavaSlice₃_eq A).trans hΔ
  rw [Ideal.mul_le]
  intro uv huv z₃ hz₃
  refine Submodule.mul_induction_on huv (fun z₁ hz₁ z₂ hz₂ => ?_) (fun u v hu hv => ?_)
  · obtain ⟨x₁, y₁, rfl⟩ := (mem_quadFormRawIdeal_iff hd hsf hdisc₁ z₁).mp hz₁
    obtain ⟨x₂, y₂, rfl⟩ := (mem_quadFormRawIdeal_iff hd hsf hdisc₂ z₂).mp hz₂
    obtain ⟨x₃, y₃, rfl⟩ := (mem_quadFormRawIdeal_iff hd hsf hdisc₃ z₃).mp hz₃
    let e := fun (s : ℤ × ℤ × ℤ) (idx : Fin 2) =>
      if idx = 0 then (s.1 : R) else gaussThetaInt hd hsf s.2.1
    have hmem_e : ∀ i j k : Fin 2,
        e (bhargavaSlice₁ A) i * e (bhargavaSlice₂ A) j * e (bhargavaSlice₃ A) k ∈
          Ideal.span {bhargavaCubeGen hd hsf A} := by
      intro i j k
      rw [Ideal.mem_span_singleton]
      exact ⟨(bhargavaQuotConst A i j k : R) +
        (A i j k : R) * gaussThetaInt hd hsf (bhargavaSlice₁ A).2.1,
        (bhargavaCubeGen_mul_quot hd hsf A hΔ i j k).symm⟩
    have hexpand :
        (x₁ • ((bhargavaSlice₁ A).1 : R) + y₁ • gaussThetaInt hd hsf (bhargavaSlice₁ A).2.1) *
          (x₂ • ((bhargavaSlice₂ A).1 : R) + y₂ • gaussThetaInt hd hsf (bhargavaSlice₂ A).2.1) *
          (x₃ • ((bhargavaSlice₃ A).1 : R) + y₃ • gaussThetaInt hd hsf (bhargavaSlice₃ A).2.1) =
        (x₁ * x₂ * x₃ : R) * (e (bhargavaSlice₁ A) 0 * e (bhargavaSlice₂ A) 0 * e (bhargavaSlice₃ A) 0) +
        (x₁ * x₂ * y₃ : R) * (e (bhargavaSlice₁ A) 0 * e (bhargavaSlice₂ A) 0 * e (bhargavaSlice₃ A) 1) +
        (x₁ * y₂ * x₃ : R) * (e (bhargavaSlice₁ A) 0 * e (bhargavaSlice₂ A) 1 * e (bhargavaSlice₃ A) 0) +
        (x₁ * y₂ * y₃ : R) * (e (bhargavaSlice₁ A) 0 * e (bhargavaSlice₂ A) 1 * e (bhargavaSlice₃ A) 1) +
        (y₁ * x₂ * x₃ : R) * (e (bhargavaSlice₁ A) 1 * e (bhargavaSlice₂ A) 0 * e (bhargavaSlice₃ A) 0) +
        (y₁ * x₂ * y₃ : R) * (e (bhargavaSlice₁ A) 1 * e (bhargavaSlice₂ A) 0 * e (bhargavaSlice₃ A) 1) +
        (y₁ * y₂ * x₃ : R) * (e (bhargavaSlice₁ A) 1 * e (bhargavaSlice₂ A) 1 * e (bhargavaSlice₃ A) 0) +
        (y₁ * y₂ * y₃ : R) * (e (bhargavaSlice₁ A) 1 * e (bhargavaSlice₂ A) 1 * e (bhargavaSlice₃ A) 1) := by
      dsimp [e]
      simp only [zsmul_eq_mul]
      ring
    rw [hexpand]
    repeat refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ (hmem_e _ _ _))
    exact Ideal.mul_mem_left _ _ (hmem_e _ _ _)
  · rw [add_mul]
    exact Ideal.add_mem _ hu hv

/-- Exact ideal-triple equality for `BhargavaCube`: when `bhargavaCubeDiscr A = imagQuadDiscr d`
and all three slice leading coefficients are positive (`0 < a₁, 0 < a₂, 0 < a₃`),
`I(a₁, b₁) * I(a₂, b₂) * I(a₃, b₃) = Ideal.span {bhargavaCubeGen hd hsf A}`. -/
theorem triple_mul_eq_span_bhargavaCubeGen {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    (A : BhargavaCube) (hΔ : bhargavaCubeDiscr A = imagQuadDiscr d)
    (ha₁ : 0 < (bhargavaSlice₁ A).1) (ha₂ : 0 < (bhargavaSlice₂ A).1)
    (ha₃ : 0 < (bhargavaSlice₃ A).1) :
    letI := imagQuadField_fact hd
    quadFormRawIdeal hd hsf (bhargavaSlice₁ A).1 (bhargavaSlice₁ A).2.1 *
        quadFormRawIdeal hd hsf (bhargavaSlice₂ A).1 (bhargavaSlice₂ A).2.1 *
        quadFormRawIdeal hd hsf (bhargavaSlice₃ A).1 (bhargavaSlice₃ A).2.1 =
      Ideal.span {bhargavaCubeGen hd hsf A} := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  let R := NumberField.RingOfIntegers (ImagQuadField d)
  have hle_pos := triple_mul_le_span_bhargavaCubeGen hd hsf A hΔ
  have hΔ_conj : bhargavaCubeDiscr (bhargavaConjCube A) = imagQuadDiscr d := by
    unfold bhargavaCubeDiscr at hΔ ⊢
    rw [bhargavaSlice₁_conjCube]
    dsimp
    linear_combination hΔ
  have hle_conj := triple_mul_le_span_bhargavaCubeGen hd hsf (bhargavaConjCube A) hΔ_conj
  rw [bhargavaSlice₁_conjCube, bhargavaSlice₂_conjCube, bhargavaSlice₃_conjCube] at hle_conj
  dsimp only at hle_conj
  have hgen_conj : bhargavaCubeGen hd hsf (bhargavaConjCube A) =
      imagQuadConjInt hd (bhargavaCubeGen hd hsf A) := by
    unfold bhargavaCubeGen
    rw [bhargavaSlice₁_conjCube]
    dsimp only
    have hc100 : bhargavaConjCube A 1 0 0 = A 1 0 0 := by
      unfold bhargavaConjCube; simp
    have hc000 : bhargavaConjCube A 0 0 0 = -A 0 0 0 := by
      unfold bhargavaConjCube; simp
    rw [hc100, hc000, map_sub, map_mul, map_intCast, map_intCast,
      imagQuadConjInt_gaussThetaInt hd hsf hΔ]
    push_cast
    ring
  rw [hgen_conj] at hle_conj
  have hnorm_gen : bhargavaCubeGen hd hsf A * imagQuadConjInt hd (bhargavaCubeGen hd hsf A) =
      (((bhargavaSlice₁ A).1 * (bhargavaSlice₂ A).1 * (bhargavaSlice₃ A).1 : ℤ) : R) := by
    apply IsFractionRing.injective R (ImagQuadField d)
    rw [map_intCast]
    change ((bhargavaCubeGen hd hsf A *
      imagQuadConjInt hd (bhargavaCubeGen hd hsf A) : R) : ImagQuadField d) =
      (((bhargavaSlice₁ A).1 * (bhargavaSlice₂ A).1 * (bhargavaSlice₃ A).1 : ℤ) : ImagQuadField d)
    rw [imagQuadConjInt_mul_self_coe hd]
    have hcoe_gen : ((bhargavaCubeGen hd hsf A : R) : ImagQuadField d) =
        ⟨(bhargavaCubeTrace A : ℚ) / 2, -(A 0 0 0 : ℚ) * imagQuadEta d⟩ := by
      unfold bhargavaCubeGen bhargavaCubeTrace
      change ((((bhargavaSlice₁ A).1 * A 1 0 0 : ℤ) : ImagQuadField d) -
        (A 0 0 0 : ImagQuadField d) *
          ((gaussThetaInt hd hsf (bhargavaSlice₁ A).2.1 : R) : ImagQuadField d)) = _
      rw [coe_gaussThetaInt hd hsf hΔ, gaussThetaVal_eq_eta]
      ext
      · simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
          imagQuad_intCast_re, imagQuad_intCast_im]
        push_cast; ring
      · simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul,
          imagQuad_intCast_re, imagQuad_intCast_im]
        ring
    rw [hcoe_gen]
    unfold imagQuadNormQ
    have hη := four_mul_d_mul_imagQuadEta_sq d
    rw [← hΔ] at hη
    have hsyz : ((bhargavaCubeTrace A : ℚ)) ^ 2 -
        (bhargavaCubeDiscr A : ℚ) * (-(A 0 0 0 : ℚ)) ^ 2 =
        4 * ((bhargavaSlice₁ A).1 : ℚ) * ((bhargavaSlice₂ A).1 : ℚ) *
          ((bhargavaSlice₃ A).1 : ℚ) := by
      exact_mod_cast bhargavaCubeTrace_sq_sub_discr A
    ext
    · simp only [MonoidHom.coe_mk, OneHom.coe_mk, imagQuad_algebraMap_re, imagQuad_intCast_re]
      push_cast
      nlinarith
    · simp only [imagQuad_algebraMap_im, imagQuad_intCast_im]
  have hconj_ne_zero : imagQuadConjInt hd (bhargavaCubeGen hd hsf A) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hnorm_gen
    have hre : (((bhargavaSlice₁ A).1 * (bhargavaSlice₂ A).1 * (bhargavaSlice₃ A).1 : ℤ) : ℚ) = 0 :=
      congrArg QuadraticAlgebra.re (congrArg Subtype.val hnorm_gen.symm)
    have hZ : (bhargavaSlice₁ A).1 * (bhargavaSlice₂ A).1 * (bhargavaSlice₃ A).1 = 0 := by
      exact_mod_cast hre
    have hpos : 0 < (bhargavaSlice₁ A).1 * (bhargavaSlice₂ A).1 * (bhargavaSlice₃ A).1 :=
      mul_pos (mul_pos ha₁ ha₂) ha₃
    omega
  apply le_antisymm hle_pos
  rw [Ideal.span_singleton_le_iff_mem]
  let J_pos := quadFormRawIdeal hd hsf (bhargavaSlice₁ A).1 (bhargavaSlice₁ A).2.1 *
    quadFormRawIdeal hd hsf (bhargavaSlice₂ A).1 (bhargavaSlice₂ A).2.1 *
    quadFormRawIdeal hd hsf (bhargavaSlice₃ A).1 (bhargavaSlice₃ A).2.1
  let J_neg := quadFormRawIdeal hd hsf (bhargavaSlice₁ A).1 (-(bhargavaSlice₁ A).2.1) *
    quadFormRawIdeal hd hsf (bhargavaSlice₂ A).1 (-(bhargavaSlice₂ A).2.1) *
    quadFormRawIdeal hd hsf (bhargavaSlice₃ A).1 (-(bhargavaSlice₃ A).2.1)
  have hprod_J : J_pos * J_neg =
      Ideal.span {(((bhargavaSlice₁ A).1 * (bhargavaSlice₂ A).1 * (bhargavaSlice₃ A).1 : ℤ) : R)} := by
    dsimp [J_pos, J_neg]
    calc
      (quadFormRawIdeal hd hsf (bhargavaSlice₁ A).1 (bhargavaSlice₁ A).2.1 *
        quadFormRawIdeal hd hsf (bhargavaSlice₂ A).1 (bhargavaSlice₂ A).2.1 *
        quadFormRawIdeal hd hsf (bhargavaSlice₃ A).1 (bhargavaSlice₃ A).2.1) *
      (quadFormRawIdeal hd hsf (bhargavaSlice₁ A).1 (-(bhargavaSlice₁ A).2.1) *
        quadFormRawIdeal hd hsf (bhargavaSlice₂ A).1 (-(bhargavaSlice₂ A).2.1) *
        quadFormRawIdeal hd hsf (bhargavaSlice₃ A).1 (-(bhargavaSlice₃ A).2.1))
        = (quadFormRawIdeal hd hsf (bhargavaSlice₁ A).1 (bhargavaSlice₁ A).2.1 *
            quadFormRawIdeal hd hsf (bhargavaSlice₁ A).1 (-(bhargavaSlice₁ A).2.1)) *
          (quadFormRawIdeal hd hsf (bhargavaSlice₂ A).1 (bhargavaSlice₂ A).2.1 *
            quadFormRawIdeal hd hsf (bhargavaSlice₂ A).1 (-(bhargavaSlice₂ A).2.1)) *
          (quadFormRawIdeal hd hsf (bhargavaSlice₃ A).1 (bhargavaSlice₃ A).2.1 *
            quadFormRawIdeal hd hsf (bhargavaSlice₃ A).1 (-(bhargavaSlice₃ A).2.1)) := by ring
      _ = Ideal.span {((bhargavaSlice₁ A).1 : R)} *
            Ideal.span {((bhargavaSlice₂ A).1 : R)} *
            Ideal.span {((bhargavaSlice₃ A).1 : R)} := by
            rw [quadFormRawIdeal_mul_neg_eq_span hd hsf hΔ,
              quadFormRawIdeal_mul_neg_eq_span hd hsf ((discr_bhargavaSlice₂_eq A).trans hΔ),
              quadFormRawIdeal_mul_neg_eq_span hd hsf ((discr_bhargavaSlice₃_eq A).trans hΔ)]
      _ = Ideal.span
            {(((bhargavaSlice₁ A).1 * (bhargavaSlice₂ A).1 * (bhargavaSlice₃ A).1 : ℤ) : R)} := by
            rw [Ideal.span_singleton_mul_span_singleton,
              Ideal.span_singleton_mul_span_singleton, Int.cast_mul, Int.cast_mul]
  have hmem_prod : bhargavaCubeGen hd hsf A *
      imagQuadConjInt hd (bhargavaCubeGen hd hsf A) ∈
      Ideal.span {imagQuadConjInt hd (bhargavaCubeGen hd hsf A)} * J_pos := by
    rw [mul_comm (Ideal.span _), hnorm_gen]
    exact Ideal.mul_mono_right hle_conj (by rw [hprod_J]; exact Ideal.subset_span rfl)
  have hle_mul : Ideal.span {imagQuadConjInt hd (bhargavaCubeGen hd hsf A)} * J_pos ≤
      { carrier := {t : R | ∃ z ∈ J_pos, imagQuadConjInt hd (bhargavaCubeGen hd hsf A) * z = t}
        add_mem' := by
          rintro _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
          exact ⟨z₁ + z₂, J_pos.add_mem hz₁ hz₂, mul_add _ z₁ z₂⟩
        zero_mem' := ⟨0, J_pos.zero_mem, mul_zero _⟩
        smul_mem' := by
          rintro r _ ⟨z, hz, rfl⟩
          exact ⟨r * z, J_pos.mul_mem_left r hz, by ring⟩ } := by
    rw [Ideal.mul_le]
    intro u hu z hz
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hu
    exact ⟨r * z, J_pos.mul_mem_left r hz, by ring⟩
  obtain ⟨z, hz, hzeq⟩ := hle_mul hmem_prod
  have hgen_eq_z : bhargavaCubeGen hd hsf A = z :=
    mul_left_cancel₀ hconj_ne_zero (by rw [hzeq, mul_comm])
  rwa [hgen_eq_z]

/-- Extract the `2 × 2 × 2` integer Bhargava cube attached to a generator `β ∈ 𝓞(ℚ(√d))` of a
triple ideal product `I(a₁, b₁) * I(a₂, b₂) * I(a₃, b₃) = Ideal.span {β}`. -/
noncomputable def tripleGenToBhargavaCube {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℤ}
    (β : letI := imagQuadField_fact hd
         NumberField.RingOfIntegers (ImagQuadField d))
    (hβ : letI := imagQuadField_fact hd
          quadFormRawIdeal hd hsf a₁ b₁ * quadFormRawIdeal hd hsf a₂ b₂ *
            quadFormRawIdeal hd hsf a₃ b₃ = Ideal.span {β}) :
    BhargavaCube :=
  letI := imagQuadField_fact hd
  letI := imagQuadField_numberField hd
  let R := NumberField.RingOfIntegers (ImagQuadField d)
  let basis := (exists_imagQuadIntBasis hd hsf).choose
  let e := fun (a b : ℤ) (idx : Fin 2) =>
    if idx = 0 then (a : R) else gaussThetaInt hd hsf b
  fun i j k =>
    have hmem : e a₁ b₁ i * e a₂ b₂ j * e a₃ b₃ k ∈ Ideal.span {β} := by
      rw [← hβ]
      have h1 : e a₁ b₁ i ∈ quadFormRawIdeal hd hsf a₁ b₁ := by
        dsimp [e]; split_ifs
        · exact Ideal.subset_span (Set.mem_insert _ _)
        · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have h2 : e a₂ b₂ j ∈ quadFormRawIdeal hd hsf a₂ b₂ := by
        dsimp [e]; split_ifs
        · exact Ideal.subset_span (Set.mem_insert _ _)
        · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have h3 : e a₃ b₃ k ∈ quadFormRawIdeal hd hsf a₃ b₃ := by
        dsimp [e]; split_ifs
        · exact Ideal.subset_span (Set.mem_insert _ _)
        · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul h1 h2) h3
    basis.repr (Ideal.mem_span_singleton.mp hmem).choose 1

private theorem eight_mul_tripleGenToBhargavaCube {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℤ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (h₁ : b₁ ^ 2 - 4 * a₁ * c₁ = imagQuadDiscr d)
    (h₂ : b₂ ^ 2 - 4 * a₂ * c₂ = imagQuadDiscr d)
    (h₃ : b₃ ^ 2 - 4 * a₃ * c₃ = imagQuadDiscr d) :
    letI := imagQuadField_fact hd
    letI := imagQuadField_numberField hd
    ∀ (β : NumberField.RingOfIntegers (ImagQuadField d))
      (hβ : quadFormRawIdeal hd hsf a₁ b₁ * quadFormRawIdeal hd hsf a₂ b₂ *
        quadFormRawIdeal hd hsf a₃ b₃ = Ideal.span {β}),
      let basis := (exists_imagQuadIntBasis hd hsf).choose
      let V : ℤ := basis.repr β 1
      let U : ℤ := if d % 4 = 1 then 2 * basis.repr β 0 + basis.repr β 1 else 2 * basis.repr β 0
      let A := tripleGenToBhargavaCube hd hsf β hβ
      let N : ℤ := a₁ * a₂ * a₃
      let Δ : ℤ := imagQuadDiscr d
      U ^ 2 - Δ * V ^ 2 = 4 * a₁ * a₂ * a₃ ∧
      8 * N * A 0 0 0 = -8 * V * a₁ * a₂ * a₃ ∧
      8 * N * A 0 0 1 = 4 * U * a₁ * a₂ - 4 * V * a₁ * a₂ * b₃ ∧
      8 * N * A 0 1 0 = 4 * U * a₁ * a₃ - 4 * V * a₁ * a₃ * b₂ ∧
      8 * N * A 0 1 1 = -2 * Δ * V * a₁ + 2 * U * a₁ * b₂ + 2 * U * a₁ * b₃ - 2 * V * a₁ * b₂ * b₃ ∧
      8 * N * A 1 0 0 = 4 * U * a₂ * a₃ - 4 * V * a₂ * a₃ * b₁ ∧
      8 * N * A 1 0 1 = -2 * Δ * V * a₂ + 2 * U * a₂ * b₁ + 2 * U * a₂ * b₃ - 2 * V * a₂ * b₁ * b₃ ∧
      8 * N * A 1 1 0 = -2 * Δ * V * a₃ + 2 * U * a₃ * b₁ + 2 * U * a₃ * b₂ - 2 * V * a₃ * b₁ * b₂ ∧
      8 * N * A 1 1 1 = Δ * U - Δ * V * b₁ - Δ * V * b₂ - Δ * V * b₃ +
        U * b₁ * b₂ + U * b₁ * b₃ + U * b₂ * b₃ - V * b₁ * b₂ * b₃ := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  let R := NumberField.RingOfIntegers (ImagQuadField d)
  intro β hβ
  dsimp only
  let basis := (exists_imagQuadIntBasis hd hsf).choose
  have hspec := (exists_imagQuadIntBasis hd hsf).choose_spec
  have hcoe_repr : ∀ w : R,
      (w : ImagQuadField d) =
        ⟨((if d % 4 = 1 then 2 * basis.repr w 0 + basis.repr w 1
            else 2 * basis.repr w 0 : ℤ) : ℚ) / 2,
         (basis.repr w 1 : ℚ) * imagQuadEta d⟩ := by
    intro w
    have hw : w = (basis.repr w 0) • basis 0 + (basis.repr w 1) • basis 1 := by
      have h := (basis.sum_repr w).symm
      rw [Fin.sum_univ_two] at h
      exact h
    conv_lhs => rw [hw]
    rw [zsmul_eq_mul, zsmul_eq_mul, hspec.1, mul_one]
    change ((basis.repr w 0 : ℤ) : ImagQuadField d) +
      ((basis.repr w 1 : ℤ) : ImagQuadField d) * ((basis 1 : R) : ImagQuadField d) = _
    rw [hspec.2]
    unfold imagQuadGenVal imagQuadEta
    split_ifs
    · ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
          imagQuad_intCast_re, imagQuad_intCast_im]
        push_cast; ring
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
          imagQuad_intCast_re, imagQuad_intCast_im]
        ring
    · ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
          imagQuad_intCast_re, imagQuad_intCast_im]
        push_cast; ring
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
          imagQuad_intCast_re, imagQuad_intCast_im]
        ring
  obtain ⟨hβ_conj, hβ_norm, _⟩ := norm_eq_of_triple_mul_eq_span hd hsf ha₁ ha₂ ha₃ h₁ h₂ h₃ β hβ
  let V : ℤ := basis.repr β 1
  let U : ℤ := if d % 4 = 1 then 2 * basis.repr β 0 + basis.repr β 1 else 2 * basis.repr β 0
  have hβ_coe : (β : ImagQuadField d) = ⟨(U : ℚ) / 2, (V : ℚ) * imagQuadEta d⟩ := hcoe_repr β
  have hη_sq := four_mul_d_mul_imagQuadEta_sq d
  have hη_ne := imagQuadEta_ne_zero d
  have hnorm_U : U ^ 2 - imagQuadDiscr d * V ^ 2 = 4 * a₁ * a₂ * a₃ := by
    have hQ : (U : ℚ) ^ 2 - (imagQuadDiscr d : ℚ) * (V : ℚ) ^ 2 =
        4 * (a₁ : ℚ) * (a₂ : ℚ) * (a₃ : ℚ) := by
      rw [hβ_coe] at hβ_norm
      unfold imagQuadNormQ at hβ_norm
      simp only [MonoidHom.coe_mk, OneHom.coe_mk] at hβ_norm
      push_cast at hβ_norm
      nlinarith
    exact_mod_cast hQ
  have h_elim : ∀ u v : ℚ, (d : ℚ) * u * v =
      ((imagQuadDiscr d : ℚ) / 4) * (u / imagQuadEta d) * (v / imagQuadEta d) := by
    intro u v
    have h1 : (d : ℚ) * (imagQuadEta d) ^ 2 = (imagQuadDiscr d : ℚ) / 4 := by linarith
    rw [← h1]
    field_simp [hη_ne]
  have hEntry : ∀ (i j k : Fin 2),
      ((8 * (a₁ * a₂ * a₃) * tripleGenToBhargavaCube hd hsf β hβ i j k : ℤ) : ℚ) =
        (8 / imagQuadEta d) *
          (imagQuadConj d (β : ImagQuadField d) *
            ((if i = 0 then (a₁ : ImagQuadField d) else ⟨(b₁ : ℚ) / 2, imagQuadEta d⟩) *
             (if j = 0 then (a₂ : ImagQuadField d) else ⟨(b₂ : ℚ) / 2, imagQuadEta d⟩) *
             (if k = 0 then (a₃ : ImagQuadField d) else ⟨(b₃ : ℚ) / 2, imagQuadEta d⟩))).im := by
    intro i j k
    let e := fun (a b : ℤ) (idx : Fin 2) =>
      if idx = 0 then (a : R) else gaussThetaInt hd hsf b
    have hmem : e a₁ b₁ i * e a₂ b₂ j * e a₃ b₃ k ∈ Ideal.span {β} := by
      rw [← hβ]
      have hm1 : e a₁ b₁ i ∈ quadFormRawIdeal hd hsf a₁ b₁ := by
        dsimp [e]; split_ifs
        · exact Ideal.subset_span (Set.mem_insert _ _)
        · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have hm2 : e a₂ b₂ j ∈ quadFormRawIdeal hd hsf a₂ b₂ := by
        dsimp [e]; split_ifs
        · exact Ideal.subset_span (Set.mem_insert _ _)
        · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have hm3 : e a₃ b₃ k ∈ quadFormRawIdeal hd hsf a₃ b₃ := by
        dsimp [e]; split_ifs
        · exact Ideal.subset_span (Set.mem_insert _ _)
        · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hm1 hm2) hm3
    let q : R := (Ideal.mem_span_singleton.mp hmem).choose
    have hq_spec : e a₁ b₁ i * e a₂ b₂ j * e a₃ b₃ k = β * q :=
      (Ideal.mem_span_singleton.mp hmem).choose_spec
    have hA_eq : tripleGenToBhargavaCube hd hsf β hβ i j k = basis.repr q 1 := rfl
    have hNq : ((a₁ * a₂ * a₃ : ℤ) : R) * q =
        imagQuadConjInt hd β * (e a₁ b₁ i * e a₂ b₂ j * e a₃ b₃ k) := by
      rw [← hβ_conj, hq_spec]; ring
    have hNq_K := congrArg (fun w : R => (w : ImagQuadField d)) hNq
    change (((a₁ * a₂ * a₃ : ℤ) : ImagQuadField d) * (q : ImagQuadField d)) =
      imagQuadConj d (β : ImagQuadField d) *
        ((e a₁ b₁ i : ImagQuadField d) * (e a₂ b₂ j : ImagQuadField d) *
          (e a₃ b₃ k : ImagQuadField d)) at hNq_K
    have he1 : (e a₁ b₁ i : ImagQuadField d) =
        if i = 0 then (a₁ : ImagQuadField d) else ⟨(b₁ : ℚ) / 2, imagQuadEta d⟩ := by
      dsimp [e]; split_ifs with hi
      · rfl
      · exact (coe_gaussThetaInt hd hsf h₁).trans (gaussThetaVal_eq_eta d b₁)
    have he2 : (e a₂ b₂ j : ImagQuadField d) =
        if j = 0 then (a₂ : ImagQuadField d) else ⟨(b₂ : ℚ) / 2, imagQuadEta d⟩ := by
      dsimp [e]; split_ifs with hj
      · rfl
      · exact (coe_gaussThetaInt hd hsf h₂).trans (gaussThetaVal_eq_eta d b₂)
    have he3 : (e a₃ b₃ k : ImagQuadField d) =
        if k = 0 then (a₃ : ImagQuadField d) else ⟨(b₃ : ℚ) / 2, imagQuadEta d⟩ := by
      dsimp [e]; split_ifs with hk
      · rfl
      · exact (coe_gaussThetaInt hd hsf h₃).trans (gaussThetaVal_eq_eta d b₃)
    rw [he1, he2, he3] at hNq_K
    have him := congrArg QuadraticAlgebra.im hNq_K
    have him_lhs : (((a₁ * a₂ * a₃ : ℤ) : ImagQuadField d) * (q : ImagQuadField d)).im =
        ((a₁ * a₂ * a₃ : ℤ) : ℚ) * (basis.repr q 1 : ℚ) * imagQuadEta d := by
      rw [hcoe_repr q]
      simp only [QuadraticAlgebra.im_mul, imagQuad_intCast_re, imagQuad_intCast_im]
      ring
    rw [him_lhs] at him
    rw [hA_eq, ← him]
    push_cast
    field_simp [hη_ne]
  have hCheck : ∀ (i j k : Fin 2) (rhs : ℤ),
      (8 / imagQuadEta d) *
          (imagQuadConj d (⟨(U : ℚ) / 2, (V : ℚ) * imagQuadEta d⟩ : ImagQuadField d) *
            ((if i = 0 then (a₁ : ImagQuadField d) else ⟨(b₁ : ℚ) / 2, imagQuadEta d⟩) *
             (if j = 0 then (a₂ : ImagQuadField d) else ⟨(b₂ : ℚ) / 2, imagQuadEta d⟩) *
             (if k = 0 then (a₃ : ImagQuadField d) else ⟨(b₃ : ℚ) / 2, imagQuadEta d⟩))).im =
        (rhs : ℚ) →
      8 * (a₁ * a₂ * a₃) * tripleGenToBhargavaCube hd hsf β hβ i j k = rhs := by
    intro i j k rhs hrhs
    have h1 := hEntry i j k
    rw [hβ_coe] at h1
    exact_mod_cast h1.trans hrhs
  refine ⟨hnorm_U, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply hCheck
    simp only [Fin.isValue, ↓reduceIte, (show (1 : Fin 2) ≠ 0 by decide),
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      imagQuadConj_re, imagQuadConj_im,
      imagQuad_intCast_re, imagQuad_intCast_im, h_elim]
    field_simp [hη_ne]
    dsimp only [U, V, basis]
    split_ifs <;> push_cast <;> ring

/-- Bhargava's Fundamental Bijection for Imaginary Quadratic Ideal Triples:
for any negative squarefree `d < 0` and any three positive-definite triples
`(a₁, b₁, c₁), (a₂, b₂, c₂), (a₃, b₃, c₃)` of discriminant `imagQuadDiscr d`, integer `2 × 2 × 2`
Bhargava cubes with slices `(a₁, b₁, c₁), (a₂, b₂, c₂), (a₃, b₃, c₃)` are in exact `1`-to-`1`
bijection with generators `β ∈ 𝓞 (ℚ(√d))` satisfying
`I(a₁, b₁) * I(a₂, b₂) * I(a₃, b₃) = Ideal.span {β}`. -/
theorem nonempty_bhargavaCubeEquivTripleGen {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℤ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (h₁ : b₁ ^ 2 - 4 * a₁ * c₁ = imagQuadDiscr d)
    (h₂ : b₂ ^ 2 - 4 * a₂ * c₂ = imagQuadDiscr d)
    (h₃ : b₃ ^ 2 - 4 * a₃ * c₃ = imagQuadDiscr d) :
    letI := imagQuadField_fact hd
    Nonempty
      ({A : BhargavaCube //
        bhargavaSlice₁ A = (a₁, b₁, c₁) ∧
        bhargavaSlice₂ A = (a₂, b₂, c₂) ∧
        bhargavaSlice₃ A = (a₃, b₃, c₃)} ≃
      {β : NumberField.RingOfIntegers (ImagQuadField d) //
        quadFormRawIdeal hd hsf a₁ b₁ * quadFormRawIdeal hd hsf a₂ b₂ *
          quadFormRawIdeal hd hsf a₃ b₃ = Ideal.span {β}}) := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  let R := NumberField.RingOfIntegers (ImagQuadField d)
  have hSlice₁_of_cube : ∀ {x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ : ℤ}
      (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hx₃ : 0 < x₃)
      (hd₁ : y₁ ^ 2 - 4 * x₁ * z₁ = imagQuadDiscr d)
      (hd₂ : y₂ ^ 2 - 4 * x₂ * z₂ = imagQuadDiscr d)
      (hd₃ : y₃ ^ 2 - 4 * x₃ * z₃ = imagQuadDiscr d)
      (β : R)
      (hβ : quadFormRawIdeal hd hsf x₁ y₁ * quadFormRawIdeal hd hsf x₂ y₂ *
        quadFormRawIdeal hd hsf x₃ y₃ = Ideal.span {β}),
      bhargavaSlice₁ (tripleGenToBhargavaCube hd hsf β hβ) = (x₁, y₁, z₁) := by
    intro x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ hx₁ hx₂ hx₃ hd₁ hd₂ hd₃ β hβ
    obtain ⟨hN, h000, h001, h010, h011, h100, h101, h110, h111⟩ :=
      eight_mul_tripleGenToBhargavaCube hd hsf hx₁ hx₂ hx₃ hd₁ hd₂ hd₃ β hβ
    let A := tripleGenToBhargavaCube hd hsf β hβ
    let N : ℤ := x₁ * x₂ * x₃
    have h64N2_pos : 0 < 64 * N ^ 2 := by
      have : 0 < N := mul_pos (mul_pos hx₁ hx₂) hx₃
      nlinarith
    have hN' : _ := hN
    rw [← hd₁] at hN' h011 h101 h110 h111
    have h_a : (bhargavaSlice₁ A).1 = x₁ := by
      apply mul_left_cancel₀ h64N2_pos.ne'
      have hlhs : (64 * N ^ 2) * (bhargavaSlice₁ A).1 =
          -((8 * N * A 0 0 0) * (8 * N * A 0 1 1) - (8 * N * A 0 0 1) * (8 * N * A 0 1 0)) := by
        unfold bhargavaSlice₁; ring
      rw [hlhs, h000, h011, h001, h010]
      dsimp [N]
      linear_combination 16 * x₁ ^ 2 * x₂ * x₃ * hN'
    have h_b : (bhargavaSlice₁ A).2.1 = y₁ := by
      apply mul_left_cancel₀ h64N2_pos.ne'
      have hlhs : (64 * N ^ 2) * (bhargavaSlice₁ A).2.1 =
          -((8 * N * A 0 0 0) * (8 * N * A 1 1 1) + (8 * N * A 1 0 0) * (8 * N * A 0 1 1) -
            (8 * N * A 0 0 1) * (8 * N * A 1 1 0) - (8 * N * A 1 0 1) * (8 * N * A 0 1 0)) := by
        unfold bhargavaSlice₁; ring
      rw [hlhs, h000, h111, h100, h011, h001, h110, h101, h010]
      dsimp [N]
      linear_combination 16 * x₁ * x₂ * x₃ * y₁ * hN'
    have h_c : (bhargavaSlice₁ A).2.2 = z₁ := by
      apply mul_left_cancel₀ h64N2_pos.ne'
      have hlhs : (64 * N ^ 2) * (bhargavaSlice₁ A).2.2 =
          -((8 * N * A 1 0 0) * (8 * N * A 1 1 1) - (8 * N * A 1 0 1) * (8 * N * A 1 1 0)) := by
        unfold bhargavaSlice₁; ring
      rw [hlhs, h100, h111, h101, h110]
      dsimp [N]
      linear_combination 16 * x₁ * x₂ * x₃ * z₁ * hN'
    exact Prod.ext h_a (Prod.ext h_b h_c)
  refine ⟨{
    toFun := fun ⟨A, hs₁, hs₂, hs₃⟩ =>
      ⟨bhargavaCubeGen hd hsf A, by
        have hΔ : bhargavaCubeDiscr A = imagQuadDiscr d := by
          unfold bhargavaCubeDiscr; rw [hs₁]; exact h₁
        have hEq := triple_mul_eq_span_bhargavaCubeGen hd hsf A hΔ
          (by rw [hs₁]; exact ha₁) (by rw [hs₂]; exact ha₂) (by rw [hs₃]; exact ha₃)
        simpa [hs₁, hs₂, hs₃] using hEq⟩
    invFun := fun ⟨β, hβ⟩ =>
      ⟨tripleGenToBhargavaCube hd hsf β hβ, by
        have hs₁ := hSlice₁_of_cube ha₁ ha₂ ha₃ h₁ h₂ h₃ β hβ
        let e := fun (a b : ℤ) (idx : Fin 2) =>
          if idx = 0 then (a : R) else gaussThetaInt hd hsf b
        have he_mem : ∀ (a b : ℤ) (idx : Fin 2), e a b idx ∈ quadFormRawIdeal hd hsf a b := by
          intro a b idx
          dsimp [e]
          split_ifs
          · exact Ideal.subset_span (Set.mem_insert _ _)
          · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
        have hβ₁₂ : quadFormRawIdeal hd hsf a₂ b₂ * quadFormRawIdeal hd hsf a₁ b₁ *
            quadFormRawIdeal hd hsf a₃ b₃ = Ideal.span {β} := by
          rw [mul_comm (quadFormRawIdeal hd hsf a₂ b₂)]; exact hβ
        have hswap₁₂ : bhargavaSwap₁₂ (tripleGenToBhargavaCube hd hsf β hβ) =
            tripleGenToBhargavaCube hd hsf β hβ₁₂ := by
          funext i j k
          have hβ_ne := (norm_eq_of_triple_mul_eq_span hd hsf ha₁ ha₂ ha₃ h₁ h₂ h₃ β hβ).2.2
          have hmL : e a₁ b₁ j * e a₂ b₂ i * e a₃ b₃ k ∈ Ideal.span {β} := by
            rw [← hβ]
            exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (he_mem a₁ b₁ j) (he_mem a₂ b₂ i))
              (he_mem a₃ b₃ k)
          have hmR : e a₂ b₂ i * e a₁ b₁ j * e a₃ b₃ k ∈ Ideal.span {β} := by
            rw [mul_comm (e a₂ b₂ i)]; exact hmL
          have hq_eq : (Ideal.mem_span_singleton.mp hmL).choose =
              (Ideal.mem_span_singleton.mp hmR).choose := by
            apply mul_left_cancel₀ hβ_ne
            rw [← (Ideal.mem_span_singleton.mp hmL).choose_spec,
              ← (Ideal.mem_span_singleton.mp hmR).choose_spec]
            ring
          change (exists_imagQuadIntBasis hd hsf).choose.repr
              (Ideal.mem_span_singleton.mp hmL).choose 1 =
            (exists_imagQuadIntBasis hd hsf).choose.repr
              (Ideal.mem_span_singleton.mp hmR).choose 1
          rw [hq_eq]
        have hs₂ : bhargavaSlice₂ (tripleGenToBhargavaCube hd hsf β hβ) = (a₂, b₂, c₂) := by
          unfold bhargavaSlice₂
          rw [hswap₁₂]
          exact hSlice₁_of_cube ha₂ ha₁ ha₃ h₂ h₁ h₃ β hβ₁₂
        have hβ₁₃ : quadFormRawIdeal hd hsf a₃ b₃ * quadFormRawIdeal hd hsf a₂ b₂ *
            quadFormRawIdeal hd hsf a₁ b₁ = Ideal.span {β} := by
          rw [show quadFormRawIdeal hd hsf a₃ b₃ * quadFormRawIdeal hd hsf a₂ b₂ *
              quadFormRawIdeal hd hsf a₁ b₁ =
            quadFormRawIdeal hd hsf a₁ b₁ * quadFormRawIdeal hd hsf a₂ b₂ *
              quadFormRawIdeal hd hsf a₃ b₃ by ring]
          exact hβ
        have hswap₁₃ : bhargavaSwap₁₃ (tripleGenToBhargavaCube hd hsf β hβ) =
            tripleGenToBhargavaCube hd hsf β hβ₁₃ := by
          funext i j k
          have hβ_ne := (norm_eq_of_triple_mul_eq_span hd hsf ha₁ ha₂ ha₃ h₁ h₂ h₃ β hβ).2.2
          have hmL : e a₁ b₁ k * e a₂ b₂ j * e a₃ b₃ i ∈ Ideal.span {β} := by
            rw [← hβ]
            exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (he_mem a₁ b₁ k) (he_mem a₂ b₂ j))
              (he_mem a₃ b₃ i)
          have hmR : e a₃ b₃ i * e a₂ b₂ j * e a₁ b₁ k ∈ Ideal.span {β} := by
            rw [show e a₃ b₃ i * e a₂ b₂ j * e a₁ b₁ k =
              e a₁ b₁ k * e a₂ b₂ j * e a₃ b₃ i by ring]; exact hmL
          have hq_eq : (Ideal.mem_span_singleton.mp hmL).choose =
              (Ideal.mem_span_singleton.mp hmR).choose := by
            apply mul_left_cancel₀ hβ_ne
            rw [← (Ideal.mem_span_singleton.mp hmL).choose_spec,
              ← (Ideal.mem_span_singleton.mp hmR).choose_spec]
            ring
          change (exists_imagQuadIntBasis hd hsf).choose.repr
              (Ideal.mem_span_singleton.mp hmL).choose 1 =
            (exists_imagQuadIntBasis hd hsf).choose.repr
              (Ideal.mem_span_singleton.mp hmR).choose 1
          rw [hq_eq]
        have hs₃ : bhargavaSlice₃ (tripleGenToBhargavaCube hd hsf β hβ) = (a₃, b₃, c₃) := by
          unfold bhargavaSlice₃
          rw [hswap₁₃]
          exact hSlice₁_of_cube ha₃ ha₂ ha₁ h₃ h₂ h₁ β hβ₁₃
        exact ⟨hs₁, hs₂, hs₃⟩⟩
    left_inv := fun ⟨A, hs₁, hs₂, hs₃⟩ => by
      apply Subtype.ext
      funext i j k
      dsimp only
      have hΔ : bhargavaCubeDiscr A = imagQuadDiscr d := by
        unfold bhargavaCubeDiscr; rw [hs₁]; exact h₁
      have hβA : quadFormRawIdeal hd hsf a₁ b₁ * quadFormRawIdeal hd hsf a₂ b₂ *
          quadFormRawIdeal hd hsf a₃ b₃ = Ideal.span {bhargavaCubeGen hd hsf A} := by
        have hEq := triple_mul_eq_span_bhargavaCubeGen hd hsf A hΔ
          (by rw [hs₁]; exact ha₁) (by rw [hs₂]; exact ha₂) (by rw [hs₃]; exact ha₃)
        simpa [hs₁, hs₂, hs₃] using hEq
      have hβ_ne := (norm_eq_of_triple_mul_eq_span hd hsf ha₁ ha₂ ha₃ h₁ h₂ h₃
        (bhargavaCubeGen hd hsf A) hβA).2.2
      let e := fun (a b : ℤ) (idx : Fin 2) =>
        if idx = 0 then (a : R) else gaussThetaInt hd hsf b
      have he_mem : ∀ (a b : ℤ) (idx : Fin 2), e a b idx ∈ quadFormRawIdeal hd hsf a b := by
        intro a b idx
        dsimp [e]
        split_ifs
        · exact Ideal.subset_span (Set.mem_insert _ _)
        · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have hm : e a₁ b₁ i * e a₂ b₂ j * e a₃ b₃ k ∈ Ideal.span {bhargavaCubeGen hd hsf A} := by
        rw [← hβA]
        exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (he_mem a₁ b₁ i) (he_mem a₂ b₂ j))
          (he_mem a₃ b₃ k)
      have hq_eq : (Ideal.mem_span_singleton.mp hm).choose =
          (bhargavaQuotConst A i j k : R) +
            (A i j k : R) * gaussThetaInt hd hsf (bhargavaSlice₁ A).2.1 := by
        apply mul_left_cancel₀ hβ_ne
        rw [← (Ideal.mem_span_singleton.mp hm).choose_spec]
        have hquot := bhargavaCubeGen_mul_quot hd hsf A hΔ i j k
        simpa [e, hs₁, hs₂, hs₃] using hquot.symm
      change (exists_imagQuadIntBasis hd hsf).choose.repr
        (Ideal.mem_span_singleton.mp hm).choose 1 = A i j k
      rw [hq_eq]
      let basis := (exists_imagQuadIntBasis hd hsf).choose
      have hspec := (exists_imagQuadIntBasis hd hsf).choose_spec
      have hexpr : (bhargavaQuotConst A i j k : R) +
          (A i j k : R) * gaussThetaInt hd hsf (bhargavaSlice₁ A).2.1 =
          (bhargavaQuotConst A i j k + A i j k * gaussThetaShift d (bhargavaSlice₁ A).2.1) •
            basis 0 + (A i j k) • basis 1 := by
        unfold gaussThetaInt
        change (bhargavaQuotConst A i j k : R) +
          (A i j k : R) * (gaussThetaShift d (bhargavaSlice₁ A).2.1 • basis 0 + basis 1) = _
        rw [hspec.1]
        simp only [zsmul_eq_mul, mul_one]
        push_cast
        ring
      rw [hexpr, map_add, map_smul, map_smul, basis.repr_self, basis.repr_self]
      simp
    right_inv := fun ⟨β, hβ⟩ => by
      apply Subtype.ext
      dsimp only
      let A := tripleGenToBhargavaCube hd hsf β hβ
      have hs₁ := hSlice₁_of_cube ha₁ ha₂ ha₃ h₁ h₂ h₃ β hβ
      obtain ⟨_, h000, _, _, _, h100, _, _, _⟩ :=
        eight_mul_tripleGenToBhargavaCube hd hsf ha₁ ha₂ ha₃ h₁ h₂ h₃ β hβ
      let basis := (exists_imagQuadIntBasis hd hsf).choose
      have hspec := (exists_imagQuadIntBasis hd hsf).choose_spec
      let V : ℤ := basis.repr β 1
      let U : ℤ := if d % 4 = 1 then 2 * basis.repr β 0 + basis.repr β 1 else 2 * basis.repr β 0
      have hN_ne : (8 * (a₁ * a₂ * a₃) : ℤ) ≠ 0 := by
        have : 0 < a₁ * a₂ * a₃ := mul_pos (mul_pos ha₁ ha₂) ha₃
        omega
      have hA000 : A 0 0 0 = -V := mul_left_cancel₀ hN_ne (by linarith)
      have h2aA100 : 2 * a₁ * A 1 0 0 = U - V * b₁ := by
        have h4 : 4 * (a₂ * a₃) * (2 * a₁ * A 1 0 0) = 4 * (a₂ * a₃) * (U - V * b₁) := by
          linarith
        have h4_ne : (4 * (a₂ * a₃) : ℤ) ≠ 0 := by
          have : 0 < a₂ * a₃ := mul_pos ha₂ ha₃
          omega
        exact mul_left_cancel₀ h4_ne h4
      apply IsFractionRing.injective R (ImagQuadField d)
      unfold bhargavaCubeGen
      rw [hs₁]
      dsimp only [A] at hA000 h2aA100 ⊢
      rw [hA000]
      change (((a₁ * tripleGenToBhargavaCube hd hsf β hβ 1 0 0 : ℤ) : ImagQuadField d) -
        ((-V : ℤ) : ImagQuadField d) * ((gaussThetaInt hd hsf b₁ : R) : ImagQuadField d)) =
        (β : ImagQuadField d)
      rw [coe_gaussThetaInt hd hsf h₁, gaussThetaVal_eq_eta]
      have hβ_repr : β = (basis.repr β 0) • basis 0 + (basis.repr β 1) • basis 1 := by
        have h := (basis.sum_repr β).symm
        rw [Fin.sum_univ_two] at h
        exact h
      have hβ_coe : (β : ImagQuadField d) = ⟨(U : ℚ) / 2, (V : ℚ) * imagQuadEta d⟩ := by
        conv_lhs => rw [hβ_repr]
        rw [zsmul_eq_mul, zsmul_eq_mul, hspec.1, mul_one]
        change ((basis.repr β 0 : ℤ) : ImagQuadField d) +
          ((basis.repr β 1 : ℤ) : ImagQuadField d) * ((basis 1 : R) : ImagQuadField d) = _
        rw [hspec.2]
        dsimp [U, V]
        unfold imagQuadGenVal imagQuadEta
        split_ifs
        · ext
          · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
              imagQuad_intCast_re, imagQuad_intCast_im]
            push_cast; ring
          · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
              imagQuad_intCast_re, imagQuad_intCast_im]
            ring
        · ext
          · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
              imagQuad_intCast_re, imagQuad_intCast_im]
            push_cast; ring
          · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
              imagQuad_intCast_re, imagQuad_intCast_im]
            ring
      rw [hβ_coe]
      have h2Q : 2 * (a₁ : ℚ) * (tripleGenToBhargavaCube hd hsf β hβ 1 0 0 : ℚ) =
          (U : ℚ) - (V : ℚ) * (b₁ : ℚ) := by
        exact_mod_cast h2aA100
      ext
      · simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
          QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
          imagQuad_intCast_re, imagQuad_intCast_im, Int.cast_neg, Int.cast_mul]
        linarith
      · simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul,
          QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
          imagQuad_intCast_re, imagQuad_intCast_im, Int.cast_neg, Int.cast_mul]
        ring }⟩

/-- Bhargava's Fundamental Bijection for Imaginary Quadratic Ideal Triples:
for any negative squarefree `d < 0` and any three positive-definite triples
`(a₁, b₁, c₁), (a₂, b₂, c₂), (a₃, b₃, c₃)` of discriminant `imagQuadDiscr d`, integer `2 × 2 × 2`
Bhargava cubes with slices `(a₁, b₁, c₁), (a₂, b₂, c₂), (a₃, b₃, c₃)` are in exact `1`-to-`1`
bijection with generators `β ∈ 𝓞 (ℚ(√d))` satisfying
`I(a₁, b₁) * I(a₂, b₂) * I(a₃, b₃) = Ideal.span {β}`. -/
noncomputable def bhargavaCubeEquivTripleGen {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℤ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (h₁ : b₁ ^ 2 - 4 * a₁ * c₁ = imagQuadDiscr d)
    (h₂ : b₂ ^ 2 - 4 * a₂ * c₂ = imagQuadDiscr d)
    (h₃ : b₃ ^ 2 - 4 * a₃ * c₃ = imagQuadDiscr d) :
    letI := imagQuadField_fact hd
    {A : BhargavaCube //
      bhargavaSlice₁ A = (a₁, b₁, c₁) ∧
      bhargavaSlice₂ A = (a₂, b₂, c₂) ∧
      bhargavaSlice₃ A = (a₃, b₃, c₃)} ≃
    {β : NumberField.RingOfIntegers (ImagQuadField d) //
      quadFormRawIdeal hd hsf a₁ b₁ * quadFormRawIdeal hd hsf a₂ b₂ *
        quadFormRawIdeal hd hsf a₃ b₃ = Ideal.span {β}} :=
  Classical.choice (nonempty_bhargavaCubeEquivTripleGen hd hsf ha₁ ha₂ ha₃ h₁ h₂ h₃)

/-! ### Section 3: Fractional-ideal bridges and symmetric Hessian parametrization (`H = C₃`) -/

/-- Underlying coefficient triple `(a, b, c)` of a `GaussReducedForm d`. -/
def GaussReducedForm.toTriple {d : ℤ} (f : GaussReducedForm d) : ℤ × ℤ × ℤ :=
  (f.a, f.b, f.c)

/-- Conjugate coefficient triple `(a, -b, c)` of a `GaussReducedForm d`. -/
def GaussReducedForm.conjTriple {d : ℤ} (f : GaussReducedForm d) : ℤ × ℤ × ℤ :=
  (f.a, -f.b, f.c)

/-- Predicate cutting out Gauss reduced binary quadratic form triples `(a, b, c) ∈ ℤ³` of
fundamental discriminant `imagQuadDiscr d`. -/
def IsGaussReducedTriple (d : ℤ) (t : ℤ × ℤ × ℤ) : Prop :=
  t.2.1 ^ 2 - 4 * t.1 * t.2.2 = imagQuadDiscr d ∧
  0 < t.1 ∧ t.1 ≤ t.2.2 ∧ -t.1 < t.2.1 ∧ t.2.1 ≤ t.1 ∧ (t.1 = t.2.2 → 0 ≤ t.2.1)

/-- Canonical equivalence between `GaussReducedForm d` and `{t : ℤ × ℤ × ℤ // IsGaussReducedTriple d t}`. -/
def gaussReducedFormEquivTriple (d : ℤ) :
    GaussReducedForm d ≃ {t : ℤ × ℤ × ℤ // IsGaussReducedTriple d t} where
  toFun f := ⟨f.toTriple, ⟨f.discr_eq, f.a_pos, f.a_le_c, f.neg_a_lt_b, f.b_le_a,
    f.nonneg_b_of_a_eq_c⟩⟩
  invFun t :=
    { a := t.1.1
      b := t.1.2.1
      c := t.1.2.2
      discr_eq := t.2.1
      a_pos := t.2.2.1
      a_le_c := t.2.2.2.1
      neg_a_lt_b := t.2.2.2.2.1
      b_le_a := t.2.2.2.2.2.1
      nonneg_b_of_a_eq_c := t.2.2.2.2.2.2 }
  left_inv f := by cases f; rfl
  right_inv t := by rcases t with ⟨⟨a, b, c⟩, _⟩; rfl

theorem nonempty_fractionalTripleMulEquivSpan {d : ℤ} (hd : d < 0)
    (I₁ I₂ I₃ : letI := imagQuadField_fact hd
                (Ideal (NumberField.RingOfIntegers (ImagQuadField d)))⁰) :
    letI := imagQuadField_fact hd
    letI := imagQuadField_numberField hd
    Nonempty
      ({α : (ImagQuadField d)ˣ //
        FractionalIdeal.mk0 (ImagQuadField d) I₁ *
          FractionalIdeal.mk0 (ImagQuadField d) I₂ *
          FractionalIdeal.mk0 (ImagQuadField d) I₃ =
          toPrincipalIdeal (NumberField.RingOfIntegers (ImagQuadField d)) (ImagQuadField d) α} ≃
      {β : NumberField.RingOfIntegers (ImagQuadField d) //
        (I₁ : Ideal (NumberField.RingOfIntegers (ImagQuadField d))) *
          (I₂ : Ideal (NumberField.RingOfIntegers (ImagQuadField d))) *
          (I₃ : Ideal (NumberField.RingOfIntegers (ImagQuadField d))) = Ideal.span {β}}) := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  let R := NumberField.RingOfIntegers (ImagQuadField d)
  let K := ImagQuadField d
  have hmem_of_eq : ∀ (α : Kˣ),
      FractionalIdeal.mk0 K I₁ * FractionalIdeal.mk0 K I₂ * FractionalIdeal.mk0 K I₃ =
        toPrincipalIdeal R K α →
      ∃ β ∈ (I₁ : Ideal R) * (I₂ : Ideal R) * (I₃ : Ideal R), algebraMap R K β = (α : K) := by
    intro α hEq
    have hval := congrArg Units.val hEq
    rw [Units.val_mul, Units.val_mul, FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0,
      FractionalIdeal.coe_mk0, ← FractionalIdeal.coeIdeal_mul, ← FractionalIdeal.coeIdeal_mul,
      _root_.coe_toPrincipalIdeal] at hval
    have hmem : (α : K) ∈
        ((((I₁ : Ideal R) * (I₂ : Ideal R) * (I₃ : Ideal R) : Ideal R)) :
          FractionalIdeal R⁰ K) := by
      rw [hval]
      exact FractionalIdeal.mem_spanSingleton_self R⁰ (α : K)
    exact (FractionalIdeal.mem_coeIdeal R⁰).mp hmem
  let toUnit :
      {β : R // (I₁ : Ideal R) * (I₂ : Ideal R) * (I₃ : Ideal R) = Ideal.span {β}} →
        {α : Kˣ // FractionalIdeal.mk0 K I₁ * FractionalIdeal.mk0 K I₂ *
          FractionalIdeal.mk0 K I₃ = toPrincipalIdeal R K α} :=
    fun ⟨β, hβ⟩ =>
      have hJ_ne : (I₁ : Ideal R) * (I₂ : Ideal R) * (I₃ : Ideal R) ≠ 0 :=
        mem_nonZeroDivisors_iff_ne_zero.mp (I₁ * I₂ * I₃).2
      have hβ_ne : β ≠ 0 := by
        rintro rfl
        apply hJ_ne
        rw [hβ]
        simp
      have halg_ne : algebraMap R K β ≠ 0 := fun h0 =>
        hβ_ne (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
      ⟨Units.mk0 (algebraMap R K β) halg_ne, by
        apply Units.ext
        rw [Units.val_mul, Units.val_mul, FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0,
          FractionalIdeal.coe_mk0, ← FractionalIdeal.coeIdeal_mul, ← FractionalIdeal.coeIdeal_mul,
          _root_.coe_toPrincipalIdeal, Units.val_mk0, hβ, FractionalIdeal.coeIdeal_span_singleton]⟩
  exact ⟨
    { toFun := fun ⟨α, hEq⟩ =>
        let β : R := (hmem_of_eq α hEq).choose
        have hβ_alg : algebraMap R K β = (α : K) := (hmem_of_eq α hEq).choose_spec.2
        ⟨β, by
          apply (FractionalIdeal.coeIdeal_inj (K := K)).mp
          have hval := congrArg Units.val hEq
          rw [Units.val_mul, Units.val_mul, FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0,
            FractionalIdeal.coe_mk0, ← FractionalIdeal.coeIdeal_mul, ← FractionalIdeal.coeIdeal_mul,
            _root_.coe_toPrincipalIdeal] at hval
          rw [hval, FractionalIdeal.coeIdeal_span_singleton, hβ_alg]⟩
      invFun := toUnit
      left_inv := fun ⟨α, hEq⟩ => by
        apply Subtype.ext
        apply Units.ext
        dsimp only [toUnit]
        rw [Units.val_mk0]
        exact (hmem_of_eq α hEq).choose_spec.2
      right_inv := fun ⟨β, hβ⟩ => by
        apply Subtype.ext
        apply IsFractionRing.injective R K
        exact (hmem_of_eq (toUnit ⟨β, hβ⟩).1 (toUnit ⟨β, hβ⟩).2).choose_spec.2 }⟩

/-- Exact bridge between fractional principal-ideal generators `α ∈ (ℚ(√d))ˣ` of a triple product
of nonzero integral ideals and integral principal-ideal generators `β ∈ 𝓞(ℚ(√d))`. -/
noncomputable def fractionalTripleMulEquivSpan {d : ℤ} (hd : d < 0)
    (I₁ I₂ I₃ : letI := imagQuadField_fact hd
                (Ideal (NumberField.RingOfIntegers (ImagQuadField d)))⁰) :
    letI := imagQuadField_fact hd
    letI := imagQuadField_numberField hd
    {α : (ImagQuadField d)ˣ //
      FractionalIdeal.mk0 (ImagQuadField d) I₁ *
        FractionalIdeal.mk0 (ImagQuadField d) I₂ *
        FractionalIdeal.mk0 (ImagQuadField d) I₃ =
        toPrincipalIdeal (NumberField.RingOfIntegers (ImagQuadField d)) (ImagQuadField d) α} ≃
    {β : NumberField.RingOfIntegers (ImagQuadField d) //
      (I₁ : Ideal (NumberField.RingOfIntegers (ImagQuadField d))) *
        (I₂ : Ideal (NumberField.RingOfIntegers (ImagQuadField d))) *
        (I₃ : Ideal (NumberField.RingOfIntegers (ImagQuadField d))) = Ideal.span {β}} :=
  Classical.choice (nonempty_fractionalTripleMulEquivSpan hd I₁ I₂ I₃)

/-- Nonzero integral ideal `(Ideal (𝓞 (ℚ(√d))))⁰` attached to the conjugate of a `GaussReducedForm d`. -/
noncomputable def gaussConjFormIdeal {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    (f : GaussReducedForm d) :
    letI := imagQuadField_fact hd
    (Ideal (NumberField.RingOfIntegers (ImagQuadField d)))⁰ :=
  letI := imagQuadField_fact hd
  ⟨quadFormRawIdeal hd hsf f.a (-f.b), by
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro hbot
    have hmem : (f.a : NumberField.RingOfIntegers (ImagQuadField d)) ∈
        quadFormRawIdeal hd hsf f.a (-f.b) :=
      Ideal.subset_span (Set.mem_insert _ _)
    rw [hbot] at hmem
    change (f.a : NumberField.RingOfIntegers (ImagQuadField d)) = 0 at hmem
    have hre : (f.a : ℚ) = 0 :=
      congrArg QuadraticAlgebra.re
        (congrArg (fun z : NumberField.RingOfIntegers (ImagQuadField d) => (z : ImagQuadField d))
          hmem)
    exact f.a_pos.ne' (by exact_mod_cast hre)⟩

theorem nonempty_fractionalTwoMulInvEquivSpan {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    (I₁ I₂ : letI := imagQuadField_fact hd
             (Ideal (NumberField.RingOfIntegers (ImagQuadField d)))⁰)
    (f₃ : GaussReducedForm d) :
    letI := imagQuadField_fact hd
    letI := imagQuadField_numberField hd
    Nonempty
      ({α : (ImagQuadField d)ˣ //
        FractionalIdeal.mk0 (ImagQuadField d) I₁ *
          FractionalIdeal.mk0 (ImagQuadField d) I₂ *
          (FractionalIdeal.mk0 (ImagQuadField d) (gaussFormIdeal hd hsf f₃))⁻¹ =
          toPrincipalIdeal (NumberField.RingOfIntegers (ImagQuadField d)) (ImagQuadField d) α} ≃
      {β : NumberField.RingOfIntegers (ImagQuadField d) //
        (I₁ : Ideal (NumberField.RingOfIntegers (ImagQuadField d))) *
          (I₂ : Ideal (NumberField.RingOfIntegers (ImagQuadField d))) *
          quadFormRawIdeal hd hsf f₃.a (-f₃.b) = Ideal.span {β}}) := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  let R := NumberField.RingOfIntegers (ImagQuadField d)
  let K := ImagQuadField d
  let I₃ := gaussFormIdeal hd hsf f₃
  let I₃_conj := gaussConjFormIdeal hd hsf f₃
  have ha_ne : algebraMap R K (f₃.a : R) ≠ 0 := by
    intro h0
    have hre : (f₃.a : ℚ) = 0 := congrArg QuadraticAlgebra.re h0
    exact f₃.a_pos.ne' (by exact_mod_cast hre)
  let u_a : Kˣ := Units.mk0 (algebraMap R K (f₃.a : R)) ha_ne
  have hnorm_unit :
      FractionalIdeal.mk0 K I₃ * FractionalIdeal.mk0 K I₃_conj = toPrincipalIdeal R K u_a := by
    apply Units.ext
    rw [Units.val_mul, FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0,
      ← FractionalIdeal.coeIdeal_mul, _root_.coe_toPrincipalIdeal, Units.val_mk0]
    change (((quadFormRawIdeal hd hsf f₃.a f₃.b *
        quadFormRawIdeal hd hsf f₃.a (-f₃.b) : Ideal R)) : FractionalIdeal R⁰ K) = _
    rw [quadFormRawIdeal_mul_neg_eq_span hd hsf f₃.discr_eq,
      FractionalIdeal.coeIdeal_span_singleton]
  let eUnit :
      {α : Kˣ // FractionalIdeal.mk0 K I₁ * FractionalIdeal.mk0 K I₂ *
          (FractionalIdeal.mk0 K I₃)⁻¹ = toPrincipalIdeal R K α} ≃
      {α' : Kˣ // FractionalIdeal.mk0 K I₁ * FractionalIdeal.mk0 K I₂ *
          FractionalIdeal.mk0 K I₃_conj = toPrincipalIdeal R K α'} :=
    { toFun := fun ⟨α, hα⟩ =>
        ⟨α * u_a, by
          rw [map_mul, ← hα, ← hnorm_unit]
          group⟩
      invFun := fun ⟨α', hα'⟩ =>
        ⟨α' * u_a⁻¹, by
          rw [map_mul, map_inv, ← hα', ← hnorm_unit]
          group⟩
      left_inv := fun ⟨α, _⟩ => Subtype.ext (by dsimp only; group)
      right_inv := fun ⟨α', _⟩ => Subtype.ext (by dsimp only; group) }
  exact ⟨eUnit.trans (fractionalTripleMulEquivSpan hd I₁ I₂ I₃_conj)⟩

/-- Exact bridge clearing a `(-1)`-exponent factor `(mk0 K (gaussFormIdeal f₃))⁻¹` via
`quadFormRawIdeal_mul_neg_eq_span`: fractional generators `α ∈ (ℚ(√d))ˣ` of
`I₁ * I₂ * I(f₃)⁻¹ = (α)` correspond `1`-to-`1` to integral generators `β ∈ 𝓞(ℚ(√d))` of
`I₁ * I₂ * Ī(f₃) = Ideal.span {β}`. -/
noncomputable def fractionalTwoMulInvEquivSpan {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    (I₁ I₂ : letI := imagQuadField_fact hd
             (Ideal (NumberField.RingOfIntegers (ImagQuadField d)))⁰)
    (f₃ : GaussReducedForm d) :
    letI := imagQuadField_fact hd
    letI := imagQuadField_numberField hd
    {α : (ImagQuadField d)ˣ //
      FractionalIdeal.mk0 (ImagQuadField d) I₁ *
        FractionalIdeal.mk0 (ImagQuadField d) I₂ *
        (FractionalIdeal.mk0 (ImagQuadField d) (gaussFormIdeal hd hsf f₃))⁻¹ =
        toPrincipalIdeal (NumberField.RingOfIntegers (ImagQuadField d)) (ImagQuadField d) α} ≃
    {β : NumberField.RingOfIntegers (ImagQuadField d) //
      (I₁ : Ideal (NumberField.RingOfIntegers (ImagQuadField d))) *
        (I₂ : Ideal (NumberField.RingOfIntegers (ImagQuadField d))) *
        quadFormRawIdeal hd hsf f₃.a (-f₃.b) = Ideal.span {β}} :=
  Classical.choice (nonempty_fractionalTwoMulInvEquivSpan hd hsf I₁ I₂ f₃)

/-- Symmetric `2 × 2 × 2` Bhargava cube attached to a binary cubic coefficient quadruple
`(p, q₁, r₁, s) ∈ ℤ⁴`: entries depend solely on the index weight `i + j + k ∈ {0, 1, 2, 3}`. -/
def hessianBhargavaCube (p q₁ r₁ s : ℤ) : BhargavaCube :=
  fun i j k =>
    if i.1 + j.1 + k.1 = 0 then p
    else if i.1 + j.1 + k.1 = 1 then q₁
    else if i.1 + j.1 + k.1 = 2 then r₁
    else s

/-- Hessian binary quadratic form `(q₁^2 - p r₁, q₁ r₁ - p s, r₁^2 - q₁ s)` of `(p, q₁, r₁, s)`. -/
def hessianForm (t : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (t.2.1 ^ 2 - t.1 * t.2.2.1,
   t.2.1 * t.2.2.1 - t.1 * t.2.2.2,
   t.2.2.1 ^ 2 - t.2.1 * t.2.2.2)

theorem hessianForm_neg (t : ℤ × ℤ × ℤ × ℤ) :
    hessianForm (-t.1, -t.2.1, -t.2.2.1, -t.2.2.2) = hessianForm t := by
  unfold hessianForm
  ext <;> dsimp <;> ring

theorem bhargavaSlice₁_hessian (p q₁ r₁ s : ℤ) :
    bhargavaSlice₁ (hessianBhargavaCube p q₁ r₁ s) = hessianForm (p, q₁, r₁, s) := by
  unfold bhargavaSlice₁ hessianBhargavaCube hessianForm
  simp only [Fin.val_zero, Fin.val_one]
  ext <;> dsimp <;> ring

theorem bhargavaSlice₂_hessian (p q₁ r₁ s : ℤ) :
    bhargavaSlice₂ (hessianBhargavaCube p q₁ r₁ s) = hessianForm (p, q₁, r₁, s) := by
  have hswap : bhargavaSwap₁₂ (hessianBhargavaCube p q₁ r₁ s) = hessianBhargavaCube p q₁ r₁ s := by
    funext i j k
    unfold bhargavaSwap₁₂ hessianBhargavaCube
    rw [show j.1 + i.1 + k.1 = i.1 + j.1 + k.1 by omega]
  unfold bhargavaSlice₂
  rw [hswap, bhargavaSlice₁_hessian]

theorem bhargavaSlice₃_hessian (p q₁ r₁ s : ℤ) :
    bhargavaSlice₃ (hessianBhargavaCube p q₁ r₁ s) = hessianForm (p, q₁, r₁, s) := by
  have hswap : bhargavaSwap₁₃ (hessianBhargavaCube p q₁ r₁ s) = hessianBhargavaCube p q₁ r₁ s := by
    funext i j k
    unfold bhargavaSwap₁₃ hessianBhargavaCube
    rw [show k.1 + j.1 + i.1 = i.1 + j.1 + k.1 by omega]
  unfold bhargavaSlice₃
  rw [hswap, bhargavaSlice₁_hessian]

/-- Automatic symmetry of equal-slice positive-definite Bhargava cubes: whenever all three slices of
`A : BhargavaCube` coincide with `(a, b, c)` (`0 < a`, `b^2 - 4 a c = imagQuadDiscr d`),
`A = hessianBhargavaCube (A 0 0 0) (A 1 0 0) (A 0 1 1) (A 1 1 1)`. -/
theorem bhargavaCube_eq_hessian_of_eq_slices {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    {a b c : ℤ} (ha : 0 < a) (hdisc : b ^ 2 - 4 * a * c = imagQuadDiscr d)
    (A : BhargavaCube)
    (hs₁ : bhargavaSlice₁ A = (a, b, c))
    (hs₂ : bhargavaSlice₂ A = (a, b, c))
    (hs₃ : bhargavaSlice₃ A = (a, b, c)) :
    A = hessianBhargavaCube (A 0 0 0) (A 1 0 0) (A 0 1 1) (A 1 1 1) := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  let R := NumberField.RingOfIntegers (ImagQuadField d)
  have hΔ : bhargavaCubeDiscr A = imagQuadDiscr d := by
    unfold bhargavaCubeDiscr; rw [hs₁]; exact hdisc
  have hβA : quadFormRawIdeal hd hsf a b * quadFormRawIdeal hd hsf a b *
      quadFormRawIdeal hd hsf a b = Ideal.span {bhargavaCubeGen hd hsf A} := by
    have hEq := triple_mul_eq_span_bhargavaCubeGen hd hsf A hΔ
      (by rw [hs₁]; exact ha) (by rw [hs₂]; exact ha) (by rw [hs₃]; exact ha)
    simpa [hs₁, hs₂, hs₃] using hEq
  have hβ_ne : bhargavaCubeGen hd hsf A ≠ 0 :=
    (norm_eq_of_triple_mul_eq_span hd hsf ha ha ha hdisc hdisc hdisc
      (bhargavaCubeGen hd hsf A) hβA).2.2
  have hcoeff_eq : ∀ (i₁ j₁ k₁ i₂ j₂ k₂ : Fin 2),
      (if i₁ = 0 then (a : R) else gaussThetaInt hd hsf b) *
        (if j₁ = 0 then (a : R) else gaussThetaInt hd hsf b) *
        (if k₁ = 0 then (a : R) else gaussThetaInt hd hsf b) =
      (if i₂ = 0 then (a : R) else gaussThetaInt hd hsf b) *
        (if j₂ = 0 then (a : R) else gaussThetaInt hd hsf b) *
        (if k₂ = 0 then (a : R) else gaussThetaInt hd hsf b) →
      A i₁ j₁ k₁ = A i₂ j₂ k₂ := by
    intro i₁ j₁ k₁ i₂ j₂ k₂ hprod_eq
    have hq₁ := bhargavaCubeGen_mul_quot hd hsf A hΔ i₁ j₁ k₁
    have hq₂ := bhargavaCubeGen_mul_quot hd hsf A hΔ i₂ j₂ k₂
    dsimp only at hq₁ hq₂
    rw [hs₁, hs₂, hs₃] at hq₁ hq₂
    dsimp only at hq₁ hq₂
    have hmul_eq : bhargavaCubeGen hd hsf A *
        ((bhargavaQuotConst A i₁ j₁ k₁ : R) + (A i₁ j₁ k₁ : R) * gaussThetaInt hd hsf b) =
        bhargavaCubeGen hd hsf A *
        ((bhargavaQuotConst A i₂ j₂ k₂ : R) + (A i₂ j₂ k₂ : R) * gaussThetaInt hd hsf b) := by
      rw [hq₁, hq₂, hprod_eq]
    have hlin_eq := mul_left_cancel₀ hβ_ne hmul_eq
    have him := congrArg (fun w : R => ((w : ImagQuadField d)).im) hlin_eq
    change (((bhargavaQuotConst A i₁ j₁ k₁ : ImagQuadField d) +
        (A i₁ j₁ k₁ : ImagQuadField d) *
          ((gaussThetaInt hd hsf b : R) : ImagQuadField d))).im =
      (((bhargavaQuotConst A i₂ j₂ k₂ : ImagQuadField d) +
        (A i₂ j₂ k₂ : ImagQuadField d) *
          ((gaussThetaInt hd hsf b : R) : ImagQuadField d))).im at him
    rw [coe_gaussThetaInt hd hsf hdisc, gaussThetaVal_eq_eta] at him
    simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
      imagQuad_intCast_re, imagQuad_intCast_im] at him
    have hη_ne : imagQuadEta d ≠ 0 := imagQuadEta_ne_zero d
    have hQ : (A i₁ j₁ k₁ : ℚ) = (A i₂ j₂ k₂ : ℚ) :=
      mul_right_cancel₀ hη_ne (by linarith)
    exact_mod_cast hQ
  have hq01 : A 0 0 1 = A 1 0 0 := hcoeff_eq 0 0 1 1 0 0
    (by simp only [Fin.isValue, ↓reduceIte, (show (1 : Fin 2) ≠ 0 by decide)]; ring)
  have hq10 : A 0 1 0 = A 1 0 0 := hcoeff_eq 0 1 0 1 0 0
    (by simp only [Fin.isValue, ↓reduceIte, (show (1 : Fin 2) ≠ 0 by decide)]; ring)
  have hr101 : A 1 0 1 = A 0 1 1 := hcoeff_eq 1 0 1 0 1 1
    (by simp only [Fin.isValue, ↓reduceIte, (show (1 : Fin 2) ≠ 0 by decide)]; ring)
  have hr110 : A 1 1 0 = A 0 1 1 := hcoeff_eq 1 1 0 0 1 1
    (by simp only [Fin.isValue, ↓reduceIte, (show (1 : Fin 2) ≠ 0 by decide)]; ring)
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [hessianBhargavaCube, hq01, hq10, hr101, hr110]

/-- Integer quadruples `(p, q₁, r₁, s) ∈ ℤ⁴` whose Hessian binary quadratic form
`(q₁^2 - p r₁, q₁ r₁ - p s, r₁^2 - q₁ s)` is Gauss reduced of fundamental discriminant
`imagQuadDiscr d`. -/
def HessianReducedCubicTuple (d : ℤ) : Type :=
  {t : ℤ × ℤ × ℤ × ℤ // IsGaussReducedTriple d (hessianForm t)}

/-- Positive-`p` Hessian-reduced integer quadruples `(p, q₁, r₁, s) ∈ ℤ⁴` (`p > 0`), parameterizing
nontrivial `C₃`-surjections of `ClassGroup (𝓞 (ℚ(√d)))` (`1`-to-`1` for `d ∉ {-1, -3}`). -/
def PosHessianReducedCubicTuple (d : ℤ) : Type :=
  {t : ℤ × ℤ × ℤ × ℤ // 0 < t.1 ∧ IsGaussReducedTriple d (hessianForm t)}

/-- Universal Hessian norm syzygy: for `(a, b, c) = hessianForm (p, q₁, r₁, s)`,
`p^2 * (4 a c - b^2) + (2 a q₁ - b p)^2 = 4 a^3`. -/
theorem hessian_norm_syzygy (t : ℤ × ℤ × ℤ × ℤ) :
    let h := hessianForm t
    t.1 ^ 2 * (4 * h.1 * h.2.2 - h.2.1 ^ 2) + (2 * h.1 * t.2.1 - h.2.1 * t.1) ^ 2 =
      4 * h.1 ^ 3 := by
  dsimp only
  unfold hessianForm
  ring

/-- Automatic Davenport–Heilbronn cusp-cutoff bounds on `PosHessianReducedCubicTuple d`:
every `(p, q₁, r₁, s)` with `p > 0` and Gauss-reduced Hessian `(a, b, c)` of discriminant
`imagQuadDiscr d` satisfies `|disc(ℚ(√d))| ≤ 4 a^3`, `3 p^2 ≤ 4 a`, and
`27 p^4 ≤ 16 |disc(ℚ(√d))|`. -/
theorem posHessianReducedCubicTuple_cusp_bounds {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    (t : PosHessianReducedCubicTuple d) :
    let a := (hessianForm t.1).1
    let p := t.1.1
    (imagQuadAbsDiscr d : ℤ) ≤ 4 * a ^ 3 ∧
      3 * p ^ 2 ≤ 4 * a ∧
      27 * p ^ 4 ≤ 16 * (imagQuadAbsDiscr d : ℤ) := by
  dsimp only
  let f : GaussReducedForm d := (gaussReducedFormEquivTriple d).symm ⟨hessianForm t.1, t.2.2⟩
  have hf_a : f.a = (hessianForm t.1).1 := rfl
  have hf_b : f.b = (hessianForm t.1).2.1 := rfl
  have hf_c : f.c = (hessianForm t.1).2.2 := rfl
  have h3a2 : 3 * (hessianForm t.1).1 ^ 2 ≤ (imagQuadAbsDiscr d : ℤ) := by
    rw [← hf_a]; exact f.three_mul_a_sq_le hd hsf
  have hD_eq : 4 * (hessianForm t.1).1 * (hessianForm t.1).2.2 - (hessianForm t.1).2.1 ^ 2 =
      (imagQuadAbsDiscr d : ℤ) := by
    have hdisc := t.2.2.1
    rw [imagQuadDiscr_eq_neg_absDiscr hd hsf] at hdisc
    linarith
  have hsyz := hessian_norm_syzygy t.1
  dsimp only at hsyz
  rw [hD_eq] at hsyz
  have hp1 : 1 ≤ t.1.1 := t.2.1
  have hp2 : 1 ≤ t.1.1 ^ 2 := by nlinarith
  have hD_pos : 0 < (imagQuadAbsDiscr d : ℤ) := by
    have := three_le_imagQuadAbsDiscr hd hsf
    omega
  have ha_pos : 0 < (hessianForm t.1).1 := t.2.2.2.1
  have h1 : (imagQuadAbsDiscr d : ℤ) ≤ 4 * (hessianForm t.1).1 ^ 3 := by
    nlinarith [sq_nonneg (2 * (hessianForm t.1).1 * t.1.2.1 - (hessianForm t.1).2.1 * t.1.1)]
  have h2 : 3 * t.1.1 ^ 2 ≤ 4 * (hessianForm t.1).1 := by
    have hmul : (3 * t.1.1 ^ 2) * (hessianForm t.1).1 ^ 2 ≤
        (4 * (hessianForm t.1).1) * (hessianForm t.1).1 ^ 2 := by
      have hp2D : t.1.1 ^ 2 * (3 * (hessianForm t.1).1 ^ 2) ≤
          t.1.1 ^ 2 * (imagQuadAbsDiscr d : ℤ) :=
        mul_le_mul_of_nonneg_left h3a2 (sq_nonneg _)
      nlinarith [sq_nonneg (2 * (hessianForm t.1).1 * t.1.2.1 - (hessianForm t.1).2.1 * t.1.1)]
    have ha2_pos : 0 < (hessianForm t.1).1 ^ 2 := sq_pos_of_pos ha_pos
    exact le_of_mul_le_mul_right hmul ha2_pos
  have h3 : 27 * t.1.1 ^ 4 ≤ 16 * (imagQuadAbsDiscr d : ℤ) := by
    have h9 : 9 * t.1.1 ^ 4 ≤ 16 * (hessianForm t.1).1 ^ 2 := by
      have hnonneg : 0 ≤ 3 * t.1.1 ^ 2 := by nlinarith
      nlinarith
    linarith
  exact ⟨h1, h2, h3⟩
theorem sigma_subtype_ext {ι α : Type*} {P : ι → α → Prop}
    {x y : (i : ι) × {a : α // P i a}} (hi : x.1 = y.1) (ha : x.2.1 = y.2.1) :
    x = y := by
  rcases x with ⟨i₁, ⟨a₁, hp₁⟩⟩
  rcases y with ⟨i₂, ⟨a₂, hp₂⟩⟩
  dsimp at hi ha
  subst hi; subst ha
  rfl

theorem sigma_pi_subtype_ext {ι κ α : Type*} {P : ι → κ → α → Prop}
    {x y : (i : ι) × (∀ j : κ, {a : α // P i j a})}
    (hi : x.1 = y.1) (ha : ∀ j, (x.2 j).1 = (y.2 j).1) :
    x = y := by
  rcases x with ⟨i₁, g₁⟩
  rcases y with ⟨i₂, g₂⟩
  dsimp at hi ha
  subst hi
  congr 1
  funext j
  exact Subtype.ext (ha j)

private theorem zpow_two_eq_mul {G : Type*} [Group G] (x : G) :
    x ^ (2 : ℤ) = x * x := by
  rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one]

private theorem zpow_three_eq_mul {G : Type*} [Group G] (x : G) :
    x ^ (3 : ℤ) = x * x * x := by
  rw [show (3 : ℤ) = 1 + 1 + 1 from rfl, zpow_add, zpow_add, zpow_one]

private theorem nonempty_piUnitEquivRelationData {d : ℤ} (hd : d < 0) {K : ℕ} {H : Type}
    [CommGroup H] (P : GroupRelationPresentation K H)
    (eClass : letI := imagQuadField_fact hd
              GaussReducedForm d ≃ ClassGroup (NumberField.RingOfIntegers (ImagQuadField d)))
    (σ : letI := imagQuadField_fact hd
         letI := imagQuadField_numberField hd
         ClassGroup (NumberField.RingOfIntegers (ImagQuadField d)) →
           (FractionalIdeal (NumberField.RingOfIntegers (ImagQuadField d))⁰ (ImagQuadField d))ˣ)
    (mkI : letI := imagQuadField_fact hd
           letI := imagQuadField_numberField hd
           GaussReducedForm d →
             (FractionalIdeal (NumberField.RingOfIntegers (ImagQuadField d))⁰ (ImagQuadField d))ˣ)
    (hσ : ∀ g : GaussReducedForm d, σ (eClass g) = mkI g)
    (R_rel : Fin K → Fin K → ℤ)
    (hP : P.rel = R_rel) :
    letI := imagQuadField_fact hd
    letI := imagQuadField_numberField hd
    Nonempty
      (((f : Fin K → GaussReducedForm d) ×
        (∀ j : Fin K,
          {α : (ImagQuadField d)ˣ //
            ∏ i : Fin K, (mkI (f i)) ^ (R_rel j i) =
              toPrincipalIdeal (NumberField.RingOfIntegers (ImagQuadField d))
                (ImagQuadField d) α})) ≃
      RelationGeneratorData P hd σ) := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  exact ⟨
    { toFun := fun ⟨f, α⟩ =>
        ⟨(fun i => eClass (f i), fun j => (α j).1), fun j => by
          dsimp only
          rw [hP]
          have hprod : (∏ i : Fin K, (σ (eClass (f i))) ^ (R_rel j i)) =
              ∏ i : Fin K, (mkI (f i)) ^ (R_rel j i) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [hσ (f i)]
          rw [hprod]
          exact (α j).2⟩
      invFun := fun ⟨⟨c, α⟩, hrel⟩ =>
        let f := fun i : Fin K => eClass.symm (c i)
        ⟨f, fun j =>
          ⟨α j, by
            have hj := hrel j
            dsimp only at hj
            rw [hP] at hj
            have hprod : (∏ i : Fin K, (mkI (f i)) ^ (R_rel j i)) =
                ∏ i : Fin K, (σ (c i)) ^ (R_rel j i) := by
              refine Finset.prod_congr rfl fun i _ => ?_
              have hci : c i = eClass (f i) := (eClass.apply_symm_apply (c i)).symm
              rw [hci, hσ (f i)]
            rw [hprod]
            exact hj⟩⟩
      left_inv := fun ⟨f, α⟩ =>
        sigma_pi_subtype_ext (funext fun i => eClass.symm_apply_apply (f i)) (fun _ => rfl)
      right_inv := fun ⟨⟨c, α⟩, _⟩ => by
        apply Subtype.ext
        apply Prod.ext
        · funext i; exact eClass.apply_symm_apply (c i)
        · rfl }⟩

private theorem nonempty_singleUnitEquivRelationData {d : ℤ} (hd : d < 0) {H : Type}
    [CommGroup H] (P : GroupRelationPresentation 1 H)
    (eClass : letI := imagQuadField_fact hd
              GaussReducedForm d ≃ ClassGroup (NumberField.RingOfIntegers (ImagQuadField d)))
    (σ : letI := imagQuadField_fact hd
         letI := imagQuadField_numberField hd
         ClassGroup (NumberField.RingOfIntegers (ImagQuadField d)) →
           (FractionalIdeal (NumberField.RingOfIntegers (ImagQuadField d))⁰ (ImagQuadField d))ˣ)
    (mkI : letI := imagQuadField_fact hd
           letI := imagQuadField_numberField hd
           GaussReducedForm d →
             (FractionalIdeal (NumberField.RingOfIntegers (ImagQuadField d))⁰ (ImagQuadField d))ˣ)
    (hσ : ∀ g : GaussReducedForm d, σ (eClass g) = mkI g)
    (hP_rel : P.rel 0 0 = 3) :
    letI := imagQuadField_fact hd
    letI := imagQuadField_numberField hd
    Nonempty
      (((f : GaussReducedForm d) ×
        {α₀ : (ImagQuadField d)ˣ //
          mkI f * mkI f * mkI f =
            toPrincipalIdeal (NumberField.RingOfIntegers (ImagQuadField d))
              (ImagQuadField d) α₀}) ≃
      RelationGeneratorData P hd σ) := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  exact ⟨
    { toFun := fun ⟨f, ⟨α₀, hα₀⟩⟩ =>
        ⟨(fun _ => eClass f, fun _ => α₀), fun j => by
          fin_cases j
          rw [Fin.prod_univ_one]
          change (σ (eClass f)) ^ (P.rel 0 0) = _
          rw [hP_rel, hσ f, zpow_three_eq_mul]
          exact hα₀⟩
      invFun := fun ⟨⟨c, α⟩, hrel⟩ =>
        let f := eClass.symm (c 0)
        ⟨f, ⟨α 0, by
          have h0 := hrel 0
          rw [Fin.prod_univ_one] at h0
          change (σ (c 0)) ^ (P.rel 0 0) = _ at h0
          rw [hP_rel] at h0
          have hcf : c 0 = eClass f := (eClass.apply_symm_apply (c 0)).symm
          rw [hcf, hσ f, zpow_three_eq_mul] at h0
          exact h0⟩⟩
      left_inv := fun ⟨f, ⟨α₀, _⟩⟩ =>
        sigma_subtype_ext (eClass.symm_apply_apply f) rfl
      right_inv := fun ⟨⟨c, α⟩, _⟩ => by
        apply Subtype.ext
        apply Prod.ext
        · funext i; fin_cases i; exact eClass.apply_symm_apply (c 0)
        · funext j; fin_cases j; rfl }⟩

theorem nonempty_hessianReducedCubicEquivRelationData {d : ℤ}
    (hd : d < 0) (hsf : Squarefree d) :
    Nonempty
      (HessianReducedCubicTuple d ≃
        RelationGeneratorData (oddCyclicDegThreePresentation (K := 1) le_rfl) hd
          (gaussClassSection hd hsf)) := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  let K := ImagQuadField d
  have hP_rel : (oddCyclicDegThreePresentation (K := 1) le_rfl).rel 0 0 = 3 := by
    change oddCyclicDegThreeRel (K := 1) le_rfl 0 0 = 3
    unfold oddCyclicDegThreeRel
    decide
  have hσ_apply : ∀ f : GaussReducedForm d,
      gaussClassSection hd hsf (gaussReducedFormEquivClassGroup hd hsf f) =
        FractionalIdeal.mk0 K (gaussFormIdeal hd hsf f) := by
    intro f
    unfold gaussClassSection
    rw [(gaussReducedFormEquivClassGroup hd hsf).symm_apply_apply]
  have hStep1 :
      Nonempty
        (HessianReducedCubicTuple d ≃
          (f : GaussReducedForm d) ×
            {A : BhargavaCube //
              bhargavaSlice₁ A = f.toTriple ∧
              bhargavaSlice₂ A = f.toTriple ∧
              bhargavaSlice₃ A = f.toTriple}) := by
    let fromSigma :
        ((f : GaussReducedForm d) ×
          {A : BhargavaCube //
            bhargavaSlice₁ A = f.toTriple ∧
            bhargavaSlice₂ A = f.toTriple ∧
            bhargavaSlice₃ A = f.toTriple}) →
          HessianReducedCubicTuple d :=
      fun ⟨f, ⟨A, hs₁, hs₂, hs₃⟩⟩ =>
        ⟨(A 0 0 0, A 1 0 0, A 0 1 1, A 1 1 1), by
          have hEq : hessianForm (A 0 0 0, A 1 0 0, A 0 1 1, A 1 1 1) = f.toTriple := by
            rw [← bhargavaSlice₁_hessian,
              ← bhargavaCube_eq_hessian_of_eq_slices hd hsf f.a_pos f.discr_eq A hs₁ hs₂ hs₃]
            exact hs₁
          rw [hEq]
          exact (gaussReducedFormEquivTriple d f).2⟩
    exact ⟨
      { toFun := fun t =>
          let f := (gaussReducedFormEquivTriple d).symm ⟨hessianForm t.1, t.2⟩
          have hf : f.toTriple = hessianForm t.1 :=
            congrArg Subtype.val ((gaussReducedFormEquivTriple d).apply_symm_apply _)
          ⟨f, ⟨hessianBhargavaCube t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2,
            by rw [bhargavaSlice₁_hessian, hf],
            by rw [bhargavaSlice₂_hessian, hf],
            by rw [bhargavaSlice₃_hessian, hf]⟩⟩
        invFun := fromSigma
        left_inv := fun ⟨⟨p, q₁, r₁, s⟩, ht⟩ => by
          apply Subtype.ext
          dsimp only [fromSigma, hessianBhargavaCube]
          simp
        right_inv := fun ⟨f, ⟨A, hs₁, hs₂, hs₃⟩⟩ => by
          have hA : hessianBhargavaCube (A 0 0 0) (A 1 0 0) (A 0 1 1) (A 1 1 1) = A :=
            (bhargavaCube_eq_hessian_of_eq_slices hd hsf f.a_pos f.discr_eq A hs₁ hs₂ hs₃).symm
          refine sigma_subtype_ext ?_ hA
          apply (gaussReducedFormEquivTriple d).injective
          dsimp only [fromSigma]
          rw [(gaussReducedFormEquivTriple d).apply_symm_apply]
          apply Subtype.ext
          change hessianForm (A 0 0 0, A 1 0 0, A 0 1 1, A 1 1 1) = f.toTriple
          rw [← bhargavaSlice₁_hessian, hA, hs₁] }⟩
  have hStep2 :
      Nonempty
        (((f : GaussReducedForm d) ×
          {A : BhargavaCube //
            bhargavaSlice₁ A = f.toTriple ∧
            bhargavaSlice₂ A = f.toTriple ∧
            bhargavaSlice₃ A = f.toTriple}) ≃
        ((f : GaussReducedForm d) ×
          {α₀ : Kˣ //
            FractionalIdeal.mk0 K (gaussFormIdeal hd hsf f) *
              FractionalIdeal.mk0 K (gaussFormIdeal hd hsf f) *
              FractionalIdeal.mk0 K (gaussFormIdeal hd hsf f) =
              toPrincipalIdeal (NumberField.RingOfIntegers K) K α₀})) :=
    ⟨Equiv.sigmaCongrRight fun f =>
      (bhargavaCubeEquivTripleGen hd hsf f.a_pos f.a_pos f.a_pos
          f.discr_eq f.discr_eq f.discr_eq).trans
        (fractionalTripleMulEquivSpan hd (gaussFormIdeal hd hsf f)
          (gaussFormIdeal hd hsf f) (gaussFormIdeal hd hsf f)).symm⟩
  have hStep3 := nonempty_singleUnitEquivRelationData hd
    (oddCyclicDegThreePresentation (K := 1) le_rfl)
    (gaussReducedFormEquivClassGroup hd hsf)
    (gaussClassSection hd hsf)
    (fun f => FractionalIdeal.mk0 K (gaussFormIdeal hd hsf f))
    hσ_apply hP_rel
  rcases hStep1 with ⟨e1⟩
  rcases hStep2 with ⟨e2⟩
  rcases hStep3 with ⟨e3⟩
  exact ⟨e1.trans (e2.trans e3)⟩

/-- Exact bijection between `HessianReducedCubicTuple d` and `RelationGeneratorData` for `H = C₃`
(`oddCyclicDegThreePresentation (K := 1) le_rfl`) over `gaussClassSection hd hsf`. -/
noncomputable def hessianReducedCubicEquivRelationData {d : ℤ} (hd : d < 0) (hsf : Squarefree d) :
    HessianReducedCubicTuple d ≃
      RelationGeneratorData (oddCyclicDegThreePresentation (K := 1) le_rfl) hd
        (gaussClassSection hd hsf) :=
  Classical.choice (nonempty_hessianReducedCubicEquivRelationData hd hsf)
/-- Cardinality identity for `HessianReducedCubicTuple d`: for every negative squarefree
`d ∉ {-1, -3}`, `Nat.card (HessianReducedCubicTuple d) = 2 * imagQuadClassHomCount C₃ d`. -/
theorem card_hessianReducedCubicTuple_eq {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    (hd1 : d ≠ -1) (hd3 : d ≠ -3) :
    Nat.card (HessianReducedCubicTuple d) =
      2 * imagQuadClassHomCount (Multiplicative (ZMod 3)) d := by
  rw [Nat.card_congr (hessianReducedCubicEquivRelationData hd hsf),
    card_relationGeneratorData_eq (oddCyclicDegThreePresentation (K := 1) le_rfl) hd hsf hd1 hd3
      (gaussClassSection hd hsf) (mk_gaussClassSection hd hsf)]
  rfl

/-- Every negative squarefree `d ∉ {-1, -3}` satisfies `7 ≤ imagQuadAbsDiscr d`. -/
theorem seven_le_imagQuadAbsDiscr {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    (hd1 : d ≠ -1) (hd3 : d ≠ -3) :
    7 ≤ imagQuadAbsDiscr d := by
  have h0 : d % 4 ≠ 0 := fun h => by
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
    have h2 : IsUnit (2 : ℤ) := hsf 2 ⟨k, by linarith⟩
    rw [Int.isUnit_iff] at h2
    omega
  have hΔ := imagQuadDiscr_eq_neg_absDiscr hd hsf
  unfold imagQuadDiscr at hΔ
  split_ifs at hΔ with hm <;> omega

/-- For `d ∉ {-1, -3}`, a tuple `t : HessianReducedCubicTuple d` has `p = t.1.1 = 0` if and only if
its Hessian leading coefficient `(hessianForm t.1).1` equals `1` (the trivial ideal class). -/
theorem hessianReducedCubic_p_eq_zero_iff {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    (hd1 : d ≠ -1) (hd3 : d ≠ -3) (t : HessianReducedCubicTuple d) :
    t.1.1 = 0 ↔ (hessianForm t.1).1 = 1 := by
  rcases t with ⟨⟨p, q₁, r₁, s⟩, ht⟩
  dsimp only
  constructor
  · intro hp0
    subst hp0
    have ha_eq : (hessianForm (0, q₁, r₁, s)).1 = q₁ ^ 2 := by
      unfold hessianForm; dsimp; ring
    have ha_pos : 0 < q₁ ^ 2 := by rw [← ha_eq]; exact ht.2.1
    have hq_ne : q₁ ≠ 0 := fun h => by subst h; norm_num at ha_pos
    have hdisc : q₁ ^ 2 * (4 * q₁ * s - 3 * r₁ ^ 2) = imagQuadDiscr d := by
      have h1 := ht.1
      unfold hessianForm at h1
      dsimp only at h1
      linarith
    have hq_abs : q₁.natAbs = 1 := by
      by_contra hne1
      let l : ℕ := q₁.natAbs.minFac
      have hl : Nat.Prime l := Nat.minFac_prime hne1
      have hl_dvd_nat : l ∣ q₁.natAbs := Nat.minFac_dvd q₁.natAbs
      obtain ⟨q', hq'⟩ : (l : ℤ) ∣ q₁ :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hl_dvd_nat) Int.natAbs_dvd_self
      have hl_not_unit : ¬ IsUnit (l : ℤ) := by
        rw [Int.isUnit_iff]
        have := hl.two_le
        omega
      let M : ℤ := q' ^ 2 * (4 * q₁ * s - 3 * r₁ ^ 2)
      have hdisc_l : (l : ℤ) ^ 2 * M = imagQuadDiscr d := by
        dsimp [M]; rw [← hdisc, hq']; ring
      unfold imagQuadDiscr at hdisc_l
      split_ifs at hdisc_l with hd_mod1
      · exact hl_not_unit (hsf (l : ℤ) ⟨M, by linarith⟩)
      · by_cases hl2 : l = 2
        · rw [hl2] at hdisc_l hq'
          norm_num at hdisc_l
          have hd_M : d = M := by linarith
          dsimp [M] at hd_M
          have hq'_even_or_odd : q' % 2 = 0 ∨ q' % 2 = 1 := by omega
          rcases hq'_even_or_odd with hqe | hqo
          · obtain ⟨q'', rfl⟩ := Int.dvd_of_emod_eq_zero hqe
            have h2u : IsUnit (2 : ℤ) := hsf 2 ⟨q'' ^ 2 * (4 * q₁ * s - 3 * r₁ ^ 2), by linarith⟩
            rw [Int.isUnit_iff] at h2u
            omega
          · have hr_eo : r₁ % 2 = 0 ∨ r₁ % 2 = 1 := by omega
            rcases hr_eo with hre | hro
            · obtain ⟨r', rfl⟩ := Int.dvd_of_emod_eq_zero hre
              have h2u : IsUnit (2 : ℤ) := hsf 2 ⟨q' ^ 2 * (q₁ * s - 3 * r' ^ 2), by linarith⟩
              rw [Int.isUnit_iff] at h2u
              omega
            · have hq_decomp : q' = 2 * (q' / 2) + 1 := by omega
              have hr_decomp : r₁ = 2 * (r₁ / 2) + 1 := by omega
              have hq_sq : q' ^ 2 = 4 * ((q' / 2) ^ 2 + (q' / 2)) + 1 := by
                linear_combination (q' + 2 * (q' / 2) + 1) * hq_decomp
              have hr_sq : r₁ ^ 2 = 4 * ((r₁ / 2) ^ 2 + (r₁ / 2)) + 1 := by
                linear_combination (r₁ + 2 * (r₁ / 2) + 1) * hr_decomp
              have hd_four : d = 4 * (2 * q' ^ 3 * s - 3 * q' ^ 2 * ((r₁ / 2) ^ 2 + (r₁ / 2)) +
                  ((q' / 2) ^ 2 + (q' / 2)) - q' ^ 2) + 1 := by
                rw [hd_M, hq']
                norm_num
                linear_combination -3 * q' ^ 2 * hr_sq + hq_sq
              omega
        · have hl_odd : l % 2 = 1 := hl.eq_two_or_odd.resolve_left hl2
          have hlZ_odd : (l : ℤ) = 2 * ((l : ℤ) / 2) + 1 := by omega
          let k : ℤ := ((l : ℤ) / 2) ^ 2 + ((l : ℤ) / 2)
          have hl_sq : (l : ℤ) ^ 2 = 4 * k + 1 := by
            dsimp [k]; linear_combination ((l : ℤ) + 2 * ((l : ℤ) / 2) + 1) * hlZ_odd
          have hM4 : (4 * k + 1) * M = 4 * d := by rw [← hl_sq]; exact hdisc_l
          have hM_eq : M = 4 * (d - k * M) := by linarith
          have hd_div : d = (l : ℤ) * (l : ℤ) * (d - k * M) := by
            have h1 : d = (4 * k + 1) * (d - k * M) := by
              have : 4 * d = 4 * ((4 * k + 1) * (d - k * M)) := by
                linear_combination -hM4 + (4 * k + 1) * hM_eq
              linarith
            have hl2_mul : (l : ℤ) * (l : ℤ) = 4 * k + 1 := by linear_combination hl_sq
            rw [hl2_mul]; exact h1
          exact hl_not_unit (hsf (l : ℤ) ⟨d - k * M, hd_div⟩)
    rw [ha_eq]
    have hq_sq : q₁ ^ 2 = (q₁.natAbs : ℤ) ^ 2 := (Int.natAbs_sq q₁).symm
    rw [hq_sq, hq_abs]
    norm_num
  · intro ha1
    have hsyz := hessian_norm_syzygy (p, q₁, r₁, s)
    dsimp only at hsyz
    have hD_eq : 4 * (hessianForm (p, q₁, r₁, s)).1 * (hessianForm (p, q₁, r₁, s)).2.2 -
        (hessianForm (p, q₁, r₁, s)).2.1 ^ 2 = (imagQuadAbsDiscr d : ℤ) := by
      have hdisc := ht.1
      rw [imagQuadDiscr_eq_neg_absDiscr hd hsf] at hdisc
      linarith
    rw [hD_eq, ha1] at hsyz
    have hD7 : (7 : ℤ) ≤ (imagQuadAbsDiscr d : ℤ) :=
      Nat.cast_le.mpr (seven_le_imagQuadAbsDiscr hd hsf hd1 hd3)
    have hp2_zero : p ^ 2 = 0 := by
      have : 7 * p ^ 2 ≤ p ^ 2 * (imagQuadAbsDiscr d : ℤ) := by nlinarith [sq_nonneg p]
      nlinarith [sq_nonneg (2 * 1 * q₁ - (hessianForm (p, q₁, r₁, s)).2.1 * p), sq_nonneg p]
    exact sq_eq_zero_iff.mp hp2_zero

/-- For negative squarefree `d ∉ {-1, -3}`, there are exactly `2` tuples in
`HessianReducedCubicTuple d` with `p = 0` (the two unit signs `±1` on the trivial class). -/
theorem card_hessianReducedCubic_p_eq_zero {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    (hd1 : d ≠ -1) (hd3 : d ≠ -3) :
    Nat.card {t : HessianReducedCubicTuple d // t.1.1 = 0} = 2 := by
  let f₀ := principalGaussReducedForm hd
  have hf₀_triple : IsGaussReducedTriple d f₀.toTriple := (gaussReducedFormEquivTriple d f₀).2
  let tPos : HessianReducedCubicTuple d :=
    ⟨(0, 1, f₀.b, f₀.b ^ 2 - f₀.c), by
      have hEq : hessianForm (0, 1, f₀.b, f₀.b ^ 2 - f₀.c) = f₀.toTriple := by
        unfold hessianForm GaussReducedForm.toTriple
        have ha1 : f₀.a = 1 := (gaussReducedForm_a_eq_one_iff hd hsf f₀).mpr rfl
        rw [ha1]
        ext <;> dsimp <;> ring
      rwa [hEq]⟩
  let tNeg : HessianReducedCubicTuple d :=
    ⟨(0, -1, -f₀.b, f₀.c - f₀.b ^ 2), by
      have hEq : hessianForm (0, -1, -f₀.b, f₀.c - f₀.b ^ 2) = f₀.toTriple := by
        unfold hessianForm GaussReducedForm.toTriple
        have ha1 : f₀.a = 1 := (gaussReducedForm_a_eq_one_iff hd hsf f₀).mpr rfl
        rw [ha1]
        ext <;> dsimp <;> ring
      rwa [hEq]⟩
  have hev : Bool ≃ {t : HessianReducedCubicTuple d // t.1.1 = 0} :=
    Equiv.ofBijective
      (fun b => if b then ⟨tNeg, rfl⟩ else ⟨tPos, rfl⟩)
      ⟨by
        rintro (_ | _) (_ | _) hEq
        · rfl
        · exfalso
          have hq := congrArg (fun x : {t : HessianReducedCubicTuple d // t.1.1 = 0} =>
            x.1.1.2.1) hEq
          dsimp [tPos, tNeg] at hq
          omega
        · exfalso
          have hq := congrArg (fun x : {t : HessianReducedCubicTuple d // t.1.1 = 0} =>
            x.1.1.2.1) hEq
          dsimp [tPos, tNeg] at hq
          omega
        · rfl,
       by
        rintro ⟨⟨⟨p, q₁, r₁, s⟩, ht⟩, hp0⟩
        dsimp only at hp0
        have ha1 : (hessianForm (p, q₁, r₁, s)).1 = 1 :=
          (hessianReducedCubic_p_eq_zero_iff hd hsf hd1 hd3 ⟨(p, q₁, r₁, s), ht⟩).mp hp0
        subst hp0
        let f : GaussReducedForm d := (gaussReducedFormEquivTriple d).symm
          ⟨hessianForm (0, q₁, r₁, s), ht⟩
        have hf_to : f.toTriple = hessianForm (0, q₁, r₁, s) :=
          congrArg Subtype.val ((gaussReducedFormEquivTriple d).apply_symm_apply _)
        have hfa1 : f.a = 1 := by
          have := congrArg Prod.fst hf_to
          exact this.trans ha1
        have hf_eq : f = f₀ := (gaussReducedForm_a_eq_one_iff hd hsf f).mp hfa1
        rw [hf_eq] at hf_to
        have hq2 : q₁ ^ 2 = 1 := by
          unfold hessianForm at ha1; dsimp at ha1; linarith
        have hqr : q₁ * r₁ = f₀.b := by
          have := congrArg (fun x => x.2.1) hf_to.symm
          unfold hessianForm GaussReducedForm.toTriple at this
          simpa using this
        have hrs : r₁ ^ 2 - q₁ * s = f₀.c := by
          have := congrArg (fun x => x.2.2) hf_to.symm
          unfold hessianForm GaussReducedForm.toTriple at this
          simpa using this
        have hq_pm : q₁ = 1 ∨ q₁ = -1 := by
          have : (q₁ - 1) * (q₁ + 1) = 0 := by linarith
          rcases mul_eq_zero.mp this with h1 | h2
          · left; omega
          · right; omega
        rcases hq_pm with rfl | rfl
        · refine ⟨false, ?_⟩
          apply Subtype.ext; apply Subtype.ext
          dsimp [tPos]
          have hr_eq : r₁ = f₀.b := by linarith
          have hs_eq : s = f₀.b ^ 2 - f₀.c := by rw [hr_eq] at hrs; linarith
          rw [hr_eq, hs_eq]
        · refine ⟨true, ?_⟩
          apply Subtype.ext; apply Subtype.ext
          dsimp [tNeg]
          have hr_eq : r₁ = -f₀.b := by linarith
          have hs_eq : s = f₀.c - f₀.b ^ 2 := by
            have hr2 : r₁ ^ 2 = f₀.b ^ 2 := by rw [hr_eq]; ring
            linarith
          rw [hr_eq, hs_eq]⟩
  rw [← Nat.card_congr hev, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- For `H = Multiplicative (ZMod 3)`, every group homomorphism is either injective or trivial:
`imagQuadClassHomCount (Multiplicative (ZMod 3)) d =
 imagQuadClassSurjCount (Multiplicative (ZMod 3)) d + 1` for every `d < 0`. -/
theorem imagQuadClassHomCount_zmod_three {d : ℤ} (hd : d < 0) :
    imagQuadClassHomCount (Multiplicative (ZMod 3)) d =
      imagQuadClassSurjCount (Multiplicative (ZMod 3)) d + 1 := by
  rw [imagQuadClassSurjCount_eq_injCount]
  unfold imagQuadClassHomCount imagQuadClassInjCount
  rw [dite_eq_left hd, dite_eq_left hd]
  dsimp only
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  let C := ClassGroup (NumberField.RingOfIntegers (ImagQuadField d))
  let H := Multiplicative (ZMod 3)
  let g : H := Multiplicative.ofAdd (1 : ZMod 3)
  have hnot_inj_iff : ∀ φ : H →* C, ¬ Function.Injective φ ↔ φ = 1 := by
    intro φ
    constructor
    · intro hni
      have hφg : φ g = 1 := by
        by_contra hne1
        apply hni
        intro x y hxy
        have hdiff : φ (x * y⁻¹) = 1 := by rw [map_mul, map_inv, hxy, mul_inv_cancel]
        obtain ⟨a, ha⟩ : ∃ a : ZMod 3, x * y⁻¹ = Multiplicative.ofAdd a :=
          ⟨Multiplicative.toAdd (x * y⁻¹), (ofAdd_toAdd (x * y⁻¹)).symm⟩
        rw [ha] at hdiff
        fin_cases a
        · change x * y⁻¹ = 1 at ha
          exact mul_inv_eq_one.mp ha
        · exact (hne1 hdiff).elim
        · have hg2 : g = Multiplicative.ofAdd (2 : ZMod 3) * Multiplicative.ofAdd (2 : ZMod 3) := by
            dsimp [g]
            rw [← ofAdd_add]
            decide
          change φ (Multiplicative.ofAdd (2 : ZMod 3)) = 1 at hdiff
          have h1 : φ g = 1 := by rw [hg2, map_mul, hdiff, one_mul]
          exact (hne1 h1).elim
      refine MonoidHom.ext fun x => ?_
      obtain ⟨a, ha⟩ : ∃ a : ZMod 3, x = Multiplicative.ofAdd a :=
        ⟨Multiplicative.toAdd x, (ofAdd_toAdd x).symm⟩
      rw [ha]
      fin_cases a
      · change φ 1 = 1
        exact map_one φ
      · change φ g = 1
        exact hφg
      · have h2 : Multiplicative.ofAdd (2 : ZMod 3) = g * g := by
          dsimp [g]; rw [← ofAdd_add]; decide
        change φ (Multiplicative.ofAdd 2) = 1
        rw [h2, map_mul, hφg, one_mul]
    · rintro rfl hinj
      have h01 : (1 : H) = g := hinj (by simp)
      have hadd : (0 : ZMod 3) = 1 := congrArg Multiplicative.toAdd h01
      exact absurd hadd (by decide)
  have _ : Finite (H →* C) :=
    Finite.of_injective (fun (φ : H →* C) => (φ : H → C)) DFunLike.coe_injective
  have hcard_not : Nat.card {φ : H →* C // ¬ Function.Injective φ} = 1 :=
    Nat.card_eq_one_iff_exists.mpr
      ⟨⟨1, (hnot_inj_iff 1).mpr rfl⟩,
        fun ⟨φ, hφ⟩ => Subtype.ext ((hnot_inj_iff φ).mp hφ)⟩
  have hsum_card : Nat.card (H →* C) =
      Nat.card {φ : H →* C // Function.Injective φ} +
        Nat.card {φ : H →* C // ¬ Function.Injective φ} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun φ : H →* C => Function.Injective φ)).symm
  rw [hcard_not] at hsum_card
  exact hsum_card

/-- Exact Davenport–Heilbronn `C₃`-surjection parametrization: for every negative squarefree
`d ∉ {-1, -3}`, `PosHessianReducedCubicTuple d` (`p > 0` integer quadruples with Gauss-reduced
Hessian of discriminant `imagQuadDiscr d`) has exact cardinality
`imagQuadClassSurjCount (Multiplicative (ZMod 3)) d`. -/
theorem card_posHessianReducedCubicTuple_eq_surjCount {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    (hd1 : d ≠ -1) (hd3 : d ≠ -3) :
    Nat.card (PosHessianReducedCubicTuple d) =
      imagQuadClassSurjCount (Multiplicative (ZMod 3)) d := by
  have htotal := card_hessianReducedCubicTuple_eq hd hsf hd1 hd3
  rw [imagQuadClassHomCount_zmod_three hd] at htotal
  have hpos_total : 0 < Nat.card (HessianReducedCubicTuple d) := by omega
  have hfin_total : Finite (HessianReducedCubicTuple d) :=
    Nat.finite_of_card_ne_zero hpos_total.ne'
  have _ : Finite {t : HessianReducedCubicTuple d // t.1.1 = 0} :=
    @Subtype.finite _ hfin_total _
  have _ : Finite (PosHessianReducedCubicTuple d) :=
    @Finite.of_injective _ (HessianReducedCubicTuple d) hfin_total
      (fun t : PosHessianReducedCubicTuple d => (⟨t.1, t.2.2⟩ : HessianReducedCubicTuple d))
      (fun _ _ h => Subtype.ext (congrArg (fun x : HessianReducedCubicTuple d => x.1) h))
  let eSplit :
      HessianReducedCubicTuple d ≃
        {t : HessianReducedCubicTuple d // t.1.1 = 0} ⊕
        (PosHessianReducedCubicTuple d ⊕ PosHessianReducedCubicTuple d) :=
    { toFun := fun t =>
        if hp0 : t.1.1 = 0 then Sum.inl ⟨t, hp0⟩
        else if hpos : 0 < t.1.1 then Sum.inr (Sum.inl ⟨t.1, hpos, t.2⟩)
        else Sum.inr (Sum.inr ⟨(-t.1.1, -t.1.2.1, -t.1.2.2.1, -t.1.2.2.2),
          by omega, by rw [hessianForm_neg]; exact t.2⟩)
      invFun := fun s =>
        match s with
        | Sum.inl t => t.1
        | Sum.inr (Sum.inl t) => ⟨t.1, t.2.2⟩
        | Sum.inr (Sum.inr t) =>
            ⟨(-t.1.1, -t.1.2.1, -t.1.2.2.1, -t.1.2.2.2),
              by rw [hessianForm_neg]; exact t.2.2⟩
      left_inv := fun ⟨⟨p, q₁, r₁, s⟩, ht⟩ => by
        by_cases hp0 : p = 0
        · simp only [hp0, ↓reduceDIte]
          apply Subtype.ext; rfl
        · by_cases hpos : 0 < p
          · simp only [hp0, hpos, ↓reduceDIte]
            apply Subtype.ext; rfl
          · simp only [hp0, hpos, ↓reduceDIte]
            apply Subtype.ext
            simp
      right_inv := fun s => by
        rcases s with ⟨t, hp0⟩ | (⟨⟨p, q₁, r₁, s⟩, hp, ht⟩ | ⟨⟨p, q₁, r₁, s⟩, hp, ht⟩)
        · simp only [hp0, ↓reduceDIte]
        · have hp0 : p ≠ 0 := by omega
          simp only [hp0, hp, ↓reduceDIte]
        · have hneg0 : -p ≠ 0 := by omega
          have hnneg : ¬ (0 < -p) := by omega
          simp only [hneg0, hnneg, ↓reduceDIte]
          congr 1; congr 1
          apply Subtype.ext
          simp }
  have hsum : Nat.card (HessianReducedCubicTuple d) =
      Nat.card {t : HessianReducedCubicTuple d // t.1.1 = 0} +
        (Nat.card (PosHessianReducedCubicTuple d) + Nat.card (PosHessianReducedCubicTuple d)) := by
    rw [Nat.card_congr eSplit, Nat.card_sum, Nat.card_sum]
  rw [card_hessianReducedCubic_p_eq_zero hd hsf hd1 hd3] at hsum
  omega
/-! ### Section 4: Linked `2 × 2 × 2` Bhargava cubes for `H = C₅` and all odd cyclic groups -/

theorem prod_fin_two_spikes' {K : ℕ} {C : Type*} [CommGroup C] (x : Fin K → C)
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

theorem prod_fin_three_spikes' {K : ℕ} {C : Type*} [CommGroup C] (x : Fin K → C)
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

/-- Target slice triples `(s₁, s₂, s₃)` for the `j`-th Bhargava cube in Pagano's degree-`3`
presentation `oddCyclicDegThreePresentation hK` of `Multiplicative (ZMod (2 * K + 1))`. -/
def oddCyclicRowTargetSlices {d : ℤ} {K : ℕ} (hK : 1 ≤ K)
    (f : Fin K → GaussReducedForm d) (j : Fin K) :
    (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) :=
  if h2 : 2 ≤ K then
    if j.1 = 0 then
      ((f ⟨0, hK⟩).toTriple, (f ⟨0, hK⟩).toTriple, (f ⟨1, h2⟩).conjTriple)
    else if hj : j.1 + 1 < K then
      ((f ⟨0, hK⟩).toTriple, (f j).toTriple, (f ⟨j.1 + 1, hj⟩).conjTriple)
    else
      ((f ⟨0, hK⟩).toTriple, (f ⟨K - 1, by omega⟩).toTriple, (f ⟨K - 1, by omega⟩).toTriple)
  else
    ((f ⟨0, hK⟩).toTriple, (f ⟨0, hK⟩).toTriple, (f ⟨0, hK⟩).toTriple)

/-- `K` linked `2 × 2 × 2` integer Bhargava cubes over `GaussReducedForm d` parameterizing
`RelationGeneratorData` for `Multiplicative (ZMod (2 * K + 1))` (`K ≥ 1`). -/
def OddCyclicLinkedBhargavaCubes (d : ℤ) {K : ℕ} (hK : 1 ≤ K) : Type :=
  (f : Fin K → GaussReducedForm d) ×
    (∀ j : Fin K,
      let S := oddCyclicRowTargetSlices hK f j
      {A : BhargavaCube //
        bhargavaSlice₁ A = S.1 ∧
        bhargavaSlice₂ A = S.2.1 ∧
        bhargavaSlice₃ A = S.2.2})

private theorem nonempty_oddCyclicRowCubeEquivUnit {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    {K : ℕ} (hK : 1 ≤ K) (f : Fin K → GaussReducedForm d) (j : Fin K) :
    letI := imagQuadField_fact hd
    letI := imagQuadField_numberField hd
    let S := oddCyclicRowTargetSlices hK f j
    Nonempty
      ({A : BhargavaCube //
        bhargavaSlice₁ A = S.1 ∧ bhargavaSlice₂ A = S.2.1 ∧ bhargavaSlice₃ A = S.2.2} ≃
      {α : (ImagQuadField d)ˣ //
        ∏ i : Fin K,
            (FractionalIdeal.mk0 (ImagQuadField d) (gaussFormIdeal hd hsf (f i))) ^
              (oddCyclicDegThreeRel hK j i) =
          toPrincipalIdeal (NumberField.RingOfIntegers (ImagQuadField d)) (ImagQuadField d) α}) := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  let F := ImagQuadField d
  let mkF := fun i : Fin K => FractionalIdeal.mk0 F (gaussFormIdeal hd hsf (f i))
  have hconj_disc : ∀ g : GaussReducedForm d, (-g.b) ^ 2 - 4 * g.a * g.c = imagQuadDiscr d :=
    fun g => by linear_combination g.discr_eq
  by_cases h2 : 2 ≤ K
  · by_cases hj0 : j.1 = 0
    · have hS : oddCyclicRowTargetSlices hK f j =
          ((f ⟨0, hK⟩).toTriple, (f ⟨0, hK⟩).toTriple, (f ⟨1, h2⟩).conjTriple) := by
        unfold oddCyclicRowTargetSlices; simp [h2, hj0]
      have hprod : (∏ i : Fin K, (mkF i) ^ (oddCyclicDegThreeRel hK j i)) =
          mkF ⟨0, hK⟩ * mkF ⟨0, hK⟩ * (mkF ⟨1, h2⟩)⁻¹ := by
        unfold oddCyclicDegThreeRel
        simp only [h2, ↓reduceDIte, hj0, ↓reduceIte]
        have h01 : (⟨0, hK⟩ : Fin K) ≠ ⟨1, h2⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [prod_fin_two_spikes' mkF h01 2 (-1), zpow_two_eq_mul, zpow_neg_one]
      dsimp only
      rw [hS, hprod]
      exact ⟨(bhargavaCubeEquivTripleGen hd hsf (f ⟨0, hK⟩).a_pos (f ⟨0, hK⟩).a_pos (f ⟨1, h2⟩).a_pos
        (f ⟨0, hK⟩).discr_eq (f ⟨0, hK⟩).discr_eq (hconj_disc (f ⟨1, h2⟩))).trans
        (fractionalTwoMulInvEquivSpan hd hsf (gaussFormIdeal hd hsf (f ⟨0, hK⟩))
          (gaussFormIdeal hd hsf (f ⟨0, hK⟩)) (f ⟨1, h2⟩)).symm⟩
    · by_cases hj : j.1 + 1 < K
      · have hS : oddCyclicRowTargetSlices hK f j =
            ((f ⟨0, hK⟩).toTriple, (f j).toTriple, (f ⟨j.1 + 1, hj⟩).conjTriple) := by
          unfold oddCyclicRowTargetSlices; simp [h2, hj0, hj]
        have hprod : (∏ i : Fin K, (mkF i) ^ (oddCyclicDegThreeRel hK j i)) =
            mkF ⟨0, hK⟩ * mkF j * (mkF ⟨j.1 + 1, hj⟩)⁻¹ := by
          unfold oddCyclicDegThreeRel
          simp only [h2, ↓reduceDIte, hj0, ↓reduceIte, hj]
          have h0j : (⟨0, hK⟩ : Fin K) ≠ j := fun h => hj0 (congrArg Fin.val h).symm
          have h0j1 : (⟨0, hK⟩ : Fin K) ≠ ⟨j.1 + 1, hj⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hjj1 : j ≠ ⟨j.1 + 1, hj⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [prod_fin_three_spikes' mkF h0j h0j1 hjj1 1 1 (-1), zpow_one, zpow_one, zpow_neg_one]
        dsimp only
        rw [hS, hprod]
        exact ⟨(bhargavaCubeEquivTripleGen hd hsf (f ⟨0, hK⟩).a_pos (f j).a_pos
          (f ⟨j.1 + 1, hj⟩).a_pos (f ⟨0, hK⟩).discr_eq (f j).discr_eq
          (hconj_disc (f ⟨j.1 + 1, hj⟩))).trans
          (fractionalTwoMulInvEquivSpan hd hsf (gaussFormIdeal hd hsf (f ⟨0, hK⟩))
            (gaussFormIdeal hd hsf (f j)) (f ⟨j.1 + 1, hj⟩)).symm⟩
      · have hS : oddCyclicRowTargetSlices hK f j =
            ((f ⟨0, hK⟩).toTriple, (f ⟨K - 1, by omega⟩).toTriple,
             (f ⟨K - 1, by omega⟩).toTriple) := by
          unfold oddCyclicRowTargetSlices; simp [h2, hj0, hj]
        have hprod : (∏ i : Fin K, (mkF i) ^ (oddCyclicDegThreeRel hK j i)) =
            mkF ⟨0, hK⟩ * mkF ⟨K - 1, by omega⟩ * mkF ⟨K - 1, by omega⟩ := by
          unfold oddCyclicDegThreeRel
          simp only [h2, ↓reduceDIte, hj0, ↓reduceIte, hj]
          have h0last : (⟨0, hK⟩ : Fin K) ≠ ⟨K - 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [prod_fin_two_spikes' mkF h0last 1 2, zpow_one, zpow_two_eq_mul, mul_assoc]
        dsimp only
        rw [hS, hprod]
        exact ⟨(bhargavaCubeEquivTripleGen hd hsf (f ⟨0, hK⟩).a_pos (f ⟨K - 1, by omega⟩).a_pos
          (f ⟨K - 1, by omega⟩).a_pos (f ⟨0, hK⟩).discr_eq (f ⟨K - 1, by omega⟩).discr_eq
          (f ⟨K - 1, by omega⟩).discr_eq).trans
          (fractionalTripleMulEquivSpan hd (gaussFormIdeal hd hsf (f ⟨0, hK⟩))
            (gaussFormIdeal hd hsf (f ⟨K - 1, by omega⟩))
            (gaussFormIdeal hd hsf (f ⟨K - 1, by omega⟩))).symm⟩
  · have hK1 : K = 1 := by omega
    subst hK1
    have hS : oddCyclicRowTargetSlices hK f j =
        ((f ⟨0, hK⟩).toTriple, (f ⟨0, hK⟩).toTriple, (f ⟨0, hK⟩).toTriple) := by
      unfold oddCyclicRowTargetSlices; simp [h2]
    have hprod : (∏ i : Fin 1, (mkF i) ^ (oddCyclicDegThreeRel hK j i)) =
        mkF ⟨0, hK⟩ * mkF ⟨0, hK⟩ * mkF ⟨0, hK⟩ := by
      unfold oddCyclicDegThreeRel
      simp only [h2, ↓reduceDIte, Fin.prod_univ_one]
      exact zpow_three_eq_mul (mkF 0)
    dsimp only
    rw [hS, hprod]
    exact ⟨(bhargavaCubeEquivTripleGen hd hsf (f ⟨0, hK⟩).a_pos (f ⟨0, hK⟩).a_pos (f ⟨0, hK⟩).a_pos
      (f ⟨0, hK⟩).discr_eq (f ⟨0, hK⟩).discr_eq (f ⟨0, hK⟩).discr_eq).trans
      (fractionalTripleMulEquivSpan hd (gaussFormIdeal hd hsf (f ⟨0, hK⟩))
        (gaussFormIdeal hd hsf (f ⟨0, hK⟩)) (gaussFormIdeal hd hsf (f ⟨0, hK⟩))).symm⟩

theorem nonempty_oddCyclicLinkedBhargavaEquiv {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    {K : ℕ} (hK : 1 ≤ K) :
    Nonempty
      (OddCyclicLinkedBhargavaCubes d hK ≃
        RelationGeneratorData (oddCyclicDegThreePresentation hK) hd (gaussClassSection hd hsf)) := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  have hσ_apply : ∀ g : GaussReducedForm d,
      gaussClassSection hd hsf (gaussReducedFormEquivClassGroup hd hsf g) =
        FractionalIdeal.mk0 (ImagQuadField d) (gaussFormIdeal hd hsf g) := by
    intro g
    unfold gaussClassSection
    rw [(gaussReducedFormEquivClassGroup hd hsf).symm_apply_apply]
  have hStep1 :
      Nonempty
        (OddCyclicLinkedBhargavaCubes d hK ≃
          (f : Fin K → GaussReducedForm d) ×
            (∀ j : Fin K,
              {α : (ImagQuadField d)ˣ //
                ∏ i : Fin K,
                    (FractionalIdeal.mk0 (ImagQuadField d) (gaussFormIdeal hd hsf (f i))) ^
                      (oddCyclicDegThreeRel hK j i) =
                  toPrincipalIdeal (NumberField.RingOfIntegers (ImagQuadField d))
                    (ImagQuadField d) α})) :=
    ⟨Equiv.sigmaCongrRight fun f =>
      Equiv.piCongrRight fun j =>
        Classical.choice (nonempty_oddCyclicRowCubeEquivUnit hd hsf hK f j)⟩
  have hStep2 := nonempty_piUnitEquivRelationData hd
    (oddCyclicDegThreePresentation hK)
    (gaussReducedFormEquivClassGroup hd hsf)
    (gaussClassSection hd hsf)
    (fun g => FractionalIdeal.mk0 (ImagQuadField d) (gaussFormIdeal hd hsf g))
    hσ_apply
    (oddCyclicDegThreeRel hK)
    rfl
  rcases hStep1 with ⟨e1⟩
  rcases hStep2 with ⟨e2⟩
  exact ⟨e1.trans e2⟩

/-- Exact bijection between `OddCyclicLinkedBhargavaCubes d hK` (`K` linked `2 × 2 × 2` integer
Bhargava cubes over `GaussReducedForm d`) and `RelationGeneratorData` for
`Multiplicative (ZMod (2 * K + 1))` (`K ≥ 1`). -/
noncomputable def oddCyclicLinkedBhargavaEquiv {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    {K : ℕ} (hK : 1 ≤ K) :
    OddCyclicLinkedBhargavaCubes d hK ≃
      RelationGeneratorData (oddCyclicDegThreePresentation hK) hd (gaussClassSection hd hsf) :=
  Classical.choice (nonempty_oddCyclicLinkedBhargavaEquiv hd hsf hK)

/-- Cardinality of `OddCyclicLinkedBhargavaCubes d hK`: for every `K ≥ 1` and every negative
squarefree `d ∉ {-1, -3}`,
`Nat.card (OddCyclicLinkedBhargavaCubes d hK) = 2 ^ K * imagQuadClassHomCount C_{2K+1} d`. -/
theorem card_oddCyclicLinkedBhargavaCubes_eq {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    (hd1 : d ≠ -1) (hd3 : d ≠ -3) {K : ℕ} (hK : 1 ≤ K) :
    Nat.card (OddCyclicLinkedBhargavaCubes d hK) =
      2 ^ K * imagQuadClassHomCount (Multiplicative (ZMod (2 * K + 1))) d := by
  rw [Nat.card_congr (oddCyclicLinkedBhargavaEquiv hd hsf hK),
    card_relationGeneratorData_eq (oddCyclicDegThreePresentation hK) hd hsf hd1 hd3
      (gaussClassSection hd hsf) (mk_gaussClassSection hd hsf)]

/-- Linked Bhargava-cube pairs for `H = C₅` (`K = 2`): pairs of integer `2 × 2 × 2` Bhargava cubes
`(A₀, A₁)` linked over two Gauss reduced forms `(f₀, f₁)` by `I(f₀)^2 * Ī(f₁) = (β₀)` and
`I(f₀) * I(f₁)^2 = (β₁)`. -/
abbrev QuinticLinkedBhargavaCubes (d : ℤ) : Type :=
  OddCyclicLinkedBhargavaCubes d (K := 2) (by decide)

/-- For every negative squarefree `d ∉ {-1, -3}`,
`Nat.card (QuinticLinkedBhargavaCubes d) = 4 * imagQuadClassHomCount (Multiplicative (ZMod 5)) d`. -/
theorem card_quinticLinkedBhargavaCubes_eq {d : ℤ} (hd : d < 0) (hsf : Squarefree d)
    (hd1 : d ≠ -1) (hd3 : d ≠ -3) :
    Nat.card (QuinticLinkedBhargavaCubes d) =
      4 * imagQuadClassHomCount (Multiplicative (ZMod 5)) d :=
  card_oddCyclicLinkedBhargavaCubes_eq hd hsf hd1 hd3 (K := 2) (by decide)

end TruthMines.CohenLenstraImaginaryQuadratic
