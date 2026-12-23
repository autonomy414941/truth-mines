module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactCentralFourierFusion
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.CharacterExpansion
public import TruthMines.Core.MeasureTheory.GaugeTheory.LocalWilson.Separation

/-!
# The SU(2) spin characters in the actual compact unitary dual

The spin label is twice the physical spin. The class parameter is the real
half trace of the defining representation, including both endpoints.
See [Woit, *Quantum Theory, Groups and Representations*, Chapter 8]
(https://www.math.columbia.edu/~woit/QMbook/qmbook-latest.pdf).
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel

open _root_.MeasureTheory CompactGraph CompactHarmonic
open scoped BigOperators Matrix

private abbrev Dual := IrrepClass (SUN 2)
private abbrev CF := C(SUN 2, ℂ)

/-- Unnormalized character in the inverse-argument compact Fourier convention. -/
private def inverseChar (a : Dual) : CF :=
  (a.dimension : ℂ) • normalizedCharacter a

private theorem inverseChar_apply (a : Dual) (g : SUN 2) :
    inverseChar a g = (asRepresentation a.representative.matrices).character g⁻¹ := by
  change (a.dimension : ℂ) * normalizedCharacter a g = _
  rw [normalizedCharacter_apply]
  have hd : (a.dimension : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero _ :
    a.representative.dimensionMinusOne + 1 ≠ 0)
  field_simp

private theorem inverseChar_one (a : Dual) : inverseChar a 1 = a.dimension := by
  change (a.dimension : ℂ) * normalizedCharacter a 1 = _
  rw [normalizedCharacter_at_one, mul_one]

private theorem inverseChar_of_model (A : IrrepModel (SUN 2)) (g : SUN 2) :
    inverseChar (Quotient.mk _ A) g = (asRepresentation A.matrices).character g⁻¹ := by
  let a : Dual := Quotient.mk _ A
  obtain ⟨e⟩ : Nonempty (Representation.Equiv
      (asRepresentation a.representative.matrices) (asRepresentation A.matrices)) :=
    Quotient.exact (Quotient.out_eq a)
  rw [inverseChar_apply, Representation.char_iso e]

private def spin (m : ℕ) : CF :=
  ⟨fun g => (spinCharacter m g : ℂ), Complex.continuous_ofReal.comp
    ((Polynomial.Chebyshev.U ℝ (m : ℤ)).continuous.comp continuous_halfTrace)⟩

private theorem spin_id (m : ℕ) : spin m 1 = (m+1 : ℕ) := by
  have h : halfTrace (1 : SUN 2) = 1 := by
    norm_num [halfTrace, Matrix.trace, Fin.sum_univ_two]
  change (((Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (halfTrace 1) : ℝ) : ℂ) = _
  rw [h, Polynomial.Chebyshev.U_eval_one]
  push_cast
  rfl

private theorem spin_inv (m : ℕ) (g : SUN 2) : spin m g⁻¹ = spin m g := by
  change (((Polynomial.Chebyshev.U ℝ (m : ℤ)).eval ((g⁻¹).1.trace.re / 2) : ℝ) : ℂ) = _
  rw [re_trace_sun_inv]; rfl

private theorem spin_trivial : spin 0 = inverseChar (trivialIrrep (G := SUN 2)) := by
  apply ContinuousMap.ext
  intro g
  rw [trivialIrrep, inverseChar_of_model]
  change (spinCharacter 0 g : ℂ) =
    (asRepresentation (trivialIrrepModel (G := SUN 2)).matrices).character g⁻¹
  rw [spinCharacter_zero]
  change _ = LinearMap.trace ℂ (Fin 1 → ℂ) (asRepresentation (1 : (SUN 2) →* _) g⁻¹)
  have h : asRepresentation (1 : SUN 2 →* Matrix.unitaryGroup (Fin 1) ℂ) g⁻¹ = 1 := by
    change Matrix.UnitaryGroup.toLin' ((1 : SUN 2 →* Matrix.unitaryGroup (Fin 1) ℂ) g⁻¹) = 1
    rw [MonoidHom.one_apply, Matrix.UnitaryGroup.toLin'_one]; rfl
  simp [h, LinearMap.trace_one]

private theorem spin_fundamental :
    spin 1 = inverseChar (Quotient.mk _ (sunFundamentalIrrepModel 2)) := by
  apply ContinuousMap.ext
  intro g
  rw [inverseChar_of_model]
  change (spinCharacter 1 g : ℂ) = LinearMap.trace ℂ (Fin 2 → ℂ)
    ((sunUnitaryInclusion 2 g⁻¹).1.toLin')
  rw [spinCharacter_one]
  rw [Matrix.trace_toLin'_eq]
  change ((g.1.trace.re : ℝ) : ℂ) = (g⁻¹).1.trace
  rw [← re_trace_sun_inv g]
  have hg := (su2_entries_conj g⁻¹).1
  apply Complex.ext <;> simp [Matrix.trace, Fin.sum_univ_two, hg]

private theorem spin_rec (m : ℕ) : spin (m+2) = spin 1 * spin (m+1) - spin m := by
  apply ContinuousMap.ext
  intro g
  change (spinCharacter (m + 2) g : ℂ) =
    (spinCharacter 1 g : ℂ) * (spinCharacter (m + 1) g : ℂ) - (spinCharacter m g : ℂ)
  norm_cast
  simp only [spinCharacter, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    Polynomial.Chebyshev.U_add_two, Polynomial.Chebyshev.U_one,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]


private def virtual : Submodule ℤ CF := Submodule.span ℤ (Set.range inverseChar)

private theorem inverseChar_mem (a : Dual) : inverseChar a ∈ virtual :=
  Submodule.subset_span ⟨a, rfl⟩

private theorem inverseChar_mul_mem (a b : Dual) : inverseChar a * inverseChar b ∈ virtual := by
  classical
  let μ := sunHaar 2
  let S := (fusionWeights_finiteSupport μ a b).toFinset
  have hs : normalizedCharacter a * normalizedCharacter b =
      ∑ c ∈ S, fusionWeights μ a b c • normalizedCharacter c := by
    rw [← normalizedCharacterSynthesis_fusionBasis μ a b]
    unfold normalizedCharacterSynthesis
    apply tsum_eq_sum
    intro c hc
    have hz : fusionWeights μ a b c = 0 := by
      simpa [S, Function.mem_support] using hc
    change fusionWeights μ a b c • normalizedCharacter c = 0
    simp [hz]
  have he : inverseChar a * inverseChar b =
      ∑ c ∈ S, (fusionMultiplicity a b c : ℤ) • inverseChar c := by
    apply ContinuousMap.ext
    intro g
    have hh := DFunLike.congr_fun hs g
    simp only [ContinuousMap.mul_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      smul_eq_mul] at hh
    change ((a.dimension : ℂ) * normalizedCharacter a g) *
      ((b.dimension : ℂ) * normalizedCharacter b g) = _
    calc
      _ = ((a.dimension : ℂ) * (b.dimension : ℂ)) *
        (normalizedCharacter a g * normalizedCharacter b g) := by ring
      _ = _ := by
        rw [hh, Finset.mul_sum, ContinuousMap.sum_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [fusionWeights_eq_multiplicity]
        change _ = (fusionMultiplicity a b c : ℤ) •
          ((c.dimension : ℂ) * normalizedCharacter c g)
        rw [zsmul_eq_mul]
        push_cast
        have ha : (a.dimension : ℂ) ≠ 0 := by exact_mod_cast
          (Nat.succ_ne_zero _ : a.representative.dimensionMinusOne + 1 ≠ 0)
        have hb : (b.dimension : ℂ) ≠ 0 := by exact_mod_cast
          (Nat.succ_ne_zero _ : b.representative.dimensionMinusOne + 1 ≠ 0)
        field_simp
  rw [he]
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (inverseChar_mem c)

private theorem spin_mem (m : ℕ) : spin m ∈ virtual := by
  have mul_mem (x : CF) (hx : x ∈ virtual) : spin 1 * x ∈ virtual := by
    refine Submodule.span_induction (p := fun y _ => spin 1 * y ∈ virtual) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨b,rfl⟩
      rw [spin_fundamental]
      exact inverseChar_mul_mem _ b
    · simp
    · intro y z _ _ hy hz
      rw [mul_add]
      exact virtual.add_mem hy hz
    · intro n y _ hy
      rw [mul_smul_comm]
      exact virtual.smul_mem n hy
  induction m using Nat.twoStepInduction with
  | zero => rw [spin_trivial]; exact inverseChar_mem _
  | one => rw [spin_fundamental]; exact inverseChar_mem _
  | more m hm hm' =>
    rw [spin_rec]
    exact virtual.sub_mem (mul_mem _ hm') hm


private theorem inverseChar_conjTrace (a : Dual) (g : SUN 2) :
    inverseChar a g = star (a.representative.matrices g).1.trace := by
  rw [inverseChar_apply]
  change LinearMap.trace ℂ _ (a.representative.matrices g⁻¹).1.toLin' = _
  rw [Matrix.trace_toLin'_eq, map_inv]
  change ((a.representative.matrices g).1ᴴ).trace = _
  rw [Matrix.trace_conjTranspose]

private abbrev J := ContinuousMap.toLp 2 (sunHaar 2) ℂ (E := ℂ)

private theorem irrep_orthonormal : Orthonormal ℂ (fun a : Dual => J (inverseChar a)) := by
  classical
  rw [orthonormal_iff_ite]
  intro a b
  rw [ContinuousMap.inner_toLp]
  change (∫ g : SUN 2, inverseChar b g * star (inverseChar a g) ∂sunHaar 2) = _
  let E (c : Dual) (i : Fin c.dimension) := fun g : SUN 2 => (c.representative.matrices g).1 i i
  have hc (c : Dual) (i : Fin c.dimension) : Continuous (E c i) :=
    (continuous_subtype_val.matrix_elem i i).comp c.representative.continuous_matrices
  have hi (i : Fin b.dimension) (j : Fin a.dimension) :
      Integrable (fun g => star (E b i g) * E a j g) (sunHaar 2) :=
    ((hc b i).star.mul (hc a j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (g : SUN 2) : inverseChar b g * star (inverseChar a g) =
      ∑ i : Fin b.dimension, ∑ j : Fin a.dimension, star (E b i g) * E a j g := by
    simp only [inverseChar_conjTrace, star_star, Matrix.trace, Matrix.diag, star_sum]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  simp_rw [he]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp_rw [integral_finsetSum _ fun j _ => hi _ j]
  simp only [E] at *
  simp_rw [mul_comm (star _) _]
  let := a.representative.irreducible_matrices
  rcases eq_or_ne a b with rfl | h
  · simp_rw [schurCoefficients_self (sunHaar 2) a.representative.matrices
      a.representative.continuous_matrices]
    have hd : (a.dimension : ℂ) ≠ 0 := by exact_mod_cast
      (Nat.succ_ne_zero _ : a.representative.dimensionMinusOne + 1 ≠ 0)
    simp [← Finset.sum_div]
    exact mul_inv_cancel₀ (by simpa [IrrepClass.dimension] using hd)
  · let := b.representative.irreducible_matrices
    let := inequivalent_representatives h.symm
    simp_rw [schurCoefficients_of_inequivalent (sunHaar 2) b.representative.matrices
      a.representative.matrices b.representative.continuous_matrices
      a.representative.continuous_matrices]
    simp [h]

private theorem spin_self (m : ℕ) :
    inner ℂ (J (spin m)) (J (spin m)) = 1 := by
  rw [ContinuousMap.inner_toLp]
  change (∫ g : SUN 2, (spinCharacter m g : ℂ) *
    star (spinCharacter m g : ℂ) ∂sunHaar 2) = 1
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    integral_complex_ofReal, integral_spinCharacter_mul]
  norm_num

private theorem single_of_one {ι : Type*} (k : ι →₀ ℤ)
    (h : (∑ i ∈ k.support, (k i)^2) = 1) :
    ∃ i, k = Finsupp.single i 1 ∨ k = Finsupp.single i (-1) := by
  classical
  have hn : k.support.Nonempty := by
    by_contra hh
    rw [Finset.not_nonempty_iff_eq_empty.mp hh] at h
    norm_num at h
  obtain ⟨a,ha⟩ := hn
  have ha' : k a ≠ 0 := Finsupp.mem_support_iff.mp ha
  have hp : 0 < (k a)^2 := sq_pos_of_ne_zero ha'
  have hrest := Finset.sum_erase_add _ (fun j => (k j)^2) ha
  rw [h] at hrest
  have hnn : 0 ≤ ∑ i ∈ k.support.erase a, (k i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hz : (∑ i ∈ k.support.erase a, (k i)^2) = 0 := by omega
  have hsingle : k = Finsupp.single a (k a) := by
    ext i
    by_cases hi : i = a
    · simp [hi]
    · rw [Finsupp.single_eq_of_ne hi]
      by_contra hne
      have hi' := Finset.mem_erase.mpr ⟨hi,Finsupp.mem_support_iff.mpr hne⟩
      have hle := Finset.single_le_sum (f := fun i => (k i)^2) (fun i _ => sq_nonneg _) hi'
      rw [hz] at hle
      exact (not_lt_of_ge hle) (sq_pos_of_ne_zero hne)
  have hab : (k a - 1) * (k a + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hab with h1|h2
  · exact ⟨a, Or.inl (hsingle.trans (by rw [show k a = 1 by omega]))⟩
  · exact ⟨a, Or.inr (hsingle.trans (by rw [show k a = -1 by omega]))⟩

private theorem spin_exists (m : ℕ) : ∃ a : Dual, spin m = inverseChar a := by
  classical
  obtain ⟨k,hk⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (spin_mem m)
  have hkJ : J (spin m) = ∑ a ∈ k.support, (k a : ℂ) • J (inverseChar a) := by
    rw [← hk]
    simp [Finsupp.sum, ← Int.cast_smul_eq_zsmul ℂ]
  have hnorm := spin_self m
  rw [hkJ, irrep_orthonormal.inner_sum] at hnorm
  have hs : (∑ a ∈ k.support, (k a)^2) = 1 := by
    have he : (∑ a ∈ k.support, (k a : ℂ)^2) = 1 := by simpa [pow_two] using hnorm
    exact_mod_cast he
  obtain ⟨a,ha|ha⟩ := single_of_one k hs
  · exact ⟨a, by simpa [ha] using hk.symm⟩
  · have hn : spin m 1 = -inverseChar a 1 := by
      rw [ha, Finsupp.sum_single_index (by simp)] at hk
      simpa using congrArg (fun f : CF => f 1) hk.symm
    rw [spin_id, inverseChar_one] at hn
    have hnat := congrArg Complex.re hn
    simp at hnat
    have hp : (0 : ℝ) < a.dimension := by positivity
    linarith


private def spinClass (m : ℕ) : Dual := Classical.choose (spin_exists m)

private theorem spin_eq (m : ℕ) : spin m = inverseChar (spinClass m) :=
  Classical.choose_spec (spin_exists m)

private theorem spin_dimension (m : ℕ) : (spinClass m).dimension = m+1 := by
  have h := DFunLike.congr_fun (spin_eq m) 1
  rw [spin_id, inverseChar_one] at h
  exact_mod_cast h.symm

private theorem spin_inj : Function.Injective spinClass := by
  intro m n h
  have he := congrArg (fun a : Dual => a.dimension) h
  simpa only [spin_dimension, Nat.add_right_cancel_iff] using he

private theorem translated_pair_zero (a b : Dual) (hab : a ≠ b) (u : SUN 2) :
    (∫ g : SUN 2, inverseChar a (g*u⁻¹) * star (inverseChar b g) ∂sunHaar 2) = 0 := by
  classical
  let A := a.representative.matrices
  let B := b.representative.matrices
  let I := Fin a.dimension
  let K := Fin b.dimension
  let k (i j : I) := star ((A u⁻¹).1 j i)
  have expn (g : SUN 2) : inverseChar a (g*u⁻¹) * star (inverseChar b g) =
      ∑ i : I, ∑ j : I, ∑ t : K, k i j * ((B g).1 t t * star ((A g).1 i j)) := by
    simp only [inverseChar_conjTrace, star_star]
    change star ((A (g*u⁻¹)).1.trace) * (B g).1.trace = _
    rw [map_mul]
    change star (((A g).1 * (A u⁻¹).1).trace) * (B g).1.trace = _
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, star_sum, star_mul', k]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro t _
    ring
  have hint (i j : I) (t : K) : Integrable (fun g => k i j * ((B g).1 t t *
      star ((A g).1 i j))) (sunHaar 2) := by
    have cA := (continuous_subtype_val.matrix_elem i j).comp a.representative.continuous_matrices
    have cB := (continuous_subtype_val.matrix_elem t t).comp b.representative.continuous_matrices
    exact (continuous_const.mul (cB.mul cA.star)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let := a.representative.irreducible_matrices
  let := b.representative.irreducible_matrices
  let := inequivalent_representatives hab
  simp_rw [expn]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun t _ => hint i j t]
  simp_rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun t _ => hint _ j t,
    integral_finsetSum _ fun t _ => hint _ _ t, integral_const_mul,
    schurCoefficients_of_inequivalent (sunHaar 2) A B a.representative.continuous_matrices
      b.representative.continuous_matrices]
  simp

private def translatedPair (b : Dual) (u : SUN 2) : C(SUN 2, ℝ) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ g : SUN 2, (f (g*u⁻¹) : ℂ) * star (inverseChar b g) ∂sunHaar 2
      map_add' := by
        intro x y
        simp only [ContinuousMap.add_apply, Complex.ofReal_add, add_mul]
        apply integral_add
        all_goals
          apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
          fun_prop
      map_smul' := by
        intro r x
        simp only [ContinuousMap.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc,
          integral_const_mul, Complex.real_smul, RingHom.id_apply] }
    ‖inverseChar b‖ (by
      intro f
      change ‖∫ g : SUN 2, (f (g*u⁻¹) : ℂ) * star (inverseChar b g) ∂sunHaar 2‖ ≤ _
      have hbound : ∀ g : SUN 2, ‖(f (g*u⁻¹) : ℂ) * star (inverseChar b g)‖ ≤ ‖inverseChar b‖ * ‖f‖ := fun g => by
        simp only [norm_mul, Complex.norm_real, norm_star]
        exact (mul_le_mul (ContinuousMap.norm_coe_le_norm f _) (ContinuousMap.norm_coe_le_norm _ _)
          (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
      simpa using norm_integral_le_of_norm_le_const (μ := sunHaar 2) (Filter.Eventually.of_forall hbound))

private theorem spin_surj : Function.Surjective spinClass := by
  classical
  intro a
  by_contra h
  push Not at h
  have H := LocalWilson.kinetic_separates (N := 2) (β := 1) zero_lt_one
    (f := fun g => star (inverseChar a g)) (inverseChar a).continuous.star
  have ha : ∀ u : SUN 2, ∫ g, LocalWilson.kinetic 1 g u * star (inverseChar a g) ∂sunHaar 2 = 0 := by
    intro u
    let L := translatedPair a u
    have ht (m : ℕ) : L (wilsonNormalizedCharacterTermContinuous 1 m) = 0 := by
      change (∫ g : SUN 2, (((((m+1 : ℕ) : ℝ)*wilsonNormalizedCoeff m 1) *
        spinCharacter m (g*u⁻¹) : ℝ) : ℂ) * star (inverseChar a g) ∂sunHaar 2) = 0
      simp only [Complex.ofReal_mul, mul_assoc]
      change (∫ g : SUN 2, ((m+1 : ℕ) : ℂ) * ((wilsonNormalizedCoeff m 1 : ℂ) *
        (spin m (g*u⁻¹) * star (inverseChar a g))) ∂sunHaar 2) = 0
      simp_rw [spin_eq]
      rw [integral_const_mul, integral_const_mul, translated_pair_zero _ _ (h m)]
      ring
    have hs := (hasSum_wilsonNormalizedCharacterExpansion_uniform (β := 1) zero_le_one).map
      L.toLinearMap.toAddMonoidHom L.continuous
    have hz : L (wilsonNormalizedKernelContinuous 1) = 0 := by
      change HasSum (fun m => L (wilsonNormalizedCharacterTermContinuous 1 m)) (L (wilsonNormalizedKernelContinuous 1)) at hs
      simpa only [ht, tsum_zero] using hs.tsum_eq.symm
    have hd : wilsonCharacterCoeff 0 1 ≠ 0 := by
      exact (wilsonCharacterCoeff_pos 0 (zero_lt_one : (0:ℝ)<1)).ne'
    change (∫ g : SUN 2, (((wilsonCharacterCoeff 0 1)⁻¹ * wilsonPlaquetteKernel 1 (g*u⁻¹) : ℝ) : ℂ) *
      star (inverseChar a g) ∂sunHaar 2) = 0 at hz
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc, integral_const_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero (Complex.ofReal_ne_zero.mpr hd))
  have hh := H ha (1 : SUN 2)
  rw [inverseChar_one] at hh
  exact (show (a.dimension : ℂ) ≠ 0 by exact_mod_cast
    (Nat.succ_ne_zero _ : a.representative.dimensionMinusOne + 1 ≠ 0)) (by simpa using hh)

theorem exists_spinDualEquiv : ∃ e : ℕ ≃ IrrepClass (SUN 2),
    (∀ m, (e m).dimension = m+1) ∧ ∀ m g, (asRepresentation (e m).representative.matrices).character g = (spinCharacter m g : ℂ) := by
  refine ⟨Equiv.ofBijective spinClass ⟨spin_inj,spin_surj⟩,spin_dimension,?_⟩
  intro m g
  have h := DFunLike.congr_fun (spin_eq m) g⁻¹
  rw [spin_inv, inverseChar_apply, inv_inv] at h
  exact h.symm

/-- All continuous irreducible unitary classes of SU(2), indexed without repetition. -/
def spinDualEquiv : ℕ ≃ IrrepClass (SUN 2) := exists_spinDualEquiv.choose

theorem spinDualEquiv_dimension (m : ℕ) : (spinDualEquiv m).dimension = m+1 :=
  exists_spinDualEquiv.choose_spec.1 m

theorem spinDualEquiv_character (m : ℕ) (g : SUN 2) :
    (asRepresentation (spinDualEquiv m).representative.matrices).character g =
      (spinCharacter m g : ℂ) := exists_spinDualEquiv.choose_spec.2 m g


/-- The relative Fourier coefficient computed against the genuine irreducible
character, with its actual representation dimension in the denominator. -/
theorem spinDualEquiv_wilsonCoefficient (a : IrrepClass (SUN 2)) {β : ℝ} (hβ : 0 < β) :
    (∫ g : SUN 2, (wilsonPlaquetteKernel β g : ℂ) *
      (asRepresentation a.representative.matrices).character g ∂sunHaar 2) /
        ((a.dimension : ℂ) * (wilsonCharacterCoeff 0 β : ℂ)) =
      ((modifiedBesselI (spinDualEquiv.symm a + 1) β / modifiedBesselI 1 β : ℝ) : ℂ) := by
  obtain ⟨m,rfl⟩ := spinDualEquiv.surjective a
  rw [Equiv.symm_apply_apply, spinDualEquiv_dimension]
  simp_rw [spinDualEquiv_character, ← Complex.ofReal_mul, integral_complex_ofReal]
  exact_mod_cast wilsonNormalizedCoeff_eq_besselRatio m hβ

end TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel
