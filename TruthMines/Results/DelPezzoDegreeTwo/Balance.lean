module

public import TruthMines.Results.DelPezzoDegreeTwo.LineDeterminant

@[expose] public section

/-!
# Multi-prime relative-Jacobian balance and Manin's upper exponent for degree-two del Pezzo surfaces

We combine the uniform auxiliary curve and rational-line bounds from `LineDeterminant`
with the shared multi-prime sheared block-Jacobian balance machinery
(`TruthMines.Core.NumberTheory.SurfaceSieve.ShearedJacobian`) on the quadratic function
field extension `c_i² = F(a_i, b_i, 1)`:

* Relative to the invariant 2-form `(da_i ∧ db_i) / c_i`, the three ordinary logarithmic
  coordinate charts
  `![b_i, c_i]`, `![a_i, c_i]`, and `![a_i² / c_i, b_i² / c_i]`
  have relative Jacobians `-F₀ / (2 b_i c_i)`, `F₁ / (2 a_i c_i)`, and `F₂ / (a_i b_i c_i)`
  (via Euler's quartic identity `a_i F₀ + b_i F₁ + F₂ = 4 c_i²`).
* At every place `v` of `ℚ`, rescaling `(a_i, b_i, 1)` onto the `v`-adic unit sphere via
  `normalize_unit_sphere` bounds `|t² c_i|_v ≤ 1` at every finite place (with
  `|t² c_i|_∞ ≤ N_F`), while projective Nullstellensatz gradient nonvanishing
  (`ProjectiveSmooth.loss`) bounds one of `|t³ F_k|_v` from below by `e^{-E(v)}`.
* Summing the sheared congruence gains across the `n = r + 1` selected primes against the
  relative Jacobian inequality contradicts the product formula for `X` large (`balance_bound_batch`,
  `contradict_batch_balance`), establishing `N_U(B) ≤ C B^{1 + ε}` unconditionally for every
  smooth del Pezzo surface of degree `2` over `ℚ`.
-/

open Real Finset Filter MvPolynomial IntermediateField NumberField
  Module KaehlerDifferential
  TruthMines.Core.NumberTheory.AdelicPlaceCharges
  TruthMines.Core.NumberTheory.SurfaceSieve
  TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian
  TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Arith.Gauge
open scoped Classical
noncomputable section

namespace TruthMines.Results.DelPezzoDegreeTwo

/-! ## Quadratic transcendence extension and three ordinary logarithmic charts -/

private abbrev BatchDP2 (F : QuarticForm) (m K l n : ℕ) :=
  SieveBatch (ChartDP2 F) (fun x => x 2) m K l n

private def lastDP2 {F : QuarticForm} {m K l n : ℕ}
    (w : BatchDP2 F m K l n) (i : Fin m) : ℚ :=
  wHeight (w.pts i) ℚ

private lemma lastDP2_ne {F : QuarticForm} {m K l n : ℕ}
    (w : BatchDP2 F m K l n) (i : Fin m) : lastDP2 w i ≠ 0 := by
  dsimp [lastDP2, wHeight]
  have hy : ((w.pts i) 2 : ℚ) ≠ 0 := by exact_mod_cast (w.chart i).y_ne
  have hw3 : ((w.pts i) 3 : ℚ) ≠ 0 := by exact_mod_cast (w.chart i).last
  exact div_ne_zero hy (pow_ne_zero 2 hw3)

private lemma lastDP2_unit {F : QuarticForm} {m K l n : ℕ}
    (w : BatchDP2 F m K l n) (v : FinPlace ℚ) (hv : v.abv w.modulus ≠ 1) (i : Fin m) :
    v.abv (lastDP2 w i) = 1 := by
  obtain ⟨h3, h2⟩ := w.units v hv i
  dsimp [lastDP2, wHeight]
  rw [map_div₀, map_pow, h2, h3, one_pow, div_one]

private def baseLift {L : Type} [Field L] {m : ℕ} (z : Slot m → L) (i : Fin m) : Fin 3 → L :=
  ![z (some (i, 0)), z (some (i, 1)), 1]

private def gradDP2 {L : Type} [Field L] {m : ℕ} (F : QuarticForm) (z : Slot m → L)
    (i : Fin m) (k : Fin 3) : L :=
  qValue (pderiv k F) (baseLift z i)

private lemma baseLift_eq {F : QuarticForm} {m K l n : ℕ}
    (w : BatchDP2 F m K l n) (i : Fin m) :
    baseLift w.coord i = baseFrame (w.pts i) ℚ := by
  rw [baseFrame_rat (w.pts i) (w.chart i).last]
  rfl

private lemma map_baseLift {L E : Type} [Field L] [Field E] {m : ℕ}
    (z : Slot m → L) (i : Fin m) (φ : L →+* E) (k : Fin 3) :
    φ (baseLift z i k) = baseLift (φ ∘ z) i k := by
  fin_cases k <;> simp [baseLift]

private lemma map_qValue {L E : Type} [Field L] [Field E] (G : QuarticForm)
    (u : Fin 3 → L) (φ : L →+* E) :
    φ (qValue G u) = qValue G (φ ∘ u) := by
  unfold qValue
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p j hp => simp only [map_mul, map_X, eval_X, hp, Function.comp_apply]

private lemma map_gradDP2 {L E : Type} [Field L] [Field E] {m : ℕ} (F : QuarticForm)
    (z : Slot m → L) (i : Fin m) (k : Fin 3) (φ : L →+* E) :
    φ (gradDP2 F z i k) = gradDP2 F (φ ∘ z) i k := by
  unfold gradDP2
  rw [map_qValue, show φ ∘ baseLift z i = baseLift (φ ∘ z) i from funext (map_baseLift z i φ)]

private lemma up_qValue {F : QuarticForm} {m K l n : ℕ} {ι : Type}
    (u : Ultrafilter ι) (w : ι → BatchDP2 F m K l n) (j : Fin m) (G : QuarticForm) :
    up u (fun i => qValue G (baseLift (w i).coord j)) =
      qValue G (baseLift (batchCoordinates u w) j) := by
  unfold qValue
  induction G using MvPolynomial.induction_on with
  | C a =>
    simp only [map_C, eval_C, Int.coe_castRingHom]
    exact map_intCast (up u) a
  | add p r hp hr =>
    simp only [map_add, ← hp, ← hr]
    exact map_add (up u) _ _
  | mul_X p k hp =>
    simp only [map_mul, map_X, eval_X, ← hp]
    change up u ((fun i => eval (baseLift (w i).coord j) (MvPolynomial.map (Int.castRingHom ℚ) p)) *
      (fun i => baseLift (w i).coord j k)) = _
    rw [map_mul (up u)]
    congr 1
    fin_cases k
    · rfl
    · rfl
    · exact map_one (up u)

private structure ModelDP2 {L : Type} [Field L] [CharZero L] {m : ℕ}
    (F : QuarticForm) (z : Slot m → L) (c : Fin m → L) : Prop where
  basis : IsTranscendenceBasis ℚ z
  equation : ∀ i : Fin m, (c i) ^ 2 = qValue F (baseLift z i)
  nz : ∀ i : Fin m, c i ≠ 0

private lemma basis_property_dp2 {L : Type} [Field L] [CharZero L] {m : ℕ}
    {z : Slot m → L} {c : Fin m → L} {F : QuarticForm}
    (hi : AlgebraicIndependent ℚ z) (hg : generated z c = ⊤)
    (he : ∀ i : Fin m, (c i) ^ 2 = qValue F (baseLift z i)) :
    IsTranscendenceBasis ℚ z := by
  refine IntermediateField.tb_iff.mpr ⟨hi, top_unique ?_⟩
  rw [← hg]
  let S := adjoin ℚ (Set.range z)
  refine IntermediateField.adjoin_le_iff.mpr (Set.union_subset
    ((subset_adjoin ℚ _).trans (show (S : Set L) ⊆ S.acl from S.le_acl)) ?_)
  rintro _ ⟨i, rfl⟩
  apply mem_acl.mpr
  have hzS (j : Slot m) : z j ∈ S := subset_adjoin ℚ _ (Set.mem_range_self j)
  let uS : Fin 3 → S := ![⟨z (some (i, 0)), hzS _⟩, ⟨z (some (i, 1)), hzS _⟩, 1]
  let valS : S := qValue F uS
  have hvalS : (algebraMap S L) valS = qValue F (baseLift z i) := by
    change S.val.toRingHom (qValue F uS) = qValue F (baseLift z i)
    rw [map_qValue]
    congr 1
    ext k
    fin_cases k <;> rfl
  let P : Polynomial S := Polynomial.X ^ 2 - Polynomial.C valS
  have hP_deg : P.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C
  have hP_ne : P ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
  refine ⟨P, hP_ne, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, hvalS, he i, sub_self]

private lemma model_dp2 {F : QuarticForm} (h : F.IsHomogeneous 4) {m K l n : ℕ} {ι : Type}
    {u : Ultrafilter ι} {w : ι → BatchDP2 F m K l n}
    (hi : AlgebraicIndependent ℚ (batchCoordinates u w)) :
    ModelDP2 F
      (basePoints (batchCoordinates u w) (fun j => up u fun i => lastDP2 (w i) j))
      (otherPoints (batchCoordinates u w) (fun j => up u fun i => lastDP2 (w i) j)) := by
  let z := batchCoordinates u w
  let c : Fin m → Limit u := fun j => up u fun i => lastDP2 (w i) j
  let E := generated z c
  let φ : E →+* Limit u := E.val.toRingHom
  have he (j : Fin m) :
      (otherPoints z c j) ^ 2 = qValue F (baseLift (basePoints z c) j) := by
    apply φ.injective
    rw [map_pow, map_qValue,
      show φ ∘ baseLift (basePoints z c) j = baseLift z j from
        funext (map_baseLift (basePoints z c) j φ),
      ← up_qValue u w j F]
    change (c j) ^ 2 = _
    dsimp [c]
    rw [← map_pow]
    refine congrArg (up u) (funext fun i => ?_)
    rw [baseLift_eq, ← onDP2_frame h ((w i).chart j).surface ℚ]
    rfl
  have hnz (j : Fin m) : otherPoints z c j ≠ 0 := by
    intro hz
    have hcz : c j = 0 := (congrArg φ hz).trans (map_zero φ)
    exact Ultrafield.mk_ne_zero.mpr (.of_forall fun i => lastDP2_ne (w i) j) hcz
  exact ⟨basis_property_dp2 (AlgebraicIndependent.of_comp E.val hi) (generate z c) he, he, hnz⟩

private lemma ModelDP2.implicit {L : Type} [Field L] [CharZero L] {m : ℕ}
    {F : QuarticForm} {z : Slot m → L} {c : Fin m → L}
    (s : ModelDP2 F z c) (δ : Derivation ℚ L L) (i : Fin m) :
    δ (c i) = (δ (z (some (i, 0))) * gradDP2 F z i 0 +
      δ (z (some (i, 1))) * gradDP2 F z i 1) / (2 * c i) := by
  let u4 : Vec L := ![z (some (i, 0)), z (some (i, 1)), 0, 1]
  have hu4_eq : qValue F (baseLift z i) = value (liftQuartic F) u4 := by
    rw [value_liftQuartic]
    congr 1; ext k; fin_cases k <;> rfl
  have hdiff := differentiate δ u4 (liftQuartic F)
  rw [← hu4_eq, ← s.equation i, Derivation.leibniz_pow, smul_eq_mul, Fin.sum_univ_four] at hdiff
  have hd2 : δ (u4 2) = 0 := by change δ 0 = 0; exact map_zero δ
  have hd3 : δ (u4 3) = 0 := by change δ 1 = 0; exact δ.map_one_eq_zero
  have hg0 : value (pderiv 0 (liftQuartic F)) u4 = gradDP2 F z i 0 := by
    rw [show (0 : Fin 4) = baseIdx 0 from rfl, pderiv_liftQuartic_base, value_liftQuartic]
    congr 1; ext k; fin_cases k <;> rfl
  have hg1 : value (pderiv 1 (liftQuartic F)) u4 = gradDP2 F z i 1 := by
    rw [show (1 : Fin 4) = baseIdx 1 from rfl, pderiv_liftQuartic_base, value_liftQuartic]
    congr 1; ext k; fin_cases k <;> rfl
  rw [hd2, hd3, zero_mul, zero_mul, add_zero, add_zero, hg0, hg1] at hdiff
  dsimp [u4] at hdiff
  rw [two_nsmul, pow_one] at hdiff
  have h2c : (2 : L) * c i ≠ 0 := mul_ne_zero two_ne_zero (s.nz i)
  rw [eq_div_iff h2c]
  linear_combination hdiff

/-- Three ordinary logarithmic coordinate pairs on `c² = F(a, b, 1)`. -/
private def ordinaryDP2 {L : Type} [Field L] (k : Fin 3) (a b c : L) : Fin 2 → L :=
  ![![b, c], ![a, c], ![a ^ 2 / c, b ^ 2 / c]] k

/-- Relative logarithmic Jacobian against `(da ∧ db) / c`. -/
private def ratioDP2 {L : Type} [Field L] (k : Fin 3) (a b c : L) (g : Fin 3 → L) : L :=
  ![-g 0 / (2 * b * c), g 1 / (2 * a * c), g 2 / (a * b * c)] k

private lemma ordinaryDP2_ne {L : Type} [Field L] {a b c : L}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (k : Fin 3) (j : Fin 2) :
    ordinaryDP2 k a b c j ≠ 0 := by
  fin_cases k <;> fin_cases j <;> simp [ordinaryDP2, ha, hb, hc]

private lemma ratioDP2_ne {L : Type} [Field L] [CharZero L] {a b c : L} {g : Fin 3 → L}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {k : Fin 3} (hg : g k ≠ 0) :
    ratioDP2 k a b c g ≠ 0 := by
  rcases k with ⟨_ | _ | _ | k, hk⟩
  · exact div_ne_zero (neg_ne_zero.mpr hg) (mul_ne_zero (mul_ne_zero two_ne_zero hb) hc)
  · exact div_ne_zero hg (mul_ne_zero (mul_ne_zero two_ne_zero ha) hc)
  · exact div_ne_zero hg (mul_ne_zero (mul_ne_zero ha hb) hc)
  · omega

private lemma ordinaryDP2_const {L : Type} [Field L] [CharZero L] {a b c : L}
    (δ : Derivation ℚ L L) (ha : δ a = 0) (hb : δ b = 0) (hc : δ c = 0)
    (k : Fin 3) (j : Fin 2) :
    logDer δ (ordinaryDP2 k a b c j) = 0 := by
  fin_cases k <;> fin_cases j <;>
    simp [logDer, ordinaryDP2, Derivation.leibniz_div, Derivation.leibniz_pow, ha, hb, hc]

private lemma ordinaryDP2_det {L : Type} [Field L] [CharZero L] {a b c : L} {g : Fin 3 → L}
    (D₀ D₁ : Derivation ℚ L L)
    (a₀ : D₀ a = 1) (a₁ : D₁ a = 0)
    (b₀ : D₀ b = 0) (b₁ : D₁ b = 1)
    (c₀ : D₀ c = g 0 / (2 * c)) (c₁ : D₁ c = g 1 / (2 * c))
    (he : a * g 0 + b * g 1 + g 2 = 4 * c ^ 2)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (k : Fin 3) :
    area D₀ D₁ (ordinaryDP2 k a b c) = ratioDP2 k a b c g / c := by
  have h2 : (2 : L) ≠ 0 := two_ne_zero
  fin_cases k
  · simp [area, logDer, ordinaryDP2, ratioDP2, b₀, b₁, c₀, c₁]
    field_simp
  · simp [area, logDer, ordinaryDP2, ratioDP2, a₀, a₁, c₀, c₁]
    field_simp
  · simp [area, logDer, ordinaryDP2, ratioDP2, Derivation.leibniz_div,
      Derivation.leibniz_pow, smul_eq_mul, a₀, a₁, b₀, b₁, c₀, c₁]
    field_simp
    linear_combination -4 * c ^ 2 * he

/-! ## Local denominator cancellation, ordinary chart bounds, and product-formula balance -/

private def archLoss (F : QuarticForm) : ℝ :=
  log (2 * (quarticSumCoeff F : ℝ))

private lemma denom_penalty_dp2 (F : QuarticForm) (v : Place ℚ)
    {a b c t : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (ht : t ≠ 0)
    (hu : UnitBox v ![t * a, t * b, t])
    (hC_sq : (t ^ 2 * c) ^ 2 = qValue F ![t * a, t * b, t]) (k : Fin 3) :
    let A := t * a
    let B₁ := t * b
    let C := t ^ 2 * c
    let D := t
    let denom : ℚ := ![2 * B₁ * C * D, 2 * A * C * D, A * B₁ * C] k
    denom ≠ 0 ∧
      v.abv (ratioDP2 k a b c (fun j => qValue (pderiv j F) ![a, b, 1])) =
        v.abv (t * (t ^ 3 * qValue (pderiv k F) ![a, b, 1]) / denom) ∧
      penalty v (ordinaryDP2 k a b c) + log (v.abv denom) ≤ arch v (archLoss F) := by
  intro A B₁ C D denom
  have hA : A ≠ 0 := mul_ne_zero ht ha
  have hB₁ : B₁ ≠ 0 := mul_ne_zero ht hb
  have hC : C ≠ 0 := mul_ne_zero (pow_ne_zero 2 ht) hc
  have hD : D ≠ 0 := ht
  have hdenom_ne : denom ≠ 0 := by fin_cases k <;> simp [denom, hA, hB₁, hC, hD]
  have hratio_eq :
      v.abv (ratioDP2 k a b c (fun j => qValue (pderiv j F) ![a, b, 1])) =
        v.abv (t * (t ^ 3 * qValue (pderiv k F) ![a, b, 1]) / denom) := by
    fin_cases k
    · dsimp [ratioDP2, denom, A, B₁, C, D]
      rw [show -qValue (pderiv 0 F) ![a, b, 1] / (2 * b * c) =
          -(qValue (pderiv 0 F) ![a, b, 1] / (2 * b * c)) by ring, v.abv.map_neg]
      congr 1; field_simp [ht, hb, hc]
    · dsimp [ratioDP2, denom, A, B₁, C, D]
      congr 1; field_simp [ht, ha, hc]
    · dsimp [ratioDP2, denom, A, B₁, C, D]
      congr 1; field_simp [ht, ha, hb, hc]
  refine ⟨hdenom_ne, hratio_eq,
    penalty_add_log_denom_le v (ordinaryDP2 k a b c) hdenom_ne ?_ ?_ ?_⟩
  · intro w rfl
    have hq_pos : (1 : ℝ) ≤ quarticSumCoeff F := by exact_mod_cast quarticSumCoeff_pos F
    rw [archLoss, exp_log (by linarith)]
    have hA_le : (Place.inf w).abv A ≤ 1 := hu 0
    have hB_le : (Place.inf w).abv B₁ ≤ 1 := hu 1
    have hD_le : (Place.inf w).abv D ≤ 1 := hu 2
    have hC_le : (Place.inf w).abv C ≤ (quarticSumCoeff F : ℝ) := by
      have hsq := quartic_unitBox_inf_le F w hu
      rw [← hC_sq, map_pow] at hsq
      nlinarith [(Place.inf w).abv.nonneg C, Nat.cast_nonneg (α := ℝ) (quarticSumCoeff F)]
    have h2_abv : (Place.inf w).abv (2 : ℚ) = 2 := by rw [at_infinity]; norm_num
    fin_cases k
    · change (Place.inf w).abv (2 * B₁ * C * D) ≤ 2 * (quarticSumCoeff F : ℝ)
      rw [(Place.inf w).abv.map_mul, (Place.inf w).abv.map_mul,
        (Place.inf w).abv.map_mul, h2_abv]
      calc
        2 * (Place.inf w).abv B₁ * (Place.inf w).abv C * (Place.inf w).abv D
            ≤ 2 * 1 * (quarticSumCoeff F : ℝ) * 1 := by gcongr
        _ = 2 * (quarticSumCoeff F : ℝ) := by ring
    · change (Place.inf w).abv (2 * A * C * D) ≤ 2 * (quarticSumCoeff F : ℝ)
      rw [(Place.inf w).abv.map_mul, (Place.inf w).abv.map_mul,
        (Place.inf w).abv.map_mul, h2_abv]
      calc
        2 * (Place.inf w).abv A * (Place.inf w).abv C * (Place.inf w).abv D
            ≤ 2 * 1 * (quarticSumCoeff F : ℝ) * 1 := by gcongr
        _ = 2 * (quarticSumCoeff F : ℝ) := by ring
    · change (Place.inf w).abv (A * B₁ * C) ≤ 2 * (quarticSumCoeff F : ℝ)
      rw [(Place.inf w).abv.map_mul, (Place.inf w).abv.map_mul]
      calc
        (Place.inf w).abv A * (Place.inf w).abv B₁ * (Place.inf w).abv C
            ≤ 1 * 1 * (quarticSumCoeff F : ℝ) := by gcongr
        _ ≤ 2 * (quarticSumCoeff F : ℝ) := by linarith
  · intro w rfl
    have hA_le : w.abv A ≤ 1 := hu 0
    have hB_le : w.abv B₁ ≤ 1 := hu 1
    have hD_le : w.abv D ≤ 1 := hu 2
    have h2_le : w.abv (2 : ℚ) ≤ 1 := int_le w 2
    have hC_le : w.abv C ≤ 1 := by
      have hsq := quartic_unitBox_fin_le F w hu
      rw [← hC_sq, map_pow] at hsq
      nlinarith [w.abv.nonneg C]
    fin_cases k
    · dsimp [denom]
      rw [map_mul, map_mul, map_mul]
      exact (mul_le_of_le_one_right (by positivity) hD_le).trans
        ((mul_le_of_le_one_right (by positivity) hC_le).trans
          ((mul_le_of_le_one_right (by positivity) hB_le).trans h2_le))
    · dsimp [denom]
      rw [map_mul, map_mul, map_mul]
      exact (mul_le_of_le_one_right (by positivity) hD_le).trans
        ((mul_le_of_le_one_right (by positivity) hC_le).trans
          ((mul_le_of_le_one_right (by positivity) hA_le).trans h2_le))
    · dsimp [denom]
      rw [map_mul, map_mul]
      exact (mul_le_of_le_one_right (by positivity) hC_le).trans
        ((mul_le_of_le_one_right (by positivity) hB_le).trans hA_le)
  · intro w rfl hdenom_eq1 j
    have hA_le : w.abv A ≤ 1 := hu 0
    have hB_le : w.abv B₁ ≤ 1 := hu 1
    have hD_le : w.abv D ≤ 1 := hu 2
    have h2_le : w.abv (2 : ℚ) ≤ 1 := int_le w 2
    have hC_le : w.abv C ≤ 1 := by
      have hsq := quartic_unitBox_fin_le F w hu
      rw [← hC_sq, map_pow] at hsq
      nlinarith [w.abv.nonneg C]
    fin_cases k
    · have heq : w.abv (2 * B₁ * C * D) = 1 := hdenom_eq1
      rw [map_mul, map_mul, map_mul] at heq
      have ⟨h123, hD1⟩ := mul_eq_one_of_le_one (by positivity) (w.abv.nonneg _)
        ((mul_le_of_le_one_right (by positivity) hC_le).trans
          ((mul_le_of_le_one_right (by positivity) hB_le).trans h2_le)) hD_le heq
      have ⟨h12, hC1⟩ := mul_eq_one_of_le_one (by positivity) (w.abv.nonneg _)
        ((mul_le_of_le_one_right (by positivity) hB_le).trans h2_le) hC_le h123
      have ⟨_, hB1⟩ := mul_eq_one_of_le_one (w.abv.nonneg _) (w.abv.nonneg _) h2_le hB_le h12
      fin_cases j
      · change w.abv b = 1
        rw [show b = B₁ / D by dsimp [B₁, D]; field_simp [ht], map_div₀, hB1, hD1, div_one]
      · change w.abv c = 1
        rw [show c = C / D ^ 2 by dsimp [C, D]; field_simp [ht], map_div₀, map_pow,
          hC1, hD1, one_pow, div_one]
    · have heq : w.abv (2 * A * C * D) = 1 := hdenom_eq1
      rw [map_mul, map_mul, map_mul] at heq
      have ⟨h123, hD1⟩ := mul_eq_one_of_le_one (by positivity) (w.abv.nonneg _)
        ((mul_le_of_le_one_right (by positivity) hC_le).trans
          ((mul_le_of_le_one_right (by positivity) hA_le).trans h2_le)) hD_le heq
      have ⟨h12, hC1⟩ := mul_eq_one_of_le_one (by positivity) (w.abv.nonneg _)
        ((mul_le_of_le_one_right (by positivity) hA_le).trans h2_le) hC_le h123
      have ⟨_, hA1⟩ := mul_eq_one_of_le_one (w.abv.nonneg _) (w.abv.nonneg _) h2_le hA_le h12
      fin_cases j
      · change w.abv a = 1
        rw [show a = A / D by dsimp [A, D]; field_simp [ht], map_div₀, hA1, hD1, div_one]
      · change w.abv c = 1
        rw [show c = C / D ^ 2 by dsimp [C, D]; field_simp [ht], map_div₀, map_pow,
          hC1, hD1, one_pow, div_one]
    · have heq : w.abv (A * B₁ * C) = 1 := hdenom_eq1
      rw [map_mul, map_mul] at heq
      have ⟨h12, hC1⟩ := mul_eq_one_of_le_one (by positivity) (w.abv.nonneg _)
        ((mul_le_of_le_one_right (by positivity) hB_le).trans hA_le) hC_le heq
      have ⟨hA1, hB1⟩ := mul_eq_one_of_le_one (w.abv.nonneg _) (w.abv.nonneg _) hA_le hB_le h12
      fin_cases j
      · change w.abv (a ^ 2 / c) = 1
        rw [show a ^ 2 / c = A ^ 2 / C by dsimp [A, C]; field_simp [ht],
          map_div₀, map_pow, hA1, hC1, one_pow, div_one]
      · change w.abv (b ^ 2 / c) = 1
        rw [show b ^ 2 / c = B₁ ^ 2 / C by dsimp [B₁, C]; field_simp [ht],
          map_div₀, map_pow, hB1, hC1, one_pow, div_one]

private lemma ordinary_bound_dp2 {F : QuarticForm} {m K l n : ℕ}
    (w : BatchDP2 F m K l n) (hbase_ne : ∀ j : Slot m, w.coord j ≠ 0)
    (h : F.IsHomogeneous 4) (E : ProjectiveLoss F) (v : Place ℚ) (i : Fin m) :
    ∃ k : Fin 3, gradDP2 F w.coord i k ≠ 0 ∧
      sieveBaseline E.e (archLoss F) w.size K (w.pts i 3) v +
        penalty v (ordinaryDP2 k (w.coord (some (i, 0))) (w.coord (some (i, 1))) (lastDP2 w i)) ≤
          log (v.abv (ratioDP2 k (w.coord (some (i, 0))) (w.coord (some (i, 1)))
            (lastDP2 w i) (gradDP2 F w.coord i))) := by
  let a := w.coord (some (i, 0))
  let b := w.coord (some (i, 1))
  let c := lastDP2 w i
  obtain ⟨t, ht, ht', hu, r, hr1⟩ :=
    normalize_unit_sphere v (x := baseVec (w.pts i)) (w.chart i).small
      (d := (2 : Fin 3)) (w.chart i).last
  have hbf : (fun j : Fin 3 => t * ((baseVec (w.pts i) j : ℚ) / (baseVec (w.pts i) 2 : ℚ))) =
      ![t * a, t * b, t] := by
    change (fun j : Fin 3 => t * baseFrame (w.pts i) ℚ j) = ![t * a, t * b, t]
    rw [← baseLift_eq w i]
    ext j; fin_cases j <;> simp [baseLift, a, b]
  rw [hbf] at hu
  rw [congrFun hbf r] at hr1
  obtain ⟨k, hk⟩ := E.bound v ![t * a, t * b, t] hu ⟨r, hr1⟩
  change exp (-E.e v) ≤ v.abv (qValue (pderiv k F) ![t * a, t * b, t]) at hk
  have hscale_g : qValue (pderiv k F) ![t * a, t * b, t] =
      t ^ 3 * gradDP2 F w.coord i k := by
    have h1 := qValue_scale (h.pderiv (i := k)) (baseLift w.coord i) t
    have hvec : (fun j : Fin 3 => t * baseLift w.coord i j) = ![t * a, t * b, t] := by
      ext j; fin_cases j <;> simp [baseLift, a, b]
    rw [hvec] at h1
    exact h1
  rw [hscale_g] at hk
  have hp_pos : 0 < v.abv (t ^ 3 * gradDP2 F w.coord i k) := (exp_pos _).trans_le hk
  have hgk_ne : gradDP2 F w.coord i k ≠ 0 :=
    fun hz => hp_pos.ne' (by rw [hz, mul_zero, map_zero])
  have hC_sq : (t ^ 2 * c) ^ 2 = qValue F ![t * a, t * b, t] := by
    have h1 := qValue_scale h (baseLift w.coord i) t
    have h2 : qValue F (baseLift w.coord i) = c ^ 2 := by
      rw [baseLift_eq w i, ← onDP2_frame h (w.chart i).surface ℚ]
      rfl
    have hvec : (fun j : Fin 3 => t * baseLift w.coord i j) = ![t * a, t * b, t] := by
      ext j; fin_cases j <;> simp [baseLift, a, b]
    rw [← hvec, h1, h2]
    ring
  obtain ⟨hdenom_ne, hratio_eq, hpen_le⟩ :=
    denom_penalty_dp2 F v (hbase_ne (some (i, 0))) (hbase_ne (some (i, 1)))
      (lastDP2_ne w i) ht hu hC_sq k
  change v.abv (ratioDP2 k a b c (gradDP2 F w.coord i)) =
    v.abv (t * (t ^ 3 * gradDP2 F w.coord i k) / _) at hratio_eq
  refine ⟨k, hgk_ne, ?_⟩
  rw [hratio_eq, map_div₀,
    log_div (v.abv.pos (mul_ne_zero ht (mul_ne_zero (pow_ne_zero 3 ht) hgk_ne))).ne'
      (v.abv.pos hdenom_ne).ne',
    map_mul, log_mul (v.abv.pos ht).ne' hp_pos.ne']
  have hlog_gk : -E.e v ≤ log (v.abv (t ^ 3 * gradDP2 F w.coord i k)) :=
    (le_log_iff_exp_le hp_pos).mpr hk
  change log (v.abv (baseVec (w.pts i) 2)) - arch v (K * log w.size) ≤ log (v.abv t) at ht'
  dsimp [sieveBaseline, baseVec, baseIdx] at ht' ⊢
  linarith

def FewDP2 (F : QuarticForm) (K l n : ℕ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ s : Finset Point, WeightedSeparated s →
    (∀ x ∈ s, ChartDP2 F (X ^ K) x) → #s < 2 * X ^ stock l n

private lemma chart_few_dp2 {F : QuarticForm} {m K l n : ℕ} [NeZero m]
    (h : F.IsHomogeneous 4) (hs : SmoothQuartic F)
    (hl : budget n ≤ l) (hk : budget n + (K + 4) ≤ stock l n)
    (hm : 2 ≤ m)
    (gain : (m : ℝ) * K + 2 * K + 3 ≤ (m - 2 : ℝ) * n * l) :
    FewDP2 F K l n := by
  obtain ⟨E⟩ := ProjectiveSmooth.loss hs
  have ht_log : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X₀, h₀⟩ := eventually_atTop.1
    (ht_log.eventually (eventually_gt_atTop ((m : ℝ) * (mean E.e + archLoss F))))
  apply few_of_batch_limits (m := m) (K := K) (l := l) (n := n)
    (chartPred := ChartDP2 F) (guardPart := fun x => x 2)
  · intro d hn
    refine ((not_eventually.mp hn).and_eventually (extract_dp2 h hl hk d)).mono ?_
    rintro X ⟨hh, hex⟩
    push Not at hh
    obtain ⟨s, hsep, hcs, hcard⟩ := hh
    exact hex s hsep hcs hcard
  intro ι u w ht hi
  let z0 := batchCoordinates u w
  let c0 : Fin m → Limit u := fun j => up u fun i => lastDP2 (w i) j
  let L := generated z0 c0
  let φ : L →+* Limit u := L.val.toRingHom
  let z := basePoints z0 c0
  let c := otherPoints z0 c0
  have sM : ModelDP2 F z c := model_dp2 h hi
  have hcheap := cheap_batch ht
    (fun i j => ⟨((w i).chart j).small 0, ((w i).chart j).small 1, ((w i).chart j).small 2⟩)
    (extCoord := fun i j => lastDP2 (w i) j) (dExt := 2 * K + quarticSumCoeff F) (extDenPow := 2)
    (fun i j => ⟨(w i).pts j 2, rfl, by
      have hy := y_natAbs_le h ((w i).chart j).small ((w i).chart j).surface
      have hX2 : 2 ≤ (w i).size := le_trans (by decide) (w i).pos
      have hq : quarticSumCoeff F ≤ (w i).size ^ quarticSumCoeff F :=
        Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX2 _)
      refine hy.trans ?_
      calc
        quarticSumCoeff F * ((w i).size ^ K) ^ 2
            ≤ (w i).size ^ quarticSumCoeff F * ((w i).size ^ K) ^ 2 :=
              Nat.mul_le_mul_right _ hq
        _ = (w i).size ^ (2 * K + quarticSumCoeff F) := by
              rw [← pow_mul, ← pow_add]; congr 1; ring⟩)
  let ordPairE (j : Fin m) (k : Fin 3) : Fin 2 → L :=
    ordinaryDP2 k (z (some (j, 0))) (z (some (j, 1))) (c j)
  let ordJacE (j : Fin m) (k : Fin 3) : L :=
    ratioDP2 k (z (some (j, 0))) (z (some (j, 1))) (c j) (gradDP2 F z j)
  let ordValidE (j : Fin m) (k : Fin 3) : Prop := gradDP2 F z j k ≠ 0
  let ordPairQ (i : ι) (j : Fin m) (k : Fin 3) : Fin 2 → ℚ :=
    ordinaryDP2 k ((w i).coord (some (j, 0))) ((w i).coord (some (j, 1))) (lastDP2 (w i) j)
  let ordJacQ (i : ι) (j : Fin m) (k : Fin 3) : ℚ :=
    ratioDP2 k ((w i).coord (some (j, 0))) ((w i).coord (some (j, 1)))
      (lastDP2 (w i) j) (gradDP2 F (w i).coord j)
  let ordValidQ (i : ι) (j : Fin m) (k : Fin 3) : Prop := gradDP2 F (w i).coord j k ≠ 0
  have hn_z := sM.basis.1.ne_zero
  have hgval (j : Fin m) (k : Fin 3) :
      up u (fun i => gradDP2 F (w i).coord j k) = φ (gradDP2 F z j k) := by
    rw [map_gradDP2]
    exact up_qValue u w j (pderiv k F)
  have hsup := supply_batch ht hi (fun i j => lastDP2 (w i) j) hcheap sM.basis
    ordPairE ordJacE c ordValidE sM.nz
    (fun j k r => ordinaryDP2_ne (hn_z _) (hn_z _) (sM.nz j) k r)
    (fun j _ hk => ratioDP2_ne (hn_z _) (hn_z _) (sM.nz j) hk)
    (fun j k => ordinaryDP2_det _ _
      (by rw [pd_entry]; simp) (by rw [pd_entry]; simp)
      (by rw [pd_entry]; simp) (by rw [pd_entry]; simp)
      (by rw [sM.implicit, pd_entry, pd_entry]; simp)
      (by rw [sM.implicit, pd_entry, pd_entry]; simp)
      (by have he := euler_quartic_val h (baseLift z j)
          rw [Fin.sum_univ_three, ← sM.equation j] at he
          simpa [baseLift, gradDP2] using he)
      (hn_z _) (hn_z _) (sM.nz j) k)
    (fun j k hlt r s l => by
      have hk_ne := hlt.ne
      exact ordinaryDP2_const _
        (by rw [pd_entry]; simp [hk_ne])
        (by rw [pd_entry]; simp [hk_ne])
        (by rw [sM.implicit, pd_entry, pd_entry]; simp [hk_ne]) l s)
    ordPairQ ordJacQ (fun i j => lastDP2 (w i) j) ordValidQ
    (fun j k r => by
      fin_cases k <;> fin_cases r <;>
        simp [ordPairQ, ordPairE, ordinaryDP2, sq, div_eq_mul_inv,
          through_mul, through_inv]; all_goals rfl)
    (fun j k => by
      have h2_up : up u (fun _ : ι => (2 : ℚ)) = φ 2 :=
        (map_ofNat (up u) 2).trans (map_ofNat φ 2).symm
      fin_cases k <;>
        simp [ordJacQ, ordJacE, ratioDP2, div_eq_mul_inv, through_mul, through_inv,
          through_neg, hgval, h2_up] <;> rfl)
    (fun _ => rfl)
    (by
      have he : ∀ᶠ i in u, ∀ j k, gradDP2 F z j k = 0 → gradDP2 F (w i).coord j k = 0 := by
        refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
        by_cases hg0 : gradDP2 F z j k = 0
        · exact (Ultrafield.mk_eq_zero.mp ((hgval j k).trans (by rw [hg0, map_zero]))).mono
            fun _ e _ => e
        · exact .of_forall fun _ h' => (hg0 h').elim
      filter_upwards [he] with i hi_g j k hk hg0
      exact hk (hi_g j k hg0))
  obtain ⟨i, hXi, hc_ne, hs_ne, hest⟩ :=
    ((ht.eventually (eventually_ge_atTop X₀)).and hsup).exists
  have hbal := balance_bound_batch (w i) (fun j => ((w i).chart j).last) hc_ne hs_ne
    (ordPairQ i) (ordJacQ i) (lastDP2 (w i)) (ordValidQ i)
    (lastDP2_ne (w i))
    (fun j k r => ordinaryDP2_ne (hc_ne _) (hc_ne _) (lastDP2_ne (w i) j) k r)
    (fun j _ hk => ratioDP2_ne (hc_ne _) (hc_ne _) (lastDP2_ne (w i) j) hk)
    E.e E.light E.nonneg (archLoss F)
    (fun v hv j => lastDP2_unit (w i) v hv j)
    (fun v j => ordinary_bound_dp2 (w i) hc_ne h E v j)
    hest
  have hbal' : ((m : ℝ) - 2) * log (w i).modulus - log (w i).parameter +
      m * (0 - K * log (w i).size - (mean E.e + archLoss F)) ≤ log (w i).size := by
    linarith only [hbal]
  exact contradict_batch_balance (w i) hm gain (h₀ (w i).size hXi) hbal'

/-! ## Parameter scales, chart bound, and global weighted-projective theorem -/

def widthDP2 (r : ℕ) : ℕ := budget (r + 1) + r + 9

private lemma scales_dp2 {F : QuarticForm} (h : F.IsHomogeneous 4)
    (hs : SmoothQuartic F) (r : ℕ) :
    FewDP2 F (r * widthDP2 r) (widthDP2 r) (r + 1) := by
  have hl : budget (r + 1) ≤ widthDP2 r := by unfold widthDP2; omega
  have hw : 1 ≤ widthDP2 r := by unfold widthDP2; omega
  have hm : 2 ≤ 6 * (r + 1) := by omega
  let _ : NeZero (6 * (r + 1)) := ⟨by omega⟩
  refine chart_few_dp2 (m := 6 * (r + 1)) h hs hl ?_ hm ?_
  · unfold stock widthDP2
    nlinarith
  · push_cast
    have hh : (1 : ℝ) ≤ widthDP2 r := by exact_mod_cast hw
    nlinarith [show 0 ≤ (r : ℝ) * widthDP2 r by positivity]

def ChartBoundDP2 (F : QuarticForm) (ε C : ℝ) : Prop :=
  ∀ B : ℕ, 0 < B → ∀ s : Finset Point, WeightedSeparated s →
    (∀ x ∈ s, ChartDP2 F B x) → (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε)

theorem chart_bound_dp2 {F : QuarticForm} (h : F.IsHomogeneous 4)
    (hs : SmoothQuartic F) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ChartBoundDP2 F ε C := by
  obtain ⟨r, hk, he⟩ := choose_sieve_scale (pad := 9) (by decide) hε
  change 0 < r * widthDP2 r at hk
  change (↑(stock (widthDP2 r) (r + 1)) : ℝ) ≤ (1 + ε) * ↑(r * widthDP2 r) at he
  let P (B : ℕ) (s : Finset Point) : Prop :=
    WeightedSeparated s ∧ ∀ x ∈ s, ChartDP2 F B x
  have hf : ∀ᶠ X : ℕ in atTop, ∀ s : Finset Point,
      P (X ^ (r * widthDP2 r)) s → #s < 2 * X ^ stock (widthDP2 r) (r + 1) :=
    (scales_dp2 h hs r).mono fun _ hX s ⟨hsep, hcs⟩ => hX s hsep hcs
  obtain ⟨C, hC, hb⟩ := dyadic_chart_bound (by decide : 0 < 2) P
    (by
      intro _ _ hle _ hp
      exact ⟨hp.1, fun x hx =>
        { hp.2 x hx with small := fun i => ((hp.2 x hx).small i).trans hle }⟩)
    hf hk he
  exact ⟨C, hC, fun B hB s hsep hcs => hb B hB s ⟨hsep, hcs⟩⟩

/-- **Manin's Conjecture (upper exponent) for every smooth del Pezzo surface of degree `2`
over `ℚ`**.

For every homogeneous quartic form `F ∈ ℤ[X₀, X₁, X₂]` whose projective branch locus
`{F = 0} ⊂ ℙ²` is smooth over `ℚ̄` (`SmoothQuartic F`) and every `ε > 0`, there exists
`C > 0` such that any finite set `s` of pairwise non-equivalent nonzero integral
representatives `(x₀, x₁, x₂, y)` (`x 0 = x₀, x 1 = x₁, x 3 = x₂, x 2 = y`) in
weighted projective space `ℙ(1, 1, 1, 2)(ℚ)` lying on `y² = F(x₀, x₁, x₂)` (`OnDP2 F x`),
away from all `ℚ`-rational `(-1)`-curves (`OffExceptional F x`), and of anticanonical
base height `max(|x₀|, |x₁|, |x₂|) ≤ B` (`BaseSmall B x`) satisfies `#s ≤ C B^{1 + ε}`
unconditionally. -/
theorem manin_degree_two_upper_proof {F : QuarticForm} (h : F.IsHomogeneous 4)
    (hs : SmoothQuartic F) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset Point, WeightedSeparated s →
      (∀ x ∈ s, x ≠ 0 ∧ BaseSmall B x ∧ OnDP2 F x ∧ OffExceptional F x) →
        (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε) := by
  obtain ⟨C₀, hC₀, hc₀⟩ := branch_locus_bound h hs hε
  choose C hC hc using fun e : Perm3 =>
    chart_bound_dp2 h.rename_isHomogeneous (hs.perm e) hε
  refine ⟨C₀ + ∑ e : Perm3, C e,
    add_pos hC₀ (sum_pos (fun e _ => hC e) univ_nonempty), ?_⟩
  intro B hB s hsep hpts
  let s_zero := s.filter fun x => x 2 = 0
  let s_nz := s.filter fun x => x 2 ≠ 0
  have hsplit : #s = #s_zero + #s_nz :=
    (s.card_filter_add_card_filter_not (fun x => x 2 = 0)).symm
  have hb_zero : (#s_zero : ℝ) ≤ C₀ * (B : ℝ) ^ (1 + ε) := by
    refine hc₀ B hB s_zero (fun x hx y hy =>
      hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1) fun x hx => ?_
    obtain ⟨hxs, hy0⟩ := mem_filter.mp hx
    obtain ⟨hne, hsm, hsurf, _⟩ := hpts x hxs
    exact ⟨hne, hy0, hsm, hsurf⟩
  let t (e : Perm3) := s_nz.filter fun x => ChartDP2 (rename e F) B (permuteDP2 e x)
  have hcov_nz : s_nz ⊆ univ.biUnion t := by
    intro x hx
    obtain ⟨hxs, hynz⟩ := mem_filter.mp hx
    obtain ⟨hne, hsm, hsurf, hoff⟩ := hpts x hxs
    obtain ⟨e, he⟩ := exists_chartDP2 h hne hynz hsm hsurf hoff
    exact mem_biUnion.mpr ⟨e, mem_univ _, mem_filter.mpr ⟨hx, he⟩⟩
  have hb_nz : (#s_nz : ℝ) ≤ (∑ e : Perm3, C e) * (B : ℝ) ^ (1 + ε) := by
    refine (Nat.cast_le.mpr ((card_le_card hcov_nz).trans card_biUnion_le)).trans ?_
    rw [Nat.cast_sum, sum_mul]
    refine sum_le_sum fun e _ => ?_
    let im := (t e).image (permuteDP2 e)
    have hsep_te : WeightedSeparated (t e) := fun x hx y hy =>
      hsep x (mem_filter.mp (mem_filter.mp hx).1).1 y (mem_filter.mp (mem_filter.mp hy).1).1
    have hbound := hc e B hB im (hsep_te.perm e) fun u hu => by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      exact (mem_filter.mp hx).2
    rwa [card_image_of_injective _ (permuteDP2_injective e)] at hbound
  rw [hsplit, Nat.cast_add, add_mul]
  exact add_le_add hb_zero hb_nz

end TruthMines.Results.DelPezzoDegreeTwo
