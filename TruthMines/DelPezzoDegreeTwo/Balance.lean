import TruthMines.DelPezzoDegreeTwo.LineDeterminant

/-!
# Multi-prime relative-Jacobian balance and Manin's upper exponent for degree-two del Pezzo surfaces

We combine the uniform auxiliary curve and rational-line bounds from `LineDeterminant`
with the multi-prime congruence sieve and the relative logarithmic Jacobian inequality
(`TruthMines.Core.NumberTheory.Vojta.Unbounded.RelativeJacobian`) on the quadratic function
field extension `c_i² = F(a_i, b_i, 1)`:

* Relative to the invariant 2-form `(da_i ∧ db_i) / c_i`, the three ordinary logarithmic
  coordinate charts
  `![b_i, c_i]`, `![a_i, c_i]`, and `![a_i² / c_i, b_i² / c_i]`
  have relative Jacobians `-F₀ / (2 b_i c_i)`, `F₁ / (2 a_i c_i)`, and `F₂ / (a_i b_i c_i)`
  (via Euler's quartic identity `a_i F₀ + b_i F₁ + F₂ = 4 c_i²`).
* At every place `v` of `ℚ`, rescaling `(a_i, b_i, 1)` by `t = x₂ / x_{base r}` puts the
  three base coordinates into the unit sphere `max(|A|_v, |B₁|_v, |D|_v) = 1` and bounds
  `|t² c_i|_v ≤ 1` at every finite place (with `|t² c_i|_∞ ≤ N_F`). Smoothness of `{F = 0}`
  bounds one of `|t³ F_k|_v` from below by `e^{-E(v)}`.
* At each of the `n = r + 1` selected primes `p ∣ M` (`X^ℓ < p ≤ X^{ℓ + 1}`), `m - 1` of the
  `m = 6(r + 1)` sheared differences earn `log p` while the prime penalty is charged at most
  once, contradicting the product formula for `X` large and establishing `N_U(B) ≤ C B^{1 + ε}`
  unconditionally for every smooth del Pezzo surface of degree `2` over `ℚ`.
-/

open Real Finset Filter MvPolynomial CubicSurfaces IntermediateField
  Module KaehlerDifferential
  TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian
  TruthMines.Core.NumberTheory.Vojta.Unbounded
  TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Arith.Gauge
  TruthMines.Core.NumberTheory.Transcendence.Fields
open scoped Classical
noncomputable section

namespace TruthMines.DelPezzoDegreeTwo

/-! ## Generic congruent batches and ultrafilter limits -/

structure BatchDP2 (F : QuarticForm) (m K l n : ℕ) where
  size : ℕ
  pts : Samples m
  primes : Finset ℕ
  pos : 3 ≤ size
  chart : ∀ i : Fin m, ChartDP2 F (size ^ K) (pts i)
  card : #primes = n
  good : ∀ p ∈ primes, p.Prime ∧ size ^ l < p ∧ p ≤ size ^ (l + 1) ∧
    ∀ i : Fin m, ¬ (p : ℤ) ∣ (labelDP2 size K (pts i)).guard ∧
      ∀ j : Fin m, (p : ℤ) ∣ (labelDP2 size K (pts i)).det (labelDP2 size K (pts j))

namespace BatchDP2

variable {F : QuarticForm} {m K l n : ℕ}

def coord (w : BatchDP2 F m K l n) : Slot m → ℚ :=
  params w.size K w.pts

def last (w : BatchDP2 F m K l n) (i : Fin m) : ℚ :=
  wHeight (w.pts i) ℚ

lemma last_ne (w : BatchDP2 F m K l n) (i : Fin m) : w.last i ≠ 0 := by
  dsimp [last, wHeight]
  have hy : ((w.pts i) 2 : ℚ) ≠ 0 := by exact_mod_cast (w.chart i).y_ne
  have hw3 : ((w.pts i) 3 : ℚ) ≠ 0 := by exact_mod_cast (w.chart i).last
  exact div_ne_zero hy (pow_ne_zero 2 hw3)

def modulus (w : BatchDP2 F m K l n) : ℕ :=
  ∏ p ∈ w.primes, p

def parameter (w : BatchDP2 F m K l n) : ℕ :=
  w.size ^ (2 * K + 1)

lemma parameter_eq (w : BatchDP2 F m K l n) : w.coord none = (w.parameter : ℚ) := by
  simp [coord, params, CubicSurfaces.slope, parameter]

lemma parameter_pos (w : BatchDP2 F m K l n) : 0 < w.parameter :=
  pow_pos (lt_of_lt_of_le (by decide) w.pos) _

lemma modulus_pos (w : BatchDP2 F m K l n) : 0 < w.modulus :=
  prod_pos fun p hp => (w.good p hp).1.pos

lemma log_modulus (w : BatchDP2 F m K l n) :
    (n : ℝ) * l * log w.size ≤ log w.modulus := by
  have hp : 0 < w.size := lt_of_lt_of_le (by decide) w.pos
  have he : (w.size ^ l) ^ n ≤ w.modulus := by
    calc
      (w.size ^ l) ^ n = ∏ _p ∈ w.primes, w.size ^ l := by rw [prod_const, w.card]
      _ ≤ w.modulus := prod_le_prod fun p h => (w.good p h).2.1.le
  have hh := log_le_log (show (0 : ℝ) < ((w.size ^ l) ^ n : ℕ) by positivity)
    (Nat.cast_le.mpr he)
  rw [Nat.cast_pow, Nat.cast_pow, log_pow, log_pow, ← mul_assoc] at hh
  exact hh

lemma coprime (w : BatchDP2 F m K l n) (i : Fin m) :
    IsCoprime (w.modulus : ℤ) ((w.pts i 3) * (w.pts i 2)) := by
  rw [modulus, Nat.cast_prod]
  exact IsCoprime.prod_left fun p hp =>
    (Nat.prime_iff_prime_int.mp (w.good p hp).1).coprime_iff_not_dvd.mpr
      ((w.good p hp).2.2.2 i).1

lemma divides (w : BatchDP2 F m K l n) (i j : Fin m) :
    (w.modulus : ℤ) ∣ (labelDP2 w.size K (w.pts i)).det (labelDP2 w.size K (w.pts j)) := by
  rw [modulus, Nat.cast_prod]
  apply prod_dvd_of_coprime _ (fun p hp => ((w.good p hp).2.2.2 i).2 j)
  exact fun p hp q hq hne => (Nat.coprime_primes (w.good p hp).1
    (w.good q hq).1 |>.mpr hne).isCoprime

end BatchDP2

def FewDP2 (F : QuarticForm) (K l n : ℕ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ s : Finset Point, WeightedSeparated s →
    (∀ x ∈ s, ChartDP2 F (X ^ K) x) → #s < 2 * X ^ stock l n

private lemma tuple_exists_dp2 {F : QuarticForm} (h : F.IsHomogeneous 4)
    {m K l n : ℕ} (hl : budget n ≤ l) (hk : budget n + (K + 4) ≤ stock l n)
    (hn : ¬ FewDP2 F K l n) (b : ℕ) {p : MvPolynomial (Slot m) ℚ} (hp : p ≠ 0) :
    ∃ w : BatchDP2 F m K l n, b ≤ w.size ∧ eval w.coord p ≠ 0 := by
  obtain ⟨d, hd⟩ := subs_degree p
  have he := (extract_dp2 h hl hk d).and ((initial K hp).and
    ((eventually_ge_atTop b).and ((eventually_gt_atTop d).and (eventually_ge_atTop 3))))
  obtain ⟨X, hh, hX⟩ := ((not_eventually.mp hn).and_eventually he).exists
  push Not at hh
  obtain ⟨s, hsep, hs, hc⟩ := hh
  obtain ⟨h₁, ⟨a, ha, ha'⟩, hb, hX', hpos⟩ := hX
  obtain ⟨v, t, hv, hv', hsp, ht, hclose⟩ := h₁ s hsep hs hc
  obtain ⟨c, hc_eq, hc', hz⟩ := simultaneous hd ha' hv' hsp hX' univ
  choose u hu hu' using fun i => hz i (mem_univ i)
  let w : BatchDP2 F m K l n := ⟨X, u, t, hpos, fun i => hv _ (hu i), ht, by
    intro q hq
    obtain ⟨hq₁, hq₂, hq₃, he_q⟩ := hclose q hq
    exact ⟨hq₁, hq₂, hq₃, fun i => ⟨(he_q _ (hu i)).1, fun j => (he_q _ (hu i)).2 _ (hu j)⟩⟩⟩
  have hw : w.coord = c := by
    funext j
    match j with
    | none => exact (hc_eq.trans ha).symm
    | some (i, k) => exact (hu' i k).symm
  exact ⟨w, hb, hw.symm ▸ hc'⟩

def coordinatesDP2 {F : QuarticForm} {m K l n : ℕ} {ι : Type}
    (u : Ultrafilter ι) (w : ι → BatchDP2 F m K l n) (j : Slot m) : Limit u :=
  up u fun i => (w i).coord j

def extensionDP2 {F : QuarticForm} {m K l n : ℕ} {ι : Type}
    (u : Ultrafilter ι) (w : ι → BatchDP2 F m K l n) (j : Fin m) : Limit u :=
  up u fun i => (w i).last j

private lemma eval_up_dp2 {F : QuarticForm} {m K l n : ℕ} {ι : Type}
    (u : Ultrafilter ι) (w : ι → BatchDP2 F m K l n)
    (p : MvPolynomial (Slot m) ℚ) :
    aeval (coordinatesDP2 u w) p = up u (fun i => eval (w i).coord p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C, eval_C]
    exact ((up u).toRatAlgHom.commutes a).symm
  | add p r hp hr =>
    rw [map_add, hp, hr, ← map_add]
    exact congrArg (up u) (funext fun i => (map_add _ _ _).symm)
  | mul_X p j hp =>
    rw [map_mul, hp, aeval_X, coordinatesDP2, ← map_mul]
    exact congrArg (up u) (funext fun i => by simp)

private theorem few_of_limits_dp2 {F : QuarticForm} (h : F.IsHomogeneous 4)
    {m K l n : ℕ} (hl : budget n ≤ l) (hk : budget n + (K + 4) ≤ stock l n)
    (lim : ∀ {ι : Type} (u : Ultrafilter ι) (w : ι → BatchDP2 F m K l n),
      Tendsto (fun i => (w i).size) u atTop →
      AlgebraicIndependent ℚ (coordinatesDP2 u w) → False) :
    FewDP2 F K l n := by
  by_contra hn
  let ρ := {p : MvPolynomial (Slot m) ℚ // p ≠ 0}
  let κ := ℕ × Finset ρ
  let u : Ultrafilter κ := Ultrafilter.of atTop
  have ge (a : κ) : ∀ᶠ i in u, a ≤ i :=
    (eventually_ge_atTop a).filter_mono (Ultrafilter.of_le _)
  let g (i : κ) := ∏ p ∈ i.2, p.val
  have hg (i : κ) : g i ≠ 0 := prod_ne_zero_iff.mpr fun p _ => p.property
  choose w hw hw' using fun i : κ => tuple_exists_dp2 (m := m) h hl hk hn i.1 (hg i)
  apply lim u w
  · refine tendsto_atTop.2 fun k => ?_
    filter_upwards [ge (k, ∅)] with i hi
    exact hi.1.trans (hw i)
  refine algebraicIndependent_iff.mpr fun p hz => ?_
  by_contra hp
  rw [eval_up_dp2, up, Ultrafield.mk_eq_zero] at hz
  let r : ρ := ⟨p, hp⟩
  obtain ⟨i, hi, hpi⟩ := ((ge (0, {r})).and hz).exists
  apply hw' i
  rw [show g i = ∏ q ∈ i.2, q.val from rfl, map_prod]
  exact prod_eq_zero (hi.2 (mem_singleton_self r)) hpi

/-! ## Quadratic transcendence extension, three ordinary charts, and Kähler determinant -/

def baseLift {L : Type} [Field L] {m : ℕ} (z : Slot m → L) (i : Fin m) : Fin 3 → L :=
  ![z (some (i, 0)), z (some (i, 1)), 1]

def gradDP2 {L : Type} [Field L] {m : ℕ} (F : QuarticForm) (z : Slot m → L)
    (i : Fin m) (k : Fin 3) : L :=
  qValue (pderiv k F) (baseLift z i)

lemma BatchDP2.baseLift_eq {F : QuarticForm} {m K l n : ℕ}
    (w : BatchDP2 F m K l n) (i : Fin m) :
    baseLift w.coord i = baseFrame (w.pts i) ℚ := by
  rw [baseFrame_rat (w.pts i) (w.chart i).last]
  rfl

lemma map_baseLift {L E : Type} [Field L] [Field E] {m : ℕ}
    (z : Slot m → L) (i : Fin m) (φ : L →+* E) (k : Fin 3) :
    φ (baseLift z i k) = baseLift (φ ∘ z) i k := by
  fin_cases k <;> simp [baseLift]

lemma map_qValue {L E : Type} [Field L] [Field E] (G : QuarticForm)
    (u : Fin 3 → L) (φ : L →+* E) :
    φ (qValue G u) = qValue G (φ ∘ u) := by
  unfold qValue
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p j hp => simp only [map_mul, map_X, eval_X, hp, Function.comp_apply]

lemma map_gradDP2 {L E : Type} [Field L] [Field E] {m : ℕ} (F : QuarticForm)
    (z : Slot m → L) (i : Fin m) (k : Fin 3) (φ : L →+* E) :
    φ (gradDP2 F z i k) = gradDP2 F (φ ∘ z) i k := by
  unfold gradDP2
  rw [map_qValue, show φ ∘ baseLift z i = baseLift (φ ∘ z) i from funext (map_baseLift z i φ)]

lemma up_qValue {F : QuarticForm} {m K l n : ℕ} {ι : Type}
    (u : Ultrafilter ι) (w : ι → BatchDP2 F m K l n) (j : Fin m) (G : QuarticForm) :
    up u (fun i => qValue G (baseLift (w i).coord j)) =
      qValue G (baseLift (coordinatesDP2 u w) j) := by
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

structure ModelDP2 {L : Type} [Field L] [CharZero L] {m : ℕ}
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
    (hi : AlgebraicIndependent ℚ (coordinatesDP2 u w)) :
    ModelDP2 F (basePoints (coordinatesDP2 u w) (extensionDP2 u w))
      (otherPoints (coordinatesDP2 u w) (extensionDP2 u w)) := by
  let z := coordinatesDP2 u w
  let c := extensionDP2 u w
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
    dsimp [c, extensionDP2]
    rw [← map_pow]
    refine congrArg (up u) (funext fun i => ?_)
    rw [BatchDP2.baseLift_eq, ← onDP2_frame h ((w i).chart j).surface ℚ]
    rfl
  have hnz (j : Fin m) : otherPoints z c j ≠ 0 := by
    intro hz
    have hcz : c j = 0 := (congrArg φ hz).trans (map_zero φ)
    exact Ultrafield.mk_ne_zero.mpr (.of_forall fun i => (w i).last_ne j) hcz
  exact ⟨basis_property_dp2 (AlgebraicIndependent.of_comp E.val hi) (generate z c) he, he, hnz⟩

private lemma ModelDP2.implicit {L : Type} [Field L] [CharZero L] {m : ℕ}
    {F : QuarticForm} {z : Slot m → L} {c : Fin m → L}
    (s : ModelDP2 F z c) (δ : Derivation ℚ L L) (i : Fin m) :
    δ (c i) = (δ (z (some (i, 0))) * gradDP2 F z i 0 +
      δ (z (some (i, 1))) * gradDP2 F z i 1) / (2 * c i) := by
  let u4 : Vec L := ![z (some (i, 0)), z (some (i, 1)), 0, 1]
  have hu4_eq : qValue F (baseLift z i) = value (liftQuartic F) u4 := by
    rw [value_liftQuartic]
    congr 1
    ext k
    fin_cases k <;> rfl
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
def ordinaryDP2 {L : Type} [Field L] (k : Fin 3) (a b c : L) : Fin 2 → L :=
  ![![b, c], ![a, c], ![a ^ 2 / c, b ^ 2 / c]] k

/-- Relative logarithmic Jacobian against `(da ∧ db) / c`. -/
def ratioDP2 {L : Type} [Field L] (k : Fin 3) (a b c : L) (g : Fin 3 → L) : L :=
  ![-g 0 / (2 * b * c), g 1 / (2 * a * c), g 2 / (a * b * c)] k

lemma ordinaryDP2_ne {L : Type} [Field L] {a b c : L}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (k : Fin 3) (j : Fin 2) :
    ordinaryDP2 k a b c j ≠ 0 := by
  fin_cases k <;> fin_cases j <;> simp [ordinaryDP2, ha, hb, hc]

lemma ratioDP2_ne {L : Type} [Field L] [CharZero L] {a b c : L} {g : Fin 3 → L}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {k : Fin 3} (hg : g k ≠ 0) :
    ratioDP2 k a b c g ≠ 0 := by
  rcases k with ⟨_ | _ | _ | k, hk⟩
  · exact div_ne_zero (neg_ne_zero.mpr hg) (mul_ne_zero (mul_ne_zero two_ne_zero hb) hc)
  · exact div_ne_zero hg (mul_ne_zero (mul_ne_zero two_ne_zero ha) hc)
  · exact div_ne_zero hg (mul_ne_zero (mul_ne_zero ha hb) hc)
  · omega

lemma ordinaryDP2_const {L : Type} [Field L] [CharZero L] {a b c : L}
    (δ : Derivation ℚ L L) (ha : δ a = 0) (hb : δ b = 0) (hc : δ c = 0)
    (k : Fin 3) (j : Fin 2) :
    logDer δ (ordinaryDP2 k a b c j) = 0 := by
  fin_cases k <;> fin_cases j <;>
    simp [logDer, ordinaryDP2, Derivation.leibniz_div, Derivation.leibniz_pow, ha, hb, hc]

lemma ordinaryDP2_det {L : Type} [Field L] [CharZero L] {a b c : L} {g : Fin 3 → L}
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

abbrev ModeDP2 (m : ℕ) := Option (Fin m → Fin 3)

def pairDP2 {L : Type} [Field L] {m : ℕ} [NeZero m] (z : Slot m → L) (c : Fin m → L)
    (i : Fin m) : ModeDP2 m → Fin 2 → L
  | none => ![CubicSurfaces.shear z i, z (some (i, 1))]
  | some k => ordinaryDP2 (k i) (z (some (i, 0))) (z (some (i, 1))) (c i)

def localJacDP2 {L : Type} [Field L] {m : ℕ} [NeZero m] (F : QuarticForm)
    (z : Slot m → L) (c : Fin m → L) (i : Fin m) : ModeDP2 m → L
  | none => c i / (CubicSurfaces.shear z i * z (some (i, 1)))
  | some k => ratioDP2 (k i) (z (some (i, 0))) (z (some (i, 1))) (c i) (gradDP2 F z i)

def functionsDP2 {L : Type} [Field L] {m : ℕ} [NeZero m] (z : Slot m → L) (c : Fin m → L)
    (a : ModeDP2 m) : Slot m → L
  | none => z none
  | some (i, j) => pairDP2 z c i a j

def jacDP2 {L : Type} [Field L] {m : ℕ} [NeZero m] (F : QuarticForm)
    (z : Slot m → L) (c : Fin m → L) (a : ModeDP2 m) : L :=
  (z none)⁻¹ * ∏ i : Fin m, localJacDP2 F z c i a / c i

def ValidDP2 {L : Type} [Field L] {m : ℕ} (F : QuarticForm) (z : Slot m → L) :
    ModeDP2 m → Prop
  | none => True
  | some k => ∀ i : Fin m, gradDP2 F z i (k i) ≠ 0

private lemma ModelDP2.available {L : Type} [Field L] [CharZero L] {m : ℕ} [NeZero m]
    {F : QuarticForm} {z : Slot m → L} {c : Fin m → L}
    (s : ModelDP2 F z c) {a : ModeDP2 m} (ha : ValidDP2 F z a) :
    (∀ j : Slot m, functionsDP2 z c a j ≠ 0) ∧ jacDP2 F z c a ≠ 0 := by
  have hn := s.basis.1.ne_zero
  have hs (i : Fin m) : CubicSurfaces.shear z i ≠ 0 := shear_ne s.basis i
  constructor
  · rintro (_ | ⟨i, j⟩)
    · exact hn none
    cases a with
    | none =>
      fin_cases j
      · exact hs i
      · exact hn (some (i, 1))
    | some k =>
      exact ordinaryDP2_ne (hn (some (i, 0))) (hn (some (i, 1))) (s.nz i) (k i) j
  · refine mul_ne_zero (inv_ne_zero (hn none)) (prod_ne_zero_iff.mpr fun i _ =>
      div_ne_zero ?_ (s.nz i))
    cases a with
    | none => exact div_ne_zero (s.nz i) (mul_ne_zero (hs i) (hn (some (i, 1))))
    | some k =>
      exact ratioDP2_ne (hn (some (i, 0))) (hn (some (i, 1))) (s.nz i) (ha i)

private lemma ModelDP2.area_eq {L : Type} [Field L] [CharZero L] {m : ℕ} [NeZero m]
    {F : QuarticForm} {z : Slot m → L} {c : Fin m → L}
    (s : ModelDP2 F z c) (h : F.IsHomogeneous 4) (i : Fin m) (a : ModeDP2 m) :
    area (pd s.basis i 0) (pd s.basis i 1) (pairDP2 z c i a) =
      localJacDP2 F z c i a / c i := by
  have hn := s.basis.1.ne_zero
  cases a with
  | none =>
    simp [pairDP2, area, logDer, pd_shear, pd_entry, localJacDP2]
    have := s.nz i
    field_simp
  | some k =>
    rw [pairDP2, localJacDP2]
    apply ordinaryDP2_det _ _ _ _ _ _ _ _ _
      (hn (some (i, 0))) (hn (some (i, 1))) (s.nz i) (k i)
    · simp [pd_entry]
    · simp [pd_entry]
    · simp [pd_entry]
    · simp [pd_entry]
    · rw [s.implicit]
      simp [pd_entry]
    · rw [s.implicit]
      simp [pd_entry]
    · have he := euler_quartic_val h (baseLift z i)
      rw [Fin.sum_univ_three, ← s.equation i] at he
      simpa [baseLift, gradDP2] using he

private lemma ModelDP2.off_block {L : Type} [Field L] [CharZero L] {m : ℕ} [NeZero m]
    {F : QuarticForm} {z : Slot m → L} {c : Fin m → L}
    (s : ModelDP2 F z c) (a : ModeDP2 m) (i k : Fin m) (hlt : k < i) (j r : Fin 2) :
    logDer (pd s.basis i j) (pairDP2 z c k a r) = 0 := by
  have hk := hlt.ne
  have hi : 0 ≠ i := (Fin.zero_le k).trans_lt hlt |>.ne
  cases a with
  | none =>
    by_cases hz : k = 0 <;> fin_cases r <;>
      simp [pairDP2, logDer, CubicSurfaces.shear, hz, linear, Derivation.leibniz,
        pd_entry, hk, hi]
  | some f =>
    rw [pairDP2]
    apply ordinaryDP2_const
    · simp [pd_entry, hk]
    · simp [pd_entry, hk]
    · rw [s.implicit]
      simp [pd_entry, hk]

private theorem ModelDP2.determinant {L : Type} [Field L] [CharZero L] {m : ℕ} [NeZero m]
    {F : QuarticForm} {z : Slot m → L} {c : Fin m → L}
    (s : ModelDP2 F z c) (h : F.IsHomogeneous 4) (a : ModeDP2 m) :
    jacDP2 F z c a =
      (kaehlerBasis s.basis).det (fun j => dlog ℚ (functionsDP2 z c a j)) := by
  symm
  let b := kaehlerBasis s.basis
  let A := b.toMatrix (fun j => dlog ℚ (functionsDP2 z c a j))
  change A.det = _
  have h₁ (i : Fin m) (j : Fin 2) : A (some (i, j)) none = 0 := by
    rw [show A (some (i, j)) none = _ from jac_entry _ _ _ _, functionsDP2, logDer]
    simp [b, deriv_apply]
  have h₂ (i : Fin m) (j : Fin 2) (k : Fin m) (r : Fin 2) (hl : k < i) :
      A (some (i, j)) (some (k, r)) = 0 := by
    dsimp [A]
    rw [jac_entry]
    exact s.off_block a i k hl j r
  rw [det_blocks h₁ h₂, jacDP2]
  refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun i _ => ?_)
  · dsimp [A]
    rw [jac_entry, functionsDP2, logDer]
    simp [b, deriv_apply]
  · unfold blockDet
    dsimp [A]
    simp only [jac_entry]
    exact s.area_eq h i a
/-! ## Ultraproduct transfer, relative Jacobian inequality, and placewise balance -/

private def scaleDP2 {F : QuarticForm} {m K l n : ℕ} {ι : Type}
    (w : ι → BatchDP2 F m K l n) (i : ι) : ℝ :=
  Real.log (w i).size

private lemma tendsto_scaleDP2 {F : QuarticForm} {m K l n : ℕ} {ι : Type}
    {u : Ultrafilter ι} {w : ι → BatchDP2 F m K l n}
    (ht : Tendsto (fun i => (w i).size) u atTop) :
    Tendsto (scaleDP2 w) u atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht)

private lemma cheap_dp2 {F : QuarticForm} (h : F.IsHomogeneous 4)
    {m K l n : ℕ} {ι : Type} {u : Ultrafilter ι} {w : ι → BatchDP2 F m K l n}
    (ht : Tendsto (fun i => (w i).size) u atTop) :
    ∀ a : generated (coordinatesDP2 u w) (extensionDP2 u w),
      ∃ C, ∀ᶠ i in u, height (a.val.rep i) ≤ C * scaleDP2 w i := by
  let S : Subfield (Limit u) := Ultrafield.bddHeight (tendsto_scaleDP2 ht)
  let T : IntermediateField ℚ (Limit u) := S.toIntermediateField (fun q => by simp)
  have he {d : ℕ} (z : ι → ℤ) (hz : ∀ i, (z i).natAbs ≤ (w i).size ^ d) :
      up u (fun i => (z i : ℚ)) ∈ S := by
    apply Ultrafield.mk_mem_bddHeight.mpr
    exact ⟨d, .of_forall fun i => int_height (le_trans (by decide) (w i).pos) (hz i)⟩
  have hbase_mem (j : Fin m) (k : Fin 2) :
      up u (fun i => proj ((w i).pts j) k) ∈ S := by
    have hg0 := he (fun i => (w i).pts j (ax k)) (fun i => by
      fin_cases k
      · exact ((w i).chart j).small 0
      · exact ((w i).chart j).small 1)
    have hg3 := he (fun i => (w i).pts j 3) (fun i => ((w i).chart j).small 2)
    have hm := S.mul_mem hg0 (S.inv_mem hg3)
    rw [up, ← Ultrafield.mk_inv, ← map_mul, Pi.mul_def] at hm
    convert hm using 1
    refine congrArg (up u) (funext fun i => ?_)
    fin_cases k <;> simp [proj, frame, ax, div_eq_mul_inv]
  have hlast_mem (j : Fin m) : extensionDP2 u w j ∈ S := by
    have hg2 := he (d := 2 * K + quarticSumCoeff F) (fun i => (w i).pts j 2) (fun i => by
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
              rw [← pow_mul, ← pow_add]; congr 1; ring)
    have hg3 := he (fun i => (w i).pts j 3) (fun i => ((w i).chart j).small 2)
    have hm := S.mul_mem hg2 (S.inv_mem (S.mul_mem hg3 hg3))
    rw [up, ← map_mul, ← Ultrafield.mk_inv, ← map_mul] at hm
    convert hm using 1
    refine congrArg (up u) (funext fun i => ?_)
    simp [BatchDP2.last, wHeight, sq, div_eq_mul_inv]
  have hi : generated (coordinatesDP2 u w) (extensionDP2 u w) ≤ T := by
    refine adjoin_le_iff.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨j, rfl⟩
      match j with
      | none =>
        exact he (d := 2 * K + 1) (fun i => CubicSurfaces.slope (w i).size K)
          (fun _ => by simp [CubicSurfaces.slope])
      | some (j, k) => exact hbase_mem j k
    · rintro _ ⟨j, rfl⟩
      exact hlast_mem j
  exact fun a => Ultrafield.mem_bddHeight.mp (show a.val ∈ S from hi a.property)

private def incomeDP2 {F : QuarticForm} {m K l n : ℕ} [NeZero m]
    (w : BatchDP2 F m K l n) (v : Place ℚ) (a : ModeDP2 m) : ℝ :=
  v.weight * (Real.log (v.abv (jacDP2 F w.coord w.last a)) -
    penalty v (functionsDP2 w.coord w.last a))

private def EstimateDP2 {F : QuarticForm} {m K l n : ℕ} [NeZero m]
    (w : BatchDP2 F m K l n) : Prop :=
  ∀ sel : Place ℚ → ModeDP2 m, (∀ v, ValidDP2 F w.coord (sel v)) →
    (∑ᶠ v, incomeDP2 w v (sel v)) ≤ Real.log w.size

private structure CleanDP2 {F : QuarticForm} {m K l n : ℕ} [NeZero m]
    (w : BatchDP2 F m K l n) : Prop where
  base : ∀ j : Slot m, w.coord j ≠ 0
  shear : ∀ i : Fin m, CubicSurfaces.shear w.coord i ≠ 0

private lemma supply_dp2 {F : QuarticForm} (h : F.IsHomogeneous 4)
    {m K l n : ℕ} [NeZero m] {ι : Type}
    {u : Ultrafilter ι} {w : ι → BatchDP2 F m K l n}
    (ht : Tendsto (fun i => (w i).size) u atTop)
    (hi : AlgebraicIndependent ℚ (coordinatesDP2 u w)) :
    ∀ᶠ i in u, CleanDP2 (w i) ∧ EstimateDP2 (w i) := by
  let z0 := coordinatesDP2 u w
  let c0 := extensionDP2 u w
  let E := generated z0 c0
  let φ : E →+* Limit u := E.val.toRingHom
  let z := basePoints z0 c0
  let c := otherPoints z0 c0
  have : Algebra.EssFiniteType ℚ E := fin_generated z0 c0
  have s : ModelDP2 F z c := model_dp2 h hi
  have hzval (j : Slot m) : up u (fun i => (w i).coord j) = φ (z j) := rfl
  have hcval (j : Fin m) : up u (fun i => (w i).last j) = φ (c j) := rfl
  have hgval (j : Fin m) (k : Fin 3) :
      up u (fun i => gradDP2 F (w i).coord j k) = φ (gradDP2 F z j k) := by
    rw [map_gradDP2]
    exact up_qValue u w j (pderiv k F)
  have hshearval (j : Fin m) :
      up u (fun i => CubicSurfaces.shear (w i).coord j) = φ (CubicSurfaces.shear z j) := by
    have he (k : Fin m) : up u (fun i => linear (w i).coord k) = φ (linear z k) := by
      unfold linear
      rw [map_add φ, map_mul φ, ← hzval, ← hzval, ← hzval, ← map_mul, ← map_add]
      rfl
    by_cases hj : j = 0
    · simpa [CubicSurfaces.shear, hj] using hzval (some (0, 0))
    simp only [CubicSurfaces.shear, ite_eq_right_iff.mpr (fun e => (hj e).elim),
      map_sub φ, ← he, ← map_sub]
    rfl
  have hfval (a : ModeDP2 m) (j : Slot m) :
      up u (fun i => functionsDP2 (w i).coord (w i).last a j) =
        φ (functionsDP2 z c a j) := by
    rcases j with _ | ⟨j, k⟩
    · exact hzval none
    cases a with
    | none =>
      fin_cases k
      · exact hshearval j
      · exact hzval (some (j, 1))
    | some f =>
      simp only [functionsDP2, pairDP2]
      generalize f j = r
      fin_cases r <;> fin_cases k <;>
        simp [ordinaryDP2, sq, div_eq_mul_inv, through_mul, through_inv, hzval, hcval]
  have hlocalval (a : ModeDP2 m) (j : Fin m) :
      up u (fun i => localJacDP2 F (w i).coord (w i).last j a) =
        φ (localJacDP2 F z c j a) := by
    cases a with
    | none =>
      simp [localJacDP2, div_eq_mul_inv, through_mul, through_inv, hshearval, hzval, hcval]
    | some f =>
      simp only [localJacDP2]
      generalize f j = r
      have h2_up : up u (fun _ : ι => (2 : ℚ)) = φ 2 :=
        (map_ofNat (up u) 2).trans (map_ofNat φ 2).symm
      fin_cases r <;>
        simp [ratioDP2, div_eq_mul_inv, through_mul, through_inv, through_neg,
          hzval, hcval, hgval, h2_up]
  have hjval (a : ModeDP2 m) :
      up u (fun i => jacDP2 F (w i).coord (w i).last a) = φ (jacDP2 F z c a) := by
    simp only [jacDP2, div_eq_mul_inv, through_mul, through_inv, through_prod,
      hzval, hlocalval, hcval, map_prod, map_mul, map_inv₀]
  have hvalid : ∀ᶠ i in u, ∀ a : ModeDP2 m, ValidDP2 F (w i).coord a → ValidDP2 F z a := by
    have he : ∀ᶠ i in u, ∀ j k, gradDP2 F z j k = 0 → gradDP2 F (w i).coord j k = 0 := by
      refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
      by_cases hg0 : gradDP2 F z j k = 0
      · have h' := Ultrafield.mk_eq_zero.mp ((hgval j k).trans (by rw [hg0, map_zero]))
        exact h'.mono fun _ e _ => e
      · exact .of_forall fun _ h' => (hg0 h').elim
    filter_upwards [he] with i hi_g a ha
    cases a with
    | none => trivial
    | some k => exact fun j hg0 => ha j (hi_g j (k j) hg0)
  let A := {a : ModeDP2 m // ValidDP2 F z a}
  have : Nonempty A := ⟨⟨none, trivial⟩⟩
  have hm (a : A) := s.available a.property
  have cost : NegligibleFieldCost u (scaleDP2 w) (fun _ => ℚ) :=
    ⟨fun _ => 1, fun _ => zero_lt_one,
      fun _ => (tendsto_scaleDP2 ht).eventually (eventually_ge_atTop _)⟩
  have hJ := relativeJacobianBound (F := fun _ => ℚ) (E := fun _ => ℚ)
    (rep_eval φ) ⟨1, fun _ => (Module.finrank_self ℚ).le⟩
    (tendsto_scaleDP2 ht) cost (cheap_dp2 h ht)
    (kaehlerBasis s.basis) (fun a : A => functionsDP2 z c a.val) (fun a => (hm a).1)
    (fun a => jacDP2 F z c a.val) (fun a => s.determinant h a.val) (fun a => (hm a).2)
    zero_lt_one
  have he_f := eventually_all.mpr fun a => eventually_all.mpr fun j =>
    Ultrafield.mk_eq_iff.mp (hfval a j)
  have he_j := eventually_all.mpr fun a => Ultrafield.mk_eq_iff.mp (hjval a)
  have hest : ∀ᶠ i in u, EstimateDP2 (w i) := by
    filter_upwards [hJ, hvalid, he_f, he_j] with i hJ hv hef hej sel hsel
    specialize hJ (fun v => ⟨sel v, hv _ (hsel v)⟩)
    rw [charge_self, zero_add, one_mul] at hJ
    have hh (a : ModeDP2 m) :
        functionsDP2 (w i).coord (w i).last a =
          fun j => (φ (functionsDP2 z c a j)).rep i := funext (hef a)
    simp only [incomeDP2, hej, hh]
    exact hJ
  have hc_ne : ∀ᶠ i in u, ∀ j, (w i).coord j ≠ 0 :=
    eventually_all.mpr fun j => Ultrafield.mk_ne_zero.mp (hi.ne_zero j)
  have hs_ne : ∀ᶠ i in u, ∀ j, CubicSurfaces.shear (w i).coord j ≠ 0 := by
    refine eventually_all.mpr fun j => Ultrafield.mk_ne_zero.mp ?_
    rw [show (Ultrafield.mk (u := u) fun i => CubicSurfaces.shear (w i).coord j) = _ from
      hshearval j]
    exact (map_ne_zero_iff φ φ.injective).mpr (shear_ne s.basis j)
  filter_upwards [hc_ne, hs_ne, hest] with i hc_i hs_i he_i
  exact ⟨⟨hc_i, hs_i⟩, he_i⟩

private theorem few_of_estimate_dp2 {F : QuarticForm} (h : F.IsHomogeneous 4)
    {m K l n : ℕ} [NeZero m] (hl : budget n ≤ l) (hk : budget n + (K + 4) ≤ stock l n)
    (e : ∃ X₀, ∀ w : BatchDP2 F m K l n, X₀ ≤ w.size → CleanDP2 w → EstimateDP2 w → False) :
    FewDP2 F K l n := by
  apply few_of_limits_dp2 (m := m) h hl hk
  intro ι u w ht hi
  obtain ⟨X₀, h₀⟩ := e
  obtain ⟨i, hx, hc, he⟩ :=
    ((ht.eventually (eventually_ge_atTop X₀)).and (supply_dp2 h ht hi)).exists
  exact h₀ (w i) hx hc he

/-! ## Local ordinary and special costs and the product-formula balance -/

open SquarefreeBoxes (contribution contribution_mean contribution_fin contribution_inf
  ord ord_nat step_le_ord unit_coprime int_le)

private def archLoss (F : QuarticForm) : ℝ :=
  log (2 * (quarticSumCoeff F : ℝ))

private def baselineDP2 {F : QuarticForm} {m K l n : ℕ} (E : LossDP2 F)
    (w : BatchDP2 F m K l n) (v : Place ℚ) (i : Fin m) : ℝ :=
  log (v.abv (w.pts i 3)) - arch v (K * log w.size) - E.e v - arch v (archLoss F)

private lemma normalize_dp2 {X K : ℕ} (v : Place ℚ) {x : Point}
    (hb : BaseSmall (X ^ K) x) (hw : x 3 ≠ 0) :
    ∃ t : ℚ, t ≠ 0 ∧ log (v.abv (x 3)) - arch v (K * log X) ≤ log (v.abv t) ∧
      UnitBox3 v (fun j => t * baseFrame x ℚ j) ∧
      ∃ r : Fin 3, v.abv (t * baseFrame x ℚ r) = 1 := by
  obtain ⟨r, _, hr⟩ := exists_max_image univ
    (fun j : Fin 3 => v.abv (x (baseIdx j))) univ_nonempty
  have hw' : (x 3 : ℚ) ≠ 0 := by exact_mod_cast hw
  have hr_pos : 0 < v.abv (x (baseIdx r)) :=
    (v.abv.pos hw').trans_le (hr 2 (mem_univ 2))
  have hr0 : (x (baseIdx r) : ℚ) ≠ 0 :=
    fun hh => hr_pos.ne' (by rw [hh, map_zero])
  have he (j : Fin 3) :
      ((x 3 : ℚ) / (x (baseIdx r) : ℚ)) * baseFrame x ℚ j =
        (x (baseIdx j) : ℚ) / (x (baseIdx r) : ℚ) := by
    unfold baseFrame
    field_simp
  refine ⟨(x 3 : ℚ) / (x (baseIdx r) : ℚ), div_ne_zero hw' hr0, ?_, ?_, r, ?_⟩
  · rw [map_div₀, log_div (v.abv.pos hw').ne' hr_pos.ne']
    exact sub_le_sub_left (log_int_le v _ (by exact_mod_cast hr0) (hb r)) _
  · intro j
    dsimp only
    rw [he, map_div₀]
    exact (div_le_one hr_pos).mpr (hr j (mem_univ j))
  · rw [he, div_self hr0, map_one]

private lemma denom_penalty_dp2 (F : QuarticForm) (v : Place ℚ)
    {a b c t : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (ht : t ≠ 0)
    (hu : UnitBox3 v ![t * a, t * b, t])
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
  have hdenom_ne : denom ≠ 0 := by
    fin_cases k <;> simp [denom, hA, hB₁, hC, hD]
  have hratio_eq :
      v.abv (ratioDP2 k a b c (fun j => qValue (pderiv j F) ![a, b, 1])) =
        v.abv (t * (t ^ 3 * qValue (pderiv k F) ![a, b, 1]) / denom) := by
    fin_cases k
    · dsimp [ratioDP2, denom, A, B₁, C, D]
      rw [show -qValue (pderiv 0 F) ![a, b, 1] / (2 * b * c) =
          -(qValue (pderiv 0 F) ![a, b, 1] / (2 * b * c)) by ring, v.abv.map_neg]
      congr 1
      field_simp [ht, hb, hc]
    · dsimp [ratioDP2, denom, A, B₁, C, D]
      congr 1
      field_simp [ht, ha, hc]
    · dsimp [ratioDP2, denom, A, B₁, C, D]
      congr 1
      field_simp [ht, ha, hb, hc]
  refine ⟨hdenom_ne, hratio_eq, ?_⟩
  cases v with
  | inf w =>
    have hpen0 : penalty (Place.inf w) (ordinaryDP2 k a b c) = 0 := by
      have hle := penalty_le (Place.inf w) (ordinaryDP2 k a b c)
      have hnn := penalty_nonneg (Place.inf w) (ordinaryDP2 k a b c)
      have hst : step (Place.inf w) = 0 := rfl
      linarith
    rw [hpen0, zero_add, arch_eq (by simp [Place.IsInf]), archLoss]
    have hA_le : (Place.inf w).abv A ≤ 1 := hu 0
    have hB_le : (Place.inf w).abv B₁ ≤ 1 := hu 1
    have hD_le : (Place.inf w).abv D ≤ 1 := hu 2
    have hC_le : (Place.inf w).abv C ≤ (quarticSumCoeff F : ℝ) := by
      have hsq := quartic_unitBox_inf_le F w hu
      rw [← hC_sq, map_pow] at hsq
      have hnn1 : 0 ≤ (Place.inf w).abv C := (Place.inf w).abv.nonneg C
      have hnn2 : (0 : ℝ) ≤ quarticSumCoeff F := Nat.cast_nonneg _
      nlinarith
    have h2_abv : (Place.inf w).abv (2 : ℚ) = 2 := by
      rw [AbcCounting.at_infinity]
      norm_num
    have hq_ge1 : (1 : ℝ) ≤ quarticSumCoeff F := by
      exact_mod_cast quarticSumCoeff_pos F
    have hdenom_le : (Place.inf w).abv denom ≤ 2 * (quarticSumCoeff F : ℝ) := by
      fin_cases k
      · change (Place.inf w).abv (2 * B₁ * C * D) ≤ 2 * (quarticSumCoeff F : ℝ)
        rw [(Place.inf w).abv.map_mul, (Place.inf w).abv.map_mul,
          (Place.inf w).abv.map_mul, h2_abv]
        calc
          2 * (Place.inf w).abv B₁ * (Place.inf w).abv C * (Place.inf w).abv D
              ≤ 2 * 1 * (quarticSumCoeff F : ℝ) * 1 := by
                gcongr
          _ = 2 * (quarticSumCoeff F : ℝ) := by ring
      · change (Place.inf w).abv (2 * A * C * D) ≤ 2 * (quarticSumCoeff F : ℝ)
        rw [(Place.inf w).abv.map_mul, (Place.inf w).abv.map_mul,
          (Place.inf w).abv.map_mul, h2_abv]
        calc
          2 * (Place.inf w).abv A * (Place.inf w).abv C * (Place.inf w).abv D
              ≤ 2 * 1 * (quarticSumCoeff F : ℝ) * 1 := by
                gcongr
          _ = 2 * (quarticSumCoeff F : ℝ) := by ring
      · change (Place.inf w).abv (A * B₁ * C) ≤ 2 * (quarticSumCoeff F : ℝ)
        rw [(Place.inf w).abv.map_mul, (Place.inf w).abv.map_mul]
        calc
          (Place.inf w).abv A * (Place.inf w).abv B₁ * (Place.inf w).abv C
              ≤ 1 * 1 * (quarticSumCoeff F : ℝ) := by
                gcongr
          _ ≤ 2 * (quarticSumCoeff F : ℝ) := by linarith
    exact log_le_log ((Place.inf w).abv.pos hdenom_ne) hdenom_le
  | fin w =>
    rw [arch_eq_zero (by simp [Place.IsInf])]
    have hA_le : w.abv A ≤ 1 := hu 0
    have hB_le : w.abv B₁ ≤ 1 := hu 1
    have hD_le : w.abv D ≤ 1 := hu 2
    have h2_le : w.abv (2 : ℚ) ≤ 1 := SquarefreeBoxes.int_le w 2
    have hC_le : w.abv C ≤ 1 := by
      have hsq := quartic_unitBox_fin_le F w hu
      rw [← hC_sq, map_pow] at hsq
      have hnn : 0 ≤ w.abv C := w.abv.nonneg C
      nlinarith
    have hdenom_le1 : w.abv denom ≤ 1 := by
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
    by_cases hlt : w.abv denom < 1
    · have hpen : penalty w.place (ordinaryDP2 k a b c) ≤ -log (w.abv denom) := by
        refine (penalty_le w.place _).trans ?_
        rw [step_eq_log]
        exact AbcCounting.log_step_le w hdenom_ne hlt
      change penalty w.place (ordinaryDP2 k a b c) + log (w.abv denom) ≤ 0
      linarith
    · have hdenom_eq1 : w.abv denom = 1 := le_antisymm hdenom_le1 (not_lt.mp hlt)
      have factor_one {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
          (hx1 : x ≤ 1) (hy1 : y ≤ 1) (hxy : x * y = 1) :
          x = 1 ∧ y = 1 := by
        refine ⟨le_antisymm hx1 ?_, le_antisymm hy1 ?_⟩
        · by_contra h'
          have : x * y < 1 :=
            (mul_le_of_le_one_right hx hy1).trans_lt (not_le.mp h')
          linarith
        · by_contra h'
          have : x * y < 1 :=
            (mul_le_of_le_one_left hy hx1).trans_lt (not_le.mp h')
          linarith
      have hunit_ord : ∀ j : Fin 2, w.abv (ordinaryDP2 k a b c j) = 1 := by
        fin_cases k
        · have heq : w.abv (2 * B₁ * C * D) = 1 := hdenom_eq1
          rw [map_mul, map_mul, map_mul] at heq
          have ⟨h123, hD1⟩ := factor_one (by positivity) (w.abv.nonneg _)
            ((mul_le_of_le_one_right (by positivity) hC_le).trans
              ((mul_le_of_le_one_right (by positivity) hB_le).trans h2_le)) hD_le heq
          have ⟨h12, hC1⟩ := factor_one (by positivity) (w.abv.nonneg _)
            ((mul_le_of_le_one_right (by positivity) hB_le).trans h2_le) hC_le h123
          have ⟨_, hB1⟩ := factor_one (w.abv.nonneg _) (w.abv.nonneg _) h2_le hB_le h12
          intro j
          fin_cases j
          · change w.abv b = 1
            rw [show b = B₁ / D by dsimp [B₁, D]; field_simp [ht], map_div₀, hB1, hD1, div_one]
          · change w.abv c = 1
            rw [show c = C / D ^ 2 by dsimp [C, D]; field_simp [ht], map_div₀, map_pow,
              hC1, hD1, one_pow, div_one]
        · have heq : w.abv (2 * A * C * D) = 1 := hdenom_eq1
          rw [map_mul, map_mul, map_mul] at heq
          have ⟨h123, hD1⟩ := factor_one (by positivity) (w.abv.nonneg _)
            ((mul_le_of_le_one_right (by positivity) hC_le).trans
              ((mul_le_of_le_one_right (by positivity) hA_le).trans h2_le)) hD_le heq
          have ⟨h12, hC1⟩ := factor_one (by positivity) (w.abv.nonneg _)
            ((mul_le_of_le_one_right (by positivity) hA_le).trans h2_le) hC_le h123
          have ⟨_, hA1⟩ := factor_one (w.abv.nonneg _) (w.abv.nonneg _) h2_le hA_le h12
          intro j
          fin_cases j
          · change w.abv a = 1
            rw [show a = A / D by dsimp [A, D]; field_simp [ht], map_div₀, hA1, hD1, div_one]
          · change w.abv c = 1
            rw [show c = C / D ^ 2 by dsimp [C, D]; field_simp [ht], map_div₀, map_pow,
              hC1, hD1, one_pow, div_one]
        · have heq : w.abv (A * B₁ * C) = 1 := hdenom_eq1
          rw [map_mul, map_mul] at heq
          have ⟨h12, hC1⟩ := factor_one (by positivity) (w.abv.nonneg _)
            ((mul_le_of_le_one_right (by positivity) hB_le).trans hA_le) hC_le heq
          have ⟨hA1, hB1⟩ := factor_one (w.abv.nonneg _) (w.abv.nonneg _) hA_le hB_le h12
          intro j
          fin_cases j
          · change w.abv (a ^ 2 / c) = 1
            rw [show a ^ 2 / c = A ^ 2 / C by dsimp [A, C]; field_simp [ht],
              map_div₀, map_pow, hA1, hC1, one_pow, div_one]
          · change w.abv (b ^ 2 / c) = 1
            rw [show b ^ 2 / c = B₁ ^ 2 / C by dsimp [B₁, C]; field_simp [ht],
              map_div₀, map_pow, hB1, hC1, one_pow, div_one]
      change penalty w.place (ordinaryDP2 k a b c) + log (w.abv denom) ≤ 0
      rw [penalty_of_unit hunit_ord, hdenom_eq1, log_one, add_zero]

private lemma CleanDP2.ordinary_bound {F : QuarticForm} {m K l n : ℕ} [NeZero m]
    {w : BatchDP2 F m K l n} (s : CleanDP2 w) (h : F.IsHomogeneous 4)
    (E : LossDP2 F) (v : Place ℚ) (i : Fin m) :
    ∃ k : Fin 3, gradDP2 F w.coord i k ≠ 0 ∧
      baselineDP2 E w v i + penalty v (pairDP2 w.coord w.last i (some fun _ => k)) ≤
        log (v.abv (ratioDP2 k (w.coord (some (i, 0))) (w.coord (some (i, 1)))
          (w.last i) (gradDP2 F w.coord i))) := by
  let a := w.coord (some (i, 0))
  let b := w.coord (some (i, 1))
  let c := w.last i
  obtain ⟨t, ht, ht', hu, r, hr1⟩ := normalize_dp2 v (w.chart i).small (w.chart i).last
  have hbf : (fun j : Fin 3 => t * baseFrame (w.pts i) ℚ j) = ![t * a, t * b, t] := by
    rw [← w.baseLift_eq i]
    ext j
    fin_cases j <;> simp [baseLift, a, b]
  rw [hbf] at hu
  rw [congrFun hbf r] at hr1
  obtain ⟨k, hk⟩ := E.bound v ![t * a, t * b, t] hu ⟨r, hr1⟩
  have hscale_g : qValue (pderiv k F) ![t * a, t * b, t] =
      t ^ 3 * gradDP2 F w.coord i k := by
    have h1 := qValue_scale (h.pderiv (i := k)) (baseLift w.coord i) t
    have hvec : (fun j : Fin 3 => t * baseLift w.coord i j) = ![t * a, t * b, t] := by
      ext j
      fin_cases j <;> simp [baseLift, a, b]
    rw [hvec] at h1
    exact h1
  rw [hscale_g] at hk
  have hp_pos : 0 < v.abv (t ^ 3 * gradDP2 F w.coord i k) := (exp_pos _).trans_le hk
  have hgk_ne : gradDP2 F w.coord i k ≠ 0 :=
    fun hz => hp_pos.ne' (by rw [hz, mul_zero, map_zero])
  have hC_sq : (t ^ 2 * c) ^ 2 = qValue F ![t * a, t * b, t] := by
    have h1 := qValue_scale h (baseLift w.coord i) t
    have h2 : qValue F (baseLift w.coord i) = c ^ 2 := by
      rw [w.baseLift_eq i, ← onDP2_frame h (w.chart i).surface ℚ]
      rfl
    have hvec : (fun j : Fin 3 => t * baseLift w.coord i j) = ![t * a, t * b, t] := by
      ext j; fin_cases j <;> simp [baseLift, a, b]
    rw [← hvec, h1, h2]
    ring
  obtain ⟨hdenom_ne, hratio_eq, hpen_le⟩ :=
    denom_penalty_dp2 F v (s.base (some (i, 0))) (s.base (some (i, 1)))
      (w.last_ne i) ht hu hC_sq k
  change v.abv (ratioDP2 k a b c (gradDP2 F w.coord i)) =
    v.abv (t * (t ^ 3 * gradDP2 F w.coord i k) / _) at hratio_eq
  refine ⟨k, hgk_ne, ?_⟩
  change baselineDP2 E w v i + penalty v (ordinaryDP2 k a b c) ≤
    log (v.abv (ratioDP2 k a b c (gradDP2 F w.coord i)))
  rw [hratio_eq, map_div₀,
    log_div (v.abv.pos (mul_ne_zero ht (mul_ne_zero (pow_ne_zero 3 ht) hgk_ne))).ne'
      (v.abv.pos hdenom_ne).ne',
    map_mul, log_mul (v.abv.pos ht).ne' hp_pos.ne']
  have hlog_gk : -E.e v ≤ log (v.abv (t ^ 3 * gradDP2 F w.coord i k)) :=
    (le_log_iff_exp_le hp_pos).mpr hk
  dsimp [baselineDP2]
  linarith

private lemma parameter_cost_dp2 {F : QuarticForm} {m K l n : ℕ}
    (w : BatchDP2 F m K l n) (v : Place ℚ) :
    0 ≤ contribution w.parameter v ∧
      (v.abv (w.coord none) ≠ 1 → step v ≤ contribution w.parameter v) := by
  rw [w.parameter_eq]
  cases v with
  | inf w' =>
    rw [contribution_inf]
    exact ⟨le_rfl, fun _ => le_rfl⟩
  | fin w' =>
    change 0 ≤ contribution w.parameter w'.place ∧
      (_ → step w'.place ≤ contribution w.parameter w'.place)
    rw [contribution_fin]
    exact ⟨ord_nat w' _, step_le_ord w' w.parameter_pos⟩

private lemma function_cost_dp2 {F : QuarticForm} {m K l n : ℕ} [NeZero m]
    (w : BatchDP2 F m K l n) (v : Place ℚ) (a : ModeDP2 m) :
    penalty v (functionsDP2 w.coord w.last a) ≤
      contribution w.parameter v + ∑ i : Fin m, penalty v (pairDP2 w.coord w.last i a) := by
  have hp := parameter_cost_dp2 w v
  have hn (i : Fin m) (_ : i ∈ (univ : Finset (Fin m))) :=
    penalty_nonneg v (pairDP2 w.coord w.last i a)
  unfold penalty
  split
  · exact add_nonneg hp.1 (sum_nonneg hn)
  next h =>
    push Not at h
    obtain ⟨_ | ⟨i, j⟩, hj⟩ := h
    · exact (hp.2 hj).trans (le_add_of_nonneg_right (sum_nonneg hn))
    refine le_trans ?_ ((single_le_sum hn (mem_univ i)).trans (le_add_of_nonneg_left hp.1))
    have hh : ¬ ∀ j, v.abv (pairDP2 w.coord w.last i a j) = 1 := fun h => hj (h j)
    simp [penalty, hh]

private lemma CleanDP2.ordinary_sum {F : QuarticForm} {m K l n : ℕ} [NeZero m]
    {w : BatchDP2 F m K l n} (s : CleanDP2 w) (h : F.IsHomogeneous 4)
    (E : LossDP2 F) (v : Place ℚ) :
    ∃ a : ModeDP2 m, ValidDP2 F w.coord a ∧
      -contribution w.parameter v + (∑ i : Fin m, baselineDP2 E w v i) +
        penalty v (functionsDP2 w.coord w.last a) ≤
          ∑ i : Fin m, log (v.abv (localJacDP2 F w.coord w.last i a)) := by
  choose k hk hl using s.ordinary_bound h E v
  refine ⟨some k, hk, ?_⟩
  have hb : ∑ i : Fin m, (baselineDP2 E w v i + penalty v (pairDP2 w.coord w.last i (some k))) ≤
      ∑ i : Fin m, log (v.abv (localJacDP2 F w.coord w.last i (some k))) :=
    sum_le_sum fun i _ => hl i
  rw [sum_add_distrib] at hb
  linarith only [hb, function_cost_dp2 w v (some k)]

private lemma BatchDP2.units_fin {F : QuarticForm} {m K l n : ℕ}
    (w : BatchDP2 F m K l n) (v : FinPlace ℚ) (hv : v.abv w.modulus ≠ 1) (i : Fin m) :
    v.abv (w.pts i 3) = 1 ∧ v.abv (w.pts i 2) = 1 ∧ v.abv (w.last i) = 1 := by
  have h3 : v.abv (w.pts i 3) = 1 := unit_coprime v (w.coprime i).of_mul_right_left hv
  have h2 : v.abv (w.pts i 2) = 1 := unit_coprime v (w.coprime i).of_mul_right_right hv
  refine ⟨h3, h2, ?_⟩
  dsimp [BatchDP2.last, wHeight]
  rw [map_div₀, map_pow, h2, h3, one_pow, div_one]

private lemma BatchDP2.proj_bound_fin {F : QuarticForm} {m K l n : ℕ}
    (w : BatchDP2 F m K l n) (v : FinPlace ℚ) (hv : v.abv w.modulus ≠ 1)
    (i : Fin m) (j : Fin 2) :
    v.abv (w.coord (some (i, j))) ≤ 1 := by
  fin_cases j <;> simp [BatchDP2.coord, params, proj, frame, (w.units_fin v hv i).1, int_le v]

private lemma BatchDP2.shear_eq {F : QuarticForm} {m K l n : ℕ} [NeZero m]
    (w : BatchDP2 F m K l n) {i : Fin m} (hi : i ≠ 0) :
    CubicSurfaces.shear w.coord i =
      ((labelDP2 w.size K (w.pts i)).det (labelDP2 w.size K (w.pts 0)) : ℚ) /
        ((w.pts i 3 : ℚ) * (w.pts 0 3 : ℚ)) := by
  have h₁ : (w.pts i 3 : ℚ) ≠ 0 := by exact_mod_cast (w.chart i).last
  have h₂ : (w.pts 0 3 : ℚ) ≠ 0 := by exact_mod_cast (w.chart 0).last
  unfold CubicSurfaces.shear
  simp only [hi, ite_false]
  dsimp [linear, BatchDP2.coord, params, proj, frame]
  rw [labelDP2_det_expand]
  dsimp [cross, zeroTwo]
  push_cast
  field_simp
  ring

private lemma BatchDP2.shear_bound_fin {F : QuarticForm} {m K l n : ℕ} [NeZero m]
    (w : BatchDP2 F m K l n) (v : FinPlace ℚ) (hv : v.abv w.modulus ≠ 1) (i : Fin m) :
    v.abv (CubicSurfaces.shear w.coord i) ≤ if i = 0 then 1 else v.abv w.modulus := by
  split_ifs with hi
  · simp only [CubicSurfaces.shear, hi, ite_true]
    exact w.proj_bound_fin v hv 0 0
  · rw [w.shear_eq hi, map_div₀, map_mul, (w.units_fin v hv i).1, (w.units_fin v hv 0).1,
      one_mul, div_one]
    obtain ⟨z, hz⟩ := w.divides i 0
    rw [hz, Int.cast_mul, Int.cast_natCast, map_mul]
    exact mul_le_of_le_one_right (v.abv.nonneg _) (int_le v z)

private lemma CleanDP2.special_sum {F : QuarticForm} {m K l n : ℕ} [NeZero m]
    {w : BatchDP2 F m K l n} (s : CleanDP2 w) (v : FinPlace ℚ)
    (hv : v.abv w.modulus ≠ 1) :
    ((m : ℝ) - 2) * ord v.place w.modulus +
      penalty v.place (functionsDP2 w.coord w.last none) ≤
        ∑ i : Fin m, log (v.abv (localJacDP2 F w.coord w.last i none)) := by
  have hterm (i : Fin m) :
      (if i = 0 then (0 : ℝ) else ord v.place w.modulus) ≤
        log (v.abv (localJacDP2 F w.coord w.last i none)) := by
    have hp := v.abv.pos (mul_ne_zero (s.shear i) (s.base (some (i, 1))))
    have hb : v.abv (CubicSurfaces.shear w.coord i * w.coord (some (i, 1))) ≤
        if i = 0 then 1 else v.abv w.modulus := by
      rw [map_mul]
      exact (mul_le_of_le_one_right (v.abv.nonneg _) (w.proj_bound_fin v hv i 1)).trans
        (w.shear_bound_fin v hv i)
    rw [localJacDP2, map_div₀, (w.units_fin v hv i).2.2, one_div, log_inv]
    refine le_trans ?_ (neg_le_neg (log_le_log hp hb))
    split <;> simp [ord, FinPlace.place]
  have hp := (penalty_le v.place (functionsDP2 w.coord w.last none)).trans
    (step_le_ord v w.modulus_pos hv)
  refine le_trans ?_ (sum_le_sum (s := univ) fun i _ => hterm i)
  have he (i : Fin m) : (if i = 0 then (0 : ℝ) else ord v.place w.modulus) =
      ord v.place w.modulus - if i = 0 then ord v.place w.modulus else 0 := by
    split <;> simp
  simp only [he, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_eq', mem_univ, ite_true]
  linarith

private lemma CleanDP2.select {F : QuarticForm} {m K l n : ℕ} [NeZero m]
    {w : BatchDP2 F m K l n} (s : CleanDP2 w) (h : F.IsHomogeneous 4)
    (E : LossDP2 F) (v : Place ℚ) :
    ∃ a : ModeDP2 m, ValidDP2 F w.coord a ∧
      ((m : ℝ) - 2) * contribution w.modulus v - contribution w.parameter v +
        (∑ i : Fin m, baselineDP2 E w v i) +
          penalty v (functionsDP2 w.coord w.last a) ≤
            ∑ i : Fin m, log (v.abv (localJacDP2 F w.coord w.last i a)) := by
  by_cases hc : contribution w.modulus v = 0
  · rw [hc, mul_zero, zero_sub]
    exact s.ordinary_sum h E v
  cases v with
  | inf v => exact (hc (contribution_inf v _)).elim
  | fin v =>
    have hv : v.abv w.modulus ≠ 1 := by
      intro he
      apply hc
      rw [show Place.fin v = v.place from rfl, contribution_fin, ord,
        show v.place.abv = v.abv from rfl, he, log_one, neg_zero]
    refine ⟨none, trivial, ?_⟩
    have hu : ∑ i : Fin m, baselineDP2 E w v.place i ≤ 0 := by
      refine sum_nonpos fun i _ => ?_
      rw [baselineDP2, arch_eq_zero (by simp [Place.IsInf, FinPlace.place]),
        arch_eq_zero (by simp [Place.IsInf, FinPlace.place]),
        show v.place.abv = v.abv from rfl, (w.units_fin v hv i).1, log_one,
        sub_zero, sub_zero]
      exact sub_nonpos.mpr (E.nonneg _)
    rw [show Place.fin v = v.place from rfl, contribution_fin]
    refine le_trans ?_ (s.special_sum v hv)
    exact add_le_add_left ((add_le_of_nonpos_right hu).trans
      (sub_le_self _ (parameter_cost_dp2 w v.place).1)) _

private lemma CleanDP2.functions_ne {F : QuarticForm} {m K l n : ℕ} [NeZero m]
    {w : BatchDP2 F m K l n} (s : CleanDP2 w) (a : ModeDP2 m) (j : Slot m) :
    functionsDP2 w.coord w.last a j ≠ 0 := by
  rcases j with _ | ⟨i, j⟩
  · exact s.base none
  cases a with
  | none =>
    fin_cases j
    · exact s.shear i
    · exact s.base (some (i, 1))
  | some k =>
    exact ordinaryDP2_ne (s.base (some (i, 0))) (s.base (some (i, 1)))
      (w.last_ne i) (k i) j

private lemma CleanDP2.local_ne {F : QuarticForm} {m K l n : ℕ} [NeZero m]
    {w : BatchDP2 F m K l n} (s : CleanDP2 w)
    {a : ModeDP2 m} (ha : ValidDP2 F w.coord a) (i : Fin m) :
    localJacDP2 F w.coord w.last i a ≠ 0 := by
  cases a with
  | none => exact div_ne_zero (w.last_ne i) (mul_ne_zero (s.shear i) (s.base (some (i, 1))))
  | some k =>
    exact ratioDP2_ne (s.base (some (i, 0))) (s.base (some (i, 1))) (w.last_ne i) (ha i)

private lemma CleanDP2.log_jac {F : QuarticForm} {m K l n : ℕ} [NeZero m]
    {w : BatchDP2 F m K l n} (s : CleanDP2 w) (v : Place ℚ)
    {a : ModeDP2 m} (ha : ValidDP2 F w.coord a) :
    log (v.abv (jacDP2 F w.coord w.last a)) =
      -log (v.abv (w.coord none)) +
        ((∑ i : Fin m, log (v.abv (localJacDP2 F w.coord w.last i a))) -
          ∑ i : Fin m, log (v.abv (w.last i))) := by
  have hn (i : Fin m) (_ : i ∈ (univ : Finset (Fin m))) :=
    (v.abv.pos (div_ne_zero (s.local_ne ha i) (w.last_ne i))).ne'
  rw [jacDP2, map_mul, map_prod,
    log_mul (v.abv.pos (inv_ne_zero (s.base none))).ne' (prod_ne_zero_iff.mpr hn),
    map_inv₀, log_inv, log_prod hn, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [map_div₀, log_div (v.abv.pos (s.local_ne ha i)).ne' (v.abv.pos (w.last_ne i)).ne']

private def balanceFnDP2 {F : QuarticForm} {m K l n : ℕ} (E : LossDP2 F)
    (w : BatchDP2 F m K l n) (v : Place ℚ) : ℝ :=
  ((m : ℝ) - 2) * contribution w.modulus v - contribution w.parameter v +
    (∑ i : Fin m, baselineDP2 E w v i) - log (v.abv (w.coord none)) -
      ∑ i : Fin m, log (v.abv (w.last i))

private lemma balance_mean_dp2 {F : QuarticForm} {m K l n : ℕ}
    (E : LossDP2 F) (w : BatchDP2 F m K l n) :
    HasMean (balanceFnDP2 E w) (((m : ℝ) - 2) * log w.modulus - log w.parameter +
      m * (0 - K * log w.size - mean E.e - archLoss F)) := by
  have hb (i : Fin m) : HasMean (fun v => baselineDP2 E w v i)
      (0 - K * log w.size - mean E.e - archLoss F) :=
    (((hasMean_log (P := Place ℚ) (w.pts i 3 : ℚ)).sub (hasMean_arch _)).sub
      E.light.hasMean).sub (hasMean_arch _)
  have hh := (((((contribution_mean w.modulus).const_mul ((m : ℝ) - 2)).sub
    (contribution_mean w.parameter)).add (hasMean_sum (s := univ)
      (f := fun i v => baselineDP2 E w v i)
      (m := fun _ => 0 - (K : ℝ) * log w.size - mean E.e - archLoss F)
      (fun i _ => hb i))).sub (hasMean_log (w.coord none))).sub
        (hasMean_sum (s := univ)
          (f := fun i v => log (v.abv (w.last i)))
          (m := fun _ => 0)
          (fun i _ => hasMean_log _))
  unfold balanceFnDP2
  simpa only [abv_place, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_zero, sub_zero] using hh

private lemma CleanDP2.balance_bound {F : QuarticForm} {m K l n : ℕ} [NeZero m]
    {w : BatchDP2 F m K l n} (s : CleanDP2 w) (h : F.IsHomogeneous 4)
    (E : LossDP2 F) (he : EstimateDP2 w) :
    ((m : ℝ) - 2) * log w.modulus - log w.parameter +
      m * (0 - K * log w.size - mean E.e - archLoss F) ≤ log w.size := by
  choose sel ha hl using s.select h E
  let g (v : Place ℚ) := log (v.abv (jacDP2 F w.coord w.last (sel v))) -
    penalty v (functionsDP2 w.coord w.last (sel v))
  have hg : HasMean g (mean g) := by
    refine ⟨(light_place _).mpr ?_, rfl⟩
    exact (finiteSupport_log (jacDP2 F w.coord w.last) sel).sub
      (finiteSupport_penalty s.functions_ne sel)
  refine ((balance_mean_dp2 E w).le hg ?_).trans (he sel ha)
  intro v
  unfold g balanceFnDP2
  rw [s.log_jac v (ha v)]
  linarith only [hl v]

/-! ## Parameter scales, chart bound, and global weighted-projective theorem -/

private lemma chart_few_dp2 {F : QuarticForm} {m K l n : ℕ} [NeZero m]
    (h : F.IsHomogeneous 4) (hs : SmoothQuartic F)
    (hl : budget n ≤ l) (hk : budget n + (K + 4) ≤ stock l n)
    (hm : 2 ≤ m)
    (gain : (m : ℝ) * K + 2 * K + 3 ≤ (m - 2 : ℝ) * n * l) :
    FewDP2 F K l n := by
  obtain ⟨E⟩ := hs.loss
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X₀, h₀⟩ := eventually_atTop.1
    (ht.eventually (eventually_gt_atTop ((m : ℝ) * (mean E.e + archLoss F))))
  refine few_of_estimate_dp2 (m := m) h hl hk ⟨X₀, ?_⟩
  intro w hX s he
  have hh := s.balance_bound h E he
  rw [BatchDP2.parameter, Nat.cast_pow, log_pow] at hh
  push_cast at hh
  have hx : (m : ℝ) * (mean E.e + archLoss F) < log w.size := h₀ _ hX
  have hy : 0 ≤ log w.size := log_nonneg (by
    exact_mod_cast (show 1 ≤ w.size from le_trans (by decide) w.pos))
  have hz : (2 : ℝ) ≤ m := by exact_mod_cast hm
  linarith only [hh, hx, mul_le_mul_of_nonneg_right gain hy,
    mul_le_mul_of_nonneg_left w.log_modulus (sub_nonneg.mpr hz)]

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

private lemma choose_scale_dp2 {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r * widthDP2 r ∧
      (↑(stock (widthDP2 r) (r + 1)) : ℝ) ≤ (1 + ε) * ↑(r * widthDP2 r) := by
  obtain ⟨r, hr⟩ := exists_nat_gt (7 / ε)
  have he := (div_lt_iff₀ hε).mp hr
  have hp : 0 < r := by
    exact_mod_cast (show (0 : ℝ) < r from (by positivity : (0 : ℝ) < 7 / ε).trans hr)
  have hw : r + 5 ≤ widthDP2 r := by unfold widthDP2; omega
  refine ⟨r, Nat.mul_pos hp (by omega), ?_⟩
  have hw' : (r : ℝ) + 5 ≤ widthDP2 r := by exact_mod_cast hw
  unfold stock
  push_cast
  linarith only [hw', mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg (α := ℝ) (widthDP2 r))]

def ChartBoundDP2 (F : QuarticForm) (ε C : ℝ) : Prop :=
  ∀ B : ℕ, 0 < B → ∀ s : Finset Point, WeightedSeparated s →
    (∀ x ∈ s, ChartDP2 F B x) → (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε)

private lemma FewDP2.bound {F : QuarticForm} {K l n : ℕ} {ε : ℝ}
    (hf : FewDP2 F K l n) (hk : 0 < K) (he : (stock l n : ℝ) ≤ (1 + ε) * K) :
    ∃ C : ℝ, 0 < C ∧ ChartBoundDP2 F ε C := by
  obtain ⟨X₀, h₀⟩ := eventually_atTop.1 hf
  refine ⟨2 * ((X₀ : ℝ) + 2) ^ stock l n, by positivity, ?_⟩
  intro B hB s hsep hs
  let R := (B : ℝ) ^ ((K : ℝ)⁻¹)
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hr : 1 ≤ R := one_le_rpow hb (by positivity)
  let X := X₀ + ⌈R⌉₊
  have hb' : B ≤ X ^ K := by
    have hX : R ≤ (X : ℝ) := (Nat.le_ceil R).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
    have hu := pow_le_pow_left₀ (by linarith : 0 ≤ R) hX K
    rw [show R ^ K = B from rpow_inv_natCast_pow (Nat.cast_nonneg _) hk.ne',
      ← Nat.cast_pow] at hu
    exact_mod_cast hu
  have hX : (X : ℝ) ≤ ((X₀ : ℝ) + 2) * R := by
    unfold X
    rw [Nat.cast_add]
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ R),
      mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) X₀)]
  have hs' (x : Point) (hx : x ∈ s) : ChartDP2 F (X ^ K) x :=
    { hs x hx with small := fun i => ((hs x hx).small i).trans hb' }
  have hh : (#s : ℝ) ≤ 2 * (X : ℝ) ^ stock l n := by
    exact_mod_cast (h₀ X (Nat.le_add_right _ _) s hsep hs').le
  refine hh.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hX _)
    (by norm_num : (0 : ℝ) ≤ 2)).trans ?_)
  rw [mul_pow, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold R
  rw [← rpow_mul_natCast (Nat.cast_nonneg _)]
  exact rpow_le_rpow_of_exponent_le hb
    ((inv_mul_le_iff₀ (by positivity : (0 : ℝ) < K)).mpr (by rwa [mul_comm (K : ℝ)]))

theorem chart_bound_dp2 {F : QuarticForm} (h : F.IsHomogeneous 4)
    (hs : SmoothQuartic F) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ChartBoundDP2 F ε C := by
  obtain ⟨r, hk, he⟩ := choose_scale_dp2 hε
  exact (scales_dp2 h hs r).bound hk he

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
theorem manin_degree_two_upper {F : QuarticForm} (h : F.IsHomogeneous 4)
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

end TruthMines.DelPezzoDegreeTwo
