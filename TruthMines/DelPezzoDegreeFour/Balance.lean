import TruthMines.DelPezzoDegreeFour.CurveBound

/-!
# Relative-Jacobian balance and Manin's upper exponent for degree-four del Pezzo surfaces

We combine the uniform auxiliary curve bound `curve_bound_dp4` (covering all irreducible
plane curves `p ∈ ℚ[U, V]` of degree `≤ d`, including lines `deg p = 1`) with the
multi-prime congruence sieve and the relative logarithmic Jacobian inequality
(`TruthMines.Core.NumberTheory.Vojta.Unbounded.RelativeJacobian`) on the function field of
`X^m` over `ℚ`:

* Relative to the horizontal frame `(da_i, db_i)` on `X = V(Q₁, Q₂) ⊂ ℙ⁴` (`u₄ = 1`,
  `M₂₃(u) ≠ 0`), the `10` ordinary logarithmic coordinate charts `ordinaryDP4 α u`
  indexed by `α = (j, k)` (`0 ≤ j < k ≤ 4`, dropping coordinates `j` and `k` and dividing
  the first two retained coordinates `u_{r₀}, u_{r₁}` by the third `u_{r₂}`) satisfy
  `area D₀ D₁ (ordinaryDP4 α u) = (-1)^(j + k + 1) M_{jk}(u) / (u_{r₀} u_{r₁} u_{r₂} M₂₃(u))`.
* Rescaling `(a_i, b_i, c_{1,i}, c_{2,i}, 1)` at each place `v` of `ℚ` by
  `t = x₄ / x_{r_max}` places `A = t u` on the `5`-variable `v`-adic unit sphere with
  `Q₁(A) = Q₂(A) = 0`. Since `deg M_{jk} = 2` while `denom = A_{r₀} A_{r₁} A_{r₂}` is homogeneous
  of degree `3` in `t`, `|ratioDP4 α|_v = |t|_v |M_{jk}(A)|_v / |denom|_v`, leaving the exact
  anticanonical factor `|t|_v` (`-K_X = O_X(1)`) with `penalty + log |denom|_v ≤ 0` at every
  place (zero archimedean loss).
* Summing the sheared gains across `n = r + 1` primes `p ∣ M` (`X^ℓ < p ≤ X^{ℓ + 1}`) against
  the relative Jacobian bound contradicts the product formula for `X` large and proves
  `N_U(B) ≤ C B^{1 + ε}` unconditionally for every smooth del Pezzo surface of degree `4`
  over `ℚ`.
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

namespace TruthMines.DelPezzoDegreeFour

/-! ## Generic congruent batches and ultrafilter limits -/

abbrev Samples5 (m : ℕ) := Fin m → Point5

structure BatchDP4 (Q₁ Q₂ : QuadricForm) (m K l n : ℕ) where
  size : ℕ
  pts : Samples5 m
  primes : Finset ℕ
  pos : 3 ≤ size
  chart : ∀ i : Fin m, ChartDP4 Q₁ Q₂ (size ^ K) (pts i)
  card : #primes = n
  good : ∀ p ∈ primes, p.Prime ∧ size ^ l < p ∧ p ≤ size ^ (l + 1) ∧
    ∀ i : Fin m, ¬ (p : ℤ) ∣ (labelDP4 Q₁ Q₂ size K (pts i)).guard ∧
      ∀ j : Fin m,
        (p : ℤ) ∣ (labelDP4 Q₁ Q₂ size K (pts i)).det (labelDP4 Q₁ Q₂ size K (pts j))

namespace BatchDP4

variable {Q₁ Q₂ : QuadricForm} {m K l n : ℕ}

def coord (w : BatchDP4 Q₁ Q₂ m K l n) : Slot m → ℚ :=
  params w.size K (fun i => packBase (w.pts i))

def c1 (w : BatchDP4 Q₁ Q₂ m K l n) (i : Fin m) : ℚ :=
  frame5 (w.pts i) ℚ 2

def c2 (w : BatchDP4 Q₁ Q₂ m K l n) (i : Fin m) : ℚ :=
  frame5 (w.pts i) ℚ 3

def m23 (w : BatchDP4 Q₁ Q₂ m K l n) (i : Fin m) : ℚ :=
  q5Value (jacMinorPoly Q₁ Q₂ 2 3) (frame5 (w.pts i) ℚ)

lemma m23_ne (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2)
    (w : BatchDP4 Q₁ Q₂ m K l n) (i : Fin m) :
    w.m23 i ≠ 0 := by
  dsimp [m23]
  rw [cast_scale5 (jacMinorPoly_isHomogeneous h₁ h₂ 2 3)]
  have hw4 : ((w.pts i) 4 : ℚ) ≠ 0 := by exact_mod_cast (w.chart i).last
  exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hw4)) (by exact_mod_cast (w.chart i).minor23)

def modulus (w : BatchDP4 Q₁ Q₂ m K l n) : ℕ :=
  ∏ p ∈ w.primes, p

def parameter (w : BatchDP4 Q₁ Q₂ m K l n) : ℕ :=
  w.size ^ (2 * K + 1)

lemma parameter_eq (w : BatchDP4 Q₁ Q₂ m K l n) : w.coord none = (w.parameter : ℚ) := by
  simp [coord, params, CubicSurfaces.slope, parameter]

lemma parameter_pos (w : BatchDP4 Q₁ Q₂ m K l n) : 0 < w.parameter :=
  pow_pos (lt_of_lt_of_le (by decide) w.pos) _

lemma modulus_pos (w : BatchDP4 Q₁ Q₂ m K l n) : 0 < w.modulus :=
  prod_pos fun p hp => (w.good p hp).1.pos

lemma log_modulus (w : BatchDP4 Q₁ Q₂ m K l n) :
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

lemma coprime (w : BatchDP4 Q₁ Q₂ m K l n) (i : Fin m) :
    IsCoprime (w.modulus : ℤ)
      ((w.pts i 4) * eval (w.pts i) (jacMinorPoly Q₁ Q₂ 2 3)) := by
  rw [modulus, Nat.cast_prod]
  exact IsCoprime.prod_left fun p hp =>
    (Nat.prime_iff_prime_int.mp (w.good p hp).1).coprime_iff_not_dvd.mpr
      ((w.good p hp).2.2.2 i).1

lemma divides (w : BatchDP4 Q₁ Q₂ m K l n) (i j : Fin m) :
    (w.modulus : ℤ) ∣
      (labelDP4 Q₁ Q₂ w.size K (w.pts i)).det (labelDP4 Q₁ Q₂ w.size K (w.pts j)) := by
  rw [modulus, Nat.cast_prod]
  apply prod_dvd_of_coprime _ (fun p hp => ((w.good p hp).2.2.2 i).2 j)
  exact fun p hp q hq hne => (Nat.coprime_primes (w.good p hp).1
    (w.good q hq).1 |>.mpr hne).isCoprime

end BatchDP4

private lemma simultaneous_dp4 {m : ℕ} {p : MvPolynomial (Slot m) ℚ} {d X : ℕ}
    {a : Slot m → ℚ} (hd : ∀ a i, (subs a i p).totalDegree ≤ d) (ha : eval a p ≠ 0)
    {s : Finset Point5} (hs : 0 < #s) (hsp : Sparse proj5 d s X) (hX : d < X)
    (r : Finset (Fin m)) :
    ∃ b : Slot m → ℚ, b none = a none ∧ eval b p ≠ 0 ∧
      ∀ i ∈ r, ∃ x ∈ s, ∀ j, b (some (i, j)) = proj5 x j := by
  induction r using Finset.induction_on with
  | empty => exact ⟨a, rfl, ha, by simp⟩
  | @insert i r hi ih =>
    obtain ⟨b, hb, hb', hs'⟩ := ih
    have hg : subs b i p ≠ 0 := by
      intro he
      let z := fun j => b (some (i, j))
      have hu : update b i z = b := by
        funext q
        match q with
        | none => rfl
        | some (j, k) => by_cases h : j = i <;> simp [update, z, h]
      have h := subs_eval p b i z
      rw [hu, he, map_zero] at h
      exact hb' h.symm
    obtain ⟨x, hx, he⟩ := hsp.avoid hX hs _ hg (hd b i)
    rw [subs_eval] at he
    refine ⟨update b i (proj5 x), hb, he, fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl | hr
    · exact ⟨x, hx, fun _ => by simp [update]⟩
    have hn : j ≠ i := fun e => hi (e ▸ hr)
    obtain ⟨y, hy, hy'⟩ := hs' j hr
    exact ⟨y, hy, fun k => by simp [update, hn, hy']⟩

def FewDP4 (Q₁ Q₂ : QuadricForm) (K l n : ℕ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ s : Finset Point5, Separated5 s →
    (∀ x ∈ s, ChartDP4 Q₁ Q₂ (X ^ K) x) → #s < 25 * X ^ stock l n

private lemma tuple_exists_dp4 {Q₁ Q₂ : QuadricForm}
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2)
    {m K l n : ℕ} (hl : budget n ≤ l) (hk : budget n + (K + 3) ≤ stock l n)
    (hn : ¬ FewDP4 Q₁ Q₂ K l n) (b : ℕ) {p : MvPolynomial (Slot m) ℚ} (hp : p ≠ 0) :
    ∃ w : BatchDP4 Q₁ Q₂ m K l n, b ≤ w.size ∧ eval w.coord p ≠ 0 := by
  obtain ⟨d, hd⟩ := subs_degree p
  have he := (extract_dp4 h₁ h₂ hl hk d).and ((initial K hp).and
    ((eventually_ge_atTop b).and ((eventually_gt_atTop d).and (eventually_ge_atTop 3))))
  obtain ⟨X, hh, hX⟩ := ((not_eventually.mp hn).and_eventually he).exists
  push Not at hh
  obtain ⟨s, hsep, hs, hc⟩ := hh
  obtain ⟨h_ex, ⟨a, ha, ha'⟩, hb, hX', hpos⟩ := hX
  obtain ⟨v, t, hv, hv', hsp, ht, hclose⟩ := h_ex s hsep hs hc
  obtain ⟨c, hc_eq, hc', hz⟩ := simultaneous_dp4 hd ha' hv' hsp hX' univ
  choose u hu hu' using fun i => hz i (mem_univ i)
  let w : BatchDP4 Q₁ Q₂ m K l n := ⟨X, u, t, hpos, fun i => hv _ (hu i), ht, by
    intro q hq
    obtain ⟨hq₁, hq₂, hq₃, he_q⟩ := hclose q hq
    exact ⟨hq₁, hq₂, hq₃, fun i => ⟨(he_q _ (hu i)).1, fun j => (he_q _ (hu i)).2 _ (hu j)⟩⟩⟩
  have hw : w.coord = c := by
    funext j
    match j with
    | none => exact (hc_eq.trans ha).symm
    | some (i, k) =>
      change proj (packBase (u i)) k = c (some (i, k))
      rw [packBase_proj]
      exact (hu' i k).symm
  exact ⟨w, hb, hw.symm ▸ hc'⟩

def coordinatesDP4 {Q₁ Q₂ : QuadricForm} {m K l n : ℕ} {ι : Type}
    (u : Ultrafilter ι) (w : ι → BatchDP4 Q₁ Q₂ m K l n) (j : Slot m) : Limit u :=
  up u fun i => (w i).coord j

def ext1DP4 {Q₁ Q₂ : QuadricForm} {m K l n : ℕ} {ι : Type}
    (u : Ultrafilter ι) (w : ι → BatchDP4 Q₁ Q₂ m K l n) (j : Fin m) : Limit u :=
  up u fun i => (w i).c1 j

def ext2DP4 {Q₁ Q₂ : QuadricForm} {m K l n : ℕ} {ι : Type}
    (u : Ultrafilter ι) (w : ι → BatchDP4 Q₁ Q₂ m K l n) (j : Fin m) : Limit u :=
  up u fun i => (w i).c2 j

private lemma eval_up_dp4 {Q₁ Q₂ : QuadricForm} {m K l n : ℕ} {ι : Type}
    (u : Ultrafilter ι) (w : ι → BatchDP4 Q₁ Q₂ m K l n)
    (p : MvPolynomial (Slot m) ℚ) :
    aeval (coordinatesDP4 u w) p = up u (fun i => eval (w i).coord p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C, eval_C]
    exact ((up u).toRatAlgHom.commutes a).symm
  | add p r hp hr =>
    rw [map_add, hp, hr, ← map_add]
    exact congrArg (up u) (funext fun i => (map_add _ _ _).symm)
  | mul_X p j hp =>
    rw [map_mul, hp, aeval_X, coordinatesDP4, ← map_mul]
    exact congrArg (up u) (funext fun i => by simp)

private theorem few_of_limits_dp4 {Q₁ Q₂ : QuadricForm}
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2)
    {m K l n : ℕ} (hl : budget n ≤ l) (hk : budget n + (K + 3) ≤ stock l n)
    (lim : ∀ {ι : Type} (u : Ultrafilter ι) (w : ι → BatchDP4 Q₁ Q₂ m K l n),
      Tendsto (fun i => (w i).size) u atTop →
      AlgebraicIndependent ℚ (coordinatesDP4 u w) → False) :
    FewDP4 Q₁ Q₂ K l n := by
  by_contra hn
  let ρ := {p : MvPolynomial (Slot m) ℚ // p ≠ 0}
  let κ := ℕ × Finset ρ
  let u : Ultrafilter κ := Ultrafilter.of atTop
  have ge (a : κ) : ∀ᶠ i in u, a ≤ i :=
    (eventually_ge_atTop a).filter_mono (Ultrafilter.of_le _)
  let g (i : κ) := ∏ p ∈ i.2, p.val
  have hg (i : κ) : g i ≠ 0 := prod_ne_zero_iff.mpr fun p _ => p.property
  choose w hw hw' using fun i : κ => tuple_exists_dp4 (m := m) h₁ h₂ hl hk hn i.1 (hg i)
  apply lim u w
  · refine tendsto_atTop.2 fun k => ?_
    filter_upwards [ge (k, ∅)] with i hi
    exact hi.1.trans (hw i)
  refine algebraicIndependent_iff.mpr fun p hz => ?_
  by_contra hp
  rw [eval_up_dp4, up, Ultrafield.mk_eq_zero] at hz
  let r : ρ := ⟨p, hp⟩
  obtain ⟨i, hi, hpi⟩ := ((ge (0, {r})).and hz).exists
  apply hw' i
  rw [show g i = ∏ q ∈ i.2, q.val from rfl, map_prod]
  exact prod_eq_zero (hi.2 (mem_singleton_self r)) hpi

/-! ## Surface lifts, nonvanishing of normalized coordinates, and transcendence basis -/

def liftDP4 {L : Type} [Field L] {m : ℕ} (z : Slot m → L) (c₁ c₂ : Fin m → L)
    (i : Fin m) : Vec5 L :=
  ![z (some (i, 0)), z (some (i, 1)), c₁ i, c₂ i, 1]

def gradDP4 {L : Type} [Field L] {m : ℕ} (G : QuadricForm) (z : Slot m → L)
    (c₁ c₂ : Fin m → L) (i : Fin m) (k : Fin 5) : L :=
  q5Value (pderiv k G) (liftDP4 z c₁ c₂ i)

def minorDP4 {L : Type} [Field L] {m : ℕ} (Q₁ Q₂ : QuadricForm) (z : Slot m → L)
    (c₁ c₂ : Fin m → L) (i : Fin m) (j k : Fin 5) : L :=
  q5Value (jacMinorPoly Q₁ Q₂ j k) (liftDP4 z c₁ c₂ i)

lemma BatchDP4.liftDP4_eq {Q₁ Q₂ : QuadricForm} {m K l n : ℕ}
    (w : BatchDP4 Q₁ Q₂ m K l n) (i : Fin m) :
    liftDP4 w.coord w.c1 w.c2 i = frame5 (w.pts i) ℚ := by
  ext k
  fin_cases k
  · rfl
  · rfl
  · rfl
  · rfl
  · exact (frame5_last (w.pts i) ℚ (by exact_mod_cast (w.chart i).last)).symm

lemma map_liftDP4 {L E : Type} [Field L] [Field E] {m : ℕ}
    (z : Slot m → L) (c₁ c₂ : Fin m → L) (i : Fin m) (φ : L →+* E) (k : Fin 5) :
    φ (liftDP4 z c₁ c₂ i k) = liftDP4 (φ ∘ z) (φ ∘ c₁) (φ ∘ c₂) i k := by
  fin_cases k <;> simp [liftDP4]

lemma map_q5Value {L E : Type} [Field L] [Field E] (G : QuadricForm)
    (u : Vec5 L) (φ : L →+* E) :
    φ (q5Value G u) = q5Value G (φ ∘ u) := by
  unfold q5Value
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p j hp => simp only [map_mul, map_X, eval_X, hp, Function.comp_apply]

lemma map_gradDP4 {L E : Type} [Field L] [Field E] {m : ℕ} (G : QuadricForm)
    (z : Slot m → L) (c₁ c₂ : Fin m → L) (i : Fin m) (k : Fin 5) (φ : L →+* E) :
    φ (gradDP4 G z c₁ c₂ i k) = gradDP4 G (φ ∘ z) (φ ∘ c₁) (φ ∘ c₂) i k := by
  unfold gradDP4
  rw [map_q5Value, show φ ∘ liftDP4 z c₁ c₂ i = _ from funext (map_liftDP4 z c₁ c₂ i φ)]

lemma map_minorDP4 {L E : Type} [Field L] [Field E] {m : ℕ} (Q₁ Q₂ : QuadricForm)
    (z : Slot m → L) (c₁ c₂ : Fin m → L) (i : Fin m) (j k : Fin 5) (φ : L →+* E) :
    φ (minorDP4 Q₁ Q₂ z c₁ c₂ i j k) =
      minorDP4 Q₁ Q₂ (φ ∘ z) (φ ∘ c₁) (φ ∘ c₂) i j k := by
  unfold minorDP4
  rw [map_q5Value, show φ ∘ liftDP4 z c₁ c₂ i = _ from funext (map_liftDP4 z c₁ c₂ i φ)]

lemma up_liftDP4 {Q₁ Q₂ : QuadricForm} {m K l n : ℕ} {ι : Type}
    (u : Ultrafilter ι) (w : ι → BatchDP4 Q₁ Q₂ m K l n) (j : Fin m) (k : Fin 5) :
    up u (fun i => liftDP4 (w i).coord (w i).c1 (w i).c2 j k) =
      liftDP4 (coordinatesDP4 u w) (ext1DP4 u w) (ext2DP4 u w) j k := by
  fin_cases k
  · rfl
  · rfl
  · rfl
  · rfl
  · exact map_one (up u)

lemma up_q5Value {Q₁ Q₂ : QuadricForm} {m K l n : ℕ} {ι : Type}
    (u : Ultrafilter ι) (w : ι → BatchDP4 Q₁ Q₂ m K l n) (j : Fin m) (G : QuadricForm) :
    up u (fun i => q5Value G (liftDP4 (w i).coord (w i).c1 (w i).c2 j)) =
      q5Value G (liftDP4 (coordinatesDP4 u w) (ext1DP4 u w) (ext2DP4 u w) j) := by
  unfold q5Value
  induction G using MvPolynomial.induction_on with
  | C a =>
    simp only [map_C, eval_C, Int.coe_castRingHom]
    exact map_intCast (up u) a
  | add p r hp hr =>
    simp only [map_add, ← hp, ← hr]
    exact map_add (up u) _ _
  | mul_X p k hp =>
    simp only [map_mul, map_X, eval_X, ← hp, ← up_liftDP4]
    exact map_mul (up u) _ _

private def sliceBeta (G : QuadricForm) : Curve :=
  eval₂Hom (C.comp (Int.castRingHom ℚ)) ![X 0, X 1, 0, 0, 1] (pderiv 3 G)

private def sliceGamma (G : QuadricForm) : Curve :=
  eval₂Hom (C.comp (Int.castRingHom ℚ)) ![X 0, X 1, 0, 0, 1] G

private lemma sliceBeta_deg {G : QuadricForm} (hG : G.IsHomogeneous 2) :
    (sliceBeta G).totalDegree ≤ 1 := by
  let ψ : Fin 5 → Curve := ![X 0, X 1, 0, 0, 1]
  have hψ (i : Fin 5) : (ψ i).totalDegree ≤ 1 := by fin_cases i <;> simp [ψ]
  have h1 : (pderiv 3 G).IsHomogeneous 1 := hG.pderiv
  conv_lhs => unfold sliceBeta; rw [(pderiv 3 G).as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [eval₂Hom_monomial, RingHom.comp_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  have hdeg : ∑ i ∈ m.support, m i = 1 := by
    simpa [Finsupp.weight_apply, smul_eq_mul, mul_one] using
      (h1.degree_eq_sum_deg_support hm).symm
  refine (totalDegree_finsetProd m.support _).trans ?_
  refine le_trans (sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_) hdeg.le
  simpa using Nat.mul_le_mul_left (m i) (hψ i)

private lemma sliceGamma_deg {G : QuadricForm} (hG : G.IsHomogeneous 2) :
    (sliceGamma G).totalDegree ≤ 2 := by
  let ψ : Fin 5 → Curve := ![X 0, X 1, 0, 0, 1]
  have hψ (i : Fin 5) : (ψ i).totalDegree ≤ 1 := by fin_cases i <;> simp [ψ]
  conv_lhs => unfold sliceGamma; rw [G.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [eval₂Hom_monomial, RingHom.comp_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  have hdeg : ∑ i ∈ m.support, m i = 2 := by
    simpa [Finsupp.weight_apply, smul_eq_mul, mul_one] using
      (hG.degree_eq_sum_deg_support hm).symm
  refine (totalDegree_finsetProd m.support _).trans ?_
  refine le_trans (sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_) hdeg.le
  simpa using Nat.mul_le_mul_left (m i) (hψ i)

private lemma slice2_expand {L : Type} [Field L] [Algebra ℚ L] {G : QuadricForm}
    (hG : G.IsHomogeneous 2) (a b t : L) :
    q5Value G ![a, b, 0, t, 1] =
      algebraMap ℚ L (q5Value G ![0, 0, 0, 1, 0]) * t ^ 2 +
        aeval ![a, b] (sliceBeta G) * t + aeval ![a, b] (sliceGamma G) ∧
    q5Value (pderiv 3 G) ![a, b, 0, t, 1] =
      2 * algebraMap ℚ L (q5Value G ![0, 0, 0, 1, 0]) * t + aeval ![a, b] (sliceBeta G) := by
  have hslice_eval (H : QuadricForm) :
      aeval ![a, b] (eval₂Hom (C.comp (Int.castRingHom ℚ)) ![X 0, X 1, 0, 0, 1] H) =
        q5Value H ![a, b, 0, 0, 1] := by
    unfold q5Value
    induction H using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp, map_mul, map_mul, eval₂Hom_X', map_X, eval_X]
      fin_cases i <;> simp
  have hb_eq : aeval ![a, b] (sliceBeta G) = q5Value (pderiv 3 G) ![a, b, 0, 0, 1] :=
    hslice_eval (pderiv 3 G)
  have hg_eq : aeval ![a, b] (sliceGamma G) = q5Value G ![a, b, 0, 0, 1] :=
    hslice_eval G
  have ha_eq : algebraMap ℚ L (q5Value G ![0, 0, 0, 1, 0]) =
      q5Value G ![0, 0, 0, (1 : L), 0] := by
    have hm := map_q5Value G ![0, 0, 0, (1 : ℚ), 0] (algebraMap ℚ L)
    refine hm.trans (congrArg (q5Value G) ?_)
    ext i; fin_cases i <;> simp
  rw [hb_eq, hg_eq, ha_eq]
  obtain ⟨e1, e2, _⟩ := quadric_fiber_expand ![a, b] hG 0 t
  have hab : ![![a, b] 0, ![a, b] 1, 0, t, (1 : L)] = ![a, b, 0, t, 1] := by
    ext i; fin_cases i <;> rfl
  rw [hab] at e1 e2
  rw [e1, e2]
  simp only [coeffV2, coeffV1, coeffV0, line5_value]
  have hvec : along5 ![![a, b] 0, ![a, b] 1, 0, 0, (1 : L)] ![0, 0, 1, 0, 0] 0 =
      ![a, b, 0, 0, 1] := by
    ext i; fin_cases i <;> simp [along5]
  rw [hvec]
  exact ⟨rfl, rfl⟩

private lemma killCoord5_two_eq_zero_of_slices {P : RatForm5} (hP : P.IsHomogeneous 2)
    (ha : eval ![0, 0, 0, (1 : ℚ), 0] P = 0)
    (hb : eval₂Hom C ![X 0, X 1, 0, 0, (1 : Curve)] (pderiv 3 P) = 0)
    (hg : eval₂Hom C ![X 0, X 1, 0, 0, (1 : Curve)] P = 0) :
    killCoord5 2 P = 0 := by
  ext m
  change AddMonoidAlgebra.coeff (killCoord5 2 P) m = 0
  conv_lhs => rw [P.as_sum, map_sum, mvPoly_coeff_sum]
  by_cases hm2 : m 2 ≠ 0
  · refine sum_eq_zero fun m' hm' => ?_
    rw [killCoord5, eval₂Hom_monomial, Finsupp.prod]
    by_cases hm'2 : m' 2 = 0
    · have hno : ∀ i ∈ m'.support, i ≠ 2 := fun i hi he =>
        (Finsupp.mem_support_iff.mp hi) (he ▸ hm'2)
      have hprod : ∏ i ∈ m'.support, (if i = (2 : Fin 5) then (0 : RatForm5) else X i) ^ m' i =
          monomial m' 1 := by
        calc
          _ = ∏ i ∈ m'.support, (X i : RatForm5) ^ m' i :=
              prod_congr rfl fun i hi => by simp [hno i hi]
          _ = monomial m' 1 := by rw [monomial_eq, C_1, one_mul, Finsupp.prod]
      have hne2 : m' ≠ m := fun heq => hm2 (heq ▸ hm'2)
      rw [hprod, C_mul_monomial, mul_one]
      simp [coeff_monomial, hne2]
    · have hmem : (2 : Fin 5) ∈ m'.support := Finsupp.mem_support_iff.mpr hm'2
      rw [prod_eq_zero hmem (by simp [zero_pow hm'2]), mul_zero]; rfl
  · push Not at hm2
    have hkill_coeff :
        (∑ x ∈ P.support, AddMonoidAlgebra.coeff (killCoord5 2 ((monomial x) (P.coeff x))) m) =
        AddMonoidAlgebra.coeff P m := by
      by_cases hms : m ∈ P.support
      · rw [sum_eq_single m]
        · rw [killCoord5, eval₂Hom_monomial, Finsupp.prod]
          have hno : ∀ i ∈ m.support, i ≠ 2 := fun i hi he =>
            (Finsupp.mem_support_iff.mp hi) (he ▸ hm2)
          have hprod : ∏ i ∈ m.support, (if i = (2 : Fin 5) then (0 : RatForm5) else X i) ^ m i =
              monomial m 1 := by
            calc
              _ = ∏ i ∈ m.support, (X i : RatForm5) ^ m i :=
                  prod_congr rfl fun i hi => by simp [hno i hi]
              _ = monomial m 1 := by rw [monomial_eq, C_1, one_mul, Finsupp.prod]
          rw [hprod, C_mul_monomial, mul_one]
          simp [coeff_monomial]
        · intro m' _ hne
          rw [killCoord5, eval₂Hom_monomial, Finsupp.prod]
          by_cases hm'2 : m' 2 = 0
          · have hno : ∀ i ∈ m'.support, i ≠ 2 := fun i hi he =>
              (Finsupp.mem_support_iff.mp hi) (he ▸ hm'2)
            have hprod : ∏ i ∈ m'.support,
                (if i = (2 : Fin 5) then (0 : RatForm5) else X i) ^ m' i = monomial m' 1 := by
              calc
                _ = ∏ i ∈ m'.support, (X i : RatForm5) ^ m' i :=
                    prod_congr rfl fun i hi => by simp [hno i hi]
                _ = monomial m' 1 := by rw [monomial_eq, C_1, one_mul, Finsupp.prod]
            rw [hprod, C_mul_monomial, mul_one]
            simp [coeff_monomial, hne]
          · have hmem : (2 : Fin 5) ∈ m'.support := Finsupp.mem_support_iff.mpr hm'2
            rw [prod_eq_zero hmem (by simp [zero_pow hm'2]), mul_zero]; rfl
        · intro hn; exact (hn hms).elim
      · have hp0 : AddMonoidAlgebra.coeff P m = 0 := notMem_support_iff.mp hms
        rw [hp0]
        refine sum_eq_zero fun m' hm' => ?_
        have hne : m' ≠ m := fun he => hms (he ▸ hm')
        rw [killCoord5, eval₂Hom_monomial, Finsupp.prod]
        by_cases hm'2 : m' 2 = 0
        · have hno : ∀ i ∈ m'.support, i ≠ 2 := fun i hi he =>
            (Finsupp.mem_support_iff.mp hi) (he ▸ hm'2)
          have hprod : ∏ i ∈ m'.support,
              (if i = (2 : Fin 5) then (0 : RatForm5) else X i) ^ m' i = monomial m' 1 := by
            calc
              _ = ∏ i ∈ m'.support, (X i : RatForm5) ^ m' i :=
                  prod_congr rfl fun i hi => by simp [hno i hi]
              _ = monomial m' 1 := by rw [monomial_eq, C_1, one_mul, Finsupp.prod]
          rw [hprod, C_mul_monomial, mul_one]
          simp [coeff_monomial, hne]
        · have hmem : (2 : Fin 5) ∈ m'.support := Finsupp.mem_support_iff.mpr hm'2
          rw [prod_eq_zero hmem (by simp [zero_pow hm'2]), mul_zero]; rfl
    rw [hkill_coeff]
    by_cases hms : m ∈ P.support
    · have hdeg : m 0 + m 1 + m 2 + m 3 + m 4 = 2 := by
        have hd := hP.degree_eq_sum_deg_support hms
        rw [sum_subset (subset_univ m.support) (fun i _ hi =>
          Finsupp.notMem_support_iff.mp hi), Fin.sum_univ_five] at hd
        exact hd.symm
      rcases (show m 3 = 2 ∨ m 3 = 1 ∨ m 3 = 0 by omega) with hm3 | hm3 | hm3
      · have hmeq : m = Finsupp.single 3 2 := by
          ext i; fin_cases i <;> simp <;> omega
        rw [hmeq]
        conv_lhs at ha => rw [P.as_sum, map_sum]
        rw [sum_eq_single (Finsupp.single 3 2)] at ha
        · simpa [eval_monomial] using ha
        · intro m' hm' hne
          rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_five]
          have hd' : m' 0 + m' 1 + m' 2 + m' 3 + m' 4 = 2 := by
            have hd := hP.degree_eq_sum_deg_support hm'
            rw [sum_subset (subset_univ m'.support) (fun i _ hi =>
              Finsupp.notMem_support_iff.mp hi), Fin.sum_univ_five] at hd
            exact hd.symm
          have hpos : m' 0 ≠ 0 ∨ m' 1 ≠ 0 ∨ m' 2 ≠ 0 ∨ m' 4 ≠ 0 := by
            by_contra! hall
            apply hne
            ext i; fin_cases i <;> simp <;> omega
          rcases hpos with h | h | h | h <;> simp [zero_pow h]
        · intro hn; exact (hn (hmeq ▸ hms)).elim
      · let μ : Power := Finsupp.equivFunOnFinite.symm ![m 0, m 1]
        have hbc := congrArg (fun q : Curve => AddMonoidAlgebra.coeff q μ) hb
        change _ = 0 at hbc
        conv_lhs at hbc => rw [P.as_sum, map_sum, map_sum, mvPoly_coeff_sum]
        rw [sum_eq_single m] at hbc
        · rw [pderiv_monomial, hm3, Nat.cast_one, mul_one, eval₂Hom_monomial,
            Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_five] at hbc
          simp [hm2, hm3] at hbc
          have hmon : (X 0 : Curve) ^ m 0 * (X 1 : Curve) ^ m 1 = monomial μ 1 := by
            rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
            rfl
          simpa [hmon, coeff_monomial] using hbc
        · intro m' hm' hne
          rw [pderiv_monomial]
          by_cases hm'3 : m' 3 = 0
          · simp [hm'3]
          · rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_five]
            by_cases hm'2 : m' 2 = 0
            · by_cases hm'3_2 : m' 3 = 2
              · simp [hm'2, hm'3_2]
              · have hd' : m' 0 + m' 1 + m' 2 + m' 3 + m' 4 = 2 := by
                  have hd := hP.degree_eq_sum_deg_support hm'
                  rw [sum_subset (subset_univ m'.support) (fun i _ hi =>
                    Finsupp.notMem_support_iff.mp hi), Fin.sum_univ_five] at hd
                  exact hd.symm
                have hm'3_1 : m' 3 = 1 := by omega
                have hne_01 : m' 0 ≠ m 0 ∨ m' 1 ≠ m 1 := by
                  by_contra! heq01
                  apply hne
                  ext i; fin_cases i <;> dsimp <;> omega
                let μ' : Power := Finsupp.equivFunOnFinite.symm ![m' 0, m' 1]
                have hμ_ne : μ' ≠ μ := by
                  intro he
                  rcases hne_01 with h0 | h1
                  · exact h0 (congrArg (fun f : Power => f 0) he)
                  · exact h1 (congrArg (fun f : Power => f 1) he)
                simp only [Finsupp.tsub_apply, Finsupp.single_apply]
                dsimp
                rw [hm'2, hm'3_1]
                simp only [Nat.sub_self, pow_zero, one_pow, mul_one, Nat.cast_one]
                have hmon : (X 0 : Curve) ^ m' 0 * (X 1 : Curve) ^ m' 1 = monomial μ' 1 := by
                  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp),
                    Fin.prod_univ_two]
                  rfl
                rw [hmon, C_mul_monomial, mul_one]
                simp [coeff_monomial, hμ_ne]
            · simp [zero_pow hm'2]
        · intro hn; exact (hn hms).elim
      · let μ : Power := Finsupp.equivFunOnFinite.symm ![m 0, m 1]
        have hgc := congrArg (fun q : Curve => AddMonoidAlgebra.coeff q μ) hg
        change _ = 0 at hgc
        conv_lhs at hgc => rw [P.as_sum, map_sum, mvPoly_coeff_sum]
        rw [sum_eq_single m] at hgc
        · rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_five] at hgc
          dsimp at hgc
          simp only [hm2, hm3, pow_zero, one_pow, mul_one] at hgc
          have hmon : (X 0 : Curve) ^ m 0 * (X 1 : Curve) ^ m 1 = monomial μ 1 := by
            rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
            rfl
          rw [hmon, C_mul_monomial, mul_one] at hgc
          simpa [coeff_monomial] using hgc
        · intro m' hm' hne
          rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_five]
          dsimp
          by_cases hm'23 : m' 2 = 0 ∧ m' 3 = 0
          · have hd' : m' 0 + m' 1 + m' 2 + m' 3 + m' 4 = 2 := by
              have hd := hP.degree_eq_sum_deg_support hm'
              rw [sum_subset (subset_univ m'.support) (fun i _ hi =>
                Finsupp.notMem_support_iff.mp hi), Fin.sum_univ_five] at hd
              exact hd.symm
            have hne_01 : m' 0 ≠ m 0 ∨ m' 1 ≠ m 1 := by
              by_contra! heq01
              apply hne
              ext i; fin_cases i <;> dsimp <;> omega
            let μ' : Power := Finsupp.equivFunOnFinite.symm ![m' 0, m' 1]
            have hμ_ne : μ' ≠ μ := by
              intro he
              rcases hne_01 with h0 | h1
              · exact h0 (congrArg (fun f : Power => f 0) he)
              · exact h1 (congrArg (fun f : Power => f 1) he)
            simp only [hm'23.1, hm'23.2, pow_zero, one_pow, mul_one]
            have hmon : (X 0 : Curve) ^ m' 0 * (X 1 : Curve) ^ m' 1 = monomial μ' 1 := by
              rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
              rfl
            rw [hmon, C_mul_monomial, mul_one]
            simp [coeff_monomial, hμ_ne]
          · have hor : m' 2 ≠ 0 ∨ m' 3 ≠ 0 := by tauto
            rcases hor with h | h <;> simp [zero_pow h]
        · intro hn; exact (hn hms).elim
    · exact notMem_support_iff.mp hms

private lemma ext1_ne_dp4 {Q₁ Q₂ : QuadricForm}
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2) (hs : SmoothPair Q₁ Q₂)
    {m K l n : ℕ} {ι : Type} {u : Ultrafilter ι} {w : ι → BatchDP4 Q₁ Q₂ m K l n}
    (hi : AlgebraicIndependent ℚ (coordinatesDP4 u w)) (j : Fin m) :
    ext1DP4 u w j ≠ 0 := by
  intro hz1
  let z := coordinatesDP4 u w
  let a := z (some (j, 0))
  let b := z (some (j, 1))
  let c₂ := ext2DP4 u w j
  let fSlot : Fin 2 → Slot m := fun k => some (j, k)
  have hf_inj : Function.Injective fSlot := fun r s e => by simpa [fSlot] using e
  have hai2 : AlgebraicIndependent ℚ ![a, b] := by
    have hcomp := hi.comp fSlot hf_inj
    convert hcomp using 1
    ext k; fin_cases k <;> rfl
  let φ₀ : Curve →+* Limit u := (aeval ![a, b]).toRingHom
  have hφ0_eq_zero {P : Curve} (h0 : φ₀ P = 0) : P = 0 :=
    algebraicIndependent_iff.mp hai2 P h0
  have hφ0_ne {P : Curve} (hP : P ≠ 0) : φ₀ P ≠ 0 := fun h0 => hP (hφ0_eq_zero h0)
  have hφ0_up (P : Curve) :
      φ₀ P = up u (fun i => eval (proj5 ((w i).pts j)) P) := by
    have hfun : (![a, b] : Fin 2 → Limit u) = z ∘ fSlot := by
      ext k; fin_cases k <;> rfl
    have h1 : aeval ![a, b] P = aeval z (rename fSlot P) := by
      rw [hfun, ← aeval_rename]
    change aeval ![a, b] P = _
    rw [h1, eval_up_dp4]
    refine congrArg (up u) (funext fun i => ?_)
    have hfun2 : ((w i).coord ∘ fSlot) = proj5 ((w i).pts j) := by
      ext k
      fin_cases k <;> simp [fSlot, BatchDP4.coord, params, packBase_proj]
    rw [eval_rename, hfun2]
  have hlift_z : liftDP4 z (ext1DP4 u w) (ext2DP4 u w) j = ![a, b, 0, c₂, 1] := by
    ext k; fin_cases k <;> simp [liftDP4, a, b, c₂, z, hz1]
  have hQ1_lim : q5Value Q₁ ![a, b, 0, c₂, 1] = 0 := by
    rw [← hlift_z, ← up_q5Value]
    exact Ultrafield.mk_eq_zero.mpr (.of_forall fun i => by
      rw [BatchDP4.liftDP4_eq]
      exact frame5_zero h₁ ℚ ((w i).chart j).surface.1)
  have hQ2_lim : q5Value Q₂ ![a, b, 0, c₂, 1] = 0 := by
    rw [← hlift_z, ← up_q5Value]
    exact Ultrafield.mk_eq_zero.mpr (.of_forall fun i => by
      rw [BatchDP4.liftDP4_eq]
      exact frame5_zero h₂ ℚ ((w i).chart j).surface.2)
  have hM23_lim : q5Value (jacMinorPoly Q₁ Q₂ 2 3) ![a, b, 0, c₂, 1] ≠ 0 := by
    rw [← hlift_z, ← up_q5Value]
    exact Ultrafield.mk_ne_zero.mpr (.of_forall fun i => by
      rw [BatchDP4.liftDP4_eq]
      exact (w i).m23_ne h₁ h₂ j)
  let α₁ : ℚ := q5Value Q₁ ![0, 0, 0, 1, 0]
  let α₂ : ℚ := q5Value Q₂ ![0, 0, 0, 1, 0]
  let β₁ : Curve := sliceBeta Q₁
  let β₂ : Curve := sliceBeta Q₂
  let γ₁ : Curve := sliceGamma Q₁
  let γ₂ : Curve := sliceGamma Q₂
  have hdβ1 : β₁.totalDegree ≤ 1 := sliceBeta_deg h₁
  have hdβ2 : β₂.totalDegree ≤ 1 := sliceBeta_deg h₂
  have hdγ1 : γ₁.totalDegree ≤ 2 := sliceGamma_deg h₁
  have hdγ2 : γ₂.totalDegree ≤ 2 := sliceGamma_deg h₂
  obtain ⟨eq1, g13⟩ := slice2_expand h₁ a b c₂
  obtain ⟨eq2, g23⟩ := slice2_expand h₂ a b c₂
  have h1_c : algebraMap ℚ (Limit u) α₁ * c₂ ^ 2 + φ₀ β₁ * c₂ + φ₀ γ₁ = 0 := by
    simpa [α₁, β₁, γ₁, φ₀] using eq1.symm.trans hQ1_lim
  have h2_c : algebraMap ℚ (Limit u) α₂ * c₂ ^ 2 + φ₀ β₂ * c₂ + φ₀ γ₂ = 0 := by
    simpa [α₂, β₂, γ₂, φ₀] using eq2.symm.trans hQ2_lim
  have hnot_prop (μ₁ μ₂ : ℚ) (hμ : μ₁ ≠ 0 ∨ μ₂ ≠ 0) :
      ¬ (μ₁ * α₁ + μ₂ * α₂ = 0 ∧
        C μ₁ * β₁ + C μ₂ * β₂ = 0 ∧
        C μ₁ * γ₁ + C μ₂ * γ₂ = 0) := by
    rintro ⟨ha_eq, hb_eq, hg_eq⟩
    let P : RatForm5 :=
      C μ₁ * MvPolynomial.map (Int.castRingHom ℚ) Q₁ +
        C μ₂ * MvPolynomial.map (Int.castRingHom ℚ) Q₂
    have hP_hom : P.IsHomogeneous 2 := by
      refine IsHomogeneous.add ?_ ?_
      · simpa using (isHomogeneous_C (Fin 5) μ₁).mul (h₁.map (Int.castRingHom ℚ))
      · simpa using (isHomogeneous_C (Fin 5) μ₂).mul (h₂.map (Int.castRingHom ℚ))
    have hpderiv_map (G : QuadricForm) :
        pderiv 3 (MvPolynomial.map (Int.castRingHom ℚ) G) =
          MvPolynomial.map (Int.castRingHom ℚ) (pderiv 3 G) := by
      ext m; simp [coeff_pderiv, coeff_map]
    have hmap_eval2 (G : QuadricForm) :
        eval₂Hom C ![X 0, X 1, 0, 0, (1 : Curve)] (MvPolynomial.map (Int.castRingHom ℚ) G) =
          eval₂Hom (C.comp (Int.castRingHom ℚ)) ![X 0, X 1, 0, 0, 1] G := by
      induction G using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
      | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, map_X, eval₂Hom_X', eval₂Hom_X']
    have hkill : killCoord5 2 P = 0 := by
      refine killCoord5_two_eq_zero_of_slices hP_hom ?_ ?_ ?_
      · simp only [P, map_add, map_mul, eval_C]
        exact ha_eq
      · dsimp only [P]
        rw [map_add, pderiv_mul, pderiv_mul, pderiv_C, pderiv_C, zero_mul, zero_add,
          zero_mul, zero_add, hpderiv_map, hpderiv_map, map_add, map_mul, map_mul,
          eval₂Hom_C, eval₂Hom_C, hmap_eval2, hmap_eval2]
        exact hb_eq
      · dsimp only [P]
        rw [map_add, map_mul, map_mul, eval₂Hom_C, eval₂Hom_C, hmap_eval2, hmap_eval2]
        exact hg_eq
    have hzero := hyperplane_nonproportional h₁ h₂ hs 2 hkill
    rcases hμ with h1 | h2
    · exact h1 hzero.1
    · exact h2 hzero.2
  have kill_section (H : Curve) (hdH : H.totalDegree ≤ 1)
      (hc2_eq : c₂ = φ₀ H)
      (he1 : C α₁ * H ^ 2 + β₁ * H + γ₁ = 0)
      (he2 : C α₂ * H ^ 2 + β₂ * H + γ₂ = 0) : False := by
    have hlin := eq_linear_of_totalDegree_le_one hdH
    let h₄ := H.coeff 0
    let h₀ := H.coeff (Finsupp.single 0 1)
    let h₁_c := H.coeff (Finsupp.single 1 1)
    have hH_eval (u₀ u₁ : ℚ) : eval ![u₀, u₁] H = h₄ + h₀ * u₀ + h₁_c * u₁ := by
      conv_lhs => rw [hlin]
      simp [h₄, h₀, h₁_c]
    have hev_Q (u₀ u₁ : ℚ) :
        q5Value Q₁ ![u₀, u₁, 0, h₄ + h₀ * u₀ + h₁_c * u₁, 1] = 0 ∧
          q5Value Q₂ ![u₀, u₁, 0, h₄ + h₀ * u₀ + h₁_c * u₁, 1] = 0 := by
      obtain ⟨s1, _⟩ := slice2_expand (L := ℚ) h₁ u₀ u₁ (h₄ + h₀ * u₀ + h₁_c * u₁)
      obtain ⟨s2, _⟩ := slice2_expand (L := ℚ) h₂ u₀ u₁ (h₄ + h₀ * u₀ + h₁_c * u₁)
      have hv1 := congrArg (eval ![u₀, u₁]) he1
      have hv2 := congrArg (eval ![u₀, u₁]) he2
      simp only [map_add, map_mul, map_pow, eval_C, hH_eval] at hv1 hv2
      exact ⟨s1.trans hv1, s2.trans hv2⟩
    have hc1_ev : ∀ᶠ i in u, frame5 ((w i).pts j) ℚ 2 = 0 :=
      Ultrafield.mk_eq_zero.mp hz1
    have hc2_ev : ∀ᶠ i in u, frame5 ((w i).pts j) ℚ 3 = eval (proj5 ((w i).pts j)) H := by
      apply Ultrafield.mk_eq_mk.mp
      exact hc2_eq.trans (hφ0_up H)
    obtain ⟨i, hi_c1, hi_c2⟩ := (hc1_ev.and hc2_ev).exists
    let x := (w i).pts j
    change frame5 x ℚ 2 = 0 at hi_c1
    change frame5 x ℚ 3 = eval (proj5 x) H at hi_c2
    have hcx := (w i).chart j
    have hx4 : (x 4 : ℚ) ≠ 0 := by exact_mod_cast hcx.last
    let v : Vec5 ℚ := ![1, 0, 0, h₀, 0]
    have hv_ne : v ≠ 0 := fun h0 => one_ne_zero (congrFun h0 0)
    have hline_zero := nonzero_line5 h₁ h₂ hcx.last hcx.off (show v 4 = 0 from rfl) hv_ne
    have halong_eq (t : ℚ) :
        along5 (frame5 x ℚ) v t =
          ![proj5 x 0 + t, proj5 x 1, 0,
            h₄ + h₀ * (proj5 x 0 + t) + h₁_c * proj5 x 1, 1] := by
      have h3_eq : frame5 x ℚ 3 = h₄ + h₀ * proj5 x 0 + h₁_c * proj5 x 1 := by
        rw [hi_c2]
        have hp_eq : proj5 x = ![proj5 x 0, proj5 x 1] := by
          ext r; fin_cases r <;> rfl
        conv_lhs => rw [hp_eq]
        exact hH_eval (proj5 x 0) (proj5 x 1)
      ext r
      fin_cases r
      · simp [along5, v, proj5, ax5]
      · simp [along5, v, proj5, ax5]
      · simp [along5, v, hi_c1]
      · simp [along5, v, h3_eq]; ring
      · simp [along5, v, frame5_last x ℚ hx4]
    have hP10 : restrictLine5 (frame5 x ℚ) v Q₁ = 0 := by
      apply Polynomial.funext; intro t
      rw [line5_value, halong_eq, (hev_Q (proj5 x 0 + t) (proj5 x 1)).1, Polynomial.eval_zero]
    have hP20 : restrictLine5 (frame5 x ℚ) v Q₂ = 0 := by
      apply Polynomial.funext; intro t
      rw [line5_value, halong_eq, (hev_Q (proj5 x 0 + t) (proj5 x 1)).2, Polynomial.eval_zero]
    rcases hline_zero with hne1 | hne2
    · exact hne1 hP10
    · exact hne2 hP20
  -- Polynomial elimination in the UFD `Curve = MvPolynomial (Fin 2) ℚ`:
  by_cases hα : α₁ = 0 ∧ α₂ = 0
  · rw [hα.1, map_zero, zero_mul, zero_add] at h1_c
    rw [hα.2, map_zero, zero_mul, zero_add] at h2_c
    have hbg : β₁ * γ₂ = β₂ * γ₁ := by
      apply sub_eq_zero.mp
      apply hφ0_eq_zero
      rw [map_sub, map_mul, map_mul]
      linear_combination φ₀ β₁ * h2_c - φ₀ β₂ * h1_c
    by_cases hb10 : β₁ = 0
    · by_cases hb20 : β₂ = 0
      · apply hM23_lim
        rw [q5Value_jacMinorPoly, g13, g23]
        change _ * (2 * algebraMap ℚ (Limit u) α₂ * c₂ + φ₀ β₂) -
          (2 * algebraMap ℚ (Limit u) α₁ * c₂ + φ₀ β₁) * _ = 0
        simp [hα.1, hα.2, hb10, hb20]
      · rw [hb10, zero_mul] at hbg
        have hg10 : γ₁ = 0 := (mul_eq_zero.mp hbg.symm).resolve_left hb20
        exact hnot_prop 1 0 (Or.inl one_ne_zero)
          ⟨by simp [hα.1], by simp [hb10], by simp [hg10]⟩
    · by_cases hd1_0 : β₁.totalDegree = 0
      · let c1_0 := AddMonoidAlgebra.coeff β₁ 0
        have hb1C : β₁ = C c1_0 := totalDegree_eq_zero_iff_eq_C.mp hd1_0
        have hc0 : c1_0 ≠ 0 := fun h0 => hb10 (hb1C.trans (by rw [h0, map_zero]))
        by_cases hd2_0 : β₂.totalDegree = 0
        · let c2_0 := AddMonoidAlgebra.coeff β₂ 0
          have hb2C : β₂ = C c2_0 := totalDegree_eq_zero_iff_eq_C.mp hd2_0
          have hγ_rel : C c2_0 * γ₁ + C (-c1_0) * γ₂ = 0 := by
            rw [hb1C, hb2C] at hbg
            rw [map_neg]
            linear_combination -hbg
          exact hnot_prop c2_0 (-c1_0) (Or.inr (neg_ne_zero.mpr hc0))
            ⟨by simp [hα.1, hα.2], by rw [hb1C, hb2C, map_neg]; ring, hγ_rel⟩
        · have hd2_1 : β₂.totalDegree = 1 := by omega
          have hpr2 : Prime β₂ := prime_of_totalDegree_one hd2_1
          have hdvd : β₂ ∣ γ₂ := by
            rcases hpr2.dvd_or_dvd ⟨γ₁, hbg⟩ with h21 | h2g
            · exfalso
              obtain ⟨q, hq⟩ := h21
              have hq0 : q ≠ 0 := fun h0 => hb10 (by rw [hq, h0, mul_zero])
              have := totalDegree_mul_of_isDomain hpr2.ne_zero hq0
              rw [← hq, hd2_1] at this; omega
            · exact h2g
          obtain ⟨K_p, hK⟩ := hdvd
          have hdK : (-K_p).totalDegree ≤ 1 := by
            rw [totalDegree_neg]
            by_cases hK0 : K_p = 0
            · simp [hK0]
            · have hm := totalDegree_mul_of_isDomain hpr2.ne_zero hK0
              rw [← hK, hd2_1] at hm; omega
          have hg1' : γ₁ = -β₁ * (-K_p) := by
            apply mul_left_cancel₀ hpr2.ne_zero
            rw [← hbg, hK]; ring
          have hc2_eq : c₂ = φ₀ (-K_p) := by
            apply mul_left_cancel₀ (hφ0_ne hb10)
            have hid : φ₀ β₁ * φ₀ (-K_p) + φ₀ γ₁ = 0 := by
              simp only [hg1', map_mul, map_neg]; ring
            linear_combination h1_c - hid
          exact kill_section (-K_p) hdK hc2_eq
            (by rw [hα.1, hg1']; simp) (by rw [hα.2, hK]; simp)
      · have hd1_1 : β₁.totalDegree = 1 := by omega
        have hpr1 : Prime β₁ := prime_of_totalDegree_one hd1_1
        by_cases hdvd2 : β₁ ∣ β₂
        · obtain ⟨q, hq⟩ := hdvd2
          by_cases hq0 : q = 0
          · rw [hq0, mul_zero] at hq
            rw [hq, zero_mul] at hbg
            have hg20 : γ₂ = 0 := (mul_eq_zero.mp hbg).resolve_left hb10
            exact hnot_prop 0 1 (Or.inr one_ne_zero)
              ⟨by simp [hα.2], by simp [hq], by simp [hg20]⟩
          · have hdq : q.totalDegree = 0 := by
              have hm := totalDegree_mul_of_isDomain hb10 hq0
              rw [← hq, hd1_1] at hm; omega
            let qc0 := AddMonoidAlgebra.coeff q 0
            have hqC : q = C qc0 := totalDegree_eq_zero_iff_eq_C.mp hdq
            have hγ_rel : C qc0 * γ₁ + C (-1) * γ₂ = 0 := by
              apply mul_left_cancel₀ hb10
              rw [mul_zero]
              rw [hq, hqC] at hbg
              rw [map_neg, map_one]
              linear_combination -hbg
            exact hnot_prop qc0 (-1) (Or.inr (neg_ne_zero.mpr one_ne_zero))
              ⟨by simp [hα.1, hα.2], by rw [hq, hqC, map_neg, map_one]; ring, hγ_rel⟩
        · have hdvd1 : β₁ ∣ γ₁ := (hpr1.dvd_or_dvd ⟨γ₂, hbg.symm⟩).resolve_left hdvd2
          obtain ⟨K_p, hK⟩ := hdvd1
          have hdK : (-K_p).totalDegree ≤ 1 := by
            rw [totalDegree_neg]
            by_cases hK0 : K_p = 0
            · simp [hK0]
            · have hm := totalDegree_mul_of_isDomain hb10 hK0
              rw [← hK, hd1_1] at hm; omega
          have hg2' : γ₂ = -β₂ * (-K_p) := by
            apply mul_left_cancel₀ hb10
            rw [hbg, hK]; ring
          have hc2_eq : c₂ = φ₀ (-K_p) := by
            apply mul_left_cancel₀ (hφ0_ne hb10)
            have hid : φ₀ β₁ * φ₀ (-K_p) + φ₀ γ₁ = 0 := by
              rw [hK, map_mul, map_neg]; ring
            linear_combination h1_c - hid
          exact kill_section (-K_p) hdK hc2_eq
            (by rw [hα.1, hK]; simp) (by rw [hα.2, hg2']; simp)
  · have hα_ne : α₁ ≠ 0 ∨ α₂ ≠ 0 := by tauto
    let B : Curve := C α₂ * β₁ - C α₁ * β₂
    let Γ : Curve := C α₂ * γ₁ - C α₁ * γ₂
    have hdB : B.totalDegree ≤ 1 := (totalDegree_sub _ _).trans (max_le
      ((totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hdβ1))
      ((totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hdβ2)))
    have hdΓ : Γ.totalDegree ≤ 2 := (totalDegree_sub _ _).trans (max_le
      ((totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hdγ1))
      ((totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hdγ2)))
    have hlin_c : φ₀ B * c₂ + φ₀ Γ = 0 := by
      have hα1_φ : algebraMap ℚ (Limit u) α₁ = φ₀ (C α₁) := by simp [φ₀]
      have hα2_φ : algebraMap ℚ (Limit u) α₂ = φ₀ (C α₂) := by simp [φ₀]
      simp only [B, Γ, map_sub, map_mul, ← hα1_φ, ← hα2_φ]
      linear_combination algebraMap ℚ (Limit u) α₂ * h1_c - algebraMap ℚ (Limit u) α₁ * h2_c
    by_cases hB0 : B = 0
    · have hΓ0 : Γ = 0 := by
        apply hφ0_eq_zero
        rw [hB0, map_zero, zero_mul, zero_add] at hlin_c
        exact hlin_c
      exact hnot_prop α₂ (-α₁)
        (by rcases hα_ne with h1 | h2; exact Or.inr (neg_ne_zero.mpr h1); exact Or.inl h2)
        ⟨by ring, by simpa [B, sub_eq_add_neg] using hB0,
          by simpa [Γ, sub_eq_add_neg] using hΓ0⟩
    · have hcase_alpha (αa αb : ℚ) (βa βb γa γb : Curve)
          (hαa : αa ≠ 0) (hdβa : βa.totalDegree ≤ 1) (hdγa : γa.totalDegree ≤ 2)
          (ha_c : algebraMap ℚ (Limit u) αa * c₂ ^ 2 + φ₀ βa * c₂ + φ₀ γa = 0)
          (Ba Γa : Curve) (hBa_def : Ba = C αb * βa - C αa * βb)
          (hΓa_def : Γa = C αb * γa - C αa * γb)
          (hBa0 : Ba ≠ 0) (hdBa : Ba.totalDegree ≤ 1) (hdΓa : Γa.totalDegree ≤ 2)
          (hlina : φ₀ Ba * c₂ + φ₀ Γa = 0) :
          ∃ H : Curve, H.totalDegree ≤ 1 ∧ c₂ = φ₀ H ∧
            C αa * H ^ 2 + βa * H + γa = 0 ∧
            C αb * H ^ 2 + βb * H + γb = 0 := by
        have hD0 : C αa * Γa ^ 2 - βa * Γa * Ba + γa * Ba ^ 2 = 0 := by
          apply hφ0_eq_zero
          have hca : φ₀ (C αa) = algebraMap ℚ (Limit u) αa := by simp [φ₀]
          simp only [map_add, map_sub, map_mul, map_pow, hca]
          linear_combination (φ₀ Ba) ^ 2 * ha_c -
            (algebraMap ℚ (Limit u) αa * (φ₀ Ba * c₂ - φ₀ Γa) + φ₀ βa * φ₀ Ba) * hlina
        have hexH : ∃ H : Curve, H.totalDegree ≤ 1 ∧ Γa = -Ba * H := by
          by_cases hdB_0 : Ba.totalDegree = 0
          · let c0 := AddMonoidAlgebra.coeff Ba 0
            have hBC : Ba = C c0 := totalDegree_eq_zero_iff_eq_C.mp hdB_0
            have hc0 : c0 ≠ 0 := fun h0 => hBa0 (hBC.trans (by rw [h0, map_zero]))
            let H : Curve := -(C c0⁻¹ * Γa)
            have hΓH : Γa = -Ba * H := by
              dsimp only [H]
              rw [hBC, mul_neg, neg_mul, neg_neg, ← mul_assoc, ← C_mul,
                mul_inv_cancel₀ hc0, C_1, one_mul]
            have he_a : C αa * H ^ 2 + βa * H + γa = 0 := by
              apply mul_left_cancel₀ (pow_ne_zero 2 hBa0)
              rw [mul_zero]
              have hid : Ba ^ 2 * (C αa * H ^ 2 + βa * H + γa) -
                  (C αa * Γa ^ 2 - βa * Γa * Ba + γa * Ba ^ 2) = 0 := by
                rw [hΓH]; ring
              linear_combination hD0 + hid
            have hdH : H.totalDegree ≤ 1 := by
              by_contra! hgt
              have hH0 : H ≠ 0 := by intro h0; simp [h0] at hgt
              have hdeg1 : (C αa * H ^ 2).totalDegree = 2 * H.totalDegree := by
                rw [totalDegree_mul_of_isDomain (C_ne_zero.mpr hαa) (pow_ne_zero 2 hH0),
                  totalDegree_C, zero_add, sq, totalDegree_mul_of_isDomain hH0 hH0]
                omega
              have hdeg_rhs : (-(βa * H + γa)).totalDegree ≤ H.totalDegree + 1 := by
                rw [totalDegree_neg]
                refine (totalDegree_add _ _).trans (max_le ?_ (by omega))
                exact (totalDegree_mul _ _).trans (by omega)
              have heq_deg : (C αa * H ^ 2).totalDegree = (-(βa * H + γa)).totalDegree := by
                congr 1; linear_combination he_a
              omega
            exact ⟨H, hdH, hΓH⟩
          · have hdB_1 : Ba.totalDegree = 1 := by omega
            have hprB : Prime Ba := prime_of_totalDegree_one hdB_1
            have hdvd_sq : Ba ∣ C αa * Γa ^ 2 :=
              ⟨βa * Γa - γa * Ba, by linear_combination hD0⟩
            have hndvd_C : ¬ Ba ∣ C αa := by
              rintro ⟨q, hq⟩
              have hq0 : q ≠ 0 := fun h0 => C_ne_zero.mpr hαa (by rw [hq, h0, mul_zero])
              have hm := totalDegree_mul_of_isDomain hBa0 hq0
              rw [← hq, totalDegree_C, hdB_1] at hm; omega
            have hdvd_G2 : Ba ∣ Γa ^ 2 := (hprB.dvd_or_dvd hdvd_sq).resolve_left hndvd_C
            rw [sq] at hdvd_G2
            obtain ⟨K_p, hK⟩ := (hprB.dvd_or_dvd hdvd_G2).elim id id
            have hdK : (-K_p).totalDegree ≤ 1 := by
              rw [totalDegree_neg]
              by_cases hK0 : K_p = 0
              · simp [hK0]
              · have hm := totalDegree_mul_of_isDomain hBa0 hK0
                rw [← hK, hdB_1] at hm; omega
            exact ⟨-K_p, hdK, by rw [hK]; ring⟩
        obtain ⟨H, hdH, hΓH⟩ := hexH
        have he_a : C αa * H ^ 2 + βa * H + γa = 0 := by
          apply mul_left_cancel₀ (pow_ne_zero 2 hBa0)
          rw [mul_zero]
          have hid : Ba ^ 2 * (C αa * H ^ 2 + βa * H + γa) -
              (C αa * Γa ^ 2 - βa * Γa * Ba + γa * Ba ^ 2) = 0 := by
            rw [hΓH]; ring
          linear_combination hD0 + hid
        have he_b : C αb * H ^ 2 + βb * H + γb = 0 := by
          apply mul_left_cancel₀ (C_ne_zero.mpr hαa)
          rw [mul_zero]
          have hBH : Ba * H + Γa = 0 := by rw [hΓH]; ring
          rw [hBa_def, hΓa_def] at hBH
          linear_combination C αb * he_a - hBH
        have hc2_eq : c₂ = φ₀ H := by
          apply mul_left_cancel₀ (hφ0_ne hBa0)
          have hid : φ₀ Ba * φ₀ H + φ₀ Γa = 0 := by
            rw [hΓH, map_mul, map_neg]; ring
          linear_combination hlina - hid
        exact ⟨H, hdH, hc2_eq, he_a, he_b⟩
      rcases hα_ne with h1 | h2
      · obtain ⟨H, hdH, hc2_eq, he1, he2⟩ :=
          hcase_alpha α₁ α₂ β₁ β₂ γ₁ γ₂ h1 hdβ1 hdγ1 h1_c B Γ rfl rfl hB0 hdB hdΓ hlin_c
        exact kill_section H hdH hc2_eq he1 he2
      · obtain ⟨H, hdH, hc2_eq, he2, he1⟩ :=
          hcase_alpha α₂ α₁ β₂ β₁ γ₂ γ₁ h2 hdβ2 hdγ2 h2_c (-B) (-Γ)
            (by dsimp [B]; ring) (by dsimp [Γ]; ring) (neg_ne_zero.mpr hB0)
            (by rwa [totalDegree_neg]) (by rwa [totalDegree_neg])
            (by simp only [map_neg]; linear_combination -hlin_c)
        exact kill_section H hdH hc2_eq he1 he2

private def swapBatch23 {Q₁ Q₂ : QuadricForm} {m K l n : ℕ}
    (w : BatchDP4 Q₁ Q₂ m K l n) :
    BatchDP4 (rename (Equiv.swap (2 : Fin 5) 3) Q₁)
      (rename (Equiv.swap (2 : Fin 5) 3) Q₂) m K l n where
  size := w.size
  pts := fun i => permute5 (Equiv.swap (2 : Fin 5) 3) (w.pts i)
  primes := w.primes
  pos := w.pos
  chart := fun i => by
    let e : Perm5 := Equiv.swap 2 3
    have hc := w.chart i
    have h4 : permute5 e (w.pts i) 4 = w.pts i 4 := rfl
    refine ⟨hc.small.perm e, by rw [h4]; exact hc.last, ?_,
      hc.surface.perm e, hc.off.perm e⟩
    have hm : jacMinorPoly (rename e Q₁) (rename e Q₂) 2 3 =
        rename e (-jacMinorPoly Q₁ Q₂ 2 3) := by
      have hswap := jacMinorPoly_rename Q₁ Q₂ e 3 2
      have he3 : e 3 = 2 := by decide
      have he2 : e 2 = 3 := by decide
      rw [he3, he2, jacMinorPoly_swap Q₁ Q₂ 2 3] at hswap
      exact hswap
    rw [hm, map_neg, eval_neg, eval_rename5]
    exact neg_ne_zero.mpr hc.minor23
  card := w.card
  good := fun p hp => by
    let e : Perm5 := Equiv.swap 2 3
    obtain ⟨hp1, hp2, hp3, hpg⟩ := w.good p hp
    refine ⟨hp1, hp2, hp3, fun i => ⟨?_, fun j => ?_⟩⟩
    · have hguard : (labelDP4 (rename e Q₁) (rename e Q₂) w.size K
          (permute5 e (w.pts i))).guard = -(labelDP4 Q₁ Q₂ w.size K (w.pts i)).guard := by
        have hm : jacMinorPoly (rename e Q₁) (rename e Q₂) 2 3 =
            rename e (-jacMinorPoly Q₁ Q₂ 2 3) := by
          have hswap := jacMinorPoly_rename Q₁ Q₂ e 3 2
          have he3 : e 3 = 2 := by decide
          have he2 : e 2 = 3 := by decide
          rw [he3, he2, jacMinorPoly_swap Q₁ Q₂ 2 3] at hswap
          exact hswap
        simp only [Label.guard, labelDP4, hm, map_neg, eval_rename5]
        have h4 : permute5 e (w.pts i) 4 = w.pts i 4 := rfl
        rw [h4, mul_neg]
      rw [hguard, dvd_neg]
      exact (hpg i).1
    · have hdet : (labelDP4 (rename e Q₁) (rename e Q₂) w.size K
          (permute5 e (w.pts i))).det
          (labelDP4 (rename e Q₁) (rename e Q₂) w.size K (permute5 e (w.pts j))) =
        (labelDP4 Q₁ Q₂ w.size K (w.pts i)).det (labelDP4 Q₁ Q₂ w.size K (w.pts j)) := by
        simp only [Label.det, labelDP4]
        rfl
      rw [hdet]
      exact (hpg i).2 j

private lemma ext2_ne_dp4 {Q₁ Q₂ : QuadricForm}
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2) (hs : SmoothPair Q₁ Q₂)
    {m K l n : ℕ} {ι : Type} {u : Ultrafilter ι} {w : ι → BatchDP4 Q₁ Q₂ m K l n}
    (hi : AlgebraicIndependent ℚ (coordinatesDP4 u w)) (j : Fin m) :
    ext2DP4 u w j ≠ 0 := by
  let e : Perm5 := Equiv.swap 2 3
  let w' : ι → BatchDP4 (rename e Q₁) (rename e Q₂) m K l n := fun i => swapBatch23 (w i)
  have hcoord : coordinatesDP4 u w' = coordinatesDP4 u w := by
    funext s
    rcases s with _ | ⟨i, k⟩
    · rfl
    · fin_cases k <;> rfl
  have hext : ext1DP4 u w' j = ext2DP4 u w j := rfl
  rw [← hext]
  exact ext1_ne_dp4 h₁.rename_isHomogeneous h₂.rename_isHomogeneous (hs.perm e)
    (hcoord ▸ hi) j

/-! ## Finitely generated extension field, `10` ordinary charts, and Kähler determinant -/

def generatedDP4 {L : Type} [Field L] [CharZero L] {m : ℕ}
    (z : Slot m → L) (c₁ c₂ : Fin m → L) : IntermediateField ℚ L :=
  adjoin ℚ (Set.range z ∪ Set.range c₁ ∪ Set.range c₂)

def basePointsDP4 {L : Type} [Field L] [CharZero L] {m : ℕ}
    (z : Slot m → L) (c₁ c₂ : Fin m → L) (j : Slot m) : generatedDP4 z c₁ c₂ :=
  ⟨z j, subset_adjoin ℚ _ (Or.inl (Or.inl (Set.mem_range_self j)))⟩

def ext1PointsDP4 {L : Type} [Field L] [CharZero L] {m : ℕ}
    (z : Slot m → L) (c₁ c₂ : Fin m → L) (i : Fin m) : generatedDP4 z c₁ c₂ :=
  ⟨c₁ i, subset_adjoin ℚ _ (Or.inl (Or.inr (Set.mem_range_self i)))⟩

def ext2PointsDP4 {L : Type} [Field L] [CharZero L] {m : ℕ}
    (z : Slot m → L) (c₁ c₂ : Fin m → L) (i : Fin m) : generatedDP4 z c₁ c₂ :=
  ⟨c₂ i, subset_adjoin ℚ _ (Or.inr (Set.mem_range_self i))⟩

private lemma generate_dp4 {L : Type} [Field L] [CharZero L] {m : ℕ}
    (z : Slot m → L) (c₁ c₂ : Fin m → L) :
    generatedDP4 (basePointsDP4 z c₁ c₂) (ext1PointsDP4 z c₁ c₂) (ext2PointsDP4 z c₁ c₂) = ⊤ := by
  let E := generatedDP4 z c₁ c₂
  apply IntermediateField.map_injective E.val
  erw [generatedDP4, IntermediateField.adjoin_map, Set.image_union, Set.image_union,
    ← Set.range_comp, ← Set.range_comp, ← Set.range_comp]
  change E = IntermediateField.map E.val ⊤
  ext x
  rw [IntermediateField.mem_map]
  exact ⟨fun hx => ⟨⟨x, hx⟩, trivial, rfl⟩, fun ⟨y, _, e⟩ => e ▸ y.property⟩

private lemma fin_generated_dp4 {L : Type} [Field L] [CharZero L] {m : ℕ}
    (z : Slot m → L) (c₁ c₂ : Fin m → L) :
    Algebra.EssFiniteType ℚ (generatedDP4 z c₁ c₂) :=
  IntermediateField.essFiniteType_iff.mpr (fg_adjoin_of_finite
    (((Set.finite_range z).union (Set.finite_range c₁)).union (Set.finite_range c₂)))

private lemma differentiate5 {L : Type} [Field L] [CharZero L]
    (δ : Derivation ℚ L L) (u : Vec5 L) (G : QuadricForm) :
    δ (q5Value G u) = ∑ j : Fin 5, δ (u j) * q5Value (pderiv j G) u := by
  unfold q5Value
  induction G using MvPolynomial.induction_on with
  | C a =>
    simp only [map_C, eval_C, Int.coe_castRingHom, pderiv_C, map_zero, mul_zero, sum_const_zero]
    exact δ.map_intCast a
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, sum_add_distrib]
  | mul_X p k hp =>
    rw [map_mul, map_mul, Derivation.leibniz, hp, map_X, eval_X]
    simp only [pderiv_mul, map_add, map_mul, mul_add, sum_add_distrib, map_X, eval_X,
      smul_eq_mul, mul_sum]
    conv_lhs => rw [add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact sum_congr rfl fun j _ => by ring
    · rw [sum_eq_single k]
      · simp [mul_comm]
      · intro j _ hjk; simp [pderiv_X, Ne.symm hjk]
      · simp

structure ModelDP4 {L : Type} [Field L] [CharZero L] {m : ℕ}
    (Q₁ Q₂ : QuadricForm) (z : Slot m → L) (c₁ c₂ : Fin m → L) : Prop where
  basis : IsTranscendenceBasis ℚ z
  eq1 : ∀ i : Fin m, q5Value Q₁ (liftDP4 z c₁ c₂ i) = 0
  eq2 : ∀ i : Fin m, q5Value Q₂ (liftDP4 z c₁ c₂ i) = 0
  m23_ne : ∀ i : Fin m, minorDP4 Q₁ Q₂ z c₁ c₂ i 2 3 ≠ 0
  c1_ne : ∀ i : Fin m, c₁ i ≠ 0
  c2_ne : ∀ i : Fin m, c₂ i ≠ 0

private lemma basis_property_dp4 {L : Type} [Field L] [CharZero L] {m : ℕ}
    {Q₁ Q₂ : QuadricForm} {z : Slot m → L} {c₁ c₂ : Fin m → L}
    (hi : AlgebraicIndependent ℚ z) (hg : generatedDP4 z c₁ c₂ = ⊤)
    (he1 : ∀ i : Fin m, q5Value Q₁ (liftDP4 z c₁ c₂ i) = 0)
    (he2 : ∀ i : Fin m, q5Value Q₂ (liftDP4 z c₁ c₂ i) = 0)
    (hm23 : ∀ i : Fin m, minorDP4 Q₁ Q₂ z c₁ c₂ i 2 3 ≠ 0) :
    IsTranscendenceBasis ℚ z := by
  refine IntermediateField.tb_iff.mpr ⟨hi, top_unique ?_⟩
  rw [← hg]
  let S := adjoin ℚ (Set.range z)
  have halg (i : Fin m) : c₁ i ∈ S.acl ∧ c₂ i ∈ S.acl := by
    rw [← mem_dSpan, ← mem_dSpan]
    let u := liftDP4 z c₁ c₂ i
    have hdiff (G : QuadricForm) :
        D ℚ L (q5Value G u) = ∑ j : Fin 5, q5Value (pderiv j G) u • D ℚ L (u j) := by
      unfold q5Value
      induction G using MvPolynomial.induction_on with
      | C a =>
        simp only [map_C, eval_C, Int.coe_castRingHom, pderiv_C, map_zero, zero_smul,
          sum_const_zero]
        exact (D ℚ L).map_intCast a
      | add p q hp hq =>
        simp only [map_add, hp, hq, add_smul, sum_add_distrib]
      | mul_X p k hp =>
        rw [map_mul, map_mul, Derivation.leibniz, hp, map_X, eval_X]
        simp only [pderiv_mul, map_add, map_mul, add_smul, sum_add_distrib, map_X, eval_X,
          smul_sum, mul_smul]
        conv_lhs => rw [add_comm]
        refine congrArg₂ (· + ·) ?_ ?_
        · exact sum_congr rfl fun j _ => by rw [smul_comm]
        · rw [sum_eq_single k]
          · simp
          · intro j _ hjk; simp [pderiv_X, Ne.symm hjk]
          · simp
    have hd1 := hdiff Q₁
    have hd2 := hdiff Q₂
    rw [he1 i, map_zero, Fin.sum_univ_five] at hd1
    rw [he2 i, map_zero, Fin.sum_univ_five] at hd2
    have hl4 : D ℚ L (u 4) = 0 := (D ℚ L).map_one_eq_zero
    rw [hl4, smul_zero, add_zero] at hd1 hd2
    dsimp only [u, liftDP4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      at hd1 hd2
    change 0 = q5Value (pderiv 0 Q₁) u • D ℚ L (z (some (i, 0))) +
      q5Value (pderiv 1 Q₁) u • D ℚ L (z (some (i, 1))) +
      q5Value (pderiv 2 Q₁) u • D ℚ L (c₁ i) +
      q5Value (pderiv 3 Q₁) u • D ℚ L (c₂ i) at hd1
    change 0 = q5Value (pderiv 0 Q₂) u • D ℚ L (z (some (i, 0))) +
      q5Value (pderiv 1 Q₂) u • D ℚ L (z (some (i, 1))) +
      q5Value (pderiv 2 Q₂) u • D ℚ L (c₁ i) +
      q5Value (pderiv 3 Q₂) u • D ℚ L (c₂ i) at hd2
    let g10 := q5Value (pderiv 0 Q₁) u
    let g11 := q5Value (pderiv 1 Q₁) u
    let g12 := q5Value (pderiv 2 Q₁) u
    let g13 := q5Value (pderiv 3 Q₁) u
    let g20 := q5Value (pderiv 0 Q₂) u
    let g21 := q5Value (pderiv 1 Q₂) u
    let g22 := q5Value (pderiv 2 Q₂) u
    let g23 := q5Value (pderiv 3 Q₂) u
    have hm : g12 * g23 - g13 * g22 ≠ 0 := by
      have h := hm23 i
      rwa [minorDP4, q5Value_jacMinorPoly] at h
    have hz0_mem : D ℚ L (z (some (i, 0))) ∈ dSpan ℚ (Set.range z) :=
      D_mem_dSpan (Set.mem_range_self _)
    have hz1_mem : D ℚ L (z (some (i, 1))) ∈ dSpan ℚ (Set.range z) :=
      D_mem_dSpan (Set.mem_range_self _)
    have hc1_lin : (g12 * g23 - g13 * g22) • D ℚ L (c₁ i) =
        (-(g10 * g23 - g13 * g20)) • D ℚ L (z (some (i, 0))) +
          (-(g11 * g23 - g13 * g21)) • D ℚ L (z (some (i, 1))) := by
      have hcomb := congrArg₂ (· - ·) (congrArg (g23 • ·) hd1.symm)
        (congrArg (g13 • ·) hd2.symm)
      simp only [smul_zero, sub_self, smul_add, smul_smul, sub_eq_add_neg, neg_add_rev,
        ← neg_smul] at hcomb
      have hrearr :
          ((g23 * g10) • D ℚ L (z (some (i, 0))) + (g23 * g11) • D ℚ L (z (some (i, 1))) +
              (g23 * g12) • D ℚ L (c₁ i) + (g23 * g13) • D ℚ L (c₂ i)) +
            (-(g13 * g23) • D ℚ L (c₂ i) +
              (-(g13 * g22) • D ℚ L (c₁ i) +
                (-(g13 * g21) • D ℚ L (z (some (i, 1))) +
                  -(g13 * g20) • D ℚ L (z (some (i, 0)))))) =
          (g12 * g23 - g13 * g22) • D ℚ L (c₁ i) -
            ((-(g10 * g23 - g13 * g20)) • D ℚ L (z (some (i, 0))) +
              (-(g11 * g23 - g13 * g21)) • D ℚ L (z (some (i, 1)))) := by
        simp only [sub_smul, neg_smul, mul_comm g23]
        abel
      exact sub_eq_zero.mp (hrearr.symm.trans hcomb)
    have hc2_lin : (g12 * g23 - g13 * g22) • D ℚ L (c₂ i) =
        (g10 * g22 - g12 * g20) • D ℚ L (z (some (i, 0))) +
          (g11 * g22 - g12 * g21) • D ℚ L (z (some (i, 1))) := by
      have hcomb := congrArg₂ (· - ·) (congrArg (g12 • ·) hd2.symm)
        (congrArg (g22 • ·) hd1.symm)
      simp only [smul_zero, sub_self, smul_add, smul_smul, sub_eq_add_neg, neg_add_rev,
        ← neg_smul] at hcomb
      have hrearr :
          ((g12 * g20) • D ℚ L (z (some (i, 0))) + (g12 * g21) • D ℚ L (z (some (i, 1))) +
              (g12 * g22) • D ℚ L (c₁ i) + (g12 * g23) • D ℚ L (c₂ i)) +
            (-(g22 * g13) • D ℚ L (c₂ i) +
              (-(g22 * g12) • D ℚ L (c₁ i) +
                (-(g22 * g11) • D ℚ L (z (some (i, 1))) +
                  -(g22 * g10) • D ℚ L (z (some (i, 0)))))) =
          (g12 * g23 - g13 * g22) • D ℚ L (c₂ i) -
            ((g10 * g22 - g12 * g20) • D ℚ L (z (some (i, 0))) +
              (g11 * g22 - g12 * g21) • D ℚ L (z (some (i, 1)))) := by
        simp only [sub_smul, neg_smul, mul_comm g22]
        abel
      exact sub_eq_zero.mp (hrearr.symm.trans hcomb)
    refine ⟨?_, ?_⟩
    · have h1 := congrArg ((g12 * g23 - g13 * g22)⁻¹ • ·) hc1_lin
      rw [smul_smul, inv_mul_cancel₀ hm, one_smul] at h1
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ hz0_mem) (Submodule.smul_mem _ _ hz1_mem))
    · have h2 := congrArg ((g12 * g23 - g13 * g22)⁻¹ • ·) hc2_lin
      rw [smul_smul, inv_mul_cancel₀ hm, one_smul] at h2
      rw [h2]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ hz0_mem) (Submodule.smul_mem _ _ hz1_mem))
  refine IntermediateField.adjoin_le_iff.mpr (Set.union_subset (Set.union_subset
    ((subset_adjoin ℚ _).trans (show (S : Set L) ⊆ S.acl from S.le_acl)) ?_) ?_)
  · rintro _ ⟨i, rfl⟩; exact (halg i).1
  · rintro _ ⟨i, rfl⟩; exact (halg i).2

private lemma model_dp4 {Q₁ Q₂ : QuadricForm}
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2) (hs : SmoothPair Q₁ Q₂)
    {m K l n : ℕ} {ι : Type} {u : Ultrafilter ι} {w : ι → BatchDP4 Q₁ Q₂ m K l n}
    (hi : AlgebraicIndependent ℚ (coordinatesDP4 u w)) :
    ModelDP4 Q₁ Q₂
      (basePointsDP4 (coordinatesDP4 u w) (ext1DP4 u w) (ext2DP4 u w))
      (ext1PointsDP4 (coordinatesDP4 u w) (ext1DP4 u w) (ext2DP4 u w))
      (ext2PointsDP4 (coordinatesDP4 u w) (ext1DP4 u w) (ext2DP4 u w)) := by
  let z := coordinatesDP4 u w
  let c₁ := ext1DP4 u w
  let c₂ := ext2DP4 u w
  let E := generatedDP4 z c₁ c₂
  let φ : E →+* Limit u := E.val.toRingHom
  have he1 (j : Fin m) :
      q5Value Q₁ (liftDP4 (basePointsDP4 z c₁ c₂) (ext1PointsDP4 z c₁ c₂)
        (ext2PointsDP4 z c₁ c₂) j) = 0 := by
    apply φ.injective
    rw [map_zero, map_q5Value,
      show φ ∘ liftDP4 (basePointsDP4 z c₁ c₂) (ext1PointsDP4 z c₁ c₂)
        (ext2PointsDP4 z c₁ c₂) j = liftDP4 z c₁ c₂ j from
          funext (map_liftDP4 _ _ _ j φ),
      ← up_q5Value]
    exact Ultrafield.mk_eq_zero.mpr (.of_forall fun i => by
      rw [BatchDP4.liftDP4_eq]
      exact frame5_zero h₁ ℚ ((w i).chart j).surface.1)
  have he2 (j : Fin m) :
      q5Value Q₂ (liftDP4 (basePointsDP4 z c₁ c₂) (ext1PointsDP4 z c₁ c₂)
        (ext2PointsDP4 z c₁ c₂) j) = 0 := by
    apply φ.injective
    rw [map_zero, map_q5Value,
      show φ ∘ liftDP4 (basePointsDP4 z c₁ c₂) (ext1PointsDP4 z c₁ c₂)
        (ext2PointsDP4 z c₁ c₂) j = liftDP4 z c₁ c₂ j from
          funext (map_liftDP4 _ _ _ j φ),
      ← up_q5Value]
    exact Ultrafield.mk_eq_zero.mpr (.of_forall fun i => by
      rw [BatchDP4.liftDP4_eq]
      exact frame5_zero h₂ ℚ ((w i).chart j).surface.2)
  have hm23 (j : Fin m) :
      minorDP4 Q₁ Q₂ (basePointsDP4 z c₁ c₂) (ext1PointsDP4 z c₁ c₂)
        (ext2PointsDP4 z c₁ c₂) j 2 3 ≠ 0 := by
    intro hz
    have hg := (congrArg φ hz).trans (map_zero φ)
    rw [map_minorDP4,
      show φ ∘ basePointsDP4 z c₁ c₂ = z from rfl,
      show φ ∘ ext1PointsDP4 z c₁ c₂ = c₁ from rfl,
      show φ ∘ ext2PointsDP4 z c₁ c₂ = c₂ from rfl] at hg
    change q5Value _ (liftDP4 z c₁ c₂ j) = 0 at hg
    have hh := (up_q5Value u w j (jacMinorPoly Q₁ Q₂ 2 3)).trans hg
    exact Ultrafield.mk_ne_zero.mpr (.of_forall fun i => by
      rw [BatchDP4.liftDP4_eq]
      exact (w i).m23_ne h₁ h₂ j) hh
  have hc1 (j : Fin m) : ext1PointsDP4 z c₁ c₂ j ≠ 0 := by
    intro hz
    exact ext1_ne_dp4 h₁ h₂ hs hi j ((congrArg φ hz).trans (map_zero φ))
  have hc2 (j : Fin m) : ext2PointsDP4 z c₁ c₂ j ≠ 0 := by
    intro hz
    exact ext2_ne_dp4 h₁ h₂ hs hi j ((congrArg φ hz).trans (map_zero φ))
  exact ⟨basis_property_dp4 (AlgebraicIndependent.of_comp E.val hi)
    (generate_dp4 z c₁ c₂) he1 he2 hm23, he1, he2, hm23, hc1, hc2⟩


private lemma ModelDP4.implicit {L : Type} [Field L] [CharZero L] {m : ℕ}
    {Q₁ Q₂ : QuadricForm} {z : Slot m → L} {c₁ c₂ : Fin m → L}
    (s : ModelDP4 Q₁ Q₂ z c₁ c₂) (δ : Derivation ℚ L L) (i : Fin m) :
    δ (c₁ i) = -(minorDP4 Q₁ Q₂ z c₁ c₂ i 0 3 * δ (z (some (i, 0))) +
        minorDP4 Q₁ Q₂ z c₁ c₂ i 1 3 * δ (z (some (i, 1)))) /
      minorDP4 Q₁ Q₂ z c₁ c₂ i 2 3 ∧
    δ (c₂ i) = (minorDP4 Q₁ Q₂ z c₁ c₂ i 0 2 * δ (z (some (i, 0))) +
        minorDP4 Q₁ Q₂ z c₁ c₂ i 1 2 * δ (z (some (i, 1)))) /
      minorDP4 Q₁ Q₂ z c₁ c₂ i 2 3 := by
  have hd1 := differentiate5 δ (liftDP4 z c₁ c₂ i) Q₁
  have hd2 := differentiate5 δ (liftDP4 z c₁ c₂ i) Q₂
  rw [s.eq1 i, map_zero, Fin.sum_univ_five] at hd1
  rw [s.eq2 i, map_zero, Fin.sum_univ_five] at hd2
  have hl4 : δ (liftDP4 z c₁ c₂ i 4) = 0 := δ.map_one_eq_zero
  rw [hl4, zero_mul, add_zero] at hd1 hd2
  dsimp [liftDP4] at hd1 hd2
  have hm := s.m23_ne i
  refine ⟨?_, ?_⟩
  · apply (eq_div_iff hm).mpr
    simp only [minorDP4, q5Value_jacMinorPoly, liftDP4]
    linear_combination -q5Value (pderiv 3 Q₂) ![z (some (i, 0)), z (some (i, 1)), c₁ i, c₂ i, 1] *
      hd1 + q5Value (pderiv 3 Q₁) ![z (some (i, 0)), z (some (i, 1)), c₁ i, c₂ i, 1] * hd2
  · apply (eq_div_iff hm).mpr
    simp only [minorDP4, q5Value_jacMinorPoly, liftDP4]
    linear_combination q5Value (pderiv 2 Q₂) ![z (some (i, 0)), z (some (i, 1)), c₁ i, c₂ i, 1] *
      hd1 - q5Value (pderiv 2 Q₁) ![z (some (i, 0)), z (some (i, 1)), c₁ i, c₂ i, 1] * hd2

/-- The retained coordinate triple `(r₀, r₁, r₂)` (`r₀ < r₁ < r₂`, complementing `tenPairs α`)
for each of the `10` ordinary logarithmic charts on `X = V(Q₁, Q₂) ⊂ ℙ⁴`. -/
def keptTriple : Fin 10 → Fin 5 × Fin 5 × Fin 5 :=
  ![(2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 3, 4),
    (0, 2, 4), (0, 2, 3), (0, 1, 4), (0, 1, 3), (0, 1, 2)]

/-- Sign `(-1)^(j + k + 1)` matching the orientation of `(r₀, r₁, r₂)` against `(j, k)`. -/
def tenSign : Fin 10 → ℤ :=
  ![1, -1, 1, -1, 1, -1, 1, 1, -1, 1]

/-- The `α`-th ordinary logarithmic coordinate pair `(u_{r₀} / u_{r₂}, u_{r₁} / u_{r₂})`. -/
def ordinaryDP4 {L : Type} [Field L] (α : Fin 10) (u : Vec5 L) : Fin 2 → L :=
  let t := keptTriple α
  ![u t.1 / u t.2.2, u t.2.1 / u t.2.2]

/-- The normalized Jacobian numerator-to-monomial ratio
`(-1)^(j+k+1) M_{jk} / (u_{r₀} u_{r₁} u_{r₂})`
so that `area D₀ D₁ (ordinaryDP4 α u) = ratioDP4 α u g₁ g₂ / M₂₃(u)`. -/
def ratioDP4 {L : Type} [Field L] (α : Fin 10) (u g₁ g₂ : Vec5 L) : L :=
  let p := tenPairs α
  let t := keptTriple α
  (tenSign α : L) * (g₁ p.1 * g₂ p.2 - g₁ p.2 * g₂ p.1) / (u t.1 * u t.2.1 * u t.2.2)

lemma ordinaryDP4_ne {L : Type} [Field L] {u : Vec5 L}
    (hu : ∀ r : Fin 5, u r ≠ 0) (α : Fin 10) (j : Fin 2) :
    ordinaryDP4 α u j ≠ 0 := by
  fin_cases j
  · exact div_ne_zero (hu _) (hu _)
  · exact div_ne_zero (hu _) (hu _)

lemma ratioDP4_ne {L : Type} [Field L] [CharZero L] {u g₁ g₂ : Vec5 L}
    (hu : ∀ r : Fin 5, u r ≠ 0) {α : Fin 10}
    (hm : g₁ (tenPairs α).1 * g₂ (tenPairs α).2 - g₁ (tenPairs α).2 * g₂ (tenPairs α).1 ≠ 0) :
    ratioDP4 α u g₁ g₂ ≠ 0 := by
  have hs : (tenSign α : L) ≠ 0 := by
    fin_cases α <;> norm_num [tenSign]
  exact div_ne_zero (mul_ne_zero hs hm) (mul_ne_zero (mul_ne_zero (hu _) (hu _)) (hu _))

lemma ordinaryDP4_const {L : Type} [Field L] [CharZero L] {u : Vec5 L}
    (δ : Derivation ℚ L L) (hu : ∀ r : Fin 5, δ (u r) = 0)
    (α : Fin 10) (j : Fin 2) :
    logDer δ (ordinaryDP4 α u j) = 0 := by
  fin_cases α <;> fin_cases j <;>
    simp [logDer, ordinaryDP4, keptTriple, Derivation.leibniz_div, hu]

lemma ordinaryDP4_det {L : Type} [Field L] [CharZero L] {a b c₁ c₂ : L} {g₁ g₂ : Vec5 L}
    (D₀ D₁ : Derivation ℚ L L)
    (a₀ : D₀ a = 1) (a₁ : D₁ a = 0)
    (b₀ : D₀ b = 0) (b₁ : D₁ b = 1)
    (c10 : D₀ c₁ = -(g₁ 0 * g₂ 3 - g₁ 3 * g₂ 0) / (g₁ 2 * g₂ 3 - g₁ 3 * g₂ 2))
    (c11 : D₁ c₁ = -(g₁ 1 * g₂ 3 - g₁ 3 * g₂ 1) / (g₁ 2 * g₂ 3 - g₁ 3 * g₂ 2))
    (c20 : D₀ c₂ = (g₁ 0 * g₂ 2 - g₁ 2 * g₂ 0) / (g₁ 2 * g₂ 3 - g₁ 3 * g₂ 2))
    (c21 : D₁ c₂ = (g₁ 1 * g₂ 2 - g₁ 2 * g₂ 1) / (g₁ 2 * g₂ 3 - g₁ 3 * g₂ 2))
    (he₁ : a * g₁ 0 + b * g₁ 1 + c₁ * g₁ 2 + c₂ * g₁ 3 + g₁ 4 = 0)
    (he₂ : a * g₂ 0 + b * g₂ 1 + c₁ * g₂ 2 + c₂ * g₂ 3 + g₂ 4 = 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hm : g₁ 2 * g₂ 3 - g₁ 3 * g₂ 2 ≠ 0) (α : Fin 10) :
    area D₀ D₁ (ordinaryDP4 α ![a, b, c₁, c₂, 1]) =
      ratioDP4 α ![a, b, c₁, c₂, 1] g₁ g₂ / (g₁ 2 * g₂ 3 - g₁ 3 * g₂ 2) := by
  have hg14 : g₁ 4 = -(a * g₁ 0 + b * g₁ 1 + c₁ * g₁ 2 + c₂ * g₁ 3) := by
    linear_combination he₁
  have hg24 : g₂ 4 = -(a * g₂ 0 + b * g₂ 1 + c₁ * g₂ 2 + c₂ * g₂ 3) := by
    linear_combination he₂
  set M := g₁ 2 * g₂ 3 - g₁ 3 * g₂ 2 with hM_def
  have hM : M ≠ 0 := hm
  fin_cases α <;>
    simp [area, logDer, ordinaryDP4, ratioDP4, tenPairs, keptTriple, tenSign,
      Derivation.leibniz_div, smul_eq_mul, a₀, a₁, b₀, b₁, c10, c11, c20, c21] <;>
    simp only [inv_eq_one_div] <;>
    field_simp [ha, hb, hc₁, hc₂, hM] <;>
    (try rw [hg14]) <;>
    (try rw [hg24]) <;>
    (try rw [hM_def]) <;>
    ring

abbrev ModeDP4 (m : ℕ) := Option (Fin m → Fin 10)

def pairDP4 {L : Type} [Field L] {m : ℕ} [NeZero m] (z : Slot m → L)
    (c₁ c₂ : Fin m → L) (i : Fin m) : ModeDP4 m → Fin 2 → L
  | none => ![CubicSurfaces.shear z i, z (some (i, 1))]
  | some α => ordinaryDP4 (α i) (liftDP4 z c₁ c₂ i)

def localJacDP4 {L : Type} [Field L] {m : ℕ} [NeZero m] (Q₁ Q₂ : QuadricForm)
    (z : Slot m → L) (c₁ c₂ : Fin m → L) (i : Fin m) : ModeDP4 m → L
  | none => minorDP4 Q₁ Q₂ z c₁ c₂ i 2 3 / (CubicSurfaces.shear z i * z (some (i, 1)))
  | some α => ratioDP4 (α i) (liftDP4 z c₁ c₂ i)
      (gradDP4 Q₁ z c₁ c₂ i) (gradDP4 Q₂ z c₁ c₂ i)

def functionsDP4 {L : Type} [Field L] {m : ℕ} [NeZero m] (z : Slot m → L)
    (c₁ c₂ : Fin m → L) (a : ModeDP4 m) : Slot m → L
  | none => z none
  | some (i, j) => pairDP4 z c₁ c₂ i a j

def jacDP4 {L : Type} [Field L] {m : ℕ} [NeZero m] (Q₁ Q₂ : QuadricForm)
    (z : Slot m → L) (c₁ c₂ : Fin m → L) (a : ModeDP4 m) : L :=
  (z none)⁻¹ * ∏ i : Fin m, localJacDP4 Q₁ Q₂ z c₁ c₂ i a / minorDP4 Q₁ Q₂ z c₁ c₂ i 2 3

def ValidDP4 {L : Type} [Field L] {m : ℕ} (Q₁ Q₂ : QuadricForm)
    (z : Slot m → L) (c₁ c₂ : Fin m → L) : ModeDP4 m → Prop
  | none => True
  | some α => ∀ i : Fin m, minorDP4 Q₁ Q₂ z c₁ c₂ i (tenPairs (α i)).1 (tenPairs (α i)).2 ≠ 0

private lemma ModelDP4.lift_ne {L : Type} [Field L] [CharZero L] {m : ℕ}
    {Q₁ Q₂ : QuadricForm} {z : Slot m → L} {c₁ c₂ : Fin m → L}
    (s : ModelDP4 Q₁ Q₂ z c₁ c₂) (i : Fin m) (r : Fin 5) :
    liftDP4 z c₁ c₂ i r ≠ 0 := by
  have hn := s.basis.1.ne_zero
  fin_cases r
  · exact hn (some (i, 0))
  · exact hn (some (i, 1))
  · exact s.c1_ne i
  · exact s.c2_ne i
  · exact one_ne_zero

private lemma ModelDP4.available {L : Type} [Field L] [CharZero L] {m : ℕ} [NeZero m]
    {Q₁ Q₂ : QuadricForm} {z : Slot m → L} {c₁ c₂ : Fin m → L}
    (s : ModelDP4 Q₁ Q₂ z c₁ c₂) {a : ModeDP4 m} (ha : ValidDP4 Q₁ Q₂ z c₁ c₂ a) :
    (∀ j : Slot m, functionsDP4 z c₁ c₂ a j ≠ 0) ∧ jacDP4 Q₁ Q₂ z c₁ c₂ a ≠ 0 := by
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
    | some α =>
      exact ordinaryDP4_ne (s.lift_ne i) (α i) j
  · refine mul_ne_zero (inv_ne_zero (hn none)) (prod_ne_zero_iff.mpr fun i _ =>
      div_ne_zero ?_ (s.m23_ne i))
    cases a with
    | none => exact div_ne_zero (s.m23_ne i) (mul_ne_zero (hs i) (hn (some (i, 1))))
    | some α =>
      apply ratioDP4_ne (s.lift_ne i)
      have hmin := ha i
      rwa [minorDP4, q5Value_jacMinorPoly] at hmin

private lemma ModelDP4.area_eq {L : Type} [Field L] [CharZero L] {m : ℕ} [NeZero m]
    {Q₁ Q₂ : QuadricForm} {z : Slot m → L} {c₁ c₂ : Fin m → L}
    (s : ModelDP4 Q₁ Q₂ z c₁ c₂) (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2)
    (i : Fin m) (a : ModeDP4 m) :
    area (pd s.basis i 0) (pd s.basis i 1) (pairDP4 z c₁ c₂ i a) =
      localJacDP4 Q₁ Q₂ z c₁ c₂ i a / minorDP4 Q₁ Q₂ z c₁ c₂ i 2 3 := by
  have hn := s.basis.1.ne_zero
  cases a with
  | none =>
    simp [pairDP4, area, logDer, pd_shear, pd_entry, localJacDP4]
    have := s.m23_ne i
    field_simp
  | some α =>
    rw [pairDP4, localJacDP4]
    have hm23 : gradDP4 Q₁ z c₁ c₂ i 2 * gradDP4 Q₂ z c₁ c₂ i 3 -
        gradDP4 Q₁ z c₁ c₂ i 3 * gradDP4 Q₂ z c₁ c₂ i 2 = minorDP4 Q₁ Q₂ z c₁ c₂ i 2 3 := by
      rw [minorDP4, q5Value_jacMinorPoly]
      rfl
    rw [← hm23]
    apply ordinaryDP4_det (pd s.basis i 0) (pd s.basis i 1)
      (by simp [pd_entry]) (by simp [pd_entry])
      (by simp [pd_entry]) (by simp [pd_entry])
    · rw [(s.implicit (pd s.basis i 0) i).1]
      simp [pd_entry, minorDP4, q5Value_jacMinorPoly, gradDP4]
    · rw [(s.implicit (pd s.basis i 1) i).1]
      simp [pd_entry, minorDP4, q5Value_jacMinorPoly, gradDP4]
    · rw [(s.implicit (pd s.basis i 0) i).2]
      simp [pd_entry, minorDP4, q5Value_jacMinorPoly, gradDP4]
    · rw [(s.implicit (pd s.basis i 1) i).2]
      simp [pd_entry, minorDP4, q5Value_jacMinorPoly, gradDP4]
    · have he := euler_quadric_val h₁ (liftDP4 z c₁ c₂ i)
      rw [s.eq1 i, mul_zero, Fin.sum_univ_five] at he
      simpa [liftDP4, gradDP4] using he
    · have he := euler_quadric_val h₂ (liftDP4 z c₁ c₂ i)
      rw [s.eq2 i, mul_zero, Fin.sum_univ_five] at he
      simpa [liftDP4, gradDP4] using he
    · exact hn (some (i, 0))
    · exact hn (some (i, 1))
    · exact s.c1_ne i
    · exact s.c2_ne i
    · rw [hm23]; exact s.m23_ne i

private lemma ModelDP4.off_block {L : Type} [Field L] [CharZero L] {m : ℕ} [NeZero m]
    {Q₁ Q₂ : QuadricForm} {z : Slot m → L} {c₁ c₂ : Fin m → L}
    (s : ModelDP4 Q₁ Q₂ z c₁ c₂) (a : ModeDP4 m) (i k : Fin m) (hlt : k < i) (j r : Fin 2) :
    logDer (pd s.basis i j) (pairDP4 z c₁ c₂ k a r) = 0 := by
  have hk := hlt.ne
  have hi : 0 ≠ i := (Fin.zero_le k).trans_lt hlt |>.ne
  cases a with
  | none =>
    by_cases hz : k = 0 <;> fin_cases r <;>
      simp [pairDP4, logDer, CubicSurfaces.shear, hz, linear, Derivation.leibniz,
        pd_entry, hk, hi]
  | some α =>
    rw [pairDP4]
    apply ordinaryDP4_const
    intro t
    fin_cases t
    · simp [liftDP4, pd_entry, hk]
    · simp [liftDP4, pd_entry, hk]
    · dsimp [liftDP4]
      rw [(s.implicit (pd s.basis i j) k).1]
      simp [pd_entry, hk]
    · dsimp [liftDP4]
      rw [(s.implicit (pd s.basis i j) k).2]
      simp [pd_entry, hk]
    · exact (pd s.basis i j).map_one_eq_zero

private theorem ModelDP4.determinant {L : Type} [Field L] [CharZero L] {m : ℕ} [NeZero m]
    {Q₁ Q₂ : QuadricForm} {z : Slot m → L} {c₁ c₂ : Fin m → L}
    (s : ModelDP4 Q₁ Q₂ z c₁ c₂) (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2)
    (a : ModeDP4 m) :
    jacDP4 Q₁ Q₂ z c₁ c₂ a =
      (kaehlerBasis s.basis).det (fun j => dlog ℚ (functionsDP4 z c₁ c₂ a j)) := by
  symm
  let b := kaehlerBasis s.basis
  let A := b.toMatrix (fun j => dlog ℚ (functionsDP4 z c₁ c₂ a j))
  change A.det = _
  have h₁' (i : Fin m) (j : Fin 2) : A (some (i, j)) none = 0 := by
    rw [show A (some (i, j)) none = _ from jac_entry _ _ _ _, functionsDP4, logDer]
    simp [b, deriv_apply]
  have h₂' (i : Fin m) (j : Fin 2) (k : Fin m) (r : Fin 2) (hl : k < i) :
      A (some (i, j)) (some (k, r)) = 0 := by
    dsimp [A]
    rw [jac_entry]
    exact s.off_block a i k hl j r
  rw [det_blocks h₁' h₂', jacDP4]
  refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun i _ => ?_)
  · dsimp [A]
    rw [jac_entry, functionsDP4, logDer]
    simp [b, deriv_apply]
  · unfold blockDet
    dsimp [A]
    simp only [jac_entry]
    exact s.area_eq h₁ h₂ i a

/-! ## Ultraproduct transfer, relative Jacobian inequality, and placewise balance -/

private def scaleDP4 {Q₁ Q₂ : QuadricForm} {m K l n : ℕ} {ι : Type}
    (w : ι → BatchDP4 Q₁ Q₂ m K l n) (i : ι) : ℝ :=
  Real.log (w i).size

private lemma tendsto_scaleDP4 {Q₁ Q₂ : QuadricForm} {m K l n : ℕ} {ι : Type}
    {u : Ultrafilter ι} {w : ι → BatchDP4 Q₁ Q₂ m K l n}
    (ht : Tendsto (fun i => (w i).size) u atTop) :
    Tendsto (scaleDP4 w) u atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht)

private lemma cheap_dp4 {Q₁ Q₂ : QuadricForm} {m K l n : ℕ} {ι : Type}
    {u : Ultrafilter ι} {w : ι → BatchDP4 Q₁ Q₂ m K l n}
    (ht : Tendsto (fun i => (w i).size) u atTop) :
    ∀ a : generatedDP4 (coordinatesDP4 u w) (ext1DP4 u w) (ext2DP4 u w),
      ∃ C, ∀ᶠ i in u, height (a.val.rep i) ≤ C * scaleDP4 w i := by
  let S : Subfield (Limit u) := Ultrafield.bddHeight (tendsto_scaleDP4 ht)
  let T : IntermediateField ℚ (Limit u) := S.toIntermediateField (fun q => by simp)
  have he {d : ℕ} (z : ι → ℤ) (hz : ∀ i, (z i).natAbs ≤ (w i).size ^ d) :
      up u (fun i => (z i : ℚ)) ∈ S := by
    apply Ultrafield.mk_mem_bddHeight.mpr
    exact ⟨d, .of_forall fun i => int_height (le_trans (by decide) (w i).pos) (hz i)⟩
  have hquot_mem (j : Fin m) (r : Fin 5) :
      up u (fun i => ((w i).pts j r : ℚ) / ((w i).pts j 4 : ℚ)) ∈ S := by
    have hgr := he (fun i => (w i).pts j r) (fun i => ((w i).chart j).small r)
    have hg4 := he (fun i => (w i).pts j 4) (fun i => ((w i).chart j).small 4)
    have hm := S.mul_mem hgr (S.inv_mem hg4)
    rw [up, ← Ultrafield.mk_inv, ← map_mul, Pi.mul_def] at hm
    convert hm using 1
    exact congrArg (up u) (funext fun _ => div_eq_mul_inv _ _)
  have hi : generatedDP4 (coordinatesDP4 u w) (ext1DP4 u w) (ext2DP4 u w) ≤ T := by
    refine adjoin_le_iff.mpr (Set.union_subset (Set.union_subset ?_ ?_) ?_)
    · rintro _ ⟨j, rfl⟩
      match j with
      | none =>
        exact he (d := 2 * K + 1) (fun i => CubicSurfaces.slope (w i).size K)
          (fun _ => by simp [CubicSurfaces.slope])
      | some (j, k) =>
        fin_cases k
        · exact show _ ∈ S from by
            simpa [coordinatesDP4, BatchDP4.coord, params, proj, frame, packBase] using
              hquot_mem j 0
        · exact show _ ∈ S from by
            simpa [coordinatesDP4, BatchDP4.coord, params, proj, frame, packBase] using
              hquot_mem j 1
    · rintro _ ⟨j, rfl⟩
      exact show _ ∈ S from by
        simpa [ext1DP4, BatchDP4.c1, frame5] using hquot_mem j 2
    · rintro _ ⟨j, rfl⟩
      exact show _ ∈ S from by
        simpa [ext2DP4, BatchDP4.c2, frame5] using hquot_mem j 3
  exact fun a => Ultrafield.mem_bddHeight.mp (show a.val ∈ S from hi a.property)

private def incomeDP4 {Q₁ Q₂ : QuadricForm} {m K l n : ℕ} [NeZero m]
    (w : BatchDP4 Q₁ Q₂ m K l n) (v : Place ℚ) (a : ModeDP4 m) : ℝ :=
  v.weight * (Real.log (v.abv (jacDP4 Q₁ Q₂ w.coord w.c1 w.c2 a)) -
    penalty v (functionsDP4 w.coord w.c1 w.c2 a))

private def EstimateDP4 {Q₁ Q₂ : QuadricForm} {m K l n : ℕ} [NeZero m]
    (w : BatchDP4 Q₁ Q₂ m K l n) : Prop :=
  ∀ sel : Place ℚ → ModeDP4 m,
    (∀ v, ValidDP4 Q₁ Q₂ w.coord w.c1 w.c2 (sel v)) →
      (∑ᶠ v, incomeDP4 w v (sel v)) ≤ Real.log w.size

private structure CleanDP4 {Q₁ Q₂ : QuadricForm} {m K l n : ℕ} [NeZero m]
    (w : BatchDP4 Q₁ Q₂ m K l n) : Prop where
  base : ∀ j : Slot m, w.coord j ≠ 0
  c1_ne : ∀ i : Fin m, w.c1 i ≠ 0
  c2_ne : ∀ i : Fin m, w.c2 i ≠ 0
  shear : ∀ i : Fin m, CubicSurfaces.shear w.coord i ≠ 0

private lemma CleanDP4.lift_ne {Q₁ Q₂ : QuadricForm} {m K l n : ℕ} [NeZero m]
    {w : BatchDP4 Q₁ Q₂ m K l n} (s : CleanDP4 w) (i : Fin m) (r : Fin 5) :
    liftDP4 w.coord w.c1 w.c2 i r ≠ 0 := by
  fin_cases r
  · exact s.base (some (i, 0))
  · exact s.base (some (i, 1))
  · exact s.c1_ne i
  · exact s.c2_ne i
  · exact one_ne_zero

private lemma through_add {ι : Type} {u : Ultrafilter ι} (a b : ι → ℚ) :
    up u (fun i => a i + b i) = up u a + up u b :=
  map_add (up u) a b

private lemma supply_dp4 {Q₁ Q₂ : QuadricForm}
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2) (hs : SmoothPair Q₁ Q₂)
    {m K l n : ℕ} [NeZero m] {ι : Type}
    {u : Ultrafilter ι} {w : ι → BatchDP4 Q₁ Q₂ m K l n}
    (ht : Tendsto (fun i => (w i).size) u atTop)
    (hi : AlgebraicIndependent ℚ (coordinatesDP4 u w)) :
    ∀ᶠ i in u, CleanDP4 (w i) ∧ EstimateDP4 (w i) := by
  let z0 := coordinatesDP4 u w
  let c10 := ext1DP4 u w
  let c20 := ext2DP4 u w
  let E := generatedDP4 z0 c10 c20
  let φ : E →+* Limit u := E.val.toRingHom
  let z := basePointsDP4 z0 c10 c20
  let c₁ := ext1PointsDP4 z0 c10 c20
  let c₂ := ext2PointsDP4 z0 c10 c20
  have : Algebra.EssFiniteType ℚ E := fin_generated_dp4 z0 c10 c20
  have s : ModelDP4 Q₁ Q₂ z c₁ c₂ := model_dp4 h₁ h₂ hs hi
  have hzval (j : Slot m) : up u (fun i => (w i).coord j) = φ (z j) := rfl
  have hc1val (j : Fin m) : up u (fun i => (w i).c1 j) = φ (c₁ j) := rfl
  have hc2val (j : Fin m) : up u (fun i => (w i).c2 j) = φ (c₂ j) := rfl
  have hliftval (j : Fin m) (r : Fin 5) :
      up u (fun i => liftDP4 (w i).coord (w i).c1 (w i).c2 j r) =
        φ (liftDP4 z c₁ c₂ j r) := by
    fin_cases r
    · exact hzval (some (j, 0))
    · exact hzval (some (j, 1))
    · exact hc1val j
    · exact hc2val j
    · exact (map_one (up u)).trans (map_one φ).symm
  have hgval (G : QuadricForm) (j : Fin m) (r : Fin 5) :
      up u (fun i => gradDP4 G (w i).coord (w i).c1 (w i).c2 j r) =
        φ (gradDP4 G z c₁ c₂ j r) := by
    rw [map_gradDP4]
    exact up_q5Value u w j (pderiv r G)
  have hmval (j : Fin m) (r₁ r₂ : Fin 5) :
      up u (fun i => minorDP4 Q₁ Q₂ (w i).coord (w i).c1 (w i).c2 j r₁ r₂) =
        φ (minorDP4 Q₁ Q₂ z c₁ c₂ j r₁ r₂) := by
    rw [map_minorDP4]
    exact up_q5Value u w j (jacMinorPoly Q₁ Q₂ r₁ r₂)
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
  have hfval (a : ModeDP4 m) (j : Slot m) :
      up u (fun i => functionsDP4 (w i).coord (w i).c1 (w i).c2 a j) =
        φ (functionsDP4 z c₁ c₂ a j) := by
    rcases j with _ | ⟨j, k⟩
    · exact hzval none
    cases a with
    | none =>
      fin_cases k
      · exact hshearval j
      · exact hzval (some (j, 1))
    | some α =>
      simp only [functionsDP4, pairDP4]
      generalize α j = β
      fin_cases β <;> fin_cases k <;>
        simp [ordinaryDP4, keptTriple, div_eq_mul_inv, through_mul, through_inv, hliftval]
  have hlocalval (a : ModeDP4 m) (j : Fin m) :
      up u (fun i => localJacDP4 Q₁ Q₂ (w i).coord (w i).c1 (w i).c2 j a) =
        φ (localJacDP4 Q₁ Q₂ z c₁ c₂ j a) := by
    cases a with
    | none =>
      simp [localJacDP4, div_eq_mul_inv, through_mul, through_inv,
        hmval, hshearval, hzval]
    | some α =>
      simp only [localJacDP4]
      generalize α j = β
      fin_cases β <;>
        simp [ratioDP4, tenPairs, keptTriple, tenSign, sub_eq_add_neg, div_eq_mul_inv,
          through_add, through_mul, through_inv, through_neg, hliftval, hgval]
  have hjval (a : ModeDP4 m) :
      up u (fun i => jacDP4 Q₁ Q₂ (w i).coord (w i).c1 (w i).c2 a) =
        φ (jacDP4 Q₁ Q₂ z c₁ c₂ a) := by
    simp only [jacDP4, div_eq_mul_inv, through_mul, through_inv, through_prod,
      hzval, hlocalval, hmval, map_prod, map_mul, map_inv₀]
  have hvalid : ∀ᶠ i in u, ∀ a : ModeDP4 m,
      ValidDP4 Q₁ Q₂ (w i).coord (w i).c1 (w i).c2 a → ValidDP4 Q₁ Q₂ z c₁ c₂ a := by
    have he : ∀ᶠ i in u, ∀ j β,
        minorDP4 Q₁ Q₂ z c₁ c₂ j (tenPairs β).1 (tenPairs β).2 = 0 →
          minorDP4 Q₁ Q₂ (w i).coord (w i).c1 (w i).c2 j (tenPairs β).1 (tenPairs β).2 = 0 := by
      refine eventually_all.mpr fun j => eventually_all.mpr fun β => ?_
      by_cases hm0 : minorDP4 Q₁ Q₂ z c₁ c₂ j (tenPairs β).1 (tenPairs β).2 = 0
      · have h' := Ultrafield.mk_eq_zero.mp
          ((hmval j (tenPairs β).1 (tenPairs β).2).trans (by rw [hm0, map_zero]))
        exact h'.mono fun _ e _ => e
      · exact .of_forall fun _ h' => (hm0 h').elim
    filter_upwards [he] with i hi_m a ha
    cases a with
    | none => trivial
    | some α => exact fun j hm0 => ha j (hi_m j (α j) hm0)
  let A := {a : ModeDP4 m // ValidDP4 Q₁ Q₂ z c₁ c₂ a}
  have : Nonempty A := ⟨⟨none, trivial⟩⟩
  have hm (a : A) := s.available a.property
  have cost : NegligibleFieldCost u (scaleDP4 w) (fun _ => ℚ) :=
    ⟨fun _ => 1, fun _ => zero_lt_one,
      fun _ => (tendsto_scaleDP4 ht).eventually (eventually_ge_atTop _)⟩
  have hJ := relativeJacobianBound (F := fun _ => ℚ) (E := fun _ => ℚ)
    (rep_eval φ) ⟨1, fun _ => (Module.finrank_self ℚ).le⟩
    (tendsto_scaleDP4 ht) cost (cheap_dp4 ht)
    (kaehlerBasis s.basis) (fun a : A => functionsDP4 z c₁ c₂ a.val) (fun a => (hm a).1)
    (fun a => jacDP4 Q₁ Q₂ z c₁ c₂ a.val) (fun a => s.determinant h₁ h₂ a.val)
    (fun a => (hm a).2) zero_lt_one
  have he_f := eventually_all.mpr fun a => eventually_all.mpr fun j =>
    Ultrafield.mk_eq_iff.mp (hfval a j)
  have he_j := eventually_all.mpr fun a => Ultrafield.mk_eq_iff.mp (hjval a)
  have hest : ∀ᶠ i in u, EstimateDP4 (w i) := by
    filter_upwards [hJ, hvalid, he_f, he_j] with i hJ hv hef hej sel hsel
    specialize hJ (fun v => ⟨sel v, hv _ (hsel v)⟩)
    rw [charge_self, zero_add, one_mul] at hJ
    have hh (a : ModeDP4 m) :
        functionsDP4 (w i).coord (w i).c1 (w i).c2 a =
          fun j => (φ (functionsDP4 z c₁ c₂ a j)).rep i := funext (hef a)
    simp only [incomeDP4, hej, hh]
    exact hJ
  have hc_ne : ∀ᶠ i in u, ∀ j, (w i).coord j ≠ 0 :=
    eventually_all.mpr fun j => Ultrafield.mk_ne_zero.mp (hi.ne_zero j)
  have hc1_ne : ∀ᶠ i in u, ∀ j, (w i).c1 j ≠ 0 := by
    refine eventually_all.mpr fun j => Ultrafield.mk_ne_zero.mp ?_
    rw [show (Ultrafield.mk (u := u) fun i => (w i).c1 j) = _ from hc1val j]
    exact (map_ne_zero_iff φ φ.injective).mpr (s.c1_ne j)
  have hc2_ne : ∀ᶠ i in u, ∀ j, (w i).c2 j ≠ 0 := by
    refine eventually_all.mpr fun j => Ultrafield.mk_ne_zero.mp ?_
    rw [show (Ultrafield.mk (u := u) fun i => (w i).c2 j) = _ from hc2val j]
    exact (map_ne_zero_iff φ φ.injective).mpr (s.c2_ne j)
  have hs_ne : ∀ᶠ i in u, ∀ j, CubicSurfaces.shear (w i).coord j ≠ 0 := by
    refine eventually_all.mpr fun j => Ultrafield.mk_ne_zero.mp ?_
    rw [show (Ultrafield.mk (u := u) fun i => CubicSurfaces.shear (w i).coord j) = _ from
      hshearval j]
    exact (map_ne_zero_iff φ φ.injective).mpr (shear_ne s.basis j)
  filter_upwards [hc_ne, hc1_ne, hc2_ne, hs_ne, hest] with i hci hc1i hc2i hsi hei
  exact ⟨⟨hci, hc1i, hc2i, hsi⟩, hei⟩

private theorem few_of_estimate_dp4 {Q₁ Q₂ : QuadricForm}
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2) (hs : SmoothPair Q₁ Q₂)
    {m K l n : ℕ} [NeZero m] (hl : budget n ≤ l) (hk : budget n + (K + 3) ≤ stock l n)
    (e : ∃ X₀, ∀ w : BatchDP4 Q₁ Q₂ m K l n,
      X₀ ≤ w.size → CleanDP4 w → EstimateDP4 w → False) :
    FewDP4 Q₁ Q₂ K l n := by
  apply few_of_limits_dp4 (m := m) h₁ h₂ hl hk
  intro ι u w ht hi
  obtain ⟨X₀, h₀⟩ := e
  obtain ⟨i, hx, hc, he⟩ :=
    ((ht.eventually (eventually_ge_atTop X₀)).and (supply_dp4 h₁ h₂ hs ht hi)).exists
  exact h₀ (w i) hx hc he

/-! ## Local ordinary and special costs and the product-formula balance -/

open SquarefreeBoxes (contribution contribution_mean contribution_fin contribution_inf
  ord ord_nat step_le_ord unit_coprime int_le)

private def baselineDP4 {Q₁ Q₂ : QuadricForm} {m K l n : ℕ} (E : LossDP4 Q₁ Q₂)
    (w : BatchDP4 Q₁ Q₂ m K l n) (v : Place ℚ) (i : Fin m) : ℝ :=
  log (v.abv (w.pts i 4)) - arch v (K * log w.size) - E.e v

private lemma normalize_dp4 {X K : ℕ} (v : Place ℚ) {x : Point5}
    (hb : Small5 (X ^ K) x) (hw : x 4 ≠ 0) :
    ∃ t : ℚ, t ≠ 0 ∧ log (v.abv (x 4)) - arch v (K * log X) ≤ log (v.abv t) ∧
      UnitBox5 v (fun j => t * frame5 x ℚ j) ∧
      ∃ r : Fin 5, v.abv (t * frame5 x ℚ r) = 1 := by
  obtain ⟨r, _, hr⟩ := exists_max_image univ
    (fun j : Fin 5 => v.abv (x j)) univ_nonempty
  have hw' : (x 4 : ℚ) ≠ 0 := by exact_mod_cast hw
  have hr_pos : 0 < v.abv (x r) :=
    (v.abv.pos hw').trans_le (hr 4 (mem_univ 4))
  have hr0 : (x r : ℚ) ≠ 0 :=
    fun hh => hr_pos.ne' (by rw [hh, map_zero])
  have he (j : Fin 5) :
      ((x 4 : ℚ) / (x r : ℚ)) * frame5 x ℚ j = (x j : ℚ) / (x r : ℚ) := by
    unfold frame5
    field_simp
  refine ⟨(x 4 : ℚ) / (x r : ℚ), div_ne_zero hw' hr0, ?_, ?_, r, ?_⟩
  · rw [map_div₀, log_div (v.abv.pos hw').ne' hr_pos.ne']
    exact sub_le_sub_left (log_int_le v _ (by exact_mod_cast hr0) (hb r)) _
  · intro j
    dsimp only
    rw [he, map_div₀]
    exact (div_le_one hr_pos).mpr (hr j (mem_univ j))
  · rw [he, div_self hr0, map_one]

private lemma tenSign_abv_one (v : Place ℚ) (α : Fin 10) :
    v.abv (tenSign α : ℚ) = 1 := by
  fin_cases α <;>
    simp [tenSign, v.abv.map_neg, v.abv.map_one]

private lemma denom_penalty_dp4 (v : Place ℚ) {u g₁ g₂ : Vec5 ℚ} {t : ℚ}
    (hu_ne : ∀ r : Fin 5, u r ≠ 0) (ht : t ≠ 0)
    (hbox : UnitBox5 v (fun r => t * u r)) (α : Fin 10) :
    let tr := keptTriple α
    let p := tenPairs α
    let denom : ℚ := (t * u tr.1) * (t * u tr.2.1) * (t * u tr.2.2)
    denom ≠ 0 ∧
      v.abv (ratioDP4 α u g₁ g₂) =
        v.abv (t * (t ^ 2 * (g₁ p.1 * g₂ p.2 - g₁ p.2 * g₂ p.1)) / denom) ∧
      penalty v (ordinaryDP4 α u) + log (v.abv denom) ≤ 0 := by
  intro tr p denom
  have hA0 : t * u tr.1 ≠ 0 := mul_ne_zero ht (hu_ne tr.1)
  have hA1 : t * u tr.2.1 ≠ 0 := mul_ne_zero ht (hu_ne tr.2.1)
  have hA2 : t * u tr.2.2 ≠ 0 := mul_ne_zero ht (hu_ne tr.2.2)
  have hdenom_ne : denom ≠ 0 := mul_ne_zero (mul_ne_zero hA0 hA1) hA2
  have hratio_eq :
      v.abv (ratioDP4 α u g₁ g₂) =
        v.abv (t * (t ^ 2 * (g₁ p.1 * g₂ p.2 - g₁ p.2 * g₂ p.1)) / denom) := by
    dsimp [ratioDP4, denom, tr, p]
    rw [map_div₀, map_mul, tenSign_abv_one, one_mul, ← map_div₀]
    congr 1
    have hu0 := hu_ne (keptTriple α).1
    have hu1 := hu_ne (keptTriple α).2.1
    have hu2 := hu_ne (keptTriple α).2.2
    field_simp [ht, hu0, hu1, hu2]
  refine ⟨hdenom_ne, hratio_eq, ?_⟩
  have hb0 : v.abv (t * u tr.1) ≤ 1 := hbox tr.1
  have hb1 : v.abv (t * u tr.2.1) ≤ 1 := hbox tr.2.1
  have hb2 : v.abv (t * u tr.2.2) ≤ 1 := hbox tr.2.2
  have hdenom_le1 : v.abv denom ≤ 1 := by
    dsimp [denom]
    rw [map_mul, map_mul]
    exact (mul_le_of_le_one_right (by positivity) hb2).trans
      ((mul_le_of_le_one_right (by positivity) hb1).trans hb0)
  cases v with
  | inf w =>
    have hpen0 : penalty (Place.inf w) (ordinaryDP4 α u) = 0 := by
      have hle := penalty_le (Place.inf w) (ordinaryDP4 α u)
      have hnn := penalty_nonneg (Place.inf w) (ordinaryDP4 α u)
      have hst : step (Place.inf w) = 0 := rfl
      linarith
    rw [hpen0, zero_add]
    exact log_nonpos ((Place.inf w).abv.pos hdenom_ne).le hdenom_le1
  | fin w =>
    by_cases hlt : w.abv denom < 1
    · have hpen : penalty w.place (ordinaryDP4 α u) ≤ -log (w.abv denom) := by
        refine (penalty_le w.place _).trans ?_
        rw [step_eq_log]
        exact AbcCounting.log_step_le w hdenom_ne hlt
      change penalty w.place (ordinaryDP4 α u) + log (w.abv denom) ≤ 0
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
      have heq : w.abv ((t * u tr.1) * (t * u tr.2.1) * (t * u tr.2.2)) = 1 := hdenom_eq1
      rw [map_mul, map_mul] at heq
      have ⟨h01, h2_one⟩ := factor_one (by positivity) (w.abv.nonneg _)
        ((mul_le_of_le_one_right (by positivity) hb1).trans hb0) hb2 heq
      have ⟨h0_one, h1_one⟩ := factor_one (w.abv.nonneg _) (w.abv.nonneg _) hb0 hb1 h01
      have hunit_ord : ∀ j : Fin 2, w.abv (ordinaryDP4 α u j) = 1 := by
        intro j
        fin_cases j
        · change w.abv (u tr.1 / u tr.2.2) = 1
          rw [show u tr.1 / u tr.2.2 = (t * u tr.1) / (t * u tr.2.2) by
            field_simp [ht, hu_ne tr.2.2], map_div₀, h0_one, h2_one, div_one]
        · change w.abv (u tr.2.1 / u tr.2.2) = 1
          rw [show u tr.2.1 / u tr.2.2 = (t * u tr.2.1) / (t * u tr.2.2) by
            field_simp [ht, hu_ne tr.2.2], map_div₀, h1_one, h2_one, div_one]
      change penalty w.place (ordinaryDP4 α u) + log (w.abv denom) ≤ 0
      rw [penalty_of_unit hunit_ord, hdenom_eq1, log_one, add_zero]

private lemma CleanDP4.ordinary_bound {Q₁ Q₂ : QuadricForm} {m K l n : ℕ} [NeZero m]
    {w : BatchDP4 Q₁ Q₂ m K l n} (s : CleanDP4 w)
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2)
    (E : LossDP4 Q₁ Q₂) (v : Place ℚ) (i : Fin m) :
    ∃ α : Fin 10,
      minorDP4 Q₁ Q₂ w.coord w.c1 w.c2 i (tenPairs α).1 (tenPairs α).2 ≠ 0 ∧
      baselineDP4 E w v i + penalty v (pairDP4 w.coord w.c1 w.c2 i (some fun _ => α)) ≤
        log (v.abv (ratioDP4 α (liftDP4 w.coord w.c1 w.c2 i)
          (gradDP4 Q₁ w.coord w.c1 w.c2 i) (gradDP4 Q₂ w.coord w.c1 w.c2 i))) := by
  let u := liftDP4 w.coord w.c1 w.c2 i
  obtain ⟨t, ht, ht', hu, r, hr1⟩ := normalize_dp4 v (w.chart i).small (w.chart i).last
  have huf : u = frame5 (w.pts i) ℚ := w.liftDP4_eq i
  rw [← huf] at hu hr1
  have hQ1 : q5Value Q₁ (fun j => t * u j) = 0 := by
    rw [q5Value_scale h₁, huf, frame5_zero h₁ ℚ (w.chart i).surface.1, mul_zero]
  have hQ2 : q5Value Q₂ (fun j => t * u j) = 0 := by
    rw [q5Value_scale h₂, huf, frame5_zero h₂ ℚ (w.chart i).surface.2, mul_zero]
  obtain ⟨α, hα⟩ := E.bound v (fun j => t * u j) hu ⟨r, hr1⟩ hQ1 hQ2
  have hscale_m :
      q5Value (jacMinorPoly Q₁ Q₂ (tenPairs α).1 (tenPairs α).2) (fun j => t * u j) =
        t ^ 2 * minorDP4 Q₁ Q₂ w.coord w.c1 w.c2 i (tenPairs α).1 (tenPairs α).2 :=
    q5Value_scale (jacMinorPoly_isHomogeneous h₁ h₂ _ _) u t
  rw [hscale_m] at hα
  have hp_pos :
      0 < v.abv (t ^ 2 * minorDP4 Q₁ Q₂ w.coord w.c1 w.c2 i (tenPairs α).1 (tenPairs α).2) :=
    (exp_pos _).trans_le hα
  have hm_ne : minorDP4 Q₁ Q₂ w.coord w.c1 w.c2 i (tenPairs α).1 (tenPairs α).2 ≠ 0 :=
    fun hz => hp_pos.ne' (by rw [hz, mul_zero]; exact AbsoluteValue.map_zero v.abv)
  obtain ⟨hdenom_ne, hratio_eq, hpen_le⟩ :=
    denom_penalty_dp4 v (s.lift_ne i) ht hu α
    (g₁ := gradDP4 Q₁ w.coord w.c1 w.c2 i) (g₂ := gradDP4 Q₂ w.coord w.c1 w.c2 i)
  have hmin_eq :
      gradDP4 Q₁ w.coord w.c1 w.c2 i (tenPairs α).1 *
          gradDP4 Q₂ w.coord w.c1 w.c2 i (tenPairs α).2 -
        gradDP4 Q₁ w.coord w.c1 w.c2 i (tenPairs α).2 *
          gradDP4 Q₂ w.coord w.c1 w.c2 i (tenPairs α).1 =
      minorDP4 Q₁ Q₂ w.coord w.c1 w.c2 i (tenPairs α).1 (tenPairs α).2 := by
    rw [minorDP4, q5Value_jacMinorPoly]
    rfl
  rw [hmin_eq] at hratio_eq
  refine ⟨α, hm_ne, ?_⟩
  change baselineDP4 E w v i + penalty v (ordinaryDP4 α u) ≤
    log (v.abv (ratioDP4 α u (gradDP4 Q₁ w.coord w.c1 w.c2 i)
      (gradDP4 Q₂ w.coord w.c1 w.c2 i)))
  rw [hratio_eq, map_div₀,
    log_div (v.abv.pos (mul_ne_zero ht (mul_ne_zero (pow_ne_zero 2 ht) hm_ne))).ne'
      (v.abv.pos hdenom_ne).ne',
    map_mul, log_mul (v.abv.pos ht).ne' hp_pos.ne']
  have hlog_m :
      -E.e v ≤
        log (v.abv (t ^ 2 * minorDP4 Q₁ Q₂ w.coord w.c1 w.c2 i
          (tenPairs α).1 (tenPairs α).2)) :=
    (le_log_iff_exp_le hp_pos).mpr hα
  dsimp [baselineDP4]
  linarith

private lemma parameter_cost_dp4 {Q₁ Q₂ : QuadricForm} {m K l n : ℕ}
    (w : BatchDP4 Q₁ Q₂ m K l n) (v : Place ℚ) :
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

private lemma function_cost_dp4 {Q₁ Q₂ : QuadricForm} {m K l n : ℕ} [NeZero m]
    (w : BatchDP4 Q₁ Q₂ m K l n) (v : Place ℚ) (a : ModeDP4 m) :
    penalty v (functionsDP4 w.coord w.c1 w.c2 a) ≤
      contribution w.parameter v +
        ∑ i : Fin m, penalty v (pairDP4 w.coord w.c1 w.c2 i a) := by
  have hp := parameter_cost_dp4 w v
  have hn (i : Fin m) (_ : i ∈ (univ : Finset (Fin m))) :=
    penalty_nonneg v (pairDP4 w.coord w.c1 w.c2 i a)
  unfold penalty
  split
  · exact add_nonneg hp.1 (sum_nonneg hn)
  next h =>
    push Not at h
    obtain ⟨_ | ⟨i, j⟩, hj⟩ := h
    · exact (hp.2 hj).trans (le_add_of_nonneg_right (sum_nonneg hn))
    refine le_trans ?_ ((single_le_sum hn (mem_univ i)).trans (le_add_of_nonneg_left hp.1))
    have hh : ¬ ∀ j, v.abv (pairDP4 w.coord w.c1 w.c2 i a j) = 1 := fun h => hj (h j)
    simp [penalty, hh]

private lemma CleanDP4.ordinary_sum {Q₁ Q₂ : QuadricForm} {m K l n : ℕ} [NeZero m]
    {w : BatchDP4 Q₁ Q₂ m K l n} (s : CleanDP4 w)
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2)
    (E : LossDP4 Q₁ Q₂) (v : Place ℚ) :
    ∃ a : ModeDP4 m, ValidDP4 Q₁ Q₂ w.coord w.c1 w.c2 a ∧
      -contribution w.parameter v + (∑ i : Fin m, baselineDP4 E w v i) +
        penalty v (functionsDP4 w.coord w.c1 w.c2 a) ≤
          ∑ i : Fin m, log (v.abv (localJacDP4 Q₁ Q₂ w.coord w.c1 w.c2 i a)) := by
  choose α hα hl using s.ordinary_bound h₁ h₂ E v
  refine ⟨some α, hα, ?_⟩
  have hb :
      ∑ i : Fin m, (baselineDP4 E w v i + penalty v (pairDP4 w.coord w.c1 w.c2 i (some α))) ≤
        ∑ i : Fin m, log (v.abv (localJacDP4 Q₁ Q₂ w.coord w.c1 w.c2 i (some α))) :=
    sum_le_sum fun i _ => hl i
  rw [sum_add_distrib] at hb
  linarith only [hb, function_cost_dp4 w v (some α)]

private lemma BatchDP4.units_fin {Q₁ Q₂ : QuadricForm} {m K l n : ℕ}
    (w : BatchDP4 Q₁ Q₂ m K l n) (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2)
    (v : FinPlace ℚ) (hv : v.abv w.modulus ≠ 1) (i : Fin m) :
    v.abv (w.pts i 4) = 1 ∧ v.abv (w.m23 i) = 1 := by
  have h4 : v.abv (w.pts i 4) = 1 := unit_coprime v (w.coprime i).of_mul_right_left hv
  have hm_int : v.abv (eval (w.pts i) (jacMinorPoly Q₁ Q₂ 2 3)) = 1 :=
    unit_coprime v (w.coprime i).of_mul_right_right hv
  refine ⟨h4, ?_⟩
  dsimp [BatchDP4.m23]
  rw [cast_scale5 (jacMinorPoly_isHomogeneous h₁ h₂ 2 3), map_mul, map_pow, map_inv₀,
    h4, hm_int, inv_one, one_pow, mul_one]

private lemma BatchDP4.proj_bound_fin {Q₁ Q₂ : QuadricForm} {m K l n : ℕ}
    (w : BatchDP4 Q₁ Q₂ m K l n) (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2)
    (v : FinPlace ℚ) (hv : v.abv w.modulus ≠ 1) (i : Fin m) (j : Fin 2) :
    v.abv (w.coord (some (i, j))) ≤ 1 := by
  fin_cases j <;>
    simp [BatchDP4.coord, params, proj, frame, packBase,
      (w.units_fin h₁ h₂ v hv i).1, int_le v]

private lemma BatchDP4.shear_eq {Q₁ Q₂ : QuadricForm} {m K l n : ℕ} [NeZero m]
    (w : BatchDP4 Q₁ Q₂ m K l n) {i : Fin m} (hi : i ≠ 0) :
    CubicSurfaces.shear w.coord i =
      ((labelDP4 Q₁ Q₂ w.size K (w.pts i)).det
        (labelDP4 Q₁ Q₂ w.size K (w.pts 0)) : ℚ) /
        ((w.pts i 4 : ℚ) * (w.pts 0 4 : ℚ)) := by
  have h₁' : (w.pts i 4 : ℚ) ≠ 0 := by exact_mod_cast (w.chart i).last
  have h₂' : (w.pts 0 4 : ℚ) ≠ 0 := by exact_mod_cast (w.chart 0).last
  unfold CubicSurfaces.shear
  simp only [hi, ite_false]
  dsimp [linear, BatchDP4.coord, params, proj, frame]
  rw [labelDP4_det_expand]
  dsimp [cross, packBase]
  push_cast
  field_simp
  ring

private lemma BatchDP4.shear_bound_fin {Q₁ Q₂ : QuadricForm} {m K l n : ℕ} [NeZero m]
    (w : BatchDP4 Q₁ Q₂ m K l n) (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2)
    (v : FinPlace ℚ) (hv : v.abv w.modulus ≠ 1) (i : Fin m) :
    v.abv (CubicSurfaces.shear w.coord i) ≤ if i = 0 then 1 else v.abv w.modulus := by
  split_ifs with hi
  · simp only [CubicSurfaces.shear, hi, ite_true]
    exact w.proj_bound_fin h₁ h₂ v hv 0 0
  · rw [w.shear_eq hi, map_div₀, map_mul, (w.units_fin h₁ h₂ v hv i).1,
      (w.units_fin h₁ h₂ v hv 0).1, one_mul, div_one]
    obtain ⟨z, hz⟩ := w.divides i 0
    rw [hz, Int.cast_mul, Int.cast_natCast, map_mul]
    exact mul_le_of_le_one_right (v.abv.nonneg _) (int_le v z)

private lemma CleanDP4.special_sum {Q₁ Q₂ : QuadricForm} {m K l n : ℕ} [NeZero m]
    {w : BatchDP4 Q₁ Q₂ m K l n} (s : CleanDP4 w)
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2)
    (v : FinPlace ℚ) (hv : v.abv w.modulus ≠ 1) :
    ((m : ℝ) - 2) * ord v.place w.modulus +
      penalty v.place (functionsDP4 w.coord w.c1 w.c2 none) ≤
        ∑ i : Fin m, log (v.abv (localJacDP4 Q₁ Q₂ w.coord w.c1 w.c2 i none)) := by
  have hterm (i : Fin m) :
      (if i = 0 then (0 : ℝ) else ord v.place w.modulus) ≤
        log (v.abv (localJacDP4 Q₁ Q₂ w.coord w.c1 w.c2 i none)) := by
    have hp := v.abv.pos (mul_ne_zero (s.shear i) (s.base (some (i, 1))))
    have hb : v.abv (CubicSurfaces.shear w.coord i * w.coord (some (i, 1))) ≤
        if i = 0 then 1 else v.abv w.modulus := by
      rw [map_mul]
      exact (mul_le_of_le_one_right (v.abv.nonneg _) (w.proj_bound_fin h₁ h₂ v hv i 1)).trans
        (w.shear_bound_fin h₁ h₂ v hv i)
    have hm23_eq : minorDP4 Q₁ Q₂ w.coord w.c1 w.c2 i 2 3 = w.m23 i := by
      unfold minorDP4 BatchDP4.m23
      rw [w.liftDP4_eq i]
    rw [localJacDP4, hm23_eq, map_div₀, (w.units_fin h₁ h₂ v hv i).2, one_div, log_inv]
    refine le_trans ?_ (neg_le_neg (log_le_log hp hb))
    split <;> simp [ord, FinPlace.place]
  have hp := (penalty_le v.place (functionsDP4 w.coord w.c1 w.c2 none)).trans
    (step_le_ord v w.modulus_pos hv)
  refine le_trans ?_ (sum_le_sum (s := univ) fun i _ => hterm i)
  have he (i : Fin m) : (if i = 0 then (0 : ℝ) else ord v.place w.modulus) =
      ord v.place w.modulus - if i = 0 then ord v.place w.modulus else 0 := by
    split <;> simp
  simp only [he, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_eq', mem_univ, ite_true]
  linarith

private lemma CleanDP4.select {Q₁ Q₂ : QuadricForm} {m K l n : ℕ} [NeZero m]
    {w : BatchDP4 Q₁ Q₂ m K l n} (s : CleanDP4 w)
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2)
    (E : LossDP4 Q₁ Q₂) (v : Place ℚ) :
    ∃ a : ModeDP4 m, ValidDP4 Q₁ Q₂ w.coord w.c1 w.c2 a ∧
      ((m : ℝ) - 2) * contribution w.modulus v - contribution w.parameter v +
        (∑ i : Fin m, baselineDP4 E w v i) +
          penalty v (functionsDP4 w.coord w.c1 w.c2 a) ≤
            ∑ i : Fin m, log (v.abv (localJacDP4 Q₁ Q₂ w.coord w.c1 w.c2 i a)) := by
  by_cases hc : contribution w.modulus v = 0
  · rw [hc, mul_zero, zero_sub]
    exact s.ordinary_sum h₁ h₂ E v
  cases v with
  | inf v => exact (hc (contribution_inf v _)).elim
  | fin v =>
    have hv : v.abv w.modulus ≠ 1 := by
      intro he
      apply hc
      rw [show Place.fin v = v.place from rfl, contribution_fin, ord,
        show v.place.abv = v.abv from rfl, he, log_one, neg_zero]
    refine ⟨none, trivial, ?_⟩
    have hu : ∑ i : Fin m, baselineDP4 E w v.place i ≤ 0 := by
      refine sum_nonpos fun i _ => ?_
      rw [baselineDP4, arch_eq_zero (by simp [Place.IsInf, FinPlace.place]),
        show v.place.abv = v.abv from rfl, (w.units_fin h₁ h₂ v hv i).1, log_one, sub_zero]
      exact sub_nonpos.mpr (E.nonneg _)
    rw [show Place.fin v = v.place from rfl, contribution_fin]
    refine le_trans ?_ (s.special_sum h₁ h₂ v hv)
    exact add_le_add_left ((add_le_of_nonpos_right hu).trans
      (sub_le_self _ (parameter_cost_dp4 w v.place).1)) _

private lemma CleanDP4.functions_ne {Q₁ Q₂ : QuadricForm} {m K l n : ℕ} [NeZero m]
    {w : BatchDP4 Q₁ Q₂ m K l n} (s : CleanDP4 w) (a : ModeDP4 m) (j : Slot m) :
    functionsDP4 w.coord w.c1 w.c2 a j ≠ 0 := by
  rcases j with _ | ⟨i, j⟩
  · exact s.base none
  cases a with
  | none =>
    fin_cases j
    · exact s.shear i
    · exact s.base (some (i, 1))
  | some α =>
    exact ordinaryDP4_ne (s.lift_ne i) (α i) j

private lemma CleanDP4.local_ne {Q₁ Q₂ : QuadricForm} {m K l n : ℕ} [NeZero m]
    {w : BatchDP4 Q₁ Q₂ m K l n} (s : CleanDP4 w)
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2)
    {a : ModeDP4 m} (ha : ValidDP4 Q₁ Q₂ w.coord w.c1 w.c2 a) (i : Fin m) :
    localJacDP4 Q₁ Q₂ w.coord w.c1 w.c2 i a ≠ 0 := by
  cases a with
  | none =>
    have hm23_eq : minorDP4 Q₁ Q₂ w.coord w.c1 w.c2 i 2 3 = w.m23 i := by
      unfold minorDP4 BatchDP4.m23
      rw [w.liftDP4_eq i]
    rw [localJacDP4, hm23_eq]
    exact div_ne_zero (w.m23_ne h₁ h₂ i) (mul_ne_zero (s.shear i) (s.base (some (i, 1))))
  | some α =>
    apply ratioDP4_ne (s.lift_ne i)
    have hmin := ha i
    rwa [minorDP4, q5Value_jacMinorPoly] at hmin

private lemma CleanDP4.log_jac {Q₁ Q₂ : QuadricForm} {m K l n : ℕ} [NeZero m]
    {w : BatchDP4 Q₁ Q₂ m K l n} (s : CleanDP4 w)
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2) (v : Place ℚ)
    {a : ModeDP4 m} (ha : ValidDP4 Q₁ Q₂ w.coord w.c1 w.c2 a) :
    log (v.abv (jacDP4 Q₁ Q₂ w.coord w.c1 w.c2 a)) =
      -log (v.abv (w.coord none)) +
        ((∑ i : Fin m, log (v.abv (localJacDP4 Q₁ Q₂ w.coord w.c1 w.c2 i a))) -
          ∑ i : Fin m, log (v.abv (w.m23 i))) := by
  have hm23_eq (i : Fin m) : minorDP4 Q₁ Q₂ w.coord w.c1 w.c2 i 2 3 = w.m23 i := by
    unfold minorDP4 BatchDP4.m23
    rw [w.liftDP4_eq i]
  have hn (i : Fin m) (_ : i ∈ (univ : Finset (Fin m))) :=
    (v.abv.pos (div_ne_zero (s.local_ne h₁ h₂ ha i) (hm23_eq i ▸ w.m23_ne h₁ h₂ i))).ne'
  rw [jacDP4, map_mul, map_prod,
    log_mul (v.abv.pos (inv_ne_zero (s.base none))).ne' (prod_ne_zero_iff.mpr hn),
    map_inv₀, log_inv, log_prod hn, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [hm23_eq i, map_div₀,
    log_div (v.abv.pos (s.local_ne h₁ h₂ ha i)).ne' (v.abv.pos (w.m23_ne h₁ h₂ i)).ne']

private def balanceFnDP4 {Q₁ Q₂ : QuadricForm} {m K l n : ℕ} (E : LossDP4 Q₁ Q₂)
    (w : BatchDP4 Q₁ Q₂ m K l n) (v : Place ℚ) : ℝ :=
  ((m : ℝ) - 2) * contribution w.modulus v - contribution w.parameter v +
    (∑ i : Fin m, baselineDP4 E w v i) - log (v.abv (w.coord none)) -
      ∑ i : Fin m, log (v.abv (w.m23 i))

private lemma balance_mean_dp4 {Q₁ Q₂ : QuadricForm} {m K l n : ℕ}
    (E : LossDP4 Q₁ Q₂) (w : BatchDP4 Q₁ Q₂ m K l n) :
    HasMean (balanceFnDP4 E w) (((m : ℝ) - 2) * log w.modulus - log w.parameter +
      m * (0 - K * log w.size - mean E.e)) := by
  have hb (i : Fin m) : HasMean (fun v => baselineDP4 E w v i)
      (0 - K * log w.size - mean E.e) :=
    ((hasMean_log (P := Place ℚ) (w.pts i 4 : ℚ)).sub (hasMean_arch _)).sub E.light.hasMean
  have hh := (((((contribution_mean w.modulus).const_mul ((m : ℝ) - 2)).sub
    (contribution_mean w.parameter)).add (hasMean_sum (s := univ)
      (f := fun i v => baselineDP4 E w v i)
      (m := fun _ => 0 - (K : ℝ) * log w.size - mean E.e)
      (fun i _ => hb i))).sub (hasMean_log (w.coord none))).sub
        (hasMean_sum (s := univ)
          (f := fun i v => log (v.abv (w.m23 i)))
          (m := fun _ => 0)
          (fun i _ => hasMean_log _))
  unfold balanceFnDP4
  simpa only [abv_place, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_zero, sub_zero] using hh

private lemma CleanDP4.balance_bound {Q₁ Q₂ : QuadricForm} {m K l n : ℕ} [NeZero m]
    {w : BatchDP4 Q₁ Q₂ m K l n} (s : CleanDP4 w)
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2)
    (E : LossDP4 Q₁ Q₂) (he : EstimateDP4 w) :
    ((m : ℝ) - 2) * log w.modulus - log w.parameter +
      m * (0 - K * log w.size - mean E.e) ≤ log w.size := by
  choose sel ha hl using s.select h₁ h₂ E
  let g (v : Place ℚ) := log (v.abv (jacDP4 Q₁ Q₂ w.coord w.c1 w.c2 (sel v))) -
    penalty v (functionsDP4 w.coord w.c1 w.c2 (sel v))
  have hg : HasMean g (mean g) := by
    refine ⟨(light_place _).mpr ?_, rfl⟩
    exact (finiteSupport_log (jacDP4 Q₁ Q₂ w.coord w.c1 w.c2) sel).sub
      (finiteSupport_penalty s.functions_ne sel)
  refine ((balance_mean_dp4 E w).le hg ?_).trans (he sel ha)
  intro v
  unfold g balanceFnDP4
  rw [s.log_jac h₁ h₂ v (ha v)]
  linarith only [hl v]

/-! ## Parameter scales, chart bound, and global projective theorem -/

private lemma chart_few_dp4 {Q₁ Q₂ : QuadricForm} {m K l n : ℕ} [NeZero m]
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2) (hs : SmoothPair Q₁ Q₂)
    (hl : budget n ≤ l) (hk : budget n + (K + 3) ≤ stock l n)
    (hm : 2 ≤ m)
    (gain : (m : ℝ) * K + 2 * K + 3 ≤ (m - 2 : ℝ) * n * l) :
    FewDP4 Q₁ Q₂ K l n := by
  obtain ⟨E⟩ := hs.loss
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X₀, h₀⟩ := eventually_atTop.1
    (ht.eventually (eventually_gt_atTop ((m : ℝ) * mean E.e)))
  refine few_of_estimate_dp4 (m := m) h₁ h₂ hs hl hk ⟨X₀, ?_⟩
  intro w hX s he
  have hh := s.balance_bound h₁ h₂ E he
  rw [BatchDP4.parameter, Nat.cast_pow, log_pow] at hh
  push_cast at hh
  have hx : (m : ℝ) * mean E.e < log w.size := h₀ _ hX
  have hy : 0 ≤ log w.size := log_nonneg (by
    exact_mod_cast (show 1 ≤ w.size from le_trans (by decide) w.pos))
  have hz : (2 : ℝ) ≤ m := by exact_mod_cast hm
  linarith only [hh, hx, mul_le_mul_of_nonneg_right gain hy,
    mul_le_mul_of_nonneg_left w.log_modulus (sub_nonneg.mpr hz)]

def widthDP4 (r : ℕ) : ℕ := budget (r + 1) + r + 9

private lemma scales_dp4 {Q₁ Q₂ : QuadricForm}
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2) (hs : SmoothPair Q₁ Q₂) (r : ℕ) :
    FewDP4 Q₁ Q₂ (r * widthDP4 r) (widthDP4 r) (r + 1) := by
  have hl : budget (r + 1) ≤ widthDP4 r := by unfold widthDP4; omega
  have hw : 1 ≤ widthDP4 r := by unfold widthDP4; omega
  have hm : 2 ≤ 6 * (r + 1) := by omega
  let _ : NeZero (6 * (r + 1)) := ⟨by omega⟩
  refine chart_few_dp4 (m := 6 * (r + 1)) h₁ h₂ hs hl ?_ hm ?_
  · unfold stock widthDP4
    nlinarith
  · push_cast
    have hh : (1 : ℝ) ≤ widthDP4 r := by exact_mod_cast hw
    nlinarith [show 0 ≤ (r : ℝ) * widthDP4 r by positivity]

private lemma choose_scale_dp4 {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r * widthDP4 r ∧
      (↑(stock (widthDP4 r) (r + 1)) : ℝ) ≤ (1 + ε) * ↑(r * widthDP4 r) := by
  obtain ⟨r, hr⟩ := exists_nat_gt (7 / ε)
  have he := (div_lt_iff₀ hε).mp hr
  have hp : 0 < r := by
    exact_mod_cast (show (0 : ℝ) < r from (by positivity : (0 : ℝ) < 7 / ε).trans hr)
  have hw : r + 5 ≤ widthDP4 r := by unfold widthDP4; omega
  refine ⟨r, Nat.mul_pos hp (by omega), ?_⟩
  have hw' : (r : ℝ) + 5 ≤ widthDP4 r := by exact_mod_cast hw
  unfold stock
  push_cast
  linarith only [hw', mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg (α := ℝ) (widthDP4 r))]

def ChartBoundDP4 (Q₁ Q₂ : QuadricForm) (ε C : ℝ) : Prop :=
  ∀ B : ℕ, 0 < B → ∀ s : Finset Point5, Separated5 s →
    (∀ x ∈ s, ChartDP4 Q₁ Q₂ B x) → (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε)

private lemma FewDP4.bound {Q₁ Q₂ : QuadricForm} {K l n : ℕ} {ε : ℝ}
    (hf : FewDP4 Q₁ Q₂ K l n) (hk : 0 < K) (he : (stock l n : ℝ) ≤ (1 + ε) * K) :
    ∃ C : ℝ, 0 < C ∧ ChartBoundDP4 Q₁ Q₂ ε C := by
  obtain ⟨X₀, h₀⟩ := eventually_atTop.1 hf
  refine ⟨25 * ((X₀ : ℝ) + 2) ^ stock l n, by positivity, ?_⟩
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
  have hs' (x : Point5) (hx : x ∈ s) : ChartDP4 Q₁ Q₂ (X ^ K) x :=
    { hs x hx with small := fun i => ((hs x hx).small i).trans hb' }
  have hh : (#s : ℝ) ≤ 25 * (X : ℝ) ^ stock l n := by
    exact_mod_cast (h₀ X (Nat.le_add_right _ _) s hsep hs').le
  refine hh.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hX _)
    (by norm_num : (0 : ℝ) ≤ 25)).trans ?_)
  rw [mul_pow, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold R
  rw [← rpow_mul_natCast (Nat.cast_nonneg _)]
  exact rpow_le_rpow_of_exponent_le hb
    ((inv_mul_le_iff₀ (by positivity : (0 : ℝ) < K)).mpr (by rwa [mul_comm (K : ℝ)]))

theorem chart_bound_dp4 {Q₁ Q₂ : QuadricForm}
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2) (hs : SmoothPair Q₁ Q₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ChartBoundDP4 Q₁ Q₂ ε C := by
  obtain ⟨r, hk, he⟩ := choose_scale_dp4 hε
  exact (scales_dp4 h₁ h₂ hs r).bound hk he

/-- **Manin's Conjecture (upper exponent) for every smooth del Pezzo surface of degree `4`
over `ℚ`**.

For every pair of homogeneous quadratic forms `Q₁, Q₂ ∈ ℤ[X₀, X₁, X₂, X₃, X₄]` cutting out
a smooth complete intersection `X = V(Q₁, Q₂) ⊂ ℙ⁴` over `ℚ̄` (`SmoothPair Q₁ Q₂`) and every
`ε > 0`, there exists `C > 0` such that any finite set `s` of pairwise projectively distinct
nonzero integral representatives `x ∈ ℤ⁵` (`Separated5 s`) on `V(Q₁, Q₂)` (`OnDP4 Q₁ Q₂ x`),
away from all `ℚ`-rational lines (`OffLines5 Q₁ Q₂ x`), and of anticanonical projective
height `max_{0 ≤ i ≤ 4} |x_i| ≤ B` (`Small5 B x`) satisfies `#s ≤ C B^{1 + ε}`
unconditionally — without assuming a `ℚ`-rational conic bundle on `X` or any elliptic-curve
rank hypothesis. -/
theorem manin_degree_four_upper {Q₁ Q₂ : QuadricForm}
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2) (hs : SmoothPair Q₁ Q₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset Point5, Separated5 s →
      (∀ x ∈ s, x ≠ 0 ∧ Small5 B x ∧ OnDP4 Q₁ Q₂ x ∧ OffLines5 Q₁ Q₂ x) →
        (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε) := by
  choose C hC hc using fun e : Perm5 =>
    chart_bound_dp4 h₁.rename_isHomogeneous h₂.rename_isHomogeneous (hs.perm e) hε
  refine ⟨∑ e : Perm5, C e, sum_pos (fun e _ => hC e) univ_nonempty, ?_⟩
  intro B hB s hsep hpts
  let t (e : Perm5) :=
    s.filter fun x => ChartDP4 (rename e Q₁) (rename e Q₂) B (permute5 e x)
  have hcov : s ⊆ univ.biUnion t := by
    intro x hx
    obtain ⟨hne, hsm, hsurf, hoff⟩ := hpts x hx
    obtain ⟨e, he⟩ := exists_chartDP4 h₁ h₂ hs hne hsm hsurf hoff
    exact mem_biUnion.mpr ⟨e, mem_univ _, mem_filter.mpr ⟨hx, he⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hcov).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum, sum_mul]
  refine sum_le_sum fun e _ => ?_
  let im := (t e).image (permute5 e)
  have hsep_te : Separated5 (t e) := fun x hx y hy =>
    hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  have hbound := hc e B hB im (hsep_te.perm e) fun u hu => by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    exact (mem_filter.mp hx).2
  rwa [card_image_of_injective _ (permute5_injective e)] at hbound

end TruthMines.DelPezzoDegreeFour
