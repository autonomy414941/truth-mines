module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.RingTheory.DedekindDomain.SelmerGroup
public import TruthMines.Core.NumberTheory.NumberFieldHeightsAndSUnits

/-!
# Finiteness of the Selmer group `K⟮S, n⟯` over number fields

For a number field `K`, a finite set `S` of primes of `𝓞 K` and `n > 0`, Mathlib's Selmer group
`IsDedekindDomain.selmerGroup`, the subgroup `K⟮S, n⟯` of `Kˣ / (Kˣ)ⁿ` of classes whose valuation
at every prime outside `S` is divisible by `n`, is finite (`finite_selmerGroup`). This is the
arithmetic finiteness input of the weak Mordell–Weil theorem.

Membership is expressed through the Core order `ordPlace` (`mk_mem_selmerGroup_iff`), and the
proof is the classical one: writing `(x) = Jⁿ · ∏_v v^{ord_v(x) mod n}` with
`J = ∏_v v^{⌊ord_v(x) / n⌋}`, the residues at `v ∈ S` and the ideal class of `J` determine the
class of `x` up to the image of `(𝓞 K)ˣ`, and `(𝓞 K)ˣ / ((𝓞 K)ˣ)ⁿ` is finite by Dirichlet's unit
theorem while the class group is finite.

Reference: Silverman, *The Arithmetic of Elliptic Curves*, Proposition VIII.1.6.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain FractionalIdeal
open scoped nonZeroDivisors

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

variable {K : Type*} [Field K] [NumberField K]

/-! ## Orders at finite places -/

lemma count_spanSingleton_eq_ordPlace (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    count K v (spanSingleton (𝓞 K)⁰ x) = ordPlace (FinitePlace.mk v) x := by
  unfold ordPlace
  rw [FinitePlace.maximalIdeal_mk]

lemma ordPlace_zero (w : FinitePlace K) : ordPlace w (0 : K) = 0 := by
  unfold ordPlace
  rw [map_zero, count_zero]

lemma ordPlace_one (w : FinitePlace K) : ordPlace w (1 : K) = 0 := by
  unfold ordPlace
  rw [map_one, count_one]

lemma ordPlace_neg (w : FinitePlace K) (x : K) : ordPlace w (-x) = ordPlace w x := by
  unfold ordPlace
  congr 1
  exact spanSingleton_eq_spanSingleton.mpr ⟨-1, by simp⟩

lemma finite_ordPlace_ne_zero (x : K) : {w : FinitePlace K | ordPlace w x ≠ 0}.Finite := by
  by_cases hx : x = 0
  · simp [hx, ordPlace_zero]
  · refine (sUnitSupport x hx).finite_toSet.subset fun w hw => ?_
    by_contra hmem
    exact hw (ordPlace_eq_zero_of_notMem_sUnitSupport hx hmem)

lemma eventually_ordPlace_eq_zero (x : K) :
    ∀ᶠ w : FinitePlace K in Filter.cofinite, ordPlace w x = 0 :=
  Filter.eventually_cofinite.mpr (by simpa using finite_ordPlace_ne_zero x)

/-- The ultrametric inequality for `ordPlace`, as a disjunction. -/
lemma ordPlace_add (w : FinitePlace K) {a b : K} (hab : a + b ≠ 0) :
    ordPlace w a ≤ ordPlace w (a + b) ∨ ordPlace w b ≤ ordPlace w (a + b) := by
  by_cases ha : a = 0
  · right
    rw [ha, zero_add]
  by_cases hb : b = 0
  · left
    rw [hb, add_zero]
  have hN : (1 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hle := FinitePlace.add_le w a b
  rw [finitePlace_eq_absNorm_zpow_neg_ordPlace w ha, finitePlace_eq_absNorm_zpow_neg_ordPlace w hb,
    finitePlace_eq_absNorm_zpow_neg_ordPlace w hab] at hle
  rcases le_total ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ (-ordPlace w a))
      ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ (-ordPlace w b)) with h | h
  · rw [max_eq_right h] at hle
    right
    have := (zpow_le_zpow_iff_right₀ hN).mp hle
    omega
  · rw [max_eq_left h] at hle
    left
    have := (zpow_le_zpow_iff_right₀ hN).mp hle
    omega

/-- An element of order zero at every finite place is a unit of the ring of integers. -/
lemma exists_unit_of_forall_ordPlace_eq_zero {x : K} (hx : x ≠ 0)
    (h : ∀ w : FinitePlace K, ordPlace w x = 0) : ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) = x := by
  have hI := finprod_heightOneSpectrum_factorization' (K := K)
    (show spanSingleton (𝓞 K)⁰ x ≠ 0 from spanSingleton_eq_zero_iff.not.mpr hx)
  have h0 : ∀ v : HeightOneSpectrum (𝓞 K), count K v (spanSingleton (𝓞 K)⁰ x) = 0 :=
    fun v => by rw [count_spanSingleton_eq_ordPlace]; exact h _
  have h1 : spanSingleton (𝓞 K)⁰ (1 : K) = spanSingleton (𝓞 K)⁰ x := by
    rw [map_one, ← hI]
    simp only [h0, zpow_zero, finprod_one]
  obtain ⟨z, hz⟩ := spanSingleton_eq_spanSingleton.mp h1
  refine ⟨z, ?_⟩
  rw [← hz, Units.smul_def, Algebra.smul_def, mul_one]

/-! ## Elements determined up to units and `n`-th powers -/

/-- The fractional ideal `∏_v v^{⌊ord_v(x) / n⌋}`. -/
def floorDivIdeal (n : ℕ) (x : K) : FractionalIdeal (𝓞 K)⁰ K :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K),
    (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ (ordPlace (FinitePlace.mk v) x / (n : ℤ))

lemma eventually_ordPlace_div_eq_zero (n : ℕ) (x : K) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      ordPlace (FinitePlace.mk v) x / (n : ℤ) = 0 := by
  filter_upwards [finite_factors (spanSingleton (𝓞 K)⁰ x)] with v hv
  rw [← count_spanSingleton_eq_ordPlace, hv, Int.zero_ediv]

lemma count_floorDivIdeal (n : ℕ) (x : K) (v : HeightOneSpectrum (𝓞 K)) :
    count K v (floorDivIdeal n x) = ordPlace (FinitePlace.mk v) x / (n : ℤ) :=
  count_finprod K v _ (eventually_ordPlace_div_eq_zero n x)

lemma floorDivIdeal_ne_zero (n : ℕ) (x : K) : floorDivIdeal n x ≠ 0 := by
  have hfin := Filter.eventually_cofinite.mp (eventually_ordPlace_div_eq_zero (K := K) n x)
  unfold floorDivIdeal
  rw [finprod_eq_prod_of_mulSupport_subset (s := hfin.toFinset)]
  · exact Finset.prod_ne_zero_iff.mpr fun v _ => zpow_ne_zero _ (coeIdeal_ne_zero.mpr v.ne_bot)
  · rw [Set.Finite.coe_toFinset]
    intro v hv h
    rw [Function.mem_mulSupport, h, zpow_zero] at hv
    exact hv rfl

/-- The fractional ideal `∏_v v^{⌊ord_v(x) / n⌋}` as a unit. -/
def floorDivIdealUnit (n : ℕ) (x : K) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0 (floorDivIdeal n x) (floorDivIdeal_ne_zero n x)

/-- If the residues of the orders modulo `n` and the classes of `∏_v v^{⌊ord_v / n⌋}` agree, then
the two elements differ by a unit times an `n`-th power. -/
theorem exists_unit_mul_pow_of_eq (n : ℕ) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hrem : ∀ w : FinitePlace K, ordPlace w x % (n : ℤ) = ordPlace w y % (n : ℤ))
    (hcl : ClassGroup.mk K (floorDivIdealUnit n x) = ClassGroup.mk K (floorDivIdealUnit n y)) :
    ∃ (u : (𝓞 K)ˣ) (t : K), t ≠ 0 ∧ y = ((u : 𝓞 K) : K) * x * t ^ n := by
  set I := floorDivIdealUnit (K := K) n x with hIdef
  set J := floorDivIdealUnit (K := K) n y with hJdef
  have h1 : ClassGroup.mk K (I⁻¹ * J) = 1 := by
    rw [map_mul, map_inv, hcl, inv_mul_cancel]
  rw [ClassGroup.mk_eq_one_iff] at h1
  have hF := FractionalIdeal.eq_spanSingleton_of_principal
    ((I⁻¹ * J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)
  set t := Submodule.IsPrincipal.generator
    (((I⁻¹ * J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)
    with htdef
  have ht : t ≠ 0 := by
    intro h0
    apply (I⁻¹ * J).ne_zero
    rw [hF, h0, map_zero]
  have hJ : (J : FractionalIdeal (𝓞 K)⁰ K) = I * spanSingleton (𝓞 K)⁰ t := by
    rw [← hF, ← Units.val_mul, mul_inv_cancel_left]
  have hcount : ∀ v : HeightOneSpectrum (𝓞 K),
      ordPlace (FinitePlace.mk v) y / (n : ℤ) =
        ordPlace (FinitePlace.mk v) x / (n : ℤ) + ordPlace (FinitePlace.mk v) t := by
    intro v
    have := congrArg (count K v) hJ
    rw [count_mul K v I.ne_zero (spanSingleton_eq_zero_iff.not.mpr ht)] at this
    simpa [hIdef, hJdef, floorDivIdealUnit, count_floorDivIdeal,
      count_spanSingleton_eq_ordPlace] using this
  have hord : ∀ w : FinitePlace K, ordPlace w y = ordPlace w x + n * ordPlace w t := by
    intro w
    rw [← FinitePlace.mk_maximalIdeal w]
    have hx' := Int.mul_ediv_add_emod (ordPlace (FinitePlace.mk w.maximalIdeal) x) n
    have hy' := Int.mul_ediv_add_emod (ordPlace (FinitePlace.mk w.maximalIdeal) y) n
    rw [hcount w.maximalIdeal] at hy'
    have := hrem (FinitePlace.mk w.maximalIdeal)
    linear_combination hy'.symm + hx' - this
  have hxt : x * t ^ n ≠ 0 := mul_ne_zero hx (pow_ne_zero n ht)
  obtain ⟨u, hu⟩ := exists_unit_of_forall_ordPlace_eq_zero (div_ne_zero hy hxt) fun w => by
    rw [ordPlace_div w hy hxt, ordPlace_mul w hx (pow_ne_zero n ht), ordPlace_pow w ht, hord w]
    ring
  refine ⟨u, t, ht, ?_⟩
  rw [hu]
  field_simp

/-! ## Mathlib's Selmer group `K⟮S, n⟯` -/

/-- Mathlib's `v`-adic valuation is `exp (-ordPlace)`. -/
lemma valuation_eq_exp_neg_ordPlace (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (-ordPlace (FinitePlace.mk v) x) := by
  obtain ⟨a, b, hb_mem, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hb : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hx
  have hIa : (Ideal.span {a} : Ideal (𝓞 K)) ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact ha
  have hIb : (Ideal.span {b} : Ideal (𝓞 K)) ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact hb
  have hcount : ordPlace (FinitePlace.mk v) (algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K b) =
      ((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a} : Ideal (𝓞 K))).factors : ℤ) -
        ((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {b} : Ideal (𝓞 K))).factors : ℤ) := by
    rw [← count_spanSingleton_eq_ordPlace, map_div₀, div_eq_mul_inv,
      ← coeIdeal_span_singleton a, ← coeIdeal_span_singleton b,
      count_mul K v (coeIdeal_ne_zero.mpr hIa) (inv_ne_zero (coeIdeal_ne_zero.mpr hIb)),
      count_inv, count_coe K v hIa, count_coe K v hIb, sub_eq_add_neg]
  rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_if_neg ha,
    v.intValuation_if_neg hb, ← WithZero.exp_sub, hcount]
  congr 1
  ring

lemma toAdd_valuationOfNeZero (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) :
    Multiplicative.toAdd (v.valuationOfNeZero x) = -ordPlace (FinitePlace.mk v) (x : K) := by
  have h := v.valuationOfNeZero_eq (K := K) x
  rw [valuation_eq_exp_neg_ordPlace v x.ne_zero] at h
  exact congrArg Multiplicative.toAdd (WithZero.coe_inj.mp h)

lemma valuationOfNeZeroMod_eq_one_iff (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) (x : Kˣ) :
    v.valuationOfNeZeroMod n (x : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) = 1 ↔
      (n : ℤ) ∣ ordPlace (FinitePlace.mk v) (x : K) := by
  have key : v.valuationOfNeZeroMod n (x : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      Multiplicative.ofAdd ((Multiplicative.toAdd (v.valuationOfNeZero x) : ℤ) : ZMod n) := rfl
  rw [key, ofAdd_eq_one, CharP.intCast_eq_zero_iff (ZMod n) n, toAdd_valuationOfNeZero, dvd_neg]

/-- A class lies in Mathlib's Selmer group `K⟮S, n⟯` exactly when the Core order of a
representative is divisible by `n` at every prime outside `S`. -/
lemma mk_mem_selmerGroup_iff {S : Set (HeightOneSpectrum (𝓞 K))} {n : ℕ} (x : Kˣ) :
    (x : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) ∈
        IsDedekindDomain.selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := n) ↔
      ∀ v ∉ S, (n : ℤ) ∣ ordPlace (FinitePlace.mk v) (x : K) :=
  forall₂_congr fun v _ => valuationOfNeZeroMod_eq_one_iff v n x

/-- **Finiteness of the Selmer group `K⟮S, n⟯`** of a number field `K`, for a finite set `S` of
primes of `𝓞 K` and `n > 0`. -/
theorem finite_selmerGroup {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) {n : ℕ}
    (hn : 0 < n) :
    Finite (IsDedekindDomain.selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := n)) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have : Finite S := hS.to_subtype
  let q : Kˣ →* Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range := QuotientGroup.mk' _
  let data : Kˣ → (S → ZMod n) × ClassGroup (𝓞 K) := fun x =>
    (fun v => ((ordPlace (FinitePlace.mk (v : HeightOneSpectrum (𝓞 K))) (x : K) : ℤ) : ZMod n),
      ClassGroup.mk K (floorDivIdealUnit n (x : K)))
  let good : Kˣ → Prop := fun x => ∀ v ∉ S, (n : ℤ) ∣ ordPlace (FinitePlace.mk v) (x : K)
  let pick : (S → ZMod n) × ClassGroup (𝓞 K) → Kˣ := fun c =>
    if h : ∃ x, good x ∧ data x = c then h.choose else 1
  let φ : (𝓞 K)ˣ →* Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range :=
    q.comp (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K))
  have hU : (Set.range φ).Finite := by
    have hker : (powMonoidHom n : (𝓞 K)ˣ →* (𝓞 K)ˣ).range ≤ φ.ker := by
      rintro _ ⟨u, rfl⟩
      rw [MonoidHom.mem_ker]
      change q ((Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K)) (u ^ n)) = 1
      rw [map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr ⟨_, rfl⟩
    have : (powMonoidHom n : (𝓞 K)ˣ →* (𝓞 K)ˣ).range.FiniteIndex :=
      Subgroup.finiteIndex_range_powMonoidHom_of_fg _ hn.ne'
    have hsub : Set.range φ ⊆ Set.range (QuotientGroup.lift _ φ hker) := by
      rintro _ ⟨u, rfl⟩
      exact ⟨u, rfl⟩
    exact (Set.finite_range _).subset hsub
  have hR : (Set.range fun c => q (pick c)).Finite := Set.finite_range _
  refine Set.Finite.to_subtype ((hR.image2 (· * ·) hU).subset ?_)
  intro c hc
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  have hx : good x := (mk_mem_selmerGroup_iff x).mp hc
  have hex : ∃ x', good x' ∧ data x' = data x := ⟨x, hx, rfl⟩
  have hp : good (pick (data x)) ∧ data (pick (data x)) = data x := by
    have hpick : pick (data x) = hex.choose := dite_eq_left hex
    rw [hpick]
    exact hex.choose_spec
  have hrem : ∀ w : FinitePlace K, ordPlace w ((pick (data x) : Kˣ) : K) % (n : ℤ) =
      ordPlace w (x : K) % (n : ℤ) := by
    intro w
    rw [← FinitePlace.mk_maximalIdeal w]
    by_cases hw : w.maximalIdeal ∈ S
    · have := congrFun (congrArg Prod.fst hp.2) ⟨w.maximalIdeal, hw⟩
      exact (ZMod.intCast_eq_intCast_iff' _ _ _).mp this
    · rw [Int.emod_eq_zero_of_dvd (hp.1 _ hw), Int.emod_eq_zero_of_dvd (hx _ hw)]
  obtain ⟨u, t, ht, hxt⟩ := exists_unit_mul_pow_of_eq n (pick (data x)).ne_zero x.ne_zero hrem
    (congrArg Prod.snd hp.2)
  refine ⟨q (pick (data x)), ⟨data x, rfl⟩, φ u, ⟨u, rfl⟩, ?_⟩
  have hxu : x = Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u * pick (data x) *
      (Units.mk0 t ht) ^ n := by
    ext
    simp [hxt]
  have hpow : q ((Units.mk0 t ht) ^ n) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨_, rfl⟩
  have hqx : q x = q (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u) * q (pick (data x)) := by
    conv_lhs => rw [hxu]
    rw [map_mul, map_mul, hpow]
    exact mul_one (M := Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) _
  change q (pick (data x)) * q (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u) = q x
  rw [hqx]
  exact mul_comm (G := Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) _ _

end TruthMines.Core.NumberTheory.EllipticArithmetic
