module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Finiteness of `K(S, n)` over number fields

For a number field `K`, a finite set `S` of maximal ideals of `𝓞 K` and `n > 0`, the classes in
`Kˣ / (Kˣ)ⁿ` of elements whose order at every prime outside `S` is divisible by `n` form a finite
set. This is the arithmetic finiteness input of the weak Mordell–Weil theorem.

The proof is the classical one: writing `(x) = Jⁿ · ∏_v v^{ord_v(x) mod n}` with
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

/-- The order of `x : K` at a maximal ideal `v` of `𝓞 K`, read off from the principal fractional
ideal `(x)`; it is `0` when `x = 0`. -/
def idealOrd (v : HeightOneSpectrum (𝓞 K)) (x : K) : ℤ :=
  count K v (spanSingleton (𝓞 K)⁰ x)

lemma spanSingleton_ne_zero_of_ne_zero {x : K} (hx : x ≠ 0) :
    spanSingleton (𝓞 K)⁰ x ≠ 0 :=
  spanSingleton_eq_zero_iff.not.mpr hx

lemma idealOrd_mul (v : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    idealOrd v (x * y) = idealOrd v x + idealOrd v y := by
  unfold idealOrd
  rw [map_mul]
  exact count_mul K v (spanSingleton_ne_zero_of_ne_zero hx) (spanSingleton_ne_zero_of_ne_zero hy)

lemma idealOrd_pow (v : HeightOneSpectrum (𝓞 K)) (x : K) (n : ℕ) :
    idealOrd v (x ^ n) = n * idealOrd v x := by
  unfold idealOrd
  rw [map_pow, count_pow]

lemma idealOrd_one (v : HeightOneSpectrum (𝓞 K)) : idealOrd v (1 : K) = 0 := by
  unfold idealOrd
  rw [map_one, count_one]

lemma idealOrd_zero (v : HeightOneSpectrum (𝓞 K)) : idealOrd v (0 : K) = 0 := by
  unfold idealOrd
  rw [map_zero, count_zero]

lemma idealOrd_neg (v : HeightOneSpectrum (𝓞 K)) (x : K) : idealOrd v (-x) = idealOrd v x := by
  unfold idealOrd
  congr 1
  exact spanSingleton_eq_spanSingleton.mpr ⟨-1, by simp⟩

lemma idealOrd_inv (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    idealOrd v x⁻¹ = -idealOrd v x := by
  have h := idealOrd_mul v (inv_ne_zero hx) hx
  rw [inv_mul_cancel₀ hx, idealOrd_one] at h
  omega

lemma idealOrd_div (v : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    idealOrd v (x / y) = idealOrd v x - idealOrd v y := by
  rw [div_eq_mul_inv, idealOrd_mul v hx (inv_ne_zero hy), idealOrd_inv v hy]
  ring

lemma eventually_idealOrd_eq_zero (x : K) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite, idealOrd v x = 0 :=
  finite_factors _

/-- An element of order zero at every maximal ideal is a unit of the ring of integers. -/
lemma exists_unit_of_forall_idealOrd_eq_zero {x : K} (hx : x ≠ 0)
    (h : ∀ v, idealOrd v x = 0) : ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) = x := by
  have hI := finprod_heightOneSpectrum_factorization' (K := K)
    (spanSingleton_ne_zero_of_ne_zero hx)
  have h0 : ∀ v : HeightOneSpectrum (𝓞 K), count K v (spanSingleton (𝓞 K)⁰ x) = 0 := h
  have h1 : spanSingleton (𝓞 K)⁰ (1 : K) = spanSingleton (𝓞 K)⁰ x := by
    rw [map_one, ← hI]
    simp only [h0, zpow_zero, finprod_one]
  obtain ⟨z, hz⟩ := spanSingleton_eq_spanSingleton.mp h1
  refine ⟨z, ?_⟩
  rw [← hz, Units.smul_def, Algebra.smul_def, mul_one]

/-- The fractional ideal `∏_v v^{⌊ord_v(x) / n⌋}`. -/
def floorDivIdeal (n : ℕ) (x : K) : FractionalIdeal (𝓞 K)⁰ K :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K),
    (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ (idealOrd v x / (n : ℤ))

lemma eventually_idealOrd_div_eq_zero (n : ℕ) (x : K) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite, idealOrd v x / (n : ℤ) = 0 := by
  filter_upwards [eventually_idealOrd_eq_zero x] with v hv
  rw [hv, Int.zero_ediv]

lemma count_floorDivIdeal (n : ℕ) (x : K) (v : HeightOneSpectrum (𝓞 K)) :
    count K v (floorDivIdeal n x) = idealOrd v x / (n : ℤ) :=
  count_finprod K v _ (eventually_idealOrd_div_eq_zero n x)

lemma floorDivIdeal_ne_zero (n : ℕ) (x : K) : floorDivIdeal n x ≠ 0 := by
  have hfin := Filter.eventually_cofinite.mp (eventually_idealOrd_div_eq_zero (K := K) n x)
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
    (hrem : ∀ v, idealOrd v x % (n : ℤ) = idealOrd v y % (n : ℤ))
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
  have hcount : ∀ v, idealOrd v y / (n : ℤ) = idealOrd v x / (n : ℤ) + idealOrd v t := by
    intro v
    have := congrArg (count K v) hJ
    rw [count_mul K v I.ne_zero (spanSingleton_ne_zero_of_ne_zero ht)] at this
    simpa [hIdef, hJdef, floorDivIdealUnit, count_floorDivIdeal, idealOrd] using this
  have hord : ∀ v, idealOrd v y = idealOrd v x + n * idealOrd v t := by
    intro v
    have hx' := Int.mul_ediv_add_emod (idealOrd v x) n
    have hy' := Int.mul_ediv_add_emod (idealOrd v y) n
    rw [hcount v] at hy'
    have := hrem v
    linear_combination hy'.symm + hx' - this
  have hc : y / (x * t ^ n) ≠ 0 := div_ne_zero hy (mul_ne_zero hx (pow_ne_zero n ht))
  obtain ⟨u, hu⟩ := exists_unit_of_forall_idealOrd_eq_zero hc fun v => by
    rw [idealOrd_div v hy (mul_ne_zero hx (pow_ne_zero n ht)),
      idealOrd_mul v hx (pow_ne_zero n ht), idealOrd_pow, hord v]
    ring
  refine ⟨u, t, ht, ?_⟩
  rw [hu]
  field_simp

/-- The classes in `Kˣ / (Kˣ)ⁿ` of elements whose order at every maximal ideal outside `S` is
divisible by `n`; this is the group `K(S, n)`. -/
def powClassSet (S : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) :
    Set (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) :=
  {c | ∃ x : Kˣ, (x : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) = c ∧
    ∀ v ∉ S, (n : ℤ) ∣ idealOrd v (x : K)}

/-- **Finiteness of `K(S, n)`** for a number field `K`, a finite set `S` of primes and `n > 0`. -/
theorem finite_powClassSet (S : Finset (HeightOneSpectrum (𝓞 K))) {n : ℕ} (hn : 0 < n) :
    (powClassSet S n).Finite := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  let q : Kˣ →* Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range := QuotientGroup.mk' _
  let data : Kˣ → (S → ZMod n) × ClassGroup (𝓞 K) := fun x =>
    (fun v => ((idealOrd (v : HeightOneSpectrum (𝓞 K)) (x : K) : ℤ) : ZMod n),
      ClassGroup.mk K (floorDivIdealUnit n (x : K)))
  let good : Kˣ → Prop := fun x => ∀ v ∉ S, (n : ℤ) ∣ idealOrd v (x : K)
  let pick : (S → ZMod n) × ClassGroup (𝓞 K) → Kˣ := fun c =>
    if h : ∃ x, good x ∧ data x = c then h.choose else 1
  let φ : (𝓞 K)ˣ →* Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range := q.comp (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K))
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
  refine (hR.image2 (· * ·) hU).subset ?_
  rintro _ ⟨x, rfl, hx⟩
  have hex : ∃ x', good x' ∧ data x' = data x := ⟨x, hx, rfl⟩
  have hp : good (pick (data x)) ∧ data (pick (data x)) = data x := by
    have hpick : pick (data x) = hex.choose := dite_eq_left hex
    rw [hpick]
    exact hex.choose_spec
  have hrem : ∀ v, idealOrd v ((pick (data x) : Kˣ) : K) % (n : ℤ) =
      idealOrd v (x : K) % (n : ℤ) := by
    intro v
    by_cases hv : v ∈ S
    · have := congrFun (congrArg Prod.fst hp.2) ⟨v, hv⟩
      exact (ZMod.intCast_eq_intCast_iff' _ _ _).mp this
    · rw [Int.emod_eq_zero_of_dvd (hp.1 v hv), Int.emod_eq_zero_of_dvd (hx v hv)]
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
