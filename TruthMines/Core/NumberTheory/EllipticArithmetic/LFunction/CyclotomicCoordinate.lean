module

public import Mathlib.NumberTheory.Padics.AddChar
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.Padics.Measure.AmiceTransform
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Topology.Sequences
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic.Ring

/-!
# The cyclotomic coordinate of principal p-adic units

The standard generator is `1 + p` for an odd prime `p` and `5` for `p = 2`.
We use Mathlib's continuous additive character of `ℤ_[p]` and lifting-the-exponent
valuations to show that the normalized coordinate `x ↦ (γ^x - 1) / p^(depth p)` is
a self-isometry of the compact space `ℤ_[p]`, hence a bijection
(`bijective_scaledCoordinate`), yielding the topological group isomorphism
`principalHomeomorph : Multiplicative ℤ_[p] ≃ₜ principalUnits p`
(`bijective_principalHom`) and topological generation
(`generator_topologically_generates`). The choice of depth two at `p = 2` removes
the torsion at `-1`. We also prove convergent character evaluation for Mathlib's
Amice transform (`hasSum_amiceTransform_character`).

## References

* J.-P. Serre, *A Course in Arithmetic*, GTM 7, Springer (1973), Ch. II, §3.2, Proposition 8.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM 83, Springer (1997),
  §§5.1, 7.1, 12.1–12.2 (Theorem 12.4).
* Y. Amice, *Interpolation p-adique*, Bull. Soc. Math. France 92 (1964), 117–180.
* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §II.2.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.CyclotomicCoordinate

/-- The depth of the torsion-free cyclotomic principal unit subgroup. -/
def depth (p : ℕ) : ℕ := if p = 2 then 2 else 1

theorem depth_pos (p : ℕ) : 0 < depth p := by
  simp [depth]; split <;> decide

variable (p : ℕ) [Fact p.Prime]

private theorem prime : p.Prime := Fact.out

private theorem norm_cast_prime_lt_one : ‖(p : ℤ_[p])‖ < 1 := by
  rw [PadicInt.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (prime p).one_lt)

private theorem norm_parameter_lt_one : ‖(p : ℤ_[p]) ^ depth p‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (norm_cast_prime_lt_one p) (depth_pos p).ne'

/-- The continuous multiplicative character x ↦ γˣ, with the standard generator γ. -/
@[no_expose] def generatorPower : AddChar ℤ_[p] ℤ_[p] :=
  PadicInt.addChar_of_value_at_one ((p : ℤ_[p]) ^ depth p)
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_parameter_lt_one p))

@[fun_prop] theorem continuous_generatorPower : Continuous (generatorPower p : ℤ_[p] → ℤ_[p]) :=
  PadicInt.continuous_addChar_of_value_at_one _

@[simp] theorem generatorPower_one : generatorPower p 1 = 1 + (p : ℤ_[p]) ^ depth p :=
  PadicInt.addChar_of_value_at_one_def _

@[simp] theorem generatorPower_natCast (n : ℕ) :
    generatorPower p (n : ℤ_[p]) = (1 + (p : ℤ_[p]) ^ depth p)^n := by
  rw [← nsmul_one n, AddChar.map_nsmul_eq_pow, generatorPower_one]

private theorem valuation_five_pow_sub_one {n : ℕ} (hn : n ≠ 0) :
    padicValNat 2 (5 ^ n - 1) = 2 + padicValNat 2 n := by
  have h := Int.two_pow_sub_pow' (x := 5) (y := 1) n (by norm_num) (by norm_num)
  have hge : 1 ≤ 5 ^ n := Nat.one_le_pow _ _ (by decide)
  have hcast : ((5 ^ n - 1 : ℕ) : ℤ) = (5 : ℤ)^n - 1 := by push_cast [Nat.cast_sub hge]; rfl
  have hs : emultiplicity (2 : ℤ) (5^n - 1) = emultiplicity (2 : ℕ) (5^n - 1) := by
    rw [← hcast]
    exact Int.natCast_emultiplicity (a := 2) _
  rw [one_pow, hs] at h
  have hfour : emultiplicity (2 : ℤ) (5 - 1) = (2 : ℕ∞) := by
    rw [show (5 - 1 : ℤ) = (2 : ℤ)^2 by norm_num]
    exact emultiplicity_pow_self_of_prime Int.prime_two 2
  rw [hfour, show emultiplicity (2 : ℤ) (n : ℤ) = emultiplicity (2 : ℕ) n from
    Int.natCast_emultiplicity (a := 2) n] at h
  have ht : (5 ^ n - 1 : ℕ) ≠ 0 :=
    Nat.sub_ne_zero_of_lt (by simpa using Nat.pow_lt_pow_left (show (1 : ℕ) < 5 by decide) hn)
  rw [← padicValNat_eq_emultiplicity ht, ← padicValNat_eq_emultiplicity hn] at h
  exact_mod_cast h

private theorem valuation_generator_nat {n : ℕ} (hn : n ≠ 0) :
    padicValNat p ((1 + p ^ depth p)^n - 1) = depth p + padicValNat p n := by
  by_cases hp : p = 2
  · subst p
    simpa [depth] using valuation_five_pow_sub_one hn
  · have hpodd : Odd p := (prime p).odd_of_ne_two hp
    have hpos : 1 < 1 + p := by have := (prime p).pos; omega
    have hnot : ¬p ∣ 1 + p := by
      intro h
      have hd : p ∣ (1+p)-p := Nat.dvd_sub h (dvd_refl p)
      exact Nat.not_dvd_of_pos_of_lt (by decide) (prime p).one_lt (by simpa using hd)
    simpa [depth, hp, padicValNat_self] using
      (padicValNat.pow_sub_pow hpodd hpos (by simp) hnot hn)

private theorem norm_natCast (n : ℕ) (hn : n ≠ 0) :
    ‖(n : ℤ_[p])‖ = (p : ℝ) ^ (-(padicValNat p n : ℤ)) := by
  rw [← PadicInt.norm_coe, PadicInt.coe_natCast,
    Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hn), Padic.valuation_natCast]

private theorem norm_generatorPower_sub_one_nat (n : ℕ) :
    ‖generatorPower p (n : ℤ_[p]) - 1‖ = ‖(p : ℤ_[p]) ^ depth p‖ * ‖(n : ℤ_[p])‖ := by
  by_cases hn : n = 0
  · simp [hn]
  · have hx : 1 < (1 + p ^ depth p) ^ n := by
      have hx' : 1 < 1 + p^depth p := by
        have := Nat.pow_pos (prime p).pos (n := depth p)
        omega
      simpa using Nat.pow_lt_pow_left hx' hn
    have hcast : (((1 + p ^ depth p)^n - 1 : ℕ) : ℤ_[p]) =
        (1 + (p : ℤ_[p]) ^ depth p)^n - 1 := by
      rw [Nat.cast_sub hx.le]
      push_cast
      rfl
    rw [generatorPower_natCast, ← hcast, norm_natCast p _ (Nat.sub_ne_zero_of_lt hx),
      valuation_generator_nat p hn, PadicInt.norm_p_pow, norm_natCast p n hn,
      Nat.cast_add, neg_add, zpow_add₀ (by exact_mod_cast (prime p).ne_zero)]

/-- The standard exponential coordinate is a scaled isometry at the identity. -/
theorem norm_generatorPower_sub_one (x : ℤ_[p]) :
    ‖generatorPower p x - 1‖ = ‖(p : ℤ_[p]) ^ depth p‖ * ‖x‖ := by
  refine DenseRange.induction_on PadicInt.denseRange_natCast x ?_ (fun n ↦ norm_generatorPower_sub_one_nat p n)
  apply isClosed_eq <;> fun_prop

theorem norm_generatorPower (x : ℤ_[p]) : ‖generatorPower p x‖ = 1 := by
  have hprod : ‖generatorPower p x‖ * ‖generatorPower p (-x)‖ = 1 := by
    rw [← norm_mul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, norm_one]
  exact le_antisymm (PadicInt.norm_le_one _) <| calc
    1 = ‖generatorPower p x‖ * ‖generatorPower p (-x)‖ := hprod.symm
    _ ≤ ‖generatorPower p x‖ := mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)

/-- The standard exponential coordinate scales the p-adic metric, also away from 1. -/
theorem norm_generatorPower_sub (x y : ℤ_[p]) :
    ‖generatorPower p x - generatorPower p y‖ = ‖(p : ℤ_[p]) ^ depth p‖ * ‖x - y‖ := by
  have h : generatorPower p x - generatorPower p y =
      (generatorPower p (x - y) - 1) * generatorPower p y := by
    rw [sub_mul, one_mul, ← AddChar.map_add_eq_mul, sub_add_cancel]
  rw [h, norm_mul, norm_generatorPower, mul_one, norm_generatorPower_sub_one]


/-- The exponential coordinate translated to zero and rescaled by the subgroup parameter. -/
@[no_expose] def scaledCoordinate (x : ℤ_[p]) : ℤ_[p] :=
  ⟨((generatorPower p x - 1 : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ depth p, by
    have hn : 0 < ‖(p : ℤ_[p]) ^ depth p‖ :=
      norm_pos_iff.mpr (pow_ne_zero _ (by exact_mod_cast (prime p).ne_zero))
    change ‖((generatorPower p x - 1 : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ depth p‖ ≤ 1
    rw [norm_div, PadicInt.norm_coe, norm_generatorPower_sub_one, ← PadicInt.coe_natCast,
      ← PadicInt.coe_pow, PadicInt.norm_coe, mul_div_cancel_left₀ _ hn.ne']
    exact PadicInt.norm_le_one _⟩

theorem isometry_scaledCoordinate : Isometry (scaledCoordinate p) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← PadicInt.norm_coe, PadicInt.coe_sub]
  change ‖((generatorPower p x - 1 : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ depth p -
    ((generatorPower p y - 1 : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ depth p‖ = _
  rw [← sub_div, ← PadicInt.coe_sub, sub_sub_sub_cancel_right, norm_div,
    PadicInt.norm_coe, norm_generatorPower_sub, ← PadicInt.coe_natCast, ← PadicInt.coe_pow,
    PadicInt.norm_coe, mul_div_cancel_left₀]
  exact norm_ne_zero_iff.mpr (pow_ne_zero _ (by exact_mod_cast (prime p).ne_zero))

/-- A self-isometry of a compact metric space is onto: otherwise the forward orbit
of an omitted point stays uniformly separated. -/
private theorem surjective_isometry_compact {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : X → X} (hf : Isometry f) : Function.Surjective f := by
  intro x
  by_contra hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (isCompact_range hf.continuous).isClosed.isOpen_compl x hx
  have hit (n : ℕ) : Isometry (f^[n]) := by
    induction n with
    | zero => intro a b; rfl
    | succ n ih =>
      rw [Function.iterate_succ']
      exact hf.comp ih
  have hsep (i j : ℕ) (hij : i < j) : ε ≤ dist (f^[i] x) (f^[j] x) := by
    have hineq : ε ≤ dist (f^[j-i] x) x := by
      by_contra! h
      apply hball h
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hij)
      refine ⟨f^[k] x,?_⟩
      rw [hk, Function.iterate_succ_apply']
    have hsplit : f^[j] x = f^[i] (f^[j-i] x) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hij.le]
    rwa [hsplit, (hit i).dist_eq, dist_comm]
  obtain ⟨a, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq (fun n ↦ f^[n] x)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hlim (ε/2) (by positivity)
  have h1 := hN N le_rfl
  have h2 := hN (N+1) (Nat.le_succ N)
  have hedge := hsep _ _ (hφ (Nat.lt_succ_self N))
  simp only [Function.comp_apply] at h1 h2
  linarith [dist_triangle_right (f^[φ N] x) (f^[φ (N+1)] x) a]

theorem bijective_scaledCoordinate : Function.Bijective (scaledCoordinate p) :=
  ⟨(isometry_scaledCoordinate p).injective, surjective_isometry_compact (isometry_scaledCoordinate p)⟩

theorem parameter_mul_scaledCoordinate (x : ℤ_[p]) :
    (p : ℤ_[p]) ^ depth p * scaledCoordinate p x = generatorPower p x - 1 := by
  apply Subtype.val_injective
  rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast]
  change (p : ℚ_[p]) ^ depth p *
    (((generatorPower p x - 1 : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ depth p) = _
  exact mul_div_cancel₀ _ (pow_ne_zero _ (by exact_mod_cast (prime p).ne_zero))

/-- The principal subgroup at the standard cyclotomic depth. -/
def principalUnits : Subgroup ℤ_[p]ˣ :=
  (Units.map (PadicInt.toZModPow (p := p) (depth p)).toMonoidHom).ker

theorem mem_principalUnits_iff (u : ℤ_[p]ˣ) :
    u ∈ principalUnits p ↔ (p : ℤ_[p]) ^ depth p ∣ (u : ℤ_[p]) - 1 := by
  let f := PadicInt.toZModPow (p := p) (depth p)
  calc
    _ ↔ f (u : ℤ_[p]) = 1 := by
      change Units.map f.toMonoidHom u = 1 ↔ _
      exact ⟨fun h ↦ congrArg Units.val h, fun h ↦ Units.ext h⟩
    _ ↔ (u : ℤ_[p]) - 1 ∈ RingHom.ker f := by rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
    _ ↔ _ := by
      rw [show RingHom.ker f = _ from PadicInt.ker_toZModPow (depth p), Ideal.mem_span_singleton]

/-- The same exponential with its unit structure exposed. -/
def generatorUnit (x : ℤ_[p]) : ℤ_[p]ˣ where
  val := generatorPower p x
  inv := generatorPower p (-x)
  val_inv := by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  inv_val := by rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

@[simp] theorem val_generatorUnit (x : ℤ_[p]) : (generatorUnit p x : ℤ_[p]) = generatorPower p x := rfl

@[fun_prop] theorem continuous_generatorUnit : Continuous (generatorUnit p) := by
  apply Units.continuous_iff.mpr
  refine ⟨continuous_generatorPower p, ?_⟩
  change Continuous ((generatorPower p : ℤ_[p] → ℤ_[p]) ∘ Neg.neg)
  fun_prop

/-- The canonical group homomorphism from the additive p-adic integers to principal units. -/
@[no_expose] def principalHom : Multiplicative ℤ_[p] →* principalUnits p where
  toFun x := ⟨generatorUnit p x.toAdd, (mem_principalUnits_iff p _).mpr
    ⟨scaledCoordinate p x.toAdd, (parameter_mul_scaledCoordinate p x.toAdd).symm⟩⟩
  map_one' := by
    apply Subtype.ext
    exact Units.ext (AddChar.map_zero_eq_one _)
  map_mul' x y := by
    apply Subtype.ext
    exact Units.ext (AddChar.map_add_eq_mul _ _ _)

@[simp] theorem val_principalHom (x : Multiplicative ℤ_[p]) :
    ((principalHom p x).val : ℤ_[p]) = generatorPower p x.toAdd := by unfold principalHom; rfl

@[fun_prop] theorem continuous_principalHom : Continuous (principalHom p) := by
  exact ((continuous_generatorUnit p).comp continuous_id).subtype_mk _

theorem bijective_principalHom : Function.Bijective (principalHom p) := by
  constructor
  · intro x y h
    have hval := congrArg (fun u : principalUnits p ↦ (u.val : ℤ_[p])) h
    simp only [val_principalHom] at hval
    change x.toAdd = y.toAdd
    apply (isometry_scaledCoordinate p).injective
    apply Subtype.val_injective
    change ((generatorPower p x.toAdd - 1 : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ depth p =
      ((generatorPower p y.toAdd - 1 : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ depth p
    rw [hval]
  · intro u
    obtain ⟨a, ha⟩ := (mem_principalUnits_iff p u.val).mp u.property
    obtain ⟨x,hx⟩ := (bijective_scaledCoordinate p).surjective a
    refine ⟨Multiplicative.ofAdd x, Subtype.ext (Units.ext ?_)⟩
    change generatorPower p x = (u.val : ℤ_[p])
    have hsub : generatorPower p x - 1 = (u.val : ℤ_[p]) - 1 := by
      rw [← parameter_mul_scaledCoordinate, hx, ha]
    simpa only [sub_add_cancel] using congrArg (· + (1 : ℤ_[p])) hsub

/-- The classical topological group coordinate of principal units, also at the prime 2. -/
@[no_expose] def principalMulEquiv : Multiplicative ℤ_[p] ≃* principalUnits p :=
  MulEquiv.ofBijective (principalHom p) (bijective_principalHom p)

/-- The topological equivalence underlying the cyclotomic coordinate. -/
@[no_expose] def principalHomeomorph : Multiplicative ℤ_[p] ≃ₜ principalUnits p :=
  (principalMulEquiv p).toEquiv.toHomeomorphOfContinuousClosed
    (continuous_principalHom p) (continuous_principalHom p).isClosedMap

@[simp] theorem principalHomeomorph_apply (x : Multiplicative ℤ_[p]) :
    principalHomeomorph p x = principalMulEquiv p x := by unfold principalHomeomorph; rfl

@[simp] theorem principalHomeomorph_val (x : Multiplicative ℤ_[p]) :
    (principalHomeomorph p x).val = generatorUnit p x.toAdd := by
  rw [principalHomeomorph_apply]
  unfold principalMulEquiv principalHom
  rfl

theorem generator_topologically_generates :
    DenseRange (fun n : ℕ ↦ (principalMulEquiv p (Multiplicative.ofAdd 1))^n) := by
  have h := (principalHomeomorph p).surjective.denseRange
  convert h.comp (show DenseRange (fun n : ℕ ↦ (Multiplicative.ofAdd (n : ℤ_[p]))) from
    PadicInt.denseRange_natCast) (principalHomeomorph p).continuous using 1
  funext n
  rw [Function.comp_apply, principalHomeomorph_apply, ← map_pow]
  exact congrArg (principalMulEquiv p ∘ Multiplicative.ofAdd) (nsmul_one n)

section IntegralAmice

open scoped AbstractMeasure PowerSeries

variable {R : Type*} [NormedCommRing R] [Algebra ℤ_[p] R] [IsUltrametricDist R] [CompleteSpace R]
  [IsBoundedSMul ℤ_[p] R]

/-- Evaluate Mathlib's Amice transform against a continuous additive character.
In particular we use the actual convergent series, not a formal evaluation at an
arbitrary value of the indeterminate. -/
theorem hasSum_amiceTransform_character (μ : D(ℤ_[p], R)) (κ : AddChar ℤ_[p] R)
    (hκ : Continuous κ) :
    HasSum (fun n ↦ μ.amiceTransform.coeff n * (κ 1 - 1)^n) (μ ⟨κ, hκ⟩) := by
  let r := κ 1 - 1
  have hr : Tendsto (r ^ ·) atTop (𝓝 0) := κ.tendsto_eval_one_sub_pow hκ
  have hc : κ = PadicInt.addChar_of_value_at_one r hr :=
    PadicInt.eq_addChar_of_value_at_one hr hκ (by dsimp [r]; ring)
  have hmap : (⟨κ,hκ⟩ : C(ℤ_[p], R)) = PadicInt.mahlerSeries (r ^ ·) := by
    ext x
    exact congrArg (fun k : AddChar ℤ_[p] R ↦ k x) hc
  rw [hmap]
  have H := (AbstractMeasure.toCLMEquiv μ).hasSum (PadicInt.hasSum_mahlerSeries hr)
  convert H using 1
  · funext n
    rw [AbstractMeasure.coe_toCLMEquiv, AbstractMeasure.coeff_amiceTransform]
    have hterm : PadicInt.mahlerTerm (r^n) n =
      (r^n) • ((mahler n : C(ℤ_[p], ℤ_[p])) • (1 : C(ℤ_[p], R))) := by
      ext x
      simp [PadicInt.mahlerTerm_apply, ContinuousMap.smul_apply', Algebra.smul_def, mul_comm]
    rw [hterm]
    have hsmul := (AbstractMeasure.toCLMEquiv μ).map_smul (r^n)
      ((mahler n : C(ℤ_[p], ℤ_[p])) • (1 : C(ℤ_[p], R)))
    simp only [AbstractMeasure.coe_toCLMEquiv, smul_eq_mul] at hsmul
    rw [hsmul]
    exact mul_comm _ _
  · rw [AbstractMeasure.coe_toCLMEquiv]

end IntegralAmice
end TruthMines.Core.NumberTheory.EllipticArithmetic.CyclotomicCoordinate
