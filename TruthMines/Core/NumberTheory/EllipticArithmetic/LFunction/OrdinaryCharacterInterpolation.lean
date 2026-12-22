module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.OrdinarySymbolMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Finite-character interpolation for an ordinary modular-symbol measure

A moment is unchanged after pulling back a character to a finer residue level.
For primitive conductor p^k, integral translation makes the ordinary correction
term descend to the preceding level. Primitivity then cancels that term by
multiplication by a unit in the reduction kernel. The trivial character instead
has the two unit-root factors. Finite character orthogonality recovers
each unit cylinder from these moments, proving uniqueness on the units
without assuming any of the cylinder masses.

See Pollack, *Overconvergent Modular Symbols*, §2.12, and Pollack–Weston,
*Mazur–Tate elements of non-ordinary modular forms*, Proposition 2.3.
The result identifies the moments with modular-symbol sums, not with complex
L-values: it does not assert the algebraic period normalization of a form.
-/

@[expose] public section

noncomputable section

open scoped BigOperators AbstractMeasure Topology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.OrdinarySymbolMeasure

open TruthMines.Core.NumberTheory.EllipticArithmetic

variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] [IsDomain R]

omit [Fact p.Prime] in
private theorem pow_dvd (n : ℕ) : p^n ∣ p^(n+1) := ⟨p, pow_succ p n⟩

omit [IsDomain R] in
private theorem exists_primitive_nontrivial_unit (n : ℕ) (χ : DirichletCharacter R (p^(n+1)))
    (hχ : χ.IsPrimitive) :
    ∃ u : (ZMod (p^(n+1)))ˣ, ZMod.unitsMap (pow_dvd (p := p) n) u = 1 ∧ χ u ≠ 1 := by
  have hp := (Fact.out : p.Prime)
  let : NeZero (p^(n+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hno : ¬χ.FactorsThrough (p^n) := by
    intro hf
    have hd := χ.conductor_dvd_of_mem_conductorSet hf
    change χ.conductor = p^(n+1) at hχ
    rw [hχ] at hd
    have hlt : p^n < p^(n+1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self n)
    exact (not_le_of_gt hlt) (Nat.le_of_dvd (pow_pos hp.pos _) hd)
  have hker := mt (DirichletCharacter.factorsThrough_iff_ker_unitsMap (χ := χ) (pow_dvd n)).mpr hno
  by_contra! h
  apply hker
  intro u hu
  rw [MonoidHom.mem_ker] at hu ⊢
  apply Units.ext
  simpa using h u hu

/-- A primitive character kills any test pulled back from the preceding level. -/
private theorem primitive_sum_pullback_zero (n : ℕ) (χ : DirichletCharacter R (p^(n+1)))
    (hχ : χ.IsPrimitive) (F : ZMod (p^n) → R) :
    ∑ a : ZMod (p^(n+1)), χ a * F (ZMod.castHom (pow_dvd n) _ a) = 0 := by
  have hp := (Fact.out : p.Prime)
  let : NeZero (p^(n+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let red : ZMod (p^(n+1)) →+* ZMod (p^n) := ZMod.castHom (pow_dvd n) _
  obtain ⟨u, hu, hnu⟩ := exists_primitive_nontrivial_unit n χ hχ
  have hured : red (u : ZMod (p^(n+1))) = 1 := congrArg Units.val hu
  let e : ZMod (p^(n+1)) ≃ ZMod (p^(n+1)) :=
    ⟨fun a ↦ (u : ZMod (p^(n+1))) * a,
      fun a ↦ ((u⁻¹ : (ZMod (p^(n+1)))ˣ) : ZMod (p^(n+1))) * a,
      by intro a; simp [← mul_assoc],
      by intro a; simp [← mul_assoc]⟩
  let H := fun a : ZMod (p^(n+1)) ↦ χ a * F (red a)
  have he (a : ZMod (p^(n+1))) : H (e a) = χ u * H a := by
    change χ ((u : ZMod (p^(n+1))) * a) * F (red ((u : ZMod (p^(n+1))) * a)) =
      χ u * (χ a * F (red a))
    rw [map_mul, map_mul, hured, one_mul, mul_assoc]
  have hsum : (χ u - 1) * (∑ a, H a) = 0 := by
    rw [sub_mul, one_mul, Finset.mul_sum]
    simp_rw [← he]
    have hp := Fintype.sum_equiv e (fun a ↦ H (e a)) H (fun _ ↦ rfl)
    rw [hp, sub_self]
  change ∑ a, H a = 0
  exact (mul_eq_zero.mp hsum).resolve_left (sub_ne_zero.mpr hnu)


private theorem symbolAt_scaled_eq_previous {N : ℕ}
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] ℤ_[p])
    (n : ℕ) (a : ZMod (p^(n+1))) :
    symbolAt N φ ((p : ℚ) * ((a.val : ℚ) / (p : ℚ)^(n+1))) =
      symbolAt N φ (((ZMod.castHom (pow_dvd n) (ZMod (p^n)) a).val : ℚ) / (p : ℚ)^n) := by
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let red : ZMod (p^(n+1)) →+* ZMod (p^n) := ZMod.castHom (pow_dvd n) _
  have hval : (red a).val = a.val % p^n := by
    have ha : (a.val : ZMod (p^(n+1))) = a := ZMod.natCast_zmod_val a
    have hr : red a = (a.val : ZMod (p^n)) := by
      calc red a = red (a.val : ZMod (p^(n+1))) := congrArg red ha.symm
        _ = (a.val : ZMod (p^n)) := map_natCast red _
    rw [hr, ZMod.val_natCast]
  have ht : ((red a).val : ℚ) + (p : ℚ)^n * ((a.val / p^n : ℕ) : ℚ) = (a.val : ℚ) := by
    rw [hval]
    exact_mod_cast Nat.mod_add_div a.val (p^n)
  have hscale : (p : ℚ) * ((a.val : ℚ) / (p : ℚ)^(n+1)) = (a.val : ℚ) / (p : ℚ)^n := by
    rw [show (p : ℚ)^(n+1) = (p : ℚ)^n * p from pow_succ _ _]
    field_simp [hp]
  have hq : (a.val : ℚ) / (p : ℚ)^n =
      ((red a).val : ℚ) / (p : ℚ)^n + ((a.val / p^n : ℕ) : ℤ) := by
    rw [Int.cast_natCast]
    field_simp [hp]
    linear_combination -ht
  change _ = symbolAt N φ (((red a).val : ℚ) / (p : ℚ)^n)
  rw [hscale, hq, symbolAt_add_int]

/-- Evaluate a p-adic measure against a finite Dirichlet character, extending scalars
only after evaluating integral cylinder indicators. Nonunits already have value zero. -/
def finiteCharacterMoment (ι : ℤ_[p] →+* R) (μ : D(ℤ_[p], ℤ_[p]))
    (n : ℕ) (χ : DirichletCharacter R (p^(n+1))) : R :=
  ∑ a : ZMod (p^(n+1)), χ a * ι (μ (cylinderIndicator (n+1) ⟨a.val, ZMod.val_lt a⟩))

/-- At positive primitive conductor, the lower-level term of the ordinary
stabilization cancels, leaving the classical sum of unstabilized symbols. -/
theorem ordinarySymbolMeasure_primitive_moment {N : ℕ} (ι : ℤ_[p] →+* R)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] ℤ_[p])
    (α : ℤ_[p]ˣ) (μ : D(ℤ_[p], ℤ_[p]))
    (hμ : ∀ n r, μ (cylinderIndicator n r) = ordinarySymbolMass N φ α n r)
    (n : ℕ) (χ : DirichletCharacter R (p^(n+1))) (hχ : χ.IsPrimitive) :
    finiteCharacterMoment ι μ n χ = (ι ((α⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))^(n+1) *
      ∑ a : ZMod (p^(n+1)), χ a * ι (symbolAt N φ ((a.val : ℚ) / (p : ℚ)^(n+1))) := by
  let β : ℤ_[p] := ((α⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  let A : ZMod (p^(n+1)) → R :=
    fun a ↦ χ a * ι (symbolAt N φ ((a.val : ℚ) / (p : ℚ)^(n+1)))
  let F : ZMod (p^n) → R :=
    fun b ↦ ι (symbolAt N φ ((b.val : ℚ) / (p : ℚ)^n))
  have hpoint (a : ZMod (p^(n+1))) :
      χ a * ι (μ (cylinderIndicator (n+1) ⟨a.val, ZMod.val_lt a⟩)) =
      (ι β)^(n+1) * A a -
        ((ι β)^(n+1) * ι β) * (χ a * F (ZMod.castHom (pow_dvd n) _ a)) := by
    rw [hμ]
    unfold ordinarySymbolMass
    change χ a * ι (β^(n+1) * (symbolAt N φ ((a.val : ℚ) / (p : ℚ)^(n+1)) -
      β * symbolAt N φ ((p : ℚ) * ((a.val : ℚ) / (p : ℚ)^(n+1))))) = _
    simp only [map_mul, map_sub, map_pow, symbolAt_scaled_eq_previous, A, F]
    ring
  unfold finiteCharacterMoment
  simp_rw [hpoint]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, primitive_sum_pullback_zero n χ hχ F,
    mul_zero, sub_zero]


omit [IsDomain R] in
private theorem changeLevel_prime_pow_apply (n : ℕ) (χ : DirichletCharacter R (p^(n+1)))
    (a : ZMod (p^(n+1+1))) :
    χ.changeLevel (pow_dvd (n+1)) a = χ (ZMod.cast a) := by
  by_cases hu : IsUnit a
  · obtain ⟨u, rfl⟩ := hu
    exact DirichletCharacter.changeLevel_eq_cast_of_dvd χ (pow_dvd (n+1)) u
  · have hc : ¬ IsUnit (ZMod.cast a : ZMod (p^(n+1))) := by
      intro hc
      apply hu
      rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]
      have hr : ZMod.cast a = (a.val : ZMod (p^(n+1))) := by
        change ZMod.castHom (pow_dvd (n+1)) (ZMod (p^(n+1))) a = _
        let red : ZMod (p^(n+1+1)) →+* ZMod (p^(n+1)) := ZMod.castHom (pow_dvd (n+1)) _
        exact (congrArg red (ZMod.natCast_zmod_val a).symm).trans (map_natCast red _)
      rw [hr, ZMod.isUnit_iff_coprime] at hc
      exact ((Nat.coprime_pow_right_iff (Nat.succ_pos n) _ _).mp hc).pow_right _
    rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hc]

private def finZMod (n : ℕ) : Fin (p^n) ≃ ZMod (p^n) :=
  ⟨fun b ↦ b.val,
    fun a ↦ ⟨a.val, ZMod.val_lt a⟩,
    by intro a; apply Fin.ext; exact ZMod.val_natCast_of_lt a.isLt,
    ZMod.natCast_zmod_val⟩

omit [IsDomain R] in
private theorem finiteCharacterMoment_eq_fin (ι : ℤ_[p] →+* R) (μ : D(ℤ_[p], ℤ_[p]))
    (n : ℕ) (χ : DirichletCharacter R (p^(n+1))) :
    finiteCharacterMoment ι μ n χ =
      ∑ a : Fin (p^(n+1)), χ (a.val : ZMod (p^(n+1))) * ι (μ (cylinderIndicator (n+1) a)) := by
  unfold finiteCharacterMoment
  refine (Fintype.sum_equiv (finZMod (n+1)) _ _ (fun a => ?_)).symm
  change _ = χ (a.val : ZMod (p^(n+1))) * ι (μ (cylinderIndicator (n+1)
    ((finZMod (n+1)).symm (finZMod (n+1) a))))
  rw [Equiv.symm_apply_apply]

omit [IsDomain R] in
private theorem finiteCharacterMoment_succ (ι : ℤ_[p] →+* R) (μ : D(ℤ_[p], ℤ_[p]))
    (n : ℕ) (χ : DirichletCharacter R (p^(n+1))) :
    finiteCharacterMoment ι μ (n+1) (χ.changeLevel (pow_dvd (n+1))) =
      finiteCharacterMoment ι μ n χ := by
  rw [finiteCharacterMoment_eq_fin, finiteCharacterMoment_eq_fin]
  calc
    _ = ∑ a : Fin (p^(n+1)), ∑ j : Fin p,
        χ (a.val : ZMod (p^(n+1))) * ι (μ (cylinderIndicator (n+1+1) (residueChildren p (n+1) (a,j)))) := by
      let F : Fin (p^(n+1)) × Fin p → R := fun b ↦
        χ (b.1.val : ZMod (p^(n+1))) * ι (μ (cylinderIndicator (n+1+1) (residueChildren p (n+1) b)))
      change _ = ∑ a : Fin (p^(n+1)), ∑ j : Fin p, F (a,j)
      rw [← Fintype.sum_prod_type F]
      refine (Fintype.sum_equiv (residueChildren p (n+1)) _ _ ?_).symm
      rintro ⟨a,j⟩
      have hred : ZMod.cast ((residueChildren p (n+1) (a,j)).val : ZMod (p^(n+1+1))) =
          (a.val : ZMod (p^(n+1))) := by
        change ZMod.castHom (pow_dvd (n+1)) (ZMod (p^(n+1))) _ = _
        rw [map_natCast, residueChildren_val, Nat.cast_add, Nat.cast_mul,
          (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl (p^(n+1))), zero_mul, add_zero]
      change _ = χ.changeLevel (pow_dvd (n+1))
        ((residueChildren p (n+1) (a,j)).val : ZMod (p^(n+1+1))) * _
      rw [changeLevel_prime_pow_apply, hred]
    _ = _ := by simp only [← Finset.mul_sum, ← map_sum, ← cylinderIndicator_sum_residueChildren]

omit [IsDomain R] in
/-- Changing the presentation of a positive p-power character to a finer
residue partition does not change its moment. -/
theorem finiteCharacterMoment_changeLevel (ι : ℤ_[p] →+* R) (μ : D(ℤ_[p], ℤ_[p]))
    {n m : ℕ} (hnm : n ≤ m) (χ : DirichletCharacter R (p^(n+1))) :
    finiteCharacterMoment ι μ m (χ.changeLevel (pow_dvd_pow p (Nat.succ_le_succ hnm))) =
      finiteCharacterMoment ι μ n χ := by
  induction m, hnm using Nat.le_induction with
  | base => rw [DirichletCharacter.changeLevel_self]
  | succ m hm ih =>
    have he :
        χ.changeLevel (pow_dvd_pow p (Nat.succ_le_succ (Nat.le.step hm))) =
          (χ.changeLevel (pow_dvd_pow p (Nat.succ_le_succ hm))).changeLevel (pow_dvd (m+1)) :=
      DirichletCharacter.changeLevel_trans _ _ _
    rw [he, finiteCharacterMoment_succ, ih]


omit [IsDomain R] in
private theorem trivMoment_eq_unitIndicator (ι : ℤ_[p] →+* R) (μ : D(ℤ_[p], ℤ_[p])) :
    finiteCharacterMoment ι μ 0 (1 : DirichletCharacter R (p^(0+1))) = ι (μ unitIndicator) := by
  classical
  have hp := (Fact.out : p.Prime)
  let z : Fin (p^1) := ⟨0, pow_pos hp.pos 1⟩
  let f : Fin (p^1) → C(ℤ_[p], ℤ_[p]) :=
    fun a ↦ if a = z then 0 else cylinderIndicator 1 a
  have htest : ∑ a, f a = unitIndicator := by
    apply ContinuousMap.ext
    intro x
    let b : Fin (p^1) := ⟨(PadicInt.toZModPow 1 x).val, ZMod.val_lt _⟩
    have hbcast : (b.val : ZMod (p^1)) = PadicInt.toZModPow 1 x := ZMod.natCast_zmod_val _
    have hpoint (a : Fin (p^1)) :
        cylinderIndicator 1 a x = if b = a then 1 else 0 := by
      rw [cylinderIndicator_apply, ← hbcast,
        ← map_natCast (PadicInt.toZModPow 1) b.val, ← cylinderIndicator_apply, cylinderIndicator_at_repr]
    have hsum : (∑ a : Fin (p^1), f a x) = f b x := by
      apply Finset.sum_eq_single b
      · intro a _ ha
        by_cases h : a = z
        · simp only [f, ite_eq_left h, ContinuousMap.zero_apply]
        · simp only [f, ite_eq_right h, hpoint, ite_eq_right (Ne.symm ha)]
      · simp
    have hzero : cylinderIndicator 0 ⟨0, pow_pos hp.pos 0⟩ x = 1 := by
      have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
      rw [cylinderIndicator_apply, ite_eq_left (Subsingleton.elim _ _)]
    rw [ContinuousMap.sum_apply, hsum, unitIndicator, ContinuousMap.sub_apply, hzero, hpoint]
    change f b x = 1 - (if b = z then 1 else 0)
    by_cases hb : b = z
    · simp only [f, ite_eq_left hb, ContinuousMap.zero_apply, sub_self]
    · simp only [f, ite_eq_right hb, hpoint, ite_true, sub_zero]
  have hunit (a : Fin (p^1)) : IsUnit (a.val : ZMod (p^1)) ↔ a.val ≠ 0 := by
    simp only [ZMod.isUnit_iff_coprime, pow_one]
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    constructor
    · intro h he
      simp [he] at h
    · intro h hdiv
      exact h (Nat.eq_zero_of_dvd_of_lt hdiv (by simpa only [pow_one] using a.isLt))
  rw [finiteCharacterMoment_eq_fin]
  have he (a : Fin (p^1)) :
      (1 : DirichletCharacter R (p^1)) (a.val : ZMod (p^1)) * ι (μ (cylinderIndicator 1 a)) =
        ι (μ (f a)) := by
    by_cases hz : a = z
    · have hva : a.val = 0 := congrArg Fin.val hz
      rw [MulChar.map_nonunit _ (fun h ↦ (hunit a).mp h hva), zero_mul,
        show f a = 0 from ite_eq_left hz, map_zero, map_zero]
    · have hva : a.val ≠ 0 := fun h ↦ hz (Fin.ext h)
      rw [MulChar.one_apply ((hunit a).mpr hva), one_mul,
        show f a = cylinderIndicator 1 a from ite_eq_right hz]
  simp_rw [he]
  rw [← map_sum, ← map_sum, htest]

omit [IsDomain R] in
/-- The trivial character at any positive p-power level tests only the units. -/
theorem finiteCharacterMoment_one (ι : ℤ_[p] →+* R) (μ : D(ℤ_[p], ℤ_[p])) (n : ℕ) :
    finiteCharacterMoment ι μ n (1 : DirichletCharacter R (p^(n+1))) = ι (μ unitIndicator) := by
  have h := finiteCharacterMoment_changeLevel ι μ (Nat.zero_le n) (1 : DirichletCharacter R (p^(0+1)))
  rw [DirichletCharacter.changeLevel_one] at h
  exact h.trans (trivMoment_eq_unitIndicator ι μ)

omit [IsDomain R] in
private theorem exists_primitive_at_conductor {m d : ℕ}
    (χ : DirichletCharacter R m) (h : χ.conductor = d) (hd : d ∣ m) :
    ∃ χ₀ : DirichletCharacter R d, χ₀.IsPrimitive ∧ χ = χ₀.changeLevel hd := by
  subst d
  exact ⟨χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive, χ.changeLevel_primitiveCharacter.symm⟩

omit [IsDomain R] in
/-- The ordinary moment at the exact conductor, with the special Euler factors
for the trivial character. -/
def HasCharacterMomentAtConductor {N : ℕ} (ι : ℤ_[p] →+* R)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] ℤ_[p])
    (α : ℤ_[p]ˣ) (μ : D(ℤ_[p], ℤ_[p]))
    (n : ℕ) (χ : DirichletCharacter R (p^(n+1))) : Prop :=
    (χ = 1 ∧ finiteCharacterMoment ι μ n χ =
      (1 - ι ((α⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))^2 * ι (symbolAt N φ 0)) ∨
    ∃ (k : ℕ) (hk : k ≤ n) (χ₀ : DirichletCharacter R (p^(k+1))),
      χ₀.IsPrimitive ∧ χ = χ₀.changeLevel (pow_dvd_pow p (Nat.succ_le_succ hk)) ∧
        finiteCharacterMoment ι μ n χ = (ι ((α⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))^(k+1) *
          ∑ a : ZMod (p^(k+1)), χ₀ a * ι (symbolAt N φ ((a.val : ℚ) / (p : ℚ)^(k+1)))

/-- The complete finite-conductor formula for an ordinary eigensymbol's measure.
At conductor one it has the two unit-root factors. Finite character orthogonality recovers
each unit cylinder from these moments, proving uniqueness on the units
without assuming any of the cylinder masses. At every other conductor
one evaluates the primitive character at its exact conductor, even when
the supplied character has been pulled back to a higher level. -/
theorem ordinarySymbolMeasure_moment_at_conductor {N : ℕ} (ι : ℤ_[p] →+* R)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] ℤ_[p])
    (α : ℤ_[p]ˣ) (μ : D(ℤ_[p], ℤ_[p]))
    (hμ : ∀ n r, μ (cylinderIndicator n r) = ordinarySymbolMass N φ α n r)
    (n : ℕ) (χ : DirichletCharacter R (p^(n+1))) :
    HasCharacterMomentAtConductor ι φ α μ n χ := by
  unfold HasCharacterMomentAtConductor
  obtain ⟨k, hk, hc⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp χ.conductor_dvd_level
  cases k with
  | zero =>
    rw [pow_zero] at hc
    have htriv : χ = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hc
    left
    refine ⟨htriv, ?_⟩
    rw [htriv, finiteCharacterMoment_one, ordinarySymbolMeasure_units_mass φ α μ hμ]
    simp only [map_mul,map_pow,map_sub,map_one]
  | succ k =>
    have hkle : k ≤ n := Nat.le_of_succ_le_succ hk
    obtain ⟨χ₀, hprim, hχ⟩ :=
      exists_primitive_at_conductor χ hc (pow_dvd_pow p (Nat.succ_le_succ hkle))
    right
    refine ⟨k, hkle, χ₀, hprim, hχ, ?_⟩
    rw [hχ, finiteCharacterMoment_changeLevel ι μ hkle]
    exact ordinarySymbolMeasure_primitive_moment ι φ α μ hμ k χ₀ hprim

/-- An ordinary weight-two eigensymbol gives a unique p-adic measure with
prescribed cylinder masses and the exact moment at every finite conductor. -/
theorem existsUnique_ordinarySymbolMeasure_withConductorMoments {N : ℕ}
    (hcop : Nat.Coprime N p) (ι : ℤ_[p] →+* R)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] ℤ_[p]) (a : ℤ_[p]ˣ)
    (hφ : ∀ s, φ (weightTwoHecke N p (Fact.out : p.Prime).pos hcop s) = (a : ℤ_[p]) * φ s) :
    ∃! μ : D(ℤ_[p], ℤ_[p]), ∃ α : ℤ_[p]ˣ,
      (α : ℤ_[p])^2 - (a : ℤ_[p]) * (α : ℤ_[p]) + p = 0 ∧
        (∀ n r, μ (cylinderIndicator n r) = ordinarySymbolMass N φ α n r) ∧
        ∀ n χ, HasCharacterMomentAtConductor ι φ α μ n χ := by
  obtain ⟨μ, ⟨α, hα, hμ⟩, huniq⟩ := existsUnique_ordinarySymbolMeasure hcop φ a hφ
  refine ⟨μ, ⟨α, hα, hμ, fun n χ ↦ ordinarySymbolMeasure_moment_at_conductor ι φ α μ hμ n χ⟩, ?_⟩
  rintro ν ⟨β, hβ, hν, _⟩
  exact huniq ν ⟨β, hβ, hν⟩

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K]

private theorem unitResidue_mass_eq (ι : ℤ_[p] →+* K) (hι : Function.Injective ι)
    (μ ν : D(ℤ_[p], ℤ_[p])) (n : ℕ)
    [HasEnoughRootsOfUnity K (Monoid.exponent (ZMod (p^(n+1)))ˣ)]
    (hmom : ∀ χ : DirichletCharacter K (p^(n+1)),
      finiteCharacterMoment ι μ n χ = finiteCharacterMoment ι ν n χ)
    (b : ZMod (p^(n+1))) (hb : IsUnit b) :
    μ (cylinderIndicator (n+1) ⟨b.val, ZMod.val_lt b⟩) =
      ν (cylinderIndicator (n+1) ⟨b.val, ZMod.val_lt b⟩) := by
  classical
  let A (a : ZMod (p^(n+1))) : K :=
    ι (μ (cylinderIndicator (n+1) ⟨a.val, ZMod.val_lt a⟩)) -
      ι (ν (cylinderIndicator (n+1) ⟨a.val, ZMod.val_lt a⟩))
  have hχ (χ : DirichletCharacter K (p^(n+1))) : ∑ a, χ a * A a = 0 := by
    simp only [A,mul_sub,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (hmom χ)
  have hs : ∑ χ : DirichletCharacter K (p^(n+1)),
      χ b⁻¹ * (∑ a, χ a * A a) = 0 := by
    simp only [hχ,mul_zero,Finset.sum_const_zero]
  have hcoef : ∑ χ : DirichletCharacter K (p^(n+1)),
      χ b⁻¹ * (∑ a, χ a * A a) =
      ((p^(n+1)).totient : K) * A b := by
    calc
      _ = ∑ a : ZMod (p^(n+1)), (∑ χ : DirichletCharacter K (p^(n+1)),
          χ b⁻¹ * χ a) * A a := by
        simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
        exact Finset.sum_comm
      _ = _ := by
        simp_rw [DirichletCharacter.sum_char_inv_mul_char_eq K hb]
        simp [ite_mul]
  rw [hcoef] at hs
  have hcard : ((p^(n+1)).totient : K) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (pow_pos (Fact.out : p.Prime).pos (n+1))).ne'
  exact hι (sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left hcard))


/-- Restrict a measure to the unit locus by multiplying its tests by the
continuous indicator of the units. -/
def restrictUnits (μ : D(ℤ_[p], ℤ_[p])) : D(ℤ_[p], ℤ_[p]) :=
  let mulByUnit : C(ℤ_[p], ℤ_[p]) →L[ℤ_[p]] C(ℤ_[p], ℤ_[p]) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ unitIndicator * f
        map_add' := fun f g ↦ mul_add _ f g
        map_smul' := fun c f ↦ mul_smul_comm c _ f }
      ‖(unitIndicator : C(ℤ_[p], ℤ_[p]))‖ (fun _ ↦ norm_mul_le _ _)
  AbstractMeasure.toCLMEquiv.symm ((AbstractMeasure.toCLMEquiv μ).comp mulByUnit)

/-- The restriction ignores the part of a test supported on the nonunits. -/
theorem restrictUnits_apply (μ : D(ℤ_[p], ℤ_[p])) (f : C(ℤ_[p], ℤ_[p])) :
    restrictUnits μ f = μ (unitIndicator * f) := by
  simp only [restrictUnits, AbstractMeasure.coe_symm_toCLMEquiv, ContinuousLinearMap.comp_apply,
    AbstractMeasure.coe_toCLMEquiv]
  rfl

private theorem isUnit_padic_reduction (n : ℕ) (x : ℤ_[p]) :
    IsUnit (PadicInt.toZModPow (n+1) x) ↔ IsUnit x := by
  constructor
  · intro h
    have h1 : 1 ≤ n+1 := Nat.succ_le_succ (Nat.zero_le _)
    have hsmall := h.map (ZMod.castHom (pow_dvd_pow p h1) (ZMod (p^1)))
    have he := DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow 1 (n+1) h1) x
    change ZMod.castHom (pow_dvd_pow p h1) (ZMod (p^1))
      (PadicInt.toZModPow (n+1) x) = _ at he
    rw [he] at hsmall
    by_contra hnu
    have hz : PadicInt.toZModPow 1 x = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one,
        ← PadicInt.maximalIdeal_eq_span_p, IsLocalRing.mem_maximalIdeal]
      exact hnu
    have : Nontrivial (ZMod (p^1)) := by rw [pow_one]; infer_instance
    exact not_isUnit_zero (hz ▸ hsmall)
  · exact fun h ↦ h.map _

open scoped Classical in
private theorem unitIndicator_mul_cylinder (n : ℕ) (r : Fin (p^(n+1))) :
    unitIndicator * cylinderIndicator (n+1) r =
      if IsUnit (r.val : ZMod (p^(n+1))) then cylinderIndicator (n+1) r else 0 := by
  apply ContinuousMap.ext
  intro x
  have h := isUnit_padic_reduction n x
  rw [ContinuousMap.mul_apply, unitIndicator_apply, cylinderIndicator_apply]
  by_cases he : PadicInt.toZModPow (n+1) x = (r.val : ZMod (p^(n+1)))
  · rw [he] at h
    by_cases hu : IsUnit x
    · simp only [ite_eq_left hu, ite_eq_left (h.mpr hu), ite_eq_left he, one_mul,
        cylinderIndicator_apply]
    · have hr := fun hr ↦ hu (h.mp hr)
      simp only [ite_eq_right hu, ite_eq_right hr, ite_eq_left he, zero_mul, ContinuousMap.zero_apply]
  · by_cases hu : IsUnit (r.val : ZMod (p^(n+1)))
    · simp only [ite_eq_left hu, ite_eq_right he,mul_zero,cylinderIndicator_apply]
    · simp only [ite_eq_right hu, ite_eq_right he,mul_zero,ContinuousMap.zero_apply]

/-- Over a characteristic-zero field splitting the character groups, the
finite-order character moments determine the measure on the units. -/
theorem restrictUnits_eq_of_finiteCharacterMoments (ι : ℤ_[p] →+* K) (hι : Function.Injective ι)
    (μ ν : D(ℤ_[p], ℤ_[p]))
    (hroots : ∀ n : ℕ, HasEnoughRootsOfUnity K (Monoid.exponent (ZMod (p^(n+1)))ˣ))
    (h : ∀ (n : ℕ) (χ : DirichletCharacter K (p^(n+1))),
      finiteCharacterMoment ι μ n χ = finiteCharacterMoment ι ν n χ) :
    restrictUnits μ = restrictUnits ν := by
  have hpos (n : ℕ) (r : Fin (p^(n+1))) :
      restrictUnits μ (cylinderIndicator (n+1) r) =
        restrictUnits ν (cylinderIndicator (n+1) r) := by
    classical
    rw [restrictUnits_apply, restrictUnits_apply, unitIndicator_mul_cylinder]
    by_cases hu : IsUnit (r.val : ZMod (p^(n+1)))
    · rw [ite_eq_left hu]
      let : HasEnoughRootsOfUnity K (Monoid.exponent (ZMod (p^(n+1)))ˣ) := hroots n
      have hr : (⟨(r.val : ZMod (p^(n+1))).val, ZMod.val_lt _⟩ : Fin (p^(n+1))) = r :=
        Fin.ext (ZMod.val_natCast_of_lt r.isLt)
      simpa only [hr] using unitResidue_mass_eq ι hι μ ν n (h n) (r.val : ZMod (p^(n+1))) hu
    · simp only [ite_eq_right hu, map_zero]
  apply measure_ext_cylinders
  intro n r
  cases n with
  | zero =>
    rw [cylinderIndicator_sum_residueChildren, map_sum, map_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ hpos _ _)
  | succ n => exact hpos n r


/-- Restricting a measure to the units is idempotent. -/
theorem restrictUnits_idempotent (μ : D(ℤ_[p], ℤ_[p])) : restrictUnits (restrictUnits μ) = restrictUnits μ := by
  classical
  apply AbstractMeasure.ext
  intro f
  rw [restrictUnits_apply,restrictUnits_apply,restrictUnits_apply,← mul_assoc]
  have hi : (unitIndicator : C(ℤ_[p], ℤ_[p])) * unitIndicator = unitIndicator := by
    apply ContinuousMap.ext
    intro x
    simp only [ContinuousMap.mul_apply, unitIndicator_apply]
    split <;> simp_all
  rw [hi]

omit [CharZero K] in
/-- Dirichlet characters vanish on nonunits, so restriction preserves their moments. -/
theorem finiteCharacterMoment_restrictUnits (ι : ℤ_[p] →+* K) (μ : D(ℤ_[p], ℤ_[p]))
    (n : ℕ) (χ : DirichletCharacter K (p^(n+1))) :
    finiteCharacterMoment ι (restrictUnits μ) n χ = finiteCharacterMoment ι μ n χ := by
  classical
  unfold finiteCharacterMoment
  apply Finset.sum_congr rfl
  intro a _
  rw [restrictUnits_apply,unitIndicator_mul_cylinder,ZMod.natCast_zmod_val a]
  by_cases ha : IsUnit a
  · rw [ite_eq_left ha]
  · rw [ite_eq_right ha,MulChar.map_nonunit _ ha,zero_mul,zero_mul]

omit [CharZero K] in
private theorem conductor_eq_pow_of_primitive {n k : ℕ} (hk : k ≤ n)
    (χ : DirichletCharacter K (p^(n+1))) (ψ : DirichletCharacter K (p^(k+1)))
    (hs : ψ.IsPrimitive) (hχ : χ = ψ.changeLevel (pow_dvd_pow p (Nat.succ_le_succ hk))) :
    χ.conductor = p^(k+1) := by
  rw [hχ, DirichletCharacter.conductor_changeLevel]
  exact hs

omit [CharZero K] in
private theorem inducedPrimitive_ne_one {n k : ℕ} (hk : k ≤ n)
    (χ : DirichletCharacter K (p^(n+1))) (ψ : DirichletCharacter K (p^(k+1)))
    (hs : ψ.IsPrimitive) (hχ : χ = ψ.changeLevel (pow_dvd_pow p (Nat.succ_le_succ hk))) :
    χ ≠ 1 := by
  intro he
  have hc := conductor_eq_pow_of_primitive hk χ ψ hs hχ
  rw [he, DirichletCharacter.conductor_one] at hc
  have hp := (Fact.out : p.Prime)
  have hlt : p^0 < p^(k+1) := Nat.pow_lt_pow_right hp.one_lt (Nat.succ_pos k)
  simp only [pow_zero, ← hc, lt_self_iff_false] at hlt

omit [CharZero K] in
private theorem conductorMoment_value_unique {N : ℕ} (ι : ℤ_[p] →+* K)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] ℤ_[p])
    (α : ℤ_[p]ˣ) (μ ν : D(ℤ_[p], ℤ_[p])) (n : ℕ) (χ : DirichletCharacter K (p^(n+1)))
    (hμ : HasCharacterMomentAtConductor ι φ α μ n χ)
    (hν : HasCharacterMomentAtConductor ι φ α ν n χ) :
    finiteCharacterMoment ι μ n χ = finiteCharacterMoment ι ν n χ := by
  rcases hμ with ⟨htriv,hμ⟩ | ⟨k,hk,ψ,hψ,hχ,hμ⟩ <;>
    rcases hν with ⟨htriv',hν⟩ | ⟨l,hl,ω,hω,hχ',hν⟩
  · exact hμ.trans hν.symm
  · exact (inducedPrimitive_ne_one hl χ ω hω hχ' htriv).elim
  · exact (inducedPrimitive_ne_one hk χ ψ hψ hχ htriv').elim
  · have hpow : StrictMono (fun j : ℕ ↦ p^j) := fun _ _ hlt ↦
      Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hlt
    have hkl : k = l := Nat.succ.inj (hpow.injective
      ((conductor_eq_pow_of_primitive hk χ ψ hψ hχ).symm.trans
        (conductor_eq_pow_of_primitive hl χ ω hω hχ')))
    subst l
    have hup : ψ = ω := DirichletCharacter.changeLevel_injective
      (pow_dvd_pow p (Nat.succ_le_succ hk)) (hχ.symm.trans hχ')
    rw [hup] at hμ
    exact hμ.trans hν.symm

/-- The canonical scalar embedding into an algebraic closure of the p-adic field. -/
def padicClosureCoeff : ℤ_[p] →+* AlgebraicClosure ℚ_[p] :=
  (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp PadicInt.Coe.ringHom

private theorem closureCoeff_injective : Function.Injective (padicClosureCoeff (p := p)) :=
  (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).injective.comp Subtype.val_injective

private theorem closure_roots (n : ℕ) :
    HasEnoughRootsOfUnity (AlgebraicClosure ℚ_[p]) (Monoid.exponent (ZMod (p^(n+1)))ˣ) := by
  let : NeZero (Monoid.exponent (ZMod (p^(n+1)))ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  infer_instance

/-- An ordinary weight-two eigensymbol gives a unique measure supported on the
units with the specified character moments. Here the character values use the
algebraic closure of the p-adic field, so all finite unit-character groups split.
Unlike uniqueness from prescribed cylinders, uniqueness uses only the moments. -/
theorem existsUnique_unitsMeasure_fromConductorMoments {N : ℕ}
    (hcop : Nat.Coprime N p)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] ℤ_[p]) (a : ℤ_[p]ˣ)
    (hφ : ∀ s, φ (weightTwoHecke N p (Fact.out : p.Prime).pos hcop s) = (a : ℤ_[p]) * φ s) :
    ∃ α : ℤ_[p]ˣ,
      (α : ℤ_[p])^2 - (a : ℤ_[p]) * (α : ℤ_[p]) + p = 0 ∧
      ∃! μ : D(ℤ_[p], ℤ_[p]), restrictUnits μ = μ ∧
        ∀ n χ, HasCharacterMomentAtConductor padicClosureCoeff φ α μ n χ := by
  obtain ⟨μ, ⟨α,hα,_,hmom⟩,_⟩ :=
    existsUnique_ordinarySymbolMeasure_withConductorMoments hcop padicClosureCoeff φ a hφ
  have hrestr n χ : HasCharacterMomentAtConductor padicClosureCoeff φ α (restrictUnits μ) n χ := by
    simpa only [HasCharacterMomentAtConductor, finiteCharacterMoment_restrictUnits] using hmom n χ
  refine ⟨α,hα,restrictUnits μ,⟨restrictUnits_idempotent μ,hrestr⟩,?_⟩
  rintro ν ⟨hf,hν⟩
  have huniq := restrictUnits_eq_of_finiteCharacterMoments padicClosureCoeff closureCoeff_injective ν
    (restrictUnits μ) closure_roots
    (fun n χ ↦ conductorMoment_value_unique padicClosureCoeff φ α ν (restrictUnits μ) n χ (hν n χ) (hrestr n χ))
  simpa only [hf,restrictUnits_idempotent] using huniq

end TruthMines.Core.NumberTheory.EllipticArithmetic.OrdinarySymbolMeasure
