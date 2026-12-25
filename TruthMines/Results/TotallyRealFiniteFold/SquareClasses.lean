module

public import TruthMines.Results.TotallyRealFiniteFold.IntegralPairs
public import TruthMines.Core.NumberTheory.SingleFold.DescentMap
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# A finite set of square classes

If `a b = z²` in the ring of integers and `(a,b)` contains a fixed nonzero
element, only finitely many square classes of `a` occur. The identity
`(a,z)² = (a) (a,b,z)` separates the ideal class ambiguity from the units.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold

open TruthMines.Core.NumberTheory.SingleFold.Descent
open NumberField Ideal
open scoped nonZeroDivisors

variable {R : Type*} [CommRing R]

private theorem pair_square {a b z : R} (e : a * b = z ^ 2) :
    (span {a, z}) ^ 2 = span {a} * span {a, b, z} := by
  rw [pow_two, span_pair_mul_span_pair, mul_comm z a, Set.insert_eq_of_mem
    (by simp : a * z ∈ ({a * z, z * z} : Set R))]
  rw [span_insert a, Ideal.mul_sup, span_singleton_mul_span_singleton, scale_span,
    ← span_insert, e, pow_two]
  congr 1
  ext
  simp [or_comm]

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]

omit [NumberField K] in
private lemma class_scale (x y : K) (hy : y ≠ 0) : classOf (y ^ 2 * x) = classOf x := by
  by_cases hx : x = 0
  · rw [hx, mul_zero]
  rw [pow_two, classOf_mul (mul_ne_zero hy hy) hx, classOf_square]
  exact one_mul (classOf x)

private lemma class_units :
    (Set.range fun u : (𝓞 K)ˣ => classOf (u.val : K)).Finite := by
  classical
  let H := (powMonoidHom (α := (𝓞 K)ˣ) 2).range
  have : H.FiniteIndex :=
    Subgroup.finiteIndex_range_powMonoidHom_of_fg (𝓞 K)ˣ (by decide : 2 ≠ (0 : ℕ))
  have : Finite ((𝓞 K)ˣ ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  choose r hr using (QuotientGroup.mk_surjective (s := H))
  apply (Set.finite_range fun q : (𝓞 K)ˣ ⧸ H => classOf ((r q).val : K)).subset
  rintro _ ⟨u, rfl⟩
  let v := r (QuotientGroup.mk u)
  have he : (QuotientGroup.mk u : (𝓞 K)ˣ ⧸ H) = QuotientGroup.mk v := (hr _).symm
  obtain ⟨w, hw⟩ := QuotientGroup.eq_iff_div_mem.mp he
  change w ^ 2 = u / v at hw
  have h : ((u.val : K)) = (w.val : K) ^ 2 * (v.val : K) := by
    have hu := congrArg (fun t : (𝓞 K)ˣ => (t.val : K)) ((congrArg (· * v) hw).trans (div_mul_cancel u v))
    simpa using hu.symm
  refine ⟨QuotientGroup.mk u, ?_⟩
  change classOf (v.val : K) = classOf (u.val : K)
  rw [h, class_scale _ _ (by exact_mod_cast w.ne_zero)]

private theorem finite_by_mem {α : Type*} {s : Set α} (h : ∀ a ∈ s, s.Finite) : s.Finite := by
  rcases s.eq_empty_or_nonempty with h0 | ⟨a, ha⟩
  · rw [h0]; exact Set.finite_empty
  · exact h a ha

private theorem fixed_ideal_classes (I : Ideal (𝓞 K)) (hi : I ≠ 0)
    (c : ClassGroup (𝓞 K)) :
    {u : Classes K | ∃ (a : 𝓞 K) (J : (Ideal (𝓞 K))⁰), a ≠ 0 ∧
      ClassGroup.mk0 J = c ∧ (J : Ideal (𝓞 K)) ^ 2 = span {a} * I ∧
      u = classOf (a : K)}.Finite := by
  classical
  apply finite_by_mem
  intro u hu
  obtain ⟨a, J, ha, hj, he, rfl⟩ := hu
  apply ((class_units (K := K)).image (fun t => classOf (a : K) * t)).subset
  rintro _ ⟨b, L, hb, hl, hf, rfl⟩
  obtain ⟨r, s, hr, hs, hrl⟩ := ClassGroup.mk0_eq_mk0_iff.mp (hj.trans hl.symm)
  have h := congrArg (fun M : Ideal (𝓞 K) => M ^ 2) hrl
  rw [mul_pow, mul_pow, he, hf, ← mul_assoc, ← mul_assoc,
    span_singleton_pow, span_singleton_pow, span_singleton_mul_span_singleton,
    span_singleton_mul_span_singleton] at h
  obtain ⟨w, hw⟩ := span_singleton_eq_span_singleton.mp (mul_right_cancel₀ hi h)
  have ha' : (a : K) ≠ 0 := mt RingOfIntegers.coe_eq_zero_iff.mp ha
  have hr' : (r : K) ≠ 0 := mt RingOfIntegers.coe_eq_zero_iff.mp hr
  have hs' : (s : K) ≠ 0 := mt RingOfIntegers.coe_eq_zero_iff.mp hs
  have hw' : (w.val : K) ≠ 0 := mt RingOfIntegers.coe_eq_zero_iff.mp w.ne_zero
  have heu : (r : K) ^ 2 * (a : K) * w.val = (s : K) ^ 2 * (b : K) := by
    exact_mod_cast hw
  refine ⟨classOf (w.val : K), ⟨w, rfl⟩, ?_⟩
  change classOf (a : K) * classOf (w.val : K) = classOf (b : K)
  rw [← classOf_mul ha' hw', ← class_scale _ _ hr', ← mul_assoc, heu, class_scale _ _ hs']

/-- Uniform finite square support for two nearly coprime factors. -/
theorem finite_square_factors {d : 𝓞 K} (hd : d ≠ 0) :
    {u : Classes K | ∃ a b z : 𝓞 K, a ≠ 0 ∧ a * b = z ^ 2 ∧
        d ∈ span ({a, b} : Set (𝓞 K)) ∧ u = classOf (a : K)}.Finite := by
  let T (I : Ideal (𝓞 K)) (c : ClassGroup (𝓞 K)) :=
    {u : Classes K | ∃ (a : 𝓞 K) (J : (Ideal (𝓞 K))⁰), a ≠ 0 ∧
      ClassGroup.mk0 J = c ∧ (J : Ideal (𝓞 K)) ^ 2 = span {a} * I ∧
      u = classOf (a : K)}
  have hu : (⋃ I ∈ {I : Ideal (𝓞 K) | d ∈ I}, ⋃ c, T I c).Finite := by
    apply (finite_ideals K hd).biUnion
    intro I hi
    have hi0 : I ≠ 0 := by
      intro h
      exact hd (show d ∈ (0 : Ideal (𝓞 K)) from h ▸ (show d ∈ I from hi))
    exact Set.finite_iUnion (fixed_ideal_classes I hi0)
  apply hu.subset
  rintro _ ⟨a, b, z, ha, e, hm, rfl⟩
  have hj : span ({a, z} : Set (𝓞 K)) ≠ 0 := by
    intro h
    have ht : a ∈ span ({a, z} : Set (𝓞 K)) := subset_span (by simp)
    exact ha (show a ∈ (0 : Ideal (𝓞 K)) from h ▸ ht)
  let J : (Ideal (𝓞 K))⁰ := ⟨span {a, z}, mem_nonZeroDivisors_iff_ne_zero.mpr hj⟩
  refine Set.mem_iUnion₂.mpr ⟨span {a, b, z}, ?_,
    Set.mem_iUnion.mpr ⟨ClassGroup.mk0 J, a, J, ha, rfl, pair_square e, rfl⟩⟩
  exact Ideal.span_mono (by intro x; simp; tauto : ({a,b} : Set (𝓞 K)) ⊆ {a,b,z}) hm

/-- The two factors of a homogeneous cubic times the denominator have
bounded common ideal on a fixed set of integral coordinates. -/
private lemma cubic_common {u v d : R} (B C : R) (hd : d ∈ span ({u, v} : Set R)) :
    C * d ^ 3 ∈ span ({u * v, u ^ 2 + B * u * v + C * v ^ 2} : Set R) := by
  obtain ⟨p, q, rfl⟩ := Ideal.mem_span_pair.mp hd
  refine Ideal.mem_span_pair.mpr
    ⟨C * (3 * p ^ 2 * q * u + 3 * p * q ^ 2 * v - p ^ 3 * (B * u + C * v)) -
       q ^ 3 * (u + B * v), C * p ^ 3 * u + q ^ 3 * v, ?_⟩
  ring

theorem cubic_classes (B C : 𝓞 K) (hc : C ≠ 0) :
    {w : Classes K | ∃ x y : K, x ≠ 0 ∧ y ^ 2 = x * (x ^ 2 + B * x + C) ∧
      w = classOf x}.Finite := by
  obtain ⟨d, hd, hx⟩ := common_multiple K
  apply (finite_square_factors (mul_ne_zero hc (pow_ne_zero 3 hd))).subset
  rintro _ ⟨x, y, hx0, hy, rfl⟩
  obtain ⟨u, v, hv, hu, hm⟩ := hx x
  have hv' : (v : K) ≠ 0 := mt RingOfIntegers.coe_eq_zero_iff.mp hv
  have hu' : (u : K) ≠ 0 := hu ▸ mul_ne_zero hx0 hv'
  have hu0 : u ≠ 0 := by exact_mod_cast hu'
  let r := u * v
  let s := u ^ 2 + B * u * v + C * v ^ 2
  have he : (y * (v : K) ^ 2) ^ 2 = algebraMap (𝓞 K) K (r * s) := by
    change _ = (↑(u * v * (u ^ 2 + B * u * v + C * v ^ 2) : 𝓞 K) : K)
    push_cast
    change _ = (u : K) * (v : K) * ((u : K) ^ 2 + B * (u : K) * v + C * (v : K) ^ 2)
    rw [hu, mul_pow, hy]
    ring
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := 𝓞 K) (show 0 < 2 by decide) (he.symm ▸ isIntegral_algebraMap : IsIntegral (𝓞 K)
      ((y * (v : K) ^ 2) ^ 2))
  refine ⟨r, s, z, mul_ne_zero hu0 hv, ?_, cubic_common B C hm, ?_⟩
  · apply IsFractionRing.injective (𝓞 K) K
    rw [map_pow, hz, he]
  · change classOf x = classOf (↑(u * v : 𝓞 K) : K)
    push_cast
    rw [classOf_mul hu' hv', ← classOf_div hu' hv', (div_eq_iff hv').mpr hu]

end TruthMines.Results.TotallyRealFiniteFold
