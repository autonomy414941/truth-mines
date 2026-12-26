module

public import TruthMines.Results.SparseLehmer.Orbit
public import TruthMines.Results.SparseLehmer.SparseReduction

/-!
# Large primes preserve the number of conjugates

On a fiber `B` of the `p`-th power map assign to each element `x` the label
`x ^ #B / ∏ y ∈ B, y`. This is a Galois-equivariant `p`-th root of unity.
If any label differs from one, the reduction modulo `p` of the polynomial
is a `(p-1)`-st power. Otherwise a single collision forces every fiber to
be a full regular `p`-gon, so the common factor `p` can be removed from
the exponents.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseLehmer

open Polynomial Finset
open scoped Classical

variable {s : Finset O} {p : ℕ} [hp : Fact p.Prime]

lemma poly_monic (s : Finset O) : (poly s).Monic := monic_prod_X_sub_C id s

private lemma conjugate_primitive {z w : K} (hz : IsPrimitiveRoot z p) (hw : IsPrimitiveRoot w p) :
    ∃ σ : G, σ z = w := by
  have hi := cyclotomic.irreducible_rat hp.out.pos
  apply minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic w)
  rw [← hw.minpoly_eq_cyclotomic_of_irreducible hi,
    hz.minpoly_eq_cyclotomic_of_irreducible hi, minpoly.aeval]

private lemma map_label_poly (hs : Orbit s) {L : O → K}
    (hL : ∀ (σ : G), ∀ x ∈ s, L (act σ x) = σ (L x)) (σ : G) (z : K) :
    (poly (s.filter fun x ↦ L x = z)).map (act σ).toRingEquiv.toRingHom =
      poly (s.filter fun x ↦ L x = σ z) := by
  have he : s.filter (fun x ↦ L x = σ z) =
      (s.filter fun x ↦ L x = z).image (act σ) := by
    conv_lhs => rw [← hs.moved σ, filter_image]
    congr 1
    exact filter_congr fun x hx ↦ by rw [hL σ x hx, (σ.injective.eq_iff)]
  rw [he, poly, poly, Polynomial.map_prod, prod_image (act σ).injective.injOn]
  simp

private lemma label_reduction (hs : Orbit s) {L : O → K}
    (hL : ∀ (σ : G), ∀ x ∈ s, L (act σ x) = σ (L x))
    {F : Type*} [Field F] [CharP F p] (r : O →+* F)
    {z w : K} (hz : IsPrimitiveRoot z p) (hw : IsPrimitiveRoot w p) :
    (poly (s.filter fun x ↦ L x = w)).map r = (poly (s.filter fun x ↦ L x = z)).map r := by
  obtain ⟨σ, rfl⟩ := conjugate_primitive hz hw
  ext n
  rw [← map_label_poly hs hL, coeff_map, coeff_map, coeff_map]
  apply reduction_fixed r hz _ _ σ
  intro τ hτ
  have he := map_label_poly hs hL τ z
  rw [hτ] at he
  simpa only [coeff_map] using! congrArg (fun f ↦ f.coeff n) he

private lemma terms_of_labels (hs : Orbit s) {P : ℤ[X]} (hP : P.map (algebraMap ℤ O) = poly s)
    {L : O → K} (hL : ∀ (σ : G), ∀ x ∈ s, L (act σ x) = σ (L x))
    (hprim : ∀ x ∈ s, IsPrimitiveRoot (L x) p) : p ≤ #P.support := by
  obtain ⟨F, hF, hFp, ⟨r⟩⟩ := exists_reduction p
  obtain ⟨a, ha⟩ := hs.inhabited
  let R := poly (s.filter fun x ↦ L x = L a)
  have he : P.map (r.comp (algebraMap ℤ O)) = R.map r ^ (p - 1) := by
    rw [← Polynomial.map_map, hP]
    have hmem : ∀ x ∈ s, L x ∈ primitiveRoots p K :=
      fun x hx ↦ (mem_primitiveRoots hp.out.pos).mpr (hprim x hx)
    unfold poly
    rw [← prod_fiberwise_of_maps_to hmem, Polynomial.map_prod]
    calc
      _ = ∏ _ ∈ primitiveRoots p K, R.map r := by
        exact prod_congr rfl fun w hw ↦ label_reduction hs hL r (hprim a ha)
          ((mem_primitiveRoots hp.out.pos).mp hw)
      _ = _ := by rw [prod_const, (hprim a ha).card_primitiveRoots, Nat.totient_prime hp.out]
  have hr : (R.map r).IsRoot (r a) := by
    rw [IsRoot, eval_map, eval₂_at_apply]
    have ha' : a ∈ s.filter fun x ↦ L x = L a := mem_filter.mpr ⟨ha, rfl⟩
    rw [show R = poly _ from rfl, poly, eval_prod, prod_eq_zero ha' (by simp), map_zero]
  have hne : R.map r ≠ 0 := ((poly_monic _).map _).ne_zero
  have hle := card_le_card (support_map_subset (r.comp (algebraMap ℤ O)) P)
  rw [he] at hle
  exact (prime_le_support_of_power ((hs.unit a ha).map r).ne_zero hne hr).trans hle

private def fiber (s : Finset O) (p : ℕ) (b : O) := s.filter (fun x ↦ x ^ p = b)

private def label (s : Finset O) (p : ℕ) (x : O) : K :=
  let B := fiber s p (x ^ p)
  (x : K) ^ #B / ∏ y ∈ B, (y : K)

private lemma fiber_act (hs : Orbit s) (p : ℕ) (b : O) (σ : G) :
    fiber s p (act σ b) = (fiber s p b).image (act σ) := by
  unfold fiber
  conv_lhs => rw [← hs.moved σ, filter_image]
  simp_rw [← map_pow, (act σ).injective.eq_iff]

private lemma label_act (hs : Orbit s) (p : ℕ) (σ : G) (x : O) :
    label s p (act σ x) = σ (label s p x) := by
  unfold label
  rw [← map_pow, fiber_act hs]
  simp only [card_image_of_injective _ (act σ).injective,
    prod_image (act σ).injective.injOn, act_val, map_div₀, map_pow, map_prod]

private lemma nonzero_val (hs : Orbit s) {x : O} (hx : x ∈ s) : (x : K) ≠ 0 :=
  fun h ↦ hs.ne_zero hx (Subtype.ext h)

private lemma label_pow (hs : Orbit s) {x : O} (hx : x ∈ s) (p : ℕ) :
    label s p x ^ p = 1 := by
  let B := fiber s p (x ^ p)
  have he : (∏ y ∈ B, (y : K)) ^ p = ((x : K) ^ p) ^ #B := by
    rw [← prod_pow, ← prod_const]
    apply prod_congr rfl
    intro y hy
    exact congrArg (fun t : O ↦ (t : K)) (mem_filter.mp hy).2
  change ((x : K) ^ #B / ∏ y ∈ B, (y : K)) ^ p = 1
  rw [div_pow, pow_right_comm, he, div_self (pow_ne_zero _ (pow_ne_zero _ (nonzero_val hs hx)))]

omit hp in
private lemma pow_eq_prod (hs : Orbit s) {x b : O} (hxb : x ^ p = b)
    (hl : label s p x = 1) :
    (x : K) ^ #(fiber s p b) = ∏ y ∈ fiber s p b, (y : K) := by
  subst b
  have hn : ∏ y ∈ fiber s p (x ^ p), (y : K) ≠ 0 :=
    prod_ne_zero_iff.mpr fun y hy ↦ nonzero_val hs (mem_filter.mp hy).1
  exact (div_eq_one_iff_eq hn).mp hl

private lemma full_fiber (hs : Orbit s) (hl : ∀ x ∈ s, label s p x = 1)
    {x y : O} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) (he : x ^ p = y ^ p) :
    p ≤ #(fiber s p (x ^ p)) := by
  have hdiv : (x : K) / y ≠ 1 :=
    fun h ↦ hxy (Subtype.ext ((div_eq_one_iff_eq (nonzero_val hs hy)).mp h))
  have hpw : ((x : K) / y) ^ p = 1 := by
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (nonzero_val hs hy))]
    exact congrArg (fun t : O ↦ (t : K)) he
  have hprim := isPrimitiveRoot_of_mem_nthRootsFinset hp.out
    ((mem_nthRootsFinset hp.out.pos 1).mpr hpw) hdiv
  have hcard : 0 < #(fiber s p (x ^ p)) :=
    card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  apply Nat.le_of_dvd hcard
  apply hprim.dvd_of_pow_eq_one
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (nonzero_val hs hy))]
  exact (pow_eq_prod hs rfl (hl x hx)).trans (pow_eq_prod hs he.symm (hl y hy)).symm

private lemma fiber_poly {b : O} (h : p ≤ #(fiber s p b)) :
    poly (fiber s p b) = X ^ p - C b := by
  have hm := monic_X_pow_sub_C b hp.out.ne_zero
  have hd : poly (fiber s p b) ∣ X ^ p - C b := by
    apply (Multiset.prod_X_sub_C_dvd_iff_le_roots hm.ne_zero (fiber s p b).val).mpr
    rw [Multiset.le_iff_subset (fiber s p b).nodup]
    intro x hx
    have he := (mem_filter.mp (show x ∈ fiber s p b from hx)).2
    rw [mem_roots hm.ne_zero, IsRoot, eval_sub, eval_pow, eval_X, eval_C, he, sub_self]
  exact (eq_of_monic_of_dvd_of_natDegree_le (poly_monic _) hm hd
    (by rw [poly_degree, natDegree_X_pow_sub_C]; exact h)).symm

/-- If `p` exceeds the number of terms, a collision of two conjugates after
powering is only possible when every exponent is divisible by `p`. -/
theorem expand_of_collision (hs : Orbit s) {P : ℤ[X]} (hP : P.map (algebraMap ℤ O) = poly s)
    (hk : #P.support < p) {x y : O} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y)
    (he : x ^ p = y ^ p) : expand ℤ p (contract p P) = P := by
  have hl : ∀ a ∈ s, label s p a = 1 := by
    intro a ha
    by_contra hn
    have hprim (b : O) (hb : b ∈ s) : IsPrimitiveRoot (label s p b) p := by
      apply isPrimitiveRoot_of_mem_nthRootsFinset hp.out
        ((mem_nthRootsFinset hp.out.pos 1).mpr (label_pow hs hb p))
      obtain ⟨σ, rfl⟩ := hs.transitive a ha b hb
      rw [label_act hs, ← map_one σ]
      exact σ.injective.ne hn
    exact hk.not_ge (terms_of_labels hs hP (fun σ a _ ↦ label_act hs p σ a) hprim)
  let t := s.image (fun a ↦ a ^ p)
  have heq : poly s = expand O p (poly t) := by
    have hm : ∀ a ∈ s, a ^ p ∈ t := fun a ha ↦ mem_image_of_mem _ ha
    unfold poly
    rw [← prod_fiberwise_of_maps_to (g := fun a ↦ a ^ p) hm, map_prod]
    refine prod_congr rfl fun b hb ↦ ?_
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    obtain ⟨σ, rfl⟩ := hs.transitive x hx a ha
    rw [map_sub, expand_X, expand_C]
    exact fiber_poly (full_fiber hs hl (hs.stable σ x hx) (hs.stable σ y hy)
      ((act σ).injective.ne hxy) (by rw [← map_pow, ← map_pow, he]))
  apply Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective ℤ O)
  rw [map_expand, map_contract hp.out.ne_zero, hP, heq, contract_expand p hp.out.ne_zero]

/-- After removing common exponents, no prime larger than the support can
reduce the degree of the orbit. -/
theorem prime_injOn (hs : Orbit s) {P : ℤ[X]} (hP : P.map (algebraMap ℤ O) = poly s)
    (hk : #P.support < p) (hred : expand ℤ p (contract p P) ≠ P) :
    Set.InjOn (fun a : O ↦ a ^ p) ↑s := by
  intro x hx y hy he
  by_contra hn
  exact hred (expand_of_collision hs hP hk hx hy hn he)

end TruthMines.Results.SparseLehmer
