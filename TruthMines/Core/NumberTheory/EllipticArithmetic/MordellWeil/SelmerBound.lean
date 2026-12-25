module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.PowerClasses

/-!
# The order of the Selmer group `K⟮S, n⟯` of a number field

For a number field `K`, a finite set `S` of primes of `𝓞 K` and `n > 0`, Mathlib's Selmer group
`K⟮S, n⟯` is finite (`finite_selmerGroup`). This file bounds its order:

`#K⟮S, n⟯ ≤ n ^ (#S + r + 1) · #Cl(K)[n]`,

where `r = r₁ + r₂ - 1` is the unit rank and `Cl(K)[n]` is the `n`-torsion of the class group
(`card_selmerGroup_le`). The three factors come from the valuations at `S`, from the units
modulo `n`-th powers (`card_units_quotient_pow_le`), and from the classes of the ideals `𝔞` with
`𝔞ⁿ = (x)` (`card_selmerGroup_empty_le`).

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., proof of VIII.1.6 and
  Exercise 8.1.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open NumberField IsDedekindDomain FractionalIdeal
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- If `n` divides the order of `x` at every prime, then `∏_v v^{ord_v(x) / n}` is an `n`-th
root of the principal ideal `(x)`. -/
lemma floorDivIdeal_pow_eq {n : ℕ} {x : K} (hx : x ≠ 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), (n : ℤ) ∣ ordPlace (FinitePlace.mk v) x) :
    floorDivIdeal n x ^ n = spanSingleton (𝓞 K)⁰ x := by
  have hI := finprod_heightOneSpectrum_factorization' (K := K)
    (show floorDivIdeal n x ^ n ≠ 0 from pow_ne_zero n (floorDivIdeal_ne_zero n x))
  have hJ := finprod_heightOneSpectrum_factorization' (K := K)
    (show spanSingleton (𝓞 K)⁰ x ≠ 0 from spanSingleton_eq_zero_iff.not.mpr hx)
  rw [← hI, ← hJ]
  refine finprod_congr fun v => ?_
  rw [count_pow, count_floorDivIdeal, count_spanSingleton_eq_ordPlace,
    Int.mul_ediv_cancel' (h v)]

/-- The class of the `n`-th root ideal is `n`-torsion in the class group. -/
lemma classGroup_mk_floorDivIdealUnit_pow {n : ℕ} {x : K} (hx : x ≠ 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), (n : ℤ) ∣ ordPlace (FinitePlace.mk v) x) :
    ClassGroup.mk K (floorDivIdealUnit n x) ^ n = 1 := by
  have hval : ((floorDivIdealUnit n x ^ n : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) = spanSingleton (𝓞 K)⁰ x := by
    rw [Units.val_pow_eq_pow_val]
    exact floorDivIdeal_pow_eq hx h
  rw [← map_pow, ClassGroup.mk_eq_one_iff, hval]
  exact (isPrincipal_iff _).mpr ⟨x, rfl⟩

/-- Two elements whose orders are divisible by `n` at every prime and whose `n`-th root ideals
have the same class differ, modulo `n`-th powers, by a unit of `𝓞 K`. -/
lemma exists_unit_mk_eq_of_classGroup_eq {n : ℕ} (x y : Kˣ)
    (hx : ∀ v : HeightOneSpectrum (𝓞 K), (n : ℤ) ∣ ordPlace (FinitePlace.mk v) (x : K))
    (hy : ∀ v : HeightOneSpectrum (𝓞 K), (n : ℤ) ∣ ordPlace (FinitePlace.mk v) (y : K))
    (hcl : ClassGroup.mk K (floorDivIdealUnit n (x : K)) =
      ClassGroup.mk K (floorDivIdealUnit n (y : K))) :
    ∃ u : (𝓞 K)ˣ, (y : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u : Kˣ) * x := by
  have hrem : ∀ w : FinitePlace K,
      ordPlace w (x : K) % (n : ℤ) = ordPlace w (y : K) % (n : ℤ) := by
    intro w
    rw [← FinitePlace.mk_maximalIdeal w, Int.emod_eq_zero_of_dvd (hx _),
      Int.emod_eq_zero_of_dvd (hy _)]
  obtain ⟨u, t, ht, hxt⟩ := exists_unit_mul_pow_of_eq n x.ne_zero y.ne_zero hrem hcl
  refine ⟨u, ?_⟩
  have hyu : y = Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u * x * (Units.mk0 t ht) ^ n := by
    ext
    simp [hxt]
  have hpow : ((Units.mk0 t ht ^ n : Kˣ) : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨_, rfl⟩
  conv_lhs => rw [hyu]
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, hpow]
  exact mul_one (M := Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) _

/-- The index of the `n`-th powers in the unit group of a number field is at most
`n ^ (r + 1)`, where `r` is the unit rank. -/
theorem card_units_quotient_pow_le {n : ℕ} (hn : 0 < n) :
    Nat.card ((𝓞 K)ˣ ⧸ (powMonoidHom n : (𝓞 K)ˣ →* (𝓞 K)ˣ).range) ≤
      n ^ (Units.rank K + 1) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Units.torsion K)
  let q : (𝓞 K)ˣ →* (𝓞 K)ˣ ⧸ (powMonoidHom n : (𝓞 K)ˣ →* (𝓞 K)ˣ).range := QuotientGroup.mk' _
  have hpow : ∀ (g : (𝓞 K)ˣ) (k : ℤ), q (g ^ k) = q (g ^ (k : ZMod n).val) := by
    intro g k
    have hk : k = (n : ℤ) * (k / n) + ((k : ZMod n).val : ℤ) := by
      rw [ZMod.val_intCast]
      exact (Int.mul_ediv_add_emod k n).symm
    have h1 : q ((g ^ (k / (n : ℤ))) ^ n) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨_, rfl⟩
    conv_lhs => rw [hk]
    rw [zpow_add, zpow_mul', zpow_natCast, zpow_natCast, map_mul, h1]
    exact one_mul (M := (𝓞 K)ˣ ⧸ (powMonoidHom n : (𝓞 K)ˣ →* (𝓞 K)ˣ).range) _
  let ψ : ZMod n × (Fin (Units.rank K) → ZMod n) →
      (𝓞 K)ˣ ⧸ (powMonoidHom n : (𝓞 K)ˣ →* (𝓞 K)ˣ).range :=
    fun p => q ((ζ : (𝓞 K)ˣ) ^ p.1.val * ∏ i, Units.fundSystem K i ^ (p.2 i).val)
  have hψ : Function.Surjective ψ := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨⟨t, e⟩, hx, -⟩ := Units.exist_unique_eq_mul_prod K x
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hζ t)
    refine ⟨((m : ZMod n), fun i => (e i : ZMod n)), ?_⟩
    change q (_ * _) = q x
    rw [hx, map_mul, map_mul, map_prod, map_prod, ← hm, Subgroup.coe_zpow, hpow]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => (hpow _ (e i)).symm)
  calc Nat.card ((𝓞 K)ˣ ⧸ (powMonoidHom n : (𝓞 K)ˣ →* (𝓞 K)ˣ).range)
      ≤ Nat.card (ZMod n × (Fin (Units.rank K) → ZMod n)) :=
        Nat.card_le_card_of_surjective ψ hψ
    _ = n ^ (Units.rank K + 1) := by
        rw [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_succ, mul_comm]

/-- **The order of `K⟮∅, n⟯`** is at most `n ^ (r + 1) · #Cl(K)[n]`. -/
theorem card_selmerGroup_empty_le {n : ℕ} (hn : 0 < n) :
    Nat.card (selmerGroup (R := 𝓞 K) (K := K)
        (S := (∅ : Set (HeightOneSpectrum (𝓞 K)))) (n := n)) ≤
      n ^ (Units.rank K + 1) *
        Nat.card (powMonoidHom n : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).ker := by
  classical
  have : Fact (0 < n) := ⟨hn⟩
  let U := (selmerGroup.fromUnit (R := 𝓞 K) (K := K) (n := n)).range
  have hU : Nat.card U = Nat.card ((𝓞 K)ˣ ⧸ (powMonoidHom n : (𝓞 K)ˣ →* (𝓞 K)ˣ).range) := by
    rw [← Subgroup.index_ker, selmerGroup.fromUnit_ker]
    rfl
  have hdvd : ∀ (g : selmerGroup (R := 𝓞 K) (K := K)
      (S := (∅ : Set (HeightOneSpectrum (𝓞 K)))) (n := n)) (v : HeightOneSpectrum (𝓞 K)),
      (n : ℤ) ∣ ordPlace (FinitePlace.mk v) ((Quotient.out g.1 : Kˣ) : K) := fun g v =>
    (mk_mem_selmerGroup_iff (Quotient.out g.1)).mp
      ((QuotientGroup.out_eq' g.1).symm ▸ g.2) v (Set.notMem_empty v)
  let θ : selmerGroup (R := 𝓞 K) (K := K) (S := (∅ : Set (HeightOneSpectrum (𝓞 K)))) (n := n) →
      (powMonoidHom n : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).ker := fun g =>
    ⟨ClassGroup.mk K (floorDivIdealUnit n ((Quotient.out g.1 : Kˣ) : K)),
      classGroup_mk_floorDivIdealUnit_pow (Units.ne_zero _) (hdvd g)⟩
  have hθ : ∀ g g', θ g = θ g' → (QuotientGroup.mk g : _ ⧸ U) = QuotientGroup.mk g' := by
    intro g g' hgg
    obtain ⟨u, hu⟩ := exists_unit_mk_eq_of_classGroup_eq (Quotient.out g.1) (Quotient.out g'.1)
      (hdvd g) (hdvd g') (congrArg Subtype.val hgg)
    rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at hu
    refine QuotientGroup.eq.mpr ⟨u, Subtype.ext ?_⟩
    change (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u : Kˣ ⧸ _) = g.1⁻¹ * g'.1
    rw [hu]
    exact (inv_mul_cancel_comm_assoc _ _).symm
  have hindex : U.index ≤
      Nat.card (powMonoidHom n : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).ker := by
    refine Nat.card_le_card_of_injective (fun c => θ (Quotient.out c)) fun c c' hcc => ?_
    rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c']
    exact hθ _ _ hcc
  calc Nat.card (selmerGroup (R := 𝓞 K) (K := K)
        (S := (∅ : Set (HeightOneSpectrum (𝓞 K)))) (n := n))
      = Nat.card U * U.index := (Subgroup.card_mul_index U).symm
    _ ≤ n ^ (Units.rank K + 1) *
        Nat.card (powMonoidHom n : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).ker :=
      Nat.mul_le_mul (hU ▸ card_units_quotient_pow_le hn) hindex

/-- **The order of the Selmer group `K⟮S, n⟯`** of a number field, for a finite set `S` of primes
and `n > 0`, is at most `n ^ (#S + r + 1) · #Cl(K)[n]`, where `r` is the unit rank. -/
theorem card_selmerGroup_le {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) {n : ℕ}
    (hn : 0 < n) :
    Nat.card (selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := n)) ≤
      n ^ (S.ncard + Units.rank K + 1) *
        Nat.card (powMonoidHom n : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).ker := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have : Finite S := hS.to_subtype
  let val := selmerGroup.valuation (R := 𝓞 K) (K := K) (S := S) (n := n)
  have hker : Nat.card val.ker = Nat.card (selmerGroup (R := 𝓞 K) (K := K)
      (S := (∅ : Set (HeightOneSpectrum (𝓞 K)))) (n := n)) := by
    rw [selmerGroup.valuation_ker_eq]
    exact Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (selmerGroup.monotone (Set.empty_subset S))).toEquiv
  have hrange : Nat.card val.range ≤ n ^ S.ncard := by
    calc Nat.card val.range ≤ Nat.card (S → Multiplicative (ZMod n)) :=
          Nat.card_le_card_of_injective _ Subtype.val_injective
      _ = n ^ S.ncard := by
          rw [Nat.card_fun, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
          rfl
  calc Nat.card (selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := n))
      = Nat.card val.ker * val.ker.index := (Subgroup.card_mul_index _).symm
    _ ≤ (n ^ (Units.rank K + 1) *
          Nat.card (powMonoidHom n : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).ker) * n ^ S.ncard := by
        rw [hker, Subgroup.index_ker]
        exact Nat.mul_le_mul (card_selmerGroup_empty_le hn) hrange
    _ = n ^ (S.ncard + Units.rank K + 1) *
          Nat.card (powMonoidHom n : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).ker := by
        ring

end TruthMines.Core.NumberTheory.EllipticArithmetic
