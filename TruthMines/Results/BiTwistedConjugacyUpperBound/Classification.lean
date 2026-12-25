module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import TruthMines.Results.BiTwistedConjugacyUpperBound.StructureForcing

/-!
# Complete Classification of Attainment for the Bi-Twisted Conjugacy Upper Bound

This module resolves Question 3.12 (Section 3) of Pieter Senden and Sam Tertooy,
*Bi-twisted conjugacy in finite groups* (`arXiv:2603.01679v2`, *Mathematische Nachrichten*, 2026),
together with Proposition 3.9 (`prop:upperboundBiTwistedConjugacyNumbers`):

1. Structure theorem helper for finite abelian groups into prime-power cyclic factors.
2. Equivalence between `orderOf x ∣ Monoid.exponent (Abelianization G)` and existence of a
   surjection `G →* Subgroup.zpowers x` for any prime-power element `x : G`.
3. Extraction of a prime-power cyclic witness `x ∈ H \ Z(G)` from any forced abelian image
   `H = φ.range`.
4. Sufficiency: any witness `x` yields a single cyclic-image endomorphism `φ : G →* G` with
   `p * q * reidemeisterNumber φ φ = (p + q - 1) * |G|`.
5. Complete iff classification `attains_biTwisted_upperBound_iff` and Proposition
   `prop:upperboundBiTwistedConjugacyNumbers` (`biTwisted_upperBound_prop`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.BiTwistedConjugacyUpperBound

universe u

section FiniteAbelianHelpers

/-- Prime-power multiplicative structure theorem for finite abelian groups. -/
theorem commGroup_equiv_pi_multiplicative_zmod_primePow (A : Type u) [CommGroup A] [Finite A] :
    ∃ (ι : Type) (_ : Fintype ι) (ps : ι → ℕ) (_ : ∀ i, (ps i).Prime) (es : ι → ℕ),
      Nonempty (A ≃* ((i : ι) → Multiplicative (ZMod (ps i ^ es i)))) := by
  classical
  obtain ⟨ι, hι, ps, hps, es, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite (Additive A)
  refine ⟨ι, hι, ps, hps, es, ⟨MulEquiv.toAdditive.symm <| e.trans <|
    (DirectSum.addEquivProd _).trans (MulEquiv.piMultiplicative _).toAdditiveRight⟩⟩

/-- Canonical surjective homomorphism `Multiplicative (ZMod m) →* Subgroup.zpowers x`
whenever `orderOf x ∣ m`. -/
noncomputable def zmodToZPowers {G : Type u} [Group G] (x : G) {m : ℕ} (hdvd : orderOf x ∣ m) :
    Multiplicative (ZMod m) →* Subgroup.zpowers x := by
  let g : Subgroup.zpowers x := ⟨x, Subgroup.mem_zpowers x⟩
  let f : ℤ →+ Additive (Subgroup.zpowers x) := zmultiplesHom _ (Additive.ofMul g)
  have hf : f m = 0 := by
    change (m : ℤ) • Additive.ofMul g = 0
    rw [natCast_zsmul]
    change Additive.ofMul (g ^ m) = Additive.ofMul (1 : Subgroup.zpowers x)
    congr 1
    apply Subtype.ext
    change x ^ m = 1
    exact orderOf_dvd_iff_pow_eq_one.mp hdvd
  exact AddMonoidHom.toMultiplicative (ZMod.lift m ⟨f, hf⟩)

/-- `zmodToZPowers x hdvd` is surjective onto `Subgroup.zpowers x`. -/
theorem zmodToZPowers_surjective {G : Type u} [Group G] (x : G) {m : ℕ} (hdvd : orderOf x ∣ m) :
    Function.Surjective (zmodToZPowers x hdvd) := by
  rintro ⟨y, hy⟩
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  refine ⟨Multiplicative.ofAdd (n : ZMod m), ?_⟩
  unfold zmodToZPowers
  change (ZMod.lift m ⟨zmultiplesHom _ (Additive.ofMul (⟨x, Subgroup.mem_zpowers x⟩ :
    Subgroup.zpowers x)), _⟩ (n : ZMod m)).toMul = ⟨x ^ n, _⟩
  rw [ZMod.lift_coe]
  apply Subtype.ext
  change ((⟨x, Subgroup.mem_zpowers x⟩ : Subgroup.zpowers x) ^ n : G) = x ^ n
  simp

/-- If a prime power `r ^ k` divides `Nat.lcm a b`, then it divides `a` or `b`. -/
theorem prime_pow_dvd_lcm_iff {r k a b : ℕ} (hr : r.Prime) :
    r ^ k ∣ Nat.lcm a b ↔ r ^ k ∣ a ∨ r ^ k ∣ b := by
  constructor
  · intro hdvd
    by_cases ha : a = 0
    · left; simp [ha]
    by_cases hb : b = 0
    · right; simp [hb]
    have hlcm_ne : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
    rw [hr.pow_dvd_iff_le_factorization hlcm_ne, Nat.factorization_lcm ha hb,
      Finsupp.sup_apply, le_sup_iff] at hdvd
    rcases hdvd with h | h
    · left; exact (hr.pow_dvd_iff_le_factorization ha).mpr h
    · right; exact (hr.pow_dvd_iff_le_factorization hb).mpr h
  · rintro (h | h)
    · exact h.trans (Nat.dvd_lcm_left a b)
    · exact h.trans (Nat.dvd_lcm_right a b)

/-- If a nontrivial prime power `r ^ k` (`1 ≤ k`) divides `s.lcm d`, then it divides `d i` for
some `i ∈ s`. -/
theorem exists_prime_pow_dvd_of_dvd_finset_lcm {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (d : ι → ℕ) {r k : ℕ} (hr : r.Prime) (hk : 1 ≤ k) (hdvd : r ^ k ∣ s.lcm d) :
    ∃ i ∈ s, r ^ k ∣ d i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.lcm_empty] at hdvd
    have hle : r ^ k ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
    have hgt : 1 < r ^ k := one_lt_pow₀ hr.one_lt (by omega)
    omega
  | insert a s ha ih =>
    rw [Finset.lcm_insert] at hdvd
    rcases (prime_pow_dvd_lcm_iff hr).mp hdvd with h | h
    · exact ⟨a, Finset.mem_insert_self a s, h⟩
    · obtain ⟨i, hi, hidvd⟩ := ih h
      exact ⟨i, Finset.mem_insert_of_mem hi, hidvd⟩

/-- For any element `x` of prime-power order `orderOf x = r ^ k` in a finite group `G`,
a surjective homomorphism `G →* Subgroup.zpowers x` exists if and only if
`orderOf x ∣ Monoid.exponent (Abelianization G)`. -/
theorem exists_surjective_zpowers_iff_orderOf_dvd_exponent_abelianization
    {G : Type u} [Group G] [Fintype G] (x : G) {r k : ℕ} (hr : r.Prime) (hord : orderOf x = r ^ k) :
    (∃ f : G →* Subgroup.zpowers x, Function.Surjective f) ↔
      orderOf x ∣ Monoid.exponent (Abelianization G) := by
  constructor
  · rintro ⟨f, hsurj⟩
    obtain ⟨u, hu⟩ := hsurj ⟨x, Subgroup.mem_zpowers x⟩
    let _ : CommGroup (Subgroup.zpowers x) :=
      { (inferInstance : Group (Subgroup.zpowers x)) with
        mul_comm := fun a b => by
          obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp a.2
          obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp b.2
          apply Subtype.ext
          change (a : G) * (b : G) = (b : G) * (a : G)
          rw [← hm, ← hn, ← zpow_add, add_comm, zpow_add] }
    let g : Abelianization G →* Subgroup.zpowers x := Abelianization.lift f
    have hgu : g (Abelianization.of u) = ⟨x, Subgroup.mem_zpowers x⟩ := by
      change Abelianization.lift f (Abelianization.of u) = ⟨x, Subgroup.mem_zpowers x⟩
      rw [Abelianization.lift_apply_of]
      exact hu
    have hpow : (Abelianization.of u) ^ Monoid.exponent (Abelianization G) = 1 :=
      Monoid.pow_exponent_eq_one _
    have hxpow : x ^ Monoid.exponent (Abelianization G) = 1 := by
      have hmap := congrArg (fun a : Abelianization G => (g a : G)) hpow
      simp only [map_pow, map_one, hgu, Subgroup.coe_pow, OneMemClass.coe_one] at hmap
      exact hmap
    exact orderOf_dvd_iff_pow_eq_one.mpr hxpow
  · intro hdvd
    by_cases hkZero : k = 0
    · rw [hkZero, pow_zero] at hord
      have hxOne : x = 1 := orderOf_eq_one_iff.mp hord
      refine ⟨1, fun ⟨y, hy⟩ => ⟨1, ?_⟩⟩
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      apply Subtype.ext
      simp [hxOne]
    · have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hkZero
      classical
      have _ : Finite (Abelianization G) := Quotient.finite _
      obtain ⟨ι, hι, ps, hps, es, ⟨e⟩⟩ :=
        commGroup_equiv_pi_multiplicative_zmod_primePow (Abelianization G)
      set L := (Finset.univ : Finset ι).lcm (fun i => ps i ^ es i)
      have hexp_dvd : Monoid.exponent (Abelianization G) ∣ L := by
        rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
        intro a
        apply e.injective
        rw [map_pow, map_one]
        funext i
        change (e a i) ^ L = 1
        have hdvd_i : ps i ^ es i ∣ L := Finset.dvd_lcm (Finset.mem_univ i)
        have hzero : (L : ZMod (ps i ^ es i)) = 0 :=
          (ZMod.natCast_eq_zero_iff L (ps i ^ es i)).mpr hdvd_i
        have hsmul : L • (e a i).toAdd = 0 := by
          rw [nsmul_eq_mul, hzero, zero_mul]
        exact congrArg Multiplicative.ofAdd hsmul
      have hrk_dvd : r ^ k ∣ L := by
        rw [← hord]
        exact hdvd.trans hexp_dvd
      obtain ⟨idx, _, hidx⟩ := exists_prime_pow_dvd_of_dvd_finset_lcm Finset.univ
        (fun i => ps i ^ es i) hr hk_pos hrk_dvd
      have hord_dvd_idx : orderOf x ∣ ps idx ^ es idx := by rw [hord]; exact hidx
      let proj : Abelianization G →* Subgroup.zpowers x :=
        (zmodToZPowers x hord_dvd_idx).comp
          ((Pi.evalMonoidHom (fun i => Multiplicative (ZMod (ps i ^ es i))) idx).comp
            e.toMonoidHom)
      refine ⟨proj.comp Abelianization.of, ?_⟩
      have hsurj_eval : Function.Surjective
          (Pi.evalMonoidHom (fun i => Multiplicative (ZMod (ps i ^ es i))) idx) := fun z =>
        ⟨Pi.mulSingle idx z, by simp⟩
      have hsurj_of : Function.Surjective (Abelianization.of (G := G)) :=
        QuotientGroup.mk_surjective
      exact (zmodToZPowers_surjective x hord_dvd_idx).comp
        ((hsurj_eval.comp e.surjective).comp hsurj_of)

end FiniteAbelianHelpers

section WitnessExtraction

variable {G : Type u} [Group G] [Fintype G]

/-- From an endomorphism `φ : G →* G` whose image `H = φ.range` is abelian and satisfies
`[G : C_G(H)] = s` and `[H : H ∩ Z(G)] = r` for primes `r, s`, extract a single `r`-element
`x ∈ H \ Z(G)` with `x ^ r ∈ Z(G)`, `[G : C_G(x)] = s`, and a surjection `G →* zpowers x`. -/
theorem exists_primePower_witness_of_abelian_image (φ : G →* G) {r s : ℕ}
    (hr : r.Prime) (hs : s.Prime)
    (hC : (Subgroup.centralizer (φ.range : Set G)).index = s)
    (hZ : ((Subgroup.center G).subgroupOf φ.range).index = r)
    (hcomm : IsMulCommutative φ.range) :
    ∃ x : G,
      x ∉ Subgroup.center G ∧
      (∃ k : ℕ, 1 ≤ k ∧ orderOf x = r ^ k) ∧
      x ^ r ∈ Subgroup.center G ∧
      (Subgroup.centralizer ({x} : Set G)).index = s ∧
      (∃ f : G →* Subgroup.zpowers x, Function.Surjective f) := by
  classical
  set H := φ.range
  let _ : CommGroup H :=
    { (inferInstance : Group H) with mul_comm := hcomm.is_comm.comm }
  obtain ⟨ι, hι, ps, hps, es, ⟨e⟩⟩ := commGroup_equiv_pi_multiplicative_zmod_primePow H
  set ZH : Subgroup H := (Subgroup.center G).subgroupOf H
  let gen : ι → H := fun i =>
    e.symm (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (ps i ^ es i))))
  have hnot_all_in_ZH : ∃ idx : ι, gen idx ∉ ZH := by
    by_contra hall
    have hall' : ∀ i : ι, gen i ∈ ZH := fun i => by_contra fun hi => hall ⟨i, hi⟩
    have htop : ZH = ⊤ := by
      rw [eq_top_iff]
      intro h _
      have hdecomp : e h = ∏ i : ι, (Pi.mulSingle i
          (Multiplicative.ofAdd (1 : ZMod (ps i ^ es i)))) ^ ((e h i).toAdd.val) := by
        funext j
        rw [Finset.prod_apply]
        rw [Finset.prod_eq_single j]
        · rw [Pi.pow_apply, Pi.mulSingle_eq_same]
          have _ : NeZero (ps j ^ es j) := ⟨pow_ne_zero _ (hps j).ne_zero⟩
          have hval : ((e h j).toAdd.val : ZMod (ps j ^ es j)) = (e h j).toAdd :=
            ZMod.natCast_zmod_val _
          change e h j = Multiplicative.ofAdd (((e h j).toAdd.val) • (1 : ZMod (ps j ^ es j)))
          rw [nsmul_eq_mul, mul_one, hval]
          rfl
        · intro i _ hij
          rw [Pi.pow_apply, Pi.mulSingle_eq_of_ne hij.symm, one_pow]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      have hh_eq : h = ∏ i : ι, (gen i) ^ ((e h i).toAdd.val) := by
        apply e.injective
        calc e h
            = ∏ i : ι, (Pi.mulSingle i
                (Multiplicative.ofAdd (1 : ZMod (ps i ^ es i)))) ^ ((e h i).toAdd.val) := hdecomp
          _ = ∏ i : ι, e ((gen i) ^ ((e h i).toAdd.val)) := by
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [map_pow, e.apply_symm_apply]
          _ = e (∏ i : ι, (gen i) ^ ((e h i).toAdd.val)) := (map_prod e _ _).symm
      rw [hh_eq]
      exact ZH.prod_mem fun i _ => ZH.pow_mem (hall' i) _
    rw [htop, Subgroup.index_top] at hZ
    exact hr.ne_one hZ.symm
  obtain ⟨idx, hidx⟩ := hnot_all_in_ZH
  set x : G := (gen idx : G)
  have hxZ : x ∉ Subgroup.center G := hidx
  have hord_gen : orderOf (gen idx) = ps idx ^ es idx := by
    have hordMap : orderOf (gen idx) =
        orderOf (Pi.mulSingle (M := fun i => Multiplicative (ZMod (ps i ^ es i))) idx
          (Multiplicative.ofAdd (1 : ZMod (ps idx ^ es idx)))) := by
      rw [← orderOf_injective e.toMonoidHom e.injective (gen idx)]
      simp [gen]
    rw [hordMap]
    let msHom : Multiplicative (ZMod (ps idx ^ es idx)) →*
        ((i : ι) → Multiplicative (ZMod (ps i ^ es i))) :=
      MonoidHom.mulSingle (fun i => Multiplicative (ZMod (ps i ^ es i))) idx
    have hsingle_inj : Function.Injective msHom := fun a b hab => by
      have hfun := congrFun hab idx
      simpa [msHom] using hfun
    change orderOf (msHom (Multiplicative.ofAdd (1 : ZMod (ps idx ^ es idx)))) = ps idx ^ es idx
    rw [orderOf_injective msHom hsingle_inj]
    change addOrderOf (1 : ZMod (ps idx ^ es idx)) = ps idx ^ es idx
    have _ : NeZero (ps idx ^ es idx) := ⟨pow_ne_zero _ (hps idx).ne_zero⟩
    exact ZMod.addOrderOf_one (ps idx ^ es idx)
  have hord_x : orderOf x = ps idx ^ es idx := by
    change orderOf (H.subtype (gen idx)) = ps idx ^ es idx
    rw [orderOf_injective H.subtype Subtype.val_injective, hord_gen]
  have hq_card : Nat.card (H ⧸ ZH) = r := hZ
  have hq_neOne : (gen idx : H ⧸ ZH) ≠ 1 := by
    intro hEqOne
    exact hidx (QuotientGroup.eq_one_iff _ |>.mp hEqOne)
  have hq_ord : orderOf (gen idx : H ⧸ ZH) = r := by
    have hdvd : orderOf (gen idx : H ⧸ ZH) ∣ r := by
      rw [← hq_card]
      exact orderOf_dvd_natCard _
    have hneOne : orderOf (gen idx : H ⧸ ZH) ≠ 1 := mt orderOf_eq_one_iff.mp hq_neOne
    exact (hr.eq_one_or_self_of_dvd _ hdvd).resolve_left hneOne
  have hr_eq_p : r = ps idx := by
    have hpow_q : (gen idx : H ⧸ ZH) ^ (ps idx ^ es idx) = 1 := by
      rw [← QuotientGroup.mk_pow, ← hord_gen, pow_orderOf_eq_one, QuotientGroup.mk_one]
    have hr_dvd_pow : r ∣ ps idx ^ es idx := by
      rw [← hq_ord]
      exact orderOf_dvd_iff_pow_eq_one.mpr hpow_q
    have hr_dvd_p : r ∣ ps idx := hr.dvd_of_dvd_pow hr_dvd_pow
    exact ((hps idx).eq_one_or_self_of_dvd r hr_dvd_p).resolve_left hr.ne_one
  have hes_pos : 1 ≤ es idx := by
    by_contra hZero
    have heZero : es idx = 0 := by omega
    rw [heZero, pow_zero] at hord_x
    have hxOne : x = 1 := orderOf_eq_one_iff.mp hord_x
    exact hxZ (hxOne ▸ (Subgroup.center G).one_mem)
  have hxrZ : x ^ r ∈ Subgroup.center G := by
    have hpow_q : (gen idx : H ⧸ ZH) ^ r = 1 := by
      rw [← hq_ord, pow_orderOf_eq_one]
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hpow_q
    exact hpow_q
  have hCx_idx : (Subgroup.centralizer ({x} : Set G)).index = s := by
    have hle : Subgroup.centralizer (H : Set G) ≤ Subgroup.centralizer ({x} : Set G) :=
      Subgroup.centralizer_le (Set.singleton_subset_iff.mpr (gen idx).2)
    have hdvd : (Subgroup.centralizer ({x} : Set G)).index ∣ s := by
      rw [← hC]
      exact Subgroup.index_dvd_of_le hle
    have hneOne : (Subgroup.centralizer ({x} : Set G)).index ≠ 1 := by
      intro hEqOne
      have htop := Subgroup.index_eq_one.mp hEqOne
      apply hxZ
      rw [Subgroup.mem_center_iff]
      intro g
      have hg : g ∈ Subgroup.centralizer ({x} : Set G) := htop ▸ Subgroup.mem_top g
      exact (Subgroup.mem_centralizer_iff.mp hg x (Set.mem_singleton x)).symm
    exact (hs.eq_one_or_self_of_dvd _ hdvd).resolve_left hneOne
  have hsurj_x : ∃ f : G →* Subgroup.zpowers x, Function.Surjective f := by
    let proj : H →* Subgroup.zpowers x :=
      (zmodToZPowers x (by rw [hord_x])).comp
        ((Pi.evalMonoidHom (fun i => Multiplicative (ZMod (ps i ^ es i))) idx).comp e.toMonoidHom)
    refine ⟨proj.comp φ.rangeRestrict, ?_⟩
    have hsurj_eval : Function.Surjective
        (Pi.evalMonoidHom (fun i => Multiplicative (ZMod (ps i ^ es i))) idx) := fun z =>
      ⟨Pi.mulSingle idx z, by simp⟩
    exact (zmodToZPowers_surjective x (by rw [hord_x])).comp
      ((hsurj_eval.comp e.surjective).comp φ.rangeRestrict_surjective)
  refine ⟨x, hxZ, ⟨es idx, hes_pos, ?_⟩, hxrZ, hCx_idx, hsurj_x⟩
  rw [hord_x, hr_eq_p]

end WitnessExtraction

section Sufficiency

variable {G : Type u} [Group G] [Fintype G]

/-- Any non-central element `x : G` with `x ^ r ∈ Z(G)`, `[G : C_G(x)] = s` (for primes `r, s`),
and a surjective homomorphism `f : G →* Subgroup.zpowers x` produces a cyclic-image endomorphism
`φ : G →* G` with `φ.range = Subgroup.zpowers x` attaining `r * s * R(φ, φ) = (r + s - 1) * |G|`. -/
theorem exists_cyclicImage_endomorphism_attaining_bound {r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (x : G) (hxrZ : x ^ r ∈ Subgroup.center G)
    (hCx : (Subgroup.centralizer ({x} : Set G)).index = s)
    (f : G →* Subgroup.zpowers x) (hf : Function.Surjective f) :
    ∃ φ : G →* G,
      φ.range = Subgroup.zpowers x ∧
      r * s * reidemeisterNumber φ φ = (r + s - 1) * Fintype.card G := by
  let φ : G →* G := (Subgroup.zpowers x).subtype.comp f
  have hrange : φ.range = Subgroup.zpowers x := by
    ext y
    constructor
    · rintro ⟨g, rfl⟩
      exact (f g).2
    · intro hy
      obtain ⟨g, hg⟩ := hf ⟨y, hy⟩
      exact ⟨g, congrArg Subtype.val hg⟩
  have hC_eq : Subgroup.centralizer ((Subgroup.zpowers x : Subgroup G) : Set G) =
      Subgroup.centralizer ({x} : Set G) := by
    apply le_antisymm
    · exact Subgroup.centralizer_le (Set.singleton_subset_iff.mpr (Subgroup.mem_zpowers x))
    · intro g hg
      rw [Subgroup.mem_centralizer_iff] at hg ⊢
      have hxg : x * g = g * x := hg x (Set.mem_singleton x)
      intro y hy
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      exact (Commute.zpow_left hxg n)
  have hC_idx : (Subgroup.centralizer ((Subgroup.zpowers x : Subgroup G) : Set G)).index = s := by
    rw [hC_eq]; exact hCx
  have hS_idx : ∀ g : G, g ∉ Subgroup.centralizer ((Subgroup.zpowers x : Subgroup G) : Set G) →
      ((Subgroup.centralizer ({g} : Set G)).subgroupOf (Subgroup.zpowers x)).index = r := by
    intro g hg
    set H := Subgroup.zpowers x
    set S := (Subgroup.centralizer ({g} : Set G)).subgroupOf H
    have hS_ne_top : S ≠ ⊤ := by
      intro htop
      apply hg
      rw [hC_eq, Subgroup.mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      have hxS : (⟨x, Subgroup.mem_zpowers x⟩ : H) ∈ S := htop ▸ Subgroup.mem_top _
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff] at hxS
      exact (hxS g (Set.mem_singleton g)).symm
    have hS_idx_neOne : S.index ≠ 1 := mt Subgroup.index_eq_one.mp hS_ne_top
    have hS_idx_dvd : S.index ∣ r := by
      let gx : H := ⟨x, Subgroup.mem_zpowers x⟩
      let qx : H ⧸ S := gx
      have hqx_pow : qx ^ r = 1 := by
        change (gx : H ⧸ S) ^ r = 1
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
        rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff]
        intro y hy
        rcases Set.mem_singleton_iff.mp hy with rfl
        exact Subgroup.mem_center_iff.mp hxrZ y
      have hsurj_pow : Function.Surjective (fun k : ZMod r => qx ^ k.val) := by
        intro q
        obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientGroup.mk_surjective q
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
        have hgy : (⟨x ^ n, hy⟩ : H) = gx ^ n := by
          apply Subtype.ext; simp [gx]
        have hq_eq : ((⟨x ^ n, hy⟩ : H) : H ⧸ S) = qx ^ n := by
          rw [hgy, QuotientGroup.mk_zpow]
        have hmod : qx ^ n = qx ^ (n % (r : ℤ)).toNat := by
          have hdiv : n = (r : ℤ) * (n / (r : ℤ)) + n % (r : ℤ) :=
            (Int.mul_ediv_add_emod n (r : ℤ)).symm
          have hnonneg : 0 ≤ n % (r : ℤ) := Int.emod_nonneg n (by exact_mod_cast hr.ne_zero)
          calc qx ^ n = qx ^ ((r : ℤ) * (n / (r : ℤ)) + n % (r : ℤ)) := by rw [← hdiv]
            _ = (qx ^ (r : ℤ)) ^ (n / (r : ℤ)) * qx ^ (n % (r : ℤ)) := by
                rw [zpow_add, zpow_mul]
            _ = qx ^ (n % (r : ℤ)) := by
                rw [zpow_natCast, hqx_pow, one_zpow, one_mul]
            _ = qx ^ (n % (r : ℤ)).toNat := by
                rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg]
        have _ : NeZero r := ⟨hr.ne_zero⟩
        have hlt : (n % (r : ℤ)).toNat < r := by
          have hnonneg : 0 ≤ n % (r : ℤ) := Int.emod_nonneg n (by exact_mod_cast hr.ne_zero)
          have hlt' : n % (r : ℤ) < (r : ℤ) := Int.emod_lt_of_pos n (by exact_mod_cast hr.pos)
          omega
        refine ⟨((n % (r : ℤ)).toNat : ZMod r), ?_⟩
        dsimp only
        rw [ZMod.val_natCast_of_lt hlt, ← hmod, ← hq_eq]
      have hcard_eq : Nat.card (H ⧸ S) = orderOf qx := by
        have htop_z : Subgroup.zpowers qx = ⊤ := by
          rw [eq_top_iff]
          intro q _
          obtain ⟨k, rfl⟩ := hsurj_pow q
          exact Subgroup.npow_mem_zpowers qx k.val
        rw [← Nat.card_zpowers qx, htop_z]
        exact (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
      change Nat.card (H ⧸ S) ∣ r
      rw [hcard_eq]
      exact orderOf_dvd_iff_pow_eq_one.mpr hqx_pow
    exact (hr.eq_one_or_self_of_dvd _ hS_idx_dvd).resolve_left hS_idx_neOne
  refine ⟨φ, hrange, ?_⟩
  rw [reidemeisterNumber_self_eq_subgroupConjOrbits, hrange]
  exact (subgroupConjOrbits_mul_eq_iff (Subgroup.zpowers x) hr.two_le hs.one_le
    hC_idx.ge (fun g hg => (hS_idx g hg).ge)).mpr ⟨hC_idx, hS_idx⟩

end Sufficiency

section MainClassifications

variable {G : Type u} [Group G] [Fintype G]

/-- Proposition 3.9 (`prop:upperboundBiTwistedConjugacyNumbers`) of Senden and Tertooy
(`arXiv:2603.01679v2`): for any finite non-abelian group `G` and endomorphisms `φ, ψ : G →* G`,
with `p = smallestPrimeDivisor G` and `q = companionPrimeParam G`, the following are equivalent:
1. `(p + q - 1) * |G| < p * q * R(φ, ψ)` (equivalently `((p + q - 1)/(p * q)) * |G| < R(φ, ψ)`),
2. `φ = ψ ∧ φ.range ≤ Subgroup.center G`,
3. `R(φ, ψ) = |G|`. -/
theorem biTwisted_upperBound_prop (hG : ¬ IsMulCommutative G) (φ ψ : G →* G) :
    ((smallestPrimeDivisor G + companionPrimeParam G - 1) * Fintype.card G <
        smallestPrimeDivisor G * companionPrimeParam G * reidemeisterNumber φ ψ ↔
      φ = ψ ∧ φ.range ≤ Subgroup.center G) ∧
    (φ = ψ ∧ φ.range ≤ Subgroup.center G ↔ reidemeisterNumber φ ψ = Fintype.card G) := by
  have _ : Nontrivial G := nontrivial_of_not_isMulCommutative hG
  set p := smallestPrimeDivisor G
  set q := companionPrimeParam G
  have hp : p.Prime := smallestPrimeDivisor_prime
  have hq : q.Prime := companionPrimeParam_prime
  have hgt_imp : (p + q - 1) * Fintype.card G < p * q * reidemeisterNumber φ ψ →
      φ = ψ ∧ φ.range ≤ Subgroup.center G := by
    intro hlt
    have hφZ : φ.range ≤ Subgroup.center G := by
      by_contra hφnZ
      have hbound := (noncentral_subgroupConjOrbits_le_and_forcing hG φ.range hφnZ).1
      have hdom := Nat.mul_le_mul_left (p * q) (reidemeisterNumber_le_subgroupConjOrbits_left φ ψ)
      have hle : p * q * reidemeisterNumber φ ψ ≤ (p + q - 1) * Fintype.card G := hdom.trans hbound
      omega
    have hψZ : ψ.range ≤ Subgroup.center G := by
      by_contra hψnZ
      have hbound := (noncentral_subgroupConjOrbits_le_and_forcing hG ψ.range hψnZ).1
      have hdom := Nat.mul_le_mul_left (p * q) (reidemeisterNumber_le_subgroupConjOrbits_right φ ψ)
      have hle : p * q * reidemeisterNumber φ ψ ≤ (p + q - 1) * Fintype.card G := hdom.trans hbound
      omega
    have hfeq : φ = ψ := by
      by_contra hne
      have hstrict :=
        mul_lt_bound_of_range_le_center_of_ne (q := q) φ ψ hφZ hψZ hne hp.two_le le_rfl
      omega
    exact ⟨hfeq, hφZ⟩
  have hcenter_imp : φ = ψ ∧ φ.range ≤ Subgroup.center G →
      reidemeisterNumber φ ψ = Fintype.card G := by
    rintro ⟨heq, hφZ⟩
    exact reidemeisterNumber_eq_card_of_eq_of_range_le_center φ ψ heq hφZ
  have hcard_imp : reidemeisterNumber φ ψ = Fintype.card G →
      (p + q - 1) * Fintype.card G < p * q * reidemeisterNumber φ ψ := by
    intro hcard
    rw [hcard]
    have hcoeff : p + q - 1 < p * q := by
      have hpTwo : 2 ≤ p := hp.two_le
      have hqTwo : 2 ≤ q := hq.two_le
      have hge : p + q ≤ p * q := by nlinarith
      omega
    exact Nat.mul_lt_mul_of_pos_right hcoeff Fintype.card_pos
  exact ⟨⟨hgt_imp, fun h => hcard_imp (hcenter_imp h)⟩,
    ⟨hcenter_imp, fun h => hgt_imp (hcard_imp h)⟩⟩

/-- Complete classification of attainment for the bi-twisted conjugacy upper bound (surjection form):
a finite non-abelian group `G` admits endomorphisms `φ, ψ : G →* G` attaining
`p * q * R(φ, ψ) = (p + q - 1) * |G|` if and only if there exist `(r, s) ∈ {(p, q), (q, p)}` and
an element `x ∈ G \ Z(G)` of prime-power order `r ^ k` (`1 ≤ k`) such that `x ^ r ∈ Z(G)`,
`[G : C_G(x)] = s`, and `G` surjects onto `Subgroup.zpowers x`. -/
theorem attains_biTwisted_upperBound_iff_exists_surjection (hG : ¬ IsMulCommutative G) :
    (∃ φ ψ : G →* G,
      smallestPrimeDivisor G * companionPrimeParam G * reidemeisterNumber φ ψ =
        (smallestPrimeDivisor G + companionPrimeParam G - 1) * Fintype.card G) ↔
    ∃ r s : ℕ,
      ((r = smallestPrimeDivisor G ∧ s = companionPrimeParam G) ∨
        (r = companionPrimeParam G ∧ s = smallestPrimeDivisor G)) ∧
      ∃ x : G,
        x ∉ Subgroup.center G ∧
        (∃ k : ℕ, 1 ≤ k ∧ orderOf x = r ^ k) ∧
        x ^ r ∈ Subgroup.center G ∧
        (Subgroup.centralizer ({x} : Set G)).index = s ∧
        (∃ f : G →* Subgroup.zpowers x, Function.Surjective f) := by
  have _ : Nontrivial G := nontrivial_of_not_isMulCommutative hG
  set p := smallestPrimeDivisor G
  set q := companionPrimeParam G
  have hp : p.Prime := smallestPrimeDivisor_prime
  have hq : q.Prime := companionPrimeParam_prime
  constructor
  · rintro ⟨φ, ψ, hatt⟩
    have hnot_both : ¬ (φ.range ≤ Subgroup.center G ∧ ψ.range ≤ Subgroup.center G) := by
      rintro ⟨hφZ, hψZ⟩
      exact central_images_not_attains_bound φ ψ hφZ hψZ hp.two_le
        smallestPrimeDivisor_le_companionPrimeParam (fun _ => le_rfl) hatt
    have htheta : ∃ θ : G →* G,
        ¬ θ.range ≤ Subgroup.center G ∧
        p * q * subgroupConjOrbits θ.range = (p + q - 1) * Fintype.card G := by
      by_cases hφZ : φ.range ≤ Subgroup.center G
      · have hψnZ : ¬ ψ.range ≤ Subgroup.center G := fun hψZ => hnot_both ⟨hφZ, hψZ⟩
        have hle := (noncentral_subgroupConjOrbits_le_and_forcing hG ψ.range hψnZ).1
        have hge : (p + q - 1) * Fintype.card G ≤ p * q * subgroupConjOrbits ψ.range := by
          rw [← hatt]
          exact Nat.mul_le_mul_left (p * q) (reidemeisterNumber_le_subgroupConjOrbits_right φ ψ)
        exact ⟨ψ, hψnZ, le_antisymm hle hge⟩
      · have hle := (noncentral_subgroupConjOrbits_le_and_forcing hG φ.range hφZ).1
        have hge : (p + q - 1) * Fintype.card G ≤ p * q * subgroupConjOrbits φ.range := by
          rw [← hatt]
          exact Nat.mul_le_mul_left (p * q) (reidemeisterNumber_le_subgroupConjOrbits_left φ ψ)
        exact ⟨φ, hφZ, le_antisymm hle hge⟩
    obtain ⟨θ, hθnZ, hθeq⟩ := htheta
    obtain ⟨r, s, hrs, hC, hZ, hcomm⟩ :=
      (noncentral_subgroupConjOrbits_le_and_forcing hG θ.range hθnZ).2 hθeq
    have hr : r.Prime := by rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hs : s.Prime := by rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    obtain ⟨x, hxZ, hord, hxrZ, hCx, hsurj⟩ :=
      exists_primePower_witness_of_abelian_image θ hr hs hC hZ hcomm
    exact ⟨r, s, hrs, x, hxZ, hord, hxrZ, hCx, hsurj⟩
  · rintro ⟨r, s, hrs, x, _, _, hxrZ, hCx, f, hf⟩
    have hr : r.Prime := by rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hs : s.Prime := by rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    obtain ⟨φ, _, hφeq⟩ := exists_cyclicImage_endomorphism_attaining_bound hr hs x hxrZ hCx f hf
    refine ⟨φ, φ, ?_⟩
    rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hφeq
    · rw [mul_comm p q, show p + q - 1 = q + p - 1 by omega]
      exact hφeq

/-- Complete classification of attainment for the bi-twisted conjugacy upper bound (abelianization
exponent form): a finite non-abelian group `G` admits `φ, ψ : G →* G` attaining
`p * q * R(φ, ψ) = (p + q - 1) * |G|` if and only if there exist `(r, s) ∈ {(p, q), (q, p)}` and
an element `x ∈ G \ Z(G)` of prime-power order `r ^ k` (`1 ≤ k`) such that `x ^ r ∈ Z(G)`,
`[G : C_G(x)] = s`, and `orderOf x ∣ Monoid.exponent (Abelianization G)`. -/
theorem attains_biTwisted_upperBound_iff (hG : ¬ IsMulCommutative G) :
    (∃ φ ψ : G →* G,
      smallestPrimeDivisor G * companionPrimeParam G * reidemeisterNumber φ ψ =
        (smallestPrimeDivisor G + companionPrimeParam G - 1) * Fintype.card G) ↔
    ∃ r s : ℕ,
      ((r = smallestPrimeDivisor G ∧ s = companionPrimeParam G) ∨
        (r = companionPrimeParam G ∧ s = smallestPrimeDivisor G)) ∧
      ∃ x : G,
        x ∉ Subgroup.center G ∧
        (∃ k : ℕ, 1 ≤ k ∧ orderOf x = r ^ k) ∧
        x ^ r ∈ Subgroup.center G ∧
        (Subgroup.centralizer ({x} : Set G)).index = s ∧
        orderOf x ∣ Monoid.exponent (Abelianization G) := by
  have _ : Nontrivial G := nontrivial_of_not_isMulCommutative hG
  have hp : (smallestPrimeDivisor G).Prime := smallestPrimeDivisor_prime
  have hq : (companionPrimeParam G).Prime := companionPrimeParam_prime
  rw [attains_biTwisted_upperBound_iff_exists_surjection hG]
  constructor
  · rintro ⟨r, s, hrs, x, hxZ, ⟨k, hk, hord⟩, hxrZ, hCx, hsurj⟩
    have hr : r.Prime := by rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hdvd :=
      (exists_surjective_zpowers_iff_orderOf_dvd_exponent_abelianization x hr hord).mp hsurj
    exact ⟨r, s, hrs, x, hxZ, ⟨k, hk, hord⟩, hxrZ, hCx, hdvd⟩
  · rintro ⟨r, s, hrs, x, hxZ, ⟨k, hk, hord⟩, hxrZ, hCx, hdvd⟩
    have hr : r.Prime := by rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hsurj :=
      (exists_surjective_zpowers_iff_orderOf_dvd_exponent_abelianization x hr hord).mpr hdvd
    exact ⟨r, s, hrs, x, hxZ, ⟨k, hk, hord⟩, hxrZ, hCx, hsurj⟩

/-- Whenever a finite non-abelian group `G` attains the upper bound via some pair `(φ, ψ)`,
it attains the upper bound via a single endomorphism `(θ, θ)` with cyclic prime-power image. -/
theorem attains_biTwisted_upperBound_imp_cyclicImage_self (hG : ¬ IsMulCommutative G)
    (φ ψ : G →* G)
    (hatt : smallestPrimeDivisor G * companionPrimeParam G * reidemeisterNumber φ ψ =
      (smallestPrimeDivisor G + companionPrimeParam G - 1) * Fintype.card G) :
    ∃ θ : G →* G,
      IsCyclic θ.range ∧
      smallestPrimeDivisor G * companionPrimeParam G * reidemeisterNumber θ θ =
        (smallestPrimeDivisor G + companionPrimeParam G - 1) * Fintype.card G := by
  have _ : Nontrivial G := nontrivial_of_not_isMulCommutative hG
  have hp : (smallestPrimeDivisor G).Prime := smallestPrimeDivisor_prime
  have hq : (companionPrimeParam G).Prime := companionPrimeParam_prime
  obtain ⟨r, s, hrs, x, _, _, hxrZ, hCx, f, hf⟩ :=
    (attains_biTwisted_upperBound_iff_exists_surjection hG).mp ⟨φ, ψ, hatt⟩
  have hr : r.Prime := by rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hs : s.Prime := by rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  obtain ⟨θ, hrange, hθeq⟩ := exists_cyclicImage_endomorphism_attaining_bound hr hs x hxrZ hCx f hf
  refine ⟨θ, ?_, ?_⟩
  · rw [hrange]; infer_instance
  · rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hθeq
    · rw [mul_comm (smallestPrimeDivisor G) (companionPrimeParam G),
        show smallestPrimeDivisor G + companionPrimeParam G - 1 =
          companionPrimeParam G + smallestPrimeDivisor G - 1 by omega]
      exact hθeq

end MainClassifications

end TruthMines.Results.BiTwistedConjugacyUpperBound

end
