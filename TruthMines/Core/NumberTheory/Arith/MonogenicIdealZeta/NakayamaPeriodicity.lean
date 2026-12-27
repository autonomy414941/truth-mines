-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-!
# Characteristic-Free Nakayama Periodicity, Quotient Base-Change & Global CRT Factorization

Proves:
1. `steinbergCharPoly_monic`, `steinbergCharPoly_natDegree`, and `steinbergCharPoly_map`.
2. Canonical base-change isomorphism `monogenicQuotBaseChangeEquiv`:
   `(MonogenicOrder R n a c) ⧸ Ideal.map (algebraMap R _) J ≃+* MonogenicOrder (R ⧸ J) n (mk J ∘ a) (mk J c)`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

open NumberField Polynomial
open scoped BigOperators Classical Polynomial
open TruthMines.Core.NumberTheory.Arith

/-! ### 1. Monicity, Degree, and Ring-Homomorphism Naturality of `steinbergCharPoly` -/

theorem steinbergCharPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (a : Fin (n - 1) → R) (c : R) :
    (steinbergCharPoly n a c).map f = steinbergCharPoly n (fun i => f (a i)) (f c) := by
  simp [steinbergCharPoly, Polynomial.map_sum]

private lemma steinbergLowerTerms_degree_lt {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (a : Fin (n - 1) → R) (c : R) :
    ((∑ i : Fin (n - 1),
        C ((-1 : R) ^ ((i : ℕ) + 1) * a i) * X ^ (n - 1 - (i : ℕ))) +
      C ((-1 : R) ^ n * c)).degree < (n : WithBot ℕ) := by
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr ?_
    intro i _
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
    have hi : (i : ℕ) < n - 1 := i.isLt
    exact Nat.cast_lt.mpr (by omega)
  · refine lt_of_le_of_lt Polynomial.degree_C_le ?_
    exact Nat.cast_pos.mpr (by omega)

theorem steinbergCharPoly_monic {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (a : Fin (n - 1) → R) (c : R) :
    (steinbergCharPoly n a c).Monic := by
  have hrew : steinbergCharPoly n a c =
      X ^ n + ((∑ i : Fin (n - 1),
        C ((-1 : R) ^ ((i : ℕ) + 1) * a i) * X ^ (n - 1 - (i : ℕ))) +
        C ((-1 : R) ^ n * c)) := by
    unfold steinbergCharPoly
    rw [add_assoc]
  rw [hrew]
  by_cases htriv : Subsingleton R
  · exact Polynomial.monic_of_subsingleton _
  · have : Nontrivial R := not_subsingleton_iff_nontrivial.mp htriv
    refine Polynomial.Monic.add_of_left (Polynomial.monic_X_pow n) ?_
    rw [Polynomial.degree_X_pow]
    exact steinbergLowerTerms_degree_lt hn a c

theorem steinbergCharPoly_natDegree {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (hn : 1 ≤ n) (a : Fin (n - 1) → R) (c : R) :
    (steinbergCharPoly n a c).natDegree = n := by
  have hrew : steinbergCharPoly n a c =
      X ^ n + ((∑ i : Fin (n - 1),
        C ((-1 : R) ^ ((i : ℕ) + 1) * a i) * X ^ (n - 1 - (i : ℕ))) +
        C ((-1 : R) ^ n * c)) := by
    unfold steinbergCharPoly
    rw [add_assoc]
  rw [hrew, Polynomial.natDegree_add_eq_left_of_degree_lt]
  · exact Polynomial.natDegree_X_pow n
  · rw [Polynomial.degree_X_pow]
    exact steinbergLowerTerms_degree_lt hn a c

/-! ### 2. Quotient Base-Change Isomorphism for `AdjoinRoot` and `MonogenicOrder` -/

/-- For any commutative ring `R`, ideal `J ◁ R`, polynomial `P ∈ R[X]`, and `Q ∈ (R ⧸ J)[X]`
with `P.map (Ideal.Quotient.mk J) = Q`, quotienting `AdjoinRoot P` by
`Ideal.map (AdjoinRoot.of P) J` is canonically ring-isomorphic to `AdjoinRoot Q`. -/
def adjoinRootQuotMapEquivOfEq {R : Type*} [CommRing R] (J : Ideal R) (P : R[X])
    (Q : (R ⧸ J)[X]) (hPQ : P.map (Ideal.Quotient.mk J) = Q) :
    (AdjoinRoot P ⧸ Ideal.map (AdjoinRoot.of P) J) ≃+* AdjoinRoot Q := by
  let π : R →+* R ⧸ J := Ideal.Quotient.mk J
  let I_map : Ideal (AdjoinRoot P) := Ideal.map (AdjoinRoot.of P) J
  let mkQ : AdjoinRoot P →+* (AdjoinRoot P ⧸ I_map) := Ideal.Quotient.mk I_map
  let fwd_raw : AdjoinRoot P →+* AdjoinRoot Q :=
    AdjoinRoot.map π P Q (hPQ ▸ dvd_rfl)
  have hfwd_ker : I_map ≤ RingHom.ker fwd_raw := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    change fwd_raw (AdjoinRoot.of P r) = 0
    simp only [fwd_raw, AdjoinRoot.map_of]
    have h0 : π r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hr
    rw [h0, map_zero]
  let fwd : (AdjoinRoot P ⧸ I_map) →+* AdjoinRoot Q :=
    Ideal.Quotient.lift I_map fwd_raw hfwd_ker
  let base_to_quot : (R ⧸ J) →+* (AdjoinRoot P ⧸ I_map) :=
    Ideal.Quotient.lift J (mkQ.comp (AdjoinRoot.of P)) (fun r hr => by
      change mkQ (AdjoinRoot.of P r) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr))
  have hbwd_root : Polynomial.eval₂ base_to_quot (mkQ (AdjoinRoot.root P)) Q = 0 := by
    rw [← hPQ, Polynomial.eval₂_map]
    change Polynomial.eval₂ (mkQ.comp (AdjoinRoot.of P)) (mkQ (AdjoinRoot.root P)) P = 0
    rw [← Polynomial.hom_eval₂, ← AdjoinRoot.algebraMap_eq, ← Polynomial.aeval_def,
      AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  let bwd : AdjoinRoot Q →+* (AdjoinRoot P ⧸ I_map) :=
    AdjoinRoot.lift base_to_quot (mkQ (AdjoinRoot.root P)) hbwd_root
  have hleft : bwd.comp fwd = RingHom.id (AdjoinRoot P ⧸ I_map) := by
    apply Ideal.Quotient.ringHom_ext
    apply AdjoinRoot.ringHom_ext
    · ext r
      change bwd (fwd (mkQ (AdjoinRoot.of P r))) = mkQ (AdjoinRoot.of P r)
      change bwd (fwd_raw (AdjoinRoot.of P r)) = mkQ (AdjoinRoot.of P r)
      rw [AdjoinRoot.map_of, AdjoinRoot.lift_of]
      rfl
    · change bwd (fwd (mkQ (AdjoinRoot.root P))) = mkQ (AdjoinRoot.root P)
      change bwd (fwd_raw (AdjoinRoot.root P)) = mkQ (AdjoinRoot.root P)
      rw [AdjoinRoot.map_root, AdjoinRoot.lift_root]
  have hright : fwd.comp bwd = RingHom.id (AdjoinRoot Q) := by
    apply AdjoinRoot.ringHom_ext
    · ext r
      change fwd (bwd (AdjoinRoot.of Q (π r))) = AdjoinRoot.of Q (π r)
      rw [AdjoinRoot.lift_of]
      change fwd (mkQ (AdjoinRoot.of P r)) = AdjoinRoot.of Q (π r)
      change fwd_raw (AdjoinRoot.of P r) = AdjoinRoot.of Q (π r)
      exact AdjoinRoot.map_of (f := π) (p := P) (q := Q) (hPQ ▸ dvd_rfl) r
    · change fwd (bwd (AdjoinRoot.root Q)) = AdjoinRoot.root Q
      rw [AdjoinRoot.lift_root]
      change fwd_raw (AdjoinRoot.root P) = AdjoinRoot.root Q
      exact AdjoinRoot.map_root π P Q (hPQ ▸ dvd_rfl)
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := fun x => DFunLike.congr_fun hleft x
      right_inv := fun x => DFunLike.congr_fun hright x
      map_mul' := fwd.map_mul'
      map_add' := fwd.map_add' }

/-- Base-change ring isomorphism for `MonogenicOrder R n a c` modulo an ideal `J ◁ R`. -/
def monogenicQuotBaseChangeEquiv {R : Type*} [CommRing R] (J : Ideal R)
    (n : ℕ) (a : Fin (n - 1) → R) (c : R) :
    (MonogenicOrder R n a c ⧸
      Ideal.map (algebraMap R (MonogenicOrder R n a c)) J) ≃+*
      MonogenicOrder (R ⧸ J) n
        (fun i => Ideal.Quotient.mk J (a i)) (Ideal.Quotient.mk J c) :=
  adjoinRootQuotMapEquivOfEq J (steinbergCharPoly n a c)
    (steinbergCharPoly n (fun i => Ideal.Quotient.mk J (a i)) (Ideal.Quotient.mk J c))
    (steinbergCharPoly_map (Ideal.Quotient.mk J) n a c)

/-! ### 3. Characteristic-Free DVR Annihilation & Mod-`𝔪_R^k` Periodicity -/

theorem residueCard_one_lt (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite (IsLocalRing.ResidueField R)] :
    1 < residueCard R :=
  Finite.one_lt_card

theorem residueCard_pos (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite (IsLocalRing.ResidueField R)] :
    0 < residueCard R :=
  zero_lt_one.trans (residueCard_one_lt R)

private lemma dvr_submodule_card_ge_residueCard_mul {R M : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    [AddCommGroup M] [Module R M] [Finite M]
    {ϖ : R} (hϖ : Irreducible ϖ) {N : Submodule R M} (hN : N ≠ ⊥) :
    residueCard R * Nat.card (N.map (LinearMap.lsmul R M ϖ)) ≤ Nat.card N := by
  let φϖ : M →ₗ[R] M := LinearMap.lsmul R M ϖ
  let N' : Submodule R M := N.map φϖ
  have hle : N' ≤ N := by
    rintro _ ⟨x, hx, rfl⟩
    exact N.smul_mem ϖ hx
  -- Step 1: `N' ≠ N` (if `ϖ • N = N`, multiplication by `ϖ` is surjective hence injective on finite `N`)
  have hlt : N' < N := by
    refine lt_of_le_of_ne hle ?_
    intro heq
    let mulϖ : N → N := fun x => ⟨ϖ • x.1, N.smul_mem ϖ x.2⟩
    have hsurj : Function.Surjective mulϖ := by
      intro y
      have hy : y.1 ∈ N' := by rw [heq]; exact y.2
      rcases hy with ⟨x, hx, hxy⟩
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    have hinj : Function.Injective mulϖ := Finite.injective_iff_surjective.mpr hsurj
    have hinj_pow : ∀ m : ℕ, Function.Injective (mulϖ^[m]) := fun m => hinj.iterate m
    have hpow_val : ∀ (m : ℕ) (x : N), (mulϖ^[m] x).1 = (ϖ ^ m) • x.1 := by
      intro m
      induction m with
      | zero => intro x; simp
      | succ m ih =>
        intro x
        rw [Function.iterate_succ_apply']
        change ϖ • (mulϖ^[m] x).1 = (ϖ ^ (m + 1)) • x.1
        rw [ih x, smul_smul, pow_succ']
    obtain ⟨x₀, hx₀N, hx₀_ne⟩ : ∃ x₀ ∈ N, x₀ ≠ 0 := by
      by_contra hall
      apply hN
      ext x
      refine ⟨fun hx => by_contra fun hne => hall ⟨x, hx, hne⟩, fun hx => ?_⟩
      rw [Submodule.mem_bot] at hx
      rw [hx]
      exact N.zero_mem
    let x : N := ⟨x₀, hx₀N⟩
    obtain ⟨m₁, m₂, hne, heqm⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun m : ℕ => mulϖ^[m] x)
    have hord : ∃ a b : ℕ, a < b ∧ (ϖ ^ a) • x₀ = (ϖ ^ b) • x₀ := by
      rcases lt_trichotomy m₁ m₂ with h12 | rfl | h21
      · exact ⟨m₁, m₂, h12, by simpa [hpow_val] using congrArg Subtype.val heqm⟩
      · exact (hne rfl).elim
      · exact ⟨m₂, m₁, h21, by simpa [hpow_val] using (congrArg Subtype.val heqm).symm⟩
    rcases hord with ⟨a, b, hab, hab_eq⟩
    have hdiff_pos : 1 ≤ b - a := by omega
    have hϖ_mem : ϖ ∈ IsLocalRing.maximalIdeal R := by
      rw [hϖ.maximalIdeal_eq]
      exact Ideal.subset_span (Set.mem_singleton ϖ)
    have hpow_mem : ϖ ^ (b - a) ∈ IsLocalRing.maximalIdeal R :=
      Ideal.pow_mem_of_mem (IsLocalRing.maximalIdeal R) hϖ_mem (b - a) hdiff_pos
    have hunit : IsUnit (1 - ϖ ^ (b - a)) := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
        simpa using (IsLocalRing.maximalIdeal R).add_mem hmem hpow_mem
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
        ((Ideal.eq_top_iff_one _).mpr h1)
    have hsmul_zero : ((1 - ϖ ^ (b - a)) * ϖ ^ a) • x₀ = 0 := by
      rw [sub_mul, one_mul, sub_smul, ← pow_add, Nat.sub_add_cancel (le_of_lt hab), hab_eq,
        sub_self]
    obtain ⟨u, hu⟩ := hunit
    have hpow_zero : (ϖ ^ a) • x₀ = 0 := by
      calc
        (ϖ ^ a) • x₀ = ((↑u⁻¹ * (1 - ϖ ^ (b - a))) * ϖ ^ a) • x₀ := by
          rw [← hu, Units.inv_mul, one_mul]
        _ = (↑u⁻¹ : R) • (((1 - ϖ ^ (b - a)) * ϖ ^ a) • x₀) := by
          rw [mul_assoc, mul_smul]
        _ = 0 := by rw [hsmul_zero, smul_zero]
    have hiter_eq : mulϖ^[a] x = mulϖ^[a] 0 := by
      apply Subtype.ext
      rw [hpow_val, hpow_val]
      change (ϖ ^ a) • x₀ = (ϖ ^ a) • (0 : M)
      rw [smul_zero, hpow_zero]
    have hx_zero : x = 0 := hinj_pow a hiter_eq
    exact hx₀_ne (congrArg Subtype.val hx_zero)
  -- Step 2: Pick `y ∈ N \ N'` and embed `R ⧸ 𝔪_R` into `N ⧸ K` where `K = N'.comap N.subtype`
  obtain ⟨y, hyN, hy_not⟩ : ∃ y ∈ N, y ∉ N' := Set.exists_of_ssubset hlt
  let K : Submodule R N := N'.comap N.subtype
  have hK_card : Nat.card K = Nat.card N' :=
    Nat.card_congr
      { toFun := fun z => ⟨z.1.1, z.2⟩
        invFun := fun w => ⟨⟨w.1, hle w.2⟩, w.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hlagrange : Nat.card N = Nat.card (N ⧸ K) * Nat.card K :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K.toAddSubgroup
  let ψ_raw : R →+ (N ⧸ K) :=
    { toFun := fun r => Submodule.Quotient.mk ⟨r • y, N.smul_mem r hyN⟩
      map_zero' := by
        refine (Submodule.Quotient.mk_eq_zero K).mpr ?_
        change (0 : R) • y ∈ N'
        rw [zero_smul]
        exact N'.zero_mem
      map_add' := fun r s => by
        rw [← Submodule.Quotient.mk_add]
        congr 1
        apply Subtype.ext
        exact add_smul r s y }
  have hker : ∀ r : R, ψ_raw r = 0 ↔ r ∈ IsLocalRing.maximalIdeal R := by
    intro r
    change (Submodule.Quotient.mk ⟨r • y, N.smul_mem r hyN⟩ : N ⧸ K) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    change r • y ∈ N' ↔ r ∈ IsLocalRing.maximalIdeal R
    constructor
    · intro hmem
      by_contra hr_not
      have hru : IsUnit r := IsLocalRing.notMem_maximalIdeal.mp hr_not
      obtain ⟨u, rfl⟩ := hru
      have hy_in : y ∈ N' := by
        have hsm := N'.smul_mem (↑u⁻¹ : R) hmem
        simpa [smul_smul] using hsm
      exact hy_not hy_in
    · intro hr
      rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hr
      rcases hr with ⟨s, rfl⟩
      refine ⟨s • y, N.smul_mem s hyN, ?_⟩
      change ϖ • (s • y) = (ϖ * s) • y
      rw [smul_smul]
  let ψ : (R ⧸ IsLocalRing.maximalIdeal R) → (N ⧸ K) :=
    QuotientAddGroup.lift (IsLocalRing.maximalIdeal R).toAddSubgroup ψ_raw
      (fun r hr => (hker r).mpr hr)
  have hψ_inj : Function.Injective ψ := by
    intro a b hab
    obtain ⟨ra, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨rb, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.Quotient.eq]
    refine (hker (ra - rb)).mp ?_
    rw [map_sub, sub_eq_zero]
    exact hab
  have : Finite (N ⧸ K) :=
    Finite.of_surjective (Submodule.Quotient.mk (p := K)) (Submodule.Quotient.mk_surjective K)
  have hquot_ge : residueCard R ≤ Nat.card (N ⧸ K) :=
    Nat.card_le_card_of_injective ψ hψ_inj
  rw [hlagrange, ← hK_card]
  exact Nat.mul_le_mul_right _ hquot_ge

/-- Over any DVR `R` with finite residue field of size `q = residueCard R`, any finite `R`-module
`M` of cardinality strictly less than `q ^ (k + 1)` is annihilated by `ϖ ^ k` for every
uniformizer `ϖ` of `R`. -/
theorem dvr_uniformizer_pow_smul_eq_zero_of_card_lt {R M : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    [AddCommGroup M] [Module R M] [Finite M]
    {ϖ : R} (hϖ : Irreducible ϖ) {k : ℕ} (hcard : Nat.card M < (residueCard R) ^ (k + 1)) :
    ∀ x : M, (ϖ ^ k) • x = 0 := by
  let φϖ : M →ₗ[R] M := LinearMap.lsmul R M ϖ
  let Nseq : ℕ → Submodule R M := fun j =>
    (⊤ : Submodule R M).map (LinearMap.lsmul R M (ϖ ^ j))
  have hN_zero : Nseq 0 = ⊤ := by
    ext x
    simp [Nseq]
  have hN_step : ∀ j : ℕ, (Nseq j).map φϖ = Nseq (j + 1) := by
    intro j
    ext y
    simp only [Nseq, Submodule.mem_map, Submodule.mem_top, true_and, φϖ, LinearMap.lsmul_apply]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨x, ?_⟩
      rw [smul_smul, pow_succ']
    · rintro ⟨x, rfl⟩
      refine ⟨(ϖ ^ j) • x, ⟨x, rfl⟩, ?_⟩
      rw [smul_smul, pow_succ']
  have hNk_bot : Nseq k = ⊥ := by
    by_contra hne
    have hall_ne : ∀ j ≤ k, Nseq j ≠ ⊥ := by
      intro j hj hbot
      apply hne
      have hprop : ∀ d : ℕ, Nseq (j + d) = ⊥ := by
        intro d
        induction d with
        | zero => simpa using hbot
        | succ d ih =>
          rw [← add_assoc, ← hN_step (j + d), ih]
          simp
      simpa [Nat.add_sub_of_le hj] using hprop (k - j)
    have hbound : ∀ j ≤ k, (residueCard R) ^ (k + 1 - j) ≤ Nat.card (Nseq j) := by
      intro j hj
      obtain ⟨t, ht⟩ : ∃ t, j + t = k := ⟨k - j, Nat.add_sub_of_le hj⟩
      induction t generalizing j with
      | zero =>
        rw [add_zero] at ht
        subst ht
        rw [show j + 1 - j = 1 from by omega, pow_one]
        have hstep := dvr_submodule_card_ge_residueCard_mul hϖ (hall_ne j le_rfl)
        have hpos : 1 ≤ Nat.card ((Nseq j).map φϖ) :=
          Nat.pos_of_ne_zero (Nat.card_ne_zero.mpr ⟨⟨0, Submodule.zero_mem _⟩, inferInstance⟩)
        exact (le_mul_of_one_le_right (Nat.zero_le _) hpos).trans hstep
      | succ t ih =>
        have hj1 : j + 1 ≤ k := by omega
        have ih_val := ih (j + 1) hj1 (by omega)
        have hstep := dvr_submodule_card_ge_residueCard_mul hϖ (hall_ne j hj)
        rw [hN_step j] at hstep
        have hexp : k + 1 - j = 1 + (k + 1 - (j + 1)) := by omega
        rw [hexp, pow_add, pow_one]
        exact (Nat.mul_le_mul_left (residueCard R) ih_val).trans hstep
    have h0 := hbound 0 (Nat.zero_le k)
    rw [Nat.sub_zero, hN_zero] at h0
    have htop_card : Nat.card (⊤ : Submodule R M) = Nat.card M :=
      Nat.card_congr (Equiv.Set.univ M)
    rw [htop_card] at h0
    omega
  intro x
  have hx_mem : (ϖ ^ k) • x ∈ Nseq k := ⟨x, Submodule.mem_top, rfl⟩
  rw [hNk_bot, Submodule.mem_bot] at hx_mem
  exact hx_mem

/-- Every ideal `I ◁ S` of an `R`-algebra `S` over a DVR `R` whose quotient `S ⧸ I` has
cardinality `q ^ k` (`k ≤ K`) contains `𝔪_R ^ K · S`. -/
theorem dvr_maxIdeal_pow_le_of_quotient_card {R S : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    [CommRing S] [Algebra R S] {I : Ideal S} {k K : ℕ} (hkK : k ≤ K)
    (hcard : Nat.card (S ⧸ I) = (residueCard R) ^ k) :
    Ideal.map (algebraMap R S) ((IsLocalRing.maximalIdeal R) ^ K) ≤ I := by
  have hq1 : 1 < residueCard R := residueCard_one_lt R
  have hq_pos : 0 < (residueCard R) ^ k := pow_pos (zero_lt_one.trans hq1) k
  have hfin : Finite (S ⧸ I) := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hlt : Nat.card (S ⧸ I) < (residueCard R) ^ (k + 1) := by
    rw [hcard]
    exact Nat.pow_lt_pow_right hq1 (Nat.lt_succ_self k)
  have hann := dvr_uniformizer_pow_smul_eq_zero_of_card_lt (R := R) (M := S ⧸ I) hϖ hlt
  have hϖk_mem : algebraMap R S (ϖ ^ k) ∈ I := by
    have h0 := hann (1 : S ⧸ I)
    have hsmul : (ϖ ^ k) • (1 : S ⧸ I) = Ideal.Quotient.mk I (algebraMap R S (ϖ ^ k)) := by
      rw [Algebra.smul_def]
      change Ideal.Quotient.mk I (algebraMap R S (ϖ ^ k)) * 1 = _
      rw [mul_one]
    rw [hsmul] at h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  have hpow_le : (IsLocalRing.maximalIdeal R) ^ K ≤ (IsLocalRing.maximalIdeal R) ^ k :=
    Ideal.pow_le_pow_right hkK
  refine (Ideal.map_mono hpow_le).trans ?_
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_le_iff_mem]
  exact hϖk_mem

/-- Ring-isomorphism invariance of finite-cardinality quotient ideal counts. -/
def idealCardSubtypeEquivOfRingEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (m : ℕ) :
    {I : Ideal A // Nat.card (A ⧸ I) = m} ≃ {J : Ideal B // Nat.card (B ⧸ J) = m} where
  toFun I :=
    ⟨Ideal.map e.toRingHom I.1, by
      have heq : (A ⧸ I.1) ≃+* (B ⧸ Ideal.map e.toRingHom I.1) :=
        Ideal.quotientEquiv I.1 (Ideal.map e.toRingHom I.1) e rfl
      exact (Nat.card_congr heq.toEquiv).symm.trans I.2⟩
  invFun J :=
    ⟨Ideal.map e.symm.toRingHom J.1, by
      have heq : (B ⧸ J.1) ≃+* (A ⧸ Ideal.map e.symm.toRingHom J.1) :=
        Ideal.quotientEquiv J.1 (Ideal.map e.symm.toRingHom J.1) e.symm rfl
      exact (Nat.card_congr heq.toEquiv).symm.trans J.2⟩
  left_inv I := by
    apply Subtype.ext
    dsimp only
    rw [Ideal.map_map]
    have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id A := by
      ext a; exact e.symm_apply_apply a
    rw [hcomp, Ideal.map_id]
  right_inv J := by
    apply Subtype.ext
    dsimp only
    rw [Ideal.map_map]
    have hcomp : e.toRingHom.comp e.symm.toRingHom = RingHom.id B := by
      ext b; exact e.apply_symm_apply b
    rw [hcomp, Ideal.map_id]

/-- Quotient-ring correspondence for ideals of given quotient cardinality containing `J₀`. -/
def idealAboveCardEquivQuotIdeal {S : Type*} [CommRing S] (J₀ : Ideal S) (m : ℕ) :
    {I : Ideal S // J₀ ≤ I ∧ Nat.card (S ⧸ I) = m} ≃
      {Ibar : Ideal (S ⧸ J₀) // Nat.card ((S ⧸ J₀) ⧸ Ibar) = m} where
  toFun I :=
    ⟨Ideal.map (Ideal.Quotient.mk J₀) I.1, by
      have heq := DoubleQuot.quotQuotEquivQuotOfLE I.2.1
      exact (Nat.card_congr heq.toEquiv).trans I.2.2⟩
  invFun Ibar :=
    ⟨Ideal.comap (Ideal.Quotient.mk J₀) Ibar.1,
      ⟨by
        intro x hx
        simp only [Ideal.mem_comap]
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact Ibar.1.zero_mem,
       by
        have hle : J₀ ≤ Ideal.comap (Ideal.Quotient.mk J₀) Ibar.1 := by
          intro x hx
          simp only [Ideal.mem_comap]
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
          exact Ibar.1.zero_mem
        have hmap : Ideal.map (Ideal.Quotient.mk J₀) (Ideal.comap (Ideal.Quotient.mk J₀) Ibar.1) =
            Ibar.1 := Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Ibar.1
        have heq := DoubleQuot.quotQuotEquivQuotOfLE hle
        rw [hmap] at heq
        exact (Nat.card_congr heq.symm.toEquiv).trans Ibar.2⟩⟩
  left_inv I := by
    apply Subtype.ext
    dsimp only
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr I.2.1]
  right_inv Ibar := by
    apply Subtype.ext
    dsimp only
    exact Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Ibar.1

/-- Reduction of `localIdealCount R n a c k` to ideal counting inside the finite base-changed ring
`MonogenicOrder (R ⧸ 𝔪_R ^ K) n (mk ∘ a) (mk c)` for any `K ≥ k`. -/
theorem localIdealCount_eq_mod_pow_ideal_card {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    (n : ℕ) (a : Fin (n - 1) → R) (c : R) {k K : ℕ} (hkK : k ≤ K) :
    localIdealCount R n a c k =
      Nat.card {Ibar : Ideal (MonogenicOrder (R ⧸ (IsLocalRing.maximalIdeal R) ^ K) n
          (fun i => Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ K) (a i))
          (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ K) c)) //
        Nat.card (_ ⧸ Ibar) = (residueCard R) ^ k} := by
  unfold localIdealCount
  let J₀ : Ideal (MonogenicOrder R n a c) :=
    Ideal.map (algebraMap R (MonogenicOrder R n a c)) ((IsLocalRing.maximalIdeal R) ^ K)
  have h1 :
      Nat.card {I : Ideal (MonogenicOrder R n a c) //
        Nat.card (MonogenicOrder R n a c ⧸ I) = (residueCard R) ^ k} =
      Nat.card {I : Ideal (MonogenicOrder R n a c) //
        J₀ ≤ I ∧ Nat.card (MonogenicOrder R n a c ⧸ I) = (residueCard R) ^ k} :=
    Nat.card_congr
      { toFun := fun I => ⟨I.1, ⟨dvr_maxIdeal_pow_le_of_quotient_card hkK I.2, I.2⟩⟩
        invFun := fun I => ⟨I.1, I.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1]
  have h2 := Nat.card_congr (idealAboveCardEquivQuotIdeal J₀ ((residueCard R) ^ k))
  rw [h2]
  exact Nat.card_congr
    (idealCardSubtypeEquivOfRingEquiv
      (monogenicQuotBaseChangeEquiv ((IsLocalRing.maximalIdeal R) ^ K) n a c)
      ((residueCard R) ^ k))

/-- Exact mod-`𝔪_R ^ K` periodicity of `localIdealCount R n a c k` for `k ≤ K`. -/
theorem localIdealCount_congr_mod {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    (n : ℕ) {a₁ a₂ : Fin (n - 1) → R} {c₁ c₂ : R} {k K : ℕ} (hkK : k ≤ K)
    (ha : ∀ i, Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ K) (a₁ i) =
      Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ K) (a₂ i))
    (hc : Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ K) c₁ =
      Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ K) c₂) :
    localIdealCount R n a₁ c₁ k = localIdealCount R n a₂ c₂ k := by
  rw [localIdealCount_eq_mod_pow_ideal_card n a₁ c₁ hkK,
    localIdealCount_eq_mod_pow_ideal_card n a₂ c₂ hkK]
  have ha_eq : (fun i => Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ K) (a₁ i)) =
      (fun i => Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ K) (a₂ i)) :=
    funext ha
  rw [ha_eq, hc]

/-- Exact mod-`𝔪_R ^ k` periodicity of `localReducedIdealCoeff R n a c k` for every `k : ℕ`. -/
theorem localReducedIdealCoeff_congr_mod {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    (n : ℕ) {a₁ a₂ : Fin (n - 1) → R} {c₁ c₂ : R} (k : ℕ)
    (ha : ∀ i, Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ k) (a₁ i) =
      Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ k) (a₂ i))
    (hc : Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ k) c₁ =
      Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ k) c₂) :
    localReducedIdealCoeff R n a₁ c₁ k = localReducedIdealCoeff R n a₂ c₂ k := by
  cases k with
  | zero =>
    simp only [localReducedIdealCoeff]
    rw [localIdealCount_congr_mod n le_rfl ha hc]
  | succ k =>
    simp only [localReducedIdealCoeff]
    rw [localIdealCount_congr_mod n le_rfl ha hc,
      localIdealCount_congr_mod n (Nat.le_succ k) ha hc]

end TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta
