module

public import TruthMines.StrongBsdAndTamagawa.MordellWeilDescentAndTamagawa
public import TruthMines.StrongBsdAndTamagawa.LocalCompletionKummerAndShaFidelity

/-!
# `p`-Primary Strong BSD Equivalence, Split-Conductor Halving Obstruction, and Unconditional `2`-Part Strong BSD Algebra on Non-CM `X₀(24)^{(q)}` Twists

This module establishes three unconditional algebraic pillars for the exact Birch and
Swinnerton-Dyer leading-coefficient formula (`StrongBsdFor W`) and the full-rational-`2`-torsion
non-CM `2`-part Strong BSD problem:

1. **`p`-Primary Tate–Shafarevich Decomposition & All-Places Strong BSD Equivalence
   (`PPrimaryShaAndAllPlacesStrongBsd`)**:
   - Defines `pPrimarySubgroup A p` (`A[p^∞]`) and `ellipticShaPPrimary W p` (`Ш(W/ℚ)[p^∞]`).
   - Proves `ellipticShaPPrimary_eq_bot_and_card_one_of_nsmulTorsion_eq_bot`
     (`Ш(W/ℚ)[p] = 0 ⟹ Ш(W/ℚ)[p^∞] = 0`, yielding `Finite (ellipticShaPPrimary W p)` and
     `Nat.card (ellipticShaPPrimary W p) = 1` unconditionally without pre-assuming
     `Finite (ellipticTateShafarevich W)`).
   - Combines `isOfFinAddOrder_ellipticTateShafarevich` with torsion primary decomposition
     (`torsionPrimaryEquiv`) to prove `finite_sha_and_strongBsdFor_of_all_primes`:
     `StrongBsdAtPrimeFor W q_an p` across all primes `p` (`q_an ∈ ℚ_{>0}`) automatically deduces
     `Finite (ellipticTateShafarevich W)` and `StrongBsdFor W`.

2. **Universal Split-Conductor Halving Obstruction on Full-Rational-`2`-Torsion Curves
   (`SplitConductorHalvingObstruction`)**:
   - On any primitive integer cubic `y² = (x - e₁)(x - e₂)(x - e₃)` with
     `Int.gcd (e₂ - e₁) (e₃ - e₂) = 1`, proves that at every good prime `q` with `q % 4 = 1`
     splitting all odd prime factors of `(e₂ - e₁)(e₃ - e₂)(e₃ - e₁)`, the unique opposite-parity
     root `e_{i₀}` halves in `E(𝔽_q)`, generating `ℤ/4ℤ × ℤ/2ℤ` and forcing `8 ∣ Nat.card E(𝔽_q)`.

3. **Unconditional `2`-Selmer, Rank-`0`, Torsion, and Local/Global Tamagawa Engine on the Infinite
   Non-CM Full-Rational-`2`-Torsion Twist Family `X₀(24)^{(q)}` (`q` prime, `q % 24 = 5`)**:
   - Defines `x024AlgCurve := cubicTwoTorsionCurve (-2) 1 2` and
     `x024AlgTwist q := cubicTwoTorsionCurve (-2*q) q (2*q)` (`j = 35152 / 9 ∉ ℤ`).
   - Proves for every prime `q` with `q % 24 = 5`:
     `IsGlobalMinimalModel (x024AlgTwist q)`, `#Sel₂(x024AlgTwist q) = 4`,
     `ellipticShaPPrimary (x024AlgTwist q) 2 = ⊥`, `torsionCard (x024AlgTwist q) = 4`,
     `localTamagawaNumber (x024AlgTwist q) 2 = 2`, `localTamagawaNumber (x024AlgTwist q) 3 = 2`,
     `localTamagawaNumber (x024AlgTwist q) q = 4`, `globalTamagawaProduct (x024AlgTwist q) = 16`,
     and `StrongBsdAtPrimeFor (x024AlgTwist q) q_an 2 ↔ padicValRat 2 q_an = 0`.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical BigOperators Pointwise Topology
open TruthMines.MultiplicativeBsdRegulator
open TruthMines.UniversalBsdRegulatorAndPeriods

namespace TruthMines.StrongBsdAndTamagawa

/-! ## Section 1: `p`-Primary Tate–Shafarevich Subgroup and All-Places `StrongBsdFor` Equivalence -/

section PPrimaryShaAndAllPlacesStrongBsd

/-- The `p`-primary torsion subgroup `A[p^∞] = {a ∈ A | ∃ k : ℕ, (p ^ k) • a = 0}` of an additive
commutative group `A`. -/
def pPrimarySubgroup (A : Type*) [AddCommGroup A] (p : ℕ) : AddSubgroup A where
  carrier := {a : A | ∃ k : ℕ, (p ^ k) • a = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨kx, hkx⟩ ⟨ky, hky⟩
    refine ⟨kx + ky, ?_⟩
    have hx0 : (p ^ (kx + ky)) • x = 0 := by
      rw [pow_add, mul_comm (p ^ kx), mul_nsmul', hkx, nsmul_zero]
    have hy0 : (p ^ (kx + ky)) • y = 0 := by
      rw [pow_add, mul_nsmul', hky, nsmul_zero]
    rw [nsmul_add, hx0, hy0, add_zero]
  neg_mem' := by
    rintro x ⟨kx, hkx⟩
    exact ⟨kx, by rw [smul_neg, hkx, neg_zero]⟩

@[simp]
theorem mem_pPrimarySubgroup_iff {A : Type*} [AddCommGroup A] {p : ℕ} (a : A) :
    a ∈ pPrimarySubgroup A p ↔ ∃ k : ℕ, (p ^ k) • a = 0 :=
  Iff.rfl

/-- If `A[p] = ⊥`, then the entire `p`-primary subgroup `A[p^∞]` is `⊥` (with zero global finiteness
assumption on `A`). -/
theorem pPrimarySubgroup_eq_bot_of_nsmulTorsion_eq_bot {A : Type*} [AddCommGroup A] {p : ℕ}
    (hbot : nsmulTorsionSubgroup A p = ⊥) :
    pPrimarySubgroup A p = ⊥ := by
  have hind : ∀ (k : ℕ) (a : A), (p ^ k) • a = 0 → a = 0 := by
    intro k
    induction k with
    | zero =>
      intro a ha
      simpa using ha
    | succ k ih =>
      intro a ha
      rw [pow_succ', mul_nsmul'] at ha
      have hmem : (p ^ k) • a ∈ nsmulTorsionSubgroup A p := ha
      rw [hbot, AddSubgroup.mem_bot] at hmem
      exact ih a hmem
  rw [eq_bot_iff]
  intro a ha
  rcases ha with ⟨k, hk⟩
  rw [AddSubgroup.mem_bot]
  exact hind k a hk

/-- Whenever `H := pPrimarySubgroup A p` is finite and `p` is prime, `Nat.card H` is a pure power
of `p`: `Nat.card H = p ^ padicValNat p (Nat.card H)`. -/
theorem card_pPrimarySubgroup_eq_pow_padicValNat {A : Type*} [AddCommGroup A]
    (p : ℕ) [Fact p.Prime] [Finite (pPrimarySubgroup A p)] :
    Nat.card (pPrimarySubgroup A p) =
      p ^ padicValNat p (Nat.card (pPrimarySubgroup A p)) := by
  let H := pPrimarySubgroup A p
  let _ : Fintype H := Fintype.ofFinite H
  let f_exp : H → ℕ := fun x ↦ Classical.choose x.2
  let K : ℕ := ∑ x : H, f_exp x
  have htop : nsmulTorsionSubgroup H (p ^ K) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hkx : (p ^ f_exp x) • x.1 = 0 := Classical.choose_spec x.2
    have hle : f_exp x ≤ K :=
      Finset.single_le_sum (f := f_exp) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
    obtain ⟨d, hd⟩ := Nat.pow_dvd_pow p hle
    apply Subtype.ext
    change (p ^ K) • x.1 = 0
    rw [hd, mul_comm, mul_nsmul', hkx, nsmul_zero]
  let e : H ≃ nsmulTorsionSubgroup H (p ^ K) :=
    { toFun := fun x ↦ ⟨x, htop.symm ▸ AddSubgroup.mem_top x⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hcard_eq : Nat.card H = Nat.card (nsmulTorsionSubgroup H (p ^ K)) := Nat.card_congr e
  calc Nat.card H
      = Nat.card (nsmulTorsionSubgroup H (p ^ K)) := hcard_eq
    _ = p ^ padicValNat p (Nat.card (nsmulTorsionSubgroup H (p ^ K))) :=
        card_nsmulTorsionSubgroup_eq_pow_padicValNat_self (A := H) p K
    _ = p ^ padicValNat p (Nat.card H) := by rw [← hcard_eq]

/-- A finite `p`-primary subgroup `pPrimarySubgroup A p` with `padicValNat p (Nat.card _) = 0`
is trivial (`= ⊥`). -/
theorem pPrimarySubgroup_eq_bot_of_padicValNat_card_eq_zero {A : Type*} [AddCommGroup A]
    (p : ℕ) [Fact p.Prime] [Finite (pPrimarySubgroup A p)]
    (hval : padicValNat p (Nat.card (pPrimarySubgroup A p)) = 0) :
    pPrimarySubgroup A p = ⊥ := by
  have hcard1 : Nat.card (pPrimarySubgroup A p) = 1 := by
    rw [card_pPrimarySubgroup_eq_pow_padicValNat (A := A) p, hval, pow_zero]
  have : Subsingleton (pPrimarySubgroup A p) :=
    (Finite.card_le_one_iff_subsingleton).mp (by omega)
  rw [eq_bot_iff]
  intro a ha
  have h0 : (⟨a, ha⟩ : pPrimarySubgroup A p) = 0 := Subsingleton.elim _ _
  rw [AddSubgroup.mem_bot]
  exact congrArg Subtype.val h0

/-- Primary decomposition isomorphism `(∀ p : S, pPrimarySubgroup A p.1.1) ≃+ A` for any torsion
additive commutative group `A` (`∀ a : A, IsOfFinAddOrder a`) whose `p`-primary components vanish
outside a finite set of primes `S : Finset Nat.Primes`. -/
def torsionPrimaryEquiv {A : Type*} [AddCommGroup A]
    (htors : ∀ a : A, IsOfFinAddOrder a)
    (S : Finset Nat.Primes)
    (hS : ∀ p : Nat.Primes, p ∉ S → pPrimarySubgroup A p.1 = ⊥) :
    (∀ p : S, pPrimarySubgroup A p.1.1) ≃+ A := by
  classical
  let Φ : (∀ p : S, pPrimarySubgroup A p.1.1) →+ A :=
    { toFun := fun f ↦ ∑ p : S, (f p).1
      map_zero' := by simp
      map_add' := fun f g ↦ by
        change (∑ p : S, (f p + g p).1) = (∑ p : S, (f p).1) + (∑ p : S, (g p).1)
        simp [Finset.sum_add_distrib] }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    funext p₀
    obtain ⟨k₀, hk₀⟩ := (f p₀).2
    let k_of : S → ℕ := fun p ↦ Classical.choose (f p).2
    have hk_spec : ∀ p : S, (p.1.1 ^ k_of p) • (f p).1 = 0 :=
      fun p ↦ Classical.choose_spec (f p).2
    let M : ℕ := ∏ p ∈ Finset.univ.erase p₀, p.1.1 ^ k_of p
    have hM_other : ∀ p ∈ Finset.univ.erase p₀, M • (f p).1 = 0 := by
      intro p hp
      have hdvd : p.1.1 ^ k_of p ∣ M := Finset.dvd_prod_of_mem _ hp
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, mul_comm, mul_nsmul', hk_spec p, nsmul_zero]
    have hM_sum : M • (∑ p : S, (f p).1) = M • (f p₀).1 := by
      rw [Finset.smul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ p₀),
        Finset.sum_eq_zero hM_other, add_zero]
    have hM_p₀ : M • (f p₀).1 = 0 := by
      have h0 : M • Φ f = 0 := by rw [hf, nsmul_zero]
      exact hM_sum.symm.trans h0
    let Q₀ : ℕ := p₀.1.1 ^ k₀
    have hQ₀ : Q₀ • (f p₀).1 = 0 := hk₀
    have hcop : Nat.Coprime M Q₀ := by
      refine Nat.Coprime.prod_left fun p hp ↦ ?_
      have hne : p ≠ p₀ := Finset.ne_of_mem_erase hp
      have hprime_ne : p.1.1 ≠ p₀.1.1 := fun heq ↦ hne (Subtype.ext (Subtype.ext heq))
      exact ((p.1.2.coprime_iff_not_dvd.mpr fun hdvd ↦
        hprime_ne ((p₀.1.2.eq_one_or_self_of_dvd p.1.1 hdvd).resolve_left p.1.2.ne_one)).pow
        (k_of p) k₀)
    have hbez : (1 : ℤ) = (M : ℤ) * M.gcdA Q₀ + (Q₀ : ℤ) * M.gcdB Q₀ := by
      have hg := Nat.gcd_eq_gcd_ab M Q₀
      rwa [hcop.gcd_eq_one, Nat.cast_one] at hg
    apply Subtype.ext
    change (f p₀).1 = 0
    calc (f p₀).1
        = (1 : ℤ) • (f p₀).1 := (one_zsmul _).symm
      _ = ((M : ℤ) * M.gcdA Q₀ + (Q₀ : ℤ) * M.gcdB Q₀) • (f p₀).1 := by rw [← hbez]
      _ = M.gcdA Q₀ • ((M : ℤ) • (f p₀).1) + M.gcdB Q₀ • ((Q₀ : ℤ) • (f p₀).1) := by
            rw [add_zsmul, mul_comm (M : ℤ), mul_zsmul, mul_comm (Q₀ : ℤ), mul_zsmul]
      _ = 0 := by
            rw [natCast_zsmul, hM_p₀, zsmul_zero, natCast_zsmul, hQ₀, zsmul_zero, add_zero]
  have hmem_range_single : ∀ (p : Nat.Primes) (a : A),
      a ∈ pPrimarySubgroup A p.1 → a ∈ Φ.range := by
    intro p a ha
    by_cases hpS : p ∈ S
    · refine ⟨fun q ↦ if hq : q.1 = p then ⟨a, hq ▸ ha⟩ else 0, ?_⟩
      change (∑ q : S, (if hq : q.1 = p then (⟨a, hq ▸ ha⟩ : pPrimarySubgroup A q.1.1) else 0).1) = a
      rw [Finset.sum_eq_single (⟨p, hpS⟩ : S)]
      · simp
      · intro q _ hq_ne
        have hq_val_ne : q.1 ≠ p := fun hval ↦ hq_ne (Subtype.ext hval)
        simp [hq_val_ne]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    · rw [hS p hpS, AddSubgroup.mem_bot] at ha
      rw [ha]
      exact Φ.range.zero_mem
  have hsurj_of_ord : ∀ (n : ℕ), 0 < n → ∀ a : A, n • a = 0 → a ∈ Φ.range := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn_pos a hna
      by_cases hn1 : n = 1
      · subst hn1
        rw [one_nsmul] at hna
        rw [hna]
        exact Φ.range.zero_mem
      · let p : ℕ := n.minFac
        have hp : p.Prime := Nat.minFac_prime hn1
        have hp_dvd : p ∣ n := Nat.minFac_dvd n
        let k : ℕ := padicValNat p n
        have hk_pos : 0 < k := by
          have _ : Fact p.Prime := ⟨hp⟩
          exact one_le_padicValNat_of_dvd hn_pos.ne' hp_dvd
        have hpk_dvd : p ^ k ∣ n := pow_padicValNat_dvd
        obtain ⟨m, hm_eq⟩ := hpk_dvd
        have hm_pos : 0 < m := by
          by_contra hm0
          have hm_z : m = 0 := by omega
          rw [hm_z, mul_zero] at hm_eq
          omega
        have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk_pos.ne'
        have hm_lt : m < n := by
          rw [hm_eq]
          exact lt_mul_of_one_lt_left hm_pos hpk_gt1
        have hnot_dvd_m : ¬ (p ∣ m) := by
          intro hdvd
          obtain ⟨m', rfl⟩ := hdvd
          have hpk1 : p ^ (k + 1) ∣ n := ⟨m', by rw [hm_eq, pow_succ]; ring⟩
          have _ : Fact p.Prime := ⟨hp⟩
          have hle : k + 1 ≤ padicValNat p n :=
            (padicValNat_dvd_iff_le hn_pos.ne').mp hpk1
          dsimp [k] at hle
          omega
        let pk : ℕ := p ^ k
        have hpk_def : pk = p ^ k := rfl
        have hcop : Nat.Coprime pk m :=
          (hp.coprime_iff_not_dvd.mpr hnot_dvd_m).pow_left k
        have hbez : (1 : ℤ) = (pk : ℤ) * pk.gcdA m + (m : ℤ) * pk.gcdB m := by
          have hg := Nat.gcd_eq_gcd_ab pk m
          rwa [hcop.gcd_eq_one, Nat.cast_one] at hg
        let a₁ : A := pk.gcdA m • (pk • a)
        let a₂ : A := pk.gcdB m • (m • a)
        have ha_split : a = a₁ + a₂ := by
          calc a
              = (1 : ℤ) • a := (one_zsmul a).symm
            _ = ((pk : ℤ) * pk.gcdA m + (m : ℤ) * pk.gcdB m) • a := by
                rw [← hbez]
            _ = a₁ + a₂ := by
                dsimp [a₁, a₂]
                rw [add_zsmul, mul_comm (pk : ℤ), mul_zsmul, natCast_zsmul,
                  mul_comm (m : ℤ), mul_zsmul, natCast_zsmul]
        have ha₁_ord : m • a₁ = 0 := by
          dsimp [a₁]
          have hmpk : m * pk = n := by rw [hpk_def, mul_comm, ← hm_eq]
          rw [← natCast_zsmul, zsmul_comm, natCast_zsmul, ← mul_nsmul', hmpk, hna, zsmul_zero]
        have ha₂_mem : a₂ ∈ pPrimarySubgroup A p := by
          refine ⟨k, ?_⟩
          dsimp [a₂]
          have hpkm : p ^ k * m = n := hm_eq.symm
          rw [← natCast_zsmul, zsmul_comm, natCast_zsmul, ← mul_nsmul', hpkm, hna, zsmul_zero]
        rw [ha_split]
        exact Φ.range.add_mem (ih m hm_lt hm_pos a₁ ha₁_ord)
          (hmem_range_single ⟨p, hp⟩ a₂ ha₂_mem)
  have hsurj : Function.Surjective Φ := by
    intro a
    obtain ⟨n, hn_pos, hna⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (htors a)
    exact hsurj_of_ord n hn_pos a hna
  exact AddEquiv.ofBijective Φ ⟨hinj, hsurj⟩

/-- The `p`-primary Tate–Shafarevich subgroup `Ш(W/ℚ)[p^∞]`. -/
def ellipticShaPPrimary (W : WeierstrassCurve ℚ) (p : ℕ) :
    AddSubgroup (ellipticTateShafarevich W) :=
  pPrimarySubgroup (ellipticTateShafarevich W) p

/-- Whenever `Ш(W/ℚ)[p] = ⊥` (e.g. from `p`-Selmer saturation), the entire `p`-primary subgroup
`Ш(W/ℚ)[p^∞]` is unconditionally trivial (`Finite` with `Nat.card = 1`), without pre-assuming
`Finite (ellipticTateShafarevich W)`. -/
theorem ellipticShaPPrimary_eq_bot_and_card_one_of_nsmulTorsion_eq_bot
    (W : WeierstrassCurve ℚ) (p : ℕ)
    (hbot : nsmulTorsionSubgroup (ellipticTateShafarevich W) p = ⊥) :
    ellipticShaPPrimary W p = ⊥ ∧
      Finite (ellipticShaPPrimary W p) ∧
      Nat.card (ellipticShaPPrimary W p) = 1 := by
  have hp_bot : ellipticShaPPrimary W p = ⊥ :=
    pPrimarySubgroup_eq_bot_of_nsmulTorsion_eq_bot hbot
  have : Subsingleton (ellipticShaPPrimary W p) := by
    refine ⟨fun x y ↦ Subtype.ext ?_⟩
    have hx0 : x.1 = 0 := AddSubgroup.mem_bot.mp (hp_bot ▸ x.2)
    have hy0 : y.1 = 0 := AddSubgroup.mem_bot.mp (hp_bot ▸ y.2)
    rw [hx0, hy0]
  have hfin : Finite (ellipticShaPPrimary W p) := Finite.of_subsingleton
  have hcard : Nat.card (ellipticShaPPrimary W p) = 1 := Nat.card_unique
  exact ⟨hp_bot, hfin, hcard⟩

/-- Whenever `Finite (ellipticTateShafarevich W)`, `padicValNat p (shaCard W)` equals
`padicValNat p (Nat.card (ellipticShaPPrimary W p))` and
`Nat.card (ellipticShaPPrimary W p) = p ^ padicValNat p (shaCard W)`. -/
theorem card_ellipticShaPPrimary_eq_pow_padicValNat_shaCard
    (W : WeierstrassCurve ℚ) [Finite (ellipticTateShafarevich W)]
    (p : ℕ) [Fact p.Prime] :
    Nat.card (ellipticShaPPrimary W p) = p ^ padicValNat p (shaCard W) ∧
      padicValNat p (Nat.card (ellipticShaPPrimary W p)) = padicValNat p (shaCard W) := by
  let H := ellipticShaPPrimary W p
  let _ : Fintype H := Fintype.ofFinite H
  let f_exp : H → ℕ := fun x ↦ Classical.choose x.2
  let k : ℕ := max (padicValNat p (shaCard W)) (∑ x : H, f_exp x)
  have hk_sha : padicValNat p (Nat.card (ellipticTateShafarevich W)) ≤ k := le_max_left _ _
  have hsub_eq :
      ellipticShaPPrimary W p = nsmulTorsionSubgroup (ellipticTateShafarevich W) (p ^ k) := by
    ext x
    constructor
    · intro hx
      have hkx : (p ^ f_exp ⟨x, hx⟩) • x = 0 := Classical.choose_spec hx
      have hle : f_exp ⟨x, hx⟩ ≤ k :=
        (Finset.single_le_sum (f := f_exp) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ (⟨x, hx⟩ : H))).trans (le_max_right _ _)
      obtain ⟨d, hd⟩ := Nat.pow_dvd_pow p hle
      change (p ^ k) • x = 0
      rw [hd, mul_comm, mul_nsmul', hkx, nsmul_zero]
    · intro hx
      exact ⟨k, hx⟩
  have hcard_eq :
      Nat.card (ellipticShaPPrimary W p) =
        Nat.card (nsmulTorsionSubgroup (ellipticTateShafarevich W) (p ^ k)) := by
    rw [hsub_eq]
  obtain ⟨hc1, hc2⟩ :=
    card_nsmulTorsionSubgroup_eq_pow_padicValNat (A := ellipticTateShafarevich W) p hk_sha
  rw [hcard_eq]
  exact ⟨hc1, hc2⟩

/-- The **`p`-part of the Strong Birch and Swinnerton-Dyer Conjecture** (`BSD(W/ℚ, p)`,
following Banwait–Huang `arXiv:2601.16044v3` Definition 2.3) for an elliptic curve `W / ℚ` with
rational analytic leading-coefficient ratio `q_an ∈ ℚ_{>0}`:
1. the `p`-primary Tate–Shafarevich subgroup `Ш(W/ℚ)[p^∞]` is finite; and
2. `v_p(q_an) = v_p(#Ш(W/ℚ)[p^∞]) + v_p(∏_ℓ c_ℓ(W/ℚ)) - 2 · v_p(#W(ℚ)_tors)`.
Crucially, `StrongBsdAtPrimeFor` does **not** pre-assume global finiteness of `Ш(W/ℚ)`. -/
def StrongBsdAtPrimeFor (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (q_an : ℚ) (p : ℕ) [Fact p.Prime] : Prop :=
  Finite (ellipticShaPPrimary W p) ∧
    padicValRat p q_an =
      (padicValNat p (Nat.card (ellipticShaPPrimary W p)) : ℤ) +
        (padicValNat p (globalTamagawaProduct W) : ℤ) -
        2 * (padicValNat p (torsionCard W) : ℤ)

/-- **All-Places Primary Synthesis (`∀ p, BSD(W/ℚ, p) ⟹ #Ш(W/ℚ) < ∞ ∧ StrongBsdFor W`,
Proposition 2.4 of Banwait–Huang `arXiv:2601.16044v3`)**:
Because `isOfFinAddOrder_ellipticTateShafarevich` establishes unconditionally that every element of
`Ш(W/ℚ)` is torsion, knowing `StrongBsdAtPrimeFor W q_an p` for every prime `p` (`q_an ∈ ℚ_{>0}`)
automatically implies `Finite (ellipticTateShafarevich W)` and `StrongBsdFor W`, without
pre-assuming `#Ш(W/ℚ) < ∞`. -/
theorem finite_sha_and_strongBsdFor_of_all_primes (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {W_min : WeierstrassCurve ℚ} [hW_min_ell : W_min.IsElliptic]
    (hmin : IsGlobalMinimalModelFor W W_min)
    {r : ℕ} {P : Fin r → W.toAffine.Point} (hP : IsMordellWeilBasisModTorsion W P)
    {L_an : ℂ → ℂ} (hL : HasEntireHasseWeilL W L_an)
    (hord : analyticOrderAt L_an 1 = (r : ENat))
    {q_an : ℚ} (hq_pos : 0 < q_an)
    (htend : Tendsto (fun s : ℂ ↦ L_an s / (s - 1) ^ r) (𝓝[≠] (1 : ℂ))
      (𝓝 (((realPeriod W_min * bsdRegulator W P * (q_an : ℝ)) : ℝ) : ℂ)))
    (hall : ∀ (p : ℕ) [Fact p.Prime], StrongBsdAtPrimeFor W q_an p) :
    Finite (ellipticTateShafarevich W) ∧ StrongBsdFor W := by
  classical
  have hnum_ne : q_an.num.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq_pos.ne')
  have hden_ne : q_an.den ≠ 0 := q_an.den_nz
  have htam_ne : globalTamagawaProduct W ≠ 0 := (globalTamagawaProduct_pos W).ne'
  have htors_ne : torsionCard W ≠ 0 := (torsionCard_pos W).ne'
  let S_nat : Finset ℕ :=
    q_an.num.natAbs.primeFactors ∪ q_an.den.primeFactors ∪
      (globalTamagawaProduct W).primeFactors ∪ (torsionCard W).primeFactors
  let S : Finset Nat.Primes := S_nat.subtype Nat.Prime
  have houtside : ∀ p : Nat.Primes, p ∉ S → ellipticShaPPrimary W p.1 = ⊥ := by
    intro p hpS
    let _ : Fact p.1.Prime := ⟨p.2⟩
    have hp_not_nat : p.1 ∉ S_nat := fun hmem ↦ hpS (Finset.mem_subtype.mpr hmem)
    simp only [S_nat, Finset.mem_union, Nat.mem_primeFactors, not_or, not_and] at hp_not_nat
    obtain ⟨⟨⟨hnd_num, hnd_den⟩, hnd_tam⟩, hnd_tors⟩ := hp_not_nat
    have hnot_num : ¬ (p.1 ∣ q_an.num.natAbs) := fun hd ↦ hnd_num p.2 hd hnum_ne
    have hnot_den : ¬ (p.1 ∣ q_an.den) := fun hd ↦ hnd_den p.2 hd hden_ne
    have hnot_tam : ¬ (p.1 ∣ globalTamagawaProduct W) := fun hd ↦ hnd_tam p.2 hd htam_ne
    have hnot_tors : ¬ (p.1 ∣ torsionCard W) := fun hd ↦ hnd_tors p.2 hd htors_ne
    have hv_q : padicValRat p.1 q_an = 0 := by
      rw [← Rat.num_div_den q_an]
      have hnum_q_ne : ((q_an.num : ℚ)) ≠ 0 :=
        Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hq_pos.ne')
      have hden_q_ne : ((q_an.den : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr hden_ne
      rw [padicValRat.div hnum_q_ne hden_q_ne, padicValRat.of_int, padicValRat.of_nat,
        padicValInt, padicValNat.eq_zero_of_not_dvd hnot_num,
        padicValNat.eq_zero_of_not_dvd hnot_den]
      simp
    have hv_tam : padicValNat p.1 (globalTamagawaProduct W) = 0 :=
      padicValNat.eq_zero_of_not_dvd hnot_tam
    have hv_tors : padicValNat p.1 (torsionCard W) = 0 :=
      padicValNat.eq_zero_of_not_dvd hnot_tors
    obtain ⟨hfin_p, hbsd_p⟩ := hall p.1
    have : Finite (pPrimarySubgroup (ellipticTateShafarevich W) p.1) := hfin_p
    rw [hv_q, hv_tam, hv_tors] at hbsd_p
    have hv_sha0 : padicValNat p.1 (Nat.card (ellipticShaPPrimary W p.1)) = 0 := by omega
    exact pPrimarySubgroup_eq_bot_of_padicValNat_card_eq_zero
      (A := ellipticTateShafarevich W) p.1 hv_sha0
  let e_sha := torsionPrimaryEquiv (isOfFinAddOrder_ellipticTateShafarevich W) S houtside
  have hfin_comp : ∀ p : S, Finite (pPrimarySubgroup (ellipticTateShafarevich W) p.1.1) := by
    intro p
    let _ : Fact p.1.1.Prime := ⟨p.1.2⟩
    exact (hall p.1.1).1
  have : Finite (∀ p : S, pPrimarySubgroup (ellipticTateShafarevich W) p.1.1) := Pi.finite
  have hsha_fin : Finite (ellipticTateShafarevich W) :=
    Finite.of_equiv _ e_sha.toEquiv
  refine ⟨hsha_fin, strongBsdFor_of_analytic_and_padicValRat W hmin hP hL hord hq_pos htend ?_⟩
  intro p hp_inst
  rw [(hall p).2, (card_ellipticShaPPrimary_eq_pow_padicValNat_shaCard W p).2,
    padicValRat_bsdArithmeticFactor W p]

/-- Converse direction of Proposition 2.4 (`Finite (ellipticTateShafarevich W)` implies
`StrongBsdAtPrimeFor W (bsdArithmeticFactor W) p` at every prime `p`). -/
theorem strongBsdAtPrimeFor_of_finite_sha (W : WeierstrassCurve ℚ) [W.IsElliptic]
    [Finite (ellipticTateShafarevich W)] (p : ℕ) [Fact p.Prime] :
    StrongBsdAtPrimeFor W (bsdArithmeticFactor W) p := by
  refine ⟨Subtype.finite, ?_⟩
  rw [padicValRat_bsdArithmeticFactor W p,
    (card_ellipticShaPPrimary_eq_pow_padicValNat_shaCard W p).2]

end PPrimaryShaAndAllPlacesStrongBsd

/-! ## Section 2: Universal Split-Conductor Halving Obstruction on Full-Rational-`2`-Torsion Curves -/

section SplitConductorHalvingObstruction

/-- Split-cubic Weierstrass model `y² = (x - a₁)(x - a₂)(x - a₃)` over an arbitrary commutative ring
`R`, matching `cubicTwoTorsionCurve` over `ℚ` and specializing directly to `ZMod q` via
`WeierstrassCurve.baseChange`. -/
def cubicCurveOver {R : Type*} [CommRing R] (a₁ a₂ a₃ : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := -(a₁ + a₂ + a₃)
  a₃ := 0
  a₄ := a₁ * a₂ + a₂ * a₃ + a₃ * a₁
  a₆ := -(a₁ * a₂ * a₃)

/-- `cubicCurveOver` over `ℚ` agrees judgmentally with `cubicTwoTorsionCurve`. -/
theorem cubicCurveOver_rat_eq (e₁ e₂ e₃ : ℚ) :
    cubicCurveOver e₁ e₂ e₃ = cubicTwoTorsionCurve e₁ e₂ e₃ :=
  rfl

/-- Base-changing `cubicCurveOver e₁ e₂ e₃` along `algebraMap R S` maps the roots by
`algebraMap R S`. -/
theorem cubicCurveOver_baseChange {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (e₁ e₂ e₃ : R) :
    (cubicCurveOver e₁ e₂ e₃).baseChange S =
      cubicCurveOver (algebraMap R S e₁) (algebraMap R S e₂) (algebraMap R S e₃) := by
  ext <;> simp [cubicCurveOver, WeierstrassCurve.baseChange, WeierstrassCurve.map]

/-- Permuting the three roots `(a₁, a₂, a₃)` leaves `cubicCurveOver` unchanged. -/
theorem cubicCurveOver_perm_12 {R : Type*} [CommRing R] (a₁ a₂ a₃ : R) :
    cubicCurveOver a₂ a₁ a₃ = cubicCurveOver a₁ a₂ a₃ := by
  ext <;> simp [cubicCurveOver] <;> ring

theorem cubicCurveOver_perm_13 {R : Type*} [CommRing R] (a₁ a₂ a₃ : R) :
    cubicCurveOver a₃ a₁ a₂ = cubicCurveOver a₁ a₂ a₃ := by
  ext <;> simp [cubicCurveOver] <;> ring

/-- Affine equation of `cubicCurveOver a₁ a₂ a₃` in factored form. -/
theorem cubicCurveOver_equation_iff {F : Type*} [Field F] (a₁ a₂ a₃ x y : F) :
    (cubicCurveOver a₁ a₂ a₃).toAffine.Equation x y ↔
      y ^ 2 = (x - a₁) * (x - a₂) * (x - a₃) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [cubicCurveOver]
  constructor <;> intro h <;> linear_combination h

/-- Over any field `F` with `(2 : F) ≠ 0` and pairwise distinct roots `a₁, a₂, a₃`, if both
`a₁ - a₂` and `a₁ - a₃` are squares in `F`, then `(a₁, 0)` halves in `(cubicCurveOver a₁ a₂ a₃)(F)`,
generating an explicit subgroup isomorphic to `ZMod 4 × ZMod 2` and forcing
`8 ∣ Nat.card (cubicCurveOver a₁ a₂ a₃).toAffine.Point`. -/
theorem eight_dvd_card_cubicCurveOver_of_isSquare_sub {F : Type*} [Field F] [DecidableEq F]
    {a₁ a₂ a₃ : F} (h2F : (2 : F) ≠ 0)
    (h₁₂ : a₁ ≠ a₂) (h₂₃ : a₂ ≠ a₃) (h₃₁ : a₃ ≠ a₁)
    (hsq₂ : IsSquare (a₁ - a₂)) (hsq₃ : IsSquare (a₁ - a₃))
    [Finite (cubicCurveOver a₁ a₂ a₃).toAffine.Point] :
    8 ∣ Nat.card (cubicCurveOver a₁ a₂ a₃).toAffine.Point := by
  let W := cubicCurveOver a₁ a₂ a₃
  obtain ⟨u, hu_r⟩ := hsq₂
  obtain ⟨v₀, hv₀_r⟩ := hsq₃
  have hu : u ^ 2 = a₁ - a₂ := by rw [sq, ← hu_r]
  have hv₀ : v₀ ^ 2 = a₁ - a₃ := by rw [sq, ← hv₀_r]
  have hu_ne : u ≠ 0 := by
    intro h0; apply h₁₂; apply sub_eq_zero.mp; rw [← hu, h0]; ring
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0; apply h₃₁.symm; apply sub_eq_zero.mp; rw [← hv₀, h0]; ring
  have hex_v : ∃ v : F, v ^ 2 = a₁ - a₃ ∧ v ≠ 0 ∧ u + v ≠ 0 := by
    by_cases huv : u + v₀ ≠ 0
    · exact ⟨v₀, hv₀, hv₀_ne, huv⟩
    · push Not at huv
      refine ⟨-v₀, by rw [neg_sq, hv₀], neg_ne_zero.mpr hv₀_ne, ?_⟩
      have hv_eq : v₀ = -u := eq_neg_of_add_eq_zero_right huv
      rw [hv_eq, neg_neg, ← two_mul]
      exact mul_ne_zero h2F hu_ne
  obtain ⟨v, hv, hv_ne, huv_ne⟩ := hex_v
  have ha₂ : a₂ = a₁ - u ^ 2 := by linear_combination hu
  have ha₃ : a₃ = a₁ - v ^ 2 := by linear_combination hv
  let xH : F := a₁ + u * v
  let yH : F := u * v * (u + v)
  have hyH_ne : yH ≠ 0 := mul_ne_zero (mul_ne_zero hu_ne hv_ne) huv_ne
  have hnegY : ∀ x y : F, W.toAffine.negY x y = -y := by
    intro x y; unfold WeierstrassCurve.Affine.negY; simp [W, cubicCurveOver]
  have hyH_ne_negY : yH ≠ W.toAffine.negY xH yH := by
    rw [hnegY]
    intro heq
    have h20 : (2 : F) * yH = 0 := by linear_combination heq
    exact mul_ne_zero h2F hyH_ne h20
  have hH_ns : W.toAffine.Nonsingular xH yH := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, cubicCurveOver_equation_iff]
    refine ⟨?_, Or.inr hyH_ne_negY⟩
    dsimp [xH, yH]; rw [ha₂, ha₃]; ring
  have hT₁_ns : W.toAffine.Nonsingular a₁ 0 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, cubicCurveOver_equation_iff]
    refine ⟨by ring, Or.inl ?_⟩
    simp only [W, cubicCurveOver, mul_zero]
    have hpoly : 3 * a₁ ^ 2 + 2 * -(a₁ + a₂ + a₃) * a₁ + (a₁ * a₂ + a₂ * a₃ + a₃ * a₁) =
        (a₁ - a₂) * (a₁ - a₃) := by ring
    rw [hpoly]
    exact (mul_ne_zero (sub_ne_zero.mpr h₁₂) (sub_ne_zero.mpr h₃₁.symm)).symm
  have hT₂_ns : W.toAffine.Nonsingular a₂ 0 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, cubicCurveOver_equation_iff]
    refine ⟨by ring, Or.inl ?_⟩
    simp only [W, cubicCurveOver, mul_zero]
    have hpoly : 3 * a₂ ^ 2 + 2 * -(a₁ + a₂ + a₃) * a₂ + (a₁ * a₂ + a₂ * a₃ + a₃ * a₁) =
        (a₂ - a₁) * (a₂ - a₃) := by ring
    rw [hpoly]
    exact (mul_ne_zero (sub_ne_zero.mpr h₁₂.symm) (sub_ne_zero.mpr h₂₃)).symm
  let H_pt : W.toAffine.Point := Point.some xH yH hH_ns
  let T₁ : W.toAffine.Point := Point.some a₁ 0 hT₁_ns
  let T₂ : W.toAffine.Point := Point.some a₂ 0 hT₂_ns
  have h2H : (2 : ℕ) • H_pt = T₁ := by
    dsimp [H_pt, T₁]
    rw [two_nsmul, Point.add_of_Y_ne (hy := hyH_ne_negY)]
    have hL : W.toAffine.slope xH xH yH yH = u + v := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyH_ne_negY, hnegY]
      simp only [W, cubicCurveOver]
      dsimp [xH, yH]
      have hden : u * v * (u + v) - -(u * v * (u + v)) = 2 * (u * v * (u + v)) := by ring
      rw [hden]
      have hden_ne : (2 : F) * (u * v * (u + v)) ≠ 0 := mul_ne_zero h2F hyH_ne
      rw [div_eq_iff hden_ne]
      rw [ha₂, ha₃]
      ring
    have hx2 : W.toAffine.addX xH xH (W.toAffine.slope xH xH yH yH) = a₁ := by
      rw [hL]
      unfold WeierstrassCurve.Affine.addX
      simp only [W, cubicCurveOver]
      dsimp [xH]
      rw [ha₂, ha₃]
      ring
    have hy2 : W.toAffine.addY xH xH yH (W.toAffine.slope xH xH yH yH) = 0 := by
      unfold WeierstrassCurve.Affine.addY WeierstrassCurve.Affine.negAddY
      rw [hx2, hL]
      simp only [W, cubicCurveOver]
      dsimp [xH, yH]
      ring
    exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨hx2, hy2⟩
  have h2T₁ : (2 : ℕ) • T₁ = 0 := by
    dsimp [T₁]
    rw [two_nsmul, Point.add_self_of_Y_eq (by rw [hnegY, neg_zero])]
  have h2T₂ : (2 : ℕ) • T₂ = 0 := by
    dsimp [T₂]
    rw [two_nsmul, Point.add_self_of_Y_eq (by rw [hnegY, neg_zero])]
  have h4H : (4 : ℕ) • H_pt = 0 := by
    have : (4 : ℕ) = 2 * 2 := rfl
    rw [this, mul_nsmul', h2H, h2T₁]
  have hmod4 : ∀ n : ℕ, (n % 4) • H_pt = n • H_pt := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n 4]
    rw [add_nsmul, mul_comm, mul_nsmul', h4H, nsmul_zero, zero_add]
  have hmod2 : ∀ n : ℕ, (n % 2) • T₂ = n • T₂ := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n 2]
    rw [add_nsmul, mul_comm, mul_nsmul', h2T₂, nsmul_zero, zero_add]
  let ψ : ZMod 4 × ZMod 2 →+ W.toAffine.Point :=
    { toFun := fun c ↦ c.1.val • H_pt + c.2.val • T₂
      map_zero' := by simp
      map_add' := fun c₁ c₂ ↦ by
        dsimp
        rw [ZMod.val_add, ZMod.val_add, hmod4, hmod2, add_nsmul, add_nsmul]
        abel }
  have hT₁_ne0 : T₁ ≠ 0 := by dsimp [T₁]; intro h; cases h
  have hT₂_ne0 : T₂ ≠ 0 := by dsimp [T₂]; intro h; cases h
  have hnegT₂ : -T₂ = T₂ := by
    apply add_left_cancel (a := T₂)
    rw [add_neg_cancel, ← two_nsmul, h2T₂]
  have hT₁_ne_T₂ : T₁ ≠ T₂ := by
    intro heq
    dsimp [T₁, T₂] at heq
    injection heq with hx_eq _
    exact h₁₂ hx_eq
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro ⟨i, j⟩ h0
    dsimp [ψ] at h0
    have h20 : (2 : ℕ) • (i.val • H_pt + j.val • T₂) = 0 := by rw [h0, nsmul_zero]
    rw [nsmul_add, ← mul_nsmul', mul_comm 2 i.val, mul_nsmul', h2H,
      ← mul_nsmul', mul_comm 2 j.val, mul_nsmul', h2T₂, nsmul_zero, add_zero] at h20
    fin_cases i <;> fin_cases j
    · rfl
    · change (0 : ℕ) • H_pt + (1 : ℕ) • T₂ = 0 at h0
      rw [zero_nsmul, zero_add, one_nsmul] at h0
      exact (hT₂_ne0 h0).elim
    · change (1 : ℕ) • T₁ = 0 at h20
      rw [one_nsmul] at h20
      exact (hT₁_ne0 h20).elim
    · change (1 : ℕ) • T₁ = 0 at h20
      rw [one_nsmul] at h20
      exact (hT₁_ne0 h20).elim
    · change (2 : ℕ) • H_pt + (0 : ℕ) • T₂ = 0 at h0
      rw [h2H, zero_nsmul, add_zero] at h0
      exact (hT₁_ne0 h0).elim
    · change (2 : ℕ) • H_pt + (1 : ℕ) • T₂ = 0 at h0
      rw [h2H, one_nsmul] at h0
      have h1 : T₁ = -T₂ := eq_neg_of_add_eq_zero_left h0
      rw [hnegT₂] at h1
      exact (hT₁_ne_T₂ h1).elim
    · change (3 : ℕ) • T₁ = 0 at h20
      have h31 : (3 : ℕ) • T₁ = T₁ := by
        have : (3 : ℕ) = 2 + 1 := rfl
        rw [this, add_nsmul, h2T₁, zero_add, one_nsmul]
      rw [h31] at h20
      exact (hT₁_ne0 h20).elim
    · change (3 : ℕ) • T₁ = 0 at h20
      have h31 : (3 : ℕ) • T₁ = T₁ := by
        have : (3 : ℕ) = 2 + 1 := rfl
        rw [this, add_nsmul, h2T₁, zero_add, one_nsmul]
      rw [h31] at h20
      exact (hT₁_ne0 h20).elim
  let e_range : (ZMod 4 × ZMod 2) ≃ ψ.range :=
    Equiv.ofBijective (fun c ↦ ⟨ψ c, ⟨c, rfl⟩⟩)
      ⟨fun c₁ c₂ h ↦ hψ_inj (congrArg Subtype.val h), fun ⟨_, c, rfl⟩ ↦ ⟨c, rfl⟩⟩
  have hcard_range : Nat.card ψ.range = 8 := by
    rw [← Nat.card_congr e_range, Nat.card_eq_fintype_card]
    decide
  have hlag := AddSubgroup.index_mul_card ψ.range
  rw [hcard_range] at hlag
  exact ⟨ψ.range.index, by linarith⟩

/-- Any odd integer `d : ℤ` whose odd prime factors are all quadratic residues modulo a prime
`q` with `q % 4 = 1` reduces to a square in `ZMod q`. -/
theorem isSquare_zmod_of_odd_int {q : ℕ} [hq : Fact q.Prime] (hq4 : q % 4 = 1)
    {d : ℤ} (hd_odd : d.natAbs % 2 = 1)
    (hprimes : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → (ℓ : ℤ) ∣ d → IsSquare (ℓ : ZMod q)) :
    IsSquare (d : ZMod q) := by
  have hnat : ∀ n : ℕ, n % 2 = 1 →
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ n → IsSquare (ℓ : ZMod q)) →
      IsSquare (n : ZMod q) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn_odd hn_pr
      have hn_ne0 : n ≠ 0 := by omega
      by_cases hn1 : n = 1
      · subst hn1
        simp
      · let ℓ : ℕ := n.minFac
        have hℓ : ℓ.Prime := Nat.minFac_prime hn1
        have hℓ_dvd : ℓ ∣ n := Nat.minFac_dvd n
        have hℓ_ne2 : ℓ ≠ 2 := by
          intro h2
          rw [h2] at hℓ_dvd
          omega
        obtain ⟨m, hm_eq⟩ := hℓ_dvd
        have hm_pos : 0 < m := by
          by_contra hm0
          have hmz : m = 0 := by omega
          rw [hmz, mul_zero] at hm_eq
          exact hn_ne0 hm_eq
        have hm_lt : m < n := by
          rw [hm_eq]
          exact lt_mul_of_one_lt_left hm_pos hℓ.one_lt
        have hm_odd : m % 2 = 1 := by
          by_contra hm_ev
          have hm2 : 2 ∣ m := by omega
          have hn2 : 2 ∣ n := hm_eq ▸ dvd_mul_of_dvd_right hm2 ℓ
          omega
        have hsq_ℓ : IsSquare (ℓ : ZMod q) := hn_pr ℓ hℓ hℓ_ne2 (Nat.minFac_dvd n)
        have hsq_m : IsSquare (m : ZMod q) :=
          ih m hm_lt hm_odd fun r hr hr2 hrd ↦ hn_pr r hr hr2 (hm_eq ▸ dvd_mul_of_dvd_right hrd ℓ)
        rw [hm_eq, Nat.cast_mul]
        exact hsq_ℓ.mul hsq_m
  have hsq_abs : IsSquare ((d.natAbs : ℕ) : ZMod q) :=
    hnat d.natAbs hd_odd fun ℓ hℓ hℓ2 hdvd ↦
      hprimes ℓ hℓ hℓ2 (Int.natCast_dvd.mpr hdvd)
  rcases Int.natAbs_eq d with hd_pos | hd_neg
  · rw [hd_pos, Int.cast_natCast]
    exact hsq_abs
  · have hsq_neg1 : IsSquare (-1 : ZMod q) := by
      obtain ⟨z, hz⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mpr (by omega)
      exact ⟨z, hz⟩
    rw [hd_neg, Int.cast_neg, Int.cast_natCast, neg_eq_neg_one_mul]
    exact hsq_neg1.mul hsq_abs

/-- **Universal Split-Conductor Halving Obstruction on Full-Rational-`2`-Torsion Curves**
(explaining Banwait–Huang `arXiv:2601.16044v3` Remark 2.15 vs. Theorem 2.14):
For every primitive integer full-`2`-torsion curve `y² = (x - e₁)(x - e₂)(x - e₃)` with
`Int.gcd (e₂ - e₁) (e₃ - e₂) = 1`, and every good prime `q` satisfying the split-conductor
congruence `q % 4 = 1` with every odd prime divisor of `(e₂ - e₁)(e₃ - e₂)(e₃ - e₁)` a quadratic
residue modulo `q`, the unique opposite-parity `2`-torsion root always halves over `𝔽_q = ZMod q`,
forcing `8 ∣ Nat.card ((cubicCurveOver e₁ e₂ e₃).baseChange (ZMod q)).toAffine.Point`. -/
theorem eight_dvd_card_cubicCurveOver_zmod_of_split_conductor
    {e₁ e₂ e₃ : ℤ} (hgcd : Int.gcd (e₂ - e₁) (e₃ - e₂) = 1)
    {q : ℕ} [hq : Fact q.Prime] (hq4 : q % 4 = 1)
    (hgood₁₂ : ((e₂ - e₁ : ℤ) : ZMod q) ≠ 0)
    (hgood₂₃ : ((e₃ - e₂ : ℤ) : ZMod q) ≠ 0)
    (hgood₃₁ : ((e₃ - e₁ : ℤ) : ZMod q) ≠ 0)
    (hsplit : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 →
      (ℓ : ℤ) ∣ (e₂ - e₁) * (e₃ - e₂) * (e₃ - e₁) → IsSquare (ℓ : ZMod q)) :
    8 ∣ Nat.card ((cubicCurveOver e₁ e₂ e₃).baseChange (ZMod q)).toAffine.Point := by
  let _ : Fintype (ZMod q) := ZMod.fintype q
  have h2_ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hgt1 : 1 < q := hq.1.one_lt
    omega
  -- Extract a permutation `(r₁, r₂, r₃)` of `(e₁, e₂, e₃)` in which `r₁` has opposite parity
  -- to both `r₂` and `r₃`:
  have hperm :
      ∃ r₁ r₂ r₃ : ℤ,
        cubicCurveOver (r₁ : ZMod q) (r₂ : ZMod q) (r₃ : ZMod q) =
          cubicCurveOver (e₁ : ZMod q) (e₂ : ZMod q) (e₃ : ZMod q) ∧
        ((r₁ : ZMod q) ≠ (r₂ : ZMod q)) ∧
        ((r₂ : ZMod q) ≠ (r₃ : ZMod q)) ∧
        ((r₃ : ZMod q) ≠ (r₁ : ZMod q)) ∧
        (r₁ - r₂).natAbs % 2 = 1 ∧
        (r₁ - r₃).natAbs % 2 = 1 ∧
        ((r₁ - r₂) ∣ (e₂ - e₁) * (e₃ - e₂) * (e₃ - e₁)) ∧
        ((r₁ - r₃) ∣ (e₂ - e₁) * (e₃ - e₂) * (e₃ - e₁)) := by
    have hnot_all_same : ¬ (e₁ % 2 = e₂ % 2 ∧ e₂ % 2 = e₃ % 2) := by
      rintro ⟨h12, h23⟩
      have hd1 : (2 : ℤ) ∣ (e₂ - e₁) := by omega
      have hd2 : (2 : ℤ) ∣ (e₃ - e₂) := by omega
      have hd_gcd := Int.dvd_gcd hd1 hd2
      rw [hgcd] at hd_gcd
      norm_num at hd_gcd
    have hne12 : (e₁ : ZMod q) ≠ (e₂ : ZMod q) := by
      intro h; apply hgood₁₂; push_cast; rw [h, sub_self]
    have hne23 : (e₂ : ZMod q) ≠ (e₃ : ZMod q) := by
      intro h; apply hgood₂₃; push_cast; rw [h, sub_self]
    have hne31 : (e₃ : ZMod q) ≠ (e₁ : ZMod q) := by
      intro h; apply hgood₃₁; push_cast; rw [h, sub_self]
    by_cases h23_par : e₂ % 2 = e₃ % 2
    · have h12_par : e₁ % 2 ≠ e₂ % 2 := fun h12 ↦ hnot_all_same ⟨h12, h23_par⟩
      refine ⟨e₁, e₂, e₃, rfl, hne12, hne23, hne31, by omega, by omega, ?_, ?_⟩
      · exact ⟨-(e₃ - e₂) * (e₃ - e₁), by ring⟩
      · exact ⟨-(e₂ - e₁) * (e₃ - e₂), by ring⟩
    · by_cases h13_par : e₁ % 2 = e₃ % 2
      · refine ⟨e₂, e₁, e₃, cubicCurveOver_perm_12 _ _ _, hne12.symm, hne31.symm, hne23.symm,
          by omega, by omega, ?_, ?_⟩
        · exact ⟨(e₃ - e₂) * (e₃ - e₁), by ring⟩
        · exact ⟨-(e₂ - e₁) * (e₃ - e₁), by ring⟩
      · have h12_par : e₁ % 2 = e₂ % 2 := by omega
        refine ⟨e₃, e₁, e₂, cubicCurveOver_perm_13 _ _ _, hne31, hne12, hne23,
          by omega, by omega, ?_, ?_⟩
        · exact ⟨(e₂ - e₁) * (e₃ - e₂), by ring⟩
        · exact ⟨(e₂ - e₁) * (e₃ - e₁), by ring⟩
  obtain ⟨r₁, r₂, r₃, hcurve_eq, hr12, hr23, hr31, hodd12, hodd13, hdvd12, hdvd13⟩ := hperm
  rw [cubicCurveOver_baseChange]
  change 8 ∣ Nat.card (cubicCurveOver (e₁ : ZMod q) (e₂ : ZMod q) (e₃ : ZMod q)).toAffine.Point
  rw [← hcurve_eq]
  have hsq₂ : IsSquare ((r₁ : ZMod q) - (r₂ : ZMod q)) := by
    have : (r₁ : ZMod q) - (r₂ : ZMod q) = ((r₁ - r₂ : ℤ) : ZMod q) := by push_cast; rfl
    rw [this]
    exact isSquare_zmod_of_odd_int hq4 hodd12 fun ℓ hℓ hℓ2 hd ↦ hsplit ℓ hℓ hℓ2 (hd.trans hdvd12)
  have hsq₃ : IsSquare ((r₁ : ZMod q) - (r₃ : ZMod q)) := by
    have : (r₁ : ZMod q) - (r₃ : ZMod q) = ((r₁ - r₃ : ℤ) : ZMod q) := by push_cast; rfl
    rw [this]
    exact isSquare_zmod_of_odd_int hq4 hodd13 fun ℓ hℓ hℓ2 hd ↦ hsplit ℓ hℓ hℓ2 (hd.trans hdvd13)
  have _ : Finite (cubicCurveOver (r₁ : ZMod q) (r₂ : ZMod q) (r₃ : ZMod q)).toAffine.Point := by
    -- Finite affine point set over finite field `ZMod q`:
    let f_inj : (cubicCurveOver (r₁ : ZMod q) (r₂ : ZMod q) (r₃ : ZMod q)).toAffine.Point →
        Option (ZMod q × ZMod q) := fun P ↦
      match P with
      | 0 => none
      | Point.some x y _ => some (x, y)
    have hinj : Function.Injective f_inj := by
      intro P₁ P₂ h
      cases P₁ <;> cases P₂
      · rfl
      · simp [f_inj] at h
      · simp [f_inj] at h
      · simp only [f_inj, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
    exact Finite.of_injective f_inj hinj
  exact eight_dvd_card_cubicCurveOver_of_isSquare_sub h2_ne hr12 hr23 hr31 hsq₂ hsq₃

end SplitConductorHalvingObstruction

/-! ## Section 3: Unconditional `2`-Selmer, `Ш[2^∞] = 0`, Rank-`0`, Torsion, and Tamagawa Engine on Non-CM `X₀(24)^{(q)}` Twists (`q % 24 = 5`) -/

section NonCmX024TwistTwoSelmerTamagawaAndTorsion

/-- The modular curve `X₀(24)` (`Cremona 24a1`):
`y² = (x + 2)(x - 1)(x - 2) = x³ - x² - 4 x + 4`, a non-CM elliptic curve over `ℚ` with full
rational `2`-torsion and non-integral `j`-invariant `35152 / 9`. -/
abbrev x024AlgCurve : WeierstrassCurve ℚ :=
  cubicTwoTorsionCurve (-2) 1 2

/-- The quadratic twist family `X₀(24)^{(q)}` of `X₀(24)`:
`y² = (x + 2 q)(x - q)(x - 2 q) = x³ - q x² - 4 q² x + 4 q³`. -/
abbrev x024AlgTwist (q : ℕ) : WeierstrassCurve ℚ :=
  cubicTwoTorsionCurve (-2 * (q : ℚ)) (q : ℚ) (2 * (q : ℚ))

theorem x024Twist_one_eq_x024Curve : x024AlgTwist 1 = x024AlgCurve := by
  ext <;> simp [x024AlgTwist, x024AlgCurve, cubicTwoTorsionCurve]

theorem x024Twist_h12 {q : ℕ} (hq : 0 < q) : (-2 * (q : ℚ)) ≠ (q : ℚ) := by
  have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  linarith

theorem x024Twist_h23 {q : ℕ} (hq : 0 < q) : (q : ℚ) ≠ (2 * (q : ℚ)) := by
  have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  linarith

theorem x024Twist_h31 {q : ℕ} (hq : 0 < q) : (2 * (q : ℚ)) ≠ (-2 * (q : ℚ)) := by
  have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  linarith

theorem x024AlgTwist_Δ (q : ℕ) : (x024AlgTwist q).Δ = 2304 * (q : ℚ) ^ 6 := by
  rw [x024AlgTwist, cubicTwoTorsionCurve_Δ]
  ring

theorem x024AlgTwist_c₄ (q : ℕ) : (x024AlgTwist q).c₄ = 208 * (q : ℚ) ^ 2 := by
  simp [x024AlgTwist, cubicTwoTorsionCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄]
  ring

instance instIsEllipticX024Twist (q : ℕ) [hq : NeZero q] : (x024AlgTwist q).IsElliptic :=
  cubicTwoTorsionCurve_isElliptic
    (x024Twist_h12 (Nat.pos_of_ne_zero hq.1))
    (x024Twist_h23 (Nat.pos_of_ne_zero hq.1))
    (x024Twist_h31 (Nat.pos_of_ne_zero hq.1))

instance instIsEllipticX024AlgCurve : x024AlgCurve.IsElliptic := by
  rw [← x024Twist_one_eq_x024Curve]
  infer_instance

/-- Every curve `x024AlgTwist q` (`q > 0`) has `j`-invariant `35152 / 9 ∉ ℤ` (hence has no complex
multiplication, since every CM elliptic curve over `ℚ` has integral `j`-invariant). -/
theorem x024Twist_j {q : ℕ} (hq : 0 < q) :
    letI : NeZero q := ⟨hq.ne'⟩
    (x024AlgTwist q).j = 35152 / 9 := by
  let _ : NeZero q := ⟨hq.ne'⟩
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  unfold WeierstrassCurve.j
  rw [Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', x024AlgTwist_c₄, x024AlgTwist_Δ]
  field_simp [hq_ne]
  norm_num

theorem x024Twist_j_not_int {q : ℕ} (hq : 0 < q) :
    letI : NeZero q := ⟨hq.ne'⟩
    ¬ ∃ n : ℤ, (n : ℚ) = (x024AlgTwist q).j := by
  let _ : NeZero q := ⟨hq.ne'⟩
  rintro ⟨n, hn⟩
  rw [x024Twist_j hq] at hn
  have h9q : ((9 * n : ℤ) : ℚ) = ((35152 : ℤ) : ℚ) := by
    push_cast; linarith
  have h9 : 9 * n = 35152 := Int.cast_injective h9q
  omega

/-- Explicit `ℤ`-integral model witness for `x024AlgTwist q`. -/
theorem x024Twist_isIntegral (q : ℕ) : WeierstrassCurve.IsIntegral ℤ (x024AlgTwist q) := by
  refine ⟨⟨0, -(q : ℤ), 0, -4 * (q : ℤ) ^ 2, 4 * (q : ℤ) ^ 3⟩, ?_⟩
  ext <;> simp [x024AlgTwist, cubicTwoTorsionCurve, WeierstrassCurve.baseChange,
    WeierstrassCurve.map] <;> ring

/-- **Global Minimality of `x024AlgTwist q`**:
For every prime `q` with `q ≠ 2` and `q ≠ 3` (`Δ = 2^8 · 3^2 · q^6`), `x024AlgTwist q` is already a
global minimal Weierstrass model over `ℤ` (`IsGlobalMinimalModel (x024AlgTwist q)`). -/
theorem x024Twist_isGlobalMinimalModel (q : ℕ) [hq : Fact q.Prime]
    (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    IsGlobalMinimalModel (x024AlgTwist q) := by
  have _ : NeZero q := ⟨hq.1.ne_zero⟩
  refine isGlobalMinimalModel_of_forall_padicValNat_Δ_lt_twelve (x024AlgTwist q)
    (x024Twist_isIntegral q) (Δ₀ := 2304 * (q : ℤ) ^ 6)
    (by rw [x024AlgTwist_Δ]; push_cast; rfl) ?_
  intro p hp
  let _ : Fact p.Prime := ⟨hp⟩
  have hnatAbs : ((2304 * (q : ℤ) ^ 6 : ℤ)).natAbs = 2304 * q ^ 6 := by
    have hnonneg : (0 : ℤ) ≤ 2304 * (q : ℤ) ^ 6 := by positivity
    have hcast : (((2304 * (q : ℤ) ^ 6 : ℤ).natAbs : ℕ) : ℤ) = ((2304 * q ^ 6 : ℕ) : ℤ) := by
      rw [Int.natAbs_of_nonneg hnonneg]
      push_cast
      ring
    exact Nat.cast_injective hcast
  rw [hnatAbs, padicValNat.mul (by norm_num) (pow_ne_zero 6 hq.1.ne_zero), padicValNat.pow]
  by_cases hpq : p = q
  · subst hpq
    have hnd2304 : ¬ (p ∣ 2304) := by
      intro hd
      have hfactor : 2304 = 2 ^ 8 * 3 ^ 2 := by norm_num
      rw [hfactor] at hd
      rcases hp.dvd_mul.mp hd with hd2 | hd3
      · exact hq2 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two p
          (hp.dvd_of_dvd_pow hd2)).resolve_left hp.ne_one)
      · exact hq3 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three p
          (hp.dvd_of_dvd_pow hd3)).resolve_left hp.ne_one)
    rw [padicValNat.eq_zero_of_not_dvd hnd2304, padicValNat.self hp.one_lt]
    omega
  · have hndq : ¬ (p ∣ q) := fun hd ↦
      hpq ((hq.1.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one)
    rw [padicValNat.eq_zero_of_not_dvd hndq, mul_zero, add_zero]
    by_contra hge
    have hdvd : p ^ 12 ∣ 2304 :=
      (padicValNat_dvd_iff_le (by norm_num)).mpr (Nat.le_of_not_lt hge)
    have hle : p ^ 12 ≤ 2304 := Nat.le_of_dvd (by norm_num) hdvd
    have h2 : 2 ^ 12 ≤ p ^ 12 := Nat.pow_le_pow_left hp.two_le 12
    omega

/-- Kummer images in `(FieldSquareClass ℚ)²` of the four rational `2`-torsion points
`{0, (-2q, 0), (q, 0), (2q, 0)}` on `x024AlgTwist q`. -/
theorem x024Twist_torsion_kummer_images {q : ℕ} (hq : 0 < q) :
    let _ : NeZero q := ⟨hq.ne'⟩
    let h12 := x024Twist_h12 hq
    let h23 := x024Twist_h23 hq
    let h31 := x024Twist_h31 hq
    let W := x024AlgTwist q
    let eG := cubicGlobalCohomologyEquiv h12 h23 h31
    have h3 : (3 : ℚ) ≠ 0 := by norm_num
    have hneg3 : (-3 : ℚ) ≠ 0 := by norm_num
    have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have h3q : (3 * (q : ℚ)) ≠ 0 := mul_ne_zero h3 hq_ne
    have hneg3q : (-3 * (q : ℚ)) ≠ 0 := mul_ne_zero hneg3 hq_ne
    eG (globalKummerHom W two_pos 0) = (0, 0) ∧
    eG (globalKummerHom W two_pos
        ((ratBaseChangePointEquiv W).symm (cubicTorsionPt₁ h12 h23 h31))) =
      (fieldSquareClassOf ℚ h3, fieldSquareClassOf ℚ hneg3q) ∧
    eG (globalKummerHom W two_pos
        ((ratBaseChangePointEquiv W).symm (cubicTorsionPt₂ h12 h23 h31))) =
      (fieldSquareClassOf ℚ h3q, fieldSquareClassOf ℚ hneg3) ∧
    eG (globalKummerHom W two_pos
        ((ratBaseChangePointEquiv W).symm (cubicTorsionPt₃ h12 h23 h31))) =
      (fieldSquareClassOf ℚ hq_ne, fieldSquareClassOf ℚ hq_ne) := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let h12 := x024Twist_h12 hq
  let h23 := x024Twist_h23 hq
  let h31 := x024Twist_h31 hq
  let W := x024AlgTwist q
  let eG := cubicGlobalCohomologyEquiv h12 h23 h31
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  refine ⟨by rw [map_zero, map_zero]; rfl, ?_, ?_, ?_⟩
  · rw [cubicGlobalCohomologyEquiv_globalKummerHom h12 h23 h31]
    dsimp [x024AlgTwist]
    rw [AddEquiv.apply_symm_apply]
    dsimp [cubicClassicalKummer, cubicTorsionPt₁]
    split_ifs with hx1
    · apply Prod.ext
      · rw [fieldSquareClassOf_eq_iff]
        exact ⟨2 * (q : ℚ), mul_ne_zero (by norm_num) hq_ne, by ring⟩
      · rw [fieldSquareClassOf_eq_iff]
        exact ⟨1, one_ne_zero, by ring⟩
    · exact (hx1 rfl).elim
  · rw [cubicGlobalCohomologyEquiv_globalKummerHom h12 h23 h31]
    dsimp [x024AlgTwist]
    rw [AddEquiv.apply_symm_apply]
    dsimp [cubicClassicalKummer, cubicTorsionPt₂]
    split_ifs with hx1 hx2
    · exact (h12 hx1.symm).elim
    · apply Prod.ext
      · rw [fieldSquareClassOf_eq_iff]
        exact ⟨1, one_ne_zero, by ring⟩
      · rw [fieldSquareClassOf_eq_iff]
        exact ⟨(q : ℚ), hq_ne, by ring⟩
    · exact (hx2 rfl).elim
  · rw [cubicGlobalCohomologyEquiv_globalKummerHom h12 h23 h31]
    dsimp [x024AlgTwist]
    rw [AddEquiv.apply_symm_apply]
    dsimp [cubicClassicalKummer, cubicTorsionPt₃]
    split_ifs with hx1 hx2
    · exact (h31 hx1).elim
    · exact (h23 hx2.symm).elim
    · apply Prod.ext
      · rw [fieldSquareClassOf_eq_iff]
        exact ⟨2, by norm_num, by simp; ring⟩
      · rw [fieldSquareClassOf_eq_iff]
        exact ⟨1, one_ne_zero, by simp; ring⟩

/-- **Real-Place Sign Constraint on `x024AlgTwist q` (`v = ∞`)**:
For every real point `P ∈ (x024AlgTwist q)(ℝ)` (`q > 0`), the first Kummer coordinate is strictly
positive in `ℝ`, so any rational representative `a` satisfies `0 < a`. -/
theorem x024Twist_real_first_coord_pos {q : ℕ} (hq : 0 < q)
    (P : ((x024AlgTwist q).toAffine.baseChange ℝ).Point)
    {a : ℤ} (ha : (a : ℚ) ≠ 0)
    (hmatch : (cubicClassicalKummer (x024Twist_h12 hq) (x024Twist_h23 hq) (x024Twist_h31 hq) ℝ P).1 =
      mapFieldSquareClassHom (algebraMap ℚ ℝ) (fieldSquareClassOf ℚ ha)) :
    0 < a := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have ha_real_ne : algebraMap ℚ ℝ (a : ℚ) ≠ 0 :=
    fun h ↦ ha ((map_eq_zero (algebraMap ℚ ℝ)).mp h)
  rw [mapFieldSquareClassHom_of (algebraMap ℚ ℝ) ha] at hmatch
  have hpos_of_sq : ∀ {c : ℝ} (hc : c ≠ 0), 0 < c →
      fieldSquareClassOf ℝ hc = fieldSquareClassOf ℝ ha_real_ne → 0 < a := by
    intro c hc hc_pos heq
    obtain ⟨r, hr_ne, hcr⟩ := (fieldSquareClassOf_eq_iff hc ha_real_ne).mp heq
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hr_ne
    have ha_r_pos : (0 : ℝ) < (a : ℝ) := by
      have : algebraMap ℚ ℝ (a : ℚ) = (a : ℝ) := by simp
      rw [this] at hcr
      have hmul_pos : 0 < (a : ℝ) * r ^ 2 := by linarith
      exact pos_of_mul_pos_left hmul_pos hr2_pos.le
    exact_mod_cast ha_r_pos
  rcases P with _ | @⟨x, y, h⟩
  · dsimp [cubicClassicalKummer] at hmatch
    rw [← fieldSquareClassOf_one ℝ] at hmatch
    exact hpos_of_sq one_ne_zero one_pos hmatch
  · dsimp [cubicClassicalKummer] at hmatch
    split_ifs at hmatch with hx1 hx2
    · refine hpos_of_sq _ ?_ hmatch
      simp only [map_mul, map_sub, map_neg, map_ofNat, map_natCast]
      nlinarith
    · refine hpos_of_sq _ ?_ hmatch
      simp only [map_sub, map_neg, map_mul, map_ofNat, map_natCast]
      nlinarith
    · refine hpos_of_sq _ ?_ hmatch
      have heq :=
        (cubicTwoTorsionCurve_equation_iff (-2 * (q : ℚ)) (q : ℚ) (2 * (q : ℚ)) x y).mp h.1
      simp only [map_neg, map_mul, map_ofNat, map_natCast] at heq hx1 ⊢
      have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
      by_contra hnot
      have hle : x - -2 * (q : ℝ) ≤ 0 := not_lt.mp hnot
      have hlt : x - -2 * (q : ℝ) < 0 := lt_of_le_of_ne hle (sub_ne_zero.mpr hx1)
      have h2_lt : x - (q : ℝ) < 0 := by linarith
      have h3_lt : x - 2 * (q : ℝ) < 0 := by linarith
      have hprod_neg : (x - -2 * (q : ℝ)) * (x - (q : ℝ)) * (x - 2 * (q : ℝ)) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hlt h2_lt) h3_lt
      linarith

theorem hasEvenPadicNorm_of_norm_eq {p : ℕ} [Fact p.Prime] {x y : ℚ_[p]}
    (hxy : ‖x‖ = ‖y‖) (hx : HasEvenPadicNorm p x) :
    HasEvenPadicNorm p y := by
  rcases hx with ⟨m, hm⟩
  exact ⟨m, hxy.symm.trans hm⟩

theorem hasEvenPadicNorm_of_mul_left {p : ℕ} [hp : Fact p.Prime] {x y : ℚ_[p]}
    (hx_ne : x ≠ 0) (hx : HasEvenPadicNorm p x) (hxy : HasEvenPadicNorm p (x * y)) :
    HasEvenPadicNorm p y := by
  rcases hx with ⟨m₁, hm₁⟩
  rcases hxy with ⟨m₂, hm₂⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.1.pos
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  have hm₁_ne : (p : ℝ) ^ (2 * m₁) ≠ 0 := zpow_ne_zero _ hp_pos.ne'
  refine ⟨m₂ - m₁, ?_⟩
  rw [norm_mul, hm₁] at hm₂
  have hy_eq : ‖y‖ = (p : ℝ) ^ (2 * m₂) * ((p : ℝ) ^ (2 * m₁))⁻¹ := by
    apply mul_left_cancel₀ hm₁_ne
    rw [hm₂, ← mul_assoc, mul_comm ((p : ℝ) ^ (2 * m₁)) ((p : ℝ) ^ (2 * m₂)),
      mul_assoc, mul_inv_cancel₀ hm₁_ne, mul_one]
  rw [hy_eq, ← zpow_neg, ← zpow_add₀ hp_pos.ne']
  congr 1; ring

/-- **Good-Reduction Local Elimination (`ℓ ∉ {2, 3, q}`)**:
At every prime `ℓ ∉ {2, 3, q}`, both Kummer coordinates of every `P ∈ (x024AlgTwist q)(ℚ_[ℓ])` have
even `ℓ`-adic valuation, so `¬ (ℓ ∣ a.natAbs)` and `¬ (ℓ ∣ b.natAbs)` for squarefree `a, b`. -/
theorem x024Twist_good_prime_not_dvd {q ℓ : ℕ} (hq : 0 < q) [hℓ : Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) (hℓ3 : ℓ ≠ 3) (hℓ_ndq : ¬ (ℓ ∣ q))
    (P : ((x024AlgTwist q).toAffine.baseChange ℚ_[ℓ]).Point)
    {a b : ℤ} (ha : (a : ℚ) ≠ 0) (hb : (b : ℚ) ≠ 0)
    (ha_sqf : ¬ (ℓ ^ 2 ∣ a.natAbs)) (hb_sqf : ¬ (ℓ ^ 2 ∣ b.natAbs))
    (hmatch : cubicClassicalKummer (x024Twist_h12 hq) (x024Twist_h23 hq) (x024Twist_h31 hq) ℚ_[ℓ] P =
      (mapFieldSquareClassHom (algebraMap ℚ ℚ_[ℓ]) (fieldSquareClassOf ℚ ha),
       mapFieldSquareClassHom (algebraMap ℚ ℚ_[ℓ]) (fieldSquareClassOf ℚ hb))) :
    ¬ (ℓ ∣ a.natAbs) ∧ ¬ (ℓ ∣ b.natAbs) := by
  have h2_nd : ¬ (ℓ ∣ 2) := fun hd ↦
    hℓ2 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two ℓ hd).resolve_left hℓ.1.ne_one)
  have h3_nd : ¬ (ℓ ∣ 3) := fun hd ↦
    hℓ3 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three ℓ hd).resolve_left hℓ.1.ne_one)
  have hn2 : ‖(2 : ℚ_[ℓ])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd h2_nd
  have hn3 : ‖(3 : ℚ_[ℓ])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd h3_nd
  have hnq : ‖(q : ℚ_[ℓ])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd hℓ_ndq
  have ha_p_ne : algebraMap ℚ ℚ_[ℓ] (a : ℚ) ≠ 0 :=
    fun h ↦ ha ((map_eq_zero (algebraMap ℚ ℚ_[ℓ])).mp h)
  have hb_p_ne : algebraMap ℚ ℚ_[ℓ] (b : ℚ) ≠ 0 :=
    fun h ↦ hb ((map_eq_zero (algebraMap ℚ ℚ_[ℓ])).mp h)
  have h1 := (congrArg Prod.fst hmatch).trans (mapFieldSquareClassHom_of (algebraMap ℚ ℚ_[ℓ]) ha)
  have h2 := (congrArg Prod.snd hmatch).trans (mapFieldSquareClassHom_of (algebraMap ℚ ℚ_[ℓ]) hb)
  have hfinish : ∀ {c₁ c₂ : ℚ_[ℓ]} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0),
      HasEvenPadicNorm ℓ c₁ → HasEvenPadicNorm ℓ c₂ →
      fieldSquareClassOf ℚ_[ℓ] hc₁ = fieldSquareClassOf ℚ_[ℓ] ha_p_ne →
      fieldSquareClassOf ℚ_[ℓ] hc₂ = fieldSquareClassOf ℚ_[ℓ] hb_p_ne →
      ¬ (ℓ ∣ a.natAbs) ∧ ¬ (ℓ ∣ b.natAbs) := by
    intro c₁ c₂ hc₁ hc₂ hev₁ hev₂ heq₁ heq₂
    have hea : HasEvenPadicNorm ℓ (a : ℚ_[ℓ]) := by
      have : algebraMap ℚ ℚ_[ℓ] (a : ℚ) = (a : ℚ_[ℓ]) := by simp
      rw [← this]
      exact (hasEvenPadicNorm_iff_of_fieldSquareClassOf_eq hc₁ ha_p_ne heq₁).mp hev₁
    have heb : HasEvenPadicNorm ℓ (b : ℚ_[ℓ]) := by
      have : algebraMap ℚ ℚ_[ℓ] (b : ℚ) = (b : ℚ_[ℓ]) := by simp
      rw [← this]
      exact (hasEvenPadicNorm_iff_of_fieldSquareClassOf_eq hc₂ hb_p_ne heq₂).mp hev₂
    exact ⟨not_dvd_natAbs_of_hasEvenPadicNorm ha_sqf hea,
      not_dvd_natAbs_of_hasEvenPadicNorm hb_sqf heb⟩
  rcases P with _ | @⟨x, y, h⟩
  · dsimp [cubicClassicalKummer] at h1 h2
    rw [← fieldSquareClassOf_one ℚ_[ℓ]] at h1 h2
    exact hfinish one_ne_zero one_ne_zero
      (hasEvenPadicNorm_of_norm_eq_one norm_one)
      (hasEvenPadicNorm_of_norm_eq_one norm_one) h1 h2
  · dsimp [cubicClassicalKummer] at h1 h2
    split_ifs at h1 h2 with hx1 hx2
    · have hn_c2 : ‖algebraMap ℚ ℚ_[ℓ] (-2 * (q : ℚ) - (q : ℚ))‖ = 1 := by
        have : algebraMap ℚ ℚ_[ℓ] (-2 * (q : ℚ) - (q : ℚ)) = -(3 : ℚ_[ℓ]) * (q : ℚ_[ℓ]) := by
          simp; ring
        rw [this, norm_mul, norm_neg, hn3, hnq, mul_one]
      have hn_c1 : ‖algebraMap ℚ ℚ_[ℓ] (-2 * (q : ℚ) - (q : ℚ)) *
          algebraMap ℚ ℚ_[ℓ] (-2 * (q : ℚ) - 2 * (q : ℚ))‖ = 1 := by
        have : algebraMap ℚ ℚ_[ℓ] (-2 * (q : ℚ) - 2 * (q : ℚ)) =
            -((2 : ℚ_[ℓ]) ^ 2) * (q : ℚ_[ℓ]) := by simp; ring
        rw [norm_mul, hn_c2, one_mul, this, norm_mul, norm_neg, norm_pow, hn2, hnq]; norm_num
      exact hfinish _ _ (hasEvenPadicNorm_of_norm_eq_one hn_c1)
        (hasEvenPadicNorm_of_norm_eq_one hn_c2) h1 h2
    · have hn_c1 : ‖algebraMap ℚ ℚ_[ℓ] ((q : ℚ) - -2 * (q : ℚ))‖ = 1 := by
        have : algebraMap ℚ ℚ_[ℓ] ((q : ℚ) - -2 * (q : ℚ)) = (3 : ℚ_[ℓ]) * (q : ℚ_[ℓ]) := by
          simp; ring
        rw [this, norm_mul, hn3, hnq, mul_one]
      have hn_c2 : ‖algebraMap ℚ ℚ_[ℓ] ((q : ℚ) - -2 * (q : ℚ)) *
          algebraMap ℚ ℚ_[ℓ] ((q : ℚ) - 2 * (q : ℚ))‖ = 1 := by
        have : algebraMap ℚ ℚ_[ℓ] ((q : ℚ) - 2 * (q : ℚ)) = -(q : ℚ_[ℓ]) := by simp; ring
        rw [norm_mul, hn_c1, one_mul, this, norm_neg, hnq]
      exact hfinish _ _ (hasEvenPadicNorm_of_norm_eq_one hn_c1)
        (hasEvenPadicNorm_of_norm_eq_one hn_c2) h1 h2
    · by_cases hx3 : x = algebraMap ℚ ℚ_[ℓ] (2 * (q : ℚ))
      · have hn_c1 : ‖x - algebraMap ℚ ℚ_[ℓ] (-2 * (q : ℚ))‖ = 1 := by
          rw [hx3]
          have : algebraMap ℚ ℚ_[ℓ] (2 * (q : ℚ)) - algebraMap ℚ ℚ_[ℓ] (-2 * (q : ℚ)) =
              (2 : ℚ_[ℓ]) ^ 2 * (q : ℚ_[ℓ]) := by simp; ring
          rw [this, norm_mul, norm_pow, hn2, hnq]; norm_num
        have hn_c2 : ‖x - algebraMap ℚ ℚ_[ℓ] (q : ℚ)‖ = 1 := by
          rw [hx3]
          have : algebraMap ℚ ℚ_[ℓ] (2 * (q : ℚ)) - algebraMap ℚ ℚ_[ℓ] (q : ℚ) = (q : ℚ_[ℓ]) := by
            simp; ring
          rw [this, hnq]
        exact hfinish _ _ (hasEvenPadicNorm_of_norm_eq_one hn_c1)
          (hasEvenPadicNorm_of_norm_eq_one hn_c2) h1 h2
      · have heq :=
          (cubicTwoTorsionCurve_equation_iff (-2 * (q : ℚ)) (q : ℚ) (2 * (q : ℚ)) x y).mp h.1
        have hf1_ne : x - algebraMap ℚ ℚ_[ℓ] (-2 * (q : ℚ)) ≠ 0 := sub_ne_zero.mpr hx1
        have hf2_ne : x - algebraMap ℚ ℚ_[ℓ] (q : ℚ) ≠ 0 := sub_ne_zero.mpr hx2
        have hf3_ne : x - algebraMap ℚ ℚ_[ℓ] (2 * (q : ℚ)) ≠ 0 := sub_ne_zero.mpr hx3
        have hy_ne : y ≠ 0 := by
          intro hy0
          rw [hy0, zero_pow two_ne_zero] at heq
          exact mul_ne_zero (mul_ne_zero hf1_ne hf2_ne) hf3_ne heq.symm
        by_cases hx_gt1 : 1 < ‖x‖
        · have hx_ne : x ≠ 0 := by
            intro h0; rw [h0, norm_zero] at hx_gt1; linarith
          have hne1 : ‖algebraMap ℚ ℚ_[ℓ] (-2 * (q : ℚ))‖ < ‖x‖ := by
            have : algebraMap ℚ ℚ_[ℓ] (-2 * (q : ℚ)) = -(2 : ℚ_[ℓ]) * (q : ℚ_[ℓ]) := by
              simp
            rw [this, norm_mul, norm_neg, hn2, hnq, mul_one]; exact hx_gt1
          have hne2 : ‖algebraMap ℚ ℚ_[ℓ] (q : ℚ)‖ < ‖x‖ := by
            have : algebraMap ℚ ℚ_[ℓ] (q : ℚ) = (q : ℚ_[ℓ]) := by simp
            rw [this, hnq]; exact hx_gt1
          have hne3 : ‖algebraMap ℚ ℚ_[ℓ] (2 * (q : ℚ))‖ < ‖x‖ := by
            have : algebraMap ℚ ℚ_[ℓ] (2 * (q : ℚ)) = (2 : ℚ_[ℓ]) * (q : ℚ_[ℓ]) := by
              simp
            rw [this, norm_mul, hn2, hnq, mul_one]; exact hx_gt1
          have hn_f1 : ‖x - algebraMap ℚ ℚ_[ℓ] (-2 * (q : ℚ))‖ = ‖x‖ := by
            rw [sub_eq_add_neg]; exact padic_norm_add_eq_left_of_lt (by simpa using hne1)
          have hn_f2 : ‖x - algebraMap ℚ ℚ_[ℓ] (q : ℚ)‖ = ‖x‖ := by
            rw [sub_eq_add_neg]; exact padic_norm_add_eq_left_of_lt (by simpa using hne2)
          have hn_f3 : ‖x - algebraMap ℚ ℚ_[ℓ] (2 * (q : ℚ))‖ = ‖x‖ := by
            rw [sub_eq_add_neg]; exact padic_norm_add_eq_left_of_lt (by simpa using hne3)
          have hy2_norm : ‖y‖ ^ 2 = ‖x‖ ^ 3 := by
            have hn := congrArg norm heq
            rw [norm_pow, norm_mul, norm_mul, hn_f1, hn_f2, hn_f3] at hn
            linarith [show ‖x‖ * ‖x‖ * ‖x‖ = ‖x‖ ^ 3 by ring]
          have hev_x := hasEvenPadicNorm_of_norm_cube_eq_sq hx_ne hy_ne hy2_norm
          exact hfinish _ _
            (hasEvenPadicNorm_of_norm_eq hn_f1.symm hev_x)
            (hasEvenPadicNorm_of_norm_eq hn_f2.symm hev_x) h1 h2
        · have hx_le1 : ‖x‖ ≤ 1 := not_lt.mp hx_gt1
          set f1 := x - algebraMap ℚ ℚ_[ℓ] (-2 * (q : ℚ))
          set f2 := x - algebraMap ℚ ℚ_[ℓ] (q : ℚ)
          set f3 := x - algebraMap ℚ ℚ_[ℓ] (2 * (q : ℚ))
          have hf1_le1 : ‖f1‖ ≤ 1 := by
            dsimp [f1]; rw [sub_eq_add_neg]
            refine (Padic.nonarchimedean _ _).trans (max_le hx_le1 ?_)
            have : -algebraMap ℚ ℚ_[ℓ] (-2 * (q : ℚ)) = (2 : ℚ_[ℓ]) * (q : ℚ_[ℓ]) := by
              simp
            rw [this, norm_mul, hn2, hnq, mul_one]
          have hf2_le1 : ‖f2‖ ≤ 1 := by
            dsimp [f2]; rw [sub_eq_add_neg]
            refine (Padic.nonarchimedean _ _).trans (max_le hx_le1 ?_)
            have : -algebraMap ℚ ℚ_[ℓ] (q : ℚ) = -(q : ℚ_[ℓ]) := by simp
            rw [this, norm_neg, hnq]
          have hf3_le1 : ‖f3‖ ≤ 1 := by
            dsimp [f3]; rw [sub_eq_add_neg]
            refine (Padic.nonarchimedean _ _).trans (max_le hx_le1 ?_)
            have : -algebraMap ℚ ℚ_[ℓ] (2 * (q : ℚ)) = -(2 : ℚ_[ℓ]) * (q : ℚ_[ℓ]) := by
              simp
            rw [this, norm_mul, norm_neg, hn2, hnq, mul_one]
          have hnot12 : ¬ (‖f1‖ < 1 ∧ ‖f2‖ < 1) := by
            rintro ⟨hlt1, hlt2⟩
            have hdiff : f1 - f2 = (3 : ℚ_[ℓ]) * (q : ℚ_[ℓ]) := by
              dsimp [f1, f2]; simp; ring
            have hn_diff : ‖f1 - f2‖ = 1 := by rw [hdiff, norm_mul, hn3, hnq, mul_one]
            have hlt_diff : ‖f1 - f2‖ < 1 := by
              rw [sub_eq_add_neg]
              exact (Padic.nonarchimedean _ _).trans_lt (max_lt hlt1 (by rwa [norm_neg]))
            linarith
          have hnot13 : ¬ (‖f1‖ < 1 ∧ ‖f3‖ < 1) := by
            rintro ⟨hlt1, hlt3⟩
            have hdiff : f1 - f3 = (2 : ℚ_[ℓ]) ^ 2 * (q : ℚ_[ℓ]) := by
              dsimp [f1, f3]; simp; ring
            have hn_diff : ‖f1 - f3‖ = 1 := by rw [hdiff, norm_mul, norm_pow, hn2, hnq]; norm_num
            have hlt_diff : ‖f1 - f3‖ < 1 := by
              rw [sub_eq_add_neg]
              exact (Padic.nonarchimedean _ _).trans_lt (max_lt hlt1 (by rwa [norm_neg]))
            linarith
          have hnot23 : ¬ (‖f2‖ < 1 ∧ ‖f3‖ < 1) := by
            rintro ⟨hlt2, hlt3⟩
            have hdiff : f2 - f3 = (q : ℚ_[ℓ]) := by
              dsimp [f2, f3]; simp; ring
            have hn_diff : ‖f2 - f3‖ = 1 := by rw [hdiff, hnq]
            have hlt_diff : ‖f2 - f3‖ < 1 := by
              rw [sub_eq_add_neg]
              exact (Padic.nonarchimedean _ _).trans_lt (max_lt hlt2 (by rwa [norm_neg]))
            linarith
          have hev_prod : HasEvenPadicNorm ℓ (f1 * f2 * f3) :=
            hasEvenPadicNorm_of_norm_eq_sq hy_ne (by rw [← norm_pow, heq])
          have hev_f1 : HasEvenPadicNorm ℓ f1 := by
            rcases lt_or_eq_of_le hf1_le1 with hlt1 | heq1
            · have hn2_1 : ‖f2‖ = 1 :=
                le_antisymm hf2_le1 (not_lt.mp fun hlt2 ↦ hnot12 ⟨hlt1, hlt2⟩)
              have hn3_1 : ‖f3‖ = 1 :=
                le_antisymm hf3_le1 (not_lt.mp fun hlt3 ↦ hnot13 ⟨hlt1, hlt3⟩)
              refine hasEvenPadicNorm_of_norm_eq ?_ hev_prod
              rw [norm_mul, norm_mul, hn2_1, hn3_1, mul_one, mul_one]
            · exact hasEvenPadicNorm_of_norm_eq_one heq1
          have hev_f2 : HasEvenPadicNorm ℓ f2 := by
            rcases lt_or_eq_of_le hf2_le1 with hlt2 | heq2
            · have hn1_1 : ‖f1‖ = 1 :=
                le_antisymm hf1_le1 (not_lt.mp fun hlt1 ↦ hnot12 ⟨hlt1, hlt2⟩)
              have hn3_1 : ‖f3‖ = 1 :=
                le_antisymm hf3_le1 (not_lt.mp fun hlt3 ↦ hnot23 ⟨hlt2, hlt3⟩)
              refine hasEvenPadicNorm_of_norm_eq ?_ hev_prod
              rw [norm_mul, norm_mul, hn1_1, hn3_1, one_mul, mul_one]
            · exact hasEvenPadicNorm_of_norm_eq_one heq2
          exact hfinish _ _ hev_f1 hev_f2 h1 h2

/-- Every `2`-adic unit `u ∈ ℤ_[2]` (`‖(u : ℚ_[2])‖ = 1`) satisfies `u ^ 2 = 1 + 8 * s` for some
`s ∈ ℤ_[2]`. -/
theorem padicInt_two_unit_sq_eq_one_add_eight_mul :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∀ u : ℤ_[2], ‖(u : ℚ_[2])‖ = 1 → ∃ s : ℤ_[2], u ^ 2 = 1 + 8 * s := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro u hu
  rcases padicInt_two_dichotomy u with ⟨_, hlt⟩ | ⟨_, h1lt⟩
  · change ‖(u : ℚ_[2])‖ < 1 at hlt
    linarith
  · obtain ⟨t, ht⟩ := (PadicInt.norm_lt_one_iff_dvd (u - 1)).mp h1lt
    have hu_t : u = 1 + 2 * t := by linear_combination ht
    have htt1_lt : ‖t * (t + 1)‖ < 1 := by
      rcases padicInt_two_dichotomy t with ⟨_, ht_lt⟩ | ⟨_, ht1_lt⟩
      · obtain ⟨m, hm⟩ := (PadicInt.norm_lt_one_iff_dvd t).mp ht_lt
        exact (PadicInt.norm_lt_one_iff_dvd _).mpr ⟨m * (t + 1), by rw [hm]; ring⟩
      · have ht1_plus : ‖t + 1‖ < 1 := by
          obtain ⟨m, hm⟩ := (PadicInt.norm_lt_one_iff_dvd (t - 1)).mp ht1_lt
          refine (PadicInt.norm_lt_one_iff_dvd _).mpr ⟨m + 1, ?_⟩
          linear_combination hm
        obtain ⟨m, hm⟩ := (PadicInt.norm_lt_one_iff_dvd (t + 1)).mp ht1_plus
        exact (PadicInt.norm_lt_one_iff_dvd _).mpr ⟨t * m, by rw [hm]; ring⟩
    obtain ⟨s, hs⟩ := (PadicInt.norm_lt_one_iff_dvd (t * (t + 1))).mp htt1_lt
    refine ⟨s, ?_⟩
    rw [hu_t]
    linear_combination 4 * hs

/-- **No `4`-Divisible `x`-Coordinate on `(x024AlgTwist q)(ℚ_[2])` when `q % 8 = 5`**:
For every `2`-adic affine point `Point.some x y h` on `x024AlgTwist q` (`q % 8 = 5`),
`(4 : ℝ)⁻¹ < ‖x‖`. -/
theorem x024Twist_padic_two_norm_gt_quarter {q : ℕ} (hq8 : q % 8 = 5) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∀ {x y : ℚ_[2]}, ((x024AlgTwist q).toAffine.baseChange ℚ_[2]).Nonsingular x y →
      (4 : ℝ)⁻¹ < ‖x‖ := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnorm2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := Padic.norm_p (p := 2)
  have hnorm4 : ‖(4 : ℚ_[2])‖ = (4 : ℝ)⁻¹ := by
    have : (4 : ℚ_[2]) = (2 : ℚ_[2]) ^ 2 := by norm_num
    rw [this, norm_pow, hnorm2]; norm_num
  have hnorm8 : ‖(8 : ℚ_[2])‖ = (8 : ℝ)⁻¹ := by
    have : (8 : ℚ_[2]) = (2 : ℚ_[2]) ^ 3 := by norm_num
    rw [this, norm_pow, hnorm2]; norm_num
  have hq_odd : ¬ (2 ∣ q) := by omega
  have hnq : ‖(q : ℚ_[2])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd hq_odd
  intro x y h
  by_contra hnot
  have hx_le_q : ‖x‖ ≤ (4 : ℝ)⁻¹ := not_lt.mp hnot
  have hx4_le1 : ‖x / 4‖ ≤ 1 := by
    rw [norm_div, hnorm4]
    norm_num
    linarith
  let t : ℤ_[2] := ⟨x / 4, hx4_le1⟩
  have hx_eq : x = 4 * (t : ℚ_[2]) := by
    change x = 4 * (x / 4)
    ring
  have heq := (cubicTwoTorsionCurve_equation_iff (-2 * (q : ℚ)) (q : ℚ) (2 * (q : ℚ)) x y).mp h.1
  simp only [map_neg, map_mul, map_ofNat, map_natCast] at heq
  rw [hx_eq] at heq
  have hy_fac : y ^ 2 =
      4 * ((4 * (t : ℚ_[2]) ^ 2 - (q : ℚ_[2]) ^ 2) * (4 * (t : ℚ_[2]) - (q : ℚ_[2]))) := by
    linear_combination heq
  have hn_a : ‖4 * (t : ℚ_[2]) ^ 2 - (q : ℚ_[2]) ^ 2‖ = 1 := by
    have hlt : ‖4 * (t : ℚ_[2]) ^ 2‖ < ‖-((q : ℚ_[2]) ^ 2)‖ := by
      rw [norm_mul, hnorm4, norm_pow, norm_neg, norm_pow, hnq]
      have ht_le : ‖(t : ℚ_[2])‖ ≤ 1 := t.2
      have ht2_le : ‖(t : ℚ_[2])‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (t : ℚ_[2])]
      linarith
    rw [sub_eq_add_neg, add_comm]
    exact (padic_norm_add_eq_left_of_lt hlt).trans (by rw [norm_neg, norm_pow, hnq]; norm_num)
  have hn_b : ‖4 * (t : ℚ_[2]) - (q : ℚ_[2])‖ = 1 := by
    have hlt : ‖4 * (t : ℚ_[2])‖ < ‖-(q : ℚ_[2])‖ := by
      rw [norm_mul, hnorm4, norm_neg, hnq]
      have ht_le : ‖(t : ℚ_[2])‖ ≤ 1 := t.2
      linarith
    rw [sub_eq_add_neg, add_comm]
    exact (padic_norm_add_eq_left_of_lt hlt).trans (by rw [norm_neg, hnq])
  have hy2_norm : ‖y‖ ^ 2 = (4 : ℝ)⁻¹ := by
    have hn := congrArg norm hy_fac
    rw [norm_pow, norm_mul, norm_mul, hnorm4, hn_a, hn_b, mul_one, mul_one] at hn
    exact hn
  have hy_norm : ‖y‖ = (2 : ℝ)⁻¹ := by
    have hnonneg : 0 ≤ ‖y‖ := norm_nonneg y
    nlinarith
  have hw_norm : ‖y / 2‖ = 1 := by
    rw [norm_div, hy_norm, hnorm2]
    norm_num
  let w : ℤ_[2] := ⟨y / 2, hw_norm.le⟩
  have hw_unit : ‖(w : ℚ_[2])‖ = 1 := hw_norm
  obtain ⟨s, hs⟩ := padicInt_two_unit_sq_eq_one_add_eight_mul w hw_unit
  have hw_sq_int : w ^ 2 = (4 * t ^ 2 - (q : ℤ_[2]) ^ 2) * (4 * t - (q : ℤ_[2])) := by
    apply Subtype.ext
    push_cast
    change (y / 2) ^ 2 =
      (4 * (t : ℚ_[2]) ^ 2 - (q : ℚ_[2]) ^ 2) * (4 * (t : ℚ_[2]) - (q : ℚ_[2]))
    linear_combination (1 / 4 : ℚ_[2]) * hy_fac
  have hk_eq : (q : ℤ_[2]) = 8 * ((q / 8 : ℕ) : ℤ_[2]) + 5 := by
    have hnat : q = 8 * (q / 8) + 5 := by omega
    conv_lhs => rw [hnat]
    push_cast
    ring
  rw [hs, hk_eq] at hw_sq_int
  set k : ℤ_[2] := ((q / 8 : ℕ) : ℤ_[2])
  have h8_dvd_4 : ∃ R : ℤ_[2], (4 : ℤ_[2]) = 8 * R := by
    rcases padicInt_two_dichotomy t with ⟨_, ht_lt⟩ | ⟨_, ht1_lt⟩
    · obtain ⟨m, hm⟩ := (PadicInt.norm_lt_one_iff_dvd t).mp ht_lt
      rw [hm] at hw_sq_int
      exact ⟨s - (64 * k ^ 3 - 64 * k ^ 2 * m + 120 * k ^ 2 - 16 * k * m ^ 2 -
          80 * k * m + 75 * k + 16 * m ^ 3 - 10 * m ^ 2 - 25 * m + 15),
        by linear_combination -hw_sq_int⟩
    · obtain ⟨m, hm⟩ := (PadicInt.norm_lt_one_iff_dvd (t - 1)).mp ht1_lt
      have ht_m : t = 1 + 2 * m := by linear_combination hm
      rw [ht_m] at hw_sq_int
      exact ⟨s - (64 * k ^ 3 - 64 * k ^ 2 * m + 88 * k ^ 2 - 16 * k * m ^ 2 -
          96 * k * m + 31 * k + 16 * m ^ 3 + 14 * m ^ 2 - 23 * m + 2),
        by linear_combination -hw_sq_int⟩
  obtain ⟨R, hR⟩ := h8_dvd_4
  have hR_q : (4 : ℚ_[2]) = 8 * (R : ℚ_[2]) := congrArg Subtype.val hR
  have hn4 : ‖(4 : ℚ_[2])‖ ≤ (8 : ℝ)⁻¹ := by
    rw [hR_q, norm_mul, hnorm8]
    have hR_le : ‖(R : ℚ_[2])‖ ≤ 1 := R.2
    linarith
  rw [hnorm4] at hn4
  norm_num at hn4

/-- **`2`-Adic Local Constraints on `x024AlgTwist q` (`v = 2`, `q % 8 = 5`)**:
For every `2`-adic point `P ∈ (x024AlgTwist q)(ℚ_[2])` (`q % 8 = 5`), both squarefree integer
representatives `a, b` are odd (`¬ (2 ∣ a.natAbs)` and `¬ (2 ∣ b.natAbs)`), and `b ≠ -(q : ℤ)`. -/
theorem x024Twist_padic_two_constraints {q : ℕ} (hq8 : q % 8 = 5) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∀ (P : ((x024AlgTwist q).toAffine.baseChange ℚ_[2]).Point)
      {a b : ℤ} (ha : (a : ℚ) ≠ 0) (hb : (b : ℚ) ≠ 0)
      (ha_sqf : ¬ (2 ^ 2 ∣ a.natAbs)) (hb_sqf : ¬ (2 ^ 2 ∣ b.natAbs)),
      cubicClassicalKummer
        (x024Twist_h12 (by omega : 0 < q))
        (x024Twist_h23 (by omega : 0 < q))
        (x024Twist_h31 (by omega : 0 < q)) ℚ_[2] P =
        (mapFieldSquareClassHom (algebraMap ℚ ℚ_[2]) (fieldSquareClassOf ℚ ha),
         mapFieldSquareClassHom (algebraMap ℚ ℚ_[2]) (fieldSquareClassOf ℚ hb)) →
      ¬ (2 ∣ a.natAbs) ∧ ¬ (2 ∣ b.natAbs) ∧ b ≠ -(q : ℤ) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq : 0 < q := by omega
  have hnorm2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := Padic.norm_p (p := 2)
  have hnorm4 : ‖(4 : ℚ_[2])‖ = (4 : ℝ)⁻¹ := by
    have : (4 : ℚ_[2]) = (2 : ℚ_[2]) ^ 2 := by norm_num
    rw [this, norm_pow, hnorm2]; norm_num
  have hq_odd : ¬ (2 ∣ q) := by omega
  have h3_odd : ¬ (2 ∣ 3) := by decide
  have hnq : ‖(q : ℚ_[2])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd hq_odd
  have hn3 : ‖(3 : ℚ_[2])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd h3_odd
  have hk_eq : (q : ℤ_[2]) = 8 * ((q / 8 : ℕ) : ℤ_[2]) + 5 := by
    have hnat : q = 8 * (q / 8) + 5 := by omega
    conv_lhs => rw [hnat]
    push_cast; ring
  intro P a b ha hb ha_sqf hb_sqf hmatch
  have ha_p_ne : algebraMap ℚ ℚ_[2] (a : ℚ) ≠ 0 :=
    fun h ↦ ha ((map_eq_zero (algebraMap ℚ ℚ_[2])).mp h)
  have hb_p_ne : algebraMap ℚ ℚ_[2] (b : ℚ) ≠ 0 :=
    fun h ↦ hb ((map_eq_zero (algebraMap ℚ ℚ_[2])).mp h)
  have h1 := (congrArg Prod.fst hmatch).trans (mapFieldSquareClassHom_of (algebraMap ℚ ℚ_[2]) ha)
  have h2 := (congrArg Prod.snd hmatch).trans (mapFieldSquareClassHom_of (algebraMap ℚ ℚ_[2]) hb)
  -- Master closer: whenever `[c₁] = [a]` with `HasEvenPadicNorm 2 c₁` and `[1 + 4 * δ₀] = [b]`
  -- for some `δ₀ : ℤ_[2]`, all three conclusions hold!
  have hclose : ∀ (c₁ : ℚ_[2]) (hc₁ : c₁ ≠ 0) (δ₀ : ℤ_[2]),
      HasEvenPadicNorm 2 c₁ →
      fieldSquareClassOf ℚ_[2] hc₁ = fieldSquareClassOf ℚ_[2] ha_p_ne →
      (∃ (hc₂ : (1 + 4 * (δ₀ : ℚ_[2])) ≠ 0),
        fieldSquareClassOf ℚ_[2] hc₂ = fieldSquareClassOf ℚ_[2] hb_p_ne) →
      ¬ (2 ∣ a.natAbs) ∧ ¬ (2 ∣ b.natAbs) ∧ b ≠ -(q : ℤ) := by
    intro c₁ hc₁ δ₀ hev₁ heq₁ ⟨hc₂, heq₂⟩
    have hn_c₂ : ‖1 + 4 * (δ₀ : ℚ_[2])‖ = 1 := by
      have hlt : ‖4 * (δ₀ : ℚ_[2])‖ < ‖(1 : ℚ_[2])‖ := by
        rw [norm_mul, hnorm4, norm_one]
        have : ‖(δ₀ : ℚ_[2])‖ ≤ 1 := δ₀.2
        linarith
      exact (padic_norm_add_eq_left_of_lt hlt).trans norm_one
    have hea : HasEvenPadicNorm 2 (a : ℚ_[2]) := by
      have : algebraMap ℚ ℚ_[2] (a : ℚ) = (a : ℚ_[2]) := by simp
      rw [← this]
      exact (hasEvenPadicNorm_iff_of_fieldSquareClassOf_eq hc₁ ha_p_ne heq₁).mp hev₁
    have heb : HasEvenPadicNorm 2 (b : ℚ_[2]) := by
      have : algebraMap ℚ ℚ_[2] (b : ℚ) = (b : ℚ_[2]) := by simp
      rw [← this]
      exact (hasEvenPadicNorm_iff_of_fieldSquareClassOf_eq hc₂ hb_p_ne heq₂).mp
        (hasEvenPadicNorm_of_norm_eq_one hn_c₂)
    refine ⟨not_dvd_natAbs_of_hasEvenPadicNorm ha_sqf hea,
      not_dvd_natAbs_of_hasEvenPadicNorm hb_sqf heb, ?_⟩
    intro hb_negq
    obtain ⟨r, hr_ne, hcr⟩ := (fieldSquareClassOf_eq_iff hc₂ hb_p_ne).mp heq₂
    have hb_cast : algebraMap ℚ ℚ_[2] (b : ℚ) = -(q : ℚ_[2]) := by
      rw [hb_negq]; push_cast; rfl
    rw [hb_cast] at hcr
    have hr_norm1 : ‖r‖ = 1 := by
      have hn := congrArg norm hcr
      rw [hn_c₂, norm_mul, norm_neg, hnq, one_mul, norm_pow] at hn
      nlinarith [norm_nonneg r]
    let r₀ : ℤ_[2] := ⟨r, hr_norm1.le⟩
    obtain ⟨sr, hsr⟩ := padicInt_two_unit_sq_eq_one_add_eight_mul r₀ hr_norm1
    have hint : (1 : ℤ_[2]) + 4 * δ₀ = -(q : ℤ_[2]) * r₀ ^ 2 := by
      apply Subtype.ext
      push_cast
      exact hcr
    rw [hsr, hk_eq] at hint
    set k : ℤ_[2] := ((q / 8 : ℕ) : ℤ_[2])
    let M₀ : ℤ_[2] := -1 - δ₀ - 2 * k - 16 * k * sr - 10 * sr
    have h2_eq_4 : (2 : ℤ_[2]) = 4 * M₀ := by
      dsimp [M₀]; linear_combination hint
    have h2_q : (2 : ℚ_[2]) = 4 * (M₀ : ℚ_[2]) := congrArg Subtype.val h2_eq_4
    have hn2_le : ‖(2 : ℚ_[2])‖ ≤ (4 : ℝ)⁻¹ := by
      rw [h2_q, norm_mul, hnorm4]
      have hle : ‖(M₀ : ℚ_[2])‖ ≤ 1 := M₀.2
      linarith
    rw [hnorm2] at hn2_le
    norm_num at hn2_le
  have h14_ne : ∀ δ₀ : ℤ_[2], (1 + 4 * (δ₀ : ℚ_[2])) ≠ 0 := by
    intro δ₀ h0
    have hlt : ‖4 * (δ₀ : ℚ_[2])‖ < ‖(1 : ℚ_[2])‖ := by
      rw [norm_mul, hnorm4, norm_one]; linarith [show ‖(δ₀ : ℚ_[2])‖ ≤ 1 from δ₀.2]
    have hn1 : ‖1 + 4 * (δ₀ : ℚ_[2])‖ = 1 :=
      (padic_norm_add_eq_left_of_lt hlt).trans norm_one
    rw [h0, norm_zero] at hn1; norm_num at hn1
  set k : ℤ_[2] := ((q / 8 : ℕ) : ℤ_[2])
  have hq_cast : (q : ℚ_[2]) = 8 * (k : ℚ_[2]) + 5 := congrArg Subtype.val hk_eq
  rcases P with _ | @⟨x, y, h⟩
  · dsimp [cubicClassicalKummer] at h1 h2
    rw [← fieldSquareClassOf_one ℚ_[2]] at h1 h2
    refine hclose 1 one_ne_zero 0 (hasEvenPadicNorm_of_norm_eq_one norm_one) h1
      ⟨h14_ne 0, ?_⟩
    rw [← h2, fieldSquareClassOf_eq_iff]
    exact ⟨1, one_ne_zero, by simp⟩
  · dsimp [cubicClassicalKummer] at h1 h2
    split_ifs at h1 h2 with hx1 hx2
    · -- `(-2q, 0)`: `c₁ = 12 q²`, `c₂ = -3 q = 1 + 4 * (-6 k - 4)`
      have hc₁_ev : HasEvenPadicNorm 2
          (algebraMap ℚ ℚ_[2] (-2 * (q : ℚ) - (q : ℚ)) *
           algebraMap ℚ ℚ_[2] (-2 * (q : ℚ) - 2 * (q : ℚ))) := by
        have : algebraMap ℚ ℚ_[2] (-2 * (q : ℚ) - (q : ℚ)) *
            algebraMap ℚ ℚ_[2] (-2 * (q : ℚ) - 2 * (q : ℚ)) =
            (3 : ℚ_[2]) * (2 * (q : ℚ_[2])) ^ 2 := by simp; ring
        refine ⟨-1, ?_⟩
        rw [this, norm_mul, hn3, one_mul, norm_pow, norm_mul, hnorm2, hnq, mul_one]
        norm_num
      refine hclose _ _ (-6 * k - 4) hc₁_ev h1 ⟨h14_ne _, ?_⟩
      rw [← h2, fieldSquareClassOf_eq_iff]
      refine ⟨1, one_ne_zero, ?_⟩
      change 1 + 4 * (-6 * (k : ℚ_[2]) - 4) =
        algebraMap ℚ ℚ_[2] (-2 * (q : ℚ) - (q : ℚ)) * 1 ^ 2
      simp only [map_sub, map_neg, map_mul, map_ofNat, map_natCast]
      rw [hq_cast]; ring
    · -- `(q, 0)`: `c₁ = 3 q`, `c₂ = -3 q² ~ 1 + 4 * (-1)`
      have hc₁_norm : ‖algebraMap ℚ ℚ_[2] ((q : ℚ) - -2 * (q : ℚ))‖ = 1 := by
        have : algebraMap ℚ ℚ_[2] ((q : ℚ) - -2 * (q : ℚ)) = (3 : ℚ_[2]) * (q : ℚ_[2]) := by
          simp; ring
        rw [this, norm_mul, hn3, hnq, mul_one]
      refine hclose _ _ (-1) (hasEvenPadicNorm_of_norm_eq_one hc₁_norm) h1 ⟨h14_ne _, ?_⟩
      rw [← h2, fieldSquareClassOf_eq_iff]
      have hq_p_ne : (q : ℚ_[2]) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnq; norm_num at hnq
      refine ⟨((q : ℚ_[2]))⁻¹, inv_ne_zero hq_p_ne, ?_⟩
      change 1 + 4 * (-1 : ℚ_[2]) = _; simp only [map_sub, map_neg, map_mul, map_ofNat, map_natCast]; field_simp [hq_p_ne]; ring
    · by_cases hx3 : x = algebraMap ℚ ℚ_[2] (2 * (q : ℚ))
      · -- `(2q, 0)`: `c₁ = 4 q`, `c₂ = q = 1 + 4 * (2 k + 1)`
        have hc₁_ev : HasEvenPadicNorm 2 (x - algebraMap ℚ ℚ_[2] (-2 * (q : ℚ))) := by
          rw [hx3]
          have : algebraMap ℚ ℚ_[2] (2 * (q : ℚ)) - algebraMap ℚ ℚ_[2] (-2 * (q : ℚ)) =
              (4 : ℚ_[2]) * (q : ℚ_[2]) := by simp; ring
          refine ⟨-1, ?_⟩
          rw [this, norm_mul, hnorm4, hnq, mul_one]; norm_num
        refine hclose _ _ (2 * k + 1) hc₁_ev h1 ⟨h14_ne _, ?_⟩
        rw [← h2, fieldSquareClassOf_eq_iff]
        refine ⟨1, one_ne_zero, ?_⟩
        rw [hx3]
        change 1 + 4 * (2 * (k : ℚ_[2]) + 1) =
          (algebraMap ℚ ℚ_[2] (2 * (q : ℚ)) - algebraMap ℚ ℚ_[2] (q : ℚ)) * 1 ^ 2
        simp only [map_mul, map_ofNat, map_natCast]
        rw [hq_cast]; ring
      · -- General affine `(x, y)` with `y ≠ 0` and `(4 : ℝ)⁻¹ < ‖x‖`:
        have hx_gt_q : (4 : ℝ)⁻¹ < ‖x‖ := x024Twist_padic_two_norm_gt_quarter hq8 h
        have heq :=
          (cubicTwoTorsionCurve_equation_iff (-2 * (q : ℚ)) (q : ℚ) (2 * (q : ℚ)) x y).mp h.1
        have hf1_ne : x - algebraMap ℚ ℚ_[2] (-2 * (q : ℚ)) ≠ 0 := sub_ne_zero.mpr hx1
        have hf2_ne : x - algebraMap ℚ ℚ_[2] (q : ℚ) ≠ 0 := sub_ne_zero.mpr hx2
        have hf3_ne : x - algebraMap ℚ ℚ_[2] (2 * (q : ℚ)) ≠ 0 := sub_ne_zero.mpr hx3
        have hy_ne : y ≠ 0 := by
          intro hy0; rw [hy0, zero_pow two_ne_zero] at heq
          exact mul_ne_zero (mul_ne_zero hf1_ne hf2_ne) hf3_ne heq.symm
        have hx_ne : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx_gt_q; norm_num at hx_gt_q
        by_cases hx_gt1 : 1 < ‖x‖
        · -- Subcase `1 < ‖x‖`:
          have hne1 : ‖algebraMap ℚ ℚ_[2] (-2 * (q : ℚ))‖ < ‖x‖ := by
            have : algebraMap ℚ ℚ_[2] (-2 * (q : ℚ)) = -(2 : ℚ_[2]) * (q : ℚ_[2]) := by
              simp
            rw [this, norm_mul, norm_neg, hnorm2, hnq]; linarith
          have hne2 : ‖algebraMap ℚ ℚ_[2] (q : ℚ)‖ < ‖x‖ := by
            have : algebraMap ℚ ℚ_[2] (q : ℚ) = (q : ℚ_[2]) := by simp
            rw [this, hnq]; exact hx_gt1
          have hne3 : ‖algebraMap ℚ ℚ_[2] (2 * (q : ℚ))‖ < ‖x‖ := by
            have : algebraMap ℚ ℚ_[2] (2 * (q : ℚ)) = (2 : ℚ_[2]) * (q : ℚ_[2]) := by
              simp
            rw [this, norm_mul, hnorm2, hnq]; linarith
          have hn_f1 : ‖x - algebraMap ℚ ℚ_[2] (-2 * (q : ℚ))‖ = ‖x‖ := by
            rw [sub_eq_add_neg]; exact padic_norm_add_eq_left_of_lt (by simpa using hne1)
          have hn_f2 : ‖x - algebraMap ℚ ℚ_[2] (q : ℚ)‖ = ‖x‖ := by
            rw [sub_eq_add_neg]; exact padic_norm_add_eq_left_of_lt (by simpa using hne2)
          have hn_f3 : ‖x - algebraMap ℚ ℚ_[2] (2 * (q : ℚ))‖ = ‖x‖ := by
            rw [sub_eq_add_neg]; exact padic_norm_add_eq_left_of_lt (by simpa using hne3)
          have hy2_norm : ‖y‖ ^ 2 = ‖x‖ ^ 3 := by
            have hn := congrArg norm heq
            rw [norm_pow, norm_mul, norm_mul, hn_f1, hn_f2, hn_f3] at hn
            linarith [show ‖x‖ * ‖x‖ * ‖x‖ = ‖x‖ ^ 3 by ring]
          have hev_f1 := hasEvenPadicNorm_of_norm_eq hn_f1.symm
            (hasEvenPadicNorm_of_norm_cube_eq_sq hx_ne hy_ne hy2_norm)
          have hqx_le1 : ‖-((q : ℚ_[2]) / x) ^ 2‖ ≤ 1 := by
            rw [norm_neg, norm_pow, norm_div, hnq]
            have hinv : (1 / ‖x‖) < 1 := (div_lt_one (by linarith)).mpr hx_gt1
            nlinarith [div_nonneg zero_le_one (norm_nonneg x)]
          let δ₀ : ℤ_[2] := ⟨-((q : ℚ_[2]) / x) ^ 2, hqx_le1⟩
          refine hclose _ _ δ₀ hev_f1 h1 ⟨h14_ne δ₀, ?_⟩
          rw [← h2, fieldSquareClassOf_eq_iff]
          have hf2_ne' : x - (q : ℚ_[2]) ≠ 0 := by simpa using hf2_ne
          refine ⟨y / (x * (x - (q : ℚ_[2]))), div_ne_zero hy_ne (mul_ne_zero hx_ne hf2_ne'), ?_⟩
          dsimp [δ₀]
          simp only [map_neg, map_mul, map_ofNat, map_natCast] at heq ⊢
          field_simp [hx_ne, hf2_ne']
          linear_combination -heq
        · -- Now `‖x‖ ≤ 1` and `(4 : ℝ)⁻¹ < ‖x‖`, so either `‖x‖ = 1` or `‖x‖ = 1/2`:
          have hx_le1 : ‖x‖ ≤ 1 := not_lt.mp hx_gt1
          by_cases hx_lt1 : ‖x‖ < 1
          · -- Subcase `‖x‖ < 1` (`‖x‖ = 1/2`, `x = 2 * u` with `‖u‖ = 1`):
            have hx_le_half : ‖x‖ ≤ (2 : ℝ)⁻¹ :=
              padic_norm_le_inv_p_of_lt_one (by simpa using hx_lt1)
            have hu_norm : ‖x / 2‖ = 1 := by
              apply le_antisymm
              · rw [norm_div, hnorm2]; norm_num; linarith
              · by_contra hlt1
                have hu_lt : ‖x / 2‖ < 1 := not_le.mp hlt1
                have hu_half : ‖x / 2‖ ≤ (2 : ℝ)⁻¹ :=
                  padic_norm_le_inv_p_of_lt_one (by simpa using hu_lt)
                rw [norm_div, hnorm2] at hu_half
                norm_num at hu_half
                linarith
            let u : ℤ_[2] := ⟨x / 2, hu_norm.le⟩
            have hx_u : x = 2 * (u : ℚ_[2]) := by change x = 2 * (x / 2); ring
            have hn_f2 : ‖x - algebraMap ℚ ℚ_[2] (q : ℚ)‖ = 1 := by
              have hlt : ‖x‖ < ‖-algebraMap ℚ ℚ_[2] (q : ℚ)‖ := by
                have : -algebraMap ℚ ℚ_[2] (q : ℚ) = -(q : ℚ_[2]) := by simp
                rw [this, norm_neg, hnq]; exact hx_lt1
              rw [sub_eq_add_neg, add_comm]
              exact (padic_norm_add_eq_left_of_lt hlt).trans
                (by simp only [map_natCast, norm_neg, hnq])
            -- Check `HasEvenPadicNorm 2 (x + 2 q)`:
            set f1 := x - algebraMap ℚ ℚ_[2] (-2 * (q : ℚ))
            set f2 := x - algebraMap ℚ ℚ_[2] (q : ℚ)
            set f3 := x - algebraMap ℚ ℚ_[2] (2 * (q : ℚ))
            have huq_plus : ‖(u : ℚ_[2]) + (q : ℚ_[2])‖ < 1 := by
              rcases padicInt_two_dichotomy (u + (q : ℤ_[2])) with ⟨_, hlt⟩ | ⟨_, h1lt⟩
              · simpa using hlt
              · exfalso
                obtain ⟨m1, hm1⟩ := (PadicInt.norm_lt_one_iff_dvd ((u + (q : ℤ_[2])) - 1)).mp h1lt
                rcases padicInt_two_dichotomy u with ⟨_, hu0⟩ | ⟨_, hu1⟩
                · change ‖(u : ℚ_[2])‖ < 1 at hu0; linarith
                · obtain ⟨mu, hmu⟩ := (PadicInt.norm_lt_one_iff_dvd (u - 1)).mp hu1
                  let M₁ : ℤ_[2] := m1 - mu - 4 * k - 2
                  have h1_dvd2 : (1 : ℤ_[2]) = 2 * M₁ := by
                    dsimp [M₁]; rw [hk_eq] at hm1
                    norm_num at hm1 hmu ⊢
                    linear_combination hm1 - hmu
                  have h1_q : (1 : ℚ_[2]) = 2 * (M₁ : ℚ_[2]) := congrArg Subtype.val h1_dvd2
                  have hn1 : ‖(1 : ℚ_[2])‖ ≤ (2 : ℝ)⁻¹ := by
                    rw [h1_q, norm_mul, hnorm2]
                    linarith [show ‖(M₁ : ℚ_[2])‖ ≤ 1 from M₁.2]
                  rw [norm_one] at hn1; norm_num at hn1
            have huq_minus : ‖(u : ℚ_[2]) - (q : ℚ_[2])‖ < 1 := by
              have hrew : (u : ℚ_[2]) - (q : ℚ_[2]) = ((u : ℚ_[2]) + (q : ℚ_[2])) + (-2 * (q : ℚ_[2])) := by
                ring
              rw [hrew]
              have h2q : ‖-2 * (q : ℚ_[2])‖ < 1 := by
                rw [norm_mul, norm_neg, hnorm2, hnq]; norm_num
              exact (Padic.nonarchimedean _ _).trans_lt (max_lt huq_plus h2q)
            have hf1_le_q : ‖f1‖ ≤ (4 : ℝ)⁻¹ := by
              have : f1 = 2 * ((u : ℚ_[2]) + (q : ℚ_[2])) := by
                dsimp [f1]; rw [hx_u]; simp; ring
              rw [this, norm_mul, hnorm2]
              have hle : ‖(u : ℚ_[2]) + (q : ℚ_[2])‖ ≤ (2 : ℝ)⁻¹ :=
                padic_norm_le_inv_p_of_lt_one huq_plus
              linarith
            have hf3_le_q : ‖f3‖ ≤ (4 : ℝ)⁻¹ := by
              have : f3 = 2 * ((u : ℚ_[2]) - (q : ℚ_[2])) := by
                dsimp [f3]; rw [hx_u]; simp; ring
              rw [this, norm_mul, hnorm2]
              have hle : ‖(u : ℚ_[2]) - (q : ℚ_[2])‖ ≤ (2 : ℝ)⁻¹ :=
                padic_norm_le_inv_p_of_lt_one huq_minus
              linarith
            have hev_f13 : HasEvenPadicNorm 2 (f1 * f3) := by
              refine hasEvenPadicNorm_of_norm_eq ?_
                (hasEvenPadicNorm_of_norm_eq_sq hy_ne (by rw [← norm_pow, heq]))
              rw [norm_mul, norm_mul, hn_f2, mul_one, norm_mul]
            have hev_f1 : HasEvenPadicNorm 2 f1 := by
              rcases lt_or_eq_of_le hf1_le_q with hf1_lt | hf1_eq
              · have hf3_eq : ‖f3‖ = (4 : ℝ)⁻¹ := by
                  have hdiff : f1 - f3 = (4 : ℚ_[2]) * (q : ℚ_[2]) := by
                    dsimp [f1, f3]; simp; ring
                  have hn_diff : ‖f1 - f3‖ = (4 : ℝ)⁻¹ := by
                    rw [hdiff, norm_mul, hnorm4, hnq, mul_one]
                  rcases lt_or_eq_of_le hf3_le_q with hf3_lt | hf3_eq'
                  · exfalso
                    have hlt_d : ‖f1 - f3‖ < (4 : ℝ)⁻¹ := by
                      rw [sub_eq_add_neg]
                      exact (Padic.nonarchimedean _ _).trans_lt
                        (max_lt hf1_lt (by rwa [norm_neg]))
                    linarith
                  · exact hf3_eq'
                have hev_f3 : HasEvenPadicNorm 2 f3 := ⟨-1, by rw [hf3_eq]; norm_num⟩
                exact hasEvenPadicNorm_of_mul_left hf3_ne hev_f3 (by rwa [mul_comm])
              · exact ⟨-1, by rw [hf1_eq]; norm_num⟩
            rcases padicInt_two_dichotomy u with ⟨_, hu0⟩ | ⟨_, hu1⟩
            · change ‖(u : ℚ_[2])‖ < 1 at hu0; linarith
            · obtain ⟨t, ht⟩ := (PadicInt.norm_lt_one_iff_dvd (u - 1)).mp hu1
              have hu_t : (u : ℚ_[2]) = 1 + 2 * (t : ℚ_[2]) := by
                have ht' : u = 1 + 2 * t := by norm_num at ht ⊢; linear_combination ht
                exact congrArg Subtype.val ht'
              refine hclose _ _ (t - 2 * k - 1) hev_f1 h1 ⟨h14_ne _, ?_⟩
              rw [← h2, fieldSquareClassOf_eq_iff]
              refine ⟨1, one_ne_zero, ?_⟩
              change 1 + 4 * ((t : ℚ_[2]) - 2 * (k : ℚ_[2]) - 1) =
                (x - algebraMap ℚ ℚ_[2] (q : ℚ)) * 1 ^ 2
              simp only [map_natCast]
              rw [hx_u, hu_t, hq_cast]; ring
          · -- Subcase `‖x‖ = 1`:
            have hx_eq1 : ‖x‖ = 1 := le_antisymm hx_le1 (not_lt.mp hx_lt1)
            have hn_f1 : ‖x - algebraMap ℚ ℚ_[2] (-2 * (q : ℚ))‖ = 1 := by
              have hlt : ‖-algebraMap ℚ ℚ_[2] (-2 * (q : ℚ))‖ < ‖x‖ := by
                have : -algebraMap ℚ ℚ_[2] (-2 * (q : ℚ)) = (2 : ℚ_[2]) * (q : ℚ_[2]) := by
                  simp
                rw [this, norm_mul, hnorm2, hnq, hx_eq1]; norm_num
              rw [sub_eq_add_neg]
              exact (padic_norm_add_eq_left_of_lt hlt).trans hx_eq1
            let x₀ : ℤ_[2] := ⟨x, hx_eq1.le⟩
            obtain ⟨sx, hsx⟩ := padicInt_two_unit_sq_eq_one_add_eight_mul x₀ hx_eq1
            have hsx_q : x ^ 2 = 1 + 8 * (sx : ℚ_[2]) := congrArg Subtype.val hsx
            refine hclose _ _ (2 * sx - (q : ℤ_[2]) ^ 2)
              (hasEvenPadicNorm_of_norm_eq_one hn_f1) h1 ⟨h14_ne _, ?_⟩
            rw [← h2, fieldSquareClassOf_eq_iff]
            have hf2_ne' : x - (q : ℚ_[2]) ≠ 0 := by simpa using hf2_ne
            refine ⟨y / (x - (q : ℚ_[2])), div_ne_zero hy_ne hf2_ne', ?_⟩
            change 1 + 4 * (2 * (sx : ℚ_[2]) - (q : ℚ_[2]) ^ 2) =
              (x - algebraMap ℚ ℚ_[2] (q : ℚ)) * (y / (x - (q : ℚ_[2]))) ^ 2
            simp only [map_neg, map_mul, map_ofNat, map_natCast] at heq ⊢
            field_simp [hf2_ne']
            linear_combination -heq - (x - (q : ℚ_[2])) * hsx_q

/-- **`3`-Adic Local Elimination on `x024AlgTwist q` (`v = 3`, `q % 3 = 2`, when `a' = 1`)**:
Whenever `b.natAbs ∈ {1, 3, q, 3 * q}`, `b ≠ -(q : ℤ)`, and `(1, [b])` is the `3`-adic
`cubicClassicalKummer` image of a point `P ∈ (x024AlgTwist q)(ℚ_[3])` (`q` prime, `q % 3 = 2`),
we must have `b = 1`. -/
theorem x024Twist_padic_three_elim {q : ℕ} [hq : Fact q.Prime] (hq3 : q % 3 = 2) :
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∀ (P : ((x024AlgTwist q).toAffine.baseChange ℚ_[3]).Point)
      {b : ℤ} (hb : (b : ℚ) ≠ 0),
      (b.natAbs = 1 ∨ b.natAbs = 3 ∨ b.natAbs = q ∨ b.natAbs = 3 * q) →
      b ≠ -(q : ℤ) →
      cubicClassicalKummer
        (x024Twist_h12 hq.1.pos)
        (x024Twist_h23 hq.1.pos)
        (x024Twist_h31 hq.1.pos) ℚ_[3] P =
        (mapFieldSquareClassHom (algebraMap ℚ ℚ_[3])
           (fieldSquareClassOf ℚ (one_ne_zero : (1 : ℚ) ≠ 0)),
         mapFieldSquareClassHom (algebraMap ℚ ℚ_[3]) (fieldSquareClassOf ℚ hb)) →
      b = 1 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hnorm3 : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := Padic.norm_p (p := 3)
  have h2_nd : ¬ (3 ∣ 2) := by decide
  have hq_nd : ¬ (3 ∣ q) := by omega
  have hn2 : ‖(2 : ℚ_[3])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd h2_nd
  have hnq : ‖(q : ℚ_[3])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd hq_nd
  have hq_mod3 : (q : ZMod 3) = 2 := by
    have hnat : q = 3 * (q / 3) + 2 := by omega
    conv_lhs => rw [hnat]
    push_cast
    have h3z : (3 : ZMod 3) = 0 := rfl
    rw [h3z, zero_mul, zero_add]
  have hnot_sq_2_zmod3 : ∀ z : ZMod 3, z ^ 2 ≠ 2 := by decide
  have hnot_sq_neg1_zmod3 : ∀ z : ZMod 3, z ^ 2 ≠ -1 := by decide
  have htoZMod_zero : ∀ z₀ : ℤ_[3], ‖(z₀ : ℚ_[3])‖ < 1 → PadicInt.toZMod z₀ = 0 := by
    intro z₀ hz₀
    obtain ⟨t, ht⟩ := (PadicInt.norm_lt_one_iff_dvd z₀).mp hz₀
    have hm := congrArg (PadicInt.toZMod (p := 3)) ht
    rw [map_mul, map_natCast, CharP.cast_eq_zero (ZMod 3) 3, zero_mul] at hm
    exact hm
  have hnot_even_3 : ∀ c : ℚ_[3], ‖c‖ = (3 : ℝ)⁻¹ → ¬ HasEvenPadicNorm 3 c := by
    rintro c hc ⟨m, hm⟩
    rw [hc] at hm
    have hinv : (3 : ℝ)⁻¹ = (3 : ℝ) ^ (-1 : ℤ) := by norm_num
    rw [hinv] at hm
    have hexp : (-1 : ℤ) = 2 * m := (zpow_right_inj₀ (by norm_num) (by norm_num)).mp hm
    omega
  intro P b hb hb_cases hb_ne_negq hmatch
  have hb_p_ne : algebraMap ℚ ℚ_[3] (b : ℚ) ≠ 0 :=
    fun h ↦ hb ((map_eq_zero (algebraMap ℚ ℚ_[3])).mp h)
  have h1 := (congrArg Prod.fst hmatch).trans
    (mapFieldSquareClassHom_of (algebraMap ℚ ℚ_[3]) (one_ne_zero : (1 : ℚ) ≠ 0))
  have h2 := (congrArg Prod.snd hmatch).trans
    (mapFieldSquareClassHom_of (algebraMap ℚ ℚ_[3]) hb)
  have helim_unit1 : ∀ (δ : ℚ_[3]), ‖δ‖ < 1 →
      (∃ hc : (1 + δ) ≠ 0,
        fieldSquareClassOf ℚ_[3] hc = fieldSquareClassOf ℚ_[3] hb_p_ne) →
      b = 1 := by
    intro δ hδ_lt ⟨hc, heq⟩
    have hc_norm : ‖1 + δ‖ = 1 :=
      (padic_norm_add_eq_left_of_lt (by simpa using hδ_lt)).trans norm_one
    have heb : HasEvenPadicNorm 3 (b : ℚ_[3]) := by
      have : algebraMap ℚ ℚ_[3] (b : ℚ) = (b : ℚ_[3]) := by simp
      rw [← this]
      exact (hasEvenPadicNorm_iff_of_fieldSquareClassOf_eq hc hb_p_ne heq).mp
        (hasEvenPadicNorm_of_norm_eq_one hc_norm)
    have hnot3_b : ¬ (3 ∣ b.natAbs) := by
      refine not_dvd_natAbs_of_hasEvenPadicNorm ?_ heb
      rcases hb_cases with h_1 | h_3 | h_q | h_3q
      · rw [h_1]; decide
      · rw [h_3]; decide
      · rw [h_q]
        intro hd; exact hq_nd ( dvd_trans (by decide : 3 ∣ 3 ^ 2) hd )
      · rw [h_3q]
        intro hd
        obtain ⟨m, hm⟩ := hd
        have : 3 ∣ q := ⟨m, by omega⟩
        exact hq_nd this
    have hb_1_or_q : b.natAbs = 1 ∨ b.natAbs = q := by
      rcases hb_cases with h_1 | h_3 | h_q | h_3q
      · exact Or.inl h_1
      · exact absurd (by rw [h_3] : 3 ∣ b.natAbs) hnot3_b
      · exact Or.inr h_q
      · exact absurd (⟨q, h_3q⟩ : 3 ∣ b.natAbs) hnot3_b
    obtain ⟨w, hw_ne, hcw⟩ := (fieldSquareClassOf_eq_iff hc hb_p_ne).mp heq
    have hb_norm1 : ‖algebraMap ℚ ℚ_[3] (b : ℚ)‖ = 1 := by
      have hcast : algebraMap ℚ ℚ_[3] (b : ℚ) = (b : ℚ_[3]) := by simp
      rw [hcast]
      rcases Int.natAbs_eq b with hpos | hneg
      · rw [hpos, Int.cast_natCast]
        rcases hb_1_or_q with h_1 | h_q
        · rw [h_1]; simp
        · rw [h_q]; exact hnq
      · rw [hneg, Int.cast_neg, norm_neg, Int.cast_natCast]
        rcases hb_1_or_q with h_1 | h_q
        · rw [h_1]; simp
        · rw [h_q]; exact hnq
    have hw_norm1 : ‖w‖ = 1 := by
      have hn := congrArg norm hcw
      rw [hc_norm, norm_mul, hb_norm1, one_mul, norm_pow] at hn
      nlinarith [norm_nonneg w]
    let δ₀ : ℤ_[3] := ⟨δ, hδ_lt.le⟩
    let w₀ : ℤ_[3] := ⟨w, hw_norm1.le⟩
    have hint : (1 : ℤ_[3]) + δ₀ = (b : ℤ_[3]) * w₀ ^ 2 := by
      apply Subtype.ext
      push_cast
      simpa using hcw
    have hm := congrArg (PadicInt.toZMod (p := 3)) hint
    rw [map_add, map_one, htoZMod_zero δ₀ hδ_lt, add_zero, map_mul, map_intCast, map_pow] at hm
    rcases hb_1_or_q with hb1 | hbq
    · rcases Int.natAbs_eq_iff.mp hb1 with rfl | rfl
      · rfl
      · exfalso
        push_cast at hm
        have hsq : (PadicInt.toZMod w₀) ^ 2 = -1 := by linear_combination hm
        exact hnot_sq_neg1_zmod3 _ hsq
    · rcases Int.natAbs_eq_iff.mp hbq with hbp | hbn
      · exfalso
        rw [hbp, Int.cast_natCast, hq_mod3] at hm
        have hsq : (2 * PadicInt.toZMod w₀) ^ 2 = 2 := by
          have h4 : (4 : ZMod 3) = 1 := rfl
          calc (2 * PadicInt.toZMod w₀) ^ 2
              = 2 * (2 * (PadicInt.toZMod w₀) ^ 2) := by ring
            _ = 2 * 1 := by rw [← hm]
            _ = 2 := mul_one 2
        exact hnot_sq_2_zmod3 _ hsq
      · exact absurd hbn hb_ne_negq
  rcases P with _ | @⟨x, y, h⟩
  · dsimp [cubicClassicalKummer] at h2
    rw [← fieldSquareClassOf_one ℚ_[3]] at h2
    refine helim_unit1 0 (by simp) ⟨by norm_num, ?_⟩
    simpa using h2
  · dsimp [cubicClassicalKummer] at h1 h2
    split_ifs at h1 h2 with hx1 hx2
    · -- `(-2q, 0)`: `c₁ = 12 q²` has `3`-adic norm `1/3` (odd!), contradicting `[c₁] = [1]`!
      exfalso
      have hn_c1 : ‖algebraMap ℚ ℚ_[3] (-2 * (q : ℚ) - (q : ℚ)) *
          algebraMap ℚ ℚ_[3] (-2 * (q : ℚ) - 2 * (q : ℚ))‖ = (3 : ℝ)⁻¹ := by
        have : algebraMap ℚ ℚ_[3] (-2 * (q : ℚ) - (q : ℚ)) *
            algebraMap ℚ ℚ_[3] (-2 * (q : ℚ) - 2 * (q : ℚ)) =
            (3 : ℚ_[3]) * (2 : ℚ_[3]) ^ 2 * (q : ℚ_[3]) ^ 2 := by simp; ring
        rw [this, norm_mul, norm_mul, hnorm3, norm_pow, hn2, norm_pow, hnq]; norm_num
      have hev1 : HasEvenPadicNorm 3 _ :=
        (hasEvenPadicNorm_iff_of_fieldSquareClassOf_eq _ _ h1).mpr
          (hasEvenPadicNorm_of_norm_eq_one (by simp))
      exact hnot_even_3 _ hn_c1 hev1
    · -- `(q, 0)`: `c₁ = 3 q` has `3`-adic norm `1/3` (odd!), contradicting `[c₁] = [1]`!
      exfalso
      have hn_c1 : ‖algebraMap ℚ ℚ_[3] ((q : ℚ) - -2 * (q : ℚ))‖ = (3 : ℝ)⁻¹ := by
        have : algebraMap ℚ ℚ_[3] ((q : ℚ) - -2 * (q : ℚ)) = (3 : ℚ_[3]) * (q : ℚ_[3]) := by
          simp; ring
        rw [this, norm_mul, hnorm3, hnq, mul_one]
      have hev1 : HasEvenPadicNorm 3 _ :=
        (hasEvenPadicNorm_iff_of_fieldSquareClassOf_eq _ _ h1).mpr
          (hasEvenPadicNorm_of_norm_eq_one (by simp))
      exact hnot_even_3 _ hn_c1 hev1
    · by_cases hx3 : x = algebraMap ℚ ℚ_[3] (2 * (q : ℚ))
      · -- `(2q, 0)`: `c₁ = 4 q` has `[4 q] = [1]` in `ℚ_[3]`, forcing `q` to be a square mod `3`!
        exfalso
        obtain ⟨r, hr_ne, hcr⟩ := (fieldSquareClassOf_eq_iff _ _).mp h1
        rw [hx3] at hcr
        have hcr' : (4 : ℚ_[3]) * (q : ℚ_[3]) = r ^ 2 := by
          simp only [map_mul, map_neg, map_ofNat, map_natCast, map_one, one_mul] at hcr
          linear_combination hcr
        have hn4 : ‖(4 : ℚ_[3])‖ = 1 := by
          have : (4 : ℚ_[3]) = (2 : ℚ_[3]) ^ 2 := by norm_num
          rw [this, norm_pow, hn2]; norm_num
        have hr_norm1 : ‖r‖ = 1 := by
          have hn := congrArg norm hcr'
          rw [norm_mul, hn4, hnq, mul_one, norm_pow] at hn
          nlinarith [norm_nonneg r]
        let r₀ : ℤ_[3] := ⟨r, hr_norm1.le⟩
        have hint : (4 : ℤ_[3]) * (q : ℤ_[3]) = r₀ ^ 2 := by
          apply Subtype.ext; push_cast; exact hcr'
        have hm := congrArg (PadicInt.toZMod (p := 3)) hint
        rw [map_mul, map_ofNat, map_natCast, hq_mod3, map_pow,
          show (4 : ZMod 3) * 2 = 2 from rfl] at hm
        exact hnot_sq_2_zmod3 _ hm.symm
      · -- General affine `(x, y)` with `y ≠ 0`: `x + 2q = u²` (`u ≠ 0`).
        have heq :=
          (cubicTwoTorsionCurve_equation_iff (-2 * (q : ℚ)) (q : ℚ) (2 * (q : ℚ)) x y).mp h.1
        have hf1_ne : x - algebraMap ℚ ℚ_[3] (-2 * (q : ℚ)) ≠ 0 := sub_ne_zero.mpr hx1
        have hf2_ne : x - algebraMap ℚ ℚ_[3] (q : ℚ) ≠ 0 := sub_ne_zero.mpr hx2
        have hf3_ne : x - algebraMap ℚ ℚ_[3] (2 * (q : ℚ)) ≠ 0 := sub_ne_zero.mpr hx3
        have hy_ne : y ≠ 0 := by
          intro hy0; rw [hy0, zero_pow two_ne_zero] at heq
          exact mul_ne_zero (mul_ne_zero hf1_ne hf2_ne) hf3_ne heq.symm
        obtain ⟨u, hu_ne, hxu⟩ := (fieldSquareClassOf_eq_iff _ _).mp h1
        have hxu' : x + 2 * (q : ℚ_[3]) = u ^ 2 := by
          simp only [map_neg, map_mul, map_ofNat, map_natCast, map_one, one_mul] at hxu
          linear_combination hxu
        by_cases hu_lt1 : ‖u‖ < 1
        · -- `‖u‖ ≤ 1/3 ⟹ ‖u²‖ ≤ 1/9`: `‖(y / u)²‖ = ‖(u² - 3q)(u² - 4q)‖ = 1/3`, contradiction!
          exfalso
          have hu_le : ‖u‖ ≤ (3 : ℝ)⁻¹ :=
            padic_norm_le_inv_p_of_lt_one (by simpa using hu_lt1)
          have hu2_le : ‖u ^ 2‖ ≤ (9 : ℝ)⁻¹ := by
            rw [norm_pow]; nlinarith [norm_nonneg u]
          have hn_u3q : ‖u ^ 2 - 3 * (q : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
            have hlt : ‖u ^ 2‖ < ‖-(3 * (q : ℚ_[3]))‖ := by
              rw [norm_neg, norm_mul, hnorm3, hnq, mul_one]; linarith
            rw [sub_eq_add_neg, add_comm]
            exact (padic_norm_add_eq_left_of_lt hlt).trans
              (by rw [norm_neg, norm_mul, hnorm3, hnq, mul_one])
          have hn4 : ‖(4 : ℚ_[3])‖ = 1 := by
            have : (4 : ℚ_[3]) = (2 : ℚ_[3]) ^ 2 := by norm_num
            rw [this, norm_pow, hn2]; norm_num
          have hn_u4q : ‖u ^ 2 - 4 * (q : ℚ_[3])‖ = 1 := by
            have hlt : ‖u ^ 2‖ < ‖-(4 * (q : ℚ_[3]))‖ := by
              rw [norm_neg, norm_mul, hn4, hnq, mul_one]; linarith
            rw [sub_eq_add_neg, add_comm]
            exact (padic_norm_add_eq_left_of_lt hlt).trans
              (by rw [norm_neg, norm_mul, hn4, hnq, mul_one])
          have hyu_eq : (y / u) ^ 2 = (u ^ 2 - 3 * (q : ℚ_[3])) * (u ^ 2 - 4 * (q : ℚ_[3])) := by
            simp only [map_neg, map_mul, map_ofNat, map_natCast] at heq
            have hx_val : x = u ^ 2 - 2 * (q : ℚ_[3]) := by linear_combination hxu'
            rw [hx_val] at heq
            field_simp [hu_ne]
            linear_combination heq
          have hn_prod : ‖(u ^ 2 - 3 * (q : ℚ_[3])) * (u ^ 2 - 4 * (q : ℚ_[3]))‖ = (3 : ℝ)⁻¹ := by
            rw [norm_mul, hn_u3q, hn_u4q, mul_one]
          exact hnot_even_3 _ hn_prod
            (hasEvenPadicNorm_of_norm_eq_sq (div_ne_zero hy_ne hu_ne)
              (by rw [← norm_pow, hyu_eq]))
        · -- `1 ≤ ‖u‖`: `x - q = u² * (1 - 3 q / u²)` with `‖-3 q / u²‖ ≤ 1/3 < 1`!
          have hu_ge1 : 1 ≤ ‖u‖ := not_lt.mp hu_lt1
          have hu2_ge1 : 1 ≤ ‖u ^ 2‖ := by rw [norm_pow]; nlinarith [norm_nonneg u]
          let δ : ℚ_[3] := -(3 * (q : ℚ_[3])) / u ^ 2
          have hδ_lt1 : ‖δ‖ < 1 := by
            dsimp [δ]
            rw [norm_div, norm_neg, norm_mul, hnorm3, hnq, mul_one]
            have hle : (3 : ℝ)⁻¹ / ‖u ^ 2‖ ≤ (3 : ℝ)⁻¹ :=
              div_le_self (by norm_num) hu2_ge1
            linarith
          have hc_ne : (1 + δ) ≠ 0 := by
            intro h0
            have hn1 : ‖1 + δ‖ = 1 :=
              (padic_norm_add_eq_left_of_lt (by simpa using hδ_lt1)).trans norm_one
            rw [h0, norm_zero] at hn1; norm_num at hn1
          refine helim_unit1 δ hδ_lt1 ⟨hc_ne, ?_⟩
          rw [← h2, fieldSquareClassOf_eq_iff]
          refine ⟨u⁻¹, inv_ne_zero hu_ne, ?_⟩
          dsimp [δ]
          have hx_val : x = u ^ 2 - 2 * (q : ℚ_[3]) := by linear_combination hxu'
          simp only [map_natCast]
          rw [hx_val]
          field_simp [hu_ne]
          ring

/-- Odd squarefree classification over `{3, q}`: any positive odd squarefree natural number `n`
with no prime divisors outside `{2, 3, q}` satisfies `n ∈ {1, 3, q, 3 * q}`. -/
theorem eq_one_or_three_or_q_or_three_mul_q_of_odd_sqf {n q : ℕ}
    (hn_ne : n ≠ 0) (_hq : q.Prime)
    (hsqf : ∀ r : ℕ, r.Prime → ¬ (r ^ 2 ∣ n))
    (hnot2 : ¬ (2 ∣ n))
    (hout : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ≠ q → ¬ (r ∣ n)) :
    n = 1 ∨ n = 3 ∨ n = q ∨ n = 3 * q := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · exact Or.inl hn1
    · let r : ℕ := n.minFac
      have hr : r.Prime := Nat.minFac_prime hn1
      have hr_dvd : r ∣ n := Nat.minFac_dvd n
      have hr_ne2 : r ≠ 2 := fun h2 ↦ hnot2 (h2 ▸ hr_dvd)
      have hr_3q : r = 3 ∨ r = q := by
        by_contra hnot
        push Not at hnot
        exact hout r hr hr_ne2 hnot.1 hnot.2 hr_dvd
      obtain ⟨m, hm_eq⟩ := hr_dvd
      have hm_ne : m ≠ 0 := fun h0 ↦ hn_ne (by rw [hm_eq, h0, mul_zero])
      have hm_lt : m < n := by
        rw [hm_eq]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm_ne) hr.one_lt
      have hr_nd_m : ¬ (r ∣ m) := by
        intro hrm
        apply hsqf r hr
        rw [hm_eq, sq]
        exact Nat.mul_dvd_mul_left r hrm
      have hm_cases := ih m hm_lt hm_ne
        (fun p hp hpd ↦ hsqf p hp (hm_eq ▸ dvd_mul_of_dvd_right hpd r))
        (fun h2m ↦ hnot2 (hm_eq ▸ dvd_mul_of_dvd_right h2m r))
        (fun p hp hp2 hp3 hpq hpd ↦ hout p hp hp2 hp3 hpq (hm_eq ▸ dvd_mul_of_dvd_right hpd r))
      rcases hr_3q with hr3 | hrq
      · rcases hm_cases with hm1 | hm3 | hmq | hm3q
        · exact Or.inr (Or.inl (by rw [hm_eq, hr3, hm1, mul_one]))
        · exact absurd (by rw [hr3, hm3] : r ∣ m) hr_nd_m
        · exact Or.inr (Or.inr (Or.inr (by rw [hm_eq, hr3, hmq])))
        · exact absurd (⟨q, by rw [hr3, hm3q]⟩ : r ∣ m) hr_nd_m
      · rcases hm_cases with hm1 | hm3 | hmq | hm3q
        · exact Or.inr (Or.inr (Or.inl (by rw [hm_eq, hrq, hm1, mul_one])))
        · exact Or.inr (Or.inr (Or.inr (by rw [hm_eq, hrq, hm3, mul_comm])))
        · exact absurd (by rw [hrq, hmq] : r ∣ m) hr_nd_m
        · exact absurd (⟨3, by rw [hrq, hm3q, mul_comm]⟩ : r ∣ m) hr_nd_m

/-- **Unconditional `2`-Selmer, `Ш[2^∞] = 0`, and Rank-`0` Theorem Across the Infinite Non-CM
Full-Rational-`2`-Torsion Twist Family `X₀(24)^{(q)}` (`q` prime, `q % 24 = 5`)**:
For every prime `q` with `q % 24 = 5`:
1. `Finite (ellipticSelmer (x024AlgTwist q) two_pos)` and
   `Nat.card (ellipticSelmer (x024AlgTwist q) two_pos) = 4`;
2. `nsmulTorsionSubgroup (ellipticTateShafarevich (x024AlgTwist q)) 2 = ⊥` and
   `ellipticShaPPrimary (x024AlgTwist q) 2 = ⊥` (`Finite (ellipticShaPPrimary (x024AlgTwist q) 2)` and
   `Nat.card (ellipticShaPPrimary (x024AlgTwist q) 2) = 1` unconditionally without assuming
   `Finite (ellipticTateShafarevich (x024AlgTwist q))`);
3. `IsMordellWeilBasisModTorsion (x024AlgTwist q) ![]` and `bsdRegulator (x024AlgTwist q) ![] = 1`; and
4. `∀ Q : (x024AlgTwist q).toAffine.Point, IsOfFinAddOrder Q`. -/
theorem x024Twist_twoSelmer_shaTwo_rankZero (q : ℕ) [hq : Fact q.Prime]
    (hq24 : q % 24 = 5) :
    letI : NeZero q := ⟨hq.1.ne_zero⟩
    Finite (ellipticSelmer (x024AlgTwist q) two_pos) ∧
    Nat.card (ellipticSelmer (x024AlgTwist q) two_pos) = 4 ∧
    nsmulTorsionSubgroup (ellipticTateShafarevich (x024AlgTwist q)) 2 = ⊥ ∧
    ellipticShaPPrimary (x024AlgTwist q) 2 = ⊥ ∧
    Finite (ellipticShaPPrimary (x024AlgTwist q) 2) ∧
    Nat.card (ellipticShaPPrimary (x024AlgTwist q) 2) = 1 ∧
    IsMordellWeilBasisModTorsion (x024AlgTwist q) ![] ∧
    bsdRegulator (x024AlgTwist q) ![] = 1 ∧
    (∀ Q : (x024AlgTwist q).toAffine.Point, IsOfFinAddOrder Q) := by
  let _ : NeZero q := ⟨hq.1.ne_zero⟩
  have hq_pos : 0 < q := hq.1.pos
  have hq8 : q % 8 = 5 := by omega
  have hq3 : q % 3 = 2 := by omega
  let h12 := x024Twist_h12 hq_pos
  let h23 := x024Twist_h23 hq_pos
  let h31 := x024Twist_h31 hq_pos
  have hmain :
      Finite (ellipticSelmer (x024AlgTwist q) two_pos) ∧
      Nat.card (ellipticSelmer (x024AlgTwist q) two_pos) = 4 ∧
      nsmulTorsionSubgroup (ellipticTateShafarevich (x024AlgTwist q)) 2 = ⊥ ∧
      IsMordellWeilBasisModTorsion (x024AlgTwist q) ![] ∧
      bsdRegulator (x024AlgTwist q) ![] = 1 ∧
      (∀ Q : (x024AlgTwist q).toAffine.Point, IsOfFinAddOrder Q) := by
    refine rank_zero_and_two_selmer_card_four_of_torsion_surj h12 h23 h31 ?_
    let W := x024AlgTwist q
    let eG := cubicGlobalCohomologyEquiv h12 h23 h31
    obtain ⟨hT0, hT1, hT2, hT3⟩ := x024Twist_torsion_kummer_images hq_pos
    intro s
    obtain ⟨a, ha_ne, ha_sqf, ha_eq⟩ := exists_squarefree_int_rep (eG s.1).1
    obtain ⟨b₀, hb₀_ne, hb₀_sqf, hb₀_eq⟩ := exists_squarefree_int_rep (eG s.1).2
    have ha_pos : 0 < a := by
      obtain ⟨P_R, hPR⟩ :=
        exists_local_completion_point_of_mem_cubic_two_selmer h12 h23 h31 s.1 s.2 (.inl ())
      exact x024Twist_real_first_coord_pos hq_pos P_R ha_ne
        (by rw [← ha_eq]; exact (congrArg Prod.fst hPR).symm)
    have ha_not2 : ¬ (2 ∣ a.natAbs) := by
      obtain ⟨P_2, hP2⟩ :=
        exists_local_completion_point_of_mem_cubic_two_selmer h12 h23 h31 s.1 s.2
          (.inr ⟨2, Nat.prime_two⟩)
      exact (x024Twist_padic_two_constraints hq8 P_2 ha_ne hb₀_ne
        (ha_sqf 2 Nat.prime_two) (hb₀_sqf 2 Nat.prime_two)
        (by rw [← ha_eq, ← hb₀_eq]; exact hP2.symm)).1
    have ha_cases : a.natAbs = 1 ∨ a.natAbs = 3 ∨ a.natAbs = q ∨ a.natAbs = 3 * q := by
      refine eq_one_or_three_or_q_or_three_mul_q_of_odd_sqf
        (Int.natAbs_ne_zero.mpr (Int.cast_ne_zero.mp ha_ne)) hq.1 ha_sqf ha_not2
        fun ℓ hℓ hℓ2 hℓ3 hℓq ↦ ?_
      let _ : Fact ℓ.Prime := ⟨hℓ⟩
      obtain ⟨P_ℓ, hPℓ⟩ :=
        exists_local_completion_point_of_mem_cubic_two_selmer h12 h23 h31 s.1 s.2 (.inr ⟨ℓ, hℓ⟩)
      have hndq : ¬ (ℓ ∣ q) := fun hd ↦
        hℓq ((hq.1.eq_one_or_self_of_dvd ℓ hd).resolve_left hℓ.ne_one)
      exact (x024Twist_good_prime_not_dvd hq_pos hℓ2 hℓ3 hndq P_ℓ ha_ne hb₀_ne
        (ha_sqf ℓ hℓ) (hb₀_sqf ℓ hℓ)
        (by rw [← ha_eq, ← hb₀_eq]; exact hPℓ.symm)).1
    have ha_eq_nat : a = (a.natAbs : ℤ) := (Int.natAbs_of_nonneg ha_pos.le).symm
    -- Pick `T_a ∈ W(ℚ)[2]` matching the first Kummer coordinate of `s`:
    have hex_Ta : ∃ T_a : nsmulTorsionSubgroup W.toAffine.Point 2,
        (eG (globalKummerHom W two_pos T_a.1)).1 = (eG s.1).1 := by
      rcases ha_cases with ha1 | ha3 | haq | ha3q
      · refine ⟨0, ?_⟩
        change (eG (globalKummerHom W two_pos 0)).1 = (eG s.1).1
        rw [hT0, ha_eq]
        dsimp
        symm
        rw [fieldSquareClassOf_eq_zero_iff]
        have ha_v : a = 1 := by rw [ha_eq_nat, ha1]; rfl
        exact ⟨1, by rw [ha_v]; norm_num⟩
      · refine ⟨cubicRatTorsionElem (cubicTorsionPt₁ h12 h23 h31)
          (two_nsmul_cubicTorsion_zero _), ?_⟩
        change (eG (globalKummerHom W two_pos
          ((ratBaseChangePointEquiv W).symm (cubicTorsionPt₁ h12 h23 h31)))).1 = (eG s.1).1
        rw [hT1, ha_eq, fieldSquareClassOf_eq_iff]
        have ha_v : a = 3 := by rw [ha_eq_nat, ha3]; rfl
        exact ⟨1, one_ne_zero, by rw [ha_v]; norm_num⟩
      · refine ⟨cubicRatTorsionElem (cubicTorsionPt₃ h12 h23 h31)
          (two_nsmul_cubicTorsion_zero _), ?_⟩
        change (eG (globalKummerHom W two_pos
          ((ratBaseChangePointEquiv W).symm (cubicTorsionPt₃ h12 h23 h31)))).1 = (eG s.1).1
        rw [hT3, ha_eq, fieldSquareClassOf_eq_iff]
        have ha_v : a = (q : ℤ) := by rw [ha_eq_nat, haq]
        exact ⟨1, one_ne_zero, by rw [ha_v]; simp⟩
      · refine ⟨cubicRatTorsionElem (cubicTorsionPt₂ h12 h23 h31)
          (two_nsmul_cubicTorsion_zero _), ?_⟩
        change (eG (globalKummerHom W two_pos
          ((ratBaseChangePointEquiv W).symm (cubicTorsionPt₂ h12 h23 h31)))).1 = (eG s.1).1
        rw [hT2, ha_eq, fieldSquareClassOf_eq_iff]
        have ha_v : a = 3 * (q : ℤ) := by rw [ha_eq_nat, ha3q]; push_cast; rfl
        exact ⟨1, one_ne_zero, by rw [ha_v]; simp⟩
    obtain ⟨T_a, hTa⟩ := hex_Ta
    let s' : ellipticSelmer W two_pos :=
      s - ⟨globalKummerHom W two_pos T_a.1, globalKummerHom_mem_ellipticSelmer W two_pos T_a.1⟩
    have hs'_fst : (eG s'.1).1 = 0 := by
      change (eG (s.1 - globalKummerHom W two_pos T_a.1)).1 = 0
      rw [map_sub, Prod.fst_sub, hTa, sub_self]
    have h1_eq : (eG s'.1).1 = fieldSquareClassOf ℚ (one_ne_zero : (1 : ℚ) ≠ 0) := by
      rw [hs'_fst, fieldSquareClassOf_one]
    have h1_int_eq : (eG s'.1).1 = fieldSquareClassOf ℚ (by norm_num : ((1 : ℤ) : ℚ) ≠ 0) := by
      rw [hs'_fst]; simpa using (fieldSquareClassOf_one ℚ).symm
    obtain ⟨b, hb_ne, hb_sqf, hb_eq⟩ := exists_squarefree_int_rep (eG s'.1).2
    have hb_two : ¬ (2 ∣ b.natAbs) ∧ b ≠ -(q : ℤ) := by
      obtain ⟨P_2, hP2⟩ :=
        exists_local_completion_point_of_mem_cubic_two_selmer h12 h23 h31 s'.1 s'.2
          (.inr ⟨2, Nat.prime_two⟩)
      have hc := x024Twist_padic_two_constraints hq8 P_2
        (by norm_num : ((1 : ℤ) : ℚ) ≠ 0) hb_ne (by decide) (hb_sqf 2 Nat.prime_two)
        (by rw [← h1_int_eq, ← hb_eq]; exact hP2.symm)
      exact ⟨hc.2.1, hc.2.2⟩
    have hb_cases : b.natAbs = 1 ∨ b.natAbs = 3 ∨ b.natAbs = q ∨ b.natAbs = 3 * q := by
      refine eq_one_or_three_or_q_or_three_mul_q_of_odd_sqf
        (Int.natAbs_ne_zero.mpr (Int.cast_ne_zero.mp hb_ne)) hq.1 hb_sqf hb_two.1
        fun ℓ hℓ hℓ2 hℓ3 hℓq ↦ ?_
      let _ : Fact ℓ.Prime := ⟨hℓ⟩
      obtain ⟨P_ℓ, hPℓ⟩ :=
        exists_local_completion_point_of_mem_cubic_two_selmer h12 h23 h31 s'.1 s'.2 (.inr ⟨ℓ, hℓ⟩)
      have hndq : ¬ (ℓ ∣ q) := fun hd ↦
        hℓq ((hq.1.eq_one_or_self_of_dvd ℓ hd).resolve_left hℓ.ne_one)
      exact (x024Twist_good_prime_not_dvd hq_pos hℓ2 hℓ3 hndq P_ℓ
        (by norm_num : ((1 : ℤ) : ℚ) ≠ 0) hb_ne
        (by rw [Int.natAbs_one]; intro hd; have := Nat.le_of_dvd one_pos hd; nlinarith [hℓ.one_lt])
        (hb_sqf ℓ hℓ)
        (by rw [← h1_int_eq, ← hb_eq]; exact hPℓ.symm)).2
    obtain ⟨P_3, hP3⟩ :=
      exists_local_completion_point_of_mem_cubic_two_selmer h12 h23 h31 s'.1 s'.2
        (.inr ⟨3, Nat.prime_three⟩)
    have hb1 : b = 1 :=
      x024Twist_padic_three_elim hq3 P_3 hb_ne hb_cases hb_two.2
        (by rw [← h1_eq, ← hb_eq]; exact hP3.symm)
    have hs'0 : s'.1 = 0 := by
      apply eG.injective
      rw [map_zero]
      apply Prod.ext
      · exact hs'_fst
      · change (eG s'.1).2 = 0
        rw [hb_eq, fieldSquareClassOf_eq_zero_iff]
        exact ⟨1, by rw [hb1]; norm_num⟩
    refine ⟨T_a, ?_⟩
    have hsub0 : s.1 - globalKummerHom W two_pos T_a.1 = 0 := hs'0
    exact (sub_eq_zero.mp hsub0).symm
  obtain ⟨hfin, hcard4, hsha2_bot, hbasis, hreg, hall_tors⟩ := hmain
  obtain ⟨hp_bot, hp_fin, hp_card1⟩ :=
    ellipticShaPPrimary_eq_bot_and_card_one_of_nsmulTorsion_eq_bot (x024AlgTwist q) 2 hsha2_bot
  exact ⟨hfin, hcard4, hsha2_bot, hp_bot, hp_fin, hp_card1, hbasis, hreg, hall_tors⟩


/-- **`2`-Adic Duplication Norm Growth on `x024AlgTwist q` (`q % 8 = 5`)**:
1. Every affine rational point `P = (x, y)` on `x024AlgTwist q` with `y ≠ 0` has `[2]P = (x₂, y₂)`
   affine with `1 < ‖(x₂ : ℚ_[2])‖` and `y₂ ≠ 0`;
2. Whenever `1 < ‖(x : ℚ_[2])‖`, `[2]P = (x₂, y₂)` satisfies `‖(x₂ : ℚ_[2])‖ = 4 * ‖(x : ℚ_[2])‖`. -/
theorem x024Twist_duplication_two_adic_growth {q : ℕ} (hq8 : q % 8 = 5) {x y : ℚ}
    (h : (x024AlgTwist q).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∃ (x₂ y₂ : ℚ) (h₂ : (x024AlgTwist q).toAffine.Nonsingular x₂ y₂),
      (2 : ℕ) • Point.some x y h = Point.some x₂ y₂ h₂ ∧
      y₂ ≠ 0 ∧
      1 < ‖(x₂ : ℚ_[2])‖ ∧
      (1 < ‖(x : ℚ_[2])‖ → ‖(x₂ : ℚ_[2])‖ = 4 * ‖(x : ℚ_[2])‖) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnegY : (x024AlgTwist q).toAffine.negY x y = -y := by
    unfold WeierstrassCurve.Affine.negY
    simp [x024AlgTwist, cubicTwoTorsionCurve]
  have hy_ne_negY : y ≠ (x024AlgTwist q).toAffine.negY x y := by
    rw [hnegY]; intro heq; apply hy; linarith
  have heq_fac : y ^ 2 = (x + 2 * (q : ℚ)) * (x - (q : ℚ)) * (x - 2 * (q : ℚ)) := by
    have h1 := ((x024AlgTwist q).toAffine.equation_iff x y).mp h.1
    simp only [x024AlgTwist, cubicTwoTorsionCurve] at h1
    linear_combination h1
  set L : ℚ := (x024AlgTwist q).toAffine.slope x x y y
  set x₂ : ℚ := (x024AlgTwist q).toAffine.addX x x L
  set y₂ : ℚ := (x024AlgTwist q).toAffine.addY x x y L
  have h₂ : (x024AlgTwist q).toAffine.Nonsingular x₂ y₂ :=
    (x024AlgTwist q).toAffine.nonsingular_add h h (fun hneg ↦ hy_ne_negY hneg.2)
  have h2P : (2 : ℕ) • Point.some x y h = Point.some x₂ y₂ h₂ := by
    rw [two_nsmul, Point.add_of_Y_ne (hy := hy_ne_negY)]
  have hL_eq : L = (3 * x ^ 2 - 2 * (q : ℚ) * x - 4 * (q : ℚ) ^ 2) / (2 * y) := by
    dsimp [L]
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_negY, hnegY]
    simp only [x024AlgTwist, cubicTwoTorsionCurve]
    ring
  have h2y_ne : 2 * y ≠ 0 := mul_ne_zero (by norm_num) hy
  have hx₂_formula :
      x₂ = (x ^ 4 + 8 * (q : ℚ) ^ 2 * x ^ 2 - 32 * (q : ℚ) ^ 3 * x + 32 * (q : ℚ) ^ 4) /
        (4 * y ^ 2) := by
    dsimp [x₂, WeierstrassCurve.Affine.addX]
    rw [hL_eq]
    simp only [x024AlgTwist, cubicTwoTorsionCurve]
    have hstep :
        ((3 * x ^ 2 - 2 * (q : ℚ) * x - 4 * (q : ℚ) ^ 2) / (2 * y)) ^ 2 +
            0 * ((3 * x ^ 2 - 2 * (q : ℚ) * x - 4 * (q : ℚ) ^ 2) / (2 * y)) -
            -(-2 * (q : ℚ) + (q : ℚ) + 2 * (q : ℚ)) - x - x =
          ((3 * x ^ 2 - 2 * (q : ℚ) * x - 4 * (q : ℚ) ^ 2) ^ 2 +
            4 * ((q : ℚ) - 2 * x) * y ^ 2) / (4 * y ^ 2) := by
      field_simp [hy]; ring
    rw [hstep, heq_fac]
    congr 1
    ring
  have hnorm2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := Padic.norm_p (p := 2)
  have hnorm4 : ‖(4 : ℚ_[2])‖ = (4 : ℝ)⁻¹ := by
    have : (4 : ℚ_[2]) = (2 : ℚ_[2]) ^ 2 := by norm_num
    rw [this, norm_pow, hnorm2]; norm_num
  have hnorm8 : ‖(8 : ℚ_[2])‖ = (8 : ℝ)⁻¹ := by
    have : (8 : ℚ_[2]) = (2 : ℚ_[2]) ^ 3 := by norm_num
    rw [this, norm_pow, hnorm2]; norm_num
  have hnorm16 : ‖(16 : ℚ_[2])‖ = (16 : ℝ)⁻¹ := by
    have : (16 : ℚ_[2]) = (2 : ℚ_[2]) ^ 4 := by norm_num
    rw [this, norm_pow, hnorm2]; norm_num
  have hnorm32 : ‖(32 : ℚ_[2])‖ = (32 : ℝ)⁻¹ := by
    have : (32 : ℚ_[2]) = (2 : ℚ_[2]) ^ 5 := by norm_num
    rw [this, norm_pow, hnorm2]; norm_num
  have hq_odd : ¬ (2 ∣ q) := by omega
  have hnq : ‖(q : ℚ_[2])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd hq_odd
  let xp : ℚ_[2] := (x : ℚ_[2])
  let yp : ℚ_[2] := (y : ℚ_[2])
  have hyp_ne : yp ≠ 0 := fun h0 ↦
    hy ((algebraMap ℚ ℚ_[2]).injective (by simpa [yp] using h0))
  have heq_p : yp ^ 2 = (xp + 2 * (q : ℚ_[2])) * (xp - (q : ℚ_[2])) * (xp - 2 * (q : ℚ_[2])) := by
    have hc := congrArg (algebraMap ℚ ℚ_[2]) heq_fac
    simpa [xp, yp] using hc
  have hns_p : ((x024AlgTwist q).toAffine.baseChange ℚ_[2]).Nonsingular xp yp := by
    have _ : NeZero q := ⟨by omega⟩
    have _ : ((x024AlgTwist q).baseChange ℚ_[2]).IsElliptic :=
      cubicTwoTorsionCurve_baseChange_isElliptic
        (x024Twist_h12 (by omega)) (x024Twist_h23 (by omega)) (x024Twist_h31 (by omega))
    refine (((x024AlgTwist q).toAffine.baseChange ℚ_[2]).equation_iff_nonsingular).mp ?_
    rw [cubicTwoTorsionCurve_equation_iff]
    simpa using heq_p
  have hxp_gt_q : (4 : ℝ)⁻¹ < ‖xp‖ := x024Twist_padic_two_norm_gt_quarter hq8 hns_p
  have hx₂_cast :
      (x₂ : ℚ_[2]) =
        (xp ^ 4 + 8 * (q : ℚ_[2]) ^ 2 * xp ^ 2 - 32 * (q : ℚ_[2]) ^ 3 * xp + 32 * (q : ℚ_[2]) ^ 4) /
          (4 * yp ^ 2) := by
    have hc := congrArg (algebraMap ℚ ℚ_[2]) hx₂_formula
    simpa [xp, yp] using hc
  have hgt_if_gt1 : 1 < ‖xp‖ → ‖(x₂ : ℚ_[2])‖ = 4 * ‖xp‖ := by
    intro hgt1
    have hxp2 : 1 < ‖xp‖ ^ 2 := by nlinarith
    have hxp3 : ‖xp‖ ^ 2 < ‖xp‖ ^ 3 := by nlinarith
    have hxp4 : ‖xp‖ ^ 3 < ‖xp‖ ^ 4 := by nlinarith
    have hrest_lt :
        ‖8 * (q : ℚ_[2]) ^ 2 * xp ^ 2 - 32 * (q : ℚ_[2]) ^ 3 * xp + 32 * (q : ℚ_[2]) ^ 4‖ <
          ‖xp ^ 4‖ := by
      have ht1 : ‖8 * (q : ℚ_[2]) ^ 2 * xp ^ 2‖ < ‖xp ^ 4‖ := by
        rw [norm_mul, norm_mul, hnorm8, norm_pow, hnq, norm_pow, norm_pow]; linarith
      have ht2 : ‖-(32 * (q : ℚ_[2]) ^ 3 * xp)‖ < ‖xp ^ 4‖ := by
        rw [norm_neg, norm_mul, norm_mul, hnorm32, norm_pow, hnq, norm_pow]
        nlinarith
      have ht3 : ‖32 * (q : ℚ_[2]) ^ 4‖ < ‖xp ^ 4‖ := by
        rw [norm_mul, hnorm32, norm_pow, hnq, norm_pow]; linarith
      rw [sub_eq_add_neg]
      exact (Padic.nonarchimedean _ _).trans_lt
        (max_lt ((Padic.nonarchimedean _ _).trans_lt (max_lt ht1 ht2)) ht3)
    have hnum_eq :
        ‖xp ^ 4 + 8 * (q : ℚ_[2]) ^ 2 * xp ^ 2 - 32 * (q : ℚ_[2]) ^ 3 * xp + 32 * (q : ℚ_[2]) ^ 4‖ =
          ‖xp‖ ^ 4 := by
      have hrew :
          xp ^ 4 + 8 * (q : ℚ_[2]) ^ 2 * xp ^ 2 - 32 * (q : ℚ_[2]) ^ 3 * xp + 32 * (q : ℚ_[2]) ^ 4 =
            xp ^ 4 + (8 * (q : ℚ_[2]) ^ 2 * xp ^ 2 - 32 * (q : ℚ_[2]) ^ 3 * xp + 32 * (q : ℚ_[2]) ^ 4) := by
        ring
      rw [hrew, padic_norm_add_eq_left_of_lt hrest_lt, norm_pow]
    have hnf1 : ‖xp + 2 * (q : ℚ_[2])‖ = ‖xp‖ :=
      padic_norm_add_eq_left_of_lt (by rw [norm_mul, hnorm2, hnq]; linarith)
    have hnf2 : ‖xp - (q : ℚ_[2])‖ = ‖xp‖ := by
      rw [sub_eq_add_neg]; exact padic_norm_add_eq_left_of_lt (by rw [norm_neg, hnq]; exact hgt1)
    have hnf3 : ‖xp - 2 * (q : ℚ_[2])‖ = ‖xp‖ := by
      rw [sub_eq_add_neg]
      exact padic_norm_add_eq_left_of_lt (by rw [norm_neg, norm_mul, hnorm2, hnq]; linarith)
    have hyp2_eq : ‖yp ^ 2‖ = ‖xp‖ ^ 3 := by
      rw [heq_p, norm_mul, norm_mul, hnf1, hnf2, hnf3]; ring
    rw [hx₂_cast, norm_div, hnum_eq, norm_mul, hnorm4, hyp2_eq]
    have hxp_ne0 : ‖xp‖ ≠ 0 := by linarith
    field_simp [hxp_ne0]
  have hx₂_gt1 : 1 < ‖(x₂ : ℚ_[2])‖ := by
    by_cases hgt1 : 1 < ‖xp‖
    · rw [hgt_if_gt1 hgt1]; linarith
    · have hx_le1 : ‖xp‖ ≤ 1 := not_lt.mp hgt1
      by_cases hlt1 : ‖xp‖ < 1
      · -- `‖xp‖ = 1/2`, `xp = 2 * u` with `‖u‖ = 1`:
        have hx_le_half : ‖xp‖ ≤ (2 : ℝ)⁻¹ :=
          padic_norm_le_inv_p_of_lt_one (by simpa using hlt1)
        have hu_norm : ‖xp / 2‖ = 1 := by
          apply le_antisymm
          · rw [norm_div, hnorm2]; norm_num; linarith
          · by_contra hnot
            have hu_lt : ‖xp / 2‖ < 1 := not_le.mp hnot
            have hu_half : ‖xp / 2‖ ≤ (2 : ℝ)⁻¹ :=
              padic_norm_le_inv_p_of_lt_one (by simpa using hu_lt)
            rw [norm_div, hnorm2] at hu_half
            norm_num at hu_half
            linarith
        let u : ℤ_[2] := ⟨xp / 2, hu_norm.le⟩
        have hxp_u : xp = 2 * (u : ℚ_[2]) := by change xp = 2 * (xp / 2); ring
        have hnum_16 :
            ‖xp ^ 4 + 8 * (q : ℚ_[2]) ^ 2 * xp ^ 2 - 32 * (q : ℚ_[2]) ^ 3 * xp +
                32 * (q : ℚ_[2]) ^ 4‖ = (16 : ℝ)⁻¹ := by
          have hfac16 :
              xp ^ 4 + 8 * (q : ℚ_[2]) ^ 2 * xp ^ 2 - 32 * (q : ℚ_[2]) ^ 3 * xp +
                  32 * (q : ℚ_[2]) ^ 4 =
                16 * ((u : ℚ_[2]) ^ 4 +
                  2 * ((q : ℚ_[2]) ^ 2 * (u : ℚ_[2]) ^ 2 - 2 * (q : ℚ_[2]) ^ 3 * (u : ℚ_[2]) +
                    (q : ℚ_[2]) ^ 4)) := by
            rw [hxp_u]; ring
          rw [hfac16, norm_mul, hnorm16]
          have hinner_le1 :
              ‖(q : ℚ_[2]) ^ 2 * (u : ℚ_[2]) ^ 2 - 2 * (q : ℚ_[2]) ^ 3 * (u : ℚ_[2]) +
                  (q : ℚ_[2]) ^ 4‖ ≤ 1 := by
            have hz : (q : ℚ_[2]) ^ 2 * (u : ℚ_[2]) ^ 2 - 2 * (q : ℚ_[2]) ^ 3 * (u : ℚ_[2]) +
                (q : ℚ_[2]) ^ 4 =
                (((q : ℤ_[2]) ^ 2 * u ^ 2 - 2 * (q : ℤ_[2]) ^ 3 * u + (q : ℤ_[2]) ^ 4 : ℤ_[2]) :
                  ℚ_[2]) := rfl
            rw [hz]
            exact PadicInt.norm_le_one _
          have hlt_u4 :
              ‖2 * ((q : ℚ_[2]) ^ 2 * (u : ℚ_[2]) ^ 2 - 2 * (q : ℚ_[2]) ^ 3 * (u : ℚ_[2]) +
                  (q : ℚ_[2]) ^ 4)‖ < ‖(u : ℚ_[2]) ^ 4‖ := by
            rw [norm_mul, hnorm2, norm_pow, hu_norm]
            norm_num
            linarith
          rw [padic_norm_add_eq_left_of_lt hlt_u4, norm_pow, hu_norm]
          norm_num
        -- Denominator bound `‖4 * yp ^ 2‖ ≤ (32 : ℝ)⁻¹` (`< (16 : ℝ)⁻¹`):
        have hu_mod1 : ∃ t : ℤ_[2], u = 1 + 2 * t := by
          rcases padicInt_two_dichotomy u with ⟨_, hlt⟩ | ⟨_, h1lt⟩
          · change ‖(u : ℚ_[2])‖ < 1 at hlt; linarith
          · obtain ⟨t, ht⟩ := (PadicInt.norm_lt_one_iff_dvd (u - 1)).mp h1lt
            exact ⟨t, by norm_num at ht ⊢; linear_combination ht⟩
        obtain ⟨t, hut⟩ := hu_mod1
        have hut_q : (u : ℚ_[2]) = 1 + 2 * (t : ℚ_[2]) := congrArg Subtype.val hut
        have hq_t : ∃ k : ℕ, q = 2 * k + 1 := ⟨q / 2, by omega⟩
        obtain ⟨kq, hkq⟩ := hq_t
        have hup_le : ‖(u : ℚ_[2]) + (q : ℚ_[2])‖ ≤ (2 : ℝ)⁻¹ := by
          have hrew : (u : ℚ_[2]) + (q : ℚ_[2]) = 2 * ((t : ℚ_[2]) + (kq : ℚ_[2]) + 1) := by
            rw [hut_q, hkq]; push_cast; ring
          rw [hrew, norm_mul, hnorm2]
          have hle1 : ‖(t : ℚ_[2]) + (kq : ℚ_[2]) + 1‖ ≤ 1 := by
            have hz : (t : ℚ_[2]) + (kq : ℚ_[2]) + 1 = ((t + (kq : ℤ_[2]) + 1 : ℤ_[2]) : ℚ_[2]) := rfl
            rw [hz]; exact PadicInt.norm_le_one _
          linarith
        have hum_le : ‖(u : ℚ_[2]) - (q : ℚ_[2])‖ ≤ (2 : ℝ)⁻¹ := by
          have hrew : (u : ℚ_[2]) - (q : ℚ_[2]) = 2 * ((t : ℚ_[2]) - (kq : ℚ_[2])) := by
            rw [hut_q, hkq]; push_cast; ring
          rw [hrew, norm_mul, hnorm2]
          have hle1 : ‖(t : ℚ_[2]) - (kq : ℚ_[2])‖ ≤ 1 := by
            have hz : (t : ℚ_[2]) - (kq : ℚ_[2]) = ((t - (kq : ℤ_[2]) : ℤ_[2]) : ℚ_[2]) := rfl
            rw [hz]; exact PadicInt.norm_le_one _
          linarith
        -- In fact `(t + kq + 1) * (t - kq)` is even (`(2 : ℤ_[2])` divides one of them!),
        -- so `‖(u + q) * (u - q)‖ ≤ (8 : ℝ)⁻¹` and `‖4 * yp ^ 2‖ ≤ (128 : ℝ)⁻¹ < (16 : ℝ)⁻¹`!
        have hprod_u_le : ‖((u : ℚ_[2]) + (q : ℚ_[2])) * ((u : ℚ_[2]) - (q : ℚ_[2]))‖ ≤ (8 : ℝ)⁻¹ := by
          let A : ℤ_[2] := t + (kq : ℤ_[2]) + 1
          let B : ℤ_[2] := t - (kq : ℤ_[2])
          have hAB_even : ‖((A * B : ℤ_[2]) : ℚ_[2])‖ ≤ (2 : ℝ)⁻¹ := by
            apply padic_norm_le_inv_p_of_lt_one
            rcases padicInt_two_dichotomy B with ⟨_, hB0⟩ | ⟨_, hB1⟩
            · obtain ⟨m, hm⟩ := (PadicInt.norm_lt_one_iff_dvd B).mp hB0
              have : ‖A * B‖ < 1 := (PadicInt.norm_lt_one_iff_dvd _).mpr ⟨A * m, by rw [hm]; ring⟩
              exact this
            · obtain ⟨m, hm⟩ := (PadicInt.norm_lt_one_iff_dvd (B - 1)).mp hB1
              have hA_even : A = 2 * (m + (kq : ℤ_[2]) + 1) := by
                dsimp [A, B] at hm ⊢; linear_combination hm
              have : ‖A * B‖ < 1 :=
                (PadicInt.norm_lt_one_iff_dvd _).mpr ⟨(m + (kq : ℤ_[2]) + 1) * B, by rw [hA_even]; ring⟩
              exact this
          have hrew : ((u : ℚ_[2]) + (q : ℚ_[2])) * ((u : ℚ_[2]) - (q : ℚ_[2])) =
              4 * ((A * B : ℤ_[2]) : ℚ_[2]) := by
            change _ = 4 * (((t : ℚ_[2]) + (kq : ℚ_[2]) + 1) * ((t : ℚ_[2]) - (kq : ℚ_[2])))
            rw [hut_q, hkq]; push_cast; ring
          rw [hrew, norm_mul, hnorm4]
          linarith
        have hyp2_le : ‖4 * yp ^ 2‖ ≤ (128 : ℝ)⁻¹ := by
          have hy_rew : 4 * yp ^ 2 =
              16 * (((u : ℚ_[2]) + (q : ℚ_[2])) * ((u : ℚ_[2]) - (q : ℚ_[2]))) *
                (2 * (u : ℚ_[2]) - (q : ℚ_[2])) := by
            rw [heq_p, hxp_u]; ring
          have hn_2uq : ‖2 * (u : ℚ_[2]) - (q : ℚ_[2])‖ ≤ 1 := by
            have hz : 2 * (u : ℚ_[2]) - (q : ℚ_[2]) = ((2 * u - (q : ℤ_[2]) : ℤ_[2]) : ℚ_[2]) := rfl
            rw [hz]; exact PadicInt.norm_le_one _
          rw [hy_rew, norm_mul, norm_mul, hnorm16]
          nlinarith [norm_nonneg (((u : ℚ_[2]) + (q : ℚ_[2])) * ((u : ℚ_[2]) - (q : ℚ_[2]))),
            norm_nonneg (2 * (u : ℚ_[2]) - (q : ℚ_[2]))]
        have hden_pos : 0 < ‖4 * yp ^ 2‖ :=
          norm_pos_iff.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 2 hyp_ne))
        rw [hx₂_cast, norm_div, hnum_16, one_lt_div hden_pos]
        linarith
      · -- `‖xp‖ = 1`:
        have hx_eq1 : ‖xp‖ = 1 := le_antisymm hx_le1 (not_lt.mp hlt1)
        have hnum_1 :
            ‖xp ^ 4 + 8 * (q : ℚ_[2]) ^ 2 * xp ^ 2 - 32 * (q : ℚ_[2]) ^ 3 * xp +
                32 * (q : ℚ_[2]) ^ 4‖ = 1 := by
          have hrest_lt :
              ‖8 * (q : ℚ_[2]) ^ 2 * xp ^ 2 - 32 * (q : ℚ_[2]) ^ 3 * xp +
                  32 * (q : ℚ_[2]) ^ 4‖ < ‖xp ^ 4‖ := by
            have ht1 : ‖8 * (q : ℚ_[2]) ^ 2 * xp ^ 2‖ < 1 := by
              rw [norm_mul, norm_mul, hnorm8, norm_pow, hnq, norm_pow, hx_eq1]; norm_num
            have ht2 : ‖-(32 * (q : ℚ_[2]) ^ 3 * xp)‖ < 1 := by
              rw [norm_neg, norm_mul, norm_mul, hnorm32, norm_pow, hnq, hx_eq1]; norm_num
            have ht3 : ‖32 * (q : ℚ_[2]) ^ 4‖ < 1 := by
              rw [norm_mul, hnorm32, norm_pow, hnq]; norm_num
            rw [norm_pow, hx_eq1, one_pow, sub_eq_add_neg]
            exact (Padic.nonarchimedean _ _).trans_lt
              (max_lt ((Padic.nonarchimedean _ _).trans_lt (max_lt ht1 ht2)) ht3)
          have hrew :
              xp ^ 4 + 8 * (q : ℚ_[2]) ^ 2 * xp ^ 2 - 32 * (q : ℚ_[2]) ^ 3 * xp +
                  32 * (q : ℚ_[2]) ^ 4 =
                xp ^ 4 + (8 * (q : ℚ_[2]) ^ 2 * xp ^ 2 - 32 * (q : ℚ_[2]) ^ 3 * xp +
                  32 * (q : ℚ_[2]) ^ 4) := by ring
          rw [hrew, padic_norm_add_eq_left_of_lt hrest_lt, norm_pow, hx_eq1, one_pow]
        have hyp_le1 : ‖yp ^ 2‖ ≤ 1 := by
          let x₀ : ℤ_[2] := ⟨xp, hx_eq1.le⟩
          have hz : yp ^ 2 =
              (((x₀ + 2 * (q : ℤ_[2])) * (x₀ - (q : ℤ_[2])) * (x₀ - 2 * (q : ℤ_[2])) : ℤ_[2]) :
                ℚ_[2]) := heq_p
          rw [hz]; exact PadicInt.norm_le_one _
        have hden_le : ‖4 * yp ^ 2‖ ≤ (4 : ℝ)⁻¹ := by
          rw [norm_mul, hnorm4]; linarith
        have hden_pos : 0 < ‖4 * yp ^ 2‖ :=
          norm_pos_iff.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 2 hyp_ne))
        rw [hx₂_cast, norm_div, hnum_1, one_lt_div hden_pos]
        linarith
  have hy₂_ne : y₂ ≠ 0 := by
    intro hy₂0
    have heq₂ : y₂ ^ 2 = (x₂ + 2 * (q : ℚ)) * (x₂ - (q : ℚ)) * (x₂ - 2 * (q : ℚ)) := by
      have h1 := ((x024AlgTwist q).toAffine.equation_iff x₂ y₂).mp h₂.1
      simp only [x024AlgTwist, cubicTwoTorsionCurve] at h1
      linear_combination h1
    rw [hy₂0, zero_pow two_ne_zero] at heq₂
    rcases mul_eq_zero.mp heq₂.symm with h12_0 | h3_0
    · rcases mul_eq_zero.mp h12_0 with h1_0 | h2_0
      · have hx₂_val : x₂ = -2 * (q : ℚ) := by linarith
        rw [hx₂_val] at hx₂_gt1
        push_cast at hx₂_gt1
        rw [norm_mul, norm_neg, hnorm2, hnq, mul_one] at hx₂_gt1
        norm_num at hx₂_gt1
      · have hx₂_val : x₂ = (q : ℚ) := by linarith
        rw [hx₂_val, Rat.cast_natCast, hnq] at hx₂_gt1
        linarith
    · have hx₂_val : x₂ = 2 * (q : ℚ) := by linarith
      rw [hx₂_val] at hx₂_gt1
      push_cast at hx₂_gt1
      rw [norm_mul, hnorm2, hnq, mul_one] at hx₂_gt1
      norm_num at hx₂_gt1
  exact ⟨x₂, y₂, h₂, h2P, hy₂_ne, hx₂_gt1, hgt_if_gt1⟩

/-- **Exact Rational Torsion Cardinality of `x024AlgTwist q` (`#E(ℚ)_tors = 4`)**:
For every positive integer `q` with `q % 8 = 5`, `torsionCard (x024AlgTwist q) = 4`. -/
theorem x024Twist_torsionCard {q : ℕ} (hq8 : q % 8 = 5) :
    torsionCard (x024AlgTwist q) = 4 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq_pos : 0 < q := by omega
  let _ : NeZero q := ⟨hq_pos.ne'⟩
  have hnot_tors_of_y_ne : ∀ {x y : ℚ} (h : (x024AlgTwist q).toAffine.Nonsingular x y),
      y ≠ 0 → ¬ IsOfFinAddOrder (Point.some x y h) := by
    intro x y h hy hfin
    obtain ⟨x₁, y₁, h₁, h2P₁, hy₁_ne, hx₁_gt1, _⟩ :=
      x024Twist_duplication_two_adic_growth hq8 h hy
    have hind : ∀ k : ℕ, ∃ (xk yk : ℚ) (hk : (x024AlgTwist q).toAffine.Nonsingular xk yk),
        (2 ^ (k + 1)) • Point.some x y h = Point.some xk yk hk ∧
        yk ≠ 0 ∧
        ‖(xk : ℚ_[2])‖ = (4 : ℝ) ^ k * ‖(x₁ : ℚ_[2])‖ := by
      intro k
      induction k with
      | zero =>
        exact ⟨x₁, y₁, h₁, by simpa using h2P₁, hy₁_ne, by simp⟩
      | succ k ih =>
        obtain ⟨xk, yk, hk, hpow_k, hyk_ne, hnorm_k⟩ := ih
        have hxk_gt1 : 1 < ‖(xk : ℚ_[2])‖ := by
          have h4k_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          nlinarith
        obtain ⟨xk1, yk1, hk1, h2Pk, hyk1_ne, _, hgrow⟩ :=
          x024Twist_duplication_two_adic_growth hq8 hk hyk_ne
        refine ⟨xk1, yk1, hk1, ?_, hyk1_ne, ?_⟩
        · rw [pow_succ', mul_nsmul', hpow_k, h2Pk]
        · rw [hgrow hxk_gt1, hnorm_k, pow_succ']; ring
    obtain ⟨m, hm_pos, hm_zero⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    let f_idx : Fin (m + 1) → Fin m := fun j ↦
      ⟨(2 ^ (j.1 + 1)) % m, Nat.mod_lt _ hm_pos⟩
    have hnot_inj : ¬ Function.Injective f_idx := by
      intro hinj
      have hle := Fintype.card_le_of_injective f_idx hinj
      simp at hle
    unfold Function.Injective at hnot_inj
    push Not at hnot_inj
    obtain ⟨i, j, hij_mod, hij_ne⟩ := hnot_inj
    have hmod_eq : (2 ^ (i.1 + 1)) % m = (2 ^ (j.1 + 1)) % m := congrArg Fin.val hij_mod
    have hnsmul_mod : ∀ n : ℕ, (n % m) • Point.some x y h = n • Point.some x y h := by
      intro n
      conv_rhs => rw [← Nat.div_add_mod n m]
      rw [add_nsmul, mul_comm, mul_nsmul', hm_zero, nsmul_zero, zero_add]
    have hpt_eq :
        (2 ^ (i.1 + 1)) • Point.some x y h = (2 ^ (j.1 + 1)) • Point.some x y h := by
      rw [← hnsmul_mod (2 ^ (i.1 + 1)), ← hnsmul_mod (2 ^ (j.1 + 1)), hmod_eq]
    obtain ⟨xi, yi, hi, hpi, _, hni⟩ := hind i.1
    obtain ⟨xj, yj, hj, hpj, _, hnj⟩ := hind j.1
    rw [hpi, hpj] at hpt_eq
    have hxi_xj : xi = xj := by injection hpt_eq
    have hnorm_eq : (4 : ℝ) ^ i.1 * ‖(x₁ : ℚ_[2])‖ = (4 : ℝ) ^ j.1 * ‖(x₁ : ℚ_[2])‖ := by
      rw [← hni, ← hnj, hxi_xj]
    have hx₁_pos : 0 < ‖(x₁ : ℚ_[2])‖ := by linarith
    have hpow_eq : (4 : ℝ) ^ i.1 = (4 : ℝ) ^ j.1 := mul_right_cancel₀ hx₁_pos.ne' hnorm_eq
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · have : (4 : ℝ) ^ i.1 < (4 : ℝ) ^ j.1 := pow_lt_pow_right₀ (by norm_num) hlt
      linarith
    · exact hij_ne (Fin.ext heq)
    · have : (4 : ℝ) ^ j.1 < (4 : ℝ) ^ i.1 := pow_lt_pow_right₀ (by norm_num) hgt
      linarith
  -- Every torsion point on `x024AlgTwist q` is therefore `2`-torsion (`card = 4`):
  have heq_two_tors :
      ∀ Q : (x024AlgTwist q).toAffine.Point,
        IsOfFinAddOrder Q ↔ Q ∈ nsmulTorsionSubgroup (x024AlgTwist q).toAffine.Point 2 := by
    intro Q
    constructor
    · intro hfin
      rcases Q with _ | ⟨x, y, h⟩
      · exact (nsmulTorsionSubgroup _ 2).zero_mem
      · have hy0 : y = 0 := by
          by_contra hy_ne
          exact hnot_tors_of_y_ne h hy_ne hfin
        subst hy0
        change (2 : ℕ) • Point.some x 0 h = 0
        rw [two_nsmul, Point.add_self_of_Y_eq]
        unfold WeierstrassCurve.Affine.negY
        simp [x024AlgTwist, cubicTwoTorsionCurve]
    · intro h2Q
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, two_pos, h2Q⟩
  let e_tors : {Q : (x024AlgTwist q).toAffine.Point // IsOfFinAddOrder Q} ≃
      nsmulTorsionSubgroup (x024AlgTwist q).toAffine.Point 2 :=
    { toFun := fun ⟨Q, hQ⟩ ↦ ⟨Q, (heq_two_tors Q).mp hQ⟩
      invFun := fun ⟨Q, hQ⟩ ↦ ⟨Q, (heq_two_tors Q).mpr hQ⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  unfold torsionCard
  rw [Nat.card_congr e_tors]
  exact card_rational_two_torsion_cubic
    (x024Twist_h12 hq_pos) (x024Twist_h23 hq_pos) (x024Twist_h31 hq_pos)

/-- For every prime `q` with `q % 24 = 5`, `(x024AlgTwist q)(ℚ)` consists strictly of its four
rational `2`-torsion points: `Nat.card (x024AlgTwist q).toAffine.Point = 4`. -/
theorem x024Twist_card_rational_points (q : ℕ) [hq : Fact q.Prime] (hq24 : q % 24 = 5) :
    Nat.card (x024AlgTwist q).toAffine.Point = 4 := by
  have hall_tors := (x024Twist_twoSelmer_shaTwo_rankZero q hq24).2.2.2.2.2.2.2.2
  let e_all : (x024AlgTwist q).toAffine.Point ≃
      {Q : (x024AlgTwist q).toAffine.Point // IsOfFinAddOrder Q} :=
    { toFun := fun Q ↦ ⟨Q, hall_tors Q⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr e_all]
  exact x024Twist_torsionCard (by omega)


/-- Reusable `p`-adic coefficient and residue-model reduction lemma for
`W_p = (x024AlgTwist q).baseChange ℚ_[p]`. -/
theorem x024Twist_padic_coeffs_and_reduction (q p : ℕ) [hq : Fact q.Prime] [Fact p.Prime]
    (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    letI : NeZero q := ⟨hq.1.ne_zero⟩
    let W_p : WeierstrassCurve ℚ_[p] := (x024AlgTwist q).baseChange ℚ_[p]
    letI : WeierstrassCurve.IsMinimal ℤ_[p] W_p :=
      (x024Twist_isGlobalMinimalModel q hq2 hq3).2 p
    (W_p.a₁ = 0 ∧ W_p.a₂ = -(q : ℚ_[p]) ∧ W_p.a₃ = 0 ∧
      W_p.a₄ = -4 * (q : ℚ_[p]) ^ 2 ∧ W_p.a₆ = 4 * (q : ℚ_[p]) ^ 3) ∧
    ((W_p.reduction ℤ_[p]).a₁ = 0 ∧
      (W_p.reduction ℤ_[p]).a₂ = -IsLocalRing.residue ℤ_[p] (q : ℤ_[p]) ∧
      (W_p.reduction ℤ_[p]).a₃ = 0 ∧
      (W_p.reduction ℤ_[p]).a₄ = -4 * (IsLocalRing.residue ℤ_[p] (q : ℤ_[p])) ^ 2 ∧
      (W_p.reduction ℤ_[p]).a₆ = 4 * (IsLocalRing.residue ℤ_[p] (q : ℤ_[p])) ^ 3) := by
  let _ : NeZero q := ⟨hq.1.ne_zero⟩
  let W_p : WeierstrassCurve ℚ_[p] := (x024AlgTwist q).baseChange ℚ_[p]
  let _ : WeierstrassCurve.IsMinimal ℤ_[p] W_p :=
    (x024Twist_isGlobalMinimalModel q hq2 hq3).2 p
  have _ : WeierstrassCurve.IsIntegral ℤ_[p] W_p := inferInstance
  have hc : W_p.a₁ = 0 ∧ W_p.a₂ = -(q : ℚ_[p]) ∧ W_p.a₃ = 0 ∧
      W_p.a₄ = -4 * (q : ℚ_[p]) ^ 2 ∧ W_p.a₆ = 4 * (q : ℚ_[p]) ^ 3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [W_p, x024AlgTwist, cubicTwoTorsionCurve, WeierstrassCurve.baseChange,
        WeierstrassCurve.map] <;> ring
  have h1 : (W_p.integralModel ℤ_[p]).a₁ = 0 :=
    Subtype.val_injective (by simpa [hc.1] using WeierstrassCurve.integralModel_a₁_eq ℤ_[p] W_p)
  have h2 : (W_p.integralModel ℤ_[p]).a₂ = -(q : ℤ_[p]) :=
    Subtype.val_injective (by simpa [hc.2.1] using WeierstrassCurve.integralModel_a₂_eq ℤ_[p] W_p)
  have h3 : (W_p.integralModel ℤ_[p]).a₃ = 0 :=
    Subtype.val_injective (by simpa [hc.2.2.1] using WeierstrassCurve.integralModel_a₃_eq ℤ_[p] W_p)
  have h4 : (W_p.integralModel ℤ_[p]).a₄ = -4 * (q : ℤ_[p]) ^ 2 :=
    Subtype.val_injective ((WeierstrassCurve.integralModel_a₄_eq ℤ_[p] W_p).trans hc.2.2.2.1)
  have h6 : (W_p.integralModel ℤ_[p]).a₆ = 4 * (q : ℤ_[p]) ^ 3 :=
    Subtype.val_injective ((WeierstrassCurve.integralModel_a₆_eq ℤ_[p] W_p).trans hc.2.2.2.2)
  refine ⟨hc, ?_, ?_, ?_, ?_, ?_⟩
  · change IsLocalRing.residue ℤ_[p] (W_p.integralModel ℤ_[p]).a₁ = 0; rw [h1, map_zero]
  · change IsLocalRing.residue ℤ_[p] (W_p.integralModel ℤ_[p]).a₂ = _; rw [h2, map_neg]
  · change IsLocalRing.residue ℤ_[p] (W_p.integralModel ℤ_[p]).a₃ = 0; rw [h3, map_zero]
  · change IsLocalRing.residue ℤ_[p] (W_p.integralModel ℤ_[p]).a₄ = _
    rw [h4, map_mul, map_neg, map_ofNat, map_pow]
  · change IsLocalRing.residue ℤ_[p] (W_p.integralModel ℤ_[p]).a₆ = _
    rw [h6, map_mul, map_ofNat, map_pow]

/-- Sufficient `X`-partial criterion for membership in `nonsingularReductionSubgroup ℤ_[p] W_p` on
`W_p = (x024AlgTwist q).baseChange ℚ_[p]`: an integral point `(x, y)` (`‖x‖ ≤ 1`) lies in `H_p`
whenever `3 * x_bar ^ 2 - 2 * q_bar * x_bar - 4 * q_bar ^ 2 ≠ 0` in `IsLocalRing.ResidueField ℤ_[p]`. -/
theorem x024Twist_mem_nonsingularReduction_of_residue_dx {q p : ℕ}
    [hq : Fact q.Prime] [Fact p.Prime] (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    letI : NeZero q := ⟨hq.1.ne_zero⟩
    letI : WeierstrassCurve.IsMinimal ℤ_[p] ((x024AlgTwist q).baseChange ℚ_[p]) :=
      (x024Twist_isGlobalMinimalModel q hq2 hq3).2 p
    ∀ {x y : ℚ_[p]} (h : ((x024AlgTwist q).baseChange ℚ_[p]).toAffine.Nonsingular x y)
      (hx_le : ‖x‖ ≤ 1),
      3 * (IsLocalRing.residue ℤ_[p] (⟨x, hx_le⟩ : ℤ_[p])) ^ 2 -
        2 * IsLocalRing.residue ℤ_[p] (q : ℤ_[p]) *
          IsLocalRing.residue ℤ_[p] (⟨x, hx_le⟩ : ℤ_[p]) -
        4 * (IsLocalRing.residue ℤ_[p] (q : ℤ_[p])) ^ 2 ≠ 0 →
      Point.some x y h ∈
        nonsingularReductionSubgroup ℤ_[p] ((x024AlgTwist q).baseChange ℚ_[p]) := by
  let _ : NeZero q := ⟨hq.1.ne_zero⟩
  let W_p : WeierstrassCurve ℚ_[p] := (x024AlgTwist q).baseChange ℚ_[p]
  let _ : WeierstrassCurve.IsMinimal ℤ_[p] W_p :=
    (x024Twist_isGlobalMinimalModel q hq2 hq3).2 p
  have _ : WeierstrassCurve.IsIntegral ℤ_[p] W_p := inferInstance
  obtain ⟨_, hbar⟩ := x024Twist_padic_coeffs_and_reduction q p hq2 hq3
  intro x y h hx_le hdx_ne
  let x₀ : ℤ_[p] := ⟨x, hx_le⟩
  have hx_int : ∃ z₀ : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] z₀ = x := ⟨x₀, rfl⟩
  obtain ⟨y₀, hy₀⟩ := exists_integral_y_of_integral_x ℤ_[p] h.1 hx_int
  rw [mem_nonsingularReductionSubgroup_iff]
  right
  refine ⟨x₀, y₀, rfl, hy₀, ?_⟩
  have heq_R : (W_p.integralModel ℤ_[p]).toAffine.Equation x₀ y₀ := by
    rw [WeierstrassCurve.Affine.equation_iff]
    apply IsFractionRing.injective ℤ_[p] ℚ_[p]
    simp only [map_add, map_mul, map_pow, hy₀,
      WeierstrassCurve.integralModel_a₁_eq, WeierstrassCurve.integralModel_a₂_eq,
      WeierstrassCurve.integralModel_a₃_eq, WeierstrassCurve.integralModel_a₄_eq,
      WeierstrassCurve.integralModel_a₆_eq]
    exact (W_p.toAffine.equation_iff x y).mp h.1
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨heq_R.map (IsLocalRing.residue ℤ_[p]), Or.inl ?_⟩
  change (W_p.reduction ℤ_[p]).a₁ * IsLocalRing.residue ℤ_[p] y₀ -
    (3 * (IsLocalRing.residue ℤ_[p] x₀) ^ 2 +
      2 * (W_p.reduction ℤ_[p]).a₂ * IsLocalRing.residue ℤ_[p] x₀ +
      (W_p.reduction ℤ_[p]).a₄) ≠ 0
  rw [hbar.1, hbar.2.1, hbar.2.2.2.1]
  intro h0
  apply hdx_ne
  linear_combination -h0

/-- Necessary criterion for a `2`-torsion point `(e₀, 0)` (`e₀ : ℤ_[p]`) to lie outside
`nonsingularReductionSubgroup ℤ_[p] W_p`: if `3 * e_bar ^ 2 - 2 * q_bar * e_bar - 4 * q_bar ^ 2 = 0` in
`IsLocalRing.ResidueField ℤ_[p]`, then `Point.some (e₀ : ℚ_[p]) 0 h ∉ H_p`. -/
theorem x024Twist_torsion_not_mem_nonsingularReduction {q p : ℕ}
    [hq : Fact q.Prime] [Fact p.Prime] (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    letI : NeZero q := ⟨hq.1.ne_zero⟩
    letI : WeierstrassCurve.IsMinimal ℤ_[p] ((x024AlgTwist q).baseChange ℚ_[p]) :=
      (x024Twist_isGlobalMinimalModel q hq2 hq3).2 p
    ∀ (e₀ : ℤ_[p]) (h : ((x024AlgTwist q).baseChange ℚ_[p]).toAffine.Nonsingular (e₀ : ℚ_[p]) 0),
      3 * (IsLocalRing.residue ℤ_[p] e₀) ^ 2 -
        2 * IsLocalRing.residue ℤ_[p] (q : ℤ_[p]) * IsLocalRing.residue ℤ_[p] e₀ -
        4 * (IsLocalRing.residue ℤ_[p] (q : ℤ_[p])) ^ 2 = 0 →
      Point.some (e₀ : ℚ_[p]) 0 h ∉
        nonsingularReductionSubgroup ℤ_[p] ((x024AlgTwist q).baseChange ℚ_[p]) := by
  let _ : NeZero q := ⟨hq.1.ne_zero⟩
  let W_p : WeierstrassCurve ℚ_[p] := (x024AlgTwist q).baseChange ℚ_[p]
  let _ : WeierstrassCurve.IsMinimal ℤ_[p] W_p :=
    (x024Twist_isGlobalMinimalModel q hq2 hq3).2 p
  obtain ⟨_, hbar⟩ := x024Twist_padic_coeffs_and_reduction q p hq2 hq3
  intro e₀ h hdx0 hmem
  rw [mem_nonsingularReductionSubgroup_iff] at hmem
  rcases hmem with hnot_int | ⟨x₀, y₀, hx₀, hy₀, hns_bar⟩
  · exact hnot_int ⟨e₀, rfl⟩
  · have hx₀_eq : x₀ = e₀ := Subtype.val_injective hx₀
    have hy₀_eq : y₀ = 0 := Subtype.val_injective hy₀
    rw [hx₀_eq, hy₀_eq, WeierstrassCurve.Affine.nonsingular_iff'] at hns_bar
    rcases hns_bar.2 with hdx | hdy
    · apply hdx
      change (W_p.reduction ℤ_[p]).a₁ * IsLocalRing.residue ℤ_[p] 0 -
        (3 * (IsLocalRing.residue ℤ_[p] e₀) ^ 2 +
          2 * (W_p.reduction ℤ_[p]).a₂ * IsLocalRing.residue ℤ_[p] e₀ +
          (W_p.reduction ℤ_[p]).a₄) = 0
      rw [hbar.1, hbar.2.1, hbar.2.2.2.1, map_zero]
      linear_combination -hdx0
    · apply hdy
      change 2 * IsLocalRing.residue ℤ_[p] 0 +
        (W_p.reduction ℤ_[p]).a₁ * IsLocalRing.residue ℤ_[p] e₀ +
        (W_p.reduction ℤ_[p]).a₃ = 0
      rw [hbar.1, hbar.2.2.1, map_zero]
      ring

/-- At every prime `p ∉ {2, 3, q}`, `x024AlgTwist q` has good reduction and
`localTamagawaNumber (x024AlgTwist q) p = 1`. -/
theorem x024Twist_localTamagawaNumber_of_not_bad {q : ℕ} [hq : Fact q.Prime]
    (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hpq : p ≠ q) :
    localTamagawaNumber (x024AlgTwist q) p = 1 := by
  let _ : NeZero q := ⟨hq.1.ne_zero⟩
  refine localTamagawaNumber_eq_one_of_not_dvd_Δ (x024Twist_isGlobalMinimalModel q hq2 hq3) p
    (Δ₀ := 2304 * (q : ℤ) ^ 6) (by rw [x024AlgTwist_Δ]; push_cast; rfl) ?_
  intro hdvd
  have hnat : p ∣ ((2304 * (q : ℤ) ^ 6 : ℤ)).natAbs := Int.natCast_dvd.mp hdvd
  have hnatAbs : ((2304 * (q : ℤ) ^ 6 : ℤ)).natAbs = 2 ^ 8 * 3 ^ 2 * q ^ 6 := by
    have hnonneg : (0 : ℤ) ≤ 2304 * (q : ℤ) ^ 6 := by positivity
    have hcast : (((2304 * (q : ℤ) ^ 6 : ℤ).natAbs : ℕ) : ℤ) =
        ((2 ^ 8 * 3 ^ 2 * q ^ 6 : ℕ) : ℤ) := by
      rw [Int.natAbs_of_nonneg hnonneg]; push_cast; norm_num
    exact Nat.cast_injective hcast
  rw [hnatAbs] at hnat
  rcases hp.1.dvd_mul.mp hnat with hd23 | hdq
  · rcases hp.1.dvd_mul.mp hd23 with hd2 | hd3
    · exact hp2 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two p
        (hp.1.dvd_of_dvd_pow hd2)).resolve_left hp.1.ne_one)
    · exact hp3 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three p
        (hp.1.dvd_of_dvd_pow hd3)).resolve_left hp.1.ne_one)
  · exact hpq ((hq.1.eq_one_or_self_of_dvd p
      (hp.1.dvd_of_dvd_pow hdq)).resolve_left hp.1.ne_one)

/-- **Exact `2`-Adic Local Tamagawa Number `c_2(x024AlgTwist q) = 2` (`q` prime, `q % 8 = 5`)**. -/
theorem x024Twist_localTamagawaNumber_two {q : ℕ} [hq : Fact q.Prime] (hq24 : q % 24 = 5) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    localTamagawaNumber (x024AlgTwist q) 2 = 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq2 : q ≠ 2 := by omega
  have hq3 : q ≠ 3 := by omega
  have hq8 : q % 8 = 5 := by omega
  let _ : NeZero q := ⟨hq.1.ne_zero⟩
  have hmin := x024Twist_isGlobalMinimalModel q hq2 hq3
  let W₂ : WeierstrassCurve ℚ_[2] := (x024AlgTwist q).baseChange ℚ_[2]
  let _ : WeierstrassCurve.IsMinimal ℤ_[2] W₂ := hmin.2 2
  have _ : W₂.IsElliptic :=
    cubicTwoTorsionCurve_baseChange_isElliptic
      (x024Twist_h12 hq.1.pos) (x024Twist_h23 hq.1.pos) (x024Twist_h31 hq.1.pos)
  rw [localTamagawaNumber_eq_index_of_isGlobalMinimalModel hmin 2]
  unfold AddSubgroup.index
  let H₂ := nonsingularReductionSubgroup ℤ_[2] W₂
  obtain ⟨hc, _⟩ := x024Twist_padic_coeffs_and_reduction q 2 hq2 hq3
  have hnorm2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := Padic.norm_p (p := 2)
  have hnq : ‖(q : ℚ_[2])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd (by omega)
  have hchar2 : (2 : IsLocalRing.ResidueField ℤ_[2]) = 0 := by
    change IsLocalRing.residue ℤ_[2] 2 = 0
    rw [padicInt_residue_eq_zero_iff_norm_lt_one]
    change ‖(2 : ℚ_[2])‖ < 1
    rw [hnorm2]; norm_num
  -- Every point `(x, y)` on `W₂` with `1 ≤ ‖x‖` lies in `H₂`:
  have hmem_of_ge1 : ∀ {x y : ℚ_[2]} (h : W₂.toAffine.Nonsingular x y),
      1 ≤ ‖x‖ → Point.some x y h ∈ H₂ := by
    intro x y h hx_ge1
    rcases lt_or_eq_of_le hx_ge1 with hx_gt1 | hx_eq1
    · exact mem_nonsingularReductionSubgroup_of_one_lt_norm h hx_gt1
    · refine x024Twist_mem_nonsingularReduction_of_residue_dx hq2 hq3 h hx_eq1.symm.le ?_
      set x_bar := IsLocalRing.residue ℤ_[2] (⟨x, hx_eq1.symm.le⟩ : ℤ_[2])
      set q_bar := IsLocalRing.residue ℤ_[2] (q : ℤ_[2])
      have hrew : 3 * x_bar ^ 2 - 2 * q_bar * x_bar - 4 * q_bar ^ 2 = x_bar ^ 2 := by
        have h3 : (3 : IsLocalRing.ResidueField ℤ_[2]) = 2 + 1 := by ring
        have h4 : (4 : IsLocalRing.ResidueField ℤ_[2]) = 2 * 2 := by ring
        rw [h3, h4, hchar2]; ring
      rw [hrew]
      have hx_ne0 : x_bar ≠ 0 := by
        intro h0
        have hlt := (padicInt_residue_eq_zero_iff_norm_lt_one ⟨x, hx_eq1.symm.le⟩).mp h0
        change ‖x‖ < 1 at hlt
        linarith
      exact pow_ne_zero 2 hx_ne0
  -- `T₃ = (2q, 0) ∉ H₂`:
  have hT₃_ns : W₂.toAffine.Nonsingular ((2 * (q : ℤ_[2]) : ℤ_[2]) : ℚ_[2]) 0 := by
    refine (W₂.toAffine.equation_iff_nonsingular).mp ?_
    rw [cubicTwoTorsionCurve_equation_iff]
    change (0 : ℚ_[2]) ^ 2 =
      (2 * (q : ℚ_[2]) - algebraMap ℚ ℚ_[2] (-2 * (q : ℚ))) *
      (2 * (q : ℚ_[2]) - algebraMap ℚ ℚ_[2] (q : ℚ)) *
      (2 * (q : ℚ_[2]) - algebraMap ℚ ℚ_[2] (2 * (q : ℚ)))
    simp
  let T₃ : W₂.toAffine.Point := Point.some ((2 * (q : ℤ_[2]) : ℤ_[2]) : ℚ_[2]) 0 hT₃_ns
  have hT₃_not_mem : T₃ ∉ H₂ := by
    refine x024Twist_torsion_not_mem_nonsingularReduction hq2 hq3 (2 * (q : ℤ_[2])) hT₃_ns ?_
    rw [map_mul, map_ofNat, hchar2]
    have h4 : (4 : IsLocalRing.ResidueField ℤ_[2]) = 2 * 2 := by ring
    rw [h4, hchar2]; ring
  -- Every point `P ∉ H₂` satisfies `P - T₃ ∈ H₂`:
  have hcoset_cover : ∀ P : W₂.toAffine.Point, P ∈ H₂ ∨ P - T₃ ∈ H₂ := by
    intro P
    by_cases hP : P ∈ H₂
    · exact Or.inl hP
    · right
      rcases P with _ | ⟨x, y, h⟩
      · exact (hP H₂.zero_mem).elim
      · have hx_lt1 : ‖x‖ < 1 := not_le.mp fun hge ↦ hP (hmem_of_ge1 h hge)
        have hx_gt_q : (4 : ℝ)⁻¹ < ‖x‖ := x024Twist_padic_two_norm_gt_quarter hq8 h
        have hx_le_half : ‖x‖ ≤ (2 : ℝ)⁻¹ :=
          padic_norm_le_inv_p_of_lt_one (by simpa using hx_lt1)
        have hu_norm : ‖x / 2‖ = 1 := by
          apply le_antisymm
          · rw [norm_div, hnorm2]; norm_num; linarith
          · by_contra hnot
            have hu_lt : ‖x / 2‖ < 1 := not_le.mp hnot
            have hu_half : ‖x / 2‖ ≤ (2 : ℝ)⁻¹ :=
              padic_norm_le_inv_p_of_lt_one (by simpa using hu_lt)
            rw [norm_div, hnorm2] at hu_half; norm_num at hu_half; linarith
        let u : ℤ_[2] := ⟨x / 2, hu_norm.le⟩
        have hx_u : x = 2 * (u : ℚ_[2]) := by change x = 2 * (x / 2); ring
        by_cases hx_eq : x = ((2 * (q : ℤ_[2]) : ℤ_[2]) : ℚ_[2])
        · have hy0 : y = 0 := by
            have heq := (cubicTwoTorsionCurve_equation_iff (-2 * (q : ℚ)) (q : ℚ) (2 * (q : ℚ)) x y).mp h.1
            have hx_eq' : x = 2 * (q : ℚ_[2]) := hx_eq
            rw [hx_eq'] at heq
            have hy2 : y ^ 2 = 0 := by rw [heq]; simp
            exact sq_eq_zero_iff.mp hy2
          have hP_eq : Point.some x y h = T₃ := by subst hx_eq; subst hy0; rfl
          rw [hP_eq, sub_self]; exact H₂.zero_mem
        · have hnegY_T₃ : W₂.toAffine.negY ((2 * (q : ℤ_[2]) : ℤ_[2]) : ℚ_[2]) 0 = 0 := by
            unfold WeierstrassCurve.Affine.negY
            change -(0 : ℚ_[2]) - W₂.a₁ * _ - W₂.a₃ = 0
            rw [hc.1, hc.2.2.1]; ring
          rw [sub_eq_add_neg]
          change Point.some x y h + (-Point.some _ 0 hT₃_ns) ∈ H₂
          rw [Point.neg_some, Point.add_of_X_ne hx_eq]
          set e₃ : ℚ_[2] := ((2 * (q : ℤ_[2]) : ℤ_[2]) : ℚ_[2])
          have he₃_val : e₃ = 2 * (q : ℚ_[2]) := rfl
          set L_val := W₂.toAffine.slope x e₃ y (W₂.toAffine.negY e₃ 0)
          have hL_eq : L_val = y / (x - e₃) := by
            change W₂.toAffine.slope x e₃ y (W₂.toAffine.negY e₃ 0) = y / (x - e₃)
            rw [hnegY_T₃, WeierstrassCurve.Affine.slope_of_X_ne hx_eq, sub_zero]
          have hx_sub_ne : x - 2 * (q : ℚ_[2]) ≠ 0 := sub_ne_zero.mpr hx_eq
          have haddX_eq : W₂.toAffine.addX x e₃ L_val = 2 * (q : ℚ_[2]) * x / (x - 2 * (q : ℚ_[2])) := by
            have heq := (cubicTwoTorsionCurve_equation_iff (-2 * (q : ℚ)) (q : ℚ) (2 * (q : ℚ)) x y).mp h.1
            simp only [map_neg, map_mul, map_ofNat, map_natCast] at heq
            unfold WeierstrassCurve.Affine.addX
            change L_val ^ 2 + W₂.a₁ * L_val - W₂.a₂ - x - e₃ = _
            rw [hc.1, hc.2.1, hL_eq, he₃_val]
            have hstep :
                (y / (x - 2 * (q : ℚ_[2]))) ^ 2 + 0 * (y / (x - 2 * (q : ℚ_[2]))) -
                    -(q : ℚ_[2]) - x - 2 * (q : ℚ_[2]) =
                  (y ^ 2 - (x + (q : ℚ_[2])) * (x - 2 * (q : ℚ_[2])) ^ 2) /
                    (x - 2 * (q : ℚ_[2])) ^ 2 := by
              field_simp [hx_sub_ne]; ring
            rw [hstep, heq]
            have hnum :
                (x - -2 * (q : ℚ_[2])) * (x - (q : ℚ_[2])) * (x - 2 * (q : ℚ_[2])) -
                    (x + (q : ℚ_[2])) * (x - 2 * (q : ℚ_[2])) ^ 2 =
                  (2 * (q : ℚ_[2]) * x) * (x - 2 * (q : ℚ_[2])) := by ring
            rw [hnum]
            field_simp [hx_sub_ne]
          apply hmem_of_ge1
          rw [haddX_eq, hx_u]
          have hden_le : ‖2 * (u : ℚ_[2]) - 2 * (q : ℚ_[2])‖ ≤ (4 : ℝ)⁻¹ := by
            rcases padicInt_two_dichotomy u with ⟨_, hu0⟩ | ⟨_, hu1⟩
            · change ‖(u : ℚ_[2])‖ < 1 at hu0; linarith
            · obtain ⟨tu, htu⟩ := (PadicInt.norm_lt_one_iff_dvd (u - 1)).mp hu1
              have hu_t : (u : ℚ_[2]) = 1 + 2 * (tu : ℚ_[2]) :=
                congrArg Subtype.val (show u = 1 + 2 * tu by norm_num at htu ⊢; linear_combination htu)
              have hq_t : (q : ℚ_[2]) = 1 + 2 * ((q / 2 : ℕ) : ℚ_[2]) := by
                have hnat : q = 1 + 2 * (q / 2) := by omega
                conv_lhs => rw [hnat]
                push_cast; ring
              have hrew : 2 * (u : ℚ_[2]) - 2 * (q : ℚ_[2]) =
                  4 * ((tu : ℚ_[2]) - ((q / 2 : ℕ) : ℚ_[2])) := by
                rw [hu_t, hq_t]; ring
              have hnorm4 : ‖(4 : ℚ_[2])‖ = (4 : ℝ)⁻¹ := by
                have : (4 : ℚ_[2]) = (2 : ℚ_[2]) ^ 2 := by norm_num
                rw [this, norm_pow, hnorm2]; norm_num
              rw [hrew, norm_mul, hnorm4]
              have hle1 : ‖(tu : ℚ_[2]) - ((q / 2 : ℕ) : ℚ_[2])‖ ≤ 1 :=
                PadicInt.norm_le_one (tu - ((q / 2 : ℕ) : ℤ_[2]))
              linarith
          have hnum_eq : ‖2 * (q : ℚ_[2]) * (2 * (u : ℚ_[2]))‖ = (4 : ℝ)⁻¹ := by
            rw [norm_mul, norm_mul, norm_mul, hnorm2, hnq, hu_norm]; norm_num
          have hden_pos : 0 < ‖2 * (u : ℚ_[2]) - 2 * (q : ℚ_[2])‖ := by
            rw [← hx_u]; exact norm_pos_iff.mpr hx_sub_ne
          rw [norm_div, hnum_eq, one_le_div hden_pos]
          exact hden_le
  let f_bool : Bool → (W₂.toAffine.Point ⧸ H₂) :=
    fun b ↦ if b then QuotientAddGroup.mk T₃ else 0
  have hf_bij : Function.Bijective f_bool := by
    refine ⟨?_, ?_⟩
    · intro b₁ b₂ h12
      cases b₁ <;> cases b₂
      · rfl
      · exact (hT₃_not_mem ((QuotientAddGroup.eq_zero_iff T₃).mp h12.symm)).elim
      · exact (hT₃_not_mem ((QuotientAddGroup.eq_zero_iff T₃).mp h12)).elim
      · rfl
    · intro c
      obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective c
      rcases hcoset_cover P with hP0 | hPT
      · exact ⟨false, ((QuotientAddGroup.eq_zero_iff P).mpr hP0).symm⟩
      · refine ⟨true, ?_⟩
        dsimp [f_bool]
        symm
        rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
        exact hPT
  rw [← Nat.card_congr (Equiv.ofBijective f_bool hf_bij)]
  simp

/-- **Exact `3`-Adic Local Tamagawa Number `c_3(x024AlgTwist q) = 2` (`q` prime, `q ≠ 2, 3`)**. -/
theorem x024Twist_localTamagawaNumber_three {q : ℕ} [hq : Fact q.Prime]
    (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    localTamagawaNumber (x024AlgTwist q) 3 = 2 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : NeZero q := ⟨hq.1.ne_zero⟩
  have hmin := x024Twist_isGlobalMinimalModel q hq2 hq3
  let W₃ : WeierstrassCurve ℚ_[3] := (x024AlgTwist q).baseChange ℚ_[3]
  let _ : WeierstrassCurve.IsMinimal ℤ_[3] W₃ := hmin.2 3
  have _ : W₃.IsElliptic :=
    cubicTwoTorsionCurve_baseChange_isElliptic
      (x024Twist_h12 hq.1.pos) (x024Twist_h23 hq.1.pos) (x024Twist_h31 hq.1.pos)
  rw [localTamagawaNumber_eq_index_of_isGlobalMinimalModel hmin 3]
  unfold AddSubgroup.index
  let H₃ := nonsingularReductionSubgroup ℤ_[3] W₃
  obtain ⟨hc, _⟩ := x024Twist_padic_coeffs_and_reduction q 3 hq2 hq3
  have hnorm3 : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := Padic.norm_p (p := 3)
  have h3_nd_q : ¬ (3 ∣ q) := fun hd ↦
    hq3 ((hq.1.eq_one_or_self_of_dvd 3 hd).resolve_left (by decide)).symm
  have hnq : ‖(q : ℚ_[3])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd h3_nd_q
  have hchar3 : (3 : IsLocalRing.ResidueField ℤ_[3]) = 0 := by
    change IsLocalRing.residue ℤ_[3] 3 = 0
    rw [padicInt_residue_eq_zero_iff_norm_lt_one]
    change ‖(3 : ℚ_[3])‖ < 1
    rw [hnorm3]; norm_num
  -- Every point `(x, y)` on `W₃` with `1 ≤ ‖x - q‖` lies in `H₃`:
  have hmem_of_sub_ge1 : ∀ {x y : ℚ_[3]} (h : W₃.toAffine.Nonsingular x y),
      1 ≤ ‖x - (q : ℚ_[3])‖ → Point.some x y h ∈ H₃ := by
    intro x y h hsub_ge1
    by_cases hx_gt1 : 1 < ‖x‖
    · exact mem_nonsingularReductionSubgroup_of_one_lt_norm h hx_gt1
    · have hx_le1 : ‖x‖ ≤ 1 := not_lt.mp hx_gt1
      have hsub_le1 : ‖x - (q : ℚ_[3])‖ ≤ 1 := by
        rw [sub_eq_add_neg]
        exact (Padic.nonarchimedean _ _).trans (max_le hx_le1 (by rw [norm_neg, hnq]))
      have hsub_eq1 : ‖x - (q : ℚ_[3])‖ = 1 := le_antisymm hsub_le1 hsub_ge1
      refine x024Twist_mem_nonsingularReduction_of_residue_dx hq2 hq3 h hx_le1 ?_
      set x₀ : ℤ_[3] := ⟨x, hx_le1⟩
      set x_bar := IsLocalRing.residue ℤ_[3] x₀
      set q_bar := IsLocalRing.residue ℤ_[3] (q : ℤ_[3])
      have hrew : 3 * x_bar ^ 2 - 2 * q_bar * x_bar - 4 * q_bar ^ 2 = q_bar * (x_bar - q_bar) := by
        have h2 : (-2 : IsLocalRing.ResidueField ℤ_[3]) = 1 - 3 := by ring
        have h4 : (-4 : IsLocalRing.ResidueField ℤ_[3]) = -1 - 3 := by ring
        calc 3 * x_bar ^ 2 - 2 * q_bar * x_bar - 4 * q_bar ^ 2
            = 3 * (x_bar ^ 2 - q_bar * x_bar - q_bar ^ 2) + q_bar * (x_bar - q_bar) := by ring
          _ = q_bar * (x_bar - q_bar) := by rw [hchar3, zero_mul, zero_add]
      rw [hrew]
      have hq_bar_ne : q_bar ≠ 0 := by
        intro h0
        have hlt := (padicInt_residue_eq_zero_iff_norm_lt_one (q : ℤ_[3])).mp h0
        change ‖(q : ℚ_[3])‖ < 1 at hlt; linarith
      have hsub_ne : x_bar - q_bar ≠ 0 := by
        intro h0
        have hres0 : IsLocalRing.residue ℤ_[3] (x₀ - (q : ℤ_[3])) = 0 := by
          rw [map_sub]; exact h0
        have hlt := (padicInt_residue_eq_zero_iff_norm_lt_one (x₀ - (q : ℤ_[3]))).mp hres0
        change ‖x - (q : ℚ_[3])‖ < 1 at hlt; linarith
      exact mul_ne_zero hq_bar_ne hsub_ne
  -- `T₂ = (q, 0) ∉ H₃`:
  have hT₂_ns : W₃.toAffine.Nonsingular ((q : ℤ_[3]) : ℚ_[3]) 0 := by
    refine (W₃.toAffine.equation_iff_nonsingular).mp ?_
    rw [cubicTwoTorsionCurve_equation_iff]
    change (0 : ℚ_[3]) ^ 2 =
      ((q : ℚ_[3]) - algebraMap ℚ ℚ_[3] (-2 * (q : ℚ))) *
      ((q : ℚ_[3]) - algebraMap ℚ ℚ_[3] (q : ℚ)) *
      ((q : ℚ_[3]) - algebraMap ℚ ℚ_[3] (2 * (q : ℚ)))
    simp
  let T₂ : W₃.toAffine.Point := Point.some ((q : ℤ_[3]) : ℚ_[3]) 0 hT₂_ns
  have hT₂_not_mem : T₂ ∉ H₃ := by
    refine x024Twist_torsion_not_mem_nonsingularReduction hq2 hq3 (q : ℤ_[3]) hT₂_ns ?_
    set q_bar := IsLocalRing.residue ℤ_[3] (q : ℤ_[3])
    calc 3 * q_bar ^ 2 - 2 * q_bar * q_bar - 4 * q_bar ^ 2
        = -(3 : IsLocalRing.ResidueField ℤ_[3]) * q_bar ^ 2 := by ring
      _ = 0 := by rw [hchar3, neg_zero, zero_mul]
  -- Every `P ∉ H₃` satisfies `P - T₂ ∈ H₃`:
  have hcoset_cover : ∀ P : W₃.toAffine.Point, P ∈ H₃ ∨ P - T₂ ∈ H₃ := by
    intro P
    by_cases hP : P ∈ H₃
    · exact Or.inl hP
    · right
      rcases P with _ | ⟨x, y, h⟩
      · exact (hP H₃.zero_mem).elim
      · have hsub_lt1 : ‖x - (q : ℚ_[3])‖ < 1 := not_le.mp fun hge ↦ hP (hmem_of_sub_ge1 h hge)
        have hsub_le_third : ‖x - (q : ℚ_[3])‖ ≤ (3 : ℝ)⁻¹ :=
          padic_norm_le_inv_p_of_lt_one (by simpa using hsub_lt1)
        by_cases hx_eq : x = ((q : ℤ_[3]) : ℚ_[3])
        · have hy0 : y = 0 := by
            have heq := (cubicTwoTorsionCurve_equation_iff (-2 * (q : ℚ)) (q : ℚ) (2 * (q : ℚ)) x y).mp h.1
            rw [hx_eq] at heq
            have hy2 : y ^ 2 = 0 := by rw [heq]; simp
            exact sq_eq_zero_iff.mp hy2
          have hP_eq : Point.some x y h = T₂ := by subst hx_eq; subst hy0; rfl
          rw [hP_eq, sub_self]; exact H₃.zero_mem
        · have hnegY_T₂ : W₃.toAffine.negY ((q : ℤ_[3]) : ℚ_[3]) 0 = 0 := by
            unfold WeierstrassCurve.Affine.negY
            change -(0 : ℚ_[3]) - W₃.a₁ * _ - W₃.a₃ = 0
            rw [hc.1, hc.2.2.1]; ring
          rw [sub_eq_add_neg]
          change Point.some x y h + (-Point.some _ 0 hT₂_ns) ∈ H₃
          rw [Point.neg_some, Point.add_of_X_ne hx_eq]
          set e₂ : ℚ_[3] := ((q : ℤ_[3]) : ℚ_[3])
          have he₂_val : e₂ = (q : ℚ_[3]) := rfl
          set L_val := W₃.toAffine.slope x e₂ y (W₃.toAffine.negY e₂ 0)
          have hL_eq : L_val = y / (x - e₂) := by
            change W₃.toAffine.slope x e₂ y (W₃.toAffine.negY e₂ 0) = y / (x - e₂)
            rw [hnegY_T₂, WeierstrassCurve.Affine.slope_of_X_ne hx_eq, sub_zero]
          have hx_sub_ne : x - (q : ℚ_[3]) ≠ 0 := sub_ne_zero.mpr hx_eq
          have haddX_sub_eq :
              W₃.toAffine.addX x e₂ L_val - (q : ℚ_[3]) =
                -(3 : ℚ_[3]) * (q : ℚ_[3]) ^ 2 / (x - (q : ℚ_[3])) := by
            have heq := (cubicTwoTorsionCurve_equation_iff (-2 * (q : ℚ)) (q : ℚ) (2 * (q : ℚ)) x y).mp h.1
            simp only [map_neg, map_mul, map_ofNat, map_natCast] at heq
            unfold WeierstrassCurve.Affine.addX
            change L_val ^ 2 + W₃.a₁ * L_val - W₃.a₂ - x - e₂ - (q : ℚ_[3]) = _
            rw [hc.1, hc.2.1, hL_eq, he₂_val]
            have hstep :
                (y / (x - (q : ℚ_[3]))) ^ 2 + 0 * (y / (x - (q : ℚ_[3]))) -
                    -(q : ℚ_[3]) - x - (q : ℚ_[3]) - (q : ℚ_[3]) =
                  (y ^ 2 - (x + (q : ℚ_[3])) * (x - (q : ℚ_[3])) ^ 2) /
                    (x - (q : ℚ_[3])) ^ 2 := by
              field_simp [hx_sub_ne]; ring
            rw [hstep, heq]
            have hnum :
                (x - -2 * (q : ℚ_[3])) * (x - (q : ℚ_[3])) * (x - 2 * (q : ℚ_[3])) -
                    (x + (q : ℚ_[3])) * (x - (q : ℚ_[3])) ^ 2 =
                  (-(3 : ℚ_[3]) * (q : ℚ_[3]) ^ 2) * (x - (q : ℚ_[3])) := by ring
            rw [hnum]
            field_simp [hx_sub_ne]
          apply hmem_of_sub_ge1
          rw [haddX_sub_eq, norm_div, norm_mul, norm_neg, hnorm3, norm_pow, hnq,
            one_pow, mul_one, one_le_div (norm_pos_iff.mpr hx_sub_ne)]
          exact hsub_le_third
  let f_bool : Bool → (W₃.toAffine.Point ⧸ H₃) :=
    fun b ↦ if b then QuotientAddGroup.mk T₂ else 0
  have hf_bij : Function.Bijective f_bool := by
    refine ⟨?_, ?_⟩
    · intro b₁ b₂ h12
      cases b₁ <;> cases b₂
      · rfl
      · exact (hT₂_not_mem ((QuotientAddGroup.eq_zero_iff T₂).mp h12.symm)).elim
      · exact (hT₂_not_mem ((QuotientAddGroup.eq_zero_iff T₂).mp h12)).elim
      · rfl
    · intro c
      obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective c
      rcases hcoset_cover P with hP0 | hPT
      · exact ⟨false, ((QuotientAddGroup.eq_zero_iff P).mpr hP0).symm⟩
      · refine ⟨true, ?_⟩
        dsimp [f_bool]
        symm
        rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
        exact hPT
  rw [← Nat.card_congr (Equiv.ofBijective f_bool hf_bij)]
  simp

/-- **Exact `q`-Adic Local Tamagawa Number `c_q(x024AlgTwist q) = 4` (`q` prime, `q ≠ 2, 3`,
Kodaira Type `I_0^*` split)**. -/
theorem x024Twist_localTamagawaNumber_self {q : ℕ} [hq : Fact q.Prime]
    (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    localTamagawaNumber (x024AlgTwist q) q = 4 := by
  let _ : NeZero q := ⟨hq.1.ne_zero⟩
  have hmin := x024Twist_isGlobalMinimalModel q hq2 hq3
  let W_q : WeierstrassCurve ℚ_[q] := (x024AlgTwist q).baseChange ℚ_[q]
  let _ : WeierstrassCurve.IsMinimal ℤ_[q] W_q := hmin.2 q
  have _ : W_q.IsElliptic :=
    cubicTwoTorsionCurve_baseChange_isElliptic
      (x024Twist_h12 hq.1.pos) (x024Twist_h23 hq.1.pos) (x024Twist_h31 hq.1.pos)
  rw [localTamagawaNumber_eq_index_of_isGlobalMinimalModel hmin q]
  unfold AddSubgroup.index
  let H_q := nonsingularReductionSubgroup ℤ_[q] W_q
  obtain ⟨hc, _⟩ := x024Twist_padic_coeffs_and_reduction q q hq2 hq3
  have hnorm_q : ‖(q : ℚ_[q])‖ = (q : ℝ)⁻¹ := Padic.norm_p (p := q)
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.1.pos
  have hq_gt1_r : (1 : ℝ) < (q : ℝ) := Nat.one_lt_cast.mpr hq.1.one_lt
  have h2_nd : ¬ (q ∣ 2) := fun hd ↦
    hq2 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two q hd).resolve_left hq.1.ne_one)
  have h3_nd : ¬ (q ∣ 3) := fun hd ↦
    hq3 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three q hd).resolve_left hq.1.ne_one)
  have hn2 : ‖(2 : ℚ_[q])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd h2_nd
  have hn3 : ‖(3 : ℚ_[q])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd h3_nd
  have hchar_q : IsLocalRing.residue ℤ_[q] (q : ℤ_[q]) = 0 := by
    rw [padicInt_residue_eq_zero_iff_norm_lt_one]
    change ‖(q : ℚ_[q])‖ < 1
    rw [hnorm_q]
    exact inv_lt_one_of_one_lt₀ hq_gt1_r
  have h3_res_ne : (3 : IsLocalRing.ResidueField ℤ_[q]) ≠ 0 := by
    intro h0
    change IsLocalRing.residue ℤ_[q] (3 : ℤ_[q]) = 0 at h0
    have hlt := (padicInt_residue_eq_zero_iff_norm_lt_one (3 : ℤ_[q])).mp h0
    change ‖(3 : ℚ_[q])‖ < 1 at hlt; linarith
  -- Every point `(x, y)` on `W_q` with `1 ≤ ‖x‖` lies in `H_q`:
  have hmem_of_ge1 : ∀ {x y : ℚ_[q]} (h : W_q.toAffine.Nonsingular x y),
      1 ≤ ‖x‖ → Point.some x y h ∈ H_q := by
    intro x y h hx_ge1
    rcases lt_or_eq_of_le hx_ge1 with hx_gt1 | hx_eq1
    · exact mem_nonsingularReductionSubgroup_of_one_lt_norm h hx_gt1
    · refine x024Twist_mem_nonsingularReduction_of_residue_dx hq2 hq3 h hx_eq1.symm.le ?_
      rw [hchar_q]
      set x_bar := IsLocalRing.residue ℤ_[q] (⟨x, hx_eq1.symm.le⟩ : ℤ_[q])
      have hrew : 3 * x_bar ^ 2 - 2 * 0 * x_bar - 4 * 0 ^ 2 = 3 * x_bar ^ 2 := by ring
      rw [hrew]
      have hx_ne : x_bar ≠ 0 := by
        intro h0
        have hlt := (padicInt_residue_eq_zero_iff_norm_lt_one ⟨x, hx_eq1.symm.le⟩).mp h0
        change ‖x‖ < 1 at hlt; linarith
      exact mul_ne_zero h3_res_ne (pow_ne_zero 2 hx_ne)
  -- The three nontrivial `2`-torsion points `T₁ = (-2q, 0)`, `T₂ = (q, 0)`, `T₃ = (2q, 0)`:
  let h12 := x024Twist_h12 hq.1.pos
  let h23 := x024Twist_h23 hq.1.pos
  let h31 := x024Twist_h31 hq.1.pos
  let T₁ : W_q.toAffine.Point := cubicTorsionPt₁ h12 h23 h31
  let T₂ : W_q.toAffine.Point := cubicTorsionPt₂ h12 h23 h31
  let T₃ : W_q.toAffine.Point := cubicTorsionPt₃ h12 h23 h31
  have hT_not_mem : ∀ (e₀ : ℤ_[q]) (he_res : IsLocalRing.residue ℤ_[q] e₀ = 0)
      (h : W_q.toAffine.Nonsingular (e₀ : ℚ_[q]) 0),
      Point.some (e₀ : ℚ_[q]) 0 h ∉ H_q := by
    intro e₀ he_res h
    refine x024Twist_torsion_not_mem_nonsingularReduction hq2 hq3 e₀ h ?_
    rw [he_res, hchar_q]; ring
  have hT₁_not : T₁ ∉ H_q := by
    have hcoe : ((-2 * (q : ℤ_[q]) : ℤ_[q]) : ℚ_[q]) = algebraMap ℚ ℚ_[q] (-2 * (q : ℚ)) := by
      change -2 * (q : ℚ_[q]) = _; simp
    have hns' : W_q.toAffine.Nonsingular ((-2 * (q : ℤ_[q]) : ℤ_[q]) : ℚ_[q]) 0 := by
      rw [hcoe]
      exact (W_q.toAffine.equation_iff_nonsingular).mp
        ((cubicTwoTorsionCurve_equation_iff _ _ _ _ _).mpr (by ring))
    have hpt_eq : T₁ = Point.some ((-2 * (q : ℤ_[q]) : ℤ_[q]) : ℚ_[q]) 0 hns' := by
      dsimp [T₁, cubicTorsionPt₁]
      exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨hcoe.symm, rfl⟩
    rw [hpt_eq]
    exact hT_not_mem (-2 * (q : ℤ_[q])) (by rw [map_mul, hchar_q, mul_zero]) hns'
  have hT₂_not : T₂ ∉ H_q := by
    have hcoe : ((q : ℤ_[q]) : ℚ_[q]) = algebraMap ℚ ℚ_[q] (q : ℚ) := by simp
    have hns' : W_q.toAffine.Nonsingular ((q : ℤ_[q]) : ℚ_[q]) 0 := by
      rw [hcoe]
      exact (W_q.toAffine.equation_iff_nonsingular).mp
        ((cubicTwoTorsionCurve_equation_iff _ _ _ _ _).mpr (by ring))
    have hpt_eq : T₂ = Point.some ((q : ℤ_[q]) : ℚ_[q]) 0 hns' := by
      dsimp [T₂, cubicTorsionPt₂]
      exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨hcoe.symm, rfl⟩
    rw [hpt_eq]
    exact hT_not_mem (q : ℤ_[q]) hchar_q hns'
  have hT₃_not : T₃ ∉ H_q := by
    have hcoe : ((2 * (q : ℤ_[q]) : ℤ_[q]) : ℚ_[q]) = algebraMap ℚ ℚ_[q] (2 * (q : ℚ)) := by
      change 2 * (q : ℚ_[q]) = _; simp
    have hns' : W_q.toAffine.Nonsingular ((2 * (q : ℤ_[q]) : ℤ_[q]) : ℚ_[q]) 0 := by
      rw [hcoe]
      exact (W_q.toAffine.equation_iff_nonsingular).mp
        ((cubicTwoTorsionCurve_equation_iff _ _ _ _ _).mpr (by ring))
    have hpt_eq : T₃ = Point.some ((2 * (q : ℤ_[q]) : ℤ_[q]) : ℚ_[q]) 0 hns' := by
      dsimp [T₃, cubicTorsionPt₃]
      exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨hcoe.symm, rfl⟩
    rw [hpt_eq]
    exact hT_not_mem (2 * (q : ℤ_[q])) (by rw [map_mul, hchar_q, mul_zero]) hns'
  -- Group relations among `T₁, T₂, T₃`: `2 • T_i = 0` and `T₂ + T₁ = T₃`:
  have h2T₁ : (2 : ℕ) • T₁ = 0 := two_nsmul_cubicTorsion_zero _
  have h2T₂ : (2 : ℕ) • T₂ = 0 := two_nsmul_cubicTorsion_zero _
  have h2T₃ : (2 : ℕ) • T₃ = 0 := two_nsmul_cubicTorsion_zero _
  have hsum12 : T₂ + T₁ = T₃ := cubicTorsionPt₂_add_cubicTorsionPt₁ h12 h23 h31
  have hnegT₁ : -T₁ = T₁ := by
    apply add_left_cancel (a := T₁); rw [add_neg_cancel, ← two_nsmul, h2T₁]
  have hnegT₂ : -T₂ = T₂ := by
    apply add_left_cancel (a := T₂); rw [add_neg_cancel, ← two_nsmul, h2T₂]
  have hnegT₃ : -T₃ = T₃ := by
    apply add_left_cancel (a := T₃); rw [add_neg_cancel, ← two_nsmul, h2T₃]
  -- Every `P ∉ H_q` lies in one of the three cosets `T₁ + H_q`, `T₂ + H_q`, `T₃ + H_q`:
  have hcoset_cover : ∀ P : W_q.toAffine.Point,
      P ∈ H_q ∨ P - T₁ ∈ H_q ∨ P - T₂ ∈ H_q ∨ P - T₃ ∈ H_q := by
    intro P
    by_cases hP : P ∈ H_q
    · exact Or.inl hP
    · right
      rcases P with _ | ⟨x, y, h⟩
      · exact (hP H_q.zero_mem).elim
      · have hx_lt1 : ‖x‖ < 1 := not_le.mp fun hge ↦ hP (hmem_of_ge1 h hge)
        have hx_le_qinv : ‖x‖ ≤ (q : ℝ)⁻¹ :=
          padic_norm_le_inv_p_of_lt_one (by simpa using hx_lt1)
        have hq_ne0 : (q : ℚ_[q]) ≠ 0 := fun h0 ↦ by
          rw [h0, norm_zero] at hnorm_q; exact (inv_ne_zero hq_pos_r.ne') hnorm_q.symm
        have ht_le1 : ‖x / (q : ℚ_[q])‖ ≤ 1 := by
          rw [norm_div, hnorm_q]
          exact (div_le_one (inv_pos.mpr hq_pos_r)).mpr hx_le_qinv
        let t₀ : ℤ_[q] := ⟨x / (q : ℚ_[q]), ht_le1⟩
        let t : ℚ_[q] := (t₀ : ℚ_[q])
        have hx_qt : x = (q : ℚ_[q]) * t := by
          dsimp [t, t₀]; field_simp [hq_ne0]
        have heq :=
          (cubicTwoTorsionCurve_equation_iff (-2 * (q : ℚ)) (q : ℚ) (2 * (q : ℚ)) x y).mp h.1
        simp only [map_neg, map_mul, map_ofNat, map_natCast] at heq
        by_cases hx1 : x = -2 * (q : ℚ_[q])
        · left
          have hy0 : y = 0 := sq_eq_zero_iff.mp (by rw [heq, hx1]; ring)
          have hP_eq : Point.some x y h = T₁ := by
            dsimp [T₁, cubicTorsionPt₁]
            apply (Point.some.injEq _ _ _ _ _ _).mpr
            exact ⟨by rw [hx1]; simp, hy0⟩
          rw [hP_eq, sub_self]; exact H_q.zero_mem
        · by_cases hx2 : x = (q : ℚ_[q])
          · right; left
            have hy0 : y = 0 := sq_eq_zero_iff.mp (by rw [heq, hx2]; ring)
            have hP_eq : Point.some x y h = T₂ := by
              dsimp [T₂, cubicTorsionPt₂]
              apply (Point.some.injEq _ _ _ _ _ _).mpr
              exact ⟨by rw [hx2]; simp, hy0⟩
            rw [hP_eq, sub_self]; exact H_q.zero_mem
          · by_cases hx3 : x = 2 * (q : ℚ_[q])
            · right; right
              have hy0 : y = 0 := sq_eq_zero_iff.mp (by rw [heq, hx3]; ring)
              have hP_eq : Point.some x y h = T₃ := by
                dsimp [T₃, cubicTorsionPt₃]
                apply (Point.some.injEq _ _ _ _ _ _).mpr
                exact ⟨by rw [hx3]; simp, hy0⟩
              rw [hP_eq, sub_self]; exact H_q.zero_mem
            · -- Now `y ≠ 0` and `y ^ 2 = q ^ 3 * (t + 2)(t - 1)(t - 2)`:
              have hy_ne : y ≠ 0 := by
                intro hy0
                rw [hy0, zero_pow two_ne_zero] at heq
                exact mul_ne_zero
                  (mul_ne_zero (sub_ne_zero.mpr hx1) (sub_ne_zero.mpr hx2))
                  (sub_ne_zero.mpr hx3) heq.symm
              have hy_qt : y ^ 2 = (q : ℚ_[q]) ^ 3 * ((t + 2) * (t - 1) * (t - 2)) := by
                rw [hx_qt] at heq; linear_combination heq
              have hprod_lt1 : ‖(t + 2) * (t - 1) * (t - 2)‖ < 1 := by
                have hprod_le1 : ‖(t + 2) * (t - 1) * (t - 2)‖ ≤ 1 :=
                  PadicInt.norm_le_one ((t₀ + 2) * (t₀ - 1) * (t₀ - 2))
                rcases lt_or_eq_of_le hprod_le1 with hlt | heq1
                · exact hlt
                · exfalso
                  have hev : HasEvenPadicNorm q (y ^ 2) :=
                    hasEvenPadicNorm_of_norm_eq_sq hy_ne (norm_pow y 2).symm
                  rcases hev with ⟨m, hm⟩
                  rw [hy_qt, norm_mul, norm_pow, hnorm_q, heq1, mul_one] at hm
                  have hq3_zpow : ((q : ℝ)⁻¹) ^ 3 = (q : ℝ) ^ (-3 : ℤ) := by
                    rw [← zpow_neg_one, ← zpow_natCast, ← zpow_mul]; norm_num
                  rw [hq3_zpow] at hm
                  have hexp : (-3 : ℤ) = 2 * m :=
                    (zpow_right_inj₀ hq_pos_r hq_gt1_r.ne').mp hm
                  omega
              have ht1_le1 : ‖t + 2‖ ≤ 1 := PadicInt.norm_le_one (t₀ + 2)
              have ht2_le1 : ‖t - 1‖ ≤ 1 := PadicInt.norm_le_one (t₀ - 1)
              have ht3_le1 : ‖t - 2‖ ≤ 1 := PadicInt.norm_le_one (t₀ - 2)
              have hone_lt1 : ‖t + 2‖ < 1 ∨ ‖t - 1‖ < 1 ∨ ‖t - 2‖ < 1 := by
                by_contra hnone
                push Not at hnone
                have h1 : ‖t + 2‖ = 1 := le_antisymm ht1_le1 hnone.1
                have h2 : ‖t - 1‖ = 1 := le_antisymm ht2_le1 hnone.2.1
                have h3 : ‖t - 2‖ = 1 := le_antisymm ht3_le1 hnone.2.2
                rw [norm_mul, norm_mul, h1, h2, h3] at hprod_lt1
                norm_num at hprod_lt1
              have hnegY0 : ∀ z : ℚ_[q], W_q.toAffine.negY z 0 = 0 := by
                intro z; unfold WeierstrassCurve.Affine.negY
                change -(0 : ℚ_[q]) - W_q.a₁ * z - W_q.a₃ = 0
                rw [hc.1, hc.2.2.1]; ring
              rcases hone_lt1 with ht1_lt | ht2_lt | ht3_lt
              · -- Case I (`‖t + 2‖ < 1`): `P - T₁ ∈ H_q`
                left
                rw [sub_eq_add_neg, hnegT₁]
                dsimp [T₁, cubicTorsionPt₁]
                have hx1' : x ≠ algebraMap ℚ ℚ_[q] (-2 * (q : ℚ)) := by
                  simpa using hx1
                rw [Point.add_of_X_ne hx1']
                set e₁ : ℚ_[q] := algebraMap ℚ ℚ_[q] (-2 * (q : ℚ))
                have he₁_val : e₁ = -2 * (q : ℚ_[q]) := by dsimp [e₁]; simp
                set L₁ := W_q.toAffine.slope x e₁ y 0
                have hL₁ : L₁ = y / (x - e₁) := by
                  dsimp [L₁]; rw [WeierstrassCurve.Affine.slope_of_X_ne hx1', sub_zero]
                have hx1_sub_ne : x + 2 * (q : ℚ_[q]) ≠ 0 := by
                  intro h0; exact hx1 (by linear_combination h0)
                have haddX₁ :
                    W_q.toAffine.addX x e₁ L₁ =
                      (8 * (q : ℚ_[q]) ^ 2 - 2 * (q : ℚ_[q]) * x) / (x + 2 * (q : ℚ_[q])) := by
                  unfold WeierstrassCurve.Affine.addX
                  change L₁ ^ 2 + W_q.a₁ * L₁ - W_q.a₂ - x - e₁ = _
                  rw [hc.1, hc.2.1, hL₁, he₁_val]
                  have hsub_eq : x - -2 * (q : ℚ_[q]) = x + 2 * (q : ℚ_[q]) := by ring
                  rw [hsub_eq]
                  have hstep :
                      (y / (x + 2 * (q : ℚ_[q]))) ^ 2 + 0 * (y / (x + 2 * (q : ℚ_[q]))) -
                          -(q : ℚ_[q]) - x - -2 * (q : ℚ_[q]) =
                        (y ^ 2 - (x - 3 * (q : ℚ_[q])) * (x + 2 * (q : ℚ_[q])) ^ 2) /
                          (x + 2 * (q : ℚ_[q])) ^ 2 := by
                    field_simp [hx1_sub_ne]; ring
                  rw [hstep, heq]
                  have hnum :
                      (x - -2 * (q : ℚ_[q])) * (x - (q : ℚ_[q])) * (x - 2 * (q : ℚ_[q])) -
                          (x - 3 * (q : ℚ_[q])) * (x + 2 * (q : ℚ_[q])) ^ 2 =
                        (8 * (q : ℚ_[q]) ^ 2 - 2 * (q : ℚ_[q]) * x) * (x + 2 * (q : ℚ_[q])) := by
                    ring
                  rw [hnum]
                  field_simp [hx1_sub_ne]
                apply hmem_of_ge1
                have ht2_ne : t + 2 ≠ 0 := fun h0 ↦ hx1_sub_ne (by rw [hx_qt]; linear_combination (q : ℚ_[q]) * h0)
                have hsimpl :
                    (8 * (q : ℚ_[q]) ^ 2 - 2 * (q : ℚ_[q]) * x) / (x + 2 * (q : ℚ_[q])) =
                      2 * (q : ℚ_[q]) * (4 - t) / (t + 2) := by
                  rw [hx_qt]
                  field_simp [hq_ne0, ht2_ne]
                  ring
                rw [haddX₁, hsimpl]
                have hn_4t : ‖(4 : ℚ_[q]) - t‖ = 1 := by
                  have h6 : ‖(6 : ℚ_[q])‖ = 1 := by
                    have : (6 : ℚ_[q]) = 2 * 3 := by norm_num
                    rw [this, norm_mul, hn2, hn3, mul_one]
                  have hrew : (4 : ℚ_[q]) - t = 6 + -(t + 2) := by ring
                  rw [hrew]
                  exact (padic_norm_add_eq_left_of_lt (by rw [norm_neg, h6]; exact ht1_lt)).trans h6
                have ht1_le_q : ‖t + 2‖ ≤ (q : ℝ)⁻¹ :=
                  padic_norm_le_inv_p_of_lt_one ht1_lt
                rw [norm_div, norm_mul, norm_mul, hn2, hnorm_q, hn_4t, one_mul, mul_one,
                  one_le_div (norm_pos_iff.mpr ht2_ne)]
                exact ht1_le_q
              · -- Case II (`‖t - 1‖ < 1`): `P - T₂ ∈ H_q`
                right; left
                rw [sub_eq_add_neg, hnegT₂]
                dsimp [T₂, cubicTorsionPt₂]
                have hx2' : x ≠ algebraMap ℚ ℚ_[q] (q : ℚ) := by simpa using hx2
                rw [Point.add_of_X_ne hx2']
                set e₂ : ℚ_[q] := algebraMap ℚ ℚ_[q] (q : ℚ)
                have he₂_val : e₂ = (q : ℚ_[q]) := by dsimp [e₂]; simp
                set L₂ := W_q.toAffine.slope x e₂ y 0
                have hL₂ : L₂ = y / (x - e₂) := by
                  dsimp [L₂]; rw [WeierstrassCurve.Affine.slope_of_X_ne hx2', sub_zero]
                have hx2_sub_ne : x - (q : ℚ_[q]) ≠ 0 := sub_ne_zero.mpr hx2
                have haddX₂ :
                    W_q.toAffine.addX x e₂ L₂ =
                      (q : ℚ_[q]) * (x - 4 * (q : ℚ_[q])) / (x - (q : ℚ_[q])) := by
                  unfold WeierstrassCurve.Affine.addX
                  change L₂ ^ 2 + W_q.a₁ * L₂ - W_q.a₂ - x - e₂ = _
                  rw [hc.1, hc.2.1, hL₂, he₂_val]
                  have hstep :
                      (y / (x - (q : ℚ_[q]))) ^ 2 + 0 * (y / (x - (q : ℚ_[q]))) -
                          -(q : ℚ_[q]) - x - (q : ℚ_[q]) =
                        (y ^ 2 - x * (x - (q : ℚ_[q])) ^ 2) / (x - (q : ℚ_[q])) ^ 2 := by
                    field_simp [hx2_sub_ne]; ring
                  rw [hstep, heq]
                  have hnum :
                      (x - -2 * (q : ℚ_[q])) * (x - (q : ℚ_[q])) * (x - 2 * (q : ℚ_[q])) -
                          x * (x - (q : ℚ_[q])) ^ 2 =
                        ((q : ℚ_[q]) * (x - 4 * (q : ℚ_[q]))) * (x - (q : ℚ_[q])) := by ring
                  rw [hnum]
                  field_simp [hx2_sub_ne]
                apply hmem_of_ge1
                have ht1_ne : t - 1 ≠ 0 := fun h0 ↦
                  hx2_sub_ne (by rw [hx_qt]; linear_combination (q : ℚ_[q]) * h0)
                have hsimpl :
                    (q : ℚ_[q]) * (x - 4 * (q : ℚ_[q])) / (x - (q : ℚ_[q])) =
                      (q : ℚ_[q]) * (t - 4) / (t - 1) := by
                  rw [hx_qt]; field_simp [hq_ne0, ht1_ne]
                rw [haddX₂, hsimpl]
                have hn_t4 : ‖t - 4‖ = 1 := by
                  have hrew : t - 4 = -(3 : ℚ_[q]) + (t - 1) := by ring
                  rw [hrew]
                  exact (padic_norm_add_eq_left_of_lt
                    (by rw [norm_neg, hn3]; exact ht2_lt)).trans (by rw [norm_neg, hn3])
                have ht2_le_q : ‖t - 1‖ ≤ (q : ℝ)⁻¹ :=
                  padic_norm_le_inv_p_of_lt_one ht2_lt
                rw [norm_div, norm_mul, hnorm_q, hn_t4, mul_one,
                  one_le_div (norm_pos_iff.mpr ht1_ne)]
                exact ht2_le_q
              · -- Case III (`‖t - 2‖ < 1`): `P - T₃ ∈ H_q`
                right; right
                rw [sub_eq_add_neg, hnegT₃]
                dsimp [T₃, cubicTorsionPt₃]
                have hx3' : x ≠ algebraMap ℚ ℚ_[q] (2 * (q : ℚ)) := by simpa using hx3
                rw [Point.add_of_X_ne hx3']
                set e₃ : ℚ_[q] := algebraMap ℚ ℚ_[q] (2 * (q : ℚ))
                have he₃_val : e₃ = 2 * (q : ℚ_[q]) := by dsimp [e₃]; simp
                set L₃ := W_q.toAffine.slope x e₃ y 0
                have hL₃ : L₃ = y / (x - e₃) := by
                  dsimp [L₃]; rw [WeierstrassCurve.Affine.slope_of_X_ne hx3', sub_zero]
                have hx3_sub_ne : x - 2 * (q : ℚ_[q]) ≠ 0 := sub_ne_zero.mpr hx3
                have haddX₃ :
                    W_q.toAffine.addX x e₃ L₃ =
                      2 * (q : ℚ_[q]) * x / (x - 2 * (q : ℚ_[q])) := by
                  unfold WeierstrassCurve.Affine.addX
                  change L₃ ^ 2 + W_q.a₁ * L₃ - W_q.a₂ - x - e₃ = _
                  rw [hc.1, hc.2.1, hL₃, he₃_val]
                  have hstep :
                      (y / (x - 2 * (q : ℚ_[q]))) ^ 2 + 0 * (y / (x - 2 * (q : ℚ_[q]))) -
                          -(q : ℚ_[q]) - x - 2 * (q : ℚ_[q]) =
                        (y ^ 2 - (x + (q : ℚ_[q])) * (x - 2 * (q : ℚ_[q])) ^ 2) /
                          (x - 2 * (q : ℚ_[q])) ^ 2 := by
                    field_simp [hx3_sub_ne]; ring
                  rw [hstep, heq]
                  have hnum :
                      (x - -2 * (q : ℚ_[q])) * (x - (q : ℚ_[q])) * (x - 2 * (q : ℚ_[q])) -
                          (x + (q : ℚ_[q])) * (x - 2 * (q : ℚ_[q])) ^ 2 =
                        (2 * (q : ℚ_[q]) * x) * (x - 2 * (q : ℚ_[q])) := by ring
                  rw [hnum]
                  field_simp [hx3_sub_ne]
                apply hmem_of_ge1
                have ht3_ne : t - 2 ≠ 0 := fun h0 ↦
                  hx3_sub_ne (by rw [hx_qt]; linear_combination (q : ℚ_[q]) * h0)
                have hsimpl :
                    2 * (q : ℚ_[q]) * x / (x - 2 * (q : ℚ_[q])) =
                      2 * (q : ℚ_[q]) * t / (t - 2) := by
                  rw [hx_qt]; field_simp [hq_ne0, ht3_ne]
                rw [haddX₃, hsimpl]
                have hn_t : ‖t‖ = 1 := by
                  have hrew : t = (2 : ℚ_[q]) + (t - 2) := by ring
                  rw [hrew]
                  exact (padic_norm_add_eq_left_of_lt (by rw [hn2]; exact ht3_lt)).trans hn2
                have ht3_le_q : ‖t - 2‖ ≤ (q : ℝ)⁻¹ :=
                  padic_norm_le_inv_p_of_lt_one ht3_lt
                rw [norm_div, norm_mul, norm_mul, hn2, hnorm_q, hn_t, one_mul, mul_one,
                  one_le_div (norm_pos_iff.mpr ht3_ne)]
                exact ht3_le_q
  -- Exact bijection `Fin 4 ≃ (W_q.toAffine.Point ⧸ H_q)`:
  let f4 : Fin 4 → (W_q.toAffine.Point ⧸ H_q) := fun i ↦
    if i.1 = 0 then 0
    else if i.1 = 1 then QuotientAddGroup.mk T₁
    else if i.1 = 2 then QuotientAddGroup.mk T₂
    else QuotientAddGroup.mk T₃
  have hdiff12 : T₁ - T₂ ∉ H_q := by
    have : T₁ - T₂ = T₃ := by
      rw [sub_eq_add_neg, hnegT₂, add_comm, hsum12]
    rwa [this]
  have hdiff13 : T₁ - T₃ ∉ H_q := by
    have : T₁ - T₃ = T₂ := by
      rw [sub_eq_add_neg, hnegT₃, ← hsum12, add_comm T₂ T₁, ← add_assoc, ← two_nsmul, h2T₁,
        zero_add]
    rwa [this]
  have hdiff23 : T₂ - T₃ ∉ H_q := by
    have : T₂ - T₃ = T₁ := by
      rw [sub_eq_add_neg, hnegT₃, ← hsum12, ← add_assoc, ← two_nsmul, h2T₂, zero_add]
    rwa [this]
  have hf4_bij : Function.Bijective f4 := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [f4] at hij
      · rfl
      · exact (hT₁_not ((QuotientAddGroup.eq_zero_iff T₁).mp hij.symm)).elim
      · exact (hT₂_not ((QuotientAddGroup.eq_zero_iff T₂).mp hij.symm)).elim
      · exact (hT₃_not ((QuotientAddGroup.eq_zero_iff T₃).mp hij.symm)).elim
      · exact (hT₁_not ((QuotientAddGroup.eq_zero_iff T₁).mp hij)).elim
      · rfl
      · rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff] at hij
        exact (hdiff12 hij).elim
      · rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff] at hij
        exact (hdiff13 hij).elim
      · exact (hT₂_not ((QuotientAddGroup.eq_zero_iff T₂).mp hij)).elim
      · symm at hij
        rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff] at hij
        exact (hdiff12 hij).elim
      · rfl
      · rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff] at hij
        exact (hdiff23 hij).elim
      · exact (hT₃_not ((QuotientAddGroup.eq_zero_iff T₃).mp hij)).elim
      · symm at hij
        rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff] at hij
        exact (hdiff13 hij).elim
      · symm at hij
        rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff] at hij
        exact (hdiff23 hij).elim
      · rfl
    · intro c
      obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective c
      rcases hcoset_cover P with h0 | h1 | h2 | h3
      · exact ⟨0, ((QuotientAddGroup.eq_zero_iff P).mpr h0).symm⟩
      · refine ⟨1, ?_⟩; dsimp [f4]; symm
        rwa [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
      · refine ⟨2, ?_⟩; dsimp [f4]; symm
        rwa [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
      · refine ⟨3, ?_⟩; dsimp [f4]; symm
        rwa [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
  rw [← Nat.card_congr (Equiv.ofBijective f4 hf4_bij)]
  simp

/-- **Exact Global Tamagawa Product of `x024AlgTwist q` (`∏_p c_p = 16` for `q` prime, `q % 24 = 5`)**. -/
theorem x024Twist_globalTamagawaProduct {q : ℕ} [hq : Fact q.Prime] (hq24 : q % 24 = 5) :
    globalTamagawaProduct (x024AlgTwist q) = 16 := by
  classical
  have hq2 : q ≠ 2 := by omega
  have hq3 : q ≠ 3 := by omega
  let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  let p₃ : Nat.Primes := ⟨3, Nat.prime_three⟩
  let p_q : Nat.Primes := ⟨q, hq.1⟩
  have h2_ne_3 : p₂ ≠ p₃ := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have h2_ne_q : p₂ ≠ p_q := fun h ↦ hq2.symm (congrArg Subtype.val h)
  have h3_ne_q : p₃ ≠ p_q := fun h ↦ hq3.symm (congrArg Subtype.val h)
  have hsupp :
      (Function.mulSupport fun p : Nat.Primes ↦
        @localTamagawaNumber (x024AlgTwist q) p.1 ⟨p.2⟩) ⊆ ({p₂, p₃, p_q} : Finset Nat.Primes) := by
    intro p hp
    rw [Function.mem_mulSupport] at hp
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    by_contra hnot
    push Not at hnot
    let _ : Fact p.1.Prime := ⟨p.2⟩
    exact hp (x024Twist_localTamagawaNumber_of_not_bad hq2 hq3 p.1
      (fun h2 ↦ hnot.1 (Subtype.ext h2))
      (fun h3 ↦ hnot.2.1 (Subtype.ext h3))
      (fun hq' ↦ hnot.2.2 (Subtype.ext hq')))
  rw [globalTamagawaProduct_eq_finset_prod (x024AlgTwist q) hsupp,
    Finset.prod_insert (by simp [h2_ne_3, h2_ne_q]),
    Finset.prod_insert (by simp [h3_ne_q]),
    Finset.prod_singleton,
    x024Twist_localTamagawaNumber_two hq24,
    x024Twist_localTamagawaNumber_three hq2 hq3,
    x024Twist_localTamagawaNumber_self hq2 hq3]
  norm_num

/-- **Exact BSD Arithmetic Factor of `x024AlgTwist q` (`q` prime, `q % 24 = 5`)**:
Because `globalTamagawaProduct (x024AlgTwist q) = 16` and `(torsionCard (x024AlgTwist q))² = 4² = 16`
cancel identically, `bsdArithmeticFactor (x024AlgTwist q) = shaCard (x024AlgTwist q)`. -/
theorem x024Twist_bsdArithmeticFactor {q : ℕ} [hq : Fact q.Prime] (hq24 : q % 24 = 5) :
    bsdArithmeticFactor (x024AlgTwist q) = (shaCard (x024AlgTwist q) : ℚ) := by
  unfold bsdArithmeticFactor
  rw [x024Twist_globalTamagawaProduct hq24, x024Twist_torsionCard (by omega)]
  push_cast
  ring

/-- **Unconditional `2`-Part Strong BSD Reduction on the Infinite Non-CM Full-Rational-`2`-Torsion
Twist Family `X₀(24)^{(q)}` (`q` prime, `q % 24 = 5`)**:
For every prime `q` with `q % 24 = 5`:
1. `Finite (ellipticShaPPrimary (x024AlgTwist q) 2)` and
   `Nat.card (ellipticShaPPrimary (x024AlgTwist q) 2) = 1` hold unconditionally (with zero global
   finiteness assumption on `Ш`);
2. the `2`-adic arithmetic BSD exponent
   `v₂(#Ш[2^∞]) + v₂(∏_ℓ c_ℓ) - 2 · v₂(#E(ℚ)_tors) = 0 + 4 - 2 · 2 = 0` vanishes identically; and
3. for any analytic leading-coefficient ratio `q_an ∈ ℚ`,
   `StrongBsdAtPrimeFor (x024AlgTwist q) q_an 2 ↔ padicValRat 2 q_an = 0`. -/
theorem x024Twist_strongBsdAtPrimeFor_two_iff (q : ℕ) [hq : Fact q.Prime]
    (hq24 : q % 24 = 5) (q_an : ℚ) :
    letI : NeZero q := ⟨hq.1.ne_zero⟩
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (Finite (ellipticShaPPrimary (x024AlgTwist q) 2) ∧
      Nat.card (ellipticShaPPrimary (x024AlgTwist q) 2) = 1) ∧
    (StrongBsdAtPrimeFor (x024AlgTwist q) q_an 2 ↔ padicValRat 2 q_an = 0) := by
  let _ : NeZero q := ⟨hq.1.ne_zero⟩
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdesc := x024Twist_twoSelmer_shaTwo_rankZero q hq24
  have hsha_fin : Finite (ellipticShaPPrimary (x024AlgTwist q) 2) := hdesc.2.2.2.2.1
  have hsha_card1 : Nat.card (ellipticShaPPrimary (x024AlgTwist q) 2) = 1 := hdesc.2.2.2.2.2.1
  have htam : globalTamagawaProduct (x024AlgTwist q) = 16 := x024Twist_globalTamagawaProduct hq24
  have htors : torsionCard (x024AlgTwist q) = 4 := x024Twist_torsionCard (by omega)
  have hv_tam : padicValNat 2 (16 : ℕ) = 4 := by
    have : (16 : ℕ) = 2 ^ 4 := by norm_num
    rw [this, padicValNat.prime_pow]
  have hv_tors : padicValNat 2 (4 : ℕ) = 2 := by
    have : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [this, padicValNat.prime_pow]
  refine ⟨⟨hsha_fin, hsha_card1⟩, ?_⟩
  unfold StrongBsdAtPrimeFor
  have hv_one : padicValNat 2 (1 : ℕ) = 0 :=
    padicValNat.eq_zero_of_not_dvd (by decide)
  rw [hsha_card1, hv_one, htam, htors, hv_tam, hv_tors]
  constructor
  · rintro ⟨_, hval⟩; push_cast at hval; linarith
  · intro hval; refine ⟨hsha_fin, ?_⟩; push_cast; linarith


/-- Canonical additive isomorphism `ellipticSelmer W hm ≃+ classicalCompletionSelmer W hm` induced by
`ellipticSelmer_eq_classicalCompletionSelmer`. -/
def ellipticSelmerCompletionEquiv (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {m : ℕ} (hm : 0 < m) :
    ellipticSelmer W hm ≃+ classicalCompletionSelmer W hm where
  toFun s := ⟨s.1, (ellipticSelmer_eq_classicalCompletionSelmer W hm) ▸ s.2⟩
  invFun s := ⟨s.1, (ellipticSelmer_eq_classicalCompletionSelmer W hm).symm ▸ s.2⟩
  left_inv s := by ext; rfl
  right_inv s := by ext; rfl
  map_add' s₁ s₂ := by ext; rfl

/-- Canonical additive isomorphism between `ellipticShaPPrimary W p` (`Ш(W/ℚ)[p^∞]`) and the
`p`-primary subgroup of the classical completion-closure Tate–Shafarevich group
`classicalCompletionTateShafarevich W` across `ℝ` and all `ℚ_[ℓ]`. -/
def ellipticShaPPrimaryCompletionEquiv (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) :
    ellipticShaPPrimary W p ≃+ pPrimarySubgroup (classicalCompletionTateShafarevich W) p where
  toFun x :=
    ⟨⟨x.1.1, (ellipticTateShafarevich_eq_classicalCompletionTateShafarevich W) ▸ x.1.2⟩,
      let ⟨k, hk⟩ := x.2
      ⟨k, Subtype.ext (show (p ^ k) • x.1.1 = 0 from congrArg Subtype.val hk)⟩⟩
  invFun y :=
    ⟨⟨y.1.1, (ellipticTateShafarevich_eq_classicalCompletionTateShafarevich W).symm ▸ y.1.2⟩,
      let ⟨k, hk⟩ := y.2
      ⟨k, Subtype.ext (show (p ^ k) • y.1.1 = 0 from congrArg Subtype.val hk)⟩⟩
  left_inv x := by ext; rfl
  right_inv y := by ext; rfl
  map_add' x y := by ext; rfl

/-- **Unconditional Classical Completion-Closure `2`-Selmer & `Ш^{\mathrm{comp}}[2^∞] = 0` Fidelity
on the Non-CM Full-Rational-`2`-Torsion Twist Family `X₀(24)^{(q)}` (`q` prime, `q % 24 = 5`)**:
Both `classicalCompletionSelmer (x024AlgTwist q) two_pos` (defined via `W(AlgebraicClosure ℝ)` and
`W(AlgebraicClosure ℚ_[ℓ])` across all completions) and
`pPrimarySubgroup (classicalCompletionTateShafarevich (x024AlgTwist q)) 2` have exact orders `4`
and `1` unconditionally. -/
theorem x024Twist_classicalCompletionSelmer_and_shaTwo (q : ℕ) [hq : Fact q.Prime]
    (hq24 : q % 24 = 5) :
    letI : NeZero q := ⟨hq.1.ne_zero⟩
    Finite (classicalCompletionSelmer (x024AlgTwist q) two_pos) ∧
    Nat.card (classicalCompletionSelmer (x024AlgTwist q) two_pos) = 4 ∧
    pPrimarySubgroup (classicalCompletionTateShafarevich (x024AlgTwist q)) 2 = ⊥ ∧
    Finite (pPrimarySubgroup (classicalCompletionTateShafarevich (x024AlgTwist q)) 2) ∧
    Nat.card (pPrimarySubgroup (classicalCompletionTateShafarevich (x024AlgTwist q)) 2) = 1 := by
  let _ : NeZero q := ⟨hq.1.ne_zero⟩
  have hdesc := x024Twist_twoSelmer_shaTwo_rankZero q hq24
  let eSel := ellipticSelmerCompletionEquiv (x024AlgTwist q) two_pos
  let eSha := ellipticShaPPrimaryCompletionEquiv (x024AlgTwist q) 2
  have _ : Finite (ellipticSelmer (x024AlgTwist q) two_pos) := hdesc.1
  have _ : Finite (ellipticShaPPrimary (x024AlgTwist q) 2) := hdesc.2.2.2.2.1
  have hsel_fin : Finite (classicalCompletionSelmer (x024AlgTwist q) two_pos) :=
    Finite.of_equiv _ eSel.toEquiv
  have hsel_card : Nat.card (classicalCompletionSelmer (x024AlgTwist q) two_pos) = 4 := by
    rw [← Nat.card_congr eSel.toEquiv, hdesc.2.1]
  have hsha_fin : Finite (pPrimarySubgroup (classicalCompletionTateShafarevich (x024AlgTwist q)) 2) :=
    Finite.of_equiv _ eSha.toEquiv
  have hsha_card :
      Nat.card (pPrimarySubgroup (classicalCompletionTateShafarevich (x024AlgTwist q)) 2) = 1 := by
    rw [← Nat.card_congr eSha.toEquiv, hdesc.2.2.2.2.2.1]
  have hsha_bot :
      pPrimarySubgroup (classicalCompletionTateShafarevich (x024AlgTwist q)) 2 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    let y : ellipticShaPPrimary (x024AlgTwist q) 2 := eSha.symm ⟨x, hx⟩
    have hy : y = 0 := by
      rcases y with ⟨y_val, hy_mem⟩
      rw [hdesc.2.2.2.1, AddSubgroup.mem_bot] at hy_mem
      exact Subtype.ext hy_mem
    have hx0 : (⟨x, hx⟩ : pPrimarySubgroup (classicalCompletionTateShafarevich (x024AlgTwist q)) 2) = 0 := by
      have happ := eSha.apply_symm_apply ⟨x, hx⟩
      change eSha y = ⟨x, hx⟩ at happ
      rw [hy, map_zero] at happ
      exact happ.symm
    exact AddSubgroup.mem_bot.mpr (congrArg Subtype.val hx0)
  exact ⟨hsel_fin, hsel_card, hsha_bot, hsha_fin, hsha_card⟩

end NonCmX024TwistTwoSelmerTamagawaAndTorsion



end TruthMines.StrongBsdAndTamagawa

end
