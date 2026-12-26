module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow
public import TruthMines.Results.MooreGraphDegree57.GeodeticSubgraphs
public import TruthMines.Results.MooreGraphDegree57.AbelianOrder135
public import TruthMines.Results.MooreGraphDegree57.BrauerTraceRank

/-!
# Exclusion of Non-Abelian Odd-Order Automorphism Subgroups of a Degree-57 Moore Graph

Building on the modular rank-sandwich Brauer engine (`BrauerTraceRank.lean`) and the geodetic
fixed-point classification (`GeodeticSubgraphs.lean`), this module establishes unconditional
abstract exclusions and Sylow/fixed-core structural reductions for non-abelian and composite
odd-order subgroups of `G ≃g G` for any hypothesized Moore graph `G` of degree `57`
(`IsMooreGraph G 57`), providing a self-contained pure-kernel Lean 4 formalization of the odd-order
obstructions of Mačaj–Širáň (2010), Ishida (2026, <https://arxiv.org/abs/2606.29183>,
<https://yawara.github.io/moore57/>), and Hughes (2026,
<https://mathdiscoveries.org/results/moore-graph-57>) together with a universal order-`135`
structure theorem:

1. **Geodetic Petersen Diameter-`2` Propagation & Commuting `(3, p)` Exclusions (`p ∈ {7, 13, 19}`)**:
   - No automorphism of order `3` commutes with an automorphism of order `7`, `13`, or `19`
     (`no_order3_comm_order7_aut`, `no_order3_comm_order13_aut`, `no_order3_comm_order19_aut`).
   - Element orders `21`, `39`, `57`, and `171` cannot occur in `G ≃g G`
     (`orderOf_aut_ne_21`, `orderOf_aut_ne_39`, `orderOf_aut_ne_57`, `orderOf_aut_ne_171`),
     excluding `SmallGroup(21, 2) ≅ C_{21}`, `SmallGroup(39, 2) ≅ C_{39}`, and
     `SmallGroup(57, 2) ≅ C_{57}` (also via `no_commGroup_card_{21,39,57}_injective`).
   - Order `171 = 3^2 · 19`: `no_group_card_171_exponent_57_injective` excludes every group of
     order `171` of exponent dividing `57`, ruling out `SmallGroup(171, 5) ≅ C_{57} × C_3` and
     non-abelian `SmallGroup(171, 4) ≅ C_3 × (C_{19} ⋊ C_3)`. Likewise, `no_order3_comm_order19_aut`
     and `orderOf_aut_ne_57` (with `orderOf_aut_ne_171`) exclude `SmallGroup(171, 2) ≅ C_{171}` and
     non-abelian `SmallGroup(171, 1) ≅ C_{19} ⋊ C_9` (non-faithful action through `C_3`, where the
     cube of an order-`9` generator has order `3` and centralizes `C_{19}`, giving an element of
     order `57`). Faithful `SmallGroup(171, 3) ≅ C_{19} ⋊ C_9` remains open.

2. **Order-`49` and Non-Abelian Frobenius Order-`147` Exclusion (`49 ∤ 56`)**:
   - No automorphism of order `49` or `147` exists (`orderOf_aut_ne_49`, `orderOf_aut_ne_147`).
   - No finite group containing an element of order `49` embeds into `G ≃g G`
     (`no_order49_in_group_injective`, excluding `SmallGroup(49, 1) ≅ C_{49}`,
     `SmallGroup(147, 2) ≅ C_{147}`, and non-abelian Frobenius `SmallGroup(147, 1) ≅ C_{49} ⋊ C_3`).
   - Commuting `(3, 7)` exclusion (`no_order3_comm_order7_aut`, `orderOf_aut_ne_21`) and
     `no_commGroup_card_147_injective` additionally exclude `SmallGroup(147, 6) ≅ C_{21} × C_7` and
     non-abelian `SmallGroup(147, 3) ≅ C_7 × (C_7 ⋊ C_3)` (whose direct `C_7` factor commutes with
     `C_3`), leaving `SmallGroup(147, 4)` and `SmallGroup(147, 5)` (`(C_7 × C_7) ⋊ C_3`) open.

3. **Normal-`C_3` Obstruction & Non-Abelian Order-`75` / Order-`375` Exclusions**:
   - No finite group `H` with `25 ∣ |H|` and a normal subgroup of cardinality `3` embeds into
     `G ≃g G` (`no_normal_order3_with_25_dvd_card_injective`), eliminating element orders `75` and
     `375` (`orderOf_aut_ne_75`, `orderOf_aut_ne_375`).
   - Every subgroup of order `75` or `375` of `G ≃g G` must have `n_3 = 25` Sylow `3`-subgroups
     (`card_75_sylow3_count_eq_25`, `card_375_sylow3_count_eq_25`), excluding all `n_3 = 1` groups:
     `SmallGroup(75, 1) ≅ C_{75}`, `SmallGroup(75, 3) ≅ C_{15} × C_5`,
     `SmallGroup(375, 1) ≅ C_{375}`, `SmallGroup(375, 3) ≅ C_{75} × C_5`,
     `SmallGroup(375, 4) ≅ C_3 × ((C_5 × C_5) ⋊ C_5) ≅ C_3 × Heis_5`,
     `SmallGroup(375, 5) ≅ C_3 × (C_{25} ⋊ C_5)`, and `SmallGroup(375, 7) ≅ C_{15} × C_5 × C_5`.
     The `n_3 = 25` groups `SmallGroup(75, 2) ≅ (C_5 × C_5) ⋊ C_3`,
     `SmallGroup(375, 2) ≅ 5^{1+2} ⋊ C_3`, and `SmallGroup(375, 6) ≅ C_5 × ((C_5 × C_5) ⋊ C_3)`
     are not excluded here (the first two remain open; `(375, 6)` is excluded separately in Ishida's
     project).

4. **Order-`55` Fixed-Cycle Coincidence & Non-Abelian Order-`275` Exclusion (`25 ∤ 3245`)**:
   - Commuting automorphisms of orders `5` and `11` have `fixSet q = ∅` or `fixSet q = fixSet x`
     (`order5_comm_order11_fixSet_empty_or_eq`), pinning `a0 g ∈ {0, 5}` for `orderOf g = 55`
     (`order55_fixSet_card`).
   - No abelian group of order `275` (`SmallGroup(275, 2) ≅ C_{275}`,
     `SmallGroup(275, 4) ≅ C_{55} × C_5`) and no group of order `275` containing an element of
     order `25` (including non-abelian Frobenius-twisted `SmallGroup(275, 1) ≅ C_{11} ⋊ C_{25}`)
     embeds into `G ≃g G` (`no_commGroup_card_275_injective`,
     `no_group_card_275_with_order25_injective`, `orderOf_aut_ne_275`), leaving
     `SmallGroup(275, 3) ≅ C_5 × (C_{11} ⋊ C_5)` open.

5. **Universal Order-`135` Structure Theorem (Covering Open Non-Abelian `(135, 3)` & `(135, 4)`)**:
   - Any finite group `H` of cardinality `135` (abelian or non-abelian, specifically constraining
     the two remaining open non-abelian groups `SmallGroup(135, 3) ≅ C_5 × ((C_3 × C_3) ⋊ C_3) ≅
     C_5 × Heis_3` and `SmallGroup(135, 4) ≅ C_5 × (C_9 ⋊ C_3)`) injecting into `G ≃g G` splits as
     a direct product of its unique normal Sylow `3`-subgroup `P` (`|P| = 27`) and a central
     order-`5` subgroup, fixes a unique `10`-vertex induced Petersen core `P₀` pointwise on all
     `27` elements of `P`, acts fixed-point-freely with `P₀`-displacement `5` on all `108`
     non-`3`-elements, and acts freely on `V \ P₀` (`3240 = 24 × 135`)
     (`group135_universal_structure`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MooreGraphDegree57

open scoped BigOperators
open SimpleGraph

/-! ### 1. Top-level finite modular arithmetic and Sylow helpers -/

private lemma mod19_cube_one_three_roots :
    ∀ r : Fin 19, (r.1 ^ 3) % 19 = 1 →
      r = ⟨1, by decide⟩ ∨ r = ⟨7, by decide⟩ ∨ r = ⟨11, by decide⟩ := by decide

private lemma mod11_pow25_imp_pow5 :
    ∀ r : Fin 11, (r.1 ^ 25) % 11 = 1 → (r.1 ^ 5) % 11 = 1 := by decide

private lemma mod7_inv_exists :
    ∀ t : Fin 7, t.1 ≠ 0 → ∃ s : Fin 7, (t.1 * s.1) % 7 = 1 := by decide

private lemma fin_dvd_5_mod3 :
    ∀ n : Fin 6, n.1 ∣ 5 → n.1 % 3 = 1 → n.1 = 1 := by decide

private lemma fin_dvd_27_mod5 :
    ∀ n : Fin 28, n.1 ∣ 27 → n.1 % 5 = 1 → n.1 = 1 := by decide

private lemma fin_dvd_9_mod19 :
    ∀ n : Fin 10, n.1 ∣ 9 → n.1 % 19 = 1 → n.1 = 1 := by decide

private lemma fin_dvd_25_mod11 :
    ∀ n : Fin 26, n.1 ∣ 25 → n.1 % 11 = 1 → n.1 = 1 := by decide

private lemma fin_dvd_25_mod3 :
    ∀ n : Fin 26, n.1 ∣ 25 → n.1 % 3 = 1 → n.1 = 1 ∨ n.1 = 25 := by decide

private lemma fin_dvd_125_mod3 :
    ∀ n : Fin 126, n.1 ∣ 125 → n.1 % 3 = 1 → n.1 = 1 ∨ n.1 = 25 := by decide

private lemma pow2_pow5_mod3 : ∀ k : ℕ, (2 ^ (5 ^ k)) % 3 = 2
  | 0 => rfl
  | k + 1 => by
    rw [pow_succ, pow_mul, Nat.pow_mod, pow2_pow5_mod3 k]

private lemma sylow_normal_of_card_eq_one {H : Type*} [Group H] [Finite H]
    (p : ℕ) [Fact p.Prime] (P : Sylow p H) (h1 : Nat.card (Sylow p H) = 1) :
    (P : Subgroup H).Normal := by
  have hsub : Subsingleton (Sylow p H) := Finite.card_le_one_iff_subsingleton.mp (le_of_eq h1)
  rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff]
  intro h _
  exact Sylow.smul_eq_iff_mem_normalizer.mp (Subsingleton.elim (h • P) P)

private lemma sylow_card_of_coprime {H : Type*} [Group H] [Fintype H]
    {p k m : ℕ} [hp : Fact p.Prime] (hm : ¬ (p ∣ m))
    (hcard : Fintype.card H = p ^ k * m) (P : Sylow p H) :
    Nat.card ↥(P : Subgroup H) = p ^ k ∧ (P : Subgroup H).index = m := by
  obtain ⟨j, hj⟩ := P.isPGroup'.exists_card_eq
  have hmul := Subgroup.card_mul_index (P : Subgroup H)
  rw [@Nat.card_eq_fintype_card H, hcard, hj] at hmul
  have hnot : ¬ (p ∣ (P : Subgroup H).index) := P.not_dvd_index
  have hjk : j = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      have heq : (P : Subgroup H).index = p ^ (d + 1) * m := by
        apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos j)
        calc p ^ j * (P : Subgroup H).index = p ^ (j + (d + 1)) * m := by
              simpa [Nat.add_assoc] using hmul
          _ = p ^ j * (p ^ (d + 1) * m) := by rw [pow_add, mul_assoc]
      exact hnot ⟨p ^ d * m, by rw [heq, pow_succ', mul_assoc]⟩
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hgt
      have heq : m = p ^ (d + 1) * (P : Subgroup H).index := by
        apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos k)
        calc p ^ k * m = p ^ (k + (d + 1)) * (P : Subgroup H).index := by
              simpa [Nat.add_assoc] using hmul.symm
          _ = p ^ k * (p ^ (d + 1) * (P : Subgroup H).index) := by rw [pow_add, mul_assoc]
      exact hm ⟨p ^ d * (P : Subgroup H).index, by rw [heq, pow_succ', mul_assoc]⟩
  subst hjk
  exact ⟨hj, Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos j) hmul⟩

private lemma conj_pow_iter {H : Type*} [Group H] (q y : H) (r : ℕ)
    (hconj : q * y * q⁻¹ = y ^ r) :
    ∀ m : ℕ, q ^ m * y * (q ^ m)⁻¹ = y ^ (r ^ m)
  | 0 => by simp
  | m + 1 => by
    calc q ^ (m + 1) * y * (q ^ (m + 1))⁻¹
        = q * (q ^ m * y * (q ^ m)⁻¹) * q⁻¹ := by
          rw [pow_succ', mul_inv_rev]; group
      _ = q * (y ^ (r ^ m)) * q⁻¹ := by rw [conj_pow_iter q y r hconj m]
      _ = (MulAut.conj q) (y ^ (r ^ m)) := rfl
      _ = ((MulAut.conj q) y) ^ (r ^ m) := map_pow (MulAut.conj q) y (r ^ m)
      _ = (y ^ r) ^ (r ^ m) := by change (q * y * q⁻¹) ^ (r ^ m) = _; rw [hconj]
      _ = y ^ (r ^ (m + 1)) := by rw [← pow_mul, pow_succ']

private lemma prime_subgroup_fin_bijective {H : Type*} [Group H] [Fintype H]
    (N : Subgroup H) [Fintype ↥N] {p : ℕ} (hcard : Fintype.card ↥N = p)
    {x : H} (hxN : x ∈ N) (hord : orderOf x = p) :
    Function.Bijective (fun i : Fin p => (⟨x ^ (i : ℕ), N.pow_mem hxN (i : ℕ)⟩ : ↥N)) := by
  have hinj : Function.Injective
      (fun i : Fin p => (⟨x ^ (i : ℕ), N.pow_mem hxN (i : ℕ)⟩ : ↥N)) := by
    intro i j hij
    have heq : x ^ (i : ℕ) = x ^ (j : ℕ) := congrArg Subtype.val hij
    by_contra hne
    wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
    · exact this hij.symm heq.symm (Ne.symm hne) (Nat.lt_of_le_of_ne (not_lt.mp hlt)
        (fun h => hne (Fin.ext h.symm)))
    have hmul := congrArg (fun z => (x ^ (i : ℕ))⁻¹ * z) heq
    have hsub : x ^ ((j : ℕ) - (i : ℕ)) = 1 := by
      have hj : (j : ℕ) = (i : ℕ) + ((j : ℕ) - (i : ℕ)) := (Nat.add_sub_of_le (le_of_lt hlt)).symm
      rw [hj, pow_add] at hmul
      simpa using hmul.symm
    have hdvd : orderOf x ∣ ((j : ℕ) - (i : ℕ)) := orderOf_dvd_of_pow_eq_one hsub
    rw [hord] at hdvd
    have hle_p : p ≤ (j : ℕ) - (i : ℕ) := Nat.le_of_dvd (by omega) hdvd
    have := j.isLt
    omega
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [Fintype.card_fin, hcard]⟩

private lemma exists_prime_order_pow_of_isPGroup {Q : Type*} [Group Q]
    {p : ℕ} (hp : Nat.Prime p) (hQ : IsPGroup p Q) {q : Q} (hq : q ≠ 1) :
    ∃ m : ℕ, orderOf (q ^ (p ^ m)) = p := by
  obtain ⟨k, hk⟩ := hQ q
  have hdvd : orderOf q ∣ p ^ k := orderOf_dvd_of_pow_eq_one hk
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hj_ne0 : j ≠ 0 := by
    intro h0
    subst h0
    exact hq (orderOf_eq_one_iff.mp (by simpa using hj))
  set m : ℕ := j - 1
  have hj_eq : j = m + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj_ne0)).symm
  refine ⟨m, ?_⟩
  rw [orderOf_pow' q (pow_ne_zero m hp.ne_zero), hj, hj_eq,
    Nat.gcd_eq_right (pow_dvd_pow p (Nat.le_succ m)),
    Nat.pow_div (Nat.le_succ m) hp.pos]
  simp

/-! ### 2. Invariant finset actions for subgroups of `G ≃g G` -/

section InvariantActionsNA

private noncomputable instance fintypeAut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Fintype (G ≃g G) :=
  Fintype.ofInjective (fun g : G ≃g G => g.toEquiv)
    (fun g₁ g₂ h => by ext x; exact Equiv.congr_fun h x)

@[ext]
private structure GroupInvElemNA {V H : Type*} [Group H] {G : SimpleGraph V}
    (ψ : H →* (G ≃g G)) (T : Finset V)
    (_hinv : ∀ (h : H), ∀ x ∈ T, (ψ h) x ∈ T) where
  val : V
  mem : val ∈ T

private instance {V H : Type*} [Fintype V] [DecidableEq V] [Group H] {G : SimpleGraph V}
    (ψ : H →* (G ≃g G)) (T : Finset V)
    (hinv : ∀ (h : H), ∀ x ∈ T, (ψ h) x ∈ T) :
    Fintype (GroupInvElemNA ψ T hinv) :=
  Fintype.ofEquiv {x : V // x ∈ T}
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private instance {V H : Type*} [DecidableEq V] [Group H] {G : SimpleGraph V}
    (ψ : H →* (G ≃g G)) (T : Finset V)
    (hinv : ∀ (h : H), ∀ x ∈ T, (ψ h) x ∈ T) :
    DecidableEq (GroupInvElemNA ψ T hinv) :=
  fun a b => decidable_of_iff (a.val = b.val) GroupInvElemNA.ext_iff.symm

private instance {V H : Type*} [Group H] {G : SimpleGraph V}
    (ψ : H →* (G ≃g G)) (T : Finset V)
    (hinv : ∀ (h : H), ∀ x ∈ T, (ψ h) x ∈ T) :
    MulAction H (GroupInvElemNA ψ T hinv) where
  smul h x := ⟨(ψ h) x.val, hinv h x.val x.mem⟩
  one_smul x := by ext; change (ψ 1) x.val = x.val; rw [ψ.map_one]; rfl
  mul_smul h₁ h₂ x := by
    ext; change (ψ (h₁ * h₂)) x.val = (ψ h₁) ((ψ h₂) x.val); rw [ψ.map_mul]; rfl

private lemma card_groupInvElemNA {V H : Type*} [Fintype V] [DecidableEq V] [Group H]
    {G : SimpleGraph V} (ψ : H →* (G ≃g G)) (T : Finset V)
    (hinv : ∀ (h : H), ∀ x ∈ T, (ψ h) x ∈ T) :
    Fintype.card (GroupInvElemNA ψ T hinv) = T.card := by
  have heq : Fintype.card (GroupInvElemNA ψ T hinv) = Fintype.card {x : V // x ∈ T} :=
    Fintype.card_congr
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [heq, Fintype.card_coe]

private lemma pgroup_card_modEq_subFix_na {V H : Type*} [Fintype V] [DecidableEq V]
    [Group H] [Fintype H] {G : SimpleGraph V} {p : ℕ} [Fact p.Prime]
    (hpH : IsPGroup p H) (ψ : H →* (G ≃g G)) (T : Finset V)
    (hinv : ∀ (h : H), ∀ x ∈ T, (ψ h) x ∈ T) :
    T.card ≡ (T.filter fun x => ∀ h : H, (ψ h) x = x).card [MOD p] := by
  classical
  have hmod := hpH.card_modEq_card_fixedPoints (GroupInvElemNA ψ T hinv)
  rw [Nat.card_eq_fintype_card, card_groupInvElemNA, Nat.card_eq_fintype_card] at hmod
  have hfix_eq : Fintype.card (MulAction.fixedPoints H (GroupInvElemNA ψ T hinv)) =
      (T.filter fun x => ∀ h : H, (ψ h) x = x).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x => ⟨x.1.val, Finset.mem_filter.mpr ⟨x.1.mem, fun h =>
          congrArg GroupInvElemNA.val (x.2 h)⟩⟩
        invFun := fun y => ⟨⟨y.1, (Finset.mem_filter.mp y.2).1⟩, fun h =>
          GroupInvElemNA.ext ((Finset.mem_filter.mp y.2).2 h)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rwa [hfix_eq] at hmod

private lemma card_dvd_of_free_inv_finset_na {V H : Type*} [Fintype V] [DecidableEq V]
    [Group H] [Fintype H] {G : SimpleGraph V}
    (ψ : H →* (G ≃g G)) (T : Finset V)
    (hinv : ∀ (h : H), ∀ x ∈ T, (ψ h) x ∈ T)
    (hfree : ∀ (h : H), ∀ x ∈ T, (ψ h) x = x → h = 1) :
    Fintype.card H ∣ T.card := by
  classical
  let X := GroupInvElemNA ψ T hinv
  let rel := MulAction.orbitRel H X
  have hcardX : T.card = Fintype.card X := (card_groupInvElemNA ψ T hinv).symm
  rw [hcardX]
  have hpart : Fintype.card X =
      ∑ o : Quotient rel, Fintype.card {x : X // Quotient.mk'' x = o} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv (@Quotient.mk'' X rel)).symm
  rw [hpart]
  refine Finset.dvd_sum fun o _ => ?_
  refine Quotient.inductionOn' o fun x₀ => ?_
  have hbij : Function.Bijective (fun h : H =>
      (⟨h • x₀, Quotient.sound' ⟨h, rfl⟩⟩ :
        {x : X // @Quotient.mk'' X rel x = @Quotient.mk'' X rel x₀})) := by
    refine ⟨?_, ?_⟩
    · intro h₁ h₂ heq
      have hsmul : h₁ • x₀ = h₂ • x₀ := congrArg Subtype.val heq
      have hfix : (h₂⁻¹ * h₁) • x₀ = x₀ := by rw [mul_smul, hsmul, inv_smul_smul]
      have h1 : h₂⁻¹ * h₁ = 1 :=
        hfree (h₂⁻¹ * h₁) x₀.val x₀.mem (congrArg GroupInvElemNA.val hfix)
      exact (inv_mul_eq_one.mp h1).symm
    · rintro ⟨x, hx⟩
      rcases Quotient.exact' hx with ⟨h, rfl⟩
      exact ⟨h, rfl⟩
  rw [← Fintype.card_of_bijective hbij]

private lemma aut_pow_fix {V : Type*} {G : SimpleGraph V} (g : G ≃g G) {u : V}
    (hu : g u = u) : ∀ k : ℕ, (g ^ k) u = u
  | 0 => rfl
  | k + 1 => by rw [pow_succ', RelIso.mul_apply, aut_pow_fix g hu k, hu]

private lemma single_aut_card_modEq_fixSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p : ℕ} [hp : Fact p.Prime] {g : G ≃g G} (hg : orderOf g = p)
    (T : Finset V) (hinv : ∀ u ∈ T, g u ∈ T) :
    T.card ≡ (T.filter fun u => g u = u).card [MOD p] := by
  classical
  let Z := Subgroup.zpowers g
  have hZ_card : Nat.card ↥Z = p := by
    rw [Nat.card_zpowers, hg]
  have hpZ : IsPGroup p ↥Z := IsPGroup.of_card (by rw [hZ_card]; exact (pow_one p).symm)
  have hg_p : g ^ p = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  have hzpow_to_nat : ∀ k : ℤ, g ^ k = g ^ (k.emod (p : ℤ)).toNat := by
    intro k
    conv_lhs => rw [← Int.mul_ediv_add_emod k (p : ℤ)]
    rw [zpow_add, zpow_mul, zpow_natCast, hg_p, one_zpow, one_mul]
    have hnn : 0 ≤ k.emod (p : ℤ) := Int.emod_nonneg k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    rw [← zpow_natCast g (k.emod (p : ℤ)).toNat, Int.toNat_of_nonneg hnn]
    rfl
  have hZ_inv : ∀ z : ↥Z, ∀ u ∈ T, (Z.subtype z) u ∈ T := by
    rintro ⟨_, hmem⟩ u hu
    rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨k, rfl⟩
    change (g ^ k) u ∈ T
    rw [hzpow_to_nat k]
    generalize (k.emod (p : ℤ)).toNat = m
    induction m with
    | zero => simpa using hu
    | succ m ih => rw [pow_succ', RelIso.mul_apply]; exact hinv _ ih
  have hmod := pgroup_card_modEq_subFix_na hpZ Z.subtype T hZ_inv
  have hcard_eq : (T.filter fun x => ∀ h : ↥Z, (Z.subtype h) x = x).card =
      (T.filter fun u => g u = u).card := by
    congr 1
    ext u
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    refine ⟨fun h => h ⟨g, Subgroup.mem_zpowers g⟩, fun hgu ⟨_, hmem⟩ => ?_⟩
    rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨k, rfl⟩
    change (g ^ k) u = u
    rw [hzpow_to_nat k]
    exact aut_pow_fix g hgu _
  rwa [hcard_eq] at hmod

private lemma fixSet_inv_of_comm {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x y : G ≃g G} (hcomm : x * y = y * x) :
    ∀ u ∈ fixSet x, y u ∈ fixSet x := by
  intro u hu
  have hxu : x u = u := (Finset.mem_filter.mp hu).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  calc x (y u) = (x * y) u := rfl
    _ = (y * x) u := by rw [hcomm]
    _ = y (x u) := rfl
    _ = y u := by rw [hxu]

end InvariantActionsNA

/-! ### 3. Geodetic Petersen propagation and commuting `(3, p)` obstructions -/

section PetersenPropagationAndCommutingPrimes

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Geodetic Petersen Diameter-`2` Propagation**:
if `P₀` is a `10`-vertex `3`-regular geodetically closed subset of a degree-`57` Moore graph `G`,
and an automorphism `g` of prime order `p > 3` leaves `P₀` invariant and fixes at least one vertex
`u₀ ∈ P₀`, then `g` fixes `P₀` pointwise (`P₀ ⊆ fixSet g`). -/
theorem IsMooreGraph.petersen_subset_fixSet_of_prime_gt_three (hG : IsMooreGraph G 57)
    {P₀ : Finset V} (hclosed : IsGeodeticallyClosed G P₀)
    (hreg : ∀ u ∈ P₀, internalDeg G P₀ u = 3)
    {g : G ≃g G} {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) (hg : orderOf g = p)
    (hinv : ∀ u ∈ P₀, g u ∈ P₀) {u₀ : V} (hu₀ : u₀ ∈ P₀) (hfix₀ : g u₀ = u₀) :
    P₀ ⊆ fixSet g := by
  have : Fact p.Prime := ⟨hp⟩
  have hstep : ∀ u ∈ P₀, g u = u → ∀ w ∈ P₀, G.Adj u w → g w = w := by
    intro u huP hgu w hwP huw
    let N_u : Finset V := P₀.filter fun z => G.Adj u z
    have hNu_card : N_u.card = 3 := hreg u huP
    have hNu_inv : ∀ z ∈ N_u, g z ∈ N_u := by
      intro z hz
      rw [Finset.mem_filter] at hz ⊢
      refine ⟨hinv z hz.1, ?_⟩
      have hadj := g.map_rel_iff.mpr hz.2
      rwa [hgu] at hadj
    have hmod := single_aut_card_modEq_fixSet hg N_u hNu_inv
    rw [Nat.ModEq, hNu_card] at hmod
    have hle : (N_u.filter fun z => g z = z).card ≤ 3 :=
      hNu_card ▸ Finset.card_le_card (Finset.filter_subset _ N_u)
    have heq3 : (N_u.filter fun z => g z = z).card = 3 := by
      have hm1 : 3 % p = 3 := Nat.mod_eq_of_lt hp3
      have hm2 : (N_u.filter fun z => g z = z).card % p =
          (N_u.filter fun z => g z = z).card := Nat.mod_eq_of_lt (lt_of_le_of_lt hle hp3)
      omega
    have hEq : N_u.filter (fun z => g z = z) = N_u :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ N_u) (by rw [heq3, hNu_card])
    have hwNu : w ∈ N_u := Finset.mem_filter.mpr ⟨hwP, huw⟩
    rw [← hEq] at hwNu
    exact (Finset.mem_filter.mp hwNu).2
  intro v hvP
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  by_cases hvu : v = u₀
  · subst hvu; exact hfix₀
  · by_cases hadj : G.Adj u₀ v
    · exact hstep u₀ hu₀ hfix₀ v hvP hadj
    · rcases hG.unique_common (Ne.symm hvu) hadj with ⟨w, ⟨hu₀w, hvw⟩, _⟩
      have hwP : w ∈ P₀ := hclosed hu₀ hvP (Ne.symm hvu) hu₀w hvw
      have hgw : g w = w := hstep u₀ hu₀ hfix₀ w hwP hu₀w
      exact hstep w hwP hgw v hvP (G.adj_symm hvw)

/-- **No Commuting `(3, 7)` Automorphism Pair (`IsMooreGraph G 57`)**. -/
theorem IsMooreGraph.no_order3_comm_order7_aut (hG : IsMooreGraph G 57)
    {y x : G ≃g G} (hy : orderOf y = 3) (hx : orderOf x = 7) (hcomm : x * y = y * x) :
    False := by
  have hp7 : Nat.Prime 7 := by decide
  have : Fact (Nat.Prime 7) := ⟨hp7⟩
  let P₀ : Finset V := fixSet y
  obtain ⟨hP₀_card, hP₀_reg⟩ := hG.order3_fixSet_petersen hy
  have hinv : ∀ u ∈ P₀, x u ∈ P₀ := fixSet_inv_of_comm hcomm.symm
  have hmod := single_aut_card_modEq_fixSet hx P₀ hinv
  rw [Nat.ModEq, hP₀_card] at hmod
  have hpos : 0 < (P₀.filter fun u => x u = u).card := by omega
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hu₀
  have hsub : P₀ ⊆ fixSet x :=
    hG.petersen_subset_fixSet_of_prime_gt_three (hG.fixSet_geodeticallyClosed y) hP₀_reg
      hp7 (by norm_num) hx hinv hu₀.1 hu₀.2
  have hx7 : x ^ 7 = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
  have hx_ne : x ≠ 1 := by intro h; rw [h, orderOf_one] at hx; norm_num at hx
  have hdvd_a0 := hG.prime_order_a0_dvd_sub hp7 x hx7
  change 7 ∣ 3250 - (fixSet x).card at hdvd_a0
  have hlt : (fixSet x).card < 3250 := fixSet_card_lt_of_ne_one hG hx_ne
  have hge10 : 10 ≤ (fixSet x).card := hP₀_card ▸ Finset.card_le_card hsub
  rcases hG.geodetic_closed_classification (hG.fixSet_geodeticallyClosed x) hlt with
    hle2 | ⟨c, _, _, hleaves⟩ | ⟨r, hr_cases, hF_card, _⟩
  · omega
  · have hpos_er : 0 < (P₀.erase c).card := by
      have hpred : P₀.card - 1 ≤ (P₀.erase c).card := Finset.pred_card_le_card_erase
      have h10 : P₀.card = 10 := hP₀_card
      omega
    obtain ⟨u, hu_er⟩ := Finset.card_pos.mp hpos_er
    have huP : u ∈ P₀ := Finset.mem_of_mem_erase hu_er
    have huc : u ≠ c := Finset.ne_of_mem_erase hu_er
    have hdeg1 : internalDeg G (fixSet x) u = 1 := (hleaves u (hsub huP) huc).2
    have hdeg3 : internalDeg G P₀ u = 3 := hP₀_reg u huP
    have hdeg_le : internalDeg G P₀ u ≤ internalDeg G (fixSet x) u :=
      Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    omega
  · rcases hr_cases with rfl | rfl | rfl <;> (rw [hF_card] at hdvd_a0; norm_num at hdvd_a0)

/-- **No Commuting `(3, 13)` Automorphism Pair (`IsMooreGraph G 57`)**. -/
theorem IsMooreGraph.no_order3_comm_order13_aut (hG : IsMooreGraph G 57)
    {y x : G ≃g G} (hy : orderOf y = 3) (hx : orderOf x = 13) (hcomm : x * y = y * x) :
    False := by
  have hp13 : Nat.Prime 13 := by decide
  have : Fact (Nat.Prime 13) := ⟨hp13⟩
  let P₀ : Finset V := fixSet y
  obtain ⟨hP₀_card, _⟩ := hG.order3_fixSet_petersen hy
  have hinv : ∀ u ∈ P₀, x u ∈ P₀ := fixSet_inv_of_comm hcomm.symm
  have hmod := single_aut_card_modEq_fixSet hx P₀ hinv
  rw [Nat.ModEq, hP₀_card] at hmod
  have hpos : 0 < (P₀.filter fun u => x u = u).card := by omega
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hu₀
  have hu₀F : u₀ ∈ fixSet x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀.2⟩
  have hposF : 0 < a0 x := Finset.card_pos.mpr ⟨u₀, hu₀F⟩
  have ha0 := (hG.order13_brauer_displacement hx).1
  omega

/-- **No Commuting `(3, 19)` Automorphism Pair (`IsMooreGraph G 57`)**. -/
theorem IsMooreGraph.no_order3_comm_order19_aut (hG : IsMooreGraph G 57)
    {y x : G ≃g G} (hy : orderOf y = 3) (hx : orderOf x = 19) (hcomm : x * y = y * x) :
    False := by
  have hp19 : Nat.Prime 19 := by decide
  have : Fact (Nat.Prime 19) := ⟨hp19⟩
  let P₀ : Finset V := fixSet y
  obtain ⟨hP₀_card, _⟩ := hG.order3_fixSet_petersen hy
  have hinv : ∀ u ∈ P₀, x u ∈ P₀ := fixSet_inv_of_comm hcomm.symm
  have hmod := single_aut_card_modEq_fixSet hx P₀ hinv
  rw [Nat.ModEq, hP₀_card] at hmod
  have hge10 : 10 ≤ (P₀.filter fun u => x u = u).card := by
    have hle : (P₀.filter fun u => x u = u).card ≤ 10 :=
      hP₀_card ▸ Finset.card_le_card (Finset.filter_subset _ P₀)
    omega
  have hsub : (P₀.filter fun u => x u = u) ⊆ fixSet x := fun u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
  have hle_a0 : (P₀.filter fun u => x u = u).card ≤ a0 x := Finset.card_le_card hsub
  have ha0 := (hG.order19_brauer_displacement hx).1
  omega

theorem IsMooreGraph.orderOf_aut_ne_21 (hG : IsMooreGraph G 57) (g : G ≃g G) :
    orderOf g ≠ 21 := by
  intro hg
  have hy : orderOf (g ^ 7) = 3 := by rw [orderOf_pow' g (by norm_num), hg]; norm_num
  have hx : orderOf (g ^ 3) = 7 := by rw [orderOf_pow' g (by norm_num), hg]; norm_num
  have hcomm : g ^ 3 * g ^ 7 = g ^ 7 * g ^ 3 := by rw [← pow_add, ← pow_add]
  exact hG.no_order3_comm_order7_aut hy hx hcomm

theorem IsMooreGraph.orderOf_aut_ne_39 (hG : IsMooreGraph G 57) (g : G ≃g G) :
    orderOf g ≠ 39 := by
  intro hg
  have hy : orderOf (g ^ 13) = 3 := by rw [orderOf_pow' g (by norm_num), hg]; norm_num
  have hx : orderOf (g ^ 3) = 13 := by rw [orderOf_pow' g (by norm_num), hg]; norm_num
  have hcomm : g ^ 3 * g ^ 13 = g ^ 13 * g ^ 3 := by rw [← pow_add, ← pow_add]
  exact hG.no_order3_comm_order13_aut hy hx hcomm

theorem IsMooreGraph.orderOf_aut_ne_57 (hG : IsMooreGraph G 57) (g : G ≃g G) :
    orderOf g ≠ 57 := by
  intro hg
  have hy : orderOf (g ^ 19) = 3 := by rw [orderOf_pow' g (by norm_num), hg]; norm_num
  have hx : orderOf (g ^ 3) = 19 := by rw [orderOf_pow' g (by norm_num), hg]; norm_num
  have hcomm : g ^ 3 * g ^ 19 = g ^ 19 * g ^ 3 := by rw [← pow_add, ← pow_add]
  exact hG.no_order3_comm_order19_aut hy hx hcomm

theorem IsMooreGraph.orderOf_aut_ne_171 (hG : IsMooreGraph G 57) (g : G ≃g G) :
    orderOf g ≠ 171 := by
  intro hg
  have h57 : orderOf (g ^ 3) = 57 := by rw [orderOf_pow' g (by norm_num), hg]; norm_num
  exact hG.orderOf_aut_ne_57 (g ^ 3) h57

theorem IsMooreGraph.no_commGroup_card_21_injective (hG : IsMooreGraph G 57)
    {A : Type*} [CommGroup A] [Fintype A] (hA : Fintype.card A = 21)
    (φ : A →* (G ≃g G)) (hφ : Function.Injective φ) : False := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card 3 (by rw [hA]; norm_num : 3 ∣ Fintype.card A)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 7 (by rw [hA]; norm_num : 7 ∣ Fintype.card A)
  exact hG.no_order3_comm_order7_aut
    (by rw [orderOf_injective φ hφ, hy])
    (by rw [orderOf_injective φ hφ, hx])
    (by rw [← φ.map_mul, mul_comm, φ.map_mul])

theorem IsMooreGraph.no_commGroup_card_39_injective (hG : IsMooreGraph G 57)
    {A : Type*} [CommGroup A] [Fintype A] (hA : Fintype.card A = 39)
    (φ : A →* (G ≃g G)) (hφ : Function.Injective φ) : False := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card 3 (by rw [hA]; norm_num : 3 ∣ Fintype.card A)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 13 (by rw [hA]; norm_num : 13 ∣ Fintype.card A)
  exact hG.no_order3_comm_order13_aut
    (by rw [orderOf_injective φ hφ, hy])
    (by rw [orderOf_injective φ hφ, hx])
    (by rw [← φ.map_mul, mul_comm, φ.map_mul])

theorem IsMooreGraph.no_commGroup_card_57_injective (hG : IsMooreGraph G 57)
    {A : Type*} [CommGroup A] [Fintype A] (hA : Fintype.card A = 57)
    (φ : A →* (G ≃g G)) (hφ : Function.Injective φ) : False := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card 3 (by rw [hA]; norm_num : 3 ∣ Fintype.card A)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 19 (by rw [hA]; norm_num : 19 ∣ Fintype.card A)
  exact hG.no_order3_comm_order19_aut
    (by rw [orderOf_injective φ hφ, hy])
    (by rw [orderOf_injective φ hφ, hx])
    (by rw [← φ.map_mul, mul_comm, φ.map_mul])

/-- **Exclusion of All Groups of Order `171` of Exponent Dividing `57`
(`C_{57} × C_3` and Non-Abelian `SmallGroup(171, 4) ≅ C_3 × (C_{19} ⋊ C_3)`)**:
since `r^3 ≡ 1 (mod 19)` has only `3` roots `{1, 7, 11}` while a Sylow `3`-subgroup `P` has
cardinality `9 > 3`, conjugation on the unique normal Sylow `19`-subgroup cannot be injective on
`P`, producing a commuting `(3, 19)` pair. -/
theorem IsMooreGraph.no_group_card_171_exponent_57_injective (hG : IsMooreGraph G 57)
    {H : Type*} [Group H] [Fintype H] (hH : Fintype.card H = 171)
    (hexp : ∀ h : H, h ^ 57 = 1) (φ : H →* (G ≃g G)) (hφ : Function.Injective φ) :
    False := by
  classical
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨N⟩ : Nonempty (Sylow 19 H) := inferInstance
  obtain ⟨P⟩ : Nonempty (Sylow 3 H) := inferInstance
  obtain ⟨hN_nat, hN_idx⟩ := sylow_card_of_coprime (p := 19) (k := 1) (m := 9)
    (by norm_num) (by rw [hH]; norm_num) N
  obtain ⟨hP_nat, _⟩ := sylow_card_of_coprime (p := 3) (k := 2) (m := 19)
    (by norm_num) (by rw [hH]; norm_num) P
  have hdvd_n19 : Nat.card (Sylow 19 H) ∣ 9 := hN_idx ▸ Sylow.card_dvd_index N
  have hmod_n19 : Nat.card (Sylow 19 H) % 19 = 1 := card_sylow_modEq_one 19 H
  have hle_n19 : Nat.card (Sylow 19 H) ≤ 9 := Nat.le_of_dvd (by norm_num) hdvd_n19
  have hn19_eq1 : Nat.card (Sylow 19 H) = 1 :=
    fin_dvd_9_mod19 ⟨Nat.card (Sylow 19 H), by omega⟩ hdvd_n19 hmod_n19
  have : (N : Subgroup H).Normal := sylow_normal_of_card_eq_one 19 N hn19_eq1
  have hN_card : Fintype.card ↥(N : Subgroup H) = 19 := by
    rw [← Nat.card_eq_fintype_card]; exact hN_nat
  have hP_card : Fintype.card ↥(P : Subgroup H) = 9 := by
    rw [← Nat.card_eq_fintype_card]; exact hP_nat
  obtain ⟨xN, hxN_ord⟩ := exists_prime_orderOf_dvd_card 19
    (by rw [hN_card] : 19 ∣ Fintype.card ↥(N : Subgroup H))
  have hx_ord : orderOf (xN : H) = 19 := (Subgroup.orderOf_coe xN).trans hxN_ord
  have hx19 : (xN : H) ^ 19 = 1 := by simpa only [hx_ord] using pow_orderOf_eq_one (xN : H)
  have hbij := prime_subgroup_fin_bijective (N : Subgroup H) hN_card xN.2 hx_ord
  have hP_cube : ∀ y : ↥(P : Subgroup H), y.1 ^ 3 = 1 := by
    intro y
    have hy9 : y ^ 9 = 1 := by rw [← hP_card]; exact pow_card_eq_one
    have hy9_val : y.1 ^ 9 = 1 := congrArg Subtype.val hy9
    have hy57 : y.1 ^ 57 = 1 := hexp y.1
    calc y.1 ^ 3 = (y.1 ^ 9) ^ 6 * y.1 ^ 3 := by rw [hy9_val, one_pow, one_mul]
      _ = y.1 ^ 57 := by rw [← pow_mul, ← pow_add]
      _ = 1 := hy57
  have hex_r : ∀ y : ↥(P : Subgroup H), ∃ r : Fin 19, y.1 * xN.1 * y.1⁻¹ = xN.1 ^ (r : ℕ) := by
    intro y
    obtain ⟨r, hr⟩ := hbij.2 ⟨y.1 * xN.1 * y.1⁻¹,
      Subgroup.Normal.conj_mem ‹_› xN.1 xN.2 y.1⟩
    exact ⟨r, (congrArg Subtype.val hr).symm⟩
  let rOf : ↥(P : Subgroup H) → Fin 19 := fun y => Classical.choose (hex_r y)
  have hrOf_spec : ∀ y : ↥(P : Subgroup H), y.1 * xN.1 * y.1⁻¹ = xN.1 ^ (rOf y : ℕ) :=
    fun y => Classical.choose_spec (hex_r y)
  have hrOf_roots : ∀ y : ↥(P : Subgroup H),
      rOf y = ⟨1, by decide⟩ ∨ rOf y = ⟨7, by decide⟩ ∨ rOf y = ⟨11, by decide⟩ := by
    intro y
    have hiter := conj_pow_iter y.1 xN.1 (rOf y : ℕ) (hrOf_spec y) 3
    rw [hP_cube y, one_mul, inv_one, mul_one] at hiter
    have hmod_pow : xN.1 ^ ((rOf y : ℕ) ^ 3) = xN.1 ^ (((rOf y : ℕ) ^ 3) % 19) := by
      conv_lhs => rw [← Nat.div_add_mod ((rOf y : ℕ) ^ 3) 19]
      rw [pow_add, pow_mul, hx19, one_pow, one_mul]
    rw [hmod_pow] at hiter
    have heq_fin : (⟨1, by decide⟩ : Fin 19) =
        ⟨((rOf y : ℕ) ^ 3) % 19, Nat.mod_lt _ (by norm_num)⟩ :=
      hbij.1 (Subtype.ext (by dsimp; rw [pow_one]; exact hiter))
    exact mod19_cube_one_three_roots (rOf y) (congrArg Fin.val heq_fin).symm
  let tag : ↥(P : Subgroup H) → Fin 3 := fun y =>
    if rOf y = ⟨1, by decide⟩ then 0
    else if rOf y = ⟨7, by decide⟩ then 1 else 2
  have hlt_card : Fintype.card (Fin 3) < Fintype.card ↥(P : Subgroup H) := by
    rw [Fintype.card_fin, hP_card]; norm_num
  obtain ⟨y₁, y₂, hne, htag⟩ := Fintype.exists_ne_map_eq_of_card_lt tag hlt_card
  have hr_eq : rOf y₁ = rOf y₂ := by
    rcases hrOf_roots y₁ with h1 | h1 | h1 <;>
      rcases hrOf_roots y₂ with h2 | h2 | h2 <;>
      simp_all [tag]
  have hconj_eq : y₁.1 * xN.1 * y₁.1⁻¹ = y₂.1 * xN.1 * y₂.1⁻¹ := by
    rw [hrOf_spec y₁, hrOf_spec y₂, hr_eq]
  let yP : ↥(P : Subgroup H) := y₂⁻¹ * y₁
  have hyP_ne1 : yP.1 ≠ 1 := by
    intro h1
    apply hne
    ext
    exact (inv_mul_eq_one.mp h1).symm
  have hyP_ord : orderOf yP.1 = 3 :=
    orderOf_eq_prime (hP_cube yP) hyP_ne1
  have hcomm_yx : xN.1 * yP.1 = yP.1 * xN.1 := by
    have hconj_yP : yP.1 * xN.1 * yP.1⁻¹ = xN.1 := by
      dsimp only [yP, Subgroup.coe_mul, Subgroup.coe_inv]
      calc (y₂.1⁻¹ * y₁.1) * xN.1 * (y₂.1⁻¹ * y₁.1)⁻¹
          = y₂.1⁻¹ * (y₁.1 * xN.1 * y₁.1⁻¹) * y₂.1 := by group
        _ = y₂.1⁻¹ * (y₂.1 * xN.1 * y₂.1⁻¹) * y₂.1 := by rw [hconj_eq]
        _ = xN.1 := by group
    calc xN.1 * yP.1 = (yP.1 * xN.1 * yP.1⁻¹) * yP.1 := by rw [hconj_yP]
      _ = yP.1 * xN.1 := by group
  exact hG.no_order3_comm_order19_aut
    (by rw [orderOf_injective φ hφ, hyP_ord])
    (by rw [orderOf_injective φ hφ, hx_ord])
    (by rw [← φ.map_mul, hcomm_yx, φ.map_mul])

end PetersenPropagationAndCommutingPrimes

/-! ### 4. Order-`49` and non-abelian Frobenius order-`147` exclusions (`49 ∤ 56`) -/

private lemma mod5_inv_exists :
    ∀ t : Fin 5, t.1 ≠ 0 → ∃ s : Fin 5, (t.1 * s.1) % 5 = 1 := by decide

section Order49And147

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
private lemma prime_pow_aut_card_modEq_fixSet {p n : ℕ} [hp : Fact p.Prime]
    {g : G ≃g G} (hg : orderOf g = p ^ n)
    (T : Finset V) (hinv : ∀ u ∈ T, g u ∈ T) :
    T.card ≡ (T.filter fun u => g u = u).card [MOD p] := by
  classical
  let Z := Subgroup.zpowers g
  have hpn_pos : 0 < p ^ n := pow_pos hp.out.pos n
  have hZ_card : Nat.card ↥Z = p ^ n := by rw [Nat.card_zpowers, hg]
  have hpZ : IsPGroup p ↥Z := IsPGroup.of_card hZ_card
  have hg_pn : g ^ (p ^ n) = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  have hzpow_to_nat : ∀ k : ℤ, g ^ k = g ^ (k.emod ((p ^ n : ℕ) : ℤ)).toNat := by
    intro k
    conv_lhs => rw [← Int.mul_ediv_add_emod k ((p ^ n : ℕ) : ℤ)]
    rw [zpow_add, zpow_mul, zpow_natCast, hg_pn, one_zpow, one_mul]
    have hnn : 0 ≤ k.emod ((p ^ n : ℕ) : ℤ) :=
      Int.emod_nonneg k (Nat.cast_ne_zero.mpr (ne_of_gt hpn_pos))
    rw [← zpow_natCast g (k.emod ((p ^ n : ℕ) : ℤ)).toNat, Int.toNat_of_nonneg hnn]
    rfl
  have hZ_inv : ∀ z : ↥Z, ∀ u ∈ T, (Z.subtype z) u ∈ T := by
    rintro ⟨_, hmem⟩ u hu
    rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨k, rfl⟩
    change (g ^ k) u ∈ T
    rw [hzpow_to_nat k]
    generalize (k.emod ((p ^ n : ℕ) : ℤ)).toNat = m
    induction m with
    | zero => simpa using hu
    | succ m ih => rw [pow_succ', RelIso.mul_apply]; exact hinv _ ih
  have hmod := pgroup_card_modEq_subFix_na hpZ Z.subtype T hZ_inv
  have hcard_eq : (T.filter fun x => ∀ h : ↥Z, (Z.subtype h) x = x).card =
      (T.filter fun u => g u = u).card := by
    congr 1
    ext u
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    refine ⟨fun h => h ⟨g, Subgroup.mem_zpowers g⟩, fun hgu ⟨_, hmem⟩ => ?_⟩
    rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨k, rfl⟩
    change (g ^ k) u = u
    rw [hzpow_to_nat k]
    exact aut_pow_fix g hgu _
  rwa [hcard_eq] at hmod

/-- **No Automorphism of Order `49` (`IsMooreGraph G 57`, `49 ∤ 56` Leaf-Neighborhood Obstruction)**. -/
theorem IsMooreGraph.orderOf_aut_ne_49 (hG : IsMooreGraph G 57) (g : G ≃g G) :
    orderOf g ≠ 49 := by
  intro hg
  have hp7 : Nat.Prime 7 := by decide
  have : Fact (Nat.Prime 7) := ⟨hp7⟩
  have hg49 : g ^ 49 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  let x : G ≃g G := g ^ 7
  have hx : orderOf x = 7 := by rw [orderOf_pow' g (by norm_num), hg]; norm_num
  have hx7 : x ^ 7 = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
  have hx_ne : x ≠ 1 := by intro h; rw [h, orderOf_one] at hx; norm_num at hx
  let Fx : Finset V := fixSet x
  have hcomm_xg : x * g = g * x := by
    dsimp only [x]; rw [← pow_succ, ← pow_succ']
  have hFx_inv : ∀ u ∈ Fx, g u ∈ Fx := fixSet_inv_of_comm hcomm_xg
  have hdvd_a0 := hG.prime_order_a0_dvd_sub hp7 x hx7
  change 7 ∣ 3250 - Fx.card at hdvd_a0
  have hlt : Fx.card < 3250 := fixSet_card_lt_of_ne_one hG hx_ne
  have hclosed : IsGeodeticallyClosed G Fx := hG.fixSet_geodeticallyClosed x
  have hex_pair : ∃ c ℓ : V, G.Adj c ℓ ∧ g c = c ∧ g ℓ = ℓ ∧
      ∀ w ∈ Fx, G.Adj ℓ w → w = c := by
    by_cases hcard2 : Fx.card = 2
    · obtain ⟨c, ℓ, hcℓ, hpair⟩ := Finset.card_eq_two.mp hcard2
      have hcF : c ∈ Fx := by rw [hpair]; simp
      have hℓF : ℓ ∈ Fx := by rw [hpair]; simp
      have hadj : G.Adj c ℓ := by
        by_contra hnot
        rcases hG.unique_common hcℓ hnot with ⟨w, ⟨hcw, hℓw⟩, _⟩
        have hwF : w ∈ Fx := hclosed hcF hℓF hcℓ hcw hℓw
        rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hwF
        rcases hwF with rfl | rfl <;> [exact G.ne_of_adj hcw rfl; exact G.ne_of_adj hℓw rfl]
      have hmod := prime_pow_aut_card_modEq_fixSet (p := 7) (n := 2) (by norm_num [hg]) Fx hFx_inv
      rw [Nat.ModEq, hcard2] at hmod
      have hle2 : (Fx.filter fun u => g u = u).card ≤ 2 :=
        hcard2 ▸ Finset.card_le_card (Finset.filter_subset _ Fx)
      have heq2 : (Fx.filter fun u => g u = u).card = 2 := by omega
      have hEq : Fx.filter (fun u => g u = u) = Fx :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ Fx) (by rw [heq2, hcard2])
      have hgc : g c = c := by
        have hcF' := hcF; rw [← hEq] at hcF'; exact (Finset.mem_filter.mp hcF').2
      have hgℓ : g ℓ = ℓ := by
        have hℓF' := hℓF; rw [← hEq] at hℓF'; exact (Finset.mem_filter.mp hℓF').2
      refine ⟨c, ℓ, hadj, hgc, hgℓ, fun w hw hℓw => ?_⟩
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · rfl
      · exact False.elim (G.ne_of_adj hℓw rfl)
    · rcases hG.geodetic_closed_classification hclosed hlt with
        hle2 | ⟨c, hcF, hF_card, hleaves⟩ | ⟨r, hr_cases, hF_card, _⟩
      · exfalso; omega
      · have hk_ge8 : 8 ≤ internalDeg G Fx c := by omega
        have hgc : g c = c := by
          by_contra hne_gc
          have hgcF : g c ∈ Fx := hFx_inv c hcF
          have hdeg_gc1 : internalDeg G Fx (g c) = 1 := (hleaves (g c) hgcF hne_gc).2
          have hdeg_le : internalDeg G Fx c ≤ internalDeg G Fx (g c) := by
            have hbij_sub : Finset.image g (Fx.filter fun v => G.Adj c v) ⊆
                Fx.filter (fun v => G.Adj (g c) v) := by
              intro v hv
              rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
              rw [Finset.mem_filter] at hu ⊢
              exact ⟨hFx_inv u hu.1, g.map_rel_iff.mpr hu.2⟩
            calc internalDeg G Fx c
                = (Finset.image g (Fx.filter fun v => G.Adj c v)).card :=
                  (Finset.card_image_of_injective _ g.injective).symm
              _ ≤ (Fx.filter fun v => G.Adj (g c) v).card := Finset.card_le_card hbij_sub
          omega
        let Lx : Finset V := Fx.erase c
        have hLx_card : Lx.card = Fx.card - 1 := Finset.card_erase_of_mem hcF
        have hLx_inv : ∀ u ∈ Lx, g u ∈ Lx := by
          intro u hu
          rw [Finset.mem_erase] at hu ⊢
          exact ⟨fun hgu => hu.1 (g.injective (hgu.trans hgc.symm)), hFx_inv u hu.2⟩
        have hmod := prime_pow_aut_card_modEq_fixSet (p := 7) (n := 2)
          (by norm_num [hg]) Lx hLx_inv
        rw [Nat.ModEq] at hmod
        have hLx_mod : Lx.card % 7 = 1 := by omega
        have hpos : 0 < (Lx.filter fun u => g u = u).card := by omega
        obtain ⟨ℓ, hℓ⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_filter] at hℓ
        have hℓF : ℓ ∈ Fx := Finset.mem_of_mem_erase hℓ.1
        have hℓc : ℓ ≠ c := Finset.ne_of_mem_erase hℓ.1
        obtain ⟨hcℓ, hdeg1⟩ := hleaves ℓ hℓF hℓc
        refine ⟨c, ℓ, hcℓ, hgc, hℓ.2, fun w hw hℓw => ?_⟩
        have hc_mem : c ∈ Fx.filter (fun z => G.Adj ℓ z) :=
          Finset.mem_filter.mpr ⟨hcF, G.adj_symm hcℓ⟩
        have hw_mem : w ∈ Fx.filter (fun z => G.Adj ℓ z) :=
          Finset.mem_filter.mpr ⟨hw, hℓw⟩
        exact Finset.card_le_one.mp (le_of_eq hdeg1) w hw_mem c hc_mem
      · exfalso; rcases hr_cases with rfl | rfl | rfl <;> (rw [hF_card] at hdvd_a0; norm_num at hdvd_a0)
  obtain ⟨c, ℓ, hcℓ, hgc, hgℓ, huniq_c⟩ := hex_pair
  let S : Finset V := (G.neighborFinset ℓ).erase c
  have hc_nb : c ∈ G.neighborFinset ℓ :=
    (SimpleGraph.mem_neighborFinset G ℓ c).mpr (G.adj_symm hcℓ)
  have hS_card : S.card = 56 := by
    rw [Finset.card_erase_of_mem hc_nb, G.card_neighborFinset_eq_degree, hG.regular ℓ]
  have hS_g_inv : ∀ w ∈ S, g w ∈ S := by
    intro w hw
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw ⊢
    refine ⟨fun hgw => hw.1 (g.injective (hgw.trans hgc.symm)), ?_⟩
    have hadj := g.map_rel_iff.mpr hw.2
    rwa [hgℓ] at hadj
  classical
  let Z := Subgroup.zpowers g
  have hZ_card : Fintype.card ↥Z = 49 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hg]
  have hzpow_to_nat : ∀ k : ℤ, g ^ k = g ^ (k.emod 49).toNat := by
    intro k
    conv_lhs => rw [← Int.mul_ediv_add_emod k 49]
    rw [zpow_add, zpow_mul]
    have hg49z : g ^ (49 : ℤ) = 1 := by exact_mod_cast hg49
    rw [hg49z, one_zpow, one_mul]
    have hnn : 0 ≤ k.emod 49 := Int.emod_nonneg k (by norm_num)
    rw [← zpow_natCast g (k.emod 49).toNat, Int.toNat_of_nonneg hnn]
    rfl
  have hZ_inv : ∀ z : ↥Z, ∀ w ∈ S, (Z.subtype z) w ∈ S := by
    rintro ⟨_, hmem⟩ w hw
    rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨k, rfl⟩
    change (g ^ k) w ∈ S
    rw [hzpow_to_nat k]
    generalize (k.emod 49).toNat = m
    induction m with
    | zero => simpa using hw
    | succ m ih => rw [pow_succ', RelIso.mul_apply]; exact hS_g_inv _ ih
  have hx_no_fix : ∀ w ∈ S, x w ≠ w := by
    intro w hw hxw
    have hwF : w ∈ Fx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw⟩
    have hw_er := Finset.mem_erase.mp hw
    have hℓw : G.Adj ℓ w := (SimpleGraph.mem_neighborFinset G ℓ w).mp hw_er.2
    exact hw_er.1 (huniq_c w hwF hℓw)
  have h7t_no_fix : ∀ t : ℕ, 1 ≤ t → t < 7 → ∀ w ∈ S, (g ^ (7 * t)) w ≠ w := by
    intro t ht1 ht7 w hw hfix
    obtain ⟨s, hs⟩ := mod7_inv_exists ⟨t, ht7⟩ (by dsimp; omega)
    dsimp only at hs
    have hmul_eq : 7 * t * s.1 = 49 * ((t * s.1) / 7) + 7 := by
      calc 7 * t * s.1 = 7 * (t * s.1) := by ring
        _ = 7 * (7 * ((t * s.1) / 7) + (t * s.1) % 7) := by rw [Nat.div_add_mod]
        _ = 49 * ((t * s.1) / 7) + 7 := by rw [hs]; ring
    have hpow_s : ((g ^ (7 * t)) ^ s.1) w = w := aut_pow_fix (g ^ (7 * t)) hfix s.1
    rw [← pow_mul, hmul_eq, pow_add, pow_mul, hg49, one_pow, one_mul] at hpow_s
    exact hx_no_fix w hw hpow_s
  have hZ_free : ∀ z : ↥Z, ∀ w ∈ S, (Z.subtype z) w = w → z = 1 := by
    rintro ⟨_, hmem⟩ w hw hfix
    rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨k, rfl⟩
    change (g ^ k) w = w at hfix
    rw [hzpow_to_nat k] at hfix
    set m : ℕ := (k.emod 49).toNat
    have hm_lt : m < 49 := by
      have hnn : 0 ≤ k.emod 49 := Int.emod_nonneg k (by norm_num)
      have hlt49 : k.emod 49 < 49 := Int.emod_lt_of_pos k (by norm_num)
      omega
    by_cases hm0 : m = 0
    · apply Subtype.ext
      change g ^ k = 1
      rw [hzpow_to_nat k, show (k.emod 49).toNat = m from rfl, hm0, pow_zero]
    · exfalso
      by_cases hd7 : 7 ∣ m
      · rcases hd7 with ⟨t, hmt⟩
        rw [hmt] at hfix hm_lt hm0
        exact h7t_no_fix t (by omega) (by omega) w hw hfix
      · have hfix7 : ((g ^ m) ^ 7) w = w := aut_pow_fix (g ^ m) hfix 7
        have h7m : 7 * m = 49 * (m / 7) + 7 * (m % 7) := by omega
        rw [← pow_mul, mul_comm m 7, h7m, pow_add, pow_mul, hg49, one_pow, one_mul] at hfix7
        exact h7t_no_fix (m % 7) (by omega) (by omega) w hw hfix7
  have hdvd : Fintype.card ↥Z ∣ S.card :=
    card_dvd_of_free_inv_finset_na Z.subtype S hZ_inv hZ_free
  rw [hZ_card, hS_card] at hdvd
  omega

theorem IsMooreGraph.orderOf_aut_ne_147 (hG : IsMooreGraph G 57) (g : G ≃g G) :
    orderOf g ≠ 147 := by
  intro hg
  have h49 : orderOf (g ^ 3) = 49 := by rw [orderOf_pow' g (by norm_num), hg]; norm_num
  exact hG.orderOf_aut_ne_49 (g ^ 3) h49

/-- **Exclusion of Any Group Containing an Element of Order `49`
(Excludes `C_{49}`, `C_{147}`, and Non-Abelian Frobenius `SmallGroup(147, 1) ≅ C_{49} ⋊ C_3`)**. -/
theorem IsMooreGraph.no_order49_in_group_injective (hG : IsMooreGraph G 57)
    {H : Type*} [Group H] (φ : H →* (G ≃g G)) (hφ : Function.Injective φ)
    {x : H} (hx : orderOf x = 49) : False := by
  exact hG.orderOf_aut_ne_49 (φ x) (by rw [orderOf_injective φ hφ, hx])

/-- **Exclusion of All Abelian Groups of Order `147` (`C_{147}` and `C_{21} × C_7`)**. -/
theorem IsMooreGraph.no_commGroup_card_147_injective (hG : IsMooreGraph G 57)
    {A : Type*} [CommGroup A] [Fintype A] (hA : Fintype.card A = 147)
    (φ : A →* (G ≃g G)) (hφ : Function.Injective φ) : False := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card 3 (by rw [hA]; norm_num : 3 ∣ Fintype.card A)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 7 (by rw [hA]; norm_num : 7 ∣ Fintype.card A)
  exact hG.no_order3_comm_order7_aut
    (by rw [orderOf_injective φ hφ, hy])
    (by rw [orderOf_injective φ hφ, hx])
    (by rw [← φ.map_mul, mul_comm, φ.map_mul])

end Order49And147

/-! ### 5. Normal-`C_3` obstruction and non-abelian order-`75` / order-`375` exclusions -/

section NormalOrder3AndOrder75Or375

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Exclusion of Any Group with `25 ∣ |H|` and a Normal Subgroup of Cardinality `3`
(Excludes `C_{75}`, `C_{15} × C_5`, `C_{375}`, `C_{75} × C_5`, `C_{15} × C_5^2`, Non-Abelian
`SmallGroup(375, 4) ≅ C_3 × Heis_5`, and Non-Abelian `SmallGroup(375, 5) ≅ C_3 × (C_{25} ⋊ C_5)`)**. -/
theorem IsMooreGraph.no_normal_order3_with_25_dvd_card_injective (hG : IsMooreGraph G 57)
    {H : Type*} [Group H] [Fintype H] (hdvd25 : 25 ∣ Fintype.card H)
    (N : Subgroup H) [N.Normal] (hN : Nat.card ↥N = 3)
    (φ : H →* (G ≃g G)) (hφ : Function.Injective φ) : False := by
  classical
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have : Fact (Nat.Prime 3) := ⟨hp3⟩
  have : Fact (Nat.Prime 5) := ⟨hp5⟩
  have hN_card : Fintype.card ↥N = 3 := by rw [← Nat.card_eq_fintype_card]; exact hN
  obtain ⟨yN, hyN_ord⟩ := exists_prime_orderOf_dvd_card 3
    (by rw [hN_card] : 3 ∣ Fintype.card ↥N)
  have hy_ord : orderOf (yN : H) = 3 := (Subgroup.orderOf_coe yN).trans hyN_ord
  have hy3 : (yN : H) ^ 3 = 1 := by simpa only [hy_ord] using pow_orderOf_eq_one (yN : H)
  have hbijN := prime_subgroup_fin_bijective N hN_card yN.2 hy_ord
  obtain ⟨Q⟩ : Nonempty (Sylow 5 H) := inferInstance
  have hQ_p5 : IsPGroup 5 ↥(Q : Subgroup H) := Q.isPGroup'
  have h25_Q : 25 ∣ Fintype.card ↥(Q : Subgroup H) := by
    have hmul := Subgroup.card_mul_index (Q : Subgroup H)
    rw [@Nat.card_eq_fintype_card H, Nat.card_eq_fintype_card] at hmul
    have hnot5 : ¬ (5 ∣ (Q : Subgroup H).index) := Q.not_dvd_index
    have hcop5 : Nat.Coprime 5 (Q : Subgroup H).index :=
      (hp5.coprime_iff_not_dvd).mpr hnot5
    have hcop25 : Nat.Coprime 25 (Q : Subgroup H).index := by
      simpa using hcop5.pow_left 2
    exact hcop25.dvd_of_dvd_mul_right (hmul.symm ▸ hdvd25)
  have hQ_comm_y : ∀ q : ↥(Q : Subgroup H), q.1 * yN.1 = yN.1 * q.1 := by
    intro q
    obtain ⟨k, hk⟩ := hQ_p5 q
    have hqk : q.1 ^ (5 ^ k) = 1 := congrArg Subtype.val hk
    obtain ⟨r, hr⟩ := hbijN.2 ⟨q.1 * yN.1 * q.1⁻¹,
      Subgroup.Normal.conj_mem ‹_› yN.1 yN.2 q.1⟩
    have hconj : q.1 * yN.1 * q.1⁻¹ = yN.1 ^ (r : ℕ) := (congrArg Subtype.val hr).symm
    have hiter := conj_pow_iter q.1 yN.1 (r : ℕ) hconj (5 ^ k)
    rw [hqk, one_mul, inv_one, mul_one] at hiter
    have hmod3 : yN.1 ^ ((r : ℕ) ^ (5 ^ k)) = yN.1 ^ (((r : ℕ) ^ (5 ^ k)) % 3) := by
      conv_lhs => rw [← Nat.div_add_mod ((r : ℕ) ^ (5 ^ k)) 3]
      rw [pow_add, pow_mul, hy3, one_pow, one_mul]
    rw [hmod3] at hiter
    have heq_fin : (⟨1, by decide⟩ : Fin 3) =
        ⟨((r : ℕ) ^ (5 ^ k)) % 3, Nat.mod_lt _ (by norm_num)⟩ :=
      hbijN.1 (Subtype.ext (by dsimp; rw [pow_one]; exact hiter))
    have hval_mod : ((r : ℕ) ^ (5 ^ k)) % 3 = 1 := (congrArg Fin.val heq_fin).symm
    have hr1 : (r : ℕ) = 1 := by
      have hr_lt := r.isLt
      have hcases : (r : ℕ) = 0 ∨ (r : ℕ) = 1 ∨ (r : ℕ) = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · exfalso
        rw [h0, zero_pow (pow_ne_zero k (by norm_num))] at hval_mod
        omega
      · exact h1
      · exfalso
        rw [h2, pow2_pow5_mod3 k] at hval_mod
        omega
    rw [hr1, pow_one] at hconj
    calc q.1 * yN.1 = (q.1 * yN.1 * q.1⁻¹) * q.1 := by group
      _ = yN.1 * q.1 := by rw [hconj]
  have hy_aut : orderOf (φ yN.1) = 3 := by rw [orderOf_injective φ hφ, hy_ord]
  let P₀ : Finset V := fixSet (φ yN.1)
  obtain ⟨hP₀_card, hP₀_reg⟩ := hG.order3_fixSet_petersen hy_aut
  let ψQ : ↥(Q : Subgroup H) →* (G ≃g G) := φ.comp (Q : Subgroup H).subtype
  have hQ_inv_P₀ : ∀ q : ↥(Q : Subgroup H), ∀ u ∈ P₀, (ψQ q) u ∈ P₀ := by
    intro q
    exact fixSet_inv_of_comm (by dsimp [ψQ]; rw [← φ.map_mul, ← φ.map_mul, hQ_comm_y q])
  have hnot_free : ¬ (∀ q : ↥(Q : Subgroup H), ∀ u ∈ P₀, (ψQ q) u = u → q = 1) := by
    intro hfree
    have hdvd10 : Fintype.card ↥(Q : Subgroup H) ∣ P₀.card :=
      card_dvd_of_free_inv_finset_na ψQ P₀ hQ_inv_P₀ hfree
    rw [hP₀_card] at hdvd10
    have : 25 ∣ 10 := dvd_trans h25_Q hdvd10
    omega
  simp only [not_forall] at hnot_free
  rcases hnot_free with ⟨q₀, u₀, hu₀P, hq₀_fix, hq₀_ne1⟩
  obtain ⟨m, hm_ord⟩ := exists_prime_order_pow_of_isPGroup hp5 hQ_p5 hq₀_ne1
  let τQ : ↥(Q : Subgroup H) := q₀ ^ (5 ^ m)
  have hτ_ord : orderOf (φ τQ.1) = 5 := by
    rw [orderOf_injective φ hφ, Subgroup.orderOf_coe τQ]; exact hm_ord
  have hτ_fix₀ : (φ τQ.1) u₀ = u₀ := by
    change (ψQ (q₀ ^ (5 ^ m))) u₀ = u₀
    rw [ψQ.map_pow]
    exact aut_pow_fix (ψQ q₀) hq₀_fix (5 ^ m)
  have hτ_inv_P₀ : ∀ u ∈ P₀, (φ τQ.1) u ∈ P₀ := hQ_inv_P₀ τQ
  have hP₀_sub_τ : P₀ ⊆ fixSet (φ τQ.1) :=
    hG.petersen_subset_fixSet_of_prime_gt_three
      (hG.fixSet_geodeticallyClosed (φ yN.1)) hP₀_reg hp5 (by norm_num) hτ_ord
      hτ_inv_P₀ hu₀P hτ_fix₀
  have hge10 : 10 ≤ (fixSet (φ τQ.1)).card := hP₀_card ▸ Finset.card_le_card hP₀_sub_τ
  have hFτ_50 : (fixSet (φ τQ.1)).card = 50 := by
    rcases hG.order5_fixSet_card hτ_ord with h0 | ⟨h5, _⟩ | h50 <;> omega
  have hy_inv_Fτ : ∀ u ∈ fixSet (φ τQ.1), (φ yN.1) u ∈ fixSet (φ τQ.1) :=
    fixSet_inv_of_comm (by rw [← φ.map_mul, ← φ.map_mul, hQ_comm_y τQ])
  have hmod3 := single_aut_card_modEq_fixSet hy_aut (fixSet (φ τQ.1)) hy_inv_Fτ
  have hfilt_eq : ((fixSet (φ τQ.1)).filter fun u => (φ yN.1) u = u) = P₀ := by
    ext u
    simp only [Finset.mem_filter, P₀, fixSet, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun hu => ⟨(Finset.mem_filter.mp (hP₀_sub_τ
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩))).2, hu⟩⟩
  rw [Nat.ModEq, hFτ_50, hfilt_eq, hP₀_card] at hmod3
  omega

theorem IsMooreGraph.orderOf_aut_ne_75 (hG : IsMooreGraph G 57) (g : G ≃g G) :
    orderOf g ≠ 75 := by
  classical
  intro hg
  let Z := Subgroup.zpowers g
  have hZ_card : Fintype.card ↥Z = 75 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hg]
  have hy_mem : g ^ 25 ∈ Z := Subgroup.npow_mem_zpowers g 25
  let yZ : ↥Z := ⟨g ^ 25, hy_mem⟩
  have hyZ_ord : orderOf yZ = 3 := by
    rw [← Subgroup.orderOf_coe, show (yZ : G ≃g G) = g ^ 25 from rfl,
      orderOf_pow' g (by norm_num), hg]
    norm_num
  let N : Subgroup ↥Z := Subgroup.zpowers yZ
  have hN_normal : N.Normal :=
    { conj_mem := fun n hn x => by
        have hxcomm : x * n * x⁻¹ = n := by
          rcases x with ⟨_, hxk⟩; rcases n with ⟨_, hnj⟩
          rcases Subgroup.mem_zpowers_iff.mp hxk with ⟨k, rfl⟩
          rcases Subgroup.mem_zpowers_iff.mp hnj with ⟨j, rfl⟩
          apply Subtype.ext
          simp only [Subgroup.coe_mul, Subgroup.coe_inv]
          rw [← zpow_add, ← zpow_neg, ← zpow_add, add_comm k j, add_assoc, add_neg_cancel, add_zero]
        rwa [hxcomm] }
  have hN_card : Nat.card ↥N = 3 := by rw [Nat.card_zpowers, hyZ_ord]
  exact hG.no_normal_order3_with_25_dvd_card_injective
    (by rw [hZ_card]; norm_num) N hN_card Z.subtype Subtype.val_injective

theorem IsMooreGraph.orderOf_aut_ne_375 (hG : IsMooreGraph G 57) (g : G ≃g G) :
    orderOf g ≠ 375 := by
  intro hg
  have h75 : orderOf (g ^ 5) = 75 := by rw [orderOf_pow' g (by norm_num), hg]; norm_num
  exact hG.orderOf_aut_ne_75 (g ^ 5) h75

/-- **Sylow `n_3 = 25` Classification for Order-`75` Subgroups of `G ≃g G`
(Excludes `C_{75}` and `C_{15} × C_5`)**. -/
theorem IsMooreGraph.card_75_sylow3_count_eq_25 (hG : IsMooreGraph G 57)
    {H : Type*} [Group H] [Fintype H] (hH : Fintype.card H = 75)
    (φ : H →* (G ≃g G)) (hφ : Function.Injective φ) :
    Nat.card (Sylow 3 H) = 25 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨P⟩ : Nonempty (Sylow 3 H) := inferInstance
  obtain ⟨hP_nat, hP_idx⟩ := sylow_card_of_coprime (p := 3) (k := 1) (m := 25)
    (by norm_num) (by rw [hH]; norm_num) P
  have hdvd : Nat.card (Sylow 3 H) ∣ 25 := hP_idx ▸ Sylow.card_dvd_index P
  have hmod : Nat.card (Sylow 3 H) % 3 = 1 := card_sylow_modEq_one 3 H
  have hle : Nat.card (Sylow 3 H) ≤ 25 := Nat.le_of_dvd (by norm_num) hdvd
  rcases fin_dvd_25_mod3 ⟨Nat.card (Sylow 3 H), by omega⟩ hdvd hmod with h1 | h25
  · exfalso
    have : (P : Subgroup H).Normal := sylow_normal_of_card_eq_one 3 P h1
    exact hG.no_normal_order3_with_25_dvd_card_injective
      (by rw [hH]; norm_num) (P : Subgroup H) (by simpa using hP_nat) φ hφ
  · exact h25

/-- **Sylow `n_3 = 25` Classification for Order-`375` Subgroups of `G ≃g G`
(Excludes `C_{375}`, `C_{75} × C_5`, `C_{15} × C_5^2`, Non-Abelian `C_3 × Heis_5`,
and Non-Abelian `C_3 × (C_{25} ⋊ C_5)`)**. -/
theorem IsMooreGraph.card_375_sylow3_count_eq_25 (hG : IsMooreGraph G 57)
    {H : Type*} [Group H] [Fintype H] (hH : Fintype.card H = 375)
    (φ : H →* (G ≃g G)) (hφ : Function.Injective φ) :
    Nat.card (Sylow 3 H) = 25 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨P⟩ : Nonempty (Sylow 3 H) := inferInstance
  obtain ⟨hP_nat, hP_idx⟩ := sylow_card_of_coprime (p := 3) (k := 1) (m := 125)
    (by norm_num) (by rw [hH]; norm_num) P
  have hdvd : Nat.card (Sylow 3 H) ∣ 125 := hP_idx ▸ Sylow.card_dvd_index P
  have hmod : Nat.card (Sylow 3 H) % 3 = 1 := card_sylow_modEq_one 3 H
  have hle : Nat.card (Sylow 3 H) ≤ 125 := Nat.le_of_dvd (by norm_num) hdvd
  rcases fin_dvd_125_mod3 ⟨Nat.card (Sylow 3 H), by omega⟩ hdvd hmod with h1 | h25
  · exfalso
    have : (P : Subgroup H).Normal := sylow_normal_of_card_eq_one 3 P h1
    exact hG.no_normal_order3_with_25_dvd_card_injective
      (by rw [hH]; norm_num) (P : Subgroup H) (by simpa using hP_nat) φ hφ
  · exact h25

end NormalOrder3AndOrder75Or375

/-! ### 6. Order-`55` fixed-cycle coincidence and non-abelian order-`275` exclusions (`25 ∤ 3245`) -/

section Order55And275

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Commuting `(5, 11)` Fixed-Set Coincidence (`IsMooreGraph G 57`)**:
if `q` and `x` commute with `orderOf q = 5` and `orderOf x = 11`, then either `fixSet q = ∅`
or `fixSet q = fixSet x` (ruling out `(fixSet q).card = 50` and any fixed points outside `fixSet x`). -/
theorem IsMooreGraph.order5_comm_order11_fixSet_empty_or_eq (hG : IsMooreGraph G 57)
    {q x : G ≃g G} (hq : orderOf q = 5) (hx : orderOf x = 11) (hcomm : q * x = x * q) :
    fixSet q = ∅ ∨ fixSet q = fixSet x := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hx_card : (fixSet x).card = 5 := (hG.order11_brauer_displacement hx).1
  have hq_inv_Fx : ∀ u ∈ fixSet x, q u ∈ fixSet x := fixSet_inv_of_comm hcomm.symm
  have hx_inv_Fq : ∀ u ∈ fixSet q, x u ∈ fixSet q := fixSet_inv_of_comm hcomm
  have hmod5 := single_aut_card_modEq_fixSet hq (fixSet x) hq_inv_Fx
  have hmod11 := single_aut_card_modEq_fixSet hx (fixSet q) hx_inv_Fq
  have hinter_eq : ((fixSet x).filter fun u => q u = u) =
      ((fixSet q).filter fun u => x u = u) := by
    ext u; simp [fixSet, and_comm]
  rw [Nat.ModEq, hx_card] at hmod5
  rw [Nat.ModEq, ← hinter_eq] at hmod11
  have hinter_le5 : ((fixSet x).filter fun u => q u = u).card ≤ 5 :=
    hx_card ▸ Finset.card_le_card (Finset.filter_subset _ (fixSet x))
  rcases hG.order5_fixSet_card hq with h0 | ⟨h5, _⟩ | h50
  · exact Or.inl (Finset.card_eq_zero.mp h0)
  · right
    rw [h5] at hmod11
    have hinter5 : ((fixSet x).filter fun u => q u = u).card = 5 := by omega
    have hsub : fixSet x ⊆ fixSet q := by
      have hEq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ (fixSet x))
        (by rw [hinter5, hx_card])
      intro u hu
      rw [← hEq] at hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [h5, hx_card])).symm
  · exfalso
    rw [h50] at hmod11
    omega

/-- **Order-`55` Fixed-Point Theorem (`IsMooreGraph G 57`)**:
every automorphism of order `55` fixes either `0` or `5` vertices. -/
theorem IsMooreGraph.order55_fixSet_card (hG : IsMooreGraph G 57) {g : G ≃g G}
    (hg : orderOf g = 55) :
    a0 g = 0 ∨ a0 g = 5 := by
  let q := g ^ 11
  let x := g ^ 5
  have hq : orderOf q = 5 := by dsimp [q]; rw [orderOf_pow' g (by norm_num), hg]; norm_num
  have hx : orderOf x = 11 := by dsimp [x]; rw [orderOf_pow' g (by norm_num), hg]; norm_num
  have hcomm : q * x = x * q := by dsimp [q, x]; rw [← pow_add, ← pow_add]
  have hx_card : (fixSet x).card = 5 := (hG.order11_brauer_displacement hx).1
  have hg55 : g ^ 55 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  have hsub_q : fixSet g ⊆ fixSet q := fun u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, aut_pow_fix g (Finset.mem_filter.mp hu).2 11⟩
  rcases hG.order5_comm_order11_fixSet_empty_or_eq hq hx hcomm with hemp | heq
  · left
    have hle : (fixSet g).card ≤ 0 := by
      have h := Finset.card_le_card hsub_q
      rwa [hemp, Finset.card_empty] at h
    change (fixSet g).card = 0; omega
  · right
    have heq_g : fixSet g = fixSet x := by
      apply Finset.eq_of_subset_of_card_le
      · intro u hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, aut_pow_fix g (Finset.mem_filter.mp hu).2 5⟩
      · apply Finset.card_le_card
        intro u hu
        have hxu : x u = u := (Finset.mem_filter.mp hu).2
        have hqu : q u = u := by
          have hu' := hu; rw [← heq] at hu'; exact (Finset.mem_filter.mp hu').2
        have hx9 : (g ^ 45) u = u := by
          have : g ^ 45 = x ^ 9 := by dsimp [x]; rw [← pow_mul]
          rw [this]; exact aut_pow_fix x hxu 9
        have hgu : g u = u := by
          have h56_l : g ^ 56 = g := by
            rw [show (56 : ℕ) = 55 + 1 by norm_num, pow_add, hg55, one_mul, pow_one]
          have h56_r : g ^ 56 = g ^ 45 * q := by
            dsimp [q]; rw [← pow_add]
          calc g u = (g ^ 56) u := by rw [h56_l]
            _ = (g ^ 45 * q) u := by rw [h56_r]
            _ = (g ^ 45) (q u) := by rw [RelIso.mul_apply]
            _ = u := by rw [hqu, hx9]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu⟩
    change (fixSet g).card = 5
    rw [heq_g, hx_card]

/-- **Exclusion of All Abelian Groups of Order `275` (`C_{275}` and `C_{55} × C_5`)**:
every order-`5` element in the Sylow `5`-subgroup `Q` (`|Q| = 25`) commutes with an order-`11`
element `x` and hence has no fixed points in `V \ fixSet x` (`3245` vertices), forcing `Q` to act
freely on `V \ fixSet x` (`25 ∣ 3245`, impossible). -/
theorem IsMooreGraph.no_commGroup_card_275_injective (hG : IsMooreGraph G 57)
    {A : Type*} [CommGroup A] [Fintype A] (hA : Fintype.card A = 275)
    (φ : A →* (G ≃g G)) (hφ : Function.Injective φ) : False := by
  classical
  have hp5 : Nat.Prime 5 := by decide
  have hp11 : Nat.Prime 11 := by decide
  have : Fact (Nat.Prime 5) := ⟨hp5⟩
  have : Fact (Nat.Prime 11) := ⟨hp11⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 11
    (by rw [hA]; norm_num : 11 ∣ Fintype.card A)
  have hx_aut : orderOf (φ x) = 11 := by rw [orderOf_injective φ hφ, hx]
  let C5 : Finset V := fixSet (φ x)
  have hC5_card : C5.card = 5 := (hG.order11_brauer_displacement hx_aut).1
  obtain ⟨Q⟩ : Nonempty (Sylow 5 A) := inferInstance
  obtain ⟨hQ_nat, _⟩ := sylow_card_of_coprime (p := 5) (k := 2) (m := 11)
    (by norm_num) (by rw [hA]; norm_num) Q
  have hQ_card : Fintype.card ↥(Q : Subgroup A) = 25 := by
    rw [← Nat.card_eq_fintype_card]; exact hQ_nat
  have hQ_p5 : IsPGroup 5 ↥(Q : Subgroup A) := Q.isPGroup'
  let T : Finset V := Finset.univ \ C5
  have hT_card : T.card = 3245 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C5), Finset.card_univ,
      hG.card_vertices_57, hC5_card]
  let ψQ : ↥(Q : Subgroup A) →* (G ≃g G) := φ.comp (Q : Subgroup A).subtype
  have hA_inv_C5 : ∀ a : A, ∀ u ∈ C5, (φ a) u ∈ C5 := fun a =>
    fixSet_inv_of_comm (by rw [← φ.map_mul, mul_comm, φ.map_mul])
  have hT_inv : ∀ q : ↥(Q : Subgroup A), ∀ w ∈ T, (ψQ q) w ∈ T := by
    intro q w hw
    rw [Finset.mem_sdiff] at hw ⊢
    refine ⟨Finset.mem_univ _, fun hmem => hw.2 ?_⟩
    have hinv_mem := hA_inv_C5 (q⁻¹).1 ((ψQ q) w) hmem
    change (φ q.1⁻¹) ((φ q.1) w) ∈ C5 at hinv_mem
    rwa [← RelIso.mul_apply, ← φ.map_mul, inv_mul_cancel, φ.map_one, RelIso.one_apply] at hinv_mem
  have hT_free : ∀ q : ↥(Q : Subgroup A), ∀ w ∈ T, (ψQ q) w = w → q = 1 := by
    intro q w hw hfix
    by_contra hq1
    obtain ⟨m, hm_ord⟩ := exists_prime_order_pow_of_isPGroup hp5 hQ_p5 hq1
    let q' : ↥(Q : Subgroup A) := q ^ (5 ^ m)
    have hq'_ord : orderOf (φ q'.1) = 5 := by
      rw [orderOf_injective φ hφ, Subgroup.orderOf_coe q']; exact hm_ord
    have hq'_fix : (φ q'.1) w = w := by
      change (ψQ (q ^ (5 ^ m))) w = w
      rw [ψQ.map_pow]
      exact aut_pow_fix (ψQ q) hfix (5 ^ m)
    have hcomm : (φ q'.1) * (φ x) = (φ x) * (φ q'.1) := by
      rw [← φ.map_mul, mul_comm, φ.map_mul]
    have hw_Fq' : w ∈ fixSet (φ q'.1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'_fix⟩
    rcases hG.order5_comm_order11_fixSet_empty_or_eq hq'_ord hx_aut hcomm with hemp | heq
    · rw [hemp] at hw_Fq'; exact Finset.notMem_empty w hw_Fq'
    · rw [heq] at hw_Fq'; exact (Finset.mem_sdiff.mp hw).2 hw_Fq'
  have hdvd : Fintype.card ↥(Q : Subgroup A) ∣ T.card :=
    card_dvd_of_free_inv_finset_na ψQ T hT_inv hT_free
  rw [hQ_card, hT_card] at hdvd
  omega

/-- **Exclusion of All Groups of Order `275` Containing an Element of Order `25`
(Excludes `C_{275}` and Non-Abelian Frobenius-Twisted `SmallGroup(275, 1) ≅ C_{11} ⋊ C_{25}`)**:
Sylow forces the unique subgroup `N` of order `11` to be normal; since `(r^{25} ≡ 1 mod 11) →
(r^5 ≡ 1 mod 11)` for every `r`, `y^5` of order `5` centralizes `N`, forcing `⟨y⟩` of order `25`
to act freely on `V \ C5` (`25 ∣ 3245`, impossible). -/
theorem IsMooreGraph.no_group_card_275_with_order25_injective (hG : IsMooreGraph G 57)
    {H : Type*} [Group H] [Fintype H] (hH : Fintype.card H = 275)
    {y : H} (hy : orderOf y = 25)
    (φ : H →* (G ≃g G)) (hφ : Function.Injective φ) : False := by
  classical
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨N⟩ : Nonempty (Sylow 11 H) := inferInstance
  obtain ⟨hN_nat, hN_idx⟩ := sylow_card_of_coprime (p := 11) (k := 1) (m := 25)
    (by norm_num) (by rw [hH]; norm_num) N
  have hdvd_n11 : Nat.card (Sylow 11 H) ∣ 25 := hN_idx ▸ Sylow.card_dvd_index N
  have hmod_n11 : Nat.card (Sylow 11 H) % 11 = 1 := card_sylow_modEq_one 11 H
  have hle_n11 : Nat.card (Sylow 11 H) ≤ 25 := Nat.le_of_dvd (by norm_num) hdvd_n11
  have hn11_eq1 : Nat.card (Sylow 11 H) = 1 :=
    fin_dvd_25_mod11 ⟨Nat.card (Sylow 11 H), by omega⟩ hdvd_n11 hmod_n11
  have : (N : Subgroup H).Normal := sylow_normal_of_card_eq_one 11 N hn11_eq1
  have hN_card : Fintype.card ↥(N : Subgroup H) = 11 := by
    rw [← Nat.card_eq_fintype_card]; exact hN_nat
  obtain ⟨xN, hxN_ord⟩ := exists_prime_orderOf_dvd_card 11
    (by rw [hN_card] : 11 ∣ Fintype.card ↥(N : Subgroup H))
  have hx_ord : orderOf (xN : H) = 11 := (Subgroup.orderOf_coe xN).trans hxN_ord
  have hx11 : (xN : H) ^ 11 = 1 := by simpa only [hx_ord] using pow_orderOf_eq_one (xN : H)
  have hbij := prime_subgroup_fin_bijective (N : Subgroup H) hN_card xN.2 hx_ord
  have hy25 : y ^ 25 = 1 := by rw [← hy]; exact pow_orderOf_eq_one y
  obtain ⟨r, hr⟩ := hbij.2 ⟨y * xN.1 * y⁻¹,
    Subgroup.Normal.conj_mem ‹_› xN.1 xN.2 y⟩
  have hconj : y * xN.1 * y⁻¹ = xN.1 ^ (r : ℕ) := (congrArg Subtype.val hr).symm
  have hiter25 := conj_pow_iter y xN.1 (r : ℕ) hconj 25
  rw [hy25, one_mul, inv_one, mul_one] at hiter25
  have hmod25 : xN.1 ^ ((r : ℕ) ^ 25) = xN.1 ^ (((r : ℕ) ^ 25) % 11) := by
    conv_lhs => rw [← Nat.div_add_mod ((r : ℕ) ^ 25) 11]
    rw [pow_add, pow_mul, hx11, one_pow, one_mul]
  rw [hmod25] at hiter25
  have heq25 : (⟨1, by decide⟩ : Fin 11) =
      ⟨((r : ℕ) ^ 25) % 11, Nat.mod_lt _ (by norm_num)⟩ :=
    hbij.1 (Subtype.ext (by dsimp; rw [pow_one]; exact hiter25))
  have hr5_mod : ((r : ℕ) ^ 5) % 11 = 1 :=
    mod11_pow25_imp_pow5 r (congrArg Fin.val heq25).symm
  have hy5_comm : y ^ 5 * xN.1 = xN.1 * y ^ 5 := by
    have hiter5 := conj_pow_iter y xN.1 (r : ℕ) hconj 5
    have hmod5 : xN.1 ^ ((r : ℕ) ^ 5) = xN.1 := by
      conv_lhs => rw [← Nat.div_add_mod ((r : ℕ) ^ 5) 11]
      rw [pow_add, pow_mul, hx11, one_pow, one_mul, hr5_mod, pow_one]
    rw [hmod5] at hiter5
    calc y ^ 5 * xN.1 = (y ^ 5 * xN.1 * (y ^ 5)⁻¹) * y ^ 5 := by group
      _ = xN.1 * y ^ 5 := by rw [hiter5]
  have hx_aut : orderOf (φ xN.1) = 11 := by rw [orderOf_injective φ hφ, hx_ord]
  have hy5_aut : orderOf (φ (y ^ 5)) = 5 := by
    rw [orderOf_injective φ hφ, orderOf_pow' y (by norm_num), hy]; norm_num
  let C5 : Finset V := fixSet (φ xN.1)
  have hC5_card : C5.card = 5 := (hG.order11_brauer_displacement hx_aut).1
  have hH_inv_C5 : ∀ h : H, ∀ u ∈ C5, (φ h) u ∈ C5 := by
    intro h u hu
    have hxu : (φ xN.1) u = u := (Finset.mem_filter.mp hu).2
    obtain ⟨s, hs⟩ := hbij.2 ⟨h⁻¹ * xN.1 * h,
      by simpa only [inv_inv] using Subgroup.Normal.conj_mem ‹_› xN.1 xN.2 h⁻¹⟩
    have hconj_inv : h⁻¹ * xN.1 * h = xN.1 ^ (s : ℕ) := by
      simpa using (congrArg Subtype.val hs).symm
    have hfix_pow : (φ (h⁻¹ * xN.1 * h)) u = u := by
      rw [hconj_inv, φ.map_pow]
      exact aut_pow_fix (φ xN.1) hxu (s : ℕ)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hmul_u := congrArg (φ h) hfix_pow
    simpa [φ.map_mul, φ.map_inv] using hmul_u
  let T : Finset V := Finset.univ \ C5
  have hT_card : T.card = 3245 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C5), Finset.card_univ,
      hG.card_vertices_57, hC5_card]
  have hH_inv_T : ∀ h : H, ∀ w ∈ T, (φ h) w ∈ T := by
    intro h w hw
    rw [Finset.mem_sdiff] at hw ⊢
    refine ⟨Finset.mem_univ _, fun hmem => hw.2 ?_⟩
    have hinv_mem := hH_inv_C5 h⁻¹ ((φ h) w) hmem
    rwa [← RelIso.mul_apply, ← φ.map_mul, inv_mul_cancel, φ.map_one, RelIso.one_apply] at hinv_mem
  have hy5_no_fix : ∀ w ∈ T, (φ (y ^ 5)) w ≠ w := by
    intro w hw hfix
    have hw_Fy5 : w ∈ fixSet (φ (y ^ 5)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩
    have hcomm_aut : (φ (y ^ 5)) * (φ xN.1) = (φ xN.1) * (φ (y ^ 5)) := by
      rw [← φ.map_mul, ← φ.map_mul, hy5_comm]
    rcases hG.order5_comm_order11_fixSet_empty_or_eq hy5_aut hx_aut hcomm_aut with hemp | heq
    · rw [hemp] at hw_Fy5; exact Finset.notMem_empty w hw_Fy5
    · rw [heq] at hw_Fy5; exact (Finset.mem_sdiff.mp hw).2 hw_Fy5
  have h5t_no_fix : ∀ t : ℕ, 1 ≤ t → t < 5 → ∀ w ∈ T, ((φ y) ^ (5 * t)) w ≠ w := by
    intro t ht1 ht5 w hw hfix
    obtain ⟨s, hs⟩ := mod5_inv_exists ⟨t, ht5⟩ (by dsimp; omega)
    dsimp only at hs
    have hmul_eq : 5 * t * s.1 = 25 * ((t * s.1) / 5) + 5 := by
      calc 5 * t * s.1 = 5 * (t * s.1) := by ring
        _ = 5 * (5 * ((t * s.1) / 5) + (t * s.1) % 5) := by rw [Nat.div_add_mod]
        _ = 25 * ((t * s.1) / 5) + 5 := by rw [hs]; ring
    have hy_aut25 : (φ y) ^ 25 = 1 := by rw [← φ.map_pow, hy25, φ.map_one]
    have hpow_s : (((φ y) ^ (5 * t)) ^ s.1) w = w := aut_pow_fix ((φ y) ^ (5 * t)) hfix s.1
    rw [← pow_mul, hmul_eq, pow_add, pow_mul, hy_aut25, one_pow, one_mul, ← φ.map_pow] at hpow_s
    exact hy5_no_fix w hw hpow_s
  let Z := Subgroup.zpowers (φ y)
  have hy_aut_ord : orderOf (φ y) = 25 := by rw [orderOf_injective φ hφ, hy]
  have hy_aut25 : (φ y) ^ 25 = 1 := by rw [← φ.map_pow, hy25, φ.map_one]
  have hZ_card : Fintype.card ↥Z = 25 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hy_aut_ord]
  have hzpow_to_nat : ∀ k : ℤ, (φ y) ^ k = (φ y) ^ (k.emod 25).toNat := by
    intro k
    conv_lhs => rw [← Int.mul_ediv_add_emod k 25]
    rw [zpow_add, zpow_mul]
    have h25z : (φ y) ^ (25 : ℤ) = 1 := by exact_mod_cast hy_aut25
    rw [h25z, one_zpow, one_mul]
    have hnn : 0 ≤ k.emod 25 := Int.emod_nonneg k (by norm_num)
    rw [← zpow_natCast (φ y) (k.emod 25).toNat, Int.toNat_of_nonneg hnn]
    rfl
  have hZ_inv : ∀ z : ↥Z, ∀ w ∈ T, (Z.subtype z) w ∈ T := by
    rintro ⟨_, hmem⟩ w hw
    rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨k, rfl⟩
    change ((φ y) ^ k) w ∈ T
    rw [hzpow_to_nat k, ← φ.map_pow]
    exact hH_inv_T (y ^ (k.emod 25).toNat) w hw
  have hZ_free : ∀ z : ↥Z, ∀ w ∈ T, (Z.subtype z) w = w → z = 1 := by
    rintro ⟨_, hmem⟩ w hw hfix
    rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨k, rfl⟩
    change ((φ y) ^ k) w = w at hfix
    rw [hzpow_to_nat k] at hfix
    set m : ℕ := (k.emod 25).toNat
    have hm_lt : m < 25 := by
      have hnn : 0 ≤ k.emod 25 := Int.emod_nonneg k (by norm_num)
      have hlt25 : k.emod 25 < 25 := Int.emod_lt_of_pos k (by norm_num)
      omega
    by_cases hm0 : m = 0
    · apply Subtype.ext
      change (φ y) ^ k = 1
      rw [hzpow_to_nat k, show (k.emod 25).toNat = m from rfl, hm0, pow_zero]
    · exfalso
      by_cases hd5 : 5 ∣ m
      · rcases hd5 with ⟨t, hmt⟩
        rw [hmt] at hfix hm_lt hm0
        exact h5t_no_fix t (by omega) (by omega) w hw hfix
      · have hfix5 : (((φ y) ^ m) ^ 5) w = w := aut_pow_fix ((φ y) ^ m) hfix 5
        have h5m : 5 * m = 25 * (m / 5) + 5 * (m % 5) := by omega
        rw [← pow_mul, mul_comm m 5, h5m, pow_add, pow_mul, hy_aut25, one_pow, one_mul] at hfix5
        exact h5t_no_fix (m % 5) (by omega) (by omega) w hw hfix5
  have hdvd : Fintype.card ↥Z ∣ T.card :=
    card_dvd_of_free_inv_finset_na Z.subtype T hZ_inv hZ_free
  rw [hZ_card, hT_card] at hdvd
  omega

theorem IsMooreGraph.orderOf_aut_ne_275 (hG : IsMooreGraph G 57) (g : G ≃g G) :
    orderOf g ≠ 275 := by
  classical
  intro hg
  let Z := Subgroup.zpowers g
  have hZ_card : Fintype.card ↥Z = 275 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hg]
  let yZ : ↥Z := ⟨g ^ 11, Subgroup.npow_mem_zpowers g 11⟩
  have hyZ : orderOf yZ = 25 := by
    rw [← Subgroup.orderOf_coe, show (yZ : G ≃g G) = g ^ 11 from rfl,
      orderOf_pow' g (by norm_num), hg]
    norm_num
  exact hG.no_group_card_275_with_order25_injective hZ_card hyZ Z.subtype Subtype.val_injective

end Order55And275

/-! ### 7. Universal order-`135` structure theorem (including non-abelian `C_5 × Heis_3` & `C_5 × (C_9 ⋊ C_3)`) -/

section UniversalOrder135Structure

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma orderOf_div_three_eq_three_na {H : Type*} [Group H] {x : H}
    (hx27 : x ^ 27 = 1) (hx1 : x ≠ 1) :
    orderOf (x ^ (orderOf x / 3)) = 3 := by
  have hdvd : orderOf x ∣ 27 := orderOf_dvd_of_pow_eq_one hx27
  have hne1 : orderOf x ≠ 1 := fun h => hx1 (orderOf_eq_one_iff.mp h)
  have hcases : orderOf x = 3 ∨ orderOf x = 9 ∨ orderOf x = 27 := by
    have hdvd3 : orderOf x ∣ 3 ^ 3 := by simpa using hdvd
    rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hdvd3 with ⟨k, hk_le, hxk⟩
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl
    · exact False.elim (hne1 (by simpa using hxk))
    · exact Or.inl (by simpa using hxk)
    · exact Or.inr (Or.inl (by norm_num at hxk; exact hxk))
    · exact Or.inr (Or.inr (by norm_num at hxk; exact hxk))
  rw [orderOf_pow' x (by rcases hcases with h | h | h <;> omega)]
  rcases hcases with h | h | h <;> (rw [h]; norm_num)

/-- **Universal Order-`135` Structure Theorem (`IsMooreGraph G 57`, All `5` Groups of Order `135`)**:
every finite group `H` of cardinality `135` (abelian or non-abelian, specifically constraining the
two remaining open non-abelian candidates `SmallGroup(135, 3) ≅ C_5 × ((C_3 × C_3) ⋊ C_3) ≅
C_5 × Heis_3` and `SmallGroup(135, 4) ≅ C_5 × (C_9 ⋊ C_3)`) injecting into `G ≃g G`:
1. splits as `⟨f⟩ × P` where `P` is the unique normal Sylow `3`-subgroup (`|P| = 27`) and `f` is a
   central element of order `5`,
2. admits a unique `H`-invariant `10`-vertex induced Petersen core `P₀` fixed pointwise by all `27`
   elements of `P` (`fixSet (φ p) = P₀`, `a0 (φ p) = 10` for all `1 ≠ p ∈ P`),
3. acts fixed-point-freely (`fixSet (φ h) = ∅`, `a0 (φ h) = 0`) with Petersen displacement `5`
   on all `108` elements `h ∉ P`, and
4. acts freely on `V \ P₀` (`(Finset.univ \ P₀).card = 24 * 135`). -/
theorem IsMooreGraph.group135_universal_structure (hG : IsMooreGraph G 57)
    {H : Type*} [Group H] [Fintype H] (hH : Fintype.card H = 135)
    (φ : H →* (G ≃g G)) (hφ : Function.Injective φ) :
    ∃ (P : Sylow 3 H) (f : H) (P₀ : Finset V),
      (P : Subgroup H).Normal ∧
      Nat.card ↥(P : Subgroup H) = 27 ∧
      orderOf f = 5 ∧
      (∀ h : H, f * h = h * f) ∧
      P₀.card = 10 ∧
      IsGeodeticallyClosed G P₀ ∧
      (∀ u ∈ P₀, internalDeg G P₀ u = 3) ∧
      (∀ h : H, ∀ u ∈ P₀, (φ h) u ∈ P₀) ∧
      (∀ p : ↥(P : Subgroup H), p ≠ 1 → fixSet (φ p.1) = P₀ ∧ a0 (φ p.1) = 10) ∧
      (∀ h : H, h ∉ (P : Subgroup H) →
        fixSet (φ h) = ∅ ∧ a0 (φ h) = 0 ∧
        (P₀.filter fun u => G.Adj u ((φ h) u)).card = 5) ∧
      (∀ h : H, ∀ w ∈ Finset.univ \ P₀, (φ h) w = w → h = 1) ∧
      (Finset.univ \ P₀).card = 24 * 135 := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨P⟩ : Nonempty (Sylow 3 H) := inferInstance
  obtain ⟨Q⟩ : Nonempty (Sylow 5 H) := inferInstance
  obtain ⟨hP_nat, hP_idx⟩ := sylow_card_of_coprime (p := 3) (k := 3) (m := 5)
    (by norm_num) (by rw [hH]; norm_num) P
  obtain ⟨hQ_nat, hQ_idx⟩ := sylow_card_of_coprime (p := 5) (k := 1) (m := 27)
    (by norm_num) (by rw [hH]; norm_num) Q
  have hn3_eq1 : Nat.card (Sylow 3 H) = 1 := by
    have hd := hP_idx ▸ Sylow.card_dvd_index P
    have hm := card_sylow_modEq_one 3 H
    have hle := Nat.le_of_dvd (by norm_num) hd
    exact fin_dvd_5_mod3 ⟨Nat.card (Sylow 3 H), by omega⟩ hd hm
  have hn5_eq1 : Nat.card (Sylow 5 H) = 1 := by
    have hd := hQ_idx ▸ Sylow.card_dvd_index Q
    have hm := card_sylow_modEq_one 5 H
    have hle := Nat.le_of_dvd (by norm_num) hd
    exact fin_dvd_27_mod5 ⟨Nat.card (Sylow 5 H), by omega⟩ hd hm
  have hP_norm : (P : Subgroup H).Normal := sylow_normal_of_card_eq_one 3 P hn3_eq1
  have hQ_norm : (Q : Subgroup H).Normal := sylow_normal_of_card_eq_one 5 Q hn5_eq1
  have : (P : Subgroup H).Normal := hP_norm
  have : (Q : Subgroup H).Normal := hQ_norm
  have hP_card : Fintype.card ↥(P : Subgroup H) = 27 := by
    rw [← Nat.card_eq_fintype_card]; exact hP_nat
  have hQ_card : Fintype.card ↥(Q : Subgroup H) = 5 := by
    rw [← Nat.card_eq_fintype_card]; exact hQ_nat
  have hP_pow27 : ∀ p : ↥(P : Subgroup H), p.1 ^ 27 = 1 := by
    intro p
    have hp27 : p ^ 27 = 1 := by
      simpa only [hP_card] using (pow_card_eq_one : p ^ Fintype.card ↥(P : Subgroup H) = 1)
    exact congrArg Subtype.val hp27
  have hQ_pow5 : ∀ q : ↥(Q : Subgroup H), q.1 ^ 5 = 1 := by
    intro q
    have hq5 : q ^ 5 = 1 := by
      simpa only [hQ_card] using (pow_card_eq_one : q ^ Fintype.card ↥(Q : Subgroup H) = 1)
    exact congrArg Subtype.val hq5
  have hQP_comm : ∀ (q : ↥(Q : Subgroup H)) (p : ↥(P : Subgroup H)), q.1 * p.1 = p.1 * q.1 := by
    intro q p
    let c : H := q.1 * p.1 * q.1⁻¹ * p.1⁻¹
    have hcP : c ∈ (P : Subgroup H) := by
      have hconj : q.1 * p.1 * q.1⁻¹ ∈ (P : Subgroup H) :=
        Subgroup.Normal.conj_mem hP_norm p.1 p.2 q.1
      exact (P : Subgroup H).mul_mem hconj ((P : Subgroup H).inv_mem p.2)
    have hcQ : c ∈ (Q : Subgroup H) := by
      have hconj : p.1 * q.1⁻¹ * p.1⁻¹ ∈ (Q : Subgroup H) :=
        Subgroup.Normal.conj_mem hQ_norm q.1⁻¹ ((Q : Subgroup H).inv_mem q.2) p.1
      have hceq : c = q.1 * (p.1 * q.1⁻¹ * p.1⁻¹) := by dsimp [c]; group
      rw [hceq]
      exact (Q : Subgroup H).mul_mem q.2 hconj
    have hc27 : c ^ 27 = 1 := hP_pow27 ⟨c, hcP⟩
    have hc5 : c ^ 5 = 1 := hQ_pow5 ⟨c, hcQ⟩
    have hc1 : c = 1 := by
      calc c = c ^ 55 * (c ^ 54)⁻¹ := by
            rw [show (55 : ℕ) = 54 + 1 by norm_num, pow_add, pow_one]; group
        _ = (c ^ 5) ^ 11 * ((c ^ 27) ^ 2)⁻¹ := by rw [← pow_mul, ← pow_mul]
        _ = 1 := by rw [hc5, hc27, one_pow, one_pow, inv_one, mul_one]
    have hmul : q.1 * p.1 * q.1⁻¹ = p.1 := mul_inv_eq_one.mp hc1
    calc q.1 * p.1 = (q.1 * p.1 * q.1⁻¹) * q.1 := by group
      _ = p.1 * q.1 := by rw [hmul]
  obtain ⟨fQ, hfQ_ord⟩ := exists_prime_orderOf_dvd_card 5
    (by rw [hQ_card] : 5 ∣ Fintype.card ↥(Q : Subgroup H))
  let f : H := fQ.1
  have hf_ord : orderOf f = 5 := (Subgroup.orderOf_coe fQ).trans hfQ_ord
  have hf5 : f ^ 5 = 1 := by simpa only [hf_ord] using pow_orderOf_eq_one f
  have hbijQ := prime_subgroup_fin_bijective (Q : Subgroup H) hQ_card fQ.2 hf_ord
  have hbijH : Function.Bijective
      (fun x : Fin 5 × ↥(P : Subgroup H) => f ^ (x.1 : ℕ) * x.2.1) := by
    have hinj : Function.Injective
        (fun x : Fin 5 × ↥(P : Subgroup H) => f ^ (x.1 : ℕ) * x.2.1) := by
      rintro ⟨i₁, p₁⟩ ⟨i₂, p₂⟩ heq
      dsimp only at heq
      let u : H := f ^ (i₁ : ℕ) * (f ^ (i₂ : ℕ))⁻¹
      have hu_eq : u = p₂.1 * p₁.1⁻¹ := by
        have hcomm2 : f ^ (i₂ : ℕ) * p₂.1 = p₂.1 * f ^ (i₂ : ℕ) :=
          (Commute.pow_left (hQP_comm fQ p₂) (i₂ : ℕ)).eq
        dsimp only [u]
        calc f ^ (i₁ : ℕ) * (f ^ (i₂ : ℕ))⁻¹
            = (f ^ (i₁ : ℕ) * p₁.1) * p₁.1⁻¹ * (f ^ (i₂ : ℕ))⁻¹ := by group
          _ = (f ^ (i₂ : ℕ) * p₂.1) * p₁.1⁻¹ * (f ^ (i₂ : ℕ))⁻¹ := by rw [heq]
          _ = (p₂.1 * f ^ (i₂ : ℕ)) * p₁.1⁻¹ * (f ^ (i₂ : ℕ))⁻¹ := by rw [hcomm2]
          _ = p₂.1 * (f ^ (i₂ : ℕ) * p₁.1⁻¹ * (f ^ (i₂ : ℕ))⁻¹) := by group
          _ = p₂.1 * p₁.1⁻¹ := by
            have hc1 : f ^ (i₂ : ℕ) * p₁.1⁻¹ = p₁.1⁻¹ * f ^ (i₂ : ℕ) :=
              (Commute.pow_left (hQP_comm fQ p₁⁻¹) (i₂ : ℕ)).eq
            rw [hc1]; group
      have hu5 : u ^ 5 = 1 := by
        have huQ : u ∈ (Q : Subgroup H) := (Q : Subgroup H).mul_mem
          ((Q : Subgroup H).pow_mem fQ.2 _)
          ((Q : Subgroup H).inv_mem ((Q : Subgroup H).pow_mem fQ.2 _))
        exact hQ_pow5 ⟨u, huQ⟩
      have hu27 : u ^ 27 = 1 := by
        rw [hu_eq]
        exact hP_pow27 (p₂ * p₁⁻¹)
      have hu1 : u = 1 := by
        calc u = u ^ 55 * (u ^ 54)⁻¹ := by
              rw [show (55 : ℕ) = 54 + 1 by norm_num, pow_add, pow_one]; group
          _ = (u ^ 5) ^ 11 * ((u ^ 27) ^ 2)⁻¹ := by rw [← pow_mul, ← pow_mul]
          _ = 1 := by rw [hu5, hu27, one_pow, one_pow, inv_one, mul_one]
      have hfi : f ^ (i₁ : ℕ) = f ^ (i₂ : ℕ) := mul_inv_eq_one.mp hu1
      have hi : i₁ = i₂ := hbijQ.1 (Subtype.ext hfi)
      subst hi
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel heq))
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by
      rw [Fintype.card_prod, Fintype.card_fin, hP_card, hH]⟩
  have hf_central : ∀ h : H, f * h = h * f := by
    intro h
    obtain ⟨⟨i, p⟩, rfl⟩ := hbijH.2 h
    dsimp only
    have hfp : f * p.1 = p.1 * f := hQP_comm fQ p
    have hfi : f * f ^ (i : ℕ) = f ^ (i : ℕ) * f := by rw [← pow_succ', ← pow_succ]
    calc f * (f ^ (i : ℕ) * p.1) = (f * f ^ (i : ℕ)) * p.1 := by group
      _ = (f ^ (i : ℕ) * f) * p.1 := by rw [hfi]
      _ = f ^ (i : ℕ) * (f * p.1) := by group
      _ = f ^ (i : ℕ) * (p.1 * f) := by rw [hfp]
      _ = (f ^ (i : ℕ) * p.1) * f := by group
  have hpP : IsPGroup 3 ↥(P : Subgroup H) := P.isPGroup'
  have : Nontrivial ↥(P : Subgroup H) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [hP_card]; norm_num)
  have hZ_nontriv : Nontrivial ↥(Subgroup.center ↥(P : Subgroup H)) := hpP.center_nontrivial
  obtain ⟨zC, hzC_ne1⟩ := exists_ne (1 : ↥(Subgroup.center ↥(P : Subgroup H)))
  have hzP_ne1 : zC.1.1 ≠ 1 := fun h => hzC_ne1 (Subtype.ext (Subtype.ext h))
  let zP : ↥(P : Subgroup H) := zC.1 ^ (orderOf zC.1.1 / 3)
  have hz_ord : orderOf zP.1 = 3 :=
    orderOf_div_three_eq_three_na (hP_pow27 zC.1) hzP_ne1
  have hz_comm_P : ∀ p : ↥(P : Subgroup H), zP.1 * p.1 = p.1 * zP.1 := by
    intro p
    have hcP : zC.1 * p = p * zC.1 := (Subgroup.mem_center_iff.mp zC.2 p).symm
    have hc_pow : zP * p = p * zP := (Commute.pow_left hcP _).eq
    exact congrArg Subtype.val hc_pow
  have hz_central : ∀ h : H, zP.1 * h = h * zP.1 := by
    intro h
    obtain ⟨⟨i, p⟩, rfl⟩ := hbijH.2 h
    dsimp only
    have hzf : zP.1 * f ^ (i : ℕ) = f ^ (i : ℕ) * zP.1 :=
      (Commute.pow_right (Commute.symm (hf_central zP.1)) (i : ℕ)).eq
    have hzp : zP.1 * p.1 = p.1 * zP.1 := hz_comm_P p
    calc zP.1 * (f ^ (i : ℕ) * p.1) = (zP.1 * f ^ (i : ℕ)) * p.1 := by group
      _ = (f ^ (i : ℕ) * zP.1) * p.1 := by rw [hzf]
      _ = f ^ (i : ℕ) * (zP.1 * p.1) := by group
      _ = f ^ (i : ℕ) * (p.1 * zP.1) := by rw [hzp]
      _ = (f ^ (i : ℕ) * p.1) * zP.1 := by group
  have hz_aut_ord : orderOf (φ zP.1) = 3 := by rw [orderOf_injective φ hφ, hz_ord]
  let P₀ : Finset V := fixSet (φ zP.1)
  obtain ⟨hP₀_card, hP₀_reg⟩ := hG.order3_fixSet_petersen hz_aut_ord
  have hP₀_closed : IsGeodeticallyClosed G P₀ := hG.fixSet_geodeticallyClosed (φ zP.1)
  have hH_inv_P₀ : ∀ h : H, ∀ u ∈ P₀, (φ h) u ∈ P₀ := fun h =>
    fixSet_inv_of_comm (by rw [← φ.map_mul, ← φ.map_mul, hz_central h])
  let ψP : ↥(P : Subgroup H) →* (G ≃g G) := φ.comp (P : Subgroup H).subtype
  let K₀ : Finset V := P₀.filter fun u => ∀ g : ↥(P : Subgroup H), (ψP g) u = u
  have hK₀_mod : P₀.card ≡ K₀.card [MOD 3] :=
    pgroup_card_modEq_subFix_na hpP ψP P₀ (fun g u hu => hH_inv_P₀ g.1 u hu)
  have hK₀_sub : K₀ ⊆ P₀ := Finset.filter_subset _ P₀
  have hK₀_le10 : K₀.card ≤ 10 := hP₀_card ▸ Finset.card_le_card hK₀_sub
  have hK₀_closed : IsGeodeticallyClosed G K₀ := by
    intro u v w hu hv huv huw hvw
    have hu' := Finset.mem_filter.mp hu
    have hv' := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨hP₀_closed hu'.1 hv'.1 huv huw hvw, fun g => ?_⟩
    have hug : u ∈ fixSet (ψP g) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'.2 g⟩
    have hvg : v ∈ fixSet (ψP g) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'.2 g⟩
    exact (Finset.mem_filter.mp (hG.fixSet_geodeticallyClosed (ψP g) hug hvg huv huw hvw)).2
  have hK₀_1_or_10 : K₀.card = 1 ∨ K₀.card = 10 := by
    have hmod3 : K₀.card % 3 = 1 := by
      have hm' : P₀.card % 3 = K₀.card % 3 := hK₀_mod
      rw [hP₀_card] at hm'; exact hm'.symm
    rcases hG.geodetic_closed_classification hK₀_closed (lt_of_le_of_lt hK₀_le10 (by norm_num)) with
      hle2 | ⟨c, hcK, hcard_star, hstar⟩ | ⟨r, hr237, hcard_moore, _⟩
    · left; omega
    · by_cases hK1 : K₀.card = 1
      · exact Or.inl hK1
      exfalso
      have hdeg_le3 : internalDeg G K₀ c ≤ 3 := by
        calc internalDeg G K₀ c
            ≤ internalDeg G P₀ c := Finset.card_le_card (Finset.filter_subset_filter _ hK₀_sub)
          _ = 3 := hP₀_reg c (hK₀_sub hcK)
      have hcard_le4 : K₀.card ≤ 4 := by rw [hcard_star]; exact Nat.add_le_add_left hdeg_le3 1
      have hK4 : K₀.card = 4 := by generalize K₀.card = kc at hmod3 hcard_le4 hK1 ⊢; omega
      obtain ⟨ℓ, hℓ_er⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hcK]; omega : 0 < (K₀.erase c).card)
      have hℓK : ℓ ∈ K₀ := Finset.mem_of_mem_erase hℓ_er
      have hℓc : ℓ ≠ c := Finset.ne_of_mem_erase hℓ_er
      obtain ⟨hcℓ, hdegℓ1⟩ := hstar ℓ hℓK hℓc
      let W : Finset V := (P₀.filter fun w => G.Adj ℓ w).erase c
      have hc_in_Nℓ : c ∈ P₀.filter (fun w => G.Adj ℓ w) :=
        Finset.mem_filter.mpr ⟨hK₀_sub hcK, G.adj_symm hcℓ⟩
      have hW_card : W.card = 2 := by
        rw [Finset.card_erase_of_mem hc_in_Nℓ,
          show (P₀.filter fun w => G.Adj ℓ w).card = internalDeg G P₀ ℓ from rfl,
          hP₀_reg ℓ (hK₀_sub hℓK)]
      have hW_inv : ∀ g : ↥(P : Subgroup H), ∀ w ∈ W, (ψP g) w ∈ W := by
        intro g w hw
        rw [Finset.mem_erase, Finset.mem_filter] at hw ⊢
        have hc_fix : (ψP g) c = c := (Finset.mem_filter.mp hcK).2 g
        have hℓ_fix : (ψP g) ℓ = ℓ := (Finset.mem_filter.mp hℓK).2 g
        refine ⟨fun hgw => hw.1 ((ψP g).injective (hgw.trans hc_fix.symm)),
          hH_inv_P₀ g.1 w hw.2.1, ?_⟩
        have hadj := (ψP g).map_rel_iff.mpr hw.2.2
        rwa [hℓ_fix] at hadj
      have hW_mod := pgroup_card_modEq_subFix_na hpP ψP W hW_inv
      rw [Nat.ModEq, hW_card] at hW_mod
      have hW_le2 : (W.filter fun x => ∀ g : ↥(P : Subgroup H), (ψP g) x = x).card ≤ 2 :=
        hW_card ▸ Finset.card_le_card (Finset.filter_subset _ W)
      obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp
        (by omega : 0 < (W.filter fun x => ∀ g : ↥(P : Subgroup H), (ψP g) x = x).card)
      rw [Finset.mem_filter] at hw₀
      have hw₀W := Finset.mem_erase.mp hw₀.1
      have hw₀P := Finset.mem_filter.mp hw₀W.2
      have hw₀K : w₀ ∈ K₀ := Finset.mem_filter.mpr ⟨hw₀P.1, hw₀.2⟩
      have hpair : ({c, w₀} : Finset V) ⊆ K₀.filter (fun w => G.Adj ℓ w) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hcK, G.adj_symm hcℓ⟩
        · exact Finset.mem_filter.mpr ⟨hw₀K, hw₀P.2⟩
      have h2le : 2 ≤ internalDeg G K₀ ℓ := by
        calc 2 = ({c, w₀} : Finset V).card := (Finset.card_pair hw₀W.1.symm).symm
          _ ≤ (K₀.filter fun w => G.Adj ℓ w).card := Finset.card_le_card hpair
      omega
    · right; rcases hr237 with rfl | rfl | rfl <;> omega
  have hf_aut_ord : orderOf (φ f) = 5 := by rw [orderOf_injective φ hφ, hf_ord]
  have hP_inv_F5 : ∀ g : ↥(P : Subgroup H), ∀ x ∈ fixSet (φ f), (ψP g) x ∈ fixSet (φ f) :=
    fun g => fixSet_inv_of_comm (by dsimp [ψP]; rw [← φ.map_mul, ← φ.map_mul, hf_central g.1])
  have hK₀_eq10 : K₀.card = 10 := by
    rcases hK₀_1_or_10 with h1 | h10
    · exfalso
      obtain ⟨v₀, hv₀_sing⟩ := Finset.card_eq_one.mp h1
      have hv₀K : v₀ ∈ K₀ := by rw [hv₀_sing]; simp
      have hfv₀_in_K₀ : (φ f) v₀ ∈ K₀ := by
        refine Finset.mem_filter.mpr ⟨hH_inv_P₀ f v₀ (hK₀_sub hv₀K), fun g => ?_⟩
        have hgv₀ : (ψP g) v₀ = v₀ := (Finset.mem_filter.mp hv₀K).2 g
        calc (ψP g) ((φ f) v₀)
            = (φ (g.1 * f)) v₀ := by dsimp [ψP]; rw [φ.map_mul]; rfl
          _ = (φ (f * g.1)) v₀ := by rw [← hf_central g.1]
          _ = (φ f) ((ψP g) v₀) := by dsimp [ψP]; rw [φ.map_mul]; rfl
          _ = (φ f) v₀ := by rw [hgv₀]
      rw [hv₀_sing, Finset.mem_singleton] at hfv₀_in_K₀
      have hv₀_F5 : v₀ ∈ fixSet (φ f) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfv₀_in_K₀⟩
      have hF5_pos : 0 < (fixSet (φ f)).card := Finset.card_pos.mpr ⟨v₀, hv₀_F5⟩
      have hF5_mod := pgroup_card_modEq_subFix_na hpP ψP (fixSet (φ f)) hP_inv_F5
      have hsub_K₀ :
          ((fixSet (φ f)).filter fun x => ∀ g : ↥(P : Subgroup H), (ψP g) x = x) ⊆ K₀ := by
        intro x hx
        have hx' := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'.2 zP⟩, hx'.2⟩
      have hfix_le1 :
          ((fixSet (φ f)).filter fun x => ∀ g : ↥(P : Subgroup H), (ψP g) x = x).card ≤ 1 :=
        h1 ▸ Finset.card_le_card hsub_K₀
      rcases hG.order5_fixSet_card hf_aut_ord with h0 | ⟨h5, _⟩ | h50
      · omega
      · rw [Nat.ModEq, h5] at hF5_mod; omega
      · rw [Nat.ModEq, h50] at hF5_mod; omega
    · exact h10
  have hK₀_eq_P₀ : K₀ = P₀ :=
    Finset.eq_of_subset_of_card_le hK₀_sub (by rw [hK₀_eq10, hP₀_card])
  have hP_fixes_P₀ : ∀ g : ↥(P : Subgroup H), ∀ u ∈ P₀, (φ g.1) u = u := by
    intro g u hu
    rw [← hK₀_eq_P₀] at hu
    exact (Finset.mem_filter.mp hu).2 g
  have hP_fixSet : ∀ g : ↥(P : Subgroup H), g ≠ 1 → fixSet (φ g.1) = P₀ ∧ a0 (φ g.1) = 10 := by
    intro g hg1
    have hgH1 : g.1 ≠ 1 := fun h => hg1 (Subtype.ext h)
    have hz_ord3 : orderOf (g.1 ^ (orderOf g.1 / 3)) = 3 :=
      orderOf_div_three_eq_three_na (hP_pow27 g) hgH1
    have hz_aut3 : orderOf (φ (g.1 ^ (orderOf g.1 / 3))) = 3 := by
      rw [orderOf_injective φ hφ, hz_ord3]
    have hz_card10 : (fixSet (φ (g.1 ^ (orderOf g.1 / 3)))).card = 10 :=
      (hG.order3_fixSet_petersen hz_aut3).1
    have hsub1 : P₀ ⊆ fixSet (φ g.1) := fun u hu =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_fixes_P₀ g u hu⟩
    have hsub2 : fixSet (φ g.1) ⊆ fixSet (φ (g.1 ^ (orderOf g.1 / 3))) := fun u hu =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [φ.map_pow]; exact aut_pow_fix (φ g.1) (Finset.mem_filter.mp hu).2 _⟩
    have hEq : fixSet (φ g.1) = P₀ := by
      symm
      apply Finset.eq_of_subset_of_card_le hsub1
      calc (fixSet (φ g.1)).card
          ≤ (fixSet (φ (g.1 ^ (orderOf g.1 / 3)))).card := Finset.card_le_card hsub2
        _ = 10 := hz_card10
        _ = P₀.card := hP₀_card.symm
    exact ⟨hEq, by dsimp [a0]; rw [hEq, hP₀_card]⟩
  have hF5_empty : fixSet (φ f) = ∅ := by
    rcases hG.order5_fixSet_card hf_aut_ord with h0 | ⟨h5, hreg5⟩ | h50
    · exact Finset.card_eq_zero.mp h0
    · exfalso
      let T := fixSet (φ f) \ P₀
      have hT_inv : ∀ g : ↥(P : Subgroup H), ∀ x ∈ T, (ψP g) x ∈ T := by
        intro g x hx
        rw [Finset.mem_sdiff] at hx ⊢
        refine ⟨hP_inv_F5 g x hx.1, fun hgxP => hx.2 ?_⟩
        have hginv := hH_inv_P₀ (g⁻¹).1 ((ψP g) x) hgxP
        change (ψP g⁻¹) ((ψP g) x) ∈ P₀ at hginv
        rwa [← RelIso.mul_apply, ← ψP.map_mul, inv_mul_cancel, ψP.map_one, RelIso.one_apply]
          at hginv
      have hT_free : ∀ g : ↥(P : Subgroup H), ∀ x ∈ T, (ψP g) x = x → g = 1 := by
        intro g x hx hfix
        by_contra hg1
        have hxF : x ∈ fixSet (φ g.1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩
        rw [(hP_fixSet g hg1).1] at hxF
        exact (Finset.mem_sdiff.mp hx).2 hxF
      have hdvd27 : 27 ∣ T.card := by
        rw [← hP_card]; exact card_dvd_of_free_inv_finset_na ψP T hT_inv hT_free
      have hT_le5 : T.card ≤ 5 := h5 ▸ Finset.card_le_card Finset.sdiff_subset
      have hT0 : T.card = 0 := by omega
      have hF5_sub_P₀ : fixSet (φ f) ⊆ P₀ :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hT0)
      obtain ⟨u₀, hu₀F5⟩ := Finset.card_pos.mp (by omega : 0 < (fixSet (φ f)).card)
      let N_P := P₀.filter fun w => G.Adj u₀ w
      let N_5 := (fixSet (φ f)).filter fun w => G.Adj u₀ w
      have hN_sub : N_5 ⊆ N_P := Finset.filter_subset_filter _ hF5_sub_P₀
      have hD_card : (N_P \ N_5).card = 1 := by
        rw [Finset.card_sdiff_of_subset hN_sub]
        have h3 : N_P.card = 3 := hP₀_reg u₀ (hF5_sub_P₀ hu₀F5)
        have h2 : N_5.card = 2 := hreg5 u₀ hu₀F5
        omega
      obtain ⟨w₀, hw₀_sing⟩ := Finset.card_eq_one.mp hD_card
      have hw₀_mem : w₀ ∈ N_P \ N_5 := by rw [hw₀_sing]; simp
      rw [Finset.mem_sdiff] at hw₀_mem
      have hfw₀_mem : (φ f) w₀ ∈ N_P \ N_5 := by
        rw [Finset.mem_sdiff]
        have hu₀_fix : (φ f) u₀ = u₀ := (Finset.mem_filter.mp hu₀F5).2
        have hw₀_NP := Finset.mem_filter.mp hw₀_mem.1
        have hadj_fw₀ : G.Adj u₀ ((φ f) w₀) := by
          have := (φ f).map_rel_iff.mpr hw₀_NP.2
          rwa [hu₀_fix] at this
        refine ⟨Finset.mem_filter.mpr ⟨hH_inv_P₀ f w₀ hw₀_NP.1, hadj_fw₀⟩, fun hmem5 => ?_⟩
        have hfx : (φ f) ((φ f) w₀) = (φ f) w₀ :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hmem5).1).2
        have hw₀_fix : (φ f) w₀ = w₀ := (φ f).injective hfx
        exact hw₀_mem.2
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₀_fix⟩, hw₀_NP.2⟩)
      rw [hw₀_sing, Finset.mem_singleton] at hfw₀_mem
      have hw₀_NP := Finset.mem_filter.mp hw₀_mem.1
      exact hw₀_mem.2
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfw₀_mem⟩, hw₀_NP.2⟩)
    · exfalso
      let T := fixSet (φ f) \ P₀
      have hT_inv : ∀ g : ↥(P : Subgroup H), ∀ x ∈ T, (ψP g) x ∈ T := by
        intro g x hx
        rw [Finset.mem_sdiff] at hx ⊢
        refine ⟨hP_inv_F5 g x hx.1, fun hgxP => hx.2 ?_⟩
        have hginv := hH_inv_P₀ (g⁻¹).1 ((ψP g) x) hgxP
        change (ψP g⁻¹) ((ψP g) x) ∈ P₀ at hginv
        rwa [← RelIso.mul_apply, ← ψP.map_mul, inv_mul_cancel, ψP.map_one, RelIso.one_apply]
          at hginv
      have hT_free : ∀ g : ↥(P : Subgroup H), ∀ x ∈ T, (ψP g) x = x → g = 1 := by
        intro g x hx hfix
        by_contra hg1
        have hxF : x ∈ fixSet (φ g.1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩
        rw [(hP_fixSet g hg1).1] at hxF
        exact (Finset.mem_sdiff.mp hx).2 hxF
      have hdvd27 : 27 ∣ T.card := by
        rw [← hP_card]; exact card_dvd_of_free_inv_finset_na ψP T hT_inv hT_free
      have hT_ge40 : 40 ≤ T.card := by
        rw [Finset.card_sdiff, h50]
        have hinter : (P₀ ∩ fixSet (φ f)).card ≤ 10 :=
          hP₀_card ▸ Finset.card_le_card Finset.inter_subset_left
        omega
      have hT_le50 : T.card ≤ 50 := h50 ▸ Finset.card_le_card Finset.sdiff_subset
      omega
  have hnonP : ∀ h : H, h ∉ (P : Subgroup H) →
      fixSet (φ h) = ∅ ∧ a0 (φ h) = 0 ∧
      (P₀.filter fun u => G.Adj u ((φ h) u)).card = 5 := by
    intro h hhP
    obtain ⟨⟨i, g⟩, rfl⟩ := hbijH.2 h
    dsimp only at hhP ⊢
    have hi0 : i ≠ 0 := by
      intro h0; subst h0; simp only [Fin.val_zero, pow_zero, one_mul] at hhP
      exact hhP g.2
    have hcop_27i : Nat.Coprime (27 * (i : ℕ)) 5 := by
      fin_cases i
      · exact False.elim (hi0 rfl)
      · decide
      · decide
      · decide
      · decide
    have ha0_f27i : a0 (φ (f ^ (27 * (i : ℕ)))) = 0 := by
      rw [φ.map_pow]
      have h1 := (hG.a0_a1_pow_coprime (φ f) (by norm_num : 0 < 5)
        (by rw [← φ.map_pow, hf5, φ.map_one]) hcop_27i).1
      rw [h1]; dsimp [a0]; rw [hF5_empty, Finset.card_empty]
    have hpow_eq : (f ^ (i : ℕ) * g.1) ^ 27 = f ^ (27 * (i : ℕ)) := by
      have hcomm_fg : Commute (f ^ (i : ℕ)) g.1 := Commute.pow_left (hf_central g.1) (i : ℕ)
      rw [hcomm_fg.mul_pow 27, hP_pow27 g, mul_one, ← pow_mul, mul_comm]
    have hfix_empty : fixSet (φ (f ^ (i : ℕ) * g.1)) = ∅ := by
      rw [← Finset.card_eq_zero]
      have hsub : fixSet (φ (f ^ (i : ℕ) * g.1)) ⊆ fixSet (φ (f ^ (27 * (i : ℕ)))) := by
        intro x hx
        have hpow27 : ((φ (f ^ (i : ℕ) * g.1)) ^ 27) x = x :=
          aut_pow_fix _ (Finset.mem_filter.mp hx).2 27
        rw [← φ.map_pow, hpow_eq] at hpow27
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpow27⟩
      have hle := Finset.card_le_card hsub
      change (fixSet (φ (f ^ (i : ℕ) * g.1))).card ≤ a0 (φ (f ^ (27 * (i : ℕ)))) at hle
      rw [ha0_f27i] at hle; omega
    have ha0_zero : a0 (φ (f ^ (i : ℕ) * g.1)) = 0 := by
      dsimp [a0]; rw [hfix_empty, Finset.card_empty]
    have hdisp_P₀ :
        (P₀.filter fun u => G.Adj u ((φ (f ^ (i : ℕ) * g.1)) u)).card = 5 := by
      have hsame : P₀.filter (fun u => G.Adj u ((φ (f ^ (i : ℕ) * g.1)) u)) =
          P₀.filter (fun u => G.Adj u ((φ (f ^ (i : ℕ))) u)) := by
        refine Finset.filter_congr fun u hu => ?_
        rw [φ.map_mul, RelIso.mul_apply, hP_fixes_P₀ g u hu]
      rw [hsame]
      have hσ5 : (φ (f ^ (i : ℕ))) ^ 5 = 1 := by
        rw [← φ.map_pow, ← pow_mul, mul_comm, pow_mul, hf5, one_pow, φ.map_one]
      have hσ_nofix : ∀ u ∈ P₀, (φ (f ^ (i : ℕ))) u ≠ u := by
        intro u _ hfix_u
        have hpow27 : ((φ (f ^ (i : ℕ))) ^ 27) u = u := aut_pow_fix _ hfix_u 27
        rw [← φ.map_pow, ← pow_mul, mul_comm] at hpow27
        have hmem : u ∈ fixSet (φ (f ^ (27 * (i : ℕ)))) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpow27⟩
        have hpos : 0 < a0 (φ (f ^ (27 * (i : ℕ)))) := Finset.card_pos.mpr ⟨u, hmem⟩
        omega
      exact hG.petersen_order5_disp_card_eq_five hP₀_card hP₀_reg hσ5
        (fun u hu => hH_inv_P₀ (f ^ (i : ℕ)) u hu) hσ_nofix
    exact ⟨hfix_empty, ha0_zero, hdisp_P₀⟩
  have hfree_outside : ∀ h : H, ∀ w ∈ Finset.univ \ P₀, (φ h) w = w → h = 1 := by
    intro h w hw hfix
    have hwF : w ∈ fixSet (φ h) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩
    by_cases hhP : h ∈ (P : Subgroup H)
    · by_contra hh1
      have hp_ne1 : (⟨h, hhP⟩ : ↥(P : Subgroup H)) ≠ 1 := fun heq =>
        hh1 (congrArg Subtype.val heq)
      rw [(hP_fixSet ⟨h, hhP⟩ hp_ne1).1] at hwF
      exact (Finset.mem_sdiff.mp hw).2 hwF
    · rw [(hnonP h hhP).1] at hwF
      exact False.elim (Finset.notMem_empty w hwF)
  have houtside_card : (Finset.univ \ P₀).card = 24 * 135 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ P₀), Finset.card_univ,
      hG.card_vertices_57, hP₀_card]
  exact ⟨P, f, P₀, hP_norm, hP_nat, hf_ord, hf_central, hP₀_card, hP₀_closed, hP₀_reg,
    hH_inv_P₀, hP_fixSet, hnonP, hfree_outside, houtside_card⟩

end UniversalOrder135Structure

end TruthMines.Results.MooreGraphDegree57

