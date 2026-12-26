module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import TruthMines.Results.MooreGraphDegree57.GeodeticSubgraphs

/-!
# Exclusion of All Abelian Automorphism Subgroups of Order 135 (`C_{135}`, `C_{45} × C_3`, `C_{15} × C_3^2`)

Proves unconditionally from the diameter-2 degree-57 Moore graph axioms (`IsMooreGraph G 57`)
that **no commutative group of order `135 = 3^3 · 5`** embeds into the automorphism group
`G ≃g G` (`IsMooreGraph.no_commGroup_card_135_injective`), and in particular **no automorphism
of order `135` exists** (`IsMooreGraph.orderOf_aut_ne_135`).

Out of the `5` isomorphism types of groups of maximal odd candidate order `135` in the
Mačaj–Širáň (2010) / Ishida (2026) classification
(<https://yawara.github.io/moore57/orders/135.html>), this eliminates all three abelian candidates:
- `SmallGroup(135, 1) ≅ C_{135}`,
- `SmallGroup(135, 2) ≅ C_{45} × C_3`,
- `SmallGroup(135, 5) ≅ C_{15} × C_3 × C_3`.

The two non-abelian groups of order `135` — `SmallGroup(135, 3) ≅ C_5 × ((C_3 × C_3) ⋊ C_3) ≅
C_5 × Heis_3` (exponent-`3` Sylow `3`-subgroup) and `SmallGroup(135, 4) ≅ C_5 × (C_9 ⋊ C_3)`
(exponent-`9` Sylow `3`-subgroup) — remain open (their forced structural geometry is established in
`NonabelianAutomorphisms.lean` via `IsMooreGraph.group135_universal_structure`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MooreGraphDegree57

open scoped BigOperators
open SimpleGraph

/-! ### 1. Invariant finset actions: 3-group fixed-point congruence and free-action divisibility -/

section InvariantFinsetActions

@[ext]
private structure GroupInvElem {V H : Type*} [Group H] {G : SimpleGraph V}
    (ψ : H →* (G ≃g G)) (T : Finset V)
    (_hinv : ∀ (h : H), ∀ x ∈ T, (ψ h) x ∈ T) where
  val : V
  mem : val ∈ T

private instance {V H : Type*} [Fintype V] [DecidableEq V] [Group H] {G : SimpleGraph V}
    (ψ : H →* (G ≃g G)) (T : Finset V)
    (hinv : ∀ (h : H), ∀ x ∈ T, (ψ h) x ∈ T) :
    Fintype (GroupInvElem ψ T hinv) :=
  Fintype.ofEquiv {x : V // x ∈ T}
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private instance {V H : Type*} [DecidableEq V] [Group H] {G : SimpleGraph V}
    (ψ : H →* (G ≃g G)) (T : Finset V)
    (hinv : ∀ (h : H), ∀ x ∈ T, (ψ h) x ∈ T) :
    DecidableEq (GroupInvElem ψ T hinv) :=
  fun a b => decidable_of_iff (a.val = b.val) GroupInvElem.ext_iff.symm

private instance {V H : Type*} [Group H] {G : SimpleGraph V}
    (ψ : H →* (G ≃g G)) (T : Finset V)
    (hinv : ∀ (h : H), ∀ x ∈ T, (ψ h) x ∈ T) :
    MulAction H (GroupInvElem ψ T hinv) where
  smul h x := ⟨(ψ h) x.val, hinv h x.val x.mem⟩
  one_smul x := by
    ext
    change (ψ 1) x.val = x.val
    rw [ψ.map_one]
    rfl
  mul_smul h₁ h₂ x := by
    ext
    change (ψ (h₁ * h₂)) x.val = (ψ h₁) ((ψ h₂) x.val)
    rw [ψ.map_mul]
    rfl

private lemma card_groupInvElem {V H : Type*} [Fintype V] [DecidableEq V] [Group H]
    {G : SimpleGraph V} (ψ : H →* (G ≃g G)) (T : Finset V)
    (hinv : ∀ (h : H), ∀ x ∈ T, (ψ h) x ∈ T) :
    Fintype.card (GroupInvElem ψ T hinv) = T.card := by
  have heq : Fintype.card (GroupInvElem ψ T hinv) = Fintype.card {x : V // x ∈ T} :=
    Fintype.card_congr
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [heq, Fintype.card_coe]

private lemma pgroup_card_modEq_subFix {V H : Type*} [Fintype V] [DecidableEq V]
    [Group H] [Fintype H] {G : SimpleGraph V} {p : ℕ} [Fact p.Prime]
    (hpH : IsPGroup p H) (ψ : H →* (G ≃g G)) (T : Finset V)
    (hinv : ∀ (h : H), ∀ x ∈ T, (ψ h) x ∈ T) :
    T.card ≡ (T.filter fun x => ∀ h : H, (ψ h) x = x).card [MOD p] := by
  classical
  have hmod := hpH.card_modEq_card_fixedPoints (GroupInvElem ψ T hinv)
  rw [Nat.card_eq_fintype_card, card_groupInvElem, Nat.card_eq_fintype_card] at hmod
  have hfix_eq : Fintype.card (MulAction.fixedPoints H (GroupInvElem ψ T hinv)) =
      (T.filter fun x => ∀ h : H, (ψ h) x = x).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x => ⟨x.1.val, Finset.mem_filter.mpr ⟨x.1.mem, fun h =>
          congrArg GroupInvElem.val (x.2 h)⟩⟩
        invFun := fun y => ⟨⟨y.1, (Finset.mem_filter.mp y.2).1⟩, fun h =>
          GroupInvElem.ext ((Finset.mem_filter.mp y.2).2 h)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rwa [hfix_eq] at hmod

private lemma card_dvd_of_free_inv_finset {V H : Type*} [Fintype V] [DecidableEq V]
    [Group H] [Fintype H] {G : SimpleGraph V}
    (ψ : H →* (G ≃g G)) (T : Finset V)
    (hinv : ∀ (h : H), ∀ x ∈ T, (ψ h) x ∈ T)
    (hfree : ∀ (h : H), ∀ x ∈ T, (ψ h) x = x → h = 1) :
    Fintype.card H ∣ T.card := by
  classical
  let X := GroupInvElem ψ T hinv
  let rel := MulAction.orbitRel H X
  have hcardX : T.card = Fintype.card X := (card_groupInvElem ψ T hinv).symm
  rw [hcardX]
  have hpart : Fintype.card X =
      ∑ o : Quotient rel, Fintype.card {x : X // Quotient.mk'' x = o} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv (@Quotient.mk'' X rel)).symm
  rw [hpart]
  refine Finset.dvd_sum fun o _ => ?_
  refine Quotient.inductionOn' o fun x₀ => ?_
  have hbij : Function.Bijective (fun h : H =>
      (⟨h • x₀, @Quotient.sound X rel (h • x₀) x₀ ⟨h, rfl⟩⟩ :
        {x : X // @Quotient.mk'' X rel x = @Quotient.mk'' X rel x₀})) := by
    refine ⟨?_, ?_⟩
    · intro h₁ h₂ heq
      have hsmul : h₁ • x₀ = h₂ • x₀ := congrArg Subtype.val heq
      have hfix : (h₂⁻¹ * h₁) • x₀ = x₀ := by
        rw [mul_smul, hsmul, inv_smul_smul]
      have h1 : h₂⁻¹ * h₁ = 1 := hfree (h₂⁻¹ * h₁) x₀.val x₀.mem (congrArg GroupInvElem.val hfix)
      exact (inv_mul_eq_one.mp h1).symm
    · rintro ⟨x, hx⟩
      rcases Quotient.exact' hx with ⟨h, rfl⟩
      exact ⟨h, rfl⟩
  rw [← Fintype.card_of_bijective hbij]

end InvariantFinsetActions

/-! ### 2. Direct-product torsion decomposition of any commutative group of order 135 -/

section Torsion135

/-- The `27`-torsion subgroup `{a ∈ A | a^27 = 1}` of a commutative group `A`. -/
def torsion27 (A : Type*) [CommGroup A] : Subgroup A where
  carrier := {a : A | a ^ 27 = 1}
  one_mem' := one_pow 27
  mul_mem' {a b} ha hb := by
    change (a * b) ^ 27 = 1
    rw [mul_pow, ha, hb, one_mul]
  inv_mem' {a} ha := by
    change a⁻¹ ^ 27 = 1
    rw [inv_pow, ha, inv_one]

instance {A : Type*} [CommGroup A] [DecidableEq A] : DecidablePred (· ∈ torsion27 A) :=
  fun a => inferInstanceAs (Decidable (a ^ 27 = 1))

/-- The `5`-torsion subgroup `{a ∈ A | a^5 = 1}` of a commutative group `A`. -/
private def torsion5 (A : Type*) [CommGroup A] : Subgroup A where
  carrier := {a : A | a ^ 5 = 1}
  one_mem' := one_pow 5
  mul_mem' {a b} ha hb := by
    change (a * b) ^ 5 = 1
    rw [mul_pow, ha, hb, one_mul]
  inv_mem' {a} ha := by
    change a⁻¹ ^ 5 = 1
    rw [inv_pow, ha, inv_one]

private instance {A : Type*} [CommGroup A] [DecidableEq A] : DecidablePred (· ∈ torsion5 A) :=
  fun a => inferInstanceAs (Decidable (a ^ 5 = 1))

private lemma commGroup135_decomposition {A : Type*} [CommGroup A] [Fintype A] [DecidableEq A]
    (hA : Fintype.card A = 135) :
    ∃ f : A, orderOf f = 5 ∧ Fintype.card (torsion27 A) = 27 ∧
      Function.Bijective (fun p : Fin 5 × torsion27 A => f ^ (p.1 : ℕ) * p.2.1) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨f, hf⟩ := exists_prime_orderOf_dvd_card 5 (by rw [hA]; norm_num : 5 ∣ Fintype.card A)
  have hf5 : f ^ 5 = 1 := by rw [← hf]; exact pow_orderOf_eq_one f
  have hp5 : IsPGroup 5 (torsion5 A) := fun g => ⟨1, by
    ext
    rw [pow_one]
    exact g.2⟩
  obtain ⟨k, hk⟩ := hp5.exists_card_eq
  rw [Nat.card_eq_fintype_card] at hk
  have hdvd135 : Fintype.card (torsion5 A) ∣ 135 := by
    rw [← hA]
    have := Subgroup.card_subgroup_dvd_card (torsion5 A)
    simpa [Nat.card_eq_fintype_card] using this
  rw [hk] at hdvd135
  have hk_le1 : k ≤ 1 := by
    by_contra hgt
    have hk2 : 2 ≤ k := by omega
    have h25 : 5 ^ 2 ∣ 5 ^ k := pow_dvd_pow 5 hk2
    have : 25 ∣ 135 := dvd_trans (by norm_num : 25 ∣ 5 ^ 2) (dvd_trans h25 hdvd135)
    omega
  have hf_pow_inj : Function.Injective (fun i : Fin 5 =>
      (⟨f ^ (i : ℕ), by
        change (f ^ (i : ℕ)) ^ 5 = 1
        rw [← pow_mul, mul_comm, pow_mul, hf5, one_pow]⟩ : torsion5 A)) := by
    intro i j hij
    have heq : f ^ (i : ℕ) = f ^ (j : ℕ) := congrArg Subtype.val hij
    by_contra hne
    wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
    · exact this hij.symm heq.symm (Ne.symm hne) (Nat.lt_of_le_of_ne (not_lt.mp hlt)
        (fun h => hne (Fin.ext h.symm)))
    have hmul := congrArg (fun x => (f ^ (i : ℕ))⁻¹ * x) heq
    have hsub : f ^ ((j : ℕ) - (i : ℕ)) = 1 := by
      have hj : (j : ℕ) = (i : ℕ) + ((j : ℕ) - (i : ℕ)) := (Nat.add_sub_of_le (le_of_lt hlt)).symm
      rw [hj, pow_add] at hmul
      simpa using hmul.symm
    have hdvd : orderOf f ∣ ((j : ℕ) - (i : ℕ)) := orderOf_dvd_of_pow_eq_one hsub
    rw [hf] at hdvd
    have := j.isLt
    omega
  have h5_le : 5 ≤ Fintype.card (torsion5 A) := by
    simpa using Fintype.card_le_of_injective _ hf_pow_inj
  have hcard_t5 : Fintype.card (torsion5 A) = 5 := by
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> omega
  have hf_pow_bij : Function.Bijective (fun i : Fin 5 =>
      (⟨f ^ (i : ℕ), by
        change (f ^ (i : ℕ)) ^ 5 = 1
        rw [← pow_mul, mul_comm, pow_mul, hf5, one_pow]⟩ : torsion5 A)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hf_pow_inj, by simp [hcard_t5]⟩
  have hbij : Function.Bijective (fun p : Fin 5 × torsion27 A => f ^ (p.1 : ℕ) * p.2.1) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i₁, p₁⟩ ⟨i₂, p₂⟩ heq
      dsimp only at heq
      let u : A := f ^ (i₁ : ℕ) * (f ^ (i₂ : ℕ))⁻¹
      have hu_eq : u = p₂.1 * p₁.1⁻¹ := by
        dsimp only [u]
        calc f ^ (i₁ : ℕ) * (f ^ (i₂ : ℕ))⁻¹
            = (f ^ (i₁ : ℕ) * p₁.1) * p₁.1⁻¹ * (f ^ (i₂ : ℕ))⁻¹ := by simp [mul_assoc]
          _ = (f ^ (i₂ : ℕ) * p₂.1) * p₁.1⁻¹ * (f ^ (i₂ : ℕ))⁻¹ := by rw [heq]
          _ = p₂.1 * p₁.1⁻¹ := by
            rw [mul_comm (f ^ (i₂ : ℕ)) p₂.1]
            simp [mul_assoc]
      have hu5 : u ^ 5 = 1 := by
        dsimp only [u]
        rw [mul_pow, inv_pow, ← pow_mul, mul_comm _ 5, pow_mul, hf5, one_pow,
          ← pow_mul, mul_comm _ 5, pow_mul, hf5, one_pow, inv_one, mul_one]
      have hu27 : u ^ 27 = 1 := by
        rw [hu_eq, mul_pow, inv_pow, p₂.2, p₁.2, inv_one, mul_one]
      have hu1 : u = 1 := by
        have h55 : u ^ 55 = 1 := by
          rw [show (55 : ℕ) = 5 * 11 by norm_num, pow_mul, hu5, one_pow]
        have h54 : u ^ 54 = 1 := by
          rw [show (54 : ℕ) = 27 * 2 by norm_num, pow_mul, hu27, one_pow]
        calc u = u ^ 55 := by
              rw [show (55 : ℕ) = 54 + 1 by norm_num, pow_add, h54, one_mul, pow_one]
          _ = 1 := h55
      have hfi : f ^ (i₁ : ℕ) = f ^ (i₂ : ℕ) := mul_inv_eq_one.mp hu1
      have hi : i₁ = i₂ := hf_pow_inj (Subtype.ext hfi)
      subst hi
      have hp : p₁.1 = p₂.1 := mul_left_cancel heq
      exact Prod.ext rfl (Subtype.ext hp)
    · intro a
      have ha135 : a ^ 135 = 1 := by rw [← hA]; exact pow_card_eq_one
      have hc5 : (a ^ 81) ^ 5 = 1 := by
        rw [← pow_mul, show 81 * 5 = 135 * 3 by norm_num, pow_mul, ha135, one_pow]
      have hp27 : (a ^ 55) ^ 27 = 1 := by
        rw [← pow_mul, show 55 * 27 = 135 * 11 by norm_num, pow_mul, ha135, one_pow]
      obtain ⟨i, hi⟩ := hf_pow_bij.2 ⟨a ^ 81, hc5⟩
      have hfi : f ^ (i : ℕ) = a ^ 81 := congrArg Subtype.val hi
      refine ⟨(i, ⟨a ^ 55, hp27⟩), ?_⟩
      dsimp only
      rw [hfi, ← pow_add, show 81 + 55 = 135 + 1 by norm_num, pow_add, ha135, pow_one, one_mul]
  have hcard_prod : 5 * Fintype.card (torsion27 A) = 135 := by
    have hc := Fintype.card_of_bijective hbij
    rw [Fintype.card_prod, Fintype.card_fin, hA] at hc
    exact hc
  exact ⟨f, hf, by omega, hbij⟩

end Torsion135

/-! ### 3. Fixed-point Petersen core `P₀` and regular-orbit structure under `A` -/

section FixedStructure135

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma orderOf_div_three_eq_three {A : Type*} [Group A] {x : A}
    (hx27 : x ^ 27 = 1) (hx1 : x ≠ 1) :
    orderOf (x ^ (orderOf x / 3)) = 3 := by
  have hdvd : orderOf x ∣ 27 := orderOf_dvd_of_pow_eq_one hx27
  have hne1 : orderOf x ≠ 1 := fun h => hx1 (orderOf_eq_one_iff.mp h)
  have hpos : 0 < orderOf x := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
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
  rcases hcases with h | h | h <;>
  · rw [h]
    norm_num

private lemma commGroup135_fixed_structure (hG : IsMooreGraph G 57)
    {A : Type*} [CommGroup A] [Fintype A] [DecidableEq A]
    (φ : A →* (G ≃g G)) (hφ : Function.Injective φ)
    {f : A} (hf : orderOf f = 5)
    (hP_card : Fintype.card (torsion27 A) = 27) :
    ∃ P₀ : Finset V,
      P₀.card = 10 ∧
      (∀ u ∈ P₀, internalDeg G P₀ u = 3) ∧
      (∀ a : A, ∀ u ∈ P₀, (φ a) u ∈ P₀) ∧
      (∀ g : torsion27 A, ∀ u ∈ P₀, (φ g.1) u = u) ∧
      (∀ g : torsion27 A, g ≠ 1 → fixSet (φ g.1) = P₀ ∧ a0 (φ g.1) = 10) ∧
      (∀ (i : Fin 5), i ≠ 0 → ∀ g : torsion27 A,
        fixSet (φ (f ^ (i : ℕ) * g.1)) = ∅ ∧
        a0 (φ (f ^ (i : ℕ) * g.1)) = 0 ∧
        (P₀.filter fun u => G.Adj u ((φ (f ^ (i : ℕ) * g.1)) u)).card = 5) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hpP : IsPGroup 3 (torsion27 A) := by
    refine IsPGroup.of_card (n := 3) ?_
    rw [Nat.card_eq_fintype_card, hP_card]
    norm_num
  obtain ⟨y, hy_ord⟩ := exists_prime_orderOf_dvd_card 3
    (by rw [hP_card]; norm_num : 3 ∣ Fintype.card (torsion27 A))
  have hyA_ord : orderOf y.1 = 3 := by
    rwa [Subgroup.orderOf_coe]
  have hy_aut_ord : orderOf (φ y.1) = 3 := by
    rw [orderOf_injective φ hφ y.1, hyA_ord]
  let P₀ : Finset V := fixSet (φ y.1)
  obtain ⟨hP₀_card, hP₀_reg⟩ := hG.order3_fixSet_petersen hy_aut_ord
  have hA_inv_P₀ : ∀ (a : A), ∀ u ∈ P₀, (φ a) u ∈ P₀ := by
    intro a u hu
    have huy : (φ y.1) u = u := (Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    calc (φ y.1) ((φ a) u)
        = (φ (y.1 * a)) u := by rw [φ.map_mul]; rfl
      _ = (φ (a * y.1)) u := by rw [mul_comm]
      _ = (φ a) ((φ y.1) u) := by rw [φ.map_mul]; rfl
      _ = (φ a) u := by rw [huy]
  let ψP : torsion27 A →* (G ≃g G) := φ.comp (torsion27 A).subtype
  let K₀ : Finset V := P₀.filter fun u => ∀ g : torsion27 A, (ψP g) u = u
  have hK₀_mod : P₀.card ≡ K₀.card [MOD 3] :=
    pgroup_card_modEq_subFix hpP ψP P₀ (fun g u hu => hA_inv_P₀ g.1 u hu)
  have hK₀_sub : K₀ ⊆ P₀ := Finset.filter_subset _ P₀
  have hK₀_le10 : K₀.card ≤ 10 := hP₀_card ▸ Finset.card_le_card hK₀_sub
  have hK₀_closed : IsGeodeticallyClosed G K₀ := by
    intro u v w hu hv huv huw hvw
    have hu' := Finset.mem_filter.mp hu
    have hv' := Finset.mem_filter.mp hv
    have hwP₀ : w ∈ P₀ := hG.fixSet_geodeticallyClosed (φ y.1) hu'.1 hv'.1 huv huw hvw
    refine Finset.mem_filter.mpr ⟨hwP₀, fun g => ?_⟩
    have hug : u ∈ fixSet (ψP g) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'.2 g⟩
    have hvg : v ∈ fixSet (ψP g) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'.2 g⟩
    exact (Finset.mem_filter.mp (hG.fixSet_geodeticallyClosed (ψP g) hug hvg huv huw hvw)).2
  -- Show K₀.card = 1 or 10
  have hK₀_1_or_10 : K₀.card = 1 ∨ K₀.card = 10 := by
    have hmod3 : K₀.card % 3 = 1 := by
      have hm' : P₀.card % 3 = K₀.card % 3 := hK₀_mod
      rw [hP₀_card] at hm'
      exact hm'.symm
    rcases hG.geodetic_closed_classification hK₀_closed (lt_of_le_of_lt hK₀_le10 (by norm_num)) with
      hle2 | ⟨c, hcK, hcard_star, hstar⟩ | ⟨r, hr237, hcard_moore, _⟩
    · left; omega
    · by_cases hK1 : K₀.card = 1
      · exact Or.inl hK1
      exfalso
      have hdeg_le3 : internalDeg G K₀ c ≤ 3 := by
        have hsubc : K₀.filter (fun w => G.Adj c w) ⊆ P₀.filter (fun w => G.Adj c w) :=
          Finset.filter_subset_filter _ hK₀_sub
        calc internalDeg G K₀ c
            ≤ internalDeg G P₀ c := Finset.card_le_card hsubc
          _ = 3 := hP₀_reg c (hK₀_sub hcK)
      have hcard_le4 : K₀.card ≤ 4 := by rw [hcard_star]; exact Nat.add_le_add_left hdeg_le3 1
      have hK4 : K₀.card = 4 := by generalize K₀.card = kc at hmod3 hcard_le4 hK1 ⊢; omega
      have hpos_er : 0 < (K₀.erase c).card := by
        rw [Finset.card_erase_of_mem hcK]; omega
      obtain ⟨ℓ, hℓ_er⟩ := Finset.card_pos.mp hpos_er
      have hℓK : ℓ ∈ K₀ := Finset.mem_of_mem_erase hℓ_er
      have hℓc : ℓ ≠ c := Finset.ne_of_mem_erase hℓ_er
      obtain ⟨hcℓ, hdegℓ1⟩ := hstar ℓ hℓK hℓc
      let W : Finset V := (P₀.filter fun w => G.Adj ℓ w).erase c
      have hc_in_Nℓ : c ∈ P₀.filter (fun w => G.Adj ℓ w) :=
        Finset.mem_filter.mpr ⟨hK₀_sub hcK, G.adj_symm hcℓ⟩
      have hW_card : W.card = 2 := by
        rw [Finset.card_erase_of_mem hc_in_Nℓ, show (P₀.filter fun w => G.Adj ℓ w).card =
          internalDeg G P₀ ℓ from rfl, hP₀_reg ℓ (hK₀_sub hℓK)]
      have hW_inv : ∀ g : torsion27 A, ∀ w ∈ W, (ψP g) w ∈ W := by
        intro g w hw
        rw [Finset.mem_erase, Finset.mem_filter] at hw ⊢
        have hc_fix : (ψP g) c = c := (Finset.mem_filter.mp hcK).2 g
        have hℓ_fix : (ψP g) ℓ = ℓ := (Finset.mem_filter.mp hℓK).2 g
        refine ⟨?_, hA_inv_P₀ g.1 w hw.2.1, ?_⟩
        · intro hgw
          apply hw.1
          apply (ψP g).injective
          rw [hgw, hc_fix]
        · have := (ψP g).map_rel_iff.mpr hw.2.2
          rwa [hℓ_fix] at this
      have hW_mod := pgroup_card_modEq_subFix hpP ψP W hW_inv
      rw [Nat.ModEq, hW_card] at hW_mod
      have hW_le2 : (W.filter fun x => ∀ g : torsion27 A, (ψP g) x = x).card ≤ 2 :=
        hW_card ▸ Finset.card_le_card (Finset.filter_subset _ W)
      have hW_pos : 0 < (W.filter fun x => ∀ g : torsion27 A, (ψP g) x = x).card := by omega
      obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hW_pos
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
        have hc2 : ({c, w₀} : Finset V).card = 2 := Finset.card_pair hw₀W.1.symm
        calc 2 = ({c, w₀} : Finset V).card := hc2.symm
          _ ≤ (K₀.filter fun w => G.Adj ℓ w).card := Finset.card_le_card hpair
      omega
    · right
      rcases hr237 with rfl | rfl | rfl <;> omega
  -- Rule out K₀.card = 1 using commuting order-5 element f
  have hf_aut_ord : orderOf (φ f) = 5 := by
    rw [orderOf_injective φ hφ f, hf]
  have hP_inv_F5 : ∀ g : torsion27 A, ∀ x ∈ fixSet (φ f), (ψP g) x ∈ fixSet (φ f) := by
    intro g x hx
    have hfx : (φ f) x = x := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    calc (φ f) ((ψP g) x)
        = (φ (f * g.1)) x := by dsimp [ψP]; rw [φ.map_mul]; rfl
      _ = (φ (g.1 * f)) x := by rw [mul_comm]
      _ = (ψP g) ((φ f) x) := by dsimp [ψP]; rw [φ.map_mul]; rfl
      _ = (ψP g) x := by rw [hfx]
  have hK₀_eq10 : K₀.card = 10 := by
    rcases hK₀_1_or_10 with h1 | h10
    · exfalso
      obtain ⟨v₀, hv₀_sing⟩ := Finset.card_eq_one.mp h1
      have hv₀K : v₀ ∈ K₀ := by rw [hv₀_sing]; simp
      have hfv₀_in_K₀ : (φ f) v₀ ∈ K₀ := by
        refine Finset.mem_filter.mpr ⟨hA_inv_P₀ f v₀ (hK₀_sub hv₀K), fun g => ?_⟩
        have hgv₀ : (ψP g) v₀ = v₀ := (Finset.mem_filter.mp hv₀K).2 g
        calc (ψP g) ((φ f) v₀)
            = (φ (g.1 * f)) v₀ := by dsimp [ψP]; rw [φ.map_mul]; rfl
          _ = (φ (f * g.1)) v₀ := by rw [mul_comm]
          _ = (φ f) ((ψP g) v₀) := by dsimp [ψP]; rw [φ.map_mul]; rfl
          _ = (φ f) v₀ := by rw [hgv₀]
      rw [hv₀_sing, Finset.mem_singleton] at hfv₀_in_K₀
      have hv₀_F5 : v₀ ∈ fixSet (φ f) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfv₀_in_K₀⟩
      have hF5_pos : 0 < (fixSet (φ f)).card := Finset.card_pos.mpr ⟨v₀, hv₀_F5⟩
      have hF5_mod := pgroup_card_modEq_subFix hpP ψP (fixSet (φ f)) hP_inv_F5
      have hsub_K₀ : ((fixSet (φ f)).filter fun x => ∀ g : torsion27 A, (ψP g) x = x) ⊆ K₀ := by
        intro x hx
        have hx' := Finset.mem_filter.mp hx
        have hxy : (φ y.1) x = x := hx'.2 y
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, hx'.2⟩
      have hfix_le1 : ((fixSet (φ f)).filter fun x => ∀ g : torsion27 A, (ψP g) x = x).card ≤ 1 := by
        calc ((fixSet (φ f)).filter fun x => ∀ g : torsion27 A, (ψP g) x = x).card
            ≤ K₀.card := Finset.card_le_card hsub_K₀
          _ = 1 := h1
      rcases hG.order5_fixSet_card hf_aut_ord with h0 | ⟨h5, _⟩ | h50
      · omega
      · rw [Nat.ModEq, h5] at hF5_mod; omega
      · rw [Nat.ModEq, h50] at hF5_mod; omega
    · exact h10
  have hK₀_eq_P₀ : K₀ = P₀ :=
    Finset.eq_of_subset_of_card_le hK₀_sub (by rw [hK₀_eq10, hP₀_card])
  have hP_fixes_P₀ : ∀ g : torsion27 A, ∀ u ∈ P₀, (φ g.1) u = u := by
    intro g u hu
    rw [← hK₀_eq_P₀] at hu
    exact (Finset.mem_filter.mp hu).2 g
  have hP_fixSet : ∀ g : torsion27 A, g ≠ 1 → fixSet (φ g.1) = P₀ ∧ a0 (φ g.1) = 10 := by
    intro g hg1
    have hgA1 : g.1 ≠ 1 := fun h => hg1 (Subtype.ext h)
    have hz_ord3 : orderOf (g.1 ^ (orderOf g.1 / 3)) = 3 := orderOf_div_three_eq_three g.2 hgA1
    have hz_aut3 : orderOf (φ (g.1 ^ (orderOf g.1 / 3))) = 3 := by
      rw [orderOf_injective φ hφ, hz_ord3]
    have hz_card10 : (fixSet (φ (g.1 ^ (orderOf g.1 / 3)))).card = 10 :=
      (hG.order3_fixSet_petersen hz_aut3).1
    have hsub1 : P₀ ⊆ fixSet (φ g.1) := fun u hu =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_fixes_P₀ g u hu⟩
    have hsub2 : fixSet (φ g.1) ⊆ fixSet (φ (g.1 ^ (orderOf g.1 / 3))) := by
      intro u hu
      have hgu : (φ g.1) u = u := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [φ.map_pow]
      have hpow : ∀ k : ℕ, ((φ g.1) ^ k) u = u := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ', RelIso.mul_apply, ih, hgu]
      exact hpow _
    have hEq : fixSet (φ g.1) = P₀ := by
      symm
      apply Finset.eq_of_subset_of_card_le hsub1
      calc (fixSet (φ g.1)).card
          ≤ (fixSet (φ (g.1 ^ (orderOf g.1 / 3)))).card := Finset.card_le_card hsub2
        _ = 10 := hz_card10
        _ = P₀.card := hP₀_card.symm
    exact ⟨hEq, by dsimp [a0]; rw [hEq, hP₀_card]⟩
  -- Next prove fixSet (φ f) = ∅
  have hF5_empty : fixSet (φ f) = ∅ := by
    rcases hG.order5_fixSet_card hf_aut_ord with h0 | ⟨h5, hreg5⟩ | h50
    · exact Finset.card_eq_zero.mp h0
    · exfalso
      let T := fixSet (φ f) \ P₀
      have hT_inv : ∀ g : torsion27 A, ∀ x ∈ T, (ψP g) x ∈ T := by
        intro g x hx
        rw [Finset.mem_sdiff] at hx ⊢
        refine ⟨hP_inv_F5 g x hx.1, ?_⟩
        intro hgxP
        apply hx.2
        have hginv : (ψP g⁻¹) ((ψP g) x) ∈ P₀ := hA_inv_P₀ (g⁻¹).1 _ hgxP
        rw [← RelIso.mul_apply, ← ψP.map_mul, inv_mul_cancel, ψP.map_one] at hginv
        simpa using hginv
      have hT_free : ∀ g : torsion27 A, ∀ x ∈ T, (ψP g) x = x → g = 1 := by
        intro g x hx hfix
        by_contra hg1
        have hxF : x ∈ fixSet (φ g.1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩
        rw [(hP_fixSet g hg1).1] at hxF
        exact (Finset.mem_sdiff.mp hx).2 hxF
      have hdvd27 : 27 ∣ T.card := by
        rw [← hP_card]
        exact card_dvd_of_free_inv_finset ψP T hT_inv hT_free
      have hT_le5 : T.card ≤ 5 := h5 ▸ Finset.card_le_card Finset.sdiff_subset
      have hT0 : T.card = 0 := by omega
      have hF5_sub_P₀ : fixSet (φ f) ⊆ P₀ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hT0)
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
        refine ⟨Finset.mem_filter.mpr ⟨hA_inv_P₀ f w₀ hw₀_NP.1, hadj_fw₀⟩, ?_⟩
        intro hmem5
        have hfx : (φ f) ((φ f) w₀) = (φ f) w₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem5).1).2
        have hw₀_fix : (φ f) w₀ = w₀ := (φ f).injective hfx
        exact hw₀_mem.2 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₀_fix⟩, hw₀_NP.2⟩)
      rw [hw₀_sing, Finset.mem_singleton] at hfw₀_mem
      have hw₀_NP := Finset.mem_filter.mp hw₀_mem.1
      exact hw₀_mem.2 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfw₀_mem⟩, hw₀_NP.2⟩)
    · exfalso
      let T := fixSet (φ f) \ P₀
      have hT_inv : ∀ g : torsion27 A, ∀ x ∈ T, (ψP g) x ∈ T := by
        intro g x hx
        rw [Finset.mem_sdiff] at hx ⊢
        refine ⟨hP_inv_F5 g x hx.1, ?_⟩
        intro hgxP
        apply hx.2
        have hginv : (ψP g⁻¹) ((ψP g) x) ∈ P₀ := hA_inv_P₀ (g⁻¹).1 _ hgxP
        rw [← RelIso.mul_apply, ← ψP.map_mul, inv_mul_cancel, ψP.map_one] at hginv
        simpa using hginv
      have hT_free : ∀ g : torsion27 A, ∀ x ∈ T, (ψP g) x = x → g = 1 := by
        intro g x hx hfix
        by_contra hg1
        have hxF : x ∈ fixSet (φ g.1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩
        rw [(hP_fixSet g hg1).1] at hxF
        exact (Finset.mem_sdiff.mp hx).2 hxF
      have hdvd27 : 27 ∣ T.card := by
        rw [← hP_card]
        exact card_dvd_of_free_inv_finset ψP T hT_inv hT_free
      have hT_ge40 : 40 ≤ T.card := by
        rw [Finset.card_sdiff, h50]
        have hinter : (P₀ ∩ fixSet (φ f)).card ≤ 10 :=
          hP₀_card ▸ Finset.card_le_card Finset.inter_subset_left
        omega
      have hT_le50 : T.card ≤ 50 := h50 ▸ Finset.card_le_card Finset.sdiff_subset
      omega
  -- Deduce fixSet = ∅ and Petersen displacement = 5 for all f^i * g with i ≠ 0
  refine ⟨P₀, hP₀_card, hP₀_reg, hA_inv_P₀, hP_fixes_P₀, hP_fixSet, ?_⟩
  intro i hi0 g
  have hf5 : f ^ 5 = 1 := by rw [← hf]; exact pow_orderOf_eq_one f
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
    rw [h1]
    dsimp [a0]
    rw [hF5_empty, Finset.card_empty]
  have hfix_empty : fixSet (φ (f ^ (i : ℕ) * g.1)) = ∅ := by
    rw [← Finset.card_eq_zero]
    have hsub : fixSet (φ (f ^ (i : ℕ) * g.1)) ⊆ fixSet (φ (f ^ (27 * (i : ℕ)))) := by
      intro x hx
      have hfix : (φ (f ^ (i : ℕ) * g.1)) x = x := (Finset.mem_filter.mp hx).2
      have hpow27 : ((φ (f ^ (i : ℕ) * g.1)) ^ 27) x = x := by
        have hiter : ∀ k : ℕ, ((φ (f ^ (i : ℕ) * g.1)) ^ k) x = x := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih => rw [pow_succ', RelIso.mul_apply, ih, hfix]
        exact hiter 27
      have hpow_eq : (f ^ (i : ℕ) * g.1) ^ 27 = f ^ (27 * (i : ℕ)) := by
        rw [mul_pow, g.2, mul_one, ← pow_mul, mul_comm]
      rw [← φ.map_pow, hpow_eq] at hpow27
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpow27⟩
    have hle := Finset.card_le_card hsub
    change (fixSet (φ (f ^ (i : ℕ) * g.1))).card ≤ a0 (φ (f ^ (27 * (i : ℕ)))) at hle
    rw [ha0_f27i] at hle
    omega
  have ha0_zero : a0 (φ (f ^ (i : ℕ) * g.1)) = 0 := by
    dsimp [a0]; rw [hfix_empty, Finset.card_empty]
  have hdisp_P₀ : (P₀.filter fun u => G.Adj u ((φ (f ^ (i : ℕ) * g.1)) u)).card = 5 := by
    have hsame : P₀.filter (fun u => G.Adj u ((φ (f ^ (i : ℕ) * g.1)) u)) =
        P₀.filter (fun u => G.Adj u ((φ (f ^ (i : ℕ))) u)) := by
      refine Finset.filter_congr fun u hu => ?_
      rw [φ.map_mul, RelIso.mul_apply, hP_fixes_P₀ g u hu]
    rw [hsame]
    have hσ5 : (φ (f ^ (i : ℕ))) ^ 5 = 1 := by
      rw [← φ.map_pow, ← pow_mul, mul_comm, pow_mul, hf5, one_pow, φ.map_one]
    have hσ_nofix : ∀ u ∈ P₀, (φ (f ^ (i : ℕ))) u ≠ u := by
      intro u _ hfix_u
      have hpow27 : ((φ (f ^ (i : ℕ))) ^ 27) u = u := by
        have hiter : ∀ k : ℕ, ((φ (f ^ (i : ℕ))) ^ k) u = u := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih => rw [pow_succ', RelIso.mul_apply, ih, hfix_u]
        exact hiter 27
      rw [← φ.map_pow, ← pow_mul, mul_comm] at hpow27
      have hmem : u ∈ fixSet (φ (f ^ (27 * (i : ℕ)))) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpow27⟩
      have hpos : 0 < a0 (φ (f ^ (27 * (i : ℕ)))) := Finset.card_pos.mpr ⟨u, hmem⟩
      omega
    exact hG.petersen_order5_disp_card_eq_five hP₀_card hP₀_reg hσ5
      (fun u hu => hA_inv_P₀ (f ^ (i : ℕ)) u hu) hσ_nofix
  exact ⟨hfix_empty, ha0_zero, hdisp_P₀⟩

end FixedStructure135

/-! ### 4. Regular-orbit counts `c : A → ℕ`, 4-step trace elimination, and main theorems -/

section RegularOrbitsAndElimination

private def cyclicAutHom {V : Type*} {G : SimpleGraph V} {m : ℕ} [NeZero m]
    (σ : G ≃g G) (hσm : σ ^ m = 1) :
    Multiplicative (ZMod m) →* (G ≃g G) where
  toFun x := σ ^ (Multiplicative.toAdd x).val
  map_one' := by
    have h0 : (Multiplicative.toAdd (1 : Multiplicative (ZMod m))).val = 0 := ZMod.val_zero
    rw [h0, pow_zero]
  map_mul' x y := by
    have hpow_mod : ∀ a : ℕ, σ ^ (a % m) = σ ^ a := by
      intro a
      conv_rhs => rw [← Nat.div_add_mod a m]
      rw [pow_add, pow_mul, hσm, one_pow, one_mul]
    change σ ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
      σ ^ (Multiplicative.toAdd x).val * σ ^ (Multiplicative.toAdd y).val
    rw [ZMod.val_add, hpow_mod, pow_add]

private lemma crt15_inj :
    Function.Injective (fun p : Fin 5 × Fin 3 =>
      (((6 * (p.1 : ℕ) + 10 * (p.2 : ℕ) : ℕ) : ZMod 15))) := by
  decide

private lemma crt45_inj :
    Function.Injective (fun p : Fin 5 × Fin 9 =>
      (((36 * (p.1 : ℕ) + 10 * (p.2 : ℕ) : ℕ) : ZMod 45))) := by
  decide

private lemma crt15_coprime :
    ∀ (i : Fin 5) (j : Fin 3), i ≠ 0 → j ≠ 0 →
      Nat.Coprime (6 * (i : ℕ) + 10 * (j : ℕ)) 135 := by
  decide

private lemma crt45_coprime :
    ∀ (i : Fin 5) (j : Fin 9), i ≠ 0 → (j : ℕ) % 3 ≠ 0 →
      Nat.Coprime (36 * (i : ℕ) + 10 * (j : ℕ)) 135 := by
  decide

private lemma crt135_coprime :
    ∀ (i : Fin 5) (j : Fin 27), i ≠ 0 → (j : ℕ) % 3 ≠ 0 →
      Nat.Coprime (81 * (i : ℕ) + 55 * (j : ℕ)) 135 := by
  decide

private lemma unit9_shift_coprime :
    ∀ (j : Fin 9), (j : ℕ) % 3 ≠ 0 →
      Nat.Coprime (j : ℕ) 135 ∨ Nat.Coprime ((j : ℕ) + 9) 135 := by
  decide

private lemma unit27_shift_coprime :
    ∀ (j : Fin 27), (j : ℕ) % 3 ≠ 0 →
      Nat.Coprime (j : ℕ) 135 ∨ Nat.Coprime ((j : ℕ) + 27) 135 := by
  decide

private lemma unit9_inv_exists :
    ∀ b₁ ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ), ∀ b₀ ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ),
      ∃ inv₁ ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ),
        (b₁ * inv₁) % 9 = 1 ∧ (b₀ * inv₁) % 9 ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ) := by
  decide

section WithGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma commGroup135_regular_orbit_counts (hG : IsMooreGraph G 57)
    {A : Type*} [CommGroup A] [Fintype A] [DecidableEq A]
    (hA : Fintype.card A = 135)
    (φ : A →* (G ≃g G))
    {f : A}
    (hbij : Function.Bijective (fun p : Fin 5 × torsion27 A => f ^ (p.1 : ℕ) * p.2.1))
    {P₀ : Finset V}
    (hP₀_card : P₀.card = 10)
    (hA_inv_P₀ : ∀ a : A, ∀ u ∈ P₀, (φ a) u ∈ P₀)
    (hP_fixes_P₀ : ∀ g : torsion27 A, ∀ u ∈ P₀, (φ g.1) u = u)
    (hP_fixSet : ∀ g : torsion27 A, g ≠ 1 → fixSet (φ g.1) = P₀ ∧ a0 (φ g.1) = 10)
    (hfP_fix : ∀ (i : Fin 5), i ≠ 0 → ∀ g : torsion27 A,
      fixSet (φ (f ^ (i : ℕ) * g.1)) = ∅ ∧
      a0 (φ (f ^ (i : ℕ) * g.1)) = 0 ∧
      (P₀.filter fun u => G.Adj u ((φ (f ^ (i : ℕ) * g.1)) u)).card = 5) :
    ∃ c : A → ℕ,
      c 1 = 0 ∧
      (∀ a : A, c a ≤ 3) ∧
      (∀ g : torsion27 A, g ≠ 1 → a1 G (φ g.1) = 135 * c g.1) ∧
      (∀ (i : Fin 5), i ≠ 0 → ∀ g : torsion27 A,
        a1 G (φ (f ^ (i : ℕ) * g.1)) = 5 + 135 * c (f ^ (i : ℕ) * g.1)) ∧
      (∀ (a : A) (t : ℕ), Nat.Coprime t 135 → c (a ^ t) = c a) ∧
      (∑ a : A, c a) ≤ 48 := by
  let V_reg : Finset V := Finset.univ \ P₀
  have hV_reg_card : V_reg.card = 3240 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      hG.card_vertices_57, hP₀_card]
  have hA_inv_Vreg : ∀ (a : A), ∀ x ∈ V_reg, (φ a) x ∈ V_reg := by
    intro a x hx
    rw [Finset.mem_sdiff] at hx ⊢
    refine ⟨Finset.mem_univ _, fun haxP => hx.2 ?_⟩
    have hback := hA_inv_P₀ a⁻¹ ((φ a) x) haxP
    rw [← RelIso.mul_apply, ← φ.map_mul, inv_mul_cancel, φ.map_one] at hback
    simpa using hback
  have hA_free_Vreg : ∀ (a : A), ∀ x ∈ V_reg, (φ a) x = x → a = 1 := by
    intro a x hx hfix
    obtain ⟨⟨i, g⟩, ha_eq⟩ := hbij.2 a
    dsimp only at ha_eq
    rw [← ha_eq] at hfix ⊢
    by_cases hi : i = 0
    · subst hi
      simp only [Fin.val_zero, pow_zero, one_mul] at hfix ⊢
      by_contra hg1
      have hg' : g ≠ 1 := fun h => hg1 (congrArg Subtype.val h)
      have hxF : x ∈ fixSet (φ g.1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩
      rw [(hP_fixSet g hg').1] at hxF
      exact (Finset.mem_sdiff.mp hx).2 hxF
    · exfalso
      have hxF : x ∈ fixSet (φ (f ^ (i : ℕ) * g.1)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩
      rw [(hfP_fix i hi g).1] at hxF
      simp at hxF
  let D_reg : A → Finset V := fun a => V_reg.filter fun x => G.Adj x ((φ a) x)
  have hD_dvd : ∀ a : A, 135 ∣ (D_reg a).card := by
    intro a
    rw [← hA]
    refine card_dvd_of_free_inv_finset φ (D_reg a) ?_ (fun b x hx hfix =>
      hA_free_Vreg b x (Finset.mem_filter.mp hx).1 hfix)
    intro b x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hA_inv_Vreg b x hx.1, ?_⟩
    have hcomm : (φ a) ((φ b) x) = (φ b) ((φ a) x) := by
      calc (φ a) ((φ b) x) = (φ (a * b)) x := by rw [φ.map_mul]; rfl
        _ = (φ (b * a)) x := by rw [mul_comm]
        _ = (φ b) ((φ a) x) := by rw [φ.map_mul]; rfl
    rw [hcomm]
    exact (φ b).map_rel_iff.mpr hx.2
  let c : A → ℕ := fun a => (D_reg a).card / 135
  have hD_card : ∀ a : A, (D_reg a).card = 135 * c a := fun a =>
    (Nat.mul_div_cancel' (hD_dvd a)).symm
  have ha1_split : ∀ a : A, a1 G (φ a) =
      (P₀.filter fun u => G.Adj u ((φ a) u)).card + 135 * c a := by
    intro a
    have hunion : (Finset.univ : Finset V) = P₀ ∪ V_reg :=
      (Finset.union_sdiff_of_subset (Finset.subset_univ P₀)).symm
    have hdisj : Disjoint P₀ V_reg := Finset.disjoint_sdiff
    have hdisp : dispSet G (φ a) 1 =
        (P₀.filter fun u => G.Adj u ((φ a) u)) ∪ D_reg a := by
      ext u
      simp only [dispSet, D_reg, pow_one, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun ⟨hu, hadj⟩ => ?_, fun h => ?_⟩
      · rw [hunion, Finset.mem_union] at hu
        rcases hu with hP | hV
        · exact Or.inl ⟨hP, hadj⟩
        · exact Or.inr ⟨hV, hadj⟩
      · rcases h with ⟨_, hadj⟩ | ⟨_, hadj⟩ <;> exact ⟨Finset.mem_univ _, hadj⟩
    dsimp only [a1]
    rw [hdisp, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), hD_card a]
  have hc1 : c 1 = 0 := by
    have hemp : D_reg 1 = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hadj
      rw [φ.map_one] at hadj
      exact G.loopless.irrefl x hadj
    have h0 : 135 * c 1 = 0 := by rw [← hD_card 1, hemp, Finset.card_empty]
    omega
  have hc_le3 : ∀ a : A, c a ≤ 3 := by
    intro a
    have h1 := ha1_split a
    have h2 := hG.a1_le_500 (φ a)
    omega
  have ha1_P : ∀ g : torsion27 A, g ≠ 1 → a1 G (φ g.1) = 135 * c g.1 := by
    intro g _
    rw [ha1_split g.1]
    have hemp : P₀.filter (fun u => G.Adj u ((φ g.1) u)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u hu hadj
      rw [hP_fixes_P₀ g u hu] at hadj
      exact G.loopless.irrefl u hadj
    rw [hemp, Finset.card_empty, zero_add]
  have ha1_fP : ∀ (i : Fin 5), i ≠ 0 → ∀ g : torsion27 A,
      a1 G (φ (f ^ (i : ℕ) * g.1)) = 5 + 135 * c (f ^ (i : ℕ) * g.1) := by
    intro i hi g
    rw [ha1_split, (hfP_fix i hi g).2.2]
  have ha0_1 : a0 (φ 1) = 3250 := by
    rw [φ.map_one]
    dsimp only [a0, fixSet]
    have : (Finset.univ.filter fun v : V => (1 : G ≃g G) v = v) = Finset.univ := by
      ext v; simp
    rw [this, Finset.card_univ, hG.card_vertices_57]
  -- Classify every element b : A into 3 mutually exclusive (a0, a1) regimes
  have htrich : ∀ b : A,
      (a0 (φ b) = 3250 ∧ c b = 0) ∨
      (a0 (φ b) = 10 ∧ a1 G (φ b) = 135 * c b) ∨
      (a0 (φ b) = 0 ∧ a1 G (φ b) = 5 + 135 * c b) := by
    intro b
    obtain ⟨⟨i, g⟩, hb⟩ := hbij.2 b
    dsimp only at hb
    rw [← hb]
    by_cases hi : i = 0
    · subst hi
      simp only [Fin.val_zero, pow_zero, one_mul]
      by_cases hg1 : g = 1
      · subst hg1
        exact Or.inl ⟨ha0_1, hc1⟩
      · exact Or.inr (Or.inl ⟨(hP_fixSet g hg1).2, ha1_P g hg1⟩)
    · exact Or.inr (Or.inr ⟨(hfP_fix i hi g).2.1, ha1_fP i hi g⟩)
  have hc_cop : ∀ (a : A) (t : ℕ), Nat.Coprime t 135 → c (a ^ t) = c a := by
    intro a t ht
    have ha135 : (φ a) ^ 135 = 1 := by
      rw [← φ.map_pow, show 135 = Fintype.card A from hA.symm, pow_card_eq_one, φ.map_one]
    obtain ⟨ha0_eq, ha1_eq⟩ := hG.a0_a1_pow_coprime (φ a) (by norm_num : 0 < 135) ha135 ht
    rw [← φ.map_pow] at ha0_eq ha1_eq
    rcases htrich a with ⟨ha0, hca⟩ | ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩ <;>
    rcases htrich (a ^ t) with ⟨hbt0, hcb⟩ | ⟨hbt0, hbt1⟩ | ⟨hbt0, hbt1⟩ <;>
    omega
  -- Cayley |S_x| ≤ 2 bound on V_reg implies ∑ c a ≤ 48
  have hc_sum_le : (∑ a : A, c a) ≤ 48 := by
    let Sx : V → Finset A := fun x => Finset.univ.filter fun a : A => G.Adj x ((φ a) x)
    have hSx_le2 : ∀ x ∈ V_reg, (Sx x).card ≤ 2 := by
      intro x hx
      by_cases hne : (Sx x).Nonempty
      · rcases hne with ⟨a₁, ha₁⟩
        have ha₁_adj : G.Adj x ((φ a₁) x) := (Finset.mem_filter.mp ha₁).2
        have hsub : Sx x ⊆ ({a₁, a₁⁻¹} : Finset A) := by
          intro a₂ ha₂
          have ha₂_adj : G.Adj x ((φ a₂) x) := (Finset.mem_filter.mp ha₂).2
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra hnot
          push Not at hnot
          rcases hnot with ⟨hne1, hne2⟩
          have hprod_ne1 : a₁ * a₂ ≠ 1 := by
            intro h1
            exact hne2 (eq_inv_of_mul_eq_one_right h1)
          have hx_ne_prod : x ≠ (φ (a₁ * a₂)) x := by
            intro heq
            exact hprod_ne1 (hA_free_Vreg (a₁ * a₂) x hx heq.symm)
          have ha1_ne_a2 : (φ a₁) x ≠ (φ a₂) x := by
            intro heq
            have hfix : (φ (a₁⁻¹ * a₂)) x = x := by
              rw [φ.map_mul, RelIso.mul_apply, ← heq, ← RelIso.mul_apply, ← φ.map_mul,
                inv_mul_cancel, φ.map_one]
              rfl
            have h1 : a₁⁻¹ * a₂ = 1 := hA_free_Vreg (a₁⁻¹ * a₂) x hx hfix
            exact hne1 (inv_mul_eq_one.mp h1).symm
          have hadj_p1 : G.Adj ((φ (a₁ * a₂)) x) ((φ a₁) x) := by
            have : (φ (a₁ * a₂)) x = (φ a₁) ((φ a₂) x) := by rw [φ.map_mul]; rfl
            rw [this, G.adj_comm]
            exact (φ a₁).map_rel_iff.mpr ha₂_adj
          have hadj_p2 : G.Adj ((φ (a₁ * a₂)) x) ((φ a₂) x) := by
            have : (φ (a₁ * a₂)) x = (φ a₂) ((φ a₁) x) := by rw [mul_comm, φ.map_mul]; rfl
            rw [this, G.adj_comm]
            exact (φ a₂).map_rel_iff.mpr ha₁_adj
          exact hG.no_four_cycle hx_ne_prod ha1_ne_a2 ha₁_adj hadj_p1 ha₂_adj hadj_p2
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        norm_num
    have hdouble : (∑ a : A, (D_reg a).card) = ∑ x ∈ V_reg, (Sx x).card := by
      simp_rw [D_reg, Sx, Finset.card_filter]
      rw [Finset.sum_comm]
    have hsum_D : 135 * (∑ a : A, c a) ≤ 6480 := by
      calc 135 * (∑ a : A, c a)
          = ∑ a : A, 135 * c a := Finset.mul_sum _ _ _
        _ = ∑ a : A, (D_reg a).card := by simp_rw [← hD_card]
        _ = ∑ x ∈ V_reg, (Sx x).card := hdouble
        _ ≤ ∑ _x ∈ V_reg, 2 := Finset.sum_le_sum fun x hx => hSx_le2 x hx
        _ = 6480 := by rw [Finset.sum_const, hV_reg_card]; rfl
    omega
  exact ⟨c, hc1, hc_le3, ha1_P, ha1_fP, hc_cop, hc_sum_le⟩

/-- **Exclusion of All Commutative Automorphism Subgroups of Order 135**:
for every diameter-2 Moore graph `G` of degree `57` and every finite commutative group `A`
with `Fintype.card A = 135`, there is no injective monoid homomorphism `φ : A →* (G ≃g G)`. -/
theorem IsMooreGraph.no_commGroup_card_135_injective (hG : IsMooreGraph G 57)
    {A : Type*} [CommGroup A] [Fintype A] [DecidableEq A]
    (hA : Fintype.card A = 135) (φ : A →* (G ≃g G))
    (hφ : Function.Injective φ) : False := by
  obtain ⟨f, hf, hP_card, hbij⟩ := commGroup135_decomposition hA
  have hf5 : f ^ 5 = 1 := by rw [← hf]; exact pow_orderOf_eq_one f
  obtain ⟨P₀, hP₀_card, _, hA_inv_P₀, hP_fixes_P₀, hP_fixSet, hfP_fix⟩ :=
    commGroup135_fixed_structure hG φ hφ hf hP_card
  obtain ⟨c, hc1, hc_le3, ha1_P, ha1_fP, hc_cop, hc_sum_le⟩ :=
    commGroup135_regular_orbit_counts hG hA φ hbij hP₀_card hA_inv_P₀
      hP_fixes_P₀ hP_fixSet hfP_fix
  have ha0_1 : a0 (1 : G ≃g G) = 3250 := by
    dsimp only [a0, fixSet]
    have : (Finset.univ.filter fun v : V => (1 : G ≃g G) v = v) = Finset.univ := by
      ext v; simp
    rw [this, Finset.card_univ, hG.card_vertices_57]
  have ha1_1 : a1 G (1 : G ≃g G) = 0 := by
    dsimp only [a1, dispSet]
    have : (Finset.univ.filter fun v : V => G.Adj v (((1 : G ≃g G) ^ 1) v)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _ h; simp at h
    rw [this, Finset.card_empty]
  -- Helper for trace term value on f^i * g
  let trTerm : A → ℤ := fun a => 7 * (a0 (φ a) : ℤ) - (a1 G (φ a) : ℤ) + 50
  have htr_1 : trTerm 1 = 22800 := by
    dsimp only [trTerm]; rw [φ.map_one, ha0_1, ha1_1]; norm_num
  have htr_P : ∀ g : torsion27 A, g ≠ 1 → trTerm g.1 = 120 - 135 * (c g.1 : ℤ) := by
    intro g hg1
    dsimp only [trTerm]
    rw [(hP_fixSet g hg1).2, ha1_P g hg1]
    push_cast; ring
  have htr_fP : ∀ (i : Fin 5), i ≠ 0 → ∀ g : torsion27 A,
      trTerm (f ^ (i : ℕ) * g.1) = 45 - 135 * (c (f ^ (i : ℕ) * g.1) : ℤ) := by
    intro i hi g
    dsimp only [trTerm]
    rw [(hfP_fix i hi g).2.1, ha1_fP i hi g]
    push_cast; ring
  -- STEP 1: Trace on C_5 = ⟨f⟩ pins c(f^i) = 2 for all i ≠ 0
  have hcf_i : ∀ (i : Fin 5), i ≠ 0 → c (f ^ (i : ℕ)) = 2 := by
    have hcf_const : ∀ (i : Fin 5), i ≠ 0 → c (f ^ (i : ℕ)) = c f := by
      intro i hi
      fin_cases i
      · exact False.elim (hi rfl)
      · simp
      · exact hc_cop f 2 (by decide)
      · have h8 : f ^ 8 = f ^ 3 := by
          rw [show (8 : ℕ) = 5 + 3 by norm_num, pow_add, hf5, one_mul]
        rw [← h8]; exact hc_cop f 8 (by decide)
      · exact hc_cop f 4 (by decide)
    have hσ5 : (φ f) ^ 5 = 1 := by rw [← φ.map_pow, hf5, φ.map_one]
    let ψ5 := cyclicAutHom (φ f) hσ5
    obtain ⟨m₁, hm₁⟩ := hG.subgroup_neg8_trace_eq_nat ψ5
    have hcard5 : Fintype.card (Multiplicative (ZMod 5)) = 5 := by
      rw [Fintype.card_multiplicative, ZMod.card]
    have hsum5 : (∑ h : Multiplicative (ZMod 5),
        (7 * (a0 (ψ5 h) : ℤ) - (a1 G (ψ5 h) : ℤ) + 50)) =
        ∑ i : Fin 5, trTerm (f ^ (i : ℕ)) := by
      symm
      refine Fintype.sum_equiv ((ZMod.finEquiv 5).toEquiv.trans Multiplicative.ofAdd) _ _ ?_
      intro i
      dsimp only [trTerm, ψ5, cyclicAutHom]
      have hval : (((ZMod.finEquiv 5).toEquiv i : ZMod 5)).val = (i : ℕ) := by
        fin_cases i <;> rfl
      change _ = 7 * (a0 ((φ f) ^ (((ZMod.finEquiv 5).toEquiv i : ZMod 5)).val) : ℤ) -
        (a1 G ((φ f) ^ (((ZMod.finEquiv 5).toEquiv i : ZMod 5)).val) : ℤ) + 50
      rw [hval, ← φ.map_pow]
    rw [hsum5, hcard5, Fin.sum_univ_five] at hm₁
    have ht0 : trTerm (f ^ (0 : ℕ)) = 22800 := by simpa using htr_1
    have ht_i : ∀ (i : Fin 5), i ≠ 0 → trTerm (f ^ (i : ℕ)) = 45 - 135 * (c f : ℤ) := by
      intro i hi
      simpa [hcf_const i hi] using htr_fP i hi 1
    have ht1 : trTerm (f ^ (1 : ℕ)) = 45 - 135 * (c f : ℤ) := ht_i 1 (by decide)
    have ht2 : trTerm (f ^ (2 : ℕ)) = 45 - 135 * (c f : ℤ) := ht_i 2 (by decide)
    have ht3 : trTerm (f ^ (3 : ℕ)) = 45 - 135 * (c f : ℤ) := ht_i 3 (by decide)
    have ht4 : trTerm (f ^ (4 : ℕ)) = 45 - 135 * (c f : ℤ) := ht_i 4 (by decide)
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hm₁
    change trTerm (f ^ (0 : ℕ)) + trTerm (f ^ (1 : ℕ)) + trTerm (f ^ (2 : ℕ)) +
      trTerm (f ^ (3 : ℕ)) + trTerm (f ^ (4 : ℕ)) = 15 * 5 * (m₁ : ℤ) at hm₁
    rw [ht0, ht1, ht2, ht3, ht4] at hm₁
    have hle := hc_le3 f
    have hcf2 : c f = 2 := by omega
    intro i hi
    rw [hcf_const i hi, hcf2]
  -- STEP 2: Every order-3 element g ∈ torsion27 A has c(g) = 0 and c(f^i * g) = 0
  have hstep2 : ∀ g : torsion27 A, orderOf g.1 = 3 →
      c g.1 = 0 ∧ ∀ (i : Fin 5), i ≠ 0 → c (f ^ (i : ℕ) * g.1) = 0 := by
    intro g hg3
    have hg_ne1 : g ≠ 1 := by
      intro h1; have : g.1 = 1 := congrArg Subtype.val h1; rw [this, orderOf_one] at hg3; omega
    have hg_pow3 : g.1 ^ 3 = 1 := by rw [← hg3]; exact pow_orderOf_eq_one g.1
    have hcg0 : c g.1 = 0 := by
      have ha1_0 : a1 G (φ g.1) = 0 :=
        hG.a1_eq_zero_of_orderOf_eq_three (φ g.1) (by rw [orderOf_injective φ hφ, hg3])
      have := ha1_P g hg_ne1
      omega
    have hfg15 : (φ (f * g.1)) ^ 15 = 1 := by
      rw [← φ.map_pow, mul_pow, show (15 : ℕ) = 5 * 3 by norm_num, pow_mul, hf5, one_pow,
        mul_comm 5 3, pow_mul, hg_pow3, one_pow, mul_one, φ.map_one]
    let ψ15 := cyclicAutHom (φ (f * g.1)) hfg15
    obtain ⟨m₂, hm₂⟩ := hG.subgroup_neg8_trace_eq_nat ψ15
    have hcard15 : Fintype.card (Multiplicative (ZMod 15)) = 15 := by
      rw [Fintype.card_multiplicative, ZMod.card]
    let e15 : Fin 5 × Fin 3 ≃ Multiplicative (ZMod 15) :=
      Equiv.ofBijective
        (fun p : Fin 5 × Fin 3 =>
          Multiplicative.ofAdd (((6 * (p.1 : ℕ) + 10 * (p.2 : ℕ) : ℕ) : ZMod 15)))
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun _ _ h => crt15_inj (Multiplicative.ofAdd.injective h), by
            rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hcard15]⟩)
    have hcrt15_pow : ∀ (i : Fin 5) (j : Fin 3),
        (f * g.1) ^ (Multiplicative.toAdd (e15 (i, j))).val = f ^ (i : ℕ) * g.1 ^ (j : ℕ) := by
      intro i j
      have hfg_a15 : (f * g.1) ^ 15 = 1 := by
        apply hφ; rw [φ.map_pow, φ.map_one]; exact hfg15
      have hmod15 : ∀ a : ℕ, (f * g.1) ^ (a % 15) = (f * g.1) ^ a := by
        intro a; conv_rhs => rw [← Nat.div_add_mod a 15]
        rw [pow_add, pow_mul, hfg_a15, one_pow, one_mul]
      change (f * g.1) ^ (((6 * (i : ℕ) + 10 * (j : ℕ) : ℕ) : ZMod 15).val) = _
      rw [ZMod.val_natCast, hmod15, mul_pow]
      have hf_part : f ^ (6 * (i : ℕ) + 10 * (j : ℕ)) = f ^ (i : ℕ) := by
        rw [show 6 * (i : ℕ) + 10 * (j : ℕ) = 5 * ((i : ℕ) + 2 * (j : ℕ)) + (i : ℕ) by ring,
          pow_add, pow_mul, hf5, one_pow, one_mul]
      have hg_part : g.1 ^ (6 * (i : ℕ) + 10 * (j : ℕ)) = g.1 ^ (j : ℕ) := by
        rw [show 6 * (i : ℕ) + 10 * (j : ℕ) = 3 * (2 * (i : ℕ) + 3 * (j : ℕ)) + (j : ℕ) by ring,
          pow_add, pow_mul, hg_pow3, one_pow, one_mul]
      rw [hf_part, hg_part]
    have hc_ij : ∀ (i : Fin 5) (j : Fin 3), i ≠ 0 → j ≠ 0 →
        c (f ^ (i : ℕ) * g.1 ^ (j : ℕ)) = c (f * g.1) := by
      intro i j hi hj
      have hpow_eq : f ^ (i : ℕ) * g.1 ^ (j : ℕ) = (f * g.1) ^ (6 * (i : ℕ) + 10 * (j : ℕ)) := by
        rw [mul_pow,
          show 6 * (i : ℕ) + 10 * (j : ℕ) = 5 * ((i : ℕ) + 2 * (j : ℕ)) + (i : ℕ) by ring,
          pow_add, pow_mul, hf5, one_pow, one_mul,
          show 5 * ((i : ℕ) + 2 * (j : ℕ)) + (i : ℕ) =
            3 * (2 * (i : ℕ) + 3 * (j : ℕ)) + (j : ℕ) by ring,
          pow_add, pow_mul, hg_pow3, one_pow, one_mul]
      rw [hpow_eq]
      exact hc_cop (f * g.1) (6 * (i : ℕ) + 10 * (j : ℕ)) (crt15_coprime i j hi hj)
    have hg2_ne1 : (⟨g.1 ^ 2, by
        change (g.1 ^ 2) ^ 27 = 1
        rw [← pow_mul, mul_comm, pow_mul, g.2, one_pow]⟩ : torsion27 A) ≠ 1 := by
      intro h2
      have h2' : g.1 ^ 2 = 1 := congrArg Subtype.val h2
      have hdvd : orderOf g.1 ∣ 2 := orderOf_dvd_of_pow_eq_one h2'
      rw [hg3] at hdvd; omega
    have hcg2_0 : c (g.1 ^ 2) = 0 := by
      have h8 : g.1 ^ 8 = g.1 ^ 2 := by
        rw [show (8 : ℕ) = 3 * 2 + 2 by norm_num, pow_add, pow_mul, hg_pow3, one_pow, one_mul]
      rw [← h8, hc_cop g.1 8 (by decide), hcg0]
    have hsum15 : (∑ h : Multiplicative (ZMod 15),
        (7 * (a0 (ψ15 h) : ℤ) - (a1 G (ψ15 h) : ℤ) + 50)) =
        ∑ i : Fin 5, ∑ j : Fin 3, trTerm (f ^ (i : ℕ) * g.1 ^ (j : ℕ)) := by
      trans (∑ p : Fin 5 × Fin 3, trTerm (f ^ (p.1 : ℕ) * g.1 ^ (p.2 : ℕ)))
      · symm
        refine Fintype.sum_equiv e15 _ _ fun ⟨i, j⟩ => ?_
        change trTerm (f ^ (i : ℕ) * g.1 ^ (j : ℕ)) =
          7 * (a0 ((φ (f * g.1)) ^ (Multiplicative.toAdd (e15 (i, j))).val) : ℤ) -
          (a1 G ((φ (f * g.1)) ^ (Multiplicative.toAdd (e15 (i, j))).val) : ℤ) + 50
        rw [← φ.map_pow, hcrt15_pow i j]
      · exact Fintype.sum_prod_type _
    rw [hsum15, hcard15] at hm₂
    have hrow0 : (∑ j : Fin 3, trTerm (f ^ ((0 : Fin 5) : ℕ) * g.1 ^ (j : ℕ))) = 23040 := by
      rw [Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul]
      have hg1_tr : trTerm g.1 = 120 := by rw [htr_P g hg_ne1, hcg0]; norm_num
      have hg2_tr : trTerm (g.1 ^ 2) = 120 := by
        have := htr_P ⟨g.1 ^ 2, by change (g.1 ^ 2) ^ 27 = 1; rw [← pow_mul, mul_comm, pow_mul, g.2, one_pow]⟩ hg2_ne1
        dsimp only at this
        rw [this, hcg2_0]; norm_num
      rw [htr_1, hg1_tr, hg2_tr]; norm_num
    have hrow_i : ∀ (i : Fin 5), i ≠ 0 →
        (∑ j : Fin 3, trTerm (f ^ (i : ℕ) * g.1 ^ (j : ℕ))) = -135 - 270 * (c (f * g.1) : ℤ) := by
      intro i hi
      rw [Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one]
      have hj0 : trTerm (f ^ (i : ℕ)) = -225 := by
        simpa [hcf_i i hi] using htr_fP i hi 1
      have hj1 : trTerm (f ^ (i : ℕ) * g.1) = 45 - 135 * (c (f * g.1) : ℤ) := by
        have := htr_fP i hi g
        have hc1' := hc_ij i 1 hi (by decide)
        simp only [Fin.val_one, pow_one] at hc1'
        rw [this, hc1']
      have hj2 : trTerm (f ^ (i : ℕ) * g.1 ^ 2) = 45 - 135 * (c (f * g.1) : ℤ) := by
        have := htr_fP i hi ⟨g.1 ^ 2, by change (g.1 ^ 2) ^ 27 = 1; rw [← pow_mul, mul_comm, pow_mul, g.2, one_pow]⟩
        dsimp only at this
        have hc2' := hc_ij i 2 hi (by decide)
        simp only [Fin.val_two] at hc2'
        rw [this, hc2']
      rw [hj0, hj1, hj2]; ring
    rw [Fin.sum_univ_five, hrow0, hrow_i 1 (by decide), hrow_i 2 (by decide),
      hrow_i 3 (by decide), hrow_i 4 (by decide)] at hm₂
    have hle := hc_le3 (f * g.1)
    have hcfg0 : c (f * g.1) = 0 := by omega
    refine ⟨hcg0, fun i hi => ?_⟩
    have hc1' := hc_ij i 1 hi (by decide)
    simp only [Fin.val_one, pow_one] at hc1'
    rw [hc1', hcfg0]
  -- STEP 3: Every order-9 element g ∈ torsion27 A has ∀ i : Fin 5, c(f^i * g) = c(g)
  have hstep3_eq : ∀ g : torsion27 A, orderOf g.1 = 9 →
      ∀ (i : Fin 5), c (f ^ (i : ℕ) * g.1) = c g.1 := by
    intro g hg9
    have hg_pow9 : g.1 ^ 9 = 1 := by rw [← hg9]; exact pow_orderOf_eq_one g.1
    have hfg45 : (φ (f * g.1)) ^ 45 = 1 := by
      rw [← φ.map_pow, mul_pow, show (45 : ℕ) = 5 * 9 by norm_num, pow_mul, hf5, one_pow,
        mul_comm 5 9, pow_mul, hg_pow9, one_pow, mul_one, φ.map_one]
    let ψ45 := cyclicAutHom (φ (f * g.1)) hfg45
    obtain ⟨m₃, hm₃⟩ := hG.subgroup_neg8_trace_eq_nat ψ45
    have hcard45 : Fintype.card (Multiplicative (ZMod 45)) = 45 := by
      rw [Fintype.card_multiplicative, ZMod.card]
    let e45 : Fin 5 × Fin 9 ≃ Multiplicative (ZMod 45) :=
      Equiv.ofBijective
        (fun p : Fin 5 × Fin 9 =>
          Multiplicative.ofAdd (((36 * (p.1 : ℕ) + 10 * (p.2 : ℕ) : ℕ) : ZMod 45)))
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun _ _ h => crt45_inj (Multiplicative.ofAdd.injective h), by
            rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hcard45]⟩)
    have hcrt45_pow : ∀ (i : Fin 5) (j : Fin 9),
        (f * g.1) ^ (Multiplicative.toAdd (e45 (i, j))).val = f ^ (i : ℕ) * g.1 ^ (j : ℕ) := by
      intro i j
      have hfg_a45 : (f * g.1) ^ 45 = 1 := by
        apply hφ; rw [φ.map_pow, φ.map_one]; exact hfg45
      have hmod45 : ∀ a : ℕ, (f * g.1) ^ (a % 45) = (f * g.1) ^ a := by
        intro a; conv_rhs => rw [← Nat.div_add_mod a 45]
        rw [pow_add, pow_mul, hfg_a45, one_pow, one_mul]
      change (f * g.1) ^ (((36 * (i : ℕ) + 10 * (j : ℕ) : ℕ) : ZMod 45).val) = _
      rw [ZMod.val_natCast, hmod45, mul_pow]
      have hf_part : f ^ (36 * (i : ℕ) + 10 * (j : ℕ)) = f ^ (i : ℕ) := by
        rw [show 36 * (i : ℕ) + 10 * (j : ℕ) = 5 * (7 * (i : ℕ) + 2 * (j : ℕ)) + (i : ℕ) by ring,
          pow_add, pow_mul, hf5, one_pow, one_mul]
      have hg_part : g.1 ^ (36 * (i : ℕ) + 10 * (j : ℕ)) = g.1 ^ (j : ℕ) := by
        rw [show 36 * (i : ℕ) + 10 * (j : ℕ) = 9 * (4 * (i : ℕ) + (j : ℕ)) + (j : ℕ) by ring,
          pow_add, pow_mul, hg_pow9, one_pow, one_mul]
      rw [hf_part, hg_part]
    have hgj_mem : ∀ k : ℕ, g.1 ^ k ∈ torsion27 A := fun k => by
      change (g.1 ^ k) ^ 27 = 1
      rw [← pow_mul, mul_comm, pow_mul, g.2, one_pow]
    have hgj_ne1 : ∀ (j : Fin 9), j ≠ 0 → (⟨g.1 ^ (j : ℕ), hgj_mem j⟩ : torsion27 A) ≠ 1 := by
      intro j hj0 h1
      have hdvd : orderOf g.1 ∣ (j : ℕ) := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val h1)
      rw [hg9] at hdvd
      have := j.isLt
      have : (j : ℕ) ≠ 0 := fun h => hj0 (Fin.ext h)
      omega
    have hg3_ord : orderOf (g.1 ^ 3) = 3 := by
      rw [orderOf_pow' g.1 (by norm_num), hg9]; norm_num
    have hg6_ord : orderOf (g.1 ^ 6) = 3 := by
      rw [orderOf_pow' g.1 (by norm_num), hg9]; norm_num
    have hc_gj_unit : ∀ (j : Fin 9), (j : ℕ) % 3 ≠ 0 → c (g.1 ^ (j : ℕ)) = c g.1 := by
      intro j hj3
      rcases unit9_shift_coprime j hj3 with hcop1 | hcop2
      · exact hc_cop g.1 j hcop1
      · have hshift : g.1 ^ ((j : ℕ) + 9) = g.1 ^ (j : ℕ) := by
          rw [pow_add, hg_pow9, mul_one]
        rw [← hshift]
        exact hc_cop g.1 ((j : ℕ) + 9) hcop2
    have hc_fij_unit : ∀ (i : Fin 5) (j : Fin 9), i ≠ 0 → (j : ℕ) % 3 ≠ 0 →
        c (f ^ (i : ℕ) * g.1 ^ (j : ℕ)) = c (f * g.1) := by
      intro i j hi hj3
      have hpow_eq : f ^ (i : ℕ) * g.1 ^ (j : ℕ) = (f * g.1) ^ (36 * (i : ℕ) + 10 * (j : ℕ)) := by
        rw [mul_pow,
          show 36 * (i : ℕ) + 10 * (j : ℕ) = 5 * (7 * (i : ℕ) + 2 * (j : ℕ)) + (i : ℕ) by ring,
          pow_add, pow_mul, hf5, one_pow, one_mul,
          show 5 * (7 * (i : ℕ) + 2 * (j : ℕ)) + (i : ℕ) =
            9 * (4 * (i : ℕ) + (j : ℕ)) + (j : ℕ) by ring,
          pow_add, pow_mul, hg_pow9, one_pow, one_mul]
      rw [hpow_eq]
      exact hc_cop (f * g.1) (36 * (i : ℕ) + 10 * (j : ℕ)) (crt45_coprime i j hi hj3)
    have hsum45 : (∑ h : Multiplicative (ZMod 45),
        (7 * (a0 (ψ45 h) : ℤ) - (a1 G (ψ45 h) : ℤ) + 50)) =
        ∑ j : Fin 9, ∑ i : Fin 5, trTerm (f ^ (i : ℕ) * g.1 ^ (j : ℕ)) := by
      rw [Finset.sum_comm]
      trans (∑ p : Fin 5 × Fin 9, trTerm (f ^ (p.1 : ℕ) * g.1 ^ (p.2 : ℕ)))
      · symm
        refine Fintype.sum_equiv e45 _ _ fun ⟨i, j⟩ => ?_
        change trTerm (f ^ (i : ℕ) * g.1 ^ (j : ℕ)) =
          7 * (a0 ((φ (f * g.1)) ^ (Multiplicative.toAdd (e45 (i, j))).val) : ℤ) -
          (a1 G ((φ (f * g.1)) ^ (Multiplicative.toAdd (e45 (i, j))).val) : ℤ) + 50
        rw [← φ.map_pow, hcrt45_pow i j]
      · exact Fintype.sum_prod_type _
    rw [hsum45, hcard45] at hm₃
    have hcol0 : (∑ i : Fin 5, trTerm (f ^ (i : ℕ) * g.1 ^ ((0 : Fin 9) : ℕ))) = 21900 := by
      rw [Fin.sum_univ_five]
      simp only [Fin.val_zero, pow_zero, mul_one]
      have h_i : ∀ (i : Fin 5), i ≠ 0 → trTerm (f ^ (i : ℕ)) = -225 := fun i hi => by
        simpa [hcf_i i hi] using htr_fP i hi 1
      rw [htr_1,
        show trTerm (f ^ ((1 : Fin 5) : ℕ)) = -225 from h_i 1 (by decide),
        show trTerm (f ^ ((2 : Fin 5) : ℕ)) = -225 from h_i 2 (by decide),
        show trTerm (f ^ ((3 : Fin 5) : ℕ)) = -225 from h_i 3 (by decide),
        show trTerm (f ^ ((4 : Fin 5) : ℕ)) = -225 from h_i 4 (by decide)]
      norm_num
    have hcol_ord3 : ∀ (j : Fin 9), j ≠ 0 → orderOf (g.1 ^ (j : ℕ)) = 3 →
        (∑ i : Fin 5, trTerm (f ^ (i : ℕ) * g.1 ^ (j : ℕ))) = 300 := by
      intro j hj0 hord3
      obtain ⟨hcgj0, hcfj0⟩ := hstep2 ⟨g.1 ^ (j : ℕ), hgj_mem j⟩ hord3
      rw [Fin.sum_univ_five]
      have hi0 : trTerm (f ^ ((0 : Fin 5) : ℕ) * g.1 ^ (j : ℕ)) = 120 := by
        simp only [Fin.val_zero, pow_zero, one_mul]
        have := htr_P ⟨g.1 ^ (j : ℕ), hgj_mem j⟩ (hgj_ne1 j hj0)
        dsimp only at this
        rw [this, hcgj0]; norm_num
      have hi_nz : ∀ (i : Fin 5), i ≠ 0 → trTerm (f ^ (i : ℕ) * g.1 ^ (j : ℕ)) = 45 := by
        intro i hi
        have := htr_fP i hi ⟨g.1 ^ (j : ℕ), hgj_mem j⟩
        dsimp only at this hcfj0
        rw [this, hcfj0 i hi]; norm_num
      rw [hi0, hi_nz 1 (by decide), hi_nz 2 (by decide), hi_nz 3 (by decide), hi_nz 4 (by decide)]
      norm_num
    have hcol_unit : ∀ (j : Fin 9), j ≠ 0 → (j : ℕ) % 3 ≠ 0 →
        (∑ i : Fin 5, trTerm (f ^ (i : ℕ) * g.1 ^ (j : ℕ))) =
          300 - 135 * (c g.1 : ℤ) - 540 * (c (f * g.1) : ℤ) := by
      intro j hj0 hj3
      rw [Fin.sum_univ_five]
      have hi0 : trTerm (f ^ ((0 : Fin 5) : ℕ) * g.1 ^ (j : ℕ)) = 120 - 135 * (c g.1 : ℤ) := by
        simp only [Fin.val_zero, pow_zero, one_mul]
        have := htr_P ⟨g.1 ^ (j : ℕ), hgj_mem j⟩ (hgj_ne1 j hj0)
        dsimp only at this
        rw [this, hc_gj_unit j hj3]
      have hi_nz : ∀ (i : Fin 5), i ≠ 0 →
          trTerm (f ^ (i : ℕ) * g.1 ^ (j : ℕ)) = 45 - 135 * (c (f * g.1) : ℤ) := by
        intro i hi
        have := htr_fP i hi ⟨g.1 ^ (j : ℕ), hgj_mem j⟩
        dsimp only at this
        rw [this, hc_fij_unit i j hi hj3]
      rw [hi0, hi_nz 1 (by decide), hi_nz 2 (by decide), hi_nz 3 (by decide), hi_nz 4 (by decide)]
      ring
    have hexp9 : (∑ j : Fin 9, ∑ i : Fin 5, trTerm (f ^ (i : ℕ) * g.1 ^ (j : ℕ))) =
        24300 - 810 * (c g.1 : ℤ) - 3240 * (c (f * g.1) : ℤ) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
      simp only [show Fin.succ (0 : Fin 8) = (1 : Fin 9) from rfl,
        show Fin.succ (1 : Fin 8) = (2 : Fin 9) from rfl,
        show Fin.succ (2 : Fin 8) = (3 : Fin 9) from rfl,
        show Fin.succ (3 : Fin 8) = (4 : Fin 9) from rfl,
        show Fin.succ (4 : Fin 8) = (5 : Fin 9) from rfl,
        show Fin.succ (5 : Fin 8) = (6 : Fin 9) from rfl,
        show Fin.succ (6 : Fin 8) = (7 : Fin 9) from rfl,
        show Fin.succ (7 : Fin 8) = (8 : Fin 9) from rfl]
      rw [hcol0,
        hcol_unit 1 (by decide) (by decide),
        hcol_unit 2 (by decide) (by decide),
        hcol_ord3 3 (by decide) hg3_ord,
        hcol_unit 4 (by decide) (by decide),
        hcol_unit 5 (by decide) (by decide),
        hcol_ord3 6 (by decide) hg6_ord,
        hcol_unit 7 (by decide) (by decide),
        hcol_unit 8 (by decide) (by decide)]
      ring
    rw [hexp9] at hm₃
    have hle_g := hc_le3 g.1
    have hle_fg := hc_le3 (f * g.1)
    have hcfg_eq : c (f * g.1) = c g.1 := by omega
    intro i
    by_cases hi : i = 0
    · subst hi; simp
    · have hc1' := hc_fij_unit i 1 hi (by decide)
      simp only [Fin.val_one, pow_one] at hc1'
      rw [hc1', hcfg_eq]
  -- Deduce W₉ ∈ {0, 30} for the total c-weight over all order-9 elements of torsion27 A
  let eA : Fin 5 × torsion27 A ≃ A := Equiv.ofBijective _ hbij
  have hsum_c_prod : (∑ g : torsion27 A, ∑ i : Fin 5, c (f ^ (i : ℕ) * g.1)) = ∑ a : A, c a := by
    rw [Finset.sum_comm]
    trans (∑ p : Fin 5 × torsion27 A, c (f ^ (p.1 : ℕ) * p.2.1))
    · exact (Fintype.sum_prod_type (fun p : Fin 5 × torsion27 A => c (f ^ (p.1 : ℕ) * p.2.1))).symm
    · exact Fintype.sum_equiv eA _ _ fun _ => rfl
  let rowC : torsion27 A → ℕ := fun g => ∑ i : Fin 5, c (f ^ (i : ℕ) * g.1)
  have hrowC_1 : rowC 1 = 8 := by
    dsimp only [rowC]
    rw [Fin.sum_univ_five]
    simp only [Subgroup.coe_one, mul_one, Fin.val_zero, pow_zero]
    rw [hc1, hcf_i 1 (by decide), hcf_i 2 (by decide), hcf_i 3 (by decide), hcf_i 4 (by decide)]
  have hrowC_3 : ∀ g : torsion27 A, orderOf g.1 = 3 → rowC g = 0 := by
    intro g hg3
    obtain ⟨h0, hnz⟩ := hstep2 g hg3
    dsimp only [rowC]
    rw [Fin.sum_univ_five]
    simp only [Fin.val_zero, pow_zero, one_mul]
    rw [h0, hnz 1 (by decide), hnz 2 (by decide), hnz 3 (by decide), hnz 4 (by decide)]
  have hrowC_9 : ∀ g : torsion27 A, orderOf g.1 = 9 → rowC g = 5 * c g.1 := by
    intro g hg9
    dsimp only [rowC]
    have hconst : ∀ i ∈ (Finset.univ : Finset (Fin 5)), c (f ^ (i : ℕ) * g.1) = c g.1 :=
      fun i _ => hstep3_eq g hg9 i
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  let S₉ : Finset (torsion27 A) := Finset.univ.filter fun g => orderOf g.1 = 9
  let units9 : Finset ℕ := {1, 2, 4, 5, 7, 8}
  let genSet9 : torsion27 A → Finset (torsion27 A) := fun g => units9.image (fun b => g ^ b)
  have hgen9_props : ∀ g ∈ S₉,
      genSet9 g ⊆ S₉ ∧ (genSet9 g).card = 6 ∧ ∀ h ∈ genSet9 g, c h.1 = c g.1 := by
    intro g hgS
    have hg9 : orderOf g.1 = 9 := (Finset.mem_filter.mp hgS).2
    have hg_ord : orderOf g = 9 := by rw [← Subgroup.orderOf_coe, hg9]
    have hg_pow9 : g.1 ^ 9 = 1 := by rw [← hg9]; exact pow_orderOf_eq_one g.1
    refine ⟨?_, ?_, ?_⟩
    · intro h hh
      rcases Finset.mem_image.mp hh with ⟨b, hb, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change orderOf (g.1 ^ b) = 9
      simp only [units9, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · rw [orderOf_pow' g.1 (by norm_num), hg9]; norm_num
    · have hinj : Set.InjOn (fun b : ℕ => g ^ b) (units9 : Set ℕ) := by
        intro b₁ hb₁ b₂ hb₂ heq
        have hb₁' : b₁ < 9 := by
          simp only [units9, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hb₁
          omega
        have hb₂' : b₂ < 9 := by
          simp only [units9, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hb₂
          omega
        by_contra hne
        wlog hlt : b₁ < b₂ generalizing b₁ b₂
        · exact this hb₂ hb₁ heq.symm hb₂' hb₁' (Ne.symm hne) (by omega)
        have heq' : g ^ b₁ = g ^ b₂ := heq
        have hmul := congrArg (fun x => (g ^ b₁)⁻¹ * x) heq'
        have hsub : g ^ (b₂ - b₁) = 1 := by
          have hb2 : b₂ = b₁ + (b₂ - b₁) := (Nat.add_sub_of_le (le_of_lt hlt)).symm
          rw [hb2, pow_add] at hmul
          simpa using hmul.symm
        have hdvd := orderOf_dvd_of_pow_eq_one hsub
        rw [hg_ord] at hdvd
        omega
      rw [Finset.card_image_of_injOn hinj]
      decide
    · intro h hh
      rcases Finset.mem_image.mp hh with ⟨b, hb, rfl⟩
      change c (g.1 ^ b) = c g.1
      have hlt9 : b < 9 ∧ b % 3 ≠ 0 := by
        simp only [units9, Finset.mem_insert, Finset.mem_singleton] at hb
        omega
      rcases unit9_shift_coprime ⟨b, hlt9.1⟩ hlt9.2 with hcop1 | hcop2
      · exact hc_cop g.1 b hcop1
      · have hshift : g.1 ^ (b + 9) = g.1 ^ b := by rw [pow_add, hg_pow9, mul_one]
        rw [← hshift]
        exact hc_cop g.1 (b + 9) hcop2
  have hW9_cases : (∑ g ∈ S₉, rowC g) = 0 ∨ (∑ g ∈ S₉, rowC g) = 30 := by
    by_cases hex : ∃ g₀ ∈ S₉, 0 < c g₀.1
    · right
      rcases hex with ⟨g₀, hg₀S, hg₀_pos⟩
      obtain ⟨hsub₀, hcard₀, hconst₀⟩ := hgen9_props g₀ hg₀S
      have h1_notin_S₉ : (1 : torsion27 A) ∉ S₉ := by
        simp [S₉]
      have h1_notin₀ : (1 : torsion27 A) ∉ genSet9 g₀ := fun h => h1_notin_S₉ (hsub₀ h)
      have hsum_gen0 : (∑ g ∈ genSet9 g₀, rowC g) = 30 * c g₀.1 := by
        have hterm : ∀ g ∈ genSet9 g₀, rowC g = 5 * c g₀.1 := by
          intro g hg
          rw [hrowC_9 g (Finset.mem_filter.mp (hsub₀ hg)).2, hconst₀ g hg]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard₀, smul_eq_mul]
        ring
      have hbudget0 : 8 + 30 * c g₀.1 ≤ 48 := by
        have hle_univ : (∑ g ∈ insert (1 : torsion27 A) (genSet9 g₀), rowC g) ≤
            ∑ g : torsion27 A, rowC g :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        rw [Finset.sum_insert h1_notin₀, hrowC_1, hsum_gen0, hsum_c_prod] at hle_univ
        exact le_trans hle_univ hc_sum_le
      have hcg₀_1 : c g₀.1 = 1 := by omega
      have hrest_zero : ∀ g₁ ∈ S₉ \ genSet9 g₀, c g₁.1 = 0 := by
        intro g₁ hg₁
        rw [Finset.mem_sdiff] at hg₁
        by_contra hne0
        have hg₁_pos : 0 < c g₁.1 := Nat.pos_of_ne_zero hne0
        obtain ⟨hsub₁, hcard₁, hconst₁⟩ := hgen9_props g₁ hg₁.1
        have hdisj01 : Disjoint (genSet9 g₀) (genSet9 g₁) := by
          rw [Finset.disjoint_left]
          intro h hh0 hh1
          rcases Finset.mem_image.mp hh0 with ⟨b₀, hb₀, rfl⟩
          rcases Finset.mem_image.mp hh1 with ⟨b₁, hb₁, heq⟩
          obtain ⟨inv₁, _, hinv_mod, hprod_mem⟩ := unit9_inv_exists b₁ hb₁ b₀ hb₀
          have hg₀9 : g₀ ^ 9 = 1 := by
            ext; change g₀.1 ^ 9 = 1
            rw [← (Finset.mem_filter.mp hg₀S).2]; exact pow_orderOf_eq_one g₀.1
          have hg₁9 : g₁ ^ 9 = 1 := by
            ext; change g₁.1 ^ 9 = 1
            rw [← (Finset.mem_filter.mp hg₁.1).2]; exact pow_orderOf_eq_one g₁.1
          have hmod9_eq : ∀ (x : torsion27 A), x ^ 9 = 1 → ∀ m : ℕ, x ^ (m % 9) = x ^ m := by
            intro x hx9 m
            conv_rhs => rw [← Nat.div_add_mod m 9]
            rw [pow_add, pow_mul, hx9, one_pow, one_mul]
          have hpow_inv := congrArg (fun x => x ^ inv₁) heq
          rw [← pow_mul, ← pow_mul, ← hmod9_eq g₁ hg₁9 (b₁ * inv₁), hinv_mod, pow_one,
            ← hmod9_eq g₀ hg₀9 (b₀ * inv₁)] at hpow_inv
          apply hg₁.2
          rw [hpow_inv]
          exact Finset.mem_image.mpr ⟨(b₀ * inv₁) % 9, hprod_mem, rfl⟩
        have h1_notin01 : (1 : torsion27 A) ∉ (genSet9 g₀ ∪ genSet9 g₁) := by
          rw [Finset.mem_union]; push Not
          exact ⟨h1_notin₀, fun h => h1_notin_S₉ (hsub₁ h)⟩
        have hsum_gen1 : (∑ g ∈ genSet9 g₁, rowC g) = 30 * c g₁.1 := by
          have hterm : ∀ g ∈ genSet9 g₁, rowC g = 5 * c g₁.1 := by
            intro g hg
            rw [hrowC_9 g (Finset.mem_filter.mp (hsub₁ hg)).2, hconst₁ g hg]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard₁, smul_eq_mul]
          ring
        have hle_univ : (∑ g ∈ insert (1 : torsion27 A) (genSet9 g₀ ∪ genSet9 g₁), rowC g) ≤
            ∑ g : torsion27 A, rowC g :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        rw [Finset.sum_insert h1_notin01, Finset.sum_union hdisj01, hrowC_1, hsum_gen0,
          hsum_gen1, hsum_c_prod] at hle_univ
        have htot := le_trans hle_univ hc_sum_le
        omega
      have hsplit9 : S₉ = genSet9 g₀ ∪ (S₉ \ genSet9 g₀) :=
        (Finset.union_sdiff_of_subset hsub₀).symm
      rw [hsplit9, Finset.sum_union Finset.disjoint_sdiff, hsum_gen0, hcg₀_1]
      have hzero_sdiff : (∑ g ∈ S₉ \ genSet9 g₀, rowC g) = 0 := by
        refine Finset.sum_eq_zero fun g hg => ?_
        rw [hrowC_9 g (Finset.mem_filter.mp (Finset.mem_sdiff.mp hg).1).2, hrest_zero g hg, mul_zero]
      rw [hzero_sdiff]
    · left
      push Not at hex
      refine Finset.sum_eq_zero fun g hg => ?_
      have h0 : c g.1 = 0 := Nat.le_zero.mp (hex g hg)
      rw [hrowC_9 g (Finset.mem_filter.mp hg).2, h0, mul_zero]
  -- STEP 4: Partition torsion27 A \ {1} into S₃ ∪ S₉ ∪ S₂₇ and evaluate full trace on A
  let S₃ : Finset (torsion27 A) := Finset.univ.filter fun g => orderOf g.1 = 3
  let S₂₇ : Finset (torsion27 A) := Finset.univ.filter fun g => orderOf g.1 = 27
  have hP_non1_part : (Finset.univ.erase (1 : torsion27 A)) = S₃ ∪ (S₉ ∪ S₂₇) := by
    ext g
    simp only [S₃, S₉, S₂₇, Finset.mem_erase, Finset.mem_univ, true_and, and_true,
      Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hg1 => ?_, ?_⟩
    · have hgA1 : g.1 ≠ 1 := fun h => hg1 (Subtype.ext h)
      have hdvd : orderOf g.1 ∣ 3 ^ 3 := by
        simpa using orderOf_dvd_of_pow_eq_one g.2
      rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hdvd with ⟨k, hk_le, hgk⟩
      have hne_ord1 : orderOf g.1 ≠ 1 := fun h => hgA1 (orderOf_eq_one_iff.mp h)
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl
      · exact False.elim (hne_ord1 (by simpa using hgk))
      · exact Or.inl (by simpa using hgk)
      · exact Or.inr (Or.inl (by norm_num at hgk; rwa [Subgroup.orderOf_coe]))
      · exact Or.inr (Or.inr (by norm_num at hgk; rwa [Subgroup.orderOf_coe]))
    · rintro (h3 | h9 | h27) h1
      · subst h1; simp at h3
      · subst h1; simp at h9
      · subst h1; simp at h27
  have hdisj_3_927 : Disjoint S₃ (S₉ ∪ S₂₇) := by
    rw [Finset.disjoint_left]
    intro g h3 h927
    rw [Finset.mem_union] at h927
    have o3 := (Finset.mem_filter.mp h3).2
    rcases h927 with h9 | h27
    · have o9 := (Finset.mem_filter.mp h9).2; omega
    · have o27 := (Finset.mem_filter.mp h27).2; omega
  have hdisj_9_27 : Disjoint S₉ S₂₇ := by
    rw [Finset.disjoint_left]
    intro g h9 h27
    have o9 := (Finset.mem_filter.mp h9).2
    have o27 := (Finset.mem_filter.mp h27).2
    omega
  let W : ℕ := ∑ g ∈ Finset.univ.erase (1 : torsion27 A), rowC g
  have hW_split : W = (∑ g ∈ S₉, rowC g) + (∑ g ∈ S₂₇, rowC g) := by
    dsimp only [W]
    rw [hP_non1_part, Finset.sum_union hdisj_3_927, Finset.sum_union hdisj_9_27]
    have h0 : (∑ g ∈ S₃, rowC g) = 0 := Finset.sum_eq_zero fun g hg =>
      hrowC_3 g (Finset.mem_filter.mp hg).2
    rw [h0, zero_add]
  have hW_budget : 8 + W ≤ 48 := by
    have h1 : (∑ g : torsion27 A, rowC g) = rowC 1 + W := by
      rw [← Finset.add_sum_erase Finset.univ rowC (Finset.mem_univ (1 : torsion27 A))]
    rw [hrowC_1, hsum_c_prod] at h1
    omega
  -- Show W ∈ {0, 18, 30, 36}
  have hW_four_cases : W = 0 ∨ W = 18 ∨ W = 30 ∨ W = 36 := by
    by_cases hS27_ne : S₂₇.Nonempty
    · rcases hS27_ne with ⟨z, hzS⟩
      have hz27 : orderOf z.1 = 27 := (Finset.mem_filter.mp hzS).2
      have hz_ord : orderOf z = 27 := by rw [← Subgroup.orderOf_coe, hz27]
      have hz_pow_inj : Function.Injective (fun j : Fin 27 => z ^ (j : ℕ)) := by
        intro j₁ j₂ heq
        change z ^ (j₁ : ℕ) = z ^ (j₂ : ℕ) at heq
        by_contra hne
        wlog hlt : (j₁ : ℕ) < (j₂ : ℕ) generalizing j₁ j₂
        · exact this heq.symm (Ne.symm hne) (Nat.lt_of_le_of_ne (not_lt.mp hlt)
            (fun h => hne (Fin.ext h.symm)))
        have hmul := congrArg (fun x => (z ^ (j₁ : ℕ))⁻¹ * x) heq
        have hsub : z ^ ((j₂ : ℕ) - (j₁ : ℕ)) = 1 := by
          have hj2 : (j₂ : ℕ) = (j₁ : ℕ) + ((j₂ : ℕ) - (j₁ : ℕ)) :=
            (Nat.add_sub_of_le (le_of_lt hlt)).symm
          rw [hj2, pow_add] at hmul
          simpa using hmul.symm
        have hdvd := orderOf_dvd_of_pow_eq_one hsub
        rw [hz_ord] at hdvd
        have := j₂.isLt
        omega
      have hz_pow_bij : Function.Bijective (fun j : Fin 27 => z ^ (j : ℕ)) :=
        (Fintype.bijective_iff_injective_and_card _).mpr
          ⟨hz_pow_inj, by rw [Fintype.card_fin, hP_card]⟩
      let units27 : Finset (Fin 27) := Finset.univ.filter fun j : Fin 27 => (j : ℕ) % 3 ≠ 0
      have hunits27_card : units27.card = 18 := by decide
      have hS27_eq : S₂₇ = units27.image (fun j : Fin 27 => z ^ (j : ℕ)) := by
        ext g
        obtain ⟨j, rfl⟩ := hz_pow_bij.2 g
        simp only [S₂₇, units27, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        refine ⟨fun hord => ⟨j, ?_, rfl⟩, ?_⟩
        · intro hmod0
          change orderOf (z.1 ^ (j : ℕ)) = 27 at hord
          by_cases hj0 : (j : ℕ) = 0
          · simp [hj0] at hord
          · rw [orderOf_pow' z.1 hj0, hz27] at hord
            have h3 : 3 ∣ Nat.gcd 27 (j : ℕ) := Nat.dvd_gcd (by norm_num) (Nat.dvd_of_mod_eq_zero hmod0)
            rcases h3 with ⟨q, hq⟩
            have hpos_g : 0 < Nat.gcd 27 (j : ℕ) := Nat.gcd_pos_of_pos_left _ (by norm_num)
            have : 3 ≤ Nat.gcd 27 (j : ℕ) := by omega
            have : 27 / Nat.gcd 27 (j : ℕ) ≤ 9 := Nat.div_le_div_left this (by omega)
            omega
        · rintro ⟨j', hj'3, heq⟩
          have hj_eq : j' = j := hz_pow_inj heq
          subst hj_eq
          change orderOf (z.1 ^ (j' : ℕ)) = 27
          have hj'0 : (j' : ℕ) ≠ 0 := by omega
          rw [orderOf_pow' z.1 hj'0, hz27]
          have hcop3 : Nat.Coprime 3 (j' : ℕ) :=
            (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (fun hd => hj'3 (Nat.mod_eq_zero_of_dvd hd))
          have hcop27 : Nat.Coprime 27 (j' : ℕ) := by
            simpa using hcop3.pow_left 3
          rw [hcop27.gcd_eq_one, Nat.div_one]
      have hrow_z : ∀ j ∈ units27, rowC (z ^ (j : ℕ)) = c z.1 + 4 * c (f * z.1) := by
        intro j hj
        have hj3 : (j : ℕ) % 3 ≠ 0 := (Finset.mem_filter.mp hj).2
        have hcz : c (z.1 ^ (j : ℕ)) = c z.1 := by
          rcases unit27_shift_coprime j hj3 with hcop1 | hcop2
          · exact hc_cop z.1 j hcop1
          · have hshift : z.1 ^ ((j : ℕ) + 27) = z.1 ^ (j : ℕ) := by
              rw [pow_add, z.2, mul_one]
            rw [← hshift]
            exact hc_cop z.1 ((j : ℕ) + 27) hcop2
        have hcfz : ∀ (i : Fin 5), i ≠ 0 → c (f ^ (i : ℕ) * z.1 ^ (j : ℕ)) = c (f * z.1) := by
          intro i hi
          have hpow_eq : f ^ (i : ℕ) * z.1 ^ (j : ℕ) =
              (f * z.1) ^ (81 * (i : ℕ) + 55 * (j : ℕ)) := by
            rw [mul_pow,
              show 81 * (i : ℕ) + 55 * (j : ℕ) =
                5 * (16 * (i : ℕ) + 11 * (j : ℕ)) + (i : ℕ) by ring,
              pow_add, pow_mul, hf5, one_pow, one_mul,
              show 5 * (16 * (i : ℕ) + 11 * (j : ℕ)) + (i : ℕ) =
                27 * (3 * (i : ℕ) + 2 * (j : ℕ)) + (j : ℕ) by ring,
              pow_add, pow_mul, z.2, one_pow, one_mul]
          rw [hpow_eq]
          exact hc_cop (f * z.1) (81 * (i : ℕ) + 55 * (j : ℕ)) (crt135_coprime i j hi hj3)
        dsimp only [rowC]
        change (∑ i : Fin 5, c (f ^ (i : ℕ) * z.1 ^ (j : ℕ))) = _
        rw [Fin.sum_univ_five]
        simp only [Fin.val_zero, pow_zero, one_mul]
        rw [hcz, hcfz 1 (by decide), hcfz 2 (by decide), hcfz 3 (by decide), hcfz 4 (by decide)]
        omega
      have hW27_val : (∑ g ∈ S₂₇, rowC g) = 18 * c z.1 + 72 * c (f * z.1) := by
        rw [hS27_eq, Finset.sum_image (fun j₁ _ j₂ _ h => hz_pow_inj h),
          Finset.sum_congr rfl hrow_z, Finset.sum_const, hunits27_card, smul_eq_mul]
        ring
      rw [hW27_val] at hW_split
      rcases hW9_cases with h9_0 | h9_30 <;> omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS27_ne, Finset.sum_empty, add_zero] at hW_split
      rcases hW9_cases with h9_0 | h9_30 <;> omega
  -- Final trace sum over the entire group A (|A| = 135)
  obtain ⟨m_A, hm_A⟩ := hG.subgroup_neg8_trace_eq_nat φ
  rw [hA] at hm_A
  have hsumA_prod : (∑ a : A, trTerm a) =
      ∑ g : torsion27 A, ∑ i : Fin 5, trTerm (f ^ (i : ℕ) * g.1) := by
    symm
    rw [Finset.sum_comm]
    trans (∑ p : Fin 5 × torsion27 A, trTerm (f ^ (p.1 : ℕ) * p.2.1))
    · exact (Fintype.sum_prod_type (fun p : Fin 5 × torsion27 A => trTerm (f ^ (p.1 : ℕ) * p.2.1))).symm
    · exact Fintype.sum_equiv eA _ _ fun _ => rfl
  change (∑ a : A, trTerm a) = 15 * 135 * (m_A : ℤ) at hm_A
  rw [hsumA_prod, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : torsion27 A))] at hm_A
  have htr_row1 : (∑ i : Fin 5, trTerm (f ^ (i : ℕ) * (1 : torsion27 A).1)) = 21900 := by
    rw [Fin.sum_univ_five]
    simp only [Subgroup.coe_one, mul_one, Fin.val_zero, pow_zero]
    have h_i : ∀ (i : Fin 5), i ≠ 0 → trTerm (f ^ (i : ℕ)) = -225 := fun i hi => by
      simpa [hcf_i i hi] using htr_fP i hi 1
    rw [htr_1, h_i 1 (by decide), h_i 2 (by decide), h_i 3 (by decide), h_i 4 (by decide)]
    norm_num
  have htr_row_non1 : ∀ g ∈ Finset.univ.erase (1 : torsion27 A),
      (∑ i : Fin 5, trTerm (f ^ (i : ℕ) * g.1)) = 300 - 135 * (rowC g : ℤ) := by
    intro g hg
    have hg1 : g ≠ 1 := Finset.ne_of_mem_erase hg
    dsimp only [rowC]
    rw [Fin.sum_univ_five, Fin.sum_univ_five]
    simp only [Fin.val_zero, pow_zero, one_mul]
    rw [htr_P g hg1, htr_fP 1 (by decide) g, htr_fP 2 (by decide) g,
      htr_fP 3 (by decide) g, htr_fP 4 (by decide) g]
    push_cast; ring
  have herase_card : (Finset.univ.erase (1 : torsion27 A)).card = 26 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hP_card]
  have htr_non1_sum : (∑ g ∈ Finset.univ.erase (1 : torsion27 A),
      ∑ i : Fin 5, trTerm (f ^ (i : ℕ) * g.1)) = 7800 - 135 * (W : ℤ) := by
    rw [Finset.sum_congr rfl htr_row_non1, Finset.sum_sub_distrib, Finset.sum_const,
      herase_card, nsmul_eq_mul, ← Finset.mul_sum]
    have hW_cast : (∑ x ∈ Finset.univ.erase (1 : torsion27 A), (rowC x : ℤ)) = (W : ℤ) := by
      dsimp only [W]; push_cast; rfl
    rw [hW_cast]
    ring
  rw [htr_row1, htr_non1_sum] at hm_A
  rcases hW_four_cases with hW | hW | hW | hW <;> omega

/-- **No Automorphism of Order 135**: no automorphism of a degree-57 Moore graph has
order `135`. -/
theorem IsMooreGraph.orderOf_aut_ne_135 (hG : IsMooreGraph G 57) (g : G ≃g G) :
    orderOf g ≠ 135 := by
  intro hg135
  have hg_pow : g ^ 135 = 1 := by rw [← hg135]; exact pow_orderOf_eq_one g
  let ψ : Multiplicative (ZMod 135) →* (G ≃g G) := cyclicAutHom g hg_pow
  have hψ_inj : Function.Injective ψ := by
    intro x y hxy
    change g ^ (Multiplicative.toAdd x).val = g ^ (Multiplicative.toAdd y).val at hxy
    have hx_lt : (Multiplicative.toAdd x).val < 135 := ZMod.val_lt _
    have hy_lt : (Multiplicative.toAdd y).val < 135 := ZMod.val_lt _
    by_contra hne
    have hval_ne : (Multiplicative.toAdd x).val ≠ (Multiplicative.toAdd y).val := by
      intro hv
      apply hne
      exact Multiplicative.toAdd.injective (ZMod.val_injective 135 hv)
    wlog hlt : (Multiplicative.toAdd x).val < (Multiplicative.toAdd y).val generalizing x y
    · exact this hxy.symm hy_lt hx_lt (Ne.symm hne) hval_ne.symm (by omega)
    have hmul := congrArg (fun z => (g ^ (Multiplicative.toAdd x).val)⁻¹ * z) hxy
    have hsub : g ^ ((Multiplicative.toAdd y).val - (Multiplicative.toAdd x).val) = 1 := by
      have hy_eq : (Multiplicative.toAdd y).val =
          (Multiplicative.toAdd x).val +
            ((Multiplicative.toAdd y).val - (Multiplicative.toAdd x).val) :=
        (Nat.add_sub_of_le (le_of_lt hlt)).symm
      rw [hy_eq, pow_add] at hmul
      simpa using hmul.symm
    have hdvd := orderOf_dvd_of_pow_eq_one hsub
    rw [hg135] at hdvd
    omega
  have hcard135 : Fintype.card (Multiplicative (ZMod 135)) = 135 := by
    rw [Fintype.card_multiplicative, ZMod.card]
  exact hG.no_commGroup_card_135_injective hcard135 ψ hψ_inj

end WithGraph

end RegularOrbitsAndElimination

end TruthMines.Results.MooreGraphDegree57
