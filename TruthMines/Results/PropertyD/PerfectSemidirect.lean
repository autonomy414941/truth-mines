module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Data.ZMod.Basic
public import TruthMines.Results.PropertyD.Defs

/-!
# Infinite Family of Centerless Non-Semisimple Perfect Groups with Property D

Addressing Problem 7.3 of Angsuman Das, *Finite groups with no two normal subgroups of the same
order*, `arXiv:2611.36043v1` (2026):

For every odd integer `n ≥ 5`, let `V_n = { v : Fin n → ZMod 2 | ∑ i, v i = 0 }` be the
`(n - 1)`-dimensional deleted permutation module over `𝔽₂`, and form the semidirect product
`G_n = V_n ⋊ A_n` with the natural coordinate-permutation action of `A_n`.

We prove that for every odd `n ≥ 5`:
1. `V_n` is a minimal normal (irreducible `𝔽₂[A_n]`-)subgroup of `G_n` of order `2^(n - 1)`.
2. The normal subgroups of `G_n` are exactly `⊥`, `V_n`, and `⊤`.
3. `G_n` has order `2^(n - 1) * (n! / 2)` (smallest instance: `n = 5`, order `960`), satisfies
   `HasPropertyD G_n`, is perfect (`commutator G_n = ⊤`), is centerless (`Subgroup.center G_n = ⊥`),
   and possesses a nontrivial abelian normal subgroup `V_n` (hence is non-semisimple and lies
   strictly outside all central extensions of direct products of finite non-abelian simple groups).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.PropertyD

section PermModule

private theorem zmod2_neg (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Coordinate-sum homomorphism `(Fin n → ZMod 2) →+ ZMod 2`. -/
def permSumHom (n : ℕ) : (Fin n → ZMod 2) →+ ZMod 2 where
  toFun v := ∑ i : Fin n, v i
  map_zero' := by simp
  map_add' u v := by simp [Finset.sum_add_distrib]

/-- The deleted permutation module `{ v : Fin n → ZMod 2 | ∑ i, v i = 0 }`, written
multiplicatively for `SemidirectProduct`. -/
abbrev PermMod (n : ℕ) := Multiplicative (permSumHom n).ker

/-- Underlying function `Fin n → ZMod 2` of an element of `PermMod n`. -/
def permModFun {n : ℕ} (v : PermMod n) : Fin n → ZMod 2 :=
  (Multiplicative.toAdd v).1

@[ext]
theorem permMod_ext {n : ℕ} {u v : PermMod n}
    (h : ∀ i, permModFun u i = permModFun v i) : u = v := by
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  funext i
  exact h i

@[simp]
theorem permModFun_one {n : ℕ} (i : Fin n) : permModFun (1 : PermMod n) i = 0 := rfl

@[simp]
theorem permModFun_mul {n : ℕ} (u v : PermMod n) (i : Fin n) :
    permModFun (u * v) i = permModFun u i + permModFun v i := rfl

@[simp]
theorem permModFun_inv {n : ℕ} (u : PermMod n) (i : Fin n) :
    permModFun u⁻¹ i = permModFun u i := by
  change -permModFun u i = permModFun u i
  exact zmod2_neg (permModFun u i)

theorem permModFun_sum {n : ℕ} (u : PermMod n) : ∑ i : Fin n, permModFun u i = 0 :=
  (Multiplicative.toAdd u).2

/-- Weight-2 vector `e_a + e_b` in `PermMod n` for distinct `a ≠ b`. -/
def weightTwo {n : ℕ} (a b : Fin n) (_hab : a ≠ b) : PermMod n :=
  Multiplicative.ofAdd ⟨fun i => (if i = a then 1 else 0) + (if i = b then 1 else 0), by
    change ∑ i : Fin n, ((if i = a then (1 : ZMod 2) else 0) + (if i = b then 1 else 0)) = 0
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
    decide⟩

@[simp]
theorem permModFun_weightTwo {n : ℕ} (a b : Fin n) (hab : a ≠ b) (i : Fin n) :
    permModFun (weightTwo a b hab) i = (if i = a then 1 else 0) + (if i = b then 1 else 0) := rfl

/-- Coordinate-permutation action of `alternatingGroup (Fin n)` on `PermMod n`. -/
def permAction (n : ℕ) : alternatingGroup (Fin n) →* MulAut (PermMod n) where
  toFun σ :=
    { toFun := fun v => Multiplicative.ofAdd ⟨fun i => permModFun v (σ.1⁻¹ i), by
        change ∑ i : Fin n, permModFun v (σ.1⁻¹ i) = 0
        rw [Equiv.sum_comp (σ.1⁻¹) (permModFun v)]
        exact permModFun_sum v⟩
      invFun := fun v => Multiplicative.ofAdd ⟨fun i => permModFun v (σ.1 i), by
        change ∑ i : Fin n, permModFun v (σ.1 i) = 0
        rw [Equiv.sum_comp σ.1 (permModFun v)]
        exact permModFun_sum v⟩
      left_inv := fun v => by
        ext i
        change permModFun v (σ.1⁻¹ (σ.1 i)) = permModFun v i
        simp
      right_inv := fun v => by
        ext i
        change permModFun v (σ.1 (σ.1⁻¹ i)) = permModFun v i
        simp
      map_mul' := fun u v => by
        ext i
        rfl }
  map_one' := by
    ext v i
    rfl
  map_mul' := fun σ τ => by
    ext v i
    change permModFun v ((σ.1 * τ.1)⁻¹ i) = permModFun v (τ.1⁻¹ (σ.1⁻¹ i))
    rw [mul_inv_rev]
    rfl

@[simp]
theorem permModFun_permAction {n : ℕ} (σ : alternatingGroup (Fin n)) (v : PermMod n) (i : Fin n) :
    permModFun (permAction n σ v) i = permModFun v (σ.1⁻¹ i) := rfl

theorem permAction_weightTwo {n : ℕ} (σ : alternatingGroup (Fin n))
    (a b : Fin n) (hab : a ≠ b) :
    permAction n σ (weightTwo a b hab) =
      weightTwo (σ.1 a) (σ.1 b) (σ.1.injective.ne hab) := by
  ext i
  simp only [permModFun_permAction, permModFun_weightTwo]
  have h1 : σ.1.symm i = a ↔ i = σ.1 a := Equiv.symm_apply_eq σ.1
  have h2 : σ.1.symm i = b ↔ i = σ.1 b := Equiv.symm_apply_eq σ.1
  change (if σ.1.symm i = a then (1 : ZMod 2) else 0) +
      (if σ.1.symm i = b then 1 else 0) =
      (if i = σ.1 a then 1 else 0) + (if i = σ.1 b then 1 else 0)
  rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]

theorem card_permMod {n : ℕ} (hn : 1 ≤ n) : Nat.card (PermMod n) = 2 ^ (n - 1) := by
  have hsurj : Function.Surjective (permSumHom n) := by
    intro z
    refine ⟨Pi.single ⟨0, by omega⟩ z, ?_⟩
    change ∑ i : Fin n, Pi.single (⟨0, by omega⟩ : Fin n) z i = z
    simp
  have hquot : ((Fin n → ZMod 2) ⧸ (permSumHom n).ker) ≃+ ZMod 2 :=
    QuotientAddGroup.quotientKerEquivOfSurjective (permSumHom n) hsurj
  have hcard_mul : Nat.card ((permSumHom n).ker) * Nat.card ((Fin n → ZMod 2) ⧸ (permSumHom n).ker) =
      Nat.card (Fin n → ZMod 2) := by
    rw [← AddSubgroup.index_eq_card]
    exact AddSubgroup.card_mul_index (permSumHom n).ker
  have hcard_q : Nat.card ((Fin n → ZMod 2) ⧸ (permSumHom n).ker) = 2 := by
    rw [Nat.card_congr hquot.toEquiv, Nat.card_zmod]
  have hcard_dom : Nat.card (Fin n → ZMod 2) = 2 ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [hcard_q, hcard_dom] at hcard_mul
  have hpow : 2 ^ n = 2 ^ (n - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  rw [hpow] at hcard_mul
  have hk : Nat.card (permSumHom n).ker = 2 ^ (n - 1) :=
    Nat.eq_of_mul_eq_mul_right (by omega) hcard_mul
  simpa [PermMod] using hk

private theorem exists_three_distinct_ne {n : ℕ} (hn : 5 ≤ n) (x y : Fin n) :
    ∃ u v : Fin n, u ≠ v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y := by
  have hcard_s : ((Finset.univ : Finset (Fin n)) \ {x, y}).card ≥ 3 := by
    have h1 : ({x, y} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    have h2 : ((Finset.univ : Finset (Fin n)) \ {x, y}).card + ({x, y} : Finset (Fin n)).card =
        (Finset.univ : Finset (Fin n)).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ : Finset (Fin n)) \ {x, y}).card)
  have hcard_s2 : (((Finset.univ : Finset (Fin n)) \ {x, y}).erase u).card ≥ 2 := by
    rw [Finset.card_erase_of_mem hu]
    omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (((Finset.univ : Finset (Fin n)) \ {x, y}).erase u).card)
  have hv_ne : v ≠ u := (Finset.mem_erase.mp hv).1
  have hv_s : v ∈ (Finset.univ : Finset (Fin n)) \ {x, y} := (Finset.mem_erase.mp hv).2
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hu hv_s
  exact ⟨u, v, hv_ne.symm, hu.1, hu.2, hv_s.1, hv_s.2⟩

/-- `A_n` acts 2-transitively on `Fin n` for `n ≥ 5`. -/
private theorem exists_alt_map_pair {n : ℕ} (hn : 5 ≤ n)
    (a b x y : Fin n) (hab : a ≠ b) (hxy : x ≠ y) :
    ∃ σ : alternatingGroup (Fin n), σ.1 a = x ∧ σ.1 b = y := by
  let τ1 : Equiv.Perm (Fin n) := Equiv.swap a x
  have hb' : τ1 b ≠ x := by
    intro h
    have : b = a := τ1.injective (by simpa [τ1] using h)
    exact hab this.symm
  let τ : Equiv.Perm (Fin n) := Equiv.swap (τ1 b) y * τ1
  have hτa : τ a = x := by
    change Equiv.swap (τ1 b) y (τ1 a) = x
    have ha1 : τ1 a = x := Equiv.swap_apply_left a x
    rw [ha1, Equiv.swap_apply_of_ne_of_ne hb'.symm hxy]
  have hτb : τ b = y := by
    change Equiv.swap (τ1 b) y (τ1 b) = y
    exact Equiv.swap_apply_left (τ1 b) y
  by_cases hsign : Equiv.Perm.sign τ = 1
  · exact ⟨⟨τ, hsign⟩, hτa, hτb⟩
  · have hsign_neg : Equiv.Perm.sign τ = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
      · exact (hsign h).elim
      · exact h
    obtain ⟨u, v, huv, hux, huy, hvx, hvy⟩ := exists_three_distinct_ne hn x y
    let σ0 : Equiv.Perm (Fin n) := Equiv.swap u v * τ
    have hσ0_sign : Equiv.Perm.sign σ0 = 1 := by
      simp [σ0, Equiv.Perm.sign_swap huv, hsign_neg]
    refine ⟨⟨σ0, hσ0_sign⟩, ?_, ?_⟩
    · change Equiv.swap u v (τ a) = x
      rw [hτa, Equiv.swap_apply_of_ne_of_ne hux.symm hvx.symm]
    · change Equiv.swap u v (τ b) = y
      rw [hτb, Equiv.swap_apply_of_ne_of_ne huy.symm hvy.symm]

/-- Any nonzero `A_n`-invariant subgroup of `PermMod n` (odd `n ≥ 5`) contains a weight-2 vector. -/
private theorem exists_weightTwo_mem {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n)
    (W : Subgroup (PermMod n))
    (hinv : ∀ σ : alternatingGroup (Fin n), ∀ v ∈ W, permAction n σ v ∈ W)
    (hne : W ≠ ⊥) :
    ∃ (a b : Fin n) (hab : a ≠ b), weightTwo a b hab ∈ W := by
  have hex : ∃ v ∈ W, v ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hne
    rw [eq_bot_iff]
    intro v hv
    exact Subgroup.mem_bot.mpr (hall v hv)
  obtain ⟨v, hvW, hv1⟩ := hex
  have hex_one : ∃ a : Fin n, permModFun v a = 1 := by
    by_contra h0
    push Not at h0
    apply hv1
    ext i
    rcases zmod2_eq_zero_or_one (permModFun v i) with hvi | hvi
    · exact hvi
    · exact (h0 i hvi).elim
  obtain ⟨a, hva⟩ := hex_one
  have hex_zero : ∃ b : Fin n, permModFun v b = 0 := by
    by_contra h1
    push Not at h1
    have hall1 : ∀ i : Fin n, permModFun v i = 1 := by
      intro i
      rcases zmod2_eq_zero_or_one (permModFun v i) with hvi | hvi
      · exact (h1 i hvi).elim
      · exact hvi
    have hsum := permModFun_sum v
    simp only [hall1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hsum
    have heven : 2 ∣ n := (ZMod.natCast_eq_zero_iff n 2).mp hsum
    obtain ⟨k, hk⟩ := hodd
    omega
  obtain ⟨b, hvb⟩ := hex_zero
  have hab : a ≠ b := by
    intro h
    rw [h, hvb] at hva
    exact absurd hva (by decide)
  obtain ⟨c, _, _, hca, hcb, _, _⟩ := exists_three_distinct_ne hn a b
  let σ0 : Equiv.Perm (Fin n) := Equiv.swap a b * Equiv.swap b c
  have hσ0_sign : Equiv.Perm.sign σ0 = 1 := by
    simp [σ0, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcb.symm]
  let σ : alternatingGroup (Fin n) := ⟨σ0, hσ0_sign⟩
  have hmem : permAction n σ v * v ∈ W := W.mul_mem (hinv σ v hvW) hvW
  have hσinv_eq : σ.1⁻¹ = Equiv.swap b c * Equiv.swap a b := by
    change (Equiv.swap a b * Equiv.swap b c)⁻¹ = Equiv.swap b c * Equiv.swap a b
    rw [mul_inv_rev]
    simp [Equiv.Perm.inv_def]
  have hσinv_a : σ.1⁻¹ a = c := by
    rw [hσinv_eq]
    change Equiv.swap b c (Equiv.swap a b a) = c
    simp [Equiv.swap_apply_left]
  have hσinv_b : σ.1⁻¹ b = a := by
    rw [hσinv_eq]
    change Equiv.swap b c (Equiv.swap a b b) = a
    simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab hca.symm]
  have hσinv_c : σ.1⁻¹ c = b := by
    rw [hσinv_eq]
    change Equiv.swap b c (Equiv.swap a b c) = b
    simp [Equiv.swap_apply_of_ne_of_ne hca hcb, Equiv.swap_apply_right]
  have hσinv_other : ∀ i : Fin n, i ≠ a → i ≠ b → i ≠ c → σ.1⁻¹ i = i := by
    intro i hia hib hic
    rw [hσinv_eq]
    change Equiv.swap b c (Equiv.swap a b i) = i
    simp [Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_of_ne_of_ne hib hic]
  rcases zmod2_eq_zero_or_one (permModFun v c) with hvc | hvc
  · refine ⟨a, b, hab, ?_⟩
    convert hmem using 1
    ext i
    simp only [permModFun_weightTwo, permModFun_mul, permModFun_permAction]
    by_cases hia : i = a
    · subst hia; rw [hσinv_a, hvc, hva]; simp [hab]
    · by_cases hib : i = b
      · subst hib; rw [hσinv_b, hva, hvb]; simp [hab.symm]
      · by_cases hic : i = c
        · subst hic; rw [hσinv_c, hvb, hvc]; simp [hia, hib]
        · rw [hσinv_other i hia hib hic, zmod2_add_self]; simp [hia, hib]
  · refine ⟨b, c, hcb.symm, ?_⟩
    convert hmem using 1
    ext i
    simp only [permModFun_weightTwo, permModFun_mul, permModFun_permAction]
    by_cases hia : i = a
    · subst hia; rw [hσinv_a, hvc, hva]; simp [hab, hca.symm]; decide
    · by_cases hib : i = b
      · subst hib; rw [hσinv_b, hva, hvb]; simp [hcb.symm]
      · by_cases hic : i = c
        · subst hic; rw [hσinv_c, hvb, hvc]; simp [hcb]
        · rw [hσinv_other i hia hib hic, zmod2_add_self]; simp [hib, hic]

/-- Any `A_n`-invariant subgroup of `PermMod n` (odd `n ≥ 5`) is either `⊥` or `⊤`. -/
theorem permMod_irreducible {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n)
    (W : Subgroup (PermMod n))
    (hinv : ∀ σ : alternatingGroup (Fin n), ∀ v ∈ W, permAction n σ v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨a, b, hab, hw_ab⟩ := exists_weightTwo_mem hn hodd W hinv hbot
    have hall_wt : ∀ (x y : Fin n) (hxy : x ≠ y), weightTwo x y hxy ∈ W := by
      intro x y hxy
      obtain ⟨σ, hσa, hσb⟩ := exists_alt_map_pair hn a b x y hab hxy
      have hmem := hinv σ (weightTwo a b hab) hw_ab
      rw [permAction_weightTwo] at hmem
      convert hmem using 1
      ext i
      simp [hσa, hσb]
    rw [eq_top_iff]
    intro v _
    let i0 : Fin n := ⟨0, by omega⟩
    let S : Finset (Fin n) := Finset.univ.filter (fun i => i ≠ i0 ∧ permModFun v i = 1)
    have hprod_mem : (∏ i ∈ S, if h : i ≠ i0 then weightTwo i i0 h else 1) ∈ W := by
      refine W.prod_mem ?_
      intro i hi
      have hne0 : i ≠ i0 := (Finset.mem_filter.mp hi).2.1
      rw [dite_eq_left hne0]
      exact hall_wt i i0 hne0
    convert hprod_mem using 1
    ext j
    have hfun_prod : ∀ (T : Finset (Fin n)),
        permModFun (∏ i ∈ T, if h : i ≠ i0 then weightTwo i i0 h else 1) j =
        ∑ i ∈ T, permModFun (if h : i ≠ i0 then weightTwo i i0 h else 1) j := by
      intro T
      induction T using Finset.cons_induction with
      | empty => simp
      | cons k s hks ih =>
        rw [Finset.prod_cons, Finset.sum_cons, permModFun_mul, ih]
    rw [hfun_prod]
    by_cases hj0 : j = i0
    · subst hj0
      have hsum_S : ∑ i ∈ S, permModFun (if h : i ≠ i0 then weightTwo i i0 h else 1) i0 =
          ∑ i ∈ S, (1 : ZMod 2) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hne : i ≠ i0 := (Finset.mem_filter.mp hi).2.1
        rw [dite_eq_left hne, permModFun_weightTwo]
        simp [hne.symm]
      rw [hsum_S]
      have hsum_all := permModFun_sum v
      have hsplit : ∑ i : Fin n, permModFun v i =
          permModFun v i0 + ∑ i ∈ Finset.univ.erase i0, permModFun v i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      rw [hsplit] at hsum_all
      have hsum_erase : ∑ i ∈ Finset.univ.erase i0, permModFun v i = ∑ i ∈ S, (1 : ZMod 2) := by
        have hS_eq : S = (Finset.univ.erase i0).filter (fun i => permModFun v i = 1) := by
          ext i
          simp [S, Finset.mem_erase, Finset.mem_filter]
        rw [hS_eq, Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro i _
        rcases zmod2_eq_zero_or_one (permModFun v i) with hvi | hvi
        · rw [hvi]; simp
        · rw [hvi]; simp
      rw [hsum_erase] at hsum_all
      have hneg := eq_neg_of_add_eq_zero_left hsum_all
      rw [zmod2_neg] at hneg
      exact hneg
    · have hterm : ∀ i ∈ S, permModFun (if h : i ≠ i0 then weightTwo i i0 h else 1) j =
          if j = i then (1 : ZMod 2) else 0 := by
        intro i hi
        have hne : i ≠ i0 := (Finset.mem_filter.mp hi).2.1
        rw [dite_eq_left hne, permModFun_weightTwo]
        simp [hj0]
      rw [Finset.sum_congr rfl hterm]
      by_cases hvj : permModFun v j = 1
      · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0, hvj⟩
        rw [Finset.sum_ite_eq S j (fun _ => (1 : ZMod 2)), ite_eq_left hjS, hvj]
      · have hjS : j ∉ S := by
          intro h
          exact hvj (Finset.mem_filter.mp h).2.2
        rw [Finset.sum_ite_eq S j (fun _ => (1 : ZMod 2)), ite_eq_right hjS]
        rcases zmod2_eq_zero_or_one (permModFun v j) with hval | hval
        · exact hval
        · exact (hvj hval).elim

/-- `permAction n` is faithful for `n ≥ 5`. -/
theorem permAction_injective {n : ℕ} (hn : 5 ≤ n) : Function.Injective (permAction n) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  by_contra hne
  have hne1 : σ.1 ≠ 1 := fun h => hne (Subtype.ext h)
  have hex : ∃ a : Fin n, σ.1 a ≠ a := by
    by_contra hall
    push Not at hall
    apply hne1
    ext i
    exact congrArg Fin.val (hall i)
  obtain ⟨a, ha⟩ := hex
  obtain ⟨b, _, _, hba, hbσa, _, _⟩ := exists_three_distinct_ne hn a (σ.1 a)
  have hact := congrArg (fun f => permModFun (f (weightTwo a b hba.symm)) (σ.1 a)) hσ
  rw [permAction_weightTwo] at hact
  simp only [MulAut.one_apply, permModFun_weightTwo, ↓reduceIte] at hact
  have hσb : σ.1 a ≠ σ.1 b := σ.1.injective.ne hba.symm
  simp [hσb, ha, hbσa.symm] at hact

end PermModule

section PerfectGroup

/-- The semidirect product `V_n ⋊ A_n` for `n : ℕ`. -/
abbrev PerfectAffineGroup (n : ℕ) := PermMod n ⋊[permAction n] alternatingGroup (Fin n)

private theorem finite_perfectAffineGroup (n : ℕ) : Finite (PerfectAffineGroup n) :=
  Finite.of_equiv (PermMod n × alternatingGroup (Fin n))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun g => (g.left, g.right)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem card_perfectAffineGroup {n : ℕ} (hn : 5 ≤ n) :
    Nat.card (PerfectAffineGroup n) = 2 ^ (n - 1) * (n.factorial / 2) := by
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  have hcard_alt : Nat.card (alternatingGroup (Fin n)) = n.factorial / 2 := by
    have h2 : 2 * Nat.card (alternatingGroup (Fin n)) = n.factorial := by
      have hidx : (alternatingGroup (Fin n)).index = 2 := alternatingGroup.index_eq_two
      have hlag : (alternatingGroup (Fin n)).index * Nat.card (alternatingGroup (Fin n)) =
          Nat.card (Equiv.Perm (Fin n)) := Subgroup.index_mul_card _
      have hperm : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
        rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      rw [hidx, hperm] at hlag
      exact hlag
    omega
  have heq : PerfectAffineGroup n ≃ PermMod n × alternatingGroup (Fin n) :=
    { toFun := fun g => (g.left, g.right)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr heq, Nat.card_prod, card_permMod (by omega), hcard_alt]

private theorem alt_nontrivial {n : ℕ} (hn : 5 ≤ n) :
    ∃ σ : alternatingGroup (Fin n), σ ≠ 1 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
  let σ : alternatingGroup (Fin n) :=
    ⟨Equiv.swap a b * Equiv.swap b c, by
      simp [Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hbc]⟩
  refine ⟨σ, ?_⟩
  intro h
  have h0 := congrArg (fun x : alternatingGroup (Fin n) => x.1 a) h
  have hval : σ.1 a = b := by
    change Equiv.swap a b (Equiv.swap b c a) = b
    have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
    rw [Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]
  rw [hval] at h0
  exact hab.symm h0

private theorem alt_nonabelian {n : ℕ} (hn : 5 ≤ n) :
    ¬ IsMulCommutative (alternatingGroup (Fin n)) := by
  intro hcomm
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have h23 : i2 ≠ i3 := by simp [i2, i3, Fin.ext_iff]
  let σ : alternatingGroup (Fin n) :=
    ⟨Equiv.swap i0 i1 * Equiv.swap i1 i2, by
      simp [Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h12]⟩
  let τ : alternatingGroup (Fin n) :=
    ⟨Equiv.swap i0 i1 * Equiv.swap i2 i3, by
      simp [Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h23]⟩
  have hst : σ * τ = τ * σ := hcomm.is_comm.comm σ τ
  have hval := congrArg (fun x : alternatingGroup (Fin n) => x.1 i0) hst
  have hlhs : (σ * τ).1 i0 = i2 := by
    change Equiv.swap i0 i1 (Equiv.swap i1 i2 (Equiv.swap i0 i1 (Equiv.swap i2 i3 i0))) = i2
    have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
    have h03 : i0 ≠ i3 := by simp [i0, i3, Fin.ext_iff]
    rw [Equiv.swap_apply_of_ne_of_ne h02 h03, Equiv.swap_apply_left,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
  have hrhs : (τ * σ).1 i0 = i0 := by
    change Equiv.swap i0 i1 (Equiv.swap i2 i3 (Equiv.swap i0 i1 (Equiv.swap i1 i2 i0))) = i0
    have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
    have h13 : i1 ≠ i3 := by simp [i1, i3, Fin.ext_iff]
    rw [Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne h12 h13, Equiv.swap_apply_right]
  rw [hlhs, hrhs] at hval
  exact (show i2 ≠ i0 by simp [i0, i2, Fin.ext_iff]) hval

/-- Every normal subgroup of `PerfectAffineGroup n` (odd `n ≥ 5`) is `⊥`, `inl.range`, or `⊤`. -/
theorem normal_subgroups_perfectAffineGroup {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n)
    (N : Subgroup (PerfectAffineGroup n)) [N.Normal] :
    N = ⊥ ∨ N = SemidirectProduct.inl.range ∨ N = ⊤ := by
  let inlHom : PermMod n →* PerfectAffineGroup n := SemidirectProduct.inl
  let inrHom : alternatingGroup (Fin n) →* PerfectAffineGroup n := SemidirectProduct.inr
  let rHom : PerfectAffineGroup n →* alternatingGroup (Fin n) := SemidirectProduct.rightHom
  have hinl_conj : ∀ (σ : alternatingGroup (Fin n)) (v : PermMod n),
      inrHom σ * inlHom v * (inrHom σ)⁻¹ = inlHom (permAction n σ v) := by
    intro σ v
    apply SemidirectProduct.ext <;> simp [inlHom, inrHom]
  by_cases hle : N ≤ inlHom.range
  · let W : Subgroup (PermMod n) := N.comap inlHom
    have hinv : ∀ σ : alternatingGroup (Fin n), ∀ v ∈ W, permAction n σ v ∈ W := by
      intro σ v hv
      change inlHom (permAction n σ v) ∈ N
      rw [← hinl_conj σ v]
      exact Subgroup.Normal.conj_mem ‹N.Normal› _ hv _
    rcases permMod_irreducible hn hodd W hinv with hWbot | hWtop
    · left
      rw [eq_bot_iff]
      intro g hg
      obtain ⟨v, rfl⟩ := hle hg
      have hv : v ∈ W := hg
      rw [hWbot, Subgroup.mem_bot] at hv
      simp [hv]
    · right; left
      apply le_antisymm hle
      rintro _ ⟨v, rfl⟩
      have hv : v ∈ W := by rw [hWtop]; trivial
      exact hv
  · right; right
    have hsimple : IsSimpleGroup (alternatingGroup (Fin n)) :=
      alternatingGroup.isSimpleGroup (α := Fin n) (by rw [Nat.card_fin]; exact hn)
    let Q : Subgroup (alternatingGroup (Fin n)) := N.map rHom
    have hQnorm : Q.Normal := ‹N.Normal›.map rHom (fun σ => ⟨inrHom σ, by simp [rHom, inrHom]⟩)
    have hQne : Q ≠ ⊥ := by
      intro hQbot
      apply hle
      intro g hg
      have hrg : g.right = 1 := by
        have : rHom g ∈ Q := ⟨g, hg, rfl⟩
        rw [hQbot, Subgroup.mem_bot] at this
        exact this
      exact ⟨g.left, SemidirectProduct.ext rfl (by simp [inlHom, hrg])⟩
    have hQtop : Q = ⊤ := (hsimple.eq_bot_or_eq_top_of_normal Q).resolve_left hQne
    have hVle : inlHom.range ≤ N := by
      let W : Subgroup (PermMod n) := N.comap inlHom
      have hinv : ∀ σ : alternatingGroup (Fin n), ∀ v ∈ W, permAction n σ v ∈ W := by
        intro σ v hv
        change inlHom (permAction n σ v) ∈ N
        rw [← hinl_conj σ v]
        exact Subgroup.Normal.conj_mem ‹N.Normal› _ hv _
      have hWne : W ≠ ⊥ := by
        obtain ⟨σ, hσ⟩ := alt_nontrivial hn
        have hσQ : σ ∈ Q := by rw [hQtop]; trivial
        obtain ⟨g, hgN, hgr⟩ := hσQ
        have hact_ne : permAction n σ ≠ 1 :=
          fun h1 => hσ (permAction_injective hn (by simpa using h1))
        have hex_w : ∃ w : PermMod n, permAction n σ w ≠ w := by
          by_contra hall
          push Not at hall
          apply hact_ne
          apply MulEquiv.ext
          intro w
          exact hall w
        obtain ⟨w, hw⟩ := hex_w
        let u : PerfectAffineGroup n := g * inlHom w * g⁻¹ * (inlHom w)⁻¹
        have huN : u ∈ N := by
          have h1 : g * (inlHom w * g⁻¹ * (inlHom w)⁻¹) ∈ N :=
            N.mul_mem hgN (Subgroup.Normal.conj_mem ‹N.Normal› g⁻¹ (N.inv_mem hgN) (inlHom w))
          simpa [u, mul_assoc] using h1
        have hu_eq : u = inlHom (permAction n σ w * w⁻¹) := by
          have hr : g.right = σ := hgr
          apply SemidirectProduct.ext
          · change (g * inlHom w * g⁻¹ * (inlHom w)⁻¹).left = permAction n σ w * w⁻¹
            simp [inlHom, hr]
          · change (g * inlHom w * g⁻¹ * (inlHom w)⁻¹).right = 1
            simp [inlHom]
        have hmemW : permAction n σ w * w⁻¹ ∈ W := by
          change inlHom (permAction n σ w * w⁻¹) ∈ N
          rw [← hu_eq]
          exact huN
        intro hWbot
        rw [hWbot, Subgroup.mem_bot] at hmemW
        exact hw (mul_inv_eq_one.mp hmemW)
      have hWtop : W = ⊤ := (permMod_irreducible hn hodd W hinv).resolve_left hWne
      rintro _ ⟨v, rfl⟩
      have : v ∈ W := by rw [hWtop]; trivial
      exact this
    rw [eq_top_iff]
    intro g _
    have hgrQ : g.right ∈ Q := by rw [hQtop]; trivial
    obtain ⟨h, hhN, hhr⟩ := hgrQ
    have hdiff : g * h⁻¹ ∈ inlHom.range := by
      refine ⟨(g * h⁻¹).left, SemidirectProduct.ext rfl ?_⟩
      change (1 : alternatingGroup (Fin n)) = g.right * h.right⁻¹
      have hr : h.right = g.right := hhr
      rw [hr, mul_inv_cancel]
    have hgh : g * h⁻¹ ∈ N := hVle hdiff
    simpa [mul_assoc] using N.mul_mem hgh hhN

/-- For every odd `n ≥ 5`, `PerfectAffineGroup n` is a finite, centerless, non-semisimple
(possessing a nontrivial abelian normal subgroup) perfect group of order `2^(n - 1) * (n! / 2)`
satisfying property `D`. -/
theorem perfectAffineGroup_properties {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    Nat.card (PerfectAffineGroup n) = 2 ^ (n - 1) * (n.factorial / 2) ∧
    HasPropertyD (PerfectAffineGroup n) ∧
    commutator (PerfectAffineGroup n) = ⊤ ∧
    Subgroup.center (PerfectAffineGroup n) = ⊥ ∧
    ∃ V : Subgroup (PerfectAffineGroup n), V.Normal ∧ V ≠ ⊥ ∧ IsMulCommutative V := by
  have : Finite (PerfectAffineGroup n) := finite_perfectAffineGroup n
  have hcardG := card_perfectAffineGroup hn
  have hcardV : Nat.card (SemidirectProduct.inl.range : Subgroup (PerfectAffineGroup n)) =
      2 ^ (n - 1) := by
    have hinj : Function.Injective (SemidirectProduct.inl : PermMod n →* PerfectAffineGroup n) :=
      SemidirectProduct.inl_injective
    rw [Nat.card_congr (MulEquiv.ofBijective
      (SemidirectProduct.inl : PermMod n →* PerfectAffineGroup n).rangeRestrict
      ⟨fun a b h => hinj (congrArg Subtype.val h), fun ⟨_, v, hv⟩ => ⟨v, Subtype.ext hv⟩⟩).toEquiv.symm]
    exact card_permMod (by omega)
  have hfact_ge : 60 ≤ n.factorial / 2 := by
    have h5 : Nat.factorial 5 ≤ n.factorial := Nat.factorial_le hn
    have : Nat.factorial 5 = 120 := by decide
    omega
  have hpow_ge : 16 ≤ 2 ^ (n - 1) := by
    have h4 : 4 ≤ n - 1 := by omega
    calc 16 = 2 ^ 4 := by decide
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) h4
  have h1_lt_V : 1 < Nat.card (SemidirectProduct.inl.range : Subgroup (PerfectAffineGroup n)) := by
    rw [hcardV]; omega
  have hV_lt_G : Nat.card (SemidirectProduct.inl.range : Subgroup (PerfectAffineGroup n)) <
      Nat.card (PerfectAffineGroup n) := by
    rw [hcardV, hcardG]
    nlinarith
  have h1_lt_G : 1 < Nat.card (PerfectAffineGroup n) := lt_trans h1_lt_V hV_lt_G
  have hD : HasPropertyD (PerfectAffineGroup n) := by
    intro N₁ N₂ hN₁ hN₂ hcard
    have := hN₁; have := hN₂
    rcases normal_subgroups_perfectAffineGroup hn hodd N₁ with rfl | rfl | rfl <;>
    rcases normal_subgroups_perfectAffineGroup hn hodd N₂ with rfl | rfl | rfl <;>
    try rfl
    · simp only [Subgroup.card_bot] at hcard; exact absurd hcard (ne_of_lt h1_lt_V)
    · simp only [Subgroup.card_bot, Subgroup.card_top] at hcard; exact absurd hcard (ne_of_lt h1_lt_G)
    · simp only [Subgroup.card_bot] at hcard; exact absurd hcard (ne_of_gt h1_lt_V)
    · simp only [Subgroup.card_top] at hcard; exact absurd hcard (ne_of_lt hV_lt_G)
    · simp only [Subgroup.card_bot, Subgroup.card_top] at hcard; exact absurd hcard (ne_of_gt h1_lt_G)
    · simp only [Subgroup.card_top] at hcard; exact absurd hcard (ne_of_gt hV_lt_G)
  have hAn_nonab : ¬ IsMulCommutative (alternatingGroup (Fin n)) := alt_nonabelian hn
  have hcomm_top : commutator (PerfectAffineGroup n) = ⊤ := by
    have : (commutator (PerfectAffineGroup n)).Normal := Subgroup.commutator_normal ⊤ ⊤
    rcases normal_subgroups_perfectAffineGroup hn hodd (commutator (PerfectAffineGroup n)) with
        hbot | hV | htop
    · exfalso
      apply hAn_nonab
      refine ⟨⟨fun σ τ => ?_⟩⟩
      let x : PerfectAffineGroup n := SemidirectProduct.inr σ
      let y : PerfectAffineGroup n := SemidirectProduct.inr τ
      have hmem : x * y * x⁻¹ * y⁻¹ ∈ commutator (PerfectAffineGroup n) := by
        change x * y * x⁻¹ * y⁻¹ ∈ ⁅(⊤ : Subgroup (PerfectAffineGroup n)), ⊤⁆
        simpa [commutatorElement_def] using
          Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
      rw [hbot, Subgroup.mem_bot] at hmem
      have hr := congrArg SemidirectProduct.right hmem
      simp [x, y] at hr
      exact mul_eq_of_eq_mul_inv (mul_inv_eq_one.mp (by simpa [mul_assoc] using hr))
    · exfalso
      apply hAn_nonab
      refine ⟨⟨fun σ τ => ?_⟩⟩
      let x : PerfectAffineGroup n := SemidirectProduct.inr σ
      let y : PerfectAffineGroup n := SemidirectProduct.inr τ
      have hmem : x * y * x⁻¹ * y⁻¹ ∈ commutator (PerfectAffineGroup n) := by
        change x * y * x⁻¹ * y⁻¹ ∈ ⁅(⊤ : Subgroup (PerfectAffineGroup n)), ⊤⁆
        simpa [commutatorElement_def] using
          Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
      rw [hV] at hmem
      obtain ⟨v, hv⟩ := hmem
      have hr := congrArg SemidirectProduct.right hv
      simp [x, y] at hr
      exact mul_eq_of_eq_mul_inv (mul_inv_eq_one.mp (by simpa [mul_assoc] using hr.symm))
    · exact htop
  have hcenter_bot : Subgroup.center (PerfectAffineGroup n) = ⊥ := by
    rcases normal_subgroups_perfectAffineGroup hn hodd (Subgroup.center (PerfectAffineGroup n)) with
        hbot | hV | htop
    · exact hbot
    · exfalso
      obtain ⟨σ, hσ⟩ := alt_nontrivial hn
      have hact_ne : permAction n σ ≠ 1 := fun h => hσ (permAction_injective hn (by simpa using h))
      have hex_w : ∃ w : PermMod n, permAction n σ w ≠ w := by
        by_contra hall; push Not at hall
        exact hact_ne (MulEquiv.ext fun w => hall w)
      obtain ⟨w, hw⟩ := hex_w
      have hwZ : SemidirectProduct.inl w ∈ Subgroup.center (PerfectAffineGroup n) := by
        rw [hV]; exact ⟨w, rfl⟩
      have hcomm := Subgroup.mem_center_iff.mp hwZ (SemidirectProduct.inr σ)
      have hl := congrArg SemidirectProduct.left hcomm
      simp at hl
      exact hw hl
    · exfalso
      apply hAn_nonab
      refine ⟨⟨fun σ τ => ?_⟩⟩
      have hσZ : SemidirectProduct.inr (N := PermMod n) (φ := permAction n) σ ∈
          Subgroup.center (PerfectAffineGroup n) := by rw [htop]; trivial
      have hcomm := Subgroup.mem_center_iff.mp hσZ (SemidirectProduct.inr τ)
      have hr := congrArg SemidirectProduct.right hcomm
      simpa using hr.symm
  have hV_norm : (SemidirectProduct.inl.range : Subgroup (PerfectAffineGroup n)).Normal := by
    constructor
    rintro _ ⟨v, rfl⟩ g
    refine ⟨g.left * permAction n g.right v * g.left⁻¹, SemidirectProduct.ext ?_ ?_⟩
    · simp [mul_assoc]
    · simp
  have hV_ne : (SemidirectProduct.inl.range : Subgroup (PerfectAffineGroup n)) ≠ ⊥ := by
    intro h
    rw [h, Subgroup.card_bot] at h1_lt_V
    omega
  have hV_ab : IsMulCommutative (SemidirectProduct.inl.range : Subgroup (PerfectAffineGroup n)) := by
    refine ⟨⟨fun x y => ?_⟩⟩
    obtain ⟨u, hu⟩ := x.2
    obtain ⟨v, hv⟩ := y.2
    apply Subtype.ext
    change x.1 * y.1 = y.1 * x.1
    rw [← hu, ← hv, ← map_mul, ← map_mul, mul_comm]
  exact ⟨hcardG, hD, hcomm_top, hcenter_bot, SemidirectProduct.inl.range, hV_norm, hV_ne, hV_ab⟩

/-- For every odd `n ≥ 5`, there exists a finite centerless non-semisimple perfect group of order
`2^(n - 1) * (n! / 2)` with property `D`. -/
theorem exists_centerless_nonsemisimple_perfect_propertyD (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      Nat.card G = 2 ^ (n - 1) * (n.factorial / 2) ∧
      HasPropertyD G ∧
      commutator G = ⊤ ∧
      Subgroup.center G = ⊥ ∧
      ∃ V : Subgroup G, V.Normal ∧ V ≠ ⊥ ∧ IsMulCommutative V :=
  ⟨PerfectAffineGroup n, inferInstance, finite_perfectAffineGroup n,
    perfectAffineGroup_properties hn hodd⟩

end PerfectGroup

end TruthMines.Results.PropertyD
