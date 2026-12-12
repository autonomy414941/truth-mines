/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import TruthMines.SymmetricDesign81163.Foundations

set_option autoImplicit false

/-!
# Prime-Order Automorphism Spectrum of Symmetric `2-(81, 16, 3)` Designs

Unconditional fixed-structure obstructions for prime-order and prime-square automorphisms of a
putative symmetric `2-(81, 16, 3)` design `D`:

* `perm_card_mod_prime_eq_card_fixed`: for any permutation `σ` with `σ ^ p = 1` (`p` prime) and
  `σ`-invariant `S : Finset X`, `S.card % p = (S.filter (fun x => σ x = x)).card % p`.
* `no_prime_ge_seventeen_automorphism`, `no_order_eleven_automorphism`,
  `no_order_seven_automorphism`: eliminate every prime `p ∉ {2, 3, 5, 13}` from `Aut(D)`.
* `card_fixedPoints_eq_one_of_order_five` and `not_twentyfive_dvd_card_aut`: prove every order-`5`
  automorphism fixes uniquely one point and uniquely one block, and deduce `25 ∤ |Aut(D)|`.
* `card_fixedPoints_eq_three_of_order_thirteen`: prove every order-`13` automorphism fixes exactly
  `3` points and `3` blocks, with every fixed block containing all `3` fixed points.
-/

namespace TruthMines.SymmetricDesign81163

open scoped BigOperators

section PrimePermOrbits

private theorem perm_pow_add_apply {X : Type*} (σ : Equiv.Perm X) (a b : Nat) (x : X) :
    (σ ^ (a + b)) x = (σ ^ a) ((σ ^ b) x) := by
  rw [pow_add]
  rfl

private theorem perm_pow_mul_apply_of_fix {X : Type*} {σ : Equiv.Perm X} {b : Nat} {x : X}
    (hb : (σ ^ b) x = x) : ∀ q : Nat, (σ ^ (b * q)) x = x
  | 0 => rfl
  | q + 1 => by
      rw [Nat.mul_succ, add_comm, perm_pow_add_apply, perm_pow_mul_apply_of_fix hb q, hb]

private theorem perm_pow_mod_apply_of_fix {X : Type*} {σ : Equiv.Perm X} {b : Nat} {x : X}
    (hb : (σ ^ b) x = x) (a : Nat) : (σ ^ (a % b)) x = (σ ^ a) x := by
  conv_rhs => rw [← Nat.div_add_mod a b]
  rw [add_comm, perm_pow_add_apply, perm_pow_mul_apply_of_fix hb (a / b)]

private theorem perm_pow_gcd_apply_of_fix {X : Type*} {σ : Equiv.Perm X} {x : X} :
    ∀ a b : Nat, (σ ^ a) x = x → (σ ^ b) x = x → (σ ^ (Nat.gcd a b)) x = x := by
  intro a b
  induction a, b using Nat.gcd.induction with
  | H0 n =>
      intro _ hn
      simpa using hn
  | H1 m n _ ih =>
      intro hmx hnx
      rw [Nat.gcd_rec]
      apply ih _ hmx
      rw [perm_pow_mod_apply_of_fix hmx n]
      exact hnx

/-- Cyclic orbit of `x` under `p` steps of `σ`. -/
def primeOrb {X : Type*} [DecidableEq X] (σ : Equiv.Perm X) (p : Nat) (x : X) : Finset X :=
  (Finset.range p).image (fun k => (σ ^ k) x)

theorem mem_primeOrb_self {X : Type*} [DecidableEq X] (σ : Equiv.Perm X) {p : Nat}
    (hp : 0 < p) (x : X) : x ∈ primeOrb σ p x :=
  Finset.mem_image.2 ⟨0, Finset.mem_range.2 hp, rfl⟩

theorem primeOrb_step {X : Type*} [DecidableEq X] {σ : Equiv.Perm X} {p : Nat} (hp : 0 < p)
    (hpow : σ ^ p = 1) {x y : X} (hy : y ∈ primeOrb σ p x) :
    σ y ∈ primeOrb σ p x := by
  rcases Finset.mem_image.1 hy with ⟨k, hk, rfl⟩
  have hk_lt : k < p := Finset.mem_range.1 hk
  by_cases hk1 : k + 1 < p
  · refine Finset.mem_image.2 ⟨k + 1, Finset.mem_range.2 hk1, ?_⟩
    rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]
  · have hkp : k + 1 = p := by omega
    refine Finset.mem_image.2 ⟨0, Finset.mem_range.2 hp, ?_⟩
    have h1 : σ ((σ ^ k) x) = (σ ^ (k + 1)) x := by
      rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]
    rw [h1, hkp, hpow]
    rfl

private theorem primeOrb_pow_mem {X : Type*} [DecidableEq X] {σ : Equiv.Perm X} {p : Nat}
    (hp : 0 < p) (hpow : σ ^ p = 1) {x y : X} (hy : y ∈ primeOrb σ p x) :
    ∀ m : Nat, (σ ^ m) y ∈ primeOrb σ p x
  | 0 => hy
  | m + 1 => by
      rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]
      exact primeOrb_step hp hpow (primeOrb_pow_mem hp hpow hy m)

theorem primeOrb_eq_of_mem {X : Type*} [DecidableEq X] {σ : Equiv.Perm X} {p : Nat}
    (hp : 0 < p) (hpow : σ ^ p = 1) {x y : X} (hy : y ∈ primeOrb σ p x) :
    primeOrb σ p y = primeOrb σ p x := by
  apply Finset.Subset.antisymm
  · intro z hz
    rcases Finset.mem_image.1 hz with ⟨m, _, rfl⟩
    exact primeOrb_pow_mem hp hpow hy m
  · have hx_in : x ∈ primeOrb σ p y := by
      rcases Finset.mem_image.1 hy with ⟨k, hk, rfl⟩
      have hk_lt : k < p := Finset.mem_range.1 hk
      by_cases hk0 : k = 0
      · subst hk0
        exact mem_primeOrb_self σ hp x
      · refine Finset.mem_image.2 ⟨p - k, Finset.mem_range.2 (by omega), ?_⟩
        rw [← perm_pow_add_apply, Nat.sub_add_cancel (by omega), hpow]
        rfl
    intro z hz
    rcases Finset.mem_image.1 hz with ⟨m, _, rfl⟩
    exact primeOrb_pow_mem hp hpow hx_in m

theorem card_primeOrb_eq {X : Type*} [DecidableEq X] {σ : Equiv.Perm X} {p : Nat}
    (hp : Nat.Prime p) (hpow : σ ^ p = 1) {x : X} (hmov : σ x ≠ x) :
    (primeOrb σ p x).card = p := by
  unfold primeOrb
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  have hi_lt : i < p := Finset.mem_range.1 hi
  have hj_lt : j < p := Finset.mem_range.1 hj
  by_contra hne
  have hwlog : ∀ a b : Nat, a < b → b < p → (σ ^ a) x = (σ ^ b) x → False := by
    intro a b hab hbp heq
    have hsplit : b = a + (b - a) := by omega
    rw [hsplit, perm_pow_add_apply] at heq
    have hd_fix : (σ ^ (b - a)) x = x := (σ ^ a).injective heq.symm
    have hp_fix : (σ ^ p) x = x := by rw [hpow]; rfl
    have hcop : Nat.Coprime (b - a) p :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
    have h1 : (σ ^ (Nat.gcd (b - a) p)) x = x :=
      perm_pow_gcd_apply_of_fix (b - a) p hd_fix hp_fix
    rw [hcop.gcd_eq_one, pow_one] at h1
    exact hmov h1
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hwlog i j hlt hj_lt hij
  · exact hwlog j i hgt hi_lt hij.symm

private theorem prime_dvd_card_moving {X : Type*} [DecidableEq X] {σ : Equiv.Perm X} {p : Nat}
    (hp : Nat.Prime p) (hpow : σ ^ p = 1) :
    ∀ n : Nat, ∀ T : Finset X, T.card = n →
      (∀ x ∈ T, σ x ∈ T ∧ σ x ≠ x) → p ∣ T.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro T hcard hT
      by_cases hne : T.Nonempty
      · obtain ⟨x, hx⟩ := hne
        have horb_sub : primeOrb σ p x ⊆ T := by
          intro z hz
          rcases Finset.mem_image.1 hz with ⟨m, hm_mem, rfl⟩
          clear hm_mem hz
          induction m with
          | zero => simpa using hx
          | succ m ihm =>
              rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]
              exact (hT _ ihm).1
        have horb_card : (primeOrb σ p x).card = p :=
          card_primeOrb_eq hp hpow (hT x hx).2
        let T' : Finset X := T \ primeOrb σ p x
        have hT'_card : T'.card = n - p := by
          dsimp [T']
          rw [Finset.card_sdiff_of_subset horb_sub, hcard, horb_card]
        have hp_le : p ≤ n := by
          rw [← hcard, ← horb_card]
          exact Finset.card_le_card horb_sub
        have hT'_closed : ∀ y ∈ T', σ y ∈ T' ∧ σ y ≠ y := by
          intro y hy
          rcases Finset.mem_sdiff.1 hy with ⟨hyT, hy_not⟩
          refine ⟨Finset.mem_sdiff.2 ⟨(hT y hyT).1, ?_⟩, (hT y hyT).2⟩
          intro hsy_in
          have heq := primeOrb_eq_of_mem hp.pos hpow hsy_in
          have hsy_self : σ y ∈ primeOrb σ p y :=
            primeOrb_step hp.pos hpow (mem_primeOrb_self σ hp.pos y)
          have heq2 := primeOrb_eq_of_mem hp.pos hpow hsy_self
          apply hy_not
          rw [← heq, heq2]
          exact mem_primeOrb_self σ hp.pos y
        have hdvd' : p ∣ T'.card :=
          ih T'.card (by have := hp.pos; omega) T' rfl hT'_closed
        have hsum : T.card = T'.card + p := by omega
        rw [hsum]
        exact Nat.dvd_add hdvd' (dvd_refl p)
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
        exact Nat.dvd_zero p

/-- If `σ : Perm X` satisfies `σ ^ p = 1` for a prime `p` and leaves `S : Finset X` invariant,
then `S.card ≡ (S.filter (fun x => σ x = x)).card (mod p)`. -/
theorem perm_card_mod_prime_eq_card_fixed {X : Type*} [DecidableEq X]
    {σ : Equiv.Perm X} {p : Nat}
    (hp : Nat.Prime p) (hpow : σ ^ p = 1) (S : Finset X) (hinv : ∀ x ∈ S, σ x ∈ S) :
    S.card % p = (S.filter (fun x => σ x = x)).card % p := by
  have hpart := Finset.sum_filter_add_sum_filter_not
    (s := S) (p := fun x : X => σ x = x) (f := fun _ => (1 : Nat))
  simp only [← Finset.card_eq_sum_ones] at hpart
  have hclosed :
      ∀ x ∈ S.filter (fun x : X => ¬ σ x = x),
        σ x ∈ S.filter (fun x : X => ¬ σ x = x) ∧ σ x ≠ x := by
    intro x hx
    rcases Finset.mem_filter.1 hx with ⟨hxS, hmov⟩
    refine ⟨Finset.mem_filter.2 ⟨hinv x hxS, ?_⟩, hmov⟩
    intro hfix
    exact hmov (σ.injective hfix)
  have hdvd : p ∣ (S.filter (fun x : X => ¬ σ x = x)).card :=
    prime_dvd_card_moving hp hpow _ _ rfl hclosed
  rcases hdvd with ⟨q, hq⟩
  rw [← hpart, hq, Nat.add_mul_mod_self_left]

end PrimePermOrbits

section TriplanePrimeSpectrum

variable {V B : Type*} [Fintype V] [Fintype B] [DecidableEq V] [DecidableEq B]

theorem pointPerm_pow_eq_one {D : Triplane81163 V B} {α : DesignAutomorphism D}
    {p : Nat} (hord : orderOf α = p) : α.pointPerm ^ p = 1 := by
  have h1 : α ^ p = 1 := hord ▸ pow_orderOf_eq_one α
  have h2 := congrArg (DesignAutomorphism.pointHom D) h1
  simp only [map_pow, map_one] at h2
  exact h2

theorem blockPerm_pow_eq_one {D : Triplane81163 V B} {α : DesignAutomorphism D}
    {p : Nat} (hord : orderOf α = p) : α.blockPerm ^ p = 1 := by
  have h1 : α ^ p = 1 := hord ▸ pow_orderOf_eq_one α
  have h2 := congrArg (DesignAutomorphism.blockHom D) h1
  simp only [map_pow, map_one] at h2
  exact h2

theorem orderOf_dualHom81_eq {D : Triplane81163 V B} (α : DesignAutomorphism D) :
    orderOf (DesignAutomorphism.dualHom81 D α) = orderOf α := by
  apply orderOf_injective (DesignAutomorphism.dualHom81 D) _ α
  intro β γ h
  have hp : β.blockPerm = γ.blockPerm := congrArg DesignAutomorphism.pointPerm h
  have hq : β.pointPerm = γ.pointPerm := congrArg DesignAutomorphism.blockPerm h
  exact DesignAutomorphism.ext hq hp

theorem fixedPoints_card_mod_prime {D : Triplane81163 V B} {α : DesignAutomorphism D}
    {p : Nat} (hp : Nat.Prime p) (hord : orderOf α = p) :
    α.fixedPoints.card % p = 81 % p := by
  have h := perm_card_mod_prime_eq_card_fixed hp (pointPerm_pow_eq_one hord)
    (Finset.univ : Finset V) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, D.card_points] at h
  exact h.symm

theorem fixedPoints_card_pos_of_prime_gt_three {D : Triplane81163 V B} {α : DesignAutomorphism D}
    {p : Nat} (hp : Nat.Prime p) (h3 : 3 < p) (hord : orderOf α = p) :
    0 < α.fixedPoints.card := by
  have hmod := fixedPoints_card_mod_prime hp hord
  by_contra h0
  have hzero : α.fixedPoints.card = 0 := by omega
  rw [hzero, Nat.zero_mod] at hmod
  have hdvd81 : p ∣ 81 := Nat.dvd_of_mod_eq_zero hmod.symm
  have hdvd9 : p ∣ 9 := by
    have : 81 = 9 * 9 := rfl
    rw [this] at hdvd81
    exact (hp.dvd_mul.1 hdvd81).elim id id
  have hdvd3 : p ∣ 3 := by
    have : 9 = 3 * 3 := rfl
    rw [this] at hdvd9
    exact (hp.dvd_mul.1 hdvd9).elim id id
  have hle3 : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd3
  omega

theorem fixedPoints_card_lt_81_of_prime {D : Triplane81163 V B} {α : DesignAutomorphism D}
    {p : Nat} (hp : Nat.Prime p) (hord : orderOf α = p) :
    α.fixedPoints.card < 81 := by
  have hle : α.fixedPoints.card ≤ 81 := by
    calc α.fixedPoints.card ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 81 := by rw [Finset.card_univ, D.card_points]
  by_contra hnot
  have heq81 : α.fixedPoints.card = 81 := by omega
  have huniv : α.fixedPoints = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [D.card_points]
    exact heq81
  have hp1 : α.pointPerm = 1 := by
    ext x
    have hx : x ∈ α.fixedPoints := by rw [huniv]; exact Finset.mem_univ x
    exact (α.mem_fixedPoints x).1 hx
  have ha1 : α = 1 := DesignAutomorphism.pointPerm_injective D (by decide) hp1
  rw [ha1, orderOf_one] at hord
  exact hp.ne_one hord.symm

theorem fixedBlock_inter_fixedPoints_mod_prime {D : Triplane81163 V B} {α : DesignAutomorphism D}
    {p : Nat} (hp : Nat.Prime p) (hord : orderOf α = p) {b : B} (hb : b ∈ α.fixedBlocks) :
    (D.inc b ∩ α.fixedPoints).card % p = 16 % p := by
  have hfb : α.blockPerm b = b := (α.mem_fixedBlocks b).1 hb
  have hinv : ∀ x ∈ D.inc b, α.pointPerm x ∈ D.inc b := by
    intro x hx
    have h1 := (α.mem_iff x b).2 hx
    rwa [hfb] at h1
  have h := perm_card_mod_prime_eq_card_fixed hp (pointPerm_pow_eq_one hord) (D.inc b) hinv
  rw [D.block_card b] at h
  have hflt : (D.inc b).filter (fun x => α.pointPerm x = x) = D.inc b ∩ α.fixedPoints := by
    ext x
    simp [DesignAutomorphism.fixedPoints]
  rw [hflt] at h
  exact h.symm

theorem pair_fixedPoints_subset_fixedBlocks {D : Triplane81163 V B} {α : DesignAutomorphism D}
    {p : Nat} (hp : Nat.Prime p) (h3 : 3 < p) (hord : orderOf α = p)
    {x y : V} (hx : x ∈ α.fixedPoints) (hy : y ∈ α.fixedPoints) (hxy : x ≠ y) :
    Finset.univ.filter (fun b : B => x ∈ D.inc b ∧ y ∈ D.inc b) ⊆ α.fixedBlocks := by
  let S : Finset B := Finset.univ.filter (fun b : B => x ∈ D.inc b ∧ y ∈ D.inc b)
  have hfx : α.pointPerm x = x := (α.mem_fixedPoints x).1 hx
  have hfy : α.pointPerm y = y := (α.mem_fixedPoints y).1 hy
  have hinv : ∀ b ∈ S, α.blockPerm b ∈ S := by
    intro b hb
    rcases (Finset.mem_filter.1 hb).2 with ⟨hxb, hyb⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [← hfx]; exact (α.mem_iff x b).2 hxb
    · rw [← hfy]; exact (α.mem_iff y b).2 hyb
  have hmod := perm_card_mod_prime_eq_card_fixed hp (blockPerm_pow_eq_one hord) S hinv
  have hScard : S.card = 3 := D.codegree_card x y hxy
  have hle : (S.filter (fun b => α.blockPerm b = b)).card ≤ 3 := by
    calc (S.filter (fun b => α.blockPerm b = b)).card ≤ S.card := Finset.card_filter_le _ _
      _ = 3 := hScard
  rw [hScard, Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt (by omega)] at hmod
  have heq_set : S.filter (fun b => α.blockPerm b = b) = S :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hScard, ← hmod])
  intro b hb
  change b ∈ S at hb
  rw [← heq_set] at hb
  exact (α.mem_fixedBlocks b).2 (Finset.mem_filter.1 hb).2

theorem inter_fixedBlocks_subset_fixedPoints {D : Triplane81163 V B} {α : DesignAutomorphism D}
    {p : Nat} (hp : Nat.Prime p) (h3 : 3 < p) (hord : orderOf α = p)
    {b₁ b₂ : B} (hb₁ : b₁ ∈ α.fixedBlocks) (hb₂ : b₂ ∈ α.fixedBlocks) (hne : b₁ ≠ b₂) :
    D.inc b₁ ∩ D.inc b₂ ⊆ α.fixedPoints := by
  let α' := DesignAutomorphism.dualHom81 D α
  have hord' : orderOf α' = p := (orderOf_dualHom81_eq α).trans hord
  have hb₁' : b₁ ∈ α'.fixedPoints := by
    simp only [α', DesignAutomorphism.dualHom81, MonoidHom.coe_mk, OneHom.coe_mk,
      DesignAutomorphism.mem_fixedPoints]
    exact (α.mem_fixedBlocks b₁).1 hb₁
  have hb₂' : b₂ ∈ α'.fixedPoints := by
    simp only [α', DesignAutomorphism.dualHom81, MonoidHom.coe_mk, OneHom.coe_mk,
      DesignAutomorphism.mem_fixedPoints]
    exact (α.mem_fixedBlocks b₂).1 hb₂
  have hsub := pair_fixedPoints_subset_fixedBlocks hp h3 hord' hb₁' hb₂' hne
  intro x hx
  rcases Finset.mem_inter.1 hx with ⟨h1, h2⟩
  have hx_in : x ∈ Finset.univ.filter (fun x : V => b₁ ∈ D.dual81.inc x ∧ b₂ ∈ D.dual81.inc x) := by
    simp [SymmetricDesign.dual81, SymmetricDesign.dual, SymmetricDesign.blocksThrough, h1, h2]
  have hxf := hsub hx_in
  simp only [α', DesignAutomorphism.dualHom81, MonoidHom.coe_mk, OneHom.coe_mk,
    DesignAutomorphism.mem_fixedBlocks] at hxf
  exact (α.mem_fixedPoints x).2 hxf

theorem fixedPoint_blocksThrough_inter_fixedBlocks_lt_sixteen
    {D : Triplane81163 V B} {α : DesignAutomorphism D}
    {p : Nat} (hp : Nat.Prime p) (h3 : 3 < p) (hord : orderOf α = p)
    {q : V} (hq : q ∈ α.fixedPoints) :
    (D.blocksThrough q ∩ α.fixedBlocks).card < 16 := by
  have hle : (D.blocksThrough q ∩ α.fixedBlocks).card ≤ 16 := by
    calc (D.blocksThrough q ∩ α.fixedBlocks).card ≤ (D.blocksThrough q).card :=
          Finset.card_le_card Finset.inter_subset_left
      _ = 16 := D.point_degree_sixteen q
  by_contra hnot
  have heq16 : (D.blocksThrough q ∩ α.fixedBlocks).card = 16 := by omega
  have hall : D.blocksThrough q ⊆ α.fixedBlocks := by
    have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [D.point_degree_sixteen q, heq16])
    intro b hb
    rw [← heq] at hb
    exact (Finset.mem_inter.1 hb).2
  have hlt81 : α.fixedPoints.card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ, D.card_points]
    exact fixedPoints_card_lt_81_of_prime hp hord
  obtain ⟨x, _, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt81
  have hqx : q ≠ x := fun h => hx_not (h ▸ hq)
  let S : Finset B := Finset.univ.filter (fun b : B => q ∈ D.inc b ∧ x ∈ D.inc b)
  have hScard : 1 < S.card := by rw [D.codegree_card q x hqx]; decide
  obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.1 hScard
  rcases (Finset.mem_filter.1 hb₁).2 with ⟨hq₁, hx₁⟩
  rcases (Finset.mem_filter.1 hb₂).2 with ⟨hq₂, hx₂⟩
  have hfb₁ : b₁ ∈ α.fixedBlocks := hall ((D.mem_blocksThrough q b₁).2 hq₁)
  have hfb₂ : b₂ ∈ α.fixedBlocks := hall ((D.mem_blocksThrough q b₂).2 hq₂)
  have hx_fix : x ∈ α.fixedPoints :=
    inter_fixedBlocks_subset_fixedPoints hp h3 hord hfb₁ hfb₂ hne (Finset.mem_inter.2 ⟨hx₁, hx₂⟩)
  exact hx_not hx_fix

theorem fixedBlock_inter_fixedPoints_lt_sixteen
    {D : Triplane81163 V B} {α : DesignAutomorphism D}
    {p : Nat} (hp : Nat.Prime p) (h3 : 3 < p) (hord : orderOf α = p)
    {b : B} (hb : b ∈ α.fixedBlocks) :
    (D.inc b ∩ α.fixedPoints).card < 16 := by
  let α' := DesignAutomorphism.dualHom81 D α
  have hord' : orderOf α' = p := (orderOf_dualHom81_eq α).trans hord
  have hb' : b ∈ α'.fixedPoints := by
    simp only [α', DesignAutomorphism.dualHom81, MonoidHom.coe_mk, OneHom.coe_mk,
      DesignAutomorphism.mem_fixedPoints]
    exact (α.mem_fixedBlocks b).1 hb
  have h := fixedPoint_blocksThrough_inter_fixedBlocks_lt_sixteen hp h3 hord' hb'
  have hflt : D.dual81.blocksThrough b ∩ α'.fixedBlocks = D.inc b ∩ α.fixedPoints := by
    ext x
    simp only [Finset.mem_inter, SymmetricDesign.mem_blocksThrough,
      DesignAutomorphism.mem_fixedBlocks, DesignAutomorphism.mem_fixedPoints]
    have h1 : b ∈ D.dual81.inc x ↔ x ∈ D.inc b := D.mem_blocksThrough x b
    have h2 : α'.blockPerm x = x ↔ α.pointPerm x = x := Iff.rfl
    exact and_congr h1 h2
  rwa [hflt] at h

theorem fixed_pair_double_count {D : Triplane81163 V B} {α : DesignAutomorphism D}
    {p : Nat} (hp : Nat.Prime p) (h3 : 3 < p) (hord : orderOf α = p) :
    ∑ b ∈ α.fixedBlocks,
      ((D.inc b ∩ α.fixedPoints).card * ((D.inc b ∩ α.fixedPoints).card - 1)) =
    3 * α.fixedPoints.card * (α.fixedPoints.card - 1) := by
  let triples : Finset ((V × V) × B) :=
    ((α.fixedPoints ×ˢ α.fixedPoints) ×ˢ α.fixedBlocks).filter
      (fun t => t.1.1 ≠ t.1.2 ∧ t.1.1 ∈ D.inc t.2 ∧ t.1.2 ∈ D.inc t.2)
  have h_by_b :
      triples.card =
      ∑ b ∈ α.fixedBlocks,
        ((D.inc b ∩ α.fixedPoints).card * ((D.inc b ∩ α.fixedPoints).card - 1)) := by
    dsimp [triples]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    let Kb := D.inc b ∩ α.fixedPoints
    have hbij :
        ((α.fixedPoints ×ˢ α.fixedPoints).filter
          (fun xy : V × V => xy.1 ≠ xy.2 ∧ xy.1 ∈ D.inc b ∧ xy.2 ∈ D.inc b)).card =
        ((Kb ×ˢ Kb).filter (fun xy : V × V => xy.1 ≠ xy.2)).card := by
      congr 1
      ext ⟨x, y⟩
      simp only [Kb, Finset.mem_filter, Finset.mem_product, Finset.mem_inter]
      tauto
    rw [hbij, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    have hinner : ∀ x ∈ Kb, (∑ y ∈ Kb, if x ≠ y then (1 : Nat) else 0) = Kb.card - 1 := by
      intro x hx
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      have hfeq : Kb.filter (fun y => x ≠ y) = Kb.erase x := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_erase]
        tauto
      rw [hfeq, Finset.card_erase_of_mem hx]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.nsmul_eq_mul]
  have h_by_xy :
      triples.card = 3 * α.fixedPoints.card * (α.fixedPoints.card - 1) := by
    dsimp [triples]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    have hxy_eval :
        ∀ xy ∈ α.fixedPoints ×ˢ α.fixedPoints,
          (∑ b ∈ α.fixedBlocks,
            if xy.1 ≠ xy.2 ∧ xy.1 ∈ D.inc b ∧ xy.2 ∈ D.inc b then (1 : Nat) else 0) =
          if xy.1 ≠ xy.2 then 3 else 0 := by
      intro ⟨x, y⟩ hxy_mem
      rcases Finset.mem_product.1 hxy_mem with ⟨hx, hy⟩
      by_cases hne : x ≠ y
      · have hite : (if x ≠ y then (3 : Nat) else 0) = 3 := by simp [hne]
        rw [hite, ← Finset.sum_filter, ← Finset.card_eq_sum_ones]
        have hsub := pair_fixedPoints_subset_fixedBlocks hp h3 hord hx hy hne
        have hfeq :
            α.fixedBlocks.filter (fun b => x ≠ y ∧ x ∈ D.inc b ∧ y ∈ D.inc b) =
            Finset.univ.filter (fun b => x ∈ D.inc b ∧ y ∈ D.inc b) := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2.2,
            fun h => ⟨hsub (Finset.mem_filter.2 ⟨Finset.mem_univ b, h⟩), hne, h⟩⟩
        rw [hfeq]
        exact D.codegree_card x y hne
      · simp [hne]
    rw [Finset.sum_congr rfl hxy_eval, Finset.sum_product]
    have hx_eval :
        ∀ x ∈ α.fixedPoints,
          (∑ y ∈ α.fixedPoints, if x ≠ y then (3 : Nat) else 0) =
          (α.fixedPoints.card - 1) * 3 := by
      intro x hx
      rw [← Finset.sum_filter]
      have hfeq : α.fixedPoints.filter (fun y => x ≠ y) = α.fixedPoints.erase x := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_erase]
        tauto
      rw [hfeq, Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_erase_of_mem hx]
    rw [Finset.sum_congr rfl hx_eval, Finset.sum_const, Nat.nsmul_eq_mul]
    rw [← Nat.mul_assoc, Nat.mul_comm (α.fixedPoints.card * (α.fixedPoints.card - 1)) 3,
      Nat.mul_assoc]
  omega

theorem disjoint_nonfixed_tails_sum_le {D : Triplane81163 V B} {α : DesignAutomorphism D}
    {p : Nat} (hp : Nat.Prime p) (h3 : 3 < p) (hord : orderOf α = p) :
    ∑ b ∈ α.fixedBlocks, (16 - (D.inc b ∩ α.fixedPoints).card) ≤ 81 - α.fixedPoints.card := by
  have hdisj :
      Set.PairwiseDisjoint (α.fixedBlocks : Set B) (fun b => D.inc b \ α.fixedPoints) := by
    intro b₁ hb₁ b₂ hb₂ hne
    change Disjoint (D.inc b₁ \ α.fixedPoints) (D.inc b₂ \ α.fixedPoints)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_sdiff.1 hx₁ with ⟨hxb₁, hx_not⟩
    rcases Finset.mem_sdiff.1 hx₂ with ⟨hxb₂, _⟩
    exact hx_not (inter_fixedBlocks_subset_fixedPoints hp h3 hord hb₁ hb₂ hne
      (Finset.mem_inter.2 ⟨hxb₁, hxb₂⟩))
  have hsub :
      α.fixedBlocks.biUnion (fun b => D.inc b \ α.fixedPoints) ⊆ Finset.univ \ α.fixedPoints := by
    intro x hx
    rcases Finset.mem_biUnion.1 hx with ⟨b, _, hxb⟩
    exact Finset.mem_sdiff.2 ⟨Finset.mem_univ x, (Finset.mem_sdiff.1 hxb).2⟩
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj,
    Finset.card_sdiff_of_subset (Finset.subset_univ α.fixedPoints),
    Finset.card_univ, D.card_points] at hcard_le
  have hterm :
      ∀ b ∈ α.fixedBlocks, (D.inc b \ α.fixedPoints).card = 16 - (D.inc b ∩ α.fixedPoints).card := by
    intro b _
    rw [Finset.card_sdiff, Finset.inter_comm, D.block_card b]
  rwa [Finset.sum_congr rfl hterm] at hcard_le

/-- No symmetric `2-(81, 16, 3)` design admits an automorphism of prime order `p ≥ 17`. -/
theorem no_prime_ge_seventeen_automorphism (D : Triplane81163 V B) (α : DesignAutomorphism D)
    {p : Nat} (hp : Nat.Prime p) (hp17 : 17 ≤ p) : orderOf α ≠ p := by
  intro hord
  have hf_pos : 0 < α.fixedBlocks.card := by
    rw [← α.card_fixedPoints_eq_card_fixedBlocks81]
    exact fixedPoints_card_pos_of_prime_gt_three hp (by omega) hord
  obtain ⟨b, hb⟩ := Finset.card_pos.1 hf_pos
  have hk_lt := fixedBlock_inter_fixedPoints_lt_sixteen hp (by omega) hord hb
  have hk_mod := fixedBlock_inter_fixedPoints_mod_prime hp hord hb
  have h16 : 16 % p = 16 := Nat.mod_eq_of_lt (by omega)
  have hk : (D.inc b ∩ α.fixedPoints).card % p = (D.inc b ∩ α.fixedPoints).card :=
    Nat.mod_eq_of_lt (by omega)
  omega

/-- No symmetric `2-(81, 16, 3)` design admits an automorphism of order `11`. -/
theorem no_order_eleven_automorphism (D : Triplane81163 V B) (α : DesignAutomorphism D) :
    orderOf α ≠ 11 := by
  intro hord
  have hp11 : Nat.Prime 11 := by decide
  have hf_pos : 0 < α.fixedPoints.card :=
    fixedPoints_card_pos_of_prime_gt_three hp11 (by decide) hord
  have hpair := fixed_pair_double_count hp11 (by decide) hord
  have hk5 : ∀ b ∈ α.fixedBlocks,
      (D.inc b ∩ α.fixedPoints).card * ((D.inc b ∩ α.fixedPoints).card - 1) = 20 := by
    intro b hb
    have hlt := fixedBlock_inter_fixedPoints_lt_sixteen hp11 (by decide) hord hb
    have hmod := fixedBlock_inter_fixedPoints_mod_prime hp11 hord hb
    have hk : (D.inc b ∩ α.fixedPoints).card = 5 := by omega
    rw [hk]
  rw [Finset.sum_congr rfl hk5, Finset.sum_const, Nat.nsmul_eq_mul,
    ← α.card_fixedPoints_eq_card_fixedBlocks81] at hpair
  have h20 : α.fixedPoints.card * 20 = α.fixedPoints.card * (3 * (α.fixedPoints.card - 1)) := by
    calc α.fixedPoints.card * 20 = 3 * α.fixedPoints.card * (α.fixedPoints.card - 1) := hpair
      _ = α.fixedPoints.card * (3 * (α.fixedPoints.card - 1)) := by
          rw [Nat.mul_comm 3 α.fixedPoints.card, Nat.mul_assoc]
  have hdiv : 20 = 3 * (α.fixedPoints.card - 1) := Nat.eq_of_mul_eq_mul_left hf_pos h20
  omega

/-- No symmetric `2-(81, 16, 3)` design admits an automorphism of order `7`. -/
theorem no_order_seven_automorphism (D : Triplane81163 V B) (α : DesignAutomorphism D) :
    orderOf α ≠ 7 := by
  intro hord
  have hp7 : Nat.Prime 7 := by decide
  have hf_mod := fixedPoints_card_mod_prime hp7 hord
  have hf_gt1 : 1 < α.fixedBlocks.card := by
    rw [← α.card_fixedPoints_eq_card_fixedBlocks81]
    omega
  have hk9 : ∀ b ∈ α.fixedBlocks, (D.inc b ∩ α.fixedPoints).card = 9 := by
    intro b hb
    obtain ⟨b', hb', hne⟩ := Finset.exists_mem_ne hf_gt1 b
    have hsub := inter_fixedBlocks_subset_fixedPoints hp7 (by decide) hord hb hb' hne.symm
    have hge3 : 3 ≤ (D.inc b ∩ α.fixedPoints).card := by
      have hsub2 : D.inc b ∩ D.inc b' ⊆ D.inc b ∩ α.fixedPoints :=
        Finset.subset_inter Finset.inter_subset_left hsub
      calc 3 = (D.inc b ∩ D.inc b').card := (D.inter_card b b' hne.symm).symm
        _ ≤ (D.inc b ∩ α.fixedPoints).card := Finset.card_le_card hsub2
    have hlt := fixedBlock_inter_fixedPoints_lt_sixteen hp7 (by decide) hord hb
    have hmod := fixedBlock_inter_fixedPoints_mod_prime hp7 hord hb
    omega
  have hpair := fixed_pair_double_count hp7 (by decide) hord
  have htail := disjoint_nonfixed_tails_sum_le hp7 (by decide) hord
  have hp_congr : ∀ b ∈ α.fixedBlocks,
      (D.inc b ∩ α.fixedPoints).card * ((D.inc b ∩ α.fixedPoints).card - 1) = 72 := by
    intro b hb; rw [hk9 b hb]
  have ht_congr : ∀ b ∈ α.fixedBlocks, 16 - (D.inc b ∩ α.fixedPoints).card = 7 := by
    intro b hb; rw [hk9 b hb]
  rw [Finset.sum_congr rfl hp_congr, Finset.sum_const, Nat.nsmul_eq_mul,
    ← α.card_fixedPoints_eq_card_fixedBlocks81] at hpair
  rw [Finset.sum_congr rfl ht_congr, Finset.sum_const, Nat.nsmul_eq_mul,
    ← α.card_fixedPoints_eq_card_fixedBlocks81] at htail
  have hf_pos : 0 < α.fixedPoints.card := by omega
  have h72 : α.fixedPoints.card * 72 = α.fixedPoints.card * (3 * (α.fixedPoints.card - 1)) := by
    calc α.fixedPoints.card * 72 = 3 * α.fixedPoints.card * (α.fixedPoints.card - 1) := hpair
      _ = α.fixedPoints.card * (3 * (α.fixedPoints.card - 1)) := by
          rw [Nat.mul_comm 3 α.fixedPoints.card, Nat.mul_assoc]
  have hdiv : 72 = 3 * (α.fixedPoints.card - 1) := Nat.eq_of_mul_eq_mul_left hf_pos h72
  omega

/-- Every order-`5` automorphism of a symmetric `2-(81, 16, 3)` design fixes uniquely one point
and uniquely one block. -/
theorem card_fixedPoints_eq_one_of_order_five (D : Triplane81163 V B) (α : DesignAutomorphism D)
    (hord : orderOf α = 5) :
    α.fixedPoints.card = 1 ∧ α.fixedBlocks.card = 1 := by
  have hp5 : Nat.Prime 5 := by decide
  have hf_mod := fixedPoints_card_mod_prime hp5 hord
  have hf_lt81 := fixedPoints_card_lt_81_of_prime hp5 hord
  have hf_eq1 : α.fixedPoints.card = 1 := by
    by_contra hne1
    have hf_gt1 : 1 < α.fixedBlocks.card := by
      rw [← α.card_fixedPoints_eq_card_fixedBlocks81]
      omega
    have hk_6_11 : ∀ b ∈ α.fixedBlocks,
        (D.inc b ∩ α.fixedPoints).card = 6 ∨ (D.inc b ∩ α.fixedPoints).card = 11 := by
      intro b hb
      obtain ⟨b', hb', hne⟩ := Finset.exists_mem_ne hf_gt1 b
      have hsub := inter_fixedBlocks_subset_fixedPoints hp5 (by decide) hord hb hb' hne.symm
      have hge3 : 3 ≤ (D.inc b ∩ α.fixedPoints).card := by
        calc 3 = (D.inc b ∩ D.inc b').card := (D.inter_card b b' hne.symm).symm
          _ ≤ (D.inc b ∩ α.fixedPoints).card :=
              Finset.card_le_card (Finset.subset_inter Finset.inter_subset_left hsub)
      have hlt := fixedBlock_inter_fixedPoints_lt_sixteen hp5 (by decide) hord hb
      have hmod := fixedBlock_inter_fixedPoints_mod_prime hp5 hord hb
      omega
    let B11 := α.fixedBlocks.filter (fun b => (D.inc b ∩ α.fixedPoints).card = 11)
    let B6 := α.fixedBlocks.filter (fun b => ¬ (D.inc b ∩ α.fixedPoints).card = 11)
    have hB_card : B11.card + B6.card = α.fixedPoints.card := by
      have hpart := Finset.sum_filter_add_sum_filter_not
        (s := α.fixedBlocks) (p := fun b => (D.inc b ∩ α.fixedPoints).card = 11)
        (f := fun _ => (1 : Nat))
      simp only [← Finset.card_eq_sum_ones, α.card_fixedPoints_eq_card_fixedBlocks81.symm] at hpart
      exact hpart
    have hpair := fixed_pair_double_count hp5 (by decide) hord
    rw [← Finset.sum_filter_add_sum_filter_not α.fixedBlocks
      (fun b => (D.inc b ∩ α.fixedPoints).card = 11)] at hpair
    have hp11 : ∑ b ∈ B11,
        ((D.inc b ∩ α.fixedPoints).card * ((D.inc b ∩ α.fixedPoints).card - 1)) = B11.card * 110 := by
      have hc : ∀ b ∈ B11,
          (D.inc b ∩ α.fixedPoints).card * ((D.inc b ∩ α.fixedPoints).card - 1) = 110 := by
        intro b hb; rw [(Finset.mem_filter.1 hb).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.nsmul_eq_mul]
    have hp6 : ∑ b ∈ B6,
        ((D.inc b ∩ α.fixedPoints).card * ((D.inc b ∩ α.fixedPoints).card - 1)) = B6.card * 30 := by
      have hc : ∀ b ∈ B6,
          (D.inc b ∩ α.fixedPoints).card * ((D.inc b ∩ α.fixedPoints).card - 1) = 30 := by
        intro b hb
        rcases Finset.mem_filter.1 hb with ⟨hbf, hnot11⟩
        have h6 : (D.inc b ∩ α.fixedPoints).card = 6 := (hk_6_11 b hbf).resolve_right hnot11
        rw [h6]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.nsmul_eq_mul]
    dsimp [B11, B6] at hp11 hp6
    rw [hp11, hp6] at hpair
    have htail := disjoint_nonfixed_tails_sum_le hp5 (by decide) hord
    rw [← Finset.sum_filter_add_sum_filter_not α.fixedBlocks
      (fun b => (D.inc b ∩ α.fixedPoints).card = 11)] at htail
    have ht11 : ∑ b ∈ B11, (16 - (D.inc b ∩ α.fixedPoints).card) = B11.card * 5 := by
      have hc : ∀ b ∈ B11, 16 - (D.inc b ∩ α.fixedPoints).card = 5 := by
        intro b hb; rw [(Finset.mem_filter.1 hb).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.nsmul_eq_mul]
    have ht6 : ∑ b ∈ B6, (16 - (D.inc b ∩ α.fixedPoints).card) = B6.card * 10 := by
      have hc : ∀ b ∈ B6, 16 - (D.inc b ∩ α.fixedPoints).card = 10 := by
        intro b hb
        rcases Finset.mem_filter.1 hb with ⟨hbf, hnot11⟩
        have h6 : (D.inc b ∩ α.fixedPoints).card = 6 := (hk_6_11 b hbf).resolve_right hnot11
        rw [h6]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.nsmul_eq_mul]
    dsimp [B11, B6] at ht11 ht6
    rw [ht11, ht6] at htail
    set f := α.fixedPoints.card
    set n := B11.card
    have hf_ge2 : 2 ≤ f := by omega
    have hn_le : n ≤ f := by omega
    have hb6_eq : B6.card = f - n := by omega
    rw [hb6_eq] at hpair htail
    have hle110 : 3 * f * (f - 1) ≤ f * 110 := by
      calc 3 * f * (f - 1) = n * 110 + (f - n) * 30 := hpair.symm
        _ ≤ n * 110 + (f - n) * 110 := by omega
        _ = f * 110 := by omega
    have hdiv110 : 3 * (f - 1) ≤ 110 := by
      have hmul : f * (3 * (f - 1)) ≤ f * 110 := by
        calc f * (3 * (f - 1)) = 3 * f * (f - 1) := by rw [← Nat.mul_assoc, Nat.mul_comm f 3]
          _ ≤ f * 110 := hle110
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    have hf_cases : f = 6 ∨ f = 11 ∨ f = 16 ∨ f = 21 ∨ f = 26 ∨ f = 31 ∨ f = 36 := by omega
    rcases hf_cases with h | h | h | h | h | h | h <;> (rw [h] at hpair htail hn_le; omega)
  exact ⟨hf_eq1, α.card_fixedPoints_eq_card_fixedBlocks81.symm.trans hf_eq1⟩

/-- `25` does not divide `|Aut(D)|` for any symmetric `2-(81, 16, 3)` design `D`. -/
theorem not_twentyfive_dvd_card_aut (D : Triplane81163 V B) :
    ¬ 25 ∣ Fintype.card (DesignAutomorphism D) := by
  intro hdvd25
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hdvd_nat : 5 ^ 2 ∣ Nat.card (DesignAutomorphism D) := by
    rw [Nat.card_eq_fintype_card]
    exact hdvd25
  obtain ⟨K, hK_card⟩ := Sylow.exists_subgroup_card_pow_prime 5 (G := DesignAutomorphism D) hdvd_nat
  have : IsMulCommutative K := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) hK_card
  let _ : Fintype K := Fintype.ofFinite K
  have hK_fcard : Fintype.card K = 25 := by
    rw [← Nat.card_eq_fintype_card, hK_card]
    rfl
  have hdvd5 : 5 ∣ Fintype.card K := by rw [hK_fcard]; decide
  obtain ⟨β, hβ_ord⟩ := exists_prime_orderOf_dvd_card (G := K) 5 hdvd5
  have hβG_ord : orderOf (β : DesignAutomorphism D) = 5 := by
    rw [Subgroup.orderOf_coe, hβ_ord]
  have hβ_fix1 := (card_fixedPoints_eq_one_of_order_five D β.1 hβG_ord).1
  obtain ⟨p₀, hp₀_eq⟩ := Finset.card_eq_one.1 hβ_fix1
  have hp₀_mem : p₀ ∈ β.1.fixedPoints := by rw [hp₀_eq]; exact Finset.mem_singleton_self p₀
  have hK_fixes_p₀ : ∀ g : K, g.1.pointPerm p₀ = p₀ := by
    intro g
    have hcomm : g * β = β * g := mul_comm' g β
    have hcomm_val : g.1.pointPerm (β.1.pointPerm p₀) = β.1.pointPerm (g.1.pointPerm p₀) := by
      have hc := congrArg (fun k : K => k.1.pointPerm p₀) hcomm
      exact hc
    have hβp₀ : β.1.pointPerm p₀ = p₀ := (β.1.mem_fixedPoints p₀).1 hp₀_mem
    rw [hβp₀] at hcomm_val
    have hgp₀_in : g.1.pointPerm p₀ ∈ β.1.fixedPoints :=
      (β.1.mem_fixedPoints _).2 hcomm_val.symm
    rw [hp₀_eq] at hgp₀_in
    exact Finset.mem_singleton.1 hgp₀_in
  have hK_free : ∀ x : V, x ≠ p₀ → ∀ g : K, g.1.pointPerm x = x → g = 1 := by
    intro x hx g hgx
    by_contra hg1
    have hord_dvd : orderOf g ∣ 25 := by
      rw [← hK_fcard]
      exact orderOf_dvd_card
    have hord_ne1 : orderOf g ≠ 1 := fun h1 => hg1 (orderOf_eq_one_iff.1 h1)
    have hord_pos : 0 < orderOf g := orderOf_pos g
    have hcases : orderOf g = 5 ∨ orderOf g = 25 := by
      rcases hord_dvd with ⟨m, hm⟩
      have hle25 : orderOf g ≤ 25 := Nat.le_of_dvd (by decide) ⟨m, hm⟩
      have hcheck : ∀ d : Fin 26, (0 < d.1 ∧ d.1 ≠ 1 ∧ d.1 ∣ 25) → d.1 = 5 ∨ d.1 = 25 := by
        decide
      exact hcheck ⟨orderOf g, by omega⟩ ⟨hord_pos, hord_ne1, ⟨m, hm⟩⟩
    have hex_ord5 : ∃ h : K, orderOf h = 5 ∧ h.1.pointPerm x = x := by
      rcases hcases with h5 | h25
      · exact ⟨g, h5, hgx⟩
      · refine ⟨g ^ 5, ?_, ?_⟩
        · rw [orderOf_pow' g (by decide), h25]
          decide
        · have hpow5 : (g ^ 5).1.pointPerm = g.1.pointPerm ^ 5 := rfl
          rw [hpow5]
          exact perm_pow_mul_apply_of_fix (b := 1) (by simpa using hgx) 5
    rcases hex_ord5 with ⟨h, hh_ord, hhx⟩
    have hhG_ord : orderOf h.1 = 5 := by rw [Subgroup.orderOf_coe, hh_ord]
    have hh_fix1 := (card_fixedPoints_eq_one_of_order_five D h.1 hhG_ord).1
    have hp₀_h : p₀ ∈ h.1.fixedPoints := (h.1.mem_fixedPoints p₀).2 (hK_fixes_p₀ h)
    have hx_h : x ∈ h.1.fixedPoints := (h.1.mem_fixedPoints x).2 hhx
    have hgt1 : 1 < h.1.fixedPoints.card :=
      Finset.one_lt_card.2 ⟨x, hx_h, p₀, hp₀_h, hx⟩
    omega
  let U : Finset V := Finset.univ.erase p₀
  have hU_card : U.card = 80 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ, D.card_points]
  let korb (x : V) : Finset V := (Finset.univ : Finset K).image (fun g => g.1.pointPerm x)
  have hkorb_sub : ∀ x ∈ U, korb x ⊆ U := by
    intro x hx y hy
    rcases Finset.mem_image.1 hy with ⟨g, _, rfl⟩
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
    intro heq
    have hp0 := hK_fixes_p₀ g
    exact (Finset.ne_of_mem_erase hx) (g.1.pointPerm.injective (heq.trans hp0.symm))
  have hkorb_card : ∀ x ∈ U, (korb x).card = 25 := by
    intro x hx
    dsimp [korb]
    rw [Finset.card_image_of_injOn, Finset.card_univ, hK_fcard]
    intro g₁ _ g₂ _ h12
    have hfix : (g₁⁻¹ * g₂).1.pointPerm x = x := by
      change g₁.1.pointPerm⁻¹ (g₂.1.pointPerm x) = x
      apply g₁.1.pointPerm.injective
      rw [show g₁.1.pointPerm (g₁.1.pointPerm⁻¹ (g₂.1.pointPerm x)) = g₂.1.pointPerm x from by
        change (g₁.1.pointPerm * g₁.1.pointPerm⁻¹) (g₂.1.pointPerm x) = g₂.1.pointPerm x
        rw [mul_inv_cancel]; rfl]
      exact h12.symm
    have heq1 := hK_free x (Finset.ne_of_mem_erase hx) (g₁⁻¹ * g₂) hfix
    exact inv_mul_eq_one.1 heq1
  have hkorb_eq_or_disj : ∀ x y : V, y ∈ korb x → korb y = korb x := by
    intro x y hy
    rcases Finset.mem_image.1 hy with ⟨g₀, _, rfl⟩
    ext z
    simp only [korb, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨g * g₀, rfl⟩
    · rintro ⟨g, rfl⟩
      refine ⟨g * g₀⁻¹, ?_⟩
      change (g.1.pointPerm * g₀.1.pointPerm⁻¹ * g₀.1.pointPerm) x = g.1.pointPerm x
      rw [mul_assoc, inv_mul_cancel, mul_one]
  have hdvd_ind : ∀ n : Nat, ∀ S : Finset V, S.card = n → S ⊆ U →
      (∀ x ∈ S, korb x ⊆ S) → 25 ∣ S.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro S hSc hSU hScl
        by_cases hne : S.Nonempty
        · obtain ⟨x, hx⟩ := hne
          have hsub : korb x ⊆ S := hScl x hx
          have hc25 : (korb x).card = 25 := hkorb_card x (hSU hx)
          let S' := S \ korb x
          have hle25 : 25 ≤ n := by
            rw [← hSc, ← hc25]; exact Finset.card_le_card hsub
          have hS'c : S'.card = n - 25 := by
            dsimp [S']; rw [Finset.card_sdiff_of_subset hsub, hSc, hc25]
          have hS'cl : ∀ y ∈ S', korb y ⊆ S' := by
            intro y hy z hz
            rcases Finset.mem_sdiff.1 hy with ⟨hyS, hy_not⟩
            refine Finset.mem_sdiff.2 ⟨hScl y hyS hz, ?_⟩
            intro hz_in
            have heq1 := hkorb_eq_or_disj x z hz_in
            have heq2 := hkorb_eq_or_disj y z hz
            apply hy_not
            rw [← heq1, heq2]
            exact Finset.mem_image.2 ⟨1, Finset.mem_univ 1, rfl⟩
          have hd' : 25 ∣ S'.card :=
            ih S'.card (by omega) S' rfl (Finset.sdiff_subset.trans hSU) hS'cl
          have hsum : S.card = S'.card + 25 := by omega
          rw [hsum]
          exact Nat.dvd_add hd' (dvd_refl 25)
        · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
          exact Nat.dvd_zero 25
  have hdvd80 : 25 ∣ 80 := by
    rw [← hU_card]
    exact hdvd_ind U.card U rfl (Finset.Subset.refl U) hkorb_sub
  omega

/-- Every order-`13` automorphism of a symmetric `2-(81, 16, 3)` design fixes exactly `3` points
and `3` blocks, and every fixed block contains all `3` fixed points. -/
theorem card_fixedPoints_eq_three_of_order_thirteen
    (D : Triplane81163 V B) (α : DesignAutomorphism D) (hord : orderOf α = 13) :
    α.fixedPoints.card = 3 ∧ α.fixedBlocks.card = 3 ∧
      (∀ b ∈ α.fixedBlocks, α.fixedPoints ⊆ D.inc b) := by
  have hp13 : Nat.Prime 13 := by decide
  have hf_pos := fixedPoints_card_pos_of_prime_gt_three hp13 (by decide) hord
  have hk3 : ∀ b ∈ α.fixedBlocks, (D.inc b ∩ α.fixedPoints).card = 3 := by
    intro b hb
    have hlt := fixedBlock_inter_fixedPoints_lt_sixteen hp13 (by decide) hord hb
    have hmod := fixedBlock_inter_fixedPoints_mod_prime hp13 hord hb
    omega
  have hpair := fixed_pair_double_count hp13 (by decide) hord
  have hp_congr : ∀ b ∈ α.fixedBlocks,
      (D.inc b ∩ α.fixedPoints).card * ((D.inc b ∩ α.fixedPoints).card - 1) = 6 := by
    intro b hb; rw [hk3 b hb]
  rw [Finset.sum_congr rfl hp_congr, Finset.sum_const, Nat.nsmul_eq_mul,
    ← α.card_fixedPoints_eq_card_fixedBlocks81] at hpair
  have h6 : α.fixedPoints.card * 6 = α.fixedPoints.card * (3 * (α.fixedPoints.card - 1)) := by
    calc α.fixedPoints.card * 6 = 3 * α.fixedPoints.card * (α.fixedPoints.card - 1) := hpair
      _ = α.fixedPoints.card * (3 * (α.fixedPoints.card - 1)) := by
          rw [Nat.mul_comm 3 α.fixedPoints.card, Nat.mul_assoc]
  have hdiv : 6 = 3 * (α.fixedPoints.card - 1) := Nat.eq_of_mul_eq_mul_left hf_pos h6
  have hf3 : α.fixedPoints.card = 3 := by omega
  have hfb3 : α.fixedBlocks.card = 3 := α.card_fixedPoints_eq_card_fixedBlocks81.symm.trans hf3
  refine ⟨hf3, hfb3, ?_⟩
  intro b hb
  have heq : D.inc b ∩ α.fixedPoints = α.fixedPoints :=
    Finset.eq_of_subset_of_card_le
      (Finset.inter_subset_right (s₁ := D.inc b) (s₂ := α.fixedPoints))
      (by rw [hk3 b hb, hf3])
  intro x hx
  rw [← heq] at hx
  exact (Finset.mem_inter.1 hx).1

end TriplanePrimeSpectrum

end TruthMines.SymmetricDesign81163
