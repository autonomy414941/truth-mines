module

public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import TruthMines.SidonDistinctDistanceConstant.CertificateChecker
public import TruthMines.SidonDistinctDistanceConstant.SidonDefs

/-!
# Infinite Doubling Completion of Finite Sidon Sets and Certified Lower Bound

Given any nonempty finite positive Sidon set `K ⊆ ℕ⁺` with maximum element `top = K.max'`, Riblet
and Schehr (`arXiv:2505.20851v2`, §5) observed that adjoining all positive binary multiples of
`top`,
`doublingCompletion K top = K ∪ { 2^m * top | m ≥ 1 }`,
produces an infinite positive Sidon set. We formalize this theorem unconditionally by partitioning
all positive differences `y - x` (`x < y`) into three mutually disjoint arithmetic regimes:

1. `y ≤ top` (`x, y ∈ K`): `y - x < top`,
2. `x < top < y` (`x ∈ K`, `y = 2^m * top` with `m ≥ 1`): `top < y - x` and `(y - x) % top ≠ 0`,
3. `top ≤ x < y` (`x = 2^e * top`, `y = 2^f * top` with `0 ≤ e < f`): `top ≤ y - x` and
   `(y - x) % top = 0`, where `2^f - 2^e` uniquely determines `(e, f)` by binary parity.

We also implement a pure-kernel Mathlib-free `BitTrie` Sidon verifier
(`checkPositiveSidonTrie`) certifying the `130`-element initial segment of Kleinwaks's Sidon
sequence (`OEIS A384729`, June 2025), establishing an explicit positive Sidon `Finset` (and
infinite positive Sidon completion) whose reciprocal sum strictly exceeds
`43201 / 20000 = 2.16005 > 54 / 25 = 2.16`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.SidonDistinctDistanceConstant

/-- Adjoins `{ 2^m * top | m ≥ 1 }` to a finite Sidon set `K`. -/
def doublingCompletion (K : Finset ℕ) (top : ℕ) : Set ℕ :=
  (K : Set ℕ) ∪ { n : ℕ | ∃ m : ℕ, 1 ≤ m ∧ n = 2 ^ m * top }

private theorem pow_two_strictMono {a b : ℕ} (hab : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by omega : 1 < 2) hab

private theorem pow_two_cross_contradiction {a b c d : ℕ}
    (hac : a < c) (hab : a < b) (hcd : c < d)
    (hcross : 2 ^ b + 2 ^ c = 2 ^ d + 2 ^ a) : False := by
  have hb_eq : 2 ^ b = 2 ^ a * (2 * 2 ^ (b - a - 1)) := by
    calc
      2 ^ b = 2 ^ (a + (1 + (b - a - 1))) := by congr 1; omega
      _ = 2 ^ a * (2 * 2 ^ (b - a - 1)) := by rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
  have hc_eq : 2 ^ c = 2 ^ a * (2 * 2 ^ (c - a - 1)) := by
    calc
      2 ^ c = 2 ^ (a + (1 + (c - a - 1))) := by congr 1; omega
      _ = 2 ^ a * (2 * 2 ^ (c - a - 1)) := by rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
  have hd_eq : 2 ^ d = 2 ^ a * (2 * 2 ^ (d - a - 1)) := by
    calc
      2 ^ d = 2 ^ (a + (1 + (d - a - 1))) := by congr 1; omega
      _ = 2 ^ a * (2 * 2 ^ (d - a - 1)) := by rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
  have ha_pos : 0 < 2 ^ a := Nat.pos_of_ne_zero (by positivity)
  have hmul_eq :
      2 ^ a * (2 * (2 ^ (b - a - 1) + 2 ^ (c - a - 1))) =
        2 ^ a * (2 * 2 ^ (d - a - 1) + 1) := by
    calc
      2 ^ a * (2 * (2 ^ (b - a - 1) + 2 ^ (c - a - 1))) =
          2 ^ a * (2 * 2 ^ (b - a - 1)) + 2 ^ a * (2 * 2 ^ (c - a - 1)) := by ring
      _ = 2 ^ b + 2 ^ c := by rw [← hb_eq, ← hc_eq]
      _ = 2 ^ d + 2 ^ a := hcross
      _ = 2 ^ a * (2 * 2 ^ (d - a - 1)) + 2 ^ a * 1 := by rw [← hd_eq, mul_one]
      _ = 2 ^ a * (2 * 2 ^ (d - a - 1) + 1) := by ring
  have hcancel := Nat.eq_of_mul_eq_mul_left ha_pos hmul_eq
  omega

/-- Distinctness of positive differences among powers of `2`. -/
theorem pow_two_sub_inj {a b c d : ℕ} (hab : a < b) (hcd : c < d)
    (hdiff : 2 ^ b - 2 ^ a = 2 ^ d - 2 ^ c) : a = c ∧ b = d := by
  have hlt_ab : 2 ^ a < 2 ^ b := pow_two_strictMono hab
  have hlt_cd : 2 ^ c < 2 ^ d := pow_two_strictMono hcd
  have hcross : 2 ^ b + 2 ^ c = 2 ^ d + 2 ^ a := by omega
  rcases lt_trichotomy a c with hac | rfl | hca
  · exact False.elim (pow_two_cross_contradiction hac hab hcd hcross)
  · refine ⟨rfl, ?_⟩
    have hpow_eq : 2 ^ b = 2 ^ d := by omega
    rcases lt_trichotomy b d with hbd | h | hdb
    · exact absurd hpow_eq (ne_of_lt (pow_two_strictMono hbd))
    · exact h
    · exact absurd hpow_eq (ne_of_gt (pow_two_strictMono hdb))
  · exact False.elim (pow_two_cross_contradiction hca hcd hab hcross.symm)

private theorem mem_doublingCompletion_cases {K : Finset ℕ} (hne : K.Nonempty) {u : ℕ}
    (hu : u ∈ doublingCompletion K (K.max' hne)) :
    (u ∈ K ∧ u < K.max' hne) ∨ ∃ e : ℕ, u = 2 ^ e * K.max' hne := by
  let top := K.max' hne
  rcases hu with huK | ⟨m, _, rfl⟩
  · have hle : u ≤ top := Finset.le_max' K u huK
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact Or.inr ⟨0, by simp [top]⟩
    · exact Or.inl ⟨huK, hlt⟩
  · exact Or.inr ⟨m, rfl⟩

/-- **Riblet–Schehr Infinite Doubling Completion Theorem**:
For any nonempty finite positive Sidon set `K`, adjoining `{ 2^m * K.max' | m ≥ 1 }` yields an
infinite positive Sidon set containing `K`. -/
theorem isPositiveSidonSet_doublingCompletion {K : Finset ℕ}
    (hK : IsPositiveSidonFinset K) (hne : K.Nonempty) :
    IsPositiveSidonSet (doublingCompletion K (K.max' hne)) ∧
      (doublingCompletion K (K.max' hne)).Infinite := by
  set top := K.max' hne
  have hmem_cases : ∀ {u : ℕ}, u ∈ doublingCompletion K top →
      (u ∈ K ∧ u < top) ∨ ∃ e : ℕ, u = 2 ^ e * top :=
    fun hu => mem_doublingCompletion_cases hne hu
  have htop_mem : top ∈ K := Finset.max'_mem K hne
  have htop_pos : 1 ≤ top := hK.1 top htop_mem
  have hsidon : IsPositiveSidonSet (doublingCompletion K top) := by
    rw [isPositiveSidonSet_iff_diff_inj]
    refine ⟨?_, ?_⟩
    · intro s hs
      rcases hs with hsK | ⟨m, _, rfl⟩
      · exact hK.1 s hsK
      · have hpow_pos : 1 ≤ 2 ^ m := Nat.pos_of_ne_zero (by positivity)
        calc
          1 ≤ 1 * top := by omega
          _ ≤ 2 ^ m * top := Nat.mul_le_mul_right top hpow_pos
    · intro a b c d ha hb hc hd hab hcd hsub
      have hpair_class : ∀ {x y : ℕ}, x ∈ doublingCompletion K top →
          y ∈ doublingCompletion K top → x < y →
          (x ∈ K ∧ y ∈ K ∧ y - x < top) ∨
          (x ∈ K ∧ x < top ∧ (∃ m : ℕ, 1 ≤ m ∧ y = 2 ^ m * top) ∧
            top < y - x ∧ (y - x) % top = top - x) ∨
          (∃ e f : ℕ, e < f ∧ x = 2 ^ e * top ∧ y = 2 ^ f * top ∧
            top ≤ y - x ∧ (y - x) % top = 0) := by
        intro x y hx hy hxy
        rcases hmem_cases hx with ⟨hxK, hx_lt⟩ | ⟨e, rfl⟩
        · rcases hmem_cases hy with ⟨hyK, _⟩ | ⟨f, rfl⟩
          · have hx_pos : 1 ≤ x := hK.1 x hxK
            have hy_le : y ≤ top := Finset.le_max' K y hyK
            exact Or.inl ⟨hxK, hyK, by omega⟩
          · rcases Nat.eq_zero_or_pos f with rfl | hf_pos
            · have hy_eq : 2 ^ 0 * top = top := by simp
              rw [hy_eq]
              have hx_pos : 1 ≤ x := hK.1 x hxK
              exact Or.inl ⟨hxK, htop_mem, by omega⟩
            · right; left
              have hx_pos : 1 ≤ x := hK.1 x hxK
              have hpow_ge : 2 ≤ 2 ^ f := by
                have hlt := pow_two_strictMono hf_pos
                omega
              have htwo_top : 2 * top ≤ 2 ^ f * top := Nat.mul_le_mul_right top hpow_ge
              have hgt_top : top < 2 ^ f * top - x := by omega
              have hdecomp : 2 ^ f * top - x = (top - x) + top * (2 ^ f - 1) := by
                have hx_le_mul : x ≤ 2 ^ f * top := by omega
                have hpow_one : 1 ≤ 2 ^ f := by omega
                zify [hx_le_mul, hx_lt.le, hpow_one]
                ring
              have hmod : (2 ^ f * top - x) % top = top - x := by
                rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
              exact ⟨hxK, hx_lt, ⟨f, hf_pos, rfl⟩, hgt_top, hmod⟩
        · have he_ge : top ≤ 2 ^ e * top := by
            have hpow_pos : 1 ≤ 2 ^ e := Nat.pos_of_ne_zero (by positivity)
            calc
              top = 1 * top := (Nat.one_mul top).symm
              _ ≤ 2 ^ e * top := Nat.mul_le_mul_right top hpow_pos
          rcases hmem_cases hy with ⟨_, hy_lt⟩ | ⟨f, rfl⟩
          · omega
          · right; right
            have hef : e < f := by
              by_contra hnot
              rw [not_lt] at hnot
              have hpow_le : 2 ^ f ≤ 2 ^ e :=
                Nat.pow_le_pow_right (by omega : 0 < 2) hnot
              have hmul_le : 2 ^ f * top ≤ 2 ^ e * top := Nat.mul_le_mul_right top hpow_le
              omega
            have hpow_lt : 2 ^ e < 2 ^ f := pow_two_strictMono hef
            have hsub_mul : 2 ^ f * top - 2 ^ e * top = top * (2 ^ f - 2 ^ e) := by
              rw [← Nat.sub_mul, Nat.mul_comm]
            have hge_top : top ≤ 2 ^ f * top - 2 ^ e * top := by
              rw [hsub_mul]
              calc
                top = top * 1 := (Nat.mul_one top).symm
                _ ≤ top * (2 ^ f - 2 ^ e) := Nat.mul_le_mul_left top (by omega)
            have hmod_zero : (2 ^ f * top - 2 ^ e * top) % top = 0 := by
              rw [hsub_mul, Nat.mul_mod_right]
            exact ⟨e, f, hef, rfl, rfl, hge_top, hmod_zero⟩
      rcases hpair_class ha hb hab with
        ⟨haK, hbK, hab_lt⟩ |
        ⟨haK, ha_lt, _, hab_gt, hab_mod⟩ |
        ⟨ea, fa, hefa, rfl, rfl, hab_ge, hab_mod⟩
      · rcases hpair_class hc hd hcd with
          ⟨hcK, hdK, _⟩ | ⟨_, _, _, hcd_gt, _⟩ | ⟨_, _, _, _, _, hcd_ge, _⟩
        · exact diff_inj_of_isPositiveSidonSet hK haK hbK hcK hdK hab hcd hsub
        · omega
        · omega
      · rcases hpair_class hc hd hcd with
          ⟨_, _, hcd_lt⟩ |
          ⟨hcK, hc_lt, _, _, hcd_mod⟩ |
          ⟨_, _, _, _, _, _, hcd_mod⟩
        · omega
        · have ha_pos : 1 ≤ a := hK.1 a haK
          have hc_pos : 1 ≤ c := hK.1 c hcK
          have hmod_eq : top - a = top - c := by rw [← hab_mod, hsub, hcd_mod]
          have hac_eq : a = c := by omega
          exact ⟨hac_eq, by omega⟩
        · have ha_pos : 1 ≤ a := hK.1 a haK
          have hmod_eq : top - a = 0 := by rw [← hab_mod, hsub, hcd_mod]
          omega
      · rcases hpair_class hc hd hcd with
          ⟨_, _, hcd_lt⟩ |
          ⟨hcK, hc_lt, _, _, hcd_mod⟩ |
          ⟨ec, fc, hefc, rfl, rfl, _, _⟩
        · omega
        · have hc_pos : 1 ≤ c := hK.1 c hcK
          have hmod_eq : 0 = top - c := by rw [← hab_mod, hsub, hcd_mod]
          omega
        · have hsub_eq : (2 ^ fa - 2 ^ ea) * top = (2 ^ fc - 2 ^ ec) * top := by
            rw [Nat.sub_mul, Nat.sub_mul, hsub]
          have hpow_diff := Nat.eq_of_mul_eq_mul_right (by omega : 0 < top) hsub_eq
          rcases pow_two_sub_inj hefa hefc hpow_diff with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl⟩
  have hinf : (doublingCompletion K top).Infinite := by
    let geomMap : ℕ → ℕ := fun m => 2 ^ (m + 1) * top
    have hinj : Function.Injective geomMap := by
      intro m n hmn
      dsimp only [geomMap] at hmn
      have hpow_eq := Nat.eq_of_mul_eq_mul_right (by omega : 0 < top) hmn
      rcases lt_trichotomy m n with hlt | h | hgt
      · exact absurd hpow_eq (ne_of_lt (pow_two_strictMono (by omega)))
      · exact h
      · exact absurd hpow_eq (ne_of_gt (pow_two_strictMono (by omega)))
    have hrange_sub : Set.range geomMap ⊆ doublingCompletion K top := by
      rintro _ ⟨m, rfl⟩
      exact Or.inr ⟨m + 1, by omega, rfl⟩
    exact (Set.infinite_range_of_injective hinj).mono hrange_sub
  exact ⟨hsidon, hinf⟩

/-! ## Pure-Kernel `BitTrie` Verifier Soundness for Explicit Positive Sidon Witnesses -/

private theorem isStrictlyIncreasingFrom_ge_and_pairwise :
    ∀ (xs : List ℕ) (lo : ℕ), isStrictlyIncreasingFrom lo xs = true →
      (∀ x ∈ xs, lo ≤ x) ∧ xs.Pairwise (· < ·)
  | [], _, _ => ⟨fun _ h => (by cases h), List.Pairwise.nil⟩
  | z :: zs, lo, h => by
    simp only [isStrictlyIncreasingFrom, Bool.and_eq_true, Nat.ble_eq] at h
    rcases isStrictlyIncreasingFrom_ge_and_pairwise zs (z + 1) h.2 with ⟨hge, hpw⟩
    refine ⟨?_, List.Pairwise.cons ?_ hpw⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact h.1
      · have hzx := hge x hmem
        omega
    · intro x hx
      have hzx := hge x hx
      omega

private def memBitPure : ℕ → ℕ → BitTrie → Bool
  | _, _, .empty => false
  | 0, n, .node here _ _ => Nat.beq n 0 && here
  | fuel + 1, n, .node here evenSub oddSub =>
    if Nat.beq n 0 then here
    else if Nat.beq (n % 2) 0 then memBitPure fuel (n / 2) evenSub
    else memBitPure fuel (n / 2) oddSub

private theorem memBitPure_insertBitPure_mono :
    ∀ (fuel w v : ℕ) (trie : BitTrie),
      memBitPure fuel w trie = true →
        memBitPure fuel w (insertBitPure fuel v trie) = true
  | 0, _, _, .empty, h => by simp [memBitPure] at h
  | 0, w, v, .node here evenSub oddSub, h => by
    cases here
    · simp [memBitPure] at h
    · simp only [memBitPure, Bool.and_true] at h
      unfold insertBitPure
      cases Nat.beq v 0 <;> simp [memBitPure, h]
  | fuel + 1, _, _, .empty, h => by simp [memBitPure] at h
  | fuel + 1, w, v, .node here evenSub oddSub, h => by
    unfold insertBitPure
    cases hv : Nat.beq v 0
    · cases hve : Nat.beq (v % 2) 0
      · simp only [Bool.false_eq_true, ite_false]
        unfold memBitPure at h ⊢
        cases hw : Nat.beq w 0
        · cases hwe : Nat.beq (w % 2) 0
          · simp only [hw, hwe, Bool.false_eq_true, ite_false] at h ⊢
            exact memBitPure_insertBitPure_mono fuel (w / 2) (v / 2) oddSub h
          · simp only [hw, hwe, Bool.false_eq_true, ite_false, ite_true] at h ⊢
            exact h
        · simp only [hw, ite_true] at h ⊢
          exact h
      · simp only [Bool.false_eq_true, ite_false, ite_true]
        unfold memBitPure at h ⊢
        cases hw : Nat.beq w 0
        · cases hwe : Nat.beq (w % 2) 0
          · simp only [hw, hwe, Bool.false_eq_true, ite_false] at h ⊢
            exact h
          · simp only [hw, hwe, Bool.false_eq_true, ite_false, ite_true] at h ⊢
            exact memBitPure_insertBitPure_mono fuel (w / 2) (v / 2) evenSub h
        · simp only [hw, ite_true] at h ⊢
          exact h
    · simp only [ite_true]
      unfold memBitPure at h ⊢
      cases hw : Nat.beq w 0
      · simp only [hw, Bool.false_eq_true, ite_false] at h ⊢
        exact h
      · simp only [ite_true]

private theorem countBitTrie_insertBitPure_spec :
    ∀ (fuel v : ℕ) (trie : BitTrie),
      countBitTrie (insertBitPure fuel v trie) ≤ countBitTrie trie + 1 ∧
      (memBitPure fuel v trie = true →
        countBitTrie (insertBitPure fuel v trie) = countBitTrie trie) ∧
      (countBitTrie (insertBitPure fuel v trie) = countBitTrie trie + 1 →
        memBitPure fuel v (insertBitPure fuel v trie) = true)
  | 0, v, .empty => by
    unfold insertBitPure
    cases hv : Nat.beq v 0
    · simp only [Bool.false_eq_true, ite_false]
      refine ⟨by omega, fun _ => trivial, fun heq => by omega⟩
    · simp [hv, countBitTrie, memBitPure]
  | 0, v, .node here evenSub oddSub => by
    unfold insertBitPure
    cases hv : Nat.beq v 0
    · simp only [Bool.false_eq_true, ite_false]
      refine ⟨by omega, fun _ => trivial, fun heq => by omega⟩
    · simp only [ite_true]
      refine ⟨by cases here <;> simp only [countBitTrie, Bool.false_eq_true, ite_false, ite_true] <;> omega,
        fun h => ?_, fun _ => by unfold memBitPure; simp [hv]⟩
      cases here
      · unfold memBitPure at h; simp [hv] at h
      · rfl
  | fuel + 1, v, .empty => by
    unfold insertBitPure
    cases hv : Nat.beq v 0
    · rcases countBitTrie_insertBitPure_spec fuel (v / 2) .empty with ⟨hle, _, hmem⟩
      cases hve : Nat.beq (v % 2) 0
      · simp only [Bool.false_eq_true, ite_false]
        refine ⟨by simp only [countBitTrie, Bool.false_eq_true, ite_false] at hle ⊢; omega,
          fun h => by simp [memBitPure] at h, fun heq => ?_⟩
        unfold memBitPure; simp only [hv, hve, Bool.false_eq_true, ite_false]
        apply hmem; simp only [countBitTrie, Bool.false_eq_true, ite_false] at heq ⊢; omega
      · simp only [Bool.false_eq_true, ite_false, ite_true]
        refine ⟨by simp only [countBitTrie, Bool.false_eq_true, ite_false] at hle ⊢; omega,
          fun h => by simp [memBitPure] at h, fun heq => ?_⟩
        unfold memBitPure; simp only [hv, hve, Bool.false_eq_true, ite_false, ite_true]
        apply hmem; simp only [countBitTrie, Bool.false_eq_true, ite_false] at heq ⊢; omega
    · simp [hv, countBitTrie, memBitPure]
  | fuel + 1, v, .node here evenSub oddSub => by
    unfold insertBitPure
    cases hv : Nat.beq v 0
    · cases hve : Nat.beq (v % 2) 0
      · simp only [Bool.false_eq_true, ite_false]
        rcases countBitTrie_insertBitPure_spec fuel (v / 2) oddSub with ⟨hle, heq_of, hmem⟩
        refine ⟨by cases here <;> simp only [countBitTrie, Bool.false_eq_true, ite_false, ite_true] at hle ⊢ <;> omega,
          fun h => ?_, fun heq => ?_⟩
        · unfold memBitPure at h; simp only [hv, hve, Bool.false_eq_true, ite_false] at h
          simp only [countBitTrie, heq_of h]
        · unfold memBitPure; simp only [hv, hve, Bool.false_eq_true, ite_false]; apply hmem
          cases here <;> simp only [countBitTrie, Bool.false_eq_true, ite_false, ite_true] at heq ⊢ <;> omega
      · simp only [Bool.false_eq_true, ite_false, ite_true]
        rcases countBitTrie_insertBitPure_spec fuel (v / 2) evenSub with ⟨hle, heq_of, hmem⟩
        refine ⟨by cases here <;> simp only [countBitTrie, Bool.false_eq_true, ite_false, ite_true] at hle ⊢ <;> omega,
          fun h => ?_, fun heq => ?_⟩
        · unfold memBitPure at h; simp only [hv, hve, Bool.false_eq_true, ite_false, ite_true] at h
          simp only [countBitTrie, heq_of h]
        · unfold memBitPure; simp only [hv, hve, Bool.false_eq_true, ite_false, ite_true]; apply hmem
          cases here <;> simp only [countBitTrie, Bool.false_eq_true, ite_false, ite_true] at heq ⊢ <;> omega
    · simp only [ite_true]
      refine ⟨by cases here <;> simp only [countBitTrie, Bool.false_eq_true, ite_false, ite_true] <;> omega,
        fun h => ?_, fun _ => by unfold memBitPure; simp [hv]⟩
      cases here
      · unfold memBitPure at h; simp [hv] at h
      · rfl

private def insertListTrie (fuel : ℕ) : List ℕ → BitTrie → BitTrie
  | [], trie => trie
  | v :: vs, trie => insertListTrie fuel vs (insertBitPure fuel v trie)

private theorem insertListTrie_append (fuel : ℕ) :
    ∀ (as bs : List ℕ) (trie : BitTrie),
      insertListTrie fuel (as ++ bs) trie =
        insertListTrie fuel bs (insertListTrie fuel as trie)
  | [], _, _ => rfl
  | a :: as, bs, trie => insertListTrie_append fuel as bs (insertBitPure fuel a trie)

private theorem countBitTrie_insertListTrie_le (fuel : ℕ) :
    ∀ (vs : List ℕ) (trie : BitTrie),
      countBitTrie (insertListTrie fuel vs trie) ≤ countBitTrie trie + vs.length
  | [], trie => by simp [insertListTrie]
  | v :: vs, trie => by
    simp only [insertListTrie, List.length_cons]
    have hstep := (countBitTrie_insertBitPure_spec fuel v trie).1
    have hrest := countBitTrie_insertListTrie_le fuel vs (insertBitPure fuel v trie)
    omega

private theorem countBitTrie_insertListTrie_lt_of_mem (fuel : ℕ) {v : ℕ} :
    ∀ {vs : List ℕ} (_ : v ∈ vs) (trie : BitTrie),
      memBitPure fuel v trie = true →
        countBitTrie (insertListTrie fuel vs trie) + 1 ≤ countBitTrie trie + vs.length
  | [], hv, _, _ => by cases hv
  | u :: us, hv, trie, hmem => by
    simp only [insertListTrie, List.length_cons]
    rcases List.mem_cons.mp hv with rfl | hmem_us
    · have heq := (countBitTrie_insertBitPure_spec fuel v trie).2.1 hmem
      have hrest := countBitTrie_insertListTrie_le fuel us (insertBitPure fuel v trie)
      omega
    · have hstep := (countBitTrie_insertBitPure_spec fuel u trie).1
      have hmono := memBitPure_insertBitPure_mono fuel v u trie hmem
      have hrest := countBitTrie_insertListTrie_lt_of_mem fuel hmem_us
        (insertBitPure fuel u trie) hmono
      omega

private theorem nodup_of_countBitTrie_insertListTrie_eq (fuel : ℕ) :
    ∀ (vs : List ℕ) (trie : BitTrie),
      countBitTrie (insertListTrie fuel vs trie) = countBitTrie trie + vs.length →
        vs.Nodup
  | [], _, _ => List.nodup_nil
  | v :: vs, trie, heq => by
    simp only [insertListTrie, List.length_cons] at heq
    have hspec := countBitTrie_insertBitPure_spec fuel v trie
    have hstep := hspec.1
    have hrest := countBitTrie_insertListTrie_le fuel vs (insertBitPure fuel v trie)
    have hstep_eq : countBitTrie (insertBitPure fuel v trie) = countBitTrie trie + 1 := by omega
    have hrest_eq :
        countBitTrie (insertListTrie fuel vs (insertBitPure fuel v trie)) =
          countBitTrie (insertBitPure fuel v trie) + vs.length := by omega
    have hmem_v : memBitPure fuel v (insertBitPure fuel v trie) = true := hspec.2.2 hstep_eq
    refine List.nodup_cons.mpr ⟨?_, nodup_of_countBitTrie_insertListTrie_eq fuel vs _ hrest_eq⟩
    intro hv
    have hlt := countBitTrie_insertListTrie_lt_of_mem fuel hv (insertBitPure fuel v trie) hmem_v
    omega

private def flattenSidonSums : List ℕ → List ℕ
  | [] => []
  | x :: xs => (x :: xs).map (fun y => x + y) ++ flattenSidonSums xs

private theorem insertRowTrie_eq_insertListTrie (fuel x : ℕ) :
    ∀ (ys : List ℕ) (trie : BitTrie),
      insertRowTrie fuel x ys trie = insertListTrie fuel (ys.map (fun y => x + y)) trie
  | [], _ => rfl
  | y :: ys, trie => insertRowTrie_eq_insertListTrie fuel x ys (insertBitPure fuel (x + y) trie)

private theorem buildSidonTrie_eq_insertListTrie (fuel : ℕ) :
    ∀ (xs : List ℕ) (trie : BitTrie),
      buildSidonTrie fuel xs trie = insertListTrie fuel (flattenSidonSums xs) trie
  | [], _ => rfl
  | x :: xs, trie => by
    simp only [buildSidonTrie, flattenSidonSums, insertListTrie_append,
      insertRowTrie_eq_insertListTrie]
    exact buildSidonTrie_eq_insertListTrie fuel xs _

private theorem countPairs_eq_length_flattenSidonSums :
    ∀ (xs : List ℕ) (acc : ℕ),
      countPairs xs acc = acc + (flattenSidonSums xs).length
  | [], acc => by simp [countPairs, flattenSidonSums]
  | _ :: xs, acc => by
    simp only [countPairs, flattenSidonSums, List.length_append, List.length_map,
      List.length_cons]
    rw [countPairs_eq_length_flattenSidonSums xs (acc + (xs.length + 1))]
    omega

private theorem mem_flattenSidonSums_of_le :
    ∀ {xs : List ℕ}, xs.Pairwise (· < ·) →
      ∀ {u w : ℕ}, u ∈ xs → w ∈ xs → u ≤ w → u + w ∈ flattenSidonSums xs
  | [], _, _, _, hu, _, _ => by cases hu
  | _ :: xs, hpw, u, w, hu, hw, huw => by
    rcases List.pairwise_cons.mp hpw with ⟨hgt, hpw_xs⟩
    simp only [flattenSidonSums, List.mem_append]
    rcases List.mem_cons.mp hu with rfl | hu_xs
    · left
      exact List.mem_map.mpr ⟨w, hw, rfl⟩
    · rcases List.mem_cons.mp hw with rfl | hw_xs
      · have hxu := hgt u hu_xs
        omega
      · right
        exact mem_flattenSidonSums_of_le hpw_xs hu_xs hw_xs huw

private theorem sidon_inj_of_nodup_flattenSidonSums :
    ∀ {xs : List ℕ}, xs.Pairwise (· < ·) → (flattenSidonSums xs).Nodup →
      ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, ∀ d ∈ xs,
        a ≤ b → c ≤ d → a + b = c + d → a = c ∧ b = d
  | [], _, _, _, ha, _, _, _, _, _, _, _, _, _ => by cases ha
  | _ :: xs, hpw, hnodup, a, ha, b, hb, c, hc, d, hd, hab, hcd, hsum => by
    rcases List.pairwise_cons.mp hpw with ⟨hgt, hpw_xs⟩
    simp only [flattenSidonSums] at hnodup
    rcases List.pairwise_append.mp hnodup with ⟨_, hnodup_xs, hdisj⟩
    rcases List.mem_cons.mp ha with rfl | ha_xs
    · rcases List.mem_cons.mp hc with rfl | hc_xs
      · exact ⟨rfl, by omega⟩
      · rcases List.mem_cons.mp hd with rfl | hd_xs
        · have hxc := hgt c hc_xs
          omega
        · have hleft : a + b ∈ (a :: xs).map (fun y => a + y) :=
            List.mem_map.mpr ⟨b, hb, rfl⟩
          have hright : c + d ∈ flattenSidonSums xs :=
            mem_flattenSidonSums_of_le hpw_xs hc_xs hd_xs hcd
          exact absurd hsum (hdisj (a + b) hleft (c + d) hright)
    · rcases List.mem_cons.mp hb with rfl | hb_xs
      · have hxa := hgt a ha_xs
        omega
      · rcases List.mem_cons.mp hc with rfl | hc_xs
        · have hleft : c + d ∈ (c :: xs).map (fun y => c + y) :=
            List.mem_map.mpr ⟨d, hd, rfl⟩
          have hright : a + b ∈ flattenSidonSums xs :=
            mem_flattenSidonSums_of_le hpw_xs ha_xs hb_xs hab
          exact absurd hsum.symm (hdisj (c + d) hleft (a + b) hright)
        · rcases List.mem_cons.mp hd with rfl | hd_xs
          · have hxc := hgt c hc_xs
            omega
          · exact sidon_inj_of_nodup_flattenSidonSums hpw_xs hnodup_xs
              a ha_xs b hb_xs c hc_xs d hd_xs hab hcd hsum

theorem isPositiveSidonFinset_of_checkPositiveSidonTrie {fuel : ℕ} {xs : List ℕ}
    (h : checkPositiveSidonTrie fuel xs = true) :
    IsPositiveSidonFinset xs.toFinset ∧ xs.Nodup := by
  simp only [checkPositiveSidonTrie, Bool.and_eq_true, Nat.beq_eq] at h
  rcases isStrictlyIncreasingFrom_ge_and_pairwise xs 1 h.1 with ⟨hpos, hpw⟩
  have hnodup_xs : xs.Nodup := hpw.imp ne_of_lt
  have hcnt_eq :
      countBitTrie (insertListTrie fuel (flattenSidonSums xs) .empty) =
        countBitTrie .empty + (flattenSidonSums xs).length := by
    rw [← buildSidonTrie_eq_insertListTrie, h.2, countPairs_eq_length_flattenSidonSums]
    simp [countBitTrie]
  have hnodup_sums : (flattenSidonSums xs).Nodup :=
    nodup_of_countBitTrie_insertListTrie_eq fuel (flattenSidonSums xs) .empty hcnt_eq
  refine ⟨⟨?_, ?_⟩, hnodup_xs⟩
  · intro s hs
    exact hpos s (List.mem_toFinset.mp hs)
  · intro a b c d ha hb hc hd hab hcd hsum
    exact sidon_inj_of_nodup_flattenSidonSums hpw hnodup_sums
      a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb)
      c (List.mem_toFinset.mp hc) d (List.mem_toFinset.mp hd) hab hcd hsum

private theorem sumFloorRecipScaled_le_real :
    ∀ (xs : List ℕ) (acc : ℕ), xs.Nodup → (∀ x ∈ xs, 1 ≤ x) →
      ((sumFloorRecipScaled xs acc : ℕ) : ℝ) / (lowerScale : ℝ) ≤
        (acc : ℝ) / (lowerScale : ℝ) + finsetReciprocalSum xs.toFinset
  | [], acc, _, _ => by
    simp [sumFloorRecipScaled, finsetReciprocalSum]
  | x :: xs, acc, hnodup, hpos => by
    rcases List.nodup_cons.mp hnodup with ⟨hx_not, hnodup_xs⟩
    have hpos_xs : ∀ y ∈ xs, 1 ≤ y := fun y hy => hpos y (List.mem_cons_of_mem x hy)
    have hx_pos : 1 ≤ x := hpos x List.mem_cons_self
    simp only [sumFloorRecipScaled]
    have ih := sumFloorRecipScaled_le_real xs (acc + lowerScale / x) hnodup_xs hpos_xs
    have hfloor_nat : (lowerScale / x) * x ≤ lowerScale := Nat.div_mul_le_self lowerScale x
    have hx_real : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx_pos
    have hscale_real : (0 : ℝ) < (lowerScale : ℝ) := by unfold lowerScale; norm_num
    have hfloor_real : ((lowerScale / x : ℕ) : ℝ) / (lowerScale : ℝ) ≤ (1 : ℝ) / (x : ℝ) := by
      rw [div_le_div_iff₀ hscale_real hx_real, one_mul]
      exact_mod_cast hfloor_nat
    have hnot_fin : x ∉ xs.toFinset := by simpa using hx_not
    have hsum_cons : finsetReciprocalSum (x :: xs).toFinset =
        (1 : ℝ) / (x : ℝ) + finsetReciprocalSum xs.toFinset := by
      unfold finsetReciprocalSum
      rw [List.toFinset_cons, Finset.sum_insert hnot_fin]
    rw [hsum_cons]
    rw [Nat.cast_add, add_div] at ih
    linarith

/-- Finite `130`-element positive Sidon `Finset` from Kleinwaks's construction. -/
def kleinwaksInitialFinset : Finset ℕ := kleinwaksInitialList.toFinset

theorem isPositiveSidonFinset_kleinwaksInitialFinset :
    IsPositiveSidonFinset kleinwaksInitialFinset :=
  (isPositiveSidonFinset_of_checkPositiveSidonTrie kleinwaksInitialList_sidon_valid).1

theorem kleinwaksInitialFinset_nonempty : kleinwaksInitialFinset.Nonempty := by
  refine ⟨1, List.mem_toFinset.mpr ?_⟩
  unfold kleinwaksInitialList
  exact List.Mem.head _

/-- Certified lower bound `43201 / 20000 = 2.16005 < finsetReciprocalSum kleinwaksInitialFinset`
(in particular `54 / 25 = 2.16 < finsetReciprocalSum kleinwaksInitialFinset`). -/
theorem finsetReciprocalSum_kleinwaksInitialFinset_gt :
    (43201 : ℝ) / 20000 < finsetReciprocalSum kleinwaksInitialFinset := by
  have hsnd := isPositiveSidonFinset_of_checkPositiveSidonTrie kleinwaksInitialList_sidon_valid
  have hpos : ∀ x ∈ kleinwaksInitialList, 1 ≤ x := fun x hx =>
    hsnd.1.1 x (List.mem_toFinset.mpr hx)
  have hle := sumFloorRecipScaled_le_real kleinwaksInitialList 0 hsnd.2 hpos
  simp only [Nat.cast_zero, zero_div, zero_add] at hle
  have hlt_nat : 2160050000000 < sumFloorRecipScaled kleinwaksInitialList 0 :=
    Nat.blt_eq.mp kleinwaksInitialList_floor_gt
  have hlt_div :
      (43201 : ℝ) / 20000 <
        ((sumFloorRecipScaled kleinwaksInitialList 0 : ℕ) : ℝ) / (lowerScale : ℝ) := by
    have hscale_pos : (0 : ℝ) < (lowerScale : ℝ) := by unfold lowerScale; norm_num
    have heq_frac : (43201 : ℝ) / 20000 = (2160050000000 : ℝ) / (lowerScale : ℝ) := by
      unfold lowerScale
      norm_num
    rw [heq_frac]
    apply div_lt_div_of_pos_right _ hscale_pos
    exact_mod_cast hlt_nat
  exact lt_of_lt_of_le hlt_div hle

end TruthMines.SidonDistinctDistanceConstant
