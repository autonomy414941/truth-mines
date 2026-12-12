import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TruthMines.WaringFifthAndHigherPowers.Defs

/-!
# Singular-Series Infinite-Descent and Combinatorial Simplex Lower Bounds on `G(k)` and `G(1, k)`

This module establishes unconditional machine-checked lower bounds (obstructions) on Waring's
asymptotic threshold `G(k)` (`WaringAsymptoticBound`) and Zenkin–Benfield–Lippard's exact positive
power constant `G(1, k)` (`ExactPositiveWaringAsymptoticBound`) for fifth and higher powers:

1. **Monotonicity Transfer (`waringAsymptoticBound_of_exactPositiveWaringAsymptoticBound`)**:
   `G(k) ≤ G(1, k)` for all `k`, transferring every lower bound on `G(k)` immediately to `G(1, k)`.
2. **Combinatorial Simplex Pigeonhole Lower Bound (`not_waringAsymptoticBound_self`)**:
   `G(k) ≥ k + 1` unconditionally for every exponent `k ≥ 2`, proved via swapped-pair simplex
   counting and the polynomial dominance inequality `(M + 1) ^ j * (M - j) ≤ M ^ (j + 1)`.
3. **Dyadic `2^(r+2)` Singular-Series Infinite-Descent Obstruction (`not_waringAsymptoticBound_dyadic`)**:
   `G(2^r * m) ≥ 2^(r + 2)` for every `r ≥ 2` and `m ≥ 1` via infinite descent on the residue
   family `(2^(r + 3) - 1) * (2^(2^r * m))^t` (`G(4) ≥ 16`, `G(8) ≥ 32`, `G(12) ≥ 16`, `G(16) ≥ 64`).
4. **Odd-Prime `p^(r+1)` Totient Infinite-Descent Obstruction (`not_waringAsymptoticBound_odd_prime_totient`)**:
   `G(p^r * (p - 1) * m) ≥ p^(r + 1)` for every odd prime `p`, `r ≥ 0`, and `m ≥ 1` with
   `(p, r, m) ≠ (3, 0, 1)` (`G(6) ≥ 9`, `G(10) ≥ 11`, `G(18) ≥ 27`, `G(20) ≥ 25`).
-/

set_option autoImplicit false

namespace TruthMines.WaringFifthAndHigherPowers

/-- Zero-padding converts an exact `r`-summand positive representation (`r ≤ s`) into an
at-most-`s` representation when `1 ≤ k`. -/
theorem isSumOfAtMostPowers_zero_pad {k r s n : ℕ} (hk : 1 ≤ k) (hrs : r ≤ s)
    (h : IsSumOfPositivePowers k r n) :
    IsSumOfAtMostPowers k s n := by
  rcases h with ⟨L, hlen, _, hsum⟩
  refine ⟨L ++ List.replicate (s - r) 0, ?_, ?_⟩
  · rw [List.length_append, List.length_replicate, hlen]
    omega
  · have hzero : ((List.replicate (s - r) (0 : ℕ)).map (fun x => x ^ k)).sum = 0 := by
      have hk0 : k ≠ 0 := by omega
      induction (s - r) with
      | zero => simp
      | succ d _ => simp [List.replicate_succ, zero_pow hk0]
    rw [List.map_append, List.sum_append, hsum, hzero, Nat.add_zero]

/-- Monotonicity `G(k) ≤ G(1, k)`: if `ExactPositiveWaringAsymptoticBound k s` holds for `1 ≤ s`,
then `WaringAsymptoticBound k s` holds. -/
theorem waringAsymptoticBound_of_exactPositiveWaringAsymptoticBound {k s : ℕ}
    (hs : 1 ≤ s) (h : ExactPositiveWaringAsymptoticBound k s) :
    WaringAsymptoticBound k s := by
  obtain ⟨N₁, hN₁⟩ := h s (le_refl s)
  exact ⟨N₁, fun n hn => ⟨s, hs, le_refl s, hN₁ n hn⟩⟩

/-- Contrapositive lower-bound transfer: `¬ WaringAsymptoticBound k s` implies
`¬ ExactPositiveWaringAsymptoticBound k s` for `1 ≤ s`. -/
theorem not_exactPositiveWaringAsymptoticBound_of_not_waringAsymptoticBound {k s : ℕ}
    (hs : 1 ≤ s) (h : ¬ WaringAsymptoticBound k s) :
    ¬ ExactPositiveWaringAsymptoticBound k s :=
  fun hex => h (waringAsymptoticBound_of_exactPositiveWaringAsymptoticBound hs hex)

/-- General cofinal obstruction principle: if infinitely many integers fail `IsSumOfAtMostPowers k s`,
then `WaringAsymptoticBound k s` fails (`G(k) ≥ s + 1`). -/
theorem not_waringAsymptoticBound_of_infinite_family {k s : ℕ} (hk : 1 ≤ k)
    (f : ℕ → ℕ) (hgrow : ∀ B : ℕ, ∃ t : ℕ, B ≤ f t)
    (hfail : ∀ t : ℕ, ¬ IsSumOfAtMostPowers k s (f t)) :
    ¬ WaringAsymptoticBound k s := by
  rintro ⟨N₀, hN₀⟩
  obtain ⟨t, ht⟩ := hgrow N₀
  obtain ⟨r, _, hrs, hrep⟩ := hN₀ (f t) ht
  exact hfail t (isSumOfAtMostPowers_zero_pad hk hrs hrep)

/-! ## Combinatorial Simplex Lower Bound `G(k) ≥ k + 1` (`k ≥ 2`) -/

/-- Elementary polynomial dominance inequality: `(M + 1)^j * (M - j) ≤ M^(j + 1)` for all `j ≤ M`. -/
theorem pow_succ_mul_sub_le_pow :
    ∀ (j M : ℕ), j ≤ M → (M + 1) ^ j * (M - j) ≤ M ^ (j + 1)
  | 0, M, _ => by simp
  | j + 1, M, hj => by
    have hjM : j ≤ M := Nat.le_of_succ_le hj
    have ih := pow_succ_mul_sub_le_pow j M hjM
    have hstep : (M + 1) * (M - (j + 1)) ≤ M * (M - j) := by
      have hsub : M - (j + 1) + (j + 1) = M := Nat.sub_add_cancel hj
      have hsub' : M - j + j = M := Nat.sub_add_cancel hjM
      nlinarith
    calc (M + 1) ^ (j + 1) * (M - (j + 1))
        = (M + 1) ^ j * ((M + 1) * (M - (j + 1))) := by ring
      _ ≤ (M + 1) ^ j * (M * (M - j)) := Nat.mul_le_mul_left _ hstep
      _ = ((M + 1) ^ j * (M - j)) * M := by ring
      _ ≤ M ^ (j + 1) * M := Nat.mul_le_mul_right M ih
      _ = M ^ (j + 2) := by ring

/-- Twice the cardinality of `{(a, b) ∈ [0..M]² | a ≤ b}` equals `(M + 1) * (M + 2)`. -/
theorem upper_tri_pairs_two_mul_card (M : ℕ) :
    2 * (((Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))).filter (fun p => p.1 ≤ p.2)).card =
      (M + 1) * (M + 2) := by
  let Sq := (Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))
  let Lo := Sq.filter (fun p => p.1 ≤ p.2)
  let Hi := Sq.filter (fun p => p.2 ≤ p.1)
  have hunion : Lo ∪ Hi = Sq := by
    ext ⟨a, b⟩
    simp only [Lo, Hi, Sq, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases Nat.le_total a b with hab | hba
      · exact Or.inl ⟨h, hab⟩
      · exact Or.inr ⟨h, hba⟩
  have hinter : Lo ∩ Hi = (Finset.range (M + 1)).image (fun x => (x, x)) := by
    ext ⟨a, b⟩
    simp only [Lo, Hi, Sq, Finset.mem_inter, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨ha, _⟩, hab⟩, ⟨_, hba⟩⟩
      exact ⟨a, ha, rfl, Nat.le_antisymm hab hba⟩
    · rintro ⟨x, hx, rfl, rfl⟩
      exact ⟨⟨⟨hx, hx⟩, le_refl x⟩, ⟨⟨hx, hx⟩, le_refl x⟩⟩
  have hswap : Hi = Lo.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [Hi, Lo, Sq, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_image, Prod.swap, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨⟨ha, hb⟩, hba⟩
      exact ⟨b, a, ⟨⟨hb, ha⟩, hba⟩, rfl, rfl⟩
    · rintro ⟨x, y, ⟨⟨hx, hy⟩, hxy⟩, rfl, rfl⟩
      exact ⟨⟨hy, hx⟩, hxy⟩
  have hswap_inj : Function.Injective (@Prod.swap ℕ ℕ) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [Prod.swap, Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  have hdiag_inj : Function.Injective (fun x : ℕ => (x, x)) := by
    intro x y h
    exact (Prod.mk.inj h).1
  have hcard_hi : Hi.card = Lo.card := by
    rw [hswap, Finset.card_image_of_injective _ hswap_inj]
  have hcard_sq : Sq.card = (M + 1) * (M + 1) := by
    simp [Sq]
  have hcard_inter : (Lo ∩ Hi).card = M + 1 := by
    rw [hinter, Finset.card_image_of_injective _ hdiag_inj, Finset.card_range]
  have hadd := Finset.card_union_add_card_inter Lo Hi
  rw [hunion, hcard_sq, hcard_inter, hcard_hi] at hadd
  change 2 * Lo.card = (M + 1) * (M + 2)
  linarith

private theorem list_sum_fin_pow_eq (k : ℕ) :
    ∀ (tl : List ℕ), (∑ i : Fin tl.length, (tl.get i) ^ k) = (tl.map (fun x => x ^ k)).sum
  | [] => by simp
  | a :: tl => by
    change (∑ i : Fin (tl.length + 1), ((a :: tl).get i) ^ k) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, List.get_eq_getElem, List.getElem_cons_zero,
      List.getElem_cons_succ, List.map_cons, List.sum_cons]
    congr 1
    simpa [List.get_eq_getElem] using list_sum_fin_pow_eq k tl

/-- **Unconditional Combinatorial Simplex Lower Bound `G(k) ≥ k + 1`**:
for every exponent `k ≥ 2`, `WaringAsymptoticBound k k` is false. -/
theorem not_waringAsymptoticBound_self {k : ℕ} (hk : 2 ≤ k) :
    ¬ WaringAsymptoticBound k k := by
  rintro ⟨N₀, hN₀⟩
  let M : ℕ := 4 * k + 4 * N₀ + 4
  have hk1 : 1 ≤ k := by omega
  have hM_ge : k - 1 ≤ M := by omega
  have hMk_ge : N₀ ≤ M ^ k := by
    have hM1 : M ^ 1 ≤ M ^ k := Nat.pow_le_pow_right (by omega : 0 < M) hk1
    have hM_n0 : N₀ ≤ M ^ 1 := by simp [M]; omega
    exact le_trans hM_n0 hM1
  let Pairs := ((Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))).filter (fun p => p.1 ≤ p.2)
  let Rest : Finset (Fin (k - 2) → ℕ) :=
    Fintype.piFinset (fun _ : Fin (k - 2) => Finset.range (M + 1))
  let Dom := Pairs ×ˢ Rest
  let eval : (ℕ × ℕ) × (Fin (k - 2) → ℕ) → ℕ :=
    fun ⟨⟨a, b⟩, f⟩ => a ^ k + b ^ k + ∑ i : Fin (k - 2), (f i) ^ k
  let Targets : Finset ℕ := (Finset.range (M ^ k + 1 - N₀)).image (fun d => N₀ + d)
  have hsub : Targets ⊆ Dom.image eval := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨d, hd, rfl⟩
    have hd_lt : d < M ^ k + 1 - N₀ := Finset.mem_range.mp hd
    have hn_lo : N₀ ≤ N₀ + d := Nat.le_add_right N₀ d
    have hn_hi : N₀ + d ≤ M ^ k := by omega
    obtain ⟨r, _, hrs, hpos_rep⟩ := hN₀ (N₀ + d) hn_lo
    obtain ⟨L, hlen, hsum⟩ := isSumOfAtMostPowers_zero_pad hk1 hrs hpos_rep
    have hbound : ∀ x ∈ L, x ≤ M := by
      intro x hx
      have hxpow : x ^ k ≤ M ^ k := by
        have hmem : x ^ k ∈ L.map (fun y => y ^ k) := List.mem_map_of_mem hx
        exact le_trans (List.le_sum_of_mem hmem) (by rw [hsum]; exact hn_hi)
      by_contra hgt
      have hge : M + 1 ≤ x := by omega
      have hpow_lt : M ^ k < (M + 1) ^ k :=
        Nat.pow_lt_pow_left (Nat.lt_succ_self M) (by omega : k ≠ 0)
      have hpow_le : (M + 1) ^ k ≤ x ^ k := Nat.pow_le_pow_left hge k
      omega
    rcases L with _ | ⟨a, _ | ⟨b, tl⟩⟩
    · simp at hlen; omega
    · simp at hlen; omega
    · have htl_len : tl.length = k - 2 := by simp at hlen; omega
      have ha : a < M + 1 := Nat.lt_succ_of_le (hbound a (by simp))
      have hb : b < M + 1 := Nat.lt_succ_of_le (hbound b (by simp))
      let p : ℕ × ℕ := if a ≤ b then (a, b) else (b, a)
      let f : Fin (k - 2) → ℕ := fun i => tl.get (Fin.cast htl_len.symm i)
      have hp_mem : p ∈ Pairs := by
        by_cases hab : a ≤ b
        · simp [p, hab, Pairs, ha, hb]
        · have hba : b ≤ a := by omega
          simp [p, hab, Pairs, ha, hb, hba]
      have hf_mem : f ∈ Rest := by
        simp only [Rest, Fintype.mem_piFinset, Finset.mem_range]
        intro i
        have hmem_tl : f i ∈ tl := List.get_mem tl _
        exact Nat.lt_succ_of_le (hbound (f i) (List.mem_cons_of_mem a (List.mem_cons_of_mem b hmem_tl)))
      refine Finset.mem_image.mpr ⟨⟨p, f⟩, Finset.mem_product.mpr ⟨hp_mem, hf_mem⟩, ?_⟩
      have hf_sum : (∑ i : Fin (k - 2), (f i) ^ k) = (tl.map (fun x => x ^ k)).sum := by
        rw [← list_sum_fin_pow_eq k tl]
        refine Finset.sum_bij (fun (i : Fin (k - 2)) _ => Fin.cast htl_len.symm i)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ _ i₂ _ h => by exact Fin.cast_injective htl_len.symm h)
          (fun j _ => ⟨Fin.cast htl_len j, Finset.mem_univ _, by simp⟩)
          (fun _ _ => rfl)
      have hp_sum : p.1 ^ k + p.2 ^ k = a ^ k + b ^ k := by
        by_cases hab : a ≤ b <;> simp [p, hab, Nat.add_comm]
      calc eval ⟨p, f⟩
          = p.1 ^ k + p.2 ^ k + ∑ i : Fin (k - 2), (f i) ^ k := rfl
        _ = a ^ k + b ^ k + (tl.map (fun x => x ^ k)).sum := by rw [hp_sum, hf_sum]
        _ = ((a :: b :: tl).map (fun x => x ^ k)).sum := by simp [Nat.add_assoc]
        _ = N₀ + d := hsum
  have hcard_le : Targets.card ≤ Dom.card :=
    le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hTargets_card : Targets.card = M ^ k + 1 - N₀ := by
    have hinj : Function.Injective (fun d : ℕ => N₀ + d) := fun _ _ h => Nat.add_left_cancel h
    rw [ Finset.card_image_of_injective _ hinj, Finset.card_range ]
  have hRest_card : Rest.card = (M + 1) ^ (k - 2) := by
    simp [Rest]
  have hDom_two : 2 * Dom.card = (M + 2) * (M + 1) ^ (k - 1) := by
    have hprod : Dom.card = Pairs.card * Rest.card := Finset.card_product Pairs Rest
    have hpairs := upper_tri_pairs_two_mul_card M
    have hexp : 1 + (k - 2) = k - 1 := by omega
    calc 2 * Dom.card
        = (2 * Pairs.card) * Rest.card := by rw [hprod]; ring
      _ = ((M + 1) * (M + 2)) * (M + 1) ^ (k - 2) := by rw [hpairs, hRest_card]
      _ = (M + 2) * ((M + 1) ^ 1 * (M + 1) ^ (k - 2)) := by ring
      _ = (M + 2) * (M + 1) ^ (1 + (k - 2)) := by rw [← pow_add]
      _ = (M + 2) * (M + 1) ^ (k - 1) := by rw [hexp]
  have hdom_ineq : (M + 1) ^ (k - 1) * (M - (k - 1)) ≤ M ^ k := by
    have h := pow_succ_mul_sub_le_pow (k - 1) M hM_ge
    have hk_eq : k - 1 + 1 = k := by omega
    rwa [hk_eq] at h
  have hgap : (M + 2) + (2 * N₀ + 4) ≤ 2 * (M - (k - 1)) := by
    dsimp [M]; omega
  have hpow_pos : 1 ≤ (M + 1) ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  have hstrict : (M + 2) * (M + 1) ^ (k - 1) + (2 * N₀ + 4) ≤ 2 * M ^ k := by
    calc (M + 2) * (M + 1) ^ (k - 1) + (2 * N₀ + 4)
        ≤ (M + 2) * (M + 1) ^ (k - 1) + (2 * N₀ + 4) * (M + 1) ^ (k - 1) := by
          nlinarith
      _ = ((M + 2) + (2 * N₀ + 4)) * (M + 1) ^ (k - 1) := by ring
      _ ≤ (2 * (M - (k - 1))) * (M + 1) ^ (k - 1) := Nat.mul_le_mul_right _ hgap
      _ = 2 * ((M + 1) ^ (k - 1) * (M - (k - 1))) := by ring
      _ ≤ 2 * M ^ k := Nat.mul_le_mul_left 2 hdom_ineq
  rw [hTargets_card] at hcard_le
  have htwo_le : 2 * (M ^ k + 1 - N₀) ≤ (M + 2) * (M + 1) ^ (k - 1) := by
    linarith [hcard_le, hDom_two]
  omega

/-! ## Unified `p`-Adic Infinite-Descent Singular-Series Obstruction Engine -/

private theorem list_sum_pow_mod_eq_count_ndvd {k p M : ℕ} (hM : 1 < M)
    (hpk_dvd : M ∣ p ^ k) (hndiv : ∀ x : ℕ, ¬ (p ∣ x) → x ^ k % M = 1) :
    ∀ (L : List ℕ),
      (L.map (fun x => x ^ k)).sum % M = (L.filter (fun x => !decide (p ∣ x))).length % M
  | [] => by simp
  | a :: tl => by
    have ih := list_sum_pow_mod_eq_count_ndvd hM hpk_dvd hndiv tl
    simp only [List.map_cons, List.sum_cons]
    by_cases hpa : p ∣ a
    · have ha0 : a ^ k % M = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_trans hpk_dvd (pow_dvd_pow_of_dvd hpa k))
      have hfilt : ((a :: tl).filter (fun x => !decide (p ∣ x))) =
          tl.filter (fun x => !decide (p ∣ x)) := by
        simp [hpa]
      rw [hfilt, Nat.add_mod, ha0, Nat.zero_add, Nat.mod_mod, ih]
    · have ha1 : a ^ k % M = 1 := hndiv a hpa
      have hfilt : ((a :: tl).filter (fun x => !decide (p ∣ x))).length =
          1 + (tl.filter (fun x => !decide (p ∣ x))).length := by
        simp [hpa, Nat.add_comm]
      rw [hfilt, Nat.add_mod, ha1, ih]
      conv_lhs => rw [← Nat.mod_eq_of_lt hM]
      rw [← Nat.add_mod]

private theorem pow_gt_self (b : ℕ) (hb : 2 ≤ b) : ∀ t : ℕ, t < b ^ t
  | 0 => by simp
  | t + 1 => by
    have ih := pow_gt_self b hb t
    have h1 : 1 ≤ b ^ t := Nat.one_le_pow t b (by omega)
    calc t + 1 < b ^ t + 1 := Nat.add_lt_add_right ih 1
      _ ≤ b ^ t + b ^ t := Nat.add_le_add_left h1 _
      _ = 2 * b ^ t := by ring
      _ ≤ b * b ^ t := Nat.mul_le_mul_right _ hb
      _ = b ^ (t + 1) := by ring

/-- Master `p`-adic modular infinite-descent theorem: if `M ∣ p ^ k`, every non-multiple of `p`
has `k`-th power `≡ 1 (mod M)`, and `N₀ ≥ 1` has no representation of length `s < M`, then
`N₀ * (p ^ k) ^ t` has no representation of length `s` for any `t`, refuting `G(k) ≤ s`. -/
theorem not_waringAsymptoticBound_of_modular_descent {k p M s N₀ : ℕ}
    (hk : 1 ≤ k) (hp : 2 ≤ p) (hM : 2 ≤ M) (hs : s < M)
    (hpk_dvd : M ∣ p ^ k) (hndiv : ∀ x : ℕ, ¬ (p ∣ x) → x ^ k % M = 1)
    (hbase_pos : 1 ≤ N₀) (hbase_fail : ¬ IsSumOfAtMostPowers k s N₀) :
    ¬ WaringAsymptoticBound k s := by
  have hpk_ge : 2 ≤ p ^ k := by
    calc 2 ≤ p ^ 1 := by simpa using hp
      _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
  have hfail_all : ∀ t : ℕ, ¬ IsSumOfAtMostPowers k s (N₀ * (p ^ k) ^ t) := by
    intro t
    induction t with
    | zero => simpa using hbase_fail
    | succ t ih =>
      rintro ⟨L, hlen, hsum⟩
      have hM_dvd_rhs : M ∣ N₀ * (p ^ k) ^ (t + 1) := by
        rw [pow_succ]
        exact dvd_trans hpk_dvd ⟨N₀ * (p ^ k) ^ t, by ring⟩
      have hmod0 : (L.map (fun x => x ^ k)).sum % M = 0 := by
        rw [hsum]
        exact Nat.mod_eq_zero_of_dvd hM_dvd_rhs
      have hcnt_mod := list_sum_pow_mod_eq_count_ndvd (by omega : 1 < M) hpk_dvd hndiv L
      rw [hmod0] at hcnt_mod
      have hcnt_lt : (L.filter (fun x => !decide (p ∣ x))).length < M :=
        lt_of_le_of_lt (List.length_filter_le _ L) (by omega)
      have hcnt_eq : (L.filter (fun x => !decide (p ∣ x))).length = 0 := by
        rw [Nat.mod_eq_of_lt hcnt_lt] at hcnt_mod
        omega
      have hall_dvd : ∀ x ∈ L, p ∣ x := by
        intro x hx
        by_contra hnd
        have hmem_f : x ∈ L.filter (fun y => !decide (p ∣ y)) := by
          simp [List.mem_filter, hx, hnd]
        have hpos_len : 0 < (L.filter (fun y => !decide (p ∣ y))).length :=
          List.length_pos_of_mem hmem_f
        omega
      refine ih ⟨L.map (fun x => x / p), by simp [hlen], ?_⟩
      have hscale : ((L.map (fun x => x / p)).map (fun y => y ^ k)).sum * p ^ k =
          (L.map (fun x => x ^ k)).sum := by
        clear hlen hsum hmod0 hcnt_mod hcnt_lt hcnt_eq
        induction L with
        | nil => simp
        | cons a tl ihtl =>
          have hpa : p ∣ a := hall_dvd a (by simp)
          have htl_dvd : ∀ x ∈ tl, p ∣ x := fun x hx => hall_dvd x (by simp [hx])
          have hmul_a : (a / p) * p = a := Nat.div_mul_cancel hpa
          have hapow : (a / p) ^ k * p ^ k = a ^ k := by
            rw [← Nat.mul_pow, hmul_a]
          simp only [List.map_cons, List.sum_cons, Nat.add_mul, hapow, ihtl htl_dvd]
      have hrhs : N₀ * (p ^ k) ^ (t + 1) = (N₀ * (p ^ k) ^ t) * p ^ k := by
        rw [pow_succ]; ring
      rw [hsum, hrhs] at hscale
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p ^ k) hscale
  refine not_waringAsymptoticBound_of_infinite_family hk (fun t => N₀ * (p ^ k) ^ t) ?_ hfail_all
  intro B
  refine ⟨B, ?_⟩
  have hgt : B < (p ^ k) ^ B := pow_gt_self (p ^ k) hpk_ge B
  calc B ≤ 1 * (p ^ k) ^ B := by omega
    _ ≤ N₀ * (p ^ k) ^ B := Nat.mul_le_mul_right _ hbase_pos

/-! ## Dyadic Singular-Series Lower Bound `G(2^r * m) ≥ 2^(r + 2)` (`r ≥ 2`) -/

private theorem two_pow_ge_add_two : ∀ r : ℕ, 2 ≤ r → r + 2 ≤ 2 ^ r
  | 0, hr => by omega
  | 1, hr => by omega
  | 2, _ => by decide
  | r + 3, _ => by
    have ih := two_pow_ge_add_two (r + 2) (by omega)
    calc (r + 3) + 2 = (r + 2 + 2) + 1 := by omega
      _ ≤ 2 ^ (r + 2) + 2 ^ (r + 2) := by omega
      _ = 2 ^ (r + 3) := by ring

private theorem odd_pow_two_pow_mod :
    ∀ {r x : ℕ}, 2 ≤ r → ¬ (2 ∣ x) → x ^ (2 ^ r) % 2 ^ (r + 2) = 1 := by
  intro r x hr hodd
  have hx_mod : x % 2 = 1 := by omega
  have hbase : x ^ 4 % 16 = 1 := by
    let q := x / 2
    have hxq : x = 2 * q + 1 := by omega
    have hev : 2 ∣ q * (q + 1) := by
      rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
      · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hq0) (q + 1)
      · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega : (q + 1) % 2 = 0)) q
    rcases hev with ⟨u, hu⟩
    have hx2 : x ^ 2 = 8 * u + 1 := by
      calc x ^ 2 = (2 * q + 1) ^ 2 := by rw [hxq]
        _ = 4 * (q * (q + 1)) + 1 := by ring
        _ = 8 * u + 1 := by rw [hu]; ring
    have hx4 : x ^ 4 = 16 * (4 * u ^ 2 + u) + 1 := by
      calc x ^ 4 = (x ^ 2) ^ 2 := by ring
        _ = (8 * u + 1) ^ 2 := by rw [hx2]
        _ = 16 * (4 * u ^ 2 + u) + 1 := by ring
    omega
  obtain ⟨d, rfl⟩ : ∃ d, r = d + 2 := ⟨r - 2, by omega⟩
  induction d with
  | zero => simpa using hbase
  | succ d ih =>
    have ih' : x ^ (2 ^ (d + 2)) % 2 ^ (d + 4) = 1 := by
      simpa [Nat.add_assoc] using ih (by omega)
    let y := x ^ (2 ^ (d + 2))
    have hy_mod : y % 2 ^ (d + 4) = 1 := ih'
    have hy : y = 2 ^ (d + 4) * (y / 2 ^ (d + 4)) + 1 := by
      have hdiv := Nat.div_add_mod y (2 ^ (d + 4))
      omega
    have hsq : x ^ (2 ^ (d + 3)) = y ^ 2 := by
      dsimp [y]
      have hexp2 : 2 ^ (d + 3) = 2 ^ (d + 2) * 2 := by ring
      rw [hexp2, pow_mul]
    let u := y / 2 ^ (d + 4)
    have hexpand : y ^ 2 = 2 ^ (d + 5) * (2 ^ (d + 3) * u ^ 2 + u) + 1 := by
      calc y ^ 2 = (2 ^ (d + 4) * u + 1) ^ 2 := by rw [hy]
        _ = 2 ^ (d + 5) * (2 ^ (d + 3) * u ^ 2 + u) + 1 := by ring
    have hpos : 1 < 2 ^ (d + 5) := by
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ (d + 5) := Nat.pow_le_pow_right (by decide) (by omega)
    change x ^ (2 ^ (d + 3)) % 2 ^ (d + 5) = 1
    rw [hsq, hexpand, Nat.mul_add_mod, Nat.mod_eq_of_lt hpos]

private theorem list_sum_le_length_of_all_le_one {k : ℕ} :
    ∀ (L : List ℕ), (∀ z ∈ L, z ≤ 1) → (L.map (fun z => z ^ k)).sum ≤ L.length
  | [], _ => by simp
  | a :: tl, hall => by
    have ha : a ≤ 1 := hall a (by simp)
    have htl : ∀ z ∈ tl, z ≤ 1 := fun z hz => hall z (by simp [hz])
    have hapow : a ^ k ≤ 1 := by
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
      · by_cases hk : k = 0 <;> simp [hk]
      · simp
    have ih := list_sum_le_length_of_all_le_one (k := k) tl htl
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

private theorem fourth_pow_thirty_one_bounds :
    ∀ (L : List ℕ), (∀ z ∈ L, z ≤ 2) →
      16 * (L.filter (fun z => z == 2)).length ≤ (L.map (fun z => z ^ 4)).sum ∧
      (L.map (fun z => z ^ 4)).sum ≤ L.length + 15 * (L.filter (fun z => z == 2)).length
  | [], _ => by simp
  | a :: tl, hall => by
    have ha : a ≤ 2 := hall a (by simp)
    have ⟨ih₁, ih₂⟩ := fourth_pow_thirty_one_bounds tl (fun z hz => hall z (by simp [hz]))
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
    · simp; omega
    · simp; omega
    · simp; omega

/-- **Dyadic Singular-Series Lower Bound `G(2^r * m) ≥ 2^(r + 2)`**:
for every `r ≥ 2` and `m ≥ 1`, `WaringAsymptoticBound (2^r * m) (2^(r + 2) - 1)` fails. -/
theorem not_waringAsymptoticBound_dyadic {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) :
    ¬ WaringAsymptoticBound (2 ^ r * m) (2 ^ (r + 2) - 1) := by
  let k := 2 ^ r * m
  let M := 2 ^ (r + 2)
  have hr2 : r + 2 ≤ 2 ^ r := two_pow_ge_add_two r hr
  have hk_ge : r + 2 ≤ k := le_trans hr2 (Nat.le_mul_of_pos_right _ hm)
  have hM_ge : 16 ≤ M := by
    calc 16 = 2 ^ 4 := by decide
      _ ≤ 2 ^ (r + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  refine not_waringAsymptoticBound_of_modular_descent (N₀ := 2 ^ (r + 3) - 1)
    (M := M) (p := 2)
    (by omega) (by decide) (by omega) (by omega)
    (Nat.pow_dvd_pow 2 hk_ge) ?_ ?_ ?_
  · intro x hodd
    have h1 : x ^ (2 ^ r) ≡ 1 [MOD M] := by
      change x ^ (2 ^ r) % M = 1 % M
      rw [odd_pow_two_pow_mod hr hodd, Nat.mod_eq_of_lt (by omega : 1 < M)]
    have hm_pow : (x ^ (2 ^ r)) ^ m ≡ 1 ^ m [MOD M] := h1.pow m
    rw [← pow_mul, one_pow] at hm_pow
    change x ^ k % M = 1
    rw [hm_pow, Nat.mod_eq_of_lt (by omega : 1 < M)]
  · have h32 : 32 ≤ 2 ^ (r + 3) := by
      calc 32 = 2 ^ 5 := by decide
        _ ≤ 2 ^ (r + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · rintro ⟨L, hlen, hsum⟩
    by_cases hrm : r = 2 ∧ m = 1
    · rcases hrm with ⟨rfl, rfl⟩
      have hlen15 : L.length = 15 := by simpa [M] using hlen
      have hsum31 : (L.map (fun z => z ^ 4)).sum = 31 := by simpa [k] using hsum
      have hall2 : ∀ z ∈ L, z ≤ 2 := by
        intro z hz
        have hzpow : z ^ 4 ≤ 31 := by
          have hmem : z ^ 4 ∈ L.map (fun y => y ^ 4) := List.mem_map_of_mem hz
          exact le_trans (List.le_sum_of_mem hmem) (by omega)
        by_contra hgt
        have h3 : 3 ≤ z := by omega
        have h81 : 81 ≤ z ^ 4 := by
          calc 81 = 3 ^ 4 := by decide
            _ ≤ z ^ 4 := Nat.pow_le_pow_left h3 4
        omega
      have ⟨hb₁, hb₂⟩ := fourth_pow_thirty_one_bounds L hall2
      omega
    · have hk_big : r + 3 ≤ k := by
        by_cases hr3 : 3 ≤ r
        · have h5 := two_pow_ge_add_two r (by omega)
          -- For r ≥ 3: 2^r ≥ 2 * (r + 1)? Check r = 3: 8 ≥ 6 = 3 + 3!
          have hr3_pow : r + 3 ≤ 2 ^ r := by
            obtain ⟨d, rfl⟩ : ∃ d, r = d + 3 := ⟨r - 3, by omega⟩
            have hd := two_pow_ge_add_two (d + 2) (by omega)
            calc d + 3 + 3 ≤ 2 * (d + 2 + 2) := by omega
              _ ≤ 2 * 2 ^ (d + 2) := Nat.mul_le_mul_left 2 hd
              _ = 2 ^ (d + 3) := by ring
          exact le_trans hr3_pow (Nat.le_mul_of_pos_right _ hm)
        · have hr_eq : r = 2 := by omega
          have hm2 : 2 ≤ m := by omega
          subst hr_eq
          dsimp [k]; omega
      change L.length = M - 1 at hlen
      change (L.map (fun z => z ^ k)).sum = 2 ^ (r + 3) - 1 at hsum
      have hall1 : ∀ z ∈ L, z ≤ 1 := by
        intro z hz
        have hzpow : z ^ k ≤ 2 ^ (r + 3) - 1 := by
          have hmem : z ^ k ∈ L.map (fun y => y ^ k) := List.mem_map_of_mem hz
          exact le_trans (List.le_sum_of_mem hmem) (by rw [hsum])
        by_contra hgt
        have h2 : 2 ≤ z := by omega
        have h2k : 2 ^ (r + 3) ≤ z ^ k := by
          calc 2 ^ (r + 3) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk_big
            _ ≤ z ^ k := Nat.pow_le_pow_left h2 k
        have hpos3 : 1 ≤ 2 ^ (r + 3) := Nat.one_le_pow _ _ (by decide)
        omega
      have hle := list_sum_le_length_of_all_le_one (k := k) L hall1
      have hM_mul : 2 ^ (r + 3) = 2 * M := by dsimp [M]; ring
      omega

/-! ## Odd-Prime Totient Infinite-Descent Lower Bound `G(p^r * (p - 1) * m) ≥ p^(r + 1)` -/

private theorem two_pow_ge_two_mul_succ : ∀ n : ℕ, 4 ≤ n → 2 * (n + 1) ≤ 2 ^ n
  | 0, hn => by omega
  | 1, hn => by omega
  | 2, hn => by omega
  | 3, hn => by omega
  | 4, _ => by decide
  | n + 5, _ => by
    have ih := two_pow_ge_two_mul_succ (n + 4) (by omega)
    calc 2 * (n + 5 + 1) ≤ 2 * (2 * (n + 4 + 1)) := by omega
      _ ≤ 2 * 2 ^ (n + 4) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 5) := by ring

private theorem four_pow_ge_two_mul_sq : ∀ p : ℕ, 3 ≤ p → 2 * p ^ 2 ≤ 4 ^ p
  | 0, hp => by omega
  | 1, hp => by omega
  | 2, hp => by omega
  | 3, _ => by decide
  | p + 4, _ => by
    have ih := four_pow_ge_two_mul_sq (p + 3) (by omega)
    have hquad : 2 * (p + 4) ^ 2 ≤ 4 * (2 * (p + 3) ^ 2) := by nlinarith
    calc 2 * (p + 4) ^ 2 ≤ 4 * (2 * (p + 3) ^ 2) := hquad
      _ ≤ 4 * 4 ^ (p + 3) := Nat.mul_le_mul_left 4 ih
      _ = 4 ^ (p + 4) := by ring

private theorem two_pow_prime_totient_ge {p r m : ℕ} (hp3 : 3 ≤ p) (hm : 1 ≤ m)
    (hne : ¬ (p = 3 ∧ r = 0 ∧ m = 1)) :
    2 * p ^ (r + 1) ≤ 2 ^ (p ^ r * (p - 1) * m) := by
  cases r with
  | zero =>
    simp only [pow_zero, Nat.zero_add, pow_one, one_mul]
    by_cases hp4 : 5 ≤ p
    · have hbase := two_pow_ge_two_mul_succ (p - 1) (by omega)
      have hsub : p - 1 + 1 = p := by omega
      rw [hsub] at hbase
      exact le_trans hbase (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hm))
    · have hp_eq : (p = 3 ∨ p = 4) := by omega
      rcases hp_eq with rfl | rfl
      · have hm2 : 2 ≤ m := by omega
        calc 2 * 3 ≤ 16 := by decide
          _ = 2 ^ 4 := by decide
          _ ≤ 2 ^ ((3 - 1) * m) := Nat.pow_le_pow_right (by decide) (by omega)
      · calc 2 * 4 ≤ 8 := by decide
          _ = 2 ^ 3 := by decide
          _ ≤ 2 ^ ((4 - 1) * m) := Nat.pow_le_pow_right (by decide) (by omega)
  | succ d =>
    have hstep : ∀ t : ℕ, 2 * p ^ (t + 2) ≤ 2 ^ (p ^ (t + 1) * (p - 1)) := by
      intro t
      induction t with
      | zero =>
        simp only [Nat.zero_add, pow_one]
        have h4 := four_pow_ge_two_mul_sq p hp3
        have h4eq : 4 ^ p = 2 ^ (p * 2) := by
          calc 4 ^ p = (2 ^ 2) ^ p := by norm_num
            _ = 2 ^ (2 * p) := by rw [← pow_mul]
            _ = 2 ^ (p * 2) := by rw [Nat.mul_comm]
        rw [h4eq] at h4
        have hle_exp : p * 2 ≤ p * (p - 1) := Nat.mul_le_mul_left p (by omega)
        exact le_trans h4 (Nat.pow_le_pow_right (by decide) hle_exp)
      | succ t ih =>
        have hcube : 2 * p ^ (t + 3) ≤ (2 * p ^ (t + 2)) ^ 3 := by
          have hp1 : 1 ≤ p ^ (t + 2) := Nat.one_le_pow _ _ (by omega)
          have h1 : 2 * p ^ (t + 3) = 2 * p * p ^ (t + 2) := by ring
          have h2 : (2 * p ^ (t + 2)) ^ 3 = 8 * (p ^ (t + 2)) ^ 2 * p ^ (t + 2) := by ring
          have h3 : p ≤ (p ^ (t + 2)) ^ 2 := by
            calc p = p ^ 1 := by ring
              _ ≤ p ^ (t + 2) := Nat.pow_le_pow_right (by omega) (by omega)
              _ ≤ p ^ (t + 2) * p ^ (t + 2) := Nat.le_mul_of_pos_right _ hp1
              _ = (p ^ (t + 2)) ^ 2 := by ring
          nlinarith
        calc 2 * p ^ (t + 3)
            ≤ (2 * p ^ (t + 2)) ^ 3 := hcube
          _ ≤ (2 * p ^ (t + 2)) ^ p :=
              Nat.pow_le_pow_right (by positivity) hp3
          _ ≤ (2 ^ (p ^ (t + 1) * (p - 1))) ^ p := Nat.pow_le_pow_left ih p
          _ = 2 ^ (p ^ (t + 2) * (p - 1)) := by
              rw [← pow_mul]
              congr 1
              ring
    exact le_trans (hstep d) (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hm))

private theorem pow_ge_succ_of_ge_three {p : ℕ} (hp : 3 ≤ p) : ∀ r : ℕ, r + 1 ≤ p ^ r
  | 0 => by simp
  | r + 1 => by
    have ih := pow_ge_succ_of_ge_three hp r
    calc r + 1 + 1 ≤ 3 * (r + 1) := by omega
      _ ≤ p * (r + 1) := Nat.mul_le_mul_right _ hp
      _ ≤ p * p ^ r := Nat.mul_le_mul_left p ih
      _ = p ^ (r + 1) := by ring

/-- **Odd-Prime Totient Singular-Series Lower Bound `G(p^r * (p - 1) * m) ≥ p^(r + 1)`**:
for every odd prime `p`, `r ≥ 0`, and `m ≥ 1` with `(p, r, m) ≠ (3, 0, 1)`,
`WaringAsymptoticBound (p^r * (p - 1) * m) (p^(r + 1) - 1)` fails. -/
theorem not_waringAsymptoticBound_odd_prime_totient {p r m : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 1 ≤ m)
    (hne : ¬ (p = 3 ∧ r = 0 ∧ m = 1)) :
    ¬ WaringAsymptoticBound (p ^ r * (p - 1) * m) (p ^ (r + 1) - 1) := by
  let k := p ^ r * (p - 1) * m
  let M := p ^ (r + 1)
  have hM_ge : 3 ≤ M := by
    calc 3 = 3 ^ 1 := by decide
      _ ≤ p ^ 1 := Nat.pow_le_pow_left hp3 1
      _ ≤ p ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hk_ge_r1 : r + 1 ≤ k := by
    have hr1 : r + 1 ≤ p ^ r := pow_ge_succ_of_ge_three hp3 r
    have hp_sub : 2 ≤ p - 1 := by omega
    calc r + 1 ≤ (r + 1) * 2 * 1 := by omega
      _ ≤ p ^ r * (p - 1) * m :=
          Nat.mul_le_mul (Nat.mul_le_mul hr1 hp_sub) hm
  refine not_waringAsymptoticBound_of_modular_descent (N₀ := 2 * M - 1)
    (M := M) (p := p)
    (by omega) (by omega) (by omega) (by omega)
    (Nat.pow_dvd_pow p hk_ge_r1) ?_ (by omega) ?_
  · intro x hndiv
    have hcop_p : p.Coprime x := hp.coprime_iff_not_dvd.mpr hndiv
    have hcop_M : x.Coprime M := hcop_p.symm.pow_right (r + 1)
    have htot := Nat.ModEq.pow_totient hcop_M
    have htot_eq : M.totient = p ^ r * (p - 1) := by
      dsimp [M]
      simpa using Nat.totient_prime_pow hp (Nat.succ_pos r)
    rw [htot_eq] at htot
    have hm_pow : (x ^ (p ^ r * (p - 1))) ^ m ≡ 1 ^ m [MOD M] := htot.pow m
    rw [← pow_mul, one_pow] at hm_pow
    change x ^ k % M = 1
    rw [hm_pow, Nat.mod_eq_of_lt (by omega : 1 < M)]
  · rintro ⟨L, hlen, hsum⟩
    change L.length = M - 1 at hlen
    change (L.map (fun z => z ^ k)).sum = 2 * M - 1 at hsum
    have h2k : 2 * M ≤ 2 ^ k := two_pow_prime_totient_ge hp3 hm hne
    have hall1 : ∀ z ∈ L, z ≤ 1 := by
      intro z hz
      have hzpow : z ^ k ≤ 2 * M - 1 := by
        have hmem : z ^ k ∈ L.map (fun y => y ^ k) := List.mem_map_of_mem hz
        exact le_trans (List.le_sum_of_mem hmem) (by rw [hsum])
      by_contra hgt
      have h2 : 2 ≤ z := by omega
      have hzk : 2 * M ≤ z ^ k := le_trans h2k (Nat.pow_le_pow_left h2 k)
      omega
    have hle := list_sum_le_length_of_all_le_one (k := k) L hall1
    omega

/-- Concrete unconditional `G(k)` lower bounds for fifth and higher powers:
`G(5) ≥ 6`, `G(6) ≥ 9`, `G(7) ≥ 8`, `G(8) ≥ 32`, `G(9) ≥ 10`, `G(10) ≥ 11`,
`G(11) ≥ 12`, `G(12) ≥ 16`, `G(16) ≥ 64`, `G(18) ≥ 27`, and `G(20) ≥ 25`. -/
theorem higher_power_waring_lower_bound_corollaries :
    ¬ WaringAsymptoticBound 5 5 ∧
    ¬ WaringAsymptoticBound 6 8 ∧
    ¬ WaringAsymptoticBound 7 7 ∧
    ¬ WaringAsymptoticBound 8 31 ∧
    ¬ WaringAsymptoticBound 9 9 ∧
    ¬ WaringAsymptoticBound 10 10 ∧
    ¬ WaringAsymptoticBound 11 11 ∧
    ¬ WaringAsymptoticBound 12 15 ∧
    ¬ WaringAsymptoticBound 16 63 ∧
    ¬ WaringAsymptoticBound 18 26 ∧
    ¬ WaringAsymptoticBound 20 24 := by
  refine ⟨not_waringAsymptoticBound_self (by decide),
    ?_, not_waringAsymptoticBound_self (by decide),
    ?_, not_waringAsymptoticBound_self (by decide),
    ?_, not_waringAsymptoticBound_self (by decide),
    ?_, ?_, ?_, ?_⟩
  · simpa using not_waringAsymptoticBound_odd_prime_totient
      (p := 3) (r := 1) (m := 1) (by decide) (by decide) (by decide) (by decide)
  · simpa using not_waringAsymptoticBound_dyadic (r := 3) (m := 1) (by decide) (by decide)
  · simpa using not_waringAsymptoticBound_odd_prime_totient
      (p := 11) (r := 0) (m := 1) (by decide) (by decide) (by decide) (by decide)
  · simpa using not_waringAsymptoticBound_dyadic (r := 2) (m := 3) (by decide) (by decide)
  · simpa using not_waringAsymptoticBound_dyadic (r := 4) (m := 1) (by decide) (by decide)
  · simpa using not_waringAsymptoticBound_odd_prime_totient
      (p := 3) (r := 2) (m := 1) (by decide) (by decide) (by decide) (by decide)
  · simpa using not_waringAsymptoticBound_odd_prime_totient
      (p := 5) (r := 1) (m := 1) (by decide) (by decide) (by decide) (by decide)

end TruthMines.WaringFifthAndHigherPowers
