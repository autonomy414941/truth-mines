module

public import TruthMines.Results.HadamardCeiling.Statement
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

noncomputable section

namespace TruthMines.Results.HadamardCeiling

open Finset
open scoped BigOperators Classical

/-!
An expander overlay using 24 permutations. Count sets and permutations
directly, so the graph produced below need not depend on a spectral
expander construction.
-/

private theorem ratios {r n : ℕ} (hr : 4*r ≤ 3*n) (k : ℕ) :
    4^k * r.choose k ≤ 3^k * n.choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    rw [mul_assoc, Nat.choose_succ_right_eq, mul_assoc (3^_), Nat.choose_succ_right_eq]
    calc
      _ = (4^k * r.choose k) * (4*(r-k)) := by ring
      _ ≤ (3^k * n.choose k) * (3*(n-k)) := Nat.mul_le_mul ih (by omega)
      _ = _ := by ring

private theorem right_mono {n i j : ℕ} (h : i ≤ j) (ht : 2*j ≤ n) :
    n.choose i ≤ n.choose j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    refine (ih (by omega)).trans ?_
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_le_mul_left _ (by omega)

private theorem pairs_count {n k r : ℕ} (hk : 2*k ≤ n) (ha : k ≤ r) (hb : r ≤ 2*k) :
    n.choose k * n.choose r ≤ n.choose k ^ 3 := by
  have h : n.choose r ≤ n.choose k * n.choose k := by
    calc
      _ ≤ n.choose r * r.choose k :=
        Nat.le_mul_of_pos_right _ (Nat.choose_pos ha)
      _ = n.choose k * (n-k).choose (r-k) := Nat.choose_mul ha
      _ ≤ n.choose k * n.choose k := by
        apply Nat.mul_le_mul_left
        exact (Nat.choose_le_choose _ (Nat.sub_le n k)).trans
          (right_mono (by omega) hk)
  calc
    _ ≤ n.choose k * (n.choose k * n.choose k) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

variable {I : Type} [Fintype I]

private def hits (S T : Finset I) : Finset (Equiv.Perm I) :=
  univ.filter fun e => S.image e ⊆ T

private def stable (S : Finset I) : Finset (Equiv.Perm I) :=
  univ.filter fun e => S.image e = S

private theorem copy_set (S U : Finset I) (hu : U.card = S.card) :
    ∃ e : Equiv.Perm I, S.image e = U := by
  let e : S ≃ U := equivOfCardEq hu.symm
  let p : Equiv.Perm I := Equiv.extendSubtype
    (p := fun x => x ∈ S) (q := fun x => x ∈ U) e
  refine ⟨p, eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    have he : p y = ↑(e ⟨y, hy⟩) :=
      Equiv.extendSubtype_apply_of_mem (p := fun a => a ∈ S) (q := fun a => a ∈ U) e y hy
    rw [he]
    exact (e ⟨y, hy⟩).property
  · rw [card_image_of_injective _ p.injective, hu]

private theorem hits_count (S T : Finset I) :
    (hits S T).card = T.card.choose S.card * (stable S).card := by
  have h : Set.MapsTo (fun e : Equiv.Perm I => S.image e)
      (↑(hits S T)) (↑(T.powersetCard S.card)) := by
    intro e he
    exact mem_powersetCard.mpr
      ⟨(mem_filter.mp he).2, card_image_of_injective _ e.injective⟩
  rw [card_eq_sum_card_fiberwise h, ← card_powersetCard S.card T]
  refine sum_const_nat ?_
  intro U hU
  obtain ⟨sub, hc⟩ := mem_powersetCard.mp hU
  obtain ⟨p, hp⟩ := copy_set S U hc
  have hp' : U.image p.symm = S := by
    rw [← hp, image_image]
    simp [Function.comp_def]
  refine card_bij' (fun e _ => e.trans p.symm) (fun e _ => e.trans p) ?_ ?_ ?_ ?_
  · intro e he
    have hh := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _, by
      change S.image (p.symm ∘ e) = S
      rw [← image_image, hh, hp']⟩
  · intro e he
    have hh := (mem_filter.mp he).2
    have h1 : S.image (e.trans p) = U := by
      change S.image (p ∘ e) = U
      rw [← image_image, hh, hp]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1 ▸ sub⟩, h1⟩
  · intro e _
    ext x
    simp
  · intro e _
    ext x
    simp

private theorem hits_ratio (S T : Finset I) :
    (Fintype.card I).choose S.card * (hits S T).card =
    T.card.choose S.card * Fintype.card (Equiv.Perm I) := by
  have h : hits S univ = univ := by ext; simp [hits]
  have h' := hits_count S univ
  rw [h, card_univ, card_univ] at h'
  rw [hits_count, h']
  ring


private theorem tuple_estimate {k A B M h : ℕ} (hA : 0 < A)
    (hAB : 4^k * B ≤ 3^k * A) (hs : B ≤ 4^k) (hc : A*h = B*M) :
    2^k * (A^3 * h^24) ≤ M^24 := by
  have hr : 4^k * h ≤ 3^k * M := by
    apply Nat.le_of_mul_le_mul_left _ hA
    calc
      _ = (4^k * B) * M := by rw [mul_left_comm, hc, mul_assoc]
      _ ≤ (3^k * A) * M := Nat.mul_le_mul_right _ hAB
      _ = _ := by ring
  have hh : A*h ≤ 4^k*M := hc.trans_le (Nat.mul_le_mul_right M hs)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (4^k)^21 by positivity)
  calc
    _ = 2^k * (A*h)^3 * (4^k*h)^21 := by ring
    _ ≤ 2^k * (4^k*M)^3 * (3^k*M)^21 := by gcongr
    _ = (2*4^3*3^21)^k * M^24 := by
      rw [mul_pow (2*_), mul_pow 2, ← pow_mul 3 21, ← pow_mul 4 3,
          Nat.mul_comm 3 k, Nat.mul_comm 21 k]
      ring
    _ ≤ (4^21)^k * M^24 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)
    _ = _ := by rw [← pow_mul, Nat.mul_comm 21, pow_mul]

private def tuples (S T : Finset I) : Finset (Fin 24 → Equiv.Perm I) :=
  univ.image fun f : Fin 24 → ↥(hits S T) => fun i => (f i).val

private theorem tuples_mem {S T : Finset I} (p : Fin 24 → Equiv.Perm I)
    (h : ∀ i, S.image (p i) ⊆ T) : p ∈ tuples S T :=
  mem_image.mpr ⟨fun i => ⟨p i, mem_filter.mpr ⟨mem_univ _, h i⟩⟩, mem_univ _, rfl⟩

private def small (I : Type) [Fintype I] (k : ℕ) : Finset (Fin 24 → Equiv.Perm I) :=
  (univ.powersetCard k).biUnion fun S =>
    (univ.powersetCard (3*k/2)).biUnion fun T => tuples S T

private theorem small_le (I : Type) [Fintype I] {k : ℕ} (hk : 2*k ≤ Fintype.card I) :
    2^k * (small I k).card ≤ Fintype.card (Fin 24 → Equiv.Perm I) := by
  let n := Fintype.card I
  let r := 3*k/2
  let M := Fintype.card (Equiv.Perm I)
  let u := (univ : Finset I).powersetCard k
  let v := (univ : Finset I).powersetCard r
  have hu : u.card = n.choose k := by simp [u, n]
  have hv : v.card = n.choose r := by simp [v, n]
  have hkn : 2*k ≤ n := hk
  have hkr : k ≤ r := by unfold r; omega
  have hctrl : 4*r ≤ 3*n := by unfold r; omega
  have hpair := pairs_count hk hkr (by unfold r; omega)
  have h1 (S : Finset I) (hS : S ∈ u) (T : Finset I) (hT : T ∈ v) :
      2^k * ((u.card*v.card) * (tuples S T).card) ≤ M^24 := by
    have eS := (mem_powersetCard.mp hS).2
    have eT := (mem_powersetCard.mp hT).2
    have hconst := hits_ratio S T
    rw [eS, eT] at hconst
    have hs : r.choose k ≤ 4^k := calc
      _ ≤ 2^r := Nat.choose_le_two_pow _ _
      _ ≤ 2^(2*k) := Nat.pow_le_pow_right (by decide) (by unfold r; omega)
      _ = _ := by rw [pow_mul]; norm_num
    have hb : (tuples S T).card ≤ (hits S T).card^24 := by
      refine card_image_le.trans ?_
      simp
    rw [hu, hv]
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul hpair hb)).trans ?_
    exact tuple_estimate (Nat.choose_pos (by omega : k ≤ n))
      (ratios hctrl k) hs hconst
  have hlim : (small I k).card ≤ ∑ S ∈ u, ∑ T ∈ v, (tuples S T).card :=
    card_biUnion_le.trans (sum_le_sum fun S _ => card_biUnion_le)
  have hlim' : 2^k * ((u.card*v.card) * (small I k).card) ≤ u.card*v.card*M^24 := by
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlim)).trans ?_
    rw [mul_sum, mul_sum]
    calc
      _ ≤ ∑ _S ∈ u, ∑ _T ∈ v, M^24 := by
        refine sum_le_sum fun S hS => ?_
        rw [mul_sum, mul_sum]
        exact sum_le_sum fun T hT => h1 S hS T hT
      _ = _ := by simp [mul_assoc]
  have hpos : 0 < u.card*v.card := by
    rw [hu, hv]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  rw [mul_left_comm] at hlim'
  rw [Fintype.card_fun, Fintype.card_fin]
  exact Nat.le_of_mul_le_mul_left hlim' hpos


private theorem sum_small (f : ℕ → ℕ) {M n : ℕ} (hM : 0 < M)
    (hf : ∀ i < n, 2^(i+1) * f i ≤ M) : (∑ i ∈ range n, f i) < M := by
  have h : 2^n * (∑ i ∈ range n, f i) + M ≤ 2^n * M := by
    clear hM
    induction n with
    | zero => simp
    | succ n ih =>
      specialize ih fun i hi => hf i (by omega)
      have h1 := hf n (by omega)
      rw [pow_succ] at h1
      rw [sum_range_succ, pow_succ]
      nlinarith only [ih, h1]
  by_contra! hle
  have := Nat.mul_le_mul_left (2^n) hle
  omega

public theorem expander_layer (I : Type) [Fintype I] :
    ∃ P : Fin 24 → Equiv.Perm I, ∀ S : Finset I, 2*S.card ≤ Fintype.card I →
      3*S.card ≤ 2*(univ.biUnion fun t => S.image (P t)).card := by
  let n := Fintype.card I
  let bad := (range (n/2)).biUnion fun i => small I (i+1)
  have hb : bad.card < (univ : Finset (Fin 24 → Equiv.Perm I)).card := by
    rw [card_univ]
    exact card_biUnion_le.trans_lt
      (sum_small (fun i => (small I (i+1)).card) Fintype.card_pos
        (fun i hi => small_le I (by change 2*(i+1) ≤ n; omega)))
  obtain ⟨P, _, hP⟩ := exists_mem_notMem_of_card_lt_card hb
  refine ⟨P, fun S hS => ?_⟩
  by_contra! hlt
  have hsn : 2*S.card ≤ n := hS
  obtain ⟨T, hT, hc⟩ := exists_superset_card_eq
    (s := univ.biUnion fun t => S.image (P t)) (n := 3*S.card/2)
    (by omega) (by omega)
  apply hP
  refine mem_biUnion.mpr ⟨S.card-1, mem_range.mpr (by omega), ?_⟩
  rw [show S.card-1+1 = S.card by omega]
  refine mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, ?_⟩
  refine mem_biUnion.mpr ⟨T, mem_powersetCard.mpr ⟨subset_univ _, hc⟩, ?_⟩
  exact tuples_mem P fun i => biUnion_subset.mp hT i (mem_univ _)

end TruthMines.Results.HadamardCeiling
