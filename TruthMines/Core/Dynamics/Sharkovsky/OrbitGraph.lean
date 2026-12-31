/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue
public import TruthMines.Core.Dynamics.Sharkovsky.MarkovGraph

/-!
# Periodic Orbit Markov Graphs and Low-Period Forcing

This module builds the combinatorial Markov graph associated to a sorted periodic orbit of a
continuous real map `f : ℝ → ℝ` and proves:

1. **`exists_minimalPeriod_one_of_ge_two`**: any continuous `f : ℝ → ℝ` with a periodic point
   of minimal period `m ≥ 2` has a fixed point (`minimalPeriod f y = 1`).
2. **`exists_minimalPeriod_two_of_four`**: any continuous `f : ℝ → ℝ` with a periodic point
   of minimal period `4` has a periodic point of minimal period `2`.
3. **Orbit Markov graph machinery** (`SortedOrbit`, `mEdge`, `exists_minimalPeriod_ge_of_cycle`,
   `exists_self_loop`, `all_reachable_from_self_loop`, `exists_nonloop_edge_to_loop`,
   `exists_hamiltonian_no_shortcut`) used to establish Štefan's orbit structure and the
   Odd Period Theorem in `TruthMines.Core.Dynamics.Sharkovsky.OddPeriod`.

## References

* P. Štefan, *A theorem of Šarkovskii on the existence of periodic orbits of continuous
  endomorphisms of the real line*, Comm. Math. Phys. 54 (1977), 237–248.
* P. D. Straffin Jr., *Periodic points of continuous functions*, Math. Mag. 51 (1978), 99–105.
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press (1995), §15.3.
* K. Burns and B. Hasselblatt, *The Sharkovsky theorem: a natural direct proof*,
  Amer. Math. Monthly 118 (2011), 229–244.
-/

@[expose] public section

set_option autoImplicit false

open Set Function

namespace TruthMines.Core.Dynamics.Sharkovsky

section SortedOrbit

/-- Sorted representation of a finite periodic orbit of `f : ℝ → ℝ` of minimal period `m`. -/
structure SortedOrbit (f : ℝ → ℝ) (m : ℕ) where
  /-- The orbit length is strictly positive. -/
  pos : 0 < m
  /-- The `m` points of the periodic orbit in strictly increasing order. -/
  pts : Fin m → ℝ
  /-- Strict monotonicity of the orbit enumeration. -/
  strictMono : StrictMono pts
  /-- The induced cyclic permutation on `Fin m`. -/
  perm : Equiv.Perm (Fin m)
  /-- Action of `f` on the sorted orbit points. -/
  map_pts : ∀ i : Fin m, f (pts i) = pts (perm i)
  /-- Transitivity of `perm` (the orbit is a single `m`-cycle). -/
  transitive : ∀ i j : Fin m, ∃ t < m, perm^[t] i = j
  /-- Every point on the orbit has minimal period `m`. -/
  minimalPeriod_pts : ∀ i : Fin m, minimalPeriod f (pts i) = m

theorem SortedOrbit.exists {f : ℝ → ℝ} {x : ℝ} {m : ℕ}
    (hm : 0 < m) (hper : minimalPeriod f x = m) :
    Nonempty (SortedOrbit f m) := by
  classical
  let g : Fin m → ℝ := fun k => f^[k.1] x
  have hg_inj : Injective g := by
    intro a b hab
    have hinj := iterate_injOn_Iio_minimalPeriod (f := f) (x := x)
    have ha : a.1 ∈ Iio (minimalPeriod f x) := by rw [hper]; exact a.2
    have hb : b.1 ∈ Iio (minimalPeriod f x) := by rw [hper]; exact b.2
    exact Fin.ext (hinj ha hb hab)
  let S : Finset ℝ := Finset.univ.image g
  have hS_card : S.card = m := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  let ord : Fin m ≃o S := S.orderIsoOfFin hS_card
  let pts : Fin m → ℝ := fun i => (ord i : ℝ)
  have hpts_mono : StrictMono pts := fun a b hab => ord.strictMono hab
  have hmem_S : ∀ y, y ∈ S ↔ ∃ k : Fin m, f^[k.1] x = y := by
    intro y
    simp [S, g]
  have hmem_pts : ∀ i : Fin m, f (pts i) ∈ S := by
    intro i
    obtain ⟨k, hk⟩ := (hmem_S (pts i)).mp (ord i).2
    rw [hmem_S]
    refine ⟨⟨(k.1 + 1) % m, Nat.mod_lt _ hm⟩, ?_⟩
    rw [← hk, ← iterate_succ_apply' f k.1 x]
    have hmod := iterate_mod_minimalPeriod_eq (f := f) (x := x) (n := k.1 + 1)
    rw [hper] at hmod
    exact hmod
  let σfn : Fin m → Fin m := fun i => ord.symm ⟨f (pts i), hmem_pts i⟩
  have hσ_map : ∀ i : Fin m, f (pts i) = pts (σfn i) := by
    intro i
    simp [pts, σfn]
  have hσ_inj : Injective σfn := by
    intro a b hab
    have hfab : f (pts a) = f (pts b) := by rw [hσ_map a, hσ_map b, hab]
    obtain ⟨ka, hka⟩ := (hmem_S (pts a)).mp (ord a).2
    obtain ⟨kb, hkb⟩ := (hmem_S (pts b)).mp (ord b).2
    have hper_x : IsPeriodicPt f m x := hper ▸ isPeriodicPt_minimalPeriod f x
    have hpa : IsPeriodicPt f m (pts a) := hka ▸ hper_x.apply_iterate ka.1
    have hpb : IsPeriodicPt f m (pts b) := hkb ▸ hper_x.apply_iterate kb.1
    have heq : pts a = pts b := hpa.eq_of_apply_eq_same hpb hm hfab
    exact hpts_mono.injective heq
  let perm : Equiv.Perm (Fin m) := Equiv.ofBijective σfn (Finite.injective_iff_bijective.mp hσ_inj)
  have hperm_map : ∀ i : Fin m, f (pts i) = pts (perm i) := hσ_map
  have hperm_iter : ∀ t i, f^[t] (pts i) = pts (perm^[t] i) := by
    intro t
    induction t with
    | zero => intro i; rfl
    | succ t ih =>
        intro i
        rw [iterate_succ_apply, iterate_succ_apply, hperm_map, ih]
  have htrans : ∀ i j : Fin m, ∃ t < m, perm^[t] i = j := by
    intro i j
    obtain ⟨ki, hki⟩ := (hmem_S (pts i)).mp (ord i).2
    obtain ⟨kj, hkj⟩ := (hmem_S (pts j)).mp (ord j).2
    let t := (kj.1 + m - ki.1) % m
    refine ⟨t, Nat.mod_lt _ hm, ?_⟩
    apply hpts_mono.injective
    rw [← hperm_iter, ← hki, ← hkj, ← iterate_add_apply]
    have hmod1 := iterate_mod_minimalPeriod_eq (f := f) (x := x) (n := t + ki.1)
    rw [hper] at hmod1
    rw [← hmod1]
    have hsum : (t + ki.1) % m = kj.1 := by
      change ((kj.1 + m - ki.1) % m + ki.1) % m = kj.1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : kj.1 + m - ki.1 + ki.1 = kj.1 + m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt kj.2]
    rw [hsum]
  have hmp : ∀ i : Fin m, minimalPeriod f (pts i) = m := by
    intro i
    obtain ⟨ki, hki⟩ := (hmem_S (pts i)).mp (ord i).2
    rw [← hki]
    have hmem : x ∈ periodicPts f := minimalPeriod_pos_iff_mem_periodicPts.mp (hper ▸ hm)
    rw [minimalPeriod_apply_iterate hmem ki.1, hper]
  exact ⟨⟨hm, pts, hpts_mono, perm, hperm_map, htrans, hmp⟩⟩

theorem SortedOrbit.iterate_map {f : ℝ → ℝ} {m : ℕ} (O : SortedOrbit f m) :
    ∀ t i, f^[t] (O.pts i) = O.pts (O.perm^[t] i) := by
  intro t
  induction t with
  | zero => intro i; rfl
  | succ t ih =>
      intro i
      rw [iterate_succ_apply, iterate_succ_apply, O.map_pts, ih]

theorem SortedOrbit.perm_ne_self {f : ℝ → ℝ} {m : ℕ} (O : SortedOrbit f m)
    (hm : 2 ≤ m) (i : Fin m) : O.perm i ≠ i := by
  intro h
  have hfix : IsFixedPt f (O.pts i) := by rw [IsFixedPt, O.map_pts, h]
  have h1 : minimalPeriod f (O.pts i) = 1 := minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
  have hm' := O.minimalPeriod_pts i
  omega

theorem SortedOrbit.invariant_eq_univ {f : ℝ → ℝ} {m : ℕ} (O : SortedOrbit f m)
    {A : Set (Fin m)} (hne : A.Nonempty) (hinv : ∀ i ∈ A, O.perm i ∈ A) :
    ∀ j : Fin m, j ∈ A := by
  obtain ⟨i, hi⟩ := hne
  intro j
  obtain ⟨t, ht, rfl⟩ := O.transitive i j
  clear ht
  induction t with
  | zero => exact hi
  | succ t ih => rw [iterate_succ_apply']; exact hinv _ ih

theorem SortedOrbit.perm_iterate_ne_self {f : ℝ → ℝ} {m : ℕ} (O : SortedOrbit f m)
    {t : ℕ} (ht0 : 0 < t) (htm : t < m) (i : Fin m) : O.perm^[t] i ≠ i := by
  intro h
  have hper : IsPeriodicPt f t (O.pts i) := by
    rw [IsPeriodicPt, IsFixedPt, O.iterate_map, h]
  have hdvd : minimalPeriod f (O.pts i) ∣ t := hper.minimalPeriod_dvd
  rw [O.minimalPeriod_pts i] at hdvd
  have hle : m ≤ t := Nat.le_of_dvd ht0 hdvd
  omega

end SortedOrbit

section LowPeriods

/-- Any continuous real map with a periodic point of minimal period `m ≥ 2` has a fixed point
(minimal period `1`). -/
theorem exists_minimalPeriod_one_of_ge_two {f : ℝ → ℝ} (hf : Continuous f)
    {x : ℝ} {m : ℕ} (hm : 2 ≤ m) (hper : minimalPeriod f x = m) :
    ∃ y, minimalPeriod f y = 1 := by
  obtain ⟨O⟩ := SortedOrbit.exists (by omega : 0 < m) hper
  let i0 : Fin m := ⟨0, by omega⟩
  let im : Fin m := ⟨m - 1, by omega⟩
  have h0_lt : i0 < O.perm i0 := by
    have hne : (O.perm i0).1 ≠ 0 := Fin.val_ne_of_ne (O.perm_ne_self hm i0)
    show (0 : ℕ) < (O.perm i0).1
    omega
  have hm_gt : O.perm im < im := by
    have hne : (O.perm im).1 ≠ m - 1 := Fin.val_ne_of_ne (O.perm_ne_self hm im)
    have hlt : (O.perm im).1 < m := (O.perm im).2
    show (O.perm im).1 < m - 1
    omega
  have hle_end : O.pts i0 ≤ O.pts im := O.strictMono.monotone (by show 0 ≤ m - 1; omega)
  have hg : ContinuousOn (fun y => f y - y) (Icc (O.pts i0) (O.pts im)) :=
    (hf.sub continuous_id).continuousOn
  have hg0 : 0 < f (O.pts i0) - O.pts i0 := by
    rw [O.map_pts]; linarith [O.strictMono h0_lt]
  have hgm : f (O.pts im) - O.pts im < 0 := by
    rw [O.map_pts]; linarith [O.strictMono hm_gt]
  obtain ⟨y, _, hfy⟩ := intermediate_value_Icc' hle_end hg ⟨hgm.le, hg0.le⟩
  exact ⟨y, minimalPeriod_eq_one_iff_isFixedPt.mpr (sub_eq_zero.mp hfy)⟩

private lemma fin4_cases (a : Fin 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  fin_cases a <;> simp

/-- Any continuous real map with a periodic point of minimal period `4` has a periodic point
of minimal period `2`. -/
theorem exists_minimalPeriod_two_of_four {f : ℝ → ℝ} (hf : Continuous f)
    {x : ℝ} (hper : minimalPeriod f x = 4) :
    ∃ y, minimalPeriod f y = 2 := by
  obtain ⟨O⟩ := SortedOrbit.exists (by omega : 0 < 4) hper
  let x0 := O.pts 0; let x1 := O.pts 1; let x2 := O.pts 2; let x3 := O.pts 3
  have h01 : x0 < x1 := O.strictMono (by decide : (0 : Fin 4) < 1)
  have h12 : x1 < x2 := O.strictMono (by decide : (1 : Fin 4) < 2)
  have h23 : x2 < x3 := O.strictMono (by decide : (2 : Fin 4) < 3)
  have hf_ne : ∀ i : Fin 4, f (O.pts i) ≠ O.pts i := by
    intro i h
    exact O.perm_ne_self (by omega) i (O.strictMono.injective (O.map_pts i ▸ h))
  have hsingle : ∀ (a₀ b₀ a₁ b₁ : ℝ) (k : Fin 4),
      a₀ ≤ b₀ → a₁ ≤ b₁ →
      (∀ z ∈ Icc a₀ b₀ ∩ Icc a₁ b₁, z = O.pts k) →
      SurjOn f (Icc a₀ b₀) (Icc a₁ b₁) →
      SurjOn f (Icc a₁ b₁) (Icc a₀ b₀) →
      ∃ y, minimalPeriod f y = 2 := by
    intro a₀ b₀ a₁ b₁ k h₀ h₁ hinter h01' h10'
    exact exists_minimalPeriod_two_of_two_cycle hf h₀ h₁ h01' h10' (fun z hz => by
      rw [hinter z hz]; exact hf_ne k)
  by_cases hswap : (O.perm 0 = 2 ∨ O.perm 0 = 3) ∧ (O.perm 1 = 2 ∨ O.perm 1 = 3)
  · have h01_ne : O.perm 0 ≠ O.perm 1 := fun h => by
      have := O.perm.injective h; exact absurd this (by decide)
    have hcov01 : SurjOn f (Icc x0 x1) (Icc x2 x3) := by
      rcases hswap.1 with h0 | h0 <;> rcases hswap.2 with h1 | h1
      · exact absurd (h0.trans h1.symm) h01_ne
      · exact surjOn_Icc_of_mem_Icc hf.continuousOn
          (left_mem_Icc.mpr h01.le) (right_mem_Icc.mpr h01.le)
          (by rw [O.map_pts, h0]) (by rw [O.map_pts, h1])
      · exact surjOn_Icc_of_mem_Icc hf.continuousOn
          (right_mem_Icc.mpr h01.le) (left_mem_Icc.mpr h01.le)
          (by rw [O.map_pts, h1]) (by rw [O.map_pts, h0])
      · exact absurd (h0.trans h1.symm) h01_ne
    have h23_in : ∀ i : Fin 4, i = 2 ∨ i = 3 → O.perm i = 0 ∨ O.perm i = 1 := by
      intro i hi
      rcases fin4_cases (O.perm i) with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        rcases hswap.1 with h0 | h0 <;> rcases hswap.2 with h1 | h1
        · exact h01_ne (h0.trans h1.symm)
        · have := O.perm.injective (h.trans h0.symm); rcases hi with rfl | rfl <;> exact absurd this (by decide)
        · have := O.perm.injective (h.trans h1.symm); rcases hi with rfl | rfl <;> exact absurd this (by decide)
        · exact h01_ne (h0.trans h1.symm)
      · exfalso
        rcases hswap.1 with h0 | h0 <;> rcases hswap.2 with h1 | h1
        · exact h01_ne (h0.trans h1.symm)
        · have := O.perm.injective (h.trans h1.symm); rcases hi with rfl | rfl <;> exact absurd this (by decide)
        · have := O.perm.injective (h.trans h0.symm); rcases hi with rfl | rfl <;> exact absurd this (by decide)
        · exact h01_ne (h0.trans h1.symm)
    have h23_ne : O.perm 2 ≠ O.perm 3 := fun h => by
      have := O.perm.injective h; exact absurd this (by decide)
    have hcov10 : SurjOn f (Icc x2 x3) (Icc x0 x1) := by
      rcases h23_in 2 (Or.inl rfl) with h2 | h2 <;> rcases h23_in 3 (Or.inr rfl) with h3 | h3
      · exact absurd (h2.trans h3.symm) h23_ne
      · exact surjOn_Icc_of_mem_Icc hf.continuousOn
          (left_mem_Icc.mpr h23.le) (right_mem_Icc.mpr h23.le)
          (by rw [O.map_pts, h2]) (by rw [O.map_pts, h3])
      · exact surjOn_Icc_of_mem_Icc hf.continuousOn
          (right_mem_Icc.mpr h23.le) (left_mem_Icc.mpr h23.le)
          (by rw [O.map_pts, h3]) (by rw [O.map_pts, h2])
      · exact absurd (h2.trans h3.symm) h23_ne
    exact exists_minimalPeriod_two_of_two_cycle hf h01.le h23.le hcov01 hcov10
      (fun z hz => by linarith [hz.1.2, hz.2.1])
  · have h0_ne0 : O.perm 0 ≠ 0 := O.perm_ne_self (by omega) 0
    have h1_ne1 : O.perm 1 ≠ 1 := O.perm_ne_self (by omega) 1
    have hcases : O.perm 0 = 1 ∨ O.perm 1 = 0 := by
      rcases fin4_cases (O.perm 0) with h0 | h0 | h0 | h0
      · exact absurd h0 h0_ne0
      · exact Or.inl h0
      · rcases fin4_cases (O.perm 1) with h1 | h1 | h1 | h1
        · exact Or.inr h1
        · exact absurd h1 h1_ne1
        · exact absurd ⟨Or.inl h0, Or.inl h1⟩ hswap
        · exact absurd ⟨Or.inl h0, Or.inr h1⟩ hswap
      · rcases fin4_cases (O.perm 1) with h1 | h1 | h1 | h1
        · exact Or.inr h1
        · exact absurd h1 h1_ne1
        · exact absurd ⟨Or.inr h0, Or.inl h1⟩ hswap
        · exact absurd ⟨Or.inr h0, Or.inr h1⟩ hswap
    rcases hcases with h01' | h10'
    · have h1_ne0 : O.perm 1 ≠ 0 := fun h =>
        O.perm_iterate_ne_self (t := 2) (by omega) (by omega) 0
          (by simp [iterate_succ_apply, h01', h])
      have h1_23 : O.perm 1 = 2 ∨ O.perm 1 = 3 := by
        rcases fin4_cases (O.perm 1) with h | h | h | h
        · exact absurd h h1_ne0
        · exact absurd h h1_ne1
        · exact Or.inl h
        · exact Or.inr h
      rcases h1_23 with h12' | h13'
      · have h23' : O.perm 2 = 3 := by
          rcases fin4_cases (O.perm 2) with h | h | h | h
          · exact absurd (by simp [iterate_succ_apply, h01', h12', h] : O.perm^[3] 0 = 0)
              (O.perm_iterate_ne_self (t := 3) (by omega) (by omega) 0)
          · exact absurd (O.perm.injective (h.trans h01'.symm)) (by decide)
          · exact absurd h (O.perm_ne_self (by omega) 2)
          · exact h
        have h30' : O.perm 3 = 0 := by
          rcases fin4_cases (O.perm 3) with h | h | h | h
          · exact h
          · exact absurd (O.perm.injective (h.trans h01'.symm)) (by decide)
          · exact absurd (O.perm.injective (h.trans h12'.symm)) (by decide)
          · exact absurd h (O.perm_ne_self (by omega) 3)
        exact hsingle x0 x2 x2 x3 2 (h01.trans h12).le h23.le
          (fun z hz => le_antisymm hz.1.2 hz.2.1)
          (surjOn_Icc_of_mem_Icc hf.continuousOn
            (left_mem_Icc.mpr (h01.trans h12).le) (right_mem_Icc.mpr (h01.trans h12).le)
            (by rw [O.map_pts, h01']; exact h12.le) (by rw [O.map_pts, h23']))
          (surjOn_Icc_of_mem_Icc hf.continuousOn
            (right_mem_Icc.mpr h23.le) (left_mem_Icc.mpr h23.le)
            (by rw [O.map_pts, h30']) (by rw [O.map_pts, h23']; exact h23.le))
      · have h20' : O.perm 2 = 0 := by
          rcases fin4_cases (O.perm 2) with h | h | h | h
          · exact h
          · exact absurd (O.perm.injective (h.trans h01'.symm)) (by decide)
          · exact absurd h (O.perm_ne_self (by omega) 2)
          · exact absurd (O.perm.injective (h.trans h13'.symm)) (by decide)
        exact hsingle x0 x1 x1 x3 1 h01.le (h12.trans h23).le
          (fun z hz => le_antisymm hz.1.2 hz.2.1)
          (surjOn_Icc_of_mem_Icc hf.continuousOn
            (left_mem_Icc.mpr h01.le) (right_mem_Icc.mpr h01.le)
            (by rw [O.map_pts, h01']) (by rw [O.map_pts, h13']))
          (surjOn_Icc_of_mem_Icc hf.continuousOn
            ⟨h12.le, h23.le⟩ (left_mem_Icc.mpr (h12.trans h23).le)
            (by rw [O.map_pts, h20']) (by rw [O.map_pts, h13']; exact (h12.trans h23).le))
    · have h0_ne1 : O.perm 0 ≠ 1 := fun h =>
        O.perm_iterate_ne_self (t := 2) (by omega) (by omega) 1
          (by simp [iterate_succ_apply, h10', h])
      have h0_23 : O.perm 0 = 2 ∨ O.perm 0 = 3 := by
        rcases fin4_cases (O.perm 0) with h | h | h | h
        · exact absurd h h0_ne0
        · exact absurd h h0_ne1
        · exact Or.inl h
        · exact Or.inr h
      rcases h0_23 with h02' | h03'
      · have h23' : O.perm 2 = 3 := by
          rcases fin4_cases (O.perm 2) with h | h | h | h
          · exact absurd (O.perm.injective (h.trans h10'.symm)) (by decide)
          · exact absurd (by simp [iterate_succ_apply, h10', h02', h] : O.perm^[3] 1 = 1)
              (O.perm_iterate_ne_self (t := 3) (by omega) (by omega) 1)
          · exact absurd h (O.perm_ne_self (by omega) 2)
          · exact h
        have h31' : O.perm 3 = 1 := by
          rcases fin4_cases (O.perm 3) with h | h | h | h
          · exact absurd (O.perm.injective (h.trans h10'.symm)) (by decide)
          · exact h
          · exact absurd (O.perm.injective (h.trans h02'.symm)) (by decide)
          · exact absurd h (O.perm_ne_self (by omega) 3)
        exact hsingle x1 x2 x2 x3 2 h12.le h23.le
          (fun z hz => le_antisymm hz.1.2 hz.2.1)
          (surjOn_Icc_of_mem_Icc hf.continuousOn
            (left_mem_Icc.mpr h12.le) (right_mem_Icc.mpr h12.le)
            (by rw [O.map_pts, h10']; exact (h01.trans h12).le) (by rw [O.map_pts, h23']))
          (surjOn_Icc_of_mem_Icc hf.continuousOn
            (right_mem_Icc.mpr h23.le) (left_mem_Icc.mpr h23.le)
            (by rw [O.map_pts, h31']) (by rw [O.map_pts, h23']; exact h23.le))
      · have h32' : O.perm 3 = 2 := by
          rcases fin4_cases (O.perm 3) with h | h | h | h
          · exact absurd (O.perm.injective (h.trans h10'.symm)) (by decide)
          · exact absurd (by simp [iterate_succ_apply, h10', h03', h] : O.perm^[3] 1 = 1)
              (O.perm_iterate_ne_self (t := 3) (by omega) (by omega) 1)
          · exact h
          · exact absurd h (O.perm_ne_self (by omega) 3)
        exact hsingle x0 x1 x1 x3 1 h01.le (h12.trans h23).le
          (fun z hz => le_antisymm hz.1.2 hz.2.1)
          (surjOn_Icc_of_mem_Icc hf.continuousOn
            (right_mem_Icc.mpr h01.le) (left_mem_Icc.mpr h01.le)
            (by rw [O.map_pts, h10']; exact h01.le) (by rw [O.map_pts, h03']))
          (surjOn_Icc_of_mem_Icc hf.continuousOn
            (left_mem_Icc.mpr (h12.trans h23).le) (right_mem_Icc.mpr (h12.trans h23).le)
            (by rw [O.map_pts, h10']) (by rw [O.map_pts, h32']; exact h12.le))

end LowPeriods

section OrbitMarkovGraph

/-- Combinatorial Markov edge `i → j` on the `m - 1` elementary intervals of a permutation `σ`
of `Fin m`: the closed interval spanned by `σ i` and `σ (i + 1)` contains `[j, j + 1]`. -/
def mEdge {m : ℕ} (σ : Equiv.Perm (Fin m)) (i j : Fin (m - 1)) : Prop :=
  min (σ ⟨i.1, by omega⟩).1 (σ ⟨i.1 + 1, by omega⟩).1 ≤ j.1 ∧
  j.1 + 1 ≤ max (σ ⟨i.1, by omega⟩).1 (σ ⟨i.1 + 1, by omega⟩).1

theorem mEdge_imp_surjOn {f : ℝ → ℝ} (hf : Continuous f) {m : ℕ}
    (O : SortedOrbit f m) {i j : Fin (m - 1)} (he : mEdge O.perm i j) :
    SurjOn f (Icc (O.pts ⟨i.1, by omega⟩) (O.pts ⟨i.1 + 1, by omega⟩))
              (Icc (O.pts ⟨j.1, by omega⟩) (O.pts ⟨j.1 + 1, by omega⟩)) := by
  have hi_le : O.pts ⟨i.1, by omega⟩ ≤ O.pts ⟨i.1 + 1, by omega⟩ :=
    O.strictMono.monotone (by show i.1 ≤ i.1 + 1; omega)
  apply surjOn_Icc_of_endpoints hf.continuousOn hi_le
  · rw [O.map_pts, O.map_pts]
    rcases le_total (O.perm ⟨i.1, by omega⟩).1 (O.perm ⟨i.1 + 1, by omega⟩).1 with h | h
    · rw [min_eq_left (O.strictMono.monotone (Fin.mk_le_mk.mpr h))]
      exact O.strictMono.monotone (Fin.le_def.mpr (by simpa [min_eq_left h] using he.1))
    · rw [min_eq_right (O.strictMono.monotone (Fin.mk_le_mk.mpr h))]
      exact O.strictMono.monotone (Fin.le_def.mpr (by simpa [min_eq_right h] using he.1))
  · rw [O.map_pts, O.map_pts]
    rcases le_total (O.perm ⟨i.1, by omega⟩).1 (O.perm ⟨i.1 + 1, by omega⟩).1 with h | h
    · rw [max_eq_right (O.strictMono.monotone (Fin.mk_le_mk.mpr h))]
      exact O.strictMono.monotone (Fin.le_def.mpr (by simpa [max_eq_right h] using he.2))
    · rw [max_eq_left (O.strictMono.monotone (Fin.mk_le_mk.mpr h))]
      exact O.strictMono.monotone (Fin.le_def.mpr (by simpa [max_eq_left h] using he.2))

/-- Elementary interval separation: if `y` realizes an aperiodic closed walk `w` of length `n ≥ 1`
in the Markov graph of `O`, then either `minimalPeriod f y = n`, or `y` lies in `range O.pts`
(hence `minimalPeriod f y = m`). -/
theorem minimalPeriod_eq_or_mem_orbit_of_walk {f : ℝ → ℝ} (hf : Continuous f)
    {m n : ℕ} (hn : 0 < n) (O : SortedOrbit f m) (w : Fin n → Fin (m - 1))
    (hwalk : ∀ k : Fin n, mEdge O.perm (w k) (w ⟨(k.1 + 1) % n, Nat.mod_lt _ hn⟩))
    (haper : ∀ d, 0 < d → d < n → d ∣ n →
      ∃ j : Fin n, w j ≠ w ⟨(j.1 + d) % n, Nat.mod_lt _ hn⟩) :
    ∃ y, IsPeriodicPt f n y ∧
      (∀ k (hk : k < n), f^[k] y ∈ Icc (O.pts ⟨(w ⟨k, hk⟩).1, by omega⟩)
                                       (O.pts ⟨(w ⟨k, hk⟩).1 + 1, by omega⟩)) ∧
      (minimalPeriod f y = n ∨ y ∈ range O.pts) := by
  let a : Fin n → ℝ := fun k => O.pts ⟨(w k).1, by omega⟩
  let b : Fin n → ℝ := fun k => O.pts ⟨(w k).1 + 1, by omega⟩
  have hab : ∀ k : Fin n, a k ≤ b k := fun k =>
    O.strictMono.monotone (by show (w k).1 ≤ (w k).1 + 1; omega)
  have hcov : ∀ k : Fin n,
      SurjOn f (Icc (a k) (b k))
        (Icc (a ⟨(k.1 + 1) % n, Nat.mod_lt _ hn⟩) (b ⟨(k.1 + 1) % n, Nat.mod_lt _ hn⟩)) :=
    fun k => mEdge_imp_surjOn hf O (hwalk k)
  obtain ⟨y, hper, htrack⟩ := exists_periodicPt_of_closed_walk hf hn a b hab hcov
  refine ⟨y, hper, htrack, ?_⟩
  by_cases hyO : y ∈ range O.pts
  · exact Or.inr hyO
  · left
    have hd_pos : 0 < minimalPeriod f y := hper.minimalPeriod_pos hn
    have hd_dvd : minimalPeriod f y ∣ n := hper.minimalPeriod_dvd
    have hd_le : minimalPeriod f y ≤ n := Nat.le_of_dvd hn hd_dvd
    rcases eq_or_lt_of_le hd_le with heq | hlt
    · exact heq
    · exfalso
      obtain ⟨j, hjne⟩ := haper (minimalPeriod f y) hd_pos hlt hd_dvd
      let z := f^[j.1] y
      have hz1 : z ∈ Icc (a j) (b j) := htrack j.1 j.2
      have hfd : f^[minimalPeriod f y] y = y := iterate_minimalPeriod
      have hfz_eq : f^[(j.1 + minimalPeriod f y) % n] y = z := by
        rw [hper.iterate_mod_apply, iterate_add_apply, hfd]
      have hz2 : z ∈ Icc (a ⟨(j.1 + minimalPeriod f y) % n, Nat.mod_lt _ hn⟩)
                         (b ⟨(j.1 + minimalPeriod f y) % n, Nat.mod_lt _ hn⟩) := by
        rw [← hfz_eq]
        exact htrack _ (Nat.mod_lt _ hn)
      have hzO : z ∈ range O.pts := by
        let u := w j
        let v := w ⟨(j.1 + minimalPeriod f y) % n, Nat.mod_lt _ hn⟩
        have huv : u.1 ≠ v.1 := Fin.val_ne_of_ne hjne
        rcases lt_or_gt_of_ne huv with hlt' | hgt'
        · have hle1 : (u.1 + 1) ≤ v.1 := by omega
          have hpts_le : O.pts ⟨u.1 + 1, by omega⟩ ≤ O.pts ⟨v.1, by omega⟩ :=
            O.strictMono.monotone (Fin.mk_le_mk.mpr hle1)
          have hzeq : z = O.pts ⟨v.1, by omega⟩ := le_antisymm (hz1.2.trans hpts_le) hz2.1
          exact ⟨⟨v.1, by omega⟩, hzeq.symm⟩
        · have hle1 : (v.1 + 1) ≤ u.1 := by omega
          have hpts_le : O.pts ⟨v.1 + 1, by omega⟩ ≤ O.pts ⟨u.1, by omega⟩ :=
            O.strictMono.monotone (Fin.mk_le_mk.mpr hle1)
          have hzeq : z = O.pts ⟨u.1, by omega⟩ := le_antisymm (hz2.2.trans hpts_le) hz1.1
          exact ⟨⟨u.1, by omega⟩, hzeq.symm⟩
      obtain ⟨r, hr⟩ := hzO
      have hy_eq : y = f^[n - j.1] z := by
        change y = f^[n - j.1] (f^[j.1] y)
        rw [← iterate_add_apply, Nat.sub_add_cancel j.2.le]
        exact hper.symm
      rw [hy_eq, ← hr, O.iterate_map] at hyO
      exact hyO ⟨O.perm^[n - j.1] r, rfl⟩

/-- Fundamental Cycle Lemma: if `k₀` has a self-loop in the Markov graph of an orbit `O` of
minimal period `m ≥ 3` and there is a cycle `k₀ → v₁ → ⋯ → v_s → k₀` of length `L = s + 1`
with `1 ≤ s ≤ m - 2` and `v_1, …, v_s ≠ k₀`, then `f` has a point of minimal period `n` for
every `n ≥ L`. -/
theorem exists_minimalPeriod_ge_of_cycle {f : ℝ → ℝ} (hf : Continuous f)
    {m L : ℕ} (hm : 3 ≤ m) (hL2 : 2 ≤ L) (hLm : L ≤ m - 1)
    (O : SortedOrbit f m) (k₀ : Fin (m - 1)) (hloop : mEdge O.perm k₀ k₀)
    (v : Fin L → Fin (m - 1)) (hv0 : v ⟨0, by omega⟩ = k₀)
    (hvne : ∀ t : Fin L, 0 < t.1 → v t ≠ k₀)
    (hvedge : ∀ t : Fin L, mEdge O.perm (v t) (v ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)) :
    ∀ n ≥ L, ∃ y, minimalPeriod f y = n := by
  intro n hnL
  set s := L - 1
  set a := n - s
  have ha_pos : 0 < a := by omega
  have han : a < n := by omega
  let w : Fin n → Fin (m - 1) := fun i =>
    if h : i.1 < a then k₀ else v ⟨i.1 - a + 1, by omega⟩
  have hw_head : ∀ i : Fin n, i.1 < a → w i = k₀ := fun i hi => by simp [w, hi]
  have hw_tail : ∀ i : Fin n, a ≤ i.1 → w i ≠ k₀ := by
    intro i hi
    have hnot : ¬ (i.1 < a) := by omega
    simp only [w, hnot, ↓reduceDIte]
    exact hvne ⟨i.1 - a + 1, by omega⟩ (by show 0 < i.1 - a + 1; omega)
  have hwalk : ∀ i : Fin n, mEdge O.perm (w i) (w ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    by_cases h1 : i.1 + 1 < a
    · have hi : i.1 < a := by omega
      have hmod : (i.1 + 1) % n = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hw_head i hi, hw_head ⟨(i.1 + 1) % n, _⟩ (by show (i.1 + 1) % n < a; omega)]
      exact hloop
    · by_cases h2 : i.1 + 1 = a
      · have hi : i.1 < a := by omega
        have hmod : (i.1 + 1) % n = a := by rw [h2]; exact Nat.mod_eq_of_lt han
        rw [hw_head i hi]
        have hnext : w ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ = v ⟨1, by omega⟩ := by
          have hnot : ¬ ((i.1 + 1) % n < a) := by omega
          simp only [w, hnot, ↓reduceDIte]
          exact congrArg v (Fin.ext (by show (i.1 + 1) % n - a + 1 = 1; omega))
        rw [hnext, ← hv0]
        have hstep := hvedge ⟨0, by omega⟩
        have h01 : (0 + 1) % L = 1 := Nat.mod_eq_of_lt (by omega)
        have hv1 : v ⟨(0 + 1) % L, Nat.mod_lt _ (by omega)⟩ = v ⟨1, by omega⟩ :=
          congrArg v (Fin.ext h01)
        exact hv1 ▸ hstep
      · by_cases h3 : i.1 + 1 < n
        · have hmod : (i.1 + 1) % n = i.1 + 1 := Nat.mod_eq_of_lt h3
          have hnot1 : ¬ (i.1 < a) := by omega
          have hnot2 : ¬ ((i.1 + 1) % n < a) := by omega
          have hw1 : w i = v ⟨i.1 - a + 1, by omega⟩ := by simp only [w, hnot1, ↓reduceDIte]
          have hw2 : w ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ = v ⟨i.1 + 1 - a + 1, by omega⟩ := by
            simp only [w, hnot2, ↓reduceDIte]
            exact congrArg v (Fin.ext (by show (i.1 + 1) % n - a + 1 = i.1 + 1 - a + 1; omega))
          rw [hw1, hw2]
          have hstep := hvedge ⟨i.1 - a + 1, by omega⟩
          have hmodL : (i.1 - a + 1 + 1) % L = i.1 + 1 - a + 1 := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hfin : v ⟨(i.1 - a + 1 + 1) % L, Nat.mod_lt _ (by omega)⟩ =
              v ⟨i.1 + 1 - a + 1, by omega⟩ := congrArg v (Fin.ext hmodL)
          exact hfin ▸ hstep
        · have hi_last : i.1 = n - 1 := by omega
          have hmod : (i.1 + 1) % n = 0 := by rw [hi_last, Nat.sub_add_cancel (by omega), Nat.mod_self]
          rw [hw_head ⟨(i.1 + 1) % n, _⟩ (by show (i.1 + 1) % n < a; omega)]
          have hnot1 : ¬ (i.1 < a) := by omega
          have hw1 : w i = v ⟨L - 1, by omega⟩ := by
            simp only [w, hnot1, ↓reduceDIte]
            exact congrArg v (Fin.ext (by show i.1 - a + 1 = L - 1; omega))
          rw [hw1]
          have hstep := hvedge ⟨L - 1, by omega⟩
          have hmodL : (L - 1 + 1) % L = 0 := by
            rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
          have hfin : v ⟨(L - 1 + 1) % L, Nat.mod_lt _ (by omega)⟩ = k₀ := by
            rw [← hv0]; exact congrArg v (Fin.ext hmodL)
          exact hfin ▸ hstep
  have haper : ∀ d, 0 < d → d < n → d ∣ n →
      ∃ j : Fin n, w j ≠ w ⟨(j.1 + d) % n, Nat.mod_lt _ (by omega)⟩ :=
    fun _ hd0 hdn hdvd => aperiodic_repeat_tail ha_pos han w k₀ hw_head hw_tail hd0 hdn hdvd
  obtain ⟨y, hper, htrack, hmp | hyO⟩ :=
    minimalPeriod_eq_or_mem_orbit_of_walk hf (by omega : 0 < n) O w hwalk haper
  · exact ⟨y, hmp⟩
  · obtain ⟨r, hr⟩ := hyO
    have hmy : minimalPeriod f y = m := hr ▸ O.minimalPeriod_pts r
    have hmdvd : m ∣ n := hmy ▸ hper.minimalPeriod_dvd
    have hmle : m ≤ n := Nat.le_of_dvd (by omega) hmdvd
    rcases eq_or_lt_of_le hmle with rfl | hmlt
    · exact ⟨y, hmy⟩
    · exfalso
      have ha3 : 3 ≤ a := by omega
      have hmem2 : ∀ t < 3, O.perm^[t] r = ⟨k₀.1, by omega⟩ ∨ O.perm^[t] r = ⟨k₀.1 + 1, by omega⟩ := by
        intro t ht
        have htr := htrack t (by omega)
        have hwt : w ⟨t, by omega⟩ = k₀ := hw_head ⟨t, by omega⟩ (by show t < a; omega)
        have hwt_val : (w ⟨t, by omega⟩).1 = k₀.1 := congrArg Fin.val hwt
        rw [← hr, O.iterate_map] at htr
        have hle1 : k₀.1 ≤ (O.perm^[t] r).1 := by
          have := O.strictMono.le_iff_le.mp htr.1
          change (w ⟨t, by omega⟩).1 ≤ (O.perm^[t] r).1 at this
          omega
        have hle2 : (O.perm^[t] r).1 ≤ k₀.1 + 1 := by
          have := O.strictMono.le_iff_le.mp htr.2
          change (O.perm^[t] r).1 ≤ (w ⟨t, by omega⟩).1 + 1 at this
          omega
        rcases (show (O.perm^[t] r).1 = k₀.1 ∨ (O.perm^[t] r).1 = k₀.1 + 1 by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hmem2 0 (by omega) with h0 | h0 <;>
        rcases hmem2 1 (by omega) with h1 | h1 <;>
        rcases hmem2 2 (by omega) with h2 | h2
      · exact O.perm_iterate_ne_self (t := 1) (by omega) (by omega) r (h1.trans h0.symm)
      · exact O.perm_iterate_ne_self (t := 1) (by omega) (by omega) r (h1.trans h0.symm)
      · exact O.perm_iterate_ne_self (t := 2) (by omega) (by omega) r (h2.trans h0.symm)
      · have h12 : O.perm^[1] r = O.perm^[2] r := h1.trans h2.symm
        have : O.perm r = O.perm (O.perm r) := by simpa [iterate_succ_apply] using h12
        exact O.perm_ne_self (by omega) r (O.perm.injective this).symm
      · have h12 : O.perm^[1] r = O.perm^[2] r := h1.trans h2.symm
        have : O.perm r = O.perm (O.perm r) := by simpa [iterate_succ_apply] using h12
        exact O.perm_ne_self (by omega) r (O.perm.injective this).symm
      · exact O.perm_iterate_ne_self (t := 2) (by omega) (by omega) r (h2.trans h0.symm)
      · exact O.perm_iterate_ne_self (t := 1) (by omega) (by omega) r (h1.trans h0.symm)
      · exact O.perm_iterate_ne_self (t := 1) (by omega) (by omega) r (h1.trans h0.symm)

/-- Existence of a self-looping elementary interval `k₀` for any periodic orbit of period `m ≥ 2`,
satisfying `(σ k₀).1 ≥ k₀.1 + 1` and `(σ (k₀ + 1)).1 ≤ k₀.1`. -/
theorem exists_self_loop {f : ℝ → ℝ} {m : ℕ} (hm : 2 ≤ m) (O : SortedOrbit f m) :
    ∃ k₀ : Fin (m - 1),
      k₀.1 + 1 ≤ (O.perm ⟨k₀.1, by omega⟩).1 ∧
      (O.perm ⟨k₀.1 + 1, by omega⟩).1 ≤ k₀.1 ∧
      mEdge O.perm k₀ k₀ := by
  classical
  let A : Finset (Fin m) := Finset.univ.filter (fun i => i.1 < (O.perm i).1)
  have h0A : (⟨0, by omega⟩ : Fin m) ∈ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    have hne : (O.perm ⟨0, by omega⟩).1 ≠ 0 := by
      have := Fin.val_ne_of_ne (O.perm_ne_self hm ⟨0, by omega⟩)
      simpa using this
    show (0 : ℕ) < (O.perm ⟨0, by omega⟩).1
    omega
  obtain ⟨p, hpA, hp_max⟩ := A.exists_max_image (fun i => i.1) ⟨_, h0A⟩
  have hp_lt : p.1 < (O.perm p).1 := (Finset.mem_filter.mp hpA).2
  have hp_lt_m1 : p.1 < m - 1 := by omega
  let k₀ : Fin (m - 1) := ⟨p.1, hp_lt_m1⟩
  have hp1_notA : (⟨p.1 + 1, by omega⟩ : Fin m) ∉ A := by
    intro hmem
    have hle := hp_max _ hmem
    dsimp at hle
    omega
  have hp1_le : (O.perm ⟨p.1 + 1, by omega⟩).1 ≤ p.1 := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp1_notA
    have hne := Fin.val_ne_of_ne (O.perm_ne_self hm ⟨p.1 + 1, by omega⟩)
    dsimp at hp1_notA hne
    omega
  have hpk : (O.perm ⟨p.1, by omega⟩).1 = (O.perm p).1 := rfl
  refine ⟨k₀, by show p.1 + 1 ≤ (O.perm ⟨p.1, by omega⟩).1; omega, hp1_le, ?_⟩
  constructor
  · exact le_trans (min_le_right _ _) hp1_le
  · exact le_trans (by show p.1 + 1 ≤ (O.perm ⟨p.1, by omega⟩).1; omega) (le_max_left _ _)

/-- Discrete IVT for a permutation `σ` on a contiguous range `[lo, hi]`. -/
private lemma exists_mEdge_between {m : ℕ} (σ : Equiv.Perm (Fin m))
    {lo hi : ℕ} (hhi : hi < m) {u v : ℕ}
    (hu_lo : lo ≤ u) (hu_hi : u ≤ hi) (hv_lo : lo ≤ v) (hv_hi : v ≤ hi)
    {j : Fin (m - 1)}
    (hσu : (σ ⟨u, by omega⟩).1 ≤ j.1) (hσv : j.1 + 1 ≤ (σ ⟨v, by omega⟩).1) :
    ∃ i : Fin (m - 1), lo ≤ i.1 ∧ i.1 < hi ∧ mEdge σ i j := by
  classical
  rcases lt_trichotomy u v with huv | rfl | hvu
  · let S := (Finset.Icc u v).filter (fun r => ∃ hr : r < m, (σ ⟨r, hr⟩).1 ≤ j.1)
    have huS : u ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_rfl, huv.le⟩, ⟨by omega, hσu⟩⟩
    obtain ⟨r, hrS, hr_max⟩ := S.exists_max_image id ⟨u, huS⟩
    have hr_mem := Finset.mem_filter.mp hrS
    have hr_Icc := Finset.mem_Icc.mp hr_mem.1
    obtain ⟨hr_lt, hσr⟩ := hr_mem.2
    have hrv : r < v := by
      rcases eq_or_lt_of_le hr_Icc.2 with rfl | hlt
      · omega
      · exact hlt
    have hr1_notS : r + 1 ∉ S := by
      intro hmem
      have hle := hr_max (r + 1) hmem
      simp at hle
    have hσr1 : j.1 + 1 ≤ (σ ⟨r + 1, by omega⟩).1 := by
      by_contra hlt
      apply hr1_notS
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    refine ⟨⟨r, by omega⟩, by show lo ≤ r; omega, by show r < hi; omega, ?_, ?_⟩
    · exact le_trans (min_le_left _ _) hσr
    · exact le_trans hσr1 (le_max_right _ _)
  · omega
  · let S := (Finset.Icc v u).filter (fun r => ∃ hr : r < m, j.1 + 1 ≤ (σ ⟨r, hr⟩).1)
    have hvS : v ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_rfl, hvu.le⟩, ⟨by omega, hσv⟩⟩
    obtain ⟨r, hrS, hr_max⟩ := S.exists_max_image id ⟨v, hvS⟩
    have hr_mem := Finset.mem_filter.mp hrS
    have hr_Icc := Finset.mem_Icc.mp hr_mem.1
    obtain ⟨hr_lt, hσr⟩ := hr_mem.2
    have hru : r < u := by
      rcases eq_or_lt_of_le hr_Icc.2 with rfl | hlt
      · omega
      · exact hlt
    have hr1_notS : r + 1 ∉ S := by
      intro hmem
      have hle := hr_max (r + 1) hmem
      simp at hle
    have hσr1 : (σ ⟨r + 1, by omega⟩).1 ≤ j.1 := by
      by_contra hgt
      apply hr1_notS
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    refine ⟨⟨r, by omega⟩, by show lo ≤ r; omega, by show r < hi; omega, ?_, ?_⟩
    · exact le_trans (min_le_right _ _) hσr1
    · exact le_trans hσr (le_max_left _ _)

/-- Directed reachability in `t` steps in the Markov graph. -/
private def mReach {m : ℕ} (σ : Equiv.Perm (Fin m)) (k₀ : Fin (m - 1)) :
    ℕ → Fin (m - 1) → Prop
  | 0, j => j = k₀
  | t + 1, j => mReach σ k₀ t j ∨ ∃ i, mReach σ k₀ t i ∧ mEdge σ i j

/-- Claim 1: Every elementary interval is reachable from the self-loop `k₀` in the Markov graph
of a single periodic orbit `O`. -/
private lemma all_reachable_from_self_loop {f : ℝ → ℝ} {m : ℕ} (hm : 2 ≤ m)
    (O : SortedOrbit f m) (k₀ : Fin (m - 1)) (hloop : mEdge O.perm k₀ k₀) :
    ∀ j : Fin (m - 1), ∃ t, mReach O.perm k₀ t j := by
  classical
  have hblock : ∀ t : ℕ, ∃ lo hi : ℕ,
      lo ≤ k₀.1 ∧ k₀.1 < hi ∧ hi ≤ m - 1 ∧
      ∀ j : Fin (m - 1), mReach O.perm k₀ t j ↔ lo ≤ j.1 ∧ j.1 < hi := by
    intro t
    induction t with
    | zero =>
        refine ⟨k₀.1, k₀.1 + 1, le_rfl, by omega, by omega, fun j => ?_⟩
        constructor
        · rintro rfl; omega
        · intro h; exact Fin.ext (by omega)
    | succ t ih =>
        obtain ⟨lo, hi, hlo_k, hk_hi, hhi_m, hiff⟩ := ih
        let P : Finset (Fin m) := Finset.univ.filter (fun r => lo ≤ r.1 ∧ r.1 ≤ hi)
        have hP_ne : P.Nonempty := ⟨⟨k₀.1, by omega⟩, by
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩
        obtain ⟨umin, huminP, humin⟩ := P.exists_min_image (fun r => (O.perm r).1) hP_ne
        obtain ⟨umax, humaxP, humax⟩ := P.exists_max_image (fun r => (O.perm r).1) hP_ne
        set lo' := (O.perm umin).1
        set hi' := (O.perm umax).1
        have humin_rng := (Finset.mem_filter.mp huminP).2
        have humax_rng := (Finset.mem_filter.mp humaxP).2
        have hk0_in : (⟨k₀.1, by omega⟩ : Fin m) ∈ P := by
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hk1_in : (⟨k₀.1 + 1, by omega⟩ : Fin m) ∈ P := by
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hlo'_le_k : lo' ≤ k₀.1 := by
          have h1 : lo' ≤ (O.perm ⟨k₀.1, by omega⟩).1 := humin _ hk0_in
          have h2 : lo' ≤ (O.perm ⟨k₀.1 + 1, by omega⟩).1 := humin _ hk1_in
          exact le_trans (le_min h1 h2) hloop.1
        have hk_lt_hi' : k₀.1 < hi' := by
          have h1 : (O.perm ⟨k₀.1, by omega⟩).1 ≤ hi' := humax _ hk0_in
          have h2 : (O.perm ⟨k₀.1 + 1, by omega⟩).1 ≤ hi' := humax _ hk1_in
          have : k₀.1 + 1 ≤ hi' := le_trans hloop.2 (max_le h1 h2)
          omega
        refine ⟨min lo lo', max hi hi', min_le_of_left_le hlo_k,
          lt_of_lt_of_le hk_hi (le_max_left _ _), max_le hhi_m (by omega), fun j => ?_⟩
        constructor
        · rintro (hr | ⟨i, hi_r, he⟩)
          · have hij := (hiff j).mp hr
            exact ⟨le_trans (min_le_left _ _) hij.1, lt_of_lt_of_le hij.2 (le_max_left _ _)⟩
          · have hii := (hiff i).mp hi_r
            have hi0 : (⟨i.1, by omega⟩ : Fin m) ∈ P := by
              simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            have hi1 : (⟨i.1 + 1, by omega⟩ : Fin m) ∈ P := by
              simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            have h1 : lo' ≤ j.1 := le_trans (le_min (humin _ hi0) (humin _ hi1)) he.1
            have h2 : j.1 + 1 ≤ hi' := le_trans he.2 (max_le (humax _ hi0) (humax _ hi1))
            exact ⟨le_trans (min_le_right _ _) h1, lt_of_lt_of_le (by omega) (le_max_right _ _)⟩
        · rintro ⟨hj_lo, hj_hi⟩
          by_cases hcur : lo ≤ j.1 ∧ j.1 < hi
          · exact Or.inl ((hiff j).mpr hcur)
          · right
            have hj_new : lo' ≤ j.1 ∧ j.1 < hi' := by
              rcases le_or_gt lo j.1 with h1 | h1
              · have h2 : hi ≤ j.1 := by omega
                have h3 : j.1 < hi' := by omega
                exact ⟨by omega, h3⟩
              · have h2 : lo' ≤ j.1 := by omega
                exact ⟨h2, by omega⟩
            have hσu : (O.perm ⟨umin.1, by omega⟩).1 ≤ j.1 := hj_new.1
            have hσv : j.1 + 1 ≤ (O.perm ⟨umax.1, by omega⟩).1 := by
              change j.1 + 1 ≤ hi'; omega
            obtain ⟨i, hi_lo, hi_hi, he⟩ := exists_mEdge_between O.perm (by omega : hi < m)
              humin_rng.1 humin_rng.2 humax_rng.1 humax_rng.2 hσu hσv
            exact ⟨i, (hiff i).mpr ⟨hi_lo, hi_hi⟩, he⟩
  let R : ℕ → Finset (Fin (m - 1)) := fun t => Finset.univ.filter (mReach O.perm k₀ t)
  have hR_mono : ∀ t, R t ⊆ R (t + 1) := by
    intro t j hj
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact Or.inl hj
  have hex_stab : ∃ t < m, R (t + 1) = R t := by
    by_contra hno
    push Not at hno
    have hstrict : ∀ t ≤ m, t + 1 ≤ (R t).card := by
      intro t ht
      induction t with
      | zero =>
          have hk0 : k₀ ∈ R 0 := by
            simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
            rfl
          exact Finset.one_le_card.mpr ⟨k₀, hk0⟩
      | succ t ih =>
          have hsub := hR_mono t
          have hne := hno t (by omega)
          have hlt : (R t).card < (R (t + 1)).card :=
            Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hne heq.symm⟩)
          have := ih (by omega)
          omega
    have hbig := hstrict m le_rfl
    have hle : (R m).card ≤ m - 1 := by
      calc (R m).card ≤ (Finset.univ : Finset (Fin (m - 1))).card := Finset.card_le_univ _
        _ = m - 1 := Fintype.card_fin _
    omega
  obtain ⟨t, _, hstab⟩ := hex_stab
  obtain ⟨lo, hi, hlo_k, hk_hi, hhi_m, hiff⟩ := hblock t
  have hinv : ∀ r : Fin m, (lo ≤ r.1 ∧ r.1 ≤ hi) → lo ≤ (O.perm r).1 ∧ (O.perm r).1 ≤ hi := by
    intro r hr
    have hex_i : ∃ i : Fin (m - 1), (lo ≤ i.1 ∧ i.1 < hi) ∧ (r.1 = i.1 ∨ r.1 = i.1 + 1) := by
      by_cases hlt : r.1 < hi
      · exact ⟨⟨r.1, by omega⟩, ⟨hr.1, hlt⟩, Or.inl rfl⟩
      · exact ⟨⟨r.1 - 1, by omega⟩, ⟨by show lo ≤ r.1 - 1; omega, by show r.1 - 1 < hi; omega⟩,
          Or.inr (by show r.1 = r.1 - 1 + 1; omega)⟩
    obtain ⟨i, hii, hrend⟩ := hex_i
    have hi_reach : mReach O.perm k₀ t i := (hiff i).mpr hii
    have hne : (O.perm ⟨i.1, by omega⟩).1 ≠ (O.perm ⟨i.1 + 1, by omega⟩).1 := fun h => by
      have := O.perm.injective (Fin.ext h)
      simp at this
    have hcov_in : ∀ j : Fin (m - 1), mEdge O.perm i j → lo ≤ j.1 ∧ j.1 < hi := by
      intro j he
      have hj1 : j ∈ R (t + 1) := by
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr ⟨i, hi_reach, he⟩
      rw [hstab] at hj1
      exact (hiff j).mp (Finset.mem_filter.mp hj1).2
    set a := min (O.perm ⟨i.1, by omega⟩).1 (O.perm ⟨i.1 + 1, by omega⟩).1
    set b := max (O.perm ⟨i.1, by omega⟩).1 (O.perm ⟨i.1 + 1, by omega⟩).1
    have hab : a < b := by omega
    have ha_in : lo ≤ a ∧ a < hi :=
      hcov_in ⟨a, by omega⟩ ⟨le_rfl, by show a + 1 ≤ b; omega⟩
    have hb_in : lo ≤ b - 1 ∧ b - 1 < hi :=
      hcov_in ⟨b - 1, by omega⟩ ⟨by show a ≤ b - 1; omega, by show b - 1 + 1 ≤ b; omega⟩
    have hr_ab : (O.perm r).1 = a ∨ (O.perm r).1 = b := by
      rcases hrend with h | h
      · have hreq : r = ⟨i.1, by omega⟩ := Fin.ext h
        rw [hreq]; omega
      · have hreq : r = ⟨i.1 + 1, by omega⟩ := Fin.ext h
        rw [hreq]; omega
    omega
  have hall := O.invariant_eq_univ (A := {r : Fin m | lo ≤ r.1 ∧ r.1 ≤ hi})
    ⟨⟨k₀.1, by omega⟩, by show lo ≤ k₀.1 ∧ k₀.1 ≤ hi; omega⟩ hinv
  have hlo0 : lo = 0 := by have := hall ⟨0, by omega⟩; exact Nat.eq_zero_of_le_zero this.1
  have hhi_eq : hi = m - 1 := by
    have := hall ⟨m - 1, by omega⟩
    change lo ≤ m - 1 ∧ m - 1 ≤ hi at this
    omega
  intro j
  exact ⟨t, (hiff j).mpr ⟨by omega, by omega⟩⟩

/-- Claim 2: When `m ≥ 3` is odd, there is a vertex `v ≠ k₀` with a Markov edge `v → k₀`. -/
private lemma exists_nonloop_edge_to_loop {f : ℝ → ℝ} {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    (O : SortedOrbit f m) (k₀ : Fin (m - 1))
    (hk_right : k₀.1 + 1 ≤ (O.perm ⟨k₀.1, by omega⟩).1)
    (hk_left : (O.perm ⟨k₀.1 + 1, by omega⟩).1 ≤ k₀.1) :
    ∃ v : Fin (m - 1), v ≠ k₀ ∧ mEdge O.perm v k₀ := by
  classical
  let L : Finset (Fin m) := Finset.univ.filter (fun r => r.1 ≤ k₀.1)
  let R : Finset (Fin m) := Finset.univ.filter (fun r => k₀.1 + 1 ≤ r.1)
  have hnot_swap : ¬ ((∀ r ∈ L, O.perm r ∈ R) ∧ (∀ r ∈ R, O.perm r ∈ L)) := by
    rintro ⟨hLR, hRL⟩
    have hcard_le1 : L.card ≤ R.card := by
      have : L.image O.perm ⊆ R := by
        intro y hy
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
        exact hLR r hr
      calc L.card = (L.image O.perm).card := (Finset.card_image_of_injective _ O.perm.injective).symm
        _ ≤ R.card := Finset.card_le_card this
    have hcard_le2 : R.card ≤ L.card := by
      have : R.image O.perm ⊆ L := by
        intro y hy
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
        exact hRL r hr
      calc R.card = (R.image O.perm).card := (Finset.card_image_of_injective _ O.perm.injective).symm
        _ ≤ L.card := Finset.card_le_card this
    have hdisj : Disjoint L R := by
      rw [Finset.disjoint_left]
      intro r hrL hrR
      simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hrL hrR
      omega
    have hunion : L ∪ R = Finset.univ := by
      ext r
      simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    have hsum : L.card + R.card = m := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    rcases hodd with ⟨q, hq⟩
    omega
  by_cases hL : ∃ r ∈ L, O.perm r ∉ R
  · obtain ⟨r, hrL, hr_notR⟩ := hL
    have hr_le : r.1 ≤ k₀.1 := (Finset.mem_filter.mp hrL).2
    have hσr_le : (O.perm r).1 ≤ k₀.1 := by
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hr_notR; omega
    obtain ⟨v, _, hv_lt, he⟩ := exists_mEdge_between O.perm (by omega : k₀.1 < m)
      (Nat.zero_le r.1) hr_le (Nat.zero_le k₀.1) le_rfl hσr_le hk_right
    exact ⟨v, fun h => by rw [h] at hv_lt; exact lt_irrefl _ hv_lt, he⟩
  · push Not at hL
    have hR : ∃ r ∈ R, O.perm r ∉ L := by
      by_contra h
      push Not at h
      exact hnot_swap ⟨hL, h⟩
    obtain ⟨r, hrR, hr_notL⟩ := hR
    have hr_ge : k₀.1 + 1 ≤ r.1 := (Finset.mem_filter.mp hrR).2
    have hσr_ge : k₀.1 + 1 ≤ (O.perm r).1 := by
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hr_notL; omega
    obtain ⟨v, hv_ge, _, he⟩ := exists_mEdge_between O.perm (by omega : m - 1 < m)
      le_rfl (by omega : k₀.1 + 1 ≤ m - 1) hr_ge (by omega : r.1 ≤ m - 1) hk_left hσr_ge
    exact ⟨v, fun h => by rw [h] at hv_ge; omega, he⟩

/-- Extract a directed path from `k₀` to `v` from `mReach σ k₀ t v`. -/
private lemma exists_path_of_mReach {m : ℕ} (σ : Equiv.Perm (Fin m)) (k₀ : Fin (m - 1)) :
    ∀ t v, mReach σ k₀ t v →
      ∃ (s : ℕ) (p : Fin (s + 1) → Fin (m - 1)),
        p ⟨0, by omega⟩ = k₀ ∧ p ⟨s, by omega⟩ = v ∧
        ∀ i (hi : i < s), mEdge σ (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩)
  | 0, v, hv => by
      have hvk : v = k₀ := hv
      exact ⟨0, fun _ => k₀, rfl, hvk.symm, fun _ hi => by omega⟩
  | t + 1, v, Or.inl h => exists_path_of_mReach σ k₀ t v h
  | t + 1, v, Or.inr ⟨u, hu, huv⟩ => by
      obtain ⟨s, p, hp0, hps, hpe⟩ := exists_path_of_mReach σ k₀ t u hu
      refine ⟨s + 1, fun i => if h : i.1 ≤ s then p ⟨i.1, by omega⟩ else v, ?_, ?_, ?_⟩
      · exact hp0
      · have hnot : ¬ (s + 1 ≤ s) := by omega
        simp [hnot]
      · intro i hi
        by_cases hlt : i < s
        · have h1 : i ≤ s := by omega
          have h2 : i + 1 ≤ s := by omega
          simp only [h1, h2, ↓reduceDIte]
          exact hpe i hlt
        · have hi_eq : i = s := by omega
          have h1 : i ≤ s := by omega
          have h2 : ¬ (i + 1 ≤ s) := by omega
          simp only [h1, h2, ↓reduceDIte]
          subst hi_eq
          rw [hps]
          exact huv

/-- A non-trivial cycle through `k₀` of length `L ≥ 2` in the Markov graph. -/
private def IsCycleAt {m : ℕ} (σ : Equiv.Perm (Fin m)) (k₀ : Fin (m - 1)) (L : ℕ) : Prop :=
  ∃ hL : 2 ≤ L, ∃ v : Fin L → Fin (m - 1),
    v ⟨0, by omega⟩ = k₀ ∧
    (∀ t : Fin L, 0 < t.1 → v t ≠ k₀) ∧
    (∀ t : Fin L, mEdge σ (v t) (v ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))

/-- Helper: given a cycle `v : Fin L → Fin (m - 1)` at `k₀` and indices `a < b` with
`mEdge σ (v a) (v b)` (splicing out `a + 1, …, b - 1`, leaving length `L - (b - a - 1)`),
there is a cycle at `k₀` of length `L - (b - a - 1)`. -/
private lemma isCycleAt_splice {m L : ℕ} {σ : Equiv.Perm (Fin m)} {k₀ : Fin (m - 1)}
    (hL2 : 2 ≤ L) (v : Fin L → Fin (m - 1)) (hv0 : v ⟨0, by omega⟩ = k₀)
    (hvne : ∀ t : Fin L, 0 < t.1 → v t ≠ k₀)
    (hvedge : ∀ t : Fin L, mEdge σ (v t) (v ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))
    {a b : Fin L} (hab : a.1 + 2 ≤ b.1) (he : mEdge σ (v a) (v b)) :
    IsCycleAt σ k₀ (L - (b.1 - a.1 - 1)) := by
  set d := b.1 - a.1 - 1
  set L' := L - d
  have hL'2 : 2 ≤ L' := by omega
  let w : Fin L' → Fin (m - 1) := fun r =>
    if r.1 ≤ a.1 then v ⟨r.1, by omega⟩ else v ⟨r.1 + d, by omega⟩
  refine ⟨hL'2, w, ?_, ?_, ?_⟩
  · simp [w, hv0]
  · intro r hr
    dsimp only [w]
    split_ifs with h
    · exact hvne ⟨r.1, by omega⟩ hr
    · exact hvne ⟨r.1 + d, by omega⟩ (by show 0 < r.1 + d; omega)
  · intro r
    by_cases h1 : r.1 < a.1
    · have hmod : (r.1 + 1) % L' = r.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hw1 : w r = v ⟨r.1, by omega⟩ := by simp only [w, show r.1 ≤ a.1 by omega, ↓reduceIte]
      have hw2 : w ⟨(r.1 + 1) % L', Nat.mod_lt _ (by omega)⟩ =
          v ⟨(r.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
        have hle2 : (r.1 + 1) % L' ≤ a.1 := by omega
        simp only [w, hle2, ↓reduceIte]
        exact congrArg v (Fin.ext (by simp only [hmod, Nat.mod_eq_of_lt (by omega : r.1 + 1 < L)]))
      rw [hw1, hw2]
      exact hvedge ⟨r.1, by omega⟩
    · by_cases h2 : r.1 = a.1
      · have hmod : (r.1 + 1) % L' = a.1 + 1 := by rw [h2]; exact Nat.mod_eq_of_lt (by omega)
        have hw1 : w r = v a := by
          simp only [w, show r.1 ≤ a.1 by omega, ↓reduceIte]
          exact congrArg v (Fin.ext h2)
        have hw2 : w ⟨(r.1 + 1) % L', Nat.mod_lt _ (by omega)⟩ = v b := by
          have hnot2 : ¬ ((r.1 + 1) % L' ≤ a.1) := by omega
          simp only [w, hnot2, ↓reduceIte]
          exact congrArg v (Fin.ext (by show (r.1 + 1) % L' + d = b.1; omega))
        rw [hw1, hw2]
        exact he
      · have hnot1 : ¬ (r.1 ≤ a.1) := by omega
        have hw1 : w r = v ⟨r.1 + d, by omega⟩ := by simp only [w, hnot1, ↓reduceIte]
        rw [hw1]
        by_cases hlast : r.1 + 1 < L'
        · have hmod : (r.1 + 1) % L' = r.1 + 1 := Nat.mod_eq_of_lt hlast
          have hnot2 : ¬ ((r.1 + 1) % L' ≤ a.1) := by omega
          have hw2 : w ⟨(r.1 + 1) % L', Nat.mod_lt _ (by omega)⟩ =
              v ⟨(r.1 + d + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
            simp only [w, hnot2, ↓reduceIte]
            exact congrArg v (Fin.ext (by
              show (r.1 + 1) % L' + d = (r.1 + d + 1) % L
              rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega))
          rw [hw2]
          exact hvedge ⟨r.1 + d, by omega⟩
        · have hmod : (r.1 + 1) % L' = 0 := by
            have : r.1 + 1 = L' := by omega
            rw [this, Nat.mod_self]
          have hle2 : (r.1 + 1) % L' ≤ a.1 := by omega
          have hw2 : w ⟨(r.1 + 1) % L', Nat.mod_lt _ (by omega)⟩ =
              v ⟨(r.1 + d + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
            simp only [w, hle2, ↓reduceIte]
            exact congrArg v (Fin.ext (by
              show (r.1 + 1) % L' = (r.1 + d + 1) % L
              have : r.1 + d + 1 = L := by omega
              rw [hmod, this, Nat.mod_self]))
          rw [hw2]
          exact hvedge ⟨r.1 + d, by omega⟩

/-- For a minimal odd orbit `O` (`m ≥ 3` odd, and `f` has no smaller odd period `≥ 3`),
there is a Hamiltonian cycle `v : Fin (m - 1) → Fin (m - 1)` starting at `k₀` with no forward
shortcuts and no early returns to `k₀`. -/
theorem exists_hamiltonian_no_shortcut {f : ℝ → ℝ} (hf : Continuous f)
    {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    (hmin : ∀ k, 3 ≤ k → Odd k → k < m → ¬ ∃ y, minimalPeriod f y = k)
    (O : SortedOrbit f m) (k₀ : Fin (m - 1))
    (hk_right : k₀.1 + 1 ≤ (O.perm ⟨k₀.1, by omega⟩).1)
    (hk_left : (O.perm ⟨k₀.1 + 1, by omega⟩).1 ≤ k₀.1)
    (hloop : mEdge O.perm k₀ k₀) :
    ∃ v : Fin (m - 1) → Fin (m - 1),
      Bijective v ∧
      v ⟨0, by omega⟩ = k₀ ∧
      (∀ t : Fin (m - 1), mEdge O.perm (v t) (v ⟨(t.1 + 1) % (m - 1), Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ a b : Fin (m - 1), a.1 + 2 ≤ b.1 → ¬ mEdge O.perm (v a) (v b)) ∧
      (∀ a : Fin (m - 1), 1 ≤ a.1 → a.1 < m - 2 → ¬ mEdge O.perm (v a) k₀) := by
  classical
  have hex_cyc : ∃ L, IsCycleAt O.perm k₀ L := by
    obtain ⟨u, hu_ne, huk⟩ := exists_nonloop_edge_to_loop hm hodd O k₀ hk_right hk_left
    obtain ⟨t, ht⟩ := all_reachable_from_self_loop (by omega) O k₀ hloop u
    obtain ⟨s, p, hp0, hps, hpe⟩ := exists_path_of_mReach O.perm k₀ t u ht
    let V := (Finset.range (s + 1)).filter (fun i => ∃ hi : i < s + 1, p ⟨i, hi⟩ = k₀)
    have h0V : 0 ∈ V := by
      simp only [V, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, ⟨by omega, hp0⟩⟩
    obtain ⟨i₀, hi₀V, hi₀_max⟩ := V.exists_max_image id ⟨0, h0V⟩
    obtain ⟨hi₀_lt, hpi₀⟩ := (Finset.mem_filter.mp hi₀V).2
    have hi₀_lt_s : i₀ < s := by
      rcases eq_or_lt_of_le (show i₀ ≤ s by omega) with rfl | hlt
      · exact absurd (hpi₀.symm.trans hps) hu_ne.symm
      · exact hlt
    set L := s - i₀ + 1
    refine ⟨L, by omega, fun r => p ⟨i₀ + r.1, by omega⟩, ?_, ?_, ?_⟩
    · simpa using hpi₀
    · intro r hr hEq
      have hmem : i₀ + r.1 ∈ V := by
        simp only [V, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, ⟨by omega, hEq⟩⟩
      have hle := hi₀_max _ hmem
      simp only [id_eq] at hle
      omega
    · intro r
      by_cases hlast : r.1 + 1 < L
      · have hmod : (r.1 + 1) % L = r.1 + 1 := Nat.mod_eq_of_lt hlast
        have := hpe (i₀ + r.1) (by omega)
        simpa [hmod, Nat.add_assoc] using this
      · have hr_eq : r.1 = s - i₀ := by omega
        have hmod : (r.1 + 1) % L = 0 := by
          have : r.1 + 1 = L := by omega
          rw [this, Nat.mod_self]
        have hidx : i₀ + r.1 = s := by omega
        have hp_end : p ⟨i₀ + r.1, by omega⟩ = u := by simpa [hidx] using hps
        have hp_start : p ⟨i₀ + (r.1 + 1) % L, by omega⟩ = k₀ := by simpa [hmod] using hpi₀
        dsimp
        rw [hp_end, hp_start]
        exact huk
  set L := Nat.find hex_cyc
  have hL_spec : IsCycleAt O.perm k₀ L := Nat.find_spec hex_cyc
  have hL_min : ∀ L' < L, ¬ IsCycleAt O.perm k₀ L' := fun L' h => Nat.find_min hex_cyc h
  obtain ⟨hL2, v, hv0, hvne, hvedge⟩ := hL_spec
  -- Helper: no repeated vertices `v a = v b` (`a < b`).
  have hno_dup : ∀ a b : Fin L, a.1 < b.1 → v a ≠ v b := by
    intro a b hlt hab
    by_cases ha0 : a.1 = 0
    · have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
      rw [ha_eq, hv0] at hab
      exact hvne b (by omega) hab.symm
    · by_cases hlast : b.1 + 1 < L
      · -- `v a = v b` gives edge `v a → v (b + 1)` with `a + 2 ≤ b + 1`!
        have he : mEdge O.perm (v a) (v ⟨b.1 + 1, hlast⟩) := by
          rw [hab]
          have hstep := hvedge b
          have hfin : v ⟨(b.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ = v ⟨b.1 + 1, hlast⟩ :=
            congrArg v (Fin.ext (Nat.mod_eq_of_lt hlast))
          exact hfin ▸ hstep
        exact hL_min (L - (b.1 + 1 - a.1 - 1)) (by omega)
          (isCycleAt_splice hL2 v hv0 hvne hvedge (a := a) (b := ⟨b.1 + 1, hlast⟩) (by show a.1 + 2 ≤ b.1 + 1; omega) he)
      · -- `b = L - 1`: `v a = v (L - 1) → k₀`, giving a shorter cycle of length `a + 1 < L`!
        have he : mEdge O.perm (v a) k₀ := by
          rw [hab]
          have hstep := hvedge b
          have hmod : (b.1 + 1) % L = 0 := by
            have : b.1 + 1 = L := by omega
            rw [this, Nat.mod_self]
          have hfin : v ⟨(b.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ = k₀ :=
            (congrArg v (Fin.ext hmod)).trans hv0
          exact hfin ▸ hstep
        apply hL_min (a.1 + 1) (by omega)
        refine ⟨by omega, fun r => v ⟨r.1, by omega⟩, hv0,
          fun r hr => hvne ⟨r.1, by omega⟩ hr, ?_⟩
        intro r
        by_cases hr_lt : r.1 + 1 < a.1 + 1
        · have hmod : (r.1 + 1) % (a.1 + 1) = r.1 + 1 := Nat.mod_eq_of_lt hr_lt
          have hstep : mEdge O.perm (v ⟨r.1, by omega⟩)
              (v ⟨(r.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) := hvedge ⟨r.1, by omega⟩
          have hfin : v ⟨(r.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ =
              v ⟨(r.1 + 1) % (a.1 + 1), by omega⟩ :=
            congrArg v (Fin.ext (by simp only [hmod, Nat.mod_eq_of_lt (by omega : r.1 + 1 < L)]))
          dsimp only; rw [← hfin]; exact hstep
        · have hr_eq : r.1 = a.1 := by omega
          have hmod : (r.1 + 1) % (a.1 + 1) = 0 := by
            have : r.1 + 1 = a.1 + 1 := by omega
            rw [this, Nat.mod_self]
          have hw1 : v ⟨r.1, by omega⟩ = v a := congrArg v (Fin.ext hr_eq)
          have hw2 : v ⟨(r.1 + 1) % (a.1 + 1), by omega⟩ = k₀ :=
            (congrArg v (Fin.ext hmod)).trans hv0
          dsimp; rw [hw1, hw2]; exact he
  have hv_inj : Injective v := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hno_dup a b hlt hab
    · exact hno_dup b a hlt hab.symm
  have hL_le : L ≤ m - 1 := by
    have := Fintype.card_le_of_injective v hv_inj
    simpa using this
  have hL_eq : L = m - 1 := by
    by_contra hne
    have hL_lt : L ≤ m - 2 := by omega
    have hgen := exists_minimalPeriod_ge_of_cycle hf hm hL2 hL_le O k₀ hloop v hv0 hvne hvedge
    rcases Nat.even_or_odd L with hLeven | hLodd
    · have hL1_odd : Odd (L + 1) := hLeven.add_one
      have hL1_lt : L + 1 < m := by
        rcases hodd with ⟨q, hq⟩; rcases hLeven with ⟨p, hp⟩; omega
      exact hmin (L + 1) (by omega) hL1_odd hL1_lt (hgen (L + 1) (by omega))
    · have hL3 : 3 ≤ L := by rcases hLodd with ⟨p, hp⟩; omega
      exact hmin L hL3 hLodd (by omega) (hgen L le_rfl)
  let v' : Fin (m - 1) → Fin (m - 1) := fun t => v ⟨t.1, by omega⟩
  have hv'_inj : Injective v' := fun a b hab =>
    Fin.ext (by have := congrArg Fin.val (hv_inj hab); simpa using this)
  have hv'_bij : Bijective v' := Finite.injective_iff_bijective.mp hv'_inj
  have hv'0 : v' ⟨0, by omega⟩ = k₀ := hv0
  have hv'ne : ∀ t : Fin (m - 1), 0 < t.1 → v' t ≠ k₀ := fun t ht => hvne ⟨t.1, by omega⟩ ht
  have hv'edge : ∀ t : Fin (m - 1),
      mEdge O.perm (v' t) (v' ⟨(t.1 + 1) % (m - 1), Nat.mod_lt _ (by omega)⟩) := by
    intro t
    have hstep := hvedge ⟨t.1, by omega⟩
    have hfin : v ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ =
        v' ⟨(t.1 + 1) % (m - 1), Nat.mod_lt _ (by omega)⟩ := congrArg v (Fin.ext (by simp [hL_eq]))
    rw [← hfin]; exact hstep
  refine ⟨v', hv'_bij, hv'0, hv'edge, ?_, ?_⟩
  · intro a b hab he
    have hcyc := isCycleAt_splice (L := m - 1) (by omega) v' hv'0 hv'ne hv'edge hab he
    exact hL_min ((m - 1) - (b.1 - a.1 - 1)) (by omega) hcyc
  · intro a ha1 ham2 he
    apply hL_min (a.1 + 1) (by omega)
    refine ⟨by omega, fun r => v' ⟨r.1, by omega⟩, hv'0,
      fun r hr => hv'ne ⟨r.1, by omega⟩ hr, ?_⟩
    intro r
    by_cases hlast : r.1 + 1 < a.1 + 1
    · have hmod : (r.1 + 1) % (a.1 + 1) = r.1 + 1 := Nat.mod_eq_of_lt hlast
      have hstep : mEdge O.perm (v' ⟨r.1, by omega⟩)
          (v' ⟨(r.1 + 1) % (m - 1), Nat.mod_lt _ (by omega)⟩) := hv'edge ⟨r.1, by omega⟩
      have hfin : v' ⟨(r.1 + 1) % (m - 1), Nat.mod_lt _ (by omega)⟩ =
          v' ⟨(r.1 + 1) % (a.1 + 1), by omega⟩ :=
        congrArg v' (Fin.ext (by simp only [hmod, Nat.mod_eq_of_lt (by omega : r.1 + 1 < m - 1)]))
      dsimp only; rw [← hfin]; exact hstep
    · have hr_eq : r.1 = a.1 := by omega
      have hmod : (r.1 + 1) % (a.1 + 1) = 0 := by
        have : r.1 + 1 = a.1 + 1 := by omega
        rw [this, Nat.mod_self]
      have hw1 : v' ⟨r.1, by omega⟩ = v' a := congrArg v' (Fin.ext hr_eq)
      have hw2 : v' ⟨(r.1 + 1) % (a.1 + 1), by omega⟩ = k₀ :=
        (congrArg v' (Fin.ext hmod)).trans hv'0
      dsimp; rw [hw1, hw2]; exact he

end OrbitMarkovGraph

end TruthMines.Core.Dynamics.Sharkovsky
