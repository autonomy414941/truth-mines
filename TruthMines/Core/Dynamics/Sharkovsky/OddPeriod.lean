/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Dynamics.PeriodicPts.Lemmas
import TruthMines.Core.Dynamics.Sharkovsky.OrbitGraph

/-!
# Odd Period Theorem and Li–Yorke Period-3 Theorem

This module proves the Odd Period Theorem (Sharkovsky 1964, Štefan 1977,
Burns–Hasselblatt 2011) and its celebrated special case, the Li–Yorke Period-3 Theorem
(Li–Yorke 1975):

* `exists_minimalPeriod_of_odd`: if a continuous map `f : ℝ → ℝ` has a point of odd
  minimal period `m ≥ 3`, then `f` has a fixed point (`1`), a point of every even minimal
  period `n ≥ 2`, and a point of every odd minimal period `n ≥ m`.
* `period_three_implies_all_periods` / `period_three_implies_all_periods_pnat`: if `f` has
  a point of minimal period `3`, then `f` has a point of minimal period `n` for every `n ≥ 1`.

## Proof Outline (Štefan 1977 / Burns–Hasselblatt 2011)

Take the minimal odd period `m = 2r + 1 ≥ 3` of `f`. By `exists_hamiltonian_no_shortcut`
from `OrbitGraph`, the Markov graph of the sorted `m`-orbit has a self-loop `k₀` and a
Hamiltonian cycle `v : Fin (2r) → Fin (2r)` starting at `k₀` with no forward shortcuts and
no early returns to `k₀`.

1. After possibly conjugating `f` by `x ↦ -x`, we orient `v` so `(v 1).1 + 1 = k₀.1`.
2. By strong induction (`stefan_induction`), the absence of shortcuts uniquely forces the
   entire Štefan spiral: `k₀.1 = r`, `(v (2k - 1)).1 = r - k`, `(v (2k)).1 = r + k`,
   `σ(r + k) = r - k`, `σ(r - k) = r + k + 1`, and finally `σ(0) = r`, `σ(1) = 2r`.
3. Thus the interval `[x₀, x₁]` (`v (2r - 1) = 0`) covers `[x_r, x_{2r}]`, giving shortcut
   edges `v (2r - 1) → v (2j)` for every `1 ≤ j < r` and producing simple cycles of all
   even lengths `2, 4, …, 2r - 2`. Together with `exists_minimalPeriod_ge_of_cycle` (giving
   all periods `≥ 2r`) and `exists_minimalPeriod_one_of_ge_two` (giving period `1`), this
   yields the Odd Period Theorem.
-/

set_option autoImplicit false

open Function Set

namespace TruthMines.Core.Dynamics.Sharkovsky

@[expose] public section

section StefanOrbit

/-- Step 0 of the Štefan orbit determination: from `k₀ = ⟨c, _⟩` with `(v 1).1 + 1 = c`,
no shortcuts out of `k₀` forces `σ(c) = c + 1` and `σ(c + 1) = c - 1`. -/
private lemma stefan_step0 {r c : ℕ} (hr : 1 ≤ r) (hc_lt : c < 2 * r)
    {σ : Equiv.Perm (Fin (2 * r + 1))}
    (hk_right : c + 1 ≤ (σ ⟨c, by omega⟩).1)
    (hk_left : (σ ⟨c + 1, by omega⟩).1 ≤ c)
    (v : Fin (2 * r) → Fin (2 * r)) (hv_bij : Bijective v)
    (hv0 : v ⟨0, by omega⟩ = ⟨c, hc_lt⟩)
    (hvedge : ∀ t : Fin (2 * r),
      mEdge σ (v t) (v ⟨(t.1 + 1) % (2 * r), Nat.mod_lt _ (by omega)⟩))
    (hnoshort : ∀ a b : Fin (2 * r), a.1 + 2 ≤ b.1 → ¬ mEdge σ (v a) (v b))
    (hv1_left : (v ⟨1, by omega⟩).1 + 1 = c) :
    (σ ⟨c, by omega⟩).1 = c + 1 ∧ (σ ⟨c + 1, by omega⟩).1 = c - 1 := by
  have hstep0_edges : ∀ j : Fin (2 * r), mEdge σ ⟨c, hc_lt⟩ j → j.1 = c ∨ j.1 = c - 1 := by
    intro j he
    obtain ⟨b, rfl⟩ := hv_bij.2 j
    by_cases hb : b.1 < 2
    · rcases (show b.1 = 0 ∨ b.1 = 1 by omega) with h0 | h1
      · left; have : b = ⟨0, by omega⟩ := Fin.ext h0; rw [this, hv0]
      · right; have : b = ⟨1, by omega⟩ := Fin.ext h1; rw [this]; omega
    · exfalso
      exact hnoshort ⟨0, by omega⟩ b (by show 0 + 2 ≤ b.1; omega) (by simpa [hv0] using he)
  have hσc : (σ ⟨c, by omega⟩).1 = c + 1 := by
    by_contra hne
    have hge : c + 2 ≤ (σ ⟨c, by omega⟩).1 := by omega
    have hσ_lt := (σ ⟨c, by omega⟩).2
    have he : mEdge σ ⟨c, hc_lt⟩ ⟨c + 1, by omega⟩ := by
      constructor
      · exact le_trans (min_le_right _ _) (by show (σ ⟨c + 1, by omega⟩).1 ≤ c + 1; omega)
      · exact le_trans (by show c + 1 + 1 ≤ (σ ⟨c, by omega⟩).1; omega) (le_max_left _ _)
    have hres := hstep0_edges ⟨c + 1, by omega⟩ he
    dsimp at hres
    omega
  have hσc1 : (σ ⟨c + 1, by omega⟩).1 = c - 1 := by
    have hv01 : mEdge σ ⟨c, hc_lt⟩ (v ⟨1, by omega⟩) := by
      have h := hvedge ⟨0, by omega⟩
      have hmod : (0 + 1) % (2 * r) = 1 := Nat.mod_eq_of_lt (by omega)
      simpa [hv0, hmod] using h
    have hle : (σ ⟨c + 1, by omega⟩).1 ≤ c - 1 := by
      have h1 := hv01.1
      have hmin : min (σ ⟨c, by omega⟩).1 (σ ⟨c + 1, by omega⟩).1 =
          (σ ⟨c + 1, by omega⟩).1 := by
        rw [min_eq_right]; omega
      rw [hmin] at h1
      omega
    by_contra hne
    have hlt : (σ ⟨c + 1, by omega⟩).1 ≤ c - 2 := by omega
    have he : mEdge σ ⟨c, hc_lt⟩ ⟨c - 2, by omega⟩ := by
      constructor
      · exact le_trans (min_le_right _ _) (by show (σ ⟨c + 1, by omega⟩).1 ≤ c - 2; omega)
      · exact le_trans (by show c - 2 + 1 ≤ (σ ⟨c, by omega⟩).1; omega) (le_max_left _ _)
    have hres := hstep0_edges ⟨c - 2, by omega⟩ he
    dsimp at hres
    omega
  exact ⟨hσc, hσc1⟩

/-- Odd half of the Štefan inductive step: given the spiral up to `k - 1`, deduce
`k ≤ c`, `(v (2k - 1)).1 = c - k`, and `σ(c + k) = c - k`. -/
private lemma stefan_step_odd {r c k : ℕ} (hr : 1 ≤ r) (hc_lt : c < 2 * r)
    (hk2 : 2 ≤ k) (hkr : k ≤ r)
    {σ : Equiv.Perm (Fin (2 * r + 1))}
    (v : Fin (2 * r) → Fin (2 * r)) (hv_bij : Bijective v)
    (hv0 : v ⟨0, by omega⟩ = ⟨c, hc_lt⟩)
    (hvedge : ∀ t : Fin (2 * r),
      mEdge σ (v t) (v ⟨(t.1 + 1) % (2 * r), Nat.mod_lt _ (by omega)⟩))
    (hnoshort : ∀ a b : Fin (2 * r), a.1 + 2 ≤ b.1 → ¬ mEdge σ (v a) (v b))
    (hnoearly : ∀ a : Fin (2 * r), 1 ≤ a.1 → a.1 < 2 * r - 1 → ¬ mEdge σ (v a) ⟨c, hc_lt⟩)
    (ih_odd : ∀ d, (hd1 : 1 ≤ d) → (hdk : d < k) →
      d ≤ c ∧ (v ⟨2 * d - 1, by omega⟩).1 = c - d ∧
        ∃ hcd : c + d < 2 * r + 1, (σ ⟨c + d, hcd⟩).1 = c - d)
    (ih_even : ∀ d, (hd1 : 1 ≤ d) → (hdk : d < k) →
      c + d < 2 * r ∧ (v ⟨2 * d, by omega⟩).1 = c + d ∧
        (σ ⟨c - d, by omega⟩).1 = c + d + 1) :
    k ≤ c ∧ (v ⟨2 * k - 1, by omega⟩).1 = c - k ∧
      ∃ hck : c + k < 2 * r + 1, (σ ⟨c + k, hck⟩).1 = c - k := by
  obtain ⟨hkm1_c, _, hckm1, hσ_prev⟩ := ih_odd (k - 1) (by omega) (by omega)
  obtain ⟨hck1_lt, hvk_prev, _⟩ := ih_even (k - 1) (by omega) (by omega)
  have hck_lt : c + k < 2 * r + 1 := by omega
  have hveq : v ⟨2 * k - 2, by omega⟩ = ⟨c + (k - 1), hck1_lt⟩ := by
    have hidx : (⟨2 * k - 2, by omega⟩ : Fin (2 * r)) = ⟨2 * (k - 1), by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx]; exact Fin.ext hvk_prev
  have hv_seen : ∀ t : Fin (2 * r), t.1 ≤ 2 * k - 2 →
      c - (k - 1) ≤ (v t).1 ∧ (v t).1 ≤ c + (k - 1) := by
    intro t ht
    by_cases ht0 : t.1 = 0
    · have : t = ⟨0, by omega⟩ := Fin.ext ht0; rw [this, hv0]; dsimp only; omega
    · rcases Nat.even_or_odd t.1 with ⟨q, hq⟩ | ⟨q, hq⟩
      · obtain ⟨_, hvq, _⟩ := ih_even q (by omega) (by omega)
        have ht_eq : t = ⟨2 * q, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [ht_eq, hvq]; omega
      · obtain ⟨_, hvq, _⟩ := ih_odd (q + 1) (by omega) (by omega)
        have ht_eq : t = ⟨2 * (q + 1) - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [ht_eq, hvq]; omega
  set s := (σ ⟨c + k, hck_lt⟩).1
  have h1 : (σ ⟨c + (k - 1), by omega⟩).1 = c - (k - 1) := hσ_prev
  have h2 : (σ ⟨c + (k - 1) + 1, by omega⟩).1 = s :=
    congrArg (fun x => (σ x).1) (Fin.ext (by show c + (k - 1) + 1 = c + k; omega))
  have hs_ne : s ≠ c - (k - 1) := by
    intro h
    have heq : σ ⟨c + k, hck_lt⟩ = σ ⟨c + (k - 1), hckm1⟩ := Fin.ext (by omega)
    have := Fin.val_eq_of_eq (σ.injective heq)
    dsimp only at this; omega
  have hs_le_c : s ≤ c := by
    by_contra hgt
    have hcov_k0 : mEdge σ (v ⟨2 * k - 2, by omega⟩) ⟨c, hc_lt⟩ := by
      rw [hveq]
      constructor
      · exact le_trans (min_le_left _ _) (by show (σ ⟨c + (k - 1), by omega⟩).1 ≤ c; omega)
      · exact le_trans (by show c + 1 ≤ (σ ⟨c + (k - 1) + 1, by omega⟩).1; omega) (le_max_right _ _)
    exact hnoearly ⟨2 * k - 2, by omega⟩ (by show 1 ≤ 2 * k - 2; omega)
      (by show 2 * k - 2 < 2 * r - 1; omega) hcov_k0
  have hstep := hvedge ⟨2 * k - 2, by omega⟩
  have hmod : (2 * k - 2 + 1) % (2 * r) = 2 * k - 1 := by
    have : 2 * k - 2 + 1 = 2 * k - 1 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  have hstep' : mEdge σ ⟨c + (k - 1), hck1_lt⟩ (v ⟨2 * k - 1, by omega⟩) := by
    simpa [hveq, hmod] using hstep
  have hs_lt : s < c - (k - 1) := by
    by_contra hge
    have hgt : c - (k - 1) < s := by omega
    have hlo : c - (k - 1) ≤ (v ⟨2 * k - 1, by omega⟩).1 := by
      have := hstep'.1; rw [h1, h2, min_eq_left hgt.le] at this; exact this
    have hhi : (v ⟨2 * k - 1, by omega⟩).1 < s := by
      have := hstep'.2; rw [h1, h2, max_eq_right hgt.le] at this; omega
    set j := (v ⟨2 * k - 1, by omega⟩).1
    set d := c - j
    obtain ⟨_, hvd, _⟩ := ih_odd d (by omega) (by omega)
    have hveq' : v ⟨2 * k - 1, by omega⟩ = v ⟨2 * d - 1, by omega⟩ :=
      Fin.ext (by rw [hvd]; omega)
    have := Fin.val_eq_of_eq (hv_bij.1 hveq')
    dsimp only at this; omega
  have hkc : k ≤ c := by omega
  have honly : ∀ j : Fin (2 * r), mEdge σ ⟨c + (k - 1), hck1_lt⟩ j →
      j = v ⟨2 * k - 1, by omega⟩ := by
    intro j hj
    have hj_lt : j.1 < c - (k - 1) := by
      have := hj.2; rw [h1, h2, max_eq_left hs_lt.le] at this; omega
    obtain ⟨b, rfl⟩ := hv_bij.2 j
    have hb_ge : 2 * k - 1 ≤ b.1 := by
      by_contra hlt
      have := hv_seen b (by omega)
      omega
    by_contra hne
    have hb_ge2 : (2 * k - 2) + 2 ≤ b.1 := by
      have : b.1 ≠ 2 * k - 1 := fun h => hne (by congr 1; exact Fin.ext h)
      omega
    exact hnoshort ⟨2 * k - 2, by omega⟩ b hb_ge2 (by rwa [hveq])
  have htop_edge : mEdge σ ⟨c + (k - 1), hck1_lt⟩ ⟨c - k, by omega⟩ := by
    constructor
    · rw [h1, h2, min_eq_right hs_lt.le]; show s ≤ c - k; omega
    · rw [h1, h2, max_eq_left hs_lt.le]; show c - k + 1 ≤ c - (k - 1); omega
  have hv_eq : v ⟨2 * k - 1, by omega⟩ = ⟨c - k, by omega⟩ :=
    (honly ⟨c - k, by omega⟩ htop_edge).symm
  have hs_eq : s = c - k := by
    by_contra hne
    have hbot_edge : mEdge σ ⟨c + (k - 1), hck1_lt⟩ ⟨s, by omega⟩ := by
      constructor
      · rw [h1, h2, min_eq_right hs_lt.le]
      · rw [h1, h2, max_eq_left hs_lt.le]; show s + 1 ≤ c - (k - 1); omega
    have := honly ⟨s, by omega⟩ hbot_edge
    rw [hv_eq] at this
    have := Fin.val_eq_of_eq this
    dsimp only at this; omega
  exact ⟨hkc, congrArg Fin.val hv_eq, hck_lt, hs_eq⟩

/-- Even half of the Štefan inductive step: given the spiral up to `(2k - 1)` for `k < r`,
deduce `c + k < 2r`, `(v (2k)).1 = c + k`, and `σ(c - k) = c + k + 1`. -/
private lemma stefan_step_even {r c k : ℕ} (hr : 1 ≤ r) (hc_lt : c < 2 * r)
    (hk1 : 1 ≤ k) (hkr_lt : k < r)
    {σ : Equiv.Perm (Fin (2 * r + 1))}
    (v : Fin (2 * r) → Fin (2 * r)) (hv_bij : Bijective v)
    (hv0 : v ⟨0, by omega⟩ = ⟨c, hc_lt⟩)
    (hvedge : ∀ t : Fin (2 * r),
      mEdge σ (v t) (v ⟨(t.1 + 1) % (2 * r), Nat.mod_lt _ (by omega)⟩))
    (hnoshort : ∀ a b : Fin (2 * r), a.1 + 2 ≤ b.1 → ¬ mEdge σ (v a) (v b))
    (hnoearly : ∀ a : Fin (2 * r), 1 ≤ a.1 → a.1 < 2 * r - 1 → ¬ mEdge σ (v a) ⟨c, hc_lt⟩)
    (hσc : (σ ⟨c, by omega⟩).1 = c + 1)
    (ih_odd : ∀ d, (hd1 : 1 ≤ d) → (hdk : d < k) →
      d ≤ c ∧ (v ⟨2 * d - 1, by omega⟩).1 = c - d ∧
        ∃ hcd : c + d < 2 * r + 1, (σ ⟨c + d, hcd⟩).1 = c - d)
    (ih_even : ∀ d, (hd1 : 1 ≤ d) → (hdk : d < k) →
      c + d < 2 * r ∧ (v ⟨2 * d, by omega⟩).1 = c + d ∧
        (σ ⟨c - d, by omega⟩).1 = c + d + 1)
    (hkc : k ≤ c) (hvk_odd : (v ⟨2 * k - 1, by omega⟩).1 = c - k) :
    c + k < 2 * r ∧ (v ⟨2 * k, by omega⟩).1 = c + k ∧
      (σ ⟨c - k, by omega⟩).1 = c + k + 1 := by
  have hveq : v ⟨2 * k - 1, by omega⟩ = ⟨c - k, by omega⟩ := Fin.ext hvk_odd
  have hσ_right : (σ ⟨c - k + 1, by omega⟩).1 = c + k := by
    by_cases hk1' : k = 1
    · subst hk1'
      have hidx : (⟨c - 1 + 1, by omega⟩ : Fin (2 * r + 1)) = ⟨c, by omega⟩ :=
        Fin.ext (by show c - 1 + 1 = c; omega)
      rw [hidx]; exact hσc
    · obtain ⟨_, _, hσm⟩ := ih_even (k - 1) (by omega) (by omega)
      have hidx : (⟨c - k + 1, by omega⟩ : Fin (2 * r + 1)) = ⟨c - (k - 1), by omega⟩ :=
        Fin.ext (by show c - k + 1 = c - (k - 1); omega)
      rw [hidx, hσm]; omega
  have hv_seen : ∀ t : Fin (2 * r), t.1 ≤ 2 * k - 1 →
      c - k ≤ (v t).1 ∧ (v t).1 ≤ c + k - 1 := by
    intro t ht
    by_cases ht0 : t.1 = 0
    · have : t = ⟨0, by omega⟩ := Fin.ext ht0; rw [this, hv0]; dsimp only; omega
    · by_cases htop : t.1 = 2 * k - 1
      · have : t = ⟨2 * k - 1, by omega⟩ := Fin.ext htop; rw [this, hvk_odd]; omega
      · rcases Nat.even_or_odd t.1 with ⟨q, hq⟩ | ⟨q, hq⟩
        · obtain ⟨_, hvq, _⟩ := ih_even q (by omega) (by omega)
          have ht_eq : t = ⟨2 * q, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [ht_eq, hvq]; omega
        · obtain ⟨_, hvq, _⟩ := ih_odd (q + 1) (by omega) (by omega)
          have ht_eq : t = ⟨2 * (q + 1) - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [ht_eq, hvq]; omega
  set s := (σ ⟨c - k, by omega⟩).1
  have hs_lt_m : s < 2 * r + 1 := (σ ⟨c - k, by omega⟩).2
  have hs_ne : s ≠ c + k := by
    intro h
    have heq : σ ⟨c - k, by omega⟩ = σ ⟨c - k + 1, by omega⟩ := Fin.ext (by omega)
    have := Fin.val_eq_of_eq (σ.injective heq)
    dsimp only at this; omega
  have hs_ge_c1 : c + 1 ≤ s := by
    by_contra hlt
    have hcov_k0 : mEdge σ (v ⟨2 * k - 1, by omega⟩) ⟨c, hc_lt⟩ := by
      rw [hveq]
      constructor
      · exact le_trans (min_le_left _ _) (by show s ≤ c; omega)
      · exact le_trans (by show c + 1 ≤ (σ ⟨c - k + 1, by omega⟩).1; omega) (le_max_right _ _)
    exact hnoearly ⟨2 * k - 1, by omega⟩ (by show 1 ≤ 2 * k - 1; omega)
      (by show 2 * k - 1 < 2 * r - 1; omega) hcov_k0
  have hstep := hvedge ⟨2 * k - 1, by omega⟩
  have hmod : (2 * k - 1 + 1) % (2 * r) = 2 * k := by
    have : 2 * k - 1 + 1 = 2 * k := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  have hstep' : mEdge σ ⟨c - k, by omega⟩ (v ⟨2 * k, by omega⟩) := by
    simpa [hveq, hmod] using hstep
  have hs_gt : c + k < s := by
    by_contra hle
    have hlt : s < c + k := by omega
    have hlo : s ≤ (v ⟨2 * k, by omega⟩).1 := by
      have := hstep'.1; rw [hσ_right, min_eq_left hlt.le] at this; exact this
    have hhi : (v ⟨2 * k, by omega⟩).1 + 1 ≤ c + k := by
      have := hstep'.2; rw [hσ_right, max_eq_right hlt.le] at this; exact this
    set j := (v ⟨2 * k, by omega⟩).1
    set d := j - c
    obtain ⟨_, hvd, _⟩ := ih_even d (by omega) (by omega)
    have hveq' : v ⟨2 * k, by omega⟩ = v ⟨2 * d, by omega⟩ :=
      Fin.ext (by rw [hvd]; omega)
    have := Fin.val_eq_of_eq (hv_bij.1 hveq')
    dsimp only at this; omega
  have hck_lt : c + k < 2 * r := by omega
  have honly : ∀ j : Fin (2 * r), mEdge σ ⟨c - k, by omega⟩ j →
      j = v ⟨2 * k, by omega⟩ := by
    intro j hj
    have hj_ge : c + k ≤ j.1 := by
      have := hj.1; rw [hσ_right, min_eq_right hs_gt.le] at this; exact this
    obtain ⟨b, rfl⟩ := hv_bij.2 j
    have hb_ge : 2 * k ≤ b.1 := by
      by_contra hlt
      have := hv_seen b (by omega)
      omega
    by_contra hne
    have hb_ge2 : (2 * k - 1) + 2 ≤ b.1 := by
      have : b.1 ≠ 2 * k := fun h => hne (by congr 1; exact Fin.ext h)
      omega
    exact hnoshort ⟨2 * k - 1, by omega⟩ b hb_ge2 (by rwa [hveq])
  have hbot_edge : mEdge σ ⟨c - k, by omega⟩ ⟨c + k, hck_lt⟩ := by
    constructor
    · rw [hσ_right, min_eq_right hs_gt.le]
    · rw [hσ_right, max_eq_left hs_gt.le]; show c + k + 1 ≤ s; omega
  have hv_eq : v ⟨2 * k, by omega⟩ = ⟨c + k, hck_lt⟩ :=
    (honly ⟨c + k, hck_lt⟩ hbot_edge).symm
  have hs_eq : s = c + k + 1 := by
    by_contra hne
    have htop_edge : mEdge σ ⟨c - k, by omega⟩ ⟨s - 1, by omega⟩ := by
      constructor
      · rw [hσ_right, min_eq_right hs_gt.le]; show c + k ≤ s - 1; omega
      · rw [hσ_right, max_eq_left hs_gt.le]; show s - 1 + 1 ≤ s; omega
    have := honly ⟨s - 1, by omega⟩ htop_edge
    rw [hv_eq] at this
    have := Fin.val_eq_of_eq this
    dsimp only at this; omega
  exact ⟨hck_lt, congrArg Fin.val hv_eq, hs_eq⟩

/-- Full Štefan orbit structure (oriented case): determines `c = r`, `(v (2r - 1)).1 = 0`,
`σ(0) = r`, `σ(1) = 2r`, and `(v (2j)).1 = r + j` for every `1 ≤ j < r`. -/
private lemma stefan_orbit_structure {r c : ℕ} (hr : 1 ≤ r) (hc_lt : c < 2 * r)
    {σ : Equiv.Perm (Fin (2 * r + 1))}
    (hk_right : c + 1 ≤ (σ ⟨c, by omega⟩).1)
    (hk_left : (σ ⟨c + 1, by omega⟩).1 ≤ c)
    (v : Fin (2 * r) → Fin (2 * r)) (hv_bij : Bijective v)
    (hv0 : v ⟨0, by omega⟩ = ⟨c, hc_lt⟩)
    (hvedge : ∀ t : Fin (2 * r),
      mEdge σ (v t) (v ⟨(t.1 + 1) % (2 * r), Nat.mod_lt _ (by omega)⟩))
    (hnoshort : ∀ a b : Fin (2 * r), a.1 + 2 ≤ b.1 → ¬ mEdge σ (v a) (v b))
    (hnoearly : ∀ a : Fin (2 * r), 1 ≤ a.1 → a.1 < 2 * r - 1 → ¬ mEdge σ (v a) ⟨c, hc_lt⟩)
    (hv1_left : (v ⟨1, by omega⟩).1 + 1 = c) :
    (v ⟨2 * r - 1, by omega⟩).1 = 0 ∧
    (σ ⟨0, by omega⟩).1 = r ∧
    (σ ⟨1, by omega⟩).1 = 2 * r ∧
    (∀ j : ℕ, (hj1 : 1 ≤ j) → (hjr : j < r) → (v ⟨2 * j, by omega⟩).1 = r + j) := by
  obtain ⟨hσc, hσc1⟩ := stefan_step0 hr hc_lt hk_right hk_left v hv_bij hv0 hvedge hnoshort hv1_left
  have hind : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hkr : k ≤ r) →
      (k ≤ c ∧ (v ⟨2 * k - 1, by omega⟩).1 = c - k ∧
        ∃ hck : c + k < 2 * r + 1, (σ ⟨c + k, hck⟩).1 = c - k) ∧
      (∀ hkr_lt : k < r, c + k < 2 * r ∧ (v ⟨2 * k, by omega⟩).1 = c + k ∧
        (σ ⟨c - k, by omega⟩).1 = c + k + 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk1 hkr
        have ih_odd : ∀ d, (hd1 : 1 ≤ d) → (hdk : d < k) →
            d ≤ c ∧ (v ⟨2 * d - 1, by omega⟩).1 = c - d ∧
              ∃ hcd : c + d < 2 * r + 1, (σ ⟨c + d, hcd⟩).1 = c - d :=
          fun d hd1 hdk => (ih d hdk hd1 (by omega)).1
        have ih_even : ∀ d, (hd1 : 1 ≤ d) → (hdk : d < k) →
            c + d < 2 * r ∧ (v ⟨2 * d, by omega⟩).1 = c + d ∧
              (σ ⟨c - d, by omega⟩).1 = c + d + 1 :=
          fun d hd1 hdk => (ih d hdk hd1 (by omega)).2 (by omega)
        have hpart1 : k ≤ c ∧ (v ⟨2 * k - 1, by omega⟩).1 = c - k ∧
            ∃ hck : c + k < 2 * r + 1, (σ ⟨c + k, hck⟩).1 = c - k := by
          by_cases hk_eq1 : k = 1
          · subst hk_eq1
            exact ⟨by omega, by simpa using (show (v ⟨1, by omega⟩).1 = c - 1 by omega),
              by omega, hσc1⟩
          · exact stefan_step_odd hr hc_lt (by omega) hkr v hv_bij hv0 hvedge hnoshort hnoearly
              ih_odd ih_even
        refine ⟨hpart1, fun hkr_lt => ?_⟩
        exact stefan_step_even hr hc_lt hk1 hkr_lt v hv_bij hv0 hvedge hnoshort hnoearly hσc
          ih_odd ih_even hpart1.1 hpart1.2.1
  obtain ⟨⟨hrc, hv_last, hcr_lt, _⟩, _⟩ := hind r hr le_rfl
  have hc_eq : c = r := by omega
  have hσ1 : (σ ⟨1, by omega⟩).1 = 2 * r := by
    by_cases hr1 : r = 1
    · subst hr1
      have hidx : (⟨1, by omega⟩ : Fin 3) = ⟨c, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx, hσc]; omega
    · obtain ⟨_, h2⟩ := hind (r - 1) (by omega) (by omega)
      obtain ⟨_, _, hσm⟩ := h2 (by omega)
      have hidx : (⟨1, by omega⟩ : Fin (2 * r + 1)) = ⟨c - (r - 1), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx, hσm]; omega
  have hσ0 : (σ ⟨0, by omega⟩).1 = r := by
    by_contra hne
    have hσ0_lt := (σ ⟨0, by omega⟩).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · set k := r - (σ ⟨0, by omega⟩).1
      obtain ⟨⟨_, _, hck_lt, hσp⟩, _⟩ := hind k (by omega) (by omega)
      have heq : σ ⟨c + k, hck_lt⟩ = σ ⟨0, by omega⟩ := Fin.ext (by omega)
      have := Fin.val_eq_of_eq (σ.injective heq)
      dsimp only at this; omega
    · set k := (σ ⟨0, by omega⟩).1 - r - 1
      by_cases hk0 : k = 0
      · have heq : σ ⟨c, by omega⟩ = σ ⟨0, by omega⟩ := Fin.ext (by rw [hσc]; omega)
        have := Fin.val_eq_of_eq (σ.injective heq)
        dsimp only at this; omega
      · obtain ⟨_, h2⟩ := hind k (by omega) (by omega)
        obtain ⟨_, _, hσm⟩ := h2 (by omega)
        have heq : σ ⟨c - k, by omega⟩ = σ ⟨0, by omega⟩ := Fin.ext (by omega)
        have := Fin.val_eq_of_eq (σ.injective heq)
        dsimp only at this; omega
  refine ⟨by omega, hσ0, hσ1, fun j hj1 hjr => ?_⟩
  obtain ⟨_, h2⟩ := hind j hj1 (by omega)
  obtain ⟨_, hv2j, _⟩ := h2 hjr
  omega

/-- Oriented Štefan orbit yields all small even periods `2, 4, …, 2r - 2`. -/
private lemma exists_small_even_periods_of_oriented_stefan {f : ℝ → ℝ} (hf : Continuous f)
    {r c : ℕ} (hr : 1 ≤ r) (hc_lt : c < 2 * r) (O : SortedOrbit f (2 * r + 1))
    (hk_right : c + 1 ≤ (O.perm ⟨c, by omega⟩).1)
    (hk_left : (O.perm ⟨c + 1, by omega⟩).1 ≤ c)
    (v : Fin (2 * r) → Fin (2 * r)) (hv_bij : Bijective v)
    (hv0 : v ⟨0, by omega⟩ = ⟨c, hc_lt⟩)
    (hvedge : ∀ t : Fin (2 * r),
      mEdge O.perm (v t) (v ⟨(t.1 + 1) % (2 * r), Nat.mod_lt _ (by omega)⟩))
    (hnoshort : ∀ a b : Fin (2 * r), a.1 + 2 ≤ b.1 → ¬ mEdge O.perm (v a) (v b))
    (hnoearly : ∀ a : Fin (2 * r), 1 ≤ a.1 → a.1 < 2 * r - 1 → ¬ mEdge O.perm (v a) ⟨c, hc_lt⟩)
    (hv1_left : (v ⟨1, by omega⟩).1 + 1 = c) :
    ∀ j : ℕ, 1 ≤ j → j < r → ∃ y, minimalPeriod f y = 2 * (r - j) := by
  obtain ⟨hv_last, hσ0, hσ1, hv_even⟩ :=
    stefan_orbit_structure hr hc_lt hk_right hk_left v hv_bij hv0 hvedge hnoshort hnoearly hv1_left
  intro j hj1 hjr
  set n := 2 * (r - j)
  have hn_pos : 0 < n := by omega
  let w : Fin n → Fin (2 * r) := fun t => v ⟨2 * j + t.1, by omega⟩
  have hw_inj : Injective w := by
    intro a b hab
    have := Fin.val_eq_of_eq (hv_bij.1 hab)
    dsimp only at this
    exact Fin.ext (by omega)
  have hwalk : ∀ t : Fin n, mEdge O.perm (w t) (w ⟨(t.1 + 1) % n, Nat.mod_lt _ hn_pos⟩) := by
    intro t
    by_cases hlast : t.1 + 1 < n
    · have hmod : (t.1 + 1) % n = t.1 + 1 := Nat.mod_eq_of_lt hlast
      have hstep := hvedge ⟨2 * j + t.1, by omega⟩
      have hmod2 : (2 * j + t.1 + 1) % (2 * r) = 2 * j + (t.1 + 1) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hfin : v ⟨(2 * j + t.1 + 1) % (2 * r), Nat.mod_lt _ (by omega)⟩ =
          w ⟨(t.1 + 1) % n, Nat.mod_lt _ hn_pos⟩ :=
        congrArg v (Fin.ext (by simp only [hmod, hmod2]))
      exact hfin ▸ hstep
    · have ht_eq : t.1 = n - 1 := by omega
      have hmod : (t.1 + 1) % n = 0 := by
        have : t.1 + 1 = n := by omega
        rw [this, Nat.mod_self]
      have hidx_last : (⟨2 * j + t.1, by omega⟩ : Fin (2 * r)) = ⟨2 * r - 1, by omega⟩ :=
        Fin.ext (by show 2 * j + t.1 = 2 * r - 1; omega)
      have hv_zero : w t = ⟨0, by omega⟩ := by
        dsimp [w]; rw [hidx_last]; exact Fin.ext hv_last
      have hv_start : (w ⟨(t.1 + 1) % n, Nat.mod_lt _ hn_pos⟩).1 = r + j := by
        have hidx0 : (⟨2 * j + (t.1 + 1) % n, by omega⟩ : Fin (2 * r)) = ⟨2 * j, by omega⟩ :=
          Fin.ext (by simp [hmod])
        dsimp [w]; rw [hidx0]; exact hv_even j hj1 hjr
      rw [hv_zero]
      constructor
      · have hmin : min (O.perm ⟨0, by omega⟩).1 (O.perm ⟨1, by omega⟩).1 = r := by
          rw [hσ0, hσ1, min_eq_left (by omega)]
        rw [hmin, hv_start]; omega
      · have hmax : max (O.perm ⟨0, by omega⟩).1 (O.perm ⟨1, by omega⟩).1 = 2 * r := by
          rw [hσ0, hσ1, max_eq_right (by omega)]
        rw [hmax, hv_start]; omega
  have haper : ∀ d, 0 < d → d < n → d ∣ n →
      ∃ t : Fin n, w t ≠ w ⟨(t.1 + d) % n, Nat.mod_lt _ hn_pos⟩ := by
    intro d hd0 hdn _
    refine ⟨⟨0, hn_pos⟩, fun heq => ?_⟩
    have := Fin.val_eq_of_eq (hw_inj heq)
    dsimp only at this
    have hmod : (0 + d) % n = d := by rw [zero_add]; exact Nat.mod_eq_of_lt hdn
    omega
  obtain ⟨y, hper, _, hmp | hyO⟩ := minimalPeriod_eq_or_mem_orbit_of_walk hf hn_pos O w hwalk haper
  · exact ⟨y, hmp⟩
  · exfalso
    obtain ⟨u, rfl⟩ := hyO
    have hdvd : 2 * r + 1 ∣ n := (O.minimalPeriod_pts u) ▸ hper.minimalPeriod_dvd
    have hle : 2 * r + 1 ≤ n := Nat.le_of_dvd hn_pos hdvd
    omega

/-- Reflection invariance of minimal periods under `g y = -f (-y)`. -/
private lemma minimalPeriod_conj_neg {f : ℝ → ℝ} (x : ℝ) :
    minimalPeriod (fun y => -f (-y)) (-x) = minimalPeriod f x := by
  have hiter : ∀ k y, (fun z => -f (-z))^[k] y = -(f^[k] (-y)) := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih => intro y; simp [iterate_succ_apply', ih]
  have hper_iff : ∀ k, IsPeriodicPt (fun y => -f (-y)) k (-x) ↔ IsPeriodicPt f k x := by
    intro k
    simp [IsPeriodicPt, IsFixedPt, hiter]
  exact minimalPeriod_eq_minimalPeriod_iff.mpr hper_iff

/-- **Odd Period Theorem** (Sharkovsky 1964, Štefan 1977, Burns–Hasselblatt 2011):
if `f : ℝ → ℝ` is continuous and has a periodic point of odd minimal period `m ≥ 3`, then:
1. `f` has a fixed point (`minimalPeriod f y = 1`),
2. for every even `n ≥ 2`, `f` has a point of minimal period `n`, and
3. for every odd `n ≥ m`, `f` has a point of minimal period `n`. -/
theorem exists_minimalPeriod_of_odd {f : ℝ → ℝ} (hf : Continuous f)
    {x : ℝ} {M : ℕ} (hM3 : 3 ≤ M) (hModd : Odd M) (hperM : minimalPeriod f x = M) :
    ∀ n : ℕ, (n = 1 ∨ (2 ≤ n ∧ Even n) ∨ (M ≤ n ∧ Odd n)) →
      ∃ y, minimalPeriod f y = n := by
  classical
  have hex_odd : ∃ k, 3 ≤ k ∧ Odd k ∧ ∃ z, minimalPeriod f z = k :=
    ⟨M, hM3, hModd, x, hperM⟩
  have hspec := Nat.find_spec hex_odd
  have hm_le_M : Nat.find hex_odd ≤ M := Nat.find_min' hex_odd ⟨hM3, hModd, x, hperM⟩
  have hmin_raw : ∀ k, 3 ≤ k → Odd k → k < Nat.find hex_odd → ¬ ∃ y, minimalPeriod f y = k := by
    intro k hk3 hkodd hlt hEx
    exact Nat.find_min hex_odd hlt ⟨hk3, hkodd, hEx⟩
  obtain ⟨hm3, ⟨r, hr_eq⟩, x₀, hper⟩ := hspec
  rw [hr_eq] at hm3 hm_le_M hmin_raw hper
  have hr1 : 1 ≤ r := by omega
  obtain ⟨O⟩ := SortedOrbit.exists (by omega : 0 < 2 * r + 1) hper
  obtain ⟨k₀, hk_right, hk_left, hloop⟩ := exists_self_loop (by omega : 2 ≤ 2 * r + 1) O
  obtain ⟨v, hv_bij, hv0, hvedge, hnoshort, hnoearly⟩ :=
    exists_hamiltonian_no_shortcut hf (by omega) ⟨r, rfl⟩ hmin_raw O k₀ hk_right hk_left hloop
  have hge_2r : ∀ n ≥ 2 * r, ∃ y, minimalPeriod f y = n := by
    have hvne : ∀ t : Fin (2 * r), 0 < t.1 → v t ≠ k₀ := by
      intro t ht heq
      have : t = ⟨0, by omega⟩ := hv_bij.1 (heq.trans hv0.symm)
      have := Fin.val_eq_of_eq this
      dsimp only at this; omega
    exact exists_minimalPeriod_ge_of_cycle hf (by omega) (by omega) (by omega)
      O k₀ hloop v hv0 hvne hvedge
  have hv1_adj : (v ⟨1, by omega⟩).1 + 1 = k₀.1 ∨ (v ⟨1, by omega⟩).1 = k₀.1 + 1 := by
    have hk0_lt : k₀.1 < 2 * r := k₀.2
    have hv1_lt : (v ⟨1, by omega⟩).1 < 2 * r := (v ⟨1, by omega⟩).2
    have hv1_ne : (v ⟨1, by omega⟩).1 ≠ k₀.1 := by
      intro h
      have : (⟨1, by omega⟩ : Fin (2 * r)) = ⟨0, by omega⟩ :=
        hv_bij.1 (Fin.ext (by rw [hv0]; exact h))
      simp at this
    have hv01 : mEdge O.perm k₀ (v ⟨1, by omega⟩) := by
      have h := hvedge ⟨0, by omega⟩
      have hmod : (0 + 1) % (2 * r) = 1 := Nat.mod_eq_of_lt (by omega)
      simpa [hv0, hmod] using h
    have hstep0 : ∀ j : Fin (2 * r), mEdge O.perm k₀ j → j = k₀ ∨ j = v ⟨1, by omega⟩ := by
      intro j he
      obtain ⟨b, rfl⟩ := hv_bij.2 j
      by_cases hb : b.1 < 2
      · rcases (show b.1 = 0 ∨ b.1 = 1 by omega) with h0 | h1
        · left; have : b = ⟨0, by omega⟩ := Fin.ext h0; rw [this, hv0]
        · right; have : b = ⟨1, by omega⟩ := Fin.ext h1; rw [this]
      · exfalso; exact hnoshort ⟨0, by omega⟩ b (by show 0 + 2 ≤ b.1; omega) (by simpa [hv0] using he)
    rcases lt_or_gt_of_ne hv1_ne with hlt | hgt
    · left
      by_contra hne
      have hmid : mEdge O.perm k₀ ⟨k₀.1 - 1, by omega⟩ :=
        ⟨le_trans hv01.1 (by show (v ⟨1, by omega⟩).1 ≤ k₀.1 - 1; omega),
         le_trans (by show k₀.1 - 1 + 1 ≤ k₀.1 + 1; omega) hloop.2⟩
      rcases hstep0 ⟨k₀.1 - 1, by omega⟩ hmid with h | h <;>
        (have := Fin.val_eq_of_eq h; dsimp only at this; omega)
    · right
      by_contra hne
      have hmid : mEdge O.perm k₀ ⟨k₀.1 + 1, by omega⟩ :=
        ⟨le_trans hloop.1 (by show k₀.1 ≤ k₀.1 + 1; omega),
         le_trans (by show k₀.1 + 1 + 1 ≤ (v ⟨1, by omega⟩).1 + 1; omega) hv01.2⟩
      rcases hstep0 ⟨k₀.1 + 1, by omega⟩ hmid with h | h <;>
        (have := Fin.val_eq_of_eq h; dsimp only at this; omega)
  have hnoearly' : ∀ a : Fin (2 * r), 1 ≤ a.1 → a.1 < 2 * r - 1 → ¬ mEdge O.perm (v a) k₀ :=
    fun a ha1 ha2 => hnoearly a ha1 (by omega)
  have hsmall_even : ∀ j : ℕ, 1 ≤ j → j < r → ∃ y, minimalPeriod f y = 2 * (r - j) := by
    rcases hv1_adj with hleft | hright
    · exact exists_small_even_periods_of_oriented_stefan hf hr1 k₀.2 O hk_right hk_left
        v hv_bij hv0 hvedge hnoshort hnoearly' hleft
    · let g : ℝ → ℝ := fun y => -f (-y)
      have hg : Continuous g := (hf.comp continuous_neg).neg
      let rev : Equiv.Perm (Fin (2 * r + 1)) :=
        { toFun := fun i => ⟨2 * r - i.1, by omega⟩
          invFun := fun i => ⟨2 * r - i.1, by omega⟩
          left_inv := fun i => Fin.ext (by show 2 * r - (2 * r - i.1) = i.1; omega)
          right_inv := fun i => Fin.ext (by show 2 * r - (2 * r - i.1) = i.1; omega) }
      have hrev_inv : ∀ u : Fin (2 * r + 1), rev (rev u) = u := rev.left_inv
      let revE : Equiv.Perm (Fin (2 * r)) :=
        { toFun := fun i => ⟨2 * r - 1 - i.1, by omega⟩
          invFun := fun i => ⟨2 * r - 1 - i.1, by omega⟩
          left_inv := fun i => Fin.ext (by show 2 * r - 1 - (2 * r - 1 - i.1) = i.1; omega)
          right_inv := fun i => Fin.ext (by show 2 * r - 1 - (2 * r - 1 - i.1) = i.1; omega) }
      let O' : SortedOrbit g (2 * r + 1) :=
        { pos := by omega
          pts := fun i => -O.pts (rev i)
          strictMono := fun a b hab => neg_lt_neg (O.strictMono (Fin.mk_lt_mk.mpr (by
            have : a.1 < b.1 := hab; omega)))
          perm := rev.trans (O.perm.trans rev)
          map_pts := fun i => by
            change -f (-(-O.pts (rev i))) = -O.pts (rev (rev (O.perm (rev i))))
            rw [neg_neg, hrev_inv, O.map_pts]
          transitive := fun i j => by
            obtain ⟨t, ht, hEq⟩ := O.transitive (rev i) (rev j)
            refine ⟨t, ht, ?_⟩
            have hconj : ∀ k u, (rev.trans (O.perm.trans rev))^[k] u = rev (O.perm^[k] (rev u)) := by
              intro k
              induction k with
              | zero => intro u; simpa using (hrev_inv u).symm
              | succ k ih =>
                  intro u
                  rw [iterate_succ_apply', ih, iterate_succ_apply']
                  change rev (O.perm (rev (rev (O.perm^[k] (rev u))))) = _
                  rw [hrev_inv]
            rw [hconj, hEq, hrev_inv]
          minimalPeriod_pts := fun i => by
            simpa [g] using (minimalPeriod_conj_neg (f := f) (O.pts (rev i))).trans
              (O.minimalPeriod_pts (rev i)) }
      have hmEdge_iff : ∀ a b : Fin (2 * r), mEdge O'.perm (revE a) (revE b) ↔ mEdge O.perm a b := by
        intro a b
        have ha := a.2
        have hb := b.2
        have h1 : (O'.perm ⟨(revE a).1, by omega⟩).1 = 2 * r - (O.perm ⟨a.1 + 1, by omega⟩).1 :=
          congrArg (fun x => 2 * r - (O.perm x).1)
            (Fin.ext (by show 2 * r - (2 * r - 1 - a.1) = a.1 + 1; omega))
        have h2 : (O'.perm ⟨(revE a).1 + 1, by omega⟩).1 = 2 * r - (O.perm ⟨a.1, by omega⟩).1 :=
          congrArg (fun x => 2 * r - (O.perm x).1)
            (Fin.ext (by show 2 * r - (2 * r - 1 - a.1 + 1) = a.1; omega))
        have hp1 := (O.perm ⟨a.1 + 1, by omega⟩).2
        have hp2 := (O.perm ⟨a.1, by omega⟩).2
        unfold mEdge
        rw [h1, h2]
        dsimp [revE]
        omega
      let k₀' := revE k₀
      let v' : Fin (2 * r) → Fin (2 * r) := fun t => revE (v t)
      have hv'_bij : Bijective v' := revE.bijective.comp hv_bij
      have hv'0 : v' ⟨0, by omega⟩ = k₀' := congrArg revE hv0
      have hv'edge : ∀ t : Fin (2 * r),
          mEdge O'.perm (v' t) (v' ⟨(t.1 + 1) % (2 * r), Nat.mod_lt _ (by omega)⟩) :=
        fun t => (hmEdge_iff _ _).mpr (hvedge t)
      have hnoshort' : ∀ a b : Fin (2 * r), a.1 + 2 ≤ b.1 → ¬ mEdge O'.perm (v' a) (v' b) :=
        fun a b hab he => hnoshort a b hab ((hmEdge_iff _ _).mp he)
      have hnoearly_rev : ∀ a : Fin (2 * r), 1 ≤ a.1 → a.1 < 2 * r - 1 → ¬ mEdge O'.perm (v' a) k₀' :=
        fun a ha1 ha2 he => hnoearly' a ha1 ha2 ((hmEdge_iff _ _).mp he)
      have hk_right' : k₀'.1 + 1 ≤ (O'.perm ⟨k₀'.1, by omega⟩).1 := by
        have hk0 := k₀.2
        have hp := (O.perm ⟨k₀.1 + 1, by omega⟩).2
        have h1 : (O'.perm ⟨k₀'.1, by omega⟩).1 = 2 * r - (O.perm ⟨k₀.1 + 1, by omega⟩).1 :=
          congrArg (fun x => 2 * r - (O.perm x).1)
            (Fin.ext (by show 2 * r - (2 * r - 1 - k₀.1) = k₀.1 + 1; omega))
        rw [h1]; dsimp [k₀', revE]; omega
      have hk_left' : (O'.perm ⟨k₀'.1 + 1, by omega⟩).1 ≤ k₀'.1 := by
        have hk0 := k₀.2
        have hp := (O.perm ⟨k₀.1, by omega⟩).2
        have h2 : (O'.perm ⟨k₀'.1 + 1, by omega⟩).1 = 2 * r - (O.perm ⟨k₀.1, by omega⟩).1 :=
          congrArg (fun x => 2 * r - (O.perm x).1)
            (Fin.ext (by show 2 * r - (2 * r - 1 - k₀.1 + 1) = k₀.1; omega))
        rw [h2]; dsimp [k₀', revE]; omega
      have hv1_left' : (v' ⟨1, by omega⟩).1 + 1 = k₀'.1 := by
        have hk0 := k₀.2
        have hv1 := (v ⟨1, by omega⟩).2
        dsimp [v', k₀', revE]; omega
      intro j hj1 hjr
      obtain ⟨y, hy⟩ := exists_small_even_periods_of_oriented_stefan hg hr1 k₀'.2 O'
        hk_right' hk_left' v' hv'_bij hv'0 hv'edge hnoshort' hnoearly_rev hv1_left' j hj1 hjr
      refine ⟨-y, ?_⟩
      have := minimalPeriod_conj_neg (f := f) (-y)
      simp only [neg_neg] at this
      rw [← this]
      exact hy
  intro n hn
  rcases hn with rfl | ⟨hn2, hneven⟩ | ⟨hnM, _⟩
  · exact exists_minimalPeriod_one_of_ge_two hf (by omega) hper
  · by_cases hbig : 2 * r ≤ n
    · exact hge_2r n hbig
    · obtain ⟨q, hq⟩ := hneven
      let j := r - q
      have hj1 : 1 ≤ j := by omega
      have hjr : j < r := by omega
      have hneq : 2 * (r - j) = n := by omega
      rw [← hneq]
      exact hsmall_even j hj1 hjr
  · exact hge_2r n (by omega)

/-- **Li–Yorke Period-3 Theorem (periodic-point half)** (Li–Yorke 1975): if a continuous map
`f : ℝ → ℝ` has a point of minimal period `3`, then `f` has a point of minimal period `n` for
every `n ≥ 1`. (This formalizes the periodic-point coexistence half of Li–Yorke 1975, not the
uncountable scrambled-set conclusion.) -/
theorem period_three_implies_all_periods {f : ℝ → ℝ} (hf : Continuous f)
    {x : ℝ} (hper : minimalPeriod f x = 3) :
    ∀ n : ℕ, 1 ≤ n → ∃ y, minimalPeriod f y = n := by
  intro n hn
  apply exists_minimalPeriod_of_odd hf (le_refl 3) ⟨1, rfl⟩ hper n
  rcases Nat.even_or_odd n with heven | hodd
  · rcases eq_or_lt_of_le hn with rfl | hgt
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨hgt, heven⟩)
  · rcases eq_or_lt_of_le hn with rfl | hgt
    · exact Or.inl rfl
    · rcases hodd with ⟨k, hk⟩
      exact Or.inr (Or.inr ⟨by omega, ⟨k, hk⟩⟩)

/-- Li–Yorke Period-3 Theorem stated for `n : ℕ+`. -/
theorem period_three_implies_all_periods_pnat {f : ℝ → ℝ} (hf : Continuous f)
    {x : ℝ} (hper : minimalPeriod f x = 3) (n : ℕ+) :
    ∃ y, minimalPeriod f y = (n : ℕ) :=
  period_three_implies_all_periods hf hper (n : ℕ) n.pos

end StefanOrbit

end

end TruthMines.Core.Dynamics.Sharkovsky
