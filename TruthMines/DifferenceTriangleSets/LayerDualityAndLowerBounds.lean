module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Ring
public import TruthMines.DifferenceTriangleSets.Defs

/-!
# Symmetric Layer Duality, Nonexistence of Perfect DTSs for `k ≥ 5`, and Sum-of-Lengths Bounds

Universal first-principles lower bounds on scope and sum-of-lengths for Difference Triangle Sets:

1. **Symmetric Layer Duality (`rulerLayerSum_symm`, `dtsLayerSum_symm`)**:
   For every normalized `(k + 1)`-mark ruler and every `1 ≤ t ≤ k`, the sum of layer-`t` spans
   equals the sum of layer-`(k + 1 - t)` spans (`D_t(A) = D_{k + 1 - t}(A)`).
2. **Universal Two-Layer Scope Bound and Nonexistence of Perfect `(n, k)`-DTSs for `k ≥ 5`
   (`universal_twoLayer_scope_lower_bound`, `scope_lower_bound_k5`, `not_isPerfectDTS_of_five_le`)**:
   Combining `D_1 + D_2 = D_k + D_{k-1}` yields `6 M ≥ (4 k² - 4 k + 10) n + (2 k - 4)` for all
   `k ≥ 5, n ≥ 1`, giving `m(n, 5) ≥ 15 n + 1` and ruling out perfect `(n, k)`-DTSs for all
   `k ≥ 5, n ≥ 1`.
3. **Odd-`n` Parity Scope Bound for `k = 4` (`scope_lower_bound_k4_odd`)**:
   The total sum of all `10 n` positive differences of an `(n, 4)`-DTS is always even, forcing
   `10 n + 1 ≤ dtsMaxScope A` whenever `n` is odd.
4. **Universal Sum-of-Lengths Lower Bounds for `k = 3, 4, 5`
   (`sumOfLengths_lower_bound_k3`, `sumOfLengths_lower_bound_k4_even`,
   `sumOfLengths_lower_bound_k4_odd`, `sumOfLengths_lower_bound_k5`)**:
   Propositions 7 and 9 of Shehadeh, Kschischang, Sukmadji, and Kingsford (*IEEE Trans. Inf.
   Theory* **71**(4):2517–2538, 2025) together with the universal `k = 5` sum-of-lengths bound
   `253 n² + 25 n ≤ 18 S(A)`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open TruthMines.DifferencePacking

namespace TruthMines.DifferenceTriangleSets

/-! ## Distinct positive integer sum bounds -/

/-- Any finite set `s : Finset Nat` of strictly positive integers satisfies
`s.card * (s.card + 1) ≤ 2 * ∑ x ∈ s, x`. -/
theorem card_mul_succ_le_two_mul_sum_finset (s : Finset Nat) (hpos : ∀ x ∈ s, 1 ≤ x) :
    s.card * (s.card + 1) ≤ 2 * ∑ x ∈ s, x := by
  induction hn : s.card generalizing s with
  | zero => simp
  | succ m ih =>
      have hne : s.Nonempty := Finset.card_pos.1 (by omega)
      let a := s.max' hne
      have ha_mem : a ∈ s := Finset.max'_mem s hne
      have hcard_le : m + 1 ≤ a := by
        have hsub : s.image (fun x => x - 1) ⊆ Finset.range a := by
          intro y hy
          rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
          have h1 := hpos x hx
          have h2 := Finset.le_max' s x hx
          rw [Finset.mem_range]
          omega
        have hinj_sub : Set.InjOn (fun x => x - 1) (s : Set Nat) := by
          intro x hx y hy hxy
          dsimp at hxy
          have h1 := hpos x hx
          have h2 := hpos y hy
          omega
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injOn hinj_sub, hn, Finset.card_range] at hc
        exact hc
      let s' := s.erase a
      have hs'_card : s'.card = m := by
        rw [Finset.card_erase_of_mem ha_mem, hn]
        rfl
      have hs'_pos : ∀ x ∈ s', 1 ≤ x := fun x hx => hpos x (Finset.mem_of_mem_erase hx)
      have hih := ih s' hs'_pos hs'_card
      have hsum : (∑ x ∈ s', x) + a = ∑ x ∈ s, x := Finset.sum_erase_add s (fun x => x) ha_mem
      have hexp_m : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
      omega

/-- **Lower Bound on Injective Positive Sums**: for any finite index type `ι` and injective
`f : ι → Nat` with `∀ x, 1 ≤ f x`, writing `N = Fintype.card ι`,
`N * (N + 1) ≤ 2 * ∑ x : ι, f x`. -/
theorem two_mul_sum_distinct_pos {ι : Type*} [Fintype ι] {f : ι → Nat}
    (hinj : Function.Injective f) (hpos : ∀ x : ι, 1 ≤ f x) :
    Fintype.card ι * (Fintype.card ι + 1) ≤ 2 * ∑ x : ι, f x := by
  classical
  let s : Finset Nat := Finset.univ.image f
  have hcard : s.card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hs_pos : ∀ y ∈ s, 1 ≤ y := by
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨x, _, rfl⟩
    exact hpos x
  have hsum : ∑ y ∈ s, y = ∑ x : ι, f x :=
    Finset.sum_image (fun x _ y _ hxy => hinj hxy)
  have hbound := card_mul_succ_le_two_mul_sum_finset s hs_pos
  rw [hcard, hsum] at hbound
  exact hbound

/-- **Upper Bound on Injective Bounded Sums**: for any finite index type `ι` and injective
`f : ι → Nat` with `∀ x, f x ≤ M`, writing `N = Fintype.card ι`,
`2 * (∑ x : ι, f x) + N * (N - 1) ≤ 2 * N * M`. -/
theorem two_mul_sum_distinct_le {ι : Type*} [Fintype ι] {f : ι → Nat} {M : Nat}
    (hinj : Function.Injective f) (hle : ∀ x : ι, f x ≤ M) :
    2 * (∑ x : ι, f x) + Fintype.card ι * (Fintype.card ι - 1) ≤
      2 * Fintype.card ι * M := by
  let g : ι → Nat := fun x => M + 1 - f x
  have hginj : Function.Injective g := by
    intro x y hxy
    have hxy' : M + 1 - f x = M + 1 - f y := hxy
    have hx := hle x
    have hy := hle y
    apply hinj
    omega
  have hgpos : ∀ x : ι, 1 ≤ g x := by
    intro x
    have hx := hle x
    show 1 ≤ M + 1 - f x
    omega
  have hlow := two_mul_sum_distinct_pos hginj hgpos
  have hadd : (∑ x : ι, g x) + (∑ x : ι, f x) = Fintype.card ι * (M + 1) := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ x : ι, g x + f x = M + 1 := by
      intro x
      have hx := hle x
      show (M + 1 - f x) + f x = M + 1
      omega
    simp [hpt]
  -- Eliminate `∑ g` cleanly in `Nat`
  cases hc : Fintype.card ι with
  | zero =>
      have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.1 hc
      simp
  | succ m =>
      rw [hc] at hlow hadd
      have h1 : (m + 1) * (m + 1 + 1) = (m + 1) * m + 2 * (m + 1) := by ring
      have h2 : (m + 1) * (M + 1) = (m + 1) * M + (m + 1) := by ring
      have h3 : 2 * (m + 1) * M = 2 * ((m + 1) * M) := by ring
      have h4 : (m + 1) * (m + 1 - 1) = (m + 1) * m := by simp
      rw [h1] at hlow
      rw [h2] at hadd
      rw [h3, h4]
      omega

/-! ## Symmetric Layer Duality (`D_t(A) = D_{k + 1 - t}(A)`) -/

private theorem fin_sum_split (f : Nat → Nat) (a b : Nat) :
    (∑ m : Fin (a + b), f m.1) =
      (∑ i : Fin a, f i.1) + (∑ j : Fin b, f (a + j.1)) := by
  induction b with
  | zero => simp
  | succ m ih =>
      rw [show a + (m + 1) = (a + m) + 1 from rfl]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      omega

private theorem fin_sum_congr_len (f : Nat → Nat) {n₁ n₂ : Nat} (h : n₁ = n₂) :
    (∑ i : Fin n₁, f i.1) = (∑ j : Fin n₂, f j.1) := by
  subst h
  rfl

/-- **Ruler Symmetric Layer Duality**: for every normalized `(k + 1)`-mark ruler `r` and every
`1 ≤ t ≤ k`, the sum of layer-`t` spans equals the sum of layer-`(k + 1 - t)` spans. -/
theorem rulerLayerSum_symm {k : Nat} (r : NormalizedRuler k) (t : Nat)
    (ht1 : 1 ≤ t) (htk : t ≤ k) :
    rulerLayerSum r t htk = rulerLayerSum r (k + 1 - t) (by omega) := by
  let a := k + 1 - t
  have hab1 : a + t = k + 1 := by omega
  have hab2 : t + a = k + 1 := by omega
  let fm : Nat → Nat := fun idx =>
    if h : idx < k + 1 then r.marks ⟨idx, h⟩ else 0
  have hfm : ∀ (idx : Nat) (h : idx < k + 1), fm idx = r.marks ⟨idx, h⟩ := by
    intro idx h
    unfold fm
    split_ifs
    rfl
  -- Evaluate `rulerLayerSum r t htk + ∑_{i < a} fm i`
  have hlayer1 :
      rulerLayerSum r t htk + (∑ i : Fin a, fm i.1) = ∑ i : Fin a, fm (t + i.1) := by
    unfold rulerLayerSum
    change (∑ i : Fin a, (r.marks ⟨i.1 + t, by omega⟩ - r.marks ⟨i.1, by omega⟩)) +
        (∑ i : Fin a, fm i.1) = ∑ i : Fin a, fm (t + i.1)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hfm i.1 (by omega), hfm (t + i.1) (by omega)]
    have hle : r.marks ⟨i.1, by omega⟩ ≤ r.marks ⟨i.1 + t, by omega⟩ :=
      r.mono (show i.1 ≤ i.1 + t by omega)
    have hidx_eq : (⟨i.1 + t, by omega⟩ : Fin (k + 1)) = ⟨t + i.1, by omega⟩ :=
      Fin.ext (Nat.add_comm i.1 t)
    rw [hidx_eq] at hle ⊢
    omega
  -- Evaluate `rulerLayerSum r (k + 1 - t) _ + ∑_{j < t} fm j`
  have hsub_eq : k + 1 - (k + 1 - t) = t := by omega
  have hlayer2 :
      rulerLayerSum r (k + 1 - t) (by omega) + (∑ j : Fin t, fm j.1) =
        ∑ j : Fin t, fm (a + j.1) := by
    unfold rulerLayerSum
    have hcast' :
        (∑ j : Fin (k + 1 - (k + 1 - t)),
          (r.marks ⟨j.1 + (k + 1 - t), by omega⟩ - r.marks ⟨j.1, by omega⟩)) =
        (∑ j : Fin t, (fm (j.1 + a) - fm j.1)) := by
      have h1 :
          (∑ j : Fin (k + 1 - (k + 1 - t)),
            (r.marks ⟨j.1 + (k + 1 - t), by omega⟩ - r.marks ⟨j.1, by omega⟩)) =
          (∑ j : Fin (k + 1 - (k + 1 - t)), (fm (j.1 + a) - fm j.1)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hfm (j.1 + a) (by omega), hfm j.1 (by omega)]
      exact h1.trans (fin_sum_congr_len (fun u => fm (u + a) - fm u) hsub_eq)
    rw [hcast', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hfm (j.1 + a) (by omega), hfm j.1 (by omega), hfm (a + j.1) (by omega)]
    have hle : r.marks ⟨j.1, by omega⟩ ≤ r.marks ⟨j.1 + a, by omega⟩ :=
      r.mono (show j.1 ≤ j.1 + a by omega)
    have hidx_eq : (⟨j.1 + a, by omega⟩ : Fin (k + 1)) = ⟨a + j.1, by omega⟩ :=
      Fin.ext (Nat.add_comm j.1 a)
    rw [hidx_eq] at hle ⊢
    omega
  have htot1 : (∑ m : Fin (k + 1), fm m.1) =
      (∑ j : Fin t, fm j.1) + (∑ i : Fin a, fm (t + i.1)) :=
    (fin_sum_congr_len fm hab2.symm).trans (fin_sum_split fm t a)
  have htot2 : (∑ m : Fin (k + 1), fm m.1) =
      (∑ i : Fin a, fm i.1) + (∑ j : Fin t, fm (a + j.1)) :=
    (fin_sum_congr_len fm hab1.symm).trans (fin_sum_split fm a t)
  omega

/-- **DTS Symmetric Layer Duality**: `D_t(A) = D_{k + 1 - t}(A)` for every `(n, k)`-ruler family
`A` and every `1 ≤ t ≤ k`. -/
theorem dtsLayerSum_symm {n k : Nat} (A : Fin n → NormalizedRuler k) (t : Nat)
    (ht1 : 1 ≤ t) (htk : t ≤ k) :
    dtsLayerSum A t htk = dtsLayerSum A (k + 1 - t) (by omega) := by
  unfold dtsLayerSum
  exact Finset.sum_congr rfl fun r _ => rulerLayerSum_symm (A r) t ht1 htk

/-! ## Universal Two-Layer Scope Bound and Nonexistence of Perfect DTSs for `k ≥ 5` -/

/-- **Universal Two-Layer Scope Lower Bound (`k ≥ 5`)**: for every `(n, k)`-DTS `A` of scope
bounded by `M` with `k ≥ 5`,
`(4 * k^2 - 4 * k + 10) * n^2 + (2 * k - 4) * n ≤ 6 * n * M`,
and consequently `(4 * k^2 - 4 * k + 10) * n + (2 * k - 4) ≤ 6 * M` whenever `n ≥ 1`. -/
theorem universal_twoLayer_scope_lower_bound {n k M : Nat}
    {A : Fin n → NormalizedRuler k} (hk : 5 ≤ k) (hn : 1 ≤ n)
    (hdts : IsBoundedScopeDTS M A) :
    (4 * k ^ 2 - 4 * k + 10) * n + (2 * k - 4) ≤ 6 * M := by
  have hinj_all : Function.Injective (dtsDiffAt A) := (dtsDiffAt_injective_iff A).2 hdts.1
  -- Index type for Layer 1 ⊕ Layer 2: `Fin n × (Fin k ⊕ Fin (k - 1))`
  let LowIdx := Fin n × (Fin k ⊕ Fin (k - 1))
  let toLow : LowIdx → DTSDiffIndex n k := fun (r, s) =>
    match s with
    | Sum.inl i => (r, ⟨(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩), show i.1 < i.1 + 1 by omega⟩)
    | Sum.inr i => (r, ⟨(⟨i.1, by omega⟩, ⟨i.1 + 2, by omega⟩), show i.1 < i.1 + 2 by omega⟩)
  have htoLow_inj : Function.Injective toLow := by
    rintro ⟨r₁, i₁ | i₁⟩ ⟨r₂, i₂ | i₂⟩ h
    · injection h with hr hp
      have hp' := congrArg Subtype.val hp
      have h1 := congrArg (fun q => q.1.1) hp'
      dsimp at h1
      subst hr
      exact congrArg (fun x => (r₁, Sum.inl x)) (Fin.ext h1)
    · injection h with _ hp
      have hp' := congrArg Subtype.val hp
      have h1 := congrArg (fun q => q.1.1) hp'
      have h2 := congrArg (fun q => q.2.1) hp'
      dsimp at h1 h2
      omega
    · injection h with _ hp
      have hp' := congrArg Subtype.val hp
      have h1 := congrArg (fun q => q.1.1) hp'
      have h2 := congrArg (fun q => q.2.1) hp'
      dsimp at h1 h2
      omega
    · injection h with hr hp
      have hp' := congrArg Subtype.val hp
      have h1 := congrArg (fun q => q.1.1) hp'
      dsimp at h1
      subst hr
      exact congrArg (fun x => (r₁, Sum.inr x)) (Fin.ext h1)
  let fLow : LowIdx → Nat := fun x => dtsDiffAt A (toLow x)
  have hfLow_inj : Function.Injective fLow := hinj_all.comp htoLow_inj
  have hfLow_pos : ∀ x : LowIdx, 1 ≤ fLow x := fun x => dtsDiffAt_pos A (toLow x)
  have hcard_low : Fintype.card LowIdx = n * (2 * k - 1) := by
    simp [LowIdx, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    omega
  have hsum_low : (∑ x : LowIdx, fLow x) =
      dtsLayerSum A 1 (by omega) + dtsLayerSum A 2 (by omega) := by
    unfold dtsLayerSum rulerLayerSum
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_sum_type]
    rfl
  have hlow_ineq := two_mul_sum_distinct_pos hfLow_inj hfLow_pos
  rw [hcard_low, hsum_low] at hlow_ineq

  -- Index type for Layer k ⊕ Layer (k - 1): `Fin n × (Fin 1 ⊕ Fin 2)` (distinct since `k ≠ k - 1`)
  let HighIdx := Fin n × (Fin 1 ⊕ Fin 2)
  let toHigh : HighIdx → DTSDiffIndex n k := fun (r, s) =>
    match s with
    | Sum.inl i => (r, ⟨(⟨i.1, by omega⟩, ⟨i.1 + k, by omega⟩), show i.1 < i.1 + k by omega⟩)
    | Sum.inr i => (r, ⟨(⟨i.1, by omega⟩, ⟨i.1 + (k - 1), by omega⟩), show i.1 < i.1 + (k - 1) by omega⟩)
  have htoHigh_inj : Function.Injective toHigh := by
    rintro ⟨r₁, i₁ | i₁⟩ ⟨r₂, i₂ | i₂⟩ h
    · injection h with hr hp
      have hp' := congrArg Subtype.val hp
      have h1 := congrArg (fun q => q.1.1) hp'
      dsimp at h1; subst hr
      exact congrArg (fun x => (r₁, Sum.inl x)) (Fin.ext h1)
    · injection h with _ hp
      have hp' := congrArg Subtype.val hp
      have h1 := congrArg (fun q => q.1.1) hp'
      have h2 := congrArg (fun q => q.2.1) hp'
      dsimp at h1 h2; omega
    · injection h with _ hp
      have hp' := congrArg Subtype.val hp
      have h1 := congrArg (fun q => q.1.1) hp'
      have h2 := congrArg (fun q => q.2.1) hp'
      dsimp at h1 h2; omega
    · injection h with hr hp
      have hp' := congrArg Subtype.val hp
      have h1 := congrArg (fun q => q.1.1) hp'
      dsimp at h1; subst hr
      exact congrArg (fun x => (r₁, Sum.inr x)) (Fin.ext h1)
  let fHigh : HighIdx → Nat := fun x => dtsDiffAt A (toHigh x)
  have hfHigh_inj : Function.Injective fHigh := hinj_all.comp htoHigh_inj
  have hfHigh_le : ∀ x : HighIdx, fHigh x ≤ M := fun x => dtsDiffAt_le_of_bounded hdts.2 (toHigh x)
  have hcard_high : Fintype.card HighIdx = 3 * n := by
    simp [HighIdx, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    omega
  have hsum_high : (∑ x : HighIdx, fHigh x) =
      dtsLayerSum A k (Nat.le_refl k) + dtsLayerSum A (k - 1) (by omega) := by
    unfold dtsLayerSum rulerLayerSum
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_sum_type]
    let gk : Nat → Nat := fun u =>
      if hu : u + k < k + 1 then (A r).marks ⟨u + k, hu⟩ - (A r).marks ⟨u, by omega⟩ else 0
    let gk1 : Nat → Nat := fun u =>
      if hu : u + (k - 1) < k + 1 then (A r).marks ⟨u + (k - 1), hu⟩ - (A r).marks ⟨u, by omega⟩ else 0
    have hgk : ∀ (u : Nat) (hu : u + k < k + 1),
        gk u = (A r).marks ⟨u + k, hu⟩ - (A r).marks ⟨u, by omega⟩ := by
      intro u hu; unfold gk; split_ifs; rfl
    have hgk1 : ∀ (u : Nat) (hu : u + (k - 1) < k + 1),
        gk1 u = (A r).marks ⟨u + (k - 1), hu⟩ - (A r).marks ⟨u, by omega⟩ := by
      intro u hu; unfold gk1; split_ifs; rfl
    congr 1
    · trans (∑ i : Fin 1, gk i.1)
      · refine Finset.sum_congr rfl fun i _ => (hgk i.1 (by omega)).symm
      · exact (fin_sum_congr_len gk (by omega : 1 = k + 1 - k)).trans
          (Finset.sum_congr rfl fun i _ => hgk i.1 (by omega))
    · trans (∑ i : Fin 2, gk1 i.1)
      · refine Finset.sum_congr rfl fun i _ => (hgk1 i.1 (by omega)).symm
      · exact (fin_sum_congr_len gk1 (by omega : 2 = k + 1 - (k - 1))).trans
          (Finset.sum_congr rfl fun i _ => hgk1 i.1 (by omega))
  have hhigh_ineq := two_mul_sum_distinct_le hfHigh_inj hfHigh_le
  rw [hcard_high, hsum_high] at hhigh_ineq

  -- Bridge by symmetric layer duality: `D_1 = D_k` and `D_2 = D_{k - 1}`!
  have hdual1 : dtsLayerSum A 1 (by omega) = dtsLayerSum A k (Nat.le_refl k) := by
    have hs := dtsLayerSum_symm A 1 (Nat.le_refl 1) (by omega)
    have hkeq : k + 1 - 1 = k := by omega
    have hcongr : ∀ (t' : Nat) (ht' : t' ≤ k), t' = k →
        dtsLayerSum A t' ht' = dtsLayerSum A k (Nat.le_refl k) := by
      rintro _ ht' rfl; rfl
    exact hs.trans (hcongr (k + 1 - 1) (by omega) hkeq)
  have hdual2 : dtsLayerSum A 2 (by omega) = dtsLayerSum A (k - 1) (by omega) := by
    have hs := dtsLayerSum_symm A 2 (by omega) (by omega)
    have hkeq : k + 1 - 2 = k - 1 := by omega
    have hcongr : ∀ (t' : Nat) (ht' : t' ≤ k), t' = k - 1 →
        dtsLayerSum A t' ht' = dtsLayerSum A (k - 1) (by omega) := by
      rintro _ ht' rfl; rfl
    exact hs.trans (hcongr (k + 1 - 2) (by omega) hkeq)
  rw [hdual1, hdual2] at hlow_ineq

  -- Eliminate `D_k + D_{k - 1}` and divide out `n ≥ 1` cleanly in `Int`!
  have hcombined_int :
      (n : Int) * (((4 * (k : Int) ^ 2 - 4 * (k : Int) + 10) * (n : Int) +
        (2 * (k : Int) - 4))) ≤ (n : Int) * (6 * (M : Int)) := by
    have hk1 : ((2 * k - 1 : Nat) : Int) = 2 * (k : Int) - 1 := by omega
    have h3n : ((3 * n - 1 : Nat) : Int) = 3 * (n : Int) - 1 := by omega
    have hl_int : ((n * (2 * k - 1) * (n * (2 * k - 1) + 1) : Nat) : Int) ≤
        ((2 * (dtsLayerSum A k (Nat.le_refl k) + dtsLayerSum A (k - 1) (by omega)) : Nat) : Int) :=
      Int.ofNat_le.2 hlow_ineq
    have hh_int :
        ((2 * (dtsLayerSum A k (Nat.le_refl k) + dtsLayerSum A (k - 1) (by omega)) +
          3 * n * (3 * n - 1) : Nat) : Int) ≤ ((2 * (3 * n) * M : Nat) : Int) :=
      Int.ofNat_le.2 hhigh_ineq
    push_cast at hl_int hh_int
    rw [hk1] at hl_int
    rw [h3n] at hh_int
    have hpoly :
        (n : Int) * (((4 * (k : Int) ^ 2 - 4 * (k : Int) + 10) * (n : Int) +
          (2 * (k : Int) - 4))) =
        ((n : Int) * (2 * (k : Int) - 1)) * ((n : Int) * (2 * (k : Int) - 1) + 1) +
          3 * (n : Int) * (3 * (n : Int) - 1) := by ring
    have hrhs : 2 * (3 * (n : Int)) * (M : Int) = (n : Int) * (6 * (M : Int)) := by ring
    rw [hpoly]
    rw [hrhs] at hh_int
    omega
  have hnpos : (0 : Int) < (n : Int) := by omega
  have hdiv : ((4 * (k : Int) ^ 2 - 4 * (k : Int) + 10) * (n : Int) + (2 * (k : Int) - 4)) ≤
      6 * (M : Int) :=
    le_of_mul_le_mul_left hcombined_int hnpos
  have hk_sub1 : ((4 * k ^ 2 - 4 * k : Nat) : Int) = 4 * (k : Int) ^ 2 - 4 * (k : Int) := by
    have hk2 : 4 * k ≤ 4 * k ^ 2 := by
      rw [sq]
      have h1 : 1 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
      omega
    rw [Int.ofNat_sub hk2]
    push_cast
    rfl
  have hk_sub2 : ((2 * k - 4 : Nat) : Int) = 2 * (k : Int) - 4 := by omega
  have hgoal_int :
      (((4 * k ^ 2 - 4 * k + 10) * n + (2 * k - 4) : Nat) : Int) ≤ ((6 * M : Nat) : Int) := by
    push_cast
    rw [hk_sub1, hk_sub2]
    exact hdiv
  exact Int.ofNat_le.1 hgoal_int

/-- **`k = 5` Scope Lower Bound (`m(n, 5) ≥ 15 n + 1`)**: every `(n, 5)`-DTS (`n ≥ 1`) has
maximum ruler length at least `15 * n + 1`. -/
theorem scope_lower_bound_k5 {n : Nat} {A : Fin n → NormalizedRuler 5}
    (hn : 1 ≤ n) (hdts : IsDifferenceTriangleSet A) :
    15 * n + 1 ≤ dtsMaxScope A := by
  have hb : IsBoundedScopeDTS (dtsMaxScope A) A := ⟨hdts, fun r => scope_le_dtsMaxScope A r⟩
  have h2 := universal_twoLayer_scope_lower_bound (by decide : 5 ≤ 5) hn hb
  omega

/-- **Laufer–Kløve Nonexistence Theorem for `k ≥ 5`**: no perfect `(n, k)`-Difference Triangle Set
exists for any `k ≥ 5` and `n ≥ 1`. -/
theorem not_isPerfectDTS_of_five_le {n k : Nat} (hk : 5 ≤ k) (hn : 1 ≤ n)
    (A : Fin n → NormalizedRuler k) : ¬ IsPerfectDTS A := by
  intro hperf
  have h2 := universal_twoLayer_scope_lower_bound hk hn hperf
  -- Compare `6 * (n * (k * (k + 1) / 2)) ≤ 3 * k * (k + 1) * n` with `(4 k² - 4 k + 10) n + (2 k - 4)`
  have hdiv : 2 * (k * (k + 1) / 2) ≤ k * (k + 1) := Nat.mul_div_le (k * (k + 1)) 2
  have h6M : 6 * dtsDifferenceCount n k ≤ 3 * k * (k + 1) * n := by
    unfold dtsDifferenceCount
    have hmul := Nat.mul_le_mul_left (3 * n) hdiv
    -- `3 * n * (2 * X) = 6 * (n * X)` and `3 * n * (k * (k + 1)) = 3 * k * (k + 1) * n`
    have h1 : 3 * n * (2 * (k * (k + 1) / 2)) = 6 * (n * (k * (k + 1) / 2)) := by ring
    have h2' : 3 * n * (k * (k + 1)) = 3 * k * (k + 1) * n := by ring
    omega
  -- Write `k = 5 + d` so `(4 k² - 4 k + 10) - 3 k (k + 1) = (k - 2)(k - 5) ≥ 0` in pure `Nat`!
  let d := k - 5
  have hkd : k = d + 5 := by omega
  rw [hkd] at h2 h6M
  have hgap :
      (4 * (d + 5) ^ 2 - 4 * (d + 5) + 10) * n + (2 * (d + 5) - 4) =
        3 * (d + 5) * ((d + 5) + 1) * n + (d * (d + 3) * n + 2 * d + 6) := by
    have hsub1 : 4 * (d + 5) ^ 2 - 4 * (d + 5) + 10 = 4 * d ^ 2 + 36 * d + 90 := by
      have hxp : 4 * (d + 5) ^ 2 = 4 * d ^ 2 + 40 * d + 100 := by ring
      rw [hxp]; omega
    have hsub2 : 2 * (d + 5) - 4 = 2 * d + 6 := by omega
    rw [hsub1, hsub2]
    ring
  rw [hgap] at h2
  have hpos_extra : 1 ≤ d * (d + 3) * n + 2 * d + 6 := by omega
  omega

/-! ## Odd-`n` Parity Scope Bound for `k = 4` (`m(n, 4) ≥ 10 n + 1` for odd `n`) -/

private def k4AllPairs : Fin 10 → OrderedMarkPair 4
  | 0 => ⟨(0, 1), by decide⟩
  | 1 => ⟨(0, 2), by decide⟩
  | 2 => ⟨(0, 3), by decide⟩
  | 3 => ⟨(0, 4), by decide⟩
  | 4 => ⟨(1, 2), by decide⟩
  | 5 => ⟨(1, 3), by decide⟩
  | 6 => ⟨(1, 4), by decide⟩
  | 7 => ⟨(2, 3), by decide⟩
  | 8 => ⟨(2, 4), by decide⟩
  | 9 => ⟨(3, 4), by decide⟩

private theorem k4AllPairs_injective : Function.Injective k4AllPairs := by
  decide

private theorem sum_k4_ruler_diffs_even (r : NormalizedRuler 4) :
    2 ∣ ∑ p : OrderedMarkPair 4, (r.marks p.1.2 - r.marks p.1.1) := by
  have hbij : Function.Bijective k4AllPairs :=
    (Fintype.bijective_iff_injective_and_card k4AllPairs).2
      ⟨k4AllPairs_injective, by rw [Fintype.card_fin, card_orderedMarkPair]⟩
  let e := Equiv.ofBijective k4AllPairs hbij
  rw [← Equiv.sum_comp e]
  -- Expand sum over `Fin 10` explicitly
  have hexp :
      (∑ t : Fin 10, (r.marks (e t).1.2 - r.marks (e t).1.1)) =
        (r.marks 1 - r.marks 0) + (r.marks 2 - r.marks 0) + (r.marks 3 - r.marks 0) +
        (r.marks 4 - r.marks 0) + (r.marks 2 - r.marks 1) + (r.marks 3 - r.marks 1) +
        (r.marks 4 - r.marks 1) + (r.marks 3 - r.marks 2) + (r.marks 4 - r.marks 2) +
        (r.marks 4 - r.marks 3) := by
    simp only [Fin.sum_univ_succ, e, Equiv.ofBijective_apply, k4AllPairs]
    simp [Nat.add_assoc]
  rw [hexp]
  have h01 : r.marks 0 ≤ r.marks 1 := r.mono (by decide)
  have h12 : r.marks 1 ≤ r.marks 2 := r.mono (by decide)
  have h23 : r.marks 2 ≤ r.marks 3 := r.mono (by decide)
  have h34 : r.marks 3 ≤ r.marks 4 := r.mono (by decide)
  refine ⟨2 * r.marks 4 + r.marks 3 - r.marks 1 - 2 * r.marks 0, ?_⟩
  omega

private theorem two_mul_sum_fin_succ (M : Nat) :
    2 * (∑ j : Fin M, (j.1 + 1)) = M * (M + 1) := by
  induction M with
  | zero => simp
  | succ m ih =>
      rw [Fin.sum_univ_castSucc, Nat.mul_add]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      ring

/-- **Odd-`n` Parity Scope Bound for `k = 4`**: whenever `n` is odd (`n % 2 = 1`), every
`(n, 4)`-Difference Triangle Set has maximum ruler length at least `10 * n + 1`. -/
theorem scope_lower_bound_k4_odd {n : Nat} {A : Fin n → NormalizedRuler 4}
    (hodd : n % 2 = 1) (hdts : IsDifferenceTriangleSet A) :
    10 * n + 1 ≤ dtsMaxScope A := by
  by_contra hlt
  have hle : dtsMaxScope A ≤ n * 10 := by omega
  have hperf : IsPerfectDTS A := by
    unfold IsPerfectDTS dtsDifferenceCount
    have hc : 4 * (4 + 1) / 2 = 10 := by decide
    rw [hc]
    exact ⟨hdts, (dtsMaxScope_le_iff A).1 hle⟩
  have hinj : Function.Injective (dtsDiffAt A) := (dtsDiffAt_injective_iff A).2 hdts
  let M := dtsDifferenceCount n 4
  have hM : M = 10 * n := by unfold M dtsDifferenceCount; omega
  let toFin : DTSDiffIndex n 4 → Fin M := fun idx =>
    ⟨dtsDiffAt A idx - 1, by
      have hp := dtsDiffAt_pos A idx
      have hb := dtsDiffAt_le_of_bounded hperf.2 idx
      omega⟩
  have htoFin_inj : Function.Injective toFin := by
    intro a b hab
    have hv : dtsDiffAt A a - 1 = dtsDiffAt A b - 1 := congrArg Fin.val hab
    have ha := dtsDiffAt_pos A a; have hb := dtsDiffAt_pos A b
    apply hinj; omega
  have hbij : Function.Bijective toFin :=
    (Fintype.bijective_iff_injective_and_card toFin).2
      ⟨htoFin_inj, by rw [card_dtsDiffIndex, Fintype.card_fin]⟩
  let e := Equiv.ofBijective toFin hbij
  have hsum_eq : (∑ idx : DTSDiffIndex n 4, dtsDiffAt A idx) = ∑ j : Fin M, (j.1 + 1) := by
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : e (e.symm j) = j := Equiv.apply_symm_apply e j
    have hv : dtsDiffAt A (e.symm j) - 1 = j.1 := congrArg Fin.val hj
    have hp := dtsDiffAt_pos A (e.symm j)
    omega
  -- LHS is even because each ruler's 10-difference sum is even!
  have heven_lhs : 2 ∣ ∑ idx : DTSDiffIndex n 4, dtsDiffAt A idx := by
    rw [Fintype.sum_prod_type]
    exact Finset.dvd_sum fun r _ => sum_k4_ruler_diffs_even (A r)
  rcases heven_lhs with ⟨halfS, hhalf⟩
  have h2sum := two_mul_sum_fin_succ M
  rw [← hsum_eq, hhalf, hM] at h2sum
  -- Write `n = 2 * q + 1` explicitly so nonlinear parity reduces to linear `omega`!
  let q := n / 2
  have hnq : n = 2 * q + 1 := by omega
  have hrhs_odd : 10 * (2 * q + 1) * (10 * (2 * q + 1) + 1) =
      4 * (100 * q ^ 2 + 105 * q + 27) + 2 := by ring
  rw [hnq, hrhs_odd] at h2sum
  omega

/-! ## Universal Sum-of-Lengths Lower Bounds (`k = 3`, `k = 4`, and `k = 5`) -/

private def k3AllPairs : Fin 6 → OrderedMarkPair 3
  | 0 => ⟨(0, 1), by decide⟩
  | 1 => ⟨(0, 2), by decide⟩
  | 2 => ⟨(0, 3), by decide⟩
  | 3 => ⟨(1, 2), by decide⟩
  | 4 => ⟨(1, 3), by decide⟩
  | 5 => ⟨(2, 3), by decide⟩

private theorem k3AllPairs_injective : Function.Injective k3AllPairs := by decide

/-- **Proposition 7 of Shehadeh et al. (*IEEE Trans. Inf. Theory* 2025)**: every `(n, 3)`-DTS `A`
satisfies `5 * n ^ 2 + n ≤ dtsSumOfLengths A`. -/
theorem sumOfLengths_lower_bound_k3 {n : Nat} {A : Fin n → NormalizedRuler 3}
    (hdts : IsDifferenceTriangleSet A) :
    5 * n ^ 2 + n ≤ dtsSumOfLengths A := by
  have hinj_all : Function.Injective (dtsDiffAt A) := (dtsDiffAt_injective_iff A).2 hdts
  have hpos_all : ∀ idx : DTSDiffIndex n 3, 1 ≤ dtsDiffAt A idx := dtsDiffAt_pos A
  -- 1) All `6 n` differences: `6n (6n + 1) ≤ 2 * ∑_{all} dtsDiffAt A`
  have hall := two_mul_sum_distinct_pos hinj_all hpos_all
  rw [card_dtsDiffIndex] at hall
  have hc6 : dtsDifferenceCount n 3 = 6 * n := by
    unfold dtsDifferenceCount; omega
  rw [hc6] at hall
  -- 2) The `2 n` outer gaps `(0, 1)` and `(2, 3)` across all `n` rulers:
  let OuterIdx := Fin n × Bool
  let toOuter : OuterIdx → DTSDiffIndex n 3 := fun (r, b) =>
    if b then (r, ⟨(2, 3), by decide⟩) else (r, ⟨(0, 1), by decide⟩)
  have htoOuter_inj : Function.Injective toOuter := by
    rintro ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ h
    cases b₁ <;> cases b₂
    · dsimp [toOuter] at h; injection h with hr _; subst hr; rfl
    · dsimp [toOuter] at h; injection h with _ hp
      have hp' := congrArg (fun x => x.1.1.1) hp; dsimp at hp'; omega
    · dsimp [toOuter] at h; injection h with _ hp
      have hp' := congrArg (fun x => x.1.1.1) hp; dsimp at hp'; omega
    · dsimp [toOuter] at h; injection h with hr _; subst hr; rfl
  let fOuter : OuterIdx → Nat := fun x => dtsDiffAt A (toOuter x)
  have hfOuter_inj : Function.Injective fOuter := hinj_all.comp htoOuter_inj
  have houter := two_mul_sum_distinct_pos hfOuter_inj (fun x => hpos_all (toOuter x))
  have hcard_o : Fintype.card OuterIdx = 2 * n := by
    simp [OuterIdx, Fintype.card_prod, Fintype.card_fin]
    omega
  rw [hcard_o] at houter
  -- 3) Exact ruler identity: `(sum of 6 diffs of r) + ((m₁ - m₀) + (m₃ - m₂)) = 4 * r.scope`
  have hbij6 : Function.Bijective k3AllPairs :=
    (Fintype.bijective_iff_injective_and_card k3AllPairs).2
      ⟨k3AllPairs_injective, by rw [Fintype.card_fin, card_orderedMarkPair]⟩
  let e6 := Equiv.ofBijective k3AllPairs hbij6
  have hruler_id :
      (∑ idx : DTSDiffIndex n 3, dtsDiffAt A idx) + (∑ x : OuterIdx, fOuter x) =
        4 * dtsSumOfLengths A := by
    unfold dtsSumOfLengths
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Equiv.sum_comp e6]
    have hexp6 :
        (∑ t : Fin 6, dtsDiffAt A (r, e6 t)) =
          ((A r).marks 1 - (A r).marks 0) + ((A r).marks 2 - (A r).marks 0) +
          ((A r).marks 3 - (A r).marks 0) + ((A r).marks 2 - (A r).marks 1) +
          ((A r).marks 3 - (A r).marks 1) + ((A r).marks 3 - (A r).marks 2) := by
      simp only [Fin.sum_univ_succ, e6, Equiv.ofBijective_apply, k3AllPairs, dtsDiffAt]
      simp [Nat.add_assoc]
    have hexp2 :
        (∑ b : Bool, fOuter (r, b)) =
          ((A r).marks 1 - (A r).marks 0) + ((A r).marks 3 - (A r).marks 2) := by
      have hb_univ : (Finset.univ : Finset Bool) = {false, true} := by decide
      rw [hb_univ, Finset.sum_pair (by decide)]
      rfl
    rw [hexp6, hexp2]
    unfold NormalizedRuler.scope
    have h0 : (A r).marks 0 = 0 := (A r).zero_mark
    have h01 : (A r).marks 0 ≤ (A r).marks 1 := (A r).mono (by decide)
    have h12 : (A r).marks 1 ≤ (A r).marks 2 := (A r).mono (by decide)
    have h23 : (A r).marks 2 ≤ (A r).marks 3 := (A r).mono (by decide)
    change _ = 4 * (A r).marks 3
    omega
  have hpoly : 6 * n * (6 * n + 1) + 2 * n * (2 * n + 1) = 8 * (5 * n ^ 2 + n) := by ring
  omega

private def k4SmallSixPairs : Fin 6 → OrderedMarkPair 4
  | 0 => ⟨(0, 1), by decide⟩
  | 1 => ⟨(1, 2), by decide⟩
  | 2 => ⟨(2, 3), by decide⟩
  | 3 => ⟨(3, 4), by decide⟩
  | 4 => ⟨(0, 2), by decide⟩
  | 5 => ⟨(2, 4), by decide⟩

private theorem k4SmallSixPairs_injective : Function.Injective k4SmallSixPairs := by decide

/-- **Proposition 9 (Master Inequality) of Shehadeh et al. (*IEEE Trans. Inf. Theory* 2025)**:
every `(n, 4)`-DTS `A` satisfies `18 * n ^ 2 + 3 * n ≤ 2 * dtsSumOfLengths A`. -/
theorem two_mul_sumOfLengths_lower_bound_k4 {n : Nat} {A : Fin n → NormalizedRuler 4}
    (hdts : IsDifferenceTriangleSet A) :
    18 * n ^ 2 + 3 * n ≤ 2 * dtsSumOfLengths A := by
  have hinj_all : Function.Injective (dtsDiffAt A) := (dtsDiffAt_injective_iff A).2 hdts
  let SmallIdx := Fin n × Fin 6
  let toSmall : SmallIdx → DTSDiffIndex n 4 := fun (r, t) => (r, k4SmallSixPairs t)
  have htoSmall_inj : Function.Injective toSmall := by
    rintro ⟨r₁, t₁⟩ ⟨r₂, t₂⟩ h
    injection h with hr hp
    subst hr
    exact congrArg (fun x => (r₁, x)) (k4SmallSixPairs_injective hp)
  let fSmall : SmallIdx → Nat := fun x => dtsDiffAt A (toSmall x)
  have hfSmall_inj : Function.Injective fSmall := hinj_all.comp htoSmall_inj
  have hlow := two_mul_sum_distinct_pos hfSmall_inj (fun x => dtsDiffAt_pos A (toSmall x))
  have hcard : Fintype.card SmallIdx = 6 * n := by
    simp [SmallIdx, Fintype.card_prod, Fintype.card_fin]
    omega
  have hsum : (∑ x : SmallIdx, fSmall x) = 2 * dtsSumOfLengths A := by
    unfold dtsSumOfLengths
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hexp :
        (∑ t : Fin 6, fSmall (r, t)) =
          ((A r).marks 1 - (A r).marks 0) + ((A r).marks 2 - (A r).marks 1) +
          ((A r).marks 3 - (A r).marks 2) + ((A r).marks 4 - (A r).marks 3) +
          ((A r).marks 2 - (A r).marks 0) + ((A r).marks 4 - (A r).marks 2) := by
      simp only [Fin.sum_univ_succ, fSmall, toSmall, k4SmallSixPairs, dtsDiffAt]
      simp [Nat.add_assoc]
    rw [hexp]
    unfold NormalizedRuler.scope
    have h0 : (A r).marks 0 = 0 := (A r).zero_mark
    have h01 : (A r).marks 0 ≤ (A r).marks 1 := (A r).mono (by decide)
    have h12 : (A r).marks 1 ≤ (A r).marks 2 := (A r).mono (by decide)
    have h23 : (A r).marks 2 ≤ (A r).marks 3 := (A r).mono (by decide)
    have h34 : (A r).marks 3 ≤ (A r).marks 4 := (A r).mono (by decide)
    change _ = 2 * (A r).marks 4
    omega
  rw [hcard, hsum] at hlow
  have hpoly : 6 * n * (6 * n + 1) = 2 * (18 * n ^ 2 + 3 * n) := by ring
  omega

/-- **Even-`n` `k = 4` Sum-of-Lengths Bound**: for `n = 2 * q`, every `(n, 4)`-DTS satisfies
`9 * n ^ 2 + 3 * q ≤ dtsSumOfLengths A`. -/
theorem sumOfLengths_lower_bound_k4_even {n : Nat} {A : Fin n → NormalizedRuler 4}
    (heven : n % 2 = 0) (hdts : IsDifferenceTriangleSet A) :
    (18 * n ^ 2 + 3 * n) / 2 ≤ dtsSumOfLengths A := by
  have h := two_mul_sumOfLengths_lower_bound_k4 hdts
  omega

/-- **Odd-`n` `k = 4` Sum-of-Lengths Bound**: for odd `n` (`n % 2 = 1`), integrality of
`dtsSumOfLengths A` strengthens Proposition 9 by `+ 1/2`, yielding
`(18 * n ^ 2 + 3 * n + 1) / 2 ≤ dtsSumOfLengths A` (e.g. `743 ≤ dtsSumOfLengths A` at `n = 9`). -/
theorem sumOfLengths_lower_bound_k4_odd {n : Nat} {A : Fin n → NormalizedRuler 4}
    (hodd : n % 2 = 1) (hdts : IsDifferenceTriangleSet A) :
    (18 * n ^ 2 + 3 * n + 1) / 2 ≤ dtsSumOfLengths A := by
  have h := two_mul_sumOfLengths_lower_bound_k4 hdts
  let q := n / 2
  have hnq : n = 2 * q + 1 := by omega
  have hpar2 : 18 * n ^ 2 + 3 * n = 2 * (36 * q ^ 2 + 39 * q + 10) + 1 := by
    rw [hnq]
    ring
  rw [hpar2] at h ⊢
  omega

private def k5AllPairs : Fin 15 → OrderedMarkPair 5
  | 0 => ⟨(0, 1), by decide⟩
  | 1 => ⟨(0, 2), by decide⟩
  | 2 => ⟨(0, 3), by decide⟩
  | 3 => ⟨(0, 4), by decide⟩
  | 4 => ⟨(0, 5), by decide⟩
  | 5 => ⟨(1, 2), by decide⟩
  | 6 => ⟨(1, 3), by decide⟩
  | 7 => ⟨(1, 4), by decide⟩
  | 8 => ⟨(1, 5), by decide⟩
  | 9 => ⟨(2, 3), by decide⟩
  | 10 => ⟨(2, 4), by decide⟩
  | 11 => ⟨(2, 5), by decide⟩
  | 12 => ⟨(3, 4), by decide⟩
  | 13 => ⟨(3, 5), by decide⟩
  | 14 => ⟨(4, 5), by decide⟩

private theorem k5AllPairs_injective : Function.Injective k5AllPairs := by decide

private def k5OuterTwo : Fin 2 → OrderedMarkPair 5
  | 0 => ⟨(0, 1), by decide⟩
  | 1 => ⟨(4, 5), by decide⟩

private theorem k5OuterTwo_injective : Function.Injective k5OuterTwo := by decide

private def k5NonCentralFour : Fin 4 → OrderedMarkPair 5
  | 0 => ⟨(0, 1), by decide⟩
  | 1 => ⟨(1, 2), by decide⟩
  | 2 => ⟨(3, 4), by decide⟩
  | 3 => ⟨(4, 5), by decide⟩

private theorem k5NonCentralFour_injective : Function.Injective k5NonCentralFour := by decide

/-- **Universal `k = 5` Sum-of-Lengths Lower Bound**: every `(n, 5)`-DTS `A` satisfies
`253 * n ^ 2 + 25 * n ≤ 18 * dtsSumOfLengths A`. -/
theorem sumOfLengths_lower_bound_k5 {n : Nat} {A : Fin n → NormalizedRuler 5}
    (hdts : IsDifferenceTriangleSet A) :
    253 * n ^ 2 + 25 * n ≤ 18 * dtsSumOfLengths A := by
  have hinj_all : Function.Injective (dtsDiffAt A) := (dtsDiffAt_injective_iff A).2 hdts
  -- 1) All `15 n` differences
  have hall := two_mul_sum_distinct_pos hinj_all (dtsDiffAt_pos A)
  rw [card_dtsDiffIndex] at hall
  have hc15 : dtsDifferenceCount n 5 = 15 * n := by unfold dtsDifferenceCount; omega
  rw [hc15] at hall
  -- 2) `2 n` outer gaps `(0, 1), (4, 5)`
  let Idx2 := Fin n × Fin 2
  let to2 : Idx2 → DTSDiffIndex n 5 := fun (r, t) => (r, k5OuterTwo t)
  have hto2_inj : Function.Injective to2 := by
    rintro ⟨r₁, t₁⟩ ⟨r₂, t₂⟩ h
    injection h with hr hp; subst hr
    exact congrArg (fun x => (r₁, x)) (k5OuterTwo_injective hp)
  let f2 : Idx2 → Nat := fun x => dtsDiffAt A (to2 x)
  have hf2_inj : Function.Injective f2 := hinj_all.comp hto2_inj
  have hlow2 := two_mul_sum_distinct_pos hf2_inj (fun x => dtsDiffAt_pos A (to2 x))
  have hc2 : Fintype.card Idx2 = 2 * n := by simp [Idx2, Fintype.card_prod, Fintype.card_fin]; omega
  rw [hc2] at hlow2
  -- 3) `4 n` non-central gaps `(0, 1), (1, 2), (3, 4), (4, 5)`
  let Idx4 := Fin n × Fin 4
  let to4 : Idx4 → DTSDiffIndex n 5 := fun (r, t) => (r, k5NonCentralFour t)
  have hto4_inj : Function.Injective to4 := by
    rintro ⟨r₁, t₁⟩ ⟨r₂, t₂⟩ h
    injection h with hr hp; subst hr
    exact congrArg (fun x => (r₁, x)) (k5NonCentralFour_injective hp)
  let f4 : Idx4 → Nat := fun x => dtsDiffAt A (to4 x)
  have hf4_inj : Function.Injective f4 := hinj_all.comp hto4_inj
  have hlow4 := two_mul_sum_distinct_pos hf4_inj (fun x => dtsDiffAt_pos A (to4 x))
  have hc4 : Fintype.card Idx4 = 4 * n := by simp [Idx4, Fintype.card_prod, Fintype.card_fin]; omega
  rw [hc4] at hlow4
  -- 4) Exact ruler decomposition: `sum_15 + 3 * sum_2 + sum_4 = 9 * S(A)`
  have hbij15 : Function.Bijective k5AllPairs :=
    (Fintype.bijective_iff_injective_and_card k5AllPairs).2
      ⟨k5AllPairs_injective, by rw [Fintype.card_fin, card_orderedMarkPair]⟩
  let e15 := Equiv.ofBijective k5AllPairs hbij15
  have hruler_id :
      (∑ idx : DTSDiffIndex n 5, dtsDiffAt A idx) +
        3 * (∑ x : Idx2, f2 x) +
        (∑ x : Idx4, f4 x) = 9 * dtsSumOfLengths A := by
    unfold dtsSumOfLengths
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Equiv.sum_comp e15]
    have hexp15 :
        (∑ t : Fin 15, dtsDiffAt A (r, e15 t)) =
          ((A r).marks 1 - (A r).marks 0) + ((A r).marks 2 - (A r).marks 0) +
          ((A r).marks 3 - (A r).marks 0) + ((A r).marks 4 - (A r).marks 0) +
          ((A r).marks 5 - (A r).marks 0) + ((A r).marks 2 - (A r).marks 1) +
          ((A r).marks 3 - (A r).marks 1) + ((A r).marks 4 - (A r).marks 1) +
          ((A r).marks 5 - (A r).marks 1) + ((A r).marks 3 - (A r).marks 2) +
          ((A r).marks 4 - (A r).marks 2) + ((A r).marks 5 - (A r).marks 2) +
          ((A r).marks 4 - (A r).marks 3) + ((A r).marks 5 - (A r).marks 3) +
          ((A r).marks 5 - (A r).marks 4) := by
      simp only [Fin.sum_univ_succ, e15, Equiv.ofBijective_apply, k5AllPairs, dtsDiffAt]
      simp [Nat.add_assoc]
    have hexp2 :
        (∑ t : Fin 2, f2 (r, t)) =
          ((A r).marks 1 - (A r).marks 0) + ((A r).marks 5 - (A r).marks 4) := by
      simp only [Fin.sum_univ_succ, f2, to2, k5OuterTwo, dtsDiffAt]
      simp
    have hexp4 :
        (∑ t : Fin 4, f4 (r, t)) =
          ((A r).marks 1 - (A r).marks 0) + ((A r).marks 2 - (A r).marks 1) +
          ((A r).marks 4 - (A r).marks 3) + ((A r).marks 5 - (A r).marks 4) := by
      simp only [Fin.sum_univ_succ, f4, to4, k5NonCentralFour, dtsDiffAt]
      simp [Nat.add_assoc]
    rw [hexp15, hexp2, hexp4]
    unfold NormalizedRuler.scope
    have h0 : (A r).marks 0 = 0 := (A r).zero_mark
    have h01 : (A r).marks 0 ≤ (A r).marks 1 := (A r).mono (by decide)
    have h12 : (A r).marks 1 ≤ (A r).marks 2 := (A r).mono (by decide)
    have h23 : (A r).marks 2 ≤ (A r).marks 3 := (A r).mono (by decide)
    have h34 : (A r).marks 3 ≤ (A r).marks 4 := (A r).mono (by decide)
    have h45 : (A r).marks 4 ≤ (A r).marks 5 := (A r).mono (by decide)
    change _ = 9 * (A r).marks 5
    omega
  have hpoly :
      15 * n * (15 * n + 1) + 3 * (2 * n * (2 * n + 1)) + 4 * n * (4 * n + 1) =
        253 * n ^ 2 + 25 * n := by ring
  omega

end TruthMines.DifferenceTriangleSets
