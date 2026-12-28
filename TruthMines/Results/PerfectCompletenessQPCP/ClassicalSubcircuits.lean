module

public import TruthMines.Results.PerfectCompletenessQPCP.CircuitLayout

/-!
# Exact Classical & Diagonal Semantics of Template Subcircuits

Proves the exact computational-basis and diagonal-reflection specifications for every reversible
and controlled-reflection subcircuit inside `selectTemplate` and `verifyTemplate`:

1. **Multi-Target Bennett Uncomputation (`runClassicalCircuit_compute_multiCopy_uncompute`)**:
   Whenever a forward scratch circuit `C_comp` is wire-disjoint from a target wire set `isTarg`
   and `C_copy` modifies only wires in `isTarg`, `C_comp ++ C_copy ++ C_comp.reverse` preserves
   `C_copy (C_comp y)` on `isTarg` and restores every non-target wire identically to `y`.
2. **Deduplication-and-Padding Theorem (`runClassicalCircuit_dedupPadCircuit`)**:
   Under `M ≤ 2 ^ L`, starting from any computational-basis state in which `selNAQueryWire` and the
   deduplication scratch block `[offDedup, offEstDummy)` are initialized to `false` and all `R * q`
   sampled `L`-bit path entries decode to `< M`, `dedupPadCircuit` writes `q' = min (R * q) M`
   pairwise-distinct indices `< M` into `selNAQueryWire` covering every sampled index across all `R`
   rounds, while leaving every wire outside `selNAQueryWire` equal to its input value (restoring all
   deduplication scratch wires to `false` and preserving `selPathWire`).
3. **Threshold Schedule, Proof Multiplexer, Controlled Reflections, and `ctrlScratch` Isolation**:
   Exact semantics for `estScheduleComputeCircuit`, `routeSwapCircuit`, `ctrlReflRejCircuit`,
   `ctrlReflInCircuit`, `recordRoundFlagCircuit`, `finalOutCircuit`, and wire-disjointness of
   `selectTemplate` and `verifyTemplate` from `selCtrlScratchWire`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.PerfectCompletenessQPCP

open scoped BigOperators Matrix Kronecker ComplexOrder

/-! ## 1. Multi-Target Bennett Compute–Copy–Uncompute Theorem -/

theorem stepDisjointWire_flatMap {α : Type*} {q L w N : ℕ}
    (l : List α) (f : α → TemplateCircuit q L w N) (z : Fin N)
    (hf : ∀ a ∈ l, ∀ g ∈ f a, stepDisjointWire g z) :
    ∀ g ∈ l.flatMap f, stepDisjointWire g z := by
  intro g hg
  rcases List.mem_flatMap.mp hg with ⟨a, ha, hga⟩
  exact hf a ha g hga

theorem stepDisjointWire_append {q L w N : ℕ}
    {C₁ C₂ : TemplateCircuit q L w N} {z : Fin N}
    (h₁ : ∀ g ∈ C₁, stepDisjointWire g z) (h₂ : ∀ g ∈ C₂, stepDisjointWire g z) :
    ∀ g ∈ C₁ ++ C₂, stepDisjointWire g z := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact h₁ g h
  · exact h₂ g h

theorem stepDisjointWire_reverse {q L w N : ℕ}
    {C : TemplateCircuit q L w N} {z : Fin N}
    (h : ∀ g ∈ C, stepDisjointWire g z) :
    ∀ g ∈ C.reverse, stepDisjointWire g z :=
  fun g hg => h g (List.mem_reverse.mp hg)

theorem stepTargetWire_ne_of_disjoint {q L w N : ℕ}
    {g : TemplateStep q L w N} {z : Fin N} (h : stepDisjointWire g z) :
    stepTargetWire g ≠ some z := by
  cases g <;> simp [stepTargetWire, stepDisjointWire] at h ⊢
  · exact fun heq => h heq.symm
  · exact fun heq => h.2 heq.symm
  · exact fun heq => h.2.2 heq.symm

/-- Multi-wire generalization of `runClassicalCircuit_compute_copy_uncompute`: if `C_comp` is
disjoint from every wire satisfying `isTarg`, and `C_copy` leaves every wire outside `isTarg`
unchanged, then `C_comp ++ C_copy ++ C_comp.reverse` writes `(C_copy (C_comp y)) z` on `isTarg z`
and restores `y z` on `¬ isTarg z`. -/
theorem runClassicalCircuit_compute_multiCopy_uncompute {q L w N : ℕ}
    (C_comp C_copy : TemplateCircuit q L w N)
    (isTarg : Fin N → Prop) [DecidablePred isTarg]
    (hdisj : ∀ z : Fin N, isTarg z → ∀ g ∈ C_comp, stepDisjointWire g z)
    (hcopy : ∀ (u : QubitBasis N) (z : Fin N), ¬ isTarg z → runClassicalCircuit C_copy u z = u z)
    (y : QubitBasis N) :
    runClassicalCircuit (C_comp ++ C_copy ++ C_comp.reverse) y =
      fun z =>
        if isTarg z then
          runClassicalCircuit C_copy (runClassicalCircuit C_comp y) z
        else
          y z := by
  set y₁ := runClassicalCircuit C_comp y
  set y₂ := runClassicalCircuit C_copy y₁
  have hrev_diff : ∀ (n : ℕ) (v : QubitBasis N),
      (Finset.univ.filter fun z : Fin N => v z ≠ y₁ z).card = n →
      (∀ z : Fin N, ¬ isTarg z → v z = y₁ z) →
      runClassicalCircuit C_comp.reverse v =
        fun z => if isTarg z then v z else runClassicalCircuit C_comp.reverse y₁ z := by
    intro n
    induction n with
    | zero =>
        intro v hcard _
        have hveq : v = y₁ := by
          funext z
          by_contra hne
          have hmem : z ∈ Finset.univ.filter (fun w : Fin N => v w ≠ y₁ w) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ z, hne⟩
          have hpos : 0 < (Finset.univ.filter (fun w : Fin N => v w ≠ y₁ w)).card :=
            Finset.card_pos.mpr ⟨z, hmem⟩
          omega
        subst hveq
        funext z
        by_cases hz : isTarg z
        · simp only [hz, ↓reduceIte]
          exact runClassicalCircuit_untouched C_comp.reverse z
            (fun g hg => stepTargetWire_ne_of_disjoint
              (stepDisjointWire_reverse (hdisj z hz) g hg)) y₁
        · simp [hz]
    | succ m ih =>
        intro v hcard hv_out
        have hne_empty : (Finset.univ.filter fun z : Fin N => v z ≠ y₁ z).Nonempty :=
          Finset.card_pos.mp (by omega)
        obtain ⟨z₀, hz₀_mem⟩ := hne_empty
        have hz₀_ne : v z₀ ≠ y₁ z₀ := (Finset.mem_filter.mp hz₀_mem).2
        have hz₀_targ : isTarg z₀ := by
          by_contra hnot
          exact hz₀_ne (hv_out z₀ hnot)
        let v' : QubitBasis N := updateWire v z₀ (y₁ z₀)
        have hv_upd : v = updateWire v' z₀ (v z₀) := by
          funext z
          by_cases hzz : z = z₀
          · subst hzz; simp [v', updateWire]
          · simp [v', updateWire, hzz]
        have hfilter_eq :
            (Finset.univ.filter fun z : Fin N => v' z ≠ y₁ z) =
              (Finset.univ.filter fun z : Fin N => v z ≠ y₁ z).erase z₀ := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
          by_cases hzz : z = z₀
          · subst hzz; simp [v', updateWire]
          · simp [v', updateWire, hzz]
        have hcard' : (Finset.univ.filter fun z : Fin N => v' z ≠ y₁ z).card = m := by
          rw [hfilter_eq, Finset.card_erase_of_mem hz₀_mem, hcard]
          omega
        have hv'_out : ∀ z : Fin N, ¬ isTarg z → v' z = y₁ z := by
          intro z hnot
          have hzz : z ≠ z₀ := fun h => hnot (h ▸ hz₀_targ)
          simp [v', updateWire, hzz, hv_out z hnot]
        have hcomm := runClassicalCircuit_updateWire_comm C_comp.reverse z₀
          (stepDisjointWire_reverse (hdisj z₀ hz₀_targ)) v' (v z₀)
        rw [hv_upd, hcomm, ih v' hcard' hv'_out]
        funext z
        by_cases hzz : z = z₀
        · subst hzz; simp [updateWire, hz₀_targ]
        · simp [updateWire, hzz]
  rw [runClassicalCircuit_append, runClassicalCircuit_append]
  change runClassicalCircuit C_comp.reverse y₂ = _
  rw [hrev_diff _ y₂ rfl (fun z hz => hcopy y₁ z hz), runClassicalCircuit_reverse C_comp y]

/-! ## 2. Helper Lemmas on `eqBitBlockCircuit` Disjointness & Sequential Prefix Evaluation -/

theorem stepDisjointWire_eqBitBlockCircuit {q L w N K : ℕ}
    (a b : Fin K → Fin N) (scr : Fin (2 * K + 1) ↪ Fin N) (outWire : Fin N)
    (ha_scr : ∀ i s, a i ≠ scr s) (hb_scr : ∀ i s, b i ≠ scr s)
    (ha_out : ∀ i, a i ≠ outWire) (hb_out : ∀ i, b i ≠ outWire)
    (hscr_out : ∀ s, scr s ≠ outWire)
    (z : Fin N) (hza : ∀ i, z ≠ a i) (hzb : ∀ i, z ≠ b i)
    (hzscr : ∀ s, z ≠ scr s) (hzout : z ≠ outWire) :
    ∀ g ∈ (eqBitBlockCircuit a b scr outWire ha_scr hb_scr ha_out hb_out hscr_out :
      TemplateCircuit q L w N), stepDisjointWire g z := by
  unfold eqBitBlockCircuit
  dsimp only
  have hxnor : ∀ g ∈ ((List.finRange K).flatMap fun i : Fin K =>
      ([.pauliX (scr ⟨i.val, by omega⟩),
        .cnot (a i) (scr ⟨i.val, by omega⟩) (ha_scr i ⟨i.val, by omega⟩),
        .cnot (b i) (scr ⟨i.val, by omega⟩) (hb_scr i ⟨i.val, by omega⟩)] :
        TemplateCircuit q L w N)), stepDisjointWire g z :=
    stepDisjointWire_flatMap _ _ z fun i _ g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact hzscr _
      · exact ⟨hza i, hzscr _⟩
      · exact ⟨hzb i, hzscr _⟩
  let d (i : Fin K) : Fin N := scr ⟨i.val, by omega⟩
  let acc : Fin (K + 1) ↪ Fin N :=
    ⟨fun s => scr ⟨K + s.val, by omega⟩, fun s₁ s₂ h => by
      have h1 : K + s₁.val = K + s₂.val := congrArg Fin.val (scr.injective h)
      exact Fin.ext (by omega)⟩
  have hd_acc : ∀ (i : Fin K) (s : Fin (K + 1)), d i ≠ acc s := fun i s h => by
    have h1 : i.val = K + s.val := congrArg Fin.val (scr.injective h)
    omega
  have hpm := stepDisjointWire_prefixMatchCircuit (q := q) (L := L) (w := w)
    d (fun _ => true) acc hd_acc z (fun _ => hzscr _) (fun _ => hzscr _)
  have hcomp := stepDisjointWire_append hxnor hpm
  refine stepDisjointWire_append (stepDisjointWire_append hcomp ?_) (stepDisjointWire_reverse hcomp)
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  exact ⟨hzscr _, hzout⟩

/-! ## 3. Pure Combinatorial Specification of First-Occurrence Deduplication -/

/-- Pure mathematical specification of first-occurrence deduplication on `C` `L`-bit candidates:
`isFirstOcc cand i` holds iff `cand i` differs from `cand j` for every `j < i`. -/
def isFirstOcc {C L : ℕ} (cand : Fin C → QubitBasis L) (i : Fin C) : Bool :=
  decide (∀ j : Fin C, j.val < i.val → cand i ≠ cand j)

/-- Cumulative count of first-occurrence indices strictly before `m ≤ C`. -/
def uniquePrefixCount {C L : ℕ} (cand : Fin C → QubitBasis L) (m : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin C => i.val < m ∧ isFirstOcc cand i = true).card

lemma uniquePrefixCount_zero {C L : ℕ} (cand : Fin C → QubitBasis L) :
    uniquePrefixCount cand 0 = 0 := by
  unfold uniquePrefixCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _; simp

lemma uniquePrefixCount_succ {C L : ℕ} (cand : Fin C → QubitBasis L) (i : Fin C) :
    uniquePrefixCount cand (i.val + 1) =
      uniquePrefixCount cand i.val + if isFirstOcc cand i then 1 else 0 := by
  unfold uniquePrefixCount
  let S₀ := Finset.univ.filter fun k : Fin C => k.val < i.val ∧ isFirstOcc cand k = true
  let S₁ := Finset.univ.filter fun k : Fin C => k.val < i.val + 1 ∧ isFirstOcc cand k = true
  change S₁.card = S₀.card + if isFirstOcc cand i then 1 else 0
  have hi_not : i ∉ S₀ := by simp [S₀]
  cases hfo : isFirstOcc cand i
  · have heq : S₁ = S₀ := by
      ext k; simp only [S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hk⟩
        refine ⟨?_, hk⟩
        by_contra hge
        have hki : k = i := Fin.ext (by omega)
        rw [hki, hfo] at hk; exact Bool.noConfusion hk
      · rintro ⟨hlt, hk⟩; exact ⟨Nat.lt_succ_of_lt hlt, hk⟩
    rw [heq]; simp
  · have heq : S₁ = insert i S₀ := by
      ext k; simp only [S₁, S₀, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hk⟩
        by_cases hlt' : k.val < i.val
        · exact Or.inr ⟨hlt', hk⟩
        · exact Or.inl (Fin.ext (by omega))
      · rintro (rfl | ⟨hlt, hk⟩)
        · exact ⟨Nat.lt_succ_self _, hfo⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hk⟩
    rw [heq, Finset.card_insert_of_notMem hi_not]; simp

lemma uniquePrefixCount_mono {C L : ℕ} (cand : Fin C → QubitBasis L) {m₁ m₂ : ℕ}
    (hle : m₁ ≤ m₂) : uniquePrefixCount cand m₁ ≤ uniquePrefixCount cand m₂ := by
  unfold uniquePrefixCount
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨Nat.lt_of_lt_of_le hi.1 hle, hi.2⟩

lemma uniquePrefixCount_unique_slot {C L : ℕ} (cand : Fin C → QubitBasis L)
    {i₁ i₂ : Fin C} {a : ℕ}
    (h₁ : isFirstOcc cand i₁ = true ∧ uniquePrefixCount cand i₁.val = a)
    (h₂ : isFirstOcc cand i₂ = true ∧ uniquePrefixCount cand i₂.val = a) :
    i₁ = i₂ := by
  by_contra hne
  rcases Nat.lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
  · have hsucc := uniquePrefixCount_succ cand i₁
    simp only [h₁.1, ↓reduceIte, h₁.2] at hsucc
    have hle := uniquePrefixCount_mono cand (Nat.succ_le_of_lt hlt)
    rw [hsucc, h₂.2] at hle; omega
  · exact hne (Fin.ext heq)
  · have hsucc := uniquePrefixCount_succ cand i₂
    simp only [h₂.1, ↓reduceIte, h₂.2] at hsucc
    have hle := uniquePrefixCount_mono cand (Nat.succ_le_of_lt hgt)
    rw [hsucc, h₁.2] at hle; omega

lemma exists_firstOcc_eq {C L : ℕ} (cand : Fin C → QubitBasis L) (idx : Fin C) :
    ∃ i : Fin C, i.val ≤ idx.val ∧ isFirstOcc cand i = true ∧ cand i = cand idx := by
  -- Well-founded induction on `idx.val`.
  suffices h : ∀ (n : ℕ) (idx : Fin C), idx.val = n →
      ∃ i : Fin C, i.val ≤ idx.val ∧ isFirstOcc cand i = true ∧ cand i = cand idx from
    h idx.val idx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro idx hval
      by_cases hfo : isFirstOcc cand idx = true
      · exact ⟨idx, le_refl _, hfo, rfl⟩
      · have hnot : ¬ (∀ j : Fin C, j.val < idx.val → cand idx ≠ cand j) := by
          intro hall; exact hfo (decide_eq_true hall)
        push Not at hnot
        obtain ⟨j, hj_lt, hj_eq⟩ := hnot
        obtain ⟨i, hi_le, hi_fo, hi_eq⟩ := ih j.val (hval ▸ hj_lt) j rfl
        exact ⟨i, le_trans hi_le (le_of_lt hj_lt), hi_fo, hi_eq.trans hj_eq.symm⟩

lemma exists_slot_of_lt_total {C L : ℕ} (cand : Fin C → QubitBasis L) {a : ℕ}
    (ha : a < uniquePrefixCount cand C) :
    ∃ i : Fin C, isFirstOcc cand i = true ∧ uniquePrefixCount cand i.val = a := by
  -- Find smallest `m ≤ C` with `a < uniquePrefixCount cand m`; its predecessor `m - 1` works.
  suffices h : ∀ m : ℕ, m ≤ C → a < uniquePrefixCount cand m →
      ∃ i : Fin C, isFirstOcc cand i = true ∧ uniquePrefixCount cand i.val = a from
    h C (le_refl C) ha
  intro m
  induction m with
  | zero =>
      intro _ hlt
      rw [uniquePrefixCount_zero] at hlt
      omega
  | succ k ih =>
      intro hkC hlt
      by_cases hltk : a < uniquePrefixCount cand k
      · exact ih (Nat.le_of_lt hkC) hltk
      · let ik : Fin C := ⟨k, hkC⟩
        have hsucc := uniquePrefixCount_succ cand ik
        change uniquePrefixCount cand (k + 1) =
          uniquePrefixCount cand k + if isFirstOcc cand ik then 1 else 0 at hsucc
        cases hfo : isFirstOcc cand ik
        · simp only [hfo, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsucc
          rw [hsucc] at hlt
          exact False.elim (hltk hlt)
        · simp only [hfo, ↓reduceIte] at hsucc
          have heq : uniquePrefixCount cand k = a := by omega
          exact ⟨ik, hfo, heq⟩

lemma uniquePrefixCount_total_ge_M {M q R L : ℕ} (hML : M ≤ 2 ^ L)
    (cand : Fin (dedupCandCount M q R) → QubitBasis L)
    (hpad : ∀ m : Fin M, cand ⟨R * q + m.val, by unfold dedupCandCount; omega⟩ =
      natToBitVec L m.val) :
    M ≤ uniquePrefixCount cand (dedupCandCount M q R) := by
  -- Map each `m : Fin M` to its first occurrence `i_m` with `cand i_m = natToBitVec L m.val`.
  let S := Finset.univ.filter fun i : Fin (dedupCandCount M q R) =>
    i.val < dedupCandCount M q R ∧ isFirstOcc cand i = true
  change M ≤ S.card
  have hex : ∀ m : Fin M, ∃ i ∈ S, cand i = natToBitVec L m.val := by
    intro m
    let idx : Fin (dedupCandCount M q R) := ⟨R * q + m.val, by unfold dedupCandCount; omega⟩
    obtain ⟨i, _, hfo, heq⟩ := exists_firstOcc_eq cand idx
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, i.isLt, hfo⟩, heq.trans (hpad m)⟩
  choose f hf_mem hf_val using hex
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ hfm
    have hv : cand (f m₁) = cand (f m₂) := congrArg cand hfm
    rw [hf_val m₁, hf_val m₂] at hv
    have hnat := congrArg bitVecToNat hv
    rw [bitVecToNat_natToBitVec (Nat.lt_of_lt_of_le m₁.isLt hML),
        bitVecToNat_natToBitVec (Nat.lt_of_lt_of_le m₂.isLt hML)] at hnat
    exact Fin.ext hnat
  have hcard : (Finset.univ : Finset (Fin M)).card ≤ S.card :=
    Finset.card_le_card_of_injOn f (fun m _ => hf_mem m) (fun _ _ _ _ h => hf_inj h)
  simpa using hcard

lemma uniquePrefixCount_lt_compiledQueryCount {M q R L : ℕ}
    (cand : Fin (dedupCandCount M q R) → QubitBasis L)
    (hvalid : ∀ i : Fin (dedupCandCount M q R), bitVecToNat (cand i) < M)
    (i : Fin (dedupCandCount M q R)) (hi_lt : i.val < R * q)
    (hfo : isFirstOcc cand i = true) :
    uniquePrefixCount cand i.val < compiledQueryCount M q R := by
  unfold compiledQueryCount
  refine Nat.lt_min.mpr ⟨?_, ?_⟩
  · -- `uniquePrefixCount cand i.val ≤ i.val < R * q`.
    let S := Finset.univ.filter fun k : Fin (dedupCandCount M q R) =>
      k.val < i.val ∧ isFirstOcc cand k = true
    have hle_i : S.card ≤ (Finset.range i.val).card :=
      Finset.card_le_card_of_injOn Fin.val
        (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2.1)
        (fun _ _ _ _ h => Fin.ext h)
    rw [Finset.card_range] at hle_i
    exact Nat.lt_of_le_of_lt hle_i hi_lt
  · -- `uniquePrefixCount cand (i.val + 1) ≤ M` by injectivity of `bitVecToNat ∘ cand` on first occurrences!
    let S₁ := Finset.univ.filter fun k : Fin (dedupCandCount M q R) =>
      k.val < i.val + 1 ∧ isFirstOcc cand k = true
    have hle_M : S₁.card ≤ (Finset.range M).card := by
      refine Finset.card_le_card_of_injOn (fun k => bitVecToNat (cand k))
        (fun k _ => Finset.mem_range.mpr (hvalid k)) ?_
      intro k₁ hk₁ k₂ hk₂ heq
      have hcand_eq : cand k₁ = cand k₂ := bitVecToNat_injective heq
      have hfo₁ : isFirstOcc cand k₁ = true := (Finset.mem_filter.mp hk₁).2.2
      have hfo₂ : isFirstOcc cand k₂ = true := (Finset.mem_filter.mp hk₂).2.2
      by_contra hne
      rcases Nat.lt_trichotomy k₁.val k₂.val with hlt | hv | hgt
      · have hall := of_decide_eq_true hfo₂
        exact hall k₁ hlt hcand_eq.symm
      · exact hne (Fin.ext hv)
      · have hall := of_decide_eq_true hfo₁
        exact hall k₂ hgt hcand_eq
    rw [Finset.card_range] at hle_M
    have hsucc := uniquePrefixCount_succ cand i
    simp only [hfo, ↓reduceIte] at hsucc
    change uniquePrefixCount cand (i.val + 1) ≤ M at hle_M
    omega

/-! ## 4. Reusable Loop Induction Principles for `List.finRange` Subcircuits -/

/-- Prefix-invariant induction principle for `(List.finRange K).flatMap stepFn`. -/
theorem runClassicalCircuit_finRange_flatMap_inv {q L w N K : ℕ}
    (stepFn : Fin K → TemplateCircuit q L w N)
    (Inv : ℕ → QubitBasis N → Prop)
    (y : QubitBasis N) (h0 : Inv 0 y)
    (hstep : ∀ (k : ℕ) (hk : k < K) (st : QubitBasis N),
      Inv k st → Inv (k + 1) (runClassicalCircuit (stepFn ⟨k, hk⟩) st)) :
    Inv K (runClassicalCircuit ((List.finRange K).flatMap stepFn) y) := by
  suffices hpref : ∀ (m : ℕ) (_ : m ≤ K),
      Inv m (runClassicalCircuit (((List.finRange K).take m).flatMap stepFn) y) by
    have hfull := hpref K (le_refl K)
    rwa [List.take_of_length_le (by simp)] at hfull
  intro m hm
  induction m with
  | zero =>
      simpa only [List.take_zero, List.flatMap_nil, runClassicalCircuit_nil] using h0
  | succ k ih =>
      have hk : k < K := Nat.lt_of_succ_le hm
      have hlen : k < (List.finRange K).length := by simp [hk]
      have hget : (List.finRange K)[k] = ⟨k, hk⟩ := by simp
      have htake : (List.finRange K).take (k + 1) = (List.finRange K).take k ++ [⟨k, hk⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlen, hget]; rfl
      simp only [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, runClassicalCircuit_append]
      exact hstep k hk _ (ih (Nat.le_of_lt hk))

/-- Pointwise coordinate-assignment loop lemma: if `stepFn i` updates `targ i` to `valFn i`
whenever all non-`targ` wires still agree with `y` and `targ i` still equals `y (targ i)`, then
`(List.finRange K).flatMap stepFn` assigns every `targ k` to `valFn k` and leaves all other wires
equal to `y`. -/
theorem runClassicalCircuit_finRange_pointwise {q L w N K : ℕ}
    (stepFn : Fin K → TemplateCircuit q L w N)
    (targ : Fin K → Fin N) (htarg : Function.Injective targ)
    (valFn : Fin K → Bool) (y : QubitBasis N)
    (hstep : ∀ (i : Fin K) (st : QubitBasis N),
      (∀ z : Fin N, (∀ k : Fin K, z ≠ targ k) → st z = y z) →
      st (targ i) = y (targ i) →
      runClassicalCircuit (stepFn i) st = updateWire st (targ i) (valFn i)) :
    (∀ z : Fin N, (∀ k : Fin K, z ≠ targ k) →
      runClassicalCircuit ((List.finRange K).flatMap stepFn) y z = y z) ∧
    (∀ k : Fin K,
      runClassicalCircuit ((List.finRange K).flatMap stepFn) y (targ k) = valFn k) := by
  have hfull := runClassicalCircuit_finRange_flatMap_inv stepFn
    (fun m st =>
      (∀ z : Fin N, (∀ k : Fin K, z ≠ targ k) → st z = y z) ∧
      (∀ k : Fin K, st (targ k) = if k.val < m then valFn k else y (targ k)))
    y
    ⟨fun _ _ => rfl, fun k => by simp⟩
    (fun k hk st ⟨hst_o, hst_t⟩ => by
      let ik : Fin K := ⟨k, hk⟩
      have hst_ik : st (targ ik) = y (targ ik) := by
        rw [hst_t ik]; simp [ik]
      rw [hstep ik st hst_o hst_ik]
      refine ⟨fun z hz => by simp [updateWire, hz ik, hst_o z hz], fun j => ?_⟩
      by_cases hj : j = ik
      · subst hj; simp [updateWire, ik]
      · have hne : targ j ≠ targ ik := fun h => hj (htarg h)
        simp only [updateWire, hne, ↓reduceIte, hst_t j]
        have hiff : j.val < k ↔ j.val < k + 1 := by
          have hjv : j.val ≠ k := fun h => hj (Fin.ext h)
          omega
        by_cases hlt : j.val < k
        · simp [hlt, hiff.mp hlt]
        · have hlt' : ¬ (j.val < k + 1) := fun h => hlt (hiff.mpr h)
          simp [hlt, hlt'])
  exact ⟨hfull.1, fun k => by rw [hfull.2 k]; simp [k.isLt]⟩

lemma list_map_eq_flatMap_singleton {α β : Type*} (l : List α) (f : α → β) :
    l.map f = l.flatMap (fun a => [f a]) := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [ih]

/-! ## 5. Classical Semantics of `dedupPadCircuit` -/

section DedupSemantics

variable (M q w L R T : ℕ)

theorem isClassicalCircuit_dedupComputeCircuit :
    IsClassicalCircuit (dedupComputeCircuit M q w L R T) := by
  unfold dedupComputeCircuit
  refine isClassicalCircuit_append (isClassicalCircuit_append
    (isClassicalCircuit_append (isClassicalCircuit_append ?_ ?_) ?_) ?_) ?_
  · -- dedupCandPrepCircuit
    unfold dedupCandPrepCircuit
    refine isClassicalCircuit_append
      (isClassicalCircuit_flatMap _ _ fun r _ =>
        isClassicalCircuit_flatMap _ _ fun s _ => by
          intro g hg; rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; rfl)
      (isClassicalCircuit_flatMap _ _ fun m _ =>
        isClassicalCircuit_flatMap _ _ fun bit _ => by
          by_cases hb : (natToBitVec L m.val) bit
          · simp only [hb, ↓reduceIte]
            intro g hg; simp only [List.mem_singleton] at hg; subst hg; rfl
          · simp only [hb, Bool.false_eq_true, ↓reduceIte]
            exact isClassicalCircuit_nil)
  · -- dedupDupPairCircuit
    unfold dedupDupPairCircuit
    refine isClassicalCircuit_flatMap _ _ fun i _ =>
      isClassicalCircuit_flatMap _ _ fun j _ => ?_
    by_cases hji : j.val < i.val
    · simp only [hji, ↓reduceDIte]
      exact isClassicalCircuit_eqBitBlockCircuit _ _ _ _ _ _ _ _ _
    · simp only [hji, ↓reduceDIte]; exact isClassicalCircuit_nil
  · -- dedupIsUniqueCircuit
    unfold dedupIsUniqueCircuit
    refine isClassicalCircuit_flatMap _ _ fun i _ => ?_
    have hpm := isClassicalCircuit_prefixMatchCircuit
      (q := q) (L := L) (w := w)
      (fun j : Fin (dedupCandCount M q R) => selDupPairWire M q w L R T i j)
      (fun _ => false) (selPrefScrCEmb M q w L R T)
      (fun _ s => show _ ≠ selPrefScrCWire M q w L R T s from
        mkBlockWire_ne_of_le (by
          unfold offPrefScrC offEqScrL offWriteMatch offDedupDP offIsUnique; omega))
    exact isClassicalCircuit_append
      (isClassicalCircuit_append hpm (by intro g hg; simp at hg; subst hg; rfl))
      (isClassicalCircuit_reverse hpm)
  · -- dedupPopcountCircuit
    exact isClassicalCircuit_oneHotCountCircuit _ _ _
  · -- dedupWriteMatchCircuit
    unfold dedupWriteMatchCircuit
    refine isClassicalCircuit_flatMap _ _ fun i _ => ?_
    intro g hg; rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; rfl

theorem isClassicalCircuit_dedupCopyCircuit :
    IsClassicalCircuit (dedupCopyCircuit M q w L R T) := by
  unfold dedupCopyCircuit
  refine isClassicalCircuit_flatMap _ _ fun i _ =>
    isClassicalCircuit_flatMap _ _ fun a _ => ?_
  intro g hg; rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; rfl

theorem isClassicalCircuit_dedupPadCircuit :
    IsClassicalCircuit (dedupPadCircuit M q w L R T) :=
  isClassicalCircuit_append
    (isClassicalCircuit_append
      (isClassicalCircuit_dedupComputeCircuit M q w L R T)
      (isClassicalCircuit_dedupCopyCircuit M q w L R T))
    (isClassicalCircuit_reverse (isClassicalCircuit_dedupComputeCircuit M q w L R T))

/-- Predicate identifying the `q' * L` non-adaptive query output wires `0 .. q' * L - 1`. -/
def isSelNAQueryWire (z : Fin (selTotalWires M q w L R T)) : Prop :=
  z.val < compiledQueryCount M q R * L

instance : DecidablePred (isSelNAQueryWire M q w L R T) :=
  fun z => inferInstanceAs (Decidable (z.val < _))

lemma isSelNAQueryWire_iff (z : Fin (selTotalWires M q w L R T)) :
    isSelNAQueryWire M q w L R T z ↔
      ∃ (a : Fin (compiledQueryCount M q R)) (bit : Fin L),
        z = selNAQueryWire M q w L R T a bit := by
  unfold isSelNAQueryWire
  constructor
  · intro hlt
    have hL : 0 < L := by
      exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at hlt
    refine ⟨⟨z.val / L, (Nat.div_lt_iff_lt_mul hL).mpr hlt⟩,
      ⟨z.val % L, Nat.mod_lt _ hL⟩, ?_⟩
    apply Fin.ext
    dsimp [selNAQueryWire, mkBlockWire]
    have hdm := Nat.div_add_mod' z.val L; omega
  · rintro ⟨a, bit, rfl⟩
    dsimp [selNAQueryWire, mkBlockWire]
    simpa using pairIdx_lt a.isLt bit.isLt

lemma stepDisjointWire_dedupCompute_of_lt_offSelDummy
    (z : Fin (selTotalWires M q w L R T)) (hz : z.val < offSelDummy M q L R) :
    ∀ g ∈ dedupComputeCircuit M q w L R T, stepDisjointWire g z := by
  have hne_ge : ∀ w0 : Fin (selTotalWires M q w L R T),
      offSelDummy M q L R ≤ w0.val → z ≠ w0 := fun w0 hw heq => by
    have := congrArg Fin.val heq; omega
  unfold dedupComputeCircuit
  refine stepDisjointWire_append (stepDisjointWire_append
    (stepDisjointWire_append (stepDisjointWire_append ?_ ?_) ?_) ?_) ?_
  · unfold dedupCandPrepCircuit
    refine stepDisjointWire_append
      (stepDisjointWire_flatMap _ _ z fun r _ =>
        stepDisjointWire_flatMap _ _ z fun s _ g hg => by
          rcases List.mem_map.mp hg with ⟨bit, _, rfl⟩
          exact ⟨hne_ge _ (by dsimp [selPathWire, selDummyBlockWire]; omega),
                 hne_ge _ (by dsimp [selCandWire]; unfold offCand offDedup; omega)⟩)
      (stepDisjointWire_flatMap _ _ z fun m _ =>
        stepDisjointWire_flatMap _ _ z fun bit _ g hg => by
          by_cases hb : (natToBitVec L m.val) bit
          · simp only [hb, ↓reduceIte, List.mem_singleton] at hg; subst hg
            exact hne_ge _ (by dsimp [selCandWire]; unfold offCand offDedup; omega)
          · simp [hb] at hg)
  · unfold dedupDupPairCircuit
    refine stepDisjointWire_flatMap _ _ z fun i _ =>
      stepDisjointWire_flatMap _ _ z fun j _ => ?_
    by_cases hji : j.val < i.val
    · simp only [hji, ↓reduceDIte]
      exact stepDisjointWire_eqBitBlockCircuit _ _ _ _ _ _ _ _ _ z
        (fun _ => hne_ge _ (by dsimp [selCandWire]; unfold offCand offDedup; omega))
        (fun _ => hne_ge _ (by dsimp [selCandWire]; unfold offCand offDedup; omega))
        (fun s => hne_ge (selEqScrLWire M q w L R T s) (by
          dsimp [selEqScrLWire]; unfold offEqScrL offWriteMatch offDedupDP offIsUnique
            offDupPair offCand offDedup; omega))
        (hne_ge _ (by dsimp [selDupPairWire]; unfold offDupPair offCand offDedup; omega))
    · simp only [hji, ↓reduceDIte]; intro _ h; exact False.elim (List.not_mem_nil h)
  · unfold dedupIsUniqueCircuit
    refine stepDisjointWire_flatMap _ _ z fun i _ => ?_
    have hpm := stepDisjointWire_prefixMatchCircuit (q := q) (L := L) (w := w)
      (fun j : Fin (dedupCandCount M q R) => selDupPairWire M q w L R T i j)
      (fun _ => false) (selPrefScrCEmb M q w L R T)
      (fun _ s => show _ ≠ selPrefScrCWire M q w L R T s from
        mkBlockWire_ne_of_le (by
          unfold offPrefScrC offEqScrL offWriteMatch offDedupDP offIsUnique; omega))
      z
      (fun _ => hne_ge _ (by dsimp [selDupPairWire]; unfold offDupPair offCand offDedup; omega))
      (fun s => hne_ge (selPrefScrCWire M q w L R T s) (by
        dsimp [selPrefScrCWire]
        unfold offPrefScrC offEqScrL offWriteMatch offDedupDP offIsUnique offDupPair offCand offDedup
        omega))
    refine stepDisjointWire_append (stepDisjointWire_append hpm ?_) (stepDisjointWire_reverse hpm)
    intro g hg; simp only [List.mem_singleton] at hg; subst hg
    exact ⟨hne_ge (selPrefScrCWire M q w L R T _) (by
        dsimp [selPrefScrCWire]
        unfold offPrefScrC offEqScrL offWriteMatch offDedupDP offIsUnique offDupPair offCand offDedup
        omega),
      hne_ge _ (by dsimp [selIsUniqueWire]; unfold offIsUnique offDupPair offCand offDedup; omega)⟩
  · unfold dedupPopcountCircuit
    exact stepDisjointWire_oneHotCountCircuit _ _ _ z
      (fun _ => hne_ge _ (by dsimp [selIsUniqueWire]; unfold offIsUnique offDupPair offCand offDedup; omega))
      (fun p => hne_ge (selDedupDPWire M q w L R T p) (by
        dsimp [selDedupDPWire]; unfold offDedupDP offIsUnique offDupPair offCand offDedup; omega))
  · unfold dedupWriteMatchCircuit
    refine stepDisjointWire_flatMap _ _ z fun i _ g hg => ?_
    rcases List.mem_map.mp hg with ⟨a, _, rfl⟩
    exact ⟨hne_ge _ (by dsimp [selIsUniqueWire]; unfold offIsUnique offDupPair offCand offDedup; omega),
           hne_ge _ (by dsimp [selDedupDPWire]; unfold offDedupDP offIsUnique offDupPair offCand offDedup; omega),
           hne_ge _ (by
             dsimp [selWriteMatchWire]
             unfold offWriteMatch offDedupDP offIsUnique offDupPair offCand offDedup
             omega)⟩

/-- Full deterministic correctness theorem for `dedupPadCircuit`:
Starting from any basis state `y` in which `selNAQueryWire` and the deduplication scratch block
`[offDedup, offEstDummy)` are initialized to `false` and all `R * q` sampled `L`-bit path entries
decode to `< M` (`M ≤ 2 ^ L`), `y' := runClassicalCircuit (dedupPadCircuit M q w L R T) y`
satisfies:
1. every wire outside `selNAQueryWire` equals `y z` (restoring all scratch wires to `false` and
   preserving `selPathWire` verbatim);
2. every non-adaptive query output `a : Fin (min (R * q) M)` decodes to `< M`;
3. the `min (R * q) M` decoded query indices are pairwise distinct;
4. every sampled query `(r, s)` across all `R` rounds appears among the `min (R * q) M` outputs. -/
theorem runClassicalCircuit_dedupPadCircuit
    (hML : M ≤ 2 ^ L)
    (y : QubitBasis (selTotalWires M q w L R T))
    (hna_zero : ∀ (a : Fin (compiledQueryCount M q R)) (bit : Fin L),
      y (selNAQueryWire M q w L R T a bit) = false)
    (hscr_zero : ∀ z : Fin (selTotalWires M q w L R T),
      offDedup M q w L R ≤ z.val → z.val < offEstDummy M q w L R → y z = false)
    (hvalid_sel : ∀ (r : Fin R) (s : Fin q),
      bitVecToNat (fun bit : Fin L => y (selPathWire M q w L R T r s bit)) < M) :
    let y' := runClassicalCircuit (dedupPadCircuit M q w L R T) y
    (∀ z : Fin (selTotalWires M q w L R T), ¬ isSelNAQueryWire M q w L R T z → y' z = y z) ∧
    (∀ a : Fin (compiledQueryCount M q R),
      bitVecToNat (fun bit : Fin L => y' (selNAQueryWire M q w L R T a bit)) < M) ∧
    Function.Injective (fun a : Fin (compiledQueryCount M q R) =>
      bitVecToNat (fun bit : Fin L => y' (selNAQueryWire M q w L R T a bit))) ∧
    (∀ (r : Fin R) (s : Fin q),
      ∃ a : Fin (compiledQueryCount M q R),
        ∀ bit : Fin L, y' (selNAQueryWire M q w L R T a bit) =
          y (selPathWire M q w L R T r s bit)) := by
  -- Expected candidate sequence `candVal : Fin (dedupCandCount M q R) → QubitBasis L`.
  let candVal (i : Fin (dedupCandCount M q R)) : QubitBasis L :=
    if hi : i.val < R * q then
      have hq : 0 < q := by
        exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at hi
      fun bit => y (selPathWire M q w L R T
        ⟨i.val / q, (Nat.div_lt_iff_lt_mul hq).mpr hi⟩
        ⟨i.val % q, Nat.mod_lt _ hq⟩ bit)
    else
      natToBitVec L (i.val - R * q)
  have hcandVal_sampled : ∀ (r : Fin R) (s : Fin q),
      candVal ⟨r.val * q + s.val, by have := pairIdx_lt r.isLt s.isLt; unfold dedupCandCount; omega⟩ =
        fun bit => y (selPathWire M q w L R T r s bit) := by
    intro r s
    have hlt : r.val * q + s.val < R * q := pairIdx_lt r.isLt s.isLt
    have hq : 0 < q := Nat.zero_lt_of_lt s.isLt
    have hdiv : (r.val * q + s.val) / q = r.val := by
      rw [Nat.mul_comm r.val q, Nat.mul_add_div hq, Nat.div_eq_of_lt s.isLt, Nat.add_zero]
    have hmod : (r.val * q + s.val) % q = s.val := by
      rw [Nat.mul_comm r.val q, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
    dsimp only [candVal]
    simp only [hlt, ↓reduceDIte]
    funext bit
    congr 2
    · exact Fin.ext hdiv
    · exact Fin.ext hmod
  have hcandVal_pad : ∀ m : Fin M,
      candVal ⟨R * q + m.val, by unfold dedupCandCount; omega⟩ = natToBitVec L m.val := by
    intro m
    have hnot : ¬ (R * q + m.val < R * q) := by omega
    dsimp only [candVal]
    simp only [hnot, ↓reduceDIte]
    congr 1; omega
  have hcandVal_lt_M : ∀ i : Fin (dedupCandCount M q R), bitVecToNat (candVal i) < M := by
    intro i
    dsimp only [candVal]
    by_cases hi : i.val < R * q
    · simp only [hi, ↓reduceDIte]; exact hvalid_sel _ _
    · simp only [hi, ↓reduceDIte]
      have hm_lt : i.val - R * q < M := by have := i.isLt; unfold dedupCandCount at this; omega
      rw [bitVecToNat_natToBitVec (Nat.lt_of_lt_of_le hm_lt hML)]
      exact hm_lt
  -- Apply multi-target Bennett uncomputation first!
  have hdisj_na : ∀ z, isSelNAQueryWire M q w L R T z →
      ∀ g ∈ dedupComputeCircuit M q w L R T, stepDisjointWire g z := by
    intro z hz
    refine stepDisjointWire_dedupCompute_of_lt_offSelDummy M q w L R T z ?_
    unfold isSelNAQueryWire at hz
    unfold offSelDummy offCtrlConsts offNAOut; omega
  have hcopy_non_na : ∀ (u : QubitBasis (selTotalWires M q w L R T)) z,
      ¬ isSelNAQueryWire M q w L R T z →
      runClassicalCircuit (dedupCopyCircuit M q w L R T) u z = u z := by
    intro u z hz
    refine runClassicalCircuit_untouched _ z (fun g hg => ?_) u
    unfold dedupCopyCircuit at hg
    rcases List.mem_flatMap.mp hg with ⟨i, _, h1⟩
    rcases List.mem_flatMap.mp h1 with ⟨a, _, h2⟩
    rcases List.mem_map.mp h2 with ⟨bit, _, rfl⟩
    dsimp [stepTargetWire]
    intro heq
    have hzeq : z = selNAQueryWire M q w L R T a bit := (Option.some.inj heq).symm
    exact hz ((isSelNAQueryWire_iff M q w L R T z).mpr ⟨a, bit, hzeq⟩)
  have hmcu := runClassicalCircuit_compute_multiCopy_uncompute
    (dedupComputeCircuit M q w L R T) (dedupCopyCircuit M q w L R T)
    (isSelNAQueryWire M q w L R T) hdisj_na hcopy_non_na y
  -- Now evaluate `y₁ := runClassicalCircuit (dedupComputeCircuit M q w L R T) y` stage by stage!
  set y_cand := runClassicalCircuit (dedupCandPrepCircuit M q w L R T) y
  have hy_cand :
      (∀ z : Fin (selTotalWires M q w L R T),
        (∀ (i : Fin (dedupCandCount M q R)) (bit : Fin L), z ≠ selCandWire M q w L R T i bit) → y_cand z = y z) ∧
      (∀ (i : Fin (dedupCandCount M q R)) (bit : Fin L), y_cand (selCandWire M q w L R T i bit) = candVal i bit) := by
    dsimp only [y_cand, dedupCandPrepCircuit]
    rw [runClassicalCircuit_append]
    -- Part 1a: `copySampled` across `r < R`, `s < q`, `bit < L`.
    let copyStepR (r : Fin R) : TemplateCircuit q L w (selTotalWires M q w L R T) :=
      (List.finRange q).flatMap fun s =>
        let candIdx : Fin (dedupCandCount M q R) :=
          ⟨r.val * q + s.val, by have := pairIdx_lt r.isLt s.isLt; unfold dedupCandCount; omega⟩
        (List.finRange L).map fun bit =>
          .cnot (selPathWire M q w L R T r s bit) (selCandWire M q w L R T candIdx bit)
            (mkBlockWire_ne_of_le (by unfold offCand offDedup; omega))
    have hpart1 :
        let y1a := runClassicalCircuit ((List.finRange R).flatMap copyStepR) y
        (∀ z, (∀ (i : Fin (dedupCandCount M q R)) (bit : Fin L), z ≠ selCandWire M q w L R T i bit) → y1a z = y z) ∧
        (∀ (i : Fin (dedupCandCount M q R)) (bit : Fin L),
          y1a (selCandWire M q w L R T i bit) =
            if i.val < R * q then candVal i bit else false) := by
      refine runClassicalCircuit_finRange_flatMap_inv copyStepR
        (fun mr st =>
          (∀ z, (∀ (i : Fin (dedupCandCount M q R)) (bit : Fin L), z ≠ selCandWire M q w L R T i bit) → st z = y z) ∧
          (∀ (i : Fin (dedupCandCount M q R)) (bit : Fin L),
            st (selCandWire M q w L R T i bit) =
              if i.val < mr * q then candVal i bit else false))
        y
        ⟨fun _ _ => rfl, fun i bit => by
          simp only [Nat.zero_mul, Nat.not_lt_zero, ↓reduceIte]
          exact hscr_zero _ (by dsimp [selCandWire]; unfold offCand; omega)
            (by have := offPrefScrC_end M q w L R
                have := pairIdx_lt i.isLt bit.isLt
                dsimp [selCandWire]; unfold offPrefScrC offEqScrL offWriteMatch offDedupDP
                  offIsUnique offDupPair offCand at *; omega)⟩
        fun rIdx hr st ⟨hst_o, hst_c⟩ => ?_
      let r : Fin R := ⟨rIdx, hr⟩
      -- Inner loop over `s < q`.
      let copyStepS (s : Fin q) : TemplateCircuit q L w (selTotalWires M q w L R T) :=
        let candIdx : Fin (dedupCandCount M q R) :=
          ⟨r.val * q + s.val, by have := pairIdx_lt r.isLt s.isLt; unfold dedupCandCount; omega⟩
        (List.finRange L).map fun bit =>
          .cnot (selPathWire M q w L R T r s bit) (selCandWire M q w L R T candIdx bit)
            (mkBlockWire_ne_of_le (by unfold offCand offDedup; omega))
      have hs_inv := runClassicalCircuit_finRange_flatMap_inv copyStepS
        (fun ms st' =>
          (∀ z, (∀ (i : Fin (dedupCandCount M q R)) (bit : Fin L), z ≠ selCandWire M q w L R T i bit) → st' z = y z) ∧
          (∀ (i : Fin (dedupCandCount M q R)) (bit : Fin L),
            st' (selCandWire M q w L R T i bit) =
              if i.val < rIdx * q + ms then candVal i bit else false))
        st
        ⟨hst_o, fun i bit => by simpa using hst_c i bit⟩
        fun sIdx hs st' ⟨hsto', hstc'⟩ => by
          let s : Fin q := ⟨sIdx, hs⟩
          let candIdx : Fin (dedupCandCount M q R) :=
            ⟨rIdx * q + sIdx, by have := pairIdx_lt hr hs; unfold dedupCandCount; omega⟩
          -- Innermost loop over `bit < L`.
          let bitEmb (bit : Fin L) : Fin (selTotalWires M q w L R T) :=
            selCandWire M q w L R T candIdx bit
          have hbitEmb_inj : Function.Injective bitEmb := fun _ _ h => by
            have hv := mkBlockWire_inj h; exact Fin.ext (by omega)
          let bitStep (bit : Fin L) : TemplateCircuit q L w (selTotalWires M q w L R T) :=
            [.cnot (selPathWire M q w L R T r s bit) (selCandWire M q w L R T candIdx bit)
              (mkBlockWire_ne_of_le (by unfold offCand offDedup; omega))]
          have hmap_eq : copyStepS s = (List.finRange L).flatMap bitStep :=
            list_map_eq_flatMap_singleton _ _
          rw [hmap_eq]
          obtain ⟨hbo, hbt⟩ := runClassicalCircuit_finRange_pointwise bitStep bitEmb hbitEmb_inj
            (fun bit => y (selPathWire M q w L R T r s bit)) st'
            fun bit stb hstb_o hstb_t => by
              have hpath : stb (selPathWire M q w L R T r s bit) =
                  y (selPathWire M q w L R T r s bit) := by
                rw [hstb_o _ (fun k => mkBlockWire_ne_of_le (by unfold offCand offDedup; omega))]
                exact hsto' _ (fun i b => mkBlockWire_ne_of_le (by unfold offCand offDedup; omega))
              have ht0 : stb (bitEmb bit) = false := by
                rw [hstb_t, hstc' candIdx bit]
                have hnot : ¬ (candIdx.val < rIdx * q + sIdx) := by dsimp [candIdx]; omega
                simp [hnot]
              dsimp only [bitStep, runClassicalCircuit, List.foldl, runClassicalStep, bitEmb]
              rw [hpath, ht0, Bool.xor_false]
          refine ⟨fun z hz => (hbo z (fun b => hz candIdx b)).trans (hsto' z hz), fun i bit => ?_⟩
          by_cases hic : i = candIdx
          · subst hic
            have hlt_succ : candIdx.val < rIdx * q + (sIdx + 1) := by dsimp [candIdx]; omega
            rw [show selCandWire M q w L R T candIdx bit = bitEmb bit from rfl, hbt bit,
              ite_eq_left_iff.mpr fun h => False.elim (h hlt_succ)]
            have hcv := congrFun (hcandVal_sampled r s) bit
            exact hcv.symm
          · have hne_b : ∀ b : Fin L, selCandWire M q w L R T i bit ≠ bitEmb b := fun b h => by
              obtain ⟨h1, _⟩ := pairIdx_inj bit.isLt b.isLt (mkBlockWire_inj h)
              exact hic (Fin.ext h1)
            rw [hbo _ hne_b, hstc' i bit]
            have hiff : i.val < rIdx * q + sIdx ↔ i.val < rIdx * q + (sIdx + 1) := by
              have hiv : i.val ≠ rIdx * q + sIdx := fun h => hic (Fin.ext h)
              omega
            by_cases hlt : i.val < rIdx * q + sIdx
            · simp [hlt, hiff.mp hlt]
            · have hlt' : ¬ (i.val < rIdx * q + (sIdx + 1)) := fun h => hlt (hiff.mpr h)
              simp [hlt, hlt']
      simpa [Nat.add_mul, Nat.one_mul] using hs_inv
    -- Part 1b: `initPad` across `m < M`, `bit < L`.
    set y1a := runClassicalCircuit ((List.finRange R).flatMap copyStepR) y
    let padStepM (m : Fin M) : TemplateCircuit q L w (selTotalWires M q w L R T) :=
      let candIdx : Fin (dedupCandCount M q R) := ⟨R * q + m.val, by unfold dedupCandCount; omega⟩
      (List.finRange L).flatMap fun bit =>
        if (natToBitVec L m.val) bit then
          [.pauliX (selCandWire M q w L R T candIdx bit)]
        else []
    have hpart2 := runClassicalCircuit_finRange_flatMap_inv padStepM
      (fun mm st =>
        (∀ z, (∀ (i : Fin (dedupCandCount M q R)) (bit : Fin L), z ≠ selCandWire M q w L R T i bit) → st z = y z) ∧
        (∀ (i : Fin (dedupCandCount M q R)) (bit : Fin L),
          st (selCandWire M q w L R T i bit) =
            if i.val < R * q + mm then candVal i bit else false))
      y1a
      ⟨hpart1.1, fun i bit => by simpa using hpart1.2 i bit⟩
      fun mIdx hm st ⟨hst_o, hst_c⟩ => by
        let m : Fin M := ⟨mIdx, hm⟩
        let candIdx : Fin (dedupCandCount M q R) := ⟨R * q + mIdx, by unfold dedupCandCount; omega⟩
        let bitEmb (bit : Fin L) : Fin (selTotalWires M q w L R T) :=
          selCandWire M q w L R T candIdx bit
        have hbitEmb_inj : Function.Injective bitEmb := fun _ _ h => by
          have hv := mkBlockWire_inj h; exact Fin.ext (by omega)
        let bitStep (bit : Fin L) : TemplateCircuit q L w (selTotalWires M q w L R T) :=
          if (natToBitVec L mIdx) bit then
            [.pauliX (selCandWire M q w L R T candIdx bit)]
          else []
        obtain ⟨hbo, hbt⟩ := runClassicalCircuit_finRange_pointwise bitStep bitEmb hbitEmb_inj
          (fun bit => (natToBitVec L mIdx) bit) st
          fun bit stb _ hstb_t => by
            have ht0 : stb (selCandWire M q w L R T candIdx bit) = false := by
              change stb (bitEmb bit) = false
              rw [hstb_t, hst_c candIdx bit]
              have hnot : ¬ (candIdx.val < R * q + mIdx) := by dsimp [candIdx]; omega
              simp [hnot]
            dsimp only [bitStep, bitEmb]
            by_cases hb : (natToBitVec L mIdx) bit
            · simp only [hb, ↓reduceIte, runClassicalCircuit, List.foldl, runClassicalStep, ht0]
              rfl
            · simp only [hb, Bool.false_eq_true, ↓reduceIte, runClassicalCircuit_nil]
              funext z
              by_cases hzz : z = selCandWire M q w L R T candIdx bit
              · subst hzz; simp [updateWire, ht0]
              · simp [updateWire, hzz]
        refine ⟨fun z hz => (hbo z (fun b => hz candIdx b)).trans (hst_o z hz), fun i bit => ?_⟩
        by_cases hic : i = candIdx
        · subst hic
          have hlt_succ : candIdx.val < R * q + (mIdx + 1) := by dsimp [candIdx]; omega
          rw [show selCandWire M q w L R T candIdx bit = bitEmb bit from rfl, hbt bit,
            ite_eq_left_iff.mpr fun h => False.elim (h hlt_succ)]
          have hcv := congrFun (hcandVal_pad m) bit
          exact hcv.symm
        · have hne_b : ∀ b : Fin L, selCandWire M q w L R T i bit ≠ bitEmb b := fun b h => by
            obtain ⟨h1, _⟩ := pairIdx_inj bit.isLt b.isLt (mkBlockWire_inj h)
            exact hic (Fin.ext h1)
          rw [hbo _ hne_b, hst_c i bit]
          have hiff : i.val < R * q + mIdx ↔ i.val < R * q + (mIdx + 1) := by
            have hiv : i.val ≠ R * q + mIdx := fun h => hic (Fin.ext h)
            omega
          by_cases hlt : i.val < R * q + mIdx
          · simp [hlt, hiff.mp hlt]
          · have hlt' : ¬ (i.val < R * q + (mIdx + 1)) := fun h => hlt (hiff.mpr h)
            simp [hlt, hlt']
    exact ⟨hpart2.1, fun i bit => by rw [hpart2.2 i bit]; have hi : i.val < R * q + M := i.isLt; simp [hi]⟩
  -- Stage 2: `dedupDupPairCircuit` on `y_cand`.
  set y_dup := runClassicalCircuit (dedupDupPairCircuit M q w L R T) y_cand
  have hy_dup :
      (∀ z, (∀ i j : Fin (dedupCandCount M q R), z ≠ selDupPairWire M q w L R T i j) → y_dup z = y_cand z) ∧
      (∀ i j : Fin (dedupCandCount M q R), y_dup (selDupPairWire M q w L R T i j) =
        if j.val < i.val then decide (candVal i = candVal j) else false) := by
    let outerDupStep (i : Fin (dedupCandCount M q R)) :
        TemplateCircuit q L w (selTotalWires M q w L R T) :=
      (List.finRange (dedupCandCount M q R)).flatMap fun j =>
        if _ : j.val < i.val then
          eqBitBlockCircuit
            (fun bit : Fin L => selCandWire M q w L R T i bit)
            (fun bit : Fin L => selCandWire M q w L R T j bit)
            (selEqScrLEmb M q w L R T)
            (selDupPairWire M q w L R T i j)
            (fun _ s => show _ ≠ selEqScrLWire M q w L R T s from
              mkBlockWire_ne_of_le (by
                unfold offEqScrL offWriteMatch offDedupDP offIsUnique offDupPair; omega))
            (fun _ s => show _ ≠ selEqScrLWire M q w L R T s from
              mkBlockWire_ne_of_le (by
                unfold offEqScrL offWriteMatch offDedupDP offIsUnique offDupPair; omega))
            (fun _ => mkBlockWire_ne_of_le (by unfold offDupPair; omega))
            (fun _ => mkBlockWire_ne_of_le (by unfold offDupPair; omega))
            (fun s => show selEqScrLWire M q w L R T s ≠ _ from
              mkBlockWire_ne_of_ge (by
                unfold offEqScrL offWriteMatch offDedupDP offIsUnique; omega))
        else []
    have hdup_inv := runClassicalCircuit_finRange_flatMap_inv outerDupStep
      (fun mi st =>
        (∀ z, (∀ i j : Fin (dedupCandCount M q R), z ≠ selDupPairWire M q w L R T i j) → st z = y_cand z) ∧
        (∀ i j : Fin (dedupCandCount M q R), st (selDupPairWire M q w L R T i j) =
          if i.val < mi then (if j.val < i.val then decide (candVal i = candVal j) else false)
          else false))
      y_cand
      ⟨fun _ _ => rfl, fun i j => by
        simp only [Nat.not_lt_zero, ↓reduceIte]
        rw [hy_cand.1 _ (fun _ _ => mkBlockWire_ne_of_ge (by unfold offDupPair; omega))]
        exact hscr_zero _ (by dsimp [selDupPairWire]; unfold offDupPair offCand; omega)
          (by have := offPrefScrC_end M q w L R
              have := pairIdx_lt i.isLt j.isLt
              dsimp [selDupPairWire]; unfold offPrefScrC offEqScrL offWriteMatch offDedupDP
                offIsUnique offDupPair at *; omega)⟩
      fun iIdx hi st ⟨hst_o, hst_d⟩ => by
        let i : Fin (dedupCandCount M q R) := ⟨iIdx, hi⟩
        let rowEmb (j : Fin (dedupCandCount M q R)) : Fin (selTotalWires M q w L R T) :=
          selDupPairWire M q w L R T i j
        have hrowEmb_inj : Function.Injective rowEmb := fun _ _ h => by
          have hv := mkBlockWire_inj h; exact Fin.ext (by omega)
        let colStep (j : Fin (dedupCandCount M q R)) : TemplateCircuit q L w (selTotalWires M q w L R T) :=
          if _ : j.val < i.val then
            eqBitBlockCircuit
              (fun bit : Fin L => selCandWire M q w L R T i bit)
              (fun bit : Fin L => selCandWire M q w L R T j bit)
              (selEqScrLEmb M q w L R T)
              (selDupPairWire M q w L R T i j)
              (fun _ s => show _ ≠ selEqScrLWire M q w L R T s from
                mkBlockWire_ne_of_le (by
                  unfold offEqScrL offWriteMatch offDedupDP offIsUnique offDupPair; omega))
              (fun _ s => show _ ≠ selEqScrLWire M q w L R T s from
                mkBlockWire_ne_of_le (by
                  unfold offEqScrL offWriteMatch offDedupDP offIsUnique offDupPair; omega))
              (fun _ => mkBlockWire_ne_of_le (by unfold offDupPair; omega))
              (fun _ => mkBlockWire_ne_of_le (by unfold offDupPair; omega))
              (fun s => show selEqScrLWire M q w L R T s ≠ _ from
                mkBlockWire_ne_of_ge (by
                  unfold offEqScrL offWriteMatch offDedupDP offIsUnique; omega))
          else []
        obtain ⟨hjo, hjt⟩ := runClassicalCircuit_finRange_pointwise colStep rowEmb hrowEmb_inj
          (fun j => if j.val < i.val then decide (candVal i = candVal j) else false) st
          fun j stj hstj_o hstj_t => by
            have ht0 : stj (selDupPairWire M q w L R T i j) = false := by
              change stj (rowEmb j) = false
              rw [hstj_t, hst_d i j]; simp [i]
            dsimp only [colStep, rowEmb]
            by_cases hji : j.val < i.val
            · simp only [hji, ↓reduceDIte, ↓reduceIte]
              have hscr0 : ∀ s : Fin (2 * L + 1), stj (selEqScrLEmb M q w L R T s) = false := by
                intro s
                change stj (selEqScrLWire M q w L R T s) = false
                rw [hstj_o _ (fun _ => mkBlockWire_ne_of_ge (by
                      unfold offEqScrL offWriteMatch offDedupDP offIsUnique; omega)),
                    hst_o _ (fun _ _ => mkBlockWire_ne_of_ge (by
                      unfold offEqScrL offWriteMatch offDedupDP offIsUnique; omega)),
                    hy_cand.1 _ (fun _ _ => mkBlockWire_ne_of_ge (by
                      unfold offEqScrL offWriteMatch offDedupDP offIsUnique offDupPair; omega))]
                exact hscr_zero _
                  (by dsimp [selEqScrLWire]; unfold offEqScrL offWriteMatch offDedupDP offIsUnique
                        offDupPair offCand; omega)
                  (by have := offPrefScrC_end M q w L R
                      dsimp [selEqScrLWire]; unfold offPrefScrC offEqScrL at *; omega)
              rw [runClassicalCircuit_eqBitBlockCircuit _ _ _ _ _ _ _ _ _ stj hscr0,
                ht0, Bool.xor_false]
              have hci : ∀ b : Fin L, stj (selCandWire M q w L R T i b) = candVal i b := fun b => by
                rw [hstj_o _ (fun _ => mkBlockWire_ne_of_le (by unfold offDupPair; omega)),
                    hst_o _ (fun _ _ => mkBlockWire_ne_of_le (by unfold offDupPair; omega)),
                    hy_cand.2 i b]
              have hcj : ∀ b : Fin L, stj (selCandWire M q w L R T j b) = candVal j b := fun b => by
                rw [hstj_o _ (fun _ => mkBlockWire_ne_of_le (by unfold offDupPair; omega)),
                    hst_o _ (fun _ _ => mkBlockWire_ne_of_le (by unfold offDupPair; omega)),
                    hy_cand.2 j b]
              have hiff : (∀ b : Fin L, stj (selCandWire M q w L R T i b) =
                  stj (selCandWire M q w L R T j b)) ↔ (candVal i = candVal j) := by
                simp_rw [hci, hcj]
                exact ⟨fun h => funext h, fun h b => congrFun h b⟩
              rw [decide_eq_decide.mpr hiff]
            · simp only [hji, ↓reduceDIte, ↓reduceIte, runClassicalCircuit_nil]
              funext z
              by_cases hzz : z = selDupPairWire M q w L R T i j
              · subst hzz; simp [updateWire, ht0]
              · simp [updateWire, hzz]
        refine ⟨fun z hz => (hjo z (fun k => hz i k)).trans (hst_o z hz), fun i' j' => ?_⟩
        by_cases hii : i' = i
        · subst hii
          have hlt_s : i.val < iIdx + 1 := by dsimp [i]; omega
          rw [show selDupPairWire M q w L R T i j' = rowEmb j' from rfl, hjt j',
            ite_eq_left_iff.mpr fun h => False.elim (h hlt_s)]
        · have hne_k : ∀ k : Fin (dedupCandCount M q R), selDupPairWire M q w L R T i' j' ≠ rowEmb k := fun k h => by
            obtain ⟨h1, _⟩ := pairIdx_inj j'.isLt k.isLt (mkBlockWire_inj h)
            exact hii (Fin.ext h1)
          rw [hjo _ hne_k, hst_d i' j']
          have hiff : i'.val < iIdx ↔ i'.val < iIdx + 1 := by
            have hiv : i'.val ≠ iIdx := fun h => hii (Fin.ext h)
            omega
          by_cases hlt : i'.val < iIdx
          · simp [hlt, hiff.mp hlt]
          · have hlt' : ¬ (i'.val < iIdx + 1) := fun h => hlt (hiff.mpr h)
            simp [hlt, hlt']
    dsimp only [y_dup, dedupDupPairCircuit]
    exact ⟨hdup_inv.1, fun i j => by rw [hdup_inv.2 i j]; simp [i.isLt]⟩
  -- Stage 3: `dedupIsUniqueCircuit` on `y_dup`.
  set y_uniq := runClassicalCircuit (dedupIsUniqueCircuit M q w L R T) y_dup
  have hy_uniq :
      (∀ z, (∀ i : Fin (dedupCandCount M q R), z ≠ selIsUniqueWire M q w L R T i) → y_uniq z = y_dup z) ∧
      (∀ i : Fin (dedupCandCount M q R), y_uniq (selIsUniqueWire M q w L R T i) = isFirstOcc candVal i) := by
    dsimp only [y_uniq, dedupIsUniqueCircuit]
    let uniqEmb (i : Fin (dedupCandCount M q R)) : Fin (selTotalWires M q w L R T) :=
      selIsUniqueWire M q w L R T i
    have huniqEmb_inj : Function.Injective uniqEmb := fun _ _ h => Fin.ext (mkBlockWire_inj h)
    refine runClassicalCircuit_finRange_pointwise _ uniqEmb huniqEmb_inj (isFirstOcc candVal) y_dup
      fun i sti hsti_o hsti_t => ?_
    let pm : TemplateCircuit q L w (selTotalWires M q w L R T) :=
      prefixMatchCircuit
        (fun j : Fin (dedupCandCount M q R) => selDupPairWire M q w L R T i j)
        (fun _ => false)
        (selPrefScrCEmb M q w L R T)
        (fun _ s => show _ ≠ selPrefScrCWire M q w L R T s from
          mkBlockWire_ne_of_le (by
            unfold offPrefScrC offEqScrL offWriteMatch offDedupDP offIsUnique; omega))
    have hdisj_pm : ∀ g ∈ pm, stepDisjointWire g (uniqEmb i) :=
      stepDisjointWire_prefixMatchCircuit _ _ _ _ (uniqEmb i)
        (fun _ => mkBlockWire_ne_of_ge (by unfold offIsUnique; omega))
        (fun s => show _ ≠ selPrefScrCWire M q w L R T s from
          mkBlockWire_ne_of_le (by
            unfold offPrefScrC offEqScrL offWriteMatch offDedupDP; omega))
    have hccu := runClassicalCircuit_compute_copy_uncompute pm
      (selPrefScrCEmb M q w L R T (Fin.last (dedupCandCount M q R))) (uniqEmb i)
      (show selPrefScrCWire M q w L R T (Fin.last (dedupCandCount M q R)) ≠ _ from
        mkBlockWire_ne_of_ge (by unfold offPrefScrC offEqScrL offWriteMatch offDedupDP; omega))
      hdisj_pm sti
    have ht0 : sti (uniqEmb i) = false := by
      rw [hsti_t]
      change y_dup (selIsUniqueWire M q w L R T i) = false
      rw [hy_dup.1 _ (fun _ _ => mkBlockWire_ne_of_ge (by unfold offIsUnique; omega)),
          hy_cand.1 _ (fun _ _ => mkBlockWire_ne_of_ge (by unfold offIsUnique offDupPair; omega))]
      exact hscr_zero _
        (by dsimp [selIsUniqueWire]; unfold offIsUnique offDupPair offCand; omega)
        (by have := offPrefScrC_end M q w L R
            dsimp [selIsUniqueWire]; unfold offPrefScrC offEqScrL offWriteMatch offDedupDP
              offIsUnique at *; omega)
    have hacc0 : ∀ s : Fin (dedupCandCount M q R + 1), sti (selPrefScrCEmb M q w L R T s) = false := by
      intro s
      change sti (selPrefScrCWire M q w L R T s) = false
      rw [hsti_o _ (fun _ => mkBlockWire_ne_of_ge (by
            unfold offPrefScrC offEqScrL offWriteMatch offDedupDP; omega)),
          hy_dup.1 _ (fun _ _ => mkBlockWire_ne_of_ge (by
            unfold offPrefScrC offEqScrL offWriteMatch offDedupDP offIsUnique; omega)),
          hy_cand.1 _ (fun _ _ => mkBlockWire_ne_of_ge (by
            unfold offPrefScrC offEqScrL offWriteMatch offDedupDP offIsUnique offDupPair; omega))]
      exact hscr_zero _
        (by dsimp [selPrefScrCWire]; unfold offPrefScrC offEqScrL offWriteMatch offDedupDP
              offIsUnique offDupPair offCand; omega)
        (by have := offPrefScrC_end M q w L R
            dsimp [selPrefScrCWire]; omega)
    have hpm_res := (runClassicalCircuit_prefixMatchCircuit (q := q) (L := L) (w := w)
      (fun j : Fin (dedupCandCount M q R) => selDupPairWire M q w L R T i j) (fun _ => false)
      (selPrefScrCEmb M q w L R T)
      (fun _ s => show _ ≠ selPrefScrCWire M q w L R T s from
        mkBlockWire_ne_of_le (by
          unfold offPrefScrC offEqScrL offWriteMatch offDedupDP offIsUnique; omega))
      sti hacc0).2 (Fin.last (dedupCandCount M q R))
    change runClassicalCircuit (pm ++ [.cnot _ _ _] ++ pm.reverse) sti = _
    rw [hccu, ht0, Bool.xor_false]
    congr 1
    rw [hpm_res]
    have hiff : (∀ j : Fin (dedupCandCount M q R), j.val < (Fin.last (dedupCandCount M q R)).val →
        sti (selDupPairWire M q w L R T i j) = false) ↔
        (∀ j : Fin (dedupCandCount M q R), j.val < i.val → candVal i ≠ candVal j) := by
      constructor
      · intro h j hji
        have hj := h j j.isLt
        rw [hsti_o _ (fun _ => mkBlockWire_ne_of_le (by unfold offIsUnique; omega)),
            hy_dup.2 i j, ite_eq_left_iff.mpr fun hn => False.elim (hn hji)] at hj
        exact of_decide_eq_false hj
      · intro h j _
        rw [hsti_o _ (fun _ => mkBlockWire_ne_of_le (by unfold offIsUnique; omega)),
            hy_dup.2 i j]
        by_cases hji : j.val < i.val
        · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hji)]
          exact decide_eq_false (h j hji)
        · exact ite_eq_right_iff.mpr fun hn => False.elim (hji hn)
    exact decide_eq_decide.mpr hiff
  -- Stage 4: `dedupPopcountCircuit` on `y_uniq`.
  set y_dp := runClassicalCircuit (dedupPopcountCircuit M q w L R T) y_uniq
  have hdp_zero : ∀ p : Fin (dedupCandCount M q R + 1) × Fin (dedupCandCount M q R + 1),
      y_uniq (selDedupDPEmb M q w L R T p) = false := by
    intro p
    change y_uniq (selDedupDPWire M q w L R T p) = false
    rw [hy_uniq.1 _ (fun _ => mkBlockWire_ne_of_ge (by unfold offDedupDP; omega)),
        hy_dup.1 _ (fun _ _ => mkBlockWire_ne_of_ge (by unfold offDedupDP offIsUnique; omega)),
        hy_cand.1 _ (fun _ _ => mkBlockWire_ne_of_ge (by
          unfold offDedupDP offIsUnique offDupPair; omega))]
    exact hscr_zero _
      (by dsimp [selDedupDPWire]; unfold offDedupDP offIsUnique offDupPair offCand; omega)
      (by have := offPrefScrC_end M q w L R
          have := pairIdx_lt p.1.isLt p.2.isLt
          dsimp [selDedupDPWire]; unfold offPrefScrC offEqScrL offWriteMatch offDedupDP at *
          omega)
  have hy_dp := runClassicalCircuit_oneHotCountCircuit (q := q) (L := L) (w := w)
    (fun i : Fin (dedupCandCount M q R) => selIsUniqueWire M q w L R T i) (selDedupDPEmb M q w L R T)
    (fun _ p => show _ ≠ selDedupDPWire M q w L R T p from
      mkBlockWire_ne_of_le (by unfold offDedupDP; omega))
    y_uniq hdp_zero
  have hy_dp_o : ∀ z,
      (∀ p : Fin (dedupCandCount M q R + 1) × Fin (dedupCandCount M q R + 1),
        selDedupDPWire M q w L R T p ≠ z) → y_dp z = y_uniq z := hy_dp.1
  -- Stage 5: `dedupWriteMatchCircuit` on `y_dp`.
  set y₁ := runClassicalCircuit (dedupWriteMatchCircuit M q w L R T) y_dp
  have hy₁_eq : y₁ = runClassicalCircuit (dedupComputeCircuit M q w L R T) y := by
    dsimp only [dedupComputeCircuit, y₁, y_dp, y_uniq, y_dup, y_cand]
    simp only [runClassicalCircuit_append]
  have hy₁ :
      (∀ z, (∀ (i : Fin (dedupCandCount M q R)) (a : Fin (compiledQueryCount M q R)), z ≠ selWriteMatchWire M q w L R T i a) → y₁ z = y_dp z) ∧
      (∀ (i : Fin (dedupCandCount M q R)) (a : Fin (compiledQueryCount M q R)),
        y₁ (selWriteMatchWire M q w L R T i a) =
          (isFirstOcc candVal i && decide (uniquePrefixCount candVal i.val = a.val))) := by
    let outerWmStep (i : Fin (dedupCandCount M q R)) :
        TemplateCircuit q L w (selTotalWires M q w L R T) :=
      (List.finRange (compiledQueryCount M q R)).map fun (a : Fin (compiledQueryCount M q R)) =>
        have haC : a.val < dedupCandCount M q R + 1 := by
          have h1 : compiledQueryCount M q R ≤ M := Nat.min_le_right _ _
          unfold dedupCandCount; omega
        .toffoli
          (selIsUniqueWire M q w L R T i)
          (selDedupDPWire M q w L R T (i.castSucc, ⟨a.val, haC⟩))
          (selWriteMatchWire M q w L R T i a)
          (mkBlockWire_ne_of_le (by unfold offDedupDP; omega))
          (mkBlockWire_ne_of_le (by unfold offWriteMatch offDedupDP; omega))
          (mkBlockWire_ne_of_le (by unfold offWriteMatch; omega))
    have hwm_inv := runClassicalCircuit_finRange_flatMap_inv outerWmStep
      (fun mi st =>
        (∀ z, (∀ (i : Fin (dedupCandCount M q R)) (a : Fin (compiledQueryCount M q R)), z ≠ selWriteMatchWire M q w L R T i a) → st z = y_dp z) ∧
        (∀ (i : Fin (dedupCandCount M q R)) (a : Fin (compiledQueryCount M q R)),
          st (selWriteMatchWire M q w L R T i a) =
            if i.val < mi then
              (isFirstOcc candVal i && decide (uniquePrefixCount candVal i.val = a.val))
            else false))
      y_dp
      ⟨fun _ _ => rfl, fun i a => by
        simp only [Nat.not_lt_zero, ↓reduceIte]
        rw [hy_dp_o _ (fun _ => mkBlockWire_ne_of_le (by unfold offWriteMatch; omega)),
            hy_uniq.1 _ (fun _ => mkBlockWire_ne_of_ge (by unfold offWriteMatch offDedupDP; omega)),
            hy_dup.1 _ (fun _ _ => mkBlockWire_ne_of_ge (by
              unfold offWriteMatch offDedupDP offIsUnique; omega)),
            hy_cand.1 _ (fun _ _ => mkBlockWire_ne_of_ge (by
              unfold offWriteMatch offDedupDP offIsUnique offDupPair; omega))]
        exact hscr_zero _
          (by dsimp [selWriteMatchWire]; unfold offWriteMatch offDedupDP offIsUnique
                offDupPair offCand; omega)
          (by have := offPrefScrC_end M q w L R
              have := pairIdx_lt i.isLt a.isLt
              dsimp [selWriteMatchWire]; unfold offPrefScrC offEqScrL offWriteMatch at *; omega)⟩
      fun iIdx hi st ⟨hst_o, hst_w⟩ => by
        let i : Fin (dedupCandCount M q R) := ⟨iIdx, hi⟩
        let wmEmb (a : Fin (compiledQueryCount M q R)) : Fin (selTotalWires M q w L R T) :=
          selWriteMatchWire M q w L R T i a
        have hwmEmb_inj : Function.Injective wmEmb := fun _ _ h => by
          have hv := mkBlockWire_inj h; exact Fin.ext (by omega)
        let wmStep (a : Fin (compiledQueryCount M q R)) : TemplateCircuit q L w (selTotalWires M q w L R T) :=
          have haC : a.val < dedupCandCount M q R + 1 := by
            have h1 : compiledQueryCount M q R ≤ M := Nat.min_le_right _ _; unfold dedupCandCount; omega
          [.toffoli
            (selIsUniqueWire M q w L R T i)
            (selDedupDPWire M q w L R T (i.castSucc, ⟨a.val, haC⟩))
            (selWriteMatchWire M q w L R T i a)
            (mkBlockWire_ne_of_le (by unfold offDedupDP; omega))
            (mkBlockWire_ne_of_le (by unfold offWriteMatch offDedupDP; omega))
            (mkBlockWire_ne_of_le (by unfold offWriteMatch; omega))]
        have hmap_wm : outerWmStep i =
            (List.finRange (compiledQueryCount M q R)).flatMap wmStep :=
          list_map_eq_flatMap_singleton _ _
        change (∀ z, _ → runClassicalCircuit (outerWmStep i) st z = y_dp z) ∧
          (∀ (i' : Fin (dedupCandCount M q R)) (a' : Fin (compiledQueryCount M q R)),
            runClassicalCircuit (outerWmStep i) st (selWriteMatchWire M q w L R T i' a') = _)
        rw [hmap_wm]
        obtain ⟨hao, hat⟩ := runClassicalCircuit_finRange_pointwise wmStep wmEmb hwmEmb_inj
          (fun a => isFirstOcc candVal i && decide (uniquePrefixCount candVal i.val = a.val)) st
          fun a sta hsta_o hsta_t => by
            have haC : a.val < dedupCandCount M q R + 1 := by
              have h1 : compiledQueryCount M q R ≤ M := Nat.min_le_right _ _; unfold dedupCandCount; omega
            have ht0 : sta (selWriteMatchWire M q w L R T i a) = false := by
              change sta (wmEmb a) = false
              rw [hsta_t, hst_w i a]; simp [i]
            have hu_val : sta (selIsUniqueWire M q w L R T i) = isFirstOcc candVal i := by
              rw [hsta_o _ (fun _ => mkBlockWire_ne_of_le (by
                    unfold offWriteMatch offDedupDP; omega)),
                  hst_o _ (fun _ _ => mkBlockWire_ne_of_le (by
                    unfold offWriteMatch offDedupDP; omega)),
                  hy_dp_o _ (fun _ => mkBlockWire_ne_of_ge (by unfold offDedupDP; omega)),
                  hy_uniq.2 i]
            have hdp_val : sta (selDedupDPWire M q w L R T (i.castSucc, ⟨a.val, haC⟩)) =
                decide (uniquePrefixCount candVal i.val = a.val) := by
              rw [hsta_o _ (fun _ => mkBlockWire_ne_of_le (by unfold offWriteMatch; omega)),
                  hst_o _ (fun _ _ => mkBlockWire_ne_of_le (by unfold offWriteMatch; omega))]
              have h1 := hy_dp.2 i.castSucc ⟨a.val, haC⟩
              change y_dp (selDedupDPWire M q w L R T (i.castSucc, ⟨a.val, haC⟩)) = _ at h1
              rw [h1]
              congr 2
              refine Finset.card_bij (fun k _ => k) ?_ (fun _ _ _ _ h => h) ?_
              · intro k hk
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
                rw [hy_uniq.2 k] at hk
                exact hk
              · intro k hk
                refine ⟨k, ?_, rfl⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
                rw [hy_uniq.2 k]
                exact hk
            dsimp only [wmStep, wmEmb, runClassicalCircuit, List.foldl, runClassicalStep]
            rw [hu_val, hdp_val, ht0, Bool.xor_false]
        refine ⟨fun z hz => (hao z (fun a => hz i a)).trans (hst_o z hz), fun i' a' => ?_⟩
        by_cases hii : i' = i
        · subst hii
          have hlt_s : i.val < iIdx + 1 := by dsimp [i]; omega
          rw [show selWriteMatchWire M q w L R T i a' = wmEmb a' from rfl, hat a',
            ite_eq_left_iff.mpr fun h => False.elim (h hlt_s)]
        · have hne_a : ∀ a : Fin (compiledQueryCount M q R), selWriteMatchWire M q w L R T i' a' ≠ wmEmb a := fun a h => by
            obtain ⟨h1, _⟩ := pairIdx_inj a'.isLt a.isLt (mkBlockWire_inj h)
            exact hii (Fin.ext h1)
          rw [hao _ hne_a, hst_w i' a']
          have hiff : i'.val < iIdx ↔ i'.val < iIdx + 1 := by
            have hiv : i'.val ≠ iIdx := fun h => hii (Fin.ext h)
            omega
          by_cases hlt : i'.val < iIdx
          · simp [hlt, hiff.mp hlt]
          · have hlt' : ¬ (i'.val < iIdx + 1) := fun h => hlt (hiff.mpr h)
            simp [hlt, hlt']
    dsimp only [y₁, dedupWriteMatchCircuit]
    exact ⟨hwm_inv.1, fun i a => by rw [hwm_inv.2 i a]; simp [i.isLt]⟩
  -- For each slot `a : Fin (compiledQueryCount M q R)`, choose the unique representative `rep a : Fin (dedupCandCount M q R)`!
  have htot_ge_M := uniquePrefixCount_total_ge_M hML candVal hcandVal_pad
  have hrep_ex : ∀ a : Fin (compiledQueryCount M q R),
      ∃ i : Fin (dedupCandCount M q R), isFirstOcc candVal i = true ∧ uniquePrefixCount candVal i.val = a.val := by
    intro a
    have ha_lt : a.val < uniquePrefixCount candVal (dedupCandCount M q R) :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le a.isLt (Nat.min_le_right _ _)) htot_ge_M
    exact exists_slot_of_lt_total candVal ha_lt
  choose rep hrep using hrep_ex
  have hwm_iff : ∀ (i : Fin (dedupCandCount M q R)) (a : Fin (compiledQueryCount M q R)),
      y₁ (selWriteMatchWire M q w L R T i a) = true ↔ i = rep a := by
    intro i a
    rw [hy₁.2 i a, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro h; exact uniquePrefixCount_unique_slot candVal h (hrep a)
    · rintro rfl; exact hrep a
  -- Evaluate `dedupCopyCircuit` on `y₁`!
  have hy₁_cand : ∀ (i : Fin (dedupCandCount M q R)) (bit : Fin L),
      y₁ (selCandWire M q w L R T i bit) = candVal i bit := by
    intro i bit
    rw [hy₁.1 _ (fun _ _ => mkBlockWire_ne_of_le (by
          unfold offWriteMatch offDedupDP offIsUnique offDupPair; omega)),
        hy_dp_o _ (fun _ => mkBlockWire_ne_of_ge (by unfold offDedupDP offIsUnique offDupPair; omega)),
        hy_uniq.1 _ (fun _ => mkBlockWire_ne_of_le (by unfold offIsUnique offDupPair; omega)),
        hy_dup.1 _ (fun _ _ => mkBlockWire_ne_of_le (by unfold offDupPair; omega)),
        hy_cand.2 i bit]
  have hy₁_na0 : ∀ (a : Fin (compiledQueryCount M q R)) (bit : Fin L),
      y₁ (selNAQueryWire M q w L R T a bit) = false := by
    intro a bit
    have hna : isSelNAQueryWire M q w L R T (selNAQueryWire M q w L R T a bit) :=
      (isSelNAQueryWire_iff M q w L R T _).mpr ⟨a, bit, rfl⟩
    rw [hy₁_eq, runClassicalCircuit_untouched _ _
      (fun g hg => stepTargetWire_ne_of_disjoint (hdisj_na _ hna g hg)) y]
    exact hna_zero a bit
  have hcopy_eval : ∀ (a : Fin (compiledQueryCount M q R)) (bit : Fin L),
      runClassicalCircuit (dedupCopyCircuit M q w L R T) y₁
        (selNAQueryWire M q w L R T a bit) = candVal (rep a) bit := by
    -- Track all `(a, bit)` across outer loop `i < C`: after prefix `mi`, `(a, bit)` equals
    -- `if (rep a).val < mi then candVal (rep a) bit else false` while `writeMatch` and `cand` stay equal to `y₁`!
    let copyRow (i : Fin (dedupCandCount M q R)) : TemplateCircuit q L w (selTotalWires M q w L R T) :=
      (List.finRange (compiledQueryCount M q R)).flatMap fun a =>
        (List.finRange L).map fun bit =>
          .toffoli
            (selWriteMatchWire M q w L R T i a)
            (selCandWire M q w L R T i bit)
            (selNAQueryWire M q w L R T a bit)
            (mkBlockWire_ne_of_ge (by unfold offWriteMatch offDedupDP offIsUnique offDupPair; omega))
            (mkBlockWire_ne_of_ge (by
              unfold offWriteMatch offDedupDP offIsUnique offDupPair offCand offDedup offSelDummy offCtrlConsts offNAOut
              omega))
            (mkBlockWire_ne_of_ge (by unfold offCand offDedup offSelDummy offCtrlConsts offNAOut; omega))
    have hinv := runClassicalCircuit_finRange_flatMap_inv copyRow
      (fun mi st =>
        (∀ z, ¬ isSelNAQueryWire M q w L R T z → st z = y₁ z) ∧
        (∀ (a : Fin (compiledQueryCount M q R)) (bit : Fin L),
          st (selNAQueryWire M q w L R T a bit) =
            if (rep a).val < mi then candVal (rep a) bit else false))
      y₁
      ⟨fun _ _ => rfl, fun a bit => by simp [hy₁_na0 a bit]⟩
      fun iIdx hi st ⟨hst_o, hst_na⟩ => by
        let i : Fin (dedupCandCount M q R) := ⟨iIdx, hi⟩
        let copySlot (a : Fin (compiledQueryCount M q R)) : TemplateCircuit q L w (selTotalWires M q w L R T) :=
          (List.finRange L).map fun bit =>
            .toffoli
              (selWriteMatchWire M q w L R T i a)
              (selCandWire M q w L R T i bit)
              (selNAQueryWire M q w L R T a bit)
              (mkBlockWire_ne_of_ge (by unfold offWriteMatch offDedupDP offIsUnique offDupPair; omega))
              (mkBlockWire_ne_of_ge (by
                unfold offWriteMatch offDedupDP offIsUnique offDupPair offCand offDedup offSelDummy offCtrlConsts offNAOut
                omega))
              (mkBlockWire_ne_of_ge (by unfold offCand offDedup offSelDummy offCtrlConsts offNAOut; omega))
        have ha_inv := runClassicalCircuit_finRange_flatMap_inv copySlot
          (fun ma st' =>
            (∀ z, ¬ isSelNAQueryWire M q w L R T z → st' z = y₁ z) ∧
            (∀ (a : Fin (compiledQueryCount M q R)) (bit : Fin L),
              st' (selNAQueryWire M q w L R T a bit) =
                if a.val < ma then
                  (if (rep a).val < iIdx + 1 then candVal (rep a) bit else false)
                else
                  (if (rep a).val < iIdx then candVal (rep a) bit else false)))
          st
          ⟨hst_o, fun a bit => by simp [hst_na a bit]⟩
          fun aIdx ha st' ⟨hsto', hstna'⟩ => by
            let a : Fin (compiledQueryCount M q R) := ⟨aIdx, ha⟩
            let bitEmb (bit : Fin L) : Fin (selTotalWires M q w L R T) :=
              selNAQueryWire M q w L R T a bit
            have hbitEmb_inj : Function.Injective bitEmb := fun _ _ h => by
              have hv := mkBlockWire_inj h; exact Fin.ext (by omega)
            let bitStep (bit : Fin L) : TemplateCircuit q L w (selTotalWires M q w L R T) :=
              [.toffoli
                (selWriteMatchWire M q w L R T i a)
                (selCandWire M q w L R T i bit)
                (selNAQueryWire M q w L R T a bit)
                (mkBlockWire_ne_of_ge (by unfold offWriteMatch offDedupDP offIsUnique offDupPair; omega))
                (mkBlockWire_ne_of_ge (by
                  unfold offWriteMatch offDedupDP offIsUnique offDupPair offCand offDedup offSelDummy offCtrlConsts offNAOut
                  omega))
                (mkBlockWire_ne_of_ge (by unfold offCand offDedup offSelDummy offCtrlConsts offNAOut; omega))]
            have hmap_eq : copySlot a = (List.finRange L).flatMap bitStep :=
              list_map_eq_flatMap_singleton _ _
            rw [hmap_eq]
            obtain ⟨hbo, hbt⟩ := runClassicalCircuit_finRange_pointwise bitStep bitEmb hbitEmb_inj
              (fun bit => if (rep a).val < iIdx + 1 then candVal (rep a) bit else false) st'
              fun bit stb hstb_o hstb_t => by
                have hwm : stb (selWriteMatchWire M q w L R T i a) = decide (i = rep a) := by
                  have hnot_na : ¬ isSelNAQueryWire M q w L R T (selWriteMatchWire M q w L R T i a) := by
                    unfold isSelNAQueryWire; dsimp [selWriteMatchWire]
                    unfold offWriteMatch offDedupDP offIsUnique offDupPair offCand offDedup
                      offSelDummy offCtrlConsts offNAOut; omega
                  rw [hstb_o _ (fun b => mkBlockWire_ne_of_ge (by
                        unfold offWriteMatch offDedupDP offIsUnique offDupPair offCand offDedup
                          offSelDummy offCtrlConsts offNAOut; omega)),
                      hsto' _ hnot_na]
                  by_cases hir : i = rep a
                  · rw [decide_eq_true hir]; exact (hwm_iff i a).mpr hir
                  · rw [decide_eq_false hir]
                    exact Bool.eq_false_iff.mpr fun ht => hir ((hwm_iff i a).mp ht)
                have hcand_b : stb (selCandWire M q w L R T i bit) = candVal i bit := by
                  have hnot_na : ¬ isSelNAQueryWire M q w L R T (selCandWire M q w L R T i bit) := by
                    unfold isSelNAQueryWire; dsimp [selCandWire]
                    unfold offCand offDedup offSelDummy offCtrlConsts offNAOut; omega
                  rw [hstb_o _ (fun b => mkBlockWire_ne_of_ge (by
                        unfold offCand offDedup offSelDummy offCtrlConsts offNAOut; omega)),
                      hsto' _ hnot_na, hy₁_cand i bit]
                have hprev : stb (bitEmb bit) =
                    if (rep a).val < iIdx then candVal (rep a) bit else false := by
                  rw [hstb_t, hstna' a bit]; simp [a]
                dsimp only [bitStep, bitEmb, runClassicalCircuit, List.foldl, runClassicalStep]
                rw [hwm, hcand_b, hprev]
                congr 1
                by_cases hir : i = rep a
                · rw [← hir]
                  have hnot_lt : ¬ ((i : Fin (dedupCandCount M q R)).val < iIdx) := by dsimp [i]; omega
                  have hlt_s : (i : Fin (dedupCandCount M q R)).val < iIdx + 1 := by dsimp [i]; omega
                  simp [hnot_lt, hlt_s]
                · simp only [hir, decide_false, Bool.false_and, Bool.false_xor]
                  have hiff : (rep a).val < iIdx ↔ (rep a).val < iIdx + 1 := by
                    have hne_v : (rep a).val ≠ iIdx := fun h => hir (Fin.ext h.symm)
                    omega
                  by_cases hlt : (rep a).val < iIdx
                  · simp [hlt, hiff.mp hlt]
                  · have hlt' : ¬ ((rep a).val < iIdx + 1) := fun h => hlt (hiff.mpr h)
                    simp [hlt, hlt']
            refine ⟨fun z hz => (hbo z fun b heq =>
                hz ((isSelNAQueryWire_iff M q w L R T z).mpr ⟨a, b, heq⟩)).trans (hsto' z hz),
              fun a' bit' => ?_⟩
            by_cases haa : a' = a
            · subst haa
              have hlt_s : a.val < aIdx + 1 := by dsimp [a]; omega
              rw [show selNAQueryWire M q w L R T a bit' = bitEmb bit' from rfl, hbt bit',
                ite_eq_left_iff.mpr fun h => False.elim (h hlt_s)]
            · have hne_b : ∀ b : Fin L, selNAQueryWire M q w L R T a' bit' ≠ bitEmb b := fun b h => by
                obtain ⟨h1, _⟩ := pairIdx_inj bit'.isLt b.isLt (mkBlockWire_inj h)
                exact haa (Fin.ext h1)
              rw [hbo _ hne_b, hstna' a' bit']
              have hiff : a'.val < aIdx ↔ a'.val < aIdx + 1 := by
                have hav : a'.val ≠ aIdx := fun h => haa (Fin.ext h)
                omega
              by_cases hlt : a'.val < aIdx
              · simp [hlt, hiff.mp hlt]
              · have hlt' : ¬ (a'.val < aIdx + 1) := fun h => hlt (hiff.mpr h)
                simp [hlt, hlt']
        exact ⟨ha_inv.1, fun a bit => by rw [ha_inv.2 a bit]; simp [a.isLt]⟩
    intro a bit
    change runClassicalCircuit ((List.finRange (dedupCandCount M q R)).flatMap copyRow) y₁
      (selNAQueryWire M q w L R T a bit) = _
    rw [hinv.2 a bit]
    simp [(rep a).isLt]
  -- Assemble the 4 guarantees on `y' = runClassicalCircuit (dedupPadCircuit M q w L R T) y`!
  have hy'_na : ∀ (a : Fin (compiledQueryCount M q R)) (bit : Fin L),
      runClassicalCircuit (dedupPadCircuit M q w L R T) y
        (selNAQueryWire M q w L R T a bit) = candVal (rep a) bit := by
    intro a bit
    change (runClassicalCircuit (dedupComputeCircuit M q w L R T ++
      dedupCopyCircuit M q w L R T ++ (dedupComputeCircuit M q w L R T).reverse) y)
        (selNAQueryWire M q w L R T a bit) = _
    have hna : isSelNAQueryWire M q w L R T (selNAQueryWire M q w L R T a bit) :=
      (isSelNAQueryWire_iff M q w L R T _).mpr ⟨a, bit, rfl⟩
    rw [hmcu]
    simp only [hna, ↓reduceIte, ← hy₁_eq]
    exact hcopy_eval a bit
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    change (runClassicalCircuit (dedupComputeCircuit M q w L R T ++
      dedupCopyCircuit M q w L R T ++ (dedupComputeCircuit M q w L R T).reverse) y) z = y z
    rw [hmcu]
    simp [hz]
  · intro a
    simp_rw [hy'_na a]
    exact hcandVal_lt_M (rep a)
  · intro a₁ a₂ heq
    simp_rw [hy'_na] at heq
    have hcand_eq : candVal (rep a₁) = candVal (rep a₂) := bitVecToNat_injective heq
    by_contra hne
    have hrep_ne : rep a₁ ≠ rep a₂ := fun hr => hne (Fin.ext (by
      rw [← (hrep a₁).2, ← (hrep a₂).2, hr]))
    rcases Nat.lt_trichotomy (rep a₁).val (rep a₂).val with hlt | hv | hgt
    · exact (of_decide_eq_true (hrep a₂).1) (rep a₁) hlt hcand_eq.symm
    · exact hrep_ne (Fin.ext hv)
    · exact (of_decide_eq_true (hrep a₁).1) (rep a₂) hgt hcand_eq
  · intro r s
    let idx : Fin (dedupCandCount M q R) :=
      ⟨r.val * q + s.val, by have := pairIdx_lt r.isLt s.isLt; unfold dedupCandCount; omega⟩
    obtain ⟨i₀, hi₀_le, hi₀_fo, hi₀_eq⟩ := exists_firstOcc_eq candVal idx
    have hi₀_lt_Rq : i₀.val < R * q :=
      Nat.lt_of_le_of_lt hi₀_le (pairIdx_lt r.isLt s.isLt)
    have ha_lt := uniquePrefixCount_lt_compiledQueryCount candVal hcandVal_lt_M i₀ hi₀_lt_Rq hi₀_fo
    let a : Fin (compiledQueryCount M q R) := ⟨uniquePrefixCount candVal i₀.val, ha_lt⟩
    have hi₀_rep : i₀ = rep a :=
      uniquePrefixCount_unique_slot candVal ⟨hi₀_fo, rfl⟩ (hrep a)
    refine ⟨a, fun bit => ?_⟩
    rw [hy'_na a bit, ← hi₀_rep]
    exact congrFun (hi₀_eq.trans (hcandVal_sampled r s)) bit

end DedupSemantics


/-! ## 6. Classical & Diagonal Semantics of `verifyTemplate` Subcircuits -/

section VerifySubcircuitSemantics

variable (M q w L R T : ℕ)

theorem isClassicalCircuit_estScheduleComputeCircuit (r : Fin R) :
    IsClassicalCircuit (estScheduleComputeCircuit M q w L R T r) := by
  unfold estScheduleComputeCircuit
  refine isClassicalCircuit_append (isClassicalCircuit_append ?_ ?_) ?_
  · refine isClassicalCircuit_flatMap _ _ fun j _ => ?_
    exact isClassicalCircuit_eqBitBlockCircuit _ _ _ _ _ _ _ _ _
  · exact isClassicalCircuit_oneHotCountCircuit _ _ _
  · refine isClassicalCircuit_flatMap _ _ fun n _ =>
      isClassicalCircuit_flatMap _ _ fun k _ => ?_
    by_cases hkn : k.val < integerGroverSteps q T n.val
    · simp only [hkn, ↓reduceIte]; intro g hg; simp only [List.mem_singleton] at hg; subst hg; rfl
    · simp only [hkn, ↓reduceIte]; exact isClassicalCircuit_nil

/-- Predicate identifying the temporary schedule block `[offEstHit, offEqScrQL)`
(`estHit`, `estDP`, `runStep`) in `verTotalWires`. -/
def isEstSchedWire (z : Fin (verTotalWires M q w L R T)) : Prop :=
  offEstHit M q w L R T ≤ z.val ∧ z.val < offEqScrQL M q w L R T

instance : DecidablePred (isEstSchedWire M q w L R T) :=
  fun z => inferInstanceAs (Decidable (_ ≤ z.val ∧ z.val < _))

/-- Exact computational-basis evaluation of `estScheduleComputeCircuit r`:
starting with `[offEstHit, offRejRes)` (`estHit`, `estDP`, `runStep`, `eqScrQL`) initialized to
`false`, sets every `selRunStepWire k` (`k : Fin T`) to
`decide (k.val < integerGroverSteps q T N_r)` where `N_r` is the number of estimation trials
`j : Fin T` matching `selPathWire r`, while leaving all wires outside `[offEstHit, offEqScrQL)`
(including `eqScrQL`!) equal to `y`. -/
theorem runClassicalCircuit_estScheduleComputeCircuit (r : Fin R)
    (y : QubitBasis (verTotalWires M q w L R T))
    (hsched_zero : ∀ z : Fin (verTotalWires M q w L R T),
      offEstHit M q w L R T ≤ z.val → z.val < offRejRes M q w L R T → y z = false) :
    let y' := runClassicalCircuit (estScheduleComputeCircuit M q w L R T r) y
    let N_r := (Finset.univ.filter fun j : Fin T =>
      ∀ (s : Fin q) (bit : Fin L),
        y (vWire M q w L R T (selEstPathWire M q w L R T r j s bit)) =
          y (vWire M q w L R T (selPathWire M q w L R T r s bit))).card
    (∀ z : Fin (verTotalWires M q w L R T), ¬ isEstSchedWire M q w L R T z → y' z = y z) ∧
    (∀ k : Fin T,
      y' (vWire M q w L R T (selRunStepWire M q w L R T k)) =
        decide (k.val < integerGroverSteps q T N_r)) := by
  dsimp only [estScheduleComputeCircuit]
  rw [runClassicalCircuit_append, runClassicalCircuit_append]
  -- Step 1: `hitComp` sets `estHit j = decide (estPath r j == selPath r)`.
  let hitStep (j : Fin T) : TemplateCircuit q L w (verTotalWires M q w L R T) :=
    let aFn (idx : Fin (q * L)) : Fin (verTotalWires M q w L R T) :=
      have hL : 0 < L := by
        have hqL : 0 < q * L := Nat.zero_lt_of_lt idx.isLt
        exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at hqL
      vWire M q w L R T
        (selEstPathWire M q w L R T r j ⟨idx.val / L, (Nat.div_lt_iff_lt_mul hL).mpr idx.isLt⟩
          ⟨idx.val % L, Nat.mod_lt _ hL⟩)
    let bFn (idx : Fin (q * L)) : Fin (verTotalWires M q w L R T) :=
      have hL : 0 < L := by
        have hqL : 0 < q * L := Nat.zero_lt_of_lt idx.isLt
        exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at hqL
      vWire M q w L R T
        (selPathWire M q w L R T r ⟨idx.val / L, (Nat.div_lt_iff_lt_mul hL).mpr idx.isLt⟩
          ⟨idx.val % L, Nat.mod_lt _ hL⟩)
    eqBitBlockCircuit aFn bFn (verEqScrQLEmb M q w L R T)
      (vWire M q w L R T (selEstHitWire M q w L R T j))
      (fun _ _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
        unfold offEqScrQL offRunStep offEstDP offEstHit offVerifyScr offRoundSim; omega)))
      (fun _ _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
        unfold offEqScrQL offRunStep offEstDP offEstHit offVerifyScr offRoundSim offEstDummy
          offDedup; omega)))
      (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
        unfold offEstHit offVerifyScr offRoundSim; omega)))
      (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
        unfold offEstHit offVerifyScr offRoundSim offEstDummy offDedup; omega)))
      (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
        unfold offEqScrQL offRunStep offEstDP; omega)))
  let hitTarg (j : Fin T) : Fin (verTotalWires M q w L R T) :=
    vWire M q w L R T (selEstHitWire M q w L R T j)
  have hhitTarg_inj : Function.Injective hitTarg := fun _ _ h =>
    Fin.ext (mkBlockWire_inj (liftSelWire_injective h))
  let hitVal (j : Fin T) : Bool :=
    decide (∀ (s : Fin q) (bit : Fin L),
      y (vWire M q w L R T (selEstPathWire M q w L R T r j s bit)) =
        y (vWire M q w L R T (selPathWire M q w L R T r s bit)))
  obtain ⟨hy1_o, hy1_h⟩ := runClassicalCircuit_finRange_pointwise hitStep hitTarg hhitTarg_inj
    hitVal y fun j stj hstj_o hstj_t => by
      have ht0 : stj (hitTarg j) = false := by
        rw [hstj_t]
        exact hsched_zero _ (by dsimp [hitTarg, vWire, selEstHitWire]; omega)
          (by dsimp [hitTarg, vWire, selEstHitWire]
              unfold offRejRes offEqScrQL offRunStep offEstDP; omega)
      have hscr0 : ∀ s : Fin (2 * (q * L) + 1), stj (verEqScrQLEmb M q w L R T s) = false := by
        intro s
        change stj (vWire M q w L R T (selEqScrQLWire M q w L R T s)) = false
        rw [hstj_o _ (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
              unfold offEqScrQL offRunStep offEstDP; omega)))]
        exact hsched_zero _
          (by dsimp [vWire, selEqScrQLWire]; unfold offEqScrQL offRunStep offEstDP; omega)
          (by dsimp [vWire, selEqScrQLWire]; unfold offRejRes; omega)
      dsimp only [hitStep, hitTarg]
      rw [runClassicalCircuit_eqBitBlockCircuit _ _ _ _ _ _ _ _ _ stj hscr0, ht0, Bool.xor_false]
      congr 1
      have hiff :
          (∀ idx : Fin (q * L),
            have hL : 0 < L := by
              have hqL : 0 < q * L := Nat.zero_lt_of_lt idx.isLt
              exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at hqL
            stj (vWire M q w L R T (selEstPathWire M q w L R T r j
              ⟨idx.val / L, (Nat.div_lt_iff_lt_mul hL).mpr idx.isLt⟩
              ⟨idx.val % L, Nat.mod_lt _ hL⟩)) =
            stj (vWire M q w L R T (selPathWire M q w L R T r
              ⟨idx.val / L, (Nat.div_lt_iff_lt_mul hL).mpr idx.isLt⟩
              ⟨idx.val % L, Nat.mod_lt _ hL⟩))) ↔
          (∀ (s : Fin q) (bit : Fin L),
            y (vWire M q w L R T (selEstPathWire M q w L R T r j s bit)) =
              y (vWire M q w L R T (selPathWire M q w L R T r s bit))) := by
        have hest_y : ∀ (s : Fin q) (bit : Fin L),
            stj (vWire M q w L R T (selEstPathWire M q w L R T r j s bit)) =
              y (vWire M q w L R T (selEstPathWire M q w L R T r j s bit)) := fun s bit =>
          hstj_o _ fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
            unfold offEstHit offVerifyScr offRoundSim; omega))
        have hsel_y : ∀ (s : Fin q) (bit : Fin L),
            stj (vWire M q w L R T (selPathWire M q w L R T r s bit)) =
              y (vWire M q w L R T (selPathWire M q w L R T r s bit)) := fun s bit =>
          hstj_o _ fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
            unfold offEstHit offVerifyScr offRoundSim offEstDummy offDedup; omega))
        constructor
        · intro hall s bit
          let idx : Fin (q * L) := ⟨s.val * L + bit.val, pairIdx_lt s.isLt bit.isLt⟩
          have hL : 0 < L := Nat.zero_lt_of_lt bit.isLt
          have hdiv : idx.val / L = s.val := by
            dsimp [idx]; rw [Nat.mul_comm s.val L, Nat.mul_add_div hL,
              Nat.div_eq_of_lt bit.isLt, Nat.add_zero]
          have hmod : idx.val % L = bit.val := by
            dsimp [idx]; rw [Nat.mul_comm s.val L, Nat.mul_add_mod, Nat.mod_eq_of_lt bit.isLt]
          have hidx := hall idx
          dsimp only at hidx
          rw [hest_y, hsel_y] at hidx
          have h1 : (⟨idx.val / L, (Nat.div_lt_iff_lt_mul hL).mpr idx.isLt⟩ : Fin q) = s :=
            Fin.ext hdiv
          have h2 : (⟨idx.val % L, Nat.mod_lt _ hL⟩ : Fin L) = bit := Fin.ext hmod
          rwa [h1, h2] at hidx
        · intro hall idx
          dsimp only
          rw [hest_y, hsel_y]
          exact hall _ _
      exact decide_eq_decide.mpr hiff
  set y1 := runClassicalCircuit ((List.finRange T).flatMap hitStep) y
  -- Step 2: `popDP` on `y1`.
  have hdp0 : ∀ p : Fin (T + 1) × Fin (T + 1), y1 (verEstDPEmb M q w L R T p) = false := by
    intro p
    change y1 (vWire M q w L R T (selEstDPWire M q w L R T p)) = false
    rw [hy1_o _ (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by unfold offEstDP; omega)))]
    exact hsched_zero _
      (by dsimp [vWire, selEstDPWire]; unfold offEstDP; omega)
      (by have := pairIdx_lt p.1.isLt p.2.isLt
          dsimp [vWire, selEstDPWire]; unfold offRejRes offEqScrQL offRunStep offEstDP; omega)
  have hy2 := runClassicalCircuit_oneHotCountCircuit (q := q) (L := L) (w := w)
    (fun j : Fin T => vWire M q w L R T (selEstHitWire M q w L R T j))
    (verEstDPEmb M q w L R T)
    (fun _ _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by unfold offEstDP; omega)))
    y1 hdp0
  set y2 := runClassicalCircuit
    (oneHotCountCircuit (fun j : Fin T => vWire M q w L R T (selEstHitWire M q w L R T j))
      (verEstDPEmb M q w L R T) _) y1
  have hy2_o : ∀ z, (∀ p : Fin (T + 1) × Fin (T + 1),
      vWire M q w L R T (selEstDPWire M q w L R T p) ≠ z) → y2 z = y1 z := hy2.1
  let N_r := (Finset.univ.filter fun j : Fin T =>
    ∀ (s : Fin q) (bit : Fin L),
      y (vWire M q w L R T (selEstPathWire M q w L R T r j s bit)) =
        y (vWire M q w L R T (selPathWire M q w L R T r s bit))).card
  have hy2_last : ∀ n : Fin (T + 1),
      y2 (vWire M q w L R T (selEstDPWire M q w L R T (Fin.last T, n))) =
        decide (N_r = n.val) := by
    intro n
    have h1 := hy2.2 (Fin.last T) n
    change y2 (vWire M q w L R T (selEstDPWire M q w L R T (Fin.last T, n))) = _ at h1
    rw [h1]
    congr 2
    refine Finset.card_bij (fun j _ => j) ?_ (fun _ _ _ _ h => h) ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hh := hy1_h j
      change y1 (vWire M q w L R T (selEstHitWire M q w L R T j)) = hitVal j at hh
      rw [hh] at hj
      exact of_decide_eq_true hj.2
    · intro j hj
      refine ⟨j, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hh := hy1_h j
      change y1 (vWire M q w L R T (selEstHitWire M q w L R T j)) = hitVal j at hh
      exact ⟨j.isLt, hh.trans (decide_eq_true hj)⟩
  have hy2_rs0 : ∀ k : Fin T,
      y2 (vWire M q w L R T (selRunStepWire M q w L R T k)) = false := by
    intro k
    rw [hy2_o _ (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by unfold offRunStep; omega))),
        hy1_o _ (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
          unfold offRunStep offEstDP; omega)))]
    exact hsched_zero _
      (by dsimp [vWire, selRunStepWire]; unfold offRunStep offEstDP; omega)
      (by dsimp [vWire, selRunStepWire]; unfold offRejRes offEqScrQL; omega)
  -- Step 3: `thresh` across `n : Fin (T + 1)` and `k : Fin T`.
  let threshRow (n : Fin (T + 1)) : TemplateCircuit q L w (verTotalWires M q w L R T) :=
    (List.finRange T).flatMap fun k =>
      if k.val < integerGroverSteps q T n.val then
        [.cnot (vWire M q w L R T (selEstDPWire M q w L R T (Fin.last T, n)))
           (vWire M q w L R T (selRunStepWire M q w L R T k))
           (vWire_ne M q w L R T (mkBlockWire_ne_of_le (by unfold offRunStep; omega)))]
      else []
  have hN_lt : N_r < T + 1 := Nat.lt_succ_of_le (le_trans (Finset.card_le_univ _) (by simp))
  have hthresh := runClassicalCircuit_finRange_flatMap_inv threshRow
    (fun mn st =>
      (∀ z, (∀ k : Fin T, z ≠ vWire M q w L R T (selRunStepWire M q w L R T k)) → st z = y2 z) ∧
      (∀ k : Fin T,
        st (vWire M q w L R T (selRunStepWire M q w L R T k)) =
          if N_r < mn then decide (k.val < integerGroverSteps q T N_r) else false))
    y2
    ⟨fun _ _ => rfl, fun k => by simp [hy2_rs0 k]⟩
    fun nIdx hn st ⟨hst_o, hst_r⟩ => by
      let n : Fin (T + 1) := ⟨nIdx, hn⟩
      let rsTarg (k : Fin T) : Fin (verTotalWires M q w L R T) :=
        vWire M q w L R T (selRunStepWire M q w L R T k)
      have hrsTarg_inj : Function.Injective rsTarg := fun _ _ h =>
        Fin.ext (mkBlockWire_inj (liftSelWire_injective h))
      let rsStep (k : Fin T) : TemplateCircuit q L w (verTotalWires M q w L R T) :=
        if k.val < integerGroverSteps q T nIdx then
          [.cnot (vWire M q w L R T (selEstDPWire M q w L R T (Fin.last T, n)))
             (vWire M q w L R T (selRunStepWire M q w L R T k))
             (vWire_ne M q w L R T (mkBlockWire_ne_of_le (by unfold offRunStep; omega)))]
        else []
      obtain ⟨hko, hkt⟩ := runClassicalCircuit_finRange_pointwise rsStep rsTarg hrsTarg_inj
        (fun k => if N_r < nIdx + 1 then decide (k.val < integerGroverSteps q T N_r) else false)
        st fun k stk hstk_o hstk_t => by
          have hdp_n : stk (vWire M q w L R T (selEstDPWire M q w L R T (Fin.last T, n))) =
              decide (N_r = nIdx) := by
            rw [hstk_o _ (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
                  unfold offRunStep; omega))),
                hst_o _ (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
                  unfold offRunStep; omega))),
                hy2_last n]
          have hcur : stk (rsTarg k) =
              if N_r < nIdx then decide (k.val < integerGroverSteps q T N_r) else false := by
            rw [hstk_t, hst_r k]
          dsimp only [rsStep, rsTarg]
          by_cases hkn : k.val < integerGroverSteps q T nIdx
          · simp only [hkn, ↓reduceIte, runClassicalCircuit, List.foldl, runClassicalStep]
            rw [hdp_n, hcur]
            congr 1
            by_cases hNn : N_r = nIdx
            · subst hNn
              simp [hkn]
            · simp only [hNn, decide_false, Bool.false_xor]
              have hiff : N_r < nIdx ↔ N_r < nIdx + 1 := by omega
              by_cases hlt : N_r < nIdx
              · simp [hlt, hiff.mp hlt]
              · have hlt' : ¬ (N_r < nIdx + 1) := fun h => hlt (hiff.mpr h)
                simp [hlt, hlt']
          · simp only [hkn, ↓reduceIte, runClassicalCircuit_nil]
            funext z
            by_cases hzz : z = vWire M q w L R T (selRunStepWire M q w L R T k)
            · subst hzz
              change stk (rsTarg k) = updateWire stk (rsTarg k) _ (rsTarg k)
              simp only [updateWire, ↓reduceIte, hcur]
              by_cases hNn : N_r = nIdx
              · subst hNn; simp [hkn]
              · have hiff : N_r < nIdx ↔ N_r < nIdx + 1 := by omega
                by_cases hlt : N_r < nIdx
                · simp [hlt, hiff.mp hlt]
                · have hlt' : ¬ (N_r < nIdx + 1) := fun h => hlt (hiff.mpr h)
                  simp [hlt, hlt']
            · simp [updateWire, hzz]
      exact ⟨fun z hz => (hko z hz).trans (hst_o z hz), fun k => hkt k⟩
  refine ⟨?_, ?_⟩
  · intro z hz
    unfold isEstSchedWire at hz
    have hnot_rs : ∀ k : Fin T, z ≠ vWire M q w L R T (selRunStepWire M q w L R T k) := by
      intro k heq; apply hz; subst heq
      dsimp [vWire, selRunStepWire]; unfold offEqScrQL offRunStep offEstDP; omega
    have hnot_dp : ∀ p : Fin (T + 1) × Fin (T + 1),
        vWire M q w L R T (selEstDPWire M q w L R T p) ≠ z := by
      intro p heq; apply hz; subst heq
      have := pairIdx_lt p.1.isLt p.2.isLt
      dsimp [vWire, selEstDPWire]; unfold offEqScrQL offRunStep offEstDP; omega
    have hnot_hit : ∀ j : Fin T, z ≠ vWire M q w L R T (selEstHitWire M q w L R T j) := by
      intro j heq; apply hz; subst heq
      dsimp [vWire, selEstHitWire]; unfold offEqScrQL offRunStep offEstDP; omega
    exact (hthresh.1 z hnot_rs).trans ((hy2_o z hnot_dp).trans (hy1_o z hnot_hit))
  · intro k
    rw [hthresh.2 k, ite_eq_left_iff.mpr fun hn => False.elim (hn hN_lt)]

/-! ### Proof-Wire Multiplexer (`routeSwapCircuit`) -/

theorem isClassicalCircuit_routeSwapCircuit (r : Fin R) :
    IsClassicalCircuit (routeSwapCircuit M q w L R T r) := by
  unfold routeSwapCircuit
  refine isClassicalCircuit_flatMap _ _ fun s _ =>
    isClassicalCircuit_flatMap _ _ fun a _ => ?_
  dsimp only
  exact isClassicalCircuit_append
    (isClassicalCircuit_append
      (isClassicalCircuit_eqBitBlockCircuit _ _ _ _ _ _ _ _ _)
      (isClassicalCircuit_cswapCircuit _ _ _ _ _ _))
    (isClassicalCircuit_reverse (isClassicalCircuit_eqBitBlockCircuit _ _ _ _ _ _ _ _ _))

/-- Exact swap action of `routeSwapCircuit r` when the non-adaptive query tuple is injective and
round `r`'s query path `S_r` maps each `s : Fin q` to `slot s : Fin (compiledQueryCount M q R)`
via an injective slot assignment `slot` (while `eqScrL` and `routeMatchWire` start at `false`):
swaps `selActivePfWire r s` with `verProofWire (slot s)` for every `s : Fin q` and leaves all
other wires fixed. -/
theorem runClassicalCircuit_routeSwapCircuit (r : Fin R)
    (slot : Fin q ↪ Fin (compiledQueryCount M q R))
    (y : QubitBasis (verTotalWires M q w L R T))
    (hmatch_iff : ∀ (s : Fin q) (a : Fin (compiledQueryCount M q R)),
      (∀ bit : Fin L,
        y (vWire M q w L R T (selPathWire M q w L R T r s bit)) =
          y (vWire M q w L R T (selNAQueryWire M q w L R T a bit))) ↔
        a = slot s)
    (hscrL_zero : ∀ s : Fin (2 * L + 1), y (verEqScrLEmb M q w L R T s) = false)
    (hrm_zero : y (vWire M q w L R T (selRouteMatchWire M q w L R T)) = false) :
    let y' := runClassicalCircuit (routeSwapCircuit M q w L R T r) y
    (∀ s : Fin q,
      y' (vWire M q w L R T (selActivePfWire M q w L R T r s)) =
        y (verProofWire M q w L R T (slot s))) ∧
    (∀ s : Fin q,
      y' (verProofWire M q w L R T (slot s)) =
        y (vWire M q w L R T (selActivePfWire M q w L R T r s))) ∧
    (∀ z : Fin (verTotalWires M q w L R T),
      (∀ s : Fin q, z ≠ vWire M q w L R T (selActivePfWire M q w L R T r s)) →
      (∀ s : Fin q, z ≠ verProofWire M q w L R T (slot s)) →
      y' z = y z) := by
  let outerStep (s : Fin q) : TemplateCircuit q L w (verTotalWires M q w L R T) :=
    (List.finRange (compiledQueryCount M q R)).flatMap fun a =>
      let cmp : TemplateCircuit q L w (verTotalWires M q w L R T) :=
        eqBitBlockCircuit
          (fun bit : Fin L => vWire M q w L R T (selPathWire M q w L R T r s bit))
          (fun bit : Fin L => vWire M q w L R T (selNAQueryWire M q w L R T a bit))
          (verEqScrLEmb M q w L R T)
          (vWire M q w L R T (selRouteMatchWire M q w L R T))
          (fun _ _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
            unfold offEqScrL offWriteMatch offDedupDP offIsUnique offDupPair offCand offDedup
            omega)))
          (fun _ _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
            unfold offEqScrL offWriteMatch offDedupDP offIsUnique offDupPair offCand offDedup
              offSelDummy offCtrlConsts offNAOut; omega)))
          (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
            unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit
              offVerifyScr offRoundSim offEstDummy offDedup; omega)))
          (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
            unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit
              offVerifyScr offRoundSim offEstDummy offDedup offSelDummy offCtrlConsts offNAOut
            omega)))
          (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
            have h1 := offPrefScrC_end M q w L R
            unfold offPrefScrC at h1
            unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit
              offVerifyScr offRoundSim
            omega)))
      cmp ++
        cswapCircuit
          (vWire M q w L R T (selRouteMatchWire M q w L R T))
          (vWire M q w L R T (selActivePfWire M q w L R T r s))
          (verProofWire M q w L R T a)
          (vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
            unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit
              offVerifyScr; omega)))
          (vWire_ne_verProof M q w L R T _ a)
          (vWire_ne_verProof M q w L R T _ a) ++
        cmp.reverse
  -- Helper for one `(s, a)` pair on any state `st` having `eqScrL = false`, `routeMatch = false`,
  -- and agreeing with `y` on `selPathWire` and `selNAQueryWire`.
  have hpair_eval : ∀ (s : Fin q) (a : Fin (compiledQueryCount M q R)) (st : QubitBasis (verTotalWires M q w L R T)),
      (∀ bit : Fin L, st (vWire M q w L R T (selPathWire M q w L R T r s bit)) =
        y (vWire M q w L R T (selPathWire M q w L R T r s bit))) →
      (∀ bit : Fin L, st (vWire M q w L R T (selNAQueryWire M q w L R T a bit)) =
        y (vWire M q w L R T (selNAQueryWire M q w L R T a bit))) →
      (∀ k : Fin (2 * L + 1), st (verEqScrLEmb M q w L R T k) = false) →
      st (vWire M q w L R T (selRouteMatchWire M q w L R T)) = false →
      let cmp : TemplateCircuit q L w (verTotalWires M q w L R T) :=
        eqBitBlockCircuit
          (fun bit : Fin L => vWire M q w L R T (selPathWire M q w L R T r s bit))
          (fun bit : Fin L => vWire M q w L R T (selNAQueryWire M q w L R T a bit))
          (verEqScrLEmb M q w L R T)
          (vWire M q w L R T (selRouteMatchWire M q w L R T))
          (fun _ _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
            unfold offEqScrL offWriteMatch offDedupDP offIsUnique offDupPair offCand offDedup
            omega)))
          (fun _ _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
            unfold offEqScrL offWriteMatch offDedupDP offIsUnique offDupPair offCand offDedup
              offSelDummy offCtrlConsts offNAOut; omega)))
          (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
            unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit
              offVerifyScr offRoundSim offEstDummy offDedup; omega)))
          (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
            unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit
              offVerifyScr offRoundSim offEstDummy offDedup offSelDummy offCtrlConsts offNAOut
            omega)))
          (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
            have h1 := offPrefScrC_end M q w L R
            unfold offPrefScrC at h1
            unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit
              offVerifyScr offRoundSim
            omega)))
      let csw := cswapCircuit
        (vWire M q w L R T (selRouteMatchWire M q w L R T))
        (vWire M q w L R T (selActivePfWire M q w L R T r s))
        (verProofWire M q w L R T a)
        (vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
          unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit
            offVerifyScr; omega)))
        (vWire_ne_verProof M q w L R T _ a)
        (vWire_ne_verProof M q w L R T _ a)
      runClassicalCircuit (cmp ++ csw ++ cmp.reverse) st =
        if a = slot s then
          updateWire
            (updateWire st (vWire M q w L R T (selActivePfWire M q w L R T r s))
              (st (verProofWire M q w L R T a)))
            (verProofWire M q w L R T a)
            (st (vWire M q w L R T (selActivePfWire M q w L R T r s)))
        else st := by
    intro s a st hpath hna hscr0 hrm0 cmp csw
    let isT (z : Fin (verTotalWires M q w L R T)) : Prop :=
      z = vWire M q w L R T (selActivePfWire M q w L R T r s) ∨ z = verProofWire M q w L R T a
    have : DecidablePred isT := fun z => inferInstanceAs (Decidable (_ ∨ _))
    have hdisj_cmp : ∀ z, isT z → ∀ g ∈ cmp, stepDisjointWire g z := by
      intro z hz
      rcases hz with rfl | rfl
      · exact stepDisjointWire_eqBitBlockCircuit _ _ _ _ _ _ _ _ _ _
          (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
            unfold offRoundSim offEstDummy offDedup; omega)))
          (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
            unfold offRoundSim offEstDummy offDedup offSelDummy offCtrlConsts offNAOut; omega)))
          (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
            have h1 := offPrefScrC_end M q w L R; unfold offPrefScrC at h1
            unfold offRoundSim; omega)))
          (vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
            unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit
              offVerifyScr; omega)))
      · exact stepDisjointWire_eqBitBlockCircuit _ _ _ _ _ _ _ _ _ _
          (fun _ => (vWire_ne_verProof M q w L R T _ a).symm)
          (fun _ => (vWire_ne_verProof M q w L R T _ a).symm)
          (fun _ => (vWire_ne_verProof M q w L R T _ a).symm)
          (vWire_ne_verProof M q w L R T _ a).symm
    have hcopy_csw : ∀ (u : QubitBasis (verTotalWires M q w L R T)) z,
        ¬ isT z → runClassicalCircuit csw u z = u z := by
      intro u z hz
      dsimp [csw]; rw [runClassicalCircuit_cswapCircuit]
      have h1 : z ≠ vWire M q w L R T (selActivePfWire M q w L R T r s) := fun h => hz (Or.inl h)
      have h2 : z ≠ verProofWire M q w L R T a := fun h => hz (Or.inr h)
      by_cases hc : u (vWire M q w L R T (selRouteMatchWire M q w L R T))
      · simp [hc, updateWire, h1, h2]
      · simp [hc]
    rw [runClassicalCircuit_compute_multiCopy_uncompute cmp csw isT hdisj_cmp hcopy_csw st]
    have hcmp_st : runClassicalCircuit cmp st =
        updateWire st (vWire M q w L R T (selRouteMatchWire M q w L R T))
          (decide (a = slot s)) := by
      dsimp [cmp]
      rw [runClassicalCircuit_eqBitBlockCircuit _ _ _ _ _ _ _ _ _ st hscr0, hrm0, Bool.xor_false]
      congr 1
      have hiff : (∀ bit : Fin L,
          st (vWire M q w L R T (selPathWire M q w L R T r s bit)) =
            st (vWire M q w L R T (selNAQueryWire M q w L R T a bit))) ↔ a = slot s := by
        simp_rw [hpath, hna]
        exact hmatch_iff s a
      exact decide_eq_decide.mpr hiff
    rw [hcmp_st]
    dsimp [csw]
    rw [runClassicalCircuit_cswapCircuit]
    have hrm_val : updateWire st (vWire M q w L R T (selRouteMatchWire M q w L R T))
        (decide (a = slot s)) (vWire M q w L R T (selRouteMatchWire M q w L R T)) =
        decide (a = slot s) := by simp [updateWire]
    have hne_arm : vWire M q w L R T (selActivePfWire M q w L R T r s) ≠
        vWire M q w L R T (selRouteMatchWire M q w L R T) :=
      vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
        unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit
          offVerifyScr; omega))
    have hne_pfrm : verProofWire M q w L R T a ≠
        vWire M q w L R T (selRouteMatchWire M q w L R T) :=
      (vWire_ne_verProof M q w L R T _ a).symm
    have hact_val : updateWire st (vWire M q w L R T (selRouteMatchWire M q w L R T))
        (decide (a = slot s)) (vWire M q w L R T (selActivePfWire M q w L R T r s)) =
        st (vWire M q w L R T (selActivePfWire M q w L R T r s)) := by
      simp [updateWire, hne_arm]
    have hpf_val : updateWire st (vWire M q w L R T (selRouteMatchWire M q w L R T))
        (decide (a = slot s)) (verProofWire M q w L R T a) =
        st (verProofWire M q w L R T a) := by
      simp [updateWire, hne_pfrm]
    rw [hrm_val, hact_val, hpf_val]
    funext z
    by_cases has : a = slot s
    · subst has
      simp only [decide_true, ↓reduceIte]
      by_cases hz : isT z
      · simp only [hz, ↓reduceIte]
        rcases hz with rfl | rfl
        · simp [updateWire, vWire_ne_verProof M q w L R T _ (slot s)]
        · simp [updateWire]
      · have h1 : z ≠ vWire M q w L R T (selActivePfWire M q w L R T r s) := fun h => hz (Or.inl h)
        have h2 : z ≠ verProofWire M q w L R T (slot s) := fun h => hz (Or.inr h)
        simp [hz, updateWire, h1, h2]
    · simp only [has, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hz : isT z
      · simp only [hz, ↓reduceIte]
        rcases hz with rfl | rfl
        · simp [updateWire, hne_arm]
        · simp [updateWire, hne_pfrm]
      · simp [hz]
  -- Now run the outer loop over `s : Fin q` and inner loop over `a : Fin (compiledQueryCount M q R)`!
  have houter := runClassicalCircuit_finRange_flatMap_inv outerStep
    (fun ms st =>
      (∀ s : Fin q, st (vWire M q w L R T (selActivePfWire M q w L R T r s)) =
        if s.val < ms then y (verProofWire M q w L R T (slot s))
        else y (vWire M q w L R T (selActivePfWire M q w L R T r s))) ∧
      (∀ s : Fin q, st (verProofWire M q w L R T (slot s)) =
        if s.val < ms then y (vWire M q w L R T (selActivePfWire M q w L R T r s))
        else y (verProofWire M q w L R T (slot s))) ∧
      (∀ z,
        (∀ s : Fin q, z ≠ vWire M q w L R T (selActivePfWire M q w L R T r s)) →
        (∀ s : Fin q, z ≠ verProofWire M q w L R T (slot s)) →
        st z = y z))
    y
    ⟨fun _ => by simp, fun _ => by simp, fun _ _ _ => rfl⟩
    fun sIdx hs st ⟨hst_act, hst_pf, hst_o⟩ => by
      let s0 : Fin q := ⟨sIdx, hs⟩
      -- Inner loop over `a : Fin (compiledQueryCount M q R)`: swaps only at `a = slot s0`!
      have hinner := runClassicalCircuit_finRange_flatMap_inv
        (fun a : Fin (compiledQueryCount M q R) =>
          let cmp : TemplateCircuit q L w (verTotalWires M q w L R T) :=
            eqBitBlockCircuit
              (fun bit : Fin L => vWire M q w L R T (selPathWire M q w L R T r s0 bit))
              (fun bit : Fin L => vWire M q w L R T (selNAQueryWire M q w L R T a bit))
              (verEqScrLEmb M q w L R T)
              (vWire M q w L R T (selRouteMatchWire M q w L R T))
              (fun _ _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
                unfold offEqScrL offWriteMatch offDedupDP offIsUnique offDupPair offCand offDedup
                omega)))
              (fun _ _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
                unfold offEqScrL offWriteMatch offDedupDP offIsUnique offDupPair offCand offDedup
                  offSelDummy offCtrlConsts offNAOut; omega)))
              (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
                unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP
                  offEstHit offVerifyScr offRoundSim offEstDummy offDedup; omega)))
              (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
                unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP
                  offEstHit offVerifyScr offRoundSim offEstDummy offDedup offSelDummy
                  offCtrlConsts offNAOut; omega)))
              (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
                have h1 := offPrefScrC_end M q w L R; unfold offPrefScrC at h1
                unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP
                  offEstHit offVerifyScr offRoundSim; omega)))
          cmp ++
            cswapCircuit
              (vWire M q w L R T (selRouteMatchWire M q w L R T))
              (vWire M q w L R T (selActivePfWire M q w L R T r s0))
              (verProofWire M q w L R T a)
              (vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
                unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP
                  offEstHit offVerifyScr; omega)))
              (vWire_ne_verProof M q w L R T _ a)
              (vWire_ne_verProof M q w L R T _ a) ++
            cmp.reverse)
        (fun ma sta =>
          sta = if (slot s0).val < ma then
            updateWire
              (updateWire st (vWire M q w L R T (selActivePfWire M q w L R T r s0))
                (st (verProofWire M q w L R T (slot s0))))
              (verProofWire M q w L R T (slot s0))
              (st (vWire M q w L R T (selActivePfWire M q w L R T r s0)))
          else st)
        st (by simp)
        fun aIdx ha sta hsta_eq => by
          let a : Fin (compiledQueryCount M q R) := ⟨aIdx, ha⟩
          have hsta_non : ∀ z,
              (∀ s : Fin q, z ≠ vWire M q w L R T (selActivePfWire M q w L R T r s)) →
              (∀ s : Fin q, z ≠ verProofWire M q w L R T (slot s)) →
              sta z = y z := by
            intro z h1 h2
            rw [hsta_eq]
            by_cases hlt : (slot s0).val < aIdx
            · simp [hlt, updateWire, h1 s0, h2 s0, hst_o z h1 h2]
            · simp [hlt, hst_o z h1 h2]
          have hpe := hpair_eval s0 a sta
            (fun bit => hsta_non _
              (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
                unfold offRoundSim offEstDummy offDedup; omega)))
              (fun s => vWire_ne_verProof M q w L R T _ (slot s)))
            (fun bit => hsta_non _
              (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
                unfold offRoundSim offEstDummy offDedup offSelDummy offCtrlConsts offNAOut; omega)))
              (fun s => vWire_ne_verProof M q w L R T _ (slot s)))
            (fun k => (hsta_non _
              (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
                have h1 := offPrefScrC_end M q w L R; unfold offPrefScrC at h1
                unfold offRoundSim; omega)))
              (fun s => vWire_ne_verProof M q w L R T _ (slot s))).trans (hscrL_zero k))
            ((hsta_non _
              (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
                unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP
                  offEstHit offVerifyScr; omega)))
              (fun s => vWire_ne_verProof M q w L R T _ (slot s))).trans hrm_zero)
          dsimp only at hpe
          rw [hpe]
          by_cases has : a = slot s0
          · have hnot_lt : ¬ ((slot s0).val < aIdx) := by
              have hv : a.val = (slot s0).val := congrArg Fin.val has
              dsimp [a] at hv; omega
            have hlt_s : (slot s0).val < aIdx + 1 := by
              have hv : a.val = (slot s0).val := congrArg Fin.val has
              dsimp [a] at hv; omega
            rw [ite_eq_left_iff.mpr fun h => False.elim (h has),
                ite_eq_left_iff.mpr fun h => False.elim (h hlt_s)]
            have hsta_st : sta = st := by rw [hsta_eq]; simp [hnot_lt]
            rw [hsta_st, has]
          · rw [ite_eq_right_iff.mpr fun h => False.elim (has h), hsta_eq]
            have hiff : (slot s0).val < aIdx ↔ (slot s0).val < aIdx + 1 := by
              have hne_v : (slot s0).val ≠ aIdx := fun h => has (Fin.ext h.symm)
              omega
            by_cases hlt : (slot s0).val < aIdx
            · simp [hlt, hiff.mp hlt]
            · have hlt' : ¬ ((slot s0).val < aIdx + 1) := fun h => hlt (hiff.mpr h)
              simp [hlt, hlt']
      have hinner_end : runClassicalCircuit (outerStep s0) st =
          updateWire
            (updateWire st (vWire M q w L R T (selActivePfWire M q w L R T r s0))
              (st (verProofWire M q w L R T (slot s0))))
            (verProofWire M q w L R T (slot s0))
            (st (vWire M q w L R T (selActivePfWire M q w L R T r s0))) := by
        change runClassicalCircuit ((List.finRange (compiledQueryCount M q R)).flatMap _) st = _
        rw [hinner]
        simp [(slot s0).isLt]
      rw [hinner_end]
      have hst_act0 : st (vWire M q w L R T (selActivePfWire M q w L R T r s0)) =
          y (vWire M q w L R T (selActivePfWire M q w L R T r s0)) := by
        rw [hst_act s0]; simp [s0]
      have hst_pf0 : st (verProofWire M q w L R T (slot s0)) =
          y (verProofWire M q w L R T (slot s0)) := by
        rw [hst_pf s0]; simp [s0]
      refine ⟨fun s => ?_, fun s => ?_, fun z h1 h2 => ?_⟩
      · by_cases hss : s = s0
        · subst hss
          have hlt_s : s0.val < sIdx + 1 := by dsimp [s0]; omega
          simp [updateWire, vWire_ne_verProof M q w L R T _ (slot s0), hst_pf0, hlt_s]
        · have hne_act : vWire M q w L R T (selActivePfWire M q w L R T r s) ≠
              vWire M q w L R T (selActivePfWire M q w L R T r s0) :=
            fun h => hss (Fin.ext (by
              have hv := congrArg Fin.val h
              simp only [vWire, liftSelWire_val, selActivePfWire, selRoundSimBlockWire,
                mkBlockWire_val] at hv
              omega))
          simp only [updateWire, vWire_ne_verProof M q w L R T _ (slot s0), hne_act, ↓reduceIte,
            hst_act s]
          have hiff : s.val < sIdx ↔ s.val < sIdx + 1 := by
            have hsv : s.val ≠ sIdx := fun h => hss (Fin.ext h); omega
          by_cases hlt : s.val < sIdx
          · simp [hlt, hiff.mp hlt]
          · have hlt' : ¬ (s.val < sIdx + 1) := fun h => hlt (hiff.mpr h)
            simp [hlt, hlt']
      · by_cases hss : s = s0
        · subst hss
          have hlt_s : s0.val < sIdx + 1 := by dsimp [s0]; omega
          simp [updateWire, hst_act0, hlt_s]
        · have hne_pf : verProofWire M q w L R T (slot s) ≠ verProofWire M q w L R T (slot s0) :=
            fun h => hss (slot.injective (Fin.ext (by
              have hv := congrArg Fin.val h; dsimp [verProofWire] at hv; omega)))
          simp only [updateWire, hne_pf, (vWire_ne_verProof M q w L R T _ (slot s)).symm,
            ↓reduceIte, hst_pf s]
          have hiff : s.val < sIdx ↔ s.val < sIdx + 1 := by
            have hsv : s.val ≠ sIdx := fun h => hss (Fin.ext h); omega
          by_cases hlt : s.val < sIdx
          · simp [hlt, hiff.mp hlt]
          · have hlt' : ¬ (s.val < sIdx + 1) := fun h => hlt (hiff.mpr h)
            simp [hlt, hlt']
      · simp [updateWire, h1 s0, h2 s0, hst_o z h1 h2]
  dsimp only [routeSwapCircuit]
  exact ⟨fun s => by rw [houter.1 s]; simp [s.isLt],
         fun s => by rw [houter.2.1 s]; simp [s.isLt],
         houter.2.2⟩

/-! ### Rejection Predicate, Controlled Reflections, Flag Recording, and Final Output -/

theorem isClassicalCircuit_rejPredicateComputeCircuit (r : Fin R) :
    IsClassicalCircuit (rejPredicateComputeCircuit M q w L R T r) := by
  unfold rejPredicateComputeCircuit
  dsimp only
  refine isClassicalCircuit_append
    (isClassicalCircuit_append
      (isClassicalCircuit_eqBitBlockCircuit _ _ _ _ _ _ _ _ _) ?_)
    (isClassicalCircuit_reverse (isClassicalCircuit_eqBitBlockCircuit _ _ _ _ _ _ _ _ _))
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> rfl

/-- Exact computational-basis evaluation of `rejPredicateComputeCircuit r` when `eqScrQL` and
`routeMatchWire` start at `false`: XORs
`decide ((∀ s bit, y (simHist r s bit) = y (selPath r s bit)) ∧ y (simWS_out r) = false)` into
`selRejResWire` and restores all other wires identically to `y`. -/
theorem runClassicalCircuit_rejPredicateComputeCircuit (r : Fin R)
    (y : QubitBasis (verTotalWires M q w L R T))
    (hscr0 : ∀ s : Fin (2 * (q * L) + 1), y (verEqScrQLEmb M q w L R T s) = false)
    (hrm0 : y (vWire M q w L R T (selRouteMatchWire M q w L R T)) = false) :
    runClassicalCircuit (rejPredicateComputeCircuit M q w L R T r) y =
      updateWire y (vWire M q w L R T (selRejResWire M q w L R T))
        (xor
          (decide ((∀ (s : Fin q) (bit : Fin L),
              y (vWire M q w L R T (selSimHistWire M q w L R T r s bit)) =
                y (vWire M q w L R T (selPathWire M q w L R T r s bit))) ∧
            y (vWire M q w L R T (selSimWSWire M q w L R T r ⟨L, by omega⟩)) = false))
          (y (vWire M q w L R T (selRejResWire M q w L R T)))) := by
  let aFn (idx : Fin (q * L)) : Fin (verTotalWires M q w L R T) :=
    have hL : 0 < L := by
      have hqL : 0 < q * L := Nat.zero_lt_of_lt idx.isLt
      exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at hqL
    vWire M q w L R T
      (selSimHistWire M q w L R T r ⟨idx.val / L, (Nat.div_lt_iff_lt_mul hL).mpr idx.isLt⟩
        ⟨idx.val % L, Nat.mod_lt _ hL⟩)
  let bFn (idx : Fin (q * L)) : Fin (verTotalWires M q w L R T) :=
    have hL : 0 < L := by
      have hqL : 0 < q * L := Nat.zero_lt_of_lt idx.isLt
      exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at hqL
    vWire M q w L R T
      (selPathWire M q w L R T r ⟨idx.val / L, (Nat.div_lt_iff_lt_mul hL).mpr idx.isLt⟩
        ⟨idx.val % L, Nat.mod_lt _ hL⟩)
  let eqBit := vWire M q w L R T (selRouteMatchWire M q w L R T)
  let outW := vWire M q w L R T (selSimWSWire M q w L R T r ⟨L, by omega⟩)
  let resW := vWire M q w L R T (selRejResWire M q w L R T)
  let eqCirc : TemplateCircuit q L w (verTotalWires M q w L R T) :=
    eqBitBlockCircuit aFn bFn (verEqScrQLEmb M q w L R T) eqBit
      (fun _ _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
        unfold offEqScrQL offRunStep offEstDP offEstHit offVerifyScr; omega)))
      (fun _ _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
        unfold offEqScrQL offRunStep offEstDP offEstHit offVerifyScr offRoundSim offEstDummy
          offDedup; omega)))
      (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
        unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit
          offVerifyScr; omega)))
      (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
        unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit
          offVerifyScr offRoundSim offEstDummy offDedup; omega)))
      (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
        unfold offRouteMatch offInMatchAcc offRejRes; omega)))
  let midCirc : TemplateCircuit q L w (verTotalWires M q w L R T) :=
    [.pauliX outW,
     .toffoli eqBit outW resW
       (vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
         unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit
           offVerifyScr; omega)))
       (vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
         unfold offRouteMatch offInMatchAcc; omega)))
       (vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
         unfold offRejRes offEqScrQL offRunStep offEstDP offEstHit offVerifyScr; omega))),
     .pauliX outW]
  have hdisj_eq : ∀ z, z = resW → ∀ g ∈ eqCirc, stepDisjointWire g z := by
    rintro _ rfl
    exact stepDisjointWire_eqBitBlockCircuit _ _ _ _ _ _ _ _ _ resW
      (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
        unfold offRejRes offEqScrQL offRunStep offEstDP offEstHit offVerifyScr; omega)))
      (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
        unfold offRejRes offEqScrQL offRunStep offEstDP offEstHit offVerifyScr offRoundSim
          offEstDummy offDedup; omega)))
      (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by unfold offRejRes; omega)))
      (vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
        unfold offRouteMatch offInMatchAcc; omega)))
  have hcopy_mid : ∀ (u : QubitBasis (verTotalWires M q w L R T)) z,
      z ≠ resW → runClassicalCircuit midCirc u z = u z := by
    intro u z hz
    dsimp [midCirc, runClassicalCircuit, runClassicalStep]
    by_cases hzo : z = outW
    · subst hzo; simp [updateWire, hz]
    · simp [updateWire, hz, hzo]
  change runClassicalCircuit (eqCirc ++ midCirc ++ eqCirc.reverse) y = _
  rw [runClassicalCircuit_compute_multiCopy_uncompute eqCirc midCirc (fun z => z = resW)
    hdisj_eq hcopy_mid y]
  have heq_y : runClassicalCircuit eqCirc y =
      updateWire y eqBit
        (decide (∀ (s : Fin q) (bit : Fin L),
          y (vWire M q w L R T (selSimHistWire M q w L R T r s bit)) =
            y (vWire M q w L R T (selPathWire M q w L R T r s bit)))) := by
    dsimp [eqCirc]
    rw [runClassicalCircuit_eqBitBlockCircuit _ _ _ _ _ _ _ _ _ y hscr0, hrm0, Bool.xor_false]
    congr 1
    have hiff : (∀ idx : Fin (q * L), y (aFn idx) = y (bFn idx)) ↔
        (∀ (s : Fin q) (bit : Fin L),
          y (vWire M q w L R T (selSimHistWire M q w L R T r s bit)) =
            y (vWire M q w L R T (selPathWire M q w L R T r s bit))) := by
      constructor
      · intro hall s bit
        let idx : Fin (q * L) := ⟨s.val * L + bit.val, pairIdx_lt s.isLt bit.isLt⟩
        have hL : 0 < L := Nat.zero_lt_of_lt bit.isLt
        have hdiv : idx.val / L = s.val := by
          dsimp [idx]; rw [Nat.mul_comm s.val L, Nat.mul_add_div hL,
            Nat.div_eq_of_lt bit.isLt, Nat.add_zero]
        have hmod : idx.val % L = bit.val := by
          dsimp [idx]; rw [Nat.mul_comm s.val L, Nat.mul_add_mod, Nat.mod_eq_of_lt bit.isLt]
        have hidx := hall idx
        dsimp only [aFn, bFn] at hidx
        have h1 : (⟨idx.val / L, (Nat.div_lt_iff_lt_mul hL).mpr idx.isLt⟩ : Fin q) = s :=
          Fin.ext hdiv
        have h2 : (⟨idx.val % L, Nat.mod_lt _ hL⟩ : Fin L) = bit := Fin.ext hmod
        rwa [h1, h2] at hidx
      · intro hall idx
        exact hall _ _
    exact decide_eq_decide.mpr hiff
  rw [heq_y]
  funext z
  by_cases hzr : z = resW
  · subst hzr
    have hne_out_eq : outW ≠ eqBit := vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
      unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit
        offVerifyScr; omega))
    have hne_res_out : resW ≠ outW := vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
      unfold offRejRes offEqScrQL offRunStep offEstDP offEstHit offVerifyScr; omega))
    have hne_res_eq : resW ≠ eqBit := vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
      unfold offRouteMatch offInMatchAcc; omega))
    change (if resW = resW then runClassicalCircuit midCirc _ resW else y resW) =
      updateWire y resW
        (xor (decide ((∀ (s : Fin q) (bit : Fin L),
            y (vWire M q w L R T (selSimHistWire M q w L R T r s bit)) =
              y (vWire M q w L R T (selPathWire M q w L R T r s bit))) ∧ y outW = false))
          (y resW)) resW
    simp only [↓reduceIte, midCirc, runClassicalCircuit, List.foldl, runClassicalStep,
      updateWire, hne_out_eq, hne_out_eq.symm, hne_res_out, hne_res_eq]
    by_cases hhist : ∀ (s : Fin q) (bit : Fin L),
        y (vWire M q w L R T (selSimHistWire M q w L R T r s bit)) =
          y (vWire M q w L R T (selPathWire M q w L R T r s bit))
    · cases hout : y outW <;> simp [hhist]
    · cases hout : y outW <;> simp [hhist]
  · change (if z = resW then _ else y z) = updateWire y resW _ z
    simp [hzr, updateWire]

lemma stepTargetWire_ne_runStep_of_rejPred (r : Fin R) (k : Fin T) :
    ∀ g ∈ rejPredicateComputeCircuit M q w L R T r,
      stepTargetWire g ≠ some (vWire M q w L R T (selRunStepWire M q w L R T k)) := by
  intro g hg
  refine stepTargetWire_ne_of_disjoint ?_
  unfold rejPredicateComputeCircuit at hg
  rcases List.mem_append.mp hg with h12 | hrev
  · rcases List.mem_append.mp h12 with heqC | hmid
    · exact stepDisjointWire_eqBitBlockCircuit _ _ _ _ _ _ _ _ _ _
        (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
          unfold offRunStep offEstDP offEstHit offVerifyScr; omega)))
        (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
          unfold offRunStep offEstDP offEstHit offVerifyScr offRoundSim offEstDummy offDedup; omega)))
        (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by unfold offEqScrQL; omega)))
        (vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
          unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL; omega)))
        g heqC
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmid
      rcases hmid with rfl | rfl | rfl
      · exact vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
          unfold offRunStep offEstDP offEstHit offVerifyScr; omega))
      · exact ⟨vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
          unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL; omega)),
          vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
            unfold offRunStep offEstDP offEstHit offVerifyScr; omega)),
          vWire_ne M q w L R T (mkBlockWire_ne_of_le (by unfold offRejRes offEqScrQL; omega))⟩
      · exact vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
          unfold offRunStep offEstDP offEstHit offVerifyScr; omega))
  · exact stepDisjointWire_reverse
      (stepDisjointWire_eqBitBlockCircuit _ _ _ _ _ _ _ _ _ _
        (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
          unfold offRunStep offEstDP offEstHit offVerifyScr; omega)))
        (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
          unfold offRunStep offEstDP offEstHit offVerifyScr offRoundSim offEstDummy offDedup; omega)))
        (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by unfold offEqScrQL; omega)))
        (vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
          unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL; omega))))
      g hrev

/-- Exact diagonal unitary evaluation of `ctrlReflRejCircuit r k`. -/
theorem evalTemplateCircuit_ctrlReflRejCircuit
    (V : AdaptiveQPCPVerifier M q w L) (r : Fin R) (k : Fin T) :
    evalTemplateCircuit V (ctrlReflRejCircuit M q w L R T r k) =
      Matrix.diagonal (fun y : QubitBasis (verTotalWires M q w L R T) =>
        if y (vWire M q w L R T (selRunStepWire M q w L R T k)) &&
            runClassicalCircuit (rejPredicateComputeCircuit M q w L R T r) y
              (vWire M q w L R T (selRejResWire M q w L R T))
          then (-1 : ℂ) else 1) :=
  evalTemplateCircuit_ctrlPhaseFlip V
    (rejPredicateComputeCircuit M q w L R T r)
    (isClassicalCircuit_rejPredicateComputeCircuit M q w L R T r)
    (vWire M q w L R T (selRunStepWire M q w L R T k))
    (vWire M q w L R T (selRejResWire M q w L R T))
    (vWire_ne M q w L R T (mkBlockWire_ne_of_le (by unfold offRejRes offEqScrQL; omega)))
    (stepTargetWire_ne_runStep_of_rejPred M q w L R T r k)

/-- Exact diagonal unitary evaluation of `ctrlReflInCircuit r k`:
on every basis state `y` with `inMatchAcc = false`, multiplies `|y⟩` by `+1` when
`y (runStep k) = false`, by `+1` when `y (runStep k) = true ∧ (simWS[r], simHist[r]) = 0`, and by
`-1` when `y (runStep k) = true ∧ (simWS[r], simHist[r]) ≠ 0` (i.e. `+(2 P_in - 1)`!). -/
theorem evalTemplateCircuit_ctrlReflInCircuit
    (V : AdaptiveQPCPVerifier M q w L) (r : Fin R) (k : Fin T) :
    ∃ d : QubitBasis (verTotalWires M q w L R T) → ℂ,
      evalTemplateCircuit V (ctrlReflInCircuit M q w L R T r k) = Matrix.diagonal d ∧
      ∀ y : QubitBasis (verTotalWires M q w L R T),
        (∀ s : Fin ((L + 1 + w + q * L) + 1), y (verInMatchAccEmb M q w L R T s) = false) →
        d y =
          if y (vWire M q w L R T (selRunStepWire M q w L R T k)) then
            if ∀ idx : Fin (L + 1 + w + q * L),
                y (vWire M q w L R T (selRoundSimBlockWire M q w L R T r
                  ⟨idx.val, by unfold roundSimWidth; omega⟩)) = false
              then (1 : ℂ) else -1
          else 1 := by
  let K_in := L + 1 + w + q * L
  let inpFn (idx : Fin K_in) : Fin (verTotalWires M q w L R T) :=
    vWire M q w L R T (selRoundSimBlockWire M q w L R T r ⟨idx.val, by unfold roundSimWidth; omega⟩)
  let pm : TemplateCircuit q L w (verTotalWires M q w L R T) :=
    prefixMatchCircuit inpFn (fun _ => false) (verInMatchAccEmb M q w L R T)
      (fun _ _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
        unfold offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit offVerifyScr
        omega)))
  let ctrlW := vWire M q w L R T (selRunStepWire M q w L R T k)
  have hpm_cl : IsClassicalCircuit pm := isClassicalCircuit_prefixMatchCircuit _ _ _ _
  have hctrl_untouched : ∀ g ∈ pm, stepTargetWire g ≠ some ctrlW := fun g hg =>
    stepTargetWire_ne_of_disjoint
      (stepDisjointWire_prefixMatchCircuit _ _ _ _ ctrlW
        (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
          unfold offRunStep offEstDP offEstHit offVerifyScr; omega)))
        (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
          unfold offInMatchAcc offRejRes offEqScrQL; omega)))
        g hg)
  have hcpf := evalTemplateCircuit_ctrlPhaseFlip V pm hpm_cl ctrlW
    (verInMatchAccEmb M q w L R T (Fin.last K_in))
    (vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
      unfold offInMatchAcc offRejRes offEqScrQL; omega)))
    hctrl_untouched
  have hZ : evalTemplateStep V (.pauliZ ctrlW : TemplateStep q L w (verTotalWires M q w L R T)) =
      Matrix.diagonal (fun y : QubitBasis (verTotalWires M q w L R T) =>
        if y ctrlW then (-1 : ℂ) else 1) := by
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp [evalTemplateStep]
    · simp [evalTemplateStep, hxy]
  let d (y : QubitBasis (verTotalWires M q w L R T)) : ℂ :=
    (if y ctrlW then (-1 : ℂ) else 1) *
      (if y ctrlW && runClassicalCircuit pm y (verInMatchAccEmb M q w L R T (Fin.last K_in))
        then (-1 : ℂ) else 1)
  refine ⟨d, ?_, ?_⟩
  · change evalTemplateCircuit V ((pm ++ czWireCircuit ctrlW _ _ ++ pm.reverse) ++ [.pauliZ ctrlW]) =
      Matrix.diagonal d
    rw [evalTemplateCircuit_append, evalTemplateCircuit_singleton, hcpf, hZ,
      Matrix.diagonal_mul_diagonal]
  · intro y hacc0
    have hpm_res := (runClassicalCircuit_prefixMatchCircuit (q := q) (L := L) (w := w)
      inpFn (fun _ => false) (verInMatchAccEmb M q w L R T)
      (fun _ _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
        unfold offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit offVerifyScr
        omega)))
      y hacc0).2 (Fin.last K_in)
    dsimp only [d, pm] at hpm_res ⊢
    rw [hpm_res]
    cases hyc : y ctrlW
    · simp
    · simp only [Bool.true_and, ↓reduceIte]
      by_cases hall : ∀ idx : Fin K_in, y (inpFn idx) = false
      · have hall' : ∀ idx : Fin K_in, idx.val < (Fin.last K_in).val → y (inpFn idx) = false :=
          fun idx _ => hall idx
        rw [decide_eq_true hall']
        dsimp only [K_in, inpFn] at hall
        simp [hall]
      · have hnall' : ¬ (∀ idx : Fin K_in, idx.val < (Fin.last K_in).val → y (inpFn idx) = false) :=
          fun h => hall (fun idx => h idx idx.isLt)
        rw [decide_eq_false hnall']
        dsimp only [K_in, inpFn] at hall
        simp [hall]

theorem isClassicalCircuit_recordRoundFlagCircuit (r : Fin R) :
    IsClassicalCircuit (recordRoundFlagCircuit M q w L R T r) := by
  unfold recordRoundFlagCircuit
  have hC := isClassicalCircuit_rejPredicateComputeCircuit M q w L R T r
  exact isClassicalCircuit_append
    (isClassicalCircuit_append hC (by intro g hg; simp at hg; subst hg; rfl))
    (isClassicalCircuit_reverse hC)

theorem runClassicalCircuit_recordRoundFlagCircuit (r : Fin R)
    (y : QubitBasis (verTotalWires M q w L R T)) :
    runClassicalCircuit (recordRoundFlagCircuit M q w L R T r) y =
      updateWire y (vWire M q w L R T (selRoundFlagWire M q w L R T r))
        (xor (runClassicalCircuit (rejPredicateComputeCircuit M q w L R T r) y
                (vWire M q w L R T (selRejResWire M q w L R T)))
             (y (vWire M q w L R T (selRoundFlagWire M q w L R T r)))) := by
  have hdisj : ∀ g ∈ rejPredicateComputeCircuit M q w L R T r,
      stepDisjointWire g (vWire M q w L R T (selRoundFlagWire M q w L R T r)) := by
    intro g hg
    unfold rejPredicateComputeCircuit at hg
    have hhist_ne : ∀ idx : Fin (q * L),
        vWire M q w L R T (selRoundFlagWire M q w L R T r) ≠
          (have hL : 0 < L := by
             have hqL : 0 < q * L := Nat.zero_lt_of_lt idx.isLt
             exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at hqL
           vWire M q w L R T
             (selSimHistWire M q w L R T r ⟨idx.val / L, (Nat.div_lt_iff_lt_mul hL).mpr idx.isLt⟩
               ⟨idx.val % L, Nat.mod_lt _ hL⟩)) := by
      intro idx heq
      dsimp only at heq
      have hv := congrArg Fin.val heq
      simp only [vWire, liftSelWire_val, selRoundFlagWire, selSimHistWire, selRoundSimBlockWire,
        mkBlockWire_val] at hv
      have hlt : (idx.val / L) * L + (idx.val % L) < q * L := by
        rw [Nat.div_add_mod' idx.val L]; exact idx.isLt
      omega
    have hout_ne : vWire M q w L R T (selRoundFlagWire M q w L R T r) ≠
        vWire M q w L R T (selSimWSWire M q w L R T r ⟨L, by omega⟩) := fun heq => by
      have hv := congrArg Fin.val heq
      simp only [vWire, liftSelWire_val, selRoundFlagWire, selSimWSWire, selRoundSimBlockWire,
        mkBlockWire_val] at hv
      omega
    rcases List.mem_append.mp hg with h12 | hrev
    · rcases List.mem_append.mp h12 with heqC | hmid
      · exact stepDisjointWire_eqBitBlockCircuit _ _ _ _ _ _ _ _ _ _
          hhist_ne
          (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
            unfold offRoundSim offEstDummy offDedup; omega)))
          (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
            unfold offEqScrQL offRunStep offEstDP offEstHit offVerifyScr; omega)))
          (vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
            unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit
              offVerifyScr; omega)))
          g heqC
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmid
        rcases hmid with rfl | rfl | rfl
        · exact hout_ne
        · exact ⟨vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
            unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit
              offVerifyScr; omega)),
            hout_ne,
            vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
              unfold offRejRes offEqScrQL offRunStep offEstDP offEstHit offVerifyScr; omega))⟩
        · exact hout_ne
    · exact stepDisjointWire_reverse
        (stepDisjointWire_eqBitBlockCircuit _ _ _ _ _ _ _ _ _ _
          hhist_ne
          (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
            unfold offRoundSim offEstDummy offDedup; omega)))
          (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
            unfold offEqScrQL offRunStep offEstDP offEstHit offVerifyScr; omega)))
          (vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
            unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit
              offVerifyScr; omega))))
        g hrev
  exact runClassicalCircuit_compute_copy_uncompute _ _ _ _ hdisj y

theorem isClassicalCircuit_finalOutCircuit :
    IsClassicalCircuit (finalOutCircuit M q w L R T) := by
  unfold finalOutCircuit
  dsimp only
  refine isClassicalCircuit_append
    (isClassicalCircuit_append (isClassicalCircuit_prefixMatchCircuit _ _ _ _)
      (by intro g hg; simp at hg; subst hg; rfl))
    (isClassicalCircuit_reverse (isClassicalCircuit_prefixMatchCircuit _ _ _ _))

theorem runClassicalCircuit_finalOutCircuit
    (y : QubitBasis (verTotalWires M q w L R T))
    (hacc0 : ∀ s : Fin (R + 1), y (verOutMatchAccEmb M q w L R T s) = false) :
    runClassicalCircuit (finalOutCircuit M q w L R T) y =
      updateWire y (vWire M q w L R T (selNAOutWire M q w L R T))
        (xor (decide (∀ r : Fin R,
                y (vWire M q w L R T (selRoundFlagWire M q w L R T r)) = false))
             (y (vWire M q w L R T (selNAOutWire M q w L R T)))) := by
  let pm : TemplateCircuit q L w (verTotalWires M q w L R T) :=
    prefixMatchCircuit
      (fun r : Fin R => vWire M q w L R T (selRoundFlagWire M q w L R T r))
      (fun _ => false)
      (verOutMatchAccEmb M q w L R T)
      (fun _ _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
        unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep
          offEstDP offEstHit offVerifyScr; omega)))
  have hdisj : ∀ g ∈ pm, stepDisjointWire g (vWire M q w L R T (selNAOutWire M q w L R T)) :=
    stepDisjointWire_prefixMatchCircuit _ _ _ _ _
      (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
        unfold offRoundSim offEstDummy offDedup offSelDummy offCtrlConsts; omega)))
      (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
        unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep
          offEstDP offEstHit offVerifyScr offRoundSim offEstDummy offDedup offSelDummy
          offCtrlConsts; omega)))
  have hne_out : verOutMatchAccEmb M q w L R T (Fin.last R) ≠
      vWire M q w L R T (selNAOutWire M q w L R T) :=
    vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
      unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep
        offEstDP offEstHit offVerifyScr offRoundSim offEstDummy offDedup offSelDummy
        offCtrlConsts; omega))
  have hccu := runClassicalCircuit_compute_copy_uncompute pm
    (verOutMatchAccEmb M q w L R T (Fin.last R))
    (vWire M q w L R T (selNAOutWire M q w L R T)) hne_out hdisj y
  have hpm_res := (runClassicalCircuit_prefixMatchCircuit (q := q) (L := L) (w := w)
    (fun r : Fin R => vWire M q w L R T (selRoundFlagWire M q w L R T r))
    (fun _ => false) (verOutMatchAccEmb M q w L R T)
    (fun _ _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
      unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep
        offEstDP offEstHit offVerifyScr; omega)))
    y hacc0).2 (Fin.last R)
  change runClassicalCircuit (pm ++ [.cnot _ _ _] ++ pm.reverse) y = _
  rw [hccu, hpm_res]
  congr 2
  exact decide_eq_decide.mpr ⟨fun h r => h r r.isLt, fun h r _ => h r⟩

/-! ### `selCtrlScratchWire` Isolation from `selectTemplate` and `verifyTemplate` -/

theorem stepDisjointWire_invert {q L w N : ℕ}
    {C : TemplateCircuit q L w N} {z : Fin N}
    (h : ∀ g ∈ C, stepDisjointWire g z) :
    ∀ g ∈ invertTemplateCircuit C, stepDisjointWire g z := by
  intro g hg
  unfold invertTemplateCircuit at hg
  rcases List.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
  have hd := h g₀ (List.mem_reverse.mp hg₀)
  cases g₀ <;> exact hd

theorem stepDisjointWire_dummyTrialCircuit {q L w N : ℕ}
    (oneW : Fin N) (blk : Fin (dummyTrialWidth q w L) ↪ Fin N)
    (hone : ∀ u, blk u ≠ oneW) (z : Fin N)
    (hzone : z ≠ oneW) (hzblk : ∀ u, z ≠ blk u) :
    ∀ g ∈ dummyTrialCircuit oneW blk hone, stepDisjointWire g z := by
  unfold dummyTrialCircuit
  refine stepDisjointWire_append
    (stepDisjointWire_flatMap _ _ z fun s _ g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact hzblk _
      · exact ⟨hzblk _, hzblk _⟩)
    (stepDisjointWire_flatMap _ _ z fun s _ =>
      stepDisjointWire_append
        (fun g hg => by
          simp only [List.mem_singleton] at hg; subst hg
          exact ⟨hzone, fun k => (hzblk _).symm⟩)
        (fun g hg => by
          rcases List.mem_map.mp hg with ⟨_, _, rfl⟩
          exact ⟨hzblk _, hzblk _⟩))

theorem stepDisjointWire_selectTemplate_ctrlScratch :
    ∀ g ∈ selectTemplate M q w L R T,
      stepDisjointWire g (selCtrlScratchWire M q w L R T) := by
  let cs := selCtrlScratchWire M q w L R T
  have hcs_ne_one : cs ≠ selOneWire M q w L R T := fun h => by
    have hv := mkBlockWire_inj h; omega
  have hcs_lt_selDummy : ∀ w0 : Fin (selTotalWires M q w L R T),
      offSelDummy M q L R ≤ w0.val → cs ≠ w0 := fun w0 hw heq => by
    have hv := congrArg Fin.val heq
    dsimp [cs, selCtrlScratchWire] at hv; unfold offSelDummy at hw; omega
  unfold selectTemplate
  refine stepDisjointWire_append (stepDisjointWire_append
    (stepDisjointWire_append ?_ ?_) ?_) ?_
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact hcs_ne_one
  · refine stepDisjointWire_flatMap _ _ cs fun r _ =>
      stepDisjointWire_dummyTrialCircuit _ _ _ cs hcs_ne_one fun u =>
        hcs_lt_selDummy (selDummyBlockWire M q w L R T r u)
          (by dsimp [selDummyBlockWire]; omega)
  · unfold dedupPadCircuit
    have hcomp : ∀ g ∈ dedupComputeCircuit M q w L R T, stepDisjointWire g cs :=
      stepDisjointWire_dedupCompute_of_lt_offSelDummy M q w L R T cs
        (by dsimp [cs, selCtrlScratchWire]; unfold offSelDummy; omega)
    have hcopy : ∀ g ∈ dedupCopyCircuit M q w L R T, stepDisjointWire g cs := by
      unfold dedupCopyCircuit
      refine stepDisjointWire_flatMap _ _ cs fun i _ =>
        stepDisjointWire_flatMap _ _ cs fun a _ g hg => by
          rcases List.mem_map.mp hg with ⟨bit, _, rfl⟩
          exact ⟨hcs_lt_selDummy _ (by
                  dsimp [selWriteMatchWire]
                  unfold offWriteMatch offDedupDP offIsUnique offDupPair offCand offDedup; omega),
                hcs_lt_selDummy _ (by dsimp [selCandWire]; unfold offCand offDedup; omega),
                mkBlockWire_ne_of_ge (by unfold offCtrlConsts offNAOut; omega)⟩
    exact stepDisjointWire_append (stepDisjointWire_append hcomp hcopy)
      (stepDisjointWire_reverse hcomp)
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact hcs_ne_one

theorem stepDisjointWire_verifyTemplate_ctrlScratch :
    ∀ g ∈ verifyTemplate M q w L R T,
      stepDisjointWire g (vWire M q w L R T (selCtrlScratchWire M q w L R T)) := by
  let vcs := vWire M q w L R T (selCtrlScratchWire M q w L R T)
  have hvcs_ne_one : vcs ≠ vWire M q w L R T (selOneWire M q w L R T) :=
    vWire_ne M q w L R T fun h => by have hv := mkBlockWire_inj h; omega
  have hvcs_ne_ge : ∀ w0 : Fin (selTotalWires M q w L R T),
      offSelDummy M q L R ≤ w0.val → vcs ≠ vWire M q w L R T w0 :=
    fun w0 hw => vWire_ne M q w L R T fun heq => by
      have hv := congrArg Fin.val heq
      dsimp [selCtrlScratchWire] at hv; unfold offSelDummy at hw; omega
  have hvcs_ne_naq : ∀ (a : Fin (compiledQueryCount M q R)) (bit : Fin L),
      vcs ≠ vWire M q w L R T (selNAQueryWire M q w L R T a bit) :=
    fun _ _ => vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by unfold offCtrlConsts offNAOut; omega))
  have hvcs_ne_naout : vcs ≠ vWire M q w L R T (selNAOutWire M q w L R T) :=
    vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by unfold offCtrlConsts; omega))
  have hvcs_ne_pf : ∀ a : Fin (compiledQueryCount M q R),
      vcs ≠ verProofWire M q w L R T a := fun a => vWire_ne_verProof M q w L R T _ a
  -- Helper for `ctrlPathSimCircuit`
  have hdisj_cps : ∀ (r : Fin R) (ctrl : Fin (verTotalWires M q w L R T))
      (hctrl : ∀ u, vWire M q w L R T (selRoundSimBlockWire M q w L R T r u) ≠ ctrl),
      vcs ≠ ctrl →
      ∀ g ∈ ctrlPathSimCircuit M q w L R T r ctrl hctrl, stepDisjointWire g vcs := by
    intro r ctrl hctrl hvc
    unfold ctrlPathSimCircuit
    refine stepDisjointWire_append
      (stepDisjointWire_flatMap _ _ vcs fun s _ =>
        stepDisjointWire_append
          (fun g hg => by
            simp only [List.mem_singleton] at hg; subst hg
            exact ⟨hvc, fun idx => (hvcs_ne_ge _ (by
              dsimp [selRoundSimBlockWire]
              unfold offRoundSim offEstDummy offDedup; omega)).symm⟩)
          (fun g hg => by
            rcases List.mem_map.mp hg with ⟨bit, _, rfl⟩
            exact ⟨hvc,
              hvcs_ne_ge _ (by dsimp [selSimWSWire, selRoundSimBlockWire]
                               unfold offRoundSim offEstDummy offDedup; omega),
              hvcs_ne_ge _ (by dsimp [selSimHistWire, selRoundSimBlockWire]
                               unfold offRoundSim offEstDummy offDedup; omega)⟩))
      (fun g hg => by
        simp only [List.mem_singleton] at hg; subst hg
        exact ⟨hvc, fun idx => (hvcs_ne_ge _ (by
          dsimp [selRoundSimBlockWire]
          unfold offRoundSim offEstDummy offDedup; omega)).symm⟩)
  -- Helper for `rejPredicateComputeCircuit`
  have hdisj_rej : ∀ r : Fin R,
      ∀ g ∈ rejPredicateComputeCircuit M q w L R T r, stepDisjointWire g vcs := by
    intro r
    unfold rejPredicateComputeCircuit
    dsimp only
    refine stepDisjointWire_append
      (stepDisjointWire_append
        (stepDisjointWire_eqBitBlockCircuit _ _ _ _ _ _ _ _ _ vcs
          (fun _ => hvcs_ne_ge _ (by simp only [mkBlockWire_val, selSimHistWire, selRoundSimBlockWire]
                                     unfold offRoundSim offEstDummy offDedup; omega))
          (fun _ => hvcs_ne_ge _ (by simp only [mkBlockWire_val, selPathWire, selDummyBlockWire]; omega))
          (fun _ => hvcs_ne_ge _ (by simp only [mkBlockWire_val, selEqScrQLWire]
                                     unfold offEqScrQL offRunStep offEstDP offEstHit offVerifyScr
                                       offRoundSim offEstDummy offDedup; omega))
          (hvcs_ne_ge _ (by simp only [mkBlockWire_val, selRouteMatchWire]
                            unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep
                              offEstDP offEstHit offVerifyScr offRoundSim offEstDummy offDedup; omega)))
        ?_)
      (stepDisjointWire_reverse
        (stepDisjointWire_eqBitBlockCircuit _ _ _ _ _ _ _ _ _ vcs
          (fun _ => hvcs_ne_ge _ (by simp only [mkBlockWire_val, selSimHistWire, selRoundSimBlockWire]
                                     unfold offRoundSim offEstDummy offDedup; omega))
          (fun _ => hvcs_ne_ge _ (by simp only [mkBlockWire_val, selPathWire, selDummyBlockWire]; omega))
          (fun _ => hvcs_ne_ge _ (by simp only [mkBlockWire_val, selEqScrQLWire]
                                     unfold offEqScrQL offRunStep offEstDP offEstHit offVerifyScr
                                       offRoundSim offEstDummy offDedup; omega))
          (hvcs_ne_ge _ (by simp only [mkBlockWire_val, selRouteMatchWire]
                            unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep
                              offEstDP offEstHit offVerifyScr offRoundSim offEstDummy offDedup; omega))))
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hvcs_ne_ge _ (by dsimp [selSimWSWire, selRoundSimBlockWire]
                             unfold offRoundSim offEstDummy offDedup; omega)
    · exact ⟨hvcs_ne_ge _ (by dsimp [selRouteMatchWire]
                              unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep
                                offEstDP offEstHit offVerifyScr offRoundSim offEstDummy offDedup; omega),
             hvcs_ne_ge _ (by dsimp [selSimWSWire, selRoundSimBlockWire]
                              unfold offRoundSim offEstDummy offDedup; omega),
             hvcs_ne_ge _ (by dsimp [selRejResWire]
                              unfold offRejRes offEqScrQL offRunStep offEstDP offEstHit offVerifyScr
                                offRoundSim offEstDummy offDedup; omega)⟩
    · exact hvcs_ne_ge _ (by dsimp [selSimWSWire, selRoundSimBlockWire]
                             unfold offRoundSim offEstDummy offDedup; omega)
  unfold verifyTemplate
  refine stepDisjointWire_append (stepDisjointWire_append
    (stepDisjointWire_append (stepDisjointWire_append ?_ ?_) ?_) ?_) ?_
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact hvcs_ne_one
  · refine stepDisjointWire_flatMap _ _ vcs fun r _ =>
      stepDisjointWire_flatMap _ _ vcs fun j _ =>
        stepDisjointWire_dummyTrialCircuit _ _ _ vcs hvcs_ne_one fun u =>
          hvcs_ne_ge (selEstDummyBlockWire M q w L R T r j u)
            (by dsimp [selEstDummyBlockWire]; unfold offEstDummy offDedup; omega)
  · refine stepDisjointWire_flatMap _ _ vcs fun r _ => ?_
    unfold roundSimCircuit
    have hsched : ∀ g ∈ estScheduleComputeCircuit M q w L R T r, stepDisjointWire g vcs := by
      unfold estScheduleComputeCircuit
      refine stepDisjointWire_append (stepDisjointWire_append ?_ ?_) ?_
      · refine stepDisjointWire_flatMap _ _ vcs fun j _ =>
          stepDisjointWire_eqBitBlockCircuit _ _ _ _ _ _ _ _ _ vcs
            (fun _ => hvcs_ne_ge _ (by dsimp [selEstPathWire, selEstDummyBlockWire]
                                       unfold offEstDummy offDedup; omega))
            (fun _ => hvcs_ne_ge _ (by dsimp [selPathWire, selDummyBlockWire]; omega))
            (fun _ => hvcs_ne_ge _ (by dsimp [selEqScrQLWire]
                                       unfold offEqScrQL offRunStep offEstDP offEstHit offVerifyScr
                                         offRoundSim offEstDummy offDedup; omega))
            (hvcs_ne_ge _ (by dsimp [selEstHitWire]
                              unfold offEstHit offVerifyScr offRoundSim offEstDummy offDedup; omega))
      · exact stepDisjointWire_oneHotCountCircuit _ _ _ vcs
          (fun _ => hvcs_ne_ge _ (by dsimp [selEstHitWire]
                                     unfold offEstHit offVerifyScr offRoundSim offEstDummy offDedup; omega))
          (fun _ => hvcs_ne_ge _ (by dsimp [selEstDPWire]
                                     unfold offEstDP offEstHit offVerifyScr offRoundSim offEstDummy
                                       offDedup; omega))
      · refine stepDisjointWire_flatMap _ _ vcs fun n _ =>
          stepDisjointWire_flatMap _ _ vcs fun k _ => ?_
        by_cases hkn : k.val < integerGroverSteps q T n.val
        · simp only [hkn, ↓reduceIte]; intro g hg; simp only [List.mem_singleton] at hg; subst hg
          exact ⟨hvcs_ne_ge _ (by dsimp [selEstDPWire]
                                  unfold offEstDP offEstHit offVerifyScr offRoundSim offEstDummy
                                    offDedup; omega),
                 hvcs_ne_ge _ (by dsimp [selRunStepWire]
                                  unfold offRunStep offEstDP offEstHit offVerifyScr offRoundSim
                                    offEstDummy offDedup; omega)⟩
        · simp only [hkn, ↓reduceIte]; intro _ h; exact False.elim (List.not_mem_nil h)
    have hroute : ∀ g ∈ routeSwapCircuit M q w L R T r, stepDisjointWire g vcs := by
      unfold routeSwapCircuit
      refine stepDisjointWire_flatMap _ _ vcs fun s _ =>
        stepDisjointWire_flatMap _ _ vcs fun a _ => ?_
      dsimp only
      refine stepDisjointWire_append
        (stepDisjointWire_append
          (stepDisjointWire_eqBitBlockCircuit _ _ _ _ _ _ _ _ _ vcs
            (fun _ => hvcs_ne_ge _ (by simp only [mkBlockWire_val, selPathWire, selDummyBlockWire]; omega))
            (fun bit => hvcs_ne_naq a bit)
            (fun _ => hvcs_ne_ge _ (by simp only [mkBlockWire_val, selEqScrLWire]
                                       unfold offEqScrL offWriteMatch offDedupDP offIsUnique offDupPair
                                         offCand offDedup; omega))
            (hvcs_ne_ge _ (by simp only [mkBlockWire_val, selRouteMatchWire]
                              unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep
                                offEstDP offEstHit offVerifyScr offRoundSim offEstDummy offDedup; omega)))
          ?_)
        (stepDisjointWire_reverse
          (stepDisjointWire_eqBitBlockCircuit _ _ _ _ _ _ _ _ _ vcs
            (fun _ => hvcs_ne_ge _ (by simp only [mkBlockWire_val, selPathWire, selDummyBlockWire]; omega))
            (fun bit => hvcs_ne_naq a bit)
            (fun _ => hvcs_ne_ge _ (by simp only [mkBlockWire_val, selEqScrLWire]
                                       unfold offEqScrL offWriteMatch offDedupDP offIsUnique offDupPair
                                         offCand offDedup; omega))
            (hvcs_ne_ge _ (by simp only [mkBlockWire_val, selRouteMatchWire]
                              unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep
                                offEstDP offEstHit offVerifyScr offRoundSim offEstDummy offDedup; omega))))
      intro g hg
      unfold cswapCircuit at hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact ⟨hvcs_ne_ge _ (by dsimp [selActivePfWire, selRoundSimBlockWire]
                                unfold offRoundSim offEstDummy offDedup; omega),
               hvcs_ne_pf a⟩
      · exact ⟨hvcs_ne_ge _ (by dsimp [selRouteMatchWire]
                                unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep
                                  offEstDP offEstHit offVerifyScr offRoundSim offEstDummy offDedup; omega),
               hvcs_ne_pf a,
               hvcs_ne_ge _ (by dsimp [selActivePfWire, selRoundSimBlockWire]
                                unfold offRoundSim offEstDummy offDedup; omega)⟩
      · exact ⟨hvcs_ne_ge _ (by dsimp [selActivePfWire, selRoundSimBlockWire]
                                unfold offRoundSim offEstDummy offDedup; omega),
               hvcs_ne_pf a⟩
    have hjord : ∀ g ∈ ((List.finRange T).flatMap fun k => ctrlJordanStepCircuit M q w L R T r k),
        stepDisjointWire g vcs := by
      refine stepDisjointWire_flatMap _ _ vcs fun k _ => ?_
      unfold ctrlJordanStepCircuit
      have hv_rs : vcs ≠ vWire M q w L R T (selRunStepWire M q w L R T k) :=
        hvcs_ne_ge _ (by dsimp [selRunStepWire]
                         unfold offRunStep offEstDP offEstHit offVerifyScr offRoundSim offEstDummy
                           offDedup; omega)
      have hcRej : ∀ g ∈ ctrlReflRejCircuit M q w L R T r k, stepDisjointWire g vcs := by
        unfold ctrlReflRejCircuit
        refine stepDisjointWire_append (stepDisjointWire_append (hdisj_rej r) ?_)
          (stepDisjointWire_reverse (hdisj_rej r))
        intro g hg; unfold czWireCircuit at hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · exact hvcs_ne_ge _ (by dsimp [selRejResWire]
                                 unfold offRejRes offEqScrQL offRunStep offEstDP offEstHit
                                   offVerifyScr offRoundSim offEstDummy offDedup; omega)
        · exact ⟨hv_rs,
                 hvcs_ne_ge _ (by dsimp [selRejResWire]
                                  unfold offRejRes offEqScrQL offRunStep offEstDP offEstHit
                                    offVerifyScr offRoundSim offEstDummy offDedup; omega)⟩
        · exact hvcs_ne_ge _ (by dsimp [selRejResWire]
                                 unfold offRejRes offEqScrQL offRunStep offEstDP offEstHit
                                   offVerifyScr offRoundSim offEstDummy offDedup; omega)
      have hcIn : ∀ g ∈ ctrlReflInCircuit M q w L R T r k, stepDisjointWire g vcs := by
        unfold ctrlReflInCircuit
        dsimp only
        refine stepDisjointWire_append
          (stepDisjointWire_append
            (stepDisjointWire_append
              (stepDisjointWire_prefixMatchCircuit _ _ _ _ vcs
                (fun _ => hvcs_ne_ge _ (by simp only [mkBlockWire_val, selRoundSimBlockWire]
                                           unfold offRoundSim offEstDummy offDedup; omega))
                (fun _ => hvcs_ne_ge _ (by simp only [mkBlockWire_val, selInMatchAccWire]
                                           unfold offInMatchAcc offRejRes offEqScrQL offRunStep
                                             offEstDP offEstHit offVerifyScr offRoundSim offEstDummy
                                             offDedup; omega)))
              ?_)
            (stepDisjointWire_reverse
              (stepDisjointWire_prefixMatchCircuit _ _ _ _ vcs
                (fun _ => hvcs_ne_ge _ (by simp only [mkBlockWire_val, selRoundSimBlockWire]
                                           unfold offRoundSim offEstDummy offDedup; omega))
                (fun _ => hvcs_ne_ge _ (by simp only [mkBlockWire_val, selInMatchAccWire]
                                           unfold offInMatchAcc offRejRes offEqScrQL offRunStep
                                             offEstDP offEstHit offVerifyScr offRoundSim offEstDummy
                                             offDedup; omega)))))
          (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; exact hv_rs)
        intro g hg; unfold czWireCircuit at hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · exact hvcs_ne_ge _ (by dsimp [selInMatchAccWire]
                                 unfold offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP
                                   offEstHit offVerifyScr offRoundSim offEstDummy offDedup; omega)
        · exact ⟨hv_rs,
                 hvcs_ne_ge _ (by dsimp [selInMatchAccWire]
                                  unfold offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP
                                    offEstHit offVerifyScr offRoundSim offEstDummy offDedup; omega)⟩
        · exact hvcs_ne_ge _ (by dsimp [selInMatchAccWire]
                                 unfold offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP
                                   offEstHit offVerifyScr offRoundSim offEstDummy offDedup; omega)
      exact stepDisjointWire_append
        (stepDisjointWire_append
          (stepDisjointWire_append (hdisj_cps r _ _ hv_rs) hcRej)
          (stepDisjointWire_invert (hdisj_cps r _ _ hv_rs)))
        hcIn
    have hrec : ∀ g ∈ recordRoundFlagCircuit M q w L R T r, stepDisjointWire g vcs := by
      unfold recordRoundFlagCircuit
      refine stepDisjointWire_append (stepDisjointWire_append (hdisj_rej r) ?_)
        (stepDisjointWire_reverse (hdisj_rej r))
      intro g hg; simp only [List.mem_singleton] at hg; subst hg
      exact ⟨hvcs_ne_ge _ (by dsimp [selRejResWire]
                              unfold offRejRes offEqScrQL offRunStep offEstDP offEstHit offVerifyScr
                                offRoundSim offEstDummy offDedup; omega),
             hvcs_ne_ge _ (by dsimp [selRoundFlagWire, selRoundSimBlockWire]
                              unfold offRoundSim offEstDummy offDedup; omega)⟩
    exact stepDisjointWire_append
      (stepDisjointWire_append
        (stepDisjointWire_append
          (stepDisjointWire_append
            (stepDisjointWire_append
              (stepDisjointWire_append
                (stepDisjointWire_append hsched hroute) hjord)
              (hdisj_cps r _ _ hvcs_ne_one))
            hrec)
          (stepDisjointWire_invert (hdisj_cps r _ _ hvcs_ne_one)))
        (stepDisjointWire_reverse hroute))
      (stepDisjointWire_reverse hsched)
  · unfold finalOutCircuit
    dsimp only
    refine stepDisjointWire_append
      (stepDisjointWire_append
        (stepDisjointWire_prefixMatchCircuit _ _ _ _ vcs
          (fun _ => hvcs_ne_ge _ (by simp only [mkBlockWire_val, selRoundFlagWire, selRoundSimBlockWire]
                                     unfold offRoundSim offEstDummy offDedup; omega))
          (fun _ => hvcs_ne_ge _ (by simp only [mkBlockWire_val, selOutMatchAccWire]
                                     unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes
                                       offEqScrQL offRunStep offEstDP offEstHit offVerifyScr
                                       offRoundSim offEstDummy offDedup; omega)))
        ?_)
      (stepDisjointWire_reverse
        (stepDisjointWire_prefixMatchCircuit _ _ _ _ vcs
          (fun _ => hvcs_ne_ge _ (by simp only [mkBlockWire_val, selRoundFlagWire, selRoundSimBlockWire]
                                     unfold offRoundSim offEstDummy offDedup; omega))
          (fun _ => hvcs_ne_ge _ (by simp only [mkBlockWire_val, selOutMatchAccWire]
                                     unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes
                                       offEqScrQL offRunStep offEstDP offEstHit offVerifyScr
                                       offRoundSim offEstDummy offDedup; omega))))
    intro g hg; simp only [List.mem_singleton] at hg; subst hg
    exact ⟨hvcs_ne_ge _ (by dsimp [selOutMatchAccWire]
                            unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes offEqScrQL
                              offRunStep offEstDP offEstHit offVerifyScr offRoundSim offEstDummy
                              offDedup; omega),
           hvcs_ne_naout⟩
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact hvcs_ne_one

end VerifySubcircuitSemantics

end TruthMines.Results.PerfectCompletenessQPCP
end
