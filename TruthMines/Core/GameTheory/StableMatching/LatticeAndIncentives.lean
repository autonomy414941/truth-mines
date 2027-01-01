/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.GameTheory.StableMatching.DeferredAcceptance
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Lattice
import Mathlib.Data.Fintype.Pigeonhole

set_option autoImplicit false

/-!
# Stable Matching Lattice, Incentives, Impossibility, and Shapley–Scarf Housing Markets

This module develops the lattice-theoretic, incentive-compatibility, and housing-market theorems
of Roth & Sotomayor (*Two-Sided Matching: A Study in Game-Theoretic Modeling and Analysis*,
Cambridge Econometric Society Monograph 18, 1990, Chapters 2–4), Knuth (*Stable Marriage and Its
Relation to Other Combinatorial Problems*, AMS CRM 10, 1997), Dubins & Freedman (1981), Roth
(1982), Shapley & Scarf (1974), and Roth & Postlewaite (1977):

1. **Conway–Knuth Distributive Lattice Theorem** (Knuth 1976; Blair 1984; Roth & Sotomayor,
   Theorems 2.16 and 3.8):
   - Dedicated wrapper type `StableMatching P` equipped with `PartialOrder (StableMatching P)`
     under proposer-side preference dominance `≤_M`, satisfying opposition of interests
     (`StableMatching.le_iff_leW`).
   - Explicit join `joinMatching` (proposers choose their more-preferred partner; receivers get
     their less-preferred partner) and dual meet `meetMatching`, both proved well-defined and
     stable (`isStable_joinMatching`, `isStable_meetMatching`).
   - Faithful `DistribLattice (StableMatching P)` and `BoundedOrder (StableMatching P)` instances
     with `⊤ = daProposer P` and `⊥ = daReceiver P`.
2. **Dubins–Freedman (1981) / Roth (1982) Group Strategy-Proofness** (Roth & Sotomayor,
   Theorem 4.10):
   - `no_coalition_manipulation_stable`: no nonempty coalition of proposers can misreport so that
     some stable matching of the misreported market strictly improves every member over
     `daProposer P`.
   - `group_strategyProof_daProposer` and `strategyProof_daProposer`: coalition and individual
     strategy-proofness of proposer-proposing Deferred Acceptance.
3. **Roth's Impossibility Theorem (1982)** (Roth & Sotomayor, Theorem 4.4):
   - `roth_impossibility` and `roth_impossibility_fin2`: no matching mechanism on finite markets
     with `|M| ≥ 2` and `|W| ≥ 2` is simultaneously stable, strategy-proof for proposers, and
     strategy-proof for receivers.
4. **Shapley–Scarf (1974) Housing Markets and Top Trading Cycles (TTC)**:
   - `HousingMarket A`, strict-core predicate `HousingMarket.IsStrictCore`, and explicit
     Top Trading Cycles mechanism `ttc : HousingMarket A → Equiv.Perm A`.
   - **Strict-Core Existence** (`isStrictCore_ttc`, Shapley & Scarf 1974).
   - **Strict-Core Uniqueness** (`unique_strictCore`, `existsUnique_strictCore`,
     Roth & Postlewaite 1977).
   - **Strong Group, Coalition, and Individual Strategy-Proofness of TTC**
     (`ttc_eq_of_coalition_weak_improve`, `strong_group_strategyProof_ttc`,
     `group_strategyProof_ttc`, `strategyProof_ttc`, Roth 1982; Bird 1984).
-/

@[expose] public section

namespace TruthMines.Core.GameTheory.StableMatching

/-! ## Section 1: Conway–Knuth Distributive Lattice of Stable Matchings -/

section Lattice

variable {M W : Type*}

/-- Proposer-side pointwise maximum of two matchings. -/
def joinToW (P : Market M W) (μ ν : Matching M W) (m : M) : Option W :=
  letI := P.prefM m
  max (μ.toW m) (ν.toW m)

/-- Receiver-side pointwise minimum of two matchings. -/
def joinToM (P : Market M W) (μ ν : Matching M W) (w : W) : Option M :=
  letI := P.prefW w
  min (μ.toM w) (ν.toM w)

theorem joinToM_eq_some_of_joinToW_eq_some (P : Market M W) {μ ν : Matching M W}
    (hμ : P.IsStable μ) (hν : P.IsStable ν) {m : M} {w : W}
    (h : joinToW P μ ν m = some w) : joinToM P μ ν w = some m := by
  let _ := P.prefM m
  let _ := P.prefW w
  rcases P.leM_total m (μ.toW m) (ν.toW m) with hle | hle
  · have hmax : joinToW P μ ν m = ν.toW m := max_eq_right hle
    have hνm : ν.toW m = some w := hmax.symm.trans h
    have hνw : ν.toM w = some m := (ν.match_iff m w).mp hνm
    have hleW : P.leW w (some m) (μ.toM w) := by
      by_cases heq : μ.toW m = some w
      · rw [(μ.match_iff m w).mp heq]
        exact P.leW_refl w (some m)
      · have hltM : P.ltM m (μ.toW m) (some w) :=
          (P.ltM_iff_leM_ne m).mpr ⟨hνm ▸ hle, heq⟩
        rw [← P.not_ltW_iff_leW w]
        intro hltW
        exact hμ.2 m w ⟨hltM, hltW⟩
    show min (μ.toM w) (ν.toM w) = some m
    rw [hνw]
    exact min_eq_right hleW
  · have hmax : joinToW P μ ν m = μ.toW m := max_eq_left hle
    have hμm : μ.toW m = some w := hmax.symm.trans h
    have hμw : μ.toM w = some m := (μ.match_iff m w).mp hμm
    have hleW : P.leW w (some m) (ν.toM w) := by
      by_cases heq : ν.toW m = some w
      · rw [(ν.match_iff m w).mp heq]
        exact P.leW_refl w (some m)
      · have hltM : P.ltM m (ν.toW m) (some w) :=
          (P.ltM_iff_leM_ne m).mpr ⟨hμm ▸ hle, heq⟩
        rw [← P.not_ltW_iff_leW w]
        intro hltW
        exact hν.2 m w ⟨hltM, hltW⟩
    show min (μ.toM w) (ν.toM w) = some m
    rw [hμw]
    exact min_eq_left hleW

theorem joinToW_eq_some_iff_joinToM_eq_some [Fintype M] [Fintype W]
    (P : Market M W) {μ ν : Matching M W} (hμ : P.IsStable μ) (hν : P.IsStable ν)
    (m : M) (w : W) : joinToW P μ ν m = some w ↔ joinToM P μ ν w = some m := by
  classical
  constructor
  · exact joinToM_eq_some_of_joinToW_eq_some P hμ hν
  · intro hM
    have hjoinW_ne : ∀ m' ∈ μ.matchedFinsetM, joinToW P μ ν m' ≠ none := by
      intro m' hm'
      have hμne : μ.toW m' ≠ none := (μ.mem_matchedFinsetM m').mp hm'
      have hlt_none : P.ltM m' none (μ.toW m') :=
        (P.ltM_iff_leM_ne m').mpr ⟨hμ.1.1 m', Ne.symm hμne⟩
      have hle_max : P.leM m' (μ.toW m') (joinToW P μ ν m') := by
        let _ := P.prefM m'
        exact le_max_left _ _
      have hlt_max : P.ltM m' none (joinToW P μ ν m') :=
        P.ltM_of_ltM_of_leM m' hlt_none hle_max
      exact Ne.symm ((P.ltM_iff_leM_ne m').mp hlt_max).2
    have hjoinM_inW : ∀ w', joinToM P μ ν w' ≠ none → w' ∈ μ.matchedFinsetW := by
      intro w' hw'
      rw [Matching.mem_matchedFinsetW]
      intro hμnone
      have hνnone : ν.toM w' = none := (toM_eq_none_iff_of_isStable P hμ hν w').mp hμnone
      have : joinToM P μ ν w' = none := by
        let _ := P.prefW w'
        show min (μ.toM w') (ν.toM w') = none
        rw [hμnone, hνnone, min_self]
      exact hw' this
    set img : Finset W := Finset.univ.filter (fun w' => ∃ m' ∈ μ.matchedFinsetM,
      joinToW P μ ν m' = some w')
    have hmem_img : ∀ w', w' ∈ img ↔ ∃ m' ∈ μ.matchedFinsetM, joinToW P μ ν m' = some w' :=
      fun w' => by simp [img]
    have hsub : img ⊆ μ.matchedFinsetW := by
      intro w' hw'
      rcases (hmem_img w').mp hw' with ⟨m', _, hm'w'⟩
      have hjM := joinToM_eq_some_of_joinToW_eq_some P hμ hν hm'w'
      exact hjoinM_inW w' (by simp [hjM])
    have hcard_img : img.card = μ.matchedFinsetM.card := by
      symm
      refine Finset.card_bij (fun m' hm' => Option.get (joinToW P μ ν m')
        (Option.isSome_iff_ne_none.mpr (hjoinW_ne m' hm'))) ?_ ?_ ?_
      · intro m' hm'
        have hsome : joinToW P μ ν m' = some (Option.get (joinToW P μ ν m')
            (Option.isSome_iff_ne_none.mpr (hjoinW_ne m' hm'))) := (Option.some_get _).symm
        exact (hmem_img _).mpr ⟨m', hm', hsome⟩
      · intro m₁ hm₁ m₂ hm₂ heq
        have h₁ : joinToW P μ ν m₁ = some (Option.get (joinToW P μ ν m₁)
            (Option.isSome_iff_ne_none.mpr (hjoinW_ne m₁ hm₁))) := (Option.some_get _).symm
        have h₂ : joinToW P μ ν m₂ = some (Option.get (joinToW P μ ν m₂)
            (Option.isSome_iff_ne_none.mpr (hjoinW_ne m₂ hm₂))) := (Option.some_get _).symm
        rw [heq] at h₁
        have hj₁ := joinToM_eq_some_of_joinToW_eq_some P hμ hν h₁
        have hj₂ := joinToM_eq_some_of_joinToW_eq_some P hμ hν h₂
        exact Option.some.inj (hj₁.symm.trans hj₂)
      · intro w' hw'
        rcases (hmem_img w').mp hw' with ⟨m', hm', hm'w'⟩
        refine ⟨m', hm', ?_⟩
        simp [hm'w']
    have himg_eq : img = μ.matchedFinsetW :=
      Finset.eq_of_subset_of_card_le hsub
        (by rw [hcard_img, μ.card_matchedFinsetM_eq_card_matchedFinsetW])
    have hw_in : w ∈ img := by
      rw [himg_eq]
      exact hjoinM_inW w (by simp [hM])
    rcases (hmem_img w).mp hw_in with ⟨m', _, hm'w⟩
    have hjM' := joinToM_eq_some_of_joinToW_eq_some P hμ hν hm'w
    have hmm' : m' = m := Option.some.inj (hjM'.symm.trans hM)
    rwa [hmm'] at hm'w

/-- Join of two stable matchings under proposer preferences (Knuth 1976; Roth & Sotomayor 1990,
Theorem 2.16): every proposer takes their more-preferred partner and every receiver gets their
less-preferred partner. -/
def joinMatching [Fintype M] [Fintype W] (P : Market M W) {μ ν : Matching M W}
    (hμ : P.IsStable μ) (hν : P.IsStable ν) : Matching M W where
  toFun := joinToW P μ ν
  invFun := joinToM P μ ν
  inv m w := (joinToW_eq_some_iff_joinToM_eq_some P hμ hν m w).symm

@[simp]
theorem joinMatching_toW [Fintype M] [Fintype W] (P : Market M W) {μ ν : Matching M W}
    (hμ : P.IsStable μ) (hν : P.IsStable ν) (m : M) :
    (joinMatching P hμ hν).toW m = (letI := P.prefM m; max (μ.toW m) (ν.toW m)) := rfl

@[simp]
theorem joinMatching_toM [Fintype M] [Fintype W] (P : Market M W) {μ ν : Matching M W}
    (hμ : P.IsStable μ) (hν : P.IsStable ν) (w : W) :
    (joinMatching P hμ hν).toM w = (letI := P.prefW w; min (μ.toM w) (ν.toM w)) := rfl

/-- The join of two stable matchings is stable (Knuth 1976; Roth & Sotomayor, Theorem 2.16). -/
theorem isStable_joinMatching [Fintype M] [Fintype W] (P : Market M W) {μ ν : Matching M W}
    (hμ : P.IsStable μ) (hν : P.IsStable ν) :
    P.IsStable (joinMatching P hμ hν) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro m
    let _ := P.prefM m
    exact le_trans (hμ.1.1 m) (le_max_left _ _)
  · intro w
    let _ := P.prefW w
    exact le_min (hμ.1.2 w) (hν.1.2 w)
  · intro m w ⟨hltM, hltW⟩
    let _ := P.prefM m
    let _ := P.prefW w
    have hltM_μ : P.ltM m (μ.toW m) (some w) := lt_of_le_of_lt (le_max_left _ _) hltM
    have hltM_ν : P.ltM m (ν.toW m) (some w) := lt_of_le_of_lt (le_max_right _ _) hltM
    rcases min_choice (μ.toM w) (ν.toM w) with hmin | hmin
    · have hltW_μ : P.ltW w (μ.toM w) (some m) := by
        show P.ltW w (μ.toM w) (some m)
        rw [← hmin]
        exact hltW
      exact hμ.2 m w ⟨hltM_μ, hltW_μ⟩
    · have hltW_ν : P.ltW w (ν.toM w) (some m) := by
        show P.ltW w (ν.toM w) (some m)
        rw [← hmin]
        exact hltW
      exact hν.2 m w ⟨hltM_ν, hltW_ν⟩

/-- Meet of two stable matchings under proposer preferences, defined by role-reversal duality:
every proposer gets their less-preferred partner and every receiver gets their more-preferred
partner. -/
def meetMatching [Fintype M] [Fintype W] (P : Market M W) {μ ν : Matching M W}
    (hμ : P.IsStable μ) (hν : P.IsStable ν) : Matching M W :=
  (joinMatching P.swap ((P.isStable_swap_iff μ).mpr hμ) ((P.isStable_swap_iff ν).mpr hν)).swap

@[simp]
theorem meetMatching_toW [Fintype M] [Fintype W] (P : Market M W) {μ ν : Matching M W}
    (hμ : P.IsStable μ) (hν : P.IsStable ν) (m : M) :
    (meetMatching P hμ hν).toW m = (letI := P.prefM m; min (μ.toW m) (ν.toW m)) := rfl

@[simp]
theorem meetMatching_toM [Fintype M] [Fintype W] (P : Market M W) {μ ν : Matching M W}
    (hμ : P.IsStable μ) (hν : P.IsStable ν) (w : W) :
    (meetMatching P hμ hν).toM w = (letI := P.prefW w; max (μ.toM w) (ν.toM w)) := rfl

/-- The meet of two stable matchings is stable. -/
theorem isStable_meetMatching [Fintype M] [Fintype W] (P : Market M W) {μ ν : Matching M W}
    (hμ : P.IsStable μ) (hν : P.IsStable ν) :
    P.IsStable (meetMatching P hμ hν) := by
  unfold meetMatching
  have h : P.swap.IsStable
      (joinMatching P.swap ((P.isStable_swap_iff μ).mpr hμ) ((P.isStable_swap_iff ν).mpr hν)) :=
    isStable_joinMatching P.swap ((P.isStable_swap_iff μ).mpr hμ) ((P.isStable_swap_iff ν).mpr hν)
  exact (P.isStable_swap_iff _).mp (by simpa using h)

section StableMatchingType

set_option linter.dupNamespace false

/-- Dedicated wrapper type for stable matchings of a two-sided market `P`. -/
structure StableMatching (P : Market M W) where
  /-- The underlying partial bijection. -/
  matching : Matching M W
  /-- Proof that `matching` is stable in `P`. -/
  stable : P.IsStable matching

namespace StableMatching

@[ext]
theorem ext {P : Market M W} {μ ν : StableMatching P} (h : μ.matching = ν.matching) : μ = ν := by
  cases μ
  cases ν
  cases h
  rfl

/-- Partial order on stable matchings induced by proposer-side preferences `≤_M`. -/
instance instPartialOrder (P : Market M W) : PartialOrder (StableMatching P) where
  le μ ν := P.LeM μ.matching ν.matching
  le_refl μ m := P.leM_refl m (μ.matching.toW m)
  le_trans _ _ _ h₁ h₂ m := P.leM_trans m (h₁ m) (h₂ m)
  le_antisymm _ _ h₁ h₂ := ext (Matching.ext_toW fun m => P.leM_antisymm m (h₁ m) (h₂ m))

theorem le_iff_leM (P : Market M W) (μ ν : StableMatching P) :
    μ ≤ ν ↔ P.LeM μ.matching ν.matching := Iff.rfl

/-- Opposition of interests on `StableMatching P`: `μ ≤ ν` under proposer preferences if and only
if `ν` is weakly dispreferred to `μ` by every receiver. -/
theorem le_iff_leW (P : Market M W) (μ ν : StableMatching P) :
    μ ≤ ν ↔ P.LeW ν.matching μ.matching :=
  P.leM_iff_leW_of_isStable μ.stable ν.stable

/-- **Conway–Knuth Distributive Lattice Theorem** (Knuth 1976/1997; Roth & Sotomayor 1990,
Theorems 2.16 and 3.8; see Blair 1984 for the converse representation theorem): the set of stable
matchings of a finite market forms a distributive lattice under proposer-side preference
dominance, with pointwise `max` as join and pointwise `min` as meet. -/
instance instDistribLattice [Fintype M] [Fintype W] (P : Market M W) :
    DistribLattice (StableMatching P) where
  sup μ ν := ⟨joinMatching P μ.stable ν.stable, isStable_joinMatching P μ.stable ν.stable⟩
  le_sup_left μ ν m := by
    let _ := P.prefM m
    exact le_max_left _ _
  le_sup_right μ ν m := by
    let _ := P.prefM m
    exact le_max_right _ _
  sup_le _ _ _ h₁ h₂ m := by
    let _ := P.prefM m
    exact max_le (h₁ m) (h₂ m)
  inf μ ν := ⟨meetMatching P μ.stable ν.stable, isStable_meetMatching P μ.stable ν.stable⟩
  inf_le_left μ ν m := by
    let _ := P.prefM m
    exact min_le_left _ _
  inf_le_right μ ν m := by
    let _ := P.prefM m
    exact min_le_right _ _
  le_inf _ _ _ h₁ h₂ m := by
    let _ := P.prefM m
    exact le_min (h₁ m) (h₂ m)
  le_sup_inf x y z m := by
    let _ := P.prefM m
    show min (max (x.matching.toW m) (y.matching.toW m))
      (max (x.matching.toW m) (z.matching.toW m)) ≤
      max (x.matching.toW m) (min (y.matching.toW m) (z.matching.toW m))
    exact le_sup_inf

/-- The distributive lattice of stable matchings is bounded, with top element `daProposer P` and
bottom element `daReceiver P`. -/
instance instBoundedOrder [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (P : Market M W) : BoundedOrder (StableMatching P) where
  top := ⟨daProposer P, isStable_daProposer P⟩
  le_top μ := leM_daProposer P μ.stable
  bot := ⟨daReceiver P, isStable_daReceiver P⟩
  bot_le μ := daReceiver_leM P μ.stable

@[simp]
theorem top_matching [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W] (P : Market M W) :
    (⊤ : StableMatching P).matching = daProposer P := rfl

@[simp]
theorem bot_matching [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W] (P : Market M W) :
    (⊥ : StableMatching P).matching = daReceiver P := rfl

@[simp]
theorem sup_toW [Fintype M] [Fintype W] (P : Market M W) (μ ν : StableMatching P) (m : M) :
    (μ ⊔ ν).matching.toW m = (letI := P.prefM m; max (μ.matching.toW m) (ν.matching.toW m)) := rfl

@[simp]
theorem inf_toW [Fintype M] [Fintype W] (P : Market M W) (μ ν : StableMatching P) (m : M) :
    (μ ⊓ ν).matching.toW m = (letI := P.prefM m; min (μ.matching.toW m) (ν.matching.toW m)) := rfl

@[simp]
theorem sup_toM [Fintype M] [Fintype W] (P : Market M W) (μ ν : StableMatching P) (w : W) :
    (μ ⊔ ν).matching.toM w = (letI := P.prefW w; min (μ.matching.toM w) (ν.matching.toM w)) := rfl

@[simp]
theorem inf_toM [Fintype M] [Fintype W] (P : Market M W) (μ ν : StableMatching P) (w : W) :
    (μ ⊓ ν).matching.toM w = (letI := P.prefW w; max (μ.matching.toM w) (ν.matching.toM w)) := rfl

end StableMatching

end StableMatchingType

end Lattice

/-! ## Section 2: Group Strategy-Proofness of DA and Roth's Impossibility Theorem -/

section Incentives

variable {M W : Type*}

/-- **Dubins–Freedman (1981) / Roth (1982) / Demange–Gale–Sotomayor (1987) Coalition
Non-Manipulability** (Roth & Sotomayor 1990, Theorem 4.10): no nonempty coalition `C ⊆ M` of
proposers can misreport preferences to obtain a stable matching `μ'` of the misreported market
`P'` that strictly improves every member of `C` over `daProposer P`. -/
theorem no_coalition_manipulation_stable [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (P P' : Market M W) (C : Set M) (hC : C.Nonempty)
    (hW : P'.prefW = P.prefW) (hM : ∀ m ∉ C, P'.prefM m = P.prefM m)
    {μ' : Matching M W} (hμ' : P'.IsStable μ') :
    ∃ m ∈ C, P.leM m (μ'.toW m) ((daProposer P).toW m) := by
  by_contra hall
  push Not at hall
  have hstrict : ∀ m ∈ C, P.ltM m ((daProposer P).toW m) (μ'.toW m) := fun m hm => by
    by_contra hnot
    exact hall m hm ((P.not_ltM_iff_leM m).mp hnot)
  have hirP : P.IndividuallyRational μ' := by
    refine ⟨?_, ?_⟩
    · intro m
      by_cases hm : m ∈ C
      · have hlt := hstrict m hm
        exact ((P.ltM_iff_leM_ne m).mp
          (P.ltM_of_leM_of_ltM m ((isStable_daProposer P).1.1 m) hlt)).1
      · have hpref := hM m hm
        have hir' := hμ'.1.1 m
        show (P.prefM m).le none (μ'.toW m)
        rwa [← hpref]
    · intro w
      have hir' := hμ'.1.2 w
      show (P.prefW w).le none (μ'.toM w)
      rwa [← congrFun hW w]
  have hne : {m : M | P.ltM m ((daProposer P).toW m) (μ'.toW m)}.Nonempty := by
    rcases hC with ⟨m₀, hm₀⟩
    exact ⟨m₀, hstrict m₀ hm₀⟩
  rcases blocking_lemma P hirP hne with ⟨m, w, hnotS, _, hblk⟩
  have hmNotC : m ∉ C := fun hmC => hnotS (hstrict m hmC)
  have hblk' : P'.Blocks μ' m w := by
    refine ⟨?_, ?_⟩
    · show (P'.prefM m).lt (μ'.toW m) (some w)
      rw [hM m hmNotC]
      exact hblk.1
    · show (P'.prefW w).lt (μ'.toM w) (some m)
      rw [congrFun hW w]
      exact hblk.2
  exact hμ'.2 m w hblk'

/-- **Dubins–Freedman (1981) / Roth (1982) Group Strategy-Proofness of Proposer-Proposing DA**:
no nonempty coalition of proposers can misreport preferences so that every member of the
coalition strictly improves under `daProposer`. -/
theorem group_strategyProof_daProposer [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (P P' : Market M W) (C : Set M) (hC : C.Nonempty)
    (hW : P'.prefW = P.prefW) (hM : ∀ m ∉ C, P'.prefM m = P.prefM m) :
    ∃ m ∈ C, P.leM m ((daProposer P').toW m) ((daProposer P).toW m) :=
  no_coalition_manipulation_stable P P' C hC hW hM (isStable_daProposer P')

/-- **Individual Strategy-Proofness of Proposer-Proposing DA** (Dubins & Freedman 1981;
Roth 1982): no single proposer can strictly improve by misreporting their preferences. -/
theorem strategyProof_daProposer [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (P P' : Market M W) (m : M)
    (hW : P'.prefW = P.prefW) (hM : ∀ m' ≠ m, P'.prefM m' = P.prefM m') :
    P.leM m ((daProposer P').toW m) ((daProposer P).toW m) := by
  rcases group_strategyProof_daProposer P P' {m} ⟨m, Set.mem_singleton m⟩ hW
      (fun m' hm' => hM m' (Set.mem_singleton_iff.not.mp hm')) with ⟨m', hm', hle⟩
  rw [Set.mem_singleton_iff.mp hm'] at hle
  exact hle

/-- A matching mechanism `Φ` is stable if it outputs a stable matching for every market. -/
def IsStableMechanism (Φ : Market M W → Matching M W) : Prop :=
  ∀ P : Market M W, P.IsStable (Φ P)

/-- A matching mechanism `Φ` is strategy-proof for proposers if no proposer can strictly improve
by unilaterally misreporting preferences. -/
def IsStrategyProofM (Φ : Market M W → Matching M W) : Prop :=
  ∀ (P P' : Market M W) (m : M),
    P'.prefW = P.prefW → (∀ m' ≠ m, P'.prefM m' = P.prefM m') →
      P.leM m ((Φ P').toW m) ((Φ P).toW m)

/-- A matching mechanism `Φ` is strategy-proof for receivers if no receiver can strictly improve
by unilaterally misreporting preferences. -/
def IsStrategyProofW (Φ : Market M W → Matching M W) : Prop :=
  ∀ (P P' : Market M W) (w : W),
    P'.prefM = P.prefM → (∀ w' ≠ w, P'.prefW w' = P.prefW w') →
      P.leW w ((Φ P').toM w) ((Φ P).toM w)

/-- Helper rank function on `Option α` placing `none` and two distinguished elements `0, 1`
(via an equivalence `e : α ≃ Fin n`, `2 ≤ n`) at ranks `n + rNone`, `n + r0`, `n + r1` above
all remaining elements `k ∈ {2, ..., n - 1}`. -/
private def rankOption {α : Type*} {n : ℕ} (e : α ≃ Fin n)
    (rNone r0 r1 : ℕ) : Option α → ℕ
  | none => n + rNone
  | some a =>
    let k := (e a).val
    if k = 0 then n + r0
    else if k = 1 then n + r1
    else k

private theorem rankOption_injective {α : Type*} {n : ℕ} (e : α ≃ Fin n)
    {rNone r0 r1 : ℕ} (h01 : rNone ≠ r0) (h02 : rNone ≠ r1) (h12 : r0 ≠ r1) :
    Function.Injective (rankOption e rNone r0 r1) := by
  intro x y hxy
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b =>
      simp only [rankOption] at hxy
      split_ifs at hxy with hb0 hb1
      · omega
      · omega
      · have := (e b).isLt
        omega
  | some a =>
    cases y with
    | none =>
      simp only [rankOption] at hxy
      split_ifs at hxy with ha0 ha1
      · omega
      · omega
      · have := (e a).isLt
        omega
    | some b =>
      simp only [rankOption] at hxy
      have haLt := (e a).isLt
      have hbLt := (e b).isLt
      have heqVal : (e a).val = (e b).val := by
        split_ifs at hxy with ha0 hb0 hb1 ha1 hb0' hb1' hb0'' hb1'' <;> omega
      exact congrArg some (e.injective (Fin.ext heqVal))

@[instance_reducible]
private def mkPref {α : Type*} {n : ℕ} (e : α ≃ Fin n)
    (rNone r0 r1 : ℕ) (h01 : rNone ≠ r0) (h02 : rNone ≠ r1) (h12 : r0 ≠ r1) :
    LinearOrder (Option α) :=
  LinearOrder.lift' (rankOption e rNone r0 r1) (rankOption_injective e h01 h02 h12)

/-- Helper preference order where `none` is strictly preferred to every `some a`. -/
@[instance_reducible]
private def mkUnacceptablePref {α : Type*} {n : ℕ} (e : α ≃ Fin n) :
    LinearOrder (Option α) :=
  LinearOrder.lift' (fun x : Option α => match x with | none => n | some a => (e a).val) (by
    intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some b =>
        dsimp only at hxy
        have := (e b).isLt
        omega
    | some a =>
      cases y with
      | none =>
        dsimp only at hxy
        have := (e a).isLt
        omega
      | some b =>
        dsimp only at hxy
        exact congrArg some (e.injective (Fin.ext hxy)))

/-- **Roth's Impossibility Theorem (1982)** (Roth 1982; Roth & Sotomayor 1990, Theorem 4.4):
On any finite market with at least two proposers and at least two receivers, no matching
mechanism is simultaneously stable, strategy-proof for proposers, and strategy-proof for
receivers. -/
theorem roth_impossibility [Fintype M] [Fintype W]
    (hM : 2 ≤ Fintype.card M) (hW : 2 ≤ Fintype.card W) :
    ¬ ∃ Φ : Market M W → Matching M W,
      IsStableMechanism Φ ∧ IsStrategyProofM Φ ∧ IsStrategyProofW Φ := by
  classical
  rintro ⟨Φ, hstab, hspM, hspW⟩
  set nM := Fintype.card M
  set nW := Fintype.card W
  let eM : M ≃ Fin nM := Fintype.equivFin M
  let eW : W ≃ Fin nW := Fintype.equivFin W
  let m₀ : M := eM.symm ⟨0, by omega⟩
  let m₁ : M := eM.symm ⟨1, by omega⟩
  let w₀ : W := eW.symm ⟨0, by omega⟩
  let w₁ : W := eW.symm ⟨1, by omega⟩
  have hm₀_val : (eM m₀).val = 0 := by simp [m₀]
  have hm₁_val : (eM m₁).val = 1 := by simp [m₁]
  have hw₀_val : (eW w₀).val = 0 := by simp [w₀]
  have hw₁_val : (eW w₁).val = 1 := by simp [w₁]
  have hm01 : m₀ ≠ m₁ := by
    intro h
    have := congrArg (fun x => (eM x).val) h
    omega
  have hw01 : w₀ ≠ w₁ := by
    intro h
    have := congrArg (fun x => (eW x).val) h
    omega
  -- Preference orders for the 2×2 core submarket (all other agents find everyone unacceptable).
  -- m₀: w₀ > w₁ > none;  m₁: w₁ > w₀ > none;  w₀: m₁ > m₀ > none;  w₁: m₀ > m₁ > none.
  let prefM₀ : M → LinearOrder (Option W) := fun m =>
    if m = m₀ then mkPref eW 0 2 1 (by omega) (by omega) (by omega)
    else if m = m₁ then mkPref eW 0 1 2 (by omega) (by omega) (by omega)
    else mkUnacceptablePref eW
  let prefW₀ : W → LinearOrder (Option M) := fun w =>
    if w = w₀ then mkPref eM 0 1 2 (by omega) (by omega) (by omega)
    else if w = w₁ then mkPref eM 0 2 1 (by omega) (by omega) (by omega)
    else mkUnacceptablePref eM
  let P₀ : Market M W := ⟨prefM₀, prefW₀⟩
  -- P₁: w₀ truncates to m₁ > none > m₀.
  let prefW₁ : W → LinearOrder (Option M) := fun w =>
    if w = w₀ then mkPref eM 1 0 2 (by omega) (by omega) (by omega)
    else prefW₀ w
  let P₁ : Market M W := ⟨prefM₀, prefW₁⟩
  -- P₂: m₀ truncates to w₀ > none > w₁.
  let prefM₂ : M → LinearOrder (Option W) := fun m =>
    if m = m₀ then mkPref eW 1 2 0 (by omega) (by omega) (by omega)
    else prefM₀ m
  let P₂ : Market M W := ⟨prefM₂, prefW₀⟩
  have hIR_outM : ∀ (P : Market M W) (μ : Matching M W), P.IndividuallyRational μ →
      (∀ m, m ≠ m₀ → m ≠ m₁ → P.prefM m = mkUnacceptablePref eW) →
      ∀ m, m ≠ m₀ → m ≠ m₁ → μ.toW m = none := by
    intro P μ hir hpref m hm0 hm1
    have hle := hir.1 m
    cases h : μ.toW m with
    | none => rfl
    | some w =>
      have hle' : (mkUnacceptablePref eW).le none (some w) := by
        rw [← hpref m hm0 hm1, ← h]
        exact hle
      change nW ≤ (eW w).val at hle'
      have := (eW w).isLt
      omega
  have hIR_outW : ∀ (P : Market M W) (μ : Matching M W), P.IndividuallyRational μ →
      (∀ w, w ≠ w₀ → w ≠ w₁ → P.prefW w = mkUnacceptablePref eM) →
      ∀ w, w ≠ w₀ → w ≠ w₁ → μ.toM w = none := by
    intro P μ hir hpref w hw0 hw1
    have hle := hir.2 w
    cases h : μ.toM w with
    | none => rfl
    | some m =>
      have hle' : (mkUnacceptablePref eM).le none (some m) := by
        rw [← hpref w hw0 hw1, ← h]
        exact hle
      change nM ≤ (eM m).val at hle'
      have := (eM m).isLt
      omega
  have hw₁_top : ∀ (x : Option M), x ≠ some m₀ → (prefW₀ w₁).lt x (some m₀) := by
    intro x hx
    have hpref : prefW₀ w₁ = mkPref eM 0 2 1 (by omega) (by omega) (by omega) := by
      simp [prefW₀, hw01.symm]
    rw [hpref]
    change rankOption eM 0 2 1 x < rankOption eM 0 2 1 (some m₀)
    have hrhs : rankOption eM 0 2 1 (some m₀) = nM + 2 := by simp [rankOption, hm₀_val]
    rw [hrhs]
    cases x with
    | none => simp [rankOption]
    | some m =>
      have hne0 : (eM m).val ≠ 0 := by
        intro h0
        apply hx
        exact congrArg some (eM.injective (Fin.ext (by omega)))
      have hmLt := (eM m).isLt
      dsimp only [rankOption]
      split_ifs <;> omega
  have hm₁_top : ∀ (x : Option W), x ≠ some w₁ → (prefM₀ m₁).lt x (some w₁) := by
    intro x hx
    have hpref : prefM₀ m₁ = mkPref eW 0 1 2 (by omega) (by omega) (by omega) := by
      simp [prefM₀, hm01.symm]
    rw [hpref]
    change rankOption eW 0 1 2 x < rankOption eW 0 1 2 (some w₁)
    have hrhs : rankOption eW 0 1 2 (some w₁) = nW + 2 := by simp [rankOption, hw₁_val]
    rw [hrhs]
    cases x with
    | none => simp [rankOption]
    | some w =>
      have hne1 : (eW w).val ≠ 1 := by
        intro h1
        apply hx
        exact congrArg some (eW.injective (Fin.ext (by omega)))
      have hwLt := (eW w).isLt
      dsimp only [rankOption]
      split_ifs <;> omega
  set μ₀ := Φ P₀
  have hμ₀ : P₀.IsStable μ₀ := hstab P₀
  by_cases hcase : μ₀.toW m₀ = some w₀
  · -- Case 1: μ₀ matches m₀ with w₀; w₀ manipulates via P₁.
    have hμ₀w₀ : μ₀.toM w₀ = some m₀ := (μ₀.match_iff m₀ w₀).mp hcase
    set μ₁ := Φ P₁
    have hμ₁ : P₁.IsStable μ₁ := hstab P₁
    have hμ₁_outW : ∀ w, w ≠ w₀ → w ≠ w₁ → μ₁.toM w = none :=
      hIR_outW P₁ μ₁ hμ₁.1 (fun w hw0 hw1 => by simp [P₁, prefW₁, prefW₀, hw0, hw1])
    have hμ₁_outM : ∀ m, m ≠ m₀ → m ≠ m₁ → μ₁.toW m = none :=
      hIR_outM P₁ μ₁ hμ₁.1 (fun m hm0 hm1 => by simp [P₁, prefM₀, hm0, hm1])
    have hμ₁_w₀_ne_m₀ : μ₁.toM w₀ ≠ some m₀ := by
      intro heq
      have hir := hμ₁.1.2 w₀
      rw [heq] at hir
      have hpref : P₁.prefW w₀ = mkPref eM 1 0 2 (by omega) (by omega) (by omega) := by
        simp [P₁, prefW₁]
      change (P₁.prefW w₀).le none (some m₀) at hir
      rw [hpref] at hir
      change rankOption eM 1 0 2 none ≤ rankOption eM 1 0 2 (some m₀) at hir
      dsimp only [rankOption] at hir
      rw [hm₀_val] at hir
      split_ifs at hir <;> omega
    have hμ₁_w₁_eq_m₀ : μ₁.toM w₁ = some m₀ := by
      by_contra hne
      have hm₀_none : μ₁.toW m₀ = none := by
        cases h : μ₁.toW m₀ with
        | none => rfl
        | some w =>
          have hw := (μ₁.match_iff m₀ w).mp h
          by_cases hw0 : w = w₀
          · subst hw0
            exact absurd hw hμ₁_w₀_ne_m₀
          · by_cases hw1 : w = w₁
            · subst hw1
              exact absurd hw hne
            · have := hμ₁_outW w hw0 hw1
              simp [this] at hw
      apply hμ₁.2 m₀ w₁
      refine ⟨?_, ?_⟩
      · show (P₁.prefM m₀).lt (μ₁.toW m₀) (some w₁)
        rw [hm₀_none]
        have hpref : P₁.prefM m₀ = mkPref eW 0 2 1 (by omega) (by omega) (by omega) := by
          simp [P₁, prefM₀]
        rw [hpref]
        change rankOption eW 0 2 1 none < rankOption eW 0 2 1 (some w₁)
        simp [rankOption, hw₁_val]
      · show (P₁.prefW w₁).lt (μ₁.toM w₁) (some m₀)
        have hpref : P₁.prefW w₁ = prefW₀ w₁ := by simp [P₁, prefW₁, hw01.symm]
        rw [hpref]
        exact hw₁_top (μ₁.toM w₁) hne
    have hμ₁_w₀_eq_m₁ : μ₁.toM w₀ = some m₁ := by
      by_contra hne
      have hw₀_none : μ₁.toM w₀ = none := by
        cases h : μ₁.toM w₀ with
        | none => rfl
        | some m =>
          have hm := (μ₁.match_iff m w₀).mpr h
          by_cases hm0 : m = m₀
          · subst hm0
            exact absurd h hμ₁_w₀_ne_m₀
          · by_cases hm1 : m = m₁
            · subst hm1
              exact absurd h hne
            · have := hμ₁_outM m hm0 hm1
              simp [this] at hm
      have hm₁_none : μ₁.toW m₁ = none := by
        cases h : μ₁.toW m₁ with
        | none => rfl
        | some w =>
          have hw := (μ₁.match_iff m₁ w).mp h
          by_cases hw0 : w = w₀
          · subst hw0
            exact absurd hw hne
          · by_cases hw1 : w = w₁
            · subst hw1
              have := Option.some.inj (hw.symm.trans hμ₁_w₁_eq_m₀)
              exact absurd this.symm hm01
            · have := hμ₁_outW w hw0 hw1
              simp [this] at hw
      apply hμ₁.2 m₁ w₀
      refine ⟨?_, ?_⟩
      · show (P₁.prefM m₁).lt (μ₁.toW m₁) (some w₀)
        rw [hm₁_none]
        have hpref : P₁.prefM m₁ = mkPref eW 0 1 2 (by omega) (by omega) (by omega) := by
          simp [P₁, prefM₀, hm01.symm]
        rw [hpref]
        change rankOption eW 0 1 2 none < rankOption eW 0 1 2 (some w₀)
        simp [rankOption, hw₀_val]
      · show (P₁.prefW w₀).lt (μ₁.toM w₀) (some m₁)
        rw [hw₀_none]
        have hpref : P₁.prefW w₀ = mkPref eM 1 0 2 (by omega) (by omega) (by omega) := by
          simp [P₁, prefW₁]
        rw [hpref]
        change rankOption eM 1 0 2 none < rankOption eM 1 0 2 (some m₁)
        simp [rankOption, hm₁_val]
    have hsp := hspW P₀ P₁ w₀ rfl (fun w hw => by simp [P₀, P₁, prefW₁, hw])
    change (P₀.prefW w₀).le (μ₁.toM w₀) (μ₀.toM w₀) at hsp
    rw [hμ₁_w₀_eq_m₁, hμ₀w₀] at hsp
    have hpref : P₀.prefW w₀ = mkPref eM 0 1 2 (by omega) (by omega) (by omega) := by
      simp [P₀, prefW₀]
    rw [hpref] at hsp
    change rankOption eM 0 1 2 (some m₁) ≤ rankOption eM 0 1 2 (some m₀) at hsp
    simp [rankOption, hm₀_val, hm₁_val] at hsp
  · -- Case 2: μ₀.toW m₀ ≠ some w₀; first show μ₀.toW m₀ = some w₁, then m₀ manipulates via P₂.
    have hμ₀_outW : ∀ w, w ≠ w₀ → w ≠ w₁ → μ₀.toM w = none :=
      hIR_outW P₀ μ₀ hμ₀.1 (fun w hw0 hw1 => by simp [P₀, prefW₀, hw0, hw1])
    have hμ₀_m₀_eq_w₁ : μ₀.toW m₀ = some w₁ := by
      cases h : μ₀.toW m₀ with
      | some w =>
        by_cases hw0 : w = w₀
        · subst hw0
          exact absurd h hcase
        · by_cases hw1 : w = w₁
          · subst hw1
            rfl
          · have hw := (μ₀.match_iff m₀ w).mp h
            have := hμ₀_outW w hw0 hw1
            simp [this] at hw
      | none =>
        exfalso
        have hne : μ₀.toM w₁ ≠ some m₀ := by
          intro heq
          have := (μ₀.match_iff m₀ w₁).mpr heq
          simp [h] at this
        apply hμ₀.2 m₀ w₁
        refine ⟨?_, ?_⟩
        · show (P₀.prefM m₀).lt (μ₀.toW m₀) (some w₁)
          rw [h]
          have hpref : P₀.prefM m₀ = mkPref eW 0 2 1 (by omega) (by omega) (by omega) := by
            simp [P₀, prefM₀]
          rw [hpref]
          change rankOption eW 0 2 1 none < rankOption eW 0 2 1 (some w₁)
          simp [rankOption, hw₁_val]
        · exact hw₁_top (μ₀.toM w₁) hne
    set μ₂ := Φ P₂
    have hμ₂ : P₂.IsStable μ₂ := hstab P₂
    have hμ₂_outW : ∀ w, w ≠ w₀ → w ≠ w₁ → μ₂.toM w = none :=
      hIR_outW P₂ μ₂ hμ₂.1 (fun w hw0 hw1 => by simp [P₂, prefW₀, hw0, hw1])
    have hμ₂_outM : ∀ m, m ≠ m₀ → m ≠ m₁ → μ₂.toW m = none :=
      hIR_outM P₂ μ₂ hμ₂.1 (fun m hm0 hm1 => by simp [P₂, prefM₂, prefM₀, hm0, hm1])
    have hμ₂_m₀_ne_w₁ : μ₂.toW m₀ ≠ some w₁ := by
      intro heq
      have hir := hμ₂.1.1 m₀
      rw [heq] at hir
      have hpref : P₂.prefM m₀ = mkPref eW 1 2 0 (by omega) (by omega) (by omega) := by
        simp [P₂, prefM₂]
      change (P₂.prefM m₀).le none (some w₁) at hir
      rw [hpref] at hir
      change rankOption eW 1 2 0 none ≤ rankOption eW 1 2 0 (some w₁) at hir
      dsimp only [rankOption] at hir
      rw [hw₁_val] at hir
      split_ifs at hir <;> omega
    have hμ₂_m₁_eq_w₁ : μ₂.toW m₁ = some w₁ := by
      by_contra hne
      have hw₁_none : μ₂.toM w₁ = none := by
        cases h : μ₂.toM w₁ with
        | none => rfl
        | some m =>
          have hm := (μ₂.match_iff m w₁).mpr h
          by_cases hm0 : m = m₀
          · subst hm0
            exact absurd hm hμ₂_m₀_ne_w₁
          · by_cases hm1 : m = m₁
            · subst hm1
              exact absurd hm hne
            · have := hμ₂_outM m hm0 hm1
              simp [this] at hm
      apply hμ₂.2 m₁ w₁
      refine ⟨?_, ?_⟩
      · show (P₂.prefM m₁).lt (μ₂.toW m₁) (some w₁)
        have hpref : P₂.prefM m₁ = prefM₀ m₁ := by simp [P₂, prefM₂, hm01.symm]
        rw [hpref]
        exact hm₁_top (μ₂.toW m₁) hne
      · show (P₂.prefW w₁).lt (μ₂.toM w₁) (some m₁)
        rw [hw₁_none]
        have hpref : P₂.prefW w₁ = mkPref eM 0 2 1 (by omega) (by omega) (by omega) := by
          simp [P₂, prefW₀, hw01.symm]
        rw [hpref]
        change rankOption eM 0 2 1 none < rankOption eM 0 2 1 (some m₁)
        simp [rankOption, hm₁_val]
    have hμ₂_m₀_eq_w₀ : μ₂.toW m₀ = some w₀ := by
      by_contra hne
      have hm₀_none : μ₂.toW m₀ = none := by
        cases h : μ₂.toW m₀ with
        | none => rfl
        | some w =>
          have hw := (μ₂.match_iff m₀ w).mp h
          by_cases hw0 : w = w₀
          · subst hw0
            exact absurd h hne
          · by_cases hw1 : w = w₁
            · subst hw1
              exact absurd h hμ₂_m₀_ne_w₁
            · have := hμ₂_outW w hw0 hw1
              simp [this] at hw
      have hw₀_none : μ₂.toM w₀ = none := by
        cases h : μ₂.toM w₀ with
        | none => rfl
        | some m =>
          have hm := (μ₂.match_iff m w₀).mpr h
          by_cases hm0 : m = m₀
          · subst hm0
            exact absurd hm hne
          · by_cases hm1 : m = m₁
            · subst hm1
              have := Option.some.inj (hm.symm.trans hμ₂_m₁_eq_w₁)
              exact absurd this hw01
            · have := hμ₂_outM m hm0 hm1
              simp [this] at hm
      apply hμ₂.2 m₀ w₀
      refine ⟨?_, ?_⟩
      · show (P₂.prefM m₀).lt (μ₂.toW m₀) (some w₀)
        rw [hm₀_none]
        have hpref : P₂.prefM m₀ = mkPref eW 1 2 0 (by omega) (by omega) (by omega) := by
          simp [P₂, prefM₂]
        rw [hpref]
        change rankOption eW 1 2 0 none < rankOption eW 1 2 0 (some w₀)
        simp [rankOption, hw₀_val]
      · show (P₂.prefW w₀).lt (μ₂.toM w₀) (some m₀)
        rw [hw₀_none]
        have hpref : P₂.prefW w₀ = mkPref eM 0 1 2 (by omega) (by omega) (by omega) := by
          simp [P₂, prefW₀]
        rw [hpref]
        change rankOption eM 0 1 2 none < rankOption eM 0 1 2 (some m₀)
        simp [rankOption, hm₀_val]
    have hsp := hspM P₀ P₂ m₀ rfl (fun m hm => by simp [P₀, P₂, prefM₂, hm])
    change (P₀.prefM m₀).le (μ₂.toW m₀) (μ₀.toW m₀) at hsp
    rw [hμ₂_m₀_eq_w₀, hμ₀_m₀_eq_w₁] at hsp
    have hpref : P₀.prefM m₀ = mkPref eW 0 2 1 (by omega) (by omega) (by omega) := by
      simp [P₀, prefM₀]
    rw [hpref] at hsp
    change rankOption eW 0 2 1 (some w₀) ≤ rankOption eW 0 2 1 (some w₁) at hsp
    simp [rankOption, hw₀_val, hw₁_val] at hsp

/-- Explicit `Fin 2 × Fin 2` specialization of Roth's Impossibility Theorem (1982). -/
theorem roth_impossibility_fin2 :
    ¬ ∃ Φ : Market (Fin 2) (Fin 2) → Matching (Fin 2) (Fin 2),
      IsStableMechanism Φ ∧ IsStrategyProofM Φ ∧ IsStrategyProofW Φ :=
  roth_impossibility (M := Fin 2) (W := Fin 2) (by decide) (by decide)

end Incentives

/-! ## Section 3: Shapley–Scarf Housing Markets and Top Trading Cycles (TTC) -/

section HousingMarkets

variable {A : Type*}

/-- A Shapley–Scarf housing market (Shapley & Scarf 1974) on agent/house set `A`: each agent
`i : A` initially owns house `i` and holds a strict total preference order `pref i` over `A`
(higher is more preferred). -/
structure HousingMarket (A : Type*) where
  /-- Strict preference linear order of each agent over all houses `A`. -/
  pref : A → LinearOrder A

namespace HousingMarket

/-- Weak preference of agent `i` (`H.le i h₁ h₂` means `i` weakly prefers `h₂` to `h₁`). -/
def le (H : HousingMarket A) (i : A) (h₁ h₂ : A) : Prop :=
  (H.pref i).le h₁ h₂

/-- Strict preference of agent `i` (`H.lt i h₁ h₂` means `i` strictly prefers `h₂` to `h₁`). -/
def lt (H : HousingMarket A) (i : A) (h₁ h₂ : A) : Prop :=
  (H.pref i).lt h₁ h₂

theorem le_refl (H : HousingMarket A) (i a : A) : H.le i a a :=
  (H.pref i).le_refl a

theorem le_antisymm (H : HousingMarket A) (i : A) {a b : A}
    (hab : H.le i a b) (hba : H.le i b a) : a = b :=
  (H.pref i).le_antisymm a b hab hba

theorem lt_iff_le_ne (H : HousingMarket A) (i : A) {a b : A} :
    H.lt i a b ↔ H.le i a b ∧ a ≠ b := by
  let _ := H.pref i
  exact lt_iff_le_and_ne

theorem not_lt_iff_le (H : HousingMarket A) (i : A) {a b : A} :
    ¬ H.lt i a b ↔ H.le i b a := by
  let _ := H.pref i
  exact not_lt

/-- Coalition `S` weakly blocks allocation `x` via an internal reallocation `y` of `S`'s own
endowments if every `i ∈ S` weakly prefers `y i` to `x i` and at least one `i ∈ S` strictly
prefers `y i` to `x i`. -/
def WeaklyBlocks (H : HousingMarket A) (x : Equiv.Perm A) (S : Finset A) (y : A → A) : Prop :=
  S.Nonempty ∧
  (∀ i ∈ S, y i ∈ S) ∧
  Set.InjOn y S ∧
  (∀ i ∈ S, H.le i (x i) (y i)) ∧
  (∃ i ∈ S, H.lt i (x i) (y i))

/-- An allocation `x : Equiv.Perm A` lies in the strict core (Roth & Postlewaite 1977) if no
nonempty coalition can weakly block it via an internal reallocation of its own endowments. -/
def IsStrictCore (H : HousingMarket A) (x : Equiv.Perm A) : Prop :=
  ∀ (S : Finset A) (y : A → A), ¬ H.WeaklyBlocks x S y

end HousingMarket

/-- Agent `i`'s most preferred house among a nonempty remaining set `S`. -/
def topChoice (H : HousingMarket A) (S : Finset A) (hS : S.Nonempty) (i : A) : A :=
  letI := H.pref i
  S.max' hS

theorem topChoice_mem (H : HousingMarket A) {S : Finset A} (hS : S.Nonempty) (i : A) :
    topChoice H S hS i ∈ S := by
  let _ := H.pref i
  exact Finset.max'_mem S hS

theorem le_topChoice (H : HousingMarket A) {S : Finset A} (hS : S.Nonempty) (i : A)
    {h : A} (hh : h ∈ S) : H.le i h (topChoice H S hS i) := by
  let _ := H.pref i
  exact Finset.le_max' S h hh

/-- The set of all agents in `S` lying on a directed cycle of the top-choice graph on `S`. -/
def cycleAgents [DecidableEq A] (H : HousingMarket A) (S : Finset A) (hS : S.Nonempty) :
    Finset A :=
  S.filter (fun i => ∃ k ∈ Finset.range S.card, (topChoice H S hS)^[k + 1] i = i)

theorem cycleAgents_subset [DecidableEq A] (H : HousingMarket A) {S : Finset A}
    (hS : S.Nonempty) : cycleAgents H S hS ⊆ S :=
  Finset.filter_subset _ S

private theorem topChoice_iterate_mem (H : HousingMarket A) {S : Finset A} (hS : S.Nonempty)
    {i : A} (hi : i ∈ S) : ∀ k, (topChoice H S hS)^[k] i ∈ S
  | 0 => hi
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact topChoice_mem H hS _

theorem cycleAgents_nonempty [DecidableEq A] (H : HousingMarket A) {S : Finset A}
    (hS : S.Nonempty) : (cycleAgents H S hS).Nonempty := by
  rcases hS with ⟨a₀, ha₀⟩
  let f := topChoice H S ⟨a₀, ha₀⟩
  let g : Fin (S.card + 1) → S := fun r =>
    ⟨f^[r.val] a₀, topChoice_iterate_mem H ⟨a₀, ha₀⟩ ha₀ r.val⟩
  have hlt : Fintype.card S < Fintype.card (Fin (S.card + 1)) := by
    simp
  rcases Fintype.exists_ne_map_eq_of_card_lt g hlt with ⟨p, q, hpq, hgpq⟩
  have hval : f^[p.val] a₀ = f^[q.val] a₀ := congrArg Subtype.val hgpq
  wlog hlt_pq : p.val < q.val generalizing p q
  · exact this q p hpq.symm hgpq.symm hval.symm
      (lt_of_le_of_ne (not_lt.mp hlt_pq) (fun heq => hpq (Fin.ext heq.symm)))
  have hqLt : q.val < S.card + 1 := q.isLt
  refine ⟨f^[p.val] a₀, Finset.mem_filter.mpr ⟨topChoice_iterate_mem H ⟨a₀, ha₀⟩ ha₀ p.val,
    q.val - p.val - 1, Finset.mem_range.mpr (by omega), ?_⟩⟩
  have hstep : q.val - p.val - 1 + 1 = q.val - p.val := by omega
  rw [hstep, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt_pq)]
  exact hval.symm

theorem topChoice_mem_cycleAgents [DecidableEq A] (H : HousingMarket A) {S : Finset A}
    (hS : S.Nonempty) {i : A} (hi : i ∈ cycleAgents H S hS) :
    topChoice H S hS i ∈ cycleAgents H S hS := by
  rcases Finset.mem_filter.mp hi with ⟨_, k, hk, hfix⟩
  refine Finset.mem_filter.mpr ⟨topChoice_mem H hS i, k, hk, ?_⟩
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hfix]

private theorem iterate_mul_eq_self {α : Type*} (f : α → α) {x : α} {k : ℕ}
    (h : f^[k] x = x) : ∀ m, f^[k * m] x = x
  | 0 => rfl
  | m + 1 => by
    rw [Nat.mul_succ, Function.iterate_add_apply, h, iterate_mul_eq_self f h m]

theorem topChoice_injOn_cycleAgents [DecidableEq A] (H : HousingMarket A) {S : Finset A}
    (hS : S.Nonempty) : Set.InjOn (topChoice H S hS) (cycleAgents H S hS) := by
  intro i hi j hj hfeq
  rcases Finset.mem_filter.mp hi with ⟨_, k, _, hki⟩
  rcases Finset.mem_filter.mp hj with ⟨_, l, _, hlj⟩
  have hkl_pos : 1 ≤ (k + 1) * (l + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos l)
  have hi_kl : (topChoice H S hS)^[(k + 1) * (l + 1)] i = i :=
    iterate_mul_eq_self _ hki (l + 1)
  have hj_kl : (topChoice H S hS)^[(k + 1) * (l + 1)] j = j := by
    rw [Nat.mul_comm]
    exact iterate_mul_eq_self _ hlj (k + 1)
  have hstep : (k + 1) * (l + 1) = ((k + 1) * (l + 1) - 1) + 1 :=
    (Nat.sub_add_cancel hkl_pos).symm
  rw [← hi_kl, ← hj_kl, hstep, Function.iterate_succ_apply, Function.iterate_succ_apply, hfeq]

theorem topChoice_surjOn_cycleAgents [DecidableEq A] (H : HousingMarket A) {S : Finset A}
    (hS : S.Nonempty) {i : A} (hi : i ∈ cycleAgents H S hS) :
    ∃ j ∈ cycleAgents H S hS, topChoice H S hS j = i := by
  rcases Finset.mem_filter.mp hi with ⟨hiS, k, hk, hki⟩
  let j := (topChoice H S hS)^[k] i
  have hj_mem : j ∈ cycleAgents H S hS := by
    refine Finset.mem_filter.mpr ⟨topChoice_iterate_mem H hS hiS k, k, hk, ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hki]
  refine ⟨j, hj_mem, ?_⟩
  show topChoice H S hS ((topChoice H S hS)^[k] i) = i
  rw [← Function.iterate_succ_apply' (topChoice H S hS) k i, hki]

/-- Every agent `i₀` in `cycleAgents H S hS` belongs to a finite directed cycle `T ⊆ cycleAgents`
permuted by `topChoice H S hS`. -/
private theorem exists_cycle_of_mem_cycleAgents [DecidableEq A] (H : HousingMarket A)
    {S : Finset A} (hS : S.Nonempty) {i₀ : A} (hi₀ : i₀ ∈ cycleAgents H S hS) :
    ∃ T : Finset A, i₀ ∈ T ∧ T ⊆ cycleAgents H S hS ∧
      (∀ j ∈ T, topChoice H S hS j ∈ T) ∧ Set.InjOn (topChoice H S hS) T := by
  rcases Finset.mem_filter.mp hi₀ with ⟨_, k, _, hki⟩
  let f := topChoice H S hS
  let T : Finset A := (Finset.range (k + 1)).image (fun r => f^[r] i₀)
  have hmem_cyc : ∀ r, f^[r] i₀ ∈ cycleAgents H S hS := by
    intro r
    induction r with
    | zero => exact hi₀
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact topChoice_mem_cycleAgents H hS ih
  have hsub : T ⊆ cycleAgents H S hS := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨r, _, rfl⟩
    exact hmem_cyc r
  refine ⟨T, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), rfl⟩, hsub, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩
    have hrlt : r < k + 1 := Finset.mem_range.mp hr
    by_cases hlast : r + 1 = k + 1
    · refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), ?_⟩
      change i₀ = f (f^[r] i₀)
      rw [← Function.iterate_succ_apply' f r i₀, Nat.succ_eq_add_one, hlast, hki]
    · refine Finset.mem_image.mpr ⟨r + 1, Finset.mem_range.mpr (by omega), ?_⟩
      rw [Function.iterate_succ_apply']
  · exact (topChoice_injOn_cycleAgents H hS).mono (fun j hj => hsub hj)

/-- Recursive Top Trading Cycles (TTC) allocation function with explicit step bound `n`. -/
def ttcAux [DecidableEq A] (H : HousingMarket A) : ℕ → Finset A → A → A
  | 0, _, i => i
  | n + 1, S, i =>
    if hS : S.Nonempty then
      let C := cycleAgents H S hS
      if i ∈ C then topChoice H S hS i
      else ttcAux H n (S \ C) i
    else i

theorem ttcAux_succ_of_mem [DecidableEq A] (H : HousingMarket A) (n : ℕ) {S : Finset A}
    (hS : S.Nonempty) {i : A} (hi : i ∈ cycleAgents H S hS) :
    ttcAux H (n + 1) S i = topChoice H S hS i := by
  simp [ttcAux, hS, hi]

theorem ttcAux_succ_of_notMem [DecidableEq A] (H : HousingMarket A) (n : ℕ) {S : Finset A}
    (hS : S.Nonempty) {i : A} (hi : i ∉ cycleAgents H S hS) :
    ttcAux H (n + 1) S i = ttcAux H n (S \ cycleAgents H S hS) i := by
  simp [ttcAux, hS, hi]

/-- Underlying assignment function of Top Trading Cycles on `Finset.univ`. -/
def ttcFun [Fintype A] [DecidableEq A] (H : HousingMarket A) : A → A :=
  ttcAux H (Fintype.card A) Finset.univ

private theorem ttcAux_bijective_on [DecidableEq A] (H : HousingMarket A) :
    ∀ n (S : Finset A), S.card ≤ n →
      (∀ i ∈ S, ttcAux H n S i ∈ S) ∧
      Set.InjOn (ttcAux H n S) S ∧
      (∀ i ∉ S, ttcAux H n S i = i)
  | 0, S, hle => by
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    subst hS
    exact ⟨by simp, by simp, fun i _ => rfl⟩
  | n + 1, S, hle => by
    by_cases hS : S.Nonempty
    · have hC_sub : cycleAgents H S hS ⊆ S := cycleAgents_subset H hS
      have hC_ne : (cycleAgents H S hS).Nonempty := cycleAgents_nonempty H hS
      have hcard_lt : (S \ cycleAgents H S hS).card < S.card := by
        rw [Finset.card_sdiff_of_subset hC_sub]
        have hC_pos : 0 < (cycleAgents H S hS).card := Finset.card_pos.mpr hC_ne
        have hC_le : (cycleAgents H S hS).card ≤ S.card := Finset.card_le_card hC_sub
        omega
      have ih := ttcAux_bijective_on H n (S \ cycleAgents H S hS) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · intro i hiS
        by_cases hiC : i ∈ cycleAgents H S hS
        · rw [ttcAux_succ_of_mem H n hS hiC]
          exact topChoice_mem H hS i
        · rw [ttcAux_succ_of_notMem H n hS hiC]
          exact Finset.sdiff_subset (ih.1 i (Finset.mem_sdiff.mpr ⟨hiS, hiC⟩))
      · intro i hiS j hjS heq
        by_cases hiC : i ∈ cycleAgents H S hS <;> by_cases hjC : j ∈ cycleAgents H S hS
        · rw [ttcAux_succ_of_mem H n hS hiC, ttcAux_succ_of_mem H n hS hjC] at heq
          exact topChoice_injOn_cycleAgents H hS hiC hjC heq
        · rw [ttcAux_succ_of_mem H n hS hiC, ttcAux_succ_of_notMem H n hS hjC] at heq
          exfalso
          have hmemC : topChoice H S hS i ∈ cycleAgents H S hS :=
            topChoice_mem_cycleAgents H hS hiC
          have hmemSC : ttcAux H n (S \ cycleAgents H S hS) j ∈ S \ cycleAgents H S hS :=
            ih.1 j (Finset.mem_sdiff.mpr ⟨hjS, hjC⟩)
          rw [← heq] at hmemSC
          exact (Finset.mem_sdiff.mp hmemSC).2 hmemC
        · rw [ttcAux_succ_of_notMem H n hS hiC, ttcAux_succ_of_mem H n hS hjC] at heq
          exfalso
          have hmemC : topChoice H S hS j ∈ cycleAgents H S hS :=
            topChoice_mem_cycleAgents H hS hjC
          have hmemSC : ttcAux H n (S \ cycleAgents H S hS) i ∈ S \ cycleAgents H S hS :=
            ih.1 i (Finset.mem_sdiff.mpr ⟨hiS, hiC⟩)
          rw [heq] at hmemSC
          exact (Finset.mem_sdiff.mp hmemSC).2 hmemC
        · rw [ttcAux_succ_of_notMem H n hS hiC, ttcAux_succ_of_notMem H n hS hjC] at heq
          exact ih.2.1 (Finset.mem_sdiff.mpr ⟨hiS, hiC⟩) (Finset.mem_sdiff.mpr ⟨hjS, hjC⟩) heq
      · intro i hiNotS
        have hiNotC : i ∉ cycleAgents H S hS := fun hiC => hiNotS (hC_sub hiC)
        have hiNotSC : i ∉ S \ cycleAgents H S hS := fun h => hiNotS (Finset.mem_sdiff.mp h).1
        rw [ttcAux_succ_of_notMem H n hS hiNotC]
        exact ih.2.2 i hiNotSC
    · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst hSempty
      refine ⟨by simp, by simp, fun i _ => ?_⟩
      simp [ttcAux]

/-- The **Top Trading Cycles (TTC)** allocation permutation for a finite housing market
(Shapley & Scarf 1974). -/
noncomputable def ttc [Fintype A] [DecidableEq A] (H : HousingMarket A) : Equiv.Perm A :=
  Equiv.ofBijective (ttcFun H) (by
    have h := ttcAux_bijective_on H (Fintype.card A) Finset.univ (by simp)
    have hinj : Function.Injective (ttcFun H) := fun i j heq =>
      h.2.1 (Finset.mem_univ i) (Finset.mem_univ j) heq
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)

@[simp]
theorem ttc_apply [Fintype A] [DecidableEq A] (H : HousingMarket A) (i : A) :
    ttc H i = ttcFun H i :=
  Equiv.ofBijective_apply (ttcFun H) _ i

private theorem ttcAux_not_weaklyBlocked [DecidableEq A] (H : HousingMarket A) :
    ∀ n (S : Finset A), S.card ≤ n →
      ∀ (T : Finset A) (y : A → A),
        T.Nonempty → T ⊆ S → (∀ i ∈ T, y i ∈ T) → Set.InjOn y T →
        (∀ i ∈ T, H.le i (ttcAux H n S i) (y i)) →
        (∃ i ∈ T, H.lt i (ttcAux H n S i) (y i)) → False
  | 0, S, hle, T, _, hTne, hTS, _, _, _, _ => by
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    subst hS
    rcases hTne with ⟨i, hi⟩
    exact Finset.notMem_empty i (hTS hi)
  | n + 1, S, hle, T, y, hTne, hTS, hyT, hyInj, hweak, hstrict => by
    have hS : S.Nonempty := hTne.mono hTS
    have hC_sub : cycleAgents H S hS ⊆ S := cycleAgents_subset H hS
    have hC_ne : (cycleAgents H S hS).Nonempty := cycleAgents_nonempty H hS
    have hcard_lt : (S \ cycleAgents H S hS).card < S.card := by
      rw [Finset.card_sdiff_of_subset hC_sub]
      have hC_pos : 0 < (cycleAgents H S hS).card := Finset.card_pos.mpr hC_ne
      have hC_le : (cycleAgents H S hS).card ≤ S.card := Finset.card_le_card hC_sub
      omega
    have hy_on_TC : ∀ i ∈ T, i ∈ cycleAgents H S hS → y i = topChoice H S hS i := by
      intro i hiT hiC
      have hle1 : H.le i (topChoice H S hS i) (y i) := by
        rw [← ttcAux_succ_of_mem H n hS hiC]
        exact hweak i hiT
      have hle2 : H.le i (y i) (topChoice H S hS i) :=
        le_topChoice H hS i (hTS (hyT i hiT))
      exact (H.le_antisymm i hle1 hle2).symm
    have hy_TC_into : ∀ i ∈ T ∩ cycleAgents H S hS, y i ∈ T ∩ cycleAgents H S hS := by
      intro i hi
      rcases Finset.mem_inter.mp hi with ⟨hiT, hiC⟩
      rw [Finset.mem_inter]
      refine ⟨hyT i hiT, ?_⟩
      rw [hy_on_TC i hiT hiC]
      exact topChoice_mem_cycleAgents H hS hiC
    have hy_TC_surj : ∀ j ∈ T ∩ cycleAgents H S hS, ∃ i ∈ T ∩ cycleAgents H S hS, y i = j := by
      have hsub_img : (T ∩ cycleAgents H S hS).image y ⊆ T ∩ cycleAgents H S hS := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
        exact hy_TC_into i hi
      have hcard_img : ((T ∩ cycleAgents H S hS).image y).card =
          (T ∩ cycleAgents H S hS).card :=
        Finset.card_image_of_injOn (hyInj.mono (fun i hi => (Finset.mem_inter.mp hi).1))
      have heq_img : (T ∩ cycleAgents H S hS).image y = T ∩ cycleAgents H S hS :=
        Finset.eq_of_subset_of_card_le hsub_img (le_of_eq hcard_img.symm)
      intro j hj
      rw [← heq_img] at hj
      exact Finset.mem_image.mp hj
    have hy_Tdiff : ∀ i ∈ T \ cycleAgents H S hS, y i ∈ T \ cycleAgents H S hS := by
      intro i hi
      rcases Finset.mem_sdiff.mp hi with ⟨hiT, hiNotC⟩
      refine Finset.mem_sdiff.mpr ⟨hyT i hiT, ?_⟩
      intro hyiC
      rcases hy_TC_surj (y i) (Finset.mem_inter.mpr ⟨hyT i hiT, hyiC⟩) with ⟨j, hjTC, hyj⟩
      have hij : i = j := hyInj hiT (Finset.mem_inter.mp hjTC).1 hyj.symm
      subst hij
      exact hiNotC (Finset.mem_inter.mp hjTC).2
    rcases hstrict with ⟨i₀, hi₀T, hi₀_lt⟩
    have hi₀NotC : i₀ ∉ cycleAgents H S hS := by
      intro hi₀C
      have heq := hy_on_TC i₀ hi₀T hi₀C
      rw [ttcAux_succ_of_mem H n hS hi₀C, heq] at hi₀_lt
      exact ((H.lt_iff_le_ne i₀).mp hi₀_lt).2 rfl
    have hTdiff_ne : (T \ cycleAgents H S hS).Nonempty :=
      ⟨i₀, Finset.mem_sdiff.mpr ⟨hi₀T, hi₀NotC⟩⟩
    have hTdiff_sub : T \ cycleAgents H S hS ⊆ S \ cycleAgents H S hS :=
      Finset.sdiff_subset_sdiff hTS (Finset.Subset.refl _)
    have hTdiff_inj : Set.InjOn y ↑(T \ cycleAgents H S hS) :=
      hyInj.mono (fun i hi => Finset.mem_coe.mpr (Finset.mem_sdiff.mp (Finset.mem_coe.mp hi)).1)
    have hTdiff_weak : ∀ i ∈ T \ cycleAgents H S hS,
        H.le i (ttcAux H n (S \ cycleAgents H S hS) i) (y i) := by
      intro i hi
      rcases Finset.mem_sdiff.mp hi with ⟨hiT, hiNotC⟩
      rw [← ttcAux_succ_of_notMem H n hS hiNotC]
      exact hweak i hiT
    have hTdiff_strict : ∃ i ∈ T \ cycleAgents H S hS,
        H.lt i (ttcAux H n (S \ cycleAgents H S hS) i) (y i) := by
      refine ⟨i₀, Finset.mem_sdiff.mpr ⟨hi₀T, hi₀NotC⟩, ?_⟩
      rw [← ttcAux_succ_of_notMem H n hS hi₀NotC]
      exact hi₀_lt
    exact ttcAux_not_weaklyBlocked H n (S \ cycleAgents H S hS) (by omega)
      (T \ cycleAgents H S hS) y hTdiff_ne hTdiff_sub hy_Tdiff hTdiff_inj
      hTdiff_weak hTdiff_strict

/-- **Roth–Postlewaite Strict-Core Existence Theorem** (Roth & Postlewaite 1977, Theorem 2;
building on Shapley & Scarf 1974 for the core): the Top Trading Cycles allocation always lies in
the strict core of a finite housing market with strict preferences. -/
theorem isStrictCore_ttc [Fintype A] [DecidableEq A] (H : HousingMarket A) :
    H.IsStrictCore (ttc H) := by
  intro T y ⟨hTne, hyT, hyInj, hweak, hstrict⟩
  exact ttcAux_not_weaklyBlocked H (Fintype.card A) Finset.univ (by simp) T y
    hTne (Finset.subset_univ T) hyT hyInj
    (fun i hi => by simpa [ttc_apply, ttcFun] using hweak i hi)
    (by
      rcases hstrict with ⟨i, hi, hlt⟩
      exact ⟨i, hi, by simpa [ttc_apply, ttcFun] using hlt⟩)

/-- Unified round-by-round rigidity lemma for strict-core allocations:
if `x'` lies in the strict core of `H'`, `H'` agrees with `H` outside `K`, `x'` preserves `S`,
and every `i ∈ K ∩ S` weakly prefers `x' i` to `ttcAux H n S i` under `H`, then `x'` agrees
with `ttcAux H n S` on all of `S`. -/
private theorem eq_ttcAux_of_isStrictCore_coalition [DecidableEq A]
    (H H' : HousingMarket A) (K : Set A)
    (hagree : ∀ i ∉ K, H'.pref i = H.pref i)
    {x' : Equiv.Perm A} (hx' : H'.IsStrictCore x') :
    ∀ n (S : Finset A), S.card ≤ n →
      (∀ i ∈ S, x' i ∈ S) →
      (∀ i ∈ S, i ∈ K → H.le i (ttcAux H n S i) (x' i)) →
      ∀ i ∈ S, x' i = ttcAux H n S i
  | 0, S, hle, _, _, i, hi => by
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    subst hS
    exact absurd hi (Finset.notMem_empty i)
  | n + 1, S, hle, hx'S, hKweak, i, hi => by
    have hS : S.Nonempty := ⟨i, hi⟩
    have hC_sub : cycleAgents H S hS ⊆ S := cycleAgents_subset H hS
    have hC_ne : (cycleAgents H S hS).Nonempty := cycleAgents_nonempty H hS
    have hcard_lt : (S \ cycleAgents H S hS).card < S.card := by
      rw [Finset.card_sdiff_of_subset hC_sub]
      have hC_pos : 0 < (cycleAgents H S hS).card := Finset.card_pos.mpr hC_ne
      have hC_le : (cycleAgents H S hS).card ≤ S.card := Finset.card_le_card hC_sub
      omega
    have hx'_on_C : ∀ j ∈ cycleAgents H S hS, x' j = topChoice H S hS j := by
      intro i₀ hi₀C
      by_contra hne
      rcases exists_cycle_of_mem_cycleAgents H hS hi₀C with ⟨T, hi₀T, hTC, hfT, hfInj⟩
      have hK_eq : ∀ j ∈ cycleAgents H S hS, j ∈ K → x' j = topChoice H S hS j := by
        intro j hjC hjK
        have hle1 : H.le j (topChoice H S hS j) (x' j) := by
          rw [← ttcAux_succ_of_mem H n hS hjC]
          exact hKweak j (hC_sub hjC) hjK
        have hle2 : H.le j (x' j) (topChoice H S hS j) :=
          le_topChoice H hS j (hx'S j (hC_sub hjC))
        exact (H.le_antisymm j hle1 hle2).symm
      have hi₀NotK : i₀ ∉ K := fun hi₀K => hne (hK_eq i₀ hi₀C hi₀K)
      apply hx' T (topChoice H S hS)
      refine ⟨⟨i₀, hi₀T⟩, hfT, hfInj, ?_, ?_⟩
      · intro j hjT
        have hjC : j ∈ cycleAgents H S hS := hTC hjT
        by_cases hjK : j ∈ K
        · rw [hK_eq j hjC hjK]
          exact H'.le_refl j _
        · show (H'.pref j).le (x' j) (topChoice H S hS j)
          rw [hagree j hjK]
          exact le_topChoice H hS j (hx'S j (hC_sub hjC))
      · refine ⟨i₀, hi₀T, ?_⟩
        show (H'.pref i₀).lt (x' i₀) (topChoice H S hS i₀)
        rw [hagree i₀ hi₀NotK]
        exact (H.lt_iff_le_ne i₀).mpr ⟨le_topChoice H hS i₀ (hx'S i₀ (hC_sub hi₀C)), hne⟩
    have hx'_Sdiff : ∀ j ∈ S \ cycleAgents H S hS, x' j ∈ S \ cycleAgents H S hS := by
      intro j hj
      rcases Finset.mem_sdiff.mp hj with ⟨hjS, hjNotC⟩
      refine Finset.mem_sdiff.mpr ⟨hx'S j hjS, ?_⟩
      intro hx'jC
      rcases topChoice_surjOn_cycleAgents H hS hx'jC with ⟨u, huC, hfu⟩
      have hxu : x' u = x' j := (hx'_on_C u huC).trans hfu
      have huj : u = j := x'.injective hxu
      subst huj
      exact hjNotC huC
    by_cases hiC : i ∈ cycleAgents H S hS
    · rw [ttcAux_succ_of_mem H n hS hiC]
      exact hx'_on_C i hiC
    · rw [ttcAux_succ_of_notMem H n hS hiC]
      refine eq_ttcAux_of_isStrictCore_coalition H H' K hagree hx' n (S \ cycleAgents H S hS)
        (by omega) hx'_Sdiff ?_ i (Finset.mem_sdiff.mpr ⟨hi, hiC⟩)
      intro j hj hjK
      rcases Finset.mem_sdiff.mp hj with ⟨hjS, hjNotC⟩
      rw [← ttcAux_succ_of_notMem H n hS hjNotC]
      exact hKweak j hjS hjK

/-- **Roth–Postlewaite Strict-Core Uniqueness Theorem (1977)**: the Top Trading Cycles allocation
is the unique strict-core allocation of a finite housing market. -/
theorem unique_strictCore [Fintype A] [DecidableEq A] (H : HousingMarket A)
    {x : Equiv.Perm A} (hx : H.IsStrictCore x) : x = ttc H := by
  ext i
  rw [ttc_apply, ttcFun]
  exact eq_ttcAux_of_isStrictCore_coalition H H ∅ (fun _ _ => rfl) hx
    (Fintype.card A) Finset.univ (by simp) (fun _ _ => Finset.mem_univ _)
    (fun _ _ h => False.elim h) i (Finset.mem_univ i)

/-- Existence and uniqueness of the strict core in a Shapley–Scarf housing market
(Shapley & Scarf 1974; Roth & Postlewaite 1977). -/
theorem existsUnique_strictCore [Fintype A] [DecidableEq A] (H : HousingMarket A) :
    ∃! x : Equiv.Perm A, H.IsStrictCore x :=
  ⟨ttc H, isStrictCore_ttc H, fun _ hx => unique_strictCore H hx⟩

/-- **Strong Group Strategy-Proofness of TTC — Rigidity Form** (Roth 1982; Bird 1984):
if coalition `K` misreports preferences (`H'` agrees with `H` outside `K`) and every member of
`K` weakly prefers `ttc H'` to `ttc H` under their true preferences `H`, then `ttc H' = ttc H`. -/
theorem ttc_eq_of_coalition_weak_improve [Fintype A] [DecidableEq A]
    (H H' : HousingMarket A) (K : Set A)
    (hagree : ∀ i ∉ K, H'.pref i = H.pref i)
    (hweak : ∀ i ∈ K, H.le i (ttc H i) (ttc H' i)) :
    ttc H' = ttc H := by
  ext i
  rw [ttc_apply, ttcFun]
  exact eq_ttcAux_of_isStrictCore_coalition H H' K hagree (isStrictCore_ttc H')
    (Fintype.card A) Finset.univ (by simp) (fun _ _ => Finset.mem_univ _)
    (fun j _ hjK => by simpa [ttc_apply, ttcFun] using hweak j hjK) i (Finset.mem_univ i)

/-- **Strong Group Strategy-Proofness of TTC** (Bird 1984): no coalition can misreport
preferences so that every member weakly improves and at least one member strictly improves. -/
theorem strong_group_strategyProof_ttc [Fintype A] [DecidableEq A]
    (H H' : HousingMarket A) (K : Set A)
    (hagree : ∀ i ∉ K, H'.pref i = H.pref i) :
    ¬ ((∀ i ∈ K, H.le i (ttc H i) (ttc H' i)) ∧ (∃ i ∈ K, H.lt i (ttc H i) (ttc H' i))) := by
  rintro ⟨hweak, i₀, _, hlt⟩
  have heq : ttc H' = ttc H := ttc_eq_of_coalition_weak_improve H H' K hagree hweak
  rw [heq] at hlt
  exact ((H.lt_iff_le_ne i₀).mp hlt).2 rfl

/-- **Group Strategy-Proofness of TTC** (Roth 1982; Bird 1984; Sandholtz & Tai 2024,
Theorems 1–2): no nonempty coalition can misreport preferences so that every member strictly
improves. -/
theorem group_strategyProof_ttc [Fintype A] [DecidableEq A]
    (H H' : HousingMarket A) (K : Set A) (hK : K.Nonempty)
    (hagree : ∀ i ∉ K, H'.pref i = H.pref i) :
    ∃ i ∈ K, H.le i (ttc H' i) (ttc H i) := by
  by_contra hall
  push Not at hall
  have hstrict : ∀ i ∈ K, H.lt i (ttc H i) (ttc H' i) := fun i hi => by
    by_contra hnot
    exact hall i hi ((H.not_lt_iff_le i).mp hnot)
  rcases hK with ⟨i₀, hi₀⟩
  exact strong_group_strategyProof_ttc H H' K hagree
    ⟨fun i hi => ((H.lt_iff_le_ne i).mp (hstrict i hi)).1, ⟨i₀, hi₀, hstrict i₀ hi₀⟩⟩

/-- **Individual Strategy-Proofness of TTC** (Roth 1982): no agent can strictly improve by
unilaterally misreporting preferences. -/
theorem strategyProof_ttc [Fintype A] [DecidableEq A]
    (H H' : HousingMarket A) (i : A)
    (hagree : ∀ j ≠ i, H'.pref j = H.pref j) :
    H.le i (ttc H' i) (ttc H i) := by
  rcases group_strategyProof_ttc H H' {i} ⟨i, Set.mem_singleton i⟩
      (fun j hj => hagree j (Set.mem_singleton_iff.not.mp hj)) with ⟨j, hj, hle⟩
  rw [Set.mem_singleton_iff.mp hj] at hle
  exact hle

end HousingMarkets

end TruthMines.Core.GameTheory.StableMatching
