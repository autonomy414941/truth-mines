module

public import TruthMines.Results.PlanarHappyEndingProblem.Unrestricted4CapTheorem

/-!
# Two-Sided Residual Profiles, General 4-Cap Block Threshold Maps, and 2D Antitone Block Compression

This module proves the general horizontal `4`-cap block-compression lemma for arbitrary valid
row-triple threshold maps (`occupied_in_genBlock_le_4cap`, `missing_in_genBlock_ge`) together with
the closed-form `2`D antitone block-profile upper bound for `ES(n)` in pure Lean 4 kernel (`0 sorry`,
`0` extra `axiom`, `0 native_decide`):

1. **Two-Sided Residual Profile Injection (`n ≥ 6`)**:
   - Encodes any residual configuration `AvoidsResidualJunction n cfg` injectively into the
     `C(2n - 6, n - 4) - C(2n - 8, n - 5)`-element universe `allowedResidualProfiles n` of antitone
     row-width profiles `Fin (n - 2) → Fin (n - 4 + 1)` whose top row `(n - 3)` avoids width `1`
     (`residualProfile_mem_and_step`, `residualProfile_injective`, `card_allowedResidualProfiles`).
2. **General Horizontal `4`-Cap Block Threshold Maps (`ValidBlockThresholdMap`)**:
   - Proves that every valid row-triple threshold map `T : ValidBlockThresholdMap n` (`n ≥ 7`)
     embeds `antitoneProfiles 2 (n - 2)` (of cardinality `C(n, 2)`) injectively into
     `allowedResidualProfiles n` so that at most `C(n - 1, 2) + 1` profiles in its image can be
     occupied (`occupied_in_genBlock_le_4cap`), forcing at least `n - 2` missing residual profiles
     per block (`missing_in_genBlock_ge`). This general engine powers both the `2`D antitone
     block-profile family below and the `142`-block weighted certificate proving `ES(9) ≤ 1443` in
     `NonagonWeightedBlockBound.lean`.
3. **Closed-Form `2`D Antitone Block-Profile Packing (`n ≥ 7`, Strictly Improving Known Explicit
   Bounds Across `9 ≤ n ≤ 105`)**:
   - Indexes pairwise-disjoint `[2] × [n - 2]` blocks inside `allowedResidualProfiles n` by
     arbitrary antitone block-index profiles `g ∈ antitoneProfiles ((n - 7) / 3) (n - 2)` (of
     cardinality `C(⌊(n - 7) / 3⌋ + n - 2, n - 2)`), proving:
     `D_n ≤ C(2n - 6, n - 4) - C(2n - 8, n - 5) - C(⌊(n - 7) / 3⌋ + n - 2, n - 2) * (n - 2)`
     (`residual_2d_block_compressed_upper_bound`), and
     `ES(n) ≤ C(2n - 5, n - 2) - C(2n - 8, n - 3) + 2 - C(⌊(n - 7) / 3⌋ + n - 2, n - 2) * (n - 2)`
     (`erdos_szekeres_2d_block_compressed_upper_bound`), yielding explicit pure-kernel upper bounds
     `ES(10) ≤ 5573` (`-72` below `5645`), `ES(11) ≤ 21219` (`-90` below `21309`),
     `ES(12) ≤ 80830` (`-110` below `80940`), and `ES(13) ≤ 308102` (`-858` below `308960`).
-/

@[expose] public section

namespace TruthMines.Results.PlanarHappyEndingProblem

open scoped Classical
open OrderedPlanarConfig

/-! ## Section A: Antitone Row-Width Profiles and Stars-and-Bars Cardinality -/

/-- Finite set of antitone row-width profiles `w : Fin H → Fin (W + 1)` representing down-sets in
`[W] × [H]`. -/
def antitoneProfiles (W H : ℕ) : Finset (Fin H → Fin (W + 1)) :=
  Finset.univ.filter (fun w => ∀ r₁ r₂ : Fin H, r₁ ≤ r₂ → w r₂ ≤ w r₁)

private lemma strictMono_nat_eq_of_same_image {K : ℕ} {f g : Fin K → ℕ}
    (hf : StrictMono f) (hg : StrictMono g)
    (hImg : Finset.image f Finset.univ = Finset.image g Finset.univ) :
    ∀ t : Fin K, f t = g t := by
  have hMain : ∀ (m : ℕ) (t : Fin K), t.1 = m → f t = g t := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro t ht
      have hInG : f t ∈ Finset.image g Finset.univ := by
        rw [← hImg]; exact Finset.mem_image_of_mem f (Finset.mem_univ t)
      rcases Finset.mem_image.mp hInG with ⟨j, _, hjEq⟩
      have hInF : g t ∈ Finset.image f Finset.univ := by
        rw [hImg]; exact Finset.mem_image_of_mem g (Finset.mem_univ t)
      rcases Finset.mem_image.mp hInF with ⟨i, _, hiEq⟩
      have htj : t ≤ j := by
        by_contra hlt'
        have hlt : j < t := lt_of_not_ge hlt'
        have hij_eq : f j = g j := ih j.1 (by rw [← ht]; exact hlt) j rfl
        exact (ne_of_lt hlt) (hf.injective (hij_eq.trans hjEq))
      have hti : t ≤ i := by
        by_contra hlt'
        have hlt : i < t := lt_of_not_ge hlt'
        have hii_eq : f i = g i := ih i.1 (by rw [← ht]; exact hlt) i rfl
        exact (ne_of_lt hlt) (hg.injective (hii_eq.symm.trans hiEq))
      exact le_antisymm (hiEq ▸ hf.monotone hti) (hjEq ▸ hg.monotone htj)
  exact fun t => hMain t.1 t rfl

private lemma strictMono_nat_gap {K : ℕ} {e : Fin K → ℕ} (he : StrictMono e) :
    ∀ {a b : Fin K}, a ≤ b → e a + (b.1 - a.1) ≤ e b := by
  intro a b hab
  have hAux : ∀ (d : ℕ) (x y : Fin K), x ≤ y → y.1 - x.1 = d → e x + d ≤ e y := by
    intro d
    induction d with
    | zero =>
      intro x y hxy hd
      have hEq : x = y := Fin.ext (by have : x.1 ≤ y.1 := hxy; omega)
      subst hEq; simp
    | succ d ih =>
      intro x y hxy hd
      let yPrev : Fin K := ⟨y.1 - 1, by omega⟩
      have hxPrev : x ≤ yPrev := by change x.1 ≤ y.1 - 1; omega
      have hyLt : yPrev < y := by change y.1 - 1 < y.1; omega
      have h1 := ih x yPrev hxPrev (by dsimp [yPrev]; omega)
      have h2 : e yPrev + 1 ≤ e y := he hyLt
      omega
  exact hAux (b.1 - a.1) a b hab rfl

/-- Exact stars-and-bars cardinality `(antitoneProfiles W H).card = (W + H).choose H`. -/
lemma card_antitoneProfiles (W H : ℕ) :
    (antitoneProfiles W H).card = (W + H).choose H := by
  cases H with
  | zero =>
    have hAll : antitoneProfiles W 0 = Finset.univ := by
      ext w
      simp only [antitoneProfiles, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro r₁; exact Fin.elim0 r₁
    rw [hAll, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    simp
  | succ H' =>
    let H := H' + 1
    let toSet : (Fin H → Fin (W + 1)) → Finset ℕ :=
      fun w => Finset.image (fun j : Fin H => j.1 + (w j.rev).1) Finset.univ
    have hStrict : ∀ w ∈ antitoneProfiles W H,
        StrictMono (fun j : Fin H => j.1 + (w j.rev).1) := by
      intro w hw j₁ j₂ hj
      have hAnti := (Finset.mem_filter.mp hw).2
      have hRev : j₂.rev ≤ j₁.rev := Fin.rev_le_rev.mpr (le_of_lt hj)
      have hW : (w j₁.rev).1 ≤ (w j₂.rev).1 := hAnti j₂.rev j₁.rev hRev
      have hjVal : j₁.1 < j₂.1 := hj
      dsimp
      omega
    have hEqCard : (antitoneProfiles W H).card =
        ((Finset.range (W + H)).powersetCard H).card := by
      refine Finset.card_bij (fun w _ => toSet w) ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
          rw [Finset.mem_range]
          have := (w j.rev).2
          have := j.2
          omega
        · rw [Finset.card_image_of_injective _ (hStrict w hw).injective, Finset.card_fin]
      · intro w₁ hw₁ w₂ hw₂ hEq
        have hFunEq := strictMono_nat_eq_of_same_image (hStrict w₁ hw₁) (hStrict w₂ hw₂) hEq
        funext r
        have hAt := hFunEq r.rev
        rw [Fin.rev_rev] at hAt
        exact Fin.ext (by omega)
      · intro A hA
        rw [Finset.mem_powersetCard] at hA
        rcases hA with ⟨hASub, hACard⟩
        let e : Fin H → ℕ := fun j => (A.orderEmbOfFin hACard j : ℕ)
        have heMono : StrictMono e := fun a b hab => (A.orderEmbOfFin hACard).strictMono hab
        have heLt : ∀ j : Fin H, e j < W + H := fun j =>
          Finset.mem_range.mp (hASub (Finset.orderEmbOfFin_mem A hACard j))
        have heLow : ∀ j : Fin H, j.1 ≤ e j := by
          intro j
          have h0 := strictMono_nat_gap heMono (show (⟨0, by omega⟩ : Fin H) ≤ j from Fin.zero_le j)
          dsimp at h0
          omega
        have heHigh : ∀ j : Fin H, e j - j.1 ≤ W := by
          intro j
          let top : Fin H := ⟨H', by dsimp [H]; omega⟩
          have hjTop : j ≤ top := by change j.1 ≤ H'; have := j.2; dsimp [H] at this; omega
          have hGap := strictMono_nat_gap heMono hjTop
          have hTopLt : e top < W + (H' + 1) := heLt top
          dsimp [top] at hGap hTopLt
          omega
        let w : Fin H → Fin (W + 1) := fun r => ⟨e r.rev - r.rev.1, by have := heHigh r.rev; omega⟩
        have hwMem : w ∈ antitoneProfiles W H := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r₁ r₂ hr => ?_⟩
          change e r₂.rev - r₂.rev.1 ≤ e r₁.rev - r₁.rev.1
          have hRev : r₂.rev ≤ r₁.rev := Fin.rev_le_rev.mpr hr
          have hGap := strictMono_nat_gap heMono hRev
          have hLow2 := heLow r₂.rev
          omega
        refine ⟨w, hwMem, ?_⟩
        dsimp [toSet]
        have hPoint : ∀ j : Fin H, j.1 + (w j.rev).1 = e j := by
          intro j
          dsimp [w]
          rw [Fin.rev_rev]
          have := heLow j
          omega
        have hImgEq : Finset.image (fun j : Fin H => j.1 + (w j.rev).1) Finset.univ =
            Finset.image e Finset.univ := by
          ext x; simp [hPoint]
        rw [hImgEq]
        refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
        · rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
          exact Finset.orderEmbOfFin_mem A hACard j
        · rw [Finset.card_image_of_injective _ heMono.injective, Finset.card_fin, hACard]
    rw [hEqCard, Finset.card_powersetCard, Finset.card_range]

/-- Allowed residual profile universe for `D_n` (`n ≥ 6`): antitone row-width profiles in
`[n - 4] × [n - 2]` whose top row `n - 3` does not have width `1`. -/
def allowedResidualProfiles (n : ℕ) : Finset (Fin (n - 2) → Fin (n - 4 + 1)) :=
  (antitoneProfiles (n - 4) (n - 2)).filter (fun w =>
    if h : 0 < n - 2 then (w ⟨n - 3, by omega⟩).1 ≠ 1 else True)

/-- Exact cardinality `(allowedResidualProfiles n).card = C(2n - 6, n - 4) - C(2n - 8, n - 5)`
for all `n ≥ 6`. -/
lemma card_allowedResidualProfiles (n : ℕ) (hn : 6 ≤ n) :
    (allowedResidualProfiles n).card =
      (2 * n - 6).choose (n - 4) - (2 * n - 8).choose (n - 5) := by
  have hPos : 0 < n - 2 := by omega
  let All := antitoneProfiles (n - 4) (n - 2)
  let Excl := All.filter (fun w => (w ⟨n - 3, by omega⟩).1 = 1)
  have hAllowedEq : allowedResidualProfiles n = All \ Excl := by
    ext w
    simp only [allowedResidualProfiles, All, Excl, hPos, ↓reduceDIte, Finset.mem_filter,
      Finset.mem_sdiff]
    tauto
  have hExclSub : Excl ⊆ All := Finset.filter_subset _ _
  have hExclCard : Excl.card = (2 * n - 8).choose (n - 5) := by
    let Target := antitoneProfiles (n - 5) (n - 3)
    have hBij : Excl.card = Target.card := by
      refine Finset.card_bij
        (fun w _ => fun r : Fin (n - 3) => ⟨(w ⟨r.1, by omega⟩).1 - 1, by
          have := (w ⟨r.1, by omega⟩).2; omega⟩)
        ?_ ?_ ?_
      · intro w hw
        have hwAll := (Finset.mem_filter.mp hw).1
        have hwAnti := (Finset.mem_filter.mp hwAll).2
        have hwTop : (w ⟨n - 3, by omega⟩).1 = 1 := (Finset.mem_filter.mp hw).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r₁ r₂ hr => ?_⟩
        change (w ⟨r₂.1, by omega⟩).1 - 1 ≤ (w ⟨r₁.1, by omega⟩).1 - 1
        have h12 : (w ⟨r₂.1, by omega⟩).1 ≤ (w ⟨r₁.1, by omega⟩).1 :=
          hwAnti ⟨r₁.1, by omega⟩ ⟨r₂.1, by omega⟩ hr
        omega
      · intro w₁ hw₁ w₂ hw₂ hEq
        have hw₁All := (Finset.mem_filter.mp hw₁).1
        have hw₂All := (Finset.mem_filter.mp hw₂).1
        have hw₁Anti := (Finset.mem_filter.mp hw₁All).2
        have hw₂Anti := (Finset.mem_filter.mp hw₂All).2
        have hw₁Top : (w₁ ⟨n - 3, by omega⟩).1 = 1 := (Finset.mem_filter.mp hw₁).2
        have hw₂Top : (w₂ ⟨n - 3, by omega⟩).1 = 1 := (Finset.mem_filter.mp hw₂).2
        funext r
        by_cases hrTop : r.1 = n - 3
        · have hrEq : r = ⟨n - 3, by omega⟩ := Fin.ext hrTop
          rw [hrEq]; exact Fin.ext (hw₁Top.trans hw₂Top.symm)
        · have hrLt : r.1 < n - 3 := by have := r.2; omega
          have hAt := congrFun hEq ⟨r.1, hrLt⟩
          have hVal := Fin.ext_iff.mp hAt
          dsimp at hVal
          have hGe1 : 1 ≤ (w₁ r).1 := by
            have h1 : (w₁ ⟨n - 3, by omega⟩).1 ≤ (w₁ r).1 :=
              hw₁Anti r ⟨n - 3, by omega⟩ (by change r.1 ≤ n - 3; omega)
            omega
          have hGe2 : 1 ≤ (w₂ r).1 := by
            have h2 : (w₂ ⟨n - 3, by omega⟩).1 ≤ (w₂ r).1 :=
              hw₂Anti r ⟨n - 3, by omega⟩ (by change r.1 ≤ n - 3; omega)
            omega
          exact Fin.ext (by omega)
      · intro u hu
        have huAnti := (Finset.mem_filter.mp hu).2
        let w : Fin (n - 2) → Fin (n - 4 + 1) := fun r =>
          if hr : r.1 < n - 3 then ⟨(u ⟨r.1, hr⟩).1 + 1, by have := (u ⟨r.1, hr⟩).2; omega⟩
          else ⟨1, by omega⟩
        have hwMem : w ∈ Excl := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · intro r₁ r₂ hr
            change (w r₂).1 ≤ (w r₁).1
            dsimp [w]
            split_ifs with h2 h1 h1
            · have := huAnti ⟨r₁.1, h1⟩ ⟨r₂.1, h2⟩ hr
              change (u ⟨r₂.1, h2⟩).1 + 1 ≤ (u ⟨r₁.1, h1⟩).1 + 1
              omega
            · exfalso; have : r₁.1 ≤ r₂.1 := hr; omega
            · dsimp; omega
            · rfl
          · dsimp [w]
            split_ifs with h
            · exfalso; exact (Nat.lt_irrefl _) h
            · rfl
        refine ⟨w, hwMem, ?_⟩
        funext r
        apply Fin.ext
        dsimp [w]
        have hr : (⟨r.1, by omega⟩ : Fin (n - 2)).1 < n - 3 := r.2
        simp only [hr, ↓reduceDIte]
        omega
    rw [hBij, card_antitoneProfiles, ← Nat.choose_symm (by omega : n - 3 ≤ (n - 5) + (n - 3))]
    have h1 : (n - 5) + (n - 3) = 2 * n - 8 := by omega
    have h2 : ((n - 5) + (n - 3)) - (n - 3) = n - 5 := by omega
    rw [h2]; rw [h1]
  have hAllCard : All.card = (2 * n - 6).choose (n - 4) := by
    dsimp [All]
    rw [card_antitoneProfiles, ← Nat.choose_symm (by omega : n - 2 ≤ (n - 4) + (n - 2))]
    have h1 : (n - 4) + (n - 2) = 2 * n - 6 := by omega
    have h2 : ((n - 4) + (n - 2)) - (n - 2) = n - 4 := by omega
    rw [h2]; rw [h1]
  rw [hAllowedEq, Finset.card_sdiff, Finset.inter_eq_left.mpr hExclSub, hAllCard, hExclCard]

/-! ## Section B: Two-Sided Residual Profile Injection and Nassajian Mojarrad–Vlachos Bound -/

section TwoSidedResidualEncoding

/-- Maximum length of a cap starting with `(u, v)` (`u < v`). -/
noncomputable def capStartLen {N : ℕ} (cfg : OrderedPlanarConfig N) (u v : Fin N) : ℕ :=
  sSup {k : ℕ | ∃ A : List (Fin N), IsCapChain cfg (u :: v :: A) ∧ (u :: v :: A).length = k}

/-- Maximum length of a cup ending with `(u, v)` (`u < v`). -/
noncomputable def cupEndLen {N : ℕ} (cfg : OrderedPlanarConfig N) (u v : Fin N) : ℕ :=
  sSup {k : ℕ | ∃ U : List (Fin N), IsCupChain cfg (U ++ [u, v]) ∧ (U ++ [u, v]).length = k}

lemma capStartLen_spec {N a : ℕ} (cfg : OrderedPlanarConfig N) (ha : 3 ≤ a)
    (hNoCap : ¬ HasNCap cfg a) {u v : Fin N} (huv : u < v) :
    2 ≤ capStartLen cfg u v ∧ capStartLen cfg u v ≤ a - 1 ∧
    ∃ A : List (Fin N), IsCapChain cfg (u :: v :: A) ∧
      (u :: v :: A).length = capStartLen cfg u v := by
  let S := {k : ℕ | ∃ A : List (Fin N), IsCapChain cfg (u :: v :: A) ∧ (u :: v :: A).length = k}
  have h2 : 2 ∈ S := ⟨[], IsCapChain.pair u v huv, rfl⟩
  have hBdd : BddAbove S := by
    refine ⟨a - 1, fun k hk => ?_⟩
    rcases hk with ⟨A, hA, rfl⟩
    by_contra hGt
    have hGe : a ≤ (u :: v :: A).length := by omega
    have hRed := (OrderedTripleColoring.ofPlanar_isRedCap_iff cfg (u :: v :: A)).mpr hA
    have hTake := (OrderedTripleColoring.ofPlanar_isRedCap_iff cfg _).mp
      (OrderedTripleColoring.isRedCap_take a hRed)
    exact hNoCap ⟨(u :: v :: A).take a, hTake, by rw [List.length_take]; omega⟩
  have hMem : sSup S ∈ S := Nat.sSup_mem ⟨2, h2⟩ hBdd
  have hLe : sSup S ≤ a - 1 := by
    rcases hMem with ⟨A, hA, hLen⟩
    by_contra hGt
    have hGe : a ≤ (u :: v :: A).length := by omega
    have hRed := (OrderedTripleColoring.ofPlanar_isRedCap_iff cfg (u :: v :: A)).mpr hA
    have hTake := (OrderedTripleColoring.ofPlanar_isRedCap_iff cfg _).mp
      (OrderedTripleColoring.isRedCap_take a hRed)
    exact hNoCap ⟨(u :: v :: A).take a, hTake, by rw [List.length_take]; omega⟩
  exact ⟨le_csSup hBdd h2, hLe, hMem⟩

lemma cupEndLen_spec {N b : ℕ} (cfg : OrderedPlanarConfig N) (hb : 3 ≤ b)
    (hNoCup : ¬ HasNCup cfg b) {u v : Fin N} (huv : u < v) :
    2 ≤ cupEndLen cfg u v ∧ cupEndLen cfg u v ≤ b - 1 ∧
    ∃ U : List (Fin N), IsCupChain cfg (U ++ [u, v]) ∧
      (U ++ [u, v]).length = cupEndLen cfg u v := by
  let S := {k : ℕ | ∃ U : List (Fin N), IsCupChain cfg (U ++ [u, v]) ∧ (U ++ [u, v]).length = k}
  have h2 : 2 ∈ S := ⟨[], IsCupChain.pair u v huv, rfl⟩
  have hBdd : BddAbove S := by
    refine ⟨b - 1, fun k hk => ?_⟩
    rcases hk with ⟨U, hU, rfl⟩
    by_contra hGt
    have hGe : b ≤ (U ++ [u, v]).length := by omega
    have hBlue := (OrderedTripleColoring.ofPlanar_isBlueCup_iff cfg (U ++ [u, v])).mpr hU
    have hTake := (OrderedTripleColoring.ofPlanar_isBlueCup_iff cfg _).mp
      (OrderedTripleColoring.isBlueCup_take b hBlue)
    exact hNoCup ⟨(U ++ [u, v]).take b, hTake, by rw [List.length_take]; omega⟩
  have hMem : sSup S ∈ S := Nat.sSup_mem ⟨2, h2⟩ hBdd
  have hLe : sSup S ≤ b - 1 := by
    rcases hMem with ⟨U, hU, hLen⟩
    by_contra hGt
    have hGe : b ≤ (U ++ [u, v]).length := by omega
    have hBlue := (OrderedTripleColoring.ofPlanar_isBlueCup_iff cfg (U ++ [u, v])).mpr hU
    have hTake := (OrderedTripleColoring.ofPlanar_isBlueCup_iff cfg _).mp
      (OrderedTripleColoring.isBlueCup_take b hBlue)
    exact hNoCup ⟨(U ++ [u, v]).take b, hTake, by rw [List.length_take]; omega⟩
  exact ⟨le_csSup hBdd h2, hLe, hMem⟩

/-- First two-sided coordinate `aLab cfg n u v = (n - 2) - capStartLen cfg u v ∈ [1, n - 4]`. -/
noncomputable def aLab {N : ℕ} (cfg : OrderedPlanarConfig N) (n : ℕ) (u v : Fin N) : ℕ :=
  (n - 2) - capStartLen cfg u v

/-- Second two-sided coordinate `bLab cfg u v = cupEndLen cfg u v - 1 ∈ [1, n - 2]`. -/
noncomputable def bLab {N : ℕ} (cfg : OrderedPlanarConfig N) (u v : Fin N) : ℕ :=
  cupEndLen cfg u v - 1

lemma aLab_bLab_props {N n : ℕ} (hn : 6 ≤ n) {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsResidualJunction n cfg) :
    (∀ {u v : Fin N}, u < v →
      1 ≤ aLab cfg n u v ∧ aLab cfg n u v ≤ n - 4 ∧
      1 ≤ bLab cfg u v ∧ bLab cfg u v ≤ n - 2 ∧
      ¬ (aLab cfg n u v = 1 ∧ bLab cfg u v = n - 2)) ∧
    (∀ {t u v : Fin N}, CapTriple cfg t u v → aLab cfg n t u < aLab cfg n u v) ∧
    (∀ {t u v : Fin N}, CupTriple cfg t u v → bLab cfg t u < bLab cfg u v) := by
  have hNoCupN : ¬ HasNCup cfg n := by
    rintro ⟨U, hU, hLen⟩
    exact hAvoid.2.1 (hasConvexNGon_of_isCupChain hU hLen)
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    obtain ⟨hC2, hCM, A, hACap, hALen⟩ := capStartLen_spec cfg (a := n - 2) (by omega) hAvoid.1 huv
    obtain ⟨hU2, hUM, U, hUCup, hULen⟩ := cupEndLen_spec cfg (b := n) (by omega) hNoCupN huv
    unfold aLab bLab
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    rintro ⟨hA1, hBN2⟩
    have hCLen : (u :: v :: A).length = n - 3 := by omega
    have hULen' : (U ++ [u]).length = n - 2 := by simp at hULen ⊢; omega
    have hUPref : IsCupChain cfg (U ++ [u]) := by
      have hSub : (U ++ [u]).Sublist (U ++ [u, v]) := by simp
      exact hUCup.sublist hSub
    exact hAvoid.2.2 ⟨u, U ++ [u], u :: v :: A, hUPref, hULen', by simp, hACap, hCLen, rfl⟩
  · intro t u v hCap
    obtain ⟨hC2_tu, hCM_tu, _⟩ := capStartLen_spec cfg (a := n - 2) (by omega) hAvoid.1 hCap.1
    obtain ⟨hC2_uv, hCM_uv, A, hACap, hALen⟩ :=
      capStartLen_spec cfg (a := n - 2) (by omega) hAvoid.1 hCap.2.1
    have hExt : IsCapChain cfg (t :: u :: v :: A) := IsCapChain.cons t u v A hCap hACap
    have hBdd : BddAbove {k : ℕ | ∃ B : List (Fin N),
        IsCapChain cfg (t :: u :: B) ∧ (t :: u :: B).length = k} := by
      refine ⟨n - 3, fun k hk => ?_⟩
      rcases hk with ⟨B, hB, rfl⟩
      by_contra hGt
      have hGe : n - 2 ≤ (t :: u :: B).length := by omega
      have hRed := (OrderedTripleColoring.ofPlanar_isRedCap_iff cfg (t :: u :: B)).mpr hB
      have hTake := (OrderedTripleColoring.ofPlanar_isRedCap_iff cfg _).mp
        (OrderedTripleColoring.isRedCap_take (n - 2) hRed)
      exact hAvoid.1 ⟨_, hTake, by rw [List.length_take]; omega⟩
    have hGe : capStartLen cfg u v + 1 ≤ capStartLen cfg t u :=
      le_csSup hBdd ⟨v :: A, hExt, by simp at hALen ⊢; omega⟩
    unfold aLab
    omega
  · intro t u v hCup
    obtain ⟨hU2_tu, _, U, hUCup, hULen⟩ :=
      cupEndLen_spec cfg (b := n) (by omega) hNoCupN hCup.1
    obtain ⟨hU2_uv, _, _⟩ :=
      cupEndLen_spec cfg (b := n) (by omega) hNoCupN hCup.2.1
    have hExt : IsCupChain cfg ((U ++ [t]) ++ [u, v]) := by
      simpa [List.append_assoc] using hUCup.snoc hCup
    have hBdd : BddAbove {k : ℕ | ∃ V : List (Fin N),
        IsCupChain cfg (V ++ [u, v]) ∧ (V ++ [u, v]).length = k} := by
      refine ⟨n - 1, fun k hk => ?_⟩
      rcases hk with ⟨V, hV, rfl⟩
      by_contra hGt
      have hGe : n ≤ (V ++ [u, v]).length := by omega
      have hBlue := (OrderedTripleColoring.ofPlanar_isBlueCup_iff cfg (V ++ [u, v])).mpr hV
      have hTake := (OrderedTripleColoring.ofPlanar_isBlueCup_iff cfg _).mp
        (OrderedTripleColoring.isBlueCup_take n hBlue)
      exact hNoCupN ⟨_, hTake, by rw [List.length_take]; omega⟩
    have hGe : cupEndLen cfg t u + 1 ≤ cupEndLen cfg u v :=
      le_csSup hBdd ⟨U ++ [t], hExt, by simp at hULen ⊢; omega⟩
    unfold bLab
    omega

/-- Two-sided row-width profile `w_v ∈ allowedResidualProfiles n` attached to vertex `v : Fin N`. -/
noncomputable def residualProfile {N n : ℕ} (cfg : OrderedPlanarConfig N) (hn : 6 ≤ n)
    (hAvoid : AvoidsResidualJunction n cfg) (v : Fin N) :
    Fin (n - 2) → Fin (n - 4 + 1) := fun ρ =>
  let S := (Finset.univ.filter (fun u : Fin N => u < v ∧ ρ.1 + 1 ≤ bLab cfg u v)).image
    (fun u => aLab cfg n u v)
  if hNe : S.Nonempty then
    ⟨S.max' hNe, by
      obtain ⟨u, huFilter, hEqMax⟩ := Finset.mem_image.mp (Finset.max'_mem S hNe)
      have huv : u < v := (Finset.mem_filter.mp huFilter).2.1
      have hProps := (aLab_bLab_props hn hAvoid).1 huv
      omega⟩
  else ⟨0, by omega⟩

lemma residualProfile_mem_and_step {N n : ℕ} (cfg : OrderedPlanarConfig N) (hn : 6 ≤ n)
    (hAvoid : AvoidsResidualJunction n cfg) :
    (∀ v : Fin N, residualProfile cfg hn hAvoid v ∈ allowedResidualProfiles n) ∧
    (∀ {u v : Fin N} (huv : u < v),
      let b := bLab cfg u v
      have hb : b - 1 < n - 2 := by have := (aLab_bLab_props hn hAvoid).1 huv; omega
      (residualProfile cfg hn hAvoid u ⟨b - 1, hb⟩).1 < aLab cfg n u v ∧
      aLab cfg n u v ≤ (residualProfile cfg hn hAvoid v ⟨b - 1, hb⟩).1) := by
  have ⟨hBds, hCapGrow, hCupGrow⟩ := aLab_bLab_props hn hAvoid
  refine ⟨?_, ?_⟩
  · intro v
    have hPos : 0 < n - 2 := by omega
    simp only [allowedResidualProfiles, hPos, ↓reduceDIte, Finset.mem_filter]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · intro r₁ r₂ hr
      change (residualProfile cfg hn hAvoid v r₂).1 ≤ (residualProfile cfg hn hAvoid v r₁).1
      unfold residualProfile
      let S₁ := (Finset.univ.filter (fun u : Fin N => u < v ∧ r₁.1 + 1 ≤ bLab cfg u v)).image
        (fun u => aLab cfg n u v)
      let S₂ := (Finset.univ.filter (fun u : Fin N => u < v ∧ r₂.1 + 1 ≤ bLab cfg u v)).image
        (fun u => aLab cfg n u v)
      have hSub : S₂ ⊆ S₁ := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
        have hu' := (Finset.mem_filter.mp hu).2
        have hrVal : r₁.1 ≤ r₂.1 := hr
        exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'.1, by omega⟩, rfl⟩
      change (if hNe2 : S₂.Nonempty then (⟨S₂.max' hNe2, _⟩ : Fin (n - 4 + 1)) else ⟨0, _⟩).1 ≤
             (if hNe1 : S₁.Nonempty then (⟨S₁.max' hNe1, _⟩ : Fin (n - 4 + 1)) else ⟨0, _⟩).1
      split_ifs with hNe2 hNe1 hNe1
      · exact Finset.max'_le S₂ hNe2 _ (fun x hx => Finset.le_max' S₁ x (hSub hx))
      · exfalso; exact hNe1 (hNe2.mono hSub)
      · exact Nat.zero_le _
      · exact le_rfl
    · intro hEq1
      unfold residualProfile at hEq1
      let Stop := (Finset.univ.filter (fun u : Fin N => u < v ∧ (n - 3) + 1 ≤ bLab cfg u v)).image
        (fun u => aLab cfg n u v)
      change (if hNe : Stop.Nonempty then (⟨Stop.max' hNe, _⟩ : Fin (n - 4 + 1)) else ⟨0, _⟩).1 = 1 at hEq1
      split_ifs at hEq1 with hNe
      · dsimp at hEq1
        rcases hNe with ⟨a₀, ha₀⟩
        have ha₀Le : a₀ ≤ 1 := hEq1 ▸ Finset.le_max' Stop a₀ ha₀
        rcases Finset.mem_image.mp ha₀ with ⟨u, hu, rfl⟩
        have ⟨huv, hbGe⟩ := (Finset.mem_filter.mp hu).2
        have ⟨ha1, _, _, hbLe, hNotBoth⟩ := hBds huv
        exact hNotBoth ⟨by omega, by omega⟩
  · intro u v huv
    dsimp
    have ⟨ha1, _, hb1, hbLe, _⟩ := hBds huv
    have hb : bLab cfg u v - 1 < n - 2 := by omega
    let ρ : Fin (n - 2) := ⟨bLab cfg u v - 1, hb⟩
    have hρEq : ρ.1 + 1 = bLab cfg u v := by dsimp [ρ]; omega
    constructor
    · by_contra hNotLt
      have hLeU : aLab cfg n u v ≤ (residualProfile cfg hn hAvoid u ρ).1 := le_of_not_gt hNotLt
      unfold residualProfile at hLeU
      let Su := (Finset.univ.filter (fun t : Fin N => t < u ∧ ρ.1 + 1 ≤ bLab cfg t u)).image
        (fun t => aLab cfg n t u)
      change aLab cfg n u v ≤
        (if hNe : Su.Nonempty then (⟨Su.max' hNe, _⟩ : Fin (n - 4 + 1)) else ⟨0, _⟩).1 at hLeU
      split_ifs at hLeU with hNe
      · dsimp at hLeU
        obtain ⟨t, htFilter, htMax⟩ := Finset.mem_image.mp (Finset.max'_mem Su hNe)
        have ⟨htu, hbtu⟩ := (Finset.mem_filter.mp htFilter).2
        rw [hρEq] at hbtu
        have hatu : aLab cfg n u v ≤ aLab cfg n t u := by omega
        rcases cfg.cupTriple_or_capTriple htu huv with hCup | hCap
        · have := hCupGrow hCup; omega
        · have := hCapGrow hCap; omega
      · dsimp at hLeU; omega
    · unfold residualProfile
      let Sv := (Finset.univ.filter (fun x : Fin N => x < v ∧ ρ.1 + 1 ≤ bLab cfg x v)).image
        (fun x => aLab cfg n x v)
      have hInSv : aLab cfg n u v ∈ Sv :=
        Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, by omega⟩, rfl⟩
      have hNe : Sv.Nonempty := ⟨_, hInSv⟩
      change aLab cfg n u v ≤
        (if h : Sv.Nonempty then (⟨Sv.max' h, _⟩ : Fin (n - 4 + 1)) else ⟨0, _⟩).1
      simp only [hNe, ↓reduceDIte]
      exact Finset.le_max' Sv _ hInSv

lemma residualProfile_injective {N n : ℕ} (cfg : OrderedPlanarConfig N) (hn : 6 ≤ n)
    (hAvoid : AvoidsResidualJunction n cfg) :
    Function.Injective (residualProfile cfg hn hAvoid) := by
  obtain ⟨_, hStep⟩ := residualProfile_mem_and_step cfg hn hAvoid
  intro x y hEq
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨hLt, hLe⟩ := hStep hxy
    rw [hEq] at hLt
    omega
  · rfl
  · obtain ⟨hLt, hLe⟩ := hStep hyx
    rw [← hEq] at hLt
    omega

/-- Every configuration avoiding `((n - 1)`-cap, `(n - 1)`-cup, `n`-gon)` (`n ≥ 4`)
has size at most `(2 * n - 6).choose (n - 3)`. -/
theorem balanced_cap_cup_le_choose {N n : ℕ} (hn : 4 ≤ n) {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsCapCupGon n (n - 1) (n - 1) cfg) :
    N ≤ (2 * n - 6).choose (n - 3) := by
  have hBound := planar_cap_cup_bound cfg (by omega) (by omega) hAvoid.1 hAvoid.2.1
  have h1 : (n - 1) + (n - 1) - 4 = 2 * n - 6 := by omega
  have h2 : n - 1 - 2 = n - 3 := by omega
  rwa [h1, h2] at hBound

lemma binomial_nmv_identity (n : ℕ) (hn : 6 ≤ n) :
    (2 * n - 6).choose (n - 3) +
      ((2 * n - 6).choose (n - 4) - (2 * n - 8).choose (n - 5)) + 2 =
    (2 * n - 5).choose (n - 2) - (2 * n - 8).choose (n - 3) + 2 := by
  have hPas : (2 * n - 6).choose (n - 3) + (2 * n - 6).choose (n - 4) =
      (2 * n - 5).choose (n - 2) := by
    have h1 : 2 * n - 5 = (2 * n - 6) + 1 := by omega
    have h2 : n - 3 = (n - 4) + 1 := by omega
    have hEq1 : (2 * n - 6).choose (n - 4) + (2 * n - 6).choose ((n - 4) + 1) =
        ((2 * n - 6) + 1).choose ((n - 4) + 1) := (Nat.choose_succ_succ (2 * n - 6) (n - 4)).symm
    rw [← h1, ← h2] at hEq1
    have hSym : (2 * n - 5).choose (n - 3) = (2 * n - 5).choose (n - 2) := by
      rw [← Nat.choose_symm (by omega : n - 2 ≤ 2 * n - 5)]
      congr 1; omega
    omega
  have hSym2 : (2 * n - 8).choose (n - 5) = (2 * n - 8).choose (n - 3) := by
    rw [← Nat.choose_symm (by omega : n - 3 ≤ 2 * n - 8)]
    congr 1; omega
  have hSubLe : (2 * n - 8).choose (n - 5) ≤ (2 * n - 6).choose (n - 4) := by
    have hA : (2 * n - 8).choose (n - 5) ≤ (2 * n - 7).choose (n - 4) := by
      have hStep := Nat.choose_succ_succ (2 * n - 8) (n - 5)
      simp only [Nat.succ_eq_add_one] at hStep
      have h7 : (2 * n - 8) + 1 = 2 * n - 7 := by omega
      have h4 : (n - 5) + 1 = n - 4 := by omega
      rw [h7, h4] at hStep
      omega
    have hB : (2 * n - 7).choose (n - 4) ≤ (2 * n - 6).choose (n - 4) :=
      Nat.choose_le_choose (n - 4) (by omega)
    exact le_trans hA hB
  omega

end TwoSidedResidualEncoding

/-! ## Section C: General Horizontal 4-Cap Block Threshold Maps and 2D Antitone Block Compression -/

section GeneralAnd2D4CapBlockCompression

private lemma fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  rcases c with ⟨_ | _ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

/-- A general horizontal `[2] × [n - 2]` row-triple threshold map into `[n - 4] × [n - 2]` whose
cross-row step inequalities transfer `CapTriple` growth in `aLab` to strict growth of the
compressed horizontal index in `{1, 2}`. -/
structure ValidBlockThresholdMap (n : ℕ) where
  val : Fin (n - 2) → Fin 3 → ℕ
  strict_row : ∀ r : Fin (n - 2),
    val r 0 < val r 1 ∧ val r 1 < val r 2 ∧ val r 2 ≤ n - 4
  top_ne_one : ∀ (r : Fin (n - 2)) (c : Fin 3),
    r.1 = n - 3 → val r c ≠ 1
  antitone_row : ∀ (r₁ r₂ : Fin (n - 2)) (c : Fin 3),
    r₁ ≤ r₂ → val r₂ c ≤ val r₁ c
  cross_step : ∀ (r₁ r₂ : Fin (n - 2)),
    r₁ < r₂ →
    val r₂ 1 ≤ val r₁ 0 + 1 ∧ val r₂ 2 ≤ val r₁ 1 + 1

lemma ValidBlockThresholdMap.mono_col {n : ℕ} (T : ValidBlockThresholdMap n)
    (r : Fin (n - 2)) {c₁ c₂ : Fin 3} (hc : c₁ ≤ c₂) :
    T.val r c₁ ≤ T.val r c₂ := by
  have hs := T.strict_row r
  have hle : c₁.1 ≤ c₂.1 := hc
  rcases fin3_cases c₁ with rfl | rfl | rfl <;>
  rcases fin3_cases c₂ with rfl | rfl | rfl <;>
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hle <;> omega

lemma ValidBlockThresholdMap.le_width {n : ℕ} (T : ValidBlockThresholdMap n)
    (r : Fin (n - 2)) (c : Fin 3) :
    T.val r c ≤ n - 4 := by
  have hs := T.strict_row r
  have hm := T.mono_col r (show c ≤ 2 by change c.1 ≤ 2; have := c.2; omega)
  omega

/-- Embedding of `[2] × [n - 2]` profiles into `[n - 4] × [n - 2]` induced by `T`. -/
def genBlockProfileMap {n : ℕ} (T : ValidBlockThresholdMap n)
    (u : Fin (n - 2) → Fin 3) : Fin (n - 2) → Fin (n - 4 + 1) :=
  fun r => ⟨T.val r (u r), Nat.lt_succ_of_le (T.le_width r (u r))⟩

lemma genBlockProfileMap_injective {n : ℕ} (T : ValidBlockThresholdMap n) :
    Function.Injective (genBlockProfileMap T) := by
  intro u₁ u₂ hEq
  funext r
  have hAt : T.val r (u₁ r) = T.val r (u₂ r) := Fin.ext_iff.mp (congrFun hEq r)
  have hs := T.strict_row r
  rcases fin3_cases (u₁ r) with h1 | h1 | h1 <;>
  rcases fin3_cases (u₂ r) with h2 | h2 | h2 <;>
  rw [h1, h2] at hAt ⊢ <;> omega

lemma genBlockProfileMap_mem_allowed {n : ℕ} (hn : 7 ≤ n) (T : ValidBlockThresholdMap n)
    {u : Fin (n - 2) → Fin 3} (hu : u ∈ antitoneProfiles 2 (n - 2)) :
    genBlockProfileMap T u ∈ allowedResidualProfiles n := by
  have huAnti := (Finset.mem_filter.mp hu).2
  have hPos : 0 < n - 2 := by omega
  simp only [allowedResidualProfiles, hPos, ↓reduceDIte, Finset.mem_filter]
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · intro r₁ r₂ hr
    change T.val r₂ (u r₂) ≤ T.val r₁ (u r₁)
    exact le_trans (T.mono_col r₂ (huAnti r₁ r₂ hr)) (T.antitone_row r₁ r₂ (u r₁) hr)
  · exact T.top_ne_one ⟨n - 3, by omega⟩ (u ⟨n - 3, by omega⟩) rfl

/-- Image finset `Im(T) ⊆ allowedResidualProfiles n` of a valid horizontal `4`-cap block map. -/
def genBlockImage {n : ℕ} (T : ValidBlockThresholdMap n) :
    Finset (Fin (n - 2) → Fin (n - 4 + 1)) :=
  (antitoneProfiles 2 (n - 2)).image (genBlockProfileMap T)

lemma genBlockImage_subset_allowed {n : ℕ} (hn : 7 ≤ n) (T : ValidBlockThresholdMap n) :
    genBlockImage T ⊆ allowedResidualProfiles n := by
  intro w hw
  rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
  exact genBlockProfileMap_mem_allowed hn T hu

lemma card_genBlockImage {n : ℕ} (hn : 7 ≤ n) (T : ValidBlockThresholdMap n) :
    (genBlockImage T).card = n.choose 2 := by
  dsimp [genBlockImage]
  rw [Finset.card_image_of_injective _ (genBlockProfileMap_injective T),
    card_antitoneProfiles 2 (n - 2), ← Nat.choose_symm (by omega : n - 2 ≤ 2 + (n - 2))]
  have h1 : 2 + (n - 2) = n := by omega
  have h2 : (2 + (n - 2)) - (n - 2) = 2 := by omega
  rw [h2]; rw [h1]

/-- **General Horizontal `4`-Cap Block Occupation Lemma (`n ≥ 7`)**:
For any valid block threshold map `T : ValidBlockThresholdMap n` and any residual configuration
`AvoidsResidualJunction n cfg`, at most `(n - 1).choose 2 + 1` vertices have residual profiles in
`genBlockImage T`. -/
theorem occupied_in_genBlock_le_4cap {N n : ℕ} (hn : 7 ≤ n) {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsResidualJunction n cfg) (T : ValidBlockThresholdMap n) :
    (Finset.univ.filter (fun v : Fin N =>
      residualProfile cfg (by omega) hAvoid v ∈ genBlockImage T)).card ≤
      (n - 1).choose 2 + 1 := by
  let prof := residualProfile cfg (by omega) hAvoid
  let Im := genBlockImage T
  let Vm := Finset.univ.filter (fun v : Fin N => prof v ∈ Im)
  change Vm.card ≤ (n - 1).choose 2 + 1
  by_contra hGt
  have hVmGe : (n - 1).choose 2 + 2 ≤ Vm.card := by omega
  have hNotAv : ¬ AvoidsCapCupGon n 4 n (cfg.restrictFinset Vm) := by
    intro hAv
    have := unrestricted_4cap_upper_bound (n := n) (by omega) hAv
    omega
  have hNoCupVm : ¬ HasNCup (cfg.restrictFinset Vm) n := by
    rintro ⟨U, hU, hLen⟩
    exact hAvoid.2.1 (hasConvexNGon_of_restrictFinset (hasConvexNGon_of_isCupChain hU hLen))
  have hNoGonVm : ¬ HasConvexNGon n (cfg.restrictFinset Vm).pointFinset :=
    fun hG => hAvoid.2.1 (hasConvexNGon_of_restrictFinset hG)
  have hHas4CapVm : HasNCap (cfg.restrictFinset Vm) 4 := by
    by_contra hNo4
    exact hNotAv ⟨hNo4, hNoCupVm, hNoGonVm⟩
  rcases hHas4CapVm with ⟨A, hACap, hALen⟩
  let A' := A.map (Vm.orderEmbOfFin rfl)
  have hA'Cap : IsCapChain cfg A' := (isCapChain_map_restrictFinset hACap).1
  have hA'Len : A'.length = 4 := by simp [A', hALen]
  have hA'Mem : ∀ v ∈ A', v ∈ Vm := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨r, _, rfl⟩
    exact Finset.orderEmbOfFin_mem Vm rfl r
  rcases hEqA' : A' with _ | ⟨v₁, _ | ⟨v₂, _ | ⟨v₃, _ | ⟨v₄, _ | _⟩⟩⟩⟩ <;>
    (try (rw [hEqA'] at hA'Len; simp at hA'Len))
  rw [hEqA'] at hA'Cap hA'Mem
  cases hA'Cap with
  | cons _ _ _ _ hCap123 hTail =>
    cases hTail with
    | cons _ _ _ _ hCap234 _ =>
      have hPre : ∀ x ∈ Vm, ∃ u ∈ antitoneProfiles 2 (n - 2), prof x = genBlockProfileMap T u := by
        intro x hx
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hx).2 with ⟨u, hu, hEq⟩
        exact ⟨u, hu, hEq.symm⟩
      obtain ⟨u₁, hu₁, hP1⟩ := hPre v₁ (hA'Mem v₁ (by simp))
      obtain ⟨u₂, hu₂, hP2⟩ := hPre v₂ (hA'Mem v₂ (by simp))
      obtain ⟨u₃, hu₃, hP3⟩ := hPre v₃ (hA'Mem v₃ (by simp))
      obtain ⟨u₄, hu₄, hP4⟩ := hPre v₄ (hA'Mem v₄ (by simp))
      have ⟨hBds, hCapGrow, _⟩ := aLab_bLab_props (by omega : 6 ≤ n) hAvoid
      obtain ⟨_, hStep⟩ := residualProfile_mem_and_step cfg (by omega : 6 ≤ n) hAvoid
      let compIdx (x y : Fin N) (hb : bLab cfg x y - 1 < n - 2) : ℕ :=
        if aLab cfg n x y ≤ T.val ⟨bLab cfg x y - 1, hb⟩ 1 then 1 else 2
      have hCompBounds : ∀ {x y : Fin N} {ux uy : Fin (n - 2) → Fin 3}
          (hxy : x < y) (hb : bLab cfg x y - 1 < n - 2),
          prof x = genBlockProfileMap T ux →
          prof y = genBlockProfileMap T uy →
          1 ≤ compIdx x y hb ∧ compIdx x y hb ≤ 2 ∧
          (ux ⟨bLab cfg x y - 1, hb⟩).1 + 1 ≤ compIdx x y hb ∧
          compIdx x y hb ≤ (uy ⟨bLab cfg x y - 1, hb⟩).1 ∧
          (if compIdx x y hb = 1 then T.val ⟨bLab cfg x y - 1, hb⟩ 0
           else T.val ⟨bLab cfg x y - 1, hb⟩ 1) < aLab cfg n x y ∧
          aLab cfg n x y ≤
            (if compIdx x y hb = 1 then T.val ⟨bLab cfg x y - 1, hb⟩ 1
             else T.val ⟨bLab cfg x y - 1, hb⟩ 2) := by
        intro x y ux uy hxy hb hPx hPy
        obtain ⟨hLt, hLe⟩ := hStep hxy
        change (prof x ⟨bLab cfg x y - 1, hb⟩).1 < aLab cfg n x y at hLt
        change aLab cfg n x y ≤ (prof y ⟨bLab cfg x y - 1, hb⟩).1 at hLe
        rw [hPx] at hLt; rw [hPy] at hLe
        change T.val ⟨bLab cfg x y - 1, hb⟩ (ux ⟨bLab cfg x y - 1, hb⟩) < aLab cfg n x y at hLt
        change aLab cfg n x y ≤ T.val ⟨bLab cfg x y - 1, hb⟩ (uy ⟨bLab cfg x y - 1, hb⟩) at hLe
        have hs := T.strict_row ⟨bLab cfg x y - 1, hb⟩
        have hux_cases := fin3_cases (ux ⟨bLab cfg x y - 1, hb⟩)
        have huy_cases := fin3_cases (uy ⟨bLab cfg x y - 1, hb⟩)
        by_cases hLe1 : aLab cfg n x y ≤ T.val ⟨bLab cfg x y - 1, hb⟩ 1
        · have hCI : compIdx x y hb = 1 := ite_eq_left hLe1
          rw [hCI]
          simp only [↓reduceIte]
          refine ⟨le_rfl, by omega, ?_, ?_, ?_, hLe1⟩
          · rcases hux_cases with hx | hx | hx <;> rw [hx] at hLt ⊢ <;> simp <;> omega
          · rcases huy_cases with hy | hy | hy <;> rw [hy] at hLe ⊢ <;> simp at hLt hLe ⊢
            all_goals (rcases hux_cases with hx | hx | hx <;> rw [hx] at hLt <;> omega)
          · rcases hux_cases with hx | hx | hx <;> rw [hx] at hLt <;> omega
        · have hCI : compIdx x y hb = 2 := ite_eq_right hLe1
          rw [hCI]
          simp only [(by decide : (2 : ℕ) ≠ 1), ↓reduceIte]
          refine ⟨by omega, le_rfl, ?_, ?_, by omega, ?_⟩
          · rcases hux_cases with hx | hx | hx <;> rw [hx] at hLt ⊢ <;> simp at hLt hLe ⊢
            all_goals (rcases huy_cases with hy | hy | hy <;> rw [hy] at hLe <;> omega)
          · rcases huy_cases with hy | hy | hy <;> rw [hy] at hLe ⊢ <;> simp <;> omega
          · rcases huy_cases with hy | hy | hy <;> rw [hy] at hLe <;> omega
      have hCompStrict : ∀ {x y z : Fin N} {ux uy uz : Fin (n - 2) → Fin 3}
          (hCap : CapTriple cfg x y z)
          (hb₁ : bLab cfg x y - 1 < n - 2) (hb₂ : bLab cfg y z - 1 < n - 2),
          uy ∈ antitoneProfiles 2 (n - 2) →
          prof x = genBlockProfileMap T ux →
          prof y = genBlockProfileMap T uy →
          prof z = genBlockProfileMap T uz →
          compIdx x y hb₁ < compIdx y z hb₂ := by
        intro x y z ux uy uz hCap hb₁ hb₂ huyMem hPx hPy hPz
        have huyAnti := (Finset.mem_filter.mp huyMem).2
        obtain ⟨h1_lo, h1_hi, _, hi1_uy, hF1_lt, _⟩ := hCompBounds hCap.1 hb₁ hPx hPy
        obtain ⟨h2_lo, h2_hi, huy_i2, _, _, hF2_le⟩ := hCompBounds hCap.2.1 hb₂ hPy hPz
        have haLt : aLab cfg n x y < aLab cfg n y z := hCapGrow hCap
        by_contra hNotLt
        have hi2_le_i1 : compIdx y z hb₂ ≤ compIdx x y hb₁ := le_of_not_gt hNotLt
        have huyStrict : (uy ⟨bLab cfg y z - 1, hb₂⟩).1 < (uy ⟨bLab cfg x y - 1, hb₁⟩).1 := by
          omega
        have hρ1_lt_2 : (⟨bLab cfg x y - 1, hb₁⟩ : Fin (n - 2)) < ⟨bLab cfg y z - 1, hb₂⟩ := by
          by_contra hGe
          have hρ2_le_1 : (⟨bLab cfg y z - 1, hb₂⟩ : Fin (n - 2)) ≤ ⟨bLab cfg x y - 1, hb₁⟩ :=
            le_of_not_gt hGe
          have := huyAnti ⟨bLab cfg y z - 1, hb₂⟩ ⟨bLab cfg x y - 1, hb₁⟩ hρ2_le_1
          change (uy ⟨bLab cfg x y - 1, hb₁⟩).1 ≤ (uy ⟨bLab cfg y z - 1, hb₂⟩).1 at this
          omega
        have hCS := T.cross_step ⟨bLab cfg x y - 1, hb₁⟩ ⟨bLab cfg y z - 1, hb₂⟩ hρ1_lt_2
        have hs₂ := T.strict_row ⟨bLab cfg y z - 1, hb₂⟩
        by_cases hc1 : compIdx x y hb₁ = 1 <;> by_cases hc2 : compIdx y z hb₂ = 1
        · simp only [hc1, hc2, ↓reduceIte] at hF1_lt hF2_le; omega
        · have hc2' : compIdx y z hb₂ = 2 := by omega
          omega
        · have hc1' : compIdx x y hb₁ = 2 := by omega
          simp only [hc1', hc2, (by decide : (2 : ℕ) ≠ 1), ↓reduceIte] at hF1_lt hF2_le
          omega
        · have hc1' : compIdx x y hb₁ = 2 := by omega
          have hc2' : compIdx y z hb₂ = 2 := by omega
          simp only [hc1', hc2', (by decide : (2 : ℕ) ≠ 1), ↓reduceIte] at hF1_lt hF2_le
          omega
      have hb12 : bLab cfg v₁ v₂ - 1 < n - 2 := by have := hBds hCap123.1; omega
      have hb23 : bLab cfg v₂ v₃ - 1 < n - 2 := by have := hBds hCap123.2.1; omega
      have hb34 : bLab cfg v₃ v₄ - 1 < n - 2 := by have := hBds hCap234.2.1; omega
      have h12_lt_23 := hCompStrict hCap123 hb12 hb23 hu₂ hP1 hP2 hP3
      have h23_lt_34 := hCompStrict hCap234 hb23 hb34 hu₃ hP2 hP3 hP4
      have hB1 := (hCompBounds hCap123.1 hb12 hP1 hP2).1
      have hB3 := (hCompBounds hCap234.2.1 hb34 hP3 hP4).2.1
      omega

/-- Every valid block image `genBlockImage T` misses at least `n - 2` profiles from the occupied
residual profile image (`n ≥ 7`). -/
theorem missing_in_genBlock_ge {N n : ℕ} (hn : 7 ≤ n) {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsResidualJunction n cfg) (T : ValidBlockThresholdMap n) :
    n - 2 ≤ ((allowedResidualProfiles n \
      Finset.univ.image (residualProfile cfg (by omega) hAvoid)) ∩ genBlockImage T).card := by
  let prof := residualProfile cfg (by omega) hAvoid
  let occ := Finset.univ.image prof
  let Im := genBlockImage T
  have hImSub : Im ⊆ allowedResidualProfiles n := genBlockImage_subset_allowed hn T
  have hImCard : Im.card = n.choose 2 := card_genBlockImage hn T
  have hOccInIm : (Im ∩ occ).card ≤ (n - 1).choose 2 + 1 := by
    let Vm := Finset.univ.filter (fun v : Fin N => prof v ∈ Im)
    have hSub : Im ∩ occ ⊆ Vm.image prof := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwIm, hwOcc⟩
      rcases Finset.mem_image.mp hwOcc with ⟨v, _, rfl⟩
      exact Finset.mem_image_of_mem prof (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwIm⟩)
    calc (Im ∩ occ).card ≤ (Vm.image prof).card := Finset.card_le_card hSub
      _ ≤ Vm.card := Finset.card_image_le
      _ ≤ (n - 1).choose 2 + 1 := occupied_in_genBlock_le_4cap hn hAvoid T
  have hSdiffEq : Im \ occ = (allowedResidualProfiles n \ occ) ∩ Im := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨hImSub h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
  have hSplit : Im.card = (Im ∩ occ).card + (Im \ occ).card := by
    rw [Finset.card_inter_add_card_sdiff]
  have hPas2 : (n - 1).choose 2 + 1 + (n - 2) = n.choose 2 := by
    have hStep : n.choose 2 = (n - 1).choose 1 + (n - 1).choose 2 := by
      rw [show n = (n - 1).succ by omega]
      exact Nat.choose_succ_succ (n - 1) 1
    rw [Nat.choose_one_right] at hStep
    omega
  rw [← hSdiffEq]
  omega

/-- Threshold value `fThresh n m ρ c` (`0 ≤ m < (n - 4) / 3`, `0 ≤ ρ < n - 2`, `0 ≤ c < 3`):
- Block `m = 0`: `(0, 2, 3)` on the top row `ρ = n - 3`, and `(1, 2, 3)` on rows `0 .. n - 4`.
- Block `m ≥ 1`: `(3m + 1, 3m + 2, 3m + 3)` on all rows `0 .. n - 3`. -/
def fThresh (n m ρ c : ℕ) : ℕ :=
  if m = 0 then
    if ρ = n - 3 then (if c = 0 then 0 else c + 1)
    else c + 1
  else 3 * m + 1 + c

lemma recover_fThresh_block (n m ρ : ℕ) {c : ℕ} (hc : c < 3) :
    (fThresh n m ρ c - 1) / 3 = m := by
  unfold fThresh
  split_ifs <;> omega

private lemma fThresh_strict_row {n m ρ : ℕ} (h3 : 3 ≤ n - 4) (hgm : 3 * m + 3 ≤ n - 4) :
    fThresh n m ρ 0 < fThresh n m ρ 1 ∧
    fThresh n m ρ 1 < fThresh n m ρ 2 ∧
    fThresh n m ρ 2 ≤ n - 4 := by
  unfold fThresh
  simp only [(by decide : (1 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 0), ↓reduceIte]
  split_ifs <;> omega

private lemma fThresh_top_ne_one (n m : ℕ) {c : ℕ} (_hc : c < 3) :
    fThresh n m (n - 3) c ≠ 1 := by
  unfold fThresh; simp only [↓reduceIte]; split_ifs <;> omega

private lemma fThresh_antitone_row {n m₁ m₂ ρ₁ ρ₂ c : ℕ}
    (hm : m₂ ≤ m₁) (hρ : ρ₁ ≤ ρ₂) (hρ2 : ρ₂ ≤ n - 3) (_hc : c < 3) :
    fThresh n m₂ ρ₂ c ≤ fThresh n m₁ ρ₁ c := by
  unfold fThresh; split_ifs <;> omega

private lemma fThresh_cross_step {n m₁ m₂ ρ₁ ρ₂ : ℕ}
    (hm : m₂ ≤ m₁) (hρ1 : ρ₁ ≠ n - 3) :
    fThresh n m₂ ρ₂ 1 ≤ fThresh n m₁ ρ₁ 0 + 1 ∧
    fThresh n m₂ ρ₂ 2 ≤ fThresh n m₁ ρ₁ 1 + 1 := by
  unfold fThresh
  simp only [hρ1, (by decide : (1 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 0), ↓reduceIte]
  split_ifs <;> omega

/-- Valid horizontal `4`-cap block threshold map associated with any `2`D antitone block-index
profile `g ∈ antitoneProfiles ((n - 7) / 3) (n - 2)` (`n ≥ 7`). -/
def profile2dThresholdMap (n : ℕ) (hn : 7 ≤ n)
    (g : Fin (n - 2) → Fin ((n - 7) / 3 + 1))
    (hg : g ∈ antitoneProfiles ((n - 7) / 3) (n - 2)) :
    ValidBlockThresholdMap n where
  val := fun r c => fThresh n (g r).1 r.1 c.1
  strict_row := by
    intro r
    have h3 : 3 ≤ n - 4 := Nat.le_sub_of_add_le hn
    have hle : (g r).1 ≤ (n - 7) / 3 := Nat.lt_succ_iff.mp (g r).2
    have hmul : 3 * (g r).1 ≤ 3 * ((n - 7) / 3) := Nat.mul_le_mul_left 3 hle
    have hdiv : 3 * ((n - 7) / 3) ≤ n - 7 := Nat.mul_div_le (n - 7) 3
    have hsub : (n - 7) + 3 = n - 4 := by
      have h7 : n - 7 + 7 = n := Nat.sub_add_cancel hn
      exact Nat.eq_sub_of_add_eq (by calc (n - 7 + 3) + 4 = n - 7 + 7 := by rfl
        _ = n := h7)
    exact fThresh_strict_row h3 (by rw [← hsub]; exact Nat.add_le_add_right (le_trans hmul hdiv) 3)
  top_ne_one := by
    intro r c hr
    rw [hr]
    exact fThresh_top_ne_one n (g r).1 c.2
  antitone_row := by
    intro r₁ r₂ c hr
    have hgAnti : (g r₂).1 ≤ (g r₁).1 := (Finset.mem_filter.mp hg).2 r₁ r₂ hr
    have hρ2 : r₂.1 ≤ n - 3 := by
      apply Nat.le_sub_of_add_le
      have hEq : n - 2 + 2 = n := Nat.sub_add_cancel (le_trans (by decide : 2 ≤ 7) hn)
      calc r₂.1 + 3 = (r₂.1 + 1) + 2 := rfl
        _ ≤ (n - 2) + 2 := Nat.add_le_add_right r₂.2 2
        _ = n := hEq
    exact fThresh_antitone_row hgAnti hr hρ2 c.2
  cross_step := by
    intro r₁ r₂ hr
    have hgAnti : (g r₂).1 ≤ (g r₁).1 := (Finset.mem_filter.mp hg).2 r₁ r₂ (le_of_lt hr)
    have hr12 : r₁.1 + 1 ≤ r₂.1 := hr
    have hr2 : r₂.1 + 1 ≤ n - 2 := r₂.2
    have hLtTop : r₁.1 < n - 3 := by
      apply Nat.lt_sub_of_add_lt
      have hEq : n - 2 + 2 = n := Nat.sub_add_cancel (le_trans (by decide : 2 ≤ 7) hn)
      calc r₁.1 + 3 = (r₁.1 + 1) + 2 := by rfl
        _ ≤ r₂.1 + 2 := Nat.add_le_add_right hr12 2
        _ = (r₂.1 + 1) + 1 := by rfl
        _ ≤ (n - 2) + 1 := Nat.add_le_add_right hr2 1
        _ < (n - 2) + 2 := Nat.lt_succ_self _
        _ = n := hEq
    exact fThresh_cross_step hgAnti (ne_of_lt hLtTop)

lemma profile2d_genBlockImage_disjoint {n : ℕ} (hn : 7 ≤ n)
    {g₁ g₂ : Fin (n - 2) → Fin ((n - 7) / 3 + 1)}
    (hg₁ : g₁ ∈ antitoneProfiles ((n - 7) / 3) (n - 2))
    (hg₂ : g₂ ∈ antitoneProfiles ((n - 7) / 3) (n - 2))
    (hNe : g₁ ≠ g₂) :
    Disjoint
      (genBlockImage (profile2dThresholdMap n hn g₁ hg₁))
      (genBlockImage (profile2dThresholdMap n hn g₂ hg₂)) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  rcases Finset.mem_image.mp hw₁ with ⟨u₁, _, hEq₁⟩
  rcases Finset.mem_image.mp hw₂ with ⟨u₂, _, hEq₂⟩
  apply hNe
  funext r
  apply Fin.ext
  have hAt : fThresh n (g₁ r).1 r.1 (u₁ r).1 = fThresh n (g₂ r).1 r.1 (u₂ r).1 := by
    have hw : (genBlockProfileMap (profile2dThresholdMap n hn g₁ hg₁) u₁ r).1 =
              (genBlockProfileMap (profile2dThresholdMap n hn g₂ hg₂) u₂ r).1 := by
      rw [hEq₁, hEq₂]
    exact hw
  have hRec1 := recover_fThresh_block n (g₁ r).1 r.1 (u₁ r).2
  have hRec2 := recover_fThresh_block n (g₂ r).1 r.1 (u₂ r).2
  rw [hAt] at hRec1
  exact hRec1.symm.trans hRec2

/-- **2D Antitone Block-Compressed Residual Upper Bound (`n ≥ 7`)**:
`D_n ≤ C(2n - 6, n - 4) - C(2n - 8, n - 5) - C((n - 7) / 3 + (n - 2), n - 2) * (n - 2)`. -/
theorem residual_2d_block_compressed_upper_bound {N n : ℕ} (hn : 7 ≤ n)
    {cfg : OrderedPlanarConfig N} (hAvoid : AvoidsResidualJunction n cfg) :
    N ≤ (2 * n - 6).choose (n - 4) - (2 * n - 8).choose (n - 5) -
      ((n - 7) / 3 + (n - 2)).choose (n - 2) * (n - 2) := by
  let prof := residualProfile cfg (by omega) hAvoid
  have hProfMem := (residualProfile_mem_and_step cfg (by omega) hAvoid).1
  have hProfInj := residualProfile_injective cfg (by omega) hAvoid
  let U := allowedResidualProfiles n
  let occ : Finset (Fin (n - 2) → Fin (n - 4 + 1)) := Finset.univ.image prof
  have hOccCard : occ.card = N := by
    rw [Finset.card_image_of_injective _ hProfInj, Finset.card_univ, Fintype.card_fin]
  have hOccSub : occ ⊆ U := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨v, _, rfl⟩; exact hProfMem v
  let G := antitoneProfiles ((n - 7) / 3) (n - 2)
  let ImOf : (g : {g // g ∈ G}) → Finset (Fin (n - 2) → Fin (n - 4 + 1)) :=
    fun g => genBlockImage (profile2dThresholdMap n hn g.1 g.2)
  have hDisj : ∀ (g₁ : {g // g ∈ G}), g₁ ∈ (Finset.univ : Finset {g // g ∈ G}) →
      ∀ (g₂ : {g // g ∈ G}), g₂ ∈ (Finset.univ : Finset {g // g ∈ G}) →
      g₁ ≠ g₂ → Disjoint ((U \ occ) ∩ ImOf g₁) ((U \ occ) ∩ ImOf g₂) := by
    intro g₁ _ g₂ _ hNe
    have hNeVal : g₁.1 ≠ g₂.1 := fun h => hNe (Subtype.ext h)
    exact Disjoint.mono inf_le_right inf_le_right
      (profile2d_genBlockImage_disjoint hn g₁.2 g₂.2 hNeVal)
  let MissUnion := (Finset.univ : Finset {g // g ∈ G}).biUnion (fun g => (U \ occ) ∩ ImOf g)
  have hMissSub : MissUnion ⊆ U \ occ := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨g, _, hwg⟩
    exact (Finset.mem_inter.mp hwg).1
  have hGCard : Fintype.card {g // g ∈ G} = ((n - 7) / 3 + (n - 2)).choose (n - 2) := by
    rw [Fintype.card_coe, card_antitoneProfiles ((n - 7) / 3) (n - 2)]
  have hMissGe : ((n - 7) / 3 + (n - 2)).choose (n - 2) * (n - 2) ≤ (U \ occ).card := by
    calc ((n - 7) / 3 + (n - 2)).choose (n - 2) * (n - 2)
        = ∑ _g : {g // g ∈ G}, (n - 2) := by
            rw [Finset.sum_const, Finset.card_univ, hGCard, smul_eq_mul]
      _ ≤ ∑ g : {g // g ∈ G}, ((U \ occ) ∩ ImOf g).card :=
            Finset.sum_le_sum (fun g _ => missing_in_genBlock_ge hn hAvoid _)
      _ = MissUnion.card := (Finset.card_biUnion hDisj).symm
      _ ≤ (U \ occ).card := Finset.card_le_card hMissSub
  have hSplit : U.card = occ.card + (U \ occ).card := by
    have hInter : U ∩ occ = occ := Finset.inter_eq_right.mpr hOccSub
    have h1 := Finset.card_inter_add_card_sdiff U occ
    rw [hInter] at h1
    exact h1.symm
  have hUCard : U.card = (2 * n - 6).choose (n - 4) - (2 * n - 8).choose (n - 5) :=
    card_allowedResidualProfiles n (by omega)
  omega

/-- **2D Antitone Block-Compressed General Erdős–Szekeres Upper Bound (`n ≥ 7`)**:
`ES(n) ≤ C(2n - 5, n - 2) - C(2n - 8, n - 3) + 2 - C((n - 7) / 3 + (n - 2), n - 2) * (n - 2)`,
subtracting the superpolynomial block-saving term `C(⌊(n - 7) / 3⌋ + n - 2, n - 2) (n - 2)` from
the explicit closed-form binomial upper bound of Nassajian Mojarrad & Vlachos
(*Discrete Comput. Geom.* 56 (2016), 165–180, Theorem 1.1) for every `n ≥ 7`. By literature
comparison, this formula improves all previously published concrete upper bounds across the finite
explicit range `9 ≤ n ≤ 105` (at `n = 7, 8`, Schroeder 2026 gives smaller computer-assisted bounds;
at `n = 9`, this `2`D formula gives `1501` whereas the dedicated `142`-block certificate
`erdos_szekeres_9_le_1443` achieves `1443`; for large `n`, asymptotic `2^(n + o(n))` bounds
dominate). -/
theorem erdos_szekeres_2d_block_compressed_upper_bound {n : ℕ} (hn : 7 ≤ n) :
    ErdosSzekeresForcing n
      ((2 * n - 5).choose (n - 2) - (2 * n - 8).choose (n - 3) + 2 -
        ((n - 7) / 3 + (n - 2)).choose (n - 2) * (n - 2)) := by
  let Sav := ((n - 7) / 3 + (n - 2)).choose (n - 2) * (n - 2)
  let U := allowedResidualProfiles n
  let G := antitoneProfiles ((n - 7) / 3) (n - 2)
  let ImOf : (g : {g // g ∈ G}) → Finset (Fin (n - 2) → Fin (n - 4 + 1)) :=
    fun g => genBlockImage (profile2dThresholdMap n hn g.1 g.2)
  have hSavingsLe : Sav ≤ (2 * n - 6).choose (n - 4) - (2 * n - 8).choose (n - 5) := by
    have h1 : n - 2 ≤ n.choose 2 := by
      have hStep : n.choose 2 = (n - 1).choose 1 + (n - 1).choose 2 := by
        rw [show n = (n - 1).succ by omega]
        exact Nat.choose_succ_succ (n - 1) 1
      rw [Nat.choose_one_right] at hStep
      omega
    have hDisj : ∀ (g₁ : {g // g ∈ G}), g₁ ∈ (Finset.univ : Finset {g // g ∈ G}) →
        ∀ (g₂ : {g // g ∈ G}), g₂ ∈ (Finset.univ : Finset {g // g ∈ G}) →
        g₁ ≠ g₂ → Disjoint (ImOf g₁) (ImOf g₂) := by
      intro g₁ _ g₂ _ hNe
      exact profile2d_genBlockImage_disjoint hn g₁.2 g₂.2 (fun h => hNe (Subtype.ext h))
    have hSub : (Finset.univ : Finset {g // g ∈ G}).biUnion ImOf ⊆ U := by
      intro w hw
      rcases Finset.mem_biUnion.mp hw with ⟨g, _, hwg⟩
      exact genBlockImage_subset_allowed hn _ hwg
    have hGCard : Fintype.card {g // g ∈ G} = ((n - 7) / 3 + (n - 2)).choose (n - 2) := by
      rw [Fintype.card_coe, card_antitoneProfiles ((n - 7) / 3) (n - 2)]
    calc Sav
        ≤ ((n - 7) / 3 + (n - 2)).choose (n - 2) * n.choose 2 := Nat.mul_le_mul_left _ h1
      _ = ∑ _g : {g // g ∈ G}, n.choose 2 := by
            rw [Finset.sum_const, Finset.card_univ, hGCard, smul_eq_mul]
      _ = ∑ g : {g // g ∈ G}, (ImOf g).card :=
            Finset.sum_congr rfl (fun g _ => (card_genBlockImage hn _).symm)
      _ = ((Finset.univ : Finset {g // g ∈ G}).biUnion ImOf).card :=
            (Finset.card_biUnion hDisj).symm
      _ ≤ U.card := Finset.card_le_card hSub
      _ = (2 * n - 6).choose (n - 4) - (2 * n - 8).choose (n - 5) :=
            card_allowedResidualProfiles n (by omega)
  let D_bound := (2 * n - 6).choose (n - 4) - (2 * n - 8).choose (n - 5) - Sav
  have hC : ∀ cfg : OrderedPlanarConfig ((2 * n - 6).choose (n - 3) + 1),
      ¬ AvoidsCapCupGon n (n - 1) (n - 1) cfg := by
    intro cfg hAv; have := balanced_cap_cup_le_choose (by omega) hAv; omega
  have hD : ∀ cfg : OrderedPlanarConfig (D_bound + 1),
      ¬ AvoidsResidualJunction n cfg := by
    intro cfg hAv
    have := residual_2d_block_compressed_upper_bound hn hAv
    dsimp [D_bound, Sav] at *
    omega
  have hMain := erdos_szekeres_le_balanced_add_residual_add_two (by omega : 6 ≤ n) hC hD
  have hId := binomial_nmv_identity n (by omega)
  have hEq : (2 * n - 6).choose (n - 3) + D_bound + 2 =
      (2 * n - 5).choose (n - 2) - (2 * n - 8).choose (n - 3) + 2 - Sav := by
    dsimp [D_bound]
    omega
  rwa [hEq] at hMain

/-- **Explicit 10-Gon Upper Bound (`ES(10) ≤ 5573`)**:
Every general-position set of `5573` points in `ℝ²` contains a convex `10`-gon, strictly improving
the best known explicit bound `5645` (Nassajian Mojarrad & Vlachos 2016) by `72` points. -/
theorem erdos_szekeres_10_le_5573 : ErdosSzekeresForcing 10 5573 := by
  have h := erdos_szekeres_2d_block_compressed_upper_bound (n := 10) (by decide)
  have hVal : (2 * 10 - 5).choose (10 - 2) - (2 * 10 - 8).choose (10 - 3) + 2 -
      ((10 - 7) / 3 + (10 - 2)).choose (10 - 2) * (10 - 2) = 5573 := by decide
  rwa [hVal] at h

/-- **Explicit 11-Gon Upper Bound (`ES(11) ≤ 21219`)**:
Every general-position set of `21219` points in `ℝ²` contains a convex `11`-gon, strictly improving
the best known explicit bound `21309` (Nassajian Mojarrad & Vlachos 2016) by `90` points. -/
theorem erdos_szekeres_11_le_21219 : ErdosSzekeresForcing 11 21219 := by
  have h := erdos_szekeres_2d_block_compressed_upper_bound (n := 11) (by decide)
  have hVal : (2 * 11 - 5).choose (11 - 2) - (2 * 11 - 8).choose (11 - 3) + 2 -
      ((11 - 7) / 3 + (11 - 2)).choose (11 - 2) * (11 - 2) = 21219 := by decide
  rwa [hVal] at h

/-- **Explicit 12-Gon Upper Bound (`ES(12) ≤ 80830`)**:
Every general-position set of `80830` points in `ℝ²` contains a convex `12`-gon, strictly improving
the best known explicit bound `80940` (Nassajian Mojarrad & Vlachos 2016) by `110` points. -/
theorem erdos_szekeres_12_le_80830 : ErdosSzekeresForcing 12 80830 := by
  have h := erdos_szekeres_2d_block_compressed_upper_bound (n := 12) (by decide)
  have hVal : (2 * 12 - 5).choose (12 - 2) - (2 * 12 - 8).choose (12 - 3) + 2 -
      ((12 - 7) / 3 + (12 - 2)).choose (12 - 2) * (12 - 2) = 80830 := by decide
  rwa [hVal] at h

/-- **Explicit 13-Gon Upper Bound (`ES(13) ≤ 308102`)**:
Every general-position set of `308102` points in `ℝ²` contains a convex `13`-gon, strictly
improving the best known explicit bound `308960` (Nassajian Mojarrad & Vlachos 2016) by `858`
points. -/
theorem erdos_szekeres_13_le_308102 : ErdosSzekeresForcing 13 308102 := by
  have h := erdos_szekeres_2d_block_compressed_upper_bound (n := 13) (by decide)
  have hVal : (2 * 13 - 5).choose (13 - 2) - (2 * 13 - 8).choose (13 - 3) + 2 -
      ((13 - 7) / 3 + (13 - 2)).choose (13 - 2) * (13 - 2) = 308102 := by decide
  rwa [hVal] at h

end GeneralAnd2D4CapBlockCompression

end TruthMines.Results.PlanarHappyEndingProblem
