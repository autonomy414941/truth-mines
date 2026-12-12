import TruthMines.PlanarHappyEndingProblem.Unrestricted4CapTheorem

/-!
# Two-Sided Residual Profiles and Pairwise-Disjoint 4-Cap Block Compression

This module proves two unconditional general-`n` upper bounds for the planar Happy Ending problem
in pure Lean 4 kernel (`0 sorry`, `0 axiom`, `0 native_decide`):

1. **Two-Sided Residual Down-Set Bound and the Nassajian Mojarrad–Vlachos Formula (`n ≥ 6`)**:
   - Encodes any residual configuration `AvoidsResidualJunction n cfg` injectively into antitone
     row-width profiles `Fin (n - 2) → Fin (n - 4 + 1)` whose top row `(n - 3)` avoids width `1`,
     proving `D_n ≤ C(2n - 6, n - 4) - C(2n - 8, n - 5)` (`residual_two_sided_upper_bound`) and
     `ES(n) ≤ C(2n - 5, n - 2) - C(2n - 8, n - 3) + 2`
     (`erdos_szekeres_mojarrad_vlachos_upper_bound`, Nassajian Mojarrad & Vlachos 2016 Theorem 1.1).
2. **Closed-Form Pairwise-Disjoint Horizontal 4-Cap Block Compression (`n ≥ 7`)**:
   - Constructs `⌊(n - 4) / 3⌋` pairwise-disjoint `[2] × [n - 2]` horizontal block embeddings
     inside the allowed residual universe `allowedResidualProfiles n` and combines compressed
     cap-rank monotonicity with Baek's unrestricted `4`-cap theorem (`unrestricted_4cap_upper_bound`)
     to force at least `n - 2` missing states in each block:
     `D_n ≤ C(2n - 6, n - 4) - C(2n - 8, n - 5) - ((n - 4) / 3) * (n - 2)`
     (`residual_block_compressed_upper_bound`), and
     `ES(n) ≤ C(2n - 5, n - 2) - C(2n - 8, n - 3) + 2 - ((n - 4) / 3) * (n - 2)`
     (`erdos_szekeres_block_compressed_upper_bound`), strictly improving the explicit closed-form
     binomial upper bound of Nassajian Mojarrad & Vlachos (2016) and Schroeder (2026, Prop. 7.4)
     by `⌊(n - 4) / 3⌋ (n - 2) ≥ 5` points for every `n ≥ 7` (giving pure-kernel `ES(7) ≤ 108`
     and `ES(8) ≤ 402`).
-/

namespace TruthMines.PlanarHappyEndingProblem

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

/-- **Schroeder Proposition 7.4 (Two-Sided Residual Upper Bound)** (`n ≥ 6`):
`D_n ≤ C(2n - 6, n - 4) - C(2n - 8, n - 5)`. -/
theorem residual_two_sided_upper_bound {N n : ℕ} (hn : 6 ≤ n) {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsResidualJunction n cfg) :
    N ≤ (2 * n - 6).choose (n - 4) - (2 * n - 8).choose (n - 5) := by
  have ⟨hMem, _⟩ := residualProfile_mem_and_step cfg hn hAvoid
  have hInj := residualProfile_injective cfg hn hAvoid
  calc N = (Finset.univ : Finset (Fin N)).card := (Fintype.card_fin N).symm
    _ ≤ (allowedResidualProfiles n).card :=
        Finset.card_le_card_of_injOn (residualProfile cfg hn hAvoid)
          (fun v _ => hMem v) (fun _ _ _ _ h => hInj h)
    _ = (2 * n - 6).choose (n - 4) - (2 * n - 8).choose (n - 5) :=
        card_allowedResidualProfiles n hn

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

/-- **Nassajian Mojarrad & Vlachos (2016, Theorem 1.1) Explicit General Upper Bound** (`n ≥ 6`):
`ES(n) ≤ C(2n - 5, n - 2) - C(2n - 8, n - 3) + 2`, strictly improving Tóth–Valtr's
`C(2n - 5, n - 2) + 1` for every `n ≥ 6`. -/
theorem erdos_szekeres_mojarrad_vlachos_upper_bound {n : ℕ} (hn : 6 ≤ n) :
    ErdosSzekeresForcing n ((2 * n - 5).choose (n - 2) - (2 * n - 8).choose (n - 3) + 2) := by
  have hC : ∀ cfg : OrderedPlanarConfig ((2 * n - 6).choose (n - 3) + 1),
      ¬ AvoidsCapCupGon n (n - 1) (n - 1) cfg := by
    intro cfg hAv; have := balanced_cap_cup_le_choose (by omega) hAv; omega
  have hD : ∀ cfg : OrderedPlanarConfig
      (((2 * n - 6).choose (n - 4) - (2 * n - 8).choose (n - 5)) + 1),
      ¬ AvoidsResidualJunction n cfg := by
    intro cfg hAv; have := residual_two_sided_upper_bound hn hAv; omega
  have hMain := erdos_szekeres_le_balanced_add_residual_add_two hn hC hD
  rwa [binomial_nmv_identity n hn] at hMain

end TwoSidedResidualEncoding

/-! ## Section C: Pairwise-Disjoint Horizontal 4-Cap Block Compression (`n ≥ 7`) -/

section Disjoint4CapBlockCompression

/-- Threshold value `fThresh n m ρ c` (`0 ≤ m < (n - 4) / 3`, `0 ≤ ρ < n - 2`, `0 ≤ c < 3`):
- Block `m = 0`: `(0, 2, 3)` on the top row `ρ = n - 3`, and `(1, 2, 3)` on rows `0 .. n - 4`.
- Block `m ≥ 1`: `(3m + 1, 3m + 2, 3m + 3)` on all rows `0 .. n - 3`. -/
def fThresh (n m ρ c : ℕ) : ℕ :=
  if m = 0 then
    if ρ = n - 3 then (if c = 0 then 0 else c + 1)
    else c + 1
  else 3 * m + 1 + c

lemma fThresh_le_width {n : ℕ} (_hn : 7 ≤ n) {m : ℕ} (hm : m < (n - 4) / 3)
    (ρ : ℕ) {c : ℕ} (hc : c < 3) :
    fThresh n m ρ c ≤ n - 4 := by
  unfold fThresh
  split_ifs <;> omega

lemma fThresh_mono_c (n m ρ : ℕ) {c₁ c₂ : ℕ} (h : c₁ ≤ c₂) :
    fThresh n m ρ c₁ ≤ fThresh n m ρ c₂ := by
  unfold fThresh
  by_cases hm : m = 0 <;> by_cases hρ : ρ = n - 3 <;>
    by_cases hc1 : c₁ = 0 <;> by_cases hc2 : c₂ = 0 <;>
    simp only [hm, hρ, hc1, hc2, ↓reduceIte] <;> omega

lemma fThresh_cross_row_step (n m ρ₁ ρ₂ c₁ c₂ : ℕ)
    (hρ1 : ρ₁ ≠ n - 3) (hc : c₂ ≤ c₁ + 1) :
    fThresh n m ρ₂ c₂ ≤ fThresh n m ρ₁ c₁ + 1 := by
  unfold fThresh
  by_cases hm : m = 0 <;> by_cases hρ2 : ρ₂ = n - 3 <;>
    by_cases hc1 : c₁ = 0 <;> by_cases hc2 : c₂ = 0 <;>
    simp only [hm, hρ1, hρ2, hc1, hc2, ↓reduceIte] <;> omega

/-- Block-compression map sending `[2] × [n - 2]` profiles into `[n - 4] × [n - 2]` profiles. -/
def blockProfileMap (n : ℕ) (hn : 7 ≤ n) (m : Fin ((n - 4) / 3))
    (u : Fin (n - 2) → Fin 3) : Fin (n - 2) → Fin (n - 4 + 1) :=
  fun ρ => ⟨fThresh n m.1 ρ.1 (u ρ).1, by have := fThresh_le_width hn m.2 ρ.1 (u ρ).2; omega⟩

lemma blockProfileMap_injective {n : ℕ} (hn : 7 ≤ n) (m : Fin ((n - 4) / 3)) :
    Function.Injective (blockProfileMap n hn m) := by
  intro u₁ u₂ hEq
  funext ρ
  have hAt := Fin.ext_iff.mp (congrFun hEq ρ)
  dsimp [blockProfileMap, fThresh] at hAt
  have h1 : (u₁ ρ).1 < 3 := (u₁ ρ).2
  have h2 : (u₂ ρ).1 < 3 := (u₂ ρ).2
  apply Fin.ext
  split_ifs at hAt <;> omega

lemma blockProfileMap_mem_allowed {n : ℕ} (hn : 7 ≤ n) (m : Fin ((n - 4) / 3))
    {u : Fin (n - 2) → Fin 3} (hu : u ∈ antitoneProfiles 2 (n - 2)) :
    blockProfileMap n hn m u ∈ allowedResidualProfiles n := by
  have huAnti := (Finset.mem_filter.mp hu).2
  have hPos : 0 < n - 2 := by omega
  simp only [allowedResidualProfiles, hPos, ↓reduceDIte, Finset.mem_filter]
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · intro r₁ r₂ hr
    change fThresh n m.1 r₂.1 (u r₂).1 ≤ fThresh n m.1 r₁.1 (u r₁).1
    have hu12 : (u r₂).1 ≤ (u r₁).1 := huAnti r₁ r₂ hr
    have hrVal : r₁.1 ≤ r₂.1 := hr
    have hc1 : (u r₁).1 < 3 := (u r₁).2
    have hc2 : (u r₂).1 < 3 := (u r₂).2
    unfold fThresh
    split_ifs <;> omega
  · change fThresh n m.1 (n - 3) (u ⟨n - 3, by omega⟩).1 ≠ 1
    have hc : (u ⟨n - 3, by omega⟩).1 < 3 := (u ⟨n - 3, by omega⟩).2
    unfold fThresh
    simp only [↓reduceIte]
    split_ifs <;> omega

lemma blockProfileMap_disjoint {n : ℕ} (hn : 7 ≤ n)
    {m₁ m₂ : Fin ((n - 4) / 3)} (hNe : m₁ ≠ m₂) :
    Disjoint
      ((antitoneProfiles 2 (n - 2)).image (blockProfileMap n hn m₁))
      ((antitoneProfiles 2 (n - 2)).image (blockProfileMap n hn m₂)) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  rcases Finset.mem_image.mp hw₁ with ⟨u₁, _, hEq₁⟩
  rcases Finset.mem_image.mp hw₂ with ⟨u₂, _, hEq₂⟩
  let r0 : Fin (n - 2) := ⟨0, by omega⟩
  have hAt0 : (blockProfileMap n hn m₁ u₁ r0).1 = (blockProfileMap n hn m₂ u₂ r0).1 := by
    rw [hEq₁, hEq₂]
  dsimp [blockProfileMap, fThresh, r0] at hAt0
  have h0NotTop : ¬ (0 = n - 3) := by omega
  simp only [h0NotTop, ↓reduceIte] at hAt0
  have hc1 : (u₁ r0).1 < 3 := (u₁ r0).2
  have hc2 : (u₂ r0).1 < 3 := (u₂ r0).2
  have hmNe : m₁.1 ≠ m₂.1 := fun h => hNe (Fin.ext h)
  split_ifs at hAt0 <;> omega

/-- Every single block image `Im_m` contains at most `(n - 1).choose 2 + 1` occupied residual
profiles (`n ≥ 7`), forcing at least `n - 2` missing states per block. -/
lemma occupied_in_block_le_4cap {N n : ℕ} (hn : 7 ≤ n) {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsResidualJunction n cfg) (m : Fin ((n - 4) / 3)) :
    (Finset.univ.filter (fun v : Fin N =>
      residualProfile cfg (by omega) hAvoid v ∈
        (antitoneProfiles 2 (n - 2)).image (blockProfileMap n hn m))).card ≤
      (n - 1).choose 2 + 1 := by
  let prof := residualProfile cfg (by omega) hAvoid
  let Im := (antitoneProfiles 2 (n - 2)).image (blockProfileMap n hn m)
  let Vm := Finset.univ.filter (fun v : Fin N => prof v ∈ Im)
  change Vm.card ≤ (n - 1).choose 2 + 1
  by_contra hGt
  have hVmGe : (n - 1).choose 2 + 2 ≤ Vm.card := by omega
  -- By `unrestricted_4cap_upper_bound`, `cfg.restrictFinset Vm` cannot avoid `(4-cap, n-cup, n-gon)`!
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
      -- Extract preimage profiles `u_x ∈ antitoneProfiles 2 (n - 2)` for every `x ∈ Vm`.
      have hPre : ∀ x ∈ Vm, ∃ u ∈ antitoneProfiles 2 (n - 2), prof x = blockProfileMap n hn m u := by
        intro x hx
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hx).2 with ⟨u, hu, hEq⟩
        exact ⟨u, hu, hEq.symm⟩
      obtain ⟨u₁, hu₁, hP1⟩ := hPre v₁ (hA'Mem v₁ (by simp))
      obtain ⟨u₂, hu₂, hP2⟩ := hPre v₂ (hA'Mem v₂ (by simp))
      obtain ⟨u₃, hu₃, hP3⟩ := hPre v₃ (hA'Mem v₃ (by simp))
      obtain ⟨u₄, hu₄, hP4⟩ := hPre v₄ (hA'Mem v₄ (by simp))
      have ⟨hBds, hCapGrow, _⟩ := aLab_bLab_props (by omega : 6 ≤ n) hAvoid
      obtain ⟨_, hStep⟩ := residualProfile_mem_and_step cfg (by omega : 6 ≤ n) hAvoid

      -- Direct compressed index `compIdx(x, y) ∈ {1, 2}`:
      let compIdx (x y : Fin N) : ℕ :=
        if aLab cfg n x y ≤ fThresh n m.1 (bLab cfg x y - 1) 1 then 1 else 2
      have hCompBounds : ∀ {x y : Fin N} {ux uy : Fin (n - 2) → Fin 3}
          (hxy : x < y) (hb : bLab cfg x y - 1 < n - 2),
          prof x = blockProfileMap n hn m ux →
          prof y = blockProfileMap n hn m uy →
          1 ≤ compIdx x y ∧ compIdx x y ≤ 2 ∧
          (ux ⟨bLab cfg x y - 1, hb⟩).1 + 1 ≤ compIdx x y ∧
          compIdx x y ≤ (uy ⟨bLab cfg x y - 1, hb⟩).1 ∧
          fThresh n m.1 (bLab cfg x y - 1) (compIdx x y - 1) < aLab cfg n x y ∧
          aLab cfg n x y ≤ fThresh n m.1 (bLab cfg x y - 1) (compIdx x y) := by
        intro x y ux uy hxy hb hPx hPy
        let r : ℕ := bLab cfg x y - 1
        let ρ : Fin (n - 2) := ⟨r, hb⟩
        obtain ⟨hLt, hLe⟩ := hStep hxy
        change (prof x ρ).1 < aLab cfg n x y at hLt
        change aLab cfg n x y ≤ (prof y ρ).1 at hLe
        rw [hPx] at hLt; rw [hPy] at hLe
        change fThresh n m.1 r (ux ρ).1 < aLab cfg n x y at hLt
        change aLab cfg n x y ≤ fThresh n m.1 r (uy ρ).1 at hLe
        have hux3 : (ux ρ).1 < 3 := (ux ρ).2
        have huy3 : (uy ρ).1 < 3 := (uy ρ).2
        by_cases hLe1 : aLab cfg n x y ≤ fThresh n m.1 r 1
        · have hCI : compIdx x y = 1 := by dsimp [compIdx]; simp [r, hLe1]
          rw [hCI]
          change 1 ≤ 1 ∧ 1 ≤ 2 ∧ (ux ρ).1 + 1 ≤ 1 ∧ 1 ≤ (uy ρ).1 ∧
            fThresh n m.1 r 0 < aLab cfg n x y ∧ aLab cfg n x y ≤ fThresh n m.1 r 1
          refine ⟨le_rfl, by omega, ?_, ?_, ?_, hLe1⟩
          · by_contra hGtU
            have hFMono := fThresh_mono_c n m.1 r (show 1 ≤ (ux ρ).1 by omega)
            omega
          · by_contra hLtU
            have huy0 : (uy ρ).1 = 0 := by omega
            rw [huy0] at hLe
            have hF0Le := fThresh_mono_c n m.1 r (Nat.zero_le (ux ρ).1)
            omega
          · have hF0Le := fThresh_mono_c n m.1 r (Nat.zero_le (ux ρ).1)
            omega
        · have hCI : compIdx x y = 2 := by dsimp [compIdx]; simp [r, hLe1]
          rw [hCI]
          change 1 ≤ 2 ∧ 2 ≤ 2 ∧ (ux ρ).1 + 1 ≤ 2 ∧ 2 ≤ (uy ρ).1 ∧
            fThresh n m.1 r 1 < aLab cfg n x y ∧ aLab cfg n x y ≤ fThresh n m.1 r 2
          refine ⟨by omega, le_rfl, ?_, ?_, by omega, ?_⟩
          · by_contra hGtU
            have hux2 : (ux ρ).1 = 2 := by omega
            rw [hux2] at hLt
            have hFLe2 := fThresh_mono_c n m.1 r (show (uy ρ).1 ≤ 2 by omega)
            omega
          · by_contra hLtU
            have hFLe1 := fThresh_mono_c n m.1 r (show (uy ρ).1 ≤ 1 by omega)
            omega
          · have hFLe2 := fThresh_mono_c n m.1 r (show (uy ρ).1 ≤ 2 by omega)
            omega
      have hCompStrict : ∀ {x y z : Fin N} {ux uy uz : Fin (n - 2) → Fin 3}
          (hCap : CapTriple cfg x y z),
          uy ∈ antitoneProfiles 2 (n - 2) →
          prof x = blockProfileMap n hn m ux →
          prof y = blockProfileMap n hn m uy →
          prof z = blockProfileMap n hn m uz →
          compIdx x y < compIdx y z := by
        intro x y z ux uy uz hCap huyMem hPx hPy hPz
        have huyAnti := (Finset.mem_filter.mp huyMem).2
        have hb₁ : bLab cfg x y - 1 < n - 2 := by have := hBds hCap.1; omega
        have hb₂ : bLab cfg y z - 1 < n - 2 := by have := hBds hCap.2.1; omega
        obtain ⟨_, _, _, hi1_uy, hF1_lt, _⟩ := hCompBounds hCap.1 hb₁ hPx hPy
        obtain ⟨_, _, huy_i2, _, _, hF2_le⟩ := hCompBounds hCap.2.1 hb₂ hPy hPz
        have haLt : aLab cfg n x y < aLab cfg n y z := hCapGrow hCap
        by_contra hNotLt
        have hi2_le_i1 : compIdx y z ≤ compIdx x y := le_of_not_gt hNotLt
        let ρ₁ : Fin (n - 2) := ⟨bLab cfg x y - 1, hb₁⟩
        let ρ₂ : Fin (n - 2) := ⟨bLab cfg y z - 1, hb₂⟩
        have huyStrict : (uy ρ₂).1 < (uy ρ₁).1 := by
          dsimp [ρ₁, ρ₂]
          omega
        have hρ1_lt_2 : ρ₁.1 < ρ₂.1 := by
          by_contra hGe
          have hρ2_le_1 : ρ₂ ≤ ρ₁ := le_of_not_gt hGe
          have := huyAnti ρ₂ ρ₁ hρ2_le_1
          change (uy ρ₁).1 ≤ (uy ρ₂).1 at this
          omega
        have hρ1_not_top : bLab cfg x y - 1 ≠ n - 3 := by
          change ρ₁.1 ≠ n - 3; have := ρ₂.2; omega
        have hThreshStep := fThresh_cross_row_step n m.1
          (bLab cfg x y - 1) (bLab cfg y z - 1) (compIdx x y - 1) (compIdx y z)
          hρ1_not_top (by have := (hCompBounds hCap.1 hb₁ hPx hPy).1; omega)
        omega
      have h12_lt_23 := hCompStrict hCap123 hu₂ hP1 hP2 hP3
      have h23_lt_34 := hCompStrict hCap234 hu₃ hP2 hP3 hP4
      have hb12 : bLab cfg v₁ v₂ - 1 < n - 2 := by have := hBds hCap123.1; omega
      have hb34 : bLab cfg v₃ v₄ - 1 < n - 2 := by have := hBds hCap234.2.1; omega
      have hB1 := (hCompBounds hCap123.1 hb12 hP1 hP2).1
      have hB3 := (hCompBounds hCap234.2.1 hb34 hP3 hP4).2.1
      omega

/-- **Block-Compressed Residual Upper Bound (`n ≥ 7`)**:
`D_n ≤ C(2n - 6, n - 4) - C(2n - 8, n - 5) - ((n - 4) / 3) * (n - 2)`. -/
theorem residual_block_compressed_upper_bound {N n : ℕ} (hn : 7 ≤ n)
    {cfg : OrderedPlanarConfig N} (hAvoid : AvoidsResidualJunction n cfg) :
    N ≤ (2 * n - 6).choose (n - 4) - (2 * n - 8).choose (n - 5) -
      ((n - 4) / 3) * (n - 2) := by
  let prof := residualProfile cfg (by omega) hAvoid
  have hProfMem := (residualProfile_mem_and_step cfg (by omega) hAvoid).1
  have hProfInj := residualProfile_injective cfg (by omega) hAvoid
  let U := allowedResidualProfiles n
  let occ : Finset (Fin (n - 2) → Fin (n - 4 + 1)) := Finset.univ.image prof
  have hOccCard : occ.card = N := by
    rw [Finset.card_image_of_injective _ hProfInj, Finset.card_univ, Fintype.card_fin]
  have hOccSub : occ ⊆ U := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨v, _, rfl⟩; exact hProfMem v
  let M := (n - 4) / 3
  let Im : Fin M → Finset (Fin (n - 2) → Fin (n - 4 + 1)) :=
    fun m => (antitoneProfiles 2 (n - 2)).image (blockProfileMap n hn m)
  have hImCard : ∀ m : Fin M, (Im m).card = n.choose 2 := by
    intro m
    dsimp [Im]
    rw [Finset.card_image_of_injective _ (blockProfileMap_injective hn m),
      card_antitoneProfiles 2 (n - 2), ← Nat.choose_symm (by omega : n - 2 ≤ 2 + (n - 2))]
    have h1 : 2 + (n - 2) = n := by omega
    have h2 : (2 + (n - 2)) - (n - 2) = 2 := by omega
    rw [h2]; rw [h1]
  have hImSub : ∀ m : Fin M, Im m ⊆ U := by
    intro m w hw
    rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
    exact blockProfileMap_mem_allowed hn m hu
  let AllBlocks := Finset.univ.biUnion Im
  have hAllBlocksSub : AllBlocks ⊆ U := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨m, _, hwm⟩
    exact hImSub m hwm
  have hAllBlocksCard : AllBlocks.card = M * n.choose 2 := by
    dsimp [AllBlocks]
    rw [Finset.card_biUnion (fun m₁ _ m₂ _ hNe => blockProfileMap_disjoint hn hNe)]
    have hSumEq : ∑ m : Fin M, (Im m).card = ∑ _m : Fin M, n.choose 2 :=
      Finset.sum_congr rfl (fun m _ => hImCard m)
    change ∑ m : Fin M, (Im m).card = M * n.choose 2
    rw [hSumEq]
    simp [M]
  have hOccInIm : ∀ m : Fin M, (occ ∩ Im m).card ≤ (n - 1).choose 2 + 1 := by
    intro m
    let Vm := Finset.univ.filter (fun v : Fin N => prof v ∈ Im m)
    have hSubImg : occ ∩ Im m ⊆ Vm.image prof := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwOcc, hwIm⟩
      rcases Finset.mem_image.mp hwOcc with ⟨v, _, rfl⟩
      exact Finset.mem_image_of_mem prof (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwIm⟩)
    calc (occ ∩ Im m).card ≤ (Vm.image prof).card := Finset.card_le_card hSubImg
      _ ≤ Vm.card := Finset.card_image_le
      _ ≤ (n - 1).choose 2 + 1 := occupied_in_block_le_4cap hn hAvoid m
  have hOccInterCard : (occ ∩ AllBlocks).card ≤ M * ((n - 1).choose 2 + 1) := by
    have hEqU : occ ∩ AllBlocks = Finset.univ.biUnion (fun m : Fin M => occ ∩ Im m) := by
      ext w; simp [AllBlocks]
    rw [hEqU]
    calc (Finset.univ.biUnion (fun m : Fin M => occ ∩ Im m)).card
        ≤ ∑ m : Fin M, (occ ∩ Im m).card := Finset.card_biUnion_le
      _ ≤ ∑ _m : Fin M, ((n - 1).choose 2 + 1) := Finset.sum_le_sum (fun m _ => hOccInIm m)
      _ = M * ((n - 1).choose 2 + 1) := by simp [M]
  have hOccSplit : occ.card = (occ ∩ AllBlocks).card + (occ \ AllBlocks).card := by
    rw [Finset.card_inter_add_card_sdiff]
  have hOutLe : (occ \ AllBlocks).card ≤ U.card - M * n.choose 2 := by
    have hSubOut : occ \ AllBlocks ⊆ U \ AllBlocks :=
      Finset.sdiff_subset_sdiff hOccSub (Finset.Subset.refl _)
    calc (occ \ AllBlocks).card ≤ (U \ AllBlocks).card := Finset.card_le_card hSubOut
      _ = U.card - AllBlocks.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAllBlocksSub]
      _ = U.card - M * n.choose 2 := by rw [hAllBlocksCard]
  have hAllBlocksLeU : M * n.choose 2 ≤ U.card := by
    rw [← hAllBlocksCard]; exact Finset.card_le_card hAllBlocksSub
  have hPas2 : (n - 1).choose 2 + 1 + (n - 2) = n.choose 2 := by
    have hStep : n.choose 2 = (n - 1).choose 1 + (n - 1).choose 2 := by
      rw [show n = (n - 1).succ by omega]
      exact Nat.choose_succ_succ (n - 1) 1
    rw [Nat.choose_one_right] at hStep
    omega
  have hMulEq : M * ((n - 1).choose 2 + 1) + M * (n - 2) = M * n.choose 2 := by
    rw [← Nat.mul_add, hPas2]
  have hUCard : U.card = (2 * n - 6).choose (n - 4) - (2 * n - 8).choose (n - 5) :=
    card_allowedResidualProfiles n (by omega)
  change N ≤ (2 * n - 6).choose (n - 4) - (2 * n - 8).choose (n - 5) - M * (n - 2)
  rw [← hUCard, ← hOccCard, hOccSplit]
  omega

/-- **Block-Compressed General Erdős–Szekeres Upper Bound (`n ≥ 7`)**:
`ES(n) ≤ C(2n - 5, n - 2) - C(2n - 8, n - 3) + 2 - ((n - 4) / 3) * (n - 2)`,
strictly improving the explicit binomial bound of Nassajian Mojarrad & Vlachos (2016, Theorem 1.1)
and Schroeder (2026, Proposition 7.4) by `⌊(n - 4) / 3⌋ (n - 2) ≥ 5` points for every `n ≥ 7`. -/
theorem erdos_szekeres_block_compressed_upper_bound {n : ℕ} (hn : 7 ≤ n) :
    ErdosSzekeresForcing n
      ((2 * n - 5).choose (n - 2) - (2 * n - 8).choose (n - 3) + 2 -
        ((n - 4) / 3) * (n - 2)) := by
  let D_bound := (2 * n - 6).choose (n - 4) - (2 * n - 8).choose (n - 5) - ((n - 4) / 3) * (n - 2)
  have hSavingsLe : ((n - 4) / 3) * (n - 2) ≤
      (2 * n - 6).choose (n - 4) - (2 * n - 8).choose (n - 5) := by
    have h1 : n - 2 ≤ n.choose 2 := by
      have hStep : n.choose 2 = (n - 1).choose 1 + (n - 1).choose 2 := by
        rw [show n = (n - 1).succ by omega]
        exact Nat.choose_succ_succ (n - 1) 1
      rw [Nat.choose_one_right] at hStep
      omega
    have h2 : ((n - 4) / 3) * (n - 2) ≤ ((n - 4) / 3) * n.choose 2 :=
      Nat.mul_le_mul_left _ h1
    let Im : Fin ((n - 4) / 3) → Finset (Fin (n - 2) → Fin (n - 4 + 1)) :=
      fun m => (antitoneProfiles 2 (n - 2)).image (blockProfileMap n hn m)
    have hImCard : ∀ m, (Im m).card = n.choose 2 := by
      intro m; dsimp [Im]
      rw [Finset.card_image_of_injective _ (blockProfileMap_injective hn m),
        card_antitoneProfiles 2 (n - 2), ← Nat.choose_symm (by omega : n - 2 ≤ 2 + (n - 2))]
      have ha : 2 + (n - 2) = n := by omega
      have hb : (2 + (n - 2)) - (n - 2) = 2 := by omega
      rw [hb]; rw [ha]
    have hSub : Finset.univ.biUnion Im ⊆ allowedResidualProfiles n := by
      intro w hw; rcases Finset.mem_biUnion.mp hw with ⟨m, _, hwm⟩
      rcases Finset.mem_image.mp hwm with ⟨u, hu, rfl⟩
      exact blockProfileMap_mem_allowed hn m hu
    have hCardLe := Finset.card_le_card hSub
    rw [Finset.card_biUnion (fun m₁ _ m₂ _ hNe => blockProfileMap_disjoint hn hNe),
      card_allowedResidualProfiles n (by omega)] at hCardLe
    have hSumEq : ∑ m : Fin ((n - 4) / 3), (Im m).card = ∑ _m : Fin ((n - 4) / 3), n.choose 2 :=
      Finset.sum_congr rfl (fun m _ => hImCard m)
    change ∑ m : Fin ((n - 4) / 3), (Im m).card ≤ _ at hCardLe
    rw [hSumEq] at hCardLe
    simp at hCardLe
    exact le_trans h2 hCardLe
  have hC : ∀ cfg : OrderedPlanarConfig ((2 * n - 6).choose (n - 3) + 1),
      ¬ AvoidsCapCupGon n (n - 1) (n - 1) cfg := by
    intro cfg hAv; have := balanced_cap_cup_le_choose (by omega) hAv; omega
  have hD : ∀ cfg : OrderedPlanarConfig (D_bound + 1),
      ¬ AvoidsResidualJunction n cfg := by
    intro cfg hAv; have := residual_block_compressed_upper_bound hn hAv; dsimp [D_bound] at *; omega
  have hMain := erdos_szekeres_le_balanced_add_residual_add_two (by omega : 6 ≤ n) hC hD
  have hId := binomial_nmv_identity n (by omega)
  have hEq : (2 * n - 6).choose (n - 3) + D_bound + 2 =
      (2 * n - 5).choose (n - 2) - (2 * n - 8).choose (n - 3) + 2 -
        ((n - 4) / 3) * (n - 2) := by
    dsimp [D_bound]
    omega
  rwa [hEq] at hMain

end Disjoint4CapBlockCompression

end TruthMines.PlanarHappyEndingProblem
