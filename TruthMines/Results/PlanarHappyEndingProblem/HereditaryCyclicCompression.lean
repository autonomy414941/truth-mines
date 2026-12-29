module

public import TruthMines.Results.PlanarHappyEndingProblem.ProjectiveDirectBlockCompression

/-!
# Hereditary Cyclic Ferrers Convexity and Combined Dual LP Compression

This module formalizes hereditary cyclic convexity over two-sided Ferrers profile encodings and a
unified pure-kernel `PascalTrie` dual LP verifier combining hereditary convex cyclic state families
with horizontal `4`-cap block threshold maps (`0 sorry`, `0` extra `axiom`, `0 native_decide`):

1. **Balanced Two-Sided Profile Injection (`balancedProfile`, `n ≥ 5`)**:
   - Injects any configuration `AvoidsCapCupGon n (n - 1) (n - 1) cfg` into
     `antitoneProfiles (n - 3) (n - 3)` (`C(2n - 6, n - 3)` states) with strict directed difference
     witnesses `(aLabQ cfg n u v, bLab cfg u v) ∈ [1, n - 3] × [1, n - 3]`.
2. **Unified Admissible Profile Systems and Hereditary Cyclic Convexity (`n ≥ 3`)**:
   - Introduces `AdmissibleProfileSystem` unifying `balancedProfile` on
     `antitoneProfiles (n - 3) (n - 3)` and `residualProfile` on `allowedResidualProfiles n`.
   - Proves that whenever every ordered triple `(i < j < k)` of a pairwise-distinct profile list
     `cyc` has forced counterclockwise orientation across all six chronological permutations
     (`checkAllTri (buildPairTri cyc) = true`), the chronological owners of any occupied subset of
     `cyc` form vertices in convex position (`cyclic_ccw_inConvexPosition`), forcing at least
     `cyc.length - (n - 1)` missing states in `U \ occ` (`hereditary_cycle_missing_ge`).
3. **Pure-Kernel `PascalTrie` / `ChunkTree` Combined Cycle + `4`-Cap Block Dual LP Verifier**:
   - Proves soundness of `verifyBalancedCycleTree_sound` and `verifyResidualCombinedTree_sound`,
     certifying exact integer-weighted dual LP bounds on both balanced (`C_n`) and residual (`D_n`)
     configurations via `decide +kernel` over logarithmic-depth `ChunkTree` merges.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace TruthMines.Results.PlanarHappyEndingProblem

open scoped Classical
open OrderedPlanarConfig

/-! ## Section A: Strict Counterclockwise Cyclic Order Implies Convex Position -/

private lemma orient_self_left (p q : Point) : orient p p q = 0 := by
  unfold orient; ring

private lemma orient_self_right (p q : Point) : orient p q q = 0 := by
  unfold orient; ring

private lemma orient_self_outer (p q : Point) : orient p q p = 0 := by
  unfold orient; ring

lemma inConvexPosition_subset {S T : Finset Point} (hSub : S ⊆ T) (hConv : InConvexPosition T) :
    InConvexPosition S := by
  rw [inConvexPosition_iff_notMem_convexHull_erase] at hConv ⊢
  intro p hp hMem
  have hEraseSub : ((S.erase p : Finset Point) : Set Point) ⊆
      ((T.erase p : Finset Point) : Set Point) := by
    intro z hz
    simp only [Finset.mem_coe, Finset.mem_erase] at hz ⊢
    exact ⟨hz.1, hSub hz.2⟩
  exact hConv p (hSub hp) (convexHull_mono hEraseSub hMem)

/-- Any tuple of `k ≥ 3` planar points whose ordered index triples `a < b < c` all have strictly
positive orientation is injective and forms a `k`-element `Finset` in convex position. -/
theorem cyclic_ccw_inConvexPosition {k : ℕ} (hk : 3 ≤ k) (f : Fin k → Point)
    (hCCW : ∀ a b c : Fin k, a < b → b < c → 0 < orient (f a) (f b) (f c)) :
    Function.Injective f ∧ InConvexPosition (Finset.univ.image f) := by
  have hInj : Function.Injective f := by
    intro a b hEq
    rcases lt_trichotomy a b with hab | rfl | hba
    · exfalso
      by_cases hb1 : b.1 + 1 < k
      · let c : Fin k := ⟨b.1 + 1, hb1⟩
        have hbc : b < c := Nat.lt_succ_self b.1
        have hPos := hCCW a b c hab hbc
        rw [hEq, orient_self_left] at hPos
        linarith
      · by_cases ha0 : 0 < a.1
        · let c : Fin k := ⟨0, by omega⟩
          have hca : c < a := ha0
          have hPos := hCCW c a b hca hab
          rw [hEq, orient_self_right] at hPos
          linarith
        · have haEq0 : a.1 = 0 := by omega
          have hbGe2 : 2 ≤ b.1 := by omega
          let c : Fin k := ⟨1, by omega⟩
          have hac : a < c := by change a.1 < 1; omega
          have hcb : c < b := by change 1 < b.1; omega
          have hPos := hCCW a c b hac hcb
          rw [hEq, orient_self_outer] at hPos
          linarith
    · rfl
    · exfalso
      by_cases ha1 : a.1 + 1 < k
      · let c : Fin k := ⟨a.1 + 1, ha1⟩
        have hac : a < c := Nat.lt_succ_self a.1
        have hPos := hCCW b a c hba hac
        rw [hEq, orient_self_left] at hPos
        linarith
      · by_cases hb0 : 0 < b.1
        · let c : Fin k := ⟨0, by omega⟩
          have hcb : c < b := hb0
          have hPos := hCCW c b a hcb hba
          rw [hEq, orient_self_right] at hPos
          linarith
        · have hbEq0 : b.1 = 0 := by omega
          have haGe2 : 2 ≤ a.1 := by omega
          let c : Fin k := ⟨1, by omega⟩
          have hbc : b < c := by change b.1 < 1; omega
          have hca : c < a := by change 1 < a.1; omega
          have hPos := hCCW b c a hbc hca
          rw [hEq, orient_self_outer] at hPos
          linarith
  refine ⟨hInj, ?_⟩
  rw [inConvexPosition_iff_notMem_convexHull_erase]
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨t, _, rfl⟩
  let tPrev : Fin k := if h0 : t.1 = 0 then ⟨k - 1, by omega⟩ else ⟨t.1 - 1, by omega⟩
  let tNext : Fin k := if h1 : t.1 + 1 = k then ⟨0, by omega⟩ else ⟨t.1 + 1, by omega⟩
  have hSelfNeg : orient (f tPrev) (f tNext) (f t) < 0 := by
    by_cases h0 : t.1 = 0
    · have h1 : ¬ (t.1 + 1 = k) := by omega
      have hPrev : tPrev = ⟨k - 1, by omega⟩ := by simp [tPrev, h0]
      have hNext : tNext = ⟨1, by omega⟩ := by
        simp only [tNext, h1, ↓reduceDIte]; ext; dsimp; omega
      rw [hPrev, hNext]
      have ht0 : t = ⟨0, by omega⟩ := Fin.ext h0
      rw [ht0]
      have hPos := hCCW ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨k - 1, by omega⟩
        (by change 0 < 1; omega) (by change 1 < k - 1; omega)
      have hRel : orient (f ⟨k - 1, by omega⟩) (f ⟨1, by omega⟩) (f ⟨0, by omega⟩) =
          -orient (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨k - 1, by omega⟩) := by
        unfold orient; ring
      linarith
    · by_cases h1 : t.1 + 1 = k
      · have hk2 : k - 2 < k := by omega
        have hk0 : 0 < k := by omega
        have hk1 : k - 1 < k := by omega
        have hPrev : tPrev = ⟨k - 2, hk2⟩ := by
          simp only [tPrev, h0, ↓reduceDIte]; ext; dsimp; omega
        have hNext : tNext = ⟨0, hk0⟩ := by simp [tNext, h1]
        have htLast : f t = f ⟨k - 1, hk1⟩ := congrArg f (Fin.ext (by dsimp; omega))
        rw [hPrev, hNext, htLast]
        have hPos := hCCW ⟨0, hk0⟩ ⟨k - 2, hk2⟩ ⟨k - 1, hk1⟩
          (by change 0 < k - 2; omega) (by change k - 2 < k - 1; omega)
        have hRel : orient (f ⟨k - 2, hk2⟩) (f ⟨0, hk0⟩) (f ⟨k - 1, hk1⟩) =
            -orient (f ⟨0, hk0⟩) (f ⟨k - 2, hk2⟩) (f ⟨k - 1, hk1⟩) := by
          unfold orient; ring
        linarith
      · have hPrev : tPrev = ⟨t.1 - 1, by omega⟩ := by simp [tPrev, h0]
        have hNext : tNext = ⟨t.1 + 1, by omega⟩ := by simp [tNext, h1]
        rw [hPrev, hNext]
        have hPos := hCCW ⟨t.1 - 1, by omega⟩ t ⟨t.1 + 1, by omega⟩
          (by change t.1 - 1 < t.1; omega) (by change t.1 < t.1 + 1; omega)
        rw [orient_swap_right]
        linarith
  have hOtherNonneg : ∀ u : Fin k, u ≠ t → 0 ≤ orient (f tPrev) (f tNext) (f u) := by
    intro u hut
    have hutVal : u.1 ≠ t.1 := fun h => hut (Fin.ext h)
    by_cases huPrev : u = tPrev
    · rw [huPrev, orient_self_outer]
    · by_cases huNext : u = tNext
      · rw [huNext, orient_self_right]
      · by_cases h0 : t.1 = 0
        · have h1 : ¬ (t.1 + 1 = k) := by omega
          have hPrevVal : tPrev.1 = k - 1 := by simp [tPrev, h0]
          have hNextVal : tNext.1 = 1 := by simp [tNext, h1]; omega
          have huNePrev : u.1 ≠ k - 1 := fun h => huPrev (Fin.ext (by omega))
          have huNeNext : u.1 ≠ 1 := fun h => huNext (Fin.ext (by omega))
          have hPos := hCCW tNext u tPrev
            (by change tNext.1 < u.1; omega) (by change u.1 < tPrev.1; omega)
          rw [orient_cyclic] at hPos
          linarith
        · by_cases h1 : t.1 + 1 = k
          · have hPrevVal : tPrev.1 = k - 2 := by simp [tPrev, h0]; omega
            have hNextVal : tNext.1 = 0 := by simp [tNext, h1]
            have huNePrev : u.1 ≠ k - 2 := fun h => huPrev (Fin.ext (by omega))
            have huNeNext : u.1 ≠ 0 := fun h => huNext (Fin.ext (by omega))
            have hPos := hCCW tNext u tPrev
              (by change tNext.1 < u.1; omega) (by change u.1 < tPrev.1; omega)
            rw [orient_cyclic] at hPos
            linarith
          · have hPrevVal : tPrev.1 = t.1 - 1 := by simp [tPrev, h0]
            have hNextVal : tNext.1 = t.1 + 1 := by simp [tNext, h1]
            have huNePrev : u.1 ≠ t.1 - 1 := fun h => huPrev (Fin.ext (by omega))
            have huNeNext : u.1 ≠ t.1 + 1 := fun h => huNext (Fin.ext (by omega))
            by_cases hLt : u.1 < t.1 - 1
            · have hPos := hCCW u tPrev tNext
                (by change u.1 < tPrev.1; omega) (by change tPrev.1 < tNext.1; omega)
              have hCyc : orient (f tPrev) (f tNext) (f u) = orient (f u) (f tPrev) (f tNext) := by
                unfold orient; ring
              linarith
            · have hPos := hCCW tPrev tNext u
                (by change tPrev.1 < tNext.1; omega) (by change tNext.1 < u.1; omega)
              linarith
  let alpha : ℝ := -((f tNext).2 - (f tPrev).2)
  let beta : ℝ := (f tNext).1 - (f tPrev).1
  refine notMem_convexHull_of_linear_sep alpha beta ?_
  intro z hz
  obtain ⟨hzNe, hzImg⟩ := Finset.mem_erase.mp hz
  rcases Finset.mem_image.mp hzImg with ⟨u, _, rfl⟩
  have hut : u ≠ t := fun h => hzNe (congrArg f h)
  have hDiff : (alpha * (f u).1 + beta * (f u).2) - (alpha * (f t).1 + beta * (f t).2) =
      orient (f tPrev) (f tNext) (f u) - orient (f tPrev) (f tNext) (f t) := by
    dsimp only [alpha, beta]
    unfold orient
    ring
  have hGe0 := hOtherNonneg u hut
  linarith

/-! ## Section B: Balanced Profile Injection and Unified Admissible Profile Systems -/

lemma balanced_aLabQ_bLab_props {N n : ℕ} (hn : 5 ≤ n) {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsCapCupGon n (n - 1) (n - 1) cfg) :
    (∀ {u v : Fin N}, u < v →
      1 ≤ aLabQ cfg n u v ∧ aLabQ cfg n u v ≤ n - 3 ∧
      1 ≤ bLab cfg u v ∧ bLab cfg u v ≤ n - 3) ∧
    (∀ {t u v : Fin N}, cfg.CapTriple t u v → aLabQ cfg n t u < aLabQ cfg n u v) ∧
    (∀ {t u v : Fin N}, cfg.CupTriple t u v → bLab cfg t u < bLab cfg u v) := by
  have hCapGon : AvoidsCapAndGon n (n - 1) cfg := ⟨hAvoid.1, hAvoid.2.2⟩
  obtain ⟨hBdsQ, hCapG, hCupG⟩ := aLabQ_bLab_props hn hCapGon
  refine ⟨?_, hCapG, hCupG⟩
  intro u v huv
  obtain ⟨ha1, ha2, hb1, _⟩ := hBdsQ huv
  obtain ⟨_, hUM, _⟩ := cupEndLen_spec cfg (b := n - 1) (by omega) hAvoid.2.1 huv
  unfold bLab at hb1 ⊢
  exact ⟨ha1, ha2, hb1, by omega⟩

/-- Balanced two-sided row-width profile `w_v ∈ antitoneProfiles (n - 3) (n - 3)` attached to
vertex `v : Fin N` of a configuration `AvoidsCapCupGon n (n - 1) (n - 1) cfg`. -/
noncomputable def balancedProfile {N n : ℕ} (cfg : OrderedPlanarConfig N) (hn : 5 ≤ n)
    (hAvoid : AvoidsCapCupGon n (n - 1) (n - 1) cfg) (v : Fin N) :
    Fin (n - 3) → Fin (n - 3 + 1) := fun ρ =>
  let S := (Finset.univ.filter (fun u : Fin N => u < v ∧ ρ.1 + 1 ≤ bLab cfg u v)).image
    (fun u => aLabQ cfg n u v)
  if hNe : S.Nonempty then
    ⟨S.max' hNe, by
      obtain ⟨u, huFilter, _⟩ := Finset.mem_image.mp (Finset.max'_mem S hNe)
      have huv : u < v := (Finset.mem_filter.mp huFilter).2.1
      have hProps := (balanced_aLabQ_bLab_props hn hAvoid).1 huv
      omega⟩
  else ⟨0, by omega⟩

lemma balancedProfile_mem_and_step {N n : ℕ} (cfg : OrderedPlanarConfig N) (hn : 5 ≤ n)
    (hAvoid : AvoidsCapCupGon n (n - 1) (n - 1) cfg) :
    (∀ v : Fin N, balancedProfile cfg hn hAvoid v ∈ antitoneProfiles (n - 3) (n - 3)) ∧
    (∀ {u v : Fin N} (huv : u < v),
      let b := bLab cfg u v
      have hb : b - 1 < n - 3 := by have := (balanced_aLabQ_bLab_props hn hAvoid).1 huv; omega
      (balancedProfile cfg hn hAvoid u ⟨b - 1, hb⟩).1 < aLabQ cfg n u v ∧
      aLabQ cfg n u v ≤ (balancedProfile cfg hn hAvoid v ⟨b - 1, hb⟩).1) := by
  have ⟨hBds, hCapGrow, hCupGrow⟩ := balanced_aLabQ_bLab_props hn hAvoid
  refine ⟨?_, ?_⟩
  · intro v
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro r₁ r₂ hr
    change (balancedProfile cfg hn hAvoid v r₂).1 ≤ (balancedProfile cfg hn hAvoid v r₁).1
    unfold balancedProfile
    let S₁ := (Finset.univ.filter (fun u : Fin N => u < v ∧ r₁.1 + 1 ≤ bLab cfg u v)).image
      (fun u => aLabQ cfg n u v)
    let S₂ := (Finset.univ.filter (fun u : Fin N => u < v ∧ r₂.1 + 1 ≤ bLab cfg u v)).image
      (fun u => aLabQ cfg n u v)
    have hSub : S₂ ⊆ S₁ := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
      have hu' := (Finset.mem_filter.mp hu).2
      have hrVal : r₁.1 ≤ r₂.1 := hr
      exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'.1, by omega⟩, rfl⟩
    change (if hNe2 : S₂.Nonempty then (⟨S₂.max' hNe2, _⟩ : Fin (n - 3 + 1)) else ⟨0, _⟩).1 ≤
           (if hNe1 : S₁.Nonempty then (⟨S₁.max' hNe1, _⟩ : Fin (n - 3 + 1)) else ⟨0, _⟩).1
    split_ifs with hNe2 hNe1 hNe1
    · exact Finset.max'_le S₂ hNe2 _ (fun x hx => Finset.le_max' S₁ x (hSub hx))
    · exfalso; exact hNe1 (hNe2.mono hSub)
    · exact Nat.zero_le _
    · exact le_rfl
  · intro u v huv
    dsimp
    have ⟨ha1, _, hb1, hbLe⟩ := hBds huv
    have hb : bLab cfg u v - 1 < n - 3 := by omega
    let ρ : Fin (n - 3) := ⟨bLab cfg u v - 1, hb⟩
    have hρEq : ρ.1 + 1 = bLab cfg u v := by dsimp [ρ]; omega
    constructor
    · by_contra hNotLt
      have hLeU : aLabQ cfg n u v ≤ (balancedProfile cfg hn hAvoid u ρ).1 := le_of_not_gt hNotLt
      unfold balancedProfile at hLeU
      let Su := (Finset.univ.filter (fun t : Fin N => t < u ∧ ρ.1 + 1 ≤ bLab cfg t u)).image
        (fun t => aLabQ cfg n t u)
      change aLabQ cfg n u v ≤
        (if hNe : Su.Nonempty then (⟨Su.max' hNe, _⟩ : Fin (n - 3 + 1)) else ⟨0, _⟩).1 at hLeU
      split_ifs at hLeU with hNe
      · dsimp at hLeU
        obtain ⟨t, htFilter, _⟩ := Finset.mem_image.mp (Finset.max'_mem Su hNe)
        have ⟨htu, hbtu⟩ := (Finset.mem_filter.mp htFilter).2
        rw [hρEq] at hbtu
        have hatu : aLabQ cfg n u v ≤ aLabQ cfg n t u := by omega
        rcases cfg.cupTriple_or_capTriple htu huv with hCup | hCap
        · have := hCupGrow hCup; omega
        · have := hCapGrow hCap; omega
      · dsimp at hLeU; omega
    · unfold balancedProfile
      let Sv := (Finset.univ.filter (fun x : Fin N => x < v ∧ ρ.1 + 1 ≤ bLab cfg x v)).image
        (fun x => aLabQ cfg n x v)
      have hInSv : aLabQ cfg n u v ∈ Sv :=
        Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, by omega⟩, rfl⟩
      have hNe : Sv.Nonempty := ⟨_, hInSv⟩
      change aLabQ cfg n u v ≤
        (if h : Sv.Nonempty then (⟨Sv.max' h, _⟩ : Fin (n - 3 + 1)) else ⟨0, _⟩).1
      simp only [hNe, ↓reduceDIte]
      exact Finset.le_max' Sv _ hInSv

/-- Unified interface for an injective Ferrers row-width profile encoding with strictly monotone
cap/cup pair labels in `[1, W] × [1, H]`. -/
structure AdmissibleProfileSystem {N : ℕ} (cfg : OrderedPlanarConfig N) (n W H : ℕ)
    (U : Finset (Fin H → Fin (W + 1))) where
  prof : Fin N → (Fin H → Fin (W + 1))
  aFn : Fin N → Fin N → ℕ
  bFn : Fin N → Fin N → ℕ
  mem_U : ∀ v : Fin N, prof v ∈ U
  sub_antitone : U ⊆ antitoneProfiles W H
  bounds : ∀ {u v : Fin N}, u < v →
    1 ≤ aFn u v ∧ aFn u v ≤ W ∧ 1 ≤ bFn u v ∧ bFn u v ≤ H
  step : ∀ {u v : Fin N} (_huv : u < v) (hb : bFn u v - 1 < H),
    (prof u ⟨bFn u v - 1, hb⟩).1 < aFn u v ∧
    aFn u v ≤ (prof v ⟨bFn u v - 1, hb⟩).1
  cap_grow : ∀ {t u v : Fin N}, cfg.CapTriple t u v → aFn t u < aFn u v
  cup_grow : ∀ {t u v : Fin N}, cfg.CupTriple t u v → bFn t u < bFn u v
  no_ngon : ¬ HasConvexNGon n cfg.pointFinset

lemma AdmissibleProfileSystem.prof_injective {N n W H : ℕ} {cfg : OrderedPlanarConfig N}
    {U : Finset (Fin H → Fin (W + 1))} (sys : AdmissibleProfileSystem cfg n W H U) :
    Function.Injective sys.prof := by
  intro x y hEq
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hb : sys.bFn x y - 1 < H := by have := sys.bounds hxy; omega
    obtain ⟨hLt, hLe⟩ := sys.step hxy hb
    rw [hEq] at hLt; omega
  · rfl
  · have hb : sys.bFn y x - 1 < H := by have := sys.bounds hyx; omega
    obtain ⟨hLt, hLe⟩ := sys.step hyx hb
    rw [← hEq] at hLt; omega

noncomputable def balancedAdmissibleSystem {N n : ℕ} (hn : 5 ≤ n) {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsCapCupGon n (n - 1) (n - 1) cfg) :
    AdmissibleProfileSystem cfg n (n - 3) (n - 3) (antitoneProfiles (n - 3) (n - 3)) where
  prof := balancedProfile cfg hn hAvoid
  aFn := aLabQ cfg n
  bFn := bLab cfg
  mem_U := (balancedProfile_mem_and_step cfg hn hAvoid).1
  sub_antitone := Finset.Subset.refl _
  bounds := (balanced_aLabQ_bLab_props hn hAvoid).1
  step := fun huv _ => (balancedProfile_mem_and_step cfg hn hAvoid).2 huv
  cap_grow := (balanced_aLabQ_bLab_props hn hAvoid).2.1
  cup_grow := (balanced_aLabQ_bLab_props hn hAvoid).2.2
  no_ngon := hAvoid.2.2

noncomputable def residualAdmissibleSystem {N n : ℕ} (hn : 6 ≤ n) {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsResidualJunction n cfg) :
    AdmissibleProfileSystem cfg n (n - 4) (n - 2) (allowedResidualProfiles n) where
  prof := residualProfile cfg hn hAvoid
  aFn := aLab cfg n
  bFn := bLab cfg
  mem_U := (residualProfile_mem_and_step cfg hn hAvoid).1
  sub_antitone := by
    intro w hw
    have hPos : 0 < n - 2 := by omega
    simp only [allowedResidualProfiles, hPos, ↓reduceDIte, Finset.mem_filter] at hw
    exact hw.1
  bounds := fun huv =>
    let ⟨h1, h2, h3, h4, _⟩ := (aLab_bLab_props hn hAvoid).1 huv
    ⟨h1, h2, h3, h4⟩
  step := fun huv _ => (residualProfile_mem_and_step cfg hn hAvoid).2 huv
  cap_grow := (aLab_bLab_props hn hAvoid).2.1
  cup_grow := (aLab_bLab_props hn hAvoid).2.2
  no_ngon := hAvoid.2.1


/-! ## Section C: Hereditary Cyclic Convexity Checker and Missing-Profile Bound -/

/-- Convert a row-width profile `w : Fin H → Fin (W + 1)` to its `H`-element value list. -/
def profileToList {W H : ℕ} (w : Fin H → Fin (W + 1)) : List ℕ :=
  List.ofFn (fun r : Fin H => (w r).1)

/-- Convert a raw natural-number list into a total profile `Fin H → Fin (W + 1)` by clamping at `W`. -/
def listToProfile (W H : ℕ) (ps : List ℕ) : Fin H → Fin (W + 1) :=
  fun r => ⟨min (ps.getD r.1 0) W, Nat.lt_succ_of_le (min_le_right _ _)⟩

def validAntitoneList : Nat → List Nat → Bool
  | _, [] => true
  | prevW, v :: vs => Nat.ble v prevW && validAntitoneList v vs

def validTopFilter (filterTop1 : Bool) (ps : List Nat) : Bool :=
  match filterTop1 with
  | true => !Nat.beq (ps.getLastD 0) 1
  | false => true

def natListEq : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && natListEq xs ys
  | _, _ => false

def natListMem (p : List Nat) : List (List Nat) → Bool
  | [] => false
  | q :: qs => natListEq p q || natListMem p qs

def pairwiseDistinctLists : List (List Nat) → Bool
  | [] => true
  | p :: ps => !natListMem p ps && pairwiseDistinctLists ps

private lemma natListEq_iff : ∀ (xs ys : List ℕ), natListEq xs ys = true ↔ xs = ys
  | [], [] => by simp [natListEq]
  | [], _ :: _ => by simp [natListEq]
  | _ :: _, [] => by simp [natListEq]
  | x :: xs, y :: ys => by
    simp only [natListEq, Bool.and_eq_true, Nat.beq_eq, natListEq_iff xs ys, List.cons.injEq]

private lemma natListMem_iff (p : List ℕ) :
    ∀ (qs : List (List ℕ)), natListMem p qs = true ↔ p ∈ qs
  | [] => by simp [natListMem]
  | q :: qs => by
    simp only [natListMem, Bool.or_eq_true, natListEq_iff, natListMem_iff p qs, List.mem_cons]

private lemma nat_beq_false_iff (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b := by
  cases h : Nat.beq a b
  · simp only [true_iff]
    intro hEq; subst hEq; simp at h
  · simp only [Bool.true_eq_false, false_iff, not_not]
    exact Nat.beq_eq.mp h

lemma pairwiseDistinctLists_nodup :
    ∀ (cyc : List (List ℕ)), pairwiseDistinctLists cyc = true → cyc.Nodup
  | [], _ => List.nodup_nil
  | p :: ps, h => by
    simp only [pairwiseDistinctLists, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hNotMem : p ∉ ps := by
      intro hm
      have := (natListMem_iff p ps).mpr hm
      rw [this] at h; cases h.1
    exact List.Nodup.cons hNotMem (pairwiseDistinctLists_nodup ps h.2)

lemma validAntitoneList_getD_le :
    ∀ (prevW : ℕ) (ps : List ℕ), validAntitoneList prevW ps = true →
      (∀ i < ps.length, ps.getD i 0 ≤ prevW) ∧
      (∀ i j, i ≤ j → j < ps.length → ps.getD j 0 ≤ ps.getD i 0)
  | _, [], _ => ⟨fun _ hi => by simp at hi, fun _ _ _ hj => by simp at hj⟩
  | prevW, v :: vs, h => by
    simp only [validAntitoneList, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨hLeV, hMonoV⟩ := validAntitoneList_getD_le v vs h.2
    refine ⟨?_, ?_⟩
    · intro i hi
      cases i with
      | zero => simp [h.1]
      | succ i' =>
        simp only [List.length_cons] at hi
        exact le_trans (hLeV i' (by omega)) h.1
    · intro i j hij hj
      cases i with
      | zero =>
        cases j with
        | zero => simp
        | succ j' =>
          simp only [List.length_cons] at hj
          simpa using hLeV j' (by omega)
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.length_cons] at hj
          simpa using hMonoV i' j' (by omega) (by omega)

lemma profileToList_length {W H : ℕ} (w : Fin H → Fin (W + 1)) :
    (profileToList w).length = H := by
  simp [profileToList]

lemma profileToList_getD {W H : ℕ} (w : Fin H → Fin (W + 1)) {i : ℕ} (hi : i < H) :
    (profileToList w).getD i 0 = (w ⟨i, hi⟩).1 := by
  unfold profileToList
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hi]

lemma profileToList_listToProfile {W H : ℕ} {ps : List ℕ}
    (hLen : ps.length = H) (hVal : validAntitoneList W ps = true) :
    profileToList (listToProfile W H ps) = ps := by
  have hBds := (validAntitoneList_getD_le W ps hVal).1
  apply List.ext_getElem
  · simp [profileToList, hLen]
  · intro i hi1 hi2
    simp only [profileToList, List.getElem_ofFn, listToProfile]
    have hiH : i < ps.length := by simpa [hLen] using hi2
    have hLeW : ps.getD i 0 ≤ W := hBds i hiH
    rw [min_eq_left hLeW, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiH]
    rfl

lemma listToProfile_mem_antitone {W H : ℕ} {ps : List ℕ}
    (hLen : ps.length = H) (hVal : validAntitoneList W ps = true) :
    listToProfile W H ps ∈ antitoneProfiles W H := by
  obtain ⟨hBds, hMono⟩ := validAntitoneList_getD_le W ps hVal
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro r₁ r₂ hr
  change min (ps.getD r₂.1 0) W ≤ min (ps.getD r₁.1 0) W
  have hr1 : r₁.1 < ps.length := by omega
  have hr2 : r₂.1 < ps.length := by omega
  rw [min_eq_left (hBds r₂.1 hr2), min_eq_left (hBds r₁.1 hr1)]
  exact hMono r₁.1 r₂.1 hr hr2

private lemma getLastD_eq_getD_sub_one :
    ∀ (ps : List ℕ), 0 < ps.length → ps.getLastD 0 = ps.getD (ps.length - 1) 0
  | [], h => by simp at h
  | [x], _ => rfl
  | x :: y :: zs, _ => by
    have hIH := getLastD_eq_getD_sub_one (y :: zs) (by simp)
    simpa [List.getLastD] using hIH

lemma listToProfile_mem_allowedResidual {n : ℕ} (hn : 6 ≤ n) {ps : List ℕ}
    (hLen : ps.length = n - 2) (hVal : validAntitoneList (n - 4) ps = true)
    (hTop : validTopFilter true ps = true) :
    listToProfile (n - 4) (n - 2) ps ∈ allowedResidualProfiles n := by
  have hAnti := listToProfile_mem_antitone hLen hVal
  have hBds := (validAntitoneList_getD_le (n - 4) ps hVal).1
  have hPos : 0 < n - 2 := by omega
  simp only [allowedResidualProfiles, hPos, ↓reduceDIte, Finset.mem_filter]
  refine ⟨hAnti, ?_⟩
  simp only [validTopFilter, Bool.not_eq_true', nat_beq_false_iff] at hTop
  rw [getLastD_eq_getD_sub_one ps (by omega), hLen] at hTop
  have hIdx : n - 2 - 1 = n - 3 := by omega
  rw [hIdx] at hTop
  change min (ps.getD (n - 3) 0) (n - 4) ≠ 1
  rw [min_eq_left (hBds (n - 3) (by omega))]
  exact hTop

/-- Bounding box `(min_a, max_a, min_b, max_b)` of directed difference coordinates between two
row-width profiles. -/
abbrev DiffBox := Nat × Nat × Nat × Nat

/-- Bidirectional pair of bounding boxes `(pairStats p q, pairStats q p)`. -/
abbrev BiBox := Option DiffBox × Option DiffBox

@[inline] def natMin (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => a
  | false => b

@[inline] def natMax (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => b
  | false => a

private lemma natMin_le_left (a b : ℕ) : natMin a b ≤ a := by
  unfold natMin
  cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
    dsimp; omega
  · exact le_rfl

private lemma natMin_le_right (a b : ℕ) : natMin a b ≤ b := by
  unfold natMin
  cases h : Nat.ble a b
  · exact le_rfl
  · exact Nat.ble_eq.mp h

private lemma le_natMax_left (a b : ℕ) : a ≤ natMax a b := by
  unfold natMax
  cases h : Nat.ble a b
  · exact le_rfl
  · exact Nat.ble_eq.mp h

private lemma le_natMax_right (a b : ℕ) : b ≤ natMax a b := by
  unfold natMax
  cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
    dsimp; omega
  · exact le_rfl

def mergeDiffBox : Option DiffBox → DiffBox → Option DiffBox
  | none, d => some d
  | some (a1, a2, b1, b2), (c1, c2, d1, d2) =>
    some (natMin a1 c1, natMax a2 c2, natMin b1 d1, natMax b2 d2)

def pairStatsAux : Nat → List Nat → List Nat → Option DiffBox
  | _, [], _ => none
  | _, _, [] => none
  | rowIdx, u :: us, v :: vs =>
    let tail := pairStatsAux (rowIdx + 1) us vs
    match natLt u v with
    | true => mergeDiffBox tail (u + 1, v, rowIdx + 1, rowIdx + 1)
    | false => tail

def pairStatsList (wu wv : List Nat) : Option DiffBox :=
  pairStatsAux 0 wu wv

def checkOnePerm (wantCup : Bool) : Option DiffBox → Option DiffBox → Option DiffBox → Bool
  | some (mna1, _, mnb1, _), some (_, mxa2, _, mxb2), some _ =>
    match wantCup with
    | true => Nat.ble mxa2 mna1
    | false => Nat.ble mxb2 mnb1
  | _, _, _ => true

def checkTripleBi (ij ik jk : BiBox) : Bool :=
  checkOnePerm true  ij.1 jk.1 ik.1 &&
  checkOnePerm true  jk.1 ik.2 ij.2 &&
  checkOnePerm true  ik.2 ij.1 jk.2 &&
  checkOnePerm false ik.1 jk.2 ij.1 &&
  checkOnePerm false jk.2 ij.2 ik.2 &&
  checkOnePerm false ij.2 ik.1 jk.1

def buildPairRow (p : List Nat) : List (List Nat) → List BiBox
  | [] => []
  | q :: qs => (pairStatsList p q, pairStatsList q p) :: buildPairRow p qs

def buildPairTri : List (List Nat) → List (List BiBox)
  | [] => []
  | p :: ps => buildPairRow p ps :: buildPairTri ps

def checkAlignedTail (ij : BiBox) : List BiBox → List BiBox → Bool
  | ik :: iks, jk :: jks => checkTripleBi ij ik jk && checkAlignedTail ij iks jks
  | _, _ => true

def checkRowVsRest : List BiBox → List (List BiBox) → Bool
  | ij :: iks, jkRow :: restRows =>
    checkAlignedTail ij iks jkRow && checkRowVsRest iks restRows
  | _, _ => true

def checkAllTri : List (List BiBox) → Bool
  | [] => true
  | row :: restRows => checkRowVsRest row restRows && checkAllTri restRows

def validCycleProfiles (W H : Nat) (filterTop1 : Bool) : List (List Nat) → Bool
  | [] => true
  | p :: ps =>
    Nat.beq p.length H && validAntitoneList W p && validTopFilter filterTop1 p &&
    validCycleProfiles W H filterTop1 ps

def validHereditaryCycle (W H : Nat) (filterTop1 : Bool) (cyc : List (List Nat)) : Bool :=
  validCycleProfiles W H filterTop1 cyc &&
  pairwiseDistinctLists cyc &&
  checkAllTri (buildPairTri cyc)

private lemma hered_natLt_iff (a b : ℕ) : natLt a b = true ↔ a < b := by
  unfold natLt
  cases h : Nat.ble b a
  · have h' : ¬ b ≤ a := by intro hle; rw [Nat.ble_eq.mpr hle] at h; cases h
    simp; omega
  · have h' : b ≤ a := Nat.ble_eq.mp h
    simp; omega

private lemma mergeDiffBox_left (box₀ d : DiffBox) :
    ∃ box : DiffBox, mergeDiffBox (some box₀) d = some box ∧
      box.1 ≤ box₀.1 ∧ box₀.2.1 ≤ box.2.1 ∧
      box.2.2.1 ≤ box₀.2.2.1 ∧ box₀.2.2.2 ≤ box.2.2.2 := by
  rcases box₀ with ⟨a1, a2, b1, b2⟩
  rcases d with ⟨c1, c2, d1, d2⟩
  exact ⟨(natMin a1 c1, natMax a2 c2, natMin b1 d1, natMax b2 d2), rfl,
    natMin_le_left _ _, le_natMax_left _ _, natMin_le_left _ _, le_natMax_left _ _⟩

private lemma mergeDiffBox_right (opt : Option DiffBox) (d : DiffBox) :
    ∃ box : DiffBox, mergeDiffBox opt d = some box ∧
      box.1 ≤ d.1 ∧ d.2.1 ≤ box.2.1 ∧
      box.2.2.1 ≤ d.2.2.1 ∧ d.2.2.2 ≤ box.2.2.2 := by
  rcases d with ⟨c1, c2, d1, d2⟩
  cases opt with
  | none => exact ⟨(c1, c2, d1, d2), rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  | some box₀ =>
    rcases box₀ with ⟨a1, a2, b1, b2⟩
    exact ⟨(natMin a1 c1, natMax a2 c2, natMin b1 d1, natMax b2 d2), rfl,
      natMin_le_right _ _, le_natMax_right _ _, natMin_le_right _ _, le_natMax_right _ _⟩

private lemma pairStatsAux_contains :
    ∀ (rowIdx : ℕ) (us vs : List ℕ) (k a : ℕ),
      k < us.length → us.length = vs.length →
      us.getD k 0 < a → a ≤ vs.getD k 0 →
      ∃ box : DiffBox, pairStatsAux rowIdx us vs = some box ∧
        box.1 ≤ a ∧ a ≤ box.2.1 ∧
        box.2.2.1 ≤ rowIdx + k + 1 ∧ rowIdx + k + 1 ≤ box.2.2.2
  | _, [], _, k, _, hk, _, _, _ => by simp at hk
  | _, _ :: _, [], _, _, _, hEq, _, _ => by simp at hEq
  | rowIdx, u :: us, v :: vs, 0, a, _, _, hLt, hLe => by
    simp only [List.getD_cons_zero] at hLt hLe
    have huv : natLt u v = true := (hered_natLt_iff u v).mpr (by omega)
    simp only [pairStatsAux, huv]
    obtain ⟨box, hBox, h1, h2, h3, h4⟩ :=
      mergeDiffBox_right (pairStatsAux (rowIdx + 1) us vs) (u + 1, v, rowIdx + 1, rowIdx + 1)
    dsimp at h1 h2 h3 h4
    exact ⟨box, hBox, by omega, by omega, by omega, by omega⟩
  | rowIdx, u :: us, v :: vs, k + 1, a, hk, hEq, hLt, hLe => by
    simp only [List.length_cons] at hk hEq
    simp only [List.getD_cons_succ] at hLt hLe
    obtain ⟨box₀, hTail, h1, h2, h3, h4⟩ :=
      pairStatsAux_contains (rowIdx + 1) us vs k a (by omega) (by omega) hLt hLe
    simp only [pairStatsAux]
    cases hCmp : natLt u v
    · exact ⟨box₀, hTail, h1, h2, by omega, by omega⟩
    · simp only [hTail]
      obtain ⟨box, hBox, g1, g2, g3, g4⟩ :=
        mergeDiffBox_left box₀ (u + 1, v, rowIdx + 1, rowIdx + 1)
      exact ⟨box, hBox, by omega, by omega, by omega, by omega⟩

private lemma sys_pairStats_of_lt {N n W H : ℕ} {cfg : OrderedPlanarConfig N}
    {U : Finset (Fin H → Fin (W + 1))} (sys : AdmissibleProfileSystem cfg n W H U)
    {x y : Fin N} (hxy : x < y) :
    ∃ box : DiffBox,
      pairStatsList (profileToList (sys.prof x)) (profileToList (sys.prof y)) = some box ∧
      box.1 ≤ sys.aFn x y ∧ sys.aFn x y ≤ box.2.1 ∧
      box.2.2.1 ≤ sys.bFn x y ∧ sys.bFn x y ≤ box.2.2.2 := by
  obtain ⟨_, _, hb1, hbH⟩ := sys.bounds hxy
  have hb : sys.bFn x y - 1 < H := by omega
  obtain ⟨hStepLt, hStepLe⟩ := sys.step hxy hb
  have hLenX := profileToList_length (sys.prof x)
  have hLenY := profileToList_length (sys.prof y)
  have hGetX := profileToList_getD (sys.prof x) hb
  have hGetY := profileToList_getD (sys.prof y) hb
  obtain ⟨box, hBox, h1, h2, h3, h4⟩ :=
    pairStatsAux_contains 0 (profileToList (sys.prof x)) (profileToList (sys.prof y))
      (sys.bFn x y - 1) (sys.aFn x y)
      (by omega) (by omega) (by rw [hGetX]; exact hStepLt) (by rw [hGetY]; exact hStepLe)
  exact ⟨box, hBox, h1, h2, by omega, by omega⟩

private lemma checkOnePerm_cup_of_lt {N n W H : ℕ} {cfg : OrderedPlanarConfig N}
    {U : Finset (Fin H → Fin (W + 1))} (sys : AdmissibleProfileSystem cfg n W H U)
    {x y z : Fin N} (hxy : x < y) (hyz : y < z)
    (hChk : checkOnePerm true
      (pairStatsList (profileToList (sys.prof x)) (profileToList (sys.prof y)))
      (pairStatsList (profileToList (sys.prof y)) (profileToList (sys.prof z)))
      (pairStatsList (profileToList (sys.prof x)) (profileToList (sys.prof z))) = true) :
    0 < orient (cfg.pts x) (cfg.pts y) (cfg.pts z) := by
  obtain ⟨b1, hb1, ha1Lo, _, _, _⟩ := sys_pairStats_of_lt sys hxy
  obtain ⟨b2, hb2, _, ha2Hi, _, _⟩ := sys_pairStats_of_lt sys hyz
  obtain ⟨b3, hb3, _, _, _, _⟩ := sys_pairStats_of_lt sys (lt_trans hxy hyz)
  rw [hb1, hb2, hb3] at hChk
  rcases b1 with ⟨mna1, mxa1, mnb1, mxb1⟩
  rcases b2 with ⟨mna2, mxa2, mnb2, mxb2⟩
  simp only [checkOnePerm, Nat.ble_eq] at hChk
  rcases cfg.cupTriple_or_capTriple hxy hyz with hCup | hCap
  · exact hCup.2.2
  · have hGrow := sys.cap_grow hCap
    dsimp at ha1Lo ha2Hi
    omega

private lemma checkOnePerm_cap_of_lt {N n W H : ℕ} {cfg : OrderedPlanarConfig N}
    {U : Finset (Fin H → Fin (W + 1))} (sys : AdmissibleProfileSystem cfg n W H U)
    {x y z : Fin N} (hxy : x < y) (hyz : y < z)
    (hChk : checkOnePerm false
      (pairStatsList (profileToList (sys.prof x)) (profileToList (sys.prof y)))
      (pairStatsList (profileToList (sys.prof y)) (profileToList (sys.prof z)))
      (pairStatsList (profileToList (sys.prof x)) (profileToList (sys.prof z))) = true) :
    orient (cfg.pts x) (cfg.pts y) (cfg.pts z) < 0 := by
  obtain ⟨b1, hb1, _, _, hb1Lo, _⟩ := sys_pairStats_of_lt sys hxy
  obtain ⟨b2, hb2, _, _, _, hb2Hi⟩ := sys_pairStats_of_lt sys hyz
  obtain ⟨b3, hb3, _, _, _, _⟩ := sys_pairStats_of_lt sys (lt_trans hxy hyz)
  rw [hb1, hb2, hb3] at hChk
  rcases b1 with ⟨mna1, mxa1, mnb1, mxb1⟩
  rcases b2 with ⟨mna2, mxa2, mnb2, mxb2⟩
  simp only [checkOnePerm, Nat.ble_eq] at hChk
  rcases cfg.cupTriple_or_capTriple hxy hyz with hCup | hCap
  · have hGrow := sys.cup_grow hCup
    dsimp at hb1Lo hb2Hi
    omega
  · exact hCap.2.2

private lemma triple_ccw_of_checkTripleBi {N n W H : ℕ} {cfg : OrderedPlanarConfig N}
    {U : Finset (Fin H → Fin (W + 1))} (sys : AdmissibleProfileSystem cfg n W H U)
    {u v w : Fin N} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hTri : checkTripleBi
      (pairStatsList (profileToList (sys.prof u)) (profileToList (sys.prof v)),
       pairStatsList (profileToList (sys.prof v)) (profileToList (sys.prof u)))
      (pairStatsList (profileToList (sys.prof u)) (profileToList (sys.prof w)),
       pairStatsList (profileToList (sys.prof w)) (profileToList (sys.prof u)))
      (pairStatsList (profileToList (sys.prof v)) (profileToList (sys.prof w)),
       pairStatsList (profileToList (sys.prof w)) (profileToList (sys.prof v))) = true) :
    0 < orient (cfg.pts u) (cfg.pts v) (cfg.pts w) := by
  simp only [checkTripleBi, Bool.and_eq_true] at hTri
  rcases hTri with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  rcases lt_trichotomy u v with huvLt | rfl | hvuLt
  · rcases lt_trichotomy v w with hvwLt | rfl | hwvLt
    · exact checkOnePerm_cup_of_lt sys huvLt hvwLt h1
    · exact absurd rfl hvw
    · rcases lt_trichotomy u w with huwLt | rfl | hwuLt
      · have hNeg := checkOnePerm_cap_of_lt sys huwLt hwvLt h4
        rw [orient_swap_right] at hNeg; linarith
      · exact absurd rfl huw
      · have hPos := checkOnePerm_cup_of_lt sys hwuLt huvLt h3
        have hEq : orient (cfg.pts u) (cfg.pts v) (cfg.pts w) =
            orient (cfg.pts w) (cfg.pts u) (cfg.pts v) := by unfold orient; ring
        linarith
  · exact absurd rfl huv
  · rcases lt_trichotomy u w with huwLt | rfl | hwuLt
    · have hNeg := checkOnePerm_cap_of_lt sys hvuLt huwLt h6
      rw [orient_swap_left] at hNeg; linarith
    · exact absurd rfl huw
    · rcases lt_trichotomy v w with hvwLt | rfl | hwvLt
      · have hPos := checkOnePerm_cup_of_lt sys hvwLt hwuLt h2
        rw [orient_cyclic] at hPos; exact hPos
      · exact absurd rfl hvw
      · have hNeg := checkOnePerm_cap_of_lt sys hwvLt hvuLt h5
        have hEq : orient (cfg.pts u) (cfg.pts v) (cfg.pts w) =
            -orient (cfg.pts w) (cfg.pts v) (cfg.pts u) := by unfold orient; ring
        linarith

private lemma checkAlignedTail_sound (p q : List ℕ) :
    ∀ (rs : List (List ℕ)),
      checkAlignedTail (pairStatsList p q, pairStatsList q p)
        (buildPairRow p rs) (buildPairRow q rs) = true →
      ∀ k < rs.length,
        checkTripleBi (pairStatsList p q, pairStatsList q p)
          (pairStatsList p (rs.getD k []), pairStatsList (rs.getD k []) p)
          (pairStatsList q (rs.getD k []), pairStatsList (rs.getD k []) q) = true
  | [], _, k, hk => by simp at hk
  | r :: rs, h, 0, _ => by
    simp only [buildPairRow, checkAlignedTail, Bool.and_eq_true] at h
    simpa using h.1
  | r :: rs, h, k + 1, hk => by
    simp only [buildPairRow, checkAlignedTail, Bool.and_eq_true] at h
    simp only [List.length_cons] at hk
    simpa using checkAlignedTail_sound p q rs h.2 k (by omega)

private lemma checkRowVsRest_sound (p : List ℕ) :
    ∀ (qs : List (List ℕ)),
      checkRowVsRest (buildPairRow p qs) (buildPairTri qs) = true →
      ∀ j k, j < k → k < qs.length →
        checkTripleBi
          (pairStatsList p (qs.getD j []), pairStatsList (qs.getD j []) p)
          (pairStatsList p (qs.getD k []), pairStatsList (qs.getD k []) p)
          (pairStatsList (qs.getD j []) (qs.getD k []),
           pairStatsList (qs.getD k []) (qs.getD j [])) = true
  | [], _, _, _, _, hk => by simp at hk
  | q :: qs, h, 0, k + 1, _, hk => by
    simp only [buildPairRow, buildPairTri, checkRowVsRest, Bool.and_eq_true] at h
    simp only [List.length_cons] at hk
    simpa using checkAlignedTail_sound p q qs h.1 k (by omega)
  | _ :: _, _, 0, 0, hjk, _ => by omega
  | _ :: _, _, _ + 1, 0, hjk, _ => by omega
  | q :: qs, h, j + 1, k + 1, hjk, hk => by
    simp only [buildPairRow, buildPairTri, checkRowVsRest, Bool.and_eq_true] at h
    simp only [List.length_cons] at hk
    simpa using checkRowVsRest_sound p qs h.2 j k (by omega) (by omega)

private lemma checkAllTri_sound :
    ∀ (cyc : List (List ℕ)),
      checkAllTri (buildPairTri cyc) = true →
      ∀ i j k, i < j → j < k → k < cyc.length →
        checkTripleBi
          (pairStatsList (cyc.getD i []) (cyc.getD j []),
           pairStatsList (cyc.getD j []) (cyc.getD i []))
          (pairStatsList (cyc.getD i []) (cyc.getD k []),
           pairStatsList (cyc.getD k []) (cyc.getD i []))
          (pairStatsList (cyc.getD j []) (cyc.getD k []),
           pairStatsList (cyc.getD k []) (cyc.getD j [])) = true
  | [], _, _, _, _, _, _, hk => by simp at hk
  | p :: ps, h, 0, j + 1, k + 1, _, hjk, hk => by
    simp only [buildPairTri, checkAllTri, Bool.and_eq_true] at h
    simp only [List.length_cons] at hk
    simpa using checkRowVsRest_sound p ps h.1 j k (by omega) (by omega)
  | _ :: _, _, 0, 0, _, hij, _, _ => by omega
  | _ :: _, _, 0, _ + 1, 0, _, hjk, _ => by omega
  | _ :: _, _, _ + 1, 0, _, hij, _, _ => by omega
  | _ :: _, _, _ + 1, _ + 1, 0, _, hjk, _ => by omega
  | _ :: ps, h, i + 1, j + 1, k + 1, hij, hjk, hk => by
    simp only [buildPairTri, checkAllTri, Bool.and_eq_true] at h
    simp only [List.length_cons] at hk
    simpa using checkAllTri_sound ps h.2 i j k (by omega) (by omega) (by omega)

private lemma validCycleProfiles_mem {W H : ℕ} {flt : Bool} :
    ∀ (cyc : List (List ℕ)), validCycleProfiles W H flt cyc = true →
      ∀ p ∈ cyc, p.length = H ∧ validAntitoneList W p = true ∧ validTopFilter flt p = true
  | [], _, _, hp => nomatch hp
  | q :: qs, h, p, hp => by
    simp only [validCycleProfiles, Bool.and_eq_true, Nat.beq_eq] at h
    rcases List.mem_cons.mp hp with rfl | hTail
    · exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
    · exact validCycleProfiles_mem qs h.2 p hTail

private lemma exists_owner_fn {α β : Type*} (prof : α → β) {k : ℕ} (target : Fin k → β)
    (h : ∀ a : Fin k, ∃ v : α, prof v = target a) :
    ∃ g : Fin k → α, ∀ a : Fin k, prof (g a) = target a :=
  ⟨fun a => Classical.choose (h a), fun a => Classical.choose_spec (h a)⟩

/-- Convert a cycle profile list into its profile `Finset` in `Fin H → Fin (W + 1)`. -/
def cycleProfileFinset (W H : ℕ) (cyc : List (List ℕ)) :
    Finset (Fin H → Fin (W + 1)) :=
  (cyc.map (listToProfile W H)).toFinset

/-- **Hereditary Cyclic Convexity Missing-Profile Bound**:
For any `AdmissibleProfileSystem cfg n W H U` (`n ≥ 3`) and any validated hereditary convex cycle
`cyc` whose converted profiles lie in `U`, at most `n - 1` states of `cycleProfileFinset W H cyc`
can be occupied, forcing at least `cyc.length - (n - 1)` missing profiles in
`(U \ Finset.univ.image sys.prof) ∩ cycleProfileFinset W H cyc`. -/
theorem hereditary_cycle_missing_ge {N n W H : ℕ} (hn : 3 ≤ n)
    {cfg : OrderedPlanarConfig N} {U : Finset (Fin H → Fin (W + 1))}
    (sys : AdmissibleProfileSystem cfg n W H U)
    {flt : Bool} {cyc : List (List ℕ)}
    (hValid : validHereditaryCycle W H flt cyc = true)
    (hSubU : ∀ p ∈ cyc, listToProfile W H p ∈ U) :
    cyc.length - (n - 1) ≤
      ((U \ Finset.univ.image sys.prof) ∩ cycleProfileFinset W H cyc).card := by
  simp only [validHereditaryCycle, Bool.and_eq_true] at hValid
  rcases hValid with ⟨⟨hProfs, hDist⟩, hTriAll⟩
  have hEach := validCycleProfiles_mem cyc hProfs
  have hNodup : cyc.Nodup := pairwiseDistinctLists_nodup cyc hDist
  let occ := Finset.univ.image sys.prof
  let C := cycleProfileFinset W H cyc
  have hCSubU : C ⊆ U := by
    intro w hw
    simp only [C, cycleProfileFinset, List.mem_toFinset, List.mem_map] at hw
    rcases hw with ⟨p, hp, rfl⟩
    exact hSubU p hp
  have hMapNodup : (cyc.map (listToProfile W H)).Nodup := by
    refine hNodup.map_on ?_
    intro p₁ hp₁ p₂ hp₂ hEq
    have h1 := profileToList_listToProfile (hEach p₁ hp₁).1 (hEach p₁ hp₁).2.1
    have h2 := profileToList_listToProfile (hEach p₂ hp₂).1 (hEach p₂ hp₂).2.1
    rw [← h1, ← h2, hEq]
  have hCCard : C.card = cyc.length := by
    simp only [C, cycleProfileFinset]
    rw [List.toFinset_card_of_nodup hMapNodup, List.length_map]
  let wOf : Fin cyc.length → (Fin H → Fin (W + 1)) :=
    fun i => listToProfile W H (cyc.get i)
  have hwOfList : ∀ i : Fin cyc.length, profileToList (wOf i) = cyc.getD i.1 [] := by
    intro i
    have hiMem : cyc.get i ∈ cyc := List.get_mem cyc i
    have hEqGetD : cyc.getD i.1 [] = cyc.get i := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
      rfl
    rw [hEqGetD]
    exact profileToList_listToProfile (hEach _ hiMem).1 (hEach _ hiMem).2.1
  have hwOfInj : Function.Injective wOf := by
    intro i j hEq
    have h1 := hwOfList i
    have h2 := hwOfList j
    have hEqGet : cyc.get i = cyc.get j := by
      have hiD : cyc.getD i.1 [] = cyc.get i := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]; rfl
      have hjD : cyc.getD j.1 [] = cyc.get j := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2]; rfl
      rw [← hiD, ← hjD, ← h1, ← h2, hEq]
    exact (List.Nodup.get_inj_iff hNodup).mp hEqGet
  let I : Finset (Fin cyc.length) := Finset.univ.filter (fun i => wOf i ∈ occ)
  have hImgI : I.image wOf = C ∩ occ := by
    ext w
    simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_inter, C, cycleProfileFinset, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨i, hiOcc, rfl⟩
      exact ⟨⟨cyc.get i, List.get_mem cyc i, rfl⟩, hiOcc⟩
    · rintro ⟨⟨p, hp, rfl⟩, hOcc⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
      exact ⟨i, hOcc, rfl⟩
  have hICard : I.card = (C ∩ occ).card := by
    rw [← hImgI, Finset.card_image_of_injective _ hwOfInj]
  have hOccBound : (C ∩ occ).card ≤ n - 1 := by
    by_contra hNotLe
    have hkGeN : n ≤ I.card := by omega
    have hk3 : 3 ≤ I.card := le_trans hn hkGeN
    let emb : Fin I.card ↪o Fin cyc.length := I.orderEmbOfFin rfl
    have hEmbOcc : ∀ a : Fin I.card, ∃ v : Fin N, sys.prof v = wOf (emb a) := by
      intro a
      have hMemI : emb a ∈ I := Finset.orderEmbOfFin_mem I rfl a
      have hMemOcc : wOf (emb a) ∈ occ := (Finset.mem_filter.mp hMemI).2
      rcases Finset.mem_image.mp hMemOcc with ⟨v, _, hv⟩
      exact ⟨v, hv⟩
    obtain ⟨g, hg⟩ := exists_owner_fn sys.prof (fun a => wOf (emb a)) hEmbOcc
    have hgInj : Function.Injective g := by
      intro a b hEq
      have hProfEq : wOf (emb a) = wOf (emb b) := by rw [← hg a, ← hg b, hEq]
      exact emb.injective (hwOfInj hProfEq)
    let f : Fin I.card → Point := fun a => cfg.pts (g a)
    have hCCW : ∀ a b c : Fin I.card, a < b → b < c → 0 < orient (f a) (f b) (f c) := by
      intro a b c hab hbc
      have hac : a < c := lt_trans hab hbc
      have hij : (emb a).1 < (emb b).1 := emb.strictMono hab
      have hjk : (emb b).1 < (emb c).1 := emb.strictMono hbc
      have hTri := checkAllTri_sound cyc hTriAll (emb a).1 (emb b).1 (emb c).1
        hij hjk (emb c).2
      rw [← hwOfList (emb a), ← hwOfList (emb b), ← hwOfList (emb c),
          ← hg a, ← hg b, ← hg c] at hTri
      exact triple_ccw_of_checkTripleBi sys
        (fun h => (ne_of_lt hab) (hgInj h))
        (fun h => (ne_of_lt hbc) (hgInj h))
        (fun h => (ne_of_lt hac) (hgInj h))
        hTri
    obtain ⟨hInjF, hConvS⟩ := cyclic_ccw_inConvexPosition hk3 f hCCW
    let S : Finset Point := Finset.univ.image f
    have hSCard : S.card = I.card := by
      rw [Finset.card_image_of_injective _ hInjF, Finset.card_univ, Fintype.card_fin]
    have hSSub : S ⊆ cfg.pointFinset := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩
      exact Finset.mem_image_of_mem cfg.pts (Finset.mem_univ (g a))
    obtain ⟨S', hS'Sub, hS'Card⟩ :=
      Finset.exists_subset_card_eq (show n ≤ S.card by rw [hSCard]; exact hkGeN)
    exact sys.no_ngon ⟨S', le_trans hS'Sub hSSub, hS'Card, inConvexPosition_subset hS'Sub hConvS⟩
  have hSdiffEq : C \ occ = (U \ occ) ∩ C := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨hCSubU h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
  have hSplit : C.card = (C ∩ occ).card + (C \ occ).card := by
    rw [Finset.card_inter_add_card_sdiff]
  rw [← hSdiffEq]
  omega

/-! ## Section D: Polymorphic `PascalTrie` Combined Cycle + `4`-Cap Block Dual LP Verifier -/

def rowTripleColVal (t : RowTriple) (c : Fin 3) : ℕ :=
  if c.1 = 0 then t.1 else if c.1 = 1 then t.2.1 else t.2.2

private lemma hered_fin3_val_cases (c : Fin 3) : c.1 = 0 ∨ c.1 = 1 ∨ c.1 = 2 := by
  have := c.2; omega

private lemma hered_validRowTriple_iff (maxW : ℕ) (t : RowTriple) :
    validRowTriple maxW t = true ↔ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 ≤ maxW := by
  simp only [validRowTriple, Bool.and_eq_true, hered_natLt_iff, Nat.ble_eq, and_assoc]

private lemma hered_validTopTriple_iff (t : RowTriple) :
    validTopTriple t = true ↔ t.1 ≠ 1 ∧ t.2.1 ≠ 1 ∧ t.2.2 ≠ 1 := by
  simp only [validTopTriple, Bool.and_eq_true, Bool.not_eq_true', nat_beq_false_iff,
    and_assoc]

private lemma hered_validRowStep_iff (t1 t2 : RowTriple) :
    validRowStep t1 t2 = true ↔
      t2.1 ≤ t1.1 ∧ t2.2.1 ≤ t1.2.1 ∧ t2.2.2 ≤ t1.2.2 ∧
      t2.2.1 ≤ t1.1 + 1 ∧ t2.2.2 ≤ t1.2.1 + 1 := by
  simp only [validRowStep, Bool.and_eq_true, Nat.ble_eq, and_assoc]

private lemma validBlockRows_get (maxW : ℕ) :
    ∀ (rows : List RowTriple), validBlockRows maxW rows = true →
      ∀ i < rows.length, validRowTriple maxW (rows.getD i (0, 0, 0)) = true
  | [], h, _, _ => by simp [validBlockRows] at h
  | [t], h, 0, _ => by
    simp only [validBlockRows, Bool.and_eq_true] at h
    simpa using h.1
  | [_], _, _ + 1, hi => by simp at hi
  | t1 :: t2 :: rest, h, 0, _ => by
    simp only [validBlockRows, Bool.and_eq_true] at h
    simpa using h.1.1
  | t1 :: t2 :: rest, h, i + 1, hi => by
    simp only [validBlockRows, Bool.and_eq_true] at h
    simp only [List.length_cons] at hi
    simpa using validBlockRows_get maxW (t2 :: rest) h.2 i (by simp only [List.length_cons]; omega)

private lemma validBlockRows_last_top (maxW : ℕ) :
    ∀ (rows : List RowTriple), validBlockRows maxW rows = true →
      validTopTriple (rows.getD (rows.length - 1) (0, 0, 0)) = true
  | [], h => by simp [validBlockRows] at h
  | [t], h => by
    simp only [validBlockRows, Bool.and_eq_true] at h
    simpa using h.2
  | t1 :: t2 :: rest, h => by
    simp only [validBlockRows, Bool.and_eq_true] at h
    have hIH := validBlockRows_last_top maxW (t2 :: rest) h.2
    simpa [List.length_cons] using hIH

private lemma validBlockRows_adj (maxW : ℕ) :
    ∀ (rows : List RowTriple), validBlockRows maxW rows = true →
      ∀ i, i + 1 < rows.length →
        validRowStep (rows.getD i (0, 0, 0)) (rows.getD (i + 1) (0, 0, 0)) = true
  | [], h, _, _ => by simp [validBlockRows] at h
  | [_], _, i, hi => by simp at hi
  | t1 :: t2 :: rest, h, 0, _ => by
    simp only [validBlockRows, Bool.and_eq_true] at h
    simpa using h.1.2
  | t1 :: t2 :: rest, h, i + 1, hi => by
    simp only [validBlockRows, Bool.and_eq_true] at h
    simp only [List.length_cons] at hi
    simpa using validBlockRows_adj maxW (t2 :: rest) h.2 i (by simp only [List.length_cons]; omega)

private lemma validBlockRows_antitone_steps {maxW : ℕ} {rows : List RowTriple}
    (hVal : validBlockRows maxW rows = true) (c : Fin 3) :
    ∀ (d i : ℕ), i + d < rows.length →
      rowTripleColVal (rows.getD (i + d) (0, 0, 0)) c ≤
        rowTripleColVal (rows.getD i (0, 0, 0)) c
  | 0, _, _ => le_rfl
  | d + 1, i, hLt => by
    have hIH := validBlockRows_antitone_steps hVal c d i (by omega)
    have hStep := (hered_validRowStep_iff _ _).mp
      (validBlockRows_adj maxW rows hVal (i + d) (by omega))
    have hOne : rowTripleColVal (rows.getD (i + d + 1) (0, 0, 0)) c ≤
        rowTripleColVal (rows.getD (i + d) (0, 0, 0)) c := by
      rcases hered_fin3_val_cases c with hc | hc | hc <;>
        simp only [rowTripleColVal, hc, ↓reduceIte,
          (by decide : (1 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1)] <;>
        omega
    exact le_trans (by simpa [Nat.add_assoc] using hOne) hIH

/-- Construct a `ValidBlockThresholdMap n` (`n ≥ 7`) from any validated `(n - 2)`-row triple list. -/
def genThresholdMapOfRows {n : ℕ} (hn : 7 ≤ n) (rows : List RowTriple)
    (hLen : rows.length = n - 2) (hVal : validBlockRows (n - 4) rows = true) :
    ValidBlockThresholdMap n where
  val r c := rowTripleColVal (rows.getD r.1 (0, 0, 0)) c
  strict_row r := by
    have hT := (hered_validRowTriple_iff (n - 4) _).mp
      (validBlockRows_get (n - 4) rows hVal r.1 (by omega))
    simp only [rowTripleColVal, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
      (by decide : (1 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1)]
    exact hT
  top_ne_one r c hr := by
    have hTop := (hered_validTopTriple_iff _).mp (validBlockRows_last_top (n - 4) rows hVal)
    have hIdx : rows.length - 1 = r.1 := by omega
    rw [hIdx] at hTop
    rcases hered_fin3_val_cases c with hc | hc | hc <;>
      simp only [rowTripleColVal, hc, ↓reduceIte,
        (by decide : (1 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1)] <;>
      omega
  antitone_row r₁ r₂ c hr := by
    have hrVal : r₁.1 ≤ r₂.1 := hr
    have hEq : r₁.1 + (r₂.1 - r₁.1) = r₂.1 := by omega
    have hStep := validBlockRows_antitone_steps hVal c (r₂.1 - r₁.1) r₁.1 (by omega)
    rwa [hEq] at hStep
  cross_step r₁ r₂ hr := by
    have hrLt : r₁.1 < r₂.1 := hr
    have hAdj := (hered_validRowStep_iff _ _).mp
      (validBlockRows_adj (n - 4) rows hVal r₁.1 (by omega))
    have hEq : (r₁.1 + 1) + (r₂.1 - (r₁.1 + 1)) = r₂.1 := by omega
    have hA1 := validBlockRows_antitone_steps hVal 1 (r₂.1 - (r₁.1 + 1)) (r₁.1 + 1) (by omega)
    have hA2 := validBlockRows_antitone_steps hVal 2 (r₂.1 - (r₁.1 + 1)) (r₁.1 + 1) (by omega)
    rw [hEq] at hA1 hA2
    simp only [rowTripleColVal, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
      (by decide : (1 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1)] at hA1 hA2 ⊢
    omega

private lemma validBlockRows_strict (maxW : ℕ) :
    ∀ (rows : List RowTriple), validBlockRows maxW rows = true →
      ∀ t ∈ rows, t.1 < t.2.1 ∧ t.2.1 < t.2.2
  | [], h => by simp [validBlockRows] at h
  | [t], h => by
    simp only [validBlockRows, Bool.and_eq_true, hered_validRowTriple_iff] at h
    intro x hx; simp at hx; subst hx; exact ⟨h.1.1, h.1.2.1⟩
  | t1 :: t2 :: rest, h => by
    simp only [validBlockRows, Bool.and_eq_true, hered_validRowTriple_iff] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hTail
    · exact ⟨h.1.1.1, h.1.1.2.1⟩
    · exact validBlockRows_strict maxW (t2 :: rest) h.2 x hTail

def HeredMatchesAntitoneTail : ℕ → List RowTriple → List ℕ → Prop
  | _, [], [] => True
  | maxC, (a, b, c) :: ts, v :: vs =>
    (2 ≤ maxC ∧ v = c ∧ HeredMatchesAntitoneTail 2 ts vs) ∨
    (1 ≤ maxC ∧ v = b ∧ HeredMatchesAntitoneTail 1 ts vs) ∨
    (v = a ∧ HeredMatchesAntitoneTail 0 ts vs)
  | _, _, _ => False

private lemma hered_step_match_one_row (maxC : ℕ) (t : RowTriple) (c : Fin 3)
    (hc : c.1 ≤ maxC) {ts : List RowTriple} {vs : List ℕ}
    (hTail : HeredMatchesAntitoneTail c.1 ts vs) :
    HeredMatchesAntitoneTail maxC (t :: ts) (rowTripleColVal t c :: vs) := by
  rcases t with ⟨a, b, d⟩
  rcases hered_fin3_val_cases c with h0 | h1 | h2
  · right; right
    exact ⟨by simp [rowTripleColVal, h0], by simpa [h0] using hTail⟩
  · right; left
    exact ⟨by omega, by simp [rowTripleColVal, h1], by simpa [h1] using hTail⟩
  · left
    exact ⟨by omega, by simp [rowTripleColVal, h2], by simpa [h2] using hTail⟩

private lemma drop_eq_cons_getD {α : Type*} (d : α) (xs : List α) {i : ℕ} (hi : i < xs.length) :
    xs.drop i = xs.getD i d :: xs.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

private lemma heredMatches_drop_aux {H : ℕ} (rows : List RowTriple) (hLen : rows.length = H)
    (u : Fin H → Fin 3) (huAnti : ∀ r₁ r₂ : Fin H, r₁ ≤ r₂ → u r₂ ≤ u r₁) :
    ∀ (ts : List RowTriple) (startIdx maxC : ℕ),
      rows.drop startIdx = ts →
      startIdx + ts.length = H →
      (∀ hLt : startIdx < H, (u ⟨startIdx, hLt⟩).1 ≤ maxC) →
      HeredMatchesAntitoneTail maxC ts
        ((List.ofFn (fun r : Fin H => rowTripleColVal (rows.getD r.1 (0, 0, 0)) (u r))).drop
          startIdx)
  | [], startIdx, maxC, _, hSum, _ => by
    have hEq : startIdx = H := by simpa using hSum
    subst hEq
    have hNil :
        (List.ofFn (fun r : Fin startIdx =>
          rowTripleColVal (rows.getD r.1 (0, 0, 0)) (u r))).drop startIdx = [] :=
      List.drop_eq_nil_of_le (by simp)
    rw [hNil]
    trivial
  | t :: ts', startIdx, maxC, hDropRows, hSum, hHeadLe => by
    have hLt : startIdx < H := by simp at hSum; omega
    have hRowsDrop := drop_eq_cons_getD (0, 0, 0) rows (by omega : startIdx < rows.length)
    rw [hDropRows] at hRowsDrop
    have htEq : rows.getD startIdx (0, 0, 0) = t := (List.cons.inj hRowsDrop).1.symm
    have hTailRows : rows.drop (startIdx + 1) = ts' := (List.cons.inj hRowsDrop).2.symm
    let outList := List.ofFn (fun r : Fin H => rowTripleColVal (rows.getD r.1 (0, 0, 0)) (u r))
    have hOutLen : outList.length = H := by simp [outList]
    have hOutDrop := drop_eq_cons_getD 0 outList (by omega : startIdx < outList.length)
    have hOutGet : outList.getD startIdx 0 = rowTripleColVal t (u ⟨startIdx, hLt⟩) := by
      simp only [outList]
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp only [hLt, ↓reduceDIte, Option.getD_some]
      rw [htEq]
    rw [hOutGet] at hOutDrop
    change HeredMatchesAntitoneTail maxC (t :: ts') (outList.drop startIdx)
    rw [hOutDrop]
    refine hered_step_match_one_row maxC t (u ⟨startIdx, hLt⟩) (hHeadLe hLt) ?_
    refine heredMatches_drop_aux rows hLen u huAnti ts' (startIdx + 1) (u ⟨startIdx, hLt⟩).1
      hTailRows (by simp at hSum; omega) ?_
    intro hLtNext
    exact huAnti ⟨startIdx, hLt⟩ ⟨startIdx + 1, hLtNext⟩ (show startIdx ≤ startIdx + 1 by omega)

lemma heredMatches_of_mem_genBlockImage {n : ℕ} (hn : 7 ≤ n) (rows : List RowTriple)
    (hLen : rows.length = n - 2) (hVal : validBlockRows (n - 4) rows = true)
    {w : Fin (n - 2) → Fin (n - 4 + 1)}
    (hw : w ∈ genBlockImage (genThresholdMapOfRows hn rows hLen hVal)) :
    HeredMatchesAntitoneTail 2 rows (profileToList w) := by
  rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
  have huAnti := (Finset.mem_filter.mp hu).2
  have hMain := heredMatches_drop_aux rows hLen u huAnti rows 0 2 (by simp) (by simpa using hLen)
    (fun hLt => by have := (u ⟨0, hLt⟩).2; omega)
  simpa [profileToList, genBlockProfileMap, genThresholdMapOfRows] using hMain

def HeredAntitoneVals : ℕ → List ℕ → Prop
  | _, [] => True
  | prevW, v :: vs => v ≤ prevW ∧ HeredAntitoneVals v vs

lemma heredAntitoneVals_of_validAntitoneList :
    ∀ (prevW : ℕ) (vs : List ℕ),
      validAntitoneList prevW vs = true → HeredAntitoneVals prevW vs
  | _, [], _ => trivial
  | prevW, v :: vs, h => by
    simp only [validAntitoneList, Bool.and_eq_true, Nat.ble_eq] at h
    exact ⟨h.1, heredAntitoneVals_of_validAntitoneList v vs h.2⟩

lemma profileToList_heredAntitone {W H : ℕ} {w : Fin H → Fin (W + 1)}
    (hw : w ∈ antitoneProfiles W H) :
    HeredAntitoneVals W (profileToList w) := by
  have hwAnti := (Finset.mem_filter.mp hw).2
  suffices hValid : validAntitoneList W (profileToList w) = true from
    heredAntitoneVals_of_validAntitoneList W _ hValid
  have hAux : ∀ (ts : List ℕ) (startIdx prevW : ℕ),
      (profileToList w).drop startIdx = ts →
      startIdx + ts.length = H →
      (∀ hLt : startIdx < H, (w ⟨startIdx, hLt⟩).1 ≤ prevW) →
      validAntitoneList prevW ts = true := by
    intro ts
    induction ts with
    | nil => intros; rfl
    | cons v ts' ih =>
      intro startIdx prevW hDrop hSum hLe
      have hLt : startIdx < H := by simp at hSum; omega
      have hPLen : (profileToList w).length = H := profileToList_length w
      have hDropEq := drop_eq_cons_getD 0 (profileToList w) (by omega : startIdx < (profileToList w).length)
      rw [hDrop] at hDropEq
      have hvEq : v = (w ⟨startIdx, hLt⟩).1 := by
        have h1 := (List.cons.inj hDropEq).1.symm
        rw [profileToList_getD w hLt] at h1
        exact h1.symm
      have hTailDrop : (profileToList w).drop (startIdx + 1) = ts' :=
        (List.cons.inj hDropEq).2.symm
      simp only [validAntitoneList, Bool.and_eq_true, Nat.ble_eq]
      refine ⟨by rw [hvEq]; exact hLe hLt, ih (startIdx + 1) v hTailDrop (by simp at hSum; omega) ?_⟩
      intro hLtNext
      rw [hvEq]
      exact hwAnti ⟨startIdx, hLt⟩ ⟨startIdx + 1, hLtNext⟩ (show startIdx ≤ startIdx + 1 by omega)
  exact hAux (profileToList w) 0 W (by simp) (by simp [profileToList])
    (fun hLt => by have := (w ⟨0, hLt⟩).2; omega)

def HeredWellFormedTrie : ℕ → ℕ → PascalTrie → Prop
  | 0, _, .leaf _ => True
  | r + 1, 0, .onlyZero sub => HeredWellFormedTrie r 0 sub
  | r + 1, w + 1, .split w' pickTop dropTop =>
      w' = w ∧ HeredWellFormedTrie r (w + 1) pickTop ∧ HeredWellFormedTrie (r + 1) w dropTop
  | _, _, _ => False

def evalHeredPascalTrie : PascalTrie → List ℕ → ℕ
  | .leaf cov, [] => cov
  | .onlyZero sub, _ :: vs => evalHeredPascalTrie sub vs
  | .split w pickTop dropTop, v :: vs =>
    if v = w + 1 then evalHeredPascalTrie pickTop vs
    else evalHeredPascalTrie dropTop (v :: vs)
  | _, _ => 0
termination_by structural tr => tr

private lemma hered_zeroPascalTrie_spec :
    ∀ (b r prevW : ℕ), r + prevW ≤ b →
      HeredWellFormedTrie r prevW (zeroPascalTrie b r prevW) ∧
      ∀ vs : List ℕ, evalHeredPascalTrie (zeroPascalTrie b r prevW) vs = 0
  | 0, r, prevW, hLe => by
    have hr0 : r = 0 := by omega
    subst hr0
    refine ⟨trivial, fun vs => ?_⟩
    cases vs <;> rfl
  | _ + 1, 0, _, _ => ⟨trivial, fun vs => by cases vs <;> rfl⟩
  | b + 1, r + 1, 0, hLe => by
    obtain ⟨hWF, hZ⟩ := hered_zeroPascalTrie_spec b r 0 (by omega)
    refine ⟨hWF, fun vs => ?_⟩
    cases vs with
    | nil => rfl
    | cons _ vs' => exact hZ vs'
  | b + 1, r + 1, w + 1, hLe => by
    obtain ⟨hWFP, hZP⟩ := hered_zeroPascalTrie_spec b r (w + 1) (by omega)
    obtain ⟨hWFD, hZD⟩ := hered_zeroPascalTrie_spec b (r + 1) w (by omega)
    refine ⟨⟨rfl, hWFP, hWFD⟩, fun vs => ?_⟩
    cases vs with
    | nil => rfl
    | cons v vs' =>
      simp only [zeroPascalTrie, evalHeredPascalTrie]
      split_ifs
      · exact hZP vs'
      · exact hZD (v :: vs')

private lemma hered_allPascalTrieLe_sound (maxCov : ℕ) :
    ∀ (tr : PascalTrie) (vs : List ℕ),
      allPascalTrieLe maxCov tr = true → evalHeredPascalTrie tr vs ≤ maxCov
  | .leaf cov, [], h => Nat.ble_eq.mp h
  | .leaf _, _ :: _, _ => Nat.zero_le _
  | .onlyZero _, [], _ => Nat.zero_le _
  | .onlyZero sub, _ :: vs, h => hered_allPascalTrieLe_sound maxCov sub vs h
  | .split _ _ _, [], _ => Nat.zero_le _
  | .split _ p d, v :: vs, h => by
    simp only [allPascalTrieLe, Bool.and_eq_true] at h
    simp only [evalHeredPascalTrie]
    split_ifs
    · exact hered_allPascalTrieLe_sound maxCov p vs h.1
    · exact hered_allPascalTrieLe_sound maxCov d (v :: vs) h.2

private lemma hered_mergePascalTrie_spec :
    ∀ (t1 t2 : PascalTrie) (r prevW : ℕ),
      HeredWellFormedTrie r prevW t1 → HeredWellFormedTrie r prevW t2 →
      HeredWellFormedTrie r prevW (mergePascalTrie t1 t2) ∧
      ∀ vs : List ℕ, vs.length = r →
        evalHeredPascalTrie (mergePascalTrie t1 t2) vs =
          evalHeredPascalTrie t1 vs + evalHeredPascalTrie t2 vs
  | .leaf _, t2, r, prevW, h1, h2 => by
    cases r with
    | succ _ => cases prevW <;> simp [HeredWellFormedTrie] at h1
    | zero =>
      cases t2 with
      | onlyZero _ => simp [HeredWellFormedTrie] at h2
      | split _ _ _ => simp [HeredWellFormedTrie] at h2
      | leaf _ =>
        refine ⟨trivial, fun vs hLen => ?_⟩
        cases vs with
        | cons _ _ => simp at hLen
        | nil => rfl
  | .onlyZero s1, t2, r, prevW, h1, h2 => by
    cases r with
    | zero => simp [HeredWellFormedTrie] at h1
    | succ r' =>
      cases prevW with
      | succ _ => simp [HeredWellFormedTrie] at h1
      | zero =>
        cases t2 with
        | leaf _ => simp [HeredWellFormedTrie] at h2
        | split _ _ _ => simp [HeredWellFormedTrie] at h2
        | onlyZero s2 =>
          obtain ⟨hWF, hEv⟩ := hered_mergePascalTrie_spec s1 s2 r' 0 h1 h2
          refine ⟨hWF, fun vs hLen => ?_⟩
          cases vs with
          | nil => simp at hLen
          | cons _ vs' => exact hEv vs' (by simp at hLen; exact hLen)
  | .split w1 p1 d1, t2, r, prevW, h1, h2 => by
    rcases r with _ | r'
    · simp [HeredWellFormedTrie] at h1
    rcases prevW with _ | pw
    · simp [HeredWellFormedTrie] at h1
    obtain ⟨hw1, hP1, hD1⟩ := h1
    cases t2 with
    | leaf _ => simp [HeredWellFormedTrie] at h2
    | onlyZero _ => simp [HeredWellFormedTrie] at h2
    | split w2 p2 d2 =>
      obtain ⟨hw2, hP2, hD2⟩ := h2
      rw [hw1, hw2]
      obtain ⟨hWFP, hEvP⟩ := hered_mergePascalTrie_spec p1 p2 r' (pw + 1) hP1 hP2
      obtain ⟨hWFD, hEvD⟩ := hered_mergePascalTrie_spec d1 d2 (r' + 1) pw hD1 hD2
      refine ⟨⟨rfl, hWFP, hWFD⟩, fun vs hLen => ?_⟩
      cases vs with
      | nil => simp at hLen
      | cons v vs' =>
        simp only [mergePascalTrie, evalHeredPascalTrie]
        split_ifs
        · exact hEvP vs' (by simp at hLen; exact hLen)
        · exact hEvD (v :: vs') hLen

private lemma hered_addBlockPascalTrie_spec (wt : ℕ) :
    ∀ (tr : PascalTrie) (r prevW maxC : ℕ) (ts : List RowTriple),
      HeredWellFormedTrie r prevW tr →
      ts.length = r →
      (∀ t ∈ ts, t.1 < t.2.1 ∧ t.2.1 < t.2.2) →
      HeredWellFormedTrie r prevW (addBlockPascalTrie wt tr maxC ts) ∧
      (∀ vs : List ℕ, vs.length = r → HeredAntitoneVals prevW vs →
        evalHeredPascalTrie tr vs ≤ evalHeredPascalTrie (addBlockPascalTrie wt tr maxC ts) vs ∧
        (HeredMatchesAntitoneTail maxC ts vs →
          evalHeredPascalTrie tr vs + wt ≤
            evalHeredPascalTrie (addBlockPascalTrie wt tr maxC ts) vs))
  | .leaf cov, r, prevW, _, ts, hWF, hLen, _ => by
    cases r with
    | succ _ => cases prevW <;> simp [HeredWellFormedTrie] at hWF
    | zero =>
      cases ts with
      | cons _ _ => simp at hLen
      | nil =>
        refine ⟨trivial, fun vs hVsLen _ => ?_⟩
        cases vs with
        | cons _ _ => simp at hVsLen
        | nil =>
          simp only [addBlockPascalTrie, evalHeredPascalTrie]
          exact ⟨by omega, fun _ => by omega⟩
  | .onlyZero sub, r, prevW, _, ts, hWF, hLen, hStrict => by
    cases r with
    | zero => simp [HeredWellFormedTrie] at hWF
    | succ r' =>
      cases prevW with
      | succ _ => simp [HeredWellFormedTrie] at hWF
      | zero =>
        rcases ts with _ | ⟨⟨a, b, c⟩, ts'⟩
        · simp at hLen
        have hLen' : ts'.length = r' := by simp at hLen; exact hLen
        have habc : a < b ∧ b < c := hStrict (a, b, c) (by simp)
        have hStrict' : ∀ t ∈ ts', t.1 < t.2.1 ∧ t.2.1 < t.2.2 :=
          fun t ht => hStrict t (List.mem_cons_of_mem _ ht)
        simp only [addBlockPascalTrie]
        cases hA0 : Nat.beq a 0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨hWF, fun vs hVsLen hV => ?_⟩
          cases vs with
          | nil => simp at hVsLen
          | cons v _ =>
            have hv0 : v ≤ 0 := hV.1
            have haNe0 : a ≠ 0 := by intro h0; subst h0; simp at hA0
            refine ⟨le_rfl, fun hM => ?_⟩
            rcases hM with ⟨_, hvc, _⟩ | ⟨_, hvb, _⟩ | ⟨hva, _⟩ <;> omega
        · simp only [↓reduceIte]
          have haEq : a = 0 := Nat.beq_eq.mp hA0
          obtain ⟨hWF', hEv'⟩ := hered_addBlockPascalTrie_spec wt sub r' 0 0 ts' hWF hLen' hStrict'
          refine ⟨hWF', fun vs hVsLen hV => ?_⟩
          cases vs with
          | nil => simp at hVsLen
          | cons v vs' =>
            obtain ⟨hv0, hV'⟩ := hV
            have hvEq0 : v = 0 := by omega
            subst hvEq0
            obtain ⟨hLe', hMatch'⟩ := hEv' vs' (by simp at hVsLen; exact hVsLen) hV'
            simp only [evalHeredPascalTrie]
            refine ⟨hLe', fun hM => ?_⟩
            rcases hM with ⟨_, hvc, _⟩ | ⟨_, hvb, _⟩ | ⟨_, hT⟩
            · omega
            · omega
            · exact hMatch' hT
  | .split w pickTop dropTop, r, prevW, maxC, ts, hWF, hLen, hStrict => by
    cases r with
    | zero => simp [HeredWellFormedTrie] at hWF
    | succ r' =>
      cases prevW with
      | zero => simp [HeredWellFormedTrie] at hWF
      | succ pw =>
        obtain ⟨hwEq, hWFPick, hWFDrop⟩ := hWF
        subst hwEq
        rcases ts with _ | ⟨⟨a, b, c⟩, ts'⟩
        · simp at hLen
        have hLen' : ts'.length = r' := by simp at hLen; exact hLen
        have habc : a < b ∧ b < c := hStrict (a, b, c) (by simp)
        have hStrict' : ∀ t ∈ ts', t.1 < t.2.1 ∧ t.2.1 < t.2.2 :=
          fun t ht => hStrict t (List.mem_cons_of_mem _ ht)
        let pickTop' :=
          if Nat.ble 2 maxC && Nat.beq (w + 1) c then
            addBlockPascalTrie wt pickTop 2 ts'
          else if Nat.ble 1 maxC && Nat.beq (w + 1) b then
            addBlockPascalTrie wt pickTop 1 ts'
          else if Nat.beq (w + 1) a then
            addBlockPascalTrie wt pickTop 0 ts'
          else
            pickTop
        let dropTop' :=
          if Nat.ble a w then
            addBlockPascalTrie wt dropTop maxC ((a, b, c) :: ts')
          else
            dropTop
        have hPick : HeredWellFormedTrie r' (w + 1) pickTop' ∧
            (∀ vs' : List ℕ, vs'.length = r' → HeredAntitoneVals (w + 1) vs' →
              evalHeredPascalTrie pickTop vs' ≤ evalHeredPascalTrie pickTop' vs' ∧
              (HeredMatchesAntitoneTail maxC ((a, b, c) :: ts') ((w + 1) :: vs') →
                evalHeredPascalTrie pickTop vs' + wt ≤ evalHeredPascalTrie pickTop' vs')) := by
          dsimp only [pickTop']
          cases hC2 : (Nat.ble 2 maxC && Nat.beq (w + 1) c)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hC1 : (Nat.ble 1 maxC && Nat.beq (w + 1) b)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases hC0 : Nat.beq (w + 1) a
              · simp only [Bool.false_eq_true, ↓reduceIte]
                refine ⟨hWFPick, fun _ _ _ => ⟨le_rfl, fun hM => ?_⟩⟩
                rcases hM with ⟨h2, hvc, _⟩ | ⟨h1, hvb, _⟩ | ⟨hva, _⟩
                · have : (Nat.ble 2 maxC && Nat.beq (w + 1) c) = true := by
                    simp [Nat.ble_eq, h2, hvc]
                  rw [this] at hC2; cases hC2
                · have : (Nat.ble 1 maxC && Nat.beq (w + 1) b) = true := by
                    simp [Nat.ble_eq, h1, hvb]
                  rw [this] at hC1; cases hC1
                · have : Nat.beq (w + 1) a = true := by simp [hva]
                  rw [this] at hC0; cases hC0
              · simp only [↓reduceIte]
                have hwa : w + 1 = a := Nat.beq_eq.mp hC0
                obtain ⟨hW0, hE0⟩ := hered_addBlockPascalTrie_spec wt pickTop r' (w + 1) 0 ts'
                  hWFPick hLen' hStrict'
                refine ⟨hW0, fun vs' hL hV => ⟨(hE0 vs' hL hV).1, fun hM => ?_⟩⟩
                rcases hM with ⟨_, hvc, _⟩ | ⟨_, hvb, _⟩ | ⟨_, hT⟩
                · omega
                · omega
                · exact (hE0 vs' hL hV).2 hT
            · simp only [↓reduceIte]
              simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hC1
              obtain ⟨hW1, hE1⟩ := hered_addBlockPascalTrie_spec wt pickTop r' (w + 1) 1 ts'
                hWFPick hLen' hStrict'
              refine ⟨hW1, fun vs' hL hV => ⟨(hE1 vs' hL hV).1, fun hM => ?_⟩⟩
              rcases hM with ⟨_, hvc, _⟩ | ⟨_, _, hT⟩ | ⟨hva, _⟩
              · omega
              · exact (hE1 vs' hL hV).2 hT
              · omega
          · simp only [↓reduceIte]
            simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hC2
            obtain ⟨hW2, hE2⟩ := hered_addBlockPascalTrie_spec wt pickTop r' (w + 1) 2 ts'
              hWFPick hLen' hStrict'
            refine ⟨hW2, fun vs' hL hV => ⟨(hE2 vs' hL hV).1, fun hM => ?_⟩⟩
            rcases hM with ⟨_, _, hT⟩ | ⟨_, hvb, _⟩ | ⟨hva, _⟩
            · exact (hE2 vs' hL hV).2 hT
            · omega
            · omega
        have hDrop : HeredWellFormedTrie (r' + 1) w dropTop' ∧
            (∀ vs : List ℕ, vs.length = r' + 1 → HeredAntitoneVals w vs →
              evalHeredPascalTrie dropTop vs ≤ evalHeredPascalTrie dropTop' vs ∧
              (HeredMatchesAntitoneTail maxC ((a, b, c) :: ts') vs →
                evalHeredPascalTrie dropTop vs + wt ≤ evalHeredPascalTrie dropTop' vs)) := by
          dsimp only [dropTop']
          cases hAw : Nat.ble a w
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hNotLe : ¬ a ≤ w := by
              intro hle; rw [Nat.ble_eq.mpr hle] at hAw; cases hAw
            refine ⟨hWFDrop, fun vs hVsLen hV => ⟨le_rfl, fun hM => ?_⟩⟩
            cases vs with
            | nil => simp at hVsLen
            | cons v _ =>
              have hvw : v ≤ w := hV.1
              rcases hM with ⟨_, hvc, _⟩ | ⟨_, hvb, _⟩ | ⟨hva, _⟩ <;> omega
          · simp only [↓reduceIte]
            exact hered_addBlockPascalTrie_spec wt dropTop (r' + 1) w maxC ((a, b, c) :: ts')
              hWFDrop hLen hStrict
        have hSplitEq : addBlockPascalTrie wt (.split w pickTop dropTop) maxC ((a, b, c) :: ts') =
            .split w pickTop' dropTop' := rfl
        rw [hSplitEq]
        refine ⟨⟨rfl, hPick.1, hDrop.1⟩, fun vs hVsLen hV => ?_⟩
        cases vs with
        | nil => simp at hVsLen
        | cons v vs' =>
          obtain ⟨hvLe, hV'⟩ := hV
          have hVsLen' : vs'.length = r' := by simp at hVsLen; exact hVsLen
          simp only [evalHeredPascalTrie]
          by_cases hvTop : v = w + 1
          · simp only [hvTop, ↓reduceIte]
            subst hvTop
            exact hPick.2 vs' hVsLen' hV'
          · simp only [hvTop, ↓reduceIte]
            have hvw : v ≤ w := by omega
            exact hDrop.2 (v :: vs') hVsLen ⟨hvw, hV'⟩

/-- Add `wt` along a single antitone profile leaf in a `PascalTrie`. -/
def addProfilePascalTrie (wt : Nat) : PascalTrie → List Nat → PascalTrie
  | .leaf cov, [] => .leaf (cov + wt)
  | .leaf cov, _ :: _ => .leaf cov
  | .onlyZero sub, 0 :: ps => .onlyZero (addProfilePascalTrie wt sub ps)
  | .onlyZero sub, _ => .onlyZero sub
  | .split w pickTop dropTop, p :: ps =>
    match Nat.beq p (w + 1) with
    | true => .split w (addProfilePascalTrie wt pickTop ps) dropTop
    | false =>
      match Nat.ble p w with
      | true => .split w pickTop (addProfilePascalTrie wt dropTop (p :: ps))
      | false => .split w pickTop dropTop
  | .split w pickTop dropTop, [] => .split w pickTop dropTop
termination_by structural tr => tr

private lemma addProfilePascalTrie_spec (wt : ℕ) :
    ∀ (tr : PascalTrie) (r prevW : ℕ) (ps : List ℕ),
      HeredWellFormedTrie r prevW tr →
      HeredWellFormedTrie r prevW (addProfilePascalTrie wt tr ps) ∧
      (∀ vs : List ℕ, vs.length = r → HeredAntitoneVals prevW vs →
        evalHeredPascalTrie tr vs ≤ evalHeredPascalTrie (addProfilePascalTrie wt tr ps) vs ∧
        (ps = vs →
          evalHeredPascalTrie tr vs + wt ≤
            evalHeredPascalTrie (addProfilePascalTrie wt tr ps) vs))
  | .leaf cov, r, prevW, ps, hWF => by
    cases r with
    | succ _ => cases prevW <;> simp [HeredWellFormedTrie] at hWF
    | zero =>
      cases ps with
      | nil =>
        refine ⟨trivial, fun vs hLen _ => ?_⟩
        cases vs with
        | cons _ _ => simp at hLen
        | nil =>
          simp only [addProfilePascalTrie, evalHeredPascalTrie]
          exact ⟨by omega, fun _ => by omega⟩
      | cons _ _ =>
        refine ⟨trivial, fun vs hLen _ => ?_⟩
        cases vs with
        | cons _ _ => simp at hLen
        | nil =>
          simp only [addProfilePascalTrie, evalHeredPascalTrie]
          exact ⟨le_rfl, fun hEq => by cases hEq⟩
  | .onlyZero sub, r, prevW, ps, hWF => by
    cases r with
    | zero => simp [HeredWellFormedTrie] at hWF
    | succ r' =>
      cases prevW with
      | succ _ => simp [HeredWellFormedTrie] at hWF
      | zero =>
        cases ps with
        | nil =>
          refine ⟨hWF, fun vs hLen _ => ⟨le_rfl, fun hEq => ?_⟩⟩
          subst hEq; simp at hLen
        | cons p ps' =>
          cases p with
          | zero =>
            obtain ⟨hWF', hEv'⟩ := addProfilePascalTrie_spec wt sub r' 0 ps' hWF
            refine ⟨hWF', fun vs hLen hV => ?_⟩
            cases vs with
            | nil => simp at hLen
            | cons v vs' =>
              obtain ⟨hv0, hV'⟩ := hV
              have hvEq0 : v = 0 := by omega
              subst hvEq0
              obtain ⟨hLe', hHit'⟩ := hEv' vs' (by simp at hLen; exact hLen) hV'
              simp only [addProfilePascalTrie, evalHeredPascalTrie]
              exact ⟨hLe', fun hEq => hHit' (List.cons.inj hEq).2⟩
          | succ p' =>
            simp only [addProfilePascalTrie]
            refine ⟨hWF, fun vs hLen hV => ⟨le_rfl, fun hEq => ?_⟩⟩
            cases vs with
            | nil => simp at hLen
            | cons v _ =>
              have hv0 : v ≤ 0 := hV.1
              have hpv : p' + 1 = v := (List.cons.inj hEq).1
              omega
  | .split w pickTop dropTop, r, prevW, ps, hWF => by
    cases r with
    | zero => simp [HeredWellFormedTrie] at hWF
    | succ r' =>
      cases prevW with
      | zero => simp [HeredWellFormedTrie] at hWF
      | succ pw =>
        obtain ⟨hwEq, hWFPick, hWFDrop⟩ := hWF
        subst hwEq
        cases ps with
        | nil =>
          simp only [addProfilePascalTrie]
          refine ⟨⟨rfl, hWFPick, hWFDrop⟩, fun vs hLen _ => ⟨le_rfl, fun hEq => ?_⟩⟩
          subst hEq; simp at hLen
        | cons p ps' =>
          simp only [addProfilePascalTrie]
          cases hEqTop : Nat.beq p (w + 1)
          · have hpNeTop : p ≠ w + 1 := by
              intro hE; rw [Nat.beq_eq.mpr hE] at hEqTop; cases hEqTop
            cases hLeW : Nat.ble p w
            · have hpNotLeW : ¬ p ≤ w := by
                intro hL; rw [Nat.ble_eq.mpr hL] at hLeW; cases hLeW
              refine ⟨⟨rfl, hWFPick, hWFDrop⟩, fun vs hLen hV => ⟨le_rfl, fun hEq => ?_⟩⟩
              cases vs with
              | nil => simp at hLen
              | cons v _ =>
                have hvLe : v ≤ w + 1 := hV.1
                have hpv : p = v := (List.cons.inj hEq).1
                omega
            · obtain ⟨hWFD', hEvD'⟩ := addProfilePascalTrie_spec wt dropTop (r' + 1) w
                (p :: ps') hWFDrop
              refine ⟨⟨rfl, hWFPick, hWFD'⟩, fun vs hLen hV => ?_⟩
              cases vs with
              | nil => simp at hLen
              | cons v vs' =>
                obtain ⟨hvLe, hV'⟩ := hV
                simp only [evalHeredPascalTrie]
                by_cases hvTop : v = w + 1
                · simp only [hvTop, ↓reduceIte]
                  refine ⟨le_rfl, fun hEq => ?_⟩
                  have hpv : p = w + 1 := by simpa [hvTop] using (List.cons.inj hEq).1
                  omega
                · simp only [hvTop, ↓reduceIte]
                  have hvw : v ≤ w := by omega
                  exact hEvD' (v :: vs') hLen ⟨hvw, hV'⟩
          · have hpTop : p = w + 1 := Nat.beq_eq.mp hEqTop
            subst hpTop
            obtain ⟨hWFP', hEvP'⟩ := addProfilePascalTrie_spec wt pickTop r' (w + 1) ps' hWFPick
            refine ⟨⟨rfl, hWFP', hWFDrop⟩, fun vs hLen hV => ?_⟩
            cases vs with
            | nil => simp at hLen
            | cons v vs' =>
              obtain ⟨hvLe, hV'⟩ := hV
              have hLen' : vs'.length = r' := by simp at hLen; exact hLen
              simp only [evalHeredPascalTrie]
              by_cases hvTop : v = w + 1
              · simp only [hvTop, ↓reduceIte]
                subst hvTop
                obtain ⟨hLeP, hHitP⟩ := hEvP' vs' hLen' hV'
                exact ⟨hLeP, fun hEq => hHitP (List.cons.inj hEq).2⟩
              · simp only [hvTop, ↓reduceIte]
                refine ⟨le_rfl, fun hEq => ?_⟩
                have hpv : w + 1 = v := (List.cons.inj hEq).1
                omega

def addCyclePascalTrie (wt : Nat) : List (List Nat) → PascalTrie → PascalTrie
  | [], tr => tr
  | p :: ps, tr => addCyclePascalTrie wt ps (addProfilePascalTrie wt tr p)

private lemma addCyclePascalTrie_spec (wt : ℕ) :
    ∀ (cyc : List (List ℕ)) (tr : PascalTrie) (r prevW : ℕ),
      HeredWellFormedTrie r prevW tr →
      HeredWellFormedTrie r prevW (addCyclePascalTrie wt cyc tr) ∧
      (∀ vs : List ℕ, vs.length = r → HeredAntitoneVals prevW vs →
        evalHeredPascalTrie tr vs ≤ evalHeredPascalTrie (addCyclePascalTrie wt cyc tr) vs ∧
        (vs ∈ cyc →
          evalHeredPascalTrie tr vs + wt ≤
            evalHeredPascalTrie (addCyclePascalTrie wt cyc tr) vs))
  | [], tr, _, _, hWF => ⟨hWF, fun _ _ _ => ⟨le_rfl, fun h => nomatch h⟩⟩
  | p :: ps, tr, r, prevW, hWF => by
    obtain ⟨hWF1, hEv1⟩ := addProfilePascalTrie_spec wt tr r prevW p hWF
    obtain ⟨hWF2, hEv2⟩ := addCyclePascalTrie_spec wt ps (addProfilePascalTrie wt tr p) r prevW hWF1
    refine ⟨hWF2, fun vs hLen hV => ?_⟩
    obtain ⟨hLe1, hHit1⟩ := hEv1 vs hLen hV
    obtain ⟨hLe2, hHit2⟩ := hEv2 vs hLen hV
    simp only [addCyclePascalTrie]
    refine ⟨le_trans hLe1 hLe2, fun hMem => ?_⟩
    rcases List.mem_cons.mp hMem with rfl | hTail
    · have hA := hHit1 rfl
      omega
    · have hB := hHit2 hTail
      omega

def addCycleChunkPascalTrie : List (Nat × List (List Nat)) → PascalTrie → PascalTrie
  | [], tr => tr
  | (wt, cyc) :: cs, tr => addCycleChunkPascalTrie cs (addCyclePascalTrie wt cyc tr)

def addBlockChunkPascalTrie : List (Nat × List RowTriple) → PascalTrie → PascalTrie
  | [], tr => tr
  | (wt, rows) :: bs, tr => addBlockChunkPascalTrie bs (addBlockPascalTrie wt tr 2 rows)

def validCycleChunk (W H : Nat) (filterTop1 : Bool) (cap : Nat) :
    List (Nat × List (List Nat)) → Nat → Option Nat
  | [], acc => some acc
  | (wt, cyc) :: cs, acc =>
    match natLt 0 wt && natLt cap cyc.length && validHereditaryCycle W H filterTop1 cyc with
    | true => validCycleChunk W H filterTop1 cap cs (acc + wt * (cyc.length - cap))
    | false => none

def validBlockChunk (W H : Nat) : List (Nat × List RowTriple) → Nat → Option Nat
  | [], acc => some acc
  | (wt, rows) :: bs, acc =>
    match natLt 0 wt && Nat.beq rows.length H && validBlockRows W rows with
    | true => validBlockChunk W H bs (acc + wt * H)
    | false => none

private def sumCycleDemand (cap : ℕ) : List (Nat × List (List Nat)) → ℕ
  | [] => 0
  | (wt, cyc) :: cs => wt * (cyc.length - cap) + sumCycleDemand cap cs

private def sumBlockDemand (H : ℕ) : List (Nat × List RowTriple) → ℕ
  | [] => 0
  | (wt, _) :: bs => wt * H + sumBlockDemand H bs

private lemma validCycleChunk_spec (W H : ℕ) (flt : Bool) (cap : ℕ) :
    ∀ (cs : List (Nat × List (List Nat))) (acc sumD : ℕ),
      validCycleChunk W H flt cap cs acc = some sumD →
      sumD = acc + sumCycleDemand cap cs ∧
      ∀ p ∈ cs, cap < p.2.length ∧ validHereditaryCycle W H flt p.2 = true
  | [], acc, sumD, h => by
    simp only [validCycleChunk, Option.some.injEq] at h
    exact ⟨by simp [sumCycleDemand, h], fun _ hp => nomatch hp⟩
  | (wt, cyc) :: cs, acc, sumD, h => by
    unfold validCycleChunk at h
    cases hCond : (natLt 0 wt && natLt cap cyc.length && validHereditaryCycle W H flt cyc)
    · rw [hCond] at h; simp at h
    · rw [hCond] at h
      simp only [Bool.and_eq_true, hered_natLt_iff] at hCond
      obtain ⟨hSum, hAll⟩ := validCycleChunk_spec W H flt cap cs
        (acc + wt * (cyc.length - cap)) sumD h
      refine ⟨by simp [sumCycleDemand]; omega, ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hTail
      · exact ⟨hCond.1.2, hCond.2⟩
      · exact hAll p hTail

private lemma validBlockChunk_spec (W H : ℕ) :
    ∀ (bs : List (Nat × List RowTriple)) (acc sumD : ℕ),
      validBlockChunk W H bs acc = some sumD →
      sumD = acc + sumBlockDemand H bs ∧
      ∀ p ∈ bs, p.2.length = H ∧ validBlockRows W p.2 = true
  | [], acc, sumD, h => by
    simp only [validBlockChunk, Option.some.injEq] at h
    exact ⟨by simp [sumBlockDemand, h], fun _ hp => nomatch hp⟩
  | (wt, rows) :: bs, acc, sumD, h => by
    unfold validBlockChunk at h
    cases hCond : (natLt 0 wt && Nat.beq rows.length H && validBlockRows W rows)
    · rw [hCond] at h; simp at h
    · rw [hCond] at h
      simp only [Bool.and_eq_true, hered_natLt_iff, Nat.beq_eq] at hCond
      obtain ⟨hSum, hAll⟩ := validBlockChunk_spec W H bs (acc + wt * H) sumD h
      refine ⟨by simp [sumBlockDemand]; omega, ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hTail
      · exact ⟨hCond.1.2, hCond.2⟩
      · exact hAll p hTail

private noncomputable def cycleCoverSum (W H : ℕ) (w : Fin H → Fin (W + 1)) :
    List (Nat × List (List Nat)) → ℕ
  | [] => 0
  | (wt, cyc) :: cs =>
    (if w ∈ cycleProfileFinset W H cyc then wt else 0) + cycleCoverSum W H w cs

private lemma cycleCoverSum_append (W H : ℕ) (w : Fin H → Fin (W + 1)) :
    ∀ (xs ys : List (Nat × List (List Nat))),
      cycleCoverSum W H w (xs ++ ys) = cycleCoverSum W H w xs + cycleCoverSum W H w ys
  | [], _ => by simp [cycleCoverSum]
  | (wt, cyc) :: xs, ys => by
    simp only [List.cons_append, cycleCoverSum, cycleCoverSum_append W H w xs ys]
    omega

private lemma sumCycleDemand_append (cap : ℕ) :
    ∀ (xs ys : List (Nat × List (List Nat))),
      sumCycleDemand cap (xs ++ ys) = sumCycleDemand cap xs + sumCycleDemand cap ys
  | [], _ => by simp [sumCycleDemand]
  | (wt, cyc) :: xs, ys => by
    simp only [List.cons_append, sumCycleDemand, sumCycleDemand_append cap xs ys]
    omega

private lemma addCycleChunkPascalTrie_spec (W H : ℕ) (flt : Bool) (cap : ℕ) :
    ∀ (cs : List (Nat × List (List Nat))) (tr : PascalTrie),
      HeredWellFormedTrie H W tr →
      (∀ p ∈ cs, cap < p.2.length ∧ validHereditaryCycle W H flt p.2 = true) →
      HeredWellFormedTrie H W (addCycleChunkPascalTrie cs tr) ∧
      ∀ w ∈ antitoneProfiles W H,
        evalHeredPascalTrie tr (profileToList w) + cycleCoverSum W H w cs ≤
          evalHeredPascalTrie (addCycleChunkPascalTrie cs tr) (profileToList w)
  | [], tr, hWF, _ => ⟨hWF, fun _ _ => by simp [addCycleChunkPascalTrie, cycleCoverSum]⟩
  | (wt, cyc) :: cs, tr, hWF, hAll => by
    have hp := hAll (wt, cyc) (by simp)
    have hProfs : validCycleProfiles W H flt cyc = true := by
      simp only [validHereditaryCycle, Bool.and_eq_true] at hp
      exact hp.2.1.1
    have hEach := validCycleProfiles_mem cyc hProfs
    obtain ⟨hWF1, hEv1⟩ := addCyclePascalTrie_spec wt cyc tr H W hWF
    obtain ⟨hWF2, hEv2⟩ := addCycleChunkPascalTrie_spec W H flt cap cs
      (addCyclePascalTrie wt cyc tr) hWF1
      (fun p hp' => hAll p (List.mem_cons_of_mem _ hp'))
    refine ⟨hWF2, fun w hw => ?_⟩
    have hLenW := profileToList_length w
    have hAntiW := profileToList_heredAntitone hw
    obtain ⟨hLe1, hHit1⟩ := hEv1 (profileToList w) hLenW hAntiW
    have hStep2 := hEv2 w hw
    simp only [addCycleChunkPascalTrie, cycleCoverSum]
    by_cases hwMem : w ∈ cycleProfileFinset W H cyc
    · simp only [cycleProfileFinset, List.mem_toFinset, List.mem_map] at hwMem
      rcases hwMem with ⟨q, hqMem, rfl⟩
      have hqEq := profileToList_listToProfile (hEach q hqMem).1 (hEach q hqMem).2.1
      have hInCyc : profileToList (listToProfile W H q) ∈ cyc := by
        rw [hqEq]; exact hqMem
      have hA := hHit1 hInCyc
      have hwMem' : listToProfile W H q ∈ cycleProfileFinset W H cyc := by
        simp only [cycleProfileFinset, List.mem_toFinset, List.mem_map]
        exact ⟨q, hqMem, rfl⟩
      simp only [hwMem', ↓reduceIte]
      omega
    · simp only [hwMem, ↓reduceIte]
      omega

private lemma double_count_cycles {W H cap : ℕ}
    (Miss : Finset (Fin H → Fin (W + 1))) :
    ∀ (cs : List (Nat × List (List Nat))),
      (∀ p ∈ cs, p.2.length - cap ≤ (Miss ∩ cycleProfileFinset W H p.2).card) →
      sumCycleDemand cap cs ≤ ∑ w ∈ Miss, cycleCoverSum W H w cs
  | [], _ => by simp [sumCycleDemand, cycleCoverSum]
  | (wt, cyc) :: cs, hEach => by
    let C := cycleProfileFinset W H cyc
    have hIH := double_count_cycles Miss cs
      (fun p hp => hEach p (List.mem_cons_of_mem _ hp))
    have hHead : cyc.length - cap ≤ (Miss ∩ C).card := hEach (wt, cyc) (by simp)
    have hHeadSum : ∑ w ∈ Miss, (if w ∈ C then wt else 0) = wt * (Miss ∩ C).card := by
      have hFilter : Miss ∩ C = Miss.filter (fun w => w ∈ C) := by ext w; simp
      rw [hFilter, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hSplit :
        ∑ w ∈ Miss, cycleCoverSum W H w ((wt, cyc) :: cs) =
        (∑ w ∈ Miss, if w ∈ C then wt else 0) + ∑ w ∈ Miss, cycleCoverSum W H w cs := by
      simp only [cycleCoverSum, Finset.sum_add_distrib]; rfl
    rw [hSplit, hHeadSum]
    have hMul : wt * (cyc.length - cap) ≤ wt * (Miss ∩ C).card :=
      Nat.mul_le_mul_left wt hHead
    simp only [sumCycleDemand]
    omega

private noncomputable def blockImageOrEmpty {n : ℕ} (hn : 7 ≤ n) (rows : List RowTriple) :
    Finset (Fin (n - 2) → Fin (n - 4 + 1)) :=
  if h : rows.length = n - 2 ∧ validBlockRows (n - 4) rows = true then
    genBlockImage (genThresholdMapOfRows hn rows h.1 h.2)
  else
    ∅

private noncomputable def blockCoverSum {n : ℕ} (hn : 7 ≤ n)
    (w : Fin (n - 2) → Fin (n - 4 + 1)) : List (Nat × List RowTriple) → ℕ
  | [] => 0
  | (wt, rows) :: bs =>
    (if w ∈ blockImageOrEmpty hn rows then wt else 0) + blockCoverSum hn w bs

private lemma blockCoverSum_append {n : ℕ} (hn : 7 ≤ n)
    (w : Fin (n - 2) → Fin (n - 4 + 1)) :
    ∀ (xs ys : List (Nat × List RowTriple)),
      blockCoverSum hn w (xs ++ ys) = blockCoverSum hn w xs + blockCoverSum hn w ys
  | [], _ => by simp [blockCoverSum]
  | (wt, rows) :: xs, ys => by
    simp only [List.cons_append, blockCoverSum, blockCoverSum_append hn w xs ys]
    omega

private lemma sumBlockDemand_append (H : ℕ) :
    ∀ (xs ys : List (Nat × List RowTriple)),
      sumBlockDemand H (xs ++ ys) = sumBlockDemand H xs + sumBlockDemand H ys
  | [], _ => by simp [sumBlockDemand]
  | (wt, _) :: xs, ys => by
    simp only [List.cons_append, sumBlockDemand, sumBlockDemand_append H xs ys]
    omega

private lemma addBlockChunkPascalTrie_spec {n : ℕ} (hn : 7 ≤ n) :
    ∀ (bs : List (Nat × List RowTriple)) (tr : PascalTrie),
      HeredWellFormedTrie (n - 2) (n - 4) tr →
      (∀ p ∈ bs, p.2.length = n - 2 ∧ validBlockRows (n - 4) p.2 = true) →
      HeredWellFormedTrie (n - 2) (n - 4) (addBlockChunkPascalTrie bs tr) ∧
      ∀ w ∈ antitoneProfiles (n - 4) (n - 2),
        evalHeredPascalTrie tr (profileToList w) + blockCoverSum hn w bs ≤
          evalHeredPascalTrie (addBlockChunkPascalTrie bs tr) (profileToList w)
  | [], tr, hWF, _ => ⟨hWF, fun _ _ => by simp [addBlockChunkPascalTrie, blockCoverSum]⟩
  | (wt, rows) :: bs, tr, hWF, hAll => by
    have hp := hAll (wt, rows) (by simp)
    have hStrict := validBlockRows_strict (n - 4) rows hp.2
    obtain ⟨hWF1, hEv1⟩ := hered_addBlockPascalTrie_spec wt tr (n - 2) (n - 4) 2 rows
      hWF hp.1 hStrict
    obtain ⟨hWF2, hEv2⟩ := addBlockChunkPascalTrie_spec hn bs
      (addBlockPascalTrie wt tr 2 rows) hWF1
      (fun p hp' => hAll p (List.mem_cons_of_mem _ hp'))
    refine ⟨hWF2, fun w hw => ?_⟩
    have hLenW := profileToList_length w
    have hAntiW := profileToList_heredAntitone hw
    obtain ⟨hLe1, hHit1⟩ := hEv1 (profileToList w) hLenW hAntiW
    have hStep2 := hEv2 w hw
    simp only [addBlockChunkPascalTrie, blockCoverSum]
    by_cases hwMem : w ∈ blockImageOrEmpty hn rows
    · have hwIm : w ∈ genBlockImage (genThresholdMapOfRows hn rows hp.1 hp.2) := by
        simpa [blockImageOrEmpty, hp.1, hp.2] using hwMem
      have hM := heredMatches_of_mem_genBlockImage hn rows hp.1 hp.2 hwIm
      have hA := hHit1 hM
      simp only [hwMem, ↓reduceIte]
      omega
    · simp only [hwMem, ↓reduceIte]
      omega

private lemma double_count_blocks {n : ℕ} (hn : 7 ≤ n)
    (Miss : Finset (Fin (n - 2) → Fin (n - 4 + 1))) :
    ∀ (bs : List (Nat × List RowTriple)),
      (∀ p ∈ bs, p.2.length = n - 2 ∧ validBlockRows (n - 4) p.2 = true) →
      (∀ (rows : List RowTriple) (h1 : rows.length = n - 2)
        (h2 : validBlockRows (n - 4) rows = true),
        n - 2 ≤ (Miss ∩ genBlockImage (genThresholdMapOfRows hn rows h1 h2)).card) →
      sumBlockDemand (n - 2) bs ≤ ∑ w ∈ Miss, blockCoverSum hn w bs
  | [], _, _ => by simp [sumBlockDemand, blockCoverSum]
  | (wt, rows) :: bs, hAll, hEach => by
    have hp := hAll (wt, rows) (by simp)
    let Im := blockImageOrEmpty hn rows
    have hImEq : Im = genBlockImage (genThresholdMapOfRows hn rows hp.1 hp.2) := by
      simp [Im, blockImageOrEmpty, hp.1, hp.2]
    have hIH := double_count_blocks hn Miss bs
      (fun p hp' => hAll p (List.mem_cons_of_mem _ hp')) hEach
    have hHead : n - 2 ≤ (Miss ∩ Im).card := by
      rw [hImEq]; exact hEach rows hp.1 hp.2
    have hHeadSum : ∑ w ∈ Miss, (if w ∈ Im then wt else 0) = wt * (Miss ∩ Im).card := by
      have hFilter : Miss ∩ Im = Miss.filter (fun w => w ∈ Im) := by ext w; simp
      rw [hFilter, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hSplit :
        ∑ w ∈ Miss, blockCoverSum hn w ((wt, rows) :: bs) =
        (∑ w ∈ Miss, if w ∈ Im then wt else 0) + ∑ w ∈ Miss, blockCoverSum hn w bs := by
      simp only [blockCoverSum, Finset.sum_add_distrib]; rfl
    rw [hSplit, hHeadSum]
    have hMul : wt * (n - 2) ≤ wt * (Miss ∩ Im).card :=
      Nat.mul_le_mul_left wt hHead
    simp only [sumBlockDemand]
    omega

/-- Balanced binary tree of small certificate leaf chunks so every kernel WHNF evaluation has
logarithmic merge depth and bounded leaf thunk depth. -/
inductive ChunkTree (α : Type) : Type
  | leaf (xs : List α) : ChunkTree α
  | node (l r : ChunkTree α) : ChunkTree α

def ChunkTree.toList {α : Type} : ChunkTree α → List α
  | .leaf xs => xs
  | .node l r => l.toList ++ r.toList

def evalCycleTreeTrie (z : PascalTrie) : ChunkTree (Nat × List (List Nat)) → PascalTrie
  | .leaf cs => addCycleChunkPascalTrie cs z
  | .node l r => mergePascalTrie (evalCycleTreeTrie z l) (evalCycleTreeTrie z r)

def evalBlockTreeTrie (z : PascalTrie) : ChunkTree (Nat × List RowTriple) → PascalTrie
  | .leaf bs => addBlockChunkPascalTrie bs z
  | .node l r => mergePascalTrie (evalBlockTreeTrie z l) (evalBlockTreeTrie z r)

inductive ValidCycleTree (W H : ℕ) (flt : Bool) (cap : ℕ) :
    ChunkTree (Nat × List (List Nat)) → ℕ → Prop
  | leaf {cs d} :
      validCycleChunk W H flt cap cs 0 = some d →
      ValidCycleTree W H flt cap (.leaf cs) d
  | node {l r dl dr} :
      ValidCycleTree W H flt cap l dl →
      ValidCycleTree W H flt cap r dr →
      ValidCycleTree W H flt cap (.node l r) (dl + dr)

inductive ValidBlockTree (W H : ℕ) : ChunkTree (Nat × List RowTriple) → ℕ → Prop
  | leaf {bs d} :
      validBlockChunk W H bs 0 = some d →
      ValidBlockTree W H (.leaf bs) d
  | node {l r dl dr} :
      ValidBlockTree W H l dl →
      ValidBlockTree W H r dr →
      ValidBlockTree W H (.node l r) (dl + dr)

private lemma validCycleTree_spec {W H : ℕ} {flt : Bool} {cap : ℕ} :
    ∀ {tr : ChunkTree (Nat × List (List Nat))} {d : ℕ},
      ValidCycleTree W H flt cap tr d →
      d = sumCycleDemand cap tr.toList ∧
      (∀ p ∈ tr.toList, cap < p.2.length ∧ validHereditaryCycle W H flt p.2 = true) ∧
      HeredWellFormedTrie H W (evalCycleTreeTrie (zeroPascalTrie (H + W) H W) tr) ∧
      (∀ w ∈ antitoneProfiles W H,
        cycleCoverSum W H w tr.toList ≤
          evalHeredPascalTrie (evalCycleTreeTrie (zeroPascalTrie (H + W) H W) tr) (profileToList w)) := by
  intro tr d h
  obtain ⟨hWFZ, hZeroZ⟩ := hered_zeroPascalTrie_spec (H + W) H W le_rfl
  induction h with
  | @leaf cs dLeaf hLeaf =>
    obtain ⟨hSum, hAll⟩ := validCycleChunk_spec W H flt cap cs 0 dLeaf hLeaf
    rw [zero_add] at hSum
    obtain ⟨hWF, hEv⟩ := addCycleChunkPascalTrie_spec W H flt cap cs _ hWFZ hAll
    refine ⟨hSum, hAll, hWF, fun w hw => ?_⟩
    have hM := hEv w hw
    rw [hZeroZ (profileToList w), zero_add] at hM
    exact hM
  | @node l r dl dr _ _ ihL ihR =>
    obtain ⟨hSL, hAL, hWFL, hEvL⟩ := ihL
    obtain ⟨hSR, hAR, hWFR, hEvR⟩ := ihR
    obtain ⟨hWFM, hEvM⟩ := hered_mergePascalTrie_spec _ _ H W hWFL hWFR
    refine ⟨?_, ?_, hWFM, fun w hw => ?_⟩
    · simp only [ChunkTree.toList, sumCycleDemand_append, hSL, hSR]
    · intro p hp
      simp only [ChunkTree.toList, List.mem_append] at hp
      exact hp.elim (hAL p) (hAR p)
    · simp only [ChunkTree.toList, cycleCoverSum_append, evalCycleTreeTrie]
      rw [hEvM (profileToList w) (profileToList_length w)]
      exact Nat.add_le_add (hEvL w hw) (hEvR w hw)

private lemma validBlockTree_spec {n : ℕ} (hn : 7 ≤ n) :
    ∀ {tr : ChunkTree (Nat × List RowTriple)} {d : ℕ},
      ValidBlockTree (n - 4) (n - 2) tr d →
      d = sumBlockDemand (n - 2) tr.toList ∧
      (∀ p ∈ tr.toList, p.2.length = n - 2 ∧ validBlockRows (n - 4) p.2 = true) ∧
      HeredWellFormedTrie (n - 2) (n - 4)
        (evalBlockTreeTrie (zeroPascalTrie ((n - 2) + (n - 4)) (n - 2) (n - 4)) tr) ∧
      (∀ w ∈ antitoneProfiles (n - 4) (n - 2),
        blockCoverSum hn w tr.toList ≤
          evalHeredPascalTrie
            (evalBlockTreeTrie (zeroPascalTrie ((n - 2) + (n - 4)) (n - 2) (n - 4)) tr)
            (profileToList w)) := by
  intro tr d h
  let W := n - 4
  let H := n - 2
  obtain ⟨hWFZ, hZeroZ⟩ := hered_zeroPascalTrie_spec (H + W) H W le_rfl
  induction h with
  | @leaf bs dLeaf hLeaf =>
    obtain ⟨hSum, hAll⟩ := validBlockChunk_spec W H bs 0 dLeaf hLeaf
    rw [zero_add] at hSum
    obtain ⟨hWF, hEv⟩ := addBlockChunkPascalTrie_spec hn bs _ hWFZ hAll
    refine ⟨hSum, hAll, hWF, fun w hw => ?_⟩
    have hM := hEv w hw
    rw [hZeroZ (profileToList w), zero_add] at hM
    exact hM
  | @node l r dl dr _ _ ihL ihR =>
    obtain ⟨hSL, hAL, hWFL, hEvL⟩ := ihL
    obtain ⟨hSR, hAR, hWFR, hEvR⟩ := ihR
    obtain ⟨hWFM, hEvM⟩ := hered_mergePascalTrie_spec _ _ H W hWFL hWFR
    refine ⟨?_, ?_, hWFM, fun w hw => ?_⟩
    · simp only [ChunkTree.toList, sumBlockDemand_append, hSL, hSR]
    · intro p hp
      simp only [ChunkTree.toList, List.mem_append] at hp
      exact hp.elim (hAL p) (hAR p)
    · simp only [ChunkTree.toList, blockCoverSum_append, evalBlockTreeTrie]
      rw [hEvM (profileToList w) (profileToList_length w)]
      exact Nat.add_le_add (hEvL w hw) (hEvR w hw)

def checkBalancedTreeTrie (n : Nat)
    (cTree : ChunkTree (Nat × List (List Nat)))
    (sumDW maxCov saving : Nat) : Bool :=
  let W := n - 3
  let z := zeroPascalTrie (W + W) W W
  natLt 0 maxCov && natLt 0 saving &&
  natLt ((saving - 1) * maxCov) sumDW &&
  allPascalTrieLe maxCov (evalCycleTreeTrie z cTree)

theorem verifyBalancedCycleTree_sound {n : ℕ} (hn : 5 ≤ n)
    {cTree : ChunkTree (Nat × List (List Nat))} {sumDW maxCov saving : ℕ}
    (hValid : ValidCycleTree (n - 3) (n - 3) false (n - 1) cTree sumDW)
    (hTrie : checkBalancedTreeTrie n cTree sumDW maxCov saving = true)
    {N : ℕ} {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsCapCupGon n (n - 1) (n - 1) cfg) :
    N ≤ (2 * n - 6).choose (n - 3) - saving := by
  unfold checkBalancedTreeTrie at hTrie
  simp only [Bool.and_eq_true, hered_natLt_iff] at hTrie
  rcases hTrie with ⟨⟨⟨hMaxPos, hSavPos⟩, hStrictMul⟩, hChk⟩
  let W := n - 3
  let cap := n - 1
  obtain ⟨hSumEq, hAll, _, hEv⟩ := validCycleTree_spec hValid
  let sys := balancedAdmissibleSystem hn hAvoid
  let U := antitoneProfiles W W
  let occ := Finset.univ.image sys.prof
  have hOccCard : occ.card = N := by
    rw [Finset.card_image_of_injective _ sys.prof_injective, Finset.card_univ, Fintype.card_fin]
  have hOccSub : occ ⊆ U := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨v, _, rfl⟩; exact sys.mem_U v
  let Miss := U \ occ
  have hEach : ∀ p ∈ cTree.toList, p.2.length - cap ≤ (Miss ∩ cycleProfileFinset W W p.2).card := by
    intro p hp
    have hValidP := (hAll p hp).2
    have hProfs : validCycleProfiles W W false p.2 = true := by
      simp only [validHereditaryCycle, Bool.and_eq_true] at hValidP; exact hValidP.1.1
    have hMemP := validCycleProfiles_mem p.2 hProfs
    exact hereditary_cycle_missing_ge (by omega : 3 ≤ n) sys hValidP
      (fun q hq => listToProfile_mem_antitone (hMemP q hq).1 (hMemP q hq).2.1)
  have hDC := double_count_cycles Miss cTree.toList hEach
  rw [← hSumEq] at hDC
  have hPtwise : ∀ w ∈ Miss, cycleCoverSum W W w cTree.toList ≤ maxCov := by
    intro w hw
    have hwU : w ∈ U := (Finset.mem_sdiff.mp hw).1
    exact le_trans (hEv w hwU) (hered_allPascalTrieLe_sound maxCov _ (profileToList w) hChk)
  have hSumLe : ∑ w ∈ Miss, cycleCoverSum W W w cTree.toList ≤ Miss.card * maxCov := by
    calc ∑ w ∈ Miss, cycleCoverSum W W w cTree.toList
        ≤ ∑ _w ∈ Miss, maxCov := Finset.sum_le_sum hPtwise
      _ = Miss.card * maxCov := by simp
  have hSavLe : saving ≤ Miss.card := by
    by_contra hNotLe
    have : Miss.card * maxCov ≤ (saving - 1) * maxCov :=
      Nat.mul_le_mul_right maxCov (by omega)
    omega
  have hSplit : U.card = occ.card + Miss.card := by
    have hInter : U ∩ occ = occ := Finset.inter_eq_right.mpr hOccSub
    have h1 := Finset.card_inter_add_card_sdiff U occ
    rw [hInter] at h1
    exact h1.symm
  have hUCard : U.card = (2 * n - 6).choose (n - 3) := by
    have hC : U.card = (W + W).choose W := card_antitoneProfiles W W
    have h2W : W + W = 2 * n - 6 := by dsimp [W]; omega
    rwa [h2W] at hC
  omega

def checkResidualTreeTrie (n : Nat)
    (bTree : ChunkTree (Nat × List RowTriple))
    (cTree : ChunkTree (Nat × List (List Nat)))
    (db dc maxCov saving : Nat) : Bool :=
  let W := n - 4
  let H := n - 2
  let z := zeroPascalTrie (H + W) H W
  natLt 0 maxCov && natLt 0 saving &&
  natLt ((saving - 1) * maxCov) (db + dc) &&
  allPascalTrieLe maxCov
    (mergePascalTrie (evalBlockTreeTrie z bTree) (evalCycleTreeTrie z cTree))

theorem verifyResidualCombinedTree_sound {n : ℕ} (hn : 7 ≤ n)
    {bTree : ChunkTree (Nat × List RowTriple)}
    {cTree : ChunkTree (Nat × List (List Nat))}
    {db dc maxCov saving : ℕ}
    (hB : ValidBlockTree (n - 4) (n - 2) bTree db)
    (hC : ValidCycleTree (n - 4) (n - 2) true (n - 1) cTree dc)
    (hTrie : checkResidualTreeTrie n bTree cTree db dc maxCov saving = true)
    {N : ℕ} {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsResidualJunction n cfg) :
    N ≤ ((2 * n - 6).choose (n - 4) - (2 * n - 8).choose (n - 5)) - saving := by
  unfold checkResidualTreeTrie at hTrie
  simp only [Bool.and_eq_true, hered_natLt_iff] at hTrie
  rcases hTrie with ⟨⟨⟨hMaxPos, hSavPos⟩, hStrictMul⟩, hChk⟩
  let W := n - 4
  let H := n - 2
  let cap := n - 1
  obtain ⟨hSumB, hAllB, hWFB, hEvB⟩ := validBlockTree_spec hn hB
  obtain ⟨hSumC, hAllC, hWFC, hEvC⟩ := validCycleTree_spec hC
  obtain ⟨_, hEvM⟩ := hered_mergePascalTrie_spec _ _ H W hWFB hWFC
  have hn6 : 6 ≤ n := by omega
  let sys := residualAdmissibleSystem hn6 hAvoid
  let U := allowedResidualProfiles n
  let occ := Finset.univ.image sys.prof
  have hOccCard : occ.card = N := by
    rw [Finset.card_image_of_injective _ sys.prof_injective, Finset.card_univ, Fintype.card_fin]
  have hOccSub : occ ⊆ U := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨v, _, rfl⟩; exact sys.mem_U v
  let Miss := U \ occ
  have hEachB : ∀ (rows : List RowTriple) (h1 : rows.length = n - 2)
      (h2 : validBlockRows (n - 4) rows = true),
      n - 2 ≤ (Miss ∩ genBlockImage (genThresholdMapOfRows hn rows h1 h2)).card := by
    intro rows h1 h2
    exact missing_in_genBlock_ge hn hAvoid (genThresholdMapOfRows hn rows h1 h2)
  have hDCB := double_count_blocks hn Miss bTree.toList hAllB hEachB
  rw [← hSumB] at hDCB
  have hEachC : ∀ p ∈ cTree.toList, p.2.length - cap ≤ (Miss ∩ cycleProfileFinset W H p.2).card := by
    intro p hp
    have hValidP := (hAllC p hp).2
    have hProfs : validCycleProfiles W H true p.2 = true := by
      simp only [validHereditaryCycle, Bool.and_eq_true] at hValidP; exact hValidP.1.1
    have hMemP := validCycleProfiles_mem p.2 hProfs
    exact hereditary_cycle_missing_ge (by omega : 3 ≤ n) sys hValidP
      (fun q hq => listToProfile_mem_allowedResidual hn6 (hMemP q hq).1
        (hMemP q hq).2.1 (hMemP q hq).2.2)
  have hDCC := double_count_cycles Miss cTree.toList hEachC
  rw [← hSumC] at hDCC
  change dc ≤ ∑ w ∈ Miss, cycleCoverSum W H w cTree.toList at hDCC
  have hPtwise : ∀ w ∈ Miss,
      blockCoverSum hn w bTree.toList + cycleCoverSum W H w cTree.toList ≤ maxCov := by
    intro w hw
    have hwU : w ∈ U := (Finset.mem_sdiff.mp hw).1
    have hwAnti : w ∈ antitoneProfiles W H := sys.sub_antitone hwU
    have hTopLe := hered_allPascalTrieLe_sound maxCov _ (profileToList w) hChk
    change evalHeredPascalTrie
      (mergePascalTrie
        (evalBlockTreeTrie (zeroPascalTrie (H + W) H W) bTree)
        (evalCycleTreeTrie (zeroPascalTrie (H + W) H W) cTree))
      (profileToList w) ≤ maxCov at hTopLe
    rw [hEvM (profileToList w) (profileToList_length w)] at hTopLe
    have h1 := hEvB w hwAnti
    have h2 := hEvC w hwAnti
    dsimp [W, H] at hTopLe ⊢
    omega
  have hSumLe :
      (∑ w ∈ Miss, blockCoverSum hn w bTree.toList) +
      (∑ w ∈ Miss, cycleCoverSum W H w cTree.toList) ≤
        Miss.card * maxCov := by
    calc (∑ w ∈ Miss, blockCoverSum hn w bTree.toList) +
         (∑ w ∈ Miss, cycleCoverSum W H w cTree.toList)
        = ∑ w ∈ Miss, (blockCoverSum hn w bTree.toList + cycleCoverSum W H w cTree.toList) := by
          rw [← Finset.sum_add_distrib]
      _ ≤ ∑ _w ∈ Miss, maxCov := Finset.sum_le_sum hPtwise
      _ = Miss.card * maxCov := by simp
  have hSavLe : saving ≤ Miss.card := by
    by_contra hNotLe
    have : Miss.card * maxCov ≤ (saving - 1) * maxCov :=
      Nat.mul_le_mul_right maxCov (by omega)
    omega
  have hSplit : U.card = occ.card + Miss.card := by
    have hInter : U ∩ occ = occ := Finset.inter_eq_right.mpr hOccSub
    have h1 := Finset.card_inter_add_card_sdiff U occ
    rw [hInter] at h1
    exact h1.symm
  have hUCard : U.card = (2 * n - 6).choose (n - 4) - (2 * n - 8).choose (n - 5) :=
    card_allowedResidualProfiles n hn6
  omega

end TruthMines.Results.PlanarHappyEndingProblem
