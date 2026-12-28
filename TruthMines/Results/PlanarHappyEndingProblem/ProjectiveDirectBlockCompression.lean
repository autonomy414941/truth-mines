module

public import TruthMines.Results.PlanarHappyEndingProblem.NonagonWeightedBlockBound

/-!
# Direct Projective 4-Cap Block Compression and Sharpened Nonagon Bound (`ES(9) ≤ 1384`)

This module lifts two-sided row-width profile encoding and horizontal `4`-cap block compression
directly to the full projective hull-root class `Q_n` (`AvoidsCapAndGon n (n - 1) cfg`, avoiding
`(n - 1)`-caps and convex `n`-gons) without splitting off an uncompressed balanced cap-cup term
`C_n = C(2n - 6, n - 3)`, and proves in pure Lean 4 kernel (`0 sorry`, `0` extra `axiom`,
`0 native_decide`) the sharpened explicit nonagon upper bound **`ES(9) ≤ 1384`**
(`erdos_szekeres_9_le_1384`):

1. **Direct Projective Profile Injection (`n ≥ 5`)**:
   - Defines `aLabQ cfg n u v = (n - 1) - capStartLen cfg u v ∈ [1, n - 3]` alongside
     `bLab cfg u v = cupEndLen cfg u v - 1 ∈ [1, n - 2]`, encoding any configuration
     `AvoidsCapAndGon n (n - 1) cfg` injectively into `antitoneProfiles (n - 3) (n - 2)` of
     cardinality `C(2n - 5, n - 2)` (`projectiveProfile_mem_and_step`,
     `projectiveProfile_injective`).
2. **Unrestricted Projective Horizontal `4`-Cap Block Maps (`ValidProjectiveBlockMap n`, `n ≥ 6`)**:
   - Proves that every `T : ValidProjectiveBlockMap n` embeds `antitoneProfiles 2 (n - 2)` (`C(n, 2)`
     states) injectively into `antitoneProfiles (n - 3) (n - 2)` with at most `C(n - 1, 2) + 1`
     occupied profiles (`occupied_in_projBlock_le_4cap`), forcing at least `n - 2` missing profiles
     per projective block (`missing_in_projBlock_ge`).
3. **Explicit `1575`-Block Weighted Certificate Proving `Q_9 ≤ 1382` and `ES(9) ≤ 1384`**:
   - Certifies in the pure Lean 4 kernel (`verifyWeightedProjBlocks9_certProj9`,
     `verifyWeightedProjBlocks9_sound`) an integer-weighted family `certProj9` of `1575` valid
     `7`-row projective block maps inside the `1716`-state universe `antitoneProfiles 6 7`, with
     total weight `sumW = 238319` and maximum pointwise coverage `maxCov = 5007`
     (`7 × 238319 = 1668233 > 1667331 = 333 × 5007`), forcing at least `334` missing projective
     profiles (`Q_9 ≤ 1716 - 334 = 1382`) and **`ES(9) ≤ 1384`** (`124` points below
     Nassajian Mojarrad & Vlachos 2016's `1508`, and `59` points below `erdos_szekeres_9_le_1443`).
-/

set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace TruthMines.Results.PlanarHappyEndingProblem

open scoped Classical
open OrderedPlanarConfig

/-! ## Section A: Direct Projective Two-Sided Profile Injection (`Q_n`, `n ≥ 5`) -/

/-- Projective horizontal coordinate `aLabQ cfg n u v = (n - 1) - capStartLen cfg u v ∈ [1, n - 3]`
for configurations avoiding `(n - 1)`-caps. -/
noncomputable def aLabQ {N : ℕ} (cfg : OrderedPlanarConfig N) (n : ℕ) (u v : Fin N) : ℕ :=
  (n - 1) - capStartLen cfg u v

lemma aLabQ_bLab_props {N n : ℕ} (hn : 5 ≤ n) {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsCapAndGon n (n - 1) cfg) :
    (∀ {u v : Fin N}, u < v →
      1 ≤ aLabQ cfg n u v ∧ aLabQ cfg n u v ≤ n - 3 ∧
      1 ≤ bLab cfg u v ∧ bLab cfg u v ≤ n - 2) ∧
    (∀ {t u v : Fin N}, CapTriple cfg t u v → aLabQ cfg n t u < aLabQ cfg n u v) ∧
    (∀ {t u v : Fin N}, CupTriple cfg t u v → bLab cfg t u < bLab cfg u v) := by
  have hNoCupN : ¬ HasNCup cfg n := by
    rintro ⟨U, hU, hLen⟩
    exact hAvoid.2 (hasConvexNGon_of_isCupChain hU hLen)
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    obtain ⟨hC2, hCM, _⟩ := capStartLen_spec cfg (a := n - 1) (by omega) hAvoid.1 huv
    obtain ⟨hU2, hUM, _⟩ := cupEndLen_spec cfg (b := n) (by omega) hNoCupN huv
    unfold aLabQ bLab
    exact ⟨by omega, by omega, by omega, by omega⟩
  · intro t u v hCap
    obtain ⟨hC2_tu, hCM_tu, _⟩ := capStartLen_spec cfg (a := n - 1) (by omega) hAvoid.1 hCap.1
    obtain ⟨hC2_uv, hCM_uv, A, hACap, hALen⟩ :=
      capStartLen_spec cfg (a := n - 1) (by omega) hAvoid.1 hCap.2.1
    have hExt : IsCapChain cfg (t :: u :: v :: A) := IsCapChain.cons t u v A hCap hACap
    have hBdd : BddAbove {k : ℕ | ∃ B : List (Fin N),
        IsCapChain cfg (t :: u :: B) ∧ (t :: u :: B).length = k} := by
      refine ⟨n - 2, fun k hk => ?_⟩
      rcases hk with ⟨B, hB, rfl⟩
      by_contra hGt
      have hGe : n - 1 ≤ (t :: u :: B).length := by omega
      have hRed := (OrderedTripleColoring.ofPlanar_isRedCap_iff cfg (t :: u :: B)).mpr hB
      have hTake := (OrderedTripleColoring.ofPlanar_isRedCap_iff cfg _).mp
        (OrderedTripleColoring.isRedCap_take (n - 1) hRed)
      exact hAvoid.1 ⟨_, hTake, by rw [List.length_take]; omega⟩
    have hGe : capStartLen cfg u v + 1 ≤ capStartLen cfg t u :=
      le_csSup hBdd ⟨v :: A, hExt, by simp at hALen ⊢; omega⟩
    unfold aLabQ
    omega
  · intro t u v hCup
    obtain ⟨hU2_tu, _, U, hUCup, hULen⟩ :=
      cupEndLen_spec cfg (b := n) (by omega) hNoCupN hCup.1
    obtain ⟨_, hUM_uv, _⟩ :=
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

/-- Direct projective row-width profile `w_v ∈ antitoneProfiles (n - 3) (n - 2)` attached to
vertex `v : Fin N` of a configuration `AvoidsCapAndGon n (n - 1) cfg`. -/
noncomputable def projectiveProfile {N n : ℕ} (cfg : OrderedPlanarConfig N) (hn : 5 ≤ n)
    (hAvoid : AvoidsCapAndGon n (n - 1) cfg) (v : Fin N) :
    Fin (n - 2) → Fin (n - 3 + 1) := fun ρ =>
  let S := (Finset.univ.filter (fun u : Fin N => u < v ∧ ρ.1 + 1 ≤ bLab cfg u v)).image
    (fun u => aLabQ cfg n u v)
  if hNe : S.Nonempty then
    ⟨S.max' hNe, by
      obtain ⟨u, huFilter, hEqMax⟩ := Finset.mem_image.mp (Finset.max'_mem S hNe)
      have huv : u < v := (Finset.mem_filter.mp huFilter).2.1
      have hProps := (aLabQ_bLab_props hn hAvoid).1 huv
      omega⟩
  else ⟨0, by omega⟩

lemma projectiveProfile_mem_and_step {N n : ℕ} (cfg : OrderedPlanarConfig N) (hn : 5 ≤ n)
    (hAvoid : AvoidsCapAndGon n (n - 1) cfg) :
    (∀ v : Fin N, projectiveProfile cfg hn hAvoid v ∈ antitoneProfiles (n - 3) (n - 2)) ∧
    (∀ {u v : Fin N} (huv : u < v),
      let b := bLab cfg u v
      have hb : b - 1 < n - 2 := by have := (aLabQ_bLab_props hn hAvoid).1 huv; omega
      (projectiveProfile cfg hn hAvoid u ⟨b - 1, hb⟩).1 < aLabQ cfg n u v ∧
      aLabQ cfg n u v ≤ (projectiveProfile cfg hn hAvoid v ⟨b - 1, hb⟩).1) := by
  have ⟨hBds, hCapGrow, hCupGrow⟩ := aLabQ_bLab_props hn hAvoid
  refine ⟨?_, ?_⟩
  · intro v
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro r₁ r₂ hr
    change (projectiveProfile cfg hn hAvoid v r₂).1 ≤ (projectiveProfile cfg hn hAvoid v r₁).1
    unfold projectiveProfile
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
    have hb : bLab cfg u v - 1 < n - 2 := by omega
    let ρ : Fin (n - 2) := ⟨bLab cfg u v - 1, hb⟩
    have hρEq : ρ.1 + 1 = bLab cfg u v := by dsimp [ρ]; omega
    constructor
    · by_contra hNotLt
      have hLeU : aLabQ cfg n u v ≤ (projectiveProfile cfg hn hAvoid u ρ).1 := le_of_not_gt hNotLt
      unfold projectiveProfile at hLeU
      let Su := (Finset.univ.filter (fun t : Fin N => t < u ∧ ρ.1 + 1 ≤ bLab cfg t u)).image
        (fun t => aLabQ cfg n t u)
      change aLabQ cfg n u v ≤
        (if hNe : Su.Nonempty then (⟨Su.max' hNe, _⟩ : Fin (n - 3 + 1)) else ⟨0, _⟩).1 at hLeU
      split_ifs at hLeU with hNe
      · dsimp at hLeU
        obtain ⟨t, htFilter, htMax⟩ := Finset.mem_image.mp (Finset.max'_mem Su hNe)
        have ⟨htu, hbtu⟩ := (Finset.mem_filter.mp htFilter).2
        rw [hρEq] at hbtu
        have hatu : aLabQ cfg n u v ≤ aLabQ cfg n t u := by omega
        rcases cfg.cupTriple_or_capTriple htu huv with hCup | hCap
        · have := hCupGrow hCup; omega
        · have := hCapGrow hCap; omega
      · dsimp at hLeU; omega
    · unfold projectiveProfile
      let Sv := (Finset.univ.filter (fun x : Fin N => x < v ∧ ρ.1 + 1 ≤ bLab cfg x v)).image
        (fun x => aLabQ cfg n x v)
      have hInSv : aLabQ cfg n u v ∈ Sv :=
        Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, by omega⟩, rfl⟩
      have hNe : Sv.Nonempty := ⟨_, hInSv⟩
      change aLabQ cfg n u v ≤
        (if h : Sv.Nonempty then (⟨Sv.max' h, _⟩ : Fin (n - 3 + 1)) else ⟨0, _⟩).1
      simp only [hNe, ↓reduceDIte]
      exact Finset.le_max' Sv _ hInSv

lemma projectiveProfile_injective {N n : ℕ} (cfg : OrderedPlanarConfig N) (hn : 5 ≤ n)
    (hAvoid : AvoidsCapAndGon n (n - 1) cfg) :
    Function.Injective (projectiveProfile cfg hn hAvoid) := by
  obtain ⟨_, hStep⟩ := projectiveProfile_mem_and_step cfg hn hAvoid
  intro x y hEq
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨hLt, _⟩ := hStep hxy
    rw [hEq] at hLt; omega
  · rfl
  · obtain ⟨hLt, _⟩ := hStep hyx
    rw [← hEq] at hLt; omega

/-! ## Section B: Unrestricted Projective Horizontal 4-Cap Block Maps (`n ≥ 6`) -/

private lemma proj_fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  rcases c with ⟨_ | _ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

/-- Horizontal `[2] × [n - 2]` row-triple threshold map directly into the projective profile grid
`[n - 3] × [n - 2]` (requiring no top-row width-`1` exclusion). -/
structure ValidProjectiveBlockMap (n : ℕ) where
  val : Fin (n - 2) → Fin 3 → ℕ
  strict_row : ∀ r : Fin (n - 2),
    val r 0 < val r 1 ∧ val r 1 < val r 2 ∧ val r 2 ≤ n - 3
  antitone_row : ∀ (r₁ r₂ : Fin (n - 2)) (c : Fin 3),
    r₁ ≤ r₂ → val r₂ c ≤ val r₁ c
  cross_step : ∀ (r₁ r₂ : Fin (n - 2)),
    r₁ < r₂ →
    val r₂ 1 ≤ val r₁ 0 + 1 ∧ val r₂ 2 ≤ val r₁ 1 + 1

lemma ValidProjectiveBlockMap.mono_col {n : ℕ} (T : ValidProjectiveBlockMap n)
    (r : Fin (n - 2)) {c₁ c₂ : Fin 3} (hc : c₁ ≤ c₂) :
    T.val r c₁ ≤ T.val r c₂ := by
  have hs := T.strict_row r
  have hle : c₁.1 ≤ c₂.1 := hc
  rcases proj_fin3_cases c₁ with rfl | rfl | rfl <;>
  rcases proj_fin3_cases c₂ with rfl | rfl | rfl <;>
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hle <;> omega

lemma ValidProjectiveBlockMap.le_width {n : ℕ} (T : ValidProjectiveBlockMap n)
    (r : Fin (n - 2)) (c : Fin 3) :
    T.val r c ≤ n - 3 := by
  have hs := T.strict_row r
  have hm := T.mono_col r (show c ≤ 2 by change c.1 ≤ 2; have := c.2; omega)
  omega

/-- Embedding of `[2] × [n - 2]` profiles into `[n - 3] × [n - 2]` induced by `T`. -/
def projBlockProfileMap {n : ℕ} (T : ValidProjectiveBlockMap n)
    (u : Fin (n - 2) → Fin 3) : Fin (n - 2) → Fin (n - 3 + 1) :=
  fun r => ⟨T.val r (u r), Nat.lt_succ_of_le (T.le_width r (u r))⟩

lemma projBlockProfileMap_injective {n : ℕ} (T : ValidProjectiveBlockMap n) :
    Function.Injective (projBlockProfileMap T) := by
  intro u₁ u₂ hEq
  funext r
  have hAt : T.val r (u₁ r) = T.val r (u₂ r) := Fin.ext_iff.mp (congrFun hEq r)
  have hs := T.strict_row r
  rcases proj_fin3_cases (u₁ r) with h1 | h1 | h1 <;>
  rcases proj_fin3_cases (u₂ r) with h2 | h2 | h2 <;>
  rw [h1, h2] at hAt ⊢ <;> omega

lemma projBlockProfileMap_mem_antitone {n : ℕ} (T : ValidProjectiveBlockMap n)
    {u : Fin (n - 2) → Fin 3} (hu : u ∈ antitoneProfiles 2 (n - 2)) :
    projBlockProfileMap T u ∈ antitoneProfiles (n - 3) (n - 2) := by
  have huAnti := (Finset.mem_filter.mp hu).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r₁ r₂ hr => ?_⟩
  change T.val r₂ (u r₂) ≤ T.val r₁ (u r₁)
  exact le_trans (T.mono_col r₂ (huAnti r₁ r₂ hr)) (T.antitone_row r₁ r₂ (u r₁) hr)

/-- Image finset `Im(T) ⊆ antitoneProfiles (n - 3) (n - 2)` of a projective `4`-cap block map. -/
def projBlockImage {n : ℕ} (T : ValidProjectiveBlockMap n) :
    Finset (Fin (n - 2) → Fin (n - 3 + 1)) :=
  (antitoneProfiles 2 (n - 2)).image (projBlockProfileMap T)

lemma projBlockImage_subset_antitone {n : ℕ} (T : ValidProjectiveBlockMap n) :
    projBlockImage T ⊆ antitoneProfiles (n - 3) (n - 2) := by
  intro w hw
  rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
  exact projBlockProfileMap_mem_antitone T hu

lemma card_projBlockImage {n : ℕ} (hn : 6 ≤ n) (T : ValidProjectiveBlockMap n) :
    (projBlockImage T).card = n.choose 2 := by
  dsimp [projBlockImage]
  rw [Finset.card_image_of_injective _ (projBlockProfileMap_injective T),
    card_antitoneProfiles 2 (n - 2), ← Nat.choose_symm (by omega : n - 2 ≤ 2 + (n - 2))]
  have h1 : 2 + (n - 2) = n := by omega
  have h2 : (2 + (n - 2)) - (n - 2) = 2 := by omega
  rw [h2]; rw [h1]

/-- **Projective Horizontal `4`-Cap Block Occupation Lemma (`n ≥ 6`)**:
For any valid projective block map `T : ValidProjectiveBlockMap n` and any configuration
`AvoidsCapAndGon n (n - 1) cfg`, at most `(n - 1).choose 2 + 1` vertices have projective profiles
in `projBlockImage T`. -/
theorem occupied_in_projBlock_le_4cap {N n : ℕ} (hn : 6 ≤ n) {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsCapAndGon n (n - 1) cfg) (T : ValidProjectiveBlockMap n) :
    (Finset.univ.filter (fun v : Fin N =>
      projectiveProfile cfg (by omega) hAvoid v ∈ projBlockImage T)).card ≤
      (n - 1).choose 2 + 1 := by
  let prof := projectiveProfile cfg (by omega) hAvoid
  let Im := projBlockImage T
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
    exact hAvoid.2 (hasConvexNGon_of_restrictFinset (hasConvexNGon_of_isCupChain hU hLen))
  have hNoGonVm : ¬ HasConvexNGon n (cfg.restrictFinset Vm).pointFinset :=
    fun hG => hAvoid.2 (hasConvexNGon_of_restrictFinset hG)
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
      have hPre : ∀ x ∈ Vm, ∃ u ∈ antitoneProfiles 2 (n - 2), prof x = projBlockProfileMap T u := by
        intro x hx
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hx).2 with ⟨u, hu, hEq⟩
        exact ⟨u, hu, hEq.symm⟩
      obtain ⟨u₁, hu₁, hP1⟩ := hPre v₁ (hA'Mem v₁ (by simp))
      obtain ⟨u₂, hu₂, hP2⟩ := hPre v₂ (hA'Mem v₂ (by simp))
      obtain ⟨u₃, hu₃, hP3⟩ := hPre v₃ (hA'Mem v₃ (by simp))
      obtain ⟨u₄, hu₄, hP4⟩ := hPre v₄ (hA'Mem v₄ (by simp))
      have ⟨hBds, hCapGrow, _⟩ := aLabQ_bLab_props (by omega : 5 ≤ n) hAvoid
      obtain ⟨_, hStep⟩ := projectiveProfile_mem_and_step cfg (by omega : 5 ≤ n) hAvoid
      let compIdx (x y : Fin N) (hb : bLab cfg x y - 1 < n - 2) : ℕ :=
        if aLabQ cfg n x y ≤ T.val ⟨bLab cfg x y - 1, hb⟩ 1 then 1 else 2
      have hCompBounds : ∀ {x y : Fin N} {ux uy : Fin (n - 2) → Fin 3}
          (hxy : x < y) (hb : bLab cfg x y - 1 < n - 2),
          prof x = projBlockProfileMap T ux →
          prof y = projBlockProfileMap T uy →
          1 ≤ compIdx x y hb ∧ compIdx x y hb ≤ 2 ∧
          (ux ⟨bLab cfg x y - 1, hb⟩).1 + 1 ≤ compIdx x y hb ∧
          compIdx x y hb ≤ (uy ⟨bLab cfg x y - 1, hb⟩).1 ∧
          (if compIdx x y hb = 1 then T.val ⟨bLab cfg x y - 1, hb⟩ 0
           else T.val ⟨bLab cfg x y - 1, hb⟩ 1) < aLabQ cfg n x y ∧
          aLabQ cfg n x y ≤
            (if compIdx x y hb = 1 then T.val ⟨bLab cfg x y - 1, hb⟩ 1
             else T.val ⟨bLab cfg x y - 1, hb⟩ 2) := by
        intro x y ux uy hxy hb hPx hPy
        obtain ⟨hLt, hLe⟩ := hStep hxy
        change (prof x ⟨bLab cfg x y - 1, hb⟩).1 < aLabQ cfg n x y at hLt
        change aLabQ cfg n x y ≤ (prof y ⟨bLab cfg x y - 1, hb⟩).1 at hLe
        rw [hPx] at hLt; rw [hPy] at hLe
        change T.val ⟨bLab cfg x y - 1, hb⟩ (ux ⟨bLab cfg x y - 1, hb⟩) < aLabQ cfg n x y at hLt
        change aLabQ cfg n x y ≤ T.val ⟨bLab cfg x y - 1, hb⟩ (uy ⟨bLab cfg x y - 1, hb⟩) at hLe
        have hs := T.strict_row ⟨bLab cfg x y - 1, hb⟩
        have hux_cases := proj_fin3_cases (ux ⟨bLab cfg x y - 1, hb⟩)
        have huy_cases := proj_fin3_cases (uy ⟨bLab cfg x y - 1, hb⟩)
        by_cases hLe1 : aLabQ cfg n x y ≤ T.val ⟨bLab cfg x y - 1, hb⟩ 1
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
          prof x = projBlockProfileMap T ux →
          prof y = projBlockProfileMap T uy →
          prof z = projBlockProfileMap T uz →
          compIdx x y hb₁ < compIdx y z hb₂ := by
        intro x y z ux uy uz hCap hb₁ hb₂ huyMem hPx hPy hPz
        have huyAnti := (Finset.mem_filter.mp huyMem).2
        obtain ⟨h1_lo, h1_hi, _, hi1_uy, hF1_lt, _⟩ := hCompBounds hCap.1 hb₁ hPx hPy
        obtain ⟨h2_lo, h2_hi, huy_i2, _, _, hF2_le⟩ := hCompBounds hCap.2.1 hb₂ hPy hPz
        have haLt : aLabQ cfg n x y < aLabQ cfg n y z := hCapGrow hCap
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
        · omega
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

/-- Every valid projective block image `projBlockImage T` misses at least `n - 2` profiles from the
occupied projective profile image (`n ≥ 6`). -/
theorem missing_in_projBlock_ge {N n : ℕ} (hn : 6 ≤ n) {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsCapAndGon n (n - 1) cfg) (T : ValidProjectiveBlockMap n) :
    n - 2 ≤ ((antitoneProfiles (n - 3) (n - 2) \
      Finset.univ.image (projectiveProfile cfg (by omega) hAvoid)) ∩ projBlockImage T).card := by
  let prof := projectiveProfile cfg (by omega) hAvoid
  let occ := Finset.univ.image prof
  let Im := projBlockImage T
  have hImSub : Im ⊆ antitoneProfiles (n - 3) (n - 2) := projBlockImage_subset_antitone T
  have hImCard : Im.card = n.choose 2 := card_projBlockImage hn T
  have hOccInIm : (Im ∩ occ).card ≤ (n - 1).choose 2 + 1 := by
    let Vm := Finset.univ.filter (fun v : Fin N => prof v ∈ Im)
    have hSub : Im ∩ occ ⊆ Vm.image prof := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwIm, hwOcc⟩
      rcases Finset.mem_image.mp hwOcc with ⟨v, _, rfl⟩
      exact Finset.mem_image_of_mem prof (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwIm⟩)
    calc (Im ∩ occ).card ≤ (Vm.image prof).card := Finset.card_le_card hSub
      _ ≤ Vm.card := Finset.card_image_le
      _ ≤ (n - 1).choose 2 + 1 := occupied_in_projBlock_le_4cap hn hAvoid T
  have hSdiffEq : Im \ occ = (antitoneProfiles (n - 3) (n - 2) \ occ) ∩ Im := by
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

/-! ## Section C: Pure-Kernel Verifier and 1575-Block Certificate for `ES(9) ≤ 1384` -/

def validProjBlockRows (maxW : Nat) : List RowTriple → Bool
  | [] => false
  | [t] => validRowTriple maxW t
  | t1 :: t2 :: rest =>
    validRowTriple maxW t1 && validRowStep t1 t2 && validProjBlockRows maxW (t2 :: rest)

def validAllProjCerts (maxW numRows : Nat) : List (Nat × List RowTriple) → Nat → Option Nat
  | [], acc => some acc
  | (wt, rows) :: cs, acc =>
    if Nat.beq rows.length numRows && validProjBlockRows maxW rows then
      validAllProjCerts maxW numRows cs (acc + wt)
    else none

inductive PascalTrie : Type
  | leaf (cov : Nat) : PascalTrie
  | onlyZero (sub : PascalTrie) : PascalTrie
  | split (w : Nat) (pickTop : PascalTrie) (dropTop : PascalTrie) : PascalTrie

def zeroPascalTrie : Nat → Nat → Nat → PascalTrie
  | 0, _, _ => .leaf 0
  | _, 0, _ => .leaf 0
  | b + 1, r + 1, 0 => .onlyZero (zeroPascalTrie b r 0)
  | b + 1, r + 1, w + 1 => .split w (zeroPascalTrie b r (w + 1)) (zeroPascalTrie b (r + 1) w)
termination_by structural b => b

def addBlockPascalTrie (wt : Nat) : PascalTrie → Nat → List RowTriple → PascalTrie
  | .leaf cov, _, [] => .leaf (cov + wt)
  | .leaf cov, _, _ :: _ => .leaf cov
  | .onlyZero sub, _, [] => .onlyZero sub
  | .onlyZero sub, _, (a, _, _) :: ts =>
    if Nat.beq a 0 then .onlyZero (addBlockPascalTrie wt sub 0 ts)
    else .onlyZero sub
  | .split w pickTop dropTop, _, [] => .split w pickTop dropTop
  | .split w pickTop dropTop, maxC, (a, b, c) :: ts =>
    let topVal := w + 1
    let pickTop' :=
      if Nat.ble 2 maxC && Nat.beq topVal c then
        addBlockPascalTrie wt pickTop 2 ts
      else if Nat.ble 1 maxC && Nat.beq topVal b then
        addBlockPascalTrie wt pickTop 1 ts
      else if Nat.beq topVal a then
        addBlockPascalTrie wt pickTop 0 ts
      else
        pickTop
    let dropTop' :=
      if Nat.ble a w then
        addBlockPascalTrie wt dropTop maxC ((a, b, c) :: ts)
      else
        dropTop
    .split w pickTop' dropTop'
termination_by structural tr => tr

def mergePascalTrie : PascalTrie → PascalTrie → PascalTrie
  | .leaf c1, .leaf c2 => .leaf (c1 + c2)
  | .onlyZero s1, .onlyZero s2 => .onlyZero (mergePascalTrie s1 s2)
  | .split w p1 d1, .split _ p2 d2 => .split w (mergePascalTrie p1 p2) (mergePascalTrie d1 d2)
  | t1, _ => t1
termination_by structural t1 => t1

def addChunkPascalTrie : List (Nat × List RowTriple) → PascalTrie → PascalTrie
  | [], tr => tr
  | (wt, rows) :: cs, tr => addChunkPascalTrie cs (addBlockPascalTrie wt tr 2 rows)

def allPascalTrieLe (maxCov : Nat) : PascalTrie → Bool
  | .leaf cov => Nat.ble cov maxCov
  | .onlyZero sub => allPascalTrieLe maxCov sub
  | .split _ pickTop dropTop => allPascalTrieLe maxCov pickTop && allPascalTrieLe maxCov dropTop
termination_by structural tr => tr

def verifyWeightedProjQuarters9
    (q1 q2 q3 q4 : List (Nat × List RowTriple))
    (maxCov saving : Nat) : Bool :=
  let certs := q1 ++ q2 ++ q3 ++ q4
  natLt 0 maxCov &&
  match validAllProjCerts 6 7 certs 0 with
  | none => false
  | some sumW =>
    let z := zeroPascalTrie 13 7 6
    let t12 := mergePascalTrie (addChunkPascalTrie q1 z) (addChunkPascalTrie q2 z)
    let t34 := mergePascalTrie (addChunkPascalTrie q3 z) (addChunkPascalTrie q4 z)
    natLt (saving * maxCov) (7 * sumW) &&
    allPascalTrieLe maxCov (mergePascalTrie t12 t34)

def certProj9_1 : List (Nat × List (Nat × Nat × Nat)) := [
  (2167, [(0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (714, [(0, 1, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (589, [(0, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (201, [(0, 2, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (263, [(0, 3, 5), (0, 1, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (1061, [(0, 3, 6), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (6, [(0, 5, 6), (0, 1, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (188, [(1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (502, [(1, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (654, [(1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (610, [(1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (62, [(1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (387, [(1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (681, [(1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (142, [(1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (432, [(1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (258, [(1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (108, [(1, 2, 5), (1, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (8, [(1, 2, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (204, [(1, 2, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (38, [(1, 2, 6), (1, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (47, [(1, 2, 6), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (173, [(1, 2, 6), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (152, [(1, 2, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (134, [(1, 2, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (150, [(1, 3, 4), (0, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (580, [(1, 3, 4), (0, 2, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (20, [(1, 3, 4), (1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (406, [(1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (479, [(1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (100, [(1, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (479, [(1, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (269, [(1, 3, 5), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (499, [(1, 3, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (146, [(1, 3, 5), (1, 2, 4), (1, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (216, [(1, 3, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (337, [(1, 3, 6), (1, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (232, [(1, 3, 6), (1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (202, [(1, 3, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (202, [(1, 3, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (79, [(1, 3, 6), (1, 2, 4), (1, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (250, [(1, 3, 6), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (8, [(1, 3, 6), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (147, [(1, 3, 6), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (193, [(1, 4, 5), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (114, [(1, 4, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (192, [(1, 4, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (283, [(1, 4, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (573, [(1, 4, 5), (1, 2, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (79, [(1, 4, 5), (1, 2, 4), (0, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)])
]

def certProj9_2 : List (Nat × List (Nat × Nat × Nat)) := [
  (39, [(1, 4, 5), (1, 2, 5), (0, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (116, [(1, 4, 5), (1, 2, 5), (1, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (358, [(1, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (156, [(1, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (105, [(1, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (384, [(1, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (62, [(1, 4, 6), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (99, [(1, 4, 6), (0, 2, 4), (0, 1, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (39, [(1, 4, 6), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (32, [(1, 4, 6), (1, 2, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (476, [(1, 5, 6), (0, 1, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (564, [(1, 5, 6), (0, 1, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (24, [(1, 5, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (166, [(1, 5, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (228, [(1, 5, 6), (1, 2, 5), (0, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (19, [(1, 5, 6), (1, 2, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (91, [(1, 5, 6), (1, 2, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (106, [(1, 5, 6), (1, 2, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (751, [(1, 5, 6), (1, 2, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (373, [(2, 3, 4), (0, 1, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (123, [(2, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (259, [(2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (846, [(2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (197, [(2, 3, 4), (1, 2, 4), (1, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (34, [(2, 3, 4), (1, 2, 4), (1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (262, [(2, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (813, [(2, 3, 4), (1, 3, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (138, [(2, 3, 4), (1, 3, 4), (0, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (70, [(2, 3, 4), (1, 3, 4), (0, 2, 4), (0, 1, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (121, [(2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (366, [(2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (159, [(2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (583, [(2, 3, 4), (2, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (196, [(2, 3, 4), (2, 3, 4), (0, 2, 4), (0, 1, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (166, [(2, 3, 4), (2, 3, 4), (0, 3, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (223, [(2, 3, 4), (2, 3, 4), (1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (33, [(2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (90, [(2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (27, [(2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (67, [(2, 3, 4), (2, 3, 4), (1, 2, 4), (1, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (187, [(2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (50, [(2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (101, [(2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (126, [(2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (35, [(2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (93, [(2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (158, [(2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (744, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (257, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (229, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2)])
]

def certProj9_3 : List (Nat × List (Nat × Nat × Nat)) := [
  (475, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (97, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (294, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (547, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (86, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (16, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (336, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2)]),
  (232, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (170, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (262, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (159, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (0, 1, 3), (0, 1, 2)]),
  (346, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (344, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (207, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (67, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (97, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 4), (0, 2, 3), (0, 1, 2)]),
  (314, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 1, 2), (0, 1, 2)]),
  (131, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3), (0, 1, 2)]),
  (126, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3), (0, 1, 3)]),
  (137, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (0, 2, 3)]),
  (560, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3)]),
  (383, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 1, 3), (0, 1, 2)]),
  (234, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 2, 3), (0, 1, 2)]),
  (309, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 1, 2)]),
  (81, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3)]),
  (125, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4)]),
  (783, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4)]),
  (470, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4)]),
  (970, [(2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (332, [(2, 3, 5), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (197, [(2, 3, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (81, [(2, 3, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (166, [(2, 3, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (39, [(2, 3, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (258, [(2, 3, 5), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (98, [(2, 3, 5), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (205, [(2, 3, 5), (2, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (538, [(2, 3, 5), (2, 3, 4), (0, 3, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (242, [(2, 3, 5), (2, 3, 4), (1, 2, 4), (0, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (143, [(2, 3, 5), (2, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (191, [(2, 3, 5), (2, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (50, [(2, 3, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (244, [(2, 3, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (220, [(2, 3, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (51, [(2, 3, 5), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (119, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (0, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (242, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (0, 2, 4), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (43, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 2, 4), (1, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (30, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 2, 4), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (97, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2)])
]

def certProj9_4 : List (Nat × List (Nat × Nat × Nat)) := [
  (97, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (43, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (90, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (103, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (0, 2, 3), (0, 1, 2)]),
  (175, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3)]),
  (356, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (6, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4), (0, 1, 4), (0, 1, 2)]),
  (103, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 1, 2), (0, 1, 2)]),
  (201, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3), (0, 2, 3)]),
  (173, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3)]),
  (132, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 1, 4), (0, 1, 2)]),
  (412, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4), (0, 1, 3)]),
  (314, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 3), (0, 1, 2)]),
  (133, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3)]),
  (360, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4)]),
  (373, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4)]),
  (181, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4)]),
  (478, [(2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (128, [(2, 3, 6), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (44, [(2, 3, 6), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (112, [(2, 3, 6), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (20, [(2, 3, 6), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (185, [(2, 3, 6), (2, 3, 4), (0, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (456, [(2, 3, 6), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (85, [(2, 3, 6), (2, 3, 4), (1, 2, 4), (0, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (149, [(2, 3, 6), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (333, [(2, 3, 6), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (66, [(2, 3, 6), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (108, [(2, 3, 6), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (96, [(2, 3, 6), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (269, [(2, 3, 6), (2, 3, 4), (2, 3, 4), (0, 3, 4), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (177, [(2, 3, 6), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (166, [(2, 3, 6), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (0, 1, 2), (0, 1, 2)]),
  (180, [(2, 3, 6), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 1, 3)]),
  (179, [(2, 3, 6), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3)]),
  (109, [(2, 3, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 2, 4), (0, 1, 2), (0, 1, 2)]),
  (105, [(2, 3, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 4), (0, 1, 2), (0, 1, 2)]),
  (242, [(2, 3, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 1, 4), (0, 1, 2)]),
  (2, [(2, 3, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 2, 3), (0, 1, 2)]),
  (407, [(2, 3, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3)]),
  (225, [(2, 3, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 2, 3), (0, 1, 2)]),
  (211, [(2, 3, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4), (0, 1, 2)]),
  (89, [(2, 3, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3)]),
  (106, [(2, 3, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 2, 3)]),
  (444, [(2, 3, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3)]),
  (301, [(2, 3, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4)]),
  (375, [(2, 3, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4)]),
  (779, [(2, 3, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (403, [(2, 4, 5), (0, 1, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (36, [(2, 4, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)])
]

def certProj9_5 : List (Nat × List (Nat × Nat × Nat)) := [
  (212, [(2, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (25, [(2, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (151, [(2, 4, 5), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (52, [(2, 4, 5), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (134, [(2, 4, 5), (1, 3, 5), (1, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (48, [(2, 4, 5), (1, 3, 5), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (15, [(2, 4, 5), (1, 3, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (314, [(2, 4, 5), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (83, [(2, 4, 5), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (40, [(2, 4, 5), (2, 3, 4), (2, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (106, [(2, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 2, 4), (0, 1, 2), (0, 1, 2)]),
  (22, [(2, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (44, [(2, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 3), (0, 2, 3)]),
  (255, [(2, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 4), (1, 2, 3)]),
  (55, [(2, 4, 5), (2, 3, 5), (0, 2, 4), (0, 1, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (83, [(2, 4, 5), (2, 3, 5), (1, 2, 4), (0, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (58, [(2, 4, 5), (2, 3, 5), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (352, [(2, 4, 5), (2, 3, 5), (2, 3, 4), (0, 3, 4), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (14, [(2, 4, 5), (2, 3, 5), (2, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (19, [(2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (38, [(2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (264, [(2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4), (0, 1, 3)]),
  (25, [(2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 4), (1, 2, 3)]),
  (366, [(2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4)]),
  (126, [(2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (227, [(2, 4, 6), (0, 3, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (192, [(2, 4, 6), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (31, [(2, 4, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (493, [(2, 4, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (270, [(2, 4, 6), (1, 2, 5), (1, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (46, [(2, 4, 6), (1, 3, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (106, [(2, 4, 6), (2, 3, 4), (0, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (107, [(2, 4, 6), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (140, [(2, 4, 6), (2, 3, 4), (1, 3, 4), (0, 1, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (181, [(2, 4, 6), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (32, [(2, 4, 6), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (220, [(2, 4, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (63, [(2, 4, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 4), (0, 2, 3), (0, 1, 2)]),
  (129, [(2, 4, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3), (0, 2, 3)]),
  (117, [(2, 4, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3)]),
  (150, [(2, 4, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 4), (0, 2, 3)]),
  (136, [(2, 4, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 1, 2)]),
  (235, [(2, 4, 6), (2, 3, 5), (1, 2, 4), (1, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (12, [(2, 4, 6), (2, 3, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (68, [(2, 4, 6), (2, 3, 5), (1, 3, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (41, [(2, 4, 6), (2, 3, 5), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (68, [(2, 4, 6), (2, 3, 5), (1, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (196, [(2, 4, 6), (2, 3, 5), (2, 3, 4), (0, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2)]),
  (14, [(2, 4, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2)]),
  (11, [(2, 4, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3)])
]

def certProj9_6 : List (Nat × List (Nat × Nat × Nat)) := [
  (13, [(2, 4, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 3)]),
  (180, [(2, 5, 6), (0, 1, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (118, [(2, 5, 6), (0, 2, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (554, [(2, 5, 6), (0, 3, 6), (0, 1, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (61, [(2, 5, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (103, [(2, 5, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (413, [(2, 5, 6), (1, 2, 6), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (121, [(2, 5, 6), (1, 2, 6), (1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (95, [(2, 5, 6), (1, 2, 6), (1, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (44, [(2, 5, 6), (1, 2, 6), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (10, [(2, 5, 6), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (188, [(2, 5, 6), (1, 3, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (11, [(2, 5, 6), (1, 3, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (56, [(2, 5, 6), (1, 3, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (2, [(2, 5, 6), (2, 3, 4), (1, 3, 4), (1, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (370, [(2, 5, 6), (2, 3, 4), (1, 3, 4), (1, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (249, [(2, 5, 6), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (41, [(2, 5, 6), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (21, [(2, 5, 6), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (121, [(2, 5, 6), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (19, [(2, 5, 6), (2, 3, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (54, [(2, 5, 6), (2, 3, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (58, [(2, 5, 6), (2, 3, 5), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (315, [(2, 5, 6), (2, 3, 5), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (158, [(2, 5, 6), (2, 3, 5), (2, 3, 4), (1, 3, 4), (0, 2, 4), (0, 1, 2), (0, 1, 2)]),
  (148, [(2, 5, 6), (2, 3, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (148, [(2, 5, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (32, [(2, 5, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (6, [(2, 5, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3), (0, 2, 3)]),
  (295, [(2, 5, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3)]),
  (164, [(2, 5, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3)]),
  (96, [(2, 5, 6), (2, 3, 6), (1, 2, 4), (0, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (160, [(2, 5, 6), (2, 3, 6), (1, 2, 4), (1, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (122, [(2, 5, 6), (2, 3, 6), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (68, [(2, 5, 6), (2, 3, 6), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (45, [(2, 5, 6), (2, 3, 6), (2, 3, 4), (1, 3, 4), (1, 2, 4), (0, 2, 3), (0, 1, 3)]),
  (46, [(2, 5, 6), (2, 3, 6), (2, 3, 4), (2, 3, 4), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (46, [(2, 5, 6), (2, 3, 6), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 2, 3), (0, 1, 2)]),
  (9, [(2, 5, 6), (2, 3, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 4), (0, 1, 3)]),
  (7, [(2, 5, 6), (2, 3, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 2, 4)]),
  (117, [(3, 4, 5), (0, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (659, [(3, 4, 5), (0, 4, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (264, [(3, 4, 5), (0, 4, 5), (0, 1, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (179, [(3, 4, 5), (1, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (50, [(3, 4, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (28, [(3, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (152, [(3, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (242, [(3, 4, 5), (1, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (220, [(3, 4, 5), (1, 3, 5), (0, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (89, [(3, 4, 5), (1, 3, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3)])
]

def certProj9_7 : List (Nat × List (Nat × Nat × Nat)) := [
  (17, [(3, 4, 5), (1, 3, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (115, [(3, 4, 5), (1, 3, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (19, [(3, 4, 5), (1, 4, 5), (0, 1, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (201, [(3, 4, 5), (1, 4, 5), (0, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (65, [(3, 4, 5), (1, 4, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (139, [(3, 4, 5), (1, 4, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (149, [(3, 4, 5), (1, 4, 5), (1, 2, 5), (1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (110, [(3, 4, 5), (1, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (151, [(3, 4, 5), (1, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (277, [(3, 4, 5), (1, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (156, [(3, 4, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (18, [(3, 4, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (83, [(3, 4, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (50, [(3, 4, 5), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (42, [(3, 4, 5), (2, 3, 4), (2, 3, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (167, [(3, 4, 5), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (2, [(3, 4, 5), (2, 3, 4), (2, 3, 4), (1, 2, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (171, [(3, 4, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 1, 2)]),
  (18, [(3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 2, 4), (0, 1, 3), (0, 1, 2)]),
  (15, [(3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 2, 4)]),
  (37, [(3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 1, 3)]),
  (84, [(3, 4, 5), (2, 3, 5), (0, 3, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (105, [(3, 4, 5), (2, 3, 5), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (180, [(3, 4, 5), (2, 3, 5), (1, 2, 4), (1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (38, [(3, 4, 5), (2, 3, 5), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (68, [(3, 4, 5), (2, 3, 5), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (122, [(3, 4, 5), (2, 3, 5), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (211, [(3, 4, 5), (2, 3, 5), (2, 3, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (15, [(3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (311, [(3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (107, [(3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 2, 4), (0, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (144, [(3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 2, 4), (1, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (182, [(3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 3, 4), (0, 2, 4), (0, 1, 2), (0, 1, 2)]),
  (82, [(3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (93, [(3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (54, [(3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (0, 3, 4), (0, 1, 4), (0, 1, 2)]),
  (110, [(3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (101, [(3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3)]),
  (225, [(3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 1, 2), (0, 1, 2)]),
  (165, [(3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 1, 4)]),
  (452, [(3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4)]),
  (79, [(3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (205, [(3, 4, 5), (2, 4, 5), (0, 3, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (79, [(3, 4, 5), (2, 4, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (40, [(3, 4, 5), (2, 4, 5), (1, 2, 5), (1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (163, [(3, 4, 5), (2, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (228, [(3, 4, 5), (2, 4, 5), (1, 3, 4), (1, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (64, [(3, 4, 5), (2, 4, 5), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (205, [(3, 4, 5), (2, 4, 5), (1, 3, 5), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (141, [(3, 4, 5), (2, 4, 5), (1, 3, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3)])
]

def certProj9_8 : List (Nat × List (Nat × Nat × Nat)) := [
  (306, [(3, 4, 5), (2, 4, 5), (1, 3, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (170, [(3, 4, 5), (2, 4, 5), (2, 3, 4), (0, 2, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (86, [(3, 4, 5), (2, 4, 5), (2, 3, 4), (1, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (87, [(3, 4, 5), (2, 4, 5), (2, 3, 4), (1, 3, 4), (0, 2, 4), (0, 1, 2), (0, 1, 2)]),
  (244, [(3, 4, 5), (2, 4, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (148, [(3, 4, 5), (2, 4, 5), (2, 3, 4), (2, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2)]),
  (156, [(3, 4, 5), (2, 4, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3)]),
  (15, [(3, 4, 5), (2, 4, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (0, 1, 3)]),
  (5, [(3, 4, 5), (2, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 1, 3)]),
  (25, [(3, 4, 5), (2, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4)]),
  (265, [(3, 4, 5), (2, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 4)]),
  (48, [(3, 4, 5), (2, 4, 5), (2, 3, 5), (1, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2)]),
  (159, [(3, 4, 5), (2, 4, 5), (2, 3, 5), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (53, [(3, 4, 5), (2, 4, 5), (2, 3, 5), (1, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3)]),
  (85, [(3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3), (0, 1, 2)]),
  (23, [(3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (1, 3, 4), (1, 2, 4), (0, 1, 3)]),
  (126, [(3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (0, 1, 2), (0, 1, 2)]),
  (410, [(3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4)]),
  (555, [(3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (187, [(3, 4, 5), (3, 4, 5), (0, 4, 5), (0, 1, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (110, [(3, 4, 5), (3, 4, 5), (1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (261, [(3, 4, 5), (3, 4, 5), (1, 2, 5), (0, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (153, [(3, 4, 5), (3, 4, 5), (1, 2, 5), (1, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (109, [(3, 4, 5), (3, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (95, [(3, 4, 5), (3, 4, 5), (1, 3, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (34, [(3, 4, 5), (3, 4, 5), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (96, [(3, 4, 5), (3, 4, 5), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (39, [(3, 4, 5), (3, 4, 5), (1, 3, 5), (0, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (161, [(3, 4, 5), (3, 4, 5), (1, 3, 5), (1, 2, 4), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (171, [(3, 4, 5), (3, 4, 5), (1, 3, 5), (1, 2, 4), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (71, [(3, 4, 5), (3, 4, 5), (1, 3, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (163, [(3, 4, 5), (3, 4, 5), (1, 3, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (153, [(3, 4, 5), (3, 4, 5), (1, 4, 5), (0, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (234, [(3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (132, [(3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 4), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (151, [(3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (128, [(3, 4, 5), (3, 4, 5), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (78, [(3, 4, 5), (3, 4, 5), (2, 3, 4), (1, 2, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (59, [(3, 4, 5), (3, 4, 5), (2, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (140, [(3, 4, 5), (3, 4, 5), (2, 3, 4), (1, 3, 4), (0, 2, 4), (0, 1, 2), (0, 1, 2)]),
  (111, [(3, 4, 5), (3, 4, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (86, [(3, 4, 5), (3, 4, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (16, [(3, 4, 5), (3, 4, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (184, [(3, 4, 5), (3, 4, 5), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 2, 3)]),
  (171, [(3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (33, [(3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 1, 3), (0, 1, 2)]),
  (75, [(3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (0, 1, 2)]),
  (35, [(3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (0, 1, 3)]),
  (154, [(3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 1, 3), (0, 1, 2)]),
  (74, [(3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 4), (0, 2, 3)])
]

def certProj9_9 : List (Nat × List (Nat × Nat × Nat)) := [
  (85, [(3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4)]),
  (121, [(3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4)]),
  (82, [(3, 4, 5), (3, 4, 5), (2, 3, 5), (0, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2)]),
  (67, [(3, 4, 5), (3, 4, 5), (2, 3, 5), (1, 3, 4), (1, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (3, [(3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (0, 3, 4), (0, 1, 4), (0, 1, 2)]),
  (88, [(3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 2, 4), (0, 1, 3), (0, 1, 2)]),
  (215, [(3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (0, 1, 2), (0, 1, 2)]),
  (153, [(3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 2, 4), (1, 2, 3)]),
  (286, [(3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 1, 4)]),
  (118, [(3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 2, 4)]),
  (177, [(3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4)]),
  (68, [(3, 4, 5), (3, 4, 5), (2, 4, 5), (0, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2)]),
  (72, [(3, 4, 5), (3, 4, 5), (2, 4, 5), (1, 2, 4), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (165, [(3, 4, 5), (3, 4, 5), (2, 4, 5), (1, 2, 5), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (57, [(3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 4), (0, 2, 4), (0, 1, 3), (0, 1, 2)]),
  (10, [(3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 4), (0, 3, 4), (0, 1, 3), (0, 1, 2)]),
  (57, [(3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 4), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (145, [(3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (113, [(3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 4), (1, 2, 4), (0, 1, 2), (0, 1, 2)]),
  (70, [(3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 4), (1, 2, 4), (0, 2, 3), (0, 1, 2)]),
  (92, [(3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 4), (1, 3, 4), (1, 2, 4), (0, 1, 3)]),
  (108, [(3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3)]),
  (109, [(3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (52, [(3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 5), (1, 3, 4), (1, 2, 4), (1, 2, 3)]),
  (40, [(3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (1, 2, 3), (0, 1, 2)]),
  (45, [(3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (1, 3, 4), (0, 1, 3)]),
  (181, [(3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (0, 3, 4)]),
  (177, [(3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4)]),
  (428, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (75, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 1, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (291, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 4, 5), (0, 1, 4), (0, 1, 2), (0, 1, 2)]),
  (66, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (82, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 2, 5), (1, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (53, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (112, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3)]),
  (108, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 3, 5), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (76, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 3, 5), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (34, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 3, 5), (1, 2, 4), (0, 2, 3), (0, 1, 2)]),
  (391, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 4, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (175, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (54, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (32, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (22, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (1, 2, 4), (1, 2, 3), (0, 2, 3)]),
  (65, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (1, 3, 4), (1, 2, 4), (0, 1, 2)]),
  (45, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (0, 1, 3), (0, 1, 2)]),
  (49, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (0, 2, 3), (0, 1, 3)]),
  (28, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (1, 2, 4), (0, 2, 3)]),
  (17, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 1, 4)]),
  (33, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 2, 4)]),
  (207, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2)])
]

def certProj9_10 : List (Nat × List (Nat × Nat × Nat)) := [
  (220, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (157, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (81, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (1, 3, 4), (1, 2, 4), (0, 2, 3)]),
  (129, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (0, 1, 3), (0, 1, 2)]),
  (37, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (0, 2, 3), (0, 1, 2)]),
  (17, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 2, 3), (1, 2, 3)]),
  (243, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 2, 4), (1, 2, 3)]),
  (142, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 3, 4), (0, 1, 4)]),
  (178, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (0, 3, 4)]),
  (264, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (10, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (160, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (1, 2, 5), (1, 2, 3), (0, 2, 3)]),
  (117, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (1, 3, 5), (0, 1, 4), (0, 1, 2)]),
  (83, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (1, 3, 5), (0, 2, 4), (0, 1, 2)]),
  (29, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (1, 3, 5), (1, 2, 3), (0, 1, 3)]),
  (305, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (1, 3, 5), (1, 2, 4), (1, 2, 3)]),
  (134, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 4), (1, 2, 3), (0, 1, 3)]),
  (140, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 1, 4), (0, 1, 2), (0, 1, 2)]),
  (137, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (259, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (104, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 2, 4), (0, 1, 3), (0, 1, 2)]),
  (200, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 4, 5), (0, 1, 3), (0, 1, 2)]),
  (203, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (97, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (70, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (419, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 2, 4), (0, 2, 3), (0, 1, 2)]),
  (232, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3)]),
  (115, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 3, 4), (1, 2, 4), (0, 1, 3)]),
  (191, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 3), (0, 1, 2)]),
  (48, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 4), (0, 2, 3)]),
  (277, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 5), (1, 2, 3)]),
  (9, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (0, 2, 4), (0, 1, 3)]),
  (129, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (1, 2, 3), (1, 2, 3)]),
  (317, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (1, 3, 4), (0, 1, 4)]),
  (315, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3)]),
  (554, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (31, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (1, 2, 3), (0, 1, 2)]),
  (74, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (0, 1, 3)]),
  (331, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (0, 3, 4)]),
  (221, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 3, 4)]),
  (104, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4)]),
  (21, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (0, 1, 2), (0, 1, 2)]),
  (252, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (0, 2, 5), (0, 1, 3)]),
  (190, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 4), (1, 3, 4)]),
  (330, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 1, 3), (0, 1, 2)]),
  (750, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 4, 5), (0, 1, 5)]),
  (130, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 2, 5), (0, 2, 3)]),
  (137, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 2, 5), (1, 2, 3)]),
  (63, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 3, 4), (0, 1, 4)]),
  (315, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 3, 5), (0, 1, 2)])
]

def certProj9_11 : List (Nat × List (Nat × Nat × Nat)) := [
  (15, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 3, 5), (1, 2, 3)]),
  (388, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 5)]),
  (456, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (0, 3, 4)]),
  (304, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (1, 2, 4)]),
  (31, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4)]),
  (360, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4)]),
  (140, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (0, 3, 5)]),
  (54, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (1, 2, 3)]),
  (499, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 2, 4)]),
  (139, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 4, 5)]),
  (512, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 3, 5)]),
  (198, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 4, 5)]),
  (835, [(3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4)]),
  (413, [(3, 4, 6), (0, 1, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (44, [(3, 4, 6), (0, 3, 4), (0, 1, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (152, [(3, 4, 6), (1, 3, 4), (1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (24, [(3, 4, 6), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (105, [(3, 4, 6), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (173, [(3, 4, 6), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (59, [(3, 4, 6), (1, 3, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (19, [(3, 4, 6), (1, 4, 5), (1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (1, [(3, 4, 6), (1, 4, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (126, [(3, 4, 6), (1, 4, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (4, [(3, 4, 6), (1, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (58, [(3, 4, 6), (2, 3, 4), (0, 2, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (8, [(3, 4, 6), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (89, [(3, 4, 6), (2, 3, 4), (1, 3, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (89, [(3, 4, 6), (2, 3, 4), (1, 3, 4), (0, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (102, [(3, 4, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (5, [(3, 4, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3)]),
  (53, [(3, 4, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (0, 1, 3)]),
  (68, [(3, 4, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 1, 3), (0, 1, 2)]),
  (6, [(3, 4, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 2, 3)]),
  (23, [(3, 4, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 1, 3)]),
  (172, [(3, 4, 6), (2, 3, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (99, [(3, 4, 6), (2, 3, 5), (1, 3, 4), (1, 2, 4), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (69, [(3, 4, 6), (2, 3, 5), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (136, [(3, 4, 6), (2, 3, 5), (2, 3, 4), (0, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (44, [(3, 4, 6), (2, 3, 5), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (120, [(3, 4, 6), (2, 3, 5), (2, 3, 4), (1, 2, 4), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (41, [(3, 4, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 2, 4), (1, 2, 3), (0, 2, 3)]),
  (60, [(3, 4, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (0, 2, 3)]),
  (21, [(3, 4, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 2, 3)]),
  (90, [(3, 4, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4)]),
  (64, [(3, 4, 6), (2, 4, 5), (0, 2, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (70, [(3, 4, 6), (2, 4, 5), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (46, [(3, 4, 6), (2, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (6, [(3, 4, 6), (2, 4, 5), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (109, [(3, 4, 6), (2, 4, 5), (1, 3, 5), (1, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (64, [(3, 4, 6), (2, 4, 5), (1, 3, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 1, 3)])
]

def certProj9_12 : List (Nat × List (Nat × Nat × Nat)) := [
  (205, [(3, 4, 6), (2, 4, 5), (2, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (36, [(3, 4, 6), (2, 4, 5), (2, 3, 4), (1, 2, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (96, [(3, 4, 6), (2, 4, 5), (2, 3, 4), (1, 3, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (210, [(3, 4, 6), (2, 4, 5), (2, 3, 4), (2, 3, 4), (0, 3, 4), (0, 1, 3), (0, 1, 2)]),
  (24, [(3, 4, 6), (2, 4, 5), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (27, [(3, 4, 6), (2, 4, 5), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (69, [(3, 4, 6), (2, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3)]),
  (152, [(3, 4, 6), (2, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 2, 4)]),
  (112, [(3, 4, 6), (2, 4, 5), (2, 3, 5), (1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (20, [(3, 4, 6), (2, 4, 5), (2, 3, 5), (1, 3, 4), (0, 2, 4), (0, 1, 3), (0, 1, 2)]),
  (80, [(3, 4, 6), (2, 4, 5), (2, 3, 5), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (77, [(3, 4, 6), (2, 4, 5), (2, 3, 5), (2, 3, 4), (1, 2, 4), (1, 2, 3), (0, 1, 3)]),
  (136, [(3, 4, 6), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (0, 1, 4), (0, 1, 2)]),
  (56, [(3, 4, 6), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 2, 3)]),
  (138, [(3, 4, 6), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (37, [(3, 4, 6), (3, 4, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (239, [(3, 4, 6), (3, 4, 5), (0, 1, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (130, [(3, 4, 6), (3, 4, 5), (0, 4, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (129, [(3, 4, 6), (3, 4, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (125, [(3, 4, 6), (3, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (39, [(3, 4, 6), (3, 4, 5), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (156, [(3, 4, 6), (3, 4, 5), (1, 3, 4), (1, 2, 4), (0, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (33, [(3, 4, 6), (3, 4, 5), (1, 3, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (159, [(3, 4, 6), (3, 4, 5), (1, 4, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (27, [(3, 4, 6), (3, 4, 5), (1, 4, 5), (1, 2, 5), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (13, [(3, 4, 6), (3, 4, 5), (1, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (83, [(3, 4, 6), (3, 4, 5), (2, 3, 4), (2, 3, 4), (0, 2, 4), (0, 1, 2), (0, 1, 2)]),
  (227, [(3, 4, 6), (3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4), (0, 1, 2)]),
  (39, [(3, 4, 6), (3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 4)]),
  (74, [(3, 4, 6), (3, 4, 5), (2, 3, 5), (0, 1, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (103, [(3, 4, 6), (3, 4, 5), (2, 3, 5), (0, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2)]),
  (47, [(3, 4, 6), (3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 2, 4), (0, 2, 3), (0, 1, 2)]),
  (91, [(3, 4, 6), (3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 2, 3), (0, 1, 2)]),
  (7, [(3, 4, 6), (3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 1, 4)]),
  (126, [(3, 4, 6), (3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 2, 4)]),
  (205, [(3, 4, 6), (3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4)]),
  (86, [(3, 4, 6), (3, 4, 5), (2, 4, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (46, [(3, 4, 6), (3, 4, 5), (2, 4, 5), (1, 2, 5), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (70, [(3, 4, 6), (3, 4, 5), (2, 4, 5), (1, 3, 4), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (12, [(3, 4, 6), (3, 4, 5), (2, 4, 5), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (19, [(3, 4, 6), (3, 4, 5), (2, 4, 5), (2, 3, 4), (0, 2, 4), (0, 1, 2), (0, 1, 2)]),
  (10, [(3, 4, 6), (3, 4, 5), (2, 4, 5), (2, 3, 4), (0, 3, 4), (0, 1, 2), (0, 1, 2)]),
  (24, [(3, 4, 6), (3, 4, 5), (2, 4, 5), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (60, [(3, 4, 6), (3, 4, 5), (2, 4, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 2, 3)]),
  (172, [(3, 4, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (22, [(3, 4, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (1, 2, 4), (0, 2, 3), (0, 1, 2)]),
  (184, [(3, 4, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (1, 2, 3), (1, 2, 3)]),
  (71, [(3, 4, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (1, 3, 4), (0, 1, 3)]),
  (137, [(3, 4, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (0, 1, 3)]),
  (237, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (0, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)])
]

def certProj9_13 : List (Nat × List (Nat × Nat × Nat)) := [
  (353, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (0, 3, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (55, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (1, 2, 4), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (11, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (27, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (64, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (1, 4, 5), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (156, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (1, 4, 5), (0, 1, 4), (0, 1, 2), (0, 1, 2)]),
  (94, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (151, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3)]),
  (3, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 3, 4), (0, 3, 4), (0, 1, 3), (0, 1, 2)]),
  (153, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3)]),
  (185, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 3, 4), (1, 3, 4), (1, 2, 4), (0, 1, 2)]),
  (39, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4)]),
  (98, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 2, 3)]),
  (24, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (0, 1, 3)]),
  (188, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (206, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 4, 5), (0, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (136, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 4, 5), (0, 2, 4), (0, 1, 3), (0, 1, 2)]),
  (45, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 4, 5), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (132, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 4, 5), (1, 3, 5), (1, 2, 3), (0, 1, 2)]),
  (162, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 4, 5), (1, 3, 5), (1, 2, 3), (1, 2, 3)]),
  (60, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 4), (1, 2, 3), (1, 2, 3)]),
  (44, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 4), (2, 3, 4), (1, 2, 4)]),
  (14, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (185, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (138, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 1, 4), (0, 1, 2), (0, 1, 2)]),
  (265, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (163, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 2, 4), (1, 2, 3), (0, 1, 2)]),
  (46, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 2, 4), (1, 2, 3), (0, 1, 3)]),
  (257, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 4, 5), (0, 1, 5), (0, 1, 2)]),
  (153, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 5), (1, 2, 3)]),
  (187, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (0, 1, 2), (0, 1, 2)]),
  (195, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (0, 1, 2)]),
  (161, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (1, 2, 3)]),
  (314, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (118, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (0, 3, 4), (0, 1, 4)]),
  (35, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (1, 2, 3), (0, 2, 3)]),
  (62, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (1, 2, 4), (1, 2, 3)]),
  (59, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (1, 3, 4), (1, 2, 4)]),
  (34, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (0, 1, 4)]),
  (170, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (0, 2, 4)]),
  (11, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (1, 3, 4), (0, 2, 4)]),
  (111, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (1, 3, 5), (1, 2, 3)]),
  (241, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 5), (1, 2, 3)]),
  (183, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 2, 4), (0, 1, 3)]),
  (389, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 4, 5), (0, 1, 2)]),
  (69, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 2, 4), (1, 2, 3)]),
  (7, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 3, 5), (0, 1, 4)]),
  (144, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 4, 5), (0, 1, 2)]),
  (82, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 4, 5), (0, 1, 5)]),
  (24, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 4)])
]

def certProj9_14 : List (Nat × List (Nat × Nat × Nat)) := [
  (120, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (0, 2, 4)]),
  (90, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4)]),
  (156, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (0, 2, 3)]),
  (92, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (1, 3, 4)]),
  (267, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 1, 2)]),
  (35, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 2, 4)]),
  (195, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 3, 5)]),
  (277, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 2, 5)]),
  (169, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 3, 4)]),
  (149, [(3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5)]),
  (113, [(3, 5, 6), (0, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (187, [(3, 5, 6), (0, 4, 5), (0, 1, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (302, [(3, 5, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (93, [(3, 5, 6), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (15, [(3, 5, 6), (1, 2, 6), (1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (247, [(3, 5, 6), (1, 3, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (203, [(3, 5, 6), (1, 3, 6), (1, 2, 4), (1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (164, [(3, 5, 6), (1, 4, 6), (0, 1, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (249, [(3, 5, 6), (1, 4, 6), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (112, [(3, 5, 6), (1, 4, 6), (1, 2, 5), (0, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (60, [(3, 5, 6), (1, 4, 6), (1, 2, 5), (1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (7, [(3, 5, 6), (1, 4, 6), (1, 2, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (51, [(3, 5, 6), (2, 3, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (15, [(3, 5, 6), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (69, [(3, 5, 6), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (70, [(3, 5, 6), (2, 3, 4), (1, 3, 4), (1, 2, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (55, [(3, 5, 6), (2, 3, 4), (2, 3, 4), (0, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2)]),
  (149, [(3, 5, 6), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (13, [(3, 5, 6), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (138, [(3, 5, 6), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 2, 3)]),
  (194, [(3, 5, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 2, 4), (0, 1, 3), (0, 1, 2)]),
  (125, [(3, 5, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4), (0, 1, 3), (0, 1, 2)]),
  (128, [(3, 5, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 4), (0, 2, 3), (0, 1, 2)]),
  (172, [(3, 5, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3), (0, 1, 3)]),
  (24, [(3, 5, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 2, 3)]),
  (40, [(3, 5, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 3)]),
  (251, [(3, 5, 6), (2, 3, 5), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (222, [(3, 5, 6), (2, 3, 5), (2, 3, 4), (0, 3, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (42, [(3, 5, 6), (2, 3, 5), (2, 3, 4), (1, 2, 4), (0, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (89, [(3, 5, 6), (2, 3, 5), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 2, 3)]),
  (38, [(3, 5, 6), (2, 3, 5), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3)]),
  (36, [(3, 5, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (0, 3, 4), (0, 1, 3), (0, 1, 2)]),
  (43, [(3, 5, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 2, 4), (1, 2, 3), (0, 1, 2)]),
  (164, [(3, 5, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 2, 4), (0, 1, 3)]),
  (62, [(3, 5, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 3), (0, 1, 3)]),
  (7, [(3, 5, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 4), (1, 2, 3)]),
  (216, [(3, 5, 6), (2, 3, 6), (0, 2, 4), (0, 1, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (1, [(3, 5, 6), (2, 3, 6), (1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (58, [(3, 5, 6), (2, 3, 6), (1, 2, 4), (1, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (22, [(3, 5, 6), (2, 3, 6), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2)])
]

def certProj9_15 : List (Nat × List (Nat × Nat × Nat)) := [
  (117, [(3, 5, 6), (2, 3, 6), (2, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (78, [(3, 5, 6), (2, 3, 6), (2, 3, 4), (1, 3, 4), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (66, [(3, 5, 6), (2, 3, 6), (2, 3, 4), (1, 3, 4), (0, 2, 4), (0, 1, 2), (0, 1, 2)]),
  (42, [(3, 5, 6), (2, 3, 6), (2, 3, 4), (1, 3, 4), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (177, [(3, 5, 6), (2, 3, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4), (0, 1, 2)]),
  (97, [(3, 5, 6), (2, 3, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 3), (0, 1, 2)]),
  (259, [(3, 5, 6), (2, 3, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4)]),
  (421, [(3, 5, 6), (2, 3, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4)]),
  (66, [(3, 5, 6), (2, 4, 5), (2, 3, 4), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (37, [(3, 5, 6), (2, 4, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (70, [(3, 5, 6), (2, 4, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 1, 4), (0, 1, 2)]),
  (30, [(3, 5, 6), (2, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4), (0, 1, 4)]),
  (168, [(3, 5, 6), (2, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 4), (0, 1, 2)]),
  (107, [(3, 5, 6), (2, 4, 5), (2, 3, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (106, [(3, 5, 6), (2, 4, 5), (2, 3, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (74, [(3, 5, 6), (2, 4, 5), (2, 3, 5), (1, 2, 4), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (122, [(3, 5, 6), (2, 4, 5), (2, 3, 5), (2, 3, 4), (0, 2, 4), (0, 1, 3), (0, 1, 2)]),
  (89, [(3, 5, 6), (2, 4, 5), (2, 3, 5), (2, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3)]),
  (17, [(3, 5, 6), (2, 4, 5), (2, 3, 5), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3)]),
  (29, [(3, 5, 6), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3)]),
  (14, [(3, 5, 6), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 2, 4), (1, 2, 3)]),
  (66, [(3, 5, 6), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 2, 3)]),
  (440, [(3, 5, 6), (2, 4, 6), (0, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (193, [(3, 5, 6), (2, 4, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (89, [(3, 5, 6), (2, 4, 6), (1, 2, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (269, [(3, 5, 6), (2, 4, 6), (1, 2, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (95, [(3, 5, 6), (2, 4, 6), (2, 3, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (9, [(3, 5, 6), (2, 4, 6), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (160, [(3, 5, 6), (2, 4, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 1, 3)]),
  (129, [(3, 5, 6), (2, 4, 6), (2, 3, 5), (1, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (44, [(3, 5, 6), (2, 4, 6), (2, 3, 5), (1, 3, 4), (1, 2, 4), (0, 2, 3), (0, 1, 3)]),
  (9, [(3, 5, 6), (2, 4, 6), (2, 3, 5), (2, 3, 4), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (39, [(3, 5, 6), (2, 4, 6), (2, 3, 5), (2, 3, 4), (1, 2, 4), (0, 1, 3), (0, 1, 2)]),
  (173, [(3, 5, 6), (3, 4, 5), (0, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (93, [(3, 5, 6), (3, 4, 5), (1, 3, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (31, [(3, 5, 6), (3, 4, 5), (1, 3, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (69, [(3, 5, 6), (3, 4, 5), (1, 4, 5), (0, 2, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (39, [(3, 5, 6), (3, 4, 5), (1, 4, 5), (1, 2, 5), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (164, [(3, 5, 6), (3, 4, 5), (2, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (138, [(3, 5, 6), (3, 4, 5), (2, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (146, [(3, 5, 6), (3, 4, 5), (2, 3, 4), (2, 3, 4), (0, 3, 4), (0, 1, 2), (0, 1, 2)]),
  (32, [(3, 5, 6), (3, 4, 5), (2, 3, 4), (2, 3, 4), (1, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (16, [(3, 5, 6), (3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 1, 3), (0, 1, 2)]),
  (10, [(3, 5, 6), (3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 2, 4), (0, 1, 2)]),
  (43, [(3, 5, 6), (3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 1, 3)]),
  (103, [(3, 5, 6), (3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 3, 4), (0, 1, 3), (0, 1, 2)]),
  (44, [(3, 5, 6), (3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 3, 4), (0, 2, 4), (0, 1, 2)]),
  (164, [(3, 5, 6), (3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 1, 3)]),
  (123, [(3, 5, 6), (3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (281, [(3, 5, 6), (3, 4, 5), (2, 4, 5), (0, 1, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2)])
]

def certProj9_16 : List (Nat × List (Nat × Nat × Nat)) := [
  (134, [(3, 5, 6), (3, 4, 5), (2, 4, 5), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (44, [(3, 5, 6), (3, 4, 5), (2, 4, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (10, [(3, 5, 6), (3, 4, 5), (2, 4, 5), (1, 3, 5), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (77, [(3, 5, 6), (3, 4, 5), (2, 4, 5), (2, 3, 4), (1, 3, 4), (1, 2, 4), (0, 2, 3)]),
  (25, [(3, 5, 6), (3, 4, 5), (2, 4, 5), (2, 3, 4), (2, 3, 4), (1, 2, 4), (0, 1, 2)]),
  (112, [(3, 5, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (0, 3, 4), (0, 1, 3), (0, 1, 2)]),
  (119, [(3, 5, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (216, [(3, 5, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (0, 2, 3), (0, 1, 2)]),
  (123, [(3, 5, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (1, 3, 4), (0, 1, 2)]),
  (186, [(3, 5, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (0, 3, 4)]),
  (197, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (10, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (0, 4, 5), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (151, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (1, 2, 5), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (95, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (116, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (1, 3, 4), (1, 2, 4), (0, 1, 2), (0, 1, 2)]),
  (28, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (1, 4, 5), (0, 1, 5), (0, 1, 2), (0, 1, 2)]),
  (29, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (74, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (0, 1, 3), (0, 1, 2)]),
  (22, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (1, 2, 4), (0, 2, 3)]),
  (25, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4)]),
  (38, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 2, 4), (0, 1, 3)]),
  (74, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3)]),
  (24, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (2, 4, 5), (1, 3, 5), (0, 1, 4), (0, 1, 2)]),
  (69, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (2, 4, 5), (1, 3, 5), (1, 2, 4), (0, 2, 3)]),
  (70, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 4), (0, 1, 3), (0, 1, 2)]),
  (49, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 5), (1, 3, 4), (0, 1, 2)]),
  (44, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 3, 4), (0, 1, 3), (0, 1, 2)]),
  (146, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 3, 5), (1, 2, 4), (1, 2, 3)]),
  (278, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 4, 5), (0, 2, 4), (0, 1, 3)]),
  (5, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (1, 3, 4), (0, 1, 2)]),
  (45, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (1, 3, 4), (0, 2, 3)]),
  (86, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (82, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 2, 3)]),
  (192, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (0, 1, 3), (0, 1, 2)]),
  (129, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (1, 2, 3), (0, 2, 3)]),
  (61, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 3, 5), (0, 1, 4)]),
  (185, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 3, 5), (0, 1, 4)]),
  (6, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 3, 5), (1, 2, 4)]),
  (169, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 3)]),
  (33, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 1, 2)]),
  (216, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 3, 5)]),
  (197, [(3, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 2, 5)]),
  (61, [(3, 5, 6), (3, 4, 6), (0, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (156, [(3, 5, 6), (3, 4, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (50, [(3, 5, 6), (3, 4, 6), (1, 3, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (45, [(3, 5, 6), (3, 4, 6), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (13, [(3, 5, 6), (3, 4, 6), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (0, 1, 2)]),
  (49, [(3, 5, 6), (3, 4, 6), (2, 3, 5), (1, 2, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (26, [(3, 5, 6), (3, 4, 6), (2, 3, 5), (2, 3, 4), (0, 2, 4), (0, 1, 2), (0, 1, 2)]),
  (33, [(3, 5, 6), (3, 4, 6), (2, 3, 5), (2, 3, 4), (0, 3, 4), (0, 1, 4), (0, 1, 2)])
]

def certProj9_17 : List (Nat × List (Nat × Nat × Nat)) := [
  (90, [(3, 5, 6), (3, 4, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (0, 3, 4), (0, 1, 2)]),
  (133, [(3, 5, 6), (3, 4, 6), (2, 4, 5), (0, 1, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (114, [(3, 5, 6), (3, 4, 6), (2, 4, 5), (1, 2, 4), (1, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (71, [(3, 5, 6), (3, 4, 6), (2, 4, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (21, [(3, 5, 6), (3, 4, 6), (2, 4, 5), (2, 3, 4), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (48, [(3, 5, 6), (3, 4, 6), (2, 4, 5), (2, 3, 5), (1, 3, 4), (0, 2, 4), (0, 1, 3)]),
  (49, [(3, 5, 6), (3, 4, 6), (2, 4, 5), (2, 3, 5), (2, 3, 4), (0, 3, 4), (0, 1, 4)]),
  (192, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (0, 3, 4), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (111, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (0, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2)]),
  (102, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (1, 3, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (150, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (1, 4, 5), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (169, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (1, 4, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3)]),
  (30, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (1, 4, 5), (1, 2, 5), (1, 2, 3), (0, 2, 3)]),
  (49, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (2, 3, 4), (0, 2, 4), (0, 1, 2), (0, 1, 2)]),
  (148, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 1, 4)]),
  (18, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 4)]),
  (110, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 2, 3), (1, 2, 3)]),
  (156, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (2, 4, 5), (0, 2, 4), (0, 1, 3), (0, 1, 2)]),
  (60, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (2, 4, 5), (1, 2, 4), (1, 2, 3), (0, 1, 2)]),
  (127, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (2, 4, 5), (2, 3, 4), (1, 3, 4), (0, 2, 3)]),
  (23, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (2, 4, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4)]),
  (13, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (1, 2, 3), (0, 1, 2)]),
  (37, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (1, 3, 4), (0, 2, 4)]),
  (103, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (0, 3, 4)]),
  (467, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (25, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (144, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (1, 2, 4), (1, 2, 3), (0, 1, 3)]),
  (57, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (1, 3, 4), (1, 2, 4), (0, 1, 2)]),
  (157, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (1, 4, 5), (0, 2, 5), (0, 1, 2)]),
  (113, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 5), (1, 2, 3)]),
  (110, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (0, 1, 4)]),
  (90, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (1, 2, 4)]),
  (107, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 3, 5), (0, 1, 4), (0, 1, 2)]),
  (70, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 3, 5), (1, 3, 4), (1, 2, 3)]),
  (260, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (0, 1, 4)]),
  (137, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 4), (1, 3, 4)]),
  (454, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 4, 5), (0, 1, 2)]),
  (119, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 4, 5), (0, 1, 5)]),
  (262, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 3, 5), (0, 1, 3)]),
  (36, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 3, 5), (0, 2, 3)]),
  (87, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 3, 5), (1, 2, 3)]),
  (102, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 5)]),
  (29, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (0, 2, 3)]),
  (135, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 1, 5)]),
  (162, [(3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 4, 5)]),
  (218, [(4, 5, 6), (0, 2, 6), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (409, [(4, 5, 6), (0, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (270, [(4, 5, 6), (0, 3, 6), (0, 1, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (522, [(4, 5, 6), (1, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (401, [(4, 5, 6), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)])
]

def certProj9_18 : List (Nat × List (Nat × Nat × Nat)) := [
  (101, [(4, 5, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (292, [(4, 5, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (48, [(4, 5, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (266, [(4, 5, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (9, [(4, 5, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (140, [(4, 5, 6), (1, 2, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (468, [(4, 5, 6), (1, 2, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (387, [(4, 5, 6), (1, 2, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (41, [(4, 5, 6), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (94, [(4, 5, 6), (1, 3, 5), (1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (329, [(4, 5, 6), (1, 3, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (103, [(4, 5, 6), (1, 3, 6), (1, 2, 4), (0, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (591, [(4, 5, 6), (1, 4, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (54, [(4, 5, 6), (1, 4, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (420, [(4, 5, 6), (1, 4, 6), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (140, [(4, 5, 6), (1, 4, 6), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (89, [(4, 5, 6), (1, 4, 6), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (150, [(4, 5, 6), (1, 4, 6), (1, 2, 5), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (214, [(4, 5, 6), (1, 5, 6), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (59, [(4, 5, 6), (1, 5, 6), (0, 1, 6), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (171, [(4, 5, 6), (1, 5, 6), (1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (256, [(4, 5, 6), (1, 5, 6), (1, 2, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (71, [(4, 5, 6), (1, 5, 6), (1, 2, 6), (1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (272, [(4, 5, 6), (2, 3, 4), (0, 3, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (1, [(4, 5, 6), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (282, [(4, 5, 6), (2, 3, 4), (2, 3, 4), (1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (196, [(4, 5, 6), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (7, [(4, 5, 6), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2)]),
  (147, [(4, 5, 6), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (138, [(4, 5, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 2, 4)]),
  (44, [(4, 5, 6), (2, 3, 5), (1, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (11, [(4, 5, 6), (2, 3, 5), (2, 3, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (2, [(4, 5, 6), (2, 3, 5), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (112, [(4, 5, 6), (2, 3, 5), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 1, 3)]),
  (308, [(4, 5, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (72, [(4, 5, 6), (2, 3, 6), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 2, 3), (0, 1, 3)]),
  (199, [(4, 5, 6), (2, 3, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4), (0, 1, 3)]),
  (229, [(4, 5, 6), (2, 3, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 3), (0, 2, 3)]),
  (12, [(4, 5, 6), (2, 3, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 1, 2)]),
  (204, [(4, 5, 6), (2, 3, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4)]),
  (131, [(4, 5, 6), (2, 4, 5), (1, 3, 4), (0, 1, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (166, [(4, 5, 6), (2, 4, 5), (1, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (1, [(4, 5, 6), (2, 4, 5), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (104, [(4, 5, 6), (2, 4, 5), (2, 3, 4), (1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (24, [(4, 5, 6), (2, 4, 5), (2, 3, 4), (2, 3, 4), (1, 2, 4), (1, 2, 3), (0, 1, 3)]),
  (154, [(4, 5, 6), (2, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 4), (0, 1, 3)]),
  (44, [(4, 5, 6), (2, 4, 5), (2, 3, 5), (0, 2, 4), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (63, [(4, 5, 6), (2, 4, 5), (2, 3, 5), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (37, [(4, 5, 6), (2, 4, 5), (2, 3, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (185, [(4, 5, 6), (2, 4, 5), (2, 3, 5), (2, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)])
]

def certProj9_19 : List (Nat × List (Nat × Nat × Nat)) := [
  (67, [(4, 5, 6), (2, 4, 5), (2, 3, 5), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (24, [(4, 5, 6), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (0, 2, 3), (0, 1, 3)]),
  (82, [(4, 5, 6), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3)]),
  (10, [(4, 5, 6), (2, 4, 6), (1, 2, 5), (1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (83, [(4, 5, 6), (2, 4, 6), (1, 3, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (188, [(4, 5, 6), (2, 4, 6), (2, 3, 4), (0, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (188, [(4, 5, 6), (2, 4, 6), (2, 3, 4), (0, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2)]),
  (244, [(4, 5, 6), (2, 4, 6), (2, 3, 4), (2, 3, 4), (0, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (13, [(4, 5, 6), (2, 4, 6), (2, 3, 4), (2, 3, 4), (0, 3, 4), (0, 1, 4), (0, 1, 2)]),
  (61, [(4, 5, 6), (2, 4, 6), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3), (0, 1, 2)]),
  (30, [(4, 5, 6), (2, 4, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 3), (0, 1, 3)]),
  (141, [(4, 5, 6), (2, 4, 6), (2, 3, 5), (0, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2)]),
  (44, [(4, 5, 6), (2, 4, 6), (2, 3, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3), (0, 1, 3)]),
  (224, [(4, 5, 6), (2, 4, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (0, 1, 4), (0, 1, 2)]),
  (390, [(4, 5, 6), (2, 5, 6), (0, 2, 6), (0, 1, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (450, [(4, 5, 6), (2, 5, 6), (0, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (9, [(4, 5, 6), (2, 5, 6), (1, 2, 6), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (111, [(4, 5, 6), (2, 5, 6), (1, 2, 6), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (8, [(4, 5, 6), (2, 5, 6), (1, 2, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (96, [(4, 5, 6), (2, 5, 6), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (26, [(4, 5, 6), (2, 5, 6), (1, 3, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (115, [(4, 5, 6), (2, 5, 6), (1, 3, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (152, [(4, 5, 6), (2, 5, 6), (1, 3, 6), (0, 2, 4), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (76, [(4, 5, 6), (2, 5, 6), (2, 3, 4), (1, 2, 4), (1, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (473, [(4, 5, 6), (2, 5, 6), (2, 3, 4), (2, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2)]),
  (56, [(4, 5, 6), (2, 5, 6), (2, 3, 4), (2, 3, 4), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (215, [(4, 5, 6), (2, 5, 6), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 2, 4), (0, 1, 2)]),
  (136, [(4, 5, 6), (2, 5, 6), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (0, 2, 3)]),
  (233, [(4, 5, 6), (2, 5, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 1, 3), (0, 1, 2)]),
  (131, [(4, 5, 6), (2, 5, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4)]),
  (80, [(4, 5, 6), (2, 5, 6), (2, 3, 5), (0, 3, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (77, [(4, 5, 6), (2, 5, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 2, 4), (0, 1, 3)]),
  (234, [(4, 5, 6), (2, 5, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4)]),
  (57, [(4, 5, 6), (2, 5, 6), (2, 3, 6), (1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (64, [(4, 5, 6), (2, 5, 6), (2, 3, 6), (1, 3, 4), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (164, [(4, 5, 6), (2, 5, 6), (2, 3, 6), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (42, [(4, 5, 6), (2, 5, 6), (2, 3, 6), (2, 3, 4), (1, 3, 4), (0, 2, 3), (0, 1, 3)]),
  (16, [(4, 5, 6), (2, 5, 6), (2, 3, 6), (2, 3, 4), (2, 3, 4), (0, 2, 4), (0, 1, 2)]),
  (61, [(4, 5, 6), (2, 5, 6), (2, 3, 6), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3)]),
  (1, [(4, 5, 6), (2, 5, 6), (2, 3, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4)]),
  (4, [(4, 5, 6), (3, 4, 5), (0, 2, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (195, [(4, 5, 6), (3, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (25, [(4, 5, 6), (3, 4, 5), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (24, [(4, 5, 6), (3, 4, 5), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (24, [(4, 5, 6), (3, 4, 5), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (27, [(4, 5, 6), (3, 4, 5), (1, 3, 5), (1, 2, 4), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (128, [(4, 5, 6), (3, 4, 5), (1, 3, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (53, [(4, 5, 6), (3, 4, 5), (1, 4, 5), (0, 2, 4), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (42, [(4, 5, 6), (3, 4, 5), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3)]),
  (91, [(4, 5, 6), (3, 4, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3), (0, 2, 3)])
]

def certProj9_20 : List (Nat × List (Nat × Nat × Nat)) := [
  (112, [(4, 5, 6), (3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4), (0, 1, 3)]),
  (7, [(4, 5, 6), (3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 1, 2)]),
  (324, [(4, 5, 6), (3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4)]),
  (62, [(4, 5, 6), (3, 4, 5), (2, 3, 5), (1, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (44, [(4, 5, 6), (3, 4, 5), (2, 3, 5), (1, 2, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (102, [(4, 5, 6), (3, 4, 5), (2, 3, 5), (1, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2)]),
  (50, [(4, 5, 6), (3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (87, [(4, 5, 6), (3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 3, 4), (0, 1, 2), (0, 1, 2)]),
  (86, [(4, 5, 6), (3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3)]),
  (55, [(4, 5, 6), (3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (0, 2, 4), (0, 1, 2)]),
  (125, [(4, 5, 6), (3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (119, [(4, 5, 6), (3, 4, 5), (2, 4, 5), (1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (163, [(4, 5, 6), (3, 4, 5), (2, 4, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (68, [(4, 5, 6), (3, 4, 5), (2, 4, 5), (1, 2, 4), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (19, [(4, 5, 6), (3, 4, 5), (2, 4, 5), (1, 3, 4), (0, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (112, [(4, 5, 6), (3, 4, 5), (2, 4, 5), (2, 3, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (31, [(4, 5, 6), (3, 4, 5), (2, 4, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 1, 3)]),
  (172, [(4, 5, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 2, 3)]),
  (83, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (101, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (138, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (1, 2, 4), (0, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (173, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (66, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (1, 3, 4), (0, 2, 4), (0, 1, 2), (0, 1, 2)]),
  (167, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 2, 3)]),
  (79, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (1, 3, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (14, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (1, 3, 5), (1, 2, 4), (1, 2, 3), (0, 1, 3)]),
  (27, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (24, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (16, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 5), (1, 2, 3), (0, 2, 3)]),
  (21, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (2, 3, 4), (1, 2, 4), (0, 2, 3), (0, 1, 3)]),
  (7, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (2, 3, 4), (1, 3, 4), (0, 2, 4), (0, 1, 3)]),
  (68, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (160, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (2, 3, 5), (0, 3, 4), (0, 1, 4), (0, 1, 2)]),
  (10, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (2, 3, 5), (1, 2, 4), (1, 2, 3), (0, 2, 3)]),
  (45, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (2, 3, 5), (1, 3, 4), (0, 1, 3), (0, 1, 2)]),
  (161, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (2, 3, 5), (1, 3, 4), (1, 2, 4), (1, 2, 3)]),
  (90, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 2, 3), (1, 2, 3)]),
  (21, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (0, 2, 4)]),
  (219, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (64, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (2, 4, 5), (1, 2, 4), (0, 2, 3), (0, 1, 3)]),
  (41, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (2, 4, 5), (1, 2, 5), (0, 2, 3), (0, 1, 2)]),
  (31, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (2, 4, 5), (1, 3, 4), (1, 2, 4), (0, 1, 2)]),
  (46, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (2, 4, 5), (1, 3, 5), (0, 2, 3), (0, 1, 3)]),
  (35, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (2, 4, 5), (1, 3, 5), (1, 2, 3), (0, 2, 3)]),
  (72, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (2, 4, 5), (1, 3, 5), (1, 2, 3), (1, 2, 3)]),
  (65, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 5), (1, 3, 4), (0, 2, 4)]),
  (98, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (0, 3, 4)]),
  (44, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (1, 2, 3)]),
  (163, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4)]),
  (6, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 4, 5), (0, 1, 4), (0, 1, 2)])
]

def certProj9_21 : List (Nat × List (Nat × Nat × Nat)) := [
  (83, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 2, 4), (1, 2, 3), (0, 2, 3)]),
  (117, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 3, 4), (1, 2, 4), (0, 1, 3)]),
  (46, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 3, 5), (0, 1, 3), (0, 1, 2)]),
  (86, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 3, 5), (0, 2, 3), (0, 1, 2)]),
  (93, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 3, 5), (1, 2, 3), (0, 1, 3)]),
  (167, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 4), (1, 2, 3)]),
  (20, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3)]),
  (119, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (1, 3, 4), (1, 2, 3)]),
  (33, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (0, 1, 4)]),
  (32, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 4, 5), (0, 1, 5)]),
  (115, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (0, 3, 4)]),
  (31, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (0, 2, 5)]),
  (18, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (0, 3, 5)]),
  (258, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 4)]),
  (259, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5)]),
  (669, [(4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5)]),
  (25, [(4, 5, 6), (3, 4, 6), (1, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (29, [(4, 5, 6), (3, 4, 6), (1, 3, 5), (1, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (78, [(4, 5, 6), (3, 4, 6), (1, 3, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (158, [(4, 5, 6), (3, 4, 6), (1, 4, 5), (0, 2, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (10, [(4, 5, 6), (3, 4, 6), (1, 4, 5), (1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (36, [(4, 5, 6), (3, 4, 6), (1, 4, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (120, [(4, 5, 6), (3, 4, 6), (1, 4, 5), (1, 2, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (88, [(4, 5, 6), (3, 4, 6), (1, 4, 5), (1, 2, 5), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (59, [(4, 5, 6), (3, 4, 6), (2, 3, 4), (1, 3, 4), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (32, [(4, 5, 6), (3, 4, 6), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (210, [(4, 5, 6), (3, 4, 6), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 1, 3)]),
  (223, [(4, 5, 6), (3, 4, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4)]),
  (230, [(4, 5, 6), (3, 4, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (124, [(4, 5, 6), (3, 4, 6), (2, 3, 5), (1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (22, [(4, 5, 6), (3, 4, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (0, 3, 4), (0, 1, 4)]),
  (11, [(4, 5, 6), (3, 4, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4)]),
  (64, [(4, 5, 6), (3, 4, 6), (2, 4, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (413, [(4, 5, 6), (3, 4, 6), (2, 4, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (13, [(4, 5, 6), (3, 4, 6), (2, 4, 5), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 2, 3)]),
  (34, [(4, 5, 6), (3, 4, 6), (2, 4, 5), (1, 3, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (69, [(4, 5, 6), (3, 4, 6), (2, 4, 5), (2, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3)]),
  (47, [(4, 5, 6), (3, 4, 6), (2, 4, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3), (0, 2, 3)]),
  (115, [(4, 5, 6), (3, 4, 6), (2, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 1, 3)]),
  (80, [(4, 5, 6), (3, 4, 6), (2, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 2, 4)]),
  (97, [(4, 5, 6), (3, 4, 6), (2, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (13, [(4, 5, 6), (3, 4, 6), (2, 4, 5), (2, 3, 5), (0, 2, 4), (0, 1, 3), (0, 1, 2)]),
  (105, [(4, 5, 6), (3, 4, 6), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4)]),
  (7, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (0, 2, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (39, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (57, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (1, 3, 4), (0, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (429, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (1, 4, 5), (0, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (89, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (1, 4, 5), (1, 2, 5), (0, 2, 3), (0, 1, 2)]),
  (47, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3), (0, 1, 2)]),
  (109, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3)])
]

def certProj9_22 : List (Nat × List (Nat × Nat × Nat)) := [
  (45, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (2, 3, 5), (2, 3, 4), (0, 3, 4), (0, 1, 3)]),
  (93, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4)]),
  (130, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (2, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3)]),
  (30, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (2, 4, 5), (1, 3, 5), (1, 2, 3), (0, 1, 2)]),
  (111, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (2, 4, 5), (2, 3, 4), (0, 1, 3), (0, 1, 2)]),
  (62, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (0, 3, 4), (0, 1, 4)]),
  (49, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (1, 3, 4)]),
  (94, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4)]),
  (43, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (109, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (0, 4, 5), (0, 1, 4), (0, 1, 2)]),
  (76, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (1, 2, 5), (0, 1, 3), (0, 1, 2)]),
  (207, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (1, 3, 5), (1, 2, 4), (1, 2, 3)]),
  (126, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 3), (0, 2, 3)]),
  (10, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 5), (0, 2, 3)]),
  (114, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 3, 4), (0, 3, 4), (0, 1, 3)]),
  (159, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 3, 4), (1, 2, 3), (0, 1, 3)]),
  (12, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 3, 4), (1, 3, 4), (1, 2, 4)]),
  (164, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (0, 1, 3)]),
  (483, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (61, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 3, 5), (1, 3, 4), (0, 1, 4)]),
  (256, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 3, 4)]),
  (50, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 2, 5), (0, 1, 2)]),
  (61, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 2, 5), (1, 2, 3)]),
  (52, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 3, 5), (0, 2, 4)]),
  (127, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (0, 3, 4)]),
  (234, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (1, 3, 5)]),
  (39, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 1, 5)]),
  (255, [(4, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 4)]),
  (544, [(4, 5, 6), (3, 5, 6), (0, 1, 3), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (557, [(4, 5, 6), (3, 5, 6), (0, 1, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (168, [(4, 5, 6), (3, 5, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (325, [(4, 5, 6), (3, 5, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (13, [(4, 5, 6), (3, 5, 6), (1, 2, 4), (0, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (27, [(4, 5, 6), (3, 5, 6), (1, 2, 4), (1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (193, [(4, 5, 6), (3, 5, 6), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (43, [(4, 5, 6), (3, 5, 6), (1, 2, 5), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (202, [(4, 5, 6), (3, 5, 6), (1, 2, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (62, [(4, 5, 6), (3, 5, 6), (1, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (58, [(4, 5, 6), (3, 5, 6), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (43, [(4, 5, 6), (3, 5, 6), (1, 3, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (145, [(4, 5, 6), (3, 5, 6), (1, 4, 5), (0, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (144, [(4, 5, 6), (3, 5, 6), (1, 4, 5), (1, 2, 3), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (74, [(4, 5, 6), (3, 5, 6), (1, 4, 5), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (106, [(4, 5, 6), (3, 5, 6), (2, 3, 4), (1, 2, 4), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (72, [(4, 5, 6), (3, 5, 6), (2, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (126, [(4, 5, 6), (3, 5, 6), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (78, [(4, 5, 6), (3, 5, 6), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (54, [(4, 5, 6), (3, 5, 6), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (275, [(4, 5, 6), (3, 5, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 1, 4), (0, 1, 2)]),
  (24, [(4, 5, 6), (3, 5, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 3), (0, 1, 3)])
]

def certProj9_23 : List (Nat × List (Nat × Nat × Nat)) := [
  (158, [(4, 5, 6), (3, 5, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3)]),
  (72, [(4, 5, 6), (3, 5, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 2, 3)]),
  (382, [(4, 5, 6), (3, 5, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (42, [(4, 5, 6), (3, 5, 6), (2, 3, 5), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (56, [(4, 5, 6), (3, 5, 6), (2, 3, 5), (2, 3, 4), (0, 2, 4), (0, 1, 3), (0, 1, 2)]),
  (84, [(4, 5, 6), (3, 5, 6), (2, 3, 5), (2, 3, 4), (1, 3, 4), (0, 1, 2), (0, 1, 2)]),
  (114, [(4, 5, 6), (3, 5, 6), (2, 3, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3), (0, 1, 3)]),
  (37, [(4, 5, 6), (3, 5, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3)]),
  (36, [(4, 5, 6), (3, 5, 6), (2, 3, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (256, [(4, 5, 6), (3, 5, 6), (2, 3, 6), (1, 3, 4), (0, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (107, [(4, 5, 6), (3, 5, 6), (2, 3, 6), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 1, 3)]),
  (5, [(4, 5, 6), (3, 5, 6), (2, 3, 6), (2, 3, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (12, [(4, 5, 6), (3, 5, 6), (2, 3, 6), (2, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3)]),
  (211, [(4, 5, 6), (3, 5, 6), (2, 3, 6), (2, 3, 4), (2, 3, 4), (1, 2, 4), (0, 2, 3)]),
  (44, [(4, 5, 6), (3, 5, 6), (2, 3, 6), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 1, 3)]),
  (121, [(4, 5, 6), (3, 5, 6), (2, 3, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 1, 3)]),
  (167, [(4, 5, 6), (3, 5, 6), (2, 4, 5), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (108, [(4, 5, 6), (3, 5, 6), (2, 4, 5), (1, 3, 5), (1, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (65, [(4, 5, 6), (3, 5, 6), (2, 4, 5), (2, 3, 4), (1, 2, 4), (0, 1, 2), (0, 1, 2)]),
  (47, [(4, 5, 6), (3, 5, 6), (2, 4, 5), (2, 3, 4), (1, 3, 4), (0, 2, 4), (0, 1, 3)]),
  (81, [(4, 5, 6), (3, 5, 6), (2, 4, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3)]),
  (108, [(4, 5, 6), (3, 5, 6), (2, 4, 5), (2, 3, 5), (0, 1, 4), (0, 1, 2), (0, 1, 2)]),
  (159, [(4, 5, 6), (3, 5, 6), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (530, [(4, 5, 6), (3, 5, 6), (2, 4, 6), (0, 1, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (106, [(4, 5, 6), (3, 5, 6), (2, 4, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (158, [(4, 5, 6), (3, 5, 6), (2, 4, 6), (1, 2, 4), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (146, [(4, 5, 6), (3, 5, 6), (2, 4, 6), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (14, [(4, 5, 6), (3, 5, 6), (2, 4, 6), (1, 3, 4), (1, 2, 4), (0, 2, 3), (0, 1, 2)]),
  (59, [(4, 5, 6), (3, 5, 6), (2, 4, 6), (2, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3)]),
  (45, [(4, 5, 6), (3, 5, 6), (2, 4, 6), (2, 3, 4), (1, 3, 4), (0, 1, 3), (0, 1, 2)]),
  (125, [(4, 5, 6), (3, 5, 6), (2, 4, 6), (2, 3, 4), (1, 3, 4), (1, 2, 4), (0, 1, 3)]),
  (191, [(4, 5, 6), (3, 5, 6), (2, 4, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 1, 3)]),
  (6, [(4, 5, 6), (3, 5, 6), (2, 4, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 3)]),
  (121, [(4, 5, 6), (3, 5, 6), (2, 4, 6), (2, 3, 5), (0, 1, 4), (0, 1, 2), (0, 1, 2)]),
  (5, [(4, 5, 6), (3, 5, 6), (2, 4, 6), (2, 3, 5), (1, 3, 4), (1, 2, 3), (0, 1, 3)]),
  (14, [(4, 5, 6), (3, 5, 6), (2, 4, 6), (2, 3, 5), (1, 3, 4), (1, 2, 4), (0, 2, 3)]),
  (20, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (206, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (124, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 1, 3)]),
  (76, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (1, 3, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (45, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (1, 4, 5), (1, 2, 4), (1, 2, 3), (0, 2, 3)]),
  (66, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (2, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3)]),
  (213, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (39, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (2, 3, 5), (1, 3, 4), (0, 1, 2), (0, 1, 2)]),
  (149, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (0, 1, 2)]),
  (224, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (2, 4, 5), (0, 1, 4), (0, 1, 2), (0, 1, 2)]),
  (61, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (2, 4, 5), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (18, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (2, 4, 5), (1, 3, 4), (0, 1, 2), (0, 1, 2)]),
  (20, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (1, 2, 3), (0, 1, 2)]),
  (86, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (1, 2, 3), (1, 2, 3)])
]

def certProj9_24 : List (Nat × List (Nat × Nat × Nat)) := [
  (72, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (1, 3, 4), (0, 2, 3)]),
  (66, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (0, 3, 4)]),
  (22, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4)]),
  (127, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (16, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (77, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (145, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (1, 2, 4), (0, 1, 3), (0, 1, 2)]),
  (67, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (1, 4, 5), (0, 1, 3), (0, 1, 2)]),
  (63, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (2, 3, 4), (1, 2, 4), (0, 1, 3)]),
  (225, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (37, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (2, 3, 5), (0, 1, 2), (0, 1, 2)]),
  (36, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (2, 3, 5), (1, 3, 4), (1, 2, 3)]),
  (7, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (0, 1, 3)]),
  (83, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (2, 4, 5), (0, 2, 5), (0, 1, 2)]),
  (29, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (2, 4, 5), (0, 3, 4), (0, 1, 3)]),
  (164, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 1, 3), (0, 1, 2)]),
  (158, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 2, 3), (0, 1, 3)]),
  (4, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 2, 5), (0, 2, 3)]),
  (167, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 3, 4), (0, 2, 3)]),
  (39, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 4, 5), (0, 2, 5)]),
  (159, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 5)]),
  (111, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (0, 2, 3)]),
  (128, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4)]),
  (61, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 3, 4)]),
  (422, [(4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5)]),
  (266, [(4, 5, 6), (3, 5, 6), (3, 4, 6), (0, 2, 5), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (182, [(4, 5, 6), (3, 5, 6), (3, 4, 6), (0, 4, 5), (0, 1, 4), (0, 1, 2), (0, 1, 2)]),
  (254, [(4, 5, 6), (3, 5, 6), (3, 4, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (191, [(4, 5, 6), (3, 5, 6), (3, 4, 6), (1, 2, 4), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (428, [(4, 5, 6), (3, 5, 6), (3, 4, 6), (1, 2, 5), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (198, [(4, 5, 6), (3, 5, 6), (3, 4, 6), (1, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2)]),
  (52, [(4, 5, 6), (3, 5, 6), (3, 4, 6), (2, 3, 4), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (239, [(4, 5, 6), (3, 5, 6), (3, 4, 6), (2, 3, 4), (2, 3, 4), (0, 2, 4), (0, 1, 2)]),
  (243, [(4, 5, 6), (3, 5, 6), (3, 4, 6), (2, 3, 5), (0, 3, 4), (0, 1, 3), (0, 1, 2)]),
  (62, [(4, 5, 6), (3, 5, 6), (3, 4, 6), (2, 3, 5), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (25, [(4, 5, 6), (3, 5, 6), (3, 4, 6), (2, 3, 5), (1, 2, 4), (1, 2, 3), (0, 1, 2)]),
  (49, [(4, 5, 6), (3, 5, 6), (3, 4, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4)]),
  (138, [(4, 5, 6), (3, 5, 6), (3, 4, 6), (2, 4, 5), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (32, [(4, 5, 6), (3, 5, 6), (3, 4, 6), (2, 4, 5), (2, 3, 4), (1, 3, 4), (0, 1, 3)]),
  (108, [(4, 5, 6), (3, 5, 6), (3, 4, 6), (2, 4, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3)]),
  (158, [(4, 5, 6), (3, 5, 6), (3, 4, 6), (2, 4, 5), (2, 3, 5), (1, 2, 3), (0, 2, 3)]),
  (4, [(4, 5, 6), (3, 5, 6), (3, 4, 6), (3, 4, 5), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (48, [(4, 5, 6), (3, 5, 6), (3, 4, 6), (3, 4, 5), (1, 4, 5), (0, 2, 5), (0, 1, 3)]),
  (283, [(4, 5, 6), (3, 5, 6), (3, 4, 6), (3, 4, 5), (2, 3, 4), (2, 3, 4), (0, 1, 2)]),
  (42, [(4, 5, 6), (3, 5, 6), (3, 4, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (1, 2, 4)]),
  (162, [(4, 5, 6), (3, 5, 6), (3, 4, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4)]),
  (151, [(4, 5, 6), (3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (0, 2, 5), (0, 1, 2)]),
  (40, [(4, 5, 6), (3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (0, 4, 5), (0, 1, 4)]),
  (256, [(4, 5, 6), (3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (1, 3, 4), (0, 1, 3)]),
  (61, [(4, 5, 6), (3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (1, 3, 5), (1, 2, 4)])
]

def certProj9_25 : List (Nat × List (Nat × Nat × Nat)) := [
  (32, [(4, 5, 6), (3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 3, 4), (2, 3, 4)]),
  (237, [(4, 5, 6), (3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 1, 2)]),
  (339, [(4, 5, 6), (3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 1, 3)]),
  (257, [(4, 5, 6), (4, 5, 6), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (194, [(4, 5, 6), (4, 5, 6), (0, 5, 6), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (26, [(4, 5, 6), (4, 5, 6), (1, 2, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (44, [(4, 5, 6), (4, 5, 6), (1, 3, 4), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (161, [(4, 5, 6), (4, 5, 6), (1, 4, 6), (1, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (489, [(4, 5, 6), (4, 5, 6), (1, 5, 6), (0, 1, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (28, [(4, 5, 6), (4, 5, 6), (1, 5, 6), (1, 2, 5), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (191, [(4, 5, 6), (4, 5, 6), (2, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (138, [(4, 5, 6), (4, 5, 6), (2, 3, 4), (1, 2, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (212, [(4, 5, 6), (4, 5, 6), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3), (1, 2, 3)]),
  (126, [(4, 5, 6), (4, 5, 6), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3)]),
  (222, [(4, 5, 6), (4, 5, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3)]),
  (22, [(4, 5, 6), (4, 5, 6), (2, 3, 5), (1, 2, 4), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (37, [(4, 5, 6), (4, 5, 6), (2, 3, 5), (1, 3, 4), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (13, [(4, 5, 6), (4, 5, 6), (2, 3, 5), (2, 3, 4), (0, 2, 4), (0, 1, 2), (0, 1, 2)]),
  (76, [(4, 5, 6), (4, 5, 6), (2, 3, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3), (0, 1, 2)]),
  (111, [(4, 5, 6), (4, 5, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4)]),
  (310, [(4, 5, 6), (4, 5, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (3, [(4, 5, 6), (4, 5, 6), (2, 3, 6), (2, 3, 4), (0, 3, 4), (0, 1, 2), (0, 1, 2)]),
  (8, [(4, 5, 6), (4, 5, 6), (2, 3, 6), (2, 3, 4), (1, 2, 4), (1, 2, 3), (0, 2, 3)]),
  (133, [(4, 5, 6), (4, 5, 6), (2, 3, 6), (2, 3, 4), (2, 3, 4), (1, 2, 3), (0, 1, 3)]),
  (142, [(4, 5, 6), (4, 5, 6), (2, 4, 5), (2, 3, 4), (1, 2, 4), (0, 1, 3), (0, 1, 2)]),
  (113, [(4, 5, 6), (4, 5, 6), (2, 4, 5), (2, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 3)]),
  (105, [(4, 5, 6), (4, 5, 6), (2, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4)]),
  (119, [(4, 5, 6), (4, 5, 6), (2, 4, 5), (2, 3, 5), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (169, [(4, 5, 6), (4, 5, 6), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4), (0, 3, 4)]),
  (9, [(4, 5, 6), (4, 5, 6), (2, 4, 6), (1, 2, 4), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (72, [(4, 5, 6), (4, 5, 6), (2, 4, 6), (1, 3, 4), (0, 2, 4), (0, 1, 2), (0, 1, 2)]),
  (47, [(4, 5, 6), (4, 5, 6), (2, 4, 6), (2, 3, 4), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (17, [(4, 5, 6), (4, 5, 6), (2, 4, 6), (2, 3, 4), (1, 2, 4), (1, 2, 3), (0, 2, 3)]),
  (35, [(4, 5, 6), (4, 5, 6), (2, 4, 6), (2, 3, 4), (1, 3, 4), (0, 2, 3), (0, 1, 3)]),
  (86, [(4, 5, 6), (4, 5, 6), (2, 4, 6), (2, 3, 4), (2, 3, 4), (1, 2, 3), (0, 2, 3)]),
  (104, [(4, 5, 6), (4, 5, 6), (2, 4, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 3, 4)]),
  (110, [(4, 5, 6), (4, 5, 6), (2, 4, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 2, 4)]),
  (55, [(4, 5, 6), (4, 5, 6), (2, 4, 6), (2, 3, 5), (0, 2, 4), (0, 1, 2), (0, 1, 2)]),
  (57, [(4, 5, 6), (4, 5, 6), (2, 4, 6), (2, 3, 5), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (72, [(4, 5, 6), (4, 5, 6), (2, 4, 6), (2, 3, 5), (2, 3, 4), (0, 3, 4), (0, 1, 3)]),
  (140, [(4, 5, 6), (4, 5, 6), (2, 4, 6), (2, 3, 5), (2, 3, 4), (1, 2, 3), (1, 2, 3)]),
  (89, [(4, 5, 6), (4, 5, 6), (2, 4, 6), (2, 3, 5), (2, 3, 4), (1, 2, 4), (1, 2, 3)]),
  (157, [(4, 5, 6), (4, 5, 6), (2, 4, 6), (2, 3, 5), (2, 3, 4), (1, 3, 4), (0, 1, 4)]),
  (187, [(4, 5, 6), (4, 5, 6), (2, 4, 6), (2, 3, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3)]),
  (634, [(4, 5, 6), (4, 5, 6), (2, 5, 6), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (18, [(4, 5, 6), (4, 5, 6), (2, 5, 6), (0, 3, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (128, [(4, 5, 6), (4, 5, 6), (2, 5, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (139, [(4, 5, 6), (4, 5, 6), (2, 5, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (213, [(4, 5, 6), (4, 5, 6), (2, 5, 6), (1, 2, 4), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (154, [(4, 5, 6), (4, 5, 6), (2, 5, 6), (1, 2, 5), (1, 2, 3), (1, 2, 3), (0, 2, 3)])
]

def certProj9_26 : List (Nat × List (Nat × Nat × Nat)) := [
  (202, [(4, 5, 6), (4, 5, 6), (2, 5, 6), (1, 2, 6), (0, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (291, [(4, 5, 6), (4, 5, 6), (2, 5, 6), (1, 2, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (111, [(4, 5, 6), (4, 5, 6), (2, 5, 6), (1, 3, 4), (0, 2, 4), (0, 1, 3), (0, 1, 2)]),
  (117, [(4, 5, 6), (4, 5, 6), (2, 5, 6), (1, 3, 4), (1, 2, 4), (0, 1, 3), (0, 1, 2)]),
  (69, [(4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 4), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (474, [(4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 4), (2, 3, 4), (0, 1, 4), (0, 1, 2)]),
  (152, [(4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 4), (2, 3, 4), (1, 2, 4), (1, 2, 3)]),
  (20, [(4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 4), (2, 3, 4), (1, 3, 4), (0, 2, 4)]),
  (196, [(4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 5), (0, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (110, [(4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 5), (1, 3, 4), (1, 2, 3), (0, 1, 2)]),
  (52, [(4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 5), (1, 3, 4), (1, 2, 4), (1, 2, 3)]),
  (2, [(4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (0, 1, 2)]),
  (93, [(4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4)]),
  (333, [(4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (452, [(4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 6), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (135, [(4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 6), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (76, [(4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 6), (1, 2, 4), (1, 2, 3), (1, 2, 3)]),
  (149, [(4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 6), (1, 3, 4), (0, 2, 4), (0, 1, 2)]),
  (108, [(4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 6), (1, 3, 4), (1, 2, 3), (0, 2, 3)]),
  (81, [(4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 6), (1, 3, 4), (1, 2, 3), (1, 2, 3)]),
  (190, [(4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 6), (2, 3, 4), (0, 2, 4), (0, 1, 2)]),
  (199, [(4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 6), (2, 3, 4), (1, 3, 4), (0, 2, 4)]),
  (56, [(4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 6), (2, 3, 4), (2, 3, 4), (0, 1, 3)]),
  (24, [(4, 5, 6), (4, 5, 6), (3, 4, 5), (1, 2, 5), (1, 2, 3), (1, 2, 3), (0, 1, 2)]),
  (108, [(4, 5, 6), (4, 5, 6), (3, 4, 5), (1, 3, 5), (1, 2, 4), (0, 1, 3), (0, 1, 2)]),
  (85, [(4, 5, 6), (4, 5, 6), (3, 4, 5), (1, 4, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (24, [(4, 5, 6), (4, 5, 6), (3, 4, 5), (2, 3, 4), (2, 3, 4), (1, 2, 3), (0, 1, 3)]),
  (68, [(4, 5, 6), (4, 5, 6), (3, 4, 5), (2, 3, 5), (1, 3, 4), (1, 2, 3), (1, 2, 3)]),
  (113, [(4, 5, 6), (4, 5, 6), (3, 4, 5), (2, 4, 5), (1, 2, 4), (0, 2, 3), (0, 1, 3)]),
  (86, [(4, 5, 6), (4, 5, 6), (3, 4, 5), (2, 4, 5), (2, 3, 4), (0, 1, 4), (0, 1, 2)]),
  (150, [(4, 5, 6), (4, 5, 6), (3, 4, 5), (2, 4, 5), (2, 3, 4), (1, 3, 4), (1, 2, 3)]),
  (47, [(4, 5, 6), (4, 5, 6), (3, 4, 5), (2, 4, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4)]),
  (43, [(4, 5, 6), (4, 5, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (0, 1, 3), (0, 1, 2)]),
  (1, [(4, 5, 6), (4, 5, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (1, 2, 4), (0, 1, 2)]),
  (135, [(4, 5, 6), (4, 5, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4)]),
  (69, [(4, 5, 6), (4, 5, 6), (3, 4, 5), (3, 4, 5), (1, 3, 4), (1, 2, 3), (0, 1, 2)]),
  (111, [(4, 5, 6), (4, 5, 6), (3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 3), (1, 2, 3)]),
  (83, [(4, 5, 6), (4, 5, 6), (3, 4, 5), (3, 4, 5), (2, 3, 4), (1, 2, 4), (1, 2, 3)]),
  (39, [(4, 5, 6), (4, 5, 6), (3, 4, 5), (3, 4, 5), (2, 3, 5), (1, 2, 3), (1, 2, 3)]),
  (149, [(4, 5, 6), (4, 5, 6), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (0, 3, 4)]),
  (14, [(4, 5, 6), (4, 5, 6), (3, 4, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 2, 3)]),
  (23, [(4, 5, 6), (4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 3, 4), (0, 1, 4)]),
  (216, [(4, 5, 6), (4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 4)]),
  (1, [(4, 5, 6), (4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (0, 1, 4)]),
  (42, [(4, 5, 6), (4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (0, 3, 4)]),
  (253, [(4, 5, 6), (4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5), (1, 3, 4)]),
  (244, [(4, 5, 6), (4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (0, 3, 5)]),
  (471, [(4, 5, 6), (4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 5)]),
  (99, [(4, 5, 6), (4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 1, 4)]),
  (212, [(4, 5, 6), (4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 3, 4)])
]

def certProj9_27 : List (Nat × List (Nat × Nat × Nat)) := [
  (210, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (0, 1, 5), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (4, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (272, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (137, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (164, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (33, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (1, 4, 5), (1, 2, 5), (1, 2, 3), (0, 1, 3)]),
  (68, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (2, 3, 4), (2, 3, 4), (0, 1, 4), (0, 1, 2)]),
  (28, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (2, 3, 4), (2, 3, 4), (0, 3, 4), (0, 1, 4)]),
  (83, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (2, 3, 4), (2, 3, 4), (1, 3, 4), (1, 2, 3)]),
  (339, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (85, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (2, 3, 5), (0, 3, 4), (0, 1, 4), (0, 1, 2)]),
  (66, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (2, 3, 5), (1, 2, 4), (1, 2, 3), (0, 2, 3)]),
  (99, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4), (1, 3, 4)]),
  (74, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (2, 4, 5), (1, 2, 4), (1, 2, 3), (1, 2, 3)]),
  (76, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (2, 4, 5), (1, 3, 4), (1, 2, 4), (0, 1, 3)]),
  (165, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (2, 4, 5), (1, 3, 5), (1, 2, 3), (1, 2, 3)]),
  (52, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (0, 3, 4), (0, 1, 4), (0, 1, 2)]),
  (74, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (0, 4, 5), (0, 1, 5), (0, 1, 2)]),
  (121, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (1, 2, 4), (1, 2, 3), (0, 1, 2)]),
  (145, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (1, 2, 5), (0, 1, 3), (0, 1, 2)]),
  (11, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (1, 2, 5), (0, 2, 3), (0, 1, 2)]),
  (125, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (1, 3, 4), (0, 2, 3), (0, 1, 2)]),
  (117, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (1, 3, 4), (1, 2, 4), (0, 2, 3)]),
  (27, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (1, 4, 5), (0, 2, 4), (0, 1, 2)]),
  (37, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (1, 4, 5), (1, 2, 4), (1, 2, 3)]),
  (155, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (1, 4, 5), (1, 2, 5), (1, 2, 3)]),
  (97, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (2, 3, 4), (1, 2, 4), (0, 1, 2)]),
  (1, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (2, 3, 4), (1, 3, 4), (0, 1, 3)]),
  (253, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (63, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 3, 4)]),
  (26, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (2, 4, 5), (0, 1, 3), (0, 1, 2)]),
  (200, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (2, 4, 5), (0, 3, 5), (0, 1, 3)]),
  (172, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (2, 4, 5), (1, 3, 4), (1, 2, 3)]),
  (47, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (0, 1, 2)]),
  (120, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 1, 2)]),
  (489, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (2, 3, 5)]),
  (390, [(4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5)]),
  (289, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (0, 2, 6), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (455, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (0, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2)]),
  (472, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3)]),
  (76, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (1, 2, 5), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (9, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (1, 2, 6), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (210, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (256, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (1, 4, 6), (0, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (41, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (2, 3, 4), (0, 1, 4), (0, 1, 2), (0, 1, 2)]),
  (56, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (2, 3, 4), (0, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (226, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (0, 2, 4)]),
  (50, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (2, 3, 5), (2, 3, 4), (0, 2, 3), (0, 1, 2)]),
  (84, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (2, 3, 5), (2, 3, 4), (0, 3, 4), (0, 1, 3)]),
  (175, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (2, 3, 6), (1, 2, 3), (0, 2, 3), (0, 1, 3)])
]

def certProj9_28 : List (Nat × List (Nat × Nat × Nat)) := [
  (347, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (2, 3, 6), (2, 3, 4), (1, 3, 4), (1, 2, 4)]),
  (271, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (2, 3, 6), (2, 3, 4), (2, 3, 4), (0, 3, 4)]),
  (23, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (2, 4, 5), (0, 2, 4), (0, 1, 2), (0, 1, 2)]),
  (4, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (2, 4, 5), (1, 2, 5), (0, 2, 3), (0, 1, 3)]),
  (159, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (2, 4, 5), (1, 3, 5), (1, 2, 3), (1, 2, 3)]),
  (100, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (2, 4, 5), (2, 3, 5), (1, 3, 4), (0, 2, 3)]),
  (135, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (2, 4, 6), (0, 3, 5), (0, 1, 4), (0, 1, 2)]),
  (48, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (2, 4, 6), (1, 2, 5), (1, 2, 3), (0, 1, 2)]),
  (46, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (2, 4, 6), (1, 3, 4), (1, 2, 4), (0, 1, 2)]),
  (254, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (2, 4, 6), (2, 3, 4), (2, 3, 4), (1, 3, 4)]),
  (164, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 5), (0, 2, 5), (0, 1, 2), (0, 1, 2)]),
  (138, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 5), (1, 3, 4), (0, 2, 4), (0, 1, 3)]),
  (156, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 5), (1, 4, 5), (1, 2, 3), (1, 2, 3)]),
  (229, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 5), (2, 3, 5), (1, 2, 4), (1, 2, 3)]),
  (362, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 5), (2, 3, 5), (2, 3, 4), (0, 1, 4)]),
  (38, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 4)]),
  (53, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 5), (2, 4, 5), (0, 3, 4), (0, 1, 3)]),
  (421, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (0, 2, 5), (0, 1, 2)]),
  (70, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (1, 2, 4), (0, 2, 3)]),
  (105, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (1, 3, 4), (1, 2, 3)]),
  (16, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 3)]),
  (24, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (2, 3, 5), (0, 2, 3)]),
  (96, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (2, 4, 5), (2, 3, 5)]),
  (48, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 2, 4)]),
  (109, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 2, 5)]),
  (65, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5)]),
  (540, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 6), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (235, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 6), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (129, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 6), (1, 2, 5), (0, 1, 3), (0, 1, 2)]),
  (151, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 6), (1, 2, 5), (1, 2, 3), (1, 2, 3)]),
  (41, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 6), (1, 3, 5), (1, 2, 3), (1, 2, 3)]),
  (139, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 6), (2, 3, 4), (1, 3, 4), (0, 2, 3)]),
  (194, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 6), (2, 3, 5), (2, 3, 4), (2, 3, 4)]),
  (29, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 6), (2, 4, 5), (0, 1, 3), (0, 1, 2)]),
  (96, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 6), (2, 4, 5), (0, 3, 4), (0, 1, 4)]),
  (90, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 6), (2, 4, 5), (0, 3, 5), (0, 1, 2)]),
  (83, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 6), (2, 4, 5), (1, 3, 4), (1, 2, 4)]),
  (235, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 6), (2, 4, 5), (2, 3, 4), (1, 3, 4)]),
  (125, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 6), (3, 4, 5), (0, 4, 5), (0, 1, 4)]),
  (127, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 6), (3, 4, 5), (1, 2, 3), (1, 2, 3)]),
  (20, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 6), (3, 4, 5), (1, 2, 5), (0, 2, 3)]),
  (154, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 6), (3, 4, 5), (2, 3, 5), (0, 2, 3)]),
  (44, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 6), (3, 4, 5), (2, 4, 5), (2, 3, 4)]),
  (398, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (0, 1, 2)]),
  (177, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (0, 4, 5)]),
  (324, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (1, 3, 4)]),
  (126, [(4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 3, 4)]),
  (320, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (526, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (0, 2, 3), (0, 1, 3), (0, 1, 2), (0, 1, 2)]),
  (285, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (0, 4, 6), (0, 1, 3), (0, 1, 2), (0, 1, 2)])
]

def certProj9_29 : List (Nat × List (Nat × Nat × Nat)) := [
  (133, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 2, 3), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (40, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 2, 3), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (193, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (393, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 2, 5), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (211, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 3, 4), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (68, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 3, 5), (1, 2, 3), (0, 1, 3), (0, 1, 2)]),
  (23, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 3, 6), (0, 1, 4), (0, 1, 2), (0, 1, 2)]),
  (351, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 3, 6), (1, 2, 3), (1, 2, 3), (0, 2, 3)]),
  (127, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 4, 5), (1, 2, 5), (0, 2, 3), (0, 1, 2)]),
  (158, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 4, 6), (1, 2, 5), (0, 2, 3), (0, 1, 2)]),
  (477, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 5, 6), (0, 1, 5), (0, 1, 2), (0, 1, 2)]),
  (213, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 5, 6), (0, 2, 3), (0, 1, 2), (0, 1, 2)]),
  (67, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 5, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (127, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 5, 6), (1, 2, 4), (0, 2, 3), (0, 1, 3)]),
  (277, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 5, 6), (1, 2, 4), (1, 2, 3), (0, 1, 3)]),
  (113, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 3, 4), (1, 2, 4), (1, 2, 3), (0, 1, 2)]),
  (172, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 3, 4), (2, 3, 4), (1, 2, 3), (1, 2, 3)]),
  (370, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (1, 3, 4)]),
  (345, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (102, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 3, 5), (2, 3, 4), (1, 2, 4), (0, 2, 3)]),
  (79, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 3, 6), (1, 3, 4), (0, 1, 4), (0, 1, 2)]),
  (218, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 3, 6), (2, 3, 4), (1, 3, 4), (0, 1, 3)]),
  (53, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 4, 5), (1, 3, 4), (0, 2, 3), (0, 1, 3)]),
  (45, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 4, 5), (1, 3, 4), (1, 2, 3), (0, 1, 2)]),
  (142, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 4, 5), (2, 3, 4), (0, 1, 2), (0, 1, 2)]),
  (75, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 4, 5), (2, 3, 4), (1, 2, 3), (1, 2, 3)]),
  (37, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 4, 5), (2, 3, 4), (1, 2, 4), (0, 2, 3)]),
  (94, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 4, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (81, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 4, 5), (2, 3, 5), (2, 3, 4), (0, 1, 3)]),
  (72, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 4, 6), (1, 2, 5), (1, 2, 3), (0, 1, 3)]),
  (168, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 4, 6), (2, 3, 4), (1, 2, 4), (1, 2, 3)]),
  (524, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 5, 6), (0, 2, 4), (0, 1, 3), (0, 1, 2)]),
  (189, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 5, 6), (1, 2, 6), (1, 2, 3), (1, 2, 3)]),
  (69, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 5, 6), (1, 3, 4), (1, 2, 3), (0, 2, 3)]),
  (204, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 4), (1, 2, 4), (0, 2, 3)]),
  (72, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 5), (0, 1, 3), (0, 1, 2)]),
  (21, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 5), (0, 2, 3), (0, 1, 2)]),
  (160, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 5), (1, 2, 4), (0, 1, 2)]),
  (438, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 6), (0, 1, 4), (0, 1, 2)]),
  (114, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 6), (2, 3, 4), (0, 2, 4)]),
  (176, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 6), (2, 3, 4), (0, 3, 4)]),
  (14, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 5), (1, 3, 5), (0, 2, 3), (0, 1, 2)]),
  (107, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 5), (1, 3, 5), (1, 2, 4), (0, 2, 3)]),
  (156, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 5), (2, 3, 5), (2, 3, 4), (1, 2, 3)]),
  (156, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 5), (2, 4, 5), (0, 3, 4), (0, 1, 4)]),
  (239, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 5), (2, 4, 5), (1, 3, 4), (0, 2, 4)]),
  (74, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 5), (2, 4, 5), (2, 3, 4), (2, 3, 4)]),
  (12, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (0, 3, 4)]),
  (138, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 5), (2, 4, 5), (2, 3, 5), (1, 2, 4)]),
  (91, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 5), (3, 4, 5), (0, 4, 5), (0, 1, 4)])
]

def certProj9_30 : List (Nat × List (Nat × Nat × Nat)) := [
  (262, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 5), (3, 4, 5), (1, 4, 5), (0, 2, 4)]),
  (358, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 5), (3, 4, 5), (1, 4, 5), (1, 2, 5)]),
  (85, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 5), (3, 4, 5), (2, 4, 5), (0, 1, 3)]),
  (28, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 5), (3, 4, 5), (2, 4, 5), (1, 3, 4)]),
  (74, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (0, 1, 4)]),
  (16, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (1, 4, 5)]),
  (602, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5), (3, 4, 5)]),
  (2, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 6), (1, 2, 3), (0, 2, 3), (0, 1, 2)]),
  (122, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 6), (1, 4, 5), (0, 2, 5), (0, 1, 3)]),
  (249, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 6), (1, 4, 5), (1, 2, 3), (1, 2, 3)]),
  (180, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 6), (2, 3, 4), (0, 2, 4), (0, 1, 2)]),
  (113, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 6), (2, 3, 4), (2, 3, 4), (1, 3, 4)]),
  (11, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 6), (2, 3, 5), (0, 1, 4), (0, 1, 2)]),
  (88, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 6), (2, 3, 5), (2, 3, 4), (0, 2, 3)]),
  (96, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 6), (2, 4, 5), (2, 3, 4), (0, 3, 4)]),
  (168, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (0, 1, 5), (0, 1, 2)]),
  (15, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (0, 3, 4), (0, 1, 3)]),
  (13, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (0, 4, 5), (0, 1, 3)]),
  (100, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (1, 3, 5), (0, 1, 2)]),
  (217, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (2, 3, 4), (2, 3, 4)]),
  (41, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (0, 4, 5)]),
  (287, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (1, 3, 5)]),
  (394, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (3, 4, 5), (2, 3, 5)]),
  (388, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 5, 6), (0, 4, 6), (0, 1, 4), (0, 1, 2)]),
  (142, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 5, 6), (2, 3, 5), (1, 2, 4), (0, 1, 2)]),
  (144, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 5, 6), (2, 3, 5), (2, 3, 4), (0, 2, 4)]),
  (221, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 5, 6), (2, 4, 6), (0, 3, 4), (0, 1, 3)]),
  (56, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 5, 6), (2, 4, 6), (1, 3, 4), (1, 2, 4)]),
  (210, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 5, 6), (2, 4, 6), (2, 3, 4), (2, 3, 4)]),
  (51, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 5, 6), (2, 4, 6), (2, 3, 5), (2, 3, 4)]),
  (129, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 5), (1, 3, 5), (1, 2, 4)]),
  (75, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 5), (2, 4, 5), (0, 3, 5)]),
  (143, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 5), (2, 4, 5), (1, 3, 5)]),
  (186, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (0, 2, 4)]),
  (187, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 5), (3, 4, 5), (1, 2, 5)]),
  (67, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 6), (0, 2, 3), (0, 1, 3)]),
  (422, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 6), (0, 2, 4), (0, 1, 3)]),
  (164, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 6), (1, 2, 3), (0, 1, 3)]),
  (45, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 6), (1, 4, 5), (1, 2, 5)]),
  (141, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 6), (2, 3, 5), (2, 3, 4)]),
  (229, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 6), (3, 4, 5), (0, 3, 5)]),
  (308, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (0, 1, 2), (0, 1, 2), (0, 1, 2)]),
  (622, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (0, 1, 4), (0, 1, 2), (0, 1, 2)]),
  (217, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (0, 1, 6), (0, 1, 2), (0, 1, 2)]),
  (70, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (0, 5, 6), (0, 1, 5), (0, 1, 2)]),
  (198, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 2, 3), (1, 2, 3), (0, 1, 3)]),
  (436, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 2, 3), (1, 2, 3), (1, 2, 3)]),
  (66, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 2, 4), (0, 2, 3), (0, 1, 2)]),
  (125, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 2, 6), (1, 2, 3), (0, 2, 3)]),
  (206, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 3, 6), (1, 2, 4), (1, 2, 3)])
]

def certProj9_31 : List (Nat × List (Nat × Nat × Nat)) := [
  (92, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 4, 5), (0, 2, 4), (0, 1, 3)]),
  (554, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 5, 6), (0, 1, 3), (0, 1, 2)]),
  (249, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 5, 6), (1, 2, 3), (0, 2, 3)]),
  (97, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 3, 4), (0, 2, 4), (0, 1, 3)]),
  (13, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 3, 4), (1, 3, 4), (0, 1, 2)]),
  (214, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 3, 4), (1, 3, 4), (1, 2, 3)]),
  (43, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 3, 4), (2, 3, 4), (1, 2, 3)]),
  (747, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 3, 4), (2, 3, 4), (2, 3, 4)]),
  (89, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 3, 5), (1, 2, 3), (1, 2, 3)]),
  (73, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 3, 5), (1, 3, 4), (0, 2, 4)]),
  (76, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 3, 5), (2, 3, 4), (0, 2, 3)]),
  (82, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 3, 6), (1, 3, 4), (1, 2, 3)]),
  (282, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 3, 6), (2, 3, 4), (0, 1, 2)]),
  (541, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 3, 6), (2, 3, 4), (1, 3, 4)]),
  (164, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 3, 6), (2, 3, 4), (2, 3, 4)]),
  (13, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 4, 6), (1, 2, 3), (0, 1, 2)]),
  (63, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 4, 6), (1, 2, 4), (0, 2, 3)]),
  (59, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 4, 6), (2, 3, 4), (0, 2, 3)]),
  (196, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 5, 6), (0, 2, 5), (0, 1, 3)]),
  (235, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 5, 6), (0, 3, 6), (0, 1, 2)]),
  (12, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 5, 6), (1, 2, 5), (1, 2, 3)]),
  (279, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 5, 6), (1, 2, 6), (1, 2, 3)]),
  (201, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 4), (1, 3, 4)]),
  (576, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 4), (2, 3, 4)]),
  (407, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 6), (0, 1, 2)]),
  (117, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 5, 6), (2, 3, 6), (0, 1, 3)]),
  (131, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 5), (1, 4, 5), (1, 2, 5)]),
  (195, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 5), (2, 4, 5), (2, 3, 4)]),
  (508, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 5), (3, 4, 5), (0, 1, 2)]),
  (8, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 5), (3, 4, 5), (0, 2, 5)]),
  (41, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 5), (3, 4, 5), (0, 4, 5)]),
  (172, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 5), (3, 4, 5), (1, 2, 3)]),
  (642, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 5), (3, 4, 5), (3, 4, 5)]),
  (195, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 6), (1, 2, 5), (1, 2, 3)]),
  (206, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 6), (1, 3, 5), (1, 2, 3)]),
  (226, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 6), (1, 4, 5), (0, 1, 5)]),
  (70, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 6), (2, 4, 5), (1, 2, 5)]),
  (14, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5), (2, 3, 5)]),
  (529, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 5, 6), (0, 1, 3), (0, 1, 2)]),
  (567, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 5, 6), (0, 3, 6), (0, 1, 4)]),
  (181, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 5, 6), (1, 2, 6), (0, 1, 3)]),
  (43, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 5, 6), (2, 3, 6), (0, 2, 3)]),
  (98, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 5, 6), (2, 4, 6), (0, 2, 5)]),
  (95, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 6), (1, 2, 3)]),
  (242, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (0, 1, 2), (0, 1, 2)]),
  (232, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (0, 1, 5), (0, 1, 2)]),
  (385, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (0, 4, 5), (0, 1, 4)]),
  (236, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (0, 4, 6), (0, 1, 2)]),
  (36, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 2, 3), (0, 2, 3)]),
  (561, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 2, 5), (0, 1, 2)])
]

def certProj9_32 : List (Nat × List (Nat × Nat × Nat)) := [
  (655, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 2, 6), (1, 2, 3)]),
  (123, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 4, 6), (0, 1, 4)]),
  (588, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 5, 6), (0, 1, 5)]),
  (405, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 5, 6), (1, 2, 4)]),
  (82, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 3, 4), (0, 1, 3)]),
  (826, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 3, 5), (2, 3, 4)]),
  (216, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 3, 6), (0, 2, 4)]),
  (588, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 4, 5), (1, 2, 5)]),
  (562, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 4, 6), (2, 3, 5)]),
  (441, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 5, 6), (0, 1, 5)]),
  (428, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 5, 6), (0, 2, 3)]),
  (326, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 5), (0, 3, 5)]),
  (112, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 5), (1, 4, 5)]),
  (516, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 5), (3, 4, 5)]),
  (182, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 6), (2, 3, 5)]),
  (168, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 4, 6), (3, 4, 5)]),
  (188, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 5, 6), (0, 1, 4)]),
  (279, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 5, 6), (1, 3, 6)]),
  (364, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 5, 6), (2, 3, 4)]),
  (600, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (3, 5, 6), (3, 4, 6)]),
  (86, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (0, 2, 5)]),
  (1045, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (0, 3, 6)]),
  (202, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (1, 4, 6)]),
  (707, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (2, 5, 6)]),
  (2167, [(4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6), (4, 5, 6)])
]

def certProj9_q1 : List (Nat × List RowTriple) :=
  certProj9_1 ++ certProj9_2 ++ certProj9_3 ++ certProj9_4 ++
  certProj9_5 ++ certProj9_6 ++ certProj9_7 ++ certProj9_8

def certProj9_q2 : List (Nat × List RowTriple) :=
  certProj9_9 ++ certProj9_10 ++ certProj9_11 ++ certProj9_12 ++
  certProj9_13 ++ certProj9_14 ++ certProj9_15 ++ certProj9_16

def certProj9_q3 : List (Nat × List RowTriple) :=
  certProj9_17 ++ certProj9_18 ++ certProj9_19 ++ certProj9_20 ++
  certProj9_21 ++ certProj9_22 ++ certProj9_23 ++ certProj9_24

def certProj9_q4 : List (Nat × List RowTriple) :=
  certProj9_25 ++ certProj9_26 ++ certProj9_27 ++ certProj9_28 ++
  certProj9_29 ++ certProj9_30 ++ certProj9_31 ++ certProj9_32

def certProj9 : List (Nat × List RowTriple) :=
  certProj9_q1 ++ certProj9_q2 ++ certProj9_q3 ++ certProj9_q4

theorem verifyWeightedProjBlocks9_certProj9 :
    verifyWeightedProjQuarters9 certProj9_q1 certProj9_q2 certProj9_q3 certProj9_q4 5007 333 = true := by
  decide +kernel

/-! ## Section D: Soundness of `verifyWeightedProjQuarters9` and Proof of `ES(9) ≤ 1384` -/

private lemma proj_natLt_iff (a b : ℕ) : natLt a b = true ↔ a < b := by
  unfold natLt
  cases h : Nat.ble b a
  · have h' : ¬ b ≤ a := by intro hle; rw [Nat.ble_eq.mpr hle] at h; cases h
    simp; omega
  · have h' : b ≤ a := Nat.ble_eq.mp h
    simp; omega

private lemma proj_validRowTriple_iff (maxW : ℕ) (t : RowTriple) :
    validRowTriple maxW t = true ↔ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 ≤ maxW := by
  unfold validRowTriple
  simp only [Bool.and_eq_true, proj_natLt_iff, Nat.ble_eq]
  tauto

private lemma proj_validRowStep_iff (t1 t2 : RowTriple) :
    validRowStep t1 t2 = true ↔
      t2.1 ≤ t1.1 ∧ t2.2.1 ≤ t1.2.1 ∧ t2.2.2 ≤ t1.2.2 ∧
      t2.2.1 ≤ t1.1 + 1 ∧ t2.2.2 ≤ t1.2.1 + 1 := by
  unfold validRowStep
  simp only [Bool.and_eq_true, Nat.ble_eq]
  tauto

private lemma proj_row_idx_cases {n : ℕ} (hn : n = 9) (r : Fin (n - 2)) :
    r.1 = 0 ∨ r.1 = 1 ∨ r.1 = 2 ∨ r.1 = 3 ∨ r.1 = 4 ∨ r.1 = 5 ∨ r.1 = 6 := by
  have hr : r.1 < n - 2 := r.2
  omega

private lemma proj_fin3_val_cases (c : Fin 3) : c.1 = 0 ∨ c.1 = 1 ∨ c.1 = 2 := by
  rcases c with ⟨v, hv⟩
  omega

def projThresholdMapOfRows {n : ℕ} (hn : n = 9) (rows : List RowTriple)
    (hLen : rows.length = 7) (hVal : validProjBlockRows 6 rows = true) :
    ValidProjectiveBlockMap n where
  val := fun r c => rowTripleCol (rowTripleAtNat rows r.1) c
  strict_row := by
    rcases rows with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
      try (simp at hLen)
    simp only [validProjBlockRows, Bool.and_eq_true, proj_validRowTriple_iff,
      proj_validRowStep_iff] at hVal
    intro r
    rcases proj_row_idx_cases hn r with hr | hr | hr | hr | hr | hr | hr <;>
      simp only [rowTripleAtNat, hr, List.getD_cons_zero, List.getD_cons_succ, rowTripleCol,
        Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
        (by decide : (1 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1)] <;>
      omega
  antitone_row := by
    rcases rows with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
      try (simp at hLen)
    simp only [validProjBlockRows, Bool.and_eq_true, proj_validRowTriple_iff,
      proj_validRowStep_iff] at hVal
    intro r₁ r₂ c hr
    have hr12 : r₁.1 ≤ r₂.1 := hr
    rcases proj_row_idx_cases hn r₁ with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
    rcases proj_row_idx_cases hn r₂ with h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
    (try omega) <;>
    (rcases proj_fin3_val_cases c with hc | hc | hc <;>
      simp only [rowTripleAtNat, h1, h2, List.getD_cons_zero, List.getD_cons_succ, rowTripleCol,
        hc, ↓reduceIte,
        (by decide : (1 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1)];
      all_goals omega)
  cross_step := by
    rcases rows with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
      try (simp at hLen)
    simp only [validProjBlockRows, Bool.and_eq_true, proj_validRowTriple_iff,
      proj_validRowStep_iff] at hVal
    intro r₁ r₂ hr
    have hr12 : r₁.1 < r₂.1 := hr
    rcases proj_row_idx_cases hn r₁ with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
    rcases proj_row_idx_cases hn r₂ with h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
    (try omega) <;>
    (simp only [rowTripleAtNat, h1, h2, List.getD_cons_zero, List.getD_cons_succ, rowTripleCol,
      Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
      (by decide : (1 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1)];
      all_goals omega)

private lemma validAllProjCerts_spec :
    ∀ (cs : List (Nat × List RowTriple)) (acc sumW : ℕ),
      validAllProjCerts 6 7 cs acc = some sumW →
      sumW = acc + sumCertWeights cs ∧
      ∀ p ∈ cs, p.2.length = 7 ∧ validProjBlockRows 6 p.2 = true
  | [], acc, sumW, h => by
    simp only [validAllProjCerts, Option.some.injEq] at h
    exact ⟨by simp [sumCertWeights, h], fun _ hp => nomatch hp⟩
  | (wt, rows) :: cs, acc, sumW, h => by
    unfold validAllProjCerts at h
    split_ifs at h with hCond
    · simp only [Bool.and_eq_true, Nat.beq_eq] at hCond
      obtain ⟨hSum, hAll⟩ := validAllProjCerts_spec cs (acc + wt) sumW h
      refine ⟨by simp [sumCertWeights]; omega, ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hTail
      · exact hCond
      · exact hAll p hTail

private noncomputable def projSumMatchingWeights (vs : List ℕ) : List ActiveBlock → ℕ
  | [] => 0
  | (wt, maxC, ts) :: rest =>
    (if MatchesAntitoneTail maxC ts vs then wt else 0) + projSumMatchingWeights vs rest

private lemma projSumMatchingWeights_append (vs : List ℕ) :
    ∀ (xs ys : List (Nat × List RowTriple)),
      projSumMatchingWeights vs (initActiveBlocks (xs ++ ys)) =
        projSumMatchingWeights vs (initActiveBlocks xs) +
          projSumMatchingWeights vs (initActiveBlocks ys)
  | [], _ => by simp [initActiveBlocks, projSumMatchingWeights]
  | (wt, rows) :: xs, ys => by
    simp only [List.cons_append, initActiveBlocks, projSumMatchingWeights,
      projSumMatchingWeights_append vs xs ys]
    omega

private lemma validProjBlockRows_strict :
    ∀ (rows : List RowTriple), validProjBlockRows 6 rows = true →
      ∀ t ∈ rows, t.1 < t.2.1 ∧ t.2.1 < t.2.2
  | [], h => by simp [validProjBlockRows] at h
  | [t], h => by
    simp only [validProjBlockRows, proj_validRowTriple_iff] at h
    intro x hx; simp at hx; subst hx; exact ⟨h.1, h.2.1⟩
  | t1 :: t2 :: rest, h => by
    simp only [validProjBlockRows, Bool.and_eq_true, proj_validRowTriple_iff] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hTail
    · exact ⟨h.1.1.1, h.1.1.2.1⟩
    · exact validProjBlockRows_strict (t2 :: rest) h.2 x hTail

private def ValidProjAntitoneVals : ℕ → List ℕ → Prop
  | _, [] => True
  | prevW, v :: vs => v ≤ prevW ∧ ValidProjAntitoneVals v vs

private def WellFormedTrie : ℕ → ℕ → PascalTrie → Prop
  | 0, _, .leaf _ => True
  | r + 1, 0, .onlyZero sub => WellFormedTrie r 0 sub
  | r + 1, w + 1, .split w' pickTop dropTop =>
      w' = w ∧ WellFormedTrie r (w + 1) pickTop ∧ WellFormedTrie (r + 1) w dropTop
  | _, _, _ => False

private def evalPascalTrie : PascalTrie → List ℕ → ℕ
  | .leaf cov, [] => cov
  | .onlyZero sub, _ :: vs => evalPascalTrie sub vs
  | .split w pickTop dropTop, v :: vs =>
    if v = w + 1 then evalPascalTrie pickTop vs
    else evalPascalTrie dropTop (v :: vs)
  | _, _ => 0
termination_by structural tr => tr

private lemma zeroPascalTrie_wf_and_zero :
    ∀ (b r prevW : ℕ), r + prevW ≤ b →
      WellFormedTrie r prevW (zeroPascalTrie b r prevW) ∧
      ∀ vs : List ℕ, evalPascalTrie (zeroPascalTrie b r prevW) vs = 0
  | 0, r, prevW, hLe => by
    have hr0 : r = 0 := by omega
    subst hr0
    refine ⟨trivial, fun vs => ?_⟩
    cases vs <;> rfl
  | b + 1, 0, prevW, _ => by
    refine ⟨trivial, fun vs => ?_⟩
    cases vs <;> rfl
  | b + 1, r + 1, 0, hLe => by
    obtain ⟨hWF, hZ⟩ := zeroPascalTrie_wf_and_zero b r 0 (by omega)
    refine ⟨hWF, fun vs => ?_⟩
    cases vs with
    | nil => rfl
    | cons v vs' => exact hZ vs'
  | b + 1, r + 1, w + 1, hLe => by
    obtain ⟨hWFP, hZP⟩ := zeroPascalTrie_wf_and_zero b r (w + 1) (by omega)
    obtain ⟨hWFD, hZD⟩ := zeroPascalTrie_wf_and_zero b (r + 1) w (by omega)
    refine ⟨⟨rfl, hWFP, hWFD⟩, fun vs => ?_⟩
    cases vs with
    | nil => rfl
    | cons v vs' =>
      simp only [zeroPascalTrie, evalPascalTrie]
      split_ifs
      · exact hZP vs'
      · exact hZD (v :: vs')

private lemma allPascalTrieLe_sound (maxCov : ℕ) :
    ∀ (tr : PascalTrie) (vs : List ℕ),
      allPascalTrieLe maxCov tr = true → evalPascalTrie tr vs ≤ maxCov
  | .leaf cov, [], h => Nat.ble_eq.mp h
  | .leaf _, _ :: _, _ => Nat.zero_le _
  | .onlyZero _, [], _ => Nat.zero_le _
  | .onlyZero sub, _ :: vs, h => allPascalTrieLe_sound maxCov sub vs h
  | .split _ _ _, [], _ => Nat.zero_le _
  | .split _ p d, v :: vs, h => by
    simp only [allPascalTrieLe, Bool.and_eq_true] at h
    simp only [evalPascalTrie]
    split_ifs
    · exact allPascalTrieLe_sound maxCov p vs h.1
    · exact allPascalTrieLe_sound maxCov d (v :: vs) h.2

private lemma mergePascalTrie_spec :
    ∀ (t1 t2 : PascalTrie) (r prevW : ℕ),
      WellFormedTrie r prevW t1 → WellFormedTrie r prevW t2 →
      WellFormedTrie r prevW (mergePascalTrie t1 t2) ∧
      ∀ vs : List ℕ, vs.length = r →
        evalPascalTrie (mergePascalTrie t1 t2) vs =
          evalPascalTrie t1 vs + evalPascalTrie t2 vs
  | .leaf c1, t2, r, prevW, h1, h2 => by
    cases r with
    | succ r' => cases prevW <;> simp [WellFormedTrie] at h1
    | zero =>
      cases t2 with
      | onlyZero _ => simp [WellFormedTrie] at h2
      | split _ _ _ => simp [WellFormedTrie] at h2
      | leaf c2 =>
        refine ⟨trivial, fun vs hLen => ?_⟩
        cases vs with
        | cons _ _ => simp at hLen
        | nil => rfl
  | .onlyZero s1, t2, r, prevW, h1, h2 => by
    cases r with
    | zero => simp [WellFormedTrie] at h1
    | succ r' =>
      cases prevW with
      | succ _ => simp [WellFormedTrie] at h1
      | zero =>
        cases t2 with
        | leaf _ => simp [WellFormedTrie] at h2
        | split _ _ _ => simp [WellFormedTrie] at h2
        | onlyZero s2 =>
          obtain ⟨hWF, hEv⟩ := mergePascalTrie_spec s1 s2 r' 0 h1 h2
          refine ⟨hWF, fun vs hLen => ?_⟩
          cases vs with
          | nil => simp at hLen
          | cons v vs' => exact hEv vs' (by simp at hLen; exact hLen)
  | .split w1 p1 d1, t2, r, prevW, h1, h2 => by
    rcases r with _ | r'
    · simp [WellFormedTrie] at h1
    rcases prevW with _ | pw
    · simp [WellFormedTrie] at h1
    obtain ⟨hw1, hP1, hD1⟩ := h1
    cases t2 with
    | leaf _ => simp [WellFormedTrie] at h2
    | onlyZero _ => simp [WellFormedTrie] at h2
    | split w2 p2 d2 =>
      obtain ⟨hw2, hP2, hD2⟩ := h2
      rw [hw1, hw2]
      obtain ⟨hWFP, hEvP⟩ := mergePascalTrie_spec p1 p2 r' (pw + 1) hP1 hP2
      obtain ⟨hWFD, hEvD⟩ := mergePascalTrie_spec d1 d2 (r' + 1) pw hD1 hD2
      refine ⟨⟨rfl, hWFP, hWFD⟩, fun vs hLen => ?_⟩
      cases vs with
      | nil => simp at hLen
      | cons v vs' =>
        simp only [mergePascalTrie, evalPascalTrie]
        split_ifs
        · exact hEvP vs' (by simp at hLen; exact hLen)
        · exact hEvD (v :: vs') hLen

private lemma addBlockPascalTrie_spec (wt : ℕ) :
    ∀ (tr : PascalTrie) (r prevW maxC : ℕ) (ts : List RowTriple),
      WellFormedTrie r prevW tr →
      ts.length = r →
      (∀ t ∈ ts, t.1 < t.2.1 ∧ t.2.1 < t.2.2) →
      WellFormedTrie r prevW (addBlockPascalTrie wt tr maxC ts) ∧
      (∀ vs : List ℕ, vs.length = r → ValidProjAntitoneVals prevW vs →
        evalPascalTrie tr vs ≤ evalPascalTrie (addBlockPascalTrie wt tr maxC ts) vs ∧
        (MatchesAntitoneTail maxC ts vs →
          evalPascalTrie tr vs + wt ≤ evalPascalTrie (addBlockPascalTrie wt tr maxC ts) vs))
  | .leaf cov, r, prevW, maxC, ts, hWF, hLen, _ => by
    cases r with
    | succ r' => cases prevW <;> simp [WellFormedTrie] at hWF
    | zero =>
      cases ts with
      | cons _ _ => simp at hLen
      | nil =>
        refine ⟨trivial, fun vs hVsLen _ => ?_⟩
        cases vs with
        | cons _ _ => simp at hVsLen
        | nil =>
          simp only [addBlockPascalTrie, evalPascalTrie]
          exact ⟨by omega, fun _ => by omega⟩
  | .onlyZero sub, r, prevW, maxC, ts, hWF, hLen, hStrict => by
    cases r with
    | zero => simp [WellFormedTrie] at hWF
    | succ r' =>
      cases prevW with
      | succ _ => simp [WellFormedTrie] at hWF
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
          | cons v vs' =>
            have hv0 : v ≤ 0 := hV.1
            have haNe0 : a ≠ 0 := by intro h0; subst h0; simp at hA0
            refine ⟨le_rfl, fun hM => ?_⟩
            rcases hM with ⟨_, hvc, _⟩ | ⟨_, hvb, _⟩ | ⟨hva, _⟩ <;> omega
        · simp only [↓reduceIte]
          have haEq : a = 0 := Nat.beq_eq.mp hA0
          obtain ⟨hWF', hEv'⟩ := addBlockPascalTrie_spec wt sub r' 0 0 ts' hWF hLen' hStrict'
          refine ⟨hWF', fun vs hVsLen hV => ?_⟩
          cases vs with
          | nil => simp at hVsLen
          | cons v vs' =>
            obtain ⟨hv0, hV'⟩ := hV
            have hvEq0 : v = 0 := by omega
            subst hvEq0
            obtain ⟨hLe', hMatch'⟩ := hEv' vs' (by simp at hVsLen; exact hVsLen) hV'
            simp only [evalPascalTrie]
            refine ⟨hLe', fun hM => ?_⟩
            rcases hM with ⟨_, hvc, _⟩ | ⟨_, hvb, _⟩ | ⟨_, hT⟩
            · omega
            · omega
            · exact hMatch' hT
  | .split w pickTop dropTop, r, prevW, maxC, ts, hWF, hLen, hStrict => by
    cases r with
    | zero => simp [WellFormedTrie] at hWF
    | succ r' =>
      cases prevW with
      | zero => simp [WellFormedTrie] at hWF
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
        have hPick : WellFormedTrie r' (w + 1) pickTop' ∧
            (∀ vs' : List ℕ, vs'.length = r' → ValidProjAntitoneVals (w + 1) vs' →
              evalPascalTrie pickTop vs' ≤ evalPascalTrie pickTop' vs' ∧
              (MatchesAntitoneTail maxC ((a, b, c) :: ts') ((w + 1) :: vs') →
                evalPascalTrie pickTop vs' + wt ≤ evalPascalTrie pickTop' vs')) := by
          dsimp only [pickTop']
          cases hC2 : (Nat.ble 2 maxC && Nat.beq (w + 1) c)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hC1 : (Nat.ble 1 maxC && Nat.beq (w + 1) b)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases hC0 : Nat.beq (w + 1) a
              · simp only [Bool.false_eq_true, ↓reduceIte]
                refine ⟨hWFPick, fun vs' _ _ => ⟨le_rfl, fun hM => ?_⟩⟩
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
                obtain ⟨hW0, hE0⟩ := addBlockPascalTrie_spec wt pickTop r' (w + 1) 0 ts' hWFPick hLen' hStrict'
                refine ⟨hW0, fun vs' hL hV => ⟨(hE0 vs' hL hV).1, fun hM => ?_⟩⟩
                rcases hM with ⟨_, hvc, _⟩ | ⟨_, hvb, _⟩ | ⟨_, hT⟩
                · omega
                · omega
                · exact (hE0 vs' hL hV).2 hT
            · simp only [↓reduceIte]
              simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hC1
              obtain ⟨hW1, hE1⟩ := addBlockPascalTrie_spec wt pickTop r' (w + 1) 1 ts' hWFPick hLen' hStrict'
              refine ⟨hW1, fun vs' hL hV => ⟨(hE1 vs' hL hV).1, fun hM => ?_⟩⟩
              rcases hM with ⟨_, hvc, _⟩ | ⟨_, _, hT⟩ | ⟨hva, _⟩
              · omega
              · exact (hE1 vs' hL hV).2 hT
              · omega
          · simp only [↓reduceIte]
            simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hC2
            obtain ⟨hW2, hE2⟩ := addBlockPascalTrie_spec wt pickTop r' (w + 1) 2 ts' hWFPick hLen' hStrict'
            refine ⟨hW2, fun vs' hL hV => ⟨(hE2 vs' hL hV).1, fun hM => ?_⟩⟩
            rcases hM with ⟨_, _, hT⟩ | ⟨_, hvb, _⟩ | ⟨hva, _⟩
            · exact (hE2 vs' hL hV).2 hT
            · omega
            · omega
        have hDrop : WellFormedTrie (r' + 1) w dropTop' ∧
            (∀ vs : List ℕ, vs.length = r' + 1 → ValidProjAntitoneVals w vs →
              evalPascalTrie dropTop vs ≤ evalPascalTrie dropTop' vs ∧
              (MatchesAntitoneTail maxC ((a, b, c) :: ts') vs →
                evalPascalTrie dropTop vs + wt ≤ evalPascalTrie dropTop' vs)) := by
          dsimp only [dropTop']
          cases hAw : Nat.ble a w
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hNotLe : ¬ a ≤ w := by
              intro hle; rw [Nat.ble_eq.mpr hle] at hAw; cases hAw
            refine ⟨hWFDrop, fun vs hVsLen hV => ⟨le_rfl, fun hM => ?_⟩⟩
            cases vs with
            | nil => simp at hVsLen
            | cons v vs' =>
              have hvw : v ≤ w := hV.1
              rcases hM with ⟨_, hvc, _⟩ | ⟨_, hvb, _⟩ | ⟨hva, _⟩ <;> omega
          · simp only [↓reduceIte]
            exact addBlockPascalTrie_spec wt dropTop (r' + 1) w maxC ((a, b, c) :: ts')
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
          simp only [evalPascalTrie]
          by_cases hvTop : v = w + 1
          · simp only [hvTop, ↓reduceIte]
            subst hvTop
            exact hPick.2 vs' hVsLen' hV'
          · simp only [hvTop, ↓reduceIte]
            have hvw : v ≤ w := by omega
            exact hDrop.2 (v :: vs') hVsLen ⟨hvw, hV'⟩

private lemma addChunkPascalTrie_spec :
    ∀ (cs : List (Nat × List RowTriple)) (tr : PascalTrie),
      WellFormedTrie 7 6 tr →
      (∀ p ∈ cs, p.2.length = 7 ∧ validProjBlockRows 6 p.2 = true) →
      WellFormedTrie 7 6 (addChunkPascalTrie cs tr) ∧
      ∀ (vs : List ℕ), vs.length = 7 → ValidProjAntitoneVals 6 vs →
        evalPascalTrie tr vs + projSumMatchingWeights vs (initActiveBlocks cs) ≤
          evalPascalTrie (addChunkPascalTrie cs tr) vs
  | [], tr, hWF, _ => ⟨hWF, fun _ _ _ => by simp [initActiveBlocks, projSumMatchingWeights, addChunkPascalTrie]⟩
  | (wt, rows) :: cs, tr, hWF, hAll => by
    have hp := hAll (wt, rows) (by simp)
    have hStrict := validProjBlockRows_strict rows hp.2
    obtain ⟨hWF1, hEv1⟩ := addBlockPascalTrie_spec wt tr 7 6 2 rows hWF hp.1 hStrict
    obtain ⟨hWF2, hEv2⟩ := addChunkPascalTrie_spec cs (addBlockPascalTrie wt tr 2 rows) hWF1
      (fun p hp' => hAll p (List.mem_cons_of_mem _ hp'))
    refine ⟨hWF2, fun vs hL hV => ?_⟩
    have hStep1 := hEv1 vs hL hV
    have hStep2 := hEv2 vs hL hV
    simp only [addChunkPascalTrie, initActiveBlocks, projSumMatchingWeights]
    by_cases hM : MatchesAntitoneTail 2 rows vs
    · have := hStep1.2 hM
      simp only [hM, ↓reduceIte]
      omega
    · have := hStep1.1
      simp only [hM, ↓reduceIte]
      omega

private def projProfileVals {n : ℕ} (hn : n = 9) (w : Fin (n - 2) → Fin (n - 3 + 1)) : List ℕ :=
  [(w ⟨0, by omega⟩).1, (w ⟨1, by omega⟩).1, (w ⟨2, by omega⟩).1,
   (w ⟨3, by omega⟩).1, (w ⟨4, by omega⟩).1, (w ⟨5, by omega⟩).1, (w ⟨6, by omega⟩).1]

private lemma proj_step_match_one_row (maxC : ℕ) (t : RowTriple) (c : Fin 3)
    (hc : c.1 ≤ maxC) {ts : List RowTriple} {vs : List ℕ}
    (hTail : MatchesAntitoneTail c.1 ts vs) :
    MatchesAntitoneTail maxC (t :: ts) (rowTripleCol t c :: vs) := by
  rcases t with ⟨a, b, d⟩
  rcases proj_fin3_val_cases c with h0 | h1 | h2
  · right; right
    refine ⟨?_, by simpa [h0] using hTail⟩
    simp [rowTripleCol, h0]
  · right; left
    refine ⟨by omega, ?_, by simpa [h1] using hTail⟩
    simp [rowTripleCol, h1]
  · left
    refine ⟨by omega, ?_, by simpa [h2] using hTail⟩
    simp [rowTripleCol, h2]

private lemma matchesAntitoneTail_of_mem_projBlockImage {n : ℕ} (hn : n = 9)
    (rows : List RowTriple) (hLen : rows.length = 7) (hVal : validProjBlockRows 6 rows = true)
    {w : Fin (n - 2) → Fin (n - 3 + 1)}
    (hw : w ∈ projBlockImage (projThresholdMapOfRows hn rows hLen hVal)) :
    MatchesAntitoneTail 2 rows (projProfileVals hn w) := by
  rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
  have huAnti := (Finset.mem_filter.mp hu).2
  let r0 : Fin (n - 2) := ⟨0, by omega⟩
  let r1 : Fin (n - 2) := ⟨1, by omega⟩
  let r2 : Fin (n - 2) := ⟨2, by omega⟩
  let r3 : Fin (n - 2) := ⟨3, by omega⟩
  let r4 : Fin (n - 2) := ⟨4, by omega⟩
  let r5 : Fin (n - 2) := ⟨5, by omega⟩
  let r6 : Fin (n - 2) := ⟨6, by omega⟩
  have h20 : (u r0).1 ≤ 2 := by have := (u r0).2; omega
  have h01 : (u r1).1 ≤ (u r0).1 := huAnti r0 r1 (show (0 : ℕ) ≤ 1 by omega)
  have h12 : (u r2).1 ≤ (u r1).1 := huAnti r1 r2 (show (1 : ℕ) ≤ 2 by omega)
  have h23 : (u r3).1 ≤ (u r2).1 := huAnti r2 r3 (show (2 : ℕ) ≤ 3 by omega)
  have h34 : (u r4).1 ≤ (u r3).1 := huAnti r3 r4 (show (3 : ℕ) ≤ 4 by omega)
  have h45 : (u r5).1 ≤ (u r4).1 := huAnti r4 r5 (show (4 : ℕ) ≤ 5 by omega)
  have h56 : (u r6).1 ≤ (u r5).1 := huAnti r5 r6 (show (5 : ℕ) ≤ 6 by omega)
  rcases rows with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hLen)
  dsimp [projProfileVals, projBlockProfileMap, projThresholdMapOfRows, rowTripleAtNat]
  exact proj_step_match_one_row 2 t0 (u r0) h20
    (proj_step_match_one_row (u r0).1 t1 (u r1) h01
      (proj_step_match_one_row (u r1).1 t2 (u r2) h12
        (proj_step_match_one_row (u r2).1 t3 (u r3) h23
          (proj_step_match_one_row (u r3).1 t4 (u r4) h34
            (proj_step_match_one_row (u r4).1 t5 (u r5) h45
              (proj_step_match_one_row (u r5).1 t6 (u r6) h56 trivial))))))

private lemma projProfileVals_valid_of_mem_antitone {n : ℕ} (hn : n = 9)
    {w : Fin (n - 2) → Fin (n - 3 + 1)}
    (hw : w ∈ antitoneProfiles (n - 3) (n - 2)) :
    ValidProjAntitoneVals 6 (projProfileVals hn w) := by
  have hwAnti := (Finset.mem_filter.mp hw).2
  let r0 : Fin (n - 2) := ⟨0, by omega⟩
  let r1 : Fin (n - 2) := ⟨1, by omega⟩
  let r2 : Fin (n - 2) := ⟨2, by omega⟩
  let r3 : Fin (n - 2) := ⟨3, by omega⟩
  let r4 : Fin (n - 2) := ⟨4, by omega⟩
  let r5 : Fin (n - 2) := ⟨5, by omega⟩
  let r6 : Fin (n - 2) := ⟨6, by omega⟩
  have h0 : (w r0).1 ≤ 6 := by have := (w r0).2; omega
  have h01 : (w r1).1 ≤ (w r0).1 := hwAnti r0 r1 (show (0 : ℕ) ≤ 1 by omega)
  have h12 : (w r2).1 ≤ (w r1).1 := hwAnti r1 r2 (show (1 : ℕ) ≤ 2 by omega)
  have h23 : (w r3).1 ≤ (w r2).1 := hwAnti r2 r3 (show (2 : ℕ) ≤ 3 by omega)
  have h34 : (w r4).1 ≤ (w r3).1 := hwAnti r3 r4 (show (3 : ℕ) ≤ 4 by omega)
  have h45 : (w r5).1 ≤ (w r4).1 := hwAnti r4 r5 (show (4 : ℕ) ≤ 5 by omega)
  have h56 : (w r6).1 ≤ (w r5).1 := hwAnti r5 r6 (show (5 : ℕ) ≤ 6 by omega)
  exact ⟨h0, h01, h12, h23, h34, h45, h56, trivial⟩

private noncomputable def projCertCoverSum {n : ℕ} (hn : n = 9)
    (w : Fin (n - 2) → Fin (n - 3 + 1)) :
    ∀ (cs : List (Nat × List RowTriple)),
      (∀ p ∈ cs, p.2.length = 7 ∧ validProjBlockRows 6 p.2 = true) → ℕ
  | [], _ => 0
  | (wt, rows) :: cs, hAll =>
    let hp := hAll (wt, rows) (by simp)
    (if w ∈ projBlockImage (projThresholdMapOfRows hn rows hp.1 hp.2) then wt else 0) +
      projCertCoverSum hn w cs (fun p hp' => hAll p (List.mem_cons_of_mem _ hp'))

private lemma projCertCoverSum_le_sumMatching {n : ℕ} (hn : n = 9)
    (w : Fin (n - 2) → Fin (n - 3 + 1)) :
    ∀ (cs : List (Nat × List RowTriple))
      (hAll : ∀ p ∈ cs, p.2.length = 7 ∧ validProjBlockRows 6 p.2 = true),
      projCertCoverSum hn w cs hAll ≤
        projSumMatchingWeights (projProfileVals hn w) (initActiveBlocks cs)
  | [], _ => le_rfl
  | (wt, rows) :: cs, hAll => by
    let hp := hAll (wt, rows) (by simp)
    have hIH := projCertCoverSum_le_sumMatching hn w cs
      (fun p hp' => hAll p (List.mem_cons_of_mem _ hp'))
    simp only [projCertCoverSum, initActiveBlocks, projSumMatchingWeights]
    by_cases hw : w ∈ projBlockImage (projThresholdMapOfRows hn rows hp.1 hp.2)
    · have hM := matchesAntitoneTail_of_mem_projBlockImage hn rows hp.1 hp.2 hw
      simp only [hw, hM, ↓reduceIte]
      omega
    · simp only [hw, ↓reduceIte, zero_add]
      split_ifs <;> omega

private lemma proj_double_count_missing {n : ℕ} (hn : n = 9)
    (Miss : Finset (Fin (n - 2) → Fin (n - 3 + 1))) :
    ∀ (cs : List (Nat × List RowTriple))
      (hAll : ∀ p ∈ cs, p.2.length = 7 ∧ validProjBlockRows 6 p.2 = true),
      (∀ (rows : List RowTriple) (h1 : rows.length = 7) (h2 : validProjBlockRows 6 rows = true),
        7 ≤ (Miss ∩ projBlockImage (projThresholdMapOfRows hn rows h1 h2)).card) →
      7 * sumCertWeights cs ≤ ∑ w ∈ Miss, projCertCoverSum hn w cs hAll
  | [], _, _ => by simp [sumCertWeights, projCertCoverSum]
  | (wt, rows) :: cs, hAll, hEach => by
    let hp := hAll (wt, rows) (by simp)
    let Im := projBlockImage (projThresholdMapOfRows hn rows hp.1 hp.2)
    have hIH := proj_double_count_missing hn Miss cs
      (fun p hp' => hAll p (List.mem_cons_of_mem _ hp')) hEach
    have h7 : 7 ≤ (Miss ∩ Im).card := hEach rows hp.1 hp.2
    have hHeadSum : ∑ w ∈ Miss, (if w ∈ Im then wt else 0) = wt * (Miss ∩ Im).card := by
      have hFilter : Miss ∩ Im = Miss.filter (fun w => w ∈ Im) := by
        ext w; simp
      rw [hFilter, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hSplitSum :
        ∑ w ∈ Miss, projCertCoverSum hn w ((wt, rows) :: cs) hAll =
        (∑ w ∈ Miss, if w ∈ Im then wt else 0) +
        (∑ w ∈ Miss, projCertCoverSum hn w cs
          (fun p hp' => hAll p (List.mem_cons_of_mem _ hp'))) := by
      rw [← Finset.sum_add_distrib]
      rfl
    rw [hSplitSum, hHeadSum]
    have hMul : 7 * wt ≤ wt * (Miss ∩ Im).card := by
      rw [Nat.mul_comm 7 wt]
      exact Nat.mul_le_mul_left wt h7
    simp only [sumCertWeights, Nat.mul_add]
    omega

/-- Parametric soundness of `verifyWeightedProjQuarters9` (kept symbolic in `n = 9` so all
`Finset`s share `Classical.typeDecidableEq` without unfolding `Fin 7 → Fin 7`). -/
theorem verifyWeightedProjQuarters9_sound {n : ℕ} (hn : n = 9)
    {q1 q2 q3 q4 : List (Nat × List RowTriple)} {maxCov saving : ℕ}
    (hVer : verifyWeightedProjQuarters9 q1 q2 q3 q4 maxCov saving = true)
    {N : ℕ} {cfg : OrderedPlanarConfig N} (hAvoid : AvoidsCapAndGon n (n - 1) cfg) :
    N ≤ 1716 - (saving + 1) := by
  unfold verifyWeightedProjQuarters9 at hVer
  simp only [Bool.and_eq_true, proj_natLt_iff] at hVer
  rcases hVer with ⟨hMaxPos, hMatch⟩
  let certs := q1 ++ q2 ++ q3 ++ q4
  cases hV : validAllProjCerts 6 7 certs 0 with
  | none =>
    change (match validAllProjCerts 6 7 certs 0 with | none => false | some _ => _) = true at hMatch
    rw [hV] at hMatch; simp at hMatch
  | some sumW =>
    change (match validAllProjCerts 6 7 certs 0 with
      | none => false
      | some sumW =>
        let z := zeroPascalTrie 13 7 6
        let t12 := mergePascalTrie (addChunkPascalTrie q1 z) (addChunkPascalTrie q2 z)
        let t34 := mergePascalTrie (addChunkPascalTrie q3 z) (addChunkPascalTrie q4 z)
        natLt (saving * maxCov) (7 * sumW) &&
        allPascalTrieLe maxCov (mergePascalTrie t12 t34)) = true at hMatch
    rw [hV] at hMatch
    simp only [Bool.and_eq_true, proj_natLt_iff] at hMatch
    rcases hMatch with ⟨hStrictMul, hChk⟩
    obtain ⟨hSumEq, hAll⟩ := validAllProjCerts_spec certs 0 sumW hV
    rw [zero_add] at hSumEq
    have hAll1 : ∀ p ∈ q1, p.2.length = 7 ∧ validProjBlockRows 6 p.2 = true :=
      fun p hp => hAll p (by simp [certs, hp])
    have hAll2 : ∀ p ∈ q2, p.2.length = 7 ∧ validProjBlockRows 6 p.2 = true :=
      fun p hp => hAll p (by simp [certs, hp])
    have hAll3 : ∀ p ∈ q3, p.2.length = 7 ∧ validProjBlockRows 6 p.2 = true :=
      fun p hp => hAll p (by simp [certs, hp])
    have hAll4 : ∀ p ∈ q4, p.2.length = 7 ∧ validProjBlockRows 6 p.2 = true :=
      fun p hp => hAll p (by simp [certs, hp])
    let z := zeroPascalTrie 13 7 6
    obtain ⟨hWFZ, hZeroZ⟩ := zeroPascalTrie_wf_and_zero 13 7 6 (by omega)
    obtain ⟨hWF1, hEv1⟩ := addChunkPascalTrie_spec q1 z hWFZ hAll1
    obtain ⟨hWF2, hEv2⟩ := addChunkPascalTrie_spec q2 z hWFZ hAll2
    obtain ⟨hWF3, hEv3⟩ := addChunkPascalTrie_spec q3 z hWFZ hAll3
    obtain ⟨hWF4, hEv4⟩ := addChunkPascalTrie_spec q4 z hWFZ hAll4
    obtain ⟨hWF12, hEv12⟩ := mergePascalTrie_spec _ _ 7 6 hWF1 hWF2
    obtain ⟨hWF34, hEv34⟩ := mergePascalTrie_spec _ _ 7 6 hWF3 hWF4
    obtain ⟨_, hEv1234⟩ := mergePascalTrie_spec _ _ 7 6 hWF12 hWF34
    have hn5 : 5 ≤ n := by omega
    have hn6 : 6 ≤ n := by omega
    let U := antitoneProfiles (n - 3) (n - 2)
    let prof := projectiveProfile cfg hn5 hAvoid
    have hProfMem := (projectiveProfile_mem_and_step cfg hn5 hAvoid).1
    have hProfInj := projectiveProfile_injective cfg hn5 hAvoid
    let occ : Finset (Fin (n - 2) → Fin (n - 3 + 1)) := Finset.univ.image prof
    have hOccCard : occ.card = N := by
      rw [Finset.card_image_of_injective _ hProfInj, Finset.card_univ, Fintype.card_fin]
    have hOccSub : occ ⊆ U := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨v, _, rfl⟩; exact hProfMem v
    let Miss := U \ occ
    have hEach : ∀ (rows : List RowTriple) (h1 : rows.length = 7)
        (h2 : validProjBlockRows 6 rows = true),
        7 ≤ (Miss ∩ projBlockImage (projThresholdMapOfRows hn rows h1 h2)).card := by
      intro rows h1 h2
      have hM : n - 2 ≤ (Miss ∩ projBlockImage (projThresholdMapOfRows hn rows h1 h2)).card :=
        missing_in_projBlock_ge hn6 hAvoid (projThresholdMapOfRows hn rows h1 h2)
      omega
    have hDC := proj_double_count_missing hn Miss certs hAll hEach
    rw [← hSumEq] at hDC
    have hPtwise : ∀ w ∈ Miss, projCertCoverSum hn w certs hAll ≤ maxCov := by
      intro w hw
      have hwU : w ∈ U := (Finset.mem_sdiff.mp hw).1
      let vs := projProfileVals hn w
      have hVsLen : vs.length = 7 := by simp [vs, projProfileVals]
      have hCond := projProfileVals_valid_of_mem_antitone hn hwU
      have hM1 := hEv1 vs hVsLen hCond
      have hM2 := hEv2 vs hVsLen hCond
      have hM3 := hEv3 vs hVsLen hCond
      have hM4 := hEv4 vs hVsLen hCond
      rw [hZeroZ vs, zero_add] at hM1 hM2 hM3 hM4
      have hTopLe := allPascalTrieLe_sound maxCov _ vs hChk
      rw [hEv1234 vs hVsLen, hEv12 vs hVsLen, hEv34 vs hVsLen] at hTopLe
      have hApp : projSumMatchingWeights vs (initActiveBlocks certs) =
          projSumMatchingWeights vs (initActiveBlocks q1) +
          projSumMatchingWeights vs (initActiveBlocks q2) +
          projSumMatchingWeights vs (initActiveBlocks q3) +
          projSumMatchingWeights vs (initActiveBlocks q4) := by
        dsimp only [certs]
        simp only [projSumMatchingWeights_append, Nat.add_assoc]
      have hCLe := projCertCoverSum_le_sumMatching hn w certs hAll
      change projCertCoverSum hn w certs hAll ≤
        projSumMatchingWeights vs (initActiveBlocks certs) at hCLe
      omega
    have hSumLe : ∑ w ∈ Miss, projCertCoverSum hn w certs hAll ≤ Miss.card * maxCov := by
      calc ∑ w ∈ Miss, projCertCoverSum hn w certs hAll
          ≤ ∑ _w ∈ Miss, maxCov := Finset.sum_le_sum hPtwise
        _ = Miss.card * maxCov := by simp
    have hMissGt : saving < Miss.card := by
      by_contra hLe
      have : Miss.card * maxCov ≤ saving * maxCov := Nat.mul_le_mul_right maxCov (by omega)
      omega
    have hSplit : U.card = occ.card + Miss.card := by
      have hInter : U ∩ occ = occ := Finset.inter_eq_right.mpr hOccSub
      have h1 := Finset.card_inter_add_card_sdiff U occ
      rw [hInter] at h1
      exact h1.symm
    have hUCard : U.card = 1716 := by
      have hC : U.card = ((n - 3) + (n - 2)).choose (n - 2) :=
        card_antitoneProfiles (n - 3) (n - 2)
      rw [hC, hn]
      decide
    omega

/-- **Direct Projective Bound for `n = 9` (`Q_9 ≤ 1382`)**:
Every abscissa-ordered planar configuration `cfg : OrderedPlanarConfig N` avoiding `8`-caps and
convex `9`-gons has size `N ≤ 1382`. -/
theorem projective_9_le_1382 {N : ℕ} {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsCapAndGon 9 8 cfg) :
    N ≤ 1382 :=
  verifyWeightedProjQuarters9_sound rfl verifyWeightedProjBlocks9_certProj9 hAvoid

/-- **Sharpened Convex 9-Gon Upper Bound (`ES(9) ≤ 1384`)**:
Every general-position set of `1384` points in `ℝ²` contains `9` points in convex position,
strictly improving `erdos_szekeres_9_le_1443` (`1443`) by `59` points and Nassajian Mojarrad &
Vlachos (*Discrete Comput. Geom.* 56 (2016), 165–180, Theorem 1.1; `1508`) by `124` points. -/
theorem erdos_szekeres_9_le_1384 : ErdosSzekeresForcing 9 1384 := by
  have hQ : ∀ cfg : OrderedPlanarConfig (1382 + 1), ¬ AvoidsCapAndGon 9 (9 - 1) cfg := by
    intro cfg hAv
    have := projective_9_le_1382 hAv
    omega
  exact projective_root_reduction (n := 9) (Q := 1382) (by decide) hQ

end TruthMines.Results.PlanarHappyEndingProblem
