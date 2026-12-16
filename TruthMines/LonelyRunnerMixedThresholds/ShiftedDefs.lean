import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Constructions
import TruthMines.LonelyRunnerMixedThresholds.Defs

set_option autoImplicit false

/-!
# Shifted Mixed Loneliness Parameter Spaces (`SMLPS_k`)

Core definitions and structural invariances for the Shifted Mixed Lonely Runner problem and the
`k`-dimensional shifted mixed loneliness parameter space (`SMLPS_k`), addressing Section 5,
Open Question 5 of Alathea Jensen, *Mixed thresholds in the Lonely Runner Conjecture*,
`arXiv:2605.27941v1` (May 2026), p. 21, and combining mixed thresholds with the shifted setting of
David Alcántara, Francisco Criado, and Francisco Santos, *Covering radii of 3-zonotopes and the
shifted Lonely Runner Conjecture*, `arXiv:2506.13379v1` (June 2025).
-/

namespace TruthMines.LonelyRunnerMixedThresholds

open Set TruthMines.LonelyRunnerSpectralGap

/-- **Shifted mixed loneliness on a fixed speed tuple `s`**: for every choice of initial runner
positions (phase shifts) `α : Fin k → ℝ`, there exists a time `t : ℝ` such that
`‖s_i t + α_i‖_ℤ ≥ d_i` for every `i`. -/
def HoldsShiftedMixedLRCOn {k : ℕ} (d : Fin k → ℝ) (s : Fin k → ℕ) : Prop :=
  ∀ α : Fin k → ℝ, ∃ t : ℝ, ∀ i : Fin k, d i ≤ distInt ((s i : ℝ) * t + α i)

/-- **Shifted Mixed Lonely Runner predicate (`SMLRC(d)`)**: `HoldsShiftedMixedLRCOn d s` holds for
every `k`-tuple of pairwise distinct positive integer speeds `s`. -/
def HoldsShiftedMixedLRC {k : ℕ} (d : Fin k → ℝ) : Prop :=
  ∀ s : Fin k → ℕ, IsDistinctPosSpeeds s → HoldsShiftedMixedLRCOn d s

/-- **`k`-dimensional shifted mixed loneliness parameter space (`SMLPS_k`)**:
`{d ∈ (0, 1 / 2]^k : SMLRC(d) holds}` (Jensen, `arXiv:2605.27941v1`, Section 5, Question 5). -/
def shiftedMixedLonelinessParamSpace (k : ℕ) : Set (Fin k → ℝ) :=
  {d | IsValidThresholdVec d ∧ HoldsShiftedMixedLRC d}

/-- **Coordinatewise upper boundary of `SMLPS_k`**: `d ∈ SMLPS_k` and increasing any single
coordinate `d i` by any `ε > 0` leaves `SMLPS_k`. -/
def IsShiftedCoordUpperBoundary {k : ℕ} (d : Fin k → ℝ) : Prop :=
  d ∈ shiftedMixedLonelinessParamSpace k ∧
    ∀ (i : Fin k) (ε : ℝ), 0 < ε →
      Function.update d i (d i + ε) ∉ shiftedMixedLonelinessParamSpace k

/-! ### Torus distance identities and interval-center characterization -/

lemma distInt_add_int (x : ℝ) (z : ℤ) : distInt (x + (z : ℝ)) = distInt x := by
  apply le_antisymm
  · rw [le_distInt_iff_forall_int]
    intro m
    have h := distInt_le_abs_sub_int (x + (z : ℝ)) (m + z)
    have hsub : x + (z : ℝ) - ((m + z : ℤ) : ℝ) = x - (m : ℝ) := by push_cast; ring
    rwa [hsub] at h
  · rw [le_distInt_iff_forall_int]
    intro m
    have h := distInt_le_abs_sub_int x (m - z)
    have hsub : x - ((m - z : ℤ) : ℝ) = x + (z : ℝ) - (m : ℝ) := by push_cast; ring
    rwa [hsub] at h

lemma distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  apply le_antisymm
  · rw [le_distInt_iff_forall_int]
    intro m
    have h := distInt_le_abs_sub_int (-x) (-m)
    have hsub : |-x - ((-m : ℤ) : ℝ)| = |x - (m : ℝ)| := by
      rw [← abs_neg]
      congr 1
      push_cast
      ring
    rwa [hsub] at h
  · rw [le_distInt_iff_forall_int]
    intro m
    have h := distInt_le_abs_sub_int x (-m)
    have hsub : |x - ((-m : ℤ) : ℝ)| = |-x - (m : ℝ)| := by
      rw [← abs_neg]
      congr 1
      push_cast
      ring
    rwa [hsub] at h

/-- Centered orthotope characterization of `d ≤ distInt x`: for `d ≤ 1 / 2`, `x` lies at distance
at least `d` from `ℤ` iff `(x - m) - 1 / 2 ∈ [-(1 - 2 d) / 2, (1 - 2 d) / 2]` for some `m ∈ ℤ`. -/
lemma le_distInt_iff_exists_int_abs_sub_half_le {x d : ℝ} (_hd : d ≤ 1 / 2) :
    d ≤ distInt x ↔ ∃ m : ℤ, |(x - (m : ℝ)) - 1 / 2| ≤ (1 - 2 * d) / 2 := by
  constructor
  · intro h
    refine ⟨⌊x⌋, abs_le.mpr ⟨?_, ?_⟩⟩
    · have hfx : x - (⌊x⌋ : ℝ) = Int.fract x := by linarith [Int.floor_add_fract x]
      have hlo : d ≤ Int.fract x := le_trans h (min_le_left _ _)
      linarith
    · have hfx : x - (⌊x⌋ : ℝ) = Int.fract x := by linarith [Int.floor_add_fract x]
      have hhi : d ≤ 1 - Int.fract x := le_trans h (min_le_right _ _)
      linarith
  · rintro ⟨m, hm⟩
    rcases abs_le.mp hm with ⟨hlo, hhi⟩
    exact distInt_ge_of_Icc m (by linarith) (by linarith)

/-! ### Structural inclusions, permutation symmetry, and common-factor invariance -/

lemma holdsShiftedMixedLRC_imp_holdsMixedLRC {k : ℕ} {d : Fin k → ℝ}
    (h : HoldsShiftedMixedLRC d) : HoldsMixedLRC d := by
  intro s hs
  rcases h s hs (fun _ => 0) with ⟨t, ht⟩
  exact ⟨t, fun i => by simpa using ht i⟩

theorem smlps_subset_mlps (k : ℕ) :
    shiftedMixedLonelinessParamSpace k ⊆ mixedLonelinessParamSpace k :=
  fun _ hd => ⟨hd.1, holdsShiftedMixedLRC_imp_holdsMixedLRC hd.2⟩

lemma holdsShiftedMixedLRCOn_mono {k : ℕ} {d₁ d₂ : Fin k → ℝ} {s : Fin k → ℕ}
    (hle : ∀ i, d₁ i ≤ d₂ i) (h : HoldsShiftedMixedLRCOn d₂ s) :
    HoldsShiftedMixedLRCOn d₁ s := by
  intro α
  rcases h α with ⟨t, ht⟩
  exact ⟨t, fun i => le_trans (hle i) (ht i)⟩

lemma holdsShiftedMixedLRCOn_perm {k : ℕ} {d : Fin k → ℝ} {s : Fin k → ℕ}
    (σ : Equiv.Perm (Fin k)) :
    HoldsShiftedMixedLRCOn (d ∘ σ) (s ∘ σ) ↔ HoldsShiftedMixedLRCOn d s := by
  constructor
  · intro h α
    rcases h (α ∘ σ) with ⟨t, ht⟩
    refine ⟨t, fun i => ?_⟩
    simpa [Function.comp_apply] using ht (σ.symm i)
  · intro h α
    rcases h (α ∘ σ.symm) with ⟨t, ht⟩
    refine ⟨t, fun i => ?_⟩
    simpa [Function.comp_apply] using ht (σ i)

lemma smlps_perm {k : ℕ} {d : Fin k → ℝ} (σ : Equiv.Perm (Fin k))
    (hd : d ∈ shiftedMixedLonelinessParamSpace k) :
    (d ∘ σ) ∈ shiftedMixedLonelinessParamSpace k := by
  refine ⟨fun i => hd.1 (σ i), fun s hs => ?_⟩
  rw [show d ∘ σ = d ∘ σ from rfl]
  have hs' : IsDistinctPosSpeeds (s ∘ σ.symm) :=
    ⟨fun i => hs.1 (σ.symm i), hs.2.comp σ.symm.injective⟩
  have h1 := hd.2 (s ∘ σ.symm) hs'
  have h2 := (holdsShiftedMixedLRCOn_perm (d := d) (s := s ∘ σ.symm) σ).mpr h1
  have hcomp : (s ∘ σ.symm) ∘ σ = s := by ext i; simp
  rwa [hcomp] at h2

lemma isShiftedCoordUpperBoundary_perm {k : ℕ} {d : Fin k → ℝ} (σ : Equiv.Perm (Fin k))
    (hub : IsShiftedCoordUpperBoundary d) :
    IsShiftedCoordUpperBoundary (d ∘ σ) := by
  refine ⟨smlps_perm σ hub.1, fun i ε hε hmem => ?_⟩
  have hback := smlps_perm σ.symm hmem
  have heq : Function.update (d ∘ σ) i ((d ∘ σ) i + ε) ∘ σ.symm =
      Function.update d (σ i) (d (σ i) + ε) := by
    ext j
    by_cases hj : j = σ i
    · subst hj; simp
    · have hne : σ.symm j ≠ i := fun h => hj (by rw [← h]; simp)
      simp [hj, hne]
  rw [heq] at hback
  exact hub.2 (σ i) ε hε hback

/-- Scaling all speeds by a positive integer common factor `g > 0` leaves shifted mixed loneliness
unchanged (Alcántara–Criado–Santos, `arXiv:2506.13379v1`, Section 1, p. 2). -/
theorem holdsShiftedMixedLRCOn_mul_left_iff {k : ℕ} {d : Fin k → ℝ} {s : Fin k → ℕ}
    {g : ℕ} (hg : 0 < g) :
    HoldsShiftedMixedLRCOn d (fun i => g * s i) ↔ HoldsShiftedMixedLRCOn d s := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  constructor
  · intro h α
    rcases h α with ⟨t, ht⟩
    refine ⟨(g : ℝ) * t, fun i => ?_⟩
    have hi := ht i
    have hrew : (((g * s i : ℕ) : ℝ) * t + α i) = (s i : ℝ) * ((g : ℝ) * t) + α i := by
      push_cast; ring
    rwa [hrew] at hi
  · intro h α
    rcases h α with ⟨t, ht⟩
    refine ⟨t / (g : ℝ), fun i => ?_⟩
    have hi := ht i
    have hrew : (((g * s i : ℕ) : ℝ) * (t / (g : ℝ)) + α i) = (s i : ℝ) * t + α i := by
      push_cast
      field_simp [hg_pos.ne']
    rw [hrew]
    exact hi

lemma mem_frontier_of_isShiftedCoordUpperBoundary {k : ℕ} (hk : 0 < k) {d : Fin k → ℝ}
    (hub : IsShiftedCoordUpperBoundary d) :
    d ∈ frontier (shiftedMixedLonelinessParamSpace k) := by
  rw [frontier, Set.mem_sdiff]
  refine ⟨subset_closure hub.1, ?_⟩
  intro hint
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  rcases hint with ⟨r, hr, hball⟩
  let i0 : Fin k := ⟨0, hk⟩
  let d' : Fin k → ℝ := Function.update d i0 (d i0 + r / 2)
  have hdist : dist d' d < r := by
    rw [dist_pi_lt_iff hr]
    intro j
    by_cases hj : j = i0
    · subst hj
      simp only [d', Function.update_self, Real.dist_eq, add_sub_cancel_left]
      rw [abs_of_pos (by linarith)]
      linarith
    · simp only [d', Function.update_of_ne hj, dist_self]
      exact hr
  exact hub.2 i0 (r / 2) (by linarith) (hball hdist)

end TruthMines.LonelyRunnerMixedThresholds
