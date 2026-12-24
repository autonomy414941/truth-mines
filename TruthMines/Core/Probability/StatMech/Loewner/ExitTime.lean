module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TruthMines.Core.Probability.StatMech.Loewner.AdditiveNoise

/-!
# Exit times

The first time when a path `Z` leaves a set `K`, or a given time `t` if this is earlier
(`exitTime`). If `K` is closed and `Z` is continuous, then the exit times on finer and finer grids
converge to it (`tendsto_exitIndex`).

Let `K` be a compact subset of an open set `Ω`, and let `b` be a vector field of class `C¹` on `Ω`.
Then the equation `Z_t = z + ∫₀ᵗ b (Z_s) ds + β_t` with `z ∈ K` has a solution in `K` up to a given
time or up to a time when the solution is on the boundary of `K`
(`exists_isNoiseSolution_exit`).
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Set Filter Topology MeasureTheory
open scoped NNReal

/-! ## Exit times on a grid -/

section ExitTime

variable {X : Type*} {K : Set X} {t : ℝ≥0} {Z : ℝ → X}

/-- The exit time from `K`, or `t` if this is earlier. -/
noncomputable def exitTime (K : Set X) (t : ℝ≥0) (Z : ℝ → X) : ℝ≥0 :=
  sInf ({s : ℝ≥0 | Z s ∉ K} ∪ {t})

open Classical in
/-- The first time `k ≤ n` when a sequence is not in `K`, or `n` if there is no such time. -/
noncomputable def exitIndex (K : Set X) (Y : ℕ → X) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if ∀ i ≤ n, Y i ∈ K then n + 1 else exitIndex K Y n

theorem exitIndex_spec (K : Set X) (Y : ℕ → X) (n : ℕ) :
    exitIndex K Y n ≤ n ∧ (∀ i < exitIndex K Y n, Y i ∈ K) ∧
      (exitIndex K Y n < n → Y (exitIndex K Y n) ∉ K) := by
  induction n with
  | zero => simp [exitIndex]
  | succ n ih =>
    rw [exitIndex]
    split_ifs with h
    · exact ⟨le_rfl, fun i hi ↦ h i (Nat.lt_succ_iff.1 hi), fun hi ↦ absurd hi (lt_irrefl _)⟩
    · refine ⟨ih.1.trans n.le_succ, ih.2.1, fun _ hmem ↦ h fun i hi ↦ ?_⟩
      rcases ih.1.lt_or_eq with h1 | h1
      · exact absurd hmem (ih.2.2 h1)
      · rcases hi.lt_or_eq with h2 | h2
        · exact ih.2.1 i (h2.trans_eq h1.symm)
        · rwa [h2, ← h1]

theorem exitIndex_of_forall {Y : ℕ → X} {n : ℕ} (h : ∀ i < n, Y i ∈ K) : exitIndex K Y n = n := by
  cases n with
  | zero => rfl
  | succ n => rw [exitIndex, ite_eq_left fun i hi ↦ h i (Nat.lt_succ_iff.2 hi)]

theorem exitTime_le (K : Set X) (t : ℝ≥0) (Z : ℝ → X) : exitTime K t Z ≤ t :=
  csInf_le (OrderBot.bddBelow _) (Or.inr rfl)

theorem exitTime_le_of_notMem {s : ℝ≥0} (h : Z s ∉ K) : exitTime K t Z ≤ s :=
  csInf_le (OrderBot.bddBelow _) (Or.inl h)

variable [TopologicalSpace X]

theorem mem_of_le_exitTime (hK : IsClosed K) (hZ : ContinuousOn Z (Ici 0)) (h0 : Z 0 ∈ K)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ exitTime K t Z) : Z s ∈ K := by
  rcases hs0.eq_or_lt with rfl | hpos
  · exact h0
  have h1 : ContinuousWithinAt Z (Ico 0 s) s := (hZ s hs0).mono Ico_subset_Ici_self
  have h2 : s ∈ closure (Ico 0 s) := by
    rw [closure_Ico hpos.ne]
    exact ⟨hs0, le_rfl⟩
  refine hK.closure_subset_iff.2 ?_ (h1.mem_closure_image h2)
  rintro _ ⟨r, hr, rfl⟩
  lift r to ℝ≥0 using hr.1
  by_contra hr'
  exact absurd (NNReal.coe_le_coe.2 (exitTime_le_of_notMem (t := t) hr'))
    (not_le.2 (hr.2.trans_le hs))

theorem exitTime_eq_or_mem_frontier (hK : IsClosed K) (hZ : ContinuousOn Z (Ici 0))
    (h0 : Z 0 ∈ K) : exitTime K t Z = t ∨ Z (exitTime K t Z) ∈ frontier K := by
  refine or_iff_not_imp_left.2 fun h ↦ ?_
  have hZ' : Continuous fun s : ℝ≥0 ↦ Z s := hZ.comp_continuous (by fun_prop) fun s ↦ s.2
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure (mem_of_le_exitTime hK hZ h0 (NNReal.coe_nonneg _) le_rfl), ?_⟩
  have h1 : exitTime K t Z ∈ closure ({s : ℝ≥0 | Z s ∉ K} ∪ {t}) :=
    csInf_mem_closure ⟨t, Or.inr rfl⟩ (OrderBot.bddBelow _)
  rw [closure_union, closure_singleton] at h1
  rcases h1 with h1 | h1
  · exact map_mem_closure (f := fun s : ℝ≥0 ↦ Z s) hZ' h1 fun s hs ↦ hs
  · exact absurd h1 h

/-- On finer and finer grids, the exit times converge to the exit time. -/
theorem tendsto_exitIndex (hK : IsClosed K) (hZ : ContinuousOn Z (Ici 0)) :
    Tendsto (fun N : ℕ ↦ t / (N + 1 : ℕ) *
      (exitIndex K (fun i ↦ Z ((t / (N + 1 : ℕ) * i : ℝ≥0) : ℝ)) (N + 1) : ℝ≥0)) atTop
        (𝓝 (exitTime K t Z)) := by
  have hZ' : Continuous fun s : ℝ≥0 ↦ Z s := hZ.comp_continuous (by fun_prop) fun s ↦ s.2
  have hle (N : ℕ) (k : ℕ) (hk : k ≤ N + 1) : t / (N + 1 : ℕ) * (k : ℝ≥0) ≤ t := by
    calc t / (N + 1 : ℕ) * (k : ℝ≥0) ≤ t / (N + 1 : ℕ) * (N + 1 : ℕ) := by gcongr
      _ = t := div_mul_cancel₀ _ (by positivity)
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun N ↦ ha.trans_le ?_, fun a ha ↦ ?_⟩
  · -- the exit time on the grid is not earlier
    set Y : ℕ → X := fun i ↦ Z ((t / (N + 1 : ℕ) * i : ℝ≥0) : ℝ) with hY
    obtain ⟨h1, -, h3⟩ := exitIndex_spec K Y (N + 1)
    rcases h1.lt_or_eq with h | h
    · exact exitTime_le_of_notMem (h3 h)
    · rw [h]
      refine (exitTime_le K t Z).trans_eq ?_
      exact (div_mul_cancel₀ _ (by positivity)).symm
  · obtain ⟨s, hs, hsa⟩ := (csInf_lt_iff (OrderBot.bddBelow _) ⟨t, Or.inr rfl⟩).1 ha
    rcases le_or_gt t s with hts | hts
    · exact Eventually.of_forall fun N ↦
        ((hle N _ (exitIndex_spec K _ (N + 1)).1).trans hts).trans_lt hsa
    replace hs : Z s ∉ K := hs.resolve_right hts.ne
    have h1 : ∀ᶠ r : ℝ≥0 in 𝓝 s, Z r ∉ K ∧ r < a :=
      (hZ'.continuousAt.eventually_mem (hK.isOpen_compl.mem_nhds hs)).and (eventually_lt_nhds hsa)
    -- the grid points `h ⌈s / h⌉` converge to `s`
    have h2 : Tendsto (fun N : ℕ ↦ t / (N + 1 : ℕ)) atTop (𝓝 0) := by
      have h : Tendsto (fun N : ℕ ↦ t / (N : ℝ≥0)) atTop (𝓝 0) := by
        rw [← NNReal.tendsto_coe]
        simpa using tendsto_const_div_atTop_nhds_zero_nat (t : ℝ)
      exact h.comp (tendsto_add_atTop_nat 1)
    have hpos (N : ℕ) : 0 < t / (N + 1 : ℕ) := div_pos (zero_le.trans_lt hts) (by positivity)
    have h3 : Tendsto (fun N : ℕ ↦ t / (N + 1 : ℕ) * (⌈s / (t / (N + 1 : ℕ))⌉₊ : ℝ≥0)) atTop
        (𝓝 s) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add h2 : Tendsto (fun N : ℕ ↦ s + t / (N + 1 : ℕ))
          atTop (𝓝 s)) (fun N ↦ ?_) fun N ↦ ?_
      · rw [← div_le_iff₀' (hpos N)]
        exact Nat.le_ceil _
      · calc t / (N + 1 : ℕ) * (⌈s / (t / (N + 1 : ℕ))⌉₊ : ℝ≥0) ≤
            t / (N + 1 : ℕ) * (s / (t / (N + 1 : ℕ)) + 1) := by
              gcongr
              exact (Nat.ceil_lt_add_one zero_le).le
          _ = s + t / (N + 1 : ℕ) := by
              rw [mul_add, mul_one, mul_div_cancel₀ _ (hpos N).ne']
    filter_upwards [h3.eventually h1] with N hN
    refine lt_of_le_of_lt ?_ hN.2
    gcongr
    by_contra! hlt
    exact hN.1 ((exitIndex_spec K _ (N + 1)).2.1 _ hlt)

end ExitTime

/-! ## Solutions up to the exit from a compact set -/

section Solution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {b b₁ : E → E} {β : ℝ → E} {z : E}
  {K Ω : Set E} {M : ℝ} {Λ : ℝ≥0}

/-- A function of class `Cⁿ` on an open set `Ω` agrees near a compact subset of `Ω` with a function
of class `Cⁿ` with compact support. -/
theorem exists_contDiff_eventuallyEq [FiniteDimensional ℝ E] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {n : ℕ}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) {f : E → G} (hf : ContDiffOn ℝ n f Ω) :
    ∃ g : E → G, ContDiff ℝ n g ∧ HasCompactSupport g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨L₁, hL₁, hKL₁, hL₁Ω⟩ := exists_compact_between hK hΩ hKΩ
  obtain ⟨L₂, hL₂, hL₁L₂, hL₂Ω⟩ := exists_compact_between hL₁ hΩ hL₁Ω
  obtain ⟨χ, hχ, -, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := n)
    (isOpen_interior (s := L₂)) hL₁.isClosed hL₁L₂
  refine ⟨fun x ↦ χ x • f x, contDiff_iff_contDiffAt.2 fun x ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · by_cases hx : x ∈ Ω
    · exact hχ.contDiffAt.smul (hf.contDiffAt (hΩ.mem_nhds hx))
    · refine (contDiffAt_const (c := (0 : G))).congr_of_eventuallyEq ?_
      filter_upwards [hL₂.isClosed.isOpen_compl.mem_nhds fun h ↦ hx (hL₂Ω h)] with y hy
      have : χ y = 0 := by
        rw [← Function.notMem_support, hsupp]
        exact fun h ↦ hy (interior_subset h)
      rw [this, zero_smul]
  · refine HasCompactSupport.intro hL₂ fun x hx ↦ ?_
    have : χ x = 0 := by
      rw [← Function.notMem_support, hsupp]
      exact fun h ↦ hx (interior_subset h)
    rw [this, zero_smul]
  · filter_upwards [isOpen_interior.mem_nhds (hKL₁ hx)] with y hy
    rw [(hone y).1 (interior_subset hy), one_smul]

/-- Let the bounded Lipschitz vector field `b₁` agree with `b` on `K`. Up to the exit time from `K`,
the solution for `b₁` is a solution for `b`. -/
theorem isNoiseSolution_exitTime [CompleteSpace E] (hK : IsClosed K) (hb : LipschitzWith Λ b₁)
    (hM : ∀ x, ‖b₁ x‖ ≤ M) (hbK : EqOn b₁ b K) (hβ : Continuous β) (hβ0 : β 0 = 0) (hz : z ∈ K)
    (t : ℝ≥0) :
    ContinuousOn (noiseFlow b₁ β z) (Ici 0) ∧
      IsNoiseSolution b β (exitTime K t (noiseFlow b₁ β z)) z (noiseFlow b₁ β z) ∧
      (∀ s ∈ Icc (0 : ℝ) (exitTime K t (noiseFlow b₁ β z)), noiseFlow b₁ β z s ∈ K) ∧
      (exitTime K t (noiseFlow b₁ β z) = t ∨
        noiseFlow b₁ β z (exitTime K t (noiseFlow b₁ β z)) ∈ frontier K) := by
  set Z := noiseFlow b₁ β z
  have hZ (T : ℝ) : IsNoiseSolution b₁ β T z Z := isNoiseSolution_noiseFlow hb hM hβ T z
  have hZc : ContinuousOn Z (Ici 0) := fun s hs ↦
    ((hZ (s + 1)).continuousOn s ⟨hs, by linarith⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith : s < s + 1)))
        fun r hr ↦ hr)
  have hZ0 : Z 0 ∈ K := by
    rwa [(hZ 0).eq_add 0 ⟨le_rfl, le_rfl⟩, hβ0, intervalIntegral.integral_same, add_zero, add_zero]
  have hmem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (exitTime K t Z)) : Z s ∈ K :=
    mem_of_le_exitTime hK hZc hZ0 hs.1 hs.2
  refine ⟨hZc, ⟨(hZ _).continuousOn, fun s hs ↦ ?_⟩, hmem,
    exitTime_eq_or_mem_frontier hK hZc hZ0⟩
  rw [(hZ _).eq_add s hs]
  congr 2
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le hs.1] at hr
  exact hbK (hmem r ⟨hr.1, hr.2.trans hs.2⟩)

/-- Let `K` be a compact subset of the open set `Ω`, let `b` be of class `C¹` on `Ω`, and let
`z ∈ K`. There is a solution in `K` up to time `t`, or up to a time when it is on the boundary of
`K`. -/
theorem exists_isNoiseSolution_exit [FiniteDimensional ℝ E] (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hb : ContDiffOn ℝ 1 b Ω) (hβ : Continuous β) (hβ0 : β 0 = 0) (hz : z ∈ K)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ s ∈ Icc 0 t, ∃ Z, IsNoiseSolution b β s z Z ∧ (∀ r ∈ Icc 0 s, Z r ∈ K) ∧
      (s = t ∨ Z s ∈ frontier K) := by
  have := FiniteDimensional.complete ℝ E
  obtain ⟨b₁, hb₁, hb₁c, hb₁K⟩ :=
    exists_contDiff_eventuallyEq (n := 1) hΩ hK hKΩ (by simpa using hb)
  obtain ⟨Λ, hΛ⟩ := hb₁.lipschitzWith_of_hasCompactSupport hb₁c (by simp)
  obtain ⟨M, hM⟩ := hb₁c.exists_bound_of_continuous hb₁.continuous
  lift t to ℝ≥0 using ht
  obtain ⟨-, h1, h2, h3⟩ := isNoiseSolution_exitTime hK.isClosed hΛ hM
    (fun x hx ↦ (hb₁K x hx).eq_of_nhds) hβ hβ0 hz t
  exact ⟨_, ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (exitTime_le K t _)⟩, _, h1, h2,
    h3.imp_left fun h ↦ by rw [h]⟩

end Solution

end TruthMines.Core.Probability.StatMech
