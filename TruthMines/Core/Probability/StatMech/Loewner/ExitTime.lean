module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Probability.Process.HittingTime
public import TruthMines.Core.Probability.StatMech.Loewner.AdditiveNoise

/-!
# Exit times

The first time when a path leaves a set `K`, or a given time `t` if this is earlier, is
`MeasureTheory.hittingBtwn` for `Kᶜ`. If `K` is closed and the path is continuous, then the exit
times on finer and finer grids converge to it (`tendsto_hittingBtwn_grid`).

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

variable {Ω X : Type*} [TopologicalSpace X] {K : Set X} {t : ℝ≥0} {u : ℝ≥0 → Ω → X} {ω : Ω}

theorem mem_of_le_hittingBtwn (hK : IsClosed K) (hu : Continuous fun s ↦ u s ω)
    (h0 : u 0 ω ∈ K) {s : ℝ≥0} (hs : s ≤ hittingBtwn u Kᶜ 0 t ω) : u s ω ∈ K := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with rfl | hpos
  · exact h0
  have hmem : s ∈ closure (Ico (0 : ℝ≥0) s) := by
    rw [closure_Ico hpos.ne]
    exact ⟨zero_le, le_rfl⟩
  refine hK.closure_subset_iff.2 ?_ (hu.continuousAt.continuousWithinAt.mem_closure_image hmem)
  rintro _ ⟨r, hr, rfl⟩
  by_contra hr'
  exact notMem_of_lt_hittingBtwn (hr.2.trans_le hs) hr.1 hr'

theorem hittingBtwn_eq_or_mem_frontier (hK : IsClosed K) (hu : Continuous fun s ↦ u s ω)
    (h0 : u 0 ω ∈ K) :
    hittingBtwn u Kᶜ 0 t ω = t ∨ u (hittingBtwn u Kᶜ 0 t ω) ω ∈ frontier K := by
  refine or_iff_not_imp_left.2 fun hne ↦ ?_
  have hex : ∃ j ∈ Icc 0 t, u j ω ∈ Kᶜ := by
    by_contra h
    exact hne (by rw [hittingBtwn, ite_eq_right h])
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure (mem_of_le_hittingBtwn hK hu h0 le_rfl), ?_⟩
  have h1 : hittingBtwn u Kᶜ 0 t ω ∈ closure (Icc 0 t ∩ {i : ℝ≥0 | u i ω ∈ Kᶜ}) := by
    rw [hittingBtwn, ite_eq_left hex]
    refine csInf_mem_closure ?_ (BddBelow.inter_of_left bddBelow_Icc)
    obtain ⟨j, hj1, hj2⟩ := hex
    exact ⟨j, hj1, hj2⟩
  exact map_mem_closure (f := fun s : ℝ≥0 ↦ u s ω) hu (closure_mono inter_subset_right h1)
    fun _ hs ↦ hs

/-- On finer and finer grids, the exit times converge to the exit time. -/
theorem tendsto_hittingBtwn_grid (hK : IsClosed K) (hu : Continuous fun s ↦ u s ω) (t : ℝ≥0) :
    Tendsto (fun N : ℕ ↦ t / (N + 1 : ℕ) *
      ((hittingBtwn (fun (i : ℕ) ω ↦ u (t / (N + 1 : ℕ) * (i : ℝ≥0)) ω) Kᶜ 0 (N + 1) ω : ℕ) : ℝ≥0))
        atTop (𝓝 (hittingBtwn u Kᶜ 0 t ω)) := by
  have hle (N k : ℕ) (hk : k ≤ N + 1) : t / (N + 1 : ℕ) * (k : ℝ≥0) ≤ t := by
    calc t / (N + 1 : ℕ) * (k : ℝ≥0) ≤ t / (N + 1 : ℕ) * (N + 1 : ℕ) := by gcongr
      _ = t := div_mul_cancel₀ _ (by positivity)
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun N ↦ ha.trans_le ?_, fun a ha ↦ ?_⟩
  · -- the exit time on the grid is not earlier
    set Y : ℕ → Ω → X := fun i ω ↦ u (t / (N + 1 : ℕ) * (i : ℝ≥0)) ω
    have hkl : hittingBtwn Y Kᶜ 0 (N + 1) ω ≤ N + 1 := hittingBtwn_le ω
    rcases hkl.lt_or_eq with h | h
    · exact hittingBtwn_le_of_mem zero_le (hle N _ h.le)
        (hittingBtwn_mem_set_of_hittingBtwn_lt h)
    · rw [h]
      exact (hittingBtwn_le ω).trans_eq (div_mul_cancel₀ _ (by positivity)).symm
  · rcases lt_or_ge t a with hta | hat
    · exact Eventually.of_forall fun N ↦ (hle N _ (hittingBtwn_le ω)).trans_lt hta
    obtain ⟨s, hs, hsmem⟩ := (hittingBtwn_lt_iff a hat).1 ha
    have h1 : ∀ᶠ r : ℝ≥0 in 𝓝 s, u r ω ∈ Kᶜ ∧ r < a :=
      (hu.continuousAt.eventually_mem (hK.isOpen_compl.mem_nhds hsmem)).and (eventually_lt_nhds hs.2)
    -- the grid points `h ⌈s / h⌉` converge to `s`
    have h2 : Tendsto (fun N : ℕ ↦ t / (N + 1 : ℕ)) atTop (𝓝 0) := by
      have h : Tendsto (fun N : ℕ ↦ t / (N : ℝ≥0)) atTop (𝓝 0) := by
        rw [← NNReal.tendsto_coe]
        simpa using tendsto_const_div_atTop_nhds_zero_nat (t : ℝ)
      exact h.comp (tendsto_add_atTop_nat 1)
    have hpos (N : ℕ) : 0 < t / (N + 1 : ℕ) :=
      div_pos (zero_le.trans_lt (hs.2.trans_le hat)) (by positivity)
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
    set m : ℕ := ⌈s / (t / (N + 1 : ℕ))⌉₊
    have hmle : m ≤ N + 1 := by
      have hlt : t / (N + 1 : ℕ) * (m : ℝ≥0) < t / (N + 1 : ℕ) * (N + 1 : ℕ) :=
        (hN.2.trans_le hat).trans_eq (div_mul_cancel₀ _ (by positivity)).symm
      exact_mod_cast (mul_lt_mul_iff_right₀ (hpos N)).1 hlt |>.le
    refine lt_of_le_of_lt ?_ hN.2
    gcongr
    exact hittingBtwn_le_of_mem (Nat.zero_le _) hmle hN.1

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
theorem isNoiseSolution_hittingBtwn [CompleteSpace E] (hK : IsClosed K) (hb : LipschitzWith Λ b₁)
    (hM : ∀ x, ‖b₁ x‖ ≤ M) (hbK : EqOn b₁ b K) (hβ : Continuous β) (hβ0 : β 0 = 0) (hz : z ∈ K)
    (t : ℝ≥0) :
    let σ := hittingBtwn (fun (s : ℝ≥0) (_ : Unit) ↦ noiseFlow b₁ β z s) Kᶜ 0 t ()
    ContinuousOn (noiseFlow b₁ β z) (Ici 0) ∧
      IsNoiseSolution b β σ z (noiseFlow b₁ β z) ∧
      (∀ s ∈ Icc (0 : ℝ) σ, noiseFlow b₁ β z s ∈ K) ∧
      (σ = t ∨ noiseFlow b₁ β z σ ∈ frontier K) := by
  set Z := noiseFlow b₁ β z
  set σ := hittingBtwn (fun (s : ℝ≥0) (_ : Unit) ↦ Z s) Kᶜ 0 t ()
  have hZ (T : ℝ) : IsNoiseSolution b₁ β T z Z := isNoiseSolution_noiseFlow hb hM hβ T z
  have hZc : ContinuousOn Z (Ici 0) := fun s hs ↦
    ((hZ (s + 1)).continuousOn s ⟨hs, by linarith⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith : s < s + 1)))
        fun r hr ↦ hr)
  have hZnn : Continuous fun s : ℝ≥0 ↦ Z s := hZc.comp_continuous (by fun_prop) fun s ↦ s.2
  have hZ0 : Z 0 ∈ K := by
    rwa [(hZ 0).eq_add 0 ⟨le_rfl, le_rfl⟩, hβ0, intervalIntegral.integral_same, add_zero, add_zero]
  have hmem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) σ) : Z s ∈ K := by
    lift s to ℝ≥0 using hs.1
    exact mem_of_le_hittingBtwn hK hZnn hZ0 (NNReal.coe_le_coe.1 hs.2)
  refine ⟨hZc, ⟨(hZ _).continuousOn, fun s hs ↦ ?_⟩, hmem,
    hittingBtwn_eq_or_mem_frontier hK hZnn hZ0⟩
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
  obtain ⟨-, h1, h2, h3⟩ := isNoiseSolution_hittingBtwn hK.isClosed hΛ hM
    (fun x hx ↦ (hb₁K x hx).eq_of_nhds) hβ hβ0 hz t
  exact ⟨_, ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (hittingBtwn_le ())⟩, _, h1, h2,
    h3.imp_left fun h ↦ by rw [h]⟩

end Solution

end TruthMines.Core.Probability.StatMech
