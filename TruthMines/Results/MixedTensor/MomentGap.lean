module

public import TruthMines.Results.MixedTensor.ExactRecovery
import Mathlib.Tactic

/-! # A uniform gap for a bounded number of homogeneous atoms

The compactness used here is in a product of compact real intervals of fixed
finite dimension. No moment convergence or tightness of fourth moments is
assumed. A positive fourth-power contribution at infinity is discarded by
`CompactTrace.impossible`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.MixedTensor.CompactTrace

open TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.GL2Trace Finset Set Filter Topology

private theorem fourth_identity (k : MixedKind) (i : Fin k.arity) (p : Point k.arity) :
    (p.2.1 i)^4 = 13 * moment k .mass p + 21 * moment k (.adj i) p +
      13 * moment k (.fourth i) p + 6 * moment k (.adjFourth i i) p +
      moment k (.fourthFourth i i) p := by
  simp only [moment, values, a, b]
  ring

private theorem bounded_xy {k : MixedKind} {e : Flags k.arity} {A : Type} [Fintype A]
    (P : A → Point k.arity) (hP : ∀ j, Admissible k e (P j))
    (hm : ∀ c, active e c → (∑ j, moment k c (P j)) ≤ ceiling c + 1) (j : A) :
    (P j).1 ∈ Set.Icc 0 2 ∧ ∀ i, (P j).2.1 i ∈ Set.Icc 0 4 := by
  have sum_mass := hm .mass trivial
  simp only [moment, values, ceiling] at sum_mass
  have hs := single_le_sum (f := fun j => (P j).1 ^ 8)
    (fun m _ => by positivity) (mem_univ j)
  refine ⟨⟨(hP j).hs, ?_⟩, fun i => ⟨(hP j).hy i, ?_⟩⟩
  · by_contra! hc
    have hl : (2:ℝ)^8 < (P j).1^8 := pow_lt_pow_left₀ hc (by norm_num) (by decide)
    linarith
  · have hid : (∑ j, (P j).2.1 i ^ 4) = 13 * (∑ j, moment k .mass (P j)) +
        21 * (∑ j, moment k (.adj i) (P j)) + 13 * (∑ j, moment k (.fourth i) (P j)) +
        6 * (∑ j, moment k (.adjFourth i i) (P j)) +
        ∑ j, moment k (.fourthFourth i i) (P j) := by
      simp only [fourth_identity k i, sum_add_distrib, mul_sum]
    have hu₀ := hm .mass trivial
    have hu₁ := hm (.adj i) trivial
    have hu₂ := hm (.fourth i) trivial
    have hu₃ := hm (.adjFourth i i) trivial
    have hu₄ := hm (.fourthFourth i i) (Or.inl rfl)
    simp [ceiling] at hu₀ hu₁ hu₂ hu₃ hu₄
    have hle := single_le_sum (f := fun j => ((P j).2.1 i)^4)
      (fun m _ => by positivity) (mem_univ j)
    by_contra! hc
    have hh : (4:ℝ)^4 < ((P j).2.1 i)^4 :=
      pow_lt_pow_left₀ hc (by norm_num) (by decide)
    linarith

private theorem exists_bound (k : MixedKind) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ p : Point k.arity, p.1 ∈ Set.Icc 0 2 → (∀ i, p.2.1 i ∈ Set.Icc 0 4) →
    p.2.2^2 ≤ squareBound k p.1 p.2.1 → |p.2.2| ≤ C := by
  let T : Set (ℝ × (Fin k.arity → ℝ)) :=
    Set.Icc 0 2 ×ˢ (Set.Icc (fun _ => 0) (fun _ => 4))
  have hT : IsCompact T := isCompact_Icc.prod isCompact_Icc
  have hcont : Continuous (fun z : ℝ × (Fin k.arity → ℝ) => squareBound k z.1 z.2) := by
    exact (continuous_squareBound k).comp
      (show Continuous (fun z : ℝ × (Fin k.arity → ℝ) => (z.1, z.2, (0:ℝ))) by fun_prop)
  obtain ⟨B,hB⟩ := hT.bddAbove_image hcont.continuousOn
  refine ⟨|B| + 1, by positivity, fun p hs hy ht => ?_⟩
  have hmem : (p.1,p.2.1) ∈ T :=
    ⟨hs, ⟨fun i => (hy i).1, fun i => (hy i).2⟩⟩
  have h := hB (mem_image_of_mem _ hmem)
  change squareBound k p.1 p.2.1 ≤ B at h
  nlinarith [sq_abs p.2.2, sq_nonneg (|p.2.2| - 1), le_abs_self B]

/-- Fixed-support uniform separation. On a list of D admissible atoms the
target cannot approach −1 simultaneously with the upper companion bounds.
The fixed discrete coincidence data is independent of the limiting operation. -/
theorem uniform_fixed (k : MixedKind) (hk : k ≠ .twoQuarticCoincident)
    (e : Flags k.arity) (D : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ¬ ∃ P : Fin D → Point k.arity,
      (∀ j, Admissible k e (P j)) ∧
      ∀ c, active e c → (∑ j, moment k c (P j)) ≤ ceiling c + δ := by
  classical
  by_contra! h
  let ε (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)
  have hpos n : 0 < ε n := by dsimp [ε]; positivity
  have hsmall n : ε n ≤ 1 := by
    dsimp [ε]; apply (div_le_iff₀ (by positivity)).mpr; simp
  choose P hP hm using fun n => h (ε n) (hpos n)
  obtain ⟨C,hC,hv⟩ := exists_bound k
  let bot : Point k.arity := (0, fun _ => 0, -C)
  let top : Point k.arity := (2, fun _ => 4, C)
  have hbox (n : ℕ) : P n ∈ Set.Icc (fun _ => bot) (fun _ => top) := by
    have H j := bounded_xy (P n) (hP n)
      (fun c hc => (hm n c hc).trans (by linarith [hsmall n])) j
    have B j := abs_le.mp (hv (P n j) (H j).1 (H j).2 (hP n j).ht)
    exact ⟨fun j => ⟨(H j).1.1, fun i => (H j).2 i |>.1, (B j).1⟩,
      fun j => ⟨(H j).1.2, fun i => (H j).2 i |>.2, (B j).2⟩⟩
  obtain ⟨Q,_,f,hf,hQ⟩ := isCompact_Icc.tendsto_subseq hbox
  have hQ' j : Tendsto (fun n => P (f n) j) atTop (𝓝 (Q j)) :=
    (tendsto_pi_nhds.mp hQ) j
  apply impossible hk Q (fun j => (isClosed_admissible k e).mem_of_tendsto
    (hQ' j) (.of_forall (fun n => hP (f n) j)))
  intro c hc
  have hl := tendsto_finsetSum univ (fun j _ =>
    (continuous_moment k c).continuousAt.tendsto.comp (hQ' j))
  have he : Tendsto (ε ∘ f) atTop (𝓝 0) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hf.tendsto_atTop
  have hr : Tendsto (fun n => ceiling c + ε (f n)) atTop (𝓝 (ceiling c)) := by
    simpa only [add_zero, Function.comp_apply] using (tendsto_const_nhds (x := ceiling c)).add he
  exact le_of_tendsto_of_tendsto hl hr (.of_forall (fun n => hm (f n) c hc))

end TruthMines.Results.MixedTensor.CompactTrace
