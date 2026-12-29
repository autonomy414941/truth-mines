module

public import TruthMines.Results.FiveBody.Joining
public import TruthMines.Results.FiveBody.LocalSolution

/-!
# Continuation through any bounded interval without close approaches
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {d V t T : ℝ} {z : FullPhase ι}

def Reaches (m : ι → ℝ) (z : FullPhase ι) (T : ℝ) :=
  ∃ q u : ℝ → Config ι, (q 0,u 0) = z ∧ Regular m q u (Icc 0 T)

def UniformGap (m : ι → ℝ) (z : FullPhase ι) (T d : ℝ) :=
  ∀ (t : ℝ) (q u : ℝ → Config ι), t ∈ Icc 0 T → (q 0,u 0) = z →
    Regular m q u (Icc 0 t) → Separated d (q t)

lemma UniformGap.speed (h : UniformGap m z T d) (hm : ∀ i, 0 < m i) (hd : 0 < d)
    {q u : ℝ → Config ι} (ht : t ∈ Icc 0 T) (hz : (q 0,u 0) = z)
    (hr : Regular m q u (Icc 0 t)) :
    ‖u t‖ ≤ ‖z.2‖ + T*((∑ i, m i)/d^2) := by
  have he : ‖u t-u 0‖ ≤ (t-0)*((∑ i, m i)/d^2) := by
    apply change_le_const ht.1
    intro s hs
    exact ⟨_,hr.velocity s hs,force_bound hm hd
      (h s q u (Icc_subset_Icc_right ht.2 hs) hz (hr.mono (Icc_subset_Icc_right hs.2)))⟩
  have hn : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ => (hm i).le
  have hu := mul_le_mul_of_nonneg_right ht.2 (by positivity : 0 ≤ (∑ i, m i)/d^2)
  rw [← hz]
  exact (norm_le_norm_sub_add (u t) (u 0)).trans (by dsimp; linarith)

lemma initial_gap {q : Config ι} (h : Function.Injective q) : ∃ d > 0, Separated d q := by
  have he : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → d ≤ ‖q j-q i‖ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h' => (h' hij).elim
    have hu := norm_pos_iff.mpr (sub_ne_zero.mpr (h.ne (Ne.symm hij)))
    filter_upwards [(eventually_lt_nhds hu).filter_mono nhdsWithin_le_nhds] with d hd
    exact fun _ => hd.le
  exact (eventually_mem_nhdsWithin.and he).exists

lemma reaches_zero (hm : ∀ i, 0 < m i) (hz : Function.Injective z.1) : Reaches m z 0 := by
  obtain ⟨r,hr,hs⟩ := initial_gap hz
  obtain ⟨h,hh,hu⟩ := uniform_time hm hr (norm_nonneg z.2)
  obtain ⟨q,u,he,hq⟩ := hu 0 z hs le_rfl
  exact ⟨q,u,he,hq.mono (Icc_subset_Icc_right (by linarith))⟩

theorem UniformGap.reaches (h : UniformGap m z T d) (hm : ∀ i, 0 < m i) (hd : 0 < d)
    (hz : Function.Injective z.1) (ht : 0 ≤ T) : Reaches m z T := by
  have hn : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ => (hm i).le
  let V := ‖z.2‖+T*((∑ i, m i)/d^2)
  obtain ⟨a,ha,hu⟩ := uniform_time hm hd (show 0 ≤ V by unfold V; positivity)
  have he (n : ℕ) : Reaches m z (min (n*a) T) := by
    induction n with
    | zero => simpa [min_eq_left ht] using reaches_zero hm hz
    | succ n ih =>
      let b := min (n*a) T
      have hb : b ∈ Icc 0 T := ⟨le_min (by positivity) ht,min_le_right _ _⟩
      obtain ⟨q,u,h₀,hr⟩ := ih
      obtain ⟨x,y,h₁,h₂⟩ := hu b (q b,u b) (h b q u hb h₀ hr) (h.speed hm hd hb h₀ hr)
      refine ⟨splice b q x,splice b u y,by simp [splice,hb.1,h₀],
        (hr.append h₂ h₁.symm).mono (Icc_subset_Icc_right ?_)⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      unfold b
      rw [← min_add_add_right]
      exact min_le_min le_rfl (le_add_of_nonneg_right ha.le)
  obtain ⟨n,hn'⟩ := exists_nat_gt (T/a)
  simpa only [min_eq_right ((div_lt_iff₀ ha).mp hn').le] using he n

end TruthMines.FiveBody
