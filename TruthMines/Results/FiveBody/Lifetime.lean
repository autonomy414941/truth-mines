module

public import TruthMines.Results.FiveBody.Continuation

/-!
# Forward lifetime

Finite regular segments agree on their overlaps by convergence of the
Euler approximants. This gives one global classical solution whenever
arbitrarily long segments exist.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {d V t T : ℝ} {z : FullPhase ι}

def Forward (m : ι → ℝ) (z : FullPhase ι) :=
  ∃ q u : ℝ → Config ι, (q 0,u 0) = z ∧ Regular m q u (Ici 0)

def path (m : ι → ℝ) (z : FullPhase ι) (t : ℝ) : FullPhase ι :=
  limUnder atTop fun n => Splitting.approx (force m) n (z,t)

lemma Regular.on_path {q u : ℝ → Config ι} (h : Regular m q u (Icc 0 T))
    (hm : ∀ i, 0 < m i) (hz : (q 0,u 0) = z) (ht : t ∈ Icc 0 T) :
    path m z t = (q t,u t) := by
  obtain ⟨A,r,hs⟩ := h.segment hm (ht.1.trans ht.2)
  rw [← hz]
  exact (hs.converges ht).limUnder_eq

theorem forward_of_reaches (hm : ∀ i, 0 < m i) (h : ∀ T ≥ 0, Reaches m z T) :
    Forward m z := by
  obtain ⟨q,u,h₀,hr⟩ := h 1 zero_le_one
  let f := splice 0 (fun s => (q s,u s)) (path m z)
  have he (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
      ∃ (x y : ℝ → Config ι), f =ᶠ[𝓝 t] (fun s => (x s,y s)) ∧ Regular m x y {t} := by
    rcases (show 0 ≤ t from ht).eq_or_lt with h'|h'
    · subst t
      refine ⟨q,u,?_,hr.mono (singleton_subset_iff.mpr (left_mem_Icc.mpr zero_le_one))⟩
      filter_upwards [eventually_lt_nhds zero_lt_one] with s hs
      unfold f splice
      split
      · rfl
      · rename_i hn
        exact hr.on_path hm h₀ ⟨le_of_not_ge hn,hs.le⟩
    · obtain ⟨x,y,h₁,h₂⟩ := h (t+1) (by linarith)
      refine ⟨x,y,?_,h₂.mono (singleton_subset_iff.mpr ⟨h'.le,by linarith⟩)⟩
      filter_upwards [eventually_gt_nhds h',eventually_lt_nhds
        (show t < t+1 by linarith)] with s hs hs'
      rw [show f s = path m z s from ite_eq_right hs.not_ge]
      exact h₂.on_path hm h₁ ⟨hs.le,hs'.le⟩
  refine ⟨fun t => (f t).1,fun t => (f t).2,by simp [f,splice,h₀],?_,?_,?_⟩
  · intro t ht
    obtain ⟨x,y,hf,hxy⟩ := he t ht
    rw [hf.eq_of_nhds]
    exact (hxy.position t rfl).congr_of_eventuallyEq (hf.mono fun _ h' => congrArg Prod.fst h')
  · intro t ht
    obtain ⟨x,y,hf,hxy⟩ := he t ht
    rw [hf.eq_of_nhds]
    exact (hxy.velocity t rfl).congr_of_eventuallyEq (hf.mono fun _ h' => congrArg Prod.snd h')
  · intro t ht
    obtain ⟨x,y,hf,hxy⟩ := he t ht
    rw [hf.eq_of_nhds]
    exact hxy.free t rfl

def Approaches (m : ι → ℝ) (T : ℝ) (z : FullPhase ι) :=
  ∀ ε > (0:ℝ), ∃ (τ : ℝ) (q u : ℝ → Config ι), τ ∈ Icc 0 T ∧ (q 0,u 0) = z ∧
    Regular m q u (Icc 0 τ) ∧ ∃ i j, i ≠ j ∧ ‖q τ j-q τ i‖ ≤ ε

theorem approaches_of_failure (hm : ∀ i, 0 < m i) (hz : Function.Injective z.1)
    (h : ¬Forward m z) : ∃ n : ℕ, Approaches m n z := by
  have hh : ¬∀ T ≥ 0, Reaches m z T := mt (forward_of_reaches hm) h
  push Not at hh
  obtain ⟨T,ht,hn⟩ := hh
  refine ⟨⌈T⌉₊,fun ε hε => ?_⟩
  by_contra he
  apply hn
  apply UniformGap.reaches (d := ε) _ hm hε hz ht
  intro t q u htt h₀ hr i j hij
  exact le_of_not_gt (fun hu => he ⟨t,q,u,⟨htt.1,htt.2.trans (Nat.le_ceil _)⟩,h₀,hr,
    i,j,hij,hu.le⟩)

end TruthMines.FiveBody
