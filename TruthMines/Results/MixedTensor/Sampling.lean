module

public import TruthMines.Results.MixedTensor.Compactness
public import TruthMines.Results.SymmetricTensor.Sample
import Mathlib.Tactic

/-! # Simultaneous companion upper bounds without target continuation -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.MixedTensor

open TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.GL2Trace CompactTrace Filter Finset Topology
open SymmetricTensor (sample sample_bound)

private def pattern {n : ℕ} {ι : Type} (x : Fin n → ι → ℝ) : Flags n :=
  by classical exact fun i j => decide (CoincidentPair (x i) (x j))

private theorem pattern_eq {n : ℕ} {ι : Type} (x : Fin n → ι → ℝ) (i j : Fin n) :
    pattern x i j = true ↔ CoincidentPair (x i) (x j) := by
  classical
  exact decide_eq_true_iff

private theorem raw_ok {k : MixedKind} {ι : Type} {L : ℝ} {m : ℝ → ι → ℝ}
    {x : Fin k.arity → ι → ℝ} {t : ι → ℝ} (hb : BaseSystem L m x)
    (ht : ∀ j, t j^2 ≤ k.boundTrace x j) (j : ι) :
    Admissible k (pattern x) (1,fun i => x i j,t j) := by
  refine ⟨zero_le_one, fun i => hb.2.1 i j, ?_, ?_⟩
  · simpa only [squareBound_original] using ht j
  intro i q _ he
  have hc := (pattern_eq x i q).mp he
  exact ⟨by simpa [b, fourth] using congrFun hc.1 j,
    by simpa [b,d,fourth,doubled] using congrFun hc.2 j⟩

private theorem companion_samples {k : MixedKind} {ι : Type} {L u δ : ℝ}
    {m : ℝ → ι → ℝ} {x : Fin k.arity → ι → ℝ} {t : ι → ℝ}
    (hb : BaseSystem L m x) (hL : 0 < L) (hu : 0 < u) (hu' : u ≤ 1)
    (he : 10*u*L < δ) (hex : k.extra L m x t) :
    ∀ᶠ S : Finset ι in atTop, ∀ c : Column k.arity, active (pattern x) c → c ≠ .target →
      (∑ j ∈ S, (u*m u j) * values k 1 (fun i => x i j) (t j) c) ≤ ceiling c + δ := by
  classical
  obtain ⟨_,_,h1,ha,hb,hb₂,hq,hab,haa,hpair⟩ := hb
  have aux (Y : ι → ℝ) {r : ℝ} (h : Companion L m Y r) :
      ∀ᶠ S : Finset ι in atTop, (∑ j ∈ S, u*m u j*Y j) ≤ r+δ :=
    sample_bound h hL hu hu' he
  have hδ : 0 ≤ δ := by linarith [mul_pos (mul_pos (by norm_num : (0:ℝ)<10) hu) hL]
  apply eventually_all.mpr
  intro c
  by_cases hc : active (pattern x) c
  · by_cases hct : c = .target
    · exact .of_forall (fun _ _ h => False.elim (h hct))
    have H : ∀ᶠ S : Finset ι in atTop,
        (∑ j ∈ S, u*m u j*values k 1 (fun i => x i j) (t j) c) ≤ ceiling c + δ := by
      cases c with
      | mass => simpa [values,ceiling] using aux _ h1
      | adj i => simpa [values,ceiling,a,adj] using aux _ (ha i)
      | fourth i => simpa [values,ceiling,b,fourth] using aux _ (hb i)
      | quot i => simpa [values,ceiling,a,b,adj,fourth] using aux _ (hq i)
      | adjAdj i j => simpa [values,ceiling,a,adj] using aux _ (haa i j hc)
      | adjFourth i j => simpa [values,ceiling,a,b,adj,fourth] using aux _ (hab i j)
      | fourthFourth i j =>
        rcases hc with h | ⟨hlt,hf⟩
        · subst j; simpa [values,ceiling,b,fourth] using aux _ (hb₂ i)
        · have hd := (hpair i j hlt).resolve_right (fun h => by
            rw [(pattern_eq x i j).mpr h] at hf; contradiction)
          simpa [values,ceiling,hlt.ne,b,fourth] using aux _ hd
      | extra₁ =>
        cases k with
        | twoQuarticCoincident | fourMixed _ => simp [values,ceiling,hδ]
        | tripleCubic r => simpa [values,ceiling] using aux _ hex
        | tripleQuartic r => simpa [values,ceiling] using aux _ hex.1
      | extra₂ =>
        cases k with
        | twoQuarticCoincident | fourMixed _ | tripleCubic _ => simp [values,ceiling,hδ]
        | tripleQuartic r => simpa [values,ceiling,a,adj] using aux _ hex.2
      | target => exact False.elim (hct rfl)
    exact H.mono (fun _ h _ _ => h)
  · exact .of_forall (fun _ h => False.elim (hc h))

/-- For sufficiently small sampling parameter, the target's partial sums
are eventually separated from minus one. This result uses only companion
functions, never a representation of the target function. -/
theorem eventual_moment_gap (k : MixedKind) (hk : k ≠ .twoQuarticCoincident) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ι : Type} {L u : ℝ} {m : ℝ → ι → ℝ}
      {x : Fin k.arity → ι → ℝ} {t : ι → ℝ}, 0 < L → 0 < u → u ≤ 1 →
      10*u*L < δ → BaseSystem L m x →
      (∀ j, t j^2 ≤ k.boundTrace x j) → k.extra L m x t →
      ∀ᶠ S : Finset ι in atTop,
        -1+δ < ∑ j ∈ S, u*m u j * k.targetTrace x t j := by
  obtain ⟨δ,hδ,hgap⟩ := uniform_finite k hk
  refine ⟨δ,hδ,?_⟩
  intro ι L u m x t hL hu hu' he hb ht hex
  filter_upwards [companion_samples hb hL hu hu' he hex] with S hS
  by_contra! htarget
  apply hgap (pattern x) S (fun j => u*m u j) x t
    (fun j _ => mul_nonneg hu.le (hb.1 u hu hu' j)) (fun j _ => raw_ok hb ht j)
  intro c hc
  by_cases h : c = .target
  · subst c; simpa [ceiling, values_target_original k x t] using htarget
  · exact hS c hc h

/-- Non-circular pole test for the four-input rows. Even a target with no
presupposed continuation cannot have normalized partial sums tending to
minus one: any convergent sum inherits the following uniform gap. -/
theorem fourMixed_moment_gap (r : FactorType) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ι : Type} {L u z : ℝ} {m : ℝ → ι → ℝ}
      {x : Fin 4 → ι → ℝ} {t : ι → ℝ}, 0 < L → 0 < u → u ≤ 1 →
      10*u*L < δ → BaseSystem L m x →
      (∀ j, t j^2 ≤ (MixedKind.fourMixed r).boundTrace x j) →
      HasSum (fun j => u*m u j*t j) z → -1+δ ≤ z := by
  obtain ⟨δ,hδ,H⟩ := eventual_moment_gap (.fourMixed r) (by simp)
  refine ⟨δ,hδ,?_⟩
  intro ι L u z m x t hL hu hu' he hb ht hz
  exact ge_of_tendsto hz ((H hL hu hu' he hb ht trivial).mono (fun _ h => h.le))

end TruthMines.Results.MixedTensor
