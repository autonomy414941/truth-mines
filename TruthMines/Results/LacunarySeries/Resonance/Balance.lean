module

public import TruthMines.Results.LacunarySeries.Statement
public import TruthMines.Results.LacunarySeries.Resonance.Local
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights

/-!
# Balance at every Taylor order

The first-order tests hold initially at small labels. Exact lifting
at order zero lets the cancellation theorem extend them to every
label. Apply the lifting a second time to obtain all orders.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries.Resonance

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open Filter Real
open scoped Classical Topology

open MvPolynomial

variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] {s : Scale}
  {α : ι → K} {β : K} {σ : K →+* ℂ} {u : ι → ℕ → ℕ} {ρ : ι → ℝ}
  {p : MvPolynomial ι PeriodComplex} {S : Marks K}
  {q : ι → ℕ → Weight} {D : ι → ℕ}

private theorem all_labels (hu : ∀ i, Hadamard (u i) (ρ i))
    (hq : ∀ i, (Set.range (q i)).Finite)
    (hd : ∀ i k, (q i k).natDegree ≤ D i)
    (hsep : Spacing (fun i => σ (α i)) u D)
    (hα : ∀ i, Supported S (α i)) (h : ∀ i, ‖σ (α i)‖ < 1)
    (hp : LeastRelation (fun i => weightedValue (σ (α i)) (u i) (q i)) p)
    (j : ι) {F : (S → ℝ) →L[ℝ] ℝ} (hF : F (vector S (α j)) = 0)
    {C₀ : ℝ} (hC : 0 ≤ C₀)
    (hcone : ∀ i, α i ≠ α j → ‖vector S (α i)‖ ≤ C₀ * F (vector S (α i)))
    (s : Scale) :
    ∀ r ∈ labels u s, response s.fromPeriods
      (fun i => algebraMap ℂ s.Residue (weightedValue (σ (α i)) (u i) (q i)))
      (direction s σ α (α j) u q) p {r} = 0 := by
  have hz : σ (α j) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr (hα j).ne
  have g := labels_discrete hu s
  have hc := exposed_cancellation hu hα h hp.vanishes j hF hC hcone s
    (direction s σ α (α j) u q) (by
      intro f hf hv he a ha i hi hc
      have hx := expanding_digits (hu i) (hα i) (by rw [hf]; exact h i) hi hv he hc ha.le (hq i)
      obtain ⟨P,hP,h₀,h₁⟩ := hx.expands
      rw [hf] at hP h₀
      refine ⟨P,hP,h₀,?_⟩
      intro r hr
      have heq : symbol s f.σ (α j) (α i) (u i) (fun k => (digits (u i) (q i) k : ℂ)) r =
          direction s σ α (α j) u q r i := by
        by_cases h' : α i = α j ∧ r ∈ profile (u i) s
        · rw [hx.direction (by rw [hf]; exact hz) (hq i) h'.1 h'.2,hf,
            direction,ite_eq_left h']
          rfl
        · simp only [direction,symbol,ite_eq_right h']
      rw [← heq]
      exact h₁ r hr)
  refine hc.singletons g hp.pos ?_
  intro r hr ht m
  change ∑ i, direction s σ α (α j) u q r i *
    algebraMap ℂ s.Residue ((pderiv i p).coeff m : ℂ) = 0
  rw [direction_sum]
  have hg := gradient_test hu hq hd hsep hp hz (h j) (g.pos _ hr) ht m 0 (fun _ _ => 1)
    (fun _ _ => .of_forall fun _ _ => rfl)
  rw [testSum_zero] at hg
  exact (regular s r u α (α j)).zero hz hg

theorem balanced (hu : ∀ i, Hadamard (u i) (ρ i))
    (hq : ∀ i, (Set.range (q i)).Finite)
    (hd : ∀ i k, (q i k).natDegree ≤ D i)
    (hsep : Spacing (fun i => σ (α i)) u D)
    (hα : ∀ i, Supported S (α i)) (h : ∀ i, ‖σ (α i)‖ < 1)
    (hp : LeastRelation (fun i => weightedValue (σ (α i)) (u i) (q i)) p)
    (j : ι) {F : (S → ℝ) →L[ℝ] ℝ} (hF : F (vector S (α j)) = 0)
    {C₀ : ℝ} (hC : 0 ≤ C₀)
    (hcone : ∀ i, α i ≠ α j → ‖vector S (α i)‖ ≤ C₀ * F (vector S (α i)))
    (m : ι →₀ ℕ) (l : ℕ) :
    BalancedTerms (fun i : {i // α i = α j} => u i)
      (fun i k => σ (α j) ^ u i k * (shifted (q i k) (u i k) l : ℂ) *
        ((pderiv i.val p).coeff m : ℂ)) := by
  intro s r hr M hM
  have hr' : r ∈ labels u s := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hr
    exact Set.mem_iUnion.mpr ⟨i.val,hi⟩
  have hz : σ (α j) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr (hα j).ne
  have hv := all_labels hu hq hd hsep hα h hp j hF hC hcone s r hr'
  have hg := gradient_test hu hq hd hsep hp hz (h j) ((labels_discrete hu s).pos _ hr')
    hv m l M hM
  filter_upwards [hg,eventually_all.mpr fun i => (selected_spec s r (u i) (hq i)).2] with n he hn
  let I := Finset.univ.filter fun i => α i = α j
  have hi (i : ι) : i ∈ I ↔ α i = α j := by simp [I]
  have hi' : active s α (α j) u r = I.filter (fun i => r ∈ profile (u i) s) := by
    ext i
    simp [active,I]
  rw [testSum,hi', Finset.sum_filter, Finset.sum_subtype I hi] at he
  simp only [hn]
  exact he

end TruthMines.LacunarySeries.Resonance
