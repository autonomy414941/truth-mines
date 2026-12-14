module

public import TruthMines.LacunarySeries.Resonance.Peeling
public import TruthMines.LacunarySeries.Analytic

/-!
# Splitting a finite family of polynomial weights

Partition by the polynomial, and then expand it in monomials. Keeping
zero coefficients on the other parts preserves the original profile.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries.Resonance

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open Filter Real Polynomial
open scoped Classical Topology

open TruthMines.Core.NumberTheory.Arith

variable {K : Type} [Field K] [NumberField K]
variable {z : ℂ} {u : ℕ → ℕ} {ρ : ℝ} {q : ℕ → Weight}

def digits (u : ℕ → ℕ) (q : ℕ → Weight) (k : ℕ) : PeriodComplex :=
  (q k).eval (u k : PeriodComplex)

private theorem add_sums {P : (ℕ → ℂ) → Prop} (h₀ : P 0)
    (hadd : ∀ f g, P f → P g → P (f + g)) {ι : Type} (I : Finset ι)
    (f : ι → ℕ → ℂ) (hf : ∀ i ∈ I, P (f i)) : P (∑ i ∈ I, f i) := by
  induction I using Finset.induction_on with
  | empty => simpa
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact hadd _ _ (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem colors (σ : K →+* ℂ) (u : ℕ → ℕ) (hq : (Set.range q).Finite)
    {P : (ℕ → ℂ) → Prop} (hadd : ∀ f g, P f → P g → P (f + g))
    (hterm : ∀ (c : ℕ → K), Small u c → (∀ k, c k = 0 ∨ c k = 1) → ∀ (l : ℕ) (a : PeriodComplex),
      P (fun k => (a : ℂ) * σ (weight u c l k))) :
    P (fun k => (digits u q k : ℂ)) := by
  have h₀ : P 0 := by
    simpa only [ZeroMemClass.coe_zero,zero_mul,Pi.zero_def] using
      hterm (fun _ => 1) (by simp [Small]) (by simp) 0 0
  let c (p : Weight) (k : ℕ) : K := if q k = p then 1 else 0
  have hc (p : Weight) : Small u (c p) := by
    refine tendsto_const_nhds.congr fun k => ?_
    by_cases h : q k = p <;> simp [c,h]
  let f (p : Weight) (i k : ℕ) := (p.coeff i : ℂ) * σ (weight u (c p) i k)
  have he : (fun k => (digits u q k : ℂ)) =
      ∑ p ∈ hq.toFinset, ∑ i ∈ Finset.range (p.natDegree + 1), f p i := by
    funext k
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single_of_mem (q k) (hq.mem_toFinset.mpr (Set.mem_range_self k))]
    · change factor (q k) (u k) = _
      simp [factor_sum,f,weight,c]
    · intro p _ hp
      simp [f,weight,c,Ne.symm hp]
  rw [he]
  refine add_sums h₀ hadd _ _ fun p _ => add_sums h₀ hadd _ _ fun i _ => ?_
  exact hterm _ (hc p) (fun k => by unfold c; split <;> simp) _ _

theorem digits_summable (hu : Hadamard u ρ) (hz : ‖z‖ < 1) (hq : (Set.range q).Finite) :
    Summable (fun k => (digits u q k : ℂ) * z ^ u k) := by
  refine colors (algebraMap ℚ ℂ) u hq
    (P := fun f => Summable fun k => f k * z ^ u k) ?_ ?_
  · intro f g hf hg
    simpa only [Pi.add_apply,add_mul] using hf.add hg
  · intro c hc _ l a
    simpa only [mul_assoc] using
      ((hc.weight hu l).summable hu (algebraMap ℚ ℂ) hz).mul_left (a : ℂ)

theorem sample_exists (q : ℕ → Weight) (hq : (Set.range q).Finite) (s : Scale)
    (k : ℕ → ℕ) : ∃ p ∈ Set.range q, ∀ᶠ n in s.along, q (k n) = p := by
  have h : ∃ᶠ n in s.along, ∃ p ∈ Set.range q, q (k n) = p :=
    (Eventually.of_forall fun n => ⟨_,Set.mem_range_self _,rfl⟩).frequently
  obtain ⟨p,hp,he⟩ := (frequently_exists_finite hq).mp h
  exact ⟨p,hp,Ultrafilter.frequently_iff_eventually.mp he⟩

end TruthMines.LacunarySeries.Resonance
