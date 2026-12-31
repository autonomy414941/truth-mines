/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Analyticity.AnalyticCoefficient
public import TruthMines.Core.Analysis.EllipticRegularity.Analyticity.Majorant
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cutoff-weighted chain rule with its positive majorant -/

@[expose] public noncomputable section
set_option autoImplicit false
open Filter Set Finset Function
open scoped Nat ContDiff
namespace TruthMines.Core.Analysis.EllipticRegularity.Analyticity

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Test an actual iterated derivative in fixed directions and multiply by
one cutoff power per derivative. -/
def weightedJet (ρ : E→ℝ) (f : E→F) (n : ℕ) (v : Fin n→E) (x:E) : F :=
  (ρ x)^n • iteratedFDeriv ℝ n f x v

/-- All fixed tuples of unit-bounded directions have the same Hölder bound. -/
def WeightedJetBound (ρ : E→ℝ) (f : E→F) (n : ℕ) (C : ℝ) : Prop :=
  ∀ v : Fin n→E, (∀ i, ‖v i‖≤1) → HBound (weightedJet ρ f n v) C

theorem weightedJet_zero (ρ : E→ℝ) (f : E→F) (v : Fin 0→E) : weightedJet ρ f 0 v=f := by
  funext x
  simp [weightedJet,iteratedFDeriv_zero_apply]

theorem weightedJetBound_zero_iff (ρ : E→ℝ) (f : E→F) (C : ℝ) :
    WeightedJetBound ρ f 0 C ↔ HBound f C := by
  constructor
  · intro h
    simpa only [weightedJet_zero] using h (fun _=>0) (fun i=>Fin.elim0 i)
  · intro h v hv
    rwa [weightedJet_zero]

private theorem partition_sizes {n:ℕ} (c:OrderedFinpartition n) : (∑ i,c.partSize i)=n := by
  simpa using c.sum_sigma_eq_sum (fun _ : Fin n => (1:ℕ))

/-- The native Faà di Bruno identity distributes the cutoff powers over
exactly the blocks of the ordered partition. -/
theorem weightedJet_comp {ρ:E→ℝ} {f:F→G} {g:E→F}
    (hg : ContDiff ℝ ∞ g) (hf : ∀x, ContDiffAt ℝ ∞ f (g x))
    (n:ℕ) (v:Fin n→E) (x:E) :
    weightedJet ρ (f∘g) n v x = ∑ c : OrderedFinpartition n,
      iteratedFDeriv ℝ c.length f (g x) (fun j => weightedJet ρ g (c.partSize j) (v∘c.emb j) x) := by
  unfold weightedJet
  rw [iteratedFDeriv_comp (hf x) hg.contDiffAt (by simp : (n:ℕ∞ω)≤∞)]
  simp only [FormalMultilinearSeries.taylorComp,ContinuousMultilinearMap.sum_apply,
    FormalMultilinearSeries.compAlongOrderedFinpartition_apply,OrderedFinpartition.applyOrderedFinpartition_apply,
    ftaylorSeries,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [ContinuousMultilinearMap.map_smul_univ,Finset.prod_pow_eq_pow_sum,partition_sizes]

/-- The actual weighted composition is bounded by the scalar Bell majorant
of the weighted inner jets, with the factor for variation of the
multilinear arguments absorbed by doubling the geometric coefficient bound. -/
theorem weightedJetBound_comp {ρ:E→ℝ} {f:F→G} {g:E→F}
    (hg : ContDiff ℝ ∞ g) (hf : ∀x, ContDiffAt ℝ ∞ f (g x))
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hcoeff : ∀ k, HBound (fun x=>iteratedFDeriv ℝ k f (g x)) (A*B^k*(k.factorial:ℝ)))
    {a : ℕ→ℝ} {n:ℕ} (ha : ∀ j≤n, 0≤a j)
    (hjet : ∀ j≤n, WeightedJetBound ρ g j (a j)) :
    WeightedJetBound ρ (f∘g) n (bellMajorant A (2*B) a n) := by
  intro v hv
  have h (c : OrderedFinpartition n) : HBound
      (fun x=>iteratedFDeriv ℝ c.length f (g x)
        (fun j=>weightedJet ρ g (c.partSize j) (v∘c.emb j) x))
      (A*(2*B)^c.length*(c.length.factorial:ℝ)*(∏ j,a (c.partSize j))) := by
    have hh := HBound.evalMulti (hcoeff c.length)
      (fun j => hjet _ (c.partSize_le j) (v∘c.emb j) (fun i=>hv _))
    apply hh.mono
    have hk := succ_le_two_pow_real c.length
    have hp : 0≤∏ j,a (c.partSize j) := Finset.prod_nonneg fun j _=>ha _ (c.partSize_le j)
    rw [show ((c.length:ℝ)+1)*(A*B^c.length*(c.length.factorial:ℝ))*(∏ j,a (c.partSize j)) =
      A*B^c.length*((c.length:ℝ)+1)*(c.length.factorial:ℝ)*(∏ j,a (c.partSize j)) by ring]
    calc
      _ ≤ A*B^c.length*2^c.length*(c.length.factorial:ℝ)*(∏ j,a (c.partSize j)) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  have hh := HBound.sum Finset.univ (fun c _ => h c)
  have he : weightedJet ρ (f∘g) n v = fun x=>∑ c : OrderedFinpartition n,
      iteratedFDeriv ℝ c.length f (g x) (fun j => weightedJet ρ g (c.partSize j) (v∘c.emb j) x) :=
    funext (weightedJet_comp hg hf n v)
  rw [he]
  exact hh

end TruthMines.Core.Analysis.EllipticRegularity.Analyticity
end
