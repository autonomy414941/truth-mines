module

public import TruthMines.Results.CriticalFourierDisk.Share
public import TruthMines.Core.Analysis.TransportDual.BoundedSupport

/-!
# Examples with many separated large tails for every coupling
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CriticalFourierDisk

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open TruthMines.WeightedFourier
open Finset

open TruthMines.FourierCritical.Examples TruthMines.Core.Analysis.FourierTransport.Sharp
open TruthMines.FourierCritical

namespace Examples

variable {d N : ℕ} [NeZero d] {p b D h q : ℝ}

omit [NeZero d] in
lemma root_cost {γ : Measure (Space d × Space d)} [IsProbabilityMeasure γ]
    {a : ℝ} {v : ℕ → ℝ} (hN : 0 < N) (hp : 1 ≤ p)
    (hv : ∀ i, 0 < v i) (hg : ∀ i, 2*v i ≤ v (i+1))
    (hi : Integrable (fun z => dist z.1 z.2 ^ p) γ)
    (ht : ∀ i < N, a / √N ≤ tail γ p (v i)) :
    a * √N / 2 ≤ ∫ z, dist z.1 z.2 ^ p ∂γ := by
  have hn : 0 < (N:ℝ) := by positivity
  have he := tail_sum hp hv hg hi ht
  have hv : (N:ℝ) * (a / √N) = a * √N := by
    rw [← mul_div_assoc,div_eq_iff (by positivity),mul_assoc,Real.mul_self_sqrt hn.le,mul_comm]
  linarith

theorem construct (d : ℕ) [NeZero d] (hh : 0 < h) (hp : 1 < h+loss d)
    (hb : 0 < b) (hu : b ≤ 1) (hs : b ≤ h) (hD : 0 < D)
    (hd : 4 * rate ((h+loss d)/b) h ≤ depth D) :
    let p := h+loss d
    let q := p/b
    let N := length (rate q h) D
    let a := constant d p q
    ∃ (μ ν : Measure (Space d)) (v : ℕ → ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Inside μ 1 ∧ Inside ν 1 ∧ Uniform μ ν h D ∧ (∀ i, 0 < v i) ∧ (∀ i, 2*v i ≤ v (i+1)) ∧
      ∀ γ : Measure (Space d × Space d), IsProbabilityMeasure γ → γ.fst = μ → γ.snd = ν →
        (∀ i < N, a * D / √N ≤ tail γ p (v i)) ∧
        Integrable (fun z => dist z.1 z.2 ^ p) γ ∧
        a * D * √N / 2 ≤ ∫ z, dist z.1 z.2 ^ p ∂γ := by
  intro p q N a
  have hq : 0 < q := div_pos (zero_lt_one.trans hp) hb
  have hN : 0 < N := count_ge hq hh hd
  let t := amount q h D (side d N) N
  have ht : t ∈ Icc (0:ℝ) 1 := available d hq hh hD hd
  obtain ⟨c,C⟩ := cells d hN
  obtain ⟨U,H⟩ := mesh_pattern d N hp hb hu
  let M := fun i => (U i).l
  let P := fun i => (U i).r
  let v := distance d N p b
  have hv : ∀ i, 0 < v i := distance_pos d hN p b
  have hg : ∀ i, 2*v i ≤ v (i+1) := distance_double d hN p hb hu
  have hμ : Inside (mixture c M N q t) 1 := mixture_inside C H.left
  have hν : Inside (mixture c P N q t) 1 := mixture_inside C H.right
  refine ⟨_,_,v,mixture_prob c M N hq ht,mixture_prob c P N hq ht,hμ,hν,
    uniform C hb hu hs H hD,hv,hg,?_⟩
  intro γ hγ hl hr
  have hx (i : ℕ) (hi : i < N) : a * D / √N ≤ tail γ p (v i) :=
    one_tail C H hi rfl hb hD hl hr
  have hi := hμ.cost_integrable hν (zero_lt_one.trans hp).le hl hr
  exact ⟨hx,hi,root_cost hN hp.le hv hg hi hx⟩

end Examples

end TruthMines.CriticalFourierDisk
