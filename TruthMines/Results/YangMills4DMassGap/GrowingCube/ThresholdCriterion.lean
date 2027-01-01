/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.RenyiAngleActualWilson
public import TruthMines.Results.YangMills4DMassGap.TwoBoxDyadicTail

/-! # Exact limiting small-window criterion, conditional on Theorem A

The five-step stronger entry implication from the paper is an explicit
input: the already verified two-box recurrence alone only supplies the
weaker positive exponential rate. No unconditional bounded-coupling
exclusion is asserted here. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.YangMills4DMassGap.GrowingCube

open Set Filter
open scoped Topology
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Results.YangMills4DMassGap.RenyiAngle
open TruthMines.Results.YangMills4DMassGap.ContinuumBridge

/-- The finite limiting threshold is the least simultaneous closed
upper-threshold crossing, under the stated five-step entry hypothesis. -/
theorem threshold_isLeast_of_fiveStep (α:ℕ→ℝ→ℝ) (b:ℕ→ℝ) {B:ℝ}
    (hB:0<B) (hLUB:IsLUB (range b) B) (hmono:Monotone b)
    (hcont:∀n,ContinuousAt (α n) B)
    (hprefix:∀ n t,0≤t→t≤b n→α n t≤23/1000)
    (hmax:∀n t,0≤t→(∀x,0≤x→x≤t→α n x≤23/1000)→t≤b n)
    (hA:∀n t,0<t→α n t<3/50→∀m,n+5≤m→α m t≤23/1000) :
    IsLeast {t:ℝ|0<t∧∀n,3/50≤α n t} B := by
  have hex (t:ℝ) (ht:t<B) : ∃n,t<b n := by
    by_contra! h
    exact (not_le_of_gt ht) (hLUB.2 (by rintro _ ⟨n,rfl⟩;exact h n))
  refine ⟨⟨hB,?_⟩,?_⟩
  · intro n
    by_contra! hn
    have hev : ∀ᶠ t in 𝓝 B,α n t<3/50 := (hcont n).eventually (gt_mem_nhds hn)
    obtain ⟨δ,hδ,hδspec⟩ := Metric.eventually_nhds_iff.mp hev
    let d:=min (δ/2) (B/2)
    have hd:0<d:=lt_min (by positivity) (by positivity)
    have hdδ:d<δ:=(min_le_left _ _).trans_lt (by linarith)
    have hdB:d<B:=(min_le_right _ _).trans_lt (by linarith)
    obtain ⟨k,hk⟩ := hex (B-d) (by linarith)
    let m:=max k (n+5)
    have hm: B-d<b m:=hk.trans_le (hmono (le_max_left _ _))
    have hupper:B+d≤b m:=by
      apply hmax m (B+d) (by positivity)
      intro t ht htb
      by_cases htm:t≤b m
      · exact hprefix m t ht htm
      · have htl:B-d<t:=hm.trans (lt_of_not_ge htm)
        have htpos:0<t:=by linarith
        have hdist:dist t B<δ:=by
          rw [Real.dist_eq,abs_lt]
          constructor <;> linarith
        exact hA n t htpos (hδspec hdist) m (le_max_right _ _)
    have hmb:b m≤B:=hLUB.1 (mem_range_self m)
    linarith
  · intro t ht
    by_contra! h
    obtain ⟨n,hn⟩:=hex t h
    have hh:=hprefix n t ht.1.le hn.le
    linarith [ht.2 n]

/-- In the unbounded-prefix case there is no simultaneous upper-threshold
crossing. This does not require the unverified stronger propagation. -/
theorem threshold_set_empty_of_unbounded (α:ℕ→ℝ→ℝ) (b:ℕ→ℝ)
    (hcofinal:∀t:ℝ,∃n,t≤b n)
    (hprefix:∀ n t,0≤t→t≤b n→α n t≤23/1000) :
    {t:ℝ|0<t∧∀n,3/50≤α n t}=∅ := by
  ext t
  simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
  intro ht
  obtain ⟨n,hn⟩:=hcofinal t
  linarith [hprefix n t ht.1.le hn,ht.2 n]

/-- Actual two-period Wilson log purity on the growing spatial cubes;
the finite end-point criterion below has no freely chosen defect curves. -/
def growingLogPurity (N L:ℕ)[NeZero L] (n:ℕ) : ℝ→ℝ :=
  actualWilsonLogPurity (S:=twoBoxStage (2^n*L) 0) (N:=N) (p:=2^n*L)

theorem growingLogPurity_continuousAt (N L:ℕ)[NeZero L] (n:ℕ) (B:ℝ) :
    ContinuousAt (growingLogPurity N L n) B := by
  let k:=2^n*L
  let S:=twoBoxStage k 0
  have h1:ContinuousAt (partitionFunction N (Fin.cons k S)) B:=(wilsonPartition_derivative N _ B).continuousAt
  have h2:ContinuousAt (partitionFunction N (Fin.cons (2*k) S)) B:=(wilsonPartition_derivative N _ B).continuousAt
  exact (continuousAt_const.mul (h1.log (partitionFunction_pos N _ B).ne')).sub
    (h2.log (partitionFunction_pos N _ B).ne')

/-- Paper Theorem 1 for the actual finite Wilson defect, with the
unavailable strong five-step input isolated as such. -/
theorem growing_threshold_isLeast (N L:ℕ)[NeZero L] (b:ℕ→ℝ) {B:ℝ}
    (hB:0<B) (hLUB:IsLUB (range b) B) (hmono:Monotone b)
    (hprefix:∀ n t,0≤t→t≤b n→ growingLogPurity N L n t≤23/1000)
    (hmax:∀n t,0≤t→(∀x,0≤x→x≤t→ growingLogPurity N L n x≤23/1000)→t≤b n)
    (hA:∀n t,0<t→ growingLogPurity N L n t<3/50→∀m,n+5≤m→ growingLogPurity N L m t≤23/1000) :
    IsLeast {t:ℝ|0<t∧∀n,3/50≤growingLogPurity N L n t} B :=
  threshold_isLeast_of_fiveStep _ b hB hLUB hmono (fun n=>growingLogPurity_continuousAt N L n B)
    hprefix hmax hA

end TruthMines.Results.YangMills4DMassGap.GrowingCube
