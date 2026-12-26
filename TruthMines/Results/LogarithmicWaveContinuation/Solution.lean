/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.LogarithmicWaveContinuation.Statement
import TruthMines.Results.LogarithmicWaveContinuation.Energy
import TruthMines.Results.LogarithmicWaveContinuation.Angular

open Set Filter Topology Real
namespace TruthMines.Results.LogarithmicWaveContinuation
open CubicNullContinuation

public theorem continuation : Claim.continuation := by
  intro n l g v w u z R δ C D hsys _ hy
  obtain ⟨hR,hδ,_,ha,he,hf⟩ := hsys
  obtain ⟨m,hm,hCD,hm'⟩ := regular_strip g v w (max C D) hδ ha
  obtain ⟨hC,hD⟩ := max_le_iff.mp hCD
  have hu : ∀ i, Flat (u i) := fun i p hp => (hf p hp.le).1 i
  have hz : ∀ j, Flat (z j) := fun j p hp => (hf p hp.le).2 j
  have hi := (squares_flat hu).avg_zero
  have hc := (avg_dr (squares u) 0).continuousAt
  obtain ⟨b,hb,hb'⟩ := Metric.eventually_nhds_iff.mp
    (hc.eventually (gt_mem_nhds (show avg 0 (squares u) < exp (-16) by rw [hi]; positivity)))
  have hfact := hm.trans (factor_ge hm)
  have hfact0 : 0 < factor m := by linarith
  let a := min R (min 1 (min (b/2) (1/(8*factor m))))
  have ha0 : 0 < a := by unfold a; positivity
  have hbounds : a ≤ R ∧ a ≤ 1 ∧ a ≤ b/2 ∧ a ≤ 1/(8*factor m) := by
    simpa only [le_min_iff] using show a ≤ min R (min 1 (min (b/2) (1/(8*factor m)))) from le_rfl
  obtain ⟨haR,ha1,hab,haf⟩ := hbounds
  have htol (r : ℝ) (hr : r ∈ Icc 0 a) : avg r (squares u) ≤ exp (-16) := by
    have hd : dist r 0 < b := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; linarith [hr.2]
    exact (hb' hd).le
  have hreg (p : Point) (hp : p.1 ∈ Ioo 0 a) : Regular g v w p m :=
    hm' p hp.1 (hp.2.le.trans haR) (hp.2.le.trans ha1)
  have hs : Strip g v w u z m a :=
    ⟨hm,hu,hz,fun p hp => controls (hreg p hp) hC (he p hp.1 (hp.2.le.trans haR)), hreg⟩
  have sys : Frame (fun r => avg r (squares u)) (fun r => avg r (dr (squares u)))
      (fun r => avg r (dr (dr (squares u)))) (fun r => avg r (squares (dr ∘ u)))
      (fun r => avg r (squares (dy ∘ u))) (pastEnergy m u z) (rate m u z) (factor m) a := by
    refine ⟨hfact,(le_div_iff₀' (by positivity)).mp haf,hi,
      ((squares_flat hu).diff er).avg_zero,by simp [pastEnergy],
      avg_dr _,avg_dr _,past_deriv _ _ _,htol,mean_nonneg _,mean_nonneg _,mean_nonneg _,
      rate_nonneg hm _ _,?_,fun r _ => velocity u r,fun _ hr => hs.cost hr,
      fun _ hr => hs.gain hr⟩
    intro r hr
    have ht := htol r (Ioo_subset_Icc_self hr)
    have hn := allowance_nonneg (mean_nonneg u r) ht
    rcases (mean_nonneg u r).eq_or_lt with hz' | hp
    · exact (zero_angle hz'.symm).trans (mul_nonneg hfact0.le hn)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hD.trans (factor_ge hm)) hn)
    rw [avg_mass] at ht hp
    rw [avg_mass, avg_mass]
    exact hy r hr.1 (hr.2.le.trans haR) hp ht
  refine ⟨a/2,by positivity,?_⟩
  rintro ⟨r,x,y⟩ hr
  change r ≤ a/2 at hr
  rcases le_or_gt r 0 with hn | hp
  · exact hf _ hn
  have hmem : r ∈ Ioo 0 a := ⟨hp,by linarith⟩
  obtain ⟨h0,hp'⟩ := sys.vanish r hmem
  exact ⟨mean_zero h0.le x y,mean_zero ((hs.paid hmem).2.trans hp'.le) x y⟩

public theorem ultradifferentiable : Claim.ultradifferentiable := by
  intro n l g v w u z R δ C D hsys hD hd
  refine continuation n l g v w u z R δ C (32*exp 1*D) hsys (by positivity) ?_
  intro r hr hrR hp hh
  exact spectral_bound hD hp hh (hd r hr hrR)

end TruthMines.Results.LogarithmicWaveContinuation
