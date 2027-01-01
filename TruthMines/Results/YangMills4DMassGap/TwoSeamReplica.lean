/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TwoSeamDifferentiation
public import TruthMines.Results.YangMills4DMassGap.DoubleSurfaceCancellation
import Mathlib.Tactic

/-! # Two actual temporal seams on two replicas of the short torus

The doubled cylinder is literally the first and second temporal blocks.
The second cut is obtained by the Haar-preserving exchange of the links
in the first floor(L/2) time slices. For arbitrary bounded terminal
actions no hypothesis of localization or vanishing mixed term is made. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory Finset
open scoped Topology
open TruthMines.Core.MeasureTheory.GaugeTheory
namespace TruthMines.Results.YangMills4DMassGap.TwoSeam

def shortLengths (L : ℕ) (K : Fin 3 → ℕ) : Fin 4 → ℕ := Fin.cons L K

def doubledTimeIndex (L : ℕ) [NeZero L] [NeZero (2*L)] :
    (ZMod L ⊕ ZMod L) ≃ ZMod (2*L) :=
  (Equiv.sumCongr (ZMod.finEquiv L).symm.toEquiv
    (ZMod.finEquiv L).symm.toEquiv).trans
      (finSumFinEquiv.trans ((finCongr (by omega : L+L=2*L)).trans
        (ZMod.finEquiv (2*L)).toEquiv))

abbrev SpatialLinks (K : Fin 3 → ℕ) := (∀ j : Fin 3, ZMod (K j)) × Fin 4

def linkSplit (L : ℕ) (K : Fin 3 → ℕ) :
    Link4D (shortLengths L K) ≃ ZMod L × SpatialLinks K :=
  (Equiv.prodCongr (Fin.consEquiv (fun i => ZMod (shortLengths L K i))).symm
    (Equiv.refl (Fin 4))).trans (Equiv.prodAssoc _ _ _)

/-- This is the actual link reindexing of the two consecutive temporal
blocks, not a cardinality-based choice of equivalence. -/
def doubledLinkIndex (L : ℕ) (K : Fin 3 → ℕ) [NeZero L] [NeZero (2*L)] :
    (Link4D (shortLengths L K) ⊕ Link4D (shortLengths L K)) ≃
      Link4D (shortLengths (2*L) K) :=
  (Equiv.sumCongr (linkSplit L K) (linkSplit L K)).trans
    ((Equiv.sumProdDistrib (ZMod L) (ZMod L) (SpatialLinks K)).symm.trans
      ((Equiv.prodCongr (doubledTimeIndex L) (Equiv.refl (SpatialLinks K))).trans
        (linkSplit (2*L) K).symm))

def doubledConfig (L : ℕ) (K : Fin 3 → ℕ) [NeZero L] [NeZero (2*L)] :
    (GaugeConfig 2 (shortLengths L K) × GaugeConfig 2 (shortLengths L K)) ≃ᵐ
      GaugeConfig 2 (shortLengths (2*L) K) :=
  (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : Link4D (shortLengths L K) ⊕ Link4D (shortLengths L K) => SUN 2)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Link4D (shortLengths (2*L) K) => SUN 2)
        (doubledLinkIndex L K))

variable (L : ℕ) (K : Fin 3 → ℕ) [NeZero L] [NeZero (2*L)]
  [∀ i, NeZero (shortLengths L K i)] [∀ i, NeZero (shortLengths (2*L) K i)]

abbrev Replicas := GaugeConfig 2 (shortLengths L K) × GaugeConfig 2 (shortLengths L K)

def replicaMeasure : Measure (Replicas L K) :=
  (configHaar 2 (shortLengths L K)).prod (configHaar 2 (shortLengths L K))

instance : IsProbabilityMeasure (replicaMeasure L K) := by unfold replicaMeasure;infer_instance

theorem doubledConfig_preserving :
    MeasurePreserving (doubledConfig L K) (replicaMeasure L K) (configHaar 2 (shortLengths (2*L) K)) := by
  unfold doubledConfig replicaMeasure configHaar
  exact (measurePreserving_piCongrLeft
    (fun _ : Link4D (shortLengths (2*L) K) => sunHaar 2) (doubledLinkIndex L K)).comp
      (measurePreserving_sumPiEquivProdPi_symm
        (fun _ : Link4D (shortLengths L K) ⊕ Link4D (shortLengths L K) => sunHaar 2))

def seamExchangeLinks : Finset (Link4D (shortLengths L K)) :=
  univ.filter fun e => (e.1 0).val < L/2

def seamExchange : Replicas L K ≃ᵐ Replicas L K :=
  replicaSwap (seamExchangeLinks L K)

omit [NeZero L] [NeZero (2*L)] [∀ i, NeZero (shortLengths (2*L) K i)] in
theorem seamExchange_preserving :
    MeasurePreserving (seamExchange L K) (replicaMeasure L K) (replicaMeasure L K) :=
  measurePreserving_replicaSwap (seamExchangeLinks L K)

def baseAction (Hs : GaugeConfig 2 (shortLengths L K) → ℝ) (q : Replicas L K) : ℝ :=
  Hs q.1 + Hs q.2

def firstAction (Hd : GaugeConfig 2 (shortLengths (2*L) K) → ℝ) (q : Replicas L K) : ℝ :=
  Hd (doubledConfig L K q)

def replicaCoefficients
    (Hs : GaugeConfig 2 (shortLengths L K) → ℝ)
    (Hd : GaugeConfig 2 (shortLengths (2*L) K) → ℝ) (q : Replicas L K) : Coeff :=
  let H00 := baseAction L K Hs q
  let H10 := firstAction L K Hd q
  let H01 := firstAction L K Hd (seamExchange L K q)
  let H11 := baseAction L K Hs (seamExchange L K q)
  (H00,H10-H00,H01-H00,H11-H10-H01+H00)

omit [∀ i, NeZero (shortLengths (2*L) K i)] in
theorem replicaCoefficients_measurable
    {Hs : GaugeConfig 2 (shortLengths L K) → ℝ}
    {Hd : GaugeConfig 2 (shortLengths (2*L) K) → ℝ}
    (hs : Measurable Hs) (hd : Measurable Hd) :
    Measurable (replicaCoefficients L K Hs Hd) := by
  have hbase : Measurable (baseAction L K Hs) :=
    (hs.comp measurable_fst).add (hs.comp measurable_snd)
  have hfirst : Measurable (firstAction L K Hd) := hd.comp (doubledConfig L K).measurable
  have hsecond := hfirst.comp (seamExchange L K).measurable
  have hboth := hbase.comp (seamExchange L K).measurable
  exact hbase.prodMk ((hfirst.sub hbase).prodMk ((hsecond.sub hbase).prodMk
    (((hboth.sub hfirst).sub hsecond).add hbase)))

omit [∀ i, NeZero (shortLengths (2*L) K i)] in
theorem replicaCoefficients_bound
    {Hs : GaugeConfig 2 (shortLengths L K) → ℝ}
    {Hd : GaugeConfig 2 (shortLengths (2*L) K) → ℝ}
    {B : ℝ} (hB : 0≤B) (hs : ∀ q, ‖Hs q‖≤B) (hd : ∀ q, ‖Hd q‖≤B) (q : Replicas L K) :
    ‖replicaCoefficients L K Hs Hd q‖≤6*B := by
  have hbase (a : Replicas L K) : ‖baseAction L K Hs a‖ ≤ 2*B := by
    unfold baseAction
    linarith [norm_add_le (Hs a.1) (Hs a.2),hs a.1,hs a.2]
  have hfirst (a : Replicas L K) : ‖firstAction L K Hd a‖≤B := hd _
  unfold replicaCoefficients
  simp only [Prod.norm_def,max_le_iff]
  refine ⟨by linarith [hbase q],?_,?_,?_⟩
  · linarith [norm_sub_le (firstAction L K Hd q) (baseAction L K Hs q),hfirst q,hbase q]
  · linarith [norm_sub_le (firstAction L K Hd (seamExchange L K q)) (baseAction L K Hs q),
      hfirst (seamExchange L K q),hbase q]
  · let a := baseAction L K Hs (seamExchange L K q)
    let b := firstAction L K Hd q
    let c := firstAction L K Hd (seamExchange L K q)
    let d := baseAction L K Hs q
    change ‖a-b-c+d‖≤6*B
    linarith [norm_add_le (a-b-c) d,norm_sub_le (a-b) c,norm_sub_le a b,
      hbase (seamExchange L K q),hfirst q,hfirst (seamExchange L K q),hbase q]

def smallPartition (Hs : GaugeConfig 2 (shortLengths L K) → ℝ) : ℝ :=
  ∫ q, Real.exp (-Hs q) ∂configHaar 2 (shortLengths L K)

def doublePartition (Hd : GaugeConfig 2 (shortLengths (2*L) K) → ℝ) : ℝ :=
  ∫ q, Real.exp (-Hd q) ∂configHaar 2 (shortLengths (2*L) K)

theorem replica_partition_corners
    (Hs : GaugeConfig 2 (shortLengths L K) → ℝ)
    (Hd : GaugeConfig 2 (shortLengths (2*L) K) → ℝ) :
    let p := replicaCoefficients L K Hs Hd
    let μ := replicaMeasure L K
    partition μ p 0 0 = (smallPartition L K Hs)^2 ∧
    partition μ p 1 1 = (smallPartition L K Hs)^2 ∧
    partition μ p 1 0 = doublePartition L K Hd ∧
    partition μ p 0 1 = doublePartition L K Hd := by
  let μ := replicaMeasure L K
  let p := replicaCoefficients L K Hs Hd
  have h00 (q : Replicas L K) : weight (0,0) (p q)=Real.exp (-baseAction L K Hs q) := by
    unfold p weight action replicaCoefficients; congr 1;ring
  have h10 (q : Replicas L K) : weight (1,0) (p q)=Real.exp (-firstAction L K Hd q) := by
    unfold p weight action replicaCoefficients; congr 1;ring
  have h01 (q : Replicas L K) : weight (0,1) (p q)=Real.exp (-firstAction L K Hd (seamExchange L K q)) := by
    unfold p weight action replicaCoefficients; congr 1;ring
  have h11 (q : Replicas L K) : weight (1,1) (p q)=Real.exp (-baseAction L K Hs (seamExchange L K q)) := by
    unfold p weight action replicaCoefficients; congr 1;ring
  have hm : (∫ q,Real.exp (-baseAction L K Hs q) ∂μ) = (smallPartition L K Hs)^2 := by
    simp only [baseAction,neg_add,Real.exp_add,μ,replicaMeasure,smallPartition,pow_two]
    exact integral_prod_mul (μ:=configHaar 2 (shortLengths L K))
      (ν:=configHaar 2 (shortLengths L K)) (fun q=>Real.exp (-Hs q)) (fun q=>Real.exp (-Hs q))
  have hd : (∫ q,Real.exp (-firstAction L K Hd q) ∂μ) = doublePartition L K Hd :=
    (doubledConfig_preserving L K).integral_comp' (fun q=>Real.exp (-Hd q))
  change partition μ p 0 0=(smallPartition L K Hs)^2 ∧
    partition μ p 1 1=(smallPartition L K Hs)^2 ∧
    partition μ p 1 0=doublePartition L K Hd ∧ partition μ p 0 1=doublePartition L K Hd
  constructor
  · simp only [partition,paramIntegral,h00];exact hm
  constructor
  · simp only [partition,paramIntegral,h11]
    exact ((seamExchange_preserving L K).integral_comp' (fun q=>Real.exp (-baseAction L K Hs q))).trans hm
  constructor
  · simp only [partition,paramIntegral,h10];exact hd
  · simp only [partition,paramIntegral,h01]
    exact ((seamExchange_preserving L K).integral_comp' (fun q=>Real.exp (-firstAction L K Hd q))).trans hd

/-- Exact two-seam identity for the genuine two terminal cylinders, with
bounded measurable actions and actual product Haar. The mixed increment
remains present for volume-dependent terminal actions. -/
theorem twoSeam_identity
    (Hs : GaugeConfig 2 (shortLengths L K) → ℝ)
    (Hd : GaugeConfig 2 (shortLengths (2*L) K) → ℝ)
    (hs : Measurable Hs) (hd : Measurable Hd)
    {B : ℝ} (hB : 0≤B) (hbs : ∀ q, ‖Hs q‖≤B) (hbd : ∀ q, ‖Hd q‖≤B) :
    let p := replicaCoefficients L K Hs Hd
    let μ := replicaMeasure L K
    (∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1,response μ p u v)=
      2*(2*Real.log (smallPartition L K Hs)-Real.log (doublePartition L K Hd)) := by
  let μ := replicaMeasure L K
  let p := replicaCoefficients L K Hs Hd
  have hp := replicaCoefficients_measurable L K hs hd
  have hb : ∀ᵐ q ∂μ, ‖p q‖≤6*B := Eventually.of_forall (replicaCoefficients_bound L K hB hbs hbd)
  have hpos := fun u v=>partition_pos μ p hp hb u v
  obtain ⟨h00,h11,h10,h01⟩ := replica_partition_corners L K Hs Hd
  have hZs : 0<smallPartition L K Hs := by
    unfold smallPartition
    refine integral_exp_pos ?_
    refine (integrable_const (Real.exp B)).mono'
      ((Real.continuous_exp.measurable.comp hs.neg).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x=>by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using hbs x))
  have hZd : 0<doublePartition L K Hd := by
    have h := hpos 1 0;rw [h10] at h;exact h
  exact integrated_response μ p hp hb _ _ hZs hZd h00 h11 h10 h01

end TruthMines.Results.YangMills4DMassGap.TwoSeam
end
