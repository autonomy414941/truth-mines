/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.ForcedGasIsolation.ClusterIsolation
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The weighted site and deleted-cluster bounds

The source's site majorant with weight exp((kappa+4)|Y|+kappa diam(Y))
implies the actual weighted KP criterion with a(Y)=epsilon |Y| and
d(Y)=(kappa+3)|Y|+kappa diam(Y). A singleton is the actual site
test object. The envelope bounds every real instance of the activities.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.YangMills4DMassGap.ForcedGasIsolation

open Finset Set
open TruthMines.Results.YangMills4DMassGap.MandatoryCover
open TruthMines.Core.Probability.StatMech

variable {P X : Type*} [DecidableEq X]

def size (support : P → Finset X) (p : P) : ℝ := (support p).card

def kpA (support : P → Finset X) (ε : ℝ) (p : P) : ℝ := ε * size support p

def kpD (support : P → Finset X) (diam : P → ℝ) (κ : ℝ) (p : P) : ℝ :=
  (κ+3)*size support p + κ*diam p

def majorantWeight (support : P → Finset X) (diam z : P → ℝ) (κ : ℝ) (p : P) : ℝ :=
  z p * Real.exp ((κ+4)*size support p + κ*diam p)

/-- The genuine uniform bound at each site, over every finite family of
polymers containing that site. This is the finite-partial-sum version of
the original input. -/
def SiteMajorant (support : P → Finset X) (diam z : P → ℝ) (κ ε : ℝ) : Prop :=
  ∀ x (F : Finset P), (∀ p ∈ F, x ∈ support p) →
    ∑ p ∈ F, majorantWeight support diam z κ p ≤ ε

omit [DecidableEq X] in
theorem size_nonneg (support : P → Finset X) (p : P) : 0 ≤ size support p := by
  unfold size; positivity

omit [DecidableEq X] in
theorem kpD_nonneg (support : P → Finset X) (diam : P → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hd : ∀ p, 0 ≤ diam p) (p : P) :
    0 ≤ kpD support diam κ p := by
  unfold kpD
  exact add_nonneg (mul_nonneg (by linarith) (size_nonneg _ _)) (mul_nonneg hκ (hd p))

private theorem sum_site_overcount (support : P → Finset X) (S : Finset X)
    (F : Finset P) (w : P → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hF : ∀ p ∈ F, ¬Disjoint (support p) S) :
    ∑ p ∈ F, w p ≤ ∑ x ∈ S, ∑ p ∈ F.filter (fun p => x ∈ support p), w p := by
  classical
  simp_rw [sum_filter, sum_comm (s := S) (t := F)]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨x,hxp,hxS⟩ := Finset.not_disjoint_iff.mp (hF p hp)
  have hh : (if x ∈ support p then w p else 0) ≤
      ∑ y ∈ S, if y ∈ support p then w p else 0 :=
    single_le_sum (f := fun y => if y ∈ support p then w p else 0)
      (fun y _ => by split <;> simp [hw]) hxS
  simpa [hxp] using hh

/-- The exact weighted KP hypothesis follows from the site budget,
using nonemptiness for a polymer's self-incompatibility. -/
theorem weighted_kp_of_siteMajorant (support : P → Finset X) (diam z : P → ℝ)
    {κ ε : ℝ} (hε : ε ≤ 1) (hz : ∀ p, 0 ≤ z p) (hn : ∀ p, (support p).Nonempty)
    (hs : SiteMajorant support diam z κ ε) :
    KoteckyPreissCondition (supportGraph support)
      (fun p => ‖(z p : ℂ)‖ * Real.exp (kpD support diam κ p)) (kpA support ε) := by
  classical
  intro p F hF
  have ht (q : P) (hq : q ∈ F) : ¬Disjoint (support q) (support p) := by
    rcases hF q hq with e|e
    · subst q
      exact Finset.not_disjoint_iff.mpr (by obtain ⟨x,hx⟩ := hn p; exact ⟨x,hx,hx⟩)
    · exact fun hh => e.2 hh.symm
  have hnn (q : P) : 0 ≤ majorantWeight support diam z κ q := mul_nonneg (hz q) (Real.exp_pos _).le
  calc
    _ ≤ ∑ q ∈ F, majorantWeight support diam z κ q := by
      refine sum_le_sum fun q _ => ?_
      change ‖‖(z q : ℂ)‖ * Real.exp (kpD support diam κ q)‖ *
        Real.exp (kpA support ε q) ≤ _
      rw [Complex.norm_real, Real.norm_of_nonneg (hz q),
        Real.norm_of_nonneg (mul_nonneg (hz q) (Real.exp_pos _).le),
        mul_assoc, ← Real.exp_add, majorantWeight]
      apply mul_le_mul_of_nonneg_left _ (hz q)
      apply Real.exp_le_exp.mpr
      unfold kpD kpA
      nlinarith only [mul_le_mul_of_nonneg_right hε (size_nonneg support q)]
    _ ≤ ∑ x ∈ support p, ∑ q ∈ F.filter (fun q => x ∈ support q),
        majorantWeight support diam z κ q := sum_site_overcount support _ _ _ hnn ht
    _ ≤ ∑ _x ∈ support p, ε := sum_le_sum fun x _ =>
      hs x _ (fun q hq => (mem_filter.mp hq).2)
    _ = kpA support ε p := by simp [kpA,size,mul_comm]

omit [DecidableEq X] in
theorem real_kp_of_majorant (support : P → Finset X) {K z a : P → ℝ}
    (hK : ∀ p, ‖K p‖ ≤ z p) (hz : ∀ p, 0 ≤ z p)
    (h : KoteckyPreissCondition (supportGraph support) (fun p => (z p : ℂ)) a) :
    KoteckyPreissCondition (supportGraph support) K a := by
  intro p F hF
  refine (sum_le_sum fun q _ => mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le).trans (h p F hF)
  simpa [Complex.norm_real, Real.norm_of_nonneg (hz q)] using hK q

/-- Uniform positive majorant of the actual weighted Ursell coefficient. -/
def weightedEnvelope (support : P → Finset X) (z d : P → ℝ) (c : Cluster P) : ℝ :=
  ‖polymerClusterWeight (supportGraph support) (fun p => (z p : ℂ)) c‖ *
    Real.exp (∑ i, d (c.2 i))

omit [DecidableEq X] in
theorem weightedEnvelope_nonneg (support : P → Finset X) (z d : P → ℝ) (c : Cluster P) :
    0 ≤ weightedEnvelope support z d c := by unfold weightedEnvelope; positivity

omit [DecidableEq X] in
/-- An actual real coefficient is dominated by the native complex
Ursell coefficient evaluated at the absolute majorants. -/
theorem clusterReal_abs_le (support : P → Finset X) {K z : P → ℝ}
    (hK : ∀ p, ‖K p‖ ≤ z p) (hz : ∀ p, 0 ≤ z p) (c : Cluster P) :
    ‖clusterReal support K c‖ ≤
      ‖polymerClusterWeight (supportGraph support) (fun p => (z p : ℂ)) c‖ := by
  have h1 : ‖polymerClusterWeight (supportGraph support) (fun p => (K p : ℂ)) c‖ ≤
      ‖polymerClusterWeight (supportGraph support) (fun p => (z p : ℂ)) c‖ := by
    simp only [polymerClusterWeight,norm_mul,norm_prod,Complex.norm_real]
    gcongr with i
    simpa [Real.norm_of_nonneg (hz (c.2 i))] using hK (c.2 i)
  exact (Complex.abs_re_le_norm _).trans h1

omit [DecidableEq X] in
/-- The exponentially weighted real cluster weight is bounded by the
same native envelope, uniformly in every configuration with |K|≤z. -/
theorem clusterReal_weighted_le_envelope (support : P → Finset X) {K z d : P → ℝ}
    (hK : ∀ p, ‖K p‖ ≤ z p) (hz : ∀ p, 0 ≤ z p) (c : Cluster P) :
    ‖clusterReal support K c‖ * Real.exp (∑ i, d (c.2 i)) ≤
      weightedEnvelope support z d c :=
  mul_le_mul_of_nonneg_right (clusterReal_abs_le support hK hz c) (Real.exp_pos _).le

omit [DecidableEq X] in
/-- The unweighted deleted-cluster estimate uses the same envelope
when the penalties are nonnegative. -/
theorem clusterReal_abs_le_envelope (support : P → Finset X) {K z d : P → ℝ}
    (hK : ∀ p, ‖K p‖ ≤ z p) (hz : ∀ p, 0 ≤ z p) (hd : ∀ p, 0 ≤ d p)
    (c : Cluster P) :
    ‖clusterReal support K c‖ ≤ weightedEnvelope support z d c :=
  (le_mul_of_one_le_right (norm_nonneg _)
    (Real.one_le_exp (sum_nonneg fun i _ => hd (c.2 i)))).trans
      (clusterReal_weighted_le_envelope support hK hz c)

def siteEnvelope (support : P → Finset X) (z d : P → ℝ) (x : X) : Cluster P → ℝ :=
  ({c : Cluster P | touches support {x} c} : Set (Cluster P)).indicator (weightedEnvelope support z d)

omit [DecidableEq X] in
theorem siteEnvelope_nonneg (support : P → Finset X) (z d : P → ℝ) (x : X) (c : Cluster P) :
    0 ≤ siteEnvelope support z d x c := by
  classical
  by_cases h : touches support {x} c <;> simp [siteEnvelope,h,weightedEnvelope_nonneg]

omit [DecidableEq X] in
/-- The true per-site weighted cluster bound, by using the exact singleton
test polymer in the existing KP theorem. -/
theorem siteEnvelope_bound (support : P → Finset X) (z d : P → ℝ) {a : P → ℝ}
    (h : KoteckyPreissCondition (supportGraph support)
      (fun p => ‖(z p : ℂ)‖ * Real.exp (d p)) a)
    (single : X → P) (hsingle : ∀ x, support (single x) = {x}) (x : X) :
    Summable (siteEnvelope support z d x) ∧ ∑' c, siteEnvelope support z d x c ≤ a (single x) := by
  have hs (c : Cluster P) (hc : touches support {x} c) :
      ∃ i, c.2 i = single x ∨ (supportGraph support).Adj (single x) (c.2 i) := by
    obtain ⟨i,hi⟩ := hc
    refine ⟨i,?_⟩
    by_cases he : c.2 i = single x
    · exact Or.inl he
    · exact Or.inr ⟨Ne.symm he,fun hdis => hi (by rw [← hsingle x]; exact hdis.symm)⟩
  have hh := h.weighted_cluster_bound (single x) (touches support {x}) hs
  refine ⟨summable_subtype_iff_indicator.mp hh.1,?_⟩
  rw [siteEnvelope,← _root_.tsum_subtype]
  exact hh.2

/-- Source per-site quasilocal majorant: the same summable
exponentially weighted envelope controls every physical configuration. -/
theorem source_site_quasilocal (support : P → Finset X) (diam z : P → ℝ)
    {κ ε : ℝ} (hε : ε ≤ 1) (hz : ∀ p, 0 ≤ z p)
    (hn : ∀ p, (support p).Nonempty) (hs : SiteMajorant support diam z κ ε)
    (single : X → P) (hsingle : ∀ x, support (single x) = {x}) (x : X) :
    Summable (siteEnvelope support z (kpD support diam κ) x) ∧
      (∑' c, siteEnvelope support z (kpD support diam κ) x c) ≤ ε ∧
      ∀ (K : P → ℝ), (∀ p, ‖K p‖ ≤ z p) → ∀ c : Cluster P,
        touches support {x} c →
        ‖clusterReal support K c‖ * Real.exp (∑ i, kpD support diam κ (c.2 i)) ≤
          siteEnvelope support z (kpD support diam κ) x c := by
  have hh := siteEnvelope_bound support z (kpD support diam κ)
    (weighted_kp_of_siteMajorant support diam z hε hz hn hs) single hsingle x
  refine ⟨hh.1,?_,?_⟩
  · simpa [kpA,size,hsingle] using hh.2
  · intro K hK c hc
    rw [siteEnvelope,Set.indicator_of_mem (show c ∈ {c : Cluster P | touches support {x} c} from hc)]
    exact clusterReal_weighted_le_envelope support hK hz c

omit [DecidableEq X] in
/-- Uniform deletion bound for an arbitrary union U of sites, by the
actual per-site bounds. The finite family may be any restriction. -/
theorem deletedLog_abs_le (polymers : Finset P) (support : P → Finset X)
    {K z d a : P → ℝ} (U : Finset X)
    (hK : ∀ p, ‖K p‖ ≤ z p) (hz : ∀ p, 0 ≤ z p) (hd : ∀ p, 0 ≤ d p)
    (h : KoteckyPreissCondition (supportGraph support)
      (fun p => ‖(z p : ℂ)‖ * Real.exp (d p)) a)
    (single : X → P) (hsingle : ∀ x, support (single x) = {x}) :
    ‖deletedLog polymers support K U‖ ≤ ∑ x ∈ U, a (single x) := by
  classical
  let f := ({c : Cluster P | touches support U c} : Set (Cluster P)).indicator
    (clusterOn polymers support K)
  have hdom (c : Cluster P) : ‖f c‖ ≤ ∑ x ∈ U, siteEnvelope support z d x c := by
    by_cases htouch : touches support U c
    · have ht0 := htouch
      obtain ⟨i,hi⟩ := htouch
      obtain ⟨x,hxp,hxU⟩ := Finset.not_disjoint_iff.mp hi
      have htx : touches support {x} c := ⟨i,Finset.not_disjoint_iff.mpr ⟨x,hxp,by simp⟩⟩
      have hh : ‖f c‖ ≤ siteEnvelope support z d x c := by
        rw [show f c = clusterOn polymers support K c from
          Set.indicator_of_mem (show c ∈ {c : Cluster P | touches support U c} from ht0) _,
          siteEnvelope,Set.indicator_of_mem (show c ∈ {c : Cluster P | touches support {x} c} from htx)]
        unfold clusterOn
        by_cases hc : c ∈ clustersIn (polymers : Set P)
        · simpa [hc] using clusterReal_abs_le_envelope support hK hz hd c
        · simp [hc,weightedEnvelope_nonneg]
      exact hh.trans (single_le_sum (f := fun y => siteEnvelope support z d y c)
        (fun y _ => siteEnvelope_nonneg _ _ _ _ _) hxU)
    · simp [f,htouch,sum_nonneg fun x _ => siteEnvelope_nonneg _ _ _ _ _]
  have hs (x : X) := (siteEnvelope_bound support z d h single hsingle x)
  have hsum : Summable (fun c => ∑ x ∈ U, siteEnvelope support z d x c) :=
    by simpa only [Finset.sum_apply] using (summable_sum (s := U) (fun x _ => (hs x).1))
  have hf : Summable (fun c => ‖f c‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom hsum
  calc
    _ ≤ ∑' c, ‖f c‖ := norm_tsum_le_tsum_norm hf
    _ ≤ ∑' c, ∑ x ∈ U, siteEnvelope support z d x c := hf.tsum_le_tsum hdom hsum
    _ = ∑ x ∈ U, ∑' c, siteEnvelope support z d x c :=
      Summable.tsum_finsetSum (fun x _ => (hs x).1)
    _ ≤ _ := sum_le_sum fun x _ => (hs x).2

end TruthMines.Results.YangMills4DMassGap.ForcedGasIsolation
