/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingHorizonInput
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! The factored perturbation estimate along the actual toroidal
transport. Only the specified inner C² cutoff is used for the
mean-value step; the outer compact region uses C¹ comparison. -/

@[expose] public noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace TruthMines.Results.BlackRingRigidity.RingComparison
open TruthMines.Results.BlackRingRigidity.RingModel
open TruthMines.Results.BlackRingRigidity.Toroidal
open TruthMines.Results.MyersPerryRigidity.Comparison (Data Full state full)

variable {ν : ℝ}

theorem transport_rate (hν : 0<ν) {g : MetricField} {U : Set E}
    (h : StationaryVacuum ν g U) {f : Data→ℝ}
    (hf : ContDiffOn ℝ ∞ f (good ν)) {x : E} (hx : x∈levelDomain ν)
    {t : ℝ} (ht : 1≤t) (htb : ν*t<1) (X : E) :
    HasDerivAt (fun s=>f (state g (bandTransport ν s x) X))
      (rate ν f (bandTransport ν t x) X (full g (bandTransport ν t x))) t := by
  let y := bandTransport ν t x
  have hv : validLevel ν t := ⟨zero_lt_one.trans_le ht,htb⟩
  have hy : rho ν y=t := bandTransport_level hν hv x ((levelDomain_iff hν x).mp hx)
  have hy1 : 1≤rho ν y := by rwa [hy]
  have hd := transport_hasDerivAt hν hv hx
  have hs : ContDiffOn ℝ ∞ (fun z=>state g z X) U :=
    (contDiffOn_id.prodMk contDiffOn_const).prodMk (cd_jet h)
  have hc := ((ContDiffAt.comp (g := f) (f := fun z => state g z X) y
    (hf.contDiffAt ((good_open ν).mem_nhds (valid hν h hy1 X)))
    (hs.contDiffAt (h.domain.mem_nhds (h.covers _ hy1)))).differentiableAt (by simp)).hasFDerivAt
  rw [rate_eq hν h hf hy1 X]
  exact hc.comp_hasDerivAt t hd

theorem transport_shell {b : ℝ} (hν : 0<ν) (hbl : ν*b<1) {x X : E}
    (hx : (x,X)∈shell ν b) {t : ℝ} (ht : 1≤t) (htb : t≤b) :
    (bandTransport ν t x,X)∈shell ν b := by
  have hv : validLevel ν t := ⟨zero_lt_one.trans_le ht,
    (mul_le_mul_of_nonneg_left htb hν.le).trans_lt hbl⟩
  have hL : x∈levelDomain ν := shell_levelDomain hν hbl (z := (x, X)) hx
  have hy := bandTransport_level hν hv x ((levelDomain_iff hν x).mp hL)
  rcases hx with ⟨⟨hx₀, _, _⟩, hX⟩
  exact ⟨⟨(bandTransport_time ν t x).trans hx₀, by rwa [hy], by rwa [hy]⟩, hX⟩

theorem factored_inner_error {b : ℝ} (hν : 0<ν) (hb : 0≤b) (hbl : ν*b<1)
    (hbc : b≤4/(1+ν)^2) (hb₂ : b≤2/(1+ν))
    {g₀ : MetricField} {U₀ : Set E} (h₀ : StationaryVacuum ν g₀ U₀)
    {f : Data→ℝ} (hf : ContDiffOn ℝ ∞ f (good ν)) {δ : ℝ} (hδ : 0<δ) :
    ∃ ε : ℝ,0<ε ∧ ∀ g U,StationaryVacuum ν g U→Close ν g g₀ ε→
      ∀ x X,(x,X)∈shell ν b→1<rho ν x→
      f (state g (bandTransport ν 1 x) X)=f (state g₀ (bandTransport ν 1 x) X)→
      |f (state g x X)-f (state g₀ x X)|<(rho ν x-1)*δ := by
  obtain ⟨ε,hε,hA⟩ := uniform_rate hν hb hbl hbc hb₂ h₀ hf hδ
  refine ⟨ε,hε,fun g U h hc x X hx hr he=>?_⟩
  let φ := fun t=>f (state g (bandTransport ν t x) X)-f (state g₀ (bandTransport ν t x) X)
  let ψ := fun t=>rate ν f (bandTransport ν t x) X (full g (bandTransport ν t x))-
    rate ν f (bandTransport ν t x) X (full g₀ (bandTransport ν t x))
  have hL := shell_levelDomain hν hbl hx
  have hd (t : ℝ) (ht : t∈Icc 1 (rho ν x)) : HasDerivAt φ (ψ t) t := by
    have htb : ν*t<1 := (mul_le_mul_of_nonneg_left
      (ht.2.trans hx.1.2.2) hν.le).trans_lt hbl
    exact (transport_rate hν h hf hL ht.1 htb X).fun_sub
      (transport_rate hν h₀ hf hL ht.1 htb X)
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope φ ψ hr
    (fun t ht=>(hd t ht).continuousAt.continuousWithinAt)
    (fun t ht=>hd t (Ioo_subset_Icc_self ht))
  have hb' : t≤b := ht.2.le.trans hx.1.2.2
  have hl : |ψ t|<δ := hA g U h hc _ _ (transport_shell hν hbl hx ht.1.le hb')
  have hz : φ 1=0 := sub_eq_zero.mpr he
  rw [ht',hz,sub_zero,abs_div,abs_of_pos (sub_pos.mpr hr)] at hl
  have hbnd := (div_lt_iff₀ (sub_pos.mpr hr)).mp hl
  unfold φ at hbnd
  rw [bandTransport_identity hν x ((levelDomain_iff hν x).mp hL)] at hbnd
  simpa only [mul_comm] using hbnd

theorem factored_error {b b₀ : ℝ} (hν : 0<ν) (hb₀ : 1<b₀)
    (hsmall : b₀≤b) (hbl : ν*b<1) (hbc : b≤4/(1+ν)^2) (hb₂ : b₀≤2/(1+ν))
    {g₀ : MetricField} {U₀ : Set E} (h₀ : StationaryVacuum ν g₀ U₀)
    {f : Data→ℝ} (hf : ContDiffOn ℝ ∞ f (good ν)) {δ : ℝ} (hδ : 0<δ) :
    ∃ ε : ℝ,0<ε ∧ ∀ g U,StationaryVacuum ν g U→Close ν g g₀ ε→
      ∀ x X,(x,X)∈shell ν b→1<rho ν x→
      f (state g (bandTransport ν 1 x) X)=f (state g₀ (bandTransport ν 1 x) X)→
      |f (state g x X)-f (state g₀ x X)|<(rho ν x-1)*δ := by
  obtain ⟨a,ha,hA⟩ := factored_inner_error hν (zero_lt_one.trans hb₀).le
    ((mul_le_mul_of_nonneg_left hsmall hν.le).trans_lt hbl) (hsmall.trans hbc)
    hb₂ h₀ hf hδ
  obtain ⟨c,hc,hC⟩ := uniform_value hν (zero_lt_one.trans (hb₀.trans_le hsmall)).le
    hbl hbc h₀ hf (mul_pos (sub_pos.mpr hb₀) hδ)
  refine ⟨min a c,lt_min ha hc,fun g U h hclose x X hx hr he=>?_⟩
  rcases le_or_gt (rho ν x) b₀ with hi|hi
  · exact hA g U h (close_mono (min_le_left _ _) hclose) x X
      ⟨⟨hx.1.1,hx.1.2.1,hi⟩,hx.2⟩ hr he
  · exact (hC g U h (close_mono (min_le_right _ _) hclose) x X hx).trans
      (mul_lt_mul_of_pos_right (sub_lt_sub_right hi 1) hδ)

end TruthMines.Results.BlackRingRigidity.RingComparison
