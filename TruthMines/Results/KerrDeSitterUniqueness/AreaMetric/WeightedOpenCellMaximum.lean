module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WeightedRodMaximum
import Mathlib.Tactic

/-! # A positive-part current on an arbitrary open comparison cell.
The cell may have a nonsmooth boundary or a cut locus. A strict bound on its
frontier makes the actual current locally zero there. Consequently the
rectangular flux theorem applies without any regularity of the frontier. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Matrix BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

theorem positive_part_current_smooth {μ B:ℝ}{w q:Plane→ℝ}{p:Plane}
    (hw:ContDiffAt ℝ 1 w p)(hq:ContDiffAt ℝ 2 q p)(i:Fin 2):
    ContDiffAt ℝ 1 (positivePartCurrent μ B w q i) p := by
  have cw:ContDiffAt ℝ 1 (conformalWeights μ i) p:=by
    fin_cases i <;> exact contDiffAt_const
  have E:ContDiffAt ℝ 1 (fun x=>expNegInvGlue (q x-B)) p:=
    (expNegInvGlue.contDiff (n:=1)).contDiffAt.comp p ((hq.of_le (by norm_num)).sub contDiffAt_const)
  exact (((cw.mul hw).mul (directional_contDiffAt (n:=1) (directions i) hq)).mul E)

theorem weighted_positive_part_on_cell {μ B a b c d:ℝ}(ab:a<b)(cd:c<d)
    {cell:Set Plane}(co:IsOpen cell){w q:Plane→ℝ}
    (qreg:∀p∈orbitRect a b c d∩closure cell,ContDiffAt ℝ 2 q p)
    (frontier_lt:∀p∈orbitRect a b c d,p∈closure cell→p∉cell→q p<B)
    (wreg:∀p∈orbitRect a b c d∩closure cell,ContDiffAt ℝ 1 w p)
    (wzero:∀p∈orbitRect a b c d∩cell,p.1=a∨p.1=b∨p.2=c∨p.2=d→w p=0)
    (wpos:∀p∈Ioo a b×ˢIoo c d,0<w p)
    (pde:∀p∈Ioo a b×ˢIoo c d∩cell,B<q p→0<conformalDiv μ w q p):
    ∀p∈orbitRect a b c d∩cell,q p≤B := by
  classical
  let Ω:=Ioo a b×ˢIoo c d
  let D:=orbitRect a b c d
  let J:=fun i:Fin 2=>fun p:Plane=>if p∈cell then positivePartCurrent μ B w q i p else 0
  have sub:Ω⊆D:=Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have Jin(i:Fin 2)(p:Plane)(hp:p∈cell):
      J i=ᶠ[𝓝 p] positivePartCurrent μ B w q i:=by
    filter_upwards [co.mem_nhds hp] with z hz
    simp [J,hz]
  have Jout(i:Fin 2)(p:Plane)(hp:p∈D)(hc:p∉cell):J i=ᶠ[𝓝 p] fun _=>0:=by
    by_cases cl:p∈closure cell
    · have qlt:q p<B:=frontier_lt p hp cl hc
      have ev:∀ᶠ z in 𝓝 p,q z<B:=(qreg p ⟨hp,cl⟩).continuousAt.tendsto.eventually (Iio_mem_nhds qlt)
      filter_upwards [ev] with z hz
      unfold J
      split
      · unfold positivePartCurrent
        rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hz.le),mul_zero]
      · rfl
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds cl] with z hz
      have H:z∉cell:=fun h=>hz (subset_closure h)
      simp [J,H]
  have Jr(i:Fin 2)(p:Plane)(hp:p∈D):ContDiffAt ℝ 1 (J i) p:=by
    by_cases hc:p∈cell
    · exact (positive_part_current_smooth (wreg p ⟨hp,subset_closure hc⟩) (qreg p ⟨hp,subset_closure hc⟩) i).congr_of_eventuallyEq (Jin i p hc)
    · exact contDiffAt_const.congr_of_eventuallyEq (Jout i p hp hc)
  have reg(i:Fin 2):ContDiffOn ℝ 1 (fun p=>1*J i p) Ω:=by
    simp only [one_mul]
    exact fun p hp=>(Jr i p (sub hp)).contDiffWithinAt
  have Jzero(i:Fin 2)(p:Plane)(hp:p∈D)(he:p.1=a∨p.1=b∨p.2=c∨p.2=d):J i p=0:=by
    by_cases hc:p∈cell
    · simp [J,hc,positivePartCurrent,wzero p ⟨hp,hc⟩ he]
    · simp [J,hc]
  have xzero(y:ℝ)(hy:y∈Icc c d):J 0 (a,y)=0∧J 0 (b,y)=0:=
    ⟨Jzero 0 _ ⟨⟨le_rfl,ab.le⟩,hy⟩ (Or.inl rfl),Jzero 0 _ ⟨⟨ab.le,le_rfl⟩,hy⟩ (Or.inr (Or.inl rfl))⟩
  have yzero(x:ℝ)(hx:x∈Icc a b):J 1 (x,c)=0∧J 1 (x,d)=0:=
    ⟨Jzero 1 _ ⟨hx,⟨le_rfl,cd.le⟩⟩ (Or.inr (Or.inr (Or.inl rfl))),
      Jzero 1 _ ⟨hx,⟨cd.le,le_rfl⟩⟩ (Or.inr (Or.inr (Or.inr rfl)))⟩
  have der(z:ℝ):0≤deriv expNegInvGlue z:=expNegInvGlue.monotone.deriv_nonneg
  have dot(p:Plane):0≤conformalDot μ q q p:=by
    unfold conformalDot
    exact add_nonneg (mul_nonneg (sq_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have Xin(p:Plane)(hp:p∈Ω)(hc:p∈cell):
      weightedDivergence directions (fun _ _=>1) J p=
        conformalDiv μ w q p*expNegInvGlue (q p-B)+w p*conformalDot μ q q p*deriv expNegInvGlue (q p-B):=by
    have E:weightedDivergence directions (fun _ _=>1) J p=
        weightedDivergence directions (fun _ _=>1) (positivePartCurrent μ B w q) p:=by
      unfold weightedDivergence
      simp only [one_smul]
      apply Finset.sum_congr rfl
      intro i _
      exact directional_congr _ (Jin i p hc)
    rw [E,positivePart_divergence ((wreg p ⟨sub hp,subset_closure hc⟩).differentiableAt (by norm_num)) (qreg p ⟨sub hp,subset_closure hc⟩)]
  have Xout(p:Plane)(hp:p∈Ω)(hc:p∉cell):weightedDivergence directions (fun _ _=>1) J p=0:=by
    unfold weightedDivergence
    simp only [one_smul]
    apply Finset.sum_eq_zero
    intro i _
    rw [directional_congr _ (Jout i p (sub hp) hc),directional_const]
  have nn:∀p∈Ω,0≤weightedDivergence directions (fun _ _=>1) J p:=by
    intro p hp
    by_cases hc:p∈cell
    · rw [Xin p hp hc]
      have A:0≤conformalDiv μ w q p*expNegInvGlue (q p-B):=by
        by_cases h:q p≤B
        · rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr h),mul_zero]
        · exact mul_nonneg (pde p ⟨hp,hc⟩ (lt_of_not_ge h)).le (expNegInvGlue.nonneg _)
      exact add_nonneg A (mul_nonneg (mul_nonneg (wpos p hp).le (dot p)) (der _))
    · rw [Xout p hp hc]
  have z:=nonneg_weightedDivergence_eq_zero_of_shrunkFlux_tendsto_zero
    (reg 0) (reg 1) nn (zero_normal_trace_collar_flux ab cd Jr xzero yzero)
  have upper:∀p∈Ω∩cell,q p≤B:=by
    intro p hp
    by_contra! h
    have A:0<conformalDiv μ w q p*expNegInvGlue (q p-B):=
      mul_pos (pde p hp h) (expNegInvGlue.pos_of_pos (sub_pos.mpr h))
    have V:=z p hp.1
    rw [Xin p hp.1 hp.2] at V
    have N:=mul_nonneg (mul_nonneg (wpos p hp.1).le (dot p)) (der (q p-B))
    linarith only [A,N,V]
  have dense:D⊆closure Ω:=by
    simp [D,Ω,orbitRect,closure_prod_eq,closure_Ioo ab.ne,closure_Ioo cd.ne,Subset.rfl]
  intro p hp
  letI:NeBot (𝓝[Ω] p):=mem_closure_iff_nhdsWithin_neBot.mp (dense hp.1)
  have E:∀ᶠ z in 𝓝[Ω] p,q z≤B:=by
    have C:∀ᶠ z in 𝓝 p,z∈cell:=co.mem_nhds hp.2
    filter_upwards [self_mem_nhdsWithin,C.filter_mono nhdsWithin_le_nhds] with z hz hc
    exact upper z ⟨hz,hc⟩
  exact le_of_tendsto ((qreg p ⟨hp.1,subset_closure hp.2⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) E

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
