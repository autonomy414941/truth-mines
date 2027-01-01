module

public import TruthMines.Results.YangMills4DMassGap.HighMomentHilbertSchmidt
public import TruthMines.Results.YangMills4DMassGap.RenyiAngleActualWilson

/-! # The noncommuting high-moment slab bound on the actual Wilson transfer

The unmarked slab is the actual Haar-integrated Wilson kernel power.
The inserted slab is any continuous, endpoint-invariant self-adjoint kernel
satisfying the source's conditional mean interval. Identification of its
two normalized energy means is explicitly required for the coupling
derivative bound; construction of a small interval is not assumed proved.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.YangMills4DMassGap.HighMoment

open TruthMines.Core.MeasureTheory.GaugeTheory WilsonTransfer WilsonThermal
open TruthMines.Core.MeasureTheory.GaugeTheory.ContinuousSlabIntegralKernel
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open _root_.MeasureTheory Filter
open scoped InnerProductSpace ENNReal

noncomputable section

variable {S : Fin 3→ℕ} [∀ j,NeZero (S j)] {N : ℕ}
local notation "Cfg" => SliceSpace S N
local notation "G" => gaugeFixed (S:=S) (N:=N)
local notation "ν" => sunProductHaar N (SliceLink S)
local notation "Gg" => SliceGaugeGroup (S:=S) (N:=N)

private theorem secondGauge {K : C(Cfg×Cfg,ℂ)} (U V : Cfg) (g : Gg) :
    gaussKernel K (U,sliceGauge g V)=gaussKernel K (U,V) := by
  let e := leftRightMulPiEquiv (fun _ : Site4D (sliceLengths S)=>(1:SUN N)) g
  let μ := vertexHaar S N
  have he : MeasurePreserving e μ μ := measurePreserving_leftRightMulPiEquiv _ _
  have heq (h : Gg) : e h=h*g := by
    funext i
    change 1*h i*g i=h i*g i
    rw [one_mul]
  let eP := (MeasurableEquiv.refl Gg).prodCongr e
  have hp : MeasurePreserving eP (μ.prod μ) (μ.prod μ) :=
    (MeasurePreserving.id μ).prod he
  have hInt := hp.integral_comp' (fun z : Gg×Gg=>K (sliceGauge z.1 U,sliceGauge z.2 V))
  rw [gaussKernel_apply,gaussKernel_apply,← hInt]
  apply integral_congr_ae
  exact Eventually.of_forall fun z=>by
    change K (sliceGauge z.1 U,sliceGauge z.2 (sliceGauge g V)) =
      K (sliceGauge z.1 U,sliceGauge (e z.2) V)
    rw [heq,sliceGauge_mul]

/-- The actual unmarked one-step physical kernel. -/
def wilsonFreeKernel (b : ℝ) : C(Cfg×Cfg,ℂ) := projectedWilsonSlabKernel b 1

theorem wilsonFreeKernel_secondGauge (b : ℝ) (U V : Cfg) (g : Gg) :
    wilsonFreeKernel (S:=S) (N:=N) b (U,sliceGauge g V)=wilsonFreeKernel b (U,V) :=
  secondGauge U V g

theorem wilsonFreeKernel_nonnegative (b : ℝ) :
    NonnegativeKernel (wilsonFreeKernel (S:=S) (N:=N) b) := by
  rintro ⟨U,V⟩
  have he : wilsonFreeKernel b (U,V) =
      ((∫ W:Gg,slabWilsonWeight b U V W ∂vertexHaar S N):ℝ) := by
    unfold wilsonFreeKernel
    rw [projectedWilsonSlabKernel_eq_integral _ _ (fun _ _ _=>rfl),← integral_complex_ofReal]
    simp
  rw [he,Complex.ofReal_re]
  exact ⟨rfl,integral_nonneg fun W=> (Real.exp_pos _).le⟩

/-- Representation of a genuinely projected continuous Wilson kernel on the
Gauss-fixed Hilbert subspace. -/
theorem physical_kernel_represents (K : C(Cfg×Cfg,ℂ))
    (hK : ∀ g U V,K (sliceGauge g U,V)=K (U,V)) :
    Represents ν G (physicalWilsonKernel K) K := by
  intro f
  exact physicalWilsonKernel_toLp K hK f

/-- Endpoint invariance places the actual Riesz representer in the
Gauss-fixed space, rather than assuming an abstract trace equality. -/
theorem physical_kernel_rows (K : C(Cfg×Cfg,ℂ))
    (hK : ∀ g U V,K (U,sliceGauge g V)=K (U,V)) :
    RowsIn ν G K := by
  intro x
  apply sliceToLp_mem_gaugeFixed_of_invariant
  intro g y
  change star (K (x,sliceGauge g y))=star (K (x,y))
  rw [hK]

theorem physical_kernel_power_rows (K : C(Cfg×Cfg,ℂ))
    (hK : ∀ g U V,K (U,sliceGauge g V)=K (U,V)) (n : ℕ) :
    RowsIn ν G (kernelPower ν K n) :=
  physical_kernel_rows _ fun g U V=>kernelPower_rightInvariant ν K (sliceGauge g) (hK g) n U V

/-- Width w+1 unmarked slab, using real integrated intermediate slices. -/
def wilsonFreeSlab (b : ℝ) (w : ℕ) : C(Cfg×Cfg,ℂ) :=
  kernelPower ν (wilsonFreeKernel b) w

theorem wilsonFreeSlab_represents {b : ℝ} (hb : 0≤b) (w : ℕ) :
    Represents ν G ((transfer N S hb).op^(w+1)) (wilsonFreeSlab b w) := by
  apply represents_power
  rw [op_eq N S hb,← RenyiAngle.inserted_unit_transfer (S:=S) (N:=N) hb]
  exact physical_kernel_represents _ (fun g U V=>projectedWilsonSlabKernel_firstGauge b 1 U V g)

private theorem wilsonFreeSlab_secondGauge (b : ℝ) (w : ℕ) (g : Gg) (U V : Cfg) :
    wilsonFreeSlab b w (U,sliceGauge g V)=wilsonFreeSlab b w (U,V) :=
  kernelPower_rightInvariant ν (wilsonFreeKernel b) (sliceGauge g)
    (fun U V=>wilsonFreeKernel_secondGauge b U V g) w U V

/-- The conditional-mean interval of a reflected slab gives the exact
pointwise kernel domination with midpoint and half-width. Equation (13)
then yields (14) and the two-period contrast (16) at any even moment. -/
set_option maxHeartbeats 1000000 in
theorem wilson_slab_even_moment {b : ℝ} (hb : 0≤b) (w n : ℕ)
    (B : C(Cfg×Cfg,ℂ)) (y : Cfg×Cfg→ℝ) (l u : ℝ) (hlu : l≤u)
    (hB : ∀ z,B z=(y z:ℂ)*wilsonFreeSlab b w z)
    (hy : ∀ z,y z∈Set.Icc l u)
    (hfirst : ∀ g U V,B (sliceGauge g U,V)=B (U,V))
    (hsecond : ∀ g U V,B (U,sliceGauge g V)=B (U,V))
    (hself : IsSelfAdjoint (physicalWilsonKernel B)) :
    let T := transfer N S hb
    let A := physicalWilsonKernel B
    let p := (w+1)*(2*(n+1))
    let c := (l+u)/2
    let R := (u-l)/2
    let J := midpointInsertion T (w+1) A c
    HasSum (fun i=>(⟪T.basis i,((operatorAbsolute J)^(2*(n+1))) (T.basis i)⟫_ℂ).re)
      (∑' i,‖(J^(n+1)) (T.basis i)‖^2) ∧
    (∑' i,‖(J^(n+1)) (T.basis i)‖^2)≤R^(2*(n+1))*T.Z p ∧
    Summable (fun i=>T.mass p i*|slabDiagonal T (w+1) A i-c|^(2*(n+1))) ∧
    (∑' i,T.mass p i*|slabDiagonal T (w+1) A i-c|^(2*(n+1)))≤R^(2*(n+1)) ∧
    |(T.mean p (w+1) A).re-(T.mean (2*p) (w+1) A).re|≤
      R*highMomentK (2*(n+1)) (RenyiAngle.logPurity T p) := by
  let T := transfer N S hb
  let A := physicalWilsonKernel B
  let p := (w+1)*(2*(n+1))
  let c := (l+u)/2
  let R := (u-l)/2
  let J := midpointInsertion T (w+1) A c
  let K := wilsonFreeSlab (S:=S) (N:=N) b w
  let L := B-(c:ℂ) • K
  have hR : 0≤R := by dsimp [R]; linarith
  have hK : NonnegativeKernel K := kernelPower_nonnegative ν (wilsonFreeKernel_nonnegative (S:=S) (N:=N) b) w
  have hdom (z : Cfg×Cfg) : ‖L z‖≤R*(K z).re := by
    have hz : ‖K z‖=(K z).re := by
      nth_rw 1 [(hK z).1]
      rw [Complex.norm_real,Real.norm_of_nonneg (hK z).2]
    have hscore : |y z-c|≤R := by
      apply abs_le.mpr
      dsimp [c,R]
      exact ⟨by linarith [(hy z).1],by linarith [(hy z).2]⟩
    change ‖B z-(c:ℂ)*K z‖≤_
    have he : B z=(y z:ℂ)*K z := hB z
    rw [he,← sub_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,hz]
    exact mul_le_mul_of_nonneg_right hscore (hK z).2
  have hKrep : Represents ν G (T.op^(w+1)) K := wilsonFreeSlab_represents hb w
  have hBrep : Represents ν G A B := physical_kernel_represents B hfirst
  have hLrep : Represents ν G J L := by
    intro f
    simp only [J,midpointInsertion,sub_apply,smul_apply,Submodule.coe_sub,Submodule.coe_smul,L,map_sub,map_smul]
    rw [hBrep f,hKrep f]
  have hJ : IsSelfAdjoint J := by
    have hA : IsSelfAdjoint A := hself
    have hc : IsSelfAdjoint (c:ℂ) := by simp [IsSelfAdjoint,Complex.star_def]
    exact hA.sub (hc.smul (T.positive.isSelfAdjoint.pow (w+1)))
  have hKsec : ∀ g U V,K (U,sliceGauge g V)=K (U,V) :=
    wilsonFreeSlab_secondGauge b w
  have hKr := physical_kernel_power_rows K hKsec n
  have hLr := physical_kernel_power_rows L (fun g U V=>by
    change B (U,sliceGauge g V)-(c:ℂ)*K (U,sliceGauge g V)=B (U,V)-(c:ℂ)*K (U,V)
    rw [hsecond,hKsec]) n
  obtain ⟨hSumm,hTrace,hAbs⟩ := even_kernel_trace_bound ν G T (w+1) n (by omega)
    J hJ K L hKrep hLrep hKr hLr R hR hK hdom
  obtain ⟨hMS,hM⟩ := slabDiagonal_even_moment T (w+1) (n+1) (by omega) (by omega)
    A c R hR hJ hSumm hTrace
  exact ⟨hAbs,hTrace,hMS,hM,slabContrast_highMoment T (p:=p) (w:=w+1)
    (m:=2*(n+1)) (by dsimp [p]; nlinarith [Nat.zero_le (w*n)]) (by omega) A c R hR hMS hM⟩

end
end TruthMines.Results.YangMills4DMassGap.HighMoment

