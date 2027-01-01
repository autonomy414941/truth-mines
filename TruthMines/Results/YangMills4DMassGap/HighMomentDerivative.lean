module

public import TruthMines.Results.YangMills4DMassGap.HighMomentWilsonSlab

/-! # Exact physical energy normalization for the high-moment estimate

The same normalized slab observable is required at the original and
doubled periods, as in §2.2 of the proof note. A common additive energy
normalization cancels in the derivative. The existing actual differentiable
finite Wilson partition functions provide the derivative, not a formal
differentiation of a spectral expansion. -/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.YangMills4DMassGap.HighMoment

open TruthMines.Core.MeasureTheory.GaugeTheory WilsonTransfer WilsonThermal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped InnerProductSpace

noncomputable section

variable {S : Fin 3→ℕ} [∀ j,NeZero (S j)] {N p : ℕ} [NeZero p]
variable [∀ i : Fin 4,NeZero ((Fin.cons p S : Fin 4→ℕ) i)]
local notation "Cfg" => SliceSpace S N

/-- Doubled periodic four-dimensional volume (number of lattice sites). -/
def highMomentVolume (S : Fin 3→ℕ) [∀ j,NeZero (S j)] (p : ℕ) [NeZero p] : ℝ := by
  letI : ∀ i,NeZero ((Fin.cons (2*p) S : Fin 4→ℕ) i) := instNeZeroConsExtent (2*p) S
  exact (Fintype.card (Site4D (Fin.cons (2*p) S)) : ℝ)

theorem highMomentVolume_nonneg (S : Fin 3→ℕ) [∀ j,NeZero (S j)] (p : ℕ) [NeZero p] :
    0≤highMomentVolume S p := by
  unfold highMomentVolume
  exact Nat.cast_nonneg _

/-- Equation (16) for the actual finite-volume derivative, conditional on
the real inserted slab's pointwise interval and its common normalized means
at both periods. The fixed finite-moment root in K_m is retained. -/
theorem wilson_slab_logPurity_derivative {b : ℝ} (hb : 0<b) (w n : ℕ)
    (hp : p=(w+1)*(2*(n+1)))
    (B : C(Cfg×Cfg,ℂ)) (y : Cfg×Cfg→ℝ) (l u shift : ℝ) (hlu : l≤u)
    (hB : ∀ z,B z=(y z:ℂ)*wilsonFreeSlab b w z)
    (hy : ∀ z,y z∈Set.Icc l u)
    (hfirst : ∀ g U V,B (sliceGauge g U,V)=B (U,V))
    (hsecond : ∀ g U V,B (U,sliceGauge g V)=B (U,V))
    (hself : IsSelfAdjoint (physicalWilsonKernel B))
    (hmean : let T := transfer N S hb.le
      let A := physicalWilsonKernel B
      let E := insertedWilsonSlabTransfer (S:=S) (N:=N) b RenyiAngle.slabScore
      3*highMomentVolume S p*(T.mean p (w+1) A).re=(p:ℝ)*(T.mean p 1 E).re+shift)
    (hmean₂ : let T := transfer N S hb.le
      let A := physicalWilsonKernel B
      let E := insertedWilsonSlabTransfer (S:=S) (N:=N) b RenyiAngle.slabScore
      3*highMomentVolume S p*(T.mean (2*p) (w+1) A).re=(p:ℝ)*(T.mean (2*p) 1 E).re+shift) :
    |deriv (RenyiAngle.actualWilsonLogPurity (N:=N) (S:=S) (p:=p)) b| ≤
      3*highMomentVolume S p*(u-l)*highMomentK (2*(n+1))
        (RenyiAngle.actualWilsonLogPurity (N:=N) (S:=S) (p:=p) b) := by
  let T := transfer N S hb.le
  let A := physicalWilsonKernel B
  let E := insertedWilsonSlabTransfer (S:=S) (N:=N) b RenyiAngle.slabScore
  let V := highMomentVolume S p
  have hV : 0≤V := highMomentVolume_nonneg S p
  have hp' : 1<p := by rw [hp]; nlinarith
  have hD := (RenyiAngle.actualWilsonLogPurity_hasDerivAt (N:=N) (S:=S) hb hp').deriv
  have hC := (wilson_slab_even_moment hb.le w n B y l u hlu hB hy hfirst hsecond hself).2.2.2.2
  rw [← hp] at hC
  have hEq : RenyiAngle.insertionContrast T p E =
      6*V*((T.mean p (w+1) A).re-(T.mean (2*p) (w+1) A).re) := by
    unfold RenyiAngle.insertionContrast
    change 3*V*(T.mean p (w+1) A).re=(p:ℝ)*(T.mean p 1 E).re+shift at hmean
    change 3*V*(T.mean (2*p) (w+1) A).re=(p:ℝ)*(T.mean (2*p) 1 E).re+shift at hmean₂
    linear_combination -2*hmean+2*hmean₂
  rw [hD,hEq,RenyiAngle.actualWilsonLogPurity_eq hb.le,abs_mul,
    abs_of_nonneg (mul_nonneg (by norm_num) hV)]
  calc
    _ ≤ 6*V*((u-l)/2*highMomentK (2*(n+1)) (RenyiAngle.logPurity T p)) :=
      mul_le_mul_of_nonneg_left hC (mul_nonneg (by norm_num) hV)
    _ = _ := by ring

end
end TruthMines.Results.YangMills4DMassGap.HighMoment
