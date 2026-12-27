module

public import TruthMines.Results.RingSpinMoments.RegularMetric
public import TruthMines.Results.RingSpinMoments.EndCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Substitute half the sum and half the difference of the inverted
squared radii. Identities of germs give precisely the local identities
used in the obstruction. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped ContDiff Topology
open TruthMines.Results.RingSpinMoments.Kelvin
namespace TruthMines.Results.RingSpinMoments

namespace Chart


abbrev Local := Germ (𝓝 (0:Point)) ℂ

def constMap : ℂ →+* Local where
  toFun z := Germ.const z
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl

scoped instance : Algebra ℂ Local := constMap.toAlgebra
scoped instance : Algebra ℝ Local := (constMap.comp Complex.ofRealHom).toAlgebra

def pack : FieldFn →ₐ[ℂ] Local where
  toFun f := f.val
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

lemma near {f g : FieldFn} (h : pack f = pack g) : Near f g :=
  (show f.val =ᶠ[𝓝 0] g.val from Germ.coe_eq.mp h).filter_mono nhdsWithin_le_nhds

def sumRadius (p : Point) : ℝ :=
  (p 0 ^ 2 + p 1 ^ 2 + (p 2 ^ 2 + p 3 ^ 2))/2

def diffRadius (p : Point) : ℝ :=
  (p 0 ^ 2 + p 1 ^ 2 - (p 2 ^ 2 + p 3 ^ 2))/2

lemma sum_smooth : ContDiff ℝ ∞ sumRadius := by unfold sumRadius; fun_prop

lemma diff_smooth : ContDiff ℝ ∞ diffRadius := by unfold diffRadius; fun_prop

@[simp] lemma sum_zero : sumRadius 0 = 0 := by simp [sumRadius]
@[simp] lemma diff_zero : diffRadius 0 = 0 := by simp [diffRadius]

def along : R →ₐ[ℝ] Local where
  toFun a := a.val.liftOn
    (fun f => ((fun p => (f (diffRadius p) : ℂ)) : Local)) (by
      intro f g he
      have ht : Tendsto diffRadius (𝓝 0) (𝓝 0) := by
        simpa using (diff_smooth.continuous.continuousAt (x := 0)).tendsto
      apply Germ.coe_eq.mpr
      filter_upwards [ht.eventually he] with p hp using congrArg Complex.ofReal hp)
  map_zero' := by change ((fun _ : Point => ((0:ℝ):ℂ)) : Local) = 0; simp; rfl
  map_one' := by change ((fun _ : Point => ((1:ℝ):ℂ)) : Local) = 1; simp; rfl
  map_add' a b := by
    obtain ⟨f,hf,rfl⟩ := Chart.lift a
    obtain ⟨g,hg,rfl⟩ := Chart.lift b
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun p => Complex.ofReal_add _ _
  map_mul' a b := by
    obtain ⟨f,hf,rfl⟩ := Chart.lift a
    obtain ⟨g,hg,rfl⟩ := Chart.lift b
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun p => Complex.ofReal_mul _ _
  commutes' _ := rfl

def place : Pol →ₐ[ℝ] Local where
  toRingHom := eval₂RingHom along.toRingHom ((fun p => (sumRadius p : ℂ)) : Local)
  commutes' t := by
    change eval₂ along.toRingHom _ (C (algebraMap ℝ R t)) = _
    rw [eval₂_C]
    rfl

@[simp] lemma place_C (a : R) : place (C a) = along a := eval₂_C _ _

lemma place_X : place X = ((fun p => (sumRadius p : ℂ)) : Local) := eval₂_X _ _

end Chart

end TruthMines.Results.RingSpinMoments
