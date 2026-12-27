module

public import TruthMines.Results.RingSpinMoments.PairProfile
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Smooth real germs in the signed squared radius s. Only the
coordinate and quantities nonzero at zero will be cancelled. -/
@[expose] public noncomputable section
open Filter
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments

namespace Chart


abbrev Ambient := Germ (𝓝 (0:ℝ)) ℝ

def smoothRing : Subring Ambient where
  carrier := {a | ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (f : Ambient) = a}
  zero_mem' := ⟨fun _ => 0,contDiff_const,rfl⟩
  one_mem' := ⟨fun _ => 1,contDiff_const,rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f+g,hf.add hg,rfl⟩
  neg_mem' := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨-f,hf.neg,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f*g,hf.mul hg,rfl⟩

abbrev R := ↥smoothRing

def ofFun (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : R := ⟨f, f, hf, rfl⟩

def scalar : ℝ →+* R where
  toFun a := ofFun (fun _ => a) contDiff_const
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

instance : Algebra ℝ R := scalar.toAlgebra

def signed : R := ofFun id contDiff_id

lemma lift (a : R) : ∃ f : ℝ → ℝ, ∃ hf : ContDiff ℝ ∞ f, ofFun f hf = a := by
  obtain ⟨f,hf,he⟩ := a.property
  exact ⟨f,hf,Subtype.ext he⟩

lemma same {f g : ℝ → ℝ} {hf : ContDiff ℝ ∞ f} {hg : ContDiff ℝ ∞ g} :
    ofFun f hf = ofFun g hg ↔ f =ᶠ[𝓝 0] g :=
  Subtype.ext_iff.trans Germ.coe_eq

def atZero : R →ₐ[ℝ] ℝ where
  toFun a := a.val.liftOn (fun f => f 0) (fun _ _ he => he.eq_of_nhds)
  map_zero' := rfl
  map_one' := rfl
  map_mul' a b := by
    obtain ⟨f,hf,rfl⟩ := lift a
    obtain ⟨g,hg,rfl⟩ := lift b
    rfl
  map_add' a b := by
    obtain ⟨f,hf,rfl⟩ := lift a
    obtain ⟨g,hg,rfl⟩ := lift b
    rfl
  commutes' _ := rfl

@[simp] lemma atZero_ofFun (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    atZero (ofFun f hf) = f 0 := rfl

@[simp] lemma atZero_signed : atZero signed = 0 := rfl

lemma signed_regular : IsRegular signed := by
  apply isLeftRegular_iff_isRegular.mp
  intro a b he
  obtain ⟨f,hf,rfl⟩ := lift a
  obtain ⟨g,hg,rfl⟩ := lift b
  have h : (fun x => x * f x) =ᶠ[𝓝 0] (fun x => x * g x) :=
    Germ.coe_eq.mp (congrArg Subtype.val he)
  have hr : f =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx hne
    exact mul_left_cancel₀ (show x ≠ 0 from hne) hx
  apply same.mpr
  rw [← nhdsNE_sup_pure]
  have hz := tendsto_nhds_unique_of_eventuallyEq
    (hf.continuous.continuousAt.continuousWithinAt (x := 0))
    (hg.continuous.continuousAt.continuousWithinAt (x := 0)) hr
  exact eventually_sup.mpr ⟨hr,eventually_pure.mpr hz⟩

end Chart

end TruthMines.Results.RingSpinMoments
