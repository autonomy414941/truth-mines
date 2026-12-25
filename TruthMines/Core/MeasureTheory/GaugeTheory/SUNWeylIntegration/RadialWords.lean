module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration.RadialTrace
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration.TraceSpan

/-! # Radial divergence on the trace-polynomial filtration

The product rule together with the exact cross terms extends the radial
identity to every trace polynomial. The finite-dimensional restriction is
an identity of linear operators, not just an equality of their averages.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Finset MeasureTheory
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration

variable {N : ℕ}

/-- The actual first torus derivative on a trace word. -/
def torusWordPrime (a : Fin N) : List ℤ → C(Torus N,ℂ)
  | [] => 0
  | m::l => torusPrime a m * torusRestrict N (traceWord N l) +
      torusRestrict N (tracePower m) * torusWordPrime a l

/-- The actual second torus derivative on a trace word. -/
def torusWordSecond (a : Fin N) : List ℤ → C(Torus N,ℂ)
  | [] => 0
  | m::l => (torusSecond a m * torusRestrict N (traceWord N l) +
      torusPrime a m * torusWordPrime a l) +
      (torusPrime a m * torusWordPrime a l +
        torusRestrict N (tracePower m) * torusWordSecond a l)

theorem torusWordPrime_spec (hN : 0 < N) (a : Fin N) (l : List ℤ) :
    Along (phaseMotion hN a) (torusRestrict N (traceWord N l)) (torusWordPrime a l) := by
  induction l with
  | nil => simpa only [traceWord_nil,map_one,torusWordPrime,ContinuousMap.const_one] using (Along.const (γ := phaseMotion hN a) 1)
  | cons m l ih =>
    simpa only [traceWord_cons,map_mul,torusWordPrime] using (torusPrime_spec hN a m).mul ih

theorem torusWordSecond_spec (hN : 0 < N) (a : Fin N) (l : List ℤ) :
    Along (phaseMotion hN a) (torusWordPrime a l) (torusWordSecond a l) := by
  induction l with
  | nil => exact Along.zero
  | cons m l ih =>
    exact ((torusSecond_spec hN a m).mul (torusWordPrime_spec hN a l)).add
      ((torusPrime_spec hN a m).mul ih)

theorem sum_torusWordCross (hN : 0 < N) (m : ℤ) (l : List ℤ) :
    (∑ a : Fin N, torusPrime a m * torusWordPrime a l) =
      torusRestrict N (wordCross N m l) := by
  induction l with
  | nil => simp [torusWordPrime]
  | cons n l ih =>
    calc
      _ = ∑ a : Fin N,
          (torusPrime a m * torusPrime a n * torusRestrict N (traceWord N l) +
          torusRestrict N (tracePower n) * (torusPrime a m * torusWordPrime a l)) := by
        apply Finset.sum_congr rfl
        intro a _
        dsimp [torusWordPrime]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          sum_torusPrime_mul hN, ih, wordCross_cons hN, map_add,map_mul,map_mul]

/-- The exact global radial divergence formula on all trace words. -/
theorem radial_word (hN : 0 < N) (l : List ℤ) :
    weylWeight N * torusRestrict N (wordLaplace N l) =
      ∑ a : Fin N, (weightPrime a * torusWordPrime a l +
        weylWeight N * torusWordSecond a l) := by
  induction l with
  | nil => simp [torusWordPrime,torusWordSecond]
  | cons m l ih =>
    let p := torusRestrict N (tracePower m)
    let q := torusRestrict N (traceWord N l)
    let w := weylWeight N
    calc
      _ = (w * torusRestrict N (traceLaplace N m))*q +
          2*w*torusRestrict N (wordCross N m l) +
          p*(w*torusRestrict N (wordLaplace N l)) := by
        simp only [wordLaplace_cons hN, map_add,map_mul,map_ofNat,p,q,w]
        ring
      _ = (∑ a : Fin N, (weightPrime a * torusPrime a m + w*torusSecond a m))*q +
          2*w*(∑ a : Fin N, torusPrime a m * torusWordPrime a l) +
          p*(∑ a : Fin N, (weightPrime a * torusWordPrime a l + w*torusWordSecond a l)) := by
        rw [show w = weylWeight N from rfl,radial_trace hN,← sum_torusWordCross hN,ih]
      _ = _ := by
        rw [Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,
          ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a _
        dsimp [torusWordPrime,torusWordSecond,p,q,w]
        ring

theorem traceSpan_le_torusC2 (hN : 0 < N) (d : ℕ) :
    traceSpan N d ≤ (flowC2 (phaseMotion hN)).comap (torusRestrict N).toLinearMap := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,_,rfl⟩
  exact fun a => ⟨torusWordPrime a l,torusWordSecond a l,
    torusWordPrime_spec hN a l,torusWordSecond_spec hN a l⟩

/-- Torus restriction maps trace polynomials into the actual C² domain. -/
def torusSpanC2 (hN : 0 < N) (d : ℕ) :
    traceSpan N d →ₗ[ℂ] flowC2 (phaseMotion hN) :=
  ((torusRestrict N).toLinearMap.comp (traceSpan N d).subtype).codRestrict _
    (fun f => traceSpan_le_torusC2 hN d f.prop)

private def torusDivergence (hN : 0 < N) :
    flowC2 (phaseMotion hN) →ₗ[ℂ] C(Torus N,ℂ) where
  toFun f := ∑ a : Fin N, (weightPrime a * firstAlong (phaseMotion hN) f a +
    weylWeight N * secondAlong (phaseMotion hN) f a)
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [firstAlong_eq _ (phaseMotion_zero hN) _ a
        ((firstAlong_spec _ f a).add (firstAlong_spec _ g a)),
      secondAlong_eq _ (phaseMotion_zero hN) _ a
        ((firstAlong_spec _ f a).add (firstAlong_spec _ g a))
        ((secondAlong_spec _ f a).add (secondAlong_spec _ g a))]
    ring
  map_smul' c f := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [firstAlong_eq _ (phaseMotion_zero hN) _ a ((firstAlong_spec _ f a).smul c),
      secondAlong_eq _ (phaseMotion_zero hN) _ a ((firstAlong_spec _ f a).smul c)
        ((secondAlong_spec _ f a).smul c)]
    ext t
    simp only [ContinuousMap.smul_apply,ContinuousMap.mul_apply,ContinuousMap.add_apply,smul_eq_mul]
    ring

private def weightedRestriction (N : ℕ) :
    C(SUN N,ℂ) →ₗ[ℂ] C(Torus N,ℂ) where
  toFun f := weylWeight N * torusRestrict N f
  map_add' f g := by rw [map_add,mul_add]
  map_smul' c f := by
    rw [map_smul,RingHom.id_apply,mul_smul_comm]

/-- Radial divergence on the finite-dimensional Casimir-invariant
trace-polynomial subspace. -/
theorem radial_span (hN : 0 < N) (d : ℕ) (f : traceSpan N d) :
    weylWeight N * torusRestrict N (spanLaplace hN d f).val =
      ∑ a : Fin N, (weightPrime a * firstAlong (phaseMotion hN) (torusSpanC2 hN d f) a +
        weylWeight N * secondAlong (phaseMotion hN) (torusSpanC2 hN d f) a) := by
  let L := (weightedRestriction N).comp ((traceSpan N d).subtype.comp (spanLaplace hN d))
  let R := (torusDivergence hN).comp (torusSpanC2 hN d)
  have hle : traceSpan N d ≤ (LinearMap.ker (L-R)).map (traceSpan N d).subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,hl,rfl⟩
    let x : traceSpan N d := ⟨traceWord N l,traceWord_mem_traceSpan l hl⟩
    refine ⟨x,?_,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.sub_apply,sub_eq_zero]
    change weylWeight N * torusRestrict N (spanLaplace hN d x).val =
      ∑ a : Fin N, (weightPrime a * firstAlong (phaseMotion hN) (torusSpanC2 hN d x) a +
        weylWeight N * secondAlong (phaseMotion hN) (torusSpanC2 hN d x) a)
    have hfirst (a : Fin N) :
        firstAlong (phaseMotion hN) (torusSpanC2 hN d x) a = torusWordPrime a l :=
      firstAlong_eq _ (phaseMotion_zero hN) _ a (torusWordPrime_spec hN a l)
    have hsecond (a : Fin N) :
        secondAlong (phaseMotion hN) (torusSpanC2 hN d x) a = torusWordSecond a l :=
      secondAlong_eq _ (phaseMotion_zero hN) _ a (torusWordPrime_spec hN a l)
        (torusWordSecond_spec hN a l)
    simp_rw [hfirst,hsecond]
    rw [show (spanLaplace hN d x).val = wordLaplace N l from spanLaplace_apply_word hN l hl]
    exact radial_word hN l
  obtain ⟨x,hx,he⟩ := hle f.prop
  have hx' : x = f := Subtype.ext he
  have h := LinearMap.mem_ker.mp (hx' ▸ hx)
  change L f - R f = 0 at h
  exact sub_eq_zero.mp h

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration
