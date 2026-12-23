module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GodementRow
public import Mathlib.MeasureTheory.Measure.Haar.Unique
/-! # Elementary real-coordinate identity behind the Baxter exchange

The two-sided exponential potential is invariant under a reflection of the
logarithmic coordinate. This changes the sign of a complex Mellin tilt.
The boundary row with no second exponential instead gives a real gamma
factor. Both statements refer to ordinary absolutely convergent integrals. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false

def baxterRow (s:ℂ)(A B x:ℝ):ℂ:=
  Complex.exp ((x:ℂ)*s)*(Real.exp (-Real.pi*(A*Real.exp (2*x)+B*Real.exp (-(2*x)))):ℂ)

theorem baxterRow_continuous (s:ℂ)(A B:ℝ):Continuous (baxterRow s A B):=by
  unfold baxterRow;fun_prop

private theorem exp_double (x:ℝ):Real.exp (2*x)=(Real.exp x)^2:=by
  rw [two_mul,Real.exp_add,sq]

private theorem baxterRow_oneSided (s:ℂ){A:ℝ}(hA:0<A)(x:ℝ):
    baxterRow s A 0 x=scaledLogMellin s (Real.sqrt A) x:=by
  unfold baxterRow scaledLogMellin
  rw [zero_mul,add_zero,exp_double,mul_pow,Real.sq_sqrt hA.le]

theorem baxterRow_boundary {s:ℂ}(hs:0<s.re){A:ℝ}(hA:0<A):
    Integrable (baxterRow s A 0) ∧ 2*(∫x:ℝ,baxterRow s A 0 x)=
      ((Real.sqrt A:ℝ):ℂ)^(-s)*Complex.Gammaℝ s:=by
  rw [show baxterRow s A 0=scaledLogMellin s (Real.sqrt A) from funext (baxterRow_oneSided s hA)]
  exact scaledLogMellin_mass hs (Real.sqrt_pos.mpr hA)

theorem baxterRow_integrable {s:ℂ}(hs:0<s.re){A B:ℝ}(hA:0<A)(hB:0≤B):
    Integrable (baxterRow s A B):=by
  refine (baxterRow_boundary hs hA).1.norm.mono' (baxterRow_continuous s A B).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall;intro x
  unfold baxterRow
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),zero_mul,add_zero]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have t:=mul_nonneg hB (Real.exp_nonneg (-(2*x)))
  nlinarith [Real.pi_pos]

def baxterCenter (A B:ℝ):ℝ:=(Real.log B-Real.log A)/2

private theorem center_exp {A B:ℝ}(hA:0<A)(hB:0<B):
    Real.exp (2*baxterCenter A B)=B/A:=by
  rw [baxterCenter,show 2*((Real.log B-Real.log A)/2)=Real.log B-Real.log A by ring,
    Real.exp_sub,Real.exp_log hA,Real.exp_log hB]

theorem baxterRow_reflection (s:ℂ){A B:ℝ}(hA:0<A)(hB:0<B)(x:ℝ):
    baxterRow s A B (baxterCenter A B-x)=Complex.exp ((baxterCenter A B:ℂ)*s)*baxterRow (-s) A B x:=by
  let c:=baxterCenter A B
  have h:Real.exp (2*c)=B/A:=center_exp hA hB
  have pal:A*Real.exp (2*(c-x))+B*Real.exp (-(2*(c-x)))=
      A*Real.exp (2*x)+B*Real.exp (-(2*x)):=by
    rw [show 2*(c-x)=2*c-2*x by ring,Real.exp_sub,h,Real.exp_neg,
      Real.exp_sub,h,Real.exp_neg]
    field_simp [hA.ne',hB.ne',Real.exp_ne_zero] <;> ring
  unfold baxterRow
  change Complex.exp (((c-x:ℝ):ℂ)*s)*(Real.exp (-Real.pi*_) :ℂ)=_
  rw [pal,Complex.ofReal_sub,sub_mul,Complex.exp_sub]
  simp only [mul_neg,Complex.exp_neg]
  ring

theorem baxterRow_exchange (s:ℂ){A B:ℝ}(hA:0<A)(hB:0<B):
    (∫x:ℝ,baxterRow s A B x)=
      Complex.exp ((baxterCenter A B:ℂ)*s)*(∫x:ℝ,baxterRow (-s) A B x):=by
  calc
    _=∫x:ℝ,baxterRow s A B (baxterCenter A B-x):=
      (integral_sub_left_eq_self (baxterRow s A B) volume (baxterCenter A B)).symm
    _=_:=by simp_rw [baxterRow_reflection s hA hB];rw [integral_const_mul]

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.baxterRow_exchange
