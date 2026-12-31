/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCarlemanAlgebra

/-!
# Absorbing localized source and angular cutoff energies

When the weighted test is differentiated, the leading derivative
contains both the unweighted derivative and the slope times the
test. The actual unweighted cutoff commutator is retained
separately. The angular cutoff and inhomogeneous helical source
terms are absorbed by the cubic mass term; radial transition
terms remain on the right without a weight-dependent derivative
of the logarithmic phase. These scalar inequalities implement
the coupled absorption after integration.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Finset

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

lemma cutoff_conjugated_derivative_bound (q d m r:ℝ) (h:q=d-m-r):
    q^2≤3*(d^2+m^2+r^2):=by
  rw [h]
  nlinarith only [sq_nonneg (d+m),sq_nonneg (d+r),sq_nonneg (m-r)]

lemma cutoff_two_term_square (a b:ℝ):(a+b)^2≤2*(a^2+b^2):=by
  nlinarith only [sq_nonneg (a-b)]

/-- The source inequalities incorporate the genuine angular
helical error explicitly. The mass-slope floor absorbs it along
with the lower-order wave/transport source. -/
theorem subsonicCoupledCutoff_absorb (C:ℝ) (hC:1≤C):
    ∃ L≥1,∃ B≥0,∀ E W P Q H Rw Rt:ℝ,
      0≤E→0≤W→0≤P→0≤Q→0≤H→0≤Rw→0≤Rt→
      E≤C*(P+H)→W≤Q→
      P≤C*((E+W)/L+Rw)→Q≤C*((E+W)/L^2+Rt)→
      H≤C*(E/L^2)→
      E+W≤B*(Rw+Rt) :=by
  let D:=4*C
  have hD:1≤D:=by unfold D;linarith
  obtain ⟨L,hL,B,hB,h⟩:=subsonicWave_transport_absorb D hD
  refine ⟨L,hL,B,hB,?_⟩
  intro E W P Q H Rw Rt hE hW hP hQ hH hRw hRt hEP hWQ hPS hQS hHS
  have hL0:0<L:=lt_of_lt_of_le zero_lt_one hL
  have hH':H≤C*((E+W)/L):=by
    have hden:L≤L^2:=by nlinarith only [hL,mul_nonneg hL0.le (sub_nonneg.mpr hL)]
    refine hHS.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    have h0:E/L^2≤E/L:=div_le_div_of_nonneg_left hE hL0 hden
    exact h0.trans (div_le_div_of_nonneg_right (by linarith) hL0.le)
  have hEP':E≤D*(P+H):=hEP.trans
    (mul_le_mul_of_nonneg_right (by unfold D;linarith) (add_nonneg hP hH))
  have hPS':P+H≤D*((E+W)/L+Rw):=by
    have h' := add_le_add hPS hH'
    refine h'.trans ?_
    unfold D
    have hM:0≤(E+W)/L:=div_nonneg (add_nonneg hE hW) hL0.le
    nlinarith only [mul_nonneg (show 0≤C by linarith) hM,mul_nonneg (show 0≤C by linarith) hRw]
  have hQS':Q≤D*((E+W)/L^2+Rt):=hQS.trans
    (mul_le_mul_of_nonneg_right (by unfold D;linarith)
      (add_nonneg (div_nonneg (add_nonneg hE hW) (sq_nonneg L)) hRt))
  exact h E W (P+H) Q Rw Rt hE hW (add_nonneg hP hH) hQ hRw hRt hEP' hWQ hPS' hQS'

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
