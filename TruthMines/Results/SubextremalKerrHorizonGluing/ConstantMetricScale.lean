module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralShiftMatch

/-!
# Constant positive scaling of the actual metric and null data

The full four-dimensional Levi-Civita connection, Ricci tensor,
and covariant Ricci derivative are unchanged by nonzero constant
metric scaling on the regular domain. This permits the central
area radius to be chosen arbitrarily small relative to the final
Kerr horizon without changing its calculated normalized torsion
force.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Matrix Finset
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

lemma doubleNullJetData4_ext_fields {J K : DoubleNullJetData4}
    (h0 : J.Ω₀=K.Ω₀) (h1 : J.g22=K.g22) (h2 : J.g23=K.g23) (h3 : J.g33=K.g33) (h4 : J.b12=K.b12) (h5 : J.b13=K.b13) (h6 : J.k22=K.k22) (h7 : J.k23=K.k23) (h8 : J.k33=K.k33) (h9 : J.w1=K.w1) (h10 : J.b22=K.b22) (h11 : J.b23=K.b23) (h12 : J.h22=K.h22) (h13 : J.h23=K.h23) (h14 : J.h33=K.h33) (h15 : J.w2=K.w2) (h16 : J.b32=K.b32) (h17 : J.b33=K.b33) (h18 : J.tau3=K.tau3) : J=K := by
  cases J; cases K; simp_all

def metricScale (c : ℝ) (g : Sym2Field4) : Sym2Field4 := fun z=>c•g z

lemma christoffel4_metricScale {c : ℝ} (hc : c≠0) {g : Sym2Field4} {z : Vec4}
    (hd : ∀ i j,DifferentiableAt ℝ (fun w=>g w i j) z) (hG : IsUnit (g z).det)
    (σ μ ν : Fin 4) :
    christoffel4 (metricScale c g) z σ μ ν=christoffel4 g z σ μ ν := by
  let u := Units.mk0 c hc
  have hi : (metricScale c g z)⁻¹=c⁻¹•(g z)⁻¹ := by
    change (u•g z)⁻¹=(u⁻¹)•(g z)⁻¹
    exact Matrix.inv_smul' (g z) u hG
  unfold christoffel4
  rw [hi]
  congr 1
  apply Finset.sum_congr rfl
  intro ρ _
  simp only [metricScale,Matrix.smul_apply,smul_eq_mul,pderiv4_const_mul (hd _ _) c]
  field_simp [hc]

lemma ricci4_metricScale {c : ℝ} (hc : c≠0) {g : Sym2Field4} {U : Set Vec4}
    (ho : IsOpen U) (hd : ∀ i j,ContDiffOn ℝ 1 (fun w=>g w i j) U)
    (hG : ∀ z∈U,IsUnit (g z).det) {z : Vec4} (hz : z∈U) (μ ν : Fin 4) :
    ricci4 (metricScale c g) z μ ν=ricci4 g z μ ν := by
  have he (σ a b : Fin 4) : (fun w=>christoffel4 (metricScale c g) w σ a b)=ᶠ[𝓝 z]
      (fun w=>christoffel4 g w σ a b) := by
    filter_upwards [ho.mem_nhds hz] with w hw
    exact christoffel4_metricScale hc (fun i j=>((hd i j).contDiffAt (ho.mem_nhds hw)).differentiableAt one_ne_zero)
      (hG w hw) σ a b
  unfold ricci4 riemann4
  apply Finset.sum_congr rfl
  intro σ _
  rw [pderiv4_eq_of_eventuallyEq (he σ ν μ),pderiv4_eq_of_eventuallyEq (he σ σ μ)]
  simp_rw [show ∀ i j k,christoffel4 (metricScale c g) z i j k=christoffel4 g z i j k from
    fun i j k=>(he i j k).eq_of_nhds]

lemma covDerivRicci4_metricScale {c : ℝ} (hc : c≠0) {g : Sym2Field4} {U : Set Vec4}
    (ho : IsOpen U) (hd : ∀ i j,ContDiffOn ℝ 1 (fun w=>g w i j) U)
    (hG : ∀ z∈U,IsUnit (g z).det) {z : Vec4} (hz : z∈U) (α μ ν : Fin 4) :
    covDerivRicci4 (metricScale c g) z α μ ν=covDerivRicci4 g z α μ ν := by
  have he (i j : Fin 4) : (fun w=>ricci4 (metricScale c g) w i j)=ᶠ[𝓝 z]
      (fun w=>ricci4 g w i j) := by
    filter_upwards [ho.mem_nhds hz] with w hw
    exact ricci4_metricScale hc ho hd hG hw i j
  unfold covDerivRicci4
  rw [pderiv4_eq_of_eventuallyEq (he μ ν)]
  simp_rw [show ∀ i j,ricci4 (metricScale c g) z i j=ricci4 g z i j from fun i j=>(he i j).eq_of_nhds,
    show ∀ i j k,christoffel4 (metricScale c g) z i j k=christoffel4 g z i j k from
      christoffel4_metricScale hc (fun i j=>((hd i j).contDiffAt (ho.mem_nhds hz)).differentiableAt one_ne_zero) (hG z hz)]

end TruthMines.SubextremalKerrHorizonGluing
