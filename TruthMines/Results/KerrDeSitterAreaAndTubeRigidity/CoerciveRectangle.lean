module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrentBoundary
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.TubeStability
import Mathlib.Tactic

/-! # Trivial Dirichlet kernel of a quantitatively coercive chiral system

The system is written on the actual rectangle with its ordinary Fréchet
derivatives. Hypotheses about the edge are pointwise rates of the fields, not a
prescribed integral or a vanishing sign for the divergence. -/
@[expose] public section
noncomputable section
open Complex Set Filter
open scoped ComplexConjugate Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrent

/-- Real divergence in the isothermal coordinates. -/
theorem cartesian_divergence {F G : ℂ → ℂ} (p : ℝ×ℝ)
    (hF : DifferentiableAt ℝ F (equivRealProdCLM.symm p))
    (hG : DifferentiableAt ℝ G (equivRealProdCLM.symm p)) :
    weightedDivergence directions (fun _ _ => (1:ℝ)) (flux F G) p =
    2*(d I F (equivRealProdCLM.symm p)+d (-I) G (equivRealProdCLM.symm p)).re := by
  let c := equivRealProdCLM.symm
  let z := c p
  have u := hF.hasFDerivAt.comp p c.toContinuousLinearMap.hasFDerivAt
  have v := hG.hasFDerivAt.comp p c.toContinuousLinearMap.hasFDerivAt
  have x := (reCLM.hasFDerivAt.comp p u).add (reCLM.hasFDerivAt.comp p v)
  have y := (imCLM.hasFDerivAt.comp p u).neg.add (imCLM.hasFDerivAt.comp p v)
  unfold weightedDivergence directional
  simp only [Fin.sum_univ_two,one_smul]
  change fderiv ℝ (fun s => (F (c s)).re+(G (c s)).re) p (1,0) +
      fderiv ℝ (fun s => -(F (c s)).im+(G (c s)).im) p (0,1) = _
  rw [show fderiv ℝ (fun s => (F (c s)).re+(G (c s)).re) p = _ from x.fderiv,
    show fderiv ℝ (fun s => -(F (c s)).im+(G (c s)).im) p = _ from y.fderiv]
  change (fderiv ℝ F z 1).re+(fderiv ℝ G z 1).re+
      (-(fderiv ℝ F z I).im+(fderiv ℝ G z I).im)=_
  change _=2*(d I F z+d (-I) G z).re
  simp only [d,Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.neg_re,Complex.neg_im,div_eq_mul_inv]
  norm_num
  ring

theorem jet_flux (b : Fields) (p : ℝ×ℝ) (j : Jet b (equivRealProdCLM.symm p)) :
    let z:=equivRealProdCLM.symm p
    weightedDivergence directions (fun _ _ => (1:ℝ)) (flux b.left b.right) p =
      2*b.w z*(12*normSq (q₁ (b.A z) (b.C z) (b.B z) (b.P z) (b.T z) (b.U z))+
        5*normSq (q₂ (b.A z) (b.C z) (b.B z) (b.Q z) (b.T z) (b.U z))+
        minorForm (k₁ (b.n₂ z) (b.A z) (b.C z) (b.B z)) (k₂ (b.n₂ z) (b.A z) (b.C z) (b.B z))
          (cross (b.L z) (b.A z) (b.C z) (b.B z)) (b.T z) (b.U z)) := by
  dsimp only
  let z:=equivRealProdCLM.symm p
  have ct := Complex.conjCLE.differentiableAt.comp z j.dt
  have cu := Complex.conjCLE.differentiableAt.comp z j.du
  have cc := Complex.conjCLE.differentiableAt.comp z j.dc
  have hf : DifferentiableAt ℝ b.left z := by
    apply j.dw.mul
    exact ((((differentiableAt_const (c := (12:ℂ))).mul j.dp).mul ct).sub
      ((j.du.mul ct).mul (((differentiableAt_const (c := (4:ℂ))).mul j.da).add cc)))
  have hg : DifferentiableAt ℝ b.right z := by
    apply j.dw.mul
    exact ((differentiableAt_const (c := (5:ℂ))).mul j.dq).mul cu
  rw [cartesian_divergence _ hf hg]
  have D := divergence (fun x => (b.w x:ℂ)) b.T b.U b.P b.Q b.A b.C z (b.L z) (b.B z)
      (b.w z) (b.n₂ z) j.dw j.dt j.du j.dp j.dq j.da j.dc rfl j.wp j.wm j.tp j.uq
      j.connectionA j.connectionC j.bianchiP j.bianchiQ
  change (d I b.left z+d (-I) b.right z).re=_ at D
  rw [D]
  unfold minorForm
  ring

/-- A perturbation of a checked background, in units of the local lapse
gradient. In particular the perturbation does not presuppose either minor
of the perturbed operator to be positive. -/
structure Near (b : Fields) (z : ℂ) where
  n : ℝ
  L : ℂ
  H : ℂ
  B : ℂ
  pos : 0<n
  grad : ‖L‖≤n
  shapeA : ‖conj (H+B)‖≤10*n
  shapeC : ‖H-B‖≤10*n
  beta : ‖B‖≤4*n
  margin : Margin (1/128) (n^2) L H B
  dn : |b.n₂ z-n^2|≤4*(1/16384:ℝ)*n^2
  dL : ‖b.L z-L‖≤(1/16384:ℝ)*n
  dA : ‖b.A z-conj (H+B)‖≤(1/16384:ℝ)*n
  dC : ‖b.C z-(H-B)‖≤(1/16384:ℝ)*n
  dB : ‖b.B z-B‖≤(1/16384:ℝ)*n

/-- Local coercivity before imposing boundary data: the measured Cartesian
flux divergence pays for both defects throughout the full coefficient tube. -/
theorem Near.flux_lower_bound {f:Fields} {p:ℝ×ℝ} (h:Near f (equivRealProdCLM.symm p))
    (j:Jet f (equivRealProdCLM.symm p)) (wp:0<f.w (equivRealProdCLM.symm p)) :
    let z:=equivRealProdCLM.symm p
    2*f.w z*(h.n^2/64*(normSq (f.T z)+normSq (f.U z))) ≤
      weightedDivergence directions (fun _ _ => (1:ℝ)) (flux f.left f.right) p := by
  dsimp only
  let z := equivRealProdCLM.symm p
  have e := stable_energy h.pos (e:=1/16384) (by norm_num) le_rfl h.grad h.shapeA
      h.shapeC h.beta h.margin h.dn h.dL h.dA h.dC h.dB (f.T z) (f.U z)
  rw [jet_flux f p j]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) wp.le)
  linarith only [e, normSq_nonneg (q₁ (f.A z) (f.C z) (f.B z) (f.P z) (f.T z) (f.U z)),
      normSq_nonneg (q₂ (f.A z) (f.C z) (f.B z) (f.Q z) (f.T z) (f.U z))]

/-- The gauge-defect pair vanishes in the rectangle. The hypotheses involve
only the primitive fields, local equations, reference coefficients, and a
Dirichlet rate on every side; a flux condition is not an input. -/
theorem rectangle_kernel {a b c d M : ℝ} (ab : a<b) (cd : c<d) (hm : 0≤M)
    (f : Fields) (wp : ∀ p∈Ioo a b ×ˢ Ioo c d, 0<f.w (equivRealProdCLM.symm p))
    (js : ∀ p∈Ioo a b ×ˢ Ioo c d, Jet f (equivRealProdCLM.symm p))
    (ns : ∀ p∈Ioo a b ×ˢ Ioo c d, Nonempty (Near f (equivRealProdCLM.symm p)))
    (reg : ∀ i, ContDiffOn ℝ 1 (flux f.left f.right i) (Ioo a b ×ˢ Ioo c d))
    (edge : ∀ p∈Ioo a b ×ˢ Ioo c d,
      let z:=equivRealProdCLM.symm p
      let t:=min (min (p.1-a) (b-p.1)) (min (p.2-c) (d-p.2))
      |f.w z|≤M ∧ ‖f.P z‖≤M ∧ ‖f.Q z‖≤M ∧ ‖f.T z‖≤M*t ∧ ‖f.U z‖≤M*t ∧
        t*‖f.A z‖≤M ∧ t*‖f.C z‖≤M) :
    ∀ p∈Ioo a b ×ˢ Ioo c d,
      f.T (equivRealProdCLM.symm p)=0 ∧ f.U (equivRealProdCLM.symm p)=0 := by
  let U := Ioo a b ×ˢ Ioo c d
  let D := weightedDivergence directions (fun _ _ => (1:ℝ)) (flux f.left f.right)
  have bound (p : ℝ×ℝ) (ip : p∈U) (h : Near f (equivRealProdCLM.symm p)) :
      let z := equivRealProdCLM.symm p
      2*f.w z*(h.n^2/64*(normSq (f.T z)+normSq (f.U z))) ≤ D p := by
    dsimp only
    exact h.flux_lower_bound (js p ip) (wp p ip)
  have nn (p : ℝ×ℝ) (ip : p∈U) : 0≤D p := by
    obtain ⟨h⟩ := ns p ip
    have hp := wp p ip
    refine le_trans (mul_nonneg (mul_nonneg (by norm_num) hp.le) (mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (add_nonneg (normSq_nonneg _) (normSq_nonneg _)))) (bound p ip h)
  have K : 0≤17*M^3+5*M^4 := by positivity
  have zero := nonneg_weightedDivergence_eq_zero_of_shrunkFlux_tendsto_zero
    (w:=fun _ _ => 1) (F:=flux f.left f.right)
    (by simpa using reg 0) (by simpa using reg 1) nn (collar_flux_tendsto ab cd K (by
      intro p ip i
      have dist : 0<min (min (p.1-a) (b-p.1)) (min (p.2-c) (d-p.2)) := by
        exact lt_min (lt_min (sub_pos.mpr ip.1.1) (sub_pos.mpr ip.1.2))
          (lt_min (sub_pos.mpr ip.2.1) (sub_pos.mpr ip.2.2))
      obtain ⟨ww,pp,qq,tt,uu,aa,cc⟩ := edge p ip
      exact (flux_bound _ _ i p).trans (current_decay dist hm (by simpa using ww) pp qq tt uu aa cc)))
  intro p ip
  obtain ⟨h⟩ := ns p ip
  have bnd := bound p ip h
  have zero' : D p=0 := zero p ip
  rw [zero'] at bnd
  have hp := wp p ip
  have hn := h.pos
  let z:=equivRealProdCLM.symm p
  have q : normSq (f.T z)+normSq (f.U z)≤0 := by
    apply nonpos_of_mul_nonpos_right _ (show (0:ℝ)<2*f.w z*(h.n^2/64) by positivity)
    convert bnd using 1 <;> ring
  exact ⟨normSq_eq_zero.mp (le_antisymm (by linarith [normSq_nonneg (f.U z)]) (normSq_nonneg _)),
    normSq_eq_zero.mp (le_antisymm (by linarith [normSq_nonneg (f.T z)]) (normSq_nonneg _))⟩

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrent
