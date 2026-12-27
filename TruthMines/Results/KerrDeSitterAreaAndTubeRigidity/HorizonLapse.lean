module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.HorizonEquality
import Mathlib.Tactic

/-! # Nondegenerate Dirichlet normalization of the lapse

Testing the Wronskian by the bounded ratio f/(f+g) avoids assuming
that f/g or its gradient is bounded at a corner. Only the determinant
radii and their ordinary first derivatives enter the boundary estimates. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian

private def wr (v : OrbitPlane) (f g : OrbitPlane→ℝ) (p : OrbitPlane) :=
  g p*directional v f p-f p*directional v g p

private def testRatio (f g : OrbitPlane→ℝ) (p : OrbitPlane) := f p/(f p+g p)

private theorem quotient_rule (v : OrbitPlane) {f g : OrbitPlane→ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hs : f p+g p≠0) :
    directional v (testRatio f g) p=wr v f g p/(f p+g p)^2 := by
  let S : OrbitPlane → ℝ := fun z => f z + g z
  have hS : DifferentiableAt ℝ S p := hf.add hg
  have hs' : S p ≠ 0 := hs
  have hi : HasFDerivAt (fun z => (S z)⁻¹) ((-((S p)^2)⁻¹) • fderiv ℝ S p) p :=
    (hasDerivAt_inv hs').comp_hasFDerivAt p hS.hasFDerivAt
  have di : directional v (fun z => (S z)⁻¹) p = (-((S p)^2)⁻¹)*directional v S p := by
    unfold directional; rw [hi.fderiv]; rfl
  change directional v (fun z => f z / S z) p = _
  simp_rw [div_eq_mul_inv]
  rw [directional_mul_real v hf hi.differentiableAt, di]
  dsimp only [S]
  rw [directional_add_real v hf hg]
  unfold wr
  field_simp [hs]; ring

private theorem tested (v : OrbitPlane) {f g : OrbitPlane→ℝ} {p : OrbitPlane}
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) (hs : f p+g p≠0) :
    directional v (fun q => testRatio f g q*wr v f g q) p =
      (wr v f g p)^2/(f p+g p)^2+
      testRatio f g p*(g p*directional v (directional v f) p-f p*directional v (directional v g) p) := by
  have F:=hf.differentiableAt (by norm_num); have G:=hg.differentiableAt (by norm_num)
  have V:=(directional_contDiffAt (n:=1) v hf).differentiableAt (by norm_num)
  have W:=(directional_contDiffAt (n:=1) v hg).differentiableAt (by norm_num)
  have w : DifferentiableAt ℝ (wr v f g) p := (G.mul V).sub (F.mul W)
  have t : DifferentiableAt ℝ (testRatio f g) p := by
    change DifferentiableAt ℝ (fun q => f q / (f q+g q)) p
    have S' : DifferentiableAt ℝ (fun z => f z+g z) p := F.add G
    simp only [div_eq_mul_inv]
    exact F.mul ((hasDerivAt_inv hs).comp_hasFDerivAt p S'.hasFDerivAt).differentiableAt
  rw [directional_mul_real v t w,quotient_rule v F G hs]
  unfold wr
  rw [directional_sub_real v (a:=fun q=>g q*directional v f q) (b:=fun q=>f q*directional v g q) (G.mul V) (F.mul W),directional_mul_real v G V,directional_mul_real v F W]
  ring

def rodDistance (a b c d : ℝ) (p : OrbitPlane) := min (min (p.1-a) (b-p.1)) (min (p.2-c) (d-p.2))

/-- A positive Dirichlet eigenfunction with bounded first derivatives and
linear decay on the four sides is unique up to positive rescaling, even if
the common potential is nonconstant. -/
theorem determinant_radii_proportional {a b c d μ M : ℝ} {f g Q : OrbitPlane→ℝ}
    (ab : a<b) (cd : c<d) (mu : μ≠0)
    (hf : ContDiffOn ℝ 2 f (Ioo a b ×ˢ Ioo c d)) (hg : ContDiffOn ℝ 2 g (Ioo a b ×ˢ Ioo c d))
    (pos : ∀p∈Ioo a b ×ˢ Ioo c d, 0<f p ∧ 0<g p)
    (eqn : ∀p∈Ioo a b ×ˢ Ioo c d,
       conformalLaplacian μ f p+Q p*f p=0 ∧ conformalLaplacian μ g p+Q p*g p=0)
    (rods : ∀p∈Ioo a b ×ˢ Ioo c d, ∀i : Fin 2,
      |f p|≤M*rodDistance a b c d p ∧ |g p|≤M*rodDistance a b c d p ∧
      |directional (directions i) f p|≤M ∧ |directional (directions i) g p|≤M) :
    ∃ C : ℝ, 0<C ∧ ∀ p∈Ioo a b ×ˢ Ioo c d, f p=C*g p := by
  let Ω:=Ioo a b ×ˢ Ioo c d
  have op : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  let R:=testRatio f g
  let J:=fun (i : Fin 2) (p : OrbitPlane) => conformalWeights μ i p * (R p*wr (directions i) f g p)
  let dd:=weightedDivergence directions (fun _ _ => (1:ℝ)) J
  have pS (p : OrbitPlane) (i : p∈Ω) : 0<f p+g p:=add_pos (pos p i).1 (pos p i).2
  have hR : ContDiffOn ℝ 2 R Ω:=hf.div (hf.add hg) (fun p i => (pS p i).ne')
  have hJ (i : Fin 2) : ContDiffOn ℝ 1 (J i) Ω := by
    have F:=hf.of_le (by norm_num : (1:WithTop ℕ∞)≤2)
    have G:=hg.of_le (by norm_num : (1:WithTop ℕ∞)≤2)
    have rc:=hR.of_le (by norm_num : (1:WithTop ℕ∞)≤2)
    fin_cases i
    · exact contDiffOn_const.mul (rc.mul ((G.mul (contDiffOn_dxConformal (k:=1) op hf)).sub
        (F.mul (contDiffOn_dxConformal (k:=1) op hg))))
    · exact contDiffOn_const.mul (rc.mul ((G.mul (contDiffOn_dyConformal (k:=1) op hf)).sub
        (F.mul (contDiffOn_dyConformal (k:=1) op hg))))
  have value (p : OrbitPlane) (i : p∈Ω) :
      dd p=(μ⁻¹^2*(wr (directions 0) f g p)^2+(wr (directions 1) f g p)^2)/(f p+g p)^2 := by
    have F:=hf.contDiffAt (op.mem_nhds i); have G:=hg.contDiffAt (op.mem_nhds i)
    have t0:=tested (directions 0) F G (pS p i).ne'
    have t1:=tested (directions 1) F G (pS p i).ne'
    have T0 : DifferentiableAt ℝ (fun q => R q*wr (directions 0) f g q) p :=
      ((hR.contDiffAt (op.mem_nhds i)).differentiableAt (by norm_num)).mul
        (((G.differentiableAt (by norm_num)).mul ((directional_contDiffAt (n:=1) _ F).differentiableAt (by norm_num))).sub
         ((F.differentiableAt (by norm_num)).mul ((directional_contDiffAt (n:=1) _ G).differentiableAt (by norm_num))))
    change (∑ j : Fin 2, directional (directions j) (fun q => 1 • (J j q)) p)=_
    simp only [one_smul,Fin.sum_univ_two,J,conformalWeights,one_mul]
    rw [directional_mul_real _ (differentiableAt_const _) T0,directional_const,zero_mul,zero_add]
    dsimp only [R] at *
    rw [t0,t1]
    obtain ⟨e1,e2⟩:=eqn p i
    unfold conformalLaplacian dxConformal dyConformal at e1 e2
    linear_combination testRatio f g p*g p*e1 - testRatio f g p*f p*e2
  have jr (p : OrbitPlane) (i : p∈Ω) : |R p|≤1 := by
    change |f p/(f p+g p)|≤1
    rw [abs_of_nonneg (div_nonneg (pos p i).1.le (pS p i).le)]
    exact (div_le_one (pS p i)).2 (by linarith [(pos p i).2])
  let C:=max (μ⁻¹^2) 1
  have Cp : 0≤C:=le_trans (by norm_num : (0:ℝ)≤1) (le_max_right _ _)
  have bd (p : OrbitPlane) (ip : p∈Ω) (i : Fin 2) : |J i p| ≤ (C*(2*M^2))*rodDistance a b c d p := by
    obtain ⟨ff,gg,df,dg⟩:=rods p ip i
    let t:=rodDistance a b c d p
    have tm : 0≤M*t:=(abs_nonneg _).trans ff
    have wg : |conformalWeights μ i p|≤C := by
      fin_cases i
      · change |μ⁻¹^2|≤max (μ⁻¹^2) 1
        rw [abs_of_nonneg (sq_nonneg (μ⁻¹))]
        exact le_max_left _ _
      · change |(1:ℝ)|≤max (μ⁻¹^2) 1
        rw [abs_one]
        exact le_max_right _ _
    have bwr : |wr (directions i) f g p|≤2*M^2*t := by
      unfold wr
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul]
      have h1:=mul_le_mul gg df (abs_nonneg _) tm
      have h2:=mul_le_mul ff dg (abs_nonneg _) tm
      linarith [show M*t*M=M^2*t by ring]
    unfold J
    rw [abs_mul,abs_mul]
    exact (mul_le_mul wg (mul_le_mul (jr p ip) bwr (abs_nonneg _) zero_le_one) (by positivity) Cp).trans_eq (by dsimp [t];ring)
  have eq0:=nonneg_weightedDivergence_eq_zero_of_shrunkFlux_tendsto_zero
    (w:=fun _ _ => (1:ℝ)) (F:=J) (by simpa using hJ 0) (by simpa using hJ 1)
    (fun p i => by change 0≤dd p; rw [value p i]; positivity)
    (FourCurrent.collar_flux_tendsto ab cd (show 0≤C*(2*M^2) by positivity) bd)
  have ZZ (p : OrbitPlane) (i : p∈Ω) : wr (directions 0) f g p=0 ∧ wr (directions 1) f g p=0 := by
    have e : dd p=0 := eq0 p i
    rw [value p i] at e
    have hsum:=(div_eq_zero_iff.mp e).resolve_right (pow_ne_zero 2 (pS p i).ne')
    have m2:=sq_pos_of_ne_zero (inv_ne_zero mu)
    have h₀:=sq_nonneg (wr (directions 0) f g p); have h₁:=sq_nonneg (wr (directions 1) f g p)
    have z₀ : μ⁻¹^2*(wr (directions 0) f g p)^2=0:=by linarith [mul_nonneg m2.le h₀]
    exact ⟨sq_eq_zero_iff.mp ((mul_eq_zero.mp z₀).resolve_left m2.ne'),sq_eq_zero_iff.mp (by linarith)⟩
  have dr (p : OrbitPlane) (i : p∈Ω) (v : Fin 2) : directional (directions v) R p=0 := by
    rw [quotient_rule _ ((hf.contDiffAt (op.mem_nhds i)).differentiableAt (by norm_num))
      ((hg.contDiffAt (op.mem_nhds i)).differentiableAt (by norm_num)) (pS p i).ne']
    fin_cases v <;> simp [(ZZ p i).1,(ZZ p i).2]
  have const (p q : OrbitPlane) (i : p∈Ω) (j : q∈Ω) : R p=R q := by
    have hd (p : OrbitPlane) (i : p∈Ω) := (hR.contDiffAt (op.mem_nhds i)).differentiableAt (by norm_num)
    have X (y : ℝ) (iy : y∈Ioo c d) (x : ℝ) (ix : x∈Ioo a b) :
        HasDerivAt (fun t=>R (t,y)) 0 x := (slice_time (hd (x,y) ⟨ix,iy⟩)).congr_deriv (dr _ ⟨ix,iy⟩ 0)
    have Y (x : ℝ) (ix : x∈Ioo a b) (y : ℝ) (iy : y∈Ioo c d) :
        HasDerivAt (fun t=>R (x,t)) 0 y := (slice_space (hd (x,y) ⟨ix,iy⟩)).congr_deriv (dr _ ⟨ix,iy⟩ 1)
    have X' := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x ix => (X p.2 i.2 x ix).differentiableAt.differentiableWithinAt)
      (fun x ix => (X p.2 i.2 x ix).deriv) i.1 j.1
    have Y' := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y iy => (Y q.1 j.1 y iy).differentiableAt.differentiableWithinAt)
      (fun y iy => (Y q.1 j.1 y iy).deriv) i.2 j.2
    exact X'.trans Y'
  let q : OrbitPlane:=((a+b)/2,(c+d)/2)
  have j : q∈Ω:=⟨⟨by dsimp [q];linarith,by dsimp [q];linarith⟩,⟨by dsimp [q];linarith,by dsimp [q];linarith⟩⟩
  refine ⟨f q/g q,div_pos (pos q j).1 (pos q j).2,?_⟩
  intro p i
  have e:=const p q i j
  change f p/(f p+g p)=f q/(f q+g q) at e
  have e':=(div_eq_div_iff (pS p i).ne' (pS q j).ne').mp e
  field_simp [(pos q j).2.ne']
  linarith

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian
