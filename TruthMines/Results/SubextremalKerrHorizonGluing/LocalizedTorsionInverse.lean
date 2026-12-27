module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PolarizedTorsionMemory
public import TruthMines.Results.SubextremalKerrHorizonGluing.LocalRadialResidual

/-!
# A localized Sobolev-gaining right inverse for torsion

The planar Poisson inverse supplies true trace-free density
potentials one angular derivative more regular than the prescribed
covector. Multiplying by a fixed chart cutoff produces only an
order-zero commutator on the annulus. The latter is corrected by
fixed quadratic gradients, with no further differentiation of the
data or division at a pole.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open TruthMines.BlackHoleUniqueness Superposition Rotation

def localCut := poleCut 2 3

lemma localCut_smooth : ContDiff ℝ smoothOrder localCut := poleCut_smooth 2 3

lemma localCut_even (p : Pt2) : localCut (-p)=localCut p := poleCut_even 2 3 p

lemma localCut_one {p : Pt2} (hp : normSq2 p≤2) : localCut p=1 :=
  poleCut_one (by norm_num) hp

lemma localCut_zero {p : Pt2} (hp : 3≤normSq2 p) : localCut p=0 :=
  poleCut_zero (by norm_num) hp

variable {s : ℕ} (hs : 2≤s) (b : Bool)

def densityPair (u : Disk.Pair s) : Bool→Pt2→ℝ
  | false => evalChartH (s+1) (by omega) (Disk.inverse s b u).1 b
  | true => evalChartH (s+1) (by omega) (Disk.inverse s b u).2 b

def localizedAmplitude (u : Disk.Pair s) (i : Bool) (p : Pt2) :=
  localCut p*densityPair hs b u i p/roundAreaWeight2 p

def errorX (u : Disk.Pair s) (p : Pt2) :=
  (pderivX localCut p*densityPair hs b u false p+
    pderivY localCut p*densityPair hs b u true p)/roundAreaWeight2 p

def errorY (u : Disk.Pair s) (p : Pt2) :=
  (pderivX localCut p*densityPair hs b u true p-
    pderivY localCut p*densityPair hs b u false p)/roundAreaWeight2 p

lemma densityPair_diff (u : Disk.Pair s) (i : Bool) {p : Pt2} (hp : normSq2 p<4) :
    DifferentiableAt ℝ (densityPair hs b u i) p := by
  have h := stereoDisk2_four_subset_openBox2 (show p∈stereoDisk2 4 from hp)
  cases i
  · exact ((contDiffOn_evalChartH_openBox2 (k:=1) (s:=s+1) (by omega) (Disk.inverse s b u).1 b).contDiffAt
      (isOpen_openBox2.mem_nhds h)).differentiableAt one_ne_zero
  · exact ((contDiffOn_evalChartH_openBox2 (k:=1) (s:=s+1) (by omega) (Disk.inverse s b u).2 b).contDiffAt
      (isOpen_openBox2.mem_nhds h)).differentiableAt one_ne_zero

lemma weightedX_quot {f : Pt2→ℝ} {p : Pt2} (hf : DifferentiableAt ℝ f p) :
    weightedX (fun q=>f q/roundAreaWeight2 q) p=pderivX f p/roundAreaWeight2 p := by
  have hd := contDiff_roundAreaWeight2.differentiable (by simp [smoothOrder]) p
  unfold weightedX
  rw [pderivX_div hf hd (roundAreaWeight2_pos p).ne']
  field_simp [(roundAreaWeight2_pos p).ne']
  ring

lemma weightedY_quot {f : Pt2→ℝ} {p : Pt2} (hf : DifferentiableAt ℝ f p) :
    weightedY (fun q=>f q/roundAreaWeight2 q) p=pderivY f p/roundAreaWeight2 p := by
  have hd := contDiff_roundAreaWeight2.differentiable (by simp [smoothOrder]) p
  unfold weightedY
  rw [pderivY_div hf hd (roundAreaWeight2_pos p).ne']
  field_simp [(roundAreaWeight2_pos p).ne']
  ring

theorem localized_spec (u : Disk.Pair s)
    (hodd : ∀ p,normSq2 p<4 →
      eval hs b (halfTurn2 p) u.1 = -eval hs b p u.1 ∧
      eval hs b (halfTurn2 p) u.2 = -eval hs b p u.2)
    {p : Pt2} (hp : normSq2 p<4) :
    weightedX (localizedAmplitude hs b u false) p+
      weightedY (localizedAmplitude hs b u true) p=localCut p*eval hs b p u.1+errorX hs b u p ∧
    weightedX (localizedAmplitude hs b u true) p-
      weightedY (localizedAmplitude hs b u false) p=localCut p*eval hs b p u.2+errorY hs b u p := by
  have h₀ := densityPair_diff hs b u false hp
  have h₁ := densityPair_diff hs b u true hp
  have hC := localCut_smooth.differentiable (by simp [smoothOrder]) p
  have hD := Disk.inverse_spec hs b u hodd p hp
  have hX : pderivX (densityPair hs b u false) p+pderivY (densityPair hs b u true) p=
      roundAreaWeight2 p*eval hs b p u.1 := hD.2.2.1
  have hY : pderivX (densityPair hs b u true) p-pderivY (densityPair hs b u false) p=
      roundAreaWeight2 p*eval hs b p u.2 := hD.2.2.2
  unfold localizedAmplitude errorX errorY
  rw [weightedX_quot (hC.fun_mul h₀),weightedY_quot (hC.fun_mul h₁),
    weightedX_quot (hC.fun_mul h₁),weightedY_quot (hC.fun_mul h₀),
    pderivX_mul hC h₀,pderivY_mul hC h₁,pderivX_mul hC h₁,pderivY_mul hC h₀]
  constructor <;> field_simp [(roundAreaWeight2_pos p).ne']
  · linear_combination localCut p*hX
  · linear_combination localCut p*hY

lemma localCut_derivatives_quiet {p : Pt2} (hp : normSq2 p<2 ∨ 3<normSq2 p) :
    pderivX localCut p=0 ∧ pderivY localCut p=0 := by
  have hn : Continuous normSq2 := by unfold normSq2; fun_prop
  rcases hp with hp|hp
  · have he : localCut=ᶠ[𝓝 p] fun _=>1 := by
      filter_upwards [(isOpen_lt hn continuous_const).mem_nhds hp] with q hq
      exact localCut_one (le_of_lt hq)
    simp [pderivX,pderivY,he.fderiv_eq (𝕜:=ℝ)]
  · have he : localCut=ᶠ[𝓝 p] fun _=>0 := by
      filter_upwards [(isOpen_lt continuous_const hn).mem_nhds hp] with q hq
      exact localCut_zero (le_of_lt hq)
    simp [pderivX,pderivY,he.fderiv_eq (𝕜:=ℝ)]

lemma error_quiet (u : Disk.Pair s) {p : Pt2} (hp : normSq2 p<2 ∨ 3<normSq2 p) :
    errorX hs b u p=0 ∧ errorY hs b u p=0 := by
  obtain ⟨hx,hy⟩ := localCut_derivatives_quiet hp
  simp [errorX,errorY,hx,hy]

/-- The annular correction is algebraic on the higher-regularity
commutator; it never differentiates the Poisson potentials again. -/
theorem error_correction (u : Disk.Pair s) (p : Pt2) :
    errorX hs b u p=
      annularCoeff (errorX hs b u) (errorY hs b u) 0 0 p*p.1+
      annularCoeff (errorX hs b u) (errorY hs b u) 0 1 p*p.2 ∧
    errorY hs b u p=
      annularCoeff (errorX hs b u) (errorY hs b u) 0 1 p*p.1+
      annularCoeff (errorX hs b u) (errorY hs b u) 1 1 p*p.2 :=
  annularCoeff_spec (fun q hq=>error_quiet hs b u (Or.inl (lt_of_le_of_lt hq (by norm_num)))) p

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
