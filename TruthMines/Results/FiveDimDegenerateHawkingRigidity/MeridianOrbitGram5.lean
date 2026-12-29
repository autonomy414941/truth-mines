/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.AffineHorizonJetData5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.MeridianAxisDivision5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- The two actual ambient generators, restricted to the spatial
cross-section, not angular vectors defined only on the principal belt. -/
def orbitGenerator4 (i : Fin 2) (q : Vec4) : Vec4 :=
  stationaryTorusGen4 (if i=0 then 1 else 0) (if i=1 then 1 else 0) q

lemma orbitGenerator4_coord (i : Fin 2) (q : Vec4) :
    orbitGenerator4 i q=if i=0 then mkVec4 (-q 1) (q 0) 0 0
      else mkVec4 0 0 (-q 3) (q 2) := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [orbitGenerator4,stationaryTorusGen4,mkVec4]

/-- Smoothness of the native generator follows directly from its linear
ambient component formula. -/
lemma orbitGenerator4_smooth (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (orbitGenerator4 i) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  have hπ : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec4 => fun j : Fin 4 => orbitGenerator4 i q j) := by
    apply contDiff_pi.mpr
    intro j
    rw [show (fun q : Vec4 => orbitGenerator4 i q j)=
      fun q => (if i=0 then mkVec4 (-q 1) (q 0) 0 0 else mkVec4 0 0 (-q 3) (q 2)) j by
        funext q; rw [orbitGenerator4_coord]]
    fin_cases i <;> fin_cases j <;> simp [mkVec4]
    all_goals first | exact contDiff_const | exact (proj4CLM _).contDiff | exact (proj4CLM _).contDiff.neg
  exact e.symm.contDiff.comp hπ

lemma orbitGenerator4_rot (i : Fin 2) (q : Vec4) (a b : ℝ) :
    orbitGenerator4 i (rotT2_4 a b q)=rotT2_4 a b (orbitGenerator4 i q) := by
  rw [orbitGenerator4_coord,orbitGenerator4_coord]
  fin_cases i <;> ext j <;> fin_cases j <;> simp [rotT2_4,mkVec4] <;> ring

lemma orbitGenerator4_tangent (S : CompactT2HorizonShell3) {q : Vec4}
    (hq : q∈S.crossSectionSet3) (i : Fin 2) :
    @inner ℝ Vec4 _ (S.gradR4 q) (orbitGenerator4 i q)=0 := by
  let a : ℝ := if i=0 then 1 else 0
  let b : ℝ := if i=1 then 1 else 0
  have hd := ((S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hq.1)).differentiableAt (by simp))
  have hd' : DifferentiableAt ℝ S.r_fn (rotT2_4 ((0:ℝ)*a) ((0:ℝ)*b) q) := by
    simpa [rotT2_4_zero] using hd
  have hh := hd'.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hasDerivAt_rotT2_4_path a b q 0)
  simp only [zero_mul,rotT2_4_zero] at hh
  have he : (fun t : ℝ => S.r_fn (rotT2_4 (t*a) (t*b) q))=fun _ => S.r_fn q :=
    funext fun _ => S.rot_invariant_r _ _ q hq.1
  change HasDerivAt (fun t : ℝ => S.r_fn (rotT2_4 (t*a) (t*b) q)) _ 0 at hh
  rw [he] at hh
  have hz := hh.unique (hasDerivAt_const (0:ℝ) (S.r_fn q))
  simpa only [radialGradient_dot,orbitGenerator4,a,b] using hz

def meridianOrbitGram5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (α : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => bilinForm5 (g (embed4_5 0 (S.meridianArc α)))
    (embed4_5 0 (orbitGenerator4 i (S.meridianArc α)))
    (embed4_5 0 (orbitGenerator4 j (S.meridianArc α)))

def meridianOrbitMixed5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (α : ℝ)
    (i : Fin 2) : ℝ :=
  bilinForm5 (g (embed4_5 0 (S.meridianArc α)))
    (embed4_5 0 (deriv S.meridianArc α))
    (embed4_5 0 (orbitGenerator4 i (S.meridianArc α)))

lemma meridianMetricPair_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5)
    {u v : ℝ→Vec4} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (fun α => bilinForm5 (g (embed4_5 0 (S.meridianArc α)))
      (embed4_5 0 (u α)) (embed4_5 0 (v α))) := by
  simp_rw [spatialG4_pair_eq]
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  have hG : ContDiff ℝ (⊤ : ℕ∞) (fun α => spatialG4 g (S.meridianArc α) i j) := by
    rw [←contDiffOn_univ]
    exact (spatialG4_smooth hg i j).comp S.smooth_meridianArc.contDiffOn
      (fun α _ => (meridianArc_mem_crossSectionSet3 S α).1)
  exact (hG.mul ((proj4CLM i).contDiff.comp hu)).mul ((proj4CLM j).contDiff.comp hv)

lemma meridianOrbitGram5_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) (i j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun α => meridianOrbitGram5 S g α i j) :=
  meridianMetricPair_smooth hg ((orbitGenerator4_smooth i).comp S.smooth_meridianArc)
    ((orbitGenerator4_smooth j).comp S.smooth_meridianArc)

lemma meridianOrbitMixed5_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun α => meridianOrbitMixed5 S g α i) :=
  meridianMetricPair_smooth hg (contDiff_deriv_top S.smooth_meridianArc)
    ((orbitGenerator4_smooth i).comp S.smooth_meridianArc)

lemma meridianOrbitGram_reflect {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    {c a b : ℝ} (hrefl : ∀ t,S.meridianArc (c-t)=rotT2_4 a b (S.meridianArc t))
    (t : ℝ) :
    meridianOrbitGram5 S g (c-t)=meridianOrbitGram5 S g t := by
  ext i j
  unfold meridianOrbitGram5
  rw [hrefl,orbitGenerator4_rot,orbitGenerator4_rot]
  exact D.section_metric_torus_invariant (S.meridianArc t)
    (meridianArc_mem_crossSectionSet3 S t) a b _ _
    (orbitGenerator4_tangent S (meridianArc_mem_crossSectionSet3 S t) i)
    (orbitGenerator4_tangent S (meridianArc_mem_crossSectionSet3 S t) j)

lemma meridianArc_deriv_reflect {S : CompactT2HorizonShell3} {c a b : ℝ}
    (hrefl : ∀ t,S.meridianArc (c-t)=rotT2_4 a b (S.meridianArc t)) (t : ℝ) :
    deriv S.meridianArc (c-t)= -rotT2_4 a b (deriv S.meridianArc t) := by
  have hl := ((S.smooth_meridianArc.differentiable (by simp) (c-t)).hasDerivAt).scomp t
    ((hasDerivAt_const t c).fun_sub (hasDerivAt_id t))
  have hr := (rotationCLM a b).hasFDerivAt.comp_hasDerivAt t
    ((S.smooth_meridianArc.differentiable (by simp) t).hasDerivAt)
  have he : (fun t => S.meridianArc (c-t))=fun t => rotationCLM a b (S.meridianArc t) :=
    funext fun t => (hrefl t).trans (rotationCLM_apply a b _).symm
  change HasDerivAt (fun t => S.meridianArc (c-t)) _ t at hl
  rw [he] at hl
  have hh := hl.unique hr
  simp [rotationCLM_apply] at hh
  exact neg_eq_iff_eq_neg.mp hh

lemma meridianOrbitMixed_reflect {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    {c a b : ℝ} (hrefl : ∀ t,S.meridianArc (c-t)=rotT2_4 a b (S.meridianArc t))
    (t : ℝ) (i : Fin 2) :
    meridianOrbitMixed5 S g (c-t) i= -meridianOrbitMixed5 S g t i := by
  unfold meridianOrbitMixed5
  rw [meridianArc_deriv_reflect hrefl,hrefl,orbitGenerator4_rot]
  have he : ∀ v : Vec4,embed4_5 0 (-v)= -embed4_5 0 v := by
    intro v; ext j; fin_cases j <;> simp [embed4_5,mkVec5]
  rw [he,show -embed4_5 0 (rotT2_4 a b (deriv S.meridianArc t))=
    (-1:ℝ) • embed4_5 0 (rotT2_4 a b (deriv S.meridianArc t)) by simp,
    bilinForm5_smul_left,neg_one_mul]
  rw [D.section_metric_torus_invariant (S.meridianArc t) (meridianArc_mem_crossSectionSet3 S t)
    a b _ _ (inner_gradR4_deriv_meridianArc S t)
    (orbitGenerator4_tangent S (meridianArc_mem_crossSectionSet3 S t) i)]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
