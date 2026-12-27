module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarExtension
public import TruthMines.Results.SubextremalKerrHorizonGluing.SphereNonlinear

/-!
# Real smooth local angular data as Sobolev parameter families

The two chart descriptions may be joined outside an inner disk using
their exact transformation law. A smooth global three-variable
function of time and the two angular coordinates then acts on the
actual Sobolev sphere by the existing superposition theorem.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {P : Patch} {s : ℕ}

theorem Rep.of_globalChartSmooth {F : ℝ×Pt2→ℝ} (hF : ContDiff ℝ ∞ F) :
    Rep (X:=X) P s (fun _ z=>F (z 1,angle z)) := by
  let H₁ := smoothToSphereH (s+5) (Disk.extend P.chart (contDiff_fst : ContDiff ℝ smoothOrder (fun p:Pt2=>p.1)))
  let H₂ := smoothToSphereH (s+5) (Disk.extend P.chart (contDiff_snd : ContDiff ℝ smoothOrder (fun p:Pt2=>p.2)))
  let V (q : X×ℝ) : Fin 3→H s := ![q.2•sphereOneH (s+5),H₁,H₂]
  have hV : ContDiff ℝ ∞ V := by
    apply contDiff_pi.mpr
    intro i; fin_cases i
    · exact contDiff_snd.smul contDiff_const
    · exact contDiff_const
    · exact contDiff_const
  let G (r : Fin 3→ℝ) := F (r 0,(r 1,r 2))
  have hG : ContDiff ℝ smoothOrder G := by
    unfold G
    exact hF.comp (by fun_prop)
  let U (q : X×ℝ) := lift (s:=s+5) (by omega) hG (V q)
  have hU : ContDiff ℝ ∞ U := (smooth_lift (s:=s+5) (by omega) hG).comp hV
  refine ⟨U,hU,near_iff.mpr (Eventually.of_forall fun x z hz=>?_ )⟩
  unfold read U
  rw [eval_lift]
  have he : (fun i=>eval (s:=s+5) (by omega) P.chart (angle z) (V (x,z 1) i))=
      ![z 1,(angle z).1,(angle z).2] := by
    funext i
    have hp : normSq2 (angle z)<4 := hz.1.2
    fin_cases i
    · simp [V,map_smul,eval_apply,evalChartH_sphereOneH]
    · simp [V,H₁,eval_smooth,Disk.extend_same _ _ hp]
    · simp [V,H₂,eval_smooth,Disk.extend_same _ _ hp]
  rw [he]
  rfl

def smoothCutCoordinates (q : ℝ×Pt2) : Vec4 := mkVec4 0 q.1 q.2.1 q.2.2

lemma smoothCutCoordinates_cd : ContDiff ℝ ∞ smoothCutCoordinates := by
  have he : smoothCutCoordinates=(fun q:ℝ×Pt2=>q.1•basisVec4 1+q.2.1•basisVec4 2+q.2.2•basisVec4 3) := by
    funext q
    ext i; fin_cases i <;> simp [smoothCutCoordinates,basisVec4_apply]
  rw [he]
  exact ((contDiff_fst.smul contDiff_const).add
    ((contDiff_fst.comp contDiff_snd).smul contDiff_const)).add
    ((contDiff_snd.comp contDiff_snd).smul contDiff_const)

def outerCylinder (l u : ℝ) : Set Vec4 :=
  {z | z 1∈Ioo l u ∧ 1/4<normSq2 (angle z)}

lemma isOpen_outerCylinder (l u : ℝ) : IsOpen (outerCylinder l u) :=
  (isOpen_Ioo.preimage (coordCLM4 1).continuous).inter
    (isOpen_lt continuous_const (Disk.norm_smooth.continuous.comp angle_smooth.continuous))

theorem Rep.of_twoLocalCharts {l u a δ : ℝ} (hδ : 0<δ)
    (hl : l<a-2*δ) (hu : a+2*δ<u) (hP₁ : a-δ≤P.lo) (hP₂ : P.hi≤a+δ)
    {f g : Vec4→ℝ}
    (hf : ContDiffOn ℝ ∞ f (cylH4 l u))
    (hg : ContDiffOn ℝ ∞ g (outerCylinder l u))
    (he : ∀ z∈annulusCylH4 l u (1/4),f z=g z)
    (hfix : ∀ z∈cylH4 l u,f (projH4 z)=f z) :
    Rep (X:=X) P s (fun _ z=>f z) := by
  let Ψ (q : ℝ×Pt2) := smoothCutCoordinates (collarClamp a δ q.1,q.2)
  have hΨ : ContDiff ℝ ∞ Ψ :=
    smoothCutCoordinates_cd.comp (((collarClamp_smooth a δ).comp contDiff_fst).prodMk contDiff_snd)
  let D₁ : Set (ℝ×Pt2) := {q | normSq2 q.2<4}
  let D₂ : Set (ℝ×Pt2) := {q | 1/4<normSq2 q.2}
  have ho₁ : IsOpen D₁ := isOpen_lt (Disk.norm_smooth.continuous.comp continuous_snd) continuous_const
  have ho₂ : IsOpen D₂ := isOpen_lt continuous_const (Disk.norm_smooth.continuous.comp continuous_snd)
  have htime (q : ℝ×Pt2) : (Ψ q) 1∈Ioo l u := by
    have h := abs_le.mp (collarClamp_range (a:=a) hδ q.1)
    change collarClamp a δ q.1∈Ioo l u
    exact ⟨by linarith,by linarith⟩
  have hmap₁ : MapsTo Ψ D₁ (cylH4 l u) := fun q hq=>⟨htime q,by simpa [Ψ,smoothCutCoordinates,angle,normSq2,D₁] using hq⟩
  have hmap₂ : MapsTo Ψ D₂ (outerCylinder l u) :=
    fun q hq=>⟨htime q,by simpa [Ψ,smoothCutCoordinates,angle,D₂] using hq⟩
  have hc₁ := hf.comp hΨ.contDiffOn hmap₁
  have hc₂ := hg.comp hΨ.contDiffOn hmap₂
  let F (q : ℝ×Pt2) := if normSq2 q.2<3 then f (Ψ q) else g (Ψ q)
  have hF₁ : EqOn F (f ∘ Ψ) D₁ := by
    intro q hq
    unfold F
    split
    · rfl
    · rename_i h
      exact (he (Ψ q) ⟨hmap₁ hq,(hmap₂ (show q∈D₂ by change 1/4<normSq2 q.2; linarith : q∈D₂)).2⟩).symm
  have hF₂ : EqOn F (g ∘ Ψ) D₂ := by
    intro q hq
    unfold F
    split
    · rename_i h
      exact he (Ψ q) ⟨hmap₁ (show q∈D₁ by change normSq2 q.2<4; linarith),(hmap₂ hq).2⟩
    · rfl
  have hF : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q∈D₁
    · have hn : ∀ᶠ r in 𝓝 q,r∈D₁ := ho₁.mem_nhds hq
      exact ((hc₁.contDiffAt (ho₁.mem_nhds hq))).congr_of_eventuallyEq
        (hn.mono hF₁)
    · have hq' : q∈D₂ := by
        change ¬normSq2 q.2<4 at hq
        change 1/4<normSq2 q.2
        linarith
      have hn : ∀ᶠ r in 𝓝 q,r∈D₂ := ho₂.mem_nhds hq'
      exact ((hc₂.contDiffAt (ho₂.mem_nhds hq'))).congr_of_eventuallyEq
        (hn.mono hF₂)
  apply (Rep.of_globalChartSmooth (X:=X) (P:=P) (s:=s) hF).congr
  filter_upwards [near_face (P:=P) (X:=X)] with q hq
  have hq₁ : (q.2 1,angle q.2)∈D₁ := hq.1.2
  rw [hF₁ hq₁]
  have ht : collarClamp a δ (q.2 1)=q.2 1 :=
    collarClamp_eq hδ (abs_le.mpr ⟨by linarith [hq.1.1.1],by linarith [hq.1.1.2]⟩)
  change f (mkVec4 0 (collarClamp a δ (q.2 1)) (q.2 2) (q.2 3))=f q.2
  rw [ht,← projH4_eq_mkVec4,projH4_eq_self hq.2]

end TruthMines.SubextremalKerrHorizonGluing.Collar

