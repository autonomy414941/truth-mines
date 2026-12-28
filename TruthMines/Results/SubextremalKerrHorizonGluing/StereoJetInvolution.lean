module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarExtension
public import TruthMines.Results.SubextremalKerrHorizonGluing.SphereNonlinear
public import TruthMines.Results.SubextremalKerrHorizonGluing.RicciCovariance

/-!
# Sobolev representatives and the chart involution
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition TruthMines.BlackHoleUniqueness

/-!
## Real smooth local angular data as Sobolev parameter families

The two chart descriptions may be joined outside an inner disk using
their exact transformation law. A smooth global three-variable
function of time and the two angular coordinates then acts on the
actual Sobolev sphere by the existing superposition theorem.
-/

section SmoothChartRep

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

end SmoothChartRep

/-!
## Sobolev representatives for the exact transverse collar jets

The native chart jet transforms to the other chart by the actual
time-independent stereographic pullback, including the inverse
Jacobian for contravariant shift components.
-/

section JetChartRep

def jetComponent (J : DoubleNullJetData4) : Fin 19→Vec4→ℝ :=
  ![J.Ω₀,J.g22,J.g23,J.g33,J.b12,J.b13,J.k22,J.k23,J.k33,J.w1,J.b22,J.b23,J.h22,J.h23,J.h33,J.w2,J.b32,J.b33,J.tau3]

lemma jetComponent_cd {r : ℕ} {a b : ℝ} {J : DoubleNullJetData4}
    (h : JetDataContDiffOn4 r a b J) (i : Fin 19) :
    ContDiffOn ℝ (r:WithTop ℕ∞) (jetComponent J i) (cylH4 a b) := by
  fin_cases i
  · exact h.hΩ₀
  · exact h.hg22
  · exact h.hg23
  · exact h.hg33
  · exact h.hb12
  · exact h.hb13
  · exact h.hk22
  · exact h.hk23
  · exact h.hk33
  · exact h.hw1
  · exact h.hb22
  · exact h.hb23
  · exact h.hh22
  · exact h.hh23
  · exact h.hh33
  · exact h.hw2
  · exact h.hb32
  · exact h.hb33
  · exact h.htau3

lemma jetComponent_eq {U : Set Vec4} {J K : DoubleNullJetData4}
    (h : JetDataEqOn4 U J K) {z : Vec4} (hz : z∈U) (i : Fin 19) :
    jetComponent J i z=jetComponent K i z := by
  fin_cases i
  · exact (h z hz).1
  · exact (h z hz).2.1
  · exact (h z hz).2.2.1
  · exact (h z hz).2.2.2.1
  · exact (h z hz).2.2.2.2.1
  · exact (h z hz).2.2.2.2.2.1
  · exact (h z hz).2.2.2.2.2.2.1
  · exact (h z hz).2.2.2.2.2.2.2.1
  · exact (h z hz).2.2.2.2.2.2.2.2.1
  · exact (h z hz).2.2.2.2.2.2.2.2.2.1
  · exact (h z hz).2.2.2.2.2.2.2.2.2.2.1
  · exact (h z hz).2.2.2.2.2.2.2.2.2.2.2.1
  · exact (h z hz).2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (h z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (h z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (h z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (h z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (h z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (h z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem stereoChartComponent_smooth {v_lo v_hi : ℝ}
    {J_S : DoubleNullJetData4} (hJ_S : ∀ i,ContDiffOn ℝ ∞ (jetComponent J_S i) (cylH4 v_lo v_hi))
    (i : Fin 19) :
    ContDiffOn ℝ ∞ (jetComponent (stereoPullbackJetData4 J_S) i) (outerCylinder v_lo v_hi) := by
  let Ua := outerCylinder v_lo v_hi
  have hρ_ne : ∀ z ∈ Ua, (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 :=
    fun z hz=>ne_of_gt (by have hh:=hz.2; change 1/4<(z 2)^2+(z 3)^2 at hh; linarith)
  have hρ2_ne : ∀ z ∈ Ua, ((z 2) ^ 2 + (z 3) ^ 2) ^ 2 ≠ 0 :=
    fun z hz => pow_ne_zero 2 (hρ_ne z hz)
  have hS_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) stereoTransition4 Ua :=
    contDiffOn_stereoTransition4.mono fun z hz => hρ_ne z hz
  have hS_maps : MapsTo stereoTransition4 Ua (cylH4 v_lo v_hi) :=
    by
      intro z hz
      have h := stereoTransition4_sq_sum (hρ_ne z hz)
      refine ⟨by simpa [stereoTransition4] using hz.1,?_⟩
      rw [h,div_lt_iff₀ (by have hh:=hz.2; change 1/4<(z 2)^2+(z 3)^2 at hh; linarith)]
      have hh:=hz.2
      change 1/4<(z 2)^2+(z 3)^2 at hh
      linarith
  have hc2 := contDiffOn_coord4 (n := (∞ : WithTop ℕ∞)) 2 Ua
  have hc3 := contDiffOn_coord4 (n := (∞ : WithTop ℕ∞)) 3 Ua
  have hρ_sq := ((hc2.pow 2).add (hc3.pow 2)).pow 2
  have hm22 : ContDiffOn ℝ (∞ : WithTop ℕ∞) stereoJac22 Ua :=
    ((hc3.pow 2).sub (hc2.pow 2)).div hρ_sq hρ2_ne
  have hm23 : ContDiffOn ℝ (∞ : WithTop ℕ∞) stereoJac23 Ua :=
    (((contDiffOn_const (c := (-2 : ℝ))).mul hc2).mul hc3).div hρ_sq hρ2_ne
  have hm33 : ContDiffOn ℝ (∞ : WithTop ℕ∞) stereoJac33 Ua :=
    ((hc2.pow 2).sub (hc3.pow 2)).div hρ_sq hρ2_ne
  have hn22 : ContDiffOn ℝ (∞ : WithTop ℕ∞) stereoInvJac22 Ua :=
    (hc3.pow 2).sub (hc2.pow 2)
  have hn23 : ContDiffOn ℝ (∞ : WithTop ℕ∞) stereoInvJac23 Ua :=
    ((contDiffOn_const (c := (-2 : ℝ))).mul hc2).mul hc3
  have hn33 : ContDiffOn ℝ (∞ : WithTop ℕ∞) stereoInvJac33 Ua :=
    (hc2.pow 2).sub (hc3.pow 2)
  have hvec : ∀ {v2 v3 : Vec4 → ℝ},
      ContDiffOn ℝ (∞ : WithTop ℕ∞) v2 (cylH4 v_lo v_hi) →
      ContDiffOn ℝ (∞ : WithTop ℕ∞) v3 (cylH4 v_lo v_hi) →
      ContDiffOn ℝ (∞ : WithTop ℕ∞) (stereoPullVec2 v2 v3) Ua ∧
      ContDiffOn ℝ (∞ : WithTop ℕ∞) (stereoPullVec3 v2 v3) Ua := by
    intro v2 v3 hv2 hv3
    have hs2 := hv2.comp hS_cd hS_maps
    have hs3 := hv3.comp hS_cd hS_maps
    exact ⟨(hn22.mul hs2).add (hn23.mul hs3), (hn23.mul hs2).add (hn33.mul hs3)⟩
  have hsym : ∀ {t22 t23 t33 : Vec4 → ℝ},
      ContDiffOn ℝ (∞ : WithTop ℕ∞) t22 (cylH4 v_lo v_hi) →
      ContDiffOn ℝ (∞ : WithTop ℕ∞) t23 (cylH4 v_lo v_hi) →
      ContDiffOn ℝ (∞ : WithTop ℕ∞) t33 (cylH4 v_lo v_hi) →
      ContDiffOn ℝ (∞ : WithTop ℕ∞) (stereoPullSym22 t22 t23 t33) Ua ∧
      ContDiffOn ℝ (∞ : WithTop ℕ∞) (stereoPullSym23 t22 t23 t33) Ua ∧
      ContDiffOn ℝ (∞ : WithTop ℕ∞) (stereoPullSym33 t22 t23 t33) Ua := by
    intro t22 t23 t33 ht22 ht23 ht33
    have hs22 := ht22.comp hS_cd hS_maps
    have hs23 := ht23.comp hS_cd hS_maps
    have hs33 := ht33.comp hS_cd hS_maps
    refine ⟨(((hm22.pow 2).mul hs22).add
              ((((contDiffOn_const (c := (2 : ℝ))).mul hm22).mul hm23).mul hs23)).add
              ((hm23.pow 2).mul hs33),
            (((hm22.mul hm23).mul hs22).add
              (((hm22.mul hm33).add (hm23.pow 2)).mul hs23)).add
              ((hm23.mul hm33).mul hs33),
            (((hm23.pow 2).mul hs22).add
              ((((contDiffOn_const (c := (2 : ℝ))).mul hm23).mul hm33).mul hs23)).add
              ((hm33.pow 2).mul hs33)⟩
  obtain ⟨hg22,hg23,hg33⟩ := hsym (hJ_S 1) (hJ_S 2) (hJ_S 3)
  obtain ⟨hb12,hb13⟩ := hvec (hJ_S 4) (hJ_S 5)
  obtain ⟨hk22,hk23,hk33⟩ := hsym (hJ_S 6) (hJ_S 7) (hJ_S 8)
  obtain ⟨hb22,hb23⟩ := hvec (hJ_S 10) (hJ_S 11)
  obtain ⟨hh22,hh23,hh33⟩ := hsym (hJ_S 12) (hJ_S 13) (hJ_S 14)
  obtain ⟨hb32,hb33⟩ := hvec (hJ_S 16) (hJ_S 17)
  fin_cases i
  · exact (hJ_S 0).comp hS_cd hS_maps
  · exact hg22
  · exact hg23
  · exact hg33
  · exact hb12
  · exact hb13
  · exact hk22
  · exact hk23
  · exact hk33
  · exact (hJ_S 9).comp hS_cd hS_maps
  · exact hb22
  · exact hb23
  · exact hh22
  · exact hh23
  · exact hh33
  · exact (hJ_S 15).comp hS_cd hS_maps
  · exact hb32
  · exact hb33
  · exact (hJ_S 18).comp hS_cd hS_maps

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch} {s : ℕ}

theorem jetComponent_rep {l u a δ : ℝ} (hδ : 0<δ)
    (hl : l<a-2*δ) (hu : a+2*δ<u) (hP₁ : a-δ≤P.lo) (hP₂ : P.hi≤a+δ)
    {J : Bool→DoubleNullJetData4}
    (hJ : ∀ c r,JetDataContDiffOn4 r l u (J c))
    (hcompat : ∀ c,JetDataEqOn4 (annulusCylH4 l u (1/4)) (J c) (stereoPullbackJetData4 (J (!c))))
    (hfix : ∀ c,JetDataProjInvOn4 (cylH4 l u) (J c)) (i : Fin 19) :
    Rep (X:=X) P s (fun _=>jetComponent (J P.chart) i) := by
  have hcd (c : Bool) (j : Fin 19) : ContDiffOn ℝ ∞ (jetComponent (J c) j) (cylH4 l u) := by
    rw [contDiffOn_infty]
    exact fun r=>jetComponent_cd (hJ c r) j
  apply Rep.of_twoLocalCharts (X:=X) (P:=P) (s:=s) hδ hl hu hP₁ hP₂ (hcd P.chart i)
    (stereoChartComponent_smooth (hcd (!P.chart)) i)
  · exact fun z hz=>jetComponent_eq (hcompat P.chart) hz i
  · intro z hz
    have h := hfix P.chart z hz
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end JetChartRep

/-! ## The exact chart pullback is an involution away from the pole -/

lemma stereo_involution4 {z : Vec4} (h : (z 2)^2+(z 3)^2≠0) :
    stereoTransition4 (stereoTransition4 z)=z := by
  have hs := stereoTransition4_sq_sum h
  ext i; fin_cases i
  · simp [stereoTransition4]
  · simp [stereoTransition4]
  · change stereoTransition4 z 2/((stereoTransition4 z 2)^2+(stereoTransition4 z 3)^2)=z 2
    rw [hs]
    simp [stereoTransition4,h]
  · change stereoTransition4 z 3/((stereoTransition4 z 2)^2+(stereoTransition4 z 3)^2)=z 3
    rw [hs]
    simp [stereoTransition4,h]

lemma stereo_pullback_at_involution (J : DoubleNullJetData4) {z : Vec4}
    (h : (z 2)^2+(z 3)^2≠0) (i : Fin 19) :
    jetComponent (stereoPullbackJetData4 (stereoPullbackJetData4 J)) i z=jetComponent J i z := by
  have hτ := stereo_involution4 h
  have hs := stereoTransition4_sq_sum h
  have m₂ : stereoJac22 (stereoTransition4 z)=stereoInvJac22 z := by
    unfold stereoJac22 stereoInvJac22
    rw [hs]
    simp only [stereoTransition4,mkVec4_two,mkVec4_three]
    field_simp [h]
  have m₃ : stereoJac23 (stereoTransition4 z)=stereoInvJac23 z := by
    unfold stereoJac23 stereoInvJac23
    rw [hs]
    simp only [stereoTransition4,mkVec4_two,mkVec4_three]
    field_simp [h]
  have m₄ : stereoJac33 (stereoTransition4 z)=stereoInvJac33 z := by
    unfold stereoJac33 stereoInvJac33
    rw [hs]
    simp only [stereoTransition4,mkVec4_two,mkVec4_three]
    field_simp [h]
  have n₂ : stereoInvJac22 (stereoTransition4 z)=stereoJac22 z := by
    unfold stereoInvJac22 stereoJac22
    simp only [stereoTransition4,mkVec4_two,mkVec4_three]
    field_simp [h]
  have n₃ : stereoInvJac23 (stereoTransition4 z)=stereoJac23 z := by
    unfold stereoInvJac23 stereoJac23
    simp only [stereoTransition4,mkVec4_two,mkVec4_three]
    field_simp [h]
  have n₄ : stereoInvJac33 (stereoTransition4 z)=stereoJac33 z := by
    unfold stereoInvJac33 stereoJac33
    simp only [stereoTransition4,mkVec4_two,mkVec4_three]
    field_simp [h]
  fin_cases i <;>
    simp [jetComponent,stereoPullbackJetData4,stereoPullSym22,stereoPullSym23,stereoPullSym33,
      stereoPullVec2,stereoPullVec3,m₂,m₃,m₄,n₂,n₃,n₄,hτ] <;>
    simp [stereoJac22,stereoJac23,stereoJac33,stereoInvJac22,stereoInvJac23,stereoInvJac33] <;>
    (try field_simp [h]) <;> ring

lemma jetComponent_stereo_congr {J K : DoubleNullJetData4} {z : Vec4}
    (he : ∀ j,jetComponent J j (stereoTransition4 z)=jetComponent K j (stereoTransition4 z)) (i : Fin 19) :
    jetComponent (stereoPullbackJetData4 J) i z=jetComponent (stereoPullbackJetData4 K) i z := by
  have h0 : J.Ω₀ (stereoTransition4 z)=K.Ω₀ (stereoTransition4 z) := he 0
  have h1 : J.g22 (stereoTransition4 z)=K.g22 (stereoTransition4 z) := he 1
  have h2 : J.g23 (stereoTransition4 z)=K.g23 (stereoTransition4 z) := he 2
  have h3 : J.g33 (stereoTransition4 z)=K.g33 (stereoTransition4 z) := he 3
  have h4 : J.b12 (stereoTransition4 z)=K.b12 (stereoTransition4 z) := he 4
  have h5 : J.b13 (stereoTransition4 z)=K.b13 (stereoTransition4 z) := he 5
  have h6 : J.k22 (stereoTransition4 z)=K.k22 (stereoTransition4 z) := he 6
  have h7 : J.k23 (stereoTransition4 z)=K.k23 (stereoTransition4 z) := he 7
  have h8 : J.k33 (stereoTransition4 z)=K.k33 (stereoTransition4 z) := he 8
  have h9 : J.w1 (stereoTransition4 z)=K.w1 (stereoTransition4 z) := he 9
  have h10 : J.b22 (stereoTransition4 z)=K.b22 (stereoTransition4 z) := he 10
  have h11 : J.b23 (stereoTransition4 z)=K.b23 (stereoTransition4 z) := he 11
  have h12 : J.h22 (stereoTransition4 z)=K.h22 (stereoTransition4 z) := he 12
  have h13 : J.h23 (stereoTransition4 z)=K.h23 (stereoTransition4 z) := he 13
  have h14 : J.h33 (stereoTransition4 z)=K.h33 (stereoTransition4 z) := he 14
  have h15 : J.w2 (stereoTransition4 z)=K.w2 (stereoTransition4 z) := he 15
  have h16 : J.b32 (stereoTransition4 z)=K.b32 (stereoTransition4 z) := he 16
  have h17 : J.b33 (stereoTransition4 z)=K.b33 (stereoTransition4 z) := he 17
  have h18 : J.tau3 (stereoTransition4 z)=K.tau3 (stereoTransition4 z) := he 18
  fin_cases i <;>
    simp [jetComponent,stereoPullbackJetData4,stereoPullSym22,stereoPullSym23,stereoPullSym33,
      stereoPullVec2,stereoPullVec3,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]

theorem stereoCompatibility_both {a b : ℝ} {J : Bool→DoubleNullJetData4}
    (h : JetDataEqOn4 (annulusCylH4 a b (1/4)) (J true) (stereoPullbackJetData4 (J false))) :
    ∀ c,JetDataEqOn4 (annulusCylH4 a b (1/4)) (J c) (stereoPullbackJetData4 (J (!c))) := by
  intro c
  cases c
  · intro z hz
    have hn : (z 2)^2+(z 3)^2≠0 := by linarith [hz.2]
    have hτ : stereoTransition4 z∈annulusCylH4 a b (1/4) := stereoTransition4_mem_cylH4_of_annulus hz
    have H (i : Fin 19) : jetComponent (J false) i z=
        jetComponent (stereoPullbackJetData4 (J true)) i z := by
      rw [← stereo_pullback_at_involution (J false) hn i]
      exact (jetComponent_stereo_congr (fun j=>jetComponent_eq h hτ j) i).symm
    exact ⟨H 0,H 1,H 2,H 3,H 4,H 5,H 6,H 7,H 8,H 9,H 10,H 11,H 12,H 13,H 14,H 15,H 16,H 17,H 18⟩
  · exact h

end TruthMines.SubextremalKerrHorizonGluing.Collar
