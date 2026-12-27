module

public import TruthMines.Results.SubextremalKerrHorizonGluing.RotatingPoleTensor
public import TruthMines.Results.SubextremalKerrHorizonGluing.LocalTorsionDecomposition

/-!
# Compact nonlinear metric pulses on the sphere

A smooth source-chart amplitude with compact support defines a true
two-chart angular tensor. The opposite pole is exactly round, the
transition is the genuine conformal Jacobian pullback, and the
determinant and positivity are preserved.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation

open TruthMines.BlackHoleUniqueness Correction

def roundMetric (p : Pt2) : Fin 3→ℝ :=
  roundAreaWeight2 p•(![1,0,1]:Fin 3→ℝ)

lemma roundMetric_pull {p : Pt2} (hp : normSq2 p≠0) :
    pullAngular p (roundMetric (stereoTransition2 p))=roundMetric p := by
  obtain ⟨h₁,h₂⟩ := stereoJac2D_orthog hp
  change roundAreaWeight2 (stereoTransition2 p)*(1/(normSq2 p)^2)=roundAreaWeight2 p at h₂
  unfold roundMetric
  rw [pullAngular_smul]
  funext i
  fin_cases i
  · simpa [pullAngular,Pi.smul_apply,smul_eq_mul,← h₁] using h₂
  · simp [pullAngular,Pi.smul_apply,smul_eq_mul]
  · simpa [pullAngular,Pi.smul_apply,smul_eq_mul,← h₁,add_comm] using h₂

lemma roundMetric_det (p : Pt2) :
    angularDet (roundMetric p)=(roundAreaWeight2 p)^2 := by
  simp [roundMetric,angularDet,Pi.smul_apply,smul_eq_mul]
  ring

lemma pullAngular_pos {p : Pt2} (hp : normSq2 p≠0) {v : Fin 3→ℝ}
    (hl : 0<v 0) (hd : 0<angularDet v) :
    0<pullAngular p v 0 := by
  let j := stereoJac2D11 p
  let k := stereoJac2D12 p
  have h : v 0*pullAngular p v 0=(v 0*j+v 1*k)^2+angularDet v*k^2 := by
    simp [pullAngular,angularDet,j,k]; ring
  have hjk : 0<j^2+k^2 := by dsimp [j,k]; rw [(stereoJac2D_orthog hp).1]; positivity
  have hpos : 0<(v 0*j+v 1*k)^2+angularDet v*k^2 := by
    by_cases hk : k=0
    · rw [hk,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,mul_zero,add_zero,add_zero]
      have hj : j≠0 := by intro h; simp [h,hk] at hjk
      exact sq_pos_of_ne_zero (mul_ne_zero hl.ne' hj)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hk))
  exact pos_of_mul_pos_right (h ▸ hpos) hl.le

def sourceMetric (A : Pt2→ℝ) (a χ : ℝ) (p : Pt2) : Fin 3→ℝ :=
  roundAreaWeight2 p•regularShape (A p*a) χ

lemma sourceMetric_zero {A : Pt2→ℝ} {p : Pt2} (hA : A p=0) (a χ : ℝ) :
    sourceMetric A a χ p=roundMetric p := by
  unfold sourceMetric roundMetric
  rw [hA,zero_mul,regularShape_eq,show Real.arsinh 0=0 by simp,shape_zero]

lemma sourceMetric_det (A : Pt2→ℝ) (a χ : ℝ) (p : Pt2) :
    angularDet (sourceMetric A a χ p)=(roundAreaWeight2 p)^2 := by
  unfold sourceMetric
  rw [regularShape_eq]
  have h := shape_det (Real.arsinh (A p*a)) χ
  simp [angularDet,Pi.smul_apply,smul_eq_mul]
  linear_combination (roundAreaWeight2 p)^2*h

lemma sourceMetric_pos (A : Pt2→ℝ) (a χ : ℝ) (p : Pt2) :
    0<sourceMetric A a χ p 0 := by
  unfold sourceMetric
  rw [regularShape_eq]
  exact mul_pos (roundAreaWeight2_pos p) (shape_pos _ _)

def compactMetric (source c : Bool) (A : Pt2→ℝ) (a χ : ℝ) (p : Pt2) : Fin 3→ℝ :=
  if c=source then sourceMetric A a χ p
  else if normSq2 p=0 then roundMetric p
  else pullAngular p (sourceMetric A a χ (stereoTransition2 p))

lemma compactMetric_other_round {source c : Bool} (h : c≠source) {A : Pt2→ℝ}
    (hz : ∀ p,3≤normSq2 p→ A p=0) (a χ : ℝ) {p : Pt2} (hp : normSq2 p≤1/3) :
    compactMetric source c A a χ p=roundMetric p := by
  unfold compactMetric
  rw [if_neg h]
  by_cases h₀ : normSq2 p=0
  · rw [if_pos h₀]
  · rw [if_neg h₀,sourceMetric_zero (hz _ (by
      rw [normSq2_stereoTransition2 h₀]
      exact (le_div_iff₀ (lt_of_le_of_ne (normSq2_nonneg p) (Ne.symm h₀))).mpr (by linarith))),
      roundMetric_pull h₀]

theorem compactMetric_transition (source : Bool) (A : Pt2→ℝ) (a χ : ℝ)
    {p : Pt2} (hp : normSq2 p≠0) :
    compactMetric source true A a χ p=
      pullAngular p (compactMetric source false A a χ (stereoTransition2 p)) := by
  have hs : normSq2 (stereoTransition2 p)≠0 := by rw [normSq2_stereoTransition2 hp]; positivity
  cases source
  · simp [compactMetric,hp]
  · simp [compactMetric,hs,stereoTransition2_involutive hp,pullAngular_inverse hp]

theorem compactMetric_pos (source c : Bool) (A : Pt2→ℝ) (a χ : ℝ) (p : Pt2) :
    0<compactMetric source c A a χ p 0 := by
  unfold compactMetric
  split
  · exact sourceMetric_pos _ _ _ _
  · split
    · simpa [roundMetric,Pi.smul_apply,smul_eq_mul] using roundAreaWeight2_pos p
    · rename_i hp
      exact pullAngular_pos hp (sourceMetric_pos _ _ _ _) (by rw [sourceMetric_det]; exact sq_pos_of_ne_zero (roundAreaWeight2_pos _).ne')

theorem compactMetric_det (source c : Bool) (A : Pt2→ℝ) (a χ : ℝ) (p : Pt2) :
    angularDet (compactMetric source c A a χ p)=(roundAreaWeight2 p)^2 := by
  unfold compactMetric
  split
  · exact sourceMetric_det _ _ _ _
  · split
    · exact roundMetric_det _
    · rename_i hp
      rw [angularDet_pull,sourceMetric_det,← roundMetric_det,← angularDet_pull,roundMetric_pull hp,roundMetric_det]

lemma sourceMetric_smooth {A : Pt2→ℝ} (hA : ContDiff ℝ smoothOrder A)
    {a χ : ℝ→ℝ} (ha : ContDiff ℝ smoothOrder a) (hχ : ContDiff ℝ smoothOrder χ) (i : Fin 3) :
    ContDiff ℝ smoothOrder (fun q : ℝ×Pt2=>sourceMetric A (a q.1) (χ q.1) q.2 i) := by
  have h₀ := (hA.comp contDiff_snd).mul (ha.comp contDiff_fst :
    ContDiff ℝ smoothOrder (fun q : ℝ×Pt2=>a q.1))
  have h₁ : ContDiff ℝ smoothOrder (fun q : ℝ×Pt2=>Real.sqrt (1+(A q.2*a q.1)^2)) :=
    (contDiff_const.add (h₀.pow 2)).sqrt (fun _=>by positivity)
  have h₂ := hχ.comp (contDiff_fst : ContDiff ℝ smoothOrder (Prod.fst : ℝ×Pt2→ℝ))
  have h₃ := contDiff_roundAreaWeight2.comp (contDiff_snd : ContDiff ℝ smoothOrder (Prod.snd : ℝ×Pt2→Pt2))
  fin_cases i <;> simp only [sourceMetric,regularShape,Pi.smul_apply,smul_eq_mul]
  · exact h₃.mul (h₁.add (h₀.mul h₂.cos))
  · exact h₃.mul (h₀.mul h₂.sin)
  · exact h₃.mul (h₁.sub (h₀.mul h₂.cos))

/-- The actual smooth global angular tensor, for arbitrary smooth
compactly supported amplitudes and time profiles. -/
theorem compactMetric_smooth (source c : Bool) {A : Pt2→ℝ} (hA : ContDiff ℝ smoothOrder A)
    (hz : ∀ p,3≤normSq2 p→ A p=0)
    {a χ : ℝ→ℝ} (ha : ContDiff ℝ smoothOrder a) (hχ : ContDiff ℝ smoothOrder χ) (i : Fin 3) :
    ContDiff ℝ smoothOrder (fun q : ℝ×Pt2=>compactMetric source c A (a q.1) (χ q.1) q.2 i) := by
  by_cases hc : c=source
  · simpa [compactMetric,hc] using sourceMetric_smooth hA ha hχ i
  · apply contDiff_iff_contDiffAt.mpr
    intro q
    have hn : Continuous (fun q : ℝ×Pt2=>normSq2 q.2) := by unfold normSq2; fun_prop
    by_cases hp : normSq2 q.2=0
    · have he : (fun u : ℝ×Pt2=>compactMetric source c A (a u.1) (χ u.1) u.2 i)=ᶠ[𝓝 q]
          fun u=>roundMetric u.2 i := by
        have ho : IsOpen {u : ℝ×Pt2|normSq2 u.2<1/3} := isOpen_lt hn continuous_const
        filter_upwards [ho.mem_nhds (by simp [hp])] with u hu
        exact congrFun (compactMetric_other_round hc hz _ _ (le_of_lt hu)) i
      apply ContDiffAt.congr_of_eventuallyEq _ he
      have hR : ContDiffAt ℝ smoothOrder (fun u : ℝ×Pt2=>roundAreaWeight2 u.2) q :=
        (contDiff_roundAreaWeight2.comp contDiff_snd).contDiffAt
      fin_cases i
      · change ContDiffAt ℝ smoothOrder (fun u : ℝ×Pt2=>roundAreaWeight2 u.2*1) q
        exact hR.mul contDiffAt_const
      · change ContDiffAt ℝ smoothOrder (fun u : ℝ×Pt2=>roundAreaWeight2 u.2*(0:ℝ)) q
        exact hR.mul contDiffAt_const
      · change ContDiffAt ℝ smoothOrder (fun u : ℝ×Pt2=>roundAreaWeight2 u.2*1) q
        exact hR.mul contDiffAt_const
    · have ho : IsOpen {u : Pt2|normSq2 u≠0} :=
        isOpen_ne_fun (by unfold normSq2; fun_prop) continuous_const
      have ht := (contDiffOn_stereoTransition2 (s:={u : Pt2|normSq2 u≠0}) (fun _ h=>h)).contDiffAt
        (ho.mem_nhds hp)
      have hT : ContDiffAt ℝ smoothOrder (fun u : ℝ×Pt2=>(u.1,stereoTransition2 u.2)) q :=
        contDiff_fst.contDiffAt.prodMk (ht.comp q contDiff_snd.contDiffAt)
      have hS (j : Fin 3) : ContDiffAt ℝ smoothOrder
          (fun u : ℝ×Pt2=>sourceMetric A (a u.1) (χ u.1) (stereoTransition2 u.2) j) q := by
        have hb : ContDiffAt ℝ smoothOrder (fun u : ℝ×Pt2=>sourceMetric A (a u.1) (χ u.1) u.2 j)
            (q.1,stereoTransition2 q.2) := (sourceMetric_smooth hA ha hχ j).contDiffAt
        exact hb.comp q hT
      have hN : ContDiffAt ℝ smoothOrder (fun u : ℝ×Pt2=>normSq2 u.2) q := by
        unfold normSq2; fun_prop
      have hj : ContDiffAt ℝ smoothOrder (fun u : ℝ×Pt2=>stereoJac2D11 u.2) q := by
        unfold stereoJac2D11
        exact (((contDiff_snd.snd.contDiffAt).pow 2).sub ((contDiff_snd.fst.contDiffAt).pow 2)).div
          (hN.pow 2) (pow_ne_zero _ hp)
      have hk : ContDiffAt ℝ smoothOrder (fun u : ℝ×Pt2=>stereoJac2D12 u.2) q := by
        unfold stereoJac2D12
        exact ((contDiffAt_const.mul contDiff_snd.fst.contDiffAt).mul contDiff_snd.snd.contDiffAt).div
          (hN.pow 2) (pow_ne_zero _ hp)
      have he : (fun u : ℝ×Pt2=>compactMetric source c A (a u.1) (χ u.1) u.2 i)=ᶠ[𝓝 q]
          fun u=>pullAngular u.2 (sourceMetric A (a u.1) (χ u.1) (stereoTransition2 u.2)) i := by
        filter_upwards [(isOpen_ne_fun hn continuous_const).mem_nhds hp] with u hu
        simp [compactMetric,hc,hu]
      apply ContDiffAt.congr_of_eventuallyEq _ he
      fin_cases i <;> simp [pullAngular] <;> fun_prop

end TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation
