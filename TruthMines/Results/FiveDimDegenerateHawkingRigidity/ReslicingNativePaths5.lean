/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingAmbientNormalized5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingClosedRangeEstimate5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

lemma compact_crossSection (S : CompactT2HorizonShell3) : IsCompact S.crossSectionSet3 := by
  let box : Set (ℝ×ℝ×ℝ) := Icc (-1:ℝ) 1×ˢ (Icc 0 (2*Real.pi)×ˢ Icc 0 (2*Real.pi))
  have hb : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have heq : S.crossSectionSet3=(fun p : ℝ×ℝ×ℝ => S.chart p.1 p.2.1 p.2.2) '' box := by
    ext q
    constructor
    · intro hq
      obtain ⟨y,hy,a,ha,b,hb,heq⟩ := S.chart_surj_section q hq.1 hq.2
      exact ⟨(y,a,b),⟨hy,ha,hb⟩,heq⟩
    · rintro ⟨p,hp,rfl⟩
      exact S.chart_mem_section p.1 hp.1 p.2.1 p.2.2
  rw [heq]
  exact hb.image S.cont_chart

lemma crossSection_rot (S : CompactT2HorizonShell3) {q : Vec4} (hq : q∈S.crossSectionSet3)
    (a b : ℝ) : rotT2_4 a b q∈S.crossSectionSet3 :=
  ⟨S.rot_invariant_shell a b hq.1,(S.rot_invariant_r a b q hq.1).trans hq.2⟩

lemma stationaryTorusGen_joint_continuous :
    Continuous (fun p : ℝ×ℝ×Vec4 => stationaryTorusGen4 p.1 p.2.1 p.2.2) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  have hπ : Continuous (fun p : ℝ×ℝ×Vec4 => fun i : Fin 4 => stationaryTorusGen4 p.1 p.2.1 p.2.2 i) := by
    apply continuous_pi
    intro i
    have ha : Continuous (fun p : ℝ×ℝ×Vec4 => p.1) := continuous_fst
    have hb : Continuous (fun p : ℝ×ℝ×Vec4 => p.2.1) := continuous_fst.comp continuous_snd
    have hq (j : Fin 4) : Continuous (fun p : ℝ×ℝ×Vec4 => p.2.2 j) :=
      (EuclideanSpace.proj (𝕜:=ℝ) j).continuous.comp (continuous_snd.comp continuous_snd)
    fin_cases i
    · exact ha.neg.mul (hq 1)
    · exact ha.mul (hq 0)
    · exact hb.neg.mul (hq 3)
    · exact hb.mul (hq 2)
  exact e.symm.continuous.comp hπ

lemma hasDerivAt_rotT2_4_path (a b : ℝ) (q : Vec4) (t : ℝ) :
    HasDerivAt (fun u : ℝ => rotT2_4 (u*a) (u*b) q)
      (stationaryTorusGen4 a b (rotT2_4 (t*a) (t*b) q)) t := by
  let p := rotT2_4 (t*a) (t*b) q
  have h := hasDerivAt_rotT2_4_at_zero a b p
  have hγ : HasDerivAt (fun u : ℝ => u-t) 1 t := (hasDerivAt_id t).sub_const t
  have h0 := h.scomp_of_eq t hγ (by simp : (0:ℝ)=t-t)
  have h0' : HasDerivAt (fun u : ℝ => rotT2_4 ((u-t)*a) ((u-t)*b) p)
      (stationaryTorusGen4 a b p) t := by
    change HasDerivAt (fun u : ℝ => rotT2_4 ((u-t)*a) ((u-t)*b) p) _ t at h0
    simpa using h0
  have heq : (fun u : ℝ => rotT2_4 ((u-t)*a) ((u-t)*b) p)=
      fun u : ℝ => rotT2_4 (u*a) (u*b) q := by
    funext u
    dsimp [p]
    rw [←rotT2_4_add]
    congr 1 <;> ring
  rw [heq] at h0'
  exact h0'

lemma exists_rotation_speed_bound (S : CompactT2HorizonShell3) :
    ∃ R : ℝ, 0≤R ∧ ∀ q∈S.crossSectionSet3, ∀ a∈Icc (-(2*Real.pi)) (2*Real.pi),
      ∀ b∈Icc (-(2*Real.pi)) (2*Real.pi), ‖stationaryTorusGen4 a b q‖≤R := by
  let box : Set (ℝ×ℝ×Vec4) :=
    Icc (-(2*Real.pi)) (2*Real.pi)×ˢ (Icc (-(2*Real.pi)) (2*Real.pi)×ˢ S.crossSectionSet3)
  have hb : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod (compact_crossSection S))
  obtain ⟨R,hR⟩ := hb.exists_bound_of_continuousOn stationaryTorusGen_joint_continuous.continuousOn
  exact ⟨|R|,abs_nonneg _,fun q hq a ha b hb => (hR (a,b,q) ⟨ha,hb,hq⟩).trans (le_abs_self _)⟩

def rotationBoundedPath (S : CompactT2HorizonShell3) {R : ℝ}
    (hR : ∀ q∈S.crossSectionSet3, ∀ a∈Icc (-(2*Real.pi)) (2*Real.pi),
      ∀ b∈Icc (-(2*Real.pi)) (2*Real.pi), ‖stationaryTorusGen4 a b q‖≤R)
    {q : Vec4} (hq : q∈S.crossSectionSet3)
    {a b : ℝ} (ha : a∈Icc (-(2*Real.pi)) (2*Real.pi)) (hb : b∈Icc (-(2*Real.pi)) (2*Real.pi)) :
    BoundedPath4 S.crossSectionSet3 R q (rotT2_4 a b q) where
  curve := fun t => rotT2_4 (t*a) (t*b) q
  velocity := fun t => stationaryTorusGen4 a b (rotT2_4 (t*a) (t*b) q)
  start_eq := by simp [rotT2_4_zero]
  end_eq := by simp
  maps := fun t _ => crossSection_rot S hq (t*a) (t*b)
  deriv := fun t _ => hasDerivAt_rotT2_4_path a b q t
  speed := fun t _ => hR _ (crossSection_rot S hq _ _) a ha b hb

lemma exists_meridian_speed_bound (S : CompactT2HorizonShell3) :
    ∃ M : ℝ, 0≤M ∧ ∀ t∈Icc (0:ℝ) Real.pi, ‖deriv S.meridianArc t‖≤M := by
  have hc : Continuous (deriv S.meridianArc) := S.smooth_meridianArc.continuous_deriv (by simp)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) Real.pi) hc.continuousOn
  exact ⟨|M|,abs_nonneg _,fun t ht => (hM t ht).trans (le_abs_self _)⟩

lemma meridian_interpolate_mem {a b t : ℝ}
    (ha : a∈Icc (0:ℝ) Real.pi) (hb : b∈Icc (0:ℝ) Real.pi) (ht : t∈Icc (0:ℝ) 1) :
    (1-t)*a+t*b∈Icc (0:ℝ) Real.pi := by
  have h1 : 0≤1-t := by linarith [ht.2]
  constructor
  · exact add_nonneg (mul_nonneg h1 ha.1) (mul_nonneg ht.1 hb.1)
  · have h := add_le_add (mul_le_mul_of_nonneg_left ha.2 h1) (mul_le_mul_of_nonneg_left hb.2 ht.1)
    linarith

def meridianBoundedPath (S : CompactT2HorizonShell3) {M : ℝ} (_hM0 : 0≤M)
    (hM : ∀ t∈Icc (0:ℝ) Real.pi, ‖deriv S.meridianArc t‖≤M)
    {a b : ℝ} (ha : a∈Icc (0:ℝ) Real.pi) (hb : b∈Icc (0:ℝ) Real.pi) :
    BoundedPath4 S.crossSectionSet3 (Real.pi*M) (S.meridianArc a) (S.meridianArc b) where
  curve := fun t => S.meridianArc ((1-t)*a+t*b)
  velocity := fun t => (b-a) • deriv S.meridianArc ((1-t)*a+t*b)
  start_eq := by simp
  end_eq := by simp
  maps := fun t ht => by
    change S.meridianArc ((1-t)*a+t*b)∈S.crossSectionSet3
    rw [S.meridianArc_eq_chart _ (meridian_interpolate_mem ha hb ht)]
    exact S.chart_mem_section _ ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩ 0 0
  deriv := fun t _ => by
    have hγ : HasDerivAt (fun t : ℝ => (1-t)*a+t*b) (b-a) t := by
      have h : HasDerivAt (fun u : ℝ=>a+u*(b-a)) (b-a) t := by
        have h0 := (hasDerivAt_id t).mul_const (b-a)
        rw [one_mul] at h0
        exact h0.const_add a
      convert h using 1
      funext u
      ring
    have hd := (S.smooth_meridianArc.differentiable (by simp) ((1-t)*a+t*b)).hasDerivAt
    exact hd.scomp t hγ
  speed := fun t ht => by
    rw [norm_smul,Real.norm_eq_abs]
    have hba : |b-a|≤Real.pi := abs_le.mpr ⟨by linarith [ha.2,hb.1],by linarith [hb.2,ha.1]⟩
    exact mul_le_mul hba (hM _ (meridian_interpolate_mem ha hb ht)) (norm_nonneg _) Real.pi_pos.le

def BoundedPath4.enlarge {K : Set Vec4} {L L' : ℝ} {p q : Vec4}
    (P : BoundedPath4 K L p q) (h : L≤L') : BoundedPath4 K L' p q where
  curve := P.curve
  velocity := P.velocity
  start_eq := P.start_eq
  end_eq := P.end_eq
  maps := P.maps
  deriv := P.deriv
  speed := fun t ht => (P.speed t ht).trans h

theorem nativeSection_threePaths (S : CompactT2HorizonShell3) :
    ∃ L : ℝ, 0≤L ∧ ∀ p∈S.crossSectionSet3, ∀ q∈S.crossSectionSet3,
      Nonempty (ThreePaths4 S.crossSectionSet3 L p q) := by
  obtain ⟨R,hR0,hR⟩ := exists_rotation_speed_bound S
  obtain ⟨M,hM0,hM⟩ := exists_meridian_speed_bound S
  let L := R+Real.pi*M
  have hL0 : 0≤L := add_nonneg hR0 (mul_nonneg Real.pi_pos.le hM0)
  refine ⟨L,hL0,?_⟩
  intro p hp q hq
  obtain ⟨y,hy,a,ha,b,hb,hp_eq⟩ := S.chart_surj_section p hp.1 hp.2
  obtain ⟨z,hz,c,hc,d,hd,hq_eq⟩ := S.chart_surj_section q hq.1 hq.2
  let p₁ := S.chart y 0 0
  let q₁ := S.chart z 0 0
  have hp₁ : p₁∈S.crossSectionSet3 := S.chart_mem_section y hy 0 0
  have hq₁ : q₁∈S.crossSectionSet3 := S.chart_mem_section z hz 0 0
  have hRle : R≤L := by dsimp [L]; linarith [mul_nonneg Real.pi_pos.le hM0]
  have hMle : Real.pi*M≤L := by dsimp [L]; linarith
  have hpi : 0≤2*Real.pi := by positivity
  let P₁ := (rotationBoundedPath S hR hp (a := -a) (b := -b)
    ⟨by linarith [ha.2],by linarith [ha.1]⟩ ⟨by linarith [hb.2],by linarith [hb.1]⟩).enlarge hRle
  have hp₁e : rotT2_4 (-a) (-b) p=p₁ := by
    rw [←hp_eq,S.chart_equivariant]
    simp [p₁]
  let P₃ := (rotationBoundedPath S hR hq₁ (a := c) (b := d)
    ⟨by linarith [hc.1],hc.2⟩ ⟨by linarith [hd.1],hd.2⟩).enlarge hRle
  have hq₁e : rotT2_4 c d q₁=q := by
    rw [show q₁=S.chart z 0 0 from rfl,S.chart_equivariant,zero_add,zero_add,hq_eq]
  let α := Real.arccos y
  let β := Real.arccos z
  have hα : α∈Icc (0:ℝ) Real.pi := ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
  have hβ : β∈Icc (0:ℝ) Real.pi := ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
  let P₂ := (meridianBoundedPath S hM0 hM hα hβ).enlarge hMle
  have heα : S.meridianArc α=p₁ := by rw [S.meridianArc_eq_chart _ hα,Real.cos_arccos hy.1 hy.2]
  have heβ : S.meridianArc β=q₁ := by rw [S.meridianArc_eq_chart _ hβ,Real.cos_arccos hz.1 hz.2]
  exact ⟨⟨p₁,q₁,hp₁e ▸ P₁,heβ ▸ (heα ▸ P₂),hq₁e ▸ P₃⟩⟩

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
