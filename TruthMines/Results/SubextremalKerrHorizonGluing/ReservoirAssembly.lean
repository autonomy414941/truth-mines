module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ParametricReservoir

/-!
# A common positive optical reservoir on both charts

Different windows may be used on the two charts. A single uniform
lapse offset and a single scalar-potential offset work simultaneously;
the latter disappears under angular differentiation. The optical and
potential budgets are exact for the squared cutoff partition.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Reservoir

open Collar TruthMines.BlackHoleUniqueness

def leftWeight (p : Pt2) : ℝ := Real.sin (Real.pi/2*psiStereo2 p)

lemma leftWeight_smooth : ContDiff ℝ smoothOrder leftWeight :=
  (contDiff_const.mul contDiff_psiStereo2).sin

lemma leftWeight_even (p : Pt2) : leftWeight (halfTurn2 p)=leftWeight p := by
  simp [leftWeight]

lemma leftWeight_zero {p : Pt2} (hp : 2≤normSq2 p) : leftWeight p=0 := by
  unfold leftWeight
  rw [psiStereo2_eq_zero_of_ge hp,mul_zero,Real.sin_zero]

lemma leftWeight_partition {p : Pt2} (hp : normSq2 p≠0) :
    leftWeight p^2+leftWeight (stereoTransition2 p)^2=1 := by
  unfold leftWeight
  have hh := psiStereo2_partition hp
  rw [show Real.pi / 2 * psiStereo2 (stereoTransition2 p)=
    Real.pi/2-Real.pi/2*psiStereo2 p by linear_combination (Real.pi/2)*hh,
    Real.sin_pi_div_two_sub]
  exact Real.sin_sq_add_cos_sq _

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : Bool} {s : ℕ} {C W : Data X}

lemma uniform_positive_squares_mono {c k₁ k₂ m L L' : ℝ} (hc : 0<c)
    (hm₁ : k₁<m) (hm₂ : m<k₂) (hL : L≤L')
    (h₁ : CutLower b (fun x p=>firstSquare c k₁ k₂ (L+C x p) (m/c*L+W x p)))
    (h₂ : CutLower b (fun x p=>secondSquare c k₁ k₂ (L+C x p) (m/c*L+W x p))) :
    CutLower b (fun x p=>firstSquare c k₁ k₂ (L'+C x p) (m/c*L'+W x p)) ∧
    CutLower b (fun x p=>secondSquare c k₁ k₂ (L'+C x p) (m/c*L'+W x p)) := by
  have hk : 0<k₂-k₁ := sub_pos.mpr (hm₁.trans hm₂)
  have h₁' (x : X) (p : Pt2) :
      firstSquare c k₁ k₂ (L+C x p) (m/c*L+W x p)≤
      firstSquare c k₁ k₂ (L'+C x p) (m/c*L'+W x p) := by
    apply div_le_div_of_nonneg_right _ (mul_nonneg hc.le hk.le)
    have h := mul_nonneg (sub_nonneg.mpr hm₂.le) (sub_nonneg.mpr hL)
    have ha : c*(m/c*L)=m*L := by field_simp [hc.ne']
    have hb : c*(m/c*L')=m*L' := by field_simp [hc.ne']
    rw [mul_add c,ha,mul_add c,hb]
    linarith
  have h₂' (x : X) (p : Pt2) :
      secondSquare c k₁ k₂ (L+C x p) (m/c*L+W x p)≤
      secondSquare c k₁ k₂ (L'+C x p) (m/c*L'+W x p) := by
    apply div_le_div_of_nonneg_right _ (mul_nonneg hc.le hk.le)
    have h := mul_nonneg (sub_nonneg.mpr hm₁.le) (sub_nonneg.mpr hL)
    have ha : c*(m/c*L)=m*L := by field_simp [hc.ne']
    have hb : c*(m/c*L')=m*L' := by field_simp [hc.ne']
    rw [mul_add c,ha,mul_add c,hb]
    linarith
  obtain ⟨δ,hδ,h⟩ := h₁
  obtain ⟨ε,hε,h'⟩ := h₂
  exact ⟨⟨δ,hδ,h.mono fun x hx p hp=>(hx p hp).trans (h₁' x p)⟩,
    ⟨ε,hε,h'.mono fun x hx p hp=>(hx p hp).trans (h₂' x p)⟩⟩

theorem amplitudes_from_lower {c k₁ k₂ m L : ℝ} (hc : 0<c) (hk : k₁<k₂)
    (hC : CutRep b s C) (hW : CutRep b s W)
    (hCe : ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→C x (halfTurn2 p)=C x p)
    (hWe : ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→W x (halfTurn2 p)=W x p)
    (h₁ : CutLower b (fun x p=>firstSquare c k₁ k₂ (L+C x p) (m/c*L+W x p)))
    (h₂ : CutLower b (fun x p=>secondSquare c k₁ k₂ (L+C x p) (m/c*L+W x p))) :
    ∃ A B : Data X, CutRep b s A ∧ CutRep b s B ∧
    (∀ x p,2≤normSq2 p→A x p=0 ∧ B x p=0) ∧
    (∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→A x (halfTurn2 p)=A x p ∧ B x (halfTurn2 p)=B x p) ∧
    ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→
      c*(A x p^2+B x p^2)=leftWeight p^2*(L+C x p) ∧
      k₁*A x p^2+k₂*B x p^2=leftWeight p^2*(m/c*L+W x p) := by
  let U x p := firstSquare c k₁ k₂ (L+C x p) (m/c*L+W x p)
  let V x p := secondSquare c k₁ k₂ (L+C x p) (m/c*L+W x p)
  have hU : CutRep b s U := firstSquare_rep ((CutRep.const L).add hC) ((CutRep.const (m/c*L)).add hW)
  have hV : CutRep b s V := secondSquare_rep ((CutRep.const L).add hC) ((CutRep.const (m/c*L)).add hW)
  refine ⟨fun x p=>leftWeight p*Real.sqrt (U x p),
    fun x p=>leftWeight p*Real.sqrt (V x p),
    (hU.sqrt h₁).coeff leftWeight_smooth,(hV.sqrt h₂).coeff leftWeight_smooth,?_,?_,?_⟩
  · intro x p hp
    simp [leftWeight_zero hp]
  · filter_upwards [hCe,hWe] with x hc hw p hp
    simp [U,V,leftWeight_even,hc p hp,hw p hp]
  · obtain ⟨δ,hδ,hu⟩ := h₁
    obtain ⟨ε,hε,hv⟩ := h₂
    filter_upwards [hu,hv] with x h₁ h₂ p hp
    have hU' : 0≤U x p := hδ.le.trans (h₁ p hp)
    have hV' : 0≤V x p := hε.le.trans (h₂ p hp)
    obtain ⟨ha,hb⟩ := squares_spec (C:=L+C x p) (W:=m/c*L+W x p) hc.ne' hk.ne
    change c*(U x p+V x p)=L+C x p at ha
    change k₁*U x p+k₂*V x p=m/c*L+W x p at hb
    simp only [mul_pow,Real.sq_sqrt hU',Real.sq_sqrt hV']
    constructor
    · linear_combination (leftWeight p)^2*ha
    · linear_combination (leftWeight p)^2*hb

theorem chart_reservoirs {c m : ℝ} (hc : 0<c) {k₁ k₂ : Bool→ℝ}
    (hm₁ : ∀ b,k₁ b<m) (hm₂ : ∀ b,m<k₂ b)
    {C W : Bool→Data X} (hC : ∀ b,CutRep b s (C b)) (hW : ∀ b,CutRep b s (W b))
    (hCe : ∀ b,∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→C b x (halfTurn2 p)=C b x p)
    (hWe : ∀ b,∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→W b x (halfTurn2 p)=W b x p) :
    ∃ L : ℝ,0<L ∧ ∀ b,∃ A B : Data X,
      CutRep b s A ∧ CutRep b s B ∧
      (∀ x p,2≤normSq2 p→A x p=0 ∧ B x p=0) ∧
      (∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→A x (halfTurn2 p)=A x p ∧ B x (halfTurn2 p)=B x p) ∧
      ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→
        c*(A x p^2+B x p^2)=leftWeight p^2*(L+C b x p) ∧
        k₁ b*A x p^2+k₂ b*B x p^2=leftWeight p^2*(m/c*L+W b x p) := by
  obtain ⟨L₀,hL₀,h₀,h₀'⟩ := uniform_positive_squares hc (hm₁ false) (hm₂ false) (hC false) (hW false)
  obtain ⟨L₁,hL₁,h₁,h₁'⟩ := uniform_positive_squares hc (hm₁ true) (hm₂ true) (hC true) (hW true)
  let L := max L₀ L₁
  refine ⟨L,hL₀.trans_le (le_max_left _ _),fun b=>?_⟩
  have hs (b : Bool) :
      CutLower b (fun x p=>firstSquare c (k₁ b) (k₂ b) (L+C b x p) (m/c*L+W b x p)) ∧
      CutLower b (fun x p=>secondSquare c (k₁ b) (k₂ b) (L+C b x p) (m/c*L+W b x p)) := by
    cases b
    · exact uniform_positive_squares_mono hc (hm₁ false) (hm₂ false) (le_max_left L₀ L₁) h₀ h₀'
    · exact uniform_positive_squares_mono hc (hm₁ true) (hm₂ true) (le_max_right L₀ L₁) h₁ h₁'
  exact amplitudes_from_lower hc ((hm₁ b).trans (hm₂ b)) (hC b) (hW b) (hCe b) (hWe b) (hs b).1 (hs b).2

end TruthMines.SubextremalKerrHorizonGluing.Optics.Reservoir
