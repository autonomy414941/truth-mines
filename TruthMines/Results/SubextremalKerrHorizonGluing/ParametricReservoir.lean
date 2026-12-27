module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ParametricTorsionInverse
public import TruthMines.Results.SubextremalKerrHorizonGluing.IntrinsicReservoir
public import TruthMines.Results.SubextremalKerrHorizonGluing.PositiveFields

/-!
# The exact optical and scalar-torsion reservoir in Sobolev families

A positive uniform offset is chosen from the actual Sobolev bounds.
The two square roots are taken with a common strict margin, using
the already verified positive substitution. This keeps the same
angular regularity for all nearby external parameters.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {b : Bool} {s : ℕ}
    {f g : Data X}

lemma CutRep.const (a : ℝ) : CutRep (X:=X) b s (fun _ _=>a) := by
  refine ⟨fun _=>a•sphereOneH (s+5),contDiff_const,Eventually.of_forall fun _ p _=>?_⟩
  simp [map_smul,eval_apply,evalChartH_sphereOneH]

lemma CutRep.scale (hf : CutRep b s f) (a : ℝ) : CutRep b s (fun x p=>a*f x p) :=
  hf.coeff contDiff_const

lemma CutRep.map (hf : CutRep b s f) {a : ℝ→ℝ} (ha : ContDiff ℝ ∞ a) :
    CutRep b s (fun x p=>a (f x p)) := by
  obtain ⟨U,hU,hu⟩ := hf
  have hh : ContDiff ℝ ∞ (fun q : Unit → ℝ => a (q ())) := ha.comp (contDiff_apply ℝ (fun _ : Unit => ℝ) ())
  have h : ContDiff ℝ ∞ (fun q _ => U q : X → Unit → H s) :=
    contDiff_pi.mpr fun _ => hU
  refine ⟨_,(smooth_lift (s:=s+5) (by omega) hh).comp h,?_⟩
  filter_upwards [hu] with x hx
  intro p hp
  simp only [Function.comp_apply,eval_lift,hx p hp]

def CutLower (b : Bool) (f : Data X) : Prop :=
  ∃ δ : ℝ,0<δ ∧ ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→δ≤f x p

lemma CutRep.sqrt (hf : CutRep b s f) (h : CutLower b f) :
    CutRep b s (fun x p=>Real.sqrt (f x p)) := by
  obtain ⟨δ,hδ,h⟩ := h
  have hh : ContDiff ℝ ∞ (Real.sqrt ∘ protect δ) :=
    (protect_smooth δ).sqrt (fun t=>(protect_pos hδ t).ne')
  obtain ⟨U,hU,hu⟩ := hf.map hh
  refine ⟨U,hU,?_⟩
  filter_upwards [hu,h] with x hx h'
  intro p hp
  simpa [Function.comp_apply,protect_eq hδ (h' p hp)] using hx p hp

lemma CutRep.uniform_bound (hf : CutRep b s f) :
    ∃ M : ℝ,0<M ∧ ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→|f x p|≤M := by
  obtain ⟨U,hU,hu⟩ := hf
  let M := sphereSupConst*(‖U 0‖+1)+1
  have hM : 0<M := by
    dsimp only [M]
    have hp := mul_nonneg sphereSupConst_nonneg (by positivity : 0≤‖U 0‖+1)
    linarith
  refine ⟨M,hM,?_⟩
  have hn : ∀ᶠ x in 𝓝 (0:X),‖U x‖<‖U 0‖+1 :=
    hU.continuous.norm.continuousAt.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hu,hn] with x hx ht p hp
  rw [← hx p hp,eval_apply]
  calc
    _≤sphereSupConst*‖U x‖ := abs_evalChartH_le_sphereSupConst (by omega) (U x) b p
    _≤sphereSupConst*(‖U 0‖+1) := mul_le_mul_of_nonneg_left ht.le sphereSupConst_nonneg
    _≤M := by dsimp [M]; linarith

end TruthMines.SubextremalKerrHorizonGluing.Collar

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Reservoir

open Superposition Collar TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {b : Bool} {s : ℕ}
    {C W : Data X}

lemma firstSquare_rep {c k₁ k₂ : ℝ} (hC : CutRep b s C) (hW : CutRep b s W) :
    CutRep b s (fun x p=>firstSquare c k₁ k₂ (C x p) (W x p)) := by
  refine (((hC.scale k₂).sub (hW.scale c)).scale ((c*(k₂-k₁))⁻¹)).congr ?_
  intro x p
  unfold firstSquare
  ring

lemma secondSquare_rep {c k₁ k₂ : ℝ} (hC : CutRep b s C) (hW : CutRep b s W) :
    CutRep b s (fun x p=>secondSquare c k₁ k₂ (C x p) (W x p)) := by
  refine (((hW.scale c).sub (hC.scale k₁)).scale ((c*(k₂-k₁))⁻¹)).congr ?_
  intro x p
  unfold secondSquare
  ring

/-- The explicit two-dimensional linear solve has a uniform positive
margin, even for an angle-dependent, signed, perturbing budget. -/
theorem uniform_positive_squares {c k₁ k₂ m : ℝ} (hc : 0<c) (hm₁ : k₁<m) (hm₂ : m<k₂)
    (hC : CutRep b s C) (hW : CutRep b s W) :
    ∃ L : ℝ,0<L ∧
      CutLower b (fun x p=>firstSquare c k₁ k₂ (L+C x p) (m/c*L+W x p)) ∧
      CutLower b (fun x p=>secondSquare c k₁ k₂ (L+C x p) (m/c*L+W x p)) := by
  obtain ⟨MC,hMC,hCbd⟩ := hC.uniform_bound
  obtain ⟨MW,hMW,hWbd⟩ := hW.uniform_bound
  let M := max MC MW
  let N := 1+ M*(c+|k₁|)/(m-k₁)+M*(c+|k₂|)/(k₂-m)
  have hM : 0≤M := le_trans hMC.le (le_max_left _ _)
  have hk₁ : 0<m-k₁ := sub_pos.mpr hm₁
  have hk₂ : 0<k₂-m := sub_pos.mpr hm₂
  have hk : 0<k₂-k₁ := sub_pos.mpr (hm₁.trans hm₂)
  have hN : 0<N := by dsimp [N]; positivity
  have hN₁ : (m-k₁)*N≥(m-k₁)+M*(c+|k₁|) := by
    have hp : 0≤M*(c+|k₂|)/(k₂-m) := by positivity
    have hh : (m-k₁)*(M*(c+|k₁|)/(m-k₁))=M*(c+|k₁|) := by field_simp [hk₁.ne']
    unfold N
    rw [mul_add,mul_add,mul_one,hh]
    linarith [mul_nonneg hk₁.le hp]
  have hN₂ : (k₂-m)*N≥(k₂-m)+M*(c+|k₂|) := by
    have hp : 0≤M*(c+|k₁|)/(m-k₁) := by positivity
    have hh : (k₂-m)*(M*(c+|k₂|)/(k₂-m))=M*(c+|k₂|) := by field_simp [hk₂.ne']
    unfold N
    rw [mul_add,mul_add,mul_one,hh]
    linarith [mul_nonneg hk₂.le hp]
  have he : c*(m/c*N)=m*N := by field_simp [hc.ne']
  have hmargin : ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4 →
      (k₂-m)≤k₂*(N+C x p)-c*(m/c*N+W x p) ∧
      (m-k₁)≤c*(m/c*N+W x p)-k₁*(N+C x p) := by
    filter_upwards [hCbd,hWbd] with x hx hy
    intro p hp
    have hC' : |C x p|≤M := (hx p hp).trans (le_max_left MC MW)
    have hW' : |W x p|≤M := (hy p hp).trans (le_max_right MC MW)
    have hu (k : ℝ) : |k*C x p|≤ |k| * M := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hC' (abs_nonneg _)
    have hw := mul_le_mul_of_nonneg_left (abs_le.mp hW').2 hc.le
    have hw' := mul_le_mul_of_nonneg_left (abs_le.mp hW').1 hc.le
    have h₁ := (abs_le.mp (hu k₁)).2
    have h₂ := (abs_le.mp (hu k₂)).1
    have hWc : c*(m/c*N+W x p)=m*N+c*W x p := by rw [mul_add,he]
    rw [hWc]
    constructor <;> nlinarith [hN₁,hN₂,h₁,h₂,hw,hw']
  refine ⟨N,hN,⟨(k₂-m)/(c*(k₂-k₁)),div_pos hk₂ (mul_pos hc hk),?_⟩,
    ⟨(m-k₁)/(c*(k₂-k₁)),div_pos hk₁ (mul_pos hc hk),?_⟩⟩
  · filter_upwards [hmargin] with x hx p hp
    exact div_le_div_of_nonneg_right (hx p hp).1 (mul_nonneg hc.le hk.le)
  · filter_upwards [hmargin] with x hx p hp
    exact div_le_div_of_nonneg_right (hx p hp).2 (mul_nonneg hc.le hk.le)

end TruthMines.SubextremalKerrHorizonGluing.Optics.Reservoir
