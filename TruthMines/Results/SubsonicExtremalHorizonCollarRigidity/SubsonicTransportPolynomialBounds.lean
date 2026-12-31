/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicDifferentiatedWaveBound

/-!
# Uniform differentiation of finite transport polynomials

The controlled scalar fields form an algebra under finite sums
and products. Their ordinary generator derivatives, including
one scaled derivative, have a uniform linear bound by the
independent variation. This is a product-rule estimate on the
actual differential operators, not a bound assumed for the
transport source.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

def GeneratorControlled (V K:Set E) (X:I→E→E) (w f:E→ℝ) : Prop :=
  ContDiffOn ℝ ∞ f V ∧ ∃ C≥1,∀ z∈K,z∈V→
    |f z|≤C ∧ (∀ a:I,|cylDirection (X a) f z|≤C) ∧
    |D 0 f z|≤C*w z ∧ (∀ a:I,|cylDirection (X a) (D 0 f) z|≤C*w z)

namespace GeneratorControlled
variable {V K:Set E} {X:I→E→E} {w:E→ℝ}

lemma const (hw:∀ z∈K,z∈V→0≤w z) (a:ℝ) :
    GeneratorControlled V K X w (fun _=>a) := by
  refine ⟨contDiffOn_const,1+|a|,by linarith [abs_nonneg a],fun z hz hv=>?_⟩
  have hc(i:I):D i (fun _ :E=>a) z=0:=Coordinate.partialAlong_const e i a z
  have hh:D 0 (fun _ :E=>a)=(fun _=>0):=funext fun y=>Coordinate.partialAlong_const e 0 a y
  have h0(i:I):D i (fun _ :E=>(0:ℝ)) z=0:=Coordinate.partialAlong_const e i 0 z
  simp only [hh,hc,h0,cylDirection,abs_zero,mul_zero,Finset.sum_const_zero]
  exact ⟨by linarith,fun _=>by positivity,
    mul_nonneg (by positivity) (hw z hz hv),fun _=>mul_nonneg (by positivity) (hw z hz hv)⟩

private lemma D0_add (hV:IsOpen V) {f g:E→ℝ}
    (hf:ContDiffOn ℝ ∞ f V) (hg:ContDiffOn ℝ ∞ g V) {z:E} (hz:z∈V) :
    D 0 (fun y=>f y+g y) z=D 0 f z+D 0 g z :=
  Coordinate.partialAlong_add e
    ((hf.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp))
    ((hg.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)) 0

private lemma D0_mul (hV:IsOpen V) {f g:E→ℝ}
    (hf:ContDiffOn ℝ ∞ f V) (hg:ContDiffOn ℝ ∞ g V) {z:E} (hz:z∈V) :
    D 0 (fun y=>f y*g y) z=D 0 f z*g z+f z*D 0 g z :=
  Coordinate.partialAlong_mul e
    ((hf.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp))
    ((hg.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)) 0

private lemma direction_congr {f g:E→ℝ} (hV:IsOpen V)
    (h:∀ z∈V,f z=g z) {z:E} (hz:z∈V) (a:I) :
    cylDirection (X a) f z=cylDirection (X a) g z := by
  have he:f=ᶠ[𝓝 z]g:=by filter_upwards [hV.mem_nhds hz] with y hy;exact h y hy
  unfold cylDirection
  simp_rw [D_congr_nhds he]

lemma add (hV:IsOpen V) {f g:E→ℝ}
    (hf:GeneratorControlled V K X w f) (hg:GeneratorControlled V K X w g) :
    GeneratorControlled V K X w (fun z=>f z+g z) := by
  obtain ⟨hf, F,hF,hFb⟩:=hf
  obtain ⟨hg, G,hG,hGb⟩:=hg
  refine ⟨hf.add hg,F+G,by linarith,?_⟩
  intro z hz hv
  obtain ⟨hf0,hf1,hf2,hf3⟩:=hFb z hz hv
  obtain ⟨hg0,hg1,hg2,hg3⟩:=hGb z hz hv
  refine ⟨(abs_add_le _ _).trans (add_le_add hf0 hg0),?_,?_,?_⟩
  · intro a
    rw [cylDirection_add hV hf hg hv]
    exact (abs_add_le _ _).trans (add_le_add (hf1 a) (hg1 a))
  · rw [D0_add hV hf hg hv,add_mul]
    exact (abs_add_le _ _).trans (add_le_add hf2 hg2)
  · intro a
    rw [direction_congr hV (fun _ hy=>D0_add hV hf hg hy) hv a,
      cylDirection_add hV (D_smooth hV hf 0) (D_smooth hV hg 0) hv,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hf3 a) (hg3 a))

lemma mul (hV:IsOpen V) (hw:∀ z∈K,z∈V→0≤w z) {f g:E→ℝ}
    (hf:GeneratorControlled V K X w f) (hg:GeneratorControlled V K X w g) :
    GeneratorControlled V K X w (fun z=>f z*g z) := by
  obtain ⟨hf,F,hF,hFb⟩:=hf
  obtain ⟨hg,G,hG,hGb⟩:=hg
  have hFG:1≤F*G:=by nlinarith only [hF,hG,mul_nonneg (sub_nonneg.mpr hF) (sub_nonneg.mpr hG)]
  refine ⟨hf.mul hg,4*(F*G),by linarith,?_⟩
  intro z hz hv
  have hw0:=hw z hz hv
  obtain ⟨hf0,hf1,hf2,hf3⟩:=hFb z hz hv
  obtain ⟨hg0,hg1,hg2,hg3⟩:=hGb z hz hv
  have hb {a b:ℝ} (ha:|a|≤F) (hb:|b|≤G): |a*b|≤F*G :=by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) (by linarith)
  have hL {a b:ℝ} (ha:|a|≤F*w z) (hb:|b|≤G): |a*b|≤F*G*w z :=by
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hR {a b:ℝ} (ha:|a|≤F) (hb:|b|≤G*w z): |a*b|≤F*G*w z :=by
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) (by linarith)).trans_eq (by ring)
  have hd:D 0 (fun y=>f y*g y) z=D 0 f z*g z+f z*D 0 g z:=D0_mul hV hf hg hv
  have hfd:=D_smooth hV hf 0
  have hgd:=D_smooth hV hg 0
  refine ⟨(hb hf0 hg0).trans (by linarith),?_,?_,?_⟩
  · intro a
    rw [cylDirection_mul hV hf hg hv]
    exact (abs_add_le _ _).trans ((add_le_add (hb (hf1 a) hg0) (hb hf0 (hg1 a))).trans (by linarith))
  · rw [hd]
    exact (abs_add_le _ _).trans ((add_le_add (hL hf2 hg0) (hR hf0 hg2)).trans (by
      nlinarith only [mul_nonneg (show 0≤F*G by linarith) hw0]))
  · intro a
    rw [direction_congr hV (fun _ hy=>D0_mul hV hf hg hy) hv a,
      cylDirection_add hV (hfd.mul hg) (hf.mul hgd) hv,
      cylDirection_mul hV hfd hg hv,cylDirection_mul hV hf hgd hv]
    exact (abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add (hL (hf3 a) hg0) (hL hf2 (hg1 a))))
      ((abs_add_le _ _).trans (add_le_add (hR (hf1 a) hg2) (hR hf0 (hg3 a))))).trans (by ring_nf; exact le_rfl))

lemma neg (hV:IsOpen V) (hw:∀ z∈K,z∈V→0≤w z) {f:E→ℝ}
    (hf:GeneratorControlled V K X w f) :
    GeneratorControlled V K X w (fun z=> -f z) := by
  simpa only [neg_one_mul] using (const (V:=V) (X:=X) hw (-1)).mul hV hw hf

lemma sub (hV:IsOpen V) (hw:∀ z∈K,z∈V→0≤w z) {f g:E→ℝ}
    (hf:GeneratorControlled V K X w f) (hg:GeneratorControlled V K X w g) :
    GeneratorControlled V K X w (fun z=>f z-g z) := by
  simpa only [sub_eq_add_neg] using hf.add hV (hg.neg hV hw)

lemma sum (hV:IsOpen V) (hw:∀ z∈K,z∈V→0≤w z)
    {ι:Type*} (s:Finset ι) {f:ι→E→ℝ}
    (h:∀ i∈s,GeneratorControlled V K X w (f i)) :
    GeneratorControlled V K X w (fun z=>∑ i∈s,f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa only [Finset.sum_empty] using (const (V:=V) (X:=X) hw 0)
  | @insert a s ha ih=>
    simpa only [Finset.sum_insert ha] using
      (h a (Finset.mem_insert_self _ _)).add hV
        (ih fun i hi=>h i (Finset.mem_insert_of_mem hi))

end GeneratorControlled
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
