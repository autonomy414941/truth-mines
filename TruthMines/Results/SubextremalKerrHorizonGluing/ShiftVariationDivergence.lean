module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ShiftVariationBlocks
public import TruthMines.Results.SubextremalKerrHorizonGluing.DirectionalRule

/-!
# A stationary angular-divergence primitive

All spatial derivatives of the stationary metric and its inverse
remain stationary. The first variation of the angular constraint is
the generator derivative of one spatial differential expression in
the incident angular metric.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse.ShiftVariation

open TruthMines.BlackHoleUniqueness Optics

variable {A : ℝ→Base} {U : Set Vec4} {z : Vec4}

lemma baseSmooth {F : Family} {n : WithTop ℕ∞} (h : AtSmooth n F z) :
    ContDiffAt ℝ n (F 0) z := h.comp z (contDiffAt_const.prodMk contDiffAt_id)

lemma responseXX_smooth (h : Regular A z) : ContDiffAt ℝ 3 (responseXX A) z := by
  have hl := variation_regular (m:=3) h.l
  have hm := variation_regular (m:=3) h.m
  exact ((((baseSmooth h.inverseXX).of_le (by norm_num : (3:WithTop ℕ∞)≤4)).mul hl).add (((baseSmooth h.inverseXY).of_le (by norm_num : (3:WithTop ℕ∞)≤4)).mul hm)).div
    contDiffAt_const (by norm_num)

lemma responseXY_smooth (h : Regular A z) : ContDiffAt ℝ 3 (responseXY A) z := by
  have hm := variation_regular (m:=3) h.m
  have hn := variation_regular (m:=3) h.n
  exact ((((baseSmooth h.inverseXX).of_le (by norm_num : (3:WithTop ℕ∞)≤4)).mul hm).add (((baseSmooth h.inverseXY).of_le (by norm_num : (3:WithTop ℕ∞)≤4)).mul hn)).div
    contDiffAt_const (by norm_num)

lemma responseYX_smooth (h : Regular A z) : ContDiffAt ℝ 3 (responseYX A) z := by
  have hl := variation_regular (m:=3) h.l
  have hm := variation_regular (m:=3) h.m
  exact ((((baseSmooth h.inverseXY).of_le (by norm_num : (3:WithTop ℕ∞)≤4)).mul hl).add (((baseSmooth h.inverseYY).of_le (by norm_num : (3:WithTop ℕ∞)≤4)).mul hm)).div
    contDiffAt_const (by norm_num)

lemma responseYY_smooth (h : Regular A z) : ContDiffAt ℝ 3 (responseYY A) z := by
  have hm := variation_regular (m:=3) h.m
  have hn := variation_regular (m:=3) h.n
  exact ((((baseSmooth h.inverseXY).of_le (by norm_num : (3:WithTop ℕ∞)≤4)).mul hm).add (((baseSmooth h.inverseYY).of_le (by norm_num : (3:WithTop ℕ∞)≤4)).mul hn)).div
    contDiffAt_const (by norm_num)

lemma stationary_partial {f : Vec4→ℝ} (ho : IsOpen U) (hz : z∈U)
    (hc : ContDiffAt ℝ 2 f z) (hs : ∀ q∈U,pderiv4 1 f q=0) (i : Fin 4) :
    pderiv4 1 (pderiv4 i f) z=0 := by
  rw [pderiv4_comm 1 i hc,pderiv4_eq_of_eventuallyEq
    (by filter_upwards [ho.mem_nhds hz] with q hq using hs q hq),pderiv4_const]

theorem stationary_blocks (ho : IsOpen U) (hz : z∈U)
    (h : ∀ q∈U,Regular A q) (hv : ∀ q∈U,VelocityZero A q) (i : Fin 4) :
    pderiv4 1 ((A 0).xx i) z=0 ∧ pderiv4 1 ((A 0).xy i) z=0 ∧
      pderiv4 1 ((A 0).yx i) z=0 ∧ pderiv4 1 ((A 0).yy i) z=0 ∧
      pderiv4 1 ((A 0).tr i) z=0 := by
  have hx := (hv z hz).inverse (h z hz)
  have hg := h z hz
  have hp {f : Vec4→ℝ} (hf : ContDiffAt ℝ 4 f z) : DifferentiableAt ℝ (pderiv4 i f) z :=
    (contDiffAt_pderiv4 (n:=1) i hf (by norm_num)).differentiableAt one_ne_zero
  have l := hp (baseSmooth hg.l)
  have m := hp (baseSmooth hg.m)
  have n := hp (baseSmooth hg.n)
  have X := (baseSmooth hg.inverseXX).differentiableAt (by norm_num)
  have Y := (baseSmooth hg.inverseXY).differentiableAt (by norm_num)
  have W := (baseSmooth hg.inverseYY).differentiableAt (by norm_num)
  have l₀ := stationary_partial ho hz ((baseSmooth hg.l).of_le (by norm_num)) (fun q hq=>(hv q hq).l) i
  have m₀ := stationary_partial ho hz ((baseSmooth hg.m).of_le (by norm_num)) (fun q hq=>(hv q hq).m) i
  have n₀ := stationary_partial ho hz ((baseSmooth hg.n).of_le (by norm_num)) (fun q hq=>(hv q hq).n) i
  have H {x y f g : Vec4→ℝ} (ha : DifferentiableAt ℝ x z)
      (hb : DifferentiableAt ℝ y z) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
      (h₁ : pderiv4 1 x z=0) (h₂ : pderiv4 1 y z=0)
      (h₃ : pderiv4 1 f z=0) (h₄ : pderiv4 1 g z=0) :
      pderiv4 1 (fun q=>(x q*f q+y q*g q)/2) z=0 :=
    (((((PD.mk ha h₁).mul (PD.mk hf h₃)).add ((PD.mk hb h₂).mul (PD.mk hg h₄))).div
      (PD.const 2) (by norm_num)).value (by ring)).eq
  have hxx : pderiv4 1 ((A 0).xx i) z=0 := H X Y l m hx.1 hx.2.1 l₀ m₀
  have hxy : pderiv4 1 ((A 0).xy i) z=0 := H X Y m n hx.1 hx.2.1 m₀ n₀
  have hyx : pderiv4 1 ((A 0).yx i) z=0 := H Y W l m hx.2.1 hx.2.2 l₀ m₀
  have hyy : pderiv4 1 ((A 0).yy i) z=0 := H Y W m n hx.2.1 hx.2.2 m₀ n₀
  refine ⟨hxx,hxy,hyx,hyy,?_⟩
  unfold Base.tr
  rw [pderiv4_add ((baseSmooth (hg.blockXX i)).differentiableAt (by norm_num))
    ((baseSmooth (hg.blockYY i)).differentiableAt (by norm_num)),hxx,hyy,add_zero]

def primitive (A : ℝ→Base) (i : Fin 4) (u v : Vec4→ℝ) (z : Vec4) :=
  pderiv4 2 u z+pderiv4 3 v z+(A 0).tr 2 z*u z+(A 0).tr 3 z*v z-
    ((A 0).xx i z*responseXX A z+(A 0).xy i z*responseYX A z+
      (A 0).yx i z*responseXY A z+(A 0).yy i z*responseYY A z)

lemma weightedVariation {f g : Family} (hf : AtSmooth 1 f z) (hg : AtSmooth 1 g z)
    (hg₀ : g 0 z=0) :
    variation (fun t q=>f t q*g t q) z=f 0 z*variation g z := by
  rw [variation_times hf hg,hg₀,mul_zero,zero_add]

theorem contractVariation (hr : Regular A z) (hv : VelocityZero A z) (i : Fin 4) :
    variation (fun t=>(A t).contract i) z=
      (A 0).xx i z*pderiv4 1 (responseXX A) z+
      (A 0).xy i z*pderiv4 1 (responseYX A) z+
      (A 0).yx i z*pderiv4 1 (responseXY A) z+
      (A 0).yy i z*pderiv4 1 (responseYY A) z := by
  have a := (hr.blockXX i).lower (by norm_num : (1:WithTop ℕ∞)≤3)
  have b := (hr.blockXY i).lower (by norm_num : (1:WithTop ℕ∞)≤3)
  have c := (hr.blockYX i).lower (by norm_num : (1:WithTop ℕ∞)≤3)
  have d := (hr.blockYY i).lower (by norm_num : (1:WithTop ℕ∞)≤3)
  have x := (hr.blockXX 1).lower (by norm_num : (1:WithTop ℕ∞)≤3)
  have y := (hr.blockXY 1).lower (by norm_num : (1:WithTop ℕ∞)≤3)
  have w := (hr.blockYX 1).lower (by norm_num : (1:WithTop ℕ∞)≤3)
  have r := (hr.blockYY 1).lower (by norm_num : (1:WithTop ℕ∞)≤3)
  obtain ⟨e₁,e₂,e₃,e₄⟩ := hv.blocks
  obtain ⟨h₁,h₂,h₃,h₄⟩ := variationBlocks hr hv
  unfold Base.contract
  rw [variation_plus (((a.times x).plus (b.times w)).plus (c.times y)) (d.times r),
    variation_plus ((a.times x).plus (b.times w)) (c.times y),
    variation_plus (a.times x) (b.times w),
    weightedVariation a x e₁,weightedVariation b w e₃,weightedVariation c y e₂,weightedVariation d r e₄,
    h₁,h₂,h₃,h₄]


lemma contractSmooth (h : Regular A z) (i : Fin 4) :
    AtSmooth 3 (fun t=>(A t).contract i) z :=
  ((((h.blockXX i).times (h.blockXX 1)).plus ((h.blockXY i).times (h.blockYX 1))).plus
    ((h.blockYX i).times (h.blockXY 1))).plus ((h.blockYY i).times (h.blockYY 1))

theorem primitive_deriv (ho : IsOpen U) (hz : z∈U)
    (h : ∀ p∈U,Regular A p) (hv : ∀ p∈U,VelocityZero A p) (i : Fin 4)
    {u v : Vec4→ℝ} (hu : ContDiffAt ℝ 3 u z) (hw : ContDiffAt ℝ 3 v z) :
    pderiv4 1 (primitive A i u v) z=
      pderiv4 2 (pderiv4 1 u) z+pderiv4 3 (pderiv4 1 v) z+
      (A 0).tr 2 z*pderiv4 1 u z+(A 0).tr 3 z*pderiv4 1 v z-
      ((A 0).xx i z*pderiv4 1 (responseXX A) z+(A 0).xy i z*pderiv4 1 (responseYX A) z+
        (A 0).yx i z*pderiv4 1 (responseXY A) z+(A 0).yy i z*pderiv4 1 (responseYY A) z) := by
  have hr := h z hz
  have hg := stationary_blocks ho hz h hv i
  have d2 := (stationary_blocks ho hz h hv 2).2.2.2.2
  have d3 := (stationary_blocks ho hz h hv 3).2.2.2.2
  have pd {f : Vec4→ℝ} (hf : ContDiffAt ℝ 3 f z) := PD.of_diff 1 (hf.differentiableAt (by norm_num))
  have pc {f : Vec4→ℝ} (hf : ContDiffAt ℝ 3 f z) (j : Fin 4) :
      PD 1 z (pderiv4 j f) (pderiv4 j (pderiv4 1 f) z) :=
    (PD.of_diff 1 ((contDiffAt_pderiv4 (n:=1) j hf (by norm_num)).differentiableAt one_ne_zero)).value
      (pderiv4_comm 1 j (hf.of_le (by norm_num)))
  have mul0 {f g : Vec4→ℝ} (hf : ContDiffAt ℝ 3 f z) (hg : ContDiffAt ℝ 3 g z)
      (h₀ : pderiv4 1 f z=0) : PD 1 z (fun w=>f w*g w) (f z*pderiv4 1 g z) :=
    (((pd hf).value h₀).mul (pd hg)).value (by ring)
  have a := mul0 (baseSmooth (hr.blockXX i)) (responseXX_smooth hr) hg.1
  have b := mul0 (baseSmooth (hr.blockXY i)) (responseYX_smooth hr) hg.2.1
  have c := mul0 (baseSmooth (hr.blockYX i)) (responseXY_smooth hr) hg.2.2.1
  have d := mul0 (baseSmooth (hr.blockYY i)) (responseYY_smooth hr) hg.2.2.2.1
  exact (((((pc hu 2).add (pc hw 3)).add
    (mul0 (baseSmooth (hr.trace 2)) hu d2)).add
    (mul0 (baseSmooth (hr.trace 3)) hw d3)).sub (((a.add b).add c).add d)).eq

theorem divVariation (ho : IsOpen U) (hz : z∈U)
    (h : ∀ p∈U,Regular A p) (hv : ∀ p∈U,VelocityZero A p)
    (i : Fin 4) {u v : Vec4→ℝ} {S T : Family}
    (hu : ContDiffAt ℝ 3 u z) (hw : ContDiffAt ℝ 3 v z)
    (hS : AtSmooth 3 S z) (hT : AtSmooth 3 T z)
    (hs₀ : S 0 z=0) (ht₀ : T 0 z=0)
    (hS' : ∀ p∈U,variation S p=pderiv4 1 u p)
    (hT' : ∀ p∈U,variation T p=pderiv4 1 v p) :
    variation (fun t=>(A t).div i (S t) (T t)) z=pderiv4 1 (primitive A i u v) z := by
  have hr := h z hz
  have a := (hS.partialDeriv (m:=2) 2).lower (by norm_num : (1:WithTop ℕ∞)≤2)
  have b := (hT.partialDeriv (m:=2) 3).lower (by norm_num : (1:WithTop ℕ∞)≤2)
  have c := (hr.trace 2).lower (by norm_num : (1:WithTop ℕ∞)≤3)
  have d := (hr.trace 3).lower (by norm_num : (1:WithTop ℕ∞)≤3)
  have s := hS.lower (by norm_num : (1:WithTop ℕ∞)≤3)
  have t := hT.lower (by norm_num : (1:WithTop ℕ∞)≤3)
  have e := (contractSmooth hr i).lower (by norm_num : (1:WithTop ℕ∞)≤3)
  have hs : pderiv4 2 (variation S) z=pderiv4 2 (pderiv4 1 u) z :=
    pderiv4_eq_of_eventuallyEq (by filter_upwards [ho.mem_nhds hz] with p hp using hS' p hp) 2
  have ht : pderiv4 3 (variation T) z=pderiv4 3 (pderiv4 1 v) z :=
    pderiv4_eq_of_eventuallyEq (by filter_upwards [ho.mem_nhds hz] with p hp using hT' p hp) 3
  change variation (fun x q=>pd 2 S x q+pd 3 T x q+(A x).tr 2 q*S x q+
    (A x).tr 3 q*T x q-(A x).contract i q) z=_
  rw [variation_minus (((a.plus b).plus (c.times s)).plus (d.times t)) e,
    variation_plus ((a.plus b).plus (c.times s)) (d.times t),
    variation_plus (a.plus b) (c.times s),variation_plus a b,
    weightedVariation c s hs₀,weightedVariation d t ht₀,
    variation_partial 2 (hS.lower (by norm_num)),variation_partial 3 (hT.lower (by norm_num)),
    hs,ht,hS' z hz,hT' z hz,contractVariation hr (hv z hz) i,
    primitive_deriv ho hz h hv i hu hw]

theorem divVariation_x (ho : IsOpen U) (hz : z∈U)
    (h : ∀ p∈U,Regular A p) (hv : ∀ p∈U,VelocityZero A p) :
    variation (fun t=>(A t).div 2 ((A t).xx 1) ((A t).yx 1)) z=
      pderiv4 1 (primitive A 2 (responseXX A) (responseYX A)) z :=
  divVariation ho hz h hv 2 (responseXX_smooth (h z hz)) (responseYX_smooth (h z hz))
    ((h z hz).blockXX 1) ((h z hz).blockYX 1) (hv z hz).blocks.1
    (hv z hz).blocks.2.2.1
    (fun p hp=>(variationBlocks (h p hp) (hv p hp)).1)
    (fun p hp=>(variationBlocks (h p hp) (hv p hp)).2.2.1)

theorem divVariation_y (ho : IsOpen U) (hz : z∈U)
    (h : ∀ p∈U,Regular A p) (hv : ∀ p∈U,VelocityZero A p) :
    variation (fun t=>(A t).div 3 ((A t).xy 1) ((A t).yy 1)) z=
      pderiv4 1 (primitive A 3 (responseXY A) (responseYY A)) z :=
  divVariation ho hz h hv 3 (responseXY_smooth (h z hz)) (responseYY_smooth (h z hz))
    ((h z hz).blockXY 1) ((h z hz).blockYY 1) (hv z hz).blocks.2.1
    (hv z hz).blocks.2.2.2
    (fun p hp=>(variationBlocks (h p hp) (hv p hp)).2.1)
    (fun p hp=>(variationBlocks (h p hp) (hv p hp)).2.2.2)

end TruthMines.SubextremalKerrHorizonGluing.Pulse.ShiftVariation
