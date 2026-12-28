module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ShiftVariationDivergence

/-!
# Compact stationary torsion variation

At a stationary angular seed and trace-free incident variation, the
normalized torsion perturbation plus the actual angular-divergence
primitive is constant along every generator. This identity is for
the differentiated nonlinear vacuum constraint, and permits solving
the torsion backwards from its exact terminal value.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse.ShiftVariation

open TruthMines.BlackHoleUniqueness Optics

variable {A : ℝ→Base} {P : Family} {U : Set Vec4} {z : Vec4}

structure ShiftRegular (A : ℝ→Base) (P : Family) (z : Vec4) : Prop extends Regular A z where
  lapse : AtSmooth 4 (fun t=>(A t).Ω) z
  shift : AtSmooth 3 P z
  lapse_ne : (A 0).Ω z≠0

namespace ShiftRegular

lemma qSmooth (h : ShiftRegular A P z) : AtSmooth 4 (fun t=>(A t).q) z := by
  convert (h.lapse.times h.lapse).scale (-2) using 1
  funext t p
  unfold Base.q
  ring

lemma logSmooth (h : ShiftRegular A P z) (i : Fin 4) : AtSmooth 3 (fun t=>(A t).logD i) z :=
  (h.qSmooth.partialDeriv (m:=3) i).quotient ((h.qSmooth.lower (by norm_num : (3:WithTop ℕ∞)≤4)).scale 2)
    (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (pow_ne_zero _ h.lapse_ne)))

lemma ratioSmooth (h : ShiftRegular A P z) :
    AtSmooth 3 (fun t p=>P t p/(4*(A t).Ω p^2)) z := by
  have hs := h.lapse.lower (by norm_num : (3:WithTop ℕ∞)≤4)
  have ht := h.shift.quotient ((hs.times hs).scale 4)
    (mul_ne_zero (by norm_num) (mul_ne_zero h.lapse_ne h.lapse_ne))
  convert ht using 1
  funext t p
  ring

lemma normalizedSmooth (h : ShiftRegular A P z) (i : Fin 4) :
    AtSmooth 3 (fun t=>normalizedShift (A t) (P t) i) z :=
  h.ratioSmooth.minus (h.logSmooth i)

end ShiftRegular

lemma TraceFree.traceVariation (ho : IsOpen U) (hz : z∈U)
    (h : ∀ p∈U,Regular A p) (hv : ∀ p∈U,VelocityZero A p)
    (ht : ∀ p∈U,responseXX A p+responseYY A p=0) :
    variation (fun t=>(A t).tr 1) z=0 := by
  have hr := h z hz
  have hV := variationBlocks hr (hv z hz)
  unfold Base.tr
  rw [variation_plus ((hr.blockXX 1).lower (by norm_num)) ((hr.blockYY 1).lower (by norm_num)),
    hV.1,hV.2.2.2]
  rw [← pderiv4_add ((responseXX_smooth hr).differentiableAt (by norm_num))
    ((responseYY_smooth hr).differentiableAt (by norm_num)),
    pderiv4_eq_of_eventuallyEq (by filter_upwards [ho.mem_nhds hz] with p hp using ht p hp) 1,
    pderiv4_const]

lemma divSmooth (h : Regular A z) {S T : Family}
    (hs : AtSmooth 3 S z) (ht : AtSmooth 3 T z) (i : Fin 4) :
    AtSmooth 2 (fun t=>(A t).div i (S t) (T t)) z :=
  (((hs.partialDeriv (m:=2) 2).plus (ht.partialDeriv (m:=2) 3)).plus
    (((h.trace 2).lower (by norm_num : (2:WithTop ℕ∞)≤3)).times
      (hs.lower (by norm_num : (2:WithTop ℕ∞)≤3)))).plus
    (((h.trace 3).lower (by norm_num : (2:WithTop ℕ∞)≤3)).times
      (ht.lower (by norm_num : (2:WithTop ℕ∞)≤3))) |>.minus
    ((contractSmooth h i).lower (by norm_num : (2:WithTop ℕ∞)≤3))

theorem normalized_linear (ho : IsOpen U) (hz : z∈U)
    (h : ∀ p∈U,ShiftRegular A P p) (hv : ∀ p∈U,VelocityZero A p)
    (ht : ∀ p∈U,responseXX A p+responseYY A p=0) (i : Fin 4)
    {S T : Family} (hS : AtSmooth 3 S z) (hT : AtSmooth 3 T z)
    {u v : Vec4→ℝ}
    (hd : variation (fun t=>(A t).div i (S t) (T t)) z=
      pderiv4 1 (primitive A i u v) z)
    (he : ∀ᶠ t in 𝓝 (0:ℝ),
      pderiv4 1 (normalizedShift (A t) (P t) i) z=
        -(A t).tr 1 z*(P t z/(4*(A t).Ω z^2)+(A t).logD i z)+
          pderiv4 i ((A t).tr 1) z-(A t).div i (S t) (T t) z) :
    pderiv4 1 (variation (fun t=>normalizedShift (A t) (P t) i)) z=
      -pderiv4 1 (primitive A i u v) z := by
  have hr := h z hz
  have hR (p : Vec4) (hp : p∈U) := (h p hp).toRegular
  have htr := (hr.trace 1).lower (by norm_num : (1:WithTop ℕ∞)≤3)
  have hratio := ((hr.ratioSmooth).plus (hr.logSmooth i)).lower (by norm_num : (1:WithTop ℕ∞)≤3)
  have hneg : AtSmooth 1 (fun t p=> -(A t).tr 1 p) z := by
    simpa only [zero_sub] using (AtSmooth.const 0).minus htr
  have hpd := ((hr.trace 1).partialDeriv (m:=2) i).lower (by norm_num : (1:WithTop ℕ∞)≤2)
  have hdiv := (divSmooth hr.toRegular hS hT i).lower (by norm_num : (1:WithTop ℕ∞)≤2)
  have hQ := hr.normalizedSmooth i
  rw [← variation_partial 1 (hQ.lower (by norm_num))]
  have hh := variation_eq_germ ((hQ.partialDeriv (m:=2) 1).lower (by norm_num))
    (((hneg.times hratio).plus hpd).minus hdiv) he
  rw [hh,variation_minus ((hneg.times hratio).plus hpd) hdiv,
    variation_plus (hneg.times hratio) hpd,variation_times hneg hratio,
    variation_partial i ((hr.trace 1).lower (by norm_num)),hd]
  have hzero : variation (fun t=>(A t).tr 1) z=0 := TraceFree.traceVariation ho hz hR hv ht
  have hvarneg : variation (fun t p=> -(A t).tr 1 p) z=0 := by
    have h₀ := (variation_spec htr.pointDiff).neg
    apply (variation_spec hneg.pointDiff).unique
    convert h₀ using 1
    rw [hzero,neg_zero]
  have hb : (A 0).tr 1 z=0 := by unfold Base.tr; rw [(hv z hz).blocks.1,(hv z hz).blocks.2.2.2,add_zero]
  have hd₀ : pderiv4 i (variation (fun t=>(A t).tr 1)) z=0 :=
    (pderiv4_eq_of_eventuallyEq (by filter_upwards [ho.mem_nhds hz] with p hp
      using TraceFree.traceVariation ho hp hR hv ht) i).trans (pderiv4_const _ _ _)
  rw [hvarneg,hd₀]
  change 0*_+(-(A 0).tr 1 z)*_+0-pderiv4 1 (primitive A i u v) z=_
  rw [hb]
  ring

end TruthMines.SubextremalKerrHorizonGluing.Pulse.ShiftVariation
