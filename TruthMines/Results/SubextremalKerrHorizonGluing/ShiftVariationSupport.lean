module

public import TruthMines.Results.SubextremalKerrHorizonGluing.NormalizedShiftVariation

/-!
# Constancy of the torsion variation and compact-support endpoints

A vanishing pulse on a neighborhood has zero angular-divergence
primitive and zero lapse contribution. The remaining normalized
torsion variation is precisely the scaled physical shift variation.
-/
@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse.ShiftVariation

open TruthMines.BlackHoleUniqueness Optics

variable {A : ℝ→Base} {P : Family} {U : Set Vec4} {z : Vec4}

lemma primitiveSmooth (hr : Regular A z) (i : Fin 4)
    {u v : Vec4→ℝ} (hu : ContDiffAt ℝ 3 u z) (hv : ContDiffAt ℝ 3 v z) :
    ContDiffAt ℝ 2 (primitive A i u v) z := by
  have hp {f : Vec4→ℝ} (hf : ContDiffAt ℝ 3 f z) (j : Fin 4) :
      ContDiffAt ℝ 2 (pderiv4 j f) z := contDiffAt_pderiv4 (n:=2) j hf (by norm_num)
  have h₁ := ((baseSmooth (hr.blockXX i)).mul (responseXX_smooth hr)).of_le (by norm_num : (2:WithTop ℕ∞)≤3)
  have h₂ := ((baseSmooth (hr.blockXY i)).mul (responseYX_smooth hr)).of_le (by norm_num : (2:WithTop ℕ∞)≤3)
  have h₃ := ((baseSmooth (hr.blockYX i)).mul (responseXY_smooth hr)).of_le (by norm_num : (2:WithTop ℕ∞)≤3)
  have h₄ := ((baseSmooth (hr.blockYY i)).mul (responseYY_smooth hr)).of_le (by norm_num : (2:WithTop ℕ∞)≤3)
  exact ((((hp hu 2).add (hp hv 3)).add (((baseSmooth (hr.trace 2)).mul hu).of_le (by norm_num))).add
    (((baseSmooth (hr.trace 3)).mul hv).of_le (by norm_num))).sub (((h₁.add h₂).add h₃).add h₄)

def constantReading (A : ℝ→Base) (P : Family) (i : Fin 4) (u v : Vec4→ℝ) (z : Vec4) :=
  variation (fun t=>normalizedShift (A t) (P t) i) z+primitive A i u v z

lemma constantReading_smooth (hr : ShiftRegular A P z) (i : Fin 4)
    {u v : Vec4→ℝ} (hu : ContDiffAt ℝ 3 u z) (hv : ContDiffAt ℝ 3 v z) :
    ContDiffAt ℝ 2 (constantReading A P i u v) z :=
  (variation_regular (m:=2) (hr.normalizedSmooth i)).add (primitiveSmooth hr.toRegular i hu hv)

lemma constantReading_deriv (hr : ShiftRegular A P z) (i : Fin 4)
    {u v : Vec4→ℝ} (hu : ContDiffAt ℝ 3 u z) (hv : ContDiffAt ℝ 3 v z)
    (he : pderiv4 1 (variation (fun t=>normalizedShift (A t) (P t) i)) z=
      -pderiv4 1 (primitive A i u v) z) :
    pderiv4 1 (constantReading A P i u v) z=0 := by
  unfold constantReading
  rw [pderiv4_add ((variation_regular (m:=2) (hr.normalizedSmooth i)).differentiableAt (by norm_num))
    ((primitiveSmooth hr.toRegular i hu hv).differentiableAt (by norm_num)),he,neg_add_cancel]

lemma ray_constant {s t : ℝ} {f : Vec4→ℝ} (hs : s∈Ioo (1/2:ℝ) (3/2))
    (ht : t∈Ioo (1/2:ℝ) (3/2)) (p : Pt2) (hp : normSq2 p<4)
    (hc : ∀ z∈strip,DifferentiableAt ℝ f z)
    (hf : ∀ z∈strip,z 0=0→pderiv4 1 f z=0) :
    f (mkVec4 0 t p.1 p.2)=f (mkVec4 0 s p.1 p.2) := by
  let γ (r : ℝ) := mkVec4 0 r p.1 p.2
  have hγ : γ=(fun r : ℝ=>mkVec4 0 0 p.1 p.2+r•basisVec4 1) := by
    funext r
    ext j
    fin_cases j <;> simp [γ,basisVec4_apply]
  have hd (r : ℝ) (hr : r∈uIcc s t) : HasDerivAt (f ∘ γ) 0 r := by
    have hm : γ r∈strip :=
      ⟨by
        rcases le_total s t with hst|hts
        · rw [uIcc_of_le hst] at hr
          exact ⟨hs.1.trans_le hr.1,hr.2.trans_lt ht.2⟩
        · rw [uIcc_of_ge hts] at hr
          exact ⟨ht.1.trans_le hr.1,hr.2.trans_lt hs.2⟩,
        by simpa [γ,normSq2] using hp⟩
    have hγ' : HasDerivAt γ (basisVec4 1) r := by rw [hγ]; exact hasDerivAt_shift_basisVec4 _ 1 r
    have he := (hc _ hm).hasFDerivAt.comp_hasDerivAt r hγ'
    change HasDerivAt (f ∘ γ) (pderiv4 1 f (γ r)) r at he
    rw [hf _ hm (by simp [γ])] at he
    exact he
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr=>hd r hr)
    (intervalIntegrable_const (c:=(0:ℝ)) (a:=s) (b:=t))
  simp only [intervalIntegral.integral_const,smul_zero,Function.comp_apply] at he
  exact sub_eq_zero.mp he.symm

lemma primitive_zero (hz : z∈U) (ho : IsOpen U)
    (h₁ : ∀ᶠ p in 𝓝 z,variation (fun t=>(A t).l) p=0)
    (h₂ : ∀ᶠ p in 𝓝 z,variation (fun t=>(A t).m) p=0)
    (h₃ : ∀ᶠ p in 𝓝 z,variation (fun t=>(A t).n) p=0) :
    primitive A 2 (responseXX A) (responseYX A) z=0 ∧
    primitive A 3 (responseXY A) (responseYY A) z=0 := by
  have ha (F : Vec4→ℝ) (he : F=ᶠ[𝓝 z] fun _=>0) (i : Fin 4) :
      F z=0 ∧ pderiv4 i F z=0 :=
    ⟨he.self_of_nhds,(pderiv4_eq_of_eventuallyEq he i).trans (pderiv4_const _ _ _)⟩
  have hx : responseXX A=ᶠ[𝓝 z] fun _=>0 := by
    filter_upwards [h₁,h₂] with p h₁ h₂ using by simp [responseXX,h₁,h₂]
  have hy : responseXY A=ᶠ[𝓝 z] fun _=>0 := by
    filter_upwards [h₂,h₃] with p h₂ h₃ using by simp [responseXY,h₂,h₃]
  have hw : responseYX A=ᶠ[𝓝 z] fun _=>0 := by
    filter_upwards [h₁,h₂] with p h₁ h₂ using by simp [responseYX,h₁,h₂]
  have hh : responseYY A=ᶠ[𝓝 z] fun _=>0 := by
    filter_upwards [h₂,h₃] with p h₂ h₃ using by simp [responseYY,h₂,h₃]
  obtain ⟨x0,x1⟩ := ha _ hx 2
  obtain ⟨y0,y1⟩ := ha _ hy 2
  obtain ⟨w0,w1⟩ := ha _ hw 3
  obtain ⟨h0,h1⟩ := ha _ hh 3
  simp [primitive,x0,x1,y0,y1,w0,w1,h0,h1]

theorem normalized_quiet (hz : z∈U) (ho : IsOpen U)
    (h : ∀ p∈U,ShiftRegular A P p) (i : Fin 4)
    (hΩ : ∀ᶠ p in 𝓝 z,variation (fun t=>(A t).Ω) p=0) :
    variation (fun t=>normalizedShift (A t) (P t) i) z=
      variation P z/(4*((A 0).Ω z)^2) := by
  have hr := h z hz
  have hQ (p : Vec4) (hp : p∈U) (h₀ : variation (fun t=>(A t).Ω) p=0) :
      variation (fun t=>(A t).q) p=0 := by
    let hΩp := (h p hp).lapse.lower (by norm_num : (1:WithTop ℕ∞)≤4)
    have he : (fun t : ℝ=> (A t).q)=fun t w=> -2*((A t).Ω w*(A t).Ω w) := by
      funext t w
      unfold Base.q
      ring
    rw [he,variation_scale _ (hΩp.times hΩp),variation_times hΩp hΩp,h₀]
    ring
  have hqe : variation (fun t=>(A t).q)=ᶠ[𝓝 z] fun _=>0 := by
    filter_upwards [ho.mem_nhds hz,hΩ] with p hp h₀ using hQ p hp h₀
  have hq := hqe.self_of_nhds
  have hqd : pderiv4 i (variation (fun t=>(A t).q)) z=0 :=
    (pderiv4_eq_of_eventuallyEq hqe i).trans (pderiv4_const _ _ _)
  have hlog : variation (fun t=>(A t).logD i) z=0 := by
    let hq₀ := hr.qSmooth.lower (by norm_num : (1:WithTop ℕ∞)≤4)
    let hq₁ := hr.qSmooth.lower (by norm_num : (2:WithTop ℕ∞)≤4)
    change variation (fun t p=>pd i (fun x=>(A x).q) t p/(2*(A t).q p)) z=0
    rw [variation_quotient (hq₁.partialDeriv (m:=1) i) (hq₀.scale 2)
      (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (pow_ne_zero _ hr.lapse_ne))),
      variation_partial i hq₁,variation_scale 2 hq₀,hq,hqd]
    ring
  let hΩ₀ := hr.lapse.lower (by norm_num : (1:WithTop ℕ∞)≤4)
  have hratio : variation (fun t p=>P t p/(4*(A t).Ω p^2)) z=
      variation P z/(4*((A 0).Ω z)^2) := by
    rw [show (fun t p=>P t p/(4*(A t).Ω p^2))=
      (fun t p=>P t p/(4*((A t).Ω p*(A t).Ω p))) by funext; ring,
      variation_quotient (hr.shift.lower (by norm_num)) ((hΩ₀.times hΩ₀).scale 4)
      (mul_ne_zero (by norm_num) (mul_ne_zero hr.lapse_ne hr.lapse_ne)),
      variation_scale 4 (hΩ₀.times hΩ₀),variation_times hΩ₀ hΩ₀,hΩ.self_of_nhds]
    field_simp [hr.lapse_ne]
    ring
  unfold normalizedShift
  rw [variation_minus (hr.ratioSmooth.lower (by norm_num)) ((hr.logSmooth i).lower (by norm_num)),
    hratio,hlog,sub_zero]

end TruthMines.SubextremalKerrHorizonGluing.Pulse.ShiftVariation
