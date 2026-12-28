-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.ZeroModeKernelMellin4

/-! # The completed zero frequency is exactly the original pair of vertical contours -/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory Complex
open scoped Classical BigOperators Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V3" => Fin 3→ℝ

def primarySigLine4 (f : RealGL4→ℂ) (p k : ℕ) (ε : ℝ) (α : ℝ) (r : ℕ) (t : ℝ) : ℂ :=
  let z := vertical4 1 t
  zeroFreqZetaSeries4 p k (1+z)*
    (p:ℂ)^((((3:ℝ)/2*(k:ℝ):ℝ):ℂ)+((3*(k:ℝ)*α:ℝ):ℂ)*z)*
    archDiscMomentBySig4 f ε r ((α:ℂ)*z)*gaussianMellinTilde z

def dualSigLine4 (f : RealGL4→ℂ) (p k : ℕ) (ε : ℝ) (α : ℝ) (r : ℕ) (t : ℝ) : ℂ :=
  let u := vertical4 (3/4) t
  let β := 1-α
  zeroFreqZetaSeries4 p k u*(p:ℂ)^(((3*(k:ℝ)*β:ℝ):ℂ)*u)*
    (quarticYunGamma r u/quarticYunGamma r (1-u))*
    archDiscMomentBySig4 f ε r (-(1:ℂ)/2+(β:ℂ)*u)*gaussianMellinTilde u

private theorem shellJacobian4_cpow (p k : ℕ) (hp : p.Prime) :
    (shellJacobian4 p k:ℂ)=(p:ℂ)^((3*(k:ℝ)/2:ℝ):ℂ) := by
  rw [←Complex.ofReal_natCast,←Complex.ofReal_cpow (by exact_mod_cast hp.pos.le : (0:ℝ)≤p)]
  rfl

private theorem primaryLine_eq4 (f : RealGL4→ℂ) (p k : ℕ) (hp : p.Prime) (ε : ℝ) (r : ℕ) (α t : ℝ) :
    (shellJacobian4 p k:ℂ)*
      ((∫ b : V3,weightedLaplaceIntegrand4 (maskedOrbital4 f ε r) (rawLogAtNormalized4 p k ε)
        ((0:ℂ)+(α:ℂ)*vertical4 1 t) b)*primaryMellinLine4 t*
        zeroFreqZetaSeries4 p k (vertical4 (1+1) t)) =
      primarySigLine4 f p k ε α r t := by
  have hp0 : (p:ℂ)≠0 := by exact_mod_cast hp.ne_zero
  rw [rawLogMoment4 f p k hp,shellJacobian4_cpow p k hp]
  unfold primarySigLine4 primaryMellinLine4
  dsimp only
  rw [show vertical4 (1+1) t=1+vertical4 1 t from by unfold vertical4; push_cast; ring]
  simp only [zero_add]
  rw [show (p:ℂ)^((3*(k:ℝ)/2:ℝ):ℂ)*((p:ℂ)^(((3*(k:ℝ):ℝ):ℂ)*((α:ℂ)*vertical4 1 t))*
      archDiscMomentBySig4 f ε r ((α:ℂ)*vertical4 1 t)*gaussianMellinTilde (vertical4 1 t)*
      zeroFreqZetaSeries4 p k (1+vertical4 1 t))=
      ((p:ℂ)^((3*(k:ℝ)/2:ℝ):ℂ)*((p:ℂ)^(((3*(k:ℝ):ℝ):ℂ)*((α:ℂ)*vertical4 1 t))))*
        archDiscMomentBySig4 f ε r ((α:ℂ)*vertical4 1 t)*gaussianMellinTilde (vertical4 1 t)*
        zeroFreqZetaSeries4 p k (1+vertical4 1 t) by ring,
    ←Complex.cpow_add _ _ hp0]
  have he : ((3*(k:ℝ)/2:ℝ):ℂ)+((3*(k:ℝ):ℝ):ℂ)*((α:ℂ)*vertical4 1 t)=
      (((3:ℝ)/2*(k:ℝ):ℝ):ℂ)+((3*(k:ℝ)*α:ℝ):ℂ)*vertical4 1 t := by push_cast; ring
  rw [he]
  ring

private theorem dualLine_eq4 (f : RealGL4→ℂ) (p k : ℕ) (hp : p.Prime) (ε : ℝ) (r : ℕ) (α t : ℝ) :
    (shellJacobian4 p k:ℂ)*
      ((∫ b : V3,weightedLaplaceIntegrand4 (maskedOrbital4 f ε r) (rawLogAtNormalized4 p k ε)
        (((-1/2:ℝ):ℂ)+((1-α:ℝ):ℂ)*vertical4 (3/4) t) b)*dualMellinLine4 r t*
        zeroFreqZetaSeries4 p k (vertical4 (0+3/4) t)) =
      dualSigLine4 f p k ε α r t := by
  have hp0 : (p:ℂ)≠0 := by exact_mod_cast hp.ne_zero
  rw [rawLogMoment4 f p k hp,shellJacobian4_cpow p k hp]
  unfold dualSigLine4 dualMellinLine4
  simp only [zero_add]
  let w := ((-1/2:ℝ):ℂ)+((1-α:ℝ):ℂ)*vertical4 (3/4) t
  have hw : w= -(1:ℂ)/2+((1-α:ℝ):ℂ)*vertical4 (3/4) t := by unfold w; push_cast; ring
  let J := ((3*(k:ℝ)/2:ℝ):ℂ)
  let s := ((3*(k:ℝ):ℝ):ℂ)*w
  have hs : J+s=((3*(k:ℝ)*(1-α):ℝ):ℂ)*vertical4 (3/4) t := by unfold J s w; push_cast; ring
  change (p:ℂ)^J*((p:ℂ)^s*archDiscMomentBySig4 f ε r w*_*_)=_
  rw [←hw,←hs,Complex.cpow_add _ _ hp0]
  ring

theorem zeroPrimarySeries4 (p k : ℕ) (hp : p.Prime) (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (ε : ℤ) (he : ε=1∨ε= -1) (α : ℝ) (hα : 0<α) (r : ℕ) :
    Integrable (primarySigLine4 f p k ε α r) ∧
    HasSum (fun m : ℕ=>(shellJacobian4 p k:ℂ)*
      (quarticCoefficientMean4 (ε*(p:ℤ)^k) (m+1)/((m+1:ℕ):ℂ))*
      (∫ b : V3,zeroPrimaryKernel4 f p k ε r α (m+1:ℕ) b))
      (((2*Real.pi:ℝ):ℂ)⁻¹*∫ t : ℝ,primarySigLine4 f p k ε α r t) := by
  have he' : |(ε:ℝ)|=1 := by rcases he with h|h <;> rw [h] <;> norm_num
  have hc : (ε:ℝ)≠0 := abs_pos.mp (by rw [he']; norm_num)
  have hi := rawLogMoment4_integrable f hf p k ε he' r (0+α*1) (by linarith)
  obtain ⟨hI,hS⟩ := logKernelDirichlet_hasSum4 p k hp ε he
    (maskedOrbital4 f ε r) (rawLogAtNormalized4 p k ε)
    (maskedOrbital4_measurable f hf ε hc r) (rawLogAtNormalized4_measurable p k ε)
    0 α 1 1 (by norm_num) primaryMellinLine4 primaryMellinLine4_measurable
    primaryMellinLine4_integrable hi (fun y=>(gaussianCutoffF y:ℂ)) primaryMellinLine4_inversion
  have hI' := hI.const_mul (shellJacobian4 p k:ℂ)
  refine ⟨hI'.congr (Eventually.of_forall fun t=>primaryLine_eq4 f p k hp (ε:ℝ) r α t),?_⟩
  have hS' := hS.mul_left (shellJacobian4 p k:ℂ)
  have hE : (shellJacobian4 p k:ℂ)*(((2*Real.pi:ℝ):ℂ)⁻¹*∫ t : ℝ,
      (∫ b : V3,weightedLaplaceIntegrand4 (maskedOrbital4 f ε r) (rawLogAtNormalized4 p k ε)
        ((0:ℂ)+(α:ℂ)*vertical4 1 t) b)*primaryMellinLine4 t*zeroFreqZetaSeries4 p k (vertical4 (1+1) t))=
      ((2*Real.pi:ℝ):ℂ)⁻¹*∫ t : ℝ,primarySigLine4 f p k ε α r t := by
    rw [mul_left_comm,←integral_const_mul]
    simp_rw [primaryLine_eq4 f p k hp]
  simp only [Complex.ofReal_zero] at hS'
  rw [hE] at hS'
  apply hS'.congr_fun
  intro m
  unfold zeroPrimaryKernel4
  simp only [Complex.ofReal_one,Complex.cpow_neg_one,div_eq_mul_inv]
  ring

theorem zeroDualSeries4 (p k : ℕ) (hp : p.Prime) (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (ε : ℤ) (he : ε=1∨ε= -1) (α : ℝ) (hα : α<1) (r : ℕ) (hr : r≤3) :
    Integrable (dualSigLine4 f p k ε α r) ∧
    HasSum (fun m : ℕ=>(shellJacobian4 p k:ℂ)*quarticCoefficientMean4 (ε*(p:ℤ)^k) (m+1)*
      (∫ b : V3,zeroDualKernel4 f p k ε r α (m+1:ℕ) b))
      (((2*Real.pi:ℝ):ℂ)⁻¹*∫ t : ℝ,dualSigLine4 f p k ε α r t) := by
  have he' : |(ε:ℝ)|=1 := by rcases he with h|h <;> rw [h] <;> norm_num
  have hc : (ε:ℝ)≠0 := abs_pos.mp (by rw [he']; norm_num)
  have hi := rawLogMoment4_integrable f hf p k ε he' r (-1/2+(1-α)*(3/4)) (by linarith)
  obtain ⟨hI,hS⟩ := logKernelDirichlet_hasSum4 p k hp ε he
    (maskedOrbital4 f ε r) (rawLogAtNormalized4 p k ε)
    (maskedOrbital4_measurable f hf ε hc r) (rawLogAtNormalized4_measurable p k ε)
    (-1/2) (1-α) (3/4) 0 (by norm_num) (dualMellinLine4 r) (dualMellinLine4_measurable r)
    (dualMellinLine4_integrable r hr) hi (dualArchKernel4 r) (dualMellinLine4_inversion r hr)
  have hI' := hI.const_mul (shellJacobian4 p k:ℂ)
  simp_rw [dualLine_eq4 f p k hp] at hI'
  refine ⟨hI',?_⟩
  have hS' := hS.mul_left (shellJacobian4 p k:ℂ)
  have hE : (shellJacobian4 p k:ℂ)*(((2*Real.pi:ℝ):ℂ)⁻¹*∫ t : ℝ,
      (∫ b : V3,weightedLaplaceIntegrand4 (maskedOrbital4 f ε r) (rawLogAtNormalized4 p k ε)
        (((-1/2:ℝ):ℂ)+((1-α:ℝ):ℂ)*vertical4 (3/4) t) b)*dualMellinLine4 r t*
        zeroFreqZetaSeries4 p k (vertical4 (0+3/4) t))=
      ((2*Real.pi:ℝ):ℂ)⁻¹*∫ t : ℝ,dualSigLine4 f p k ε α r t := by
    rw [mul_left_comm,←integral_const_mul]
    simp_rw [dualLine_eq4 f p k hp]
  rw [hE] at hS'
  apply hS'.congr_fun
  intro m
  unfold zeroDualKernel4
  simp
  ring

theorem zeroFrequency_initialContours4 (p k : ℕ) (hp : p.Prime) (f : RealGL4→ℂ)
    (hf : IsAdmissibleArchTest4 f) (α : ℝ) (hα : 0<α) (hα' : α<1) :
    (∑ ε∈({(1:ℤ),(-1:ℤ)}:Finset ℤ),∑' m : ℕ,
      quarticCoefficientMean4 (ε*(p:ℤ)^k) (m+1)/((m+1:ℕ):ℂ)*
        (∫ x : V3,smoothedAFEKernel4 f p k (m+1) ε α x))=
      ((2*Real.pi:ℝ):ℂ)⁻¹*(∫ t : ℝ,zeroModeIntegrand1 f p k α (vertical4 1 t))+
      ((2*Real.pi:ℝ):ℂ)⁻¹*(∫ t : ℝ,zeroModeIntegrand2 f p k α (vertical4 (3/4) t)) := by
  let E : Finset ℤ := {1,-1}
  have he (ε : ℤ) (hε : ε∈E) : ε=1∨ε= -1 := by simpa [E] using hε
  have hP (ε : ℤ) (hε : ε∈E) (r : ℕ) := zeroPrimarySeries4 p k hp f hf ε (he ε hε) α hα r
  have hD (ε : ℤ) (hε : ε∈E) (r : ℕ) (hr : r∈Finset.range 3) :=
    zeroDualSeries4 p k hp f hf ε (he ε hε) α hα' r (by have := Finset.mem_range.mp hr; omega)
  have hsum (ε : ℤ) (hε : ε∈E) :
      (∑' m : ℕ,quarticCoefficientMean4 (ε*(p:ℤ)^k) (m+1)/((m+1:ℕ):ℂ)*
        (∫ x : V3,smoothedAFEKernel4 f p k (m+1) ε α x))=
      ∑ r∈Finset.range 3,(((2*Real.pi:ℝ):ℂ)⁻¹*∫ t : ℝ,primarySigLine4 f p k ε α r t)+
      ∑ r∈Finset.range 3,(((2*Real.pi:ℝ):ℂ)⁻¹*∫ t : ℝ,dualSigLine4 f p k ε α r t) := by
    have hS := hasSum_sum (s:=Finset.range 3) (fun r hr=>((hP ε hε r).2.add (hD ε hε r hr).2))
    have hε' : |(ε:ℝ)|=1 := by rcases he ε hε with h|h <;> rw [h] <;> norm_num
    rw [←Finset.sum_add_distrib]
    apply HasSum.tsum_eq
    apply hS.congr_fun
    intro m
    let M := m+1
    have hM : (M:ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero m
    rw [zeroKernel4_integralSplit f hf p k M hp (Nat.succ_pos _) ε hε' α hα hα']
    rw [←mul_assoc,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    field_simp [hM] <;> ring
  change (∑ ε∈E,_)=_
  rw [Finset.sum_congr rfl (fun ε hε=>hsum ε hε),Finset.sum_add_distrib]
  simp_rw [←Finset.mul_sum]
  have hPi : (∑ ε∈E,∑ r∈Finset.range 3,∫ t : ℝ,primarySigLine4 f p k ε α r t)=
      ∫ t : ℝ,∑ ε∈E,∑ r∈Finset.range 3,primarySigLine4 f p k ε α r t := by
    rw [integral_finset_sum _ (fun ε hε=>integrable_finset_sum _ (fun r _=>(hP ε hε r).1))]
    exact Finset.sum_congr rfl fun ε hε=>(integral_finset_sum _ (fun r _=>(hP ε hε r).1)).symm
  have hDi : (∑ ε∈E,∑ r∈Finset.range 3,∫ t : ℝ,dualSigLine4 f p k ε α r t)=
      ∫ t : ℝ,∑ ε∈E,∑ r∈Finset.range 3,dualSigLine4 f p k ε α r t := by
    rw [integral_finset_sum _ (fun ε hε=>integrable_finset_sum _ (fun r hr=>(hD ε hε r hr).1))]
    exact Finset.sum_congr rfl fun ε hε=>(integral_finset_sum _ (fun r hr=>(hD ε hε r hr).1)).symm
  rw [hPi,hDi]
  have hPe (t : ℝ) : (∑ ε∈E,∑ r∈Finset.range 3,primarySigLine4 f p k ε α r t)=zeroModeIntegrand1 f p k α (vertical4 1 t) := by
    unfold zeroModeIntegrand1 primarySigLine4
    dsimp only
    rw [archDiscMomentTotal4_eq_signatureSum f hf _ (by simp [vertical4,Complex.mul_re]; linarith)]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    norm_num [E,Finset.sum_insert,Finset.sum_singleton]
  have hDe (t : ℝ) : (∑ ε∈E,∑ r∈Finset.range 3,dualSigLine4 f p k ε α r t)=zeroModeIntegrand2 f p k α (vertical4 (3/4) t) := by
    unfold zeroModeIntegrand2 dualSigLine4
    dsimp only
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    norm_num [E,Finset.sum_insert,Finset.sum_singleton]
    ring
  simp_rw [hPe,hDe]

end TruthMines.Results.GL4BeyondEndoscopy
