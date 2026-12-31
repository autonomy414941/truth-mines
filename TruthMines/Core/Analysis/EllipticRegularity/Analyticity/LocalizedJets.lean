/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Analyticity.WeightedProduct
import Mathlib.Analysis.Normed.Operator.Prod

/-! # Localization of the genuine first-order system jets -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped NNReal ContDiff Topology
namespace TruthMines.Core.Analysis.EllipticRegularity.Analyticity

variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An ordinary smooth extension of the phase-space field, equal to the
actual value and its derivative on the neighborhood of the cutoff support.
No extension of the equation off that neighborhood is required. -/
structure LocalizedJets (ρ:E→ℝ) (u:E→F) (g:E→F×(E→L[ℝ]F)) where
  U : Set E
  open_U : IsOpen U
  support_sub : tsupport ρ⊆U
  smooth_u : ContDiff ℝ ∞ u
  smooth_g : ContDiff ℝ ∞ g
  fst_eq : ∀ x, u x=(g x).1
  snd_eq : ∀ x∈U, (g x).2=fderiv ℝ u x

namespace LocalizedJets
variable {ρ:E→ℝ} {u:E→F} {g:E→F×(E→L[ℝ]F)}

theorem cutoff_zero (P:LocalizedJets ρ u g) {x:E} (hx:x∉P.U) : ρ x=0 :=
  notMem_support.mp (fun h=>hx (P.support_sub (subset_tsupport _ h)))

theorem cutoffDerivative_zero (P:LocalizedJets ρ u g) (e:E) {x:E} (hx:x∉P.U) :
    along e ρ x=0 := by
  unfold along
  rw [fderiv_of_notMem_tsupport ℝ (fun h=>hx (P.support_sub h)),ContinuousLinearMap.zero_apply]

theorem cutoffSecondDerivative_zero (P:LocalizedJets ρ u g) (e d:E) {x:E} (hx:x∉P.U) :
    along d (along e ρ) x=0 := by
  unfold along
  rw [fderiv_of_notMem_tsupport ℝ (fun h=>hx (P.support_sub (tsupport_fderiv_apply_subset ℝ e h))),
    ContinuousLinearMap.zero_apply]

theorem fstJet (P:LocalizedJets ρ u g) (n:ℕ) (v:Fin n→E) (x:E) :
    pw ρ n (plainJet u n v) x=(weightedJet ρ g n v x).1 := by
  let L := ContinuousLinearMap.fst ℝ F (E→L[ℝ]F)
  have hu : u=L∘g := funext P.fst_eq
  unfold pw plainJet weightedJet
  rw [hu,L.iteratedFDeriv_comp_left P.smooth_g.contDiffAt (by simp)]
  rfl

theorem sndJet (P:LocalizedJets ρ u g) (n:ℕ) (v:Fin (n+1)→E) {x:E} (hx:x∈P.U) :
    pw ρ n (plainJet u (n+1) v) x=(weightedJet ρ g n (Fin.init v) x).2 (v (Fin.last n)) := by
  let L := ContinuousLinearMap.snd ℝ F (E→L[ℝ]F)
  have he : fderiv ℝ u =ᶠ[𝓝 x] L∘g := by
    filter_upwards [P.open_U.mem_nhds hx] with y hy
    exact (P.snd_eq y hy).symm
  unfold pw plainJet weightedJet
  rw [iteratedFDeriv_succ_apply_right,(he.iteratedFDeriv (𝕜:=ℝ) n).eq_of_nhds,L.iteratedFDeriv_comp_left P.smooth_g.contDiffAt (by simp)]
  rfl

theorem fstBound (P:LocalizedJets ρ u g) {n:ℕ} {A:ℝ}
    (h:WeightedJetBound ρ g n A) (v:Fin n→E) (hv:∀ i,‖v i‖≤1) :
    HBound (pw ρ n (plainJet u n v)) A := by
  have hL := (h v hv).map (ContinuousLinearMap.fst ℝ F (E→L[ℝ]F))
  have he : pw ρ n (plainJet u n v) = fun x=>(ContinuousLinearMap.fst ℝ F (E→L[ℝ]F)) (weightedJet ρ g n v x) :=
    funext (P.fstJet n v)
  rw [he]
  exact hL.mono (mul_le_of_le_one_left (h v hv).1 (ContinuousLinearMap.norm_fst_le ..))

theorem sndTestBound {n:ℕ} {A:ℝ} (h:WeightedJetBound ρ g n A)
    (v:Fin (n+1)→E) (hv:∀ i,‖v i‖≤1) :
    HBound (fun x=>(weightedJet ρ g n (Fin.init v) x).2 (v (Fin.last n))) A := by
  have hh := h (Fin.init v) (fun i=>hv _)
  have hL := hh.map (ContinuousLinearMap.snd ℝ F (E→L[ℝ]F))
  exact (hL.mono (mul_le_of_le_one_left hh.1 (ContinuousLinearMap.norm_snd_le ..))).evalLinearFixed _ (hv _)

theorem maskedSndBound (P:LocalizedJets ρ u g) {n:ℕ} {A B:ℝ}
    (h:WeightedJetBound ρ g n A) {k:E→ℝ} (hk:HBound k B) (hk₀:∀ x∉P.U,k x=0)
    (v:Fin (n+1)→E) (hv:∀ i,‖v i‖≤1) :
    HBound (fun x=>k x • pw ρ n (plainJet u (n+1) v) x) (2*B*A) := by
  have he : (fun x=>k x • pw ρ n (plainJet u (n+1) v) x)=
      fun x=>k x • (weightedJet ρ g n (Fin.init v) x).2 (v (Fin.last n)) := by
    funext x
    by_cases hx:x∈P.U
    · rw [P.sndJet n v hx]
    · rw [hk₀ x hx,zero_smul,zero_smul]
  rw [he]
  exact hk.smul (sndTestBound h v hv)

/-- Conversely, for positive cutoff powers, bounds for the two actual
successive jets of u reassemble into a bound for the extended phase field. -/
theorem reassemble (P:LocalizedJets ρ u g) {n:ℕ} (hn:0<n) {A:ℝ} (hA:0≤A)
    (h₁:∀ v:Fin n→E,(∀ i,‖v i‖≤1)→HBound (pw ρ n (plainJet u n v)) A)
    (h₂:∀ v:Fin (n+1)→E,(∀ i,‖v i‖≤1)→HBound (pw ρ n (plainJet u (n+1) v)) A) :
    WeightedJetBound ρ g n A := by
  intro v hv
  have hfst : HBound (fun x=>(weightedJet ρ g n v x).1) A := by
    have he := funext (P.fstJet n v)
    rw [←he]
    exact h₁ v hv
  have hsnd : HBound (fun x=>(weightedJet ρ g n v x).2) A := by
    apply HBound.ofLinearFixed hA
    intro e he
    have hh := h₂ (Fin.snoc v e) (fun i=>Fin.lastCases (by simpa using he) (fun j=>by simpa using hv j) i)
    have heq : pw ρ n (plainJet u (n+1) (Fin.snoc v e))=
        fun x=>(weightedJet ρ g n v x).2 e := by
      funext x
      by_cases hx:x∈P.U
      · simpa only [Fin.init_snoc,Fin.snoc_last] using P.sndJet n (Fin.snoc v e) hx
      · simp [pw,weightedJet,P.cutoff_zero hx,zero_pow hn.ne']
    rwa [heq] at hh
  have h := hfst.prodMk hsnd
  rw [max_self] at h
  exact h

end LocalizedJets
end TruthMines.Core.Analysis.EllipticRegularity.Analyticity
