module

public import TruthMines.Results.MerikoskiVirtanenFourthCoefficient.ClearModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The complete classification on the negative side: each fixed m ≥ 4
fails already in dimension m+1. -/

@[expose] public section

open Matrix

namespace TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrders

private noncomputable def projection (g : ℂ) : ℂ →ₗ[ℝ] ℝ where
  toFun z := (g*z).re
  map_add' z w := by simp [mul_add]
  map_smul' r z := by simp; ring

private noncomputable def gainPhase (q : ℕ) : ℂ :=
  (eta : ℂ)*((49*(c₀ : ℂ))/(49*repeatedSum q)^q)

private theorem spectral_scaling {q : ℕ} (T : ℂ) (σ : Equiv.Perm (Ix q)) :
    (fun i => spectrumA q T i + spectrumB q T (σ i)) =
      fun i => 49*(rawA T i+rawB (repeatedSum q) T (σ i)) := by
  funext i
  cases i with
  | inl i => cases σ (.inl i) <;>
      simp [spectrumA,spectrumB,rawA,rawB,A₄,B₅,scaleCore,coreB,mul_add]
  | inr i =>
    cases σ (.inr i) with
    | inl j => simp [spectrumA,spectrumB,rawA,rawB,B₅,scaleCore,coreB,mul_add]
    | inr j => simp [spectrumA,spectrumB,rawA,rawB]; ring

private theorem all_vertices {q : ℕ} (hq : 0 < q) (σ : Equiv.Perm (Ix q)) :
    projection (gainPhase q) (nearLast (diagonal fun i =>
      spectrumA q (tilt q) i + spectrumB q (tilt q) (σ i))) ≤ (49 : ℝ)^4 * (-309144007) := by
  let c := repeatedSum q
  let T := tilt q
  let v := nearLast (diagonal fun i => rawA T i + rawB c T (σ i))
  have hc : c ≠ 0 := repeated_ne q hq
  have hn : Fintype.card (Ix q) = 4+q := by simp [Ix]
  have hscale (z : ℂ) : (49*(c₀ : ℂ))/(49*c)^q * (49^(4+q)*(49 : ℂ)⁻¹*z) =
      49^4*((c₀ : ℂ)/c^q*z) := by
    rw [mul_pow,pow_add]
    field_simp [hc]
  have hsem := normalized_vertex hq σ hc (rfl : c = _) T
  have hle := model_upper (matchCode σ) (match_valid σ) q hq (match_fits σ)
  rw [spectral_scaling,nearLast_diag_scaled (49 : ℂ) (by norm_num),hn]
  change ((eta : ℂ) * ((49*(c₀ : ℂ))/(49*c)^q) * (49^(4+q)*(49 : ℂ)⁻¹*v)).re ≤ _
  rw [mul_assoc,hscale,show (eta : ℂ)*(49^4*((c₀ : ℂ)/c^q*v)) =
      49^4*((eta : ℂ)*((c₀ : ℂ)/c^q*v)) by ring,hsem]
  have h49 : (49 : ℂ)^4 = ((((49 : ℝ)^4) : ℝ) : ℂ) := by norm_num
  have rm (a : ℝ) (w : ℂ) : ((a : ℂ)*w).re = a*w.re := by simp
  have hr (w : ℂ) : ((49 : ℂ)^4*w).re = (49 : ℝ)^4*w.re := by rw [h49,rm]
  rw [hr]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- For every positive number of spectator coordinates, the given normal
matrices violate the (order minus one) coefficient conjecture. -/
theorem nearLast_fails (q : ℕ) (hq : 0 < q) : ¬ NearLastConjecture (Ix q) := by
  intro h
  let T := tilt q
  have hmem := h (spectrumA q T) (spectrumB q T) ⟨padU q,padU_mem q⟩
  have hadd : Set.range (fun σ : Equiv.Perm (Ix q) =>
      nearLast (diagonal fun i => spectrumA q T i + spectrumB q T (σ i))) ⊆
      {z : ℂ | projection (gainPhase q) z ≤ (49 : ℝ)^4*(-309144007)} := by
    rintro _ ⟨σ,rfl⟩
    exact all_vertices hq σ
  have hh := convexHull_min hadd (convex_halfSpace_le (projection (gainPhase q)).isLinear _) hmem
  change ((eta : ℂ)*((49*(c₀ : ℂ))/(49*repeatedSum q)^q)*nearLast (physical q T)).re ≤ _ at hh
  rw [mul_assoc,normalized_physical q hq T] at hh
  exact (not_le_of_gt strict_core_gain) hh

end TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrders

namespace TruthMines.Results.MerikoskiVirtanenFourthCoefficient

/-- Merikoski--Virtanen (E_m) is false for every fixed m ≥ 4, in the
smallest matrix order for which it is not the determinant conjecture. -/
theorem allHigherFixedOrdersFail : AllHigherFixedOrdersFail :=
  fun k => AllOrders.nearLast_fails (k+1) (Nat.succ_pos k)

end TruthMines.Results.MerikoskiVirtanenFourthCoefficient
