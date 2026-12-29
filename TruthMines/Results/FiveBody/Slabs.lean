module

public import TruthMines.Results.FiveBody.Frame

/-!
# Rectangular bounds for three-dimensional phase-volume estimates

The shifted tube bound applies without restriction on the center of the angular
momentum window. This allows other, possibly large, spins to be frozen.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open NormedSpace

lemma frame_volume (B : OrthonormalBasis (Fin 3) ℝ Space) (c d : Fin 3 → ℝ)
    (hd : ∀ i, 0 ≤ d i) (s : Set Space)
    (hs : ∀ p ∈ s, ∀ i, |⟪B i,p⟫ - c i| ≤ d i) :
    volume s ≤ ENNReal.ofReal (8 * d 0 * d 1 * d 2) := by
  let f : Space → Fin 3 → ℝ := WithLp.ofLp ∘ B.repr
  have hf : MeasurePreserving f := (PiLp.volume_preserving_ofLp _).comp B.measurePreserving_repr
  have hh : s ⊆ f ⁻¹' Icc (c-d) (c+d) := by
    intro p hp
    constructor <;> intro i
    · change c i - d i ≤ (B.repr p).ofLp i
      rw [B.repr_apply_apply]
      linarith [(abs_le.mp (hs p hp i)).1]
    · change (B.repr p).ofLp i ≤ c i + d i
      rw [B.repr_apply_apply]
      linarith [(abs_le.mp (hs p hp i)).2]
  refine (measure_mono hh).trans ((hf.measure_preimage_le _).trans ?_)
  rw [Real.volume_Icc_pi, Fin.prod_univ_three]
  simp only [Pi.add_apply, Pi.sub_apply, show ∀ a b : ℝ, a+b-(a-b) = 2*b by intros; ring]
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

lemma volume_two_slabs {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a,b⟫ = 0) {W U V : ℝ} (hW : 0 ≤ W) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (c d : ℝ) (s : Set Space)
    (hs : ∀ p ∈ s, |⟪a,p⟫-c| ≤ W ∧ |⟪b,p⟫-d| ≤ U ∧ ‖p‖ ≤ V) :
    volume s ≤ ENNReal.ofReal (8 * W * U * V) := by
  obtain ⟨B,h₀,h₁,_⟩ := ortho_frame ha hb hab
  refine frame_volume B ![c,d,0] ![W,U,V] ?_ s ?_
  · intro i
    fin_cases i <;> simp [hW,hU,hV]
  · intro p hp i
    obtain ⟨h0,h1,h2⟩ := hs p hp
    fin_cases i
    · simpa [h₀] using h0
    · simpa [h₁] using h1
    · simpa using (inner_bound (B.orthonormal.1 2) p).trans h2

lemma perpendicular_unit {a : Space} (ha : a ≠ 0) :
    ∃ b : Space, ‖b‖ = 1 ∧ ⟪a,b⟫ = 0 := by
  let _ : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp [Space]⟩
  let B := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 ha
  exact ⟨B 0, B.orthonormal.1 0, Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    (B 0).property⟩

lemma volume_bounded {V : ℝ} (hV : 0 ≤ V) (s : Set Space) (hs : ∀ p ∈ s, ‖p‖ ≤ V) :
    volume s ≤ ENNReal.ofReal (8 * V ^ 3) := by
  let B := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [show 8 * V ^ 3 = 8 * V * V * V by ring]
  refine frame_volume B 0 (fun _ => V) (fun _ => hV) s ?_
  intro p hp i
  simpa using (inner_bound (B.orthonormal.1 i) p).trans (hs p hp)

lemma spin_dot {a b : Space} (ha : ‖a‖ = 1) (hab : ⟪a,b⟫ = 0) (p : Space) :
    ⟪spin a b, spin a p⟫ = ⟪b,p⟫ := by
  have haa := (real_inner_self_eq_norm_sq a).trans (show ‖a‖^2 = 1 by rw [ha, one_pow])
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hab haa
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, spin, cross_dot_cross]
  rw [haa, dotProduct_comm a.ofLp b.ofLp, hab, one_mul, zero_mul, sub_zero]

/-- Projecting a spin ball on either transverse axis gives a slab. -/
lemma spin_projection {x b : Space} (hx : x ≠ 0) (hb : ‖b‖ = 1)
    (hab : ⟪normalize x,b⟫ = 0) (z p : Space) {H : ℝ} (hh : ‖spin x p - z‖ ≤ H) :
    |⟪b,p⟫ - ⟪spin (normalize x) b,z⟫ / ‖x‖| ≤ H / ‖x‖ := by
  have ha := norm_normalize_eq_one_iff.mpr hx
  have hc : ‖spin (normalize x) b‖ = 1 := by rw [norm_spin_of_orthogonal hab, ha, hb, one_mul]
  have hi := (inner_bound hc _).trans hh
  have he : spin x p = ‖x‖ • spin (normalize x) p := by
    rw [← spin_smul_left, norm_smul_normalize]
  rw [he, inner_sub_right, real_inner_smul_right, spin_dot ha hab] at hi
  rw [sub_div' (norm_ne_zero_iff.mpr hx), abs_div, abs_norm]
  exact div_le_div_of_nonneg_right (by rwa [mul_comm _ ‖x‖]) (norm_nonneg _)

/-- The volume bound for one displaced angular momentum window, uniform in the shift. -/
lemma volume_spin_tube {x : Space} (hx : x ≠ 0) (z : Space) {V H : ℝ}
    (hV : 0 ≤ V) (hH : 0 ≤ H) (s : Set Space)
    (hs : ∀ p ∈ s, ‖p‖ ≤ V ∧ ‖spin x p - z‖ ≤ H) :
    volume s ≤ ENNReal.ofReal (8 * (H/‖x‖) * (H/‖x‖) * V) := by
  have ha := norm_normalize_eq_one_iff.mpr hx
  obtain ⟨b,hb,hab⟩ := perpendicular_unit (normalize_eq_zero_iff x |>.not.mpr hx)
  let c := spin (normalize x) b
  have hc : ‖c‖ = 1 := by unfold c; rw [norm_spin_of_orthogonal hab, ha, hb, one_mul]
  refine volume_two_slabs hb hc (other_spin _ _) (by positivity) (by positivity) hV
    (⟪spin (normalize x) b,z⟫ / ‖x‖) (⟪spin (normalize x) c,z⟫ / ‖x‖) s ?_
  intro p hp
  exact ⟨spin_projection hx hb hab z p (hs p hp).2,
         spin_projection hx hc (self_spin _ _) z p (hs p hp).2, (hs p hp).1⟩

/-- A window in one projected component of spin and a separate bound on the
full spin give orthogonal restrictions on the momentum. -/
lemma volume_spin_strip {x e : Space} (hx : x ≠ 0) (he : spin e x ≠ 0)
    (d : ℝ) {V H B : ℝ} (hV : 0 ≤ V) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (s : Set Space)
    (hs : ∀ p ∈ s, ‖p‖ ≤ V ∧ |⟪e,spin x p⟫ - d| ≤ H ∧ ‖spin x p‖ ≤ B) :
    volume s ≤ ENNReal.ofReal (8 * (H/‖spin e x‖) * (B/‖x‖) * V) := by
  let a := normalize x
  let b := normalize (spin e x)
  have ha : ‖a‖ = 1 := norm_normalize_eq_one_iff.mpr hx
  have hb : ‖b‖ = 1 := norm_normalize_eq_one_iff.mpr he
  have hab : ⟪a,b⟫ = 0 := by
    simp [a, b, NormedSpace.normalize, real_inner_smul_left, real_inner_smul_right]
  let c := spin a b
  have hc : ‖c‖ = 1 := by unfold c; rw [norm_spin_of_orthogonal hab, ha, hb, one_mul]
  refine volume_two_slabs hb hc (other_spin _ _) (by positivity) (by positivity) hV
    (d/‖spin e x‖) 0 s ?_
  intro p hp
  obtain ⟨h0,h1,h2⟩ := hs p hp
  refine ⟨?_, ?_, h0⟩
  · rw [← spin_inner_rotate] at h1
    unfold b
    rw [NormedSpace.normalize, real_inner_smul_left, inv_mul_eq_div, ← sub_div, abs_div, abs_norm]
    exact div_le_div_of_nonneg_right h1 (norm_nonneg _)
  · simpa using spin_projection hx hc (self_spin _ _) 0 p (H := B) (by simpa using h2)

end TruthMines.FiveBody
