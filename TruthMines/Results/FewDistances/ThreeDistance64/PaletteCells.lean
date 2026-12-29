module

public import TruthMines.Results.FewDistances.ThreeDistance64.SignedPacking

/-! # Applying the signed bound to metric cells -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open Set

variable {n : ℕ} {ι : Type*}
local notation "P" => (Fin (n + 1) → ℝ)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem signedCloud_zero_mem {H : Set P} {s : ℝ} {z : P} :
    z ∈ signedCloud 0 ((1 + s) / 2) ((1 - s) / 2) H ↔
      ∃ x ∈ H, ∃ y ∈ H, signedCenter s x y = z := by
  constructor
  · rintro ⟨_, ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    exact ⟨x, hx, y, hy, by simp only [signedCenter_eq_weighted_sub, smul_neg, zero_add, sub_eq_add_neg]⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨_, ⟨x, hx, -y, ⟨y, hy, rfl⟩, rfl⟩, by
      simp only [signedCenter_eq_weighted_sub, smul_neg, zero_add, sub_eq_add_neg]⟩

omit [FiniteDimensional ℝ E] in
private theorem map_signedCenter (e : P ≃L[ℝ] E) (s : ℝ) (x y : P) :
    e (signedCenter s x y) = signedCenter s (e x) (e y) := by
  simp [signedCenter, map_add, map_smul, map_sub]

/-- The cardinality bound after the metric-cell signed transform. -/
theorem packing_of_metric_cells (e : P ≃L[ℝ] E) (I : Finset ι) (H : ι → Finset P)
    {m eta L D : ℝ} (hm : 1 ≤ m) (heta : 0 ≤ eta) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hfine : ∀ i ∈ I, ∀ x ∈ H i, ∀ y ∈ H i, x ≠ y → 1 ≤ ‖e (x - y)‖)
    (hwhole : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ H i, ∀ u ∈ H j, ‖e (x - u)‖ ≤ L)
    (hin : ∀ i ∈ I, ∀ x ∈ H i, ∀ y ∈ H i, ‖e (x - y)‖ ≤ D)
    (hmin : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ H i, ∀ u ∈ H j, m ≤ ‖e (x - u)‖)
    (hosc : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∀ x ∈ H i, ∀ y ∈ H i, ∀ u ∈ H j, ∀ v ∈ H j,
        ‖e (y - v)‖ ≤ ‖e (x - u)‖ + eta) :
    let s := (1 + eta) / (m + eta)
    ((∑ i ∈ I, (H i).card : ℕ) : ℝ) ≤ (s * L + (1 - s) * D + 1) ^ (n + 1) := by
  classical
  let s := (1 + eta) / (m + eta)
  have hd : 0 < m + eta := by linarith
  have hs : 0 ≤ s := div_nonneg (by linarith) hd.le
  have hs' : s ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
  apply signed_packing_card_le (e := e) I H (fun _ => (1 + s) / 2)
    (fun _ => (1 - s) / 2) (fun _ => 0)
  · exact add_nonneg (mul_nonneg hs hL) (mul_nonneg (sub_nonneg.mpr hs') hD)
  · intro i _
    linarith
  · intro i _
    linarith
  · intro i _
    ring
  · exact hfine
  · intro i hi j hj hij z hz w hw
    obtain ⟨x,hx,y,hy,rfl⟩ := signedCloud_zero_mem.mp hz
    obtain ⟨u,hu,v,hv,rfl⟩ := signedCloud_zero_mem.mp hw
    rw [map_sub, map_signedCenter, map_signedCenter]
    apply signedCenter_pair_separation hm heta
    · simpa only [map_sub] using hmin i hi j hj hij x hx u hu
    · simpa only [map_sub] using hosc i hi j hj hij x hx y hy u hu u hu
    · simpa only [map_sub] using hosc i hi j hj hij x hx x hx u hu v hv
  · intro i hi j hj z hz w hw
    obtain ⟨x,hx,y,hy,rfl⟩ := signedCloud_zero_mem.mp hz
    obtain ⟨u,hu,v,hv,rfl⟩ := signedCloud_zero_mem.mp hw
    rw [map_sub, map_signedCenter, map_signedCenter]
    apply signedCenter_pair_diameter hs hs'
    · simpa only [map_sub] using hwhole i hi j hj x hx u hu
    · simpa only [map_sub] using hin i hi x hx y hy
    · simpa only [map_sub] using hin j hj u hu v hv

/-- Ordinary unit packing is the singleton-cell instance of the signed estimate. -/
theorem ordinary_packing_card (e : P ≃L[ℝ] E) (S : Finset P) {L : ℝ} (hL : 0 ≤ L)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ ‖e (x - y)‖)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖e (x - y)‖ ≤ L) :
    (S.card : ℝ) ≤ (L + 1) ^ (n + 1) := by
  classical
  have h := packing_of_metric_cells e S (fun x => {x}) (m := 1) (eta := 0) (L := L) (D := 0)
    (by norm_num) (by norm_num) hL (by norm_num)
    (by
      intro i _ x hx y hy hne
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hne
      exact (hne rfl).elim)
    (by
      intro i hi j hj x hx u hu
      simpa only [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hu] using hdiam i hi j hj)
    (by
      intro i _ x hx y hy
      simp [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy])
    (by
      intro i hi j hj hij x hx u hu
      simpa only [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hu] using hsep i hi j hj hij)
    (by
      intro i _ j _ _ x hx y hy u hu v hv
      simp [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy,
        Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv])
  simpa using h

end TruthMines.FewDistances.ThreeDistance64
