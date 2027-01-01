module

public import TruthMines.Results.YangMills4DMassGap.NormalizedPlaquetteWeight
public import TruthMines.Core.MeasureTheory.GaugeTheory.OSReflectionPositivity
public import Mathlib.Analysis.Real.Sqrt

/-! Site-plane reflection comparison for the actual inhomogeneous,
character-normalized SU(2) plaquette partition. Boundary plaquettes
are fixed and their positive square roots are shared by the two halves. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient

namespace TruthMines.Results.YangMills4DMassGap

variable {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

omit [∀ i, NeZero (L i)] in
private theorem normalizedPlaquetteFactor_siteReflect (b : ℝ)
    (U : GaugeConfig 2 L) (p : Plaquette4D L) :
    normalizedPlaquetteFactor b (siteReflectConfig U) p =
      normalizedPlaquetteFactor b U (reflectPlaquette p) := by
  simp only [normalizedPlaquetteFactor, wilsonPlaquetteKernel, halfTrace,
    plaquetteHolonomy_siteReflectConfig_re_trace]

private theorem reflectPlaquette_eq_of_boundary {M : ℕ} (heven : L 0 = 2 * M)
    {p : Plaquette4D L} (hp : IsBoundaryPlaquette M p) : reflectPlaquette p = p := by
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  rcases hp with ⟨hμ, ht⟩
  have hx : siteReflect x = x := by
    ext i
    by_cases hi : i = 0
    · subst i
      simp only [siteReflect, Function.update_self]
      exact zmod_neg_eq_self_of_val_zero_or_half heven ht
    · simp [siteReflect, Function.update_of_ne hi]
  simp [reflectPlaquette, hμ, hx]

private theorem sitePlaquette_edge_supported {M : ℕ} (heven : L 0 = 2 * M)
    {p : Plaquette4D L}
    (hp : IsBoundaryPlaquette M p ∨ IsPosHalfPlaquette M p) (i : Fin 4) :
    IsClosedPosHalfLink M (plaquetteEdge p i) := by
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  have hν : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
  have hsν : ((shiftSite x ν) 0).val = (x 0).val := by
    simp [shiftSite, Function.update_of_ne (Ne.symm hν)]
  by_cases hμ : μ = 0
  · subst μ
    have hx : (x 0).val < M := by
      rcases hp with hb | hp
      · exact False.elim (hb.1 rfl)
      · exact hp
    have hs0 : ((shiftSite x 0) 0).val = (x 0).val + 1 := by
      have hcast : (shiftSite x 0) 0 = (((x 0).val + 1 : ℕ) : ZMod (L 0)) := by
        simp only [shiftSite, Function.update_self, Nat.cast_add, Nat.cast_one]
        rw [ZMod.natCast_zmod_val]
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]
    fin_cases i <;> simp [plaquetteEdge, IsClosedPosHalfLink, hν, hsν, hs0, hx]
    omega
  · have hx : (x 0).val ≤ M := by
      rcases hp with hb | hp
      · rcases hb.2 with h | h
        · change (x 0).val = 0 at h
          omega
        · change (x 0).val = M at h
          omega
      · simpa [IsPosHalfPlaquette, hμ] using (show 1 ≤ (x 0).val ∧ (x 0).val < M by
          simpa [IsPosHalfPlaquette, hμ] using hp) |>.2.le
    have hsμ : ((shiftSite x μ) 0).val = (x 0).val := by
      simp [shiftSite, Function.update_of_ne (Ne.symm hμ)]
    fin_cases i <;> simp [plaquetteEdge, IsClosedPosHalfLink, hμ, hν, hsν, hsμ, hx]

omit [∀ i, NeZero (L i)] in
private theorem sitePartition_trichotomy {M : ℕ} (heven : L 0 = 2 * M)
    (p : Plaquette4D L) :
    (IsBoundaryPlaquette M p ∨ IsPosHalfPlaquette M p ∨ IsNegHalfPlaquette M p) ∧
    (IsBoundaryPlaquette M p → ¬ IsPosHalfPlaquette M p ∧ ¬ IsNegHalfPlaquette M p) ∧
    (IsPosHalfPlaquette M p → ¬ IsNegHalfPlaquette M p) := by
  by_cases h : p.1.2.1 = 0
  · have hb : ¬ IsBoundaryPlaquette M p := fun hp => hp.1 h
    have hP : IsPosHalfPlaquette M p ↔ (p.1.1 0).val < M := by simp [IsPosHalfPlaquette, h]
    have hN : IsNegHalfPlaquette M p ↔ M ≤ (p.1.1 0).val := by simp [IsNegHalfPlaquette, h]
    exact ⟨Or.inr ((lt_or_ge _ _).imp hP.mpr hN.mpr),
      fun hp => (hb hp).elim, fun hp hn => (not_le_of_gt (hP.mp hp)) (hN.mp hn)⟩
  · have hP : IsPosHalfPlaquette M p ↔ 1 ≤ (p.1.1 0).val ∧ (p.1.1 0).val < M := by
      simp [IsPosHalfPlaquette, h]
    have hN : IsNegHalfPlaquette M p ↔ M < (p.1.1 0).val := by simp [IsNegHalfPlaquette, h]
    refine ⟨?_, ?_, ?_⟩
    · by_cases hB : (p.1.1 0).val = 0 ∨ (p.1.1 0).val = M
      · exact Or.inl ⟨h, hB⟩
      · by_cases hp : (p.1.1 0).val < M
        · exact Or.inr (Or.inl (hP.mpr ⟨by omega, hp⟩))
        · exact Or.inr (Or.inr (hN.mpr (by omega)))
    · intro hb
      rcases hb.2 with hb | hb
      · exact ⟨fun hp => by have := (hP.mp hp).1; omega,
          fun hn => by have := hN.mp hn; omega⟩
      · exact ⟨fun hp => by have := (hP.mp hp).2; omega,
          fun hn => by have := hN.mp hn; omega⟩
    · intro hp hn
      have hp' := (hP.mp hp).2
      have hn' := hN.mp hn
      omega

private theorem site_prod_split {M : ℕ} (heven : L 0 = 2 * M) (f : Plaquette4D L → ℝ) :
    (∏ p : Plaquette4D L, f p) =
      (∏ p ∈ Finset.univ.filter (IsBoundaryPlaquette M), f p) *
      (∏ p ∈ Finset.univ.filter (IsPosHalfPlaquette M), f p) *
      (∏ p ∈ Finset.univ.filter (IsNegHalfPlaquette M), f p) := by
  let B := Finset.univ.filter (IsBoundaryPlaquette M (L := L))
  let P := Finset.univ.filter (IsPosHalfPlaquette M (L := L))
  let N := Finset.univ.filter (IsNegHalfPlaquette M (L := L))
  have hu : (B ∪ P) ∪ N = Finset.univ := by
    ext p
    simpa [B, P, N, or_assoc] using (sitePartition_trichotomy heven p).1
  have hBP : Disjoint B P := Finset.disjoint_left.mpr fun p hp hq =>
    ((sitePartition_trichotomy heven p).2.1 (Finset.mem_filter.mp hp).2).1
      (Finset.mem_filter.mp hq).2
  have hBPN : Disjoint (B ∪ P) N := Finset.disjoint_left.mpr fun p hp hq => by
    rcases Finset.mem_union.mp hp with hb | hp
    · exact ((sitePartition_trichotomy heven p).2.1 (Finset.mem_filter.mp hb).2).2
        (Finset.mem_filter.mp hq).2
    · exact (sitePartition_trichotomy heven p).2.2 (Finset.mem_filter.mp hp).2
        (Finset.mem_filter.mp hq).2
  change _ = (∏ p ∈ B, f p) * (∏ p ∈ P, f p) * (∏ p ∈ N, f p)
  rw [← Finset.prod_union hBP, ← Finset.prod_union hBPN, hu]

/-- Positive-half factor including the square root of each fixed boundary factor. -/
def siteHalfPlaquetteFactor (M : ℕ) (s : Plaquette4D L → ℝ)
    (U : GaugeConfig 2 L) : ℝ :=
  (∏ p ∈ Finset.univ.filter (IsBoundaryPlaquette M),
      Real.sqrt (normalizedPlaquetteFactor (s p) U p)) *
    ∏ p ∈ Finset.univ.filter (IsPosHalfPlaquette M), normalizedPlaquetteFactor (s p) U p

theorem continuous_siteHalfPlaquetteFactor (M : ℕ) (s : Plaquette4D L → ℝ) :
    Continuous (siteHalfPlaquetteFactor M s) :=
  (continuous_finsetProd _ fun p _ => Real.continuous_sqrt.comp
    (continuous_normalizedPlaquetteFactor (s p) p)).mul
    (continuous_finsetProd _ fun p _ => continuous_normalizedPlaquetteFactor (s p) p)

private theorem siteHalfPlaquetteFactor_supported {M : ℕ} (heven : L 0 = 2*M)
    (s : Plaquette4D L → ℝ) (U V : GaugeConfig 2 L)
    (h : ∀ e, IsClosedPosHalfLink M e → U e = V e) :
    siteHalfPlaquetteFactor M s U = siteHalfPlaquetteFactor M s V := by
  unfold siteHalfPlaquetteFactor
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    rw [normalizedPlaquetteFactor, normalizedPlaquetteFactor,
      plaquetteHolonomy_eq_of_edge_agreement p (fun i => h _
        (sitePlaquette_edge_supported heven (Or.inl (Finset.mem_filter.mp hp).2) i))]
  · apply Finset.prod_congr rfl
    intro p hp
    rw [normalizedPlaquetteFactor, normalizedPlaquetteFactor,
      plaquetteHolonomy_eq_of_edge_agreement p (fun i => h _
        (sitePlaquette_edge_supported heven (Or.inr (Finset.mem_filter.mp hp).2) i))]

/-- Join a positive half field s and a reflected positive half field t,
with the fixed boundary values taken from s. -/
def sitePlaquettePatch (M : ℕ) (s t : Plaquette4D L → ℝ) (p : Plaquette4D L) : ℝ :=
  if IsNegHalfPlaquette M p then t (reflectPlaquette p) else s p

private theorem siteHalf_product_eq_patch {M : ℕ} (heven : L 0 = 2 * M)
    (s t : Plaquette4D L → ℝ) (hs : ∀ p, 0 ≤ s p)
    (hB : ∀ p, IsBoundaryPlaquette M p → s p = t p) (U : GaugeConfig 2 L) :
    normalizedPlaquetteProduct (sitePlaquettePatch M s t) U =
      siteHalfPlaquetteFactor M t (siteReflectConfig U) * siteHalfPlaquetteFactor M s U := by
  rw [normalizedPlaquetteProduct, site_prod_split heven]
  have hBP : (∏ p ∈ Finset.univ.filter (IsBoundaryPlaquette M),
        normalizedPlaquetteFactor (sitePlaquettePatch M s t p) U p) =
      (∏ p ∈ Finset.univ.filter (IsBoundaryPlaquette M),
        Real.sqrt (normalizedPlaquetteFactor (t p) (siteReflectConfig U) p)) *
      (∏ p ∈ Finset.univ.filter (IsBoundaryPlaquette M),
        Real.sqrt (normalizedPlaquetteFactor (s p) U p)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hb := (Finset.mem_filter.mp hp).2
    rw [sitePlaquettePatch, ite_eq_right ((sitePartition_trichotomy heven p).2.1 hb).2,
      normalizedPlaquetteFactor_siteReflect, reflectPlaquette_eq_of_boundary heven hb,
      ← hB p hb, Real.mul_self_sqrt (normalizedPlaquetteFactor_pos (hs p) U p).le]
  have hPP : (∏ p ∈ Finset.univ.filter (IsPosHalfPlaquette M),
      normalizedPlaquetteFactor (sitePlaquettePatch M s t p) U p) =
      ∏ p ∈ Finset.univ.filter (IsPosHalfPlaquette M), normalizedPlaquetteFactor (s p) U p := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [sitePlaquettePatch, ite_eq_right ((sitePartition_trichotomy heven p).2.2 (Finset.mem_filter.mp hp).2)]
  have hNP : (∏ p ∈ Finset.univ.filter (IsNegHalfPlaquette M),
        normalizedPlaquetteFactor (sitePlaquettePatch M s t p) U p) =
      ∏ p ∈ Finset.univ.filter (IsPosHalfPlaquette M),
        normalizedPlaquetteFactor (t p) (siteReflectConfig U) p := by
    refine Finset.prod_bij (fun p _ => reflectPlaquette p) ?_ ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isNegHalfPlaquette_iff_reflect_isPosHalfPlaquette heven p).mp (Finset.mem_filter.mp hp).2⟩
    · intro p _ q _ h
      simpa only [reflectPlaquette_involutive] using congrArg reflectPlaquette h
    · intro q hq
      refine ⟨reflectPlaquette q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        reflectPlaquette_involutive q⟩
      rw [isNegHalfPlaquette_iff_reflect_isPosHalfPlaquette heven, reflectPlaquette_involutive]
      exact (Finset.mem_filter.mp hq).2
    · intro p hp
      rw [sitePlaquettePatch, ite_eq_left (Finset.mem_filter.mp hp).2,
        normalizedPlaquetteFactor_siteReflect, reflectPlaquette_involutive]
  rw [hBP, hPP, hNP, siteHalfPlaquetteFactor, siteHalfPlaquetteFactor]
  ring

/-- The site-plane geometric-mean inequality at arbitrary nonnegative
couplings, for two half fields sharing the fixed boundary couplings. -/
theorem normalizedPlaquettePartition_sitePlaneComparison {M : ℕ} (heven : L 0 = 2*M)
    (s t : Plaquette4D L → ℝ) (hs : ∀ p, 0 ≤ s p) (ht : ∀ p, 0 ≤ t p)
    (hB : ∀ p, IsBoundaryPlaquette M p → s p = t p) :
    normalizedPlaquettePartition (sitePlaquettePatch M s t)^2 ≤
      normalizedPlaquettePartition (sitePlaquettePatch M s s) *
      normalizedPlaquettePartition (sitePlaquettePatch M t t) := by
  let F : Unit → GaugeConfig 2 L → ℂ := fun _ U => siteHalfPlaquetteFactor M t U
  let G : Unit → GaugeConfig 2 L → ℂ := fun _ U => siteHalfPlaquetteFactor M s U
  have hc := wilsonExpectationC_siteReflect_cauchy_schwarz heven 0 F G
    (fun _ => Complex.continuous_ofReal.comp (continuous_siteHalfPlaquetteFactor M t))
    (fun _ => Complex.continuous_ofReal.comp (continuous_siteHalfPlaquetteFactor M s))
    (fun _ U V h => congrArg Complex.ofReal (siteHalfPlaquetteFactor_supported heven t U V h))
    (fun _ U V h => congrArg Complex.ofReal (siteHalfPlaquetteFactor_supported heven s U V h))
  have hp (a b : Plaquette4D L → ℝ) (ha : ∀ p, 0 ≤ a p)
      (hab : ∀ p, IsBoundaryPlaquette M p → a p = b p) :
      wilsonExpectationC 2 L 0 (fun U =>
        star (siteHalfPlaquetteFactor M b (siteReflectConfig U) : ℂ) *
          (siteHalfPlaquetteFactor M a U : ℂ)) =
        (normalizedPlaquettePartition (sitePlaquettePatch M a b) : ℂ) := by
    have hpt : (fun U : GaugeConfig 2 L =>
        star (siteHalfPlaquetteFactor M b (siteReflectConfig U) : ℂ) *
          (siteHalfPlaquetteFactor M a U : ℂ)) =
        fun U => (normalizedPlaquetteProduct (sitePlaquettePatch M a b) U : ℂ) := by
      funext U
      rw [siteHalf_product_eq_patch heven a b ha hab, Complex.ofReal_mul]
      simp
    rw [hpt, ← integral_wilsonMeasure_complex, wilsonMeasure_zero,
      normalizedPlaquettePartition, integral_complex_ofReal]
  simp only [F, G, Fintype.sum_unique, hp s t hs hB,
    hp t t ht (fun _ _ => rfl), hp s s hs (fun _ _ => rfl),
    Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hc
  simpa only [mul_comm] using hc

/-- Applying the comparison to a literal field s replaces either half by
its mirror copy. No assumption of small plaquette couplings is used. -/
theorem normalizedPlaquettePartition_sitePlaneReflect {M : ℕ} (heven : L 0 = 2*M)
    (s : Plaquette4D L → ℝ) (hs : ∀ p, 0 ≤ s p) :
    normalizedPlaquettePartition s ^ 2 ≤
      normalizedPlaquettePartition (sitePlaquettePatch M s s) *
      normalizedPlaquettePartition (sitePlaquettePatch M (s ∘ reflectPlaquette) (s ∘ reflectPlaquette)) := by
  have h := normalizedPlaquettePartition_sitePlaneComparison heven s (s ∘ reflectPlaquette)
    hs (fun p => hs _) (fun p hp => by simp [reflectPlaquette_eq_of_boundary heven hp])
  have he : sitePlaquettePatch M s (s ∘ reflectPlaquette) = s := by
    funext p
    by_cases hp : IsNegHalfPlaquette M p <;> simp [sitePlaquettePatch, hp, reflectPlaquette_involutive]
  rwa [he] at h

end TruthMines.Results.YangMills4DMassGap
