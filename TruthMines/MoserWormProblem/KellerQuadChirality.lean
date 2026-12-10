import TruthMines.MoserWormProblem.Defs
import Mathlib.Data.Rat.Cast.Defs

/-!
# Chirality Separation for Keller's Quadrilateral

Proves that Ethan Keller's asymmetric quadrilateral `kellerQuad`
(`arXiv:2609.21968`, area `~0.24633224`) is NOT a direct rigid-motion (`SE(2)`) worm cover,
refuting the reflection-transfer claim (`kellerQuad ∉ DirectCovers`), while it DOES cover our
explicit rational 3-segment chiral worm `chiralWorm` under `E(2)` (`det = -1`).
-/

noncomputable section

namespace MoserWormProblem

private theorem pt_zero : pt 0 0 = 0 := by
  ext i; fin_cases i <;> simp [pt]

/-- Rational Weierstrass unit vector `n(t) = ((1 - t^2)/(1 + t^2), 2t/(1 + t^2))`. -/
def unitVec (t : ℝ) : Plane :=
  pt ((1 - t ^ 2) / (1 + t ^ 2)) (2 * t / (1 + t ^ 2))

theorem unitVec_norm_sq (t : ℝ) : ‖unitVec t‖ ^ 2 = 1 := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [unitVec, pt_apply_zero, pt_apply_one, Real.norm_eq_abs, sq_abs]
  field_simp [hden]
  ring

theorem unitVec_norm (t : ℝ) : ‖unitVec t‖ = 1 := by
  have h := unitVec_norm_sq t
  nlinarith [norm_nonneg (unitVec t)]

/-- Side normal parameters of Keller's quadrilateral (`arXiv:2609.21968`). -/
def kellerSigmas : Fin 4 → ℚ
  | 0 => -631 / 58
  | 1 => -1
  | 2 => 7 / 16
  | 3 => 37 / 56

/-- Outward unit normals of Keller's quadrilateral. -/
def kellerNormals (i : Fin 4) : Plane := unitVec (kellerSigmas i : ℝ)

/-- Half-plane offsets of Keller's quadrilateral. -/
def kellerOffsets : Fin 4 → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 130783 / 250000
  | 3 => 446199 / 1000000

/-- Keller's asymmetric quadrilateral (`arXiv:2609.21968`). -/
def kellerQuad : Set Plane := halfplanePolygon kellerNormals kellerOffsets

theorem kellerQuad_convex : Convex ℝ kellerQuad :=
  halfplanePolygon_convex kellerNormals kellerOffsets

theorem kellerQuad_measurable : MeasurableSet kellerQuad :=
  halfplanePolygon_measurable kellerNormals kellerOffsets

/-- Vertices of the explicit rational 3-segment chiral worm (total length `993/1000 < 1`). -/
def chiralVerts : Fin 4 → Plane
  | 0 => 0
  | 1 => ((42 : ℝ) / 125) • unitVec ((153 : ℝ) / 10)
  | 2 => ((42 : ℝ) / 125) • unitVec ((153 : ℝ) / 10) + ((229 : ℝ) / 500) • unitVec 1
  | 3 => ((42 : ℝ) / 125) • unitVec ((153 : ℝ) / 10) + ((229 : ℝ) / 500) • unitVec 1 +
      ((199 : ℝ) / 1000) • unitVec ((3 : ℝ) / 22)

/-- Piecewise-linear parametrization of `chiralWorm` on `[0, 1]`. -/
def chiralWormMap (t : Set.Icc (0 : ℝ) 1) : Plane :=
  let s : ℝ := t.1
  if s ≤ 42 / 125 then
    chiralVerts 0 + s • unitVec (153 / 10)
  else if s ≤ 42 / 125 + 229 / 500 then
    chiralVerts 1 + (s - 42 / 125) • unitVec 1
  else if s ≤ 993 / 1000 then
    chiralVerts 2 + (s - (42 / 125 + 229 / 500)) • unitVec (3 / 22)
  else
    chiralVerts 3

/-- The 3-segment chiral unit worm. -/
def chiralWorm : Set Plane := Set.range chiralWormMap

theorem chiralVerts_mem_chiralWorm (k : Fin 4) : chiralVerts k ∈ chiralWorm := by
  fin_cases k
  · refine ⟨⟨0, by norm_num, by norm_num⟩, ?_⟩
    simp only [chiralWormMap]
    split_ifs <;> try linarith
    simp [chiralVerts]
  · refine ⟨⟨42 / 125, by norm_num, by norm_num⟩, ?_⟩
    simp only [chiralWormMap]
    split_ifs <;> try linarith
    simp [chiralVerts]
  · refine ⟨⟨42 / 125 + 229 / 500, by norm_num, by norm_num⟩, ?_⟩
    simp only [chiralWormMap]
    split_ifs <;> try linarith
    simp [chiralVerts]
  · refine ⟨⟨993 / 1000, by norm_num, by norm_num⟩, ?_⟩
    simp only [chiralWormMap]
    split_ifs <;> try linarith
    simp [chiralVerts]; congr 1; norm_num

private theorem chiralWormMap_aux (s₁ s₂ : ℝ) (hs1 : 0 ≤ s₁) (hs12 : s₁ ≤ s₂) (hs2 : s₂ ≤ 1) :
    ‖chiralWormMap ⟨s₂, hs1.trans hs12, hs2⟩ - chiralWormMap ⟨s₁, hs1, hs12.trans hs2⟩‖ ≤ s₂ - s₁ := by
  let t1 : ℝ := 42 / 125
  let t2 : ℝ := 42 / 125 + 229 / 500
  let t3 : ℝ := 993 / 1000
  have hu1 : ‖unitVec (153 / 10)‖ = 1 := unitVec_norm _
  have hu2 : ‖unitVec 1‖ = 1 := unitVec_norm _
  have hu3 : ‖unitVec (3 / 22)‖ = 1 := unitVec_norm _
  let F : ℝ → Plane := fun x =>
    if x ≤ t1 then chiralVerts 0 + x • unitVec (153 / 10)
    else if x ≤ t2 then chiralVerts 1 + (x - t1) • unitVec 1
    else if x ≤ t3 then chiralVerts 2 + (x - t2) • unitVec (3 / 22)
    else chiralVerts 3
  change ‖F s₂ - F s₁‖ ≤ s₂ - s₁
  have ht12 : t1 < t2 := by norm_num [t1, t2]
  have ht23 : t2 < t3 := by norm_num [t2, t3]
  have ht13 : t1 < t3 := ht12.trans ht23
  have h01 : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t1 → ‖F b - F a‖ ≤ b - a := by
    intro a b _ hab hb
    have ha : a ≤ t1 := hab.trans hb
    simp only [F, ha, hb, ↓reduceIte]
    have hsub : chiralVerts 0 + b • unitVec (153 / 10) - (chiralVerts 0 + a • unitVec (153 / 10)) =
        (b - a) • unitVec (153 / 10) := by rw [add_sub_add_left_eq_sub, ← sub_smul]
    rw [hsub, norm_smul, hu1, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr hab)]
  have h12 : ∀ a b, t1 ≤ a → a ≤ b → b ≤ t2 → ‖F b - F a‖ ≤ b - a := by
    intro a b ha hab hb
    have hFa : F a = chiralVerts 1 + (a - t1) • unitVec 1 := by
      rcases eq_or_lt_of_le ha with rfl | hlt
      · simp [F, chiralVerts, t1]
      · simp [F, not_le.mpr hlt, hab.trans hb]
    have hFb : F b = chiralVerts 1 + (b - t1) • unitVec 1 := by
      rcases eq_or_lt_of_le (ha.trans hab) with hEq | hlt
      · rw [← hEq]; simp [F, chiralVerts, t1]
      · simp [F, not_le.mpr hlt, hb]
    rw [hFa, hFb]
    have hsub : chiralVerts 1 + (b - t1) • unitVec 1 - (chiralVerts 1 + (a - t1) • unitVec 1) =
        (b - a) • unitVec 1 := by rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring
    rw [hsub, norm_smul, hu2, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr hab)]
  have h23 : ∀ a b, t2 ≤ a → a ≤ b → b ≤ t3 → ‖F b - F a‖ ≤ b - a := by
    intro a b ha hab hb
    have hFa : F a = chiralVerts 2 + (a - t2) • unitVec (3 / 22) := by
      rcases eq_or_lt_of_le ha with rfl | hlt
      · simp [F, not_le.mpr ht12, chiralVerts, t1, t2]
      · simp [F, not_le.mpr (ht12.trans hlt), not_le.mpr hlt, hab.trans hb]
    have hFb : F b = chiralVerts 2 + (b - t2) • unitVec (3 / 22) := by
      rcases eq_or_lt_of_le (ha.trans hab) with hEq | hlt
      · rw [← hEq]; simp [F, not_le.mpr ht12, chiralVerts, t1, t2]
      · simp [F, not_le.mpr (ht12.trans hlt), not_le.mpr hlt, hb]
    rw [hFa, hFb]
    have hsub : chiralVerts 2 + (b - t2) • unitVec (3 / 22) - (chiralVerts 2 + (a - t2) • unitVec (3 / 22)) =
        (b - a) • unitVec (3 / 22) := by rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring
    rw [hsub, norm_smul, hu3, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr hab)]
  have h34 : ∀ a b, t3 ≤ a → a ≤ b → b ≤ 1 → ‖F b - F a‖ ≤ b - a := by
    intro a b ha hab _
    have hFa : F a = chiralVerts 3 := by
      rcases eq_or_lt_of_le ha with rfl | hlt
      · simp [F, not_le.mpr ht13, not_le.mpr ht23, chiralVerts, t2, t3]; ring_nf
      · simp [F, not_le.mpr (ht13.trans hlt), not_le.mpr (ht23.trans hlt), not_le.mpr hlt]
    have hFb : F b = chiralVerts 3 := by
      rcases eq_or_lt_of_le (ha.trans hab) with hEq | hlt
      · rw [← hEq]; simp [F, not_le.mpr ht13, not_le.mpr ht23, chiralVerts, t2, t3]; ring_nf
      · simp [F, not_le.mpr (ht13.trans hlt), not_le.mpr (ht23.trans hlt), not_le.mpr hlt]
    rw [hFa, hFb, sub_self, norm_zero]
    linarith
  have hchain2 : ∀ x y z : ℝ, ∀ c, ‖F z - F y‖ ≤ z - y → ‖F y - F x‖ ≤ y - x →
      c = z - x → ‖F z - F x‖ ≤ c := by
    intro x y z c hzy hyx hc
    subst hc
    calc ‖F z - F x‖ = ‖(F z - F y) + (F y - F x)‖ := by congr 1; abel
      _ ≤ ‖F z - F y‖ + ‖F y - F x‖ := norm_add_le _ _
      _ ≤ (z - y) + (y - x) := add_le_add hzy hyx
      _ = z - x := by ring
  by_cases ha1 : s₁ ≤ t1
  · by_cases hb1 : s₂ ≤ t1
    · exact h01 s₁ s₂ hs1 hs12 hb1
    · have h1 := h01 s₁ t1 hs1 ha1 le_rfl
      have hb1' : t1 ≤ s₂ := le_of_not_ge hb1
      by_cases hb2 : s₂ ≤ t2
      · exact hchain2 s₁ t1 s₂ (s₂ - s₁) (h12 t1 s₂ le_rfl hb1' hb2) h1 rfl
      · have h2 := h12 t1 t2 le_rfl ht12.le le_rfl
        have hb2' : t2 ≤ s₂ := le_of_not_ge hb2
        have h12' := hchain2 s₁ t1 t2 (t2 - s₁) h2 h1 rfl
        by_cases hb3 : s₂ ≤ t3
        · exact hchain2 s₁ t2 s₂ (s₂ - s₁) (h23 t2 s₂ le_rfl hb2' hb3) h12' rfl
        · have h3 := h23 t2 t3 le_rfl ht23.le le_rfl
          have h13' := hchain2 s₁ t2 t3 (t3 - s₁) h3 h12' rfl
          exact hchain2 s₁ t3 s₂ (s₂ - s₁) (h34 t3 s₂ le_rfl (le_of_not_ge hb3) hs2) h13' rfl
  · have ha1' : t1 ≤ s₁ := le_of_not_ge ha1
    by_cases ha2 : s₁ ≤ t2
    · by_cases hb2 : s₂ ≤ t2
      · exact h12 s₁ s₂ ha1' hs12 hb2
      · have h2 := h12 s₁ t2 ha1' ha2 le_rfl
        have hb2' : t2 ≤ s₂ := le_of_not_ge hb2
        by_cases hb3 : s₂ ≤ t3
        · exact hchain2 s₁ t2 s₂ (s₂ - s₁) (h23 t2 s₂ le_rfl hb2' hb3) h2 rfl
        · have h3 := h23 t2 t3 le_rfl ht23.le le_rfl
          have h23' := hchain2 s₁ t2 t3 (t3 - s₁) h3 h2 rfl
          exact hchain2 s₁ t3 s₂ (s₂ - s₁) (h34 t3 s₂ le_rfl (le_of_not_ge hb3) hs2) h23' rfl
    · have ha2' : t2 ≤ s₁ := le_of_not_ge ha2
      by_cases ha3 : s₁ ≤ t3
      · by_cases hb3 : s₂ ≤ t3
        · exact h23 s₁ s₂ ha2' hs12 hb3
        · have h3 := h23 s₁ t3 ha2' ha3 le_rfl
          exact hchain2 s₁ t3 s₂ (s₂ - s₁) (h34 t3 s₂ le_rfl (le_of_not_ge hb3) hs2) h3 rfl
      · exact h34 s₁ s₂ (le_of_not_ge ha3) hs12 hs2

theorem chiralWorm_mem_worms : chiralWorm ∈ Worms := by
  refine ⟨chiralWormMap, ?_, rfl⟩
  rw [lipschitzWith_iff_dist_le_mul]
  rintro ⟨a, ⟨ha1, ha2⟩⟩ ⟨b, ⟨hb1, hb2⟩⟩
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, Subtype.dist_eq, Real.norm_eq_abs]
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab), norm_sub_rev]
    have h := chiralWormMap_aux a b ha1 hab hb2
    rwa [show (⟨b, ha1.trans hab, hb2⟩ : Set.Icc (0 : ℝ) 1) = ⟨b, hb1, hb2⟩ from rfl,
         show (⟨a, ha1, hab.trans hb2⟩ : Set.Icc (0 : ℝ) 1) = ⟨a, ha1, ha2⟩ from rfl] at h
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    have h := chiralWormMap_aux b a hb1 hba ha2
    rwa [show (⟨a, hb1.trans hba, ha2⟩ : Set.Icc (0 : ℝ) 1) = ⟨a, ha1, ha2⟩ from rfl,
         show (⟨b, hb1, hba.trans ha2⟩ : Set.Icc (0 : ℝ) 1) = ⟨b, hb1, hb2⟩ from rfl] at h

/-- Exact rational rotation by `(c, s)` with `c^2 + s^2 = 1`. -/
def rotIso (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : Plane ≃ₗᵢ[ℝ] Plane :=
  { toLinearEquiv :=
      { toFun := fun p => pt (c * p 0 - s * p 1) (s * p 0 + c * p 1)
        invFun := fun p => pt (c * p 0 + s * p 1) (-s * p 0 + c * p 1)
        left_inv := fun p => by
          ext i; fin_cases i <;> simp [pt]
          · linear_combination (p 0) * hcs
          · linear_combination (p 1) * hcs
        right_inv := fun p => by
          ext i; fin_cases i <;> simp [pt]
          · linear_combination (p 0) * hcs
          · linear_combination (p 1) * hcs
        map_add' := fun p q => by ext i; fin_cases i <;> simp [pt] <;> ring
        map_smul' := fun a p => by ext i; fin_cases i <;> simp [pt] <;> ring }
    norm_map' := fun p => by
      simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, pt_apply_zero, pt_apply_one,
        Real.norm_eq_abs, sq_abs]
      calc (c * p 0 - s * p 1) ^ 2 + (s * p 0 + c * p 1) ^ 2
          = (c ^ 2 + s ^ 2) * (p 0 ^ 2 + p 1 ^ 2) := by ring
        _ = p 0 ^ 2 + p 1 ^ 2 := by rw [hcs, one_mul] }

/-- Every `x ∈ chiralWorm` is a convex combination of `chiralVerts 0..3`. -/
theorem chiralWorm_subset_convexHull :
    chiralWorm ⊆ convexHull ℝ (Set.range chiralVerts) := by
  rintro _ ⟨⟨s, hs0, hs1⟩, rfl⟩
  simp only [chiralWormMap]
  have hmem : ∀ k : Fin 4, chiralVerts k ∈ convexHull ℝ (Set.range chiralVerts) :=
    fun k => subset_convexHull ℝ _ ⟨k, rfl⟩
  have hseg : ∀ a b : ℝ, ∀ k₁ k₂ : Fin 4, 0 ≤ a → a ≤ b → 0 < b →
      chiralVerts k₁ + a • ((1 / b) • (chiralVerts k₂ - chiralVerts k₁)) ∈
        convexHull ℝ (Set.range chiralVerts) := by
    intro a b k₁ k₂ ha hab hb
    have hrew : chiralVerts k₁ + a • ((1 / b) • (chiralVerts k₂ - chiralVerts k₁)) =
        (1 - a / b) • chiralVerts k₁ + (a / b) • chiralVerts k₂ := by
      rw [smul_smul, smul_sub]; module
    rw [hrew]
    refine (convex_convexHull ℝ (Set.range chiralVerts)) (hmem k₁) (hmem k₂) ?_ ?_ ?_
    · rw [sub_nonneg]; exact div_le_one_of_le₀ hab hb.le
    · exact div_nonneg ha hb.le
    · ring
  split_ifs with h1 h2 h3
  · have h1' : chiralVerts 0 + s • unitVec (153 / 10) =
        chiralVerts 0 + s • ((1 / (42 / 125 : ℝ)) • (chiralVerts 1 - chiralVerts 0)) := by
      simp [chiralVerts, smul_smul]
    rw [h1']
    exact hseg s (42 / 125) 0 1 hs0 h1 (by norm_num)
  · have hs_ge : 42 / 125 ≤ s := le_of_not_ge h1
    have h2' : chiralVerts 1 + (s - 42 / 125) • unitVec 1 =
        chiralVerts 1 + (s - 42 / 125) • ((1 / (229 / 500 : ℝ)) • (chiralVerts 2 - chiralVerts 1)) := by
      simp [chiralVerts, smul_smul]
    rw [h2']
    exact hseg (s - 42 / 125) (229 / 500) 1 2 (by linarith) (by linarith) (by norm_num)
  · have hs_ge : 42 / 125 + 229 / 500 ≤ s := le_of_not_ge h2
    have h3' : chiralVerts 2 + (s - (42 / 125 + 229 / 500)) • unitVec (3 / 22) =
        chiralVerts 2 + (s - (42 / 125 + 229 / 500)) •
          ((1 / (199 / 1000 : ℝ)) • (chiralVerts 3 - chiralVerts 2)) := by
      simp [chiralVerts, smul_smul]
    rw [h3']
    exact hseg (s - (42 / 125 + 229 / 500)) (199 / 1000) 2 3 (by linarith) (by linarith) (by norm_num)
  · exact hmem 3

/-- Under `E(2)` (allowing reflection `reflectX`), `kellerQuad` covers `chiralWorm`. -/
theorem chiralWorm_covered_under_E2 :
    ∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane),
      chiralWorm ⊆ (fun x => e x + v) '' kellerQuad := by
  have hcs : ((9 : ℝ) / 41) ^ 2 + ((40 : ℝ) / 41) ^ 2 = 1 := by norm_num
  let R := rotIso (9 / 41) (40 / 41) hcs
  let w : Plane := pt (187427244981 / 15855524566375) (209715249 / 481934500)
  let S : Plane ≃ₗᵢ[ℝ] Plane := reflectX.trans R
  refine ⟨S.symm, -S.symm w, ?_⟩
  have hverts : ∀ k : Fin 4, S (chiralVerts k) + w ∈ kellerQuad := by
    intro k i
    fin_cases k <;> fin_cases i <;>
      · simp only [S, R, w, reflectX, rotIso, chiralVerts, kellerNormals, kellerSigmas,
          kellerOffsets, unitVec, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_mk,
          LinearEquiv.coe_mk, PiLp.inner_apply, Fin.sum_univ_two, pt_apply_zero, pt_apply_one,
          PiLp.add_apply]
        norm_num
  intro y hy
  have hy' : y ∈ convexHull ℝ (Set.range chiralVerts) := chiralWorm_subset_convexHull hy
  have himg : S y + w ∈ kellerQuad := by
    have hconv : Convex ℝ {x : Plane | S x + w ∈ kellerQuad} := by
      intro x₁ hx₁ x₂ hx₂ a b ha hb hab
      change S (a • x₁ + b • x₂) + w ∈ kellerQuad
      have hlin : S (a • x₁ + b • x₂) + w = a • (S x₁ + w) + b • (S x₂ + w) := by
        rw [map_add, map_smul, map_smul]
        ext i; fin_cases i <;> simp
        · linear_combination -(w 0) * hab
        · linear_combination -(w 1) * hab
      rw [hlin]
      exact kellerQuad_convex hx₁ hx₂ ha hb hab
    have hsub : Set.range chiralVerts ⊆ {x : Plane | S x + w ∈ kellerQuad} := by
      rintro _ ⟨k, rfl⟩
      exact hverts k
    exact convexHull_min hsub hconv hy'
  refine ⟨S y + w, himg, ?_⟩
  simp [add_assoc]

/-- Every orientation-preserving linear isometry of `Plane` is a rotation `rotIso c s`. -/
theorem det_one_eq_rotIso (e : Plane ≃ₗᵢ[ℝ] Plane) (hdet : e.toLinearEquiv.det = 1) :
    ∃ c s : ℝ, ∃ hcs : c ^ 2 + s ^ 2 = 1, e = rotIso c s hcs := by
  let e0 := e (pt 1 0)
  let e1 := e (pt 0 1)
  let c := e0 0
  let s := e0 1
  have hn0 : ‖e0‖ ^ 2 = 1 := by
    rw [e.norm_map]; simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, pt]
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    simpa [c, s, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hn0
  have hn1 : e1 0 ^ 2 + e1 1 ^ 2 = 1 := by
    have h := e.norm_map (pt 0 1)
    have h2 : ‖e1‖ ^ 2 = 1 := by
      rw [h]; simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, pt]
    simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h2
  have hperp : c * e1 0 + s * e1 1 = 0 := by
    have h := e.inner_map_map (pt 1 0) (pt 0 1)
    rw [PiLp.inner_apply, PiLp.inner_apply] at h
    simpa [e0, e1, c, s, Fin.sum_univ_two, pt, mul_comm] using h
  have hdet_eq : c * e1 1 - s * e1 0 = 1 := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have hb0 : b 0 = pt 1 0 := by ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply, pt]
    have hb1 : b 1 = pt 0 1 := by ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply, pt]
    have hd : (e.toLinearEquiv.det : ℝ) = 1 := by rw [hdet]; simp
    rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix b, Matrix.det_fin_two] at hd
    have hd' : (e (pt 1 0)).ofLp 0 * (e (pt 0 1)).ofLp 1 - (e (pt 0 1)).ofLp 0 * (e (pt 1 0)).ofLp 1 = 1 := by
      simpa [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr, hb0, hb1] using hd
    dsimp only [e0, e1, c, s]; linarith [hd']
  have he10 : e1 0 = -s := by
    calc e1 0 = (c ^ 2 + s ^ 2) * e1 0 := by rw [hcs, one_mul]
      _ = c * (c * e1 0 + s * e1 1) - s * (c * e1 1 - s * e1 0) := by ring
      _ = -s := by rw [hperp, hdet_eq]; ring
  have he11 : e1 1 = c := by
    calc e1 1 = (c ^ 2 + s ^ 2) * e1 1 := by rw [hcs, one_mul]
      _ = s * (c * e1 0 + s * e1 1) + c * (c * e1 1 - s * e1 0) := by ring
      _ = c := by rw [hperp, hdet_eq]; ring
  refine ⟨c, s, hcs, ?_⟩
  ext p i
  have hp : p = p 0 • pt 1 0 + p 1 • pt 0 1 := by
    ext j; fin_cases j <;> simp [pt]
  have h0 : (e p) 0 = (rotIso c s hcs p) 0 := by
    conv_lhs => rw [hp, map_add, map_smul, map_smul]
    simp only [rotIso, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change p 0 * e0 0 + p 1 * e1 0 = c * p 0 - s * p 1
    rw [he10]; ring
  have h1 : (e p) 1 = (rotIso c s hcs p) 1 := by
    conv_lhs => rw [hp, map_add, map_smul, map_smul]
    simp only [rotIso, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change p 0 * e0 1 + p 1 * e1 1 = s * p 0 + c * p 1
    rw [he11]; ring
  fin_cases i
  · exact h0
  · exact h1

private def qmap (q : Fin 4) (u : Plane) : Plane :=
  match q with
  | 0 => u
  | 1 => pt (-u 1) (u 0)
  | 2 => pt (-u 0) (-u 1)
  | 3 => pt (u 1) (-u 0)

private theorem qmap_norm (q : Fin 4) (u : Plane) : ‖qmap q u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  fin_cases q <;>
    simp [qmap, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, pt, add_comm]

private theorem qmap_add (q : Fin 4) (u v : Plane) : qmap q (u + v) = qmap q u + qmap q v := by
  fin_cases q <;> ext i <;> fin_cases i <;> simp [qmap, pt] <;> ring

private theorem qmap_smul (q : Fin 4) (a : ℝ) (u : Plane) : qmap q (a • u) = a • qmap q u := by
  fin_cases q <;> ext i <;> fin_cases i <;> simp [qmap, pt]

private theorem unit_circle_quadrant (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ (q : Fin 4) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ pt c s = qmap q (unitVec t) := by
  have aux : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ 2 + y ^ 2 = 1 →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ unitVec t = pt x y := by
    intro x y hx hy hxy
    refine ⟨y / (1 + x), div_nonneg hy (by linarith), ?_, ?_⟩
    · rw [div_le_one (by linarith)]
      nlinarith
    · have h1x : 1 + x ≠ 0 := by linarith
      have hden : 1 + (y / (1 + x)) ^ 2 ≠ 0 := by positivity
      ext i; fin_cases i <;> simp [unitVec, pt]
      · field_simp [h1x, hden]
        calc (1 + x) ^ 2 - y ^ 2 = (1 + x) ^ 2 - (1 - x ^ 2) := by linarith
          _ = x * ((1 + x) ^ 2 + (1 - x ^ 2)) := by ring
          _ = x * ((1 + x) ^ 2 + y ^ 2) := by linear_combination -x * hxy
      · field_simp [h1x, hden]
        calc 2 * y * (1 + x) = y * ((1 + x) ^ 2 + (1 - x ^ 2)) := by ring
          _ = y * ((1 + x) ^ 2 + y ^ 2) := by linear_combination -y * hxy
  by_cases hc : 0 ≤ c
  · by_cases hs : 0 ≤ s
    · obtain ⟨t, ht0, ht1, ht⟩ := aux c s hc hs hcs
      exact ⟨0, t, ht0, ht1, by simp [qmap, ht]⟩
    · have hs' : 0 ≤ -s := by linarith
      obtain ⟨t, ht0, ht1, ht⟩ := aux (-s) c hs' hc (by linarith)
      exact ⟨3, t, ht0, ht1, by simp [qmap, ht]⟩
  · have hc' : 0 ≤ -c := by linarith
    by_cases hs : 0 ≤ s
    · obtain ⟨t, ht0, ht1, ht⟩ := aux s (-c) hs hc' (by linarith)
      exact ⟨1, t, ht0, ht1, by simp [qmap, ht]⟩
    · have hs' : 0 ≤ -s := by linarith
      obtain ⟨t, ht0, ht1, ht⟩ := aux (-c) (-s) hc' hs' (by linarith)
      exact ⟨2, t, ht0, ht1, by simp [qmap, ht]⟩

private theorem unitVec_cone (q : Fin 4) (ta t tb : ℝ) (hta0 : 0 ≤ ta) (htat : ta ≤ t)
    (httb : t ≤ tb) (_htb1 : tb ≤ 1) (hlt : ta < tb) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 1 ≤ α + β ∧
      qmap q (unitVec t) = α • qmap q (unitVec ta) + β • qmap q (unitVec tb) := by
  have h1a : 1 + ta ^ 2 ≠ 0 := by positivity
  have h1t : 1 + t ^ 2 ≠ 0 := by positivity
  have h1b : 1 + tb ^ 2 ≠ 0 := by positivity
  have hdet_pos : 0 < 4 * (tb - ta) * (1 + ta * tb) := by
    have : 0 ≤ ta * tb := mul_nonneg hta0 (hta0.trans hlt.le)
    nlinarith
  let det := 4 * (tb - ta) * (1 + ta * tb) / ((1 + ta ^ 2) * (1 + tb ^ 2))
  let α := (4 * (tb - t) * (1 + t * tb) / ((1 + t ^ 2) * (1 + tb ^ 2))) / det
  let β := (4 * (t - ta) * (1 + ta * t) / ((1 + ta ^ 2) * (1 + t ^ 2))) / det
  have hdet_p : 0 < det := div_pos hdet_pos (by positivity)
  have hα : 0 ≤ α := by
    refine div_nonneg (div_nonneg ?_ (by positivity)) hdet_p.le
    have : 0 ≤ t * tb := mul_nonneg (hta0.trans htat) (hta0.trans (htat.trans httb))
    nlinarith
  have hβ : 0 ≤ β := by
    refine div_nonneg (div_nonneg ?_ (by positivity)) hdet_p.le
    have : 0 ≤ ta * t := mul_nonneg hta0 (hta0.trans htat)
    nlinarith
  have h1ab : 1 + ta * tb ≠ 0 := by
    have : 0 ≤ ta * tb := mul_nonneg hta0 (hta0.trans hlt.le)
    linarith
  have h1ba : 1 + tb * ta ≠ 0 := by rw [mul_comm]; exact h1ab
  have huv0 : (unitVec t) 0 = (α • unitVec ta + β • unitVec tb) 0 := by
    simp only [unitVec, pt_apply_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, α, β, det]
    field_simp [h1a, h1t, h1b, h1ab, h1ba, hdet_pos.ne']; ring
  have huv1 : (unitVec t) 1 = (α • unitVec ta + β • unitVec tb) 1 := by
    simp only [unitVec, pt_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, α, β, det]
    field_simp [h1a, h1t, h1b, h1ab, h1ba, hdet_pos.ne']; ring
  have huv : unitVec t = α • unitVec ta + β • unitVec tb := by
    ext i; fin_cases i
    · exact huv0
    · exact huv1
  have hsum : 1 ≤ α + β := by
    have hnorm := norm_add_le (α • unitVec ta) (β • unitVec tb)
    rw [← huv, unitVec_norm, norm_smul, norm_smul, unitVec_norm, unitVec_norm,
      mul_one, mul_one, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ] at hnorm
    exact hnorm
  refine ⟨α, β, hα, hβ, hsum, ?_⟩
  rw [huv, qmap_add, qmap_smul, qmap_smul]

private def rotApply (u v : Plane) : Plane :=
  pt (u 0 * v 0 - u 1 * v 1) (u 1 * v 0 + u 0 * v 1)

private theorem rotApply_add_left (u₁ u₂ v : Plane) :
    rotApply (u₁ + u₂) v = rotApply u₁ v + rotApply u₂ v := by
  ext i; fin_cases i <;> simp [rotApply, pt] <;> ring

private theorem rotApply_smul_left (a : ℝ) (u v : Plane) :
    rotApply (a • u) v = a • rotApply u v := by
  ext i; fin_cases i <;> simp [rotApply, pt] <;> ring

private theorem rotIso_symm_apply (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (p : Plane) :
    (rotIso c s hcs).symm p = pt (c * p 0 + s * p 1) (-s * p 0 + c * p 1) := rfl

private abbrev QP := ℤ × ℤ

private def qpAdd (a b : QP) : QP := (a.1 * b.2 + b.1 * a.2, a.2 * b.2)
private def qpMul (a b : QP) : QP := (a.1 * b.1, a.2 * b.2)
private def qpDot (u v : QP × QP) : QP := qpAdd (qpMul u.1 v.1) (qpMul u.2 v.2)
private def qpVAdd (u v : QP × QP) : QP × QP := (qpAdd u.1 v.1, qpAdd u.2 v.2)
private def qpVSmul (a : QP) (u : QP × QP) : QP × QP := (qpMul a u.1, qpMul a u.2)
private def qpGt (a b : QP) : Bool := decide (a.1 * b.2 > b.1 * a.2)

private def qpPos (a : QP) : Bool := decide (a.2 > 0)
private def qpVPos (u : QP × QP) : Bool := qpPos u.1 && qpPos u.2

private def evalQP (a : QP) : ℝ := (a.1 : ℝ) / (a.2 : ℝ)

private theorem evalQP_add (a b : QP) (ha : a.2 > 0) (hb : b.2 > 0) :
    evalQP (qpAdd a b) = evalQP a + evalQP b := by
  simp only [evalQP, qpAdd, Int.cast_add, Int.cast_mul]
  have ha' : (a.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha.ne'
  have hb' : (b.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb.ne'
  field_simp [ha', hb']

private theorem evalQP_mul (a b : QP) : evalQP (qpMul a b) = evalQP a * evalQP b := by
  simp only [evalQP, qpMul, Int.cast_mul]; ring

private theorem qpGt_sound (a b : QP) (ha : a.2 > 0) (hb : b.2 > 0) (h : qpGt a b = true) :
    evalQP a > evalQP b := by
  simp only [qpGt, decide_eq_true_eq] at h
  have ha' : (0 : ℝ) < a.2 := Int.cast_pos.mpr ha
  have hb' : (0 : ℝ) < b.2 := Int.cast_pos.mpr hb
  have h' : (b.1 : ℝ) * (a.2 : ℝ) < (a.1 : ℝ) * (b.2 : ℝ) := by exact_mod_cast h
  rw [evalQP, evalQP, gt_iff_lt, div_lt_div_iff₀ hb' ha']
  exact h'

private def unitVecQP (t : QP) : QP × QP :=
  let n := t.1
  let d := t.2
  ((d * d - n * n, d * d + n * n), (2 * n * d, d * d + n * n))

private def qmapQP (q : Fin 4) (u : QP × QP) : QP × QP :=
  match q with
  | 0 => ((-u.2.1, u.2.2), u.1) |> fun _ => u
  | 1 => ((-u.2.1, u.2.2), u.1)
  | 2 => ((-u.1.1, u.1.2), (-u.2.1, u.2.2))
  | 3 => (u.2, (-u.1.1, u.1.2))

private def rotApplyQP (u v : QP × QP) : QP × QP :=
  (qpAdd (qpMul u.1 v.1) ((-u.2.1 * v.2.1, u.2.2 * v.2.2)),
   qpAdd (qpMul u.2 v.1) (qpMul u.1 v.2))

private def kellerNormalsQP : Fin 4 → QP × QP
  | 0 => unitVecQP (-631, 58)
  | 1 => unitVecQP (-1, 1)
  | 2 => unitVecQP (7, 16)
  | 3 => unitVecQP (37, 56)

private def kellerOffsetsQP : Fin 4 → QP
  | 0 => (0, 1)
  | 1 => (0, 1)
  | 2 => (130783, 250000)
  | 3 => (446199, 1000000)

private def chiralVertsQP : Fin 4 → QP × QP
  | 0 => ((0, 1), (0, 1))
  | 1 => qpVSmul (42, 125) (unitVecQP (153, 10))
  | 2 => qpVAdd (qpVSmul (42, 125) (unitVecQP (153, 10))) (qpVSmul (229, 500) (unitVecQP (1, 1)))
  | 3 => qpVAdd (qpVAdd (qpVSmul (42, 125) (unitVecQP (153, 10))) (qpVSmul (229, 500) (unitVecQP (1, 1))))
      (qpVSmul (199, 1000) (unitVecQP (3, 22)))

private def a20QP : QP := (5541045, 8027539)
private def a21QP : QP := (24427652, 40137695)
private def a30QP : QP := (47299645, 118570699)
private def a31QP : QP := (502233812, 592853495)

private def psiValQP (q : Fin 4) (t : QP) (is3 : Bool) (k₀ k₁ kj : Fin 4) : QP :=
  let u := qmapQP q (unitVecQP t)
  if is3 then
    qpAdd
      (qpAdd (qpMul a30QP (qpDot (rotApplyQP u (kellerNormalsQP 0)) (chiralVertsQP k₀)))
             (qpMul a31QP (qpDot (rotApplyQP u (kellerNormalsQP 1)) (chiralVertsQP k₁))))
      (qpDot (rotApplyQP u (kellerNormalsQP 3)) (chiralVertsQP kj))
  else
    qpAdd
      (qpAdd (qpMul a20QP (qpDot (rotApplyQP u (kellerNormalsQP 0)) (chiralVertsQP k₀)))
             (qpMul a21QP (qpDot (rotApplyQP u (kellerNormalsQP 1)) (chiralVertsQP k₁))))
      (qpDot (rotApplyQP u (kellerNormalsQP 2)) (chiralVertsQP kj))

private def checkArcQP (a : Fin 4 × QP × QP × Bool × Fin 4 × Fin 4 × Fin 4) : Bool :=
  let (q, ta, tb, is3, k₀, k₁, kj) := a
  let rhs := if is3 then kellerOffsetsQP 3 else kellerOffsetsQP 2
  let va := psiValQP q ta is3 k₀ k₁ kj
  let vb := psiValQP q tb is3 k₀ k₁ kj
  qpPos ta && qpPos tb && qpPos va && qpPos vb && qpPos rhs && qpGt va rhs && qpGt vb rhs

private theorem unitVec_qp_coe (t : QP) (ht : t.2 > 0) :
    unitVec (evalQP t) = pt (evalQP (unitVecQP t).1) (evalQP (unitVecQP t).2) := by
  have ht' : (t.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ht.ne'
  have hden : (t.2 : ℝ) ^ 2 + (t.1 : ℝ) ^ 2 ≠ 0 := by
    have : 0 < (t.2 : ℝ) ^ 2 := sq_pos_of_ne_zero ht'
    positivity
  have hden2 : 1 + ((t.1 : ℝ) / (t.2 : ℝ)) ^ 2 ≠ 0 := by positivity
  ext i; fin_cases i <;> simp only [unitVec, unitVecQP, evalQP,
    Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, pt]
  · field_simp [ht', hden, hden2]
  · field_simp [ht', hden, hden2]

private theorem qmap_qp_coe (q : Fin 4) (u : QP × QP) :
    qmap q (pt (evalQP u.1) (evalQP u.2)) =
      pt (evalQP (qmapQP q u).1) (evalQP (qmapQP q u).2) := by
  fin_cases q <;> simp [qmap, qmapQP, evalQP, pt, neg_div]

private theorem rotApply_qp_coe (u v : QP × QP) (hu : u.1.2 > 0 ∧ u.2.2 > 0)
    (hv : v.1.2 > 0 ∧ v.2.2 > 0) :
    rotApply (pt (evalQP u.1) (evalQP u.2)) (pt (evalQP v.1) (evalQP v.2)) =
      pt (evalQP (rotApplyQP u v).1) (evalQP (rotApplyQP u v).2) := by
  have hu1 : (u.1.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hu.1.ne'
  have hu2 : (u.2.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hu.2.ne'
  have hv1 : (v.1.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hv.1.ne'
  have hv2 : (v.2.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hv.2.ne'
  ext i; fin_cases i <;>
    simp only [rotApply, rotApplyQP, qpAdd, qpMul, evalQP, pt_apply_zero, pt_apply_one,
      Int.cast_add, Int.cast_mul, Int.cast_neg] <;>
    field_simp [hu1, hu2, hv1, hv2] <;> ring

private theorem inner_qp_coe (u v : QP × QP) (hu : u.1.2 > 0 ∧ u.2.2 > 0)
    (hv : v.1.2 > 0 ∧ v.2.2 > 0) :
    inner ℝ (pt (evalQP u.1) (evalQP u.2)) (pt (evalQP v.1) (evalQP v.2)) =
      evalQP (qpDot u v) := by
  have hu1 : (u.1.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hu.1.ne'
  have hu2 : (u.2.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hu.2.ne'
  have hv1 : (v.1.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hv.1.ne'
  have hv2 : (v.2.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hv.2.ne'
  simp only [qpDot, qpAdd, qpMul, evalQP, PiLp.inner_apply, Fin.sum_univ_two,
    pt_apply_zero, pt_apply_one, Int.cast_add, Int.cast_mul, RCLike.inner_apply, conj_trivial]
  field_simp [hu1, hu2, hv1, hv2]

private theorem kellerNormals_qp_coe (i : Fin 4) :
    kellerNormals i = pt (evalQP (kellerNormalsQP i).1) (evalQP (kellerNormalsQP i).2) := by
  fin_cases i
  · exact (congrArg unitVec (by norm_num [evalQP, kellerSigmas])).trans (unitVec_qp_coe (-631, 58) (by norm_num))
  · exact (congrArg unitVec (by norm_num [evalQP, kellerSigmas])).trans (unitVec_qp_coe (-1, 1) (by norm_num))
  · exact (congrArg unitVec (by norm_num [evalQP, kellerSigmas])).trans (unitVec_qp_coe (7, 16) (by norm_num))
  · exact (congrArg unitVec (by norm_num [evalQP, kellerSigmas])).trans (unitVec_qp_coe (37, 56) (by norm_num))

private theorem chiralVerts_qp_coe (k : Fin 4) :
    chiralVerts k = pt (evalQP (chiralVertsQP k).1) (evalQP (chiralVertsQP k).2) := by
  fin_cases k <;>
    simp [chiralVerts, chiralVertsQP, qpVAdd, qpVSmul, qpAdd, qpMul, unitVec, unitVecQP, evalQP, pt] <;>
    ext i <;> fin_cases i <;> simp <;> norm_num

private theorem kellerNormalsQP_pos (i : Fin 4) :
    (kellerNormalsQP i).1.2 > 0 ∧ (kellerNormalsQP i).2.2 > 0 := by
  fin_cases i <;> decide

private theorem chiralVertsQP_pos (k : Fin 4) :
    (chiralVertsQP k).1.2 > 0 ∧ (chiralVertsQP k).2.2 > 0 := by
  fin_cases k <;> decide

private theorem unitVecQP_pos (t : QP) (ht : t.2 > 0) :
    (unitVecQP t).1.2 > 0 ∧ (unitVecQP t).2.2 > 0 := by
  simp only [unitVecQP]
  constructor <;> nlinarith

private theorem qmapQP_pos (q : Fin 4) (u : QP × QP) (hu : u.1.2 > 0 ∧ u.2.2 > 0) :
    (qmapQP q u).1.2 > 0 ∧ (qmapQP q u).2.2 > 0 := by
  fin_cases q <;> simp [qmapQP, hu]

private theorem rotApplyQP_pos (u v : QP × QP) (hu : u.1.2 > 0 ∧ u.2.2 > 0)
    (hv : v.1.2 > 0 ∧ v.2.2 > 0) :
    (rotApplyQP u v).1.2 > 0 ∧ (rotApplyQP u v).2.2 > 0 := by
  simp only [rotApplyQP, qpAdd, qpMul]
  have h1 := hu.1; have h2 := hu.2; have h3 := hv.1; have h4 := hv.2
  constructor <;> positivity

private theorem qpDot_pos (u v : QP × QP) (hu : u.1.2 > 0 ∧ u.2.2 > 0)
    (hv : v.1.2 > 0 ∧ v.2.2 > 0) : (qpDot u v).2 > 0 := by
  simp only [qpDot, qpAdd, qpMul]
  have h1 := hu.1; have h2 := hu.2; have h3 := hv.1; have h4 := hv.2
  positivity

/-- The 15 adaptive rational arcs on `S^1` certifying `chiralWorm ∉ SE(2)(kellerQuad)`. -/
private def chiralArcs : List (Fin 4 × QP × QP × Bool × Fin 4 × Fin 4 × Fin 4) :=
  [ (0, (0, 1), (1, 1), true, 1, 0, 2)
  , (1, (0, 1), (1, 8), false, 0, 0, 2)
  , (1, (1, 8), (1, 4), false, 0, 3, 2)
  , (1, (1, 4), (9, 32), false, 0, 3, 2)
  , (1, (9, 32), (5, 16), true, 0, 3, 1)
  , (1, (5, 16), (3, 8), true, 0, 3, 1)
  , (1, (3, 8), (1, 2), true, 0, 3, 1)
  , (1, (1, 2), (1, 1), false, 0, 3, 1)
  , (2, (0, 1), (1, 4), true, 3, 3, 1)
  , (2, (1, 4), (1, 2), false, 3, 2, 0)
  , (2, (1, 2), (1, 1), false, 3, 2, 0)
  , (3, (0, 1), (1, 4), false, 2, 1, 0)
  , (3, (1, 4), (3, 8), false, 2, 1, 0)
  , (3, (3, 8), (1, 2), true, 2, 1, 3)
  , (3, (1, 2), (1, 1), true, 2, 1, 3) ]

private theorem chiralArcs_ok : chiralArcs.all checkArcQP = true := by decide

/-- Under `SE(2)` (rotations + translations, NO reflections), `kellerQuad` does NOT cover `chiralWorm`. -/
theorem chiralWorm_not_covered_under_SE2 :
    ¬ ∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane),
      e.toLinearEquiv.det = 1 ∧ chiralWorm ⊆ (fun x => e x + v) '' kellerQuad := by
  rintro ⟨e, v, hdet, hsub⟩
  obtain ⟨c, s, hcs, rfl⟩ := det_one_eq_rotIso e hdet
  have hmem : ∀ k : Fin 4, ∀ i : Fin 4,
      inner ℝ (kellerNormals i) ((rotIso c s hcs).symm (chiralVerts k - v)) ≤ kellerOffsets i := by
    intro k i
    obtain ⟨x, hx, hxk⟩ := hsub (chiralVerts_mem_chiralWorm k)
    have hkx : x = (rotIso c s hcs).symm (chiralVerts k - v) := by
      have : rotIso c s hcs x = chiralVerts k - v := eq_sub_of_add_eq hxk
      rw [← this, LinearIsometryEquiv.symm_apply_apply]
    rw [← hkx]
    exact hx i
  let w : Plane := -((rotIso c s hcs).symm v)
  have hsep : ∀ k : Fin 4, ∀ i : Fin 4,
      inner ℝ (rotApply (pt c s) (kellerNormals i)) (chiralVerts k) + inner ℝ (kellerNormals i) w ≤
        kellerOffsets i := by
    intro k i
    have hi := hmem k i
    have hrew : ((rotIso c s hcs).symm (chiralVerts k - v)) = (rotIso c s hcs).symm (chiralVerts k) + w := by
      simp [w, sub_eq_add_neg]
    rw [hrew, inner_add_right] at hi
    have hrot : inner ℝ (kellerNormals i) ((rotIso c s hcs).symm (chiralVerts k)) =
        inner ℝ (rotApply (pt c s) (kellerNormals i)) (chiralVerts k) := by
      rw [rotIso_symm_apply]
      simp only [rotApply, PiLp.inner_apply, Fin.sum_univ_two, pt_apply_zero, pt_apply_one, RCLike.inner_apply, conj_trivial]
      ring
    linarith
  let a20 : ℝ := evalQP a20QP
  let a21 : ℝ := evalQP a21QP
  let a30 : ℝ := evalQP a30QP
  let a31 : ℝ := evalQP a31QP
  have hn2 : a20 • kellerNormals 0 + a21 • kellerNormals 1 + kellerNormals 2 = 0 := by
    ext idx; fin_cases idx <;>
      · simp [a20, a21, a20QP, a21QP, evalQP, kellerNormals, kellerSigmas, unitVec, pt]; norm_num
  have hn3 : a30 • kellerNormals 0 + a31 • kellerNormals 1 + kellerNormals 3 = 0 := by
    ext idx; fin_cases idx <;>
      · simp [a30, a31, a30QP, a31QP, evalQP, kellerNormals, kellerSigmas, unitVec, pt]; norm_num
  have hpsi2 : ∀ k₀ k₁ k₂ : Fin 4,
      a20 * inner ℝ (rotApply (pt c s) (kellerNormals 0)) (chiralVerts k₀) +
      a21 * inner ℝ (rotApply (pt c s) (kellerNormals 1)) (chiralVerts k₁) +
      inner ℝ (rotApply (pt c s) (kellerNormals 2)) (chiralVerts k₂) ≤ kellerOffsets 2 := by
    intro k₀ k₁ k₂
    have h0 := mul_le_mul_of_nonneg_left (hsep k₀ 0) (by norm_num [a20, a20QP, evalQP] : 0 ≤ a20)
    have h1 := mul_le_mul_of_nonneg_left (hsep k₁ 1) (by norm_num [a21, a21QP, evalQP] : 0 ≤ a21)
    have h2 := hsep k₂ 2
    have hw : a20 * inner ℝ (kellerNormals 0) w + a21 * inner ℝ (kellerNormals 1) w +
        inner ℝ (kellerNormals 2) w = 0 := by
      have := congrArg (fun z => inner ℝ z w) hn2
      simpa [inner_add_left, real_inner_smul_left] using this
    have hko : a20 * kellerOffsets 0 + a21 * kellerOffsets 1 + kellerOffsets 2 = kellerOffsets 2 := by
      simp [kellerOffsets]
    linarith
  have hpsi3 : ∀ k₀ k₁ k₃ : Fin 4,
      a30 * inner ℝ (rotApply (pt c s) (kellerNormals 0)) (chiralVerts k₀) +
      a31 * inner ℝ (rotApply (pt c s) (kellerNormals 1)) (chiralVerts k₁) +
      inner ℝ (rotApply (pt c s) (kellerNormals 3)) (chiralVerts k₃) ≤ kellerOffsets 3 := by
    intro k₀ k₁ k₃
    have h0 := mul_le_mul_of_nonneg_left (hsep k₀ 0) (by norm_num [a30, a30QP, evalQP] : 0 ≤ a30)
    have h1 := mul_le_mul_of_nonneg_left (hsep k₁ 1) (by norm_num [a31, a31QP, evalQP] : 0 ≤ a31)
    have h3 := hsep k₃ 3
    have hw : a30 * inner ℝ (kellerNormals 0) w + a31 * inner ℝ (kellerNormals 1) w +
        inner ℝ (kellerNormals 3) w = 0 := by
      have := congrArg (fun z => inner ℝ z w) hn3
      simpa [inner_add_left, real_inner_smul_left] using this
    have hko : a30 * kellerOffsets 0 + a31 * kellerOffsets 1 + kellerOffsets 3 = kellerOffsets 3 := by
      simp [kellerOffsets]
    linarith
  obtain ⟨q, t, ht0, ht1, hcs_eq⟩ := unit_circle_quadrant c s hcs
  have harc : ∀ (ta tb : QP) (is3 : Bool) (k₀ k₁ kj : Fin 4),
      evalQP ta ≤ t → t ≤ evalQP tb → evalQP ta < evalQP tb → 0 ≤ evalQP ta → evalQP tb ≤ 1 →
      checkArcQP (q, ta, tb, is3, k₀, k₁, kj) = true →
      False := by
    intro ta tb is3 k₀ k₁ kj hta htb hlt hta0 htb1 hchk
    obtain ⟨α, β, hα, hβ, hsum, hdecomp⟩ := unitVec_cone q (evalQP ta) t (evalQP tb) hta0 hta htb htb1 hlt
    have hpt : pt c s = α • qmap q (unitVec (evalQP ta)) + β • qmap q (unitVec (evalQP tb)) := by
      rw [hcs_eq, hdecomp]
    simp only [checkArcQP, Bool.and_eq_true, qpPos, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨hta_p, htb_p⟩, hva_p⟩, hvb_p⟩, hrhs_p⟩, hgt_a⟩, hgt_b⟩
    have ha_r := qpGt_sound _ _ hva_p hrhs_p hgt_a
    have hb_r := qpGt_sound _ _ hvb_p hrhs_p hgt_b
    have hbridge2 : ∀ u : QP, u.2 > 0 →
        evalQP (psiValQP q u false k₀ k₁ kj) =
          a20 * inner ℝ (rotApply (qmap q (unitVec (evalQP u))) (kellerNormals 0)) (chiralVerts k₀) +
          a21 * inner ℝ (rotApply (qmap q (unitVec (evalQP u))) (kellerNormals 1)) (chiralVerts k₁) +
          inner ℝ (rotApply (qmap q (unitVec (evalQP u))) (kellerNormals 2)) (chiralVerts kj) := by
      intro u hu
      have huq := qmapQP_pos q (unitVecQP u) (unitVecQP_pos u hu)
      have hr0 := rotApplyQP_pos (qmapQP q (unitVecQP u)) (kellerNormalsQP 0) huq (kellerNormalsQP_pos 0)
      have hr1 := rotApplyQP_pos (qmapQP q (unitVecQP u)) (kellerNormalsQP 1) huq (kellerNormalsQP_pos 1)
      have hr2 := rotApplyQP_pos (qmapQP q (unitVecQP u)) (kellerNormalsQP 2) huq (kellerNormalsQP_pos 2)
      have hd0 := qpDot_pos _ _ hr0 (chiralVertsQP_pos k₀)
      have hd1 := qpDot_pos _ _ hr1 (chiralVertsQP_pos k₁)
      have hd2 := qpDot_pos _ _ hr2 (chiralVertsQP_pos kj)
      have hm0 : (qpMul a20QP (qpDot (rotApplyQP (qmapQP q (unitVecQP u)) (kellerNormalsQP 0)) (chiralVertsQP k₀))).2 > 0 :=
        mul_pos (by decide : a20QP.2 > 0) hd0
      have hm1 : (qpMul a21QP (qpDot (rotApplyQP (qmapQP q (unitVecQP u)) (kellerNormalsQP 1)) (chiralVertsQP k₁))).2 > 0 :=
        mul_pos (by decide : a21QP.2 > 0) hd1
      simp only [psiValQP, Bool.false_eq_true, ↓reduceIte]
      rw [evalQP_add _ _ (mul_pos hm0 hm1) hd2, evalQP_add _ _ hm0 hm1, evalQP_mul, evalQP_mul]
      rw [unitVec_qp_coe u hu, qmap_qp_coe, kellerNormals_qp_coe 0, kellerNormals_qp_coe 1,
        kellerNormals_qp_coe 2, chiralVerts_qp_coe k₀, chiralVerts_qp_coe k₁, chiralVerts_qp_coe kj,
        rotApply_qp_coe _ _ huq (kellerNormalsQP_pos 0),
        rotApply_qp_coe _ _ huq (kellerNormalsQP_pos 1),
        rotApply_qp_coe _ _ huq (kellerNormalsQP_pos 2),
        inner_qp_coe _ _ hr0 (chiralVertsQP_pos k₀),
        inner_qp_coe _ _ hr1 (chiralVertsQP_pos k₁),
        inner_qp_coe _ _ hr2 (chiralVertsQP_pos kj)]
    have hbridge3 : ∀ u : QP, u.2 > 0 →
        evalQP (psiValQP q u true k₀ k₁ kj) =
          a30 * inner ℝ (rotApply (qmap q (unitVec (evalQP u))) (kellerNormals 0)) (chiralVerts k₀) +
          a31 * inner ℝ (rotApply (qmap q (unitVec (evalQP u))) (kellerNormals 1)) (chiralVerts k₁) +
          inner ℝ (rotApply (qmap q (unitVec (evalQP u))) (kellerNormals 3)) (chiralVerts kj) := by
      intro u hu
      have huq := qmapQP_pos q (unitVecQP u) (unitVecQP_pos u hu)
      have hr0 := rotApplyQP_pos (qmapQP q (unitVecQP u)) (kellerNormalsQP 0) huq (kellerNormalsQP_pos 0)
      have hr1 := rotApplyQP_pos (qmapQP q (unitVecQP u)) (kellerNormalsQP 1) huq (kellerNormalsQP_pos 1)
      have hr3 := rotApplyQP_pos (qmapQP q (unitVecQP u)) (kellerNormalsQP 3) huq (kellerNormalsQP_pos 3)
      have hd0 := qpDot_pos _ _ hr0 (chiralVertsQP_pos k₀)
      have hd1 := qpDot_pos _ _ hr1 (chiralVertsQP_pos k₁)
      have hd3 := qpDot_pos _ _ hr3 (chiralVertsQP_pos kj)
      have hm0 : (qpMul a30QP (qpDot (rotApplyQP (qmapQP q (unitVecQP u)) (kellerNormalsQP 0)) (chiralVertsQP k₀))).2 > 0 :=
        mul_pos (by decide : a30QP.2 > 0) hd0
      have hm1 : (qpMul a31QP (qpDot (rotApplyQP (qmapQP q (unitVecQP u)) (kellerNormalsQP 1)) (chiralVertsQP k₁))).2 > 0 :=
        mul_pos (by decide : a31QP.2 > 0) hd1
      simp only [psiValQP, ↓reduceIte]
      rw [evalQP_add _ _ (mul_pos hm0 hm1) hd3, evalQP_add _ _ hm0 hm1, evalQP_mul, evalQP_mul]
      rw [unitVec_qp_coe u hu, qmap_qp_coe, kellerNormals_qp_coe 0, kellerNormals_qp_coe 1,
        kellerNormals_qp_coe 3, chiralVerts_qp_coe k₀, chiralVerts_qp_coe k₁, chiralVerts_qp_coe kj,
        rotApply_qp_coe _ _ huq (kellerNormalsQP_pos 0),
        rotApply_qp_coe _ _ huq (kellerNormalsQP_pos 1),
        rotApply_qp_coe _ _ huq (kellerNormalsQP_pos 3),
        inner_qp_coe _ _ hr0 (chiralVertsQP_pos k₀),
        inner_qp_coe _ _ hr1 (chiralVertsQP_pos k₁),
        inner_qp_coe _ _ hr3 (chiralVertsQP_pos kj)]
    cases is3
    · simp only [Bool.false_eq_true, ↓reduceIte] at ha_r hb_r
      rw [hbridge2 ta hta_p] at ha_r
      rw [hbridge2 tb htb_p] at hb_r
      have hko2 : evalQP (kellerOffsetsQP 2) = kellerOffsets 2 := by norm_num [evalQP, kellerOffsetsQP, kellerOffsets]
      rw [hko2] at ha_r hb_r
      have hle := hpsi2 k₀ k₁ kj
      rw [hpt] at hle
      simp only [rotApply_add_left, rotApply_smul_left, inner_add_left, real_inner_smul_left] at hle
      have hle' : α * (a20 * inner ℝ (rotApply (qmap q (unitVec (evalQP ta))) (kellerNormals 0)) (chiralVerts k₀) +
          a21 * inner ℝ (rotApply (qmap q (unitVec (evalQP ta))) (kellerNormals 1)) (chiralVerts k₁) +
          inner ℝ (rotApply (qmap q (unitVec (evalQP ta))) (kellerNormals 2)) (chiralVerts kj)) +
        β * (a20 * inner ℝ (rotApply (qmap q (unitVec (evalQP tb))) (kellerNormals 0)) (chiralVerts k₀) +
          a21 * inner ℝ (rotApply (qmap q (unitVec (evalQP tb))) (kellerNormals 1)) (chiralVerts k₁) +
          inner ℝ (rotApply (qmap q (unitVec (evalQP tb))) (kellerNormals 2)) (chiralVerts kj)) ≤
          kellerOffsets 2 := by linarith
      have hk2 : (0 : ℝ) ≤ kellerOffsets 2 := by norm_num [kellerOffsets]
      rcases eq_or_lt_of_le hα with rfl | hα_pos <;> nlinarith
    · simp only [↓reduceIte] at ha_r hb_r
      rw [hbridge3 ta hta_p] at ha_r
      rw [hbridge3 tb htb_p] at hb_r
      have hko3 : evalQP (kellerOffsetsQP 3) = kellerOffsets 3 := by norm_num [evalQP, kellerOffsetsQP, kellerOffsets]
      rw [hko3] at ha_r hb_r
      have hle := hpsi3 k₀ k₁ kj
      rw [hpt] at hle
      simp only [rotApply_add_left, rotApply_smul_left, inner_add_left, real_inner_smul_left] at hle
      have hle' : α * (a30 * inner ℝ (rotApply (qmap q (unitVec (evalQP ta))) (kellerNormals 0)) (chiralVerts k₀) +
          a31 * inner ℝ (rotApply (qmap q (unitVec (evalQP ta))) (kellerNormals 1)) (chiralVerts k₁) +
          inner ℝ (rotApply (qmap q (unitVec (evalQP ta))) (kellerNormals 3)) (chiralVerts kj)) +
        β * (a30 * inner ℝ (rotApply (qmap q (unitVec (evalQP tb))) (kellerNormals 0)) (chiralVerts k₀) +
          a31 * inner ℝ (rotApply (qmap q (unitVec (evalQP tb))) (kellerNormals 1)) (chiralVerts k₁) +
          inner ℝ (rotApply (qmap q (unitVec (evalQP tb))) (kellerNormals 3)) (chiralVerts kj)) ≤
          kellerOffsets 3 := by linarith
      have hk3 : (0 : ℝ) ≤ kellerOffsets 3 := by norm_num [kellerOffsets]
      rcases eq_or_lt_of_le hα with rfl | hα_pos <;> nlinarith
  have hmem_ok : ∀ item ∈ chiralArcs, checkArcQP item = true := List.all_eq_true.mp chiralArcs_ok
  fin_cases q
  · exact harc (0, 1) (1, 1) true 1 0 2 (by norm_num [evalQP, kellerSigmas]; exact ht0) (by norm_num [evalQP, kellerSigmas]; exact ht1)
      (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas])
      (hmem_ok _ (by simp [chiralArcs]))
  · by_cases h1 : t ≤ 1 / 8
    · exact harc (0, 1) (1, 8) false 0 0 2 (by norm_num [evalQP, kellerSigmas]; exact ht0) (by norm_num [evalQP, kellerSigmas]; exact h1)
        (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas])
        (hmem_ok _ (by simp [chiralArcs]))
    · by_cases h2 : t ≤ 1 / 4
      · exact harc (1, 8) (1, 4) false 0 3 2 (by norm_num [evalQP, kellerSigmas]; linarith) (by norm_num [evalQP, kellerSigmas]; exact h2)
          (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas])
          (hmem_ok _ (by simp [chiralArcs]))
      · by_cases h3 : t ≤ 9 / 32
        · exact harc (1, 4) (9, 32) false 0 3 2 (by norm_num [evalQP, kellerSigmas]; linarith) (by norm_num [evalQP, kellerSigmas]; exact h3)
            (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas])
            (hmem_ok _ (by simp [chiralArcs]))
        · by_cases h4 : t ≤ 5 / 16
          · exact harc (9, 32) (5, 16) true 0 3 1 (by norm_num [evalQP, kellerSigmas]; linarith) (by norm_num [evalQP, kellerSigmas]; exact h4)
              (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas])
              (hmem_ok _ (by simp [chiralArcs]))
          · by_cases h5 : t ≤ 3 / 8
            · exact harc (5, 16) (3, 8) true 0 3 1 (by norm_num [evalQP, kellerSigmas]; linarith) (by norm_num [evalQP, kellerSigmas]; exact h5)
                (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas])
                (hmem_ok _ (by simp [chiralArcs]))
            · by_cases h6 : t ≤ 1 / 2
              · exact harc (3, 8) (1, 2) true 0 3 1 (by norm_num [evalQP, kellerSigmas]; linarith) (by norm_num [evalQP, kellerSigmas]; exact h6)
                  (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas])
                  (hmem_ok _ (by simp [chiralArcs]))
              · exact harc (1, 2) (1, 1) false 0 3 1 (by norm_num [evalQP, kellerSigmas]; linarith) (by norm_num [evalQP, kellerSigmas]; exact ht1)
                  (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas])
                  (hmem_ok _ (by simp [chiralArcs]))
  · by_cases h1 : t ≤ 1 / 4
    · exact harc (0, 1) (1, 4) true 3 3 1 (by norm_num [evalQP, kellerSigmas]; exact ht0) (by norm_num [evalQP, kellerSigmas]; exact h1)
        (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas])
        (hmem_ok _ (by simp [chiralArcs]))
    · by_cases h2 : t ≤ 1 / 2
      · exact harc (1, 4) (1, 2) false 3 2 0 (by norm_num [evalQP, kellerSigmas]; linarith) (by norm_num [evalQP, kellerSigmas]; exact h2)
          (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas])
          (hmem_ok _ (by simp [chiralArcs]))
      · exact harc (1, 2) (1, 1) false 3 2 0 (by norm_num [evalQP, kellerSigmas]; linarith) (by norm_num [evalQP, kellerSigmas]; exact ht1)
          (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas])
          (hmem_ok _ (by simp [chiralArcs]))
  · by_cases h1 : t ≤ 1 / 4
    · exact harc (0, 1) (1, 4) false 2 1 0 (by norm_num [evalQP, kellerSigmas]; exact ht0) (by norm_num [evalQP, kellerSigmas]; exact h1)
        (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas])
        (hmem_ok _ (by simp [chiralArcs]))
    · by_cases h2 : t ≤ 3 / 8
      · exact harc (1, 4) (3, 8) false 2 1 0 (by norm_num [evalQP, kellerSigmas]; linarith) (by norm_num [evalQP, kellerSigmas]; exact h2)
          (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas])
          (hmem_ok _ (by simp [chiralArcs]))
      · by_cases h3 : t ≤ 1 / 2
        · exact harc (3, 8) (1, 2) true 2 1 3 (by norm_num [evalQP, kellerSigmas]; linarith) (by norm_num [evalQP, kellerSigmas]; exact h3)
            (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas])
            (hmem_ok _ (by simp [chiralArcs]))
        · exact harc (1, 2) (1, 1) true 2 1 3 (by norm_num [evalQP, kellerSigmas]; linarith) (by norm_num [evalQP, kellerSigmas]; exact ht1)
            (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas]) (by norm_num [evalQP, kellerSigmas])
            (hmem_ok _ (by simp [chiralArcs]))

/-- Keller's quadrilateral is NOT a direct rigid-motion (`SE(2)`) universal worm cover. -/
theorem kellerQuad_not_mem_directCovers : kellerQuad ∉ DirectCovers := by
  intro ⟨_, hcov⟩
  obtain ⟨e, v, hdet, hsub⟩ := hcov chiralWorm chiralWorm_mem_worms
  exact chiralWorm_not_covered_under_SE2 ⟨e, v, hdet, hsub⟩

end MoserWormProblem
