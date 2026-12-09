import TruthMines.LebesgueUniversalCovering.QuerySpecVerifier

/-!
# Analytical Starting Cover, Ray-Crossing Witnesses, and Multi-Stage Bootstrap

This module completes the analytical glue connecting `exists_inscribed_slantedOctagon` to the
multi-stage branch-and-bound verifiers:
1. Every constant-width-`1` body `K` inscribed in the centered regular hexagon contains the origin
   `(0 : Plane) ∈ K`.
2. Exact dihedral reflection actions on `hexNorm` and `slashNorm`, including the `60°`-axis
   involution `rhoMotion`.
3. A decidable rational-interval Dual-Farkas point & unit-disk checker `verifyFarkasBound` certifying
   supporting tangent half-planes (for all circular arcs `Arc1..4, 6`, Gibbs's 3-case `E_H`
   reduction, and `rhoMotion` `first_failure` corner exclusion).
4. A decidable convex ray-crossing checker `verifyChainCrossing` extracting boundary segment
   witnesses `p ∈ K ∩ [A_j, B_j]` whenever `K ⊆ polyOfHalfPlanes common` fails `newPlanes`.
5. Construction of `ValidContactSystem` (including width-`1` antipodal hexagon contacts) and
   symmetric diagonal contraction `verifyCertNodeSym`.
-/

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering

open Set
open scoped RealInnerProductSpace

/-! ## Origin Containment for Inscribed Constant-Width Bodies -/

theorem zero_mem_of_inscribed_regularHexagon {K : Set Plane}
    (hK : IsConstantWidthOne K)
    (hhex : ∀ m : Fin 6, supportFun K (hexNorm m) ≤ 1 / 2) :
    (0 : Plane) ∈ K := by
  have hci : IsCompact ((fun x : Plane => ‖x‖) '' K) :=
    hK.isCompact.image continuous_norm
  have hmem := hci.sInf_mem (hK.nonempty.image _)
  rcases hmem with ⟨p₀, hp₀, hp₀_eq⟩
  have hbdd : BddBelow ((fun x : Plane => ‖x‖) '' K) :=
    ⟨0, fun _ ⟨z, _, hz⟩ => hz ▸ norm_nonneg z⟩
  have hp₀_min : ∀ y ∈ K, ‖p₀‖ ≤ ‖y‖ := by
    intro y hy; dsimp only at hp₀_eq; rw [hp₀_eq]; exact csInf_le hbdd ⟨y, hy, rfl⟩
  by_cases hp0 : ‖p₀‖ = 0
  · exact (norm_eq_zero.mp hp0) ▸ hp₀
  · exfalso
    have hp0_pos : 0 < ‖p₀‖ := lt_of_le_of_ne (norm_nonneg p₀) (Ne.symm hp0)
    have hinner_ge : ∀ x ∈ K, 0 ≤ ⟪p₀, x - p₀⟫ := by
      intro x hx
      by_contra hlt
      push Not at hlt
      set v := x - p₀
      have hv_ne : v ≠ 0 := by
        intro hv0; rw [hv0, inner_zero_right] at hlt; exact lt_irrefl 0 hlt
      have hd_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
      set t : ℝ := min (1 / 2) (-⟪p₀, v⟫ / ‖v‖ ^ 2)
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) hd_pos)
      have ht_le1 : t ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
      have htd : t * ‖v‖ ^ 2 ≤ -⟪p₀, v⟫ := by
        calc t * ‖v‖ ^ 2 ≤ (-⟪p₀, v⟫ / ‖v‖ ^ 2) * ‖v‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hd_pos.le
          _ = -⟪p₀, v⟫ := div_mul_cancel₀ _ (ne_of_gt hd_pos)
      let y : Plane := (1 - t) • p₀ + t • x
      have hy_mem : y ∈ K := hK.convex hp₀ hx (by linarith) ht_pos.le (by ring)
      have hy_eq : y = p₀ + t • v := by
        dsimp [y, v]; rw [sub_smul, one_smul, smul_sub]; abel
      have hnorm_le : ‖p₀‖ ^ 2 ≤ ‖y‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg p₀) (norm_nonneg y)).mpr (hp₀_min y hy_mem)
      have hexp : ‖y‖ ^ 2 = ‖p₀‖ ^ 2 + t * (2 * ⟪p₀, v⟫ + t * ‖v‖ ^ 2) := by
        rw [hy_eq, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
        ring
      have hneg_term : t * (2 * ⟪p₀, v⟫ + t * ‖v‖ ^ 2) < 0 :=
        mul_neg_of_pos_of_neg ht_pos (by linarith)
      linarith
    set u : Plane := -((1 / ‖p₀‖) • p₀)
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]; rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
        one_div_mul_cancel (ne_of_gt hp0_pos)]
    have hsup_u : supportFun K u ≤ -‖p₀‖ := by
      rw [supportFun_le_iff hK.nonempty hK.isCompact]
      intro x hx
      have h1 := hinner_ge x hx
      rw [inner_sub_right, real_inner_self_eq_norm_sq] at h1
      have hxp : ⟪x, p₀⟫ ≥ ‖p₀‖ ^ 2 := by rw [real_inner_comm]; linarith
      dsimp [u]
      rw [inner_neg_right, inner_smul_right]
      have hdiv : (1 / ‖p₀‖) * ⟪x, p₀⟫ ≥ (1 / ‖p₀‖) * ‖p₀‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hxp (by positivity)
      have hc : (1 / ‖p₀‖) * ‖p₀‖ ^ 2 = ‖p₀‖ := by field_simp [ne_of_gt hp0_pos]
      linarith
    have hsup_nu : 1 < supportFun K (-u) := by
      have hw := hK.width_one u hu_norm; linarith
    rcases exists_mem_inner_eq_supportFun hK.nonempty hK.isCompact (-u) with ⟨q, hq, hq_eq⟩
    have hq_ball := (norm_le_inv_sqrt_three_of_inHexagon hK.isCompact hhex hq).1
    have hcs : ⟪q, -u⟫ ≤ ‖q‖ := by
      have h1 := real_inner_le_norm q (-u)
      rw [norm_neg, hu_norm, mul_one] at h1; exact h1
    have hs3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
      rw [← sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg 3), sq_sqrt_three]; norm_num
    have hinv_lt1 : 1 / Real.sqrt 3 < 1 := (div_lt_one (by linarith)).mpr hs3_gt1
    linarith

/-! ## Dihedral Reflections and the `60°`-Axis Involution `rhoMotion` -/

lemma adjointDir_refl60_hexNorm (r m : Fin 6) :
    adjointDir (cos60 r) (sin60 r) true (hexNorm m) = hexNorm (r - m) := by
  fin_cases r <;> fin_cases m <;>
  · apply mkPt_ext <;> dsimp [adjointDir, cos60, sin60, hexNorm] <;>
    (ring_nf; try rw [sq_sqrt_three]; ring)

lemma adjointDir_refl60_slashNorm (k : ℝ) (r m : Fin 6) :
    adjointDir (cos60 r) (sin60 r) true (slashNorm k m) = slashNorm (-k) (r + 3 - m) := by
  have hsc1 : slantCos (-k) = slantCos k := by unfold slantCos; ring
  have hsc2 : slantSin (-k) = -slantSin k := by unfold slantSin; ring
  fin_cases r <;> fin_cases m <;>
  · apply mkPt_ext <;> dsimp [adjointDir, slashNorm, cos60, sin60] <;>
    rw [hsc1, hsc2] <;> (ring_nf; try rw [sq_sqrt_three]; ring)

/-- Dihedral rigid motion `(r, flip)` around the origin (`t = 0`). -/
noncomputable def dihedral60Motion (r : Fin 6) (flip : Bool) : Plane ≃ᵢ Plane :=
  planarRigidMotion (cos60 r) (sin60 r) (cos60_sq_add_sin60_sq r) flip 0

/-- Reflection across the `60°–240°` axis (`r = 2`, `cos 120° = -1/2`, `sin 120° = √3/2`). -/
noncomputable def rhoMotion : Plane ≃ᵢ Plane :=
  dihedral60Motion 2 true

lemma rhoMotion_apply_coords (p : Plane) :
    (rhoMotion p) 0 = (-1 / 2) * p 0 + (Real.sqrt 3 / 2) * p 1 ∧
    (rhoMotion p) 1 = (Real.sqrt 3 / 2) * p 0 + (1 / 2) * p 1 := by
  constructor
  · dsimp [rhoMotion, dihedral60Motion, planarRigidMotion, cos60, sin60]; simp
  · dsimp [rhoMotion, dihedral60Motion, planarRigidMotion, cos60, sin60]; simp; ring

lemma rhoMotion_involutive (p : Plane) : rhoMotion (rhoMotion p) = p := by
  rcases rhoMotion_apply_coords (rhoMotion p) with ⟨h0, h1⟩
  rcases rhoMotion_apply_coords p with ⟨p0, p1⟩
  apply mkPt_ext
  · rw [h0, p0, p1]; ring_nf; rw [sq_sqrt_three]; ring
  · rw [h1, p0, p1]; ring_nf; rw [sq_sqrt_three]; ring

lemma rhoMotion_image_involutive (K : Set Plane) :
    rhoMotion '' (rhoMotion '' K) = K := by
  ext x; simp only [mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; rwa [rhoMotion_involutive]
  · intro hx; exact ⟨rhoMotion x, ⟨x, hx, rfl⟩, rhoMotion_involutive x⟩

lemma rhoMotion_inscribed_regularHexagon {K : Set Plane} (hK : IsConstantWidthOne K)
    (hhex : ∀ m : Fin 6, supportFun K (hexNorm m) = 1 / 2) :
    IsConstantWidthOne (rhoMotion '' K) ∧
    (∀ m : Fin 6, supportFun (rhoMotion '' K) (hexNorm m) = 1 / 2) := by
  refine ⟨hK.image_planarRigidMotion (cos60 2) (sin60 2) (cos60_sq_add_sin60_sq 2) true 0, fun m => ?_⟩
  unfold rhoMotion dihedral60Motion
  rw [supportFun_image_planarRigidMotion hK.nonempty hK.isCompact,
    adjointDir_refl60_hexNorm, inner_zero_left, add_zero]
  exact hhex (2 - m)

/-! ## Rational Interval Dual-Farkas Point and Unit-Disk Bound Checker -/

/-- Exact rational slant half-angle parameter `k = 137 / 10000`. -/
def kSlantQ : ℚ := 137 / 10000

/-- Real slant half-angle parameter `k = 137 / 10000`. -/
noncomputable def kSlant : ℝ := (kSlantQ : ℝ)

def slantCosQ (negK : Bool) : ℚ :=
  let k : ℚ := if negK then -kSlantQ else kSlantQ
  (1 - k * k) / (1 + k * k)

def slantSinQ (negK : Bool) : ℚ :=
  let k : ℚ := if negK then -kSlantQ else kSlantQ
  (2 * k) / (1 + k * k)

lemma slantCosQ_eq (negK : Bool) :
    (slantCosQ negK : ℝ) = slantCos (if negK then -kSlant else kSlant) := by
  cases negK <;> (unfold slantCosQ slantCos kSlant; simp; ring)

lemma slantSinQ_eq (negK : Bool) :
    (slantSinQ negK : ℝ) = slantSin (if negK then -kSlant else kSlant) := by
  cases negK <;> (unfold slantSinQ slantSin kSlant; simp; ring)

/-- Symbolic planar direction expression evaluated in `ℚ(√3)`. -/
inductive VecExpr where
  | hex (m : Fin 6) (neg : Bool)
  | slash (negK : Bool) (m : Fin 6) (neg : Bool)
  | rat (nx ny : ℚ)
  | rhoRat (nx ny : ℚ)
  deriving DecidableEq, Repr

noncomputable def evalVecExpr : VecExpr → Plane
  | .hex m neg => if neg then -hexNorm m else hexNorm m
  | .slash negK m neg =>
    let v := slashNorm (if negK then -kSlant else kSlant) m
    if neg then -v else v
  | .rat nx ny => mkPt (nx : ℝ) (ny : ℝ)
  | .rhoRat nx ny =>
    mkPt ((-1 / 2) * (nx : ℝ) + (Real.sqrt 3 / 2) * (ny : ℝ))
         ((Real.sqrt 3 / 2) * (nx : ℝ) + (1 / 2) * (ny : ℝ))

def ivNeg (a : ℚ × ℚ) : ℚ × ℚ := (-a.2, -a.1)

lemma ivNeg_sound {x : ℝ} {a : ℚ × ℚ} (hx : InRatIv x a) : InRatIv (-x) (ivNeg a) := by
  unfold InRatIv ivNeg at *; push_cast; constructor <;> linarith

def vecExprIv : VecExpr → (ℚ × ℚ) × (ℚ × ℚ)
  | .hex m neg =>
    let hv := hexNormIv m
    if neg then (ivNeg hv.1, ivNeg hv.2) else hv
  | .slash negK m neg =>
    let hv := hexNormIv m
    let sc := slantCosQ negK
    let ss := slantSinQ negK
    let xIv := ivAdd (ivScale ss hv.1) (ivScale sc hv.2)
    let yIv := ivSub (ivScale ss hv.2) (ivScale sc hv.1)
    if neg then (ivNeg xIv, ivNeg yIv) else (xIv, yIv)
  | .rat nx ny => ((nx, nx), (ny, ny))
  | .rhoRat nx ny =>
    let xIv := ivAdd ((-1 / 2) * nx, (-1 / 2) * nx) (s3MulIv (ny / 2, ny / 2))
    let yIv := ivAdd (s3MulIv (nx / 2, nx / 2)) ((1 / 2) * ny, (1 / 2) * ny)
    (xIv, yIv)

lemma vecExprIv_sound (ve : VecExpr) :
    InRatIv ((evalVecExpr ve) 0) (vecExprIv ve).1 ∧
    InRatIv ((evalVecExpr ve) 1) (vecExprIv ve).2 := by
  cases ve with
  | hex m neg =>
    rcases hexNormIv_sound m with ⟨h0, h1⟩
    cases neg
    · simpa [evalVecExpr, vecExprIv] using And.intro h0 h1
    · simp only [evalVecExpr, vecExprIv, ↓reduceIte, PiLp.neg_apply]
      exact ⟨ivNeg_sound h0, ivNeg_sound h1⟩
  | slash negK m neg =>
    rcases hexNormIv_sound m with ⟨h0, h1⟩
    have hc0 : (hexNorm m) 0 = cos60 m := by fin_cases m <;> simp [hexNorm, cos60, mkPt]
    have hs0 : (hexNorm m) 1 = sin60 m := by fin_cases m <;> simp [hexNorm, sin60, mkPt]
    rw [hc0] at h0; rw [hs0] at h1
    set kR : ℝ := if negK then -kSlant else kSlant
    have hx_eq : (slashNorm kR m) 0 = (slantSinQ negK : ℝ) * cos60 m + (slantCosQ negK : ℝ) * sin60 m := by
      rw [slantCosQ_eq, slantSinQ_eq]; simp [slashNorm, mkPt, kR]; ring
    have hy_eq : (slashNorm kR m) 1 = (slantSinQ negK : ℝ) * sin60 m - (slantCosQ negK : ℝ) * cos60 m := by
      rw [slantCosQ_eq, slantSinQ_eq]; simp [slashNorm, mkPt, kR]; ring
    have hxIv : InRatIv ((slashNorm kR m) 0)
        (ivAdd (ivScale (slantSinQ negK) (hexNormIv m).1) (ivScale (slantCosQ negK) (hexNormIv m).2)) := by
      rw [hx_eq]; exact ivAdd_sound (ivScale_sound _ h0) (ivScale_sound _ h1)
    have hyIv : InRatIv ((slashNorm kR m) 1)
        (ivSub (ivScale (slantSinQ negK) (hexNormIv m).2) (ivScale (slantCosQ negK) (hexNormIv m).1)) := by
      rw [hy_eq]; exact ivSub_sound (ivScale_sound _ h1) (ivScale_sound _ h0)
    cases neg
    · simpa [evalVecExpr, vecExprIv, kR] using And.intro hxIv hyIv
    · simp only [evalVecExpr, vecExprIv, ↓reduceIte, PiLp.neg_apply]
      exact ⟨ivNeg_sound hxIv, ivNeg_sound hyIv⟩
  | rat nx ny =>
    simp [evalVecExpr, vecExprIv, mkPt, InRatIv]
  | rhoRat nx ny =>
    have h0 : (evalVecExpr (.rhoRat nx ny)) 0 =
        (((-1 / 2) * nx : ℚ) : ℝ) + Real.sqrt 3 * ((ny / 2 : ℚ) : ℝ) := by
      simp [evalVecExpr, mkPt]; ring
    have h1 : (evalVecExpr (.rhoRat nx ny)) 1 =
        Real.sqrt 3 * ((nx / 2 : ℚ) : ℝ) + (((1 / 2) * ny : ℚ) : ℝ) := by
      simp [evalVecExpr, mkPt]; ring
    unfold vecExprIv
    refine ⟨?_, ?_⟩
    · rw [h0]; exact ivAdd_sound ⟨le_rfl, le_rfl⟩ (s3MulIv_sound ⟨le_rfl, le_rfl⟩)
    · rw [h1]; exact ivAdd_sound (s3MulIv_sound ⟨le_rfl, le_rfl⟩) ⟨le_rfl, le_rfl⟩

def ratAbsMaxDiff (a b : ℚ × ℚ) : ℚ :=
  max (|a.1 - b.2|) (|a.2 - b.1|)

lemma abs_sub_le_ratAbsMaxDiff {x y : ℝ} {a b : ℚ × ℚ}
    (hx : InRatIv x a) (hy : InRatIv y b) :
    |x - y| ≤ (ratAbsMaxDiff a b : ℝ) := by
  unfold InRatIv at hx hy
  unfold ratAbsMaxDiff
  rw [Rat.cast_max, Rat.cast_abs, Rat.cast_abs, Rat.cast_sub, Rat.cast_sub, abs_le]
  have h1 : (a.1 : ℝ) - (b.2 : ℝ) ≤ x - y := by linarith
  have h2 : x - y ≤ (a.2 : ℝ) - (b.1 : ℝ) := by linarith
  have m1 : -|(a.1 : ℝ) - (b.2 : ℝ)| ≤ (a.1 : ℝ) - (b.2 : ℝ) := neg_abs_le _
  have m2 : (a.2 : ℝ) - (b.1 : ℝ) ≤ |(a.2 : ℝ) - (b.1 : ℝ)| := le_abs_self _
  have le1 : -max |(a.1 : ℝ) - (b.2 : ℝ)| |(a.2 : ℝ) - (b.1 : ℝ)| ≤ -|(a.1 : ℝ) - (b.2 : ℝ)| :=
    neg_le_neg (le_max_left _ _)
  have le2 : |(a.2 : ℝ) - (b.1 : ℝ)| ≤ max |(a.1 : ℝ) - (b.2 : ℝ)| |(a.2 : ℝ) - (b.1 : ℝ)| :=
    le_max_right _ _
  exact ⟨by linarith, by linarith⟩

def sumWeightedVecIv : List (VecExpr × ℚ) → List ℚ → Option ((ℚ × ℚ) × (ℚ × ℚ) × ℚ)
  | [], [] => some ((0, 0), (0, 0), 0)
  | (ve, ci) :: cs, lam :: lams =>
    if lam < 0 then none
    else
      match sumWeightedVecIv cs lams with
      | none => none
      | some (sx, sy, srhs) =>
        let viv := vecExprIv ve
        some (ivAdd (ivScale lam viv.1) sx, ivAdd (ivScale lam viv.2) sy, lam * ci + srhs)
  | _, _ => none

lemma sumWeightedVecIv_sound {w : Plane} :
    ∀ (cs : List (VecExpr × ℚ)) (lams : List ℚ) (sx sy : ℚ × ℚ) (srhs : ℚ),
      (∀ pair ∈ cs, ⟪w, evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ)) →
      sumWeightedVecIv cs lams = some (sx, sy, srhs) →
      ∃ uSum : Plane,
        InRatIv (uSum 0) sx ∧ InRatIv (uSum 1) sy ∧ ⟪w, uSum⟫ ≤ (srhs : ℝ)
  | [], [], sx, sy, srhs, _, hev => by
    unfold sumWeightedVecIv at hev
    simp only [Option.some.injEq, Prod.mk.injEq] at hev
    rcases hev with ⟨rfl, rfl, rfl⟩
    refine ⟨0, ?_, ?_, by simp⟩ <;> simp [InRatIv]
  | (ve, ci) :: cs, [], _, _, _, _, hev => by unfold sumWeightedVecIv at hev; simp at hev
  | [], _ :: _, _, _, _, _, hev => by unfold sumWeightedVecIv at hev; simp at hev
  | (ve, ci) :: cs, lam :: lams, sx, sy, srhs, hcs, hev => by
    unfold sumWeightedVecIv at hev
    by_cases hneg : lam < 0
    · simp [hneg] at hev
    · simp only [hneg, ↓reduceIte] at hev
      push Not at hneg
      cases hrest : sumWeightedVecIv cs lams with
      | none => simp [hrest] at hev
      | some res =>
        rcases res with ⟨sx', sy', srhs'⟩
        simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl, rfl⟩
        have hhead : ⟪w, evalVecExpr ve⟫ ≤ (ci : ℝ) := hcs (ve, ci) (List.mem_cons_self ..)
        have htail_cs : ∀ pair ∈ cs, ⟪w, evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ) :=
          fun pair hp => hcs pair (List.mem_cons_of_mem _ hp)
        rcases sumWeightedVecIv_sound cs lams sx' sy' srhs' htail_cs hrest with ⟨uRest, hu0, hu1, hu_le⟩
        rcases vecExprIv_sound ve with ⟨hv0, hv1⟩
        refine ⟨(lam : ℝ) • evalVecExpr ve + uRest, ?_, ?_, ?_⟩
        · simpa using ivAdd_sound (ivScale_sound lam hv0) hu0
        · simpa using ivAdd_sound (ivScale_sound lam hv1) hu1
        · rw [inner_add_right, inner_smul_right]
          have hlamR : (0 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hneg
          push_cast
          linarith [mul_le_mul_of_nonneg_left hhead hlamR]

/-- Decidable Dual-Farkas verifier:
- If `diskNormHi = none`, certifies `⟪w, evalVecExpr target⟫ ≤ targetRhs` (or `<` when `strict`).
- If `diskNormHi = some nHi`, certifies `‖evalVecExpr target‖ ≤ nHi` and hence
  `∀ p ∈ K, ⟪p, evalVecExpr target⟫ ≤ targetRhs` (or `<` when `strict`) from `w ∈ K` and `diam(K) ≤ 1`. -/
def verifyFarkasBound (cs : List (VecExpr × ℚ)) (lams : List ℚ)
    (target : VecExpr) (targetRhs : ℚ) (diskNormHi : Option ℚ) (strict : Bool) : Bool :=
  match sumWeightedVecIv cs lams with
  | none => false
  | some (sx, sy, srhs) =>
    let tiv := vecExprIv target
    let err := ratAbsMaxDiff tiv.1 sx + ratAbsMaxDiff tiv.2 sy
    match diskNormHi with
    | none =>
      if strict then decide (srhs + err < targetRhs) else decide (srhs + err ≤ targetRhs)
    | some nHi =>
      let tsq := ivAdd (ivSq tiv.1) (ivSq tiv.2)
      let normOk := (0 ≤ nHi) && (tsq.2 ≤ nHi * nHi)
      normOk && (if strict then decide (nHi + srhs + err < targetRhs) else decide (nHi + srhs + err ≤ targetRhs))

theorem verifyFarkasPoint_sound {w : Plane} (hw_box : |w 0| ≤ 1 ∧ |w 1| ≤ 1)
    (cs : List (VecExpr × ℚ)) (hcs : ∀ pair ∈ cs, ⟪w, evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ))
    (lams : List ℚ) (target : VecExpr) (targetRhs : ℚ) (strict : Bool)
    (hok : verifyFarkasBound cs lams target targetRhs none strict = true) :
    if strict then ⟪w, evalVecExpr target⟫ < (targetRhs : ℝ)
    else ⟪w, evalVecExpr target⟫ ≤ (targetRhs : ℝ) := by
  unfold verifyFarkasBound at hok
  cases hsum : sumWeightedVecIv cs lams with
  | none => simp [hsum] at hok
  | some res =>
    rcases res with ⟨sx, sy, srhs⟩
    simp only [hsum] at hok
    rcases sumWeightedVecIv_sound cs lams sx sy srhs hcs hsum with ⟨uSum, hu0, hu1, hu_le⟩
    rcases vecExprIv_sound target with ⟨ht0, ht1⟩
    set v := evalVecExpr target
    have herr0 := abs_sub_le_ratAbsMaxDiff ht0 hu0
    have herr1 := abs_sub_le_ratAbsMaxDiff ht1 hu1
    have hdiff : ⟪w, v⟫ - ⟪w, uSum⟫ ≤
        (ratAbsMaxDiff (vecExprIv target).1 sx : ℝ) + (ratAbsMaxDiff (vecExprIv target).2 sy : ℝ) := by
      rw [← inner_sub_right, inner_eq_coords]
      have h0 : w 0 * (v - uSum) 0 ≤ |w 0| * |v 0 - uSum 0| := by
        simpa [abs_mul] using le_abs_self (w 0 * (v 0 - uSum 0))
      have h1 : w 1 * (v - uSum) 1 ≤ |w 1| * |v 1 - uSum 1| := by
        simpa [abs_mul] using le_abs_self (w 1 * (v 1 - uSum 1))
      have m0 : |w 0| * |v 0 - uSum 0| ≤ 1 * (ratAbsMaxDiff (vecExprIv target).1 sx : ℝ) :=
        mul_le_mul hw_box.1 herr0 (abs_nonneg _) zero_le_one
      have m1 : |w 1| * |v 1 - uSum 1| ≤ 1 * (ratAbsMaxDiff (vecExprIv target).2 sy : ℝ) :=
        mul_le_mul hw_box.2 herr1 (abs_nonneg _) zero_le_one
      linarith
    cases strict
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok ⊢
      have hokR : ((srhs + (ratAbsMaxDiff (vecExprIv target).1 sx + ratAbsMaxDiff (vecExprIv target).2 sy) : ℚ) : ℝ) ≤ (targetRhs : ℝ) := by
        exact_mod_cast hok
      push_cast at hokR; linarith
    · simp only [↓reduceIte, decide_eq_true_eq] at hok ⊢
      have hokR : ((srhs + (ratAbsMaxDiff (vecExprIv target).1 sx + ratAbsMaxDiff (vecExprIv target).2 sy) : ℚ) : ℝ) < (targetRhs : ℝ) := by
        exact_mod_cast hok
      push_cast at hokR; linarith

theorem verifyFarkasDisk_sound {K : Set Plane} (hK_diam : IsDiameterAtMostOne K)
    {w : Plane} (hw : w ∈ K) (hw_box : |w 0| ≤ 1 ∧ |w 1| ≤ 1)
    (cs : List (VecExpr × ℚ)) (hcs : ∀ pair ∈ cs, ⟪w, evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ))
    (lams : List ℚ) (target : VecExpr) (targetRhs nHi : ℚ) (strict : Bool)
    (hok : verifyFarkasBound cs lams target targetRhs (some nHi) strict = true) :
    ∀ p ∈ K,
      if strict then ⟪p, evalVecExpr target⟫ < (targetRhs : ℝ)
      else ⟪p, evalVecExpr target⟫ ≤ (targetRhs : ℝ) := by
  unfold verifyFarkasBound at hok
  cases hsum : sumWeightedVecIv cs lams with
  | none => simp [hsum] at hok
  | some res =>
    rcases res with ⟨sx, sy, srhs⟩
    simp only [hsum, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨hnHi0, htsq⟩, hcmp⟩
    rcases sumWeightedVecIv_sound cs lams sx sy srhs hcs hsum with ⟨uSum, hu0, hu1, hu_le⟩
    rcases vecExprIv_sound target with ⟨ht0, ht1⟩
    set v := evalVecExpr target
    have hv_norm : ‖v‖ ≤ (nHi : ℝ) := by
      have hnHiR : (0 : ℝ) ≤ (nHi : ℝ) := by exact_mod_cast hnHi0
      rw [← sq_le_sq₀ (norm_nonneg v) hnHiR, norm_sq_eq_coords]
      have hsq_iv := ivAdd_sound (ivSq_sound ht0) (ivSq_sound ht1)
      have htsqR : ((ivAdd (ivSq (vecExprIv target).1) (ivSq (vecExprIv target).2)).2 : ℝ) ≤ ((nHi * nHi : ℚ) : ℝ) := by
        exact_mod_cast htsq
      push_cast at htsqR
      linarith [hsq_iv.2]
    have herr0 := abs_sub_le_ratAbsMaxDiff ht0 hu0
    have herr1 := abs_sub_le_ratAbsMaxDiff ht1 hu1
    have hdiff_w : ⟪w, v⟫ - ⟪w, uSum⟫ ≤
        (ratAbsMaxDiff (vecExprIv target).1 sx : ℝ) + (ratAbsMaxDiff (vecExprIv target).2 sy : ℝ) := by
      rw [← inner_sub_right, inner_eq_coords]
      have h0 : w 0 * (v - uSum) 0 ≤ |w 0| * |v 0 - uSum 0| := by
        simpa [abs_mul] using le_abs_self (w 0 * (v 0 - uSum 0))
      have h1 : w 1 * (v - uSum) 1 ≤ |w 1| * |v 1 - uSum 1| := by
        simpa [abs_mul] using le_abs_self (w 1 * (v 1 - uSum 1))
      have m0 : |w 0| * |v 0 - uSum 0| ≤ 1 * (ratAbsMaxDiff (vecExprIv target).1 sx : ℝ) :=
        mul_le_mul hw_box.1 herr0 (abs_nonneg _) zero_le_one
      have m1 : |w 1| * |v 1 - uSum 1| ≤ 1 * (ratAbsMaxDiff (vecExprIv target).2 sy : ℝ) :=
        mul_le_mul hw_box.2 herr1 (abs_nonneg _) zero_le_one
      linarith
    intro p hp
    have hdist : ‖p - w‖ ≤ 1 := by rw [← dist_eq_norm]; exact hK_diam p hp w hw
    have hpw : ⟪p, v⟫ - ⟪w, v⟫ ≤ (nHi : ℝ) := by
      rw [← inner_sub_left]
      calc ⟪p - w, v⟫ ≤ ‖p - w‖ * ‖v‖ := real_inner_le_norm _ _
        _ ≤ 1 * (nHi : ℝ) := mul_le_mul hdist hv_norm (norm_nonneg _) zero_le_one
        _ = (nHi : ℝ) := one_mul _
    cases strict
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcmp ⊢
      have hokR : ((nHi + srhs + (ratAbsMaxDiff (vecExprIv target).1 sx + ratAbsMaxDiff (vecExprIv target).2 sy) : ℚ) : ℝ) ≤ (targetRhs : ℝ) := by
        exact_mod_cast hcmp
      push_cast at hokR; linarith
    · simp only [↓reduceIte, decide_eq_true_eq] at hcmp ⊢
      have hokR : ((nHi + srhs + (ratAbsMaxDiff (vecExprIv target).1 sx + ratAbsMaxDiff (vecExprIv target).2 sy) : ℚ) : ℝ) < (targetRhs : ℝ) := by
        exact_mod_cast hcmp
      push_cast at hokR; linarith

/-! ## Ray-Crossing Chain Witness Checker -/

private lemma exists_sector_in_wedge :
    ∀ (verts : List (ℚ × ℚ)) (a0 : ℚ × ℚ) (p : Plane),
      verts ≠ [] →
      0 ≤ det2 ((a0.1 : ℝ), (a0.2 : ℝ)) (p 0, p 1) →
      (∀ u v, List.IsInfix [u, v] (a0 :: verts) → (0 : ℚ) < ratDet2 u v) →
      0 ≤ det2 (p 0, p 1) (((verts.getLast?).getD a0).1, ((verts.getLast?).getD a0).2) →
      ∃ (u v : ℚ × ℚ), List.IsInfix [u, v] (a0 :: verts) ∧
        0 ≤ det2 ((u.1 : ℝ), (u.2 : ℝ)) (p 0, p 1) ∧
        0 ≤ det2 (p 0, p 1) ((v.1 : ℝ), (v.2 : ℝ))
  | [], _, _, hne, _, _, _ => False.elim (hne rfl)
  | [b0], a0, p, _, ha0, _, hb0 => by
    simp only [List.getLast?_singleton, Option.getD_some] at hb0
    exact ⟨a0, b0, ⟨[], [], rfl⟩, ha0, hb0⟩
  | b0 :: b1 :: rest, a0, p, _, ha0, hpos, hlast => by
    by_cases hpb0 : 0 ≤ det2 (p 0, p 1) ((b0.1 : ℝ), (b0.2 : ℝ))
    · exact ⟨a0, b0, ⟨[], b1 :: rest, rfl⟩, ha0, hpb0⟩
    · push Not at hpb0
      have hb0p : 0 ≤ det2 ((b0.1 : ℝ), (b0.2 : ℝ)) (p 0, p 1) := by
        unfold det2 at hpb0 ⊢; linarith
      have hpos' : ∀ u v, List.IsInfix [u, v] (b0 :: b1 :: rest) → (0 : ℚ) < ratDet2 u v := by
        intro u v ⟨l, r, heq⟩
        exact hpos u v ⟨a0 :: l, r, by simp [heq]⟩
      have hlast' : 0 ≤ det2 (p 0, p 1) ((((b1 :: rest).getLast?).getD b0).1, (((b1 :: rest).getLast?).getD b0).2) := by
        have hgl : (b0 :: b1 :: rest).getLast? = (b1 :: rest).getLast? := rfl
        rw [hgl] at hlast
        cases hEq : (b1 :: rest).getLast? with
        | none => simp at hEq
        | some lst => simpa [hEq] using hlast
      rcases exists_sector_in_wedge (b1 :: rest) b0 p (List.cons_ne_nil _ _) hb0p hpos' hlast'
        with ⟨u, v, ⟨l, r, heq⟩, hu, hv⟩
      exact ⟨u, v, ⟨a0 :: l, r, by simp [heq]⟩, hu, hv⟩

/-- Decidable convex chain crossing checker certifying that any convex set `K` containing `0`,
contained in `[-1, 1]^2 ∩ polyOfHalfPlanes commonPlanes`, and failing `newPlanes` intersects one of
the consecutive segments of `chainVerts`. -/
def verifyChainCrossing (commonPlanes newPlanes : List RatHalfPlane)
    (chainVerts : List (ℚ × ℚ))
    (leftWits rightWits : List (Nat × ℚ × ℚ)) : Bool :=
  match chainVerts, chainVerts.getLast? with
  | a0 :: vTail, some bLast =>
    if !(vTail.length == newPlanes.length && leftWits.length == newPlanes.length &&
         rightWits.length == newPlanes.length) then false
    else
      let pairs := List.zip (a0 :: vTail) vTail
      let pairsOk := (List.zip pairs newPlanes).all fun ((u, v), h) =>
        (0 < ratDet2 u v) && (0 < h.rhs)
      let allVertsOk := newPlanes.all fun h =>
        chainVerts.all fun v => h.nx * v.1 + h.ny * v.2 ≤ h.rhs
      let leftOk := (List.zip newPlanes leftWits).all fun (hk, (cIdx, α, β)) =>
        match commonPlanes[cIdx]? with
        | none => false
        | some hc =>
          verifyFarkasBound [(.rat (-hk.nx) (-hk.ny), -hk.rhs), (.rat hc.nx hc.ny, hc.rhs)]
            [α, β] (.rat a0.2 (-a0.1)) 0 none false
      let rightOk := (List.zip newPlanes rightWits).all fun (hk, (cIdx, α, β)) =>
        match commonPlanes[cIdx]? with
        | none => false
        | some hc =>
          verifyFarkasBound [(.rat (-hk.nx) (-hk.ny), -hk.rhs), (.rat hc.nx hc.ny, hc.rhs)]
            [α, β] (.rat (-bLast.2) bLast.1) 0 none false
      pairsOk && allVertsOk && leftOk && rightOk
  | _, _ => false

theorem verifyChainCrossing_sound
    {K : Set Plane} (hconv : Convex ℝ K) (h0 : (0 : Plane) ∈ K)
    (hK_box : ∀ p ∈ K, |p 0| ≤ 1 ∧ |p 1| ≤ 1)
    {commonPlanes newPlanes : List RatHalfPlane}
    (hcommon : K ⊆ polyOfHalfPlanes commonPlanes)
    (hnot : ¬ (K ⊆ polyOfHalfPlanes (commonPlanes ++ newPlanes)))
    {chainVerts : List (ℚ × ℚ)} {leftWits rightWits : List (Nat × ℚ × ℚ)}
    (hok : verifyChainCrossing commonPlanes newPlanes chainVerts leftWits rightWits = true) :
    ∃ (u v : ℚ × ℚ),
      (u, v) ∈ List.zip chainVerts chainVerts.tail ∧
      ∃ t ∈ Icc (0 : ℝ) 1,
        (1 - t) • mkPt (u.1 : ℝ) (u.2 : ℝ) + t • mkPt (v.1 : ℝ) (v.2 : ℝ) ∈ K := by
  unfold verifyChainCrossing at hok
  cases hcv : chainVerts with
  | nil => simp [hcv] at hok
  | cons a0 vTail =>
    cases hgl : (a0 :: vTail).getLast? with
    | none => simp [hcv, hgl] at hok
    | some bLast =>
      simp only [hcv, hgl] at hok
      by_cases hlen : (vTail.length == newPlanes.length && leftWits.length == newPlanes.length &&
          rightWits.length == newPlanes.length) = true
      · simp only [hlen, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
        rcases hok with ⟨⟨⟨hpairsOk, hallVertsOk⟩, hleftOk⟩, hrightOk⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hlen
        rcases hlen with ⟨⟨hlen_v, hlen_l⟩, hlen_r⟩
        -- Extract violating point `p ∈ K` and `hk ∈ newPlanes` with `evalHalfPlane hk p > hk.rhs`:
        have hex_fail : ∃ p ∈ K, ∃ hk ∈ newPlanes, (hk.rhs : ℝ) < evalHalfPlane hk p := by
          by_contra hall
          push Not at hall
          apply hnot
          intro p hp h hh
          rw [List.mem_append] at hh
          rcases hh with hc | hn
          · exact hcommon hp h hc
          · exact hall p hp h hn
        rcases hex_fail with ⟨p, hpK, hk, hhk_mem, hhk_gt⟩
        have hvTail_ne : vTail ≠ [] := by
          intro hnil; rw [hnil] at hlen_v; cases newPlanes with
          | nil => simp at hhk_mem
          | cons _ _ => simp at hlen_v
        -- Prove `0 < hk.rhs`, `det2 a0 p ≥ 0`, `det2 p bLast ≥ 0`:
        rcases List.mem_iff_getElem.mp hhk_mem with ⟨kIdx, hkIdx_lt, hhk_eq⟩
        have hrhs_pos : (0 : ℝ) < (hk.rhs : ℝ) := by
          rw [List.all_eq_true] at hpairsOk
          have hlen_pairs : (List.zip (a0 :: vTail) vTail).length = newPlanes.length := by
            simp [hlen_v]
          have hmem_z : ((List.zip (a0 :: vTail) vTail)[kIdx]'(by omega), hk) ∈
              List.zip (List.zip (a0 :: vTail) vTail) newPlanes := by
            rw [List.mem_iff_getElem]
            exact ⟨kIdx, by simp [hlen_pairs, hkIdx_lt], by simp [hhk_eq]⟩
          have hp_k := hpairsOk _ hmem_z
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_k
          exact_mod_cast hp_k.2
        have ha0_det : 0 ≤ det2 ((a0.1 : ℝ), (a0.2 : ℝ)) (p 0, p 1) := by
          rw [List.all_eq_true] at hleftOk
          have hmem_l : (hk, leftWits[kIdx]'(by omega)) ∈ List.zip newPlanes leftWits := by
            rw [List.mem_iff_getElem]
            exact ⟨kIdx, by simp [hlen_l, hkIdx_lt], by simp [hhk_eq]⟩
          have hl_k := hleftOk _ hmem_l
          rcases hw_eq : leftWits[kIdx]'(by omega) with ⟨cIdx, α, β⟩
          rw [hw_eq] at hl_k
          dsimp only at hl_k
          cases hc_eq : commonPlanes[cIdx]? with
          | none => simp [hc_eq] at hl_k
          | some hc =>
            simp only [hc_eq] at hl_k
            have hhc_mem : hc ∈ commonPlanes := List.mem_of_getElem? hc_eq
            have hcs_p : ∀ pair ∈ [(.rat (-hk.nx) (-hk.ny), -hk.rhs), (.rat hc.nx hc.ny, hc.rhs)],
                ⟪p, evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ) := by
              intro pair hpair; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
              rcases hpair with rfl | rfl
              · rw [inner_eq_coords]; simp [evalVecExpr, mkPt]; unfold evalHalfPlane at hhk_gt; linarith
              · rw [inner_eq_coords]; simp [evalVecExpr, mkPt]
                have := hcommon hpK hc hhc_mem; unfold evalHalfPlane at this; linarith
            have hfp := verifyFarkasPoint_sound (hK_box p hpK) _ hcs_p [α, β] (.rat a0.2 (-a0.1)) 0 false hl_k
            simp only [Bool.false_eq_true, ↓reduceIte] at hfp
            rw [inner_eq_coords] at hfp; simp [evalVecExpr, mkPt] at hfp
            unfold det2; linarith
        have hbLast_det : 0 ≤ det2 (p 0, p 1) ((bLast.1 : ℝ), (bLast.2 : ℝ)) := by
          rw [List.all_eq_true] at hrightOk
          have hmem_r : (hk, rightWits[kIdx]'(by omega)) ∈ List.zip newPlanes rightWits := by
            rw [List.mem_iff_getElem]
            exact ⟨kIdx, by simp [hlen_r, hkIdx_lt], by simp [hhk_eq]⟩
          have hr_k := hrightOk _ hmem_r
          rcases hw_eq : rightWits[kIdx]'(by omega) with ⟨cIdx, α, β⟩
          rw [hw_eq] at hr_k
          dsimp only at hr_k
          cases hc_eq : commonPlanes[cIdx]? with
          | none => simp [hc_eq] at hr_k
          | some hc =>
            simp only [hc_eq] at hr_k
            have hhc_mem : hc ∈ commonPlanes := List.mem_of_getElem? hc_eq
            have hcs_p : ∀ pair ∈ [(.rat (-hk.nx) (-hk.ny), -hk.rhs), (.rat hc.nx hc.ny, hc.rhs)],
                ⟪p, evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ) := by
              intro pair hpair; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
              rcases hpair with rfl | rfl
              · rw [inner_eq_coords]; simp [evalVecExpr, mkPt]; unfold evalHalfPlane at hhk_gt; linarith
              · rw [inner_eq_coords]; simp [evalVecExpr, mkPt]
                have := hcommon hpK hc hhc_mem; unfold evalHalfPlane at this; linarith
            have hfp := verifyFarkasPoint_sound (hK_box p hpK) _ hcs_p [α, β] (.rat (-bLast.2) bLast.1) 0 false hr_k
            simp only [Bool.false_eq_true, ↓reduceIte] at hfp
            rw [inner_eq_coords] at hfp; simp [evalVecExpr, mkPt] at hfp
            unfold det2; linarith
        -- Every consecutive pair `[u, v]` in `a0 :: vTail` has `0 < ratDet2 u v`:
        have hAdjacent_mem_zip : ∀ {u v : ℚ × ℚ},
            List.IsInfix [u, v] (a0 :: vTail) ↔ (u, v) ∈ List.zip (a0 :: vTail) vTail := by
          intro u v
          constructor
          · rintro ⟨l, r, heq⟩
            have hidx : l.length < vTail.length := by
              have hl := congrArg List.length heq
              simp at hl; omega
            rw [List.mem_iff_getElem]
            refine ⟨l.length, by simp [hidx], ?_⟩
            have h1 : (a0 :: vTail)[l.length]'(by simp; omega) = u := by
              have hget : (a0 :: vTail)[l.length]? = some u := by
                rw [← heq, List.append_assoc, List.getElem?_append_right (le_rfl), Nat.sub_self]
                rfl
              rw [List.getElem?_eq_getElem (by simp; omega)] at hget
              exact Option.some.inj hget
            have h2 : vTail[l.length]'hidx = v := by
              have hget : (a0 :: vTail)[l.length + 1]? = some v := by
                have hsplit : l ++ [u, v] ++ r = (l ++ [u]) ++ (v :: r) := by simp
                rw [← heq, hsplit]
                have hlen_lu : (l ++ [u]).length = l.length + 1 := by simp
                rw [← hlen_lu, List.getElem?_append_right (le_rfl), Nat.sub_self]
                rfl
              rw [List.getElem?_eq_getElem (by simp; omega)] at hget
              exact Option.some.inj hget
            simp [h1, h2]
          · rw [List.mem_iff_getElem]
            rintro ⟨i, hi, heq⟩
            simp only [List.length_zip, List.length_cons, Nat.min_eq_right (Nat.le_succ _)] at hi
            simp only [List.getElem_zip, Prod.mk.injEq] at heq
            rcases heq with ⟨hu_eq, hv_eq⟩
            refine ⟨(a0 :: vTail).take i, vTail.drop (i + 1), ?_⟩
            have hsplit1 : (a0 :: vTail).take i ++ [(a0 :: vTail)[i]'(by simp; omega), (a0 :: vTail)[i + 1]'(by simp; omega)] ++ (a0 :: vTail).drop (i + 2) = a0 :: vTail := by
              have h1 := List.take_append_drop i (a0 :: vTail)
              have h2 : (a0 :: vTail).drop i = (a0 :: vTail)[i]'(by simp; omega) :: ((a0 :: vTail).drop (i + 1)) :=
                List.drop_eq_getElem_cons (by simp; omega)
              have h3 : (a0 :: vTail).drop (i + 1) = (a0 :: vTail)[i + 1]'(by simp; omega) :: ((a0 :: vTail).drop (i + 2)) :=
                List.drop_eq_getElem_cons (by simp; omega)
              rw [h2, h3] at h1; simpa using h1
            have hdrop_eq : (a0 :: vTail).drop (i + 2) = vTail.drop (i + 1) := rfl
            have hi1_eq : (a0 :: vTail)[i + 1]'(by simp; omega) = vTail[i]'hi := rfl
            rw [← hu_eq, ← hv_eq, ← hi1_eq, ← hdrop_eq]; exact hsplit1
        have hpos_infix : ∀ u v, List.IsInfix [u, v] (a0 :: vTail) → (0 : ℚ) < ratDet2 u v := by
          intro u v hinf
          have hmz := hAdjacent_mem_zip.mp hinf
          rw [List.mem_iff_getElem] at hmz
          rcases hmz with ⟨idx, hidx, hp_eq⟩
          rw [List.all_eq_true] at hpairsOk
          have hlen_pairs : (List.zip (a0 :: vTail) vTail).length = newPlanes.length := by simp [hlen_v]
          have hmz2 : ((u, v), newPlanes[idx]'(by omega)) ∈ List.zip (List.zip (a0 :: vTail) vTail) newPlanes := by
            rw [List.mem_iff_getElem]
            exact ⟨idx, by simp [hlen_pairs]; omega, by simp [hp_eq]⟩
          have hp_idx := hpairsOk _ hmz2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_idx
          exact hp_idx.1
        have hgl_tail : (vTail.getLast?).getD a0 = bLast := by
          cases vTail with
          | nil => exact False.elim (hvTail_ne rfl)
          | cons v0 vs =>
            have : (a0 :: v0 :: vs).getLast? = (v0 :: vs).getLast? := rfl
            rw [this] at hgl; simp [hgl]
        have hbLast_det' : 0 ≤ det2 (p 0, p 1) (((vTail.getLast?).getD a0).1, ((vTail.getLast?).getD a0).2) := by
          rwa [hgl_tail]
        rcases exists_sector_in_wedge vTail a0 p hvTail_ne ha0_det hpos_infix hbLast_det'
          with ⟨u, v, hinf_uv, hdet_up, hdet_pv⟩
        have huv_zip : (u, v) ∈ List.zip (a0 :: vTail) vTail := hAdjacent_mem_zip.mp hinf_uv
        have huv_det_pos : (0 : ℝ) < det2 ((u.1 : ℝ), (u.2 : ℝ)) ((v.1 : ℝ), (v.2 : ℝ)) := by
          rw [← cast_ratDet2]; exact_mod_cast (hpos_infix u v hinf_uv)
        -- Express `p = α • U + β • V` with `α, β ≥ 0` and `α + β > 1`:
        set D : ℝ := det2 ((u.1 : ℝ), (u.2 : ℝ)) ((v.1 : ℝ), (v.2 : ℝ))
        set α : ℝ := det2 (p 0, p 1) ((v.1 : ℝ), (v.2 : ℝ)) / D
        set β : ℝ := det2 ((u.1 : ℝ), (u.2 : ℝ)) (p 0, p 1) / D
        have hα0 : 0 ≤ α := div_nonneg hdet_pv huv_det_pos.le
        have hβ0 : 0 ≤ β := div_nonneg hdet_up huv_det_pos.le
        have hD_ne : D ≠ 0 := ne_of_gt huv_det_pos
        have hp0_cramer : p 0 = α * (u.1 : ℝ) + β * (v.1 : ℝ) := by
          dsimp only [α, β]; field_simp [hD_ne]; dsimp [D, det2]; ring
        have hp1_cramer : p 1 = α * (u.2 : ℝ) + β * (v.2 : ℝ) := by
          dsimp only [α, β]; field_simp [hD_ne]; dsimp [D, det2]; ring
        -- Both `u` and `v` belong to `a0 :: vTail`, so `evalHalfPlane hk U ≤ hk.rhs` and `evalHalfPlane hk V ≤ hk.rhs`:
        have huv_mem : u ∈ a0 :: vTail ∧ v ∈ a0 :: vTail := by
          rcases hinf_uv with ⟨l, r, heq⟩
          rw [← heq]
          exact ⟨by simp, by simp⟩
        rw [List.all_eq_true] at hallVertsOk
        have hhk_all := hallVertsOk hk hhk_mem
        rw [List.all_eq_true] at hhk_all
        have hu_hk : (hk.nx : ℝ) * (u.1 : ℝ) + (hk.ny : ℝ) * (u.2 : ℝ) ≤ (hk.rhs : ℝ) := by
          have := hhk_all u huv_mem.1; simp only [decide_eq_true_eq] at this; exact_mod_cast this
        have hv_hk : (hk.nx : ℝ) * (v.1 : ℝ) + (hk.ny : ℝ) * (v.2 : ℝ) ≤ (hk.rhs : ℝ) := by
          have := hhk_all v huv_mem.2; simp only [decide_eq_true_eq] at this; exact_mod_cast this
        have hsum_gt1 : 1 < α + β := by
          have heval_p : evalHalfPlane hk p =
              α * ((hk.nx : ℝ) * (u.1 : ℝ) + (hk.ny : ℝ) * (u.2 : ℝ)) +
              β * ((hk.nx : ℝ) * (v.1 : ℝ) + (hk.ny : ℝ) * (v.2 : ℝ)) := by
            unfold evalHalfPlane; rw [hp0_cramer, hp1_cramer]; ring
          have hle_sum : evalHalfPlane hk p ≤ (α + β) * (hk.rhs : ℝ) := by
            rw [heval_p]
            linarith [mul_le_mul_of_nonneg_left hu_hk hα0, mul_le_mul_of_nonneg_left hv_hk hβ0]
          have hlt_rhs : (1 : ℝ) * (hk.rhs : ℝ) < (α + β) * (hk.rhs : ℝ) := by linarith
          exact lt_of_mul_lt_mul_right hlt_rhs hrhs_pos.le
        have hsum_pos : 0 < α + β := by linarith
        let s : ℝ := 1 / (α + β)
        have hs0 : 0 ≤ s := by dsimp [s]; positivity
        have hs1 : s ≤ 1 := by dsimp [s]; exact (div_le_one hsum_pos).mpr hsum_gt1.le
        let t : ℝ := β / (α + β)
        have ht_mem : t ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hβ0 hsum_pos.le, (div_le_one hsum_pos).mpr (by linarith)⟩
        have hq_mem : s • p ∈ K := by
          have hconv_pt := hconv h0 hpK (a := 1 - s) (b := s) (by linarith) hs0 (by ring)
          simpa using hconv_pt
        have hq_eq : (1 - t) • mkPt (u.1 : ℝ) (u.2 : ℝ) + t • mkPt (v.1 : ℝ) (v.2 : ℝ) = s • p := by
          have h1t : 1 - t = α / (α + β) := by dsimp [t]; field_simp [ne_of_gt hsum_pos]; ring
          apply mkPt_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one]
          · rw [h1t, hp0_cramer]; dsimp [t, s]; field_simp [ne_of_gt hsum_pos]
          · rw [h1t, hp1_cramer]; dsimp [t, s]; field_simp [ne_of_gt hsum_pos]
        exact ⟨u, v, huv_zip, t, ht_mem, hq_eq.symm ▸ hq_mem⟩
      · have hf : (vTail.length == newPlanes.length && leftWits.length == newPlanes.length &&
            rightWits.length == newPlanes.length) = false := Bool.eq_false_iff.mpr hlen
        simp [hf] at hok

/-! ## Symmetric Diagonal Tree Verifier (`σ 3 ≤ σ 0`) -/

/-- Recursive branch-and-bound verifier identical to `verifyCertNode`, except `applyOneRule b (3, 0, 1, -1, 0)`
is applied before `contractWithSteps` when `useSym = true`. -/
def verifyCertNodeOptSym {α : Type}
    (useSym : Bool)
    (segs : Fin 8 → SegSpec)
    (basePlanes : Array (ℤ × ℤ × ℤ))
    (leafOk : Box5 → Array (ℤ × ℤ × ℤ) → α → Bool)
    (b : Box5) (activePlanes : Array (ℤ × ℤ × ℤ))
    (node : CertNode α) : Bool :=
  let bPre : Option Box5 := if useSym then applyOneRule b (3, 0, 1, -1, 0) else some b
  let contractOpt : List RuleWitness → Option Box5 := fun steps =>
    match bPre with
    | none => none
    | some b1 =>
      match contractWithSteps segs basePlanes activePlanes b1 steps with
      | none => none
      | some b2 => if useSym then applyOneRule b2 (3, 0, 1, -1, 0) else some b2
  match node with
  | .empty steps =>
    match contractOpt steps with
    | none => true
    | some _ => false
  | .leaf steps cert =>
    match contractOpt steps with
    | none => true
    | some b' => leafOk b' activePlanes cert
  | .splitVar steps j left right =>
    match contractOpt steps with
    | none => true
    | some b' =>
      let a := (b' j).1
      let hi := (b' j).2
      let mid := floorDiv (a + hi) 2
      (a < mid) && (mid < hi) &&
      verifyCertNodeOptSym useSym segs basePlanes leafOk (Function.update b' j (a, mid)) activePlanes left &&
      verifyCertNodeOptSym useSym segs basePlanes leafOk (Function.update b' j (mid, hi)) activePlanes right
  | .splitPlane steps ux uy N M left right =>
    match contractOpt steps with
    | none => true
    | some b' =>
      let limit := gridS * N
      (0 ≤ N) && (ux * ux + uy * uy ≤ N * N) && (0 < M) && (M < limit) &&
      verifyCertNodeOptSym useSym segs basePlanes leafOk b' (activePlanes.push (ux, uy, M)) left &&
      verifyCertNodeOptSym useSym segs basePlanes leafOk b' (activePlanes.push (-ux, -uy, limit - M)) right

theorem verifyCertNodeOptSym_sound {α : Type} {GoalProp : Prop}
    {useSym : Bool}
    {segs : Fin 8 → SegSpec} {K : Set Plane} (hK : IsConstantWidthOne K)
    {σ : Fin 5 → ℝ} {w : Fin 8 → Plane} (hsys : ValidContactSystem segs K σ w)
    (hsym : useSym = true → σ 3 ≤ σ 0)
    {basePlanes : Array (ℤ × ℤ × ℤ)}
    (hbase : ∀ p ∈ basePlanes.toList, ValidIntPlane K p.1 p.2.1 p.2.2)
    {leafOk : Box5 → Array (ℤ × ℤ × ℤ) → α → Bool}
    (hleaf_sound : ∀ (b' : Box5) (act : Array (ℤ × ℤ × ℤ)) (c : α),
      InBox5 σ b' →
      (∀ p ∈ act.toList, ValidIntPlane K p.1 p.2.1 p.2.2) →
      leafOk b' act c = true → GoalProp)
    (node : CertNode α) (b : Box5) (hb : InBox5 σ b)
    (activePlanes : Array (ℤ × ℤ × ℤ))
    (hact : ∀ p ∈ activePlanes.toList, ValidIntPlane K p.1 p.2.1 p.2.2)
    (hok : verifyCertNodeOptSym useSym segs basePlanes leafOk b activePlanes node = true) :
    GoalProp := by
  have hcontract_sound : ∀ (b0 : Box5) (hb0 : InBox5 σ b0) (act : Array (ℤ × ℤ × ℤ))
      (hact0 : ∀ p ∈ act.toList, ValidIntPlane K p.1 p.2.1 p.2.2) (steps : List RuleWitness),
      ∃ bFinal : Box5,
        (match (if useSym then applyOneRule b0 (3, 0, 1, -1, 0) else some b0) with
         | none => none
         | some b1 =>
           match contractWithSteps segs basePlanes act b1 steps with
           | none => none
           | some b2 => if useSym then applyOneRule b2 (3, 0, 1, -1, 0) else some b2) = some bFinal ∧
        InBox5 σ bFinal := by
    intro b0 hb0 act hact0 steps
    cases hsym_b : useSym
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases contractWithSteps_sound hK.diam_le_one hsys hbase hact0 b0 hb0 steps with ⟨b2, hc2, hb2⟩
      exact ⟨b2, by simp [hc2], hb2⟩
    · simp only [↓reduceIte]
      have hineq : ((1 : ℤ) : ℝ) * σ 3 + ((-1 : ℤ) : ℝ) * σ 0 ≤ ((0 : ℤ) : ℝ) := by
        have := hsym hsym_b; push_cast; linarith
      rcases applyOneRule_sound hb0 3 0 1 (-1) 0 hineq with ⟨b1, happ1, hb1⟩
      rw [happ1]; dsimp only
      rcases contractWithSteps_sound hK.diam_le_one hsys hbase hact0 b1 hb1 steps with ⟨b2, hc2, hb2⟩
      rw [hc2]; dsimp only
      exact applyOneRule_sound hb2 3 0 1 (-1) 0 hineq
  induction node generalizing b activePlanes with
  | empty steps =>
    unfold verifyCertNodeOptSym at hok
    rcases hcontract_sound b hb activePlanes hact steps with ⟨b', hEq, _⟩
    dsimp only at hok; rw [hEq] at hok; simp at hok
  | leaf steps cert =>
    unfold verifyCertNodeOptSym at hok
    rcases hcontract_sound b hb activePlanes hact steps with ⟨b', hEq, hb'⟩
    dsimp only at hok; rw [hEq] at hok
    exact hleaf_sound b' activePlanes cert hb' hact hok
  | splitVar steps j left right ihL ihR =>
    unfold verifyCertNodeOptSym at hok
    rcases hcontract_sound b hb activePlanes hact steps with ⟨b', hEq, hb'⟩
    dsimp only at hok; rw [hEq] at hok; dsimp only at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨_, _⟩, hokL⟩, hokR⟩
    set a := (b' j).1; set hi := (b' j).2; set mid := floorDiv (a + hi) 2
    by_cases hle : σ j ≤ (mid : ℝ)
    · refine ihL (Function.update b' j (a, mid)) ?_ activePlanes hact hokL
      intro k; by_cases hkj : k = j
      · subst hkj; rw [Function.update_self]; exact ⟨(hb' k).1, hle⟩
      · rw [Function.update_of_ne hkj]; exact hb' k
    · push Not at hle
      refine ihR (Function.update b' j (mid, hi)) ?_ activePlanes hact hokR
      intro k; by_cases hkj : k = j
      · subst hkj; rw [Function.update_self]; exact ⟨hle.le, (hb' k).2⟩
      · rw [Function.update_of_ne hkj]; exact hb' k
  | splitPlane steps ux uy N M left right ihL ihR =>
    unfold verifyCertNodeOptSym at hok
    rcases hcontract_sound b hb activePlanes hact steps with ⟨b', hEq, hb'⟩
    dsimp only at hok; rw [hEq] at hok; dsimp only at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨hN0, hNsq⟩, _⟩, _⟩, hokL⟩, hokR⟩
    rcases validIntPlane_dichotomy hK ux uy N M hN0 hNsq with hpl1 | hpl2
    · refine ihL b' hb' (activePlanes.push (ux, uy, M)) ?_ hokL
      intro p hp
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hact p hp
      · exact hpl1
    · refine ihR b' hb' (activePlanes.push (-ux, -uy, gridS * N - M)) ?_ hokR
      intro p hp
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hact p hp
      · exact hpl2

end TruthMines.LebesgueUniversalCovering
