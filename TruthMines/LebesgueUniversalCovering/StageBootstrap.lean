import TruthMines.LebesgueUniversalCovering.GibbsBaseline

/-!
# Multi-Stage Bootstrap Verifiers, Automatic Arc Certification, and Contact System Construction

This module builds the stage-level proof engine on top of `GibbsBaseline`:
1. `InStageCover` invariant and sparse Dual-Farkas polygon subset & base-plane checkers.
2. Two-wave `verifyAutoPlanes_sound` deriving all regular hexagon and unit-circle arc tangents
   (`Arc1, Arc2, Arc3, Arc4, Arc6`) from `InStageCover [h_ut, h_sl5, h_sl1]`.
3. Two-case Dual-Farkas starting-cover verifier `verifyProp10_sound` (`exists_inscribed_startingCover`)
   and segment-wise `rhoMotion` First-Failure verifier `verifyFirstFailureChain_sound`.
4. Continuous 8-contact system builder `exists_validContactSystem` and telescoped multi-stage
   step verifier `verifyTelescopedStage_sound`.
-/

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering

open Set
open scoped RealInnerProductSpace

/-! ## Stage Cover Invariant and Sparse Farkas Pool Selection -/

/-- Uniform stage invariant: `K` has constant width `1`, is inscribed in the centered regular
hexagon of width `1`, and lies in `polyOfHalfPlanes planes`. -/
def InStageCover (planes : List RatHalfPlane) (K : Set Plane) : Prop :=
  IsConstantWidthOne K ∧
  (∀ m : Fin 6, supportFun K (hexNorm m) = 1 / 2) ∧
  K ⊆ polyOfHalfPlanes planes

lemma inStageCover_box {planes : List RatHalfPlane} {K : Set Plane} (h : InStageCover planes K) :
    ∀ p ∈ K, |p 0| ≤ 1 ∧ |p 1| ≤ 1 := by
  intro p hp
  exact (norm_le_inv_sqrt_three_of_inHexagon h.1.isCompact (fun m => (h.2.1 m).le) hp).2

lemma inStageCover_zero_mem {planes : List RatHalfPlane} {K : Set Plane} (h : InStageCover planes K) :
    (0 : Plane) ∈ K :=
  zero_mem_of_inscribed_regularHexagon h.1 (fun m => (h.2.1 m).le)

lemma polyOfHalfPlanes_append (p1 p2 : List RatHalfPlane) :
    polyOfHalfPlanes (p1 ++ p2) = polyOfHalfPlanes p1 ∩ polyOfHalfPlanes p2 := by
  ext p
  simp only [polyOfHalfPlanes, Set.mem_ofPred, List.mem_append, mem_inter_iff]
  exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
         fun ⟨h1, h2⟩ x hx => hx.elim (h1 x) (h2 x)⟩

/-- Extract a sparse sublist of `(VecExpr × ℚ)` constraints and weights from an indexed pool. -/
def selectPool (pool : List (VecExpr × ℚ)) : List (Nat × ℚ) → Option (List (VecExpr × ℚ) × List ℚ)
  | [] => some ([], [])
  | (idx, lam) :: rest =>
    match pool[idx]?, selectPool pool rest with
    | some c, some (cs, lams) => some (c :: cs, lam :: lams)
    | _, _ => none

lemma selectPool_sound {w : Plane} {pool : List (VecExpr × ℚ)}
    (hpool : ∀ pair ∈ pool, ⟪w, evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ)) :
    ∀ (wl : List (Nat × ℚ)) (cs : List (VecExpr × ℚ)) (lams : List ℚ),
      selectPool pool wl = some (cs, lams) →
      ∀ pair ∈ cs, ⟪w, evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ)
  | [], cs, lams, heq => by
    unfold selectPool at heq
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    intro _ h; simp at h
  | (idx, lam) :: rest, cs, lams, heq => by
    unfold selectPool at heq
    cases hc : pool[idx]? with
    | none => simp [hc] at heq
    | some cPair =>
      cases hr : selectPool pool rest with
      | none => simp [hc, hr] at heq
      | some res =>
        rcases res with ⟨cs', lams'⟩
        simp only [hc, hr, Option.some.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        intro pair hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | htail
        · exact hpool pair (List.mem_of_getElem? hc)
        · exact selectPool_sound hpool rest cs' lams' hr pair htail

def verifySparseFarkas (pool : List (VecExpr × ℚ)) (wl : List (Nat × ℚ))
    (target : VecExpr) (targetRhs : ℚ) (diskNormHi : Option ℚ) (strict : Bool) : Bool :=
  match selectPool pool wl with
  | none => false
  | some (cs, lams) => verifyFarkasBound cs lams target targetRhs diskNormHi strict

lemma verifySparseFarkasPoint_sound {w : Plane} (hw_box : |w 0| ≤ 1 ∧ |w 1| ≤ 1)
    {pool : List (VecExpr × ℚ)} (hpool : ∀ pair ∈ pool, ⟪w, evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ))
    (wl : List (Nat × ℚ)) (target : VecExpr) (targetRhs : ℚ) (strict : Bool)
    (hok : verifySparseFarkas pool wl target targetRhs none strict = true) :
    if strict then ⟪w, evalVecExpr target⟫ < (targetRhs : ℝ)
    else ⟪w, evalVecExpr target⟫ ≤ (targetRhs : ℝ) := by
  unfold verifySparseFarkas at hok
  cases hsel : selectPool pool wl with
  | none => simp [hsel] at hok
  | some res =>
    rcases res with ⟨cs, lams⟩
    simp only [hsel] at hok
    exact verifyFarkasPoint_sound hw_box cs (selectPool_sound hpool wl cs lams hsel)
      lams target targetRhs strict hok

lemma verifySparseFarkasDisk_sound {K : Set Plane} (hK_diam : IsDiameterAtMostOne K)
    {w : Plane} (hw : w ∈ K) (hw_box : |w 0| ≤ 1 ∧ |w 1| ≤ 1)
    {pool : List (VecExpr × ℚ)} (hpool : ∀ pair ∈ pool, ⟪w, evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ))
    (wl : List (Nat × ℚ)) (target : VecExpr) (targetRhs nHi : ℚ) (strict : Bool)
    (hok : verifySparseFarkas pool wl target targetRhs (some nHi) strict = true) :
    ∀ p ∈ K,
      if strict then ⟪p, evalVecExpr target⟫ < (targetRhs : ℝ)
      else ⟪p, evalVecExpr target⟫ ≤ (targetRhs : ℝ) := by
  unfold verifySparseFarkas at hok
  cases hsel : selectPool pool wl with
  | none => simp [hsel] at hok
  | some res =>
    rcases res with ⟨cs, lams⟩
    simp only [hsel] at hok
    exact verifyFarkasDisk_sound hK_diam hw hw_box cs (selectPool_sound hpool wl cs lams hsel)
      lams target targetRhs nHi strict hok

/-! ## Decidable Polygon Subset and Base-Plane Checkers -/

def ratPlanesToPool (planes : List RatHalfPlane) : List (VecExpr × ℚ) :=
  planes.map fun h => (.rat h.nx h.ny, h.rhs)

lemma ratPlanesToPool_sound {p : Plane} {planes : List RatHalfPlane}
    (hp : p ∈ polyOfHalfPlanes planes) :
    ∀ pair ∈ ratPlanesToPool planes, ⟪p, evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ) := by
  intro pair hmem
  unfold ratPlanesToPool at hmem
  rw [List.mem_map] at hmem
  rcases hmem with ⟨h, hh, rfl⟩
  have hle := hp h hh
  rw [inner_eq_coords]; unfold evalHalfPlane at hle
  simpa [evalVecExpr, mkPt] using (show p 0 * (h.nx : ℝ) + p 1 * (h.ny : ℝ) ≤ (h.rhs : ℝ) by linarith)

def verifyPolySubset (src : List RatHalfPlane) : List RatHalfPlane → List (List (Nat × ℚ)) → Bool
  | [], [] => true
  | h :: hs, wl :: wls =>
    verifySparseFarkas (ratPlanesToPool src) wl (.rat h.nx h.ny) h.rhs none false &&
    verifyPolySubset src hs wls
  | _, _ => false

theorem verifyPolySubset_sound {K : Set Plane}
    (hK_box : ∀ p ∈ K, |p 0| ≤ 1 ∧ |p 1| ≤ 1)
    {src : List RatHalfPlane}
    (hsrc : K ⊆ polyOfHalfPlanes src) :
    ∀ {dst : List RatHalfPlane} {wits : List (List (Nat × ℚ))},
      verifyPolySubset src dst wits = true →
      K ⊆ polyOfHalfPlanes dst
  | [], [], _ => by intro p _ h hh; simp at hh
  | _ :: _, [], hok => by simp [verifyPolySubset] at hok
  | [], _ :: _, hok => by simp [verifyPolySubset] at hok
  | h :: hs, wl :: wls, hok => by
    unfold verifyPolySubset at hok
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨hhead, htail⟩
    have hrest := verifyPolySubset_sound hK_box hsrc htail
    intro p hp h' hh'
    simp only [List.mem_cons] at hh'
    rcases hh' with rfl | hin
    · have hfp := verifySparseFarkasPoint_sound (hK_box p hp) (ratPlanesToPool_sound (hsrc hp))
        wl (.rat h'.nx h'.ny) h'.rhs false hhead
      simp only [Bool.false_eq_true, ↓reduceIte] at hfp
      rw [inner_eq_coords] at hfp; dsimp [evalVecExpr] at hfp
      unfold evalHalfPlane; linarith
    · exact hrest hp h' hin

def verifyBasePlanes (unPlanes rhoPlanes : List RatHalfPlane) :
    List (ℤ × ℤ × ℤ) → List (Bool × Nat × ℚ) → Bool
  | [], [] => true
  | (ux, uy, hInt) :: ps, (isRho, idx, lam) :: ws =>
    let target := VecExpr.rat ((gridS * ux : ℤ) : ℚ) ((gridS * uy : ℤ) : ℚ)
    let headOk : Bool :=
      if isRho then
        match rhoPlanes[idx]? with
        | none => false
        | some hp => verifyFarkasBound [(.rhoRat hp.nx hp.ny, hp.rhs)] [lam] target (hInt : ℚ) none false
      else
        match unPlanes[idx]? with
        | none => false
        | some hp => verifyFarkasBound [(.rat hp.nx hp.ny, hp.rhs)] [lam] target (hInt : ℚ) none false
    headOk && verifyBasePlanes unPlanes rhoPlanes ps ws
  | _, _ => false

theorem verifyBasePlanes_sound {K' : Set Plane}
    (hK'_box : ∀ p ∈ K', |p 0| ≤ 1 ∧ |p 1| ≤ 1)
    {unPlanes rhoPlanes : List RatHalfPlane}
    (hun : K' ⊆ polyOfHalfPlanes unPlanes)
    (hrho : rhoMotion '' K' ⊆ polyOfHalfPlanes rhoPlanes) :
    ∀ (intPlanes : List (ℤ × ℤ × ℤ)) (wits : List (Bool × Nat × ℚ)),
      verifyBasePlanes unPlanes rhoPlanes intPlanes wits = true →
      ∀ pl ∈ intPlanes, ValidIntPlane K' pl.1 pl.2.1 pl.2.2
  | [], [], _ => by intro _ h; simp at h
  | _ :: _, [], hok => by simp [verifyBasePlanes] at hok
  | [], _ :: _, hok => by simp [verifyBasePlanes] at hok
  | (ux, uy, hInt) :: ps, (isRho, idx, lam) :: ws, hok => by
    unfold verifyBasePlanes at hok
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨hhead, htail⟩
    have hrest := verifyBasePlanes_sound hK'_box hun hrho ps ws htail
    intro pl hpl
    simp only [List.mem_cons] at hpl
    rcases hpl with rfl | hin
    · intro p hp
      cases isRho
      · simp only [Bool.false_eq_true, ↓reduceIte] at hhead
        cases hget : unPlanes[idx]? with
        | none => simp [hget] at hhead
        | some h =>
          simp only [hget] at hhead
          have hcs : ∀ pair ∈ [(.rat h.nx h.ny, h.rhs)], ⟪p, evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ) := by
            intro pair hp_mem; simp only [List.mem_singleton] at hp_mem; subst hp_mem
            have hle := hun hp h (List.mem_of_getElem? hget)
            rw [inner_eq_coords]; unfold evalHalfPlane at hle; simp [evalVecExpr, mkPt]; linarith
          have hfp := verifyFarkasPoint_sound (hK'_box p hp) _ hcs [lam]
            (.rat ((gridS * ux : ℤ) : ℚ) ((gridS * uy : ℤ) : ℚ)) (hInt : ℚ) false hhead
          simp only [Bool.false_eq_true, ↓reduceIte] at hfp
          rw [inner_eq_coords] at hfp; dsimp [evalVecExpr] at hfp; push_cast at hfp
          change (ux : ℝ) * ((gridS : ℝ) * p 0) + (uy : ℝ) * ((gridS : ℝ) * p 1) ≤ (hInt : ℝ)
          linarith
      · simp only [↓reduceIte] at hhead
        cases hget : rhoPlanes[idx]? with
        | none => simp [hget] at hhead
        | some h =>
          simp only [hget] at hhead
          have hcs : ∀ pair ∈ [(.rhoRat h.nx h.ny, h.rhs)], ⟪p, evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ) := by
            intro pair hp_mem; simp only [List.mem_singleton] at hp_mem; subst hp_mem
            have hmem_img : rhoMotion p ∈ rhoMotion '' K' := ⟨p, hp, rfl⟩
            have hle := hrho hmem_img h (List.mem_of_getElem? hget)
            unfold evalHalfPlane at hle
            rcases rhoMotion_apply_coords p with ⟨hr0, hr1⟩
            rw [hr0, hr1] at hle
            rw [inner_eq_coords]; simp only [evalVecExpr, mkPt_zero, mkPt_one]
            linarith
          have hfp := verifyFarkasPoint_sound (hK'_box p hp) _ hcs [lam]
            (.rat ((gridS * ux : ℤ) : ℚ) ((gridS * uy : ℤ) : ℚ)) (hInt : ℚ) false hhead
          simp only [Bool.false_eq_true, ↓reduceIte] at hfp
          rw [inner_eq_coords] at hfp; dsimp [evalVecExpr] at hfp; push_cast at hfp
          change (ux : ℝ) * ((gridS : ℝ) * p 0) + (uy : ℝ) * ((gridS : ℝ) * p 1) ≤ (hInt : ℝ)
          linarith
    · exact hrest pl hin

/-! ## Constant-Width Antipodal Inequality Helpers and Two-Wave `autoPlanes` Verifier -/

lemma supportFun_le_half_of_point_le_neg_half {K : Set Plane} (hK : IsConstantWidthOne K)
    {u : Plane} (hu : ‖u‖ = 1) {q : Plane} (hq : q ∈ K) (hle : ⟪q, u⟫ ≤ -1 / 2) :
    supportFun K u ≤ 1 / 2 := by
  have hnu : 1 / 2 ≤ ⟪q, -u⟫ := by rw [inner_neg_right]; linarith
  have hsup_nu : 1 / 2 ≤ supportFun K (-u) := le_trans hnu (le_supportFun hK.isCompact hq (-u))
  have hw := hK.width_one u hu
  linarith

lemma exists_opp_unit_contact {K : Set Plane} (hK : IsConstantWidthOne K)
    {u : Plane} (hu : ‖u‖ = 1) (hsup : supportFun K u ≤ 1 / 2) :
    ∃ w ∈ K, ⟪w, u⟫ ≤ -1 / 2 := by
  have hw := hK.width_one u hu
  rcases exists_mem_inner_eq_supportFun hK.nonempty hK.isCompact (-u) with ⟨w, hw_mem, hw_eq⟩
  refine ⟨w, hw_mem, ?_⟩
  rw [inner_neg_right] at hw_eq
  linarith

lemma exists_opp_rat_contact {K : Set Plane} (hK : IsConstantWidthOne K)
    (h : RatHalfPlane) (hh : ∀ p ∈ K, evalHalfPlane h p ≤ (h.rhs : ℝ))
    (nLo : ℚ) (hn0 : 0 < nLo) (hnsq : nLo * nLo ≤ h.nx * h.nx + h.ny * h.ny) :
    ∃ w ∈ K, ⟪w, evalVecExpr (.rat h.nx h.ny)⟫ ≤ ((h.rhs - nLo : ℚ) : ℝ) := by
  set u : Plane := evalVecExpr (.rat h.nx h.ny)
  have hnR : (0 : ℝ) < (nLo : ℝ) := by exact_mod_cast hn0
  have hu_ge : (nLo : ℝ) ≤ ‖u‖ := by
    rw [← sq_le_sq₀ hnR.le (norm_nonneg u), norm_sq_eq_coords]
    have hu0 : u 0 = (h.nx : ℝ) := mkPt_zero _ _
    have hu1 : u 1 = (h.ny : ℝ) := mkPt_one _ _
    rw [hu0, hu1]
    have hq : ((nLo * nLo : ℚ) : ℝ) ≤ ((h.nx * h.nx + h.ny * h.ny : ℚ) : ℝ) := by exact_mod_cast hnsq
    push_cast at hq; linarith
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le hnR hu_ge
  have hu_ne : ‖u‖ ≠ 0 := ne_of_gt hu_pos
  let uhat : Plane := (‖u‖⁻¹) • u
  have huhat : ‖uhat‖ = 1 := by
    dsimp [uhat]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hu_ne]
  have hu_eq : u = ‖u‖ • uhat := by
    dsimp [uhat]; rw [smul_smul, mul_inv_cancel₀ hu_ne, one_smul]
  have hnu_eq : -u = ‖u‖ • (-uhat) := by rw [smul_neg, ← hu_eq]
  have hsum : supportFun K u + supportFun K (-u) = ‖u‖ := by
    calc supportFun K u + supportFun K (-u)
      _ = supportFun K (‖u‖ • uhat) + supportFun K (‖u‖ • (-uhat)) := by
        rw [congrArg (supportFun K) hu_eq, congrArg (supportFun K) hnu_eq]
      _ = ‖u‖ * (supportFun K uhat + supportFun K (-uhat)) := by
        rw [supportFun_smul hK.nonempty hK.isCompact hu_pos.le,
            supportFun_smul hK.nonempty hK.isCompact hu_pos.le, mul_add]
      _ = ‖u‖ := by rw [hK.width_one uhat huhat, mul_one]
  have hsup_u : supportFun K u ≤ (h.rhs : ℝ) := by
    rw [supportFun_le_iff hK.nonempty hK.isCompact]
    intro p hp; have := hh p hp; rw [inner_eq_coords]; unfold evalHalfPlane at this
    have hu0 : u 0 = (h.nx : ℝ) := mkPt_zero _ _
    have hu1 : u 1 = (h.ny : ℝ) := mkPt_one _ _
    rw [hu0, hu1]; linarith
  rcases exists_mem_inner_eq_supportFun hK.nonempty hK.isCompact (-u) with ⟨w, hw_mem, hw_eq⟩
  refine ⟨w, hw_mem, ?_⟩
  rw [inner_neg_right] at hw_eq
  push_cast; linarith

/-- Base pool of 8 inequalities holding on every point of `K` when `hexNorm m = 1/2` and `h_sl5, h_sl1` hold. -/
def baseCorePool (h_sl5 h_sl1 : RatHalfPlane) : List (VecExpr × ℚ) :=
  [(.hex 0 false, 1 / 2), (.hex 1 false, 1 / 2), (.hex 2 false, 1 / 2),
   (.hex 3 false, 1 / 2), (.hex 4 false, 1 / 2), (.hex 5 false, 1 / 2),
   (.rat h_sl5.nx h_sl5.ny, h_sl5.rhs), (.rat h_sl1.nx h_sl1.ny, h_sl1.rhs)]

def anchorExtraConstraint (h_sl5 h_sl1 : RatHalfPlane) (n5Lo n1Lo : ℚ) (aid : Fin 8) : VecExpr × ℚ :=
  if hlt : aid.val < 6 then
    (.hex ⟨aid.val, hlt⟩ true, -1 / 2)
  else if aid.val == 6 then
    (.rat h_sl5.nx h_sl5.ny, h_sl5.rhs - n5Lo)
  else
    (.rat h_sl1.nx h_sl1.ny, h_sl1.rhs - n1Lo)

/-- Witness for one plane in `autoPlanes`: either a direct point bound (`anchor = none`) or a unit-disk
bound from anchor `aid : Fin 8` (`anchor = some (aid, nHi)`). -/
structure AutoPlaneWit where
  anchor : Option (Fin 8 × ℚ)
  wl : List (Nat × ℚ)
  deriving DecidableEq, Repr

def verifyAutoWave (basePool : List (VecExpr × ℚ))
    (h_sl5 h_sl1 : RatHalfPlane) (n5Lo n1Lo : ℚ) :
    List RatHalfPlane → List AutoPlaneWit → Bool
  | [], [] => true
  | h :: hs, w :: ws =>
    let okHead : Bool :=
      match w.anchor with
      | none => verifySparseFarkas basePool w.wl (.rat h.nx h.ny) h.rhs none false
      | some (aid, nHi) =>
        let pool := anchorExtraConstraint h_sl5 h_sl1 n5Lo n1Lo aid :: basePool
        verifySparseFarkas pool w.wl (.rat h.nx h.ny) h.rhs (some nHi) false
    okHead && verifyAutoWave basePool h_sl5 h_sl1 n5Lo n1Lo hs ws
  | _, _ => false

def verifyAutoPlanes (h_sl5 h_sl1 : RatHalfPlane) (n5Lo n1Lo : ℚ)
    (wave1 wave2 : List RatHalfPlane) (wits1 wits2 : List AutoPlaneWit) : Bool :=
  (0 < n5Lo) && (n5Lo * n5Lo ≤ h_sl5.nx * h_sl5.nx + h_sl5.ny * h_sl5.ny) &&
  (0 < n1Lo) && (n1Lo * n1Lo ≤ h_sl1.nx * h_sl1.nx + h_sl1.ny * h_sl1.ny) &&
  verifyAutoWave (baseCorePool h_sl5 h_sl1) h_sl5 h_sl1 n5Lo n1Lo wave1 wits1 &&
  verifyAutoWave (baseCorePool h_sl5 h_sl1 ++ ratPlanesToPool wave1) h_sl5 h_sl1 n5Lo n1Lo wave2 wits2

private lemma verifyAutoWave_sound {K : Set Plane} (hK : IsConstantWidthOne K)
    (hK_box : ∀ p ∈ K, |p 0| ≤ 1 ∧ |p 1| ≤ 1)
    {basePool : List (VecExpr × ℚ)}
    (hbase : ∀ x ∈ K, ∀ pair ∈ basePool, ⟪x, evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ))
    {h_sl5 h_sl1 : RatHalfPlane} {n5Lo n1Lo : ℚ}
    (hanc : ∀ aid : Fin 8, ∃ w ∈ K,
      ⟪w, evalVecExpr (anchorExtraConstraint h_sl5 h_sl1 n5Lo n1Lo aid).1⟫ ≤
        ((anchorExtraConstraint h_sl5 h_sl1 n5Lo n1Lo aid).2 : ℝ)) :
    ∀ (planes : List RatHalfPlane) (wits : List AutoPlaneWit),
      verifyAutoWave basePool h_sl5 h_sl1 n5Lo n1Lo planes wits = true →
      K ⊆ polyOfHalfPlanes planes
  | [], [], _ => by intro _ _ _ h; simp at h
  | _ :: _, [], hok => by simp [verifyAutoWave] at hok
  | [], _ :: _, hok => by simp [verifyAutoWave] at hok
  | h :: hs, w :: ws, hok => by
    unfold verifyAutoWave at hok
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨hhead, htail⟩
    have hrest := verifyAutoWave_sound hK hK_box hbase hanc hs ws htail
    intro p hp h' hh'
    simp only [List.mem_cons] at hh'
    rcases hh' with rfl | hin
    · cases hwa : w.anchor with
      | none =>
        rw [hwa] at hhead
        have hfp := verifySparseFarkasPoint_sound (hK_box p hp) (hbase p hp)
          w.wl (.rat h'.nx h'.ny) h'.rhs false hhead
        simp only [Bool.false_eq_true, ↓reduceIte] at hfp
        rw [inner_eq_coords] at hfp; dsimp [evalVecExpr] at hfp
        unfold evalHalfPlane; linarith
      | some an =>
        rcases an with ⟨aid, nHi⟩
        rw [hwa] at hhead
        rcases hanc aid with ⟨wa, hwa_mem, hwa_ex⟩
        have hpool_wa : ∀ pair ∈ (anchorExtraConstraint h_sl5 h_sl1 n5Lo n1Lo aid :: basePool),
            ⟪wa, evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ) := by
          intro pair hp_mem; simp only [List.mem_cons] at hp_mem
          rcases hp_mem with rfl | hbp
          · exact hwa_ex
          · exact hbase wa hwa_mem pair hbp
        have hfd := verifySparseFarkasDisk_sound hK.diam_le_one hwa_mem (hK_box wa hwa_mem)
          hpool_wa w.wl (.rat h'.nx h'.ny) h'.rhs nHi false hhead p hp
        simp only [Bool.false_eq_true, ↓reduceIte] at hfd
        rw [inner_eq_coords] at hfd; dsimp [evalVecExpr] at hfd
        unfold evalHalfPlane; linarith
    · exact hrest hp h' hin

theorem verifyAutoPlanes_sound {K : Set Plane} (hK : IsConstantWidthOne K)
    (hhex : ∀ m : Fin 6, supportFun K (hexNorm m) = 1 / 2)
    {h_sl5 h_sl1 : RatHalfPlane}
    (hsl5 : ∀ p ∈ K, evalHalfPlane h_sl5 p ≤ (h_sl5.rhs : ℝ))
    (hsl1 : ∀ p ∈ K, evalHalfPlane h_sl1 p ≤ (h_sl1.rhs : ℝ))
    {n5Lo n1Lo : ℚ} {wave1 wave2 : List RatHalfPlane} {wits1 wits2 : List AutoPlaneWit}
    (hok : verifyAutoPlanes h_sl5 h_sl1 n5Lo n1Lo wave1 wave2 wits1 wits2 = true) :
    K ⊆ polyOfHalfPlanes (wave1 ++ wave2) := by
  unfold verifyAutoPlanes at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨hn5_pos, hn5_sq⟩, hn1_pos⟩, hn1_sq⟩, hw1⟩, hw2⟩
  simp only [decide_eq_true_eq] at hn5_pos hn5_sq hn1_pos hn1_sq
  have hK_box : ∀ p ∈ K, |p 0| ≤ 1 ∧ |p 1| ≤ 1 := fun p hp =>
    (norm_le_inv_sqrt_three_of_inHexagon hK.isCompact (fun m => (hhex m).le) hp).2
  have hbase1 : ∀ x ∈ K, ∀ pair ∈ baseCorePool h_sl5 h_sl1,
      ⟪x, evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ) := by
    intro x hx pair hmem
    unfold baseCorePool at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [evalVecExpr] using (le_supportFun hK.isCompact hx (hexNorm 0)).trans (by rw [hhex 0]; norm_num)
    · simpa [evalVecExpr] using (le_supportFun hK.isCompact hx (hexNorm 1)).trans (by rw [hhex 1]; norm_num)
    · simpa [evalVecExpr] using (le_supportFun hK.isCompact hx (hexNorm 2)).trans (by rw [hhex 2]; norm_num)
    · simpa [evalVecExpr] using (le_supportFun hK.isCompact hx (hexNorm 3)).trans (by rw [hhex 3]; norm_num)
    · simpa [evalVecExpr] using (le_supportFun hK.isCompact hx (hexNorm 4)).trans (by rw [hhex 4]; norm_num)
    · simpa [evalVecExpr] using (le_supportFun hK.isCompact hx (hexNorm 5)).trans (by rw [hhex 5]; norm_num)
    · have := hsl5 x hx; rw [inner_eq_coords]; unfold evalHalfPlane at this; simp [evalVecExpr, mkPt]; linarith
    · have := hsl1 x hx; rw [inner_eq_coords]; unfold evalHalfPlane at this; simp [evalVecExpr, mkPt]; linarith
  have hanc : ∀ aid : Fin 8, ∃ w ∈ K,
      ⟪w, evalVecExpr (anchorExtraConstraint h_sl5 h_sl1 n5Lo n1Lo aid).1⟫ ≤
        ((anchorExtraConstraint h_sl5 h_sl1 n5Lo n1Lo aid).2 : ℝ) := by
    intro aid
    unfold anchorExtraConstraint
    split_ifs with hlt heq6
    · set m : Fin 6 := ⟨aid.val, hlt⟩
      rcases exists_mem_inner_eq_supportFun hK.nonempty hK.isCompact (hexNorm m) with ⟨w, hw, hweq⟩
      refine ⟨w, hw, ?_⟩
      simp only [evalVecExpr, ↓reduceIte, inner_neg_right, hweq, hhex m]; norm_num
    · exact exists_opp_rat_contact hK h_sl5 hsl5 n5Lo hn5_pos hn5_sq
    · exact exists_opp_rat_contact hK h_sl1 hsl1 n1Lo hn1_pos hn1_sq
  have hsub1 := verifyAutoWave_sound hK hK_box hbase1 hanc wave1 wits1 hw1
  have hbase2 : ∀ x ∈ K, ∀ pair ∈ (baseCorePool h_sl5 h_sl1 ++ ratPlanesToPool wave1),
      ⟪x, evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ) := by
    intro x hx pair hmem
    rw [List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact hbase1 x hx pair h1
    · exact ratPlanesToPool_sound (hsub1 hx) pair h2
  have hsub2 := verifyAutoWave_sound hK hK_box hbase2 hanc wave2 wits2 hw2
  rw [polyOfHalfPlanes_append]
  exact fun p hp => ⟨hsub1 hp, hsub2 hp⟩

/-! ## Dihedral Inner-Product Identities, Starting Cover (`P_0`), and First-Failure Verifier -/

lemma inner_dihedral60Motion (r : Fin 6) (flip : Bool) (p u : Plane) :
    ⟪dihedral60Motion r flip p, u⟫ = ⟪p, adjointDir (cos60 r) (sin60 r) flip u⟫ := by
  cases flip <;>
  · rw [inner_eq_coords, inner_eq_coords]
    dsimp [dihedral60Motion, planarRigidMotion, adjointDir]
    simp; ring

lemma dihedral60_inscribed_regularHexagon {K : Set Plane} (hK : IsConstantWidthOne K)
    (hhex : ∀ m : Fin 6, supportFun K (hexNorm m) = 1 / 2) (r : Fin 6) (flip : Bool) :
    IsConstantWidthOne (dihedral60Motion r flip '' K) ∧
    (∀ m : Fin 6, supportFun (dihedral60Motion r flip '' K) (hexNorm m) = 1 / 2) := by
  refine ⟨hK.image_planarRigidMotion (cos60 r) (sin60 r) (cos60_sq_add_sin60_sq r) flip 0, fun m => ?_⟩
  unfold dihedral60Motion
  rw [supportFun_image_planarRigidMotion hK.nonempty hK.isCompact, inner_zero_left, add_zero]
  cases flip
  · rw [adjointDir_rot60_hexNorm]; exact hhex (m - r)
  · rw [adjointDir_refl60_hexNorm]; exact hhex (r - m)

lemma norm_rhoRat_zero_neg_one : ‖evalVecExpr (.rhoRat 0 (-1))‖ = 1 := by
  have hsq : ‖evalVecExpr (.rhoRat 0 (-1))‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_eq_coords]; dsimp [evalVecExpr, mkPt]; simp
    linear_combination (1 / 4 : ℝ) * sq_sqrt_three
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Certificate bundle for Gibbs Proposition 10 (`SlantedOctagon` -> `InStageCover [h_ut, h_sl5, h_sl1]`). -/
structure Prop10Cert where
  sl5FromSlash : ℚ
  sl1FromSlash : ℚ
  lem5Wl : List (Nat × ℚ)
  caseAFwdWl : List (Nat × ℚ)
  caseABwdWl : List (Nat × ℚ)
  u1 : ℚ × ℚ
  c1 : ℚ
  n1Hi : ℚ
  step1Wl : List (Nat × ℚ)
  u2 : ℚ × ℚ
  c2 : ℚ
  n2Hi : ℚ
  step2Wl : List (Nat × ℚ)
  lem4Wl : List (Nat × ℚ)
  c2Prime : ℚ
  n2PrimeHi : ℚ
  step4aWl : List (Nat × ℚ)
  c1Prime : ℚ
  n1PrimeHi : ℚ
  step4bWl : List (Nat × ℚ)
  step4cWl : List (Nat × ℚ)
  deriving DecidableEq, Repr

def octSlashPool (autoPlanes : List RatHalfPlane) : List (VecExpr × ℚ) :=
  [(.hex 0 false, 1 / 2), (.hex 1 false, 1 / 2), (.hex 2 false, 1 / 2),
   (.hex 3 false, 1 / 2), (.hex 4 false, 1 / 2), (.hex 5 false, 1 / 2),
   (.slash false 5 false, 1 / 2), (.slash false 1 false, 1 / 2)] ++
  ratPlanesToPool autoPlanes

def verifyProp10 (h_ut h_sl5 h_sl1 : RatHalfPlane) (autoPlanes : List RatHalfPlane)
    (c : Prop10Cert) : Bool :=
  let octP := octSlashPool autoPlanes
  let qP := (.rat (-h_ut.nx) (-h_ut.ny), -h_ut.rhs) :: octP
  let w0P := (.hex 0 true, -1 / 2) :: (.rat c.u1.1 c.u1.2, c.c1) :: octP
  let wFP := (.slash false 1 false, -1 / 2) :: (.rat c.u2.1 c.u2.2, c.c2) :: octP
  let w0PrimeP := (.hex 0 true, -1 / 2) :: (.rat (-c.u2.1) (-c.u2.2), c.c2Prime) :: octP
  verifyFarkasBound [(.slash false 5 false, 1 / 2)] [c.sl5FromSlash] (.rat h_sl5.nx h_sl5.ny) h_sl5.rhs none false &&
  verifyFarkasBound [(.slash false 1 false, 1 / 2)] [c.sl1FromSlash] (.rat h_sl1.nx h_sl1.ny) h_sl1.rhs none false &&
  verifySparseFarkas qP c.lem5Wl (.slash true 2 false) (-1 / 2) none false &&
  verifySparseFarkas qP c.caseAFwdWl (.rhoRat 0 1) (-1 / 2) none false &&
  verifySparseFarkas ((.rhoRat 0 (-1), 1 / 2) :: octP) c.caseABwdWl (.rat h_ut.nx h_ut.ny) h_ut.rhs none false &&
  verifySparseFarkas qP c.step1Wl (.rat c.u1.1 c.u1.2) c.c1 (some c.n1Hi) false &&
  verifySparseFarkas w0P c.step2Wl (.rat c.u2.1 c.u2.2) c.c2 (some c.n2Hi) false &&
  verifySparseFarkas wFP c.lem4Wl (.slash true 1 false) (-1 / 2) none false &&
  verifySparseFarkas wFP c.step4aWl (.rhoRat c.u2.1 c.u2.2) c.c2Prime (some c.n2PrimeHi) false &&
  verifySparseFarkas w0PrimeP c.step4bWl (.rat (-c.u1.1) (-c.u1.2)) c.c1Prime (some c.n1PrimeHi) false &&
  verifySparseFarkas ((.rat (-c.u1.1) (-c.u1.2), c.c1Prime) :: octP) c.step4cWl (.rat h_ut.nx h_ut.ny) h_ut.rhs none false

theorem verifyProp10_sound
    {h_ut h_sl5 h_sl1 : RatHalfPlane}
    {n5Lo n1Lo : ℚ} {wave1 wave2 : List RatHalfPlane} {wits1 wits2 : List AutoPlaneWit}
    (hautoOk : verifyAutoPlanes h_sl5 h_sl1 n5Lo n1Lo wave1 wave2 wits1 wits2 = true)
    {cert : Prop10Cert}
    (hok : verifyProp10 h_ut h_sl5 h_sl1 (wave1 ++ wave2) cert = true)
    {K : Set Plane} (hK : IsConstantWidthOne K) :
    ∃ M : Plane ≃ᵢ Plane, InStageCover [h_ut, h_sl5, h_sl1] (M '' K) := by
  unfold verifyProp10 at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsl5Ok, hsl1Ok⟩, hlem5Ok⟩, hcaFwdOk⟩, hcaBwdOk⟩, hst1Ok⟩, hst2Ok⟩, hlem4Ok⟩, hst4aOk⟩, hst4bOk⟩, hst4cOk⟩
  -- Helper: any body `K'` in `SlantedOctagon` satisfies `h_sl5`, `h_sl1`, `wave1 ++ wave2`, and `octSlashPool`.
  have hoct_props : ∀ {K' : Set Plane}, IsConstantWidthOne K' →
      (∀ m : Fin 6, supportFun K' (hexNorm m) = 1 / 2) →
      supportFun K' (slashNorm kSlant 1) ≤ 1 / 2 →
      supportFun K' (slashNorm kSlant 5) ≤ 1 / 2 →
      (∀ p ∈ K', |p 0| ≤ 1 ∧ |p 1| ≤ 1) ∧
      (∀ p ∈ K', evalHalfPlane h_sl5 p ≤ (h_sl5.rhs : ℝ)) ∧
      (∀ p ∈ K', evalHalfPlane h_sl1 p ≤ (h_sl1.rhs : ℝ)) ∧
      (∀ p ∈ K', ∀ pair ∈ octSlashPool (wave1 ++ wave2), ⟪p, evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ)) := by
    intro K' hCW' hhex' hs1' hs5'
    have hbox' : ∀ p ∈ K', |p 0| ≤ 1 ∧ |p 1| ≤ 1 := fun p hp =>
      (norm_le_inv_sqrt_three_of_inHexagon hCW'.isCompact (fun m => (hhex' m).le) hp).2
    have hr5 : ∀ p ∈ K', evalHalfPlane h_sl5 p ≤ (h_sl5.rhs : ℝ) := by
      intro p hp
      have hcs : ∀ pair ∈ [(.slash false 5 false, (1 / 2 : ℚ))], ⟪p, evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ) := by
        intro pair hm; simp only [List.mem_singleton] at hm; subst hm
        simpa [evalVecExpr] using (le_supportFun hCW'.isCompact hp (slashNorm kSlant 5)).trans hs5'
      have hfp := verifyFarkasPoint_sound (hbox' p hp) _ hcs [cert.sl5FromSlash] (.rat h_sl5.nx h_sl5.ny) h_sl5.rhs false hsl5Ok
      simp only [Bool.false_eq_true, ↓reduceIte] at hfp
      rw [inner_eq_coords] at hfp; unfold evalHalfPlane; simp [evalVecExpr, mkPt] at hfp ⊢; linarith
    have hr1 : ∀ p ∈ K', evalHalfPlane h_sl1 p ≤ (h_sl1.rhs : ℝ) := by
      intro p hp
      have hcs : ∀ pair ∈ [(.slash false 1 false, (1 / 2 : ℚ))], ⟪p, evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ) := by
        intro pair hm; simp only [List.mem_singleton] at hm; subst hm
        simpa [evalVecExpr] using (le_supportFun hCW'.isCompact hp (slashNorm kSlant 1)).trans hs1'
      have hfp := verifyFarkasPoint_sound (hbox' p hp) _ hcs [cert.sl1FromSlash] (.rat h_sl1.nx h_sl1.ny) h_sl1.rhs false hsl1Ok
      simp only [Bool.false_eq_true, ↓reduceIte] at hfp
      rw [inner_eq_coords] at hfp; unfold evalHalfPlane; simp [evalVecExpr, mkPt] at hfp ⊢; linarith
    have hauto' := verifyAutoPlanes_sound hCW' hhex' hr5 hr1 hautoOk
    refine ⟨hbox', hr5, hr1, fun p hp pair hmem => ?_⟩
    unfold octSlashPool at hmem
    rw [List.mem_append] at hmem
    rcases hmem with hhead8 | htailAuto
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hhead8
      rcases hhead8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [evalVecExpr] using (le_supportFun hCW'.isCompact hp (hexNorm 0)).trans (by rw [hhex' 0]; norm_num)
      · simpa [evalVecExpr] using (le_supportFun hCW'.isCompact hp (hexNorm 1)).trans (by rw [hhex' 1]; norm_num)
      · simpa [evalVecExpr] using (le_supportFun hCW'.isCompact hp (hexNorm 2)).trans (by rw [hhex' 2]; norm_num)
      · simpa [evalVecExpr] using (le_supportFun hCW'.isCompact hp (hexNorm 3)).trans (by rw [hhex' 3]; norm_num)
      · simpa [evalVecExpr] using (le_supportFun hCW'.isCompact hp (hexNorm 4)).trans (by rw [hhex' 4]; norm_num)
      · simpa [evalVecExpr] using (le_supportFun hCW'.isCompact hp (hexNorm 5)).trans (by rw [hhex' 5]; norm_num)
      · simpa [evalVecExpr] using (le_supportFun hCW'.isCompact hp (slashNorm kSlant 5)).trans hs5'
      · simpa [evalVecExpr] using (le_supportFun hCW'.isCompact hp (slashNorm kSlant 1)).trans hs1'
    · exact ratPlanesToPool_sound (hauto' hp) pair htailAuto
  rcases exists_inscribed_slantedOctagon hK kSlant with ⟨f₀, hCW₀, hhex₀, hs1₀, hs5₀⟩
  set K₀ := f₀ '' K
  rcases hoct_props hCW₀ hhex₀ hs1₀ hs5₀ with ⟨hbox₀, hr5₀, hr1₀, hoctP₀⟩
  by_cases hut₀ : ∀ p ∈ K₀, evalHalfPlane h_ut p ≤ (h_ut.rhs : ℝ)
  · refine ⟨f₀, hCW₀, hhex₀, ?_⟩
    intro p hp h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl
    · exact hut₀ p hp
    · exact hr5₀ p hp
    · exact hr1₀ p hp
  · push Not at hut₀
    rcases hut₀ with ⟨q, hq_mem, hq_gt⟩
    have hqP : ∀ pair ∈ ((.rat (-h_ut.nx) (-h_ut.ny), -h_ut.rhs) :: octSlashPool (wave1 ++ wave2)),
        ⟪q, evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ) := by
      intro pair hm; simp only [List.mem_cons] at hm
      rcases hm with rfl | hrest
      · rw [inner_eq_coords]; unfold evalHalfPlane at hq_gt; simp [evalVecExpr, mkPt]; linarith
      · exact hoctP₀ q hq_mem pair hrest
    -- Lemma 5: `supportFun K₀ (slashNorm (-kSlant) 2) ≤ 1 / 2`
    have hlem5 : supportFun K₀ (slashNorm (-kSlant) 2) ≤ 1 / 2 := by
      have hfp := verifySparseFarkasPoint_sound (hbox₀ q hq_mem) hqP cert.lem5Wl (.slash true 2 false) (-1 / 2) false hlem5Ok
      simp only [Bool.false_eq_true, ↓reduceIte, evalVecExpr] at hfp
      exact supportFun_le_half_of_point_le_neg_half hCW₀ (norm_slashNorm (-kSlant) 2) hq_mem (by norm_num at hfp ⊢; linarith)
    -- Dichotomy on `slashNorm (-kSlant) 0` vs `slashNorm (-kSlant) 3`:
    have hdich03 : supportFun K₀ (slashNorm (-kSlant) 0) ≤ 1 / 2 ∨
        supportFun K₀ (slashNorm (-kSlant) 3) ≤ 1 / 2 := by
      by_cases h0 : supportFun K₀ (slashNorm (-kSlant) 0) ≤ 1 / 2
      · exact Or.inl h0
      · right
        have hw := hCW₀.width_one (slashNorm (-kSlant) 0) (norm_slashNorm (-kSlant) 0)
        rw [← (slashNorm_add_three (-kSlant)).1] at hw
        linarith
    rcases hdich03 with hneg0 | hneg3
    · -- Case A: `M_A = dihedral60Motion 4 true`
      let MA := dihedral60Motion 4 true
      rcases dihedral60_inscribed_regularHexagon hCW₀ hhex₀ 4 true with ⟨hCWA, hhexA⟩
      have hs1A : supportFun (MA '' K₀) (slashNorm kSlant 1) ≤ 1 / 2 := by
        dsimp [MA]; unfold dihedral60Motion
        rw [supportFun_image_planarRigidMotion hCW₀.nonempty hCW₀.isCompact,
          adjointDir_refl60_slashNorm, inner_zero_left, add_zero]
        exact hneg0
      have hs5A : supportFun (MA '' K₀) (slashNorm kSlant 5) ≤ 1 / 2 := by
        dsimp [MA]; unfold dihedral60Motion
        rw [supportFun_image_planarRigidMotion hCW₀.nonempty hCW₀.isCompact,
          adjointDir_refl60_slashNorm, inner_zero_left, add_zero]
        exact hlem5
      rcases hoct_props hCWA hhexA hs1A hs5A with ⟨hboxA, hr5A, hr1A, hoctPA⟩
      have hq_fwd : ⟪q, evalVecExpr (.rhoRat 0 1)⟫ ≤ -1 / 2 := by
        have hfp := verifySparseFarkasPoint_sound (hbox₀ q hq_mem) hqP cert.caseAFwdWl (.rhoRat 0 1) (-1 / 2) false hcaFwdOk
        simp only [Bool.false_eq_true, ↓reduceIte] at hfp; norm_num at hfp ⊢; linarith
      have hMAq_le : ⟪MA q, evalVecExpr (.rhoRat 0 (-1))⟫ ≤ -1 / 2 := by
        have hid : ⟪MA q, evalVecExpr (.rhoRat 0 (-1))⟫ = ⟪q, evalVecExpr (.rhoRat 0 1)⟫ := by
          dsimp [MA]; rw [inner_dihedral60Motion]
          rw [inner_eq_coords, inner_eq_coords]
          dsimp [adjointDir, cos60, sin60, evalVecExpr]; simp; ring_nf; rw [sq_sqrt_three]; ring
        linarith
      have hsup_reg : supportFun (MA '' K₀) (evalVecExpr (.rhoRat 0 (-1))) ≤ 1 / 2 :=
        supportFun_le_half_of_point_le_neg_half hCWA norm_rhoRat_zero_neg_one ⟨q, hq_mem, rfl⟩ hMAq_le
      have hutA : ∀ p' ∈ MA '' K₀, evalHalfPlane h_ut p' ≤ (h_ut.rhs : ℝ) := by
        intro p' hp'
        have hp'P : ∀ pair ∈ ((.rhoRat 0 (-1), (1 / 2 : ℚ)) :: octSlashPool (wave1 ++ wave2)),
            ⟪p', evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ) := by
          intro pair hm; simp only [List.mem_cons] at hm
          rcases hm with rfl | hrest
          · exact (le_supportFun hCWA.isCompact hp' _).trans (by norm_num; exact hsup_reg)
          · exact hoctPA p' hp' pair hrest
        have hfp := verifySparseFarkasPoint_sound (hboxA p' hp') hp'P cert.caseABwdWl (.rat h_ut.nx h_ut.ny) h_ut.rhs false hcaBwdOk
        simp only [Bool.false_eq_true, ↓reduceIte] at hfp
        rw [inner_eq_coords] at hfp; unfold evalHalfPlane; simp [evalVecExpr, mkPt] at hfp ⊢; linarith
      have himg : (f₀.trans MA) '' K = MA '' K₀ := by ext x; simp [K₀, Set.mem_image]
      refine ⟨f₀.trans MA, ?_⟩
      rw [himg]; refine ⟨hCWA, hhexA, fun p' hp' h hh => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · exact hutA p' hp'
      · exact hr5A p' hp'
      · exact hr1A p' hp'
    · -- Case B: `M_B = dihedral60Motion 5 true`
      have hst1 : ∀ x ∈ K₀, ⟪x, evalVecExpr (.rat cert.u1.1 cert.u1.2)⟫ ≤ (cert.c1 : ℝ) := by
        intro x hx
        have hfd := verifySparseFarkasDisk_sound hCW₀.diam_le_one hq_mem (hbox₀ q hq_mem)
          hqP cert.step1Wl (.rat cert.u1.1 cert.u1.2) cert.c1 cert.n1Hi false hst1Ok x hx
        simpa using hfd
      rcases exists_mem_inner_eq_supportFun hCW₀.nonempty hCW₀.isCompact (hexNorm 0) with ⟨w0, hw0_mem, hw0_eq⟩
      have hw0P : ∀ pair ∈ ((.hex 0 true, (-1 / 2 : ℚ)) :: (.rat cert.u1.1 cert.u1.2, cert.c1) :: octSlashPool (wave1 ++ wave2)),
          ⟪w0, evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ) := by
        intro pair hm; simp only [List.mem_cons] at hm
        rcases hm with rfl | rfl | hrest
        · simp only [evalVecExpr, ↓reduceIte, inner_neg_right, hw0_eq, hhex₀ 0]; norm_num
        · exact hst1 w0 hw0_mem
        · exact hoctP₀ w0 hw0_mem pair hrest
      have hst2 : ∀ x ∈ K₀, ⟪x, evalVecExpr (.rat cert.u2.1 cert.u2.2)⟫ ≤ (cert.c2 : ℝ) := by
        intro x hx
        have hfd := verifySparseFarkasDisk_sound hCW₀.diam_le_one hw0_mem (hbox₀ w0 hw0_mem)
          hw0P cert.step2Wl (.rat cert.u2.1 cert.u2.2) cert.c2 cert.n2Hi false hst2Ok x hx
        simpa using hfd
      rcases exists_opp_unit_contact hCW₀ (norm_slashNorm kSlant 1) hs1₀ with ⟨wF, hwF_mem, hwF_le⟩
      have hwFP : ∀ pair ∈ ((.slash false 1 false, (-1 / 2 : ℚ)) :: (.rat cert.u2.1 cert.u2.2, cert.c2) :: octSlashPool (wave1 ++ wave2)),
          ⟪wF, evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ) := by
        intro pair hm; simp only [List.mem_cons] at hm
        rcases hm with rfl | rfl | hrest
        · simpa [evalVecExpr] using hwF_le
        · exact hst2 wF hwF_mem
        · exact hoctP₀ wF hwF_mem pair hrest
      have hlem4 : supportFun K₀ (slashNorm (-kSlant) 1) ≤ 1 / 2 := by
        have hfp := verifySparseFarkasPoint_sound (hbox₀ wF hwF_mem) hwFP cert.lem4Wl (.slash true 1 false) (-1 / 2) false hlem4Ok
        simp only [Bool.false_eq_true, ↓reduceIte, evalVecExpr] at hfp
        exact supportFun_le_half_of_point_le_neg_half hCW₀ (norm_slashNorm (-kSlant) 1) hwF_mem (by norm_num at hfp ⊢; linarith)
      let MB := dihedral60Motion 5 true
      rcases dihedral60_inscribed_regularHexagon hCW₀ hhex₀ 5 true with ⟨hCWB, hhexB⟩
      have hs1B : supportFun (MB '' K₀) (slashNorm kSlant 1) ≤ 1 / 2 := by
        dsimp [MB]; unfold dihedral60Motion
        rw [supportFun_image_planarRigidMotion hCW₀.nonempty hCW₀.isCompact,
          adjointDir_refl60_slashNorm, inner_zero_left, add_zero]
        exact hlem4
      have hs5B : supportFun (MB '' K₀) (slashNorm kSlant 5) ≤ 1 / 2 := by
        dsimp [MB]; unfold dihedral60Motion
        rw [supportFun_image_planarRigidMotion hCW₀.nonempty hCW₀.isCompact,
          adjointDir_refl60_slashNorm, inner_zero_left, add_zero]
        exact hneg3
      rcases hoct_props hCWB hhexB hs1B hs5B with ⟨hboxB, hr5B, hr1B, hoctPB⟩
      have hst4a : ∀ x' ∈ MB '' K₀, ⟪x', evalVecExpr (.rat (-cert.u2.1) (-cert.u2.2))⟫ ≤ (cert.c2Prime : ℝ) := by
        rintro _ ⟨x, hx, rfl⟩
        have hfd := verifySparseFarkasDisk_sound hCW₀.diam_le_one hwF_mem (hbox₀ wF hwF_mem)
          hwFP cert.step4aWl (.rhoRat cert.u2.1 cert.u2.2) cert.c2Prime cert.n2PrimeHi false hst4aOk x hx
        simp only [Bool.false_eq_true, ↓reduceIte] at hfd
        have hid : ⟪MB x, evalVecExpr (.rat (-cert.u2.1) (-cert.u2.2))⟫ = ⟪x, evalVecExpr (.rhoRat cert.u2.1 cert.u2.2)⟫ := by
          dsimp [MB]; rw [inner_dihedral60Motion, inner_eq_coords, inner_eq_coords]
          dsimp [adjointDir, cos60, sin60, evalVecExpr]; simp; ring
        linarith
      rcases exists_mem_inner_eq_supportFun hCWB.nonempty hCWB.isCompact (hexNorm 0) with ⟨w0', hw0'_mem, hw0'_eq⟩
      have hw0'P : ∀ pair ∈ ((.hex 0 true, (-1 / 2 : ℚ)) :: (.rat (-cert.u2.1) (-cert.u2.2), cert.c2Prime) :: octSlashPool (wave1 ++ wave2)),
          ⟪w0', evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ) := by
        intro pair hm; simp only [List.mem_cons] at hm
        rcases hm with rfl | rfl | hrest
        · simp only [evalVecExpr, ↓reduceIte, inner_neg_right, hw0'_eq, hhexB 0]; norm_num
        · exact hst4a w0' hw0'_mem
        · exact hoctPB w0' hw0'_mem pair hrest
      have hst4b : ∀ p' ∈ MB '' K₀, ⟪p', evalVecExpr (.rat (-cert.u1.1) (-cert.u1.2))⟫ ≤ (cert.c1Prime : ℝ) := by
        intro p' hp'
        have hfd := verifySparseFarkasDisk_sound hCWB.diam_le_one hw0'_mem (hboxB w0' hw0'_mem)
          hw0'P cert.step4bWl (.rat (-cert.u1.1) (-cert.u1.2)) cert.c1Prime cert.n1PrimeHi false hst4bOk p' hp'
        simpa using hfd
      have hutB : ∀ p' ∈ MB '' K₀, evalHalfPlane h_ut p' ≤ (h_ut.rhs : ℝ) := by
        intro p' hp'
        have hp'P : ∀ pair ∈ ((.rat (-cert.u1.1) (-cert.u1.2), cert.c1Prime) :: octSlashPool (wave1 ++ wave2)),
            ⟪p', evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ) := by
          intro pair hm; simp only [List.mem_cons] at hm
          rcases hm with rfl | hrest
          · exact hst4b p' hp'
          · exact hoctPB p' hp' pair hrest
        have hfp := verifySparseFarkasPoint_sound (hboxB p' hp') hp'P cert.step4cWl (.rat h_ut.nx h_ut.ny) h_ut.rhs false hst4cOk
        simp only [Bool.false_eq_true, ↓reduceIte] at hfp
        rw [inner_eq_coords] at hfp; unfold evalHalfPlane; simp [evalVecExpr, mkPt] at hfp ⊢; linarith
      have himg : (f₀.trans MB) '' K = MB '' K₀ := by ext x; simp [K₀, Set.mem_image]
      refine ⟨f₀.trans MB, ?_⟩
      rw [himg]; refine ⟨hCWB, hhexB, fun p' hp' h hh => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · exact hutB p' hp'
      · exact hr5B p' hp'
      · exact hr1B p' hp'

/-! ## Segment-Wise `rhoMotion` First-Failure Verifier -/

def exactPtPool (pt : ℚ × ℚ) : List (VecExpr × ℚ) :=
  [(.rat 1 0, pt.1), (.rat (-1) 0, -pt.1), (.rat 0 1, pt.2), (.rat 0 (-1), -pt.2)]

lemma exactPtPool_sound (pt : ℚ × ℚ) :
    ∀ pair ∈ exactPtPool pt, ⟪mkPt (pt.1 : ℝ) (pt.2 : ℝ), evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ) := by
  intro pair hm
  unfold exactPtPool at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl <;>
  · rw [inner_eq_coords]; simp [evalVecExpr, mkPt]

structure FirstFailureSegWit where
  sl5U : List ℚ
  sl5V : List ℚ
  nUtHi : ℚ
  utU : List ℚ
  utV : List ℚ
  uSep : ℚ × ℚ
  cSep : ℚ
  nSepHi : ℚ
  sepU : List ℚ
  sepV : List ℚ
  w3Wl : List (Nat × ℚ)
  deriving DecidableEq, Repr

def verifyFirstFailureSeg (h_ut : RatHalfPlane) (u v : ℚ × ℚ) (w : FirstFailureSegWit) : Bool :=
  (|u.1| ≤ 1) && (|u.2| ≤ 1) && (|v.1| ≤ 1) && (|v.2| ≤ 1) &&
  (0 ≤ w.nUtHi) && (h_ut.nx * h_ut.nx + h_ut.ny * h_ut.ny ≤ w.nUtHi * w.nUtHi) &&
  (0 ≤ w.nSepHi) && (w.uSep.1 * w.uSep.1 + w.uSep.2 * w.uSep.2 ≤ w.nSepHi * w.nSepHi) &&
  verifyFarkasBound (exactPtPool u) w.sl5U (.slash true 0 false) (-1 / 2) none false &&
  verifyFarkasBound (exactPtPool v) w.sl5V (.slash true 0 false) (-1 / 2) none false &&
  verifyFarkasBound (exactPtPool u) w.utU (.rhoRat h_ut.nx h_ut.ny) (h_ut.rhs - w.nUtHi) none false &&
  verifyFarkasBound (exactPtPool v) w.utV (.rhoRat h_ut.nx h_ut.ny) (h_ut.rhs - w.nUtHi) none false &&
  verifyFarkasBound (exactPtPool u) w.sepU (.rhoRat w.uSep.1 w.uSep.2) (w.cSep - w.nSepHi) none false &&
  verifyFarkasBound (exactPtPool v) w.sepV (.rhoRat w.uSep.1 w.uSep.2) (w.cSep - w.nSepHi) none false &&
  verifySparseFarkas
    [(.hex 3 true, -1 / 2), (.rat w.uSep.1 w.uSep.2, w.cSep),
     (.hex 0 false, 1 / 2), (.hex 1 false, 1 / 2), (.hex 2 false, 1 / 2),
     (.hex 3 false, 1 / 2), (.hex 4 false, 1 / 2), (.hex 5 false, 1 / 2)]
    w.w3Wl (.slash false 1 false) (-1 / 2) none false

def verifyFirstFailureChain (h_ut h_sl5 h_sl1 : RatHalfPlane)
    (sl5FromSlash sl1FromSlash : ℚ)
    (chainVerts : List (ℚ × ℚ)) (wits : List FirstFailureSegWit) : Bool :=
  verifyFarkasBound [(.slash false 5 false, 1 / 2)] [sl5FromSlash] (.rat h_sl5.nx h_sl5.ny) h_sl5.rhs none false &&
  verifyFarkasBound [(.slash false 1 false, 1 / 2)] [sl1FromSlash] (.rat h_sl1.nx h_sl1.ny) h_sl1.rhs none false &&
  ((List.zip chainVerts chainVerts.tail).length == wits.length) &&
  (List.zip (List.zip chainVerts chainVerts.tail) wits).all fun ((u, v), w) => verifyFirstFailureSeg h_ut u v w

theorem verifyFirstFailureChain_sound
    {h_ut h_sl5 h_sl1 : RatHalfPlane} {sl5FromSlash sl1FromSlash : ℚ}
    {chainVerts : List (ℚ × ℚ)} {wits : List FirstFailureSegWit}
    (hok : verifyFirstFailureChain h_ut h_sl5 h_sl1 sl5FromSlash sl1FromSlash chainVerts wits = true)
    {K : Set Plane} (hK : IsConstantWidthOne K)
    (hhex : ∀ m : Fin 6, supportFun K (hexNorm m) = 1 / 2)
    {u v : ℚ × ℚ} (huv : (u, v) ∈ List.zip chainVerts chainVerts.tail)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hp_mem : (1 - t) • mkPt (u.1 : ℝ) (u.2 : ℝ) + t • mkPt (v.1 : ℝ) (v.2 : ℝ) ∈ K) :
    InStageCover [h_ut, h_sl5, h_sl1] (rhoMotion '' K) := by
  unfold verifyFirstFailureChain at hok
  dsimp only at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨hsl5F, hsl1F⟩, hlen⟩, hall⟩
  simp only [beq_iff_eq] at hlen
  rcases List.mem_iff_getElem.mp huv with ⟨idx, hidx, huv_eq⟩
  rw [List.all_eq_true] at hall
  have hw_mem : ((u, v), wits[idx]'(by omega)) ∈ List.zip (List.zip chainVerts chainVerts.tail) wits := by
    rw [List.mem_iff_getElem]
    exact ⟨idx, by simp [hlen]; omega, by simp [huv_eq]⟩
  have hsegOk := hall _ hw_mem
  set w := wits[idx]'(by omega)
  unfold verifyFirstFailureSeg at hsegOk
  dsimp only at hsegOk
  simp only [Bool.and_eq_true] at hsegOk
  rcases hsegOk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu1, hu2⟩, hv1⟩, hv2⟩, hnUt0⟩, hnUtSq⟩, hnSep0⟩, hnSepSq⟩, hsl5U⟩, hsl5V⟩, hutU⟩, hutV⟩, hsepU⟩, hsepV⟩, hw3Ok⟩
  simp only [decide_eq_true_eq] at hu1 hu2 hv1 hv2 hnUt0 hnUtSq hnSep0 hnSepSq
  rcases rhoMotion_inscribed_regularHexagon hK hhex with ⟨hCW', hhex'⟩
  have hbox' : ∀ x ∈ rhoMotion '' K, |x 0| ≤ 1 ∧ |x 1| ≤ 1 := fun x hx =>
    (norm_le_inv_sqrt_three_of_inHexagon hCW'.isCompact (fun m => (hhex' m).le) hx).2
  set pU : Plane := mkPt (u.1 : ℝ) (u.2 : ℝ)
  set pV : Plane := mkPt (v.1 : ℝ) (v.2 : ℝ)
  set p : Plane := (1 - t) • pU + t • pV
  have hubox : |pU 0| ≤ 1 ∧ |pU 1| ≤ 1 := by
    rw [show pU 0 = (u.1 : ℝ) from mkPt_zero _ _, show pU 1 = (u.2 : ℝ) from mkPt_one _ _]
    exact ⟨by simpa only [← Rat.cast_abs] using (by exact_mod_cast hu1 : (|u.1| : ℝ) ≤ 1),
           by simpa only [← Rat.cast_abs] using (by exact_mod_cast hu2 : (|u.2| : ℝ) ≤ 1)⟩
  have hvbox : |pV 0| ≤ 1 ∧ |pV 1| ≤ 1 := by
    rw [show pV 0 = (v.1 : ℝ) from mkPt_zero _ _, show pV 1 = (v.2 : ℝ) from mkPt_one _ _]
    exact ⟨by simpa only [← Rat.cast_abs] using (by exact_mod_cast hv1 : (|v.1| : ℝ) ≤ 1),
           by simpa only [← Rat.cast_abs] using (by exact_mod_cast hv2 : (|v.2| : ℝ) ≤ 1)⟩
  have hconv_inner : ∀ (ve : VecExpr) (rhs : ℚ) (lU lV : List ℚ),
      verifyFarkasBound (exactPtPool u) lU ve rhs none false = true →
      verifyFarkasBound (exactPtPool v) lV ve rhs none false = true →
      ⟪p, evalVecExpr ve⟫ ≤ (rhs : ℝ) := by
    intro ve rhs lU lV hU hV
    have h1 := verifyFarkasPoint_sound hubox _ (exactPtPool_sound u) lU ve rhs false hU
    have h2 := verifyFarkasPoint_sound hvbox _ (exactPtPool_sound v) lV ve rhs false hV
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    dsimp [p]
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    have ht0 : 0 ≤ t := ht.1; have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
    nlinarith
  set y : Plane := rhoMotion p
  have hy_mem : y ∈ rhoMotion '' K := ⟨p, hp_mem, rfl⟩
  have hrho_dot : ∀ (nx ny : ℚ), ⟪y, evalVecExpr (.rat nx ny)⟫ = ⟪p, evalVecExpr (.rhoRat nx ny)⟫ := by
    intro nx ny
    dsimp [y]; rcases rhoMotion_apply_coords p with ⟨hr0, hr1⟩
    rw [inner_eq_coords, inner_eq_coords, hr0, hr1]
    simp only [evalVecExpr, mkPt_zero, mkPt_one]; ring
  -- 1. `h_sl5` on `rhoMotion '' K`:
  have hp_sl0 : ⟪p, slashNorm (-kSlant) 0⟫ ≤ -1 / 2 := by
    have h := hconv_inner (.slash true 0 false) (-1 / 2) w.sl5U w.sl5V hsl5U hsl5V
    simpa [evalVecExpr] using (show ⟪p, evalVecExpr (.slash true 0 false)⟫ ≤ -1 / 2 by norm_num at h ⊢; linarith)
  have hy_sl5 : ⟪y, slashNorm kSlant 5⟫ ≤ -1 / 2 := by
    dsimp [y, rhoMotion]; rw [inner_dihedral60Motion, adjointDir_refl60_slashNorm]; exact hp_sl0
  have hsup_sl5 : supportFun (rhoMotion '' K) (slashNorm kSlant 5) ≤ 1 / 2 :=
    supportFun_le_half_of_point_le_neg_half hCW' (norm_slashNorm kSlant 5) hy_mem hy_sl5
  have hr_sl5 : ∀ x ∈ rhoMotion '' K, evalHalfPlane h_sl5 x ≤ (h_sl5.rhs : ℝ) := by
    intro x hx
    have hcs : ∀ pair ∈ [(.slash false 5 false, (1 / 2 : ℚ))], ⟪x, evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ) := by
      intro pair hm; simp only [List.mem_singleton] at hm; subst hm
      simpa [evalVecExpr] using (le_supportFun hCW'.isCompact hx (slashNorm kSlant 5)).trans hsup_sl5
    have hfp := verifyFarkasPoint_sound (hbox' x hx) _ hcs [sl5FromSlash] (.rat h_sl5.nx h_sl5.ny) h_sl5.rhs false hsl5F
    simp only [Bool.false_eq_true, ↓reduceIte] at hfp
    rw [inner_eq_coords] at hfp; unfold evalHalfPlane; simp [evalVecExpr, mkPt] at hfp ⊢; linarith
  -- Helper for disk bound from `y ∈ rhoMotion '' K`:
  have hdisk_y : ∀ (nx ny c nHi : ℚ), 0 ≤ nHi → nx * nx + ny * ny ≤ nHi * nHi →
      ⟪p, evalVecExpr (.rhoRat nx ny)⟫ ≤ ((c - nHi : ℚ) : ℝ) →
      ∀ x ∈ rhoMotion '' K, ⟪x, evalVecExpr (.rat nx ny)⟫ ≤ (c : ℝ) := by
    intro nx ny c nHi hn0 hnsq hp_le x hx
    have hy_le : ⟪y, evalVecExpr (.rat nx ny)⟫ ≤ (c : ℝ) - (nHi : ℝ) := by
      rw [hrho_dot]; push_cast at hp_le; linarith
    have hv_norm : ‖evalVecExpr (.rat nx ny)‖ ≤ (nHi : ℝ) := by
      have hnR : (0 : ℝ) ≤ (nHi : ℝ) := by exact_mod_cast hn0
      rw [← sq_le_sq₀ (norm_nonneg _) hnR, norm_sq_eq_coords]
      rw [show (evalVecExpr (.rat nx ny)) 0 = (nx : ℝ) from mkPt_zero _ _,
          show (evalVecExpr (.rat nx ny)) 1 = (ny : ℝ) from mkPt_one _ _]
      have hq : ((nx * nx + ny * ny : ℚ) : ℝ) ≤ ((nHi * nHi : ℚ) : ℝ) := by exact_mod_cast hnsq
      push_cast at hq; nlinarith
    have hdist : ‖x - y‖ ≤ 1 := by rw [← dist_eq_norm]; exact hCW'.diam_le_one x hx y hy_mem
    have hxy : ⟪x, evalVecExpr (.rat nx ny)⟫ - ⟪y, evalVecExpr (.rat nx ny)⟫ ≤ (nHi : ℝ) := by
      rw [← inner_sub_left]
      calc ⟪x - y, evalVecExpr (.rat nx ny)⟫ ≤ ‖x - y‖ * ‖evalVecExpr (.rat nx ny)‖ := real_inner_le_norm _ _
        _ ≤ 1 * (nHi : ℝ) := mul_le_mul hdist hv_norm (norm_nonneg _) zero_le_one
        _ = (nHi : ℝ) := one_mul _
    linarith
  -- 2. `h_ut` on `rhoMotion '' K`:
  have hr_ut : ∀ x ∈ rhoMotion '' K, evalHalfPlane h_ut x ≤ (h_ut.rhs : ℝ) := by
    have hp_ut := hconv_inner (.rhoRat h_ut.nx h_ut.ny) (h_ut.rhs - w.nUtHi) w.utU w.utV hutU hutV
    have hall_ut := hdisk_y h_ut.nx h_ut.ny h_ut.rhs w.nUtHi hnUt0 hnUtSq hp_ut
    intro x hx; have := hall_ut x hx
    rw [inner_eq_coords] at this; unfold evalHalfPlane; simp [evalVecExpr, mkPt] at this ⊢; linarith
  -- 3. `h_sl1` on `rhoMotion '' K`:
  have hall_sep : ∀ x ∈ rhoMotion '' K, ⟪x, evalVecExpr (.rat w.uSep.1 w.uSep.2)⟫ ≤ (w.cSep : ℝ) := by
    have hp_sep := hconv_inner (.rhoRat w.uSep.1 w.uSep.2) (w.cSep - w.nSepHi) w.sepU w.sepV hsepU hsepV
    exact hdisk_y w.uSep.1 w.uSep.2 w.cSep w.nSepHi hnSep0 hnSepSq hp_sep
  rcases exists_mem_inner_eq_supportFun hCW'.nonempty hCW'.isCompact (hexNorm 3) with ⟨w3, hw3_mem, hw3_eq⟩
  have hw3P : ∀ pair ∈ [(.hex 3 true, (-1 / 2 : ℚ)), (.rat w.uSep.1 w.uSep.2, w.cSep),
      (.hex 0 false, 1 / 2), (.hex 1 false, 1 / 2), (.hex 2 false, 1 / 2),
      (.hex 3 false, 1 / 2), (.hex 4 false, 1 / 2), (.hex 5 false, 1 / 2)],
      ⟪w3, evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ) := by
    intro pair hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [evalVecExpr, ↓reduceIte, inner_neg_right, hw3_eq, hhex' 3]; norm_num
    · exact hall_sep w3 hw3_mem
    · simpa [evalVecExpr] using (le_supportFun hCW'.isCompact hw3_mem (hexNorm 0)).trans (by rw [hhex' 0]; norm_num)
    · simpa [evalVecExpr] using (le_supportFun hCW'.isCompact hw3_mem (hexNorm 1)).trans (by rw [hhex' 1]; norm_num)
    · simpa [evalVecExpr] using (le_supportFun hCW'.isCompact hw3_mem (hexNorm 2)).trans (by rw [hhex' 2]; norm_num)
    · simpa [evalVecExpr] using (le_supportFun hCW'.isCompact hw3_mem (hexNorm 3)).trans (by rw [hhex' 3]; norm_num)
    · simpa [evalVecExpr] using (le_supportFun hCW'.isCompact hw3_mem (hexNorm 4)).trans (by rw [hhex' 4]; norm_num)
    · simpa [evalVecExpr] using (le_supportFun hCW'.isCompact hw3_mem (hexNorm 5)).trans (by rw [hhex' 5]; norm_num)
  have hsup_sl1 : supportFun (rhoMotion '' K) (slashNorm kSlant 1) ≤ 1 / 2 := by
    have hfp := verifySparseFarkasPoint_sound (hbox' w3 hw3_mem) hw3P w.w3Wl (.slash false 1 false) (-1 / 2) false hw3Ok
    simp only [Bool.false_eq_true, ↓reduceIte, evalVecExpr] at hfp
    exact supportFun_le_half_of_point_le_neg_half hCW' (norm_slashNorm kSlant 1) hw3_mem (by norm_num at hfp ⊢; linarith)
  have hr_sl1 : ∀ x ∈ rhoMotion '' K, evalHalfPlane h_sl1 x ≤ (h_sl1.rhs : ℝ) := by
    intro x hx
    have hcs : ∀ pair ∈ [(.slash false 1 false, (1 / 2 : ℚ))], ⟪x, evalVecExpr pair.1⟫ ≤ (pair.2 : ℝ) := by
      intro pair hm; simp only [List.mem_singleton] at hm; subst hm
      simpa [evalVecExpr] using (le_supportFun hCW'.isCompact hx (slashNorm kSlant 1)).trans hsup_sl1
    have hfp := verifyFarkasPoint_sound (hbox' x hx) _ hcs [sl1FromSlash] (.rat h_sl1.nx h_sl1.ny) h_sl1.rhs false hsl1F
    simp only [Bool.false_eq_true, ↓reduceIte] at hfp
    rw [inner_eq_coords] at hfp; unfold evalHalfPlane; simp [evalVecExpr, mkPt] at hfp ⊢; linarith
  refine ⟨hCW', hhex', fun x hx h hh => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl
  · exact hr_ut x hx
  · exact hr_sl5 x hx
  · exact hr_sl1 x hx

/-! ## Contact-Segment Specification Verifier and `exists_validContactSystem` -/

def invS3Iv : ℚ × ℚ :=
  ivDivPos (1, 1) ((s3Lo19 : ℚ) / (scale19 : ℚ)) ((s3Hi19 : ℚ) / (scale19 : ℚ))

lemma invS3Iv_sound : InRatIv (1 / Real.sqrt 3) invS3Iv := by
  rcases s3_bounds19 with ⟨hlo, hhi⟩
  have hs19 : (0 : ℝ) < (scale19 : ℝ) := scale19_real_pos
  have h1 : (((s3Lo19 : ℚ) / (scale19 : ℚ) : ℚ) : ℝ) ≤ Real.sqrt 3 := by
    push_cast; rw [div_le_iff₀ hs19]; linarith
  have h2 : Real.sqrt 3 ≤ (((s3Hi19 : ℚ) / (scale19 : ℚ) : ℚ) : ℝ) := by
    push_cast; rw [le_div_iff₀ hs19]; linarith
  have hlo_pos : (0 : ℚ) < (s3Lo19 : ℚ) / (scale19 : ℚ) := by unfold s3Lo19 scale19; norm_num
  exact ivDivPos_sound (by unfold InRatIv; norm_num) hlo_pos ⟨h1, h2⟩

def ptIvAdd (a b : (ℚ × ℚ) × (ℚ × ℚ)) : (ℚ × ℚ) × (ℚ × ℚ) :=
  (ivAdd a.1 b.1, ivAdd a.2 b.2)

def expectedVarId (m : Fin 8) : Fin 5 :=
  match m with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 4
  | ⟨7, _⟩ => 1

def segEndpointIvs (ymA ymB qiA qiB : ℚ × ℚ) (m : Fin 8) :
    ((ℚ × ℚ) × (ℚ × ℚ)) × ((ℚ × ℚ) × (ℚ × ℚ)) :=
  let v0Iv := ((-1 / 2, -1 / 2), ivScale (1 / 2) invS3Iv)
  let v1Iv := ((-1 / 2, -1 / 2), ivScale (-1 / 2) invS3Iv)
  let v2Iv := ((0, 0), ivScale (-1) invS3Iv)
  let v3Iv := ((1 / 2, 1 / 2), ivScale (-1 / 2) invS3Iv)
  match m with
  | ⟨0, _⟩ => (((qiA.1, qiA.1), (qiA.2, qiA.2)), ((qiB.1, qiB.1), (qiB.2, qiB.2)))
  | ⟨1, _⟩ => (v2Iv, v3Iv)
  | ⟨2, _⟩ => (v1Iv, v0Iv)
  | ⟨3, _⟩ => (vecExprIv (.rhoRat ymA.1 ymA.2), vecExprIv (.rhoRat ymB.1 ymB.2))
  | ⟨4, _⟩ => (v1Iv, v2Iv)
  | ⟨5, _⟩ => (ptIvAdd v1Iv (hexNormIv 0), ptIvAdd v0Iv (hexNormIv 0))
  | ⟨6, _⟩ => (ptIvAdd v1Iv (hexNormIv 1), ptIvAdd v2Iv (hexNormIv 1))
  | ⟨7, _⟩ => (ptIvAdd v2Iv (hexNormIv 2), ptIvAdd v3Iv (hexNormIv 2))

def verifyOneSegSpec (ymA ymB qiA qiB : ℚ × ℚ) (m : Fin 8) (s : SegSpec) : Bool :=
  let (aIv, bIv) := segEndpointIvs ymA ymB qiA qiB m
  (s.varId == expectedVarId m) &&
  (ratAbsMaxDiff (ivScale (gridS : ℚ) aIv.1) (s.x, s.x) ≤ 2) &&
  (ratAbsMaxDiff (ivScale (gridS : ℚ) aIv.2) (s.y, s.y) ≤ 2) &&
  (ratAbsMaxDiff (ivScale (gridS : ℚ) bIv.1) (((s.x + s.dx : ℤ) : ℚ), ((s.x + s.dx : ℤ) : ℚ)) ≤ 2) &&
  (ratAbsMaxDiff (ivScale (gridS : ℚ) bIv.2) (((s.y + s.dy : ℤ) : ℚ), ((s.y + s.dy : ℤ) : ℚ)) ≤ 2)

def verifySegSpecs (ymA ymB qiA qiB : ℚ × ℚ) (segs : Fin 8 → SegSpec) : Bool :=
  (List.finRange 8).all fun m => verifyOneSegSpec ymA ymB qiA qiB m (segs m)

private lemma seg_interp_approx {a b t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {aIv bIv : ℚ × ℚ} (ha : InRatIv a aIv) (hb : InRatIv b bIv)
    {x dx : ℤ}
    (hx : ratAbsMaxDiff (ivScale (gridS : ℚ) aIv) (x, x) ≤ 2)
    (hdx : ratAbsMaxDiff (ivScale (gridS : ℚ) bIv) (((x + dx : ℤ) : ℚ), ((x + dx : ℤ) : ℚ)) ≤ 2) :
    |(gridS : ℝ) * ((1 - t) * a + t * b) - ((x : ℝ) + (dx : ℝ) * (((gridS : ℝ) * t) / (gridS : ℝ)))| ≤ 2 := by
  have hSne : (gridS : ℝ) ≠ 0 := ne_of_gt gridS_real_pos
  have h1 : |(gridS : ℝ) * a - (x : ℝ)| ≤ 2 := by
    have hiv := ivScale_sound (gridS : ℚ) ha
    have habs := abs_sub_le_ratAbsMaxDiff hiv (show InRatIv (x : ℝ) ((x : ℚ), (x : ℚ)) by simp [InRatIv])
    have hxR : (ratAbsMaxDiff (ivScale (gridS : ℚ) aIv) (x, x) : ℝ) ≤ 2 := by exact_mod_cast hx
    simpa using habs.trans hxR
  have h2 : |(gridS : ℝ) * b - ((x : ℝ) + (dx : ℝ))| ≤ 2 := by
    have hiv := ivScale_sound (gridS : ℚ) hb
    have habs := abs_sub_le_ratAbsMaxDiff hiv
      (show InRatIv ((x : ℝ) + (dx : ℝ)) (((x + dx : ℤ) : ℚ), ((x + dx : ℤ) : ℚ)) by
        unfold InRatIv; push_cast; exact ⟨le_rfl, le_rfl⟩)
    have hdxR : (ratAbsMaxDiff (ivScale (gridS : ℚ) bIv) (((x + dx : ℤ) : ℚ), ((x + dx : ℤ) : ℚ)) : ℝ) ≤ 2 := by
      exact_mod_cast hdx
    simpa using habs.trans hdxR
  have hcancel : ((gridS : ℝ) * t) / (gridS : ℝ) = t := mul_div_cancel_left₀ t hSne
  rw [hcancel]
  have hid : (gridS : ℝ) * ((1 - t) * a + t * b) - ((x : ℝ) + (dx : ℝ) * t) =
      (1 - t) * ((gridS : ℝ) * a - (x : ℝ)) + t * ((gridS : ℝ) * b - ((x : ℝ) + (dx : ℝ))) := by ring
  rw [hid]
  have ht0 : 0 ≤ t := ht.1; have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
  calc |(1 - t) * ((gridS : ℝ) * a - (x : ℝ)) + t * ((gridS : ℝ) * b - ((x : ℝ) + (dx : ℝ)))|
    _ ≤ |(1 - t) * ((gridS : ℝ) * a - (x : ℝ))| + |t * ((gridS : ℝ) * b - ((x : ℝ) + (dx : ℝ)))| :=
      abs_add_le _ _
    _ = (1 - t) * |(gridS : ℝ) * a - (x : ℝ)| + t * |(gridS : ℝ) * b - ((x : ℝ) + (dx : ℝ))| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht0]
    _ ≤ (1 - t) * 2 + t * 2 := add_le_add (mul_le_mul_of_nonneg_left h1 ht1) (mul_le_mul_of_nonneg_left h2 ht0)
    _ = 2 := by ring

theorem exists_validContactSystem
    {K : Set Plane} (hK : IsConstantWidthOne K)
    (hhex : ∀ m : Fin 6, supportFun K (hexNorm m) = 1 / 2)
    {ymA ymB qiA qiB : ℚ × ℚ}
    {ty tq : ℝ} (hty : ty ∈ Icc (0 : ℝ) 1) (htq : tq ∈ Icc (0 : ℝ) 1)
    (hy_mem : rhoMotion ((1 - ty) • mkPt (ymA.1 : ℝ) (ymA.2 : ℝ) + ty • mkPt (ymB.1 : ℝ) (ymB.2 : ℝ)) ∈ K)
    (hq_mem : (1 - tq) • mkPt (qiA.1 : ℝ) (qiA.2 : ℝ) + tq • mkPt (qiB.1 : ℝ) (qiB.2 : ℝ) ∈ K)
    {segs : Fin 8 → SegSpec}
    (hok : verifySegSpecs ymA ymB qiA qiB segs = true) :
    ∃ (σ : Fin 5 → ℝ) (w : Fin 8 → Plane),
      ValidContactSystem segs K σ w ∧
      InBox5 σ initBox5 ∧
      σ 0 = (gridS : ℝ) * tq ∧
      σ 3 = (gridS : ℝ) * ty := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hs3_pos
  -- Three hexagon edge contacts `w1` (`hexNorm 5`), `w2` (`hexNorm 3`), `w4` (`hexNorm 4`):
  rcases exists_mem_inner_eq_supportFun hK.nonempty hK.isCompact (hexNorm 5) with ⟨w1, hw1_mem, hw1_eq⟩
  rcases exists_mem_inner_eq_supportFun hK.nonempty hK.isCompact (hexNorm 3) with ⟨w2, hw2_mem, hw2_eq⟩
  rcases exists_mem_inner_eq_supportFun hK.nonempty hK.isCompact (hexNorm 4) with ⟨w4, hw4_mem, hw4_eq⟩
  have hw7_mem : w1 + hexNorm 2 ∈ K := by
    have hanti := (antipodal_mem_and_unique_contact hK (norm_hexNorm 5) hw1_mem hw1_eq).1
    have hopp := hexNorm_opposite.2.2.1 -- hexNorm 5 = -hexNorm 2
    have : w1 + hexNorm 2 = w1 - hexNorm 5 := by rw [hopp]; abel
    rwa [this]
  have hw5_mem : w2 + hexNorm 0 ∈ K := by
    have hanti := (antipodal_mem_and_unique_contact hK (norm_hexNorm 3) hw2_mem hw2_eq).1
    have hopp := hexNorm_opposite.1 -- hexNorm 3 = -hexNorm 0
    have : w2 + hexNorm 0 = w2 - hexNorm 3 := by rw [hopp]; abel
    rwa [this]
  have hw6_mem : w4 + hexNorm 1 ∈ K := by
    have hanti := (antipodal_mem_and_unique_contact hK (norm_hexNorm 4) hw4_mem hw4_eq).1
    have hopp := hexNorm_opposite.2.2.2.2.1 -- hexNorm 1 = -hexNorm 4
    have : w4 + hexNorm 1 = w4 - hexNorm 4 := by rw [hopp]; abel
    rwa [this]
  -- Extract `t1, t2, t4 ∈ Icc 0 1` and linear expressions along the centered regular hexagon sides:
  have hw1_rel : Real.sqrt 3 * w1 1 = w1 0 - 1 := by
    have h := hw1_eq.trans (hhex 5); rw [inner_eq_coords] at h; dsimp [hexNorm] at h; linarith
  have ht1_mem : (2 * w1 0) ∈ Icc (0 : ℝ) 1 := by
    have h0 : w1 0 ≤ 1 / 2 := by
      have h := (le_supportFun hK.isCompact hw1_mem (hexNorm 0)).trans (hhex 0).le
      rw [inner_eq_coords] at h; dsimp [hexNorm] at h; linarith
    have h4 : 0 ≤ w1 0 := by
      have h := (le_supportFun hK.isCompact hw1_mem (hexNorm 4)).trans (hhex 4).le
      rw [inner_eq_coords] at h; dsimp [hexNorm] at h; linarith
    exact ⟨by linarith, by linarith⟩
  have hw2_0 : w2 0 = -1 / 2 := by
    have h := hw2_eq.trans (hhex 3); rw [inner_eq_coords] at h; dsimp [hexNorm] at h; linarith
  have ht2_mem : (1 / 2 + Real.sqrt 3 * w2 1) ∈ Icc (0 : ℝ) 1 := by
    have h4 : -1 / 2 ≤ Real.sqrt 3 * w2 1 := by
      have h := (le_supportFun hK.isCompact hw2_mem (hexNorm 4)).trans (hhex 4).le
      rw [inner_eq_coords] at h; dsimp [hexNorm] at h; linarith
    have h2 : Real.sqrt 3 * w2 1 ≤ 1 / 2 := by
      have h := (le_supportFun hK.isCompact hw2_mem (hexNorm 2)).trans (hhex 2).le
      rw [inner_eq_coords] at h; dsimp [hexNorm] at h; linarith
    exact ⟨by linarith, by linarith⟩
  have hw4_rel : Real.sqrt 3 * w4 1 = -1 - w4 0 := by
    have h := hw4_eq.trans (hhex 4); rw [inner_eq_coords] at h; dsimp [hexNorm] at h; linarith
  have ht4_mem : (1 + 2 * w4 0) ∈ Icc (0 : ℝ) 1 := by
    have h3 : -1 / 2 ≤ w4 0 := by
      have h := (le_supportFun hK.isCompact hw4_mem (hexNorm 3)).trans (hhex 3).le
      rw [inner_eq_coords] at h; dsimp [hexNorm] at h; linarith
    have h5 : w4 0 ≤ 0 := by
      have h := (le_supportFun hK.isCompact hw4_mem (hexNorm 5)).trans (hhex 5).le
      rw [inner_eq_coords] at h; dsimp [hexNorm] at h; linarith
    exact ⟨by linarith, by linarith⟩
  let tVec : Fin 5 → ℝ := fun j =>
    match j with
    | ⟨0, _⟩ => tq
    | ⟨1, _⟩ => 2 * w1 0
    | ⟨2, _⟩ => 1 / 2 + Real.sqrt 3 * w2 1
    | ⟨3, _⟩ => ty
    | ⟨4, _⟩ => 1 + 2 * w4 0
  have htVec : ∀ j : Fin 5, tVec j ∈ Icc (0 : ℝ) 1 := by
    intro j; fin_cases j
    · exact htq
    · exact ht1_mem
    · exact ht2_mem
    · exact hty
    · exact ht4_mem
  let σ : Fin 5 → ℝ := fun j => (gridS : ℝ) * tVec j
  let qPt : Plane := (1 - tq) • mkPt (qiA.1 : ℝ) (qiA.2 : ℝ) + tq • mkPt (qiB.1 : ℝ) (qiB.2 : ℝ)
  let yPt : Plane := rhoMotion ((1 - ty) • mkPt (ymA.1 : ℝ) (ymA.2 : ℝ) + ty • mkPt (ymB.1 : ℝ) (ymB.2 : ℝ))
  let w : Fin 8 → Plane := fun m =>
    match m with
    | ⟨0, _⟩ => qPt
    | ⟨1, _⟩ => w1
    | ⟨2, _⟩ => w2
    | ⟨3, _⟩ => yPt
    | ⟨4, _⟩ => w4
    | ⟨5, _⟩ => w2 + hexNorm 0
    | ⟨6, _⟩ => w4 + hexNorm 1
    | ⟨7, _⟩ => w1 + hexNorm 2
  have hw_mem : ∀ m : Fin 8, w m ∈ K := by
    intro m; fin_cases m
    · exact hq_mem
    · exact hw1_mem
    · exact hw2_mem
    · exact hy_mem
    · exact hw4_mem
    · exact hw5_mem
    · exact hw6_mem
    · exact hw7_mem
  have hbox : InBox5 σ initBox5 := by
    intro j
    have htj := htVec j
    have hS := gridS_real_pos.le
    dsimp [σ, initBox5]
    exact ⟨by simpa using mul_nonneg hS htj.1, by simpa using mul_le_mul_of_nonneg_left htj.2 hS⟩
  refine ⟨σ, w, ⟨hw_mem, ?_⟩, hbox, rfl, rfl⟩
  unfold verifySegSpecs at hok
  rw [List.all_eq_true] at hok
  intro m
  have hmOk := hok m (List.mem_finRange m)
  unfold verifyOneSegSpec at hmOk
  simp only [Bool.and_eq_true] at hmOk
  rcases hmOk with ⟨⟨⟨⟨hvid, hax⟩, hay⟩, hbx⟩, hby⟩
  simp only [beq_iff_eq, decide_eq_true_eq] at hvid hax hay hbx hby
  rw [hvid]
  -- Hexagon vertex endpoints:
  let hv0 : Plane := mkPt (-1 / 2) (1 / (2 * Real.sqrt 3))
  let hv1 : Plane := mkPt (-1 / 2) (-1 / (2 * Real.sqrt 3))
  let hv2 : Plane := mkPt 0 (-1 / Real.sqrt 3)
  let hv3 : Plane := mkPt (1 / 2) (-1 / (2 * Real.sqrt 3))
  have hinv := invS3Iv_sound
  have hv0_0 : hv0 0 = -1 / 2 := mkPt_zero _ _
  have hv0_1 : hv0 1 = 1 / (2 * Real.sqrt 3) := mkPt_one _ _
  have hv1_0 : hv1 0 = -1 / 2 := mkPt_zero _ _
  have hv1_1 : hv1 1 = -1 / (2 * Real.sqrt 3) := mkPt_one _ _
  have hv2_0 : hv2 0 = 0 := mkPt_zero _ _
  have hv2_1 : hv2 1 = -1 / Real.sqrt 3 := mkPt_one _ _
  have hv3_0 : hv3 0 = 1 / 2 := mkPt_zero _ _
  have hv3_1 : hv3 1 = -1 / (2 * Real.sqrt 3) := mkPt_one _ _
  have hv0_iv : InRatIv (hv0 0) (-1 / 2, -1 / 2) ∧ InRatIv (hv0 1) (ivScale (1 / 2) invS3Iv) :=
    ⟨by rw [hv0_0]; unfold InRatIv; norm_num,
     by have : hv0 1 = ((1 / 2 : ℚ) : ℝ) * (1 / Real.sqrt 3) := by rw [hv0_1]; push_cast; ring
        rw [this]; exact ivScale_sound (1 / 2) hinv⟩
  have hv1_iv : InRatIv (hv1 0) (-1 / 2, -1 / 2) ∧ InRatIv (hv1 1) (ivScale (-1 / 2) invS3Iv) :=
    ⟨by rw [hv1_0]; unfold InRatIv; norm_num,
     by have : hv1 1 = ((-1 / 2 : ℚ) : ℝ) * (1 / Real.sqrt 3) := by rw [hv1_1]; push_cast; ring
        rw [this]; exact ivScale_sound (-1 / 2) hinv⟩
  have hv2_iv : InRatIv (hv2 0) (0, 0) ∧ InRatIv (hv2 1) (ivScale (-1) invS3Iv) :=
    ⟨by rw [hv2_0]; unfold InRatIv; norm_num,
     by have : hv2 1 = ((-1 : ℚ) : ℝ) * (1 / Real.sqrt 3) := by rw [hv2_1]; push_cast; ring
        rw [this]; exact ivScale_sound (-1) hinv⟩
  have hv3_iv : InRatIv (hv3 0) (1 / 2, 1 / 2) ∧ InRatIv (hv3 1) (ivScale (-1 / 2) invS3Iv) :=
    ⟨by rw [hv3_0]; unfold InRatIv; norm_num,
     by have : hv3 1 = ((-1 / 2 : ℚ) : ℝ) * (1 / Real.sqrt 3) := by rw [hv3_1]; push_cast; ring
        rw [this]; exact ivScale_sound (-1 / 2) hinv⟩
  have hw1_lin : w1 0 = (1 - tVec 1) * hv2 0 + tVec 1 * hv3 0 ∧
                 w1 1 = (1 - tVec 1) * hv2 1 + tVec 1 * hv3 1 := by
    constructor
    · dsimp [tVec]; rw [hv2_0, hv3_0]; ring
    · dsimp [tVec]; rw [hv2_1, hv3_1]
      have : w1 1 = (w1 0 - 1) / Real.sqrt 3 := by rw [eq_div_iff hs3_ne]; linarith [hw1_rel]
      rw [this]; field_simp [hs3_ne]; ring
  have hw2_lin : w2 0 = (1 - tVec 2) * hv1 0 + tVec 2 * hv0 0 ∧
                 w2 1 = (1 - tVec 2) * hv1 1 + tVec 2 * hv0 1 := by
    constructor
    · dsimp [tVec]; rw [hv1_0, hv0_0]; linarith [hw2_0]
    · dsimp [tVec]; rw [hv1_1, hv0_1]; field_simp [hs3_ne]; ring
  have hw4_lin : w4 0 = (1 - tVec 4) * hv1 0 + tVec 4 * hv2 0 ∧
                 w4 1 = (1 - tVec 4) * hv1 1 + tVec 4 * hv2 1 := by
    constructor
    · dsimp [tVec]; rw [hv1_0, hv2_0]; ring
    · dsimp [tVec]; rw [hv1_1, hv2_1]
      have : w4 1 = (-1 - w4 0) / Real.sqrt 3 := by rw [eq_div_iff hs3_ne]; linarith [hw4_rel]
      rw [this]; field_simp [hs3_ne]; ring
  have hy_lin : yPt 0 = (1 - tVec 3) * (evalVecExpr (.rhoRat ymA.1 ymA.2)) 0 + tVec 3 * (evalVecExpr (.rhoRat ymB.1 ymB.2)) 0 ∧
                yPt 1 = (1 - tVec 3) * (evalVecExpr (.rhoRat ymA.1 ymA.2)) 1 + tVec 3 * (evalVecExpr (.rhoRat ymB.1 ymB.2)) 1 := by
    rcases rhoMotion_apply_coords ((1 - ty) • mkPt (ymA.1 : ℝ) (ymA.2 : ℝ) + ty • mkPt (ymB.1 : ℝ) (ymB.2 : ℝ)) with ⟨hr0, hr1⟩
    dsimp [yPt, tVec]; rw [hr0, hr1]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one, evalVecExpr]
    exact ⟨by ring, by ring⟩
  have hq_lin : qPt 0 = (1 - tVec 0) * (qiA.1 : ℝ) + tVec 0 * (qiB.1 : ℝ) ∧
                qPt 1 = (1 - tVec 0) * (qiA.2 : ℝ) + tVec 0 * (qiB.2 : ℝ) := by
    constructor
    · change (1 - tq) * (mkPt (qiA.1 : ℝ) (qiA.2 : ℝ)) 0 + tq * (mkPt (qiB.1 : ℝ) (qiB.2 : ℝ)) 0 = _
      dsimp [tVec]
    · change (1 - tq) * (mkPt (qiA.1 : ℝ) (qiA.2 : ℝ)) 1 + tq * (mkPt (qiB.1 : ℝ) (qiB.2 : ℝ)) 1 = _
      dsimp [tVec]
  fin_cases m
  · dsimp [w, expectedVarId, σ]; dsimp [segEndpointIvs] at hax hay hbx hby
    rw [hq_lin.1, hq_lin.2]
    exact ⟨seg_interp_approx (htVec 0) (by unfold InRatIv; norm_num) (by unfold InRatIv; norm_num) hax hbx,
           seg_interp_approx (htVec 0) (by unfold InRatIv; norm_num) (by unfold InRatIv; norm_num) hay hby⟩
  · dsimp [w, expectedVarId, σ]; dsimp [segEndpointIvs] at hax hay hbx hby
    rw [hw1_lin.1, hw1_lin.2]
    exact ⟨seg_interp_approx (htVec 1) hv2_iv.1 hv3_iv.1 hax hbx,
           seg_interp_approx (htVec 1) hv2_iv.2 hv3_iv.2 hay hby⟩
  · dsimp [w, expectedVarId, σ]; dsimp [segEndpointIvs] at hax hay hbx hby
    rw [hw2_lin.1, hw2_lin.2]
    exact ⟨seg_interp_approx (htVec 2) hv1_iv.1 hv0_iv.1 hax hbx,
           seg_interp_approx (htVec 2) hv1_iv.2 hv0_iv.2 hay hby⟩
  · dsimp [w, expectedVarId, σ]; dsimp [segEndpointIvs] at hax hay hbx hby
    rw [hy_lin.1, hy_lin.2]
    exact ⟨seg_interp_approx (htVec 3) (vecExprIv_sound _).1 (vecExprIv_sound _).1 hax hbx,
           seg_interp_approx (htVec 3) (vecExprIv_sound _).2 (vecExprIv_sound _).2 hay hby⟩
  · dsimp [w, expectedVarId, σ]; dsimp [segEndpointIvs] at hax hay hbx hby
    rw [hw4_lin.1, hw4_lin.2]
    exact ⟨seg_interp_approx (htVec 4) hv1_iv.1 hv2_iv.1 hax hbx,
           seg_interp_approx (htVec 4) hv1_iv.2 hv2_iv.2 hay hby⟩
  · change |(gridS : ℝ) * (w2 0 + (hexNorm 0) 0) - _| ≤ 2 ∧ |(gridS : ℝ) * (w2 1 + (hexNorm 0) 1) - _| ≤ 2
    dsimp [expectedVarId, σ]; dsimp [segEndpointIvs, ptIvAdd] at hax hay hbx hby
    rw [hw2_lin.1, hw2_lin.2]
    have hlin0 : (1 - tVec 2) * hv1 0 + tVec 2 * hv0 0 + (hexNorm 0) 0 =
        (1 - tVec 2) * (hv1 0 + (hexNorm 0) 0) + tVec 2 * (hv0 0 + (hexNorm 0) 0) := by ring
    have hlin1 : (1 - tVec 2) * hv1 1 + tVec 2 * hv0 1 + (hexNorm 0) 1 =
        (1 - tVec 2) * (hv1 1 + (hexNorm 0) 1) + tVec 2 * (hv0 1 + (hexNorm 0) 1) := by ring
    rw [hlin0, hlin1]
    rcases hexNormIv_sound 0 with ⟨hh0, hh1⟩
    exact ⟨seg_interp_approx (htVec 2) (ivAdd_sound hv1_iv.1 hh0) (ivAdd_sound hv0_iv.1 hh0) hax hbx,
           seg_interp_approx (htVec 2) (ivAdd_sound hv1_iv.2 hh1) (ivAdd_sound hv0_iv.2 hh1) hay hby⟩
  · change |(gridS : ℝ) * (w4 0 + (hexNorm 1) 0) - _| ≤ 2 ∧ |(gridS : ℝ) * (w4 1 + (hexNorm 1) 1) - _| ≤ 2
    dsimp [expectedVarId, σ]; dsimp [segEndpointIvs, ptIvAdd] at hax hay hbx hby
    rw [hw4_lin.1, hw4_lin.2]
    have hlin0 : (1 - tVec 4) * hv1 0 + tVec 4 * hv2 0 + (hexNorm 1) 0 =
        (1 - tVec 4) * (hv1 0 + (hexNorm 1) 0) + tVec 4 * (hv2 0 + (hexNorm 1) 0) := by ring
    have hlin1 : (1 - tVec 4) * hv1 1 + tVec 4 * hv2 1 + (hexNorm 1) 1 =
        (1 - tVec 4) * (hv1 1 + (hexNorm 1) 1) + tVec 4 * (hv2 1 + (hexNorm 1) 1) := by ring
    rw [hlin0, hlin1]
    rcases hexNormIv_sound 1 with ⟨hh0, hh1⟩
    exact ⟨seg_interp_approx (htVec 4) (ivAdd_sound hv1_iv.1 hh0) (ivAdd_sound hv2_iv.1 hh0) hax hbx,
           seg_interp_approx (htVec 4) (ivAdd_sound hv1_iv.2 hh1) (ivAdd_sound hv2_iv.2 hh1) hay hby⟩
  · change |(gridS : ℝ) * (w1 0 + (hexNorm 2) 0) - _| ≤ 2 ∧ |(gridS : ℝ) * (w1 1 + (hexNorm 2) 1) - _| ≤ 2
    dsimp [expectedVarId, σ]; dsimp [segEndpointIvs, ptIvAdd] at hax hay hbx hby
    rw [hw1_lin.1, hw1_lin.2]
    have hlin0 : (1 - tVec 1) * hv2 0 + tVec 1 * hv3 0 + (hexNorm 2) 0 =
        (1 - tVec 1) * (hv2 0 + (hexNorm 2) 0) + tVec 1 * (hv3 0 + (hexNorm 2) 0) := by ring
    have hlin1 : (1 - tVec 1) * hv2 1 + tVec 1 * hv3 1 + (hexNorm 2) 1 =
        (1 - tVec 1) * (hv2 1 + (hexNorm 2) 1) + tVec 1 * (hv3 1 + (hexNorm 2) 1) := by ring
    rw [hlin0, hlin1]
    rcases hexNormIv_sound 2 with ⟨hh0, hh1⟩
    exact ⟨seg_interp_approx (htVec 1) (ivAdd_sound hv2_iv.1 hh0) (ivAdd_sound hv3_iv.1 hh0) hax hbx,
           seg_interp_approx (htVec 1) (ivAdd_sound hv2_iv.2 hh1) (ivAdd_sound hv3_iv.2 hh1) hay hby⟩

/-! ## Isometric Stage Cover Invariant and Grid Pair Tree Verifiers -/

def IsoStageCover (planes : List RatHalfPlane) (K₀ : Set Plane) : Prop :=
  ∃ M : Plane ≃ᵢ Plane, InStageCover planes (M '' K₀)

lemma isoStageCover_of_inStageCover {planes : List RatHalfPlane} {K : Set Plane}
    (h : InStageCover planes K) : IsoStageCover planes K := by
  refine ⟨IsometryEquiv.refl Plane, ?_⟩
  have hid : (IsometryEquiv.refl Plane : Plane → Plane) '' K = K := by
    ext x; exact ⟨fun ⟨_, hy, hEq⟩ => hEq ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  rwa [hid]

lemma isoStageCover_trans {planes : List RatHalfPlane} {K : Set Plane}
    (M₁ : Plane ≃ᵢ Plane) (h : IsoStageCover planes (M₁ '' K)) :
    IsoStageCover planes K := by
  rcases h with ⟨M₂, hM₂⟩
  refine ⟨M₁.trans M₂, ?_⟩
  have himg : (M₁.trans M₂ : Plane → Plane) '' K = M₂ '' (M₁ '' K) := by
    rw [Set.image_image]; rfl
  rwa [himg]

lemma inStageCover_extend_auto
    {h_ut h_sl5 h_sl1 : RatHalfPlane}
    {n5Lo n1Lo : ℚ} {wave1 wave2 : List RatHalfPlane} {wits1 wits2 : List AutoPlaneWit}
    (hautoOk : verifyAutoPlanes h_sl5 h_sl1 n5Lo n1Lo wave1 wave2 wits1 wits2 = true)
    {extraPlanes : List RatHalfPlane} {K : Set Plane}
    (hCW : IsConstantWidthOne K)
    (hhex : ∀ m : Fin 6, supportFun K (hexNorm m) = 1 / 2)
    (hsub : K ⊆ polyOfHalfPlanes ([h_ut, h_sl5, h_sl1] ++ extraPlanes)) :
    InStageCover ((wave1 ++ wave2) ++ ([h_ut, h_sl5, h_sl1] ++ extraPlanes)) K := by
  have hsl5 : ∀ p ∈ K, evalHalfPlane h_sl5 p ≤ (h_sl5.rhs : ℝ) :=
    fun p hp => hsub hp h_sl5 (by simp)
  have hsl1 : ∀ p ∈ K, evalHalfPlane h_sl1 p ≤ (h_sl1.rhs : ℝ) :=
    fun p hp => hsub hp h_sl1 (by simp)
  have hauto := verifyAutoPlanes_sound hCW hhex hsl5 hsl1 hautoOk
  refine ⟨hCW, hhex, fun p hp h hh => ?_⟩
  rw [List.mem_append] at hh
  rcases hh with ha | he
  · exact hauto hp h ha
  · exact hsub hp h he

structure PairJobCert (α : Type) where
  segs : Fin 8 → SegSpec
  tree : CertNode α

def verifyOnePairJob {α : Type}
    (ym qi : (ℚ × ℚ) × (ℚ × ℚ)) (useSym : Bool)
    (basePlanes : Array (ℤ × ℤ × ℤ))
    (leafBuilder : (Fin 8 → SegSpec) → Box5 → Array (ℤ × ℤ × ℤ) → α → Bool)
    (job : PairJobCert α) : Bool :=
  verifySegSpecs ym.1 ym.2 qi.1 qi.2 job.segs &&
  verifyCertNodeOptSym useSym job.segs basePlanes (leafBuilder job.segs) initBox5 #[] job.tree

def verifyRowJobs {α : Type}
    (ym : (ℚ × ℚ) × (ℚ × ℚ)) (useSymFirst : Bool)
    (basePlanes : Array (ℤ × ℤ × ℤ))
    (leafBuilder : (Fin 8 → SegSpec) → Box5 → Array (ℤ × ℤ × ℤ) → α → Bool) :
    List ((ℚ × ℚ) × (ℚ × ℚ)) → List (PairJobCert α) → Bool
  | [], [] => true
  | qi :: qis, job :: jobs =>
    verifyOnePairJob ym qi useSymFirst basePlanes leafBuilder job &&
    verifyRowJobs ym false basePlanes leafBuilder qis jobs
  | _, _ => false

lemma verifyRowJobs_nosym_sound {α : Type} {GoalProp : Prop}
    {K' : Set Plane} (hK' : IsConstantWidthOne K')
    (hhex' : ∀ m : Fin 6, supportFun K' (hexNorm m) = 1 / 2)
    {basePlanes : Array (ℤ × ℤ × ℤ)}
    (hbase : ∀ p ∈ basePlanes.toList, ValidIntPlane K' p.1 p.2.1 p.2.2)
    {leafBuilder : (Fin 8 → SegSpec) → Box5 → Array (ℤ × ℤ × ℤ) → α → Bool}
    (hleaf : ∀ (segs : Fin 8 → SegSpec) (σ : Fin 5 → ℝ) (w : Fin 8 → Plane),
      ValidContactSystem segs K' σ w →
      ∀ (b' : Box5) (act : Array (ℤ × ℤ × ℤ)) (c : α),
        InBox5 σ b' →
        (∀ p ∈ act.toList, ValidIntPlane K' p.1 p.2.1 p.2.2) →
        leafBuilder segs b' act c = true → GoalProp)
    {ym qi : (ℚ × ℚ) × (ℚ × ℚ)}
    {ty tq : ℝ} (hty : ty ∈ Icc (0 : ℝ) 1) (htq : tq ∈ Icc (0 : ℝ) 1)
    (hy_mem : rhoMotion ((1 - ty) • mkPt (ym.1.1 : ℝ) (ym.1.2 : ℝ) + ty • mkPt (ym.2.1 : ℝ) (ym.2.2 : ℝ)) ∈ K')
    (hq_mem : (1 - tq) • mkPt (qi.1.1 : ℝ) (qi.1.2 : ℝ) + tq • mkPt (qi.2.1 : ℝ) (qi.2.2 : ℝ) ∈ K') :
    ∀ {qis : List ((ℚ × ℚ) × (ℚ × ℚ))} {jobs : List (PairJobCert α)},
      qi ∈ qis →
      verifyRowJobs ym false basePlanes leafBuilder qis jobs = true →
      GoalProp
  | [], _, hmem, _ => by simp at hmem
  | _ :: _, [], _, hok => by simp [verifyRowJobs] at hok
  | q0 :: qs, job :: js, hmem, hok => by
    unfold verifyRowJobs at hok
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨hhead, htail⟩
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hin
    · unfold verifyOnePairJob at hhead
      simp only [Bool.and_eq_true] at hhead
      rcases hhead with ⟨hsegOk, htreeOk⟩
      rcases exists_validContactSystem hK' hhex' hty htq hy_mem hq_mem hsegOk with ⟨σ, w, hsys, hbox, _, _⟩
      exact verifyCertNodeOptSym_sound hK' hsys (by intro h; simp at h) hbase
        (hleaf job.segs σ w hsys) job.tree initBox5 hbox #[] (by intro _ h; cases h) htreeOk
    · exact verifyRowJobs_nosym_sound hK' hhex' hbase hleaf hty htq hy_mem hq_mem hin htail

def verifyRectGrid {α : Type}
    (basePlanes : Array (ℤ × ℤ × ℤ))
    (leafBuilder : (Fin 8 → SegSpec) → Box5 → Array (ℤ × ℤ × ℤ) → α → Bool)
    (qiSegs : List ((ℚ × ℚ) × (ℚ × ℚ))) :
    List ((ℚ × ℚ) × (ℚ × ℚ)) → List (List (PairJobCert α)) → Bool
  | [], [] => true
  | ym :: yms, row :: rows =>
    verifyRowJobs ym false basePlanes leafBuilder qiSegs row &&
    verifyRectGrid basePlanes leafBuilder qiSegs yms rows
  | _, _ => false

lemma verifyRectGrid_sound {α : Type} {GoalProp : Prop}
    {K' : Set Plane} (hK' : IsConstantWidthOne K')
    (hhex' : ∀ m : Fin 6, supportFun K' (hexNorm m) = 1 / 2)
    {basePlanes : Array (ℤ × ℤ × ℤ)}
    (hbase : ∀ p ∈ basePlanes.toList, ValidIntPlane K' p.1 p.2.1 p.2.2)
    {leafBuilder : (Fin 8 → SegSpec) → Box5 → Array (ℤ × ℤ × ℤ) → α → Bool}
    (hleaf : ∀ (segs : Fin 8 → SegSpec) (σ : Fin 5 → ℝ) (w : Fin 8 → Plane),
      ValidContactSystem segs K' σ w →
      ∀ (b' : Box5) (act : Array (ℤ × ℤ × ℤ)) (c : α),
        InBox5 σ b' →
        (∀ p ∈ act.toList, ValidIntPlane K' p.1 p.2.1 p.2.2) →
        leafBuilder segs b' act c = true → GoalProp)
    {ym qi : (ℚ × ℚ) × (ℚ × ℚ)} {qiSegs : List ((ℚ × ℚ) × (ℚ × ℚ))}
    (hqi : qi ∈ qiSegs)
    {ty tq : ℝ} (hty : ty ∈ Icc (0 : ℝ) 1) (htq : tq ∈ Icc (0 : ℝ) 1)
    (hy_mem : rhoMotion ((1 - ty) • mkPt (ym.1.1 : ℝ) (ym.1.2 : ℝ) + ty • mkPt (ym.2.1 : ℝ) (ym.2.2 : ℝ)) ∈ K')
    (hq_mem : (1 - tq) • mkPt (qi.1.1 : ℝ) (qi.1.2 : ℝ) + tq • mkPt (qi.2.1 : ℝ) (qi.2.2 : ℝ) ∈ K') :
    ∀ {ymSegs : List ((ℚ × ℚ) × (ℚ × ℚ))} {rows : List (List (PairJobCert α))},
      ym ∈ ymSegs →
      verifyRectGrid basePlanes leafBuilder qiSegs ymSegs rows = true →
      GoalProp
  | [], _, hmem, _ => by simp at hmem
  | _ :: _, [], _, hok => by simp [verifyRectGrid] at hok
  | y0 :: ys, row :: rs, hmem, hok => by
    unfold verifyRectGrid at hok
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨hhead, htail⟩
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hin
    · exact verifyRowJobs_nosym_sound hK' hhex' hbase hleaf hty htq hy_mem hq_mem hqi hhead
    · exact verifyRectGrid_sound hK' hhex' hbase hleaf hqi hty htq hy_mem hq_mem hin htail
def verifyUpperTriGrid {α : Type}
    (basePlanes : Array (ℤ × ℤ × ℤ))
    (leafBuilder : (Fin 8 → SegSpec) → Box5 → Array (ℤ × ℤ × ℤ) → α → Bool) :
    List ((ℚ × ℚ) × (ℚ × ℚ)) → List (List (PairJobCert α)) → Bool
  | [], [] => true
  | s :: ss, row :: rows =>
    verifyRowJobs s true basePlanes leafBuilder (s :: ss) row &&
    verifyUpperTriGrid basePlanes leafBuilder ss rows
  | _, _ => false

lemma verifyUpperTriGrid_sound {α : Type} {GoalProp : Prop}
    {K : Set Plane} (hK : IsConstantWidthOne K)
    (hhex : ∀ m : Fin 6, supportFun K (hexNorm m) = 1 / 2)
    {basePlanes : Array (ℤ × ℤ × ℤ)}
    (hbaseK : ∀ p ∈ basePlanes.toList, ValidIntPlane K p.1 p.2.1 p.2.2)
    (hbaseRho : ∀ p ∈ basePlanes.toList, ValidIntPlane (rhoMotion '' K) p.1 p.2.1 p.2.2)
    {leafBuilder : (Fin 8 → SegSpec) → Box5 → Array (ℤ × ℤ × ℤ) → α → Bool}
    (hleafK : ∀ (segs : Fin 8 → SegSpec) (σ : Fin 5 → ℝ) (w : Fin 8 → Plane),
      ValidContactSystem segs K σ w →
      ∀ (b' : Box5) (act : Array (ℤ × ℤ × ℤ)) (c : α),
        InBox5 σ b' → (∀ p ∈ act.toList, ValidIntPlane K p.1 p.2.1 p.2.2) →
        leafBuilder segs b' act c = true → GoalProp)
    (hleafRho : ∀ (segs : Fin 8 → SegSpec) (σ : Fin 5 → ℝ) (w : Fin 8 → Plane),
      ValidContactSystem segs (rhoMotion '' K) σ w →
      ∀ (b' : Box5) (act : Array (ℤ × ℤ × ℤ)) (c : α),
        InBox5 σ b' → (∀ p ∈ act.toList, ValidIntPlane (rhoMotion '' K) p.1 p.2.1 p.2.2) →
        leafBuilder segs b' act c = true → GoalProp)
    {segY segQ : (ℚ × ℚ) × (ℚ × ℚ)}
    {ty tq : ℝ} (hty : ty ∈ Icc (0 : ℝ) 1) (htq : tq ∈ Icc (0 : ℝ) 1)
    (hpY : (1 - ty) • mkPt (segY.1.1 : ℝ) (segY.1.2 : ℝ) + ty • mkPt (segY.2.1 : ℝ) (segY.2.2 : ℝ) ∈ K)
    (hpQ : (1 - tq) • mkPt (segQ.1.1 : ℝ) (segQ.1.2 : ℝ) + tq • mkPt (segQ.2.1 : ℝ) (segQ.2.2 : ℝ) ∈ rhoMotion '' K) :
    ∀ {segsList : List ((ℚ × ℚ) × (ℚ × ℚ))} {rows : List (List (PairJobCert α))},
      segY ∈ segsList → segQ ∈ segsList →
      verifyUpperTriGrid basePlanes leafBuilder segsList rows = true →
      GoalProp
  | [], _, hmY, _, _ => by simp at hmY
  | _ :: _, [], _, _, hok => by simp [verifyUpperTriGrid] at hok
  | s :: ss, row :: rows, hmY, hmQ, hok => by
    unfold verifyUpperTriGrid at hok
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨hrow, hrest⟩
    rcases rhoMotion_inscribed_regularHexagon hK hhex with ⟨hK_rho, hhex_rho⟩
    have hy_in_rho : rhoMotion ((1 - ty) • mkPt (segY.1.1 : ℝ) (segY.1.2 : ℝ) + ty • mkPt (segY.2.1 : ℝ) (segY.2.2 : ℝ)) ∈ rhoMotion '' K :=
      ⟨_, hpY, rfl⟩
    have hq_in_K : rhoMotion ((1 - tq) • mkPt (segQ.1.1 : ℝ) (segQ.1.2 : ℝ) + tq • mkPt (segQ.2.1 : ℝ) (segQ.2.2 : ℝ)) ∈ K := by
      have : rhoMotion ((1 - tq) • mkPt (segQ.1.1 : ℝ) (segQ.1.2 : ℝ) + tq • mkPt (segQ.2.1 : ℝ) (segQ.2.2 : ℝ)) ∈ rhoMotion '' (rhoMotion '' K) :=
        ⟨_, hpQ, rfl⟩
      rwa [rhoMotion_image_involutive] at this
    cases row with
    | nil => simp [verifyRowJobs] at hrow
    | cons jobDiag jobsOff =>
      unfold verifyRowJobs at hrow
      simp only [Bool.and_eq_true] at hrow
      rcases hrow with ⟨hdiagOk, hoffOk⟩
      simp only [List.mem_cons] at hmY hmQ
      rcases hmY with rfl | hmY_tl
      · rcases hmQ with rfl | hmQ_tl
        · -- Diagonal `(s, s)`: split on `ty ≤ tq` vs `tq ≤ ty`!
          unfold verifyOnePairJob at hdiagOk
          simp only [Bool.and_eq_true] at hdiagOk
          rcases hdiagOk with ⟨hsegOk, htreeOk⟩
          rcases le_total ty tq with hle | hge
          · rcases exists_validContactSystem hK_rho hhex_rho hty htq hy_in_rho hpQ hsegOk with ⟨σ, w, hsys, hbox, hσ0, hσ3⟩
            have hsymσ : true = true → σ 3 ≤ σ 0 := fun _ => by
              rw [hσ3, hσ0]; exact mul_le_mul_of_nonneg_left hle gridS_real_pos.le
            exact verifyCertNodeOptSym_sound hK_rho hsys hsymσ hbaseRho
              (hleafRho jobDiag.segs σ w hsys) jobDiag.tree initBox5 hbox #[] (by intro _ h; cases h) htreeOk
          · rcases exists_validContactSystem hK hhex htq hty hq_in_K hpY hsegOk with ⟨σ, w, hsys, hbox, hσ0, hσ3⟩
            have hsymσ : true = true → σ 3 ≤ σ 0 := fun _ => by
              rw [hσ3, hσ0]; exact mul_le_mul_of_nonneg_left hge gridS_real_pos.le
            exact verifyCertNodeOptSym_sound hK hsys hsymσ hbaseK
              (hleafK jobDiag.segs σ w hsys) jobDiag.tree initBox5 hbox #[] (by intro _ h; cases h) htreeOk
        · -- Off-diagonal `(s, segQ ∈ ss)` in `rhoMotion '' K`:
          exact verifyRowJobs_nosym_sound hK_rho hhex_rho hbaseRho hleafRho hty htq hy_in_rho hpQ hmQ_tl hoffOk
      · rcases hmQ with rfl | hmQ_tl
        · -- Swapped off-diagonal `(segY ∈ ss, s)` -> `(s, segY)` in `K`!
          exact verifyRowJobs_nosym_sound hK hhex hbaseK hleafK htq hty hq_in_K hpY hmY_tl hoffOk
        · exact verifyUpperTriGrid_sound hK hhex hbaseK hbaseRho hleafK hleafRho hty htq hpY hpQ hmY_tl hmQ_tl hrest

/-! ## Stage-0 Pure Exclusion Bootstrap and Single-Step Nested Stage Verifier -/

structure Stage0Cert where
  chain0 : List (ℚ × ℚ)
  crossL0 : List (Nat × ℚ × ℚ)
  crossR0 : List (Nat × ℚ × ℚ)
  sl5S : ℚ
  sl1S : ℚ
  ffWits0 : List FirstFailureSegWit
  rows : List (List (PairJobCert Unit))

def verifyStage0 (h_ut h_sl5 h_sl1 : RatHalfPlane) (autoPlanes fan0 : List RatHalfPlane)
    (cert : Stage0Cert) : Bool :=
  let p0 := autoPlanes ++ [h_ut, h_sl5, h_sl1]
  verifyChainCrossing p0 fan0 cert.chain0 cert.crossL0 cert.crossR0 &&
  verifyFirstFailureChain h_ut h_sl5 h_sl1 cert.sl5S cert.sl1S cert.chain0 cert.ffWits0 &&
  verifyUpperTriGrid #[] (fun _ _ _ _ => false) (List.zip cert.chain0 cert.chain0.tail) cert.rows

theorem verifyStage0_sound
    {h_ut h_sl5 h_sl1 : RatHalfPlane}
    {n5Lo n1Lo : ℚ} {wave1 wave2 : List RatHalfPlane} {wits1 wits2 : List AutoPlaneWit}
    (hautoOk : verifyAutoPlanes h_sl5 h_sl1 n5Lo n1Lo wave1 wave2 wits1 wits2 = true)
    {prop10Cert : Prop10Cert}
    (hprop10Ok : verifyProp10 h_ut h_sl5 h_sl1 (wave1 ++ wave2) prop10Cert = true)
    {fan0 : List RatHalfPlane} {cert : Stage0Cert}
    (hok : verifyStage0 h_ut h_sl5 h_sl1 (wave1 ++ wave2) fan0 cert = true)
    {K₀ : Set Plane} (hK₀ : IsConstantWidthOne K₀) :
    IsoStageCover (((wave1 ++ wave2) ++ [h_ut, h_sl5, h_sl1]) ++ fan0) K₀ := by
  unfold verifyStage0 at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨hcrossOk, hffOk⟩, hgridOk⟩
  set p0 : List RatHalfPlane := (wave1 ++ wave2) ++ [h_ut, h_sl5, h_sl1]
  rcases verifyProp10_sound hautoOk hprop10Ok hK₀ with ⟨M₀, hK_core⟩
  refine isoStageCover_trans M₀ ?_
  set K : Set Plane := M₀ '' K₀
  have hK_p0 : InStageCover p0 K := by
    have h := inStageCover_extend_auto hautoOk (extraPlanes := []) hK_core.1 hK_core.2.1
      (by simpa using hK_core.2.2)
    simpa [p0] using h
  by_cases hK_fan : K ⊆ polyOfHalfPlanes (p0 ++ fan0)
  · exact isoStageCover_of_inStageCover ⟨hK_p0.1, hK_p0.2.1, hK_fan⟩
  · rcases verifyChainCrossing_sound hK_p0.1.convex (inStageCover_zero_mem hK_p0)
      (inStageCover_box hK_p0) hK_p0.2.2 hK_fan hcrossOk
      with ⟨u1, v1, huv1, t1, ht1, hp1⟩
    have hKr_core := verifyFirstFailureChain_sound hffOk hK_p0.1 hK_p0.2.1 huv1 ht1 hp1
    have hKr_p0 : InStageCover p0 (rhoMotion '' K) := by
      have h := inStageCover_extend_auto hautoOk (extraPlanes := []) hKr_core.1 hKr_core.2.1
        (by simpa using hKr_core.2.2)
      simpa [p0] using h
    by_cases hKr_fan : rhoMotion '' K ⊆ polyOfHalfPlanes (p0 ++ fan0)
    · exact isoStageCover_trans rhoMotion (isoStageCover_of_inStageCover ⟨hKr_p0.1, hKr_p0.2.1, hKr_fan⟩)
    · rcases verifyChainCrossing_sound hKr_p0.1.convex (inStageCover_zero_mem hKr_p0)
        (inStageCover_box hKr_p0) hKr_p0.2.2 hKr_fan hcrossOk
        with ⟨u2, v2, huv2, t2, ht2, hp2⟩
      exact False.elim (verifyUpperTriGrid_sound (GoalProp := False) (segY := (u1, v1)) (segQ := (u2, v2))
        hK_p0.1 hK_p0.2.1 (by intro _ h; cases h) (by intro _ h; cases h)
        (by intro _ _ _ _ _ _ _ _ _ h; simp at h) (by intro _ _ _ _ _ _ _ _ _ h; simp at h)
        ht1 ht2 hp1 hp2 huv1 huv2 hgridOk)
structure NestedStageCert where
  cutPlanes : List RatHalfPlane
  kFailVerts : List (ℚ × ℚ)
  kCrossL : List (Nat × ℚ × ℚ)
  kCrossR : List (Nat × ℚ × ℚ)
  sl5S : ℚ
  sl1S : ℚ
  ffWits : List FirstFailureSegWit
  prevFullVerts : List (ℚ × ℚ)
  pCrossL : List (Nat × ℚ × ℚ)
  pCrossR : List (Nat × ℚ × ℚ)
  sideWits : List SideChoicesWitness
  sideTable : List SideChoices
  baseIntB0 : Array (ℤ × ℤ × ℤ)
  baseWitsB0 : List (Bool × Nat × ℚ)
  baseIntB1 : Array (ℤ × ℤ × ℤ)
  baseWitsB1 : List (Bool × Nat × ℚ)
  rowsB0 : List (List (PairJobCert PlacementCert))
  rowsB1 : List (List (PairJobCert PlacementCert))

def verifyNestedStage (h_ut h_sl5 h_sl1 : RatHalfPlane)
    (autoPlanes prevFan curFan : List RatHalfPlane) (cert : NestedStageCert) : Bool :=
  let p0 := autoPlanes ++ [h_ut, h_sl5, h_sl1]
  let pPrev := p0 ++ prevFan
  let stageTarget := [h_ut, h_sl5, h_sl1] ++ curFan
  curFan.all (fun h => decide (h ∈ prevFan) || decide (h ∈ cert.cutPlanes)) &&
  verifySideChoicesTable stageTarget cert.sideWits cert.sideTable &&
  verifyChainCrossing pPrev cert.cutPlanes cert.kFailVerts cert.kCrossL cert.kCrossR &&
  verifyFirstFailureChain h_ut h_sl5 h_sl1 cert.sl5S cert.sl1S cert.kFailVerts cert.ffWits &&
  verifyChainCrossing p0 prevFan cert.prevFullVerts cert.pCrossL cert.pCrossR &&
  verifyBasePlanes p0 pPrev cert.baseIntB0.toList cert.baseWitsB0 &&
  verifyBasePlanes pPrev pPrev cert.baseIntB1.toList cert.baseWitsB1 &&
  verifyRectGrid cert.baseIntB0
    (fun segs b act c => verifyPlacementLeaf segs cert.sideTable cert.baseIntB0 b act c)
    (List.zip cert.prevFullVerts cert.prevFullVerts.tail)
    (List.zip cert.kFailVerts cert.kFailVerts.tail)
    cert.rowsB0 &&
  verifyUpperTriGrid cert.baseIntB1
    (fun segs b act c => verifyPlacementLeaf segs cert.sideTable cert.baseIntB1 b act c)
    (List.zip cert.kFailVerts cert.kFailVerts.tail)
    cert.rowsB1

theorem verifyNestedStage_sound
    {h_ut h_sl5 h_sl1 : RatHalfPlane}
    {n5Lo n1Lo : ℚ} {wave1 wave2 : List RatHalfPlane} {wits1 wits2 : List AutoPlaneWit}
    (hautoOk : verifyAutoPlanes h_sl5 h_sl1 n5Lo n1Lo wave1 wave2 wits1 wits2 = true)
    {prevFan curFan : List RatHalfPlane} {cert : NestedStageCert}
    (hok : verifyNestedStage h_ut h_sl5 h_sl1 (wave1 ++ wave2) prevFan curFan cert = true)
    {K₀ : Set Plane}
    (hprev : IsoStageCover (((wave1 ++ wave2) ++ [h_ut, h_sl5, h_sl1]) ++ prevFan) K₀) :
    IsoStageCover (((wave1 ++ wave2) ++ [h_ut, h_sl5, h_sl1]) ++ curFan) K₀ := by
  unfold verifyNestedStage at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨hmemOk, hsideOk⟩, hkCrossOk⟩, hffOk⟩, hpCrossOk⟩, hb0Ok⟩, hb1Ok⟩, hgridB0⟩, hgridB1⟩
  set p0 : List RatHalfPlane := (wave1 ++ wave2) ++ [h_ut, h_sl5, h_sl1]
  set pPrev : List RatHalfPlane := p0 ++ prevFan
  set stageTarget : List RatHalfPlane := [h_ut, h_sl5, h_sl1] ++ curFan
  have hvalidSides := verifySideChoicesTable_sound stageTarget cert.sideWits cert.sideTable hsideOk
  rw [List.all_eq_true] at hmemOk
  have hcombine : ∀ {S : Set Plane}, S ⊆ polyOfHalfPlanes (pPrev ++ cert.cutPlanes) →
      S ⊆ polyOfHalfPlanes (p0 ++ curFan) := by
    intro S hS p hp h hh
    rw [List.mem_append] at hh
    rcases hh with hp0 | hcur
    · exact hS hp h (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hp0))))
    · have hmc := hmemOk h hcur
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hmc
      rcases hmc with hpr | hcut
      · exact hS hp h (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hpr))))
      · exact hS hp h (List.mem_append.mpr (Or.inr hcut))
  have hupgrade : ∀ {K'' : Set Plane}, IsConstantWidthOne K'' →
      (∀ m : Fin 6, supportFun K'' (hexNorm m) = 1 / 2) →
      K'' ⊆ polyOfHalfPlanes stageTarget →
      InStageCover (p0 ++ curFan) K'' := by
    intro K'' hCW'' hhex'' hsub''
    have h := inStageCover_extend_auto hautoOk hCW'' hhex'' hsub''
    simpa only [p0, stageTarget, List.append_assoc] using h
  rcases hprev with ⟨M₀, hK_cov⟩
  refine isoStageCover_trans M₀ ?_
  set K : Set Plane := M₀ '' K₀
  by_cases hK_cut : K ⊆ polyOfHalfPlanes (pPrev ++ cert.cutPlanes)
  · exact isoStageCover_of_inStageCover ⟨hK_cov.1, hK_cov.2.1, hcombine hK_cut⟩
  · rcases verifyChainCrossing_sound hK_cov.1.convex (inStageCover_zero_mem hK_cov)
      (inStageCover_box hK_cov) hK_cov.2.2 hK_cut hkCrossOk
      with ⟨u1, v1, huv1, t1, ht1, hp1⟩
    have hKr_core := verifyFirstFailureChain_sound hffOk hK_cov.1 hK_cov.2.1 huv1 ht1 hp1
    have hKr_p0 : InStageCover p0 (rhoMotion '' K) := by
      have h := inStageCover_extend_auto hautoOk (extraPlanes := []) hKr_core.1 hKr_core.2.1
        (by simpa using hKr_core.2.2)
      simpa [p0] using h
    have hrho_img_K : rhoMotion '' (rhoMotion '' K) = K := rhoMotion_image_involutive K
    by_cases hKr_prev : rhoMotion '' K ⊆ polyOfHalfPlanes pPrev
    · -- Case B1: both `K` and `rhoMotion '' K` satisfy `pPrev`!
      have hKr_cov : InStageCover pPrev (rhoMotion '' K) := ⟨hKr_p0.1, hKr_p0.2.1, hKr_prev⟩
      by_cases hKr_cut : rhoMotion '' K ⊆ polyOfHalfPlanes (pPrev ++ cert.cutPlanes)
      · exact isoStageCover_trans rhoMotion
          (isoStageCover_of_inStageCover ⟨hKr_cov.1, hKr_cov.2.1, hcombine hKr_cut⟩)
      · rcases verifyChainCrossing_sound hKr_cov.1.convex (inStageCover_zero_mem hKr_cov)
          (inStageCover_box hKr_cov) hKr_cov.2.2 hKr_cut hkCrossOk
          with ⟨u2, v2, huv2, t2, ht2, hp2⟩
        have hb1_K := verifyBasePlanes_sound (inStageCover_box hK_cov) hK_cov.2.2 hKr_prev
          cert.baseIntB1.toList cert.baseWitsB1 hb1Ok
        have hb1_Kr := verifyBasePlanes_sound (inStageCover_box hKr_cov) hKr_prev
          (by rw [hrho_img_K]; exact hK_cov.2.2) cert.baseIntB1.toList cert.baseWitsB1 hb1Ok
        exact verifyUpperTriGrid_sound (GoalProp := IsoStageCover (p0 ++ curFan) K) (segY := (u1, v1)) (segQ := (u2, v2))
          hK_cov.1 hK_cov.2.1 hb1_K hb1_Kr
          (fun segs σ w hsys b' act c hb' hact hleafOk => by
            rcases verifyPlacementLeaf_sound hK_cov.1 hK_cov.2.1 hsys hb' hb1_K hact
              stageTarget cert.sideTable hvalidSides c hleafOk with ⟨M, hCW_M, hhex_M, hsub_M⟩
            exact ⟨M, hupgrade hCW_M hhex_M hsub_M⟩)
          (fun segs σ w hsys b' act c hb' hact hleafOk => by
            rcases verifyPlacementLeaf_sound hKr_cov.1 hKr_cov.2.1 hsys hb' hb1_Kr hact
              stageTarget cert.sideTable hvalidSides c hleafOk with ⟨M, hCW_M, hhex_M, hsub_M⟩
            exact isoStageCover_trans rhoMotion ⟨M, hupgrade hCW_M hhex_M hsub_M⟩)
          ht1 ht2 hp1 hp2 huv1 huv2 hgridB1
    · -- Case B0: `rhoMotion '' K` fails `pPrev`, so it crosses `prevFullVerts`!
      rcases verifyChainCrossing_sound hKr_p0.1.convex (inStageCover_zero_mem hKr_p0)
        (inStageCover_box hKr_p0) hKr_p0.2.2 hKr_prev hpCrossOk
        with ⟨u2, v2, huv2, t2, ht2, hp2⟩
      have hb0_Kr := verifyBasePlanes_sound (inStageCover_box hKr_p0) hKr_p0.2.2
        (by rw [hrho_img_K]; exact hK_cov.2.2) cert.baseIntB0.toList cert.baseWitsB0 hb0Ok
      have hy_in_Kr : rhoMotion ((1 - t1) • mkPt (u1.1 : ℝ) (u1.2 : ℝ) + t1 • mkPt (v1.1 : ℝ) (v1.2 : ℝ)) ∈ rhoMotion '' K :=
        ⟨_, hp1, rfl⟩
      exact verifyRectGrid_sound (GoalProp := IsoStageCover (p0 ++ curFan) K) (ym := (u1, v1)) (qi := (u2, v2))
        hKr_p0.1 hKr_p0.2.1 hb0_Kr
        (fun segs σ w hsys b' act c hb' hact hleafOk => by
          rcases verifyPlacementLeaf_sound hKr_p0.1 hKr_p0.2.1 hsys hb' hb0_Kr hact
            stageTarget cert.sideTable hvalidSides c hleafOk with ⟨M, hCW_M, hhex_M, hsub_M⟩
          exact isoStageCover_trans rhoMotion ⟨M, hupgrade hCW_M hhex_M hsub_M⟩)
        huv2 ht1 ht2 hy_in_Kr hp2 huv1 hgridB0

/-! ## Telescoped Multi-Layer Stage Verifier -/

structure TelescopedB0Layer where
  newPlanes : List RatHalfPlane
  failVerts : List (ℚ × ℚ)
  crossL : List (Nat × ℚ × ℚ)
  crossR : List (Nat × ℚ × ℚ)
  baseInt : Array (ℤ × ℤ × ℤ)
  baseWits : List (Bool × Nat × ℚ)
  rows : List (List (PairJobCert PlacementCert))

def collectB0Planes : List RatHalfPlane → List TelescopedB0Layer → List RatHalfPlane
  | pCur, [] => pCur
  | pCur, L :: Ls => collectB0Planes (pCur ++ L.newPlanes) Ls

def verifyTelescopedB0
    (pPrev : List RatHalfPlane)
    (kFailSegs : List ((ℚ × ℚ) × (ℚ × ℚ)))
    (sideTable : List SideChoices) :
    List RatHalfPlane → List TelescopedB0Layer → Bool
  | _, [] => true
  | pCur, L :: Ls =>
    verifyChainCrossing pCur L.newPlanes L.failVerts L.crossL L.crossR &&
    verifyBasePlanes pCur pPrev L.baseInt.toList L.baseWits &&
    verifyRectGrid L.baseInt
      (fun segs b act c => verifyPlacementLeaf segs sideTable L.baseInt b act c)
      (List.zip L.failVerts L.failVerts.tail)
      kFailSegs
      L.rows &&
    verifyTelescopedB0 pPrev kFailSegs sideTable (pCur ++ L.newPlanes) Ls

private lemma verifyTelescopedB0_sound {GoalProp : Prop}
    {K' : Set Plane} (hK' : IsConstantWidthOne K')
    (hhex' : ∀ m : Fin 6, supportFun K' (hexNorm m) = 1 / 2)
    {stageTarget : List RatHalfPlane} {sideTable : List SideChoices}
    (hvalidSides : List.Forall₂ ValidSideChoices stageTarget sideTable)
    (hplaced : ∀ (M : Plane ≃ᵢ Plane),
      IsConstantWidthOne (M '' K') →
      (∀ m : Fin 6, supportFun (M '' K') (hexNorm m) = 1 / 2) →
      M '' K' ⊆ polyOfHalfPlanes stageTarget → GoalProp)
    {pPrev : List RatHalfPlane} (hrhoPrev : rhoMotion '' K' ⊆ polyOfHalfPlanes pPrev)
    {u1 v1 : ℚ × ℚ} {kFailSegs : List ((ℚ × ℚ) × (ℚ × ℚ))} (huv1 : (u1, v1) ∈ kFailSegs)
    {t1 : ℝ} (ht1 : t1 ∈ Icc (0 : ℝ) 1)
    (hy_in_K' : rhoMotion ((1 - t1) • mkPt (u1.1 : ℝ) (u1.2 : ℝ) + t1 • mkPt (v1.1 : ℝ) (v1.2 : ℝ)) ∈ K') :
    ∀ {pCur : List RatHalfPlane} {layers : List TelescopedB0Layer},
      K' ⊆ polyOfHalfPlanes pCur →
      verifyTelescopedB0 pPrev kFailSegs sideTable pCur layers = true →
      GoalProp ∨ K' ⊆ polyOfHalfPlanes (collectB0Planes pCur layers)
  | _, [], hcur, _ => Or.inr hcur
  | pCur, L :: Ls, hcur, hok => by
    unfold verifyTelescopedB0 at hok
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨⟨⟨hcrossOk, hbaseOk⟩, hgridOk⟩, htailOk⟩
    have hcovCur : InStageCover pCur K' := ⟨hK', hhex', hcur⟩
    by_cases hnext : K' ⊆ polyOfHalfPlanes (pCur ++ L.newPlanes)
    · exact verifyTelescopedB0_sound hK' hhex' hvalidSides hplaced hrhoPrev huv1 ht1 hy_in_K'
        (pCur := pCur ++ L.newPlanes) hnext htailOk
    · rcases verifyChainCrossing_sound hK'.convex (inStageCover_zero_mem hcovCur)
        (inStageCover_box hcovCur) hcur hnext hcrossOk
        with ⟨u2, v2, huv2, t2, ht2, hp2⟩
      have hbase_K' := verifyBasePlanes_sound (inStageCover_box hcovCur) hcur hrhoPrev
        L.baseInt.toList L.baseWits hbaseOk
      refine Or.inl (verifyRectGrid_sound (GoalProp := GoalProp) (ym := (u1, v1)) (qi := (u2, v2))
        hK' hhex' hbase_K'
        (fun segs σ w hsys b' act c hb' hact hleafOk => by
          rcases verifyPlacementLeaf_sound hK' hhex' hsys hb' hbase_K' hact
            stageTarget sideTable hvalidSides c hleafOk with ⟨M, hCW_M, hhex_M, hsub_M⟩
          exact hplaced M hCW_M hhex_M hsub_M)
        huv2 ht1 ht2 hy_in_K' hp2 huv1 hgridOk)

structure TelescopedStageCert where
  cutPlanes : List RatHalfPlane
  subsetWits : List (List (Nat × ℚ))
  kFailVerts : List (ℚ × ℚ)
  kCrossL : List (Nat × ℚ × ℚ)
  kCrossR : List (Nat × ℚ × ℚ)
  sl5S : ℚ
  sl1S : ℚ
  ffWits : List FirstFailureSegWit
  sideWits : List SideChoicesWitness
  sideTable : List SideChoices
  b0Layers : List TelescopedB0Layer
  baseIntB1 : Array (ℤ × ℤ × ℤ)
  baseWitsB1 : List (Bool × Nat × ℚ)
  rowsB1 : List (List (PairJobCert PlacementCert))

def verifyTelescopedStage (h_ut h_sl5 h_sl1 : RatHalfPlane)
    (autoPlanes curFan : List RatHalfPlane) (cert : TelescopedStageCert) : Bool :=
  let p0 := autoPlanes ++ [h_ut, h_sl5, h_sl1]
  let pPrev := collectB0Planes p0 cert.b0Layers
  let pNext := pPrev ++ cert.cutPlanes
  let stageTarget := [h_ut, h_sl5, h_sl1] ++ curFan
  let kFailSegs := List.zip cert.kFailVerts cert.kFailVerts.tail
  verifyPolySubset (p0 ++ curFan) pNext cert.subsetWits &&
  verifySideChoicesTable stageTarget cert.sideWits cert.sideTable &&
  verifyChainCrossing pPrev cert.cutPlanes cert.kFailVerts cert.kCrossL cert.kCrossR &&
  verifyFirstFailureChain h_ut h_sl5 h_sl1 cert.sl5S cert.sl1S cert.kFailVerts cert.ffWits &&
  verifyTelescopedB0 pPrev kFailSegs cert.sideTable p0 cert.b0Layers &&
  verifyBasePlanes pPrev pPrev cert.baseIntB1.toList cert.baseWitsB1 &&
  verifyUpperTriGrid cert.baseIntB1
    (fun segs b act c => verifyPlacementLeaf segs cert.sideTable cert.baseIntB1 b act c)
    kFailSegs
    cert.rowsB1

theorem verifyTelescopedStage_sound
    {h_ut h_sl5 h_sl1 : RatHalfPlane}
    {n5Lo n1Lo : ℚ} {wave1 wave2 : List RatHalfPlane} {wits1 wits2 : List AutoPlaneWit}
    (hautoOk : verifyAutoPlanes h_sl5 h_sl1 n5Lo n1Lo wave1 wave2 wits1 wits2 = true)
    {curFan : List RatHalfPlane} {cert : TelescopedStageCert}
    (hok : verifyTelescopedStage h_ut h_sl5 h_sl1 (wave1 ++ wave2) curFan cert = true)
    {K₀ : Set Plane}
    (hprev : IsoStageCover (collectB0Planes ((wave1 ++ wave2) ++ [h_ut, h_sl5, h_sl1]) cert.b0Layers) K₀) :
    IsoStageCover (collectB0Planes ((wave1 ++ wave2) ++ [h_ut, h_sl5, h_sl1]) cert.b0Layers ++ cert.cutPlanes) K₀ := by
  unfold verifyTelescopedStage at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨hsubOk, hsideOk⟩, hkCrossOk⟩, hffOk⟩, hb0Ok⟩, hb1Ok⟩, hgridB1⟩
  set p0 : List RatHalfPlane := (wave1 ++ wave2) ++ [h_ut, h_sl5, h_sl1]
  set pPrev : List RatHalfPlane := collectB0Planes p0 cert.b0Layers
  set pNext : List RatHalfPlane := pPrev ++ cert.cutPlanes
  set stageTarget : List RatHalfPlane := [h_ut, h_sl5, h_sl1] ++ curFan
  have hvalidSides := verifySideChoicesTable_sound stageTarget cert.sideWits cert.sideTable hsideOk
  have hupgrade : ∀ {K'' : Set Plane}, IsConstantWidthOne K'' →
      (∀ m : Fin 6, supportFun K'' (hexNorm m) = 1 / 2) →
      K'' ⊆ polyOfHalfPlanes stageTarget →
      InStageCover pNext K'' := by
    intro K'' hCW'' hhex'' hsub''
    have h1 : InStageCover (p0 ++ curFan) K'' := by
      have h := inStageCover_extend_auto hautoOk hCW'' hhex'' hsub''
      simpa only [p0, stageTarget, List.append_assoc] using h
    exact ⟨hCW'', hhex'', verifyPolySubset_sound (inStageCover_box h1) h1.2.2 hsubOk⟩
  rcases hprev with ⟨M₀, hK_cov⟩
  refine isoStageCover_trans M₀ ?_
  set K : Set Plane := M₀ '' K₀
  by_cases hK_cut : K ⊆ polyOfHalfPlanes pNext
  · exact isoStageCover_of_inStageCover ⟨hK_cov.1, hK_cov.2.1, hK_cut⟩
  · rcases verifyChainCrossing_sound hK_cov.1.convex (inStageCover_zero_mem hK_cov)
      (inStageCover_box hK_cov) hK_cov.2.2 hK_cut hkCrossOk
      with ⟨u1, v1, huv1, t1, ht1, hp1⟩
    have hKr_core := verifyFirstFailureChain_sound hffOk hK_cov.1 hK_cov.2.1 huv1 ht1 hp1
    have hKr_p0 : InStageCover p0 (rhoMotion '' K) := by
      have h := inStageCover_extend_auto hautoOk (extraPlanes := []) hKr_core.1 hKr_core.2.1
        (by simpa using hKr_core.2.2)
      simpa [p0] using h
    have hrho_img_K : rhoMotion '' (rhoMotion '' K) = K := rhoMotion_image_involutive K
    have hy_in_Kr : rhoMotion ((1 - t1) • mkPt (u1.1 : ℝ) (u1.2 : ℝ) + t1 • mkPt (v1.1 : ℝ) (v1.2 : ℝ)) ∈ rhoMotion '' K :=
      ⟨_, hp1, rfl⟩
    rcases verifyTelescopedB0_sound (GoalProp := IsoStageCover pNext K)
      hKr_p0.1 hKr_p0.2.1 hvalidSides
      (fun M hCW_M hhex_M hsub_M => isoStageCover_trans rhoMotion ⟨M, hupgrade hCW_M hhex_M hsub_M⟩)
      (by rw [hrho_img_K]; exact hK_cov.2.2) huv1 ht1 hy_in_Kr hKr_p0.2.2 hb0Ok
      with hdone | hKr_prev
    · exact hdone
    · have hKr_cov : InStageCover pPrev (rhoMotion '' K) := ⟨hKr_p0.1, hKr_p0.2.1, hKr_prev⟩
      by_cases hKr_cut : rhoMotion '' K ⊆ polyOfHalfPlanes pNext
      · exact isoStageCover_trans rhoMotion (isoStageCover_of_inStageCover ⟨hKr_cov.1, hKr_cov.2.1, hKr_cut⟩)
      · rcases verifyChainCrossing_sound hKr_cov.1.convex (inStageCover_zero_mem hKr_cov)
          (inStageCover_box hKr_cov) hKr_cov.2.2 hKr_cut hkCrossOk
          with ⟨u2, v2, huv2, t2, ht2, hp2⟩
        have hb1_K := verifyBasePlanes_sound (inStageCover_box hK_cov) hK_cov.2.2 hKr_prev
          cert.baseIntB1.toList cert.baseWitsB1 hb1Ok
        have hb1_Kr := verifyBasePlanes_sound (inStageCover_box hKr_cov) hKr_prev
          (by rw [hrho_img_K]; exact hK_cov.2.2) cert.baseIntB1.toList cert.baseWitsB1 hb1Ok
        exact verifyUpperTriGrid_sound (GoalProp := IsoStageCover pNext K) (segY := (u1, v1)) (segQ := (u2, v2))
          hK_cov.1 hK_cov.2.1 hb1_K hb1_Kr
          (fun segs σ w hsys b' act c hb' hact hleafOk => by
            rcases verifyPlacementLeaf_sound hK_cov.1 hK_cov.2.1 hsys hb' hb1_K hact
              stageTarget cert.sideTable hvalidSides c hleafOk with ⟨M, hCW_M, hhex_M, hsub_M⟩
            exact ⟨M, hupgrade hCW_M hhex_M hsub_M⟩)
          (fun segs σ w hsys b' act c hb' hact hleafOk => by
            rcases verifyPlacementLeaf_sound hKr_cov.1 hKr_cov.2.1 hsys hb' hb1_Kr hact
              stageTarget cert.sideTable hvalidSides c hleafOk with ⟨M, hCW_M, hhex_M, hsub_M⟩
            exact isoStageCover_trans rhoMotion ⟨M, hupgrade hCW_M hhex_M hsub_M⟩)
          ht1 ht2 hp1 hp2 huv1 huv2 hgridB1

end TruthMines.LebesgueUniversalCovering
