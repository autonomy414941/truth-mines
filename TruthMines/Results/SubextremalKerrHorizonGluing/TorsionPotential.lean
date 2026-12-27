module

public import TruthMines.Results.SubextremalKerrHorizonGluing.DiskCalculus

/-!
# A planar right inverse to the trace-free divergence
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Disk


open Superposition

variable {s : ℕ} {p : Pt2}

@[simp] lemma norm_turn (p : Pt2) : normSq2 (halfTurn2 p) = normSq2 p := by
  simp [normSq2, halfTurn2]

lemma turn_mem (hp : normSq2 p < 4) : halfTurn2 p ∈ openBox2 :=
  stereoDisk2_four_subset_openBox2 (show normSq2 (halfTurn2 p) < 4 by simpa using hp)

def potential (hs : 2 ≤ s) (b : Bool) (v : SphereH s) : Pt2 → ℝ :=
  evalChartH (s+2) (by omega) (OddPoisson.solve s v) b

lemma potential_smooth (hs : 2 ≤ s) (b : Bool) (v : SphereH s) :
    ContDiffOn ℝ 2 (potential hs b v) openBox2 := by
  simpa [potential] using! contDiffOn_evalChartH_openBox2 (k := 2) (s := s+2)
    (by omega) (OddPoisson.solve s v) b

lemma potential_odd (hs : 2 ≤ s) (b : Bool) (v : SphereH s) (hp : normSq2 p < 4) :
    potential hs b v (halfTurn2 p) = -potential hs b v p := by
  have h := stereoDisk2_four_subset_openBox2 (show p ∈ stereoDisk2 4 from hp)
  unfold potential
  rw [← evalChartH_halfTurnCLM _ _ _ h, (OddPoisson.spec v).1,
    ← eval_apply, map_neg, eval_apply]

lemma odd_at (hs : 2 ≤ s) (b : Bool) (v : SphereH s) (hp : normSq2 p < 4)
    (hv : eval hs b (halfTurn2 p) v = -eval hs b p v) :
    eval hs b p (oddProjH s v) = eval hs b p v := by
  have h := stereoDisk2_four_subset_openBox2 (show p ∈ stereoDisk2 4 from hp)
  rw [oddProjH, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    map_smul, map_sub, eval_apply hs b p (halfTurnCLM s v),
    evalChartH_halfTurnCLM hs v b h, ← eval_apply, hv, smul_eq_mul]
  ring

lemma poisson (hs : 2 ≤ s) (b : Bool) (v : SphereH s) (hp : normSq2 p < 4)
    (hv : eval hs b (halfTurn2 p) v = -eval hs b p v) :
    let W := potential hs b v
    pderivX (pderivX W) p + pderivY (pderivY W) p = roundAreaWeight2 p * eval hs b p v := by
  have h := stereoDisk2_four_subset_openBox2 (show p ∈ stereoDisk2 4 from hp)
  have he := OddPoisson.lap_eval hs (OddPoisson.solve s v) b h
  rw [(OddPoisson.spec v).2, ← eval_apply, odd_at hs b v hp hv] at he
  intro W
  rw [he, roundAreaWeight2]
  unfold W potential
  field_simp [one_add_normSq2_ne_zero]

lemma grad_even (hs : 2 ≤ s) (b : Bool) (v : SphereH s) (hp : normSq2 p < 4) :
    fderiv ℝ (potential hs b v) (halfTurn2 p) = fderiv ℝ (potential hs b v) p := by
  have hd (q : Pt2) (hq : q ∈ openBox2) :=
    ((potential_smooth hs b v).contDiffAt (isOpen_openBox2.mem_nhds hq)).differentiableAt
      (by norm_num)
  have hn : HasFDerivAt halfTurn2 (-ContinuousLinearMap.id ℝ Pt2) p :=
    (hasFDerivAt_id (𝕜 := ℝ) p).neg
  have he : (potential hs b v ∘ halfTurn2) =ᶠ[𝓝 p] (fun q => -potential hs b v q) := by
    filter_upwards [(isOpen 4).mem_nhds hp] with q hq
    exact potential_odd hs b v hq
  have hx := ((hd _ (turn_mem hp)).hasFDerivAt.comp p hn).congr_of_eventuallyEq he.symm
  have hy := (hd _ (stereoDisk2_four_subset_openBox2 hp)).hasFDerivAt.neg
  apply ContinuousLinearMap.ext
  intro w
  have hw := DFunLike.congr_fun (hx.unique hy) w
  simpa using hw

def diag (hs : 2 ≤ s) (b : Bool) (u v : SphereH s) :=
  fun p => pderivX (potential hs b u) p - pderivY (potential hs b v) p

def cross (hs : 2 ≤ s) (b : Bool) (u v : SphereH s) :=
  fun p => pderivY (potential hs b u) p + pderivX (potential hs b v) p

lemma tensor_even (hs : 2 ≤ s) (b : Bool) (u v : SphereH s) (hp : normSq2 p < 4) :
    diag hs b u v (halfTurn2 p) = diag hs b u v p ∧
    cross hs b u v (halfTurn2 p) = cross hs b u v p := by
  simp only [diag, cross, pderivX, pderivY, grad_even hs b u hp, grad_even hs b v hp, and_self]

lemma derivs (hs : 2 ≤ s) (b : Bool) (u : SphereH s) (hp : p ∈ openBox2) :
    DifferentiableAt ℝ (pderivX (potential hs b u)) p ∧
    DifferentiableAt ℝ (pderivY (potential hs b u)) p := by
  have hc := (potential_smooth hs b u).contDiffAt (isOpen_openBox2.mem_nhds hp)
  have hd := (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact ⟨hd.clm_apply (differentiableAt_const _), hd.clm_apply (differentiableAt_const _)⟩

theorem divergence (hs : 2 ≤ s) (b : Bool) (u v : SphereH s) (hp : normSq2 p < 4)
    (hu : eval hs b (halfTurn2 p) u = -eval hs b p u)
    (hv : eval hs b (halfTurn2 p) v = -eval hs b p v) :
    pderivX (diag hs b u v) p + pderivY (cross hs b u v) p =
        roundAreaWeight2 p * eval hs b p u ∧
    pderivX (cross hs b u v) p - pderivY (diag hs b u v) p =
        roundAreaWeight2 p * eval hs b p v := by
  have h := stereoDisk2_four_subset_openBox2 (show p ∈ stereoDisk2 4 from hp)
  obtain ⟨ux,uy⟩ := derivs hs b u h
  obtain ⟨vx,vy⟩ := derivs hs b v h
  unfold diag cross
  rw [pderivX_sub ux vy, pderivY_add uy vx, pderivX_add uy vx, pderivY_sub ux vy,
    pderivY_pderivX_eq_of_contDiffOn (potential_smooth hs b u) h,
    pderivY_pderivX_eq_of_contDiffOn (potential_smooth hs b v) h]
  constructor
  · linarith only [poisson hs b u hp hu]
  · linarith only [poisson hs b v hp hv]

end TruthMines.SubextremalKerrHorizonGluing.Disk
