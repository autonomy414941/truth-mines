import TruthMines.BorsukLowDimension.DoubleTriangleSectors

/-!
# Adaptive frames for the five double-triangle scores on `H₃(1/3)`

`H₃(1/3)` is the equilateral support-size-three case of the four-dimensional
Borsuk problem. A body of diameter at most one lies in the ball of squared
radius `1/3` and contains the three vertices `uᵢ` of a centred unit
equilateral triangle in the first coordinate plane.

A frame consists of a distinguished contact `u_k` and an angle `θ`. It rotates
the first plane by `-2πk/3`, which sends `u_k` to `u₀`, and rotates the second
plane by `θ`. In the scaled frame coordinates `(a, b, c, d)` the five scores
are the double-triangle scores of `DoubleTriangleFiveCover`:
`-2a ± 4b + c`, `a - 2c ± 4d` and `2a + 2c - 3/10`. Cell `j` is the closed set
where score `j` is maximal, so tied points lie in every maximal cell.

`Statement` says that every such body has a frame whose five closed cells meet
it in diameter strictly below one. It would settle the equilateral
support-size-three case with five parts. `FixedContactStatement` keeps `k = 0`
and lets only `θ` vary, while `TwoContactStatement k₁ k₂` restricts the choice
of distinguished contact to `{k₁, k₂}`; both restricted variants are refuted in
`FixedContactFrameBlocker` and `TwoContactFrameBlocker`, showing that all three
distinguished contacts are strictly required.
-/

set_option autoImplicit false

namespace TruthMines.BorsukLowDimension.ThreeContactAdaptiveFrames

open Set
open DoubleTriangleSectors (contact)
open TruthMines.QuaternionRotation (mk4 mk4_0 mk4_1 mk4_2 mk4_3 norm_sq_eq_four)

private abbrev E := EuclideanSpace ℝ (Fin 4)

noncomputable section

private lemma root_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- Scaled frame coordinates `(a, b, c, d)` of `x` in frame `(k, θ)`. -/
def frameCoords (k : Fin 3) (θ : ℝ) (x : E) : Fin 4 → ℝ :=
  let α : ℝ := 2 * Real.pi * (k : ℕ) / 3
  ![2 * Real.sqrt 3 * (Real.cos α * x 0 + Real.sin α * x 1),
    2 * (-Real.sin α * x 0 + Real.cos α * x 1),
    2 * Real.sqrt 3 * (Real.cos θ * x 2 + Real.sin θ * x 3),
    2 * (-Real.sin θ * x 2 + Real.cos θ * x 3)]

/-- The five double-triangle scores in frame `(k, θ)`. -/
def score (k : Fin 3) (θ : ℝ) (x : E) : Fin 5 → ℝ :=
  let y := frameCoords k θ x
  ![-2 * y 0 + 4 * y 1 + y 2, -2 * y 0 - 4 * y 1 + y 2,
    y 0 - 2 * y 2 + 4 * y 3, y 0 - 2 * y 2 - 4 * y 3,
    2 * y 0 + 2 * y 2 - 3 / 10]

/-- Closed cell `j`: score `j` is maximal. Ties belong to every maximal cell. -/
def cell (k : Fin 3) (θ : ℝ) (j : Fin 5) : Set E :=
  {x | ∀ j', score k θ x j' ≤ score k θ x j}

/-- A compact convex body of diameter at most one in `H₃(1/3)`. -/
def Admissible (K : Set E) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (∀ x ∈ K, ‖x‖ ^ 2 ≤ 1 / 3) ∧
    (∀ i, contact false i ∈ K) ∧ ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1

/-- The five closed cells of frame `(k, θ)` meet `K` with a uniform diameter bound below one. -/
def FrameSplits (K : Set E) (k : Fin 3) (θ : ℝ) : Prop :=
  ∃ d : ℝ, d < 1 ∧ ∀ j, ∀ x ∈ K, ∀ y ∈ K, x ∈ cell k θ j → y ∈ cell k θ j → dist x y ≤ d

/-- Three-contact adaptive frame claim. Open target. -/
def Statement : Prop :=
  ∀ K : Set E, Admissible K → ∃ k θ, FrameSplits K k θ

/-- The claim with the distinguished contact fixed to `u₀`. False (`FixedContactFrameBlocker`). -/
def FixedContactStatement : Prop :=
  ∀ K : Set E, Admissible K → ∃ θ, FrameSplits K 0 θ

/-- The adaptive-frame claim restricted to two distinguished contacts `k₁, k₂`.
False for every pair `(k₁, k₂)` (`TwoContactFrameBlocker`). -/
def TwoContactStatement (k₁ k₂ : Fin 3) : Prop :=
  ∀ K : Set E, Admissible K → ∃ θ, FrameSplits K k₁ θ ∨ FrameSplits K k₂ θ

/-- The adaptive claim is weaker than the fixed-contact claim. -/
theorem statement_of_fixed (h : FixedContactStatement) : Statement :=
  fun K hK => (h K hK).elim fun θ hθ => ⟨0, θ, hθ⟩

/-- The three-contact claim is weaker than any two-contact claim. -/
theorem statement_of_two_contact {k₁ k₂ : Fin 3} (h : TwoContactStatement k₁ k₂) : Statement := by
  intro K hK
  obtain ⟨θ, h₁ | h₂⟩ := h K hK
  · exact ⟨k₁, θ, h₁⟩
  · exact ⟨k₂, θ, h₂⟩

theorem two_contact_comm (k₁ k₂ : Fin 3) :
    TwoContactStatement k₁ k₂ ↔ TwoContactStatement k₂ k₁ := by
  constructor <;> intro h K hK <;> obtain ⟨θ, hθ⟩ := h K hK <;> exact ⟨θ, hθ.symm⟩

theorem two_contact_zero_iff_fixed : TwoContactStatement 0 0 ↔ FixedContactStatement := by
  constructor
  · intro h K hK
    obtain ⟨θ, hθ | hθ⟩ := h K hK <;> exact ⟨θ, hθ⟩
  · intro h K hK
    obtain ⟨θ, hθ⟩ := h K hK
    exact ⟨θ, Or.inl hθ⟩

/-- Each frame sends its distinguished contact to scaled coordinates `(2, 0, 0, 0)`. -/
theorem frameCoords_contact (k : Fin 3) (θ : ℝ) :
    frameCoords k θ (contact false k) = ![2, 0, 0, 0] := by
  ext j
  fin_cases k <;> fin_cases j <;>
    simp [frameCoords, contact] <;>
    norm_num [Real.cos_pi_div_three, Real.sin_pi_div_three] <;>
    first
    | nlinarith [root_sq]
    | (rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring,
          Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three];
       nlinarith [root_sq])
    | (rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
          Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three];
       nlinarith [root_sq])

/-! ## Five-colouring consequence and compactness characterization of `FrameSplits` -/

/-- Every point of `ℝ⁴` lies in at least one of the five closed cells of frame `(k, θ)`. -/
theorem exists_mem_cell (k : Fin 3) (θ : ℝ) (x : E) : ∃ j : Fin 5, x ∈ cell k θ j := by
  obtain ⟨j, _, hj⟩ :=
    Finset.exists_max_image Finset.univ (fun j' : Fin 5 => score k θ x j') Finset.univ_nonempty
  exact ⟨j, fun j' => hj j' (Finset.mem_univ j')⟩

/-- If frame `(k, θ)` splits `K`, then `K` admits a 5-colouring of diameter strictly below one. -/
theorem exists_five_colouring_of_frameSplits {K : Set E} {k : Fin 3} {θ : ℝ}
    (h : FrameSplits K k θ) :
    ∃ (colour : E → Fin 5) (d : ℝ), d < 1 ∧
      ∀ x ∈ K, ∀ y ∈ K, colour x = colour y → dist x y ≤ d := by
  classical
  obtain ⟨d, hd, hsplit⟩ := h
  refine ⟨fun x => (exists_mem_cell k θ x).choose, d, hd, ?_⟩
  intro x hx y hy hcol
  have hxc : x ∈ cell k θ (exists_mem_cell k θ x).choose := (exists_mem_cell k θ x).choose_spec
  have hyc : y ∈ cell k θ (exists_mem_cell k θ x).choose := by
    simpa only [hcol] using (exists_mem_cell k θ y).choose_spec
  exact hsplit _ x hx y hy hxc hyc

private lemma continuous_frameCoords (k : Fin 3) (θ : ℝ) (i : Fin 4) :
    Continuous (fun x : E => frameCoords k θ x i) := by
  have hc : ∀ l : Fin 4, Continuous (fun x : E => x l) := fun l =>
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) l)
  fin_cases i <;> simp [frameCoords] <;> fun_prop

private lemma continuous_score (k : Fin 3) (θ : ℝ) (j : Fin 5) :
    Continuous (fun x : E => score k θ x j) := by
  have hf := continuous_frameCoords k θ
  fin_cases j <;> simp [score] <;> fun_prop

theorem isClosed_cell (k : Fin 3) (θ : ℝ) (j : Fin 5) : IsClosed (cell k θ j) := by
  have h : cell k θ j = ⋂ j' : Fin 5, {x : E | score k θ x j' ≤ score k θ x j} := by
    ext x; simp [cell]
  rw [h]
  exact isClosed_iInter fun j' => isClosed_le (continuous_score k θ j') (continuous_score k θ j)

private lemma frameCoords_combo (k : Fin 3) (θ : ℝ) (x y : E) (a b : ℝ) (i : Fin 4) :
    frameCoords k θ (a • x + b • y) i = a * frameCoords k θ x i + b * frameCoords k θ y i := by
  fin_cases i <;> simp [frameCoords] <;> ring

theorem convex_cell (k : Fin 3) (θ : ℝ) (j : Fin 5) : Convex ℝ (cell k θ j) := by
  intro x hx y hy a b ha hb hab j'
  have hlin : ∀ l : Fin 5,
      score k θ (a • x + b • y) l - score k θ (a • x + b • y) j =
        a * (score k θ x l - score k θ x j) + b * (score k θ y l - score k θ y j) := by
    intro l
    fin_cases l <;> fin_cases j <;> simp [score, frameCoords_combo] <;> linarith [hab]
  have hxj : score k θ x j' - score k θ x j ≤ 0 := sub_nonpos.mpr (hx j')
  have hyj : score k θ y j' - score k θ y j ≤ 0 := sub_nonpos.mpr (hy j')
  have hcomb : score k θ (a • x + b • y) j' - score k θ (a • x + b • y) j ≤ 0 := by
    rw [hlin j']
    nlinarith
  exact sub_nonpos.mp hcomb

/-- By compactness of `K` and closedness of `cell k θ j`, a frame fails to split an admissible
body `K` if and only if some closed cell contains a unit chord of `K`. -/
theorem not_frameSplits_iff_exists_unit_chord {K : Set E} (hK : Admissible K)
    (k : Fin 3) (θ : ℝ) :
    ¬ FrameSplits K k θ ↔
      ∃ j : Fin 5, ∃ p ∈ K, ∃ q ∈ K, p ∈ cell k θ j ∧ q ∈ cell k θ j ∧ dist p q = 1 := by
  constructor
  · intro hnot
    by_contra hno
    have hcell_bound : ∀ j : Fin 5, ∃ d : ℝ, d < 1 ∧
        ∀ x ∈ K, ∀ y ∈ K, x ∈ cell k θ j → y ∈ cell k θ j → dist x y ≤ d := by
      intro j
      by_cases hne : (K ∩ cell k θ j).Nonempty
      · have hcompC : IsCompact (K ∩ cell k θ j) := hK.1.inter_right (isClosed_cell k θ j)
        have hcompP : IsCompact ((K ∩ cell k θ j) ×ˢ (K ∩ cell k θ j)) := hcompC.prod hcompC
        have hcont : ContinuousOn (fun p : E × E => dist p.1 p.2)
            ((K ∩ cell k θ j) ×ˢ (K ∩ cell k θ j)) := continuous_dist.continuousOn
        obtain ⟨pq, hpq_mem, hpq_max⟩ := hcompP.exists_isMaxOn (hne.prod hne) hcont
        rcases hpq_mem with ⟨⟨hpK, hpC⟩, ⟨hqK, hqC⟩⟩
        have hle1 : dist pq.1 pq.2 ≤ 1 := hK.2.2.2.2 pq.1 hpK pq.2 hqK
        have hne1 : dist pq.1 pq.2 ≠ 1 := fun heq =>
          hno ⟨j, pq.1, hpK, pq.2, hqK, hpC, hqC, heq⟩
        refine ⟨dist pq.1 pq.2, lt_of_le_of_ne hle1 hne1, ?_⟩
        intro x hxK y hyK hxC hyC
        exact isMaxOn_iff.mp hpq_max (x, y) ⟨⟨hxK, hxC⟩, ⟨hyK, hyC⟩⟩
      · refine ⟨0, by norm_num, ?_⟩
        intro x hxK _ _ hxC _
        exact (hne ⟨x, hxK, hxC⟩).elim
    choose d hd_lt hd_le using hcell_bound
    let D : ℝ := Finset.univ.sup' Finset.univ_nonempty d
    have hD_lt : D < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ => hd_lt j
    refine hnot ⟨D, hD_lt, ?_⟩
    intro j x hxK y hyK hxC hyC
    exact (hd_le j x hxK y hyK hxC hyC).trans (Finset.le_sup' d (Finset.mem_univ j))
  · rintro ⟨j, p, hpK, q, hqK, hpC, hqC, hdist⟩ ⟨d, hd, hsplit⟩
    have hle := hsplit j p hpK q hqK hpC hqC
    linarith

/-- Parallelogram midpoint bound: every blocking unit chord `(p, q)` of frame `(k, θ)` in an
admissible body `K` has its midpoint inside `K ∩ cell k θ j` and inside the concentric core
ball `‖m‖² ≤ 1/12`. -/
theorem unit_chord_midpoint_mem_and_norm_sq {K : Set E} (hK : Admissible K)
    {k : Fin 3} {θ : ℝ} {j : Fin 5} {p q : E}
    (hp : p ∈ K) (hq : q ∈ K) (hpc : p ∈ cell k θ j) (hqc : q ∈ cell k θ j)
    (hd : dist p q = 1) :
    midpoint ℝ p q ∈ K ∧ midpoint ℝ p q ∈ cell k θ j ∧ ‖midpoint ℝ p q‖ ^ 2 ≤ 1 / 12 := by
  refine ⟨hK.2.1.midpoint_mem hp hq, (convex_cell k θ j).midpoint_mem hpc hqc, ?_⟩
  have hp2 : ‖p‖ ^ 2 ≤ 1 / 3 := hK.2.2.1 p hp
  have hq2 : ‖q‖ ^ 2 ≤ 1 / 3 := hK.2.2.1 q hq
  have hsub : ‖p - q‖ ^ 2 = 1 := by
    rw [← dist_eq_norm_sub, hd]; norm_num
  have hmid : midpoint ℝ p q = (1 / 2 : ℝ) • (p + q) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv, one_div]
  have hpara : 4 * ‖(1 / 2 : ℝ) • (p + q)‖ ^ 2 + ‖p - q‖ ^ 2 = 2 * (‖p‖ ^ 2 + ‖q‖ ^ 2) := by
    simp only [norm_sq_eq_four, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  rw [hmid]
  linarith

/-! ## `C₃` first-plane rotation symmetry (`rotFirstPlane`) -/

private def rotCos : Fin 3 → ℝ := ![1, -1 / 2, -1 / 2]
private def rotSin : Fin 3 → ℝ := ![0, Real.sqrt 3 / 2, -Real.sqrt 3 / 2]

private def rotFirstPlaneFun (m : Fin 3) (x : E) : E :=
  mk4 (rotCos m * x 0 - rotSin m * x 1) (rotSin m * x 0 + rotCos m * x 1) (x 2) (x 3)

private lemma rotFirstPlaneFun_inv (m : Fin 3) (x : E) :
    rotFirstPlaneFun (-m) (rotFirstPlaneFun m x) = x := by
  fin_cases m <;> ext j <;> fin_cases j <;>
    simp [rotFirstPlaneFun, rotCos, rotSin] <;>
    (ring_nf; try (rw [root_sq]; ring))

private lemma rotFirstPlaneFun_dist (m : Fin 3) (x y : E) :
    dist (rotFirstPlaneFun m x) (rotFirstPlaneFun m y) = dist x y := by
  have hsq : dist (rotFirstPlaneFun m x) (rotFirstPlaneFun m y) ^ 2 = dist x y ^ 2 := by
    rw [dist_eq_norm_sub, dist_eq_norm_sub, norm_sq_eq_four, norm_sq_eq_four]
    fin_cases m <;> simp [rotFirstPlaneFun, rotCos, rotSin] <;>
      (ring_nf; try (rw [root_sq]; ring))
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq

/-- Rigid `C₃` rotation of the first coordinate plane by `+2πm/3`, fixing the second plane. -/
def rotFirstPlane (m : Fin 3) : E ≃ᵢ E where
  toEquiv :=
    { toFun := rotFirstPlaneFun m
      invFun := rotFirstPlaneFun (-m)
      left_inv := rotFirstPlaneFun_inv m
      right_inv := fun x => by simpa using rotFirstPlaneFun_inv (-m) x }
  isometry_toFun := Isometry.of_dist_eq (rotFirstPlaneFun_dist m)

@[simp] private lemma rotFirstPlane_apply (m : Fin 3) (x : E) :
    rotFirstPlane m x = rotFirstPlaneFun m x := rfl

theorem rotFirstPlane_zero (x : E) : rotFirstPlane 0 x = x := by
  ext j; fin_cases j <;> simp [rotFirstPlaneFun, rotCos, rotSin]

theorem rotFirstPlane_origin (m : Fin 3) : rotFirstPlane m 0 = 0 := by
  ext j; fin_cases m <;> fin_cases j <;> simp [rotFirstPlaneFun, rotCos, rotSin]

theorem rotFirstPlane_norm (m : Fin 3) (x : E) : ‖rotFirstPlane m x‖ = ‖x‖ := by
  have h := (rotFirstPlane m).dist_eq x 0
  rwa [dist_zero_right, rotFirstPlane_origin, dist_zero_right] at h

theorem rotFirstPlane_secondPlane (m : Fin 3) (x : E) :
    (rotFirstPlane m x) 2 = x 2 ∧ (rotFirstPlane m x) 3 = x 3 := by
  simp [rotFirstPlaneFun]

theorem rotFirstPlane_firstPlane_dist_sq (m : Fin 3) (x y : E) :
    ((rotFirstPlane m x) 0 - (rotFirstPlane m y) 0) ^ 2 +
      ((rotFirstPlane m x) 1 - (rotFirstPlane m y) 1) ^ 2 =
    (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  fin_cases m <;> simp [rotFirstPlaneFun, rotCos, rotSin] <;>
    (ring_nf; try (rw [root_sq]; ring))

theorem rotFirstPlane_contact (m i : Fin 3) :
    rotFirstPlane m (contact false i) = contact false (i + m) := by
  fin_cases m <;> fin_cases i <;> ext j <;> fin_cases j <;>
    simp [rotFirstPlaneFun, rotCos, rotSin, contact] <;>
    nlinarith [root_sq]

/-- Equivariance of `frameCoords` under first-plane `C₃` rotation. -/
theorem frameCoords_rotFirstPlane (k m : Fin 3) (θ : ℝ) (x : E) :
    frameCoords (k + m) θ (rotFirstPlane m x) = frameCoords k θ x := by
  have hcos1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hsin1 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos2 : Real.cos (2 * Real.pi * 2 / 3) = -1 / 2 := by
    rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_three]; ring
  have hsin2 : Real.sin (2 * Real.pi * 2 / 3) = -Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_three]; ring
  ext j
  fin_cases k <;> fin_cases m <;> fin_cases j <;>
    simp [frameCoords, rotFirstPlaneFun, rotCos, rotSin, hcos1, hsin1, hcos2, hsin2] <;>
    (ring_nf; try (rw [root_sq]; ring))

theorem score_rotFirstPlane (k m : Fin 3) (θ : ℝ) (x : E) :
    score (k + m) θ (rotFirstPlane m x) = score k θ x := by
  simp only [score, frameCoords_rotFirstPlane]

theorem mem_cell_rotFirstPlane_iff (k m : Fin 3) (θ : ℝ) (j : Fin 5) (x : E) :
    rotFirstPlane m x ∈ cell (k + m) θ j ↔ x ∈ cell k θ j := by
  change (∀ j', score (k + m) θ (rotFirstPlane m x) j' ≤ score (k + m) θ (rotFirstPlane m x) j) ↔
    ∀ j', score k θ x j' ≤ score k θ x j
  simp only [score_rotFirstPlane]

private lemma rotFirstPlane_combo (m : Fin 3) (a b : ℝ) (x y : E) :
    rotFirstPlane m (a • x + b • y) = a • rotFirstPlane m x + b • rotFirstPlane m y := by
  ext j
  fin_cases m <;> fin_cases j <;> simp [rotFirstPlaneFun, rotCos, rotSin] <;> ring

theorem admissible_image_rotFirstPlane {K : Set E} (m : Fin 3) (hK : Admissible K) :
    Admissible (rotFirstPlane m '' K) := by
  refine ⟨hK.1.image (rotFirstPlane m).continuous, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    exact ⟨a • x + b • y, hK.2.1 hx hy ha hb hab, rotFirstPlane_combo m a b x y⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [rotFirstPlane_norm]
    exact hK.2.2.1 x hx
  · intro i
    refine ⟨contact false (i - m), hK.2.2.2.1 (i - m), ?_⟩
    rw [rotFirstPlane_contact, sub_add_cancel]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [(rotFirstPlane m).dist_eq]
    exact hK.2.2.2.2 x hx y hy

theorem frameSplits_image_rotFirstPlane_iff {K : Set E} (m k : Fin 3) (θ : ℝ) :
    FrameSplits (rotFirstPlane m '' K) (k + m) θ ↔ FrameSplits K k θ := by
  constructor
  · rintro ⟨d, hd, hsplit⟩
    refine ⟨d, hd, ?_⟩
    intro j x hx y hy hxc hyc
    have h := hsplit j (rotFirstPlane m x) ⟨x, hx, rfl⟩ (rotFirstPlane m y) ⟨y, hy, rfl⟩
      ((mem_cell_rotFirstPlane_iff k m θ j x).mpr hxc) ((mem_cell_rotFirstPlane_iff k m θ j y).mpr hyc)
    rwa [(rotFirstPlane m).dist_eq] at h
  · rintro ⟨d, hd, hsplit⟩
    refine ⟨d, hd, ?_⟩
    rintro j _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxc hyc
    rw [(rotFirstPlane m).dist_eq]
    exact hsplit j x hx y hy ((mem_cell_rotFirstPlane_iff k m θ j x).mp hxc)
      ((mem_cell_rotFirstPlane_iff k m θ j y).mp hyc)

theorem two_contact_add_right (k₁ k₂ m : Fin 3) :
    TwoContactStatement (k₁ + m) (k₂ + m) ↔ TwoContactStatement k₁ k₂ := by
  have himp : ∀ a b n : Fin 3, TwoContactStatement (a + n) (b + n) → TwoContactStatement a b := by
    intro a b n h K hK
    obtain ⟨θ, h₁ | h₂⟩ := h (rotFirstPlane n '' K) (admissible_image_rotFirstPlane n hK)
    · exact ⟨θ, Or.inl ((frameSplits_image_rotFirstPlane_iff n a θ).mp h₁)⟩
    · exact ⟨θ, Or.inr ((frameSplits_image_rotFirstPlane_iff n b θ).mp h₂)⟩
  refine ⟨himp k₁ k₂ m, fun h => ?_⟩
  exact himp (k₁ + m) (k₂ + m) (-m) (by simpa only [add_neg_cancel_right] using h)

end

end TruthMines.BorsukLowDimension.ThreeContactAdaptiveFrames
