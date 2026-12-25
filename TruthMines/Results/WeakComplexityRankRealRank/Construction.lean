module

public import TruthMines.Results.WeakComplexityRankRealRank.Decomposition
public import TruthMines.Results.WeakComplexityRankRealRank.Limit
public import TruthMines.Results.WeakComplexityRankRealRank.Sign
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Weak complexity rank one does not imply real rank zero

The tower starts with the algebra of continuous functions on the unit interval, and the `n`-th
connecting map has multiplicity `n + 1`. Oscillations of coherent sequences tend to zero, so the
approximate decomposition of the connecting maps applies and the limit has weak complexity rank at
most one. The coordinate path `2 t - 1` defines a self-adjoint element which is not close to an
invertible self-adjoint one, by the determinant obstruction. Hence the limit does not have real rank
zero.
-/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace TruthMines.Results.WeakComplexityRankRealRank

/-- The unit interval. -/
local notation "I" => unitInterval

/-- The data of an interval algebra. -/
structure Stage where
  /-- The index set of the matrices. -/
  K : Type
  [fin : Fintype K]
  [dec : DecidableEq K]
  [ne : Nonempty K]
  /-- The end matching. -/
  W : Equiv.Perm K
  /-- The end block. -/
  P : K → Bool

attribute [instance] Stage.fin Stage.dec Stage.ne

/-- The next interval algebra. -/
def Stage.next (S : Stage) (v : ℕ) : Stage :=
  { K := S.K × Slot v, W := nextPerm S.W v, P := nextSet S.W S.P v }

/-- The sequence of interval algebras. The first one is `C[0, 1]`. -/
def stage : ℕ → Stage
  | 0 => { K := Unit, W := 1, P := fun _ => true }
  | n + 1 => (stage n).next (n + 1)

/-- The tower of interval algebras. -/
def tower : Tower where
  B n := C(I, Mat (stage n).K)
  E n := Mat (stage n).K × Mat (stage n).K
  algB _ := inferInstance
  algE _ := inferInstance
  ntE _ := inferInstance
  fdE _ := inferInstance
  A n := intervalAlgebra (stage n).W (stage n).P
  φ n := connect (n + 1)
  φ_mem n _ hb := connect_mem (n + 1) hb
  ev n := ends (stage n).W

/-- The paths of a coherent sequence oscillate less and less. -/
theorem exists_osc_le {N : ℕ} {G : ∀ m, tower.B m} (hG : Tower.Coherent N G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M, N ≤ M ∧ ∀ m, M ≤ m → ∀ s t : I,
      ‖(show C(I, Mat (stage m).K) from G m) s - (show C(I, Mat (stage m).K) from G m) t‖ ≤ δ := by
  have huc : UniformContinuous (show C(I, Mat (stage N).K) from G N) :=
    CompactSpace.uniformContinuous_of_continuous (ContinuousMap.continuous _)
  obtain ⟨η, hη, hηδ⟩ := Metric.uniformContinuous_iff.1 huc δ hδ
  have key : ∀ j : ℕ, ∀ s t : I, dist s t ≤ 2 ^ j * (η / 2) →
      ‖(show C(I, Mat (stage (N + j)).K) from G (N + j)) s -
        (show C(I, Mat (stage (N + j)).K) from G (N + j)) t‖ ≤ δ := by
    intro j
    induction j with
    | zero =>
      intro s t hst
      rw [← dist_eq_norm]
      exact (hηδ (by linarith)).le
    | succ j ih =>
      intro s t hst
      have h : G (N + (j + 1)) = tower.φ (N + j) (G (N + j)) := (hG (N + j) (by omega)).2
      rw [h]
      exact connect_osc (N + j + 1) hδ.le ih s t (by rw [pow_succ] at hst; linarith)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2 / η) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨N + j, by omega, fun m hm s t => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, m = N + i := ⟨m - N, by omega⟩
  refine key i s t ?_
  have h1 : dist s t ≤ 1 := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    constructor <;> linarith [s.2.1, s.2.2, t.2.1, t.2.2]
  have h2 : (2 : ℝ) ^ j ≤ 2 ^ i := pow_le_pow_right₀ one_le_two (by omega)
  have h3 : 1 < 2 ^ j * (η / 2) := by
    rw [div_lt_iff₀ hη] at hj
    linarith
  nlinarith

section Subalgebra

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The elements of `A` that are conjugates of constant paths by a fixed unitary path. -/
def conjAlgebra (A : StarSubalgebra ℂ C(I, Mat K)) (U : C(I, Mat K)) (hU : star U * U = 1)
    (hU' : U * star U = 1) : StarSubalgebra ℂ C(I, Mat K) where
  carrier := {y | y ∈ A ∧ ∃ c, y = U * ContinuousMap.const I c * star U}
  mul_mem' := by
    rintro _ _ ⟨hx, c, rfl⟩ ⟨hy, d, rfl⟩
    refine ⟨mul_mem hx hy, c * d, ?_⟩
    calc _ = U * ContinuousMap.const I c * (star U * U) * ContinuousMap.const I d * star U := by
          simp only [mul_assoc]
      _ = _ := by rw [hU, mul_one, mul_assoc U]; rfl
  add_mem' := by
    rintro _ _ ⟨hx, c, rfl⟩ ⟨hy, d, rfl⟩
    refine ⟨add_mem hx hy, c + d, ?_⟩
    rw [← add_mul, ← mul_add]
    rfl
  algebraMap_mem' r := by
    refine ⟨algebraMap_mem _ r, r • 1, ?_⟩
    have : ContinuousMap.const I (r • (1 : Mat K)) = r • (1 : C(I, Mat K)) := rfl
    rw [this, mul_smul_comm, mul_one, smul_mul_assoc, hU', Algebra.algebraMap_eq_smul_one]
  star_mem' := by
    rintro _ ⟨hx, c, rfl⟩
    refine ⟨star_mem hx, star c, ?_⟩
    rw [star_mul, star_mul, star_star, ← mul_assoc]
    rfl

theorem eq_zero_of_ends_eq_zero {W : Equiv.Perm K} {A : StarSubalgebra ℂ C(I, Mat K)}
    {U : C(I, Mat K)} {hU : star U * U = 1} {hU' : U * star U = 1} (h0 : U 0 = 1)
    {y : C(I, Mat K)} (hy : y ∈ conjAlgebra A U hU hU') (h : ends W y = 0) : y = 0 := by
  obtain ⟨-, c, rfl⟩ := hy
  have h1 : (U * ContinuousMap.const I c * star U) 0 = 0 := congrArg Prod.fst h
  have h2 : c = 0 := by simpa [h0] using h1
  have h3 : ContinuousMap.const I (0 : Mat K) = 0 := rfl
  rw [h2, h3, mul_zero, zero_mul]

end Subalgebra

theorem conjPath_mul_star {K : Type*} [Fintype K] [DecidableEq K] (v : ℕ) :
    conjPath K v * star (conjPath K v) = 1 := by
  ext1 s
  exact mul_eq_one_comm.1 (DFunLike.congr_fun (star_mul_conjPath v) s)

/-- Coherent sequences of the tower can be decomposed. -/
theorem decomposable_tower : tower.Decomposable := by
  intro N₀ ι _ G hG ε hε
  choose M hNM hM using fun i => exists_osc_le (hG i) (δ := ε / 4) (by positivity)
  obtain ⟨M₀, hM₀⟩ := (Set.finite_range M).bddAbove
  obtain ⟨R, hR⟩ := (Set.finite_range fun i => ‖G i N₀‖).bddAbove
  obtain ⟨j, hj⟩ := exists_nat_gt (2 * R / ε)
  set m := max N₀ (max M₀ j) with hm
  have hmN : N₀ ≤ m := le_max_left _ _
  have hmM : ∀ i, M i ≤ m := fun i =>
    (hM₀ ⟨i, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hv : 0 < m + 1 := m.succ_pos
  have hRv : |R| / ((m + 1 : ℕ) : ℝ) ≤ ε / 2 ∨ ∀ i : ι, False := by
    by_cases hι : Nonempty ι
    · left
      have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR ⟨hι.some, rfl⟩)
      have h1 : (j : ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)
      rw [abs_of_nonneg hR0, div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hj
      push_cast
      nlinarith
    · exact Or.inr fun i => hι ⟨i⟩
  have hosc : ∀ i, ∀ s t : I, ‖(show C(I, Mat (stage m).K) from G i m) s -
      (show C(I, Mat (stage m).K) from G i m) t‖ ≤ ε / 4 := fun i => hM i m (hmM i)
  have hmem : ∀ i, (show C(I, Mat (stage m).K) from G i m) ∈
      intervalAlgebra (stage m).W (stage m).P := fun i => (hG i m hmN).1
  let k : C(I, Mat ((stage m).K × Slot (m + 1))) :=
    scalarPath (stage m).K fun σ => √(weight (m + 1) σ)
  have hk : star k * k = scalarPath (stage m).K (weight (m + 1)) := by
    rw [star_scalarPath, scalarPath_mul]
    exact congrArg _ (funext fun σ => Real.mul_self_sqrt (weight_mem hv σ).1)
  have h1 : star (1 : C(I, Mat ((stage m).K × Slot (m + 1)))) * 1 = 1 := by simp
  have h1' : (1 : C(I, Mat ((stage m).K × Slot (m + 1)))) * star 1 = 1 := by simp
  refine ⟨m + 1, by omega, k, scalarPath_mem _ _, ?_, conjAlgebra _ 1 h1 h1',
    conjAlgebra _ (conjPath (stage m).K (m + 1)) (star_mul_conjPath _) (conjPath_mul_star _),
    fun _ h => h.1, fun _ h => h.1, fun c hc h => ?_, fun d hd h => ?_, fun i => ?_⟩
  · exact norm_scalarPath_le fun σ =>
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 (weight_mem hv σ).2⟩
  · exact eq_zero_of_ends_eq_zero rfl hc h
  · exact eq_zero_of_ends_eq_zero (conjPath_zero _) hd h
  · have hsucc : G i (m + 1) = connect (m + 1) (show C(I, Mat (stage m).K) from G i m) :=
      (hG i m hmN).2
    rw [hsucc]
    refine ⟨?_, ⟨ContinuousMap.const I (firstConst (m + 1) (G i m)),
      ⟨firstConst_mem _ (hmem i), firstConst (m + 1) (G i m), by rw [one_mul, star_one, mul_one]⟩, ?_⟩,
      ⟨_, ⟨secondConst_mem hv (hmem i), _, rfl⟩, ?_⟩⟩
    · change star k * k * _ = _ * (star k * k)
      rw [hk]
      ext1 s
      exact (scalarPath_mul_apply _ _ s).trans (mul_scalarPath_apply _ _ s).symm
    · change ‖star k * k * _ - _‖ ≤ ε
      rw [hk]
      exact (norm_sub_firstConst_le hv (by positivity) (hosc i)).trans (by linarith)
    · change ‖(1 - star k * k) * _ - _‖ ≤ ε
      rw [hk]
      have hGR : ‖(show C(I, Mat (stage m).K) from G i m) 0‖ ≤ |R| :=
        (((show C(I, Mat (stage m).K) from G i m).norm_coe_le_norm 0).trans
          ((hG i).norm_le hmN)).trans ((hR ⟨i, rfl⟩).trans (le_abs_self R))
      refine (norm_sub_secondConst_le hv (by positivity) hGR (hosc i)).trans ?_
      rcases hRv with h | h
      · linarith
      · exact (h i).elim

/-- The coordinate path `2 t - 1`. -/
def coordinate : C(I, Mat (stage 0).K) :=
  ⟨fun t => ((2 * (t : ℝ) - 1 : ℝ) : ℂ) • (1 : Mat (stage 0).K), by fun_prop⟩

theorem coordinate_mem : coordinate ∈ intervalAlgebra (stage 0).W (stage 0).P := by
  have h : pr (stage 0).P = 1 := by
    change (diagonal fun _ => if true = true then (1 : ℂ) else 0) = 1
    simp
  rw [mem_intervalAlgebra, mem_endAlgebra, h]
  simp

theorem coordinate_selfAdjoint : IsSelfAdjoint coordinate := by
  rw [isSelfAdjoint_iff]
  ext1 t
  change star (((2 * (t : ℝ) - 1 : ℝ) : ℂ) • (1 : Mat (stage 0).K)) = _
  rw [star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
  rfl

theorem coordinate_oppositeEnds : OppositeEnds (stage 0).W (stage 0).P coordinate := by
  have h : pr (stage 0).P = 1 := by
    change (diagonal fun _ => if true = true then (1 : ℂ) else 0) = 1
    simp
  have h0 : coordinate 0 = -1 := by
    change ((2 * ((0 : I) : ℝ) - 1 : ℝ) : ℂ) • (1 : Mat (stage 0).K) = -1
    simp
  have h1 : coordinate 1 = 1 := by
    change ((2 * ((1 : I) : ℝ) - 1 : ℝ) : ℂ) • (1 : Mat (stage 0).K) = 1
    norm_num
  have hc : Fintype.card (stage 0).K = 1 := Fintype.card_unit
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]; simp
  · rw [h1, map_one]; simp
  · rw [h0, h1, map_one, chi, chi, h]
    simp [det_neg, hc]

/-- The limit does not have real rank zero. -/
theorem not_realRankZero_limit : ¬ RealRankZero tower.limit := by
  intro hRR
  obtain ⟨a, Ga, hGa, hGa0, -, ha⟩ := Tower.exists_lift (T := tower) 0 coordinate_mem 0
  have hGa_opp : ∀ m, IsSelfAdjoint (show C(I, Mat (stage m).K) from Ga m) ∧
      OppositeEnds (stage m).W (stage m).P (show C(I, Mat (stage m).K) from Ga m) := by
    intro m
    induction m with
    | zero =>
      rw [hGa0]
      exact ⟨coordinate_selfAdjoint, coordinate_oppositeEnds⟩
    | succ m ih =>
      rw [(hGa m m.zero_le).2]
      exact ⟨ih.1.map (connect (m + 1)), ih.2.connect (m + 1)⟩
  have ha_sa : IsSelfAdjoint a := by
    rw [isSelfAdjoint_iff, ← sub_eq_zero]
    refine norm_le_zero_iff.1 (lp.norm_le_of_forall_le le_rfl fun m => ?_)
    rw [Tower.sub_app, Tower.star_app, ha m m.zero_le, ← map_star, ← map_sub]
    have h : star (Ga m) = Ga m := (hGa_opp m).1.star_eq
    rw [h, sub_self, map_zero, norm_zero]
  have ha_mem : a ∈ tower.limit := StarSubalgebra.le_topologicalClosure _ ⟨0, Ga, hGa, ha⟩
  obtain ⟨b, hb, hfin, hab⟩ := hRR ⟨a, ha_mem⟩ (Subtype.ext ha_sa) (1 / 4) (by norm_num)
  -- a small real shift makes `b` invertible
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ : ∃ r ∈ Set.Ioo (0 : ℝ) (1 / 4), (r : ℂ) ∉ spectrum ℂ b := by
    by_contra hcon
    push Not at hcon
    refine (Set.Ioo_infinite (show (0 : ℝ) < 1 / 4 by norm_num)) ?_
    exact Set.Finite.of_finite_image (hfin.subset (Set.image_subset_iff.2 hcon))
      Complex.ofReal_injective.injOn
  obtain ⟨u, hu⟩ : ∃ u : tower.limit, u * (b - algebraMap ℂ _ (r : ℂ)) = 1 := by
    have h1 : IsUnit (algebraMap ℂ tower.limit (r : ℂ) - b) := not_not.1 hr
    have h2 : IsUnit (b - algebraMap ℂ tower.limit (r : ℂ)) := by
      rw [← neg_sub]; exact h1.neg
    obtain ⟨w, hw⟩ := h2
    exact ⟨↑w⁻¹, by rw [← hw, Units.inv_mul]⟩
  set c : tower.limit := b - algebraMap ℂ _ (r : ℂ) with hc
  have hc_sa : IsSelfAdjoint c := hb.sub (by
    rw [isSelfAdjoint_iff, ← algebraMap_star_comm, Complex.star_def, Complex.conj_ofReal])
  have hac : ‖a - (c : tower.Prod)‖ < 1 / 2 := by
    have e : a - (c : tower.Prod) = (a - b) + algebraMap ℂ tower.Prod (r : ℂ) := by
      rw [hc]
      change a - ((b : tower.Prod) - algebraMap ℂ tower.Prod (r : ℂ)) = _
      abel
    have h1 : ‖a - (b : tower.Prod)‖ < 1 / 4 := hab
    have h2 : ‖algebraMap ℂ tower.Prod (r : ℂ)‖ ≤ 1 / 4 := by
      rw [norm_algebraMap', Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      exact hr1.le
    rw [e]
    linarith [norm_add_le (a - (b : tower.Prod)) (algebraMap ℂ tower.Prod (r : ℂ))]
  -- approximate by a self-adjoint coherent sequence
  obtain ⟨δ, hδ0, hδ1, hδu⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ ‖u‖ * (2 * δ) < 1 := by
    refine ⟨1 / (4 * (‖u‖ + 1)), by positivity, ?_, ?_⟩
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [norm_nonneg u]
    · rw [mul_one_div, mul_div_assoc', div_lt_one (by positivity)]
      linarith [norm_nonneg u]
  obtain ⟨y, N, G, hG, hy, hcy⟩ := Tower.exists_eventual_near c hδ0
  let G' : ∀ m, tower.B m := (1 / 2 : ℂ) • (G + star G)
  let y' : tower.Prod := (1 / 2 : ℂ) • (y + star y)
  have hG' : Tower.Coherent N G' := (hG.add hG.star).smul _
  have hy' : ∀ m, N ≤ m → y' m = tower.ev m (G' m) := fun m hm => by
    change (1 / 2 : ℂ) • (y m + star (y m)) = tower.ev m ((1 / 2 : ℂ) • (G m + star (G m)))
    rw [map_smul, map_add, map_star, hy m hm]
  have hcy' : ‖(c : tower.Prod) - y'‖ < δ := by
    have hcs : star (c : tower.Prod) = c := congrArg Subtype.val hc_sa.star_eq
    have e : (c : tower.Prod) - y' = (1 / 2 : ℂ) • ((c - y) + star (c - y)) := by
      rw [star_sub, hcs, show (c : tower.Prod) - y + (c - star y) = (2 : ℂ) • (c : tower.Prod) -
        (y + star y) by rw [two_smul]; abel, smul_sub, smul_smul]
      norm_num [y']
    have h1 := norm_add_le ((c : tower.Prod) - y) (star (c - y))
    rw [norm_star] at h1
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [e, norm_smul, h2]
    linarith
  obtain ⟨M, hNM, hM⟩ := exists_osc_le hG' hδ0
  let g : C(I, Mat (stage M).K) := G' M
  let aM : C(I, Mat (stage M).K) := Ga M
  have hg_sa : IsSelfAdjoint g := by
    change star ((1 / 2 : ℂ) • (G M + star (G M))) = (1 / 2 : ℂ) • (G M + star (G M))
    rw [star_smul, star_add, star_star, add_comm]
    congr 1
    norm_num [Complex.star_def]
  have hyM : y' M = (g 0, tw (stage M).W (g 1)) := hy' M hNM
  have haM : a M = (aM 0, tw (stage M).W (aM 1)) := ha M M.zero_le
  have hclose : ‖y' M - a M‖ < 1 := by
    have h1 : ‖y' - a‖ < 1 := by
      have e : y' - a = -((c : tower.Prod) - y') - (a - c) := by abel
      rw [e]
      have := norm_sub_le (-((c : tower.Prod) - y')) (a - c)
      rw [norm_neg] at this
      linarith
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (y' - a) M).trans_lt h1
  rw [hyM, haM] at hclose
  refine (hGa_opp M).2.not_close (g := g) (hGa M M.zero_le).1 (hG' M hNM).1 (hGa_opp M).1 hg_sa
    (fun s => ?_) ((le_max_left _ _).trans_lt hclose) ((le_max_right _ _).trans_lt hclose)
  -- all values of `g` are invertible
  let uM : Mat (stage M).K := ((u : tower.Prod) M).1
  let cM : Mat (stage M).K := ((c : tower.Prod) M).1
  have huc : uM * cM = 1 := by
    have h1 : (u : tower.Prod) * c = 1 := congrArg Subtype.val hu
    have h2 : (u : tower.Prod) M * (c : tower.Prod) M = 1 := by
      rw [← Tower.mul_app, h1, Tower.one_app]
    exact congrArg Prod.fst h2
  have huM : ‖uM‖ ≤ ‖u‖ :=
    (le_max_left _ _).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero (u : tower.Prod) M)
  have hcg : ‖cM - g 0‖ ≤ δ := by
    have h1 : ‖(c : tower.Prod) M - y' M‖ ≤ δ :=
      (lp.norm_apply_le_norm ENNReal.top_ne_zero ((c : tower.Prod) - y') M).trans hcy'.le
    rw [hyM] at h1
    exact (le_max_left _ _).trans h1
  have hgs : ‖g 0 - g s‖ ≤ δ := hM M le_rfl 0 s
  have h1 : ‖uM * (cM - g s)‖ < 1 := by
    have h2 : ‖cM - g s‖ ≤ 2 * δ := by
      have := norm_add_le (cM - g 0) (g 0 - g s)
      rw [sub_add_sub_cancel] at this
      linarith
    calc ‖uM * (cM - g s)‖ ≤ ‖uM‖ * ‖cM - g s‖ := norm_mul_le _ _
      _ ≤ ‖u‖ * (2 * δ) := mul_le_mul huM h2 (norm_nonneg _) (norm_nonneg _)
      _ < 1 := hδu
  have h2 : IsUnit (uM * g s) := by
    have e : uM * g s = 1 - uM * (cM - g s) := by rw [mul_sub, huc]; abel
    rw [e]
    exact isUnit_one_sub_of_norm_lt_one h1
  rw [Matrix.isUnit_iff_isUnit_det, det_mul] at h2
  exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right h2)

/-- **Weak complexity rank at most one does not imply real rank zero**, not even for separable
unital C⋆-algebras. -/
theorem exists_weakComplexityRankLEOne_not_realRankZero_proof :
    ∃ (A : Type) (_ : CStarAlgebra A), TopologicalSpace.SeparableSpace A ∧
      WeakComplexityRankLEOne A ∧ ¬ RealRankZero A := by
  have : ∀ n, SecondCountableTopology (tower.B n) := fun n => by
    have : SecondCountableTopology (Mat (stage n).K) :=
      have := FiniteDimensional.proper ℂ (Mat (stage n).K)
      inferInstance
    exact inferInstanceAs (SecondCountableTopology C(I, Mat (stage n).K))
  exact ⟨tower.limit, inferInstance, Tower.separableSpace_limit,
    Tower.weakComplexityRankLEOne decomposable_tower, not_realRankZero_limit⟩

end TruthMines.Results.WeakComplexityRankRealRank
