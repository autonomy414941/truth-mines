module

public import TruthMines.Results.WeakComplexityRankRealRank.Interval
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The approximate decomposition of one connecting map

Give the slots of the `i`-th forward and of the `i`-th backward copy the weight `i / v`, where
forward copies are numbered from `0` to `v` and backward copies from `1` to `v`. Let `h` be the
corresponding constant diagonal path. For a path `g` of small oscillation, `h * connect v g` is close
to a constant path of the next interval algebra. The path `(1 - h) * connect v g` is close to
`U c U⋆` for a constant `c` and a fixed unitary path `U`. The latter is a product of two paths, each
joining `1` to a scalar multiple of an involution of the slots.
-/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace TruthMines.Results.WeakComplexityRankRealRank

/-- The unit interval. -/
local notation "I" => unitInterval

section Rotation

variable {K S : Type*} [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]

theorem norm_le_one_of_star_mul_self {U : Mat K} (h : star U * U = 1) : ‖U‖ ≤ 1 := by
  have h1 : ‖U‖ * ‖U‖ = ‖(1 : Mat K)‖ := by rw [← CStarRing.norm_star_mul_self, h]
  have h2 : ‖(1 : Mat K)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => by simp
  nlinarith [norm_nonneg U]

/-- The permutation matrix of a map of the slots. -/
def slotMatrix (K : Type*) [DecidableEq K] (ρ : S → S) : Mat (K × S) :=
  fun x y => if (x.1, ρ x.2) = y then 1 else 0

theorem slotMatrix_mul (ρ : S → S) (N : Mat (K × S)) (x y : K × S) :
    (slotMatrix K ρ * N) x y = N (x.1, ρ x.2) y := by
  simp [slotMatrix, mul_apply]

theorem slotMatrix_mul_self {ρ : S → S} (hρ : Function.Involutive ρ) :
    slotMatrix K ρ * slotMatrix K ρ = 1 := by
  ext ⟨i, s⟩ y
  rw [slotMatrix_mul]
  simp [slotMatrix, hρ s, one_apply]

omit [Fintype K] [Fintype S] in
theorem star_slotMatrix {ρ : S → S} (hρ : Function.Involutive ρ) :
    star (slotMatrix K ρ) = slotMatrix K ρ := by
  ext ⟨i, s⟩ ⟨j, t⟩
  have h : ((j, ρ t) = (i, s)) ↔ ((i, ρ s) = (j, t)) := by
    simp only [Prod.mk.injEq]
    exact and_congr eq_comm ⟨fun h => by rw [← h, hρ], fun h => by rw [← h, hρ]⟩
  rw [star_apply]
  simp only [slotMatrix, h]
  split_ifs <;> simp

theorem slotMatrix_mul_bd {ρ : S → S} (hρ : Function.Involutive ρ) (M : S → Mat K) :
    slotMatrix K ρ * bd M = bd (M ∘ ρ) * slotMatrix K ρ := by
  have h : bd (M ∘ ρ) * slotMatrix K ρ = star (slotMatrix K ρ * star (bd (M ∘ ρ))) := by
    rw [star_mul, star_star, star_slotMatrix hρ]
  rw [h, ← map_star]
  ext ⟨i, s⟩ ⟨j, t⟩
  rw [star_apply, slotMatrix_mul, slotMatrix_mul, bd_apply, bd_apply]
  simp only [Pi.star_apply, Function.comp_apply, hρ t, star_apply]
  by_cases hst : ρ s = t
  · subst hst
    simp [hρ s]
  · have hst' : ρ t ≠ s := fun h => hst (by rw [← h, hρ])
    simp [hst, hst']

/-- A path of unitaries from `1` to a scalar multiple of a slot involution. -/
def rot (K : Type*) [DecidableEq K] (ρ : S → S) (s : I) : Mat (K × S) :=
  (Real.cos (Real.pi * s / 2) : ℂ) • (1 : Mat (K × S)) +
    (Complex.I * (Real.sin (Real.pi * s / 2) : ℂ)) • slotMatrix K ρ

omit [Fintype K] [Fintype S] in
theorem continuous_rot (ρ : S → S) : Continuous (rot K ρ) := by
  unfold rot
  fun_prop

theorem star_rot {ρ : S → S} (hρ : Function.Involutive ρ) (s : I) :
    star (rot K ρ s) = (Real.cos (Real.pi * s / 2) : ℂ) • (1 : Mat (K × S)) -
      (Complex.I * (Real.sin (Real.pi * s / 2) : ℂ)) • slotMatrix K ρ := by
  rw [rot, star_add, star_smul, star_smul, star_one, star_slotMatrix hρ, sub_eq_add_neg, ← neg_smul]
  congr 2
  · simp only [Complex.star_def, Complex.conj_ofReal]
  · simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I, neg_mul]

theorem trig_aux (θ : ℝ) :
    ((Real.cos θ : ℂ)) * (Real.cos θ : ℂ) - (Complex.I * (Real.sin θ : ℂ)) *
      (Complex.I * (Real.sin θ : ℂ)) = 1 := by
  have h : ((Real.sin θ : ℂ)) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  linear_combination h - (Real.sin θ : ℂ) ^ 2 * Complex.I_sq

theorem rot_mul_star {ρ : S → S} (hρ : Function.Involutive ρ) (s : I) :
    rot K ρ s * star (rot K ρ s) = 1 := by
  rw [star_rot hρ, rot]
  simp only [add_mul, mul_sub, smul_mul_smul_comm, mul_one, one_mul, slotMatrix_mul_self hρ]
  rw [← sub_eq_zero]
  have := trig_aux (Real.pi * s / 2)
  rw [mul_comm (Complex.I * _) ((Real.cos _ : ℝ) : ℂ)]
  calc _ = ((Real.cos (Real.pi * s / 2) : ℂ) * (Real.cos (Real.pi * s / 2) : ℂ) -
        (Complex.I * (Real.sin (Real.pi * s / 2) : ℂ)) *
          (Complex.I * (Real.sin (Real.pi * s / 2) : ℂ)) - 1) • (1 : Mat (K × S)) := by
        rw [sub_smul, sub_smul, one_smul]; abel
    _ = 0 := by rw [this, sub_self, zero_smul]

theorem star_mul_rot {ρ : S → S} (hρ : Function.Involutive ρ) (s : I) :
    star (rot K ρ s) * rot K ρ s = 1 :=
  mul_eq_one_comm.1 (rot_mul_star hρ s)

omit [Fintype K] [Fintype S] in
theorem rot_zero (ρ : S → S) : rot K ρ 0 = 1 := by simp [rot]

omit [Fintype K] [Fintype S] in
theorem rot_one (ρ : S → S) : rot K ρ 1 = Complex.I • slotMatrix K ρ := by simp [rot]

/-- A block diagonal matrix with invariant blocks commutes with the rotation. -/
theorem rot_mul_bd {ρ : S → S} (hρ : Function.Involutive ρ) {M : S → Mat K} (hM : M ∘ ρ = M)
    (s : I) : rot K ρ s * bd M * star (rot K ρ s) = bd M := by
  have h : rot K ρ s * bd M = bd M * rot K ρ s := by
    rw [rot, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
      one_mul, mul_one, slotMatrix_mul_bd hρ, hM]
  rw [h, mul_assoc, rot_mul_star hρ, mul_one]

/-- At the end of the path the rotation permutes the blocks. -/
theorem rot_one_conj {ρ : S → S} (hρ : Function.Involutive ρ) (M : S → Mat K) :
    rot K ρ 1 * bd M * star (rot K ρ 1) = bd (M ∘ ρ) := by
  rw [rot_one, star_smul, star_slotMatrix hρ, smul_mul_assoc, slotMatrix_mul_bd hρ,
    smul_mul_smul_comm, mul_assoc, slotMatrix_mul_self hρ, mul_one]
  simp

end Rotation

section Weights

/-- The involution pairing backward copies with the forward copies of the same weight. -/
def swapSucc (v : ℕ) : Slot v → Slot v
  | (.inl i, false) => Fin.cases (.inl 0, false) (fun j => (.inr j, true)) i
  | (.inr j, true) => (.inl j.succ, false)
  | (.inl i, true) => (.inl i, true)
  | (.inr j, false) => (.inr j, false)

/-- The involution pairing backward copies with the preceding forward copies. -/
def swapCast (v : ℕ) : Slot v → Slot v
  | (.inl i, false) => Fin.lastCases (.inl (Fin.last v), false) (fun j => (.inr j, true)) i
  | (.inr j, true) => (.inl j.castSucc, false)
  | (.inl i, true) => (.inl i, true)
  | (.inr j, false) => (.inr j, false)

theorem swapCast_last (v : ℕ) :
    swapCast v (.inl (Fin.last v), false) = (.inl (Fin.last v), false) := by
  simp [swapCast]

theorem swapCast_castSucc (v : ℕ) (j : Fin v) :
    swapCast v (.inl j.castSucc, false) = (.inr j, true) := by
  simp [swapCast]

theorem swapSucc_involutive (v : ℕ) : Function.Involutive (swapSucc v) := by
  rintro ⟨i | j, _ | _⟩
  · induction i using Fin.cases <;> rfl
  all_goals rfl

theorem swapCast_involutive (v : ℕ) : Function.Involutive (swapCast v) := by
  rintro ⟨i | j, _ | _⟩
  · induction i using Fin.lastCases with
    | last => rw [swapCast_last, swapCast_last]
    | cast j => rw [swapCast_castSucc]; rfl
  · rfl
  · rfl
  · exact swapCast_castSucc v j

/-- The weight of a slot in the positive contraction `h`. -/
def weight (v : ℕ) : Slot v → ℝ
  | (.inl i, _) => (i : ℕ) / v
  | (.inr j, _) => ((j : ℕ) + 1) / v

/-- The weight of a slot in the constant matrix approximating `1 - h`. -/
def coweight (v : ℕ) : Slot v → ℝ
  | (.inl i, _) => 1 - (i : ℕ) / v
  | (.inr j, _) => 1 - (j : ℕ) / v

theorem weight_swapSucc (v : ℕ) (σ : Slot v) : weight v (swapSucc v σ) = weight v σ := by
  rcases σ with ⟨i | j, _ | _⟩
  · induction i using Fin.cases <;> simp [swapSucc, weight]
  all_goals simp [swapSucc, weight]

theorem coweight_swapCast (v : ℕ) (σ : Slot v) : coweight v (swapCast v σ) = coweight v σ := by
  rcases σ with ⟨i | j, _ | _⟩
  · induction i using Fin.lastCases with
    | last => rw [swapCast_last]
    | cast j => rw [swapCast_castSucc]; simp [coweight]
  all_goals simp [swapCast, coweight]

variable {v : ℕ}

theorem weight_mem (hv : 0 < v) (σ : Slot v) : 0 ≤ weight v σ ∧ weight v σ ≤ 1 := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  rcases σ with ⟨i | j, b⟩
  · have : ((i : ℕ) : ℝ) ≤ v := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    exact ⟨by simp only [weight]; positivity, (div_le_one hv').2 this⟩
  · have : ((j : ℕ) : ℝ) + 1 ≤ v := by exact_mod_cast j.2
    exact ⟨by simp only [weight]; positivity, (div_le_one hv').2 this⟩

theorem coweight_mem (hv : 0 < v) (σ : Slot v) : 0 ≤ coweight v σ ∧ coweight v σ ≤ 1 := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  rcases σ with ⟨i | j, b⟩
  · have : ((i : ℕ) : ℝ) ≤ v := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    simp only [coweight]
    exact ⟨sub_nonneg.2 ((div_le_one hv').2 this), sub_le_self _ (by positivity)⟩
  · have : ((j : ℕ) : ℝ) ≤ v := by exact_mod_cast j.2.le
    simp only [coweight]
    exact ⟨sub_nonneg.2 ((div_le_one hv').2 this), sub_le_self _ (by positivity)⟩

theorem abs_coweight_sub (v : ℕ) (σ : Slot v) :
    |coweight v σ - (1 - weight v σ)| ≤ 1 / v := by
  rcases σ with ⟨i | j, b⟩
  · simp [coweight, weight]
  · have : 1 - ((j : ℕ) : ℝ) / v - (1 - (((j : ℕ) : ℝ) + 1) / v) = 1 / v := by ring
    simp only [coweight, weight]
    rw [this, abs_of_nonneg (by positivity)]

end Weights

section Main

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The scalar path with values `w σ` on the slot `σ`. -/
def scalarPath (K : Type*) [Fintype K] [DecidableEq K] {v : ℕ} (w : Slot v → ℝ) :
    C(I, Mat (K × Slot v)) :=
  ContinuousMap.const I (bd fun σ => (w σ : ℂ) • (1 : Mat K))

theorem scalarPath_mul {v : ℕ} (w w' : Slot v → ℝ) :
    scalarPath K w * scalarPath K w' = scalarPath K fun σ => w σ * w' σ := by
  ext1 s
  rw [ContinuousMap.mul_apply]
  simp only [scalarPath, ContinuousMap.const_apply]
  rw [← map_mul]
  refine congrArg bd (funext fun σ => ?_)
  simp only [Pi.mul_apply, smul_mul_smul_comm, mul_one, Complex.ofReal_mul]

theorem star_scalarPath {v : ℕ} (w : Slot v → ℝ) : star (scalarPath K w) = scalarPath K w := by
  ext1 s
  rw [ContinuousMap.star_apply]
  simp only [scalarPath, ContinuousMap.const_apply]
  rw [← map_star]
  exact congrArg bd (funext fun σ => by simp [star_smul])

theorem scalarPath_mul_apply {v : ℕ} (w : Slot v → ℝ) (g : C(I, Mat K)) (s : I) :
    (scalarPath K w * connect v g) s = bd fun σ => (w σ : ℂ) • g (slotPath v σ s) := by
  rw [ContinuousMap.mul_apply, connect_apply]
  simp only [scalarPath, ContinuousMap.const_apply]
  rw [← map_mul]
  exact congrArg bd (funext fun σ => by simp)

theorem mul_scalarPath_apply {v : ℕ} (w : Slot v → ℝ) (g : C(I, Mat K)) (s : I) :
    (connect v g * scalarPath K w) s = bd fun σ => (w σ : ℂ) • g (slotPath v σ s) := by
  rw [ContinuousMap.mul_apply, connect_apply]
  simp only [scalarPath, ContinuousMap.const_apply]
  rw [← map_mul]
  exact congrArg bd (funext fun σ => by simp)

theorem smul_pair_mem {W : Equiv.Perm K} {P : K → Bool} {M N : Mat K}
    (h : (M, tw W N) ∈ endAlgebra P) (c : ℂ) : (c • M, tw W (c • N)) ∈ endAlgebra P := by
  have := (endAlgebra P).smul_mem h c
  rwa [Prod.smul_mk, ← map_smul] at this

theorem scalarPath_mem (W : Equiv.Perm K) (P : K → Bool) {v : ℕ} {f : ℝ → ℝ} :
    (scalarPath K fun σ => f (weight v σ)) ∈ intervalAlgebra (nextPerm W v) (nextSet W P v) := by
  have h1 : ((1 : Mat K), tw W 1) ∈ endAlgebra P := by
    rw [map_one]; exact (endAlgebra P).one_mem
  refine mem_intervalAlgebra_next (M := fun σ => (f (weight v σ) : ℂ) • (1 : Mat K))
    (N := fun σ => (f (weight v σ) : ℂ) • (1 : Mat K)) rfl rfl (fun i => smul_pair_mem h1 _)
    (fun j => smul_pair_mem h1 _) rfl (fun j => ?_) (fun j => ?_) <;>
  simp [weight]

theorem norm_scalarPath_le {v : ℕ} {w : Slot v → ℝ} (h : ∀ σ, 0 ≤ w σ ∧ w σ ≤ 1) :
    ‖scalarPath K w‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).2 fun s => norm_bd_le _ zero_le_one fun σ => ?_
  have h1 : ‖(1 : Mat K)‖ ≤ 1 := norm_le_one_of_star_mul_self (by simp)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h σ).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h σ).2).trans h1

/-- The value of `g` at the end corresponding to a half. -/
def endValue (g : C(I, Mat K)) (b : Bool) : Mat K := g (if b then 1 else 0)

/-- The unitary path conjugating constants to the second approximating algebra. -/
def conjPath (K : Type*) [Fintype K] [DecidableEq K] (v : ℕ) : C(I, Mat (K × Slot v)) :=
  ⟨fun s => rot K (swapSucc v) s * rot K (swapCast v) s,
    (continuous_rot _).mul (continuous_rot _)⟩

theorem conjPath_apply (v : ℕ) (s : I) :
    conjPath K v s = rot K (swapSucc v) s * rot K (swapCast v) s := rfl

theorem conjPath_zero (v : ℕ) : conjPath K v 0 = 1 := by
  rw [conjPath_apply, rot_zero, rot_zero, mul_one]

theorem star_mul_conjPath (v : ℕ) : star (conjPath K v) * conjPath K v = 1 := by
  ext1 s
  rw [ContinuousMap.mul_apply, ContinuousMap.star_apply, conjPath_apply, star_mul, mul_assoc,
    ← mul_assoc (star (rot K (swapSucc v) s)), star_mul_rot (swapSucc_involutive v), one_mul,
    star_mul_rot (swapCast_involutive v), ContinuousMap.one_apply]

theorem conjPath_conj_apply (v : ℕ) (N : Mat (K × Slot v)) (s : I) :
    (conjPath K v * ContinuousMap.const I N * star (conjPath K v)) s =
      rot K (swapSucc v) s * (rot K (swapCast v) s * N * star (rot K (swapCast v) s)) *
        star (rot K (swapSucc v) s) := by
  simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, conjPath_apply,
    ContinuousMap.const_apply, star_mul, mul_assoc]

/-- The constant approximating `h * connect v g`. -/
def firstConst (v : ℕ) (g : C(I, Mat K)) : Mat (K × Slot v) :=
  bd fun σ => (weight v σ : ℂ) • endValue g σ.2

/-- The constant whose conjugate approximates `(1 - h) * connect v g`. -/
def secondConst (v : ℕ) (g : C(I, Mat K)) : Mat (K × Slot v) :=
  bd fun σ => (coweight v σ : ℂ) • endValue g σ.2

variable {W : Equiv.Perm K} {P : K → Bool} {g : C(I, Mat K)}

theorem firstConst_mem (v : ℕ) (hg : g ∈ intervalAlgebra W P) :
    ContinuousMap.const I (firstConst v g) ∈
      intervalAlgebra (nextPerm W v) (nextSet W P v) := by
  refine mem_intervalAlgebra_next (M := fun σ => (weight v σ : ℂ) • endValue g σ.2)
    (N := fun σ => (weight v σ : ℂ) • endValue g σ.2) rfl rfl (fun i => smul_pair_mem hg _)
    (fun j => smul_pair_mem hg _) ?_ (fun j => ?_) (fun j => ?_) <;>
  simp [weight]

theorem secondConst_mem {v : ℕ} (hv : 0 < v) (hg : g ∈ intervalAlgebra W P) :
    conjPath K v * ContinuousMap.const I (secondConst v g) * star (conjPath K v) ∈
      intervalAlgebra (nextPerm W v) (nextSet W P v) := by
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  have e0 : (conjPath K (w + 1) * ContinuousMap.const I (secondConst (w + 1) g) *
      star (conjPath K (w + 1))) 0 = secondConst (w + 1) g := by
    rw [conjPath_conj_apply]; simp [rot_zero]
  have e1 : (conjPath K (w + 1) * ContinuousMap.const I (secondConst (w + 1) g) *
      star (conjPath K (w + 1))) 1 =
      bd (((fun σ => (coweight (w + 1) σ : ℂ) • endValue g σ.2) ∘ swapCast (w + 1)) ∘
        swapSucc (w + 1)) := by
    rw [conjPath_conj_apply, secondConst, rot_one_conj (swapCast_involutive _),
      rot_one_conj (swapSucc_involutive _)]
  refine mem_intervalAlgebra_next e0 e1 (fun i => smul_pair_mem hg _)
    (fun j => smul_pair_mem hg _) ?_ (fun j => ?_) (fun j => ?_)
  · have h : swapCast (w + 1) (swapSucc (w + 1) (.inl 0, false)) = (.inr 0, true) :=
      swapCast_castSucc (w + 1) 0
    simp only [Function.comp_apply, h]
    simp [coweight]
  · have h : swapSucc (w + 1) (.inr j, true) = (.inl j.succ, false) := rfl
    simp only [Function.comp_apply, h]
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, swapCast_last]
      have hz : (1 : ℂ) - (w + 1) / (w + 1) = 0 := by
        rw [div_self (by exact_mod_cast Nat.succ_ne_zero w), sub_self]
      simp [coweight, hz]
    | cast j =>
      rw [Fin.succ_castSucc, swapCast_castSucc]
      simp [coweight]
  · have h : swapCast (w + 1) (swapSucc (w + 1) (.inl j.succ, false)) = (.inl j.castSucc, false) :=
      rfl
    simp only [Function.comp_apply, h]
    simp [coweight]

/-- The first approximation. -/
theorem norm_sub_firstConst_le {v : ℕ} (hv : 0 < v) {δ : ℝ} (hδ : 0 ≤ δ)
    (hosc : ∀ s t, ‖g s - g t‖ ≤ δ) :
    ‖scalarPath K (weight v) * connect v g - ContinuousMap.const I (firstConst v g)‖ ≤ δ := by
  refine (ContinuousMap.norm_le _ hδ).2 fun s => ?_
  rw [ContinuousMap.sub_apply, scalarPath_mul_apply, ContinuousMap.const_apply, firstConst,
    ← map_sub]
  refine norm_bd_le _ hδ fun σ => ?_
  rw [Pi.sub_apply, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (weight_mem hv σ).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (weight_mem hv σ).2).trans (hosc _ _)

theorem norm_conj_le {U N : Mat K} (hU : star U * U = 1) : ‖U * N * star U‖ ≤ ‖N‖ := by
  have h1 := norm_le_one_of_star_mul_self hU
  calc ‖U * N * star U‖ ≤ ‖U‖ * ‖N‖ * ‖star U‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖N‖ * 1 := by rw [norm_star]; gcongr
    _ = ‖N‖ := by ring

/-- The second approximation. -/
theorem norm_sub_secondConst_le {v : ℕ} (hv : 0 < v) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : ‖g 0‖ ≤ R)
    (hosc : ∀ s t, ‖g s - g t‖ ≤ δ) :
    ‖(1 - scalarPath K (weight v)) * connect v g -
      conjPath K v * ContinuousMap.const I (secondConst v g) * star (conjPath K v)‖ ≤
        2 * δ + R / v := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun s => ?_
  set r1 := rot K (swapSucc v) s
  set r2 := rot K (swapCast v) s
  have u1 : star r1 * r1 = 1 := star_mul_rot (swapSucc_involutive v) s
  have u2 : star r2 * r2 = 1 := star_mul_rot (swapCast_involutive v) s
  let A : Mat (K × Slot v) := bd fun σ => (coweight v σ : ℂ) • g 0
  let T : Mat (K × Slot v) := bd fun σ => ((1 - weight v σ : ℝ) : ℂ) • g 0
  have hA : r2 * A * star r2 = A :=
    rot_mul_bd (swapCast_involutive v) (funext fun σ => by simp [coweight_swapCast]) s
  have hT : r1 * T * star r1 = T :=
    rot_mul_bd (swapSucc_involutive v) (funext fun σ => by simp [weight_swapSucc]) s
  have b1 : ‖((1 - scalarPath K (weight v)) * connect v g) s - T‖ ≤ δ := by
    have : ((1 - scalarPath K (weight v)) * connect v g) s =
        bd fun σ => ((1 - weight v σ : ℝ) : ℂ) • g (slotPath v σ s) := by
      rw [sub_mul, one_mul, ContinuousMap.sub_apply, scalarPath_mul_apply, connect_apply, ← map_sub]
      refine congrArg bd (funext fun σ => ?_)
      rw [Pi.sub_apply, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [this, ← map_sub]
    refine norm_bd_le _ hδ fun σ => ?_
    have hw := weight_mem hv σ
    rw [Pi.sub_apply, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans (hosc _ _)
  have b2 : ‖secondConst v g - A‖ ≤ δ := by
    rw [secondConst, ← map_sub]
    refine norm_bd_le _ hδ fun σ => ?_
    have hw := coweight_mem hv σ
    rw [Pi.sub_apply, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hw.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw.2).trans (hosc _ _)
  have b3 : ‖A - T‖ ≤ R / v := by
    change ‖bd _ - bd _‖ ≤ _
    rw [← map_sub]
    refine norm_bd_le _ (by positivity) fun σ => ?_
    rw [Pi.sub_apply, ← sub_smul, ← Complex.ofReal_sub, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, div_eq_mul_one_div, mul_comm R]
    exact mul_le_mul (abs_coweight_sub v σ) hR (norm_nonneg _) (by positivity)
  have e : ((1 - scalarPath K (weight v)) * connect v g -
      conjPath K v * ContinuousMap.const I (secondConst v g) * star (conjPath K v)) s =
      (((1 - scalarPath K (weight v)) * connect v g) s - T) - r1 * (A - T) * star r1 -
        r1 * (r2 * (secondConst v g - A) * star r2) * star r1 := by
    rw [ContinuousMap.sub_apply, conjPath_conj_apply]
    change _ - r1 * (r2 * secondConst v g * star r2) * star r1 = _
    have e2 : r2 * (secondConst v g - A) * star r2 = r2 * secondConst v g * star r2 - A := by
      rw [mul_sub, sub_mul, hA]
    have e3 : r1 * (A - T) * star r1 = r1 * A * star r1 - T := by rw [mul_sub, sub_mul, hT]
    have e4 : r1 * (r2 * secondConst v g * star r2 - A) * star r1 =
        r1 * (r2 * secondConst v g * star r2) * star r1 - r1 * A * star r1 := by
      rw [mul_sub, sub_mul]
    rw [e2, e3, e4]
    abel
  rw [e]
  have b4 : ‖r1 * (A - T) * star r1‖ ≤ R / v := (norm_conj_le u1).trans b3
  have b5 : ‖r1 * (r2 * (secondConst v g - A) * star r2) * star r1‖ ≤ δ :=
    (norm_conj_le u1).trans ((norm_conj_le u2).trans b2)
  refine (norm_sub_le _ _).trans ?_
  have := norm_sub_le (((1 - scalarPath K (weight v)) * connect v g) s - T) (r1 * (A - T) * star r1)
  linarith

end Main

end TruthMines.Results.WeakComplexityRankRealRank
