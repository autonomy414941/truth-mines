module

public import TruthMines.Results.FanSubfieldObstruction.FiveSetReconstruction

/-!
# The bilinear moment of a projected kernel

Over a field of characteristic different from two, deleting any two labels
preserves the total weight of triples with zero unsigned boundary. For the
9-point Chowdhury system the resulting total is the evaluation of a
single symmetric bilinear form on the two determinant vectors.
-/

@[expose] public section

namespace TruthMines.FanSubfieldObstruction

open Finset TruthMines.ArcMatrixKernelRigidity

variable {α K : Type*} [DecidableEq α] [Field K]

private theorem sum_layer_insert {A : Finset α} {x : α} (hx : x ∉ A)
    (n : ℕ) (f : Finset α → K) :
    ∑ T ∈ (insert x A).powersetCard (n + 1), f T =
      (∑ T ∈ A.powersetCard (n + 1), f T) + ∑ E ∈ A.powersetCard n, f (insert x E) := by
  rw [powersetCard_succ_insert hx, sum_union, sum_image]
  · intro E hE F hF he
    have hxE := fun h => hx ((mem_powersetCard.mp hE).1 h)
    have hxF := fun h => hx ((mem_powersetCard.mp hF).1 h)
    simpa [erase_insert hxE, erase_insert hxF] using congrArg (fun s : Finset α => s.erase x) he
  · apply disjoint_left.mpr
    intro T hT hi
    obtain ⟨E, _, rfl⟩ := mem_image.mp hi
    exact hx ((mem_powersetCard.mp hT).1 (mem_insert_self x E))

/-- Removing two labels preserves the total of a triple weighting with zero boundary. -/
theorem triple_sum_delete_two (h2 : (2 : K) ≠ 0) {A Y : Finset α}
    (hAY : A ⊆ Y) (hrem : (Y \ A).card = 2) {f : Finset α → K}
    (hbd : ∀ S ⊆ Y, S.card = 2 → ∑ i ∈ Y \ S, f (insert i S) = 0) :
    fiveSetWeight A f = fiveSetWeight Y f := by
  obtain ⟨x, z, hxz, hp⟩ := card_eq_two.mp hrem
  have hx : x ∈ Y \ A := hp ▸ mem_insert_self x {z}
  have hz : z ∈ Y \ A := hp ▸ (by simp : z ∈ ({x,z} : Finset α))
  obtain ⟨hxY, hxA⟩ := mem_sdiff.mp hx
  obtain ⟨hzY, hzA⟩ := mem_sdiff.mp hz
  have hY : insert x (insert z A) = Y := by
    simpa [hp] using sdiff_union_of_subset hAY
  have hstar (a : α) (ha : a ∈ Y) :
      (∑ E ∈ (Y.erase a).powersetCard 2, f (insert a E)) = 0 := by
    apply sum_edges_eq_zero h2
    intro b hb
    obtain ⟨hba, hbY⟩ := mem_erase.mp hb
    have hd : (Y.erase a).erase b = Y \ {a,b} := by ext i; simp; tauto
    rw [hd, ← hbd {a,b} (by simp [insert_subset_iff, ha, hbY]) (by simp [Ne.symm hba])]
    refine sum_congr rfl fun i _ => congrArg f ?_
    ext t
    simp only [mem_insert, mem_singleton]
    tauto
  have hsx := hstar x hxY
  have hsz := hstar z hzY
  have hpair := hbd {x,z} (by simp [insert_subset_iff, hxY, hzY]) (by simp [hxz])
  have hDiff : Y \ {x,z} = A := by rw [← hY]; ext i; simp; grind
  rw [hDiff] at hpair
  have hxzA : x ∉ insert z A := by simp [hxz, hxA]
  have hzA' : z ∉ insert x A := by simp [hxz.symm, hzA]
  rw [← hY, erase_insert hxzA] at hsx
  rw [← hY, insert_comm x z, erase_insert hzA', sum_layer_insert hxA 1,
    powersetCard_one, sum_map] at hsz
  have hpair' : (∑ i ∈ A, f (insert z (insert x {i}))) = 0 := by
    simpa only [insert_comm, pair_comm] using hpair
  change (∑ E ∈ A.powersetCard 2, f (insert z E)) + (∑ i ∈ A, f (insert z (insert x {i}))) = 0 at hsz
  rw [hpair', add_zero] at hsz
  unfold fiveSetWeight
  rw [← hY, sum_layer_insert hxzA 2, hsx, add_zero, sum_layer_insert hzA 2, hsz, add_zero]

/-- Cofactor functional giving the determinant of a test vector and an ordered triple. -/
noncomputable def tripleCovector (v : Fin 9 → Fin 4 → K) (T : Finset (Fin 9)) :
    (Fin 4 → K) →ₗ[K] K :=
  if h : T.card = 3 then
    ∑ j : Fin 4, ((-1 : K) ^ (j : ℕ) *
      (Matrix.of (fun i : Fin 3 => fun k : Fin 3 =>
        v (T.orderEmbOfFin h i) (j.succAbove k))).det) • LinearMap.proj j
  else 0

theorem tripleCovector_apply_point (v : Fin 9 → Fin 4 → K) (T : Finset (Fin 9)) (u : Fin 9) :
    tripleCovector v T (v u) = detRow v u T := by
  by_cases h : T.card = 3
  · simp only [tripleCovector, detRow, dite_eq_left h, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, LinearMap.proj_apply]
    rw [Matrix.det_succ_row_zero]
    apply sum_congr rfl
    intro j _
    change _ = (-1 : K) ^ (j : ℕ) * v u j *
      (Matrix.of (fun i : Fin 3 => fun k : Fin 3 =>
        v (T.orderEmbOfFin h i) (j.succAbove k))).det
    ring
  · simp [tripleCovector, detRow, h]

/-- Sum of the rank-one symmetric forms defined by the weighted row covectors. -/
noncomputable def tripleMomentForm (v : Fin 9 → Fin 4 → K) (y : Finset (Fin 9) → K) :
    (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] K :=
  ∑ T ∈ univ.powersetCard 3, y T • (tripleCovector v T).smulRight (tripleCovector v T)

theorem tripleMomentForm_apply (v : Fin 9 → Fin 4 → K) (y : Finset (Fin 9) → K)
    (a b : Fin 4 → K) :
    tripleMomentForm v y a b =
      ∑ T ∈ univ.powersetCard 3, y T * (tripleCovector v T a * tripleCovector v T b) := by
  simp [tripleMomentForm, LinearMap.sum_apply, LinearMap.smulRight_apply]

theorem tripleMomentForm_symm (v : Fin 9 → Fin 4 → K) (y : Finset (Fin 9) → K)
    (a b : Fin 4 → K) : tripleMomentForm v y a b = tripleMomentForm v y b a := by
  rw [tripleMomentForm_apply, tripleMomentForm_apply]
  exact sum_congr rfl fun T _ => by rw [mul_comm (tripleCovector v T a)]

/-- Every five-set measurement of a 9-point Chowdhury kernel evaluates the same
bilinear moment on its pair of determinant vectors. -/
theorem fiveSetWeight_eq_tripleMoment (h2 : (2 : K) ≠ 0) {v : Fin 9 → Fin 4 → K}
    {y : Finset (Fin 9) → K} (hy : InChowdhuryLeftKernel v 2 y)
    (a b : Fin 9) (hab : a ≠ b) {A : Finset (Fin 9)}
    (hA : A.card = 5) (hd : Disjoint A {a,b}) :
    fiveSetWeight A (fun T => y T * ∏ u ∈ ({a,b} : Finset _), detRow v u T) =
      tripleMomentForm v y (v a) (v b) := by
  let U : Finset (Fin 9) := {a,b}
  let Y := univ \ U
  let f (T : Finset (Fin 9)) := y T * ∏ u ∈ U, detRow v u T
  have hU : U.card = 2 := by simp [U, hab]
  have hAY : A ⊆ Y := by simpa [Y, U, subset_sdiff] using hd
  have hr : (Y \ A).card = 2 := by
    rw [card_sdiff_of_subset hAY, card_sdiff_of_subset (subset_univ U), hA, hU, card_univ, Fintype.card_fin]
  have hz {T : Finset (Fin 9)} (hi : ¬ Disjoint T U) : f T = 0 := by
    obtain ⟨i, hiT, hiU⟩ := not_disjoint_iff.mp hi
    have hzero : ∏ u ∈ U, detRow v u T = 0 := prod_eq_zero hiU (detRow_of_mem v hiT)
    simp [f, hzero]
  have hbd (S : Finset (Fin 9)) (hSY : S ⊆ Y) (hc : S.card = 2) :
      ∑ i ∈ Y \ S, f (insert i S) = 0 := by
    exact (chowdhury_column_sum_restrict v y S U).trans
      (hy S U hc hU (subset_sdiff.mp hSY).2)
  have hfull : (∑ T ∈ Y.powersetCard 3, f T) = ∑ T ∈ univ.powersetCard 3, f T := by
    apply sum_subset (powersetCard_mono (subset_univ Y))
    intro T hT hnot
    apply hz
    intro hdis
    exact hnot (mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨subset_univ _, hdis⟩,
      (mem_powersetCard.mp hT).2⟩)
  change fiveSetWeight A f = _
  rw [triple_sum_delete_two h2 hAY hr hbd, fiveSetWeight, hfull, tripleMomentForm_apply]
  apply sum_congr rfl
  intro T _
  simp [f, U, hab, tripleCovector_apply_point]

end TruthMines.FanSubfieldObstruction
