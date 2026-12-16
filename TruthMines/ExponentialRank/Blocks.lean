import TruthMines.ExponentialRank.Tests
import TruthMines.ExponentialRank.Recovery

/-! Repeat a multiplication rule on blocks of slots, padding unused slots
with ones. The resulting product formula applies term by term in any tensor. -/

namespace TruthMines.ExponentialRank
open Finset
noncomputable section

variable {F K S W O : Type} [Field F] [Field K] [Algebra F K] [Fintype W]
  [Fintype S] {m b : ℕ}

omit [Algebra F K] in
private theorem padding (e : S ↪ Fin b × Fin m) (g : Fin b × Fin m → K → F) (x : S → K) :
    (∏ i, g i (Function.extend e x 1 i)) =
      (∏ i ∈ univ \ univ.image e, g i 1) * ∏ j, g (e j) (x j) := by
  rw [← prod_sdiff (subset_univ (univ.image e)), prod_image e.injective.injOn]
  simp only [e.injective.extend_apply]
  congr 1
  apply prod_congr rfl
  intro i hi
  rw [Function.extend_apply' (f := e) x (1 : Fin b × Fin m → K) i (by simpa using (mem_sdiff.mp hi).2)]
  rfl

theorem repeat_rule (h : ProductRule F K W m) (e : S ↪ Fin b × Fin m) :
    ∃ (g : S → (Fin b → W) → (K →+ F)) (c : (Fin b → W) → K),
      ∀ x : S → K, (∑ w, c w * ∏ i, algebraMap F K (g i w (x i))) = ∏ i, x i := by
  obtain ⟨g,c,h⟩ := h
  let G := fun (w : Fin b → W) (i : Fin b × Fin m) => g i.2 (w i.1)
  let Z := univ \ univ.image e
  refine ⟨fun i w => G w (e i), fun w => (∏ j, c (w j)) *
    algebraMap F K (∏ i ∈ Z, G w i 1), ?_⟩
  intro x
  let y := Function.extend e x 1
  have hh := Fintype.prod_sum (κ := fun _ : Fin b => W)
    (fun j w => c w * ∏ i, algebraMap F K (g i w (y (j,i))))
  have he : (∏ j, ∑ w, c w * ∏ i, algebraMap F K (g i w (y (j,i)))) = ∏ i, x i := by
    refine Eq.trans (prod_congr rfl (fun j _ => h (fun i => y (j,i)))) ?_
    rw [← Fintype.prod_prod_type y]
    exact prod_extend_one_of_injective x e.injective (fun i => mem_univ _)
  rw [← he, hh]
  apply sum_congr rfl
  intro w _
  rw [prod_mul_distrib, mul_assoc]
  congr 1
  have hp := congrArg (algebraMap F K) (padding e (fun i => G w i) x)
  rw [map_mul, map_prod, map_prod, map_prod, Fintype.prod_prod_type] at hp
  rw [map_prod]
  exact hp.symm

variable [Fintype F] [Fintype K] [DecidableEq S] {I : S → Type} [∀ i, Fintype (I i)]

theorem block_bias (h : ProductRule F K W m) (hb : Fintype.card S ≤ b * m)
    (T : O → (∀ i, I i) → F) :
    bias T ^ (Fintype.card W ^ b) ≤ bias (extend K T) := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card (Fin b × Fin m) by simpa)
  obtain ⟨g,c,hg⟩ := repeat_rule h e
  let f : ∀ i, (I i → K) →+ ((Fin b → W) → I i → F) := fun i =>
    { toFun := fun x w j => g i w (x j)
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  rw [show Fintype.card W ^ b = Fintype.card (Fin b → W) by simp]
  apply test_bias T f
  intro x hx o
  have hz : ∀ w, (∑ j : ∀ i, I i, T o j * ∏ i, g i w (x i (j i))) = 0 :=
    fun w => hx w o
  unfold contract extend
  calc
    _ = ∑ j : ∀ i, I i, algebraMap F K (T o j) *
        ∑ w, c w * ∏ i, algebraMap F K (g i w (x i (j i))) := by
          exact sum_congr rfl fun j _ => congrArg (_ * ·) (hg (fun i => x i (j i))).symm
    _ = ∑ w, c w * algebraMap F K (∑ j : ∀ i, I i, T o j * ∏ i, g i w (x i (j i))) := by
      simp only [map_sum, map_mul, map_prod, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = 0 := by simp [hz]

end
end TruthMines.ExponentialRank
