module

public import TruthMines.Results.PartitionStability.Multiplication

@[expose] public section

/-!
Telescope on just three legs, leaving every other input in the residual
product. This gives a partition decomposition in every order at least three.
-/

open Finset TruthMines.Core.Algebra.PartitionRank

namespace TruthMines.Results.PartitionStability

noncomputable section

variable {ι K A : Type} [Field K] [CommRing A] [Algebra K A] {n r : ℕ}

theorem triple (D : A →ₗ[K] K) (b h : ι → A) (v : Fin r → A) (c : ι → Fin r → K)
    (hc : ∀ j, b j = h j + ∑ k, c j k • v k) (hz : ∀ i j k, h i * h j * h k = 0)
    (i j o : ι) (a : A) :
    D (b i * b j * b o * a) =
      (∑ k, c i k * D (v k * b j * b o * a)) +
      ((∑ k, c j k * D (h i * v k * b o * a)) + ∑ k, D (h i * h j * v k * a) * c o k) := by
  have he : b i * b j * b o =
      (∑ k, c i k • v k) * b j * b o +
      (h i * (∑ k, c j k • v k) * b o + h i * h j * (∑ k, c o k • v k)) := by
    have hh (t) : ∑ k, c t k • v k = b t - h t := by rw [hc,add_sub_cancel_left]
    rw [hh,hh,hh,mul_sub,mul_sub,sub_mul,sub_mul,sub_mul,hz,sub_zero,
      sub_add_cancel,sub_add_cancel]
  rw [he]
  simp only [add_mul,sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,map_add,map_sum,
    map_smul,smul_eq_mul]
  congr 2
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem three_slices [Nonempty ι] (hn : 2 ≤ n) (D : A →ₗ[K] K) (b h : ι → A)
    (v : Fin r → A) (c : ι → Fin r → K) (hc : ∀ j, b j = h j + ∑ k, c j k • v k)
    (hz : ∀ i j k, h i * h j * h k = 0) : rank (productTable n D b) ≤ 3 * r := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  let s := (univ.erase i).erase j
  let a (f : Fin n → ι) := ∏ l ∈ s, b (f l)
  have ha (x y : Fin n → ι) (h : ∀ l, l ≠ i → l ≠ j → x l = y l) : a x = a y := by
    refine prod_congr rfl fun l hl => ?_
    rw [h l (mem_erase.mp (mem_erase.mp hl).2).1 (mem_erase.mp hl).1]
  choose P hP using fun k => piece_of_local {i} (singleton_nonempty i)
    (fun f => c (f i) k) (fun f o => D (v k * b (f j) * b o * a f))
    (fun x y he => by rw [he i (mem_singleton_self _)])
    (fun x y he o => by
      rw [he j (by simp [hij.symm]),ha x y (fun l hl _ => he l (by simpa))])
  choose Q hQ using fun k => piece_of_local {j} (singleton_nonempty j)
    (fun f => c (f j) k) (fun f o => D (h (f i) * v k * b o * a f))
    (fun x y he => by rw [he j (mem_singleton_self _)])
    (fun x y he o => by
      rw [he i (by simp [hij]),ha x y (fun l _ hl => he l (by simpa))])
  choose W hW using fun k => piece_of_local univ ⟨i,mem_univ i⟩
    (fun f => D (h (f i) * h (f j) * v k * a f)) (fun _ o => c o k)
    (fun x y he => by rw [show x = y from funext fun l => he l (mem_univ _)])
    (fun _ _ _ _ => rfl)
  let Z := Sum.elim P (Sum.elim Q W)
  have hh : Represents Z (productTable n D b) := by
    intro f o
    have he : (∏ l, b (f l)) * b o = b (f i) * b (f j) * b o * a f := by
      rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ _ (show j ∈ univ.erase i by
        simp [hij.symm])]
      unfold a s
      ac_rfl
    simp only [productTable,he,Z,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hP,hQ,hW]
    exact triple D b h v c hc hz _ _ _ _
  exact (rank_le hh).trans (by simp; omega)

end
end TruthMines.Results.PartitionStability
