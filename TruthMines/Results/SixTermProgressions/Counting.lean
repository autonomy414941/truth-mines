module

public import TruthMines.Results.SixTermProgressions.Linear
public import TruthMines.Results.SixTermProgressions.Quadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplying the two densities

The square of the free scale of the linear alphabet fits inside the
quadratic interval. Thus translating the admissible radii costs only
a linear factor in the dimension, up to a fixed constant.
-/

@[expose] public section

open Finset
namespace TruthMines.Results.SixTermProgressions

def quadFee (d : ℕ) : ℤ := colors d * (2*(d:ℤ)+1) * (6*5760000)^2

def fee (d : ℕ) : ℤ :=
  (1000000*(d:ℤ)+1) * (((d:ℤ)+1)*(6*300000)^2+1)

theorem quadFee_pos (d : ℕ) : 0 < quadFee d := by
  unfold quadFee colors
  positivity

theorem fee_pos (d : ℕ) : 0 < fee d := by unfold fee; positivity

theorem quadratic_stage {B : ℤ} (hB : 0 < B) (d : ℕ) :
    ∃ S : Finset ℤ, S ⊆ Ico 0 ((base B)^(2*d)) ∧ Safe S ∧
      count^d * (base B)^(2*d) ≤ ((5760000^2)^d * B^2 * quadFee d) * #S := by
  obtain ⟨S,hS,hs,h⟩ := quadratic_pool hB d
  refine ⟨S,hS,hs,?_⟩
  have H := mul_le_mul_of_nonneg_left h (show 0 ≤ ((5760000:ℤ)^2)^d by positivity)
  unfold base at H ⊢
  unfold quadFee
  simp only [Nat.cast_mul, Nat.cast_ofNat] at H
  rw [pow_mul,mul_pow, mul_pow]
  rw [mul_pow] at H
  linarith only [H]

private theorem combine {B M R T X Y Z : ℤ} {d : ℕ}
    (hB : 0 < B) (hM : B^2 ≤ M)
    (hR : 0 < R) (hT : 0 < T) (hZ : 0 ≤ Z)
    (pool : (199997*B)^d ≤ (1000000*(d : ℤ)+1) * X)
    (radii : R*M ≤ T*Y) (slice : X*Y ≤ (((d : ℤ)+1)*(6*300000*B)^2+M)*Z) :
    (199997^d*R)*(300000*B)^d ≤ (300000^d*T*fee d)*Z := by
  have loss : ((d : ℤ)+1)*(6*300000*B)^2+M ≤ (((d : ℤ)+1)*(6*300000)^2+1)*M := by
    linarith [mul_le_mul_of_nonneg_left hM (show 0 ≤ ((d : ℤ)+1)*(6*300000)^2 by positivity)]
  have he := slice.trans (mul_le_mul_of_nonneg_right loss hZ)
  have hm : 0 < M := lt_of_lt_of_le (by positivity) hM
  apply le_of_mul_le_mul_right _ hm
  let L := (1000000*(d : ℤ)+1)
  calc
    _ = 300000^d * ((199997*B)^d * (R*M)) := by rw [mul_pow, mul_pow]; ring
    _ ≤ 300000^d * ((L * X) * (T * Y)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul pool radii (by positivity) (le_trans (by positivity) pool)) (by positivity)
    _ = (300000^d*T*L) * (X*Y) := by ring
    _ ≤ (300000^d*T*L) * (((((d : ℤ)+1)*(6*300000)^2+1)*M)*Z) :=
      mul_le_mul_of_nonneg_left he (by unfold L; positivity)
    _ = _ := by unfold L fee; ring

variable {n : ℕ}

theorem linear_stage {B M R T : ℤ} (hB : 0 < B) (d : ℕ)
    (hM : B^2 ≤ M) (hR : 0 < R) (hT : 0 < T)
    {A : Finset ℤ} (hA : A ⊆ Ico 0 M) (ha : SafeAt n A) (hr : R*M ≤ T*#A) :
    ∃ C : Finset ℤ, C ⊆ Ico 0 ((300000*B)^d) ∧ FreeAt n C ∧
      (199997^d*R)*(300000*B)^d ≤ (300000^d*T*fee d)*#C := by
  obtain ⟨X,hX,hl,hx⟩ := Linear.linear_pool (n := n) hB d
  let q := 300000*B
  have hq : 0 < q := by unfold q; positivity
  have hm : 0 < M := lt_of_lt_of_le (by positivity) hM
  have bits01 (x : ℤ) (i : ℕ) : Linear.bits q d i x = 0 ∨ Linear.bits q d i x = 1 := by
    unfold Linear.bits Linear.bit
    split_ifs <;> simp
  obtain ⟨C,hC,t,ht,h⟩ := SevenTermProgressions.translate (A := X)
    (H := ((d:ℤ)+1)*(6*q)^2) (by positivity) hm hA (norm q 2 (Linear.bits q d) d)
    (fun x _ => norm_bound hq (by decide) (by decide) (bits01 x) d)
  refine ⟨C,hC.trans hX,?_,?_⟩
  · exact descend hq (by simp [Linear.bits]) (by simp [Linear.bits]) (hC.trans hX)
      (fun f hf => hl f (fun i hi => hC (hf i hi))) ha t ht
  · apply combine hB hM hR hT (by positivity) hx hr
    simpa only [q,mul_assoc] using h

open SevenTermProgressions

variable {M : ℤ} {A : Finset ℤ}

theorem window {N : ℕ} (hN : 0 < N) (hn : (N : ℤ) ≤ M)
    (hA : A ⊆ Ico 0 M) (hl : FreeAt n A) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧
      (∀ a r : ℕ, (∀ i : ℕ, i < n+5 → a + i * r ∈ S) → r = 0) ∧
      (#A : ℤ) * N ≤ 2*M * #S := by
  obtain ⟨C,hC,t,he,h⟩ := translate (A := A) (H := M) (M := N)
    (by omega) (by omega) (Subset.refl _) id (fun _ hx => hA hx)
  let F : ℤ → ℕ := fun x => (x-t).toNat+1
  have eq : ∀ x ∈ C, (F x : ℤ) = x-t+1 := by
    intro x hx
    have a : 0 ≤ x-t := (mem_Ico.mp (he x hx)).1
    simp [F, Int.toNat_of_nonneg a]
  refine ⟨C.image F, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have a : x-t < (N : ℤ) := (mem_Ico.mp (he x hx)).2
    have b : 0 ≤ x-t := (mem_Ico.mp (he x hx)).1
    have e := eq x hx
    rw [mem_Icc]
    omega
  · intro a r hs
    let f : Seq := fun i => (a : ℤ) + i * (r : ℤ) - 1 + t
    have hf : InsideAt n A f := by
      intro i hi
      obtain ⟨x,hx,e⟩ := mem_image.mp (hs i hi)
      have ee := eq x hx
      rw [e] at ee
      push_cast at ee
      have ex : f i = x := by unfold f; omega
      exact ex.symm ▸ hC hx
    have hp : LinAt n f := by
      intro i hi
      simp only [f, d2, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      ring
    have hh := hl f hf hp
    simp [f] at hh
    omega
  · have inj : Set.InjOn F ↑C := by
      intro a ha b hb e
      have ea := eq a ha
      have eb := eq b hb
      omega
    rw [card_image_iff.mpr inj]
    rw [Int.card_Ico_of_le _ _ (by omega), sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by omega) (by positivity))

theorem finish {N : ℕ} {M R T : ℤ} (hN : 0 < N) (hn : (N : ℤ) ≤ M)
    (hT : 0 < T) {A : Finset ℤ} (hA : A ⊆ Ico 0 M) (ha : FreeAt n A)
    (hr : R*M ≤ T*#A) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧
      (∀ a r : ℕ, (∀ i : ℕ, i < n+5 → a + i * r ∈ S) → r = 0) ∧
      R*N ≤ 2*T*#S := by
  obtain ⟨S,hS,hs,h⟩ := window hN hn hA ha
  refine ⟨S,hS,hs,?_⟩
  apply le_of_mul_le_mul_right _ (show 0 < M by omega)
  linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ (N : ℤ) by positivity),
    mul_le_mul_of_nonneg_left h hT.le]

end TruthMines.Results.SixTermProgressions
