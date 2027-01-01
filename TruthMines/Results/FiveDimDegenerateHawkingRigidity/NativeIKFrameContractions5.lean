/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeIKFrameContraction5

@[expose] public noncomputable section

open Finset Function Matrix
open scoped BigOperators
namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor

/-- Actual pointwise type (1,n) tensor components. -/
abbrev IKTensor5 (n : ℕ) := Fin 5 → (Fin n → Fin 5) → ℝ

def frameLay5 {m n : ℕ}
    (p : Fin (m+1) → Fin (m+1)) (q : Fin (m+n) → Fin (m+n))
    (T : IKTensor5 (m+1)) (U : IKTensor5 n) (k : Fin 5) (i : Fin (m+n) → Fin 5) : ℝ :=
  frameContractLayout5 p (q ∘ finSumFinEquiv) T U k i

theorem frameTensor_lay5 {m n : ℕ}
    (F : Matrix (Fin 5) (Fin 5) ℝ) (hF : F.det ≠ 0)
    (p : Fin (m+1) → Fin (m+1)) (q : Fin (m+n) → Fin (m+n))
    (hp : Function.Bijective p) (hq : Function.Bijective q)
    (T : IKTensor5 (m+1)) (U : IKTensor5 n) (k : Fin 5) (i : Fin (m+n) → Fin 5) :
    frameTensor F (frameLay5 p q T U) k i =
      frameLay5 p q (frameTensor F T) (frameTensor F U) k i :=
  frameTensor_contractLayout5 F hF p hp (q ∘ finSumFinEquiv)
    (hq.comp finSumFinEquiv.bijective) T U k i

theorem frameLay_eval5 {m n : ℕ}
    (p : Fin (m+1) → Fin (m+1)) (q : Fin (m+n) → Fin (m+n))
    (T : IKTensor5 (m+1)) (U : IKTensor5 n) (k : Fin 5) (i : Fin (m+n) → Fin 5)
    {a : Fin 5 → Fin (m+1) → Fin 5} {b : Fin n → Fin 5}
    (ha : ∀ l, Fin.cons l (i ∘ q ∘ finSumFinEquiv ∘ Sum.inl) ∘ p = a l)
    (hb : i ∘ q ∘ finSumFinEquiv ∘ Sum.inr = b) :
    frameLay5 p q T U k i = ∑ l : Fin 5, T k (a l) * U l b := by
  unfold frameLay5 frameContractLayout5
  exact Finset.sum_congr rfl fun l _ => by rw [←ha l, ←hb]; rfl

/-- The exact four endomorphism-action contractions in the free-slot layout. -/
def ikFrameEndo3_5 (B : IKTensor5 1) (R : IKTensor5 3) : IKTensor5 3 :=
  fun k i => frameLay5 ![0] ![0,1,2] B R k i - frameLay5 ![0,1,2] ![1,2,0] R B k i - frameLay5 ![1,0,2] ![0,2,1] R B k i - frameLay5 ![1,2,0] ![0,1,2] R B k i

theorem frameTensor_ikFrameEndo3_5 (F : Matrix (Fin 5) (Fin 5) ℝ) (hF : F.det ≠ 0)
    (B : IKTensor5 1) (R : IKTensor5 3) :
    frameTensor F (ikFrameEndo3_5 B R) =
      ikFrameEndo3_5 (frameTensor F B) (frameTensor F R) := by
  funext k i
  unfold ikFrameEndo3_5
  simp only [frameTensor_sub5]
  rw [frameTensor_lay5 (m := 0) (n := 3) F hF ![0] ![0,1,2] (by decide) (by decide)]
  rw [frameTensor_lay5 (m := 2) (n := 1) F hF ![0,1,2] ![1,2,0] (by decide) (by decide)]
  rw [frameTensor_lay5 (m := 2) (n := 1) F hF ![1,0,2] ![0,2,1] (by decide) (by decide)]
  rw [frameTensor_lay5 (m := 2) (n := 1) F hF ![1,2,0] ![0,1,2] (by decide) (by decide)]

theorem ikFrameEndo3_5_apply (B : IKTensor5 1) (R : IKTensor5 3) (k : Fin 5) (i : Fin 3 → Fin 5) :
    ikFrameEndo3_5 B R k i =
      (∑ l : Fin 5, B k ![l] * R l ![i 0,i 1,i 2]) - (∑ l : Fin 5, B l ![i 0] * R k ![l,i 1,i 2]) - (∑ l : Fin 5, B l ![i 1] * R k ![i 0,l,i 2]) - (∑ l : Fin 5, B l ![i 2] * R k ![i 0,i 1,l]) := by
  have h0 : frameLay5 ![0] ![0,1,2] B R k i = (∑ l : Fin 5, B k ![l] * R l ![i 0,i 1,i 2]) := by
    apply frameLay_eval5
    · intro l; funext z; fin_cases z; rfl
    · funext z; fin_cases z <;> rfl
  have h1 : frameLay5 ![0,1,2] ![1,2,0] R B k i = (∑ l : Fin 5, B l ![i 0] * R k ![l,i 1,i 2]) := by
    calc
      _ = ∑ l : Fin 5, R k ![l,i 1,i 2] * B l ![i 0] := by
        apply frameLay_eval5
        · intro l; funext z; fin_cases z <;> rfl
        · funext z; fin_cases z; rfl
      _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h2 : frameLay5 ![1,0,2] ![0,2,1] R B k i = (∑ l : Fin 5, B l ![i 1] * R k ![i 0,l,i 2]) := by
    calc
      _ = ∑ l : Fin 5, R k ![i 0,l,i 2] * B l ![i 1] := by
        apply frameLay_eval5
        · intro l; funext z; fin_cases z <;> rfl
        · funext z; fin_cases z; rfl
      _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h3 : frameLay5 ![1,2,0] ![0,1,2] R B k i = (∑ l : Fin 5, B l ![i 2] * R k ![i 0,i 1,l]) := by
    calc
      _ = ∑ l : Fin 5, R k ![i 0,i 1,l] * B l ![i 2] := by
        apply frameLay_eval5
        · intro l; funext z; fin_cases z <;> rfl
        · funext z; fin_cases z; rfl
      _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _
  unfold ikFrameEndo3_5
  rw [h0, h1, h2, h3]

/-- The exact eight Penrose curvature contractions in the free-slot layout. -/
def ikFramePenrose5 (R₁ : IKTensor5 3) (R₂ : IKTensor5 3) : IKTensor5 5 :=
  fun k i => (frameLay5 ![0,1,2] ![0,3,2,4,1] R₁ R₂ k i - frameLay5 ![0,1,2] ![4,1,2,0,3] R₂ R₁ k i - frameLay5 ![1,0,2] ![2,1,4,0,3] R₂ R₁ k i - frameLay5 ![1,2,0] ![2,4,1,0,3] R₂ R₁ k i) + (frameLay5 ![0,1,2] ![0,4,2,1,3] R₁ R₂ k i - frameLay5 ![0,1,2] ![1,3,2,0,4] R₂ R₁ k i - frameLay5 ![1,0,2] ![2,3,1,0,4] R₂ R₁ k i - frameLay5 ![1,2,0] ![2,1,3,0,4] R₂ R₁ k i)

theorem frameTensor_ikFramePenrose5 (F : Matrix (Fin 5) (Fin 5) ℝ) (hF : F.det ≠ 0)
    (R₁ : IKTensor5 3) (R₂ : IKTensor5 3) :
    frameTensor F (ikFramePenrose5 R₁ R₂) =
      ikFramePenrose5 (frameTensor F R₁) (frameTensor F R₂) := by
  funext k i
  unfold ikFramePenrose5
  simp only [frameTensor_sub5, frameTensor_add5]
  rw [frameTensor_lay5 (m := 2) (n := 3) F hF ![0,1,2] ![0,3,2,4,1] (by decide) (by decide)]
  rw [frameTensor_lay5 (m := 2) (n := 3) F hF ![0,1,2] ![4,1,2,0,3] (by decide) (by decide)]
  rw [frameTensor_lay5 (m := 2) (n := 3) F hF ![1,0,2] ![2,1,4,0,3] (by decide) (by decide)]
  rw [frameTensor_lay5 (m := 2) (n := 3) F hF ![1,2,0] ![2,4,1,0,3] (by decide) (by decide)]
  rw [frameTensor_lay5 (m := 2) (n := 3) F hF ![0,1,2] ![0,4,2,1,3] (by decide) (by decide)]
  rw [frameTensor_lay5 (m := 2) (n := 3) F hF ![0,1,2] ![1,3,2,0,4] (by decide) (by decide)]
  rw [frameTensor_lay5 (m := 2) (n := 3) F hF ![1,0,2] ![2,3,1,0,4] (by decide) (by decide)]
  rw [frameTensor_lay5 (m := 2) (n := 3) F hF ![1,2,0] ![2,1,3,0,4] (by decide) (by decide)]

theorem ikFramePenrose5_apply (R₁ : IKTensor5 3) (R₂ : IKTensor5 3) (k : Fin 5) (i : Fin 5 → Fin 5) :
    ikFramePenrose5 R₁ R₂ k i =
      ((∑ l : Fin 5, R₁ k ![l,i 0,i 3] * R₂ l ![i 2,i 4,i 1]) - (∑ l : Fin 5, R₁ l ![i 2,i 0,i 3] * R₂ k ![l,i 4,i 1]) - (∑ l : Fin 5, R₁ l ![i 4,i 0,i 3] * R₂ k ![i 2,l,i 1]) - (∑ l : Fin 5, R₁ l ![i 1,i 0,i 3] * R₂ k ![i 2,i 4,l])) + ((∑ l : Fin 5, R₁ k ![l,i 0,i 4] * R₂ l ![i 2,i 1,i 3]) - (∑ l : Fin 5, R₁ l ![i 2,i 0,i 4] * R₂ k ![l,i 1,i 3]) - (∑ l : Fin 5, R₁ l ![i 1,i 0,i 4] * R₂ k ![i 2,l,i 3]) - (∑ l : Fin 5, R₁ l ![i 3,i 0,i 4] * R₂ k ![i 2,i 1,l])) := by
  have h0 : frameLay5 ![0,1,2] ![0,3,2,4,1] R₁ R₂ k i = (∑ l : Fin 5, R₁ k ![l,i 0,i 3] * R₂ l ![i 2,i 4,i 1]) := by
    apply frameLay_eval5
    · intro l; funext z; fin_cases z <;> rfl
    · funext z; fin_cases z <;> rfl
  have h1 : frameLay5 ![0,1,2] ![4,1,2,0,3] R₂ R₁ k i = (∑ l : Fin 5, R₁ l ![i 2,i 0,i 3] * R₂ k ![l,i 4,i 1]) := by
    calc
      _ = ∑ l : Fin 5, R₂ k ![l,i 4,i 1] * R₁ l ![i 2,i 0,i 3] := by
        apply frameLay_eval5
        · intro l; funext z; fin_cases z <;> rfl
        · funext z; fin_cases z <;> rfl
      _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h2 : frameLay5 ![1,0,2] ![2,1,4,0,3] R₂ R₁ k i = (∑ l : Fin 5, R₁ l ![i 4,i 0,i 3] * R₂ k ![i 2,l,i 1]) := by
    calc
      _ = ∑ l : Fin 5, R₂ k ![i 2,l,i 1] * R₁ l ![i 4,i 0,i 3] := by
        apply frameLay_eval5
        · intro l; funext z; fin_cases z <;> rfl
        · funext z; fin_cases z <;> rfl
      _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h3 : frameLay5 ![1,2,0] ![2,4,1,0,3] R₂ R₁ k i = (∑ l : Fin 5, R₁ l ![i 1,i 0,i 3] * R₂ k ![i 2,i 4,l]) := by
    calc
      _ = ∑ l : Fin 5, R₂ k ![i 2,i 4,l] * R₁ l ![i 1,i 0,i 3] := by
        apply frameLay_eval5
        · intro l; funext z; fin_cases z <;> rfl
        · funext z; fin_cases z <;> rfl
      _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h4 : frameLay5 ![0,1,2] ![0,4,2,1,3] R₁ R₂ k i = (∑ l : Fin 5, R₁ k ![l,i 0,i 4] * R₂ l ![i 2,i 1,i 3]) := by
    apply frameLay_eval5
    · intro l; funext z; fin_cases z <;> rfl
    · funext z; fin_cases z <;> rfl
  have h5 : frameLay5 ![0,1,2] ![1,3,2,0,4] R₂ R₁ k i = (∑ l : Fin 5, R₁ l ![i 2,i 0,i 4] * R₂ k ![l,i 1,i 3]) := by
    calc
      _ = ∑ l : Fin 5, R₂ k ![l,i 1,i 3] * R₁ l ![i 2,i 0,i 4] := by
        apply frameLay_eval5
        · intro l; funext z; fin_cases z <;> rfl
        · funext z; fin_cases z <;> rfl
      _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h6 : frameLay5 ![1,0,2] ![2,3,1,0,4] R₂ R₁ k i = (∑ l : Fin 5, R₁ l ![i 1,i 0,i 4] * R₂ k ![i 2,l,i 3]) := by
    calc
      _ = ∑ l : Fin 5, R₂ k ![i 2,l,i 3] * R₁ l ![i 1,i 0,i 4] := by
        apply frameLay_eval5
        · intro l; funext z; fin_cases z <;> rfl
        · funext z; fin_cases z <;> rfl
      _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h7 : frameLay5 ![1,2,0] ![2,1,3,0,4] R₂ R₁ k i = (∑ l : Fin 5, R₁ l ![i 3,i 0,i 4] * R₂ k ![i 2,i 1,l]) := by
    calc
      _ = ∑ l : Fin 5, R₂ k ![i 2,i 1,l] * R₁ l ![i 3,i 0,i 4] := by
        apply frameLay_eval5
        · intro l; funext z; fin_cases z <;> rfl
        · funext z; fin_cases z <;> rfl
      _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _
  unfold ikFramePenrose5
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-- The exact mixed tensor contractions with the indicated true derivative slots. -/
def ikFrameDBDR5 (B : IKTensor5 2) (R : IKTensor5 4) : IKTensor5 5 :=
  fun k i => frameLay5 ![1,0] ![0,1,2,3,4] B R k i - frameLay5 ![1,0,2,3] ![1,3,4,0,2] R B k i - frameLay5 ![1,2,0,3] ![1,2,4,0,3] R B k i - frameLay5 ![1,2,3,0] ![1,2,3,0,4] R B k i

theorem frameTensor_ikFrameDBDR5 (F : Matrix (Fin 5) (Fin 5) ℝ) (hF : F.det ≠ 0)
    (B : IKTensor5 2) (R : IKTensor5 4) :
    frameTensor F (ikFrameDBDR5 B R) =
      ikFrameDBDR5 (frameTensor F B) (frameTensor F R) := by
  funext k i
  unfold ikFrameDBDR5
  simp only [frameTensor_sub5]
  rw [frameTensor_lay5 (m := 1) (n := 4) F hF ![1,0] ![0,1,2,3,4] (by decide) (by decide)]
  rw [frameTensor_lay5 (m := 3) (n := 2) F hF ![1,0,2,3] ![1,3,4,0,2] (by decide) (by decide)]
  rw [frameTensor_lay5 (m := 3) (n := 2) F hF ![1,2,0,3] ![1,2,4,0,3] (by decide) (by decide)]
  rw [frameTensor_lay5 (m := 3) (n := 2) F hF ![1,2,3,0] ![1,2,3,0,4] (by decide) (by decide)]

theorem ikFrameDBDR5_apply (B : IKTensor5 2) (R : IKTensor5 4) (k : Fin 5) (i : Fin 5 → Fin 5) :
    ikFrameDBDR5 B R k i =
      (∑ l : Fin 5, B k ![i 0,l] * R l ![i 1,i 2,i 3,i 4]) - (∑ l : Fin 5, B l ![i 0,i 2] * R k ![i 1,l,i 3,i 4]) - (∑ l : Fin 5, B l ![i 0,i 3] * R k ![i 1,i 2,l,i 4]) - (∑ l : Fin 5, B l ![i 0,i 4] * R k ![i 1,i 2,i 3,l]) := by
  have h0 : frameLay5 ![1,0] ![0,1,2,3,4] B R k i = (∑ l : Fin 5, B k ![i 0,l] * R l ![i 1,i 2,i 3,i 4]) := by
    apply frameLay_eval5
    · intro l; funext z; fin_cases z <;> rfl
    · funext z; fin_cases z <;> rfl
  have h1 : frameLay5 ![1,0,2,3] ![1,3,4,0,2] R B k i = (∑ l : Fin 5, B l ![i 0,i 2] * R k ![i 1,l,i 3,i 4]) := by
    calc
      _ = ∑ l : Fin 5, R k ![i 1,l,i 3,i 4] * B l ![i 0,i 2] := by
        apply frameLay_eval5
        · intro l; funext z; fin_cases z <;> rfl
        · funext z; fin_cases z <;> rfl
      _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h2 : frameLay5 ![1,2,0,3] ![1,2,4,0,3] R B k i = (∑ l : Fin 5, B l ![i 0,i 3] * R k ![i 1,i 2,l,i 4]) := by
    calc
      _ = ∑ l : Fin 5, R k ![i 1,i 2,l,i 4] * B l ![i 0,i 3] := by
        apply frameLay_eval5
        · intro l; funext z; fin_cases z <;> rfl
        · funext z; fin_cases z <;> rfl
      _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h3 : frameLay5 ![1,2,3,0] ![1,2,3,0,4] R B k i = (∑ l : Fin 5, B l ![i 0,i 4] * R k ![i 1,i 2,i 3,l]) := by
    calc
      _ = ∑ l : Fin 5, R k ![i 1,i 2,i 3,l] * B l ![i 0,i 4] := by
        apply frameLay_eval5
        · intro l; funext z; fin_cases z <;> rfl
        · funext z; fin_cases z <;> rfl
      _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _
  unfold ikFrameDBDR5
  rw [h0, h1, h2, h3]

/-- The exact mixed tensor contractions with the indicated true derivative slots. -/
def ikFrameBDDR5 (B : IKTensor5 1) (R : IKTensor5 5) : IKTensor5 5 :=
  fun k i => frameLay5 ![0] ![0,1,2,3,4] B R k i - frameLay5 ![1,2,0,3,4] ![0,1,3,4,2] R B k i - frameLay5 ![1,2,3,0,4] ![0,1,2,4,3] R B k i - frameLay5 ![1,2,3,4,0] ![0,1,2,3,4] R B k i

theorem frameTensor_ikFrameBDDR5 (F : Matrix (Fin 5) (Fin 5) ℝ) (hF : F.det ≠ 0)
    (B : IKTensor5 1) (R : IKTensor5 5) :
    frameTensor F (ikFrameBDDR5 B R) =
      ikFrameBDDR5 (frameTensor F B) (frameTensor F R) := by
  funext k i
  unfold ikFrameBDDR5
  simp only [frameTensor_sub5]
  rw [frameTensor_lay5 (m := 0) (n := 5) F hF ![0] ![0,1,2,3,4] (by decide) (by decide)]
  rw [frameTensor_lay5 (m := 4) (n := 1) F hF ![1,2,0,3,4] ![0,1,3,4,2] (by decide) (by decide)]
  rw [frameTensor_lay5 (m := 4) (n := 1) F hF ![1,2,3,0,4] ![0,1,2,4,3] (by decide) (by decide)]
  rw [frameTensor_lay5 (m := 4) (n := 1) F hF ![1,2,3,4,0] ![0,1,2,3,4] (by decide) (by decide)]

theorem ikFrameBDDR5_apply (B : IKTensor5 1) (R : IKTensor5 5) (k : Fin 5) (i : Fin 5 → Fin 5) :
    ikFrameBDDR5 B R k i =
      (∑ l : Fin 5, B k ![l] * R l ![i 0,i 1,i 2,i 3,i 4]) - (∑ l : Fin 5, B l ![i 2] * R k ![i 0,i 1,l,i 3,i 4]) - (∑ l : Fin 5, B l ![i 3] * R k ![i 0,i 1,i 2,l,i 4]) - (∑ l : Fin 5, B l ![i 4] * R k ![i 0,i 1,i 2,i 3,l]) := by
  have h0 : frameLay5 ![0] ![0,1,2,3,4] B R k i = (∑ l : Fin 5, B k ![l] * R l ![i 0,i 1,i 2,i 3,i 4]) := by
    apply frameLay_eval5
    · intro l; funext z; fin_cases z; rfl
    · funext z; fin_cases z <;> rfl
  have h1 : frameLay5 ![1,2,0,3,4] ![0,1,3,4,2] R B k i = (∑ l : Fin 5, B l ![i 2] * R k ![i 0,i 1,l,i 3,i 4]) := by
    calc
      _ = ∑ l : Fin 5, R k ![i 0,i 1,l,i 3,i 4] * B l ![i 2] := by
        apply frameLay_eval5
        · intro l; funext z; fin_cases z <;> rfl
        · funext z; fin_cases z; rfl
      _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h2 : frameLay5 ![1,2,3,0,4] ![0,1,2,4,3] R B k i = (∑ l : Fin 5, B l ![i 3] * R k ![i 0,i 1,i 2,l,i 4]) := by
    calc
      _ = ∑ l : Fin 5, R k ![i 0,i 1,i 2,l,i 4] * B l ![i 3] := by
        apply frameLay_eval5
        · intro l; funext z; fin_cases z <;> rfl
        · funext z; fin_cases z; rfl
      _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h3 : frameLay5 ![1,2,3,4,0] ![0,1,2,3,4] R B k i = (∑ l : Fin 5, B l ![i 4] * R k ![i 0,i 1,i 2,i 3,l]) := by
    calc
      _ = ∑ l : Fin 5, R k ![i 0,i 1,i 2,i 3,l] * B l ![i 4] := by
        apply frameLay_eval5
        · intro l; funext z; fin_cases z <;> rfl
        · funext z; fin_cases z; rfl
      _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _
  unfold ikFrameBDDR5
  rw [h0, h1, h2, h3]

/-- The exact mixed tensor contractions with the indicated true derivative slots. -/
def ikFrameGammaDR5 (B : IKTensor5 2) (R : IKTensor5 4) : IKTensor5 5 :=
  fun k i => frameLay5 ![1,0] ![0,1,2,3,4] B R k i - frameLay5 ![0,1,2,3] ![2,3,4,0,1] R B k i - frameLay5 ![1,0,2,3] ![1,3,4,0,2] R B k i - frameLay5 ![1,2,0,3] ![1,2,4,0,3] R B k i - frameLay5 ![1,2,3,0] ![1,2,3,0,4] R B k i

theorem frameTensor_ikFrameGammaDR5 (F : Matrix (Fin 5) (Fin 5) ℝ) (hF : F.det ≠ 0)
    (B : IKTensor5 2) (R : IKTensor5 4) :
    frameTensor F (ikFrameGammaDR5 B R) =
      ikFrameGammaDR5 (frameTensor F B) (frameTensor F R) := by
  funext k i
  unfold ikFrameGammaDR5
  simp only [frameTensor_sub5]
  rw [frameTensor_lay5 (m := 1) (n := 4) F hF ![1,0] ![0,1,2,3,4] (by decide) (by decide)]
  rw [frameTensor_lay5 (m := 3) (n := 2) F hF ![0,1,2,3] ![2,3,4,0,1] (by decide) (by decide)]
  rw [frameTensor_lay5 (m := 3) (n := 2) F hF ![1,0,2,3] ![1,3,4,0,2] (by decide) (by decide)]
  rw [frameTensor_lay5 (m := 3) (n := 2) F hF ![1,2,0,3] ![1,2,4,0,3] (by decide) (by decide)]
  rw [frameTensor_lay5 (m := 3) (n := 2) F hF ![1,2,3,0] ![1,2,3,0,4] (by decide) (by decide)]

theorem ikFrameGammaDR5_apply (B : IKTensor5 2) (R : IKTensor5 4) (k : Fin 5) (i : Fin 5 → Fin 5) :
    ikFrameGammaDR5 B R k i =
      (∑ l : Fin 5, B k ![i 0,l] * R l ![i 1,i 2,i 3,i 4]) - (∑ l : Fin 5, B l ![i 0,i 1] * R k ![l,i 2,i 3,i 4]) - (∑ l : Fin 5, B l ![i 0,i 2] * R k ![i 1,l,i 3,i 4]) - (∑ l : Fin 5, B l ![i 0,i 3] * R k ![i 1,i 2,l,i 4]) - (∑ l : Fin 5, B l ![i 0,i 4] * R k ![i 1,i 2,i 3,l]) := by
  have h0 : frameLay5 ![1,0] ![0,1,2,3,4] B R k i = (∑ l : Fin 5, B k ![i 0,l] * R l ![i 1,i 2,i 3,i 4]) := by
    apply frameLay_eval5
    · intro l; funext z; fin_cases z <;> rfl
    · funext z; fin_cases z <;> rfl
  have h1 : frameLay5 ![0,1,2,3] ![2,3,4,0,1] R B k i = (∑ l : Fin 5, B l ![i 0,i 1] * R k ![l,i 2,i 3,i 4]) := by
    calc
      _ = ∑ l : Fin 5, R k ![l,i 2,i 3,i 4] * B l ![i 0,i 1] := by
        apply frameLay_eval5
        · intro l; funext z; fin_cases z <;> rfl
        · funext z; fin_cases z <;> rfl
      _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h2 : frameLay5 ![1,0,2,3] ![1,3,4,0,2] R B k i = (∑ l : Fin 5, B l ![i 0,i 2] * R k ![i 1,l,i 3,i 4]) := by
    calc
      _ = ∑ l : Fin 5, R k ![i 1,l,i 3,i 4] * B l ![i 0,i 2] := by
        apply frameLay_eval5
        · intro l; funext z; fin_cases z <;> rfl
        · funext z; fin_cases z <;> rfl
      _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h3 : frameLay5 ![1,2,0,3] ![1,2,4,0,3] R B k i = (∑ l : Fin 5, B l ![i 0,i 3] * R k ![i 1,i 2,l,i 4]) := by
    calc
      _ = ∑ l : Fin 5, R k ![i 1,i 2,l,i 4] * B l ![i 0,i 3] := by
        apply frameLay_eval5
        · intro l; funext z; fin_cases z <;> rfl
        · funext z; fin_cases z <;> rfl
      _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h4 : frameLay5 ![1,2,3,0] ![1,2,3,0,4] R B k i = (∑ l : Fin 5, B l ![i 0,i 4] * R k ![i 1,i 2,i 3,l]) := by
    calc
      _ = ∑ l : Fin 5, R k ![i 1,i 2,i 3,l] * B l ![i 0,i 4] := by
        apply frameLay_eval5
        · intro l; funext z; fin_cases z <;> rfl
        · funext z; fin_cases z <;> rfl
      _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _
  unfold ikFrameGammaDR5
  rw [h0, h1, h2, h3, h4]

/-- The exact mixed tensor contractions with the indicated true derivative slots. -/
def ikFrameDPR5 (P : IKTensor5 3) (R : IKTensor5 3) : IKTensor5 5 :=
  fun k i => frameLay5 ![1,0,2] ![0,1,2,3,4] P R k i - frameLay5 ![0,1,2] ![3,4,0,2,1] R P k i - frameLay5 ![1,0,2] ![2,4,0,3,1] R P k i - frameLay5 ![1,2,0] ![2,3,0,4,1] R P k i

theorem frameTensor_ikFrameDPR5 (F : Matrix (Fin 5) (Fin 5) ℝ) (hF : F.det ≠ 0)
    (P : IKTensor5 3) (R : IKTensor5 3) :
    frameTensor F (ikFrameDPR5 P R) =
      ikFrameDPR5 (frameTensor F P) (frameTensor F R) := by
  funext k i
  unfold ikFrameDPR5
  simp only [frameTensor_sub5]
  rw [frameTensor_lay5 (m := 2) (n := 3) F hF ![1,0,2] ![0,1,2,3,4] (by decide) (by decide)]
  rw [frameTensor_lay5 (m := 2) (n := 3) F hF ![0,1,2] ![3,4,0,2,1] (by decide) (by decide)]
  rw [frameTensor_lay5 (m := 2) (n := 3) F hF ![1,0,2] ![2,4,0,3,1] (by decide) (by decide)]
  rw [frameTensor_lay5 (m := 2) (n := 3) F hF ![1,2,0] ![2,3,0,4,1] (by decide) (by decide)]

theorem ikFrameDPR5_apply (P : IKTensor5 3) (R : IKTensor5 3) (k : Fin 5) (i : Fin 5 → Fin 5) :
    ikFrameDPR5 P R k i =
      (∑ l : Fin 5, P k ![i 0,l,i 1] * R l ![i 2,i 3,i 4]) - (∑ l : Fin 5, P l ![i 0,i 2,i 1] * R k ![l,i 3,i 4]) - (∑ l : Fin 5, P l ![i 0,i 3,i 1] * R k ![i 2,l,i 4]) - (∑ l : Fin 5, P l ![i 0,i 4,i 1] * R k ![i 2,i 3,l]) := by
  have h0 : frameLay5 ![1,0,2] ![0,1,2,3,4] P R k i = (∑ l : Fin 5, P k ![i 0,l,i 1] * R l ![i 2,i 3,i 4]) := by
    apply frameLay_eval5
    · intro l; funext z; fin_cases z <;> rfl
    · funext z; fin_cases z <;> rfl
  have h1 : frameLay5 ![0,1,2] ![3,4,0,2,1] R P k i = (∑ l : Fin 5, P l ![i 0,i 2,i 1] * R k ![l,i 3,i 4]) := by
    calc
      _ = ∑ l : Fin 5, R k ![l,i 3,i 4] * P l ![i 0,i 2,i 1] := by
        apply frameLay_eval5
        · intro l; funext z; fin_cases z <;> rfl
        · funext z; fin_cases z <;> rfl
      _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h2 : frameLay5 ![1,0,2] ![2,4,0,3,1] R P k i = (∑ l : Fin 5, P l ![i 0,i 3,i 1] * R k ![i 2,l,i 4]) := by
    calc
      _ = ∑ l : Fin 5, R k ![i 2,l,i 4] * P l ![i 0,i 3,i 1] := by
        apply frameLay_eval5
        · intro l; funext z; fin_cases z <;> rfl
        · funext z; fin_cases z <;> rfl
      _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h3 : frameLay5 ![1,2,0] ![2,3,0,4,1] R P k i = (∑ l : Fin 5, P l ![i 0,i 4,i 1] * R k ![i 2,i 3,l]) := by
    calc
      _ = ∑ l : Fin 5, R k ![i 2,i 3,l] * P l ![i 0,i 4,i 1] := by
        apply frameLay_eval5
        · intro l; funext z; fin_cases z <;> rfl
        · funext z; fin_cases z <;> rfl
      _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _
  unfold ikFrameDPR5
  rw [h0, h1, h2, h3]

/-- The exact mixed tensor contractions with the indicated true derivative slots. -/
def ikFramePDR5 (P : IKTensor5 2) (R : IKTensor5 4) : IKTensor5 5 :=
  fun k i => frameLay5 ![0,1] ![1,0,2,3,4] P R k i - frameLay5 ![1,0,2,3] ![0,3,4,2,1] R P k i - frameLay5 ![1,2,0,3] ![0,2,4,3,1] R P k i - frameLay5 ![1,2,3,0] ![0,2,3,4,1] R P k i

theorem frameTensor_ikFramePDR5 (F : Matrix (Fin 5) (Fin 5) ℝ) (hF : F.det ≠ 0)
    (P : IKTensor5 2) (R : IKTensor5 4) :
    frameTensor F (ikFramePDR5 P R) =
      ikFramePDR5 (frameTensor F P) (frameTensor F R) := by
  funext k i
  unfold ikFramePDR5
  simp only [frameTensor_sub5]
  rw [frameTensor_lay5 (m := 1) (n := 4) F hF ![0,1] ![1,0,2,3,4] (by decide) (by decide)]
  rw [frameTensor_lay5 (m := 3) (n := 2) F hF ![1,0,2,3] ![0,3,4,2,1] (by decide) (by decide)]
  rw [frameTensor_lay5 (m := 3) (n := 2) F hF ![1,2,0,3] ![0,2,4,3,1] (by decide) (by decide)]
  rw [frameTensor_lay5 (m := 3) (n := 2) F hF ![1,2,3,0] ![0,2,3,4,1] (by decide) (by decide)]

theorem ikFramePDR5_apply (P : IKTensor5 2) (R : IKTensor5 4) (k : Fin 5) (i : Fin 5 → Fin 5) :
    ikFramePDR5 P R k i =
      (∑ l : Fin 5, P k ![l,i 1] * R l ![i 0,i 2,i 3,i 4]) - (∑ l : Fin 5, P l ![i 2,i 1] * R k ![i 0,l,i 3,i 4]) - (∑ l : Fin 5, P l ![i 3,i 1] * R k ![i 0,i 2,l,i 4]) - (∑ l : Fin 5, P l ![i 4,i 1] * R k ![i 0,i 2,i 3,l]) := by
  have h0 : frameLay5 ![0,1] ![1,0,2,3,4] P R k i = (∑ l : Fin 5, P k ![l,i 1] * R l ![i 0,i 2,i 3,i 4]) := by
    apply frameLay_eval5
    · intro l; funext z; fin_cases z <;> rfl
    · funext z; fin_cases z <;> rfl
  have h1 : frameLay5 ![1,0,2,3] ![0,3,4,2,1] R P k i = (∑ l : Fin 5, P l ![i 2,i 1] * R k ![i 0,l,i 3,i 4]) := by
    calc
      _ = ∑ l : Fin 5, R k ![i 0,l,i 3,i 4] * P l ![i 2,i 1] := by
        apply frameLay_eval5
        · intro l; funext z; fin_cases z <;> rfl
        · funext z; fin_cases z <;> rfl
      _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h2 : frameLay5 ![1,2,0,3] ![0,2,4,3,1] R P k i = (∑ l : Fin 5, P l ![i 3,i 1] * R k ![i 0,i 2,l,i 4]) := by
    calc
      _ = ∑ l : Fin 5, R k ![i 0,i 2,l,i 4] * P l ![i 3,i 1] := by
        apply frameLay_eval5
        · intro l; funext z; fin_cases z <;> rfl
        · funext z; fin_cases z <;> rfl
      _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h3 : frameLay5 ![1,2,3,0] ![0,2,3,4,1] R P k i = (∑ l : Fin 5, P l ![i 4,i 1] * R k ![i 0,i 2,i 3,l]) := by
    calc
      _ = ∑ l : Fin 5, R k ![i 0,i 2,i 3,l] * P l ![i 4,i 1] := by
        apply frameLay_eval5
        · intro l; funext z; fin_cases z <;> rfl
        · funext z; fin_cases z <;> rfl
      _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _
  unfold ikFramePDR5
  rw [h0, h1, h2, h3]

private lemma abs_sub_two5 (a b : ℝ) : |a-b| ≤ |a|+|b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

theorem frameLay_abs_le5 {m n : ℕ}
    (p : Fin (m+1) → Fin (m+1)) (q : Fin (m+n) → Fin (m+n))
    (T : IKTensor5 (m+1)) (U : IKTensor5 n) (k : Fin 5) (i : Fin (m+n) → Fin 5)
    {a b : ℝ} (ha : 0 ≤ a)
    (hT : ∀ k i, |T k i| ≤ a) (hU : ∀ k i, |U k i| ≤ b) :
    |frameLay5 p q T U k i| ≤ 5*a*b := by
  unfold frameLay5 frameContractLayout5
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 5, a*b := Finset.sum_le_sum fun l _ => by
      rw [abs_mul]
      exact mul_le_mul (hT _ _) (hU _ _) (abs_nonneg _) ha
    _ = _ := by simp [mul_assoc]

private lemma abs_four5 {a b c d M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M)
    (hc : |c| ≤ M) (hd : |d| ≤ M) : |a-b-c-d| ≤ 4*M := by
  have h := (abs_sub_two5 (a-b-c) d).trans
    (add_le_add ((abs_sub_two5 (a-b) c).trans
      (add_le_add (abs_sub_two5 a b) le_rfl)) le_rfl)
  linarith only [ha,hb,hc,hd,h]

private lemma abs_five5 {a b c d e M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M)
    (hc : |c| ≤ M) (hd : |d| ≤ M) (he : |e| ≤ M) : |a-b-c-d-e| ≤ 5*M := by
  have h := (abs_sub_two5 (a-b-c-d) e).trans (add_le_add (abs_four5 ha hb hc hd) he)
  linarith only [h]

private lemma abs_eight5 {a b c d e f g h M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M)
    (hc : |c| ≤ M) (hd : |d| ≤ M) (he : |e| ≤ M) (hf : |f| ≤ M)
    (hg : |g| ≤ M) (hh : |h| ≤ M) :
    |(a-b-c-d)+(e-f-g-h)| ≤ 8*M := by
  have ht := (abs_add_le (a-b-c-d) (e-f-g-h)).trans
    (add_le_add (abs_four5 ha hb hc hd) (abs_four5 he hf hg hh))
  linarith only [ht]

/-- Component bound by the actual number of single-index contractions. -/
theorem ikFrameEndo3_5_abs_le (B : IKTensor5 1) (R : IKTensor5 3) (k : Fin 5) (i : Fin 3 → Fin 5)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ k i, |B k i| ≤ a) (hB : ∀ k i, |R k i| ≤ b) :
    |ikFrameEndo3_5 B R k i| ≤ 20*a*b := by
  let t0 := frameLay5 (m := 0) (n := 3) ![0] ![0,1,2] B R k i
  have h0 : |t0| ≤ 5*a*b := frameLay_abs_le5 (m := 0) (n := 3) ![0] ![0,1,2] B R k i ha hA hB
  let t1 := frameLay5 (m := 2) (n := 1) ![0,1,2] ![1,2,0] R B k i
  have h1 : |t1| ≤ 5*a*b := (frameLay_abs_le5 (m := 2) (n := 1) ![0,1,2] ![1,2,0] R B k i hb hB hA).trans_eq (by ring)
  let t2 := frameLay5 (m := 2) (n := 1) ![1,0,2] ![0,2,1] R B k i
  have h2 : |t2| ≤ 5*a*b := (frameLay_abs_le5 (m := 2) (n := 1) ![1,0,2] ![0,2,1] R B k i hb hB hA).trans_eq (by ring)
  let t3 := frameLay5 (m := 2) (n := 1) ![1,2,0] ![0,1,2] R B k i
  have h3 : |t3| ≤ 5*a*b := (frameLay_abs_le5 (m := 2) (n := 1) ![1,2,0] ![0,1,2] R B k i hb hB hA).trans_eq (by ring)
  change |t0 - t1 - t2 - t3| ≤ _
  exact (abs_four5 h0 h1 h2 h3).trans_eq (by ring)

/-- Component bound by the actual number of single-index contractions. -/
theorem ikFramePenrose5_abs_le (R₁ : IKTensor5 3) (R₂ : IKTensor5 3) (k : Fin 5) (i : Fin 5 → Fin 5)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ k i, |R₁ k i| ≤ a) (hB : ∀ k i, |R₂ k i| ≤ b) :
    |ikFramePenrose5 R₁ R₂ k i| ≤ 40*a*b := by
  let t0 := frameLay5 (m := 2) (n := 3) ![0,1,2] ![0,3,2,4,1] R₁ R₂ k i
  have h0 : |t0| ≤ 5*a*b := frameLay_abs_le5 (m := 2) (n := 3) ![0,1,2] ![0,3,2,4,1] R₁ R₂ k i ha hA hB
  let t1 := frameLay5 (m := 2) (n := 3) ![0,1,2] ![4,1,2,0,3] R₂ R₁ k i
  have h1 : |t1| ≤ 5*a*b := (frameLay_abs_le5 (m := 2) (n := 3) ![0,1,2] ![4,1,2,0,3] R₂ R₁ k i hb hB hA).trans_eq (by ring)
  let t2 := frameLay5 (m := 2) (n := 3) ![1,0,2] ![2,1,4,0,3] R₂ R₁ k i
  have h2 : |t2| ≤ 5*a*b := (frameLay_abs_le5 (m := 2) (n := 3) ![1,0,2] ![2,1,4,0,3] R₂ R₁ k i hb hB hA).trans_eq (by ring)
  let t3 := frameLay5 (m := 2) (n := 3) ![1,2,0] ![2,4,1,0,3] R₂ R₁ k i
  have h3 : |t3| ≤ 5*a*b := (frameLay_abs_le5 (m := 2) (n := 3) ![1,2,0] ![2,4,1,0,3] R₂ R₁ k i hb hB hA).trans_eq (by ring)
  let t4 := frameLay5 (m := 2) (n := 3) ![0,1,2] ![0,4,2,1,3] R₁ R₂ k i
  have h4 : |t4| ≤ 5*a*b := frameLay_abs_le5 (m := 2) (n := 3) ![0,1,2] ![0,4,2,1,3] R₁ R₂ k i ha hA hB
  let t5 := frameLay5 (m := 2) (n := 3) ![0,1,2] ![1,3,2,0,4] R₂ R₁ k i
  have h5 : |t5| ≤ 5*a*b := (frameLay_abs_le5 (m := 2) (n := 3) ![0,1,2] ![1,3,2,0,4] R₂ R₁ k i hb hB hA).trans_eq (by ring)
  let t6 := frameLay5 (m := 2) (n := 3) ![1,0,2] ![2,3,1,0,4] R₂ R₁ k i
  have h6 : |t6| ≤ 5*a*b := (frameLay_abs_le5 (m := 2) (n := 3) ![1,0,2] ![2,3,1,0,4] R₂ R₁ k i hb hB hA).trans_eq (by ring)
  let t7 := frameLay5 (m := 2) (n := 3) ![1,2,0] ![2,1,3,0,4] R₂ R₁ k i
  have h7 : |t7| ≤ 5*a*b := (frameLay_abs_le5 (m := 2) (n := 3) ![1,2,0] ![2,1,3,0,4] R₂ R₁ k i hb hB hA).trans_eq (by ring)
  change |(t0 - t1 - t2 - t3) + (t4 - t5 - t6 - t7)| ≤ _
  exact (abs_eight5 h0 h1 h2 h3 h4 h5 h6 h7).trans_eq (by ring)

/-- Component bound by the actual number of single-index contractions. -/
theorem ikFrameDBDR5_abs_le (B : IKTensor5 2) (R : IKTensor5 4) (k : Fin 5) (i : Fin 5 → Fin 5)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ k i, |B k i| ≤ a) (hB : ∀ k i, |R k i| ≤ b) :
    |ikFrameDBDR5 B R k i| ≤ 20*a*b := by
  let t0 := frameLay5 (m := 1) (n := 4) ![1,0] ![0,1,2,3,4] B R k i
  have h0 : |t0| ≤ 5*a*b := frameLay_abs_le5 (m := 1) (n := 4) ![1,0] ![0,1,2,3,4] B R k i ha hA hB
  let t1 := frameLay5 (m := 3) (n := 2) ![1,0,2,3] ![1,3,4,0,2] R B k i
  have h1 : |t1| ≤ 5*a*b := (frameLay_abs_le5 (m := 3) (n := 2) ![1,0,2,3] ![1,3,4,0,2] R B k i hb hB hA).trans_eq (by ring)
  let t2 := frameLay5 (m := 3) (n := 2) ![1,2,0,3] ![1,2,4,0,3] R B k i
  have h2 : |t2| ≤ 5*a*b := (frameLay_abs_le5 (m := 3) (n := 2) ![1,2,0,3] ![1,2,4,0,3] R B k i hb hB hA).trans_eq (by ring)
  let t3 := frameLay5 (m := 3) (n := 2) ![1,2,3,0] ![1,2,3,0,4] R B k i
  have h3 : |t3| ≤ 5*a*b := (frameLay_abs_le5 (m := 3) (n := 2) ![1,2,3,0] ![1,2,3,0,4] R B k i hb hB hA).trans_eq (by ring)
  change |t0 - t1 - t2 - t3| ≤ _
  exact (abs_four5 h0 h1 h2 h3).trans_eq (by ring)

/-- Component bound by the actual number of single-index contractions. -/
theorem ikFrameBDDR5_abs_le (B : IKTensor5 1) (R : IKTensor5 5) (k : Fin 5) (i : Fin 5 → Fin 5)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ k i, |B k i| ≤ a) (hB : ∀ k i, |R k i| ≤ b) :
    |ikFrameBDDR5 B R k i| ≤ 20*a*b := by
  let t0 := frameLay5 (m := 0) (n := 5) ![0] ![0,1,2,3,4] B R k i
  have h0 : |t0| ≤ 5*a*b := frameLay_abs_le5 (m := 0) (n := 5) ![0] ![0,1,2,3,4] B R k i ha hA hB
  let t1 := frameLay5 (m := 4) (n := 1) ![1,2,0,3,4] ![0,1,3,4,2] R B k i
  have h1 : |t1| ≤ 5*a*b := (frameLay_abs_le5 (m := 4) (n := 1) ![1,2,0,3,4] ![0,1,3,4,2] R B k i hb hB hA).trans_eq (by ring)
  let t2 := frameLay5 (m := 4) (n := 1) ![1,2,3,0,4] ![0,1,2,4,3] R B k i
  have h2 : |t2| ≤ 5*a*b := (frameLay_abs_le5 (m := 4) (n := 1) ![1,2,3,0,4] ![0,1,2,4,3] R B k i hb hB hA).trans_eq (by ring)
  let t3 := frameLay5 (m := 4) (n := 1) ![1,2,3,4,0] ![0,1,2,3,4] R B k i
  have h3 : |t3| ≤ 5*a*b := (frameLay_abs_le5 (m := 4) (n := 1) ![1,2,3,4,0] ![0,1,2,3,4] R B k i hb hB hA).trans_eq (by ring)
  change |t0 - t1 - t2 - t3| ≤ _
  exact (abs_four5 h0 h1 h2 h3).trans_eq (by ring)

/-- Component bound by the actual number of single-index contractions. -/
theorem ikFrameGammaDR5_abs_le (B : IKTensor5 2) (R : IKTensor5 4) (k : Fin 5) (i : Fin 5 → Fin 5)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ k i, |B k i| ≤ a) (hB : ∀ k i, |R k i| ≤ b) :
    |ikFrameGammaDR5 B R k i| ≤ 25*a*b := by
  let t0 := frameLay5 (m := 1) (n := 4) ![1,0] ![0,1,2,3,4] B R k i
  have h0 : |t0| ≤ 5*a*b := frameLay_abs_le5 (m := 1) (n := 4) ![1,0] ![0,1,2,3,4] B R k i ha hA hB
  let t1 := frameLay5 (m := 3) (n := 2) ![0,1,2,3] ![2,3,4,0,1] R B k i
  have h1 : |t1| ≤ 5*a*b := (frameLay_abs_le5 (m := 3) (n := 2) ![0,1,2,3] ![2,3,4,0,1] R B k i hb hB hA).trans_eq (by ring)
  let t2 := frameLay5 (m := 3) (n := 2) ![1,0,2,3] ![1,3,4,0,2] R B k i
  have h2 : |t2| ≤ 5*a*b := (frameLay_abs_le5 (m := 3) (n := 2) ![1,0,2,3] ![1,3,4,0,2] R B k i hb hB hA).trans_eq (by ring)
  let t3 := frameLay5 (m := 3) (n := 2) ![1,2,0,3] ![1,2,4,0,3] R B k i
  have h3 : |t3| ≤ 5*a*b := (frameLay_abs_le5 (m := 3) (n := 2) ![1,2,0,3] ![1,2,4,0,3] R B k i hb hB hA).trans_eq (by ring)
  let t4 := frameLay5 (m := 3) (n := 2) ![1,2,3,0] ![1,2,3,0,4] R B k i
  have h4 : |t4| ≤ 5*a*b := (frameLay_abs_le5 (m := 3) (n := 2) ![1,2,3,0] ![1,2,3,0,4] R B k i hb hB hA).trans_eq (by ring)
  change |t0 - t1 - t2 - t3 - t4| ≤ _
  exact (abs_five5 h0 h1 h2 h3 h4).trans_eq (by ring)

/-- Component bound by the actual number of single-index contractions. -/
theorem ikFrameDPR5_abs_le (P : IKTensor5 3) (R : IKTensor5 3) (k : Fin 5) (i : Fin 5 → Fin 5)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ k i, |P k i| ≤ a) (hB : ∀ k i, |R k i| ≤ b) :
    |ikFrameDPR5 P R k i| ≤ 20*a*b := by
  let t0 := frameLay5 (m := 2) (n := 3) ![1,0,2] ![0,1,2,3,4] P R k i
  have h0 : |t0| ≤ 5*a*b := frameLay_abs_le5 (m := 2) (n := 3) ![1,0,2] ![0,1,2,3,4] P R k i ha hA hB
  let t1 := frameLay5 (m := 2) (n := 3) ![0,1,2] ![3,4,0,2,1] R P k i
  have h1 : |t1| ≤ 5*a*b := (frameLay_abs_le5 (m := 2) (n := 3) ![0,1,2] ![3,4,0,2,1] R P k i hb hB hA).trans_eq (by ring)
  let t2 := frameLay5 (m := 2) (n := 3) ![1,0,2] ![2,4,0,3,1] R P k i
  have h2 : |t2| ≤ 5*a*b := (frameLay_abs_le5 (m := 2) (n := 3) ![1,0,2] ![2,4,0,3,1] R P k i hb hB hA).trans_eq (by ring)
  let t3 := frameLay5 (m := 2) (n := 3) ![1,2,0] ![2,3,0,4,1] R P k i
  have h3 : |t3| ≤ 5*a*b := (frameLay_abs_le5 (m := 2) (n := 3) ![1,2,0] ![2,3,0,4,1] R P k i hb hB hA).trans_eq (by ring)
  change |t0 - t1 - t2 - t3| ≤ _
  exact (abs_four5 h0 h1 h2 h3).trans_eq (by ring)

/-- Component bound by the actual number of single-index contractions. -/
theorem ikFramePDR5_abs_le (P : IKTensor5 2) (R : IKTensor5 4) (k : Fin 5) (i : Fin 5 → Fin 5)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ k i, |P k i| ≤ a) (hB : ∀ k i, |R k i| ≤ b) :
    |ikFramePDR5 P R k i| ≤ 20*a*b := by
  let t0 := frameLay5 (m := 1) (n := 4) ![0,1] ![1,0,2,3,4] P R k i
  have h0 : |t0| ≤ 5*a*b := frameLay_abs_le5 (m := 1) (n := 4) ![0,1] ![1,0,2,3,4] P R k i ha hA hB
  let t1 := frameLay5 (m := 3) (n := 2) ![1,0,2,3] ![0,3,4,2,1] R P k i
  have h1 : |t1| ≤ 5*a*b := (frameLay_abs_le5 (m := 3) (n := 2) ![1,0,2,3] ![0,3,4,2,1] R P k i hb hB hA).trans_eq (by ring)
  let t2 := frameLay5 (m := 3) (n := 2) ![1,2,0,3] ![0,2,4,3,1] R P k i
  have h2 : |t2| ≤ 5*a*b := (frameLay_abs_le5 (m := 3) (n := 2) ![1,2,0,3] ![0,2,4,3,1] R P k i hb hB hA).trans_eq (by ring)
  let t3 := frameLay5 (m := 3) (n := 2) ![1,2,3,0] ![0,2,3,4,1] R P k i
  have h3 : |t3| ≤ 5*a*b := (frameLay_abs_le5 (m := 3) (n := 2) ![1,2,3,0] ![0,2,3,4,1] R P k i hb hB hA).trans_eq (by ring)
  change |t0 - t1 - t2 - t3| ≤ _
  exact (abs_four5 h0 h1 h2 h3).trans_eq (by ring)

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
