/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeIKTransportExpr5

@[expose] public noncomputable section

open Finset Function Matrix Set
open scoped BigOperators
namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace IKTransportExpr5

/- Each named layout below is a verified finite bijection of the exact
   contracted and free covariant slots. Its evaluation theorem fixes
   the concrete source index order; all actual tensor values remain arbitrary. -/

def ikTrLayout1_5 (a : IKTransportExpr5 1) (b : IKTransportExpr5 3) : IKTransportExpr5 3 :=
  .ctr (m := 0) (n := 3) ![0] ![0,1,2] (by decide) (by decide) a b

theorem ikTrLayout1_5_eval (d : IKTransportData5) (a : IKTransportExpr5 1) (b : IKTransportExpr5 3)
    (k : Fin 5) (i : Fin 3 → Fin 5) :
    eval d (ikTrLayout1_5 a b) k i = ∑ l : Fin 5, eval d a k ![l] * eval d b l ![i 0,i 1,i 2] := by
  unfold ikTrLayout1_5
  simp only [eval]
  apply frameLay_eval5
  · intro l; funext z; fin_cases z; rfl
  · funext z; fin_cases z <;> rfl

def ikTrLayout2_5 (a : IKTransportExpr5 3) (b : IKTransportExpr5 1) : IKTransportExpr5 3 :=
  .ctr (m := 2) (n := 1) ![0,1,2] ![1,2,0] (by decide) (by decide) a b

theorem ikTrLayout2_5_eval (d : IKTransportData5) (a : IKTransportExpr5 3) (b : IKTransportExpr5 1)
    (k : Fin 5) (i : Fin 3 → Fin 5) :
    eval d (ikTrLayout2_5 a b) k i = ∑ l : Fin 5, eval d b l ![i 0] * eval d a k ![l,i 1,i 2] := by
  unfold ikTrLayout2_5
  simp only [eval]
  calc
    _ = ∑ l : Fin 5, eval d a k ![l,i 1,i 2] * eval d b l ![i 0] := by
      apply frameLay_eval5
      · intro l; funext z; fin_cases z <;> rfl
      · funext z; fin_cases z; rfl
    _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _

def ikTrLayout3_5 (a : IKTransportExpr5 3) (b : IKTransportExpr5 1) : IKTransportExpr5 3 :=
  .ctr (m := 2) (n := 1) ![1,0,2] ![0,2,1] (by decide) (by decide) a b

theorem ikTrLayout3_5_eval (d : IKTransportData5) (a : IKTransportExpr5 3) (b : IKTransportExpr5 1)
    (k : Fin 5) (i : Fin 3 → Fin 5) :
    eval d (ikTrLayout3_5 a b) k i = ∑ l : Fin 5, eval d b l ![i 1] * eval d a k ![i 0,l,i 2] := by
  unfold ikTrLayout3_5
  simp only [eval]
  calc
    _ = ∑ l : Fin 5, eval d a k ![i 0,l,i 2] * eval d b l ![i 1] := by
      apply frameLay_eval5
      · intro l; funext z; fin_cases z <;> rfl
      · funext z; fin_cases z; rfl
    _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _

def ikTrLayout4_5 (a : IKTransportExpr5 3) (b : IKTransportExpr5 1) : IKTransportExpr5 3 :=
  .ctr (m := 2) (n := 1) ![1,2,0] ![0,1,2] (by decide) (by decide) a b

theorem ikTrLayout4_5_eval (d : IKTransportData5) (a : IKTransportExpr5 3) (b : IKTransportExpr5 1)
    (k : Fin 5) (i : Fin 3 → Fin 5) :
    eval d (ikTrLayout4_5 a b) k i = ∑ l : Fin 5, eval d b l ![i 2] * eval d a k ![i 0,i 1,l] := by
  unfold ikTrLayout4_5
  simp only [eval]
  calc
    _ = ∑ l : Fin 5, eval d a k ![i 0,i 1,l] * eval d b l ![i 2] := by
      apply frameLay_eval5
      · intro l; funext z; fin_cases z <;> rfl
      · funext z; fin_cases z; rfl
    _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _

def ikTrLayout5_5 (a : IKTransportExpr5 2) (b : IKTransportExpr5 3) : IKTransportExpr5 4 :=
  .ctr (m := 1) (n := 3) ![1,0] ![0,1,2,3] (by decide) (by decide) a b

theorem ikTrLayout5_5_eval (d : IKTransportData5) (a : IKTransportExpr5 2) (b : IKTransportExpr5 3)
    (k : Fin 5) (i : Fin 4 → Fin 5) :
    eval d (ikTrLayout5_5 a b) k i = ∑ l : Fin 5, eval d a k ![i 0,l] * eval d b l ![i 1,i 2,i 3] := by
  unfold ikTrLayout5_5
  simp only [eval]
  apply frameLay_eval5
  · intro l; funext z; fin_cases z <;> rfl
  · funext z; fin_cases z <;> rfl

def ikTrLayout6_5 (a : IKTransportExpr5 3) (b : IKTransportExpr5 2) : IKTransportExpr5 4 :=
  .ctr (m := 2) (n := 2) ![0,1,2] ![2,3,0,1] (by decide) (by decide) a b

theorem ikTrLayout6_5_eval (d : IKTransportData5) (a : IKTransportExpr5 3) (b : IKTransportExpr5 2)
    (k : Fin 5) (i : Fin 4 → Fin 5) :
    eval d (ikTrLayout6_5 a b) k i = ∑ l : Fin 5, eval d b l ![i 0,i 1] * eval d a k ![l,i 2,i 3] := by
  unfold ikTrLayout6_5
  simp only [eval]
  calc
    _ = ∑ l : Fin 5, eval d a k ![l,i 2,i 3] * eval d b l ![i 0,i 1] := by
      apply frameLay_eval5
      · intro l; funext z; fin_cases z <;> rfl
      · funext z; fin_cases z <;> rfl
    _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _

def ikTrLayout7_5 (a : IKTransportExpr5 3) (b : IKTransportExpr5 2) : IKTransportExpr5 4 :=
  .ctr (m := 2) (n := 2) ![1,0,2] ![1,3,0,2] (by decide) (by decide) a b

theorem ikTrLayout7_5_eval (d : IKTransportData5) (a : IKTransportExpr5 3) (b : IKTransportExpr5 2)
    (k : Fin 5) (i : Fin 4 → Fin 5) :
    eval d (ikTrLayout7_5 a b) k i = ∑ l : Fin 5, eval d b l ![i 0,i 2] * eval d a k ![i 1,l,i 3] := by
  unfold ikTrLayout7_5
  simp only [eval]
  calc
    _ = ∑ l : Fin 5, eval d a k ![i 1,l,i 3] * eval d b l ![i 0,i 2] := by
      apply frameLay_eval5
      · intro l; funext z; fin_cases z <;> rfl
      · funext z; fin_cases z <;> rfl
    _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _

def ikTrLayout8_5 (a : IKTransportExpr5 3) (b : IKTransportExpr5 2) : IKTransportExpr5 4 :=
  .ctr (m := 2) (n := 2) ![1,2,0] ![1,2,0,3] (by decide) (by decide) a b

theorem ikTrLayout8_5_eval (d : IKTransportData5) (a : IKTransportExpr5 3) (b : IKTransportExpr5 2)
    (k : Fin 5) (i : Fin 4 → Fin 5) :
    eval d (ikTrLayout8_5 a b) k i = ∑ l : Fin 5, eval d b l ![i 0,i 3] * eval d a k ![i 1,i 2,l] := by
  unfold ikTrLayout8_5
  simp only [eval]
  calc
    _ = ∑ l : Fin 5, eval d a k ![i 1,i 2,l] * eval d b l ![i 0,i 3] := by
      apply frameLay_eval5
      · intro l; funext z; fin_cases z <;> rfl
      · funext z; fin_cases z <;> rfl
    _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _

def ikTrLayout9_5 (a : IKTransportExpr5 1) (b : IKTransportExpr5 4) : IKTransportExpr5 4 :=
  .ctr (m := 0) (n := 4) ![0] ![0,1,2,3] (by decide) (by decide) a b

theorem ikTrLayout9_5_eval (d : IKTransportData5) (a : IKTransportExpr5 1) (b : IKTransportExpr5 4)
    (k : Fin 5) (i : Fin 4 → Fin 5) :
    eval d (ikTrLayout9_5 a b) k i = ∑ l : Fin 5, eval d a k ![l] * eval d b l ![i 0,i 1,i 2,i 3] := by
  unfold ikTrLayout9_5
  simp only [eval]
  apply frameLay_eval5
  · intro l; funext z; fin_cases z; rfl
  · funext z; fin_cases z <;> rfl

def ikTrLayout10_5 (a : IKTransportExpr5 4) (b : IKTransportExpr5 1) : IKTransportExpr5 4 :=
  .ctr (m := 3) (n := 1) ![1,0,2,3] ![0,2,3,1] (by decide) (by decide) a b

theorem ikTrLayout10_5_eval (d : IKTransportData5) (a : IKTransportExpr5 4) (b : IKTransportExpr5 1)
    (k : Fin 5) (i : Fin 4 → Fin 5) :
    eval d (ikTrLayout10_5 a b) k i = ∑ l : Fin 5, eval d b l ![i 1] * eval d a k ![i 0,l,i 2,i 3] := by
  unfold ikTrLayout10_5
  simp only [eval]
  calc
    _ = ∑ l : Fin 5, eval d a k ![i 0,l,i 2,i 3] * eval d b l ![i 1] := by
      apply frameLay_eval5
      · intro l; funext z; fin_cases z <;> rfl
      · funext z; fin_cases z; rfl
    _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _

def ikTrLayout11_5 (a : IKTransportExpr5 4) (b : IKTransportExpr5 1) : IKTransportExpr5 4 :=
  .ctr (m := 3) (n := 1) ![1,2,0,3] ![0,1,3,2] (by decide) (by decide) a b

theorem ikTrLayout11_5_eval (d : IKTransportData5) (a : IKTransportExpr5 4) (b : IKTransportExpr5 1)
    (k : Fin 5) (i : Fin 4 → Fin 5) :
    eval d (ikTrLayout11_5 a b) k i = ∑ l : Fin 5, eval d b l ![i 2] * eval d a k ![i 0,i 1,l,i 3] := by
  unfold ikTrLayout11_5
  simp only [eval]
  calc
    _ = ∑ l : Fin 5, eval d a k ![i 0,i 1,l,i 3] * eval d b l ![i 2] := by
      apply frameLay_eval5
      · intro l; funext z; fin_cases z <;> rfl
      · funext z; fin_cases z; rfl
    _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _

def ikTrLayout12_5 (a : IKTransportExpr5 4) (b : IKTransportExpr5 1) : IKTransportExpr5 4 :=
  .ctr (m := 3) (n := 1) ![1,2,3,0] ![0,1,2,3] (by decide) (by decide) a b

theorem ikTrLayout12_5_eval (d : IKTransportData5) (a : IKTransportExpr5 4) (b : IKTransportExpr5 1)
    (k : Fin 5) (i : Fin 4 → Fin 5) :
    eval d (ikTrLayout12_5 a b) k i = ∑ l : Fin 5, eval d b l ![i 3] * eval d a k ![i 0,i 1,i 2,l] := by
  unfold ikTrLayout12_5
  simp only [eval]
  calc
    _ = ∑ l : Fin 5, eval d a k ![i 0,i 1,i 2,l] * eval d b l ![i 3] := by
      apply frameLay_eval5
      · intro l; funext z; fin_cases z <;> rfl
      · funext z; fin_cases z; rfl
    _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _

def ikTrLayout13_5 (a : IKTransportExpr5 3) (b : IKTransportExpr5 1) : IKTransportExpr5 3 :=
  .ctr (m := 2) (n := 1) ![0,1,2] ![0,1,2] (by decide) (by decide) a b

theorem ikTrLayout13_5_eval (d : IKTransportData5) (a : IKTransportExpr5 3) (b : IKTransportExpr5 1)
    (k : Fin 5) (i : Fin 3 → Fin 5) :
    eval d (ikTrLayout13_5 a b) k i = ∑ l : Fin 5, eval d a k ![l,i 0,i 1] * eval d b l ![i 2] := by
  unfold ikTrLayout13_5
  simp only [eval]
  apply frameLay_eval5
  · intro l; funext z; fin_cases z <;> rfl
  · funext z; fin_cases z; rfl

def ikTrLayout14_5 (a : IKTransportExpr5 1) (b : IKTransportExpr5 3) : IKTransportExpr5 3 :=
  .ctr (m := 0) (n := 3) ![0] ![2,0,1] (by decide) (by decide) a b

theorem ikTrLayout14_5_eval (d : IKTransportData5) (a : IKTransportExpr5 1) (b : IKTransportExpr5 3)
    (k : Fin 5) (i : Fin 3 → Fin 5) :
    eval d (ikTrLayout14_5 a b) k i = ∑ l : Fin 5, eval d b l ![i 2,i 0,i 1] * eval d a k ![l] := by
  unfold ikTrLayout14_5
  simp only [eval]
  calc
    _ = ∑ l : Fin 5, eval d a k ![l] * eval d b l ![i 2,i 0,i 1] := by
      apply frameLay_eval5
      · intro l; funext z; fin_cases z; rfl
      · funext z; fin_cases z <;> rfl
    _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _

def ikTrLayout15_5 (a : IKTransportExpr5 3) (b : IKTransportExpr5 2) : IKTransportExpr5 4 :=
  .ctr (m := 2) (n := 2) ![0,1,2] ![0,1,2,3] (by decide) (by decide) a b

theorem ikTrLayout15_5_eval (d : IKTransportData5) (a : IKTransportExpr5 3) (b : IKTransportExpr5 2)
    (k : Fin 5) (i : Fin 4 → Fin 5) :
    eval d (ikTrLayout15_5 a b) k i = ∑ l : Fin 5, eval d a k ![l,i 0,i 1] * eval d b l ![i 2,i 3] := by
  unfold ikTrLayout15_5
  simp only [eval]
  apply frameLay_eval5
  · intro l; funext z; fin_cases z <;> rfl
  · funext z; fin_cases z <;> rfl

def ikTrLayout16_5 (a : IKTransportExpr5 2) (b : IKTransportExpr5 3) : IKTransportExpr5 4 :=
  .ctr (m := 1) (n := 3) ![0,1] ![3,2,0,1] (by decide) (by decide) a b

theorem ikTrLayout16_5_eval (d : IKTransportData5) (a : IKTransportExpr5 2) (b : IKTransportExpr5 3)
    (k : Fin 5) (i : Fin 4 → Fin 5) :
    eval d (ikTrLayout16_5 a b) k i = ∑ l : Fin 5, eval d b l ![i 2,i 0,i 1] * eval d a k ![l,i 3] := by
  unfold ikTrLayout16_5
  simp only [eval]
  calc
    _ = ∑ l : Fin 5, eval d a k ![l,i 3] * eval d b l ![i 2,i 0,i 1] := by
      apply frameLay_eval5
      · intro l; funext z; fin_cases z <;> rfl
      · funext z; fin_cases z <;> rfl
    _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _

def ikTrLayout17_5 (a : IKTransportExpr5 2) (b : IKTransportExpr5 3) : IKTransportExpr5 4 :=
  .ctr (m := 1) (n := 3) ![1,0] ![2,3,0,1] (by decide) (by decide) a b

theorem ikTrLayout17_5_eval (d : IKTransportData5) (a : IKTransportExpr5 2) (b : IKTransportExpr5 3)
    (k : Fin 5) (i : Fin 4 → Fin 5) :
    eval d (ikTrLayout17_5 a b) k i = ∑ l : Fin 5, eval d b l ![i 3,i 0,i 1] * eval d a k ![i 2,l] := by
  unfold ikTrLayout17_5
  simp only [eval]
  calc
    _ = ∑ l : Fin 5, eval d a k ![i 2,l] * eval d b l ![i 3,i 0,i 1] := by
      apply frameLay_eval5
      · intro l; funext z; fin_cases z <;> rfl
      · funext z; fin_cases z <;> rfl
    _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _

def ikTrLayout18_5 (a : IKTransportExpr5 3) (b : IKTransportExpr5 0) : IKTransportExpr5 2 :=
  .ctr (m := 2) (n := 0) ![0,1,2] ![0,1] (by decide) (by decide) a b

theorem ikTrLayout18_5_eval (d : IKTransportData5) (a : IKTransportExpr5 3) (b : IKTransportExpr5 0)
    (k : Fin 5) (i : Fin 2 → Fin 5) :
    eval d (ikTrLayout18_5 a b) k i = ∑ l : Fin 5, eval d b l ![] * eval d a k ![l,i 0,i 1] := by
  unfold ikTrLayout18_5
  simp only [eval]
  calc
    _ = ∑ l : Fin 5, eval d a k ![l,i 0,i 1] * eval d b l ![] := by
      apply frameLay_eval5
      · intro l; funext z; fin_cases z <;> rfl
      · funext z; exact Fin.elim0 z
    _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _

def ikTrLayout19_5 (a : IKTransportExpr5 2) (b : IKTransportExpr5 0) : IKTransportExpr5 1 :=
  .ctr (m := 1) (n := 0) ![0,1] ![0] (by decide) (by decide) a b

theorem ikTrLayout19_5_eval (d : IKTransportData5) (a : IKTransportExpr5 2) (b : IKTransportExpr5 0)
    (k : Fin 5) (i : Fin 1 → Fin 5) :
    eval d (ikTrLayout19_5 a b) k i = ∑ l : Fin 5, eval d b l ![] * eval d a k ![l,i 0] := by
  unfold ikTrLayout19_5
  simp only [eval]
  calc
    _ = ∑ l : Fin 5, eval d a k ![l,i 0] * eval d b l ![] := by
      apply frameLay_eval5
      · intro l; funext z; fin_cases z <;> rfl
      · funext z; exact Fin.elim0 z
    _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _

def ikTrLayout20_5 (a : IKTransportExpr5 1) (b : IKTransportExpr5 1) : IKTransportExpr5 1 :=
  .ctr (m := 0) (n := 1) ![0] ![0] (by decide) (by decide) a b

theorem ikTrLayout20_5_eval (d : IKTransportData5) (a : IKTransportExpr5 1) (b : IKTransportExpr5 1)
    (k : Fin 5) (i : Fin 1 → Fin 5) :
    eval d (ikTrLayout20_5 a b) k i = ∑ l : Fin 5, eval d b l ![i 0] * eval d a k ![l] := by
  unfold ikTrLayout20_5
  simp only [eval]
  calc
    _ = ∑ l : Fin 5, eval d a k ![l] * eval d b l ![i 0] := by
      apply frameLay_eval5
      · intro l; funext z; fin_cases z; rfl
      · funext z; fin_cases z; rfl
    _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _

def ikTrLayout21_5 (a : IKTransportExpr5 3) (b : IKTransportExpr5 0) : IKTransportExpr5 2 :=
  .ctr (m := 2) (n := 0) ![1,0,2] ![0,1] (by decide) (by decide) a b

theorem ikTrLayout21_5_eval (d : IKTransportData5) (a : IKTransportExpr5 3) (b : IKTransportExpr5 0)
    (k : Fin 5) (i : Fin 2 → Fin 5) :
    eval d (ikTrLayout21_5 a b) k i = ∑ l : Fin 5, eval d b l ![] * eval d a k ![i 0,l,i 1] := by
  unfold ikTrLayout21_5
  simp only [eval]
  calc
    _ = ∑ l : Fin 5, eval d a k ![i 0,l,i 1] * eval d b l ![] := by
      apply frameLay_eval5
      · intro l; funext z; fin_cases z <;> rfl
      · funext z; exact Fin.elim0 z
    _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _

def ikTrLayout22_5 (a : IKTransportExpr5 2) (b : IKTransportExpr5 1) : IKTransportExpr5 2 :=
  .ctr (m := 1) (n := 1) ![1,0] ![0,1] (by decide) (by decide) a b

theorem ikTrLayout22_5_eval (d : IKTransportData5) (a : IKTransportExpr5 2) (b : IKTransportExpr5 1)
    (k : Fin 5) (i : Fin 2 → Fin 5) :
    eval d (ikTrLayout22_5 a b) k i = ∑ l : Fin 5, eval d b l ![i 1] * eval d a k ![i 0,l] := by
  unfold ikTrLayout22_5
  simp only [eval]
  calc
    _ = ∑ l : Fin 5, eval d a k ![i 0,l] * eval d b l ![i 1] := by
      apply frameLay_eval5
      · intro l; funext z; fin_cases z <;> rfl
      · funext z; fin_cases z; rfl
    _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _

def ikTrLayout23_5 (a : IKTransportExpr5 2) (b : IKTransportExpr5 1) : IKTransportExpr5 2 :=
  .ctr (m := 1) (n := 1) ![0,1] ![1,0] (by decide) (by decide) a b

theorem ikTrLayout23_5_eval (d : IKTransportData5) (a : IKTransportExpr5 2) (b : IKTransportExpr5 1)
    (k : Fin 5) (i : Fin 2 → Fin 5) :
    eval d (ikTrLayout23_5 a b) k i = ∑ l : Fin 5, eval d b l ![i 0] * eval d a k ![l,i 1] := by
  unfold ikTrLayout23_5
  simp only [eval]
  calc
    _ = ∑ l : Fin 5, eval d a k ![l,i 1] * eval d b l ![i 0] := by
      apply frameLay_eval5
      · intro l; funext z; fin_cases z <;> rfl
      · funext z; fin_cases z; rfl
    _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _

def ikTrLayout24_5 (a : IKTransportExpr5 3) (b : IKTransportExpr5 1) : IKTransportExpr5 3 :=
  .ctr (m := 2) (n := 1) ![0,1,2] ![0,2,1] (by decide) (by decide) a b

theorem ikTrLayout24_5_eval (d : IKTransportData5) (a : IKTransportExpr5 3) (b : IKTransportExpr5 1)
    (k : Fin 5) (i : Fin 3 → Fin 5) :
    eval d (ikTrLayout24_5 a b) k i = ∑ l : Fin 5, eval d b l ![i 1] * eval d a k ![l,i 0,i 2] := by
  unfold ikTrLayout24_5
  simp only [eval]
  calc
    _ = ∑ l : Fin 5, eval d a k ![l,i 0,i 2] * eval d b l ![i 1] := by
      apply frameLay_eval5
      · intro l; funext z; fin_cases z <;> rfl
      · funext z; fin_cases z; rfl
    _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _

def ikTrLayout25_5 (a : IKTransportExpr5 4) (b : IKTransportExpr5 0) : IKTransportExpr5 3 :=
  .ctr (m := 3) (n := 0) ![1,0,2,3] ![0,1,2] (by decide) (by decide) a b

theorem ikTrLayout25_5_eval (d : IKTransportData5) (a : IKTransportExpr5 4) (b : IKTransportExpr5 0)
    (k : Fin 5) (i : Fin 3 → Fin 5) :
    eval d (ikTrLayout25_5 a b) k i = ∑ l : Fin 5, eval d b l ![] * eval d a k ![i 0,l,i 1,i 2] := by
  unfold ikTrLayout25_5
  simp only [eval]
  calc
    _ = ∑ l : Fin 5, eval d a k ![i 0,l,i 1,i 2] * eval d b l ![] := by
      apply frameLay_eval5
      · intro l; funext z; fin_cases z <;> rfl
      · funext z; exact Fin.elim0 z
    _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _

def ikTrLayout26_5 (a : IKTransportExpr5 1) (b : IKTransportExpr5 2) : IKTransportExpr5 2 :=
  .ctr (m := 0) (n := 2) ![0] ![0,1] (by decide) (by decide) a b

theorem ikTrLayout26_5_eval (d : IKTransportData5) (a : IKTransportExpr5 1) (b : IKTransportExpr5 2)
    (k : Fin 5) (i : Fin 2 → Fin 5) :
    eval d (ikTrLayout26_5 a b) k i = ∑ l : Fin 5, eval d b l ![i 0,i 1] * eval d a k ![l] := by
  unfold ikTrLayout26_5
  simp only [eval]
  calc
    _ = ∑ l : Fin 5, eval d a k ![l] * eval d b l ![i 0,i 1] := by
      apply frameLay_eval5
      · intro l; funext z; fin_cases z; rfl
      · funext z; fin_cases z <;> rfl
    _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _

def ikTrLayout27_5 (a : IKTransportExpr5 3) (b : IKTransportExpr5 1) : IKTransportExpr5 3 :=
  .ctr (m := 2) (n := 1) ![1,0,2] ![1,2,0] (by decide) (by decide) a b

theorem ikTrLayout27_5_eval (d : IKTransportData5) (a : IKTransportExpr5 3) (b : IKTransportExpr5 1)
    (k : Fin 5) (i : Fin 3 → Fin 5) :
    eval d (ikTrLayout27_5 a b) k i = ∑ l : Fin 5, eval d b l ![i 0] * eval d a k ![i 1,l,i 2] := by
  unfold ikTrLayout27_5
  simp only [eval]
  calc
    _ = ∑ l : Fin 5, eval d a k ![i 1,l,i 2] * eval d b l ![i 0] := by
      apply frameLay_eval5
      · intro l; funext z; fin_cases z <;> rfl
      · funext z; fin_cases z; rfl
    _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _

def ikTrLayout28_5 (a : IKTransportExpr5 4) (b : IKTransportExpr5 0) : IKTransportExpr5 3 :=
  .ctr (m := 3) (n := 0) ![1,2,0,3] ![0,1,2] (by decide) (by decide) a b

theorem ikTrLayout28_5_eval (d : IKTransportData5) (a : IKTransportExpr5 4) (b : IKTransportExpr5 0)
    (k : Fin 5) (i : Fin 3 → Fin 5) :
    eval d (ikTrLayout28_5 a b) k i = ∑ l : Fin 5, eval d b l ![] * eval d a k ![i 0,i 1,l,i 2] := by
  unfold ikTrLayout28_5
  simp only [eval]
  calc
    _ = ∑ l : Fin 5, eval d a k ![i 0,i 1,l,i 2] * eval d b l ![] := by
      apply frameLay_eval5
      · intro l; funext z; fin_cases z <;> rfl
      · funext z; exact Fin.elim0 z
    _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _

def ikTrLayout29_5 (a : IKTransportExpr5 2) (b : IKTransportExpr5 2) : IKTransportExpr5 3 :=
  .ctr (m := 1) (n := 2) ![1,0] ![1,0,2] (by decide) (by decide) a b

theorem ikTrLayout29_5_eval (d : IKTransportData5) (a : IKTransportExpr5 2) (b : IKTransportExpr5 2)
    (k : Fin 5) (i : Fin 3 → Fin 5) :
    eval d (ikTrLayout29_5 a b) k i = ∑ l : Fin 5, eval d b l ![i 0,i 2] * eval d a k ![i 1,l] := by
  unfold ikTrLayout29_5
  simp only [eval]
  calc
    _ = ∑ l : Fin 5, eval d a k ![i 1,l] * eval d b l ![i 0,i 2] := by
      apply frameLay_eval5
      · intro l; funext z; fin_cases z <;> rfl
      · funext z; fin_cases z <;> rfl
    _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _

def ikTrLayout30_5 (a : IKTransportExpr5 4) (b : IKTransportExpr5 0) : IKTransportExpr5 3 :=
  .ctr (m := 3) (n := 0) ![0,1,2,3] ![0,1,2] (by decide) (by decide) a b

theorem ikTrLayout30_5_eval (d : IKTransportData5) (a : IKTransportExpr5 4) (b : IKTransportExpr5 0)
    (k : Fin 5) (i : Fin 3 → Fin 5) :
    eval d (ikTrLayout30_5 a b) k i = ∑ l : Fin 5, eval d b l ![] * eval d a k ![l,i 0,i 1,i 2] := by
  unfold ikTrLayout30_5
  simp only [eval]
  calc
    _ = ∑ l : Fin 5, eval d a k ![l,i 0,i 1,i 2] * eval d b l ![] := by
      apply frameLay_eval5
      · intro l; funext z; fin_cases z <;> rfl
      · funext z; exact Fin.elim0 z
    _ = _ := Finset.sum_congr rfl fun l _ => mul_comm _ _

def ikTrEndoR5 : IKTransportExpr5 3 :=
  (.sub (.sub (.sub (ikTrLayout1_5 (.fld .B) (.fld .R)) (ikTrLayout2_5 (.fld .R) (.fld .B))) (ikTrLayout3_5 (.fld .R) (.fld .B))) (ikTrLayout4_5 (.fld .R) (.fld .B)))

def ikTrDEndoR5 : IKTransportExpr5 4 :=
  (.sub (.sub (.sub (ikTrLayout5_5 (.fld .dB) (.fld .R)) (ikTrLayout6_5 (.fld .R) (.fld .dB))) (ikTrLayout7_5 (.fld .R) (.fld .dB))) (ikTrLayout8_5 (.fld .R) (.fld .dB)))

def ikTrEndoDR5 : IKTransportExpr5 4 :=
  (.sub (.sub (.sub (ikTrLayout9_5 (.fld .B) (.fld .dR)) (ikTrLayout10_5 (.fld .dR) (.fld .B))) (ikTrLayout11_5 (.fld .dR) (.fld .B))) (ikTrLayout12_5 (.fld .dR) (.fld .B)))

def ikTrEffR5 : IKTransportExpr5 3 :=
  (.sub (.fld .W) ikTrEndoR5)

def ikTrEffdR5 : IKTransportExpr5 4 :=
  (.sub (.sub (.fld .dW) ikTrDEndoR5) ikTrEndoDR5)

def ikTrCommB5 : IKTransportExpr5 3 :=
  (.sub (ikTrLayout13_5 (.fld .R) (.fld .B)) (ikTrLayout14_5 (.fld .B) (.fld .R)))

def ikTrCommBd5 : IKTransportExpr5 3 :=
  (.sub (ikTrLayout13_5 (.fld .R) (.fld .Bd)) (ikTrLayout14_5 (.fld .Bd) (.fld .R)))

def ikTrCommP5 : IKTransportExpr5 4 :=
  (.sub (.sub (ikTrLayout15_5 (.fld .R) (.fld .P)) (ikTrLayout16_5 (.fld .P) (.fld .R))) (ikTrLayout17_5 (.fld .P) (.fld .R)))

def ikTrPR5 : IKTransportExpr5 3 :=
  (.add (ikTrLayout3_5 (.fld .R) (.fld .B)) (ikTrLayout4_5 (.fld .R) (.fld .B)))

def ikTrDPR5 : IKTransportExpr5 4 :=
  (.add (.add (.add (ikTrLayout7_5 (.fld .R) (.fld .dB)) (ikTrLayout11_5 (.fld .dR) (.fld .B))) (ikTrLayout8_5 (.fld .R) (.fld .dB))) (ikTrLayout12_5 (.fld .dR) (.fld .B)))

def ikTrCoreB5 : IKTransportExpr5 1 :=
  (.fld .Bd)

def ikTrCoreBd5 : IKTransportExpr5 1 :=
  (.sub (ikTrLayout19_5 (ikTrLayout18_5 ikTrEffR5 (.fld .L)) (.fld .L)) (.smul 2 (ikTrLayout20_5 (.fld .Bd) (.fld .dL))))

def ikTrCoreP5 : IKTransportExpr5 2 :=
  (.sub (.smul 2 (.add (ikTrLayout21_5 (.fld .W) (.fld .L)) (ikTrLayout21_5 ikTrPR5 (.fld .L)))) (ikTrLayout22_5 (.fld .P) (.fld .dL)))

def ikTrCoredB5 : IKTransportExpr5 2 :=
  (.add (.sub (.fld .dBd) (ikTrLayout23_5 (.fld .dB) (.fld .dL))) (ikTrLayout18_5 ikTrCommB5 (.fld .L)))

def ikTrCoredBd5 : IKTransportExpr5 2 :=
  (.add (.sub (.sub (.add (.add (ikTrLayout23_5 (ikTrLayout18_5 ikTrEffR5 (.fld .L)) (.fld .dL)) (ikTrLayout18_5 (ikTrLayout24_5 ikTrEffR5 (.fld .dL)) (.fld .L))) (ikTrLayout21_5 (ikTrLayout25_5 ikTrEffdR5 (.fld .L)) (.fld .L))) (.smul 2 (.add (ikTrLayout26_5 (.fld .Bd) (.fld .ddL)) (ikTrLayout22_5 (.fld .dBd) (.fld .dL))))) (ikTrLayout23_5 (.fld .dBd) (.fld .dL))) (ikTrLayout18_5 ikTrCommBd5 (.fld .L)))

def ikTrCoredP5 : IKTransportExpr5 3 :=
  (.add (.sub (.sub (.sub (.smul 2 (.add (.add (ikTrLayout27_5 (.fld .W) (.fld .dL)) (ikTrLayout28_5 (.fld .dW) (.fld .L))) (.add (ikTrLayout27_5 ikTrPR5 (.fld .dL)) (ikTrLayout28_5 ikTrDPR5 (.fld .L))))) (ikTrLayout29_5 (.fld .P) (.fld .ddL))) (ikTrLayout4_5 (.fld .dP) (.fld .dL))) (ikTrLayout2_5 (.fld .dP) (.fld .dL))) (ikTrLayout30_5 ikTrCommP5 (.fld .L)))

end IKTransportExpr5
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
