module

public import TruthMines.Results.ReadNext.Progress

/-!
# Auxiliary lemmas for the exact set agreement power of write-and-read-next objects
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ReadNext

open scoped Classical
open Finset Function

variable {P A D : Type} {E : A → A → Prop} {d k n : ℕ}

theorem round_down (hd : 2 ≤ d) :
    n * (d-1) ≤ k * d ↔ n - n / d ≤ k := by
  have pos : 0 < d := by omega
  rw [Nat.mul_sub,Nat.mul_one]
  rw [show n - n / d ≤ k ↔ n - k ≤ n / d by generalize n / d = q; omega,Nat.le_div_iff_mul_le pos,Nat.sub_mul]
  omega

theorem SolvesFlags.up [DecidableEq P] (h : SolvesFlags P D E k) :
    Solves P D E k := by
  obtain ⟨S,L,J,M,hs,hl⟩ := h
  exact ⟨S,Word D,L,J,M.expand,hs,hl⟩

theorem upper (P D : Type) [Fintype P] [DecidableEq P] (C : Ring E d)
    (hd : 2 ≤ d) (size : Fintype.card P - Fintype.card P / d ≤ k) :
    SolvesFlags P D E k := by
  obtain ⟨F⟩ := arrange P d
  let _ := places (Fin (Fintype.card P / d)) A P
  exact ⟨_,_,_,algorithm D C F,safe D C F hd size,live D C F⟩

variable [Fintype P] [LinearOrder P] [Fintype D]

theorem necessary (h : Girth E d) (many : k < Fintype.card D) (hw : Solves P D E k) :
    Fintype.card P - Fintype.card P / d ≤ k := by
  obtain ⟨_,_,_,_,M,hs,hl⟩ := hw
  exact (round_down h.length).mp (bank_lower h.lower M hs hl many)

end TruthMines.Results.ReadNext
