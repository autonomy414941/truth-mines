module

public import TruthMines.ReadNext.Progress

/-!
# The exact set agreement power of write-and-read-next objects
-/

@[expose] public noncomputable section

namespace TruthMines.ReadNext

open scoped Classical
open Finset Function

variable {P A D : Type} {E : A → A → Prop} {d k n : ℕ}

def places (L A J : Type) : DecidableEq (Place L A J) := inferInstance

theorem round_down (hd : 2 ≤ d) :
    n * (d-1) ≤ k * d ↔ n - n / d ≤ k := by
  have pos : 0 < d := by omega
  rw [Nat.mul_sub,Nat.mul_one]
  rw [show n - n / d ≤ k ↔ n - k ≤ n / d by generalize n / d = q; omega,Nat.le_div_iff_mul_le pos,Nat.sub_mul]
  omega

/-- Arbitrary copies and ordinary memory, arbitrary initial states.
Even a read of the entire bank, or a reply inspecting all outgoing
neighbors on a post, is allowed. -/
def Solves (P D : Type) [DecidableEq P] (E : A → A → Prop) (k : ℕ) : Prop :=
  ∃ (S W L J : Type) (M : Program P D S (Bank L J E) W),
    letI := places L A J
    M.machine.Safe k ∧ M.machine.WaitFree

/-- The weaker resource with permanently raised bits, one outgoing
observation per signal, and single-register loads and stores. -/
def SolvesFlags (P D : Type) [DecidableEq P] (E : A → A → Prop) (k : ℕ) : Prop :=
  ∃ (S L J : Type) (M : Flags P D S L J E),
    letI := places L A J
    M.expand.machine.Safe k ∧ M.expand.machine.WaitFree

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

/-- Exact agreement threshold on an arbitrary directed graph of girth d. -/
theorem sharp (h : Girth E d) (many : k < Fintype.card D) :
    (Solves P D E k ↔ Fintype.card P - Fintype.card P / d ≤ k) ∧
    (SolvesFlags P D E k ↔ Fintype.card P - Fintype.card P / d ≤ k) := by
  obtain ⟨C⟩ := h.attained
  have enough := upper P D C h.length (k := k)
  exact ⟨⟨necessary h many,fun b => (enough b).up⟩,
    ⟨fun f => necessary h many f.up,enough⟩⟩

/-- For unrestricted WRN_d and SRN_d the kth set agreement number is
k + ⌊k/(d−1)⌋. -/
theorem power (hd : 2 ≤ d) (many : k < Fintype.card D) :
    (Solves P D (@Next d) k ↔ Fintype.card P ≤ k + k / (d-1)) ∧
    (SolvesFlags P D (@Next d) k ↔ Fintype.card P ≤ k + k / (d-1)) := by
  have eq : Fintype.card P ≤ k + k / (d-1) ↔
      Fintype.card P - Fintype.card P / d ≤ k := by
    rw [← round_down hd,← Nat.sub_le_iff_le_add',
      Nat.le_div_iff_mul_le (show 0 < d-1 by omega),Nat.sub_mul,Nat.mul_sub k,Nat.mul_one]
    have := Nat.le_mul_of_pos_right k (show 0 < d by omega)
    omega
  rw [eq]
  exact sharp (next_girth hd) many

end TruthMines.ReadNext
