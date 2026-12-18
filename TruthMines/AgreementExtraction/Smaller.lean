module

public import TruthMines.AgreementExtraction.Extraction
public import TruthMines.AgreementExtraction.Ports

/-!
# An unavoidable smaller set agreement task
-/

@[expose] public noncomputable section

namespace TruthMines.AgreementExtraction

open scoped Classical
open Finset Function

open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.LinearizableObjects

variable {P V I D : Type} {f : Table P V} {t : Test P V I} {j k : ℕ}

/-- The implementation can use any finite initialization. Registers must
start empty, there are no log calls, and all reads address a single register. -/
structure Solves (M : System I (kit f I D) (Local I D) D) (j : ℕ) : Prop where
  registers : ∀ i, M.mem.regs i = none
  ordinary : M.Ordinary
  narrow : Narrow M
  once : AtMostOnce M
  disjoint : DisjointPorts M
  progress : M.WaitFree
  valid : ∀ u l p d, M.Decided (M.run u l) p d → ∃ q ∈ l, d = u q
  agree : ∀ u l, ∃ s : Finset D, s.card ≤ j ∧
    ∀ p d, M.Decided (M.run u l) p d → d ∈ s

theorem sources [Fintype I] (b : Blocked f t) (u : I → D) (l : List I) :
    ∃ r, ∀ p d, (algorithm f t D).Decided ((algorithm f t D).run u l) p d →
      ∃ q ∈ l, q ≠ r ∧ d = u q := by
  obtain ⟨r,nr,avoids⟩ := omitted b u l
  refine ⟨r,?_⟩
  intro p d hd
  have g := inputs f t u l p
  rcases done.mp hd with e|⟨q,e⟩|e
  · rw [e] at g
    refine ⟨p,g.2.2,?_,g.2.1⟩
    rintro rfl
    exact nr ⟨d,e⟩
  · rw [e] at g
    refine ⟨q,g.2.2,?_,g.2.1⟩
    rintro rfl
    exact avoids _ _ e
  · exact ((guard_run f t u l).not_empty e).elim

theorem solves {t : Test P V (Fin (j+1))} (b : Blocked f t) (D : Type) :
    Solves (algorithm f t D) j where
  registers _ := rfl
  ordinary := ordinary f t D
  narrow := width f t D
  once := once f t D
  disjoint := ports f t D
  progress := progress f t D
  valid u l p d hd := by
    obtain ⟨_,h⟩ := sources b u l
    obtain ⟨q,hq,_,he⟩ := h p d hd
    exact ⟨q,hq,he⟩
  agree u l := by
    obtain ⟨r,h⟩ := sources b u l
    refine ⟨(univ.erase r).image u,card_image_le.trans ?_,?_⟩
    · simp [card_erase_of_mem]
    · intro p d hd
      obtain ⟨q,_,ne,e⟩ := h p d hd
      exact mem_image.mpr ⟨q,mem_erase.mpr ⟨ne,mem_univ _⟩,e.symm⟩

/-- Every deterministic linearizable set agreement object with n ports,
at least n proposal values, and decision bound k permits j-set agreement
for j+1 processes if 0 < j < k and n ≥ (j+1)·2^(k-j).
One initialized instance and one register per process suffice. -/
theorem smaller [Fintype P] (hf : DLSA f k) (v : P ↪ V)
    (hj : 0 < j) (lt : j < k) (hn : (j + 1) * 2 ^ (k - j) ≤ Fintype.card P) :
    ∃ t : Test P V (Fin (j+1)), t.init.length ≤ k-j ∧ ∀ D : Type, Solves (algorithm f t D) j := by
  obtain ⟨t,h,b⟩ := extract hf v hj lt hn
  exact ⟨t,h,solves b⟩

end TruthMines.AgreementExtraction
