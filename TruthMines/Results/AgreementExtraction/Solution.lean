module

public import TruthMines.Results.AgreementExtraction.Statement
import TruthMines.Results.AgreementExtraction.Extraction
import TruthMines.Results.AgreementExtraction.Ports

/-!
# Solution for Extracting a Smaller Set Agreement Task from a Deterministic Object
-/

noncomputable section

namespace TruthMines.Results.AgreementExtraction

open scoped Classical
open Finset Function

open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.LinearizableObjects

private theorem sources {P V I D : Type} {f : Table P V} {t : Test P V I}
    [Fintype I] (b : Blocked f t) (u : I → D) (l : List I) :
    ∃ r, ∀ p d, (algorithm f t D).Decided ((algorithm f t D).run u l) p d →
      ∃ q ∈ l, q ≠ r ∧ d = u q := by
  obtain ⟨r, nr, avoids⟩ := omitted b u l
  refine ⟨r, ?_⟩
  intro p d hd
  have g := inputs f t u l p
  rcases done.mp hd with e | ⟨q, e⟩ | e
  · rw [e] at g
    refine ⟨p, g.2.2, ?_, g.2.1⟩
    rintro rfl
    exact nr ⟨d, e⟩
  · rw [e] at g
    refine ⟨q, g.2.2, ?_, g.2.1⟩
    rintro rfl
    exact avoids _ _ e
  · exact ((guard_run f t u l).not_empty e).elim

private theorem solves {P V : Type} {f : Table P V} {j : ℕ} {t : Test P V (Fin (j + 1))}
    (b : Blocked f t) (D : Type) : Solves (algorithm f t D) j where
  registers _ := rfl
  ordinary := ordinary f t D
  narrow := width f t D
  once := once f t D
  disjoint := ports f t D
  progress := progress f t D
  valid u l p d hd := by
    obtain ⟨_, h⟩ := sources b u l
    obtain ⟨q, hq, _, he⟩ := h p d hd
    exact ⟨q, hq, he⟩
  agree u l := by
    obtain ⟨r, h⟩ := sources b u l
    refine ⟨(univ.erase r).image u, card_image_le.trans ?_, ?_⟩
    · simp [card_erase_of_mem]
    · intro p d hd
      obtain ⟨q, _, ne, e⟩ := h p d hd
      exact mem_image.mpr ⟨q, mem_erase.mpr ⟨ne, mem_univ _⟩, e.symm⟩

public theorem smaller : Claim.smaller := by
  intro P V f j k _ hf v hj lt hn
  obtain ⟨t, h, b⟩ := extract hf v hj lt hn
  exact ⟨t, h, solves b⟩

end TruthMines.Results.AgreementExtraction
