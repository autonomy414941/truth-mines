module

public import TruthMines.DyadicFractions.Shears

/-!
# Growth of the set of diagonal symmetries

A change of digit supplies two shear directions with common support.
Their bracket, after interpolation, gives the diagonal on that support.
To retain earlier symmetries, conjugate by the change, remove the
off-diagonal entries by a double bracket, then remove the overlap.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open TruthMines.ContinuedFractions TruthMines.SparseFractions Matrix

variable {J K : Type} [Fintype J] [Field K]

def active (t : J → K) (j : J) := t j ≠ 0

def switched (t : J → K) := pack fun j => shock (t j)

def marked (B : J → Prop) (j : J) : K := if B j then 1 else 0

def Balanced (B : J → Prop) (v : Bits J → K) := Weight v (marked B)

/-- Two shear directions constant on equal digits, supported exactly
on the sites whose digits change. -/
def Trigger (t : J → K) (w : Bits J → K) :=
  ∀ x : Fin 2, ∃ f : K → K, (∀ j, f (t j) = 0 ↔ t j = 0) ∧ Shear w x (fun j => f (t j))

variable [CharZero K] {v w : Bits J → K} {t : J → K} {B : J → Prop}

theorem Trigger.normalized (h : Trigger t w) :
    ∃ a b : J → K, Shear w 0 a ∧ Shear w 1 b ∧ ∀ j, a j * b j = marked (active t) j := by
  obtain ⟨f,hf,hu⟩ := h 0
  obtain ⟨g,hg,hl⟩ := h 1
  refine ⟨_,_,hu.functional (hu.pair hl) Inv.inv,hl,fun j => ?_⟩
  rw [mul_assoc,marked,active]
  by_cases hj : t j = 0
  · rw [ite_eq_right (not_not.mpr hj),(hf j).mpr hj]
    simp
  · rw [ite_eq_left hj]
    exact inv_mul_cancel₀ (mul_ne_zero (mt (hf j).mp hj) (mt (hg j).mp hj))

theorem Trigger.balanced (h : Trigger t w) : Balanced (active t) w := by
  obtain ⟨a,b,hu,hl,he⟩ := h.normalized
  exact Kills.cong (hu.pair hl) fun j => by simp only [he]

def residue (t : J → K) (B : J → Prop) (j : J) : K := (1 - 2 * t j ^ 2) * marked B j

theorem Trigger.project (h : Trigger t (switched t *ᵥ v)) (hv : Balanced B v) :
    Weight (switched t *ᵥ v) (residue t B) := by
  have hc := Kills.conjugate hv t
  have hd := h.balanced
  have ho := Kills.bracket hd (Kills.bracket hd hc)
  apply (hc.sub (ho.smul (4 : K)⁻¹)).cong
  intro j
  unfold residue
  by_cases hj : t j = 0
  · ext i k; fin_cases i <;> fin_cases k <;>
      simp [marked,active,hj,shock_zero,SparseFractions.diag]
  · have hm : marked (active t) j = (1 : K) := ite_eq_left hj
    rw [hm]
    generalize (marked B j : K) = d, t j = a
    ext i k; fin_cases i <;> fin_cases k <;> simp [SparseFractions.diag,shock] <;> ring

theorem Trigger.grow (h : Trigger t (switched t *ᵥ v)) (hv : Balanced B v) :
    Balanced (fun j => B j ∨ active t j) (switched t *ᵥ v) := by
  obtain ⟨a,b,hu,hl,he⟩ := h.normalized
  have hd := h.project hv
  have hi := (hu.mul hd).pair hl
  apply ((Kills.add h.balanced hd).sub hi).cong
  intro j
  dsimp only
  rw [mul_assoc,he]
  by_cases hj : t j = 0 <;> by_cases hb : B j <;>
    ext i k <;> fin_cases i <;> fin_cases k <;>
      simp [residue,active,marked,hj,hb,SparseFractions.diag]


end TruthMines.DyadicFractions
