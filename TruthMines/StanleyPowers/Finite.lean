module

public import TruthMines.StanleyPowers.Powers
public import TruthMines.AnalyticSpread.Spaces

/-!
# Existence of finite decompositions on both sides

Membership in the m-th power is preserved by clamping all exponents
at 2m. Each fiber of this operation is a Stanley space.
-/

@[expose] public section

namespace TruthMines.StanleyPowers

open Finset StanleyIdeal StanleyDeficit

variable {W : Type} [Fintype W]

def clamp (M : ℕ) (x : W → ℕ) : W → ℕ := fun i => min (x i) M

private def box (M : ℕ) (v : W → ℕ) : Space W :=
  ⟨v, univ.filter (fun i => v i = M)⟩

private theorem covers {v : W → ℕ} {M : ℕ} (h : ∀ i, v i ≤ M) (x : W → ℕ) :
    (box M v).contains x ↔ clamp M x = v := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  have := h i
  simp only [box, clamp, mem_filter, mem_univ, true_and]
  omega

theorem finite_spaces {L : Set (W → ℕ)} {M : ℕ} (h : ∀ x, clamp M x ∈ L ↔ x ∈ L) :
    ∃ P, AnalyticSpread.Decomposes L P := by
  classical
  let S := {v : W → ℕ | ∀ i, v i ≤ M} ∩ L
  have hf : S.Finite := (AnalyticSpread.finite_box M).inter_of_left _
  let P := hf.toFinset.image (box M)
  have he (p) : p ∈ P ↔ ∃ v ∈ S, box M v = p := by simp [P]
  refine ⟨P, ?_, ?_⟩
  · intro p hp x hx
    obtain ⟨v, hv, rfl⟩ := (he p).mp hp
    exact (h x).mp (((covers hv.1 x).mp hx).symm ▸ hv.2)
  intro x hx
  have hm : clamp M x ∈ S := ⟨fun _ => min_le_right _ _, (h x).mpr hx⟩
  refine ⟨_, ⟨(he _).mpr ⟨_, hm, rfl⟩, (covers hm.1 x).mpr rfl⟩, ?_⟩
  rintro p ⟨hp, ht⟩
  obtain ⟨v, hv, rfl⟩ := (he p).mp hp
  exact congrArg (box M) ((covers hv.1 x).mp ht).symm

theorem clamp_power {D : Set (Finset W)} (hd : Up D) {m : ℕ} (hm : 0 < m)
    (z : Vars W → ℕ) :
    clamp (2 * m) z ∈ ordinary (stairs D) m ↔ z ∈ ordinary (stairs D) m := by
  rw [← repack z]
  generalize z (.inr false) = a
  generalize z (.inr true) = b
  generalize (fun i => z (.inl i)) = x
  have he : clamp (2 * m) (pack x a b) =
      pack (clamp (2 * m) x) (min a (2 * m)) (min b (2 * m)) := by
    funext j
    rcases j with i | (_ | _) <;> rfl
  have hs : supp (clamp (2 * m) x) = supp x := by
    ext i
    simp [clamp, hm]
  rw [he, power_iff hd, power_iff hd, hs]
  apply or_congr _ (and_congr_left' _)
  · omega
  omega

end TruthMines.StanleyPowers
