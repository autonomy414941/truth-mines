module

public import TruthMines.Results.AlternatingRank.Gram

/-! On binary vectors the extended top tensor is exactly the iterated
difference. In degree two this gives the polar matrix of the phase. -/

@[expose] public section

open Matrix

namespace TruthMines.AlternatingRank

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem deriv_delta (u v : Bits ι) (f : Bits ι → Bit) :
    deriv u (delta v f) = delta v (deriv u f) := by
  funext x
  simp only [deriv, delta, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add, add_right_comm x (Pi.single i 1) v, add_add_add_comm]

theorem apply_delta (l : List (Bits ι)) (v : Bits ι) (f : Bits ι → Bit) :
    applyList l (delta v f) = delta v (applyList l f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [applyList, ih, deriv_delta, applyList]

theorem diff_deriv (l : List (Bits ι)) (u : Bits ι) (f : Bits ι → Bit) :
    diff l (deriv u f) = deriv u (diff l f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [diff, ih, ← deriv_delta, diff]

theorem Degree.deriv_le {d : ℕ} {f : Bits ι → Bit} (h : Degree f (d+1))
    (u : Bits ι) : Degree (deriv u f) d := by
  intro l hl
  rw [diff_deriv]
  funext x
  apply Finset.sum_eq_zero
  intro i _
  have hz : AlternatingRank.delta (Pi.single i 1) (AlternatingRank.diff l f) = 0 := h (Pi.single i 1 :: l) (by simp [hl])
  exact mul_eq_zero_of_right _ (congrFun hz x)

theorem Degree.applied {d : ℕ} {f : Bits ι → Bit} (l : List (Bits ι))
    (h : Degree f (d+l.length)) : Degree (applyList l f) d := by
  induction l generalizing d with
  | nil => exact h
  | cons a l ih =>
    rw [applyList]
    refine Degree.deriv_le (ih ?_) a
    simpa [add_assoc, add_comm 1] using h

theorem affine_deriv {f : Bits ι → Bit} (h : Degree f 1) (u : Bits ι) :
    deriv u f = delta u f := by
  funext x
  let L : Bits ι →ₗ[Bit] Bit :=
    { toFun := fun a => delta a f x
      map_add' := affine_delta_add h x
      map_smul' := fun t a => affine_delta_smul f x a t }
  have he : ∑ i, u i • (Pi.single i 1 : Bits ι) = u := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hh := congrArg L he
  rw [map_sum] at hh
  simp only [map_smul] at hh
  exact hh

theorem top_eq (l : List (Bits ι)) (f : Bits ι → Bit) (h : Degree f l.length) :
    applyList l f = diff l f := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    have h' : Degree f (l.length+1) := h
    have hg : Degree (applyList l f) 1 :=
      Degree.applied l (by rw [add_comm]; exact h')
    rw [applyList, affine_deriv hg, ← apply_delta, ih _ (h'.delta a), diff_delta, diff]

theorem polar_eq (f : Bits ι → Bit) (l : List (Bits ι)) (h : Degree f (l.length+2))
    (x y : Bits ι) :
    x ⬝ᵥ gram f l *ᵥ y = diff l f (x+y) + diff l f x + (diff l f y + diff l f 0) := by
  rw [gram_pair, top_eq _ _ h, diff, diff]
  simp [delta]

end TruthMines.AlternatingRank
