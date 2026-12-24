module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Differences

/-!
# Absence of persistent rational perpendicular classes

The local system is tested using all four generators, including
the tilted reflection. The proof works on the rational eight-space,
with either of its two polarizations.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


structure Stable (W : Submodule ℚ RatEight) : Prop where
  g₁ : ∀ v ∈ W, move axis1 v ∈ W
  g₂ : ∀ v ∈ W, move axis2 v ∈ W
  g₃ : ∀ v ∈ W, move axis3 v ∈ W
  g₄ : ∀ v ∈ W, move axis4 v ∈ W

namespace Stable

variable {W : Submodule ℚ RatEight} (h : Stable W)
include h

theorem p {v : RatEight} (hv : v ∈ W) : difference axis1 v ∈ W :=
  W.sub_mem hv (h.g₁ v hv)

theorem r {v : RatEight} (hv : v ∈ W) : difference axis2 v ∈ W :=
  W.sub_mem hv (h.g₂ v hv)

theorem s {v : RatEight} (hv : v ∈ W) : difference axis3 v ∈ W :=
  W.sub_mem hv (h.g₃ v hv)

theorem t {v : RatEight} (hv : v ∈ W) : difference axis4 v ∈ W :=
  W.sub_mem hv (h.g₄ v hv)

set_option maxHeartbeats 550000 in
theorem first (hW : W ≠ ⊥) : ∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ pLine x y ∈ W := by
  by_contra! bad
  have hz {v : RatEight} (hv : v ∈ W) :
      difference axis1 v 0 = 0 ∧ difference axis1 v 1 = 0 := by
    have hp := h.p hv
    rw [pMove] at hp ⊢
    have z (x y : ℚ) (hxy : pLine x y ∈ W) : x = 0 ∧ y = 0 := by
      by_contra! hh
      by_cases hx : x = 0
      · exact bad x y (Or.inr (hh hx)) hxy
      · exact bad x y (Or.inl hx) hxy
    exact z _ _ hp
  apply hW
  apply eq_bot_iff.mpr
  intro v hv
  have ha := hz hv
  have hb := hz (h.r hv)
  have hc := hz (h.s hv)
  have hd := hz (h.t hv)
  simp [pMove,rMove,sMove,tMove,pLine,rLine,sLine,tLine] at ha hb hc hd
  change v = 0
  funext i
  fin_cases i <;> simp <;> linarith only [ha,hb,hc,hd]

theorem full (hW : W ≠ ⊥) (a b : ℚ) : pLine a b ∈ W := by
  obtain ⟨x,y,hxy,hv⟩ := h.first hW
  have hp : pLine (5*x+7*y) (7*x+12*y) ∈ W := by
    have hr := h.p (h.r hv)
    rw [pMove,rMove] at hr
    convert hr using 1
    funext i
    fin_cases i <;> simp [pLine,rLine]
    ring
  let d := 7*(x^2+x*y-y^2)
  have hd : d ≠ 0 := mul_ne_zero (by norm_num) (independent x y hxy)
  let k := (a*(7*x+12*y)-b*(5*x+7*y))/d
  let l := (b*x-a*y)/d
  have e : pLine a b = k • pLine x y + l • pLine (5*x+7*y) (7*x+12*y) := by
    funext i
    fin_cases i <;> simp [pLine,k,l] <;> field_simp <;> unfold d <;> ring
  rw [e]
  exact W.add_mem (W.smul_mem k hv) (W.smul_mem l hp)

theorem irreducible : W = ⊥ ∨ W = ⊤ := by
  by_cases hW : W = ⊥
  · exact Or.inl hW
  right
  have hr (a b : ℚ) : rLine a b ∈ W := by
    have hv := h.r (h.full hW ((5*b-7*a)/11) ((5*a-2*b)/11))
    rw [rMove] at hv
    convert hv using 1
    funext i
    fin_cases i <;> simp [pLine,rLine] <;> ring
  have hs (a b : ℚ) : sLine a b ∈ W := by
    have hv := h.s (h.full hW ((b-a)/2) (a/2))
    rw [sMove] at hv
    convert hv using 1
    funext i
    fin_cases i <;> simp [pLine,sLine] <;> ring
  have ht (a b : ℚ) : tLine a b ∈ W := by
    have hv := h.t (h.full hW (b-a) a)
    rw [tMove] at hv
    convert hv using 1
    funext i
    fin_cases i <;> simp [pLine,tLine]
  apply eq_top_iff.mpr
  intro v _
  have e : v = pLine (v 0) (v 1) + rLine (v 2) (v 3) +
      sLine (v 4) (v 5) + tLine (v 6) (v 7) := by
    funext i
    fin_cases i <;> simp [pLine,rLine,sLine,tLine]
  rw [e]
  exact W.add_mem (W.add_mem (W.add_mem (h.full hW _ _) (hr _ _)) (hs _ _)) (ht _ _)

end Stable

end Bend

end

end TruthMines.ElevenTwist
