module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.RectangleProbability
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.ConcatGlobalEvolution

/-! # Time-resolved encoder/decoder rectangles for the actual 9-ary layout

A representative physical wire is reused along several zero-child
descents. Its preactivation faults are assigned only to the nonzero child
that first activates that wire, and its other faults only to the active
encoder and decoder time intervals. Thus the regions are disjoint in
spacetime, though their sets of physical wires need not be disjoint.
-/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

/-- Local time window of the specific six-step encoder and reverse
sixteen-step decoder at the given frame level. Newly created nonzero-child
roots also own their preactivation idle period. -/
def frameOwnsTime (L j k t : ℕ) : Prop :=
  ((k ≠ 0 ∨ 1+6*j ≤ t) ∧ t < 1+6*(j+1)) ∨
  (6*L+4 + 16*(L-1-j) ≤ t ∧ t < 6*L+4 + 16*(L-1-j)+16)

theorem frameDepth_eq {L : ℕ} (j : Fin L) : j.1 + 1 + (L-j.1-1) = L := by
  have hj := j.2
  omega

/-- Real data coordinates of one internal frame in a fixed branch. -/
def frameDataRegion (D L : ℕ) (j : Fin L) (p : Fin (9^j.1)) :
    Finset (Fin D × Fin (9^L)) := by
  classical
  exact Finset.univ.filter fun loc =>
    ∃ k : Fin 9, loc.2 = shorStrideSubIdx (frameDepth_eq j) p k ∧
      frameOwnsTime L j.1 k.1 loc.1.1

theorem mem_frameDataRegion {D L : ℕ} {j : Fin L} {p : Fin (9^j.1)}
    {loc : Fin D × Fin (9^L)} :
    loc ∈ frameDataRegion D L j p ↔
      ∃ k : Fin 9, loc.2 = shorStrideSubIdx (frameDepth_eq j) p k ∧
        frameOwnsTime L j.1 k.1 loc.1.1 := by
  classical
  unfold frameDataRegion
  simp

theorem frameDataRegion_card_le {D L : ℕ} (j : Fin L) (p : Fin (9^j.1)) :
    (frameDataRegion D L j p).card ≤ 9*D := by
  classical
  let W := Finset.univ.image (shorStrideSubIdx (frameDepth_eq j) p)
  have hsub : frameDataRegion D L j p ⊆ (Finset.univ : Finset (Fin D)).product W := by
    intro loc hl
    obtain ⟨k,hk,_⟩ := mem_frameDataRegion.1 hl
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_image.2
      ⟨k,Finset.mem_univ _,hk.symm⟩⟩
  have hw : W.card ≤ 9 := by
    dsimp [W]
    exact Finset.card_image_le.trans (by simp)
  calc
    _ ≤ ((Finset.univ : Finset (Fin D)).product W).card := Finset.card_le_card hsub
    _ = D * W.card := by simp
    _ ≤ 9*D := by rw [Nat.mul_comm 9 D]; exact Nat.mul_le_mul_left D hw

/-- When a representative is reused at a deeper level, it can only be
the deeper frame's zero-child root. In particular its earlier idle
locations do not get allocated anew. -/
theorem shorStrideSubIdx_deeper_zero_child {L : ℕ} {j j' : Fin L}
    (h : j.1 < j'.1) {p : Fin (9^j.1)} {p' : Fin (9^j'.1)} {k k' : Fin 9}
    (he : shorStrideSubIdx (frameDepth_eq j) p k =
      shorStrideSubIdx (frameDepth_eq j') p' k') : k' = 0 := by
  have H := congrArg Fin.val he
  change (9*p.1+k.1)*9^(L-j.1-1) = (9*p'.1+k'.1)*9^(L-j'.1-1) at H
  have hL := j'.2
  have hs : L-j.1-1 = (j'.1-j.1)+(L-j'.1-1) := by omega
  rw [hs, Nat.pow_add, ← Nat.mul_assoc] at H
  have hp : 0 < 9^(L-j'.1-1) := by positivity
  have H' := Nat.eq_of_mul_eq_mul_right hp H
  have hz : j'.1-j.1 = (j'.1-j.1-1)+1 := by omega
  rw [hz, Nat.pow_succ, ← Nat.mul_assoc] at H'
  have Hmod := congrArg (fun x : ℕ => x % 9) H'
  have hk' := k'.2
  simp [Nat.add_mod, Nat.mod_eq_of_lt hk'] at Hmod
  exact Fin.ext (by omega)

private theorem frameOwnsTime_disjoint_deeper {L j j' k t : ℕ}
    (hj : j<j') (hj' : j'<L)
    (h₁ : frameOwnsTime L j k t) (h₂ : frameOwnsTime L j' 0 t) : False := by
  unfold frameOwnsTime at h₁ h₂
  simp only [ne_eq, not_true_eq_false, false_or] at h₂
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> omega

theorem frameDataRegion_disjoint_levels {D L : ℕ} {j j' : Fin L}
    (h : j.1 < j'.1) (p : Fin (9^j.1)) (p' : Fin (9^j'.1)) :
    Disjoint (frameDataRegion D L j p) (frameDataRegion D L j' p') := by
  apply Finset.disjoint_left.mpr
  intro loc hl hr
  obtain ⟨k,hk,hkt⟩ := mem_frameDataRegion.1 hl
  obtain ⟨k',hk',hkt'⟩ := mem_frameDataRegion.1 hr
  have he := hk.symm.trans hk'
  have hzero := shorStrideSubIdx_deeper_zero_child h he
  subst k'
  exact frameOwnsTime_disjoint_deeper h j'.2 hkt hkt'

theorem frameDataRegion_disjoint_same_level {D L : ℕ} (j : Fin L)
    {p p' : Fin (9^j.1)} (h : p ≠ p') :
    Disjoint (frameDataRegion D L j p) (frameDataRegion D L j p') := by
  apply Finset.disjoint_left.mpr
  intro loc hl hr
  obtain ⟨k,hk,_⟩ := mem_frameDataRegion.1 hl
  obtain ⟨k',hk',_⟩ := mem_frameDataRegion.1 hr
  have he := injective_shorStrideSubIdx (frameDepth_eq j)
    (show Function.uncurry (shorStrideSubIdx (frameDepth_eq j)) (p,k) =
      Function.uncurry (shorStrideSubIdx (frameDepth_eq j)) (p',k') from hk.symm.trans hk')
  exact h (Prod.mk.inj he).1

/-- Put the actual frame region into the global ABN spacetime register. -/
def frameGlobalRegion {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (br : Fin (3^L)) (j : Fin L) (p : Fin (9^j.1)) :
    Finset (Fin D × Fin (2^D)) :=
  (frameDataRegion D L j p).image fun loc =>
    (loc.1, ftConcatDataWire hqD b (finProdFinEquiv (br,loc.2)))

theorem frameGlobalRegion_card_le {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (br : Fin (3^L)) (j : Fin L) (p : Fin (9^j.1)) :
    (frameGlobalRegion hqD b br j p).card ≤ 9*D :=
  Finset.card_image_le.trans (frameDataRegion_card_le j p)

theorem frameGlobalRegion_disjoint_of_local {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (br : Fin (3^L))
    {j j' : Fin L} {p : Fin (9^j.1)} {p' : Fin (9^j'.1)}
    (h : Disjoint (frameDataRegion D L j p) (frameDataRegion D L j' p')) :
    Disjoint (frameGlobalRegion hqD b br j p) (frameGlobalRegion hqD b br j' p') := by
  unfold frameGlobalRegion
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨u,hu,hu'⟩ := Finset.mem_image.1 hx
  obtain ⟨v,hv,hv'⟩ := Finset.mem_image.1 hy
  have he := Prod.mk.inj (hu'.trans hv'.symm)
  have hw := injective_uncurry_ftConcatDataWire hqD
    (show Function.uncurry (ftConcatDataWire hqD) (b, finProdFinEquiv (br,u.2)) =
      Function.uncurry (ftConcatDataWire hqD) (b, finProdFinEquiv (br,v.2)) from he.2)
  have hi := (Prod.mk.inj (finProdFinEquiv.injective (Prod.mk.inj hw).2)).2
  have huv : u = v := Prod.ext he.1 hi
  exact (Finset.disjoint_left.mp h) hu (huv ▸ hv)

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
