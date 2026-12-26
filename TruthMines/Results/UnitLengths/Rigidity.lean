module

public import TruthMines.Results.UnitLengths.Centroid
public import TruthMines.Results.UnitLengths.SmallOrbit
public import TruthMines.Results.UnitLengths.Orthogonal
public import TruthMines.Results.UnitLengths.Degrees

/-!
# Recognition from a single rational matrix coefficient

An orbit of a vector with zero sum has a positive diagonal in the
autocorrelation matrix. In the doubly transitive case this matrix
must have just two levels. In the affine case one nonconstant column
of the cross-correlation matrix is enough.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UnitLengths
open MulAction

variable {G X Y : Type*} [Group G] [Fintype G] [Fintype X] [Fintype Y]
    [MulAction G X] [MulAction G Y] [IsPretransitive G X] [IsPretransitive G Y]

lemma varies {u : X → ℚ} (hs : ∑ x, u x = 0) {a : X} (ha : u a ≠ 0) :
    ∃ b c, u b ≠ u c := by
  have : Nonempty X := ⟨a⟩
  by_contra! h
  have hc : u = fun _ => u a := funext fun i => h i a
  rw [hc,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) ha hs

lemma equal_stabilizers (hc : Fintype.card X = Fintype.card Y) (x : X) (y : Y)
    (h : stabilizer G x ≤ stabilizer G y) : stabilizer G x = stabilizer G y := by
  classical
  have hxy := (orbit_count G x).trans (orbit_count G y).symm
  have : Nonempty Y := ⟨y⟩
  rw [hc] at hxy
  apply Subgroup.eq_of_le_of_card_ge h
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact (Nat.eq_of_mul_eq_mul_left Fintype.card_pos hxy).ge

omit [IsPretransitive G Y] in
lemma Two.normalize [DecidableEq X] (h : Two G X) (hc : Fintype.card X = Fintype.card Y)
    (u : X → ℚ) (v : Y → ℚ) (hu : ∑ i, u i = 0) (hv : ∑ j, v j = 0)
    (he : ∀ g : G, u ⬝ᵥ (fun i => u (g • i)) = v ⬝ᵥ (fun j => v (g • j)))
    (x z : X) (hx : u x ≠ 0) (hxz : x ≠ z) : Nonempty (Transport G X Y) := by
  let A := corr G u u
  let b := A x z
  let t := A x x - b
  have hx' : A x = UnitLengths.peak x t b := h.peak x z hxz _ fun g hg i => by
    simpa only [mem_stabilizer_iff.mp hg] using corr_move G u u g x i
  have hs : t + Fintype.card X * b = 0 := by
    rw [← sum_peak x t b, ← hx']
    exact corr_mass G u u hu x
  have ht : t ≠ 0 := by
    have : Nonempty X := ⟨x⟩
    intro ht
    rw [ht,zero_add] at hs
    have hb := (mul_eq_zero.mp hs).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    exact (corr_pos G u hx).ne' ((sub_eq_zero.mp ht).trans hb)
  have heq (i : X) : A i = UnitLengths.peak i t b := by
    obtain ⟨g,rfl⟩ := exists_smul_eq G x i
    refine funext fun j => ?_
    obtain ⟨k,rfl⟩ := (toPerm g).surjective j
    exact (corr_move G u u g x k).trans
      ((congrFun hx' k).trans (congrFun (peak_reindex (toPerm g) x t b) k).symm)
  refine normalized_rows hc (corr G u v) (corr_mass G u v hv) (corr_move G u v) ht hs
    (fun i j => ?_)
  rw [← heq,← heq]
  exact corr_gram G u v he i j

/-- Transitive actions of prime degree sharing a nonzero
rational matrix coefficient of centered vectors are isomorphic. -/
theorem rigidity {p : ℕ} [hp : Fact p.Prime] (hX : Fintype.card X = p)
    (hyprime : (Fintype.card Y).Prime) (u : X → ℚ) (v : Y → ℚ)
    (hu : ∑ i, u i = 0) (hv : ∑ j, v j = 0) (hne : ∃ x, u x ≠ 0)
    (he : ∀ g : G, u ⬝ᵥ (fun i => u (g • i)) = v ⬝ᵥ (fun j => v (g • j))) :
    ∃ x : X, ∃ y : Y, stabilizer G x = stabilizer G y := by
  classical
  obtain ⟨x,hx⟩ := hne
  have hn : ∃ y, corr G u v x y ≠ 0 := by
    have hp : 0 < corr G u v x ⬝ᵥ corr G u v x := by
      rw [corr_gram G u v he]
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg _)
        ⟨x,Finset.mem_univ _,mul_self_pos.mpr (corr_pos G u hx).ne'⟩
    by_contra! h
    simp [dotProduct,h] at hp
  obtain ⟨y,hy⟩ := hn
  obtain ⟨j,k,hjk⟩ := varies (corr_mass G u v hv x) hy
  have hc := (prime_degrees (hX.symm ▸ hp.out) hyprime (corr G u v) (corr_move G u v) x j k hjk).symm
  have hY := hc.symm.trans hX
  by_cases h : Two G X
  · have : Nonempty X := ⟨x⟩
    have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hX]; exact hp.out.one_lt)
    obtain ⟨z,hz⟩ := exists_ne x
    obtain ⟨T⟩ := h.normalize hc u v hu hv he x z hx hz.symm
    obtain ⟨w,hw⟩ := h.fixed hX hY T x z hz.symm _ ⟨j,k,hjk⟩
      (fun g hg i => by simpa only [mem_stabilizer_iff.mp hg] using corr_move G u v g x i)
    exact ⟨x,w,equal_stabilizers hc x w hw⟩
  · rw [corr_swap] at hy
    obtain ⟨w,hw⟩ := fixed_of_invariant hX h (stabilizer G y) _
      (varies (corr_mass G v u hu y) hy)
      (fun g hg i => by simpa only [mem_stabilizer_iff.mp hg] using corr_move G v u g y i)
    exact ⟨w,y,(equal_stabilizers hc.symm y w hw).symm⟩

end TruthMines.Results.UnitLengths
