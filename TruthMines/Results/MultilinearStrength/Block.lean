module

public import TruthMines.Results.MultilinearStrength.Kernels

/-! Local tradeoff between the dimensions available in two slots and
the matrix rank of the resulting contraction in the other two. -/

@[expose] public section

namespace TruthMines.Results.MultilinearStrength
open Module LinearMap TruthMines.Core.Algebra.PolynomialStrength
noncomputable section

variable {K : Type} [Field K]

def action (x y : V K) : V K →ₗ[K] V K :=
  (skew (first x y)).prodMap (skew (second x y))

theorem block_eval (x y z w : V K) : block x y z w =
    dot (action x y z).1 w.1 + dot (action x y z).2 w.2 := by
  change _ = dot (skew (first x y) z.1) _ + dot (skew (second x y) z.2) _
  rw [skew_spec,skew_spec]
  rfl

theorem action_four {x y : V K} (h : first x y ≠ 0) (h' : second x y ≠ 0) :
    4 ≤ finrank K (range (action x y)) := by
  rw [action,range_prodMap,prod_dim]
  exact Nat.add_le_add (skew_two _ h) (skew_two _ h')

theorem action_eight {x y : V K} (h : pf (first x y) ≠ 0) :
    8 = finrank K (range (action x y)) := by
  have he : pf (first x y) + pf (second x y) = 0 := cancellation x y
  have hn : pf (second x y) ≠ 0 := fun hh => h (by simpa [hh] using he)
  rw [action,range_prodMap,prod_dim,skew_full _ h,skew_full _ hn]

theorem large_dot (X : Submodule K (V K)) (h : 5 ≤ finrank K X) :
    ∃ x ∈ X, dot x.1 x.2 ≠ 0 := by
  by_contra! hz
  have hh : finrank K X + finrank K X ≤ 2 * Fintype.card (Fin 4) := by
    refine orthogonal_bound X X fun x hx y hy => ?_
    have he : dot (x + y).1 (x + y).2 = dot x.1 x.2 + dot y.1 y.2 + pair _ _ x y := by
      simp [dot,pair,Fin.sum_univ_succ]
      ring
    rw [hz _ (X.add_mem hx hy),hz _ hx,hz _ hy,zero_add,zero_add] at he
    exact he.symm
  rw [Fintype.card_fin] at hh
  omega

theorem large_pf (Y : Submodule K (V K)) (x : V K) (hx : dot x.1 x.2 ≠ 0)
    (hy : 6 ≤ finrank K Y) : ∃ y ∈ Y, pf (first x y) ≠ 0 := by
  let Z := Y.map (first x)
  by_contra! hz
  have he (v) (hv : v ∈ Z) : pf v = 0 := by
    obtain ⟨y,hh,rfl⟩ := hv
    exact hz _ hh
  have hh : finrank K Z + finrank K Z ≤ 2 * Fintype.card (Fin 3) := by
    refine orthogonal_bound Z Z fun v hv w hw => ?_
    have h := pf_polar v w
    rw [he _ (Z.add_mem hv hw),he _ hv,he _ hw,zero_add,zero_add] at h
    exact h.symm
  rw [Fintype.card_fin] at hh
  have hr := map_dim (first x) Y
  have hd := (small_kernel x hx).1
  unfold Z at hh
  omega

structure Ready (X : Submodule K (V K)) (x : V K) : Prop where
  active : 0 < finrank K X → x ≠ 0
  regular : 5 ≤ finrank K X → dot x.1 x.2 ≠ 0

structure Tested (x : V K) (Y : Submodule K (V K)) (y : V K) : Prop where
  fst : (∃ v ∈ Y, first x v ≠ 0) → first x y ≠ 0
  snd : (∃ v ∈ Y, second x v ≠ 0) → second x y ≠ 0
  pfaffian : (∃ v ∈ Y, pf (first x v) ≠ 0) → pf (first x y) ≠ 0

private theorem detected (f : V K →ₗ[K] W K) (Y : Submodule K (V K))
    (h : finrank K (ker f) < finrank K Y) : ∃ v ∈ Y, f v ≠ 0 := by
  by_contra! hh
  exact h.not_ge (Submodule.finrank_mono (show Y ≤ ker f from fun v hv => hh v hv))

theorem local_bound {X Y : Submodule K (V K)} {x y : V K}
    (hx : Ready X x) (hy : Tested x Y y) :
    3 * finrank K X + 4 * finrank K Y ≤ 32 + 3 * finrank K (range (action x y)) := by
  have hm := X.finrank_le
  have hn := Y.finrank_le
  rw [block_dim] at hm hn
  by_cases hg : 5 ≤ finrank K X
  · have hd := hx.regular hg
    by_cases h : 6 ≤ finrank K Y
    · have := action_eight (hy.pfaffian (large_pf Y x hd h))
      omega
    by_cases he : 3 ≤ finrank K Y
    · obtain ⟨ha,hb⟩ := small_kernel x hd
      have := action_four (hy.fst (detected _ Y (by omega))) (hy.snd (detected _ Y (by omega)))
      omega
    omega
  by_cases hp : 0 < finrank K X ∧ 6 ≤ finrank K Y
  · obtain ⟨ha,hb⟩ := nonzero_kernel x (hx.active hp.1)
    have := action_four (hy.fst (detected _ Y (by omega))) (hy.snd (detected _ Y (by omega)))
    omega
  omega

end
end TruthMines.Results.MultilinearStrength
