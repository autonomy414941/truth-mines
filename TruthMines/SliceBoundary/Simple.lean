import TruthMines.SliceBoundary.Expansion

/-! A simple extension costs at most three in slice rank, without a
separability or field-size hypothesis. -/

open Module Finset TruthMines.InseparableSlice

namespace TruthMines.SliceBoundary

noncomputable section

variable {ι : Type} [Fintype ι] {K E : Type} [Field K] [Field E] [Algebra K E] {m : ℕ}

theorem top_term (P : PowerBasis K E) (hd : 3*(m-1) < P.dim) (T : Table ι K)
    (p q r : Blocks ι K m) (a b c : Fin m)
    (hp : ∀ i, a < i → p i = 0) (hq : ∀ j, b < j → q j = 0)
    (hr : ∀ k, c < k → r k = 0)
    (h : form (changeField T) (ev P.gen m p) (ev P.gen m q) (ev P.gen m r) = 0) :
    form T (p a) (q b) (r c) = 0 := by
  let d : Fin P.dim := ⟨a.val+b.val+c.val, by omega⟩
  let f := P.basis.coord d
  rw [expansion] at h
  have he := congrArg f h
  simp only [map_sum, map_smul, map_zero, smul_eq_mul] at he
  have ht (i j k : Fin m) :
      f (P.gen ^ (i.val+j.val+k.val)) = if i.val+j.val+k.val = d.val then 1 else 0 := by
    let l : Fin P.dim := ⟨i.val+j.val+k.val, by omega⟩
    change f (P.gen ^ l.val) = if l.val = d.val then 1 else 0
    rw [← P.basis_eq_pow l]
    simp only [f, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, Fin.ext_iff]
  have hs (i j k : Fin m) : form T (p i) (q j) (r k) *
      f (P.gen ^ (i.val+j.val+k.val)) =
      if i = a then if j = b then if k = c then form T (p a) (q b) (r c)
      else 0 else 0 else 0 := by
    rw [ht]
    by_cases hi : a < i
    · simp [hp i hi, ne_of_gt hi, form, contraction]
    by_cases hj : b < j
    · simp [hq j hj, ne_of_gt hj, form]
    by_cases hk : c < k
    · simp [hr k hk, ne_of_gt hk, form]
    by_cases h0 : i.val+j.val+k.val = d.val
    · change i.val+j.val+k.val = a.val+b.val+c.val at h0
      have ei : i = a := by omega
      have ej : j = b := by omega
      have ek : k = c := by omega
      simp [ei,ej,ek,d]
    rw [ite_eq_right h0, mul_zero]
    change i.val+j.val+k.val ≠ a.val+b.val+c.val at h0
    split_ifs <;> first | rfl | omega
  simp_rw [hs] at he
  simpa using he

theorem simple [FiniteDimensional K E] (P : PowerBasis K E) (T : Table ι K) :
    sliceRank T ≤ 3 * sliceRank (changeField T : Table ι E) := by
  classical
  let m := (P.dim+2)/3
  have hd0 := finrank_pos (R := K) (M := E)
  rw [P.finrank] at hd0
  have hm : 0 < m := by unfold m; omega
  have hd : finrank K E ≤ 3*m := by rw [P.finrank]; unfold m; omega
  have hh : 3*(m-1) < P.dim := by unfold m; omega
  let S : Table ι E := changeField T
  have hc : HasCover S (sliceRank S) := Nat.find_spec (cover_exists S)
  obtain ⟨U, V, W, hv, hs⟩ := hc
  obtain ⟨a, A, ha, hl⟩ := lift_space P.gen hm hd U
  obtain ⟨b, B, hb, hj⟩ := lift_space P.gen hm hd V
  obtain ⟨c, C, hcc, hk⟩ := lift_space P.gen hm hd W
  apply sliceRank_le
  refine ⟨A,B,C,?_,?_⟩
  · intro x hx y hy z hz
    obtain ⟨p,hp,rfl,ht⟩ := hl x hx
    obtain ⟨q,hq,rfl,hu⟩ := hj y hy
    obtain ⟨r,hr,rfl,hw⟩ := hk z hz
    exact top_term P hh T p q r a b c ht hu hw (hv _ hp _ hq _ hr)
  · change _ ≤ 3 * sliceRank S
    omega

end
end TruthMines.SliceBoundary
