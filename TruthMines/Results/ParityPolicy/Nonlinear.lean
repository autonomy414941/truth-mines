module

public import TruthMines.Results.ParityPolicy.ANF
public import TruthMines.Results.AlternatingRank.XorRank

/-! A nonlinear term in the support forces at least one bit of log-rank.
This lets the high-degree branch use all bits without computing any tables. -/

@[expose] public section

open Matrix TruthMines.AlternatingRank

namespace TruthMines.ParityPolicy

noncomputable section

variable {ι : Type} [DecidableEq ι]

private def corner (f : Bits ι → Bit) (x y : Bits ι) :=
  f 0 + f (x+y) + (f y + f x)

omit [DecidableEq ι] in
private theorem corner_zero {s : Finset ι} (h : s.card ≤ 1) (x y : Bits ι) :
    corner (monomial s) x y = 0 := by
  have he := congrFun (monomial_degree s 1 h [x,y] rfl) 0
  simp only [diff,delta,zero_add,Pi.zero_apply] at he
  rw [corner,← he]
  ac_rfl

private theorem corner_one {A : ANF ι} (h : 1 < maxDegree A) :
    ∃ x y, corner (anf A) x y = 1 := by
  let B := A.filter (fun t => 1 < t.card)
  have hn : B.Nonempty := by
    by_contra hb
    apply h.not_ge
    exact Finset.sup_le fun s hs => le_of_not_gt fun h' => hb ⟨s,Finset.mem_filter.mpr ⟨hs,h'⟩⟩
  obtain ⟨s,hs,hm⟩ := B.exists_min_image Finset.card hn
  obtain ⟨hsa,hc⟩ := Finset.mem_filter.mp hs
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hc
  let x : Bits ι := Pi.single i 1
  let y : Bits ι := fun k => if k ∈ s ∧ k ≠ i then 1 else 0
  have hv : corner (monomial s) x y = 1 := by
    have hz : monomial s 0 = 0 := Finset.prod_eq_zero hi rfl
    have hx : monomial s x = 0 := Finset.prod_eq_zero hj (by simp [x,hij.symm])
    have hy : monomial s y = 0 := Finset.prod_eq_zero hi (by simp [y])
    rw [corner,hz,hx,hy,zero_add,zero_add,add_zero]
    apply Finset.prod_eq_one
    intro k hk
    by_cases hki : k = i
    · subst k; simp [x,y]
    · simp [x,y,hki,hk]
  have hw (t : Finset ι) (ht : t ∈ A) (hn : t ≠ s) : corner (monomial t) x y = 0 := by
    by_cases hc' : t.card ≤ 1
    · exact corner_zero hc' x y
    have hmin := hm t (Finset.mem_filter.mpr ⟨ht,lt_of_not_ge hc'⟩)
    have hnot : ¬ t ⊆ s := fun hsub => hn (Finset.eq_of_subset_of_card_le hsub hmin)
    obtain ⟨k,hk,hks⟩ := Finset.not_subset.mp hnot
    have hki : k ≠ i := fun e => hks (e.symm ▸ hi)
    have hz : monomial t 0 = 0 := Finset.prod_eq_zero hk rfl
    have hx : monomial t x = 0 := Finset.prod_eq_zero hk (by simp [x,hki])
    have hy : monomial t y = 0 := Finset.prod_eq_zero hk (by simp [y,hks])
    have hxy : monomial t (x+y) = 0 := Finset.prod_eq_zero hk (by simp [x,y,hki,hks])
    simp [corner,hz,hx,hy,hxy]
  refine ⟨x,y,?_⟩
  have he : corner (anf A) x y = ∑ t ∈ A, corner (monomial t) x y := by
    simp only [corner,anf,Finset.sum_add_distrib]
  rw [he,Finset.sum_eq_single_of_mem s hsa hw,hv]

theorem nonlinear_rank [Fintype ι] {A : ANF ι} (h : 1 < maxDegree A) :
    2 ≤ (xorTable (anf A)).rank := by
  obtain ⟨x,y,hc⟩ := corner_one h
  let f := anf A
  refine ((xorTable f).le_rank_iff_minor 2).mpr ⟨![0,x],![0,y],?_⟩
  rw [Matrix.det_fin_two,sub_ne_zero]
  change signBit (f (0+0)) * signBit (f (x+y)) ≠ signBit (f (0+y)) * signBit (f (x+0))
  rw [zero_add,zero_add,add_zero,← sign_add,← sign_add]
  intro he
  have ha := congrArg signBit hc
  change signBit (f 0 + f (x+y) + (f y + f x)) = _ at ha
  rw [sign_add,he,sign_mul_self] at ha
  norm_num [signBit] at ha

end

end TruthMines.ParityPolicy
