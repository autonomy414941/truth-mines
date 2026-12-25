module

public import TruthMines.Results.MultilinearStrength.Atoms

/-! A sum of partition products gives a cover costing at most the
number of products. This includes arbitrary mixtures of the seven cuts. -/

@[expose] public section

namespace TruthMines.Results.MultilinearStrength
open Module LinearMap Finset
noncomputable section

variable {K I A : Type} [Field K] [Fintype I]

theorem Budget.add {B : Budget I K} {F G : Quad I K} (h : B.Covers F) (hg : Atom G) :
    ∃ B' : Budget I K, B'.cost ≤ B.cost + 1 ∧ B'.Covers (F + G) := by
  have pair_case : (∃ Q : Pairs I K, Q.count = B.P.count + 1 ∧
      ∀ x y z w, Q.val x y z w = B.P.val x y z w + G x y z w) →
      ∃ B' : Budget I K, B'.cost ≤ B.cost + 1 ∧ B'.Covers (F + G) := by
    rintro ⟨Q,hq,he⟩
    refine ⟨{B with P := Q},by simp [cost,hq,add_assoc],?_⟩
    intro x hx y hy z hz w hw
    exact (congrArg (· + G x y z w) (h x hx y hy z hz w hw)).trans (he _ _ _ _).symm
  cases hg with
  | x l he =>
    obtain ⟨X,hx,hl,hc⟩ := cut B.X l
    refine ⟨{B with X := X},by simp only [cost]; omega,?_⟩
    intro x ha y hb z hd w hf
    change F x y z w + G x y z w = _
    rw [he _ _ _ _ (hl _ ha),add_zero]
    exact h _ (hx ha) _ hb _ hd _ hf
  | y l he =>
    obtain ⟨Y,hy,hl,hc⟩ := cut B.Y l
    refine ⟨{B with Y := Y},by simp only [cost]; omega,?_⟩
    intro x ha y hb z hd w hf
    change F x y z w + G x y z w = _
    rw [he _ _ _ _ (hl _ hb),add_zero]
    exact h _ ha _ (hy hb) _ hd _ hf
  | z l he =>
    obtain ⟨Z,hz,hl,hc⟩ := cut B.Z l
    refine ⟨{B with Z := Z},by simp only [cost]; omega,?_⟩
    intro x ha y hb z hd w hf
    change F x y z w + G x y z w = _
    rw [he _ _ _ _ (hl _ hd),add_zero]
    exact h _ ha _ hb _ (hz hd) _ hf
  | w l he =>
    obtain ⟨U,hu,hl,hc⟩ := cut B.U l
    refine ⟨{B with U := U},by simp only [cost]; omega,?_⟩
    intro x ha y hb z hd w hf
    change F x y z w + G x y z w = _
    rw [he _ _ _ _ (hl _ hf),add_zero]
    exact h _ ha _ hb _ hd _ (hu hf)
  | xy a b he => exact pair_case (B.P.append a b G (.inl he))
  | xz a b he => exact pair_case (B.P.append a b G (.inr (.inl he)))
  | xw a b he => exact pair_case (B.P.append a b G (.inr (.inr he)))

theorem budget_sum (s : Finset A) (F : A → Quad I K) (h : ∀ i, Atom (F i)) :
    ∃ B : Budget I K, B.cost ≤ s.card ∧ B.Covers (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let P : Pairs I K := ⟨0,0,0,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0⟩
    refine ⟨⟨⊤,⊤,⊤,⊤,P⟩,?_,?_⟩
    · simp [Budget.cost,P,Pairs.count,codim,space_dim]
    intro x _ y _ z _ w _
    simp [P,Pairs.val]
  | @insert i s hi ih =>
    obtain ⟨B,hc,hB⟩ := ih
    obtain ⟨C,hd,hC⟩ := Budget.add hB (h i)
    rw [sum_insert hi,add_comm,card_insert_of_notMem hi]
    exact ⟨C,by omega,hC⟩

theorem atom_lower [Infinite K] [NeZero (2 : K)] [Fintype A]
    (F : A → Quad I K) (h : ∀ i, Atom (F i)) (he : tensor = ∑ i, F i) :
    25 * Fintype.card I ≤ 4 * Fintype.card A := by
  obtain ⟨B,hc,hB⟩ := budget_sum univ F h
  rw [← he] at hB
  rw [card_univ] at hc
  let C : Cover I K := ⟨B.P,B.X,B.Y,B.Z,B.U,hB⟩
  have h₁ := C.bound
  have hh : C.cost = B.cost := by simp [C,Cover.cost,Budget.cost,Pairs.count,add_assoc]
  rw [hh] at h₁
  omega

end
end TruthMines.Results.MultilinearStrength
