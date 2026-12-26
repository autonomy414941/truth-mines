module

public import TruthMines.Results.EDSStrongLogLinear.Quotients
public import TruthMines.Results.EDSStrongLogLinear.Routing
public import Mathlib.Data.Set.Finite.Lemmas

@[expose] public section



namespace TruthMines.Results.EDSStrongLogLinear.Routing

open TruthMines.Core.Automata
open TruthMines.Results.EDSStrongLogLinear.Quotients
open TruthMines.Results.EDSStrongLogLinear.ValueBudget

variable {P C I D A : Type*} (M : Model P C I D A)
  [Fintype P] [DecidableEq P] [DecidableEq C] [DecidableEq D] [Fintype I] [Fintype C]

def partAutomaton : Automaton C A := ⟨fun c a => M.cstep a c⟩

omit [Fintype P] [DecidableEq P] [DecidableEq C] [DecidableEq D] [Fintype I] [Fintype C] in
theorem part_run (w : List A) (x : P) :
    M.part (run M w x) = (partAutomaton M).eval (M.part x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    change M.part (run M w (M.step a x)) = (partAutomaton M).eval (M.cstep a (M.part x)) w
    rw [ih,M.coherent]

omit [DecidableEq P] [DecidableEq D] [Fintype I] [Fintype C] in
theorem cloud_nonempty (c : C) : (cloud M c).Nonempty := by
  obtain ⟨x,hx⟩ := M.covers c
  exact ⟨x,by simp [cloud,hx]⟩

omit [DecidableEq D] [Fintype I] [Fintype C] in
theorem img_nil (c : C) : img M c [] = cloud M c := by
  simp [img,run]

omit [DecidableEq P] [DecidableEq D] [Fintype I] in
theorem cloud_fibre_sum : ∑ c, (cloud M c).card = Fintype.card P := by
  have he := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset P) (Finset.univ : Finset C) M.part
  simpa [cloud] using he

omit [DecidableEq P] [DecidableEq D] [Fintype I] in
theorem cloud_debt : ∑ c, ((cloud M c).card - 1) = Fintype.card P - Fintype.card C := by
  have hc := cloud_fibre_sum M
  have hs : (∑ c, ((cloud M c).card - 1)) + Fintype.card C = ∑ c, (cloud M c).card := by
    calc
      _ = ∑ c, ((cloud M c).card - 1 + 1) := by simp [Finset.sum_add_distrib]
      _ = _ := Finset.sum_congr rfl (fun c _ => by
        have h := Finset.card_pos.mpr (cloud_nonempty M c)
        omega)
  omega

omit [DecidableEq D] [Fintype I] [Fintype C] in
theorem img_le_part (c : C) (w : List A) :
    img M c w ⊆ cloud M ((partAutomaton M).eval c w) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  have h : M.part x = c := (Finset.mem_filter.mp hx).2
  simp [cloud,part_run,h]

omit [DecidableEq P] [DecidableEq D] [Fintype I] [Fintype C] in
theorem disjoint_cloud {c d : C} (h : c ≠ d) : Disjoint (cloud M c) (cloud M d) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact h ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)

theorem direct_collapse (L : ℕ) (hn : Fintype.card P ≤ 2^L)
    (hconn : ∀ c x, x ∈ cloud M c → ∀ y, y ∈ cloud M c →
      Relation.ReflTransGen (Edge (M.read) (cloud M c)) x y)
    (hs : (partAutomaton M).IsStronglyConnected)
    (hreset : ∀ x : P, ∃ y w, run M w y = x ∧ ∀ j, trace M w j = none) (c₀ : C) :
    ∃ w, w.length ≤ 2*(Fintype.card P - Fintype.card C)*L ∧ (img M c₀ w).card = 1 := by
  classical
  let q := Fintype.card P - Fintype.card C
  have hq : ∑ c, ((cloud M c).card-1) = q := cloud_debt M
  have hr := short_return_with_budget M hreset hconn
  rw [hq] at hr
  by_cases hsing : ∃ d : C, (cloud M d).card = 1
  · obtain ⟨d,hd⟩ := hsing
    by_cases h₀ : (cloud M c₀).card=1
    · exact ⟨[],by simp,by simpa [img_nil] using h₀⟩
    · let Z := (Finset.univ : Finset C).filter (fun c => 1 < (cloud M c).card)
      have hZ : Z.card ≤ q := by
        have hle : (∑ c ∈ Z, 1) ≤ ∑ c ∈ Z, ((cloud M c).card-1) := by
          apply Finset.sum_le_sum
          intro c hc
          have ht := (Finset.mem_filter.mp hc).2
          omega
        have hsum : (∑ c ∈ Z, ((cloud M c).card-1)) ≤ ∑ c, ((cloud M c).card-1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Z) (fun _ _ _ => Nat.zero_le _)
        rw [hq] at hsum
        simpa using hle.trans hsum
      have hne' := Finset.card_pos.mpr (cloud_nonempty M c₀)
      have h₀Z : c₀ ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
      have hdZ : d ∉ Z := by simp [Z,hd]
      obtain ⟨w,hw,hout⟩ := steer_exit (partAutomaton M) hs Z h₀Z hdZ
      have hout' : ¬1 < (cloud M ((partAutomaton M).eval c₀ w)).card := by
        simpa [Z] using hout
      have hwim := Finset.card_le_card (img_le_part M c₀ w)
      have hpos := Finset.card_pos.mpr (nonempty_img M c₀ w)
      have hL : 0<L := by
        have hp := (Finset.card_le_univ (cloud M c₀)).trans hn
        by_contra! hz
        have hL0 : L=0 := by omega
        simp [hL0] at hp
        omega
      refine ⟨w,?_,by omega⟩
      change w.length ≤ 2*q*L
      calc
        _ ≤ q := hw.trans hZ
        _ ≤ (2*q)*1 := by omega
        _ ≤ _ := Nat.mul_le_mul_left _ hL
  · have hbig (c : C) : 2 ≤ (cloud M c).card := by
      have hp := Finset.card_pos.mpr (cloud_nonempty M c)
      have hf : (cloud M c).card ≠ 1 := fun h => hsing ⟨c,h⟩
      omega
    have hscloud : Fintype.card C ≤ q := by
      rw [← hq]
      have hp : (∑ _c : C, 1) ≤ ∑ c, ((cloud M c).card-1) := by
        apply Finset.sum_le_sum
        intro c _
        have hb := hbig c
        omega
      simpa using hp
    have steering (d : C) : ∃ w : List A, w.length ≤ Fintype.card C-1 ∧
        ∀ x, M.part x = c₀ → M.part (run M w x) = d := by
      obtain ⟨w,hw,he⟩ := steer_bounded (partAutomaton M) hs c₀ d
      exact ⟨w,hw,fun x hx => by rw [part_run,hx,he]⟩
    by_cases h1 : Fintype.card C ≤ 1
    · have hcpos : 0<Fintype.card C := Fintype.card_pos_iff.mpr ⟨c₀⟩
      have hh : Fintype.card C - 1 = 0 := by omega
      obtain ⟨w,hw,hf⟩ := float_with_steering M hr c₀ c₀ L
        (by rw [img_nil]; exact (Finset.card_le_univ _).trans hn) steering
      exact ⟨w,by simpa [hh] using hw,hf⟩
    · obtain ⟨c,_,hc⟩ := Set.exists_min_image (Set.univ : Set C) (fun j => (cloud M j).card)
          Set.finite_univ ⟨c₀,Set.mem_univ c₀⟩
      have : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨d,hd⟩ := exists_ne c
      have hsum : (cloud M c).card + (cloud M d).card ≤ Fintype.card P := by
        rw [← Finset.card_union_of_disjoint (disjoint_cloud M hd.symm)]
        exact Finset.card_le_univ _
      have hcs := hc d (Set.mem_univ d)
      have h2 : 2*(cloud M c).card ≤ 2^L := by omega
      have hL : 0<L := by
        by_contra! h
        have hL0 : L=0 := by omega
        simp [hL0] at h2
        have hp := hbig c
        omega
      obtain ⟨p,hp⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L≠0)
      have hsmall : (img M c []).card ≤ 2^p := by
        rw [img_nil]
        rw [hp,pow_succ] at h2
        omega
      obtain ⟨w,hw,hf⟩ := float_with_steering M hr c₀ c p hsmall steering
      refine ⟨w,hw.trans ?_,hf⟩
      change 2*q*p+(Fintype.card C-1) ≤ 2*q*L
      rw [hp,Nat.mul_succ]
      omega


end TruthMines.Results.EDSStrongLogLinear.Routing
