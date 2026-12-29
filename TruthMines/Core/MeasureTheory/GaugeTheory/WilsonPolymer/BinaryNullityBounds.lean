module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.BinarySheetCounts
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.CumulantNullityArithmetic

/-! # Nullity bounds from actual sheet boundaries

For a binary component of nullity at least two, all sheets have
nonzero cycle boundaries. Rank-nullity and their total link count
bound the nullity by the singularity surplus. The smallest possible
nontrivial surplus is four: a three-sheet, rank-one boundary system
cannot have its three nonzero binary boundaries sum to zero.
-/

@[expose] public section

noncomputable section
open Finset Module
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.BinarySupport

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {L : Fin 4 → ℕ} [∀ i,NeZero (L i)]
variable (A : Finset (Plaquette4D L))

omit [∀ i : Fin 4,NeZero (L i)] in
private theorem sum_sheetIndicator :
    (∑ s : Sheets A,sheetIndicator A s) = 1 := by
  classical
  funext p
  rw [Finset.sum_apply]
  simp [sheetIndicator,eq_comm]

omit [∀ i : Fin 4,NeZero (L i)] in
private theorem three_sheets_not_rank_one
    (hA : (1 : A → F₂) ∈ binaryKernel A)
    (hconnected : ∀ u : stabilizer (binaryKernel A) hA,∀ p q : A,u.val p=u.val q)
    (hk : 2 ≤ finrank F₂ (binaryKernel A)) (hs : Fintype.card (Sheets A)=3) :
    finrank F₂ (sheetBoundary A).range ≠ 1 := by
  classical
  intro hr
  let b (s : Sheets A) : (sheetBoundary A).range :=
    ⟨binaryFaceBoundary A (sheetIndicator A s),⟨(fun t => if t=s then 1 else 0),rfl⟩⟩
  have hb (s : Sheets A) : b s ≠ 0 :=
    fun h => sheetBoundary_indicator_ne_zero A hA hconnected hk s (congrArg Subtype.val h)
  have hne : Nonempty (Sheets A) := Fintype.card_pos_iff.mp (by omega)
  let s₀ := Classical.choice hne
  have hall (s : Sheets A) : b s = b s₀ := by
    obtain ⟨x,hx⟩ := (finrank_eq_one_iff_of_nonzero' (b s₀) (hb s₀)).mp hr (b s)
    have hxcase : x=0 ∨ x=1 := by fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases hxcase with h | h
    · exact (hb s (by simpa [h] using hx.symm)).elim
    · simpa [h] using hx.symm
  have hval (s : Sheets A) : binaryFaceBoundary A (sheetIndicator A s) =
      binaryFaceBoundary A (sheetIndicator A s₀) := congrArg Subtype.val (hall s)
  have hsum : (∑ s : Sheets A,binaryFaceBoundary A (sheetIndicator A s)) = 0 := by
    rw [← map_sum,sum_sheetIndicator A]
    exact LinearMap.mem_ker.mp hA
  simp only [hval,sum_const,card_univ,hs] at hsum
  have h3 (v : Link4D L → F₂) : (3:ℕ) • v=v := by
    funext e
    change (3:ℕ) • v e = v e
    rw [nsmul_eq_mul]
    change (3:F₂)*v e=v e
    rw [show (3:F₂)=1 by decide,one_mul]
  rw [h3] at hsum
  exact sheetBoundary_indicator_ne_zero A hA hconnected hk s₀ hsum

/-- The native binary nullity bound for a single stabilizer component. -/
theorem connected_binary_nullity_bound (hL : ∀ i,4 ≤ L i)
    (hA : (1 : A → F₂) ∈ binaryKernel A)
    (hconnected : ∀ u : stabilizer (binaryKernel A) hA,∀ p q : A,u.val p=u.val q)
    (hk : 2 ≤ finrank F₂ (binaryKernel A)) :
    4 ≤ singularitySurplus A ∧
      finrank F₂ (binaryKernel A)+1+(degreeLinkCount A 6+1)/2 ≤ singularitySurplus A := by
  have hs := sheet_count_ge_nullity_add_one A hA hconnected hk
  have hc := four_sheet_count_le_singular A hL hA hconnected hk
  have hd := singularitySurplus_eq_four_six A hL hA
  refine ⟨?_,by omega⟩
  by_contra hsmall
  have h3 : Fintype.card (Sheets A)=3 := by omega
  have h2 : finrank F₂ (binaryKernel A)=2 := by omega
  have hr := (sheetBoundary A).finrank_range_add_finrank_ker
  rw [Module.finrank_pi,← (binaryKernelEquivSheets A).finrank_eq,h3,h2] at hr
  exact three_sheets_not_rank_one A hA hconnected hk h3 (by omega)

/-- The internal surplus estimate on every actual matroid component
of nullity at least two, with the sixfold-link correction. -/
theorem component_nullity_bound (hL : ∀ i,4 ≤ L i)
    (hA : (1 : A → F₂) ∈ binaryKernel A) (c : MatroidComponents A hA)
    (hk : 2 ≤ finrank F₂ (componentKernel (binaryKernel A) hA c)) :
    4 ≤ singularitySurplus (matroidPart A hA c) ∧
      finrank F₂ (componentKernel (binaryKernel A) hA c)+1+
        (degreeLinkCount (matroidPart A hA c) 6+1)/2 ≤
          singularitySurplus (matroidPart A hA c) := by
  rw [← (componentKernelEquivPart A hA c).finrank_eq] at hk ⊢
  exact connected_binary_nullity_bound _ hL (matroidPart_even A hA c)
    (component_stabilizer_constant A hA c) hk

/-- Internal surplus of the entire actual component decomposition. -/
def internalSurplus (hA : (1 : A → F₂) ∈ binaryKernel A) : ℕ :=
  ∑ c : MatroidComponents A hA,singularitySurplus (matroidPart A hA c)

omit [∀ i : Fin 4,NeZero (L i)] in
theorem componentCount_le_nullity (hA : (1 : A → F₂) ∈ binaryKernel A) :
    Fintype.card (MatroidComponents A hA) ≤ finrank F₂ (binaryKernel A) := by
  rw [finrank_binaryKernel_eq_sum A hA]
  have h : (∑ c : MatroidComponents A hA,1) ≤
      ∑ c : MatroidComponents A hA,finrank F₂ (componentKernel (binaryKernel A) hA c) :=
    sum_le_sum (fun c _ => componentKernel_finrank_pos _ _ _)
  simpa using h

/-- The number of actual components having nullity larger than one. -/
def higherNullityComponentCount (hA : (1 : A → F₂) ∈ binaryKernel A) : ℕ :=
  (univ.filter (fun c : MatroidComponents A hA =>
    2 ≤ finrank F₂ (componentKernel (binaryKernel A) hA c))).card

/-- Summing the exact component estimates charges two extra surplus
units for every component whose nullity exceeds one. -/
theorem internalSurplus_strong_bound (hL : ∀ i,4 ≤ L i)
    (hA : (1 : A → F₂) ∈ binaryKernel A) :
    finrank F₂ (binaryKernel A)-Fintype.card (MatroidComponents A hA)+
      2*higherNullityComponentCount A hA ≤ internalSurplus A hA := by
  classical
  let k (c : MatroidComponents A hA) := finrank F₂ (componentKernel (binaryKernel A) hA c)
  have hkpos (c : MatroidComponents A hA) : 1 ≤ k c := componentKernel_finrank_pos _ _ _
  have hksum : (∑ c,k c)=finrank F₂ (binaryKernel A) := (finrank_binaryKernel_eq_sum A hA).symm
  have hsum : (∑ c : MatroidComponents A hA,(k c - 1))=
      finrank F₂ (binaryKernel A)-Fintype.card (MatroidComponents A hA) := by
    have hh : (∑ c : MatroidComponents A hA,((k c-1)+1)) = ∑ c,k c :=
      sum_congr rfl (fun c _ => Nat.sub_add_cancel (hkpos c))
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,mul_one,hksum] at hh
    omega
  have h := sum_le_sum (s:= (univ : Finset (MatroidComponents A hA)))
    (f:=fun c => (k c-1)+2*(if 2 ≤ k c then 1 else 0))
    (g:=fun c => singularitySurplus (matroidPart A hA c)) (fun c _ => by
      by_cases hk : 2 ≤ k c
      · have hb := (component_nullity_bound A hL hA c hk).2
        change k c+1+(degreeLinkCount (matroidPart A hA c) 6+1)/2 ≤
          singularitySurplus (matroidPart A hA c) at hb
        simp only [ite_eq_left hk,mul_one]
        omega
      · have hp := hkpos c
        simp [show k c=1 by omega])
  rw [sum_add_distrib,hsum,← mul_sum,← card_filter] at h
  exact h

theorem internalSurplus_bound (hL : ∀ i,4 ≤ L i)
    (hA : (1 : A → F₂) ∈ binaryKernel A) :
    finrank F₂ (binaryKernel A) = Fintype.card (MatroidComponents A hA) ∨
      finrank F₂ (binaryKernel A)-Fintype.card (MatroidComponents A hA)+2 ≤
        internalSurplus A hA := by
  classical
  by_cases he : finrank F₂ (binaryKernel A)=Fintype.card (MatroidComponents A hA)
  · exact Or.inl he
  · right
    have hex : ∃ c : MatroidComponents A hA,
        2 ≤ finrank F₂ (componentKernel (binaryKernel A) hA c) := by
      by_contra hn
      push Not at hn
      have hconst (c : MatroidComponents A hA) :
          finrank F₂ (componentKernel (binaryKernel A) hA c)=1 := by
        have hp := componentKernel_finrank_pos (binaryKernel A) hA c
        have h := hn c
        omega
      exact he (by rw [finrank_binaryKernel_eq_sum A hA]; simp [hconst])
    have hpos : 1 ≤ higherNullityComponentCount A hA := by
      obtain ⟨c,hc⟩ := hex
      exact card_pos.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,hc⟩⟩
    have h := internalSurplus_strong_bound A hL hA
    omega

/-- All structural hypotheses for the scalar elimination, with actual
binary rank, component count and cumulant, rather than supplied
combinatorial inequalities. -/
theorem actual_nullity_parameters (hL : ∀ i,4 ≤ L i)
    (hA : (1 : A → F₂) ∈ binaryKernel A) (hAn : A.Nonempty)
    (β : ℝ) (hne : fundamentalCumulant β A ≠ 0) :
    let k := finrank F₂ (binaryKernel A)
    let c := Fintype.card (MatroidComponents A hA)
    let δi := internalSurplus A hA
    let δe := interComponentSurplus A hA
    1 ≤ c ∧ c ≤ k ∧ (c=1 ∨ 2*c ≤ δe) ∧
      (k=c ∨ k-c+2 ≤ δi) ∧ singularitySurplus A=δi+δe := by
  dsimp only
  obtain ⟨p,hp⟩ := hAn
  have : Nonempty (MatroidComponents A hA) := ⟨componentOf (binaryKernel A) hA ⟨p,hp⟩⟩
  have hpos : 1 ≤ Fintype.card (MatroidComponents A hA) := Fintype.card_pos
  refine ⟨hpos,componentCount_le_nullity A hA,?_,internalSurplus_bound A hL hA,
    singularitySurplus_eq_components A hA hL⟩
  by_cases h : Fintype.card (MatroidComponents A hA)=1
  · exact Or.inl h
  · exact Or.inr (interComponentSurplus_ge_two_components A hA hL β (by omega) hne)

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
