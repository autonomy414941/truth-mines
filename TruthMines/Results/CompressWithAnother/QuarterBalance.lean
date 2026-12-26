module

public import Mathlib.Basic.Real.Basic
public import TruthMines.Results.CompressWithAnother.FractionalPrice

/-!
# Balancing the quarter-unit prices

Test a range of prices against the same word at price two. At a
quarter-unit price that falls between consecutive integers the
highest degree cannot occur throughout the minimizing image. Adjacent
optimality constraints eliminate the word lengths with explicit
nonnegative weights.
-/

@[expose] public section

open TruthMines.Core.Automata Finset

namespace TruthMines.Results.CompressWithAnother

private lemma quarter_balance
    {U n M R8 L8 R9 L9 R10 L10 R11 L11 R12 L12 R13 L13 R14 L14 R15 L15 R16 L16 : ℝ}
    (hn : 0 ≤ n) (hM : 0 ≤ M) (hR : 0 ≤ R8) (hL : 0 ≤ L15)
    (ho8 : R8+(8/4 : ℝ)*L8 ≤ R9+(8/4 : ℝ)*L9)
    (ho9 : R9+(9/4 : ℝ)*L9 ≤ R10+(9/4 : ℝ)*L10)
    (ho10 : R10+(10/4 : ℝ)*L10 ≤ R11+(10/4 : ℝ)*L11)
    (ho11 : R11+(11/4 : ℝ)*L11 ≤ R12+(11/4 : ℝ)*L12)
    (ho12 : R12+(12/4 : ℝ)*L12 ≤ R13+(12/4 : ℝ)*L13)
    (ho13 : R13+(13/4 : ℝ)*L13 ≤ R14+(13/4 : ℝ)*L14)
    (ho14 : R14+(14/4 : ℝ)*L14 ≤ R15+(14/4 : ℝ)*L15)
    (ho16 : R8+2*L8 ≤ R16+2*L16)
    (h15 : R15+(15/4 : ℝ)*L15 ≤ M) (h16 : R16+4*L16 ≤ M)
    (hl9 : L9 ≤ L8)
    (hl10 : L10 ≤ L8)
    (hl11 : L11 ≤ L8)
    (hl12 : L12 ≤ L8)
    (hl13 : L13 ≤ L8)
    (hl14 : L14 ≤ L8)
    (hl15 : L15 ≤ L8)
    (hc8 : U ≤ L8+L8+n ∨ U+R8/2 ≤ L8+L8+R8+2*n)
    (hc9 : U ≤ L9+L8+n ∨ U+R9/2 ≤ L9+L8+R8+2*n + (1/54 : ℝ)*n^2)
    (hc10 : U ≤ L10+L8+n ∨ U+R10/2 ≤ L10+L8+R8+2*n + (1/30 : ℝ)*n^2)
    (hc11 : U ≤ L11+L8+n ∨ U+R11/2 ≤ L11+L8+R8+2*n + (1/22 : ℝ)*n^2)
    (hc12 : U ≤ L12+L8+n ∨ U+R12/3 ≤ L12+L8+R8+2*n)
    (hc13 : U ≤ L13+L8+n ∨ U+R13/3 ≤ L13+L8+R8+2*n + (1/156 : ℝ)*n^2)
    (hc14 : U ≤ L14+L8+n ∨ U+R14/3 ≤ L14+L8+R8+2*n + (1/84 : ℝ)*n^2)
    (hc15 : U ≤ L15+L8+n ∨ U+R15/3 ≤ L15+L8+R8+2*n + (1/60 : ℝ)*n^2)
    (hc16 : U ≤ L16+L8+n ∨ U+R16/4 ≤ L16+L8+R8+2*n) :
    U ≤ (31/57 : ℝ)*M + (5496311/581981400 : ℝ)*n^2 + 2*n := by
  by_cases h : U ≤ 2*L8+n
  · have hhalf : U ≤ M/2+2*n := by
      rcases hc16 with hshort | hlong
      · linarith only [hn,hR,hshort,ho16,h16]
      · linarith only [hn,h,hlong,ho16,h16]
    linarith only [hhalf,hM,sq_nonneg n]
  · have c8 := hc8.resolve_left (by linarith only [h])
    have c9 := hc9.resolve_left (by linarith only [h,hl9])
    have c10 := hc10.resolve_left (by linarith only [h,hl10])
    have c11 := hc11.resolve_left (by linarith only [h,hl11])
    have c12 := hc12.resolve_left (by linarith only [h,hl12])
    have c13 := hc13.resolve_left (by linarith only [h,hl13])
    have c14 := hc14.resolve_left (by linarith only [h,hl14])
    have c15 := hc15.resolve_left (by linarith only [h,hl15])
    -- Weights 1/2, 3/34, 4/51, 4/57, 3/38, 69/950, 414/6175, 11/247.
    linarith only [c8,c9,c10,c11,c12,c13,c14,c15,ho8,ho9,ho10,ho11,ho12,ho13,ho14,h15,hL]

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
  {q : Q} {T j d : ℕ} {v : List α}

private def Rnum (A : Automaton Q α) (w : List α) : ℝ :=
  (#(A.image univ w) : ℝ) * Fintype.card Q

private lemma QuarterPriced.costReal (hv : QuarterPriced A j v) (w : List α) :
    4*Rnum A v+(j:ℝ)*v.length ≤ 4*Rnum A w+(j:ℝ)*w.length := by
  have hh : 4*(#(A.image univ v)*Fintype.card Q) + j*v.length ≤
      4*(#(A.image univ w)*Fintype.card Q) + j*w.length := by
    simpa only [Nat.mul_assoc,Nat.mul_comm (Fintype.card Q) _] using hv w
  unfold Rnum
  exact_mod_cast hh

private lemma QuarterPriced.costAtPrice (hv : QuarterPriced A j v) (w : List α) :
    Rnum A v+((j:ℝ)/4)*v.length ≤ Rnum A w+((j:ℝ)/4)*w.length := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4 by norm_num)
  calc
    _ = 4*Rnum A v+(j:ℝ)*v.length := by ring
    _ ≤ 4*Rnum A w+(j:ℝ)*w.length := hv.costReal w
    _ = _ := by ring

private lemma QuarterPriced.compareReal (hv : QuarterPriced A j v) (hd : 0 < d)
    (hjd : 4*d ≤ j) (hju : j ≤ 4*(d+1))
    (hT : Isolated A q T) (hsync : A.IsSynchronizing) (hsc : A.IsStronglyConnected)
    (hn : 2 ≤ Fintype.card Q) (w : List α) :
    let n := (Fintype.card Q : ℝ)
    let r := Rnum A v
    let U := ((T+1 : ℕ) : ℝ)
    let L := (v.length : ℝ)+(w.length : ℝ)
    let M := L + Rnum A w + 2*n
    U ≤ L+n ∨
      (((d:ℝ)+1)*U+r ≤ ((d:ℝ)+1)*M ∧
        ((j:ℝ)*((d:ℝ)+1))*r+((j:ℝ)*((d:ℝ)*((d:ℝ)+1)))*U+4*(d:ℝ)*n^2 ≤
          ((j:ℝ)*((d:ℝ)*((d:ℝ)+1)))*M+(j:ℝ)*n^2) := by
  dsimp only [Rnum]
  rcases hv.compare hd hjd hju hT hsync hsc hn w with h | ⟨h₁,h₂⟩
  · left
    exact_mod_cast h
  · right
    constructor
    · exact_mod_cast h₁
    · exact_mod_cast h₂

set_option maxHeartbeats 600000 in
/-- The improved rank-price inequality, valid for every test word. -/
lemma Isolated.quarter_rank_price_bound (hT : Isolated A q T) (hsync : A.IsSynchronizing)
    (hsc : A.IsStronglyConnected) (hn : 2 ≤ Fintype.card Q) (v : List α) :
    ((T+1 : ℕ) : ℝ) ≤ (31/57 : ℝ)*((#(A.image univ v):ℝ)*Fintype.card Q + 4*v.length)
      + (5496311/581981400 : ℝ)*(Fintype.card Q : ℝ)^2 + 2*Fintype.card Q := by
  obtain ⟨v8, h8⟩ := exists_quarterPriced A 8
  obtain ⟨v9, h9⟩ := exists_quarterPriced A 9
  obtain ⟨v10, h10⟩ := exists_quarterPriced A 10
  obtain ⟨v11, h11⟩ := exists_quarterPriced A 11
  obtain ⟨v12, h12⟩ := exists_quarterPriced A 12
  obtain ⟨v13, h13⟩ := exists_quarterPriced A 13
  obtain ⟨v14, h14⟩ := exists_quarterPriced A 14
  obtain ⟨v15, h15⟩ := exists_quarterPriced A 15
  obtain ⟨v16, h16⟩ := exists_quarterPriced A 16
  let n := (Fintype.card Q : ℝ)
  let M := Rnum A v + 4*(v.length : ℝ)
  let U := ((T+1 : ℕ) : ℝ)
  change U ≤ (31/57 : ℝ)*((#(A.image univ v):ℝ)*n+4*v.length)
    + (5496311/581981400 : ℝ)*n^2 + 2*n
  have hcast : (#(A.image univ v):ℝ)*n+4*v.length=M := rfl
  rw [hcast]
  have ho8 : Rnum A v8+(8/4 : ℝ)*v8.length ≤
      Rnum A v9+(8/4 : ℝ)*v9.length := by
    exact h8.costAtPrice v9
  have ho9 : Rnum A v9+(9/4 : ℝ)*v9.length ≤
      Rnum A v10+(9/4 : ℝ)*v10.length := by
    exact h9.costAtPrice v10
  have ho10 : Rnum A v10+(10/4 : ℝ)*v10.length ≤
      Rnum A v11+(10/4 : ℝ)*v11.length := by
    exact h10.costAtPrice v11
  have ho11 : Rnum A v11+(11/4 : ℝ)*v11.length ≤
      Rnum A v12+(11/4 : ℝ)*v12.length := by
    exact h11.costAtPrice v12
  have ho12 : Rnum A v12+(12/4 : ℝ)*v12.length ≤
      Rnum A v13+(12/4 : ℝ)*v13.length := by
    exact h12.costAtPrice v13
  have ho13 : Rnum A v13+(13/4 : ℝ)*v13.length ≤
      Rnum A v14+(13/4 : ℝ)*v14.length := by
    exact h13.costAtPrice v14
  have ho14 : Rnum A v14+(14/4 : ℝ)*v14.length ≤
      Rnum A v15+(14/4 : ℝ)*v15.length := by
    exact h14.costAtPrice v15
  have ho16 : Rnum A v8+2*(v8.length : ℝ) ≤ Rnum A v16+2*(v16.length : ℝ) := by
    have h := h8.costAtPrice v16
    norm_num at h ⊢
    exact h
  have hh15 : Rnum A v15+(15/4 : ℝ)*v15.length ≤ M := by
    calc
      _ ≤ Rnum A v+(15/4 : ℝ)*(v.length : ℝ) := h15.costAtPrice v
      _ ≤ M := by
        unfold M
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
          (show (15/4 : ℝ) ≤ 4 by norm_num)
          (show (0 : ℝ) ≤ v.length by positivity))
  have hh16 : Rnum A v16+4*(v16.length:ℝ) ≤ M := by
    have h := h16.costAtPrice v
    norm_num [M] at h ⊢
    exact h
  have hl9 : (v9.length:ℝ) ≤ v8.length := by
    exact_mod_cast h9.length_le h8 (by decide : 8 < 9)
  have hl10 : (v10.length:ℝ) ≤ v8.length := by
    exact_mod_cast h10.length_le h8 (by decide : 8 < 10)
  have hl11 : (v11.length:ℝ) ≤ v8.length := by
    exact_mod_cast h11.length_le h8 (by decide : 8 < 11)
  have hl12 : (v12.length:ℝ) ≤ v8.length := by
    exact_mod_cast h12.length_le h8 (by decide : 8 < 12)
  have hl13 : (v13.length:ℝ) ≤ v8.length := by
    exact_mod_cast h13.length_le h8 (by decide : 8 < 13)
  have hl14 : (v14.length:ℝ) ≤ v8.length := by
    exact_mod_cast h14.length_le h8 (by decide : 8 < 14)
  have hl15 : (v15.length:ℝ) ≤ v8.length := by
    exact_mod_cast h15.length_le h8 (by decide : 8 < 15)
  have hc8 : U ≤ (v8.length:ℝ)+v8.length+n ∨
      U+Rnum A v8/2 ≤ (v8.length:ℝ)+v8.length+Rnum A v8+2*n := by
    rcases h8.compareReal (d := 1) (by decide) (by decide) (by decide) hT hsync hsc hn v8 with h | ⟨hu, hf⟩
    · exact Or.inl h
    · right
      norm_num [U,n,Rnum] at hu ⊢
      linarith only [hu]
  have hc9 : U ≤ (v9.length:ℝ)+v8.length+n ∨
      U+Rnum A v9/2 ≤ (v9.length:ℝ)+v8.length+Rnum A v8+2*n + (1/54 : ℝ)*n^2 := by
    rcases h9.compareReal (d := 2) (by decide) (by decide) (by decide) hT hsync hsc hn v8 with h | ⟨hu, hf⟩
    · exact Or.inl h
    · right
      norm_num [U,n,Rnum] at hf ⊢
      linarith only [hf]
  have hc10 : U ≤ (v10.length:ℝ)+v8.length+n ∨
      U+Rnum A v10/2 ≤ (v10.length:ℝ)+v8.length+Rnum A v8+2*n + (1/30 : ℝ)*n^2 := by
    rcases h10.compareReal (d := 2) (by decide) (by decide) (by decide) hT hsync hsc hn v8 with h | ⟨hu, hf⟩
    · exact Or.inl h
    · right
      norm_num [U,n,Rnum] at hf ⊢
      linarith only [hf]
  have hc11 : U ≤ (v11.length:ℝ)+v8.length+n ∨
      U+Rnum A v11/2 ≤ (v11.length:ℝ)+v8.length+Rnum A v8+2*n + (1/22 : ℝ)*n^2 := by
    rcases h11.compareReal (d := 2) (by decide) (by decide) (by decide) hT hsync hsc hn v8 with h | ⟨hu, hf⟩
    · exact Or.inl h
    · right
      norm_num [U,n,Rnum] at hf ⊢
      linarith only [hf]
  have hc12 : U ≤ (v12.length:ℝ)+v8.length+n ∨
      U+Rnum A v12/3 ≤ (v12.length:ℝ)+v8.length+Rnum A v8+2*n := by
    rcases h12.compareReal (d := 2) (by decide) (by decide) (by decide) hT hsync hsc hn v8 with h | ⟨hu, hf⟩
    · exact Or.inl h
    · right
      norm_num [U,n,Rnum] at hu ⊢
      linarith only [hu]
  have hc13 : U ≤ (v13.length:ℝ)+v8.length+n ∨
      U+Rnum A v13/3 ≤ (v13.length:ℝ)+v8.length+Rnum A v8+2*n + (1/156 : ℝ)*n^2 := by
    rcases h13.compareReal (d := 3) (by decide) (by decide) (by decide) hT hsync hsc hn v8 with h | ⟨hu, hf⟩
    · exact Or.inl h
    · right
      norm_num [U,n,Rnum] at hf ⊢
      linarith only [hf]
  have hc14 : U ≤ (v14.length:ℝ)+v8.length+n ∨
      U+Rnum A v14/3 ≤ (v14.length:ℝ)+v8.length+Rnum A v8+2*n + (1/84 : ℝ)*n^2 := by
    rcases h14.compareReal (d := 3) (by decide) (by decide) (by decide) hT hsync hsc hn v8 with h | ⟨hu, hf⟩
    · exact Or.inl h
    · right
      norm_num [U,n,Rnum] at hf ⊢
      linarith only [hf]
  have hc15 : U ≤ (v15.length:ℝ)+v8.length+n ∨
      U+Rnum A v15/3 ≤ (v15.length:ℝ)+v8.length+Rnum A v8+2*n + (1/60 : ℝ)*n^2 := by
    rcases h15.compareReal (d := 3) (by decide) (by decide) (by decide) hT hsync hsc hn v8 with h | ⟨hu, hf⟩
    · exact Or.inl h
    · right
      norm_num [U,n,Rnum] at hf ⊢
      linarith only [hf]
  have hc16 : U ≤ (v16.length:ℝ)+v8.length+n ∨
      U+Rnum A v16/4 ≤ (v16.length:ℝ)+v8.length+Rnum A v8+2*n := by
    rcases h16.compareReal (d := 3) (by decide) (by decide) (by decide) hT hsync hsc hn v8 with h | ⟨hu, hf⟩
    · exact Or.inl h
    · right
      norm_num [U,n,Rnum] at hu ⊢
      linarith only [hu]
  exact quarter_balance (by positivity) (by unfold M Rnum; positivity)
    (by unfold Rnum; positivity) (by positivity)
    ho8 ho9 ho10 ho11 ho12 ho13 ho14 ho16 hh15 hh16
    hl9 hl10 hl11 hl12 hl13 hl14 hl15
    hc8 hc9 hc10 hc11 hc12 hc13 hc14 hc15 hc16

end TruthMines.Results.CompressWithAnother
