module

public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.NormalCover

/-! # Exact finite-color compression of actual causal chains

Blocks are actual finite causal chains with both endpoints in one closed
vertex domain. A repeated color can be compressed by concatenating the
whole intervening suffix and the new block, without changing its proper
time. Strong causality captures this entire concatenation in that
color's larger normal region. Consequently the number of blocks needed
to represent a proper time is bounded by the number of cells.
-/

@[expose] public noncomputable section
open Set
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {T : TimeOrientation G}
variable {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}

/-- Actual paths divided into blocks, each block's endpoints belonging
to one closed vertex domain. No bound on the number of ordinary pieces
within a block is assumed. -/
inductive ColoredChain (C : ι → NormalCell D T) (K : Set M) : M → M → Type _ where
  | nil (p : M) (hp : p ∈ K) : ColoredChain C K p p
  | snoc {p q r : M} (prev : ColoredChain C K p q) (i : ι)
      (block : T.CausalChainWithin univ q r)
      (first : q ∈ (C i).core K) (last : r ∈ (C i).core K) : ColoredChain C K p r

namespace ColoredChain
variable {C : ι → NormalCell D T} {K : Set M}

/-- The sum of the actual block lengths. -/
def length : {p q : M} → ColoredChain C K p q → ℝ
  | _,_,.nil _ _ => 0
  | _,_,.snoc P _ Q _ _ => P.length+Q.length

def append {p q r : M} (P : ColoredChain C K p q) :
    ColoredChain C K q r → ColoredChain C K p r
  | .nil _ _ => P
  | .snoc Q i block a b => .snoc (P.append Q) i block a b

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem length_append {p q r : M} (P : ColoredChain C K p q) (Q : ColoredChain C K q r) :
    (P.append Q).length = P.length+Q.length := by
  induction Q with
  | nil hp => simp [append,length]
  | snoc Q i block a b ih => simp [append,length,ih,add_assoc]

/-- Number of blocks, not the number of smooth curve pieces. -/
def blockCount : {p q : M} → ColoredChain C K p q → ℕ
  | _,_,.nil _ _ => 0
  | _,_,.snoc P _ _ _ _ => P.blockCount+1

variable [DecidableEq ι]

def colors : {p q : M} → ColoredChain C K p q → Finset ι
  | _,_,.nil _ _ => ∅
  | _,_,.snoc P i _ _ _ => insert i P.colors

/-- No block color occurs twice. -/
def distinct : {p q : M} → ColoredChain C K p q → Prop
  | _,_,.nil _ _ => True
  | _,_,.snoc P i _ _ _ => P.distinct ∧ i ∉ P.colors

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem cut_at_color {p q : M} (P : ColoredChain C K p q)
    (hd : P.distinct) {i : ι} (hi : i ∈ P.colors) :
    ∃ a : M, ∃ Q : ColoredChain C K p a, ∃ tail : T.CausalChainWithin univ a q,
      Q.distinct ∧ i ∉ Q.colors ∧ a ∈ (C i).core K ∧ Q.length+tail.length = P.length := by
  induction P with
  | nil hp => simp [colors] at hi
  | @snoc a b prev j block first last ih =>
    simp only [distinct] at hd
    simp only [colors,Finset.mem_insert] at hi
    rcases hi with e | hi
    · subst j
      exact ⟨a,prev,block,hd.1,hd.2,first,by simp only [length]⟩
    · obtain ⟨x,Q,tail,hdQ,hn,hx,eq⟩ := ih hd.1 hi
      refine ⟨x,Q,tail.append block,hdQ,hn,hx,?_⟩
      rw [TimeOrientation.CausalChainWithin.length_append,←add_assoc,eq]
      simp only [length]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Group repeated colors into one block without losing any actual
proper time. The repeated-color block has the original early start
and final endpoint, so its whole path is captured by strong causality. -/
theorem compress {p q : M} (P : ColoredChain C K p q) :
    ∃ Q : ColoredChain C K p q, Q.distinct ∧ Q.length = P.length := by
  induction P with
  | nil hp => exact ⟨.nil p hp,by simp [distinct],by simp only [length]⟩
  | snoc prev i block first last ih =>
    obtain ⟨Q,hd,eq⟩ := ih
    by_cases hi : i ∈ Q.colors
    · obtain ⟨x,pre,tail,dp,np,hs,el⟩ := Q.cut_at_color hd hi
      refine ⟨.snoc pre i (tail.append block) hs last,by simpa only [distinct] using And.intro dp np,?_⟩
      simp only [length,TimeOrientation.CausalChainWithin.length_append]
      rw [←add_assoc,el,eq]
    · exact ⟨.snoc Q i block first last,by simpa only [distinct] using And.intro hd hi,
        by simp only [length,eq]⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- The number of compressed blocks is bounded by the finite cover size. -/
theorem blockCount_le [Fintype ι] {p q : M} (P : ColoredChain C K p q)
    (hd : P.distinct) : P.blockCount ≤ Fintype.card ι := by
  have eq : P.blockCount = P.colors.card := by
    induction P with
    | nil hp => simp [blockCount,colors]
    | snoc prev i block first last ih =>
      simp only [distinct] at hd
      simp only [blockCount,colors,Finset.card_insert_of_notMem hd.2,ih hd.1]
  rw [eq]
  exact Finset.card_le_univ _

end ColoredChain
end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
