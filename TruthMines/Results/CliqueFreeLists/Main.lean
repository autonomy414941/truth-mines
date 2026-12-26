module

public import TruthMines.Core.Combinatorics.GraphDegeneracy
public import TruthMines.Results.CliqueFreeLists.Color
public import TruthMines.Results.CliqueFreeLists.Start

/-!
# List coloring of small clique-free degenerate graphs
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.CliqueFreeLists

universe u v
open Real TruthMines.Core.Combinatorics

/-- At each fixed target ratio ε, exponentially many vertices are allowed.
The exponent and degree threshold can depend on ε and the forbidden clique. -/
theorem list_coloring_proof (r : ℕ) (hr : 3 ≤ r) {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
      Degenerate G d → G.CliqueFree r → (Fintype.card V : ℝ) ≤ exp (c*d) →
      ∀ {K : Type v} (H : V → Finset K), (∀ x, ε*d ≤ (#(H x):ℝ)) →
        ∃ g : G.Coloring K, ∀ x, g x ∈ H x := by
  let b := 1+32/ε^2
  have hb : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  have large : 16 ≤ ε*(1+ε*b) := by
    have eq : ε*(1+ε*b) = ε+ε^2+32 := by unfold b; field_simp; ring
    rw [eq]
    nlinarith
  obtain ⟨m,hm,dist⟩ := spread.{u} hr (show 0 < b by linarith)
  let s := 1/(1+(m:ℝ)+m^2)
  have hs : 0 < s := by unfold s; positivity
  let c := s*ε/64
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (max b (1/c))
  refine ⟨c,hc,m+n,?_⟩
  intro d hd V _ G degen free few K H size
  have hm' : m ≤ d := by omega
  have pos := hm.trans_le hm'
  have threshold : max b (1/c) ≤ d :=
    hn.le.trans (by exact_mod_cast (show n ≤ d by omega))
  obtain ⟨cap,lo⟩ := max_le_iff.mp threshold
  have big : 1 ≤ c*d := by rw [mul_comm]; exact (div_le_iff₀ hc).mp lo
  have h : Rates d m b s := by
    refine ⟨pos,hb,cap,hs,?_,?_⟩
    · exact (div_le_one (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    unfold s
    rw [div_mul_eq_mul_div]
    exact (div_le_one (by positivity)).mpr (by linarith)
  obtain ⟨f,strict,bound⟩ := degen.rank univ
  obtain ⟨L,law⟩ := dist d hm' (G := G) (f := f) (S := univ)
    strict (fun T _ => free T) bound
  let R := univ.biUnion H
  have all : ∀ x ∈ (univ : Finset V), ε*d ≤ (#(H x ∩ R):ℝ) := by
    intro x hx
    have sub : H x ⊆ R := fun _ h => mem_biUnion.mpr ⟨x,hx,h⟩
    rw [inter_eq_left.mpr sub]
    exact size x
  have ok := start h he large (G := G) (f := f) bound all (by simpa using few) big
  have hn : ∀ x, ∃ i, i ∈ H x := by
    intro x
    have le : 0 < (#(H x):ℝ) := lt_of_lt_of_le (by positivity) (size x)
    exact card_pos.mp (by exact_mod_cast le)
  choose seed _ using hn
  obtain ⟨g,good,proper⟩ := solve seed law h strict bound (Subset.refl _) (by simp) ok
  exact ⟨coloringOfRanking (fun x y e => strict x (mem_univ _) y (mem_univ _) e) g
      (fun x y e _ => proper x (mem_univ _) y (mem_univ _) e),
    fun x => (mem_inter.mp (good x (mem_univ _))).1⟩

/-- Bradač, Fox, Steiner, Sudakov and Zhang, Problem 6.3. -/
theorem exponential_order_proof (r : ℕ) (hr : 3 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
      Degenerate G d → G.CliqueFree r → (d:ℕ∞) < G.chromaticNumber →
      exp (c*d) < (Fintype.card V : ℝ) := by
  obtain ⟨c,hc,n,h⟩ := list_coloring_proof.{u,0} r hr (ε := 1) (by norm_num)
  refine ⟨c,hc,n,?_⟩
  intro d hd V _ G degen free high
  by_contra! few
  obtain ⟨g,_⟩ := h d hd degen free few (fun _ => (univ : Finset (Fin d))) (by simp)
  exact high.not_ge (SimpleGraph.chromaticNumber_le_iff_colorable.mpr ⟨g⟩)

end TruthMines.Results.CliqueFreeLists
