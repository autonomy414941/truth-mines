module

public import TruthMines.Results.DeligneEulerSums.Parameters
public import TruthMines.Core.NumberTheory.Transcendence.MixedTate.Actor.Reflection

/-!
# Joint graph for a curve and finitely many logarithms

All the auxiliary vertices can be specialized in one graph. If the
Galois element fixes the chosen number field, we use the stability
theorem with that coefficient field. For the other elements we use
rational stability, retaining the complex conjugation condition.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.DeligneEulerSums

open TruthMines.Core.NumberTheory.Transcendence MixedTate.Hoffman.Arithmetic
open Curves Groups Drive Matrix
open scoped ComplexConjugate

variable {K : IntermediateField ℚ ℂ} {I J : Type}
  [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

theorem arrows_field [NumberField K] (d : LoopD.DQual)
    (V : Vertex K I) (hV : V.Ready False) (hc : Continuous V.gal) (s : GK K) :
    ∃ G : Graph, Arrows V s G ∧ ∀ z : K, G.edge z.val z.val := by
  obtain ⟨G, h, h'⟩ := graph_over (K := K) (fun i : I × I => V.P.val i.1 i.2)
    (fun i => (V.P * V.galC two s).val i.1 i.2) (fun f hf => d V hV hc f hf two emb s)
  exact ⟨G, fun i j => h (i,j), h'⟩

theorem bar_moves_I [NumberField K] (hi : Complex.I ∈ K) : bar.val ∉ GK K := by
  intro h
  have he := (galRes_mem_GK K (g := barGal)).mp h Complex.I hi
  rw [bar_apply, Complex.conj_I] at he
  exact Complex.I_ne_zero (neg_eq_self.mp he)

variable [Drive.Closure]

theorem arrows_relative [NumberField K] (hi : Complex.I ∈ K) (d : LoopD.DQual)
    {V : Vertex Q I} {W : Vertex Q J} (hv : Primed V) (hw : Primed W) (s : Gamma) :
    ∃ G : Graph, Arrows V s G ∧ Arrows W s G ∧ (s = bar → G.Conjugates) ∧
      (s.val ∈ GK K → ∀ z : K, G.edge z.val z.val) := by
  by_cases hs : s.val ∈ GK K
  · have hd := dense_of_I_mem hi
    have h := (hv.dense_ready K hd).sum (hw.dense_ready K hd)
    obtain ⟨G, ha, hf⟩ := arrows_field d _ h
      (Vertex.continuous_gal_sum (Vertex.continuous_gal_baseChange hv.cont _)
        (Vertex.continuous_gal_baseChange hw.cont _)) ⟨s.val,hs⟩
    unfold Arrows at ha
    rw [Vertex.sum_P, Vertex.sum_galC, ← map_mul] at ha
    refine ⟨G, fun i j => ha (.inl i) (.inl j), fun i j => ha (.inr i) (.inr j),
      ?_, fun _ => hf⟩
    rintro rfl
    exact (bar_moves_I hi hs).elim
  obtain ⟨G, v, w, c⟩ := primed_transfer hv hw d s
  exact ⟨G,v,w,c,fun k => (hs k).elim⟩

section Blocks

variable {δ : I → Type} [∀ i, DecidableEq (δ i)] [∀ i, Fintype (δ i)]
  {V : ∀ i, Vertex Q (δ i)}

omit [Drive.Closure] in
theorem arrows_block {s : Gamma} {G : Graph} (h : Arrows (Vertex.sigma V) s G)
    (i : I) : Arrows (V i) s G := by
  unfold Arrows at h
  rw [Vertex.sigma_P, Vertex.sigma_galC, ← map_mul] at h
  intro j k
  simpa only [glBlock_val, blockDiagonal'_apply_eq, Pi.mul_apply] using h ⟨i,j⟩ ⟨i,k⟩

theorem primed_block (hv : ∀ i, Primed (V i)) : Primed (Vertex.sigma V) where
  cont := Vertex.continuous_gal_sigma fun i => (hv i).cont
  dense_ready K _ hK := Vertex.Ready.sigma fun i => (hv i).dense_ready K hK
  reflection := by
    refine ⟨?_,?_⟩
    · unfold Arrows
      rw [Vertex.sigma_P, Vertex.sigma_galC, ← map_mul, glBlock_val, glBlock_val]
      rintro ⟨i,j⟩ ⟨i',k⟩
      by_cases e : i = i'
      · subst i'
        rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq]
        exact (hv i).reflection.1 j k
      · rw [blockDiagonal'_apply_ne _ _ _ e, blockDiagonal'_apply_ne _ _ _ e]
        exact Graph.starGraph.zero
    · rw [Vertex.sigma_galC, glBlock_val]
      rintro ⟨i,j⟩ ⟨i',k⟩
      by_cases e : i = i'
      · subst i'
        rw [blockDiagonal'_apply_eq]
        exact (hv i).reflection.2 j k
      · rw [blockDiagonal'_apply_ne _ _ _ e]
        exact ⟨0, by simp⟩

end Blocks

end TruthMines.Results.DeligneEulerSums
