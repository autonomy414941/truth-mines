module

public import TruthMines.GraphSpectrum.Operations
public import TruthMines.GraphSpectrum.Powers
public import TruthMines.GraphSpectrum.Estimates
import Mathlib.Data.Finset.Powerset

/-!
# A single maximum for the infinite graph spectrum

The infimum of finite fractional clique covers over finite targets is
spectral and dominates every spectral point, answering Remark 4.6 in
de Boer, Buys and Zuiddam (arXiv:2404.16763).
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.GraphSpectrum

variable {G : Graph} {f : Graph → ℝ}

/-- The finite maximum theorem, by rounding product palettes to
ordinary colourings with linear overhead in the exponent. -/
theorem Spectral.le_frac (hf : Spectral Graph.Small f) (g : G.Small) : f G ≤ frac G := by
  rcases isEmpty_or_nonempty G.V with eg | ng
  · have p : G.Maps (Graph.clique 0) := ⟨isEmptyElim, fun x => isEmptyElim x⟩
    simpa [hf.norm, frac_empty g] using hf.mono g (Graph.small_clique 0) p
  have : Finite G.V := g
  let : Fintype G.V := Fintype.ofFinite G.V
  apply GraphSpectrum.le_frac g
  intro P
  obtain ⟨v⟩ := ng
  have sub : P.b ≤ #P.S := (P.many v).trans (card_le_card (P.sub v))
  have pos : 0 < P.cost := div_pos (Nat.cast_pos.mpr (P.pos.trans_le sub)) (Nat.cast_pos.mpr P.pos)
  apply strip_linear (Fintype.card G.V) pos
  intro n
  let : Fintype (G.power n).V := inferInstanceAs (Fintype (Fin n → G.V))
  have cn : Fintype.card (G.power n).V = Fintype.card G.V ^ n := Fintype.card_pi_const _ _
  obtain ⟨t, h, bound⟩ := trials (Fintype.card G.V) n (Nat.pow_pos P.pos : 0 < P.b^n)
    (Nat.pow_le_pow_left sub n)
  have col : (G.power n).Maps (.clique t) := by
    apply (P.power n).hit
    rw [cn, P.power_size]
    exact h
  calc
    _ ≤ f (G.power n) := hf.le_power g n
    _ ≤ f (.clique t) := hf.mono (g.power n) (Graph.small_clique t) col
    _ = t := hf.norm t
    _ ≤ _ := by simpa only [Palette.cost, Nat.cast_pow, div_pow] using bound

/-- Compress an arbitrary palette to its finite Kneser-type target.
This direction does not require the domain to be finite. -/
theorem Palette.finite_target (P : Palette G) :
    ∃ T : Graph, T.Small ∧ G.Maps T ∧ frac T ≤ P.cost := by
  let S := P.S.powerset.filter fun s => P.b ≤ #s
  have large (u : S) : P.b ≤ #u.val := (mem_filter.mp u.property).2
  let T : Graph := ⟨S, {
    Adj := fun x y => Disjoint x.val y.val
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨by
      intro x h
      obtain ⟨i, hi⟩ := card_pos.mp (P.pos.trans_le (large x))
      exact disjoint_left.mp h hi hi⟩ }⟩
  let Q : Palette T := ⟨P.I, P.S, P.b, P.pos, Subtype.val,
    fun x => mem_powerset.mp (mem_filter.mp x.property).1, large, fun _ _ h => h⟩
  exact ⟨T, inferInstanceAs (Finite S),
    ⟨fun x => ⟨P.p x, mem_filter.mpr ⟨mem_powerset.mpr (P.sub x), P.many x⟩⟩,
      fun _ _ h => P.sep h⟩, Q.bound⟩

theorem upper_frac_eq (g : G.Eligible) : upper frac G = frac G := by
  refine le_antisymm ?_ (Spectral.le_upper g fun _ t p => frac_mono t p)
  obtain ⟨n, c, hc⟩ := g.2
  let P : Palette G := ⟨Fin n, univ, 1, Nat.zero_lt_one, fun x => {c x},
    fun _ => subset_univ _, fun _ => (card_singleton _).ge, fun _ _ e => disjoint_singleton.mpr (hc e)⟩
  apply le_csInf (show (costs G).Nonempty from ⟨_, P, rfl⟩)
  rintro _ ⟨Q, rfl⟩
  obtain ⟨T, t, p, ht⟩ := Q.finite_target
  exact (finite_spectral.upper_le t p).trans ht

/-- All spectral evaluations on a fixed graph, using precisely the
infinite-graph domain of finite clique cover and at most continuum size. -/
def values (G : Graph) : Set ℝ :=
  {z | ∃ F : Graph → ℝ, Spectral Graph.Eligible F ∧ F G = z}

/-- **Remark 4.6.** The pointwise maximum belongs to the spectrum.
The witness `upper frac` works simultaneously at every eligible graph. -/
theorem spectrum_maximum :
    Spectral Graph.Eligible (upper frac) ∧
    ∀ G : Graph, G.Eligible → upper frac G = frac G ∧ IsGreatest (values G) (upper frac G) := by
  obtain ⟨spec, _, adj⟩ := greatest_extension finite_spectral
  refine ⟨spec, fun G g => ⟨upper_frac_eq g, ⟨upper frac, spec, rfl⟩, ?_⟩⟩
  rintro _ ⟨F, hF, rfl⟩
  exact (adj F hF).mpr (fun _ s => hF.finite.le_frac s) G g

end TruthMines.GraphSpectrum
