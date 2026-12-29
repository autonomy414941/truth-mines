module

public import TruthMines.Results.PowerMoment.Cluster
public import TruthMines.Core.NumberTheory.SurfaceSieve.ShearedJacobian
public import Mathlib.Algebra.AlgebraicCard

/-! # Avoiding a countable subfield in all three coordinates -/

@[expose] public section

open Finset Filter Real TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.SurfaceSieve
open scoped Classical
noncomputable section
namespace PowerMoment

def Ulim := Ultrafilter.of (atTop : Filter ℕ)
abbrev L := Limit Ulim

structure Run (ℓ K j : ℕ) where
  seq : ℕ → Cluster ℓ K j
  large : ∀ i, 3*(i+1) ≤ (seq i).X

variable {ℓ K j : ℕ}

lemma runs (hℓ : 3 ≤ ℓ) (h : ¬ PowerMoment.Few ℓ K j) : Nonempty (Run ℓ K j) :=
  ⟨⟨fun i => (clusters hℓ h (3*(i+1))).choose, fun i => (clusters hℓ h (3*(i+1))).choose_spec⟩⟩

lemma Run.grows (r : Run ℓ K j) : Tendsto (fun i => (r.seq i).X) Ulim atTop := by
  apply tendsto_atTop.2
  intro b
  apply Ultrafilter.of_le atTop
  filter_upwards [eventually_ge_atTop b] with i hi
  have := r.large i
  omega

structure Sample (r : Run ℓ K j) where
  pt : ℕ → Triple
  mem : ∀ i, pt i ∈ (r.seq i).pts

variable {r : Run ℓ K j}

lemma Sample.rep (s : Sample r) (i : ℕ) :
    Rep ℓ ((r.seq i).X^K) ((r.seq i).X^j) (r.seq i).n (s.pt i) :=
  (r.seq i).rep _ (s.mem i)

def Sample.val (s : Sample r) (k : J) : L := up Ulim fun i => (s.pt i k:ℚ)

lemma Sample.ne (s : Sample r) (k : J) : s.val k ≠ 0 :=
  Ultrafield.mk_ne_zero.mpr (Eventually.of_forall fun i => by
    exact_mod_cast ((s.rep i).box k).1.ne')

lemma Run.fresh (r : Run ℓ K j) (f : ℕ → L) :
    ∃ s : Sample r, ∀ k n, s.val k ≠ f n := by
  have aux (i : ℕ) : ∃ x ∈ (r.seq i).pts,
      ∀ k : J, ∀ n ≤ i, (x k:ℚ) ≠ (f n).rep i := by
    let c := r.seq i
    let t := (univ : Finset J) ×ˢ range (i+1)
    let bad (w : J × ℕ) := c.pts.filter fun y => (y w.1:ℚ) = (f w.2).rep i
    have hc (w) : #(bad w) ≤ c.X := by
      by_cases h : (bad w).Nonempty
      · obtain ⟨x,hx⟩ := h
        apply le_trans _ (c.thin w.1 (x w.1))
        exact card_le_card fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,
          Nat.cast_injective (R := ℚ) ((mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm)⟩
      · simp [not_nonempty_iff_eq_empty.mp h]
    have ht : #(t.biUnion bad) < #c.pts := calc
      _ ≤ ∑ w ∈ t, #(bad w) := card_biUnion_le
      _ ≤ ∑ _w ∈ t, c.X := sum_le_sum fun w _ => hc w
      _ = 3*(i+1)*c.X := by simp [t,J]
      _ ≤ c.X^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (r.large i)
      _ < _ := c.many
    obtain ⟨x,hx,he⟩ := exists_mem_notMem_of_card_lt_card ht
    exact ⟨x,hx,fun k n hn h => he (mem_biUnion.mpr ⟨(k,n),mem_product.mpr
      ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le hn)⟩,mem_filter.mpr ⟨hx,h⟩⟩)⟩
  choose x hx ha using aux
  refine ⟨⟨x,hx⟩,fun k n h => ?_⟩
  have he : Ultrafield.mk (u := Ulim) (F := fun _ => ℚ) (fun i => (x i k:ℚ)) =
      Ultrafield.mk (f n).rep := h.trans (Ultrafield.mk_rep _).symm
  obtain ⟨i,hi,hu⟩ := ((Ultrafield.mk_eq_mk.mp he).and
    (show ∀ᶠ i in Ulim, n ≤ i from Ultrafilter.of_le _ (eventually_ge_atTop n))).exists
  exact ha i k n hu hi

lemma Run.escape (r : Run ℓ K j) {s : Set L} (hs : s.Finite) :
    ∃ x : Sample r, ∀ i, Transcendental (IntermediateField.adjoin ℚ s) (x.val i) := by
  let E := IntermediateField.adjoin ℚ s
  have : Countable E := Cardinal.mk_le_aleph0_iff.mp
    ((IntermediateField.cardinalMk_adjoin_le ℚ s).trans
      (max_le (max_le Cardinal.mk_le_aleph0 hs.countable.le_aleph0) le_rfl))
  obtain ⟨f,hf⟩ := (Algebraic.countable E L).exists_eq_range ⟨0,isAlgebraic_zero⟩
  obtain ⟨x,hx⟩ := r.fresh f
  refine ⟨x,fun i he => ?_⟩
  obtain ⟨n,hn⟩ := hf.subset he
  exact hx i n hn.symm

end PowerMoment
