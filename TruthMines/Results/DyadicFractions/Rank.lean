module

public import TruthMines.Results.DyadicFractions.Minors
public import TruthMines.Results.DyadicFractions.Shortening

/-!
# Maximal recurrent systems of equations

The equations have polynomial coefficients in the moving point.
Maximality is measured by generic rank, with all equations having
to hold on the same infinite subsequence.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open Matrix
variable {V K : Type} [Fintype V] [Field K] {z : ℕ → K} {w : ℕ → V → K} {B : ℕ}

variable {r : ℕ} {H : SystemOf V r K[X]} {c : Fin r → V}

def atX (H : SystemOf V r K[X]) (x : K) : SystemOf V r K :=
  fun v i => (H v i).eval x

omit [Fintype V] in
theorem atX_minor (H : SystemOf V r K[X]) (x : K) (c : Fin r → V) :
    minor (atX H x) c = (minor H c).eval x :=
  (minor_map (Polynomial.evalRingHom x) H c).symm

def Repeats (z : ℕ → K) (w : ℕ → V → K) (H : SystemOf V r K[X]) :=
  Full H ∧ ∃ᶠ n in atTop, Null (atX H (z n)) (w n)

def MaximalRank (z : ℕ → K) (w : ℕ → V → K) (r : ℕ) :=
  ∀ s (G : SystemOf V s K[X]), Repeats z w G → s ≤ r

theorem maximal_exists (z : ℕ → K) (w : ℕ → V → K) :
    ∃ (r : ℕ) (H : SystemOf V r K[X]), MaximalRank z w r ∧ Repeats z w H := by
  let P (r : ℕ) := ∃ H : SystemOf V r K[X], Repeats z w H
  have hp : P 0 := by
    refine ⟨0,⟨Fin.elim0,?_⟩,Frequently.of_forall fun _ i => Fin.elim0 i⟩
    rw [minor,Matrix.det_isEmpty]
    exact one_ne_zero
  have hb (s : ℕ) (G : SystemOf V s K[X]) (h : Repeats z w G) : s ≤ Fintype.card V := by
    obtain ⟨_,hg⟩ := h.1
    simpa using Fintype.card_le_of_injective _ (minor_injective hg)
  obtain ⟨H,h⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card V)) hp
  refine ⟨_,H,?_,h⟩
  intro s G hs
  exact le_of_not_gt fun he => Nat.findGreatest_is_greatest he (hb s G hs) ⟨G,hs⟩

def insertRow (H : SystemOf V r K[X]) (F : V → K[X]) : SystemOf V (r+1) K[X] :=
  fun v => Fin.cons (F v) (H v)

omit [Fintype V] in
theorem insert_det {F : V → K[X]} (hf : ∀ i, F (c i) = 0) (v : V) :
    minor (insertRow H F) (Fin.cons v c) = F v * minor H c := by
  let M := square (insertRow H F) (Fin.cons v c)
  change M.det = _
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  have he : M.submatrix Fin.succ (Fin.succAbove 0) = square H c := by
    ext i j
    simp [M,square,insertRow]
  rw [he]
  simp [M,square,insertRow,hf,minor]

theorem MaximalRank.vanish (hm : MaximalRank z w r) (hc : minor H c ≠ 0)
    {F : V → K[X]} (hf : ∀ i, F (c i) = 0)
    (h : ∃ᶠ n in atTop, Null (atX H (z n)) (w n) ∧ pairing (w n) F (z n) = 0) (v : V) :
    F v = 0 := by
  by_contra hn
  have hu : Full (insertRow H F) :=
    ⟨Fin.cons v c,by rw [insert_det hf]; exact mul_ne_zero hn hc⟩
  apply Nat.not_succ_le_self r
  apply hm _ _ ⟨hu,?_⟩
  refine h.mono fun n hh => ?_
  intro i
  cases i using Fin.cases with
  | zero => simpa only [atX,insertRow,pairing,Fin.cons_zero] using hh.2
  | succ i => simpa only [atX,insertRow,Fin.cons_succ] using hh.1 i

end TruthMines.DyadicFractions
