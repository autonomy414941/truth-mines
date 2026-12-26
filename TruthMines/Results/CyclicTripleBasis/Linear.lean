module

public import TruthMines.Results.CyclicTripleBasis.Accuracy
public import TruthMines.Results.CyclicTripleBasis.Primes
public import TruthMines.Results.CyclicTripleBasis.Residues
public import TruthMines.Results.CyclicTripleBasis.LinearImages

/-! # Private linear blocks -/

@[expose] public section

open Finset

namespace TruthMines.Results.CyclicTripleBasis

variable {T : Type} [Fintype T]

private theorem linear_block {d : T → Col} (hd : Independent d)
    {ε : ℝ} (hε : 0 < ε) (L : ℕ) :
    ∃ B : Block T, L ≤ Fintype.card B.U ∧ B.Rich ε ∧
      (∀ i w, ((outputs (overlap B.A i i w)).card : ℝ) ≤ ε * B.q) ∧
      (∀ p : ThreePairs T, Aligned d p.1 → Aligned d p.2.1 → Aligned d p.2.2 →
        ((outputs (concurrence B.A p)).card : ℝ) ≤ ε * (B.q : ℝ) ^ 2) := by
  let c (x : T × T × T) := complexity (triMat (d x.1) (d x.2.1) (d x.2.2))
  let C := univ.sup c + 1
  have hc (i j k : T) : c (i, j, k) ≤ C := (le_sup (mem_univ _)).trans (Nat.le_succ _)
  obtain ⟨R, hL, hr, hR, hacc⟩ := choose_scale C 3 L 32 hε
  obtain ⟨s, p, hp⟩ := exists_scale (Fin 3) C R (Nat.succ_pos _)
  let q := ∏ j, p j
  have hsmall : s.N ^ 3 ≤ q := by
    simpa [q] using prod_le_prod (s := univ) (f := fun _ : Fin 3 => s.N) (g := p)
      (fun j _ => (hp j).above.le)
  have hlarge : q ≤ s.top ^ 3 := by
    simpa [q] using prod_le_prod (s := univ) (f := p) (g := fun _ : Fin 3 => s.top)
      (fun j _ => (hp j).below.le)
  have hn := s.npos
  have hq : 0 < q := lt_of_lt_of_le (by positivity) hsmall
  obtain ⟨e⟩ := rows_cyclic p (fun i => (hp i).1.pos)
    (fun i j h => (hp i).coprime (hp j) (p.injective.ne h))
  let A := linPoint (N := s.N) p d
  let B : Block T := ⟨q, Fin s.N, inferInstance, hq, ⟨⟨0, hn⟩⟩,
    by simpa using hsmall, fun i u => e (A i u)⟩
  have h32 : (32 : ℝ) ≤ ε * s.N := by
    have := hR.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr s.le_N) hε.le)
    exact_mod_cast this
  have hnq : (s.N : ℝ) ^ 3 ≤ q := by exact_mod_cast hsmall
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · change L ≤ Fintype.card (Fin s.N)
    simpa using hL.trans s.le_N
  · intro i j k hij hik hjk
    change (1 - ε) * q ≤ (sumCount (fun i u => e (A i u)) i j k : ℝ)
    rw [sumCount_map, sumCount_inj (lin_injective s hp hd hc i j k hij hik hjk),
      Fintype.card_fin]
    exact (hacc s q hlarge).trans (by gcongr; omega)
  · intro i w
    change ((outputs (overlap (fun i u => e (A i u)) i i w)).card : ℝ) ≤ ε * q
    rw [overlap_map]
    apply (Nat.cast_le.mpr (lin_flat p d i w)).trans
    push_cast
    apply le_trans _ (mul_le_mul_of_nonneg_left hnq hε.le)
    nlinarith [mul_le_mul_of_nonneg_right h32 (sq_nonneg (s.N : ℝ))]
  · intro t h₁ h₂ h₃
    change ((outputs (concurrence (fun i u => e (A i u)) t)).card : ℝ) ≤ ε * (q : ℝ) ^ 2
    rw [concurrence_map]
    have : NeZero (p 2) := ⟨(hp 2).1.ne_zero⟩
    apply (Nat.cast_le.mpr (lin_joint p d h₁ h₂ h₃)).trans
    have hh := (hp 2).below.le.trans (s.top_le (by omega))
    push_cast
    calc
      _ ≤ (2 * s.N : ℝ) ^ 3 * (2 * s.N : ℝ) ^ 2 := by gcongr; exact_mod_cast hh
      _ = 32 * (s.N : ℝ) ^ 5 := by ring
      _ ≤ ε * s.N * (s.N : ℝ) ^ 5 := by gcongr
      _ = ε * ((s.N : ℝ) ^ 3) ^ 2 := by ring
      _ ≤ _ := by gcongr

theorem feasible_flat (i w : T) (hi : i ≠ w) :
    Feasible (.inl ⟨(i, i, w), hi, hi⟩) := by
  intro ε hε L
  obtain ⟨d, hd⟩ := independent_columns (T := T)
  obtain ⟨B, hL, hB, hf, _⟩ := linear_block hd hε L
  exact ⟨B, hL, hB, hf i w⟩

theorem feasible_separate (p : ThreePairs T) (hp : Separate p) :
    Feasible (.inr ⟨p, hp⟩) := by
  intro ε hε L
  obtain ⟨d, hd, h₁, h₂, h₃⟩ := concurrent_planes p hp
  obtain ⟨B, hL, hB, _, hj⟩ := linear_block hd hε L
  exact ⟨B, hL, hB, hj p h₁ h₂ h₃⟩

end TruthMines.Results.CyclicTripleBasis
