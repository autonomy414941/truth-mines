module

public import TruthMines.Results.AlternatingRank.Averaging
public import TruthMines.Results.AlternatingRank.Form
public import TruthMines.Results.AlternatingRank.XorRank

/-! The improved comparison applied to the real communication matrix. -/

@[expose] public section

namespace TruthMines.AlternatingRank

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [CharP K 2]

/-- Queries charged to a single drop from degree k+2. -/
def charge (b k : ℕ) := (8^(k/2) * 2^(k%2) * (2^k * b)) / 3^(k/2)

theorem extended_rank (f : Bits ι → Bit) (l : List (ι → K))
    (φ : Bit →+* K) (h : Degree f (l.length+2)) (b : ℕ)
    (hb : (xorTable f).rank ≤ 2^b) :
    (gram (φ ∘ f) l).rank ≤ charge b l.length := by
  have hc : ∀ s : Fin l.length → Finset ι,
      (form (φ ∘ f) l.length (point K ∘ s)).rank ≤ 2^l.length * b := by
    intro s
    let w := List.ofFn (point Bit ∘ s)
    have hw : w.length = l.length := List.length_ofFn
    have hh := binary_contraction f w (by rw [hw]; exact h) b hb
    have he : (fun v => φ ∘ v) ∘ (point Bit ∘ s) = point K ∘ s := by
      funext i j
      simp only [Function.comp_apply, point_apply, apply_ite φ, map_one, map_zero]
    rw [form_apply, ← he, ← List.map_ofFn, ← gram_map, Matrix.rank_map]
    rwa [hw] at hh
  have ht := binary_max (form (φ ∘ f) l.length) l.get _ hc
  rw [form_apply, List.ofFn_get, mul_comm (3^_)] at ht
  exact (Nat.le_div_iff_mul_le (by positivity : 0 < 3^(l.length/2))).mpr ht

end TruthMines.AlternatingRank
