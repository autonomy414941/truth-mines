module

public import TruthMines.Results.UndirectedCirculants.Shift
public import TruthMines.Results.UndirectedCirculants.Padding


/-! # Obtaining the exact graph parameters from the lift -/

@[expose] public section

open Finset TruthMines.Results.CirculantBases TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open Filter
open scoped Classical

namespace TruthMines.Results.UndirectedCirculants

variable {d n k t w W M : ℕ}

private lemma far [NeZero n] {S : Finset (ZMod n)} (hs : S.card = d+1)
    (hn : (d+1)^k < n) : ¬ CirculantBases.Reaches k S := by
  intro h
  let f (z : Fin k → S) := ∑ i, (z i).val
  have he : Function.Surjective f := by
    intro x
    obtain ⟨y,hy,hx⟩ := h x
    exact ⟨fun i => ⟨y i,hy i⟩,hx⟩
  have := Fintype.card_le_of_surjective f he
  rw [ZMod.card, Fintype.card_fun, Fintype.card_coe, hs, Fintype.card_fin] at this
  exact hn.not_ge this

theorem graph [NeZero w] {a : Fin t → ZMod w} (ha : Restricted (k+1) 2 w a)
    (hk : 0 < k) (hs : Spread (k+1) t M W)
    (hd : 2*t*W ≤ d) (he : 2 ∣ M) (hm : (d+1)^k < M) :
    Circulant (k+1) 2 d (w*M) := by
  have hM : d+1 < M := (Nat.le_self_pow hk.ne' _).trans_lt hm
  have : NeZero M := ⟨by omega⟩
  have hmn : M ≤ w*M := Nat.le_mul_of_pos_left _ (NeZero.pos _)
  obtain ⟨b,hb,hc⟩ := free_lift ha hs (by omega)
  obtain ⟨S,hz,hcard,hsym,hj⟩ := pad b hb (d := d)
    (by simpa only [Fintype.card_prod, Fintype.card_fin, ← mul_assoc] using hd)
    (dvd_mul_of_dvd_right he _) (by omega)
  refine ⟨S,hz,hcard,⟨fun _ => rfl,fun _ => hsym⟩,?_,far hcard (hm.trans_le hmn)⟩
  intro x
  obtain ⟨e,s,hy⟩ := hc x
  refine ⟨fun i => (sign (s i) : ZMod (w*M)) * b (e i), ?_, hy⟩
  intro i
  change (sign (s i) : ZMod (w*M)) * b (e i) ∈ S
  unfold sign
  split
  · simpa using hj (e i)
  · simpa using hsym _ (hj (e i))

/-- The gap to the nearest admissible scale is bounded. -/
theorem choose_scale (m B k : ℕ) (hm : 0 < m) (N : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∃ X : ℕ, N < X ∧ B < X ∧ m*(X+B) ≤ d ∧
      d ≤ m*(X+(B+1)) ∧ (d+1)^k < X^(k+1) := by
  let K := N + B + (2*m)^k + 1
  filter_upwards [eventually_ge_atTop ((K+B)*m)] with d hd
  have hl := (Nat.le_div_iff_mul_le hm).mpr hd
  let X := d / m - B
  have hx : K ≤ X := by unfold X; omega
  have hx' : X+B = d/m := by unfold X; omega
  have hu : d+1 ≤ m*(X+(B+1)) := by
    rw [← add_assoc, hx', mul_comm m]
    exact (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
  unfold K at hx
  refine ⟨X, by omega, by omega, ?_, by omega, ?_⟩
  · rw [hx']
    exact Nat.mul_div_le _ _
  have hh : d+1 ≤ (2*m)*X := hu.trans (by
    rw [mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left m (by omega))
  apply (Nat.pow_le_pow_left hh k).trans_lt
  rw [mul_pow, pow_succ' X]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)

end TruthMines.Results.UndirectedCirculants
