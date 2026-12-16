module

public import TruthMines.DiscreteCircle.Chains
import TruthMines.DiscreteCircle.Encoding

/-!
# Reduction from arbitrary distance profiles to the finite hull

Distances to consecutive anchors differ by one in a bipartite graph.
They also differ by one along every edge. Here we permit arbitrary
profiles with these two properties. They need only have the specified
values along the rim. In particular there is no antipodal equality
assumption off the rim.

We clip the first entry preserving parity, then impose upper and
lower bounds from that entry and its prescribed opposite. The
result is a profile recorded by the finite hull.
-/

@[expose] public section

namespace TruthMines.DiscreteCircle

/-- Distance along a half-cycle. The distances from the opposite
half-cycle to the same anchors are n minus this value. -/
def along (i j : ℕ) := (i-j) + (j-i)

/-- No condition on the size of the vertex set or the heights.
Only finitely many labels occur in any one chain. -/
def ProfileFilling (n m a : ℕ) : Prop :=
  ∃ (d : ℕ → ℕ → ℕ) (u v : ℕ → ℕ) (Q : List Square),
    u n = v 0 ∧ v n = u 0 ∧
    (∀ x i, i < n → UnitStep (d x i) (d x (i+1))) ∧
    (∀ i ≤ n, ∀ j ≤ n, d (u i) j = along i j ∧ d (v i) j = n - along i j) ∧
    (∀ q ∈ Q, ∀ j ≤ n,
      UnitStep (d q.a j) (d q.b j) ∧ UnitStep (d q.b j) (d q.c j) ∧
      UnitStep (d q.c j) (d q.d j) ∧ UnitStep (d q.d j) (d q.a j)) ∧
    (∀ w, Skew w → total w Q = m * (segment w u n + segment w v n)) ∧
    Q.length = a

variable {n m a i j x : ℕ}

private theorem first (hi : i ≤ n) (hj : j ≤ n) :
    height n (rise i) j = along i j := by
  induction n generalizing i j with
  | zero =>
    have : i = 0 := by omega
    have : j = 0 := by omega
    simp_all [along, height]
  | succ n ih =>
    cases i with
    | zero =>
      rw [show rise 0 = 2*rise 0 by rfl]
      cases j with
      | zero => rw [even_zero, ih (by omega) (by omega)]
      | succ j =>
        rw [even_succ, ih (by omega) (by omega)]
        unfold along
        omega
    | succ i =>
      rw [rise_succ]
      cases j with
      | zero =>
        rw [odd_zero, ih (by omega) (by omega)]
        unfold along
        omega
      | succ j =>
        rw [odd_succ, ih (by omega) (by omega)]
        unfold along
        omega

private theorem second (hi : i ≤ n) (hj : j ≤ n) :
    height n (fall n i) j = n - along i j := by
  induction n generalizing i j with
  | zero => simp [height]
  | succ n ih =>
    cases i with
    | zero =>
      rw [fall_zero, first (le_refl _) hj]
      unfold along
      omega
    | succ i =>
      rw [fall_succ]
      cases j with
      | zero =>
        rw [even_zero, ih (by omega) (by omega)]
        unfold along
        omega
      | succ j =>
        rw [even_succ, ih (by omega) (by omega)]
        unfold along
        omega

private def clip (n x : ℕ) : ℕ := min x (n - (x+n)%2)

private theorem clip_le (n x : ℕ) : clip n x ≤ n := by
  unfold clip
  omega

private theorem clip_eq (h : x ≤ n) : clip n x = x := by
  unfold clip
  omega

private theorem clip_parity (hn : 0 < n) (x : ℕ) : clip n x % 2 = x % 2 := by
  unfold clip
  omega

private def capped (n : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  min (f i) (min (clip n (f 0) + i) (n - clip n (f 0) + (n-i)))

private theorem clip_step (hn : 0 < n) {x y : ℕ} (h : UnitStep x y) :
    UnitStep (clip n x) (clip n y) := by
  unfold UnitStep clip at *
  omega

private theorem min_step {u v s t : ℕ} (h : UnitStep u v) (g : UnitStep s t)
    (hp : u%2 = s%2) : UnitStep (min u s) (min v t) := by
  unfold UnitStep at *
  omega

private theorem parity {f : ℕ → ℕ} (hf : ∀ i, i < n → UnitStep (f i) (f (i+1)))
    (hi : i ≤ n) : f i % 2 = (f 0 + i) % 2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have := hf i (by omega)
    specialize ih (by omega)
    unfold UnitStep at *
    omega

private theorem capped_step (hn : 0 < n) {f g : ℕ → ℕ}
    (hf : ∀ i, i < n → UnitStep (f i) (f (i+1)))
    (h₀ : UnitStep (f 0) (g 0)) (hi : i ≤ n) (he : UnitStep (f i) (g i)) :
    UnitStep (capped n f i) (capped n g i) := by
  have hc := clip_step hn h₀
  have := clip_le n (g 0)
  have hp := parity hf hi
  have := clip_parity hn (f 0)
  have := clip_le n (f 0)
  unfold capped
  apply min_step he
  · apply min_step
    all_goals unfold UnitStep at *; omega
  · omega

private theorem capped_valid (hn : 0 < n) {f : ℕ → ℕ}
    (hf : ∀ i, i < n → UnitStep (f i) (f (i+1))) (hi : i < n) :
    UnitStep (capped n f i) (capped n f (i+1)) := by
  have hp := parity hf hi.le
  have := clip_parity hn (f 0)
  have := clip_le n (f 0)
  unfold capped
  apply min_step (hf _ hi)
  · apply min_step
    all_goals try unfold UnitStep
    all_goals omega
  · omega

private def project (n : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  max (along (clip n (f 0)) i) (capped n f i)

private theorem max_step {u v s t : ℕ} (h : UnitStep u v) (g : UnitStep s t)
    (hp : u%2 = s%2) : UnitStep (max u s) (max v t) := by
  unfold UnitStep at *
  omega

private theorem matching (hn : 0 < n) {f : ℕ → ℕ}
    (hf : ∀ i, i < n → UnitStep (f i) (f (i+1))) (hi : i ≤ n) :
    along (clip n (f 0)) i % 2 = capped n f i % 2 := by
  have hp := parity hf hi
  have := clip_parity hn (f 0)
  have := clip_le n (f 0)
  unfold capped along
  omega

private theorem project_step (hn : 0 < n) {f g : ℕ → ℕ}
    (hf : ∀ i, i < n → UnitStep (f i) (f (i+1)))
    (h₀ : UnitStep (f 0) (g 0)) (hi : i ≤ n) (he : UnitStep (f i) (g i)) :
    UnitStep (project n f i) (project n g i) := by
  apply max_step _ (capped_step hn hf h₀ hi he) (matching hn hf hi)
  have := clip_step hn h₀
  unfold UnitStep along at *
  omega

private theorem project_valid (hn : 0 < n) {f : ℕ → ℕ}
    (hf : ∀ i, i < n → UnitStep (f i) (f (i+1))) (hi : i < n) :
    UnitStep (project n f i) (project n f (i+1)) := by
  apply max_step _ (capped_valid hn hf hi) (matching hn hf hi.le)
  unfold UnitStep along
  omega

private theorem project_ends (n : ℕ) (f : ℕ → ℕ) :
    project n f 0 + project n f n = n := by
  have := clip_le n (f 0)
  have : clip n (f 0) ≤ f 0 := Nat.min_le_left _ _
  unfold project capped along
  simp only [Nat.add_zero, Nat.sub_zero, Nat.sub_self, Nat.zero_sub]
  omega

private theorem project_first {f : ℕ → ℕ} (hi : i ≤ n)
    (h : ∀ j ≤ n, f j = along i j) (hj : j ≤ n) : project n f j = along i j := by
  unfold project capped
  rw [h _ hj, h _ (Nat.zero_le _)]
  rw [clip_eq (by unfold along; omega)]
  unfold along
  omega

private theorem project_second {f : ℕ → ℕ} (hi : i ≤ n)
    (h : ∀ j ≤ n, f j = n - along i j) (hj : j ≤ n) : project n f j = n - along i j := by
  unfold project capped
  rw [h _ hj, h _ (Nat.zero_le _)]
  rw [clip_eq (by unfold along; omega)]
  unfold along
  omega

private def change (p : ℕ → ℕ) (q : Square) : Square := ⟨p q.a, p q.b, p q.c, p q.d⟩

private theorem pull_segment (n : ℕ) (w : Weight) (p u r : ℕ → ℕ)
    (h : ∀ i ≤ n, p (u i) = r i) :
    segment (fun x y ↦ w (p x) (p y)) u n = segment w r n := by
  unfold segment
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  dsimp only
  rw [h _ (by omega), h _ (by omega)]

/-- The extra diagonal edges in the finite graph suffice for working
with arbitrary profiles. In particular we need not assume any upper
bound on distances away from the boundary. -/
theorem profile_iff (hn : 0 < n) :
    ProfileFilling n m a ↔ Possible n m a := by
  constructor
  · rintro ⟨d, u, v, Q, _, _, hd, he, hv, hw, hlen⟩
    let p (x : ℕ) := encode n (project n (d x))
    have step {x y : ℕ} (h : ∀ i ≤ n, UnitStep (d x i) (d y i)) :
        Adj n (p x) (p y) := by
      refine ⟨encode_lt _ _, encode_lt _ _, ?_⟩
      intro i hi
      have valid (x : ℕ) (j : ℕ) (hj : j < n) := project_valid hn (hd x) hj
      unfold p
      rw [recover (valid x) (project_ends _ _) hi, recover (valid y) (project_ends _ _) hi]
      exact project_step hn (hd x) (h _ (Nat.zero_le _)) hi (h _ hi)
    have hu (i : ℕ) (hi : i ≤ n) : p (u i) = rise i := by
      have h : rise i < 2^n := by
        have h₁ := Nat.pow_le_pow_right (n := 2) (by decide) hi
        have h₂ := Nat.two_pow_pos i
        unfold rise
        omega
      exact (encode_congr (fun j hj ↦ (project_first hi
        (fun k hk ↦ (he i hi k hk).1) hj).trans (first hi hj).symm)).trans (encode_height h)
    have hf (i : ℕ) (hi : i ≤ n) : p (v i) = fall n i := by
      have h : fall n i < 2^n := by
        have := Nat.two_pow_pos n
        have := Nat.two_pow_pos i
        unfold fall
        omega
      exact (encode_congr (fun j hj ↦ (project_second hi
        (fun k hk ↦ (he i hi k hk).2) hj).trans (second hi hj).symm)).trans (encode_height h)
    refine ⟨Q.map (change p), ⟨?_, ?_⟩, (List.length_map _).trans hlen⟩
    · intro q hq
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      exact ⟨step fun i hi ↦ (hv r hr i hi).1, step fun i hi ↦ (hv r hr i hi).2.1,
        step fun i hi ↦ (hv r hr i hi).2.2.1, step fun i hi ↦ (hv r hr i hi).2.2.2⟩
    · intro w hs
      rw [total, List.map_map]
      have h := hw (fun x y ↦ w (p x) (p y)) (fun _ _ ↦ hs _ _)
      rw [pull_segment n w p u rise hu, pull_segment n w p v (fall n) hf] at h
      exact h
  · rintro ⟨Q, ⟨hv, hw⟩, hl⟩
    refine ⟨height n, rise, fall n, Q, rfl, fall_last n, fun x _ hi ↦ consecutive x hi, ?_, ?_, hw, hl⟩
    · exact fun _ hi _ hj ↦ ⟨first hi hj, second hi hj⟩
    · intro q hq i hi
      obtain ⟨h, j, k, l⟩ := hv _ hq
      exact ⟨h.2.2 _ hi, j.2.2 _ hi, k.2.2 _ hi, l.2.2 _ hi⟩

end TruthMines.DiscreteCircle
