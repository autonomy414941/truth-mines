import TruthMines.MetricTSPFourThirds.CycleBijection

/-!
# Open-Chain Costs, Metric Shortcut Telescoping, and Nodup-List Hamiltonian Cycles

General infrastructure connecting duplicate-free vertex lists `L : List (Fin n)` of length `n`
to `SimpleGraph.Walk.IsHamiltonianCycle` in `(⊤ : SimpleGraph (Fin n))`, together with
`chainCost` append/reversal identities and triangle-inequality telescoping bounds.
-/

set_option autoImplicit false

namespace TruthMines.MetricTSPFourThirds

/-- Open-chain edge cost `∑_{r=0}^{|L|-2} c(L[r], L[r+1])` along a vertex list. -/
noncomputable def chainCost {n : ℕ} (c : Sym2 (Fin n) → ℝ) : List (Fin n) → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => c s(x, y) + chainCost c (y :: rest)

lemma head_append_left {α : Type*} (L₁ L₂ : List α) (h₁ : L₁ ≠ []) :
    (L₁ ++ L₂).head (List.append_ne_nil_of_left_ne_nil h₁ L₂) = L₁.head h₁ := by
  cases L₁ with
  | nil => exact absurd rfl h₁
  | cons _ _ => rfl

lemma getLast_append_right {α : Type*} :
    ∀ (L₁ L₂ : List α) (h₂ : L₂ ≠ []),
      (L₁ ++ L₂).getLast (List.append_ne_nil_of_right_ne_nil L₁ h₂) = L₂.getLast h₂
  | [], _, _ => by simp
  | x :: xs, L₂, h₂ => by
    have hne : xs ++ L₂ ≠ [] := List.append_ne_nil_of_right_ne_nil xs h₂
    simp only [List.cons_append, List.getLast_cons hne]
    exact getLast_append_right xs L₂ h₂

lemma chainCost_append_cons {n : ℕ} (c : Sym2 (Fin n) → ℝ) :
    ∀ (L₁ : List (Fin n)) (h₁ : L₁ ≠ []) (a : Fin n) (rest : List (Fin n)),
      chainCost c (L₁ ++ a :: rest) =
        chainCost c L₁ + c s(L₁.getLast h₁, a) + chainCost c (a :: rest)
  | [], h₁, _, _ => absurd rfl h₁
  | [x], _, a, rest => by simp [chainCost]
  | x :: y :: tl, _, a, rest => by
    have hne : y :: tl ≠ [] := List.cons_ne_nil y tl
    have ih := chainCost_append_cons c (y :: tl) hne a rest
    simp only [List.cons_append, chainCost, List.getLast_cons hne] at ih ⊢
    linarith

lemma chainCost_append {n : ℕ} (c : Sym2 (Fin n) → ℝ)
    (L₁ L₂ : List (Fin n)) (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []) :
    chainCost c (L₁ ++ L₂) =
      chainCost c L₁ + c s(L₁.getLast h₁, L₂.head h₂) + chainCost c L₂ := by
  cases L₂ with
  | nil => exact absurd rfl h₂
  | cons a rest => exact chainCost_append_cons c L₁ h₁ a rest

lemma chainCost_reverse {n : ℕ} (c : Sym2 (Fin n) → ℝ) :
    ∀ (L : List (Fin n)), chainCost c L.reverse = chainCost c L
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    have hrev_ne : (y :: rest).reverse ≠ [] := by simp
    have hlast : (y :: rest).reverse.getLast hrev_ne = y := by simp
    rw [List.reverse_cons,
      chainCost_append_cons c (y :: rest).reverse hrev_ne x [],
      hlast, chainCost_reverse c (y :: rest), Sym2.eq_swap]
    simp [chainCost]
    ring

lemma dist_getLast_le_chainCost_add {n : ℕ} {c : Sym2 (Fin n) → ℝ} (hc : IsMetric c) :
    ∀ (L : List (Fin n)) (hL : L ≠ []) (z : Fin n),
      c s(L.getLast hL, z) ≤ chainCost c L + c s(L.head hL, z)
  | [], hL, _ => absurd rfl hL
  | [x], _, z => by simp [chainCost]
  | x :: y :: rest, _, z => by
    have hne : y :: rest ≠ [] := List.cons_ne_nil y rest
    have ih := dist_getLast_le_chainCost_add hc (y :: rest) hne z
    have htri : c s(y, z) ≤ c s(x, y) + c s(x, z) := by
      have h := hc.2 y x z
      rwa [Sym2.eq_swap (a := y) (b := x)] at h
    simp only [List.getLast_cons hne, List.head_cons, chainCost] at ih ⊢
    linarith

lemma dist_head_le_chainCost_add {n : ℕ} {c : Sym2 (Fin n) → ℝ} (hc : IsMetric c)
    (L : List (Fin n)) (hL : L ≠ []) (z : Fin n) :
    c s(z, L.head hL) ≤ chainCost c L + c s(z, L.getLast hL) := by
  have hrev_ne : L.reverse ≠ [] := by simp [hL]
  have h := dist_getLast_le_chainCost_add hc L.reverse hrev_ne z
  have hlast : L.reverse.getLast hrev_ne = L.head hL := List.getLast_reverse hrev_ne
  have hhead : L.reverse.head hrev_ne = L.getLast hL := List.head_reverse hrev_ne
  rw [hlast, hhead, chainCost_reverse] at h
  rwa [Sym2.eq_swap (a := z), Sym2.eq_swap (a := z)]

lemma chainCost_eq_sum_finRange {n : ℕ} (c : Sym2 (Fin n) → ℝ) :
    ∀ (L : List (Fin n)),
      chainCost c L =
        ((List.finRange (L.length - 1)).map (fun i =>
          c s(L[i.1]'(by have := i.2; omega), L[i.1 + 1]'(by have := i.2; omega)))).sum
  | [] => by simp [chainCost]
  | [_] => by simp [chainCost]
  | x :: y :: [] => by simp [chainCost]
  | x :: y :: z :: tl => by
    have ih := chainCost_eq_sum_finRange c (y :: z :: tl)
    rw [chainCost, ih]
    have hsplit :
        ((List.finRange ((x :: y :: z :: tl).length - 1)).map (fun i =>
          c s((x :: y :: z :: tl)[i.1]'(by have := i.2; omega),
              (x :: y :: z :: tl)[i.1 + 1]'(by have := i.2; omega)))) =
        c s(x, y) ::
          ((List.finRange ((y :: z :: tl).length - 1)).map (fun i =>
            c s((y :: z :: tl)[i.1]'(by have := i.2; omega),
                (y :: z :: tl)[i.1 + 1]'(by have := i.2; omega)))) := by
      refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
      cases idx with
      | zero => simp
      | succ r => simp
    rw [hsplit, List.sum_cons]

/-- Any duplicate-free list `L : List (Fin n)` of length `n` (`3 ≤ n`) defines a Hamiltonian cycle
in `(⊤ : SimpleGraph (Fin n))` of cost `chainCost c L + c s(L.getLast, L.head)`. -/
theorem exists_hamiltonianCycle_of_nodup_list {n : ℕ} (hn : 3 ≤ n)
    (L : List (Fin n)) (hNodup : L.Nodup) (hLen : L.length = n) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧
      ∀ c : Sym2 (Fin n) → ℝ,
        tourCost c w =
          chainCost c L +
            c s(L.getLast (by intro h; simp [h] at hLen; omega),
                L.head (by intro h; simp [h] at hLen; omega)) := by
  have hne : L ≠ [] := by intro h; simp [h] at hLen; omega
  let f : Fin n → Fin n := fun k => L[k.1]'(by rw [hLen]; exact k.2)
  have hf_inj : Function.Injective f := by
    intro a b hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp hab)
  let σ : Fin n ≃ Fin n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ : ∀ k : Fin n, σ k = f k := fun k => Equiv.ofBijective_apply _ _ k
  refine ⟨vertAt hn σ 0, tourOfEquiv hn σ, isHamiltonianCycle_tourOfEquiv hn σ, fun c => ?_⟩
  rw [tourCost_tourOfEquiv hn c σ]
  dsimp only [cycPermCost]
  rw [← list_sum_map_finRange]
  let g : ℕ → ℝ := fun idx =>
    if h : idx < n then c s(σ ⟨idx, h⟩, σ (cycNext hn ⟨idx, h⟩)) else 0
  have hmap1 :
      (List.finRange n).map (fun k => c s(σ k, σ (cycNext hn k))) =
        (List.range n).map g := by
    rw [← List.map_coe_finRange_eq_range, List.map_map]
    refine List.map_congr_left fun k _ => ?_
    dsimp [Function.comp, g]
    simp [k.2]
  rw [hmap1]
  have hn_eq : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hn_eq, List.range_succ]
  simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  rw [chainCost_eq_sum_finRange c L]
  congr 1
  · refine congrArg List.sum (List.ext_getElem (by simp [hLen]) fun idx h1 h2 => ?_)
    have hlt_sub : idx < n - 1 := by simpa using h1
    have hi1 : idx + 1 < n := by omega
    have hi0 : idx < n := by omega
    simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
    dsimp only [g]
    simp only [hi0, ↓reduceDIte]
    rw [cycNext_of_lt hn ⟨idx, hi0⟩ hi1, hσ, hσ]
    rfl
  · have hlast_lt : n - 1 < n := by omega
    have hnot : ¬ ((n - 1) + 1 < n) := by omega
    dsimp only [g]
    simp only [hlast_lt, ↓reduceDIte]
    rw [cycNext_of_not_lt hn ⟨n - 1, hlast_lt⟩ hnot, hσ, hσ]
    dsimp only [f]
    have hhead : L[0]'(by omega) = L.head hne := (List.head_eq_getElem hne).symm
    have hlast : L[n - 1]'(by omega) = L.getLast hne := by
      rw [List.getLast_eq_getElem hne]
      congr 1
      omega
    rw [hlast, hhead]

end TruthMines.MetricTSPFourThirds
