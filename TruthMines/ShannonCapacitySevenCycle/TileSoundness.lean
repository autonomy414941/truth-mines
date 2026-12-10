import TruthMines.ShannonCapacitySevenCycle.EvaluatorSoundness

/-!
# Soundness of `2D` Horner-Kronecker Polynomial Tile Verification and Tile Coverage

Proves the algebraic and combinatorial soundness of `checkProductTile` and `checkTileListCovers`:

1. Base-`Base` Horner polynomial evaluation (`evalBase`), coefficient extraction without carry
   (`evalBase_div_pow_mod`), `zipAddList` / `zipSubList` homomorphisms, and single-monomial bit
   clearing (`evalBase_set_zero_add_pow`).
2. Cauchy convolution (`polyMul`) and reverse-degree dot-product extraction (`revConvDot`),
   certifying that `((P * W) / X ^ 63) % X` computes the exact inner product of `64` indicator
   coefficients against `64` base-`B` lane polynomials whenever the `64`-coefficient sum is `< X`,
   and that `4`-row `Z = X ^ 128` batching (`dotBatch64`) extracts all four row dot products
   without inter-row carry.
3. Full soundness of `checkProductTile` (`checkProductTile_sound`) and `checkTileListCovers`
   (`checkTileListCovers_sound`).
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

/-! ## List Sum & Indexing Helpers -/

theorem list_getD_eq_getElem {α : Type} (xs : List α) (d : α) {i : ℕ} (hi : i < xs.length) :
    xs.getD i d = xs[i] := by
  simp [List.getD, List.getElem?_eq_getElem hi]

theorem list_sum_map_le {α : Type} (f g : α → ℕ) :
    ∀ {xs : List α}, (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum
  | [], _ => le_refl 0
  | x :: xs, h => by
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h x (List.Mem.head _))
        (list_sum_map_le f g (fun y hy => h y (List.Mem.tail _ hy)))

theorem list_forall_eq_of_le_of_sum_eq {α : Type} (f g : α → ℕ) :
    ∀ {xs : List α},
      (∀ x ∈ xs, f x ≤ g x) →
      (xs.map f).sum = (xs.map g).sum →
      ∀ x ∈ xs, f x = g x
  | [], _, _, _, hx => nomatch hx
  | x :: xs, hle, hsum, y, hy => by
      simp only [List.map_cons, List.sum_cons] at hsum
      have hx_le : f x ≤ g x := hle x (List.Mem.head _)
      have hxs_le : (xs.map f).sum ≤ (xs.map g).sum :=
        list_sum_map_le f g (fun z hz => hle z (List.Mem.tail _ hz))
      rcases List.mem_cons.mp hy with rfl | htail
      · omega
      · exact list_forall_eq_of_le_of_sum_eq f g
          (fun z hz => hle z (List.Mem.tail _ hz)) (by omega) y htail

theorem list_getD_le_sum :
    ∀ (xs : List ℕ) (i : ℕ), xs.getD i 0 ≤ xs.sum
  | [], _ => le_refl 0
  | _ :: _, 0 => by simp [List.getD]
  | _ :: xs, i + 1 => by
      simp only [List.getD_cons_succ, List.sum_cons]
      exact le_trans (list_getD_le_sum xs i) (Nat.le_add_left _ _)

theorem list_mem_le_sum :
    ∀ {xs : List ℕ} {c : ℕ}, c ∈ xs → c ≤ xs.sum
  | [], _, h => nomatch h
  | _ :: xs, _, h => by
      simp only [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | htl
      · exact Nat.le_add_right _ xs.sum
      · exact le_trans (list_mem_le_sum htl) (Nat.le_add_left _ _)

theorem list_take_sum_le :
    ∀ (xs : List ℕ) (k : ℕ), (xs.take k).sum ≤ xs.sum
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | x :: xs, k + 1 => by
      simp only [List.take_succ_cons, List.sum_cons]
      exact Nat.add_le_add_left (list_take_sum_le xs k) x

theorem list_take_sum_succ :
    ∀ (xs : List ℕ) (d : ℕ), (xs.take d).sum + xs.getD d 0 = (xs.take (d + 1)).sum
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | x :: xs, d + 1 => by
      simp only [List.take_succ_cons, List.sum_cons, List.getD_cons_succ]
      rw [Nat.add_assoc, list_take_sum_succ xs d]

/-! ## Base-`Base` Horner Representation (`evalBase`) -/

/-- Little-endian base-`Base` evaluation `∑_{i} cs[i] * Base^i`. -/
def evalBase (Base : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => c + Base * evalBase Base cs

@[simp]
theorem evalBase_nil (Base : ℕ) : evalBase Base [] = 0 := rfl

@[simp]
theorem evalBase_cons (Base c : ℕ) (cs : List ℕ) :
    evalBase Base (c :: cs) = c + Base * evalBase Base cs := rfl

theorem evalBase_replicate_zero (Base : ℕ) :
    ∀ (n : ℕ), evalBase Base (List.replicate n 0) = 0
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, evalBase_replicate_zero Base n]

theorem evalBase_append (Base : ℕ) :
    ∀ (xs ys : List ℕ),
      evalBase Base (xs ++ ys) = evalBase Base xs + Base ^ xs.length * evalBase Base ys
  | [], ys => by simp
  | x :: xs, ys => by
      simp only [List.cons_append, evalBase_cons, evalBase_append Base xs ys, List.length_cons,
        pow_succ']
      ring

theorem evalBase_lt_pow {Base : ℕ} (hB : 0 < Base) :
    ∀ {cs : List ℕ}, (∀ c ∈ cs, c < Base) → evalBase Base cs < Base ^ cs.length
  | [], _ => by simp
  | c :: cs, hcs => by
      simp only [evalBase_cons, List.length_cons, pow_succ']
      have hc : c < Base := hcs c (List.Mem.head _)
      have hrec : evalBase Base cs + 1 ≤ Base ^ cs.length :=
        evalBase_lt_pow hB (fun x hx => hcs x (List.Mem.tail _ hx))
      calc
        c + Base * evalBase Base cs < Base + Base * evalBase Base cs :=
          Nat.add_lt_add_right hc _
        _ = Base * (evalBase Base cs + 1) := by ring
        _ ≤ Base * Base ^ cs.length := Nat.mul_le_mul_left Base hrec

theorem evalBase_div_pow_mod {Base : ℕ} (hB : 0 < Base) :
    ∀ (cs : List ℕ) (idx : ℕ),
      (∀ c ∈ cs, c < Base) →
      (evalBase Base cs / Base ^ idx) % Base = cs.getD idx 0
  | [], _, _ => by simp
  | c :: _, 0, hcs => by
      simp only [evalBase_cons, pow_zero, Nat.div_one, List.getD_cons_zero]
      rw [Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (hcs c (List.Mem.head _))
  | c :: cs, idx + 1, hcs => by
      simp only [evalBase_cons, List.getD_cons_succ]
      have hc : c < Base := hcs c (List.Mem.head _)
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
          Nat.div_eq_zero_iff.mpr (Or.inr hc), Nat.zero_add]
      exact evalBase_div_pow_mod hB cs idx (fun x hx => hcs x (List.Mem.tail _ hx))

private theorem zipAddList_cons_eq (x y : ℕ) (rxs rys : List ℕ) :
    zipAddList (x :: rxs) (y :: rys) = (x + y) :: zipAddList rxs rys := by
  conv_lhs => unfold zipAddList
  dsimp only
  cases h0 : Nat.beq (Nat.add x y) 0
  · rfl
  · have hxy0 : x + y = 0 := Nat.eq_of_beq_eq_true h0
    simp only [↓reduceIte, hxy0]

theorem zipAddList_getD :
    ∀ (xs ys : List ℕ) (i : ℕ),
      (zipAddList xs ys).getD i 0 = xs.getD i 0 + ys.getD i 0
  | [], ys, i => by simp [zipAddList]
  | x :: rxs, [], i => by simp [zipAddList]
  | x :: rxs, y :: rys, i => by
      rw [zipAddList_cons_eq]
      cases i with
      | zero => simp
      | succ i' => simpa using zipAddList_getD rxs rys i'

theorem zipAddList_length :
    ∀ (xs ys : List ℕ), (zipAddList xs ys).length = max xs.length ys.length
  | [], ys => by simp [zipAddList]
  | x :: rxs, [] => by simp [zipAddList]
  | x :: rxs, y :: rys => by
      rw [zipAddList_cons_eq, List.length_cons, zipAddList_length rxs rys]
      simp [Nat.succ_max_succ]

theorem evalBase_zipAddList (Base : ℕ) :
    ∀ (xs ys : List ℕ),
      evalBase Base (zipAddList xs ys) = evalBase Base xs + evalBase Base ys
  | [], ys => by simp [zipAddList]
  | x :: rxs, [] => by simp [zipAddList]
  | x :: rxs, y :: rys => by
      rw [zipAddList_cons_eq]
      simp only [evalBase_cons, evalBase_zipAddList Base rxs rys]
      ring

private theorem zipSubList_cons_eq (x y : ℕ) (rxs rys : List ℕ) :
    zipSubList (x :: rxs) (y :: rys) = (x - y) :: zipSubList rxs rys := by
  conv_lhs => unfold zipSubList
  dsimp only
  cases h0 : Nat.beq (Nat.sub x y) 0
  · rfl
  · have hxy0 : x - y = 0 := Nat.eq_of_beq_eq_true h0
    simp only [↓reduceIte, hxy0]

theorem zipSubList_getD :
    ∀ (xs ys : List ℕ) (i : ℕ),
      (zipSubList xs ys).getD i 0 = xs.getD i 0 - ys.getD i 0
  | [], _, _ => by simp [zipSubList]
  | x :: rxs, [], i => by simp [zipSubList]
  | x :: rxs, y :: rys, i => by
      rw [zipSubList_cons_eq]
      cases i with
      | zero => simp
      | succ i' => simpa using zipSubList_getD rxs rys i'

theorem zipSubList_length :
    ∀ (xs ys : List ℕ), (zipSubList xs ys).length = xs.length
  | [], _ => by simp [zipSubList]
  | x :: rxs, [] => by simp [zipSubList]
  | x :: rxs, _ :: rys => by
      rw [zipSubList_cons_eq, List.length_cons, List.length_cons, zipSubList_length rxs rys]

theorem evalBase_map_range_add (Base : ℕ) (f g : ℕ → ℕ) :
    ∀ (n : ℕ),
      evalBase Base ((List.range n).map (fun i => f i + g i)) =
        evalBase Base ((List.range n).map f) + evalBase Base ((List.range n).map g)
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.map_append, List.map_append, List.map_append,
          evalBase_append, evalBase_append, evalBase_append]
      simp only [List.length_map, List.length_range, List.map_singleton, evalBase_cons,
        evalBase_nil, Nat.mul_zero, Nat.add_zero]
      rw [evalBase_map_range_add Base f g n]
      ring

theorem evalBase_map_range_sub (Base : ℕ) (f g : ℕ → ℕ) :
    ∀ (n : ℕ), (∀ i < n, g i ≤ f i) →
      evalBase Base ((List.range n).map f) =
        evalBase Base ((List.range n).map (fun i => f i - g i)) +
          evalBase Base ((List.range n).map g)
  | 0, _ => by simp
  | n + 1, hle => by
      rw [← evalBase_map_range_add Base (fun i => f i - g i) g (n + 1)]
      congr 1
      apply List.map_congr_left
      intro i hi
      exact (Nat.sub_add_cancel (hle i (List.mem_range.mp hi))).symm

theorem evalBase_map_range_le (Base : ℕ) (f g : ℕ → ℕ) (n : ℕ) (hle : ∀ i < n, g i ≤ f i) :
    evalBase Base ((List.range n).map g) ≤ evalBase Base ((List.range n).map f) := by
  rw [evalBase_map_range_sub Base f g n hle]
  exact Nat.le_add_left _ _

theorem evalBase_map_range_delta (Base : ℕ) (k v : ℕ) :
    ∀ (n : ℕ),
      evalBase Base ((List.range n).map (fun i => if i = k then v else 0)) =
        if k < n then v * Base ^ k else 0
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.map_append, evalBase_append,
          evalBase_map_range_delta Base k v n]
      simp only [List.length_map, List.length_range, List.map_singleton, evalBase_cons,
        evalBase_nil, Nat.mul_zero, Nat.add_zero]
      by_cases hkn : k < n
      · have hne : n ≠ k := by omega
        have hkn1 : k < n + 1 := by omega
        simp [hkn, hne, hkn1]
      · by_cases heq : n = k
        · subst heq
          simp [Nat.mul_comm]
        · have hnot1 : ¬ k < n + 1 := by omega
          simp [hkn, heq, hnot1]

theorem evalBase_replicate_one_mul_sub (X : ℕ) (hX : 2 ≤ X) :
    ∀ (n : ℕ), evalBase X (List.replicate n 1) * (X - 1) = X ^ n - 1
  | 0 => by simp
  | n + 1 => by
      rw [List.replicate_succ, evalBase_cons]
      have hrec := evalBase_replicate_one_mul_sub X hX n
      have h1 : 1 ≤ X ^ n := Nat.one_le_pow _ _ (by omega)
      calc
        (1 + X * evalBase X (List.replicate n 1)) * (X - 1)
            = (X - 1) + X * (evalBase X (List.replicate n 1) * (X - 1)) := by ring
        _ = (X - 1) + X * (X ^ n - 1) := by rw [hrec]
        _ = X * X ^ n - 1 := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one]
            have hXn : X ≤ X * X ^ n := by simpa using Nat.mul_le_mul_left X h1
            omega
        _ = X ^ (n + 1) - 1 := by rw [pow_succ']

theorem evalBase_replicate_one_eq_div (X n : ℕ) (hX : 2 ≤ X) :
    (X ^ n - 1) / (X - 1) = evalBase X (List.replicate n 1) := by
  rw [← evalBase_replicate_one_mul_sub X hX n]
  exact Nat.mul_div_cancel _ (by omega)

theorem evalBase_set_zero_add_pow (X : ℕ) :
    ∀ (cs : List ℕ) (idx : ℕ),
      idx < cs.length → cs.getD idx 0 = 1 →
      evalBase X cs = evalBase X (cs.set idx 0) + X ^ idx
  | [], _, hlt, _ => nomatch hlt
  | c :: cs, 0, _, h1 => by
      simp only [List.getD_cons_zero] at h1
      subst h1
      simp only [List.set_cons_zero, evalBase_cons, pow_zero]
      omega
  | c :: cs, idx + 1, hlt, h1 => by
      simp only [List.length_cons] at hlt
      simp only [List.getD_cons_succ] at h1
      simp only [List.set_cons_succ, evalBase_cons, pow_succ']
      rw [evalBase_set_zero_add_pow X cs idx (Nat.lt_of_succ_lt_succ hlt) h1]
      ring

/-! ## Cauchy Polynomial Multiplication (`polyMul`) & `4`-Row `Z`-Batched Dot Product -/

def polyAdd : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: rxs, y :: rys => (x + y) :: polyAdd rxs rys

def polyMul : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: rxs, ys => polyAdd (ys.map (x * ·)) (0 :: polyMul rxs ys)

theorem evalBase_polyAdd (X : ℕ) :
    ∀ (xs ys : List ℕ), evalBase X (polyAdd xs ys) = evalBase X xs + evalBase X ys
  | [], ys => by simp [polyAdd]
  | x :: rxs, [] => by simp [polyAdd]
  | x :: rxs, y :: rys => by
      simp only [polyAdd, evalBase_cons, evalBase_polyAdd X rxs rys]
      ring

theorem evalBase_map_mul (X a : ℕ) :
    ∀ (ys : List ℕ), evalBase X (ys.map (a * ·)) = a * evalBase X ys
  | [] => by simp
  | y :: rys => by
      simp only [List.map_cons, evalBase_cons, evalBase_map_mul X a rys]
      ring

theorem evalBase_polyMul (X : ℕ) :
    ∀ (xs ys : List ℕ), evalBase X (polyMul xs ys) = evalBase X xs * evalBase X ys
  | [], _ => by simp [polyMul]
  | x :: rxs, ys => by
      simp only [polyMul, evalBase_polyAdd, evalBase_map_mul, evalBase_cons,
        evalBase_polyMul X rxs ys]
      ring

theorem polyAdd_getD :
    ∀ (xs ys : List ℕ) (d : ℕ), (polyAdd xs ys).getD d 0 = xs.getD d 0 + ys.getD d 0
  | [], ys, d => by simp [polyAdd]
  | x :: rxs, [], d => by simp [polyAdd]
  | x :: rxs, y :: rys, 0 => by simp [polyAdd]
  | x :: rxs, y :: rys, d + 1 => by simpa [polyAdd] using polyAdd_getD rxs rys d

theorem map_mul_getD (a : ℕ) :
    ∀ (ys : List ℕ) (d : ℕ), (ys.map (a * ·)).getD d 0 = a * ys.getD d 0
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | _ :: rys, d + 1 => map_mul_getD a rys d

theorem polyMul_getD_le_take_sum :
    ∀ (xs ys : List ℕ), (∀ x ∈ xs, x ≤ 1) →
      ∀ (d : ℕ), (polyMul xs ys).getD d 0 ≤ (ys.take (d + 1)).sum
  | [], _, _, _ => by simp [polyMul]
  | x :: rxs, ys, hxs, d => by
      have hx : x ≤ 1 := hxs x (List.Mem.head _)
      have hrxs : ∀ z ∈ rxs, z ≤ 1 := fun z hz => hxs z (List.Mem.tail _ hz)
      cases d with
      | zero =>
          rw [polyMul, polyAdd_getD, map_mul_getD, List.getD_cons_zero, Nat.add_zero]
          have h1 : x * ys.getD 0 0 ≤ ys.getD 0 0 := by
            simpa using Nat.mul_le_mul_right (ys.getD 0 0) hx
          have h2 : ys.getD 0 0 ≤ (ys.take 1).sum := by
            rw [← list_take_sum_succ ys 0]; simp
          exact le_trans h1 h2
      | succ d' =>
          rw [polyMul, polyAdd_getD, map_mul_getD, List.getD_cons_succ]
          have h1 : x * ys.getD (d' + 1) 0 ≤ ys.getD (d' + 1) 0 := by
            simpa using Nat.mul_le_mul_right (ys.getD (d' + 1) 0) hx
          have h2 := polyMul_getD_le_take_sum rxs ys hrxs d'
          calc
            x * ys.getD (d' + 1) 0 + (polyMul rxs ys).getD d' 0
                ≤ ys.getD (d' + 1) 0 + (ys.take (d' + 1)).sum := Nat.add_le_add h1 h2
            _ = (ys.take (d' + 2)).sum := by
                rw [Nat.add_comm, list_take_sum_succ ys (d' + 1)]

theorem polyMul_mem_lt {X : ℕ} {xs ys : List ℕ}
    (hxs : ∀ x ∈ xs, x ≤ 1) (hys : ys.sum < X) :
    ∀ c ∈ polyMul xs ys, c < X := by
  intro c hc
  rcases List.mem_iff_getElem.mp hc with ⟨d, hd, rfl⟩
  rw [← list_getD_eq_getElem (polyMul xs ys) 0 hd]
  exact lt_of_le_of_lt
    (le_trans (polyMul_getD_le_take_sum xs ys hxs d) (list_take_sum_le ys (d + 1)))
    hys

/-- Reverse-degree convolution inner product `∑_{i < cs.length} cs[i] * ys[cs.length - 1 - i]`,
which for `cs.length = 64` equals `∑_{r < 64} cs[63 - r] * ys[r]`. -/
def revConvDot : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | c :: cs, ys => c * ys.getD cs.length 0 + revConvDot cs ys

theorem polyMul_getD_pred_len :
    ∀ (cs ys : List ℕ), cs ≠ [] →
      (polyMul cs ys).getD (cs.length - 1) 0 = revConvDot cs ys
  | [], _, hne => False.elim (hne rfl)
  | [c], ys, _ => by
      change (polyAdd (ys.map (c * ·)) [0]).getD 0 0 = c * ys.getD 0 0 + 0
      rw [polyAdd_getD, map_mul_getD]
      rfl
  | c :: c' :: rcs, ys, _ => by
      have hne : c' :: rcs ≠ [] := List.cons_ne_nil c' rcs
      have hih := polyMul_getD_pred_len (c' :: rcs) ys hne
      simp only [List.length_cons, Nat.add_sub_cancel] at hih
      change (polyAdd (ys.map (c * ·)) (0 :: polyMul (c' :: rcs) ys)).getD (rcs.length + 1) 0 =
        c * ys.getD (rcs.length + 1) 0 + revConvDot (c' :: rcs) ys
      rw [polyAdd_getD, map_mul_getD, List.getD_cons_succ, hih]

theorem revConvDot_eq_sum_range (cs ys : List ℕ) :
    ∀ (k : ℕ), cs.length = k →
      revConvDot cs ys =
        evalBase 1 ((List.range k).map (fun r => cs.getD (k - 1 - r) 0 * ys.getD r 0)) := by
  induction cs with
  | nil =>
      intro k hk; subst hk; simp [revConvDot]
  | cons c rcs ih =>
      intro k hk
      subst hk
      simp only [List.length_cons, Nat.add_sub_cancel, revConvDot]
      rw [List.range_succ, List.map_append, evalBase_append]
      simp only [List.length_map, List.length_range, one_pow, one_mul, List.map_singleton,
        evalBase_cons, evalBase_nil, Nat.add_zero, Nat.sub_self, List.getD_cons_zero]
      rw [Nat.add_comm]
      congr 1
      rw [ih rcs.length rfl]
      congr 1
      apply List.map_congr_left
      intro r hr
      have hrlt : r < rcs.length := List.mem_range.mp hr
      have hsub : rcs.length - r = (rcs.length - 1 - r) + 1 := by omega
      rw [hsub, List.getD_cons_succ]

/-- **Core `64`-Element Kronecker Polynomial Inner-Product Theorem**:
If `X ≥ 2`, `cs` has length `64` with `∀ x ∈ cs, x ≤ 1`, and `ys` has length `64` with
`ys.sum < X`, then `evalBase X cs * evalBase X ys < X ^ 128` and the `X ^ 63` base-`X` digit of
`evalBase X cs * evalBase X ys` equals `∑_{r < 64} cs[63 - r] * ys[r]`. -/
theorem kronecker64_dot_spec {X : ℕ} (hX : 2 ≤ X) {cs ys : List ℕ}
    (hcsLen : cs.length = 64) (hysLen : ys.length = 64)
    (hcs01 : ∀ x ∈ cs, x ≤ 1) (hysSum : ys.sum < X) :
    let P := evalBase X cs
    let W := evalBase X ys
    P * W < X ^ 64 * X ^ 64 ∧
    ((P * W) / X ^ 63) % X =
      evalBase 1 ((List.range 64).map (fun r => cs.getD (63 - r) 0 * ys.getD r 0)) := by
  have hXpos : 0 < X := by omega
  have hPLT : evalBase X cs < X ^ 64 := by
    rw [← hcsLen]
    exact evalBase_lt_pow hXpos (fun x hx => lt_of_le_of_lt (hcs01 x hx) hX)
  have hWLT : evalBase X ys < X ^ 64 := by
    rw [← hysLen]
    exact evalBase_lt_pow hXpos (fun y hy => lt_of_le_of_lt (list_mem_le_sum hy) hysSum)
  refine ⟨Nat.mul_lt_mul_of_lt_of_lt hPLT hWLT, ?_⟩
  rw [← evalBase_polyMul X cs ys,
      evalBase_div_pow_mod hXpos (polyMul cs ys) 63 (polyMul_mem_lt hcs01 hysSum)]
  have hne : cs ≠ [] := by intro h; rw [h] at hcsLen; simp at hcsLen
  have h63 : 63 = cs.length - 1 := by omega
  rw [h63, polyMul_getD_pred_len cs ys hne, revConvDot_eq_sum_range cs ys 64 hcsLen]
  congr 1
  apply List.map_congr_left
  intro r _
  rw [hcsLen]

/-! ## `4`-Row `Z`-Batched Multiplication (`packFourRowsZ`, `extractAddDots`, `dotBatch64`) -/

theorem packFourRowsZ_eq_evalBase (Z : ℕ) {rps : List ℕ} (hlen : rps.length ≤ 4) :
    packFourRowsZ Z rps = evalBase Z rps := by
  rcases rps with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, tl⟩⟩⟩⟩
  · rfl
  · simp [packFourRowsZ]
  · simp [packFourRowsZ]
  · simp [packFourRowsZ]
  · cases tl with
    | nil => simp [packFourRowsZ]
    | cons _ _ => simp only [List.length_cons] at hlen; omega

theorem extractAddDots_spec (Xprev X Z b : ℕ) (hZ : 0 < Z) :
    ∀ (acc rps : List ℕ),
      acc.length = rps.length →
      (∀ r ∈ rps, r * b < Z) →
      extractAddDots Xprev X Z acc (evalBase Z rps * b) =
        (List.range acc.length).map
          (fun m => acc.getD m 0 + (((rps.getD m 0 * b) / Xprev) % X))
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | a0 :: ras, r0 :: rrps, hlen, hlt => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hr0 : r0 * b < Z := hlt r0 (List.Mem.head _)
      have hrrps : ∀ r ∈ rrps, r * b < Z := fun r hr => hlt r (List.Mem.tail _ hr)
      have hmul : evalBase Z (r0 :: rrps) * b = r0 * b + Z * (evalBase Z rrps * b) := by
        simp only [evalBase_cons]; ring
      rw [hmul]
      unfold extractAddDots
      simp only [nat_mod_eq, nat_div_eq, nat_add_eq]
      have hmod : (r0 * b + Z * (evalBase Z rrps * b)) % Z = r0 * b := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr0]
      have hdiv : (r0 * b + Z * (evalBase Z rrps * b)) / Z = evalBase Z rrps * b := by
        rw [Nat.add_mul_div_left _ _ hZ, Nat.div_eq_zero_iff.mpr (Or.inr hr0), Nat.zero_add]
      rw [hmod, hdiv, extractAddDots_spec Xprev X Z b hZ ras rrps hlen hrrps]
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.getD_cons_zero,
        List.map_map]
      rfl

theorem popPackRows_spec :
    ∀ (rows : List (List ℕ)),
      (popPackRows rows).1 = rows.map (fun r => r.getD 0 0) ∧
      (popPackRows rows).2 = rows.map List.tail
  | [] => ⟨rfl, rfl⟩
  | r :: rs => by
      unfold popPackRows
      rcases popPackRows_spec rs with ⟨h1, h2⟩
      cases r with
      | nil => simp [h1, h2]
      | cons x rxs => simp [h1, h2]

theorem dotBatch64_spec (Xprev X Z : ℕ) (hZ : 0 < Z) :
    ∀ (bs : List ℕ) (curRows : List (List ℕ)) (acc : List ℕ),
      curRows.length ≤ 4 →
      acc.length = curRows.length →
      (∀ i < bs.length, ∀ r ∈ curRows, r.getD i 0 * bs.getD i 0 < Z) →
      dotBatch64 Xprev X Z curRows bs acc =
        (List.range curRows.length).map (fun m =>
          acc.getD m 0 +
            evalBase 1 ((List.range bs.length).map (fun i =>
              (((curRows.getD m []).getD i 0 * bs.getD i 0) / Xprev) % X)))
  | [], curRows, acc, _, haccLen, _ => by
      unfold dotBatch64
      apply List.ext_getElem
      · simp [haccLen]
      · intro m hm1 hm2
        simp only [List.length_map, List.length_range] at hm2
        simp only [List.getElem_map, List.getElem_range, List.length_nil, List.range_zero,
          List.map_nil, evalBase_nil, Nat.add_zero]
        exact (list_getD_eq_getElem acc 0 hm1).symm
  | b :: rbs, curRows, acc, hlen4, haccLen, hlt => by
      unfold dotBatch64
      rcases popPackRows_spec curRows with ⟨hRps, hRem⟩
      dsimp only
      rw [hRps, hRem]
      have hrpsLen : (curRows.map (fun r => r.getD 0 0)).length ≤ 4 := by
        simpa using hlen4
      have hremLen : (curRows.map List.tail).length = curRows.length := List.length_map _
      rw [packFourRowsZ_eq_evalBase Z hrpsLen, nat_mul_eq]
      let rps := curRows.map (fun r => r.getD 0 0)
      let remRows := curRows.map List.tail
      have hrpsLt : ∀ x ∈ rps, x * b < Z := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
        simpa using hlt 0 (Nat.zero_lt_succ _) r hr
      have hExt := extractAddDots_spec Xprev X Z b hZ acc rps (by simp [rps, haccLen]) hrpsLt
      change dotBatch64 Xprev X Z remRows rbs (extractAddDots Xprev X Z acc (evalBase Z rps * b)) = _
      rw [hExt]
      let acc' := (List.range acc.length).map
        (fun m => acc.getD m 0 + (((rps.getD m 0 * b) / Xprev) % X))
      have hacc'Len : acc'.length = remRows.length := by simp [acc', haccLen, remRows]
      have hremLt : ∀ i < rbs.length, ∀ r' ∈ remRows, r'.getD i 0 * rbs.getD i 0 < Z := by
        intro i hi r' hr'
        rcases List.mem_map.mp hr' with ⟨r, hr, rfl⟩
        have htailGet : r.tail.getD i 0 = r.getD (i + 1) 0 := by
          cases r <;> simp
        rw [htailGet]
        simpa using hlt (i + 1) (Nat.succ_lt_succ hi) r hr
      rw [dotBatch64_spec Xprev X Z hZ rbs remRows acc' (by simpa [remRows] using hlen4) hacc'Len hremLt]
      rw [hremLen]
      apply List.map_congr_left
      intro m hm
      have hmLt : m < curRows.length := List.mem_range.mp hm
      have hmAccLt : m < acc.length := by omega
      have hAcc'Get : acc'.getD m 0 = acc.getD m 0 + (((rps.getD m 0 * b) / Xprev) % X) := by
        rw [list_getD_eq_getElem acc' 0 (by simp [acc', hmAccLt])]
        simp [acc']
      have hRpsGet : rps.getD m 0 = (curRows.getD m []).getD 0 0 := by
        rw [list_getD_eq_getElem rps 0 (by simp [rps, hmLt]),
            list_getD_eq_getElem curRows [] hmLt]
        simp [rps]
      rw [hAcc'Get, hRpsGet]
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, evalBase_cons, one_mul,
        List.getD_cons_zero, List.map_map]
      rw [Nat.add_assoc]
      congr 2
      congr 1
      apply List.map_congr_left
      intro i _
      have hRemGet : (remRows.getD m []).getD i 0 = (curRows.getD m []).getD (i + 1) 0 := by
        rw [list_getD_eq_getElem remRows [] (by simp [remRows, hmLt]),
            list_getD_eq_getElem curRows [] hmLt]
        simp only [remRows, List.getElem_map]
        cases curRows[m] <;> simp
      dsimp only [Function.comp]
      rw [hRemGet, List.getD_cons_succ]

end TruthMines.ShannonCapacitySevenCycle
