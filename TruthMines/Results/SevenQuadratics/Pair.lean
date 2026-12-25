module

public import TruthMines.Results.SevenQuadratics.Rows

/-!
# Multiplicities of the two-coordinate observations

Eliminating the shift leaves one scalar congruence in the numerator. The gcd
loss is summable even after weighting by the size of the shift annihilator.
-/

@[expose] public section

open Matrix Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {q K : ℕ} [NeZero q] {Q : Form} {i j : I}

/-- The size of the scalar annihilator of a vector. -/
def ann (x : V (ZMod q)) : ℕ := #{r : ZMod q | r • x = 0}

lemma ann_pos (x : V (ZMod q)) : 0 < ann x :=
  card_pos.mpr ⟨0, by simp⟩

lemma ann_le_cost (x : V (ZMod q)) (i : I) : ann x ≤ cost (x i) := by
  apply count_mul
  intro r hr s hs
  have hr' := congrFun (mem_filter.mp hr).2 i
  have hs' := congrFun (mem_filter.mp hs).2 i
  simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using hr'.trans hs'.symm

/-- At most `K` frequencies over any fixed shift. -/
def Thin {R : Type} [DecidableEq R] (S : Finset (Plane R)) (K : ℕ) : Prop :=
  ∀ u, #{p ∈ S | p.1 = u} ≤ K

lemma Thin.mono {R : Type} [DecidableEq R] {S T : Finset (Plane R)} {B : ℕ}
    (h : Thin S K) (hT : T ⊆ S) (hK : K ≤ B) : Thin T B :=
  fun u ↦ (card_le_card (filter_subset_filter _ hT)).trans ((h u).trans hK)

lemma Thin.card_le {S : Finset (Plane (ZMod q))} (h : Thin S K) : #S ≤ K * q := by
  simpa only [ZMod.card] using count_all (s := S) Prod.fst (m := K)
    (fun u t ht he ↦ (card_le_card (show t ⊆ _ from
      fun x hx ↦ mem_filter.mpr ⟨ht hx, he x hx⟩)).trans (h u))

/-- A common bound on the fixed local multiplicities. -/
def Form.height (Q : Form) : ℕ :=
  2 + (Q.first L).det.natAbs ^ 5 + (Q.first Q.N).det.natAbs ^ 5 +
  ∑ i, ∑ j, ((Q.pair i j).det.natAbs ^ 5 + (Q.pc i j 1).natAbs +
    (Q.coord L i j).natAbs + (Q.coord Q.N i j).natAbs)

lemma height_two (Q : Form) : 2 ≤ Q.height := by unfold Form.height; omega

lemma height_first (Q : Form) :
    (Q.first L).det.natAbs ^ 5 ≤ Q.height ∧ (Q.first Q.N).det.natAbs ^ 5 ≤ Q.height := by
  unfold Form.height; omega

lemma height_entry (Q : Form) (i j : I) :
    (Q.pair i j).det.natAbs ^ 5 + (Q.pc i j 1).natAbs +
    (Q.coord L i j).natAbs + (Q.coord Q.N i j).natAbs ≤ Q.height := by
  unfold Form.height
  apply le_add_left
  apply le_trans _ (single_le_sum (f := fun i ↦ ∑ j, ((Q.pair i j).det.natAbs ^ 5 +
    (Q.pc i j 1).natAbs + (Q.coord L i j).natAbs + (Q.coord Q.N i j).natAbs))
    (fun _ _ ↦ Nat.zero_le _) (mem_univ i))
  exact single_le_sum (f := fun j ↦ (Q.pair i j).det.natAbs ^ 5 +
    (Q.pc i j 1).natAbs + (Q.coord L i j).natAbs + (Q.coord Q.N i j).natAbs)
    (fun _ _ ↦ Nat.zero_le _) (mem_univ j)

lemma sum_pivot (hQ : Q.Generic) (hij : i ≠ j) (u : ZMod q) :
    ∑ v : ZMod q, cost (Q.pivot i j u v) ≤ Q.height * (q * #q.divisors) := by
  calc
    _ ≤ ∑ t : ZMod q, Q.height * cost t := by
      apply sum_count_all (Q.pivot i j u)
      intro t s _ hs
      have hb : #s ≤ Q.height := by
        have h1 : #s ≤ (Q.pc i j 1).natAbs := by
          apply count_int_mul (hQ.pair_coeff i j hij)
          intro x hx y hy
          exact add_left_cancel ((hs x hx).trans (hs y hy).symm)
        have := height_entry Q i j
        omega
      calc
        _ = ∑ _ ∈ s, cost t := sum_congr rfl fun x hx ↦ congrArg cost (hs x hx)
        _ = #s * cost t := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hb
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (sum_cost q)

lemma pair_fiber (hQ : Q.Generic) (hij : i ≠ j) {s : Finset (Param (ZMod q))}
    (hg : ∀ p ∈ s, Q.good p) (a b : Plane (ZMod q))
    (ha : ∀ p ∈ s, Q.obs i p = a) (hb : ∀ p ∈ s, Q.obs j p = b) :
    #s ≤ Q.height * cost (Q.pivot i j a.1 b.1) := by
  have hm : #(s.image Prod.fst) ≤ cost (Q.pivot i j a.1 b.1) := by
    have hc (p) (hp : p ∈ s) :
        Q.pivot i j a.1 b.1 * p.1 =
          ((Q.pair i j).det : ZMod q) * b.2 - (Q.pc i j 2 : ZMod q) * a.2 := by
      rw [← ha p hp, ← hb p hp]
      exact obs_pivot Q (hg p hp) i j
    apply count_mul
    intro x hx y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (hc p hp).trans (hc z hz).symm
  refine le_trans ?_ (Nat.mul_le_mul_left _ hm)
  apply count Prod.fst (fun p hp ↦ mem_image_of_mem _ hp)
  intro r _ v hv hr
  have hh : #v ≤ #(v.image Prod.snd) := by
    apply count_inj Prod.snd (fun p hp ↦ mem_image_of_mem _ hp)
    exact fun p hp z hz ↦ Prod.ext ((hr p hp).trans (hr z hz).symm)
  refine hh.trans (le_trans (count_frame Q (hQ.pair_det i j hij) ?_) ?_)
  · intro x hx y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    have h1 := (ha p (hv hp)).trans (ha z (hv hz)).symm
    have h2 := (hb p (hv hp)).trans (hb z (hv hz)).symm
    have hp' := hg p (hv hp)
    have hz' := hg z (hv hz)
    rw [row_L, row_L, row_L, row_L]
    refine ⟨congrArg Prod.fst h1, congrArg Prod.fst h2, hp'.1.mul_right_inj.mp ?_,
      hp'.2.1.trans hz'.2.1.symm, hp'.2.2.trans hz'.2.2.symm⟩
    have hn : p.1 * row (Q.N i) p.2 = z.1 * row (Q.N i) z.2 := congrArg Prod.snd h1
    rw [hr p hp, hr z hz] at hn
    rwa [hr p hp]
  · have := height_entry Q i j
    unfold Form.pair at this
    omega

/-- A fixed first observation and a thin second one. -/
lemma one_fiber (hQ : Q.Generic) (hij : i ≠ j) {s : Finset (Param (ZMod q))}
    (hg : ∀ p ∈ s, Q.good p) (a : Plane (ZMod q))
    (ha : ∀ p ∈ s, Q.obs i p = a) {S : Finset (Plane (ZMod q))}
    (hS : Thin S K) (hb : ∀ p ∈ s, Q.obs j p ∈ S) :
    #s ≤ K * Q.height ^ 2 * #q.divisors * q := by
  let c (v : ZMod q) := Q.height * cost (Q.pivot i j a.1 v)
  calc
    _ = ∑ _ ∈ s, (1 : ℕ) := by simp
    _ ≤ ∑ v : ZMod q, c v * K := by
      apply sum_count_all (fun p ↦ (Q.obs j p).1)
      intro v u hu he
      simp only [sum_const, smul_eq_mul, mul_one]
      refine le_trans ?_ (Nat.mul_le_mul_left _ (hS v))
      apply count (Q.obs j) (fun p hp ↦ mem_filter.mpr ⟨hb p (hu hp), he p hp⟩)
      intro b _ w hw hwb
      obtain h|h := w.eq_empty_or_nonempty
      · simp [h]
      obtain ⟨p,hp⟩ := h
      have hv : b.1 = v := by rw [← hwb p hp, he p (hw hp)]
      unfold c
      rw [← hv]
      exact pair_fiber hQ hij (fun x hx ↦ hg x (hu (hw hx))) a b
        (fun x hx ↦ ha x (hu (hw hx))) hwb
    _ = Q.height * (∑ v : ZMod q, cost (Q.pivot i j a.1 v)) * K := by
      simp only [c, sum_mul, mul_sum]
    _ ≤ Q.height * (Q.height * (q * #q.divisors)) * K := by
      gcongr
      exact sum_pivot hQ hij a.1
    _ = _ := by ring

/-- Weighting by the shift annihilator only costs an additional divisor factor. -/
lemma weighted_pair (hQ : Q.Generic) (hij : i ≠ j) {s : Finset (Param (ZMod q))}
    (hg : ∀ p ∈ s, Q.good p) {S T : Finset (Plane (ZMod q))}
    (hS : Thin S K) (ha : ∀ p ∈ s, Q.obs i p ∈ S)
    (hT : Thin T K) (hb : ∀ p ∈ s, Q.obs j p ∈ T) :
    ∑ p ∈ s, ann p.2 ≤ (K * Q.height * #q.divisors) ^ 2 * q ^ 2 := by
  let m := K * Q.height ^ 2 * #q.divisors * q
  calc
    _ ≤ ∑ v : ZMod q, (m * K) * cost v := by
      apply sum_count_all (fun p ↦ (Q.obs i p).1)
      intro v u hu he
      have hc : #u ≤ m * K := by
        refine le_trans ?_ (Nat.mul_le_mul_left _ (hS v))
        apply count (Q.obs i) (fun p hp ↦ mem_filter.mpr ⟨ha p (hu hp), he p hp⟩)
        intro b _ w hw hwb
        exact one_fiber hQ hij (fun p hp ↦ hg p (hu (hw hp))) b hwb hT
          (fun p hp ↦ hb p (hu (hw hp)))
      calc
        _ ≤ ∑ _ ∈ u, cost v := sum_le_sum fun p hp ↦ by
          rw [← he p hp]
          exact ann_le_cost p.2 i
        _ = #u * cost v := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hc
    _ ≤ m * K * (q * #q.divisors) := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (sum_cost q)
    _ = _ := by unfold m; ring

end TruthMines.Results.SevenQuadratics
