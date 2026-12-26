module

public import TruthMines.Results.StanleyLimits.Corners
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting bounded sparse vectors

A vector supported on at most d sites is encoded by that support and
d bounded entries. For a fixed free set the other coordinates of the
base determine a Stanley space in a decomposition.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.StanleyLimits

open Finset Function Core.Combinatorics

variable {W : Type} [Fintype W]

def support (x : W → ℕ) := univ.filter (fun i => x i ≠ 0)

def Sparse (d M : ℕ) (u : W → ℕ) : Prop :=
  (support u).card ≤ d ∧ ∀ i, u i ≤ M

private def encode (d M : ℕ) (s : Finset W) (u : W → ℕ) : Fin d → Fin (M+1) :=
  if h : s.card ≤ d then
    let e : s ↪ Fin d := Classical.choice (Embedding.nonempty_of_card_le (by simpa using h))
    extend e (fun i => ⟨min (u i) M, Nat.lt_succ_of_le (min_le_right _ _)⟩) (fun _ => 0)
  else fun _ => 0

private theorem recover {u v : W → ℕ} {d M : ℕ} (hu : Sparse d M u) (hv : Sparse d M v)
    (hs : support u = support v)
    (he : encode d M (support u) u = encode d M (support v) v) : u = v := by
  rw [← hs] at he
  let e : (support u) ↪ Fin d :=
    Classical.choice (Embedding.nonempty_of_card_le (by simpa using hu.1))
  funext i
  by_cases hi : i ∈ support u
  · have hh := congrFun he (e ⟨i,hi⟩)
    simp only [encode, dite_eq_left hu.1] at hh
    change extend e _ _ (e _) = extend e _ _ (e _) at hh
    rw [e.injective.extend_apply, e.injective.extend_apply] at hh
    simpa [min_eq_left (hu.2 i), min_eq_left (hv.2 i)] using congrArg Fin.val hh
  have hj : i ∉ support v := hs ▸ hi
  simp [support] at hi hj
  rw [hi, hj]

def overhead (W : Type) [Fintype W] :=
  Fintype.card (Finset W × Finset W × Finset W)

theorem sparse_count {ι : Type} [Fintype ι] {d M : ℕ} (a b : ι → Finset W)
    (v : ι → W → ℕ) (h : ∀ i, Sparse d M (v i))
    (inj : ∀ i j, a i = a j → b i = b j → v i = v j → i = j) :
    Fintype.card ι ≤ overhead W * (M+1)^d := by
  let f := fun i => ((a i, b i, support (v i)), encode d M (support (v i)) (v i))
  have hf : Injective f := by
    intro i j he
    obtain ⟨hh,hv⟩ := Prod.mk.inj he
    obtain ⟨ha,hb⟩ := Prod.mk.inj hh
    exact inj i j ha (Prod.mk.inj hb).1 (recover (h i) (h j) (Prod.mk.inj hb).2 hv)
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hc
  exact hc

variable {D : Set (W → ℕ)} {P : Finset (Space W)} {p q : Space W} {x y : W → ℕ}

def diff (x : W → ℕ) (p : Space W) := univ.filter (fun i => x i ≠ p.base i)

theorem determine (h : Decomposes D P) (hp : p ∈ P) (hq : q ∈ P)
    (hx : Near x p) (hy : Near y q) (hf : p.free = q.free)
    (he : diff x p = diff y q) (hv : ∀ i ∉ p.free, x i = y i) : x = y := by
  have hb (i) (hi : i ∉ p.free) : p.base i = q.base i := by
    have hh : i ∈ diff x p ↔ i ∈ diff y q := by rw [he]
    simp [diff] at hh
    have hvv := hv i hi
    have hxl : p.base i ≤ x i := hx.lower i
    have hxc := hx.close i
    have hyl : q.base i ≤ y i := hy.lower i
    have hyc := hy.close i
    omega
  let z := fun i => max (p.base i) (q.base i)
  have h₁ : p.contains z :=
    fun i => ⟨le_max_left _ _, fun hi => max_eq_left (hb i hi).ge⟩
  have h₂ : q.contains z :=
    fun i => ⟨le_max_right _ _, fun hi => max_eq_right (hb i (hf.symm ▸ hi)).le⟩
  have hq' := (h.2 _ (h.1 _ hp _ h₁)).unique ⟨hp, h₁⟩ ⟨hq,h₂⟩
  subst q
  funext i
  by_cases hi : i ∈ p.free
  · exact (hx.free_eq _ hi).symm.trans (hy.free_eq _ hi)
  exact hv i hi

end TruthMines.Results.StanleyLimits
