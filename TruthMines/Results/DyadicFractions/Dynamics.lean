module

public import TruthMines.Results.DyadicFractions.Cleaning
public import TruthMines.Results.DyadicFractions.Parity
public import TruthMines.Results.SparseFractions.Persistence

/-!
# Backward dynamics of a recurrent system

Pull back along any entrance that occurs infinitely often. In the
primitive coordinates, all common factors except a power of the
variable cancel. We therefore obtain both the parity condition and
the transition required by the contraction theorem.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open TruthMines.Core.NumberTheory.ContinuedFractions TruthMines.SparseFractions Matrix

variable {J K : Type} [Fintype J] [Field K]

variable {r : ℕ} {t : K} {A : J → Prop} {H : SystemOf (Coord J) r K[X]} {P : ArrayOf J r K}

variable {z : ℕ → K} {Y : ℕ → Tensor J K} {a : ℕ → J → Prop} {B : ℕ}

structure Evolution (t : K) (z : ℕ → K) (Y : ℕ → Tensor J K) (a : ℕ → J → Prop) : Prop where
  ordinary : Ordinary t
  square : ∀ n, z (n+1) = z n ^ 2
  step : ∀ n, ∃ s : K, s ≠ 0 ∧ Y (n+1) = s • (Y n * block (z n) t (a n))

def Visit (z : ℕ → K) (Y : ℕ → Tensor J K) (H : SystemOf (Coord J) r K[X]) (n : ℕ) :=
  Null (atX H (z n)) (entries (Y n))

def Entrance (z : ℕ → K) (Y : ℕ → Tensor J K) (a : ℕ → J → Prop)
    (H : SystemOf (Coord J) r K[X]) (A : J → Prop) :=
  ∃ᶠ n in atTop, a n = A ∧ Visit z Y H (n+1)

theorem Repeats.entrance (h : Repeats z (entries ∘ Y) H) (a : ℕ → J → Prop) :
    ∃ A, Entrance z Y a H A := by
  apply frequent_column (Set.toFinite (Set.range a))
  rw [frequently_atTop]
  intro n
  obtain ⟨m,hm,hu⟩ := frequently_atTop.mp h.2 (n+1)
  exact ⟨m-1,by omega,by rw [Nat.sub_add_cancel (by omega)]; exact hu⟩

theorem Evolution.backward (h : Evolution t z Y a) {n : ℕ} (ha : a n = A)
    (hv : Visit z Y H (n+1)) : Visit z Y (pull t A H) n := by
  obtain ⟨s,hs,he⟩ := h.step n
  rw [Visit,pull_eval,mix_null,← ha]
  rw [Visit,he,h.square] at hv
  intro i
  have hh := hv i
  simp only [entries,Matrix.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum] at hh
  exact (mul_eq_zero.mp hh).resolve_left hs

theorem Reduced.full (hp : Reduced H (listOf P)) : Full H := by
  obtain ⟨d,hd,he⟩ := hp.factor
  obtain ⟨c,hc⟩ := hp.unit.some 0
  exact ⟨c,by rw [he]; exact mul_ne_zero hd fun hz => hc (by rw [hz,Polynomial.eval_zero])⟩

variable [CharZero K]

def orbit (z : ℕ → K) (Y : ℕ → Tensor J K) (r : ℕ) : Set (ArrayOf J r K) :=
  {P | Restricted P ∧ ∃ H, Repeats z (entries ∘ Y) H ∧ Reduced H (listOf P)}

theorem Evolution.transport (h : Evolution t z Y a) (hp : Reduced H (listOf P))
    (ha : Entrance z Y a H A) :
    ∃ Q ∈ orbit z Y r, Travels t (duplicate r A) P Q := by
  obtain ⟨Q,m,hu,he⟩ := clean hp.unit t A
  have hq := hp.pulled hu he
  have hr : Repeats z (entries ∘ Y) (pull t A H) :=
    ⟨hq.full,ha.mono fun _ hn => h.backward hn.1 hn.2⟩
  exact ⟨Q,⟨shift_parity he,_,hr,hq⟩,shift_travels he⟩

theorem Evolution.bounded (h : Evolution t z Y a) (hs : Shortens z (entries ∘ Y) B)
    (hm : MaximalRank z (entries ∘ Y) r) :
    Family t (r * B) (orbit z Y r) := by
  refine ⟨h.ordinary,?_,fun _ hp => hp.1,?_⟩
  · rintro P ⟨_,H,hr,hp⟩ o b
    exact hp.degree hs hm hr (select o b)
  · rintro P ⟨_,H,hr,hp⟩
    obtain ⟨A,hA⟩ := hr.entrance a
    obtain ⟨Q,hq,ht⟩ := h.transport hp hA
    exact ⟨duplicate r A,Q,hq,ht⟩

theorem Evolution.nonempty (h : Evolution t z Y a) (hr : Repeats z (entries ∘ Y) H) :
    (orbit z Y r).Nonempty := by
  obtain ⟨A,hA⟩ := hr.entrance a
  obtain ⟨p,hp⟩ := hr.1.reduce
  obtain ⟨Q,hq,_⟩ := h.transport (P := columns p) hp hA
  exact ⟨Q,hq⟩

end TruthMines.DyadicFractions
