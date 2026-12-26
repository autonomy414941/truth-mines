module

public import TruthMines.Results.BlackwellPayload.Protocol

/-!
# A uniform cost for list exchange

The old perfect code prices the color alphabet in nats. The
multiplicity allowed in each color is K. The overhead per initial
position is at most 11 ln(2)/K, uniformly in the list bound.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Payload

open Finset Filter Real
open scoped Classical

open Feedback
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {K t n l a D : ℕ} {r : ℝ}

theorem log_two : 0 < log 2 := log_pos (by norm_num)

structure Width (K t l : ℕ) : Prop where
  pos : 0 < t
  length : l ≤ t
  answer : K*K ≤ t
  overhead : K*t+1 ≤ 2^t
  request : (2*(K*t))^(K*K) ≤ 2^t

theorem wide (hK : 0 < K) (hl : 0 < l) : ∃ t, Width K t l := by
  obtain ⟨t,_,h,h₁,h₂⟩ := width_at (2*K) hl (show 0 < K*K+l by omega)
  rw [mul_assoc] at h₁ h₂
  have ht : 0 < t := by omega
  exact ⟨t,ht,by omega,by omega,by omega,(Nat.pow_le_pow_right (by positivity)
    (show K*K ≤ K*K+l by omega)).trans h₂⟩

theorem log_of_bound {m n : ℕ} (hm : 0 < m) (h : m ≤ 2^n) :
    log m ≤ n*log 2 := by
  have he := log_le_log (show (0:ℝ) < m by positivity)
    (show (m : ℝ) ≤ 2^n by exact_mod_cast h)
  rwa [log_pow] at he

private theorem colors {A C : Type} [Fintype A] [Nonempty A] [Fintype C] [Nonempty C]
    (hK : 0 < K) (ht : 0 < t) (ha : Fintype.card A ≤ 2^(2*(K*t)))
    (hd : 0 < D) (hD : D ≤ 2^(2*(K*t)+1))
    (hc : log D + 6*t*log 2 ≤ log (Fintype.card C)) :
    Fintype.card A * D^(K+1) < Fintype.card C ^ K := by
  have hn : (1:ℝ) ≤ (K:ℝ)*t := by exact_mod_cast (Nat.mul_pos hK ht)
  have ha' := log_of_bound Fintype.card_pos ha
  have hd' := log_of_bound hd hD
  have hp := Fintype.card_pos (α := A)
  have hq := Fintype.card_pos (α := C)
  apply (Nat.cast_lt (α := ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,← log_lt_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast at ha' hd' ⊢
  linarith only [ha',hd',mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) K),
    mul_le_mul_of_nonneg_right hn log_two.le,log_two]

/-- Exchange a function of each message with a list indexed by the
receiver's whole message. The length is uniform in both maps. -/
def ResolveLabels (A : Type) (D t : ℕ) :=
  ∀ (label : A → A) (s : A → Finset A), (∀ a, (s a).card ≤ D) →
    ∃ f g : A → A → A, Talk t f g ∧
      ∀ a b, label b ∈ s a → label a ∈ s b → f a b = label b ∧ g a b = label a

theorem resolve_labels {A : Type} [Fintype A] [Nonempty A]
    (hK : 0 < K) (hw : Width K t l)
    (hA : Fintype.card A ≤ 2^(2*(K*t))) (hd : 0 < D) (hD : D ≤ 2^(2*(K*t)+1))
    (hr : 0 < r) (hr' : r ≤ log 2) (hl : 0 < l) (ha : 0 < a)
    (hc : r*l ≤ log a) (hx : Exact (Fin a) l) :
    ∃ u : ℕ, r*u ≤ log D + 11*t*log 2 ∧ ResolveLabels A D u := by
  let : NeZero a := ⟨ha.ne'⟩
  have ht := hw.pos
  let : NeZero (2*(K*t)) := ⟨by positivity⟩
  let B := log D + 6*t*log 2
  have hb : 0 ≤ B := add_nonneg (log_nonneg (by exact_mod_cast hd))
    (mul_nonneg (by positivity) log_two.le)
  have hp : 0 < r*l := by positivity
  let b := ⌈B / (r*l)⌉₊
  let C := Word (Fin a) b
  have h₁ : B ≤ log (Fintype.card C) := by
    simp only [C,Word,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,log_pow]
    exact ((div_le_iff₀ hp).mp (Nat.le_ceil _)).trans
      (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg b))
  have h₂ : (b:ℝ) * (r*l) ≤ B + r*l := by
    have hu : (b:ℝ)-1 ≤ B/(r*l) :=
      sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (div_nonneg hb hp.le)).le
    linarith only [(le_div_iff₀ hp).mp hu]
  refine ⟨b*l+4*t,?_,?_⟩
  · have hh : (l:ℝ) ≤ t := by exact_mod_cast hw.length
    unfold B at h₂
    push_cast
    linarith only [h₂,mul_le_mul hr' hh (by positivity) log_two.le,
      mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg (α := ℝ) t)]
  intro label s hs
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := A) (β := Word Bool (2*(K*t)))
    (by simpa [Word] using hA)
  exact by_labels e e.injective label s hs (colors hK ht hA hd hD h₁) (hx.repeat b) hw.request hw.answer

theorem resolve {A : Type} [Fintype A] [Nonempty A]
    (hK : 0 < K) (hw : Width K t l)
    (hA : Fintype.card A ≤ 2^(2*(K*t))) (hd : 0 < D) (hD : D ≤ 2^(2*(K*t)+1))
    (hr : 0 < r) (hr' : r ≤ log 2) (hl : 0 < l) (ha : 0 < a)
    (hc : r*l ≤ log a) (hx : Exact (Fin a) l) :
    ∃ u : ℕ, r*u ≤ log D + 11*t*log 2 ∧ Resolve A D u := by
  obtain ⟨u,hu,h⟩ := resolve_labels hK hw hA hd hD hr hr' hl ha hc hx
  refine ⟨u,hu,fun s hs ↦ ?_⟩
  obtain ⟨f,g,ht,he⟩ := h id s hs
  exact ⟨f,g,ht,fun a b hh ↦ he a b hh.1 hh.2⟩


end TruthMines.BMC.Payload
