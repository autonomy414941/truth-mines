module

public import TruthMines.Results.ShortLaw.Capture

/-!
# A short law must gain periodic mass at some larger period
-/

@[expose] public section

open Finset

noncomputable section

namespace TruthMines.Results.ShortLaw

variable {D n a M K P Q N j L : ℕ} {w : Tape} {T : Finset Span}

structure Test (D K P M : ℕ) (T : Finset Span) : Prop where
  enough : T.card = trials D (2*D) K
  sep : Separated T
  pos : 0 < M
  widths : ∀ S ∈ T, Width D P S
  room : ∀ S ∈ T, S.hi ≤ M ∧ block D S.lo ≤ M

def budget (M D K P : ℕ) := M + cutoff P K + P + D*(2*(2*M+1)) + D*(types M * need M)

theorem no_law (hw : Reduced w n) (hn : 0 < n) (hp : 0 < P) (hk : 4 ≤ K)
    (hd : D = 7*K) (ht : Test D K P M T) (hq : budget M D K P ≤ Q) (hl : Q ≤ n+1)
    (hN : 4*(n+1) ≤ K*N)
    (hgap : ∀ S ∈ T, D*(outer w n D P S \ periodic w n P Q).card ≤ n+1) :
    ¬ IsLaw w n N := by
  unfold budget at hq
  obtain ⟨A,c,h⟩ := best_exists w n K (periodic w n P Q)
  obtain ⟨B,hb⟩ := market h hw (by omega : 0 < 2*D) ht.pos (by omega)
  obtain ⟨S,hs,hz⟩ := clear_scale h hb ht.sep ht.enough
  have he := one_scale hb (ht.widths S hs) (ht.room S hs).1 ((ht.room S hs).2.trans
    (by omega)) hz (by omega) (by omega) (by omega) (hgap S hs)
  rw [hd,mul_assoc] at he
  obtain ⟨v,C,hv,hv',hc,hr,hu⟩ := prepare hw hn hp hk (by omega : cutoff P K ≤ Q)
  apply combine h.toPacking v C hv hv' hr hu
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < K)
  rw [mul_add,mul_add]
  have := h.bound
  omega

theorem periodic_sub {q H : ℕ} (h : P ∣ q) (hl : q < H) (hu : H ≤ Q) :
    periodic w n P Q ⊆ periodic w n q H := by
  intro i hi
  obtain ⟨I,hI,hx⟩ := mem_biUnion.mp hi
  obtain ⟨hh,hj⟩ := in_runs.mp hI
  exact mem_periodic hh.2.2.1 h hl (hu.trans hj) hh.1 hx

theorem gap {S : Span} (h : Width D P S) (hh : S.hi ≤ Q)
    (he : D*(outer w n D P S).card < (j+1)*(n+1))
    (hl : j*(n+1) ≤ D*(periodic w n P Q).card) :
    D*(outer w n D P S \ periodic w n P Q).card ≤ n+1 := by
  have hs : periodic w n P Q ⊆ outer w n D P S :=
    periodic_sub (dvd_mul_right ..) h.2.2 (by omega)
  have hc := congrArg (D * ·) (card_sdiff_add_card_eq_card hs)
  rw [mul_add] at hc
  rw [add_mul,one_mul] at he
  omega

end TruthMines.Results.ShortLaw
