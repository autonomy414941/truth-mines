module

public import TruthMines.Results.ShortLaw.Margin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Near repetitions and frequent windows
-/

@[expose] public section

open Finset

noncomputable section

namespace TruthMines.Results.ShortLaw

variable {D m M n x y j : ℕ} {w : Tape} {E : Finset ℕ}

abbrev Window (M : ℕ) := Fin (2*M+1) → Sym

def key (w : Tape) (M x : ℕ) : Window M := fun i => w (x-M+i.val)

def types (M : ℕ) := Fintype.card (Window M)
def block (D m : ℕ) := 2*D*types m+1
def joint (P D m : ℕ) := P * (block D m).factorial

theorem key_right (hx : M ≤ x) (hy : M ≤ y) (he : key w M x = key w M y) (hj : j ≤ M) :
    w (x+j) = w (y+j) := by
  have hh := congrFun he ⟨M+j,by omega⟩
  simp only [key] at hh
  rwa [show x-M+(M+j) = x+j by omega,show y-M+(M+j) = y+j by omega] at hh

theorem key_left (hx : M ≤ x) (hy : M ≤ y) (he : key w M x = key w M y) (hj : j ≤ M) :
    w (x-j) = w (y-j) := by
  have hh := congrFun he ⟨M-j,by omega⟩
  simp only [key] at hh
  rwa [show x-M+(M-j) = x-j by omega,show y-M+(M-j) = y-j by omega] at hh

theorem near_match (w : Tape) (hs : E ⊆ range (n+1)) (h : n+1 < D*E.card)
    (hb : block D m ≤ n+1) :
    ∃ x ∈ E, ∃ y ∈ E, x < y ∧ y-x ≤ block D m ∧ key w m x = key w m y := by
  let L := block D m
  have hl : 0 < L := Nat.zero_lt_succ _
  let f (x : ℕ) := (x/L, key w m x)
  let T := (range (n/L+1)).product (univ : Finset (Window m))
  have hc : T.card < E.card := by
    have hh : (n/L+1)*L ≤ 2*(n+1) := by
      rw [add_mul,one_mul]
      change L ≤ n+1 at hb
      have := Nat.div_mul_le_self n L; omega
    rw [show T.card = (n/L+1)*types m by simp [T,types]]
    by_contra! hle
    have hx : 2*(D*E.card) ≤ (n/L+1)*L := by
      calc
        _ ≤ 2*(D*((n/L+1)*types m)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hle)
        _ = (n/L+1)*(2*D*types m) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)
    omega
  have hf : Set.MapsTo f ↑E ↑T := by
    intro x hx
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.le_of_lt_succ (mem_range.mp (hs hx))))),mem_univ _⟩
  obtain ⟨x,hx,y,hy,hn,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hf
  obtain ⟨h1,h2⟩ := Prod.mk.inj he
  have g1 := Nat.mod_add_div x L
  have g2 := Nat.mod_add_div y L
  have g3 := Nat.mod_lt x hl
  have g4 := Nat.mod_lt y hl
  change x/L = y/L at h1
  rw [h1] at g1
  rcases lt_or_gt_of_ne hn with hxy|hyx
  · exact ⟨_,hx,_,hy,hxy,show y-x ≤ L by omega,h2⟩
  exact ⟨_,hy,_,hx,hyx,show x-y ≤ L by omega,h2.symm⟩

def need (M : ℕ) := (2*M)*(2*M)*(2*M+1)
def scarce (w : Tape) (M : ℕ) (E : Finset ℕ) := E.filter fun x =>
  (E.filter fun y => key w M y = key w M x).card ≤ need M

theorem scarce_card : (scarce w M E).card ≤ types M * need M := by
  classical
  let f (v : Window M) := E.filter fun y => key w M y = v
  let V := univ.filter fun v => (f v).card ≤ need M
  have hv : V.card ≤ types M := card_le_univ _
  have hs : scarce w M E ⊆ V.biUnion f := by
    intro x hx
    obtain ⟨he,hc⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨key w M x,mem_filter.mpr ⟨mem_univ _,hc⟩,mem_filter.mpr ⟨he,rfl⟩⟩
  exact (card_le_card hs).trans ((count_union V f (fun _ hv => (mem_filter.mp hv).2)).trans
    (Nat.mul_le_mul_right _ hv))

theorem fresh_key (hy : y ∈ E) (hc : y ∉ scarce w M E) (U : Finset ℕ)
    (hu : U.card ≤ (2*M)*(2*M)) :
    ∃ z ∈ E, key w M z = key w M y ∧ ∀ i, Close M z i → i ∉ U := by
  have hh : need M < (E.filter fun z => key w M z = key w M y).card :=
    lt_of_not_ge (fun h => hc (mem_filter.mpr ⟨hy,h⟩))
  have hb : (U.biUnion (ball M)).card ≤ need M :=
    (count_union _ _ (fun x _ => ball_card _ x)).trans (Nat.mul_le_mul_right _ hu)
  obtain ⟨z,hz,hz'⟩ := not_subset.mp (show ¬ _ ⊆ U.biUnion (ball M)
    from fun hs => (hh.trans_le ((card_le_card hs).trans hb)).false)
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  exact ⟨z,hz,he,fun i hi h => hz' (mem_biUnion.mpr ⟨i,h,mem_ball.mpr ⟨hi.2,hi.1⟩⟩)⟩

end TruthMines.Results.ShortLaw
