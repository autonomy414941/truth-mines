module

public import TruthMines.Results.SwapFrontier.Model

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Advancing a rational rank through a cyclic bank

Each token carries a rank and an estimate. A process takes a higher
token by exchange. Against a lower or equal token it keeps its estimate
and increases its rank by the gap divided by the number of addresses,
plus a small positive contribution from its remaining allowance.
-/

@[expose] public section

namespace TruthMines.Results.SwapFrontier

open Finset Function

variable {n m k : ℕ} {S : Type}

structure Token where
  rank : ℚ
  val : ℕ

def Token.pack (x : Token) := Encodable.encode (x.rank,x.val)

def unpack (u : ℕ) : Token :=
  let p := (Encodable.decode (α := ℚ × ℕ) u).getD (0,0)
  ⟨p.1,p.2⟩

@[simp] theorem unpack_pack (x : Token) : unpack x.pack = x := by
  simp [unpack,Token.pack]

structure Local where
  tok : Token
  fuel : ℚ
  tick : ℕ

def limit (n : ℕ) : ℚ := n + 1

def blank : Token := ⟨0,0⟩

def start (v : ℕ) : Local := ⟨⟨0,v⟩,1,0⟩

def addr (hm : 0 < m) (t : ℕ) : Fin m := ⟨t % m,Nat.mod_lt _ hm⟩

def boost (n m : ℕ) (x : Local) (y : Token) : ℚ :=
  min (limit n) (x.tok.rank + (x.tok.rank - y.rank + x.fuel/2) / m)

def advance (n m : ℕ) (x : Local) (y : Token) : Local :=
  if x.tok.rank < y.rank then ⟨y,x.fuel,x.tick+1⟩
  else ⟨⟨boost n m x y,x.tok.val⟩,x.fuel/2,x.tick+1⟩

def algorithm (n : ℕ) (hm : 0 < m) : Protocol n m Local where
  initial := fun _ => blank.pack
  start := fun _ v => start v
  next := fun _ x => .swap (addr hm x.tick) x.tok.pack (fun u => advance n m x (unpack u))
  output := fun _ x => if x.tok.rank < limit n then none else some x.tok.val

structure Config (n m : ℕ) where
  mem : Fin m → Token
  pc : Fin n → Local

namespace Config

variable (hm : 0 < m) (c : Config n m) (i : Fin n)

def initial (m : ℕ) (u : Fin n → ℕ) : Config n m := ⟨fun _ => blank,fun i => start (u i)⟩

def encoded : State n m Local := ⟨fun a => (c.mem a).pack,c.pc⟩

def fire : Config n m :=
  let a := addr hm (c.pc i).tick
  ⟨update c.mem a (c.pc i).tok,update c.pc i (advance n m (c.pc i) (c.mem a))⟩

def step := if (c.pc i).tok.rank < limit n then c.fire hm i else c

@[simp] theorem self : (c.fire hm i).pc i =
    advance n m (c.pc i) (c.mem (addr hm (c.pc i).tick)) := by simp [fire]

@[simp] theorem other {i j : Fin n} (ne : j ≠ i) : (c.fire hm i).pc j = c.pc j := by
  simp [fire,ne]

theorem encode_step : (algorithm n hm).step c.encoded i = (c.step hm i).encoded := by
  by_cases h : (c.pc i).tok.rank < limit n
  · simp [Protocol.step,algorithm,encoded,step,h,fire]
    funext a
    by_cases e : a = addr hm (c.pc i).tick <;> simp [e]
  simp [Protocol.step,algorithm,encoded,step,h]

end Config

variable (hm : 0 < m)

def play (u : Fin n → ℕ) (w : List (Fin n)) :=
  w.foldl (Config.step hm) (Config.initial m u)

theorem play_append (u : Fin n → ℕ) (w : List (Fin n)) (i : Fin n) :
    play hm u (w ++ [i]) = (play hm u w).step hm i := by simp [play,List.foldl_append]

theorem play_encoded (u : Fin n → ℕ) (w : List (Fin n)) :
    (algorithm n hm).run u w = (play hm u w).encoded := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w i ih => rw [Protocol.append,play_append,ih,Config.encode_step]

variable {hm} {u : Fin n → ℕ} {w : List (Fin n)} {i : Fin n} {v : ℕ}

theorem result_iff : (algorithm n hm).result u w i = some v ↔
    limit n ≤ ((play hm u w).pc i).tok.rank ∧ ((play hm u w).pc i).tok.val = v := by
  unfold Protocol.result
  rw [play_encoded]
  simp [Config.encoded,algorithm]

end TruthMines.Results.SwapFrontier
