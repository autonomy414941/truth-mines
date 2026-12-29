module

public import TruthMines.Results.SquarefulTriples.Rows

/-!
# Lattices attached to triples of local roots

Impose one linear congruence at each coefficient. The index is the
product of the coefficients, which also divides every pairing on
the resulting lattice.
-/

@[expose] public section

namespace SquarefulTriples.Form

variable {f : Form}

structure Coprime (f : Form) : Prop where
  ab : f.a.Coprime f.b
  ac : f.a.Coprime f.c
  bc : f.b.Coprime f.c

/-- At each coefficient, the ratio of the two remaining coordinates
is a root of a binary quadratic congruence. -/
@[ext]
structure Roots (f : Form) where
  a : ZMod f.a
  b : ZMod f.b
  c : ZMod f.c
  ha : (f.b : ZMod f.a)*a^2 = f.c
  hb : (f.a : ZMod f.b)*b^2 = f.c
  hc : (f.a : ZMod f.c)*c^2 = -f.b

lemma crt {m n : ℕ} (h : Nat.Coprime m n) (x : ZMod m) (y : ZMod n) :
    ∃ z : ℤ, (z : ZMod m) = x ∧ (z : ZMod n) = y := by
  obtain ⟨z,hz⟩ := ZMod.intCast_surjective ((ZMod.chineseRemainder h).symm (x,y))
  have he := congrArg (ZMod.chineseRemainder h) hz
  rw [map_intCast,RingEquiv.apply_symm_apply] at he
  exact ⟨z,congrArg Prod.fst he,congrArg Prod.snd he⟩

namespace Roots

variable (s : Roots f) {p q : Coord}

def mem (p : Coord) :=
  (p.y : ZMod f.a) = s.a*p.z ∧ (p.x : ZMod f.b) = s.b*p.z ∧
  (p.x : ZMod f.c) = s.c*p.y

lemma combine (hp : s.mem p) (hq : s.mem q) (a b : ℤ) : s.mem (p.lin q a b) := by
  simp only [mem,Coord.lin,Int.cast_add,Int.cast_mul,hp.1,hp.2.1,hp.2.2,hq.1,hq.2.1,hq.2.2]
  constructor
  · ring
  constructor <;> ring

lemma integral (h : f.Coprime) (hp : s.mem p) (hq : s.mem q) :
    f.index ∣ f.pairing p q := by
  rw [index,← Nat.cast_mul,← Nat.cast_mul,Int.natCast_dvd]
  apply (h.ac.mul_left h.bc).mul_dvd_of_dvd_of_dvd
  · apply h.ab.mul_dvd_of_dvd_of_dvd
    · rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd,pairing]
      push_cast
      rw [ZMod.natCast_self,hp.1,hq.1]
      linear_combination (p.z : ZMod f.a)*q.z*s.ha
    · rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd,pairing]
      push_cast
      rw [ZMod.natCast_self,hp.2.1,hq.2.1]
      linear_combination (p.z : ZMod f.b)*q.z*s.hb
  · rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd,pairing]
    push_cast
    rw [ZMod.natCast_self,hp.2.2,hq.2.2]
    linear_combination (p.y : ZMod f.c)*q.y*s.hc

lemma basis (h : f.Coprime) :
    ∃ p q r, s.mem p ∧ s.mem q ∧ s.mem r ∧ p.vol q r ^ 2 = f.index ^ 2 ∧
      q.y = f.a ∧ r.z = 1 := by
  obtain ⟨l,hl,hl'⟩ := crt h.bc 0 (s.c*f.a)
  obtain ⟨m,hm,hm'⟩ := crt h.bc s.b (s.c*(s.a.cast : ℤ))
  refine ⟨⟨f.b*(f.c : ℤ),0,0⟩,⟨l,f.a,0⟩,⟨m,s.a.cast,1⟩,?_,?_,?_,?_,rfl,rfl⟩
  · simp [mem]
  · simp [mem,hl,hl']
  · simp [mem,hm,hm']
  · simp only [Coord.vol,index]
    ring

def lattice (h : f.Coprime) : Ternary f where
  mem := s.mem
  combine := s.combine
  integral := s.integral h
  exists_basis := by
    obtain ⟨p,q,r,hp,hq,hr,hd,_⟩ := s.basis h
    exact ⟨p,q,r,hp,hq,hr,hd⟩

end Roots
end SquarefulTriples.Form
