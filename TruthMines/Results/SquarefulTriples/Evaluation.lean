module

public import TruthMines.Results.SquarefulTriples.Triples
public import TruthMines.Results.SquarefulTriples.Points

/-!
# From a signed point to a primitive squareful triple

The coefficients divide the coordinates. Consequently, a common prime
divisor of the evaluated triple must divide all three coordinates.
-/

open Finset TruthMines.Core.NumberTheory ABC.Effective

@[expose] public noncomputable section

namespace SquarefulTriples.Form

variable {f : Form} {p : Coord} {X : ℝ}

def eval (f : Form) (p : Coord) : RawTriple :=
  (f.a*p.x.natAbs^2,f.b*p.y.natAbs^2,f.c*p.z.natAbs^2)

lemma height_eval (f : Form) (p : Coord) : ((f.eval p).2.2 : ℝ) = f.height p := by
  have he : (p.z.natAbs : ℝ)^2 = (p.z : ℝ)^2 := by
    simpa only [Int.cast_pow,Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_sq p.z)
  simp only [eval,Nat.cast_mul,Nat.cast_pow,he,height]

lemma eqn_eval : (f.eval p).1 + (f.eval p).2.1 = (f.eval p).2.2 ↔ f.value p = 0 := by
  rw [← Nat.cast_inj (R := ℤ)]
  simp only [eval,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Int.natAbs_sq,value,sub_eq_zero]

private lemma divides_coord {a k : ℕ} {x : ℤ} (ha : (a : ℤ) ∣ x)
    (hk : k.Prime) (hd : k ∣ a*x.natAbs^2) : (k : ℤ) ∣ x := by
  rw [Int.natCast_dvd] at ha ⊢
  rcases hk.dvd_mul.mp hd with h|h
  · exact h.trans ha
  · exact hk.dvd_of_dvd_pow h

lemma coprime_eval (hp : f.Valid p) : Nat.Coprime (f.eval p).1 (f.eval p).2.1 := by
  obtain ⟨he,_,hc,hx,hy,hz⟩ := hp
  apply Nat.coprime_of_dvd'
  intro k hk h₁ h₂
  have h₃ : k ∣ (f.eval p).2.2 := (eqn_eval.mpr he) ▸ dvd_add h₁ h₂
  have h : (k : ℤ) ∣ p.content := Coord.dvd_content.mpr
    ⟨divides_coord hx hk h₁,divides_coord hy hk h₂,divides_coord hz hk h₃⟩
  rwa [hc,Int.natCast_dvd_natCast] at h

lemma key_eval (hf : f.Reduced) (hx : p.x ≠ 0) (hy : p.y ≠ 0) (hz : 0 < p.z) :
    key (f.eval p) = f := by
  exact Form.ext (identify hf.1 (Int.natAbs_pos.mpr hx) rfl).1
    (identify hf.2.1 (Int.natAbs_pos.mpr hy) rfl).1
    (identify hf.2.2 (Int.natAbs_pos.mpr hz.ne') rfl).1

lemma eval_mem (hf : f.Reduced) (hp : p ∈ f.points X) (hx : p.x ≠ 0) (hy : p.y ≠ 0) :
    f.eval p ∈ f.fiber (X^4) := by
  obtain ⟨hv,ht⟩ := f.mem_points.mp hp
  have hcop := coprime_eval hv
  obtain ⟨he,hz,_,h₁,h₂,h₃⟩ := hv
  have hx' := Int.natAbs_pos.mpr hx
  have hy' := Int.natAbs_pos.mpr hy
  have hz' := Int.natAbs_pos.mpr hz.ne'
  rw [mem_fiber,height_eval]
  exact ⟨⟨⟨Nat.mul_pos f.ha (pow_pos hx' _),Nat.mul_pos f.hb (pow_pos hy' _),
      eqn_eval.mpr he,hcop⟩,
    (squareful_iff hf.1 hx').mpr (Int.natCast_dvd.mp h₁),
    (squareful_iff hf.2.1 hy').mpr (Int.natCast_dvd.mp h₂),
    (squareful_iff hf.2.2 hz').mpr (Int.natCast_dvd.mp h₃)⟩,ht,key_eval hf hx hy hz⟩

end SquarefulTriples.Form
