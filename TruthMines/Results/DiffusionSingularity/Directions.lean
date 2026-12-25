module

public import TruthMines.Results.DiffusionSingularity.Coupling
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public noncomputable section

namespace TruthMines.Results.DiffusionSingularity

variable {J Ω : Type} [DecidableEq J] {q : Ω → ℕ} {X : J → Ω → ℝ} {e : J → ℝ}

/-- The net change of one unit transferred from a to b. -/
def dir (a b : J) : J → Ω → ℝ := fun i _ =>
  (if b = i then 1 else 0) - (if a = i then 1 else 0)

lemma dir_chain (a b j : J) : (dir j b : J → Ω → ℝ) = dir a b - dir a j := by
  ext i x
  simp only [dir, Pi.sub_apply]
  ring

structure Hubs (X : J → Ω → ℝ) (e : J → ℝ) (a b : J) (ε : ℝ) : Prop where
  xa : X a = 1
  xb : X b = 1
  ea : e a = 1
  eb : ε * e b = 1
  pos : 0 < ε
  small : ε < 1 / 2

namespace Hubs

variable {a b : J} {ε : ℝ} (h : Hubs X e a b ε)

include h

theorem single (u v : J) {r : ℝ} (hr : 0 < r) (he : e u = r * e v) :
    Can q X e ((X u - C r * X v) • dir u v) := by
  apply Can.basic h.xa ⟨[u],[v],1,r⟩
  · exact ⟨zero_lt_one,hr,by simpa [mono] using he⟩
  · rfl
  · intro x i
    simp only [Exchange.force, mono, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, one_mul, List.count_cons, List.count_nil, zero_add, beq_iff_eq,
      Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.mul_apply, dir, c_apply]
    split_ifs <;> simp

theorem pay {w : Ω → ℝ} (hw : certificates q X w) : Can q X e (w • dir a b) := by
  have hp := h.single (q := q) a b h.pos (h.ea.trans h.eb.symm)
  rw [h.xa,h.xb,mul_one] at hp
  have he : 0 < 1-ε := by linarith [h.small]
  apply (hp.smul ((certificates q X).scale (inv_pos.mpr he).le hw)).eq
  ext i x
  simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.sub_apply, c_apply, Pi.one_apply]
  field_simp

omit h in
private lemma replication (u v i : J) (m : ℕ) :
    ((u :: List.replicate m v).count i : ℝ) =
    (if u = i then 1 else 0) + m * (if v = i then 1 else 0) := by
  simp only [List.count_cons, List.count_replicate, beq_iff_eq]
  split_ifs <;> simp [add_comm]

theorem amplified (u v : J) (he : e u = e v) (m : ℕ) :
    Can q X e (((X u)^m - C ε * (X v)^m) •
      (dir a b + (C (m : ℝ) : Ω → ℝ) • dir u v)) := by
  apply Can.basic h.xa ⟨a :: List.replicate m u,b :: List.replicate m v,1,ε⟩
  · refine ⟨zero_lt_one,h.pos,?_⟩
    simp only [mono, List.map_cons, List.map_replicate, List.prod_cons, List.prod_replicate,
      h.ea,he,one_mul, ← mul_assoc, h.eb]
  · simp
  · intro x i
    simp only [Exchange.force, mono, List.map_cons, List.map_replicate, List.prod_cons,
      List.prod_replicate, replication, h.xa, h.xb, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
      Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.one_apply, c_apply, dir]
    ring

end Hubs

end TruthMines.Results.DiffusionSingularity
