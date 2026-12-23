module

public import TruthMines.OddTrace.KernelMatch
public import TruthMines.OddTrace.TargetMatch
public import TruthMines.OddTrace.RootMatch
public import TruthMines.OddTrace.Transfer

/-!
# Uniqueness of the prime for a given rotation

For a fixed parameter, every generic source point and every lift
give the same prime ideal in the product ring. This identifies the
algebraic cycle independently of all root choices.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Graph

open Polynomial Branch Transfer IntermediateField

variable {k F L : Type*} [Field k] [Field F] [Field L]
  [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
  [CharZero F] [CharZero L] {P : k[X]} {j l r : k} {s : F}
  {a a' : Point P j s L} {b b' : Point P l s L}

omit [CharZero L] in
theorem disc_generic (a : Point P j s L) (hj : j^2 = 1) (hv : (aeval s P)^2 ≠ 4)
    (ht : Transcendental F a.x) (z : L) (hz : z ∈ Subfield.closure (Set.range (value a))) :
    a.x^2-4 ≠ z*z := by
  have he := separate_lift (a := a) (mapped_square hj) hv ht
  have hle : Subfield.closure (Set.range (value a)) ≤ (sheet F a).toSubfield :=
    Subfield.closure_le.mpr (Set.range_subset_iff.mpr (range_mem a))
  intro e
  apply he
  refine ⟨⟨z,hle hz⟩,?_⟩
  apply (algebraMap (sheet F a) L).injective
  rw [map_sub,map_pow,map_ofNat,map_mul]
  exact e

theorem unique_prime (hs : Transcendental k s) (hj : j^2 = 1) (hl : l^2 = 1)
    (hv : (aeval s P)^2 ≠ 4) (hr : r^5 = 1) (hn : r ≠ r⁻¹)
    (ha : Transcendental F a.x) (ha' : Transcendental F a'.x)
    (h : Incident (algebraMap k L r) a b) (h' : Incident (algebraMap k L r) a' b') :
    prime a b = prime a' b' := by
  let q : CoordinateRing P j := ⟨X,0⟩
  let z := root (algebraMap k L r) a.x b.x
  let z' := root (algebraMap k L r) a'.x b'.x
  have h₁ : z^2+1 = value a q*z := by rw [(values a).2.1]; exact h.1
  have h₂ : z'^2+1 = value a' q*z' := by rw [(values a').2.1]; exact h'.1
  have hd : ∀ t ∈ Subfield.closure (Set.range (value a)), (value a q)^2-4 ≠ t*t := by
    rw [(values a).2.1]
    exact disc_generic a hj hv ha
  obtain ⟨K,hK,u,v,hu,hz⟩ := Match.over_ring (value a).toRingHom (value a').toRingHom
    (injective hs hj hv a ha) (injective hs hj hv a' ha') q h₁ h₂ hd
  have hm (p) : Match u v (value a p) (value a' p) := hu p
  have mc (x : k) : Match u v (algebraMap k L x) (algebraMap k L x) := by
    simpa only [AlgHom.commutes] using hm (algebraMap k _ x)
  have mi : Match u v (algebraMap k L r)⁻¹ (algebraMap k L r)⁻¹ := by
    rw [← map_inv₀]
    exact mc _
  have mx : Match u v a.x a'.x := by
    rw [← (values a).2.1,← (values a').2.1]
    exact hm _
  have my : Match u v a.y a'.y := by
    rw [← (values a).2.2,← (values a').2.2]
    exact hm _
  have mj : Match u v (algebraMap F L (algebraMap k F j)) (algebraMap F L (algebraMap k F j)) :=
    by rw [← IsScalarTower.algebraMap_apply]; exact mc j
  have ml : Match u v (algebraMap F L (algebraMap k F l)) (algebraMap F L (algebraMap k F l)) :=
    by rw [← IsScalarTower.algebraMap_apply]; exact mc l
  obtain ⟨hb,hb'⟩ := match_target (mapped_square (mapped_square hj))
    (mapped_square (mapped_square hl)) (map_fifth hr)
    (distinct_map (algebraMap k L) hn) h h' mj ml (mc r) mi mx my hz
  exact kernel_match hm hb hb'

end Graph

end Twist

end

end TruthMines.OddTrace
