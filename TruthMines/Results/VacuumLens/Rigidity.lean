module

public import TruthMines.Results.VacuumLens.Match
public import TruthMines.Results.VacuumLens.Classify

/-!
# Admissible vacuum end matrices give the two rod lists
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset


open Filter Topology

variable {F G : ℝ → Mat} {j k : ℝ}

namespace Exterior
variable {e : Exterior}

theorem transfer (p : e.A.Matches e.B e.h F) (q : e.B.Matches e.A e.h G)
    (s : e.rods.System F G j k e.A.α e.B.α) (ha : e.A.central e.h e.B) (hb : e.B.central e.h e.A) :
    e.Source j k := by
  refine ⟨s.length,p.boundary q s.length s.left s.right ha,
    q.boundary p s.length s.right s.left hb,s.orientation,?_⟩
  intro x hx hy
  have he : x ∉ e.A.toSide.poles e.h e.B.toSide := Side.off.mpr ⟨hx,hy⟩
  have hm : (F x).det = -1 ∧ toInverse (G (e.h-x)) = -(F x).adjugate :=
    s.matrices x he
  rw [p x he,q _ (mt Side.flip.mp he)] at hm
  exact hm

theorem period (p : e.A.Matches e.B e.h F) (b : e.rods.Balance F e.A.α e.A.δ) :
    e.Balance := by
  have he (a : ℝ) : e.rods.neighbour F =ᶠ[𝓝[≠] a] e.neighbour := by
    filter_upwards [p.near a] with x hx
    simp only [rods,Rods.neighbour,neighbour,hx,Chain.matrix_test]
  constructor
  · refine b.first.congr' ?_
    filter_upwards [he e.A.tip] with x hx
    rw [hx]; rfl
  · intro t ht hu hv
    refine (b.next t ht hu hv).congr' ?_
    filter_upwards [he t] with x hx
    rw [hx]

end Exterior

/-- With these angle fractions, the outer residues increase and the
second residue can decrease. The proof uses the full inverse pair. -/
theorem Rods.Admissible.cases {r : Rods} {a b : Angles} (p : r.Admissible a b) :
    r.diagram = ([(0,1)], [(1,0)], 1) ∨
    r.diagram = ([(0,1),(1,0)], [(1,0)], 0) := by
  obtain ⟨hl,hr,hn,F,G,j,k,s,bal⟩ := p
  obtain ⟨l⟩ := s.left.expand s.right.horizon_mem
  obtain ⟨u⟩ := s.right.expand s.left.horizon_mem
  obtain ⟨d,hd⟩ := s.left.parts s.right s.length l (s.left_order u)
  obtain ⟨c,hc⟩ := s.right.parts s.left s.length u (s.right_order l)
  let e : Exterior := ⟨r.h,d.join c r.A r.h a,c.join d r.B r.h b,r.n⟩
  have he : e.Admissible := by
    refine ⟨hl,hr,hn,⟨j,k,?_⟩,?_⟩
    · exact Exterior.transfer (e := e) (hd c a b) (hc d b a) s
        (d.centered c _ _ _ a b) (c.centered d _ _ _ b a)
    · exact fun ht => Exterior.period (e := e) (hd c a b) (bal ht)
  exact he.cases

end TruthMines.Results.VacuumLens
