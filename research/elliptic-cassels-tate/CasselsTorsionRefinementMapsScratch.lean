import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.Representation

open CategoryTheory Rep
open TruthMines.Core.NumberTheory.EllipticArithmetic

set_option autoImplicit false
noncomputable section

namespace CasselsTorsionRefinementMapsScratch

variable {G : Type} [Group G] (A : Rep ℤ G)

def torsionInclude {m n : ℕ} (h : m ∣ n) :
    repTorsion A m →+ repTorsion A n where
  toFun x := ⟨x.val,by
    have hx : m • (x.val : A) = 0 := x.prop
    obtain ⟨k,rfl⟩ := h
    change (m*k) • (x.val : A) = 0
    rw [Nat.mul_comm,mul_smul,hx,nsmul_zero]⟩
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

def torsionMultiply (r n N : ℕ) (h : r*n = N) :
    repTorsion A N →+ repTorsion A n where
  toFun x := ⟨r • x.val,by
    have hx : N • (x.val : A) = 0 := x.prop
    change n • (r • (x.val : A)) = 0
    rw [← mul_smul,Nat.mul_comm,h,hx]⟩
  map_zero' := Subtype.ext (nsmul_zero r)
  map_add' x y := Subtype.ext (nsmul_add x.val y.val r)

theorem torsionMultiply_equivariant (r n N : ℕ) (h : r*n = N)
    (g : G) (x : repTorsion A N) :
    torsionMultiply A r n N h ((repTorsion A N).ρ g x) =
      (repTorsion A n).ρ g (torsionMultiply A r n N h x) := by
  apply Subtype.ext
  change r • (A.ρ g x.val) = A.ρ g (r • x.val)
  rw [map_nsmul]

/-- The actual torsion map is surjective as soon as multiplication on
geometric points in the ambient representation is surjective. -/
theorem torsionMultiply_surjective (r n N : ℕ) (h : r*n = N)
    (hs : Function.Surjective (fun P : A => r • P)) :
    Function.Surjective (torsionMultiply A r n N h) := by
  intro y
  obtain ⟨x,hx⟩ := hs (y.val : A)
  change r • x = (y.val : A) at hx
  have hy : n • (y.val : A) = 0 := y.prop
  have hxN : N • x = 0 := by rw [← h,Nat.mul_comm,mul_smul,hx,hy]
  exact ⟨⟨x,hxN⟩,Subtype.ext hx⟩

/-- The kernel is the actual lower torsion subgroup inside the
upper torsion, which is what is killed in the auxiliary cover. -/
theorem torsionMultiply_kernel (r n N : ℕ) (h : r*n = N) :
    (torsionMultiply A r n N h).ker =
      (torsionInclude A (h ▸ dvd_mul_right r n)).range := by
  ext x
  constructor
  · intro hx
    have hr : r • (x.val : A) = 0 :=
      congrArg Subtype.val (AddMonoidHom.mem_ker.1 hx)
    exact ⟨⟨x.val,hr⟩,Subtype.ext rfl⟩
  · rintro ⟨a,rfl⟩
    exact AddMonoidHom.mem_ker.2 (Subtype.ext a.prop)

#print axioms torsionMultiply_surjective
#print axioms torsionMultiply_kernel

end CasselsTorsionRefinementMapsScratch
