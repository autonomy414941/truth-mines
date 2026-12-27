module
public import TruthMines.Results.LinearQuantumGV.SamplingCoverage
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset Matrix

/-- Small-support entropy estimate with a rational constant. -/
theorem choose_le_three_ratio (n j : ℕ) (hj : 0<j) (hjn : j≤n) :
    (n.choose j : ℝ) ≤ (3*(n:ℝ)/j)^j := by
  have hj' : 0<(j:ℝ) := by exact_mod_cast hj
  have hn' : 0<(n:ℝ) := by exact_mod_cast hj.trans_le hjn
  let x : ℝ := j/n
  have hx : 0<x := by dsimp [x]; positivity
  have ht : (n.choose j : ℝ)*x^j ≤ (x+1)^n := by
    rw [add_pow]
    calc
      _ = x^j*1^(n-j)*(n.choose j:ℝ) := by ring
      _ ≤ _ := Finset.single_le_sum (f:=fun i : ℕ => x^i*1^(n-i)*(n.choose i:ℝ)) (fun i hi => by
        exact mul_nonneg (mul_nonneg (pow_nonneg hx.le _) (pow_nonneg (by norm_num) _))
          (Nat.cast_nonneg _)) (Finset.mem_range.mpr (by omega))
  have hex : (x+1)^n ≤ (3:ℝ)^j := by
    calc
      _ ≤ (Real.exp x)^n := pow_le_pow_left₀ (by linarith : 0≤x+1)
        (by linarith [Real.add_one_le_exp x]) _
      _ = Real.exp ((n:ℝ)*x) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (j:ℝ) := by congr 1; dsimp [x]; field_simp
      _ = (Real.exp 1)^j := by rw [← Real.exp_nat_mul,mul_one]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le _
  calc
    _ ≤ (3:ℝ)^j/x^j := (le_div_iff₀ (pow_pos hx _)).2 (ht.trans hex)
    _ = _ := by rw [← div_pow]; congr 1; dsimp [x]; field_simp

noncomputable def encoderRate : ℝ := 1/1048576

/-- Six balanced incidences from each column, added modulo two. -/
noncomputable def compressionMap {d m : ℕ} (S : SamplingShape d m)
    (p : SamplePerms S 6) : SparseMap m d :=
  (randomSparse S p (fun _ _ => 1)).transpose

theorem compressionMap_depth {d m : ℕ} (S : SamplingShape d m)
    (p : SamplePerms S 6) : (compressionMap S p).depth = 6*(S.N/d+1) := by
  simp [compressionMap,SparseMap.transpose,SparseMap.depth,
    ← randomSparse_depth S p (fun _ _ => 1)]

noncomputable def compressionSupport {d m : ℕ} (S : SamplingShape d m)
    (p : SamplePerms S 6) (I : Finset (Fin m)) : Finset (Fin d) :=
  (univ : Finset (Fin 6 × I)).image (fun a => S.sample (p a.1) a.2.1)

theorem compressionMap_apply {d m : ℕ} (S : SamplingShape d m)
    (p : SamplePerms S 6) (x : Word m) (j : Fin d) :
    (compressionMap S p).matrix.mulVec x j =
      ∑ a : Fin 6, ∑ i : Fin m, if S.sample (p a) i=j then x i else 0 := by
  classical
  rw [compressionMap,SparseMap.transpose_matrix,randomSparse,sparseMap_matrix_flatten,
    List.map_ofFn,List.sum_ofFn,Matrix.transpose_sum,Matrix.sum_mulVec,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  change ((sampledSparseMap (S.sample (p a)) (S.sample_fiber_bound (p a)) (fun _ => 1)).matrixᵀ.mulVec x) j = _
  rw [sampledSparseMap_matrix]
  simp only [Matrix.mulVec,Matrix.transpose_apply,Matrix.of_apply,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : S.sample (p a) i=j <;> simp [h]

theorem compressionSupport_card_le {d m : ℕ} (S : SamplingShape d m)
    (p : SamplePerms S 6) (x : Word m) (hzero : (compressionMap S p).matrix.mulVec x=0) :
    (compressionSupport S p (univ.filter fun i => x i≠0)).card ≤ 3*hammingNorm x := by
  classical
  let I : Finset (Fin m) := univ.filter fun i => x i≠0
  let f : Fin 6 × I → Fin d := fun a => S.sample (p a.1) a.2.1
  let J := compressionSupport S p I
  have hI : I.card=hammingNorm x := rfl
  have hcount (j : Fin d) : ((univ.filter fun a : Fin 6×I => f a=j).card : Bit)=0 := by
    have h := congrFun hzero j
    rw [compressionMap_apply] at h
    change (∑ a : Fin 6, ∑ i : Fin m, if S.sample (p a) i=j then x i else 0)=0 at h
    have he (a : Fin 6) : (∑ i : Fin m, if S.sample (p a) i=j then x i else 0) =
        ∑ i : I, if S.sample (p a) i.1=j then (1:Bit) else 0 := by
      -- The only nonzero contributions occur in I.
      calc
        _ = ∑ i ∈ I, if S.sample (p a) i=j then x i else 0 := by
          symm
          apply Finset.sum_subset (Finset.subset_univ I)
          intro i _ hi
          have hx : x i=0 := by simpa [I] using hi
          simp [hx]
        _ = _ := by
          rw [← Finset.sum_attach I]
          simp only [Finset.univ_eq_attach]
          apply Finset.sum_congr rfl
          intro i hi
          have hx : x i.1=1 := by
            have hne := (Finset.mem_filter.mp i.2).2
            rcases bit_cases (x i.1) with hc | hc
            · exact (hne hc).elim
            · exact hc
          simp [hx]
    simp_rw [he] at h
    rw [← Finset.sum_product'] at h
    change (∑ a : Fin 6×I, if f a=j then (1:Bit) else 0)=0 at h
    rw [← Finset.sum_filter] at h
    simpa using h
  have htwo (j : Fin d) (hj : j∈J) :
      2 ≤ (univ.filter fun a : Fin 6×I => f a=j).card := by
    have hpos : 0 < (univ.filter fun a : Fin 6×I => f a=j).card := by
      apply Finset.card_pos.mpr
      obtain ⟨a,ha,haj⟩ := Finset.mem_image.mp hj
      exact ⟨a,Finset.mem_filter.mpr ⟨ha,haj⟩⟩
    have hdiv := (ZMod.natCast_eq_zero_iff _ 2).1 (hcount j)
    obtain ⟨b,hb⟩ := hdiv
    omega
  have htotal : 6*I.card = ∑ j∈J,(univ.filter fun a : Fin 6×I => f a=j).card := by
    have hmap : ∀ a∈(univ : Finset (Fin 6×I)), f a∈J := fun a ha =>
      Finset.mem_image.mpr ⟨a,ha,rfl⟩
    simpa [Fintype.card_prod,Fintype.card_coe] using Finset.card_eq_sum_card_fiberwise hmap
  have hsum : 2*J.card ≤ ∑ j∈J,(univ.filter fun a : Fin 6×I => f a=j).card := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum (fun j hj => htwo j hj)
  rw [← htotal] at hsum
  change J.card≤3*hammingNorm x
  omega

theorem compressionSupport_subset_event {d m : ℕ} (S : SamplingShape d m)
    (p : SamplePerms S 6) (I : Finset (Fin m)) (J : Finset (Fin d)) :
    compressionSupport S p I ⊆ J ↔ ∀ a : Fin 6, ∀ i∈I, S.sample (p a) i∈J := by
  constructor
  · intro h a i hi
    exact h (Finset.mem_image.mpr ⟨(a,⟨i,hi⟩),Finset.mem_univ _,rfl⟩)
  · intro h i hi
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
    exact h a.1 a.2.1 a.2.2

theorem compression_event_bound {d m : ℕ} (S : SamplingShape d m)
    (I : Finset (Fin m)) (J : Finset (Fin d)) :
    fraction (fun p : SamplePerms S 6 => compressionSupport S p I ⊆ J) ≤
      (2*(J.card:ℝ)/d)^(6*I.card) := by
  classical
  rw [fraction_congr (fun p => compressionSupport_subset_event S p I J),
    fraction_pi_event (J:=Fin 6) (fun σ : Equiv.Perm (Fin S.N) => ∀ i∈I,S.sample σ i∈J)]
  simp only [Fintype.card_fin]
  have hb := S.sample_fraction I J
  have h := S.fiber_upper J
  calc
    _ ≤ ((((univ.filter fun b => S.source b∈J).card:ℝ)/S.N)^I.card)^6 :=
      pow_le_pow_left₀ (fraction_nonneg _) hb _
    _ ≤ ((2*(J.card:ℝ)/d)^I.card)^6 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h _) _
    _ = _ := by rw [← pow_mul,Nat.mul_comm]

theorem compression_rate_bound (m d j : ℕ) (hm : 64≤m) (hd : d=m/16)
    (hj : 0<j) (hj' : (j:ℝ)≤encoderRate*m) :
    (m.choose j:ℝ)*(d.choose (3*j):ℝ)*(6*(j:ℝ)/d)^(6*j) ≤ (1/4:ℝ)^j := by
  have hdpos : 0<d := by omega
  have hmd : m≤32*d := by omega
  have hm' : (0:ℝ)<m := by positivity
  have hd' : (0:ℝ)<d := by positivity
  have hjp : (0:ℝ)<j := by positivity
  have hmd' : (m:ℝ)≤32*d := by exact_mod_cast hmd
  have hjm : j≤m := by
    exact_mod_cast (show (j:ℝ)≤m by unfold encoderRate at hj'; linarith)
  have hjd : 3*j≤d := by
    exact_mod_cast (show (3:ℝ)*j≤d by unfold encoderRate at hj'; linarith)
  have h1 := choose_le_three_ratio m j hj hjm
  have h2 := choose_le_three_ratio d (3*j) (by omega) hjd
  have hbase : 3*(m:ℝ)/j * (d/(j:ℝ))^3 * (6*(j:ℝ)/d)^6 ≤ 1/4 := by
    have ha : (j:ℝ)/d ≤ 32*encoderRate := by
      apply (div_le_iff₀ hd').2
      unfold encoderRate at hj' ⊢
      linarith
    have hb : (m:ℝ)/d ≤ 32 := (div_le_iff₀ hd').2 (by linarith)
    calc
      _ = 139968*((m:ℝ)/d)*((j:ℝ)/d)^2 := by field_simp; ring
      _ ≤ 139968*32*(32*encoderRate)^2 := by gcongr
      _ ≤ _ := by norm_num [encoderRate]
  calc
    _ ≤ (3*(m:ℝ)/j)^j*(3*(d:ℝ)/(3*j:ℕ))^(3*j)*(6*(j:ℝ)/d)^(6*j) := by
      gcongr
    _ = (3*(m:ℝ)/j * (d/(j:ℝ))^3 * (6*(j:ℝ)/d)^6)^j := by
      push_cast
      rw [pow_mul,pow_mul,← mul_pow,← mul_pow]
      congr 2
      field_simp
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hbase _


/-- Uniform sparse compressor, for every nonzero low-weight vector at once. -/
theorem compressionMap_exists (m d : ℕ) (hm : 64≤m) (hd : d=m/16) :
    ∃ T : SparseMap m d, T.depth≤198 ∧
      ∀ x : Word m, x≠0 → (hammingNorm x:ℝ)≤encoderRate*m → T.matrix.mulVec x≠0 := by
  classical
  have hdpos : 0<d := by omega
  let S := balancedShape d m hdpos
  let K : Finset ℕ := (Finset.Icc 1 m).filter (fun j => (j:ℝ)≤encoderRate*m)
  let A (j : ℕ) := (univ : Finset (Fin m)).powersetCard j
  let B (j : ℕ) := (univ : Finset (Fin d)).powersetCard (3*j)
  let E (j : ℕ) (p : SamplePerms S 6) : Prop :=
    ∃ I∈A j, ∃ J∈B j, compressionSupport S p I⊆J
  have hE (j : ℕ) (hj : j∈K) :
      fraction (E j)≤(1/4:ℝ)^j := by
    have hj1 : 0<j := by have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1; omega
    have hrate := (Finset.mem_filter.mp hj).2
    calc
      _ ≤ ∑ I∈A j, fraction (fun p : SamplePerms S 6 =>
        ∃ J∈B j, compressionSupport S p I⊆J) := fraction_union_le _ _
      _ ≤ ∑ I∈A j, ∑ J∈B j, fraction (fun p : SamplePerms S 6 =>
        compressionSupport S p I⊆J) := Finset.sum_le_sum (fun _ _ => fraction_union_le _ _)
      _ ≤ ∑ I∈A j, ∑ J∈B j, (6*(j:ℝ)/d)^(6*j) := by
        apply Finset.sum_le_sum
        intro I hI
        apply Finset.sum_le_sum
        intro J hJ
        have hIc := (Finset.mem_powersetCard.mp hI).2
        have hJc := (Finset.mem_powersetCard.mp hJ).2
        convert compression_event_bound S I J using 1
        rw [hIc,hJc]
        push_cast
        ring
      _ = (m.choose j:ℝ)*(d.choose (3*j):ℝ)*(6*(j:ℝ)/d)^(6*j) := by
        simp [A,B,Finset.card_powersetCard]
        ring
      _ ≤ _ := compression_rate_bound m d j hm hd hj1 hrate
  have hbad : fraction (fun p : SamplePerms S 6 => ∃ j∈K,E j p)<1 := by
    calc
      _ ≤ ∑ j∈K, fraction (E j) := fraction_union_le _ _
      _ ≤ ∑ j∈K, (1/4:ℝ)^j := Finset.sum_le_sum hE
      _ ≤ ∑ j∈Finset.Icc 1 m,(1/4:ℝ)^j := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro j _ _
        positivity
      _ = ∑ j∈Finset.range m,(1/4:ℝ)^(j+1) := by
        apply Finset.sum_bij (fun j _ => j-1)
        · intro j hj
          have hh := Finset.mem_Icc.mp hj
          simp; omega
        · intro j hj k hk h
          have h1 := (Finset.mem_Icc.mp hj).1
          have h2 := (Finset.mem_Icc.mp hk).1
          omega
        · intro j hj
          refine ⟨j+1,?_,by omega⟩
          have hh := Finset.mem_range.mp hj
          simp; omega
        · intro j hj
          have hh := (Finset.mem_Icc.mp hj).1
          congr 1; omega
      _ < 1 := by
        simp_rw [pow_succ]
        rw [← Finset.sum_mul,geom_sum_eq (by norm_num : (1/4:ℝ)≠1)]
        norm_num
        nlinarith [show 0≤(1/4:ℝ)^m by positivity]
  obtain ⟨p,hp⟩ := fraction_exists_of_lt_one hbad
  refine ⟨compressionMap S p,?_,?_⟩
  · rw [compressionMap_depth,S.N_eq,max_eq_right (by omega : d≤m)]
    have hmd : m≤32*d := by omega
    have hh : m/d≤32 := Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hmd)
    omega
  · intro x hx hwt hz
    let I : Finset (Fin m) := univ.filter fun i => x i≠0
    let j := I.card
    have hj : j=hammingNorm x := rfl
    have hjpos : 0<j := by
      apply Finset.card_pos.mpr
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    have hjm : j≤m := by simpa [j] using Finset.card_le_univ I
    have hjd : 3*j≤d := by
      have hmd : (m:ℝ)≤32*d := by exact_mod_cast (show m≤32*d by omega)
      rw [← hj] at hwt
      unfold encoderRate at hwt
      exact_mod_cast (show (3:ℝ)*j≤d by linarith)
    let J := compressionSupport S p I
    have hJ : J.card≤3*j := compressionSupport_card_le S p x hz
    have hcomp : 3*j-J.card≤Jᶜ.card := by
      rw [Finset.card_compl,Fintype.card_fin]
      omega
    obtain ⟨C,hC,hCc⟩ := Finset.exists_subset_card_eq hcomp
    let J' := J∪C
    have hdj : Disjoint J C := Finset.disjoint_left.mpr (fun i hi hc => (Finset.mem_compl.mp (hC hc)) hi)
    have hJ' : J'.card=3*j := by
      rw [Finset.card_union_of_disjoint hdj,hCc]; omega
    apply hp
    refine ⟨j,?_,I,?_,J',?_,Finset.subset_union_left⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hjpos,hjm⟩,by simpa [hj] using hwt⟩
    · simp [A,j]
    · simp [B,hJ']

end TruthMines.Results.LinearQuantumGV
