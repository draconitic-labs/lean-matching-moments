module

public import Matching.FilledHeight

/-!
# Degrees of a polynomial vector in an ordinary kernel
-/

@[expose] public section
noncomputable section
open Finset Polynomial Module
namespace BipartiteRank.Filled

open Layers
variable {N q : ℕ} {E : Fin N → Fin N → Prop} [DecidableRel E]
variable {R C B : Finset (Fin N)} {v : Layers.Vector N}

def layer (v : Layers.Vector N) (t : ℕ) : Row N := fun j ↦ ((v j).coeff t : ℚ)
def degrees (v : Layers.Vector N) := (Layers.support v).image fun j ↦ (v j).natDegree

/-- In a linear dependence, look at the smallest degree with nonzero
multiplier and a component with exactly this degree. -/
theorem layers_free (v : Layers.Vector N) :
    LinearIndependent ℚ (fun d : degrees v ↦ layer v d.val) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hi
  let T := univ.filter fun d : degrees v ↦ g d ≠ 0
  have hn : T.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let d := T.min' hn
  have hd : g d ≠ 0 := (mem_filter.mp (min'_mem T hn)).2
  obtain ⟨j,hj,he⟩ := mem_image.mp d.property
  have hv : v j ≠ 0 := (mem_filter.mp hj).2
  have hc : layer v d.val j ≠ 0 := by
    rw [layer,← he,coeff_natDegree]
    exact Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hv)
  have h := congrFun hg j
  simp only [Finset.sum_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul] at h
  rw [sum_eq_single_of_mem d (mem_univ _)] at h
  · exact mul_ne_zero hd hc h
  intro e _ hne
  by_cases hz : g e = 0
  · simp [hz]
  have hle : d ≤ e := min'_le T _ (mem_filter.mpr ⟨mem_univ _,hz⟩)
  have hlt : (v j).natDegree < e.val := he.trans_lt (lt_of_le_of_ne hle (fun h ↦ hne (Subtype.ext h.symm)))
  simp [layer,coeff_eq_zero_of_natDegree_lt hlt]

theorem degree_bound (A : Matrix (Fin N) (Fin N) ℚ)
    (h : ∀ t, A.mulVec (layer v t) = 0) : A.rank + (degrees v).card ≤ N := by
  have hs : Submodule.span ℚ (Set.range (fun d : degrees v ↦ layer v d.val)) ≤
      LinearMap.ker A.mulVecLin := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨d,rfl⟩
    exact LinearMap.mem_ker.mpr (h d.val)
  have hn := Submodule.finrank_mono hs
  rw [finrank_span_eq_card (layers_free v),Fintype.card_coe] at hn
  have hd := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi,Fintype.card_fin] at hd
  exact (Nat.add_le_add_left hn A.rank).trans_eq hd

theorem Block.annihilate (b : BasisRows (adjacency E) B)
    (hm : (matrix E (X : Polynomial ℤ) (powers B)).mulVec v = 0) (t : ℕ)
    {u : Row N} (hu : u ∈ rows (adjacency E).row univ) :
    dotProduct u (layer v t) = 0 := by
  rw [← b.full] at hu
  refine Submodule.span_induction (p := fun w _ ↦ dotProduct w (layer v t) = 0)
    ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨i,hi,rfl⟩
    have hi' : i ∈ B := hi
    have h := congrArg (fun p : Polynomial ℤ ↦ (p.coeff t : ℚ)) (congrFun hm i)
    simp only [Matrix.mulVec,dotProduct,matrix,Matrix.of_apply,powers,ite_eq_left hi',mul_zero,
      pow_zero,ite_mul,one_mul,zero_mul,Pi.zero_apply,finsetSum_coeff,coeff_zero,
      apply_ite (fun p : Polynomial ℤ ↦ p.coeff t),Int.cast_sum,Int.cast_ite,Int.cast_zero] at h
    simpa only [dotProduct,Matrix.row,adjacency,Matrix.of_apply,ite_mul,one_mul,zero_mul,
      layer] using h
  · simp
  · intro x y _ _ hx hy
    rw [add_dotProduct,hx,hy,add_zero]
  · intro a x _ hx
    rw [smul_dotProduct,hx,smul_zero]

theorem Block.support_in (b : Block E R C q) (h : (adjacency E).rank + q = N+1)
    (bs : BasisRows (adjacency E) B) (hm : (matrix E (X : Polynomial ℤ) (powers B)).mulVec v = 0) :
    Layers.support v ⊆ C := by
  intro j hj
  by_contra hn
  apply (mem_filter.mp hj).2
  ext t
  have he := Block.annihilate bs hm t (b.outside h j hn)
  simpa [unitRow,single_dotProduct,layer] using he

theorem bound_of_kernel (bs : BasisRows (adjacency E) B)
    (hm : (matrix E (X : Polynomial ℤ) (powers B)).mulVec v = 0) :
    (adjacency E).rank + (degrees v).card ≤ N := by
  apply degree_bound
  intro t
  funext i
  exact Block.annihilate bs hm t (row_mem (mem_univ i))

end BipartiteRank.Filled
