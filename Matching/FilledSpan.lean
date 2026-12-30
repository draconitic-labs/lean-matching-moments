module

public import Matching.FilledRows
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Dimension bounds from a filled rectangle
-/

@[expose] public section
noncomputable section
open Finset Module
namespace BipartiteRank.Filled

open Layers
variable {N q : ℕ} {E : Fin N → Fin N → Prop} [DecidableRel E]
variable {R C U B : Finset (Fin N)} {k : Fin N → ℕ}

structure Block (E : Fin N → Fin N → Prop) (R C : Finset (Fin N)) (q : ℕ) : Prop where
  fill : ∀ i ∈ R, ∀ j ∈ C, E i j
  total : R.card + C.card = N + q
  pos : 0 < q

theorem compl_count (s : Finset (Fin N)) : sᶜ.card + s.card = N := by
  simp

omit [DecidableRel E] in
theorem Block.count (b : Block E R C q) : Rᶜ.card + Cᶜ.card + q = N := by
  have := b.total
  have := compl_count R
  have := compl_count C
  omega

def unitRow (j : Fin N) : Row N := Pi.single j 1

/-- On C, the rows from R agree with one of a small family of patterns.
Off C we include every coordinate vector in the generating set. -/
theorem enlargement (f : Fin N → Row N) (U R C : Finset (Fin N)) (k : Fin N → ℕ)
    (v : ℕ → Row N) (h : ∀ i ∈ R, ∀ j ∈ C, f i j = v (k i) j) :
    ∃ P : Submodule ℚ (Row N), rows f U ≤ P ∧ (∀ j ∉ C, unitRow j ∈ P) ∧
      finrank ℚ P ≤ (U \ R).card + Cᶜ.card + (R.image k).card := by
  let w (t : ℕ) : Row N := fun j ↦ if j ∈ C then v t j else 0
  let S := (U \ R).image f ∪ Cᶜ.image unitRow ∪ (R.image k).image w
  let P := Submodule.span ℚ (S : Set (Row N))
  have fromS (x : Row N) (hx : x ∈ S) : x ∈ P := Submodule.subset_span hx
  have he (j : Fin N) (hj : j ∉ C) : unitRow j ∈ P :=
    fromS _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem unitRow (mem_compl.mpr hj))))
  refine ⟨P,rows_le ?_,he,?_⟩
  · intro i hi
    by_cases hR : i ∈ R
    · have hw : w (k i) ∈ P := fromS _
        (mem_union_right _ (mem_image_of_mem w (mem_image_of_mem k hR)))
      have heq : f i = w (k i) + ∑ j ∈ Cᶜ, (f i j) • unitRow j := by
        funext j
        rw [Pi.add_apply,Finset.sum_apply]
        by_cases hj : j ∈ C
        · simp [w,h i hR j hj,hj,unitRow,Pi.single_apply,mul_ite]
        · simp [w,hj,unitRow,Pi.single_apply,mul_ite]
      rw [heq]
      exact P.add_mem hw (P.sum_mem fun j hj ↦ P.smul_mem _ (he j (mem_compl.mp hj)))
    exact fromS _ (mem_union_left _
      (mem_union_left _ (mem_image_of_mem f (mem_sdiff.mpr ⟨hi,hR⟩))))
  · refine (finrank_span_finset_le_card (R := ℚ) S).trans ?_
    exact (card_union_le ((U \ R).image f ∪ Cᶜ.image unitRow) ((R.image k).image w)).trans (Nat.add_le_add
      ((card_union_le ((U \ R).image f) (Cᶜ.image unitRow)).trans (Nat.add_le_add card_image_le card_image_le)) card_image_le)

theorem Block.adj_span (b : Block E R C q) (U : Finset (Fin N)) :
    ∃ P : Submodule ℚ (Row N), rows (adjacency E).row U ≤ P ∧
      (∀ j ∉ C, unitRow j ∈ P) ∧ finrank ℚ P ≤ (U \ R).card + Cᶜ.card + 1 := by
  have hr : R.Nonempty := by
    rw [← card_pos]
    have := b.total
    have := compl_count C
    have := b.pos
    omega
  have h := enlargement (adjacency E).row U R C (fun _ ↦ 0) (fun _ _ ↦ 1)
    (by intro i hi j hj; simp [Matrix.row,adjacency,b.fill i hi j hj])
  rwa [image_const hr,card_singleton] at h

theorem Block.upper (b : Block E R C q) : (adjacency E).rank + q ≤ N + 1 := by
  obtain ⟨P,hP,_,hd⟩ := b.adj_span univ
  have h := (Submodule.finrank_mono hP).trans hd
  rw [dim_all,← compl_eq_univ_sdiff] at h
  have := b.count
  omega

theorem Block.discard (b : Block E R C q) (h : (adjacency E).rank + q = N + 1)
    (bs : BasisRows (adjacency E) B) : Bᶜ ⊆ R := by
  obtain ⟨P,hP,_,hd⟩ := b.adj_span B
  have hu := (Submodule.finrank_mono hP).trans hd
  rw [dim_eq bs.free,bs.size] at hu
  have sub : B \ R ⊆ Rᶜ := fun _ hi ↦ mem_compl.mpr (mem_sdiff.mp hi).2
  have hs : B \ R = Rᶜ := by
    apply eq_of_subset_of_card_le sub
    have := b.count
    omega
  intro i hi
  by_contra hr
  have hh : i ∈ B \ R := hs.symm ▸ (mem_compl.mpr hr : i ∈ Rᶜ)
  exact mem_compl.mp hi (mem_sdiff.mp hh).1

theorem Block.outside (b : Block E R C q) (h : (adjacency E).rank + q = N + 1)
    (j : Fin N) (hj : j ∉ C) : unitRow j ∈ rows (adjacency E).row univ := by
  obtain ⟨P,hP,he,hd⟩ := b.adj_span univ
  rw [← compl_eq_univ_sdiff] at hd
  rw [Submodule.eq_of_le_of_finrank_le hP]
  · exact he j hj
  rw [dim_all]
  have := b.count
  omega

open Polynomial in
/-- A surviving determinant has a nonsingular rational specialization. -/
theorem specialize {S : Type*} [CommRing S] {y : S} (h : (matrix E y k).det ≠ 0) :
    ∃ z : ℚ, (matrix E z k).det ≠ 0 := by
  by_contra! hz
  have hz' (n : ℤ) : (matrix E n k).det = 0 := by
    apply (Int.cast_injective (α := ℚ))
    rw [Int.cast_zero]
    have hh := hz n
    rw [det_expansion] at hh ⊢
    simp only [Int.cast_sum,Int.cast_mul,Int.cast_prod,Int.cast_pow,Int.cast_id]
    exact hh
  have h0 : (matrix E (X : Polynomial ℤ) k).det = 0 := by
    apply Polynomial.funext
    intro n
    rw [← coe_evalRingHom,det_expansion,map_zero]
    simp only [map_sum,map_mul,map_intCast,map_prod,map_pow,coe_evalRingHom,eval_X]
    rw [← det_expansion]
    exact hz' n
  have hv := congrArg (eval₂RingHom (Int.castRingHom S) y) h0
  apply h
  rw [det_expansion] at hv ⊢
  simpa only [map_sum,map_mul,map_intCast,map_prod,map_pow,coe_eval₂RingHom,eval₂_X,map_zero] using hv

def zeros (k : Fin N → ℕ) : Finset (Fin N) := univ.filter fun i ↦ k i = 0

theorem free_zeros {S : Type*} [CommRing S] {y : S} (h : (matrix E y k).det ≠ 0) :
    LinearIndepOn ℚ (adjacency E).row (zeros k) := by
  obtain ⟨z,hz⟩ := specialize h
  refine ((Matrix.linearIndependent_rows_of_det_ne_zero hz).linearIndepOn _).congr ?_
  intro i hi
  have he : k i = 0 := (mem_filter.mp hi).2
  funext j
  simp [Matrix.row,matrix,adjacency,he]

theorem Block.distinct (b : Block E R C q) {S : Type*} [CommRing S] {y : S}
    (h : (matrix E y k).det ≠ 0) : q ≤ (R.image k).card := by
  obtain ⟨z,hz⟩ := specialize h
  obtain ⟨P,hP,_,hd⟩ := enlargement (matrix E z k).row univ R C k
    (fun t j ↦ z^(j.val*t)) (by intro i hi j hj; simp [Matrix.row,matrix,b.fill i hi j hj])
  have hu := (Submodule.finrank_mono hP).trans hd
  rw [dim_eq ((Matrix.linearIndependent_rows_of_det_ne_zero hz).linearIndepOn _),
    card_univ,Fintype.card_fin,← compl_eq_univ_sdiff] at hu
  have := b.count
  omega

end BipartiteRank.Filled
