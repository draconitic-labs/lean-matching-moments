module

public import Matching.Sweep

/-!
# One missing rectangle

Remove every edge of R × S from a complete bipartite graph, with
|R|+|S| ≤ N. When r = |R| ≤ |S|, use the rows in R as one class and
the remaining rows as another. At exponents below r the two equations
are equivalent to independent sums on S and its complement. The
remaining equations use all columns.
-/

@[expose] public section
noncomputable section

open Finset
namespace BipartiteRank
namespace Layers

variable {N : ℕ}

theorem layer_image {C : Type} [DecidableEq C] (c : Fin N → C) (s : Finset (Fin N))
    (b : C) (h : ∀ i, i ∈ s ↔ c i = b) :
    s.image (height c) = range s.card := by
  have hi : Set.InjOn (height c) (s : Set (Fin N)) := by
    intro i hi j hj he
    exact separate_height c i j (((h i).mp hi).trans ((h j).mp hj).symm) he
  refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) ?_
  · intro i hi'
    have hs : (univ.filter fun j ↦ c j = c i) = s := by
      ext j
      simp only [mem_filter,mem_univ,true_and,(h i).mp hi',h]
    have ht := height_bound c i
    rw [hs] at ht
    exact mem_range.mpr ht
  · rw [card_image_of_injOn hi,card_range]

def paint (R : Finset (Fin N)) (i : Fin N) := decide (i ∈ R)

theorem in_paint (R : Finset (Fin N)) (i : Fin N) :
    i ∈ R ↔ paint R i = true := by simp [paint]

theorem out_paint (R : Finset (Fin N)) (i : Fin N) :
    i ∈ Rᶜ ↔ paint R i = false := by simp [paint]

theorem row_small (R : Finset (Fin N)) (i : Fin N) (hi : i ∈ R) :
    height (paint R) i < R.card := by
  have h := mem_image_of_mem (height (paint R)) hi
  rw [layer_image (paint R) R true (in_paint R),mem_range] at h
  exact h

def blocks (R S : Finset (Fin N)) (i : Fin N) : Finset (Fin N) :=
  if i ∈ R then Sᶜ else if height (paint R) i < R.card then S else univ

theorem growing (R S : Finset (Fin N)) : Coarsens (height (paint R)) (blocks R S) := by
  intro i j p hne ht hi hj
  have neq : paint R i = paint R j → height (paint R) i ≠ height (paint R) j :=
    fun he h ↦ hne (separate_height _ i j he h)
  by_cases a : i ∈ R
  · have low := row_small R i a
    rw [blocks,ite_eq_left a,mem_compl] at hi
    by_cases b : j ∈ R
    · have e : paint R i = paint R j := by simp [paint,a,b]
      exact ⟨lt_of_le_of_ne ht (neq e),by simp [blocks,a,b]⟩
    · by_cases l : height (paint R) j < R.card
      · exact (hi (by simpa [blocks,b,l] using hj)).elim
      · exact ⟨by omega,by simp [blocks,b,l]⟩
  · by_cases b : j ∈ R
    · have low := row_small R j b
      have l := ht.trans_lt low
      rw [blocks,ite_eq_left b,mem_compl] at hj
      exact (hj (by simpa [blocks,a,l] using hi)).elim
    · have e : paint R i = paint R j := by simp [paint,a,b]
      refine ⟨lt_of_le_of_ne ht (neq e),?_⟩
      by_cases l : height (paint R) j < R.card
      · simp [blocks,a,b,l,ht.trans_lt l]
      · simp [blocks,b,l]

theorem enough (R S : Finset (Fin N)) (hr : R.card ≤ S.card) (hs : R.card + S.card ≤ N)
    (s : Finset (Fin N)) : s.card ≤ (touched (blocks R S) s).card := by
  let T := touched (blocks R S) s
  have mem (i p) (hp : p ∈ s) (h : p ∈ blocks R S i) : i ∈ T :=
    mem_filter.mpr ⟨mem_univ _,p,mem_inter.mpr ⟨h,hp⟩⟩
  by_cases ha : ∃ p ∈ s, p ∈ S
  · obtain ⟨p,hp,h⟩ := ha
    have all : Rᶜ ⊆ T := by
      intro i hi
      apply mem i p hp
      rw [blocks,ite_eq_right (mem_compl.mp hi)]
      split
      · exact h
      · exact mem_univ _
    by_cases hb : s ⊆ S
    · refine (card_le_card hb).trans (le_trans ?_ (card_le_card all))
      rw [card_compl,Fintype.card_fin]
      omega
    · obtain ⟨q,hq,hn⟩ := not_subset.mp hb
      apply card_le_card
      intro i _
      by_cases hi : i ∈ R
      · exact mem i q hq (by simp [blocks,hi,hn])
      · exact all (mem_compl.mpr hi)
  · push Not at ha
    have hsub : s ⊆ Sᶜ := fun i hi ↦ mem_compl.mpr (ha i hi)
    by_cases h : s.Nonempty
    · obtain ⟨p,hp⟩ := h
      have small (i : Fin N) (hi : i ∈ Tᶜ) :
          i ∉ R ∧ height (paint R) i < R.card := by
        have hn : p ∉ blocks R S i := fun hm ↦ (mem_compl.mp hi) (mem i p hp hm)
        by_cases hR : i ∈ R
        · exact (hn (by simp [blocks,hR,ha p hp])).elim
        · exact ⟨hR,by
            by_contra hl
            exact hn (by simp [blocks,hR,hl])⟩
      have card : Tᶜ.card ≤ (range R.card).card := by
        apply card_le_card_of_injOn (height (paint R))
        · exact fun i hi ↦ mem_range.mpr (small i hi).2
        · intro i hi j hj he
          exact separate_height _ i j (by simp [paint,(small i hi).1,(small j hj).1]) he
      have hsc := card_le_card hsub
      rw [card_compl,Fintype.card_fin,card_range] at card
      rw [card_compl,Fintype.card_fin] at hsc
      change s.card ≤ T.card
      omega
    · simp [not_nonempty_iff_eq_empty.mp h]

theorem split_sums (R S : Finset (Fin N)) (E : Fin N → Fin N → Prop) [DecidableRel E]
    (hE : ∀ i j, E i j ↔ i ∉ R ∨ j ∉ S) (v : Vector N)
    (h : ∀ i, ∑ j : Fin N, (if E i j then term v (height (paint R) i) j else 0) = 0) :
    ∀ i, ∑ j ∈ blocks R S i, term v (height (paint R) i) j = 0 := by
  let k := height (paint R)
  have missing (i) (hi : i ∈ R) : ∑ j ∈ Sᶜ, term v (k i) j = 0 := by
    have e : Sᶜ = univ.filter fun j ↦ E i j := by
      ext j
      simp [hE,hi]
    rw [e,sum_filter]
    exact h i
  intro i
  by_cases hi : i ∈ R
  · rw [blocks,ite_eq_left hi]
    exact missing i hi
  have full : ∑ j, term v (k i) j = 0 := by simpa [hE,hi,k] using h i
  rw [blocks,ite_eq_right hi]
  split
  next low =>
    have he : k i ∈ R.image k := by
      rw [show R.image k = range R.card from layer_image _ _ _ (in_paint R)]
      exact mem_range.mpr low
    obtain ⟨l,hl,hlk⟩ := mem_image.mp he
    have hh := missing l hl
    rw [hlk] at hh
    rw [← sum_add_sum_compl S,hh,add_zero] at full
    exact full
  next => exact full

theorem level_paint (R : Finset (Fin N)) :
    level (paint R) = R.card.choose 2 + (N - R.card).choose 2 := by
  have eq {b : Bool} {s : Finset (Fin N)} (h : ∀ i, i ∈ s ↔ paint R i = b) :
      ∑ i ∈ s, height (paint R) i = s.card.choose 2 := by
    have hi : Set.InjOn (height (paint R)) (s : Set (Fin N)) := fun i hi j hj he ↦
      separate_height _ i j (((h i).mp hi).trans ((h j).mp hj).symm) he
    rw [← sum_image (f := fun j : ℕ ↦ j) hi,layer_image _ _ _ h,sum_range_id,Nat.choose_two_right]
  rw [level,← sum_add_sum_compl R,eq (in_paint R),eq (out_paint R),
    card_compl,Fintype.card_fin]

end Layers

open Layers

theorem rank_small_rectangle (E : Fin N → Fin N → Prop) [DecidableRel E]
    (R S : Finset (Fin N)) (hE : ∀ i j, E i j ↔ i ∉ R ∨ j ∉ S)
    (hr : R.card ≤ S.card) (hs : R.card + S.card ≤ N) :
    rank E = ((R.card.choose 2 + (N - R.card).choose 2 : ℕ) : ℕ∞) := by
  have groups : Groups E (paint R) := by
    intro i j h a
    have he : i ∈ R ↔ j ∈ R := by rw [in_paint,in_paint,h]
    simp [hE,he]
  rw [← level_paint R]
  exact rank_of_certificate E _ groups (cert_of_sweep E _ (blocks R S)
    (growing R S) (enough R S hr hs) (split_sums R S E hE))

open MvPolynomial
variable {N : ℕ}

theorem swap_f (π : Perm N) :
    renameEquiv ℤ (Equiv.swap (0 : Fin 2) 1) (f π) = f π⁻¹ := by
  rw [f,f,renameEquiv_apply,map_sum,← Equiv.sum_comp π (fun i : Fin N ↦
    (X 0 ^ i.val * X 1 ^ (π⁻¹ i).val : Poly))]
  apply sum_congr rfl
  intro i _
  simp [Equiv.Perm.coe_inv,mul_comm]

theorem swap_g (E : Fin N → Fin N → Prop) [DecidableRel E] (m : ℕ) :
    renameEquiv ℤ (Equiv.swap (0 : Fin 2) 1) (g E m) =
      g (fun i j ↦ E j i) m := by
  rw [g,g,map_sum]
  apply sum_equiv (Equiv.inv (Perm N))
  · intro π
    simp only [matchings,mem_filter,mem_univ,true_and,IsPerfectMatching]
    change (∀ i, E i (π i)) ↔ ∀ j, E (π⁻¹ j) j
    constructor
    · exact fun h j ↦ by simpa [Equiv.Perm.coe_inv] using h (π⁻¹ j)
    · exact fun h i ↦ by simpa [Equiv.Perm.coe_inv] using h (π i)
  · intro π _
    rw [map_zsmul,map_pow,swap_f]
    change _ = (Equiv.Perm.sign π⁻¹ : ℤ) • f π⁻¹ ^ m
    rw [Equiv.Perm.sign_inv]

theorem rank_swap (E : Fin N → Fin N → Prop) [DecidableRel E] :
    rank E = rank (fun i j ↦ E j i) := by
  have same : {m : ℕ | g E m ≠ 0} = {m : ℕ | g (fun i j ↦ E j i) m ≠ 0} := by
    ext m
    simp only [Set.mem_ofPred_eq,← swap_g,ne_eq]
    let e := renameEquiv ℤ (Equiv.swap (0 : Fin 2) 1)
    exact not_congr (map_eq_zero_iff e e.injective).symm
  rw [rank,rank,same]

/-- Any placement of one empty rectangle inside an otherwise full matrix. -/
theorem rank_rectangle (E : Fin N → Fin N → Prop) [DecidableRel E]
    (R S : Finset (Fin N)) (hE : ∀ i j, E i j ↔ i ∉ R ∨ j ∉ S)
    (hs : R.card + S.card ≤ N) :
    rank E = ((Nat.choose (min R.card S.card) 2 +
      (N - min R.card S.card).choose 2 : ℕ) : ℕ∞) := by
  rcases le_total R.card S.card with h | h
  · rw [min_eq_left h]
    exact rank_small_rectangle E R S hE h hs
  · rw [min_eq_right h,rank_swap E]
    exact rank_small_rectangle _ S R (fun i j ↦ (hE j i).trans or_comm) h (by omega)

end BipartiteRank
