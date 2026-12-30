module

public import Matching.FilledSpan

/-!
# Counting powers in a surviving term
-/

@[expose] public section
noncomputable section
open Finset
namespace BipartiteRank.Filled

open Layers
variable {N q : ℕ} {E : Fin N → Fin N → Prop} [DecidableRel E]
variable {R C U B : Finset (Fin N)} {k : Fin N → ℕ}

theorem triangle (m : ℕ) : (m+1).choose 2 = m + m.choose 2 := by
  rw [Nat.choose_succ_succ,Nat.choose_one_right]

theorem distinct_sum (T : Finset ℕ) (ht : ∀ t ∈ T, 0 < t) :
    (T.card+1).choose 2 ≤ ∑ t ∈ T, t := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert a s hs ih =>
    have ha : a ∉ s := fun h ↦ lt_irrefl _ (hs a h)
    have hp : ∀ t ∈ s, 0 < t := fun t h ↦ ht t (mem_insert_of_mem h)
    have sub : s ⊆ Ico 1 a := fun t h ↦ mem_Ico.mpr ⟨hp t h,hs t h⟩
    have hcard := card_le_card sub
    rw [Nat.card_Ico] at hcard
    have hpos := ht a (mem_insert_self _ _)
    rw [card_insert_of_notMem ha,sum_insert ha,triangle (s.card+1)]
    exact Nat.add_le_add (by omega) (ih hp)

theorem pos_iff {i : Fin N} : i ∈ (zeros k)ᶜ ↔ 0 < k i := by
  simp [zeros,Nat.pos_iff_ne_zero]

theorem positive_sum (hs : U ⊆ (zeros k)ᶜ) (h : Set.InjOn k U) :
    (U.card+1).choose 2 ≤ ∑ i ∈ U, k i := by
  have hp : ∀ t ∈ U.image k, 0 < t := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact pos_iff.mp (hs hi)
  have hm := distinct_sum _ hp
  rwa [card_image_of_injOn h,sum_image h] at hm

theorem choose_powers (h : q ≤ (R.image k).card) (hq : 0 < q) :
    ∃ T ⊆ (zeros k)ᶜ, Set.InjOn k T ∧ T.card + 1 = q := by
  have he : q-1 ≤ ((R.image k).erase 0).card :=
    (Nat.sub_le_sub_right h 1).trans pred_card_le_card_erase
  obtain ⟨V,hv,hcard⟩ := exists_subset_card_eq he
  have hs : Set.SurjOn k (↑((zeros k)ᶜ) : Set _) V := by
    intro t ht
    obtain ⟨hn,hm⟩ := mem_erase.mp (hv ht)
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    exact ⟨i,pos_iff.mpr (Nat.pos_of_ne_zero hn),rfl⟩
  obtain ⟨T,hT,hi,heq⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hs
  rw [← heq,card_image_of_injOn hi] at hcard
  exact ⟨T,hT,hi,by omega⟩

theorem cost (hs : U ⊆ (zeros k)ᶜ) (hi : Set.InjOn k U) :
    (U.card+1).choose 2 + ((zeros k)ᶜ \ U).card ≤ ∑ i, k i := by
  have e : ∑ i ∈ (zeros k)ᶜ, k i = ∑ i, k i := by
    apply sum_subset (subset_univ _)
    intro i _ h
    simpa [zeros] using h
  rw [← e,← sum_sdiff hs,add_comm]
  apply Nat.add_le_add _ (positive_sum hs hi)
  rw [card_eq_sum_ones]
  exact sum_le_sum fun _ h ↦ pos_iff.mp (mem_sdiff.mp h).1

theorem zero_count {S : Type*} [CommRing S] {y : S} (h : (matrix E y k).det ≠ 0) :
    (zeros k).card ≤ (adjacency E).rank := by
  rw [← dim_eq (free_zeros h),← dim_all]
  exact Submodule.finrank_mono (rows_mono _ (subset_univ _))

theorem Block.cost_bound (b : Block E R C q) {S : Type*} [CommRing S] {y : S}
    (h : (matrix E y k).det ≠ 0) :
    q.choose 2 + (N + 1 - q - (adjacency E).rank) ≤ ∑ i, k i := by
  obtain ⟨T,hT,hi,he⟩ := choose_powers (b.distinct h) b.pos
  have hc := cost hT hi
  rw [he] at hc
  have := card_sdiff_add_card_eq_card hT
  have := compl_count (zeros k)
  have := zero_count h
  omega

theorem Block.exact_powers (b : Block E R C q) {S : Type*} [CommRing S] {y : S}
    (h : (matrix E y k).det ≠ 0) (hd : (∑ i, k i) = q.choose 2) :
    Set.InjOn k (↑((zeros k)ᶜ) : Set _) := by
  obtain ⟨T,hT,hi,he⟩ := choose_powers (b.distinct h) b.pos
  have hc := cost hT hi
  rw [he,hd] at hc
  have := card_sdiff_add_card_eq_card hT
  rwa [← eq_of_subset_of_card_le hT (by omega)]

/-- A sharper lower bound that also accounts for the ordinary rank deficit. -/
theorem Block.lower (b : Block E R C q) :
    ((q.choose 2 + (N + 1 - q - (adjacency E).rank) : ℕ) : ℕ∞) ≤ rank E := by
  refine le_iInf₂ fun d hd ↦ ENat.natCast_le_natCast.mpr (le_of_not_gt fun h ↦ ?_)
  apply hd
  rw [g_signed,expansion]
  refine sum_eq_zero fun k hk ↦ ?_
  have hz : (matrix E (MvPolynomial.X 1 : Poly) k).det = 0 := by
    by_contra hn
    exact h.not_ge ((b.cost_bound hn).trans_eq (mem_piAntidiag.mp hk).1)
  rw [hz,mul_zero,zero_mul]

end BipartiteRank.Filled
