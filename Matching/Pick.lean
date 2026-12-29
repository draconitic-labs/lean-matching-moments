module
public import Matching.Plan

/-!
# Uniqueness of the least weight and coverage of the powers
-/

@[expose] public section
noncomputable section
namespace BipartiteRank.Layers.Plan
open Finset
variable {N : ℕ} (c : Fin N → Bool) (r : Bool → ℕ)

local notation "κ" => pick c r univ

theorem pos_tail (u : ℕ) (i : Fin N) (hi : u ≤ i.val) :
    let s := univ.filter fun j : Fin N ↦ u ≤ j.val
    pos (part c s (c i)) i = pos (part c univ (c i)) i := by
  intro s
  unfold pos
  congr 1
  ext j
  simp only [part,s,mem_filter,mem_univ,true_and,Fin.lt_def]
  exact ⟨fun h ↦ ⟨h.1.2,h.2⟩, fun h ↦ ⟨⟨hi.trans h.2.le,h.1⟩,h.2⟩⟩

theorem pick_tail (u : ℕ) (i : Fin N) (hi : u ≤ i.val) :
    pick c r (univ.filter fun j : Fin N ↦ u ≤ j.val) i = κ i := by
  let s := univ.filter fun j : Fin N ↦ u ≤ j.val
  have h : pos (rest c r s) i = pos (rest c r univ) i := by
    unfold pos
    congr 1
    ext j
    by_cases he : i < j
    · have hj := hi.trans (Fin.le_def.mp he.le)
      simp only [rest,s,mem_filter,mem_univ,true_and,he,hj,and_true,pos_tail c u j hj]
    · simp [he]
  simp only [pick,pos_tail c u i hi,h,s]

def Allowed (k : Fin N → ℕ) := Separate c k ∧ Limit c r univ k

theorem tails {k : Fin N → ℕ} (ok : Allowed c r k) (u : ℕ) :
    tailSum κ u ≤ tailSum k u := by
  let s := univ.filter fun i : Fin N ↦ u ≤ i.val
  have h : Limit c r s k := by
    intro d
    exact le_trans (card_le_card (filter_subset_filter _ (subset_univ s))) (ok.2 d)
  exact le_trans (sum_congr (s₁ := s) rfl
    (fun i hi ↦ (pick_tail c r u i (mem_filter.mp hi).2).symm)).le (sum_min c r s ok.1 h)

theorem unique {k : Fin N → ℕ} (ok : Allowed c r k)
    (hd : ∑ i, k i = ∑ i, κ i) (hw : weight κ = weight k) : k = κ := by
  rw [weight_tails,weight_tails] at hw
  have all := (sum_eq_sum_iff_of_le (fun i _ ↦ tails c r ok (i.val+1))).mp hw
  have eq (u : ℕ) (hu : u ≤ N) : tailSum κ u = tailSum k u := by
    cases u with
    | zero => simpa [tailSum] using hd.symm
    | succ u => exact all ⟨u,hu⟩ (mem_univ _)
  funext i
  have h := eq i.val i.isLt.le
  rw [tail_split,tail_split,eq _ i.isLt] at h
  exact (Nat.add_right_cancel h).symm

theorem pos_bound (i : Fin N) : κ i ≤ (Ioi i).card := by
  let s := part c univ (c i)
  have hs : pos s i ≤ (Ioi i).card :=
    card_le_card (fun j hj ↦ mem_Ioi.mpr (mem_filter.mp hj).2)
  simp only [pick]
  split
  · exact hs
  next h =>
    let t := s.filter fun j ↦ i < j
    have sub (j : Fin N) (hj : j ∈ t) : pos t j = pos s j := by
      unfold pos
      congr 1
      ext k
      simp only [t,mem_filter]
      have e := (mem_filter.mp hj).2
      exact ⟨fun z ↦ ⟨z.1.1,z.2⟩,fun z ↦ ⟨⟨z.1,e.trans z.2⟩,z.2⟩⟩
    let D := t.filter (fun j ↦ pos t j < r (c i))
    have hd : D.card = r (c i) :=
      (pos_below t _).trans (min_eq_right (le_of_not_gt h))
    let L := (rest c r univ).filter fun j ↦ i < j
    have dis : Disjoint D L := by
      refine disjoint_left.mpr fun j hd hl ↦ ?_
      obtain ⟨ht,hle⟩ := mem_filter.mp hd
      have hc := (mem_filter.mp (mem_filter.mp ht).1).2
      have hge := (mem_filter.mp (mem_filter.mp hl).1).2
      rw [sub j ht] at hle
      rw [hc] at hge
      exact (not_lt_of_ge hge) hle
    have hh : D ∪ L ⊆ Ioi i := by
      intro j hj
      rcases mem_union.mp hj with ha|ha
      · exact mem_Ioi.mpr (mem_filter.mp (mem_filter.mp ha).1).2
      · exact mem_Ioi.mpr (mem_filter.mp ha).2
    have hw := card_le_card hh
    rw [card_union_of_disjoint dis,hd] at hw
    exact hw

theorem bound : (∑ i, κ i) ≤ N * (N-1) / 2 := by
  apply le_trans (sum_le_sum (fun i _ ↦ pos_bound c r i))
  rw [← staircase_sum]
  calc
    _ = ∑ i : Fin N, ∑ j : Fin N, if i < j then 1 else 0 := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [sum_boole,Nat.cast_id]
      congr 1
      ext j
      simp
    _ ≤ _ := by
      apply le_of_eq
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [sum_boole,Nat.cast_id,← Fin.card_Iio]
      congr 1
      ext j
      simp

def capacity (b : Bool) := (part c univ b).card

theorem low (hr : ∀ b, r b ≤ capacity c b) (b : Bool) (k : ℕ) (hk : k < r b) :
    ∃ i, c i = b ∧ κ i = k := by
  have he := (pos_image (part c univ b)).2
  have hmem := mem_range.mpr (hk.trans_le (hr b))
  unfold capacity at hmem
  rw [← he] at hmem
  obtain ⟨i,hi,e⟩ := mem_image.mp hmem
  have hc := (mem_filter.mp hi).2
  exact ⟨i,hc,by simp only [pick,hc,e,ite_eq_left hk]⟩

theorem high (j : ℕ) (hj : j < (rest c r univ).card) :
    ∃ i, κ i = r (c i) + j := by
  have hmem := mem_range.mpr hj
  rw [← (pos_image (rest c r univ)).2] at hmem
  obtain ⟨i,hi,e⟩ := mem_image.mp hmem
  exact ⟨i,by simp [pick,e,not_lt.mpr (mem_filter.mp hi).2]⟩

theorem capacity_sum : capacity c true + capacity c false = N := by
  simpa [capacity] using (card_partition c univ).symm

theorem sizes (hr : ∀ b, r b ≤ capacity c b) :
    r true + r false + (rest c r univ).card = N := by
  unfold capacity at hr
  simpa [prefixSize,min_eq_right (hr _)] using (rest_card c r univ).symm

end BipartiteRank.Layers.Plan
