module
public import Matching.Allocation
import Mathlib.Tactic.Linarith

/-!
# Minimal powers for two neighborhoods
-/

@[expose] public section
noncomputable section
namespace BipartiteRank.Layers.Plan
open Finset
variable {N : ℕ} (c : Fin N → Bool) (r : Bool → ℕ)

def part (s : Finset (Fin N)) (b : Bool) := s.filter fun i ↦ c i = b

def rest (s : Finset (Fin N)) :=
  s.filter fun i ↦ r (c i) ≤ pos (part c s (c i)) i

def pick (s : Finset (Fin N)) (i : Fin N) : ℕ :=
  let a := pos (part c s (c i)) i
  if a < r (c i) then a else r (c i) + pos (rest c r s) i

def prefixSize (s : Finset (Fin N)) :=
  min (part c s true).card (r true) + min (part c s false).card (r false)

theorem partition (s : Finset (Fin N)) (f : Fin N → ℕ) :
    ∑ i ∈ s, f i =
    ∑ i ∈ part c s true, f i + ∑ i ∈ part c s false, f i := by
  simpa [part] using (sum_filter_add_sum_filter_not s (fun i ↦ c i = true) f).symm

theorem card_partition (s : Finset (Fin N)) :
    s.card = (part c s true).card + (part c s false).card := by
  simpa using partition c s (fun _ ↦ 1)

theorem rest_card (s : Finset (Fin N)) :
    s.card = prefixSize c r s + (rest c r s).card := by
  let f (i : Fin N) := if pos (part c s (c i)) i < r (c i) then 1 else 0
  have hf (b : Bool) : ∑ i ∈ part c s b, f i = min (part c s b).card (r b) := by
    rw [← pos_below]
    unfold below
    rw [← Nat.cast_id ((Finset.filter (fun i ↦ pos (part c s b) i < r b) (part c s b)).card), ← sum_boole]
    exact sum_congr rfl (fun i hi ↦ by simp [f,(mem_filter.mp hi).2])
  have hp := partition c s f
  rw [hf,hf] at hp
  have g := card_filter_add_card_filter_not (s := s)
    (fun i ↦ pos (part c s (c i)) i < r (c i))
  simp only [f,sum_boole,Nat.cast_id] at hp
  simp only [not_lt,hp] at g
  exact g.symm

theorem pick_cap (s : Finset (Fin N)) (i : Fin N) :
    min (pick c r s i) (r (c i)) = min (pos (part c s (c i)) i) (r (c i)) := by
  simp only [pick]
  split <;> omega

theorem pick_excess (s : Finset (Fin N)) (i : Fin N) (hi : i ∈ s) :
    pick c r s i - r (c i) = if i ∈ rest c r s then pos (rest c r s) i else 0 := by
  simp only [pick,rest,mem_filter,hi,true_and]
  split_ifs <;> omega

def Limit (s : Finset (Fin N)) (k : Fin N → ℕ) : Prop :=
  ∀ h, (s.filter fun i ↦ k i < r (c i) + h).card ≤ r true + r false + h

theorem excess_bound (s : Finset (Fin N)) {k : Fin N → ℕ}
    (hs : Separate c k) (hl : Limit c r s k) (h : ℕ) :
    (s.filter fun i ↦ k i < r (c i) + h).card ≤ prefixSize c r s + h := by
  let t := s.filter fun i ↦ k i < r (c i) + h
  have bound (b : Bool) : (part c t b).card ≤ min (part c s b).card (r b + h) := by
    have hin : Set.InjOn k (part c s b) := by
      intro i hi j hj he
      exact hs i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) he
    apply le_trans _ (below_le hin (r b + h))
    apply card_le_card
    intro i hi
    obtain ⟨hi,hc⟩ := mem_filter.mp hi
    obtain ⟨hi,hk⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi,hc⟩,by rwa [hc] at hk⟩
  change t.card ≤ _
  have ht : t.card ≤ r true + r false + h := hl h
  unfold prefixSize
  have he := card_partition c t
  have a := bound true
  have b := bound false
  omega

theorem excess_min (s : Finset (Fin N)) {k : Fin N → ℕ}
    (hs : Separate c k) (hl : Limit c r s k) :
    ∑ i ∈ s, (pick c r s i - r (c i)) ≤ ∑ i ∈ s, (k i - r (c i)) := by
  apply sum_le_of_below
  intro h
  by_cases z : h = 0
  · simp [z,below]
  have hb := excess_bound c r s hs hl h
  let f (i : Fin N) := pick c r s i - r (c i)
  let T := s.filter fun i ↦ f i < h
  have he : T.filter (fun i ↦ i ∈ rest c r s) =
      (rest c r s).filter fun i ↦ pos (rest c r s) i < h := by
    ext i
    simp only [T,mem_filter,f]
    by_cases hi : i ∈ s
    · simp only [pick_excess c r s i hi]
      by_cases hr : i ∈ rest c r s <;> simp [hr,hi]
    · simp [hi,rest]
  have hf : T.filter (fun i ↦ i ∉ rest c r s) =
      s.filter fun i ↦ i ∉ rest c r s := by
    ext i
    simp only [T,mem_filter]
    by_cases hi : i ∈ s
    · simp only [f,pick_excess c r s i hi]
      by_cases hr : i ∈ rest c r s <;> simp [hr,hi, Nat.pos_of_ne_zero z]
    · simp [hi]
  have ha := card_filter_add_card_filter_not (s := T) (fun i ↦ i ∈ rest c r s)
  rw [he,hf] at ha
  have hx := card_filter_add_card_filter_not (s := s) (fun i ↦ i ∈ rest c r s)
  have hr : s.filter (fun i ↦ i ∈ rest c r s) = rest c r s := by
    ext i
    simp [rest]
  rw [hr] at hx
  have hu := pos_below (rest c r s) h
  unfold below at hu
  have hw := rest_card c r s
  change (s.filter fun i ↦ k i - r (c i) < h).card ≤ T.card
  have ee : (s.filter fun i ↦ k i - r (c i) < h) =
      s.filter fun i ↦ k i < r (c i) + h := by
    apply filter_congr
    intro i _
    exact show k i - r (c i) < h ↔ k i < r (c i) + h from by omega
  rw [ee]
  have hsub := card_le_card (filter_subset (fun i ↦ k i < r (c i) + h) s)
  omega

theorem private_min (s : Finset (Fin N)) {k : Fin N → ℕ}
    (hs : Separate c k) (b : Bool) :
    ∑ i ∈ part c s b, min (pick c r s i) (r (c i)) ≤
    ∑ i ∈ part c s b, min (k i) (r (c i)) := by
  simp_rw [pick_cap]
  have hin : Set.InjOn k (part c s b) := by
    intro i hi j hj he
    exact hs i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) he
  apply sum_le_of_below
  intro h
  by_cases lt : r b < h
  · have e (u : Fin N → ℕ) :
        below (part c s b) (fun i ↦ min (u i) (r (c i))) h = (part c s b).card := by
      exact congrArg card (filter_true_of_mem fun i hi ↦
        lt_of_le_of_lt (min_le_right _ _) (by rwa [(mem_filter.mp hi).2]))
    exact (e k).le.trans (e (fun i ↦ pos (part c s (c i)) i)).ge
  have e : (part c s b).filter (fun i ↦ min (k i) (r (c i)) < h) =
      (part c s b).filter fun i ↦ k i < h := by
    apply filter_congr
    intro i hi
    simp [(mem_filter.mp hi).2,lt]
  have t : (part c s b).filter (fun i ↦ min (pos (part c s (c i)) i) (r (c i)) < h) =
      (part c s b).filter fun i ↦ pos (part c s b) i < h := by
    apply filter_congr
    intro i hi
    simp [(mem_filter.mp hi).2,lt]
  unfold below
  rw [e,t]
  exact (below_le hin h).trans_eq (pos_below (part c s b) h).symm

theorem sum_min (s : Finset (Fin N)) {k : Fin N → ℕ}
    (hs : Separate c k) (hl : Limit c r s k) :
    ∑ i ∈ s, pick c r s i ≤ ∑ i ∈ s, k i := by
  have split (f : Fin N → ℕ) : ∑ i ∈ s, f i =
      (∑ i ∈ part c s true, min (f i) (r (c i))) +
      (∑ i ∈ part c s false, min (f i) (r (c i))) +
      ∑ i ∈ s, (f i - r (c i)) := by
    rw [← partition c s (fun i ↦ min (f i) (r (c i))),← sum_add_distrib]
    exact sum_congr rfl (fun _ _ ↦ by omega)
  rw [split,split k]
  exact Nat.add_le_add (Nat.add_le_add (private_min c r s hs true)
    (private_min c r s hs false)) (excess_min c r s hs hl)

end BipartiteRank.Layers.Plan
