module

public import Matching.Variation

/-!
# The moving upper envelope

A term can enter at any integer. Break ties in favor of the smallest
slope. If the winner occurs again later, it must have won outright at
the earlier time. At that time only one line contributes to the leading coefficient.
-/

@[expose] public section
noncomputable section

namespace BipartiteRank.Mixed
open Finset

abbrev Line := ℕ × ℤ
def height (u : Line) (r : ℕ) := (u.1:ℤ)*r + u.2

variable {α : Type} (d : α → ℕ) (line : α → Line) (s : Finset α)

def Wins (u : Line) (r : ℕ) :=
  (∃ i ∈ s, d i ≤ r ∧ line i = u) ∧
  ∀ j ∈ s, d j ≤ r → height (line j) r ≤ height u r ∧
    (height (line j) r = height u r → u.1 ≤ (line j).1)

theorem winner {r : ℕ} (h : ∃ i ∈ s, d i ≤ r) : ∃ u, Wins d line s u r := by
  let a := s.filter fun i => d i ≤ r
  have ne : a.Nonempty := by
    obtain ⟨i,m,l⟩ := h
    exact ⟨i,mem_filter.mpr ⟨m,l⟩⟩
  obtain ⟨i,hi,top⟩ := a.exists_max_image (fun j => height (line j) r) ne
  let b := a.filter fun j => height (line j) r = height (line i) r
  obtain ⟨j,hj,bot⟩ := b.exists_min_image (fun j => (line j).1)
    ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  obtain ⟨m,t⟩ := mem_filter.mp hj
  obtain ⟨v,w⟩ := mem_filter.mp m
  refine ⟨line j,⟨j,v,w,rfl⟩,fun k u l => ?_⟩
  have e : k ∈ a := mem_filter.mpr ⟨u,l⟩
  exact ⟨(top k e).trans_eq t.symm,fun h => bot k (mem_filter.mpr ⟨e,h.trans t⟩)⟩

/-- A tie with a steeper line rules out all later victories. -/
theorem outright {u : Line} {r t : ℕ} (h : Wins d line s u r) (k : Wins d line s u t)
    (lt : r < t) (j : α) (hj : j ∈ s) (a : d j ≤ r) (n : line j ≠ u) :
    height (line j) r < height u r := by
  obtain ⟨m,b⟩ := h.2 j hj a
  apply lt_of_le_of_ne m
  intro e
  have g := (k.2 j hj (a.trans lt.le)).1
  rcases (b e).eq_or_lt with f|f
  · apply n
    refine Prod.ext f.symm ?_
    unfold height at e
    rw [f] at e
    exact add_left_cancel e
  have q := mul_pos (sub_pos.mpr (show (u.1:ℤ) < (line j).1 by exact_mod_cast f))
    (sub_pos.mpr (show (r:ℤ) < t by exact_mod_cast lt))
  unfold height at e g
  linarith

def groupOf (u : Line) := s.filter fun i => line i = u

/-- The number of test times is at most the total number of
terms if every time except possibly the very last vanishes. -/
theorem count_samples (c : α → ℚ) (times : Finset ℕ) (D : ℕ)
    (live : ∀ r ∈ times, ∃ i ∈ s, d i ≤ r)
    (limit : ∀ r ∈ times, r ≤ D+1)
    (nz : ∀ i ∈ s, c i ≠ 0)
    (inj : ∀ u, Set.InjOn d (groupOf line s u))
    (loss : ∀ r ∈ times, r ≤ D → ∀ u, Wins d line s u r →
      (∀ j ∈ s, d j ≤ r → line j ≠ u → height (line j) r < height u r) →
      bin d (groupOf line s u) c r = 0) :
    times.card ≤ s.card := by
  classical
  choose! w hw using fun r m => winner d line s (live r m)
  have maps : (times : Set ℕ).MapsTo w (s.image line) := by
    intro r m
    obtain ⟨i,v,_,e⟩ := (hw r m).1
    exact mem_image.mpr ⟨i,v,e⟩
  rw [card_eq_sum_card_fiberwise maps, card_eq_sum_card_image line s]
  apply sum_le_sum
  intro u m
  let T := times.filter fun r => w r = u
  change T.card ≤ (groupOf line s u).card
  by_cases nt : T.Nonempty
  · let t := T.max' nt
    have mt : t ∈ T := T.max'_mem nt
    have top {r} (b : r ∈ T) : Wins d line s u r :=
      (mem_filter.mp b).2 ▸ hw r (mem_filter.mp b).1
    obtain ⟨i,hi,_,e⟩ := (top mt).1
    have ne : (groupOf line s u).Nonempty := ⟨i,mem_filter.mpr ⟨hi,e⟩⟩
    suffices (T.erase t).card < (groupOf line s u).card by
      rw [card_erase_of_mem mt] at this
      omega
    apply sparse_zeros d _ c _ (inj u) (fun i h => nz i (mem_filter.mp h).1) ne
    · intro r b
      obtain ⟨j,hj,a,f⟩ := (top (mem_of_mem_erase b)).1
      exact ⟨j,mem_filter.mpr ⟨hj,f⟩,a⟩
    intro r b
    obtain ⟨n,v⟩ := mem_erase.mp b
    have l : r < t := lt_of_le_of_ne (T.le_max' _ v) n
    have h := limit _ (mem_filter.mp mt).1
    exact loss r (mem_filter.mp v).1 (by omega) u (top v) (outright d line s (top v) (top mt) l)
  simp [not_nonempty_iff_eq_empty.mp nt]

end BipartiteRank.Mixed
