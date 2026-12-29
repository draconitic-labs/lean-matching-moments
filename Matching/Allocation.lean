module
public import Matching.LayerRank
import Mathlib.Tactic.Linarith

/-!
# Allocating distinct initial powers and a shared sequence of later powers

Each type b gets a prefix 0, …, r b − 1. Above these cutoffs the types
compete for a common sequence of increments. Assign small exponents to
rows with large index. We prove a minimum for every suffix at once.
-/

@[expose] public section
noncomputable section
namespace BipartiteRank.Layers.Plan
open Finset
variable {N : ℕ}

def pos (s : Finset (Fin N)) (i : Fin N) := (s.filter fun j ↦ i < j).card

theorem pos_image (s : Finset (Fin N)) :
    Set.InjOn (pos s) s ∧ s.image (pos s) = range s.card := by
  have small (i : Fin N) (h : i ∈ s) : pos s i < s.card :=
    card_lt_card ⟨filter_subset _ _, fun h' ↦ (lt_irrefl i) (mem_filter.mp (h' h)).2⟩
  have rev (i j : Fin N) (h : i < j) (m : j ∈ s) : pos s j < pos s i := by
    apply card_lt_card
    refine ⟨fun _ a ↦ mem_filter.mpr ⟨(mem_filter.mp a).1,h.trans (mem_filter.mp a).2⟩, ?_⟩
    intro sub
    exact lt_irrefl j (mem_filter.mp (sub (mem_filter.mpr ⟨m,h⟩))).2
  have hin : Set.InjOn (pos s) s := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact ((rev i j h hj).ne he.symm).elim
    · exact h
    · exact ((rev j i h hi).ne he).elim
  refine ⟨hin,eq_of_subset_of_card_le (image_subset_iff.mpr fun i hi ↦
    mem_range.mpr (small i hi)) ?_⟩
  rw [card_image_of_injOn hin,card_range]

def below (s : Finset (Fin N)) (f : Fin N → ℕ) (h : ℕ) :=
  (s.filter fun i ↦ f i < h).card

theorem pos_below (s : Finset (Fin N)) (h : ℕ) :
    below s (pos s) h = min s.card h := by
  obtain ⟨inj,he⟩ := pos_image s
  unfold below
  rw [← card_image_of_injOn (f := pos s) (inj.mono (filter_subset _ _))]
  suffices (s.filter fun i ↦ pos s i < h).image (pos s) = range (min s.card h) by
    rw [this,card_range]
  ext k
  simp only [mem_image,mem_filter,mem_range,lt_min_iff]
  constructor
  · rintro ⟨a,⟨ha,h'⟩,rfl⟩
    have hh := mem_image_of_mem (pos s) ha
    rw [he,mem_range] at hh
    exact ⟨hh,h'⟩
  · rintro ⟨h1,h2⟩
    have hx := mem_range.mpr h1
    rw [← he] at hx
    obtain ⟨i,hi,eq⟩ := mem_image.mp hx
    exact ⟨i,⟨hi,eq ▸ h2⟩,eq⟩

theorem below_le {s : Finset (Fin N)} {f : Fin N → ℕ}
    (hf : Set.InjOn f s) (h : ℕ) : below s f h ≤ min s.card h := by
  apply le_min (card_le_card (filter_subset _ _))
  apply le_trans _ (card_range h).le
  exact card_le_card_of_injOn f (fun i hi ↦ mem_range.mpr (mem_filter.mp hi).2)
    (hf.mono (filter_subset _ _))

theorem sum_le_of_below {s : Finset (Fin N)} {f g : Fin N → ℕ}
    (h : ∀ d, below s g d ≤ below s f d) :
    ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  let L := s.sup f + s.sup g
  have total (v : Fin N → ℕ) (hv : s.sup v ≤ L) :
      (∑ i ∈ s, v i) + (∑ j ∈ range L, below s v (j+1)) = s.card * L := by
    have e (j : ℕ) : below s v (j+1) = ∑ i ∈ s, if v i ≤ j then 1 else 0 := by
      simp [below,sum_boole]
    simp_rw [e]
    rw [sum_comm (s := range L),← sum_add_distrib]
    have he (i : Fin N) (hi : i ∈ s) :
        v i + (∑ j ∈ range L, if v i ≤ j then 1 else 0) = L := by
      have hl := (le_sup hi (f := v)).trans hv
      rw [sum_boole,Nat.cast_id]
      have hf : (range L).filter (fun j ↦ v i ≤ j) = Ico (v i) L := by
        ext k
        simp [and_comm]
      rw [hf,Nat.card_Ico]
      omega
    rw [sum_congr rfl he, sum_const, smul_eq_mul]
  have a := total f (Nat.le_add_right _ _)
  have b := total g (Nat.le_add_left _ _)
  have c := sum_le_sum (s := range L) (fun j _ ↦ h (j+1))
  omega

end BipartiteRank.Layers.Plan
